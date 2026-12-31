#!/usr/bin/env python3
"""Single-source-of-truth version synchronizer, dry-run planner, and checker for UNIFORM."""

from __future__ import annotations

import argparse
import difflib
import json
import re
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
ROOT = REPO_ROOT

_VERSION_RE = re.compile(r"^(\d+\.\d+\.\d+)(?:-?rc(\d+))?$")


def parse_release_version(raw: str) -> tuple[str, str]:
    """Normalize ``raw`` into ``(semver_tag, pep440_version)``.

    Examples:
      - ``"2.0.0-rc4"`` -> ``("2.0.0-rc4", "2.0.0rc4")``
      - ``"2.0.0rc4"``  -> ``("2.0.0-rc4", "2.0.0rc4")``
      - ``"2.0.0"``     -> ``("2.0.0", "2.0.0")``
    """
    cleaned = raw.strip().lstrip("v")
    match = _VERSION_RE.match(cleaned)
    if not match:
        raise ValueError(f"Unsupported version format {raw!r}; expected MAJOR.MINOR.PATCH[-rcN]")
    base, rc = match.group(1), match.group(2)
    if rc is None:
        return base, base
    return f"{base}-rc{rc}", f"{base}rc{rc}"


def _extract_regex(path: Path, pattern: str) -> str | None:
    if not path.is_file():
        return None
    text = path.read_text(encoding="utf-8")
    m = re.search(pattern, text, flags=re.MULTILINE)
    return m.group(1) if m else None


def read_versions(root: Path = REPO_ROOT) -> dict[str, str | None]:
    """Read raw version strings from all tracked version surfaces."""
    versions = {
        "pyproject.toml": _extract_regex(root / "pyproject.toml", r'^version\s*=\s*"([^"]+)"'),
        "src/uniform_lab/__init__.py": _extract_regex(
            root / "src" / "uniform_lab" / "__init__.py",
            r'^__version__\s*=\s*"([^"]+)"',
        ),
        "CITATION.cff": _extract_regex(root / "CITATION.cff", r'^version:\s*"([^"]+)"'),
        "scripts/build_cert_bundle.py": _extract_regex(
            root / "scripts" / "build_cert_bundle.py",
            r'^RELEASE_VERSION\s*=\s*"([^"]+)"',
        ),
        "src/uniform_lab/web/index.html": _extract_regex(
            root / "src" / "uniform_lab" / "web" / "index.html",
            r'id="meta-version-badge">([^<]+)<',
        ),
    }

    zenodo = root / ".zenodo.json"
    if root == REPO_ROOT or zenodo.is_file() or (root / "VERSION").is_file():
        versions.update(
            {
                "VERSION": _extract_regex(root / "VERSION", r"^(\S+)$"),
                ".zenodo.json": json.loads(zenodo.read_text(encoding="utf-8")).get("version")
                if zenodo.is_file()
                else None,
                "uv.lock": _extract_regex(
                    root / "uv.lock", r'(?<=name = "uniform-lab"\n)version = "([^"]+)"'
                ),
                "README.md": _extract_regex(
                    root / "README.md", r"Release Notes \(\x60(v[\d.rc-]+)"
                ),
                "README.md (API)": _extract_regex(
                    root / "README.md",
                    r"\x60([\d.rc-]+)\x60 is the API-stabilization release candidate",
                ),
            }
        )
    return versions


def check_version_consistency(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify all tracked version surfaces agree after SemVer/PEP440 normalization."""
    raw = read_versions(root)
    normalized: dict[str, str | None] = {}
    errors: list[str] = []
    for rel, val in raw.items():
        if val is None:
            normalized[rel] = None
            errors.append(f"Missing version field in {rel}")
            continue
        try:
            semver, _ = parse_release_version(val)
            normalized[rel] = semver
        except ValueError as exc:
            normalized[rel] = None
            errors.append(f"{rel}: {exc}")

    distinct = {v for v in normalized.values() if v is not None}
    if len(distinct) > 1:
        errors.append(f"Version drift detected across files: {sorted(distinct)}")
    return {
        "ok": len(errors) == 0 and len(distinct) == 1,
        "canonical_version": next(iter(distinct)) if len(distinct) == 1 else None,
        "raw": raw,
        "normalized": normalized,
        "errors": errors,
    }


def plan(tag: str, root: Path = ROOT) -> dict[str, str]:
    """Preview synchronized version edits across release metadata files without writing."""
    release, pep = parse_release_version(tag)

    def read(name: str) -> str:
        return (root / name).read_text(encoding="utf-8")

    changes: dict[str, str] = {}
    zenodo_path = root / ".zenodo.json"
    full = root == ROOT or zenodo_path.is_file() or (root / "VERSION").is_file()
    if full:
        changes["VERSION"] = release + "\n"
        zenodo = json.loads(read(".zenodo.json"))
        zenodo["version"] = release
        changes[".zenodo.json"] = json.dumps(zenodo, indent=2, ensure_ascii=False) + "\n"

    targets = [
        ("pyproject.toml", r'^version = ".*?"', f'version = "{pep}"'),
        ("src/uniform_lab/__init__.py", r'^__version__ = ".*?"', f'__version__ = "{pep}"'),
        (
            "scripts/build_cert_bundle.py",
            r'^RELEASE_VERSION = ".*?"',
            f'RELEASE_VERSION = "{release}"',
        ),
        ("CITATION.cff", r"^version: .*", f'version: "{release}"'),
        ("uv.lock", r'(?<=name = "uniform-lab"\n)version = ".*?"', f'version = "{pep}"'),
        ("README.md", r"(?<=Release Notes \(`)v[\d.rc-]+", f"v{release}"),
        (
            "src/uniform_lab/web/index.html",
            r'id="meta-version-badge">[^<]+<',
            f'id="meta-version-badge">v{release}<',
        ),
    ]
    for name, pattern, replacement in targets:
        if not full and name in {"README.md", "uv.lock"}:
            continue
        updated, n = re.subn(pattern, replacement, read(name), flags=re.MULTILINE)
        if n != 1:
            raise ValueError(f"expected one release field in {name}, found {n}")
        changes[name] = updated

    if "README.md" in changes:
        changes["README.md"], count = re.subn(
            r"`[\d.rc-]+` is the API-stabilization release candidate",
            f"`{pep}` is the API-stabilization release candidate",
            changes["README.md"],
        )
        if count != 1:
            raise ValueError("expected one README API version")
    return changes


def bump_version(new_version: str, *, root: Path = REPO_ROOT) -> dict[str, Any]:
    semver, pep440 = parse_release_version(new_version)
    changes = plan(semver, root)
    for name, after in changes.items():
        (root / name).write_text(after, encoding="utf-8", newline="\n")
    return {"ok": True, "semver": semver, "pep440": pep440, "updated_files": list(changes)}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Synchronize, preview, or verify UNIFORM release versions across tracked files."
    )
    parser.add_argument("version", nargs="?", help="New release version (e.g., 2.0.0-rc4).")
    parser.add_argument("--check", action="store_true", help="Check version consistency only.")
    parser.add_argument(
        "--dry-run", action="store_true", help="Preview unified diff without writing."
    )
    parser.add_argument("--apply", action="store_true", help="Apply planned release edits.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    args = parser.parse_args(argv)

    if args.check:
        report = check_version_consistency()
        if args.json:
            print(json.dumps(report, indent=2, sort_keys=True))
        else:
            status = "PASS" if report["ok"] else "FAIL"
            print(f"[version-check] {status}: canonical={report['canonical_version']}")
            for err in report["errors"]:
                print(f"  error: {err}")
        return 0 if report["ok"] else 1

    if not args.version:
        parser.error("Either provide a version argument or pass --check")

    if args.dry_run and args.apply:
        parser.error("choose one of --dry-run and --apply")
    if not args.apply:
        for name, after in plan(args.version).items():
            path = ROOT / name
            before = path.read_text(encoding="utf-8") if path.exists() else ""
            if before != after:
                print(
                    "".join(
                        difflib.unified_diff(
                            before.splitlines(True),
                            after.splitlines(True),
                            fromfile="a/" + name,
                            tofile="b/" + name,
                        )
                    ),
                    end="",
                )
        return 0

    result = bump_version(args.version)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(
            f"[bump-version] Updated {len(result['updated_files'])} files "
            f"to semver={result['semver']} (PEP 440: {result['pep440']})"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

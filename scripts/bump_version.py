#!/usr/bin/env python3
"""Single-source-of-truth version synchronizer and checker for UNIFORM."""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent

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
        raise ValueError(
            f"Unsupported version format {raw!r}; expected MAJOR.MINOR.PATCH[-rcN]"
        )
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
    return {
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


def _replace_once(path: Path, pattern: str, replacement: str) -> None:
    text = path.read_text(encoding="utf-8")
    updated, count = re.subn(pattern, replacement, text, count=1, flags=re.MULTILINE)
    if count != 1:
        raise ValueError(f"Expected 1 version match in {path}, matched {count}")
    path.write_text(updated, encoding="utf-8")


def bump_version(new_version: str, *, root: Path = REPO_ROOT) -> dict[str, Any]:
    """Atomically synchronize version strings across all tracked files."""
    semver, pep440 = parse_release_version(new_version)
    targets: list[tuple[Path, str, str]] = [
        (root / "pyproject.toml", r'^version\s*=\s*"[^"]+"', f'version = "{pep440}"'),
        (
            root / "src" / "uniform_lab" / "__init__.py",
            r'^__version__\s*=\s*"[^"]+"',
            f'__version__ = "{pep440}"',
        ),
        (root / "CITATION.cff", r'^version:\s*"[^"]+"', f'version: "{semver}"'),
        (
            root / "scripts" / "build_cert_bundle.py",
            r'^RELEASE_VERSION\s*=\s*"[^"]+"',
            f'RELEASE_VERSION = "{semver}"',
        ),
        (
            root / "src" / "uniform_lab" / "web" / "index.html",
            r'id="meta-version-badge">[^<]+<',
            f'id="meta-version-badge">v{semver}<',
        ),
    ]
    updated_files: list[str] = []
    for path, pattern, repl in targets:
        if path.is_file():
            _replace_once(path, pattern, repl)
            updated_files.append(path.relative_to(root).as_posix())
    return {
        "ok": True,
        "semver": semver,
        "pep440": pep440,
        "updated_files": updated_files,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Synchronize or verify UNIFORM release versions across all tracked files."
    )
    parser.add_argument("version", nargs="?", help="New release version (e.g., 2.0.0-rc4).")
    parser.add_argument("--check", action="store_true", help="Check version consistency only.")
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

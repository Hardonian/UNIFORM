#!/usr/bin/env python3
"""Cross-stack trust-boundary auditor for UNIFORM.

Verifies:
  1. Zero IEEE-754 floats in exact-arithmetic Python modules (AST audit).
  2. Zero forbidden tokens in Lean 4 sources under ``lean/Uniform`` & ``lean/UniformTest``.
  3. Complete ``SHA256SUMS`` integrity across schema, benchmark manifest, and all certificates.
  4. Zero provenance drift between ``benchmarks/manifest.json`` and certificate JSON files.
  5. Version consistency across package, citation, bundle builder, and web workbench.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.bump_version import check_version_consistency  # noqa: E402
from scripts.check_no_float_in_exact import audit_paths  # noqa: E402
from tools.uniform_cert import verify_certificate_file  # noqa: E402

_LEAN_FORBIDDEN_RE = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|ofReduceBool|implemented_by|unsafe)\b"
)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _audit_lean_forbidden_tokens(root: Path) -> dict[str, Any]:
    findings: list[dict[str, Any]] = []
    files_checked = 0
    for sub in ("Uniform", "UniformTest"):
        base = root / "lean" / sub
        if not base.is_dir():
            continue
        for lean_file in sorted(base.rglob("*.lean")):
            files_checked += 1
            for lineno, line in enumerate(lean_file.read_text(encoding="utf-8").splitlines(), 1):
                m = _LEAN_FORBIDDEN_RE.search(line)
                if m:
                    findings.append(
                        {
                            "path": lean_file.relative_to(root).as_posix(),
                            "line": lineno,
                            "token": m.group(1),
                        }
                    )
    return {
        "ok": len(findings) == 0,
        "files_checked": files_checked,
        "findings": findings,
    }


def _audit_sha256sums(root: Path) -> dict[str, Any]:
    sums_path = root / "SHA256SUMS"
    errors: list[str] = []
    if not sums_path.is_file():
        return {"ok": False, "entries": 0, "errors": ["SHA256SUMS file missing"]}

    recorded: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            errors.append(f"Malformed SHA256SUMS line: {line}")
            continue
        recorded[parts[1].strip()] = parts[0].strip()

    required: list[Path] = [
        root / "schemas" / "uniform-cert-v1.schema.json",
        root / "benchmarks" / "manifest.json",
        *sorted((root / "certificates").glob("*.cert.json")),
        *sorted((root / "benchmarks" / "certs").glob("*.cert.json")),
    ]
    for p in required:
        if not p.is_file():
            errors.append(f"Required bundle file missing: {p.relative_to(root).as_posix()}")
            continue
        rel = p.relative_to(root).as_posix()
        expected = recorded.get(rel)
        if expected is None:
            errors.append(f"Unlisted in SHA256SUMS: {rel}")
            continue
        actual = _sha256_file(p)
        if actual != expected:
            errors.append(f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}")

    return {"ok": len(errors) == 0, "entries": len(recorded), "errors": errors}


def _audit_provenance(root: Path, *, require_zero_proposed: bool) -> dict[str, Any]:
    manifest_path = root / "benchmarks" / "manifest.json"
    errors: list[str] = []
    if not manifest_path.is_file():
        return {"ok": False, "checked": 0, "errors": ["benchmarks/manifest.json missing"]}
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    benchmarks = manifest.get("benchmarks") or []
    checked = 0
    for entry in benchmarks:
        checked += 1
        cert_rel = entry.get("certificate_path")
        expected_status = entry.get("verification_status")
        if not cert_rel:
            errors.append(f"Benchmark {entry.get('id')} missing certificate_path")
            continue
        cert_path = root / cert_rel
        if not cert_path.is_file():
            errors.append(f"Missing certificate file: {cert_rel}")
            continue
        ver = verify_certificate_file(cert_path)
        if not ver.ok:
            errors.append(f"Certificate failed verification: {cert_rel}: {ver.errors}")
        doc = json.loads(cert_path.read_text(encoding="utf-8"))
        actual_status = (doc.get("provenance") or {}).get("verification_status")
        if expected_status and actual_status != expected_status:
            errors.append(
                f"Provenance drift for {cert_rel}: manifest={expected_status}, cert={actual_status}"
            )
        if require_zero_proposed and actual_status == "PROPOSED":
            errors.append(f"Unclosed PROPOSED certificate remains: {cert_rel}")
    return {"ok": len(errors) == 0, "checked": checked, "errors": errors}


def run_trust_audit(
    root: Path = REPO_ROOT,
    *,
    allow_version_drift: bool = False,
    require_zero_proposed: bool = True,
) -> dict[str, Any]:
    """Run all five cross-stack trust-boundary audits."""
    zero_float = audit_paths(root=root)
    lean_tokens = _audit_lean_forbidden_tokens(root)
    sha256sums = _audit_sha256sums(root)
    provenance = _audit_provenance(root, require_zero_proposed=require_zero_proposed)
    versions = check_version_consistency(root)

    checks = {
        "zero_float_exact_ast": zero_float,
        "lean_forbidden_tokens": lean_tokens,
        "sha256sums_integrity": sha256sums,
        "certificate_provenance": provenance,
        "version_consistency": versions,
    }
    ok = (
        zero_float["ok"]
        and lean_tokens["ok"]
        and sha256sums["ok"]
        and provenance["ok"]
        and (allow_version_drift or versions["ok"])
    )
    return {
        "schema": "uniform.trust-boundary-audit/v1",
        "ok": ok,
        "checks": checks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run cross-stack UNIFORM trust-boundary audits.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    parser.add_argument(
        "--allow-version-drift",
        action="store_true",
        help="Do not fail exit status solely on version drift.",
    )
    args = parser.parse_args(argv)

    report = run_trust_audit(allow_version_drift=args.allow_version_drift)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        for name, sub in report["checks"].items():
            tag = "PASS" if sub["ok"] else "FAIL"
            print(f"[{tag}] {name}")
            for err in sub.get("errors", []):
                print(f"  error: {err}")
            for f in sub.get("findings", []):
                print(f"  finding: {f}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

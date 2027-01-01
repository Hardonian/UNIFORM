#!/usr/bin/env python3
"""Deterministic certificate bundle builder, checksum generator, and release scorecard.

Validates every certificate in ``certificates/`` and every entry in ``benchmarks/manifest.json``
via ``tools.uniform_cert`` and ``scripts.run_benchmarks``, then emits:
  1. Sorted ``SHA256SUMS`` covering the schema, benchmark manifest, and all certificates.
  2. Compact machine-readable ``docs/RELEASE_SCORECARD.json`` summarizing verified provenance
     counts (``LEAN_VERIFIED`` / ``ORACLE_VERIFIED`` / ``PROPOSED``), Lean toolchain, git commit,
     and axiom-gate result (either from ``--axiom-json`` / ``--run-lean-audit`` or honestly marked
     ``NOT_RUN`` — never fabricated).
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.uniform_cert import verify_certificate_file  # noqa: E402

DEFAULT_MANIFEST = REPO_ROOT / "benchmarks" / "manifest.json"
DEFAULT_SUMS_PATH = REPO_ROOT / "SHA256SUMS"
DEFAULT_SCORECARD_PATH = REPO_ROOT / "docs" / "RELEASE_SCORECARD.json"
LEAN_TOOLCHAIN = (REPO_ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
RELEASE_VERSION = "2.0.0-rc4"


def _run_benchmarks_report(manifest_path: Path) -> dict[str, Any]:
    rb_path = Path(__file__).resolve().parent / "run_benchmarks.py"
    spec = importlib.util.spec_from_file_location("_uniform_run_benchmarks", rb_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    report: dict[str, Any] = mod.run_benchmarks(manifest_path)
    return report


def _git_head() -> str:
    try:
        out = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
        return out if len(out) >= 7 else "unknown"
    except Exception:
        return "unknown"


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _bundle_files() -> list[Path]:
    paths: list[Path] = [
        REPO_ROOT / "schemas" / "uniform-cert-v1.schema.json",
        DEFAULT_MANIFEST,
    ]
    paths.extend(sorted((REPO_ROOT / "certificates").glob("*.cert.json")))
    paths.extend(sorted((REPO_ROOT / "benchmarks" / "certs").glob("*.cert.json")))
    paths.extend((REPO_ROOT / "certificates").glob("*.receipt.json"))
    # Deduplicate and sort lexicographically by POSIX relative path
    unique = {p.resolve(): p for p in paths if p.is_file()}
    return sorted(unique.values(), key=lambda p: p.relative_to(REPO_ROOT).as_posix())


def _render_sha256sums(files: list[Path]) -> str:
    lines = [f"{_sha256_file(p)}  {p.relative_to(REPO_ROOT).as_posix()}" for p in files]
    return "\n".join(lines) + "\n"


def _load_or_run_axiom_gate(
    *,
    axiom_json: Path | None,
    run_lean_audit: bool,
) -> dict[str, Any]:
    if axiom_json is not None and axiom_json.is_file():
        data = json.loads(axiom_json.read_text(encoding="utf-8"))
        return {
            "status": "PASS" if data.get("ok") else "FAIL",
            "modules_audited": int(data.get("modules_audited", 0)),
            "theorem_count": int(data.get("theorem_count", 0)),
            "public_theorem_count": int(data.get("public_theorem_count", 0)),
            "private_theorem_count": int(data.get("private_theorem_count", 0)),
            "definition_count": int(data.get("definition_count", 0)),
            "forbidden_tokens": len(data.get("source_findings", [])),
            "custom_axioms": len(data.get("custom_axioms", [])),
            "allowed_axioms": list(data.get("allowed_axioms", [])),
        }
    if run_lean_audit:
        completed = subprocess.run(
            [sys.executable, str(REPO_ROOT / "scripts" / "check_lean_axioms.py"), "--json"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        if completed.returncode != 0:
            raise RuntimeError(f"check_lean_axioms.py failed: {completed.stderr.strip()}")
        data = json.loads(completed.stdout)
        return {
            "status": "PASS" if data.get("ok") else "FAIL",
            "modules_audited": int(data.get("modules_audited", 0)),
            "theorem_count": int(data.get("theorem_count", 0)),
            "public_theorem_count": int(data.get("public_theorem_count", 0)),
            "private_theorem_count": int(data.get("private_theorem_count", 0)),
            "definition_count": int(data.get("definition_count", 0)),
            "forbidden_tokens": len(data.get("source_findings", [])),
            "custom_axioms": len(data.get("custom_axioms", [])),
            "allowed_axioms": list(data.get("allowed_axioms", [])),
        }
    return {
        "status": "NOT_RUN",
        "note": "Run with --run-lean-audit or --axiom-json <file> to embed live Lean axiom counts.",
    }


def verify_theorem_receipts(root: Path) -> int:
    """Pin each Phase 11 claim to its own public theorem, independently of solver replay."""
    required = {
        "gap": (
            "AutonomousDevice",
            "AutonomousDevice.public_vs_private_correlated_minmax_strict_gap",
        ),
        "dag": ("Witnesses", "Frontier.dagReceipt"),
        "cycle": ("Witnesses", "Frontier.cycleReceipt"),
    }
    folder = root / "certificates"
    if set(folder.glob("*.receipt.json")) != {
        folder / f"phase11_{key}.receipt.json" for key in required
    }:
        raise ValueError("Unexpected or missing Phase 11 receipt")
    inventory = set((root / "THEOREMS.md").read_text(encoding="utf8").splitlines())
    for key, (module, theorem) in required.items():
        path = folder / f"phase11_{key}.receipt.json"
        doc = json.loads(path.read_bytes())
        prov = doc["provenance"]
        name = f"Uniform.Phase11.{theorem}"
        if (
            doc["schema_version"] != "uniform-theorem-receipt-v1"
            or doc["certificate_id"] != f"phase11-{key}"
            or prov["verification_status"] != "LEAN_VERIFIED"
            or prov["lean_module"] != f"Uniform.Phase11.{module}"
            or prov["lean_toolchain"] != LEAN_TOOLCHAIN
            or prov["lean_theorems"] != [name]
            or f"- `{name}`" not in inventory
        ):
            raise ValueError(f"Invalid theorem receipt: {path.name}")
    return len(required)


def build_cert_bundle(
    *,
    sums_path: Path = DEFAULT_SUMS_PATH,
    scorecard_path: Path = DEFAULT_SCORECARD_PATH,
    axiom_json: Path | None = None,
    run_lean_audit: bool = False,
    check_only: bool = False,
) -> dict[str, Any]:
    """Validate all certificates & benchmarks and emit/verify ``SHA256SUMS`` & scorecard."""
    cert_files = sorted((REPO_ROOT / "certificates").glob("*.cert.json"))
    if not cert_files:
        raise RuntimeError("no certificates found under certificates/")

    cert_status_counts = {"LEAN_VERIFIED": 0, "ORACLE_VERIFIED": 0, "PROPOSED": 0}
    for path in cert_files:
        res = verify_certificate_file(path)
        if not res.ok:
            raise RuntimeError(f"Certificate {path.name} failed verification: {res.errors}")
        doc = json.loads(path.read_text(encoding="utf-8"))
        st = str(doc["provenance"]["verification_status"])
        cert_status_counts[st] = cert_status_counts.get(st, 0) + 1

    receipts = verify_theorem_receipts(REPO_ROOT)
    bench_report = _run_benchmarks_report(DEFAULT_MANIFEST)
    if not bench_report["ok"]:
        failing = [r["id"] for r in bench_report["entries"] if not r["ok"]]
        raise RuntimeError(f"Benchmark suite failed for entries: {failing}")

    bench_lean_counts = {"LEAN_VERIFIED": 0, "ORACLE_VERIFIED": 0, "PROPOSED": 0}
    bench_oracle_counts = {"LEAN_VERIFIED": 0, "ORACLE_VERIFIED": 0, "PROPOSED": 0}
    for row in bench_report["entries"]:
        ls = str(row["lean_status"])
        os_ = str(row["oracle_status"])
        bench_lean_counts[ls] = bench_lean_counts.get(ls, 0) + 1
        bench_oracle_counts[os_] = bench_oracle_counts.get(os_, 0) + 1

    bundle_paths = _bundle_files()
    sums_text = _render_sha256sums(bundle_paths)

    if check_only:
        if not sums_path.is_file():
            raise RuntimeError(f"Missing {sums_path}")
        existing = sums_path.read_bytes().decode("utf-8").replace("\r\n", "\n")
        if existing != sums_text:
            raise RuntimeError(f"{sums_path.name} is out of date; re-run build_cert_bundle.py")
        if not scorecard_path.is_file():
            raise RuntimeError(f"Missing {scorecard_path}")
        loaded: dict[str, Any] = json.loads(scorecard_path.read_text(encoding="utf-8"))
        return loaded

    axiom_gate = _load_or_run_axiom_gate(axiom_json=axiom_json, run_lean_audit=run_lean_audit)
    scorecard: dict[str, Any] = {
        "schema": "uniform.release_scorecard.v1",
        "release_version": RELEASE_VERSION,
        "lean_toolchain": LEAN_TOOLCHAIN,
        "git_commit": _git_head(),
        "sha256sums_file": (
            sums_path.relative_to(REPO_ROOT).as_posix()
            if sums_path.is_relative_to(REPO_ROOT)
            else sums_path.name
        ),
        "sha256sums_entries": len(bundle_paths),
        "theorem_receipts": receipts,
        "certificates": {
            "total": len(cert_files),
            "all_oracle_verified": True,
            "by_provenance": cert_status_counts,
        },
        "benchmarks": {
            "total": bench_report["total"],
            "passed": bench_report["passed"],
            "failed": bench_report["failed"],
            "by_lean_status": bench_lean_counts,
            "by_oracle_status": bench_oracle_counts,
        },
        "axiom_gate": axiom_gate,
    }

    sums_path.write_text(sums_text, encoding="utf-8", newline="\n")
    scorecard_path.parent.mkdir(parents=True, exist_ok=True)
    scorecard_path.write_text(
        json.dumps(scorecard, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return scorecard


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sums-path", type=Path, default=DEFAULT_SUMS_PATH)
    parser.add_argument("--scorecard-path", type=Path, default=DEFAULT_SCORECARD_PATH)
    parser.add_argument("--axiom-json", type=Path, default=None)
    parser.add_argument("--run-lean-audit", action="store_true")
    parser.add_argument("--check", action="store_true", help="Verify SHA256SUMS and certs only.")
    args = parser.parse_args(argv)

    scorecard = build_cert_bundle(
        sums_path=args.sums_path,
        scorecard_path=args.scorecard_path,
        axiom_json=args.axiom_json,
        run_lean_audit=args.run_lean_audit,
        check_only=args.check,
    )
    print(json.dumps(scorecard, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

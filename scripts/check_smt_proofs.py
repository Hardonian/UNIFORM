"""Optional external semantic proof-check harness for UNSAT SMT/SAT traces.

Checks for ``carcara`` (Alethe/cvc5 proof checker) and/or ``drat-trim`` (SAT DRAT
proof checker) on PATH.  When installed, runs semantic proof verification on
discovered UNSAT traces and returns a non-zero exit code on any failure.  When
neither tool is installed, exits 0 with an explicit SKIPPED notice by default
(never claiming that semantic verification passed), or exits non-zero when
``--strict`` is passed (e.g. on EPYC CI where checkers are expected).
"""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent


def _discover_alethe_pairs(search_root: Path) -> list[tuple[Path, Path]]:
    """Find ``(proof_file, smt2_file)`` pairs suitable for ``carcara check``."""
    if not search_root.exists():
        return []
    pairs: list[tuple[Path, Path]] = []
    seen: set[Path] = set()

    for ext in ("*.alethe", "*.proof"):
        for proof_path in sorted(search_root.rglob(ext)):
            smt2 = proof_path.with_suffix(".smt2")
            if not smt2.exists():
                candidate = proof_path.parent / "query.smt2"
                smt2 = candidate if candidate.exists() else smt2
            if smt2.exists() and proof_path not in seen:
                seen.add(proof_path)
                pairs.append((proof_path, smt2))

    # Also inspect cvc5.stdout.txt files that contain Alethe proof steps alongside query.smt2.
    for stdout_path in sorted(search_root.rglob("cvc5.stdout.txt")):
        smt2 = stdout_path.parent / "query.smt2"
        if not smt2.exists() or stdout_path in seen:
            continue
        text = stdout_path.read_text(encoding="utf-8", errors="replace")
        if "(step " in text and "(assume " in text:
            seen.add(stdout_path)
            pairs.append((stdout_path, smt2))

    return pairs


def _discover_drat_pairs(search_root: Path) -> list[tuple[Path, Path]]:
    """Find ``(proof_file, cnf_file)`` pairs suitable for ``drat-trim``."""
    if not search_root.exists():
        return []
    pairs: list[tuple[Path, Path]] = []
    for ext in ("*.drat", "*.lrat"):
        for proof_path in sorted(search_root.rglob(ext)):
            cnf = proof_path.with_suffix(".cnf")
            if cnf.exists():
                pairs.append((proof_path, cnf))
    return pairs


def _run_checker(cmd: list[str]) -> tuple[bool, str]:
    completed = subprocess.run(cmd, capture_output=True, text=True, check=False)
    output = (completed.stdout + "\n" + completed.stderr).strip()
    return completed.returncode == 0, output


def _probe_version(binary_path: str | None) -> str | None:
    """Best-effort version string query for an installed proof checker."""
    if binary_path is None:
        return None
    for flag in ("--version", "-v"):
        try:
            completed = subprocess.run(
                [binary_path, flag],
                capture_output=True,
                text=True,
                check=False,
                timeout=5,
            )
        except (OSError, subprocess.TimeoutExpired):
            return None
        combined = (completed.stdout + "\n" + completed.stderr).strip()
        if combined:
            first_line = combined.splitlines()[0].strip()
            if first_line:
                return first_line
    return None


def _display_path(path: Path) -> str:
    if path.is_relative_to(REPO_ROOT):
        return path.relative_to(REPO_ROOT).as_posix()
    return str(path)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Optional external semantic SMT/SAT proof-check harness (carcara / drat-trim)."
    )
    parser.add_argument(
        "--search-dir",
        type=Path,
        default=REPO_ROOT / "solver-output",
        help="Directory to scan recursively for UNSAT proof traces (default: solver-output/).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit non-zero if any proof checker (carcara or drat-trim) is missing from PATH.",
    )
    parser.add_argument(
        "--json",
        dest="json_output",
        action="store_true",
        help="Emit machine-readable JSON summary (checker versions, proof paths, and verdict).",
    )
    args = parser.parse_args(argv)

    carcara = shutil.which("carcara")
    drat_trim = shutil.which("drat-trim")

    checkers: dict[str, dict[str, Any]] = {
        "carcara": {
            "installed": carcara is not None,
            "path": carcara,
            "version": _probe_version(carcara),
        },
        "drat-trim": {
            "installed": drat_trim is not None,
            "path": drat_trim,
            "version": _probe_version(drat_trim),
        },
    }
    missing_checkers = [name for name, info in checkers.items() if not info["installed"]]

    proof_records: list[dict[str, Any]] = []
    checked = 0
    failures = 0

    if carcara is not None:
        for proof_path, smt2_path in _discover_alethe_pairs(args.search_dir):
            checked += 1
            ok, output = _run_checker([carcara, "check", str(proof_path), str(smt2_path)])
            rel = _display_path(proof_path)
            proof_records.append(
                {
                    "checker": "carcara",
                    "proof_path": rel,
                    "problem_path": _display_path(smt2_path),
                    "verdict": "VERIFIED" if ok else "FAILED",
                    "output": output,
                }
            )
            if ok:
                if not args.json_output:
                    print(f"PASS [carcara]: {rel}")
            else:
                failures += 1
                if not args.json_output:
                    print(f"FAIL [carcara]: {rel}\n{output}", file=sys.stderr)

    if drat_trim is not None:
        for proof_path, cnf_path in _discover_drat_pairs(args.search_dir):
            checked += 1
            ok, output = _run_checker([drat_trim, str(cnf_path), str(proof_path)])
            rel = _display_path(proof_path)
            proof_records.append(
                {
                    "checker": "drat-trim",
                    "proof_path": rel,
                    "problem_path": _display_path(cnf_path),
                    "verdict": "VERIFIED" if ok else "FAILED",
                    "output": output,
                }
            )
            if ok:
                if not args.json_output:
                    print(f"PASS [drat-trim]: {rel}")
            else:
                failures += 1
                if not args.json_output:
                    print(f"FAIL [drat-trim]: {rel}\n{output}", file=sys.stderr)

    if carcara is None and drat_trim is None:
        verdict = "SKIPPED_NOT_INSTALLED"
        exit_code = 1 if args.strict else 0
        message = (
            "SKIPPED (optional tool not installed): neither 'carcara' nor 'drat-trim' "
            "was found on PATH. Semantic UNSAT proof verification was NOT performed."
        )
    elif failures > 0:
        verdict = "FAILED"
        exit_code = 1
        message = f"FAIL: {failures}/{checked} semantic UNSAT proof check(s) failed."
    elif args.strict and missing_checkers:
        verdict = "SKIPPED_NOT_INSTALLED"
        exit_code = 1
        message = (
            "FAIL (--strict): missing required proof checker(s) on PATH: "
            f"{', '.join(missing_checkers)}."
        )
    elif checked == 0:
        verdict = "SKIPPED_NO_PROOFS"
        exit_code = 0
        tools = [name for name, info in checkers.items() if info["installed"]]
        message = (
            f"SKIPPED (no verifiable UNSAT proof traces found under {args.search_dir} "
            f"for installed checker(s): {', '.join(tools)}). "
            "Semantic UNSAT proof verification was NOT performed."
        )
    else:
        verdict = "VERIFIED"
        exit_code = 0
        message = f"PASS: all {checked} semantic UNSAT proof check(s) verified."

    if args.json_output:
        summary = {
            "verdict": verdict,
            "strict": args.strict,
            "search_dir": _display_path(args.search_dir),
            "checkers": checkers,
            "missing_checkers": missing_checkers,
            "checked": checked,
            "failures": failures,
            "proofs": proof_records,
            "message": message,
        }
        print(json.dumps(summary, indent=2))
    else:
        stream = sys.stderr if exit_code != 0 else sys.stdout
        print(message, file=stream)

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())

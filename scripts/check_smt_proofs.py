"""Optional external semantic proof-check harness for UNSAT SMT/SAT traces.

Checks for ``carcara`` (Alethe/cvc5 proof checker) and/or ``drat-trim`` (SAT DRAT
proof checker) on PATH.  When installed, runs semantic proof verification on
discovered UNSAT traces and returns a non-zero exit code on any failure.  When
neither tool is installed, exits 0 with an explicit SKIPPED notice (never
claiming that semantic verification passed).
"""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
from pathlib import Path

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
    args = parser.parse_args(argv)

    carcara = shutil.which("carcara")
    drat_trim = shutil.which("drat-trim")

    if carcara is None and drat_trim is None:
        print(
            "SKIPPED (optional tool not installed): neither 'carcara' nor 'drat-trim' "
            "was found on PATH. Semantic UNSAT proof verification was NOT performed."
        )
        return 0

    checked = 0
    failures = 0

    if carcara is not None:
        alethe_pairs = _discover_alethe_pairs(args.search_dir)
        for proof_path, smt2_path in alethe_pairs:
            checked += 1
            ok, output = _run_checker([carcara, "check", str(proof_path), str(smt2_path)])
            rel = (
                proof_path.relative_to(REPO_ROOT)
                if proof_path.is_relative_to(REPO_ROOT)
                else proof_path
            )
            if ok:
                print(f"PASS [carcara]: {rel}")
            else:
                failures += 1
                print(f"FAIL [carcara]: {rel}\n{output}", file=sys.stderr)

    if drat_trim is not None:
        drat_pairs = _discover_drat_pairs(args.search_dir)
        for proof_path, cnf_path in drat_pairs:
            checked += 1
            ok, output = _run_checker([drat_trim, str(cnf_path), str(proof_path)])
            rel = (
                proof_path.relative_to(REPO_ROOT)
                if proof_path.is_relative_to(REPO_ROOT)
                else proof_path
            )
            if ok:
                print(f"PASS [drat-trim]: {rel}")
            else:
                failures += 1
                print(f"FAIL [drat-trim]: {rel}\n{output}", file=sys.stderr)

    if checked == 0:
        tools = [name for name, path in (("carcara", carcara), ("drat-trim", drat_trim)) if path]
        print(
            f"SKIPPED (no verifiable UNSAT proof traces found under {args.search_dir} "
            f"for installed checker(s): {', '.join(tools)}). "
            "Semantic UNSAT proof verification was NOT performed."
        )
        return 0

    if failures > 0:
        print(
            f"FAIL: {failures}/{checked} semantic UNSAT proof check(s) failed.",
            file=sys.stderr,
        )
        return 1

    print(f"PASS: all {checked} semantic UNSAT proof check(s) verified.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

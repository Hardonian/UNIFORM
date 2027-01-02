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
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))
from uniform_lab import confinement  # noqa: E402
from uniform_lab.solver import TOOL_ENV_VARS, _standard_toolchain_dirs  # noqa: E402


def _resolve_checker_binary(tool: str) -> tuple[str | None, str]:
    """Resolve an external proof checker via env override, PATH, or standard toolchains."""
    env_var = TOOL_ENV_VARS.get(tool)
    if env_var is not None:
        override = os.environ.get(env_var, "").strip()
        if override:
            candidate = Path(override).expanduser()
            if candidate.is_file():
                return str(candidate.resolve()), f"env:{env_var}"
            found_override = shutil.which(override)
            if found_override is not None:
                return str(Path(found_override).resolve()), f"env:{env_var}"
            raise FileNotFoundError(
                f"{env_var}={override!r} does not point to an existing executable for '{tool}'."
            )
    on_path = shutil.which(tool)
    if on_path is not None:
        return on_path, "path"
    for directory in _standard_toolchain_dirs():
        found = shutil.which(str(directory / tool))
        if found is not None:
            return found, "toolchain"
    return None, "none"


def _discover_alethe_pairs(search_root: Path) -> list[tuple[Path, Path]]:
    """Find ``(proof_file, smt2_file)`` pairs suitable for ``carcara check``."""
    if not search_root.exists():
        return []
    pairs: list[tuple[Path, Path]] = []
    seen: set[Path] = set()

    for ext in ("*.alethe", "*.proof", "cvc5.native-proof.txt"):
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


def _run_checker(cmd: list[str], *, timeout: float = 120.0) -> tuple[int, str]:
    """Run a checker without a shell and with a bounded timeout."""
    try:
        completed = confinement.run(
            [str(Path(a).resolve()) if Path(a).is_file() else a for a in cmd],
            capture_output=True,
            text=True,
            check=False,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return 1, f"checker timed out after {timeout}s: {Path(cmd[0]).name}"
    output = (completed.stdout + "\n" + completed.stderr).strip()
    return completed.returncode, output


def _carcara_accepts(returncode: int, output: str) -> bool:
    """Require an explicit ``valid`` verdict line in addition to a zero exit status."""
    verdict = re.search(r"(?m)^\s*(valid|invalid)\s*$", output)
    return returncode == 0 and verdict is not None and verdict.group(1) == "valid"


def _drat_accepts(returncode: int, output: str) -> bool:
    """Trust drat-trim's printed status line rather than its exit code.

    Upstream drat-trim returns ``sts != UNSAT`` from ``main`` without assigning ``sts``
    on the trivially-UNSAT parse path, so a verified proof can exit with status 1 while
    printing ``s VERIFIED``.  Exit status 0 alone is therefore neither necessary nor
    sufficient; require the explicit verdict line and reject any NOT VERIFIED report.
    """
    del returncode
    verified = re.search(r"(?m)^\s*s VERIFIED\s*$", output)
    failed = re.search(r"(?m)^\s*s NOT VERIFIED\s*$", output)
    return verified is not None and failed is None


def _probe_version(binary_path: str | None) -> str | None:
    """Best-effort version string query for an installed proof checker."""
    if binary_path is None:
        return None
    for flag in ("--version", "-v"):
        try:
            completed = confinement.run(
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

    try:
        carcara, carcara_source = _resolve_checker_binary("carcara")
        drat_trim, drat_trim_source = _resolve_checker_binary("drat-trim")
    except FileNotFoundError as exc:
        if args.json_output:
            print(
                json.dumps(
                    {
                        "verdict": "CONFIG_ERROR",
                        "strict": args.strict,
                        "search_dir": _display_path(args.search_dir),
                        "message": str(exc),
                    },
                    indent=2,
                    sort_keys=True,
                )
            )
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    checkers: dict[str, dict[str, Any]] = {
        "carcara": {
            "installed": carcara is not None,
            "path": carcara,
            "source": carcara_source,
            "env_var": TOOL_ENV_VARS["carcara"],
            "version": _probe_version(carcara),
        },
        "drat-trim": {
            "installed": drat_trim is not None,
            "path": drat_trim,
            "source": drat_trim_source,
            "env_var": TOOL_ENV_VARS["drat-trim"],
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
            try:
                returncode, output = _run_checker(
                    [carcara, "check", str(proof_path), str(smt2_path)]
                )
            except OSError as exc:
                returncode, output = 1, f"failed to launch carcara: {exc}"
            ok = _carcara_accepts(returncode, output)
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
            try:
                returncode, output = _run_checker([drat_trim, str(cnf_path), str(proof_path)])
            except OSError as exc:
                returncode, output = 1, f"failed to launch drat-trim: {exc}"
            ok = _drat_accepts(returncode, output)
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
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        stream = sys.stderr if exit_code != 0 else sys.stdout
        print(message, file=stream)

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())

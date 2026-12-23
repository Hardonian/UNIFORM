#!/usr/bin/env python3
"""Machine-checkable Lean 4 axiom gate for UNIFORM's public theorems.

The script discovers every public theorem/lemma in ``lean/Uniform/*.lean``, asks
Lean for ``#print axioms`` for each, and fails unless every theorem depends only on
``{propext, Classical.choice, Quot.sound}``. It also rejects forbidden proof
escapes in the checked-in Lean sources.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEAN_DIR = REPO_ROOT / "lean"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_SOURCE_PATTERNS = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
)

_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.']*)")
_SECTION_RE = re.compile(r"^\s*(?:(?:@\[[^\]]*\]\s*)?(?:public\s+)?)section\b")
_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
_AXIOM_DEPS_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
_NO_AXIOMS_RE = re.compile(r"'([^']+)' does not depend on any axioms")
FORBIDDEN_OUTPUT_TOKENS = ("sorryAx", "Lean.ofReduceBool", "native_decide", "admit",
                           "implemented_by")


def _lean_sources(lean_dir: Path) -> list[Path]:
    return sorted((lean_dir / "Uniform").glob("*.lean"))


def discover_public_theorems(lean_dir: Path) -> list[str]:
    """Return fully qualified names of public theorem/lemma declarations."""
    names: list[str] = []
    for path in _lean_sources(lean_dir):
        stack: list[tuple[str, str]] = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if match := _NAMESPACE_RE.match(line):
                stack.append(("namespace", match.group(1)))
                continue
            if _SECTION_RE.match(line):
                stack.append(("section", ""))
                continue
            if match := _END_RE.match(line):
                if stack:
                    kind, name = stack.pop()
                    if kind == "namespace" and match.group(1) and name.split(".")[-1] != (
                        match.group(1).split(".")[-1]
                    ):
                        raise ValueError(
                            f"unbalanced namespace in {path}: end {match.group(1)} vs {name}"
                        )
                continue
            if match := _DECL_RE.match(line):
                namespaces = [name for kind, name in stack if kind == "namespace"]
                decl = match.group(1)
                names.append(".".join([*namespaces, decl]))
    return names


def scan_forbidden_tokens(lean_dir: Path) -> list[dict[str, object]]:
    """Scan checked-in Lean sources for forbidden proof escapes."""
    findings: list[dict[str, object]] = []
    for path in [*(_lean_sources(lean_dir)), lean_dir / "Uniform.lean"]:
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        for label, pattern in FORBIDDEN_SOURCE_PATTERNS:
            for match in pattern.finditer(text):
                line = text.count("\n", 0, match.start()) + 1
                findings.append(
                    {"file": str(path.relative_to(lean_dir)), "line": line, "token": label}
                )
    return findings


def _lake_env_and_path() -> tuple[dict[str, str], str | None]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        current = env.get("PATH", "")
        if str(elan_bin) not in current.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{current}" if current else str(elan_bin)
    return env, shutil.which("lake", path=env.get("PATH"))


def run_axiom_audit(lean_dir: Path, *, timeout: float = 300.0) -> dict[str, object]:
    """Run ``#print axioms`` for all public theorems and validate the output."""
    sources_findings = scan_forbidden_tokens(lean_dir)
    theorems = discover_public_theorems(lean_dir)
    if not theorems:
        return {
            "ok": False,
            "error": "no public theorems discovered",
            "theorem_count": 0,
            "source_findings": sources_findings,
        }
    if sources_findings:
        return {
            "ok": False,
            "error": "forbidden proof escape in Lean sources",
            "theorem_count": len(theorems),
            "source_findings": sources_findings,
        }

    env, lake = _lake_env_and_path()
    if lake is None:
        return {
            "ok": False,
            "error": "lake not found on PATH",
            "theorem_count": len(theorems),
            "source_findings": [],
        }

    audit_body = ["import Uniform", ""]
    audit_body.extend(f"#print axioms {name}" for name in theorems)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".lean", prefix=".uniform_axiom_audit_", dir=lean_dir,
            encoding="utf-8", newline="\n", delete=False,
        ) as handle:
            handle.write("\n".join(audit_body) + "\n")
            tmp_path = Path(handle.name)
        completed = subprocess.run(
            [lake, "env", "lean", str(tmp_path)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {
            "ok": False,
            "error": f"failed to run Lean audit: {exc}",
            "theorem_count": len(theorems),
            "source_findings": [],
        }
    finally:
        if tmp_path is not None:
            tmp_path.unlink(missing_ok=True)

    parsed: dict[str, list[str]] = {}
    for match in _AXIOM_DEPS_RE.finditer(completed.stdout):
        axioms = sorted(item.strip() for item in match.group(2).split(",") if item.strip())
        parsed[match.group(1)] = axioms
    for match in _NO_AXIOMS_RE.finditer(completed.stdout):
        parsed[match.group(1)] = []

    missing = [name for name in theorems if name not in parsed]
    disallowed = {
        name: sorted(set(axioms) - ALLOWED_AXIOMS)
        for name, axioms in parsed.items()
        if set(axioms) - ALLOWED_AXIOMS
    }
    output_text = f"{completed.stdout}\n{completed.stderr}"
    forbidden_output = [
        token for token in FORBIDDEN_OUTPUT_TOKENS if token in output_text
    ]
    ok = (
        completed.returncode == 0
        and not missing
        and not disallowed
        and not forbidden_output
    )
    return {
        "ok": ok,
        "returncode": completed.returncode,
        "theorem_count": len(theorems),
        "theorems": {name: parsed.get(name) for name in theorems},
        "missing": missing,
        "disallowed_axioms": disallowed,
        "forbidden_output": forbidden_output,
        "source_findings": [],
        "stdout": completed.stdout,
        "stderr": completed.stderr,
    }


LEAN_DIR = DEFAULT_LEAN_DIR


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, default=DEFAULT_LEAN_DIR)
    parser.add_argument("--json", dest="json_output", action="store_true")
    parser.add_argument("--timeout", type=float, default=300.0)
    args = parser.parse_args(argv)

    result = run_axiom_audit(args.lean_dir, timeout=args.timeout)
    if args.json_output:
        printable = {key: value for key, value in result.items() if key not in {"stdout", "stderr"}}
        print(json.dumps(printable, indent=2, sort_keys=True))
    else:
        if result["ok"]:
            print(
                f"PASS: {result['theorem_count']} public theorem(s) depend only on "
                f"{sorted(ALLOWED_AXIOMS)}"
            )
        else:
            print(f"FAIL: {result.get('error', 'axiom audit failed')}", file=sys.stderr)
            source_findings = result.get("source_findings")
            if isinstance(source_findings, list):
                for finding in source_findings:
                    if isinstance(finding, dict):
                        print(
                            f"  forbidden {finding.get('token')} at "
                            f"{finding.get('file')}:{finding.get('line')}",
                            file=sys.stderr,
                        )
            missing = result.get("missing")
            if isinstance(missing, list):
                for name in missing:
                    print(f"  missing #print axioms output: {name}", file=sys.stderr)
            disallowed = result.get("disallowed_axioms")
            if isinstance(disallowed, dict):
                for name, axioms in disallowed.items():
                    print(f"  {name}: disallowed axioms {axioms}", file=sys.stderr)
            forbidden_output = result.get("forbidden_output")
            if isinstance(forbidden_output, list):
                for token in forbidden_output:
                    print(f"  compiler output contained forbidden token: {token}", file=sys.stderr)
            stderr_text = result.get("stderr")
            if isinstance(stderr_text, str):
                print(stderr_text, file=sys.stderr)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

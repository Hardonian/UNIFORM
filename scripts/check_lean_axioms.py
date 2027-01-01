#!/usr/bin/env python3
"""Machine-checkable Lean 4 axiom gate for ALL UNIFORM Lean declarations.

Audits BOTH public theorems/lemmas AND private helpers (plus all definitions and
opaques) across every ``.lean`` file under ``lean/Uniform/``, ``lean/Uniform.lean``,
and ``lean/UniformTest/``. Fails unless:
  1. Zero forbidden proof escapes appear anywhere in the checked-in Lean sources.
  2. Zero custom ``axiom`` declarations exist in any audited module.
  3. Every declaration's kernel axiom footprint (via ``Lean.collectAxioms``) is a
     strict subset of ``{propext, Classical.choice, Quot.sound}``.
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
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEAN_DIR = REPO_ROOT / "lean"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_SOURCE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
)
FORBIDDEN_OUTPUT_TOKENS = (
    "sorryAx",
    "Lean.ofReduceBool",
    "ofReduceBool",
    "native_decide",
    "admit",
    "implemented_by",
)

_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public)\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.']*)")
_SECTION_RE = re.compile(r"^\s*(?:(?:@\[[^\]]*\]\s*)?(?:public\s+)?)section\b")
_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
_SUMMARY_MARKER = "UNIFORM_AXIOM_AUDIT_JSON:"


def _all_lean_sources(lean_dir: Path) -> list[Path]:
    """Return every checked-in ``.lean`` file under ``lean_dir`` (excluding ``.lake``)."""
    result: list[Path] = []
    for path in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        if path.name.startswith(".uniform_"):
            continue
        result.append(path)
    return result


def _lean_sources(lean_dir: Path) -> list[Path]:
    """Return all ``.lean`` files under ``lean/Uniform`` and ``lean/UniformTest``."""
    return _all_lean_sources(lean_dir)


def _module_name_of_path(lean_dir: Path, path: Path) -> str:
    rel = path.relative_to(lean_dir).with_suffix("")
    return ".".join(rel.parts)


def discover_public_theorems(lean_dir: Path) -> list[str]:
    """Return source-discovered theorem/lemma names across all checked-in Lean files."""
    names: list[str] = []
    for path in _all_lean_sources(lean_dir):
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
                    if (
                        kind == "namespace"
                        and match.group(1)
                        and name.split(".")[-1] != match.group(1).split(".")[-1]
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
    """Scan ALL checked-in Lean sources recursively for forbidden proof escapes."""
    findings: list[dict[str, object]] = []
    for path in _all_lean_sources(lean_dir):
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


def _discover_root_imports(lean_dir: Path) -> list[str]:
    """Return every top-level module needed so all .lean files are loaded in the env."""
    imports: list[str] = ["Uniform"]
    test_dir = lean_dir / "UniformTest"
    if test_dir.is_dir():
        for path in sorted(test_dir.rglob("*.lean")):
            if path.name.startswith(".uniform_"):
                continue
            mod = _module_name_of_path(lean_dir, path)
            # Only import UniformTest modules whose .olean exists (or built with UniformTest).
            olean = lean_dir / ".lake" / "build" / "lib" / "lean" / Path(*mod.split("."))
            if olean.with_suffix(".olean").exists():
                imports.append(mod)
    return imports


def _build_audit_lean_script(imports: list[str]) -> str:
    import_lines = "\n".join(f"import {mod}" for mod in imports)
    return f"""import Lean
{import_lines}

open Lean

private def allowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

#eval show MetaM Unit from do
  let env ← getEnv
  let mut auditedMods : Nat := 0
  let mut theoremNames : Array String := #[]
  let mut pubThms : Nat := 0
  let mut privThms : Nat := 0
  let mut privUserThms : Nat := 0
  let mut defsChecked : Nat := 0
  let mut customAxioms : Array String := #[]
  let mut disallowedEntries : Array (String × Json) := #[]
  let mut axiomCounts : Std.HashMap String Nat := {{}}
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    let root := modName.getRoot
    if root == `Uniform || root == `UniformTest then
      auditedMods := auditedMods + 1
      let modData := env.header.moduleData[idx]!
      for name in modData.constNames do
        if let some info := env.find? name then
          match info with
          | .axiomInfo _ =>
            customAxioms := customAxioms.push name.toString
          | .thmInfo _ =>
            if isPrivateName name then
              privThms := privThms + 1
              let base := name.getString!
              if !(base.startsWith "_proof_") then
                privUserThms := privUserThms + 1
            else
              theoremNames := theoremNames.push name.toString
              pubThms := pubThms + 1
            let axs ← collectAxioms name
            let bad := axs.filter (fun a => !allowedAxiom a)
            for a in axs do
              let s := a.toString
              axiomCounts := axiomCounts.insert s ((axiomCounts.getD s 0) + 1)
            if !bad.isEmpty then
              disallowedEntries := disallowedEntries.push
                (name.toString, Json.arr (bad.map (fun a => Json.str a.toString)))
          | .defnInfo _ | .opaqueInfo _ =>
            defsChecked := defsChecked + 1
            let axs ← collectAxioms name
            let bad := axs.filter (fun a => !allowedAxiom a)
            if !bad.isEmpty then
              disallowedEntries := disallowedEntries.push
                (name.toString, Json.arr (bad.map (fun a => Json.str a.toString)))
          | _ => pure ()
  let summary := Json.mkObj [
    ("modules_audited", auditedMods),
    ("theorems", Json.arr (theoremNames.map Json.str)),
    ("public_theorem_count", pubThms),
    ("private_theorem_count", privThms),
    ("private_user_theorem_count", privUserThms),
    ("theorem_count", pubThms + privThms),
    ("definition_count", defsChecked),
    ("custom_axioms", Json.arr (customAxioms.map Json.str)),
    ("disallowed_axioms", Json.mkObj disallowedEntries.toList),
    ("axiom_usage_counts", Json.mkObj (axiomCounts.toList.map fun (k, v) => (k, Json.num v)))
  ]
  IO.println s!"{_SUMMARY_MARKER}{{summary.compress}}"
"""


def run_axiom_audit(lean_dir: Path, *, timeout: float = 300.0) -> dict[str, Any]:
    """Audit forbidden tokens and kernel axioms across ALL public + private declarations."""
    all_files = _all_lean_sources(lean_dir)
    sources_findings = scan_forbidden_tokens(lean_dir)
    source_decl_count = len(discover_public_theorems(lean_dir))
    if not all_files:
        return {
            "ok": False,
            "error": "no .lean files discovered",
            "files_scanned": 0,
            "theorem_count": 0,
            "source_findings": sources_findings,
        }
    if sources_findings:
        return {
            "ok": False,
            "error": "forbidden proof escape in Lean sources",
            "files_scanned": len(all_files),
            "source_declaration_count": source_decl_count,
            "theorem_count": 0,
            "source_findings": sources_findings,
        }

    env, lake = _lake_env_and_path()
    if lake is None:
        return {
            "ok": False,
            "error": "lake not found on PATH",
            "files_scanned": len(all_files),
            "theorem_count": 0,
            "source_findings": [],
        }

    imports = _discover_root_imports(lean_dir)
    audit_src = _build_audit_lean_script(imports)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix=".uniform_axiom_audit_",
            dir=lean_dir,
            encoding="utf-8",
            newline="\n",
            delete=False,
        ) as handle:
            handle.write(audit_src)
            tmp_path = Path(handle.name)
        completed = subprocess.run(
            [lake, "env", "lean", tmp_path.name],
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
            "files_scanned": len(all_files),
            "theorem_count": 0,
            "source_findings": [],
        }
    finally:
        if tmp_path is not None:
            tmp_path.unlink(missing_ok=True)

    summary_payload: dict[str, Any] | None = None
    for line in completed.stdout.splitlines():
        if line.startswith(_SUMMARY_MARKER):
            summary_payload = json.loads(line[len(_SUMMARY_MARKER) :])
            break

    output_text = f"{completed.stdout}\n{completed.stderr}"
    forbidden_output = [token for token in FORBIDDEN_OUTPUT_TOKENS if token in output_text]

    if summary_payload is None:
        return {
            "ok": False,
            "error": "Lean axiom audit did not emit summary payload",
            "returncode": completed.returncode,
            "files_scanned": len(all_files),
            "source_findings": [],
            "forbidden_output": forbidden_output,
            "stdout": completed.stdout,
            "stderr": completed.stderr,
        }

    disallowed = summary_payload.get("disallowed_axioms", {})
    custom_axioms = summary_payload.get("custom_axioms", [])
    theorem_count = int(summary_payload.get("theorem_count", 0))
    modules_audited = int(summary_payload.get("modules_audited", 0))

    # Ensure every non-test .lean file (and every imported UniformTest module) was audited.
    expected_modules = sorted(
        _module_name_of_path(lean_dir, p)
        for p in all_files
        if p.relative_to(lean_dir).parts[0] != "UniformTest"
        or _module_name_of_path(lean_dir, p) in imports
    )
    unbuilt_test_modules = sorted(
        _module_name_of_path(lean_dir, p)
        for p in all_files
        if p.relative_to(lean_dir).parts[0] == "UniformTest"
        and _module_name_of_path(lean_dir, p) not in imports
    )

    ok = (
        completed.returncode == 0
        and theorem_count > 0
        and modules_audited >= len(expected_modules)
        and not disallowed
        and not custom_axioms
        and not forbidden_output
    )
    return {
        "ok": ok,
        "returncode": completed.returncode,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "files_scanned": len(all_files),
        "imports": imports,
        "modules_audited": modules_audited,
        "expected_modules": len(expected_modules),
        "unbuilt_test_modules": unbuilt_test_modules,
        "source_declaration_count": source_decl_count,
        "theorems": sorted(summary_payload.get("theorems", [])),
        "public_theorem_count": int(summary_payload.get("public_theorem_count", 0)),
        "private_theorem_count": int(summary_payload.get("private_theorem_count", 0)),
        "private_user_theorem_count": int(summary_payload.get("private_user_theorem_count", 0)),
        "theorem_count": theorem_count,
        "definition_count": int(summary_payload.get("definition_count", 0)),
        "axiom_usage_counts": summary_payload.get("axiom_usage_counts", {}),
        "custom_axioms": custom_axioms,
        "disallowed_axioms": disallowed,
        "forbidden_output": forbidden_output,
        "source_findings": [],
        "stdout": completed.stdout,
        "stderr": completed.stderr,
    }


LEAN_DIR = DEFAULT_LEAN_DIR


def _check_claims(doc: dict[str, Any], audit: dict[str, Any]) -> None:
    """Render only names already confirmed by the kernel, with lock-compatible options."""
    from scripts.check_statement_lock import _MARKER, _build_extractor_lean, _sha256_text
    from tools.uniform_cert.v2 import check_statements

    names = tuple(sorted({c["theorem"] for c in doc["claims"]}))
    if not names or any(
        name not in audit["theorems"]
        or not re.fullmatch(r"Uniform(?:\.[A-Za-z_][A-Za-z_0-9']*)+", name)
        for name in names
    ):
        raise ValueError("invalid or unknown claim name")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=DEFAULT_LEAN_DIR,
        input=_build_extractor_lean(names, ()),
        capture_output=True,
        text=True,
        encoding="utf8",
        timeout=300,
        check=True,
    )
    hashes = {}
    for line in proc.stdout.splitlines():
        if line.startswith(_MARKER):
            row = json.loads(line[len(_MARKER) :])
            if not row.get("missing"):
                hashes[row["name"]] = _sha256_text(
                    json.dumps([row["level_params"], row["canonical_type"]])
                )
    check_statements(doc, hashes)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, default=DEFAULT_LEAN_DIR)
    parser.add_argument("--json", dest="json_output", action="store_true")
    parser.add_argument("--timeout", type=float, default=300.0)
    args = parser.parse_args(argv)

    result = run_axiom_audit(args.lean_dir, timeout=args.timeout)
    if result["ok"] and args.lean_dir.resolve() == DEFAULT_LEAN_DIR.resolve():
        sys.path.insert(0, str(DEFAULT_LEAN_DIR.parent))
        from tools.uniform_cert.v2 import check_links

        errors = []
        for path in sorted(
            p
            for folder in ("certificates", "benchmarks/certs")
            for pattern in ("*.cert.json", "*.receipt.json")
            for p in (REPO_ROOT / folder).glob(pattern)
        ):
            try:
                doc = json.loads(path.read_text("utf8"))
                check_links(doc, result)
                if (
                    doc.get("schema_version") == "uniform-cert-v2"
                    and doc.get("status") == "LEAN_VERIFIED"
                ):
                    _check_claims(doc, result)
            except ValueError as exc:
                errors.append(f"{path.name}: {exc}")
        result["certificate_link_errors"] = errors
        if errors:
            result.update(ok=False, error=str(errors))
    if args.json_output:
        printable = {key: value for key, value in result.items() if key not in {"stdout", "stderr"}}
        print(json.dumps(printable, indent=2, sort_keys=True))
    else:
        if result["ok"]:
            print(
                f"PASS: {result['theorem_count']} kernel theorem(s) "
                f"({result['public_theorem_count']} public, "
                f"{result['private_theorem_count']} private incl. "
                f"{result['private_user_theorem_count']} named private helpers) + "
                f"{result['definition_count']} definition(s) across "
                f"{result['modules_audited']} module(s) / {result['files_scanned']} .lean file(s) "
                f"depend only on {sorted(ALLOWED_AXIOMS)}"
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
            for ax in result.get("custom_axioms", []):
                print(f"  custom axiom declared: {ax}", file=sys.stderr)
            disallowed = result.get("disallowed_axioms")
            if isinstance(disallowed, dict):
                for name, axioms in disallowed.items():
                    print(f"  {name}: disallowed axioms {axioms}", file=sys.stderr)
            for token in result.get("forbidden_output", []):
                print(f"  compiler output contained forbidden token: {token}", file=sys.stderr)
            stderr_text = result.get("stderr")
            if isinstance(stderr_text, str) and stderr_text.strip():
                print(stderr_text, file=sys.stderr)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

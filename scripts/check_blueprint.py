#!/usr/bin/env python3
"""Validate UNIFORM's leanblueprint TeX DAG and Lean declaration links.

Checks:
  1. Every ``\\uses{...}`` reference points to a defined ``\\label{...}``.
  2. The ``\\uses{...}`` dependency graph is strictly acyclic (a valid DAG).
  3. Every ``\\lean{...}`` declaration exists in the compiled Lean 4.36.0
     environment (when ``--skip-lean`` is not passed).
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
DEFAULT_BLUEPRINT_SRC = DEFAULT_LEAN_DIR / "blueprint" / "src"

_LABEL_RE = re.compile(r"\\label\{([^}]+)\}")
_USES_RE = re.compile(r"\\uses\{([^}]+)\}")
_LEAN_RE = re.compile(r"\\lean\{([^}]+)\}")
_ENV_BLOCK_RE = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition|example|remark)\}"
    r"(.*?)\\end\{\1\}",
    re.DOTALL,
)
_MARKER = "BLUEPRINT_DECL_CHECK:"


def parse_blueprint(src_dir: Path) -> dict[str, Any]:
    """Parse nodes, edges, and ``\\lean{...}`` declarations from blueprint TeX."""
    labels: set[str] = set()
    edges: dict[str, list[str]] = {}
    lean_decls: list[str] = []
    seen_decls: set[str] = set()

    for tex_path in sorted(src_dir.rglob("*.tex")):
        text = tex_path.read_text(encoding="utf-8")
        for match in _ENV_BLOCK_RE.finditer(text):
            body = match.group(2)
            lbl_match = _LABEL_RE.search(body)
            if lbl_match:
                lbl = lbl_match.group(1).strip()
                labels.add(lbl)
                uses_list: list[str] = []
                for um in _USES_RE.finditer(body):
                    for item in um.group(1).split(","):
                        dep = item.strip()
                        if dep:
                            uses_list.append(dep)
                edges[lbl] = uses_list
            for lm in _LEAN_RE.finditer(body):
                for item in lm.group(1).split(","):
                    decl = item.strip()
                    if decl and decl not in seen_decls:
                        seen_decls.add(decl)
                        lean_decls.append(decl)

    missing_labels: list[dict[str, str]] = []
    for node, deps in sorted(edges.items()):
        for dep in deps:
            if dep not in labels:
                missing_labels.append({"node": node, "missing_dep": dep})

    # Cycle detection via DFS
    state: dict[str, int] = {}
    cycles: list[list[str]] = []

    def dfs(u: str, path: list[str]) -> None:
        state[u] = 1
        for v in edges.get(u, []):
            if v not in labels:
                continue
            st = state.get(v, 0)
            if st == 1:
                idx = path.index(v)
                cycles.append([*path[idx:], v])
            elif st == 0:
                dfs(v, [*path, v])
        state[u] = 2

    for node in sorted(labels):
        if state.get(node, 0) == 0:
            dfs(node, [node])

    return {
        "node_count": len(labels),
        "edge_count": sum(len(v) for v in edges.values()),
        "lean_decl_count": len(lean_decls),
        "labels": sorted(labels),
        "edges": edges,
        "lean_decls": lean_decls,
        "missing_labels": missing_labels,
        "cycles": cycles,
    }


def _lake_env_and_path() -> tuple[dict[str, str], str | None]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        current = env.get("PATH", "")
        if str(elan_bin) not in current.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{current}" if current else str(elan_bin)
    return env, shutil.which("lake", path=env.get("PATH"))


def verify_lean_declarations(
    lean_dir: Path,
    decls: list[str],
    *,
    timeout: float = 300.0,
) -> dict[str, Any]:
    """Check every ``\\lean{...}`` declaration exists in the Lean environment."""
    env, lake = _lake_env_and_path()
    if lake is None:
        return {"ok": False, "error": "lake not found on PATH", "missing_decls": []}

    items = ", ".join(f"`{name}" for name in decls)
    src = f"""import Lean
import Uniform

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let decls : List Name := [{items}]
  let mut missing : Array String := #[]
  for d in decls do
    if (env.find? d).isNone then
      missing := missing.push d.toString
  let j := Json.mkObj [
    ("checked", decls.length),
    ("missing", Json.arr (missing.map Json.str))
  ]
  IO.println s!"{_MARKER}{{j.compress}}"
"""
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix=".uniform_blueprint_chk_",
            dir=lean_dir,
            encoding="utf-8",
            newline="\n",
            delete=False,
        ) as handle:
            handle.write(src)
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
        return {"ok": False, "error": f"Lean check failed: {exc}", "missing_decls": []}
    finally:
        if tmp_path is not None:
            tmp_path.unlink(missing_ok=True)

    if completed.returncode != 0:
        return {
            "ok": False,
            "error": f"Lean blueprint check exited with {completed.returncode}",
            "stderr": completed.stderr,
            "stdout": completed.stdout,
            "missing_decls": [],
        }

    for line in completed.stdout.splitlines():
        if line.startswith(_MARKER):
            payload = json.loads(line[len(_MARKER) :])
            missing = [str(m) for m in payload.get("missing", [])]
            return {
                "ok": not missing,
                "checked": int(payload.get("checked", 0)),
                "missing_decls": missing,
            }
    return {"ok": False, "error": "missing output marker from Lean check", "missing_decls": []}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, default=DEFAULT_LEAN_DIR)
    parser.add_argument("--blueprint-src", type=Path, default=DEFAULT_BLUEPRINT_SRC)
    parser.add_argument("--skip-lean", action="store_true")
    parser.add_argument("--json", dest="json_output", action="store_true")
    parser.add_argument("--timeout", type=float, default=300.0)
    args = parser.parse_args(argv)

    parsed = parse_blueprint(args.blueprint_src)
    lean_check: dict[str, Any] = {"ok": True, "checked": 0, "missing_decls": []}
    if not args.skip_lean:
        lean_check = verify_lean_declarations(
            args.lean_dir, parsed["lean_decls"], timeout=args.timeout
        )

    ok = (
        parsed["node_count"] > 0
        and not parsed["missing_labels"]
        and not parsed["cycles"]
        and bool(lean_check.get("ok"))
    )
    result = {
        "ok": ok,
        "node_count": parsed["node_count"],
        "edge_count": parsed["edge_count"],
        "lean_decl_count": parsed["lean_decl_count"],
        "missing_labels": parsed["missing_labels"],
        "cycles": parsed["cycles"],
        "missing_decls": lean_check.get("missing_decls", []),
    }
    if args.json_output:
        print(json.dumps(result, indent=2, sort_keys=True))
    elif ok:
        print(
            f"PASS: blueprint DAG valid ({result['node_count']} nodes, "
            f"{result['edge_count']} edges, {result['lean_decl_count']} Lean declarations verified)"
        )
    else:
        print("FAIL: blueprint validation failed", file=sys.stderr)
        print(json.dumps(result, indent=2, sort_keys=True), file=sys.stderr)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

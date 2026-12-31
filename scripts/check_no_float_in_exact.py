#!/usr/bin/env python3
"""AST auditor enforcing zero IEEE-754 float literals/coercions in exact-arithmetic modules."""

from __future__ import annotations

import argparse
import ast
import json
from collections.abc import Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent

EXACT_MODULE_PATHS: tuple[str, ...] = (
    "src/uniform_lab/rational.py",
    "src/uniform_lab/quitting.py",
    "src/uniform_lab/algebraic.py",
    "src/uniform_lab/elimination.py",
    "src/uniform_lab/bivariate.py",
    "src/uniform_lab/polytopes.py",
    "src/uniform_lab/proofs.py",
    "src/uniform_lab/cert_ops.py",
    "tools/uniform_cert/__init__.py",
    "tools/uniform_cert/numbers.py",
    "tools/uniform_cert/sturm.py",
    "tools/uniform_cert/verifier.py",
    "tools/uniform_cert/signing.py",
    "tools/uniform_cert/cli.py",
    "tools/uniform_interop/gambit_adapter.py",
    "tools/uniform_interop/openspiel_adapter.py",
    "tools/uniform_interop/bridge.py",
)

FORBIDDEN_MODULES: frozenset[str] = frozenset(
    {"numpy", "scipy", "decimal", "cmath", "statistics", "mpmath"}
)
EXACT_MATH_SYMBOLS: frozenset[str] = frozenset(
    {"gcd", "lcm", "isqrt", "comb", "perm", "factorial", "prod"}
)


@dataclass(frozen=True)
class FloatFinding:
    path: str
    line: int
    col: int
    kind: str
    detail: str


class _ExactAstVisitor(ast.NodeVisitor):
    def __init__(self, rel_path: str) -> None:
        self.rel_path = rel_path
        self.findings: list[FloatFinding] = []
        self._math_aliases: set[str] = set()
        self._fn_stack: list[str] = []

    def _add(self, node: ast.AST, kind: str, detail: str) -> None:
        self.findings.append(
            FloatFinding(
                path=self.rel_path,
                line=getattr(node, "lineno", 0),
                col=getattr(node, "col_offset", 0),
                kind=kind,
                detail=detail,
            )
        )

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self._fn_stack.append(node.name)
        self.generic_visit(node)
        self._fn_stack.pop()

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        self._fn_stack.append(node.name)
        self.generic_visit(node)
        self._fn_stack.pop()

    def visit_Constant(self, node: ast.Constant) -> None:
        if isinstance(node.value, float):
            self._add(node, "float_literal", f"IEEE-754 float literal {node.value!r}")
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        if isinstance(node.func, ast.Name) and node.func.id == "float":
            # Explicitly named display converters (`def to_float`) are permitted by boundary policy.
            if not (self._fn_stack and self._fn_stack[-1] == "to_float"):
                self._add(node, "float_call", "call to built-in float()")
        elif (
            isinstance(node.func, ast.Attribute)
            and isinstance(node.func.value, ast.Name)
            and node.func.value.id in self._math_aliases
            and node.func.attr not in EXACT_MATH_SYMBOLS
        ):
            self._add(
                node,
                "float_math_call",
                f"non-exact math.{node.func.attr}() call in exact module",
            )
        self.generic_visit(node)

    def visit_Import(self, node: ast.Import) -> None:
        for alias in node.names:
            root = alias.name.split(".")[0]
            if root in FORBIDDEN_MODULES:
                self._add(node, "forbidden_import", f"import of floating-point module '{root}'")
            elif root == "math":
                self._math_aliases.add(alias.asname or "math")
        self.generic_visit(node)

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        mod = (node.module or "").split(".")[0]
        if mod in FORBIDDEN_MODULES:
            self._add(node, "forbidden_import", f"from-import of floating-point module '{mod}'")
        elif mod == "math":
            for alias in node.names:
                if alias.name not in EXACT_MATH_SYMBOLS:
                    self._add(
                        node,
                        "forbidden_math_import",
                        f"non-exact 'from math import {alias.name}' in exact module",
                    )
        self.generic_visit(node)


def audit_file(path: Path, *, root: Path = REPO_ROOT) -> list[FloatFinding]:
    """Parse ``path`` and return any zero-float AST violations."""
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    try:
        rel = path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        rel = path.as_posix()
    visitor = _ExactAstVisitor(rel)
    visitor.visit(tree)
    return visitor.findings


def audit_paths(
    paths: Sequence[Path] | None = None,
    *,
    root: Path = REPO_ROOT,
) -> dict[str, Any]:
    """Run zero-float AST audit across exact-arithmetic modules."""
    target_paths = (
        [Path(p) for p in paths]
        if paths is not None
        else [root / rel for rel in EXACT_MODULE_PATHS if (root / rel).is_file()]
    )
    all_findings: list[FloatFinding] = []
    for p in target_paths:
        all_findings.extend(audit_file(p, root=root))
    return {
        "schema": "uniform.zero-float-audit/v1",
        "ok": len(all_findings) == 0,
        "files_checked": len(target_paths),
        "finding_count": len(all_findings),
        "findings": [asdict(f) for f in all_findings],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="AST auditor enforcing zero IEEE-754 floats in exact-arithmetic modules."
    )
    parser.add_argument("paths", nargs="*", help="Optional explicit file paths to audit.")
    parser.add_argument("--json", action="store_true", help="Emit JSON report.")
    args = parser.parse_args(argv)

    explicit = [Path(p) for p in args.paths] if args.paths else None
    report = audit_paths(explicit)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        print(
            f"[zero-float-audit] {status}: checked {report['files_checked']} files, "
            f"{report['finding_count']} findings."
        )
        for item in report["findings"]:
            print(
                f"  {item['path']}:{item['line']}:{item['col']} "
                f"[{item['kind']}] {item['detail']}"
            )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

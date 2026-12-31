#!/usr/bin/env python3
"""AST & lexical auditor enforcing zero IEEE-754 floats in exact Python and Rust modules."""

from __future__ import annotations

import argparse
import ast
import json
import re
from collections.abc import Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
ROOT = REPO_ROOT

EXCLUDED = {
    "src/uniform_lab/solver.py",
    "src/uniform_lab/solver_worker.py",
    "rust-scanner/src/main.rs",
}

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

    def visit_Constant(self, node: ast.Constant) -> None:
        if isinstance(node.value, float):
            self._add(node, "float_literal", f"IEEE-754 float literal {node.value!r}")
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        if isinstance(node.func, ast.Name) and node.func.id == "float":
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
    try:
        rel = path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        rel = path.as_posix()
    if path.suffix == ".rs":
        return [
            FloatFinding(rel, line, 0, "rust_token", issue) for line, issue in rust_issues(source)
        ]
    visitor = _ExactAstVisitor(rel)
    tree = ast.parse(source, filename=str(path))
    visitor.visit(tree)
    if rel.startswith(("src/uniform_lab/", "tools/uniform_cert/", "tools/uniform_interop/")):
        for line, issue in _strict_issues(tree):
            if issue == "floating literal" and any(
                f.line == line and f.kind == "float_literal" for f in visitor.findings
            ):
                continue
            visitor.findings.append(FloatFinding(rel, line, 0, "exact_arithmetic", issue))
    return visitor.findings


def audit_paths(
    paths: Sequence[Path] | None = None,
    *,
    root: Path = REPO_ROOT,
) -> dict[str, Any]:
    """Run zero-float AST audit across exact-arithmetic modules."""
    all_findings: list[FloatFinding] = []
    target_paths: list[Path] = []
    if paths is None:
        for directory, glob in (
            ("src/uniform_lab", "*.py"),
            ("tools/uniform_cert", "*.py"),
            ("tools/uniform_interop", "*.py"),
            ("rust-scanner/src", "*.rs"),
        ):
            files = sorted((root / directory).rglob(glob))
            if not files:
                all_findings.append(FloatFinding(directory, 0, 0, "missing", "missing sources"))
            target_paths.extend(p for p in files if p.relative_to(root).as_posix() not in EXCLUDED)
    else:
        target_paths = [Path(p) for p in paths]
    for p in target_paths:
        all_findings.extend(audit_file(p, root=root))
    return {
        "schema": "uniform.zero-float-audit/v1",
        "ok": len(all_findings) == 0,
        "files_checked": len(target_paths),
        "files": len(target_paths),
        "excluded": sorted(EXCLUDED),
        "finding_count": len(all_findings),
        "findings": [asdict(f) for f in all_findings],
    }


def python_issues(source: str) -> list[tuple[int, str]]:
    """Strict Python AST scan for floats, math imports, and unproven `/` divisions."""
    return _strict_issues(ast.parse(source))


def _strict_issues(tree: ast.Module) -> list[tuple[int, str]]:
    issues: list[tuple[int, str]] = []
    math_aliases = {"math"}
    floats = {"float"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            math_aliases.update(a.asname or a.name for a in node.names if a.name == "math")
        if isinstance(node, ast.ImportFrom):
            if node.module == "math":
                issues.append((node.lineno, "math import"))
            if node.module == "builtins":
                floats.update(a.asname or a.name for a in node.names if a.name == "float")
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            issues.append((node.lineno, "floating literal"))
        if isinstance(node, ast.Call) and (
            ast.unparse(node.func) in floats or getattr(node.func, "attr", None) == "float"
        ):
            issues.append((node.lineno, "float conversion"))
        if (
            isinstance(node, ast.Attribute)
            and isinstance(node.value, ast.Name)
            and node.value.id in math_aliases
        ):
            issues.append((node.lineno, "math attribute"))
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            if isinstance(node, ast.BinOp):
                if any(
                    isinstance(x, ast.Call) and ast.unparse(x.func) in {"Fraction", "Q"}
                    for x in (node.left, node.right)
                ):
                    continue
                left = ast.unparse(node.left)
                if left.startswith(("Path(", "Path.home()")) or left.split(" / ")[0] in {
                    "ROOT",
                    "directory",
                    "web_root",
                    "output",
                    "elan",
                }:
                    continue
                if isinstance(node.right, ast.Constant) and isinstance(node.right.value, str):
                    continue
            issues.append((node.lineno, "unproven exact division: " + ast.unparse(node)))
    return issues


# Rust lexical tokens. Skip quoted strings (including raw strings), character
# literals, line comments and nested block comments; retain line numbers.
TOKEN = re.compile(
    r"""//[^\n]*|/\*|\*/|(?:br|r)(?P<hash>\#*)".*?"(?P=hash)|(?:b|c)?"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|[A-Za-z_]\w*|\d[\d_]*(?:\.(?![.A-Za-z_])[\d_]*)?(?:[eE][+-]?[\d_]+)?(?:f32|f64)?|[^\s]""",
    re.S,
)


def rust_issues(source: str) -> list[tuple[int, str]]:
    """Lexical scan of Rust source for `f32`/`f64` and float literals outside comments/strings."""
    issues: list[tuple[int, str]] = []
    pos = 0
    while pos < len(source):
        token = TOKEN.search(source, pos)
        if not token:
            break
        text = token.group()
        pos = token.end()
        if text == "/*":
            depth = 1
            while depth:
                mark = re.search(r"/\*|\*/", source[pos:])
                if not mark:
                    return [*issues, (source.count("\n", 0, pos) + 1, "unterminated comment")]
                depth += 1 if mark.group() == "/*" else -1
                pos += mark.end()
        elif text in {"f32", "f64"} or (text[0].isdigit() and re.search(r"\.|[eE]|f32|f64", text)):
            issues.append((source.count("\n", 0, token.start()) + 1, "floating token " + text))
    return issues


def audit(root: Path = ROOT) -> dict[str, Any]:
    return audit_paths(root=root)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="AST & lexical auditor enforcing zero IEEE-754 floats in exact modules."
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
                f"  {item['path']}:{item['line']}:{item['col']} [{item['kind']}] {item['detail']}"
            )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

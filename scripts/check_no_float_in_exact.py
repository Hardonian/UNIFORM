"""Audit exact Python and Rust arithmetic. Solver timing and candidate screening are untrusted."""

from __future__ import annotations

import ast
import json
import re
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {
    "src/uniform_lab/solver.py",
    "src/uniform_lab/solver_worker.py",
    "rust-scanner/src/main.rs",
}


def python_issues(source: str) -> list[tuple[int, str]]:
    tree = ast.parse(source)
    issues: list[tuple[int, str]] = []
    math = {"math"}
    floats = {"float"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            math.update(a.asname or a.name for a in node.names if a.name == "math")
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
            and node.value.id in math
        ):
            issues.append((node.lineno, "math attribute"))
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            if isinstance(node, ast.BinOp):
                # Require an explicit exact operand, or a path join.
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
    findings: list[dict[str, Any]] = []
    count = 0
    for directory, suffix in (
        ("src/uniform_lab", "py"),
        ("tools/uniform_cert", "py"),
        ("rust-scanner/src", "rs"),
    ):
        files = sorted((root / directory).rglob("*." + suffix))
        if not files:
            findings.append({"file": directory, "issue": "missing sources"})
        for p in files:
            name = p.relative_to(root).as_posix()
            if name in EXCLUDED:
                continue
            count += 1
            check = python_issues if suffix == "py" else rust_issues
            for line, issue in check(p.read_text(encoding="utf-8")):
                findings.append({"file": name, "line": line, "issue": issue})
    return {"ok": not findings, "files": count, "findings": findings, "excluded": sorted(EXCLUDED)}


if __name__ == "__main__":
    report = audit()
    print(json.dumps(report, indent=2))
    raise SystemExit(int(not report["ok"]))

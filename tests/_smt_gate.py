"""Deterministic SMT solver & external proof-checker gating helpers for pytest."""

from __future__ import annotations

import os
from importlib.util import find_spec
from typing import Any

import pytest

from uniform_lab.solver import (
    TOOL_ENV_VARS,
    format_solver_diagnostics,
    preflight_solver_diagnostics,
    resolve_solver_binary,
)

ALLOW_MISSING_SMT: bool = False
REQUIRE_PROOFCHECK: bool = False


def configure_smt_gates(*, allow_missing_smt: bool, require_proofcheck: bool) -> None:
    global ALLOW_MISSING_SMT, REQUIRE_PROOFCHECK
    ALLOW_MISSING_SMT = allow_missing_smt
    REQUIRE_PROOFCHECK = require_proofcheck


def require_smt_solver(
    solver: str, *, require_python_binding: bool = False
) -> dict[str, Any]:
    """Ensure ``z3`` or ``cvc5`` is deterministically resolved; never silently skip."""
    diagnostics = preflight_solver_diagnostics((solver,))
    info = diagnostics[solver]
    ready = bool(info["python_binding"]) if require_python_binding else bool(info["available"])
    if ready:
        return info

    detail = format_solver_diagnostics(diagnostics)
    if require_python_binding and not info["python_binding"]:
        detail += f"\nNote: this test directly exercises the '{solver}' Python binding."
    allow_missing = ALLOW_MISSING_SMT or os.environ.get("UNIFORM_ALLOW_MISSING_SMT") == "1"
    if allow_missing:
        pytest.skip(detail)
    pytest.fail(
        f"{detail}\n"
        "Set UNIFORM_ALLOW_MISSING_SMT=1 or pass --allow-missing-smt to explicitly skip "
        "SMT tests when solvers are intentionally absent."
    )


def require_proofcheck_tools(
    *tools: str, require_cvc5_binding: bool = False
) -> dict[str, str]:
    """Resolve external proof-check binaries (cvc5, carcara, cadical, drat-trim)."""
    resolved: dict[str, str] = {}
    missing: list[str] = []
    errors: list[str] = []

    if require_cvc5_binding and find_spec("cvc5") is None:
        missing.append("python:cvc5 (install via `uv sync --extra solvers`)")

    for tool in tools:
        env_var = TOOL_ENV_VARS.get(tool)
        try:
            binary, _source = resolve_solver_binary(tool)
        except FileNotFoundError as exc:
            errors.append(str(exc))
            continue
        if binary is None:
            hint = f" (or set {env_var}=/path/to/{tool})" if env_var else ""
            missing.append(f"{tool}{hint}")
        else:
            resolved[tool] = binary

    if errors:
        pytest.fail("External proof-checker configuration error:\n  - " + "\n  - ".join(errors))

    if missing:
        msg = (
            "Missing external proof-checker tool(s): "
            + "; ".join(missing)
            + ". Pass --require-proofcheck or set UNIFORM_REQUIRE_PROOFCHECK=1 to enforce failure."
        )
        strict = REQUIRE_PROOFCHECK or os.environ.get("UNIFORM_REQUIRE_PROOFCHECK") == "1"
        if strict:
            pytest.fail(msg)
        pytest.skip(msg)

    return resolved

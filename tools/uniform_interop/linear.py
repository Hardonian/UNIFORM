"""External LP proposals plus exact rational certification for nonnegative variables."""

import importlib.util
import json
import shutil
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

from uniform_lab import confinement
from uniform_lab.elimination import gcd
from uniform_lab.exact_engine import exact
from uniform_lab.rational import parse_rational


class UnavailableSolver(RuntimeError):
    pass


def _external(name: str, a: list[list[Q]], b: list[Q], c: list[Q], integer: set[int]) -> str:
    def line(r: list[Q], rhs: Q | None = None) -> str:
        scale = rhs.denominator if rhs is not None else 1
        for value in r:
            scale *= value.denominator // gcd(scale, value.denominator)
        if scale.bit_length() > 4096:
            raise ValueError("row scale limit")
        terms = " ".join(f"{int(x * scale):+d} x{i}" for i, x in enumerate(r))
        return terms if rhs is None else terms + " <= " + str(int(rhs * scale))

    if name not in {"highs", "scip", "qsopt_ex", "soplex"}:
        raise UnavailableSolver(name)
    program = shutil.which(name)
    if name == "qsopt_ex" and not program:
        program = shutil.which("esolver")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp).joinpath("problem.lp")
        lines = [
            "Maximize",
            " obj: " + line(c),
            "Subject To",
            *(f" r{i}: " + line(r, b[i]) for i, r in enumerate(a)),
            "Bounds",
            *(f" x{i} >= 0" for i in range(len(c))),
        ]
        if integer and name in {"highs", "scip"}:
            lines.extend(["Generals", " ".join(f"x{i}" for i in sorted(integer))])
        path.write_text("\n".join([*lines, "End", ""]), encoding="ascii", newline="\n")
        if name == "highs" and importlib.util.find_spec("highspy"):
            cmd = [sys.executable, "-m", "uniform_lab.lp_worker", str(path)]
        elif not program:
            raise UnavailableSolver(name)
        else:
            cmd = [
                program,
                *{
                    "scip": ["-f"],
                    "soplex": ["--readmode=1", "--solvemode=2", "-X"],
                    "qsopt_ex": ["-L"],
                    "highs": [],
                }[name],
                str(path),
            ]
        result = confinement.run(cmd, timeout=60, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stderr[-1000:] or result.stdout[-1000:])
        return result.stdout[-4096:]


def solve(
    a: list[list[Q]],
    b: list[Q],
    c: list[Q],
    *,
    integers: tuple[int, ...] = (),
    backend: str = "rust",
    nodes: int = 256,
) -> dict[str, Any]:
    """Exact branch-and-bound. Only root LP infeasibility has a single Farkas proof."""
    a = [[parse_rational(x) for x in r] for r in a]
    b, c = list(map(parse_rational, b)), list(map(parse_rational, c))
    n = len(c)
    if (
        not n
        or not a
        or len(a) != len(b)
        or any(len(r) != n for r in a)
        or any(i < 0 or i >= n for i in integers)
    ):
        raise ValueError("dimensions")
    hint = "" if backend == "rust" else _external(backend, a, b, c, set(integers))
    incumbent: dict[str, Any] | None = None
    if hint.startswith("{"):
        proposal = json.loads(hint).get("proposal", [])
        x = [Q(q).limit_denominator(10**6) for q in proposal]
        if (
            len(x) == n
            and min(x) >= 0
            and all(x[i].denominator == 1 for i in integers)
            and all(
                sum(t * u for t, u in zip(x, r, strict=True)) <= bound
                for r, bound in zip(a, b, strict=True)
            )
        ):
            incumbent = {
                "status": "optimal",
                "x": list(map(str, x)),
                "value": str(sum(t * u for t, u in zip(x, c, strict=True))),
            }
    stack = [(a, b)]
    for step in range(nodes):
        if not stack:
            break
        lhs, rhs = stack.pop()
        answer = exact(dict(op="lp", a=lhs, b=rhs, c=c))
        if not integers or (step == 0 and answer["status"] == "infeasible"):
            return answer | {"backend": backend, "log": hint}
        if answer["status"] == "infeasible":
            continue
        if answer["status"] == "unbounded":
            raise ValueError("unbounded MILP relaxation")
        if incumbent and Q(incumbent["value"]) >= Q(answer["value"]):
            continue
        x = list(map(Q, answer["x"]))
        for i in integers:
            if x[i].denominator > 1:
                e = [Q(i == j) for j in range(n)]
                stack.extend(
                    [
                        (lhs + [e], rhs + [Q(int(x[i]))]),
                        (lhs + [[-t for t in e]], rhs + [Q(-int(x[i]) - 1)]),
                    ]
                )
                break
        else:
            incumbent = answer
    if stack:
        raise RuntimeError("MILP node budget exhausted")
    return (incumbent or {"status": "infeasible"}) | {"backend": backend, "log": hint}

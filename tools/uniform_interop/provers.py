"""Portable witness data, without claiming foreign-prover certification."""

import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

from tools.uniform_cert.sturm import QPoly, certify_sturm_interval, is_square_free, sturm_chain
from uniform_lab.rational import parse_rational


def render(cert: dict[str, Any], suffix: str, *, witness: dict[str, Any] | None = None) -> str:
    if suffix not in (".thy", ".v") or cert.get("schema_version") not in (
        "uniform-cert-v1",
        "uniform-cert-v2",
    ):
        raise ValueError("unsupported target or schema")
    hol = suffix == ".thy"
    digest = hashlib.sha256(
        json.dumps([cert, witness], sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    lines = [
        'theory UniformWitness imports Main "HOL.Rat" begin'
        if hol
        else "Require Import QArith List.\nImport ListNotations.\nOpen Scope Q_scope.",
        f"(* SHA256 {digest} *)",
    ]

    def rat(x: Any) -> Q:
        if isinstance(x, dict):
            return parse_rational(str(x["num"]) + "/" + str(x["den"]))
        return parse_rational(x)

    count = 0

    def emit(label: str, values: list[Q]) -> None:
        nonlocal count
        name = f"w{count}_{label}"
        count += 1
        if hol:
            expr = ", ".join(f"({q.numerator} / {q.denominator})" for q in values)
            lines.append(f'definition {name} :: "rat list" where "{name} = [{expr}]"')
        else:
            expr = "; ".join(f"({q.numerator} # {q.denominator})" for q in values)
            lines.append(f"Definition {name} : list Q := [{expr}].")

    def walk(x: Any, key: str = "") -> None:
        if isinstance(x, list):
            if key in ("lower", "upper", "probabilities") and all(isinstance(z, str) for z in x):
                emit(key, list(map(rat, x)))
            else:
                for child in x:
                    walk(child)
        elif isinstance(x, dict):
            if x.get("kind") == "rational":
                emit("rational", [rat(x)])
            elif x.get("kind") == "algebraic_sturm":
                p = QPoly(tuple(map(rat, x["poly_coeffs"])))
                lo, hi = map(rat, x["interval"])
                if not is_square_free(p) or certify_sturm_interval(p, lo, hi) != 1:
                    raise ValueError("invalid isolator")
                emit("interval", [lo, hi])
                for poly in sturm_chain(p):
                    emit("sturm", list(poly.coeffs))
                if "expr_coeffs" in x:
                    emit("expression", list(map(rat, x["expr_coeffs"])))
            else:
                for label, child in sorted(x.items()):
                    walk(child, label)

    walk(cert)
    walk(witness)
    if not count:
        raise ValueError("no rational data; supply a companion witness")
    return "\n".join(lines) + ("\nend\n" if hol else "\n")


def write(cert: dict[str, Any], path: Path, *, witness: dict[str, Any] | None = None) -> None:
    if path.suffix == ".thy" and path.stem != "UniformWitness":
        raise ValueError("Isabelle requires UniformWitness.thy")
    path.write_text(render(cert, path.suffix, witness=witness), encoding="utf8", newline="\n")

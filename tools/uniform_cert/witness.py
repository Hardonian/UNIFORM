"""Replay auxiliary v1 nonexistence proofs from hash-bound game metadata."""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from .numbers import parse_canonical_rational as q
from .sturm import QPoly, certify_sturm_interval, sign_variations, sturm_chain

CLAIMS = {
    "farkas": "No vector x satisfies all rows of A x <= b.",
    "sturm": "No two distinct real roots lie in the open interval.",
}


def verify_witness(doc: dict[str, Any]) -> None:
    game = doc["game_definition"]
    proof = game.get("metadata", {}).get("proof")
    claim = doc.get("nonexistence_claim", {})
    kind = claim.get("excluded_class")
    if proof is None and kind not in CLAIMS:
        return
    if (
        not isinstance(proof, dict)
        or kind not in CLAIMS
        or doc["certificate_kind"] != "nonexistence_certificate"
        or claim["statement"] != CLAIMS[kind]
    ):
        raise ValueError("invalid proof claim")
    if kind == "farkas":
        if set(proof) != {"matrix", "bounds", "multipliers"}:
            raise ValueError("invalid Farkas fields")
        a = [[q(x) for x in row] for row in proof["matrix"]]
        b = list(map(q, proof["bounds"]))
        weights = list(map(q, proof["multipliers"]))
        if not a or not a[0] or len(a) != len(weights) or len(a) != len(b) or min(weights) < 0:
            raise ValueError("invalid Farkas dimensions or negative weight")

        def dot(row: tuple[Fraction, ...] | list[Fraction]) -> Fraction:
            return sum((x * y for x, y in zip(weights, row, strict=True)), Fraction(0))

        if any(dot(col) != 0 for col in zip(*a, strict=True)):
            raise ValueError("nonzero weighted column")
        gap = -dot(b)
    else:
        if set(proof) != {"poly_coeffs", "interval", "chain", "variations", "count"}:
            raise ValueError("invalid Sturm fields")
        poly = QPoly(tuple(map(q, proof["poly_coeffs"])))
        lo, hi = map(q, proof["interval"])
        certify_sturm_interval(poly, lo, hi)
        seq = sturm_chain(poly)
        vs = proof["variations"]
        if (
            len(poly.coeffs) != len(proof["poly_coeffs"])
            or proof["chain"] != [list(map(str, p.coeffs)) for p in seq]
            or vs != [sign_variations(seq, x) for x in (lo, hi)]
            or any(type(n) is not int for n in vs)
            or type(proof["count"]) is not int
            or proof["count"] != vs[0] - vs[1]
        ):
            raise ValueError("Sturm chain or variation mismatch")
        gap = hi - lo
    if gap <= 0 or gap != q(doc["epsilon"]):
        raise ValueError("proof margin mismatch")

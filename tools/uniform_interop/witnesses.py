"""Exact auxiliary certificates. v1 stores the proof in game_definition.metadata."""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from tools.uniform_cert import (
    QPoly,
    canonical_game_hash,
    certify_sturm_interval,
    encode_rational,
    sturm_chain,
    verify_certificate,
)
from tools.uniform_cert.sturm import sign_variations
from tools.uniform_cert.witness import CLAIMS
from uniform_lab.proofs import FarkasCertificate
from uniform_lab.rational import parse_rational


def _derive(a: tuple[tuple[Fraction, ...], ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    """Fourier-Motzkin elimination, carrying the combination of original rows."""
    n = len(a)
    if not n or n != len(b) or not a[0] or any(len(row) != len(a[0]) for row in a):
        raise ValueError("expected rectangular matrix and matching bounds")
    if n > 256:
        raise ValueError("supply multipliers for more than 256 inequalities")
    rows = [(*row, b[i], *(Fraction(i == j) for j in range(n))) for i, row in enumerate(a)]
    for _ in range(len(a[0])):
        pos = [r for r in rows if r[0] > 0]
        neg = [r for r in rows if r[0] < 0]
        rows = [r[1:] for r in rows if r[0] == 0]
        if (len(rows) + len(pos) * len(neg)) * (n + len(a[0])) > 250_000:
            raise ValueError("elimination budget exceeded, supply multipliers")
        for p in pos:
            for m in neg:
                rows.append(tuple(p[0] * y - m[0] * x for x, y in zip(p[1:], m[1:], strict=True)))
    for row in rows:
        if row[0] < 0:
            return row[1:]
    raise ValueError("feasible system has no Farkas contradiction")


def farkas(data: dict[str, Any]) -> FarkasCertificate:
    if "dominance" in data:
        # A best-response belief y would satisfy (alternative-target)y <= 0,
        # y >= 0 and sum(y)=1. Infeasibility proves strict mixed dominance.
        target = list(map(parse_rational, data["dominance"]["target"]))
        n = len(target)
        rows = [
            [parse_rational(x) - y for x, y in zip(row, target, strict=True)]
            for row in data["dominance"]["alternatives"]
        ]
        rows.extend([[Fraction(-int(i == j)) for i in range(n)] for j in range(n)])
        data = {**data, "matrix": rows + [[1] * n, [-1] * n], "bounds": [0] * len(rows) + [1, -1]}
    a = tuple(tuple(map(parse_rational, row)) for row in data["matrix"])
    b = tuple(map(parse_rational, data["bounds"]))
    w = tuple(map(parse_rational, data["multipliers"])) if "multipliers" in data else _derive(a, b)
    cert = FarkasCertificate(a, b, w)
    ok, why = cert.verify()
    if not ok or not a[0]:
        raise ValueError(why)
    return cert


def export(kind: str, data: dict[str, Any]) -> dict[str, Any]:
    if kind == "farkas":
        witness = farkas(data)
        gap = -sum(
            (x * y for x, y in zip(witness.bounds, witness.multipliers, strict=True)), Fraction(0)
        )
        proof = {
            "matrix": [list(map(encode_rational, r)) for r in witness.matrix],
            "bounds": list(map(encode_rational, witness.bounds)),
            "multipliers": list(map(encode_rational, witness.multipliers)),
        }
    elif kind == "sturm":
        poly = QPoly(tuple(map(parse_rational, data["poly_coeffs"])))
        lo, hi = map(parse_rational, data["interval"])
        count = certify_sturm_interval(poly, lo, hi)
        seq = sturm_chain(poly)
        proof = {
            "poly_coeffs": list(map(encode_rational, poly.coeffs)),
            "interval": list(map(encode_rational, [lo, hi])),
            "chain": [list(map(str, p.coeffs)) for p in seq],
            "variations": [sign_variations(seq, x) for x in (lo, hi)],
            "count": count,
        }
        gap = hi - lo
    else:
        raise ValueError("expected farkas or sturm")
    game = {"family": "stochastic_normal_form", "players": 1, "metadata": {"proof": proof}}
    digest = canonical_game_hash(game)
    doc = {
        "schema_version": "uniform-cert-v1",
        "certificate_id": f"{kind}-{digest[:16]}",
        "game_family": game["family"],
        "game_definition": game,
        "game_hash_sha256": digest,
        "payoff_semantics": "expected_average",
        "certificate_kind": "nonexistence_certificate",
        "epsilon": encode_rational(gap),
        "nonexistence_claim": {
            "excluded_class": kind,
            "statement": CLAIMS[kind],
            "threshold_epsilon": encode_rational(gap),
        },
        "provenance": {
            "verification_status": "ORACLE_VERIFIED",
            "axiom_gate_status": "oracle_only_unformalized",
            "uniform_git_commit": "unknown",
            "lean_toolchain": "leanprover/lean4:v4.36.0",
            "notes": "Auxiliary proof threshold is the contradiction margin or interval width.",
        },
    }
    result = verify_certificate(doc)
    if not result.ok:
        raise ValueError(result.errors)
    return doc

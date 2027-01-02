"""Canonical JSON encoding/decoding for exact rationals and Sturm algebraic numbers.

Strict guarantees:
  - IEEE-754 floats are unconditionally rejected everywhere.
  - Rationals must be in canonical lowest terms (``den > 0``, ``gcd(|num|, den) == 1``,
    no leading zeros, exact decimal integer strings).
  - Sturm real-algebraic numbers must have ``square_free == True``, ``sign_changes == 1``,
    and pass independent pure-Fraction Sturm certification.
"""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from fractions import Fraction
from typing import Any, TypeAlias

from .sturm import QPoly, RealAlgebraicNumber, SturmCertificateError, certify_sturm_interval

ExactNumber: TypeAlias = Fraction | RealAlgebraicNumber

_INT_RE = re.compile(r"^-?(0|[1-9][0-9]*)$")
_POS_INT_RE = re.compile(r"^[1-9][0-9]*$")


class NumberFormatError(ValueError):
    """Raised on non-canonical rationals, floats, or malformed algebraic encodings."""


def reject_floats(obj: Any, path: str = "$") -> None:
    """Recursively reject any Python ``float`` anywhere inside a JSON object."""
    if isinstance(obj, float):
        raise NumberFormatError(f"IEEE-754 float forbidden at {path}: {obj!r}")
    if isinstance(obj, Mapping):
        for key, value in obj.items():
            reject_floats(value, f"{path}.{key}")
    elif isinstance(obj, list | tuple):
        for idx, value in enumerate(obj):
            reject_floats(value, f"{path}[{idx}]")


def encode_rational(value: Fraction | int) -> dict[str, str]:
    """Encode an exact ``Fraction`` or ``int`` into canonical ``uniform-cert-v1`` JSON."""
    if isinstance(value, bool) or isinstance(value, float):
        raise NumberFormatError(f"expected Fraction or int, got {type(value).__name__}")
    frac = Fraction(value)
    return {"kind": "rational", "num": str(frac.numerator), "den": str(frac.denominator)}


def parse_canonical_rational(obj: Any, *, field: str = "rational") -> Fraction:
    """Parse and strictly validate a canonical ``{"kind": "rational", "num", "den"}``."""
    if not isinstance(obj, Mapping):
        raise NumberFormatError(f"{field}: expected mapping, got {type(obj).__name__}")
    if obj.get("kind") != "rational":
        raise NumberFormatError(f"{field}: expected kind='rational', got {obj.get('kind')!r}")
    extra = set(obj.keys()) - {"kind", "num", "den"}
    if extra:
        raise NumberFormatError(f"{field}: unexpected keys {sorted(extra)}")
    num_s = obj.get("num")
    den_s = obj.get("den")
    if not isinstance(num_s, str) or not _INT_RE.fullmatch(num_s):
        raise NumberFormatError(f"{field}.num must be canonical integer string, got {num_s!r}")
    if not isinstance(den_s, str) or not _POS_INT_RE.fullmatch(den_s):
        raise NumberFormatError(
            f"{field}.den must be canonical positive integer string, got {den_s!r}"
        )
    if num_s == "-0":
        raise NumberFormatError(f"{field}.num must not be '-0'")
    if max(len(num_s.lstrip("-")), len(den_s)) > 1234:
        raise NumberFormatError("integer exceeds 4096-bit limit")
    num = int(num_s)
    den = int(den_s)
    if max(num.bit_length(), den.bit_length()) > 4096:
        raise NumberFormatError("integer exceeds 4096-bit limit")
    if Fraction(num, den).denominator != den:
        raise NumberFormatError(f"{field}: non-canonical fraction {num}/{den}")
    return Fraction(num, den)


def encode_algebraic_sturm(
    poly_coeffs: Sequence[Fraction | int],
    interval: tuple[Fraction | int, Fraction | int],
    *,
    expr_coeffs: Sequence[Fraction | int] | None = None,
) -> dict[str, Any]:
    """Certify and encode a P5 Sturm-isolated real-algebraic number."""
    poly = QPoly(tuple(Fraction(c) for c in poly_coeffs))
    lo, hi = Fraction(interval[0]), Fraction(interval[1])
    count = certify_sturm_interval(poly, lo, hi)
    payload: dict[str, Any] = {
        "kind": "algebraic_sturm",
        "poly_coeffs": [encode_rational(c) for c in poly.coeffs],
        "interval": [encode_rational(lo), encode_rational(hi)],
        "sign_changes": count,
        "square_free": True,
    }
    if expr_coeffs is not None:
        expr = QPoly(tuple(Fraction(c) for c in expr_coeffs)) % poly.monic()
        payload["expr_coeffs"] = [encode_rational(c) for c in expr.coeffs]
    return payload


def decode_exact_number(obj: Any, *, field: str = "number") -> ExactNumber:
    """Decode either a canonical rational or a certified P5 Sturm algebraic number."""
    if not isinstance(obj, Mapping):
        raise NumberFormatError(f"{field}: expected exact number object, got {type(obj).__name__}")
    kind = obj.get("kind")
    if kind == "rational":
        return parse_canonical_rational(obj, field=field)
    if kind == "algebraic_sturm":
        return _decode_algebraic_sturm(obj, field=field)
    raise NumberFormatError(f"{field}: unknown exact number kind {kind!r}")


def _decode_algebraic_sturm(obj: Mapping[str, Any], *, field: str) -> RealAlgebraicNumber:
    allowed = {"kind", "poly_coeffs", "interval", "sign_changes", "square_free", "expr_coeffs"}
    extra = set(obj.keys()) - allowed
    if extra:
        raise NumberFormatError(f"{field}: unexpected keys {sorted(extra)}")
    if obj.get("square_free") is not True:
        raise SturmCertificateError(f"{field}: square_free must be true")
    if obj.get("sign_changes") != 1 or isinstance(obj.get("sign_changes"), bool):
        raise SturmCertificateError(
            f"{field}: sign_changes must be integer 1, got {obj.get('sign_changes')!r}"
        )
    for key in ("poly_coeffs", "expr_coeffs"):
        if isinstance(obj.get(key), list) and len(obj[key]) > 65:
            raise NumberFormatError("degree limit 64")
    raw_coeffs = obj.get("poly_coeffs")
    if not isinstance(raw_coeffs, list) or len(raw_coeffs) < 2:
        raise SturmCertificateError(f"{field}.poly_coeffs must be a list of >= 2 rationals")
    coeffs = tuple(
        parse_canonical_rational(c, field=f"{field}.poly_coeffs[{i}]")
        for i, c in enumerate(raw_coeffs)
    )
    if coeffs[-1] == 0:
        raise SturmCertificateError(f"{field}.poly_coeffs leading coefficient must be nonzero")
    raw_interval = obj.get("interval")
    if not isinstance(raw_interval, list) or len(raw_interval) != 2:
        raise SturmCertificateError(f"{field}.interval must be [lo, hi]")
    lo = parse_canonical_rational(raw_interval[0], field=f"{field}.interval[0]")
    hi = parse_canonical_rational(raw_interval[1], field=f"{field}.interval[1]")
    poly = QPoly(coeffs)
    certify_sturm_interval(poly, lo, hi)
    if "expr_coeffs" in obj:
        raw_expr = obj["expr_coeffs"]
        if not isinstance(raw_expr, list) or not raw_expr:
            raise SturmCertificateError(f"{field}.expr_coeffs must be a non-empty list")
        expr_coeffs = tuple(
            parse_canonical_rational(c, field=f"{field}.expr_coeffs[{i}]")
            for i, c in enumerate(raw_expr)
        )
        expr = QPoly(expr_coeffs)
    else:
        expr = QPoly.variable()
    return RealAlgebraicNumber(poly, lo, hi, expr)


def exact_zero() -> Fraction:
    return Fraction(0)


def exact_one() -> Fraction:
    return Fraction(1)


def exact_add(a: ExactNumber, b: ExactNumber) -> ExactNumber:
    return a + b


def exact_sub(a: ExactNumber, b: ExactNumber) -> ExactNumber:
    return a - b


def exact_mul(a: ExactNumber, b: ExactNumber) -> ExactNumber:
    return a * b


def exact_div(a: ExactNumber, b: ExactNumber) -> ExactNumber:
    if isinstance(b, RealAlgebraicNumber):
        return a * b.inverse()
    return a / Fraction(b)


def exact_max(values: Sequence[ExactNumber]) -> ExactNumber:
    if not values:
        raise ValueError("exact_max requires at least one value")
    best = values[0]
    for item in values[1:]:
        if item > best:
            best = item
    return best


def exact_sum(values: Sequence[ExactNumber]) -> ExactNumber:
    acc: ExactNumber = Fraction(0)
    for item in values:
        acc = acc + item
    return acc


def exact_prod(values: Sequence[ExactNumber]) -> ExactNumber:
    acc: ExactNumber = Fraction(1)
    for item in values:
        acc = acc * item
    return acc


def exact_str(value: ExactNumber) -> str:
    if isinstance(value, Fraction):
        return (
            f"{value.numerator}/{value.denominator}"
            if value.denominator != 1
            else str(value.numerator)
        )
    return (
        f"Alg(poly={[str(c) for c in value.poly.coeffs]}, "
        f"interval=[{value.lo}, {value.hi}], expr={[str(c) for c in value.expr.coeffs]})"
    )

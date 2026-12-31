"""Strict rational parsing and JSON conversion.

Floating-point input is deliberately rejected.  Exact certificates must not silently
inherit a binary rounding error from JSON.
"""

from __future__ import annotations

from fractions import Fraction
from typing import TypeAlias

Q: TypeAlias = Fraction


def _bounded(value: Fraction) -> Fraction:
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > 4096:
        raise ValueError("integer exceeds 4096-bit limit")
    return value


def parse_rational(value: object, *, field: str = "value") -> Q:
    """Parse a Fraction, integer, or ``a/b`` decimal-free string exactly."""

    if isinstance(value, Fraction):
        return _bounded(value)
    if isinstance(value, bool):
        raise TypeError(f"{field}: booleans are not rational numbers")
    if isinstance(value, int):
        return _bounded(Fraction(value))
    if isinstance(value, float):
        raise TypeError(f"{field}: floating-point JSON is forbidden; use a string fraction")
    if not isinstance(value, str):
        raise TypeError(f"{field}: expected integer or rational string, got {type(value).__name__}")
    if len(value) > 2470:
        raise ValueError("rational input too long")
    text = value.strip()
    if not text or any(ch in text.lower() for ch in (".", "e")):
        raise ValueError(f"{field}: expected an integer or a/b, got {value!r}")
    try:
        return _bounded(Fraction(text))
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"{field}: invalid rational {value!r}") from exc


def rational_text(value: Q) -> str:
    """Return a stable, machine-readable representation."""

    return (
        str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"
    )


def rational_object(value: Q) -> dict[str, int]:
    """Return the deterministic ``num``/``den`` JSON witness object for a rational."""
    return {"num": value.numerator, "den": value.denominator}


def parse_rational_object(value: object, *, field: str = "value") -> Q:
    """Parse a strict ``{"num": int, "den": int}`` rational witness object."""
    if not isinstance(value, dict) or set(value.keys()) != {"num", "den"}:
        raise ValueError(f"{field}: expected an object with exactly 'num' and 'den' keys")
    num = value["num"]
    den = value["den"]
    if isinstance(num, bool) or not isinstance(num, int):
        raise TypeError(f"{field}.num: expected an integer")
    if isinstance(den, bool) or not isinstance(den, int):
        raise TypeError(f"{field}.den: expected an integer")
    if den == 0:
        raise ValueError(f"{field}.den: denominator must be non-zero")
    if den < 0:
        raise ValueError(f"{field}.den: denominator must be positive")
    return _bounded(Fraction(num, den))


def rational_object_text(value: Q) -> str:
    """Return a deterministic single-line JSON rendering of ``rational_object``."""
    import json

    return json.dumps(rational_object(value), sort_keys=True, separators=(",", ":"))


def vector(values: object, *, length: int | None = None, field: str = "vector") -> tuple[Q, ...]:
    if not isinstance(values, list):
        raise TypeError(f"{field}: expected a JSON array")
    result = tuple(parse_rational(value, field=f"{field}[{i}]") for i, value in enumerate(values))
    if length is not None and len(result) != length:
        raise ValueError(f"{field}: expected {length} entries, got {len(result)}")
    return result

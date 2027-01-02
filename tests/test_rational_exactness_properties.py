"""Property and fixture-sweep tests for exact rational JSON round-trips.

Completes the P2 exact-arithmetic property-testing item in
``docs/SAFE_OPTIMIZATION_ROADMAP.md``: asserts lossless ``rational_object`` /
``parse_rational_object`` and ``rational_text`` / ``parse_rational`` round-trips
across randomized ``Fraction`` values and every checked-in example JSON fixture,
as well as strict rejection of floats, NaN/Infinity, booleans, and zero/negative
denominators.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from hypothesis import given
from hypothesis import strategies as st

from uniform_lab.io import load_json
from uniform_lab.rational import (
    parse_rational,
    parse_rational_object,
    rational_object,
    rational_object_text,
    rational_text,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def _collect_rationals_from_json(node: Any) -> list[Fraction]:
    """Recursively collect every exact integer/fraction/num-den value in a JSON tree."""
    found: list[Fraction] = []
    if isinstance(node, bool):
        return found
    if isinstance(node, int):
        found.append(Fraction(node))
    elif isinstance(node, dict):
        if set(node.keys()) == {"num", "den"} and isinstance(node["num"], (int, str)):
            try:
                num = int(node["num"])
                den = int(node["den"])
                if den > 0:
                    found.append(Fraction(num, den))
            except (ValueError, TypeError):
                pass
        else:
            for val in node.values():
                found.extend(_collect_rationals_from_json(val))
    elif isinstance(node, list):
        for item in node:
            found.extend(_collect_rationals_from_json(item))
    elif isinstance(node, str) and "/" in node and " " not in node:
        parts = node.split("/")
        if len(parts) == 2:
            try:
                num = int(parts[0])
                den = int(parts[1])
                if den > 0:
                    found.append(Fraction(num, den))
            except ValueError:
                pass
    return found


@given(
    num=st.integers(min_value=-10**18, max_value=10**18),
    den=st.integers(min_value=1, max_value=10**18),
)
def test_rational_object_json_roundtrip_hypothesis(num: int, den: int) -> None:
    q = Fraction(num, den)
    obj = rational_object(q)
    assert obj == {"num": q.numerator, "den": q.denominator}
    assert parse_rational_object(obj) == q

    dumped = rational_object_text(q)
    assert dumped == json.dumps({"den": q.denominator, "num": q.numerator}, separators=(",", ":"))
    reloaded = json.loads(dumped)
    assert parse_rational_object(reloaded) == q

    text = rational_text(q)
    assert parse_rational(text) == q


def test_all_example_json_rationals_roundtrip_losslessly() -> None:
    example_files = sorted(REPO_ROOT.glob("examples/**/*.json"))
    assert example_files, "expected checked-in example JSON files"
    total_checked = 0
    for path in example_files:
        payload = load_json(path)
        rationals = _collect_rationals_from_json(payload)
        for q in rationals:
            assert parse_rational_object(json.loads(rational_object_text(q))) == q
            assert parse_rational(rational_text(q)) == q
            total_checked += 1
    assert total_checked > 50, f"expected >50 rationals across examples, checked {total_checked}"


@pytest.mark.parametrize(
    "bad",
    [
        0.5,
        1.0,
        math.nan,
        math.inf,
        -math.inf,
        True,
        False,
    ],
)
def test_parse_rational_rejects_floats_and_booleans(bad: object) -> None:
    with pytest.raises(TypeError):
        parse_rational(bad)


@pytest.mark.parametrize(
    "bad_str",
    ["", "   ", "0.5", "1e-3", "1E2", "1/0", "NaN", "Infinity", "abc"],
)
def test_parse_rational_rejects_decimal_scientific_and_zero_den(bad_str: str) -> None:
    with pytest.raises(ValueError):
        parse_rational(bad_str)


@pytest.mark.parametrize(
    ("bad_obj", "exc_type"),
    [
        ({"num": 1, "den": 0}, ValueError),
        ({"num": 1, "den": -2}, ValueError),
        ({"num": 1}, ValueError),
        ({"num": 1, "den": 2, "extra": 3}, ValueError),
        ({"num": True, "den": 1}, TypeError),
        ({"num": 1, "den": False}, TypeError),
        ({"num": 1.0, "den": 2}, TypeError),
        ({"num": 1, "den": 2.0}, TypeError),
    ],
)
def test_parse_rational_object_validation(
    bad_obj: dict[str, object], exc_type: type[Exception]
) -> None:
    with pytest.raises(exc_type):
        parse_rational_object(bad_obj)

import json
from fractions import Fraction
from pathlib import Path

import pytest

from uniform_lab.algebraic import (
    AlgebraicField,
    RationalPolynomial,
    certify_algebraic_profile,
    isolate_real_roots,
    load_algebraic_profile,
    roots_in_open_interval,
)
from uniform_lab.io import load_quitting_game

ROOT = Path(__file__).parents[1]


def test_sturm_isolation_and_exact_field_arithmetic() -> None:
    polynomial = RationalPolynomial.from_values([-2, 0, 1])
    assert roots_in_open_interval(polynomial, Fraction(1), Fraction(2)) == 1
    field = AlgebraicField(polynomial, Fraction(1), Fraction(2), "a")
    a = field.generator
    assert a * a == 2
    assert 1 < a < 2
    assert (a + 1) / (a + 1) == 1


def test_root_interval_rejects_multiple_roots_and_endpoint_roots() -> None:
    polynomial = RationalPolynomial.from_values([-1, 0, 1])
    with pytest.raises(ValueError, match="exactly one root"):
        AlgebraicField(polynomial, Fraction(-2), Fraction(2))
    with pytest.raises(ValueError, match="endpoints"):
        AlgebraicField(polynomial, Fraction(1), Fraction(2))


def test_exact_solan_vieille_algebraic_period_two_certificate() -> None:
    game = load_quitting_game(ROOT / "examples" / "solan_vieille_2002.json")
    data = json.loads(
        (ROOT / "examples" / "profiles" / "solan_vieille_period2_exact_algebraic.json").read_text(
            encoding="utf-8"
        )
    )
    field, profile = load_algebraic_profile(game, data)
    certificate = certify_algebraic_profile(game, field, profile)
    assert certificate.exact_equilibrium_in_scope
    payload = certificate.to_dict()
    assert payload["generator"]["root_count_in_open_interval"] == 1
    assert payload["exact_equilibrium_in_scope"] is True


def test_isolate_real_roots_and_decimal_approx() -> None:
    # x^2 - 2 = 0 has roots -sqrt(2) and +sqrt(2)
    poly = RationalPolynomial.from_values([-2, 0, 1])
    intervals = isolate_real_roots(poly)
    assert len(intervals) == 2
    assert intervals[0][0] < -1 < intervals[0][1]
    assert intervals[1][0] < 1 < intervals[1][1]

    # Construct field from root index 1 (+sqrt(2))
    field = AlgebraicField.from_root_index(poly, root_index=1, symbol="sqrt2")
    elem = field.generator
    approx = elem.to_decimal_approx(decimals=6)
    assert approx.startswith("1.41421")


def test_refine_interval_honours_width_for_an_exact_rational_root() -> None:
    # 2x - 1 has the rational root 1/2, which is the midpoint of the initial interval.
    field = AlgebraicField(RationalPolynomial.from_values([-1, 2]), Fraction(0), Fraction(1))
    max_width = Fraction(1, 10)

    lower, upper = field.refine_interval(max_width)

    assert upper - lower < max_width
    assert lower < Fraction(1, 2) < upper
    assert roots_in_open_interval(field.polynomial, lower, upper) == 1
    assert field.polynomial.evaluate(lower) != 0
    assert field.polynomial.evaluate(upper) != 0


def test_refine_interval_rejects_nonpositive_width() -> None:
    field = AlgebraicField(RationalPolynomial.from_values([-2, 0, 1]), Fraction(1), Fraction(2))
    with pytest.raises(ValueError, match="max_width"):
        field.refine_interval(Fraction(0))
    with pytest.raises(ValueError, match="max_width"):
        field.refine_interval(Fraction(-1, 4))


def test_isolate_real_roots_clusters_rational_roots_disjointly() -> None:
    # (x - 1/2)(x - 1/4)(x - 1/8): dyadic rational roots that collide with bisection midpoints.
    poly = RationalPolynomial.from_values([1])
    for root in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)):
        poly = poly * RationalPolynomial.from_values([-root, 1])

    intervals = isolate_real_roots(poly)

    assert len(intervals) == 3
    for lower, upper in intervals:
        assert lower < upper
        assert roots_in_open_interval(poly, lower, upper) == 1
        assert poly.evaluate(lower) != 0
        assert poly.evaluate(upper) != 0
    for (_, previous_upper), (next_lower, _) in zip(intervals, intervals[1:], strict=False):
        assert previous_upper <= next_lower
    ordered = (Fraction(1, 8), Fraction(1, 4), Fraction(1, 2))
    assert intervals[0][0] < ordered[0] < intervals[0][1]
    assert intervals[1][0] < ordered[1] < intervals[1][1]
    assert intervals[2][0] < ordered[2] < intervals[2][1]

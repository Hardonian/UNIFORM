import json
from fractions import Fraction
from pathlib import Path

import pytest
from hypothesis import given
from hypothesis import strategies as st

from tools.uniform_cert import parse_canonical_rational, verify_certificate
from tools.uniform_interop.gambit_adapter import export_nfg, parse_nfg
from tools.uniform_interop.openspiel_adapter import rescale_unnormalized_values
from uniform_lab.elimination import MultivariatePolynomial as Poly
from uniform_lab.elimination import resultant
from uniform_lab.rational import parse_rational


def test_limits():
    for x in (1 << 4096, "1e9999999", "1/" + "9" * 1500):
        with pytest.raises(ValueError):
            parse_rational(x)
    with pytest.raises(ValueError):
        parse_canonical_rational({"kind": "rational", "num": str(1 << 4096), "den": "1"})
    x = Poly.var(0, 1)
    with pytest.raises(ValueError):
        x**999999
    with pytest.raises(ValueError):
        resultant(x**6, x**3, 0)


@given(st.integers(min_value=1, max_value=10**10))
def test_false_regret(n):
    doc = json.loads(Path("certificates/two_player_absorbing_witness.cert.json").read_text("utf8"))
    doc["max_unilateral_regret"]["num"] = str(n)
    assert not verify_certificate(doc).ok


@given(st.integers(-1000, 1000))
def test_exact_adapters(n):
    game = parse_nfg(f'NFG 1 R "g" {{ "a" "b" }} {{ 1 1 }} {n}/3 0')
    assert parse_nfg(export_nfg(game))["payoff_tensor"] == game["payoff_tensor"]
    assert rescale_unnormalized_values({"s": [Fraction(n)]}, gamma=Fraction(2, 3)) == {
        "s": [Fraction(n, 3)]
    }

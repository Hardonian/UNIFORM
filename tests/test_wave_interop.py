from fractions import Fraction as Q

from tools.uniform_interop.gambit_adapter import export_efg, parse_efg
from uniform_lab.analysis_tools import minimize, sweep
from uniform_lab.prism import export_model, import_model
from uniform_lab.stochastic import StochasticGame


def test_chance():
    text = """EFG 2 R "g" { "P" }
c "" 1 "" { "H" 1/3 "T" 2/3 } 0
p "" 1 1 "" { "L" "R" } 0
t "" 1 "" { 3 }
t "" 2 "" { 0 }
p "" 1 1 "" { "L" "R" } 0
t "" 3 "" { 0 }
t "" 4 "" { 3 }"""
    game = parse_efg(text, {(0, 1): [Q(1, 2)] * 2})
    assert export_efg(game) == text
    import copy

    from tools.uniform_interop.gambit_adapter import replay_efg

    edited = copy.deepcopy(game)
    edited["tree"]["children"][0]["children"][0]["payoffs"] = ["6"]
    updated = replay_efg(edited)
    assert updated["behavioral_values"][0]["num"] == "2"
    assert updated["behavior"] == game["behavior"]
    assert parse_efg(export_efg(updated))["tree"] == edited["tree"]
    assert game["behavioral_values"] == [{"kind": "rational", "num": "3", "den": "2"}]


def test_models(tmp_path):
    game = StochasticGame(
        2,
        (1,),
        {(s, (0,)): (Q(1, 3),) for s in range(2)},
        {(s, (0,)): (Q(1, 4), Q(3, 4)) for s in range(2)},
    )
    for suffix in (".nm", ".prism", ".smg"):
        path = tmp_path / ("m" + suffix)
        export_model(game, path)
        assert import_model(path) == game
    small = minimize(game, lambda g: g.payoffs[0, (0,)][0] > 0)
    assert small.payoffs[1, (0,)] == (Q(),)
    assert sweep(Q(-3), Q(1), [Q(0)])["threshold"] == "1/3"


def test_live_gambit():
    import pytest

    pytest.importorskip("pygambit")
    from tools.uniform_interop.gambit_adapter import propose_nash

    receipt = propose_nash('NFG 1 R "g" { "a" "b" } { 2 2 } 1 -1 -1 1 -1 1 1 -1\n')
    assert receipt["regrets"] == ["0", "0"]
    assert receipt["profile"] == [["1/2", "1/2"]] * 2

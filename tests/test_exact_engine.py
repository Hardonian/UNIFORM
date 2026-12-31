from fractions import Fraction as F

import pytest

from uniform_lab.exact_engine import exact


def test_simplex():
    a = [["1", "1"], ["2", "1"], ["-1", "0"]]
    for native in (False, True):
        result = exact(dict(op="lp", a=a, b=["3", "4", "-1"], c=["3", "2"]), native=native)
        assert result["x"] == ["1", "2"] and result["value"] == "7"
    b = ["3", "4", "-5"]
    y = list(map(F, exact(dict(op="lp", a=a, b=b, c=["3", "2"]))["farkas"]))
    assert min(y) >= 0 and sum(u * F(v) for u, v in zip(y, b, strict=True)) < 0
    assert all(
        sum(u * F(v) for u, v in zip(y, col, strict=True)) >= 0 for col in zip(*a, strict=True)
    )
    assert exact(dict(op="lp", a=[["-1"]], b=["0"], c=["1"]))["status"] == "unbounded"


def test_nash():
    for k in range(1, 5):
        a = [[str(k), "0"], ["0", "1"]]
        b = [[str(-k), "0"], ["0", "-1"]]
        for op in ("nash", "pns", "ce"):
            answer = exact(dict(op=op, a=a, b=b))
            p = F(1, k + 1)
            if op == "ce":
                assert list(map(F, answer["x"])) == [p * p, p * (1 - p), p * (1 - p), (1 - p) ** 2]
            else:
                assert list(map(F, answer["x"])) == list(map(F, answer["y"])) == [p, 1 - p]


def test_shapley():
    req = dict(
        op="shapley",
        rewards=[[["0"]], [["1"]]],
        transitions=[[["0", "1"]], [["0", "1"]]],
        lambdas=["1/2", "1/4", "1/8"],
        steps=4,
    )
    for method in ("policy", "value"):
        result = exact(dict(req, method=method))
        for point in result["sequence"]:
            d = 1 - F(point["lambda"])
            expected = [d, 1] if method == "policy" else [d - d**4, 1 - d**4]
            assert list(map(F, point["values"])) == expected
        if method == "policy":
            assert result["asymptote_candidate"] == ["7/8", "1"]
    with pytest.raises(ValueError):
        exact(dict(req, lambdas=["0"]))


def test_clip():
    v = [["0", "0"], ["1", "0"], ["0", "1"], ["1", "1"]]
    assert exact(dict(op="clip", vertices=v, halfspaces=[["1", "1", "1"]]))["vertices"] == [
        v[0],
        v[2],
        v[1],
    ]
    assert exact(dict(op="aps", player=0, vertices=[["1", "1"], ["1", "3"]], quit=["-1", "0"]))[
        "vertices"
    ] == [["0", "1/2"], ["0", "3/2"]]


def test_successor_step():
    from uniform_lab.exact_engine import aps_step
    from uniform_lab.polytopes import PolytopeFamily, RationalPolytope, essential_aps_polytopes
    from uniform_lab.quitting import QuittingGame

    game = QuittingGame(2, {1: (F(-1), F(2)), 2: (F(2), F(-1)), 3: (F(0), F(0))}, (F(0), F(0)))
    sets = {i: PolytopeFamily((RationalPolytope(((F(1), F(1)), (F(2), F(1)))),)) for i in range(2)}
    assert aps_step(game, sets) == essential_aps_polytopes(game, sets)

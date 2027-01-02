import subprocess
import sys
from fractions import Fraction as Q

import pytest

from uniform_lab import confinement, grid, io, screening
from uniform_lab.stochastic import StochasticGame, solve_linear


def test_group_memory():
    assert confinement._group_kib(" 12 44\n 13 900\n12 101\n", 12) == 145


@pytest.mark.skipif(sys.platform == "win32", reason="POSIX process groups")
def test_monitor(monkeypatch):
    args = [sys.executable, "-c", "import time; time.sleep(1)"]
    with pytest.raises(subprocess.TimeoutExpired):
        confinement._monitored(args, 0.1)
    result = confinement._monitored(
        [sys.executable, "-c", "print(input())"],
        5,
        input="ok\n",
        capture_output=True,
        text=True,
        check=True,
    )
    assert result.stdout == "ok\n"
    monkeypatch.setattr(confinement, "_group_kib", lambda *_: (2 << 20) + 1)
    with pytest.raises(OSError, match="memory limit"):
        confinement._monitored(args, 5)


def test_grid_csv_and_limits(tmp_path):
    game = io.load_quitting_game("examples/one_player_zero.json")
    for bad in (
        dict(denominator=0),
        dict(period=0),
        dict(keep=0),
        dict(max_profiles=0),
        dict(shard_index=1),
    ):
        with pytest.raises(ValueError):
            grid.periodic_grid_search(game, **({"period": 1, "denominator": 3} | bad))
    result = grid.periodic_grid_search(game, 3, 1)
    path = tmp_path / "grid.csv"
    grid.write_grid_csv(result, path)
    assert b"2,0,1/3\n" in path.read_bytes()
    assert (
        grid.periodic_grid_search(game, 1, 1, shard_count=5, shard_index=4).evaluated_profiles == 0
    )


def test_atomic_failure(tmp_path, monkeypatch):
    target = tmp_path / "bundle"
    io.atomic_write_bytes(target, b"original")

    def fail(*args):
        raise OSError("disk full")

    monkeypatch.setattr(io.os, "replace", fail)
    for write, data in [(io.atomic_write_bytes, b"bytes"), (io.atomic_write_text, "text")]:
        with pytest.raises(OSError, match="disk full"):
            write(target, data)
    assert target.read_bytes() == b"original" and list(tmp_path.iterdir()) == [target]


def test_screening_rejects_malformed_or_refuted():
    doc = {"schema": "uniform.rust-screen/v1"}
    rows = [[0] * 4] * 15
    for case in ({}, doc, doc | {"candidates": [{}]}, doc | {"candidates": [{"payoffs": rows}]}):
        with pytest.raises((TypeError, ValueError)):
            screening.verify_screen_document(case)
    for row in [[0], [True] * 4]:
        with pytest.raises((TypeError, ValueError)):
            screening.candidate_to_game({"payoffs": [row] * 15})
        with pytest.raises((TypeError, ValueError)):
            screening.candidate_to_game({"payoffs": rows, "continuation": row})


def test_discount_trajectory():
    pay = {(0, (i, 0)): (Q(i), Q(-i)) for i in range(2)}
    kernel = {key: (Q(1),) for key in pay}
    game = StochasticGame(1, (2, 1), pay, kernel)
    profile = (((Q(1, 2), Q(1, 2)), (Q(1),)),)
    assert "1,0" in game._repr_html_()
    assert game.induced(profile, 0) == ([Q(1, 2)], [[Q(1)]])
    result = game.vanishing_discount_analysis(profile, [Q(0), Q(1, 2)])
    assert result[0]["regret"] == [["1/2", "0"]]
    assert result[1]["bellman_residual"] == [["1/4", "0"]]
    with pytest.raises(IndexError):
        game.induced(profile, 2)
    for invalid in ((), ((),), (((1,), (1,)),), (((1, 1), (1,)),)):
        with pytest.raises(ValueError):
            game.validate_profile(invalid)
    for method in (
        game.discounted_values,
        game.discounted_stationary_regret,
        game.exact_stationary_bellman_residual,
    ):
        with pytest.raises(ValueError):
            method(profile, Q(1))
    with pytest.raises(ValueError):
        game.finite_horizon_regret(profile, 0)
    for matrix in ([[Q(0)]], [[Q(1), Q(2)]]):
        with pytest.raises(ValueError):
            solve_linear(matrix, [Q(0)])

"""Exact rational tests for Worked Examples 1 (Big Match) and 2 (SV02 thresholds)."""

from __future__ import annotations

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path
from types import ModuleType

import pytest

from uniform_lab.io import load_quitting_game

REPO_ROOT = Path(__file__).resolve().parents[1]


def _load_script_module(name: str, rel_path: str) -> ModuleType:
    path = REPO_ROOT / rel_path
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


big_match = _load_script_module(
    "big_match_analysis", "scripts/worked_examples/big_match_analysis.py"
)
sv02 = _load_script_module("sv02_thresholds", "scripts/worked_examples/sv02_thresholds.py")


# ---------------------------------------------------------------------------
# Worked Example 1: Big Match (Blackwell & Ferguson, 1968)
# ---------------------------------------------------------------------------


def test_big_match_json_loads_and_is_zero_sum_in_unit_interval() -> None:
    game = big_match.load_big_match_game()
    assert game.states == 3
    assert game.action_counts == (2, 2)
    for payoff in game.payoffs.values():
        assert payoff[0] + payoff[1] == 0
        assert -1 <= payoff[0] <= 1
        assert -1 <= payoff[1] <= 1


@pytest.mark.parametrize(
    "lam", [Fraction(1, 2), Fraction(1, 5), Fraction(1, 10), Fraction(1, 100)]
)
def test_big_match_discounted_value_is_half(lam: Fraction) -> None:
    game = big_match.load_big_match_game()
    p_opt = big_match.discounted_optimal_p(lam)
    assert p_opt == lam / (1 + lam)

    # Against both pure actions of Player 2, p_opt achieves exactly 1/2.
    assert big_match.discounted_payoff_stationary(p_opt, Fraction(0), lam) == Fraction(1, 2)
    assert big_match.discounted_payoff_stationary(p_opt, Fraction(1), lam) == Fraction(1, 2)

    # Cross-check against the core StochasticGame exact linear solver.
    beta = 1 - lam
    for q2 in (Fraction(0), Fraction(1, 2), Fraction(1)):
        prof = big_match.make_stationary_profile(p_opt, q2)
        vals = game.discounted_values(prof, beta)
        assert vals[0][0] == Fraction(1, 2)
        assert vals[0][1] == Fraction(-1, 2)

    # Stationary P2 (1/2, 1/2) holds every stationary P1 to exactly 1/2.
    for p1 in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1)):
        prof = big_match.make_stationary_profile(p1, Fraction(1, 2))
        assert game.discounted_values(prof, beta)[0][0] == Fraction(1, 2)


@pytest.mark.parametrize(
    "p_quit", [Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(1)]
)
def test_big_match_stationary_p1_suboptimality(p_quit: Fraction) -> None:
    row = big_match.stationary_suboptimality_row(p_quit)
    assert row.asymptotic_payoff == 0
    if p_quit == 0:
        assert row.punishing_a2 == 1
        assert row.payoff_T10 == 0
        assert row.payoff_T100 == 0
        assert row.payoff_lam_1_10 == 0
        assert row.payoff_lam_1_100 == 0
    else:
        assert row.punishing_a2 == 0
        # Exact rational checks: both T -> inf and lam -> 0 drive payoff strictly below 1/2.
        assert row.payoff_T100 < Fraction(1, 2)
        assert row.payoff_lam_1_100 < Fraction(1, 2)
        # Verify closed form matches direct step sum for T = 10.
        direct_sum = sum((1 - p_quit) ** (t + 1) for t in range(10)) / 10
        assert row.payoff_T10 == direct_sum


def test_big_match_blackwell_ferguson_counting_strategy() -> None:
    # Limiting guarantee N / (2*(N+1)) and telescoping against 0^T and 1^T.
    for n in (1, 2, 4, 9):
        guar = big_match.bf_limiting_guarantee(n)
        assert guar == Fraction(n, 2 * (n + 1))
        assert guar == Fraction(1, 2) - Fraction(1, 2 * (n + 1))

        # Against pure 0^20, finite-horizon payoff stays above the limiting N/(N+1).
        v_zeros_20 = big_match.bf_payoff_against_sequence(n, [0] * 20)
        assert v_zeros_20 > big_match.bf_limiting_payoff_all_zeros(n)

        # Against pure 1^(N+1), P1 absorbs at 1* by stage N at the latest.
        v_ones = big_match.bf_payoff_against_sequence(n, [1] * (n + 1))
        assert v_ones > 0

    # Exact DP worst-case checks:
    # For N = 1, worst-case payoff is exactly 1/4 for T = 10 and T = 20.
    assert big_match.bf_exact_worst_case_horizon_payoff(1, 10) == Fraction(1, 4)
    assert big_match.bf_exact_worst_case_horizon_payoff(1, 20) == Fraction(1, 4)

    # For N = 2, 4, 9, DP worst-case payoff increases with horizon T from 10 to 20
    # and never exceeds the limiting guarantee N / (2*(N+1)) for small T.
    for n in (2, 4, 9):
        dp10 = big_match.bf_exact_worst_case_horizon_payoff(n, 10)
        dp20 = big_match.bf_exact_worst_case_horizon_payoff(n, 20)
        assert Fraction(0) < dp10 < dp20 <= big_match.bf_limiting_guarantee(n)


# ---------------------------------------------------------------------------
# Worked Example 2: Solan-Vieille (2002) T0(eps) & lambda0(eps) Thresholds
# ---------------------------------------------------------------------------


def test_sv02_exact_regrets_and_constants() -> None:
    game = load_quitting_game(sv02.SV02_GAME_PATH)
    profiles = dict((name, (x, z)) for name, x, z in sv02.load_sv02_profiles())

    # (1/4, 1/4) at B = 1 (rescaled) and B = 4 (raw)
    s1_res = sv02.analyze_profile(game, "(1/4, 1/4)", *profiles["(1/4, 1/4)"], bound_b=Fraction(1))
    assert s1_res.regret == Fraction(32, 6475)
    assert s1_res.stage_survival == Fraction(9, 16)
    assert s1_res.rho_on == Fraction(81, 256)
    assert s1_res.rho_dev_max == Fraction(27, 64)
    assert s1_res.c_on_cycle == Fraction(1024, 175)
    assert s1_res.c_off_cycle == Fraction(256, 37)
    assert s1_res.c_cycle == Fraction(82688, 6475)
    assert s1_res.c_stage_2b == Fraction(2752, 259)
    assert s1_res.c_stage_g0 == Fraction(1376, 259)
    assert s1_res.c_stage_g0 < s1_res.c_stage_2b < s1_res.c_cycle

    s1_raw = sv02.analyze_profile(game, "(1/4, 1/4)", *profiles["(1/4, 1/4)"], bound_b=Fraction(4))
    assert s1_raw.regret == Fraction(128, 6475)
    assert s1_raw.c_cycle == 4 * s1_res.c_cycle

    # (1/4, 4/15) at B = 1 and B = 4
    s2_res = sv02.analyze_profile(
        game, "(1/4, 4/15)", *profiles["(1/4, 4/15)"], bound_b=Fraction(1)
    )
    assert s2_res.regret == Fraction(1, 372)
    assert s2_res.stage_survival == Fraction(11, 20)
    assert s2_res.rho_on == Fraction(121, 400)
    assert s2_res.rho_dev_p12 == Fraction(121, 300)
    assert s2_res.rho_dev_p34 == Fraction(33, 80)
    assert s2_res.rho_dev_max == Fraction(33, 80)
    assert s2_res.c_cycle == Fraction(164480, 13113)
    assert s2_res.c_stage_2b == Fraction(4400, 423)
    assert s2_res.c_stage_g0 == Fraction(2200, 423)

    s2_raw = sv02.analyze_profile(
        game, "(1/4, 4/15)", *profiles["(1/4, 4/15)"], bound_b=Fraction(4)
    )
    assert s2_raw.regret == Fraction(1, 93)
    assert s2_raw.c_cycle == 4 * s2_res.c_cycle

    # 16-digit rational approximation
    s3_res = sv02.analyze_profile(
        game, "16-digit approx", *profiles["16-digit approx"], bound_b=Fraction(1)
    )
    assert Fraction(0) < s3_res.regret < Fraction(1, 10**16)
    assert s3_res.c_stage_g0 < s3_res.c_stage_2b < s3_res.c_cycle


@pytest.mark.parametrize("bound_b", [Fraction(1), Fraction(4)])
def test_sv02_every_t0_passes_and_t0_minus_1_fails(bound_b: Fraction) -> None:
    game = load_quitting_game(sv02.SV02_GAME_PATH)
    for name, x, z in sv02.load_sv02_profiles():
        summary = sv02.analyze_profile(game, name, x, z, bound_b=bound_b)
        for eps in sv02.TARGET_EPSILONS:
            row = sv02.compute_threshold_row(summary, eps)
            if eps <= summary.regret:
                assert not row.feasible
                assert row.t0_cycle is None
                assert row.lam0_cycle is None
                continue

            assert row.feasible
            for t0, const in (
                (row.t0_cycle, summary.c_cycle),
                (row.t0_stage_2b, summary.c_stage_2b),
                (row.t0_stage_g0, summary.c_stage_g0),
            ):
                assert t0 is not None and t0 >= 1
                assert summary.regret + const / t0 <= eps
                if t0 > 1:
                    assert summary.regret + const / (t0 - 1) > eps

            assert row.lam0_cycle is not None and row.delta0_cycle is not None
            assert Fraction(0) < row.lam0_cycle < Fraction(1)
            assert row.delta0_cycle == 1 - row.lam0_cycle
            # Linear Abel bound holds with equality at lam0_cycle:
            assert summary.regret + summary.c_cycle * row.lam0_cycle == eps
            # Exact discounted geometric tail is strictly tighter than linear Abel bound:
            exact_tail = sv02.exact_discounted_cycle_tail(summary, row.lam0_cycle)
            assert summary.regret + exact_tail < eps


def test_sv02_scale_invariance_between_raw_and_rescaled() -> None:
    game = load_quitting_game(sv02.SV02_GAME_PATH)
    for name, x, z in sv02.load_sv02_profiles():
        s_res = sv02.analyze_profile(game, name, x, z, bound_b=Fraction(1))
        s_raw = sv02.analyze_profile(game, name, x, z, bound_b=Fraction(4))
        row_res = sv02.compute_threshold_row(s_res, Fraction(1, 200))
        row_raw = sv02.compute_threshold_row(s_raw, Fraction(1, 50))
        assert row_res.t0_cycle == row_raw.t0_cycle
        assert row_res.t0_stage_2b == row_raw.t0_stage_2b
        assert row_res.t0_stage_g0 == row_raw.t0_stage_g0
        assert row_res.lam0_cycle == row_raw.lam0_cycle
        assert row_res.delta0_cycle == row_raw.delta0_cycle

"""Independent textbook exact-Fraction differential oracle for quitting games.

This test module intentionally shares ZERO evaluation helpers with
``uniform_lab.quitting`` or ``uniform_lab.algebraic``.  It parses JSON fixtures
directly, solves the period-k linear system via exact rational Gaussian
elimination, and asserts exact ``Fraction`` equality against ``uniform_lab``.
"""

from __future__ import annotations

import json
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Any

from uniform_lab.io import load_quitting_game
from uniform_lab.quitting import (
    normalize_profile,
    periodic_regret_certificate,
    periodic_values,
    stage_terms,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def _parse_frac(raw: object) -> Fraction:
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, (int, str)):
        return Fraction(raw)
    raise TypeError(f"Unsupported rational literal: {raw!r}")


def _load_raw_game(path: Path) -> tuple[int, tuple[Fraction, ...], dict[int, tuple[Fraction, ...]]]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    players = int(data["players"])
    continuation = tuple(_parse_frac(x) for x in data["continuation"])
    payoffs: dict[int, tuple[Fraction, ...]] = {}
    for key, vec in data["payoffs"].items():
        mask = int(key)
        payoffs[mask] = tuple(_parse_frac(x) for x in vec)
    return players, continuation, payoffs


def _gaussian_elimination_exact(
    matrix: list[list[Fraction]],
    rhs: list[Fraction],
) -> list[Fraction]:
    """Textbook exact Gaussian elimination over Q for a nonsingular k x k system."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(matrix)]

    for col in range(n):
        pivot_row = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot_row = r
                break
        if pivot_row is None:
            raise ValueError("Singular linear system in oracle")
        if pivot_row != col:
            aug[col], aug[pivot_row] = aug[pivot_row], aug[col]

        pivot = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= pivot

        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= factor * aug[col][j]

    return [aug[i][n] for i in range(n)]


def _oracle_stage_survival_and_rewards(
    players: int,
    payoffs: dict[int, tuple[Fraction, ...]],
    phase: tuple[Fraction, ...],
) -> tuple[Fraction, tuple[Fraction, ...]]:
    survival = Fraction(1)
    for p in phase:
        survival *= Fraction(1) - p

    rewards = [Fraction(0)] * players
    for mask in range(1, 1 << players):
        prob = Fraction(1)
        for i in range(players):
            prob *= phase[i] if (mask & (1 << i)) else (Fraction(1) - phase[i])
        vec = payoffs[mask]
        for i in range(players):
            rewards[i] += prob * vec[i]
    return survival, tuple(rewards)


def _oracle_evaluate_profile(
    players: int,
    continuation: tuple[Fraction, ...],
    payoffs: dict[int, tuple[Fraction, ...]],
    profile: tuple[tuple[Fraction, ...], ...],
) -> tuple[tuple[Fraction, ...], Fraction, tuple[tuple[Fraction, ...], ...]]:
    """Return (stage_survivals, cycle_absorption, expected_values_by_phase)."""
    period = len(profile)
    survivals: list[Fraction] = []
    stage_rewards: list[tuple[Fraction, ...]] = []
    for phase in profile:
        s, r = _oracle_stage_survival_and_rewards(players, payoffs, phase)
        survivals.append(s)
        stage_rewards.append(r)

    cycle_survival = Fraction(1)
    for s in survivals:
        cycle_survival *= s
    cycle_absorption = Fraction(1) - cycle_survival

    if cycle_absorption == 0:
        values_by_phase = tuple(continuation for _ in range(period))
        return tuple(survivals), cycle_absorption, values_by_phase

    # Solve v_t - s_t * v_{(t+1) mod period} = r_{t, i} for each player i.
    per_player_values: list[list[Fraction]] = []
    for player in range(players):
        mat = [[Fraction(0) for _ in range(period)] for _ in range(period)]
        rhs = [stage_rewards[t][player] for t in range(period)]
        for t in range(period):
            mat[t][t] += Fraction(1)
            mat[t][(t + 1) % period] -= survivals[t]
        per_player_values.append(_gaussian_elimination_exact(mat, rhs))

    values_by_phase = tuple(
        tuple(per_player_values[player][t] for player in range(players)) for t in range(period)
    )
    return tuple(survivals), cycle_absorption, values_by_phase


def _oracle_regret_analysis(
    players: int,
    continuation: tuple[Fraction, ...],
    payoffs: dict[int, tuple[Fraction, ...]],
    profile: tuple[tuple[Fraction, ...], ...],
) -> dict[str, Any]:
    survivals, cycle_absorption, values = _oracle_evaluate_profile(
        players, continuation, payoffs, profile
    )
    period = len(profile)
    best_dev = [[values[t][i] for i in range(players)] for t in range(period)]

    for player in range(players):
        for pure_policy in product((0, 1), repeat=period):
            deviated = tuple(
                tuple(
                    Fraction(pure_policy[t]) if j == player else profile[t][j]
                    for j in range(players)
                )
                for t in range(period)
            )
            _, _, dev_values = _oracle_evaluate_profile(players, continuation, payoffs, deviated)
            for t in range(period):
                if dev_values[t][player] > best_dev[t][player]:
                    best_dev[t][player] = dev_values[t][player]

    best_dev_tuple = tuple(tuple(row) for row in best_dev)
    regrets = tuple(
        tuple(best_dev_tuple[t][i] - values[t][i] for i in range(players)) for t in range(period)
    )
    max_regret = max(r for row in regrets for r in row)
    return {
        "stage_survivals": survivals,
        "cycle_absorption": cycle_absorption,
        "values": values,
        "best_deviation_values": best_dev_tuple,
        "regrets": regrets,
        "maximum_regret": max_regret,
    }


def _assert_matches_uniform_lab(
    game_path: Path,
    profile_raw: tuple[tuple[Fraction, ...], ...],
    expected_max_regret: Fraction | None = None,
) -> None:
    players, continuation, payoffs = _load_raw_game(game_path)
    oracle = _oracle_regret_analysis(players, continuation, payoffs, profile_raw)

    game = load_quitting_game(game_path)
    profile = normalize_profile(game, profile_raw)

    lab_stage_survivals = tuple(stage_terms(game, phase)[0] for phase in profile)
    lab_cycle_survival = Fraction(1)
    for s in lab_stage_survivals:
        lab_cycle_survival *= s
    lab_cycle_absorption = Fraction(1) - lab_cycle_survival

    lab_values = periodic_values(game, profile)
    lab_cert = periodic_regret_certificate(game, profile)

    assert oracle["stage_survivals"] == lab_stage_survivals
    assert oracle["cycle_absorption"] == lab_cycle_absorption
    assert oracle["values"] == lab_values
    assert oracle["values"] == lab_cert.values
    assert oracle["best_deviation_values"] == lab_cert.best_deviation_values
    assert oracle["regrets"] == lab_cert.regrets
    assert oracle["maximum_regret"] == lab_cert.maximum_regret
    if expected_max_regret is not None:
        assert oracle["maximum_regret"] == expected_max_regret
        assert lab_cert.maximum_regret == expected_max_regret


def test_differential_oracle_one_player_zero() -> None:
    path = REPO_ROOT / "examples" / "one_player_zero.json"
    _assert_matches_uniform_lab(path, ((Fraction(0),),), expected_max_regret=Fraction(0))
    _assert_matches_uniform_lab(path, ((Fraction(1),),), expected_max_regret=Fraction(0))
    _assert_matches_uniform_lab(path, ((Fraction(1, 3),),), expected_max_regret=Fraction(0))


def test_differential_oracle_solan_vieille_quarter_quarter() -> None:
    path = REPO_ROOT / "examples" / "solan_vieille_2002.json"
    x = Fraction(1, 4)
    z = Fraction(1, 4)
    profile = (
        (x, Fraction(0), z, Fraction(0)),
        (Fraction(0), x, Fraction(0), z),
    )
    _assert_matches_uniform_lab(path, profile, expected_max_regret=Fraction(128, 6475))


def test_differential_oracle_solan_vieille_quarter_four_fifteenths() -> None:
    path = REPO_ROOT / "examples" / "solan_vieille_2002.json"
    x = Fraction(1, 4)
    z = Fraction(4, 15)
    profile = (
        (x, Fraction(0), z, Fraction(0)),
        (Fraction(0), x, Fraction(0), z),
    )
    _assert_matches_uniform_lab(path, profile, expected_max_regret=Fraction(1, 93))


def test_independent_rational_interval_sign_change_solan_vieille_root() -> None:
    """Independently verify 27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0 via exact bisection."""
    profile_path = (
        REPO_ROOT / "examples" / "profiles" / "solan_vieille_period2_exact_algebraic.json"
    )
    data = json.loads(profile_path.read_text(encoding="utf-8"))
    generator = data["generator"]

    coeffs = [Fraction(c) for c in generator["defining_polynomial_coefficients"]]
    assert generator["coefficient_order"] == "ascending"
    assert coeffs == [Fraction(15), Fraction(-96), Fraction(179), Fraction(-121), Fraction(27)]

    def eval_poly(z: Fraction) -> Fraction:
        return (
            Fraction(27) * z**4
            - Fraction(121) * z**3
            + Fraction(179) * z**2
            - Fraction(96) * z
            + Fraction(15)
        )

    def eval_deriv(z: Fraction) -> Fraction:
        return Fraction(108) * z**3 - Fraction(363) * z**2 + Fraction(358) * z - Fraction(96)

    lo = Fraction(generator["isolating_interval"][0])
    hi = Fraction(generator["isolating_interval"][1])
    assert Fraction(0) < lo < hi < Fraction(1)

    f_lo = eval_poly(lo)
    f_hi = eval_poly(hi)
    assert f_lo != 0 and f_hi != 0
    assert (f_lo < 0 < f_hi) or (f_hi < 0 < f_lo), "Expected strict sign change at endpoints"

    # Derivative is strictly negative at both endpoints (and monotonic in this tiny bracket).
    assert eval_deriv(lo) < 0 and eval_deriv(hi) < 0

    prev_width = hi - lo
    for _ in range(40):
        mid = (lo + hi) / 2
        f_mid = eval_poly(mid)
        assert f_mid != 0, "Irreducible quartic root cannot be rational"
        if (f_lo < 0 and f_mid < 0) or (f_lo > 0 and f_mid > 0):
            lo, f_lo = mid, f_mid
        else:
            hi, f_hi = mid, f_mid

        width = hi - lo
        assert width == prev_width / 2
        assert width < prev_width
        assert (f_lo < 0 < f_hi) or (f_hi < 0 < f_lo)
        prev_width = width

    assert prev_width < Fraction(1, 10**24)

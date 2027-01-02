"""Period-3 (k = 3) quitting-game worked example and hardcoded-2 audit.

Completes Issue 2 in ``docs/GOOD_FIRST_ISSUES.md``: exercises ``uniform_lab``
periodic evaluation, all 2^3 = 8 pure period-3 deviations per player, exact
regret certification, and Lean arithmetic certificate export on a 3-player
period-3 quitting game, cross-checked against an independent exact rational
Gaussian-elimination oracle.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from pathlib import Path

from uniform_lab.io import load_quitting_game
from uniform_lab.lean_exporter import export_lean_certificate
from uniform_lab.quitting import (
    normalize_profile,
    periodic_regret_certificate,
    periodic_values,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def _solve_linear_exact(matrix: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Independent Gauss-Jordan solver over Q (no shared code with uniform_lab)."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(matrix)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= scale
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _oracle_period3_values(
    players: int,
    continuation: tuple[Fraction, ...],
    payoffs: dict[int, tuple[Fraction, ...]],
    profile: tuple[tuple[Fraction, ...], ...],
) -> tuple[tuple[Fraction, ...], ...]:
    period = len(profile)
    assert period == 3
    survivals: list[Fraction] = []
    stage_rewards: list[tuple[Fraction, ...]] = []
    for phase in profile:
        s = Fraction(1)
        for p in phase:
            s *= Fraction(1) - p
        survivals.append(s)
        rew = [Fraction(0)] * players
        for mask in range(1, 1 << players):
            prob = Fraction(1)
            for i in range(players):
                prob *= phase[i] if (mask & (1 << i)) else (Fraction(1) - phase[i])
            for i in range(players):
                rew[i] += prob * payoffs[mask][i]
        stage_rewards.append(tuple(rew))

    cycle_survival = survivals[0] * survivals[1] * survivals[2]
    if cycle_survival == 1:
        return tuple(continuation for _ in range(period))

    # Solve v_t = r_t + s_t * v_{(t+1) mod 3} independently for each player.
    per_player: list[list[Fraction]] = []
    for i in range(players):
        mat = [[Fraction(0)] * period for _ in range(period)]
        rhs = [stage_rewards[t][i] for t in range(period)]
        for t in range(period):
            mat[t][t] = Fraction(1)
            mat[t][(t + 1) % period] = -survivals[t]
        per_player.append(_solve_linear_exact(mat, rhs))
    return tuple(tuple(per_player[i][t] for i in range(players)) for t in range(period))


def test_period3_three_player_mesh_matches_independent_oracle() -> None:
    game = load_quitting_game(REPO_ROOT / "examples" / "three_player_mesh.json")
    raw_profile = [
        ["1/3", "0", "0"],
        ["0", "1/3", "0"],
        ["0", "0", "1/3"],
    ]
    profile = normalize_profile(game, raw_profile)
    assert len(profile) == 3

    expected_values = _oracle_period3_values(
        game.players,
        game.continuation,
        game.payoffs,
        profile,
    )
    actual_values = periodic_values(game, profile)
    assert actual_values == expected_values

    cert = periodic_regret_certificate(game, profile)
    assert cert.period == 3
    assert len(cert.values) == 3

    # Independently exhaust all 2^3 = 8 pure period-3 deviations per player.
    oracle_max_regret = Fraction(0)
    for player in range(game.players):
        for pure_bits in product((Fraction(0), Fraction(1)), repeat=3):
            deviated = tuple(
                tuple(
                    pure_bits[t] if j == player else profile[t][j]
                    for j in range(game.players)
                )
                for t in range(3)
            )
            dev_vals = _oracle_period3_values(
                game.players,
                game.continuation,
                game.payoffs,
                deviated,
            )
            for t in range(3):
                regret = dev_vals[t][player] - expected_values[t][player]
                if regret > oracle_max_regret:
                    oracle_max_regret = regret

    assert cert.maximum_regret == oracle_max_regret
    assert oracle_max_regret > 0

    # Verify Lean certificate exporter supports period = 3 cleanly (no hardcoded 2).
    lean_src = export_lean_certificate(
        game,
        cert,
        module_name="Uniform.Period3WorkedExample",
        game_name="ThreePlayerMeshPeriod3",
    )
    assert "Uniform.Period3WorkedExample" in lean_src
    assert "sorry" not in lean_src
    assert "native_decide" not in lean_src

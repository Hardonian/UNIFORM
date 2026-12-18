"""Deterministic property-based invariant suite for exact quitting-game evaluation.

Uses deterministic seeded pure-Python fuzzing (120 generated small games, zero extra
dependencies) to verify exact algebraic invariants over ``fractions.Fraction``.
"""

from __future__ import annotations

import random
from fractions import Fraction
from itertools import product
from pathlib import Path

from uniform_lab.io import load_quitting_game
from uniform_lab.quitting import (
    Profile,
    QuittingGame,
    normalize_profile,
    periodic_regret_certificate,
    periodic_values,
    replace_player,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
NUM_GENERATED_GAMES = 120
RNG_SEED = 20260418


def _random_payoff(rng: random.Random) -> Fraction:
    numerator = rng.randint(-9, 9)
    denominator = rng.choice((1, 2, 3, 4, 5))
    return Fraction(numerator, denominator)


def _random_probability(rng: random.Random) -> Fraction:
    # Include boundary values 0 and 1 frequently to exercise corner/absorbing cases.
    choice = rng.randrange(6)
    if choice == 0:
        return Fraction(0)
    if choice == 1:
        return Fraction(1)
    denominator = rng.choice((2, 3, 4, 5, 6))
    numerator = rng.randint(0, denominator)
    return Fraction(numerator, denominator)


def _generate_instances(
    count: int = NUM_GENERATED_GAMES,
    seed: int = RNG_SEED,
) -> list[tuple[QuittingGame, Profile, random.Random]]:
    rng = random.Random(seed)
    instances: list[tuple[QuittingGame, Profile, random.Random]] = []
    for idx in range(count):
        players = rng.choice((1, 2, 3))
        period = rng.choice((1, 2, 3))
        continuation = tuple(_random_payoff(rng) for _ in range(players))
        payoffs = {
            mask: tuple(_random_payoff(rng) for _ in range(players))
            for mask in range(1, 1 << players)
        }
        game = QuittingGame(
            players=players,
            payoffs=payoffs,
            continuation=continuation,
            title=f"seeded_game_{idx}",
        )
        raw_profile = [
            [_random_probability(rng) for _ in range(players)] for _ in range(period)
        ]
        profile = normalize_profile(game, raw_profile)
        instances.append((game, profile, random.Random(rng.randrange(1 << 30))))
    return instances


def _scale_game(game: QuittingGame, factor: Fraction) -> QuittingGame:
    return QuittingGame(
        players=game.players,
        continuation=tuple(v * factor for v in game.continuation),
        payoffs={
            mask: tuple(v * factor for v in vec) for mask, vec in game.payoffs.items()
        },
        title=f"{game.title}_scaled",
    )


def _shift_game(game: QuittingGame, shift: Fraction) -> QuittingGame:
    return QuittingGame(
        players=game.players,
        continuation=tuple(v + shift for v in game.continuation),
        payoffs={
            mask: tuple(v + shift for v in vec) for mask, vec in game.payoffs.items()
        },
        title=f"{game.title}_shifted",
    )


def _permute_game_and_profile(
    game: QuittingGame,
    profile: Profile,
    perm: tuple[int, ...],
) -> tuple[QuittingGame, Profile]:
    """Permute players so new player ``new_i`` corresponds to old player ``perm[new_i]``."""
    n = game.players
    new_continuation = tuple(game.continuation[perm[new_i]] for new_i in range(n))
    new_payoffs: dict[int, tuple[Fraction, ...]] = {}
    for new_mask in range(1, 1 << n):
        old_mask = 0
        for new_i in range(n):
            if new_mask & (1 << new_i):
                old_mask |= 1 << perm[new_i]
        new_payoffs[new_mask] = tuple(game.payoffs[old_mask][perm[new_i]] for new_i in range(n))

    new_game = QuittingGame(
        players=n,
        continuation=new_continuation,
        payoffs=new_payoffs,
        title=f"{game.title}_permuted",
    )
    new_profile = tuple(
        tuple(phase[perm[new_i]] for new_i in range(n)) for phase in profile
    )
    return new_game, new_profile


def test_positive_payoff_scaling_exact_invariance() -> None:
    for game, profile, sub_rng in _generate_instances():
        scale = Fraction(sub_rng.randint(1, 11), sub_rng.choice((1, 2, 3, 4, 7)))
        assert scale > 0

        base_cert = periodic_regret_certificate(game, profile)
        scaled_cert = periodic_regret_certificate(_scale_game(game, scale), profile)

        assert scaled_cert.values == tuple(
            tuple(v * scale for v in row) for row in base_cert.values
        )
        assert scaled_cert.best_deviation_values == tuple(
            tuple(v * scale for v in row) for row in base_cert.best_deviation_values
        )
        assert scaled_cert.regrets == tuple(
            tuple(r * scale for r in row) for row in base_cert.regrets
        )
        assert scaled_cert.maximum_regret == base_cert.maximum_regret * scale


def test_constant_payoff_shift_invariance() -> None:
    for game, profile, sub_rng in _generate_instances():
        shift = Fraction(sub_rng.randint(-13, 13), sub_rng.choice((1, 2, 3, 5)))

        base_cert = periodic_regret_certificate(game, profile)
        shifted_cert = periodic_regret_certificate(_shift_game(game, shift), profile)

        assert shifted_cert.values == tuple(
            tuple(v + shift for v in row) for row in base_cert.values
        )
        assert shifted_cert.best_deviation_values == tuple(
            tuple(v + shift for v in row) for row in base_cert.best_deviation_values
        )
        assert shifted_cert.regrets == base_cert.regrets
        assert shifted_cert.maximum_regret == base_cert.maximum_regret


def test_player_permutation_equivariance() -> None:
    for game, profile, sub_rng in _generate_instances():
        perm_list = list(range(game.players))
        sub_rng.shuffle(perm_list)
        perm = tuple(perm_list)

        base_cert = periodic_regret_certificate(game, profile)
        perm_game, perm_profile = _permute_game_and_profile(game, profile, perm)
        perm_cert = periodic_regret_certificate(perm_game, perm_profile)

        for t in range(base_cert.period):
            for new_i in range(game.players):
                old_i = perm[new_i]
                assert perm_cert.values[t][new_i] == base_cert.values[t][old_i]
                assert (
                    perm_cert.best_deviation_values[t][new_i]
                    == base_cert.best_deviation_values[t][old_i]
                )
                assert perm_cert.regrets[t][new_i] == base_cert.regrets[t][old_i]
        assert perm_cert.maximum_regret == base_cert.maximum_regret


def test_unilateral_regret_non_negativity_and_zero_characterization() -> None:
    for game, profile, _ in _generate_instances():
        cert = periodic_regret_certificate(game, profile)
        period = len(profile)

        for t in range(period):
            for player in range(game.players):
                regret = cert.regrets[t][player]
                assert regret >= 0

                has_strict_improvement = any(
                    periodic_values(game, replace_player(profile, player, policy))[t][player]
                    > cert.values[t][player]
                    for policy in product((0, 1), repeat=period)
                )
                assert (regret == 0) is (not has_strict_improvement)

        assert cert.maximum_regret >= 0


def test_solan_vieille_2002_schiffner_rescaling_into_unit_interval() -> None:
    game = load_quitting_game(REPO_ROOT / "examples" / "solan_vieille_2002.json")
    scale = Fraction(1, 4)

    all_orig_payoffs = list(game.continuation) + [
        val for vec in game.payoffs.values() for val in vec
    ]
    assert max(abs(v) for v in all_orig_payoffs) == Fraction(4)

    rescaled = _scale_game(game, scale)
    all_rescaled_payoffs = list(rescaled.continuation) + [
        val for vec in rescaled.payoffs.values() for val in vec
    ]
    assert all(Fraction(-1) <= v <= Fraction(1) for v in all_rescaled_payoffs)
    assert max(abs(v) for v in all_rescaled_payoffs) == Fraction(1)

    profile = normalize_profile(
        game,
        [
            [Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(0)],
            [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1, 4)],
        ],
    )
    base_cert = periodic_regret_certificate(game, profile)
    rescaled_cert = periodic_regret_certificate(rescaled, profile)
    assert base_cert.maximum_regret == Fraction(128, 6475)
    assert rescaled_cert.maximum_regret == Fraction(128, 6475) * scale

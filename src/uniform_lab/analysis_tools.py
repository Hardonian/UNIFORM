"""Exact counterexample reduction and affine sensitivity."""

from collections.abc import Callable, Iterable
from dataclasses import replace
from fractions import Fraction
from typing import Any

from .stochastic import StochasticGame


def minimize(game: StochasticGame, fails: Callable[[StochasticGame], bool]) -> StochasticGame:
    """Delta-debug nonzero payoff rows, preserving the full stochastic kernel."""
    if not fails(game):
        raise ValueError("input does not fail")
    keys = [k for k, row in game.payoffs.items() if any(row)]
    width = len(keys)
    while width:
        for start in range(0, len(keys), width):
            rows = dict(game.payoffs)
            for k in keys[start : start + width]:
                rows[k] = (Fraction(),) * game.players
            candidate = replace(game, payoffs=rows)
            if fails(candidate):
                game = candidate
        keys = [k for k in keys if any(game.payoffs[k])]
        width = width // 2
    return game


def sweep(
    slope: Fraction, offset: Fraction, points: Iterable[Fraction], *, lean: bool = False
) -> dict[str, Any]:
    """Solve slope*x + offset >= 0 exactly, including constant inequalities."""
    xs = list(points)
    if any(not isinstance(x, Fraction) for x in [slope, offset, *xs]):
        raise TypeError("Fraction inputs required")
    result: dict[str, Any] = {
        "samples": [[str(x), str(slope * x + offset)] for x in xs],
        "threshold": str(Fraction(-offset, slope)) if slope else None,
        "region": (">=" if slope > 0 else "<=") if slope else ("all" if offset >= 0 else "empty"),
    }
    if lean and slope:
        op = "≥" if slope > 0 else "≤"
        result["lean"] = (
            f"example (x : ℚ) : ({slope}) * x + ({offset}) ≥ 0 ↔ "
            f"x {op} ({Fraction(-offset, slope)}) := by constructor <;> intro h <;> linarith"
        )
    return result

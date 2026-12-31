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


def minimize_game(game: StochasticGame, fails: Callable[[StochasticGame], bool]) -> StochasticGame:
    """Reach a fixed point under payoff erasure, action deletion and state/edge merging.

    Retain state zero. The predicate receives the reindexed game, and should return
    false for instances on which the original property is undefined.
    """
    if not fails(game):
        raise ValueError("input does not fail")
    while True:
        smaller = minimize(game, fails)
        if smaller != game:
            game = smaller
            continue
        accepted = next((g for g in _reductions(game) if fails(g)), None)
        if accepted is None:
            return game
        game = accepted


def _reductions(g: StochasticGame) -> Iterable[StochasticGame]:
    for i, count in enumerate(g.action_counts):
        if count < 2:
            continue
        counts = list(g.action_counts)
        counts[i] -= 1
        for drop in reversed(range(count)):
            pay = {}
            trans = {}
            for (s, a), row in g.transitions.items():
                if a[i] == drop:
                    continue
                key = (s, a[:i] + (a[i] - int(a[i] > drop),) + a[i + 1 :])
                pay[key] = g.payoffs[s, a]
                trans[key] = row
            yield StochasticGame(g.states, tuple(counts), pay, trans)
    for removed in range(g.states - 1, 0, -1):
        for target in range(g.states):
            if removed == target:
                continue
            pay = {}
            trans = {}
            for (s, a), row in g.transitions.items():
                if s == removed:
                    continue
                key = (s - int(s > removed), a)
                merged = list(row)
                merged[target] += merged[removed]
                del merged[removed]
                pay[key] = g.payoffs[s, a]
                trans[key] = tuple(merged)
            yield StochasticGame(g.states - 1, g.action_counts, pay, trans)
    for key, row in g.transitions.items():
        support = [i for i, p in enumerate(row) if p]
        for source in support:
            for b in support:
                if source == b:
                    continue
                merged = list(row)
                merged[b] += merged[source]
                merged[source] = Fraction()
                yield replace(g, transitions={**g.transitions, key: tuple(merged)})


def polynomial_sweep(
    coefficients: Iterable[Fraction], points: Iterable[Fraction], *, bits: int = 32
) -> dict[str, Any]:
    """Solve p(x) >= 0 on the real line. Coefficients are in ascending order.

    Rational roots are recovered using the rational root theorem. For irrational
    endpoints return a defining square-free polynomial and disjoint Sturm brackets.
    """
    from .algebraic import RationalPolynomial, isolate_real_roots, polynomial_gcd
    from .elimination import gcd

    c = tuple(coefficients)
    xs = list(points)
    if not c or len(c) > 33 or not 1 <= bits <= 256:
        raise ValueError("expected degree at most 32 and 1..256 isolation bits")
    if any(not isinstance(x, Fraction) for x in (*c, *xs)):
        raise TypeError("Fraction inputs required")
    p = RationalPolynomial(c)
    result: dict[str, Any] = {
        "samples": [[str(x), str(p.evaluate(x))] for x in xs],
        "coefficients": list(map(str, c)),
        "boundaries": [],
    }
    if p.degree <= 0:
        result["nonnegative_on_open_cells"] = [c[0] >= 0]
        return result
    sf = p.divmod(polynomial_gcd(p, p.derivative()))[0].monic()
    denominator = 1
    for value in sf.coefficients:
        denominator = denominator // gcd(denominator, value.denominator) * value.denominator
        if denominator.bit_length() > 4096:
            raise ValueError("coefficient denominator limit")
    result["square_free"] = list(map(str, sf.coefficients))
    limit = Fraction(1, max(1 << bits, 4 * denominator**2))
    cells = []
    for lo, hi in isolate_real_roots(sf):
        cells.append(p.evaluate(lo) > 0)
        left = sf.evaluate(lo)
        while hi - lo > limit:
            mid = Fraction(hi + lo, 2)
            value = sf.evaluate(mid)
            if not value:
                lo = hi = mid
                break
            if value * left > 0:
                lo = mid
            else:
                hi = mid
        q = Fraction(lo + hi, 2).limit_denominator(denominator)
        if lo <= q <= hi and sf.evaluate(q) == 0:
            result["boundaries"].append({"rational": str(q)})
        else:
            result["boundaries"].append({"isolating_interval": [str(lo), str(hi)]})
    cells.append(p.leading > 0)
    result["nonnegative_on_open_cells"] = cells
    return result

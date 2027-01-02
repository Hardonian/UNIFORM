"""Bounded exact calculations for interactive views."""

from collections.abc import Iterator
from fractions import Fraction as Q
from typing import Any

from .bivariate import RationalInterval, prune_nd
from .elimination import MultivariatePolynomial as Poly
from .polytopes import RationalPolytope
from .rational import parse_rational


def curve(payload: dict[str, Any]) -> Iterator[dict[str, Any]]:
    """Two-state fixed-policy Bellman solution, including reducible chains."""
    cells = payload["policy"]
    if not isinstance(cells, list) or len(cells) != 2:
        raise ValueError("select an outcome in both states")
    (u, v, p), (w, z, q) = [tuple(map(parse_rational, cell)) for cell in cells]
    if not 0 <= p <= 1 or not 0 <= q <= 1:
        raise ValueError("switch probabilities must be in [0,1]")

    def stream() -> Iterator[dict[str, Any]]:
        for step in range(41):
            lam = Q(step, 40)
            d = lam + (1 - lam) * (p + q)
            mix = Q(1 - lam, d) if d else Q()
            points = [
                [str(a + p * mix * (b - a)), str(b + q * mix * (a - b))]
                for a, b in ((u, w), (v, z))
            ]
            yield {"step": step, "lambda": str(lam), "values": points}

    return stream()


def geometry(level: int) -> dict[str, Any]:
    if not 1 <= level <= 9:
        raise ValueError("level")
    x, y = Poly.var(0, 2), Poly.var(1, 2)
    domain = (RationalInterval(Q(), Q(1)),) * 2
    tree = prune_nd((x * y - Q(level, 20), x + y - 1), domain, 6)
    # Essential APS section at the quitting player's zero coordinate.
    from .polytopes import t_i_polytope
    from .quitting import QuittingGame

    quit_row = (Q(-1), Q(level, 10), Q(), Q())
    game = QuittingGame(4, {i: quit_row for i in range(1, 16)}, (Q(),) * 4)
    hull = RationalPolytope(tuple((Q(1), *(Q(j == i) for j in range(3))) for i in range(4)))
    section = t_i_polytope(game, 0, hull)
    assert section is not None
    return {"tree": tree, "section": [list(map(str, v[1:])) for v in section.vertices]}

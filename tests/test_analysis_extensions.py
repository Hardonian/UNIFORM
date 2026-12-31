from fractions import Fraction as Q

from uniform_lab.analysis_tools import minimize_game, polynomial_sweep
from uniform_lab.stochastic import StochasticGame


def test_structural():
    keys = [(s, (a,)) for s in range(3) for a in range(2)]
    game = StochasticGame(3, (2,), {k: (Q(1),) for k in keys}, {k: (Q(1, 3),) * 3 for k in keys})
    result = minimize_game(game, lambda g: g.payoffs[0, (0,)][0] > 0)
    assert result.states == 1 and result.action_counts == (1,)
    assert result.transitions[0, (0,)] == (Q(1),)
    result = minimize_game(game, lambda g: g.states >= 2)
    assert all(sum(p > 0 for p in row) == 1 for row in result.transitions.values())


def test_sensitivity():
    roots = polynomial_sweep(map(Q, [1, -6, 9]), [Q(1, 3)])
    assert roots["boundaries"] == [{"rational": "1/3"}]
    assert roots["nonnegative_on_open_cells"] == [True, True]
    roots = polynomial_sweep(map(Q, [0, -2, 0, 1]), [])
    a, b, c = roots["boundaries"]
    assert b == {"rational": "0"}
    assert Q(a["isolating_interval"][1]) < 0 < Q(c["isolating_interval"][0])
    assert roots["nonnegative_on_open_cells"] == [False, True, False, True]

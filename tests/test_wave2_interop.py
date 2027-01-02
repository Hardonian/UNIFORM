import json
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import MagicMock

import pytest

from tools.uniform_interop.linear import UnavailableSolver, solve
from tools.uniform_interop.provers import render, write
from tools.uniform_interop.training import audit, callback, export_policy, snap
from uniform_lab.stochastic import StochasticGame


def test_training():
    pay = {(0, (i,)): (F(i),) for i in range(2)}
    game = StochasticGame(1, (2,), pay, {k: (F(1),) for k in pay})
    assert snap([1, 1, 1], 2) == (F(1, 2), F(1, 2), 0)
    for name in ["gymnasium", "pettingzoo", "jaxmarl"]:
        env = SimpleNamespace(agents=["p"], possible_agents=["p"])
        profile = export_policy(game, env, name, [{"p": 0}], lambda *_: [1, 1])
        result = audit(game, profile, F(1, 100), F(1, 10))
        assert result["regret"] == result["scaled_bound"] == "1/2"
        assert result["uniform"] == "UNKNOWN"
        assert audit(game, profile, F(1, 2), F(1, 2))["horizon"] == 1
        for provider in ("mlflow", "wandb", "opentelemetry"):
            sink = MagicMock()
            callback(provider, sink)(result, 42)
            assert "1/2" in str(sink.mock_calls)
    with pytest.raises(ValueError):
        snap([-1, 2])


def test_integer():
    assert solve([[2]], [3], [1])["value"] == "3/2"
    assert solve([[2]], [3], [1], integers=(0,))["value"] == "1"
    with pytest.raises(RuntimeError, match="budget"):
        solve([[2]], [3], [1], integers=(0,), nodes=1)
    with pytest.raises(UnavailableSolver):
        solve([[2]], [3], [1], backend="absent")


@pytest.mark.parametrize("backend", ["highs", "scip", "qsopt_ex", "soplex"])
def test_backend(backend):
    try:
        result = solve([[2]], [3], [1], backend=backend)
    except UnavailableSolver:
        pytest.skip(f"{backend} unavailable")
    assert result["value"] == "3/2"


def test_provers(tmp_path):
    cert = {
        "schema_version": "uniform-cert-v2",
        "PrivateCorrelationDevice": {"probabilities": ["1/3", "2/3"]},
    }
    assert render(cert, ".v").endswith(
        "Definition w0_probabilities : list Q := [(1 # 3); (2 # 3)].\n"
    )
    assert render(cert, ".thy").endswith(
        'definition w0_probabilities :: "rat list" where '
        '"w0_probabilities = [(1 / 3), (2 / 3)]"\nend\n'
    )
    v1 = json.loads(Path("certificates/p5_sturm_solan_vieille_exact.cert.json").read_text("utf8"))
    for ext in (".thy", ".v"):
        path = tmp_path / ("UniformWitness" + ext)
        write(v1, path)
        assert "_sturm" in path.read_text("utf8")
        assert "_interval" in render(cert, ext, witness=v1)


def test_policy_iteration_against_enumeration():
    from tools.uniform_interop.training import _best_response

    pay = {(s, (a,)): (F(3 * s - a),) for s in range(3) for a in range(2)}
    kernel = {(s, (a,)): tuple(F((s + a) % 3 == j) for j in range(3)) for s, (a,) in pay}
    game = StochasticGame(3, (2,), pay, kernel)
    profile = (((F(1, 3), F(2, 3)),),) * 3
    for lam in [F(1), F(1, 2), F(1, 1000)]:
        v = game.discounted_values(profile, 1 - lam)
        best = _best_response(game, profile, lam, 0)
        assert tuple(
            (z - v[s][0],) for s, z in enumerate(best)
        ) == game.discounted_stationary_regret(profile, 1 - lam)

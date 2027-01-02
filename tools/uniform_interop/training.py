"""Training boundary. All returned probabilities and regret receipts are exact."""

import importlib
from collections.abc import Callable, Iterable, Mapping, Sequence
from fractions import Fraction as Q
from typing import Any

from uniform_lab.rational import parse_rational
from uniform_lab.stochastic import StationaryProfile, StochasticGame


def snap(weights: Iterable[object], denominator: int = 10000) -> tuple[Q, ...]:
    if not 1 <= denominator <= 10**9:
        raise ValueError("grid limit")
    raw = [Q(str(w)) for w in weights]
    total = sum(raw, Q())
    if total <= 0 or min(raw) < 0:
        raise ValueError("invalid policy")
    quota = [Q(x * denominator, total) for x in raw]
    counts = [int(q) for q in quota]
    for i in sorted(range(len(raw)), key=lambda i: counts[i] - quota[i])[
        : denominator - sum(counts)
    ]:
        counts[i] += 1
    return tuple(Q(c, denominator) for c in counts)


def export_policy(
    game: StochasticGame,
    env: Any,
    framework: str,
    states: Sequence[Any],
    policy: Callable[[Any, Any], Iterable[object]],
    denominator: int = 10000,
) -> StationaryProfile:
    """Caller supplies the finite state ordering and a distribution per agent observation."""
    if framework == "gymnasium":
        agents = [None]
    elif framework == "pettingzoo":
        agents = list(env.possible_agents)
    elif framework == "jaxmarl":
        agents = list(env.agents)
    else:
        raise ValueError("unknown framework")
    if len(agents) != game.players:
        raise ValueError("agent dimension")
    result = tuple(
        tuple(
            snap(policy(agent, state if agent is None else state[agent]), denominator)
            for agent in agents
        )
        for state in states
    )
    game.validate_profile(result)
    return result


def _best_response(
    game: StochasticGame, profile: StationaryProfile, lam: Q, player: int
) -> tuple[Q, ...]:
    """Exact Howard improvement with conservative tie breaking."""
    rewards, kernels = game._deviation_kernels(profile, player)
    policy = [0] * game.states
    beta = 1 - lam
    for _ in range(10000):
        response = game._replace_policy(profile, player, policy)
        v = game._discounted_player_values(response, beta, player)
        changed = False
        for s in range(game.states):
            scores = [
                lam * r + beta * sum((w * z for w, z in zip(row, v, strict=True)), Q())
                for r, row in zip(rewards[s], kernels[s], strict=True)
            ]
            best = max(scores)
            if best > v[s]:
                policy[s] = scores.index(best)
                changed = True
        if not changed:
            return v
    raise RuntimeError("policy improvement budget exhausted")


def audit(game: StochasticGame, profile: StationaryProfile, lam: Q, epsilon: Q) -> dict[str, Any]:
    lam, epsilon = parse_rational(lam), parse_rational(epsilon)
    if not 0 < lam <= 1 or epsilon < 0:
        raise ValueError("discount or epsilon")
    beta = 1 - lam
    values = game.discounted_values(profile, beta)
    best = [_best_response(game, profile, lam, i) for i in range(game.players)]
    regret = [[best[i][s] - v for i, v in enumerate(row)] for s, row in enumerate(values)]
    residual = game.exact_stationary_bellman_residual(profile, beta)
    guard = Q(max(map(max, residual)), lam)
    peak = max(map(max, regret))
    if peak > guard:
        raise ArithmeticError("Bellman contraction bound violated")
    # If V is harmonic on path and superharmonic under every deviation,
    # r <= V + beta/lambda (V-PV) + guard. The potential term telescopes.
    harmonic = True
    span = Q()
    for i in range(game.players):
        v = [x[i] for x in values]
        span = max(span, max(v) - min(v))
        _, kernel = game.induced(profile, i)
        _, dev = game._deviation_kernels(profile, i)

        def mean(row: Sequence[Q], v: Sequence[Q] = v) -> Q:
            return sum((x * y for x, y in zip(row, v, strict=True)), Q())

        for s, row in enumerate(kernel):
            harmonic &= mean(row) == v[s] and all(mean(t) <= v[s] for t in dev[s])
    cost = Q(beta * span, lam)
    slack = epsilon - guard
    uniform = harmonic and (slack > 0 or (slack == 0 and cost == 0))
    horizon = max(1, -(-cost // slack)) if uniform and cost else 1
    return {
        "regret": str(peak),
        "exploitability": str(max(map(sum, regret))),
        "scaled_bound": str(guard),
        "discounted_ok": peak <= epsilon,
        "uniform": "CERTIFIED_BOUND" if uniform else "UNKNOWN",
        "horizon": horizon if uniform else None,
        "lambda_max": str(Q(1, horizon)) if uniform else None,
        "profile": [[list(map(str, p)) for p in state] for state in profile],
    }


def callback(provider: str, sink: Any = None) -> Callable[[Mapping[str, Any], int], None]:
    """Log rational strings without lossy numeric coercion. Only use explicit runs."""
    if provider not in ("opentelemetry", "wandb", "mlflow"):
        raise ValueError("provider")
    if sink is None:
        if provider == "opentelemetry":
            sink = importlib.import_module("opentelemetry.trace").get_tracer("uniform")
        else:
            sink = importlib.import_module(provider)

    def emit(report: Mapping[str, Any], step: int) -> None:
        data = {
            k: str(parse_rational(report[k])) for k in ("regret", "exploitability", "scaled_bound")
        }
        if provider == "opentelemetry":
            with sink.start_as_current_span("uniform.audit") as span:
                span.set_attributes(dict(data, step=step))
        elif provider == "wandb":
            sink.log(data, step=step)
        else:
            sink.log_dict(data, f"uniform/step-{step}.json")

    return emit

"""Parallel integer fictitious play with exact independent regret replay."""

from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from typing import Any

from .rational import parse_rational

Matrix = list[list[Q]]
Counts = tuple[list[int], list[int]]


def _play(job: tuple[Matrix, Matrix, int, int]) -> Counts:
    a, b, steps, seed = job
    m, n = len(a), len(a[0])
    x, y = [0] * m, [0] * n
    x[seed % m] = y[seed % n] = 1
    left = [r[seed % n] for r in a]
    right = b[seed % m].copy()
    for _ in range(steps - 1):
        i = left.index(max(left))
        j = right.index(max(right))
        x[i] += 1
        y[j] += 1
        for k in range(m):
            left[k] += a[k][j]
        for k in range(n):
            right[k] += b[i][k]
    return x, y


def screen(
    a: Matrix,
    b: Matrix,
    epsilon: Q,
    steps: int = 256,
    workers: int = 2,
    accelerator: Callable[[Matrix, Matrix, int], Counts] | None = None,
) -> dict[str, Any] | None:
    a, b = ([[parse_rational(t) for t in r] for r in table] for table in (a, b))
    epsilon = parse_rational(epsilon)
    if (
        not a
        or not a[0]
        or len(a) != len(b)
        or any(len(r) != len(a[0]) for r in a + b)
        or not 1 <= steps <= 1000000
        or not 1 <= workers <= 16
        or epsilon < 0
    ):
        raise ValueError("invalid screening input")
    jobs = [(a, b, steps, i) for i in range(4)]
    if workers == 1:
        proposals = list(map(_play, jobs))
    else:
        with ProcessPoolExecutor(workers) as pool:
            proposals = list(pool.map(_play, jobs))
    if accelerator:
        try:
            proposals.append(accelerator([r.copy() for r in a], [r.copy() for r in b], steps))
        except (ImportError, RuntimeError):
            pass
    best: dict[str,Any] | None = None
    for x, y in proposals:
        if (
            len(x) != len(a)
            or len(y) != len(a[0])
            or any(type(i) is not int or i < 0 for i in x + y)
            or sum(x) != steps
            or sum(y) != steps
        ):
            continue
        regrets = []
        for table, p, q in ((a, x, y), (list(zip(*b, strict=True)), y, x)):
            values = [sum((u * Q(v, steps) for u, v in zip(r, q, strict=True)), Q()) for r in table]
            regrets.append(
                max(values) - sum(t * Q(w, steps) for t, w in zip(values, p, strict=True))
            )
        if max(regrets) <= epsilon and (best is None or max(regrets) < Q(best["maximum_regret"])):
            best = {
                "profile": [[str(Q(w, steps)) for w in row] for row in (x, y)],
                "maximum_regret": str(max(regrets)),
                "epsilon": str(epsilon),
                "status": "ORACLE_VERIFIED",
            }
    return best

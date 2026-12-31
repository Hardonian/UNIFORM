import json
from fractions import Fraction as Q

import pytest

from uniform_lab.bivariate import RationalInterval as I
from uniform_lab.bivariate import krawczyk, prune_nd, verify_exclusion
from uniform_lab.elimination import MultivariatePolynomial as P
from uniform_lab.elimination import puiseux, triangular


def test_symbolic():
    pytest.importorskip("sympy")
    x, y = (P.var(i, 2) for i in range(2))
    basis, points = triangular((x - y, y**2 - 1))
    assert len(basis) == 2 and points == [(-1, -1), (1, 1)]
    assert triangular((x, x - 1))[1] == []
    with pytest.raises(ValueError):
        triangular((x - y,))
    with pytest.raises(ValueError):
        triangular((x**13, y))
    answer = puiseux(y**2 - x)
    assert answer["discriminant"] == ["0", "4"]
    assert {b["series"]["1/2"] for b in answer["branches"]} == {"1", "-1"}
    assert all(not b["residual"] for b in answer["branches"])
    series = puiseux(y**2 - x - x**2, 2)
    assert any(
        b["series"] == {"1/2": "1", "3/2": "1/2"} and b["residual"] == {"3": "1/4"}
        for b in series["branches"]
    )


def test_box_tree():
    x, y, z = (P.var(i, 3) for i in range(3))
    cube = (I(Q(-2), Q(2)),) * 3
    eq = (x + y - 1, x - y, z - 1)
    assert krawczyk(eq, cube) == (I(Q(1, 2), Q(1, 2)),) * 2 + (I(Q(1), Q(1)),)
    assert prune_nd(eq, cube)["status"] == "UNKNOWN"
    bad = (x * y - 1, x + y, z)
    tree = json.loads(json.dumps(prune_nd(bad, cube, 10)))
    from jsonschema import validate

    from uniform_lab.resources import load_schema

    validate(tree, load_schema("box-tree-v1.schema.json"))
    assert tree["children"] and verify_exclusion(bad, cube, tree)
    tree["children"].pop()
    assert not verify_exclusion(bad, cube, tree)
    with pytest.raises(ValueError):
        prune_nd(bad, cube, 17)
    with pytest.raises(ValueError):
        krawczyk(eq, cube[:2])

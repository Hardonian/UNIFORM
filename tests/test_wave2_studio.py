import asyncio
from fractions import Fraction as F

import pytest

from uniform_lab.studio import curve, geometry
from uniform_lab.terminal import dashboard


def test_stream():
    points = list(curve({"policy": [["1/2", 1, 0], [0, 1, 1]]}))
    assert len(points) == 41 and points[0]["values"][0] == ["1/2", "1/2"]
    for item in points:
        assert F(item["values"][0][1]) == F(1, 2) * (1 - F(item["lambda"]))
    assert next(curve({"policy": [[1, 1, 0], [0, 0, 0]]}))["values"][0] == ["1", "0"]
    with pytest.raises(ValueError):
        curve({"policy": []})
    with pytest.raises(ValueError):
        curve({"policy": [[1, 0, 2], [0, 1, 0]]})
    assert geometry(8)["tree"]["status"] == "UNSAT"
    with pytest.raises(ValueError):
        geometry(11)


def test_tui():
    pytest.importorskip("textual")

    async def exercise():
        app = dashboard()
        async with app.run_test() as pilot:
            await pilot.press("r")
            await app.workers.wait_for_complete()
            assert "PROPOSED" in str(app.query_one("#receipt").content)
            assert "4 of 4" in str(app.query_one("#search").content)

    asyncio.run(exercise())

import json
import subprocess
from fractions import Fraction as Q
from pathlib import Path

import pytest

from scripts.replay_lrat import reconstruct
from uniform_lab.lean_exporter import export_semantic
from uniform_lab.screen_wave import screen


def test_screen():
    a = [[Q(1), Q(-1)], [Q(-1), Q(1)]]
    b = [[-x for x in r] for r in a]
    assert screen(a, b, Q(0), steps=1, workers=1, accelerator=lambda *_: ([1, 0], [0, 1])) is None
    assert (
        screen(a, b, Q(0), steps=2, workers=1, accelerator=lambda *_: ([1, 1], [1, 1]))[
            "maximum_regret"
        ]
        == "0"
    )
    assert screen(a, b, Q(1), workers=2) == screen(a, b, Q(1), workers=1)


def test_rup():
    cnf = "p cnf 2 3\n1 2 0\n-1 0\n-2 0"
    assert "refutation" in reconstruct(cnf, "4 2 0 2 1 0\n5 0 4 3 0")
    with pytest.raises(ValueError):
        reconstruct(cnf, "4 0 1 2 0")


@pytest.mark.lean
def test_kernel():
    if not Path("lean/.lake/build/lib/lean/Uniform.olean").exists():
        pytest.skip("build Uniform first")
    from scripts.release_parity import find_lake, main

    lake = find_lake()
    main()
    for path in [
        "benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json",
        "certificates/p5_sturm_3p_irrational.cert.json",
    ]:
        source = export_semantic(json.loads(Path(path).read_text("utf8")))
        run = subprocess.run(
            [lake, "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd="lean",
            input=source,
            encoding="utf8",
            capture_output=True,
        )
        assert run.returncode == 0, run.stdout + run.stderr
        assert run.stdout.count("depends on axioms:") == source.count("#print axioms")
        for line in run.stdout.split("depends on axioms: [")[1:]:
            assert set(line.split("]")[0].replace("\n", " ").replace(" ", "").split(",")) <= {
                "propext",
                "Quot.sound",
                "Classical.choice",
            }
    source = reconstruct("p cnf 2 3\n1 2 0\n-1 0\n-2 0", "4 2 0 2 1 0\n5 0 4 3 0")
    subprocess.run(
        [lake, "env", "lean", "--stdin"], cwd="lean", input=source, encoding="utf8", check=True
    )

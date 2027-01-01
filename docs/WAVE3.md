# Local verification and profiling

Run from the checkout with Lean 4.36.0, Rust and the Python dev environment.
From `lean/`, run `lake build Uniform UniformTest` and
`lake exe uniform-verify ../certificates/*.cert.json` in a shell with glob expansion.
The native executable requires no Python. It accepts the seven reviewed JSON documents
embedded from `lean/Reviewed.json`, independent of whitespace and object key order.
It checks rational fields, regret bounds and square-free Sturm brackets by exact
sign variation. A different receipt needs separate review. This closed-set check
does not derive arbitrary game semantics from JSON.

From the checkout root run `python scripts/release_parity.py`. It checks that Python,
Rust and the Lean executable accept the seven receipts and reject a changed regret.
It also asks the Lean kernel for the axiom dependencies of every named theorem.
This checks theorem links separately from numerical replay. Run
`pytest -q tests/test_wave3.py tests/test_wave2_semantics.py` for the four
reviewed semantic mappings, including the two-state discounted and golden-root cases.

## Proof reconstruction

Use CaDiCaL with `--lrat --no-binary input.cnf proof.lrat` and expect exit 20
for an unsatisfiable input. Run `python scripts/replay_lrat.py input.cnf proof.lrat`.
The importer supports one clause per line, positive RUP hints and deletions,
up to ten variables and 256 input clauses. It checks unit propagation, generates
an entailment per derived clause and uses kernel reduction to derive False from
the input clause hypotheses. Binary traces and general RAT hints are unsupported.

## Interactive tools

`UniformTest.Tooling` demonstrates the finite game syntax and simplifier.
Open `lean/UniformTest/SignTable.lean` in a Lean editor for the optional widget.
It is built with the tests, outside the library import graph. Check it with
`lake env lean -DwarningAsError=true UniformTest/SignTable.lean` from `lean/`.

`uniform_lab.screen_wave.screen` accepts two payoff matrices and an exact regret
budget. CPU workers start from deterministic action pairs. An optional accelerator
callback returns integer counts, which undergo the same rational replay. No
candidate is returned when all proposals miss the budget.

## Build measurements

The CI cache uses an exact OS, architecture, toolchain, manifest, Lake config
and source key. Lake still checks the build. To repeat a targeted profile run
`lake env lean -Dprofiler=true Uniform/Phase11/SemialgCurve.lean` and substitute
the other module paths below. These Windows observations are category timings,
which can overlap.

| Module | Imports | Tactics |
| --- | ---: | ---: |
| Phase11/SemialgCurve | 14.2 s | 3.06 s |
| Phase11/CommunicatingComponents | 3.03 s | 1.09 s |
| Cert/SturmSoundness | 1.84 s | 1.39 s |

No split was made. The profiles do not establish a measurable benefit from
adding another import boundary.

# UNIFORM Lab

[![CI](https://github.com/Hardonian/UNIFORM/actions/workflows/ci.yml/badge.svg)](https://github.com/Hardonian/UNIFORM/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Python](https://img.shields.io/badge/python-3.11%2B-blue.svg)](pyproject.toml)

Exact-arithmetic research workbench for finite multiplayer quitting/stochastic games, with a Lean 4 library and explicit trust boundaries.

[Quickstart](#quickstart) · [Architecture](docs/ARCHITECTURE.md) · [MathEconLib #991 alignment](docs/MATHECONLIB_991_ALIGNMENT.md) · [Citation](CITATION.cff)

The package is deliberately scoped. A finite grid minimum is evidence about that grid, an SMT result is about the emitted bounded formula, and an elimination polynomial supplies necessary interior-candidate conditions unless back-substitution is completed. None of these artifacts alone proves or disproves the general uniform-equilibrium conjecture.

[![Python](https://img.shields.io/badge/Python-3.11%2B-3776AB?logo=python&logoColor=white)](https://www.python.org/)
[![Lean 4](https://img.shields.io/badge/Lean_4-machine_checked-111827)](https://lean-lang.org/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

> **Portfolio signal:** UNIFORM is the exact-arithmetic research flagship: it makes solver-backed results auditable by separating finite-scope evidence, machine-checked claims, and open conjectures.

## Quickstart

Python 3.11+ is required; Lean gates need `elan`/`lake`.

```bash
uv sync --frozen --extra dev --extra solvers
./scripts/verify_all.sh
```

`verify_all.sh` runs `lake build`, `lake lint`, the public-theorem axiom gate, `pytest -q`,
`ruff check .`, `mypy`, and the secret scan with per-step timings.

## Install

```bash
python -m pip install uniform-lab
uniform --version
uniform doctor
```

For a source checkout with both optional SMT backends:

```bash
uv sync --frozen --extra dev --extra solvers
uv run uniform validate-game examples/one_player_zero.json
```

Rust and Lean are optional for the Python package. They are required for the complete repository release gate. For zero-friction Linux onboarding in VS Code Dev Containers or GitHub Codespaces, use [.devcontainer/devcontainer.json](.devcontainer/devcontainer.json).

## Verification & Trust-Boundary Matrix

| Layer | Status | Exact Scope & Trust Boundary |
| :--- | :--- | :--- |
| **Exact Python arithmetic** | Verified | `fractions.Fraction` periodic evaluation, Sturm root isolation + exact bisection, Farkas checks, and exact rational polytopes; strictly scoped to the stated finite-period or finite-horizon class. |
| **Lean 4 kernel-checked** | Verified | 174 public theorems in `lean/Uniform/*.lean` plus freshly exported arithmetic regret certificates compiled with `lake env lean`; `#print axioms` audited strictly inside `{propext, Classical.choice, Quot.sound}` (zero `sorry`/`admit`/`native_decide`/`Lean.ofReduceBool`/custom axioms). One-step `Tree.weighted` scope caveat: see [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md). |
| **Optional external SMT checkers (`carcara` / `drat-trim`)** | Optional (`SKIP` when absent) | `scripts/check_smt_proofs.py` invokes `carcara` (Alethe/cvc5) and `drat-trim` (DRAT/LRAT) when on `PATH`; when absent, semantic UNSAT proof checking is honestly `SKIP`ped and only structural trace auditing runs. |
| **Not yet formalized in Lean** | Scoped / paused | Arbitrary-depth `Tree.weighted` recursion, history-dependent 2-state MDP reduction, and general uniform-equilibrium proofs over arbitrary strategies; MathEconLib #991 alignment status and pause boundary are documented in [docs/MATHECONLIB_991_ALIGNMENT.md](docs/MATHECONLIB_991_ALIGNMENT.md) and [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md). |

### Optional external semantic proof checking

With `cvc5`, `carcara`, `cadical`, and `drat-trim` on `PATH`, UNSAT proofs can be retained and checked independently:

```bash
uniform solve QUERY.smt2 --solver cvc5 --proof --output-dir solver-output/run
uv run python scripts/check_smt_proofs.py --search-dir solver-output/run
uv run pytest -m proofcheck -v tests/test_smt_proof_harness.py
```

Both the cvc5 command-line and Python-binding paths render Alethe proofs. Persistence keeps `cvc5.native-proof.txt` beside the exact original query bytes in `cvc5.native-proof.smt2`, so standalone solves and campaigns are self-contained. A harness `SKIPPED` result means no semantic proof check occurred; the `proofcheck` pytest gate instead requires real Carcará and drat-trim passes when those tools are present. The CI `proofcheck` job installs released cvc5, Carcara, CaDiCaL, and a pinned drat-trim build, and runs that gate on every push and pull request.

## What is independently checked?

| Component | Exact scope | Important boundary |
|---|---|---|
| Periodic certificate | Values and all deterministic unilateral policies of the stated period | Does not cover arbitrary nonperiodic strategies |
| Finite grid | Every profile on the stated rational grid when `complete_global_grid` is true | Does not establish a continuous-domain lower bound |
| SAT model check | Solver assignments re-evaluated with Python `Fraction` arithmetic | Algebraic/unparsed values are rejected |
| UNSAT result | Stamped bounded solver result; optional native proof is retained | Optional external Carcara/drat-trim gate via `scripts/check_smt_proofs.py`; without it, native SMT proof semantics are not independently checked |
| Farkas certificate | Exact `λ ≥ 0`, `λᵀA = 0`, and `λᵀb < 0` checks | Applies only to linear systems |
| SMT trace audit | Unique IDs, backward premise references, and final contradiction marker | Explicitly not a semantic Alethe proof checker |
| Lean export | Recomputes reported rational regrets and their common bound | Does not derive values from the game/profile semantics |
| Elimination | Exact resultants and isolated univariate eliminant roots | Three-/four-player outputs require back-substitution to confirm solutions |
| 2D Bivariate Engine | Exact branch-and-prune box interval UNSAT certificate | Certified absence of roots over rational sub-boxes in $(0, 1)^2$ |
| Lean library | The checked-in theorem statements compiled by Lake/Mathlib | Includes Affine Decomposition and Indifference Principle without sorry |

## Common workflows

```bash
# Exact bounded-period certificate
uniform periodic GAME.json PROFILE.json

# Complete rational-grid enumeration
uniform grid GAME.json --denominator 2 --period 2 --output grid.json

# Export, run, stamp, and cross-check Z3 and cvc5
uniform solve-campaign GAME.json --period 2 --epsilon 1/10 \
  --solvers z3 cvc5 --output-dir solver-output/run

# Discounted stationary stochastic-game campaign
uniform stochastic-solve-campaign GAME.json --beta 9/10 --epsilon 1/20 \
  --solvers z3 cvc5 --output-dir solver-output/stochastic

# Exact symbolic elimination (interior stationary candidates)
uniform eliminate GAME.json

# Exact 2D bivariate interval branch-and-prune root exclusion
uniform bivariate-prune GAME.json --max-evaluations 500

# Local browser workbench; loopback is the safe default
uniform serve --host 127.0.0.1 --port 8080 --open
```

Run `uniform --help` and see [docs/CLI.md](docs/CLI.md) for the complete command surface. JSON interfaces are versioned in [schemas](schemas); those schemas and representative examples are bundled in the wheel and available through `uniform_lab.load_schema()` and `uniform_lab.load_example()`.

## Candidate experiments

The repository includes two complete denominator-2, period-2 enumerations, each containing 6,561 independent periodic profiles:

- `examples/solan_vieille_2002.json`
- `examples/adversarial_candidate_46876.json`

The observed minima are exact for those finite grids and the stated same-period deviation class. They are not advertised as global lower bounds over the continuous strategy space. `scripts/reproduce_all.py` reruns the enumerations instead of trusting checked-in numbers.

## Repository release gate

```bash
uv sync --frozen --extra dev --extra solvers
uv run pytest -q --cov=uniform_lab --cov-fail-under=80
uv run ruff check .
uv run mypy

cargo fmt --manifest-path rust-scanner/Cargo.toml -- --check
cargo clippy --manifest-path rust-scanner/Cargo.toml --all-targets -- -D warnings
cargo test --manifest-path rust-scanner/Cargo.toml --release

cd lean && lake build && cd ..
uv run python scripts/reproduce_all.py
uv build
uvx twine check dist/*
```

The audit runner writes `audit_certificate.json` with hashes and a `SCOPED_RELEASE_CHECKS_PASSED` verdict. Timing and timestamps are informative metadata, not reproducibility claims.

Run `uv run pytest -m lean` to compile and axiom-audit freshly exported Lean 4 certificates, and `uv run python scripts/build_solan_vieille_bundle.py` to regenerate the gitignored Solan–Vieille handoff bundle.
See [docs/VERIFICATION_SOLAN_VIEILLE_2026-12-18.md](docs/VERIFICATION_SOLAN_VIEILLE_2026-12-18.md) for the pinned toolchain matrix, verbatim `#print axioms` audit, and bundle SHA-256 checksums; current module map and pause boundary are in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

The included Dockerfile provides a pinned verification environment:

```bash
docker build -t uniform-release .
docker run --rm uniform-release
```

## Development and release status

`1.0.0rc1` is the API-stabilization release candidate. See [CHANGELOG.md](CHANGELOG.md), [CONTRIBUTING.md](CONTRIBUTING.md), [SECURITY.md](SECURITY.md), [docs/WORKED_EXAMPLES.md](docs/WORKED_EXAMPLES.md), [docs/RELEASE_CHECKLIST.md](docs/RELEASE_CHECKLIST.md), and [CITATION.cff](CITATION.cff).

The project is licensed under Apache-2.0.

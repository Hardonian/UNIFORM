# UNIFORM Lab

[![CI](https://github.com/Hardonian/UNIFORM/actions/workflows/ci.yml/badge.svg)](https://github.com/Hardonian/UNIFORM/actions/workflows/ci.yml)
[![Axiom Audit](https://img.shields.io/badge/Lean_4.36.0_Axioms-standard_only-16a34a)](scripts/check_lean_axioms.py)
[![Cert Schema](https://img.shields.io/badge/Cert_Schema-uniform--cert--v1-0ea5e9)](schemas/uniform-cert-v1.schema.json)
[![Python](https://img.shields.io/badge/Python-3.11%2B-3776AB?logo=python&logoColor=white)](https://www.python.org/)
[![Lean 4](https://img.shields.io/badge/Lean_4.36.0-machine_checked-111827)](https://lean-lang.org/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Proof-carrying equilibrium certificates & interop for stochastic games — Lean 4.36.0 + exact rational/Sturm-algebraic Python oracle.**

`UNIFORM` is a standalone, float-free verification, interoperability, and benchmark platform for EconCS, numerical game-theory, and multi-agent AI/MARL researchers — enabling zero-Lean verification of exact rational and Sturm-isolated real-algebraic equilibrium certificates (`uniform-cert-v1`) alongside a complete, `0 sorry` Lean 4.36.0 formalization of Cardozo (`arXiv:2612.27766v1`, `arXiv:2612.27767v1`), Phase 7 pathwise play-law & period-`p` certificates, and Phase 8 computable Sturm root isolation.

[3-Command Quickstart](#3-command-quickstart) · [Interop Matrix](#interop-matrix) · [Frontier Status](#phase-712-frontier-status) · [Release Notes (`v2.0.0-rc4`)](docs/PHASE12_RELEASE_NOTES.md) · [Phase 11 Notes](docs/PHASE11_RELEASE_NOTES.md) · [Phase 10 Notes](docs/PHASE10_RELEASE_NOTES.md) · [Phase 9 Notes](docs/PHASE9_RELEASE_NOTES.md) · [Release Scorecard](docs/RELEASE_SCORECARD.json) · [Theorem Index](THEOREMS.md) · [Proof Contract](AGENT_PROOF_CONTRACT.md) · [Citation](CITATION.cff)

The package keeps strict trust boundaries between computational and formal claims: every benchmark and certificate carries an explicit `LEAN_VERIFIED`, `ORACLE_VERIFIED`, or `PROPOSED` label, exact Python verification uses zero IEEE-754 floats (`fractions.Fraction` + Sturm chains), and Lean 4 theorems are machine-checked by the Lean 4.36.0 kernel strictly inside standard axioms `{propext, Classical.choice, Quot.sound}` (`0 sorry`).

## 3-Command Quickstart

Verify Lean-grounded and Sturm-algebraic equilibrium certificates without writing Lean (Python 3.11+ stdlib only):

```bash
# 1. Verify Solan-Vieille rational witness & P5 Sturm algebraic witnesses via the standalone oracle
./scripts/verify_oracle.sh certificates/solan_vieille_4p_quitting.cert.json certificates/p5_sturm_solan_vieille_exact.cert.json

# 2. Run the full Phase 8 benchmark suite (with Lean provenance cross-checks)
python3 scripts/run_benchmarks.py --markdown

# 3. (Optional, requires Lean 4.36.0) Rebuild & run the full public+private axiom audit
cd lean && lake build Uniform UniformTest && cd .. && python3 scripts/check_lean_axioms.py --json
```

## Interop Matrix

| Adapter / Tool | Format / Protocol | Exact Arithmetic & Safety Guard | Entry Point |
| :--- | :--- | :--- | :--- |
| **Standalone Certificate Oracle** | `uniform-cert-v1` JSON (Draft 2020-12) | Pure-`Fraction` + P5 Sturm real-algebraic arithmetic; rejects floats, non-canonical rationals, invalid simplexes, ambiguous Sturm intervals, tampered hashes | `tools/uniform_cert/` · `./scripts/verify_oracle.sh` |
| **Gambit Adapter** | Gambit `.nfg` (`NFG 1 R` import/export) & minimal perfect-information `.efg` (`EFG 2 R`) | Exact rational `p/q` parsing; rejects `NFG 1 D` / decimal float coercion (`GambitFloatCoercionError`) and unsupported `.efg` features explicitly | `tools/uniform_interop/gambit_adapter.py` |
| **OpenSpiel / MARL Adapter** | Finite Markov & P4 multi-state non-absorbing games (`MarkovGameSpec` + optional `pyspiel` `Protocol`) | Explicit `1/λ` scaling guard between unnormalized `∑ γ^t r_t` and UNIFORM `λ ∑ (1-λ)^t r_t`; P2 `pathwise_liminf_limsup_spe` tag support; CPU-only tests with zero C++ builds | `tools/uniform_interop/openspiel_adapter.py` |
| **Independent Rust Cert Oracle** | `uniform_cert_rs` (`verify`, `sturm`) | `#![forbid(unsafe_code)]`, zero-float arbitrary-precision `BigInt`/`BigRat`, Sturm chains, FIPS 180-4 SHA-256; bit-for-bit parity with Python & Lean | `rust-scanner/src/{exact_rat,sturm,cert}.rs` |
| **Unified CLI & MCP Server** | `uniform` CLI + stdio JSON-RPC 2.0 MCP (`uniform mcp-serve`) | `cert-verify`, `cert-diff`, `bench`, `interop-gambit`, `export-latex`, `export-lean-farkas`, `export-lean-sturm`, `init`, `repro`, `doctor --fix`, and [six read-only MCP tools](docs/ASTRA_WORKBENCH.md) | `src/uniform_lab/{cli,cert_ops,mcp,workbench,repro}.py` |
| **Numerical-to-Formal Bridge** | `propose → verify → certify` | Independently recomputes exact values & unilateral regret, rejects invalid/excess-regret profiles, emits honest `ORACLE_VERIFIED` `uniform-cert-v1` draft + semantic Lean 4 Farkas/Sturm proofs | `tools/uniform_interop/bridge.py` · `src/uniform_lab/lean_exporter.py` |

## Phase 7–12 Frontier Status

| Frontier | Scope | Lean 4.36.0 Status | Python Oracle / Interop Status |
| :---: | :--- | :---: | :---: |
| **P0** | Constructive Solan–Vieille horizon & discount bounds `T₀(ε)`, `l₀(ε)` | **DONE** (`Uniform.Phase7.ConstructiveBounds`) | **DONE** (`certificates/solan_vieille_4p_quitting*.cert.json`) |
| **P1** | General period-`p` proof-carrying certificate checker & semantic bridge | **DONE** (`Uniform.Phase7.PeriodicCertificate`) | **DONE** (`tools/uniform_cert`, `cyclic_3p_period3_witness`) |
| **P2** | Pathwise `liminf`/`limsup` uniform equilibrium & SPE extension of `at_most_four` | **DONE** (absorbing pathwise in `Uniform.Phase7.PlayLaw`; expected Cesàro subgame SPE in `Uniform.Phase9.PathwiseSPEHelpers`; pathwise subgame expectation `E[liminf avg_n]` / `E[limsup avg_n]` via Fatou/reverse-Fatou in `Uniform.Phase10.PathwiseSubgameSPE`) | **DONE** (`pathwise_liminf_limsup_spe` tag + `p2_bounds` envelope validator + `LEAN_VERIFIED` benchmark entry) |
| **P3** | Arbitrary-depth `WeightedTree` supermartingale detection & `Tree.Pure` | **DONE** (`Uniform.Phase7.TreeIdentification`) | N/A (Lean proof layer) |
| **P4** | Multi-state non-absorbing Mertens–Neyman / Solan–Vieille stochastic games | **TRACK A DONE / TRACK B REDUCTIONS + GAP DONE** (general arbitrary-graph `MertensNeyman1981Stmt` **CLOSED** in `Uniform.Phase11.MertensNeymanProof`; general `n`-player `CorrelatedMinmax`, `CommunicatingComponents` DAG/finite-exit reductions, 1-lag `GrimTriggerCE`, universal `n`-player stage-autonomous folk theorem & strict `1/2 < 3/4` public-vs-private minmax gap **DONE** in `Uniform.Phase11.AutonomousDevice`; general `n ≥ 3` non-absorbing public-device `SolanVieille2002CorrelatedEqStmt` **OPEN**) | **DONE** (`multi_state_non_absorbing` schema, OpenSpiel `1/λ` invariance & non-absorbing cycle checker, 2 `LEAN_VERIFIED` 2-state benchmarks) |
| **P5** | Sturm-sequence real-algebraic root certification & `ℚ[z]/(p(z))` bridge | **DONE** (general-degree squarefree Sturm soundness in `Uniform.Cert.SturmSoundness`; in-kernel `ℚ[z]/(p(z))` arithmetic + zero-regret Solan–Vieille `Game.Delivers` / `IsUniformEquilibriumPayoff` bridge in `Uniform.Cert.QuotientField`; semantic Lean 4 Farkas & Sturm exporters) | **DONE** (`tools/uniform_cert/sturm.py` + Rust `sturm.rs` bit-for-bit matched to Lean + 11/11 `LEAN_VERIFIED` benchmarks) |
| **P6** | Premier Lean 4 Lab Toolbench (`Uniform.Phase12`) | **DONE** (reusable tactics `uniform_simplex_bool`, `decide_sturm_root`, `uniform_bellman_const` in `Uniform.Phase12.Tactics`; Blackwell–Ferguson 1968 Big Match uniform value `1/2` + stationary non-optimality separation & final two benchmark receipts in `Uniform.Phase12.BenchmarkReceipts`) | **DONE** (Rust independent oracle, unified `uniform` CLI, stdio MCP server `uniform mcp-serve`, live Web Cert/Benchmark API, AST zero-float & cross-stack trust-boundary auditors) |

## Cardozo (2026) Formalization (`arXiv:2612.27766v1`)

[`lean/Uniform/CardozoAbsorbing2026.lean`](lean/Uniform/CardozoAbsorbing2026.lean) (backed by 18 supporting modules in [`lean/Uniform/Cardozo/`](lean/Uniform/Cardozo/)) machine-checks Theorem 1 and Corollary 1 of Marcos Cardozo, *Uniform equilibrium in absorbing games with finitely many players* (`arXiv:2612.27766v1`):

- **`Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite`**: Every finite *n*-player absorbing game possesses a uniform equilibrium payoff.
- **`Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite`**: Every finite *n*-player quitting game possesses a uniform equilibrium payoff.
- **Verification scope:** 19 Cardozo modules (`0 sorry`, `0` custom axioms) inside 43 non-frontier `lean/Uniform/**/*.lean` files (1,052 total machine-checked theorems and lemmas under `leanprover/lean4:v4.36.0`).

Verify directly from a clean checkout:

```bash
cd lean && lake build Uniform.CardozoAbsorbing2026
lake env lean -c /dev/null --stdin <<'EOF'
import Uniform.CardozoAbsorbing2026
#print axioms Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite
#print axioms Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite
EOF
```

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

Rust and Lean are optional for the Python package. They are required for the complete repository release gate. For VS Code Dev Containers or GitHub Codespaces, use [.devcontainer/devcontainer.json](.devcontainer/devcontainer.json).

## Verification & Trust-Boundary Matrix

| Layer | Status | Exact Scope & Trust Boundary |
| :--- | :--- | :--- |
| **Exact Python arithmetic** | Verified | `fractions.Fraction` periodic evaluation, Sturm root isolation + exact bisection, Farkas checks, and exact rational polytopes; strictly scoped to the stated finite-period or finite-horizon class. |
| **Lean 4.36.0 kernel-checked** | Verified | Full promoted Lean 4.36.0 library (`0 sorry`, `0` custom axioms, **141** audited modules, **6,218** kernel theorems: 4,103 public, 2,115 private, **2,826** definitions) covering Cardozo (`arXiv:2612.27766v1`) absorbing/quitting uniform equilibrium ([`CardozoAbsorbing2026.lean`](lean/Uniform/CardozoAbsorbing2026.lean)), Cardozo (`arXiv:2612.27767v1`) quitting-game SPE ([`CardozoQuittingSPE2026.lean`](lean/Uniform/CardozoQuittingSPE2026.lean)), Phase 7–11 pathwise play-law equilibrium, pathwise subgame SPE (`Uniform.Phase10.PathwiseSubgameSPE`), general-degree Sturm soundness & in-kernel `ℚ[z]/(p(z))` Solan–Vieille bridge (`Uniform.Cert.SturmSoundness`, `Uniform.Cert.QuotientField`), general arbitrary-graph Mertens–Neyman (1981) uniform value (`Uniform.Phase11.MertensNeymanProof`), general-graph Solan–Vieille (2002) correlated minmax, communicating-component/DAG reductions, grim-trigger CE, private autonomous devices & `1/2 < 3/4` public-vs-private minmax separation (`Uniform.Phase11.CorrelatedMinmax`, `CommunicatingComponents`, `GrimTriggerCE`, `AutonomousDevice`), decoupled audit interface ([`Interface.lean`](lean/Uniform/Audit/Interface.lean)), kernel-decidable rational certificate checker ([`RationalCertificate.lean`](lean/Uniform/Audit/RationalCertificate.lean)), and concrete anti-vacuity witnesses ([`AntiVacuity.lean`](lean/UniformTest/AntiVacuity.lean)); audited across ALL public + private declarations (`scripts/check_lean_axioms.py --json`), transitive dependency inclusion/exclusion checked (`scripts/check_dep_audit.py`), and statement-hash locked (`scripts/check_statement_lock.py`). |
| **Optional external SMT checkers (`carcara` / `drat-trim`)** | Optional (`SKIP` when absent) | `scripts/check_smt_proofs.py` invokes `carcara` (Alethe/cvc5) and `drat-trim` (DRAT/LRAT) when on `PATH`; when absent, semantic UNSAT proof checking is honestly `SKIP`ped and only structural trace auditing runs. |
| **Phase 7+ open frontiers** | Contracted | Absorbing-game pathwise `liminf`/`limsup` (`TwoForms`, `PathwiseUniform`) and arbitrary-depth `WeightedTree`/`Tree.Pure` identification are completed in Phase 7; remaining open frontiers (constructive `N(ε)`/`l₀(ε)` bounds, general `p`-period certificates, pathwise SPE, multi-state stochastic games, Sturm root isolation) are governed by [`AGENT_PROOF_CONTRACT.md`](AGENT_PROOF_CONTRACT.md). MathEconLib #991 alignment status is documented in [docs/MATHECONLIB_991_ALIGNMENT.md](docs/MATHECONLIB_991_ALIGNMENT.md) and [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md). |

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

## Worked Examples

Beyond the four-player Solan–Vieille (2002/2003) quitting game, [`lean/Uniform/Examples/`](lean/Uniform/Examples/README.md) contains seven machine-checked geopolitical and strategic examples built directly on UNIFORM's `Uniform.MathEconLib991` stochastic-game and Bellman-verification engine (exact `ℚ`/`ℝ` arithmetic, zero `sorry`, zero build warnings, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`):

- **[Fearon (1995) Preventive War](lean/Uniform/Examples/FearonPreventiveWar.lean):** Two-state shifting-power bargaining (`p₀ = 4/5 → p₁ = 1/5`, `c₀ = c₁ = 1/10`, `λ = 1/5`, threshold `λ < 4/7`) proving peace `(4/5, 1/5)` strictly Pareto-dominates war `(7/10, 1/10)` yet no peaceful SPE exists.
- **[Schelling (1960) / Powell Escalation](lean/Uniform/Examples/SchellingEscalation.lean):** Absorbing brinkmanship with exogenous disaster risk `q ∈ ℚ` (`D = 3`, `λ = 1/4`), proving the exact deterrence threshold `q ≥ 1/9` over arbitrary history-dependent strategies and defender credibility window `q ∈ [1/9, 1/4]` (witness `q = 1/6`).
- **[3-Front Discrete Colonel Blotto](lean/Uniform/Examples/Blotto3Front.lean):** Minimal strictly mixed symmetric 3-battlefield Blotto (`B = 4`, 15 allocations), proving no pure Nash equilibrium exists, verifying the exact `1/3` cyclic equilibrium on `{(2,2,0), (2,0,2), (0,2,2)}`, and establishing `IsUniformEquilibriumPayoff (fun _ _ => 0)`.
- **[Rubinstein (1982) Bargaining with Trade Sanctions](lean/Uniform/Examples/RubinsteinSanctions.lean):** Alternating-offers bargaining with outside options (`λ = 1/3`, `δ = 2/3`), proving Shaked–Sutton uniqueness `V_A* = 1 - max(δ/(1+δ), wB)`, exact binding threshold `wB > 2/5`, and Bellman-verified equilibria in non-binding (`wB = 1/3 ↦ (3/5, 2/5)`) and binding (`wB = 1/2 ↦ (1/2, 1/2)`) regimes.
- **[3-Player NATO Alliance Deterrence](lean/Uniform/Examples/AllianceDeterrence.lean):** Extended deterrence (`Challenger`, `Target`, `Ally`, `cA = 1/2`, `λ = 1/4`), proving exact SPE credibility threshold `R ≥ 1/2` (`R = 3/4` credible deterrence `(0, 1, 1)` vs `R = 1/4` cheap-talk conquest collapse `(3/4, -3/4, -3/16)`).
- **[Tariff War with Imperfect Public Monitoring](lean/Uniform/Examples/TariffWarMonitoring.lean):** Repeated trade war (`α = 1/10`, `π = 9/10`), proving exact cooperative value `1 + 2λ/(λ + (1-λ)α)` and exact grim-trigger patience threshold `λ ≤ 3/5` (`β ≥ 2/5`; witness `λ = 1/2 ↦ 31/11` vs `λ = 3/4` defection gain `+45/124`).
- **[Asymmetric 3-Front Colonel Blotto](lean/Uniform/Examples/BlottoAsymmetric.lean):** Asymmetric-budget Blotto (`B₁ = 5` vs `B₂ = 3`), proving exact 6-point rational `1/6` mixed equilibria, strong win-margin floor `7/6`, non-existence of pure Nash equilibria (`7/6 ∉ ℤ`), and repeated `IsUniformEquilibriumPayoff (7/6, -7/6)`.
- **Exports, Audit, Oracle & Frontier Isolation:** Signature pins, `#print axioms` checks, and 1-/2-/3-player mixed-row timing pins live in [`lean/UniformTest/ExamplesAudit.lean`](lean/UniformTest/ExamplesAudit.lean) (`bash scripts/check_examples_gates.sh`). Exact-rational JSON witnesses for all 7 examples are emitted to [`artifacts/witnesses/`](artifacts/witnesses/manifest.json) via `scripts/export_witnesses.py`, and [`scripts/verify_oracle.sh`](scripts/verify_oracle.sh) provides a deterministic machine-readable JSON PASS/FAIL verifier oracle. The promoted Cardozo (`arXiv:2612.27766v1`) absorbing/quitting proof lives in [`lean/Uniform/CardozoAbsorbing2026.lean`](lean/Uniform/CardozoAbsorbing2026.lean), while in-progress SPE follow-on work (`arXiv:2612.27767v1`) stays isolated under [`lean/Uniform/Frontier/`](lean/Uniform/Frontier/). See also [docs/WORKED_EXAMPLES.md](docs/WORKED_EXAMPLES.md).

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

The audit runner writes the local, gitignored `audit_certificate.json` with hashes and a `SCOPED_RELEASE_CHECKS_PASSED` verdict. Timing and timestamps are informative metadata, not reproducibility claims.

Run `uv run pytest -m lean` to compile and axiom-audit freshly exported Lean 4 certificates, and `uv run python scripts/build_solan_vieille_bundle.py` to regenerate the gitignored Solan–Vieille handoff bundle.
See [docs/VERIFICATION_SOLAN_VIEILLE_2026-12-18.md](docs/VERIFICATION_SOLAN_VIEILLE_2026-12-18.md) for the pinned toolchain matrix, verbatim `#print axioms` audit, and bundle SHA-256 checksums; current module map and pause boundary are in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

The included Dockerfile provides a pinned verification environment:

```bash
docker build -t uniform-release .
docker run --rm uniform-release
```

## Development and release status

`2.0.0rc4` is the API-stabilization release candidate. See [CHANGELOG.md](CHANGELOG.md), [CONTRIBUTING.md](CONTRIBUTING.md), [SECURITY.md](SECURITY.md), [docs/WORKED_EXAMPLES.md](docs/WORKED_EXAMPLES.md), [docs/RELEASE_CHECKLIST.md](docs/RELEASE_CHECKLIST.md), and [CITATION.cff](CITATION.cff).

The project is licensed under Apache-2.0.

[Five-minute tutorial](docs/FIVE_MINUTES.md) · [Journal replication](docs/JOURNAL_REPLICATION.md) · [API policy](docs/API_STABILITY.md)

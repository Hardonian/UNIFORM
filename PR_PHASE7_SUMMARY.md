# PR Summary: Phase 7 — Pathwise `liminf`/`limsup` Play-Law, True Paper Corollary 1 (`TwoForms`), Finite-Tree `Tree.Pure`, & Multi-Kernel Replay (`feat/phase7-pathwise-and-multikernel`)

Base branch: `feat/reference-grade-formalization` (locked against `ccd3099`, Lean `4.36.0` / Mathlib `v4.36.0`)  
Feature branch: `feat/phase7-pathwise-and-multikernel` (isolated feature branch; `main` untouched)

---

## Executive Summary (3 Workstreams)

1. **P7.1 — Pathwise `liminf`/`limsup` Play-Law Layer & True Paper Corollary 1 (`TwoForms`)**
   - Added measure-theoretic public-history play-law formalization across four modular Lean 4.36.0 files ([`lean/Uniform/Phase7/Draws.lean`](lean/Uniform/Phase7/Draws.lean), [`lean/Uniform/Phase7/PathwisePunishment.lean`](lean/Uniform/Phase7/PathwisePunishment.lean), [`lean/Uniform/Phase7/PathwiseSafePlay.lean`](lean/Uniform/Phase7/PathwiseSafePlay.lean), [`lean/Uniform/Phase7/PlayLaw.lean`](lean/Uniform/Phase7/PlayLaw.lean)).
   - Embedded the anti-vacuity path-law existence/uniqueness witness `∀ σ : Plan A, ∃! μ : Measure (Play A), Law p σ μ` directly inside both `PathwiseUniform` and `TwoForms` (proved via Kolmogorov projective uniqueness `Law.unique` and explicit `Measure.infinitePi` random-table pushforward `AbsGame.unique_law`).
   - Proved the strictly stronger expected pathwise `liminf`/`limsup` uniform equilibrium bounds (`Achieves`, `cardozo_theorem_one : TheoremOne`) and standalone true Paper Corollary 1 (`cardozo_corollary_one : CorollaryOne`, proving `TwoForms g p r`: `AbsorbingPlay ∨ SafePlay`, fixing `(ℓ, w)`, the alternative, and the safe product `x` *before* `∀ ε > 0`) via joint random-table coupling (`Paired.prefix`, `Paired.transfer`).
   - Proved the semantic bridge (`isUniformEquilibriumPayoff_of_pathwiseAchieves` and `exists_uniformEquilibrium_via_twoForms`) showing every pathwise `Achieves` payoff `w` on `AbsGame.ofStochasticGame G s₀` delivers UNIFORM's joint finite-horizon Cesàro and normalized discounted `Game.IsUniformEquilibriumPayoff (extendPayoff G s₀ w)` across all states, without altering any locked Phase 5/6 theorem signature.

2. **P7.2 — Full Finite-Tree Deviator Identification (`WeightedTree` & `Tree.Pure` Backward Induction)**
   - Added [`lean/Uniform/Phase7/TreeIdentification.lean`](lean/Uniform/Phase7/TreeIdentification.lean) closing the one-step `Tree.weighted` scope boundary in `Uniform.MathEconLib991Detection` additively:
     - `WeightedTree.detection_bound`: arbitrary-depth Alon–Gunby–He–Shmaya–Solan $\sqrt{(N - 1) p}$ supermartingale bound against arbitrary history-dependent behavioral deviations, with exact compatibility embedding `WeightedTree.ofOneStep` / `ofOneStep_expectedGood`.
     - `Detection.Data.identify_finite`: sharp finite-scenario $2\sqrt{(1 - 1/|I|) \sum \text{base}}$ identification bound via Hahn–Banach separation and factor-2 derandomization.
     - `Tree.Pure`, `Tree.pure_best`, `Tree.pure_identify`: inductive backward-induction reduction of arbitrary behavioral deviations on finite contingent public trees `Tree A s₀` to finitely many pure contingent plans.

3. **P7.3 — Transitive Dependency Exclusion Audit, Multi-Kernel Replay, & Anti-Vacuity**
   - Added [`scripts/check_dep_audit.py`](scripts/check_dep_audit.py) + [`tests/test_dep_audit.py`](tests/test_dep_audit.py), walking `ConstantInfo.type.getUsedConstants` and `ConstantInfo.value.getUsedConstants` across **12** audited targets (7 Phase 7 + Interface targets and 5 Phase 5/6/Solan–Vieille Interface targets), asserting both required proof-step presence and strict exclusion of shortcut/circular/frontier/escape constants (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofTrustSubst`, `Uniform.Frontier.*`, `Uniform.Examples.*`, `UniformTest.*`).
   - Updated [`.github/workflows/ci.yml`](.github/workflows/ci.yml) to run **3 independent Lean 4.36.0 kernel checkers**: `lake env leanchecker -v`, `lake env leanchecker-paranoid -v`, and `leanexport` + Rust `nanoda_bin 0.4.17` (with a negative-control test verifying unpermitted-axiom rejection when `Classical.choice` is removed).
   - Exported **6** new Phase 7 top-level theorems in [`lean/Uniform/Audit/Interface.lean`](lean/Uniform/Audit/Interface.lean) (bringing `Interface` to **20** exported theorems), added **6** concrete Phase 7 anti-vacuity witnesses in [`lean/UniformTest/AntiVacuity.lean`](lean/UniformTest/AntiVacuity.lean) (bringing `AntiVacuity` to **22** theorems), and updated [`lean/blueprint/src/content.tex`](lean/blueprint/src/content.tex), [`THEOREMS.md`](THEOREMS.md), and [`AGENT_PROOF_CONTRACT.md`](AGENT_PROOF_CONTRACT.md).

---

## Theorem & Module Counts

| Module | Lines | Theorems / Lemmas | Definitions / Types |
| :--- | ---: | ---: | ---: |
| `lean/Uniform/Phase7/TreeIdentification.lean` | 1,413 | 45 | 35 |
| `lean/Uniform/Phase7/Draws.lean` | 1,352 | 61 | 70 |
| `lean/Uniform/Phase7/PathwisePunishment.lean` | 1,957 | 103 | 35 |
| `lean/Uniform/Phase7/PathwiseSafePlay.lean` | 1,722 | 89 | 42 |
| `lean/Uniform/Phase7/PlayLaw.lean` | 842 | 21 | 5 |
| **Phase 7 Total (5 new Lean modules)** | **7,286** | **319** | **187** |
| `lean/Uniform/Audit/Interface.lean` *(updated)* | 275 | 20 *(+6 Phase 7)* | 15 *(+3 helpers)* |
| `lean/UniformTest/AntiVacuity.lean` *(updated)* | 374 | 22 *(+6 Phase 7)* | 9 *(+3 helpers)* |
| **Repository-wide Kernel Audit Total** | **114 `.lean` files** | **5,017** *(3,258 public + 1,759 private)* | **2,177** |

---

## Lean 4.36.0 Toolchain Multi-Kernel Probe & Exit Codes

Toolchain: `Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

| Binary (`.../leanprover--lean4---v4.36.0/bin/`) | Present | Version / Format | Scope Tested | Exit Code | Notes |
| :--- | :---: | :--- | :--- | :---: | :--- |
| `leanchecker` | Yes | Lean 4.36.0 built-in | 10 modules (`Audit`, Phase 5/6/7, `AntiVacuity`) | `0` | **PASS** — full `.olean` kernel replay |
| `leanchecker-paranoid` | Yes | Lean 4.36.0 built-in | 10 modules (`Audit`, Phase 5/6/7, `AntiVacuity`) | `0` | **PASS** — independent paranoid kernel replay |
| `leanexport` + `nanoda_bin` | Yes | `lean4export 3.1.0` + `nanoda_bin 0.4.17` | 9 `Interface` exports (`391,023,579` bytes, `47,417` decls) | `0` *(pos)* / `1` *(neg)* | **PASS** — 0 typechecker errors; negative control rejected missing `Classical.choice` (`rc=1`) |
| `lean4lean` | Yes | Lean 4.36.0 bundled | Probed on `Uniform.OnePlayerZero` | `1` | Exits `incompatible header` on Lean 4.36.0 `.olean` files (reported honestly, not used in CI) |

---

## Verifiable Exit Gate Results (All Passed)

| Gate | Command / Check | Exact Result | Persisted Log |
| :--- | :--- | :--- | :--- |
| **1. Full Build** | `cd lean && lake build && lake build Uniform UniformTest` | **PASS** (`rc=0`, `6,572` / `6,577` jobs, 0 errors/warnings) | [`artifacts/verification/lake-build.log`](artifacts/verification/lake-build.log) |
| **2. Strict Hygiene** | `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true` on all 9 new/touched `.lean` files | **PASS** (`rc=0` on all 9 files, 0 warnings, 0 lines > 100 chars) | [`artifacts/verification/linter-phase7.log`](artifacts/verification/linter-phase7.log) |
| **3. Expanded Axiom Audit** | `uv run python scripts/check_lean_axioms.py --json` | **PASS** (`"ok": true`, **114/114** `.lean` files, **5,017** kernel theorems + **2,177** defs, **0** disallowed axioms, **0** custom axioms, **0** forbidden tokens; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`) | [`artifacts/verification/axiom-audit.json`](artifacts/verification/axiom-audit.json) |
| **4. Statement-Hash Lock** | `uv run python scripts/check_statement_lock.py --json` | **PASS** (`"ok": true`, **37** theorems + **19** definitions match `ccd3099` verbatim, **0** mismatches) | [`artifacts/verification/statement-lock-check.json`](artifacts/verification/statement-lock-check.json) |
| **5. Dep Audit & Multi-Kernel** | `uv run python scripts/check_dep_audit.py --check-kernels --json` | **PASS** (`"ok": true`, **12/12** transitive inclusion/exclusion targets, **3** independent kernel checkers passed: `leanchecker`, `leanchecker-paranoid`, `nanoda_bin 0.4.17` with negative control) | [`artifacts/verification/dep-audit-and-multikernel.json`](artifacts/verification/dep-audit-and-multikernel.json) |
| **6a. Blueprint DAG Check** | `uv run python scripts/check_blueprint.py --json` | **PASS** (`"ok": true`, **23** nodes, **36** edges, **92** Lean declarations verified, **0** cycles, **0** missing) | [`artifacts/verification/blueprint-check.json`](artifacts/verification/blueprint-check.json) |
| **6b. Examples Isolation Gate** | `bash scripts/check_examples_gates.sh` | **PASS** (`rc=0`, `475` audited theorems, `Uniform/Frontier/` isolated) | Console verified |
| **6c. Python, Lean Export & Secrets** | `uv run ruff check .`, `uv run mypy`, `uv run pytest -q --cov=uniform_lab --cov-fail-under=80 -m "not proofcheck and not lean"`, `uv run pytest -m lean tests/test_lean_export_compile.py -q`, `uv run python scripts/check_secrets.py --json` | **PASS** (Ruff clean, Mypy `34` files clean, Pytest `165 passed, 1 skipped` [`80.30%` cov], Lean export compile `3 passed`, Secret scan `613` files / `0` findings) | [`artifacts/verification/secret-scan.json`](artifacts/verification/secret-scan.json) |

---

## Apache-2.0 `NOTICE` Attribution Verification

Verified [`NOTICE`](NOTICE) and top-of-file modification notices (`Apache License 2.0, Section 4(b)`) across all 5 Phase 7 Lean modules:
- **Marcos Cardozo (`mhcardozo/absorbing-games-lean`, commit `a24927e68daff38252fcc16ad356d080651eff94`, Apache-2.0)**: attributed in `NOTICE` and in the modification notice of `TreeIdentification.lean`, `Draws.lean`, `PathwisePunishment.lean`, `PathwiseSafePlay.lean`, and `PlayLaw.lean` (plus `scripts/check_dep_audit.py` / `AntiVacuity.lean` pattern attribution from `Verify.lean`).
- **Yannik Ole Schiffner (Apache-2.0, Zenodo DOIs `10.5281/zenodo.25285193` and `10.5281/zenodo.25012846`)**: attributed in `NOTICE` and in the modification notice of `lean/Uniform/Phase7/Draws.lean` for the adapted random-table sample space and pathwise Cesàro `liminf`/`limsup` lemmas.

---

## `git diff --stat` (vs. `feat/reference-grade-formalization`)

```text
 .github/workflows/ci.yml                                |   45 +-
 AGENT_PROOF_CONTRACT.md                                 |   32 +-
 NOTICE                                                  |   55 +
 PR_PHASE7_SUMMARY.md                                    |  108 ++
 README.md                                               |    4 +-
 THEOREMS.md                                             |   26 +-
 artifacts/verification/axiom-audit.json                 |   24 +-
 artifacts/verification/blueprint-check.json             |    6 +-
 artifacts/verification/dep-audit-and-multikernel.json   |  179 ++
 artifacts/verification/lake-build.log                   |   10 +-
 artifacts/verification/linter-phase7.log                |    9 +
 artifacts/verification/secret-scan.json                 |    2 +-
 lean/Uniform.lean                                       |    5 +
 lean/Uniform/Audit/Interface.lean                       |   85 ++
 lean/Uniform/Phase7/Draws.lean                          | 1352 ++++++++++++++++++
 lean/Uniform/Phase7/PathwisePunishment.lean             | 1957 +++++++++++++++++++++++++++
 lean/Uniform/Phase7/PathwiseSafePlay.lean               | 1722 +++++++++++++++++++++++
 lean/Uniform/Phase7/PlayLaw.lean                        |  842 ++++++++++++
 lean/Uniform/Phase7/TreeIdentification.lean             | 1413 +++++++++++++++++++
 lean/UniformTest/AntiVacuity.lean                       |   97 ++
 lean/blueprint/src/content.tex                          |   67 +
 scripts/check_dep_audit.py                              |  732 ++++++++++
 tests/test_dep_audit.py                                 |   94 ++
 23 files changed, 8827 insertions(+), 39 deletions(-)
```

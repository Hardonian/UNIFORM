# Repository Architecture (one page)

UNIFORM is split into independent evidence layers; each layer states its own trust boundary.

## Lean 4 library (`lean/Uniform/`)

| Module | Role |
| --- | --- |
| `MathEconLib991.lean` | UG1--UG4 adapter: finite states/actions, histories, behavioral profiles, `jointLaw`, `Game`, `Delivers`, `IsUniformEquilibriumPayoff`, and the `SolanVieille2002` canary. |
| `MathEconLib991Phase3.lean` | Boundedness, positive payoff scaling, Abel/Cesaro-to-discounted bridge, `Cap`/`Floor`, and period-2 helpers. |
| `MathEconLib991SolanVieille.lean` | Kernel-checked rational Solan--Vieille payoffs, regret `128/6475`, `1/4` scaling cross-check `32/6475`. |
| `MathEconLib991Core.lean` | Average-to-discounted `of_average`/`hasUniformPayoffs_iff_joint`, `OnePlan`, `Continuation.assemble`, and compactness `fixed_target`. |
| `MathEconLib991PeriodTwo.lean` | Solan--Vieille phase profiles and period-2 stream recurrence/bounds. |
| `MathEconLib991Detection.lean` | One-step finite-decision-tree weighted supermartingale and `detection_bound` (`sqrt((n - 1) * p)`). |
| `MathEconLib991Degree.lean` | Minimal three-rule `DegreeInterface` and zero-existence corollary. |
| `MathEconLib991Minmax.lean` | Discounted minmax operator `Tgamma`, `1 / (1 + γ)` contraction, `wGamma`, and payoff bounds. |

All public theorems are audited by `scripts/check_lean_axioms.py` to depend only on
`{propext, Classical.choice, Quot.sound}`; `sorry`, `admit`, `native_decide`,
`Lean.ofReduceBool`, `unsafe`/`implemented_by`, and custom axioms are forbidden.

**Scope caveat:** `Uniform.MathEconLib991Detection` currently formalizes only the one-step
finite decision-tree layer (root owner, finite transition to marked/unmarked leaves).
Arbitrary-depth recursion for `Tree.weighted` is intentionally not implemented yet.

## Python, Rust, and evidence tooling

- `src/uniform_lab/`: exact `fractions.Fraction` arithmetic, periodic certificates, grids,
  algebraic elimination, stochastic-game routines, strict JSON/schema validation, bounded
  local HTTP workbench, and Lean certificate exporter.
- `scripts/`: `verify_all.sh` (single local gate), `check_lean_axioms.py`,
  `check_secrets.py`, `check_smt_proofs.py`, `reproduce_all.py`,
  `build_solan_vieille_bundle.py`.
- `rust-scanner/`: deterministic standalone screening tool.
- `docs/`: alignment, readiness audit, verification reports, worked examples, and research
  boundaries. `docs/READINESS_AUDIT.md` records the current theorem count (174) and gates.

## MathEconLib #991 pause / offboarding boundary

- **Frozen surface:** theorem names, types, proofs, and the adapter namespace
  `Uniform.MathEconLib991` are frozen. No theorem weakening or proof-logic edits are part of
  repository maintenance.
- **No new MathEconLib proof work on maintenance branches:** Phase 4 is landed; further
  MathEconLib #991 proof porting waits for upstream interface/issue resolution and a separate
  dedicated branch. The one-step `Tree.weighted` caveat above is the explicit open boundary.
- **Upstream distinction:** Elazar's `Tree.weighted` supermartingale proof stays separate
  from `no_max`/`Sound.top` and must not be folded into the UG1--UG4 adapter definitions.
- **Safe maintenance:** docs, CI, supply-chain config, README, and non-semantic verification
  tooling only; `./scripts/verify_all.sh` is the required local gate.

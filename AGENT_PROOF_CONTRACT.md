# AGENT_PROOF_CONTRACT.md

Compact KDA-style proof contract for human collaborators and coding agents
contributing Phase 7+ formalizations to **UNIFORM** (Lean 4.36.0 / Mathlib v4.36.0).

---

## 1. Hard Non-Negotiable Invariants

1. **Toolchain Pin**: `leanprover/lean4:v4.36.0` only (`lean/lean-toolchain`).
2. **Zero Proof Escapes**: Zero `sorry`, `sorryAx`, `admit`, `native_decide`,
   `Lean.ofReduceBool`, `ofReduceBool`, `implemented_by`, `unsafe`, or custom
   `axiom` anywhere in `lean/` (including tests, certificates, private helpers,
   and comments).
3. **Standard Axioms Only**: Every public AND private declaration across all
   `.lean` files must satisfy `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.
4. **Frozen Statement Lock**: Pre-existing Phase 5 (`CardozoAbsorbing2026`),
   Phase 6 (`CardozoQuittingSPE2026`), and `SolanVieille2002` theorem signatures
   and specification predicates are locked in `lean/statement-lock.json`.
   Do not modify or weaken them.
5. **Module Hygiene**: All new `.lean` files must use `module`, `autoImplicit = false`,
   lines `≤ 100` chars, docstrings on every public `def`/`structure`/`theorem`,
   and produce **zero compiler warnings** and **zero batteries linter errors**.
6. **Repository Boundaries**: Do not touch external repositories (e.g., MathEconLib)
   or commit raw secrets, credentials, or machine-specific identifiers.

---

## 2. Compact Lean 4.36.0 & Hardware Profiling Rules

- **Fetch Mathlib Cache First**: Always run `cd lean && lake exe cache get` before
  the first build; never recompile Mathlib from source.
- **Avoid `Finset` in Decidable Kernel Evaluators**: `Finset.sum`/`Finset.prod`
  cross `Quot.lift` on `Multiset` and stall kernel `decide`. For computable
  certificate checkers, use `List.finRange` folds + `decide +kernel` (never
  `native_decide`).
- **Profile Before Raising `maxHeartbeats`**: Diagnose slow tactics with
  `set_option profiler true` and `set_option trace.Meta.Tactic.simp false`.
  Prefer targeted `simp only [...]`, `norm_num`, `ring`, `linarith`, and small
  factored lemmas over monolithic `simp` blocks; never exceed `maxHeartbeats 2000000`
  without an explicit comment justifying why.
- **Keep Proof Internals Decoupled**: Place reusable public statements in
  `Uniform/Audit/Interface.lean` using `public import` for specifications and
  private `import` for proof modules so downstream consumers avoid loading proof
  internals.
- **Anti-Vacuity Required**: Every new existence theorem must ship with a
  concrete instantiation in `lean/UniformTest/AntiVacuity.lean` on a nontrivial
  finite game proving all hypotheses are jointly satisfiable.

---

## 3. Isolated Judge Gate (Deterministic Pass/Fail)

A contribution is **ACCEPTED** iff every command below exits `0` with zero
warnings on new/touched files:

```bash
# 1. Clean build (root library + test/anti-vacuity modules)
cd lean && lake build Uniform UniformTest

# 2. Strict zero-warning compiler/linter hygiene on new/touched modules
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true Uniform/Audit/Interface.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true Uniform/Audit/RationalCertificate.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true Uniform/Phase7/TreeIdentification.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true Uniform/Phase7/Draws.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true Uniform/Phase7/PathwisePunishment.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true Uniform/Phase7/PathwiseSafePlay.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true Uniform/Phase7/PlayLaw.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.style.longLine=true UniformTest/AntiVacuity.lean

# 3. Independent multi-kernel replay (leanchecker + leanchecker-paranoid + leanexport/nanoda_bin)
lake env leanchecker -v Uniform.Audit.Interface Uniform.Audit.RationalCertificate \
  Uniform.CardozoAbsorbing2026 Uniform.CardozoQuittingSPE2026 \
  Uniform.Phase7.TreeIdentification Uniform.Phase7.Draws \
  Uniform.Phase7.PathwisePunishment Uniform.Phase7.PathwiseSafePlay \
  Uniform.Phase7.PlayLaw UniformTest.AntiVacuity
lake env leanchecker-paranoid -v Uniform.Audit.Interface Uniform.Audit.RationalCertificate \
  Uniform.CardozoAbsorbing2026 Uniform.CardozoQuittingSPE2026 \
  Uniform.Phase7.TreeIdentification Uniform.Phase7.Draws \
  Uniform.Phase7.PathwisePunishment Uniform.Phase7.PathwiseSafePlay \
  Uniform.Phase7.PlayLaw UniformTest.AntiVacuity

# 4. Full public + private axiom & forbidden-token audit across all .lean files
cd .. && python scripts/check_lean_axioms.py --json

# 5. Transitive dependency inclusion/exclusion audit & nanoda_bin replay (with negative control)
python scripts/check_dep_audit.py --check-kernels --json

# 6. Comparator-style statement-hash lock check (zero silent weakening)
python scripts/check_statement_lock.py

# 7. Blueprint DAG and Lean declaration link check
python scripts/check_blueprint.py

# 8. Secret scan & Python test/lint/type gate
python scripts/check_secrets.py
uv run pytest -q && uv run ruff check . && uv run mypy
```

---

## 4. Prioritized Phase 7+ Open Frontiers

Each frontier below is self-contained and ready for human or autonomous-agent
execution under the Judge Gate above:

| Priority | Frontier | Concrete Target Statement & Acceptance Criterion |
| :---: | :--- | :--- |
| **P0** | **Constructive / Computable Horizon & Discount Bounds (`N(ε)`, `l₀(ε)`)** | Replace existential `∃ N l₀` in `solanVieille2002_delivers_discounted_of_gt_regret` and `PeriodTwoReceipt` with explicit rational functions `N(ε)` and `l₀(ε)` (matching `C_cycle = 82688/6475` and `C_stage_g0 = 34400/6475` in `docs/worked_examples/SV02_CONVERGENCE_THRESHOLDS.md`), verified purely by `norm_num`/`linarith`. |
| **P1** | **General Period-`p` Proof-Carrying Certificate Checker + Semantic Bridge** | Generalize `Uniform.Audit.RationalCertificate.PeriodTwoReceipt` to arbitrary period `p ≥ 1` (`Fin p → Fin n → ℚ`), prove a general `verifyPeriodicCert_sound` theorem, and connect every verified receipt directly to `Game.Delivers` (both Cesàro and discounted) against arbitrary history-dependent deviations via `MathEconLib991BellmanBridge`. |
| **P2** | **`liminf` / `limsup` Uniform Equilibrium & Subgame Perfection Extensions** | **Absorbing-game `liminf`/`limsup` pathwise equilibrium (`TwoForms` + `PathwiseUniform` + semantic bridge) completed in Phase 7** (`Uniform.Phase7.PlayLaw`). Remaining open sub-frontier: extend `at_most_four` (Phase 6 SPE) to pathwise `liminf`/`limsup` subgame perfection. |
| **P3** | **Arbitrary-Depth `Tree.weighted` Supermartingale Detection & `Tree.Pure`** | **Completed in Phase 7** (`Uniform.Phase7.TreeIdentification`): closed the one-step caveat via arbitrary-depth `WeightedTree.detection_bound` ($\sqrt{(N - 1) p}$), sharp `Detection.Data.identify_finite` ($2\sqrt{(1 - 1/|I|) b}$), and inductive backward-induction `Tree.Pure` / `Tree.pure_best` / `Tree.pure_identify`. |
| **P4** | **Multi-State Non-Absorbing Stochastic Games (Zero-Sum & Correlated Equilibrium)** | Formalize Mertens–Neyman (1981) existence of the uniform value in finite two-player zero-sum stochastic games and Solan–Vieille (2002) existence of uniform correlated equilibrium in general multiplayer stochastic games on top of `Uniform.MathEconLib991.Game`. |
| **P5** | **Exact Univariate Real-Algebraic Certificate Checker in Lean** | Formalize Sturm-sequence sign-variation root isolation in `ℚ[X]` inside Lean so the exact algebraic Solan–Vieille period-2 root ($27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0$) is certified inside the Lean kernel with `0` regret. |

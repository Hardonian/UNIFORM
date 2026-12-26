/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.AbsorbingModel
public import Uniform.Frontier.Cardozo.ExitDecomposition
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Compactness.Compact

/-!
# General Finite n-Player Absorbing Uniform-Equilibrium Engine (Cardozo 2026)

Formalizes the core analytical and game-theoretic machinery of Marcos Cardozo (2026),
*Uniform equilibrium in absorbing games* (`arXiv:2612.27766v1`), directly inside UNIFORM's
`Uniform.MathEconLib991.Game` framework:

* **Section 1 — Limiting Minmax Specification & Exponential-Potential Punishment (Lemma 1):**
  Defines `HasUpperMinmax`, `HasLowerMinmax`, `HasLimitingMinmax`, and `HasPunishment`, and
  proves `hasPunishment_of_hasUpperMinmax` via Cardozo's exact piecewise-exponential potential
  `V(s) = ∫_{-∞}^s α min(1, e^{β t}) dt`, holding any deviator to `T(ℓ_i + η) + C_η` uniformly
  over all horizons `T` and behavioral deviations `τ`.
* **Section 2 — Two-Guarantee Distribution Lemma (Section 2):**
  Proves `exists_two_guarantees_of_hasLowerMinmax` via `geometric_hahn_banach_compact_closed`
  and first-order differentiation of product distributions.
* **Section 3 — Safe-Play Monitoring & Alarm Theorem (Lemma 4):**
  Proves `isUniformEquilibrium_of_safe_play` using finite fourth-moment union bounds and
  history-reset punishment coupling (avoiding measure-theoretic machinery completely).
* **Section 4 — Compactness Limit `(S) ⇒ Safe Play ⇒ Uniform Equilibrium` (Section 3.2):**
  Defines `SafeProductProposition` and proves `exists_safe_play_of_safeProductProposition` and
  `exists_uniform_equilibrium_of_safeProductProposition`.
* **Section 5 — Finite Public Trees, Deviator Identification, and `μ = 0` Branch (Section 2):**
  Proves `deviator_identification_bound` via the algebraic product identity
  `ν_i(s) ν_j(s) = ν(s) ν_{ij}(s)`, Cauchy--Schwarz, finite minimax, and factor-2
  derandomization, and closes `exists_uniform_equilibrium_of_mu_zero`.
* **Section 6 — Auxiliary One-Step Operator & Top-Level Cardozo Dichotomy:**
  Proves monotonicity/nonexpansiveness of the auxiliary response operator and assembles
  `exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991 Uniform.Frontier.CardozoAbsorbing2026

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Shared History-Dependent Product Row Helper -/

section HistoryProductHelper

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Build a behavioral profile that plays `row h` whenever the current state is `s₀` and an
arbitrary pure action on absorbing states `s ≠ s₀`. -/
def liveRowProfile (s₀ : S) (row : History A → MixedRow A s₀) : Profile A :=
  fun i h s =>
    if hs : s = s₀ then
      hs ▸ row h i
    else by
      classical
      exact FinDist.pure (Classical.arbitrary (A s i))

/-- At `s₀`, `jointLaw` of `liveRowProfile s₀ row` is `FinDist.productD (row h)`. -/
theorem jointLaw_liveRowProfile (s₀ : S) (row : History A → MixedRow A s₀) (h : History A) :
    jointLaw (liveRowProfile s₀ row) h s₀ = FinDist.productD (row h) := by
  unfold jointLaw
  refine congrArg FinDist.productD ?_
  funext j
  simp [liveRowProfile]

/-- At `s₀`, `condJointLaw` of `Function.update (liveRowProfile s₀ row) i τ` equals
`FinDist.productD (soloRow (row h) i a)`. -/
theorem condJointLaw_update_liveRowProfile (s₀ : S) (row : History A → MixedRow A s₀)
    (i : I) (τ : Strategy A i) (h : History A) (a : A s₀ i) :
    Game.condJointLaw (Function.update (liveRowProfile s₀ row) i τ) i h s₀ a =
      FinDist.productD (soloRow (row h) i a) := by
  classical
  unfold Game.condJointLaw
  refine congrArg FinDist.productD ?_
  funext j
  by_cases hj : j = i
  · subst hj
    ext c
    simp [soloRow, Function.update_self]
  · simp [soloRow, Function.update_of_ne hj, liveRowProfile]

/-- Uniform bound on `|cumStage G σ i k h s|`. -/
lemma abs_cumStage_le (G : Game A) (σ : Profile A) (i : I) (k : ℕ) (h : History A) (s : S) :
    |cumStage G σ i k h s| ≤ (k : ℝ) * G.payoffBound := by
  unfold cumStage
  calc |∑ t ∈ Finset.range k, G.stage σ i t h s|
      ≤ ∑ t ∈ Finset.range k, |G.stage σ i t h s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range k, G.payoffBound :=
        Finset.sum_le_sum fun t _ => G.abs_stage_le_payoffBound σ i t h s
    _ = (k : ℝ) * G.payoffBound := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Product rule for `HasDerivAt` over a finite set `u : Finset ι`. -/
lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (h : ∀ j ∈ u, HasDerivAt (f j) (f' j) x) :
    HasDerivAt (fun t => ∏ j ∈ u, f j t)
      (∑ j ∈ u, (∏ k ∈ u.erase j, f k x) * f' j) x := by
  induction u using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x := h a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun t => ∏ j ∈ s, f j t)
        (∑ j ∈ s, (∏ k ∈ s.erase j, f k x) * f' j) x :=
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hmul := hfa.mul hfs
    have hfn : (fun t => ∏ j ∈ insert a s, f j t) = fun t => f a t * ∏ j ∈ s, f j t := by
      funext t; rw [Finset.prod_insert ha]
    rw [hfn]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hrest : ∑ j ∈ s, (∏ k ∈ (insert a s).erase j, f k x) * f' j =
        f a x * ∑ j ∈ s, (∏ k ∈ s.erase j, f k x) * f' j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : a ≠ j := fun heq => ha (heq ▸ hj)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
    rw [hrest]; ring

end HistoryProductHelper

/-! ## 1. Limiting Minmax Specification & Exponential-Potential Punishment (Cardozo Lemma 1) -/

section Lemma1Punishment

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Upper half of Cardozo's limiting discounted minmax specification at `ℓi`:
for every `η > 0`, for all sufficiently small `u > 0`, some mixed row `x` forces every reply `a`
of player `i` to satisfy `soloScore(ℓi + η/2) + u * (soloLiveMean - (ℓi + η/2)) ≤ -(η/4) * u`. -/
def HasUpperMinmax (G : Game A) (s₀ : S) (i : I) (ℓi : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ →
    ∃ x : MixedRow A s₀, ∀ a : A s₀ i,
      soloScore G s₀ x i a (ℓi + η / 2) +
        u * (soloLiveMean G s₀ x i a - (ℓi + η / 2)) ≤ -(η / 4) * u

/-- Lower half of Cardozo's limiting discounted minmax specification at `ℓi` (inequality (1)):
for every `z < ℓi`, for all sufficiently small `u ≥ 0` uniformly in opponent rows `x`, player `i`
has a reply `a` with `0 ≤ soloScore(z) + u * (soloLiveMean - z)`. -/
def HasLowerMinmax (G : Game A) (s₀ : S) (i : I) (ℓi : ℝ) : Prop :=
  ∀ z : ℝ, z < ℓi → ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ u₀ →
    ∀ x : MixedRow A s₀, ∃ a : A s₀ i,
      0 ≤ soloScore G s₀ x i a z + u * (soloLiveMean G s₀ x i a - z)

/-- Full Cardozo limiting discounted minmax specification for a payoff vector `ℓ : I → ℝ`. -/
def HasLimitingMinmax (G : Game A) (s₀ : S) (ℓ : I → ℝ) : Prop :=
  ∀ i : I, |ℓ i| ≤ G.payoffBound ∧ HasUpperMinmax G s₀ i (ℓ i) ∧ HasLowerMinmax G s₀ i (ℓ i)

/-- Punishment capability for player `i` at threshold `ℓi`: for every `η > 0`, there exist a
behavioral profile `π` and constant `C ≥ 0` holding every unilateral deviation `τ` of player `i`
to cumulative excess `centeredCum G (Function.update π i τ) i (ℓi + η) n [] s₀ ≤ C` for all `n`. -/
def HasPunishment (G : Game A) (s₀ : S) (i : I) (ℓi : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (π : Profile A) (C : ℝ), 0 ≤ C ∧
    ∀ (τ : Strategy A i) (n : ℕ),
      centeredCum G (Function.update π i τ) i (ℓi + η) n [] s₀ ≤ C

/-- Elementary quadratic upper bound `e^x ≤ 1 + x + x^2` for `|x| ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum, sq_abs] at hb
  have hle : Real.exp x - (1 + x) ≤ x ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) :=
    (abs_le.mp hb).2
  have hcoeff : ((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ)) ≤ 1 := by
    norm_num
  have hmul : x ^ 2 * (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ))) ≤ x ^ 2 := by
    nlinarith [sq_nonneg x]
  linarith

/-- Cardozo's adaptive odds weight `u(s) = α * min 1 (exp (β * s))`. -/
def potU (α β s : ℝ) : ℝ := α * min 1 (Real.exp (β * s))

/-- Cardozo's antiderivative potential `V(s) = ∫_{-∞}^s u(t) dt` in elementary closed form. -/
def potV (α β s : ℝ) : ℝ :=
  if s ≤ 0 then (α / β) * Real.exp (β * s) else α / β + α * s

lemma potU_pos {α β : ℝ} (hα : 0 < α) (s : ℝ) : 0 < potU α β s :=
  mul_pos hα (lt_min zero_lt_one (Real.exp_pos _))

lemma potU_le {α β : ℝ} (hα : 0 < α) (s : ℝ) : potU α β s ≤ α := by
  unfold potU
  calc α * min 1 (Real.exp (β * s)) ≤ α * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hα)
    _ = α := mul_one α

lemma potV_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ) : 0 ≤ potV α β s := by
  unfold potV
  split_ifs with hs
  · exact mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hβ)) (le_of_lt (Real.exp_pos _))
  · have hpos : 0 < s := not_le.mp hs
    nlinarith [div_pos hα hβ]

lemma mul_le_potV {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ) :
    α * s ≤ potV α β s := by
  unfold potV
  split_ifs with hs
  · have h1 : α * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) hs
    have h2 : 0 ≤ (α / β) * Real.exp (β * s) :=
      mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hβ)) (le_of_lt (Real.exp_pos _))
    linarith
  · linarith [div_pos hα hβ]

/-- Elementary one-step Taylor bound for `potV`:
for `|l| ≤ M` and `0 < β * M ≤ 1`,
`potV α β (s + l) - potV α β s ≤ potU α β s * l + 2 * M^2 * β * potU α β s`. -/
lemma potV_step_le {α β M s l : ℝ} (hα : 0 < α) (hβ : 0 < β) (hM : 0 < M)
    (hβM : β * M ≤ 1) (hl : |l| ≤ M) :
    potV α β (s + l) - potV α β s ≤
      potU α β s * l + 2 * M ^ 2 * β * potU α β s := by
  have hβl : |β * l| ≤ 1 := by
    rw [abs_mul, abs_of_pos hβ]
    calc β * |l| ≤ β * M := mul_le_mul_of_nonneg_left hl (le_of_lt hβ)
      _ ≤ 1 := hβM
  have hl_sq : l ^ 2 ≤ M ^ 2 := by
    nlinarith [abs_le.mp hl, hM]
  by_cases hs : s ≤ 0
  · have hU : potU α β s = α * Real.exp (β * s) := by
      unfold potU
      have hexp : Real.exp (β * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hβ) hs)
      rw [min_eq_right hexp]
    have hVs : potV α β s = (α / β) * Real.exp (β * s) := by simp [potV, hs]
    by_cases hsl : s + l ≤ 0
    · have hVsl : potV α β (s + l) = (α / β) * Real.exp (β * (s + l)) := by simp [potV, hsl]
      rw [hVsl, hVs, hU]
      have hmul_exp : Real.exp (β * (s + l)) = Real.exp (β * s) * Real.exp (β * l) := by
        rw [mul_add, Real.exp_add]
      rw [hmul_exp]
      have hexp := exp_le_one_add_add_sq hβl
      have hfac : 0 < (α / β) * Real.exp (β * s) := mul_pos (div_pos hα hβ) (Real.exp_pos _)
      have h1 : (α / β) * Real.exp (β * s) * (Real.exp (β * l) - 1) ≤
          (α / β) * Real.exp (β * s) * (β * l + (β * l) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hfac)
      have h2 : (α / β) * Real.exp (β * s) * (β * l + (β * l) ^ 2) =
          α * Real.exp (β * s) * l + l ^ 2 * β * (α * Real.exp (β * s)) := by
        field_simp [ne_of_gt hβ]
      have h3 : l ^ 2 * β * (α * Real.exp (β * s)) ≤
          2 * M ^ 2 * β * (α * Real.exp (β * s)) := by
        have hnn : 0 ≤ β * (α * Real.exp (β * s)) :=
          mul_nonneg (le_of_lt hβ) (mul_nonneg (le_of_lt hα) (le_of_lt (Real.exp_pos _)))
        nlinarith [hl_sq, hnn, sq_nonneg M]
      linarith
    · have hsl_pos : 0 < s + l := not_le.mp hsl
      have hl_pos : 0 < l := by linarith
      have hVsl : potV α β (s + l) = α / β + α * (s + l) := by simp [potV, hsl]
      rw [hVsl, hVs, hU]
      have h1 : 1 + β * s ≤ Real.exp (β * s) := by linarith [Real.add_one_le_exp (β * s)]
      have hdiff1 : α / β + α * (s + l) - (α / β) * Real.exp (β * s) ≤ α * l := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hα hβ))
        have hsimp : (α / β) * (1 + β * s) = α / β + α * s := by
          field_simp [ne_of_gt hβ]
        linarith
      let r : ℝ := -(β * s)
      have hr_nn : 0 ≤ r := by dsimp [r]; nlinarith
      have hr_le_bl : r ≤ β * l := by dsimp [r]; nlinarith
      have hr_le1 : |r| ≤ 1 := by
        rw [abs_of_nonneg hr_nn]
        have : β * l ≤ β * M := mul_le_mul_of_nonneg_left (abs_le.mp hl).2 (le_of_lt hβ)
        linarith
      have hexp_r : Real.exp r ≤ 1 + r + r ^ 2 := exp_le_one_add_add_sq hr_le1
      have hr_sq : r ^ 2 ≤ r := by
        have hr1 : r ≤ 1 := by rwa [abs_of_nonneg hr_nn] at hr_le1
        nlinarith
      have hexp_r2 : Real.exp r - 1 ≤ 2 * (β * l) := by linarith
      have hcancel : α * Real.exp (β * s) * Real.exp r = α := by
        rw [mul_assoc, ← Real.exp_add]
        have : β * s + r = 0 := by dsimp [r]; ring
        rw [this, Real.exp_zero, mul_one]
      have hal : α * l - α * Real.exp (β * s) * l =
          (α * Real.exp (β * s) * l) * (Real.exp r - 1) := by
        calc α * l - α * Real.exp (β * s) * l
            = (α * Real.exp (β * s) * Real.exp r) * l - α * Real.exp (β * s) * l := by
                rw [hcancel]
          _ = (α * Real.exp (β * s) * l) * (Real.exp r - 1) := by ring
      have hfac_nn : 0 ≤ α * Real.exp (β * s) * l :=
        mul_nonneg (mul_nonneg (le_of_lt hα) (le_of_lt (Real.exp_pos _))) (le_of_lt hl_pos)
      have h2 : (α * Real.exp (β * s) * l) * (Real.exp r - 1) ≤
          (α * Real.exp (β * s) * l) * (2 * (β * l)) :=
        mul_le_mul_of_nonneg_left hexp_r2 hfac_nn
      have h3 : (α * Real.exp (β * s) * l) * (2 * (β * l)) =
          2 * l ^ 2 * β * (α * Real.exp (β * s)) := by ring
      have h4 : 2 * l ^ 2 * β * (α * Real.exp (β * s)) ≤
          2 * M ^ 2 * β * (α * Real.exp (β * s)) := by
        have hnn : 0 ≤ β * (α * Real.exp (β * s)) :=
          mul_nonneg (le_of_lt hβ) (mul_nonneg (le_of_lt hα) (le_of_lt (Real.exp_pos _)))
        nlinarith [hl_sq, hnn]
      linarith
  · have hs_pos : 0 < s := not_le.mp hs
    have hU : potU α β s = α := by
      unfold potU
      have hexp : 1 ≤ Real.exp (β * s) :=
        Real.one_le_exp (mul_nonneg (le_of_lt hβ) (le_of_lt hs_pos))
      rw [min_eq_left hexp, mul_one]
    have hVs : potV α β s = α / β + α * s := by simp [potV, hs]
    by_cases hsl : s + l ≤ 0
    · have hVsl : potV α β (s + l) = (α / β) * Real.exp (β * (s + l)) := by simp [potV, hsl]
      rw [hVsl, hVs, hU]
      have hsl_abs : |s + l| ≤ M := by
        rw [abs_of_nonpos hsl]
        have := (abs_le.mp hl).1
        linarith
      have hβsl : |β * (s + l)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hβ]
        calc β * |s + l| ≤ β * M := mul_le_mul_of_nonneg_left hsl_abs (le_of_lt hβ)
          _ ≤ 1 := hβM
      have hexp := exp_le_one_add_add_sq hβsl
      have h1 : (α / β) * Real.exp (β * (s + l)) ≤
          (α / β) * (1 + β * (s + l) + (β * (s + l)) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (le_of_lt (div_pos hα hβ))
      have h2 : (α / β) * (1 + β * (s + l) + (β * (s + l)) ^ 2) - (α / β + α * s) =
          α * l + (s + l) ^ 2 * β * α := by
        field_simp [ne_of_gt hβ]
        ring
      have hsl_sq : (s + l) ^ 2 ≤ M ^ 2 := by
        nlinarith [abs_le.mp hsl_abs, hM]
      have h3 : (s + l) ^ 2 * β * α ≤ 2 * M ^ 2 * β * α := by
        nlinarith [hsl_sq, mul_pos hβ hα, sq_nonneg M]
      linarith
    · have hVsl : potV α β (s + l) = α / β + α * (s + l) := by simp [potV, hsl]
      rw [hVsl, hVs, hU]
      have hnn : 0 ≤ 2 * M ^ 2 * β * α := by positivity
      linarith

/-- Running sum of live stage drifts `(G.stageGame s₀).payoff i a - z` recorded in history `h`. -/
def liveDriftSum (G : Game A) (s₀ : S) (i : I) (z : ℝ) : History A → ℝ
  | [] => 0
  | ⟨s, a⟩ :: h' =>
    (if hs : s = s₀ then (G.stageGame s₀).payoff i (hs ▸ a) - z else 0) +
      liveDriftSum G s₀ i z h'

@[simp]
lemma liveDriftSum_nil (G : Game A) (s₀ : S) (i : I) (z : ℝ) :
    liveDriftSum G s₀ i z [] = 0 := rfl

@[simp]
lemma liveDriftSum_cons_self (G : Game A) (s₀ : S) (i : I) (z : ℝ)
    (a : JointAction A s₀) (h : History A) :
    liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h) =
      ((G.stageGame s₀).payoff i a - z) + liveDriftSum G s₀ i z h := by
  simp [liveDriftSum]

/-- Expected cumulative absorption excess `E[1_{τ < k} (r_i - z)]` starting from `(h, s₀)`. -/
def exitExcess (G : Game A) (s₀ : S) (σ : Profile A) (i : I) (z : ℝ) :
    ℕ → History A → ℝ
  | 0, _ => 0
  | k + 1, h =>
    (jointLaw σ h s₀).expect fun a =>
      (exitReward G s₀ i a - exitProb G s₀ a * z) +
        stayProb G s₀ a * exitExcess G s₀ σ i z k (⟨s₀, a⟩ :: h)

/-- Expected stopped live drift `E[S_{min(k, τ)} - S_0]` (including transition date). -/
def liveEndDrift (G : Game A) (s₀ : S) (σ : Profile A) (i : I) (z : ℝ) :
    ℕ → History A → ℝ
  | 0, _ => 0
  | k + 1, h =>
    (jointLaw σ h s₀).expect fun a =>
      ((G.stageGame s₀).payoff i a - z) +
        stayProb G s₀ a * liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h)

/-- Expected terminal potential `E[potV α β (S_{min(k, τ)})]` starting from `(h, s₀)`. -/
def potVEnd (G : Game A) (s₀ : S) (σ : Profile A) (i : I) (z α β : ℝ) :
    ℕ → History A → ℝ
  | 0, h => potV α β (liveDriftSum G s₀ i z h)
  | k + 1, h =>
    (jointLaw σ h s₀).expect fun a =>
      exitProb G s₀ a * potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) +
        stayProb G s₀ a * potVEnd G s₀ σ i z α β k (⟨s₀, a⟩ :: h)

/-- Exact identity decomposing `centeredCum` into stopped live drift plus prefix absorption
excesses: `centeredCum n h = liveEndDrift n h + ∑ t < n, exitExcess t h`. -/
theorem centeredCum_eq_liveEndDrift_add_sum_exitExcess
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (z : ℝ) :
    ∀ (n : ℕ) (h : History A),
      centeredCum G σ i z n h s₀ =
        liveEndDrift G s₀ σ i z n h + ∑ t ∈ Finset.range n, exitExcess G s₀ σ i z t h
  | 0, h => by simp [centeredCum, liveEndDrift]
  | k + 1, h => by
    rw [centeredCum_succ_live hAbs]
    have ih := fun a => centeredCum_eq_liveEndDrift_add_sum_exitExcess hAbs σ i z k (⟨s₀, a⟩ :: h)
    have hexp :
        (jointLaw σ h s₀).expect (fun a =>
          ((G.stageGame s₀).payoff i a - z) +
            (k : ℝ) * (exitReward G s₀ i a - exitProb G s₀ a * z) +
            stayProb G s₀ a * centeredCum G σ i z k (⟨s₀, a⟩ :: h) s₀) =
        (jointLaw σ h s₀).expect (fun a =>
          ((G.stageGame s₀).payoff i a - z) +
            stayProb G s₀ a * liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h)) +
        ∑ t ∈ Finset.range k,
          (jointLaw σ h s₀).expect (fun a =>
            (exitReward G s₀ i a - exitProb G s₀ a * z) +
              stayProb G s₀ a * exitExcess G s₀ σ i z t (⟨s₀, a⟩ :: h)) := by
      have hpoint : ∀ a : JointAction A s₀,
          ((G.stageGame s₀).payoff i a - z) +
            (k : ℝ) * (exitReward G s₀ i a - exitProb G s₀ a * z) +
            stayProb G s₀ a * centeredCum G σ i z k (⟨s₀, a⟩ :: h) s₀ =
          (((G.stageGame s₀).payoff i a - z) +
            stayProb G s₀ a * liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h)) +
          ∑ t ∈ Finset.range k,
            ((exitReward G s₀ i a - exitProb G s₀ a * z) +
              stayProb G s₀ a * exitExcess G s₀ σ i z t (⟨s₀, a⟩ :: h)) := by
        intro a
        rw [ih a, mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
      rw [FinDist.expect_congr _ hpoint, FinDist.expect_add]
      congr 1
      unfold FinDist.expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hexp, Finset.sum_range_succ']
    simp [liveEndDrift, exitExcess]

lemma abs_exitExcess_le (G : Game A) (s₀ : S) (σ : Profile A) (i : I)
    {z M : ℝ} (hM : G.payoffBound + |z| ≤ M) :
    ∀ (k : ℕ) (h : History A), |exitExcess G s₀ σ i z k h| ≤ M
  | 0, _ => by
    simp only [exitExcess, abs_zero]
    linarith [G.payoffBound_nonneg, abs_nonneg z]
  | k + 1, h => by
    unfold exitExcess
    refine (jointLaw σ h s₀).abs_expect_le fun a => ?_
    have h1 : |exitReward G s₀ i a - exitProb G s₀ a * z| ≤ exitProb G s₀ a * M := by
      have hrew := abs_exitReward_le_exitProb_mul_payoffBound G s₀ i a
      have hex := exitProb_nonneg G s₀ a
      calc |exitReward G s₀ i a - exitProb G s₀ a * z|
          ≤ |exitReward G s₀ i a| + |exitProb G s₀ a * z| := abs_sub _ _
        _ ≤ exitProb G s₀ a * G.payoffBound + exitProb G s₀ a * |z| := by
            rw [abs_mul, abs_of_nonneg hex]
            linarith
        _ = exitProb G s₀ a * (G.payoffBound + |z|) := by ring
        _ ≤ exitProb G s₀ a * M := mul_le_mul_of_nonneg_left hM hex
    have h2 : |stayProb G s₀ a * exitExcess G s₀ σ i z k (⟨s₀, a⟩ :: h)| ≤
        stayProb G s₀ a * M := by
      rw [abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ a)]
      exact mul_le_mul_of_nonneg_left (abs_exitExcess_le G s₀ σ i hM k _)
        (stayProb_nonneg G s₀ a)
    calc |(exitReward G s₀ i a - exitProb G s₀ a * z) +
            stayProb G s₀ a * exitExcess G s₀ σ i z k (⟨s₀, a⟩ :: h)|
        ≤ |exitReward G s₀ i a - exitProb G s₀ a * z| +
            |stayProb G s₀ a * exitExcess G s₀ σ i z k (⟨s₀, a⟩ :: h)| := abs_add_le _ _
      _ ≤ exitProb G s₀ a * M + stayProb G s₀ a * M := add_le_add h1 h2
      _ = (stayProb G s₀ a + exitProb G s₀ a) * M := by ring
      _ = M := by rw [stayProb_add_exitProb, one_mul]

lemma potVEnd_nonneg (G : Game A) (s₀ : S) (σ : Profile A) (i : I)
    {z α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ (k : ℕ) (h : History A), 0 ≤ potVEnd G s₀ σ i z α β k h
  | 0, h => potV_nonneg hα hβ _
  | k + 1, h => by
    unfold potVEnd
    refine Finset.sum_nonneg fun a _ =>
      mul_nonneg ((jointLaw σ h s₀).nonneg a) (add_nonneg
        (mul_nonneg (exitProb_nonneg G s₀ a) (potV_nonneg hα hβ _))
        (mul_nonneg (stayProb_nonneg G s₀ a) (potVEnd_nonneg G s₀ σ i hα hβ k _)))

lemma mul_liveDrift_le_potVEnd (G : Game A) (s₀ : S) (σ : Profile A) (i : I)
    {z α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ (k : ℕ) (h : History A),
      α * (liveDriftSum G s₀ i z h + liveEndDrift G s₀ σ i z k h) ≤
        potVEnd G s₀ σ i z α β k h
  | 0, h => by
    simp only [liveEndDrift, add_zero, potVEnd]
    exact mul_le_potV hα hβ _
  | k + 1, h => by
    unfold liveEndDrift potVEnd
    have hrewrite :
        α * (liveDriftSum G s₀ i z h +
          (jointLaw σ h s₀).expect fun a =>
            ((G.stageGame s₀).payoff i a - z) +
              stayProb G s₀ a * liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h)) =
        (jointLaw σ h s₀).expect fun a =>
          exitProb G s₀ a * (α * liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) +
            stayProb G s₀ a * (α * (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h) +
              liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h))) := by
      have hconst : liveDriftSum G s₀ i z h =
          (jointLaw σ h s₀).expect (fun _ => liveDriftSum G s₀ i z h) :=
        (FinDist.expect_const _ _).symm
      conv_lhs => rw [hconst, ← FinDist.expect_add, ← FinDist.expect_mul_const]
      refine FinDist.expect_congr _ fun a => ?_
      simp only [liveDriftSum_cons_self]
      have hsum1 := stayProb_add_exitProb G s₀ a
      calc α * (liveDriftSum G s₀ i z h +
            (((G.stageGame s₀).payoff i a - z) +
              stayProb G s₀ a * liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h)))
          = (stayProb G s₀ a + exitProb G s₀ a) *
              (α * (((G.stageGame s₀).payoff i a - z) + liveDriftSum G s₀ i z h)) +
            stayProb G s₀ a * (α * liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h)) := by
            rw [hsum1]; ring
        _ = exitProb G s₀ a *
              (α * (((G.stageGame s₀).payoff i a - z) + liveDriftSum G s₀ i z h)) +
            stayProb G s₀ a *
              (α * ((((G.stageGame s₀).payoff i a - z) + liveDriftSum G s₀ i z h) +
                liveEndDrift G s₀ σ i z k (⟨s₀, a⟩ :: h))) := by ring
    rw [hrewrite]
    refine FinDist.expect_mono _ fun a => add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_potV hα hβ _) (exitProb_nonneg G s₀ a))
      (mul_le_mul_of_nonneg_left (mul_liveDrift_le_potVEnd G s₀ σ i hα hβ k _)
        (stayProb_nonneg G s₀ a))

/-- **Cardozo Lemma 1 (Punishment Engine, ZERO-Open-Gaps):**
Whenever `HasUpperMinmax G s₀ i ℓi` holds (with `|ℓi| ≤ G.payoffBound`), opponents can
construct a history-dependent behavioral punishment profile `π` holding every behavioral
deviation `τ` of player `i` to cumulative excess `≤ C` above `ℓi + η` at all horizons `n`. -/
theorem hasPunishment_of_hasUpperMinmax
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {i : I} {ℓi : ℝ} (hℓ : |ℓi| ≤ G.payoffBound) (hUp : HasUpperMinmax G s₀ i ℓi) :
    HasPunishment G s₀ i ℓi := by
  intro ηOrig hηOrig
  let η : ℝ := min ηOrig (1 / 2)
  have hη : 0 < η := lt_min hηOrig (by norm_num)
  have hη_le : η ≤ ηOrig := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  let z : ℝ := ℓi + η / 2
  let M : ℝ := 2 * G.payoffBound + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [G.payoffBound_nonneg]
  have hM_z : G.payoffBound + |z| ≤ M := by
    have h1 : |z| ≤ G.payoffBound + η / 2 := by
      calc |ℓi + η / 2| ≤ |ℓi| + |η / 2| := abs_add_le _ _
        _ = |ℓi| + η / 2 := by rw [abs_of_pos (half_pos hη)]
        _ ≤ G.payoffBound + η / 2 := by linarith
    dsimp [M]; linarith
  obtain ⟨u₀, hu₀, hMin⟩ := hUp η hη
  let β : ℝ := min (1 / M) (η / (16 * M ^ 2))
  have hβ_pos : 0 < β := lt_min (div_pos one_pos hM_pos)
    (div_pos hη (by positivity))
  have hβM : β * M ≤ 1 := by
    have h1 : β ≤ 1 / M := min_le_left _ _
    have := (le_div_iff₀ hM_pos).mp h1
    linarith
  have hβ_err : 2 * M ^ 2 * β ≤ η / 8 := by
    have h1 : β ≤ η / (16 * M ^ 2) := min_le_right _ _
    have hpos : 0 < 16 * M ^ 2 := by positivity
    have hmul := (le_div_iff₀ hpos).mp h1
    linarith
  let α : ℝ := min u₀ (β * η / 4)
  have hα_pos : 0 < α := lt_min hu₀ (div_pos (mul_pos hβ_pos hη) (by norm_num))
  have hα_le_u₀ : α ≤ u₀ := min_le_left _ _
  have hα_div_β : α / β ≤ η / 4 := by
    have h1 : α ≤ β * η / 4 := min_le_right _ _
    rw [div_le_iff₀ hβ_pos]
    linarith
  choose rowOfU hrowOfU using fun (u : ℝ) (hu1 : 0 < u) (hu2 : u ≤ u₀) => hMin u hu1 hu2
  let punRow : History A → MixedRow A s₀ := fun h =>
    rowOfU (potU α β (liveDriftSum G s₀ i z h))
      (potU_pos hα_pos _)
      (le_trans (potU_le hα_pos _) hα_le_u₀)
  let π : Profile A := liveRowProfile s₀ punRow
  let C : ℝ := 1 / β + M / α
  have hC_nn : 0 ≤ C := add_nonneg (div_nonneg zero_le_one (le_of_lt hβ_pos))
    (div_nonneg (le_of_lt hM_pos) (le_of_lt hα_pos))
  refine ⟨π, C, hC_nn, fun τ n => ?_⟩
  let σ := Function.update π i τ
  -- Core supermartingale bound: `exitExcess k h + potVEnd k h ≤ potV α β (liveDriftSum h)`.
  have hsuper : ∀ (k : ℕ) (h : History A),
      exitExcess G s₀ σ i z k h + potVEnd G s₀ σ i z α β k h ≤
        potV α β (liveDriftSum G s₀ i z h) := by
    intro k
    induction k with
    | zero =>
      intro h
      simp [exitExcess, potVEnd]
    | succ k ih =>
      intro h
      unfold exitExcess potVEnd
      rw [← FinDist.expect_add]
      let s : ℝ := liveDriftSum G s₀ i z h
      let u : ℝ := potU α β s
      have hstep1 :
          (jointLaw σ h s₀).expect (fun a =>
            ((exitReward G s₀ i a - exitProb G s₀ a * z) +
              stayProb G s₀ a * exitExcess G s₀ σ i z k (⟨s₀, a⟩ :: h)) +
            (exitProb G s₀ a * potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) +
              stayProb G s₀ a * potVEnd G s₀ σ i z α β k (⟨s₀, a⟩ :: h))) ≤
          (jointLaw σ h s₀).expect (fun a =>
            (exitReward G s₀ i a - exitProb G s₀ a * z) +
              potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h))) := by
        refine FinDist.expect_mono _ fun a => ?_
        have hih := ih (⟨s₀, a⟩ :: h)
        have hst := stayProb_nonneg G s₀ a
        have hsum1 := stayProb_add_exitProb G s₀ a
        have hmul := mul_le_mul_of_nonneg_left hih hst
        calc ((exitReward G s₀ i a - exitProb G s₀ a * z) +
                stayProb G s₀ a * exitExcess G s₀ σ i z k (⟨s₀, a⟩ :: h)) +
              (exitProb G s₀ a * potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) +
                stayProb G s₀ a * potVEnd G s₀ σ i z α β k (⟨s₀, a⟩ :: h))
            = (exitReward G s₀ i a - exitProb G s₀ a * z) +
                exitProb G s₀ a * potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) +
                stayProb G s₀ a * (exitExcess G s₀ σ i z k (⟨s₀, a⟩ :: h) +
                  potVEnd G s₀ σ i z α β k (⟨s₀, a⟩ :: h)) := by ring
          _ ≤ (exitReward G s₀ i a - exitProb G s₀ a * z) +
                exitProb G s₀ a * potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) +
                stayProb G s₀ a * potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) := by linarith
          _ = (exitReward G s₀ i a - exitProb G s₀ a * z) +
                (stayProb G s₀ a + exitProb G s₀ a) *
                  potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) := by ring
          _ = (exitReward G s₀ i a - exitProb G s₀ a * z) +
                potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) := by rw [hsum1, one_mul]
      have hstep2 :
          (jointLaw σ h s₀).expect (fun a =>
            (exitReward G s₀ i a - exitProb G s₀ a * z) +
              potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h))) ≤
          potV α β s + 2 * M ^ 2 * β * u +
            (jointLaw σ h s₀).expect (fun a =>
              (exitReward G s₀ i a - exitProb G s₀ a * z) +
                u * ((G.stageGame s₀).payoff i a - z)) := by
        have hpt : ∀ a : JointAction A s₀,
            (exitReward G s₀ i a - exitProb G s₀ a * z) +
              potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)) ≤
            (potV α β s + 2 * M ^ 2 * β * u) +
              ((exitReward G s₀ i a - exitProb G s₀ a * z) +
                u * ((G.stageGame s₀).payoff i a - z)) := by
          intro a
          rw [liveDriftSum_cons_self]
          have hl_abs : |(G.stageGame s₀).payoff i a - z| ≤ M := by
            calc |(G.stageGame s₀).payoff i a - z|
                ≤ |(G.stageGame s₀).payoff i a| + |z| := abs_sub _ _
              _ ≤ G.payoffBound + |z| := by linarith [G.abs_payoff_le_payoffBound i s₀ a]
              _ ≤ M := hM_z
          have hv := potV_step_le hα_pos hβ_pos hM_pos hβM hl_abs (s := s)
          have hcomm :
              ((G.stageGame s₀).payoff i a - z) + s = s + ((G.stageGame s₀).payoff i a - z) :=
            add_comm _ _
          dsimp only [s, u] at hv hcomm ⊢
          rw [hcomm]
          linarith
        calc (jointLaw σ h s₀).expect (fun a =>
                (exitReward G s₀ i a - exitProb G s₀ a * z) +
                  potV α β (liveDriftSum G s₀ i z (⟨s₀, a⟩ :: h)))
            ≤ (jointLaw σ h s₀).expect (fun a =>
                (potV α β s + 2 * M ^ 2 * β * u) +
                  ((exitReward G s₀ i a - exitProb G s₀ a * z) +
                    u * ((G.stageGame s₀).payoff i a - z))) := FinDist.expect_mono _ hpt
          _ = potV α β s + 2 * M ^ 2 * β * u +
                (jointLaw σ h s₀).expect (fun a =>
                  (exitReward G s₀ i a - exitProb G s₀ a * z) +
                    u * ((G.stageGame s₀).payoff i a - z)) := by
              rw [FinDist.expect_add, FinDist.expect_const]
      have hstep3 :
          (jointLaw σ h s₀).expect (fun a =>
            (exitReward G s₀ i a - exitProb G s₀ a * z) +
              u * ((G.stageGame s₀).payoff i a - z)) ≤ -(η / 4) * u := by
        dsimp only [σ]
        rw [Game.jointLaw_update_expect_eq_cond]
        refine (τ h s₀).expect_le_const fun a => ?_
        rw [condJointLaw_update_liveRowProfile s₀ punRow i τ h a]
        have hsplit :
            (FinDist.productD (soloRow (punRow h) i a)).expect (fun b =>
              (exitReward G s₀ i b - exitProb G s₀ b * z) +
                u * ((G.stageGame s₀).payoff i b - z)) =
            soloScore G s₀ (punRow h) i a z +
              u * (soloLiveMean G s₀ (punRow h) i a - z) := by
          rw [FinDist.expect_add, FinDist.expect_mul_const]
          congr 1
          unfold soloLiveMean liveMean
          have hfn : (fun b : JointAction A s₀ => (G.stageGame s₀).payoff i b - z) =
              fun b => (G.stageGame s₀).payoff i b + (-z) := by funext b; ring
          rw [hfn, FinDist.expect_add, FinDist.expect_const]
          ring
        rw [hsplit]
        exact hrowOfU u (potU_pos hα_pos s) (le_trans (potU_le hα_pos s) hα_le_u₀) a
      have hu_pos : 0 < u := potU_pos hα_pos s
      have hdrift : 2 * M ^ 2 * β * u + -(η / 4) * u ≤ 0 := by
        nlinarith [hβ_err, hu_pos]
      linarith
  have hex_le : ∀ t : ℕ, exitExcess G s₀ σ i z t [] ≤ η / 4 := by
    intro t
    have h1 := hsuper t []
    have h2 := potVEnd_nonneg G s₀ σ i (z := z) hα_pos hβ_pos t []
    have hV0 : potV α β (liveDriftSum G s₀ i z []) = α / β := by
      simp [potV]
    rw [hV0] at h1
    linarith
  have hlive_le : liveEndDrift G s₀ σ i z n [] ≤ C := by
    have h1 := mul_liveDrift_le_potVEnd G s₀ σ i (z := z) hα_pos hβ_pos n []
    simp only [liveDriftSum_nil, zero_add] at h1
    have h2 := hsuper n []
    have hV0 : potV α β (liveDriftSum G s₀ i z []) = α / β := by
      simp [potV]
    rw [hV0] at h2
    have h3 : -M ≤ exitExcess G s₀ σ i z n [] :=
      (abs_le.mp (abs_exitExcess_le G s₀ σ i hM_z n [])).1
    have h4 : α * liveEndDrift G s₀ σ i z n [] ≤ α / β + M := by linarith
    have h5 : α * C = α / β + M := by
      dsimp only [C]
      field_simp [ne_of_gt hα_pos, ne_of_gt hβ_pos]
    nlinarith [hα_pos]
  have hcum_z : centeredCum G σ i z n [] s₀ ≤ C + (n : ℝ) * (η / 4) := by
    rw [centeredCum_eq_liveEndDrift_add_sum_exitExcess hAbs σ i z n []]
    have hsum : ∑ t ∈ Finset.range n, exitExcess G s₀ σ i z t [] ≤ (n : ℝ) * (η / 4) := by
      calc ∑ t ∈ Finset.range n, exitExcess G s₀ σ i z t []
          ≤ ∑ _t ∈ Finset.range n, (η / 4) := Finset.sum_le_sum fun t _ => hex_le t
        _ = (n : ℝ) * (η / 4) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hshift : centeredCum G σ i (ℓi + ηOrig) n [] s₀ =
      centeredCum G σ i z n [] s₀ - (n : ℝ) * (ηOrig - η / 2) := by
    unfold centeredCum
    dsimp only [z]
    ring
  have hnn : 0 ≤ (n : ℝ) * (ηOrig - η / 2 - η / 4) :=
    mul_nonneg (Nat.cast_nonneg n) (by linarith)
  linarith

end Lemma1Punishment

/-! ## 2. Cardozo's Two-Guarantee Distribution Lemma (Section 2) -/

section TwoGuarantees

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- **Cardozo Section 2 ("A distribution with two guarantees"):**
If `x` is a safe product with `bestSoloReceiptLt G s₀ x i ℓi` and `HasLowerMinmax G s₀ i ℓi`,
then player `i` has a mixed action `t : FinDist (A s₀ i)` supported on safe replies
(`soloHazard G s₀ x i a = 0`) that simultaneously achieves:
1. live mean `≥ ℓi` against `x_{-i}`, and
2. opponent-induced absorption score `≥ 0` at `ℓi` for every `j ≠ i` and `c : A s₀ j`. -/
theorem exists_two_guarantees_of_hasLowerMinmax
    {G : Game A} {s₀ : S} {x : MixedRow A s₀} (hSafe : IsSafeProduct G s₀ x)
    {i : I} {ℓi : ℝ} (hRec : bestSoloReceiptLt G s₀ x i ℓi)
    (hLow : HasLowerMinmax G s₀ i ℓi) :
    ∃ t : FinDist (A s₀ i),
      (∀ a : A s₀ i, 0 < t.pmf a → soloHazard G s₀ x i a = 0) ∧
      ℓi ≤ t.expect (soloLiveMean G s₀ x i) ∧
      ∀ (j : I), j ≠ i → ∀ (c : A s₀ j),
        0 ≤ (FinDist.productD (Function.update (soloRow x j c) i t)).expect
          (fun b => exitReward G s₀ i b - exitProb G s₀ b * ℓi) := by
  classical
  let safeActs : Finset (A s₀ i) :=
    Finset.univ.filter fun a => soloHazard G s₀ x i a = 0
  have hsafe_ne : safeActs.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum1 : ∑ a : A s₀ i, (x i).pmf a = 1 := (x i).sum_one
    have hpos_ex : ∃ a : A s₀ i, 0 < (x i).pmf a := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a : A s₀ i, (x i).pmf a = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (hall a) ((x i).nonneg a)
      linarith
    obtain ⟨a, ha⟩ := hpos_ex
    have hmem : a ∈ safeActs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        soloHazard_eq_zero_of_isSafeProduct_of_pos hSafe ha⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty a hmem
  let OppIdx := Σ j : {j : I // j ≠ i}, A s₀ j.1
  let Idx := Option OppIdx
  let φ : ℝ → A s₀ i → Idx → ℝ := fun z a k =>
    match k with
    | none => soloLiveMean G s₀ x i a - z
    | some kc =>
        (FinDist.productD (soloRow (soloRow x i a) kc.1.1 kc.2)).expect
          (fun b => exitReward G s₀ i b - exitProb G s₀ b * z)
  let K : Set (Idx → ℝ) := convexHull ℝ (φ ℓi '' (safeActs : Set (A s₀ i)))
  let Q : Set (Idx → ℝ) := {v : Idx → ℝ | ∀ k : Idx, 0 ≤ v k}
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsCompact K := (safeActs.finite_toSet.image (φ ℓi)).isCompact_convexHull ℝ
  have hQ_conv : Convex ℝ Q := by
    intro v hv w hw a b ha hb _ k
    exact add_nonneg (mul_nonneg ha (hv k)) (mul_nonneg hb (hw k))
  have hQ_closed : IsClosed Q := by
    have hEq : Q = ⋂ k : Idx, {v : Idx → ℝ | 0 ≤ v k} := by
      ext v; simp [Q]
    rw [hEq]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
  have hnot_disj : ¬ Disjoint K Q := by
    intro hDisj
    obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hQ_conv hQ_closed hDisj
    let w : Idx → ℝ := fun k => f (Pi.single k 1)
    have hv_neg : v < 0 := by
      have h0Q : (0 : Idx → ℝ) ∈ Q := fun _ => le_rfl
      have := hfv 0 h0Q
      simpa using this
    have hu_neg : u < 0 := lt_trans huv hv_neg
    have hw_nn : ∀ k : Idx, 0 ≤ w k := by
      intro k
      by_contra hneg
      have hlt : w k < 0 := not_le.mp hneg
      let r : ℝ := (v - 1) / w k
      have hr_pos : 0 < r := div_pos_of_neg_of_neg (by linarith) hlt
      have hmem : r • Pi.single k (1 : ℝ) ∈ Q := by
        intro k'
        by_cases hk : k' = k
        · subst hk; simp [Pi.single_eq_same, le_of_lt hr_pos]
        · simp [Pi.single_eq_of_ne hk]
      have hfv_r := hfv (r • Pi.single k 1) hmem
      rw [map_smul, smul_eq_mul] at hfv_r
      have hcalc : r * w k = v - 1 := div_mul_cancel₀ (v - 1) (ne_of_lt hlt)
      dsimp only [w] at hcalc
      linarith
    have hf_eq : ∀ y : Idx → ℝ, f y = ∑ k : Idx, w k * y k := by
      intro y
      have hy : y = ∑ k : Idx, y k • Pi.single k (1 : ℝ) := by
        ext k'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hsafe_neg : ∀ a ∈ safeActs, ∑ k : Idx, w k * φ ℓi a k < u := by
      intro a ha
      rw [← hf_eq (φ ℓi a)]
      exact hfu _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)
    -- Choose `z < ℓi` sufficiently close to `ℓi` so both exit replies and safe weighted
    -- derivatives remain strictly negative.
    let unsafeActs : Finset (A s₀ i) :=
      Finset.univ.filter fun a => 0 < soloHazard G s₀ x i a
    have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
        (∀ a ∈ unsafeActs, soloScore G s₀ x i a (ℓi - δ) < 0) ∧
        (∀ a ∈ safeActs, ∑ k : Idx, w k * φ (ℓi - δ) a k ≤ u / 2) := by
      let Wsum : ℝ := ∑ k : Idx, w k
      have hWsum_nn : 0 ≤ Wsum := Finset.sum_nonneg fun k _ => hw_nn k
      let δSafe : ℝ := (-u / 2) / (Wsum + 1)
      have hδSafe_pos : 0 < δSafe := div_pos (by linarith) (by linarith)
      by_cases hu_ne : unsafeActs.Nonempty
      · let minGap : ℝ := unsafeActs.inf' hu_ne fun a => -soloScore G s₀ x i a ℓi
        have hminGap_pos : 0 < minGap := by
          obtain ⟨a₀, ha₀, hle⟩ := Finset.exists_min_image unsafeActs
            (fun a => -soloScore G s₀ x i a ℓi) hu_ne
          have hinf : minGap = -soloScore G s₀ x i a₀ ℓi :=
            le_antisymm (Finset.inf'_le _ ha₀) (Finset.le_inf' hu_ne _ hle)
          rw [hinf]
          have := hRec a₀ (Finset.mem_filter.mp ha₀).2
          linarith
        refine ⟨min δSafe (minGap / 2), lt_min hδSafe_pos (half_pos hminGap_pos), ?_, ?_⟩
        · intro a ha
          have hgap : minGap ≤ -soloScore G s₀ x i a ℓi := Finset.inf'_le _ ha
          have hδ_le : min δSafe (minGap / 2) ≤ minGap / 2 := min_le_right _ _
          have hhaz1 : soloHazard G s₀ x i a ≤ 1 := soloHazard_le_one G s₀ x i a
          have hhaz0 : 0 ≤ soloHazard G s₀ x i a := soloHazard_nonneg G s₀ x i a
          rw [soloScore_eq_sub]
          have hsc : soloExitReward G s₀ x i a - soloHazard G s₀ x i a * ℓi =
              soloScore G s₀ x i a ℓi := (soloScore_eq_sub G s₀ x i a ℓi).symm
          have hδpos : 0 < min δSafe (minGap / 2) := lt_min hδSafe_pos (half_pos hminGap_pos)
          nlinarith
        · intro a ha
          have hδ_le : min δSafe (minGap / 2) ≤ δSafe := min_le_left _ _
          have hδ_nn : 0 ≤ min δSafe (minGap / 2) :=
            le_of_lt (lt_min hδSafe_pos (half_pos hminGap_pos))
          have hdiff : ∀ k : Idx, φ (ℓi - min δSafe (minGap / 2)) a k - φ ℓi a k ≤
              min δSafe (minGap / 2) := by
            intro k
            cases k with
            | none => dsimp [φ]; linarith
            | some kc =>
              rcases kc with ⟨⟨j, _⟩, c⟩
              dsimp only [φ]
              have hsub : (FinDist.productD (soloRow (soloRow x i a) j c)).expect
                  (fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓi - min δSafe (minGap / 2))) -
                  (FinDist.productD (soloRow (soloRow x i a) j c)).expect
                    (fun b => exitReward G s₀ i b - exitProb G s₀ b * ℓi) =
                  min δSafe (minGap / 2) *
                    hazard G s₀ (soloRow (soloRow x i a) j c) := by
                unfold hazard FinDist.expect
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
              rw [hsub]
              have hh1 : hazard G s₀ (soloRow (soloRow x i a) j c) ≤ 1 := hazard_le_one _ _ _
              nlinarith
          have hsum_diff : ∑ k : Idx, w k * φ (ℓi - min δSafe (minGap / 2)) a k -
              ∑ k : Idx, w k * φ ℓi a k ≤ Wsum * min δSafe (minGap / 2) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            have := mul_le_mul_of_nonneg_left (hdiff k) (hw_nn k)
            linarith
          have hWbound : Wsum * min δSafe (minGap / 2) ≤ -u / 2 := by
            have h1 : Wsum * min δSafe (minGap / 2) ≤ (Wsum + 1) * δSafe := by nlinarith
            have h2 : (Wsum + 1) * δSafe = -u / 2 := by
              dsimp only [δSafe]
              field_simp [show Wsum + 1 ≠ 0 by linarith]
            linarith
          linarith [hsafe_neg a ha]
      · refine ⟨δSafe, hδSafe_pos, ?_, ?_⟩
        · intro a ha; exact absurd ⟨a, ha⟩ hu_ne
        · intro a ha
          have hdiff : ∀ k : Idx, φ (ℓi - δSafe) a k - φ ℓi a k ≤ δSafe := by
            intro k
            cases k with
            | none => dsimp [φ]; linarith
            | some kc =>
              rcases kc with ⟨⟨j, _⟩, c⟩
              dsimp only [φ]
              have hsub : (FinDist.productD (soloRow (soloRow x i a) j c)).expect
                  (fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓi - δSafe)) -
                  (FinDist.productD (soloRow (soloRow x i a) j c)).expect
                    (fun b => exitReward G s₀ i b - exitProb G s₀ b * ℓi) =
                  δSafe * hazard G s₀ (soloRow (soloRow x i a) j c) := by
                unfold hazard FinDist.expect
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
              rw [hsub]
              have hh1 : hazard G s₀ (soloRow (soloRow x i a) j c) ≤ 1 := hazard_le_one _ _ _
              nlinarith [hδSafe_pos]
          have hsum_diff : ∑ k : Idx, w k * φ (ℓi - δSafe) a k -
              ∑ k : Idx, w k * φ ℓi a k ≤ Wsum * δSafe := by
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            have := mul_le_mul_of_nonneg_left (hdiff k) (hw_nn k)
            linarith
          have hWbound : Wsum * δSafe ≤ -u / 2 := by
            have h1 : Wsum * δSafe ≤ (Wsum + 1) * δSafe := by nlinarith
            have h2 : (Wsum + 1) * δSafe = -u / 2 := by
              dsimp only [δSafe]
              field_simp [show Wsum + 1 ≠ 0 by linarith]
            linarith
          linarith [hsafe_neg a ha]
    obtain ⟨δ, hδ_pos, hunsafe_z, hsafe_z⟩ := hδ_exists
    let z : ℝ := ℓi - δ
    obtain ⟨u₀, hu₀, hLow_z⟩ := hLow z (by dsimp [z]; linarith)
    let wLive : ℝ := w none
    let wOpp : (j : I) → j ≠ i → A s₀ j → ℝ := fun j hj c => w (some ⟨⟨j, hj⟩, c⟩)
    let Wj : (j : I) → ℝ := fun j =>
      if hj : j = i then 0 else ∑ c : A s₀ j, wOpp j hj c
    have hWj_nn : ∀ j, 0 ≤ Wj j := by
      intro j; dsimp only [Wj]; split_ifs with hj
      · exact le_rfl
      · exact Finset.sum_nonneg fun c _ => hw_nn _
    -- Unconstrained smooth curve `pmfCurve γ j c` agreeing with valid `FinDist` for small `γ ≥ 0`.
    let pmfCurve : ℝ → (j : I) → A s₀ j → ℝ := fun γ j c =>
      if hj : j = i then (x j).pmf c
      else (1 - γ * Wj j) * (x j).pmf c + γ * wOpp j hj c
    let scoreCurve : A s₀ i → ℝ → ℝ := fun a γ =>
      ∑ b : JointAction A s₀,
        ((if b i = a then (1 : ℝ) else 0) * ∏ j ∈ Finset.univ.erase i, pmfCurve γ j (b j)) *
          ((exitReward G s₀ i b - exitProb G s₀ b * z) +
            (γ * wLive) * ((G.stageGame s₀).payoff i b - z))
    -- For every action `a`, `scoreCurve a γ < 0` for all sufficiently small `γ > 0`.
    have hev_neg : ∀ a : A s₀ i, ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), scoreCurve a γ < 0 := by
      intro a
      have hprod0 : ∀ b : JointAction A s₀,
          (if b i = a then (1 : ℝ) else 0) * ∏ j ∈ Finset.univ.erase i, pmfCurve 0 j (b j) =
            (FinDist.productD (soloRow x i a)).pmf b := by
        intro b
        unfold FinDist.productD soloRow
        dsimp only
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j => (Function.update x i (FinDist.pure a) j).pmf (b j))
          (Finset.mem_univ i)]
        congr 1
        · simp only [Function.update_self, FinDist.pure]
          by_cases hba : b i = a
          · simp [hba]
          · simp [hba, Ne.symm hba]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [pmfCurve, hji]
      have hsc0 : scoreCurve a 0 = soloScore G s₀ x i a z := by
        dsimp only [scoreCurve]
        unfold soloScore FinDist.expect
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hprod0 b]; ring
      by_cases hasafe : a ∈ safeActs
      · have hhaz0 : soloHazard G s₀ x i a = 0 := (Finset.mem_filter.mp hasafe).2
        have hsc0_zero : scoreCurve a 0 = 0 := by
          rw [hsc0, soloScore_eq_sub, hhaz0, zero_mul, sub_zero]
          have habs := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x i a) i
          change |soloExitReward G s₀ x i a| ≤ soloHazard G s₀ x i a * G.payoffBound at habs
          rw [hhaz0, zero_mul] at habs
          exact abs_nonpos_iff.mp habs
        -- Compute derivative of `scoreCurve a` at `0`: equals `∑ k, w k * φ z a k ≤ u / 2 < 0`.
        have hderiv_pmf : ∀ (j : I) (hj : j ≠ i) (c : A s₀ j),
            HasDerivAt (fun γ => pmfCurve γ j c) (wOpp j hj c - Wj j * (x j).pmf c) 0 := by
          intro j hj c
          have heq : (fun γ => pmfCurve γ j c) =
              fun γ => (x j).pmf c + γ * (wOpp j hj c - Wj j * (x j).pmf c) := by
            funext γ; simp [pmfCurve, hj]; ring
          rw [heq]
          simpa only [one_mul, id] using
            ((hasDerivAt_id (0 : ℝ)).mul_const (wOpp j hj c - Wj j * (x j).pmf c)).const_add
              ((x j).pmf c)
        have hderiv_prod : ∀ b : JointAction A s₀,
            HasDerivAt (fun γ => ∏ j ∈ Finset.univ.erase i, pmfCurve γ j (b j))
              (∑ j ∈ Finset.univ.erase i,
                (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                  (if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j))) 0 := by
          intro b
          have h1 := hasDerivAt_finset_prod (Finset.univ.erase i)
            (fun j γ => pmfCurve γ j (b j))
            (fun j => if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j))
            (0 : ℝ) (fun j hj => by
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              simpa [hji] using hderiv_pmf j hji (b j))
          convert h1 using 1
          refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [pmfCurve, hki]
        have hderiv_sc : HasDerivAt (scoreCurve a) (∑ k : Idx, w k * φ z a k) 0 := by
          have hterm : ∀ b : JointAction A s₀,
              HasDerivAt (fun γ =>
                ((if b i = a then (1 : ℝ) else 0) * ∏ j ∈ Finset.univ.erase i, pmfCurve γ j (b j)) *
                  ((exitReward G s₀ i b - exitProb G s₀ b * z) +
                    (γ * wLive) * ((G.stageGame s₀).payoff i b - z)))
                (((if b i = a then (1 : ℝ) else 0) *
                  (∑ j ∈ Finset.univ.erase i,
                    (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                      (if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j)))) *
                  (exitReward G s₀ i b - exitProb G s₀ b * z) +
                (FinDist.productD (soloRow x i a)).pmf b *
                  (wLive * ((G.stageGame s₀).payoff i b - z))) 0 := by
            intro b
            have hd1 : HasDerivAt (fun γ => (if b i = a then (1 : ℝ) else 0) *
                ∏ j ∈ Finset.univ.erase i, pmfCurve γ j (b j))
                ((if b i = a then (1 : ℝ) else 0) *
                  ∑ j ∈ Finset.univ.erase i,
                    (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                      (if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j))) 0 :=
              (hderiv_prod b).const_mul _
            have hd2 : HasDerivAt (fun γ =>
                (exitReward G s₀ i b - exitProb G s₀ b * z) +
                  (γ * wLive) * ((G.stageGame s₀).payoff i b - z))
                (wLive * ((G.stageGame s₀).payoff i b - z)) 0 := by
              have heq2 : (fun γ =>
                  (exitReward G s₀ i b - exitProb G s₀ b * z) +
                    (γ * wLive) * ((G.stageGame s₀).payoff i b - z)) =
                  fun γ => (exitReward G s₀ i b - exitProb G s₀ b * z) +
                    γ * (wLive * ((G.stageGame s₀).payoff i b - z)) := by
                funext γ; ring
              rw [heq2]
              simpa only [one_mul, id] using
                ((hasDerivAt_id (0 : ℝ)).mul_const
                  (wLive * ((G.stageGame s₀).payoff i b - z))).const_add _
            have hmul := hd1.mul hd2
            have hv1 : (if b i = a then (1 : ℝ) else 0) *
                ∏ j ∈ Finset.univ.erase i, pmfCurve 0 j (b j) =
                (FinDist.productD (soloRow x i a)).pmf b := hprod0 b
            convert hmul using 1
            rw [hv1]
            ring
          have hsum_d := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => hterm b
          convert hsum_d using 1
          -- Match the derivative sum with `∑ k : Idx, w k * φ z a k`.
          rw [Finset.sum_add_distrib]
          have hlive_part :
              ∑ b : JointAction A s₀,
                (FinDist.productD (soloRow x i a)).pmf b *
                  (wLive * ((G.stageGame s₀).payoff i b - z)) =
              w none * φ z a none := by
            dsimp only [wLive, φ]
            unfold soloLiveMean liveMean FinDist.expect
            have h1 : ∑ b, (FinDist.productD (soloRow x i a)).pmf b *
                (w none * ((G.stageGame s₀).payoff i b - z)) =
                w none * (∑ b, (FinDist.productD (soloRow x i a)).pmf b *
                  (G.stageGame s₀).payoff i b -
                  ∑ b, (FinDist.productD (soloRow x i a)).pmf b * z) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [h1, ← Finset.sum_mul, (FinDist.productD (soloRow x i a)).sum_one, one_mul]
          have hopp_part :
              ∑ b : JointAction A s₀,
                ((if b i = a then (1 : ℝ) else 0) *
                  ∑ j ∈ Finset.univ.erase i,
                    (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                      (if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j))) *
                  (exitReward G s₀ i b - exitProb G s₀ b * z) =
              ∑ kc : OppIdx, w (some kc) * φ z a (some kc) := by
            have hswap :
                ∑ b : JointAction A s₀,
                  ((if b i = a then (1 : ℝ) else 0) *
                    ∑ j ∈ Finset.univ.erase i,
                      (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                        (if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j))) *
                    (exitReward G s₀ i b - exitProb G s₀ b * z) =
                ∑ j ∈ Finset.univ.erase i,
                  ∑ b : JointAction A s₀,
                    (if b i = a then (1 : ℝ) else 0) *
                      (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                      (if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j)) *
                      (exitReward G s₀ i b - exitProb G s₀ b * z) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
            rw [hswap]
            -- Simplify each `j ≠ i`: the `-Wj j * (x j).pmf (b j)` part gives `0`.
            have hj_eq : ∀ j ∈ Finset.univ.erase i,
                (∑ b : JointAction A s₀,
                  (if b i = a then (1 : ℝ) else 0) *
                    (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                    (if hj : j = i then 0 else wOpp j hj (b j) - Wj j * (x j).pmf (b j)) *
                    (exitReward G s₀ i b - exitProb G s₀ b * z)) =
                ∑ c : A s₀ j,
                  (if hj : j = i then 0 else wOpp j hj c) *
                    (FinDist.productD (soloRow (soloRow x i a) j c)).expect
                      (fun b => exitReward G s₀ i b - exitProb G s₀ b * z) := by
              intro j hj
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              simp only [hji, ↓reduceDIte]
              have hsplit_j :
                  (∑ b : JointAction A s₀,
                    (if b i = a then (1 : ℝ) else 0) *
                      (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                      (wOpp j hji (b j) - Wj j * (x j).pmf (b j)) *
                      (exitReward G s₀ i b - exitProb G s₀ b * z)) =
                  (∑ b : JointAction A s₀,
                    (if b i = a then (1 : ℝ) else 0) *
                      (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                      wOpp j hji (b j) * (exitReward G s₀ i b - exitProb G s₀ b * z)) -
                  Wj j * soloScore G s₀ x i a z := by
                have hneg :
                    ∑ b : JointAction A s₀,
                      (if b i = a then (1 : ℝ) else 0) *
                        (∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) *
                        (Wj j * (x j).pmf (b j)) *
                        (exitReward G s₀ i b - exitProb G s₀ b * z) =
                    Wj j * soloScore G s₀ x i a z := by
                  unfold soloScore FinDist.expect
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  have hpmf : (FinDist.productD (soloRow x i a)).pmf b =
                      (if b i = a then (1 : ℝ) else 0) *
                        ((x j).pmf (b j) *
                          ∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) := by
                    rw [← hprod0 b]
                    congr 1
                    rw [← Finset.mul_prod_erase (Finset.univ.erase i)
                      (fun k => pmfCurve 0 k (b k)) hj]
                    congr 1
                    · simp [pmfCurve, hji]
                    · refine Finset.prod_congr rfl fun k hk => ?_
                      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
                      simp [pmfCurve, hki]
                  rw [hpmf]; ring
                rw [← hneg, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun b _ => by ring
              rw [hsplit_j, show soloScore G s₀ x i a z = 0 by linarith [hsc0, hsc0_zero],
                mul_zero, sub_zero]
              -- Express first sum as `∑ c, wOpp j hji c * E_{soloRow (soloRow x i a) j c}[...]`.
              unfold FinDist.expect
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hpmf_jc : ∀ c : A s₀ j,
                  (FinDist.productD (soloRow (soloRow x i a) j c)).pmf b =
                    (if b j = c then (1 : ℝ) else 0) *
                      ((if b i = a then (1 : ℝ) else 0) *
                        ∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) := by
                intro c
                unfold FinDist.productD soloRow
                dsimp only
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
                have hfac_i : (Function.update (Function.update x i (FinDist.pure a)) j
                    (FinDist.pure c) i).pmf (b i) = if b i = a then 1 else 0 := by
                  simp only [Function.update_of_ne (Ne.symm hji), Function.update_self,
                    FinDist.pure]
                  by_cases hba : b i = a
                  · simp [hba]
                  · simp [hba, Ne.symm hba]
                have hfac_j : (Function.update (Function.update x i (FinDist.pure a)) j
                    (FinDist.pure c) j).pmf (b j) = if b j = c then 1 else 0 := by
                  simp only [Function.update_self, FinDist.pure]
                  by_cases hbc : b j = c
                  · simp [hbc]
                  · simp [hbc, Ne.symm hbc]
                have hfac_rest : ∏ k ∈ (Finset.univ.erase i).erase j,
                    (Function.update (Function.update x i (FinDist.pure a)) j
                      (FinDist.pure c) k).pmf (b k) =
                    ∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k) := by
                  refine Finset.prod_congr rfl fun k hk => ?_
                  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
                  have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
                  simp [Function.update_of_ne hkj, Function.update_of_ne hki]
                rw [hfac_i, hfac_j, hfac_rest]; ring
              simp_rw [hpmf_jc]
              rw [Finset.sum_eq_single (b j)]
              · simp only [↓reduceIte, one_mul]; ring
              · intro c _ hcb
                have : b j ≠ c := Ne.symm hcb
                simp [this]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [Finset.sum_congr rfl hj_eq]
            -- Reindex `∑ j ∈ univ.erase i, ∑ c, ...` as `∑ kc : OppIdx, ...`.
            rw [Fintype.sum_sigma]
            symm
            refine Finset.sum_bij (fun (j : {j : I // j ≠ i}) _ => j.1)
              (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
              (fun j₁ _ j₂ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, Finset.ne_of_mem_erase hj⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ => by simp [wOpp, φ, j.2])
          rw [hlive_part, hopp_part]
          rw [Fintype.sum_option, add_comm]
        -- Since `scoreCurve a 0 = 0` and derivative at `0` is `≤ u / 2 < 0`, `scoreCurve a γ < 0`
        -- for all small `γ > 0`.
        have hd_neg : ∑ k : Idx, w k * φ z a k < 0 :=
          lt_of_le_of_lt (hsafe_z a hasafe) (by linarith)
        have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv_sc
        have hslope_pos : Filter.Tendsto (slope (scoreCurve a) 0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ k : Idx, w k * φ z a k)) :=
          hslope.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
        have hev := (hslope_pos.eventually (gt_mem_nhds hd_neg)).and self_mem_nhdsWithin
        filter_upwards [hev] with γ ⟨hsl, hγpos⟩
        rw [slope_def_field, hsc0_zero, sub_zero, sub_zero, div_lt_iff₀ hγpos, zero_mul] at hsl
        exact hsl
      · -- Unsafe reply: `scoreCurve a 0 = soloScore G s₀ x i a z < 0`, so negative near `0`.
        have hhaz_pos : 0 < soloHazard G s₀ x i a := by
          have hne0 : soloHazard G s₀ x i a ≠ 0 := fun h0 =>
            hasafe (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)
          exact lt_of_le_of_ne (soloHazard_nonneg G s₀ x i a) (Ne.symm hne0)
        have hneg0 : scoreCurve a 0 < 0 := by
          rw [hsc0]
          exact hunsafe_z a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hhaz_pos⟩)
        have hcont : Continuous (scoreCurve a) := by
          have hcont_pmf : ∀ j c, Continuous (fun γ => pmfCurve γ j c) := by
            intro j c; dsimp only [pmfCurve]; split_ifs <;> fun_prop
          have hcont_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ),
              (∀ k ∈ s, Continuous (F k)) → Continuous (fun γ => ∑ k ∈ s, F k γ) := by
            intro ι s F hF
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert k s hk ih =>
              simp_rw [Finset.sum_insert hk]
              exact (hF k (Finset.mem_insert_self k s)).add
                (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
          have hcont_prod : ∀ {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ),
              (∀ k ∈ s, Continuous (F k)) → Continuous (fun γ => ∏ k ∈ s, F k γ) := by
            intro ι s F hF
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert k s hk ih =>
              simp_rw [Finset.prod_insert hk]
              exact (hF k (Finset.mem_insert_self k s)).mul
                (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
          have hterm_cont : ∀ b : JointAction A s₀, Continuous (fun γ =>
              ((if b i = a then (1 : ℝ) else 0) * ∏ j ∈ Finset.univ.erase i, pmfCurve γ j (b j)) *
                ((exitReward G s₀ i b - exitProb G s₀ b * z) +
                  (γ * wLive) * ((G.stageGame s₀).payoff i b - z))) := by
            intro b
            have hp : Continuous (fun γ => ∏ j ∈ Finset.univ.erase i, pmfCurve γ j (b j)) :=
              hcont_prod (Finset.univ.erase i) (fun j γ => pmfCurve γ j (b j))
                fun j _ => hcont_pmf j (b j)
            exact (continuous_const.mul hp).mul (by fun_prop)
          dsimp only [scoreCurve]
          exact hcont_sum Finset.univ _ fun b _ => hterm_cont b
        exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds hneg0)
    -- Intersect finitely many neighborhoods of `0⁺` plus feasibility bounds on `γ`.
    have hev_all : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ a : A s₀ i, scoreCurve a γ < 0) ∧
        (γ * wLive ≤ u₀) ∧
        (∀ j : I, γ * Wj j ≤ 1) ∧
        (0 < γ) := by
      have h1 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a : A s₀ i, scoreCurve a γ < 0 :=
        Filter.eventually_all.mpr hev_neg
      have h2 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), γ * wLive ≤ u₀ := by
        have hcont : Continuous (fun γ : ℝ => γ * wLive) := continuous_id.mul continuous_const
        exact ((hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by simpa using hu₀))).mono fun _ => le_of_lt
      have h3 : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j : I, γ * Wj j ≤ 1 := by
        refine Filter.eventually_all.mpr fun j => ?_
        have hcont : Continuous (fun γ : ℝ => γ * Wj j) := continuous_id.mul continuous_const
        exact ((hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) * Wj j < 1))).mono fun _ => le_of_lt
      exact h1.and (h2.and (h3.and self_mem_nhdsWithin))
    obtain ⟨γ, hγ_sc, hγ_u, hγ_W, hγ_pos⟩ := hev_all.exists
    -- Build the valid perturbed mixed row `xγ` at `γ`.
    let xγ : MixedRow A s₀ := fun j =>
      { pmf := pmfCurve γ j
        nonneg := fun c => by
          dsimp only [pmfCurve]
          split_ifs with hj
          · exact (x j).nonneg c
          · exact add_nonneg (mul_nonneg (by linarith [hγ_W j]) ((x j).nonneg c))
              (mul_nonneg (le_of_lt hγ_pos) (hw_nn _))
        sum_one := by
          dsimp only [pmfCurve]
          split_ifs with hj
          · exact (x j).sum_one
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, (x j).sum_one, mul_one,
              ← Finset.mul_sum]
            have hWj_eq : ∑ c : A s₀ j, wOpp j hj c = Wj j := by simp [Wj, hj]
            rw [hWj_eq]
            ring }
    obtain ⟨aStar, haStar⟩ := hLow_z (γ * wLive)
      (mul_nonneg (le_of_lt hγ_pos) (hw_nn none)) hγ_u xγ
    have heq_sc : scoreCurve aStar γ =
        soloScore G s₀ xγ i aStar z +
          (γ * wLive) * (soloLiveMean G s₀ xγ i aStar - z) := by
      have hpmf_eq : ∀ b : JointAction A s₀,
          (if b i = aStar then (1 : ℝ) else 0) * ∏ j ∈ Finset.univ.erase i, pmfCurve γ j (b j) =
            (FinDist.productD (soloRow xγ i aStar)).pmf b := by
        intro b
        unfold FinDist.productD soloRow
        dsimp only
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp only [Function.update_self, FinDist.pure]
          by_cases hba : b i = aStar
          · simp [hba]
          · simp [hba, Ne.symm hba]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [Function.update_of_ne hji, xγ]
      dsimp only [scoreCurve]
      simp_rw [hpmf_eq]
      change (FinDist.productD (soloRow xγ i aStar)).expect (fun b =>
          (exitReward G s₀ i b - exitProb G s₀ b * z) +
            (γ * wLive) * ((G.stageGame s₀).payoff i b - z)) = _
      rw [FinDist.expect_add, FinDist.expect_mul_const]
      congr 1
      unfold soloLiveMean liveMean
      have hfn : (fun b : JointAction A s₀ => (G.stageGame s₀).payoff i b - z) =
          fun b => (G.stageGame s₀).payoff i b + (-z) := by funext b; ring
      rw [hfn, FinDist.expect_add, FinDist.expect_const]
      ring
    linarith [hγ_sc aStar]
  -- Extract `v ∈ K ∩ Q` and unpack its convex-combination weights on `safeActs`.
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨v, hvK, hvQ⟩ := hnot_disj
  dsimp only [K] at hvK
  rw [_root_.convexHull_eq] at hvK
  obtain ⟨ι, sFin, wt, pt, hwt_nn, hwt_sum, hpt_mem, hv_eq⟩ := hvK
  choose actOf hact_mem hact_eq using fun k (hk : k ∈ sFin) => hpt_mem k hk
  let tPmf : A s₀ i → ℝ := fun a =>
    ∑ k ∈ sFin.attach, if actOf k.1 k.2 = a then wt k.1 else 0
  have ht_nn : ∀ a, 0 ≤ tPmf a := fun a =>
    Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact hwt_nn k.1 k.2
      · exact le_rfl
  have ht_sum : ∑ a : A s₀ i, tPmf a = 1 := by
    dsimp only [tPmf]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ sFin.attach,
        (∑ a : A s₀ i, if actOf k.1 k.2 = a then wt k.1 else 0) = wt k.1 := by
      intro k _
      rw [Finset.sum_eq_single (actOf k.1 k.2)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_attach sFin wt, hwt_sum]
  let t : FinDist (A s₀ i) := ⟨tPmf, ht_nn, ht_sum⟩
  have htexp : ∀ g : A s₀ i → ℝ,
      t.expect g = ∑ k ∈ sFin.attach, wt k.1 * g (actOf k.1 k.2) := by
    intro g
    unfold FinDist.expect
    dsimp only [t, tPmf]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (actOf k.1 k.2)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsum_v : ∀ idx : Idx, t.expect (fun a => φ ℓi a idx) = v idx := by
    intro idx
    rw [htexp, ← hv_eq]
    simp only [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← Finset.sum_attach sFin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hact_eq k.1 k.2]
  refine ⟨t, ?_, ?_, ?_⟩
  · intro a ha
    have hex : ∃ k ∈ sFin.attach, actOf k.1 k.2 = a := by
      by_contra hnone
      push Not at hnone
      have h0 : t.pmf a = 0 := Finset.sum_eq_zero fun k hk => by simp [hnone k hk]
      linarith
    obtain ⟨k, _, hka⟩ := hex
    rw [← hka]
    exact (Finset.mem_filter.mp (hact_mem k.1 k.2)).2
  · have hge := hvQ none
    rw [← hsum_v none] at hge
    dsimp only [φ] at hge
    have hsub : t.expect (fun a => soloLiveMean G s₀ x i a - ℓi) =
        t.expect (soloLiveMean G s₀ x i) - ℓi := by
      have hfn : (fun a => soloLiveMean G s₀ x i a - ℓi) =
          fun a => soloLiveMean G s₀ x i a + (-ℓi) := by funext a; ring
      rw [hfn, FinDist.expect_add, FinDist.expect_const]; ring
    linarith
  · intro j hj c
    have hge := hvQ (some ⟨⟨j, hj⟩, c⟩)
    rw [← hsum_v (some ⟨⟨j, hj⟩, c⟩)] at hge
    dsimp only [φ] at hge
    have hdisint := FinDist.expect_productD_update (soloRow x j c) i t
      (fun b => exitReward G s₀ i b - exitProb G s₀ b * ℓi)
    rw [hdisint]
    have hcomm : ∀ a : A s₀ i,
        Function.update (soloRow x j c) i (FinDist.pure a) = soloRow (soloRow x i a) j c := by
      intro a
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp [soloRow, Function.update_of_ne hj]
      · by_cases hki : k = i
        · subst hki
          simp [soloRow, Function.update_of_ne hkj]
        · simp [soloRow, Function.update_of_ne hkj, Function.update_of_ne hki]
    simpa only [hcomm] using hge

end TwoGuarantees

/-! ## 3. Safe-Play Monitoring and Alarm Theorem (Cardozo Lemma 4) -/

section Lemma4SafePlay

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Iterated expectation of `f` evaluated at `s + Y_1 + ... + Y_m` for `m` i.i.d. draws from `d`. -/
def iidExp {α : Type} [Fintype α] (d : FinDist α) (Y : α → ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => f s
  | m + 1, s => d.expect fun a => iidExp d Y f m (s + Y a)

lemma iidExp_le_iidExp {α : Type} [Fintype α] (d : FinDist α) (Y : α → ℝ)
    {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x) :
    ∀ (m : ℕ) (s : ℝ), iidExp d Y f m s ≤ iidExp d Y g m s
  | 0, s => hfg s
  | m + 1, s => FinDist.expect_mono _ fun a => iidExp_le_iidExp d Y hfg m (s + Y a)

lemma iidExp_const {α : Type} [Fintype α] (d : FinDist α) (Y : α → ℝ) (c : ℝ) :
    ∀ (m : ℕ) (s : ℝ), iidExp d Y (fun _ => c) m s = c
  | 0, _ => rfl
  | m + 1, s => by
    unfold iidExp
    rw [FinDist.expect_congr _ fun a => iidExp_const d Y c m (s + Y a), FinDist.expect_const]

lemma iidExp_add {α : Type} [Fintype α] (d : FinDist α) (Y : α → ℝ) (f g : ℝ → ℝ) :
    ∀ (m : ℕ) (s : ℝ), iidExp d Y (fun x => f x + g x) m s =
      iidExp d Y f m s + iidExp d Y g m s
  | 0, _ => rfl
  | m + 1, s => by
    unfold iidExp
    rw [FinDist.expect_congr _ fun a => iidExp_add d Y f g m (s + Y a), FinDist.expect_add]

lemma iidExp_mul_const {α : Type} [Fintype α] (d : FinDist α) (Y : α → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    ∀ (m : ℕ) (s : ℝ), iidExp d Y (fun x => c * f x) m s = c * iidExp d Y f m s
  | 0, _ => rfl
  | m + 1, s => by
    unfold iidExp
    rw [FinDist.expect_congr _ fun a => iidExp_mul_const d Y c f m (s + Y a),
      FinDist.expect_mul_const]

lemma iidExp_id_of_mean_zero {α : Type} [Fintype α] (d : FinDist α) {Y : α → ℝ}
    (h0 : d.expect Y = 0) :
    ∀ (m : ℕ) (s : ℝ), iidExp d Y (fun x => x) m s = s
  | 0, _ => rfl
  | m + 1, s => by
    unfold iidExp
    rw [FinDist.expect_congr _ fun a => iidExp_id_of_mean_zero d h0 m (s + Y a),
      FinDist.expect_add, FinDist.expect_const, h0, add_zero]

lemma iidExp_sq_le {α : Type} [Fintype α] (d : FinDist α) {Y : α → ℝ} {K : ℝ}
    (h0 : d.expect Y = 0) (hK : ∀ a, |Y a| ≤ K) :
    ∀ (m : ℕ) (s : ℝ), iidExp d Y (fun x => (x - s) ^ 2) m s ≤ K ^ 2 * (m : ℝ)
  | 0, s => by simp [iidExp]
  | m + 1, s => by
    unfold iidExp
    have hstep : ∀ a : α,
        iidExp d Y (fun x => (x - s) ^ 2) m (s + Y a) ≤ K ^ 2 * (m : ℝ) + (Y a) ^ 2 := by
      intro a
      have hexp : (fun x : ℝ => (x - s) ^ 2) =
          fun x => ((x - (s + Y a)) ^ 2 + (2 * Y a) * x) + ((Y a) ^ 2 - 2 * Y a * (s + Y a)) := by
        funext x; ring
      rw [hexp, iidExp_add, iidExp_add, iidExp_mul_const, iidExp_const,
        iidExp_id_of_mean_zero d h0]
      have hih := iidExp_sq_le d h0 hK m (s + Y a)
      linarith
    have hY2 : d.expect (fun a => (Y a) ^ 2) ≤ K ^ 2 := by
      refine d.expect_le_const fun a => ?_
      have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) (hK a)
      nlinarith [abs_le.mp (hK a), hK_nn]
    calc d.expect (fun a => iidExp d Y (fun x => (x - s) ^ 2) m (s + Y a))
        ≤ d.expect (fun a => K ^ 2 * (m : ℝ) + (Y a) ^ 2) := FinDist.expect_mono _ hstep
      _ = K ^ 2 * (m : ℝ) + d.expect (fun a => (Y a) ^ 2) := by
          rw [FinDist.expect_add, FinDist.expect_const]
      _ ≤ K ^ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith

/-- Elementary fourth-moment bound `E[S_m^4] ≤ 3 * K^4 * m^2` for centered `K`-bounded i.i.d.
increments. -/
lemma iidExp_pow4_le {α : Type} [Fintype α] (d : FinDist α) {Y : α → ℝ} {K : ℝ}
    (hK_nn : 0 ≤ K) (h0 : d.expect Y = 0) (hK : ∀ a, |Y a| ≤ K) :
    ∀ (m : ℕ) (s : ℝ), iidExp d Y (fun x => (x - s) ^ 4) m s ≤ 3 * K ^ 4 * (m : ℝ) ^ 2
  | 0, s => by simp [iidExp]
  | m + 1, s => by
    unfold iidExp
    have hstep : ∀ a : α,
        iidExp d Y (fun x => (x - s) ^ 4) m (s + Y a) =
          iidExp d Y (fun x => (x - (s + Y a)) ^ 4) m (s + Y a) +
          4 * Y a * iidExp d Y (fun x => (x - (s + Y a)) ^ 3) m (s + Y a) +
          6 * (Y a) ^ 2 * iidExp d Y (fun x => (x - (s + Y a)) ^ 2) m (s + Y a) +
          (Y a) ^ 4 := by
      intro a
      have hexp : (fun x : ℝ => (x - s) ^ 4) =
          fun x =>
            (((x - (s + Y a)) ^ 4 + (4 * Y a) * (x - (s + Y a)) ^ 3) +
              (6 * (Y a) ^ 2) * (x - (s + Y a)) ^ 2) +
            ((4 * (Y a) ^ 3) * x + ((Y a) ^ 4 - 4 * (Y a) ^ 3 * (s + Y a))) := by
        funext x; ring
      rw [hexp, iidExp_add, iidExp_add, iidExp_add, iidExp_add, iidExp_mul_const,
        iidExp_mul_const, iidExp_mul_const, iidExp_const, iidExp_id_of_mean_zero d h0]
      ring
    -- Shift invariance: `iidExp d Y (fun x => f (x - c)) k c` is independent of `c`.
    have hshift : ∀ (k : ℕ) (f : ℝ → ℝ) (c₁ c₂ : ℝ),
        iidExp d Y (fun x => f (x - c₁)) k c₁ = iidExp d Y (fun x => f (x - c₂)) k c₂ := by
      intro k
      induction k with
      | zero => intro f c₁ c₂; simp [iidExp]
      | succ k ih =>
        intro f c₁ c₂
        unfold iidExp
        refine FinDist.expect_congr _ fun a => ?_
        have h1 : (fun x => f (x - c₁)) = fun x => f ((x - (c₁ + Y a)) + Y a) := by
          funext x; congr 1; ring
        have h2 : (fun x => f (x - c₂)) = fun x => f ((x - (c₂ + Y a)) + Y a) := by
          funext x; congr 1; ring
        rw [h1, h2]
        exact ih (fun u => f (u + Y a)) (c₁ + Y a) (c₂ + Y a)
    let M4 : ℝ := iidExp d Y (fun x => (x - 0) ^ 4) m 0
    let M3 : ℝ := iidExp d Y (fun x => (x - 0) ^ 3) m 0
    let M2 : ℝ := iidExp d Y (fun x => (x - 0) ^ 2) m 0
    have hstep' : ∀ a : α,
        iidExp d Y (fun x => (x - s) ^ 4) m (s + Y a) =
          M4 + (4 * M3) * Y a + (6 * M2) * (Y a) ^ 2 + (Y a) ^ 4 := by
      intro a
      rw [hstep a, hshift m (fun u => u ^ 4) (s + Y a) 0,
        hshift m (fun u => u ^ 3) (s + Y a) 0,
        hshift m (fun u => u ^ 2) (s + Y a) 0]
      dsimp only [M4, M3, M2]
      ring
    rw [FinDist.expect_congr _ hstep', FinDist.expect_add, FinDist.expect_add, FinDist.expect_add,
      FinDist.expect_const, FinDist.expect_mul_const, FinDist.expect_mul_const, h0, mul_zero,
      add_zero]
    have hM4 : M4 ≤ 3 * K ^ 4 * (m : ℝ) ^ 2 := iidExp_pow4_le d hK_nn h0 hK m 0
    have hM2 : M2 ≤ K ^ 2 * (m : ℝ) := iidExp_sq_le d h0 hK m 0
    have hM2_nn : 0 ≤ M2 := by
      have : iidExp d Y (fun _ => (0 : ℝ)) m 0 ≤ M2 :=
        iidExp_le_iidExp d Y (fun x => sq_nonneg _) m 0
      rwa [iidExp_const] at this
    have hY2 : d.expect (fun a => (Y a) ^ 2) ≤ K ^ 2 :=
      d.expect_le_const fun a => by nlinarith [abs_le.mp (hK a), hK_nn]
    have hY2_nn : 0 ≤ d.expect (fun a => (Y a) ^ 2) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (d.nonneg a) (sq_nonneg _)
    have hY4 : d.expect (fun a => (Y a) ^ 4) ≤ K ^ 4 :=
      d.expect_le_const fun a => by
        have h2 : (Y a) ^ 2 ≤ K ^ 2 := by nlinarith [abs_le.mp (hK a), hK_nn]
        nlinarith [sq_nonneg (Y a), sq_nonneg K]
    have h6 : 6 * M2 * d.expect (fun a => (Y a) ^ 2) ≤ 6 * K ^ 4 * (m : ℝ) := by
      have := mul_le_mul hM2 hY2 hY2_nn (mul_nonneg (sq_nonneg K) (Nat.cast_nonneg m))
      nlinarith
    push_cast
    nlinarith [sq_nonneg (K ^ 2)]

/-- Markov bound on tail exceedance probability from the 4th moment:
`P(S_m > θ) ≤ 3 * K^4 * m^2 / θ^4` for `θ > 0`. -/
lemma iidExp_exceed_le {α : Type} [Fintype α] (d : FinDist α) {Y : α → ℝ} {K θ : ℝ}
    (hK_nn : 0 ≤ K) (hθ : 0 < θ) (h0 : d.expect Y = 0) (hK : ∀ a, |Y a| ≤ K) (m : ℕ) :
    iidExp d Y (fun x => if θ < x then 1 else 0) m 0 ≤ 3 * K ^ 4 * (m : ℝ) ^ 2 / θ ^ 4 := by
  have hpt : ∀ x : ℝ, (if θ < x then (1 : ℝ) else 0) ≤ (1 / θ ^ 4) * (x - 0) ^ 4 := by
    intro x
    split_ifs with hx
    · rw [sub_zero, one_div, inv_mul_eq_div, one_le_div (pow_pos hθ 4)]
      exact pow_le_pow_left₀ (le_of_lt hθ) (le_of_lt hx) 4
    · exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg (le_of_lt hθ) 4)) (by positivity)
  calc iidExp d Y (fun x => if θ < x then 1 else 0) m 0
      ≤ iidExp d Y (fun x => (1 / θ ^ 4) * (x - 0) ^ 4) m 0 := iidExp_le_iidExp d Y hpt m 0
    _ = (1 / θ ^ 4) * iidExp d Y (fun x => (x - 0) ^ 4) m 0 := iidExp_mul_const _ _ _ _ _ _
    _ ≤ (1 / θ ^ 4) * (3 * K ^ 4 * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (iidExp_pow4_le d hK_nn h0 hK m 0)
          (one_div_nonneg.mpr (pow_nonneg (le_of_lt hθ) 4))
    _ = 3 * K ^ 4 * (m : ℝ) ^ 2 / θ ^ 4 := by ring

/-- Elementary telescoping sum `∑ m ∈ Icc N n, 1 / (m : ℝ)^2 ≤ 1 / ((N : ℝ) - 1)` for `2 ≤ N`. -/
lemma sum_inv_sq_Icc_le {N n : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc N n, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((N : ℝ) - 1) := by
  induction n with
  | zero =>
    have hemp : Finset.Icc N 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact div_nonneg zero_le_one (le_of_lt hN1)
  | succ k ih =>
    by_cases hk : k + 1 < N
    · have hemp : Finset.Icc N (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact div_nonneg zero_le_one (le_of_lt hN1)
    · -- Prove stronger inductive claim `≤ 1 / (N - 1) - 1 / (k + 1)` directly via telescoping.
      have hstrong : ∀ r : ℕ, N ≤ r →
          ∑ m ∈ Finset.Icc N r, (1 : ℝ) / ((m : ℝ) ^ 2) ≤
            1 / ((N : ℝ) - 1) - 1 / (r : ℝ) := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base =>
          rw [Finset.Icc_self, Finset.sum_singleton]
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith
          have hsub : 1 / ((N : ℝ) - 1) - 1 / (N : ℝ) = 1 / (((N : ℝ) - 1) * (N : ℝ)) := by
            field_simp [ne_of_gt hNm1, ne_of_gt hNpos]; ring
          rw [hsub]
          refine div_le_div_of_nonneg_left zero_le_one (mul_pos hNm1 hNpos) ?_
          nlinarith
        | succ r hr ih' =>
          have hsplit : Finset.Icc N (r + 1) = insert (r + 1) (Finset.Icc N r) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : r + 1 ∉ Finset.Icc N r := by simp
          rw [hsplit, Finset.sum_insert hnotmem]
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have hr1pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
          have hstep : 1 / (((r + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
            have hsub : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
                1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
              push_cast
              field_simp [ne_of_gt hrpos, show (r : ℝ) + 1 ≠ 0 by linarith]
              ring
            rw [hsub]
            refine div_le_div_of_nonneg_left zero_le_one (mul_pos hrpos hr1pos) ?_
            push_cast
            nlinarith
          linarith
      have hge : N ≤ k + 1 := Nat.le_of_not_lt hk
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith [hstrong (k + 1) hge, div_pos zero_lt_one hpos]

/-- Running drift sum for player `j`'s live solo-mean increments `soloLiveMean - liveMean`
along history `h` at state `s₀`. -/
def monDriftSum (G : Game A) (s₀ : S) (x : MixedRow A s₀) (j : I) : History A → ℝ
  | [] => 0
  | ⟨s, a⟩ :: h' =>
    (if hs : s = s₀ then
      soloLiveMean G s₀ x j (hs ▸ a j) - liveMean G s₀ x j
    else 0) + monDriftSum G s₀ x j h'

@[simp]
lemma monDriftSum_nil (G : Game A) (s₀ : S) (x : MixedRow A s₀) (j : I) :
    monDriftSum G s₀ x j [] = 0 := rfl

@[simp]
lemma monDriftSum_cons_self (G : Game A) (s₀ : S) (x : MixedRow A s₀) (j : I)
    (a : JointAction A s₀) (h : History A) :
    monDriftSum G s₀ x j (⟨s₀, a⟩ :: h) =
      (soloLiveMean G s₀ x j (a j) - liveMean G s₀ x j) + monDriftSum G s₀ x j h := by
  simp [monDriftSum]

/-- Single-step alarm predicate for player `j` right after a new stage `(s, a)` is prepended
to history `h` (so the new prefix has length `h.length + 1`): triggers if `s = s₀` and either
`a j` is outside the support of `x j`, or `N ≤ h.length + 1` and the running drift exceeds
`α * (h.length + 1)`. -/
def stepTriggersAlarm (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (j : I) (hNew : History A) : Prop :=
  match hNew with
  | [] => False
  | ⟨s, a⟩ :: _ =>
    ∃ hs : s = s₀,
      (x j).pmf (hs ▸ a j) = 0 ∨
      (N ≤ hNew.length ∧ α * (hNew.length : ℝ) < monDriftSum G s₀ x j hNew)

/-- First alarm time and flagged player (if any) across all non-empty prefixes of history `h`
(restricting monitored players to `pred : I → Prop`), picking the earliest prefix length and
breaking simultaneous ties by `Fintype.equivFin I`. -/
def firstAlarm (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (pred : I → Prop) : History A → Option (ℕ × I)
  | [] => none
  | st :: h' =>
    match firstAlarm G s₀ x α N pred h' with
    | some al => some al
    | none => by
      classical
      let flagged : Finset I :=
        Finset.univ.filter fun j => pred j ∧ stepTriggersAlarm G s₀ x α N j (st :: h')
      exact if hne : flagged.Nonempty then
        some ((st :: h').length,
          (Finset.exists_min_image flagged (fun j => (Fintype.equivFin I j).val) hne).choose)
      else none

lemma firstAlarm_cons_of_some (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (pred : I → Prop) (st : Σ s, JointAction A s) (h : History A) {al : ℕ × I}
    (hal : firstAlarm G s₀ x α N pred h = some al) :
    firstAlarm G s₀ x α N pred (st :: h) = some al := by
  simp [firstAlarm, hal]

lemma firstAlarm_eq_none_iff_pred (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (pred : I → Prop) (st : Σ s, JointAction A s) (h : History A)
    (hprev : firstAlarm G s₀ x α N pred h = none) :
    firstAlarm G s₀ x α N pred (st :: h) = none ↔
      ∀ j : I, pred j → ¬ stepTriggersAlarm G s₀ x α N j (st :: h) := by
  classical
  simp only [firstAlarm, hprev]
  constructor
  · intro hnone j hjp htr
    have hne : (Finset.univ.filter fun k => pred k ∧
        stepTriggersAlarm G s₀ x α N k (st :: h)).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjp, htr⟩⟩
    simp [hne] at hnone
  · intro hall
    have hemp : ¬ (Finset.univ.filter fun k => pred k ∧
        stepTriggersAlarm G s₀ x α N k (st :: h)).Nonempty := by
      rintro ⟨j, hj⟩
      have hmem := (Finset.mem_filter.mp hj).2
      exact hall j hmem.1 hmem.2
    simp [hemp]

lemma firstAlarm_append_of_some (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (pred : I → Prop) {h₀ : History A} {al : ℕ × I}
    (hal : firstAlarm G s₀ x α N pred h₀ = some al) :
    ∀ h' : History A, firstAlarm G s₀ x α N pred (h' ++ h₀) = some al
  | [] => hal
  | st :: hs => by
    rw [List.cons_append]
    exact firstAlarm_cons_of_some _ _ _ _ _ _ st _ (firstAlarm_append_of_some _ _ _ _ _ _ hal hs)

/-- Monitoring behavioral profile: plays safe product `x` while `firstAlarm = none`, and switches
permanently to `shiftProfile m (pun j₀)` once `firstAlarm = some (m, j₀)`. -/
def monitoringProfile (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (pred : I → Prop) (pun : I → Profile A) : Profile A :=
  fun i h s =>
    match firstAlarm G s₀ x α N pred h with
    | none =>
      if hs : s = s₀ then hs ▸ x i
      else by classical exact FinDist.pure (Classical.arbitrary (A s i))
    | some (m, j₀) => shiftProfile m (pun j₀) i h s

/-- Once an alarm `some (m, j₀)` has fired at `h₀` (with `h₀.length = m`), `monitoringProfile`
agrees with `shiftProfile m (pun j₀)` on all future continuations `h' ++ h₀`. -/
lemma stage_update_monitoringProfile_of_alarm
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (pred : I → Prop) (pun : I → Profile A) (i j₀ : I) (τ : Strategy A i)
    {h₀ : History A} {m : ℕ}
    (hal : firstAlarm G s₀ x α N pred h₀ = some (m, j₀)) :
    ∀ (t : ℕ) (h' : History A) (s : S),
      G.stage (Function.update (monitoringProfile G s₀ x α N pred pun) i τ) i t (h' ++ h₀) s =
        G.stage (Function.update (shiftProfile m (pun j₀)) i τ) i t (h' ++ h₀) s := by
  intro t
  induction t with
  | zero =>
    intro h' s
    unfold Game.stage
    have hlaw :
        jointLaw (Function.update (monitoringProfile G s₀ x α N pred pun) i τ) (h' ++ h₀) s =
        jointLaw (Function.update (shiftProfile m (pun j₀)) i τ) (h' ++ h₀) s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, monitoringProfile,
          firstAlarm_append_of_some G s₀ x α N pred hal h']
    rw [hlaw]
  | succ k ih =>
    intro h' s
    rw [Game.stage_succ, Game.stage_succ]
    have hlaw :
        jointLaw (Function.update (monitoringProfile G s₀ x α N pred pun) i τ) (h' ++ h₀) s =
        jointLaw (Function.update (shiftProfile m (pun j₀)) i τ) (h' ++ h₀) s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, monitoringProfile,
          firstAlarm_append_of_some G s₀ x α N pred hal h']
    rw [hlaw]
    refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
    exact ih (⟨s, a⟩ :: h') s'

/-- At any unflagged history `h` (`firstAlarm = none`), `monitoringProfile` plays `x` at `s₀`. -/
lemma condJointLaw_update_monitoringProfile_none
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (α : ℝ) (N : ℕ)
    (pred : I → Prop) (pun : I → Profile A) (i : I) (τ : Strategy A i)
    {h : History A} (hnone : firstAlarm G s₀ x α N pred h = none) (a : A s₀ i) :
    Game.condJointLaw (Function.update (monitoringProfile G s₀ x α N pred pun) i τ) i h s₀ a =
      FinDist.productD (soloRow x i a) := by
  classical
  unfold Game.condJointLaw
  refine congrArg FinDist.productD ?_
  funext j
  by_cases hj : j = i
  · subst hj
    ext c
    simp [soloRow, Function.update_self]
  · simp [soloRow, Function.update_of_ne hj, monitoringProfile, hnone]

/-- Coupling lemma: for any player `i` and behavioral deviation `τ`, replacing full monitoring
(`pred = fun _ => True`) by player-`i`-only monitoring (`pred = fun j => j = i`) changes the
`k`-step cumulative payoff by at most `2 * B * k` times the union-bound tail exceedance
probability of opponents `j ≠ i`. -/
lemma abs_cumStage_mon_sub_supp_le
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (α : ℝ) (N : ℕ) (pun : I → Profile A) (i : I) (τ : Strategy A i) :
    ∀ (k : ℕ) (h : History A),
      firstAlarm G s₀ x α N (fun _ => True) h = none →
      |cumStage G (Function.update (monitoringProfile G s₀ x α N (fun _ => True) pun) i τ)
          i k h s₀ -
       cumStage G (Function.update (monitoringProfile G s₀ x α N (fun j => j = i) pun) i τ)
          i k h s₀| ≤
      2 * G.payoffBound * (k : ℝ) *
        ∑ j ∈ Finset.univ.erase i,
          ∑ m ∈ Finset.Icc (max N (h.length + 1)) (h.length + k),
            iidExp (x j) (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j)
              (fun s => if α * (m : ℝ) < s then 1 else 0) (m - h.length)
              (monDriftSum G s₀ x j h) := by
  classical
  let σAll := monitoringProfile G s₀ x α N (fun _ => True) pun
  let σOne := monitoringProfile G s₀ x α N (fun j => j = i) pun
  let Y : (j : I) → A s₀ j → ℝ := fun j a => soloLiveMean G s₀ x j a - liveMean G s₀ x j
  have hnone_sub : ∀ h : History A,
      firstAlarm G s₀ x α N (fun _ => True) h = none →
      firstAlarm G s₀ x α N (fun j => j = i) h = none := by
    intro h
    induction h with
    | nil => intro _; rfl
    | cons st h' ih =>
      intro hnone
      have hprev : firstAlarm G s₀ x α N (fun _ => True) h' = none := by
        cases hfa : firstAlarm G s₀ x α N (fun _ => True) h' with
        | none => rfl
        | some al => simp [firstAlarm, hfa] at hnone
      have hprev1 := ih hprev
      rw [firstAlarm_eq_none_iff_pred _ _ _ _ _ _ _ _ hprev] at hnone
      rw [firstAlarm_eq_none_iff_pred _ _ _ _ _ _ _ _ hprev1]
      intro j _
      exact hnone j trivial
  intro k
  induction k with
  | zero =>
    intro h _
    simp [cumStage]
  | succ k ih =>
    intro h hnoneAll
    have hnoneOne := hnone_sub h hnoneAll
    rw [cumStage_succ_live hAbs, cumStage_succ_live hAbs,
      Game.jointLaw_update_expect_eq_cond, Game.jointLaw_update_expect_eq_cond]
    have hcond_eq : ∀ a : A s₀ i,
        Game.condJointLaw (Function.update σAll i τ) i h s₀ a =
          FinDist.productD (soloRow x i a) ∧
        Game.condJointLaw (Function.update σOne i τ) i h s₀ a =
          FinDist.productD (soloRow x i a) := fun a =>
      ⟨condJointLaw_update_monitoringProfile_none G s₀ x α N _ pun i τ hnoneAll a,
       condJointLaw_update_monitoringProfile_none G s₀ x α N _ pun i τ hnoneOne a⟩
    have hsub_outer :
        (τ h s₀).expect (fun a => (Game.condJointLaw (Function.update σAll i τ) i h s₀ a).expect
          fun c => (G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
            stayProb G s₀ c * cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀) -
        (τ h s₀).expect (fun a => (Game.condJointLaw (Function.update σOne i τ) i h s₀ a).expect
          fun c => (G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
            stayProb G s₀ c * cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀) =
        (τ h s₀).expect fun a =>
          (FinDist.productD (soloRow x i a)).expect fun c =>
            stayProb G s₀ c *
              (cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
               cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀) := by
      have hsub1 : ∀ {α : Type} [Fintype α] (d : FinDist α) (f g : α → ℝ),
          d.expect f - d.expect g = d.expect (fun u => f u - g u) := by
        intro α _ d f g
        unfold FinDist.expect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hsub1]
      refine FinDist.expect_congr _ fun a => ?_
      rw [(hcond_eq a).1, (hcond_eq a).2, hsub1]
      refine FinDist.expect_congr _ fun c => by ring
    rw [hsub_outer]
    refine (τ h s₀).abs_expect_le fun a => ?_
    -- Bound inner expectation over `c ~ soloRow x i a`.
    have hinner_pt : ∀ c : JointAction A s₀,
        (FinDist.productD (soloRow x i a)).pmf c *
          |stayProb G s₀ c *
            (cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
             cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀)| ≤
        (FinDist.productD (soloRow x i a)).pmf c *
          (2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.univ.erase i,
              ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
               ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                 iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                   (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)))) := by
      intro c
      by_cases hpmf0 : (FinDist.productD (soloRow x i a)).pmf c = 0
      · rw [hpmf0, zero_mul, zero_mul]
      have hpmf_pos : 0 < (FinDist.productD (soloRow x i a)).pmf c :=
        lt_of_le_of_ne ((FinDist.productD (soloRow x i a)).nonneg c) (Ne.symm hpmf0)
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpmf_pos)
      have hsupp_opp : ∀ j : I, j ≠ i → 0 < (x j).pmf (c j) := by
        intro j hji
        by_contra hle
        have h0 : (x j).pmf (c j) = 0 := le_antisymm (not_lt.mp hle) ((x j).nonneg (c j))
        have hp0 : (FinDist.productD (soloRow x i a)).pmf c = 0 := by
          unfold FinDist.productD
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp [soloRow, Function.update_of_ne hji, h0]
        exact hpmf0 hp0
      have htail_nn : ∀ j : I, 0 ≤ ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
          iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
            (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)) := by
        intro j
        refine Finset.sum_nonneg fun m _ => ?_
        have h0 := iidExp_le_iidExp (x j) (Y j) (f := fun _ => (0 : ℝ))
          (g := fun s => if α * (m : ℝ) < s then 1 else 0)
          (fun s => by split_ifs <;> norm_num) (m - (h.length + 1))
          (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))
        rwa [iidExp_const] at h0
      by_cases hopp : ∃ j ∈ Finset.univ.erase i,
          stepTriggersAlarm G s₀ x α N j (⟨s₀, c⟩ :: h)
      · obtain ⟨j₀, hj₀, htrig⟩ := hopp
        have hj₀_ne : j₀ ≠ i := Finset.ne_of_mem_erase hj₀
        rcases htrig with ⟨_, hsup0 | hdrift⟩
        · exfalso; linarith [hsupp_opp j₀ hj₀_ne]
        · have hdiff_le : |cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
              cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀| ≤
              2 * G.payoffBound * (k : ℝ) := by
            have h1 := abs_cumStage_le G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀
            have h2 := abs_cumStage_le G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀
            calc |cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
                    cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀|
                ≤ |cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀| +
                    |cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀| := abs_sub _ _
              _ ≤ (k : ℝ) * G.payoffBound + (k : ℝ) * G.payoffBound := add_le_add h1 h2
              _ = 2 * G.payoffBound * (k : ℝ) := by ring
          have h1_le_sum : (1 : ℝ) ≤ ∑ j ∈ Finset.univ.erase i,
              ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
               ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                 iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                   (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) := by
            have hterm_ge : (1 : ℝ) ≤
                (if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j₀ (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
                ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                  iidExp (x j₀) (Y j₀) (fun s => if α * (m : ℝ) < s then 1 else 0)
                    (m - (h.length + 1)) (monDriftSum G s₀ x j₀ (⟨s₀, c⟩ :: h)) := by
              split_ifs with hif
              · linarith [htail_nn j₀]
              · exact absurd (by simpa only [List.length_cons] using hdrift) hif
            refine le_trans hterm_ge (Finset.single_le_sum
              (f := fun j =>
                (if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
                ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                  iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                    (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)))
              (fun j _ => add_nonneg (by split_ifs <;> norm_num) (htail_nn j)) hj₀)
          rw [abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ c)]
          have hst1 : stayProb G s₀ c ≤ 1 := stayProb_le_one G s₀ c
          have hBnn : 0 ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) := by
            positivity [G.payoffBound_nonneg]
          have hk_le : 2 * G.payoffBound * (k : ℝ) ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith [G.payoffBound_nonneg]
          calc stayProb G s₀ c *
                |cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
                 cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀|
              ≤ 1 * (2 * G.payoffBound * (k : ℝ)) :=
                mul_le_mul hst1 hdiff_le (abs_nonneg _) zero_le_one
            _ ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) * 1 := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_left h1_le_sum hBnn
      · -- No opponent `j ≠ i` triggered at `⟨s₀, c⟩ :: h`.
        push Not at hopp
        by_cases hi_trig : stepTriggersAlarm G s₀ x α N i (⟨s₀, c⟩ :: h)
        · -- Only player `i` triggered: both `σAll` and `σOne` switch to `pun i`.
          have hflAll : (Finset.univ.filter fun j => True ∧
              stepTriggersAlarm G s₀ x α N j (⟨s₀, c⟩ :: h)) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hj
              by_contra hji
              exact hopp j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj
            · intro hji; subst hji; exact hi_trig
          have hflOne : (Finset.univ.filter fun j => j = i ∧
              stepTriggersAlarm G s₀ x α N j (⟨s₀, c⟩ :: h)) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hi_trig⟩⟩
          have halAll : firstAlarm G s₀ x α N (fun _ => True) (⟨s₀, c⟩ :: h) =
              some (h.length + 1, i) := by
            simp only [firstAlarm, hnoneAll, hflAll, Finset.singleton_nonempty, ↓reduceDIte,
              List.length_cons]
            congr 2
            have hmem := (Finset.exists_min_image ({i} : Finset I)
              (fun j => (Fintype.equivFin I j).val) (Finset.singleton_nonempty i)).choose_spec.1
            exact Finset.mem_singleton.mp hmem
          have halOne : firstAlarm G s₀ x α N (fun j => j = i) (⟨s₀, c⟩ :: h) =
              some (h.length + 1, i) := by
            simp only [firstAlarm, hnoneOne, hflOne, Finset.singleton_nonempty, ↓reduceDIte,
              List.length_cons]
            congr 2
            have hmem := (Finset.exists_min_image ({i} : Finset I)
              (fun j => (Fintype.equivFin I j).val) (Finset.singleton_nonempty i)).choose_spec.1
            exact Finset.mem_singleton.mp hmem
          have hcum_eq :
              cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ =
              cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀ := by
            unfold cumStage
            refine Finset.sum_congr rfl fun t _ => ?_
            have h1 := stage_update_monitoringProfile_of_alarm G s₀ x α N (fun _ => True) pun i i
              τ halAll t [] s₀
            have h2 := stage_update_monitoringProfile_of_alarm G s₀ x α N (fun j => j = i) pun i i
              τ halOne t [] s₀
            simpa [σAll, σOne] using h1.trans h2.symm
          rw [hcum_eq, sub_self, mul_zero, abs_zero]
          refine mul_nonneg (by positivity [G.payoffBound_nonneg])
            (Finset.sum_nonneg fun j _ => add_nonneg (by split_ifs <;> norm_num) (htail_nn j))
        · -- Nobody triggered: apply IH at `⟨s₀, c⟩ :: h`!
          have hnone_next : firstAlarm G s₀ x α N (fun _ => True) (⟨s₀, c⟩ :: h) = none := by
            rw [firstAlarm_eq_none_iff_pred _ _ _ _ _ _ _ _ hnoneAll]
            intro j _
            by_cases hji : j = i
            · subst hji; exact hi_trig
            · exact hopp j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have hih := ih (⟨s₀, c⟩ :: h) hnone_next
          simp only [List.length_cons] at hih
          rw [abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ c)]
          have hst1 : stayProb G s₀ c ≤ 1 := stayProb_le_one G s₀ c
          have hB_le : 2 * G.payoffBound * (k : ℝ) ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith [G.payoffBound_nonneg]
          have hsum_le :
              ∑ j ∈ Finset.univ.erase i,
                ∑ m ∈ Finset.Icc (max N (h.length + 1 + 1)) (h.length + 1 + k),
                  iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                    (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)) ≤
              ∑ j ∈ Finset.univ.erase i,
                ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                      monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
                 ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                   iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                     (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h0 : (0 : ℝ) ≤ if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then 1 else 0 := by split_ifs <;> norm_num
            have hidx : h.length + 1 + 1 = h.length + 2 := by omega
            rw [hidx]
            linarith
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i,
              ∑ m ∈ Finset.Icc (max N (h.length + 1 + 1)) (h.length + 1 + k),
                iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                  (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)) := by
            refine Finset.sum_nonneg fun j _ => by
              have hidx : h.length + 1 + 1 = h.length + 2 := by omega
              rw [hidx]; exact htail_nn j
          calc stayProb G s₀ c *
                |cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
                 cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀|
              ≤ 1 * (2 * G.payoffBound * (k : ℝ) *
                  ∑ j ∈ Finset.univ.erase i,
                    ∑ m ∈ Finset.Icc (max N (h.length + 1 + 1)) (h.length + 1 + k),
                      iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                        (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) :=
                mul_le_mul hst1 hih (abs_nonneg _) zero_le_one
            _ ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) * _ := by
                rw [one_mul]
                exact mul_le_mul hB_le hsum_le hsum_nn (by positivity [G.payoffBound_nonneg])
    -- Sum `hinner_pt` over `c` and integrate out `c j ~ x j` for each `j ≠ i`.
    have htri : |(FinDist.productD (soloRow x i a)).expect fun c =>
          stayProb G s₀ c *
            (cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
             cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀)| ≤
        ∑ c : JointAction A s₀,
          (FinDist.productD (soloRow x i a)).pmf c *
            |stayProb G s₀ c *
              (cumStage G (Function.update σAll i τ) i k (⟨s₀, c⟩ :: h) s₀ -
               cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀)| := by
      unfold FinDist.expect
      calc |∑ c, (FinDist.productD (soloRow x i a)).pmf c * _|
          ≤ ∑ c, |(FinDist.productD (soloRow x i a)).pmf c * _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun c _ => by
            rw [abs_mul, abs_of_nonneg ((FinDist.productD (soloRow x i a)).nonneg c)]
    refine le_trans htri (le_trans (Finset.sum_le_sum fun c _ => hinner_pt c) ?_)
    -- Collapse expectation over `c ~ soloRow x i a` into `iidExp` on `x j`!
    have hmarg : ∀ (j : I) (hji : j ≠ i) (g : A s₀ j → ℝ),
        (FinDist.productD (soloRow x i a)).expect (fun c => g (c j)) = (x j).expect g := by
      intro j hji g
      have hdis := FinDist.expect_productD_update (soloRow x i a) j (x j) (fun c => g (c j))
      have hself : Function.update (soloRow x i a) j (x j) = soloRow x i a := by
        funext l
        by_cases hlj : l = j
        · subst hlj; simp [soloRow, Function.update_of_ne hji]
        · simp [Function.update_of_ne hlj]
      rw [hself] at hdis
      rw [hdis]
      refine FinDist.expect_congr _ fun aj => ?_
      have hconst : ∀ c : JointAction A s₀,
          (FinDist.productD (Function.update (soloRow x i a) j (FinDist.pure aj))).pmf c *
            g (c j) =
          (FinDist.productD (Function.update (soloRow x i a) j (FinDist.pure aj))).pmf c *
            g aj := by
        intro c
        by_cases hcj : c j = aj
        · rw [hcj]
        · have hp0 : (FinDist.productD (Function.update (soloRow x i a) j
              (FinDist.pure aj))).pmf c = 0 := by
            unfold FinDist.productD
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp [Function.update_self, FinDist.pure, Ne.symm hcj]
          rw [hp0, zero_mul, zero_mul]
      unfold FinDist.expect
      rw [Finset.sum_congr rfl fun c _ => hconst c, ← Finset.sum_mul,
        (FinDist.productD _).sum_one, one_mul]
    have hrhs_eq :
        (FinDist.productD (soloRow x i a)).expect (fun c =>
          2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.univ.erase i,
              ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
               ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                 iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                   (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)))) =
        2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.univ.erase i,
            ∑ m ∈ Finset.Icc (max N (h.length + 1)) (h.length + (k + 1)),
              iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                (m - h.length) (monDriftSum G s₀ x j h) := by
      rw [FinDist.expect_mul_const]
      congr 1
      have hsum_exp : ∀ (S : Finset I) (F : I → JointAction A s₀ → ℝ),
          (FinDist.productD (soloRow x i a)).expect (fun c => ∑ j ∈ S, F j c) =
            ∑ j ∈ S, (FinDist.productD (soloRow x i a)).expect (F j) := by
        intro S F
        unfold FinDist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hsum_exp]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [FinDist.expect_add]
      have hfirst :
          (FinDist.productD (soloRow x i a)).expect (fun c =>
            if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) =
          if N ≤ h.length + 1 then
            iidExp (x j) (Y j) (fun s => if α * ((h.length + 1 : ℕ) : ℝ) < s then 1 else 0)
              1 (monDriftSum G s₀ x j h)
          else 0 := by
        by_cases hNle : N ≤ h.length + 1
        · simp only [hNle, true_and, ↓reduceIte]
          have hfn : (fun c : JointAction A s₀ =>
              if α * ((h.length + 1 : ℕ) : ℝ) < monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)
              then (1 : ℝ) else 0) =
              fun c => (fun aj => if α * ((h.length + 1 : ℕ) : ℝ) <
                monDriftSum G s₀ x j h + Y j aj then 1 else 0) (c j) := by
            funext c
            simp only [monDriftSum_cons_self, Y, add_comm]
          rw [hfn, hmarg j hji (fun aj =>
            if α * ((h.length + 1 : ℕ) : ℝ) < monDriftSum G s₀ x j h + Y j aj then 1 else 0)]
          rfl
        · simp [hNle, FinDist.expect_const]
      have hrest :
          (FinDist.productD (soloRow x i a)).expect (fun c =>
            ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
              iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) =
          ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
            iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
              (m - h.length) (monDriftSum G s₀ x j h) := by
        unfold FinDist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm2 : h.length + 2 ≤ m := le_trans (le_max_right _ _) (Finset.mem_Icc.mp hm).1
        have hfn : (fun c : JointAction A s₀ =>
            iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
              (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) =
            fun c => (fun aj =>
              iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                (m - (h.length + 1)) (monDriftSum G s₀ x j h + Y j aj)) (c j) := by
          funext c
          simp only [monDriftSum_cons_self, Y, add_comm]
        change (FinDist.productD (soloRow x i a)).expect _ = _
        rw [hfn, hmarg j hji (fun aj =>
          iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
            (m - (h.length + 1)) (monDriftSum G s₀ x j h + Y j aj))]
        have hsub_eq : m - h.length = (m - (h.length + 1)) + 1 := by omega
        rw [hsub_eq]
        rfl
      rw [hfirst, hrest]
      have hend : h.length + 1 + k = h.length + (k + 1) := by omega
      rw [hend]
      by_cases hNle : N ≤ h.length + 1
      · simp only [hNle, ↓reduceIte]
        have hmax1 : max N (h.length + 1) = h.length + 1 := max_eq_right hNle
        have hmax2 : max N (h.length + 2) = h.length + 2 := max_eq_right (by omega)
        rw [hmax1, hmax2]
        have hsplit : Finset.Icc (h.length + 1) (h.length + (k + 1)) =
            insert (h.length + 1) (Finset.Icc (h.length + 2) (h.length + (k + 1))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : h.length + 1 ∉ Finset.Icc (h.length + 2) (h.length + (k + 1)) := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hsub1 : h.length + 1 - h.length = 1 := by omega
        rw [hsub1]
      · simp only [hNle, ↓reduceIte, zero_add]
        have hmax1 : max N (h.length + 1) = N := max_eq_left (by omega)
        have hmax2 : max N (h.length + 2) = N := max_eq_left (by omega)
        rw [hmax1, hmax2]
    exact le_of_eq hrhs_eq

/-- Compliance coupling: under compliance (`σAll` vs `stationaryProfile s₀ x`), the `k`-step
cumulative payoff differs by at most `2 * B * k` times the union-bound tail exceedance
probability across all players `j : I`. -/
lemma abs_cumStage_mon_sub_stat_le
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (α : ℝ) (N : ℕ) (pun : I → Profile A) (i : I) :
    ∀ (k : ℕ) (h : History A),
      firstAlarm G s₀ x α N (fun _ => True) h = none →
      |cumStage G (monitoringProfile G s₀ x α N (fun _ => True) pun) i k h s₀ -
       cumStage G (stationaryProfile s₀ x) i k h s₀| ≤
      2 * G.payoffBound * (k : ℝ) *
        ∑ j : I,
          ∑ m ∈ Finset.Icc (max N (h.length + 1)) (h.length + k),
            iidExp (x j) (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j)
              (fun s => if α * (m : ℝ) < s then 1 else 0) (m - h.length)
              (monDriftSum G s₀ x j h) := by
  classical
  let σAll := monitoringProfile G s₀ x α N (fun _ => True) pun
  let σStat := stationaryProfile s₀ x
  let Y : (j : I) → A s₀ j → ℝ := fun j a => soloLiveMean G s₀ x j a - liveMean G s₀ x j
  intro k
  induction k with
  | zero =>
    intro h _
    simp [cumStage]
  | succ k ih =>
    intro h hnoneAll
    rw [cumStage_succ_live hAbs, cumStage_succ_live hAbs]
    have hlawAll : jointLaw σAll h s₀ = FinDist.productD x := by
      unfold jointLaw
      refine congrArg FinDist.productD ?_
      funext j; simp [σAll, monitoringProfile, hnoneAll]
    have hlawStat : jointLaw σStat h s₀ = FinDist.productD x :=
      jointLaw_stationaryProfile_live s₀ x h
    rw [hlawAll, hlawStat]
    have hsub_eq :
        (FinDist.productD x).expect (fun c =>
          (G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
            stayProb G s₀ c * cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀) -
        (FinDist.productD x).expect (fun c =>
          (G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
            stayProb G s₀ c * cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀) =
        (FinDist.productD x).expect fun c =>
          stayProb G s₀ c *
            (cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ - cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀) := by
      unfold FinDist.expect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsub_eq]
    have hinner_pt : ∀ c : JointAction A s₀,
        (FinDist.productD x).pmf c *
          |stayProb G s₀ c *
            (cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ - cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀)| ≤
        (FinDist.productD x).pmf c *
          (2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) *
            ∑ j : I,
              ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
               ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                 iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                   (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)))) := by
      intro c
      by_cases hpmf0 : (FinDist.productD x).pmf c = 0
      · rw [hpmf0, zero_mul, zero_mul]
      have hpmf_pos : 0 < (FinDist.productD x).pmf c :=
        lt_of_le_of_ne ((FinDist.productD x).nonneg c) (Ne.symm hpmf0)
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpmf_pos)
      have hsupp : ∀ j : I, 0 < (x j).pmf (c j) := by
        intro j
        by_contra hle
        have h0 : (x j).pmf (c j) = 0 := le_antisymm (not_lt.mp hle) ((x j).nonneg (c j))
        have hp0 : (FinDist.productD x).pmf c = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) h0
        exact hpmf0 hp0
      have htail_nn : ∀ j : I, 0 ≤ ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
          iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
            (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)) := by
        intro j
        refine Finset.sum_nonneg fun m _ => ?_
        have h0 := iidExp_le_iidExp (x j) (Y j) (f := fun _ => (0 : ℝ))
          (g := fun s => if α * (m : ℝ) < s then 1 else 0)
          (fun s => by split_ifs <;> norm_num) (m - (h.length + 1))
          (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))
        rwa [iidExp_const] at h0
      by_cases htrig_any : ∃ j : I, stepTriggersAlarm G s₀ x α N j (⟨s₀, c⟩ :: h)
      · obtain ⟨j₀, htrig⟩ := htrig_any
        rcases htrig with ⟨_, hsup0 | hdrift⟩
        · exfalso; linarith [hsupp j₀]
        · have hdiff_le : |cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ -
              cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀| ≤ 2 * G.payoffBound * (k : ℝ) := by
            have h1 := abs_cumStage_le G σAll i k (⟨s₀, c⟩ :: h) s₀
            have h2 := abs_cumStage_le G σStat i k (⟨s₀, c⟩ :: h) s₀
            calc |cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ - cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀|
                ≤ |cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀| +
                    |cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀| := abs_sub _ _
              _ ≤ (k : ℝ) * G.payoffBound + (k : ℝ) * G.payoffBound := add_le_add h1 h2
              _ = 2 * G.payoffBound * (k : ℝ) := by ring
          have h1_le_sum : (1 : ℝ) ≤ ∑ j : I,
              ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
               ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                 iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                   (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) := by
            have hterm_ge : (1 : ℝ) ≤
                (if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j₀ (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
                ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                  iidExp (x j₀) (Y j₀) (fun s => if α * (m : ℝ) < s then 1 else 0)
                    (m - (h.length + 1)) (monDriftSum G s₀ x j₀ (⟨s₀, c⟩ :: h)) := by
              split_ifs with hif
              · linarith [htail_nn j₀]
              · exact absurd (by simpa only [List.length_cons] using hdrift) hif
            refine le_trans hterm_ge (Finset.single_le_sum
              (f := fun j =>
                (if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
                ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                  iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                    (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)))
              (fun j _ => add_nonneg (by split_ifs <;> norm_num) (htail_nn j))
              (Finset.mem_univ j₀))
          rw [abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ c)]
          have hst1 : stayProb G s₀ c ≤ 1 := stayProb_le_one G s₀ c
          have hBnn : 0 ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) := by
            positivity [G.payoffBound_nonneg]
          have hk_le : 2 * G.payoffBound * (k : ℝ) ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith [G.payoffBound_nonneg]
          calc stayProb G s₀ c *
                |cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ - cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀|
              ≤ 1 * (2 * G.payoffBound * (k : ℝ)) :=
                mul_le_mul hst1 hdiff_le (abs_nonneg _) zero_le_one
            _ ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) * 1 := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_left h1_le_sum hBnn
      · push Not at htrig_any
        have hnone_next : firstAlarm G s₀ x α N (fun _ => True) (⟨s₀, c⟩ :: h) = none := by
          rw [firstAlarm_eq_none_iff_pred _ _ _ _ _ _ _ _ hnoneAll]
          intro j _; exact htrig_any j
        have hih := ih (⟨s₀, c⟩ :: h) hnone_next
        simp only [List.length_cons] at hih
        rw [abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ c)]
        have hst1 : stayProb G s₀ c ≤ 1 := stayProb_le_one G s₀ c
        have hB_le : 2 * G.payoffBound * (k : ℝ) ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith [G.payoffBound_nonneg]
        have hsum_le :
            ∑ j : I,
              ∑ m ∈ Finset.Icc (max N (h.length + 1 + 1)) (h.length + 1 + k),
                iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                  (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)) ≤
            ∑ j : I,
              ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
               ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                 iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                   (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h0 : (0 : ℝ) ≤ if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
              monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then 1 else 0 := by split_ifs <;> norm_num
          have hidx : h.length + 1 + 1 = h.length + 2 := by omega
          rw [hidx]; linarith
        have hsum_nn : 0 ≤ ∑ j : I,
            ∑ m ∈ Finset.Icc (max N (h.length + 1 + 1)) (h.length + 1 + k),
              iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)) := by
          refine Finset.sum_nonneg fun j _ => by
            have hidx : h.length + 1 + 1 = h.length + 2 := by omega
            rw [hidx]; exact htail_nn j
        calc stayProb G s₀ c *
              |cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ - cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀|
            ≤ 1 * (2 * G.payoffBound * (k : ℝ) *
                ∑ j : I,
                  ∑ m ∈ Finset.Icc (max N (h.length + 1 + 1)) (h.length + 1 + k),
                    iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                      (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) :=
              mul_le_mul hst1 hih (abs_nonneg _) zero_le_one
          _ ≤ 2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) * _ := by
              rw [one_mul]
              exact mul_le_mul hB_le hsum_le hsum_nn (by positivity [G.payoffBound_nonneg])
    have htri : |(FinDist.productD x).expect fun c =>
          stayProb G s₀ c *
            (cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ - cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀)| ≤
        ∑ c : JointAction A s₀,
          (FinDist.productD x).pmf c *
            |stayProb G s₀ c *
              (cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ -
               cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀)| := by
      unfold FinDist.expect
      calc |∑ c, (FinDist.productD x).pmf c * _|
          ≤ ∑ c, |(FinDist.productD x).pmf c * _| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun c _ => by
            rw [abs_mul, abs_of_nonneg ((FinDist.productD x).nonneg c)]
    refine le_trans htri (le_trans (Finset.sum_le_sum fun c _ => hinner_pt c) ?_)
    have hmarg : ∀ (j : I) (g : A s₀ j → ℝ),
        (FinDist.productD x).expect (fun c => g (c j)) = (x j).expect g := by
      intro j g
      have hdis := FinDist.expect_productD_update x j (x j) (fun c => g (c j))
      rw [Function.update_eq_self] at hdis
      rw [hdis]
      refine FinDist.expect_congr _ fun aj => ?_
      have hconst : ∀ c : JointAction A s₀,
          (FinDist.productD (Function.update x j (FinDist.pure aj))).pmf c * g (c j) =
          (FinDist.productD (Function.update x j (FinDist.pure aj))).pmf c * g aj := by
        intro c
        by_cases hcj : c j = aj
        · rw [hcj]
        · have hp0 : (FinDist.productD (Function.update x j (FinDist.pure aj))).pmf c = 0 := by
            unfold FinDist.productD
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp [Function.update_self, FinDist.pure, Ne.symm hcj]
          rw [hp0, zero_mul, zero_mul]
      unfold FinDist.expect
      rw [Finset.sum_congr rfl fun c _ => hconst c, ← Finset.sum_mul,
        (FinDist.productD _).sum_one, one_mul]
    have hrhs_eq :
        (FinDist.productD x).expect (fun c =>
          2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) *
            ∑ j : I,
              ((if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                    monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) +
               ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
                 iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                   (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)))) =
        2 * G.payoffBound * ((k + 1 : ℕ) : ℝ) *
          ∑ j : I,
            ∑ m ∈ Finset.Icc (max N (h.length + 1)) (h.length + (k + 1)),
              iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                (m - h.length) (monDriftSum G s₀ x j h) := by
      rw [FinDist.expect_mul_const]
      congr 1
      have hsum_exp : ∀ (F : I → JointAction A s₀ → ℝ),
          (FinDist.productD x).expect (fun c => ∑ j : I, F j c) =
            ∑ j : I, (FinDist.productD x).expect (F j) := by
        intro F
        unfold FinDist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hsum_exp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [FinDist.expect_add]
      have hfirst :
          (FinDist.productD x).expect (fun c =>
            if N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                monDriftSum G s₀ x j (⟨s₀, c⟩ :: h) then (1 : ℝ) else 0) =
          if N ≤ h.length + 1 then
            iidExp (x j) (Y j) (fun s => if α * ((h.length + 1 : ℕ) : ℝ) < s then 1 else 0)
              1 (monDriftSum G s₀ x j h)
          else 0 := by
        by_cases hNle : N ≤ h.length + 1
        · simp only [hNle, true_and, ↓reduceIte]
          have hfn : (fun c : JointAction A s₀ =>
              if α * ((h.length + 1 : ℕ) : ℝ) < monDriftSum G s₀ x j (⟨s₀, c⟩ :: h)
              then (1 : ℝ) else 0) =
              fun c => (fun aj => if α * ((h.length + 1 : ℕ) : ℝ) <
                monDriftSum G s₀ x j h + Y j aj then 1 else 0) (c j) := by
            funext c
            simp only [monDriftSum_cons_self, Y, add_comm]
          rw [hfn, hmarg j (fun aj =>
            if α * ((h.length + 1 : ℕ) : ℝ) < monDriftSum G s₀ x j h + Y j aj then 1 else 0)]
          rfl
        · simp [hNle, FinDist.expect_const]
      have hrest :
          (FinDist.productD x).expect (fun c =>
            ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
              iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) =
          ∑ m ∈ Finset.Icc (max N (h.length + 2)) (h.length + 1 + k),
            iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
              (m - h.length) (monDriftSum G s₀ x j h) := by
        unfold FinDist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm2 : h.length + 2 ≤ m := le_trans (le_max_right _ _) (Finset.mem_Icc.mp hm).1
        have hfn : (fun c : JointAction A s₀ =>
            iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
              (m - (h.length + 1)) (monDriftSum G s₀ x j (⟨s₀, c⟩ :: h))) =
            fun c => (fun aj =>
              iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
                (m - (h.length + 1)) (monDriftSum G s₀ x j h + Y j aj)) (c j) := by
          funext c
          simp only [monDriftSum_cons_self, Y, add_comm]
        change (FinDist.productD x).expect _ = _
        rw [hfn, hmarg j (fun aj =>
          iidExp (x j) (Y j) (fun s => if α * (m : ℝ) < s then 1 else 0)
            (m - (h.length + 1)) (monDriftSum G s₀ x j h + Y j aj))]
        have hsub_eq : m - h.length = (m - (h.length + 1)) + 1 := by omega
        rw [hsub_eq]
        rfl
      rw [hfirst, hrest]
      have hend : h.length + 1 + k = h.length + (k + 1) := by omega
      rw [hend]
      by_cases hNle : N ≤ h.length + 1
      · simp only [hNle, ↓reduceIte]
        have hmax1 : max N (h.length + 1) = h.length + 1 := max_eq_right hNle
        have hmax2 : max N (h.length + 2) = h.length + 2 := max_eq_right (by omega)
        rw [hmax1, hmax2]
        have hsplit : Finset.Icc (h.length + 1) (h.length + (k + 1)) =
            insert (h.length + 1) (Finset.Icc (h.length + 2) (h.length + (k + 1))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : h.length + 1 ∉ Finset.Icc (h.length + 2) (h.length + (k + 1)) := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hsub1 : h.length + 1 - h.length = 1 := by omega
        rw [hsub1]
      · simp only [hNle, ↓reduceIte, zero_add]
        have hmax1 : max N (h.length + 1) = N := max_eq_left (by omega)
        have hmax2 : max N (h.length + 2) = N := max_eq_left (by omega)
        rw [hmax1, hmax2]
    exact le_of_eq hrhs_eq

/-- Single-player suppressed-alarm deviation bound: under `monitoringProfile` with only player `i`
monitored, every unilateral deviation `τ` starting from an unflagged live history `h` satisfies
`cumStage ≤ k * (gBar + η + α) + (2 * B * N + α * h.length - monDriftSum h) + 2 * B + C`. -/
lemma cumStage_supp_update_le
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {x : MixedRow A s₀} (hSafe : IsSafeProduct G s₀ x)
    {i : I} {ℓi η α C : ℝ} (hη : 0 < η) (hα : 0 < α) (hC : 0 ≤ C)
    (hRec : bestSoloReceiptLe G s₀ x i ℓi) (hMean : ℓi ≤ liveMean G s₀ x i)
    (N : ℕ) (pun : I → Profile A)
    (hPun : ∀ (τ' : Strategy A i) (m : ℕ),
      centeredCum G (Function.update (pun i) i τ') i (ℓi + η) m [] s₀ ≤ C)
    (τ : Strategy A i) :
    ∀ (k : ℕ) (h : History A),
      firstAlarm G s₀ x α N (fun j => j = i) h = none →
      monDriftSum G s₀ x i h ≤ 2 * G.payoffBound * (N : ℝ) + α * (h.length : ℝ) →
      cumStage G (Function.update (monitoringProfile G s₀ x α N (fun j => j = i) pun) i τ)
          i k h s₀ ≤
        (k : ℝ) * (liveMean G s₀ x i + η + α) +
          (2 * G.payoffBound * (N : ℝ) + α * (h.length : ℝ) - monDriftSum G s₀ x i h) +
          2 * G.payoffBound + C := by
  classical
  let σOne := monitoringProfile G s₀ x α N (fun j => j = i) pun
  let gBar : ℝ := liveMean G s₀ x i
  intro k
  induction k with
  | zero =>
    intro h _ hD
    simp only [cumStage, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
    linarith [G.payoffBound_nonneg]
  | succ k ih =>
    intro h hnone hD
    rw [cumStage_succ_live hAbs, Game.jointLaw_update_expect_eq_cond]
    refine (τ h s₀).expect_le_const fun a => ?_
    rw [condJointLaw_update_monitoringProfile_none G s₀ x α N _ pun i τ hnone a]
    -- Determine whether `a` triggers player `i`'s alarm at step `h.length + 1`.
    let newDrift : ℝ := (soloLiveMean G s₀ x i a - gBar) + monDriftSum G s₀ x i h
    by_cases htrig : (x i).pmf a = 0 ∨ (N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) < newDrift)
    · -- Case A: `a` triggers player `i`'s alarm for every `c` in `supp(soloRow x i a)`.
      have hsub_each : ∀ c : JointAction A s₀,
          (FinDist.productD (soloRow x i a)).pmf c *
            ((G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
              stayProb G s₀ c * cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀) ≤
          (FinDist.productD (soloRow x i a)).pmf c *
            ((G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
              stayProb G s₀ c * ((k : ℝ) * (ℓi + η) + C)) := by
        intro c
        by_cases hpmf0 : (FinDist.productD (soloRow x i a)).pmf c = 0
        · rw [hpmf0, zero_mul, zero_mul]
        have hpmf_pos : 0 < (FinDist.productD (soloRow x i a)).pmf c :=
          lt_of_le_of_ne ((FinDist.productD (soloRow x i a)).nonneg c) (Ne.symm hpmf0)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpmf_pos)
        have hci : c i = a := by
          by_contra hne
          have hp0 : (FinDist.productD (soloRow x i a)).pmf c = 0 := by
            unfold FinDist.productD
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [soloRow, Function.update_self, FinDist.pure, Ne.symm hne]
          exact hpmf0 hp0
        have htrig_c : stepTriggersAlarm G s₀ x α N i (⟨s₀, c⟩ :: h) := by
          refine ⟨rfl, ?_⟩
          simp only [hci, List.length_cons, monDriftSum_cons_self]
          exact htrig
        have hflOne : (Finset.univ.filter fun j => j = i ∧
            stepTriggersAlarm G s₀ x α N j (⟨s₀, c⟩ :: h)) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ htrig_c⟩⟩
        have hal : firstAlarm G s₀ x α N (fun j => j = i) (⟨s₀, c⟩ :: h) =
            some (h.length + 1, i) := by
          simp only [firstAlarm, hnone, hflOne, Finset.singleton_nonempty, ↓reduceDIte,
            List.length_cons]
          congr 2
          have hmem := (Finset.exists_min_image ({i} : Finset I)
            (fun j => (Fintype.equivFin I j).val) (Finset.singleton_nonempty i)).choose_spec.1
          exact Finset.mem_singleton.mp hmem
        have hcum_pun : cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀ ≤
            (k : ℝ) * (ℓi + η) + C := by
          have hshift_eq : cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀ =
              cumStage G (Function.update (pun i) i
                (fun h'' s' => τ (h'' ++ (⟨s₀, c⟩ :: h)) s')) i k [] s₀ := by
            unfold cumStage
            refine Finset.sum_congr rfl fun t _ => ?_
            have h1 := stage_update_monitoringProfile_of_alarm G s₀ x α N (fun j => j = i) pun
              i i τ hal t [] s₀
            have h2 := stage_update_shiftProfile_eq G (pun i) i τ
              (m := h.length + 1) (h₀ := ⟨s₀, c⟩ :: h) (by simp) t [] s₀
            simpa [σOne] using h1.trans h2
          rw [hshift_eq]
          have hp := hPun (fun h'' s' => τ (h'' ++ (⟨s₀, c⟩ :: h)) s') k
          unfold centeredCum at hp
          linarith
        have hmul := mul_le_mul_of_nonneg_left hcum_pun (stayProb_nonneg G s₀ c)
        linarith
      have htot := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hsub_each c
      change (FinDist.productD (soloRow x i a)).expect _ ≤
          (FinDist.productD (soloRow x i a)).expect _ at htot
      have hexp_rhs :
          (FinDist.productD (soloRow x i a)).expect (fun c =>
            (G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
              stayProb G s₀ c * ((k : ℝ) * (ℓi + η) + C)) =
          soloLiveMean G s₀ x i a + (k : ℝ) * soloExitReward G s₀ x i a +
            (1 - soloHazard G s₀ x i a) * ((k : ℝ) * (ℓi + η) + C) := by
        rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_mul_const]
        congr 1
        unfold soloHazard hazard FinDist.expect
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        have hst : ∀ c, (FinDist.productD (soloRow x i a)).pmf c * stayProb G s₀ c =
            (FinDist.productD (soloRow x i a)).pmf c -
              (FinDist.productD (soloRow x i a)).pmf c * exitProb G s₀ c := by
          intro c
          have h1 : stayProb G s₀ c = 1 - exitProb G s₀ c := by
            linarith [stayProb_add_exitProb G s₀ c]
          rw [h1]; ring
        simp_rw [hst, Finset.sum_sub_distrib, (FinDist.productD (soloRow x i a)).sum_one]
      rw [hexp_rhs] at htot
      have hrew_le : soloExitReward G s₀ x i a ≤ soloHazard G s₀ x i a * ℓi := by
        by_cases hpos : 0 < soloHazard G s₀ x i a
        · have hsc := hRec a hpos
          rw [soloScore_eq_sub] at hsc
          linarith
        · have h0 : soloHazard G s₀ x i a = 0 :=
            le_antisymm (not_lt.mp hpos) (soloHazard_nonneg G s₀ x i a)
          have habs := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x i a) i
          change |soloExitReward G s₀ x i a| ≤ soloHazard G s₀ x i a * G.payoffBound at habs
          rw [h0, zero_mul] at habs ⊢
          exact (abs_le.mp habs).2
      have hlive_le : soloLiveMean G s₀ x i a ≤ gBar + 2 * G.payoffBound := by
        have h1 : soloLiveMean G s₀ x i a ≤ G.payoffBound :=
          (abs_le.mp (abs_liveMean_le_payoffBound G s₀ (soloRow x i a) i)).2
        have h2 := (abs_le.mp (abs_liveMean_le_payoffBound G s₀ x i)).1
        dsimp only [gBar]
        linarith
      have hhaz0 : 0 ≤ soloHazard G s₀ x i a := soloHazard_nonneg G s₀ x i a
      have hhaz1 : soloHazard G s₀ x i a ≤ 1 := soloHazard_le_one G s₀ x i a
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      change _ ≤ (k + 1 : ℝ) * (gBar + η + α) +
          (2 * G.payoffBound * (N : ℝ) + α * (h.length : ℝ) - monDriftSum G s₀ x i h) +
          2 * G.payoffBound + C
      dsimp only [σOne] at htot
      have hMean' : ℓi ≤ gBar := hMean
      have hrew_k : (k : ℝ) * soloExitReward G s₀ x i a ≤
          (k : ℝ) * (soloHazard G s₀ x i a * ℓi) :=
        mul_le_mul_of_nonneg_left hrew_le hk_nn
      have hC_q : (1 - soloHazard G s₀ x i a) * C ≤ C := by nlinarith
      have htail_k :
          (k : ℝ) * (soloHazard G s₀ x i a * ℓi) +
            (1 - soloHazard G s₀ x i a) * ((k : ℝ) * (ℓi + η)) ≤
          (k : ℝ) * (gBar + η + α) := by
        have h1 : (k : ℝ) * (soloHazard G s₀ x i a * ℓi) +
            (1 - soloHazard G s₀ x i a) * ((k : ℝ) * (ℓi + η)) =
            (k : ℝ) * ℓi + (1 - soloHazard G s₀ x i a) * ((k : ℝ) * η) := by ring
        rw [h1]
        have h2 : (1 - soloHazard G s₀ x i a) * ((k : ℝ) * η) ≤ (k : ℝ) * η := by
          nlinarith [mul_nonneg hk_nn (le_of_lt hη)]
        have h3 : (k : ℝ) * ℓi ≤ (k : ℝ) * gBar := mul_le_mul_of_nonneg_left hMean' hk_nn
        have h4 : 0 ≤ (k : ℝ) * α := mul_nonneg hk_nn (le_of_lt hα)
        linarith
      have hexp_split :
          (1 - soloHazard G s₀ x i a) * ((k : ℝ) * (ℓi + η) + C) =
            (1 - soloHazard G s₀ x i a) * ((k : ℝ) * (ℓi + η)) +
              (1 - soloHazard G s₀ x i a) * C := by ring
      linarith [htot, hexp_split, hrew_k, hC_q, htail_k, hlive_le, hη, hα, hD]
    · -- Case B: `a` does NOT trigger player `i`'s alarm. Then `a ∈ supp(x i)` so `soloHazard = 0`!
      push Not at htrig
      have ha_pos : 0 < (x i).pmf a := lt_of_le_of_ne ((x i).nonneg a) (Ne.symm htrig.1)
      have hhaz0 : soloHazard G s₀ x i a = 0 :=
        soloHazard_eq_zero_of_isSafeProduct_of_pos hSafe ha_pos
      have hsub_each : ∀ c : JointAction A s₀,
          (FinDist.productD (soloRow x i a)).pmf c *
            ((G.stageGame s₀).payoff i c + (k : ℝ) * exitReward G s₀ i c +
              stayProb G s₀ c * cumStage G (Function.update σOne i τ) i k (⟨s₀, c⟩ :: h) s₀) ≤
          (FinDist.productD (soloRow x i a)).pmf c *
            ((G.stageGame s₀).payoff i c +
              ((k : ℝ) * (gBar + η + α) +
                (2 * G.payoffBound * (N : ℝ) + α * ((h.length + 1 : ℕ) : ℝ) - newDrift) +
                2 * G.payoffBound + C)) := by
        intro c
        by_cases hpmf0 : (FinDist.productD (soloRow x i a)).pmf c = 0
        · rw [hpmf0, zero_mul, zero_mul]
        have hpmf_pos : 0 < (FinDist.productD (soloRow x i a)).pmf c :=
          lt_of_le_of_ne ((FinDist.productD (soloRow x i a)).nonneg c) (Ne.symm hpmf0)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpmf_pos)
        have hci : c i = a := by
          by_contra hne
          have hp0 : (FinDist.productD (soloRow x i a)).pmf c = 0 := by
            unfold FinDist.productD
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [soloRow, Function.update_self, FinDist.pure, Ne.symm hne]
          exact hpmf0 hp0
        have hex0 : exitProb G s₀ c = 0 := by
          have hsum0 : ∑ b : JointAction A s₀,
              (FinDist.productD (soloRow x i a)).pmf b * exitProb G s₀ b = 0 := hhaz0
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            mul_nonneg ((FinDist.productD (soloRow x i a)).nonneg b)
              (exitProb_nonneg G s₀ b)).mp hsum0
          rcases mul_eq_zero.mp (hall0 c (Finset.mem_univ c)) with hp | he
          · exact absurd hp hpmf0
          · exact he
        have hstay1 : stayProb G s₀ c = 1 := by linarith [stayProb_add_exitProb G s₀ c]
        have hrew0 : exitReward G s₀ i c = 0 := by
          have := abs_exitReward_le_exitProb_mul_payoffBound G s₀ i c
          rw [hex0, zero_mul] at this
          exact abs_nonpos_iff.mp this
        have hdrift_c : monDriftSum G s₀ x i (⟨s₀, c⟩ :: h) = newDrift := by
          simp [monDriftSum_cons_self, hci, newDrift, gBar]
        have hnone_c : firstAlarm G s₀ x α N (fun j => j = i) (⟨s₀, c⟩ :: h) = none := by
          rw [firstAlarm_eq_none_iff_pred _ _ _ _ _ _ _ _ hnone]
          intro j hji
          subst hji
          rintro ⟨_, h0 | ⟨hNle, hgt⟩⟩
          · simp only [hci] at h0; exact htrig.1 h0
          · simp only [List.length_cons, hdrift_c] at hNle hgt
            linarith [htrig.2 hNle]
        have hD_next : monDriftSum G s₀ x i (⟨s₀, c⟩ :: h) ≤
            2 * G.payoffBound * (N : ℝ) + α * ((⟨s₀, c⟩ :: h).length : ℝ) := by
          rw [hdrift_c, List.length_cons]
          by_cases hNle : N ≤ h.length + 1
          · have := htrig.2 hNle
            have hnn : 0 ≤ 2 * G.payoffBound * (N : ℝ) := by positivity [G.payoffBound_nonneg]
            linarith
          · have hlt : h.length + 1 ≤ N := by omega
            have hbound_drift : ∀ (h' : History A),
                monDriftSum G s₀ x i h' ≤ 2 * G.payoffBound * (h'.length : ℝ) := by
              intro h'
              induction h' with
              | nil => simp
              | cons st hs ihs =>
                rcases st with ⟨s', b'⟩
                simp only [monDriftSum, List.length_cons, Nat.cast_add, Nat.cast_one]
                have hterm : (if hs' : s' = s₀ then
                    soloLiveMean G s₀ x i (hs' ▸ b' i) - liveMean G s₀ x i else 0) ≤
                    2 * G.payoffBound := by
                  split_ifs with hs'
                  · have h1 : soloLiveMean G s₀ x i (hs' ▸ b' i) ≤ G.payoffBound :=
                      (abs_le.mp (abs_liveMean_le_payoffBound G s₀
                        (soloRow x i (hs' ▸ b' i)) i)).2
                    have h2 := (abs_le.mp (abs_liveMean_le_payoffBound G s₀ x i)).1
                    linarith
                  · linarith [G.payoffBound_nonneg]
                linarith
            have hb1 := hbound_drift (⟨s₀, c⟩ :: h)
            rw [hdrift_c, List.length_cons] at hb1
            have hleN : ((h.length + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlt
            have hnn : 0 ≤ α * ((h.length + 1 : ℕ) : ℝ) := by positivity
            nlinarith [G.payoffBound_nonneg]
        have hih := ih (⟨s₀, c⟩ :: h) hnone_c hD_next
        rw [List.length_cons, hdrift_c] at hih
        rw [hrew0, mul_zero, add_zero, hstay1, one_mul]
        linarith
      have htot := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hsub_each c
      change (FinDist.productD (soloRow x i a)).expect _ ≤
          (FinDist.productD (soloRow x i a)).expect _ at htot
      have hrhs_s :
          (FinDist.productD (soloRow x i a)).expect (fun c =>
            (G.stageGame s₀).payoff i c +
              ((k : ℝ) * (gBar + η + α) +
                (2 * G.payoffBound * (N : ℝ) + α * ((h.length + 1 : ℕ) : ℝ) - newDrift) +
                2 * G.payoffBound + C)) =
          soloLiveMean G s₀ x i a +
            ((k : ℝ) * (gBar + η + α) +
              (2 * G.payoffBound * (N : ℝ) + α * ((h.length + 1 : ℕ) : ℝ) - newDrift) +
              2 * G.payoffBound + C) := by
        rw [FinDist.expect_add, FinDist.expect_const]
        rfl
      rw [hrhs_s] at htot
      dsimp only [newDrift, gBar] at htot
      push_cast at htot ⊢
      linarith

/-- **Cardozo Lemma 4 (`play` — Safe Play with Monitoring and Alarm, ZERO-Open-Gaps):**
If `x` is a safe product with `bestSoloReceiptLe G s₀ x i (ℓ i)` and `ℓ i ≤ liveMean G s₀ x i`
for every player `i`, and every player `i` admits punishment at `ℓ i`, then `liveMean G s₀ x`
is a uniform equilibrium payoff (`Game.IsUniformEquilibriumPayoff`) of `(G, s₀)`. -/
theorem isUniformEquilibrium_of_safe_play
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (hSafe : IsSafeProduct G s₀ x)
    (ℓ : I → ℝ)
    (hRec : ∀ i : I, bestSoloReceiptLe G s₀ x i (ℓ i))
    (hMean : ∀ i : I, ℓ i ≤ liveMean G s₀ x i)
    (hPun : ∀ i : I, HasPunishment G s₀ i (ℓ i)) :
    G.IsUniformEquilibriumPayoff (extendPayoff G s₀ (liveMean G s₀ x)) := by
  classical
  rw [isUniformEquilibriumPayoff_extend_iff hAbs]
  intro ε hε
  let η : ℝ := ε / 8
  let α : ℝ := ε / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  choose pun Cpun hCpun_nn hCpun_bound using fun i => hPun i η hη
  let Cmax : ℝ := ∑ i : I, Cpun i
  have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun i _ => hCpun_nn i
  let B : ℝ := G.payoffBound
  let K : ℝ := 2 * B
  have hK_nn : 0 ≤ K := by dsimp [K, B]; linarith [G.payoffBound_nonneg]
  -- Choose monitoring warmup `N ≥ 2` so the uniform false-alarm error is at most `ε / 4`.
  let Ctail : ℝ := 2 * B * (Fintype.card I : ℝ) * (3 * K ^ 4 / α ^ 4)
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_threshold_of_const_div Ctail (show 0 < ε / 4 by linarith)
  let N : ℕ := max 2 (N₀ + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNtail : Ctail / ((N : ℝ) - 1) ≤ ε / 4 := by
    have hge : N₀ ≤ N - 1 := by omega
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [← hcast]
    exact hN₀ (N - 1) hge
  -- Choose horizon threshold `T₀ ≥ 1` so the startup slack is at most `ε / 4`.
  let Cstart : ℝ := 2 * B * (N : ℝ) + 2 * B + Cmax
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := exists_nat_threshold_of_const_div Cstart (show 0 < ε / 4 by linarith)
  let σAll := monitoringProfile G s₀ x α N (fun _ => True) pun
  -- Helper bounding the uniform sum of tail exceedance probabilities for any player subset `S`.
  have htail_bound : ∀ (S : Finset I) (n : ℕ),
      2 * B * (∑ j ∈ S, ∑ m ∈ Finset.Icc (max N 1) n,
        iidExp (x j) (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j)
          (fun s => if α * (m : ℝ) < s then 1 else 0) m 0) ≤ ε / 4 := by
    intro S n
    have hmaxN : max N 1 = N := max_eq_left (by omega)
    rw [hmaxN]
    have hj_bound : ∀ j : I,
        ∑ m ∈ Finset.Icc N n,
          iidExp (x j) (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j)
            (fun s => if α * (m : ℝ) < s then 1 else 0) m 0 ≤
          (3 * K ^ 4 / α ^ 4) * (1 / ((N : ℝ) - 1)) := by
      intro j
      have h0 : (x j).expect (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j) = 0 := by
        have hfn : (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j) =
            fun a => soloLiveMean G s₀ x j a + (-liveMean G s₀ x j) := by funext a; ring
        rw [hfn, FinDist.expect_add, FinDist.expect_const, expect_soloLiveMean_eq_liveMean]
        ring
      have hK : ∀ a : A s₀ j, |soloLiveMean G s₀ x j a - liveMean G s₀ x j| ≤ K := by
        intro a
        calc |soloLiveMean G s₀ x j a - liveMean G s₀ x j|
            ≤ |soloLiveMean G s₀ x j a| + |liveMean G s₀ x j| := abs_sub _ _
          _ ≤ B + B := add_le_add (abs_liveMean_le_payoffBound G s₀ (soloRow x j a) j)
              (abs_liveMean_le_payoffBound G s₀ x j)
          _ = K := by dsimp [K]; ring
      calc ∑ m ∈ Finset.Icc N n,
            iidExp (x j) (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j)
              (fun s => if α * (m : ℝ) < s then 1 else 0) m 0
          ≤ ∑ m ∈ Finset.Icc N n, 3 * K ^ 4 * (m : ℝ) ^ 2 / (α * (m : ℝ)) ^ 4 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmpos : (0 : ℝ) < (m : ℝ) := by
              have : 0 < m := lt_of_lt_of_le (by omega : 0 < N) (Finset.mem_Icc.mp hm).1
              exact_mod_cast this
            exact iidExp_exceed_le (x j) hK_nn (mul_pos hα hmpos) h0 hK m
        _ = ∑ m ∈ Finset.Icc N n, (3 * K ^ 4 / α ^ 4) * (1 / ((m : ℝ) ^ 2)) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmne : (m : ℝ) ≠ 0 := by
              have : 0 < m := lt_of_lt_of_le (by omega : 0 < N) (Finset.mem_Icc.mp hm).1
              exact ne_of_gt (by exact_mod_cast this)
            field_simp [ne_of_gt hα, hmne]
        _ = (3 * K ^ 4 / α ^ 4) * ∑ m ∈ Finset.Icc N n, 1 / ((m : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (3 * K ^ 4 / α ^ 4) * (1 / ((N : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hN2) (by positivity)
    have hcard : (S.card : ℝ) ≤ (Fintype.card I : ℝ) := by
      exact_mod_cast S.card_le_univ
    have hsum_S : ∑ j ∈ S, ∑ m ∈ Finset.Icc N n,
        iidExp (x j) (fun a => soloLiveMean G s₀ x j a - liveMean G s₀ x j)
          (fun s => if α * (m : ℝ) < s then 1 else 0) m 0 ≤
        (Fintype.card I : ℝ) * ((3 * K ^ 4 / α ^ 4) * (1 / ((N : ℝ) - 1))) := by
      calc ∑ j ∈ S, _
          ≤ ∑ _j ∈ S, ((3 * K ^ 4 / α ^ 4) * (1 / ((N : ℝ) - 1))) :=
            Finset.sum_le_sum fun j _ => hj_bound j
        _ = (S.card : ℝ) * ((3 * K ^ 4 / α ^ 4) * (1 / ((N : ℝ) - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card I : ℝ) * ((3 * K ^ 4 / α ^ 4) * (1 / ((N : ℝ) - 1))) := by
            have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              linarith
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    calc 2 * B * ∑ j ∈ S, _
        ≤ 2 * B * ((Fintype.card I : ℝ) * ((3 * K ^ 4 / α ^ 4) * (1 / ((N : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left hsum_S (by dsimp [B]; linarith [G.payoffBound_nonneg])
      _ = Ctail / ((N : ℝ) - 1) := by dsimp only [Ctail]; ring
      _ ≤ ε / 4 := hNtail
  refine ⟨σAll, T₀, hT₀_pos, fun n hn i => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn1)
  have hstat_avg : average (G.stream s₀ (stationaryProfile s₀ x) i) n = liveMean G s₀ x i := by
    have hfn : G.stream s₀ (stationaryProfile s₀ x) i = fun _ => liveMean G s₀ x i :=
      funext fun t => stream_stationary_safe_eq hAbs hSafe i t
    rw [hfn]
    exact average_const _ hn1
  have hcomp_err : |average (G.stream s₀ σAll i) n - liveMean G s₀ x i| ≤ ε / 4 := by
    rw [← hstat_avg, average_stream_eq_cumStage_div, average_stream_eq_cumStage_div,
      ← sub_div, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
    have hc := abs_cumStage_mon_sub_stat_le hAbs x α N pun i n [] rfl
    simp only [List.length_nil, zero_add, Nat.sub_zero, monDriftSum_nil] at hc
    have ht := htail_bound Finset.univ n
    calc |cumStage G σAll i n [] s₀ - cumStage G (stationaryProfile s₀ x) i n [] s₀|
        ≤ 2 * B * (n : ℝ) * _ := hc
      _ = (n : ℝ) * (2 * B * _) := by ring
      _ ≤ (n : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left ht (le_of_lt hnpos)
      _ = ε / 4 * (n : ℝ) := mul_comm _ _
  constructor
  · linarith
  · intro τ
    let σOne := monitoringProfile G s₀ x α N (fun j => j = i) pun
    have hdev_coup :
        |average (G.stream s₀ (Function.update σAll i τ) i) n -
         average (G.stream s₀ (Function.update σOne i τ) i) n| ≤ ε / 4 := by
      rw [average_stream_eq_cumStage_div, average_stream_eq_cumStage_div, ← sub_div,
        abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
      have hc := abs_cumStage_mon_sub_supp_le hAbs x α N pun i τ n [] rfl
      simp only [List.length_nil, zero_add, Nat.sub_zero, monDriftSum_nil] at hc
      have ht := htail_bound (Finset.univ.erase i) n
      calc |cumStage G (Function.update σAll i τ) i n [] s₀ -
              cumStage G (Function.update σOne i τ) i n [] s₀|
          ≤ 2 * B * (n : ℝ) * _ := hc
        _ = (n : ℝ) * (2 * B * _) := by ring
        _ ≤ (n : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left ht (le_of_lt hnpos)
        _ = ε / 4 * (n : ℝ) := mul_comm _ _
    have hdev_supp :
        average (G.stream s₀ (Function.update σOne i τ) i) n ≤
          liveMean G s₀ x i + η + α + ε / 4 := by
      rw [average_stream_eq_cumStage_div, div_le_iff₀ hnpos]
      have hCi_le : Cpun i ≤ Cmax :=
        Finset.single_le_sum (fun j _ => hCpun_nn j) (Finset.mem_univ i)
      have hsup := cumStage_supp_update_le hAbs hSafe hη hα (hCpun_nn i) (hRec i) (hMean i) N pun
        (hCpun_bound i) τ n [] rfl
        (by
          simp only [monDriftSum_nil, List.length_nil, CharP.cast_eq_zero, mul_zero, add_zero]
          positivity [G.payoffBound_nonneg])
      simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, monDriftSum_nil, sub_zero]
        at hsup
      have hT := hT₀ n hn
      rw [div_le_iff₀ hnpos] at hT
      dsimp only [Cstart, B] at hT
      linarith
    have hbase_low : liveMean G s₀ x i - ε / 4 ≤ average (G.stream s₀ σAll i) n := by
      linarith [(abs_le.mp hcomp_err).1]
    have hdev_high : average (G.stream s₀ (Function.update σAll i τ) i) n ≤
        average (G.stream s₀ (Function.update σOne i τ) i) n + ε / 4 := by
      linarith [(abs_le.mp hdev_coup).2]
    dsimp only [η, α] at hdev_supp
    linarith

end Lemma4SafePlay

/-! ## 4. Compactness Limit from Safe Product Proposition (Cardozo Section 3.2) -/

section SafeProductCompactness

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- **Cardozo Proposition `(S)` (Safe Product Proposition, Section 3.2):**
There exists `h₀ > 0` such that for every `h ∈ (0, h₀)`, there is a mixed row `x` that is
protected safe at `fun i => ℓ i - h / 4` and satisfies `bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)`
for every player `i`. -/
def SafeProductProposition (G : Game A) (s₀ : S) (ℓ : I → ℝ) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
    ∃ x : MixedRow A s₀,
      IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
      ∀ i : I, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)

/-- Continuous product-weight linear functional on the simplex-product ambient space
`(i : I) → A s₀ i → ℝ`. -/
private lemma continuous_prodWeight_sum (s₀ : S) (f : JointAction A s₀ → ℝ) :
    Continuous fun y : (i : I) → A s₀ i → ℝ =>
      ∑ b : JointAction A s₀, (∏ j : I, y j (b j)) * f b := by
  classical
  have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (F : ι → ((i : I) → A s₀ i → ℝ) → ℝ),
      (∀ k ∈ s, Continuous (F k)) → Continuous fun y => ∑ k ∈ s, F k y := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (hF k (Finset.mem_insert_self k s)).add
        (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
  have hprod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (F : ι → ((i : I) → A s₀ i → ℝ) → ℝ),
      (∀ k ∈ s, Continuous (F k)) → Continuous fun y => ∏ k ∈ s, F k y := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.prod_insert hk]
      exact (hF k (Finset.mem_insert_self k s)).mul
        (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
  refine hsum Finset.univ _ fun b _ => ?_
  refine (hprod Finset.univ (fun j y => y j (b j)) fun j _ => ?_).mul continuous_const
  exact (continuous_apply (b j)).comp (continuous_apply j)

/-- Continuous solo-product linear functional on `(i : I) → A s₀ i → ℝ` with player `j` fixed to
pure action `c`. -/
private lemma continuous_soloProdWeight_sum (s₀ : S) (j : I) [DecidableEq (A s₀ j)] (c : A s₀ j)
    (f : JointAction A s₀ → ℝ) :
    Continuous fun y : (i : I) → A s₀ i → ℝ =>
      ∑ b : JointAction A s₀,
        ((if b j = c then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase j, y k (b k)) * f b := by
  classical
  have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (F : ι → ((i : I) → A s₀ i → ℝ) → ℝ),
      (∀ k ∈ s, Continuous (F k)) → Continuous fun y => ∑ k ∈ s, F k y := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (hF k (Finset.mem_insert_self k s)).add
        (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
  have hprod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (F : ι → ((i : I) → A s₀ i → ℝ) → ℝ),
      (∀ k ∈ s, Continuous (F k)) → Continuous fun y => ∏ k ∈ s, F k y := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.prod_insert hk]
      exact (hF k (Finset.mem_insert_self k s)).mul
        (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
  refine hsum Finset.univ _ fun b _ => ?_
  refine (continuous_const.mul (hprod (Finset.univ.erase j) (fun k y => y k (b k))
    fun k _ => (continuous_apply (b k)).comp (continuous_apply k))).mul continuous_const

private lemma productD_soloRow_pmf_eq (s₀ : S) (x : MixedRow A s₀) (j : I)
    [DecidableEq (A s₀ j)] (c : A s₀ j) (b : JointAction A s₀) :
    (FinDist.productD (soloRow x j c)).pmf b =
      (if b j = c then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase j, (x k).pmf (b k) := by
  unfold FinDist.productD soloRow
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp only [Function.update_self, FinDist.pure]
    by_cases hbc : b j = c
    · simp [hbc]
    · simp [hbc, Ne.symm hbc]
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- **Cardozo Section 3.2 Compactness Limit:**
From `SafeProductProposition G s₀ ℓ`, passing to a convergent subsequence as `h → 0⁺` inside the
compact product of finite action simplices yields a single safe product `x` satisfying
`IsSafeProduct G s₀ x`, `∀ i, ProtectsPlayer G s₀ x ℓ i`, and
`∀ i, bestSoloReceiptLe G s₀ x i (ℓ i)`. -/
theorem exists_safe_play_of_safeProductProposition
    {G : Game A} {s₀ : S} {ℓ : I → ℝ}
    (hS : SafeProductProposition G s₀ ℓ) :
    ∃ x : MixedRow A s₀,
      IsSafeProduct G s₀ x ∧
      (∀ i : I, ProtectsPlayer G s₀ x ℓ i) ∧
      ∀ i : I, bestSoloReceiptLe G s₀ x i (ℓ i) := by
  classical
  obtain ⟨h₀, hh₀, hProp⟩ := hS
  let hSeq : ℕ → ℝ := fun k => (h₀ / 2) / ((k : ℝ) + 1)
  have hhSeq_pos : ∀ k, 0 < hSeq k := fun k => div_pos (half_pos hh₀) (by positivity)
  have hhSeq_lt : ∀ k, hSeq k < h₀ := fun k => by
    dsimp only [hSeq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hhSeq_tendsto : Filter.Tendsto hSeq Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have h1 := tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using h1
    have hmul := hinv.const_mul (h₀ / 2)
    simpa [hSeq, div_eq_mul_inv] using hmul
  choose xSeq hxProt hxRec using fun k => hProp (hSeq k) (hhSeq_pos k) (hhSeq_lt k)
  -- At every `k`, `bestSoloReceiptLt` at `ℓ i - h/2` implies `ProtectsPlayer` at `ℓ i - h/4`.
  have hxProtAll : ∀ k (i : I),
      ProtectsPlayer G s₀ (xSeq k) (fun j => ℓ j - hSeq k / 4) i := by
    intro k i
    refine (hxProt k).2 i fun a ha => ?_
    have hlt := hxRec k i a ha
    have hmono := soloScore_anti_z G s₀ (xSeq k) i a
      (show ℓ i - hSeq k / 2 ≤ ℓ i - hSeq k / 4 by linarith [hhSeq_pos k])
    linarith
  let SimplexProd : Set ((i : I) → A s₀ i → ℝ) :=
    {y | (∀ i a, 0 ≤ y i a) ∧ (∀ i, ∑ a : A s₀ i, y i a = 1)}
  have hSimplex_comp : IsCompact SimplexProd := by
    let Box : Set ((i : I) → A s₀ i → ℝ) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hBox_comp : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hSub : SimplexProd ⊆ Box := by
      intro y hy i _ a _
      refine ⟨hy.1 i a, ?_⟩
      have hle := Finset.single_le_sum (fun b _ => hy.1 i b) (Finset.mem_univ a)
      linarith [hy.2 i]
    have hClosed : IsClosed SimplexProd := by
      have h1 : IsClosed {y : (i : I) → A s₀ i → ℝ | ∀ i a, 0 ≤ y i a} := by
        have heq : {y : (i : I) → A s₀ i → ℝ | ∀ i a, 0 ≤ y i a} =
            ⋂ i : I, ⋂ a : A s₀ i, {y | 0 ≤ y i a} := by ext y; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_iInter fun a =>
          isClosed_le continuous_const ((continuous_apply a).comp (continuous_apply i))
      have h2 : IsClosed {y : (i : I) → A s₀ i → ℝ | ∀ i, ∑ a : A s₀ i, y i a = 1} := by
        have heq : {y : (i : I) → A s₀ i → ℝ | ∀ i, ∑ a : A s₀ i, y i a = 1} =
            ⋂ i : I, {y | ∑ a : A s₀ i, y i a = 1} := by ext y; simp
        rw [heq]
        refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
        have hsum_cont : ∀ (s : Finset (A s₀ i)),
            Continuous fun y : (j : I) → A s₀ j → ℝ => ∑ a ∈ s, y i a := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have h1 : Continuous fun y : (j : I) → A s₀ j → ℝ => y i a :=
              (continuous_apply a).comp (continuous_apply i)
            exact h1.add ih
        exact hsum_cont Finset.univ
      exact h1.inter h2
    exact hBox_comp.of_isClosed_subset hClosed hSub
  let ySeq : ℕ → (i : I) → A s₀ i → ℝ := fun k i => (xSeq k i).pmf
  have hyMem : ∀ k, ySeq k ∈ SimplexProd := fun k =>
    ⟨fun i a => (xSeq k i).nonneg a, fun i => (xSeq k i).sum_one⟩
  obtain ⟨yLim, hyLim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hSimplex_comp.tendsto_subseq hyMem
  let xLim : MixedRow A s₀ := fun i => ⟨yLim i, hyLim_mem.1 i, hyLim_mem.2 i⟩
  have hhSub_tendsto : Filter.Tendsto (hSeq ∘ φ) Filter.atTop (nhds 0) :=
    hhSeq_tendsto.comp hφ_mono.tendsto_atTop
  have htend_prod : ∀ f : JointAction A s₀ → ℝ,
      Filter.Tendsto (fun k => (FinDist.productD (xSeq (φ k))).expect f)
        Filter.atTop (nhds ((FinDist.productD xLim).expect f)) := by
    intro f
    exact (continuous_prodWeight_sum s₀ f).continuousAt.tendsto.comp hφ_tendsto
  have hsolo_eq : ∀ (x : MixedRow A s₀) (j : I) (c : A s₀ j) (f : JointAction A s₀ → ℝ),
      (FinDist.productD (soloRow x j c)).expect f =
        ∑ b : JointAction A s₀,
          ((if b j = c then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase j, (x k).pmf (b k)) *
            f b := by
    intro x j c f
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [productD_soloRow_pmf_eq]
  have htend_solo : ∀ (j : I) (c : A s₀ j) (f : JointAction A s₀ → ℝ),
      Filter.Tendsto (fun k => (FinDist.productD (soloRow (xSeq (φ k)) j c)).expect f)
        Filter.atTop (nhds ((FinDist.productD (soloRow xLim j c)).expect f)) := by
    intro j c f
    simp_rw [hsolo_eq]
    exact (continuous_soloProdWeight_sum s₀ j c f).continuousAt.tendsto.comp hφ_tendsto
  refine ⟨xLim, ?_, ?_, ?_⟩
  · -- 1. `IsSafeProduct G s₀ xLim` (`hazard G s₀ xLim = 0`).
    have htend : Filter.Tendsto (fun k => hazard G s₀ (xSeq (φ k)))
        Filter.atTop (nhds (hazard G s₀ xLim)) := htend_prod (exitProb G s₀)
    have hzero : (fun k => hazard G s₀ (xSeq (φ k))) = fun _ => (0 : ℝ) :=
      funext fun k => (hxProt (φ k)).1
    rw [hzero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  · -- 2. `∀ i, ProtectsPlayer G s₀ xLim ℓ i`.
    intro i
    constructor
    · have htendR : Filter.Tendsto (fun k => liveMean G s₀ (xSeq (φ k)) i)
          Filter.atTop (nhds (liveMean G s₀ xLim i)) :=
        htend_prod (fun b => (G.stageGame s₀).payoff i b)
      have htendL : Filter.Tendsto (fun k => ℓ i - hSeq (φ k) / 4)
          Filter.atTop (nhds (ℓ i)) := by
        have hdiv : Filter.Tendsto (fun k => hSeq (φ k) / 4) Filter.atTop (nhds (0 / 4)) :=
          hhSub_tendsto.div_const 4
        simpa using (tendsto_const_nhds (x := ℓ i)).sub hdiv
      exact le_of_tendsto_of_tendsto htendL htendR
        (Filter.Eventually.of_forall fun k => (hxProtAll (φ k) i).1)
    · intro j hji c
      have htendE := htend_solo j c (exitReward G s₀ i)
      have htendH := htend_solo j c (exitProb G s₀)
      have htendR : Filter.Tendsto (fun k => ℓ i - hSeq (φ k) / 4)
          Filter.atTop (nhds (ℓ i)) := by
        simpa using (tendsto_const_nhds (x := ℓ i)).sub (hhSub_tendsto.div_const 4)
      have htendTot : Filter.Tendsto
          (fun k => (FinDist.productD (soloRow (xSeq (φ k)) j c)).expect
            (fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - hSeq (φ k) / 4)))
          Filter.atTop
          (nhds ((FinDist.productD (soloRow xLim j c)).expect
            (fun b => exitReward G s₀ i b - exitProb G s₀ b * ℓ i))) := by
        have hrew : ∀ (x : MixedRow A s₀) (z : ℝ),
            (FinDist.productD (soloRow x j c)).expect
              (fun b => exitReward G s₀ i b - exitProb G s₀ b * z) =
            (FinDist.productD (soloRow x j c)).expect (exitReward G s₀ i) -
              (FinDist.productD (soloRow x j c)).expect (exitProb G s₀) * z := by
          intro x z
          unfold FinDist.expect
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hrew]
        exact htendE.sub (htendH.mul htendR)
      exact ge_of_tendsto htendTot
        (Filter.Eventually.of_forall fun k => (hxProtAll (φ k) i).2 j hji c)
  · -- 3. `∀ i, bestSoloReceiptLe G s₀ xLim i (ℓ i)`.
    intro i a hhaz_pos
    have htendH : Filter.Tendsto (fun k => soloHazard G s₀ (xSeq (φ k)) i a)
        Filter.atTop (nhds (soloHazard G s₀ xLim i a)) := htend_solo i a (exitProb G s₀)
    have htendS : Filter.Tendsto (fun k => soloScore G s₀ (xSeq (φ k)) i a (ℓ i))
        Filter.atTop (nhds (soloScore G s₀ xLim i a (ℓ i))) :=
      htend_solo i a (fun b => exitReward G s₀ i b - exitProb G s₀ b * ℓ i)
    have hev_pos : ∀ᶠ k in Filter.atTop, 0 < soloHazard G s₀ (xSeq (φ k)) i a :=
      htendH.eventually (lt_mem_nhds hhaz_pos)
    have hev_le : ∀ᶠ k in Filter.atTop, soloScore G s₀ (xSeq (φ k)) i a (ℓ i) ≤ 0 := by
      filter_upwards [hev_pos] with k hk_pos
      have hlt := hxRec (φ k) i a hk_pos
      have hmono := soloScore_anti_z G s₀ (xSeq (φ k)) i a
        (show ℓ i - hSeq (φ k) / 2 ≤ ℓ i by linarith [hhSeq_pos (φ k)])
      linarith
    exact le_of_tendsto htendS hev_le

/-- **Cardozo Theorem `(S) ⇒ Uniform Equilibrium`:**
Combining `exists_safe_play_of_safeProductProposition`, `hasPunishment_of_hasUpperMinmax`, and
`isUniformEquilibrium_of_safe_play`, any limiting minmax vector `ℓ` satisfying
`SafeProductProposition G s₀ ℓ` yields a uniform equilibrium payoff of `(G, s₀)`. -/
theorem exists_uniform_equilibrium_of_safeProductProposition
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {ℓ : I → ℝ}
    (hLim : HasLimitingMinmax G s₀ ℓ)
    (hS : SafeProductProposition G s₀ ℓ) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  obtain ⟨x, hxSafe, hxProt, hxRec⟩ := exists_safe_play_of_safeProductProposition hS
  refine ⟨extendPayoff G s₀ (liveMean G s₀ x), ?_⟩
  exact isUniformEquilibrium_of_safe_play hAbs x hxSafe ℓ hxRec (fun i => (hxProt i).1)
    (fun i => hasPunishment_of_hasUpperMinmax hAbs (hLim i).1 (hLim i).2.1)

end SafeProductCompactness

/-! ## 5. Finite Public Trees, Deviator Identification, and the `μ = 0` Branch -/

section MuZeroBranch

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Probability of remaining in the non-absorbing state `s₀` after `k` stages of following
history-dependent mixed rows `row` starting from live history `h`. -/
def treeStayProb (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) :
    ℕ → History A → ℝ
  | 0, _ => 1
  | k + 1, h =>
    (FinDist.productD (row h)).expect fun a =>
      stayProb G s₀ a * treeStayProb G s₀ row k (⟨s₀, a⟩ :: h)

/-- Expected terminal absorbing payoff accumulated during the first `k` stages of following `row`
from live history `h` (contributing `0` on paths that do not absorb within `k` stages). -/
def treeAbsPayoff (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I) :
    ℕ → History A → ℝ
  | 0, _ => 0
  | k + 1, h =>
    (FinDist.productD (row h)).expect fun a =>
      exitReward G s₀ i a + stayProb G s₀ a * treeAbsPayoff G s₀ row i k (⟨s₀, a⟩ :: h)

/-- Cardozo's finite-tree value `V^i(T)`: expected payoff of a depth-`k` public tree `row` when
non-absorbing leaves at depth `k` receive terminal payoff `ℓ i`. -/
def treePayoff (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (ℓ : I → ℝ) (i : I)
    (k : ℕ) (h : History A) : ℝ :=
  treeAbsPayoff G s₀ row i k h + treeStayProb G s₀ row k h * ℓ i

/-- Dynamic-programming unilateral best response value `sup_{τ_i} V^i(τ_i, T_{-i})` against a
depth-`k` public tree `row` with terminal leaf payoff `ℓ i`. -/
def treeBestResp (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (ℓ : I → ℝ) (i : I) :
    ℕ → History A → ℝ
  | 0, _ => ℓ i
  | k + 1, h =>
    Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ i =>
      (FinDist.productD (soloRow (row h) i a)).expect fun b =>
        exitReward G s₀ i b + stayProb G s₀ b * treeBestResp G s₀ row ℓ i k (⟨s₀, b⟩ :: h)

/-- Cardozo Section 2 vanishing-tree-error condition `μ = 0`: for every `ε > 0`, there is a
depth-`d` finite public strategy tree `row` with non-absorption probability `≤ ε` and every
player's unilateral best-response gain `≤ ε`. -/
def HasVanishingTreeError (G : Game A) (s₀ : S) (ℓ : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (row : History A → MixedRow A s₀),
      treeStayProb G s₀ row d [] ≤ ε ∧
      ∀ i : I, treeBestResp G s₀ row ℓ i d [] - treePayoff G s₀ row ℓ i d [] ≤ ε

lemma treeStayProb_nonneg (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) :
    ∀ (k : ℕ) (h : History A), 0 ≤ treeStayProb G s₀ row k h
  | 0, _ => zero_le_one
  | k + 1, h => by
    unfold treeStayProb
    refine Finset.sum_nonneg fun a _ =>
      mul_nonneg ((FinDist.productD (row h)).nonneg a)
        (mul_nonneg (stayProb_nonneg G s₀ a) (treeStayProb_nonneg G s₀ row k _))

lemma treeStayProb_le_one (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) :
    ∀ (k : ℕ) (h : History A), treeStayProb G s₀ row k h ≤ 1
  | 0, _ => le_rfl
  | k + 1, h => by
    unfold treeStayProb
    refine (FinDist.productD (row h)).expect_le_const fun a => ?_
    calc stayProb G s₀ a * treeStayProb G s₀ row k (⟨s₀, a⟩ :: h)
        ≤ 1 * 1 := mul_le_mul (stayProb_le_one G s₀ a) (treeStayProb_le_one G s₀ row k _)
            (treeStayProb_nonneg G s₀ row k _) zero_le_one
      _ = 1 := one_mul 1

lemma treePayoff_succ (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (ℓ : I → ℝ)
    (i : I) (k : ℕ) (h : History A) :
    treePayoff G s₀ row ℓ i (k + 1) h =
      (FinDist.productD (row h)).expect fun a =>
        exitReward G s₀ i a + stayProb G s₀ a * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h) := by
  dsimp only [treePayoff, treeAbsPayoff, treeStayProb, FinDist.expect]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma abs_treePayoff_le (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀)
    {ℓ : I → ℝ} {i : I} (hℓ : |ℓ i| ≤ G.payoffBound) :
    ∀ (k : ℕ) (h : History A), |treePayoff G s₀ row ℓ i k h| ≤ G.payoffBound
  | 0, h => by simpa [treePayoff, treeAbsPayoff, treeStayProb] using hℓ
  | k + 1, h => by
    rw [treePayoff_succ]
    refine (FinDist.productD (row h)).abs_expect_le fun a => ?_
    calc |exitReward G s₀ i a + stayProb G s₀ a * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h)|
        ≤ |exitReward G s₀ i a| + |stayProb G s₀ a * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h)| :=
          abs_add_le _ _
      _ = |exitReward G s₀ i a| +
            stayProb G s₀ a * |treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h)| := by
          rw [abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ a)]
      _ ≤ exitProb G s₀ a * G.payoffBound + stayProb G s₀ a * G.payoffBound :=
          add_le_add (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i a)
            (mul_le_mul_of_nonneg_left (abs_treePayoff_le G s₀ row hℓ k _)
              (stayProb_nonneg G s₀ a))
      _ = (stayProb G s₀ a + exitProb G s₀ a) * G.payoffBound := by ring
      _ = G.payoffBound := by rw [stayProb_add_exitProb, one_mul]

/-- **Cardozo Section 2 Deviator Identification Lemma (Abstract Finite-Leaf Version):**
Given finite leaves `L`, compliance leaf mass `ν : L → ℝ` with `∑ ν = b`, finite pure plan sets
`P i`, and single-deviator leaf masses `νDev i p s` satisfying the product identity
`νDev i p s * νDev j q s = ν s * νPair s` (for `i ≠ j`, with `∑ νPair ≤ 1`), there exists a
deterministic blame assignment `blame : L → I` whose misidentified mass under every player `i`
and every pure plan `p : P i` is at most `2 * Real.sqrt b`. -/
theorem deviator_identification_bound
    [Nonempty I]
    {L : Type} [Fintype L] [DecidableEq L]
    (ν : L → ℝ) (hν_nn : ∀ s, 0 ≤ ν s)
    (P : I → Type) [∀ i, Fintype (P i)]
    (νDev : (i : I) → P i → L → ℝ) (hDev_nn : ∀ i p s, 0 ≤ νDev i p s)
    (hPair : ∀ (i j : I), i ≠ j → ∀ (p : P i) (q : P j),
      ∃ νPair : L → ℝ, (∀ s, 0 ≤ νPair s) ∧ (∑ s : L, νPair s ≤ 1) ∧
        ∀ s : L, νDev i p s * νDev j q s = ν s * νPair s) :
    ∃ blame : L → I, ∀ (i : I) (p : P i),
      ∑ s : L, (if blame s ≠ i then νDev i p s else 0) ≤
        2 * Real.sqrt (∑ s : L, ν s) := by
  classical
  let b : ℝ := ∑ s : L, ν s
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun s _ => hν_nn s
  let PairIdx := Σ i : I, P i
  -- Step 1: Existence of a randomized blame `δ : L → I → ℝ` with error `≤ √b` via Hahn--Banach.
  let RandBlame : Set (L → I → ℝ) :=
    {δ | (∀ s i, 0 ≤ δ s i) ∧ (∀ s, ∑ i : I, δ s i = 1)}
  let errMap : (L → I → ℝ) → PairIdx → ℝ := fun δ k =>
    ∑ s : L, (1 - δ s k.1) * νDev k.1 k.2 s
  have hRand_comp : IsCompact RandBlame := by
    let Box : Set (L → I → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hBox : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hSub : RandBlame ⊆ Box := fun δ hδ s _ i _ =>
      ⟨hδ.1 s i, by
        have hle := Finset.single_le_sum (fun j _ => hδ.1 s j) (Finset.mem_univ i)
        linarith [hδ.2 s]⟩
    have hClosed : IsClosed RandBlame := by
      have h1 : IsClosed {δ : L → I → ℝ | ∀ s i, 0 ≤ δ s i} := by
        have heq : {δ : L → I → ℝ | ∀ s i, 0 ≤ δ s i} =
            ⋂ s : L, ⋂ i : I, {δ | 0 ≤ δ s i} := by ext δ; simp
        rw [heq]
        exact isClosed_iInter fun s => isClosed_iInter fun i =>
          isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply s))
      have h2 : IsClosed {δ : L → I → ℝ | ∀ s, ∑ i : I, δ s i = 1} := by
        have heq : {δ : L → I → ℝ | ∀ s, ∑ i : I, δ s i = 1} =
            ⋂ s : L, {δ | ∑ i : I, δ s i = 1} := by ext δ; simp
        rw [heq]
        refine isClosed_iInter fun s => isClosed_eq ?_ continuous_const
        have hsc : ∀ (u : Finset I), Continuous fun δ : L → I → ℝ => ∑ i ∈ u, δ s i := by
          intro u
          induction u using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert i u hi ih =>
            simp_rw [Finset.sum_insert hi]
            have h1 : Continuous fun δ : L → I → ℝ => δ s i :=
              (continuous_apply i).comp (continuous_apply s)
            exact h1.add ih
        exact hsc Finset.univ
      exact h1.inter h2
    exact hBox.of_isClosed_subset hClosed hSub
  have hRand_conv : Convex ℝ RandBlame := by
    intro δ₁ h₁ δ₂ h₂ a b' ha hb' hab
    refine ⟨fun s i => add_nonneg (mul_nonneg ha (h₁.1 s i)) (mul_nonneg hb' (h₂.1 s i)),
      fun s => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁.2 s, h₂.2 s]
    linarith
  have herr_cont : Continuous errMap := by
    refine continuous_pi fun k => ?_
    have hsc : ∀ (u : Finset L), Continuous fun δ : L → I → ℝ =>
        ∑ s ∈ u, (1 - δ s k.1) * νDev k.1 k.2 s := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert s u hs ih =>
        simp_rw [Finset.sum_insert hs]
        have h0 : Continuous fun δ : L → I → ℝ => δ s k.1 :=
          (continuous_apply k.1).comp (continuous_apply s)
        have h1 : Continuous fun δ : L → I → ℝ => (1 - δ s k.1) * νDev k.1 k.2 s :=
          (continuous_const.sub h0).mul continuous_const
        exact h1.add ih
    exact hsc Finset.univ
  let K : Set (PairIdx → ℝ) := errMap '' RandBlame
  let Q : Set (PairIdx → ℝ) := {v : PairIdx → ℝ | ∀ k : PairIdx, v k ≤ Real.sqrt b}
  have hK_comp : IsCompact K := hRand_comp.image herr_cont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨δ₁, h₁, rfl⟩ _ ⟨δ₂, h₂, rfl⟩ a b' ha hb' hab
    refine ⟨a • δ₁ + b' • δ₂, hRand_conv h₁ h₂ ha hb' hab, ?_⟩
    ext k
    dsimp only [errMap]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by
      have h1 : 1 - (a * δ₁ s k.1 + b' * δ₂ s k.1) =
          a * (1 - δ₁ s k.1) + b' * (1 - δ₂ s k.1) := by
        linear_combination -hab
      rw [h1]; ring
  have hQ_conv : Convex ℝ Q := by
    intro v₁ h₁ v₂ h₂ a b' ha hb' hab k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * v₁ k + b' * v₂ k
        ≤ a * Real.sqrt b + b' * Real.sqrt b :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁ k) ha) (mul_le_mul_of_nonneg_left (h₂ k) hb')
      _ = (a + b') * Real.sqrt b := by ring
      _ = Real.sqrt b := by rw [hab, one_mul]
  have hQ_closed : IsClosed Q := by
    have heq : Q = ⋂ k : PairIdx, {v : PairIdx → ℝ | v k ≤ Real.sqrt b} := by ext v; simp [Q]
    rw [heq]
    exact isClosed_iInter fun k => isClosed_le (continuous_apply k) continuous_const
  have hnot_disj : ¬ Disjoint K Q := by
    intro hDisj
    obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hQ_conv hQ_closed hDisj
    let w : PairIdx → ℝ := fun k => -f (Pi.single k 1)
    have hf_eq : ∀ y : PairIdx → ℝ, f y = -∑ k : PairIdx, w k * y k := by
      intro y
      have hy : y = ∑ k : PairIdx, y k • Pi.single k (1 : ℝ) := by
        ext k'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [w]
      ring
    have hw_nn : ∀ k : PairIdx, 0 ≤ w k := by
      intro k
      by_contra hneg
      have hlt : w k < 0 := not_le.mp hneg
      let base : PairIdx → ℝ := fun _ => Real.sqrt b
      let r : ℝ := (f base - v + 1) / (-w k)
      have hbaseQ : base ∈ Q := fun _ => le_rfl
      have hfv_base : v < f base := hfv base hbaseQ
      have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
      let y : PairIdx → ℝ := base - r • Pi.single k 1
      have hyQ : y ∈ Q := by
        intro k'
        dsimp only [y, base]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs
        · linarith
        · linarith
      have hfv_y := hfv y hyQ
      have hfy : f y = f base + r * w k := by
        dsimp only [y]
        rw [map_sub, map_smul, smul_eq_mul]
        dsimp only [w]
        ring
      have hcalc : r * w k = -(f base - v + 1) := by
        dsimp only [r]
        have hne : -w k ≠ 0 := by linarith
        have := div_mul_cancel₀ (f base - v + 1) hne
        linarith
      linarith
    -- For every `δ ∈ RandBlame`, `∑ k, w k * errMap δ k > W * √b`.
    let W : ℝ := ∑ k : PairIdx, w k
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun k _ => hw_nn k
    have hstrict : ∀ δ ∈ RandBlame, W * Real.sqrt b < ∑ k : PairIdx, w k * errMap δ k := by
      intro δ hδ
      have h1 := hfu (errMap δ) ⟨δ, hδ, rfl⟩
      have h2 := hfv (fun _ => Real.sqrt b) (fun _ => le_rfl)
      rw [hf_eq] at h1 h2
      have hsum_base : ∑ k : PairIdx, w k * Real.sqrt b = W * Real.sqrt b := by
        rw [← Finset.sum_mul]
      rw [hsum_base] at h2
      linarith
    -- Choose optimal deterministic blame `iStar s` maximizing `m s i = ∑ p, w ⟨i, p⟩ * νDev i p s`.
    let m : L → I → ℝ := fun s i => ∑ p : P i, w ⟨i, p⟩ * νDev i p s
    have hm_nn : ∀ s i, 0 ≤ m s i := fun s i =>
      Finset.sum_nonneg fun p _ => mul_nonneg (hw_nn ⟨i, p⟩) (hDev_nn i p s)
    let iStar : L → I := fun s =>
      (Finset.exists_max_image Finset.univ (m s) Finset.univ_nonempty).choose
    have hiStar_max : ∀ s i, m s i ≤ m s (iStar s) := fun s i =>
      (Finset.exists_max_image Finset.univ (m s) Finset.univ_nonempty).choose_spec.2
        i (Finset.mem_univ i)
    let δStar : L → I → ℝ := fun s i => if i = iStar s then 1 else 0
    have hδStar_mem : δStar ∈ RandBlame := by
      refine ⟨fun s i => by dsimp only [δStar]; split_ifs <;> norm_num, fun s => ?_⟩
      dsimp only [δStar]
      rw [Finset.sum_eq_single (iStar s)]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    let S : L → ℝ := fun s => ∑ i ∈ Finset.univ.erase (iStar s), m s i
    have hS_nn : ∀ s, 0 ≤ S s := fun s => Finset.sum_nonneg fun i _ => hm_nn s i
    have hobj_eq : ∑ k : PairIdx, w k * errMap δStar k = ∑ s : L, S s := by
      dsimp only [errMap]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_sigma]
      have hterm : ∀ i : I,
          (∑ p : P i, w ⟨i, p⟩ * ((1 - δStar s i) * νDev i p s)) =
            if i = iStar s then 0 else m s i := by
        intro i
        dsimp only [δStar, m]
        split_ifs
        · simp
        · simp only [sub_zero, one_mul]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (iStar s))]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    -- Key leaf-wise inequality: `(S s)^2 ≤ ∑ i, ∑ j ∈ univ.erase i, m s i * m s j`.
    have hS_sq_le : ∀ s : L, (S s) ^ 2 ≤
        ∑ i : I, ∑ j ∈ Finset.univ.erase i, m s i * m s j := by
      intro s
      let E : Finset I := Finset.univ.erase (iStar s)
      have hSq : (S s) ^ 2 = ∑ i ∈ E, m s i * m s i +
          ∑ i ∈ E, ∑ j ∈ E.erase i, m s i * m s j := by
        dsimp only [S, E]
        rw [sq, Finset.sum_mul]
        have hsplit : ∀ i ∈ E, m s i * ∑ j ∈ E, m s j =
            m s i * m s i + ∑ j ∈ E.erase i, m s i * m s j := by
          intro i hi
          rw [Finset.mul_sum, ← Finset.add_sum_erase E _ hi]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hdiag : ∑ i ∈ E, m s i * m s i ≤ ∑ i ∈ E, m s (iStar s) * m s i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hiStar_max s i) (hm_nn s i)
      have hrhs_decomp :
          ∑ i : I, ∑ j ∈ Finset.univ.erase i, m s i * m s j =
            (∑ j ∈ E, m s (iStar s) * m s j) +
            ∑ i ∈ E, (m s i * m s (iStar s) + ∑ j ∈ E.erase i, m s i * m s j) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (iStar s))]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : iStar s ≠ i := Ne.symm (Finset.ne_of_mem_erase hi)
        have hmem : iStar s ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hmem]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]
        tauto
      have hextra_nn : 0 ≤ ∑ i ∈ E, m s i * m s (iStar s) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hm_nn s i) (hm_nn s (iStar s))
      rw [hSq, hrhs_decomp, Finset.sum_add_distrib]
      linarith
    -- Substitute the product identity `νDev i p s * νDev j q s = ν s * νPair s`.
    choose νPair hPair_nn hPair_sum hPair_eq using hPair
    let V' : L → ℝ := fun s =>
      ∑ i : I, ∑ j : I,
        if hij : i ≠ j then
          ∑ p : P i, ∑ q : P j, w ⟨i, p⟩ * w ⟨j, q⟩ * νPair i j hij p q s
        else 0
    have hV'_nn : ∀ s, 0 ≤ V' s := fun s =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs with hij
        · exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
            mul_nonneg (mul_nonneg (hw_nn _) (hw_nn _)) (hPair_nn i j hij p q s)
        · exact le_rfl
    have hS_sq_le_νV : ∀ s : L, (S s) ^ 2 ≤ ν s * V' s := by
      intro s
      refine le_trans (hS_sq_le s) (le_of_eq ?_)
      dsimp only [V']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp only [hij, not_false_eq_true, ↓reduceDIte]
      dsimp only [m]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have heq := hPair_eq i j hij p q s
      linear_combination (w ⟨i, p⟩ * w ⟨j, q⟩) * heq
    have hsum_V'_le : ∑ s : L, V' s ≤ W ^ 2 := by
      dsimp only [V']
      rw [Finset.sum_comm]
      calc ∑ i : I, ∑ s : L, ∑ j : I,
              (if hij : i ≠ j then
                ∑ p : P i, ∑ q : P j, w ⟨i, p⟩ * w ⟨j, q⟩ * νPair i j hij p q s
              else 0)
          = ∑ i : I, ∑ j : I,
              (if hij : i ≠ j then
                ∑ p : P i, ∑ q : P j, w ⟨i, p⟩ * w ⟨j, q⟩ * ∑ s : L, νPair i j hij p q s
              else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hij
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← Finset.mul_sum]
            · simp
        _ ≤ ∑ i : I, ∑ j : I, (∑ p : P i, w ⟨i, p⟩) * (∑ q : P j, w ⟨j, q⟩) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs with hij
            · rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun q _ => ?_
              have hnn := mul_nonneg (hw_nn ⟨i, p⟩) (hw_nn ⟨j, q⟩)
              nlinarith [hPair_sum i j hij p q]
            · exact mul_nonneg (Finset.sum_nonneg fun p _ => hw_nn _)
                (Finset.sum_nonneg fun q _ => hw_nn _)
        _ = W ^ 2 := by
            dsimp only [W]
            rw [Fintype.sum_sigma, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    -- Apply Cauchy--Schwarz across leaves `s : L`.
    have hCS : (∑ s : L, S s) ^ 2 ≤ b * W ^ 2 := by
      have hS_le_sqrt : ∀ s : L, S s ≤ Real.sqrt (ν s) * Real.sqrt (V' s) := by
        intro s
        rw [← Real.sqrt_mul (hν_nn s)]
        exact Real.le_sqrt_of_sq_le (hS_sq_le_νV s)
      have hsum_le : ∑ s : L, S s ≤ ∑ s : L, Real.sqrt (ν s) * Real.sqrt (V' s) :=
        Finset.sum_le_sum fun s _ => hS_le_sqrt s
      have hsum_nn : 0 ≤ ∑ s : L, S s := Finset.sum_nonneg fun s _ => hS_nn s
      calc (∑ s : L, S s) ^ 2
          ≤ (∑ s : L, Real.sqrt (ν s) * Real.sqrt (V' s)) ^ 2 :=
            pow_le_pow_left₀ hsum_nn hsum_le 2
        _ ≤ (∑ s : L, (Real.sqrt (ν s)) ^ 2) * (∑ s : L, (Real.sqrt (V' s)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = b * ∑ s : L, V' s := by
            congr 1
            · exact Finset.sum_congr rfl fun s _ => Real.sq_sqrt (hν_nn s)
            · exact Finset.sum_congr rfl fun s _ => Real.sq_sqrt (hV'_nn s)
        _ ≤ b * W ^ 2 := mul_le_mul_of_nonneg_left hsum_V'_le hb_nn
    have hsum_le_W : ∑ s : L, S s ≤ W * Real.sqrt b := by
      have h1 : (∑ s : L, S s) ^ 2 ≤ (W * Real.sqrt b) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hb_nn]
        linarith
      have h2 := Real.le_sqrt_of_sq_le h1
      rwa [Real.sqrt_sq (mul_nonneg hW_nn (Real.sqrt_nonneg b))] at h2
    have hgt := hstrict δStar hδStar_mem
    rw [hobj_eq] at hgt
    linarith
  -- Step 2: Extract randomized `δ ∈ RandBlame` with `errMap δ k ≤ √b`, then round.
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨_, ⟨δ, hδ_mem, rfl⟩, hδ_le⟩ := hnot_disj
  let blame : L → I := fun s =>
    (Finset.exists_max_image Finset.univ (δ s) Finset.univ_nonempty).choose
  have hblame_max : ∀ s i, δ s i ≤ δ s (blame s) := fun s i =>
    (Finset.exists_max_image Finset.univ (δ s) Finset.univ_nonempty).choose_spec.2
      i (Finset.mem_univ i)
  refine ⟨blame, fun i p => ?_⟩
  have hround : ∀ s : L,
      (if blame s ≠ i then νDev i p s else 0) ≤ 2 * ((1 - δ s i) * νDev i p s) := by
    intro s
    split_ifs with hne
    · have hpair_le : δ s i + δ s (blame s) ≤ 1 := by
        have hsub : ({i, blame s} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hδ_mem.1 s j
        rw [Finset.sum_pair (Ne.symm hne), hδ_mem.2 s] at hsum
        exact hsum
      have hhalf : δ s i ≤ 1 / 2 := by linarith [hblame_max s i]
      nlinarith [hDev_nn i p s]
    · have hle1 : δ s i ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => hδ_mem.1 s j) (Finset.mem_univ i)
        linarith [hδ_mem.2 s]
      nlinarith [hDev_nn i p s]
  calc ∑ s : L, (if blame s ≠ i then νDev i p s else 0)
      ≤ ∑ s : L, 2 * ((1 - δ s i) * νDev i p s) := Finset.sum_le_sum fun s _ => hround s
    _ = 2 * errMap δ ⟨i, p⟩ := by rw [← Finset.mul_sum]
    _ ≤ 2 * Real.sqrt b := mul_le_mul_of_nonneg_left (hδ_le ⟨i, p⟩) (by norm_num)

/-- Forward live history obtained by appending `k` live joint actions `s 0, ..., s (k-1)` to `h`. -/
def leafHistFrom (s₀ : S) : History A → (k : ℕ) → (Fin k → JointAction A s₀) → History A
  | h, 0, _ => h
  | h, k + 1, s => leafHistFrom s₀ (⟨s₀, s 0⟩ :: h) k (Fin.tail s)

lemma leafHistFrom_length (s₀ : S) :
    ∀ (k : ℕ) (h : History A) (s : Fin k → JointAction A s₀),
      (leafHistFrom s₀ h k s).length = h.length + k
  | 0, h, _ => by simp [leafHistFrom]
  | k + 1, h, s => by
    simp only [leafHistFrom, leafHistFrom_length s₀ k, List.length_cons]
    omega

lemma leafHistFrom_inj (s₀ : S) :
    ∀ (k : ℕ) (h₁ h₂ : History A) (s₁ s₂ : Fin k → JointAction A s₀),
      leafHistFrom s₀ h₁ k s₁ = leafHistFrom s₀ h₂ k s₂ → h₁ = h₂ ∧ s₁ = s₂
  | 0, h₁, h₂, s₁, s₂, heq => ⟨heq, funext fun x => Fin.elim0 x⟩
  | k + 1, h₁, h₂, s₁, s₂, heq => by
    have ih := leafHistFrom_inj s₀ k (⟨s₀, s₁ 0⟩ :: h₁) (⟨s₀, s₂ 0⟩ :: h₂)
      (Fin.tail s₁) (Fin.tail s₂) heq
    have hcons := List.cons.inj ih.1
    have h0 : s₁ 0 = s₂ 0 := eq_of_heq (Sigma.mk.inj hcons.1).2
    refine ⟨hcons.2, funext fun j => ?_⟩
    refine Fin.cases h0 (fun j' => ?_) j
    exact congrFun ih.2 j'

/-- Finite type of pure contingent depth-`k` plans for player `i` on live histories. -/
def PurePlan (A : S → I → Type) (s₀ : S) (i : I) : ℕ → Type
  | 0 => PUnit
  | k + 1 => A s₀ i × (JointAction A s₀ → PurePlan A s₀ i k)

noncomputable instance instFintypePurePlan (s₀ : S) (i : I) :
    ∀ k : ℕ, Fintype (PurePlan A s₀ i k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 => by
    classical
    letI : Fintype (PurePlan A s₀ i k) := instFintypePurePlan s₀ i k
    exact inferInstanceAs (Fintype (A s₀ i × (JointAction A s₀ → PurePlan A s₀ i k)))

/-- Compliance probability of reaching live leaf `s : Fin k → JointAction A s₀` from `h`. -/
def leafMass (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) :
    (k : ℕ) → History A → (Fin k → JointAction A s₀) → ℝ
  | 0, _, _ => 1
  | k + 1, h, s =>
    (FinDist.productD (row h)).pmf (s 0) * stayProb G s₀ (s 0) *
      leafMass G s₀ row k (⟨s₀, s 0⟩ :: h) (Fin.tail s)

/-- Single-player pure-plan deviation reach probability of live leaf `s`. -/
def leafMassDev (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I) :
    (k : ℕ) → PurePlan A s₀ i k → History A → (Fin k → JointAction A s₀) → ℝ
  | 0, _, _, _ => 1
  | k + 1, (a, next), h, s =>
    (FinDist.productD (soloRow (row h) i a)).pmf (s 0) * stayProb G s₀ (s 0) *
      leafMassDev G s₀ row i k (next (s 0)) (⟨s₀, s 0⟩ :: h) (Fin.tail s)

/-- Two-player pure-plan deviation reach probability of live leaf `s` (`i ≠ j`). -/
def leafMassPair (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i j : I) :
    (k : ℕ) → PurePlan A s₀ i k → PurePlan A s₀ j k →
      History A → (Fin k → JointAction A s₀) → ℝ
  | 0, _, _, _, _ => 1
  | k + 1, (ai, ni), (aj, nj), h, s =>
    (FinDist.productD (soloRow (soloRow (row h) i ai) j aj)).pmf (s 0) * stayProb G s₀ (s 0) *
      leafMassPair G s₀ row i j k (ni (s 0)) (nj (s 0)) (⟨s₀, s 0⟩ :: h) (Fin.tail s)

lemma leafMass_nonneg (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) :
    ∀ (k : ℕ) (h : History A) (s : Fin k → JointAction A s₀), 0 ≤ leafMass G s₀ row k h s
  | 0, _, _ => zero_le_one
  | k + 1, h, _ =>
    mul_nonneg (mul_nonneg ((FinDist.productD (row h)).nonneg _) (stayProb_nonneg G s₀ _))
      (leafMass_nonneg G s₀ row k _ _)

lemma leafMassDev_nonneg (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I) :
    ∀ (k : ℕ) (p : PurePlan A s₀ i k) (h : History A) (s : Fin k → JointAction A s₀),
      0 ≤ leafMassDev G s₀ row i k p h s
  | 0, _, _, _ => zero_le_one
  | k + 1, (a, _), h, _ =>
    mul_nonneg
      (mul_nonneg ((FinDist.productD (soloRow (row h) i a)).nonneg _) (stayProb_nonneg G s₀ _))
      (leafMassDev_nonneg G s₀ row i k _ _ _)

lemma leafMassPair_nonneg (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i j : I) :
    ∀ (k : ℕ) (p : PurePlan A s₀ i k) (q : PurePlan A s₀ j k) (h : History A)
      (s : Fin k → JointAction A s₀), 0 ≤ leafMassPair G s₀ row i j k p q h s
  | 0, _, _, _, _ => zero_le_one
  | k + 1, (ai, _), (aj, _), h, _ =>
    mul_nonneg
      (mul_nonneg ((FinDist.productD (soloRow (soloRow (row h) i ai) j aj)).nonneg _)
        (stayProb_nonneg G s₀ _))
      (leafMassPair_nonneg G s₀ row i j k _ _ _ _)

/-- Helper splitting a sum over `Fin (k + 1) → α` into `α × (Fin k → α)`. -/
private lemma sum_fin_succ_fun {α : Type} [Fintype α] (k : ℕ)
    (F : (Fin (k + 1) → α) → ℝ) :
    (∑ s : Fin (k + 1) → α, F s) =
      ∑ a : α, ∑ s' : Fin k → α, F (Fin.cons a s') := by
  let e : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun s => (s 0, Fin.tail s)
      left_inv := fun ⟨a, s'⟩ => by ext <;> simp [Fin.tail]
      right_inv := fun s => by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp [Fin.tail] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

lemma sum_leafMass_eq_treeStayProb (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) :
    ∀ (k : ℕ) (h : History A),
      (∑ s : Fin k → JointAction A s₀, leafMass G s₀ row k h s) = treeStayProb G s₀ row k h
  | 0, h => by simp [leafMass, treeStayProb]
  | k + 1, h => by
    rw [sum_fin_succ_fun]
    unfold treeStayProb FinDist.expect
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [leafMass, Fin.cons_zero, Fin.tail_cons]
    rw [← Finset.mul_sum, sum_leafMass_eq_treeStayProb G s₀ row k (⟨s₀, a⟩ :: h)]
    ring

lemma sum_leafMassPair_le_one (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i j : I) :
    ∀ (k : ℕ) (p : PurePlan A s₀ i k) (q : PurePlan A s₀ j k) (h : History A),
      (∑ s : Fin k → JointAction A s₀, leafMassPair G s₀ row i j k p q h s) ≤ 1
  | 0, _, _, _ => by simp [leafMassPair]
  | k + 1, (ai, ni), (aj, nj), h => by
    rw [sum_fin_succ_fun]
    let d := FinDist.productD (soloRow (soloRow (row h) i ai) j aj)
    calc ∑ a : JointAction A s₀, ∑ s' : Fin k → JointAction A s₀,
            leafMassPair G s₀ row i j (k + 1) (ai, ni) (aj, nj) h (Fin.cons a s')
        = ∑ a : JointAction A s₀, d.pmf a * (stayProb G s₀ a *
            ∑ s' : Fin k → JointAction A s₀,
              leafMassPair G s₀ row i j k (ni a) (nj a) (⟨s₀, a⟩ :: h) s') := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [leafMassPair, Fin.cons_zero, Fin.tail_cons]
          rw [← Finset.mul_sum]
          ring
      _ ≤ ∑ a : JointAction A s₀, d.pmf a * 1 := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (d.nonneg a)
          have h1 := stayProb_le_one G s₀ a
          have h2 := sum_leafMassPair_le_one G s₀ row i j k (ni a) (nj a) (⟨s₀, a⟩ :: h)
          have hnn : 0 ≤ ∑ s', leafMassPair G s₀ row i j k (ni a) (nj a) (⟨s₀, a⟩ :: h) s' :=
            Finset.sum_nonneg fun s' _ => leafMassPair_nonneg G s₀ row i j k _ _ _ _
          nlinarith [stayProb_nonneg G s₀ a]
      _ = 1 := by simp only [mul_one, d.sum_one]

/-- One-step algebraic product identity `ν_i(b) ν_j(b) = ν(b) ν_{ij}(b)` for `i ≠ j`. -/
lemma productD_solo_mul_solo (s₀ : S) (x : MixedRow A s₀) {i j : I} (hij : i ≠ j)
    (ai : A s₀ i) (aj : A s₀ j) (b : JointAction A s₀) :
    (FinDist.productD (soloRow x i ai)).pmf b * (FinDist.productD (soloRow x j aj)).pmf b =
      (FinDist.productD x).pmf b *
        (FinDist.productD (soloRow (soloRow x i ai) j aj)).pmf b := by
  unfold FinDist.productD soloRow
  dsimp only
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · subst hki
    simp [Function.update_self, Function.update_of_ne hij, mul_comm]
  · by_cases hkj : k = j
    · subst hkj
      simp [Function.update_self, Function.update_of_ne (Ne.symm hij)]
    · simp [Function.update_of_ne hki, Function.update_of_ne hkj]

/-- Multi-step algebraic product identity along depth-`k` live leaves:
`leafMassDev i p s * leafMassDev j q s = leafMass s * leafMassPair i j p q s`. -/
lemma leafMassDev_mul_leafMassDev (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀)
    {i j : I} (hij : i ≠ j) :
    ∀ (k : ℕ) (p : PurePlan A s₀ i k) (q : PurePlan A s₀ j k) (h : History A)
      (s : Fin k → JointAction A s₀),
      leafMassDev G s₀ row i k p h s * leafMassDev G s₀ row j k q h s =
        leafMass G s₀ row k h s * leafMassPair G s₀ row i j k p q h s
  | 0, _, _, _, _ => by simp [leafMassDev, leafMass, leafMassPair]
  | k + 1, (ai, ni), (aj, nj), h, s => by
    simp only [leafMassDev, leafMass, leafMassPair]
    have hstep := productD_solo_mul_solo s₀ (row h) hij ai aj (s 0)
    have hih := leafMassDev_mul_leafMassDev G s₀ row hij k (ni (s 0)) (nj (s 0))
      (⟨s₀, s 0⟩ :: h) (Fin.tail s)
    calc (FinDist.productD (soloRow (row h) i ai)).pmf (s 0) * stayProb G s₀ (s 0) *
            leafMassDev G s₀ row i k (ni (s 0)) (⟨s₀, s 0⟩ :: h) (Fin.tail s) *
          ((FinDist.productD (soloRow (row h) j aj)).pmf (s 0) * stayProb G s₀ (s 0) *
            leafMassDev G s₀ row j k (nj (s 0)) (⟨s₀, s 0⟩ :: h) (Fin.tail s))
        = ((FinDist.productD (soloRow (row h) i ai)).pmf (s 0) *
            (FinDist.productD (soloRow (row h) j aj)).pmf (s 0)) *
          (stayProb G s₀ (s 0) * stayProb G s₀ (s 0)) *
          (leafMassDev G s₀ row i k (ni (s 0)) (⟨s₀, s 0⟩ :: h) (Fin.tail s) *
            leafMassDev G s₀ row j k (nj (s 0)) (⟨s₀, s 0⟩ :: h) (Fin.tail s)) := by ring
      _ = ((FinDist.productD (row h)).pmf (s 0) *
            (FinDist.productD (soloRow (soloRow (row h) i ai) j aj)).pmf (s 0)) *
          (stayProb G s₀ (s 0) * stayProb G s₀ (s 0)) *
          (leafMass G s₀ row k (⟨s₀, s 0⟩ :: h) (Fin.tail s) *
            leafMassPair G s₀ row i j k (ni (s 0)) (nj (s 0)) (⟨s₀, s 0⟩ :: h) (Fin.tail s)) := by
          rw [hstep, hih]
      _ = _ := by ring

/-- Behavioral expectation of a leaf function `w` under a behavioral deviation `τ : Strategy A i`
against public tree `row` over `k` live stages. -/
def behLeafExpect (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I)
    (τ : Strategy A i) :
    (k : ℕ) → History A → ((Fin k → JointAction A s₀) → ℝ) → ℝ
  | 0, _, w => w Fin.elim0
  | k + 1, h, w =>
    (τ h s₀).expect fun a =>
      (FinDist.productD (soloRow (row h) i a)).expect fun b =>
        stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' => w (Fin.cons b s'))

lemma behLeafExpect_le_const (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I)
    (τ : Strategy A i) :
    ∀ (k : ℕ) (h : History A) (w : (Fin k → JointAction A s₀) → ℝ) (c : ℝ),
      0 ≤ c → (∀ s, w s ≤ c) → behLeafExpect G s₀ row i τ k h w ≤ c
  | 0, _, w, c, _, hw => hw Fin.elim0
  | k + 1, h, w, c, hc, hw => by
    unfold behLeafExpect
    refine (τ h s₀).expect_le_const fun a => (FinDist.productD _).expect_le_const fun b => ?_
    have hih := behLeafExpect_le_const G s₀ row i τ k (⟨s₀, b⟩ :: h)
      (fun s' => w (Fin.cons b s')) c hc fun s' => hw (Fin.cons b s')
    calc stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) _
        ≤ stayProb G s₀ b * c := mul_le_mul_of_nonneg_left hih (stayProb_nonneg G s₀ b)
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right (stayProb_le_one G s₀ b) hc
      _ = c := one_mul c

lemma behLeafExpect_add (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I)
    (τ : Strategy A i) :
    ∀ (k : ℕ) (h : History A) (w₁ w₂ : (Fin k → JointAction A s₀) → ℝ),
      behLeafExpect G s₀ row i τ k h (fun s => w₁ s + w₂ s) =
        behLeafExpect G s₀ row i τ k h w₁ + behLeafExpect G s₀ row i τ k h w₂
  | 0, _, _, _ => rfl
  | k + 1, h, w₁, w₂ => by
    unfold behLeafExpect
    have hstep : ∀ a : A s₀ i,
        (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
          stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h)
            (fun s' => w₁ (Fin.cons b s') + w₂ (Fin.cons b s'))) =
        (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
          stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h)
            (fun s' => w₁ (Fin.cons b s'))) +
        (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
          stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h)
            (fun s' => w₂ (Fin.cons b s'))) := by
      intro a
      rw [← FinDist.expect_add]
      refine FinDist.expect_congr _ fun b => ?_
      rw [behLeafExpect_add G s₀ row i τ k, mul_add]
    rw [FinDist.expect_congr _ hstep, FinDist.expect_add]

lemma behLeafExpect_mul_const (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I)
    (τ : Strategy A i) (c : ℝ) :
    ∀ (k : ℕ) (h : History A) (w : (Fin k → JointAction A s₀) → ℝ),
      behLeafExpect G s₀ row i τ k h (fun s => c * w s) =
        c * behLeafExpect G s₀ row i τ k h w
  | 0, _, _ => rfl
  | k + 1, h, w => by
    unfold behLeafExpect
    have hstep : ∀ a : A s₀ i,
        (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
          stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h)
            (fun s' => c * w (Fin.cons b s'))) =
        c * (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
          stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h)
            (fun s' => w (Fin.cons b s'))) := by
      intro a
      rw [← FinDist.expect_mul_const]
      refine FinDist.expect_congr _ fun b => ?_
      rw [behLeafExpect_mul_const G s₀ row i τ c k]; ring
    rw [FinDist.expect_congr _ hstep, FinDist.expect_mul_const]

lemma behLeafExpect_mono (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (i : I)
    (τ : Strategy A i) :
    ∀ (k : ℕ) (h : History A) {w₁ w₂ : (Fin k → JointAction A s₀) → ℝ},
      (∀ s, w₁ s ≤ w₂ s) →
      behLeafExpect G s₀ row i τ k h w₁ ≤ behLeafExpect G s₀ row i τ k h w₂
  | 0, _, _, _, hw => hw Fin.elim0
  | k + 1, h, w₁, w₂, hw => by
    unfold behLeafExpect
    refine FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun b =>
      mul_le_mul_of_nonneg_left
        (behLeafExpect_mono G s₀ row i τ k (⟨s₀, b⟩ :: h) fun s' => hw (Fin.cons b s'))
        (stayProb_nonneg G s₀ b)

/-- Every behavioral strategy `τ`'s expected leaf score `behLeafExpect` is dominated by some
deterministic contingent plan `p : PurePlan A s₀ i k`. -/
lemma exists_purePlan_ge_behLeafExpect (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀)
    (i : I) (τ : Strategy A i) :
    ∀ (k : ℕ) (h : History A) (w : (Fin k → JointAction A s₀) → ℝ),
      ∃ p : PurePlan A s₀ i k,
        behLeafExpect G s₀ row i τ k h w ≤
          ∑ s : Fin k → JointAction A s₀, leafMassDev G s₀ row i k p h s * w s
  | 0, h, w => by
    refine ⟨PUnit.unit, ?_⟩
    have hfin : (Finset.univ : Finset (Fin 0 → JointAction A s₀)) = {Fin.elim0} := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext x
      exact Fin.elim0 x
    simp only [behLeafExpect, leafMassDev, one_mul, hfin, Finset.sum_singleton]
    exact le_rfl
  | k + 1, h, w => by
    choose next hnext using fun b : JointAction A s₀ =>
      exists_purePlan_ge_behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' => w (Fin.cons b s'))
    let score : A s₀ i → ℝ := fun a =>
      (FinDist.productD (soloRow (row h) i a)).expect fun b =>
        stayProb G s₀ b *
          ∑ s' : Fin k → JointAction A s₀,
            leafMassDev G s₀ row i k (next b) (⟨s₀, b⟩ :: h) s' * w (Fin.cons b s')
    obtain ⟨aStar, _, haMax⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
    refine ⟨(aStar, next), ?_⟩
    have h1 : behLeafExpect G s₀ row i τ (k + 1) h w ≤ score aStar := by
      unfold behLeafExpect
      refine (τ h s₀).expect_le_const fun a => le_trans ?_ (haMax a (Finset.mem_univ a))
      refine FinDist.expect_mono _ fun b =>
        mul_le_mul_of_nonneg_left (hnext b) (stayProb_nonneg G s₀ b)
    refine le_trans h1 (le_of_eq ?_)
    rw [sum_fin_succ_fun]
    dsimp only [score]
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [leafMassDev, Fin.cons_zero, Fin.tail_cons]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => by ring

/-- Behavioral profile executing public tree `row` for `h.length < d`, then identifying the
depth-`d` live leaf via `blame` and switching to `shiftProfile d (pun (blame s))`. -/
def treePunProfile [Nonempty I] (s₀ : S) (d : ℕ) (row : History A → MixedRow A s₀)
    (blame : (Fin d → JointAction A s₀) → I) (pun : I → Profile A) : Profile A :=
  fun i h s =>
    if h.length < d then
      if hs : s = s₀ then hs ▸ row h i
      else by classical exact FinDist.pure (Classical.arbitrary (A s i))
    else by
      classical
      let h₀ : History A := h.drop (h.length - d)
      exact if hex : ∃ lf : Fin d → JointAction A s₀, leafHistFrom s₀ [] d lf = h₀ then
        shiftProfile d (pun (blame hex.choose)) i h s
      else FinDist.pure (Classical.arbitrary (A s i))

/-- Once play reaches a live leaf `h₀ = leafHistFrom s₀ [] d lf` at depth `d`, `treePunProfile`
agrees with `shiftProfile d (pun (blame lf))` at every continuation `h' ++ h₀`. -/
lemma stage_update_treePunProfile_of_leaf [Nonempty I]
    (G : Game A) (s₀ : S) (d : ℕ) (row : History A → MixedRow A s₀)
    (blame : (Fin d → JointAction A s₀) → I) (pun : I → Profile A)
    (i : I) (τ : Strategy A i) (lf : Fin d → JointAction A s₀) :
    ∀ (t : ℕ) (h' : History A) (s : S),
      G.stage (Function.update (treePunProfile s₀ d row blame pun) i τ) i t
          (h' ++ leafHistFrom s₀ [] d lf) s =
        G.stage (Function.update (shiftProfile d (pun (blame lf))) i τ) i t
          (h' ++ leafHistFrom s₀ [] d lf) s := by
  have hlaw_eq : ∀ (h' : History A) (s : S),
      jointLaw (Function.update (treePunProfile s₀ d row blame pun) i τ)
          (h' ++ leafHistFrom s₀ [] d lf) s =
      jointLaw (Function.update (shiftProfile d (pun (blame lf))) i τ)
          (h' ++ leafHistFrom s₀ [] d lf) s := by
    intro h' s
    refine jointLaw_congr fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj, treePunProfile]
      have hlen : (h' ++ leafHistFrom s₀ [] d lf).length = h'.length + d := by
        rw [List.length_append, leafHistFrom_length, List.length_nil, zero_add]
      have hnotlt : ¬ (h' ++ leafHistFrom s₀ [] d lf).length < d := by omega
      have hdrop : (h' ++ leafHistFrom s₀ [] d lf).drop
          ((h' ++ leafHistFrom s₀ [] d lf).length - d) = leafHistFrom s₀ [] d lf := by
        have hsub : (h' ++ leafHistFrom s₀ [] d lf).length - d = h'.length := by omega
        rw [hsub, List.drop_left]
      have hex : ∃ lf' : Fin d → JointAction A s₀,
          leafHistFrom s₀ [] d lf' =
            (h' ++ leafHistFrom s₀ [] d lf).drop ((h' ++ leafHistFrom s₀ [] d lf).length - d) :=
        ⟨lf, hdrop.symm⟩
      simp only [hnotlt, ↓reduceIte, hex, ↓reduceDIte]
      have hchoose : hex.choose = lf := by
        have hspec : leafHistFrom s₀ [] d hex.choose = leafHistFrom s₀ [] d lf :=
          hex.choose_spec.trans hdrop
        exact (leafHistFrom_inj s₀ d [] [] hex.choose lf hspec).2
      rw [hchoose]
  intro t
  induction t with
  | zero =>
    intro h' s
    unfold Game.stage
    rw [hlaw_eq h' s]
  | succ k ih =>
    intro h' s
    rw [Game.stage_succ, Game.stage_succ, hlaw_eq h' s]
    refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
    exact ih (⟨s, a⟩ :: h') s'

/-- Compliance approximation along the first `k` live stages of a depth-`d` tree profile. -/
lemma abs_cumStage_tree_sub_treePayoff_le
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (d : ℕ) (row : History A → MixedRow A s₀) (σ : Profile A)
    (hRow : ∀ h : History A, h.length < d → jointLaw σ h s₀ = FinDist.productD (row h))
    {ℓ : I → ℝ} {i : I} (hℓ : |ℓ i| ≤ G.payoffBound) (m : ℕ) :
    ∀ (k : ℕ) (h : History A), h.length + k ≤ d →
      |cumStage G σ i (k + m) h s₀ - (m : ℝ) * treePayoff G s₀ row ℓ i k h| ≤
        (k : ℝ) * G.payoffBound +
          (m : ℝ) * (2 * G.payoffBound) * treeStayProb G s₀ row k h
  | 0, h, _ => by
    simp only [Nat.cast_zero, zero_mul, zero_add,
      treePayoff, treeAbsPayoff, treeStayProb, one_mul]
    have hm_abs : |(m : ℝ) * ℓ i| = (m : ℝ) * |ℓ i| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    calc |cumStage G σ i m h s₀ - (m : ℝ) * ℓ i|
        ≤ |cumStage G σ i m h s₀| + |(m : ℝ) * ℓ i| := abs_sub _ _
      _ = |cumStage G σ i m h s₀| + (m : ℝ) * |ℓ i| := by rw [hm_abs]
      _ ≤ (m : ℝ) * G.payoffBound + (m : ℝ) * G.payoffBound :=
          add_le_add (abs_cumStage_le G σ i m h s₀)
            (mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg m))
      _ = (m : ℝ) * (2 * G.payoffBound) * 1 := by ring
  | k + 1, h, hle => by
    have hlt : h.length < d := by omega
    have hidx : k + 1 + m = (k + m) + 1 := by omega
    rw [hidx, cumStage_succ_live hAbs, hRow h hlt, treePayoff_succ]
    have hsub_eq :
        (FinDist.productD (row h)).expect (fun a =>
          (G.stageGame s₀).payoff i a + ((k + m : ℕ) : ℝ) * exitReward G s₀ i a +
            stayProb G s₀ a * cumStage G σ i (k + m) (⟨s₀, a⟩ :: h) s₀) -
        (m : ℝ) * (FinDist.productD (row h)).expect (fun a =>
          exitReward G s₀ i a +
            stayProb G s₀ a * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h)) =
        (FinDist.productD (row h)).expect fun a =>
          (G.stageGame s₀).payoff i a + (k : ℝ) * exitReward G s₀ i a +
            stayProb G s₀ a *
              (cumStage G σ i (k + m) (⟨s₀, a⟩ :: h) s₀ -
                (m : ℝ) * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h)) := by
      unfold FinDist.expect
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by push_cast; ring
    rw [hsub_eq]
    have htri : |(FinDist.productD (row h)).expect fun a =>
          (G.stageGame s₀).payoff i a + (k : ℝ) * exitReward G s₀ i a +
            stayProb G s₀ a *
              (cumStage G σ i (k + m) (⟨s₀, a⟩ :: h) s₀ -
                (m : ℝ) * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h))| ≤
        (FinDist.productD (row h)).expect fun a =>
          ((k + 1 : ℕ) : ℝ) * G.payoffBound +
            (m : ℝ) * (2 * G.payoffBound) *
              (stayProb G s₀ a * treeStayProb G s₀ row k (⟨s₀, a⟩ :: h)) := by
      unfold FinDist.expect
      calc |∑ a, (FinDist.productD (row h)).pmf a * _|
          ≤ ∑ a, |(FinDist.productD (row h)).pmf a * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg ((FinDist.productD (row h)).nonneg a)]
            refine mul_le_mul_of_nonneg_left ?_ ((FinDist.productD (row h)).nonneg a)
            have hih := abs_cumStage_tree_sub_treePayoff_le hAbs d row σ hRow hℓ m k
              (⟨s₀, a⟩ :: h) (by simp; omega)
            have h1 := G.abs_payoff_le_payoffBound i s₀ a
            have h2 := abs_exitReward_le_exitProb_mul_payoffBound G s₀ i a
            have hst := stayProb_nonneg G s₀ a
            have hsum1 := stayProb_add_exitProb G s₀ a
            have htri1 : |(G.stageGame s₀).payoff i a + (k : ℝ) * exitReward G s₀ i a +
                stayProb G s₀ a * (cumStage G σ i (k + m) (⟨s₀, a⟩ :: h) s₀ -
                  (m : ℝ) * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h))| ≤
                |(G.stageGame s₀).payoff i a| + (k : ℝ) * |exitReward G s₀ i a| +
                stayProb G s₀ a * |cumStage G σ i (k + m) (⟨s₀, a⟩ :: h) s₀ -
                  (m : ℝ) * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h)| := by
              calc _ ≤ |(G.stageGame s₀).payoff i a + (k : ℝ) * exitReward G s₀ i a| +
                      |stayProb G s₀ a * _| := abs_add_le _ _
                _ ≤ |(G.stageGame s₀).payoff i a| + |(k : ℝ) * exitReward G s₀ i a| +
                      |stayProb G s₀ a * _| := by
                    have htri0 := abs_add_le
                      ((G.stageGame s₀).payoff i a) ((k : ℝ) * exitReward G s₀ i a)
                    linarith
                _ = _ := by
                    have hk_abs : |(k : ℝ) * exitReward G s₀ i a| =
                        (k : ℝ) * |exitReward G s₀ i a| := by
                      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
                    have hst_abs : |stayProb G s₀ a *
                        (cumStage G σ i (k + m) (⟨s₀, a⟩ :: h) s₀ -
                          (m : ℝ) * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h))| =
                        stayProb G s₀ a * |cumStage G σ i (k + m) (⟨s₀, a⟩ :: h) s₀ -
                          (m : ℝ) * treePayoff G s₀ row ℓ i k (⟨s₀, a⟩ :: h)| := by
                      rw [abs_mul, abs_of_nonneg hst]
                    rw [hk_abs, hst_abs]
            have hkmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
            have hstmul := mul_le_mul_of_nonneg_left hih hst
            have hst_k : stayProb G s₀ a * ((k : ℝ) * G.payoffBound) +
                (k : ℝ) * (exitProb G s₀ a * G.payoffBound) = (k : ℝ) * G.payoffBound := by
              linear_combination ((k : ℝ) * G.payoffBound) * hsum1
            push_cast
            linarith
    refine le_trans htri (le_of_eq ?_)
    rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_mul_const]
    rfl

/-- Unilateral behavioral deviation decomposition along the first `k` live stages of a depth-`d`
tree profile: separates the `k`-step startup cost, the dynamic-programming `treeBestResp`, and
the residual behavioral leaf expectation `behLeafExpect`. -/
lemma cumStage_update_tree_le
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (d : ℕ) (row : History A → MixedRow A s₀) (σ : Profile A) (i : I) (τ : Strategy A i)
    (hCond : ∀ (h : History A) (a : A s₀ i), h.length < d →
      Game.condJointLaw (Function.update σ i τ) i h s₀ a = FinDist.productD (soloRow (row h) i a))
    (ℓ : I → ℝ) (m : ℕ) :
    ∀ (k : ℕ) (h : History A), h.length + k ≤ d →
      cumStage G (Function.update σ i τ) i (k + m) h s₀ ≤
        (k : ℝ) * G.payoffBound + (m : ℝ) * treeBestResp G s₀ row ℓ i k h +
          behLeafExpect G s₀ row i τ k h (fun s =>
            cumStage G (Function.update σ i τ) i m (leafHistFrom s₀ h k s) s₀ - (m : ℝ) * ℓ i)
  | 0, h, _ => by
    simp only [Nat.cast_zero, zero_mul, zero_add, treeBestResp,
      behLeafExpect, leafHistFrom]
    linarith
  | k + 1, h, hle => by
    have hlt : h.length < d := by omega
    have hidx : k + 1 + m = (k + m) + 1 := by omega
    rw [hidx, cumStage_succ_live hAbs, Game.jointLaw_update_expect_eq_cond]
    unfold behLeafExpect
    have hstep : ∀ a : A s₀ i,
        (Game.condJointLaw (Function.update σ i τ) i h s₀ a).expect (fun b =>
          (G.stageGame s₀).payoff i b + ((k + m : ℕ) : ℝ) * exitReward G s₀ i b +
            stayProb G s₀ b * cumStage G (Function.update σ i τ) i (k + m) (⟨s₀, b⟩ :: h) s₀) ≤
        ((k + 1 : ℕ) : ℝ) * G.payoffBound + (m : ℝ) * treeBestResp G s₀ row ℓ i (k + 1) h +
          (FinDist.productD (soloRow (row h) i a)).expect fun b =>
            stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' =>
              cumStage G (Function.update σ i τ) i m
                (leafHistFrom s₀ (⟨s₀, b⟩ :: h) k s') s₀ - (m : ℝ) * ℓ i) := by
      intro a
      rw [hCond h a hlt]
      have hpt : ∀ b : JointAction A s₀,
          (G.stageGame s₀).payoff i b + ((k + m : ℕ) : ℝ) * exitReward G s₀ i b +
            stayProb G s₀ b * cumStage G (Function.update σ i τ) i (k + m) (⟨s₀, b⟩ :: h) s₀ ≤
          ((k + 1 : ℕ) : ℝ) * G.payoffBound +
            (m : ℝ) * (exitReward G s₀ i b +
              stayProb G s₀ b * treeBestResp G s₀ row ℓ i k (⟨s₀, b⟩ :: h)) +
            stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' =>
              cumStage G (Function.update σ i τ) i m
                (leafHistFrom s₀ (⟨s₀, b⟩ :: h) k s') s₀ - (m : ℝ) * ℓ i) := by
        intro b
        have hih := cumStage_update_tree_le hAbs d row σ i τ hCond ℓ m k (⟨s₀, b⟩ :: h)
          (by simp; omega)
        have h1 : (G.stageGame s₀).payoff i b ≤ G.payoffBound :=
          (abs_le.mp (G.abs_payoff_le_payoffBound i s₀ b)).2
        have h2 : exitReward G s₀ i b ≤ exitProb G s₀ b * G.payoffBound :=
          (abs_le.mp (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b)).2
        have hst := stayProb_nonneg G s₀ b
        have hsum1 := stayProb_add_exitProb G s₀ b
        have hkmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
        have hstmul := mul_le_mul_of_nonneg_left hih hst
        have hst_k : stayProb G s₀ b * ((k : ℝ) * G.payoffBound) +
            (k : ℝ) * (exitProb G s₀ b * G.payoffBound) = (k : ℝ) * G.payoffBound := by
          linear_combination ((k : ℝ) * G.payoffBound) * hsum1
        push_cast
        linarith
      have hbr : (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
            exitReward G s₀ i b +
              stayProb G s₀ b * treeBestResp G s₀ row ℓ i k (⟨s₀, b⟩ :: h)) ≤
          treeBestResp G s₀ row ℓ i (k + 1) h :=
        Finset.le_sup' (f := fun a' : A s₀ i =>
          (FinDist.productD (soloRow (row h) i a')).expect fun b =>
            exitReward G s₀ i b +
              stayProb G s₀ b * treeBestResp G s₀ row ℓ i k (⟨s₀, b⟩ :: h))
          (Finset.mem_univ a)
      calc (FinDist.productD (soloRow (row h) i a)).expect _
          ≤ (FinDist.productD (soloRow (row h) i a)).expect fun b =>
              ((k + 1 : ℕ) : ℝ) * G.payoffBound +
                (m : ℝ) * (exitReward G s₀ i b +
                  stayProb G s₀ b * treeBestResp G s₀ row ℓ i k (⟨s₀, b⟩ :: h)) +
                stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' =>
                  cumStage G (Function.update σ i τ) i m
                    (leafHistFrom s₀ (⟨s₀, b⟩ :: h) k s') s₀ - (m : ℝ) * ℓ i) :=
            FinDist.expect_mono _ hpt
        _ = ((k + 1 : ℕ) : ℝ) * G.payoffBound +
              (m : ℝ) * (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
                exitReward G s₀ i b +
                  stayProb G s₀ b * treeBestResp G s₀ row ℓ i k (⟨s₀, b⟩ :: h)) +
              (FinDist.productD (soloRow (row h) i a)).expect (fun b =>
                stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' =>
                  cumStage G (Function.update σ i τ) i m
                    (leafHistFrom s₀ (⟨s₀, b⟩ :: h) k s') s₀ - (m : ℝ) * ℓ i)) := by
            rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_const,
              FinDist.expect_mul_const]
        _ ≤ _ := by
            have hmul := mul_le_mul_of_nonneg_left hbr (Nat.cast_nonneg m)
            linarith
    calc (τ h s₀).expect _
        ≤ (τ h s₀).expect fun a =>
            (((k + 1 : ℕ) : ℝ) * G.payoffBound + (m : ℝ) * treeBestResp G s₀ row ℓ i (k + 1) h) +
              (FinDist.productD (soloRow (row h) i a)).expect fun b =>
                stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' =>
                  cumStage G (Function.update σ i τ) i m
                    (leafHistFrom s₀ (⟨s₀, b⟩ :: h) k s') s₀ - (m : ℝ) * ℓ i) :=
          FinDist.expect_mono _ hstep
      _ = (((k + 1 : ℕ) : ℝ) * G.payoffBound + (m : ℝ) * treeBestResp G s₀ row ℓ i (k + 1) h) +
            (τ h s₀).expect fun a =>
              (FinDist.productD (soloRow (row h) i a)).expect fun b =>
                stayProb G s₀ b * behLeafExpect G s₀ row i τ k (⟨s₀, b⟩ :: h) (fun s' =>
                  cumStage G (Function.update σ i τ) i m
                    (leafHistFrom s₀ (⟨s₀, b⟩ :: h) k s') s₀ - (m : ℝ) * ℓ i) := by
          rw [FinDist.expect_add, FinDist.expect_const]

/-- **Cardozo Section 2 Theorem (`μ = 0 ⇒ Uniform Equilibrium`):**
If `ℓ` satisfies `HasLimitingMinmax G s₀ ℓ` and `HasVanishingTreeError G s₀ ℓ`, then
`(G, s₀)` admits a uniform equilibrium payoff. -/
theorem exists_uniform_equilibrium_of_mu_zero
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {ℓ : I → ℝ}
    (hLim : HasLimitingMinmax G s₀ ℓ)
    (hMu : HasVanishingTreeError G s₀ ℓ) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  classical
  by_cases hI : Nonempty I
  · have : Nonempty I := hI
    let B : ℝ := G.payoffBound
    have hB_nn : 0 ≤ B := G.payoffBound_nonneg
    -- For every tolerance `ε > 0`, construct a payoff vector `v_ε ∈ [-B, B]^I`, a profile `σ_ε`,
    -- and a horizon `T_ε ≥ 1` achieving `ε`-equilibrium around `v_ε`.
    have hex_approx : ∀ ε : ℝ, 0 < ε →
        ∃ (w : I → ℝ) (σ : Profile A) (T : ℕ), 1 ≤ T ∧
          (∀ i, |w i| ≤ B) ∧
          ∀ n, T ≤ n → ∀ i : I,
            |average (G.stream s₀ σ i) n - w i| ≤ ε ∧
            ∀ τ : Strategy A i,
              average (G.stream s₀ (Function.update σ i τ) i) n ≤
                average (G.stream s₀ σ i) n + ε := by
      intro ε hε
      let η : ℝ := ε / 8
      have hη : 0 < η := by dsimp [η]; linarith
      choose pun Cpun hCpun_nn hCpun_bound using fun i =>
        hasPunishment_of_hasUpperMinmax hAbs (hLim i).1 (hLim i).2.1 η hη
      let Cmax : ℝ := ∑ i : I, Cpun i
      have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun i _ => hCpun_nn i
      let δ₁ : ℝ := ε / 8
      let δ₂ : ℝ := (ε / (32 * (B + 1))) ^ 2
      let δ : ℝ := min δ₁ (min δ₂ 1)
      have hδ_pos : 0 < δ := lt_min (by dsimp [δ₁]; linarith)
        (lt_min (by dsimp [δ₂]; positivity) zero_lt_one)
      have hδ_le1 : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
      have hδ_le_δ₂ : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
      obtain ⟨d, row, hstay_le, hbr_le⟩ := hMu δ hδ_pos
      let b : ℝ := treeStayProb G s₀ row d []
      have hb_nn : 0 ≤ b := treeStayProb_nonneg G s₀ row d []
      have hb_le : b ≤ δ := hstay_le
      have hsqrt_le : Real.sqrt b ≤ ε / (32 * (B + 1)) := by
        calc Real.sqrt b ≤ Real.sqrt δ₂ := Real.sqrt_le_sqrt (le_trans hb_le hδ_le_δ₂)
          _ = ε / (32 * (B + 1)) := Real.sqrt_sq (by positivity)
      have h6Bsqrt : 6 * B * Real.sqrt b ≤ 3 * ε / 16 := by
        have hB_lt : B ≤ B + 1 := by linarith
        calc 6 * B * Real.sqrt b ≤ 6 * (B + 1) * (ε / (32 * (B + 1))) :=
              mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg b) (by positivity)
          _ = 3 * ε / 16 := by
              have hne : B + 1 ≠ 0 := by linarith
              field_simp [hne]; ring
      have h2Bb : 2 * B * b ≤ ε / 16 := by
        have hb_le_sqrt : b ≤ Real.sqrt b := by
          have hb1 : b ≤ 1 := le_trans hb_le hδ_le1
          exact Real.le_sqrt_of_sq_le (by nlinarith)
        calc 2 * B * b ≤ 2 * (B + 1) * (ε / (32 * (B + 1))) :=
              mul_le_mul (by linarith) (le_trans hb_le_sqrt hsqrt_le) hb_nn (by positivity)
          _ = ε / 16 := by
              have hne : B + 1 ≠ 0 := by linarith
              field_simp [hne]; ring
      -- Apply `deviator_identification_bound` to the depth-`d` leaves of `row`.
      have hsum_leaf : ∑ s : Fin d → JointAction A s₀, leafMass G s₀ row d [] s = b :=
        sum_leafMass_eq_treeStayProb G s₀ row d []
      obtain ⟨blame, hblame⟩ := deviator_identification_bound
        (L := Fin d → JointAction A s₀)
        (ν := leafMass G s₀ row d [])
        (hν_nn := fun s => leafMass_nonneg G s₀ row d [] s)
        (P := fun i => PurePlan A s₀ i d)
        (νDev := fun i p s => leafMassDev G s₀ row i d p [] s)
        (hDev_nn := fun i p s => leafMassDev_nonneg G s₀ row i d p [] s)
        (hPair := fun i j hij p q =>
          ⟨leafMassPair G s₀ row i j d p q [],
           fun s => leafMassPair_nonneg G s₀ row i j d p q [] s,
           sum_leafMassPair_le_one G s₀ row i j d p q [],
           fun s => leafMassDev_mul_leafMassDev G s₀ row hij d p q [] s⟩)
      rw [hsum_leaf] at hblame
      let σ : Profile A := treePunProfile s₀ d row blame pun
      let w : I → ℝ := fun i => treePayoff G s₀ row ℓ i d []
      -- Choose horizon threshold `T ≥ max 1 (d + 1)` making startup error `≤ ε / 8`.
      let Cstart : ℝ := 2 * (d : ℝ) * B + Cmax
      obtain ⟨T₀, _, hT₀⟩ := exists_nat_threshold_of_const_div Cstart (show 0 < ε / 8 by linarith)
      let T : ℕ := max (d + 1) T₀
      have hT1 : 1 ≤ T := le_trans (by omega) (le_max_left _ _)
      have hRow_σ : ∀ h : History A, h.length < d →
          jointLaw σ h s₀ = FinDist.productD (row h) := by
        intro h hlt
        unfold jointLaw
        refine congrArg FinDist.productD ?_
        funext j; simp [σ, treePunProfile, hlt]
      have hCond_σ : ∀ (i : I) (τ : Strategy A i) (h : History A) (a : A s₀ i), h.length < d →
          Game.condJointLaw (Function.update σ i τ) i h s₀ a =
            FinDist.productD (soloRow (row h) i a) := by
        intro i τ h a hlt
        unfold Game.condJointLaw
        refine congrArg FinDist.productD ?_
        funext j
        by_cases hj : j = i
        · subst hj
          ext c
          simp [soloRow, Function.update_self]
        · simp [soloRow, Function.update_of_ne hj, σ, treePunProfile, hlt]
      refine ⟨w, σ, T, hT1, fun i => abs_treePayoff_le G s₀ row (hLim i).1 d [], fun n hn i => ?_⟩
      have hd_le_n : d ≤ n := by omega
      let m : ℕ := n - d
      have hdm : d + m = n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
      have hT_err : Cstart / (n : ℝ) ≤ ε / 8 := hT₀ n (le_trans (le_max_right _ _) hn)
      have hT_mul : Cstart ≤ (ε / 8) * (n : ℝ) := (div_le_iff₀ hnpos).mp hT_err
      have hw_abs : |w i| ≤ B := abs_treePayoff_le G s₀ row (hLim i).1 d []
      -- Compliance error bound `|average (G.stream s₀ σ i) n - w i| ≤ ε / 4`.
      have hcomp_err' : |average (G.stream s₀ σ i) n - w i| ≤ ε / 4 := by
        rw [average_stream_eq_cumStage_div]
        have hsub : cumStage G σ i n [] s₀ / (n : ℝ) - w i =
            (cumStage G σ i (d + m) [] s₀ - (m : ℝ) * w i - (d : ℝ) * w i) / (n : ℝ) := by
          rw [hdm]
          have hcast : (n : ℝ) = (d : ℝ) + (m : ℝ) := by exact_mod_cast hdm.symm
          field_simp [ne_of_gt hnpos]
          rw [hcast]; ring
        rw [hsub, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
        have hc := abs_cumStage_tree_sub_treePayoff_le hAbs d row σ hRow_σ (hLim i).1 m d []
          (by rw [List.length_nil, zero_add])
        have hdw : |(d : ℝ) * w i| ≤ (d : ℝ) * B := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
          exact mul_le_mul_of_nonneg_left hw_abs (Nat.cast_nonneg d)
        have h1 : |cumStage G σ i (d + m) [] s₀ - (m : ℝ) * w i - (d : ℝ) * w i| ≤
            (d : ℝ) * B + (m : ℝ) * (2 * B) * b + (d : ℝ) * B := by
          calc _ ≤ |cumStage G σ i (d + m) [] s₀ - (m : ℝ) * w i| + |(d : ℝ) * w i| := abs_sub _ _
            _ ≤ _ := add_le_add hc hdw
        have hm_b : (m : ℝ) * (2 * B) * b ≤ (n : ℝ) * (ε / 16) := by
          calc (m : ℝ) * (2 * B) * b = (m : ℝ) * (2 * B * b) := by ring
            _ ≤ (n : ℝ) * (ε / 16) := mul_le_mul hm_le_n h2Bb
                (mul_nonneg (by linarith) hb_nn) (le_of_lt hnpos)
        have hne_pos : 0 ≤ (n : ℝ) * ε := mul_nonneg (le_of_lt hnpos) (le_of_lt hε)
        have hT_mul' : 2 * (d : ℝ) * B + Cmax ≤ (n : ℝ) * (ε / 8) := by
          dsimp only [Cstart] at hT_mul
          linarith [show (ε / 8) * (n : ℝ) = (n : ℝ) * (ε / 8) by ring]
        dsimp only [B, b] at *
        have hsum_eps : (n : ℝ) * (ε / 8) + (n : ℝ) * (ε / 16) ≤ (n : ℝ) * (ε / 4) := by
          have : (n : ℝ) * (ε / 4) - ((n : ℝ) * (ε / 8) + (n : ℝ) * (ε / 16)) =
              (n : ℝ) * ε / 16 := by ring
          linarith
        linarith
      constructor
      · linarith
      · intro τ
        -- Unilateral deviation bound via `cumStage_update_tree_le` and pure-plan dominance.
        rw [average_stream_eq_cumStage_div]
        have hdev_num : cumStage G (Function.update σ i τ) i n [] s₀ ≤
            (n : ℝ) * (w i + 3 * ε / 4) := by
          conv_lhs => rw [← hdm]
          have hdec := cumStage_update_tree_le hAbs d row σ i τ (hCond_σ i τ) ℓ m d []
            (by rw [List.length_nil, zero_add])
          have hleaf_bound : ∀ s : Fin d → JointAction A s₀,
              cumStage G (Function.update σ i τ) i m (leafHistFrom s₀ [] d s) s₀ -
                  (m : ℝ) * ℓ i ≤
                ((m : ℝ) * η + Cpun i) +
                  ((m : ℝ) * (2 * B)) * (if blame s ≠ i then (1 : ℝ) else 0) := by
            intro s
            by_cases hbi : blame s = i
            · simp only [hbi, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
              have hshift_eq :
                  cumStage G (Function.update σ i τ) i m (leafHistFrom s₀ [] d s) s₀ =
                  cumStage G (Function.update (pun i) i
                    (fun h'' s' => τ (h'' ++ leafHistFrom s₀ [] d s) s')) i m [] s₀ := by
                unfold cumStage
                refine Finset.sum_congr rfl fun t _ => ?_
                have h1 := stage_update_treePunProfile_of_leaf G s₀ d row blame pun i τ s t [] s₀
                have h2 := stage_update_shiftProfile_eq G (pun i) i τ
                  (m := d) (h₀ := leafHistFrom s₀ [] d s)
                  (by rw [leafHistFrom_length, List.length_nil, zero_add]) t [] s₀
                rw [hbi] at h1
                simpa [σ] using h1.trans h2
              rw [hshift_eq]
              have hp := hCpun_bound i (fun h'' s' => τ (h'' ++ leafHistFrom s₀ [] d s) s') m
              unfold centeredCum at hp
              linarith
            · simp only [hbi, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
              have h1 := (abs_le.mp (abs_cumStage_le G (Function.update σ i τ) i m
                (leafHistFrom s₀ [] d s) s₀)).2
              have h2 := (abs_le.mp (hLim i).1).1
              have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have hCnn := hCpun_nn i
              nlinarith
          have hbeh1 := behLeafExpect_mono G s₀ row i τ d [] hleaf_bound
          rw [behLeafExpect_add, behLeafExpect_mul_const] at hbeh1
          have hbeh_const : behLeafExpect G s₀ row i τ d [] (fun _ => (m : ℝ) * η + Cpun i) ≤
              (m : ℝ) * η + Cpun i :=
            behLeafExpect_le_const G s₀ row i τ d [] _ _
              (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hη)) (hCpun_nn i))
              (fun _ => le_rfl)
          obtain ⟨p, hp⟩ := exists_purePlan_ge_behLeafExpect G s₀ row i τ d []
            (fun s => if blame s ≠ i then (1 : ℝ) else 0)
          have hbeh_id : behLeafExpect G s₀ row i τ d []
              (fun s => if blame s ≠ i then (1 : ℝ) else 0) ≤ 2 * Real.sqrt b := by
            refine le_trans hp ?_
            have heq : (∑ s : Fin d → JointAction A s₀,
                leafMassDev G s₀ row i d p [] s * (if blame s ≠ i then (1 : ℝ) else 0)) =
                ∑ s : Fin d → JointAction A s₀,
                  if blame s ≠ i then leafMassDev G s₀ row i d p [] s else 0 :=
              Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
            rw [heq]
            exact hblame i p
          have hbr_i : treeBestResp G s₀ row ℓ i d [] ≤ w i + δ := by
            have := hbr_le i; dsimp only [w]; linarith
          have hCi_le : Cpun i ≤ Cmax :=
            Finset.single_le_sum (fun j _ => hCpun_nn j) (Finset.mem_univ i)
          have hcast_n : (n : ℝ) = (d : ℝ) + (m : ℝ) := by exact_mod_cast hdm.symm
          have hdw_low : -(d : ℝ) * B ≤ (d : ℝ) * w i := by
            have := (abs_le.mp hw_abs).1
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
          have h4Bsqrt : (m : ℝ) * (2 * B) * (2 * Real.sqrt b) ≤ (n : ℝ) * (3 * ε / 16) := by
            have h4le6 : 4 * B * Real.sqrt b ≤ 6 * B * Real.sqrt b := by
              nlinarith [hB_nn, Real.sqrt_nonneg b]
            calc (m : ℝ) * (2 * B) * (2 * Real.sqrt b) = (m : ℝ) * (4 * B * Real.sqrt b) := by ring
              _ ≤ (n : ℝ) * (3 * ε / 16) := mul_le_mul hm_le_n (le_trans h4le6 h6Bsqrt)
                  (by positivity) (le_of_lt hnpos)
          have hbeh_mul := mul_le_mul_of_nonneg_left hbeh_id
            (mul_nonneg (Nat.cast_nonneg m) (by linarith : (0 : ℝ) ≤ 2 * B))
          have hm_br : (m : ℝ) * treeBestResp G s₀ row ℓ i d [] ≤
              (m : ℝ) * w i + (m : ℝ) * δ := by
            have h1 := mul_le_mul_of_nonneg_left hbr_i (Nat.cast_nonneg m)
            linarith [show (m : ℝ) * (w i + δ) = (m : ℝ) * w i + (m : ℝ) * δ by ring]
          have hm_δ : (m : ℝ) * δ ≤ (n : ℝ) * (ε / 8) :=
            mul_le_mul hm_le_n hδ_le_δ₁ (le_of_lt hδ_pos) (le_of_lt hnpos)
          have hm_η : (m : ℝ) * η ≤ (n : ℝ) * (ε / 8) :=
            mul_le_mul hm_le_n le_rfl (le_of_lt hη) (le_of_lt hnpos)
          have hmw : (m : ℝ) * w i ≤ (n : ℝ) * w i + (d : ℝ) * B := by
            rw [hcast_n]; linarith
          have hne_pos : 0 ≤ (n : ℝ) * ε := mul_nonneg (le_of_lt hnpos) (le_of_lt hε)
          have hT_mul' : 2 * (d : ℝ) * B + Cmax ≤ (n : ℝ) * (ε / 8) := by
            dsimp only [Cstart] at hT_mul
            linarith [show (ε / 8) * (n : ℝ) = (n : ℝ) * (ε / 8) by ring]
          have htot_eps : (n : ℝ) * (ε / 8) + (n : ℝ) * (ε / 8) + (n : ℝ) * (ε / 8) +
              (n : ℝ) * (3 * ε / 16) ≤ (n : ℝ) * (3 * ε / 4) := by
            have : (n : ℝ) * (3 * ε / 4) - ((n : ℝ) * (ε / 8) + (n : ℝ) * (ε / 8) +
                (n : ℝ) * (ε / 8) + (n : ℝ) * (3 * ε / 16)) = 3 * ((n : ℝ) * ε) / 16 := by ring
            linarith
          have hrhs_eq : (n : ℝ) * (w i + 3 * ε / 4) =
              (n : ℝ) * w i + (n : ℝ) * (3 * ε / 4) := by ring
          dsimp only [B, η] at *
          linarith
        have hdiv : cumStage G (Function.update σ i τ) i n [] s₀ / (n : ℝ) ≤
            w i + 3 * ε / 4 := by
          rw [div_le_iff₀ hnpos]
          linarith
        have hlow : w i - ε / 4 ≤ average (G.stream s₀ σ i) n := by
          linarith [(abs_le.mp hcomp_err').1]
        linarith
    -- Extract a limit payoff `wLim ∈ [-B, B]^I` from the sequence of `(1 / (k + 1))`-equilibria.
    let εSeq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hεSeq_pos : ∀ k, 0 < εSeq k := fun k => div_pos one_pos (by positivity)
    choose wSeq σSeq TSeq hTSeq_pos hwSeq_abs hSeq_eq using
      fun k => hex_approx (εSeq k) (hεSeq_pos k)
    let BoxI : Set (I → ℝ) := Set.univ.pi fun _ => Set.Icc (-B) B
    have hBoxI_comp : IsCompact BoxI := isCompact_univ_pi fun _ => isCompact_Icc
    have hwMem : ∀ k, wSeq k ∈ BoxI := fun k i _ => abs_le.mp (hwSeq_abs k i)
    obtain ⟨wLim, _, φ, hφ_mono, hφ_tendsto⟩ := hBoxI_comp.tendsto_subseq hwMem
    refine ⟨extendPayoff G s₀ wLim, ?_⟩
    rw [isUniformEquilibriumPayoff_extend_iff hAbs]
    intro ε hε
    have hεSub : Filter.Tendsto (εSeq ∘ φ) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto εSeq Filter.atTop (nhds 0) := by
        have hinv := tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        simpa [εSeq, Function.comp_def, one_div] using hinv
      exact h1.comp hφ_mono.tendsto_atTop
    have hev_ε : ∀ᶠ k in Filter.atTop, εSeq (φ k) < ε / 2 :=
      hεSub.eventually (gt_mem_nhds (half_pos hε))
    have hev_w : ∀ᶠ k in Filter.atTop, ∀ i : I, |wSeq (φ k) i - wLim i| < ε / 2 := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hci : Filter.Tendsto (fun k => wSeq (φ k) i) Filter.atTop (nhds (wLim i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφ_tendsto
      have hsub : Filter.Tendsto (fun k => |wSeq (φ k) i - wLim i|) Filter.atTop (nhds 0) := by
        simpa only [sub_self, abs_zero] using (hci.sub (tendsto_const_nhds (x := wLim i))).abs
      exact hsub.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨k, hk_ε, hk_w⟩ := (hev_ε.and hev_w).exists
    refine ⟨σSeq (φ k), TSeq (φ k), hTSeq_pos (φ k), fun n hn i => ?_⟩
    have hspec := hSeq_eq (φ k) n hn i
    constructor
    · calc |average (G.stream s₀ (σSeq (φ k)) i) n - wLim i|
          ≤ |average (G.stream s₀ (σSeq (φ k)) i) n - wSeq (φ k) i| +
              |wSeq (φ k) i - wLim i| := abs_sub_le _ _ _
        _ ≤ εSeq (φ k) + ε / 2 := by linarith [hspec.1, hk_w i]
        _ ≤ ε := by linarith
    · intro τ
      linarith [hspec.2 τ]
  · -- Empty player set `I`: vacuously uniform equilibrium.
    have hEmpty : IsEmpty I := not_nonempty_iff.mp hI
    refine ⟨extendPayoff G s₀ (fun i => hEmpty.elim i), ?_⟩
    rw [isUniformEquilibriumPayoff_extend_iff hAbs]
    intro ε _
    exact ⟨fun i => hEmpty.elim i, 1, zero_lt_one, fun _ _ i => hEmpty.elim i⟩

end MuZeroBranch

/-! ## 6. Auxiliary One-Step Operator & Cardozo Dichotomy Assembly -/

section CardozoDichotomy

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Cardozo's auxiliary one-step best-response operator
`Φ_i(x, s) = max_{a ∈ A_i} (soloExitReward_i(a, x_{-i}) + (1 - soloHazard_i(a, x_{-i})) * s)`
written equivalently as `sup_a (s + soloScore G s₀ x i a s)`. -/
def oneStepResp (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ i => s + soloScore G s₀ x i a s

lemma oneStepResp_eq_sup'_linear (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (s : ℝ) :
    oneStepResp G s₀ x i s =
      Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ i =>
        soloExitReward G s₀ x i a + (1 - soloHazard G s₀ x i a) * s := by
  unfold oneStepResp
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ => ?_
  rw [soloScore_eq_sub]; ring

/-- Monotonicity of `oneStepResp` in `s`. -/
theorem oneStepResp_mono (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    oneStepResp G s₀ x i s₁ ≤ oneStepResp G s₀ x i s₂ := by
  rw [oneStepResp_eq_sup'_linear, oneStepResp_eq_sup'_linear]
  refine Finset.sup'_le _ _ fun a _ => ?_
  refine le_trans ?_ (Finset.le_sup'
    (f := fun a' : A s₀ i => soloExitReward G s₀ x i a' + (1 - soloHazard G s₀ x i a') * s₂)
    (Finset.mem_univ a))
  have h1 : 0 ≤ 1 - soloHazard G s₀ x i a := by linarith [soloHazard_le_one G s₀ x i a]
  nlinarith

/-- Nonexpansiveness (1-Lipschitz continuity) of `oneStepResp` in `s`. -/
theorem abs_oneStepResp_sub_le (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (s₁ s₂ : ℝ) :
    |oneStepResp G s₀ x i s₁ - oneStepResp G s₀ x i s₂| ≤ |s₁ - s₂| := by
  have hbound : ∀ u v : ℝ,
      oneStepResp G s₀ x i u - oneStepResp G s₀ x i v ≤ |u - v| := by
    intro u v
    rw [oneStepResp_eq_sup'_linear, oneStepResp_eq_sup'_linear]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a : A s₀ i => soloExitReward G s₀ x i a + (1 - soloHazard G s₀ x i a) * u) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun a : A s₀ i => soloExitReward G s₀ x i a + (1 - soloHazard G s₀ x i a) * v) +
          |u - v| := by
      refine Finset.sup'_le _ _ fun a _ => ?_
      have hle := Finset.le_sup'
        (f := fun a' : A s₀ i => soloExitReward G s₀ x i a' + (1 - soloHazard G s₀ x i a') * v)
        (Finset.mem_univ a)
      have h0 : 0 ≤ 1 - soloHazard G s₀ x i a := by linarith [soloHazard_le_one G s₀ x i a]
      have h1 : 1 - soloHazard G s₀ x i a ≤ 1 := by linarith [soloHazard_nonneg G s₀ x i a]
      have habs : u - v ≤ |u - v| := le_abs_self (u - v)
      nlinarith [abs_nonneg (u - v)]
    linarith
  rw [abs_le]
  constructor
  · have := hbound s₂ s₁
    rw [abs_sub_comm] at this
    linarith
  · exact hbound s₁ s₂

/-- Under `HasLowerMinmax G s₀ i ℓi`, every mixed row `x` satisfies
`ℓi ≤ oneStepResp G s₀ x i ℓi`. -/
theorem le_oneStepResp_of_hasLowerMinmax
    {G : Game A} {s₀ : S} {i : I} {ℓi : ℝ}
    (hLow : HasLowerMinmax G s₀ i ℓi) (x : MixedRow A s₀) :
    ℓi ≤ oneStepResp G s₀ x i ℓi := by
  by_contra hlt
  have hgap : 0 < ℓi - oneStepResp G s₀ x i ℓi := by linarith
  let z : ℝ := ℓi - (ℓi - oneStepResp G s₀ x i ℓi) / 2
  have hz_lt : z < ℓi := by dsimp [z]; linarith
  obtain ⟨u₀, hu₀, hMin⟩ := hLow z hz_lt
  obtain ⟨a, ha⟩ := hMin 0 le_rfl (le_of_lt hu₀) x
  rw [zero_mul, add_zero] at ha
  have hstep : z ≤ oneStepResp G s₀ x i z := by
    have hle := Finset.le_sup' (f := fun a' : A s₀ i => z + soloScore G s₀ x i a' z)
      (Finset.mem_univ a)
    change _ ≤ oneStepResp G s₀ x i z at hle
    linarith
  have hmono : oneStepResp G s₀ x i z ≤ oneStepResp G s₀ x i ℓi :=
    oneStepResp_mono G s₀ x i (le_of_lt hz_lt)
  dsimp only [z] at hstep
  linarith

/-- **Top-Level Cardozo Dichotomy Assembly:**
Given a limiting minmax vector `ℓ` satisfying `HasLimitingMinmax` and the `μ > 0` implication
`¬ HasVanishingTreeError G s₀ ℓ → SafeProductProposition G s₀ ℓ`, the finite `n`-player absorbing
game `(G, s₀)` admits a uniform equilibrium payoff. -/
theorem exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ)
    (hLim : HasLimitingMinmax G s₀ ℓ)
    (hDichotomy : ¬ HasVanishingTreeError G s₀ ℓ → SafeProductProposition G s₀ ℓ) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  by_cases hMu : HasVanishingTreeError G s₀ ℓ
  · exact exists_uniform_equilibrium_of_mu_zero hAbs hLim hMu
  · exact exists_uniform_equilibrium_of_safeProductProposition hAbs hLim (hDichotomy hMu)

end CardozoDichotomy

section TwoControllers

open Filter

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s₀ : S} {x : MixedRow A s₀}

/-- Cardozo Section 4. A controller has at least two distinct pure safe replies. -/
def IsController (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) : Prop :=
  ∃ a b : A s₀ i, a ≠ b ∧ soloHazard G s₀ x i a = 0 ∧ soloHazard G s₀ x i b = 0

/-- A noncontroller at a safe row plays its unique safe action with certainty. -/
lemma unique_safe_reply (hx : IsSafeProduct G s₀ x) {k : I}
    (hk : ¬ IsController G s₀ x k) :
    ∃ c, soloRow x k c = x ∧ ∀ a, a ≠ c → 0 < soloHazard G s₀ x k a := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, 0 < (x k).pmf c := by
    by_contra! hn
    have h := sum_nonpos (s := univ) (fun a _ => hn a)
    rw [(x k).sum_one] at h
    linarith
  have hpos (a) (ha : a ≠ c) : 0 < soloHazard G s₀ x k a := by
    refine lt_of_le_of_ne (soloHazard_nonneg G s₀ x k a) fun he => ?_
    exact hk ⟨a, c, ha, he.symm, soloHazard_eq_zero_of_isSafeProduct_of_pos hx hc⟩
  refine ⟨c, ?_, hpos⟩
  have hz (a) (ha : a ≠ c) : (x k).pmf a = 0 := by
    by_contra hn
    exact (hpos a ha).ne' (soloHazard_eq_zero_of_isSafeProduct_of_pos hx
      (lt_of_le_of_ne ((x k).nonneg a) (Ne.symm hn)))
  have h1 := (x k).sum_one
  rw [sum_eq_single c (fun a _ ha => hz a ha) (by simp)] at h1
  funext j
  by_cases hj : j = k
  · subst j
    ext a
    rw [soloRow, Function.update_self]
    by_cases ha : a = c
    · subst a; simp [FinDist.pure, h1]
    · simp [FinDist.pure, Ne.symm ha, hz a ha]
  · exact Function.update_of_ne hj _ _

/-- Replace one coordinate by an independent mixture of the baseline and a pure switch. -/
def rareSwitch (x : MixedRow A s₀) (i : I) (a : A s₀ i)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : MixedRow A s₀ := by
  classical
  exact Function.update x i {
    pmf := fun b => (1 - t) * (x i).pmf b + t * (FinDist.pure a).pmf b
    nonneg := fun b => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((x i).nonneg b))
      (mul_nonneg ht.1 ((FinDist.pure a).nonneg b))
    sum_one := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, (x i).sum_one, FinDist.sum_one]
      ring }

lemma expect_rareSwitch (x : MixedRow A s₀) (i : I) (a : A s₀ i)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (f : JointAction A s₀ → ℝ) :
    (FinDist.productD (rareSwitch x i a t ht)).expect f =
      (1 - t) * (FinDist.productD x).expect f +
        t * (FinDist.productD (soloRow x i a)).expect f := by
  classical
  have he := FinDist.expect_productD_update x i (x i) f
  rw [Function.update_eq_self] at he
  unfold rareSwitch
  rw [FinDist.expect_productD_update, he]
  let F := fun b : A s₀ i => (FinDist.productD (soloRow x i b)).expect f
  change (∑ b, ((1 - t) * (x i).pmf b + t * (FinDist.pure a).pmf b) * F b) =
    (1 - t) * (x i).expect F + t * F a
  simp_rw [add_mul, mul_assoc]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← FinDist.expect, ← FinDist.expect,
    FinDist.expect_pure]

lemma soloRow_rareSwitch (x : MixedRow A s₀) {i j : I} (hij : i ≠ j)
    (a : A s₀ i) (b : A s₀ j) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    soloRow (rareSwitch x i a t ht) j b = rareSwitch (soloRow x j b) i a t ht := by
  unfold soloRow rareSwitch
  rw [Function.update_comm hij]
  simp only [Function.update_of_ne hij]

/-- Bilinear interpolation of the four joint rows, including the missing corner. -/
def switchPolynomial (x : MixedRow A s₀) {i j : I} (a : A s₀ i) (b : A s₀ j)
    (f : JointAction A s₀ → ℝ) (t : ℝ) : ℝ :=
  let E := fun y : MixedRow A s₀ => (FinDist.productD y).expect f
  (1 - t) * ((1 - t) * E x + t * E (soloRow x i a)) +
    t * ((1 - t) * E (soloRow x j b) + t * E (soloRow (soloRow x i a) j b))

lemma expect_two_switches (x : MixedRow A s₀) {i j : I} (hij : i ≠ j)
    (a : A s₀ i) (b : A s₀ j) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (f : JointAction A s₀ → ℝ) :
    (FinDist.productD (rareSwitch (rareSwitch x i a t ht) j b t ht)).expect f =
      switchPolynomial x a b f t := by
  rw [expect_rareSwitch, expect_rareSwitch, soloRow_rareSwitch x hij, expect_rareSwitch]
  unfold switchPolynomial soloRow
  rw [Function.update_comm hij]

lemma switchPolynomial_zero (x : MixedRow A s₀) {i j : I} (a : A s₀ i) (b : A s₀ j)
    (f : JointAction A s₀ → ℝ) :
    switchPolynomial x a b f 0 = (FinDist.productD x).expect f := by
  simp [switchPolynomial]

lemma switchPolynomial_continuous (x : MixedRow A s₀) {i j : I} (a : A s₀ i) (b : A s₀ j)
    (f : JointAction A s₀ → ℝ) : Continuous (switchPolynomial x a b f) := by
  unfold switchPolynomial
  fun_prop

/-- Cardozo Section 4.2, first floor of Lemma 6. If two individually safe switches
jointly absorb below a third player's floor, that player must also be a controller.
The argument only uses initial-history incentives. No sequential optimality of a
punishment after a deviation is assumed. -/
theorem two_controllers_harm_third_at_floor
    (hx : IsSafeProduct G s₀ x) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : A s₀ i) (b : A s₀ j)
    (hi : soloHazard G s₀ x i a = 0) (hj : soloHazard G s₀ x j b = 0)
    (hp : 0 < hazard G s₀ (soloRow (soloRow x i a) j b))
    {F L : ℝ} (hFL : F < L) (hl : HasLowerMinmax G s₀ k L)
    (hv : bestSoloReceiptLe G s₀ x k F)
    (harm : expectedExitReward G s₀ (soloRow (soloRow x i a) j b) k <
      hazard G s₀ (soloRow (soloRow x i a) j b) * F) :
    IsController G s₀ x i ∧ IsController G s₀ x j ∧ IsController G s₀ x k := by
  classical
  have ctrl (l : I) (z : A s₀ l) (hs : soloHazard G s₀ x l z = 0)
      (hne : soloRow x l z ≠ x) : IsController G s₀ x l := by
    by_contra hn
    obtain ⟨c, hc, hz⟩ := unique_safe_reply hx hn
    exact (hz z (fun he => hne (he ▸ hc))).ne' hs
  refine ⟨ctrl i a hi ?_, ctrl j b hj ?_, ?_⟩
  · intro he
    rw [he] at hp
    exact hp.ne' hj
  · intro he
    have comm : soloRow (soloRow x i a) j b = soloRow (soloRow x j b) i a :=
      Function.update_comm hij _ _ _
    rw [comm, he] at hp
    exact hp.ne' hi
  by_contra hn
  obtain ⟨c, hc, hcpos⟩ := unique_safe_reply hx hn
  let f := fun u : JointAction A s₀ => exitReward G s₀ k u - exitProb G s₀ u * L
  have lin (y : MixedRow A s₀) : (FinDist.productD y).expect f =
      expectedExitReward G s₀ y k - hazard G s₀ y * L := by
    have he (u : JointAction A s₀) : f u = exitReward G s₀ k u + (-L) * exitProb G s₀ u :=
      by unfold f; ring
    rw [FinDist.expect_congr _ he, FinDist.expect_add, FinDist.expect_mul_const]
    unfold expectedExitReward hazard
    ring
  have zero (y : MixedRow A s₀) (hy : hazard G s₀ y = 0) :
      (FinDist.productD y).expect f = 0 := by
    have h := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ y k
    rw [hy, zero_mul, abs_nonpos_iff] at h
    rw [lin, hy, h, zero_mul, sub_zero]
  have neg : ∀ᶠ t in nhds (0 : ℝ), ∀ z : A s₀ k, z ≠ c →
      switchPolynomial (soloRow x k z) a b f t < 0 := by
    refine Filter.eventually_all.mpr fun z => ?_
    by_cases hz : z = c
    · exact Filter.Eventually.of_forall fun _ h => absurd hz h
    have h0 : switchPolynomial (soloRow x k z) a b f 0 < 0 := by
      rw [switchPolynomial_zero]
      change soloScore G s₀ x k z L < 0
      have hvz := hv z (hcpos z hz)
      rw [soloScore_eq_sub] at hvz ⊢
      linarith [mul_lt_mul_of_pos_left hFL (hcpos z hz)]
    have ct := (switchPolynomial_continuous (soloRow x k z) a b f).continuousAt (x := 0)
    exact (ct.eventually (gt_mem_nhds h0)).mono fun _ ht _ => ht
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp neg
  let t := min (δ / 2) 1
  have ht : 0 < t := lt_min (half_pos hd) zero_lt_one
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le, min_le_right _ _⟩
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let y := rareSwitch (rareSwitch x i a t ht1) j b t ht1
  have hresp := le_oneStepResp_of_hasLowerMinmax hl y
  unfold oneStepResp at hresp
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    (fun z : A s₀ k => L + soloScore G s₀ y k z L)
  rw [hz] at hresp
  have hs : 0 ≤ (FinDist.productD (soloRow y k z)).expect f :=
    by change 0 ≤ soloScore G s₀ y k z L; linarith
  unfold y at hs
  rw [soloRow_rareSwitch _ hjk, soloRow_rareSwitch _ hik, expect_two_switches _ hij] at hs
  by_cases hzc : z = c
  · subst z
    rw [hc] at hs
    simp only [switchPolynomial, zero x hx, zero _ hi, zero _ hj, mul_zero, add_zero,
      zero_add] at hs
    have hbad : (FinDist.productD (soloRow (soloRow x i a) j b)).expect f < 0 := by
      rw [lin]
      exact sub_neg.mpr (harm.trans (mul_lt_mul_of_pos_left hFL hp))
    exact (mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg ht hbad)).not_ge hs
  · exact (hδ htδ z hzc).not_ge hs

end TwoControllers

end Uniform.Frontier.Cardozo

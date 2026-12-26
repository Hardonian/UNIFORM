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
    -- Choose `z < ℓi` sufficiently close to `ℓi` so both unsafe replies and safe weighted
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
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (Function.update x i (FinDist.pure a) j).pmf (b j))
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
            -- Simplify each `j ≠ i`: the `-Wj j * (x j).pmf (b j)` part gives `-Wj j * soloScore = 0`!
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
                        ((x j).pmf (b j) * ∏ k ∈ (Finset.univ.erase i).erase j, (x k).pmf (b k)) := by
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
              -- Express the first sum as `∑ c, wOpp j hji c * E_{soloRow (soloRow x i a) j c}[...]`.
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
                  simp only [Function.update_of_ne (Ne.symm hji), Function.update_self, FinDist.pure]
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
        have hd_neg : ∑ k : Idx, w k * φ z a k < 0 := lt_of_le_of_lt (hsafe_z a hasafe) (by linarith)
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
          have hcont_sum : ∀ {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ),
              (∀ k ∈ s, Continuous (F k)) → Continuous (fun γ => ∑ k ∈ s, F k γ) := by
            intro ι s F hF
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert k s hk ih =>
              simp_rw [Finset.sum_insert hk]
              exact (hF k (Finset.mem_insert_self k s)).add
                (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
          have hcont_prod : ∀ {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ),
              (∀ k ∈ s, Continuous (F k)) → Continuous (fun γ => ∏ k ∈ s, F k γ) := by
            intro ι s F hF
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert k s hk ih =>
              simp_rw [Finset.prod_insert hk]
              exact (hF k (Finset.mem_insert_self k s)).mul
                (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
          dsimp only [scoreCurve]
          exact hcont_sum Finset.univ _ fun b _ =>
            (continuous_const.mul (hcont_prod _ _ fun j _ => hcont_pmf j (b j))).mul (by fun_prop)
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
              have hcond : N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                  monDriftSum G s₀ x j₀ (⟨s₀, c⟩ :: h) := by
                simpa only [List.length_cons] using hdrift
              simp only [hcond, ↓reduceIte]
              linarith [htail_nn j₀]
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
        · -- Only player `i` triggered: both `σAll` and `σOne` switch to `shiftProfile (h.length+1) (pun i)`!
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
          (FinDist.productD (Function.update (soloRow x i a) j (FinDist.pure aj))).pmf c * g (c j) =
          (FinDist.productD (Function.update (soloRow x i a) j (FinDist.pure aj))).pmf c * g aj := by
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
              have hcond : N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) <
                  monDriftSum G s₀ x j₀ (⟨s₀, c⟩ :: h) := by
                simpa only [List.length_cons] using hdrift
              simp only [hcond, ↓reduceIte]
              linarith [htail_nn j₀]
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
              (cumStage G σAll i k (⟨s₀, c⟩ :: h) s₀ - cumStage G σStat i k (⟨s₀, c⟩ :: h) s₀)| := by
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
    -- Determine whether `a` triggers player `i`'s alarm at step `h.length + 1` (depends only on `a`!).
    let newDrift : ℝ := (soloLiveMean G s₀ x i a - gBar) + monDriftSum G s₀ x i h
    by_cases htrig : (x i).pmf a = 0 ∨ (N ≤ h.length + 1 ∧ α * ((h.length + 1 : ℕ) : ℝ) < newDrift)
    · -- Case A: `a` triggers player `i`'s alarm at `⟨s₀, c⟩ :: h` for every `c` in the support of `soloRow x i a`.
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
          have h1 := stayProb_add_exitProb G s₀ c
          nlinarith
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
      nlinarith [htot, hrew_le, hlive_le, hMean, hhaz0, hhaz1, hk_nn, hη, hα, hC, hD]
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
          · simp [hci] at h0; exact htrig.1 h0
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

end Uniform.Frontier.Cardozo

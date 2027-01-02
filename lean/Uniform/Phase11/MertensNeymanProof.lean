/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase11.SemialgCurve
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Phase 11 (Track A.3): Full Proof of Mertens--Neyman (1981) (`MertensNeyman1981Stmt`)

Closes `Uniform.Phase10.MertensNeyman1981.MertensNeyman1981Stmt` for **all** finite
two-player zero-sum stochastic games on `Uniform.MathEconLib991.Game` (arbitrary finite
state graphs, including non-absorbing cyclic games):

1. **Adaptive Discounting Potential Calculus (`lam`, `phi`, `phi_step_le`)**:
   For `β = 1 + 1 / (2K) > 1`, `λ(L) = L^(-β)` and `Φ(L) = L^(1 - β) / (β - 1)` satisfy
   the elementary two-MVT drift bound
   `Φ(L + Δ) - Φ(L) ≤ -λ(L) Δ + C₀² β (L - C₀)^(-β - 1)`.
2. **Finite-History Expectation Engine (`expectAt`)**:
   Pure finite-sum expectation recursion matching `Game.stage`, avoiding measure theory
   while preserving exact linearity and monotonicity.
3. **Mertens--Neyman Adaptive Strategy (`adaptiveL`, `adaptiveStrat0`)**:
   At each history `(h, s)`, Player 0 updates the effective horizon clock
   `L_{t+1} = max(M₀, L_t + r_t - v_{λ(L_t)}(s_{t+1}) + δ)` and plays the optimal
   stationary mixed action `optMix0` at `λ_t = L_t^(-β)`.
   - Telescoping the supermartingale `Y_t = Φ(L_t) - v_{λ_t}(s_t)` simultaneously yields:
     (a) `E[v_{λ_t}(s_t)] ≥ v_{λ(M₀)}(s₀) - Φ(M₀)` for all `t`, and
     (b) `∑_{t < n} E[λ_t] ≤ (2 / δ) (Φ(M₀) + 2 M)` uniformly in `n` and `τ₁`.
   - Combining with the deterministic clock-clamp bound yields Player 0's uniform Cesàro
     lower guarantee `GuaranteesLower G (fun x => average x n) v₀ ε σ₀`.
4. **Player-Swap Symmetry & Assembly (`mertensNeyman1981`)**:
   Applying the same construction to `swapGame G` gives Player 1's `GuaranteesUpper`, and
   `hasUniformValue_of_average` closes `MertensNeyman1981Stmt` completely.
-/

@[expose] public noncomputable section

open Finset Filter Topology
open Uniform.MathEconLib991 Uniform.Phase10.MertensNeyman1981
open Uniform.Phase11.MatrixMinmax Uniform.Phase11.SemialgCurve

namespace Uniform.Phase11.MertensNeymanProof

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Section 1: Adaptive Discounting Potential Calculus -/

/-- Adaptive discount weight `λ(L) = L^(-β)`. -/
def lam (β L : ℝ) : ℝ := L ^ (-β)

/-- Antiderivative potential `Φ(L) = L^(1 - β) / (β - 1)` satisfying `Φ'(L) = -λ(L)`. -/
def phi (β L : ℝ) : ℝ := L ^ (1 - β) / (β - 1)

lemma lam_pos {β L : ℝ} (hL : 0 < L) : 0 < lam β L :=
  Real.rpow_pos_of_pos hL (-β)

lemma lam_lt_one {β L : ℝ} (hβ : 0 < β) (hL : 1 < L) : lam β L < 1 := by
  unfold lam
  have h1 : L ^ (-β) < L ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hL (by linarith)
  simpa using h1

lemma lam_anti {β L₁ L₂ : ℝ} (hβ : 0 ≤ β) (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) :
    lam β L₂ ≤ lam β L₁ :=
  Real.rpow_le_rpow_of_nonpos hL₁ hle (by linarith)

lemma phi_pos {β L : ℝ} (hβ : 1 < β) (hL : 0 < L) : 0 < phi β L :=
  div_pos (Real.rpow_pos_of_pos hL (1 - β)) (sub_pos.mpr hβ)

lemma phi_anti {β L₁ L₂ : ℝ} (hβ : 1 < β) (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) :
    phi β L₂ ≤ phi β L₁ := by
  unfold phi
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hL₁ hle (by linarith)) (sub_pos.mpr hβ).le

lemma hasDerivAt_lam {β L : ℝ} (hL : 0 < L) :
    HasDerivAt (lam β) (-β * L ^ (-β - 1)) L := by
  unfold lam
  simpa using Real.hasDerivAt_rpow_const (p := -β) (Or.inl (ne_of_gt hL))

lemma hasDerivAt_phi {β L : ℝ} (hβ : 1 < β) (hL : 0 < L) :
    HasDerivAt (phi β) (-lam β L) L := by
  unfold phi lam
  have hd := (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl (ne_of_gt hL))).div_const (β - 1)
  have hval : (1 - β) * L ^ (1 - β - 1) / (β - 1) = -(L ^ (-β)) := by
    have hne : β - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hβ)
    have hexp : (1 - β - 1 : ℝ) = -β := by ring
    rw [hexp]
    field_simp [hne]
    ring
  rwa [hval] at hd

lemma abs_lam_sub_le {β C₀ L L' : ℝ} (hβ : 0 < β) (hC₀ : 0 < C₀) (hL : 2 * C₀ ≤ L)
    (hdiff : |L' - L| ≤ C₀) :
    |lam β L' - lam β L| ≤ β * (L - C₀) ^ (-β - 1) * |L' - L| := by
  have hLmC : 0 < L - C₀ := by linarith
  have hL'_ge : L - C₀ ≤ L' := by linarith [(abs_le.mp hdiff).1]
  have hL_ge : L - C₀ ≤ L := by linarith
  rcases lt_trichotomy L L' with hlt | rfl | hgt
  · have hcont : ContinuousOn (lam β) (Set.Icc L L') := fun t ht =>
      (hasDerivAt_lam (lt_of_lt_of_le hLmC (le_trans hL_ge ht.1))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo L L',
        DifferentiableWithinAt ℝ (lam β) (Set.Ioo L L') t := fun t ht =>
      (hasDerivAt_lam
        (lt_of_lt_of_le hLmC (le_trans hL_ge ht.1.le))).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (lam β) hlt hcont hderiv
    have hξ_ge : L - C₀ ≤ ξ := le_trans hL_ge hξ.1.le
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hLmC hξ_ge
    have hd : deriv (lam β) ξ = -β * ξ ^ (-β - 1) := (hasDerivAt_lam hξ_pos).deriv
    have heq : lam β L' - lam β L = (-β * ξ ^ (-β - 1)) * (L' - L) := by
      have hne : L' - L ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      rw [← hd, (eq_div_iff hne).mp hslope]
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos hβ,
      abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
    have hmono : ξ ^ (-β - 1) ≤ (L - C₀) ^ (-β - 1) :=
      Real.rpow_le_rpow_of_nonpos hLmC hξ_ge (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hβ.le) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn (lam β) (Set.Icc L' L) := fun t ht =>
      (hasDerivAt_lam (lt_of_lt_of_le hLmC (le_trans hL'_ge ht.1))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo L' L,
        DifferentiableWithinAt ℝ (lam β) (Set.Ioo L' L) t := fun t ht =>
      (hasDerivAt_lam
        (lt_of_lt_of_le hLmC (le_trans hL'_ge ht.1.le))).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (lam β) hgt hcont hderiv
    have hξ_ge : L - C₀ ≤ ξ := le_trans hL'_ge hξ.1.le
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hLmC hξ_ge
    have hd : deriv (lam β) ξ = -β * ξ ^ (-β - 1) := (hasDerivAt_lam hξ_pos).deriv
    have heq : lam β L - lam β L' = (-β * ξ ^ (-β - 1)) * (L - L') := by
      have hne : L - L' ≠ 0 := ne_of_gt (sub_pos.mpr hgt)
      rw [← hd, (eq_div_iff hne).mp hslope]
    rw [abs_sub_comm, heq, abs_mul, abs_mul, abs_neg, abs_of_pos hβ,
      abs_of_pos (Real.rpow_pos_of_pos hξ_pos _), abs_sub_comm]
    have hmono : ξ ^ (-β - 1) ≤ (L - C₀) ^ (-β - 1) :=
      Real.rpow_le_rpow_of_nonpos hLmC hξ_ge (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hβ.le) (abs_nonneg _)

/-- Elementary two-MVT potential drift bound:
`Φ(L + Δ) - Φ(L) ≤ -λ(L) * Δ + C₀^2 * β * (L - C₀)^(-β - 1)` whenever `2 C₀ ≤ L` and `|Δ| ≤ C₀`. -/
lemma phi_step_le {β C₀ L Δ : ℝ} (hβ : 1 < β) (hC₀ : 0 < C₀) (hL : 2 * C₀ ≤ L)
    (hΔ : |Δ| ≤ C₀) :
    phi β (L + Δ) - phi β L ≤ -lam β L * Δ + C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) := by
  have hβ0 : 0 < β := by linarith
  have hLmC : 0 < L - C₀ := by linarith
  have hLΔ_ge : L - C₀ ≤ L + Δ := by linarith [(abs_le.mp hΔ).1]
  have hL_ge : L - C₀ ≤ L := by linarith
  rcases lt_trichotomy 0 Δ with hΔpos | rfl | hΔneg
  · have hlt : L < L + Δ := by linarith
    have hcont : ContinuousOn (phi β) (Set.Icc L (L + Δ)) := fun t ht =>
      (hasDerivAt_phi hβ
        (lt_of_lt_of_le hLmC (le_trans hL_ge ht.1))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo L (L + Δ),
        DifferentiableWithinAt ℝ (phi β) (Set.Ioo L (L + Δ)) t := fun t ht =>
      (hasDerivAt_phi hβ
        (lt_of_lt_of_le hLmC (le_trans hL_ge ht.1.le))).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (phi β) hlt hcont hderiv
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hLmC (le_trans hL_ge hξ.1.le)
    have hd : deriv (phi β) ξ = -lam β ξ := (hasDerivAt_phi hβ hξ_pos).deriv
    have heq : phi β (L + Δ) - phi β L = -lam β ξ * Δ := by
      have hne : L + Δ - L ≠ 0 := by linarith
      have h1 := (eq_div_iff hne).mp hslope
      rw [hd] at h1
      linarith
    have hξ_diff : |ξ - L| ≤ C₀ := by
      rw [abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2, (abs_le.mp hΔ).2]
    have hlam := abs_lam_sub_le hβ0 hC₀ hL hξ_diff
    have herr : (lam β L - lam β ξ) * Δ ≤ C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) := by
      have h1 : (lam β L - lam β ξ) * Δ ≤ |lam β ξ - lam β L| * |Δ| := by
        calc (lam β L - lam β ξ) * Δ ≤ |(lam β L - lam β ξ) * Δ| := le_abs_self _
          _ = |lam β ξ - lam β L| * |Δ| := by rw [abs_mul, abs_sub_comm]
      have h2 : |lam β ξ - lam β L| * |Δ| ≤ (β * (L - C₀) ^ (-β - 1) * C₀) * C₀ := by
        have ha : |lam β ξ - lam β L| ≤ β * (L - C₀) ^ (-β - 1) * C₀ :=
          le_trans hlam (mul_le_mul_of_nonneg_left hξ_diff
            (mul_nonneg hβ0.le (Real.rpow_nonneg hLmC.le _)))
        exact mul_le_mul ha hΔ (abs_nonneg _)
          (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hLmC.le _)) hC₀.le)
      linarith [show (β * (L - C₀) ^ (-β - 1) * C₀) * C₀ =
        C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) by ring]
    linarith
  · simp only [add_zero, sub_self, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg (sq_nonneg C₀) hβ0.le) (Real.rpow_nonneg hLmC.le _)
  · have hlt : L + Δ < L := by linarith
    have hcont : ContinuousOn (phi β) (Set.Icc (L + Δ) L) := fun t ht =>
      (hasDerivAt_phi hβ
        (lt_of_lt_of_le hLmC (le_trans hLΔ_ge ht.1))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo (L + Δ) L,
        DifferentiableWithinAt ℝ (phi β) (Set.Ioo (L + Δ) L) t := fun t ht =>
      (hasDerivAt_phi hβ
        (lt_of_lt_of_le hLmC (le_trans hLΔ_ge ht.1.le))).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (phi β) hlt hcont hderiv
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hLmC (le_trans hLΔ_ge hξ.1.le)
    have hd : deriv (phi β) ξ = -lam β ξ := (hasDerivAt_phi hβ hξ_pos).deriv
    have heq : phi β (L + Δ) - phi β L = -lam β ξ * Δ := by
      have hne : L - (L + Δ) ≠ 0 := by linarith
      have h1 := (eq_div_iff hne).mp hslope
      rw [hd] at h1
      linarith
    have hξ_diff : |ξ - L| ≤ C₀ := by
      rw [abs_of_neg (sub_neg.mpr hξ.2)]
      linarith [hξ.1, (abs_le.mp hΔ).1]
    have hlam := abs_lam_sub_le hβ0 hC₀ hL hξ_diff
    have herr : (lam β L - lam β ξ) * Δ ≤ C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) := by
      have h1 : (lam β L - lam β ξ) * Δ ≤ |lam β ξ - lam β L| * |Δ| := by
        calc (lam β L - lam β ξ) * Δ ≤ |(lam β L - lam β ξ) * Δ| := le_abs_self _
          _ = |lam β ξ - lam β L| * |Δ| := by rw [abs_mul, abs_sub_comm]
      have h2 : |lam β ξ - lam β L| * |Δ| ≤ (β * (L - C₀) ^ (-β - 1) * C₀) * C₀ := by
        have ha : |lam β ξ - lam β L| ≤ β * (L - C₀) ^ (-β - 1) * C₀ :=
          le_trans hlam (mul_le_mul_of_nonneg_left hξ_diff
            (mul_nonneg hβ0.le (Real.rpow_nonneg hLmC.le _)))
        exact mul_le_mul ha hΔ (abs_nonneg _)
          (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hLmC.le _)) hC₀.le)
      linarith [show (β * (L - C₀) ^ (-β - 1) * C₀) * C₀ =
        C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) by ring]
    linarith

/-! ## Section 2: Finite-History Expectation Engine (`expectAt`) -/

section ExpectAt

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)]

/-- `t`-step expected value of a history-state observable `F : History A → S → ℝ` under
profile `σ`, starting from `(h, s)`. -/
def expectAt (G : Game (I := Fin 2) (S := S) A) (σ : Profile A)
    (F : History A → S → ℝ) : ℕ → History A → S → ℝ
  | 0, h, s => F h s
  | t + 1, h, s =>
    (jointLaw σ h s).expect fun a =>
      (G.transition s a).expect fun s' =>
        expectAt G σ F t (⟨s, a⟩ :: h) s'

lemma expectAt_zero (G : Game (I := Fin 2) (S := S) A) (σ : Profile A)
    (F : History A → S → ℝ) (h : History A) (s : S) :
    expectAt G σ F 0 h s = F h s := rfl

lemma expectAt_add (G : Game (I := Fin 2) (S := S) A) (σ : Profile A)
    (F₁ F₂ : History A → S → ℝ) :
    ∀ (t : ℕ) (h : History A) (s : S),
      expectAt G σ (fun h' s' => F₁ h' s' + F₂ h' s') t h s =
        expectAt G σ F₁ t h s + expectAt G σ F₂ t h s
  | 0, _, _ => rfl
  | t + 1, h, s => by
    unfold expectAt
    rw [← FinDist.expect_add]
    refine FinDist.expect_congr _ fun a => ?_
    rw [← FinDist.expect_add]
    exact FinDist.expect_congr _ fun s' => expectAt_add G σ F₁ F₂ t (⟨s, a⟩ :: h) s'

lemma expectAt_const (G : Game (I := Fin 2) (S := S) A) (σ : Profile A) (c : ℝ) :
    ∀ (t : ℕ) (h : History A) (s : S),
      expectAt G σ (fun _ _ => c) t h s = c
  | 0, _, _ => rfl
  | t + 1, h, s => by
    unfold expectAt
    calc (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun s' =>
            expectAt G σ (fun _ _ => c) t (⟨s, a⟩ :: h) s'))
        = (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun _ => c)) :=
          FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' =>
            expectAt_const G σ c t (⟨s, a⟩ :: h) s'
      _ = (jointLaw σ h s).expect (fun _ => c) :=
          FinDist.expect_congr _ fun a => FinDist.expect_const _ c
      _ = c := FinDist.expect_const _ c

lemma expectAt_const_mul (G : Game (I := Fin 2) (S := S) A) (σ : Profile A)
    (c : ℝ) (F : History A → S → ℝ) :
    ∀ (t : ℕ) (h : History A) (s : S),
      expectAt G σ (fun h' s' => c * F h' s') t h s = c * expectAt G σ F t h s
  | 0, _, _ => rfl
  | t + 1, h, s => by
    unfold expectAt
    rw [← FinDist.expect_mul_const]
    refine FinDist.expect_congr _ fun a => ?_
    rw [← FinDist.expect_mul_const]
    exact FinDist.expect_congr _ fun s' => expectAt_const_mul G σ c F t (⟨s, a⟩ :: h) s'

lemma expectAt_mono (G : Game (I := Fin 2) (S := S) A) (σ : Profile A)
    {F₁ F₂ : History A → S → ℝ} (hle : ∀ h s, F₁ h s ≤ F₂ h s) :
    ∀ (t : ℕ) (h : History A) (s : S),
      expectAt G σ F₁ t h s ≤ expectAt G σ F₂ t h s
  | 0, h, s => hle h s
  | t + 1, h, s => by
    unfold expectAt
    refine FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun s' => ?_
    exact expectAt_mono G σ hle t (⟨s, a⟩ :: h) s'

/-- One-step tower property: applying `expectAt` at time `t` to the one-step conditional
expectation of `F` equals `expectAt G σ F (t + 1)`. -/
lemma expectAt_step (G : Game (I := Fin 2) (S := S) A) (σ : Profile A)
    (F : History A → S → ℝ) :
    ∀ (t : ℕ) (h : History A) (s : S),
      expectAt G σ
          (fun h' s' => (jointLaw σ h' s').expect fun a =>
            (G.transition s' a).expect fun s'' => F (⟨s', a⟩ :: h') s'')
          t h s =
        expectAt G σ F (t + 1) h s
  | 0, _, _ => rfl
  | t + 1, h, s => by
    unfold expectAt
    refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
    exact expectAt_step G σ F t (⟨s, a⟩ :: h) s'

/-- `Game.stage` equals `expectAt` of the expected one-stage payoff. -/
lemma stage_eq_expectAt (G : Game (I := Fin 2) (S := S) A) (σ : Profile A) (i : Fin 2) :
    ∀ (t : ℕ) (h : History A) (s : S),
      G.stage σ i t h s =
        expectAt G σ (fun h' s' => (jointLaw σ h' s').expect ((G.stageGame s').payoff i)) t h s
  | 0, _, _ => rfl
  | t + 1, h, s => by
    unfold Game.stage expectAt
    refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
    exact stage_eq_expectAt G σ i t (⟨s, a⟩ :: h) s'

end ExpectAt

/-! ## Section 3: Mertens--Neyman Adaptive Strategy & Lower Guarantee -/

section AdaptiveStrategy

variable {S : Type} [Fintype S] [DecidableEq S]
variable {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Mertens--Neyman adaptive horizon clock `L_t`:
`L_{t+1} = max(M₀, L_t + r_t - v_{λ(L_t)}(s_{t+1}) + δ)`, recursively on newest-first
histories `h : History A`. -/
def adaptiveL (G : Game (I := Fin 2) (S := S) A) (β M₀ δ : ℝ) : History A → S → ℝ
  | [], _ => M₀
  | ⟨sPrev, aPrev⟩ :: hPrev, s =>
    let LPrev := adaptiveL G β M₀ δ hPrev sPrev
    max M₀ (LPrev + (G.stageGame sPrev).payoff 0 aPrev - vLamReal G (lam β LPrev) s + δ)

lemma adaptiveL_ge (G : Game (I := Fin 2) (S := S) A) (β M₀ δ : ℝ) :
    ∀ (h : History A) (s : S), M₀ ≤ adaptiveL G β M₀ δ h s
  | [], _ => le_rfl
  | ⟨_, _⟩ :: _, _ => le_max_left _ _

/-- Player `0`'s Mertens--Neyman adaptive strategy: at `(h, s)`, play the optimal
stationary mixed action of the `λ(L(h, s))`-discounted Shapley game. -/
def adaptiveStrat0 (G : Game (I := Fin 2) (S := S) A) {β M₀ : ℝ}
    (hβ : 0 < β) (hM₀ : 1 < M₀) (δ : ℝ) : Strategy A 0 :=
  fun h s =>
    let L := adaptiveL G β M₀ δ h s
    have hLgt1 : 1 < L := lt_of_lt_of_le hM₀ (adaptiveL_ge G β M₀ δ h s)
    optMix0 G (lam_pos (lt_trans zero_lt_one hLgt1)) (lam_lt_one hβ hLgt1) s

/-- **Player `0` Average Guarantee (Core Mertens--Neyman Theorem):**
For every finite two-player zero-sum stochastic game `G`, its limiting discounted value
`v₀ : S → ℝ` (from `exists_vLam_limit_and_variation G`) satisfies: for every `ε > 0`,
there exist a behavioral strategy `σ₀` and horizon `N > 0` such that
`GuaranteesLower G (fun x => average x n) v₀ ε σ₀` for all `n ≥ N`. -/
theorem exists_average_guaranteesLower_of_vLam_limit
    (G : Game (I := Fin 2) (S := S) A)
    {v₀ : S → ℝ} {K : ℕ} {C lStar : ℝ}
    (hK1 : 1 ≤ K) (hC0 : 0 < C) (hlStar0 : 0 < lStar) (hlStar1 : lStar < 1)
    (hv₀_tend : ∀ s, Tendsto (fun l => vLamReal G l s) (𝓝[>] 0) (𝓝 (v₀ s)))
    (hv_var : ∀ s l₁ l₂, 0 < l₁ → l₁ ≤ l₂ → l₂ ≤ lStar →
      |vLamReal G l₂ s - vLamReal G l₁ s| ≤ C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) * (l₂ - l₁)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (σ₀ : Strategy A 0) (N : ℕ), 0 < N ∧
        ∀ n ≥ N, GuaranteesLower G (fun x => average x n) v₀ ε σ₀ := by
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let M : ℝ := G.payoffBound
  have hM_nn : 0 ≤ M := G.payoffBound_nonneg
  let C₀ : ℝ := 2 * M + δ + 1
  have hC₀ : 0 < C₀ := by positivity
  let β : ℝ := 1 + 1 / (2 * (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hβ_gt1 : 1 < β := by
    dsimp only [β]
    linarith [div_pos one_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ_gt1
  have hβm1_pos : 0 < β - 1 := sub_pos.mpr hβ_gt1
  -- Constants for the asymptotic error estimate `(Const₁ + Const₂) * L ^ (-(1 / (2K)))`.
  let Const₁ : ℝ := C * (2 : ℝ) ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * (C₀ * β * (2 : ℝ) ^ (β + 1))
  let Const₂ : ℝ := C₀ ^ 2 * β * (2 : ℝ) ^ (β + 1)
  have hConst₁_nn : 0 ≤ Const₁ := by positivity
  have hConst₂_nn : 0 ≤ Const₂ := by positivity
  -- Choose `M₀` sufficiently large using `Filter.Eventually` at `atTop`.
  have hEv1 : ∀ᶠ L : ℝ in atTop, max 2 (2 * C₀) ≤ L := eventually_ge_atTop _
  have hEv2 : ∀ᶠ L : ℝ in atTop, lam β L ≤ lStar := by
    have ht : Tendsto (fun L : ℝ => L ^ (-β)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hβ_pos
    filter_upwards [ht.eventually (Iio_mem_nhds hlStar0)] with L hL
    exact hL.le
  have hEv3 : ∀ᶠ L : ℝ in atTop, phi β L ≤ δ := by
    have ht : Tendsto (fun L : ℝ => L ^ (-(β - 1)) / (β - 1)) atTop (𝓝 (0 / (β - 1))) :=
      (tendsto_rpow_neg_atTop hβm1_pos).div_const (β - 1)
    rw [zero_div] at ht
    filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with L hL
    have heq : phi β L = L ^ (-(β - 1)) / (β - 1) := by unfold phi; congr 2; ring
    rw [heq]; exact hL.le
  have hEv4 : ∀ᶠ L : ℝ in atTop,
      (Const₁ + Const₂) * L ^ (-(1 / (2 * (K : ℝ)))) ≤ δ / 2 := by
    have hexp_pos : 0 < 1 / (2 * (K : ℝ)) := by positivity
    have ht : Tendsto (fun L : ℝ => (Const₁ + Const₂) * L ^ (-(1 / (2 * (K : ℝ)))))
        atTop (𝓝 ((Const₁ + Const₂) * 0)) :=
      (tendsto_rpow_neg_atTop hexp_pos).const_mul (Const₁ + Const₂)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (Iio_mem_nhds (half_pos hδ))] with L hL
    exact hL.le
  have hEv5 : ∀ᶠ L : ℝ in atTop, ∀ s : S, |vLamReal G (lam β L) s - v₀ s| ≤ δ := by
    have hper : ∀ s : S, ∀ᶠ L : ℝ in atTop, |vLamReal G (lam β L) s - v₀ s| ≤ δ := by
      intro s
      have hlam_tend : Tendsto (lam β) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_rpow_neg_atTop hβ_pos)
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL; exact lam_pos hL)
      have hcomp := (hv₀_tend s).comp hlam_tend
      filter_upwards [hcomp.eventually (Metric.ball_mem_nhds (v₀ s) hδ)] with L hL
      rw [Real.dist_eq] at hL
      exact hL.le
    rw [eventually_all]
    exact hper
  obtain ⟨M₀, ⟨⟨⟨⟨hM₀_base, hM₀_lStar⟩, hM₀_phi⟩, hM₀_err⟩, hM₀_v₀⟩⟩ :=
    ((((hEv1.and hEv2).and hEv3).and hEv4).and hEv5).exists
  have hM₀_ge2 : 2 ≤ M₀ := le_trans (le_max_left _ _) hM₀_base
  have hM₀_ge2C : 2 * C₀ ≤ M₀ := le_trans (le_max_right _ _) hM₀_base
  have hM₀_gt1 : 1 < M₀ := by linarith
  have hM₀_pos : 0 < M₀ := by linarith
  -- Key variation + Taylor error estimate for any `L ≥ M₀` and `|L' - L| ≤ C₀`.
  have hError_bound : ∀ (L L' : ℝ) (s' : S), M₀ ≤ L → M₀ ≤ L' → |L' - L| ≤ C₀ →
      |vLamReal G (lam β L) s' - vLamReal G (lam β L') s'| +
        C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) ≤ (δ / 2) * lam β L := by
    intro L L' s' hLM hL'M hdiff
    have hL_ge2C : 2 * C₀ ≤ L := le_trans hM₀_ge2C hLM
    have hL_ge1 : 1 ≤ L := by linarith
    have hL_pos : 0 < L := by linarith
    have hL'_pos : 0 < L' := by linarith
    have hLmC_ge : L / 2 ≤ L - C₀ := by linarith
    have hLmC_pos : 0 < L - C₀ := by linarith
    have hLhalf_pos : 0 < L / 2 := half_pos hL_pos
    have h2L_ge_L' : L' ≤ 2 * L := by linarith [(abs_le.mp hdiff).2]
    have h2L_pos : 0 < 2 * L := by positivity
    -- Bound `(L - C₀) ^ (-β - 1) ≤ 2^(β+1) * L^(-1) * lam β L`.
    have hpow_LmC : (L - C₀) ^ (-β - 1) ≤ (2 : ℝ) ^ (β + 1) * L ^ (-1 : ℝ) * lam β L := by
      have h1 : (L - C₀) ^ (-β - 1) ≤ (L / 2) ^ (-β - 1) :=
        Real.rpow_le_rpow_of_nonpos hLhalf_pos hLmC_ge (by linarith)
      have h2 : (L / 2) ^ (-β - 1) = (2 : ℝ) ^ (β + 1) * L ^ (-1 : ℝ) * lam β L := by
        rw [div_eq_mul_inv, Real.mul_rpow hL_pos.le (inv_nonneg.mpr zero_le_two),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        unfold lam
        rw [show -(-β - 1) = β + 1 by ring, mul_comm (L ^ (-β - 1)), mul_assoc,
          ← Real.rpow_add hL_pos, show (-1 : ℝ) + -β = -β - 1 by ring]
      linarith
    -- Bound `|lam β L' - lam β L| ≤ C₀ * β * 2^(β+1) * L^(-1) * lam β L`.
    have hlam_diff : |lam β L' - lam β L| ≤
        (C₀ * β * (2 : ℝ) ^ (β + 1)) * L ^ (-1 : ℝ) * lam β L := by
      have h1 := abs_lam_sub_le hβ_pos hC₀ hL_ge2C hdiff
      have h2 : β * (L - C₀) ^ (-β - 1) * |L' - L| ≤
          β * ((2 : ℝ) ^ (β + 1) * L ^ (-1 : ℝ) * lam β L) * C₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_LmC hβ_pos.le) hdiff (abs_nonneg _)
          (mul_nonneg hβ_pos.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (Real.rpow_nonneg hL_pos.le _)) (lam_pos hL_pos).le))
      linarith [show β * ((2 : ℝ) ^ (β + 1) * L ^ (-1 : ℝ) * lam β L) * C₀ =
        (C₀ * β * (2 : ℝ) ^ (β + 1)) * L ^ (-1 : ℝ) * lam β L by ring]
    -- Bound `|vLamReal G (lam β L) s' - vLamReal G (lam β L') s'|`.
    have hlam_min_ge : (2 * L) ^ (-β) ≤ min (lam β L) (lam β L') := by
      refine le_min (lam_anti hβ_pos.le hL_pos (by linarith)) (lam_anti hβ_pos.le hL'_pos h2L_ge_L')
    have hlam_max_le : max (lam β L) (lam β L') ≤ lStar :=
      max_le (le_trans (lam_anti hβ_pos.le hM₀_pos hLM) hM₀_lStar)
        (le_trans (lam_anti hβ_pos.le hM₀_pos hL'M) hM₀_lStar)
    have hexp_nonpos : (1 : ℝ) / (K : ℝ) - 1 ≤ 0 := by
      have hKge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hdiv : (1 : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hKge
      linarith
    have hv_diff : |vLamReal G (lam β L) s' - vLamReal G (lam β L') s'| ≤
        Const₁ * L ^ (-(1 / (2 * (K : ℝ)))) * lam β L := by
      let l₁ := min (lam β L) (lam β L')
      let l₂ := max (lam β L) (lam β L')
      have hl₁_pos : 0 < l₁ := lt_min (lam_pos hL_pos) (lam_pos hL'_pos)
      have hvar_raw : |vLamReal G (lam β L) s' - vLamReal G (lam β L') s'| ≤
          C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) * |lam β L' - lam β L| := by
        rcases le_total (lam β L) (lam β L') with hle | hle
        · have hl1e : l₁ = lam β L := min_eq_left hle
          have hsub : |lam β L' - lam β L| = lam β L' - lam β L :=
            abs_of_nonneg (sub_nonneg.mpr hle)
          rw [abs_sub_comm, hsub, hl1e]
          exact hv_var s' (lam β L) (lam β L') (lam_pos hL_pos) hle
            (le_trans (le_max_right _ _) hlam_max_le)
        · have hl1e : l₁ = lam β L' := min_eq_right hle
          have hsub : |lam β L' - lam β L| = lam β L - lam β L' := by
            rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hle)
          rw [hsub, hl1e]
          exact hv_var s' (lam β L') (lam β L) (lam_pos hL'_pos) hle
            (le_trans (le_max_left _ _) hlam_max_le)
      have hl₁_rpow : l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) ≤
          (2 : ℝ) ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) := by
        have h1 : l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) ≤ ((2 * L) ^ (-β)) ^ ((1 : ℝ) / (K : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2L_pos _) hlam_min_ge hexp_nonpos
        have h2 : ((2 * L) ^ (-β)) ^ ((1 : ℝ) / (K : ℝ) - 1) =
            (2 : ℝ) ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) := by
          rw [← Real.rpow_mul h2L_pos.le, Real.mul_rpow zero_le_two hL_pos.le]
        exact h2 ▸ h1
      have hprod1 : C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) * |lam β L' - lam β L| ≤
          Const₁ * (L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-1 : ℝ)) * lam β L := by
        have hA : C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) ≤
            C * ((2 : ℝ) ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hl₁_rpow hC0.le
        have hB := mul_le_mul hA hlam_diff (abs_nonneg _)
          (mul_nonneg hC0.le
            (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hL_pos.le _)))
        have hring :
            C * ((2 : ℝ) ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1))) *
              ((C₀ * β * (2 : ℝ) ^ (β + 1)) * L ^ (-1 : ℝ) * lam β L) =
            Const₁ * (L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-1 : ℝ)) * lam β L := by
          dsimp only [Const₁]; ring
        linarith
      have hpow_comb : L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-1 : ℝ) ≤
          L ^ (-(1 / (2 * (K : ℝ)))) := by
        rw [← Real.rpow_add hL_pos]
        refine Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_
        have hcalc : -β * ((1 : ℝ) / (K : ℝ) - 1) + -1 =
            -(1 / (2 * (K : ℝ))) - 1 / (2 * (K : ℝ) ^ 2) := by
          dsimp only [β]
          field_simp [ne_of_gt hK_pos]
          ring
        rw [hcalc]
        have hpos_sq : 0 ≤ 1 / (2 * (K : ℝ) ^ 2) := by positivity
        linarith
      have hfinal : Const₁ * (L ^ (-β * ((1 : ℝ) / (K : ℝ) - 1)) * L ^ (-1 : ℝ)) * lam β L ≤
          Const₁ * L ^ (-(1 / (2 * (K : ℝ)))) * lam β L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_comb hConst₁_nn)
          (lam_pos hL_pos).le
      exact le_trans hvar_raw (le_trans hprod1 hfinal)
    have htaylor_bound : C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) ≤
        Const₂ * L ^ (-(1 / (2 * (K : ℝ)))) * lam β L := by
      have h1 : C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) ≤
          Const₂ * L ^ (-1 : ℝ) * lam β L := by
        have h := mul_le_mul_of_nonneg_left hpow_LmC (mul_nonneg (sq_nonneg C₀) hβ_pos.le)
        have hring : C₀ ^ 2 * β * ((2 : ℝ) ^ (β + 1) * L ^ (-1 : ℝ) * lam β L) =
            Const₂ * L ^ (-1 : ℝ) * lam β L := by dsimp only [Const₂]; ring
        linarith
      have h2 : L ^ (-1 : ℝ) ≤ L ^ (-(1 / (2 * (K : ℝ)))) := by
        refine Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_
        have hKge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hdiv : 1 / (2 * (K : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hConst₂_nn)
        (lam_pos hL_pos).le)
    have hL_dec : L ^ (-(1 / (2 * (K : ℝ)))) ≤ M₀ ^ (-(1 / (2 * (K : ℝ)))) := by
      have hpos : (0 : ℝ) < 1 / (2 * (K : ℝ)) := by positivity
      exact Real.rpow_le_rpow_of_nonpos hM₀_pos hLM (by linarith)
    have hsum : |vLamReal G (lam β L) s' - vLamReal G (lam β L') s'| +
        C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) ≤
        ((Const₁ + Const₂) * M₀ ^ (-(1 / (2 * (K : ℝ))))) * lam β L := by
      have hadd : (Const₁ + Const₂) * L ^ (-(1 / (2 * (K : ℝ)))) ≤
          (Const₁ + Const₂) * M₀ ^ (-(1 / (2 * (K : ℝ)))) :=
        mul_le_mul_of_nonneg_left hL_dec (add_nonneg hConst₁_nn hConst₂_nn)
      have hmul := mul_le_mul_of_nonneg_right hadd (lam_pos (β := β) hL_pos).le
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right hM₀_err (lam_pos hL_pos).le)
  -- Assemble the adaptive strategy `σ₀` and compute explicit horizon `N`.
  let σ₀ : Strategy A 0 := adaptiveStrat0 G hβ_pos hM₀_gt1 δ
  let K_lam : ℝ := (2 / δ) * (phi β M₀ + 2 * M)
  have hK_lam_nn : 0 ≤ K_lam :=
    mul_nonneg (div_nonneg (by norm_num) hδ.le)
      (add_nonneg (phi_pos hβ_gt1 hM₀_pos).le (by linarith))
  let K_tot : ℝ := (C₀ * (M₀ + C₀) ^ β + δ / 2) * K_lam
  have hK_tot_nn : 0 ≤ K_tot :=
    mul_nonneg (add_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg (by linarith) _)) (by positivity))
      hK_lam_nn
  let N : ℕ := Nat.ceil (K_tot / δ) + 1
  refine ⟨σ₀, N, Nat.succ_pos _, fun n hn s₀ τ₁ => ?_⟩
  let σ : Profile A := twoPlayerProfile σ₀ τ₁
  let Lfn : History A → S → ℝ := adaptiveL G β M₀ δ
  let lamFn : History A → S → ℝ := fun h s => lam β (Lfn h s)
  let vFn : History A → S → ℝ := fun h s => vLamReal G (lamFn h s) s
  let Yfn : History A → S → ℝ := fun h s => phi β (Lfn h s) - vFn h s
  -- Step 1: One-step supermartingale inequality for `Yfn`.
  have hY_step : ∀ (h : History A) (s : S),
      ((jointLaw σ h s).expect fun a =>
        (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s') - Yfn h s ≤
        -(δ / 2) * lamFn h s := by
    intro h s
    let L := Lfn h s
    have hLM : M₀ ≤ L := adaptiveL_ge G β M₀ δ h s
    have hLgt1 : 1 < L := lt_of_lt_of_le hM₀_gt1 hLM
    have hLpos : 0 < L := lt_trans zero_lt_one hLgt1
    have hLge2C : 2 * C₀ ≤ L := le_trans hM₀_ge2C hLM
    have hl0 : 0 < lam β L := lam_pos hLpos
    have hl1 : lam β L < 1 := lam_lt_one hβ_pos hLgt1
    -- For every `(a, s')`, bound `Yfn (⟨s, a⟩ :: h) s' - phi β L`.
    have hpoint : ∀ (a : JointAction A s) (s' : S),
        Yfn (⟨s, a⟩ :: h) s' - phi β L ≤
          -lam β L * ((G.stageGame s).payoff 0 a - vLamReal G (lam β L) s' + δ) -
            vLamReal G (lam β L) s' + (δ / 2) * lam β L := by
      intro a s'
      let Δ := (G.stageGame s).payoff 0 a - vLamReal G (lam β L) s' + δ
      have hΔ : |Δ| ≤ C₀ := by
        have hr := G.abs_payoff_le_payoffBound 0 s a
        have hv : |vLamReal G (lam β L) s'| ≤ M := by
          rw [vLamReal_eq G hl0 hl1 s']; exact abs_vLam_le G hl0 hl1 s'
        dsimp only [Δ, C₀, M]
        have h1 := abs_le.mp hr
        have h2 := abs_le.mp hv
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, hδ], by linarith only [h1.2, h2.1, hδ]⟩
      let L' := max M₀ (L + Δ)
      have hL'_eq : Lfn (⟨s, a⟩ :: h) s' = L' := by
        dsimp only [Lfn, adaptiveL, L', Δ, L]
        congr 1; ring
      have hL'_M : M₀ ≤ L' := le_max_left _ _
      have hL'_diff : |L' - L| ≤ C₀ := by
        have hΔb := abs_le.mp hΔ
        refine abs_le.mpr ⟨?_, ?_⟩
        · have hge : L + Δ ≤ L' := le_max_right _ _
          linarith only [hge, hΔb.1]
        · have hle1 : L' ≤ max M₀ (L + C₀) := max_le_max_left M₀ (by linarith only [hΔb.2])
          have hmax : max M₀ (L + C₀) = L + C₀ := max_eq_right (by linarith only [hLM, hC₀])
          linarith only [hle1, hmax]
      have hphi_le : phi β L' - phi β L ≤
          -lam β L * Δ + C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) := by
        have h1 : phi β L' ≤ phi β (L + Δ) :=
          phi_anti hβ_gt1 (by linarith only [(abs_le.mp hΔ).1, hLge2C, hC₀]) (le_max_right _ _)
        have h2 := phi_step_le hβ_gt1 hC₀ hLge2C hΔ
        linarith only [h1, h2]
      have herr := hError_bound L L' s' hLM hL'_M hL'_diff
      have hv_split : -vLamReal G (lam β L') s' ≤
          -vLamReal G (lam β L) s' + |vLamReal G (lam β L) s' - vLamReal G (lam β L') s'| := by
        have h := le_abs_self (vLamReal G (lam β L) s' - vLamReal G (lam β L') s')
        linarith only [h]
      change phi β (Lfn (⟨s, a⟩ :: h) s') - vLamReal G (lam β (Lfn (⟨s, a⟩ :: h) s')) s' -
          phi β L ≤ _
      rw [hL'_eq]
      linarith only [hphi_le, herr, hv_split]
    -- Integrate `hpoint` over `(a, s')` and apply Shapley optimality of `optMix0`.
    have hshap : vLam G hl0 hl1 s ≤
        (jointLaw σ h s).expect (fun a =>
          lam β L * (G.stageGame s).payoff 0 a +
            (1 - lam β L) * (G.transition s a).expect (vLam G hl0 hl1)) := by
      change vLam G hl0 hl1 s ≤
        (jointLaw (twoPlayerProfile σ₀ τ₁) h s).expect _
      rw [expect_jointLaw_twoPlayer]
      calc vLam G hl0 hl1 s = (τ₁ h s).expect (fun _ => vLam G hl0 hl1 s) :=
            ((τ₁ h s).expect_const _).symm
        _ ≤ (τ₁ h s).expect (fun a₁ =>
              (σ₀ h s).expect fun a₀ => shapleyMatrix G (lam β L) (vLam G hl0 hl1) s a₀ a₁) :=
            (τ₁ h s).expect_mono fun a₁ => optMix0_ge G hl0 hl1 s a₁
    have hexp_bound : ((jointLaw σ h s).expect fun a =>
        (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s' - phi β L) ≤
        vLam G hl0 hl1 s -
          (jointLaw σ h s).expect (fun a =>
            lam β L * (G.stageGame s).payoff 0 a +
              (1 - lam β L) * (G.transition s a).expect (vLam G hl0 hl1)) -
          vLam G hl0 hl1 s - (δ / 2) * lam β L := by
      have h1 : ((jointLaw σ h s).expect fun a =>
          (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s' - phi β L) ≤
          ((jointLaw σ h s).expect fun a =>
            (G.transition s a).expect fun s' =>
              -lam β L * ((G.stageGame s).payoff 0 a - vLamReal G (lam β L) s' + δ) -
                vLamReal G (lam β L) s' + (δ / 2) * lam β L) :=
        FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun s' => hpoint a s'
      have h2 : ∀ a : JointAction A s,
          ((G.transition s a).expect fun s' =>
            -lam β L * ((G.stageGame s).payoff 0 a - vLamReal G (lam β L) s' + δ) -
              vLamReal G (lam β L) s' + (δ / 2) * lam β L) =
          -(lam β L * (G.stageGame s).payoff 0 a +
              (1 - lam β L) * (G.transition s a).expect (vLam G hl0 hl1)) -
            (δ / 2) * lam β L := by
        intro a
        have hcongr : ∀ s',
            -lam β L * ((G.stageGame s).payoff 0 a - vLamReal G (lam β L) s' + δ) -
              vLamReal G (lam β L) s' + (δ / 2) * lam β L =
            -(lam β L * (G.stageGame s).payoff 0 a + (δ / 2) * lam β L) +
              (-(1 - lam β L)) * vLam G hl0 hl1 s' := by
          intro s'; rw [vLamReal_eq G hl0 hl1 s']; ring
        rw [FinDist.expect_congr _ hcongr, FinDist.expect_add, FinDist.expect_const,
          FinDist.expect_mul_const]
        ring
      have h3 : ((jointLaw σ h s).expect fun a =>
          -(lam β L * (G.stageGame s).payoff 0 a +
              (1 - lam β L) * (G.transition s a).expect (vLam G hl0 hl1)) -
            (δ / 2) * lam β L) =
          -((jointLaw σ h s).expect fun a =>
              lam β L * (G.stageGame s).payoff 0 a +
                (1 - lam β L) * (G.transition s a).expect (vLam G hl0 hl1)) -
            (δ / 2) * lam β L := by
        have hsub : ∀ a,
            -(lam β L * (G.stageGame s).payoff 0 a +
                (1 - lam β L) * (G.transition s a).expect (vLam G hl0 hl1)) -
              (δ / 2) * lam β L =
            (-1 : ℝ) * (lam β L * (G.stageGame s).payoff 0 a +
                (1 - lam β L) * (G.transition s a).expect (vLam G hl0 hl1)) +
              (-(δ / 2) * lam β L) := fun _ => by ring
        rw [FinDist.expect_congr _ hsub, FinDist.expect_add, FinDist.expect_mul_const,
          FinDist.expect_const]
        ring
      rw [FinDist.expect_congr _ h2, h3] at h1
      linarith
    have hshift_lhs : ((jointLaw σ h s).expect fun a =>
        (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s' - phi β L) =
        ((jointLaw σ h s).expect fun a =>
          (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s') - phi β L := by
      have h1 : ∀ a, ((G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s' - phi β L) =
          ((G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s') + (-phi β L) := fun a => by
        have := FinDist.expect_add (G.transition s a)
          (fun s' => Yfn (⟨s, a⟩ :: h) s') (fun _ => -phi β L)
        rw [FinDist.expect_const] at this
        simpa [sub_eq_add_neg] using this
      rw [FinDist.expect_congr _ h1, FinDist.expect_add, FinDist.expect_const]
      ring
    rw [hshift_lhs] at hexp_bound
    have hv_eq : vFn h s = vLam G hl0 hl1 s := vLamReal_eq G hl0 hl1 s
    change ((jointLaw σ h s).expect fun a =>
        (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s') -
      (phi β L - vFn h s) ≤ -(δ / 2) * lam β L
    rw [hv_eq]
    linarith
  -- Step 2: Lift `hY_step` to `expectAt` at every time `t`.
  have hY_t : ∀ t : ℕ,
      expectAt G σ Yfn (t + 1) [] s₀ - expectAt G σ Yfn t [] s₀ ≤
        -(δ / 2) * expectAt G σ lamFn t [] s₀ := by
    intro t
    have h1 := expectAt_mono G σ (fun h s => hY_step h s) t [] s₀
    have hlhs : expectAt G σ (fun h s =>
          ((jointLaw σ h s).expect fun a =>
            (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s') - Yfn h s) t [] s₀ =
        expectAt G σ Yfn (t + 1) [] s₀ - expectAt G σ Yfn t [] s₀ := by
      have hsub : (fun h s =>
            ((jointLaw σ h s).expect fun a =>
              (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s') - Yfn h s) =
          (fun h s =>
            ((jointLaw σ h s).expect fun a =>
              (G.transition s a).expect fun s' => Yfn (⟨s, a⟩ :: h) s') + (-1 : ℝ) * Yfn h s) := by
        funext h s; ring
      rw [hsub, expectAt_add, expectAt_const_mul, expectAt_step]
      ring
    rw [hlhs, expectAt_const_mul] at h1
    exact h1
  -- Telescoping sum of `hY_t` from `0` to `k - 1`.
  have hY_tele : ∀ k : ℕ,
      expectAt G σ Yfn k [] s₀ - Yfn [] s₀ ≤
        -(δ / 2) * ∑ t ∈ Finset.range k, expectAt G σ lamFn t [] s₀ := by
    intro k
    induction k with
    | zero => simp [expectAt_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hY_t m]
  -- Consequence (a): `∑_{t < n} E[lamFn t] ≤ K_lam`.
  have hSum_lam : ∑ t ∈ Finset.range n, expectAt G σ lamFn t [] s₀ ≤ K_lam := by
    have hY0_le : Yfn [] s₀ ≤ phi β M₀ + M := by
      have hl0 : 0 < lam β M₀ := lam_pos hM₀_pos
      have hl1 : lam β M₀ < 1 := lam_lt_one hβ_pos hM₀_gt1
      have hv : |vFn [] s₀| ≤ M := by
        change |vLamReal G (lam β M₀) s₀| ≤ M
        rw [vLamReal_eq G hl0 hl1 s₀]; exact abs_vLam_le G hl0 hl1 s₀
      have h1 := (abs_le.mp hv).1
      change phi β M₀ - vFn [] s₀ ≤ phi β M₀ + M
      linarith
    have hYn_ge : -M ≤ expectAt G σ Yfn n [] s₀ := by
      have hpt : ∀ h s, -M ≤ Yfn h s := by
        intro h s
        have hLM : M₀ ≤ Lfn h s := adaptiveL_ge G β M₀ δ h s
        have hLgt1 : 1 < Lfn h s := lt_of_lt_of_le hM₀_gt1 hLM
        have hLpos : 0 < Lfn h s := lt_trans zero_lt_one hLgt1
        have hphi_nn : 0 ≤ phi β (Lfn h s) := (phi_pos hβ_gt1 hLpos).le
        have hv : |vFn h s| ≤ M := by
          change |vLamReal G (lam β (Lfn h s)) s| ≤ M
          rw [vLamReal_eq G (lam_pos hLpos) (lam_lt_one hβ_pos hLgt1) s]
          exact abs_vLam_le G _ _ s
        have h2 := (abs_le.mp hv).2
        change -M ≤ phi β (Lfn h s) - vFn h s
        linarith
      calc -M = expectAt G σ (fun _ _ => -M) n [] s₀ := (expectAt_const G σ (-M) n [] s₀).symm
        _ ≤ expectAt G σ Yfn n [] s₀ := expectAt_mono G σ hpt n [] s₀
    have htele := hY_tele n
    have hmul : (δ / 2) * ∑ t ∈ Finset.range n, expectAt G σ lamFn t [] s₀ ≤ phi β M₀ + 2 * M := by
      linarith
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hdiv : ∑ t ∈ Finset.range n, expectAt G σ lamFn t [] s₀ ≤ (phi β M₀ + 2 * M) / (δ / 2) :=
      (le_div_iff₀' hδ2).mpr hmul
    have heq : (phi β M₀ + 2 * M) / (δ / 2) = K_lam := by
      dsimp only [K_lam]; field_simp [ne_of_gt hδ]
    linarith
  -- Consequence (b): `∀ k, v₀ s₀ - 2 * δ ≤ expectAt G σ vFn k [] s₀`.
  have hV_ge : ∀ k : ℕ, v₀ s₀ - 2 * δ ≤ expectAt G σ vFn k [] s₀ := by
    intro k
    have hlam_nn : ∀ t, 0 ≤ expectAt G σ lamFn t [] s₀ := fun t => by
      calc (0 : ℝ) = expectAt G σ (fun _ _ => 0) t [] s₀ := (expectAt_const G σ 0 t [] s₀).symm
        _ ≤ expectAt G σ lamFn t [] s₀ := expectAt_mono G σ (fun h s =>
            (lam_pos (lt_of_lt_of_le hM₀_pos (adaptiveL_ge G β M₀ δ h s))).le) t [] s₀
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range k, expectAt G σ lamFn t [] s₀ :=
      Finset.sum_nonneg fun t _ => hlam_nn t
    have hYk : expectAt G σ Yfn k [] s₀ ≤ Yfn [] s₀ := by
      have h1 := hY_tele k
      nlinarith
    have hphi_nn : 0 ≤ expectAt G σ (fun h s => phi β (Lfn h s)) k [] s₀ := by
      calc (0 : ℝ) = expectAt G σ (fun _ _ => 0) k [] s₀ := (expectAt_const G σ 0 k [] s₀).symm
        _ ≤ expectAt G σ (fun h s => phi β (Lfn h s)) k [] s₀ :=
            expectAt_mono G σ (fun h s =>
              (phi_pos hβ_gt1 (lt_of_lt_of_le hM₀_pos (adaptiveL_ge G β M₀ δ h s))).le) k [] s₀
    have hY_decomp : expectAt G σ Yfn k [] s₀ =
        expectAt G σ (fun h s => phi β (Lfn h s)) k [] s₀ - expectAt G σ vFn k [] s₀ := by
      have heq : Yfn = fun h s => phi β (Lfn h s) + (-1 : ℝ) * vFn h s := by
        funext h s; dsimp only [Yfn]; ring
      rw [heq, expectAt_add, expectAt_const_mul]; ring
    have hv₀_close := (abs_le.mp (hM₀_v₀ s₀)).1
    change v₀ s₀ - 2 * δ ≤ expectAt G σ vFn k [] s₀
    have hY0_eq : Yfn [] s₀ = phi β M₀ - vLamReal G (lam β M₀) s₀ := rfl
    linarith
  -- Step 3: Deterministic clock-clamp bound at every `(h, s, a, s')`.
  have hL_point : ∀ (h : History A) (s : S) (a : JointAction A s) (s' : S),
      Lfn (⟨s, a⟩ :: h) s' - Lfn h s ≤
        (G.stageGame s).payoff 0 a - vFn (⟨s, a⟩ :: h) s' + δ +
          (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s := by
    intro h s a s'
    let L := Lfn h s
    have hLM : M₀ ≤ L := adaptiveL_ge G β M₀ δ h s
    have hLgt1 : 1 < L := lt_of_lt_of_le hM₀_gt1 hLM
    have hLpos : 0 < L := lt_trans zero_lt_one hLgt1
    have hl0 : 0 < lam β L := lam_pos hLpos
    have hl1 : lam β L < 1 := lam_lt_one hβ_pos hLgt1
    let Δ := (G.stageGame s).payoff 0 a - vLamReal G (lam β L) s' + δ
    have hΔ : |Δ| ≤ C₀ := by
      have hr := G.abs_payoff_le_payoffBound 0 s a
      have hv : |vLamReal G (lam β L) s'| ≤ M := by
        rw [vLamReal_eq G hl0 hl1 s']; exact abs_vLam_le G hl0 hl1 s'
      dsimp only [Δ, C₀, M]
      have h1 := abs_le.mp hr
      have h2 := abs_le.mp hv
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, hδ], by linarith only [h1.2, h2.1, hδ]⟩
    let L' := max M₀ (L + Δ)
    have hL'_M : M₀ ≤ L' := le_max_left _ _
    have hL'_diff : |L' - L| ≤ C₀ := by
      have hΔb := abs_le.mp hΔ
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hge : L + Δ ≤ L' := le_max_right _ _
        linarith only [hge, hΔb.1]
      · have hle1 : L' ≤ max M₀ (L + C₀) := max_le_max_left M₀ (by linarith only [hΔb.2])
        have hmax : max M₀ (L + C₀) = L + C₀ := max_eq_right (by linarith only [hLM, hC₀])
        linarith only [hle1, hmax]
    have hclamp : L' - L ≤ Δ + C₀ * (M₀ + C₀) ^ β * lam β L := by
      by_cases hcase : M₀ ≤ L + Δ
      · have hL'e : L' = L + Δ := max_eq_right hcase
        rw [hL'e]
        have hnn : 0 ≤ C₀ * (M₀ + C₀) ^ β * lam β L :=
          mul_nonneg
            (mul_nonneg hC₀.le (Real.rpow_nonneg (by linarith only [hM₀_pos, hC₀]) _)) hl0.le
        linarith only [hnn]
      · have hL'e : L' = M₀ := max_eq_left (le_of_not_ge hcase)
        rw [hL'e]
        have hΔ_lo := (abs_le.mp hΔ).1
        have hnot := not_le.mp hcase
        have hL_lt : L < M₀ + C₀ := by linarith only [hΔ_lo, hnot]
        have hpow_ge : 1 ≤ (M₀ + C₀) ^ β * lam β L := by
          unfold lam
          have h1 : L ^ β ≤ (M₀ + C₀) ^ β := Real.rpow_le_rpow hLpos.le hL_lt.le hβ_pos.le
          have hinv : L ^ β * L ^ (-β) = 1 := by
            rw [← Real.rpow_add hLpos, add_neg_cancel, Real.rpow_zero]
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le (-β))
          linarith only [hinv, hmul]
        have hC₀_le : C₀ ≤ C₀ * (M₀ + C₀) ^ β * lam β L := by
          have h := mul_le_mul_of_nonneg_left hpow_ge hC₀.le
          linarith only [h]
        linarith only [hLM, hΔ_lo, hC₀_le]
    have herr := hError_bound L L' s' hLM hL'_M hL'_diff
    have htaylor_nn : 0 ≤ C₀ ^ 2 * β * (L - C₀) ^ (-β - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg C₀) hβ_pos.le)
        (Real.rpow_nonneg (by linarith only [hLM, hM₀_ge2C, hC₀]) _)
    have hv_err : |vLamReal G (lam β L) s' - vLamReal G (lam β L') s'| ≤ (δ / 2) * lam β L := by
      linarith only [herr, htaylor_nn]
    have hL'_eq : Lfn (⟨s, a⟩ :: h) s' = L' := by
      dsimp only [Lfn, adaptiveL, L', Δ, L]
      congr 1; ring
    have hv_sub : -vLamReal G (lam β L) s' ≤ -vLamReal G (lam β L') s' + (δ / 2) * lam β L := by
      have h1 := (abs_le.mp hv_err).1
      linarith only [h1]
    change Lfn (⟨s, a⟩ :: h) s' - L ≤
      (G.stageGame s).payoff 0 a - vLamReal G (lam β (Lfn (⟨s, a⟩ :: h) s')) s' + δ +
        (C₀ * (M₀ + C₀) ^ β + δ / 2) * lam β L
    rw [hL'_eq]
    dsimp only [Δ] at hclamp
    linarith only [hclamp, hv_sub]
  -- Step 4: Take `expectAt` of `hL_point` and sum over `t ∈ range n`.
  have hL_step : ∀ t : ℕ,
      expectAt G σ Lfn (t + 1) [] s₀ - expectAt G σ Lfn t [] s₀ ≤
        G.stream s₀ σ 0 t - expectAt G σ vFn (t + 1) [] s₀ + δ +
          (C₀ * (M₀ + C₀) ^ β + δ / 2) * expectAt G σ lamFn t [] s₀ := by
    intro t
    have h1step : ∀ (h : History A) (s : S),
        ((jointLaw σ h s).expect fun a =>
            (G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s') - Lfn h s ≤
          (jointLaw σ h s).expect ((G.stageGame s).payoff 0) -
            ((jointLaw σ h s).expect fun a =>
              (G.transition s a).expect fun s' => vFn (⟨s, a⟩ :: h) s') + δ +
            (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s := by
      intro h s
      have hmono := FinDist.expect_mono (jointLaw σ h s) fun a =>
        FinDist.expect_mono (G.transition s a) fun s' => hL_point h s a s'
      have hlhs : ((jointLaw σ h s).expect fun a =>
          (G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s' - Lfn h s) =
          ((jointLaw σ h s).expect fun a =>
            (G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s') - Lfn h s := by
        have hinner : ∀ a, ((G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s' - Lfn h s) =
            ((G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s') + (-Lfn h s) := fun a => by
          have := FinDist.expect_add (G.transition s a)
            (fun s' => Lfn (⟨s, a⟩ :: h) s') (fun _ => -Lfn h s)
          rw [FinDist.expect_const] at this
          simpa [sub_eq_add_neg] using this
        rw [FinDist.expect_congr _ hinner, FinDist.expect_add, FinDist.expect_const]; ring
      have hrhs : ((jointLaw σ h s).expect fun a =>
          (G.transition s a).expect fun s' =>
            (G.stageGame s).payoff 0 a - vFn (⟨s, a⟩ :: h) s' + δ +
              (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s) =
          (jointLaw σ h s).expect ((G.stageGame s).payoff 0) -
            ((jointLaw σ h s).expect fun a =>
              (G.transition s a).expect fun s' => vFn (⟨s, a⟩ :: h) s') + δ +
            (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s := by
        have hinner : ∀ a,
            ((G.transition s a).expect fun s' =>
              (G.stageGame s).payoff 0 a - vFn (⟨s, a⟩ :: h) s' + δ +
                (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s) =
            ((G.stageGame s).payoff 0 a +
              (-1 : ℝ) * ((G.transition s a).expect fun s' => vFn (⟨s, a⟩ :: h) s')) +
              (δ + (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s) := fun a => by
          have hc : ∀ s',
              (G.stageGame s).payoff 0 a - vFn (⟨s, a⟩ :: h) s' + δ +
                (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s =
              ((G.stageGame s).payoff 0 a + δ + (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s) +
                (-1 : ℝ) * vFn (⟨s, a⟩ :: h) s' := fun _ => by ring
          rw [FinDist.expect_congr _ hc, FinDist.expect_add, FinDist.expect_const,
            FinDist.expect_mul_const]; ring
        rw [FinDist.expect_congr _ hinner, FinDist.expect_add, FinDist.expect_add,
          FinDist.expect_mul_const, FinDist.expect_const]
        ring
      rw [hlhs, hrhs] at hmono
      exact hmono
    have hlift := expectAt_mono G σ h1step t [] s₀
    have hlhs : expectAt G σ (fun h s =>
          ((jointLaw σ h s).expect fun a =>
            (G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s') - Lfn h s) t [] s₀ =
        expectAt G σ Lfn (t + 1) [] s₀ - expectAt G σ Lfn t [] s₀ := by
      have heq : (fun h s =>
            ((jointLaw σ h s).expect fun a =>
              (G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s') - Lfn h s) =
          (fun h s =>
            ((jointLaw σ h s).expect fun a =>
              (G.transition s a).expect fun s' => Lfn (⟨s, a⟩ :: h) s') + (-1 : ℝ) * Lfn h s) := by
        funext h s; ring
      rw [heq, expectAt_add, expectAt_const_mul, expectAt_step]; ring
    have hrhs : expectAt G σ (fun h s =>
          (jointLaw σ h s).expect ((G.stageGame s).payoff 0) -
            ((jointLaw σ h s).expect fun a =>
              (G.transition s a).expect fun s' => vFn (⟨s, a⟩ :: h) s') + δ +
            (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s) t [] s₀ =
        G.stream s₀ σ 0 t - expectAt G σ vFn (t + 1) [] s₀ + δ +
          (C₀ * (M₀ + C₀) ^ β + δ / 2) * expectAt G σ lamFn t [] s₀ := by
      have heq : (fun h s =>
            (jointLaw σ h s).expect ((G.stageGame s).payoff 0) -
              ((jointLaw σ h s).expect fun a =>
                (G.transition s a).expect fun s' => vFn (⟨s, a⟩ :: h) s') + δ +
              (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s) =
          (fun h s =>
            ((jointLaw σ h s).expect ((G.stageGame s).payoff 0) +
              (-1 : ℝ) * ((jointLaw σ h s).expect fun a =>
                (G.transition s a).expect fun s' => vFn (⟨s, a⟩ :: h) s')) +
            (δ + (C₀ * (M₀ + C₀) ^ β + δ / 2) * lamFn h s)) := by
        funext h s; ring
      rw [heq, expectAt_add, expectAt_add, expectAt_add, expectAt_const_mul, expectAt_const_mul,
        expectAt_const, expectAt_step, ← stage_eq_expectAt]
      change G.stream s₀ σ 0 t + (-1) * expectAt G σ vFn (t + 1) [] s₀ +
          (δ + (C₀ * (M₀ + C₀) ^ β + δ / 2) * expectAt G σ lamFn t [] s₀) = _
      ring
    rw [hlhs, hrhs] at hlift
    exact hlift
  -- Sum `hL_step` from `0` to `n - 1`!
  have hL_tele : expectAt G σ Lfn n [] s₀ - M₀ ≤
      (∑ t ∈ Finset.range n, G.stream s₀ σ 0 t) -
        (∑ t ∈ Finset.range n, expectAt G σ vFn (t + 1) [] s₀) +
        (n : ℝ) * δ + (C₀ * (M₀ + C₀) ^ β + δ / 2) *
          (∑ t ∈ Finset.range n, expectAt G σ lamFn t [] s₀) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range n) => hL_step t
    rw [Finset.sum_range_sub (fun t => expectAt G σ Lfn t [] s₀) n] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    exact hsum
  have hLn_ge : M₀ ≤ expectAt G σ Lfn n [] s₀ := by
    calc M₀ = expectAt G σ (fun _ _ => M₀) n [] s₀ := (expectAt_const G σ M₀ n [] s₀).symm
      _ ≤ expectAt G σ Lfn n [] s₀ := expectAt_mono G σ (adaptiveL_ge G β M₀ δ) n [] s₀
  have hV_sum : (n : ℝ) * (v₀ s₀ - 2 * δ) ≤
      ∑ t ∈ Finset.range n, expectAt G σ vFn (t + 1) [] s₀ := by
    calc (n : ℝ) * (v₀ s₀ - 2 * δ)
        = ∑ _t ∈ Finset.range n, (v₀ s₀ - 2 * δ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range n, expectAt G σ vFn (t + 1) [] s₀ :=
          Finset.sum_le_sum fun t _ => hV_ge (t + 1)
  have hlam_term : (C₀ * (M₀ + C₀) ^ β + δ / 2) *
      (∑ t ∈ Finset.range n, expectAt G σ lamFn t [] s₀) ≤ K_tot :=
    mul_le_mul_of_nonneg_left hSum_lam
      (add_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg (by linarith) _)) (by positivity))
  have hStream_sum : (n : ℝ) * (v₀ s₀ - 3 * δ) - K_tot ≤
      ∑ t ∈ Finset.range n, G.stream s₀ σ 0 t := by
    linarith only [hL_tele, hLn_ge, hV_sum, hlam_term]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos _) hn)
  have hK_div : K_tot / (n : ℝ) ≤ δ := by
    have hceil : K_tot / δ ≤ (Nat.ceil (K_tot / δ) : ℝ) := Nat.le_ceil _
    have hleN : (Nat.ceil (K_tot / δ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) hn)
    have h1 : K_tot / δ ≤ (n : ℝ) := le_trans hceil hleN
    rw [div_le_iff₀ hn_pos]
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith only [h2]
  -- Divide `hStream_sum` by `n` to conclude `v₀ s₀ - ε ≤ average (G.stream s₀ σ 0) n`!
  dsimp only
  unfold average
  have hdiv : ((n : ℝ) * (v₀ s₀ - 3 * δ) - K_tot) / (n : ℝ) ≤
      (∑ t ∈ Finset.range n, G.stream s₀ σ 0 t) / (n : ℝ) :=
    div_le_div_of_nonneg_right hStream_sum hn_pos.le
  have hsimp : ((n : ℝ) * (v₀ s₀ - 3 * δ) - K_tot) / (n : ℝ) =
      (v₀ s₀ - 3 * δ) - K_tot / (n : ℝ) := by
    rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
  rw [hsimp] at hdiv
  have h4δ : 4 * δ = ε := by dsimp only [δ]; ring
  linarith only [hdiv, hK_div, h4δ]

/-! ## Section 4: Assembly of Mertens--Neyman (1981) (`MertensNeyman1981Stmt`) -/

/-- The discounted limit is the uniform value, with convergence at every state. -/
theorem uniformValue_of_discountedLimit
    {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) (hZ : IsZeroSum G) :
    ∃ v : S → ℝ, HasUniformValue G v ∧
      ∀ s, Tendsto (fun l => vLamReal G l s) (𝓝[>] 0) (𝓝 (v s)) := by
  obtain ⟨v₀, K, C, lStar, hK1, hC0, hlStar0, hlStar1, _, hv₀_tend, hv_var⟩ :=
    exists_vLam_limit_and_variation G
  refine ⟨v₀, hasUniformValue_of_average hZ v₀ fun ε hε => ?_, hv₀_tend⟩
  -- Player `0`'s lower guarantee directly on `G`.
  obtain ⟨σ₀, N₀, hN₀, hlo⟩ :=
    exists_average_guaranteesLower_of_vLam_limit G hK1 hC0 hlStar0 hlStar1 hv₀_tend hv_var ε hε
  -- Player `1`'s upper guarantee by applying the same theorem to `swapGame G`.
  have hv_swap_eq : ∀ (l : ℝ) (s : S), vLamReal (swapGame G) l s = -vLamReal G l s := by
    intro l s
    unfold vLamReal
    split_ifs with h
    · exact vLam_swapGame hZ h.1 h.2 s
    · simp
  have hv_swap_tend : ∀ s, Tendsto (fun l => vLamReal (swapGame G) l s) (𝓝[>] 0) (𝓝 (-v₀ s)) := by
    intro s
    have hfun : (fun l => vLamReal (swapGame G) l s) = fun l => -vLamReal G l s :=
      funext fun l => hv_swap_eq l s
    rw [hfun]
    exact (hv₀_tend s).neg
  have hv_swap_var : ∀ s l₁ l₂, 0 < l₁ → l₁ ≤ l₂ → l₂ ≤ lStar →
      |vLamReal (swapGame G) l₂ s - vLamReal (swapGame G) l₁ s| ≤
        C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) * (l₂ - l₁) := by
    intro s l₁ l₂ hl₁0 hle hl₂le
    rw [hv_swap_eq l₂ s, hv_swap_eq l₁ s]
    have habs : |-vLamReal G l₂ s - -vLamReal G l₁ s| =
        |vLamReal G l₂ s - vLamReal G l₁ s| := by
      rw [show -vLamReal G l₂ s - -vLamReal G l₁ s = -(vLamReal G l₂ s - vLamReal G l₁ s) by ring,
        abs_neg]
    rw [habs]
    exact hv_var s l₁ l₂ hl₁0 hle hl₂le
  obtain ⟨σ₀_swap, N₁, hN₁, hlo_swap⟩ :=
    exists_average_guaranteesLower_of_vLam_limit (swapGame G)
      hK1 hC0 hlStar0 hlStar1 hv_swap_tend hv_swap_var ε hε
  let σ₁ : Strategy A 1 := strat1OfSwap0 σ₀_swap
  refine ⟨σ₀, σ₁, max N₀ N₁, lt_of_lt_of_le hN₀ (le_max_left _ _), fun n hn => ?_⟩
  refine ⟨hlo n (le_trans (le_max_left _ _) hn), fun s τ₀ => ?_⟩
  have hsw := hlo_swap n (le_trans (le_max_right _ _) hn) s (swapStrat1Of0 τ₀)
  have hstream : (swapGame G).stream s (twoPlayerProfile σ₀_swap (swapStrat1Of0 τ₀)) 0 =
      G.stream s (twoPlayerProfile τ₀ σ₁) 1 :=
    funext fun t => stream_swapGame_eq G σ₀_swap τ₀ s t
  dsimp only at hsw ⊢
  rw [hstream, average_one_eq_neg_zero hZ] at hsw
  linarith

/-- Every finite two-player zero-sum stochastic game with nonempty action spaces
possesses a Mertens--Neyman uniform value. -/
theorem mertensNeyman1981 : MertensNeyman1981Stmt := by
  intro S _ _ A _ _ G hZ
  obtain ⟨v, hv, _⟩ := uniformValue_of_discountedLimit G hZ
  exact ⟨v, hv⟩

/-- Uniqueness corollary: every finite two-player zero-sum stochastic game possesses a
*unique* Mertens--Neyman uniform value `v : S → ℝ`. -/
theorem existsUnique_uniformValue_zeroSum
    {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) (hZ : IsZeroSum G) :
    ∃! v : S → ℝ, HasUniformValue G v := by
  obtain ⟨v, hv⟩ := mertensNeyman1981 G hZ
  exact ⟨v, hv, fun w hw => hasUniformValue_unique hw hv⟩

/-- Uniform Nash equilibrium corollary: every finite two-player zero-sum stochastic game
possesses a uniform equilibrium payoff `(v, -v)`. -/
theorem exists_uniformEquilibrium_zeroSum
    {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) (hZ : IsZeroSum G) :
    ∃ v : S → ℝ, G.IsUniformEquilibriumPayoff (zeroSumPayoffVec v) := by
  obtain ⟨v, hv⟩ := mertensNeyman1981 G hZ
  exact ⟨v, (hasUniformValue_iff_isUniformEquilibriumPayoff hZ v).mp hv⟩

end AdaptiveStrategy

end Uniform.Phase11.MertensNeymanProof

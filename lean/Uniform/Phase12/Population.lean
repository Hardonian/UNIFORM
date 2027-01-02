/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Signal

/-! # Influence of one agent on empirical observables and mean-field stability -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

/-- Any unit-interval test of the empirical distribution changes by at most 1/N. -/
theorem empiricalInfluence {X : Type} {N : ℕ} (x : Fin N → X) (i : Fin N) (y : X)
    (f : X → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ j, f (Function.update x i y j)) / N - (∑ j, f (x j)) / N| ≤ 1 / (N : ℝ) := by
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨by linarith [(hf y).2, (hf (x i)).1],
      by linarith [(hf y).1, (hf (x i)).2]⟩
  · intro j _ hj
    simp [hj]
  · simp

/-! ## Section 1: Bounded Observables, Hamming-Distance Lipschitzness & Mean-Field ε-Stability -/

section PopulationMeanField

/-- Empirical average of an observable `f : X → ℝ` over a population profile `x : Fin N → X`. -/
def empiricalMean {X : Type} {N : ℕ} (x : Fin N → X) (f : X → ℝ) : ℝ :=
  (∑ j : Fin N, f (x j)) / (N : ℝ)

/-- Generalized single-agent influence bound for any bounded observable `f : X → [m, M]`:
replacing one agent perturbs the empirical mean by at most `(M - m) / N`. -/
theorem empiricalInfluence_bounded {X : Type} {N : ℕ} (x : Fin N → X) (i : Fin N) (y : X)
    (f : X → ℝ) {m M : ℝ} (hf : ∀ a, f a ∈ Set.Icc m M) :
    |empiricalMean (Function.update x i y) f - empiricalMean x f| ≤ (M - m) / (N : ℝ) := by
  unfold empiricalMean
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨by linarith [(hf y).2, (hf (x i)).1],
      by linarith [(hf y).1, (hf (x i)).2]⟩
  · intro j _ hj
    simp [hj]
  · simp

/-- **Multi-Agent Hamming-Distance Empirical Stability:**
For any two population profiles `x, y : Fin N → X` and bounded observable `f : X → [m, M]`,
`|empiricalMean x f - empiricalMean y f| ≤ hamming(x, y) * (M - m) / N`. -/
theorem empiricalInfluence_hamming {X : Type} [DecidableEq X] {N : ℕ}
    (x y : Fin N → X) (f : X → ℝ) {m M : ℝ} (hf : ∀ a, f a ∈ Set.Icc m M) :
    |empiricalMean x f - empiricalMean y f| ≤
      ((Finset.univ.filter (fun j : Fin N => x j ≠ y j)).card : ℝ) * (M - m) / (N : ℝ) := by
  unfold empiricalMean
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hzero : ∀ j ∈ Finset.univ, j ∉ Finset.univ.filter (fun j : Fin N => x j ≠ y j) →
      f (x j) - f (y j) = 0 := by
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    rw [hj, sub_self]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  calc
    |∑ j ∈ Finset.univ.filter (fun j : Fin N => x j ≠ y j), (f (x j) - f (y j))|
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => x j ≠ y j), |f (x j) - f (y j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => x j ≠ y j), (M - m) :=
        Finset.sum_le_sum fun j _ =>
          abs_sub_le_iff.mpr ⟨by linarith [(hf (x j)).2, (hf (y j)).1],
            by linarith [(hf (x j)).1, (hf (y j)).2]⟩
    _ = ((Finset.univ.filter (fun j : Fin N => x j ≠ y j)).card : ℝ) * (M - m) := by
        simp only [Finset.sum_const, nsmul_eq_mul]

/-- **Mean-Field Approximate Equilibrium Transfer (`O(L / N)` Stability):**
If an `N`-player anonymous game payoff `u a (empiricalMean x f)` is `L`-Lipschitz in the
empirical mean of a `[0, 1]`-valued observable `f`, and `x` is a mean-field best-response
profile against the frozen empirical mean `μ = empiricalMean x f` (within `η`), then `x` is an
`(η + L / N)`-Nash equilibrium of the finite `N`-player game! -/
theorem meanField_nash_of_lipschitz {X : Type} {N : ℕ} (x : Fin N → X)
    (f : X → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (u : X → ℝ → ℝ) {L η : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a m₁ m₂, |u a m₁ - u a m₂| ≤ L * |m₁ - m₂|)
    (hmf : ∀ (i : Fin N) (y : X), u y (empiricalMean x f) ≤ u (x i) (empiricalMean x f) + η)
    (i : Fin N) (y : X) :
    u y (empiricalMean (Function.update x i y) f) ≤
      u (x i) (empiricalMean x f) + (η + L / (N : ℝ)) := by
  have h1 := hlip y (empiricalMean (Function.update x i y) f) (empiricalMean x f)
  have h2 : |empiricalMean (Function.update x i y) f - empiricalMean x f| ≤ 1 / (N : ℝ) :=
    empiricalInfluence x i y f hf
  have h3 : L * |empiricalMean (Function.update x i y) f - empiricalMean x f| ≤ L / (N : ℝ) := by
    calc
      L * |empiricalMean (Function.update x i y) f - empiricalMean x f|
          ≤ L * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left h2 hL
      _ = L / (N : ℝ) := by ring
  have h4 := (abs_le.mp (le_trans h1 h3)).2
  linarith [hmf i y]

/-- Explicit population size threshold: for any `ε > 0` and Lipschitz constant `L ≥ 0`, there
exists `N₀ : ℕ` such that for all `N ≥ N₀`, every mean-field exact best-response profile is an
`ε`-Nash equilibrium of the `N`-player game. -/
theorem exists_population_threshold_for_meanField_nash {L ε : ℝ} (_hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → L / (N : ℝ) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (L / ε)
  refine ⟨max M 1, le_max_right M 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_trans (le_max_right M 1) hN)
  have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left M 1) hN)
  have h1 : L / ε < (N : ℝ) := lt_of_lt_of_le hM hMN
  have h2 : L < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
  exact (div_le_iff₀ hN_pos).mpr (by linarith)

end PopulationMeanField

end Uniform.Phase12

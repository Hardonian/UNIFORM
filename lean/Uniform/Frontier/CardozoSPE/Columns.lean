/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Circuit

/-! # Linear inequalities for the five-player exit columns -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

def exitMass {K : Type} [Field K] (p : Player → K) := 1 - (1 - p 0) * waitAll p

def columns {K : Type} [Field K] [LE K] (p : Player → K) : Prop :=
  let q := exitMass p
  let y := fun i => forecast p i 0
  let w := fun i => waitPay p i 0
  7 * q ≤ 60 * y 2 - 2 * y 3 - 5 * y 4 + 87 * p 3 ∧
  q ≤ 4 * w 4 - y 1 + 12 * p 2 ∧
  q ≤ 12 * w 1 - y 3 + 40 * (p 2 + p 4) ∧
  q ≤ w 3 + 4 * (p 1 + p 2 + p 4) + p 3 ∧
  y 0 ≤ 2 * (p 1 + p 2 + p 3 + p 4) ∧
  100 * y 0 ≤ 101 * q

instance (p : Player → ℚ) : Decidable (columns p) := by unfold columns; infer_instance

lemma pure_columns (b : Player → Bool) : columns (bits b : Player → ℚ) := by
  have eq : b = ![b 0, b 1, b 2, b 3, b 4] := by funext j; fin_cases j <;> rfl
  rw [eq]
  generalize b 0 = a, b 1 = c, b 2 = d, b 3 = e, b 4 = f
  cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

lemma cast_columns (p : Player → ℚ) (h : columns p) : columns (fun i => (p i : ℝ)) := by
  have hw (i : Player) :
      waitPay (fun k => (p k : ℝ)) i 0 = ((waitPay p i 0 : ℚ) : ℝ) := by
    fin_cases i <;> simp [waitPay, waitAll]
  have hy (i : Player) :
      forecast (fun k => (p k : ℝ)) i 0 = ((forecast p i 0 : ℚ) : ℝ) := by
    fin_cases i <;> simp [forecast, waitPay, quitPay, waitAll]
  have hq : exitMass (fun k => (p k : ℝ)) = ((exitMass p : ℚ) : ℝ) := by
    simp [exitMass, waitAll]
  simp only [columns, hw, hy, hq]
  simp only [columns] at h
  exact_mod_cast h

lemma affine_wait (p : Vector) (i j : Player) :
    waitPay p i 0 = (1 - p j) * waitPay (Function.update p j 0) i 0 +
      p j * waitPay (Function.update p j 1) i 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [waitPay, waitAll, Function.update] <;> ring

lemma affine_mass (p : Vector) (j : Player) :
    exitMass p = (1 - p j) * exitMass (Function.update p j 0) +
      p j * exitMass (Function.update p j 1) := by
  fin_cases j <;> norm_num [exitMass, waitAll, Function.update] <;> ring

lemma affine_coord (p : Vector) (i j : Player) :
    p i = (1 - p j) * (Function.update p j 0) i + p j * (Function.update p j 1) i := by
  by_cases h : i = j
  · subst i; simp
  rw [Function.update_of_ne h, Function.update_of_ne h]; ring

lemma combine_columns (p : Vector) (j : Player) (hj : p j ∈ Set.Icc (0 : ℝ) 1)
    (h : columns (Function.update p j 0)) (g : columns (Function.update p j 1)) :
    columns p := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨A,B,C,D,E,F⟩ := g
  have l := sub_nonneg.mpr hj.2
  have r := hj.1
  unfold columns
  dsimp only
  rw [affine_mass p j, affine p 0 j, affine p 1 j, affine p 2 j, affine p 3 j,
    affine p 4 j, affine_wait p 4 j, affine_wait p 1 j, affine_wait p 3 j]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left a l, mul_le_mul_of_nonneg_left A r,
      affine_coord p 3 j]
  · linarith only [mul_le_mul_of_nonneg_left b l, mul_le_mul_of_nonneg_left B r,
      affine_coord p 2 j]
  · linarith only [mul_le_mul_of_nonneg_left c l, mul_le_mul_of_nonneg_left C r,
      affine_coord p 2 j, affine_coord p 4 j]
  · linarith only [mul_le_mul_of_nonneg_left d l, mul_le_mul_of_nonneg_left D r,
      affine_coord p 1 j, affine_coord p 2 j, affine_coord p 3 j, affine_coord p 4 j]
  · linarith only [mul_le_mul_of_nonneg_left e l, mul_le_mul_of_nonneg_left E r,
      affine_coord p 1 j, affine_coord p 2 j, affine_coord p 3 j, affine_coord p 4 j]
  · linarith only [mul_le_mul_of_nonneg_left f l, mul_le_mul_of_nonneg_left F r]

theorem all_columns (p : Vector) (h : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : columns p := by
  suffices ∀ (s : Finset Player) (v : Vector), (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ∉ s, v i = 0 ∨ v i = 1) → columns v from
    this Finset.univ p h fun i hi => (hi (Finset.mem_univ i)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hv
    let b := fun i => decide (v i = 1)
    have he : v = fun i => ((bits b i : ℚ) : ℝ) := by
      funext i
      rcases hv i (Finset.notMem_empty _) with hi | hi <;> simp [bits, b, hi]
    rw [he]; exact cast_columns _ (pure_columns b)
  | @insert j s hj ih =>
    intro v hv hv'
    have he (a : ℝ) (ha : a = 0 ∨ a = 1) : columns (Function.update v j a) := by
      apply ih
      · intro i
        by_cases hi : i = j
        · subst i; rcases ha with rfl | rfl <;> simp
        rw [Function.update_of_ne hi]; exact hv i
      · intro i hi
        by_cases hij : i = j
        · subst i; rw [Function.update_self]; exact ha
        rw [Function.update_of_ne hij]
        exact hv' i (by simp [hi, hij])
    exact combine_columns v j (hv j) (he 0 (.inl rfl)) (he 1 (.inr rfl))

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026

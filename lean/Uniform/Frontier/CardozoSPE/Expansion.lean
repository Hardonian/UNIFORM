/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Long

/-! # First-order expansion with a uniform quadratic error -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Finset

def gain (Q : QuittingGame I) (i j : I) := soloValue Q j i - soloValue Q i i

lemma gain_self (Q : QuittingGame I) (i : I) : gain Q i i = 0 := sub_self _

def excess (Q : QuittingGame I) (x : QuitRow I) (i : I) :=
  advance Q x i (soloValue Q i i) - soloValue Q i i

lemma zero_hazard (Q : QuittingGame I) (x : QuitRow I) (h : ∀ i, quitRate x i = 0) :
    hazard Q.toStochasticGame none x = 0 := by
  rw [hazard_wait_mass]
  have hw (i : I) : (x i).pmf false = 1 := by linarith [rate_pair x i, h i]
  simp only [FinDist.productD, qJoint, hw, prod_const_one, sub_self]

lemma excess_step (Q : QuittingGame I) (x : QuitRow I) (i j : I) :
    |excess Q x i - excess Q (soloRow x j false) i - quitRate x j * gain Q i j| ≤
      4 * Q.toStochasticGame.payoffBound * (hazard Q.toStochasticGame none x) ^ 2 := by
  let m := rivalRate Q x j
  let q := hazard Q.toStochasticGame none x
  let B := Q.toStochasticGame.payoffBound
  have hm : 0 ≤ m := hazard_nonneg ..
  have hB : 0 ≤ B := Q.toStochasticGame.payoffBound_nonneg
  have hp := (rate_mem x j).1
  have ha := abs_le.mp (forced_gap Q x j i (soloValue Q i i))
  have hw := abs_le.mp (advance_gap Q (soloRow x j false) i (solo_bound Q i i))
  have h : 4 * B * (quitRate x j * m) ≤ 4 * B * q ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (rate_le_hazard Q x j)
      (rival_le_hazard Q x j) hm (hazard_nonneg ..)) (by positivity)
  unfold excess gain
  rw [split_advance Q x j]
  unfold B q m rivalRate at *
  apply abs_le.mpr
  constructor <;> linarith only [h, mul_le_mul_of_nonneg_left ha.1 hp,
    mul_le_mul_of_nonneg_left ha.2 hp, mul_le_mul_of_nonneg_left hw.1 hp,
    mul_le_mul_of_nonneg_left hw.2 hp]

lemma expansion_on (Q : QuittingGame I) (i : I) (s : Finset I) (x : QuitRow I)
    (h : ∀ j ∉ s, quitRate x j = 0) :
    |excess Q x i - ∑ j ∈ s, quitRate x j * gain Q i j| ≤
      s.card * (4 * Q.toStochasticGame.payoffBound) * (hazard Q.toStochasticGame none x) ^ 2 := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hz := zero_hazard Q x fun j => h j (notMem_empty _)
    have ha := advance_gap Q x i (solo_bound Q i i)
    rw [hz, mul_zero] at ha
    simpa [excess] using ha
  | @insert j s hj ih =>
    let y := soloRow x j false
    have hy (k) (hk : k ≠ j) : quitRate y k = quitRate x k := by
      simp only [y, quitRate, soloRow, Function.update_of_ne hk]
    have hn (k) (hk : k ∉ s) : quitRate y k = 0 := by
      by_cases he : k = j
      · subst k; simp [y, quitRate, soloRow, FinDist.pure]
      rw [hy k he, h k (by simp [he, hk])]
    have he := ih y hn
    rw [sum_congr (s₂ := s) rfl (g := fun k => quitRate x k * gain Q i k)
      (fun k hk => by rw [hy k (ne_of_mem_of_not_mem hk hj)])] at he
    have hb := Q.toStochasticGame.payoffBound_nonneg
    have hm : hazard Q.toStochasticGame none y ≤ hazard Q.toStochasticGame none x :=
      rival_le_hazard Q x j
    have he' := he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hazard_nonneg ..) hm 2) (by positivity))
    rw [sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    have hs := abs_le.mp (excess_step Q x i j)
    unfold y at he'
    apply abs_le.mpr
    constructor <;> linarith only [hs.1, hs.2, (abs_le.mp he').1, (abs_le.mp he').2]

lemma expansion (Q : QuittingGame I) (i : I) (x : QuitRow I) :
    |excess Q x i - ∑ j, quitRate x j * gain Q i j| ≤
      (Fintype.card I : ℝ) * (4 * Q.toStochasticGame.payoffBound) *
        (hazard Q.toStochasticGame none x) ^ 2 :=
  expansion_on Q i univ x fun _ h => (h (mem_univ _)).elim


end Uniform.Frontier.CardozoQuittingSPE2026

/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Live

/-! # Independent quit probabilities and simultaneous exits -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

def rivalRate (Q : QuittingGame I) (x : QuitRow I) (j : I) :=
  hazard Q.toStochasticGame none (soloRow x j false)

def soloValue (Q : QuittingGame I) (j i : I) : ℝ := Q.payoff (singleQuitAct j) i

lemma hazard_wait_mass (Q : QuittingGame I) (x : QuitRow I) :
    hazard Q.toStochasticGame none x =
      1 - (FinDist.productD x).pmf (qJoint (fun _ => false)) := by
  let d := FinDist.productD x
  let w := qJoint (fun _ : I => false)
  have hs : d.expect (stayProb Q.toStochasticGame none) = d.pmf w := by
    unfold FinDist.expect
    rw [Finset.sum_eq_single w]
    · have he := stayProb_add_exitProb Q.toStochasticGame none w
      rw [show exitProb Q.toStochasticGame none w = 0 from exit_wait Q] at he
      rw [show stayProb Q.toStochasticGame none w = 1 by linarith, mul_one]
    · intro b _ hb
      have hex : ∃ j, (b j : Bool) = true := by
        by_contra hn
        exact hb (funext fun j => Bool.eq_false_iff.mpr (fun hj => hn ⟨j, hj⟩))
      have he := stayProb_add_exitProb Q.toStochasticGame none b
      erw [quitting_exitProb_none, ite_eq_left hex] at he
      rw [show stayProb Q.toStochasticGame none b = 0 by linarith, mul_zero]
    · simp
  have he := FinDist.expect_congr d (stayProb_add_exitProb Q.toStochasticGame none)
  rw [FinDist.expect_add, FinDist.expect_const, hs] at he
  exact eq_sub_of_add_eq' he

lemma hazard_forced (Q : QuittingGame I) (x : QuitRow I) (j : I) :
    hazard Q.toStochasticGame none (soloRow x j true) = 1 := by
  rw [hazard_wait_mass, sub_eq_self]
  unfold FinDist.productD
  dsimp only
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by
    simp [soloRow, qJoint, FinDist.pure])

lemma hazard_split (Q : QuittingGame I) (x : QuitRow I) (j : I) :
    hazard Q.toStochasticGame none x =
      (1 - quitRate x j) * rivalRate Q x j + quitRate x j := by
  unfold hazard
  rw [split_row x j]
  change _ + _ * hazard _ _ _ = _
  rw [hazard_forced, mul_one]
  rfl

lemma rival_le_hazard (Q : QuittingGame I) (x : QuitRow I) (j : I) :
    rivalRate Q x j ≤ hazard Q.toStochasticGame none x := by
  rw [hazard_split Q x j]
  have hm : rivalRate Q x j ≤ 1 := hazard_le_one ..
  nlinarith [(rate_mem x j).1]

lemma mass_solo (Q : QuittingGame I) (x : QuitRow I) (j : I) :
    (FinDist.productD (soloRow x j true)).pmf (qJoint (singleQuitAct j)) =
      1 - rivalRate Q x j := by
  rw [rivalRate, hazard_wait_mass, sub_sub_cancel]
  unfold FinDist.productD
  dsimp only
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp only [soloRow, Function.update_self, FinDist.pure, qJoint, singleQuitAct,
      decide_true, eq_self]
    erw [ite_eq_left rfl, ite_eq_left rfl]
  · simp [soloRow, hi, qJoint, singleQuitAct]

lemma expect_gap {A : Type} [Fintype A] (d : FinDist A)
    (f : A → ℝ) {B : ℝ} (hf : ∀ a, |f a| ≤ B) (a : A) :
    |d.expect f - f a| ≤ 2 * B * (1 - d.pmf a) := by
  classical
  have hs : ∑ b ∈ Finset.univ.erase a, d.pmf b = 1 - d.pmf a :=
    eq_sub_of_add_eq ((Finset.sum_erase_add _ _ (Finset.mem_univ a)).trans d.sum_one)
  have he : d.expect f - f a = ∑ b ∈ Finset.univ.erase a, d.pmf b * (f b - f a) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    unfold FinDist.expect
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    ring
  rw [he, ← hs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_of_nonneg (d.nonneg b), mul_comm (2 * B)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hf b, hf a])) (d.nonneg b)

lemma solo_bound (Q : QuittingGame I) (j i : I) :
    |soloValue Q j i| ≤ Q.toStochasticGame.payoffBound := by
  have h := abs_exitReward_le_exitProb_mul_payoffBound Q.toStochasticGame none i
    (qJoint (singleQuitAct j))
  have he : ∃ k, singleQuitAct j k = true := ⟨j, by simp [singleQuitAct]⟩
  erw [exit_receipt, exit_quit Q he, solo_receipt, one_mul, one_mul] at h
  exact h

lemma forced_gap (Q : QuittingGame I) (x : QuitRow I) (j i : I) (v : ℝ) :
    |advance Q (soloRow x j true) i v - soloValue Q j i| ≤
      2 * Q.toStochasticGame.payoffBound * rivalRate Q x j := by
  let G := Q.toStochasticGame
  have hb (a : JointAction (@quittingAction I) none) : |exitReward G none i a| ≤ G.payoffBound :=
    (abs_exitReward_le_exitProb_mul_payoffBound G none i a).trans
      (mul_le_of_le_one_left G.payoffBound_nonneg (exitProb_le_one ..))
  have h := expect_gap (FinDist.productD (soloRow x j true)) _ hb (qJoint (singleQuitAct j))
  have he : ∃ k, singleQuitAct j k = true := ⟨j, by simp [singleQuitAct]⟩
  unfold G at h
  erw [mass_solo Q, sub_sub_cancel, exit_receipt, exit_quit Q he, solo_receipt, one_mul] at h
  rw [advance, hazard_forced, sub_self, zero_mul, add_zero]
  exact h

lemma waiting_gap (Q : QuittingGame I) (x : QuitRow I) (j i : I) (v : ℝ) :
    |advance Q (soloRow x j false) i v - soloValue Q j i| ≤
      (1 - rivalRate Q x j) * |v - soloValue Q j i| +
        2 * Q.toStochasticGame.payoffBound * rivalRate Q x j := by
  let m := rivalRate Q x j
  have hm : 0 ≤ m := hazard_nonneg ..
  have ho : 0 ≤ 1 - m := sub_nonneg.mpr (hazard_le_one ..)
  have hr := abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound
    Q.toStochasticGame none (soloRow x j false) i)
  have hs := abs_le.mp (solo_bound Q j i)
  have hd := abs_le.mp (le_refl |v - soloValue Q j i|)
  unfold advance rivalRate
  unfold m rivalRate at hm ho
  apply abs_le.mpr
  constructor
  · linarith only [hr.1, mul_le_mul_of_nonneg_left hs.2 hm, mul_le_mul_of_nonneg_left hd.1 ho]
  · linarith only [hr.2, mul_le_mul_of_nonneg_left hs.1 hm, mul_le_mul_of_nonneg_left hd.2 ho]

lemma prescribed_gap (Q : QuittingGame I) (x : QuitRow I) (j i : I) (v : ℝ)
    {D L : ℝ} (hD : |v - soloValue Q j i| ≤ D) (hL : 2 * Q.toStochasticGame.payoffBound ≤ L) :
    |advance Q x i v - soloValue Q j i| ≤
      (1 - quitRate x j) * ((1 - rivalRate Q x j) * D) + L * rivalRate Q x j := by
  have hm : 0 ≤ rivalRate Q x j := hazard_nonneg ..
  have ho : 0 ≤ 1 - rivalRate Q x j := sub_nonneg.mpr (hazard_le_one ..)
  have hp := rate_mem x j
  have hw := abs_le.mp ((waiting_gap Q x j i v).trans
    (add_le_add (mul_le_mul_of_nonneg_left hD ho) (mul_le_mul_of_nonneg_right hL hm)))
  have hq := abs_le.mp ((forced_gap Q x j i v).trans (mul_le_mul_of_nonneg_right hL hm))
  rw [split_advance Q x j]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hw.1 (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left hq.1 hp.1]
  · linarith only [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left hq.2 hp.1]

end Uniform.Frontier.CardozoQuittingSPE2026


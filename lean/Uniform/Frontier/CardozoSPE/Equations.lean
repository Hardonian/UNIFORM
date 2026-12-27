/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Forecast

/-! # Exact one-date equations from Appendix C.4 -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

lemma survival (x : QuitRow Player) :
    1 - hazard fiveGame.toStochasticGame none x = (1 - quitRate x 0) * waitAll (quitRate x) := by
  have hw (i) : (x i).pmf false = 1 - quitRate x i := by linarith [rate_pair x i]
  rw [hazard_wait_mass, sub_sub_cancel]
  change (∏ i, (x i).pmf false) = _
  simp only [hw, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  change (1 - quitRate x 0) * ((1 - quitRate x 1) * ((1 - quitRate x 2) *
    ((1 - quitRate x 3) * (1 - quitRate x 4)))) = _
  simp only [waitAll, mul_assoc]

set_option maxHeartbeats 2000000 in
-- Expand the five independent Bernoulli coordinates for each of the five returns.
lemma affine (p : Vector) (i j : Player) :
    forecast p i 0 = (1 - p j) * forecast (Function.update p j 0) i 0 +
      p j * forecast (Function.update p j 1) i 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [forecast, waitPay, quitPay, waitAll, Function.update] <;> ring

lemma evaluate (x : QuitRow Player) (i : Player) (v : ℝ) :
    advance fiveGame x i v = forecast (quitRate x) i v := by
  have h : advance fiveGame x i 0 = forecast (quitRate x) i 0 := by
    apply interpolate _ _ _ _ (fun p j => affine p i j)
    intro b
    rw [advance, mul_zero, add_zero, expectedExitReward, productD_pureQuittingRow,
      FinDist.expect_pure, exit_receipt, table_real]
    by_cases he : ∃ j, b j = true
    · rw [exit_quit fiveGame he, one_mul, receipt, ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, quitting_exitProb_none]
      split
      · exact (he ‹_›).elim
      · exact zero_mul _
  rw [advance, mul_zero, add_zero] at h
  rw [advance, h, survival]
  fin_cases i <;> norm_num [forecast, waitPay, quitPay, waitAll] <;> ring

lemma evaluate_wait (x : QuitRow Player) (i : Player) (v : ℝ) :
    advance fiveGame (soloRow x i false) i v = waitPay (quitRate x) i v := by
  rw [evaluate, change_rate]
  fin_cases i <;> norm_num [forecast, waitPay, quitPay, waitAll, Function.update]

lemma evaluate_quit (x : QuitRow Player) (i : Player) (v : ℝ) :
    advance fiveGame (soloRow x i true) i v = quitPay (quitRate x) i := by
  rw [evaluate, change_rate]
  fin_cases i <;> norm_num [forecast, waitPay, quitPay, waitAll, Function.update]

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026

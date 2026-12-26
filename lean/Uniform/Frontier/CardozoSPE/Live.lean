/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Mixer

/-! # Live-path recursions for unrestricted behavioral profiles -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

abbrev QuitRow (I : Type) := MixedRow (@quittingAction I) none

def nextWait (h : History (@quittingAction I)) : History (@quittingAction I) :=
  ⟨none, qJoint (fun _ => false)⟩ :: h

def liveRow (σ : Profile (@quittingAction I)) (h : History (@quittingAction I)) : QuitRow I :=
  fun j => σ j h none

def advance (Q : QuittingGame I) (x : QuitRow I) (i : I) (v : ℝ) : ℝ :=
  expectedExitReward Q.toStochasticGame none x i +
    (1 - hazard Q.toStochasticGame none x) * v

/-- There is just one live successor, including after histories of zero probability. -/
theorem cum_live (Q : QuittingGame I) (σ : Profile (@quittingAction I)) (i : I)
    (n : ℕ) (h : History (@quittingAction I)) :
    cumStage Q.toStochasticGame σ i (n + 1) h none =
      liveMean Q.toStochasticGame none (liveRow σ h) i +
      (n : ℝ) * expectedExitReward Q.toStochasticGame none (liveRow σ h) i +
      (1 - hazard Q.toStochasticGame none (liveRow σ h)) *
        cumStage Q.toStochasticGame σ i n (nextWait h) none := by
  let G := Q.toStochasticGame
  let u := cumStage G σ i n (nextWait h) none
  rw [cumStage_succ_live (quittingGame_isAbsorbingGame Q)]
  have stay (b : JointAction (@quittingAction I) none) :
      stayProb G none b * cumStage G σ i n (⟨none, b⟩ :: h) none =
        u + (-u) * exitProb G none b := by
    have he := stayProb_add_exitProb G none b
    by_cases hb : ∃ j, (b j : Bool) = true
    · have hp : exitProb G none b = 1 := (quitting_exitProb_none Q b).trans (ite_eq_left hb)
      rw [hp, show stayProb G none b = 0 by linarith]
      ring
    · have heq : b = qJoint (fun _ => false) := by
        funext j
        exact Bool.eq_false_iff.mpr (fun hj => hb ⟨j, hj⟩)
      subst b
      change stayProb G none _ * u = _
      linear_combination u * he
  have aux := FinDist.expect_congr (jointLaw σ h none) (fun a =>
    congrArg ((G.stageGame none).payoff i a + (n : ℝ) * exitReward G none i a + ·) (stay a))
  erw [aux]
  rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_add,
    FinDist.expect_const, FinDist.expect_mul_const, FinDist.expect_mul_const]
  unfold liveMean expectedExitReward hazard liveRow jointLaw
  dsimp [u, G]
  ring

def quitRate (x : QuitRow I) (i : I) : ℝ := (x i).pmf true

omit [Fintype I] [DecidableEq I] in
lemma rate_pair (x : QuitRow I) (i : I) : (x i).pmf false + quitRate x i = 1 := by
  have h := (x i).sum_one
  change ∑ b : Bool, (x i).pmf b = 1 at h
  erw [Fintype.sum_bool, add_comm] at h
  exact h

omit [Fintype I] [DecidableEq I] in
lemma rate_mem (x : QuitRow I) (i : I) : quitRate x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(x i).nonneg true, by linarith [rate_pair x i, (x i).nonneg false]⟩

lemma split_row (x : QuitRow I) (i : I) (f : JointAction (@quittingAction I) none → ℝ) :
    (FinDist.productD x).expect f =
      (1 - quitRate x i) * (FinDist.productD (soloRow x i false)).expect f +
      quitRate x i * (FinDist.productD (soloRow x i true)).expect f := by
  have h := FinDist.expect_productD_update x i (x i) f
  rw [Function.update_eq_self] at h
  rw [h]
  let g := fun a : quittingAction none i => (FinDist.productD (soloRow x i a)).expect f
  change (∑ a : Bool, (x i).pmf a * g a) = _
  rw [Fintype.sum_bool, add_comm, show (x i).pmf false = 1 - quitRate x i by
    linarith [rate_pair x i]]
  rfl

lemma split_advance (Q : QuittingGame I) (x : QuitRow I) (i j : I) (v : ℝ) :
    advance Q x j v = (1 - quitRate x i) * advance Q (soloRow x i false) j v +
      quitRate x i * advance Q (soloRow x i true) j v := by
  unfold advance expectedExitReward hazard
  rw [split_row x i, split_row x i]
  ring

omit [Fintype I] in
lemma liveRow_update (σ : Profile (@quittingAction I)) (i : I)
    (τ : Strategy (@quittingAction I) i) (h : History (@quittingAction I))
    (b : quittingAction none i) :
    soloRow (liveRow (Function.update σ i τ) h) i b = soloRow (liveRow σ h) i b := by
  funext j
  by_cases hj : j = i
  · subst j; simp [soloRow]
  · simp [soloRow, liveRow, hj]

end Uniform.Frontier.CardozoQuittingSPE2026


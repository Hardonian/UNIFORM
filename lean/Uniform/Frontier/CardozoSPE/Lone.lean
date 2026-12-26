/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.FivePath
public import Uniform.Frontier.CardozoSPE.Loss

/-! # Exclusion of single-controller tails -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Filter

/-- Only j can quit. Their rate may change arbitrarily with the date. -/
def Alone (x : QuitRow I) (j : I) : Prop := ∀ i, i ≠ j → x i = FinDist.pure false

omit [Fintype I] in
lemma Alone.rows [Finite I] {x : QuitRow I} {j : I} (h : Alone x j) :
    soloRow x j false = pureQuittingRow (fun _ => false) ∧
    soloRow x j true = pureQuittingRow (singleQuitAct j) := by
  let := Fintype.ofFinite I
  have eq (b : quittingAction none j) :
      soloRow x j b = soloRow (pureQuittingRow (fun _ => false)) j b := by
    funext i
    by_cases hi : i = j
    · subst i; simp only [soloRow, Function.update_self]
    · simp only [soloRow, Function.update_of_ne hi]
      exact h i hi
  constructor
  · erw [eq, soloRow_pureQuittingRow, update_wait]
    rfl
  · erw [eq, soloRow_pureQuittingRow, update_wait]
    rfl

lemma alone_advance {x : QuitRow I} {j : I} (h : Alone x j) (Q : QuittingGame I)
    (i : I) (v : ℝ) :
    advance Q x i v = (1 - quitRate x j) * v + quitRate x j * soloValue Q j i := by
  rw [split_advance Q x j, h.rows.1, h.rows.2]
  unfold advance expectedExitReward hazard
  erw [productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
    FinDist.expect_pure, FinDist.expect_pure, FinDist.expect_pure, exit_receipt,
    exit_receipt, exit_wait, exit_quit Q ⟨j, by simp [singleQuitAct]⟩, solo_receipt]
  unfold soloValue
  ring

lemma alone_join {x : QuitRow I} {i j : I} (h : Alone x j) (hi : i ≠ j)
    (Q : QuittingGame I) (v : ℝ) :
    advance Q (soloRow x i true) i v =
      (1 - quitRate x j) * soloValue Q i i +
      quitRate x j * Q.payoff (Function.update (singleQuitAct j) i true) i := by
  have swap (b : quittingAction none j) :
      soloRow (soloRow x i true) j b = soloRow (soloRow x j b) i true := by
    unfold soloRow
    erw [Function.update_comm hi.symm]
  have hr : quitRate (soloRow x i true) j = quitRate x j := by
    simp only [quitRate, soloRow, Function.update_of_ne hi.symm]
  erw [split_advance Q _ j, hr, swap, swap, h.rows.1, h.rows.2, soloRow_pureQuittingRow,
    soloRow_pureQuittingRow, update_wait]
  have he : ∃ k, Function.update (singleQuitAct j) i true k = true := ⟨i, Function.update_self ..⟩
  unfold advance expectedExitReward hazard
  erw [productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
    FinDist.expect_pure, FinDist.expect_pure, FinDist.expect_pure, exit_receipt,
    exit_receipt, exit_quit Q ⟨i, by simp [singleQuitAct]⟩, exit_quit Q he, solo_receipt,
    receipt, ite_eq_left he]
  unfold soloValue
  ring

variable {x : ℕ → QuitRow (Fin 5)} {ε : ℝ} {N : ℕ}

lemma alone_constant {j i : Fin 5} (h : ∀ t ≥ N, Alone (x t) j)
    (he : fiveGame.payoff (singleQuitAct j) i = fiveGame.continuation i) :
    terminal fiveGame x i N = fiveGame.continuation i := by
  have ht (n) : truncated fiveGame x i n N = fiveGame.continuation i := by
    induction n generalizing N with
    | zero => rfl
    | succ n ih =>
      rw [truncated, alone_advance (h N le_rfl), ih (N := N + 1) (fun t ht => h t (by omega)),
        soloValue, he]
      ring
  exact tendsto_nhds_unique (truncated_tendsto fiveGame x i N) (by
    simp only [ht]; exact tendsto_const_nhds)

lemma lone_zero (H : DateEq fiveGame ε x) (h : ∀ t ≥ N, Alone (x t) 0) : 1 ≤ 4 * ε := by
  have ht (n) : truncated fiveGame x 1 n N + 3 * truncated fiveGame x 0 n N = 2 := by
    induction n generalizing N with
    | zero => norm_num [truncated, fiveGame]
    | succ n ih =>
      have hr := ih (N := N + 1) (fun t ht => h t (by omega))
      rw [truncated, truncated, alone_advance (h N le_rfl),
        alone_advance (h N le_rfl)]
      have h1 : soloValue fiveGame 0 1 = 2 := by norm_num [soloValue, fiveGame, singleQuitAct]
      have h0 : soloValue fiveGame 0 0 = 0 := by norm_num [soloValue, fiveGame, singleQuitAct]
      rw [h1, h0]
      linarith [congrArg (fun a => quitRate (x N) 0 * a) hr]
  have ht' : terminal fiveGame x 1 N + 3 * terminal fiveGame x 0 N = 2 :=
    tendsto_nhds_unique ((truncated_tendsto fiveGame x 1 N).add
      ((truncated_tendsto fiveGame x 0 N).const_mul 3)) (by
        simp only [ht]; exact tendsto_const_nhds)
  let y := fun t => soloRow (x t) 0 false
  have h0 := H N 0 y (fun t j hj => Function.update_of_ne hj _ _)
  rw [terminal_wait fiveGame y 0 N (fun t ht => (h t ht).rows.1)] at h0
  have h1 := H.action 1 N true
  erw [alone_join (h N le_rfl) (show (1 : Fin 5) ≠ 0 by decide)] at h1
  have hu : soloValue fiveGame 1 1 = 0 := by
    norm_num [soloValue, fiveGame, singleQuitAct, withoutZero]
  have hb : fiveGame.payoff (Function.update (singleQuitAct 0) 1 true) 1 = 1 := by decide +kernel
  rw [hu, hb, Rat.cast_one] at h1
  rw [show fiveGame.continuation 0 = 1 by decide, Rat.cast_one] at h0
  linarith [(rate_mem (x N) 0).1]

theorem no_single_controller (H : DateEq fiveGame ε x) (he : ε < 1 / 201)
    (j : Fin 5) (N : ℕ) : ∃ t ≥ N, ¬ Alone (x t) j := by
  by_contra! h
  have gain (i) (hi : i ≠ j)
      (hc : fiveGame.payoff (singleQuitAct j) i = fiveGame.continuation i) :=
    (show (1 - quitRate (x N) j) * soloValue fiveGame i i +
          quitRate (x N) j * fiveGame.payoff (Function.update (singleQuitAct j) i true) i ≤
          (fiveGame.continuation i : ℝ) + ε by
      have hd := H.action i N true
      erw [alone_join (h N le_rfl) hi, alone_constant h hc] at hd
      exact hd)
  fin_cases j
  · linarith [lone_zero H h]
  · have hg := gain 3 (by decide) (by decide +kernel)
    norm_num [soloValue, fiveGame, singleQuitAct, withoutZero, Function.update] at hg
    linarith
  · have hg := gain 4 (by decide) (by decide +kernel)
    norm_num [soloValue, fiveGame, singleQuitAct, withoutZero, Function.update] at hg
    linarith
  · have hg := gain 2 (by decide) (by decide +kernel)
    have hk := gain 0 (by decide) (by decide +kernel)
    norm_num [soloValue, fiveGame, singleQuitAct, withoutZero, Function.update] at hg hk
    linarith
  · have hg := gain 1 (by decide) (by decide +kernel)
    norm_num [soloValue, fiveGame, singleQuitAct, withoutZero, Function.update] at hg
    linarith

end Uniform.Frontier.CardozoQuittingSPE2026


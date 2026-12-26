/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Terminal
public import Uniform.Frontier.CardozoSPE.Five

/-! # Necessary conditions on every tail of the five-player game -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

variable {ε : ℝ} {x : ℕ → QuitRow I}

lemma terminal_exit (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (t : ℕ)
    {a : I → Bool} (ha : x t = pureQuittingRow a) (he : ∃ j, a j = true) :
    terminal Q x i t = Q.payoff a i := by
  rw [terminal_step, ha, advance, hazard, expectedExitReward, productD_pureQuittingRow,
    FinDist.expect_pure, FinDist.expect_pure, exit_receipt, exit_quit Q he, receipt,
    ite_eq_left he]
  ring

lemma terminal_wait (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (t : ℕ)
    (h : ∀ n ≥ t, x n = pureQuittingRow (fun _ => false)) :
    terminal Q x i t = Q.continuation i := by
  have ha (k) : truncated Q x i k t = Q.continuation i := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih =>
      rw [truncated, h t le_rfl, ih (t + 1) (fun n hn => h n (by omega)), advance,
        hazard, expectedExitReward, productD_pureQuittingRow, FinDist.expect_pure,
        FinDist.expect_pure, exit_receipt, exit_wait]
      ring
  exact tendsto_nhds_unique (truncated_tendsto Q x i t) (by
    simp only [ha]; exact tendsto_const_nhds)

lemma DateEq.pure_switch (h : DateEq Q ε x) {t : ℕ} {a : I → Bool}
    (ha : x t = pureQuittingRow a) (he : ∃ j, a j = true) (i : I) (b : Bool)
    (hb : ∃ j, Function.update a i b j = true) :
    (Q.payoff (Function.update a i b) i : ℝ) ≤ Q.payoff a i + ε := by
  let y := fun n => soloRow (x n) i b
  have hd := h t i y (fun n j hj => Function.update_of_ne hj _ _)
  rw [terminal_exit Q x i t ha he, terminal_exit Q y i t
    (show y t = pureQuittingRow (Function.update a i b) by
      unfold y; erw [ha, soloRow_pureQuittingRow]) hb] at hd
  exact hd

/-- If anyone in N exits in a pure row, an immediate switch preserving
absorption earns at least 1/200, regardless of future play. -/
lemma five_row_switch (a : Fin 5 → Bool) :
    (∀ j, j ≠ 0 → a j = false) ∨
    ((∃ j, a j = true) ∧ ∃ i b, (∃ j, Function.update a i b j = true) ∧
      fiveGame.payoff a i + 1 / 200 ≤ fiveGame.payoff (Function.update a i b) i) := by
  have eq : a = ![a 0, a 1, a 2, a 3, a 4] := by funext i; fin_cases i <;> rfl
  rw [eq]
  generalize a 0 = a0, a 1 = a1, a 2 = a2, a 3 = a3, a 4 = a4
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide +kernel

/-- Even an eventually deterministic tail is impossible. -/
theorem five_mixes_on_every_tail {x : ℕ → QuitRow (Fin 5)} (h : DateEq fiveGame ε x)
    (he : ε < 1 / 200) (N : ℕ) :
    ∃ t ≥ N, ∀ a, x t ≠ pureQuittingRow a := by
  by_contra! hn
  have rows (t : ℕ) (ht : N ≤ t) :
      x t = pureQuittingRow (fun _ => false) ∨ x t = pureQuittingRow (singleQuitAct 0) := by
    obtain ⟨a, ha⟩ := hn t ht
    rcases five_row_switch a with hs | ⟨hex, i, b, hb, hgain⟩
    · rw [ha]
      cases h0 : a 0
      · left
        congr 1
        funext j
        by_cases hj : j = 0
        · exact hj.symm ▸ h0
        · exact hs j hj
      · right
        congr 1
        funext j
        by_cases hj : j = 0
        · subst j; simp [singleQuitAct, h0]
        · simp [singleQuitAct, hj, hs j hj]
    · have hg : (fiveGame.payoff a i : ℝ) + 1 / 200 ≤
          fiveGame.payoff (Function.update a i b) i := by
        have hr := (Rat.cast_le (K := ℝ)).mpr hgain
        push_cast at hr
        exact hr
      linarith only [hg, h.pure_switch ha hex i b hb, he]
  let wait : ℕ → QuitRow (Fin 5) := fun _ => pureQuittingRow (fun _ => false)
  have hx (t) (ht : N ≤ t) : x t = wait t := by
    rcases rows t ht with hw | hq
    · exact hw
    let y := fun n => if N ≤ n then wait n else x n
    have hd := h t 0 y (by
      intro n j hj
      unfold y
      split
      next hN =>
        rcases rows n hN with hh | hh
        · rw [hh]
        · rw [hh]; simp [wait, pureQuittingRow, singleQuitAct, hj]
      next => rfl)
    rw [terminal_wait fiveGame y 0 t (fun n hnt => ite_eq_left (ht.trans hnt)),
      terminal_exit fiveGame x 0 t hq ⟨0, by decide⟩] at hd
    norm_num [fiveGame, singleQuitAct] at hd
    linarith
  let y := fun n => soloRow (x n) 1 true
  have hd := h N 1 y (fun n j hj => Function.update_of_ne hj _ _)
  have hy : y N = pureQuittingRow (singleQuitAct 1) := by
    unfold y
    rw [hx N le_rfl]
    unfold wait
    erw [soloRow_pureQuittingRow, update_wait]
    rfl
  rw [terminal_exit fiveGame y 1 N hy ⟨1, by decide⟩,
    terminal_wait fiveGame x 1 N hx] at hd
  norm_num [fiveGame, singleQuitAct, withoutZero] at hd
  linarith

end Uniform.Frontier.CardozoQuittingSPE2026


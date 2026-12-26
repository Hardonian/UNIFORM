/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Tails

/-! # Simultaneous returns of prescribed and best-response values -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Filter

def available (Q : QuittingGame I) (x : ℕ → QuitRow I) (t : ℕ) (i : I) : Set ℝ :=
  {r | ∃ y : ℕ → QuitRow I, (∀ k j, j ≠ i → y k j = x k j) ∧ terminal Q y i t = r}

def best (Q : QuittingGame I) (x : ℕ → QuitRow I) (t : ℕ) (i : I) :=
  sSup (available Q x t i)

lemma available_self (Q : QuittingGame I) (x : ℕ → QuitRow I) (t : ℕ) (i : I) :
    terminal Q x i t ∈ available Q x t i := ⟨x, fun _ _ _ => rfl, rfl⟩

lemma available_bdd (Q : QuittingGame I) (x : ℕ → QuitRow I) (t : ℕ) (i : I) :
    BddAbove (available Q x t i) := by
  refine ⟨Q.toStochasticGame.payoffBound, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact (abs_le.mp (terminal_bound Q y i t)).2

lemma best_bounds {x : ℕ → QuitRow I} {ε : ℝ} (H : DateEq Q ε x) (t : ℕ) (i : I) :
    terminal Q x i t ≤ best Q x t i ∧ best Q x t i ≤ terminal Q x i t + ε ∧
    |best Q x t i| ≤ Q.toStochasticGame.payoffBound := by
  have h := available_self Q x t i
  have hl := le_csSup (available_bdd ..) h
  refine ⟨hl, csSup_le ⟨_, h⟩ ?_, abs_le.mpr ⟨(abs_le.mp (terminal_bound ..)).1.trans hl,
    csSup_le ⟨_, h⟩ ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact H t i y hy
  · rintro _ ⟨y, _, rfl⟩
    exact (abs_le.mp (terminal_bound Q y i t)).2

/-- A deviation may choose today's action, then nearly optimize at tomorrow's cut. -/
lemma best_step (Q : QuittingGame I) (x : ℕ → QuitRow I) (t : ℕ) (i : I)
    (b : quittingAction none i) :
    advance Q (soloRow (x t) i b) i (best Q x (t + 1) i) ≤ best Q x t i := by
  by_contra! h
  let a := soloRow (x t) i b
  let e := advance Q a i (best Q x (t + 1) i) - best Q x t i
  have hp : 0 < e := sub_pos.mpr h
  obtain ⟨_, ⟨y, hy, rfl⟩, hh⟩ := exists_lt_of_lt_csSup
    (show (available Q x (t + 1) i).Nonempty from ⟨_, available_self ..⟩)
    (show best Q x (t + 1) i - e < _ from sub_lt_self _ hp)
  let z := Function.update y t a
  have hz : terminal Q z i t ∈ available Q x t i := by
    refine ⟨z, ?_, rfl⟩
    intro n j hj
    by_cases hn : n = t
    · subst n; simp [z, a, soloRow, hj]
    · simp [z, hn, hy _ _ hj]
  have hb : terminal Q z i t ≤ best Q x t i := le_csSup (available_bdd ..) hz
  rw [terminal_step, show z t = a from Function.update_self .., terminal_congr
    (x := z) (y := y) Q i (t + 1) (fun k hk => Function.update_of_ne (by omega) _ _)] at hb
  have hc : e ≤ |advance Q a i (best Q x (t + 1) i) - advance Q a i (terminal Q y i (t + 1))| :=
    (sub_le_sub_left hb _).trans (le_abs_self _)
  rw [advance_difference] at hc
  have hd : terminal Q y i (t + 1) ≤ best Q x (t + 1) i :=
    le_csSup (available_bdd ..) ⟨y, hy, rfl⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hd)] at hc
  exact (not_lt_of_ge (hc.trans (mul_le_of_le_one_left (sub_nonneg.mpr hd)
    (sub_le_self _ (hazard_nonneg ..))))) (by linarith)

/-- Take two cuts close in both sets of labels with enough intervening
opposing hazard for every player, even if the rates are very small. -/
theorem simultaneous_return {x : ℕ → QuitRow (Fin 5)} {ε η : ℝ} {N : ℕ}
    (H : UniformTail fiveGame ε N x) (he : ε < 1 / 201) (hη : 0 < η) :
    ∃ a b, a < b ∧ ∀ i,
      (∑ k ∈ Finset.range a, rivalRate fiveGame (x k) i) + 1 ≤
        (∑ k ∈ Finset.range b, rivalRate fiveGame (x k) i) ∧
      |terminal fiveGame x i a - terminal fiveGame x i b| ≤ η ∧
      |best fiveGame x a i - best fiveGame x b i| ≤ η := by
  let B := fiveGame.toStochasticGame.payoffBound
  let f := fun t (j : Fin 5 ⊕ Fin 5) =>
    Sum.elim (fun i => terminal fiveGame x i t) (best fiveGame x t) j
  have hc : IsCompact (Set.Icc (fun _ : Fin 5 ⊕ Fin 5 => -B) (fun _ => B)) := isCompact_Icc
  have hf (t) : f t ∈ Set.Icc (fun _ => -B) (fun _ => B) := by
    have hu (j) : |f t j| ≤ B := by
      cases j with
      | inl i => exact terminal_bound ..
      | inr i => exact (best_bounds H.date t i).2.2
    exact ⟨fun j => (abs_le.mp (hu j)).1, fun j => (abs_le.mp (hu j)).2⟩
  obtain ⟨_, _, φ, hφ, ht⟩ := hc.tendsto_subseq hf
  obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq η hη
  let s (i : Fin 5) (n : ℕ) := ∑ k ∈ Finset.range n, rivalRate fiveGame (x k) i
  have ev : ∀ᶠ n in atTop, ∀ i, s i (φ m) + 1 ≤ s i (φ n) :=
    eventually_all.mpr fun i => ((recurrent_rivals H he i).comp hφ.tendsto_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨n, hn, hs⟩ := ((eventually_gt_atTop m).and ev).exists
  have hd (j) := (dist_le_pi_dist (f (φ m)) (f (φ n)) j).trans (hm m le_rfl n hn.le).le
  simp only [Real.dist_eq] at hd
  exact ⟨_, _, hφ hn, fun i => ⟨hs i, hd (.inl i), hd (.inr i)⟩⟩

end Uniform.Frontier.CardozoQuittingSPE2026


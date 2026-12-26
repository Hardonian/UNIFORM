/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Pure

/-! # Two-date threats and unilateral deviations -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A deterministic schedule on the unique live path. -/
def scheduled (a : ℕ → I → Bool) : Profile (@quittingAction I) :=
  fun i h s => stationaryProfile none (pureQuittingRow (a h.length)) i h s

/-- From the initial state every deviation is weakly worse at each date
after the first. This suffices for the limiting average comparison. -/
def TailDominance (Q : QuittingGame I) (a : ℕ → I → Bool) : Prop :=
  ∀ i (τ : Strategy (@quittingAction I) i) (t : ℕ),
    Q.toStochasticGame.stream none (Function.update (scheduled a) i τ) i (t + 1) ≤
      Q.toStochasticGame.stream none (scheduled a) i (t + 1)

lemma scheduled_cond (a : ℕ → I → Bool) (i : I) (τ : Strategy (@quittingAction I) i)
    (h : History (@quittingAction I)) (b : quittingAction none i) :
    Game.condJointLaw (Function.update (scheduled a) i τ) i h none b =
      FinDist.pure (qJoint (Function.update (a h.length) i (b : Bool))) := by
  rw [← productD_pureQuittingRow, ← soloRow_pureQuittingRow]
  unfold Game.condJointLaw soloRow
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj, scheduled]

lemma scheduled_exit (Q : QuittingGame I) (a : ℕ → I → Bool) (i : I)
    (h : History (@quittingAction I)) (t : ℕ) (hq : ∃ j, a h.length j = true) :
    Q.toStochasticGame.stage (scheduled a) i t h none = (Q.payoff (a h.length) i : ℝ) := by
  have hl : jointLaw (scheduled a) h none = FinDist.pure (qJoint (a h.length)) := by
    unfold jointLaw scheduled
    simp only [stationaryProfile_live, productD_pureQuittingRow]
  cases t with
  | zero =>
    rw [Game.stage, hl, FinDist.expect_pure, stage_receipt, receipt, ite_eq_left hq]
  | succ t =>
    rw [Game.stage_succ, hl, FinDist.expect_pure]
    have ht : Q.toStochasticGame.transition none (qJoint (a h.length)) =
        FinDist.pure (some (a h.length)) := by
      change quittingTransition none _ = _
      simp only [quittingTransition, show ∃ j, (qJoint (a h.length) j : Bool) = true from hq,
        ↓reduceDIte]
      rfl
    rw [ht, FinDist.expect_pure, quittingGame_stage_absorbing_const]

/-- If no action can prevent exit, the two terminal comparisons suffice. -/
lemma scheduled_deviation_le (Q : QuittingGame I) (a : ℕ → I → Bool) (i : I)
    (τ : Strategy (@quittingAction I) i) (h : History (@quittingAction I)) (t : ℕ)
    (z : ℚ) (he : ∀ b, (∃ j, Function.update (a h.length) i b j = true) ∧
      Q.payoff (Function.update (a h.length) i b) i ≤ z) :
    Q.toStochasticGame.stage (Function.update (scheduled a) i τ) i t h none ≤ (z : ℝ) := by
  cases t with
  | zero =>
    rw [Game.stage, Game.jointLaw_update_expect_eq_cond]
    refine FinDist.expect_le_const _ fun b => ?_
    rw [scheduled_cond, FinDist.expect_pure, stage_receipt, receipt, ite_eq_left (he b).1]
    exact_mod_cast (he b).2
  | succ t =>
    rw [Game.stage_succ, Game.jointLaw_update_expect_eq_cond]
    refine FinDist.expect_le_const _ fun b => ?_
    rw [scheduled_cond, FinDist.expect_pure]
    let r := Function.update (a h.length) i (b : Bool)
    have ht : Q.toStochasticGame.transition none (qJoint r) = FinDist.pure (some r) := by
      change quittingTransition none _ = _
      simp only [quittingTransition, show ∃ j, (qJoint r j : Bool) = true from (he b).1,
        ↓reduceDIte]
      rfl
    rw [ht, FinDist.expect_pure, quittingGame_stage_absorbing_const]
    exact_mod_cast (he b).2

/-- An exit today deters all rivals. If a deviation prevents it, the next
row forces absorption at a payoff no better for that deviator. -/
theorem dominance_of_threat (Q : QuittingGame I) (a : ℕ → I → Bool)
    (hq : ∃ j, a 0 j = true)
    (ht : ∀ i b, if ∃ j, Function.update (a 0) i b j = true then
        Q.payoff (Function.update (a 0) i b) i ≤ Q.payoff (a 0) i
      else ∀ c, (∃ j, Function.update (a 1) i c j = true) ∧
        Q.payoff (Function.update (a 1) i c) i ≤ Q.payoff (a 0) i) :
    TailDominance Q a := by
  intro i τ t
  unfold Game.stream
  rw [scheduled_exit Q a i [] _ hq, Game.stage_succ, Game.jointLaw_update_expect_eq_cond]
  refine FinDist.expect_le_const _ fun b => ?_
  rw [scheduled_cond, FinDist.expect_pure, List.length_nil]
  let r := Function.update (a 0) i (b : Bool)
  have hb := ht i (b : Bool)
  by_cases hr : ∃ j, r j = true
  · rw [ite_eq_left hr] at hb
    have he : Q.toStochasticGame.transition none (qJoint r) = FinDist.pure (some r) := by
      change quittingTransition none _ = _
      simp only [quittingTransition, show ∃ j, (qJoint r j : Bool) = true from hr, ↓reduceDIte]
      rfl
    rw [he, FinDist.expect_pure, quittingGame_stage_absorbing_const]
    exact_mod_cast hb
  · rw [ite_eq_right hr] at hb
    have hw : Q.toStochasticGame.transition none (qJoint r) = FinDist.pure none := by
      change quittingTransition none _ = _
      simp only [quittingTransition, show ¬∃ j, (qJoint r j : Bool) = true from hr, ↓reduceDIte]
    rw [hw, FinDist.expect_pure]
    exact scheduled_deviation_le Q a i τ _ _ _ hb

/-- The first payoff can differ by at most twice the stage bound. All subsequent
differences are nonpositive, uniformly over history-dependent deviations. -/
theorem initial_regret_le {Q : QuittingGame I} {a : ℕ → I → Bool} (h : TailDominance Q a)
    (i : I) (τ : Strategy (@quittingAction I) i) (n : ℕ) :
    average (Q.toStochasticGame.stream none (Function.update (scheduled a) i τ) i) (n + 1) ≤
      average (Q.toStochasticGame.stream none (scheduled a) i) (n + 1) +
        2 * Q.toStochasticGame.payoffBound / ↑(n + 1 : ℕ) := by
  unfold average
  rw [← add_div, Finset.sum_range_succ', Finset.sum_range_succ']
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs := Finset.sum_le_sum (s := Finset.range n) fun t _ => h i τ t
  have h₁ := Q.toStochasticGame.abs_stream_le_payoffBound none (scheduled a) i 0
  have h₂ := Q.toStochasticGame.abs_stream_le_payoffBound none
    (Function.update (scheduled a) i τ) i 0
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

/-- A single pure schedule and payoff vector work at every accuracy, from
the empty history. Both the horizon and discount thresholds may vary. -/
def PureInitialSchedule (Q : QuittingGame I) (a : ℕ → I → Bool) : Prop :=
  ∃ v, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (l₀ : ℝ), 0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
    (∀ n ≥ N, Q.toStochasticGame.Delivers (fun x => average x n) v ε (scheduled a)) ∧
    (∀ l : ℝ, 0 < l → l ≤ l₀ →
      Q.toStochasticGame.Delivers (fun x => discounted x l) v ε (scheduled a))

theorem pure_initial_of_tail {Q : QuittingGame I} {a : ℕ → I → Bool}
    (hq : ∃ j, a 0 j = true) (h : TailDominance Q a) : PureInitialSchedule Q a := by
  let w := fun i => (Q.payoff (a 0) i : ℝ)
  let G := Q.toStochasticGame
  refine ⟨extendPayoff G none w, fun ε he => ?_⟩
  obtain ⟨N, hn, hlim⟩ := exists_nat_threshold_of_const_div (2 * G.payoffBound) (half_pos he)
  have ha : ∀ n ≥ N, G.Delivers (fun x => average x n) (extendPayoff G none w)
      (ε / 2) (scheduled a) := by
    intro n hn'
    have hn1 : 1 ≤ n := hn.trans_le hn'
    apply delivers_average_of_live (quittingGame_isAbsorbingGame Q) (half_pos he).le hn1
    intro i
    constructor
    · have hbase : G.stream none (scheduled a) i = fun _ => w i :=
        funext fun t => scheduled_exit Q a i [] t hq
      rw [hbase, average_const _ hn1, sub_self, abs_zero]
      exact (half_pos he).le
    · intro τ
      cases n with
      | zero => omega
      | succ n => exact (initial_regret_le h i τ n).trans (add_le_add_right (hlim _ hn') _)
  obtain ⟨hl, hlt, hd⟩ := G.delivers_average_to_discounted (scheduled a) hn (half_pos he) ha
  rw [show 2 * (ε / 2) = ε by ring] at hd
  exact ⟨N, _, hn, hl, hlt,
    fun n hn' => Game.Delivers.mono_eps G (half_le_self he.le) (ha n hn'), hd⟩
end Uniform.Frontier.CardozoQuittingSPE2026

/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Uniform.Frontier.CardozoSPE.Repetition

/-! # Terminal values along the live path -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Filter

/-- Replace all stops after the given horizon by perpetual continuation. -/
def truncated (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) : ℕ → ℕ → ℝ
  | 0, _ => Q.continuation i
  | n + 1, t => advance Q (x t) i (truncated Q x i n (t + 1))

lemma live_mean_eq (Q : QuittingGame I) (x : QuitRow I) (i : I) :
    liveMean Q.toStochasticGame none x i = advance Q x i (Q.continuation i) := by
  let G := Q.toStochasticGame
  let c : ℝ := Q.continuation i
  have he (b : JointAction (@quittingAction I) none) :
      (G.stageGame none).payoff i b = exitReward G none i b + (c + (-c) * exitProb G none b) := by
    unfold G c
    erw [quitting_stagePayoff_none, quitting_exitReward_none, quitting_exitProb_none]
    split <;> ring
  unfold liveMean advance expectedExitReward hazard
  erw [FinDist.expect_congr (FinDist.productD x) he, FinDist.expect_add, FinDist.expect_add,
    FinDist.expect_const, FinDist.expect_mul_const]
  unfold G c
  ring

lemma continuation_bound (Q : QuittingGame I) (i : I) :
    |(Q.continuation i : ℝ)| ≤ Q.toStochasticGame.payoffBound := by
  have h := Q.toStochasticGame.abs_payoff_le_payoffBound i none (qJoint (fun _ => false))
  erw [stage_receipt] at h
  simpa [receipt] using h

/-- At most 2B total variation, without requiring eventual exit. -/
theorem truncated_variation (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (n t : ℕ) :
    ∑ k ∈ Finset.range n, dist (truncated Q x i k t) (truncated Q x i (k + 1) t) ≤
      2 * Q.toStochasticGame.payoffBound := by
  let G := Q.toStochasticGame
  induction n generalizing t with
  | zero => simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) G.payoffBound_nonneg)
  | succ n ih =>
    let q := hazard G none (x t)
    let B := G.payoffBound
    have hq : 0 ≤ q := hazard_nonneg ..
    have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr (hazard_le_one ..)
    have h0 : dist (truncated Q x i 0 t) (truncated Q x i 1 t) ≤ 2 * B * q := by
      rw [truncated, truncated, truncated, Real.dist_eq, advance]
      have hr := abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G none (x t) i)
      have hc := abs_le.mp (continuation_bound Q i)
      unfold B q G at *
      apply abs_le.mpr
      constructor <;>
        linarith [mul_le_mul_of_nonneg_left hc.1 hq, mul_le_mul_of_nonneg_left hc.2 hq]
    rw [Finset.sum_range_succ']
    have h1 (k : ℕ) : dist (truncated Q x i (k + 1) t) (truncated Q x i (k + 1 + 1) t) =
        (1 - q) * dist (truncated Q x i k (t + 1)) (truncated Q x i (k + 1) (t + 1)) := by
      rw [truncated, truncated, Real.dist_eq, advance_difference, Real.dist_eq]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    change _ + _ ≤ 2 * B
    linarith only [mul_le_mul_of_nonneg_left (ih (t + 1)) hq1, h0]

def terminal (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (t : ℕ) : ℝ :=
  limUnder atTop (fun n => truncated Q x i n t)

theorem truncated_tendsto (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (t : ℕ) :
    Tendsto (fun n => truncated Q x i n t) atTop (nhds (terminal Q x i t)) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (f := fun n => truncated Q x i n t)
    (summable_of_sum_range_le (fun _ => dist_nonneg) (fun n => truncated_variation Q x i n t)))
  unfold terminal
  rw [hv.limUnder_eq]
  exact hv

lemma terminal_step (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (t : ℕ) :
    terminal Q x i t = advance Q (x t) i (terminal Q x i (t + 1)) := by
  apply tendsto_nhds_unique ((truncated_tendsto Q x i t).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_def, truncated, advance]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (truncated_tendsto Q x i (t + 1)))

def waitPath (I : Type) : ℕ → History (@quittingAction I)
  | 0 => []
  | t + 1 => nextWait (waitPath I t)

def pathRows (σ : Profile (@quittingAction I)) (t : ℕ) := liveRow σ (waitPath I t)

/-- The stage at index n equals the exit payoff truncated after n+1 dates. -/
theorem stage_truncated (Q : QuittingGame I) (σ : Profile (@quittingAction I)) (i : I) (n t : ℕ) :
    subgameStream Q.toStochasticGame (waitPath I t) none σ i n =
      truncated Q (pathRows σ) i (n + 1) t := by
  induction n generalizing t with
  | zero =>
    rw [truncated, truncated, ← live_mean_eq]
    rfl
  | succ n ih =>
    let G := Q.toStochasticGame
    have hd (k : ℕ) (h : History (@quittingAction I)) :
        cumStage G σ i (k + 1) h none = cumStage G σ i k h none +
          subgameStream G h none σ i k := Finset.sum_range_succ ..
    have h := cum_live Q σ i (n + 1) (waitPath I t)
    rw [hd, cum_live, hd n, Nat.cast_succ] at h
    rw [truncated, ← ih (t + 1), advance, pathRows,
      show waitPath I (t + 1) = nextWait (waitPath I t) from rfl]
    unfold G at h
    linarith only [h]

theorem path_average_tendsto (Q : QuittingGame I) (σ : Profile (@quittingAction I)) (i : I)
    (t : ℕ) :
    Tendsto (fun n => average (subgameStream Q.toStochasticGame (waitPath I t) none σ i) n)
      atTop (nhds (terminal Q (pathRows σ) i t)) := by
  have h := ((truncated_tendsto Q (pathRows σ) i t).comp (tendsto_add_atTop_nat 1)).cesaro
  simpa only [average, stage_truncated, div_eq_inv_mul, Function.comp_def] using h

lemma waitPath_length (I : Type) (t : ℕ) : (waitPath I t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [waitPath, nextWait, ih]

/-- Date deviations are arbitrary sequences of distributions, independent
of other players' private randomization. -/
def DateEq (Q : QuittingGame I) (ε : ℝ) (x : ℕ → QuitRow I) : Prop :=
  ∀ t i (y : ℕ → QuitRow I), (∀ n j, j ≠ i → y n j = x n j) →
    terminal Q y i t ≤ terminal Q x i t + ε

theorem dateEq_of_spe {ε : ℝ} {σ : Profile (@quittingAction I)}
    (h : IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ) :
    DateEq Q ε (pathRows σ) := by
  obtain ⟨v, N, l, _, _, _, ha, _⟩ := h
  intro t i y hy
  let τ : Strategy (@quittingAction I) i := cycleProfile y i
  let ρ := Function.update σ i τ
  have hr : pathRows ρ = y := by
    funext n j
    by_cases hj : j = i
    · subst j
      unfold pathRows liveRow ρ τ
      rw [Function.update_self]
      change liveRow (cycleProfile y) (waitPath I n) i = _
      rw [cycle_live, waitPath_length]
    · rw [hy n j hj]
      unfold pathRows liveRow ρ
      rw [Function.update_of_ne hj]
  rw [← hr]
  apply le_of_tendsto_of_tendsto (path_average_tendsto Q ρ i t)
    ((path_average_tendsto Q σ i t).add_const ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ((subgameDelivers_iff_update ..).mp (ha n hn) (waitPath I t) none i).2 τ

lemma terminal_bound (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (t : ℕ) :
    |terminal Q x i t| ≤ Q.toStochasticGame.payoffBound := by
  apply le_of_tendsto ((truncated_tendsto Q x i t).abs)
  apply Eventually.of_forall
  intro n
  induction n generalizing t with
  | zero => exact continuation_bound Q i
  | succ n ih => exact advance_bound Q _ _ (ih _)

end Uniform.Frontier.CardozoQuittingSPE2026


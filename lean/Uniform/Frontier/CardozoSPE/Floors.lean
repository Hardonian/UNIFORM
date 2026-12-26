/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Cardozo.PerturbedField
public import Uniform.Frontier.CardozoSPE.Repetition

/-! # Stationary fixed points with positive lower bounds -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

def stopPay (Q : QuittingGame I) (x : QuitRow I) (i : I) :=
  expectedExitReward Q.toStochasticGame none (soloRow x i true) i

def passPay (Q : QuittingGame I) (x : QuitRow I) (i : I) :=
  expectedExitReward Q.toStochasticGame none (soloRow x i false) i / rivalRate Q x i

lemma rate_le_hazard (Q : QuittingGame I) (x : QuitRow I) (j : I) :
    quitRate x j ≤ hazard Q.toStochasticGame none x := by
  rw [hazard_split Q x j]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (rate_mem x j).2) (hazard_nonneg ..))

lemma rate_le_rival (Q : QuittingGame I) (x : QuitRow I) {i j : I} (hne : j ≠ i) :
    quitRate x j ≤ rivalRate Q x i := by
  have h := rate_le_hazard Q (soloRow x i false) j
  simpa only [rivalRate, quitRate, soloRow, Function.update_of_ne hne] using h

/-- Lower bounds l and downward adjustments d are player-specific. -/
structure FloorPoint (Q : QuittingGame I) (l d : I → ℝ) (x : QuitRow I) : Prop where
  floorRate : ∀ i, l i ≤ quitRate x i
  active : ∀ i, l i < quitRate x i → passPay Q x i + d i ≤ stopPay Q x i
  interior : ∀ i, quitRate x i < 1 → stopPay Q x i ≤ passPay Q x i + d i

lemma rival_pos [Nontrivial I] (Q : QuittingGame I) {x : QuitRow I}
    (hx : ∀ j, 0 < quitRate x j) (i : I) : 0 < rivalRate Q x i := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact (hx _).trans_le (rate_le_rival Q x hj)

/-- Brouwer applied to the clipped coordinate map in §4.2, equation (12). -/
theorem floor_fixed_point [Nontrivial I] (Q : QuittingGame I) (l d : I → ℝ)
    (hl : ∀ i, 0 < l i ∧ l i ≤ 1) : ∃ x, FloorPoint Q l d x := by
  let c (i : I) (z : ℝ) := max (l i) (min 1 z)
  have hc (i z) : c i z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hl i).1.le.trans (le_max_left ..), max_le (hl i).2 (min_le_left ..)⟩
  let y (z : I → ℝ) := quittingMixedRow (fun i => c i (z i)) (fun i => hc i (z i))
  have rate (z i) : quitRate (y z) i = c i (z i) := rfl
  have hm (z i) : 0 < rivalRate Q (y z) i :=
    rival_pos Q (fun j => (hl j).1.trans_le (le_max_left ..)) i
  have hy (i a) : Continuous fun z => (y z i).pmf a := by
    change Bool at a
    cases a
    · change Continuous (fun z : I → ℝ => 1 - c i (z i))
      unfold c; fun_prop
    · change Continuous (fun z : I → ℝ => c i (z i))
      unfold c; fun_prop
  have hcont (i : I) (a : quittingAction none i) (f : JointAction (@quittingAction I) none → ℝ) :
      Continuous (fun z => (FinDist.productD (soloRow (y z) i a)).expect f) :=
    continuous_productD_expect none _ (continuous_soloRow_pmf none y hy i a)
      (fun _ => f) (fun _ => continuous_const)
  let F (z : I → ℝ) (i : I) := c i (z i + stopPay Q (y z) i - passPay Q (y z) i - d i)
  have hF : Continuous F := by
    refine continuous_pi fun i => ?_
    have hS : Continuous (fun z => stopPay Q (y z) i) := hcont i true _
    have hP : Continuous (fun z => passPay Q (y z) i) :=
      (hcont i false _).div (hcont i false _) (fun z => (hm z i).ne')
    unfold F c
    fun_prop
  obtain ⟨z, hz⟩ := finite_fixedPoint F hF (fun _ i => hc i _)
  have hz' (i) : z i = max (l i) (min 1 (z i + stopPay Q (y z) i - passPay Q (y z) i - d i)) :=
    congrFun hz i
  have hlo (i) : l i ≤ z i := (hz' i).symm ▸ le_max_left _ _
  have hhi (i) : z i ≤ 1 := by rw [hz' i]; exact max_le (hl i).2 (min_le_left ..)
  have he (i) : quitRate (y z) i = z i := by
    rw [rate]
    unfold c
    rw [min_eq_right (hhi i), max_eq_right (hlo i)]
  refine ⟨y z, fun i => (hlo i).trans (he i).symm.le, ?_, ?_⟩
  · intro i hi
    rw [he] at hi
    have h := hz' i
    rcases max_choice (l i) (min 1 (z i + stopPay Q (y z) i - passPay Q (y z) i - d i))
      with heq | heq
    · linarith
    · rw [heq] at h
      linarith [(le_min_iff.mp h.le).2]
  · intro i hi
    rw [he] at hi
    have h := (max_le_iff.mp (hz' i).ge).2
    rcases min_le_iff.mp h with h | h <;> linarith

/-- Condition on whether the player or only opponents quit. -/
lemma receipt_identity (Q : QuittingGame I) (x : QuitRow I) (i : I)
    (hm : 0 < rivalRate Q x i) :
    expectedExitReward Q.toStochasticGame none x i =
      quitRate x i * stopPay Q x i +
      (hazard Q.toStochasticGame none x - quitRate x i) * passPay Q x i := by
  rw [hazard_split Q _ i, add_sub_cancel_right, mul_assoc, passPay, mul_div_cancel₀ _ hm.ne',
    expectedExitReward, split_row _ i, add_comm]
  rfl

/-- The two pure receipt caps for a fixed point, before passing to a sequence.
With normalized payoffs and d ≤ √τ the common bound is √τ + 2 max l / q. -/
theorem FloorPoint.regret {l d : I → ℝ} {x : QuitRow I} (H : FloorPoint Q l d x)
    (i : I) (hl : 0 < l i) (hd : 0 ≤ d i) (hm : 0 < rivalRate Q x i) :
    let q := hazard Q.toStochasticGame none x
    let w := expectedExitReward Q.toStochasticGame none x i / q
    let e := d i + 2 * Q.toStochasticGame.payoffBound * l i / q
    stopPay Q x i ≤ w + d i ∧ passPay Q x i ≤ w + e := by
  intro q w e
  let B := Q.toStochasticGame.payoffBound
  have hp := H.floorRate i
  have hp' : quitRate x i ≤ q := rate_le_hazard Q x i
  have hq := hl.trans_le (hp.trans hp')
  have hB : 0 ≤ B := Q.toStochasticGame.payoffBound_nonneg
  have he : w * q = quitRate x i * stopPay Q x i + (q - quitRate x i) * passPay Q x i :=
    (div_mul_cancel₀ _ hq.ne').trans (receipt_identity Q x i hm)
  constructor
  · apply le_of_mul_le_mul_right _ hq
    rcases (rate_mem x i).2.eq_or_lt with hs | hs
    · have hh : q ≤ 1 := hazard_le_one ..
      have hz : q - quitRate x i = 0 := by linarith
      rw [hz, zero_mul, add_zero] at he
      rw [show q = quitRate x i by linarith] at he ⊢
      nlinarith [hl.trans_le hp]
    · linarith only [he, mul_le_mul_of_nonneg_left (H.interior i hs) (sub_nonneg.mpr hp'),
        mul_nonneg hd (hl.trans_le hp).le]
  · apply le_of_mul_le_mul_right _ hq
    unfold e
    rw [add_mul, add_mul, div_mul_cancel₀ (2 * B * l i) hq.ne']
    rcases hp.eq_or_lt with hs | hs
    · have hu : |passPay Q x i| ≤ B := by
        rw [passPay, abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm]
        exact abs_expectedExitReward_le_hazard_mul_payoffBound ..
      have hb : |stopPay Q x i| ≤ B := by
        have h := abs_expectedExitReward_le_hazard_mul_payoffBound Q.toStochasticGame
          none (soloRow x i true) i
        rw [hazard_forced, one_mul] at h
        exact h
      rw [← hs] at he
      change _ ≤ w * q + (d i * q + 2 * B * l i)
      linarith only [he, mul_nonneg hd hq.le, mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hl.le,
        mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hl.le]
    · have h := (le_add_of_nonneg_right hd).trans (H.active i hs)
      linarith only [he, mul_le_mul_of_nonneg_left h (hl.trans hs).le, mul_nonneg hd hq.le,
        mul_nonneg hB hl.le]

theorem stationary_of_receipts (Q : QuittingGame I) (x : QuitRow I) {ε : ℝ}
    (he : 0 < ε) (hm : ∀ i, 0 < rivalRate Q x i) (hq : 0 < hazard Q.toStochasticGame none x)
    (h : ∀ i,
      let w := expectedExitReward Q.toStochasticGame none x i / hazard Q.toStochasticGame none x
      stopPay Q x i ≤ w + ε / 4 ∧ passPay Q x i ≤ w + ε / 4) :
    IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε (stationaryProfile none x) := by
  refine periodic_of_exit_cap x (fun i => expectedExitReward Q.toStochasticGame none x i /
    hazard Q.toStochasticGame none x) he hq (fun _ => rfl) ?_ ?_
  · intro i a _
    rw [soloScore_eq_sub, soloHazard, soloExitReward]
    change Bool at a
    cases a
    · exact sub_nonpos.mpr (by rw [mul_comm]; exact (div_le_iff₀ (hm i)).mp (h i).2)
    · erw [hazard_forced, one_mul]
      exact sub_nonpos.mpr (h i).1
  · intro i a ha
    unfold soloHazard at ha
    change Bool at a
    cases a
    · exact ((hm i).ne' ha).elim
    · erw [hazard_forced] at ha
      exact (one_ne_zero ha).elim

/-- Use τ² as the paper's small parameter to avoid square roots. The bound
holds simultaneously for all choices of floors and penalties in the box. -/
def BoundedFloors (Q : QuittingGame I) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ τ : ℝ, 0 < τ → τ ≤ r →
    ∀ l d : I → ℝ, (∀ i, 0 < l i ∧ l i ≤ τ ^ 2) → (∀ i, 0 ≤ d i ∧ d i ≤ τ) →
    ∀ x, FloorPoint Q l d x → hazard Q.toStochasticGame none x ≤ C * τ ^ 2

theorem stationary_or_bounded [Nontrivial I] (Q : QuittingGame I) :
    PeriodicExistence Q ∨ BoundedFloors Q := by
  by_cases h : BoundedFloors Q
  · exact .inr h
  left
  intro ε he
  let B := Q.toStochasticGame.payoffBound
  have hb : 0 ≤ B := Q.toStochasticGame.payoffBound_nonneg
  unfold BoundedFloors at h
  push Not at h
  obtain ⟨τ, ht, hte, l, d, hl, hd, x, hx, hh⟩ :=
    h (16 * B / ε + 1) (ε / 8) (by positivity) (by positivity)
  let q := hazard Q.toStochasticGame none x
  have hq : 0 < q := lt_trans (by positivity) hh
  have hm := rival_pos Q (fun i => (hl i).1.trans_le (hx.floorRate i))
  refine ⟨1, stationaryProfile none x, ⟨by decide, fun _ _ _ _ _ => rfl⟩,
    stationary_of_receipts Q x he hm hq ?_⟩
  intro i
  obtain ⟨hu, hw⟩ := hx.regret i (hl i).1 (hd i).1 (hm i)
  have hsmall : 2 * B * l i / q ≤ ε / 8 := by
    rw [div_le_iff₀ hq]
    have hh' : 16 * B / ε * τ ^ 2 ≤ q := by
      change _ < q at hh
      linarith [sq_nonneg τ]
    rw [div_mul_eq_mul_div, div_le_iff₀ he] at hh'
    linarith [mul_le_mul_of_nonneg_left (hl i).2 hb]
  exact ⟨hu.trans (add_le_add le_rfl (by linarith [(hd i).2])),
    hw.trans (add_le_add le_rfl (by linarith [(hd i).2]))⟩

/-- Take actual fixed points along a sequence tending to zero. The members
of J receive floor τ², while removed players receive τ⁴ and penalty τ. -/
theorem BoundedFloors.sequence [Nontrivial I] (H : BoundedFloors Q) (J : Set I)
    [DecidablePred (· ∈ J)] :
    ∃ (C : ℝ) (τ : ℕ → ℝ) (x : ℕ → QuitRow I), 0 < C ∧
      Filter.Tendsto τ Filter.atTop (nhds 0) ∧ ∀ n, 0 < τ n ∧
        FloorPoint Q (fun i => if i ∈ J then τ n ^ 2 else τ n ^ 4)
          (fun i => if i ∈ J then 0 else τ n) (x n) ∧
        hazard Q.toStochasticGame none (x n) ≤ C * τ n ^ 2 := by
  obtain ⟨C, r, hc, hr, h⟩ := H
  let τ := fun n : ℕ => min (min r 1) (1 / ((n : ℝ) + 1))
  have ht (n) : 0 < τ n := by unfold τ; positivity
  let l := fun (n : ℕ) (i : I) => if i ∈ J then τ n ^ 2 else τ n ^ 4
  let d := fun (n : ℕ) (i : I) => if i ∈ J then (0 : ℝ) else τ n
  have h1 (n) : τ n ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have hl (n i) : 0 < l n i ∧ l n i ≤ τ n ^ 2 := by
    have hn := ht n
    unfold l
    split
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨by positivity, pow_le_pow_of_le_one hn.le (h1 n) (by decide)⟩
  choose x hx using fun n => floor_fixed_point Q (l n) (d n)
    (fun i => ⟨(hl n i).1, (hl n i).2.trans (pow_le_one₀ (ht n).le (h1 n))⟩)
  refine ⟨C, τ, x, hc, ?_, fun n => ⟨ht n, hx n, h _ (ht n)
    ((min_le_left ..).trans (min_le_left ..)) _ _ (hl n) ?_ _ (hx n)⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (ht n).le) (fun _ => min_le_right ..)
  · intro i
    unfold d
    split <;> simp [(ht n).le]

end Uniform.Frontier.CardozoQuittingSPE2026


/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Price

/-! # The clipped one-date response field -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Set Filter Topology

def clipRate (z : ℝ) := max 0 (min 1 z)

lemma clip_mem (z : ℝ) : clipRate z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

def rowOf (z : Space I) : QuitRow I := quittingMixedRow (fun i => clipRate (z i))
  (fun _ => clip_mem _)

omit [Fintype I] [DecidableEq I] in
lemma row_rate (z : Space I) (i) : quitRate (rowOf z) i = clipRate (z i) := rfl

omit [Fintype I] [DecidableEq I] in
lemma row_continuous (i : I) (a : quittingAction none i) :
    Continuous fun z => (rowOf z i).pmf a := by
  change Bool at a
  cases a
  · change Continuous fun z : Space I => 1 - clipRate (z i)
    unfold clipRate; fun_prop
  · change Continuous fun z : Space I => clipRate (z i)
    unfold clipRate; fun_prop

def project (Q : QuittingGame I) (x : Space I) (i : I) :=
  max (-Q.toStochasticGame.payoffBound) (min Q.toStochasticGame.payoffBound (x i))

lemma project_mem (Q : QuittingGame I) (x : Space I) : project Q x ∈ box Q :=
  ⟨fun _ => le_max_left .., fun _ => max_le
    (neg_le_self Q.toStochasticGame.payoffBound_nonneg) (min_le_left ..)⟩

lemma project_eq {x : Space I} (h : x ∈ box Q) : project Q x = x := by
  funext i
  exact (congrArg (max _) (min_eq_right (h.2 i))).trans (max_eq_right (h.1 i))

def mass (Q : QuittingGame I) (z : Space I) :=
  hazard Q.toStochasticGame none (rowOf z)

def nextValue (Q : QuittingGame I) (y : Space I × Space I) :=
  output Q (rowOf y.2) (project Q y.1)

def response (Q : QuittingGame I) (θ : ℝ) (y : Space I × Space I) (i : I) :=
  y.2 i + score Q θ y.1 (rowOf y.2) i

def fieldMap (Q : QuittingGame I) (θ : ℝ) (y : Space I × Space I) :=
  y.2 - fun i => clipRate (response Q θ y i)

lemma mass_cont (Q : QuittingGame I) : Continuous (mass Q) :=
  continuous_productD_expect none rowOf row_continuous
    (fun _ => exitProb Q.toStochasticGame none) (fun _ => continuous_const)

lemma next_cont (Q : QuittingGame I) : Continuous (nextValue Q) := by
  refine continuous_pi fun i => ?_
  have hc : Continuous fun z => expectedExitReward Q.toStochasticGame none (rowOf z) i :=
    continuous_productD_expect none rowOf row_continuous
      (fun _ => exitReward Q.toStochasticGame none i) (fun _ => continuous_const)
  have hp : Continuous fun x => project Q x i := by unfold project; fun_prop
  exact (hc.comp continuous_snd).add
    ((continuous_const.sub ((mass_cont Q).comp continuous_snd)).mul (hp.comp continuous_fst))

lemma response_cont (Q : QuittingGame I) (θ : ℝ) (i : I) :
    Continuous fun y => response Q θ y i := by
  have hc (a : quittingAction none i) (f : JointAction (@quittingAction I) none → ℝ) :
      Continuous fun z => (FinDist.productD (soloRow (rowOf z) i a)).expect f :=
    continuous_productD_expect none _ (continuous_soloRow_pmf none rowOf row_continuous i a)
      (fun _ => f) (fun _ => continuous_const)
  have ha (a : quittingAction none i) : Continuous fun y : Space I × Space I =>
      advance Q (soloRow (rowOf y.2) i a) i (y.1 i) :=
    ((hc a _).comp continuous_snd).add
      ((continuous_const.sub ((hc a _).comp continuous_snd)).mul
        ((continuous_apply i).comp continuous_fst))
  have hr : Continuous fun y : Space I × Space I => quitRate (rowOf y.2) i :=
    (row_continuous i true).comp continuous_snd
  exact ((continuous_apply i).comp continuous_snd).add
    (((ha true).sub (continuous_const.mul hr)).sub (ha false))

lemma field_cont (Q : QuittingGame I) (θ : ℝ) : Continuous (fieldMap Q θ) := by
  apply continuous_snd.sub
  exact continuous_pi fun i => continuous_const.max
    (continuous_const.min (response_cont Q θ i))

lemma field_degree (Q : QuittingGame I) (θ : ℝ) (x : Space I) :
    finiteOpenDeg (finiteBigOpenBox I) (isBounded_finiteBigOpenBox I)
      (fun z => fieldMap Q θ (x, z)) = 1 := by
  let f := fun z i => clipRate (response Q θ (x, z) i)
  have hc : Continuous f := continuous_pi fun i => continuous_const.max
    (continuous_const.min ((response_cont Q θ i).comp (continuous_const.prodMk continuous_id)))
  exact finiteOpenDeg_displacement_bigBox hc (fun _ _ => clip_mem _)

variable {θ : ℝ} {x z : Space I}

lemma field_root (h : fieldMap Q θ (x, z) = 0) :
    (∀ i, z i = quitRate (rowOf z) i) ∧ Passes Q θ 0 x (rowOf z) := by
  have he (i) : z i = clipRate (z i + score Q θ x (rowOf z) i) :=
    congrFun (sub_eq_zero.mp h) i
  have hrate (i) : z i = quitRate (rowOf z) i := by
    have hm : z i ∈ Icc (0 : ℝ) 1 := (he i).symm ▸ clip_mem _
    rw [row_rate, clipRate, min_eq_right hm.2, max_eq_right hm.1]
  refine ⟨hrate, fun i => ?_⟩
  have hi := he i
  unfold clipRate at hi
  rw [← hrate i]
  constructor
  · intro hp
    have hh := le_max_iff.mp hi.le
    linarith [(le_min_iff.mp (hh.resolve_left hp.not_ge)).2]
  · intro hp
    have hh := min_le_iff.mp (max_le_iff.mp hi.ge).2
    linarith [hh.resolve_left hp.not_ge]

lemma mass_zero (Q : QuittingGame I) : mass Q 0 = 0 := by
  rw [mass, hazard_wait_mass]
  have h (i : I) : (rowOf 0 i).pmf false = 1 := by
    have h0 : quitRate (rowOf (0 : Space I)) i = 0 := by simp [row_rate, clipRate]
    linarith [rate_pair (rowOf 0) i]
  simp only [FinDist.productD, qJoint, h, Finset.prod_const_one, sub_self]

lemma advance_gap (Q : QuittingGame I) (p : QuitRow I) (i : I) {u : ℝ}
    (hu : |u| ≤ Q.toStochasticGame.payoffBound) :
    |advance Q p i u - u| ≤
      2 * Q.toStochasticGame.payoffBound * hazard Q.toStochasticGame none p := by
  have hr := abs_le.mp
    (abs_expectedExitReward_le_hazard_mul_payoffBound Q.toStochasticGame none p i)
  have hh := hazard_nonneg Q.toStochasticGame none p
  unfold advance
  apply abs_le.mpr
  constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hh,
    mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hh]

lemma score_gap (hx : x ∈ box Q) (ht : 0 < θ) (ht' : θ ≤ 1) (p : QuitRow I) (i : I) :
    |score Q θ x p i + (x i - soloValue Q i i)| ≤
      (4 * Q.toStochasticGame.payoffBound + 1) * hazard Q.toStochasticGame none p := by
  have hq := abs_le.mp (forced_gap Q p i i (x i))
  have hw := abs_le.mp (advance_gap Q (soloRow p i false) i (box_iff.mp hx i))
  have hm := mul_le_mul_of_nonneg_left (rival_le_hazard Q p i)
    Q.toStochasticGame.payoffBound_nonneg
  have hr := (mul_le_of_le_one_left (rate_mem p i).1 ht').trans (rate_le_hazard Q p i)
  unfold score
  unfold rivalRate at *
  apply abs_le.mpr
  constructor <;>
    linarith [mul_nonneg ht.le (rate_mem p i).1, hazard_nonneg Q.toStochasticGame none p]

end Uniform.Frontier.CardozoQuittingSPE2026

/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Uniform.Frontier.Cardozo.GeneralNPlayer

/-!
# Finite-tree prices and one-stage descent (Cardozo, Section 2)

We take the infimum over actual finite trees. This gives the same descent estimate
without having to attach a prefix to a limit tree. Payoffs need not be normalized.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991
namespace Uniform.Frontier.Cardozo

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Insert a fresh first row. After any surviving action forget that action. -/
def prependRow {s₀ : S} (x : MixedRow A s₀) (r : History A → MixedRow A s₀)
    (h : History A) : MixedRow A s₀ :=
  if h.isEmpty then x else r (postHistory 1 h)

/-- Restarting the suffix preserves survival, compliance and adaptive best responses. -/
theorem prependRow_suffix (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    (x : MixedRow A s₀) (r : History A → MixedRow A s₀) (d : ℕ)
    (h : History A) (hh : 1 ≤ h.length) :
    treeStayProb G s₀ (prependRow x r) d h = treeStayProb G s₀ r d (postHistory 1 h) ∧
    (∀ i, treePayoff G s₀ (prependRow x r) ℓ i d h =
      treePayoff G s₀ r ℓ i d (postHistory 1 h)) ∧
    ∀ i, treeBestResp G s₀ (prependRow x r) ℓ i d h =
      treeBestResp G s₀ r ℓ i d (postHistory 1 h) := by
  induction d generalizing h with
  | zero => simp [treePayoff, treeAbsPayoff, treeStayProb, treeBestResp]
  | succ d ih =>
    have hr : prependRow x r h = r (postHistory 1 h) := by
      cases h with
      | nil => simp at hh
      | cons => rfl
    have step (a : JointAction A s₀) := ih (⟨s₀, a⟩ :: h) (by simp)
    simp only [postHistory_cons_of_le _ hh] at step
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · rw [treeStayProb, treeStayProb, hr]
      exact FinDist.expect_congr _ fun a => by rw [(step a).1]
    · rw [treePayoff_succ, treePayoff_succ, hr]
      exact FinDist.expect_congr _ fun a => by rw [(step a).2.1 i]
    · rw [treeBestResp, treeBestResp, hr]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ => ?_
      exact FinDist.expect_congr _ fun b => by rw [(step b).2.2 i]

omit [DecidableEq S] [∀ s i, Nonempty (A s i)] in
theorem expect_stay_mul (G : Game A) (s₀ : S) (x : MixedRow A s₀) (u : ℝ) :
    (FinDist.productD x).expect (fun a => stayProb G s₀ a * u) =
      (1 - hazard G s₀ x) * u := by
  have he := FinDist.expect_congr (FinDist.productD x) (stayProb_add_exitProb G s₀)
  rw [FinDist.expect_add, FinDist.expect_const] at he
  simp_rw [mul_comm (stayProb G s₀ _) u]
  rw [FinDist.expect_mul_const, mul_comm,
    show 1 - hazard G s₀ x = _ from (eq_sub_of_add_eq he).symm]

theorem oneStepAux_linear (G : Game A) (s₀ : S) (x : MixedRow A s₀)
    (D : I → ℝ) (i : I) :
    oneStepAux G s₀ x D i =
      expectedExitReward G s₀ x i + (1 - hazard G s₀ x) * D i := by
  unfold oneStepAux
  have he (b : JointAction A s₀) : exitReward G s₀ i b - exitProb G s₀ b * D i =
      exitReward G s₀ i b + (-D i) * exitProb G s₀ b := by ring
  simp_rw [he]
  rw [FinDist.expect_add, FinDist.expect_mul_const]
  unfold expectedExitReward hazard
  ring

/-- The same suffix is used on each surviving branch, including off-path branches. -/
theorem prependRow_values (G : Game A) (s₀ : S) (ℓ : I → ℝ) (x : MixedRow A s₀)
    (r : History A → MixedRow A s₀) (d : ℕ) :
    treeStayProb G s₀ (prependRow x r) (d + 1) [] =
      (1 - hazard G s₀ x) * treeStayProb G s₀ r d [] ∧
    (∀ i, treePayoff G s₀ (prependRow x r) ℓ i (d + 1) [] =
      expectedExitReward G s₀ x i + (1 - hazard G s₀ x) * treePayoff G s₀ r ℓ i d []) ∧
    ∀ i, treeBestResp G s₀ (prependRow x r) ℓ i (d + 1) [] =
      oneStepResp G s₀ x i (treeBestResp G s₀ r ℓ i d []) := by
  have step (a : JointAction A s₀) := prependRow_suffix G s₀ ℓ x r d [⟨s₀, a⟩] le_rfl
  have hp (a : JointAction A s₀) : postHistory (A := A) 1 [⟨s₀, a⟩] = [] := rfl
  simp only [hp] at step
  have hx : prependRow x r [] = x := rfl
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [treeStayProb, hx, ← expect_stay_mul]
    exact FinDist.expect_congr _ fun a => by rw [(step a).1]
  · rw [treePayoff_succ, hx, ← expect_stay_mul]
    unfold expectedExitReward
    rw [← FinDist.expect_add]
    exact FinDist.expect_congr _ fun a => by rw [(step a).2.1 i]
  · rw [treeBestResp, hx, oneStepResp_eq_sup'_linear]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ => ?_
    unfold soloExitReward soloHazard expectedExitReward
    rw [← expect_stay_mul, ← FinDist.expect_add]
    exact FinDist.expect_congr _ fun b => by rw [(step b).2.2 i]

/-- Equilibrium in the one-stage game with continuation D. -/
def AuxNash (G : Game A) (s₀ : S) (x : MixedRow A s₀) (D : I → ℝ) : Prop :=
  ∀ i, oneStepResp G s₀ x i (D i) = oneStepAux G s₀ x D i

/-- Failure of the finite-tree test at tolerance 4h. -/
def TreeGap (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ) : Prop :=
  ∀ d r, treeStayProb G s₀ r d [] ≤ 4 * h →
    ∃ i, 4 * h < treeBestResp G s₀ r ℓ i d [] - treePayoff G s₀ r ℓ i d []

/-- Payoff mismatch and survival, before charging incentive violations. -/
def treeBase (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (d : ℕ)
    (r : History A → MixedRow A s₀) : ℝ :=
  treeStayProb G s₀ r d [] + ∑ i, |treePayoff G s₀ r ℓ i d [] - D i|

def treePenalty (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (h : ℝ) (d : ℕ)
    (r : History A → MixedRow A s₀) : ℝ :=
  ∑ i, max (treeBestResp G s₀ r ℓ i d [] - D i - h) 0

def treeCost (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (h W : ℝ) (d : ℕ)
    (r : History A → MixedRow A s₀) : ℝ :=
  treeBase G s₀ ℓ D d r + W * treePenalty G s₀ ℓ D h d r

/-- The set of finite-tree costs is nonempty even for an empty player set. -/
def treeCosts (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (h W : ℝ) : Set ℝ :=
  {c | ∃ d r, treeCost G s₀ ℓ D h W d r = c}

def treePrice (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (h W : ℝ) : ℝ :=
  sInf (treeCosts G s₀ ℓ D h W)

theorem treeCosts_nonempty (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (h W : ℝ) :
    (treeCosts G s₀ ℓ D h W).Nonempty :=
  ⟨_, 0, fun _ i => by classical exact FinDist.pure (Classical.arbitrary (A s₀ i)), rfl⟩

theorem treePrice_le_cost (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (h : ℝ)
    {W : ℝ} (hW : 0 ≤ W) (d : ℕ) (r : History A → MixedRow A s₀) :
    treePrice G s₀ ℓ D h W ≤ treeCost G s₀ ℓ D h W d r := by
  refine csInf_le ⟨0, ?_⟩ ⟨d, r, rfl⟩
  rintro _ ⟨k, y, rfl⟩
  exact add_nonneg (add_nonneg (treeStayProb_nonneg G s₀ y k [])
    (sum_nonneg fun _ _ => abs_nonneg _)) (mul_nonneg hW
      (sum_nonneg fun _ _ => le_max_right _ _))

variable {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ} {x : MixedRow A s₀}

/-- Any tree paying at most h in unweighted penalties has base cost at least 2h. -/
theorem TreeGap.base_lower (gap : TreeGap G s₀ ℓ h) (hh : 0 < h)
    (d : ℕ) (r : History A → MixedRow A s₀) (hp : treePenalty G s₀ ℓ D h d r ≤ h) :
    2 * h ≤ treeBase G s₀ ℓ D d r := by
  unfold treeBase
  have hsum := sum_nonneg (s := univ)
    (fun i _ => abs_nonneg (treePayoff G s₀ r ℓ i d [] - D i))
  by_cases hb : treeStayProb G s₀ r d [] ≤ 4 * h
  · obtain ⟨i, hi⟩ := gap d r hb
    have hpi : treeBestResp G s₀ r ℓ i d [] - D i - h ≤ h :=
      (le_max_left _ 0).trans ((single_le_sum (f := fun j =>
        max (treeBestResp G s₀ r ℓ j d [] - D j - h) 0)
        (fun _ _ => le_max_right _ _) (mem_univ i)).trans hp)
    have hbase := single_le_sum (fun j _ =>
      abs_nonneg (treePayoff G s₀ r ℓ j d [] - D j)) (mem_univ i)
    linarith [treeStayProb_nonneg G s₀ r d [],
      neg_le_abs (treePayoff G s₀ r ℓ i d [] - D i)]
  · linarith

theorem prependRow_base (G : Game A) (s₀ : S) (ℓ D : I → ℝ) (x : MixedRow A s₀)
    (d : ℕ) (r : History A → MixedRow A s₀) :
    treeBase G s₀ ℓ (oneStepAux G s₀ x D) (d + 1) (prependRow x r) =
      (1 - hazard G s₀ x) * treeBase G s₀ ℓ D d r := by
  obtain ⟨hb, hu, _⟩ := prependRow_values G s₀ ℓ x r d
  unfold treeBase
  rw [hb, mul_add, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hu, oneStepAux_linear, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (hazard_le_one G s₀ x))]

/-- At a Nash row, best responses can carry forward at most the old excess. -/
theorem AuxNash.penalty_le (hx : AuxNash G s₀ x D) (ℓ : I → ℝ) (hh : 0 < h)
    (d : ℕ) (r : History A → MixedRow A s₀) :
    treePenalty G s₀ ℓ (oneStepAux G s₀ x D) h (d + 1) (prependRow x r) ≤
      treePenalty G s₀ ℓ D h d r := by
  unfold treePenalty
  refine sum_le_sum fun i _ => ?_
  rw [(prependRow_values G s₀ ℓ x r d).2.2, ← hx i]
  let z := treeBestResp G s₀ r ℓ i d []
  refine max_le ?_ (le_max_right _ _)
  rcases le_total z (D i) with hz | hz
  · exact le_trans (by linarith [oneStepResp_mono G s₀ x i hz]) (le_max_right _ _)
  · have he := abs_oneStepResp_sub_le G s₀ x i z (D i)
    rw [abs_of_nonneg (sub_nonneg.mpr hz)] at he
    exact (sub_le_sub_right ((le_abs_self _).trans he) h).trans (le_max_left _ _)

/-- The continuation box uses a ceiling strictly above all terminal rewards. -/
def priceBox (G : Game A) (ℓ : I → ℝ) (h : ℝ) : Set (I → ℝ) :=
  Set.Icc (fun i => ℓ i - h / 2) (fun _ => G.payoffBound + 1)

theorem AuxNash.maps_box (hx : AuxNash G s₀ x D)
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hd : D ∈ priceBox G ℓ h) :
    oneStepAux G s₀ x D ∈ priceBox G ℓ h := by
  constructor
  · intro i
    have hfloor : ℓ i - h / 2 ≤ D i := hd.1 i
    rw [← hx i]
    have hlower := le_oneStepResp_of_hasLowerMinmax (hl i).2.2 x
    rcases le_total (ℓ i) (D i) with hle | hle
    · exact le_trans (by linarith) (oneStepResp_mono G s₀ x i hle)
    · have he := abs_oneStepResp_sub_le G s₀ x i (ℓ i) (D i)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at he
      linarith [(abs_le.mp he).2]
  · intro i
    have hceil : D i ≤ G.payoffBound + 1 := hd.2 i
    change oneStepAux G s₀ x D i ≤ G.payoffBound + 1
    rw [oneStepAux_linear]
    have hu := (abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ x i)).2
    nlinarith [hazard_nonneg G s₀ x, hazard_le_one G s₀ x]

/-- Cost of stopping immediately. -/
theorem treePrice_leaf (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hW : 0 ≤ W)
    (hd : D ∈ priceBox G ℓ h) :
    treePrice G s₀ ℓ D h W ≤ 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) := by
  classical
  let r : History A → MixedRow A s₀ := fun _ i => FinDist.pure (Classical.arbitrary (A s₀ i))
  refine (treePrice_le_cost G s₀ ℓ D h hW 0 r).trans ?_
  have hzero : treePenalty G s₀ ℓ D h 0 r = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [treeBestResp, max_eq_right]
    have hfloor : ℓ i - h / 2 ≤ D i := hd.1 i
    linarith
  rw [treeCost, hzero, mul_zero, add_zero, treeBase, treeStayProb]
  refine add_le_add le_rfl ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  have hfloor : ℓ i - h / 2 ≤ D i := hd.1 i
  have hceil : D i ≤ G.payoffBound + 1 := hd.2 i
  simp only [treePayoff, treeAbsPayoff, treeStayProb, one_mul, zero_add]
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hl i).1).1, G.payoffBound_nonneg])

/-- Equation (2) with a payoff-dependent penalty weight. Large-penalty trees are
dominated by the immediate leaf. The rest contract by at least 2h times the hazard. -/
theorem treePrice_descent (gap : TreeGap G s₀ ℓ h) (hl : HasLimitingMinmax G s₀ ℓ)
    (hh : 0 < h) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hd : D ∈ priceBox G ℓ h) (hx : AuxNash G s₀ x D) :
    treePrice G s₀ ℓ (oneStepAux G s₀ x D) h W + 2 * h * hazard G s₀ x ≤
      treePrice G s₀ ℓ D h W := by
  refine le_csInf (treeCosts_nonempty G s₀ ℓ D h W) ?_
  rintro _ ⟨d, r, rfl⟩
  rcases le_total (treePenalty G s₀ ℓ D h d r) h with hp | hp
  · have hc := treePrice_le_cost G s₀ ℓ (oneStepAux G s₀ x D) h hW (d + 1) (prependRow x r)
    rw [treeCost, prependRow_base] at hc
    rw [treeCost]
    linarith [mul_le_mul_of_nonneg_left (hx.penalty_le ℓ hh d r) hW,
      mul_le_mul_of_nonneg_left (gap.base_lower hh d r hp) (hazard_nonneg G s₀ x)]
  · have hb : 0 ≤ treeBase G s₀ ℓ D d r :=
      add_nonneg (treeStayProb_nonneg G s₀ r d []) (sum_nonneg fun _ _ => abs_nonneg _)
    rw [treeCost]
    linarith [treePrice_leaf hl hh hW (hx.maps_box hl hh hd), mul_le_mul_of_nonneg_left hp hW,
      mul_le_mul_of_nonneg_left (hazard_le_one G s₀ x) hh.le]


theorem treePrice_variation (G : Game A) (s₀ : S) (ℓ D E : I → ℝ) (h : ℝ)
    (hW : 0 ≤ W) :
    treePrice G s₀ ℓ D h W - (1 + W) * ∑ i, |E i - D i| ≤ treePrice G s₀ ℓ E h W := by
  refine le_csInf (treeCosts_nonempty G s₀ ℓ E h W) ?_
  rintro _ ⟨d, r, rfl⟩
  have hb : treeBase G s₀ ℓ D d r ≤ treeBase G s₀ ℓ E d r + ∑ i, |E i - D i| := by
    rw [treeBase, treeBase, add_assoc, ← sum_add_distrib]
    exact add_le_add le_rfl (sum_le_sum fun i _ => abs_sub_le _ _ _)
  have hp : treePenalty G s₀ ℓ D h d r ≤ treePenalty G s₀ ℓ E h d r + ∑ i, |E i - D i| := by
    unfold treePenalty
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
    linarith [le_max_left (treeBestResp G s₀ r ℓ i d [] - E i - h) 0, le_abs_self (E i - D i)]
  have hc := treePrice_le_cost G s₀ ℓ D h hW d r
  unfold treeCost at hc ⊢
  linarith [mul_le_mul_of_nonneg_left hp hW]

theorem continuous_treePrice (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (hW : 0 ≤ W) : Continuous fun D => treePrice G s₀ ℓ D h W := by
  rw [continuous_iff_continuousAt]
  intro D
  let e : (I → ℝ) → ℝ := fun E => (1 + W) * ∑ i, |E i - D i|
  have hc : Continuous e := by
    unfold e
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).abs)
  have he : e D = 0 := by simp [e]
  have ht : Filter.Tendsto e (nhds D) (nhds 0) := he ▸ hc.continuousAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun E => treePrice G s₀ ℓ D h W - e E)
    (h := fun E => treePrice G s₀ ℓ D h W + e E) ?_ ?_ ?_ ?_
  · simpa using ht.const_sub (treePrice G s₀ ℓ D h W)
  · simpa using ht.const_add (treePrice G s₀ ℓ D h W)
  · exact fun E => treePrice_variation G s₀ ℓ D E h hW
  · intro E
    have hv := treePrice_variation G s₀ ℓ E D h hW
    simp_rw [abs_sub_comm (D _) (E _)] at hv
    exact sub_le_iff_le_add.mp hv

/-- A minimum on the continuation box, together with the descent estimate on the
whole box. The last field also bounds solo receipts at every equilibrium at D. -/
structure PriceMinimum (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h W : ℝ) (D : I → ℝ) : Prop where
  weight : 0 ≤ W
  large : 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) ≤ W * h
  continuous : Continuous fun E => treePrice G s₀ ℓ E h W
  mem : D ∈ priceBox G ℓ h
  min : ∀ E ∈ priceBox G ℓ h, treePrice G s₀ ℓ D h W ≤ treePrice G s₀ ℓ E h W
  descent : ∀ E ∈ priceBox G ℓ h, ∀ y, AuxNash G s₀ y E →
    treePrice G s₀ ℓ (oneStepAux G s₀ y E) h W + 2 * h * hazard G s₀ y ≤
      treePrice G s₀ ℓ E h W
  safe : ∀ y, AuxNash G s₀ y D →
    IsSafeProduct G s₀ y ∧ ∀ i, bestSoloReceiptLe G s₀ y i (D i)

/-- No auxiliary Nash equilibrium at a global minimum can have positive hazard. -/
theorem TreeGap.exists_priceMinimum (gap : TreeGap G s₀ ℓ h)
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) :
    ∃ W D, PriceMinimum G s₀ ℓ h W D := by
  let W := 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) / h
  have hB := G.payoffBound_nonneg
  have hW : 0 ≤ W := by unfold W; positivity
  have hw4 : 4 * (1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h) ≤ W * h := by
    unfold W
    rw [div_mul_cancel₀ _ hh.ne']
  have hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h := by
    have : 0 ≤ 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) + 2 * h := by positivity
    linarith
  have hc := continuous_treePrice G s₀ ℓ h hW
  have hne : (priceBox G ℓ h).Nonempty := by
    refine ⟨ℓ, fun i => ?_, fun i => ?_⟩
    · change ℓ i - h / 2 ≤ ℓ i
      linarith
    · change ℓ i ≤ G.payoffBound + 1
      linarith [(abs_le.mp (hl i).1).2]
  have hk : IsCompact (priceBox G ℓ h) := isCompact_Icc
  obtain ⟨D, hd, hm⟩ := hk.exists_isMinOn hne hc.continuousOn
  refine ⟨W, D, hW, hw4, hc, hd, fun _ he => hm he,
    fun _ he _ hy => treePrice_descent gap hl hh hW hw he hy, fun y hy => ?_⟩
  have hdec := treePrice_descent gap hl hh hW hw hd hy
  have hmin : treePrice G s₀ ℓ D h W ≤ treePrice G s₀ ℓ (oneStepAux G s₀ y D) h W :=
    hm (hy.maps_box hl hh hd)
  have hz : hazard G s₀ y = 0 := by
    apply le_antisymm _ (hazard_nonneg G s₀ y)
    by_contra! hp
    linarith [mul_pos hh hp]
  refine ⟨hz, fun i a _ => ?_⟩
  have hr := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ y i
  rw [hz, zero_mul, abs_nonpos_iff] at hr
  have ha : D i + soloScore G s₀ y i a (D i) ≤ oneStepResp G s₀ y i (D i) :=
    Finset.le_sup' (f := fun b => D i + soloScore G s₀ y i b (D i)) (mem_univ a)
  rw [hy, oneStepAux_linear, hr, hz] at ha
  linarith

/-- A positive finite-tree error supplies the price minimum at every small scale. -/
theorem priceMinimum_of_not_vanishing (hl : HasLimitingMinmax G s₀ ℓ)
    (hp : ¬ HasVanishingTreeError G s₀ ℓ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      TreeGap G s₀ ℓ h ∧ ∃ W D, PriceMinimum G s₀ ℓ h W D := by
  unfold HasVanishingTreeError at hp
  push Not at hp
  obtain ⟨ε, he, hfail⟩ := hp
  refine ⟨ε / 4, by positivity, fun h hh hlt => ?_⟩
  have gap : TreeGap G s₀ ℓ h := by
    intro d r hb
    obtain ⟨i, hi⟩ := hfail d r (by linarith)
    exact ⟨i, by linarith⟩
  exact ⟨gap, gap.exists_priceMinimum hl hh⟩


/-- At a binding floor, a player outside a risky pair who loses on that pair must
be a controller. Only the input bound on solo receipts is used, so the result
also applies away from a price minimum. -/
def FirstFloor (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ) : Prop :=
  ∀ E ∈ priceBox G ℓ h, ∀ y, IsSafeProduct G s₀ y →
    (∀ l, bestSoloReceiptLe G s₀ y l (E l)) →
    ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → E k = ℓ k - h / 2 →
    ∀ (a : A s₀ i) (b : A s₀ j), soloHazard G s₀ y i a = 0 →
    soloHazard G s₀ y j b = 0 →
    let pair := soloRow (soloRow y i a) j b
    0 < hazard G s₀ pair →
    expectedExitReward G s₀ pair k < hazard G s₀ pair * E k →
    IsController G s₀ y k

theorem firstFloor_of_minmax (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) :
    FirstFloor G s₀ ℓ h := by
  intro E _ y hy hv i j k hij hik hjk hk a b ha hb pair hp harm
  have hlt : E k < ℓ k := by linarith
  exact (two_controllers_harm_third_at_floor hy hij hik hjk a b ha hb hp hlt
    (hl k).2.2 (hv k) harm).2.2

/-- A sufficient condition involving only auxiliary stage games. If the box admits
a positive-hazard equilibrium at every input for all small h, the finite-tree
error must vanish. No lower bound on the hazards across inputs is required. -/
theorem vanishingTreeError_of_positive_aux (hl : HasLimitingMinmax G s₀ ℓ)
    {η : ℝ} (hη : 0 < η)
    (hn : ∀ t : ℝ, 0 < t → t < η → ∀ E ∈ priceBox G ℓ t,
      ∃ y, AuxNash G s₀ y E ∧ 0 < hazard G s₀ y) :
    HasVanishingTreeError G s₀ ℓ := by
  by_contra hp
  obtain ⟨δ, hd, hmin⟩ := priceMinimum_of_not_vanishing hl hp
  let t := min δ η / 2
  have ht : 0 < t := half_pos (lt_min hd hη)
  have hlt : t < min δ η := half_lt_self (lt_min hd hη)
  obtain ⟨_, _, _, hm⟩ := hmin t ht (lt_of_lt_of_le hlt (min_le_left _ _))
  obtain ⟨y, hy, hq⟩ := hn t ht (lt_of_lt_of_le hlt (min_le_right _ _)) _ hm.mem
  exact hq.ne' (hm.safe y hy).1

end Uniform.Frontier.Cardozo

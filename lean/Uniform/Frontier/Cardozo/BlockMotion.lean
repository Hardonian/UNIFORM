/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.SafeLabels
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-depth tree branching, minimal neighbor motions, and wall regularity (Cardozo, Section 3)

Implements:
1. One-stage action-conditioned tree branching (`branchRow`), fixed-point safe padding (`safeLeaf`,
   `padTree`), and `TreeGap` base lower bounds at scale `2 * h`.
2. Finite-list Kolmogorov `L^2` maximal inequality (`listExceedProb_le`) by direct structural
   induction on `List`.
3. Minimal absorbing neighbors (`IsMinimalNeighbor`, `replaceSub`, `mixSub`) with exact multilinear
   subset expansion (`expect_mixSub_eq_powerset_sum`).
4. Cardozo Lemma 2 (`lemma_motion_descent`, `lemma_motion_regular`) for the fixed-depth `treePrice`
   infimum, Cardozo Lemma 3 (`lemma_limit_regular`), and Section 3.2 / Section 5 wall regularity
   and uniform wall price decrease (`wall_descent_and_uniform_decrease`).
-/

@[expose] public noncomputable section

open Finset Filter Uniform.MathEconLib991

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Finite-List Kolmogorov `L^2` Maximal Inequality -/

section ListMaximal

variable {B : Type*} [Fintype B]

/-- Probability under a list of independent finite distributions `(p_t, X_t)` that some nonempty
prefix sum starting from `c` strictly exceeds `γ`. -/
def listExceedProb (γ : ℝ) : List (FinDist B × (B → ℝ)) → ℝ → ℝ
  | [], _ => 0
  | (p, X) :: rest, c =>
    p.expect fun a => if γ < c + X a then 1 else listExceedProb γ rest (c + X a)

/-- Expected square of the final sum `c + ∑ X_t` along a list of independent variables. -/
def listFinalSq : List (FinDist B × (B → ℝ)) → ℝ → ℝ
  | [], c => c ^ 2
  | (p, X) :: rest, c => p.expect fun a => listFinalSq rest (c + X a)

/-- Sum of second moments `∑ E[X_t^2]` along the list. -/
def listVarSum : List (FinDist B × (B → ℝ)) → ℝ
  | [] => 0
  | (p, X) :: rest => p.expect (fun a => (X a) ^ 2) + listVarSum rest

lemma listVarSum_nonneg : ∀ L : List (FinDist B × (B → ℝ)), 0 ≤ listVarSum L
  | [] => le_rfl
  | (p, X) :: rest =>
    add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg (X a)))
      (listVarSum_nonneg rest)

lemma finDist_expect_sum {α ι : Type*} [Fintype α] (d : FinDist α) (s : Finset ι)
    (f : ι → α → ℝ) :
    d.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, d.expect (f i) := by
  unfold FinDist.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma finDist_expect_sub {α : Type*} [Fintype α] (d : FinDist α) (f g : α → ℝ) :
    d.expect (fun a => f a - g a) = d.expect f - d.expect g := by
  unfold FinDist.expect
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib _ _

lemma listExceedProb_nonneg (γ : ℝ) :
    ∀ (L : List (FinDist B × (B → ℝ))) (c : ℝ), 0 ≤ listExceedProb γ L c
  | [], _ => le_rfl
  | (p, X) :: rest, c => by
    unfold listExceedProb
    refine Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) ?_
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact listExceedProb_nonneg γ rest (c + X a)

lemma listExceedProb_le_one (γ : ℝ) :
    ∀ (L : List (FinDist B × (B → ℝ))) (c : ℝ), listExceedProb γ L c ≤ 1
  | [], _ => zero_le_one
  | (p, X) :: rest, c => by
    unfold listExceedProb
    refine p.expect_le_const fun a => ?_
    split_ifs
    · exact le_rfl
    · exact listExceedProb_le_one γ rest (c + X a)

lemma listFinalSq_eq :
    ∀ (L : List (FinDist B × (B → ℝ))),
      (∀ e ∈ L, e.1.expect e.2 = 0) →
      ∀ c : ℝ, listFinalSq L c = c ^ 2 + listVarSum L
  | [], _, c => by simp [listFinalSq, listVarSum]
  | (p, X) :: rest, hzero, c => by
    have h0 : p.expect X = 0 := hzero (p, X) List.mem_cons_self
    have hrest : ∀ e ∈ rest, e.1.expect e.2 = 0 :=
      fun e he => hzero e (List.mem_cons_of_mem _ he)
    simp only [listFinalSq, listVarSum]
    have hcongr : p.expect (fun a => listFinalSq rest (c + X a)) =
        p.expect (fun a => (c ^ 2 + listVarSum rest) + ((2 * c) * X a + (X a) ^ 2)) :=
      p.expect_congr fun a => by rw [listFinalSq_eq rest hrest (c + X a)]; ring
    rw [hcongr, FinDist.expect_add, FinDist.expect_const, FinDist.expect_add,
      FinDist.expect_mul_const, h0, mul_zero, zero_add]
    ring

lemma mul_listExceedProb_le {γ : ℝ} (hγ : 0 < γ) :
    ∀ (L : List (FinDist B × (B → ℝ))),
      (∀ e ∈ L, e.1.expect e.2 = 0) →
      ∀ c : ℝ, γ ^ 2 * listExceedProb γ L c ≤ listFinalSq L c
  | [], _, c => by simp [listExceedProb, listFinalSq, sq_nonneg c]
  | (p, X) :: rest, hzero, c => by
    have hrest : ∀ e ∈ rest, e.1.expect e.2 = 0 :=
      fun e he => hzero e (List.mem_cons_of_mem _ he)
    unfold listExceedProb listFinalSq
    rw [← FinDist.expect_mul_const]
    refine p.expect_mono fun a => ?_
    split_ifs with hgt
    · rw [mul_one, listFinalSq_eq rest hrest (c + X a)]
      have hsq : γ ^ 2 ≤ (c + X a) ^ 2 := by nlinarith
      linarith [listVarSum_nonneg rest]
    · exact mul_listExceedProb_le hγ rest hrest (c + X a)

/-- **Kolmogorov's `L^2` Maximal Inequality on Finite Lists:**
For zero-mean independent finite increments `(p_t, X_t)` and `γ > 0`, the probability that any
prefix sum exceeds `γ` is at most `(∑ E[X_t^2]) / γ^2`. -/
theorem listExceedProb_zero_le {γ : ℝ} (hγ : 0 < γ)
    (L : List (FinDist B × (B → ℝ))) (hzero : ∀ e ∈ L, e.1.expect e.2 = 0) :
    listExceedProb γ L 0 ≤ listVarSum L / γ ^ 2 := by
  have h1 := mul_listExceedProb_le hγ L hzero 0
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [listFinalSq_eq L hzero 0, h0, zero_add] at h1
  rw [le_div_iff₀ (sq_pos_of_pos hγ)]
  linarith

end ListMaximal

/-! ## 2. One-Stage Tree Branching, Safe Leaf, and Fixed-Depth Padding -/

section TreeBranching

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Marginal expectation of a single player's coordinate under `FinDist.productD`. -/
lemma expect_productD_coord {s₀ : S} (z : MixedRow A s₀) (i : I) (g : A s₀ i → ℝ) :
    (FinDist.productD z).expect (fun b => g (b i)) = (z i).expect g := by
  classical
  have h := FinDist.expect_productD_update z i (z i) (fun b => g (b i))
  rw [Function.update_eq_self] at h
  rw [h]
  refine (z i).expect_congr fun a => ?_
  have hc : (FinDist.productD (Function.update z i (FinDist.pure a))).expect (fun b => g (b i)) =
      (FinDist.productD (Function.update z i (FinDist.pure a))).expect (fun _ => g a) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    by_cases hba : b i = a
    · rw [hba]
    · have h0 : (FinDist.productD (Function.update z i (FinDist.pure a))).pmf b = 0 := by
        unfold FinDist.productD; dsimp only
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [Function.update_self, FinDist.pure, Ne.symm hba])
      rw [h0, zero_mul, zero_mul]
  rw [hc, FinDist.expect_const]

/-- Branch on the first stage's joint action `a₀`, passing the remaining suffix history to
`next a₀`. -/
def branchRow {s₀ : S} (x : MixedRow A s₀)
    (next : JointAction A s₀ → History A → MixedRow A s₀)
    (h : History A) : MixedRow A s₀ :=
  match h.reverse with
  | [] => x
  | ⟨s, a₀⟩ :: rest =>
    if hs : s = s₀ then next (hs ▸ a₀) rest.reverse
    else next (defaultJointAction s₀) rest.reverse

@[simp]
lemma branchRow_nil {s₀ : S} (x : MixedRow A s₀)
    (next : JointAction A s₀ → History A → MixedRow A s₀) :
    branchRow x next [] = x := rfl

lemma branchRow_append_singleton {s₀ : S} (x : MixedRow A s₀)
    (next : JointAction A s₀ → History A → MixedRow A s₀)
    (a₀ : JointAction A s₀) (h' : History A) :
    branchRow x next (h' ++ [⟨s₀, a₀⟩]) = next a₀ h' := by
  unfold branchRow
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [↓reduceDIte, List.reverse_reverse]

theorem branchRow_suffix (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    (x : MixedRow A s₀) (next : JointAction A s₀ → History A → MixedRow A s₀)
    (a₀ : JointAction A s₀) :
    ∀ (d : ℕ) (h' : History A),
      treeStayProb G s₀ (branchRow x next) d (h' ++ [⟨s₀, a₀⟩]) =
        treeStayProb G s₀ (next a₀) d h' ∧
      (∀ i, treePayoff G s₀ (branchRow x next) ℓ i d (h' ++ [⟨s₀, a₀⟩]) =
        treePayoff G s₀ (next a₀) ℓ i d h') ∧
      (∀ i, treeBestResp G s₀ (branchRow x next) ℓ i d (h' ++ [⟨s₀, a₀⟩]) =
        treeBestResp G s₀ (next a₀) ℓ i d h')
  | 0, _ => by simp [treeStayProb, treePayoff, treeAbsPayoff, treeBestResp]
  | d + 1, h' => by
    have hr := branchRow_append_singleton x next a₀ h'
    have step (b : JointAction A s₀) :=
      branchRow_suffix G s₀ ℓ x next a₀ d (⟨s₀, b⟩ :: h')
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · rw [treeStayProb, treeStayProb, hr]
      exact FinDist.expect_congr _ fun b => by
        rw [← List.cons_append]
        rw [(step b).1]
    · rw [treePayoff_succ, treePayoff_succ, hr]
      exact FinDist.expect_congr _ fun b => by
        rw [← List.cons_append]
        rw [(step b).2.1 i]
    · rw [treeBestResp, treeBestResp, hr]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ => ?_
      exact FinDist.expect_congr _ fun b => by
        rw [← List.cons_append]
        rw [(step b).2.2 i]

/-- Exact one-step dynamic-programming equations for `branchRow` at depth `d + 1` from `[]`. -/
theorem branchRow_values (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    (x : MixedRow A s₀) (next : JointAction A s₀ → History A → MixedRow A s₀) (d : ℕ) :
    treeStayProb G s₀ (branchRow x next) (d + 1) [] =
      (FinDist.productD x).expect (fun a₀ =>
        stayProb G s₀ a₀ * treeStayProb G s₀ (next a₀) d []) ∧
    (∀ i, treePayoff G s₀ (branchRow x next) ℓ i (d + 1) [] =
      (FinDist.productD x).expect (fun a₀ =>
        exitReward G s₀ i a₀ + stayProb G s₀ a₀ * treePayoff G s₀ (next a₀) ℓ i d [])) ∧
    (∀ i, treeBestResp G s₀ (branchRow x next) ℓ i (d + 1) [] =
      Finset.univ.sup' Finset.univ_nonempty fun a : A s₀ i =>
        (FinDist.productD (soloRow x i a)).expect fun b =>
          exitReward G s₀ i b + stayProb G s₀ b * treeBestResp G s₀ (next b) ℓ i d []) := by
  have step (a₀ : JointAction A s₀) := branchRow_suffix G s₀ ℓ x next a₀ d []
  simp only [List.nil_append] at step
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [treeStayProb, branchRow_nil]
    exact FinDist.expect_congr _ fun a₀ => by rw [(step a₀).1]
  · rw [treePayoff_succ, branchRow_nil]
    exact FinDist.expect_congr _ fun a₀ => by rw [(step a₀).2.1 i]
  · rw [treeBestResp, branchRow_nil]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ => ?_
    exact FinDist.expect_congr _ fun b => by rw [(step b).2.2 i]

lemma soloExpect_exit_add_stay_mul (G : Game A) (s₀ : S) (x : MixedRow A s₀)
    (i : I) (a : A s₀ i) (u : ℝ) :
    (FinDist.productD (soloRow x i a)).expect
        (fun b => exitReward G s₀ i b + stayProb G s₀ b * u) =
      u + soloScore G s₀ x i a u := by
  rw [FinDist.expect_add, expect_stay_mul, soloScore_eq_sub]
  unfold soloExitReward expectedExitReward soloHazard
  ring

lemma add_soloScore_mono (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    s₁ + soloScore G s₀ x i a s₁ ≤ s₂ + soloScore G s₀ x i a s₂ := by
  rw [soloScore_eq_sub, soloScore_eq_sub]
  have h1 : 0 ≤ 1 - soloHazard G s₀ x i a := by linarith [soloHazard_le_one G s₀ x i a]
  nlinarith

/-- At a safe product `x` with `bestSoloReceiptLe G s₀ x i z`, every `s ≥ z` satisfies
`s + soloScore G s₀ x i a s ≤ s` for all `a`, hence `oneStepResp G s₀ x i s ≤ s`. -/
lemma add_soloScore_le_of_safe_of_ge {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (_hx : IsSafeProduct G s₀ x) {i : I} {z s : ℝ}
    (hv : bestSoloReceiptLe G s₀ x i z) (hzs : z ≤ s) (a : A s₀ i) :
    s + soloScore G s₀ x i a s ≤ s := by
  rcases (soloHazard_nonneg G s₀ x i a).eq_or_lt with h0 | hpos
  · have hrew := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x i a) i
    change |soloExitReward G s₀ x i a| ≤ soloHazard G s₀ x i a * G.payoffBound at hrew
    rw [← h0, zero_mul, abs_nonpos_iff] at hrew
    rw [soloScore_eq_sub, hrew, ← h0]
    ring_nf
    exact le_rfl
  · have h1 := soloScore_anti_z G s₀ x i a hzs
    have h2 := hv a hpos
    linarith

lemma oneStepResp_le_of_safe_of_ge {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (hx : IsSafeProduct G s₀ x) {i : I} {z s : ℝ}
    (hv : bestSoloReceiptLe G s₀ x i z) (hzs : z ≤ s) :
    oneStepResp G s₀ x i s ≤ s :=
  Finset.sup'_le _ _ fun a _ => add_soloScore_le_of_safe_of_ge hx hv hzs a

lemma oneStepResp_le_max_of_safe {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (hx : IsSafeProduct G s₀ x) {i : I} {z : ℝ}
    (hv : bestSoloReceiptLe G s₀ x i z) (s : ℝ) :
    oneStepResp G s₀ x i s ≤ max s z :=
  (oneStepResp_mono G s₀ x i (le_max_left s z)).trans
    (oneStepResp_le_of_safe_of_ge hx hv (le_max_right s z))

/-- Stationary safe padding tree used as an early-stopping leaf at arbitrary remaining depth. -/
def safeLeaf {s₀ : S} (x : MixedRow A s₀) : History A → MixedRow A s₀ :=
  fun _ => x

lemma safeLeaf_eq_prependRow {s₀ : S} (x : MixedRow A s₀) :
    prependRow x (safeLeaf x) = safeLeaf x := by
  funext h
  unfold prependRow safeLeaf
  split_ifs <;> rfl

theorem safeLeaf_values {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (hx : IsSafeProduct G s₀ x) (ℓ : I → ℝ) :
    ∀ k : ℕ,
      treeStayProb G s₀ (safeLeaf x) k [] = 1 ∧
      ∀ i : I, treePayoff G s₀ (safeLeaf x) ℓ i k [] = ℓ i
  | 0 => ⟨rfl, fun _ => by simp [treePayoff, treeAbsPayoff, treeStayProb]⟩
  | k + 1 => by
    obtain ⟨hs, hp⟩ := safeLeaf_values hx ℓ k
    have hval := prependRow_values G s₀ ℓ x (safeLeaf x) k
    rw [safeLeaf_eq_prependRow] at hval
    refine ⟨?_, fun i => ?_⟩
    · rw [hval.1, hx, hs]; ring
    · rw [hval.2.1 i, expectedExitReward_eq_zero_of_isSafeProduct hx i, hx, hp i]; ring

theorem safeLeaf_bestResp_ge {G : Game A} {s₀ : S} (x : MixedRow A s₀)
    {ℓ : I → ℝ} {i : I} (hl : HasLowerMinmax G s₀ i (ℓ i)) :
    ∀ k : ℕ, ℓ i ≤ treeBestResp G s₀ (safeLeaf x) ℓ i k []
  | 0 => le_rfl
  | k + 1 => by
    have hval := (prependRow_values G s₀ ℓ x (safeLeaf x) k).2.2 i
    rw [safeLeaf_eq_prependRow] at hval
    rw [hval]
    exact (le_oneStepResp_of_hasLowerMinmax hl x).trans
      (oneStepResp_mono G s₀ x i (safeLeaf_bestResp_ge x hl k))

theorem safeLeaf_bestResp_le {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (hx : IsSafeProduct G s₀ x) (ℓ E : I → ℝ) {i : I}
    (hv : bestSoloReceiptLe G s₀ x i (E i)) :
    ∀ k : ℕ, treeBestResp G s₀ (safeLeaf x) ℓ i k [] ≤ max (ℓ i) (E i)
  | 0 => le_max_left _ _
  | k + 1 => by
    have hval := (prependRow_values G s₀ ℓ x (safeLeaf x) k).2.2 i
    rw [safeLeaf_eq_prependRow] at hval
    rw [hval]
    exact (oneStepResp_mono G s₀ x i (safeLeaf_bestResp_le hx ℓ E hv k)).trans
      (oneStepResp_le_of_safe_of_ge hx hv (le_max_right _ _))

/-- Pad any finite tree `r` by prepending `p` safe stages of `x`. -/
def padTree {s₀ : S} (x : MixedRow A s₀) :
    ℕ → (History A → MixedRow A s₀) → (History A → MixedRow A s₀)
  | 0, r => r
  | p + 1, r => prependRow x (padTree x p r)

theorem padTree_values {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (hx : IsSafeProduct G s₀ x) (ℓ E : I → ℝ)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (E i))
    (d : ℕ) (r : History A → MixedRow A s₀) :
    ∀ p : ℕ,
      treeStayProb G s₀ (padTree x p r) (p + d) [] = treeStayProb G s₀ r d [] ∧
      (∀ i, treePayoff G s₀ (padTree x p r) ℓ i (p + d) [] = treePayoff G s₀ r ℓ i d []) ∧
      (∀ i, treeBestResp G s₀ (padTree x p r) ℓ i (p + d) [] ≤
        max (treeBestResp G s₀ r ℓ i d []) (E i))
  | 0 => by simp [padTree]
  | p + 1 => by
    obtain ⟨hs, hp, hb⟩ := padTree_values hx ℓ E hv d r p
    have hstep : p + 1 + d = (p + d) + 1 := by omega
    rw [hstep]
    have hval := prependRow_values G s₀ ℓ x (padTree x p r) (p + d)
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · dsimp only [padTree]
      rw [hval.1, hx, hs]; ring
    · dsimp only [padTree]
      rw [hval.2.1 i, expectedExitReward_eq_zero_of_isSafeProduct hx i, hx, hp i]; ring
    · dsimp only [padTree]
      rw [hval.2.2 i]
      exact (oneStepResp_mono G s₀ x i (hb i)).trans
        (oneStepResp_le_of_safe_of_ge hx (hv i) (le_max_right _ _))

/-- Base cost lower bound at scale `h` from `TreeGap G s₀ ℓ (2 * h)`. -/
theorem TreeGap.base_lower_two_h {G : Game A} {s₀ : S} {ℓ z : I → ℝ} {h : ℝ}
    (gap : TreeGap G s₀ ℓ (2 * h)) (hh : 0 < h)
    (d : ℕ) (r : History A → MixedRow A s₀)
    (hp : treePenalty G s₀ ℓ z h d r ≤ 2 * h) :
    4 * h ≤ treeBase G s₀ ℓ z d r := by
  unfold treeBase
  have hsum := sum_nonneg (s := univ)
    (fun i _ => abs_nonneg (treePayoff G s₀ r ℓ i d [] - z i))
  by_cases hb : treeStayProb G s₀ r d [] ≤ 4 * (2 * h)
  · obtain ⟨i, hi⟩ := gap d r hb
    have hpi : treeBestResp G s₀ r ℓ i d [] - z i - h ≤ 2 * h :=
      (le_max_left _ 0).trans ((single_le_sum (f := fun j =>
        max (treeBestResp G s₀ r ℓ j d [] - z j - h) 0)
        (fun _ _ => le_max_right _ _) (mem_univ i)).trans hp)
    have hbase := single_le_sum (fun j _ =>
      abs_nonneg (treePayoff G s₀ r ℓ j d [] - z j)) (mem_univ i)
    linarith [treeStayProb_nonneg G s₀ r d [],
      neg_le_abs (treePayoff G s₀ r ℓ i d [] - z i)]
  · linarith

end TreeBranching

/-! ## 3. Minimal Absorbing Neighbors & Multilinear Subset Expansion -/

section MinimalNeighbors

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Replace a subset `J : Finset I` of players in `x` by pure actions from `c`. -/
def replaceSub {s₀ : S} (x : MixedRow A s₀) (J : Finset I) (c : JointAction A s₀) :
    MixedRow A s₀ :=
  fun i => if i ∈ J then (by classical exact FinDist.pure (c i)) else x i

@[simp]
lemma replaceSub_empty {s₀ : S} (x : MixedRow A s₀) (c : JointAction A s₀) :
    replaceSub x ∅ c = x := by
  funext i; simp [replaceSub]

lemma replaceSub_singleton {s₀ : S} (x : MixedRow A s₀) (j : I) (c : JointAction A s₀) :
    replaceSub x {j} c = soloRow x j (c j) := by
  funext i
  unfold replaceSub soloRow
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

lemma replaceSub_insert {s₀ : S} (x : MixedRow A s₀) (J : Finset I) (j : I)
    (c : JointAction A s₀) :
    replaceSub (soloRow x j (c j)) J c = replaceSub x (insert j J) c := by
  funext i
  unfold replaceSub soloRow
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Independent mixture replacing each `i ∈ J` by `(1 - s) x_i + s δ_{c_i}`. -/
def mixSub {s₀ : S} (x : MixedRow A s₀) (J : Finset I) (c : JointAction A s₀)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : MixedRow A s₀ :=
  fun i => if i ∈ J then (rareSwitch x i (c i) s hs) i else x i

lemma mixSub_insert {s₀ : S} (x : MixedRow A s₀) {J : Finset I} {j : I} (hj : j ∉ J)
    (c : JointAction A s₀) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    mixSub x (insert j J) c s hs =
      rareSwitch (mixSub x J c s hs) j (c j) s hs := by
  funext i
  unfold mixSub rareSwitch
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · simp [hij]

lemma soloRow_mixSub_of_notMem {s₀ : S} (x : MixedRow A s₀) {J : Finset I} {i : I}
    (hi : i ∉ J) (a : A s₀ i) (c : JointAction A s₀) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    soloRow (mixSub x J c s hs) i a = mixSub (soloRow x i a) J c s hs := by
  funext j
  unfold soloRow mixSub rareSwitch
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]

lemma soloRow_mixSub_erase {s₀ : S} (x : MixedRow A s₀) (J : Finset I) (i : I)
    (a : A s₀ i) (c : JointAction A s₀) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    soloRow (mixSub x J c s hs) i a = mixSub (soloRow x i a) (J.erase i) c s hs := by
  funext j
  unfold soloRow mixSub rareSwitch
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- **Exact Multilinear Subset Expansion of `mixSub`:**
Expanding `(1 - s) x_i + s δ_{c_i}` across `i ∈ J` decomposes the product expectation into a
binomial sum over all subsets `T ⊆ J`. -/
theorem expect_mixSub_eq_powerset_sum {s₀ : S} (J : Finset I)
    (x : MixedRow A s₀) (c : JointAction A s₀)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (f : JointAction A s₀ → ℝ) :
    (FinDist.productD (mixSub x J c s hs)).expect f =
      ∑ T ∈ J.powerset,
        (1 - s) ^ (J.card - T.card) * s ^ T.card *
          (FinDist.productD (replaceSub x T c)).expect f := by
  induction J using Finset.induction_on generalizing x with
  | empty =>
    have h0 : mixSub x ∅ c s hs = x := by funext i; simp [mixSub]
    simp [h0]
  | insert j J₀ hj ih =>
    rw [mixSub_insert x hj c s hs, expect_rareSwitch, ih x,
      soloRow_mixSub_of_notMem x hj (c j) c s hs, ih (soloRow x j (c j))]
    have hdisj : Disjoint J₀.powerset (J₀.powerset.image (insert j)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
      exact hj (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self j T'))
    rw [Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (fun T₁ hT₁ T₂ hT₂ h => by
        ext k
        by_cases hkj : k = j
        · subst hkj
          have h1 : k ∉ T₁ := fun hm => hj (Finset.mem_powerset.mp hT₁ hm)
          have h2 : k ∉ T₂ := fun hm => hj (Finset.mem_powerset.mp hT₂ hm)
          simp [h1, h2]
        · have := Finset.ext_iff.mp h k
          simpa [hkj] using this)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hsub : T ⊆ J₀ := Finset.mem_powerset.mp hT
      have hcard : (insert j J₀).card - T.card = (J₀.card - T.card) + 1 := by
        rw [Finset.card_insert_of_notMem hj]
        have hle := Finset.card_le_card hsub
        omega
      rw [hcard, pow_succ]
      ring
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hsub : T ⊆ J₀ := Finset.mem_powerset.mp hT
      have hjT : j ∉ T := fun hm => hj (hsub hm)
      rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hjT,
        Nat.add_sub_add_right, pow_succ, replaceSub_insert]
      ring

/-- Cardozo Section 3.1 minimal absorbing neighbor `(J, c)` at a safe product `x`. -/
structure IsMinimalNeighbor (G : Game A) (s₀ : S) (x : MixedRow A s₀)
    (J : Finset I) (c : JointAction A s₀) : Prop where
  nonempty : J.Nonempty
  pos_hazard : 0 < hazard G s₀ (replaceSub x J c)
  minimal : ∀ T : Finset I, T ⊂ J → hazard G s₀ (replaceSub x T c) = 0

/-- Conditional absorbing receipt `R^J` of a minimal neighbor `(J, c)` at `x`. -/
def neighborReceipt (G : Game A) (s₀ : S) (x : MixedRow A s₀)
    (J : Finset I) (c : JointAction A s₀) (i : I) : ℝ :=
  expectedExitReward G s₀ (replaceSub x J c) i / hazard G s₀ (replaceSub x J c)

lemma abs_neighborReceipt_le {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    {J : Finset I} {c : JointAction A s₀} (hmin : IsMinimalNeighbor G s₀ x J c) (i : I) :
    |neighborReceipt G s₀ x J c i| ≤ G.payoffBound := by
  unfold neighborReceipt
  rw [abs_div, abs_of_pos hmin.pos_hazard, div_le_iff₀ hmin.pos_hazard, mul_comm]
  exact abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (replaceSub x J c) i

lemma hazard_mixSub_minimal {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    {J : Finset I} {c : JointAction A s₀} (hmin : IsMinimalNeighbor G s₀ x J c)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    hazard G s₀ (mixSub x J c s hs) = s ^ J.card * hazard G s₀ (replaceSub x J c) := by
  unfold hazard
  rw [expect_mixSub_eq_powerset_sum]
  rw [Finset.sum_eq_single J]
  · simp
  · intro T hT hne
    have hssub : T ⊂ J := ssubset_of_subset_of_ne (Finset.mem_powerset.mp hT) hne
    change (1 - s) ^ (J.card - T.card) * s ^ T.card * hazard G s₀ (replaceSub x T c) = 0
    rw [hmin.minimal T hssub, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr Subset.rfl) hnot

lemma expectedExitReward_mixSub_minimal {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    {J : Finset I} {c : JointAction A s₀} (hmin : IsMinimalNeighbor G s₀ x J c)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    expectedExitReward G s₀ (mixSub x J c s hs) i =
      hazard G s₀ (mixSub x J c s hs) * neighborReceipt G s₀ x J c i := by
  rw [hazard_mixSub_minimal hmin s hs]
  unfold expectedExitReward
  rw [expect_mixSub_eq_powerset_sum]
  rw [Finset.sum_eq_single J]
  · simp only [tsub_self, pow_zero, one_mul]
    unfold neighborReceipt expectedExitReward
    have hne := hmin.pos_hazard.ne'
    field_simp [hne]
  · intro T hT hne
    have hssub : T ⊂ J := ssubset_of_subset_of_ne (Finset.mem_powerset.mp hT) hne
    have hsafeT : IsSafeProduct G s₀ (replaceSub x T c) := hmin.minimal T hssub
    change (1 - s) ^ (J.card - T.card) * s ^ T.card *
      expectedExitReward G s₀ (replaceSub x T c) i = 0
    rw [expectedExitReward_eq_zero_of_isSafeProduct hsafeT i, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr Subset.rfl) hnot

/-- On any non-singleton or non-owned minimal neighbor `J ≠ {i}`, every supported draw `a` of
player `i` in `mixSub x J c s hs` has conditional hazard at most `s`. -/
lemma soloHazard_mixSub_le_of_ne_singleton {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (_hx : IsSafeProduct G s₀ x) {J : Finset I} {c : JointAction A s₀}
    (hmin : IsMinimalNeighbor G s₀ x J c) {i : I} (hne : J ≠ {i})
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) {a : A s₀ i}
    (ha : 0 < (mixSub x J c s hs i).pmf a) :
    soloHazard G s₀ (mixSub x J c s hs) i a ≤ s := by
  -- Helper: if `0 < (x i).pmf a` and `i ∉ T`, then `hazard (replaceSub x T c) = 0` implies
  -- `hazard (replaceSub (soloRow x i a) T c) = 0`.
  have hzero_of_supp : ∀ {a' : A s₀ i}, 0 < (x i).pmf a' → ∀ {T : Finset I}, i ∉ T →
      hazard G s₀ (replaceSub x T c) = 0 →
      hazard G s₀ (replaceSub (soloRow x i a') T c) = 0 := by
    intro a' ha' T hiT h0
    have hrel : replaceSub (soloRow x i a') T c = soloRow (replaceSub x T c) i a' := by
      funext j
      unfold replaceSub soloRow
      by_cases hji : j = i
      · subst hji; simp [hiT]
      · simp [hji]
    rw [hrel]
    have hpmf : 0 < (replaceSub x T c i).pmf a' := by simpa [replaceSub, hiT] using ha'
    exact soloHazard_eq_zero_of_isSafeProduct_of_pos h0 hpmf
  by_cases hiJ : i ∈ J
  · -- `i ∈ J` and `J ≠ {i}` implies `1 ≤ (J.erase i).card`.
    have herase_ne : (J.erase i).Nonempty := by
      obtain ⟨j, hjJ⟩ : ∃ j ∈ J, j ≠ i := by
        by_contra! hall
        apply hne
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj => hall j hj, fun h => h ▸ hiJ⟩
      exact ⟨j, Finset.mem_erase.mpr ⟨hjJ.2, hjJ.1⟩⟩
    have hcard_ge : 1 ≤ (J.erase i).card := Finset.card_pos.mpr herase_ne
    unfold soloHazard
    rw [soloRow_mixSub_erase]
    unfold hazard
    rw [expect_mixSub_eq_powerset_sum]
    -- Either `0 < (x i).pmf a` or `a = c i`!
    have ha_cases : 0 < (x i).pmf a ∨ a = c i := by
      by_contra! hboth
      have hne_ca : c i ≠ a := Ne.symm hboth.2
      classical
      simp only [mixSub, hiJ, ↓reduceIte, rareSwitch, Function.update_self, FinDist.pure,
        hne_ca, mul_zero, add_zero] at ha
      have hnn := (x i).nonneg a
      have hx0 : (x i).pmf a = 0 := le_antisymm hboth.1 hnn
      rw [hx0, mul_zero] at ha
      exact lt_irrefl 0 ha
    rcases ha_cases with hsupp | rfl
    · have hsum0 : ∑ T ∈ (J.erase i).powerset,
          (1 - s) ^ ((J.erase i).card - T.card) * s ^ T.card *
            (FinDist.productD (replaceSub (soloRow x i a) T c)).expect (exitProb G s₀) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hsub : T ⊆ J.erase i := Finset.mem_powerset.mp hT
        have hiT : i ∉ T := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
        have hssub : T ⊂ J :=
          lt_of_le_of_lt hsub (Finset.erase_ssubset hiJ)
        change _ * hazard G s₀ (replaceSub (soloRow x i a) T c) = 0
        rw [hzero_of_supp hsupp hiT (hmin.minimal T hssub), mul_zero]
      rw [hsum0]
      exact hs.1
    · rw [Finset.sum_eq_single (J.erase i)]
      · simp only [tsub_self, pow_zero, one_mul]
        calc s ^ (J.erase i).card *
              (FinDist.productD (replaceSub (soloRow x i (c i)) (J.erase i) c)).expect
                (exitProb G s₀)
            ≤ s ^ (J.erase i).card * 1 :=
              mul_le_mul_of_nonneg_left (hazard_le_one G s₀ _) (pow_nonneg hs.1 _)
          _ = s ^ (J.erase i).card := mul_one _
          _ ≤ s ^ 1 := pow_le_pow_of_le_one hs.1 hs.2 hcard_ge
          _ = s := pow_one s
      · intro T hT hneT
        have hsub : T ⊆ J.erase i := Finset.mem_powerset.mp hT
        have hssub_er : T ⊂ J.erase i := ssubset_of_subset_of_ne hsub hneT
        have hins_ssub : insert i T ⊂ J := by
          rw [← Finset.insert_erase hiJ]
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.insert_subset_insert i hsub, fun heq => ?_⟩
          apply hssub_er.ne
          ext j
          by_cases hji : j = i
          · subst hji
            have hj_not : j ∉ T := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
            simp [hj_not]
          · have := Finset.ext_iff.mp heq j
            simpa [hji] using this
        rw [replaceSub_insert]
        change _ * hazard G s₀ (replaceSub x (insert i T) c) = 0
        rw [hmin.minimal (insert i T) hins_ssub, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_powerset.mpr Subset.rfl) hnot
  · -- `i ∉ J`: `(mixSub x J c s hs i) = x i`, so `0 < (x i).pmf a`, and `1 ≤ J.card`.
    have hsupp : 0 < (x i).pmf a := by simpa [mixSub, hiJ] using ha
    have hcard_ge : 1 ≤ J.card := Finset.card_pos.mpr hmin.nonempty
    unfold soloHazard
    rw [soloRow_mixSub_of_notMem x hiJ]
    unfold hazard
    rw [expect_mixSub_eq_powerset_sum]
    rw [Finset.sum_eq_single J]
    · simp only [tsub_self, pow_zero, one_mul]
      calc s ^ J.card *
            (FinDist.productD (replaceSub (soloRow x i a) J c)).expect (exitProb G s₀)
          ≤ s ^ J.card * 1 :=
            mul_le_mul_of_nonneg_left (hazard_le_one G s₀ _) (pow_nonneg hs.1 _)
        _ = s ^ J.card := mul_one _
        _ ≤ s ^ 1 := pow_le_pow_of_le_one hs.1 hs.2 hcard_ge
        _ = s := pow_one s
    · intro T hT hneT
      have hsub : T ⊆ J := Finset.mem_powerset.mp hT
      have hiT : i ∉ T := fun hm => hiJ (hsub hm)
      have hssub : T ⊂ J := ssubset_of_subset_of_ne hsub hneT
      change _ * hazard G s₀ (replaceSub (soloRow x i a) T c) = 0
      rw [hzero_of_supp hsupp hiT (hmin.minimal T hssub), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr Subset.rfl) hnot

/-- Uniform continuity estimate for `soloScore` under `mixSub x J c s hs` as `s → 0`. -/
lemma abs_soloScore_mixSub_sub_le (G : Game A) (s₀ : S) (x : MixedRow A s₀)
    (J : Finset I) (c : JointAction A s₀) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (i : I) (a : A s₀ i) (z : ℝ) :
    |soloScore G s₀ (mixSub x J c s hs) i a z - soloScore G s₀ x i a z| ≤
      2 * (G.payoffBound + |z|) * (Fintype.card I : ℝ) * s := by
  let f := fun b : JointAction A s₀ => exitReward G s₀ i b - exitProb G s₀ b * z
  have hf_le : ∀ b, |f b| ≤ G.payoffBound + |z| := fun b => by
    calc |exitReward G s₀ i b - exitProb G s₀ b * z|
        ≤ |exitReward G s₀ i b| + |exitProb G s₀ b * z| := abs_sub _ _
      _ ≤ exitProb G s₀ b * G.payoffBound + exitProb G s₀ b * |z| := by
          refine add_le_add (abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b) ?_
          rw [abs_mul, abs_of_nonneg (exitProb_nonneg G s₀ b)]
      _ = exitProb G s₀ b * (G.payoffBound + |z|) := by ring
      _ ≤ 1 * (G.payoffBound + |z|) := mul_le_mul_of_nonneg_right (exitProb_le_one G s₀ b)
          (add_nonneg G.payoffBound_nonneg (abs_nonneg z))
      _ = G.payoffBound + |z| := one_mul _
  -- Use `(1 - s)^m ≥ 1 - m * s` for `s ∈ [0, 1]`.
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * s ≤ (1 - s) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ]
      have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have h2 : (1 - (m : ℝ) * s) * (1 - s) ≤ (1 - s) ^ m * (1 - s) :=
        mul_le_mul_of_nonneg_right ihm h1
      have h3 : 1 - ((m + 1 : ℕ) : ℝ) * s ≤ (1 - (m : ℝ) * s) * (1 - s) := by
        push_cast
        have : 0 ≤ (m : ℝ) * s ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg s)
        nlinarith
      exact h3.trans h2
  -- Note `soloRow (mixSub x J c s hs) i a = mixSub (soloRow x i a) (J.erase i) c s hs`.
  unfold soloScore
  rw [soloRow_mixSub_erase, expect_mixSub_eq_powerset_sum]
  let J' := J.erase i
  -- Sum of binomial weights over `T ∈ J'.powerset` is `1` (take `f = const 1`).
  have hweights_one : ∑ T ∈ J'.powerset, (1 - s) ^ (J'.card - T.card) * s ^ T.card = 1 := by
    have h1 := expect_mixSub_eq_powerset_sum J' (soloRow x i a) c s hs (fun _ => (1 : ℝ))
    simp only [FinDist.expect_const, mul_one] at h1
    exact h1.symm
  have hweight_nn : ∀ T ∈ J'.powerset, 0 ≤ (1 - s) ^ (J'.card - T.card) * s ^ T.card :=
    fun T _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (pow_nonneg hs.1 _)
  have hempty_mem : (∅ : Finset I) ∈ J'.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hempty_mem] at hweights_one ⊢
  simp only [Finset.card_empty, tsub_zero, pow_zero, mul_one, replaceSub_empty] at hweights_one ⊢
  have hdiff : ((1 - s) ^ J'.card * (FinDist.productD (soloRow x i a)).expect f +
      ∑ T ∈ J'.powerset.erase ∅,
        (1 - s) ^ (J'.card - T.card) * s ^ T.card *
          (FinDist.productD (replaceSub (soloRow x i a) T c)).expect f) -
      (FinDist.productD (soloRow x i a)).expect f =
      ((1 - s) ^ J'.card - 1) * (FinDist.productD (soloRow x i a)).expect f +
      ∑ T ∈ J'.powerset.erase ∅,
        (1 - s) ^ (J'.card - T.card) * s ^ T.card *
          (FinDist.productD (replaceSub (soloRow x i a) T c)).expect f := by ring
  rw [hdiff]
  have hrem_sum : ∑ T ∈ J'.powerset.erase ∅, (1 - s) ^ (J'.card - T.card) * s ^ T.card =
      1 - (1 - s) ^ J'.card := by linarith
  have h1s_le : 1 - (1 - s) ^ J'.card ≤ (Fintype.card I : ℝ) * s := by
    have hcard : (J'.card : ℝ) ≤ (Fintype.card I : ℝ) := by
      exact_mod_cast Finset.card_le_univ J'
    linarith [hbern J'.card, mul_le_mul_of_nonneg_right hcard hs.1]
  have h1s_nn : 0 ≤ 1 - (1 - s) ^ J'.card := by
    rw [← hrem_sum]
    exact Finset.sum_nonneg fun T hT => hweight_nn T (Finset.mem_of_mem_erase hT)
  calc |((1 - s) ^ J'.card - 1) * (FinDist.productD (soloRow x i a)).expect f +
          ∑ T ∈ J'.powerset.erase ∅,
            (1 - s) ^ (J'.card - T.card) * s ^ T.card *
              (FinDist.productD (replaceSub (soloRow x i a) T c)).expect f|
      ≤ |((1 - s) ^ J'.card - 1) * (FinDist.productD (soloRow x i a)).expect f| +
          |∑ T ∈ J'.powerset.erase ∅,
            (1 - s) ^ (J'.card - T.card) * s ^ T.card *
              (FinDist.productD (replaceSub (soloRow x i a) T c)).expect f| := abs_add_le _ _
    _ ≤ (1 - (1 - s) ^ J'.card) * (G.payoffBound + |z|) +
          (1 - (1 - s) ^ J'.card) * (G.payoffBound + |z|) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, show |(1 - s) ^ J'.card - 1| = 1 - (1 - s) ^ J'.card by
            rw [abs_sub_comm, abs_of_nonneg h1s_nn]]
          exact mul_le_mul_of_nonneg_left ((FinDist.productD _).abs_expect_le hf_le) h1s_nn
        · calc |∑ T ∈ J'.powerset.erase ∅,
                  (1 - s) ^ (J'.card - T.card) * s ^ T.card *
                    (FinDist.productD (replaceSub (soloRow x i a) T c)).expect f|
              ≤ ∑ T ∈ J'.powerset.erase ∅,
                  |(1 - s) ^ (J'.card - T.card) * s ^ T.card *
                    (FinDist.productD (replaceSub (soloRow x i a) T c)).expect f| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ T ∈ J'.powerset.erase ∅,
                  ((1 - s) ^ (J'.card - T.card) * s ^ T.card) * (G.payoffBound + |z|) := by
                refine Finset.sum_le_sum fun T hT => ?_
                have hnn := hweight_nn T (Finset.mem_of_mem_erase hT)
                rw [abs_mul, abs_of_nonneg hnn]
                exact mul_le_mul_of_nonneg_left ((FinDist.productD _).abs_expect_le hf_le) hnn
            _ = (1 - (1 - s) ^ J'.card) * (G.payoffBound + |z|) := by
                rw [← Finset.sum_mul, hrem_sum]
    _ = 2 * (G.payoffBound + |z|) * (1 - (1 - s) ^ J'.card) := by ring
    _ ≤ 2 * (G.payoffBound + |z|) * ((Fintype.card I : ℝ) * s) :=
        mul_le_mul_of_nonneg_left h1s_le (by positivity [G.payoffBound_nonneg, abs_nonneg z])
    _ = 2 * (G.payoffBound + |z|) * (Fintype.card I : ℝ) * s := by ring

end MinimalNeighbors

/-! ## 4. Schedule Tree, Lemma 2 (`motion`), Lemma 3 (`limit`), and Wall Regularity -/

section MotionAndLimit

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Step-size scale `τ₀ = h / (32 * (2 * G.payoffBound + 2))` for unnormalized payoffs. -/
def motionStepScale (G : Game A) (h : ℝ) : ℝ :=
  h / (32 * (2 * G.payoffBound + 2))

/-- Uniform wall price decrease `Δ = h * motionStepScale G h`. -/
def wallDecrease (G : Game A) (h : ℝ) : ℝ :=
  h * motionStepScale G h

lemma motionStepScale_pos (G : Game A) {h : ℝ} (hh : 0 < h) :
    0 < motionStepScale G h := by
  unfold motionStepScale
  have hB := G.payoffBound_nonneg
  positivity

lemma motionStepScale_lt_half (G : Game A) {h : ℝ} (hh : 0 < h) (hsmall : h < 1 / 8) :
    motionStepScale G h < 1 / 2 := by
  unfold motionStepScale
  have hB := G.payoffBound_nonneg
  have hden : (64 : ℝ) ≤ 32 * (2 * G.payoffBound + 2) := by linarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma wallDecrease_pos (G : Game A) {h : ℝ} (hh : 0 < h) :
    0 < wallDecrease G h :=
  mul_pos hh (motionStepScale_pos G hh)

/-- Backward benchmark recursion along a schedule `L : List (MixedRow A s₀ × Option I)` ending
at `B_end : I → ℝ`. On dates owned by `some i`, player `i`'s benchmark stays constant. -/
def schedBench (G : Game A) (s₀ : S) (B_end : I → ℝ) :
    List (MixedRow A s₀ × Option I) → I → ℝ
  | [] => B_end
  | (y, owner) :: rest =>
    let B_plus := schedBench G s₀ B_end rest
    fun i => if owner = some i then B_plus i else oneStepAux G s₀ y B_plus i

/-- Unflagged schedule tree: executes each date's mixed row unconditionally via `prependRow`,
then runs `r_suf`. -/
def unflaggedTree {s₀ : S} (r_suf : History A → MixedRow A s₀) :
    List (MixedRow A s₀ × Option I) → History A → MixedRow A s₀
  | [] => r_suf
  | (y, _) :: rest => prependRow y (unflaggedTree r_suf rest)

/-- Flagged schedule tree: tracks cumulative increments `c : I → ℝ` and switches immediately to
`safeLeaf x` whenever any player draws an action outside the prescribed support or crosses `γ`. -/
def schedTree (G : Game A) (s₀ : S) (x : MixedRow A s₀) (B_end : I → ℝ) (γ : ℝ)
    (r_suf : History A → MixedRow A s₀) :
    List (MixedRow A s₀ × Option I) → (I → ℝ) → History A → MixedRow A s₀
  | [], _ => r_suf
  | (y, owner) :: rest, c =>
    let B_plus := schedBench G s₀ B_end rest
    let B_minus := schedBench G s₀ B_end ((y, owner) :: rest)
    let inc : ∀ i, A s₀ i → ℝ := fun i a =>
      (B_plus i + soloScore G s₀ y i a (B_plus i)) - B_minus i
    branchRow y fun b =>
      if (∃ i : I, (y i).pmf (b i) = 0) ∨ (∃ i : I, γ < c i + inc i (b i)) then
        safeLeaf x
      else
        schedTree G s₀ x B_end γ r_suf rest (fun i => c i + inc i (b i))

/-- Centered increment list for `i` along `sched` (replacing `owner = some i` dates by `0`). -/
def schedIncList (G : Game A) (s₀ : S) (B_end : I → ℝ) (i : I) :
    List (MixedRow A s₀ × Option I) → List (FinDist (A s₀ i) × (A s₀ i → ℝ))
  | [] => []
  | (y, owner) :: rest =>
    let B_plus := schedBench G s₀ B_end rest
    let B_minus := schedBench G s₀ B_end ((y, owner) :: rest)
    let X : A s₀ i → ℝ :=
      if owner = some i then fun _ => 0
      else fun a => (B_plus i + soloScore G s₀ y i a (B_plus i)) - B_minus i
    (y i, X) :: schedIncList G s₀ B_end i rest

lemma schedIncList_mean_zero (G : Game A) (s₀ : S) (B_end : I → ℝ) (i : I) :
    ∀ (L : List (MixedRow A s₀ × Option I)),
      ∀ e ∈ schedIncList G s₀ B_end i L, e.1.expect e.2 = 0
  | [], _, he => absurd he List.not_mem_nil
  | (y, owner) :: rest, e, he => by
    simp only [schedIncList, List.mem_cons] at he
    rcases he with rfl | hmem
    · dsimp only
      split_ifs with hown
      · exact FinDist.expect_const _ 0
      · let B_plus := schedBench G s₀ B_end rest
        have hB_minus : schedBench G s₀ B_end ((y, owner) :: rest) i =
            oneStepAux G s₀ y B_plus i := by simp [schedBench, hown, B_plus]
        rw [hB_minus]
        have hexp : (y i).expect (fun a => soloScore G s₀ y i a (B_plus i)) =
            (FinDist.productD y).expect
              (fun b => exitReward G s₀ i b - exitProb G s₀ b * B_plus i) := by
          have h := FinDist.expect_productD_update y i (y i)
            (fun b => exitReward G s₀ i b - exitProb G s₀ b * B_plus i)
          rw [Function.update_eq_self] at h
          exact h.symm
        have hrew : (fun a : A s₀ i =>
            (B_plus i + soloScore G s₀ y i a (B_plus i)) - oneStepAux G s₀ y B_plus i) =
            fun a => soloScore G s₀ y i a (B_plus i) +
              (B_plus i - oneStepAux G s₀ y B_plus i) := by
          funext a; ring
        rw [hrew, FinDist.expect_add, hexp, FinDist.expect_const]
        unfold oneStepAux
        ring
    · exact schedIncList_mean_zero G s₀ B_end i rest e hmem

/-- Clean suffix-invariant formulation of `schedTree` backward induction. -/
theorem schedTree_bestResp_bound (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    (x : MixedRow A s₀) (B_end : I → ℝ) {γ : ℝ}
    (d : ℕ) (r_suf : History A → MixedRow A s₀)
    {Δ : I → ℝ} (hΔ_nn : ∀ i, 0 ≤ Δ i)
    (hsuf : ∀ i, treeBestResp G s₀ r_suf ℓ i d [] ≤ B_end i + Δ i) :
    ∀ (L : List (MixedRow A s₀ × Option I)),
      (∀ (pre rest : List (MixedRow A s₀ × Option I)) (y : MixedRow A s₀) (owner : Option I),
        L = pre ++ (y, owner) :: rest →
        ∀ i,
          treeBestResp G s₀ (safeLeaf x) ℓ i (rest.length + d) [] ≤
            schedBench G s₀ B_end rest i ∧
          ∀ a : A s₀ i,
            treeBestResp G s₀ (safeLeaf x) ℓ i (rest.length + d) [] +
              soloScore G s₀ y i a (treeBestResp G s₀ (safeLeaf x) ℓ i (rest.length + d) []) ≤
            schedBench G s₀ B_end ((y, owner) :: rest) i) →
      ∀ (c : I → ℝ), (∀ i, c i ≤ γ) →
        ∀ i, treeBestResp G s₀ (schedTree G s₀ x B_end γ r_suf L c) ℓ i (L.length + d) [] ≤
          schedBench G s₀ B_end L i + (γ - c i) + Δ i
  | [], _, c, hc, i => by
    simp only [List.length_nil, zero_add, schedTree, schedBench]
    have h1 := hsuf i
    have h2 := hc i
    linarith
  | (y, owner) :: rest, hcond, c, hc, i => by
    have hhere := hcond [] rest y owner rfl
    have hrest_cond : ∀ (pre' rest' : List (MixedRow A s₀ × Option I))
        (y' : MixedRow A s₀) (owner' : Option I),
        rest = pre' ++ (y', owner') :: rest' →
        ∀ j,
          treeBestResp G s₀ (safeLeaf x) ℓ j (rest'.length + d) [] ≤
            schedBench G s₀ B_end rest' j ∧
          ∀ a : A s₀ j,
            treeBestResp G s₀ (safeLeaf x) ℓ j (rest'.length + d) [] +
              soloScore G s₀ y' j a (treeBestResp G s₀ (safeLeaf x) ℓ j (rest'.length + d) []) ≤
            schedBench G s₀ B_end ((y', owner') :: rest') j :=
      fun pre' rest' y' owner' heq => hcond ((y, owner) :: pre') rest' y' owner' (by simp [heq])
    have hlen : ((y, owner) :: rest).length + d = (rest.length + d) + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen]
    dsimp only [schedTree]
    rw [(branchRow_values G s₀ ℓ y _ (rest.length + d)).2.2 i]
    refine Finset.sup'_le _ _ fun a _ => ?_
    let B_plus := schedBench G s₀ B_end rest
    let B_minus := schedBench G s₀ B_end ((y, owner) :: rest)
    let inc : ∀ j, A s₀ j → ℝ := fun j a' =>
      (B_plus j + soloScore G s₀ y j a' (B_plus j)) - B_minus j
    let L_leaf := treeBestResp G s₀ (safeLeaf x) ℓ i (rest.length + d) []
    by_cases hstop : (y i).pmf a = 0 ∨ γ < c i + inc i a
    · have hleaf_all : (FinDist.productD (soloRow y i a)).expect (fun b =>
          exitReward G s₀ i b + stayProb G s₀ b *
            treeBestResp G s₀
              (if (∃ j, (y j).pmf (b j) = 0) ∨ (∃ j, γ < c j + inc j (b j)) then safeLeaf x
               else schedTree G s₀ x B_end γ r_suf rest (fun j => c j + inc j (b j)))
              ℓ i (rest.length + d) []) =
          (FinDist.productD (soloRow y i a)).expect (fun b =>
            exitReward G s₀ i b + stayProb G s₀ b * L_leaf) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hba : b i = a
        · have htrig : (∃ j, (y j).pmf (b j) = 0) ∨ (∃ j, γ < c j + inc j (b j)) := by
            rcases hstop with h0 | hgt
            · exact Or.inl ⟨i, hba ▸ h0⟩
            · exact Or.inr ⟨i, hba ▸ hgt⟩
          simp [htrig, L_leaf]
        · have hpmf0 : (FinDist.productD (soloRow y i a)).pmf b = 0 := by
            unfold FinDist.productD
            dsimp only
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by
              have hne : a ≠ b i := Ne.symm hba
              classical
              simp [soloRow, FinDist.pure, hne])
          simp [hpmf0]
      rw [hleaf_all, soloExpect_exit_add_stay_mul]
      have h1 := (hhere i).2 a
      have h2 := hc i
      have h3 := hΔ_nn i
      change L_leaf + soloScore G s₀ y i a L_leaf ≤ B_minus i + (γ - c i) + Δ i
      linarith
    · push Not at hstop
      obtain ⟨_, hcle⟩ := hstop
      let contBound : ℝ := B_plus i + (γ - (c i + inc i a)) + Δ i
      have hle_cont : (FinDist.productD (soloRow y i a)).expect (fun b =>
          exitReward G s₀ i b + stayProb G s₀ b *
            treeBestResp G s₀
              (if (∃ j, (y j).pmf (b j) = 0) ∨ (∃ j, γ < c j + inc j (b j)) then safeLeaf x
               else schedTree G s₀ x B_end γ r_suf rest (fun j => c j + inc j (b j)))
              ℓ i (rest.length + d) []) ≤
          (FinDist.productD (soloRow y i a)).expect (fun b =>
            exitReward G s₀ i b + stayProb G s₀ b * contBound) := by
        unfold FinDist.expect
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hba : b i = a
        · refine mul_le_mul_of_nonneg_left ?_ ((FinDist.productD (soloRow y i a)).nonneg b)
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (stayProb_nonneg G s₀ b))
          split_ifs with htrig
          · have hleaf_le : L_leaf ≤ B_plus i := (hhere i).1
            have hnn1 : 0 ≤ γ - (c i + inc i a) := by linarith
            have hnn2 : 0 ≤ Δ i := hΔ_nn i
            change L_leaf ≤ B_plus i + (γ - (c i + inc i a)) + Δ i
            linarith
          · push Not at htrig
            have hrec := schedTree_bestResp_bound G s₀ ℓ x B_end d r_suf hΔ_nn hsuf rest hrest_cond
              (fun j => c j + inc j (b j)) htrig.2 i
            rw [hba] at hrec
            exact hrec
        · have hpmf0 : (FinDist.productD (soloRow y i a)).pmf b = 0 := by
            unfold FinDist.productD
            dsimp only
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by
              have hne : a ≠ b i := Ne.symm hba
              classical
              simp [soloRow, FinDist.pure, hne])
          rw [hpmf0, zero_mul, zero_mul]
      rw [soloExpect_exit_add_stay_mul, soloScore_eq_sub] at hle_cont
      have hid : B_plus i + soloScore G s₀ y i a (B_plus i) = B_minus i + inc i a := by
        dsimp only [inc]; ring
      rw [soloScore_eq_sub] at hid
      have hPa_nn : 0 ≤ soloHazard G s₀ y i a := soloHazard_nonneg G s₀ y i a
      have hrem_nn : 0 ≤ γ - (c i + inc i a) + Δ i := by linarith [hΔ_nn i]
      have hrewrite : contBound + (soloExitReward G s₀ y i a - soloHazard G s₀ y i a * contBound) =
          (B_plus i + (soloExitReward G s₀ y i a - soloHazard G s₀ y i a * B_plus i)) +
            (1 - soloHazard G s₀ y i a) * (γ - (c i + inc i a) + Δ i) := by
        dsimp only [contBound]; ring
      rw [hrewrite, hid] at hle_cont
      have hdrop : (1 - soloHazard G s₀ y i a) * (γ - (c i + inc i a) + Δ i) ≤
          1 * (γ - (c i + inc i a) + Δ i) :=
        mul_le_mul_of_nonneg_right (by linarith) hrem_nn
      change _ ≤ B_minus i + (γ - c i) + Δ i
      linarith

/-- **Compliance Coupling Bound between `schedTree` and `unflaggedTree`:**
Whenever every owner-date increment on supported actions is nonpositive, the difference in
`treeStayProb` and `treePayoff` between `schedTree` and `unflaggedTree` is bounded by the
centered union-bound crossing probability `∑ i, listExceedProb γ (schedIncList i) (c0 i)`. -/
theorem schedTree_compliance_diff_le {G : Game A} {s₀ : S} {x : MixedRow A s₀}
    (_hx : IsSafeProduct G s₀ x) {ℓ : I → ℝ} (hl : ∀ i, |ℓ i| ≤ G.payoffBound)
    (B_end : I → ℝ) (γ : ℝ) (d : ℕ) (r_suf : History A → MixedRow A s₀) :
    ∀ (L : List (MixedRow A s₀ × Option I)),
      (∀ (pre rest : List (MixedRow A s₀ × Option I)) (y : MixedRow A s₀) (i : I),
        L = pre ++ (y, some i) :: rest →
        ∀ a : A s₀ i, 0 < (y i).pmf a →
          soloScore G s₀ y i a (schedBench G s₀ B_end rest i) ≤ 0) →
      ∀ (c c0 : I → ℝ), (∀ i, c i ≤ c0 i) →
        |treeStayProb G s₀ (schedTree G s₀ x B_end γ r_suf L c) (L.length + d) [] -
         treeStayProb G s₀ (unflaggedTree r_suf L) (L.length + d) []| ≤
          ∑ i : I, listExceedProb γ (schedIncList G s₀ B_end i L) (c0 i) ∧
        ∀ l : I,
          |treePayoff G s₀ (schedTree G s₀ x B_end γ r_suf L c) ℓ l (L.length + d) [] -
           treePayoff G s₀ (unflaggedTree r_suf L) ℓ l (L.length + d) []| ≤
            2 * G.payoffBound *
              ∑ i : I, listExceedProb γ (schedIncList G s₀ B_end i L) (c0 i)
  | [], _, _, _, _ => by
    simp only [List.length_nil, zero_add, schedTree, unflaggedTree, sub_self, abs_zero,
      schedIncList, listExceedProb, Finset.sum_const_zero, mul_zero]
    exact ⟨le_rfl, fun _ => le_rfl⟩
  | (y, owner) :: rest, hown_le, c, c0, hcc0 => by
    have hrest_own : ∀ (pre' rest' : List (MixedRow A s₀ × Option I))
        (y' : MixedRow A s₀) (i : I),
        rest = pre' ++ (y', some i) :: rest' →
        ∀ a : A s₀ i, 0 < (y' i).pmf a →
          soloScore G s₀ y' i a (schedBench G s₀ B_end rest' i) ≤ 0 :=
      fun pre' rest' y' i heq => hown_le ((y, owner) :: pre') rest' y' i (by simp [heq])
    have hlen : ((y, owner) :: rest).length + d = (rest.length + d) + 1 := by
      simp only [List.length_cons]; omega
    let B_plus := schedBench G s₀ B_end rest
    let B_minus := schedBench G s₀ B_end ((y, owner) :: rest)
    let inc : ∀ i, A s₀ i → ℝ := fun i a =>
      (B_plus i + soloScore G s₀ y i a (B_plus i)) - B_minus i
    let inc0 : ∀ i, A s₀ i → ℝ := fun i a =>
      if owner = some i then 0 else inc i a
    have hinc_le : ∀ (b : JointAction A s₀), (∀ i, 0 < (y i).pmf (b i)) →
        ∀ i, c i + inc i (b i) ≤ c0 i + inc0 i (b i) := by
      intro b hb i
      dsimp only [inc0]
      split_ifs with ho
      · subst ho
        have hB : B_minus i = B_plus i := by simp [B_minus, B_plus, schedBench]
        have hsc : inc i (b i) = soloScore G s₀ y i (b i) (B_plus i) := by
          dsimp only [inc]; rw [hB]; ring
        have hle0 := hown_le [] rest y i rfl (b i) (hb i)
        linarith [hcc0 i]
      · linarith [hcc0 i]
    have hsum_exceed :
        ∑ i : I, listExceedProb γ (schedIncList G s₀ B_end i ((y, owner) :: rest)) (c0 i) =
        (FinDist.productD y).expect (fun b =>
          ∑ i : I, if γ < c0 i + inc0 i (b i) then 1
            else listExceedProb γ (schedIncList G s₀ B_end i rest) (c0 i + inc0 i (b i))) := by
      rw [finDist_expect_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [schedIncList, listExceedProb]
      rw [expect_productD_coord y i (fun a =>
        if γ < c0 i + inc0 i a then (1 : ℝ)
        else listExceedProb γ (schedIncList G s₀ B_end i rest) (c0 i + inc0 i a))]
      refine (y i).expect_congr fun a => ?_
      dsimp only [inc0, inc, B_plus, B_minus]
      split_ifs <;> rfl
    have hunf_eq : prependRow y (unflaggedTree r_suf rest) =
        branchRow y (fun _ => unflaggedTree r_suf rest) := by
      funext h
      unfold prependRow branchRow
      cases h using List.reverseRecOn with
      | nil => simp
      | append_singleton h' st =>
        have hne : (h' ++ [st]).isEmpty = false := by cases h' <;> simp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.reverse_reverse]
        have hpost : ∀ l : History A, postHistory 1 (l ++ [st]) = l := by
          intro l
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            rw [List.cons_append,
              postHistory_cons_of_le _ (by
                simp only [List.length_append, List.length_singleton]; omega),
              ih]
        rw [hpost h']
        cases st with | mk s a₀ => split_ifs <;> rfl
    rw [hlen]
    dsimp only [schedTree, unflaggedTree]
    rw [hunf_eq, hsum_exceed]
    let nextFn : JointAction A s₀ → History A → MixedRow A s₀ := fun b =>
      if (∃ i : I, (y i).pmf (b i) = 0) ∨ (∃ i : I, γ < c i + inc i (b i)) then
        safeLeaf x
      else
        schedTree G s₀ x B_end γ r_suf rest (fun i => c i + inc i (b i))
    have hbr_s := branchRow_values G s₀ ℓ y nextFn (rest.length + d)
    have hbr_u := branchRow_values G s₀ ℓ y (fun _ => unflaggedTree r_suf rest) (rest.length + d)
    let rhsFn : JointAction A s₀ → ℝ := fun b =>
      ∑ i : I, if γ < c0 i + inc0 i (b i) then 1
        else listExceedProb γ (schedIncList G s₀ B_end i rest) (c0 i + inc0 i (b i))
    have hpmf0_of_ex : ∀ b : JointAction A s₀, (∃ i, (y i).pmf (b i) = 0) →
        (FinDist.productD y).pmf b = 0 := by
      rintro b ⟨i, hi0⟩
      unfold FinDist.productD
      dsimp only
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
    constructor
    · rw [hbr_s.1, hbr_u.1, ← finDist_expect_sub]
      unfold FinDist.expect
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      by_cases hex0 : ∃ i, (y i).pmf (b i) = 0
      · rw [hpmf0_of_ex b hex0, zero_mul, abs_zero, zero_mul]
      · have hsupp : ∀ i, 0 < (y i).pmf (b i) := fun i => by
          push Not at hex0
          exact lt_of_le_of_ne ((y i).nonneg (b i)) (Ne.symm (hex0 i))
        rw [abs_mul, abs_of_nonneg ((FinDist.productD y).nonneg b)]
        refine mul_le_mul_of_nonneg_left ?_ ((FinDist.productD y).nonneg b)
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ b)]
        by_cases hcross0 : ∃ i, γ < c0 i + inc0 i (b i)
        · obtain ⟨i₀, hi₀⟩ := hcross0
          have h1 : 1 ≤ rhsFn b := by
            dsimp only [rhsFn]
            have hterm : (1 : ℝ) ≤ if γ < c0 i₀ + inc0 i₀ (b i₀) then 1
                else listExceedProb γ (schedIncList G s₀ B_end i₀ rest) (c0 i₀ + inc0 i₀ (b i₀)) :=
              by simp [hi₀]
            refine hterm.trans (Finset.single_le_sum
              (f := fun i => if γ < c0 i + inc0 i (b i) then 1
                else listExceedProb γ (schedIncList G s₀ B_end i rest) (c0 i + inc0 i (b i)))
              (fun j _ => ?_) (Finset.mem_univ i₀))
            split_ifs
            · exact zero_le_one
            · exact listExceedProb_nonneg _ _ _
          have hs_le : |treeStayProb G s₀ (nextFn b) (rest.length + d) [] -
              treeStayProb G s₀ (unflaggedTree r_suf rest) (rest.length + d) []| ≤ 1 := by
            rw [abs_le]
            have a1 := treeStayProb_nonneg G s₀ (nextFn b) (rest.length + d) []
            have a2 := treeStayProb_le_one G s₀ (nextFn b) (rest.length + d) []
            have b1 := treeStayProb_nonneg G s₀ (unflaggedTree r_suf rest) (rest.length + d) []
            have b2 := treeStayProb_le_one G s₀ (unflaggedTree r_suf rest) (rest.length + d) []
            exact ⟨by linarith, by linarith⟩
          calc stayProb G s₀ b * _ ≤ 1 * 1 :=
                mul_le_mul (stayProb_le_one G s₀ b) hs_le (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
            _ ≤ rhsFn b := h1
        · push Not at hcross0
          have hncross : ¬ ∃ i, γ < c i + inc i (b i) := by
            rintro ⟨i, hi⟩
            linarith [hinc_le b hsupp i, hcross0 i]
          dsimp only [nextFn]
          simp only [hex0, hncross, or_self, ↓reduceIte]
          have hih := (schedTree_compliance_diff_le _hx hl B_end γ d r_suf rest hrest_own
            (fun i => c i + inc i (b i)) (fun i => c0 i + inc0 i (b i)) (hinc_le b hsupp)).1
          have hrhs_eq : rhsFn b =
              ∑ i : I, listExceedProb γ (schedIncList G s₀ B_end i rest)
                (c0 i + inc0 i (b i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hng : ¬ γ < c0 i + inc0 i (b i) := not_lt.mpr (hcross0 i)
            simp only [hng, ↓reduceIte]
          dsimp only [rhsFn] at hrhs_eq
          rw [hrhs_eq]
          calc stayProb G s₀ b * _ ≤ 1 * _ :=
                mul_le_mul_of_nonneg_right (stayProb_le_one G s₀ b) (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hih
    · intro l
      rw [hbr_s.2.1 l, hbr_u.2.1 l, ← finDist_expect_sub, ← FinDist.expect_mul_const]
      unfold FinDist.expect
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      by_cases hex0 : ∃ i, (y i).pmf (b i) = 0
      · rw [hpmf0_of_ex b hex0, zero_mul, abs_zero, zero_mul]
      · have hsupp : ∀ i, 0 < (y i).pmf (b i) := fun i => by
          push Not at hex0
          exact lt_of_le_of_ne ((y i).nonneg (b i)) (Ne.symm (hex0 i))
        rw [abs_mul, abs_of_nonneg ((FinDist.productD y).nonneg b)]
        refine mul_le_mul_of_nonneg_left ?_ ((FinDist.productD y).nonneg b)
        dsimp only
        rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (stayProb_nonneg G s₀ b)]
        by_cases hcross0 : ∃ i, γ < c0 i + inc0 i (b i)
        · obtain ⟨i₀, hi₀⟩ := hcross0
          have h1 : 1 ≤ rhsFn b := by
            dsimp only [rhsFn]
            have hterm : (1 : ℝ) ≤ if γ < c0 i₀ + inc0 i₀ (b i₀) then 1
                else listExceedProb γ (schedIncList G s₀ B_end i₀ rest) (c0 i₀ + inc0 i₀ (b i₀)) :=
              by simp [hi₀]
            refine hterm.trans (Finset.single_le_sum
              (f := fun i => if γ < c0 i + inc0 i (b i) then 1
                else listExceedProb γ (schedIncList G s₀ B_end i rest) (c0 i + inc0 i (b i)))
              (fun j _ => ?_) (Finset.mem_univ i₀))
            split_ifs
            · exact zero_le_one
            · exact listExceedProb_nonneg _ _ _
          have hp_le : |treePayoff G s₀ (nextFn b) ℓ l (rest.length + d) [] -
              treePayoff G s₀ (unflaggedTree r_suf rest) ℓ l (rest.length + d) []| ≤
              2 * G.payoffBound := by
            have a1 := abs_treePayoff_le G s₀ (nextFn b) (hl l) (rest.length + d) []
            have b1 := abs_treePayoff_le G s₀ (unflaggedTree r_suf rest) (hl l)
              (rest.length + d) []
            calc _ ≤ |treePayoff G s₀ (nextFn b) ℓ l (rest.length + d) []| +
                     |treePayoff G s₀ (unflaggedTree r_suf rest) ℓ l (rest.length + d) []| :=
                  abs_sub _ _
              _ ≤ G.payoffBound + G.payoffBound := add_le_add a1 b1
              _ = 2 * G.payoffBound := by ring
          have hBnn := G.payoffBound_nonneg
          calc stayProb G s₀ b * _ ≤ 1 * (2 * G.payoffBound) :=
                mul_le_mul (stayProb_le_one G s₀ b) hp_le (abs_nonneg _) (by positivity)
            _ = 2 * G.payoffBound * 1 := by ring
            _ ≤ 2 * G.payoffBound * rhsFn b := mul_le_mul_of_nonneg_left h1 (by positivity)
        · push Not at hcross0
          have hncross : ¬ ∃ i, γ < c i + inc i (b i) := by
            rintro ⟨i, hi⟩
            linarith [hinc_le b hsupp i, hcross0 i]
          dsimp only [nextFn]
          simp only [hex0, hncross, or_self, ↓reduceIte]
          have hih := (schedTree_compliance_diff_le _hx hl B_end γ d r_suf rest hrest_own
            (fun i => c i + inc i (b i)) (fun i => c0 i + inc0 i (b i)) (hinc_le b hsupp)).2 l
          have hrhs_eq : rhsFn b =
              ∑ i : I, listExceedProb γ (schedIncList G s₀ B_end i rest)
                (c0 i + inc0 i (b i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hng : ¬ γ < c0 i + inc0 i (b i) := not_lt.mpr (hcross0 i)
            simp only [hng, ↓reduceIte]
          dsimp only [rhsFn] at hrhs_eq
          rw [hrhs_eq]
          calc stayProb G s₀ b * _ ≤ 1 * _ :=
                mul_le_mul_of_nonneg_right (stayProb_le_one G s₀ b) (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hih

/-- Iterating `m` identical unflagged dates `(y, own)` where `hazard y = q` and
`expectedExitReward y i = q * R i` contracts survival by `(1 - q)^m` and interpolates `R`. -/
lemma unflagged_replicate_values (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    (y : MixedRow A s₀) (own : Option I) {q : ℝ} {R : I → ℝ}
    (hq : hazard G s₀ y = q) (hR : ∀ i, expectedExitReward G s₀ y i = q * R i)
    (d : ℕ) (r_suf : History A → MixedRow A s₀) :
    ∀ m : ℕ,
      treeStayProb G s₀ (unflaggedTree r_suf (List.replicate m (y, own))) (m + d) [] =
        (1 - q) ^ m * treeStayProb G s₀ r_suf d [] ∧
      ∀ i : I,
        treePayoff G s₀ (unflaggedTree r_suf (List.replicate m (y, own))) ℓ i (m + d) [] =
          (1 - (1 - q) ^ m) * R i +
            (1 - q) ^ m * treePayoff G s₀ r_suf ℓ i d []
  | 0 => by simp [unflaggedTree]
  | m + 1 => by
    obtain ⟨hs, hp⟩ := unflagged_replicate_values G s₀ ℓ y own hq hR d r_suf m
    have hlen : m + 1 + d = (m + d) + 1 := by omega
    rw [List.replicate_succ, hlen]
    dsimp only [unflaggedTree]
    have hval :=
      prependRow_values G s₀ ℓ y (unflaggedTree r_suf (List.replicate m (y, own))) (m + d)
    refine ⟨?_, fun i => ?_⟩
    · rw [hval.1, hq, hs, pow_succ]; ring
    · rw [hval.2.1 i, hR i, hq, hp i, pow_succ]; ring

/-- Appending two schedules in `unflaggedTree`, `schedBench`, and `listVarSum`. -/
lemma unflaggedTree_append {s₀ : S} (r_suf : History A → MixedRow A s₀)
    (L₁ L₂ : List (MixedRow A s₀ × Option I)) :
    unflaggedTree r_suf (L₁ ++ L₂) = unflaggedTree (unflaggedTree r_suf L₂) L₁ := by
  induction L₁ with
  | nil => rfl
  | cons hd tl ih => simp [unflaggedTree, ih]

lemma schedBench_append (G : Game A) (s₀ : S) (B_end : I → ℝ)
    (L₁ L₂ : List (MixedRow A s₀ × Option I)) :
    schedBench G s₀ B_end (L₁ ++ L₂) = schedBench G s₀ (schedBench G s₀ B_end L₂) L₁ := by
  induction L₁ with
  | nil => rfl
  | cons hd tl ih => simp [schedBench, ih]

lemma schedIncList_append (G : Game A) (s₀ : S) (B_end : I → ℝ) (i : I)
    (L₁ L₂ : List (MixedRow A s₀ × Option I)) :
    schedIncList G s₀ B_end i (L₁ ++ L₂) =
      schedIncList G s₀ (schedBench G s₀ B_end L₂) i L₁ ++ schedIncList G s₀ B_end i L₂ := by
  induction L₁ with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk y owner =>
      simp only [List.cons_append, schedIncList, schedBench, schedBench_append, ih]

lemma listVarSum_append {B : Type*} [Fintype B]
    (L₁ L₂ : List (FinDist B × (B → ℝ))) :
    listVarSum (L₁ ++ L₂) = listVarSum L₁ + listVarSum L₂ := by
  induction L₁ with
  | nil => simp [listVarSum]
  | cons hd tl ih =>
    cases hd with
    | mk p X =>
      simp only [List.cons_append, listVarSum, ih]
      ring

lemma schedBench_replicate (G : Game A) (s₀ : S) (B_after : I → ℝ)
    (y : MixedRow A s₀) (own : Option I) {q : ℝ} {R : I → ℝ}
    (hq : hazard G s₀ y = q) (hR : ∀ i, expectedExitReward G s₀ y i = q * R i) :
    ∀ (m : ℕ) (i : I),
      schedBench G s₀ B_after (List.replicate m (y, own)) i =
        if own = some i then B_after i
        else (1 - (1 - q) ^ m) * R i + (1 - q) ^ m * B_after i
  | 0, i => by simp [schedBench]
  | m + 1, i => by
    rw [List.replicate_succ]
    simp only [schedBench]
    split_ifs with hown
    · exact schedBench_replicate G s₀ B_after y own hq hR m i |>.trans (by simp [hown])
    · rw [oneStepAux_linear, hR i, hq,
        schedBench_replicate G s₀ B_after y own hq hR m i]
      simp only [hown, ↓reduceIte, pow_succ]
      ring

/-- Downward concatenation of blocks `K - r, ..., K - 1` (`0 ≤ r ≤ K`). -/
def concatTailBlocks {α : Type*} (K : ℕ) (blk : Fin K → List α) : ℕ → List α
  | 0 => []
  | r + 1 =>
    if hr : K - (r + 1) < K then blk ⟨K - (r + 1), hr⟩ ++ concatTailBlocks K blk r
    else []

/-- Single-block variance bound for `m` replicated stages of `mixSub x J c s hs`. -/
lemma listVarSum_schedIncList_replicate_le
    {G : Game A} {s₀ : S} {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    {J : Finset I} {c : JointAction A s₀} (hmin : IsMinimalNeighbor G s₀ x J c)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {δ_s : ℝ} (hδ_pos : 0 < δ_s) (hs_δ : s ≤ δ_s)
    {own : Option I} (hown_iff : ∀ i, own = some i ↔ J = {i})
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hy_haz : hazard G s₀ (mixSub x J c s hs) = q)
    (hy_rew : ∀ i, expectedExitReward G s₀ (mixSub x J c s hs) i =
      q * neighborReceipt G s₀ x J c i)
    {B_after : I → ℝ} (i : I) (hBa : |B_after i| ≤ G.payoffBound + 3) :
    ∀ r_m : ℕ,
      listVarSum (schedIncList G s₀ B_after i
        (List.replicate r_m (mixSub x J c s hs, own))) ≤
        (r_m : ℝ) * ((3 * G.payoffBound + 4) ^ 2 * δ_s * q)
  | 0 => by simp [schedIncList, listVarSum]
  | r_m + 1 => by
    let y := mixSub x J c s hs
    let M_var : ℝ := 3 * G.payoffBound + 4
    rw [List.replicate_succ]
    simp only [schedIncList, listVarSum]
    let B_p := schedBench G s₀ B_after (List.replicate r_m (y, own))
    let B_m := schedBench G s₀ B_after ((y, own) :: List.replicate r_m (y, own))
    have hstep_var : (y i).expect (fun a =>
        ((if own = some i then fun _ => 0
          else fun a' => (B_p i + soloScore G s₀ y i a' (B_p i)) - B_m i) a) ^ 2) ≤
        M_var ^ 2 * δ_s * q := by
      split_ifs with hown
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, FinDist.expect_const]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) hδ_pos.le) hq0.le
      · have hJ_ne : J ≠ {i} := fun h => hown ((hown_iff i).mpr h)
        have hBm_eq : B_m i = B_p i + (y i).expect (fun a => soloScore G s₀ y i a (B_p i)) := by
          have h1 : B_m i = oneStepAux G s₀ y B_p i := by
            simp [B_m, B_p, schedBench, hown]
          rw [h1]
          unfold oneStepAux
          have hexp := FinDist.expect_productD_update y i (y i)
            (fun b => exitReward G s₀ i b - exitProb G s₀ b * B_p i)
          rw [Function.update_eq_self] at hexp
          rw [hexp]
          rfl
        let Z_fn : A s₀ i → ℝ := fun a => soloScore G s₀ y i a (B_p i)
        let μ_Z : ℝ := (y i).expect Z_fn
        have hvar_id : (y i).expect (fun a => ((B_p i + Z_fn a) - B_m i) ^ 2) ≤
            (y i).expect (fun a => (Z_fn a) ^ 2) := by
          have hrew : (fun a => ((B_p i + Z_fn a) - B_m i) ^ 2) =
              fun a => (Z_fn a) ^ 2 + ((-2 * μ_Z) * Z_fn a + μ_Z ^ 2) := by
            funext a; rw [hBm_eq]; change ((B_p i + Z_fn a) - (B_p i + μ_Z)) ^ 2 = _; ring
          rw [hrew, FinDist.expect_add, FinDist.expect_add, FinDist.expect_mul_const,
            FinDist.expect_const]
          change _ + ((-2 * μ_Z) * μ_Z + μ_Z ^ 2) ≤ _
          nlinarith [sq_nonneg μ_Z]
        have hBp_abs : G.payoffBound + |B_p i| ≤ M_var := by
          have hB_nn := G.payoffBound_nonneg
          have hrep := schedBench_replicate G s₀ B_after y own hy_haz hy_rew r_m i
          simp only [hown, ↓reduceIte] at hrep
          have hpow0 : 0 ≤ (1 - q) ^ r_m := pow_nonneg (by linarith) _
          have hpow1 : (1 - q) ^ r_m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hR_abs := abs_neighborReceipt_le hmin i
          have hBp_le : |B_p i| ≤ 2 * G.payoffBound + 4 := by
            dsimp only [B_p]
            rw [hrep]
            calc |(1 - (1 - q) ^ r_m) * neighborReceipt G s₀ x J c i +
                    (1 - q) ^ r_m * B_after i|
                ≤ (1 - (1 - q) ^ r_m) * G.payoffBound +
                    (1 - q) ^ r_m * (G.payoffBound + 3) := by
                  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [abs_mul, abs_of_nonneg (by linarith)]
                    exact mul_le_mul_of_nonneg_left hR_abs (by linarith)
                  · rw [abs_mul, abs_of_nonneg hpow0]
                    exact mul_le_mul_of_nonneg_left hBa hpow0
              _ ≤ 2 * G.payoffBound + 4 := by nlinarith
          dsimp only [M_var]
          linarith
        refine hvar_id.trans ?_
        have hpt : (y i).expect (fun a => (Z_fn a) ^ 2) ≤
            (y i).expect (fun a => (M_var ^ 2 * δ_s) * soloHazard G s₀ y i a) := by
          unfold FinDist.expect
          refine Finset.sum_le_sum fun a _ => ?_
          rcases ((y i).nonneg a).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            have hZ_le : |Z_fn a| ≤ M_var * soloHazard G s₀ y i a := by
              dsimp only [Z_fn]
              rw [soloScore_eq_sub]
              have hrew1 := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀
                (soloRow y i a) i
              change |soloExitReward G s₀ y i a| ≤ soloHazard G s₀ y i a * G.payoffBound at hrew1
              calc |soloExitReward G s₀ y i a - soloHazard G s₀ y i a * B_p i|
                  ≤ |soloExitReward G s₀ y i a| + |soloHazard G s₀ y i a * B_p i| := abs_sub _ _
                _ ≤ soloHazard G s₀ y i a * G.payoffBound +
                      soloHazard G s₀ y i a * |B_p i| := by
                    refine add_le_add hrew1 ?_
                    rw [abs_mul, abs_of_nonneg (soloHazard_nonneg G s₀ y i a)]
                _ = (G.payoffBound + |B_p i|) * soloHazard G s₀ y i a := by ring
                _ ≤ M_var * soloHazard G s₀ y i a :=
                    mul_le_mul_of_nonneg_right hBp_abs (soloHazard_nonneg G s₀ y i a)
            have hsh_le : soloHazard G s₀ y i a ≤ δ_s :=
              (soloHazard_mixSub_le_of_ne_singleton hx hmin hJ_ne s hs hpos).trans hs_δ
            have hsh_nn := soloHazard_nonneg G s₀ y i a
            calc (Z_fn a) ^ 2 = |Z_fn a| ^ 2 := (sq_abs _).symm
              _ ≤ (M_var * soloHazard G s₀ y i a) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hZ_le 2
              _ = M_var ^ 2 * soloHazard G s₀ y i a * soloHazard G s₀ y i a := by ring
              _ ≤ (M_var ^ 2 * δ_s) * soloHazard G s₀ y i a :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsh_le (sq_nonneg M_var)) hsh_nn
        rw [FinDist.expect_mul_const, expect_soloHazard_eq_hazard, hy_haz] at hpt
        exact hpt
    have hih := listVarSum_schedIncList_replicate_le hx hmin hs hδ_pos hs_δ hown_iff
      hq0 hq1 hy_haz hy_rew i hBa r_m
    push_cast
    dsimp only [M_var, B_m, B_p, y] at hstep_var
    linarith

/-- Cardozo Section 3.1 motion vector `Y_t(z)` for a finite probability mixture `(π_k)_{k : Fin K}`
of minimal neighbors `(J_k, c_k)` at `x`. -/
def motionMap (G : Game A) (s₀ : S) (x : MixedRow A s₀) {K : ℕ}
    (J : Fin K → Finset I) (c : Fin K → JointAction A s₀) (π : Fin K → ℝ)
    (t : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  z i + t * ∑ k : Fin K, if J k = {i} then 0 else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)

set_option maxHeartbeats 800000 in
-- Multi-block compliance, payoff, and best-response inequalities require higher heartbeat budget.
/-- **Cardozo Section 3.1, Lemma 2 (`motion`) — Fixed-Depth `treePrice` Descent:**
Given a safe product `x` with `bestSoloReceiptLe G s₀ x i (E i)` and a finite mixture of minimal
neighbors `(J_k, c_k, π_k)` where every singleton neighbor pays its owner `E i`, the price along
`motionMap` drops by at least `h * t` for all `z` within `h / 16` of `E` and `0 < t ≤ τ₀`. -/
theorem lemma_motion_descent
    {G : Game A} {s₀ : S} {ℓ E : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hE : E ∈ priceBox G ℓ h)
    {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (E i))
    {K : ℕ} (hK : 1 ≤ K)
    (J : Fin K → Finset I) (c : Fin K → JointAction A s₀) (π : Fin K → ℝ)
    (hmin : ∀ k, IsMinimalNeighbor G s₀ x (J k) (c k))
    (hπ_pos : ∀ k, 0 < π k) (hπ_sum : ∑ k : Fin K, π k = 1)
    (htie : ∀ k i, J k = {i} → neighborReceipt G s₀ x (J k) (c k) i = E i)
    {z : I → ℝ} (hz : z ∈ priceBox G ℓ h) (hzE : ∀ i, |z i - E i| < h / 16)
    {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ motionStepScale G h)
    (_hY_box : motionMap G s₀ x J c π t z ∈ priceBox G ℓ h) :
    treePrice G s₀ ℓ (motionMap G s₀ x J c π t z) h W ≤
      treePrice G s₀ ℓ z h W - h * t := by
  classical
  have hB_nn := G.payoffBound_nonneg
  let M_B : ℝ := 2 * G.payoffBound + 2
  have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
  have ht_half : t < 1 / 2 := ht_le.trans_lt (motionStepScale_lt_half G hh hsmall)
  have ht_MB : M_B * t ≤ h / 32 := by
    have h1 : motionStepScale G h = h / (32 * M_B) := rfl
    rw [h1] at ht_le
    have hmul := mul_le_mul_of_nonneg_left ht_le hMB_pos.le
    have hne : M_B ≠ 0 := hMB_pos.ne'
    have hrhs : M_B * (h / (32 * M_B)) = h / 32 := by field_simp [hne]
    linarith
  -- Step 1: Conditional block hazards `u_k` and prefix survival weights `P_pre n`.
  let preSum : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < n), π j
  let P_pre : ℕ → ℝ := fun n => 1 - t * preSum n
  have hpre_zero : P_pre 0 = 1 := by simp [P_pre, preSum]
  have hpre_K : P_pre K = 1 - t := by
    have hall : Finset.univ.filter (fun j : Fin K => j.1 < K) = Finset.univ := by
      ext j; simp
    dsimp only [P_pre, preSum]
    rw [hall, hπ_sum, mul_one]
  have hpre_step : ∀ k : Fin K, preSum (k.1 + 1) = preSum k.1 + π k := by
    intro k
    have hfilt : Finset.univ.filter (fun j : Fin K => j.1 < k.1 + 1) =
        insert k (Finset.univ.filter (fun j : Fin K => j.1 < k.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => by rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
                         · exact Or.inr hlt
                         · exact Or.inl (Fin.ext heq),
             fun h => h.elim (fun heq => by simp [heq]) (fun hlt => Nat.lt_succ_of_lt hlt)⟩
    have hnot : k ∉ Finset.univ.filter (fun j : Fin K => j.1 < k.1) := by simp
    dsimp only [preSum]
    rw [hfilt, Finset.sum_insert hnot, add_comm]
  have hpre_le_one : ∀ n : ℕ, preSum n ≤ 1 := fun n => by
    calc preSum n ≤ ∑ j : Fin K, π j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => (hπ_pos j).le
      _ = 1 := hπ_sum
  have hpre_nonneg : ∀ n : ℕ, 0 ≤ preSum n := fun n =>
    Finset.sum_nonneg fun j _ => (hπ_pos j).le
  have hP_bnds : ∀ n : ℕ, 1 / 2 < P_pre n ∧ P_pre n ≤ 1 := fun n => by
    dsimp only [P_pre]
    exact ⟨by nlinarith [hpre_le_one n, hpre_nonneg n], by nlinarith [hpre_nonneg n]⟩
  let u : Fin K → ℝ := fun k => (t * π k) / P_pre k.1
  have hu_pos : ∀ k : Fin K, 0 < u k := fun k =>
    div_pos (mul_pos ht0 (hπ_pos k)) (by linarith [(hP_bnds k.1).1])
  have h1u_eq : ∀ k : Fin K, 1 - u k = P_pre (k.1 + 1) / P_pre k.1 := fun k => by
    have hPk : P_pre k.1 ≠ 0 := by linarith [(hP_bnds k.1).1]
    dsimp only [u]
    rw [one_sub_div hPk]
    congr 1
    dsimp only [P_pre]
    rw [hpre_step k]
    ring
  have hu_lt_one : ∀ k : Fin K, u k < 1 := fun k => by
    have : 0 < 1 - u k := by
      rw [h1u_eq k]
      exact div_pos (by linarith [(hP_bnds (k.1 + 1)).1]) (by linarith [(hP_bnds k.1).1])
    linarith
  have hu_le_2t : ∀ k : Fin K, u k ≤ 2 * t * π k := fun k => by
    dsimp only [u]
    rw [div_le_iff₀ (by linarith [(hP_bnds k.1).1])]
    have h1 : 1 / 2 < P_pre k.1 := (hP_bnds k.1).1
    have h2 : 0 < t * π k := mul_pos ht0 (hπ_pos k)
    nlinarith
  -- Step 2: Pick a near-minimizing suffix `(d, r_suf)` at `z` with `ε = h * t / 2`.
  have hε_pos : 0 < h * t / 2 := by positivity
  obtain ⟨c_cost, ⟨d, r_suf, rfl⟩, hcost_lt⟩ :=
    Real.lt_sInf_add_pos (treeCosts_nonempty G s₀ ℓ z h W) hε_pos
  -- Note `treePenalty G s₀ ℓ z h d r_suf ≤ 2 * h` (else `treeCost > treePrice_leaf + h*t/2`).
  have hpen_2h : treePenalty G s₀ ℓ z h d r_suf ≤ 2 * h := by
    by_contra! hgt
    have hleaf := treePrice_leaf hl hh hW hz
    change treeCost G s₀ ℓ z h W d r_suf < treePrice G s₀ ℓ z h W + h * t / 2 at hcost_lt
    have hbase_nn : 0 ≤ treeBase G s₀ ℓ z d r_suf :=
      add_nonneg (treeStayProb_nonneg G s₀ r_suf d []) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hW_pos : 0 < W := by
      by_contra! hW0
      have hW_eq : W = 0 := le_antisymm hW0 hW
      rw [hW_eq, zero_mul] at hw
      have : 0 < 1 + (Fintype.card I : ℝ) * (2 * G.payoffBound + 1 + h) + 2 * h := by positivity
      linarith
    have hcost_big : W * (2 * h) < treeCost G s₀ ℓ z h W d r_suf := by
      unfold treeCost
      nlinarith
    have hht : h * t / 2 < 2 * h := by nlinarith
    have hWh : W * h < W * (2 * h) := by nlinarith
    linarith [hw]
  have hbase_4h : 4 * h ≤ treeBase G s₀ ℓ z d r_suf :=
    gap.base_lower_two_h hh d r_suf hpen_2h
  -- Step 3: Set alarm threshold `γ > 0` so `W * |I| * γ ≤ h * t / 2`.
  let γ : ℝ := (h * t / 2) / (W * (Fintype.card I : ℝ) + 1)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have : 0 < W * (Fintype.card I : ℝ) + 1 := by positivity
    exact div_pos hε_pos this
  have hWγ_le : W * ((Fintype.card I : ℝ) * γ) ≤ h * t / 2 := by
    dsimp only [γ]
    have hden : 0 < W * (Fintype.card I : ℝ) + 1 := by positivity
    rw [show W * ((Fintype.card I : ℝ) * ((h * t / 2) / (W * (Fintype.card I : ℝ) + 1))) =
      (h * t / 2) * ((W * (Fintype.card I : ℝ)) / (W * (Fintype.card I : ℝ) + 1)) by ring]
    refine mul_le_of_le_one_right hε_pos.le ?_
    rw [div_le_one hden]
    linarith
  -- Step 4: Date hazards `q k m` and substitution probabilities `s k m` for large `m`.
  let p_haz : Fin K → ℝ := fun k => hazard G s₀ (replaceSub x (J k) (c k))
  have hp_pos : ∀ k : Fin K, 0 < p_haz k := fun k => (hmin k).pos_hazard
  let q_of : Fin K → ℕ → ℝ := fun k m => 1 - (1 - u k) ^ ((1 : ℝ) / (m : ℝ))
  let L_log : Fin K → ℝ := fun k => -Real.log (1 - u k)
  have hL_log_pos : ∀ k : Fin K, 0 < L_log k := fun k =>
    neg_pos.mpr (Real.log_neg (by linarith [hu_lt_one k]) (by linarith [hu_pos k]))
  have hq_props : ∀ (k : Fin K) {m : ℕ}, 1 ≤ m →
      0 < q_of k m ∧ q_of k m < 1 ∧
      (1 - q_of k m) ^ m = 1 - u k ∧
      (m : ℝ) * q_of k m ≤ L_log k := by
    intro k m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h1u_pos : 0 < 1 - u k := by linarith [hu_lt_one k]
    have h1u_lt : 1 - u k < 1 := by linarith [hu_pos k]
    have hrpow_pos : 0 < (1 - u k) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos h1u_pos _
    have hrpow_lt : (1 - u k) ^ ((1 : ℝ) / (m : ℝ)) < 1 :=
      Real.rpow_lt_one h1u_pos.le h1u_lt (by positivity)
    have hpow_m : (1 - q_of k m) ^ m = 1 - u k := by
      dsimp only [q_of]
      rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h1u_pos.le,
        one_div_mul_cancel hm0.ne', Real.rpow_one]
    have hmq_le : (m : ℝ) * q_of k m ≤ L_log k := by
      have hexp1 : 1 - q_of k m ≤ Real.exp (-q_of k m) := by
        have := Real.add_one_le_exp (-q_of k m)
        linarith
      have hexpm : (1 - q_of k m) ^ m ≤ Real.exp (-(m : ℝ) * q_of k m) := by
        have h1q_nn : 0 ≤ 1 - q_of k m := by dsimp only [q_of]; linarith
        calc (1 - q_of k m) ^ m ≤ (Real.exp (-q_of k m)) ^ m :=
              pow_le_pow_left₀ h1q_nn hexp1 m
          _ = Real.exp ((m : ℝ) * (-q_of k m)) := (Real.exp_nat_mul (-q_of k m) m).symm
          _ = Real.exp (-(m : ℝ) * q_of k m) := by ring_nf
      rw [hpow_m] at hexpm
      have hlog := Real.log_le_log h1u_pos hexpm
      rw [Real.log_exp] at hlog
      dsimp only [L_log]
      linarith
    exact ⟨by dsimp [q_of]; linarith, by dsimp [q_of]; linarith, hpow_m, hmq_le⟩
  -- Choose `m ≥ 1` large enough that for every `k : Fin K`:
  -- (a) `q_of k m ≤ p_haz k` (so `s_k ≤ 1`),
  -- (b) `s_k ≤ δ_s` where `δ_s > 0` makes BOTH the off-support `soloScore` perturbation `≤ h / 4`
  --     AND variance bound `(1 + 2*B*|I|) * (|I| * ∑_k M_var^2 * s_k * L_log k / γ^2) ≤ h*t/2`.
  let M_var : ℝ := 3 * G.payoffBound + 4
  let logSum : ℝ := ∑ k : Fin K, L_log k
  have hlogSum_pos : 0 < logSum :=
    Finset.sum_pos (fun k _ => hL_log_pos k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ_off : ℝ := (h / 4) / (2 * M_var * ((Fintype.card I : ℝ) + 1))
  let δ_var : ℝ := (h * t / 2) * γ ^ 2 /
    ((1 + 2 * G.payoffBound * (Fintype.card I : ℝ) + 1) *
      (((Fintype.card I : ℝ) + 1) * M_var ^ 2 * logSum))
  let δ_s : ℝ := min 1 (min δ_off δ_var)
  have hδ_s_pos : 0 < δ_s := by
    have h1 : 0 < M_var := by dsimp [M_var]; positivity
    have h2 : 0 < δ_off := by dsimp [δ_off]; positivity
    have h3 : 0 < δ_var := by dsimp [δ_var]; positivity
    exact lt_min zero_lt_one (lt_min h2 h3)
  -- For each `k`, we need `q_of k m / p_haz k ≤ δ_s ^ (J k).card`, which follows from
  -- `L_log k / (m : ℝ) ≤ p_haz k * δ_s ^ (J k).card`!
  let req_m : Fin K → ℝ := fun k => L_log k / (p_haz k * δ_s ^ (J k).card)
  let K_univ : Finset (Fin K) := Finset.univ
  have hK_ne : K_univ.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m_max : ℝ := K_univ.sup' hK_ne req_m
  let m : ℕ := Nat.ceil (max m_max 1) + 1
  have hm1 : 1 ≤ m := by omega
  have hm_gt : ∀ k : Fin K, req_m k ≤ (m : ℝ) := fun k => by
    calc req_m k ≤ m_max := Finset.le_sup' req_m (Finset.mem_univ k)
      _ ≤ max m_max 1 := le_max_left _ _
      _ ≤ (Nat.ceil (max m_max 1) : ℝ) := Nat.le_ceil _
      _ ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
  have hqp_le : ∀ k : Fin K, q_of k m / p_haz k ≤ δ_s ^ (J k).card := fun k => by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hden_pos : 0 < p_haz k * δ_s ^ (J k).card :=
      mul_pos (hp_pos k) (pow_pos hδ_s_pos _)
    have h1 : L_log k ≤ (m : ℝ) * (p_haz k * δ_s ^ (J k).card) := by
      have := (div_le_iff₀ hden_pos).mp (hm_gt k)
      linarith
    have h2 : (m : ℝ) * q_of k m ≤ L_log k := (hq_props k hm1).2.2.2
    rw [div_le_iff₀ (hp_pos k)]
    have h3 : (m : ℝ) * q_of k m ≤ (m : ℝ) * (δ_s ^ (J k).card * p_haz k) := by linarith
    exact le_of_mul_le_mul_left h3 hm0
  let s : Fin K → ℝ := fun k =>
    (q_of k m / p_haz k) ^ ((1 : ℝ) / ((J k).card : ℝ))
  have hs_le_δ : ∀ k : Fin K, 0 ≤ s k ∧ s k ≤ δ_s := fun k => by
    have hq_pos := (hq_props k hm1).1
    have hratio_nn : 0 ≤ q_of k m / p_haz k := div_nonneg hq_pos.le (hp_pos k).le
    have hcard_pos : (0 : ℝ) < ((J k).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (hmin k).nonempty
    refine ⟨Real.rpow_nonneg hratio_nn _, ?_⟩
    calc s k ≤ (δ_s ^ (J k).card) ^ ((1 : ℝ) / ((J k).card : ℝ)) :=
          Real.rpow_le_rpow hratio_nn (hqp_le k) (by positivity)
      _ = δ_s := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_s_pos.le,
            mul_one_div_cancel hcard_pos.ne', Real.rpow_one]
  have hs_Icc : ∀ k : Fin K, s k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨(hs_le_δ k).1, (hs_le_δ k).2.trans (min_le_left _ _)⟩
  have hs_pow : ∀ k : Fin K, (s k) ^ (J k).card * p_haz k = q_of k m := fun k => by
    have hq_pos := (hq_props k hm1).1
    have hratio_nn : 0 ≤ q_of k m / p_haz k := div_nonneg hq_pos.le (hp_pos k).le
    have hcard_pos : (0 : ℝ) < ((J k).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (hmin k).nonempty
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_nn,
      one_div_mul_cancel hcard_pos.ne', Real.rpow_one, div_mul_cancel₀ _ (hp_pos k).ne']
  -- Step 5: Build the `K`-block schedule `fullSched`.
  let y_blk : Fin K → MixedRow A s₀ := fun k => mixSub x (J k) (c k) (s k) (hs_Icc k)
  let own_blk : Fin K → Option I := fun k =>
    if h : ∃ i : I, J k = {i} then some h.choose else none
  have hown_iff : ∀ (k : Fin K) (i : I), own_blk k = some i ↔ J k = {i} := by
    intro k i
    dsimp only [own_blk]
    split_ifs with hex
    · simp only [Option.some.injEq]
      have hspec : J k = {hex.choose} := hex.choose_spec
      exact ⟨fun h => h ▸ hspec, fun h => Finset.singleton_injective (hspec.symm.trans h)⟩
    · simp only [false_iff]
      exact fun h => hex ⟨i, h⟩
  have hy_haz : ∀ k : Fin K, hazard G s₀ (y_blk k) = q_of k m := fun k => by
    dsimp only [y_blk]
    rw [hazard_mixSub_minimal (hmin k), hs_pow k]
  have hy_rew : ∀ (k : Fin K) (i : I),
      expectedExitReward G s₀ (y_blk k) i =
        q_of k m * neighborReceipt G s₀ x (J k) (c k) i := fun k i => by
    dsimp only [y_blk]
    rw [expectedExitReward_mixSub_minimal (hmin k), hy_haz k]
  let blockSched : Fin K → List (MixedRow A s₀ × Option I) := fun k =>
    List.replicate m (y_blk k, own_blk k)
  let tailBlocks : ℕ → List (MixedRow A s₀ × Option I) := concatTailBlocks K blockSched
  let fullSched := tailBlocks K
  let B_end : I → ℝ := fun i => z i + h
  -- Step 6: Evaluate `unflaggedTree`, `schedBench`, and `listVarSum` on `tailBlocks r` (`r ≤ K`).
  have htail_props : ∀ (r : ℕ) (hr_le : r ≤ K),
      let n := K - r
      P_pre n * treeStayProb G s₀ (unflaggedTree r_suf (tailBlocks r))
          ((tailBlocks r).length + d) [] =
        P_pre K * treeStayProb G s₀ r_suf d [] ∧
      (∀ i : I,
        P_pre n * treePayoff G s₀ (unflaggedTree r_suf (tailBlocks r)) ℓ i
            ((tailBlocks r).length + d) [] =
          t * (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1),
                π k * neighborReceipt G s₀ x (J k) (c k) i) +
            P_pre K * treePayoff G s₀ r_suf ℓ i d []) ∧
      (∀ i : I,
        |schedBench G s₀ B_end (tailBlocks r) i - B_end i| ≤
          M_B * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1), u k) ∧
      (∀ i : I,
        schedBench G s₀ B_end (tailBlocks r) i ≤
          B_end i + t * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1),
            if J k = {i} then 0
            else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)) ∧
      (∀ i : I,
        listVarSum (schedIncList G s₀ B_end i (tailBlocks r)) ≤
          M_var ^ 2 * δ_s * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1), L_log k) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hnone : Finset.univ.filter (fun k : Fin K => K ≤ k.1) = ∅ := by
        ext k; simp [not_le.mpr k.2]
      dsimp only [tailBlocks, concatTailBlocks, unflaggedTree, schedBench, schedIncList, listVarSum]
      simp [hnone]
    | succ r ihr =>
      intro hr_le
      have hlt : K - (r + 1) < K := by omega
      let n := K - (r + 1)
      have hn_succ : K - r = n + 1 := by omega
      obtain ⟨ih_stay, ih_pay, ih_bench_abs, ih_bench_le, ih_var⟩ := ihr (by omega)
      simp only [hn_succ] at ih_stay ih_pay ih_bench_abs ih_bench_le ih_var
      let k₀ : Fin K := ⟨n, hlt⟩
      have htb_eq : tailBlocks (r + 1) = blockSched k₀ ++ tailBlocks r := by
        dsimp only [tailBlocks, concatTailBlocks]
        simp [hlt, k₀, n]
      have hfilt_split : Finset.univ.filter (fun k : Fin K => n ≤ k.1) =
          insert k₀ (Finset.univ.filter (fun k : Fin K => n + 1 ≤ k.1)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h => by rcases eq_or_lt_of_le h with heq | hgt
                           · exact Or.inl (Fin.ext heq.symm)
                           · exact Or.inr hgt,
               fun h => h.elim (fun heq => by simp [heq, k₀]) (fun hgt => by omega)⟩
      have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin K => n + 1 ≤ k.1) := by simp [k₀]
      have hP_rel : P_pre n * (1 - u k₀) = P_pre (n + 1) := by
        have hPn : P_pre k₀.1 ≠ 0 := by linarith [(hP_bnds k₀.1).1]
        have := h1u_eq k₀
        change 1 - u k₀ = P_pre (n + 1) / P_pre n at this
        rw [this, mul_div_cancel₀ _ hPn]
      have hPu_eq : P_pre n * u k₀ = t * π k₀ := by
        have hPn : P_pre k₀.1 ≠ 0 := by linarith [(hP_bnds k₀.1).1]
        dsimp only [u, k₀]
        exact mul_div_cancel₀ _ hPn
      have hlen_app : (tailBlocks (r + 1)).length + d = m + ((tailBlocks r).length + d) := by
        rw [htb_eq, List.length_append]
        simp [blockSched, add_assoc]
      have hunf_blk := unflagged_replicate_values G s₀ ℓ (y_blk k₀) (own_blk k₀)
        (hy_haz k₀) (hy_rew k₀) ((tailBlocks r).length + d) (unflaggedTree r_suf (tailBlocks r)) m
      rw [(hq_props k₀ hm1).2.2.1] at hunf_blk
      let B_after := schedBench G s₀ B_end (tailBlocks r)
      have hu_sum_le : ∑ k ∈ Finset.univ.filter (fun k : Fin K => n + 1 ≤ k.1), u k ≤ 2 * t := by
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin K => n + 1 ≤ k.1), u k
            ≤ ∑ k : Fin K, u k := Finset.sum_le_univ_sum_of_nonneg fun k => (hu_pos k).le
          _ ≤ ∑ k : Fin K, 2 * t * π k := Finset.sum_le_sum fun k _ => hu_le_2t k
          _ = 2 * t * ∑ k : Fin K, π k := (Finset.mul_sum _ _ _).symm
          _ = 2 * t := by rw [hπ_sum, mul_one]
      have hB_after_near : ∀ i : I, |B_after i - B_end i| ≤ h / 16 := fun i =>
        (ih_bench_abs i).trans (by
          have := mul_le_mul_of_nonneg_left hu_sum_le hMB_pos.le
          linarith [ht_MB])
      refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · -- 1. `treeStayProb`
        change P_pre n * _ = _
        rw [hlen_app, htb_eq, unflaggedTree_append]
        dsimp only [blockSched]
        rw [hunf_blk.1, ← mul_assoc, hP_rel]
        exact ih_stay
      · -- 2. `treePayoff`
        change P_pre n * _ = t * (∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1), _) + _
        rw [hlen_app, htb_eq, unflaggedTree_append]
        dsimp only [blockSched]
        rw [hunf_blk.2 i, sub_sub_cancel, mul_add, ← mul_assoc, ← mul_assoc, hPu_eq, hP_rel,
          ih_pay i, hfilt_split, Finset.sum_insert hk₀_not]
        ring
      · -- 3. `|schedBench - B_end|`
        change _ ≤ M_B * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1), u k
        rw [htb_eq, schedBench_append, hfilt_split, Finset.sum_insert hk₀_not, mul_add]
        dsimp only [blockSched]
        rw [schedBench_replicate G s₀ B_after (y_blk k₀) (own_blk k₀) (hy_haz k₀) (hy_rew k₀) m i,
          (hq_props k₀ hm1).2.2.1]
        split_ifs with hown
        · have hnn : 0 ≤ M_B * u k₀ := mul_nonneg hMB_pos.le (hu_pos k₀).le
          linarith [ih_bench_abs i]
        · have hrew : (1 - (1 - u k₀)) * neighborReceipt G s₀ x (J k₀) (c k₀) i +
              (1 - u k₀) * B_after i - B_end i =
              (1 - u k₀) * (B_after i - B_end i) +
                u k₀ * (neighborReceipt G s₀ x (J k₀) (c k₀) i - B_end i) := by ring
          rw [hrew]
          have hR_b : |neighborReceipt G s₀ x (J k₀) (c k₀) i - B_end i| ≤ M_B := by
            have h1 := abs_neighborReceipt_le (hmin k₀) i
            have h2 := hz.1 i
            have h3 := hz.2 i
            have h4 := (abs_le.mp (hl i).1).1
            dsimp only [B_end, M_B]
            rw [abs_le] at h1 ⊢
            constructor <;> linarith
          calc |(1 - u k₀) * (B_after i - B_end i) +
                  u k₀ * (neighborReceipt G s₀ x (J k₀) (c k₀) i - B_end i)|
              ≤ |(1 - u k₀) * (B_after i - B_end i)| +
                  |u k₀ * (neighborReceipt G s₀ x (J k₀) (c k₀) i - B_end i)| := abs_add_le _ _
            _ = (1 - u k₀) * |B_after i - B_end i| +
                  u k₀ * |neighborReceipt G s₀ x (J k₀) (c k₀) i - B_end i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu_lt_one k₀]),
                  abs_of_nonneg (hu_pos k₀).le]
            _ ≤ 1 * |B_after i - B_end i| + u k₀ * M_B :=
                add_le_add (mul_le_mul_of_nonneg_right (by linarith [hu_pos k₀]) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hR_b (hu_pos k₀).le)
            _ ≤ M_B * u k₀ +
                M_B * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n + 1 ≤ k.1), u k := by
                linarith [ih_bench_abs i]
      · -- 4. `schedBench ≤ motionMap + h`
        change _ ≤ B_end i + t * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1), _
        rw [htb_eq, schedBench_append, hfilt_split, Finset.sum_insert hk₀_not, mul_add]
        dsimp only [blockSched]
        rw [schedBench_replicate G s₀ B_after (y_blk k₀) (own_blk k₀) (hy_haz k₀) (hy_rew k₀) m i,
          (hq_props k₀ hm1).2.2.1]
        split_ifs with hown hJk₀ hJk₀
        · linarith [ih_bench_le i]
        · exact absurd ((hown_iff k₀ i).mp hown) hJk₀
        · exact absurd ((hown_iff k₀ i).mpr hJk₀) hown
        · let R_i := neighborReceipt G s₀ x (J k₀) (c k₀) i
          have hut_diff : u k₀ - t * π k₀ ≤ t * u k₀ := by
            have hPk : P_pre k₀.1 ≠ 0 := by linarith [(hP_bnds k₀.1).1]
            have hmul : u k₀ * P_pre k₀.1 = t * π k₀ := div_mul_cancel₀ _ hPk
            have hEq : u k₀ - t * π k₀ = u k₀ * (t * preSum k₀.1) := by
              dsimp only [P_pre] at hmul
              linarith
            rw [hEq]
            have : t * preSum k₀.1 ≤ t * 1 :=
              mul_le_mul_of_nonneg_left (hpre_le_one k₀.1) ht0.le
            nlinarith [hu_pos k₀]
          have hut_nn : 0 ≤ u k₀ - t * π k₀ := by
            have hPk : P_pre k₀.1 ≤ 1 := (hP_bnds k₀.1).2
            have hPk0 : 0 < P_pre k₀.1 := by linarith [(hP_bnds k₀.1).1]
            dsimp only [u]
            rw [sub_nonneg, le_div_iff₀ hPk0]
            exact mul_le_of_le_one_right (mul_pos ht0 (hπ_pos k₀)).le hPk
          have hRz_le : R_i - z i ≤ M_B := by
            have h1 := (abs_le.mp (abs_neighborReceipt_le (hmin k₀) i)).2
            have h2 := hz.1 i
            have h3 := (abs_le.mp (hl i).1).1
            dsimp only [M_B]
            linarith
          have hB_low : z i + h - h / 16 ≤ B_after i := by
            have h1 := (abs_le.mp (hB_after_near i)).1
            dsimp only [B_end] at h1
            linarith
          have hstep_le : u k₀ * (R_i - B_after i) ≤ t * (π k₀ * (R_i - z i)) := by
            have hid : u k₀ * (R_i - B_after i) =
                t * (π k₀ * (R_i - z i)) + (u k₀ - t * π k₀) * (R_i - z i) +
                  u k₀ * (z i - B_after i) := by ring
            rw [hid]
            have hterm1 : (u k₀ - t * π k₀) * (R_i - z i) ≤ (t * u k₀) * M_B := by
              calc (u k₀ - t * π k₀) * (R_i - z i)
                  ≤ (u k₀ - t * π k₀) * M_B := mul_le_mul_of_nonneg_left hRz_le hut_nn
                _ ≤ (t * u k₀) * M_B := mul_le_mul_of_nonneg_right hut_diff hMB_pos.le
            have hterm2 : u k₀ * (z i - B_after i) ≤ u k₀ * (h / 16 - h) :=
              mul_le_mul_of_nonneg_left (by linarith) (hu_pos k₀).le
            have hcomb : (t * u k₀) * M_B + u k₀ * (h / 16 - h) ≤ 0 := by
              have : M_B * t ≤ h / 32 := ht_MB
              nlinarith [hu_pos k₀]
            linarith
          have hrew : (1 - (1 - u k₀)) * R_i + (1 - u k₀) * B_after i =
              B_after i + u k₀ * (R_i - B_after i) := by ring
          rw [hrew]
          linarith [ih_bench_le i]
      · -- 5. `listVarSum`
        change _ ≤ M_var ^ 2 * δ_s * ∑ k ∈ Finset.univ.filter (fun k : Fin K => n ≤ k.1), L_log k
        rw [htb_eq, schedIncList_append, listVarSum_append, hfilt_split,
          Finset.sum_insert hk₀_not, mul_add]
        refine add_le_add ?_ (ih_var i)
        have hBa_abs : |B_after i| ≤ G.payoffBound + 3 := by
          have h1 := hB_after_near i
          have h2 := hz.1 i; have h3 := hz.2 i
          have h4 := (abs_le.mp (hl i).1).1
          dsimp only [B_end] at h1
          rw [abs_le] at h1 ⊢
          constructor <;> linarith
        have hrep_var := listVarSum_schedIncList_replicate_le hx (hmin k₀) (hs_Icc k₀)
          hδ_s_pos (hs_le_δ k₀).2 (hown_iff k₀) (hq_props k₀ hm1).1 (hq_props k₀ hm1).2.1
          (hy_haz k₀) (hy_rew k₀) i hBa_abs m
        refine hrep_var.trans ?_
        have hmq := (hq_props k₀ hm1).2.2.2
        have hnn : 0 ≤ M_var ^ 2 * δ_s := mul_nonneg (sq_nonneg _) hδ_s_pos.le
        dsimp only [M_var] at hnn ⊢
        calc (m : ℝ) * ((3 * G.payoffBound + 4) ^ 2 * δ_s * q_of k₀ m)
            = ((3 * G.payoffBound + 4) ^ 2 * δ_s) * ((m : ℝ) * q_of k₀ m) := by ring
          _ ≤ ((3 * G.payoffBound + 4) ^ 2 * δ_s) * L_log k₀ :=
              mul_le_mul_of_nonneg_left hmq hnn
  -- Instantiate `htail_props` at `r = K` (`K - K = 0`, `tailBlocks K = fullSched`)!
  obtain ⟨hfull_stay, hfull_pay, _, hfull_bench_le, hfull_var⟩ := htail_props K le_rfl
  simp only [tsub_self, hpre_zero, one_mul, hpre_K] at hfull_stay hfull_pay hfull_bench_le hfull_var
  have hall_filt : Finset.univ.filter (fun k : Fin K => 0 ≤ k.1) = Finset.univ := by
    ext k; simp
  simp only [hall_filt] at hfull_pay hfull_bench_le hfull_var
  -- Step 7: Verify every intermediate benchmark `schedBench G s₀ B_end rest i` along ANY suffix
  -- `fullSched = pre ++ (y, owner) :: rest` satisfies `|B_rest i - B_end i| ≤ h / 16`!
  have hsub_mem_blk : ∀ (r : ℕ), r ≤ K →
      ∀ (pre rest : List (MixedRow A s₀ × Option I)) (y : MixedRow A s₀) (owner : Option I),
        tailBlocks r = pre ++ (y, owner) :: rest →
        ∃ (k : Fin K) (r_m : ℕ) (r_tail : ℕ),
          r_tail < r ∧ r_m < m ∧ y = y_blk k ∧ owner = own_blk k ∧
          rest = List.replicate r_m (y_blk k, own_blk k) ++ tailBlocks r_tail := by
    intro r
    induction r with
    | zero => intro _ pre rest y owner h; simp [tailBlocks, concatTailBlocks] at h
    | succ r ihr =>
      intro hr_le pre rest y owner heq
      have hlt : K - (r + 1) < K := by omega
      let k₀ : Fin K := ⟨K - (r + 1), hlt⟩
      have htb_eq :
          tailBlocks (r + 1) = List.replicate m (y_blk k₀, own_blk k₀) ++ tailBlocks r := by
        dsimp only [tailBlocks, concatTailBlocks]
        simp [hlt, k₀, blockSched]
      rw [htb_eq] at heq
      rcases List.append_eq_append_iff.mp heq with ⟨mid, _, h2⟩ | ⟨mid, h1, h2⟩
      · exact ihr (by omega) mid rest y owner h2 |>.elim
          fun k ⟨r_m, r_tail, hrt, hrm, hy, ho, hr⟩ =>
            ⟨k, r_m, r_tail, Nat.lt_succ_of_lt hrt, hrm, hy, ho, hr⟩
      · cases mid with
        | nil =>
          simp only [List.nil_append] at h2
          exact ihr (by omega) [] rest y owner (by simpa using h2.symm) |>.elim
            fun k ⟨r_m, r_tail, hrt, hrm, hy, ho, hr⟩ =>
              ⟨k, r_m, r_tail, Nat.lt_succ_of_lt hrt, hrm, hy, ho, hr⟩
        | cons hd tl =>
          rw [List.cons_append] at h2
          injection h2 with hhd hrest
          have hhd_eq : hd = (y_blk k₀, own_blk k₀) :=
            List.eq_of_mem_replicate (by
              rw [h1]; exact List.mem_append_right _ List.mem_cons_self)
          have hyo : (y, owner) = (y_blk k₀, own_blk k₀) := hhd.trans hhd_eq
          have hy : y = y_blk k₀ := congrArg Prod.fst hyo
          have ho : owner = own_blk k₀ := congrArg Prod.snd hyo
          have hlen_rep : pre.length + 1 + tl.length = m := by
            have := congrArg List.length h1
            simp at this
            omega
          have htl_eq : tl = List.replicate tl.length (y_blk k₀, own_blk k₀) := by
            have hmem : ∀ e ∈ tl, e = (y_blk k₀, own_blk k₀) := fun e he => by
              have : e ∈ List.replicate m (y_blk k₀, own_blk k₀) := by
                rw [h1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
              exact List.eq_of_mem_replicate this
            exact List.eq_replicate_iff.mpr ⟨rfl, hmem⟩
          refine ⟨k₀, tl.length, r, Nat.lt_succ_self r, by omega, hy, ho, ?_⟩
          rw [hrest]
          exact congrArg (· ++ tailBlocks r) htl_eq
  have hbench_every : ∀ (pre rest : List (MixedRow A s₀ × Option I))
      (y : MixedRow A s₀) (owner : Option I),
      fullSched = pre ++ (y, owner) :: rest →
      ∀ i : I,
        |schedBench G s₀ B_end rest i - B_end i| ≤ h / 8 ∧
        |schedBench G s₀ B_end ((y, owner) :: rest) i - B_end i| ≤ h / 8 := by
    intro pre rest y owner heq i
    obtain ⟨k, r_m, r_tail, hrt, hrm, rfl, rfl, rfl⟩ := hsub_mem_blk K le_rfl pre rest y owner heq
    have hba := (htail_props r_tail (by omega)).2.2.1 i
    have hu_sum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin K => K - r_tail ≤ j.1), u j ≤ 2 * t := by
      calc _ ≤ ∑ j : Fin K, u j := Finset.sum_le_univ_sum_of_nonneg fun j => (hu_pos j).le
        _ ≤ ∑ j : Fin K, 2 * t * π j := Finset.sum_le_sum fun j _ => hu_le_2t j
        _ = 2 * t * ∑ j : Fin K, π j := (Finset.mul_sum _ _ _).symm
        _ = 2 * t := by rw [hπ_sum, mul_one]
    have hba_16 : |schedBench G s₀ B_end (tailBlocks r_tail) i - B_end i| ≤ h / 16 :=
      hba.trans (by
        have := mul_le_mul_of_nonneg_left hu_sum_le hMB_pos.le
        linarith [ht_MB])
    have hrep_bound : ∀ l ≤ m,
        |schedBench G s₀ (schedBench G s₀ B_end (tailBlocks r_tail))
            (List.replicate l (y_blk k, own_blk k)) i - B_end i| ≤ h / 8 := by
      intro l hl_m
      rw [schedBench_replicate G s₀ _ (y_blk k) (own_blk k) (hy_haz k) (hy_rew k) l i]
      split_ifs with hown
      · linarith
      · have hq0 := (hq_props k hm1).1
        have hq1 := (hq_props k hm1).2.1
        have hpow_ge : 1 - u k ≤ (1 - q_of k m) ^ l := by
          rw [← (hq_props k hm1).2.2.1]
          exact pow_le_pow_of_le_one (by linarith) (by linarith) hl_m
        have hpow_le : (1 - q_of k m) ^ l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h1mp_le : 1 - (1 - q_of k m) ^ l ≤ u k := by linarith
        have h1mp_nn : 0 ≤ 1 - (1 - q_of k m) ^ l := by linarith
        have huk_le : u k ≤ 2 * t := by
          calc u k ≤ 2 * t * π k := hu_le_2t k
            _ ≤ 2 * t * 1 := mul_le_mul_of_nonneg_left
                ((Finset.single_le_sum (fun j _ => (hπ_pos j).le) (Finset.mem_univ k)).trans
                  hπ_sum.le) (by positivity)
            _ = 2 * t := mul_one _
        have hR_b : |neighborReceipt G s₀ x (J k) (c k) i - B_end i| ≤ M_B := by
          have h1 := abs_neighborReceipt_le (hmin k) i
          have h2 := hz.1 i; have h3 := hz.2 i
          have h4 := (abs_le.mp (hl i).1).1
          dsimp only [B_end, M_B]
          rw [abs_le] at h1 ⊢
          constructor <;> linarith
        have hrew : (1 - (1 - q_of k m) ^ l) * neighborReceipt G s₀ x (J k) (c k) i +
            (1 - q_of k m) ^ l * schedBench G s₀ B_end (tailBlocks r_tail) i - B_end i =
            (1 - (1 - q_of k m) ^ l) * (neighborReceipt G s₀ x (J k) (c k) i - B_end i) +
            (1 - q_of k m) ^ l * (schedBench G s₀ B_end (tailBlocks r_tail) i - B_end i) := by ring
        rw [hrew]
        calc _ ≤ |(1 - (1 - q_of k m) ^ l) * (neighborReceipt G s₀ x (J k) (c k) i - B_end i)| +
                 |(1 - q_of k m) ^ l * (schedBench G s₀ B_end (tailBlocks r_tail) i - B_end i)| :=
              abs_add_le _ _
          _ = (1 - (1 - q_of k m) ^ l) * |neighborReceipt G s₀ x (J k) (c k) i - B_end i| +
                (1 - q_of k m) ^ l * |schedBench G s₀ B_end (tailBlocks r_tail) i - B_end i| := by
              have hpow_nn : 0 ≤ (1 - q_of k m) ^ l := pow_nonneg (by linarith) l
              rw [abs_mul, abs_mul, abs_of_nonneg h1mp_nn, abs_of_nonneg hpow_nn]
          _ ≤ u k * M_B + 1 * (h / 16) := add_le_add
              (mul_le_mul h1mp_le hR_b (abs_nonneg _) (hu_pos k).le)
              (mul_le_mul hpow_le hba_16 (abs_nonneg _) zero_le_one)
          _ ≤ (2 * t) * M_B + h / 16 := by nlinarith [hMB_pos]
          _ ≤ h / 8 := by linarith [ht_MB]
    constructor
    · rw [schedBench_append]
      exact hrep_bound r_m (by omega)
    · rw [← List.cons_append, ← List.replicate_succ, schedBench_append]
      exact hrep_bound (r_m + 1) (by omega)
  -- Step 8: Apply `schedTree_bestResp_bound` to `u_tree := schedTree G s₀ x B_end γ r_suf ...`.
  let u_tree := schedTree G s₀ x B_end γ r_suf fullSched (fun _ => 0)
  let N_tot := fullSched.length + d
  let Δ_suf : I → ℝ := fun i => max (treeBestResp G s₀ r_suf ℓ i d [] - z i - h) 0
  have hresp_u : ∀ i : I,
      treeBestResp G s₀ u_tree ℓ i N_tot [] ≤
        motionMap G s₀ x J c π t z i + h + γ + Δ_suf i := by
    have hbnd := schedTree_bestResp_bound G s₀ ℓ x B_end (γ := γ) d r_suf
      (Δ := Δ_suf) (fun _ => le_max_right _ _)
      (fun i => by
        dsimp [B_end, Δ_suf]
        linarith [le_max_left (treeBestResp G s₀ r_suf ℓ i d [] - z i - h) 0])
      fullSched ?_ (fun _ => 0) (fun _ => hγ_pos.le)
    · intro i
      have h1 := hbnd i
      have h2 := hfull_bench_le i
      dsimp only [B_end, motionMap] at h1 h2 ⊢
      linarith
    · intro pre rest y owner heq i
      obtain ⟨hb_rest, hb_cons⟩ := hbench_every pre rest y owner heq i
      obtain ⟨k, _, _, _, _, rfl, _, _⟩ := hsub_mem_blk K le_rfl pre rest y owner heq
      have hleaf_le := safeLeaf_bestResp_le hx ℓ E (hv i) (rest.length + d)
      have hMi_le : max (ℓ i) (E i) ≤ E i + h / 2 :=
        max_le (by have := hE.1 i; linarith) (by linarith)
      have hB_rest_low : E i + 13 * h / 16 ≤ schedBench G s₀ B_end rest i := by
        have h1 := (abs_le.mp hb_rest).1
        have h2 := (abs_lt.mp (hzE i)).1
        dsimp only [B_end] at h1
        linarith
      have hB_cons_low :
          E i + 13 * h / 16 ≤ schedBench G s₀ B_end ((y_blk k, owner) :: rest) i := by
        have h1 := (abs_le.mp hb_cons).1
        have h2 := (abs_lt.mp (hzE i)).1
        dsimp only [B_end] at h1
        linarith
      refine ⟨by linarith, fun a => ?_⟩
      let M_i := max (ℓ i) (E i)
      have hmono := add_soloScore_mono G s₀ (y_blk k) i a hleaf_le
      have hx_le : M_i + soloScore G s₀ x i a M_i ≤ M_i :=
        add_soloScore_le_of_safe_of_ge hx (hv i) (le_max_right _ _) a
      have hMi_abs : G.payoffBound + |M_i| ≤ M_var := by
        have h1 := (abs_le.mp (hl i).1).1; have h2 := (abs_le.mp (hl i).1).2
        have h3 := hE.1 i; have h4 := hE.2 i
        have hM_abs : |M_i| ≤ G.payoffBound + 1 := by
          dsimp [M_i]; rw [abs_le]; constructor <;> [exact le_trans (by linarith) (le_max_left _ _);
            exact max_le (by linarith) h4]
        dsimp [M_var]; linarith
      have hpert := abs_soloScore_mixSub_sub_le G s₀ x (J k) (c k) (s k) (hs_Icc k) i a M_i
      have hpert_h4 : |soloScore G s₀ (y_blk k) i a M_i - soloScore G s₀ x i a M_i| ≤ h / 4 := by
        refine hpert.trans ?_
        have hs_off : s k ≤ δ_off :=
          (hs_le_δ k).2.trans ((min_le_right _ _).trans (min_le_left _ _))
        calc 2 * (G.payoffBound + |M_i|) * (Fintype.card I : ℝ) * s k
            ≤ 2 * M_var * ((Fintype.card I : ℝ) + 1) * δ_off := by
              have hcard_nn : (0 : ℝ) ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
              have hMv_nn : 0 ≤ M_var := by dsimp [M_var]; positivity
              have h1 : 2 * (G.payoffBound + |M_i|) * (Fintype.card I : ℝ) ≤
                  2 * M_var * ((Fintype.card I : ℝ) + 1) := by nlinarith
              exact mul_le_mul h1 hs_off (hs_le_δ k).1 (by positivity)
          _ = h / 4 := by
              dsimp only [δ_off]
              have hden : 2 * M_var * ((Fintype.card I : ℝ) + 1) ≠ 0 := by
                have : 0 < M_var := by dsimp [M_var]; positivity
                positivity
              exact mul_div_cancel₀ _ hden
      have hpert_up := (abs_le.mp hpert_h4).2
      linarith
  have hpen_u : W * treePenalty G s₀ ℓ (motionMap G s₀ x J c π t z) h N_tot u_tree ≤
      W * treePenalty G s₀ ℓ z h d r_suf + h * t / 2 := by
    have hpen_le : treePenalty G s₀ ℓ (motionMap G s₀ x J c π t z) h N_tot u_tree ≤
        treePenalty G s₀ ℓ z h d r_suf + (Fintype.card I : ℝ) * γ := by
      unfold treePenalty
      have hconst : (Fintype.card I : ℝ) * γ = ∑ _i : I, γ := by simp
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      refine max_le ?_ (by linarith [le_max_right (treeBestResp G s₀ r_suf ℓ i d [] - z i - h) 0])
      have := hresp_u i
      dsimp only [Δ_suf] at this
      linarith
    calc W * treePenalty G s₀ ℓ (motionMap G s₀ x J c π t z) h N_tot u_tree
        ≤ W * (treePenalty G s₀ ℓ z h d r_suf + (Fintype.card I : ℝ) * γ) :=
          mul_le_mul_of_nonneg_left hpen_le hW
      _ = W * treePenalty G s₀ ℓ z h d r_suf + W * ((Fintype.card I : ℝ) * γ) := mul_add _ _ _
      _ ≤ W * treePenalty G s₀ ℓ z h d r_suf + h * t / 2 := by linarith
  -- Step 9: Apply `schedTree_compliance_diff_le` + `listExceedProb_zero_le` to bound `treeBase`!
  have hown_nonpos : ∀ (pre rest : List (MixedRow A s₀ × Option I))
      (y : MixedRow A s₀) (i : I),
      fullSched = pre ++ (y, some i) :: rest →
      ∀ a : A s₀ i, 0 < (y i).pmf a →
        soloScore G s₀ y i a (schedBench G s₀ B_end rest i) ≤ 0 := by
    intro pre rest y i heq a ha_pos
    obtain ⟨hb_rest, _⟩ := hbench_every pre rest y (some i) heq i
    obtain ⟨k, _, _, _, _, rfl, hown_eq, _⟩ := hsub_mem_blk K le_rfl pre rest y (some i) heq
    have hJk : J k = {i} := (hown_iff k i).mp hown_eq.symm
    have hsolo_eq : soloRow (y_blk k) i a = soloRow x i a := by
      funext j
      unfold soloRow
      by_cases hji : j = i
      · subst hji; simp
      · simp only [Function.update_of_ne hji]
        dsimp only [y_blk, mixSub]
        have hjnot : j ∉ J k := by rw [hJk]; simp [hji]
        simp [hjnot]
    have hsc_eq : soloScore G s₀ (y_blk k) i a (schedBench G s₀ B_end rest i) =
        soloScore G s₀ x i a (schedBench G s₀ B_end rest i) := by
      unfold soloScore; rw [hsolo_eq]
    rw [hsc_eq]
    have hEi_lt_B : E i ≤ schedBench G s₀ B_end rest i := by
      have h1 := (abs_le.mp hb_rest).1
      have h2 := (abs_lt.mp (hzE i)).1
      dsimp only [B_end] at h1
      linarith
    have ha_cases : 0 < (x i).pmf a ∨ a = c k i := by
      by_contra! hboth
      have hiJ : i ∈ J k := by rw [hJk]; simp
      have hne_ca : c k i ≠ a := Ne.symm hboth.2
      classical
      simp only [y_blk, mixSub, hiJ, ↓reduceIte, rareSwitch, Function.update_self,
        FinDist.pure, hne_ca, mul_zero, add_zero] at ha_pos
      have hx0 : (x i).pmf a = 0 := le_antisymm hboth.1 ((x i).nonneg a)
      rw [hx0, mul_zero] at ha_pos
      exact lt_irrefl 0 ha_pos
    rcases ha_cases with hsupp | rfl
    · have hsh0 := soloHazard_eq_zero_of_isSafeProduct_of_pos hx hsupp
      have hrew := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x i a) i
      change |soloExitReward G s₀ x i a| ≤ soloHazard G s₀ x i a * G.payoffBound at hrew
      rw [hsh0, zero_mul, abs_nonpos_iff] at hrew
      rw [soloScore_eq_sub, hrew, hsh0]; linarith
    · have htie_k := htie k i hJk
      unfold neighborReceipt at htie_k
      rw [hJk, replaceSub_singleton] at htie_k
      have hp_k : 0 < soloHazard G s₀ x i (c k i) := by
        have := (hmin k).pos_hazard
        rwa [hJk, replaceSub_singleton] at this
      have hrew_eq : soloExitReward G s₀ x i (c k i) = soloHazard G s₀ x i (c k i) * E i := by
        have := (div_eq_iff hp_k.ne').mp htie_k
        unfold soloExitReward
        linarith
      rw [soloScore_eq_sub, hrew_eq]
      nlinarith
  obtain ⟨hstay_diff, hpay_diff⟩ := schedTree_compliance_diff_le hx (fun i => (hl i).1)
    B_end γ d r_suf fullSched hown_nonpos (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)
  let errCross : ℝ := ∑ i : I, listExceedProb γ (schedIncList G s₀ B_end i fullSched) 0
  have herr_small : (1 + 2 * G.payoffBound * (Fintype.card I : ℝ)) * errCross ≤ h * t / 2 := by
    have herr_le : errCross ≤ ((Fintype.card I : ℝ) * (M_var ^ 2 * δ_s * logSum)) / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ_pos), Finset.sum_mul]
      calc ∑ i : I, listExceedProb γ (schedIncList G s₀ B_end i fullSched) 0 * γ ^ 2
          ≤ ∑ _i : I, M_var ^ 2 * δ_s * logSum := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := listExceedProb_zero_le hγ_pos (schedIncList G s₀ B_end i fullSched)
              (schedIncList_mean_zero G s₀ B_end i fullSched)
            exact ((le_div_iff₀ (sq_pos_of_pos hγ_pos)).mp h1).trans (hfull_var i)
        _ = (Fintype.card I : ℝ) * (M_var ^ 2 * δ_s * logSum) := by simp
    have hδ_v : δ_s ≤ δ_var := (min_le_right _ _).trans (min_le_right _ _)
    have hMv_pos : 0 < M_var := by dsimp [M_var]; positivity
    calc (1 + 2 * G.payoffBound * (Fintype.card I : ℝ)) * errCross
        ≤ (1 + 2 * G.payoffBound * (Fintype.card I : ℝ) + 1) *
            (((Fintype.card I : ℝ) + 1) * (M_var ^ 2 * δ_var * logSum) / γ ^ 2) := by
          have h1 :
              errCross ≤ ((Fintype.card I : ℝ) + 1) * (M_var ^ 2 * δ_var * logSum) / γ ^ 2 := by
            refine herr_le.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg γ))
            have hA : (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ) + 1 := by linarith
            have hB : M_var ^ 2 * δ_s * logSum ≤ M_var ^ 2 * δ_var * logSum :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hδ_v (sq_nonneg _)) hlogSum_pos.le
            exact mul_le_mul hA hB (by positivity) (by positivity)
          have herr_nn : 0 ≤ errCross :=
            Finset.sum_nonneg fun i _ => listExceedProb_nonneg _ _ _
          exact mul_le_mul (by linarith) h1 herr_nn (by positivity)
      _ = h * t / 2 := by
          let D1 : ℝ := 1 + 2 * G.payoffBound * (Fintype.card I : ℝ) + 1
          let D2 : ℝ := ((Fintype.card I : ℝ) + 1) * M_var ^ 2 * logSum
          have hγ_ne : γ ^ 2 ≠ 0 := (sq_pos_of_pos hγ_pos).ne'
          have hD1 : D1 ≠ 0 := by dsimp [D1]; positivity
          have hD2 : D2 ≠ 0 := by dsimp [D2]; positivity
          change D1 * (((Fintype.card I : ℝ) + 1) *
            (M_var ^ 2 * ((h * t / 2) * γ ^ 2 / (D1 * D2)) * logSum) / γ ^ 2) = h * t / 2
          have hnum : ((Fintype.card I : ℝ) + 1) *
              (M_var ^ 2 * ((h * t / 2) * γ ^ 2 / (D1 * D2)) * logSum) =
              D2 * ((h * t / 2) * γ ^ 2 / (D1 * D2)) := by dsimp [D2]; ring
          have h1 : D2 * ((h * t / 2) * γ ^ 2 / (D1 * D2)) = (h * t / 2) * γ ^ 2 / D1 := by
            rw [← mul_div_assoc, mul_comm D1 D2, mul_div_mul_left _ _ hD2]
          rw [hnum, h1, div_right_comm _ D1 (γ ^ 2),
            mul_div_cancel_right₀ _ hγ_ne, mul_div_cancel₀ _ hD1]
  -- Compare `treeBase` of `u_tree` at `Y_t(z)` vs `unflaggedTree` at `Y_t(z)`:
  let Yz := motionMap G s₀ x J c π t z
  have hbase_unflagged : treeBase G s₀ ℓ Yz N_tot (unflaggedTree r_suf fullSched) ≤
      (1 - t) * treeBase G s₀ ℓ z d r_suf + t * (h / 16) := by
    unfold treeBase
    rw [hfull_stay]
    have hpay_sum : ∑ i : I, |treePayoff G s₀ (unflaggedTree r_suf fullSched) ℓ i N_tot [] - Yz i| ≤
        (1 - t) * (∑ i : I, |treePayoff G s₀ r_suf ℓ i d [] - z i|) + t * (h / 16) := by
      -- For each `i`, `U'_i - Yz_i = (1 - t)(U_i - z_i) + t * (∑_{J_k = {i}} π_k) * (E_i - z_i)`!
      let ownWeight : I → ℝ := fun i =>
        ∑ k : Fin K, if J k = {i} then π k else 0
      have hown_nn : ∀ i, 0 ≤ ownWeight i := fun i =>
        Finset.sum_nonneg fun k _ => by split_ifs <;> [exact (hπ_pos k).le; exact le_rfl]
      have hown_sum_le : ∑ i : I, ownWeight i ≤ 1 := by
        dsimp only [ownWeight]
        rw [Finset.sum_comm]
        calc ∑ k : Fin K, ∑ i : I, (if J k = {i} then π k else 0)
            ≤ ∑ k : Fin K, π k := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hex : ∃ i : I, J k = {i}
              · obtain ⟨i₀, hi₀⟩ := hex
                rw [Finset.sum_eq_single i₀]
                · simp [hi₀]
                · intro j _ hji
                  have hne : J k ≠ {j} :=
                    fun h => hji (Finset.singleton_injective (h.symm.trans hi₀))
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · push Not at hex
                rw [Finset.sum_eq_zero fun i _ => by simp [hex i]]
                exact (hπ_pos k).le
          _ = 1 := hπ_sum
      calc ∑ i : I, |treePayoff G s₀ (unflaggedTree r_suf fullSched) ℓ i N_tot [] - Yz i|
          ≤ ∑ i : I, ((1 - t) * |treePayoff G s₀ r_suf ℓ i d [] - z i| +
              t * ownWeight i * (h / 16)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hid : treePayoff G s₀ (unflaggedTree r_suf fullSched) ℓ i N_tot [] - Yz i =
                (1 - t) * (treePayoff G s₀ r_suf ℓ i d [] - z i) +
                  t * ownWeight i * (E i - z i) := by
              rw [hfull_pay i]
              dsimp only [Yz, motionMap, ownWeight]
              have htz : t * z i = t * ∑ k : Fin K, π k * z i := by
                rw [← Finset.sum_mul, hπ_sum, one_mul]
              have hdiff_k : (t * ∑ k : Fin K, π k * neighborReceipt G s₀ x (J k) (c k) i) -
                  (t * ∑ k : Fin K, π k * z i) -
                  t * ∑ k : Fin K, (if J k = {i} then 0
                    else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)) =
                  t * (∑ k : Fin K, if J k = {i} then π k else 0) * (E i - z i) := by
                have hfac : (t * ∑ k : Fin K, π k * neighborReceipt G s₀ x (J k) (c k) i) -
                    (t * ∑ k : Fin K, π k * z i) -
                    t * ∑ k : Fin K, (if J k = {i} then 0
                      else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)) =
                    t * ((∑ k : Fin K, π k * neighborReceipt G s₀ x (J k) (c k) i) -
                      (∑ k : Fin K, π k * z i) -
                      ∑ k : Fin K, (if J k = {i} then 0
                        else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i))) := by ring
                rw [hfac, mul_assoc t _ (E i - z i), Finset.sum_mul,
                  ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                congr 1
                refine Finset.sum_congr rfl fun k _ => ?_
                split_ifs with hJk
                · rw [htie k i hJk]; ring
                · ring
              rw [← htz] at hdiff_k
              linarith [hdiff_k]
            rw [hid]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by linarith)]
            · rw [abs_mul, abs_mul, abs_of_nonneg ht0.le, abs_of_nonneg (hown_nn i), abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hzE i).le (mul_nonneg ht0.le (hown_nn i))
        _ = (1 - t) * (∑ i : I, |treePayoff G s₀ r_suf ℓ i d [] - z i|) +
              t * (∑ i : I, ownWeight i) * (h / 16) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            simp_rw [mul_assoc t _ (h / 16), ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ (1 - t) * (∑ i : I, |treePayoff G s₀ r_suf ℓ i d [] - z i|) + t * (h / 16) := by
            have : (∑ i : I, ownWeight i) * (h / 16) ≤ 1 * (h / 16) :=
              mul_le_mul_of_nonneg_right hown_sum_le (by positivity)
            nlinarith
    linarith
  have hbase_u : treeBase G s₀ ℓ Yz N_tot u_tree ≤
      treeBase G s₀ ℓ Yz N_tot (unflaggedTree r_suf fullSched) +
        (1 + 2 * G.payoffBound * (Fintype.card I : ℝ)) * errCross := by
    unfold treeBase
    have h1 : treeStayProb G s₀ u_tree N_tot [] ≤
        treeStayProb G s₀ (unflaggedTree r_suf fullSched) N_tot [] + errCross := by
      linarith [(abs_le.mp hstay_diff).2]
    have h2 : ∑ i : I, |treePayoff G s₀ u_tree ℓ i N_tot [] - Yz i| ≤
        (∑ i : I, |treePayoff G s₀ (unflaggedTree r_suf fullSched) ℓ i N_tot [] - Yz i|) +
          2 * G.payoffBound * (Fintype.card I : ℝ) * errCross := by
      have hconst : 2 * G.payoffBound * (Fintype.card I : ℝ) * errCross =
          ∑ _i : I, 2 * G.payoffBound * errCross := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have htri := abs_sub_le (treePayoff G s₀ u_tree ℓ i N_tot [])
        (treePayoff G s₀ (unflaggedTree r_suf fullSched) ℓ i N_tot []) (Yz i)
      linarith [hpay_diff i]
    linarith
  -- Step 10: Assemble total `treeCost` and conclude `treePrice Yz ≤ treePrice z - h * t`!
  have hprice_le := treePrice_le_cost G s₀ ℓ Yz h hW N_tot u_tree
  unfold treeCost at hprice_le hcost_lt
  change treeBase G s₀ ℓ z d r_suf + W * treePenalty G s₀ ℓ z h d r_suf <
    treePrice G s₀ ℓ z h W + h * t / 2 at hcost_lt
  change W * treePenalty G s₀ ℓ Yz h N_tot u_tree ≤
    W * treePenalty G s₀ ℓ z h d r_suf + h * t / 2 at hpen_u
  change treePrice G s₀ ℓ Yz h W ≤ treePrice G s₀ ℓ z h W - h * t
  have h_gap_dec : (1 - t) * treeBase G s₀ ℓ z d r_suf + t * (h / 16) ≤
      treeBase G s₀ ℓ z d r_suf - (63 / 16) * (h * t) := by
    nlinarith [hbase_4h]
  have hht_pos : 0 < h * t := mul_pos hh ht0
  linarith

/-- **Cardozo Lemma 2 Regularity Corollary (`lemma_motion_regular`):**
If the expected neighbor receipt respects every binding floor `E i = ℓ i - h / 2`, then `E` is
regular (`PriceDescentAt`), and we obtain the explicit continuous motion `Y`. -/
theorem lemma_motion_regular_with_map
    {G : Game A} {s₀ : S} {ℓ E : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hE : E ∈ priceBox G ℓ h)
    {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (E i))
    {K : ℕ} (hK : 1 ≤ K)
    (J : Fin K → Finset I) (c : Fin K → JointAction A s₀) (π : Fin K → ℝ)
    (hmin : ∀ k, IsMinimalNeighbor G s₀ x (J k) (c k))
    (hπ_pos : ∀ k, 0 < π k) (hπ_sum : ∑ k : Fin K, π k = 1)
    (htie : ∀ k i, J k = {i} → neighborReceipt G s₀ x (J k) (c k) i = E i)
    (hfloor : ∀ i, E i = ℓ i - h / 2 →
      ℓ i - h / 2 ≤ ∑ k : Fin K, π k * neighborReceipt G s₀ x (J k) (c k) i) :
    ∃ (U : Set (I → ℝ)) (τ : ℝ),
      IsOpen U ∧ E ∈ U ∧ 0 < τ ∧ τ ≤ motionStepScale G h ∧
      Continuous (fun p : (I → ℝ) × ℝ => motionMap G s₀ x J c π p.2 p.1) ∧
      ∀ z ∈ priceBox G ℓ h ∩ U,
        motionMap G s₀ x J c π 0 z = z ∧
        ∀ t ∈ Set.Ioc 0 τ,
          motionMap G s₀ x J c π t z ∈ priceBox G ℓ h ∧
          treePrice G s₀ ℓ (motionMap G s₀ x J c π t z) h W ≤
            treePrice G s₀ ℓ z h W - h * t := by
  classical
  have hB_nn := G.payoffBound_nonneg
  let F : I → ℝ := fun i => ℓ i - h / 2
  let M_B : ℝ := 2 * G.payoffBound + 2
  have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
  -- Positive slack on non-binding floors:
  let nonBind : Finset I := Finset.univ.filter fun i => F i < E i
  let slack : ℝ := if hne : nonBind.Nonempty then
      nonBind.inf' hne (fun i => (E i - F i) / 2)
    else h
  have hslack_pos : 0 < slack := by
    dsimp only [slack]
    split_ifs with hne
    · refine (Finset.lt_inf'_iff _).mpr fun i hi => ?_
      have hlt := (Finset.mem_filter.mp hi).2
      linarith
    · exact hh
  let rad : ℝ := min (h / 16) slack
  have hrad_pos : 0 < rad := lt_min (by linarith) hslack_pos
  let U : Set (I → ℝ) := {z | ∀ i : I, |z i - E i| < rad}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : I, {z : I → ℝ | |z i - E i| < rad} := by ext z; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hEU : E ∈ U := fun i => by simp [hrad_pos]
  let τ : ℝ := min (motionStepScale G h) (slack / M_B)
  have hτ_pos : 0 < τ := lt_min (motionStepScale_pos G hh) (div_pos hslack_pos hMB_pos)
  have hY_cont : Continuous (fun p : (I → ℝ) × ℝ => motionMap G s₀ x J c π p.2 p.1) := by
    refine continuous_pi fun i => ?_
    dsimp only [motionMap]
    refine ((continuous_apply i).comp continuous_fst).add
      (continuous_snd.mul (continuous_finsetSum _ fun k _ => ?_))
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (continuous_const.sub ((continuous_apply i).comp continuous_fst))
  refine ⟨U, τ, hU_open, hEU, hτ_pos, min_le_left _ _, hY_cont, ?_⟩
  rintro z ⟨hz, hzU⟩
  refine ⟨by funext i; simp [motionMap], fun t ⟨ht0, htτ⟩ => ?_⟩
  have ht_ms : t ≤ motionStepScale G h := htτ.trans (min_le_left _ _)
  have ht1 : t < 1 := (ht_ms.trans_lt (motionStepScale_lt_half G hh hsmall)).trans (by norm_num)
  -- Check `motionMap G s₀ x J c π t z ∈ priceBox G ℓ h`:
  have hY_in : motionMap G s₀ x J c π t z ∈ priceBox G ℓ h := by
    let α : I → ℝ := fun i => ∑ k : Fin K, if J k = {i} then 0 else π k
    have hα_bnds : ∀ i, 0 ≤ α i ∧ α i ≤ 1 := fun i => by
      refine ⟨Finset.sum_nonneg fun k _ => by split_ifs <;> [exact le_rfl; exact (hπ_pos k).le], ?_⟩
      calc α i ≤ ∑ k : Fin K, π k := Finset.sum_le_sum fun k _ => by
            split_ifs <;> [exact (hπ_pos k).le; exact le_rfl]
        _ = 1 := hπ_sum
    constructor
    · -- Lower bound `F i ≤ motionMap t z i`:
      intro i
      change F i ≤ motionMap G s₀ x J c π t z i
      rcases eq_or_lt_of_le (hE.1 i) with hbind | hnbind
      · -- Binding floor `E i = F i`:
        have hsum_ret : 0 ≤ ∑ k : Fin K, (if J k = {i} then 0
            else π k * (neighborReceipt G s₀ x (J k) (c k) i - F i)) := by
          have htot : ∑ k : Fin K, π k * (neighborReceipt G s₀ x (J k) (c k) i - F i) =
              ∑ k : Fin K, (if J k = {i} then 0
                else π k * (neighborReceipt G s₀ x (J k) (c k) i - F i)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hJk
            · rw [htie k i hJk, ← hbind, sub_self, mul_zero]
            · rfl
          rw [← htot]
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul, sub_nonneg]
          exact hfloor i hbind.symm
        have hid : motionMap G s₀ x J c π t z i - F i =
            (1 - t * α i) * (z i - F i) +
              t * ∑ k : Fin K, (if J k = {i} then 0
                else π k * (neighborReceipt G s₀ x (J k) (c k) i - F i)) := by
          have hsum_eq : ∑ k : Fin K, (if J k = {i} then (0 : ℝ)
              else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)) =
              (∑ k : Fin K, if J k = {i} then 0
                else π k * (neighborReceipt G s₀ x (J k) (c k) i - F i)) -
              α i * (z i - F i) := by
            dsimp only [α]
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
          dsimp only [motionMap]
          rw [hsum_eq]
          ring
        have h1tα : 0 ≤ 1 - t * α i := by nlinarith [(hα_bnds i).2]
        have hzf : 0 ≤ z i - F i := sub_nonneg.mpr (hz.1 i)
        linarith [mul_nonneg h1tα hzf, mul_nonneg ht0.le hsum_ret]
      · -- Non-binding floor `F i < E i`:
        have hi_nb : i ∈ nonBind := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnbind⟩
        have hne : nonBind.Nonempty := ⟨i, hi_nb⟩
        have hsl_le : slack ≤ (E i - F i) / 2 := by
          dsimp only [slack]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le _ hi_nb
        have hz_low : F i + slack ≤ z i := by
          have h1 := (abs_lt.mp ((hzU i).trans_le (min_le_right _ _))).1
          linarith
        have hstep_abs : |t * ∑ k : Fin K, if J k = {i} then 0
            else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)| ≤ slack := by
          rw [abs_mul, abs_of_nonneg ht0.le]
          have hsum_le : |∑ k : Fin K, if J k = {i} then 0
              else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)| ≤ M_B := by
            calc _ ≤ ∑ k : Fin K, |if J k = {i} then 0
                      else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin K, π k * M_B := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  split_ifs
                  · rw [abs_zero]; exact mul_nonneg (hπ_pos k).le hMB_pos.le
                  · rw [abs_mul, abs_of_nonneg (hπ_pos k).le]
                    refine mul_le_mul_of_nonneg_left ?_ (hπ_pos k).le
                    have h1 := abs_neighborReceipt_le (hmin k) i
                    have h2 := hz.1 i; have h3 := hz.2 i
                    have h4 := (abs_le.mp (hl i).1).1
                    dsimp only [M_B]
                    rw [abs_le] at h1 ⊢
                    constructor <;> linarith
              _ = M_B := by rw [← Finset.sum_mul, hπ_sum, one_mul]
          calc t * _ ≤ (slack / M_B) * M_B :=
                mul_le_mul (htτ.trans (min_le_right _ _)) hsum_le (abs_nonneg _)
                  (div_pos hslack_pos hMB_pos).le
            _ = slack := div_mul_cancel₀ _ hMB_pos.ne'
        dsimp only [motionMap]
        linarith [(abs_le.mp hstep_abs).1]
    · -- Upper bound `motionMap t z i ≤ G.payoffBound + 1`:
      intro i
      change motionMap G s₀ x J c π t z i ≤ G.payoffBound + 1
      have hceil : z i ≤ G.payoffBound + 1 := hz.2 i
      have hid : (G.payoffBound + 1) - motionMap G s₀ x J c π t z i =
          (1 - t * α i) * ((G.payoffBound + 1) - z i) +
            t * ∑ k : Fin K, (if J k = {i} then 0
              else π k * ((G.payoffBound + 1) - neighborReceipt G s₀ x (J k) (c k) i)) := by
        have hsum_eq : ∑ k : Fin K, (if J k = {i} then (0 : ℝ)
            else π k * (neighborReceipt G s₀ x (J k) (c k) i - z i)) =
            α i * ((G.payoffBound + 1) - z i) -
            ∑ k : Fin K, (if J k = {i} then 0
              else π k * ((G.payoffBound + 1) - neighborReceipt G s₀ x (J k) (c k) i)) := by
          dsimp only [α]
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        dsimp only [motionMap]
        rw [hsum_eq]
        ring
      have h1tα : 0 ≤ 1 - t * α i := by nlinarith [(hα_bnds i).2]
      have hsum_nn : 0 ≤ ∑ k : Fin K, (if J k = {i} then 0
          else π k * ((G.payoffBound + 1) - neighborReceipt G s₀ x (J k) (c k) i)) := by
        refine Finset.sum_nonneg fun k _ => ?_
        split_ifs
        · exact le_rfl
        · refine mul_nonneg (hπ_pos k).le ?_
          have h1 := (abs_le.mp (abs_neighborReceipt_le (hmin k) i)).2
          linarith
      have hnn := add_nonneg (mul_nonneg h1tα (sub_nonneg.mpr hceil))
        (mul_nonneg ht0.le hsum_nn)
      linarith
  refine ⟨hY_in, lemma_motion_descent hl hh hsmall gap hW hw hE hx hv hK J c π hmin
    hπ_pos hπ_sum htie hz (fun i => (hzU i).trans_le (min_le_left _ _)) ht0 ht_ms hY_in⟩

theorem lemma_motion_regular
    {G : Game A} {s₀ : S} {ℓ E : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hE : E ∈ priceBox G ℓ h)
    {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (E i))
    {K : ℕ} (hK : 1 ≤ K)
    (J : Fin K → Finset I) (c : Fin K → JointAction A s₀) (π : Fin K → ℝ)
    (hmin : ∀ k, IsMinimalNeighbor G s₀ x (J k) (c k))
    (hπ_pos : ∀ k, 0 < π k) (hπ_sum : ∑ k : Fin K, π k = 1)
    (htie : ∀ k i, J k = {i} → neighborReceipt G s₀ x (J k) (c k) i = E i)
    (hfloor : ∀ i, E i = ℓ i - h / 2 →
      ℓ i - h / 2 ≤ ∑ k : Fin K, π k * neighborReceipt G s₀ x (J k) (c k) i) :
    PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) E := by
  obtain ⟨U, τ, hUo, hEU, hτ, _, hYc, hspec⟩ :=
    lemma_motion_regular_with_map hl hh hsmall gap hW hw hE hx hv hK J c π
      hmin hπ_pos hπ_sum htie hfloor
  refine ⟨U, hUo, hEU, τ, hτ, fun p => motionMap G s₀ x J c π p.2 p.1, hYc, fun z hz => ?_⟩
  obtain ⟨h0, hstep⟩ := hspec z hz
  exact ⟨h0, fun t ht => ⟨(hstep t ht).1, by linarith [(hstep t ht).2, mul_pos hh ht.1]⟩⟩

private lemma tendsto_sum_finset {α β : Type*} [DecidableEq β] {l : Filter α}
    (s : Finset β) {f : β → α → ℝ} {g : β → ℝ}
    (h : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun a => ∑ b ∈ s, f b a) l (nhds (∑ b ∈ s, g b)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s₀ hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s₀)).add
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private lemma tendsto_prod_finset {α β : Type*} [DecidableEq β] {l : Filter α}
    (s : Finset β) {f : β → α → ℝ} {g : β → ℝ}
    (h : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun a => ∏ b ∈ s, f b a) l (nhds (∏ b ∈ s, g b)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s₀ hb ih =>
    simp_rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s₀)).mul
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private lemma finset_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s₀ ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s₀)
    have hs0 : 0 ≤ ∏ i ∈ s₀, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s₀, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- **Cardozo Section 3.1, Lemma 3 (`lemma_limit_regular`):**
A sequence `xSeq → x` of positive-hazard products whose conditional receipts asymptotically respect
all binding floors at `E` and whose non-negligible positive-hazard singletons pay their owners
`E i` forces `E` to be regular (`PriceDescentAt`). -/
theorem lemma_limit_regular
    {G : Game A} {s₀ : S} {ℓ E : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hE : E ∈ priceBox G ℓ h)
    {x : MixedRow A s₀} (hx : IsSafeProduct G s₀ x)
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (E i))
    (xSeq : ℕ → MixedRow A s₀)
    (htend : ∀ i a, Tendsto (fun n => (xSeq n i).pmf a) atTop (nhds ((x i).pmf a)))
    (hq_pos : ∀ n, 0 < hazard G s₀ (xSeq n))
    (hfloor : ∀ i, E i = ℓ i - h / 2 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, hazard G s₀ (xSeq n) * (ℓ i - h / 2 - ε) ≤
        expectedExitReward G s₀ (xSeq n) i)
    (howner : ∀ i a, 0 < soloHazard G s₀ x i a →
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ᶠ n in atTop, c₀ * hazard G s₀ (xSeq n) ≤ (xSeq n i).pmf a) →
      soloScore G s₀ x i a (E i) = 0) :
    PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) E := by
  classical
  -- Classify every joint action `b : JointAction A s₀` by its outside-support subset `Out b`
  -- and canonicalized outside action profile `canonAct (Out b) b`.
  let outSet (b : JointAction A s₀) : Finset I :=
    Finset.univ.filter fun i => (x i).pmf (b i) = 0
  let canonAct (T : Finset I) (b : JointAction A s₀) : JointAction A s₀ :=
    fun i => if i ∈ T then b i else defaultJointAction s₀ i
  let Idx := Finset I × JointAction A s₀
  let idxOf (b : JointAction A s₀) : Idx := (outSet b, canonAct (outSet b) b)
  let bucket (p : Idx) : Finset (JointAction A s₀) :=
    Finset.univ.filter fun b => idxOf b = p
  -- Note `bucket p` exists when `p.2 = canonAct p.1 p.2` and `∀ i ∈ p.1, (x i).pmf (p.2 i) = 0`.
  -- For any `p = (T, c)` and `n`, decompose `∑_{b ∈ bucket p} (∏ i, xSeq n i (b i)) * f b`
  -- as `(∏ i ∈ T, xSeq n i (c i)) * H_n(p, f)`!
  let outProd (n : ℕ) (p : Idx) : ℝ := ∏ i ∈ p.1, (xSeq n i).pmf (p.2 i)
  let inSum (n : ℕ) (p : Idx) (f : JointAction A s₀ → ℝ) : ℝ :=
    ∑ b ∈ bucket p, (∏ i ∈ Finset.univ \ p.1, (xSeq n i).pmf (b i)) * f b
  have hbucket_prod : ∀ (n : ℕ) (p : Idx) (f : JointAction A s₀ → ℝ),
      ∑ b ∈ bucket p, (FinDist.productD (xSeq n)).pmf b * f b =
        outProd n p * inSum n p f := by
    intro n p f
    dsimp only [outProd, inSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbp : idxOf b = p := (Finset.mem_filter.mp hb).2
    have hT : outSet b = p.1 := congrArg Prod.fst hbp
    have hc : canonAct (outSet b) b = p.2 := congrArg Prod.snd hbp
    have hprod_split : (FinDist.productD (xSeq n)).pmf b =
        (∏ i ∈ p.1, (xSeq n i).pmf (p.2 i)) *
          (∏ i ∈ Finset.univ \ p.1, (xSeq n i).pmf (b i)) := by
      unfold FinDist.productD
      dsimp only
      rw [← Finset.prod_sdiff (Finset.subset_univ p.1), mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiT : i ∈ outSet b := hT ▸ hi
      have hbi : b i = p.2 i := by
        have := congrFun hc i
        simpa [canonAct, hiT] using this
      rw [hbi]
    rw [hprod_split, mul_assoc]
  -- Key limit of `inSum n p f` as `n → ∞` when `p` is valid (`∀ i ∈ p.1, (x i).pmf (p.2 i) = 0`
  -- and `p.2 = canonAct p.1 p.2`): equals `(FinDist.productD (replaceSub x p.1 p.2)).expect f`!
  let valid (p : Idx) : Prop :=
    (∀ i ∈ p.1, (x i).pmf (p.2 i) = 0) ∧ p.2 = canonAct p.1 p.2
  have hinSum_lim : ∀ (p : Idx), valid p → ∀ (f : JointAction A s₀ → ℝ),
      Tendsto (fun n => inSum n p f) atTop
        (nhds ((FinDist.productD (replaceSub x p.1 p.2)).expect f)) := by
    intro p ⟨hzero_p, hcanon_p⟩ f
    have hlim_val : (FinDist.productD (replaceSub x p.1 p.2)).expect f =
        ∑ b ∈ bucket p, (∏ i ∈ Finset.univ \ p.1, (x i).pmf (b i)) * f b := by
      unfold FinDist.expect
      refine (Finset.sum_subset (Finset.subset_univ (bucket p)) fun b _ hbnot => ?_).symm.trans
        (Finset.sum_congr rfl fun b hb => ?_)
      · have hne : idxOf b ≠ p := fun h => hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
        by_cases hex1 : ∃ i ∈ p.1, b i ≠ p.2 i
        · obtain ⟨i, hi1, hne_b⟩ := hex1
          unfold FinDist.productD
          dsimp only
          rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
          have hne_pb : p.2 i ≠ b i := Ne.symm hne_b
          classical
          simp [replaceSub, hi1, FinDist.pure, hne_pb]
        · push Not at hex1
          have hex2 : ∃ i ∉ p.1, (x i).pmf (b i) = 0 := by
            by_contra! hall
            apply hne
            have hT : outSet b = p.1 := by
              ext i
              simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi1 : i ∈ p.1
              · simp [hi1, hex1 i hi1, hzero_p i hi1]
              · exact ⟨fun h0 => absurd h0 (hall i hi1), fun h => absurd h hi1⟩
            refine Prod.ext hT ?_
            funext i
            dsimp only [idxOf]
            rw [hT]
            conv_rhs => rw [hcanon_p]
            by_cases hi1 : i ∈ p.1
            · simp [canonAct, hi1, hex1 i hi1]
            · simp [canonAct, hi1]
          obtain ⟨i, hi1, hx0⟩ := hex2
          unfold FinDist.productD
          dsimp only
          rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
          simp [replaceSub, hi1, hx0]
      · congr 1
        unfold FinDist.productD
        dsimp only
        rw [← Finset.prod_sdiff (Finset.subset_univ p.1)]
        have hp1_one : ∏ i ∈ p.1, (replaceSub x p.1 p.2 i).pmf (b i) = 1 := by
          have hbp := (Finset.mem_filter.mp hb).2
          have hT : outSet b = p.1 := congrArg Prod.fst hbp
          have hc : canonAct (outSet b) b = p.2 := congrArg Prod.snd hbp
          refine Finset.prod_eq_one fun i hi => ?_
          have hiT : i ∈ outSet b := hT ▸ hi
          have hbi : b i = p.2 i := by
            have := congrFun hc i
            simpa [canonAct, hiT] using this
          classical
          simp [replaceSub, hi, FinDist.pure, hbi]
        rw [hp1_one, mul_one]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi_not : i ∉ p.1 := (Finset.mem_sdiff.mp hi).2
        simp [replaceSub, hi_not]
    rw [hlim_val]
    dsimp only [inSum]
    exact tendsto_sum_finset _ fun b _ =>
      (tendsto_prod_finset _ fun i _ => htend i (b i)).mul tendsto_const_nhds
  -- If `hazard G s₀ (replaceSub x p.1 p.2) = 0` (or `¬ valid p`), `inSum n p (exitProb G s₀) = 0`
  -- for ALL `n`!
  have hinSum_zero : ∀ (p : Idx),
      (¬ valid p ∨ hazard G s₀ (replaceSub x p.1 p.2) = 0) →
      ∀ n : ℕ, inSum n p (exitProb G s₀) = 0 ∧
        ∀ i : I, inSum n p (exitReward G s₀ i) = 0 := by
    intro p hbad n
    have hbucket_exit0 : ∀ b ∈ bucket p, exitProb G s₀ b = 0 := by
      intro b hb
      have hbp := (Finset.mem_filter.mp hb).2
      have hT : outSet b = p.1 := congrArg Prod.fst hbp
      have hc : canonAct (outSet b) b = p.2 := congrArg Prod.snd hbp
      have hval_p : valid p := by
        refine ⟨fun i hi => ?_, ?_⟩
        · have hiT : i ∈ outSet b := hT ▸ hi
          have hbi : b i = p.2 i := by have := congrFun hc i; simpa [canonAct, hiT] using this
          rw [← hbi]
          exact (Finset.mem_filter.mp hiT).2
        · funext i
          rw [← hc, hT]
          by_cases hi : i ∈ p.1
          · have hiT : i ∈ outSet b := hT ▸ hi
            have hbi : b i = p.2 i := by have := congrFun hc i; simpa [canonAct, hiT] using this
            simp [canonAct, hi, hbi]
          · simp [canonAct, hi]
      rcases hbad with hnv | hhaz0
      · exact absurd hval_p hnv
      · -- `b ∈ bucket p` implies `(FinDist.productD (replaceSub x p.1 p.2)).pmf b > 0`!
        have hpmf_pos : 0 < (FinDist.productD (replaceSub x p.1 p.2)).pmf b := by
          unfold FinDist.productD
          dsimp only
          refine Finset.prod_pos fun i _ => ?_
          by_cases hi : i ∈ p.1
          · have hiT : i ∈ outSet b := hT ▸ hi
            have hbi : b i = p.2 i := by have := congrFun hc i; simpa [canonAct, hiT] using this
            classical
            simp [replaceSub, hi, FinDist.pure, hbi]
          · simp only [replaceSub, hi, ↓reduceIte]
            have hinot : i ∉ outSet b := hT ▸ hi
            have hne0 : (x i).pmf (b i) ≠ 0 := fun h0 =>
              hinot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
            exact lt_of_le_of_ne ((x i).nonneg (b i)) (Ne.symm hne0)
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
          mul_nonneg ((FinDist.productD (replaceSub x p.1 p.2)).nonneg b')
            (exitProb_nonneg G s₀ b')).mp hhaz0 b (Finset.mem_univ b)
        exact (mul_eq_zero.mp hall0).resolve_left hpmf_pos.ne'
    refine ⟨Finset.sum_eq_zero fun b hb => by rw [hbucket_exit0 b hb, mul_zero],
      fun i => Finset.sum_eq_zero fun b hb =>
        by rw [exitReward_eq_zero_of_exitProb_eq_zero (hbucket_exit0 b hb) i, mul_zero]⟩
  -- Define absorption share `share n p = (outProd n p * inSum n p exitProb) / hazard (xSeq n)`.
  let share (n : ℕ) (p : Idx) : ℝ :=
    (outProd n p * inSum n p (exitProb G s₀)) / hazard G s₀ (xSeq n)
  have hpart : ∀ (f : JointAction A s₀ → ℝ) (n : ℕ),
      (FinDist.productD (xSeq n)).expect f = ∑ p : Idx, outProd n p * inSum n p f := by
    intro f n
    unfold FinDist.expect
    have hbij : (Finset.univ : Finset Idx).biUnion bucket = Finset.univ := by
      ext b; simp [bucket]
    have hdisj : (↑(Finset.univ : Finset Idx) : Set Idx).PairwiseDisjoint bucket := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro b h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hbij, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun p _ => hbucket_prod n p f
  have hshare_nn : ∀ n p, 0 ≤ share n p := fun n p =>
    div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (xSeq n i).nonneg _)
      (Finset.sum_nonneg fun b _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => (xSeq n i).nonneg _) (exitProb_nonneg G s₀ b)))
      (hq_pos n).le
  have hshare_sum : ∀ n, ∑ p : Idx, share n p = 1 := fun n => by
    dsimp only [share]
    rw [← Finset.sum_div, ← hpart (exitProb G s₀) n]
    exact div_self (hq_pos n).ne'
  have hshare_le : ∀ n p, share n p ≤ 1 := fun n p =>
    (Finset.single_le_sum (fun q _ => hshare_nn n q) (Finset.mem_univ p)).trans (hshare_sum n).le
  -- Compactness of `[0, 1]^Idx`: extract a convergent subsequence `φ : ℕ → ℕ`!
  let K_box : Set (Idx → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K_box := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨π_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    hK_comp.tendsto_subseq fun n p _ => ⟨hshare_nn n p, hshare_le n p⟩
  have hφ_coord : ∀ p : Idx, Tendsto (fun m => share (φ m) p) atTop (nhds (π_lim p)) :=
    fun p => (continuous_apply p).continuousAt.tendsto.comp hφ_tend
  have hπ_nn : ∀ p : Idx, 0 ≤ π_lim p := fun p =>
    ge_of_tendsto (hφ_coord p) (Eventually.of_forall fun m => hshare_nn (φ m) p)
  have hπ_sum_all : ∑ p : Idx, π_lim p = 1 := by
    have ht := tendsto_sum_finset Finset.univ fun p _ => hφ_coord p
    simp_rw [hshare_sum] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  -- Show every `p` with `0 < π_lim p` is a minimal neighbor (`IsMinimalNeighbor G s₀ x p.1 p.2`)!
  have hpos_is_min : ∀ p : Idx, 0 < π_lim p → valid p ∧ IsMinimalNeighbor G s₀ x p.1 p.2 := by
    intro p hp_pos
    have hval_haz : valid p ∧ 0 < hazard G s₀ (replaceSub x p.1 p.2) := by
      by_contra hnot
      have hbad : ¬ valid p ∨ hazard G s₀ (replaceSub x p.1 p.2) = 0 := by
        by_cases hv_p : valid p
        · right
          exact le_antisymm (not_lt.mp fun hgt => hnot ⟨hv_p, hgt⟩)
            (hazard_nonneg G s₀ _)
        · exact Or.inl hv_p
      have h0 : ∀ m, share (φ m) p = 0 := fun m => by
        dsimp only [share]
        rw [(hinSum_zero p hbad (φ m)).1, mul_zero, zero_div]
      have := tendsto_nhds_unique (hφ_coord p) (by simp_rw [h0]; exact tendsto_const_nhds)
      linarith
    refine ⟨hval_haz.1, ?_, hval_haz.2, ?_⟩
    · -- `p.1.Nonempty`: if `p.1 = ∅`, `replaceSub x ∅ p.2 = x`, contradicting `hazard x = 0`!
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have := hval_haz.2
      rw [hemp, replaceSub_empty, hx] at this
      exact lt_irrefl 0 this
    · -- Minimality: if `T ⊂ p.1` had `hazard (replaceSub x T p.2) > 0`, compare `p` against
      -- `q_sub := (T, canonAct T p.2)`!
      intro T hT_ssub
      by_contra hT_ne0
      have hT_pos : 0 < hazard G s₀ (replaceSub x T p.2) :=
        lt_of_le_of_ne (hazard_nonneg G s₀ _) (Ne.symm hT_ne0)
      let q_sub : Idx := (T, canonAct T p.2)
      have hrep_eq : replaceSub x q_sub.1 q_sub.2 = replaceSub x T p.2 := by
        funext i
        dsimp only [q_sub, replaceSub, canonAct]
        split_ifs with hiT <;> rfl
      have hval_q : valid q_sub := by
        refine ⟨fun i hiT => ?_, ?_⟩
        · have hiT' : i ∈ T := hiT
          dsimp only [q_sub, canonAct]
          simp only [hiT', ↓reduceIte]
          exact hval_haz.1.1 i (hT_ssub.subset hiT')
        · funext i
          dsimp only [q_sub, canonAct]
          split_ifs <;> rfl
      -- Pick `j₀ ∈ p.1 \ T`!
      obtain ⟨j₀, hj₀_p, hj₀_notT⟩ := Finset.exists_of_ssubset hT_ssub
      have hout_le : ∀ n, outProd n p ≤ outProd n q_sub * (xSeq n j₀).pmf (p.2 j₀) := by
        intro n
        dsimp only [outProd, q_sub]
        have hsub1 : insert j₀ T ⊆ p.1 := Finset.insert_subset hj₀_p hT_ssub.subset
        calc ∏ i ∈ p.1, (xSeq n i).pmf (p.2 i)
            ≤ ∏ i ∈ insert j₀ T, (xSeq n i).pmf (p.2 i) := by
              rw [← Finset.prod_sdiff hsub1]
              exact mul_le_of_le_one_left
                (Finset.prod_nonneg fun i _ => (xSeq n i).nonneg (p.2 i))
                (finset_prod_le_one _ (fun i _ => (xSeq n i).nonneg (p.2 i)) fun i _ =>
                  (Finset.single_le_sum (fun a _ => (xSeq n i).nonneg a)
                    (Finset.mem_univ (p.2 i))).trans (xSeq n i).sum_one.le)
          _ = (∏ i ∈ T, (xSeq n i).pmf (canonAct T p.2 i)) * (xSeq n j₀).pmf (p.2 j₀) := by
              rw [Finset.prod_insert hj₀_notT, mul_comm]
              congr 1
              refine Finset.prod_congr rfl fun i hiT => ?_
              simp [canonAct, hiT]
      -- Now `share (φ m) p / share (φ m) q_sub → 0`, hence `share (φ m) p → 0`!
      have hin_q_lim := hinSum_lim q_sub hval_q (exitProb G s₀)
      rw [hrep_eq] at hin_q_lim
      have hxj_lim : Tendsto (fun m => (xSeq (φ m) j₀).pmf (p.2 j₀)) atTop (nhds 0) := by
        have := (htend j₀ (p.2 j₀)).comp hφ_mono.tendsto_atTop
        rwa [hval_haz.1.1 j₀ hj₀_p] at this
      have hev_q : ∀ᶠ m in atTop,
          hazard G s₀ (replaceSub x T p.2) / 2 ≤ inSum (φ m) q_sub (exitProb G s₀) :=
        (hin_q_lim.comp hφ_mono.tendsto_atTop).eventually (le_mem_nhds (half_lt_self hT_pos))
      have hin_p_le1 : ∀ n, inSum n p (exitProb G s₀) ≤ (Fintype.card (JointAction A s₀) : ℝ) := by
        intro n
        dsimp only [inSum]
        calc _ ≤ ∑ _b ∈ bucket p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun b _ => ?_
              calc _ ≤ 1 * 1 := mul_le_mul
                    (finset_prod_le_one _ (fun i _ => (xSeq n i).nonneg (b i)) fun i _ =>
                      (Finset.single_le_sum (fun a _ => (xSeq n i).nonneg a)
                        (Finset.mem_univ (b i))).trans (xSeq n i).sum_one.le)
                    (exitProb_le_one G s₀ b) (exitProb_nonneg G s₀ b) zero_le_one
                _ = 1 := one_mul 1
          _ ≤ (Fintype.card (JointAction A s₀) : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_le_univ (bucket p)
      let C_rat : ℝ := (Fintype.card (JointAction A s₀) : ℝ) /
        (hazard G s₀ (replaceSub x T p.2) / 2)
      have hev_bound : ∀ᶠ m in atTop,
          share (φ m) p ≤ C_rat * (xSeq (φ m) j₀).pmf (p.2 j₀) := by
        filter_upwards [hev_q] with m hm_q
        have hsq_le1 : share (φ m) q_sub ≤ 1 := hshare_le (φ m) q_sub
        have hout_q_le : outProd (φ m) q_sub / hazard G s₀ (xSeq (φ m)) ≤
            1 / (hazard G s₀ (replaceSub x T p.2) / 2) := by
          have h1 : outProd (φ m) q_sub * (hazard G s₀ (replaceSub x T p.2) / 2) ≤
              hazard G s₀ (xSeq (φ m)) := by
            have h2 := (div_le_one (hq_pos (φ m))).mp hsq_le1
            have hnn : 0 ≤ outProd (φ m) q_sub :=
              Finset.prod_nonneg fun i _ => (xSeq (φ m) i).nonneg _
            nlinarith
          rw [div_le_div_iff₀ (hq_pos (φ m)) (half_pos hT_pos)]
          linarith
        calc share (φ m) p
            ≤ ((outProd (φ m) q_sub * (xSeq (φ m) j₀).pmf (p.2 j₀)) *
                (Fintype.card (JointAction A s₀) : ℝ)) / hazard G s₀ (xSeq (φ m)) := by
              dsimp only [share]
              refine div_le_div_of_nonneg_right ?_ (hq_pos (φ m)).le
              have hin_nn : 0 ≤ inSum (φ m) p (exitProb G s₀) :=
                Finset.sum_nonneg fun b _ => mul_nonneg
                  (Finset.prod_nonneg fun i _ => (xSeq (φ m) i).nonneg _) (exitProb_nonneg G s₀ b)
              have hA := hout_le (φ m)
              have hB := hin_p_le1 (φ m)
              have hprod_nn : 0 ≤ outProd (φ m) q_sub * (xSeq (φ m) j₀).pmf (p.2 j₀) :=
                mul_nonneg (Finset.prod_nonneg fun i _ => (xSeq (φ m) i).nonneg _)
                  ((xSeq (φ m) j₀).nonneg _)
              exact mul_le_mul hA hB hin_nn hprod_nn
          _ = (outProd (φ m) q_sub / hazard G s₀ (xSeq (φ m))) *
                ((Fintype.card (JointAction A s₀) : ℝ) * (xSeq (φ m) j₀).pmf (p.2 j₀)) := by ring
          _ ≤ (1 / (hazard G s₀ (replaceSub x T p.2) / 2)) *
                ((Fintype.card (JointAction A s₀) : ℝ) * (xSeq (φ m) j₀).pmf (p.2 j₀)) :=
              mul_le_mul_of_nonneg_right hout_q_le (by positivity [(xSeq (φ m) j₀).nonneg (p.2 j₀)])
          _ = C_rat * (xSeq (φ m) j₀).pmf (p.2 j₀) := by dsimp [C_rat]; ring
      have hzero_lim : Tendsto (fun m => C_rat * (xSeq (φ m) j₀).pmf (p.2 j₀)) atTop (nhds 0) := by
        simpa using hxj_lim.const_mul C_rat
      have hle0 : π_lim p ≤ 0 := le_of_tendsto_of_tendsto (hφ_coord p) hzero_lim hev_bound
      linarith
  -- Index the active set `S_pos := univ.filter (fun p => 0 < π_lim p)` by `Fin K`!
  let S_pos : Finset Idx := Finset.univ.filter fun p => 0 < π_lim p
  have hS_ne : S_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ p : Idx, π_lim p = 0 := Finset.sum_eq_zero fun p _ => by
      by_contra hpne
      have : p ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        lt_of_le_of_ne (hπ_nn p) (Ne.symm hpne)⟩
      rw [hemp] at this
      exact Finset.notMem_empty p this
    linarith
  let K := Fintype.card S_pos
  have hK1 : 1 ≤ K := by dsimp only [K]; rw [Fintype.card_coe]; exact Finset.card_pos.mpr hS_ne
  let ev : Fin K ≃ S_pos := (Fintype.equivFin S_pos).symm
  let J_fn : Fin K → Finset I := fun k => (ev k).1.1
  let c_fn : Fin K → JointAction A s₀ := fun k => (ev k).1.2
  let π_fn : Fin K → ℝ := fun k => π_lim (ev k).1
  have hπ_fn_pos : ∀ k : Fin K, 0 < π_fn k := fun k =>
    (Finset.mem_filter.mp (ev k).2).2
  have hmin_fn : ∀ k : Fin K, IsMinimalNeighbor G s₀ x (J_fn k) (c_fn k) :=
    fun k => (hpos_is_min (ev k).1 (hπ_fn_pos k)).2
  have hπ_fn_sum : ∑ k : Fin K, π_fn k = 1 := by
    have h1 : ∑ k : Fin K, π_fn k = ∑ p ∈ S_pos, π_lim p := by
      rw [← Finset.sum_attach S_pos]
      exact Fintype.sum_equiv ev _ _ fun _ => rfl
    rw [h1, ← hπ_sum_all]
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpnot => ?_
    have : ¬ 0 < π_lim p := fun h => hpnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    exact le_antisymm (not_lt.mp this) (hπ_nn p)
  -- Check singleton owner tie:
  have htie_fn : ∀ k i, J_fn k = {i} →
      neighborReceipt G s₀ x (J_fn k) (c_fn k) i = E i := by
    intro k i hJk
    let p := (ev k).1
    have hp_pos : 0 < π_lim p := hπ_fn_pos k
    have hsh_pos : 0 < soloHazard G s₀ x i (p.2 i) := by
      have := (hmin_fn k).pos_hazard
      change 0 < hazard G s₀ (replaceSub x (J_fn k) (c_fn k)) at this
      rwa [hJk, replaceSub_singleton] at this
    -- Since `share (φ m) p → π_lim p > 0`, eventually `share (φ m) p ≥ π_lim p / 2`!
    -- For `p.1 = {i}`, `outProd n p = (xSeq n i).pmf (p.2 i)`, `inSum n p exitProb ≤ C_in`.
    let C_in : ℝ := (Fintype.card (JointAction A s₀) : ℝ) + 1
    have hc₀_pos : 0 < (π_lim p / 2) / C_in := div_pos (half_pos hp_pos) (by positivity)
    have hfreq : ∃ᶠ n in atTop, ((π_lim p / 2) / C_in) * hazard G s₀ (xSeq n) ≤
        (xSeq n i).pmf (p.2 i) := by
      rw [Filter.frequently_atTop]
      intro N₀
      have hev := (hφ_coord p).eventually (le_mem_nhds (half_lt_self hp_pos))
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev
      let m_idx := max M₁ N₀
      refine ⟨φ m_idx, le_trans (le_max_right _ _) (hφ_mono.id_le m_idx), ?_⟩
      have hsh_ge := hM₁ m_idx (le_max_left _ _)
      dsimp only [share] at hsh_ge
      have hmul := (le_div_iff₀ (hq_pos (φ m_idx))).mp hsh_ge
      have hout_eq : outProd (φ m_idx) p = (xSeq (φ m_idx) i).pmf (p.2 i) := by
        dsimp only [outProd]
        have hp1 : p.1 = {i} := hJk
        rw [hp1, Finset.prod_singleton]
      have hin_le : inSum (φ m_idx) p (exitProb G s₀) ≤ C_in := by
        dsimp only [inSum, C_in]
        calc _ ≤ ∑ _b ∈ bucket p, (1 : ℝ) := Finset.sum_le_sum fun b _ => by
              calc _ ≤ 1 * 1 := mul_le_mul
                    (finset_prod_le_one _ (fun j _ => (xSeq (φ m_idx) j).nonneg (b j)) fun j _ =>
                      (Finset.single_le_sum (fun a _ => (xSeq (φ m_idx) j).nonneg a)
                        (Finset.mem_univ (b j))).trans (xSeq (φ m_idx) j).sum_one.le)
                    (exitProb_le_one G s₀ b) (exitProb_nonneg G s₀ b) zero_le_one
                _ = 1 := one_mul 1
          _ ≤ _ := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              have : (bucket p).card ≤ Fintype.card (JointAction A s₀) := Finset.card_le_univ _
              have hcast : ((bucket p).card : ℝ) ≤ (Fintype.card (JointAction A s₀) : ℝ) := by
                exact_mod_cast this
              linarith
      rw [hout_eq] at hmul
      have h1 : (π_lim p / 2) * hazard G s₀ (xSeq (φ m_idx)) ≤
          (xSeq (φ m_idx) i).pmf (p.2 i) * C_in :=
        hmul.trans (mul_le_mul_of_nonneg_left hin_le ((xSeq (φ m_idx) i).nonneg _))
      have hC_pos : 0 < C_in := by dsimp [C_in]; positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
      exact h1
    have hsc0 := howner i (p.2 i) hsh_pos ⟨(π_lim p / 2) / C_in, hc₀_pos, hfreq⟩
    rw [soloScore_eq_sub] at hsc0
    unfold neighborReceipt
    change expectedExitReward G s₀ (replaceSub x (J_fn k) (c_fn k)) i /
        hazard G s₀ (replaceSub x (J_fn k) (c_fn k)) = E i
    have hden : hazard G s₀ (soloRow x i (c_fn k i)) ≠ 0 := hsh_pos.ne'
    rw [hJk, replaceSub_singleton, div_eq_iff hden]
    change soloExitReward G s₀ x i (p.2 i) = E i * soloHazard G s₀ x i (p.2 i)
    linarith
  -- Check binding floor inequality by passing `expectedExitReward / hazard` to the limit.
  have hfloor_fn : ∀ i, E i = ℓ i - h / 2 →
      ℓ i - h / 2 ≤ ∑ k : Fin K, π_fn k * neighborReceipt G s₀ x (J_fn k) (c_fn k) i := by
    intro i hEi
    have hrec_tend : Tendsto
        (fun m => expectedExitReward G s₀ (xSeq (φ m)) i / hazard G s₀ (xSeq (φ m)))
        atTop (nhds (∑ k : Fin K, π_fn k * neighborReceipt G s₀ x (J_fn k) (c_fn k) i)) := by
      have hrew_fn : (fun m => expectedExitReward G s₀ (xSeq (φ m)) i / hazard G s₀ (xSeq (φ m))) =
          fun m => ∑ p ∈ S_pos,
            (outProd (φ m) p / hazard G s₀ (xSeq (φ m))) * inSum (φ m) p (exitReward G s₀ i) +
          ∑ p ∈ Finset.univ \ S_pos,
            (outProd (φ m) p / hazard G s₀ (xSeq (φ m))) * inSum (φ m) p (exitReward G s₀ i) := by
        funext m
        unfold expectedExitReward
        rw [hpart (exitReward G s₀ i) (φ m), Finset.sum_div]
        have hsd := (Finset.sum_sdiff (Finset.subset_univ S_pos)
          (f := fun p => outProd (φ m) p * inSum (φ m) p (exitReward G s₀ i) /
            hazard G s₀ (xSeq (φ m)))).symm
        rw [hsd, add_comm]
        congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew_fn]
      -- First sum tends to `∑ p ∈ S_pos, π_lim p * neighborReceipt p i`!
      have ht1 : Tendsto (fun m => ∑ p ∈ S_pos,
            (outProd (φ m) p / hazard G s₀ (xSeq (φ m))) * inSum (φ m) p (exitReward G s₀ i))
          atTop (nhds (∑ p ∈ S_pos, π_lim p * neighborReceipt G s₀ x p.1 p.2 i)) := by
        refine tendsto_sum_finset S_pos fun p hp => ?_
        have hp_pos : 0 < π_lim p := (Finset.mem_filter.mp hp).2
        obtain ⟨hvp, hmp⟩ := hpos_is_min p hp_pos
        have hex_lim := (hinSum_lim p hvp (exitProb G s₀)).comp hφ_mono.tendsto_atTop
        have hrew_lim := (hinSum_lim p hvp (exitReward G s₀ i)).comp hφ_mono.tendsto_atTop
        -- Since `(outProd / hazard) * inSum exitProb = share`, `outProd / hazard → π_lim / haz`.
        have hratio : Tendsto (fun m => outProd (φ m) p / hazard G s₀ (xSeq (φ m)))
            atTop (nhds (π_lim p / hazard G s₀ (replaceSub x p.1 p.2))) := by
          have hdiv := (hφ_coord p).div hex_lim hmp.pos_hazard.ne'
          refine hdiv.congr' ?_
          filter_upwards [hex_lim.eventually_ne hmp.pos_hazard.ne'] with m hm_ne
          simp only [Pi.div_apply, Function.comp_apply, share] at hm_ne ⊢
          rw [div_right_comm, mul_div_cancel_right₀ _ hm_ne]
        have hmul := hratio.mul hrew_lim
        unfold neighborReceipt expectedExitReward
        have htarget : (π_lim p / hazard G s₀ (replaceSub x p.1 p.2)) *
            (FinDist.productD (replaceSub x p.1 p.2)).expect (exitReward G s₀ i) =
            π_lim p * ((FinDist.productD (replaceSub x p.1 p.2)).expect (exitReward G s₀ i) /
              hazard G s₀ (replaceSub x p.1 p.2)) := by ring
        rwa [htarget] at hmul
      -- Second sum (`p ∉ S_pos`, `π_lim p = 0`) tends to `0` since `|inSum rew| ≤ B * inSum prob`.
      have ht2 : Tendsto (fun m => ∑ p ∈ Finset.univ \ S_pos,
            (outProd (φ m) p / hazard G s₀ (xSeq (φ m))) * inSum (φ m) p (exitReward G s₀ i))
          atTop (nhds 0) := by
        have h0sum : (0 : ℝ) = ∑ _p ∈ Finset.univ \ S_pos, (0 : ℝ) := by simp
        rw [h0sum]
        refine tendsto_sum_finset _ fun p hp => ?_
        have hp_not : p ∉ S_pos := (Finset.mem_sdiff.mp hp).2
        have hp0 : π_lim p = 0 := le_antisymm
          (not_lt.mp fun h => hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)) (hπ_nn p)
        have habs_le : ∀ m, |(outProd (φ m) p / hazard G s₀ (xSeq (φ m))) *
            inSum (φ m) p (exitReward G s₀ i)| ≤ G.payoffBound * share (φ m) p := by
          intro m
          have hout_nn : 0 ≤ outProd (φ m) p / hazard G s₀ (xSeq (φ m)) :=
            div_nonneg (Finset.prod_nonneg fun j _ => (xSeq (φ m) j).nonneg _) (hq_pos (φ m)).le
          rw [abs_mul, abs_of_nonneg hout_nn]
          have hin_abs : |inSum (φ m) p (exitReward G s₀ i)| ≤
              G.payoffBound * inSum (φ m) p (exitProb G s₀) := by
            dsimp only [inSum]
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ \ p.1, (xSeq (φ m) j).pmf (b j) :=
              Finset.prod_nonneg fun j _ => (xSeq (φ m) j).nonneg _
            rw [abs_mul, abs_of_nonneg hprod_nn]
            have h1 := abs_exitReward_le_exitProb_mul_payoffBound G s₀ i b
            nlinarith
          calc (outProd (φ m) p / hazard G s₀ (xSeq (φ m))) * |inSum (φ m) p (exitReward G s₀ i)|
              ≤ (outProd (φ m) p / hazard G s₀ (xSeq (φ m))) *
                  (G.payoffBound * inSum (φ m) p (exitProb G s₀)) :=
                mul_le_mul_of_nonneg_left hin_abs hout_nn
            _ = G.payoffBound * share (φ m) p := by dsimp [share]; ring
        have hsh0 : Tendsto (fun m => G.payoffBound * share (φ m) p) atTop (nhds 0) := by
          simpa [hp0] using (hφ_coord p).const_mul G.payoffBound
        exact squeeze_zero_norm' (Eventually.of_forall fun m => by
          rw [Real.norm_eq_abs]; exact habs_le m) hsh0
      have hsum_eq : ∑ p ∈ S_pos, π_lim p * neighborReceipt G s₀ x p.1 p.2 i =
          ∑ k : Fin K, π_fn k * neighborReceipt G s₀ x (J_fn k) (c_fn k) i := by
        rw [← Finset.sum_attach S_pos]
        exact (Fintype.sum_equiv ev _ _ fun _ => rfl).symm
      simpa [hsum_eq] using ht1.add ht2
    -- Deduce `ℓ i - h / 2 - ε ≤ lim` for every `ε > 0`, hence `ℓ i - h / 2 ≤ lim`!
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hev := (hfloor i hEi (ε / 2) (half_pos hε)).filter_mono hφ_mono.tendsto_atTop
    have hge : ℓ i - h / 2 - ε / 2 ≤
        ∑ k : Fin K, π_fn k * neighborReceipt G s₀ x (J_fn k) (c_fn k) i := by
      refine ge_of_tendsto hrec_tend ?_
      filter_upwards [hev] with m hm
      rwa [le_div_iff₀ (hq_pos (φ m)), mul_comm]
    linarith
  exact lemma_motion_regular hl hh hsmall gap hW hw hE hx hv hK1 J_fn c_fn π_fn
    hmin_fn hπ_fn_pos hπ_fn_sum htie_fn hfloor_fn

/-- Strict solo-receipt set `O_x = {z ∈ priceBox G ℓ h | ∀ i, bestSoloReceiptLt G s₀ x i (z i)}`. -/
def strictRegion (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ) (x : MixedRow A s₀) :
    Set (I → ℝ) :=
  {z ∈ priceBox G ℓ h | ∀ i, bestSoloReceiptLt G s₀ x i (z i)}

/-- **Wall Regularity & Uniform Wall Decrease (Cardozo Section 3.2 & Section 5):**
At any wall point `E ∈ priceBox G ℓ h` of a protected safe product `x` (`IsProtectedSafe` at
`fun i => ℓ i - h / 4`), where `∀ i, bestSoloReceiptLe G s₀ x i (E i)` and some player ties
(`¬ ∀ i, bestSoloReceiptLt G s₀ x i (E i)`):
1. `E` is regular (`PriceDescentAt`), witnessed by a continuous motion `Y` such that from `E`,
   `Y (E, t)` stays in `priceBox G ℓ h \ strictRegion G s₀ ℓ h x` for all `t ∈ (0, τ₀]`.
2. Furthermore, `Y (E, t)` is feasible in `priceBox G ℓ h` all the way to `t = motionStepScale G h`,
   lowering `treePrice` by at least `wallDecrease G h = h * motionStepScale G h`! -/
theorem wall_descent_and_uniform_decrease
    {G : Game A} {s₀ : S} {ℓ E : I → ℝ} {h W : ℝ}
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hW : 0 ≤ W)
    (hw : 1 + Fintype.card I * (2 * G.payoffBound + 1 + h) + 2 * h ≤ W * h)
    (hE : E ∈ priceBox G ℓ h)
    {x : MixedRow A s₀} (hprot : IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4))
    (hv : ∀ i, bestSoloReceiptLe G s₀ x i (E i))
    (htied : ¬ ∀ i, bestSoloReceiptLt G s₀ x i (E i)) :
    PriceDescentAt (priceBox G ℓ h) (fun z => treePrice G s₀ ℓ z h W) E ∧
    ∃ Y_path : ℝ → I → ℝ,
      Continuous Y_path ∧ Y_path 0 = E ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (motionStepScale G h),
        Y_path t ∈ priceBox G ℓ h ∧ Y_path t ∉ strictRegion G s₀ ℓ h x) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (motionStepScale G h),
        treePrice G s₀ ℓ (Y_path t) h W ≤ treePrice G s₀ ℓ E h W - h * t) ∧
      treePrice G s₀ ℓ (Y_path (motionStepScale G h)) h W ≤
        treePrice G s₀ ℓ E h W - wallDecrease G h := by
  classical
  obtain ⟨hx, hprot_fn⟩ := hprot
  push Not at htied
  obtain ⟨j, hj_not_lt⟩ := htied
  unfold bestSoloReceiptLt at hj_not_lt
  push Not at hj_not_lt
  obtain ⟨a_j, ha_pos, ha_ge0⟩ := hj_not_lt
  have ha_eq0 : soloScore G s₀ x j a_j (E j) = 0 :=
    le_antisymm (hv j a_j ha_pos) ha_ge0
  -- Build the single singleton minimal neighbor `K = 1`, `J 0 = {j}`, `c 0 = update default j a_j`.
  let c₀ : JointAction A s₀ := Function.update (defaultJointAction s₀) j a_j
  have hc₀_j : c₀ j = a_j := Function.update_self j a_j _
  let J_fn : Fin 1 → Finset I := fun _ => {j}
  let c_fn : Fin 1 → JointAction A s₀ := fun _ => c₀
  let π_fn : Fin 1 → ℝ := fun _ => 1
  have hmin_fn : ∀ k : Fin 1, IsMinimalNeighbor G s₀ x (J_fn k) (c_fn k) := fun _ => by
    refine ⟨Finset.singleton_nonempty j, ?_, fun T hT => ?_⟩
    · dsimp only [J_fn, c_fn]
      rw [replaceSub_singleton, hc₀_j]
      exact ha_pos
    · have hTeq : T = ∅ := Finset.ssubset_singleton_iff.mp hT
      rw [hTeq, replaceSub_empty]; exact hx
  have htie_fn : ∀ (k : Fin 1) (i : I), J_fn k = {i} →
      neighborReceipt G s₀ x (J_fn k) (c_fn k) i = E i := by
    intro _ i hJi
    have hij : j = i := Finset.singleton_injective hJi
    subst hij
    unfold neighborReceipt
    dsimp only [J_fn, c_fn]
    have hden : hazard G s₀ (soloRow x j a_j) ≠ 0 := ha_pos.ne'
    rw [replaceSub_singleton, hc₀_j, div_eq_iff hden]
    rw [soloScore_eq_sub] at ha_eq0
    change soloExitReward G s₀ x j a_j = E j * soloHazard G s₀ x j a_j
    linarith
  -- Protection of every other player `i ≠ j` with `E i < ℓ i - h / 4`:
  have hrec_other : ∀ i : I, i ≠ j → E i < ℓ i - h / 4 →
      ℓ i - h / 4 ≤ neighborReceipt G s₀ x {j} c₀ i := by
    intro i hij hEi_lt
    have hlt_z' : bestSoloReceiptLt G s₀ x i (ℓ i - h / 4) := by
      intro a ha
      have h1 := hv i a ha
      rw [soloScore_eq_sub] at h1 ⊢
      nlinarith
    have hp_i := (hprot_fn i hlt_z').2 j hij.symm a_j
    have hexp_rw : (FinDist.productD (soloRow x j a_j)).expect
        (fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4)) =
        expectedExitReward G s₀ (soloRow x j a_j) i -
          hazard G s₀ (soloRow x j a_j) * (ℓ i - h / 4) := by
      rw [FinDist.expect_congr _ (fun b =>
          show exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4) =
          exitReward G s₀ i b + (-(ℓ i - h / 4)) * exitProb G s₀ b by ring),
        FinDist.expect_add, FinDist.expect_mul_const]
      unfold expectedExitReward hazard
      ring
    rw [hexp_rw] at hp_i
    unfold neighborReceipt
    have hpos_haz : 0 < hazard G s₀ (soloRow x j a_j) := ha_pos
    rw [replaceSub_singleton, hc₀_j, le_div_iff₀ hpos_haz]
    linarith
  have hfloor_fn : ∀ i : I, E i = ℓ i - h / 2 →
      ℓ i - h / 2 ≤ ∑ k : Fin 1, π_fn k * neighborReceipt G s₀ x (J_fn k) (c_fn k) i := by
    intro i hEi
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, π_fn, one_mul,
      J_fn, c_fn]
    by_cases hij : i = j
    · subst hij
      have htie0 := htie_fn 0 i rfl
      dsimp only [J_fn, c_fn] at htie0
      linarith
    · have hlt : E i < ℓ i - h / 4 := by linarith
      linarith [hrec_other i hij hlt]
  have hreg := lemma_motion_regular hl hh hsmall gap hW hw hE hx hv le_rfl
    J_fn c_fn π_fn hmin_fn (fun _ => zero_lt_one) (by simp [π_fn]) htie_fn hfloor_fn
  -- Now define `Y_path t := motionMap G s₀ x J_fn c_fn π_fn t E` and verify feasibility up to `τ₀`!
  let Y_path : ℝ → I → ℝ := fun t => motionMap G s₀ x J_fn c_fn π_fn t E
  have hYp_cont : Continuous Y_path := by
    refine continuous_pi fun i => ?_
    dsimp only [Y_path, motionMap]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hYp_0 : Y_path 0 = E := by funext i; simp [Y_path, motionMap]
  have hYp_j : ∀ t : ℝ, Y_path t j = E j := fun t => by
    simp [Y_path, motionMap, J_fn]
  have hYp_not_strict : ∀ t : ℝ, Y_path t ∉ strictRegion G s₀ ℓ h x := fun t hmem => by
    have hlt := hmem.2 j a_j ha_pos
    rw [hYp_j t, ha_eq0] at hlt
    exact lt_irrefl 0 hlt
  have hYp_box : ∀ t ∈ Set.Icc (0 : ℝ) (motionStepScale G h),
      Y_path t ∈ priceBox G ℓ h := by
    rintro t ⟨ht0, ht_ms⟩
    have ht1 : t ≤ 1 :=
      (ht_ms.trans_lt (motionStepScale_lt_half G hh hsmall)).le.trans (by norm_num)
    constructor
    · intro i
      by_cases hij : i = j
      · subst hij; rw [hYp_j t]; exact hE.1 i
      · have hne_s : ({j} : Finset I) ≠ {i} := fun h => hij (Finset.singleton_injective h.symm)
        have hYi : Y_path t i = (1 - t) * E i + t * neighborReceipt G s₀ x {j} c₀ i := by
          simp only [Y_path, motionMap, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, J_fn, c_fn, π_fn, hne_s, ↓reduceIte, one_mul]
          ring
        rw [hYi]
        by_cases hlt : E i < ℓ i - h / 4
        · have hR_ge := hrec_other i hij hlt
          have hEF := hE.1 i
          nlinarith
        · have hE_ge : ℓ i - h / 4 ≤ E i := not_lt.mp hlt
          have hR_abs := (abs_le.mp (abs_neighborReceipt_le (hmin_fn 0) i)).1
          dsimp only [J_fn, c_fn] at hR_abs
          have hE_hi : E i ≤ G.payoffBound + 1 := hE.2 i
          have hMB_diff : E i - neighborReceipt G s₀ x {j} c₀ i ≤ 2 * G.payoffBound + 2 := by
            linarith
          have ht_prod : t * (2 * G.payoffBound + 2) ≤ h / 32 := by
            have hMB_pos : (0 : ℝ) < 2 * G.payoffBound + 2 := by
              have := G.payoffBound_nonneg; positivity
            have := mul_le_mul_of_nonneg_right ht_ms hMB_pos.le
            unfold motionStepScale at this
            have hrw : h / (32 * (2 * G.payoffBound + 2)) * (2 * G.payoffBound + 2) = h / 32 := by
              rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hMB_pos.ne']
            linarith
          change ℓ i - h / 2 ≤ (1 - t) * E i + t * neighborReceipt G s₀ x {j} c₀ i
          nlinarith
    · intro i
      by_cases hij : i = j
      · subst hij; rw [hYp_j t]; exact hE.2 i
      · have hne_s : ({j} : Finset I) ≠ {i} := fun h => hij (Finset.singleton_injective h.symm)
        have hYi : Y_path t i = (1 - t) * E i + t * neighborReceipt G s₀ x {j} c₀ i := by
          simp only [Y_path, motionMap, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, J_fn, c_fn, π_fn, hne_s, ↓reduceIte, one_mul]
          ring
        rw [hYi]
        have hR_hi := (abs_le.mp (abs_neighborReceipt_le (hmin_fn 0) i)).2
        change neighborReceipt G s₀ x {j} c₀ i ≤ G.payoffBound at hR_hi
        have hE_hi := hE.2 i
        change (1 - t) * E i + t * neighborReceipt G s₀ x {j} c₀ i ≤ G.payoffBound + 1
        nlinarith
  have hYp_dec : ∀ t ∈ Set.Ioc (0 : ℝ) (motionStepScale G h),
      treePrice G s₀ ℓ (Y_path t) h W ≤ treePrice G s₀ ℓ E h W - h * t := by
    intro t ⟨ht0, ht_ms⟩
    exact lemma_motion_descent hl hh hsmall gap hW hw hE hx hv le_rfl
      J_fn c_fn π_fn hmin_fn (fun _ => zero_lt_one) (by simp [π_fn]) htie_fn
      hE (fun i => by simp only [sub_self, abs_zero]; positivity) ht0 ht_ms
      (hYp_box t ⟨ht0.le, ht_ms⟩)
  refine ⟨hreg, Y_path, hYp_cont, hYp_0,
    fun t ht => ⟨hYp_box t ht, hYp_not_strict t⟩, hYp_dec, ?_⟩
  exact hYp_dec (motionStepScale G h) ⟨motionStepScale_pos G hh, le_rfl⟩

end MotionAndLimit

end Uniform.Frontier.Cardozo

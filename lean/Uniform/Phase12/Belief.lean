/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Signal

/-! # Filtering after a public control and a private observation -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12
variable {I S : Type} [Fintype S]
variable {A : S → I → Type}

/-- Unnormalized next-state mass for one observation with likelihood L. -/
def evidence (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (u : S) : ℝ :=
  b.expect (fun s => (G.transition s (a s)).pmf u) * L u

/-- Positive evidence determines a normalized posterior satisfying Bayes' identity. -/
theorem filterStep (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u)
    (hz : 0 < ∑ u, evidence G b a L u) :
    ∃ q : FinDist S, ∀ u, q.pmf u * (∑ t, evidence G b a L t) = evidence G b a L u := by
  refine ⟨⟨fun u => evidence G b a L u / ∑ t, evidence G b a L t, ?_, ?_⟩,
    fun _ => div_mul_cancel₀ _ hz.ne'⟩
  · intro u
    apply div_nonneg _ hz.le
    exact mul_nonneg (Finset.sum_nonneg fun s _ =>
      mul_nonneg (b.nonneg s) ((G.transition s (a s)).nonneg u)) (hl u)
  · rw [← Finset.sum_div, div_self hz.ne']

/-! ## Section 1: Explicit Posterior Kernel, Law of Total Expectation & Multi-Step Filtering -/

section BeliefFiltering

/-- One-step predicted state distribution prior to observing the private signal. -/
def predictDist (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s) : FinDist S where
  pmf u := b.expect (fun s => (G.transition s (a s)).pmf u)
  nonneg u := Finset.sum_nonneg fun s _ => mul_nonneg (b.nonneg s) ((G.transition s (a s)).nonneg u)
  sum_one := by
    unfold FinDist.expect
    rw [Finset.sum_comm]
    have hinner : ∀ s : S, (∑ u : S, b.pmf s * (G.transition s (a s)).pmf u) = b.pmf s := by
      intro s
      rw [← Finset.mul_sum, (G.transition s (a s)).sum_one, mul_one]
    simp_rw [hinner]
    exact b.sum_one

lemma evidence_eq_predict_mul (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (u : S) :
    evidence G b a L u = (predictDist G b a).pmf u * L u := rfl

lemma evidence_nonneg (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u) (u : S) :
    0 ≤ evidence G b a L u :=
  mul_nonneg ((predictDist G b a).nonneg u) (hl u)

/-- Total observation marginal probability `Z = ∑_u evidence G b a L u`. -/
def marginalEvidence (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) : ℝ :=
  ∑ u : S, evidence G b a L u

lemma marginalEvidence_nonneg (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u) :
    0 ≤ marginalEvidence G b a L :=
  Finset.sum_nonneg fun u _ => evidence_nonneg G b a L hl u

/-- Explicit normalized Bayesian posterior `FinDist S` given positive evidence. -/
def filterDist (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u) (hz : 0 < marginalEvidence G b a L) : FinDist S where
  pmf u := evidence G b a L u / marginalEvidence G b a L
  nonneg u := div_nonneg (evidence_nonneg G b a L hl u) hz.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hz.ne'

lemma filterDist_bayes (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u) (hz : 0 < marginalEvidence G b a L) (u : S) :
    (filterDist G b a L hl hz).pmf u * marginalEvidence G b a L =
      (predictDist G b a).pmf u * L u :=
  div_mul_cancel₀ _ hz.ne'

/-- Uniqueness of the normalized Bayesian posterior for positive evidence. -/
theorem filterDist_unique (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u) (hz : 0 < marginalEvidence G b a L)
    (q : FinDist S) (hq : ∀ u, q.pmf u * marginalEvidence G b a L = evidence G b a L u) :
    q = filterDist G b a L hl hz := by
  ext u
  have h1 := hq u
  have h2 := filterDist_bayes G b a L hl hz u
  exact mul_right_cancel₀ hz.ne' (h1.trans h2.symm)

/-- Total observation distribution induced by a state-dependent observation kernel
`O : S → FinDist Y` after predicting from prior `b` and control `a`. -/
def obsMarginal {Y : Type} [Fintype Y] (G : Game A) (b : FinDist S)
    (a : ∀ s, JointAction A s) (O : S → FinDist Y) : FinDist Y where
  pmf y := marginalEvidence G b a (fun u => (O u).pmf y)
  nonneg y := marginalEvidence_nonneg G b a _ (fun u => (O u).nonneg y)
  sum_one := by
    unfold marginalEvidence
    simp_rw [evidence_eq_predict_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ u : S,
        (∑ y : Y, (predictDist G b a).pmf u * (O u).pmf y) = (predictDist G b a).pmf u := by
      intro u
      rw [← Finset.mul_sum, (O u).sum_one, mul_one]
    simp_rw [hinner]
    exact (predictDist G b a).sum_one

/-- **Law of Iterated Posterior Expectation (Martingale Belief Consistency):**
Averaging the posterior expectation `(filterDist ...).expect f` against the observation marginal
`obsMarginal` (over all positive-probability observations `y : Y`) equals the prior predicted
expectation `(predictDist G b a).expect f` identically. -/
theorem expect_filterDist_eq_predict {Y : Type} [Fintype Y] [DecidableEq Y]
    (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (O : S → FinDist Y) (f : S → ℝ) :
    (∑ y : Y,
      if hz : 0 < marginalEvidence G b a (fun u => (O u).pmf y) then
        (obsMarginal G b a O).pmf y *
          (filterDist G b a (fun u => (O u).pmf y) (fun u => (O u).nonneg y) hz).expect f
      else 0) =
      (predictDist G b a).expect f := by
  have hterm : ∀ y : Y,
      (if hz : 0 < marginalEvidence G b a (fun u => (O u).pmf y) then
        (obsMarginal G b a O).pmf y *
          (filterDist G b a (fun u => (O u).pmf y) (fun u => (O u).nonneg y) hz).expect f
      else 0) =
      ∑ u : S, (predictDist G b a).pmf u * (O u).pmf y * f u := by
    intro y
    by_cases hz : 0 < marginalEvidence G b a (fun u => (O u).pmf y)
    · simp only [hz, ↓reduceDIte]
      have hobs : (obsMarginal G b a O).pmf y = marginalEvidence G b a (fun u => (O u).pmf y) := rfl
      rw [hobs]
      unfold FinDist.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hbayes := filterDist_bayes G b a (fun u => (O u).pmf y) (fun u => (O u).nonneg y) hz u
      calc
        marginalEvidence G b a (fun u => (O u).pmf y) *
            ((filterDist G b a (fun u => (O u).pmf y) (fun u => (O u).nonneg y) hz).pmf u * f u)
            = ((filterDist G b a (fun u => (O u).pmf y) (fun u => (O u).nonneg y) hz).pmf u *
                marginalEvidence G b a (fun u => (O u).pmf y)) * f u := by ring
        _ = (predictDist G b a).pmf u * (O u).pmf y * f u := by rw [hbayes]
    · simp only [hz, ↓reduceDIte]
      have h0 : marginalEvidence G b a (fun u => (O u).pmf y) = 0 :=
        le_antisymm (not_lt.mp hz) (marginalEvidence_nonneg G b a _ (fun u => (O u).nonneg y))
      have hall : ∀ u : S, (predictDist G b a).pmf u * (O u).pmf y = 0 := by
        intro u
        have hmem := Finset.mem_univ u
        have hle := Finset.single_le_sum (f := fun t => evidence G b a (fun s => (O s).pmf y) t)
          (fun t _ => evidence_nonneg G b a _ (fun s => (O s).nonneg y) t) hmem
        have hge := evidence_nonneg G b a (fun s => (O s).pmf y) (fun s => (O s).nonneg y) u
        have heq : evidence G b a (fun s => (O s).pmf y) u = 0 := by
          unfold marginalEvidence at h0
          linarith
        simpa [evidence_eq_predict_mul] using heq
      symm
      refine Finset.sum_eq_zero fun u _ => by rw [hall u, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsum : (∑ y : Y, (predictDist G b a).pmf u * (O u).pmf y * f u) =
      (predictDist G b a).pmf u * f u * (∑ y : Y, (O u).pmf y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsum, (O u).sum_one, mul_one]

/-- **Multi-Step Recursive Belief Filtering:**
Given a sequence of controls and nonnegative likelihood functions with positive total evidence at
each step, iteratively applies `filterDist`, defaulting to the prior on zero-evidence branches. -/
def filterUpdate (G : Game A) (b : FinDist S) (a : ∀ s, JointAction A s)
    (L : S → ℝ) (hl : ∀ u, 0 ≤ L u) : FinDist S :=
  if hz : 0 < marginalEvidence G b a L then filterDist G b a L hl hz else b

/-- Multi-step belief chain over a finite list of `(control, likelihood)` observation steps. -/
def filterChain (G : Game A) (b₀ : FinDist S) :
    List ((∀ s, JointAction A s) × {L : S → ℝ // ∀ u, 0 ≤ L u}) → FinDist S
  | [] => b₀
  | (a, ⟨L, hl⟩) :: rest => filterChain G (filterUpdate G b₀ a L hl) rest

lemma filterChain_nil (G : Game A) (b₀ : FinDist S) :
    filterChain G b₀ [] = b₀ := rfl

lemma filterChain_cons_of_pos (G : Game A) (b₀ : FinDist S)
    (a : ∀ s, JointAction A s) (L : S → ℝ) (hl : ∀ u, 0 ≤ L u)
    (hz : 0 < marginalEvidence G b₀ a L)
    (rest : List ((∀ s, JointAction A s) × {L : S → ℝ // ∀ u, 0 ≤ L u})) :
    filterChain G b₀ ((a, ⟨L, hl⟩) :: rest) =
      filterChain G (filterDist G b₀ a L hl hz) rest := by
  simp [filterChain, filterUpdate, hz]

end BeliefFiltering

end Uniform.Phase12
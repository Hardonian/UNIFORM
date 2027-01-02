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
theorem expect_filterDist_eq_predict {Y : Type} [Fintype Y]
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

/-! ## Section 2: Observation-Dependent Strategies & Multi-Step Behavioral History Laws (`#7`) -/

section ObservationStrategies

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- An observation-dependent control strategy choosing a state-indexed joint action from the
finite sequence of past observations `List Y`. -/
abbrev ObsControl (A : S → I → Type) (Y : Type) :=
  List Y → ∀ s, JointAction A s

/-- A belief-dependent control policy mapping a posterior belief `FinDist S` to a state-indexed
joint action. -/
abbrev BeliefControl (S : Type) [Fintype S] (A : S → I → Type) :=
  FinDist S → ∀ s, JointAction A s

/-- Recursive Bayesian belief state induced by an observation-dependent control `π` and
observation kernel `O : S → FinDist Y` along a chronological observation history `List Y`. -/
def beliefAlongObs (G : Game A) (b₀ : FinDist S) (π : ObsControl A Y)
    (O : S → FinDist Y) : List Y → FinDist S
  | [] => b₀
  | y :: rest =>
      let bprev := beliefAlongObs G b₀ π O rest
      filterUpdate G bprev (π rest) (fun u => (O u).pmf y) (fun u => (O u).nonneg y)

/-- Recursive posterior belief induced by a belief-based policy `β : BeliefControl S A`
along a newest-first observation history `List Y`. -/
def beliefOfBeliefControl (G : Game A) (b₀ : FinDist S) (O : S → FinDist Y)
    (β : BeliefControl S A) : List Y → FinDist S
  | [] => b₀
  | y :: rest =>
      let bprev := beliefOfBeliefControl G b₀ O β rest
      filterUpdate G bprev (β bprev) (fun u => (O u).pmf y) (fun u => (O u).nonneg y)

/-- Compile a belief-based policy `β : BeliefControl S A` into an observation-dependent control
strategy via recursive Bayesian filtering (newest-first observation history). -/
def obsControlOfBelief (G : Game A) (b₀ : FinDist S) (O : S → FinDist Y)
    (β : BeliefControl S A) : ObsControl A Y :=
  fun hist => β (beliefOfBeliefControl G b₀ O β hist)

/-- Convert an observation-path function `y : Fin n → Y` into a newest-first `List Y` history. -/
def obsVecToList : ∀ {n : ℕ}, (Fin n → Y) → List Y
  | 0, _ => []
  | n + 1, y => y (Fin.last n) :: obsVecToList (Fin.init y)

omit [Fintype Y] [DecidableEq Y] in
lemma obsVecToList_snoc {n : ℕ} (y : Fin n → Y) (y' : Y) :
    obsVecToList (Fin.snoc y y') = y' :: obsVecToList y := by
  simp [obsVecToList]

/-- Posterior belief after observing the `n`-step path `y : Fin n → Y` under observation-dependent
control `π` and observation kernel `O`. -/
def obsFilterPosterior (G : Game A) (b₀ : FinDist S) (π : ObsControl A Y)
    (O : S → FinDist Y) (n : ℕ) (y : Fin n → Y) : FinDist S :=
  beliefAlongObs G b₀ π O (obsVecToList y)

omit [DecidableEq Y] in
lemma obsFilterPosterior_zero (G : Game A) (b₀ : FinDist S) (π : ObsControl A Y)
    (O : S → FinDist Y) (y : Fin 0 → Y) :
    obsFilterPosterior G b₀ π O 0 y = b₀ := rfl

omit [DecidableEq Y] in
lemma obsFilterPosterior_snoc (G : Game A) (b₀ : FinDist S) (π : ObsControl A Y)
    (O : S → FinDist Y) {n : ℕ} (y : Fin n → Y) (y' : Y) :
    obsFilterPosterior G b₀ π O (n + 1) (Fin.snoc y y') =
      filterUpdate G (obsFilterPosterior G b₀ π O n y) (π (obsVecToList y))
        (fun u => (O u).pmf y') (fun u => (O u).nonneg y') := by
  simp [obsFilterPosterior, obsVecToList_snoc, beliefAlongObs]

/-- One-step joint state-observation transition kernel `(s, y_hist) ↦ (s', snoc y_hist y')`
induced by observation-dependent control `π` and observation kernel `O`. -/
def obsStepKernel (G : Game A) (π : ObsControl A Y) (O : S → FinDist Y) {n : ℕ}
    (p : S × (Fin n → Y)) : FinDist (S × (Fin (n + 1) → Y)) where
  pmf q :=
    if Fin.init q.2 = p.2 then
      (G.transition p.1 (π (obsVecToList p.2) p.1)).pmf q.1 * (O q.1).pmf (q.2 (Fin.last n))
    else 0
  nonneg q := by
    split_ifs
    · exact mul_nonneg ((G.transition p.1 _).nonneg q.1) ((O q.1).nonneg _)
    · exact le_rfl
  sum_one := by
    let e : S × Y ≃ {q : S × (Fin (n + 1) → Y) // Fin.init q.2 = p.2} :=
      { toFun := fun sy => ⟨(sy.1, Fin.snoc p.2 sy.2), by simp⟩
        invFun := fun q => (q.1.1, q.1.2 (Fin.last n))
        left_inv := fun ⟨s, y⟩ => by simp
        right_inv := fun ⟨⟨s, y⟩, hy⟩ => by
          apply Subtype.ext
          refine Prod.ext rfl ?_
          simpa [hy] using Fin.snoc_init_self y }
    rw [← Finset.sum_filter]
    have hbij :
        (∑ q ∈ Finset.univ.filter (fun q : S × (Fin (n + 1) → Y) => Fin.init q.2 = p.2),
          (G.transition p.1 (π (obsVecToList p.2) p.1)).pmf q.1 * (O q.1).pmf (q.2 (Fin.last n))) =
        ∑ sy : S × Y,
          (G.transition p.1 (π (obsVecToList p.2) p.1)).pmf sy.1 * (O sy.1).pmf sy.2 := by
      refine (Finset.sum_bij (fun sy _ => (e sy).val)
        (fun sy _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e sy).property⟩)
        (fun sy₁ _ sy₂ _ h => e.injective (Subtype.ext h))
        (fun q hq => ⟨e.symm ⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, by
          simp⟩)
        (fun sy _ => by simp [e])).symm
    rw [hbij, Fintype.sum_prod_type]
    have hinner : ∀ s : S,
        (∑ y : Y, (G.transition p.1 (π (obsVecToList p.2) p.1)).pmf s * (O s).pmf y) =
          (G.transition p.1 (π (obsVecToList p.2) p.1)).pmf s := fun s => by
      rw [← Finset.mul_sum, (O s).sum_one, mul_one]
    simp_rw [hinner]
    exact (G.transition p.1 _).sum_one

/-- **Multi-Step Behavioral State-Observation History Law:**
Exact joint `FinDist (S × (Fin n → Y))` over terminal states and `n`-step private observation
histories generated by prior `b₀`, observation-dependent strategy `π`, and kernel `O`. -/
def obsHistoryLaw (G : Game A) (b₀ : FinDist S) (π : ObsControl A Y)
    (O : S → FinDist Y) : (n : ℕ) → FinDist (S × (Fin n → Y))
  | 0 =>
      { pmf := fun p => b₀.pmf p.1
        nonneg := fun p => b₀.nonneg p.1
        sum_one := by
          rw [Fintype.sum_prod_type]
          have hcard : ∀ s : S, (∑ _y : Fin 0 → Y, b₀.pmf s) = b₀.pmf s := fun s => by
            simp
          simp_rw [hcard]
          exact b₀.sum_one }
  | n + 1 => (obsHistoryLaw G b₀ π O n).bind (obsStepKernel G π O)

/-- Marginal probability law over `n`-step observation paths `y : Fin n → Y`. -/
def obsPathMarginal (G : Game A) (b₀ : FinDist S) (π : ObsControl A Y)
    (O : S → FinDist Y) (n : ℕ) : FinDist (Fin n → Y) where
  pmf y := ∑ s : S, (obsHistoryLaw G b₀ π O n).pmf (s, y)
  nonneg y := Finset.sum_nonneg fun s _ => (obsHistoryLaw G b₀ π O n).nonneg (s, y)
  sum_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact (obsHistoryLaw G b₀ π O n).sum_one

private lemma obsHistoryLaw_succ_pmf (G : Game A) (b₀ : FinDist S) (π : ObsControl A Y)
    (O : S → FinDist Y) (n : ℕ) (s' : S) (y : Fin (n + 1) → Y) :
    (obsHistoryLaw G b₀ π O (n + 1)).pmf (s', y) =
      (∑ s : S, (obsHistoryLaw G b₀ π O n).pmf (s, Fin.init y) *
        (G.transition s (π (obsVecToList (Fin.init y)) s)).pmf s') *
        (O s').pmf (y (Fin.last n)) := by
  have hdef :
      (obsHistoryLaw G b₀ π O (n + 1)).pmf (s', y) =
        ∑ p : S × (Fin n → Y),
          (obsHistoryLaw G b₀ π O n).pmf p *
            (if Fin.init y = p.2 then
              (G.transition p.1 (π (obsVecToList p.2) p.1)).pmf s' * (O s').pmf (y (Fin.last n))
            else 0) := rfl
  rw [hdef, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (Fin.init y)]
  · rw [ite_eq_left rfl, mul_assoc]
  · intro y₀ _ hne
    rw [ite_eq_right (Ne.symm hne), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ (Fin.init y)) hnot

/-- **Exact Multi-Step Filtering–History Law Factorization (`#7` Core Theorem):**
For EVERY horizon `n : ℕ`, EVERY observation path `y : Fin n → Y`, and EVERY terminal state `s`,
the joint behavioral history law factors identically as
`P(S_n = s, Y_{0:n} = y) = P(Y_{0:n} = y) * (obsFilterPosterior G b₀ π O n y).pmf s`. -/
theorem obsHistoryLaw_pmf_eq_marginal_mul_posterior (G : Game A) (b₀ : FinDist S)
    (π : ObsControl A Y) (O : S → FinDist Y) :
    ∀ (n : ℕ) (s : S) (y : Fin n → Y),
      (obsHistoryLaw G b₀ π O n).pmf (s, y) =
        (obsPathMarginal G b₀ π O n).pmf y * (obsFilterPosterior G b₀ π O n y).pmf s
  | 0, s, y => by
    have hmarg : (obsPathMarginal G b₀ π O 0).pmf y = 1 := by
      unfold obsPathMarginal obsHistoryLaw
      exact b₀.sum_one
    rw [hmarg, one_mul]
    rfl
  | n + 1, s', y => by
    let yprev : Fin n → Y := Fin.init y
    let ylast : Y := y (Fin.last n)
    have hsnoc : Fin.snoc yprev ylast = y := Fin.snoc_init_self y
    have hpost_eq :
        obsFilterPosterior G b₀ π O (n + 1) y =
          filterUpdate G (obsFilterPosterior G b₀ π O n yprev) (π (obsVecToList yprev))
            (fun u => (O u).pmf ylast) (fun u => (O u).nonneg ylast) := by
      rw [← hsnoc]
      exact obsFilterPosterior_snoc G b₀ π O yprev ylast
    let bprev : FinDist S := obsFilterPosterior G b₀ π O n yprev
    let pprev : ℝ := (obsPathMarginal G b₀ π O n).pmf yprev
    have hstep : ∀ u : S,
        (obsHistoryLaw G b₀ π O (n + 1)).pmf (u, y) =
          pprev * evidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast) u := by
      intro u
      rw [obsHistoryLaw_succ_pmf]
      have hih : ∀ s : S,
          (obsHistoryLaw G b₀ π O n).pmf (s, Fin.init y) = pprev * bprev.pmf s := fun s =>
        obsHistoryLaw_pmf_eq_marginal_mul_posterior G b₀ π O n s yprev
      simp_rw [hih]
      unfold evidence FinDist.expect
      have hpull :
          (∑ s : S, pprev * bprev.pmf s * (G.transition s (π (obsVecToList yprev) s)).pmf u) =
            pprev * ∑ s : S, bprev.pmf s * (G.transition s (π (obsVecToList yprev) s)).pmf u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      change (∑ s : S, pprev * bprev.pmf s * (G.transition s (π (obsVecToList yprev) s)).pmf u) *
          (O u).pmf ylast =
        pprev * ((∑ s : S, bprev.pmf s * (G.transition s (π (obsVecToList yprev) s)).pmf u) *
          (O u).pmf ylast)
      rw [hpull]
      ring
    have hmarg_succ : (obsPathMarginal G b₀ π O (n + 1)).pmf y =
        pprev * marginalEvidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast) := by
      unfold obsPathMarginal marginalEvidence
      simp_rw [hstep]
      rw [← Finset.mul_sum]
    rw [hstep s', hmarg_succ, hpost_eq]
    unfold filterUpdate
    by_cases hz : 0 < marginalEvidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast)
    · rw [dite_eq_left hz]
      have hbayes := filterDist_bayes G bprev (π (obsVecToList yprev))
        (fun t => (O t).pmf ylast) (fun t => (O t).nonneg ylast) hz s'
      have hev :
          (predictDist G bprev (π (obsVecToList yprev))).pmf s' * (O s').pmf ylast =
            evidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast) s' :=
        (evidence_eq_predict_mul G bprev (π (obsVecToList yprev))
          (fun t => (O t).pmf ylast) s').symm
      rw [hev] at hbayes
      calc pprev * evidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast) s'
          = pprev * ((filterDist G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast)
              (fun t => (O t).nonneg ylast) hz).pmf s' *
              marginalEvidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast)) := by
            rw [hbayes]
        _ = pprev * marginalEvidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast) *
              (filterDist G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast)
                (fun t => (O t).nonneg ylast) hz).pmf s' := by ring
    · rw [dite_eq_right hz]
      have h0 : marginalEvidence G bprev (π (obsVecToList yprev))
          (fun t => (O t).pmf ylast) = 0 :=
        le_antisymm (not_lt.mp hz)
          (marginalEvidence_nonneg G bprev _ _ (fun t => (O t).nonneg ylast))
      have hev0 : evidence G bprev (π (obsVecToList yprev)) (fun t => (O t).pmf ylast) s' = 0 := by
        have hle := Finset.single_le_sum
          (f := fun t => evidence G bprev (π (obsVecToList yprev)) (fun u => (O u).pmf ylast) t)
          (fun t _ => evidence_nonneg G bprev _ _ (fun u => (O u).nonneg ylast) t)
          (Finset.mem_univ s')
        have hge := evidence_nonneg G bprev (π (obsVecToList yprev)) (fun u => (O u).pmf ylast)
          (fun u => (O u).nonneg ylast) s'
        unfold marginalEvidence at h0
        linarith
      rw [h0, hev0]
      ring

/-- **Multi-Step Law of Iterated Posterior Expectation for Observation-Dependent Strategies:**
For every horizon `n : ℕ` and state observable `f : S → ℝ`, the expected terminal observable
under the `n`-step behavioral history law equals the marginal expectation over observation paths
of the recursive Bayesian posterior expectation `(obsFilterPosterior G b₀ π O n y).expect f`. -/
theorem expect_obsHistoryLaw_eq_expect_posterior (G : Game A) (b₀ : FinDist S)
    (π : ObsControl A Y) (O : S → FinDist Y) (n : ℕ) (f : S → ℝ) :
    (obsHistoryLaw G b₀ π O n).expect (fun p => f p.1) =
      (obsPathMarginal G b₀ π O n).expect
        (fun y => (obsFilterPosterior G b₀ π O n y).expect f) := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [obsHistoryLaw_pmf_eq_marginal_mul_posterior G b₀ π O n s y, mul_assoc]

omit [DecidableEq Y] in
/-- Compiling a belief-dependent policy `β` into an observation-dependent strategy
`π = obsControlOfBelief G b₀ O β` selects exactly `β (beliefAlongObs G b₀ π O hist)` at every
observation history `hist : List Y`. -/
theorem obsControlOfBelief_eq_apply_posterior (G : Game A) (b₀ : FinDist S)
    (O : S → FinDist Y) (β : BeliefControl S A) (hist : List Y) :
    obsControlOfBelief G b₀ O β hist =
      β (beliefAlongObs G b₀ (obsControlOfBelief G b₀ O β) O hist) := by
  suffices h :
      beliefOfBeliefControl G b₀ O β hist =
        beliefAlongObs G b₀ (obsControlOfBelief G b₀ O β) O hist by
    change β (beliefOfBeliefControl G b₀ O β hist) = _
    rw [h]
  induction hist with
  | nil => rfl
  | cons y rest ih =>
    simp only [beliefOfBeliefControl, beliefAlongObs]
    have hact :
        obsControlOfBelief G b₀ O β rest = β (beliefOfBeliefControl G b₀ O β rest) := rfl
    rw [hact, ih]

/-- **Multi-Step Stage Payoff Sufficiency of Belief-Based Strategies:**
Under a belief-based control policy `β`, the expected stage-`n` payoff of player `i` under the
full behavioral history law equals the marginal expectation over `n`-step observation paths of
the posterior expected stage payoff under `β (obsFilterPosterior ...)`. -/
theorem expect_stagePayoff_of_beliefControl (G : Game A) (b₀ : FinDist S)
    (O : S → FinDist Y) (β : BeliefControl S A) (n : ℕ) (i : I) :
    let π := obsControlOfBelief G b₀ O β
    (obsHistoryLaw G b₀ π O n).expect
        (fun p => (G.stageGame p.1).payoff i (π (obsVecToList p.2) p.1)) =
      (obsPathMarginal G b₀ π O n).expect (fun y =>
        let b := obsFilterPosterior G b₀ π O n y
        b.expect (fun s => (G.stageGame s).payoff i (β b s))) := by
  intro π
  unfold FinDist.expect
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  have hact : π (obsVecToList y) = β (obsFilterPosterior G b₀ π O n y) :=
    obsControlOfBelief_eq_apply_posterior G b₀ O β (obsVecToList y)
  rw [obsHistoryLaw_pmf_eq_marginal_mul_posterior G b₀ π O n s y, hact, mul_assoc]

end ObservationStrategies

end Uniform.Phase12

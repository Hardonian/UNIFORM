/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Bottom

/-! # Recurrent punishment by a superharmonic ceiling and equilibrium lifting -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Local response tests imply a ceiling even for deviations that never exit. -/
theorem punishment (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hp : ∀ h s (d : FinDist (A s i)),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i d)
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) (n : ℕ) (h : History A) (s : S) :
    G.stage (Function.update σ i τ) i n h s ≤ v s := by
  induction n generalizing h s with
  | _ =>
    have he : jointLaw (Function.update σ i τ) h s =
        FinDist.productD (Function.update (fun j => σ j h s) i (τ h s)) := by
      unfold jointLaw
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [Game.stage, he]
    first
    | exact (hp h s (τ h s)).1
    | refine le_trans (FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun u => ?_)
        (hp h s (τ h s)).2
      apply_assumption

/-- Pure-action one-step superharmonic bounds automatically extend to all mixed responses
`d : FinDist (A s i)`. -/
theorem superharmonic_of_pure_responses (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (h : History A) (s : S) [DecidableEq (A s i)]
    (hpure : ∀ b : A s i,
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (d : FinDist (A s i)) :
    let μ := FinDist.productD (Function.update (fun j => σ j h s) i d)
    μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
      μ.expect (fun a => (G.transition s a).expect v) ≤ v s := by
  constructor
  · rw [FinDist.expect_productD_update]
    refine le_trans (FinDist.expect_mono d (g := fun _ => v s) fun b => ?_) ?_
    · convert (hpure b).1
    · unfold FinDist.expect
      rw [← Finset.sum_mul, d.sum_one, one_mul]
  · rw [FinDist.expect_productD_update]
    refine le_trans (FinDist.expect_mono d (g := fun _ => v s) fun b => ?_) ?_
    · convert (hpure b).2
    · unfold FinDist.expect
      rw [← Finset.sum_mul, d.sum_one, one_mul]

/-- Pure-action superharmonic tests suffice to bound every future stage under arbitrary
behavioral deviations `τ`. -/
theorem punishment_of_pure [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hpure : ∀ h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) (n : ℕ) (h : History A) (s : S) :
    G.stage (Function.update σ i τ) i n h s ≤ v s :=
  punishment G σ i v (fun h s d => superharmonic_of_pure_responses G σ i v h s (hpure h s) d)
    τ n h s

/-- Superharmonic punishment lifts to every finite-horizon Cesàro average (`n ≥ 1`) under
arbitrary behavioral deviations `τ`. -/
theorem punishment_average [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hpure : ∀ h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) {n : ℕ} (hn : 1 ≤ n) (s : S) :
    average (G.stream s (Function.update σ i τ) i) n ≤ v s := by
  calc average (G.stream s (Function.update σ i τ) i) n
      ≤ average (fun _ => v s) n := by
        unfold average
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact Finset.sum_le_sum fun t _ => punishment_of_pure G σ i v hpure τ t [] s
    _ = v s := average_const (v s) hn

/-- Superharmonic punishment lifts to normalized `l`-discounted payoffs for every `0 < l < 1`
under arbitrary behavioral deviations `τ`. -/
theorem punishment_discounted [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hpure : ∀ h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (s : S) :
    discounted (G.stream s (Function.update σ i τ) i) l ≤ v s := by
  have hsum_dev :
      Summable (fun t : ℕ => l * (1 - l) ^ t * G.stream s (Function.update σ i τ) i t) :=
    discounted_summable (G.abs_stream_le_payoffBound s (Function.update σ i τ) i) hl0 hl1
  have hsum_const : Summable (fun t : ℕ => l * (1 - l) ^ t * v s) :=
    discounted_summable (B := |v s|) (fun _ => le_rfl) hl0 hl1
  calc discounted (G.stream s (Function.update σ i τ) i) l
      ≤ discounted (fun _ => v s) l := by
        unfold discounted
        exact hsum_dev.tsum_le_tsum
          (fun t => mul_le_mul_of_nonneg_left
            (punishment_of_pure G σ i v hpure τ t [] s)
            (mul_nonneg hl0.le (pow_nonneg (by linarith) t)))
          hsum_const
    _ = v s := discounted_const (v s) l hl0 hl1

/-- Exact on-path harmonic recursion: if stage reward and expected continuation both equal `v`,
then every future stage expectation equals `v`. -/
theorem harmonic_stage (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hh : ∀ h s,
      (jointLaw σ h s).expect ((G.stageGame s).payoff i) = v s ∧
        (jointLaw σ h s).expect (fun a => (G.transition s a).expect v) = v s)
    (n : ℕ) (h : History A) (s : S) :
    G.stage σ i n h s = v s := by
  induction n generalizing h s with
  | zero => exact (hh h s).1
  | succ n ih =>
    rw [Game.stage]
    calc (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => G.stage σ i n _ u))
        = (jointLaw σ h s).expect (fun a => (G.transition s a).expect v) := by
          refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun u => ?_
          exact ih _ u
      _ = v s := (hh h s).2

/-- **Behavioral Equilibrium from Cesàro Delivery and Pure-Action Superharmonic Ceilings:**
If for every `ε > 0` there is a behavioral profile `σ` delivering `v` within `ε` in Cesàro
average and satisfying one-step pure-action superharmonic ceilings `v s i + ε` against all
unilateral deviations (including non-exiting deviations on arbitrary cyclic state graphs),
then `v` is a uniform equilibrium payoff of `G` (for both Cesàro averages and discounted
evaluations). -/
theorem equilibrium_of_superharmonic_delivery [∀ s i, DecidableEq (A s i)]
    (G : Game A) (v : S → I → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A) (N : ℕ), 1 ≤ N ∧
        (∀ n ≥ N, ∀ s i, |average (G.stream s σ i) n - v s i| ≤ ε) ∧
        (∀ i h s (b : A s i),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff i) ≤ v s i + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i)) :
    G.IsUniformEquilibriumPayoff v := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  obtain ⟨σ, N, hN, havg, hsup⟩ := h (ε / 2) (half_pos hε)
  refine ⟨σ, N, hN, fun n hn => ?_⟩
  rw [Game.delivers_iff]
  intro s i
  have hval := havg n hn s i
  constructor
  · exact hval.trans (by linarith)
  · intro τ
    have hshift : ∀ h' s' (b : A s' i),
        let μ := FinDist.productD (Function.update (fun j => σ j h' s') i (FinDist.pure b))
        μ.expect ((G.stageGame s').payoff i) ≤ v s' i + ε / 2 ∧
          μ.expect (fun a => (G.transition s' a).expect (fun u => v u i + ε / 2)) ≤
            v s' i + ε / 2 := by
      intro h' s' b
      obtain ⟨hpay, htrans⟩ := hsup i h' s' b
      refine ⟨hpay, ?_⟩
      have hexp : ∀ a,
          (G.transition s' a).expect (fun u => v u i + ε / 2) =
            (G.transition s' a).expect (fun u => v u i) + ε / 2 := by
        intro a
        unfold FinDist.expect
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (G.transition s' a).sum_one, one_mul]
      simp_rw [hexp]
      let μ := FinDist.productD (Function.update (fun j => σ j h' s') i (FinDist.pure b))
      have hμ : μ.expect (fun a => (G.transition s' a).expect (fun u => v u i) + ε / 2) =
          μ.expect (fun a => (G.transition s' a).expect (fun u => v u i)) + ε / 2 := by
        unfold FinDist.expect
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
      rw [hμ]
      linarith
    have hdev := punishment_average G σ i (fun u => v u i + ε / 2) hshift τ (le_trans hN hn) s
    have hlow := (abs_le.mp hval).1
    linarith

/-- One-shot behavioral equilibrium theorem: any profile `σ` that is harmonic for `v` on path
and satisfies pure-action superharmonic ceilings for every player induces a uniform equilibrium
payoff `v` on an arbitrary finite state graph. -/
theorem equilibrium_of_harmonic_superharmonic [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (v : S → I → ℝ)
    (hharm : ∀ i h s,
      (jointLaw σ h s).expect ((G.stageGame s).payoff i) = v s i ∧
        (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => v u i)) = v s i)
    (hsup : ∀ i h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s i ∧
        μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i) :
    G.IsUniformEquilibriumPayoff v := by
  refine equilibrium_of_superharmonic_delivery G v fun ε hε => ⟨σ, 1, le_rfl, ?_, ?_⟩
  · intro n hn s i
    have hfun : G.stream s σ i = fun _ => v s i :=
      funext fun t => harmonic_stage G σ i (fun u => v u i) (hharm i) t [] s
    rw [hfun, average_const (v s i) hn, sub_self, abs_zero]
    exact hε.le
  · intro i h s b
    obtain ⟨hp, ht⟩ := hsup i h s b
    exact ⟨by linarith, ht⟩

/-- Two-player (`I = Fin 2`) pure-action superharmonic equilibrium criterion on arbitrary
finite state graphs: explicitly splits player `0` and player `1` pure-response ceilings against
behavioral opponent play `σ`. -/
theorem twoPlayer_equilibrium_of_pure_superharmonic
    {A2 : S → Fin 2 → Type} [∀ s i, Fintype (A2 s i)] [∀ s i, DecidableEq (A2 s i)]
    (G : Game (I := Fin 2) (S := S) A2) (v : S → Fin 2 → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A2) (N : ℕ), 1 ≤ N ∧
        (∀ n ≥ N, ∀ s i, |average (G.stream s σ i) n - v s i| ≤ ε) ∧
        (∀ h s (b : A2 s 0),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) 0 (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff 0) ≤ v s 0 + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u 0)) ≤ v s 0) ∧
        (∀ h s (b : A2 s 1),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) 1 (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff 1) ≤ v s 1 + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u 1)) ≤ v s 1)) :
    G.IsUniformEquilibriumPayoff v := by
  refine equilibrium_of_superharmonic_delivery G v fun ε hε => ?_
  obtain ⟨σ, N, hN, havg, h0, h1⟩ := h ε hε
  refine ⟨σ, N, hN, havg, fun i h' s b => ?_⟩
  fin_cases i
  · exact h0 h' s b
  · exact h1 h' s b

section CommunicatingBlock

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Uniform.Phase11.CommunicatingComponents

/-- A finite communicating block (strongly connected nonempty subset of states) of `G`. -/
def IsCommunicatingBlock (G : Game A) (B : Finset S) : Prop :=
  B.Nonempty ∧ ∀ s ∈ B, ∀ t ∈ B, Communicates G s t

/-- Every minimal closed component (bottom communicating class) is a communicating block. -/
theorem isCommunicatingBlock_of_minimalClosedSet [DecidableEq S]
    {G : Game A} {M : Finset S} (hM : IsMinimalClosedSet G M) :
    IsCommunicatingBlock G M :=
  ⟨hM.1, fun _ hs _ ht => minimalClosedSet_communicates hM hs ht⟩

/-- A stationary behavioral profile generated by state-dependent mixed action profiles
`x : ∀ s i, FinDist (A s i)`. -/
def stationaryProfile (x : ∀ s i, FinDist (A s i)) : Profile A :=
  fun i _ s => x s i

omit [Fintype S] in
lemma jointLaw_stationaryProfile (x : ∀ s i, FinDist (A s i)) (h : History A) (s : S) :
    jointLaw (stationaryProfile x) h s = FinDist.productD (x s) := rfl

/-- Subharmonic lower-bound induction: if every stage gives at least `v s - ε` immediately and
has expected continuation at least `v s`, then every future stage expectation is at least
`v s - ε`. -/
theorem subharmonic_stage (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ) (ε : ℝ)
    (hsub : ∀ h s,
      v s - ε ≤ (jointLaw σ h s).expect ((G.stageGame s).payoff i) ∧
        v s ≤ (jointLaw σ h s).expect (fun a => (G.transition s a).expect v))
    (n : ℕ) (h : History A) (s : S) :
    v s - ε ≤ G.stage σ i n h s := by
  induction n generalizing h s with
  | zero => exact (hsub h s).1
  | succ n ih =>
    rw [Game.stage]
    have hshift :
        (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => v u - ε)) =
          (jointLaw σ h s).expect (fun a => (G.transition s a).expect v) - ε := by
      have hexp : ∀ a,
          (G.transition s a).expect (fun u => v u - ε) = (G.transition s a).expect v - ε := by
        intro a
        unfold FinDist.expect
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          (G.transition s a).sum_one, one_mul]
      simp_rw [hexp]
      unfold FinDist.expect
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (jointLaw σ h s).sum_one, one_mul]
    have hge :
        (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => v u - ε)) ≤
          (jointLaw σ h s).expect
            (fun a => (G.transition s a).expect (fun u => G.stage σ i n (⟨s, a⟩ :: h) u)) :=
      FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun u => ih (⟨s, a⟩ :: h) u
    linarith [(hsub h s).2]

/-- Subharmonic lower-bound lifting to finite-horizon Cesàro averages (`n ≥ 1`). -/
theorem subharmonic_average (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ) (ε : ℝ)
    (hsub : ∀ h s,
      v s - ε ≤ (jointLaw σ h s).expect ((G.stageGame s).payoff i) ∧
        v s ≤ (jointLaw σ h s).expect (fun a => (G.transition s a).expect v))
    {n : ℕ} (hn : 1 ≤ n) (s : S) :
    v s - ε ≤ average (G.stream s σ i) n := by
  calc v s - ε
      = average (fun _ => v s - ε) n := (average_const (v s - ε) hn).symm
    _ ≤ average (G.stream s σ i) n := by
        unfold average
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact Finset.sum_le_sum fun t _ => subharmonic_stage G σ i v ε hsub t [] s

section BlockExit

variable [DecidableEq S]

/-- One-step probability of remaining inside block `B` from state `s` under joint action `a`. -/
def blockStayProb (G : Game A) (B : Finset S) (s : S) (a : JointAction A s) : ℝ :=
  ∑ u ∈ B, (G.transition s a).pmf u

/-- One-step probability of exiting block `B` from state `s` under joint action `a`. -/
def blockExitProb (G : Game A) (B : Finset S) (s : S) (a : JointAction A s) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => u ∉ B), (G.transition s a).pmf u

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] [DecidableEq S] in
lemma blockStayProb_nonneg (G : Game A) (B : Finset S) (s : S) (a : JointAction A s) :
    0 ≤ blockStayProb G B s a :=
  Finset.sum_nonneg fun u _ => (G.transition s a).nonneg u

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
lemma blockExitProb_nonneg (G : Game A) (B : Finset S) (s : S) (a : JointAction A s) :
    0 ≤ blockExitProb G B s a :=
  Finset.sum_nonneg fun u _ => (G.transition s a).nonneg u

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
lemma blockStayProb_add_blockExitProb (G : Game A) (B : Finset S) (s : S) (a : JointAction A s) :
    blockStayProb G B s a + blockExitProb G B s a = 1 := by
  unfold blockStayProb blockExitProb
  have hB : (∑ u ∈ B, (G.transition s a).pmf u) =
      ∑ u ∈ Finset.univ.filter (fun u => u ∈ B), (G.transition s a).pmf u := by
    congr 1
    ext u
    simp
  rw [hB, Finset.sum_filter_add_sum_filter_not]
  exact (G.transition s a).sum_one

lemma blockExitProb_eq_zero_of_closed {G : Game A} {B : Finset S} (hB : IsClosedSet G B)
    {s : S} (hs : s ∈ B) (a : JointAction A s) :
    blockExitProb G B s a = 0 := by
  unfold blockExitProb
  refine Finset.sum_eq_zero fun u hu => ?_
  exact isClosedSet_pmf_eq_zero hB hs a (Finset.mem_filter.mp hu).2

/-- Unnormalized expected exit continuation payoff `∑_{u ∉ B} q(s, a)(u) * w(u)`. -/
def blockExitPayoff (G : Game A) (B : Finset S) (w : S → ℝ) (s : S) (a : JointAction A s) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => u ∉ B), (G.transition s a).pmf u * w u

/-- Normalized conditional block-exit distribution on `S` (supported on `S \ B`) whenever
`blockExitProb G B s a > 0`. -/
def blockExitDist (G : Game A) (B : Finset S) (s : S) (a : JointAction A s)
    (hpos : 0 < blockExitProb G B s a) : FinDist S where
  pmf u := if u ∉ B then (G.transition s a).pmf u / blockExitProb G B s a else 0
  nonneg u := by
    by_cases hu : u ∈ B
    · simp [hu]
    · simp only [hu, not_false_eq_true, ↓reduceIte]
      exact div_nonneg ((G.transition s a).nonneg u) hpos.le
  sum_one := by
    have hsum :
        (∑ u : S, if u ∉ B then (G.transition s a).pmf u / blockExitProb G B s a else 0) =
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ B),
            (G.transition s a).pmf u / blockExitProb G B s a := by
      rw [Finset.sum_filter]
    rw [hsum, ← Finset.sum_div]
    exact div_self (ne_of_gt hpos)

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
lemma blockExitDist_pmf_of_mem (G : Game A) (B : Finset S) (s : S) (a : JointAction A s)
    (hpos : 0 < blockExitProb G B s a) {u : S} (hu : u ∈ B) :
    (blockExitDist G B s a hpos).pmf u = 0 := by
  simp [blockExitDist, hu]

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
lemma blockExitDist_expect (G : Game A) (B : Finset S) (w : S → ℝ) (s : S) (a : JointAction A s)
    (hpos : 0 < blockExitProb G B s a) :
    (blockExitDist G B s a hpos).expect w =
      blockExitPayoff G B w s a / blockExitProb G B s a := by
  unfold FinDist.expect blockExitDist blockExitPayoff
  dsimp only
  have hterm : ∀ u : S,
      (if u ∉ B then (G.transition s a).pmf u / blockExitProb G B s a else 0) * w u =
        if u ∉ B then ((G.transition s a).pmf u * w u) / blockExitProb G B s a else 0 := by
    intro u
    by_cases hu : u ∈ B
    · simp [hu]
    · simp only [hu, not_false_eq_true, ↓reduceIte]
      ring
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← Finset.sum_div]

/-- One-step block-exit payoff drift relative to block target `c`:
`∑_{u ∉ B} q(s, a)(u) * (v(u) - c)`. -/
def blockExitDrift (G : Game A) (B : Finset S) (v : S → ℝ) (c : ℝ)
    (s : S) (a : JointAction A s) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => u ∉ B), (G.transition s a).pmf u * (v u - c)

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
lemma blockExitDrift_eq_sub (G : Game A) (B : Finset S) (v : S → ℝ) (c : ℝ)
    (s : S) (a : JointAction A s) :
    blockExitDrift G B v c s a = blockExitPayoff G B v s a - blockExitProb G B s a * c := by
  unfold blockExitDrift blockExitPayoff blockExitProb
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
lemma blockExitDrift_eq_prob_mul_expect (G : Game A) (B : Finset S) (v : S → ℝ) (c : ℝ)
    (s : S) (a : JointAction A s) (hpos : 0 < blockExitProb G B s a) :
    blockExitDrift G B v c s a =
      blockExitProb G B s a * ((blockExitDist G B s a hpos).expect v - c) := by
  rw [blockExitDrift_eq_sub, blockExitDist_expect G B v s a hpos]
  have hne : blockExitProb G B s a ≠ 0 := ne_of_gt hpos
  field_simp [hne]

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
/-- Exact stay/exit decomposition for any payoff vector `v` constant (`= c`) on block `B`:
`E_{q(s,a)}[v] = c + blockExitDrift G B v c s a`. -/
theorem expect_transition_eq_add_blockExitDrift (G : Game A) (B : Finset S) (v : S → ℝ) (c : ℝ)
    (hconst : ∀ u ∈ B, v u = c) (s : S) (a : JointAction A s) :
    (G.transition s a).expect v = c + blockExitDrift G B v c s a := by
  unfold FinDist.expect blockExitDrift
  have hsplit :
      (∑ u : S, (G.transition s a).pmf u * v u) =
        (∑ u ∈ B, (G.transition s a).pmf u * v u) +
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ B), (G.transition s a).pmf u * v u := by
    have hB : (∑ u ∈ B, (G.transition s a).pmf u * v u) =
        ∑ u ∈ Finset.univ.filter (fun u => u ∈ B), (G.transition s a).pmf u * v u := by
      congr 1
      ext u
      simp
    rw [hB]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ B)
      (fun u => (G.transition s a).pmf u * v u)).symm
  rw [hsplit]
  have hstay : (∑ u ∈ B, (G.transition s a).pmf u * v u) = blockStayProb G B s a * c := by
    unfold blockStayProb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => by rw [hconst u hu]
  rw [hstay]
  have hpart := blockStayProb_add_blockExitProb G B s a
  have hsub :
      (∑ u ∈ Finset.univ.filter (fun u => u ∉ B), (G.transition s a).pmf u * (v u - c)) =
        (∑ u ∈ Finset.univ.filter (fun u => u ∉ B), (G.transition s a).pmf u * v u) -
          blockExitProb G B s a * c := by
    unfold blockExitProb
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsub]
  have hstay_eq : blockStayProb G B s a = 1 - blockExitProb G B s a := by linarith
  rw [hstay_eq]
  ring

/-- On a block where `v` is constant `c`, expected continuation under any action distribution `μ`
equals `c + μ.expect (blockExitDrift G B v c s)`. -/
theorem expect_continuation_eq_add_blockExitDrift (G : Game A) (B : Finset S) (v : S → ℝ) (c : ℝ)
    (hconst : ∀ u ∈ B, v u = c) (s : S) (μ : FinDist (JointAction A s)) :
    μ.expect (fun a => (G.transition s a).expect v) =
      c + μ.expect (blockExitDrift G B v c s) := by
  simp_rw [expect_transition_eq_add_blockExitDrift G B v c hconst s]
  unfold FinDist.expect
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]

/-- **Vieille Communicating-Block Reduction (`I = Fin 2`):**
On a two-player stochastic game with a communicating block `B` where target payoff `v` takes
constant value `c : Fin 2 → ℝ`, any `ε`-family of behavioral profiles with:
- on `B`: non-negative on-path exit-payoff drift (`0 ≤ E[blockExitDrift]`) with stage payoff
  `≥ c i - ε`, and non-positive unilateral pure-deviation exit-payoff drift
  (`E[blockExitDrift] ≤ 0`) with stage payoff `≤ c i + ε`,
- off `B`: subharmonic on-path delivery and pure-action superharmonic ceilings,
induces all Cesàro delivery and pure-response superharmonic hypotheses of
`twoPlayer_equilibrium_of_pure_superharmonic`, yielding `G.IsUniformEquilibriumPayoff v`. -/
theorem twoPlayer_equilibrium_of_communicatingBlock_exitDrift
    {A2 : S → Fin 2 → Type} [∀ s i, Fintype (A2 s i)] [∀ s i, DecidableEq (A2 s i)]
    (G : Game (I := Fin 2) (S := S) A2)
    (B : Finset S) (_hB : IsCommunicatingBlock G B)
    (v : S → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hconst : ∀ s ∈ B, ∀ i, v s i = c i)
    (hprof : ∀ ε : ℝ, 0 < ε →
      ∃ σ : Profile A2,
        (∀ h s, s ∈ B → ∀ i,
          c i - ε ≤ (jointLaw σ h s).expect ((G.stageGame s).payoff i) ∧
            0 ≤ (jointLaw σ h s).expect (blockExitDrift G B (fun u => v u i) (c i) s)) ∧
        (∀ h s, s ∈ B → ∀ i (b : A2 s i),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff i) ≤ c i + ε ∧
            μ.expect (blockExitDrift G B (fun u => v u i) (c i) s) ≤ 0) ∧
        (∀ h s, s ∉ B → ∀ i,
          v s i - ε ≤ (jointLaw σ h s).expect ((G.stageGame s).payoff i) ∧
            v s i ≤ (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => v u i))) ∧
        (∀ h s, s ∉ B → ∀ i (b : A2 s i),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff i) ≤ v s i + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i)) :
    G.IsUniformEquilibriumPayoff v := by
  refine twoPlayer_equilibrium_of_pure_superharmonic G v fun ε hε => ?_
  obtain ⟨σ, hBon, hBdev, hCoff, hCdev⟩ := hprof ε hε
  have hsupAll : ∀ i h s (b : A2 s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s i + ε ∧
        μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i := by
    intro i h s b
    by_cases hs : s ∈ B
    · obtain ⟨hpay, hdrift⟩ := hBdev h s hs i b
      refine ⟨by rw [hconst s hs i]; exact hpay, ?_⟩
      rw [hconst s hs i,
        expect_continuation_eq_add_blockExitDrift G B (fun u => v u i) (c i)
          (fun u hu => hconst u hu i) s]
      linarith
    · exact hCdev h s hs i b
  have hsubAll : ∀ i h s,
      v s i - ε ≤ (jointLaw σ h s).expect ((G.stageGame s).payoff i) ∧
        v s i ≤ (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => v u i)) := by
    intro i h s
    by_cases hs : s ∈ B
    · obtain ⟨hpay, hdrift⟩ := hBon h s hs i
      refine ⟨by rw [hconst s hs i]; exact hpay, ?_⟩
      rw [hconst s hs i,
        expect_continuation_eq_add_blockExitDrift G B (fun u => v u i) (c i)
          (fun u hu => hconst u hu i) s]
      linarith
    · exact hCoff h s hs i
  refine ⟨σ, 1, le_rfl, ?_, fun h s b => hsupAll 0 h s b, fun h s b => hsupAll 1 h s b⟩
  intro n hn s i
  have hlow := subharmonic_average G σ i (fun u => v u i) ε (hsubAll i) hn s
  have hshift : ∀ h' s' (b : A2 s' i),
      let μ := FinDist.productD (Function.update (fun j => σ j h' s') i (FinDist.pure b))
      μ.expect ((G.stageGame s').payoff i) ≤ v s' i + ε ∧
        μ.expect (fun a => (G.transition s' a).expect (fun u => v u i + ε)) ≤ v s' i + ε := by
    intro h' s' b
    obtain ⟨hpay, htrans⟩ := hsupAll i h' s' b
    refine ⟨hpay, ?_⟩
    have hexp : ∀ a,
        (G.transition s' a).expect (fun u => v u i + ε) =
          (G.transition s' a).expect (fun u => v u i) + ε := by
      intro a
      unfold FinDist.expect
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        (G.transition s' a).sum_one, one_mul]
    simp_rw [hexp]
    let μ := FinDist.productD (Function.update (fun j => σ j h' s') i (FinDist.pure b))
    have hμ : μ.expect (fun a => (G.transition s' a).expect (fun u => v u i) + ε) =
        μ.expect (fun a => (G.transition s' a).expect (fun u => v u i)) + ε := by
      unfold FinDist.expect
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
    rw [hμ]
    linarith
  have hhigh := punishment_average G σ i (fun u => v u i + ε) hshift (σ i) hn s
  have hupd : Function.update σ i (σ i) = σ := Function.update_eq_self i σ
  rw [hupd] at hhigh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Stationary Communicating-Block Equilibrium Theorem (`I = Fin 2`):**
Specializes `twoPlayer_equilibrium_of_communicatingBlock_exitDrift` to a nearly-stationary
family of state-dependent mixed profiles `x : ∀ s i, FinDist (A2 s i)` with non-negative on-path
block-exit payoff drift and non-positive pure-deviation block-exit drift. -/
theorem twoPlayer_equilibrium_of_stationary_communicatingBlock
    {A2 : S → Fin 2 → Type} [∀ s i, Fintype (A2 s i)] [∀ s i, DecidableEq (A2 s i)]
    (G : Game (I := Fin 2) (S := S) A2)
    (B : Finset S) (hB : IsCommunicatingBlock G B)
    (v : S → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hconst : ∀ s ∈ B, ∀ i, v s i = c i)
    (hstat : ∀ ε : ℝ, 0 < ε →
      ∃ x : ∀ s i, FinDist (A2 s i),
        (∀ s ∈ B, ∀ i,
          c i - ε ≤ (FinDist.productD (x s)).expect ((G.stageGame s).payoff i) ∧
            0 ≤ (FinDist.productD (x s)).expect
              (blockExitDrift G B (fun u => v u i) (c i) s)) ∧
        (∀ s ∈ B, ∀ i (b : A2 s i),
          let μ := FinDist.productD (Function.update (x s) i (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff i) ≤ c i + ε ∧
            μ.expect (blockExitDrift G B (fun u => v u i) (c i) s) ≤ 0) ∧
        (∀ s ∉ B, ∀ i,
          v s i - ε ≤ (FinDist.productD (x s)).expect ((G.stageGame s).payoff i) ∧
            v s i ≤ (FinDist.productD (x s)).expect
              (fun a => (G.transition s a).expect (fun u => v u i))) ∧
        (∀ s ∉ B, ∀ i (b : A2 s i),
          let μ := FinDist.productD (Function.update (x s) i (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff i) ≤ v s i + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i)) :
    G.IsUniformEquilibriumPayoff v := by
  refine twoPlayer_equilibrium_of_communicatingBlock_exitDrift G B hB v c hconst fun ε hε => ?_
  obtain ⟨x, hBon, hBdev, hCoff, hCdev⟩ := hstat ε hε
  refine ⟨stationaryProfile x, fun _ s hs i => hBon s hs i, fun _ s hs i b => hBdev s hs i b,
    fun _ s hs i => hCoff s hs i, fun _ s hs i b => hCdev s hs i b⟩

end BlockExit

end CommunicatingBlock

end Uniform.Phase12

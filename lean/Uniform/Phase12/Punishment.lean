/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Bottom
public import Uniform.Phase12.Series
public import Uniform.Cardozo.ProtectedProduct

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

/-! ## Section 3: Vanishing-Discount Limits, Exit-Lottery Selection & Puiseux Minmax Punishment -/

section VanishingDiscountExitSelection

open Filter Topology
open Uniform.Phase10.MertensNeyman1981 Uniform.Phase11.MatrixMinmax
open Uniform.Phase11.SemialgCurve Uniform.Phase11.MertensNeymanProof

/-- A stationary `l`-discounted Nash equilibrium `(w, x)` of `G` satisfies the exact
Bellman equation on path and one-step pure-deviation Bellman ceilings at every state
and player. -/
def IsDiscountedStationaryEq [∀ s i, DecidableEq (A s i)] (G : Game A) (l : ℝ) (w : S → I → ℝ)
    (x : ∀ s i, FinDist (A s i)) : Prop :=
  (∀ s i,
    w s i = l * (FinDist.productD (x s)).expect ((G.stageGame s).payoff i) +
      (1 - l) * (FinDist.productD (x s)).expect
        (fun a => (G.transition s a).expect (fun u => w u i))) ∧
  (∀ s i (b : A s i),
    let μ := FinDist.productD (Function.update (x s) i (FinDist.pure b))
    l * μ.expect ((G.stageGame s).payoff i) +
      (1 - l) * μ.expect (fun a => (G.transition s a).expect (fun u => w u i)) ≤ w s i)

open Uniform.Cardozo in
/-- Simultaneously update all action rows by Nash's excess gains and all continuation
values by the Bellman operator. The payoff box and each simplex are invariant. -/
theorem exists_discountedStationaryEq [∀ s i, Nonempty (A s i)] [∀ s i, DecidableEq (A s i)]
    (G : Game A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ w x, IsDiscountedStationaryEq G l w x := by
  classical
  let J := (S × I) ⊕ (Σ s, Σ i, A s i)
  let B := G.payoffBound + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos G.payoffBound_nonneg one_pos
  let w := fun (u : J → ℝ) s i => B * (2 * u (.inl (s, i)) - 1)
  let p : ∀ s i, FinDist (A s i) := fun _ _ => FinDist.pure (Classical.arbitrary _)
  let x := fun (u : J → ℝ) s i => toSimplex (p s i) (fun a => u (.inr ⟨s, i, a⟩))
  let score := fun (u : J → ℝ) s i (a : JointAction A s) =>
    l * (G.stageGame s).payoff i a + (1 - l) * (G.transition s a).expect (fun t => w u t i)
  let v := fun (u : J → ℝ) s i (b : A s i) =>
    (FinDist.productD (Function.update (x u s) i (FinDist.pure b))).expect (score u s i)
  let Q := fun u s i => gainUpdate (x u s i) (v u s i)
  let z := fun u s i => (FinDist.productD (x u s)).expect (score u s i)
  let F := fun (u : J → ℝ) (j : J) => match j with
    | .inl (s, i) => (max (-B) (min B (z u s i)) / B + 1) / 2
    | .inr ⟨s, i, a⟩ => (Q u s i).pmf a
  have hx (s : S) (i : I) (a : A s i) : Continuous fun u => (x u s i).pmf a :=
    (continuous_toSimplex (p s i) a).comp (continuous_pi fun b =>
      continuous_apply (Sum.inr ⟨s, i, b⟩ : J))
  have hscore (s : S) (i : I) (a : JointAction A s) : Continuous fun u => score u s i a := by
    refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_))
    exact continuous_const.mul (continuous_const.mul
      ((continuous_const.mul (continuous_apply (Sum.inl (t, i) : J))).sub continuous_const))
  have hF : Continuous F := by
    apply continuous_pi
    rintro (⟨s, i⟩ | ⟨s, i, a⟩)
    · have hz : Continuous fun u => z u s i :=
        continuous_finsetSum _ fun b _ =>
          (continuous_finsetProd _ fun j _ => hx s j (b j)).mul (hscore s i b)
      exact ((((continuous_const.max (continuous_const.min hz)).div continuous_const
        fun _ => hB.ne').add continuous_const).div_const 2)
    · refine continuous_gainUpdate (fun u => x u s i) (fun u => v u s i) (hx s i) ?_ a
      intro b
      refine continuous_finsetSum _ fun c _ => Continuous.mul ?_ (hscore s i c)
      refine continuous_finsetProd _ fun j _ => ?_
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact continuous_const
      · simp only [Function.update_of_ne hj]
        exact hx s j (c j)
  have hb (u : J → ℝ) (j : J) : F u j ∈ Set.Icc (0 : ℝ) 1 := by
    rcases j with ⟨s, i⟩ | ⟨s, i, a⟩
    · have hlow : -1 ≤ max (-B) (min B (z u s i)) / B := by
        rw [le_div_iff₀ hB, neg_one_mul]
        exact le_max_left _ _
      have hup : max (-B) (min B (z u s i)) / B ≤ 1 := by
        rw [div_le_iff₀ hB, one_mul]
        exact max_le (by linarith) (min_le_left _ _)
      exact ⟨by dsimp [F]; linarith, by dsimp [F]; linarith⟩
    · exact ⟨(Q u s i).nonneg _, (Finset.single_le_sum (fun a _ => (Q u s i).nonneg a)
        (Finset.mem_univ a)).trans (Q u s i).sum_one.le⟩
  obtain ⟨u, hu⟩ := finite_fixedPoint F hF hb
  have hw (s : S) (i : I) : |w u s i| ≤ B := by
    have h := hb u (.inl (s, i))
    rw [← hu] at h
    rw [abs_le]
    exact ⟨by dsimp [w]; nlinarith [h.1], by dsimp [w]; nlinarith [h.2]⟩
  have hz (s : S) (i : I) : w u s i = z u s i := by
    have hval : |z u s i| ≤ B := by
      apply FinDist.abs_expect_le
      intro a
      have hpay : |(G.stageGame s).payoff i a| ≤ B :=
        (G.abs_payoff_le_payoffBound i s a).trans (le_add_of_nonneg_right zero_le_one)
      have hc := (G.transition s a).abs_expect_le (fun t => hw t i)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos (sub_pos.mpr hl1)]
      exact (add_le_add (mul_le_mul_of_nonneg_left hpay hl0.le)
        (mul_le_mul_of_nonneg_left hc (sub_pos.mpr hl1).le)).trans (by linarith)
    have he := congrFun hu (.inl (s, i))
    dsimp only [F] at he
    rw [min_eq_right (abs_le.mp hval).2, max_eq_right (abs_le.mp hval).1] at he
    unfold w
    rw [he]
    field_simp
    ring
  have hbell (s : S) (i : I) (μ : FinDist (JointAction A s)) :
      μ.expect (score u s i) = l * μ.expect ((G.stageGame s).payoff i) +
        (1 - l) * μ.expect (fun a => (G.transition s a).expect (fun t => w u t i)) := by
    unfold score
    rw [FinDist.expect_add]
    unfold FinDist.expect
    simp only [Finset.mul_sum, mul_left_comm]
  refine ⟨w u, x u, fun s i => (hz s i).trans (hbell s i _), fun s i b => ?_⟩
  have hi : x u s i = Q u s i := by
    have he : (fun a => u (.inr ⟨s, i, a⟩)) = (Q u s i).pmf :=
      funext fun a => congrFun hu (.inr ⟨s, i, a⟩)
    unfold x
    rw [he]
    exact toSimplex_pmf _ _
  have hm := FinDist.expect_productD_update (x u s) i (x u s i) (score u s i)
  rw [Function.update_eq_self] at hm
  dsimp only
  rw [← hbell, hz]
  have he : (x u s i).expect (v u s i) = z u s i := by
    unfold z v
    rw [hm]
    apply FinDist.expect_congr
    intro a
    congr 3
    ext b
    simp [FinDist.pure]
  rw [← he]
  exact gainUpdate_optimal (x u s i) (v u s i) hi b

/-- Every stationary `l`-discounted equilibrium payoff (`0 < l < 1`) is uniformly bounded by
`G.payoffBound`. -/
theorem abs_le_payoffBound_of_discountedStationaryEq [∀ s i, DecidableEq (A s i)]
    (G : Game A) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) {w : S → I → ℝ} {x : ∀ s i, FinDist (A s i)}
    (heq : IsDiscountedStationaryEq G l w x) (s : S) (i : I) :
    |w s i| ≤ G.payoffBound := by
  have hSne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  obtain ⟨smax, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun u => w u i) hSne
  obtain ⟨smin, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun u => w u i) hSne
  have hup : w smax i ≤ G.payoffBound := by
    have hb := heq.1 smax i
    have hr : (FinDist.productD (x smax)).expect ((G.stageGame smax).payoff i) ≤ G.payoffBound :=
      le_trans (le_abs_self _) (FinDist.abs_expect_le _ fun a => G.abs_payoff_le_payoffBound _ _ _)
    have hc : (FinDist.productD (x smax)).expect
        (fun a => (G.transition smax a).expect (fun u => w u i)) ≤ w smax i := by
      calc (FinDist.productD (x smax)).expect
            (fun a => (G.transition smax a).expect (fun u => w u i))
          ≤ (FinDist.productD (x smax)).expect (fun _ => w smax i) :=
            FinDist.expect_mono _ fun a =>
              le_trans (FinDist.expect_mono _ fun u => hmax u (Finset.mem_univ u))
                (by rw [FinDist.expect_const])
        _ = w smax i := FinDist.expect_const _ _
    have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1.le
    have hle : w smax i ≤ l * G.payoffBound + (1 - l) * w smax i := by
      calc w smax i
          = l * (FinDist.productD (x smax)).expect ((G.stageGame smax).payoff i) +
              (1 - l) * (FinDist.productD (x smax)).expect
                (fun a => (G.transition smax a).expect (fun u => w u i)) := hb
        _ ≤ l * G.payoffBound + (1 - l) * w smax i :=
            add_le_add (mul_le_mul_of_nonneg_left hr hl0.le) (mul_le_mul_of_nonneg_left hc h1l)
    nlinarith
  have hlo : -G.payoffBound ≤ w smin i := by
    have hb := heq.1 smin i
    have hr : -G.payoffBound ≤
        (FinDist.productD (x smin)).expect ((G.stageGame smin).payoff i) := by
      have habs : |(FinDist.productD (x smin)).expect ((G.stageGame smin).payoff i)| ≤
          G.payoffBound :=
        FinDist.abs_expect_le _ fun a => G.abs_payoff_le_payoffBound _ _ _
      linarith [(abs_le.mp habs).1]
    have hc : w smin i ≤ (FinDist.productD (x smin)).expect
        (fun a => (G.transition smin a).expect (fun u => w u i)) := by
      calc w smin i = (FinDist.productD (x smin)).expect (fun _ => w smin i) :=
            (FinDist.expect_const _ _).symm
        _ ≤ (FinDist.productD (x smin)).expect
              (fun a => (G.transition smin a).expect (fun u => w u i)) :=
            FinDist.expect_mono _ fun a =>
              le_trans (by rw [FinDist.expect_const])
                (FinDist.expect_mono _ fun u => hmin u (Finset.mem_univ u))
    have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1.le
    have hge : l * (-G.payoffBound) + (1 - l) * w smin i ≤ w smin i := by
      calc l * (-G.payoffBound) + (1 - l) * w smin i
          ≤ l * (FinDist.productD (x smin)).expect ((G.stageGame smin).payoff i) +
              (1 - l) * (FinDist.productD (x smin)).expect
                (fun a => (G.transition smin a).expect (fun u => w u i)) :=
            add_le_add (mul_le_mul_of_nonneg_left hr hl0.le) (mul_le_mul_of_nonneg_left hc h1l)
        _ = w smin i := hb.symm
    nlinarith
  exact abs_le.mpr ⟨le_trans hlo (hmin s (Finset.mem_univ s)),
    le_trans (hmax s (Finset.mem_univ s)) hup⟩

/-- Finite sums of convergent sequences converge. -/
lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite products of convergent sequences converge. -/
lemma tendsto_prod_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hb ih =>
    simp_rw [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Sequential Compactness Extraction for Vanishing-Discount Equilibria:**
Any sequence of stationary `l_n`-discounted equilibria `(w_n, x_n)` (`0 < l_n < 1`, `l_n → 0`)
admits a convergent subsequence `φ` with limiting payoff vector `v : S → I → ℝ` and limiting
stationary mixed profile `x : ∀ s i, FinDist (A s i)`. -/
theorem vanishingDiscount_cluster_point [∀ s i, DecidableEq (A s i)] (G : Game A)
    (l : ℕ → ℝ) (w : ℕ → S → I → ℝ) (x : ℕ → ∀ s i, FinDist (A s i))
    (hl0 : ∀ n, 0 < l n) (hl1 : ∀ n, l n < 1)
    (heq : ∀ n, IsDiscountedStationaryEq G (l n) (w n) (x n)) :
    ∃ (φ : ℕ → ℕ) (v : S → I → ℝ) (xstar : ∀ s i, FinDist (A s i)),
      StrictMono φ ∧
      (∀ s i, Tendsto (fun k => w (φ k) s i) atTop (𝓝 (v s i))) ∧
      (∀ s i a, Tendsto (fun k => (x (φ k) s i).pmf a) atTop (𝓝 ((xstar s i).pmf a))) := by
  let WBox : Set (S → I → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-G.payoffBound) G.payoffBound
  let XBox : Set (∀ s i, A s i → ℝ) :=
    Set.univ.pi fun s => Set.univ.pi fun i => simplexSet (A s i)
  have hWcomp : IsCompact WBox :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hXcomp : IsCompact XBox :=
    isCompact_univ_pi fun s => isCompact_univ_pi fun i => simplexSet_isCompact
  have hComp : IsCompact (WBox ×ˢ XBox) := hWcomp.prod hXcomp
  let seq : ℕ → (S → I → ℝ) × (∀ s i, A s i → ℝ) := fun n =>
    (w n, fun s i => (x n s i).pmf)
  have hmem : ∀ n, seq n ∈ WBox ×ˢ XBox := fun n =>
    ⟨fun s _ i _ => abs_le.mp
      (abs_le_payoffBound_of_discountedStationaryEq G (hl0 n) (hl1 n) (heq n) s i),
     fun s _ i _ => ⟨(x n s i).nonneg, (x n s i).sum_one⟩⟩
  obtain ⟨⟨v, p⟩, ⟨_, hpX⟩, φ, hφ_mono, hφ_tend⟩ := hComp.tendsto_subseq hmem
  let xstar : ∀ s i, FinDist (A s i) := fun s i =>
    ⟨p s i, (hpX s (Set.mem_univ s) i (Set.mem_univ i)).1,
      (hpX s (Set.mem_univ s) i (Set.mem_univ i)).2⟩
  refine ⟨φ, v, xstar, hφ_mono, fun s i => ?_, fun s i a => ?_⟩
  · have h1 : Tendsto (fun k => w (φ k)) atTop (𝓝 v) :=
      (continuous_fst.continuousAt.tendsto).comp hφ_tend
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h1) s)) i
  · have h2 : Tendsto (fun k => fun s' i' => (x (φ k) s' i').pmf) atTop (𝓝 p) :=
      (continuous_snd.continuousAt.tendsto).comp hφ_tend
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h2) s)) i)) a

/-- Every finite game has a sequence of stationary equilibria along discounts tending to zero. -/
theorem exists_vanishingDiscount_stationary [∀ s i, Nonempty (A s i)] [∀ s i, DecidableEq (A s i)]
    (G : Game A) :
    ∃ (l : ℕ → ℝ) (w : ℕ → S → I → ℝ) (x : ℕ → ∀ s i, FinDist (A s i)),
      (∀ n, 0 < l n) ∧ (∀ n, l n < 1) ∧ Tendsto l atTop (𝓝 0) ∧
      ∀ n, IsDiscountedStationaryEq G (l n) (w n) (x n) := by
  let l := fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)
  have hl0 (n : ℕ) : 0 < l n := by unfold l; positivity
  have hl1 (n : ℕ) : l n < 1 := by
    unfold l
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose w x heq using fun n => exists_discountedStationaryEq G (hl0 n) (hl1 n)
  refine ⟨l, w, x, hl0, hl1, ?_, heq⟩
  simpa [l, Function.comp_def] using
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))

/-- **Vanishing-Discount Bellman Limit Theorem:**
Along any vanishing-discount limit `l_k → 0`, `w_k → v`, `x_k → xstar` of stationary discounted
equilibria, `v` is harmonic on path and superharmonic against all unilateral pure deviations
under `xstar`. -/
theorem vanishingDiscount_limit_bellman [∀ s i, DecidableEq (A s i)] (G : Game A)
    (l : ℕ → ℝ) (w : ℕ → S → I → ℝ) (x : ℕ → ∀ s i, FinDist (A s i))
    (v : S → I → ℝ) (xstar : ∀ s i, FinDist (A s i))
    (hl_tend : Tendsto l atTop (𝓝 0))
    (hw_tend : ∀ s i, Tendsto (fun k => w k s i) atTop (𝓝 (v s i)))
    (hx_tend : ∀ s i a, Tendsto (fun k => (x k s i).pmf a) atTop (𝓝 ((xstar s i).pmf a)))
    (heq : ∀ k, IsDiscountedStationaryEq G (l k) (w k) (x k)) :
    (∀ s i,
      (FinDist.productD (xstar s)).expect
        (fun a => (G.transition s a).expect (fun u => v u i)) = v s i) ∧
    (∀ s i (b : A s i),
      let μ := FinDist.productD (Function.update (xstar s) i (FinDist.pure b))
      μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i) := by
  have hprod_tend : ∀ s a,
      Tendsto (fun k => (FinDist.productD (x k s)).pmf a) atTop
        (𝓝 ((FinDist.productD (xstar s)).pmf a)) := fun s a =>
    tendsto_prod_finset Finset.univ (fun j k => (x k s j).pmf (a j))
      (fun j => (xstar s j).pmf (a j)) (fun j _ => hx_tend s j (a j))
  have hupd_tend : ∀ s i (b : A s i) a,
      Tendsto (fun k => (FinDist.productD (Function.update (x k s) i (FinDist.pure b))).pmf a)
        atTop (𝓝 ((FinDist.productD (Function.update (xstar s) i (FinDist.pure b))).pmf a)) := by
    intro s i b a
    refine tendsto_prod_finset Finset.univ _ _ fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simpa [Function.update_of_ne hji] using hx_tend s j (a j)
  have htr_tend : ∀ s i a,
      Tendsto (fun k => (G.transition s a).expect (fun u => w k u i)) atTop
        (𝓝 ((G.transition s a).expect (fun u => v u i))) := fun s i a =>
    tendsto_sum_finset Finset.univ _ _ fun u _ => tendsto_const_nhds.mul (hw_tend u i)
  constructor
  · intro s i
    have hstage_tend : Tendsto
        (fun k => l k * (FinDist.productD (x k s)).expect ((G.stageGame s).payoff i))
        atTop (𝓝 (0 * (FinDist.productD (xstar s)).expect ((G.stageGame s).payoff i))) :=
      hl_tend.mul (tendsto_sum_finset Finset.univ _ _ fun a _ =>
        (hprod_tend s a).mul tendsto_const_nhds)
    have hcont_tend : Tendsto
        (fun k => (1 - l k) * (FinDist.productD (x k s)).expect
          (fun a => (G.transition s a).expect (fun u => w k u i)))
        atTop (𝓝 ((1 - 0) * (FinDist.productD (xstar s)).expect
          (fun a => (G.transition s a).expect (fun u => v u i)))) :=
      (tendsto_const_nhds.sub hl_tend).mul (tendsto_sum_finset Finset.univ _ _ fun a _ =>
        (hprod_tend s a).mul (htr_tend s i a))
    have hrhs_tend := hstage_tend.add hcont_tend
    simp only [zero_mul, sub_zero, one_mul, zero_add] at hrhs_tend
    have hseq_eq : (fun k => w k s i) = fun k =>
        l k * (FinDist.productD (x k s)).expect ((G.stageGame s).payoff i) +
          (1 - l k) * (FinDist.productD (x k s)).expect
            (fun a => (G.transition s a).expect (fun u => w k u i)) :=
      funext fun k => (heq k).1 s i
    rw [← hseq_eq] at hrhs_tend
    exact tendsto_nhds_unique hrhs_tend (hw_tend s i)
  · intro s i b
    have hstage_tend : Tendsto
        (fun k => l k * (FinDist.productD (Function.update (x k s) i (FinDist.pure b))).expect
          ((G.stageGame s).payoff i))
        atTop (𝓝 (0 * (FinDist.productD (Function.update (xstar s) i (FinDist.pure b))).expect
          ((G.stageGame s).payoff i))) :=
      hl_tend.mul (tendsto_sum_finset Finset.univ _ _ fun a _ =>
        (hupd_tend s i b a).mul tendsto_const_nhds)
    have hcont_tend : Tendsto
        (fun k => (1 - l k) *
          (FinDist.productD (Function.update (x k s) i (FinDist.pure b))).expect
            (fun a => (G.transition s a).expect (fun u => w k u i)))
        atTop (𝓝 ((1 - 0) *
          (FinDist.productD (Function.update (xstar s) i (FinDist.pure b))).expect
            (fun a => (G.transition s a).expect (fun u => v u i)))) :=
      (tendsto_const_nhds.sub hl_tend).mul (tendsto_sum_finset Finset.univ _ _ fun a _ =>
        (hupd_tend s i b a).mul (htr_tend s i a))
    have hlhs_tend := hstage_tend.add hcont_tend
    simp only [zero_mul, sub_zero, one_mul, zero_add] at hlhs_tend
    exact le_of_tendsto_of_tendsto hlhs_tend (hw_tend s i)
      (Eventually.of_forall fun k => (heq k).2 s i b)

variable [DecidableEq S]

/-- Aggregate conditional exit-lottery distribution on `S` (supported on `S \ B`) induced by a
joint action distribution `μ` at state `s` whenever `0 < μ.expect (blockExitProb G B s)`. -/
def blockProfileExitDist (G : Game A) (B : Finset S) (s : S)
    (μ : FinDist (JointAction A s)) (hpos : 0 < μ.expect (blockExitProb G B s)) : FinDist S where
  pmf u := if u ∉ B then
    μ.expect (fun a => (G.transition s a).pmf u) / μ.expect (blockExitProb G B s) else 0
  nonneg u := by
    by_cases hu : u ∈ B
    · simp [hu]
    · simp only [hu, not_false_eq_true, ↓reduceIte]
      refine div_nonneg ?_ hpos.le
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (μ.nonneg a) ((G.transition s a).nonneg u)
  sum_one := by
    rw [← Finset.sum_filter (p := fun u => u ∉ B), ← Finset.sum_div]
    have hnum : (∑ u ∈ Finset.univ.filter (fun u => u ∉ B),
        μ.expect (fun a => (G.transition s a).pmf u)) = μ.expect (blockExitProb G B s) := by
      unfold FinDist.expect blockExitProb
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    rw [hnum]
    exact div_self (ne_of_gt hpos)

lemma blockProfileExitDist_expect (G : Game A) (B : Finset S) (w : S → ℝ) (s : S)
    (μ : FinDist (JointAction A s)) (hpos : 0 < μ.expect (blockExitProb G B s)) :
    (blockProfileExitDist G B s μ hpos).expect w =
      μ.expect (blockExitPayoff G B w s) / μ.expect (blockExitProb G B s) := by
  change (∑ u : S, (if u ∉ B then μ.expect (fun a => (G.transition s a).pmf u) /
      μ.expect (blockExitProb G B s) else 0) * w u) =
    μ.expect (blockExitPayoff G B w s) / μ.expect (blockExitProb G B s)
  have hterm : ∀ u : S,
      (if u ∉ B then μ.expect (fun a => (G.transition s a).pmf u) /
        μ.expect (blockExitProb G B s) else 0) * w u =
      if u ∉ B then (μ.expect (fun a => (G.transition s a).pmf u) * w u) /
        μ.expect (blockExitProb G B s) else 0 := by
    intro u
    by_cases hu : u ∈ B
    · simp [hu]
    · simp only [hu, not_false_eq_true, ↓reduceIte]
      ring
  simp_rw [hterm]
  rw [← Finset.sum_filter (p := fun u => u ∉ B), ← Finset.sum_div]
  congr 1
  unfold FinDist.expect blockExitPayoff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma expect_blockExitDrift_eq_prob_mul_sub (G : Game A) (B : Finset S) (v : S → ℝ) (c : ℝ)
    (s : S) (μ : FinDist (JointAction A s)) (hpos : 0 < μ.expect (blockExitProb G B s)) :
    μ.expect (blockExitDrift G B v c s) =
      μ.expect (blockExitProb G B s) * ((blockProfileExitDist G B s μ hpos).expect v - c) := by
  rw [blockProfileExitDist_expect G B v s μ hpos]
  have hdrift : μ.expect (blockExitDrift G B v c s) =
      μ.expect (blockExitPayoff G B v s) - μ.expect (blockExitProb G B s) * c := by
    unfold FinDist.expect
    simp_rw [blockExitDrift_eq_sub, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hdrift]
  have hne : μ.expect (blockExitProb G B s) ≠ 0 := ne_of_gt hpos
  field_simp [hne]

/-- **Vanishing-Discount Communicating-Block Exit-Lottery Selection:**
For any vanishing-discount limit `(v, xstar)` of stationary discounted equilibria that is
constant `c : I → ℝ` on a block `B`:
1. On-path block-exit drift vanishes (`E[blockExitDrift] = 0`) at every `s ∈ B`;
2. Every unilateral pure deviation has non-positive block-exit drift (`E[blockExitDrift] ≤ 0`);
3. At any `s ∈ B` where `xstar` exits `B` with positive probability, the induced conditional
   exit lottery `blockProfileExitDist` delivers exact expected payoff `c i` to every player `i`,
   and no unilateral pure deviation with positive exit probability achieves higher expected
   exit payoff. -/
theorem vanishingDiscount_blockExit_selection [∀ s i, DecidableEq (A s i)] (G : Game A)
    (B : Finset S) (l : ℕ → ℝ) (w : ℕ → S → I → ℝ) (x : ℕ → ∀ s i, FinDist (A s i))
    (v : S → I → ℝ) (c : I → ℝ) (xstar : ∀ s i, FinDist (A s i))
    (hconst : ∀ s ∈ B, ∀ i, v s i = c i)
    (hl_tend : Tendsto l atTop (𝓝 0))
    (hw_tend : ∀ s i, Tendsto (fun k => w k s i) atTop (𝓝 (v s i)))
    (hx_tend : ∀ s i a, Tendsto (fun k => (x k s i).pmf a) atTop (𝓝 ((xstar s i).pmf a)))
    (heq : ∀ k, IsDiscountedStationaryEq G (l k) (w k) (x k)) :
    (∀ s ∈ B, ∀ i,
      (FinDist.productD (xstar s)).expect (blockExitDrift G B (fun u => v u i) (c i) s) = 0) ∧
    (∀ s ∈ B, ∀ i (b : A s i),
      (FinDist.productD (Function.update (xstar s) i (FinDist.pure b))).expect
        (blockExitDrift G B (fun u => v u i) (c i) s) ≤ 0) ∧
    (∀ s ∈ B, ∀ hpos : 0 < (FinDist.productD (xstar s)).expect (blockExitProb G B s), ∀ i,
      (blockProfileExitDist G B s (FinDist.productD (xstar s)) hpos).expect (fun u => v u i) =
        c i) ∧
    (∀ s ∈ B, ∀ i (b : A s i),
      let μ := FinDist.productD (Function.update (xstar s) i (FinDist.pure b))
      ∀ hpos : 0 < μ.expect (blockExitProb G B s),
        (blockProfileExitDist G B s μ hpos).expect (fun u => v u i) ≤ c i) := by
  obtain ⟨hharm, hsup⟩ :=
    vanishingDiscount_limit_bellman G l w x v xstar hl_tend hw_tend hx_tend heq
  have hon : ∀ s ∈ B, ∀ i,
      (FinDist.productD (xstar s)).expect (blockExitDrift G B (fun u => v u i) (c i) s) = 0 := by
    intro s hs i
    have h1 := hharm s i
    rw [expect_continuation_eq_add_blockExitDrift G B (fun u => v u i) (c i)
      (fun u hu => hconst u hu i) s, hconst s hs i] at h1
    linarith
  have hdev : ∀ s ∈ B, ∀ i (b : A s i),
      (FinDist.productD (Function.update (xstar s) i (FinDist.pure b))).expect
        (blockExitDrift G B (fun u => v u i) (c i) s) ≤ 0 := by
    intro s hs i b
    have h1 := hsup s i b
    dsimp only at h1
    rw [expect_continuation_eq_add_blockExitDrift G B (fun u => v u i) (c i)
      (fun u hu => hconst u hu i) s, hconst s hs i] at h1
    linarith
  refine ⟨hon, hdev, ?_, ?_⟩
  · intro s hs hpos i
    have h0 := hon s hs i
    rw [expect_blockExitDrift_eq_prob_mul_sub G B (fun u => v u i) (c i) s _ hpos] at h0
    have hsub := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hpos)
    linarith
  · intro s hs i b μ hpos
    have hle := hdev s hs i b
    rw [expect_blockExitDrift_eq_prob_mul_sub G B (fun u => v u i) (c i) s μ hpos] at hle
    have hsub : (blockProfileExitDist G B s μ hpos).expect (fun u => v u i) - c i ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hpos
    linarith

/-- Player-`0` zero-sum punishment game associated with a two-player general-sum game `G`:
player `0` maximizes `G`'s player-`0` payoff while player `1` minimizes it. -/
def zeroSumFor0 {A2 : S → Fin 2 → Type}
    (G : Game (I := Fin 2) (S := S) A2) : Game (I := Fin 2) (S := S) A2 where
  transition := G.transition
  stageGame s :=
    { payoff := fun i a => if i = 0 then (G.stageGame s).payoff 0 a
        else -(G.stageGame s).payoff 0 a }

/-- Player-`1` zero-sum punishment game associated with a two-player general-sum game `G`:
player `0` maximizes `-(G`'s player-`1` payoff`)` while player `1` maximizes `G`'s player-`1`
payoff. -/
def zeroSumFor1 {A2 : S → Fin 2 → Type}
    (G : Game (I := Fin 2) (S := S) A2) : Game (I := Fin 2) (S := S) A2 where
  transition := G.transition
  stageGame s :=
    { payoff := fun i a => if i = 0 then -(G.stageGame s).payoff 1 a
        else (G.stageGame s).payoff 1 a }

omit [DecidableEq S] in
lemma isZeroSum_zeroSumFor0 {A2 : S → Fin 2 → Type}
    (G : Game (I := Fin 2) (S := S) A2) : IsZeroSum (zeroSumFor0 G) := by
  intro s a
  simp [zeroSumFor0]

omit [DecidableEq S] in
lemma isZeroSum_zeroSumFor1 {A2 : S → Fin 2 → Type}
    (G : Game (I := Fin 2) (S := S) A2) : IsZeroSum (zeroSumFor1 G) := by
  intro s a
  simp [zeroSumFor1]

omit [DecidableEq S] in
private lemma stage_zeroSumFor0_eq {A2 : S → Fin 2 → Type} [∀ s i, Fintype (A2 s i)]
    (G : Game (I := Fin 2) (S := S) A2) (σ : Profile A2) (n : ℕ) (h : History A2) (s : S) :
    (zeroSumFor0 G).stage σ 0 n h s = G.stage σ 0 n h s := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    simp only [Game.stage, zeroSumFor0]
    refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun u => ih _ u

omit [DecidableEq S] in
private lemma stage_zeroSumFor1_eq {A2 : S → Fin 2 → Type} [∀ s i, Fintype (A2 s i)]
    (G : Game (I := Fin 2) (S := S) A2) (σ : Profile A2) (n : ℕ) (h : History A2) (s : S) :
    (zeroSumFor1 G).stage σ 0 n h s = -(G.stage σ 1 n h s) := by
  induction n generalizing h s with
  | zero =>
    simp only [Game.stage, zeroSumFor1, ↓reduceIte]
    unfold FinDist.expect
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  | succ n ih =>
    rw [Game.stage, Game.stage]
    have hinner : ∀ a,
        ((zeroSumFor1 G).transition s a).expect
            (fun u => (zeroSumFor1 G).stage σ 0 n (⟨s, a⟩ :: h) u) =
          -((G.transition s a).expect (fun u => G.stage σ 1 n (⟨s, a⟩ :: h) u)) := fun a => by
      simp_rw [ih]
      unfold FinDist.expect zeroSumFor1
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    simp_rw [hinner]
    unfold FinDist.expect
    simp_rw [mul_neg, Finset.sum_neg_distrib]

/-- **Puiseux-Analytic Two-Player Minmax Punishment Theorem (`#4 → #2` Bridge):**
For every finite two-player general-sum stochastic game `G`, both players' discounted minmax
punishment curves have convergent real-analytic Puiseux expansions at `0` (`vLamReal` via
`#4`'s `vLamReal_joint_analyticRamified`), converge to uniform minmax punishment levels
`u : S → Fin 2 → ℝ`, and have behavioral punishment strategies holding the opponent to at
most `u s i + ε` uniformly in both Cesàro horizon `n ≥ N` and discount factor `0 < l ≤ l₀`. -/
theorem exists_twoPlayer_puiseux_minmax_punishment
    {A2 : S → Fin 2 → Type} [∀ s i, Fintype (A2 s i)] [∀ s i, Nonempty (A2 s i)]
    (G : Game (I := Fin 2) (S := S) A2) :
    ∃ (u : S → Fin 2 → ℝ) (Q₀ Q₁ : ℕ) (r₀ r₁ : ℝ) (f₀ f₁ : S → ℝ → ℝ),
      0 < Q₀ ∧ 0 < Q₁ ∧ 0 < r₀ ∧ 0 < r₁ ∧
      (∀ s, AnalyticAt ℝ (f₀ s) 0 ∧ AnalyticAt ℝ (f₁ s) 0) ∧
      (∀ s, ∀ t ∈ Set.Ioo 0 r₀, t ^ Q₀ < 1 ∧ vLamReal (zeroSumFor0 G) (t ^ Q₀) s = f₀ s t) ∧
      (∀ s, ∀ t ∈ Set.Ioo 0 r₁, t ^ Q₁ < 1 ∧ vLamReal (zeroSumFor1 G) (t ^ Q₁) s = f₁ s t) ∧
      (∀ s, f₀ s 0 = u s 0 ∧ -f₁ s 0 = u s 1) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ (σ₁ : Strategy A2 1) (σ₀ : Strategy A2 0) (N : ℕ) (l₀ : ℝ),
          1 ≤ N ∧ 0 < l₀ ∧ l₀ < 1 ∧
          (∀ n ≥ N, ∀ s (τ₀ : Strategy A2 0),
            average (G.stream s (twoPlayerProfile τ₀ σ₁) 0) n ≤ u s 0 + ε) ∧
          (∀ n ≥ N, ∀ s (τ₁ : Strategy A2 1),
            average (G.stream s (twoPlayerProfile σ₀ τ₁) 1) n ≤ u s 1 + ε) ∧
          (∀ l, 0 < l → l ≤ l₀ → ∀ s (τ₀ : Strategy A2 0),
            discounted (G.stream s (twoPlayerProfile τ₀ σ₁) 0) l ≤ u s 0 + ε) ∧
          (∀ l, 0 < l → l ≤ l₀ → ∀ s (τ₁ : Strategy A2 1),
            discounted (G.stream s (twoPlayerProfile σ₀ τ₁) 1) l ≤ u s 1 + ε)) := by
  obtain ⟨Q₀, r₀, f₀, hQ₀, hr₀, hf₀, hm₀⟩ := vLamReal_joint_analyticRamified (zeroSumFor0 G)
  obtain ⟨Q₁, r₁, f₁, hQ₁, hr₁, hf₁, hm₁⟩ := vLamReal_joint_analyticRamified (zeroSumFor1 G)
  obtain ⟨u₀, hu₀, ht₀⟩ := uniformValue_of_discountedLimit (zeroSumFor0 G) (isZeroSum_zeroSumFor0 G)
  obtain ⟨v₁, hv₁, ht₁⟩ := uniformValue_of_discountedLimit (zeroSumFor1 G) (isZeroSum_zeroSumFor1 G)
  let u : S → Fin 2 → ℝ := fun s i => if i = 0 then u₀ s else -v₁ s
  refine ⟨u, Q₀, Q₁, r₀, r₁, f₀, f₁, hQ₀, hQ₁, hr₀, hr₁,
    fun s => ⟨hf₀ s, hf₁ s⟩, hm₀, hm₁, fun s => ?_, fun ε hε => ?_⟩
  · constructor
    · change f₀ s 0 = u₀ s
      apply tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
        ((hf₀ s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      apply ((ht₀ s).comp (tendsto_pow_right_zero hQ₀)).congr'
      filter_upwards [Ioo_mem_nhdsGT hr₀] with t ht using (hm₀ s t ht).2
    · rw [show u s 1 = -v₁ s by simp [u], neg_inj]
      apply tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
        ((hf₁ s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      apply ((ht₁ s).comp (tendsto_pow_right_zero hQ₁)).congr'
      filter_upwards [Ioo_mem_nhdsGT hr₁] with t ht using (hm₁ s t ht).2
  obtain ⟨_, σ₁, N₀, l₀, hN₀, hl₀0, hl₀1, havg₀, hdisc₀⟩ := hu₀ ε hε
  obtain ⟨σ₀, _, N₁, l₁, hN₁, hl₁0, hl₁1, havg₁, hdisc₁⟩ := hv₁ ε hε
  let N : ℕ := max N₀ N₁
  let lstar : ℝ := min l₀ l₁
  refine ⟨σ₁, σ₀, N, lstar, le_trans hN₀ (le_max_left _ _), lt_min hl₀0 hl₁0,
    lt_of_le_of_lt (min_le_left _ _) hl₀1, ?_, ?_, ?_, ?_⟩
  · intro n hn s τ₀
    have h0 := (havg₀ n (le_trans (le_max_left _ _) hn)).2 s τ₀
    have hst : (zeroSumFor0 G).stream s (twoPlayerProfile τ₀ σ₁) 0 =
        G.stream s (twoPlayerProfile τ₀ σ₁) 0 :=
      funext fun t => stage_zeroSumFor0_eq G _ t [] s
    rw [hst] at h0
    simpa [u] using h0
  · intro n hn s τ₁
    have h1 := (havg₁ n (le_trans (le_max_right _ _) hn)).1 s τ₁
    have hst : (zeroSumFor1 G).stream s (twoPlayerProfile σ₀ τ₁) 0 =
        fun t => -(G.stream s (twoPlayerProfile σ₀ τ₁) 1 t) :=
      funext fun t => stage_zeroSumFor1_eq G _ t [] s
    have havg_neg : average (fun t => -(G.stream s (twoPlayerProfile σ₀ τ₁) 1 t)) n =
        -average (G.stream s (twoPlayerProfile σ₀ τ₁) 1) n := by
      unfold average
      rw [Finset.sum_neg_distrib, neg_div]
    dsimp only at h1
    rw [hst, havg_neg] at h1
    have hu1 : u s 1 = -v₁ s := by simp [u]
    linarith
  · intro l hl_pos hl_le s τ₀
    have h0 := (hdisc₀ l hl_pos (le_trans hl_le (min_le_left _ _))).2 s τ₀
    have hst : (zeroSumFor0 G).stream s (twoPlayerProfile τ₀ σ₁) 0 =
        G.stream s (twoPlayerProfile τ₀ σ₁) 0 :=
      funext fun t => stage_zeroSumFor0_eq G _ t [] s
    rw [hst] at h0
    simpa [u] using h0
  · intro l hl_pos hl_le s τ₁
    have h1 := (hdisc₁ l hl_pos (le_trans hl_le (min_le_right _ _))).1 s τ₁
    have hst : (zeroSumFor1 G).stream s (twoPlayerProfile σ₀ τ₁) 0 =
        fun t => -(G.stream s (twoPlayerProfile σ₀ τ₁) 1 t) :=
      funext fun t => stage_zeroSumFor1_eq G _ t [] s
    have hdisc_neg : discounted (fun t => -(G.stream s (twoPlayerProfile σ₀ τ₁) 1 t)) l =
        -discounted (G.stream s (twoPlayerProfile σ₀ τ₁) 1) l := by
      unfold discounted
      simp_rw [mul_neg]
      rw [tsum_neg]
    dsimp only at h1
    rw [hst, hdisc_neg] at h1
    have hu1 : u s 1 = -v₁ s := by simp [u]
    linarith

end VanishingDiscountExitSelection

end CommunicatingBlock

end Uniform.Phase12

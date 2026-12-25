/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991Phase3
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# MathEconLib #991 Phase 3 core reductions

This additive module wires the sequence-level Abel/Cesaro bridge into uniform payoffs,
provides the one-plan / continuation assembly / compactness limit-point reductions, and
gives the Solan--Vieille period-2 semantic bridge.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

universe u v w

/-! ## P1: average-to-discounted uniform payoff bridge -/

lemma average_const (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    average (fun _ : ℕ => c) n = c := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  unfold average
  have hsum : (∑ _t ∈ range n, c) = (n : ℝ) * c := by simp [mul_comm]
  rw [hsum]
  field_simp [ne_of_gt hnpos]

lemma discounted_const (c l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (fun _ : ℕ => c) l = c := by
  have hr0 : 0 ≤ 1 - l := le_of_lt (sub_pos.mpr hl1)
  have hr1 : 1 - l < 1 := by linarith
  have hrewrite : (fun t : ℕ => l * (1 - l) ^ t * c) =
      fun t : ℕ => (l * c) * (1 - l) ^ t := by
    funext t
    ring
  unfold discounted
  rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - (1 - l) = l := by ring
  rw [hne]
  field_simp [ne_of_gt hl0]

namespace Game

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]

omit [DecidableEq I] in
/-- Every coordinate of a target vector is bounded by the finite absolute sum. -/
lemma abs_target_le_sum (v : S → I → ℝ) (s : S) (i : I) :
    |v s i| ≤ ∑ s' : S, ∑ i' : I, |v s' i'| := by
  have h1 : |v s i| ≤ ∑ i' : I, |v s i'| :=
    Finset.single_le_sum (f := fun i' : I => |v s i'|)
      (fun i' _ => abs_nonneg (v s i')) (Finset.mem_univ i)
  have h2 : (∑ i' : I, |v s i'|) ≤ ∑ s' : S, ∑ i' : I, |v s' i'| :=
    Finset.single_le_sum (f := fun s' : S => ∑ i' : I, |v s' i'|)
      (fun s' _ => Finset.sum_nonneg fun i' _ => abs_nonneg (v s' i'))
      (Finset.mem_univ s)
  exact le_trans h1 h2

/-- A single profile delivering Cesàro averages within `ε` also delivers discounted payoffs
within `2ε` at every sufficiently small first-stage weight, with one threshold independent
of deviations. -/
theorem delivers_average_to_discounted (G : Game A) (σ : Profile A) {v : S → I → ℝ}
    {ε : ℝ} {N : ℕ} (hN : 1 ≤ N) (hε : 0 < ε)
    (havg : ∀ n ≥ N, G.Delivers (fun x => average x n) v ε σ) :
    let Bv : ℝ := ∑ s : S, ∑ i : I, |v s i|
    let Btot : ℝ := G.payoffBound + Bv
    let l₀ : ℝ := min (1 / 2) (ε / (4 * ((2 * Btot) * (N : ℝ) ^ 2 + 1)))
    0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        G.Delivers (fun x => discounted x l) v (2 * ε) σ := by
  intro Bv Btot l₀
  have hBvnonneg : 0 ≤ Bv := by
    dsimp [Bv]
    exact Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun i _ => abs_nonneg (v s i)
  have hBtot : 0 ≤ Btot := add_nonneg G.payoffBound_nonneg hBvnonneg
  have hthreshold := abel_avg_to_disc_l0 (B := Btot) (e := ε) (N := N) hBtot hε hN
  refine ⟨?_, ?_, ?_⟩
  · simpa [l₀, Btot] using hthreshold.1
  · simpa [l₀, Btot] using hthreshold.2.1
  · intro l hl0 hl_le
    have hl_le' : l ≤ min (1 / 2) (ε / (4 * ((2 * Btot) * (N : ℝ) ^ 2 + 1))) := by
      simpa [l₀] using hl_le
    have hstreamB : ∀ s : S, ∀ (σ' : Profile A) (i : I), ∀ t,
        |G.stream s σ' i t| ≤ Btot := by
      intro s σ' i t
      exact le_trans (G.abs_stream_le_payoffBound s σ' i t) (by dsimp [Btot]; linarith)
    have hconstB : ∀ s : S, ∀ i : I, |v s i| ≤ Btot := by
      intro s i
      have h := abs_target_le_sum v s i
      dsimp [Btot, Bv]
      linarith [h, G.payoffBound_nonneg]
    refine (delivers_iff G (fun x => discounted x l) v (2 * ε) σ).2 ?_
    intro s i
    constructor
    · -- value closeness: |discounted stream - v| ≤ 2ε
      have hstreamA : ∀ t, |G.stream s σ i t| ≤ Btot := hstreamB s σ i
      have hconstA : ∀ _t : ℕ, |v s i| ≤ Btot := fun _ => hconstB s i
      have hconstAvgLine :
          ∀ n ≥ N, average (G.stream s σ i) n ≤ average (fun _ : ℕ => v s i) n + ε := by
        intro n hn
        have hn1 : 1 ≤ n := le_trans hN hn
        have hdel := havg n hn
        have hval : |average (G.stream s σ i) n - v s i| ≤ ε :=
          ((delivers_iff G (fun x => average x n) v ε σ).mp hdel s i).1
        have hle : average (G.stream s σ i) n ≤ v s i + ε := by
          have := (abs_le.mp hval).2
          linarith
        simpa [average_const (v s i) hn1] using hle
      have hdiscUpper : discounted (G.stream s σ i) l ≤
          discounted (fun _ : ℕ => v s i) l + 2 * ε :=
        hthreshold.2.2 (u := G.stream s σ i) (w := fun _ : ℕ => v s i)
          hstreamA hconstA hconstAvgLine l hl0 hl_le'
      have hl1 : l < 1 := by
        have hlt : l₀ < 1 := by
          simpa [l₀, Btot] using hthreshold.2.1
        linarith
      have hdiscUpper' : discounted (G.stream s σ i) l ≤ v s i + 2 * ε := by
        have hdc : discounted (fun _ : ℕ => v s i) l = v s i :=
          discounted_const (v s i) l hl0 hl1
        simpa [hdc] using hdiscUpper
      have hconstAvgLine2 :
          ∀ n ≥ N, average (fun _ : ℕ => v s i) n ≤ average (G.stream s σ i) n + ε := by
        intro n hn
        have hn1 : 1 ≤ n := le_trans hN hn
        have hdel := havg n hn
        have hval : |average (G.stream s σ i) n - v s i| ≤ ε :=
          ((delivers_iff G (fun x => average x n) v ε σ).mp hdel s i).1
        have hle : v s i ≤ average (G.stream s σ i) n + ε := by
          have := (abs_le.mp hval).1
          linarith
        simpa [average_const (v s i) hn1] using hle
      have hdiscLower : discounted (fun _ : ℕ => v s i) l ≤
          discounted (G.stream s σ i) l + 2 * ε :=
        hthreshold.2.2 (u := fun _ : ℕ => v s i) (w := G.stream s σ i)
          hconstA hstreamA hconstAvgLine2 l hl0 hl_le'
      have hdiscConst : discounted (fun _ : ℕ => v s i) l = v s i :=
        discounted_const (v s i) l hl0 hl1
      rw [hdiscConst] at hdiscLower
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro τ
      have hstreamBase : ∀ t, |G.stream s σ i t| ≤ Btot := hstreamB s σ i
      have hstreamDev : ∀ t, |G.stream s (Function.update σ i τ) i t| ≤ Btot :=
        hstreamB s (Function.update σ i τ) i
      have hAvgLine : ∀ n ≥ N,
          average (G.stream s (Function.update σ i τ) i) n ≤
            average (G.stream s σ i) n + ε := by
        intro n hn
        have hdel := havg n hn
        exact ((delivers_iff G (fun x => average x n) v ε σ).mp hdel s i).2 τ
      have hdisc := hthreshold.2.2 (u := G.stream s (Function.update σ i τ) i)
        (w := G.stream s σ i) hstreamDev hstreamBase hAvgLine l hl0 hl_le'
      exact hdisc

/-- Average-only uniform payoff witness transfers to discounted delivery at a uniform threshold. -/
theorem IsUniformEquilibriumPayoff.of_average (G : Game A) {v : S → I → ℝ}
    {σ : Profile A} {ε : ℝ} {N : ℕ} (hN : 0 < N) (hε : 0 < ε)
    (havg : ∀ n ≥ N, G.Delivers (fun x => average x n) v ε σ) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        G.Delivers (fun x => discounted x l) v (2 * ε) σ := by
  have hN1 : 1 ≤ N := by omega
  let Bv : ℝ := ∑ s : S, ∑ i : I, |v s i|
  let Btot : ℝ := G.payoffBound + Bv
  let l₀ : ℝ := min (1 / 2) (ε / (4 * ((2 * Btot) * (N : ℝ) ^ 2 + 1)))
  have hres := G.delivers_average_to_discounted σ hN1 hε havg
  exact ⟨l₀, hres.1, hres.2.1, hres.2.2⟩

/-- Average-only uniform equilibrium payoffs are exactly the joint average-and-discounted
uniform equilibrium payoffs. -/
theorem hasUniformPayoffs_iff_joint (G : Game A) (v : S → I → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ), 0 < N ∧
      ∀ n ≥ N, G.Delivers (fun x => average x n) v ε σ) ↔
      G.IsUniformEquilibriumPayoff v := by
  constructor
  · intro havgOnly ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨σ, N, hNpos, havg⟩ := havgOnly (ε / 2) hε2
    obtain ⟨l₀, hl0pos, hl0lt, hdisc⟩ :=
      IsUniformEquilibriumPayoff.of_average G (v := v) (σ := σ) (ε := ε / 2) (N := N)
        hNpos hε2 havg
    refine ⟨σ, N, l₀, hNpos, hl0pos, hl0lt, ?_, ?_⟩
    · intro n hn
      have h := Delivers.mono_eps G (E := fun x => average x n) (v := v) (σ := σ)
        (by linarith : ε / 2 ≤ ε) (havg n hn)
      simpa [show ε / 2 * 2 = ε by ring] using h
    · intro l hl0 hl_le
      have h := hdisc l hl0 hl_le
      simpa [show 2 * (ε / 2) = ε by ring] using h
  · intro hv ε hε
    obtain ⟨σ, N, l₀, hNpos, -, -, havg, -⟩ := hv ε hε
    exact ⟨σ, N, hNpos, havg⟩

/-! ## P2: one-plan, continuation assembly, and fixed-target reductions -/

/-- Last completed stage of a history (the oldest stage in newest-first order). -/
def lastStageOpt : History A → Option (Σ s, JointAction A s)
  | [] => none
  | [x] => some x
  | _ :: xs => lastStageOpt xs

omit [DecidableEq I] [Fintype S] in
@[nolint unusedArguments]
lemma lastStageOpt_singleton (x : Σ s, JointAction A s) :
    lastStageOpt (A := A) [x] = some x := rfl

omit [DecidableEq I] [Fintype S] in
@[nolint unusedArguments]
lemma lastStageOpt_cons_of_ne_nil (x : Σ s, JointAction A s) {h : History A}
    (hh : h ≠ []) : lastStageOpt (A := A) (x :: h) = lastStageOpt h := by
  cases h with
  | nil => contradiction
  | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs => rfl

/-- One plan: a single profile dispatching to a statewise profile selected by the initial
state (oldest stage in the history, or the current state on the empty history). -/
@[nolint defsWithUnderscore]
def OnePlan.of_statewise (σ : S → Profile A) : Profile A :=
  fun i h s =>
    match lastStageOpt (A := A) h with
    | none => σ s i h s
    | some x => σ x.1 i h s

omit [DecidableEq I] [Fintype S] in
@[simp, nolint unusedArguments] lemma OnePlan.of_statewise_nil (σ : S → Profile A) (i : I) (s : S) :
    OnePlan.of_statewise σ i [] s = σ s i [] s := rfl

omit [DecidableEq I] [Fintype S] in
@[simp, nolint unusedArguments] lemma OnePlan.of_statewise_singleton (σ : S → Profile A) (i : I)
    (x : Σ s, JointAction A s) (s : S) :
    OnePlan.of_statewise σ i [x] s = σ x.1 i [x] s := rfl

omit [DecidableEq I] [Fintype S] in
@[nolint unusedArguments]
lemma OnePlan.of_statewise_eq_of_last (σ : S → Profile A) (i : I) (h : History A)
    (x : Σ s, JointAction A s) (s : S) (hlast : lastStageOpt (A := A) h = some x) :
    OnePlan.of_statewise σ i h s = σ x.1 i h s := by
  unfold OnePlan.of_statewise
  rw [hlast]

/-- Second-oldest completed stage in a newest-first history. -/
def secondLastOpt (l : History A) : Option (Σ s, JointAction A s) :=
  l.dropLast.getLast?

omit [DecidableEq I] [Fintype S] in
@[nolint unusedArguments]
lemma secondLastOpt_cons_of_ge_two (a : Σ s, JointAction A s) {h : History A}
    (hh : 2 ≤ h.length) : secondLastOpt (A := A) (a :: h) = secondLastOpt h := by
  unfold secondLastOpt
  have hne : h ≠ [] := by
    intro h0
    subst h
    simp at hh
  rw [List.dropLast_cons_of_ne_nil hne]
  have hdrop_ne : h.dropLast ≠ [] := by
    cases h with
    | nil => contradiction
    | cons x xs =>
        cases xs with
        | nil => simp at hh
        | cons y ys =>
            have hne2 : y :: ys ≠ [] := by simp
            rw [List.dropLast_cons_of_ne_nil hne2]
            simp
  cases hd : h.dropLast with
  | nil => contradiction
  | cons b l =>
      exact List.getLast?_cons_cons

/-- The state at which play resumed immediately after the initial stage. -/
def afterInitialState (h : History A) (s : S) : S :=
  match secondLastOpt (A := A) h with
  | some y => y.1
  | none => s

omit [DecidableEq I] [Fintype S] in
@[nolint unusedArguments]
lemma afterInitialState_singleton (x : Σ s, JointAction A s) (s : S) :
    afterInitialState (A := A) [x] s = s := by
  simp [afterInitialState, secondLastOpt, List.dropLast]

omit [DecidableEq I] [Fintype S] in
lemma afterInitialState_cons_same (s : S) (b : JointAction A s) (h : History A)
    (hne : h ≠ []) (s' : S) :
    afterInitialState (A := A) (⟨s, b⟩ :: h) s' =
      afterInitialState (A := A) h s := by
  unfold afterInitialState
  cases h with
  | nil => contradiction
  | cons x xs =>
      cases xs with
      | nil =>
          simp [secondLastOpt, List.dropLast, List.getLast?]
      | cons y ys =>
          have hlen : 2 ≤ (x :: y :: ys).length := by simp
          have hlast := secondLastOpt_cons_of_ge_two (A := A) ⟨s, b⟩ hlen
          rw [hlast]
          -- both sides inspect secondLastOpt (x :: y :: ys), which is non-none
          cases hs2 : secondLastOpt (A := A) (x :: y :: ys) with
          | none =>
              exfalso
              unfold secondLastOpt at hs2
              have hne2 : y :: ys ≠ [] := by simp
              rw [List.dropLast_cons_of_ne_nil (x := x) hne2] at hs2
              simp [List.getLast?_cons] at hs2
          | some z => rfl

/-- Assemble one initial mixed-action profile with continuation profiles after every
joint action and next state. Non-initial histories use `fallback`. -/
noncomputable def Continuation.assemble (s₀ : S) (α : ∀ i, FinDist (A s₀ i))
    (κ : JointAction A s₀ → S → Profile A) (fallback : Profile A) : Profile A := by
  classical
  exact fun i h s =>
    match lastStageOpt (A := A) h with
    | none =>
        if hs : s = s₀ then hs.symm ▸ α i else fallback i h s
    | some x =>
        if hs : x.1 = s₀ then
          let a : JointAction A s₀ := hs ▸ x.2
          κ a (afterInitialState h s) i h s
        else fallback i h s

omit [DecidableEq I] [Fintype S] in
@[simp, nolint unusedArguments]
lemma Continuation.assemble_nil_self (s₀ : S) (α : ∀ i, FinDist (A s₀ i))
    (κ : JointAction A s₀ → S → Profile A) (fallback : Profile A) (i : I) :
    Continuation.assemble s₀ α κ fallback i [] s₀ = α i := by
  classical
  unfold Continuation.assemble
  simp [lastStageOpt]

omit [DecidableEq I] [Fintype S] in
@[nolint unusedArguments]
lemma Continuation.assemble_eq_kappa_of_lastStage (s₀ : S) (α : ∀ i, FinDist (A s₀ i))
    (κ : JointAction A s₀ → S → Profile A) (fallback : Profile A) (i : I)
    (h : History A) (a : JointAction A s₀) (s : S)
    (hlast : lastStageOpt (A := A) h = some ⟨s₀, a⟩) :
    Continuation.assemble s₀ α κ fallback i h s =
      κ a (afterInitialState h s) i h s := by
  classical
  unfold Continuation.assemble
  rw [hlast]
  simp

@[nolint unusedArguments]
lemma Continuation.jointLaw_assemble_nil_pmf (s₀ : S) (α : ∀ i, FinDist (A s₀ i))
    (κ : JointAction A s₀ → S → Profile A) (fallback : Profile A)
    (a : JointAction A s₀) :
    (jointLaw (Continuation.assemble s₀ α κ fallback) [] s₀).pmf a =
      (FinDist.productD α).pmf a := by
  unfold jointLaw FinDist.productD
  apply Finset.prod_congr rfl
  intro i _
  have hprof : Continuation.assemble s₀ α κ fallback i [] s₀ = α i := by
    simp [Continuation.assemble_nil_self]
  change (Continuation.assemble s₀ α κ fallback i [] s₀).pmf (a i) = (α i).pmf (a i)
  rw [hprof]

lemma Continuation.assemble_stage_of_lastStage (G : Game A) (s₀ : S)
    (α : ∀ i, FinDist (A s₀ i)) (κ : JointAction A s₀ → S → Profile A)
    (fallback : Profile A) (a : JointAction A s₀) (i : I) (t : ℕ) :
    ∀ (h : History A) (s : S), lastStageOpt (A := A) h = some ⟨s₀, a⟩ →
      G.stage (Continuation.assemble s₀ α κ fallback) i t h s =
        G.stage (κ a (afterInitialState h s)) i t h s := by
  induction t with
  | zero =>
      intro h s hlast
      unfold stage
      have hpmf : ∀ b : JointAction A s,
          (jointLaw (Continuation.assemble s₀ α κ fallback) h s).pmf b =
            (jointLaw (κ a (afterInitialState h s)) h s).pmf b := by
        intro b
        unfold jointLaw FinDist.productD
        apply Finset.prod_congr rfl
        intro j _
        have hprof := Continuation.assemble_eq_kappa_of_lastStage s₀ α κ fallback j h a s hlast
        change (Continuation.assemble s₀ α κ fallback j h s).pmf (b j) =
          (κ a (afterInitialState h s) j h s).pmf (b j)
        rw [hprof]
      exact FinDist.expect_eq_of_pmf_eq hpmf ((G.stageGame s).payoff i)
  | succ n ih =>
      intro h s hlast
      unfold stage
      have hpmf : ∀ b : JointAction A s,
          (jointLaw (Continuation.assemble s₀ α κ fallback) h s).pmf b =
            (jointLaw (κ a (afterInitialState h s)) h s).pmf b := by
        intro b
        unfold jointLaw FinDist.productD
        apply Finset.prod_congr rfl
        intro j _
        have hprof := Continuation.assemble_eq_kappa_of_lastStage s₀ α κ fallback j h a s hlast
        change (Continuation.assemble s₀ α κ fallback j h s).pmf (b j) =
          (κ a (afterInitialState h s) j h s).pmf (b j)
        rw [hprof]
      have hne : h ≠ [] := by
        intro hnil
        rw [hnil] at hlast
        simp [lastStageOpt] at hlast
      have hinner : ∀ b : JointAction A s,
          (G.transition s b).expect
              (fun s' => G.stage (Continuation.assemble s₀ α κ fallback) i n
                (⟨s, b⟩ :: h) s') =
            (G.transition s b).expect
              (fun s' => G.stage (κ a (afterInitialState h s)) i n
                (⟨s, b⟩ :: h) s') := by
        intro b
        apply FinDist.expect_congr (G.transition s b)
        intro s'
        have hlast' : lastStageOpt (A := A) (⟨s, b⟩ :: h) = some ⟨s₀, a⟩ := by
          rw [lastStageOpt_cons_of_ne_nil ⟨s, b⟩ hne, hlast]
        have hsEq : afterInitialState (A := A) (⟨s, b⟩ :: h) s' =
            afterInitialState (A := A) h s := afterInitialState_cons_same s b h hne s'
        have hih := ih (⟨s, b⟩ :: h) s' hlast'
        simpa [hsEq] using hih
      rw [FinDist.expect_eq_of_pmf_eq hpmf]
      exact FinDist.expect_congr (jointLaw (κ a (afterInitialState h s)) h s) hinner

/-- One-step assembly formula at the initial state. -/
theorem Continuation.assemble_stage_succ (G : Game A) (s₀ : S)
    (α : ∀ i, FinDist (A s₀ i)) (κ : JointAction A s₀ → S → Profile A)
    (fallback : Profile A) (i : I) (t : ℕ) :
    G.stage (Continuation.assemble s₀ α κ fallback) i (t + 1) [] s₀ =
      (FinDist.productD α).expect (fun a : JointAction A s₀ =>
        (G.transition s₀ a).expect (fun s' =>
          G.stage (κ a s') i t (⟨s₀, a⟩ :: []) s')) := by
  rw [G.stage_succ]
  have hpmf : ∀ a : JointAction A s₀,
      (jointLaw (Continuation.assemble s₀ α κ fallback) [] s₀).pmf a =
        (FinDist.productD α).pmf a :=
    fun a => Continuation.jointLaw_assemble_nil_pmf s₀ α κ fallback a
  rw [FinDist.expect_eq_of_pmf_eq hpmf]
  apply FinDist.expect_congr (FinDist.productD α)
  intro a
  apply FinDist.expect_congr (G.transition s₀ a)
  intro s'
  have hs := Continuation.assemble_stage_of_lastStage G s₀ α κ fallback a i t
    (⟨s₀, a⟩ :: []) s' (lastStageOpt_singleton (A := A) ⟨s₀, a⟩)
  have hs' : afterInitialState (A := A) [⟨s₀, a⟩] s' = s' :=
    afterInitialState_singleton ⟨s₀, a⟩ s'
  rw [hs'] at hs
  exact hs

/-- Compactness / limit-point reduction on the finite-dimensional bounded payoff space
`S → I → ℝ`. -/
theorem fixed_target (G : Game A) :
    (∀ ε : ℝ, 0 < ε → ∃ (vε : S → I → ℝ) (σε : Profile A) (Nε : ℕ),
      0 < Nε ∧ ∀ n ≥ Nε, G.Delivers (fun x => average x n) vε ε σε) →
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  intro h
  let εseq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεseq_pos : ∀ k, 0 < εseq k := by
    intro k
    dsimp [εseq]
    positivity
  have hεseq_le_one : ∀ k, εseq k ≤ 1 := by
    intro k
    dsimp [εseq]
    rw [div_le_one (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith
  choose vseq σseq Nseq hNpos hdel using fun k => h (εseq k) (hεseq_pos k)
  let R : ℝ := G.payoffBound + 1
  have hR : 0 ≤ R := by linarith [G.payoffBound_nonneg]
  have hvbound : ∀ k s i, |vseq k s i| ≤ R := by
    intro k s i
    have hN1 : 1 ≤ Nseq k := by have := hNpos k; omega
    have hdv := hdel k (Nseq k) le_rfl
    have hval : |average (G.stream s (σseq k) i) (Nseq k) - vseq k s i| ≤ εseq k :=
      ((delivers_iff G (fun x => average x (Nseq k)) (vseq k) (εseq k) (σseq k)).mp hdv s i).1
    have havg : |average (G.stream s (σseq k) i) (Nseq k)| ≤ G.payoffBound :=
      G.abs_average_stream_le_payoffBound s (σseq k) i hN1
    have htri : |vseq k s i| ≤
        |vseq k s i - average (G.stream s (σseq k) i) (Nseq k)| +
          |average (G.stream s (σseq k) i) (Nseq k)| := by
      have h := abs_add_le (vseq k s i - average (G.stream s (σseq k) i) (Nseq k))
        (average (G.stream s (σseq k) i) (Nseq k))
      simpa only [sub_add_cancel] using h
    have hdiff : |vseq k s i - average (G.stream s (σseq k) i) (Nseq k)| =
        |average (G.stream s (σseq k) i) (Nseq k) - vseq k s i| :=
      abs_sub_comm _ _
    have hle : |vseq k s i| ≤ εseq k + G.payoffBound := by
      rw [hdiff] at htri
      exact le_trans htri (add_le_add hval havg)
    calc |vseq k s i| ≤ εseq k + G.payoffBound := hle
      _ ≤ 1 + G.payoffBound := by linarith [hεseq_le_one k]
      _ = R := by dsimp [R]; ring
  let box : Set (S → I → ℝ) :=
    Set.univ.pi fun s : S => Set.univ.pi fun i : I => Set.Icc (-R) R
  have hcompact : IsCompact box := by
    dsimp [box]
    apply isCompact_univ_pi
    intro s
    apply isCompact_univ_pi
    intro i
    exact isCompact_Icc
  have hvbox : ∀ k, vseq k ∈ box := by
    intro k
    dsimp [box]
    rw [Set.mem_pi]
    intro s _
    rw [Set.mem_pi]
    intro i _
    rw [Set.mem_Icc]
    exact abs_le.mp (hvbound k s i)
  obtain ⟨v, -, φ, hφ_mono, hφ_tend⟩ :=
    hcompact.tendsto_subseq (x := vseq) hvbox
  have hcoord : ∀ s i,
      Filter.Tendsto (fun k => vseq (φ k) s i) Filter.atTop (nhds (v s i)) := by
    intro s i
    have houter : Filter.Tendsto (fun k => vseq (φ k)) Filter.atTop (nhds v) := hφ_tend
    have hs : Filter.Tendsto (fun k => vseq (φ k) s) Filter.atTop (nhds (v s)) :=
      (tendsto_pi_nhds.mp houter) s
    exact (tendsto_pi_nhds.mp hs) i
  have hεlim : Filter.Tendsto εseq Filter.atTop (nhds 0) := by
    dsimp [εseq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_atTop : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
  have hεφlim : Filter.Tendsto (fun k => εseq (φ k)) Filter.atTop (nhds 0) :=
    hεlim.comp hφ_atTop
  have havgOnly : ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ), 0 < N ∧
      ∀ n ≥ N, G.Delivers (fun x => average x n) v ε σ := by
    intro δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hepsEv : ∀ᶠ k in Filter.atTop, εseq (φ k) < δ / 2 := by
      have h := (Metric.tendsto_atTop.mp hεφlim) (δ / 2) hδ2
      obtain ⟨K, hK⟩ := h
      rw [Filter.eventually_atTop]
      refine ⟨K, fun k hk => ?_⟩
      have hd := hK k hk
      have habs : |εseq (φ k)| < δ / 2 := by
        simpa [Real.dist_eq] using hd
      have hnonneg : 0 ≤ εseq (φ k) := le_of_lt (hεseq_pos (φ k))
      simpa [abs_of_nonneg hnonneg] using habs
    have hcoordEv : ∀ s i, ∀ᶠ k in Filter.atTop,
        |vseq (φ k) s i - v s i| < δ / 2 := by
      intro s i
      have h := (Metric.tendsto_atTop.mp (hcoord s i)) (δ / 2) hδ2
      obtain ⟨K, hK⟩ := h
      rw [Filter.eventually_atTop]
      refine ⟨K, fun k hk => ?_⟩
      have hd := hK k hk
      simpa [Real.dist_eq] using hd
    have hallPair : ∀ᶠ k in Filter.atTop,
        ∀ p : S × I, |vseq (φ k) p.1 p.2 - v p.1 p.2| < δ / 2 := by
      rw [Filter.eventually_all]
      intro p
      exact hcoordEv p.1 p.2
    have hall : ∀ᶠ k in Filter.atTop,
        ∀ s i, |vseq (φ k) s i - v s i| < δ / 2 :=
      hallPair.mono fun k hk s i => hk (s, i)
    have hboth := hall.and hepsEv
    obtain ⟨K, hK⟩ := (Filter.eventually_atTop.mp hboth)
    obtain ⟨hdistK, hepsK⟩ := hK K le_rfl
    refine ⟨σseq (φ K), Nseq (φ K), hNpos (φ K), ?_⟩
    intro n hn
    have hdv := hdel (φ K) n hn
    refine (delivers_iff G (fun x => average x n) v δ (σseq (φ K))).2 ?_
    intro s i
    constructor
    · have hvalK : |average (G.stream s (σseq (φ K)) i) n - vseq (φ K) s i| ≤
          εseq (φ K) :=
        ((delivers_iff G (fun x => average x n) (vseq (φ K)) (εseq (φ K))
          (σseq (φ K))).mp hdv s i).1
      have htri : |average (G.stream s (σseq (φ K)) i) n - v s i| ≤
          |average (G.stream s (σseq (φ K)) i) n - vseq (φ K) s i| +
            |vseq (φ K) s i - v s i| := by
        have hdecomp : average (G.stream s (σseq (φ K)) i) n - v s i =
            (average (G.stream s (σseq (φ K)) i) n - vseq (φ K) s i) +
              (vseq (φ K) s i - v s i) := by ring
        rw [hdecomp]
        exact abs_add_le _ _
      have hdist := hdistK s i
      linarith [htri, hvalK, le_of_lt hdist, le_of_lt hepsK]
    · intro τ
      have hdevK := ((delivers_iff G (fun x => average x n) (vseq (φ K))
        (εseq (φ K)) (σseq (φ K))).mp hdv s i).2 τ
      linarith [hdevK, le_of_lt hepsK]
  exact ⟨v, (hasUniformPayoffs_iff_joint G v).mp havgOnly⟩

end Game

end Uniform.MathEconLib991

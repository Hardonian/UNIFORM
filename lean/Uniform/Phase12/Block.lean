/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.ZeroCore
public import Uniform.MathEconLib991Phase3
public import Uniform.Phase12.Punishment

/-! # Weighted escape bounds and communicating-block insertion over solved closed sets -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
open Uniform.Phase11.CommunicatingComponents
namespace Uniform.Phase12
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- A contracting potential (zero on the core) controls every profile after any history.
Taking the block indicator gives a uniform exit hazard, even with internal cycles. -/
theorem blockDecay (G : Game A) (i : I) (w : S → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ s a, |(G.stageGame s).payoff i a| ≤ w s)
    (he : ∀ s a, (G.transition s a).expect w ≤ w s * r)
    (σ : Profile A) (n : ℕ) (h : History A) (s : S) :
    |G.stage σ i n h s| ≤ w s * r ^ n := by
  induction n generalizing h s with
  | zero =>
    rw [Game.stage, pow_zero, mul_one]
    exact FinDist.abs_expect_le _ (hp s)
  | succ n ih =>
    rw [Game.stage]
    apply FinDist.abs_expect_le
    intro a
    unfold FinDist.expect
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ (G.transition s a).expect (fun u => w u * r ^ n) := by
        apply Finset.sum_le_sum
        intro u _
        rw [abs_mul, abs_of_nonneg ((G.transition s a).nonneg u)]
        exact mul_le_mul_of_nonneg_left (ih _ u) ((G.transition s a).nonneg u)
      _ ≤ _ := by
        simp_rw [mul_comm (w _) (r ^ n)]
        rw [FinDist.expect_mul_const, mul_comm (r ^ n), pow_succ', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (he s a) (pow_nonneg hr n)

/-! ## Section 1: Cesàro and Discounted Vanishing from Geometric Block Decay -/

section BlockDecayLifting

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ t ∈ Finset.range n, r ^ t) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hne : r - 1 ≠ 0 := by linarith
  have hsum : (∑ t ∈ Finset.range n, r ^ t) = (1 - r ^ n) / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    field_simp [hne, ne_of_gt h1r]
    ring
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ h1r.le
  linarith [pow_nonneg hr0 n]

/-- Under a strictly contracting potential `w` with factor `0 ≤ r < 1`, the `n`-stage cumulative
payoff from `s` is uniformly bounded in `n` by `w s / (1 - r)`. -/
theorem blockDecay_sum_le (G : Game A) (i : I) (w : S → ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp : ∀ s a, |(G.stageGame s).payoff i a| ≤ w s)
    (he : ∀ s a, (G.transition s a).expect w ≤ w s * r)
    (σ : Profile A) (n : ℕ) (h : History A) (s : S) :
    |∑ t ∈ Finset.range n, G.stage σ i t h s| ≤ w s / (1 - r) := by
  have hw0 : 0 ≤ w s := by
    have h0 := blockDecay G i w hr0 hp he σ 0 h s
    rw [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  calc
    |∑ t ∈ Finset.range n, G.stage σ i t h s|
        ≤ ∑ t ∈ Finset.range n, |G.stage σ i t h s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range n, w s * r ^ t :=
        Finset.sum_le_sum fun t _ => blockDecay G i w hr0 hp he σ t h s
    _ = w s * ∑ t ∈ Finset.range n, r ^ t := by rw [Finset.mul_sum]
    _ ≤ w s * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 n) hw0
    _ = w s / (1 - r) := by ring

/-- Under a strictly contracting potential `w` (`0 ≤ r < 1`), finite-horizon Cesàro averages
decay at rate `O(1 / n)`: `|average (G.stream s σ i) n| ≤ w s / ((1 - r) * n)`. -/
theorem blockDecay_average_le (G : Game A) (i : I) (w : S → ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp : ∀ s a, |(G.stageGame s).payoff i a| ≤ w s)
    (he : ∀ s a, (G.transition s a).expect w ≤ w s * r)
    (σ : Profile A) {n : ℕ} (hn : 1 ≤ n) (s : S) :
    |average (G.stream s σ i) n| ≤ w s / ((1 - r) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold average Game.stream
  rw [abs_div, abs_of_pos hn_pos]
  calc
    |∑ t ∈ Finset.range n, G.stage σ i t [] s| / (n : ℝ)
        ≤ (w s / (1 - r)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (blockDecay_sum_le G i w hr0 hr1 hp he σ n [] s) hn_pos.le
    _ = w s / ((1 - r) * (n : ℝ)) := by rw [div_div]

/-- Under a strictly contracting potential `w` (`0 ≤ r < 1`), the normalized `l`-discounted payoff
decays linearly in `l`: `|discounted (G.stream s σ i) l| ≤ l * w s / (1 - (1 - l) * r)`. -/
theorem blockDecay_discounted_le (G : Game A) (i : I) (w : S → ℝ) {r l : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hl0 : 0 < l) (hl1 : l < 1)
    (hp : ∀ s a, |(G.stageGame s).payoff i a| ≤ w s)
    (he : ∀ s a, (G.transition s a).expect w ≤ w s * r)
    (σ : Profile A) (s : S) :
    |discounted (G.stream s σ i) l| ≤ l * w s / (1 - (1 - l) * r) := by
  have hw0 : 0 ≤ w s := by
    have h0 := blockDecay G i w hr0 hp he σ 0 [] s
    rw [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hq0 : 0 ≤ (1 - l) * r := mul_nonneg (sub_pos.mpr hl1).le hr0
  have hq1 : (1 - l) * r < 1 := by nlinarith
  have hsum_maj : Summable (fun t : ℕ => w s * ((1 - l) * r) ^ t) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (w s)
  have hterm_le : ∀ t : ℕ, ‖(1 - l) ^ t * G.stream s σ i t‖ ≤ w s * ((1 - l) * r) ^ t := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_pos.mpr hl1).le t)]
    calc
      (1 - l) ^ t * |G.stage σ i t [] s|
          ≤ (1 - l) ^ t * (w s * r ^ t) :=
            mul_le_mul_of_nonneg_left (blockDecay G i w hr0 hp he σ t [] s)
              (pow_nonneg (sub_pos.mpr hl1).le t)
      _ = w s * ((1 - l) * r) ^ t := by rw [mul_pow]; ring
  have hsum_abs : Summable (fun t : ℕ => ‖(1 - l) ^ t * G.stream s σ i t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_maj
  have htsum_norm :
      ‖∑' t : ℕ, (1 - l) ^ t * G.stream s σ i t‖ ≤ ∑' t : ℕ, w s * ((1 - l) * r) ^ t := by
    calc
      ‖∑' t : ℕ, (1 - l) ^ t * G.stream s σ i t‖
          ≤ ∑' t : ℕ, ‖(1 - l) ^ t * G.stream s σ i t‖ := norm_tsum_le_tsum_norm hsum_abs
      _ ≤ ∑' t : ℕ, w s * ((1 - l) * r) ^ t := hsum_abs.tsum_le_tsum hterm_le hsum_maj
  have hgeom : (∑' t : ℕ, w s * ((1 - l) * r) ^ t) = w s / (1 - (1 - l) * r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    ring
  unfold discounted
  have hfactor :
      (fun t : ℕ => l * (1 - l) ^ t * G.stream s σ i t) =
        fun t : ℕ => l * ((1 - l) ^ t * G.stream s σ i t) := by
    funext t
    ring
  rw [hfactor, tsum_mul_left, abs_mul, abs_of_pos hl0]
  have habs : |∑' t : ℕ, (1 - l) ^ t * G.stream s σ i t| ≤ w s / (1 - (1 - l) * r) := by
    simpa [Real.norm_eq_abs, hgeom] using htsum_norm
  calc
    l * |∑' t : ℕ, (1 - l) ^ t * G.stream s σ i t|
        ≤ l * (w s / (1 - (1 - l) * r)) := mul_le_mul_of_nonneg_left habs hl0.le
    _ = l * w s / (1 - (1 - l) * r) := by ring

end BlockDecayLifting

/-! ## Section 2: General Closed-Set Collapsing & Multi-State Block Splicing -/

section ClosedSetCollapse

variable [DecidableEq S] [∀ s i, Nonempty (A s i)]

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-- Collapse an arbitrary closed subset `C ⊆ S` to absorbing states paying target vector
`vC : {s // s ∈ C} → I → ℝ`, leaving every state in the complementary block `Cᶜ` untouched.
Generalizes single-state `collapseToAbsorbing` to arbitrary multi-state cyclic blocks. -/
def collapseClosedSet (G : Game A) (C : Finset S)
    (vC : {s : S // s ∈ C} → I → ℝ) : Game A where
  transition s a :=
    if s ∈ C then FinDist.pure s else G.transition s a
  stageGame s :=
    if hs : s ∈ C then ⟨fun i _ => vC ⟨s, hs⟩ i⟩ else G.stageGame s

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] in
lemma collapseClosedSet_stageGame_of_not_mem (G : Game A) (C : Finset S)
    (vC : {s : S // s ∈ C} → I → ℝ) {s : S} (hs : s ∉ C) :
    (collapseClosedSet G C vC).stageGame s = G.stageGame s := by
  simp [collapseClosedSet, hs]

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] in
lemma collapseClosedSet_transition_of_not_mem (G : Game A) (C : Finset S)
    (vC : {s : S // s ∈ C} → I → ℝ) {s : S} (hs : s ∉ C) (a : JointAction A s) :
    (collapseClosedSet G C vC).transition s a = G.transition s a := by
  simp [collapseClosedSet, hs]

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] in
lemma collapseClosedSet_transition_of_mem (G : Game A) (C : Finset S)
    (vC : {s : S // s ∈ C} → I → ℝ) {s : S} (hs : s ∈ C) (a : JointAction A s) :
    (collapseClosedSet G C vC).transition s a = FinDist.pure s := by
  simp [collapseClosedSet, hs]

omit [∀ s i, Nonempty (A s i)] in
/-- Every state inside `C` is absorbing with constant stage payoff `vC ⟨s, hs⟩ i` in
`collapseClosedSet G C vC` under any profile and history. -/
lemma collapseClosedSet_stage_of_mem (G : Game A) (C : Finset S)
    (vC : {s : S // s ∈ C} → I → ℝ) (σ : Profile A) (i : I)
    (t : ℕ) (h : History A) {s : S} (hs : s ∈ C) :
    (collapseClosedSet G C vC).stage σ i t h s = vC ⟨s, hs⟩ i := by
  induction t generalizing h with
  | zero =>
    rw [Game.stage]
    have hpay : ((collapseClosedSet G C vC).stageGame s).payoff i = fun _ => vC ⟨s, hs⟩ i := by
      funext a
      simp [collapseClosedSet, hs]
    rw [hpay, FinDist.expect_const]
  | succ t ih =>
    rw [Game.stage]
    have hstep : ∀ a : JointAction A s,
        ((collapseClosedSet G C vC).transition s a).expect
          (fun u => (collapseClosedSet G C vC).stage σ i t (⟨s, a⟩ :: h) u) =
          vC ⟨s, hs⟩ i := by
      intro a
      rw [collapseClosedSet_transition_of_mem G C vC hs a, FinDist.expect_pure]
      exact ih (⟨s, a⟩ :: h)
    simp_rw [hstep]
    exact FinDist.expect_const _ _

/-- **Multi-State Block Splicing (Deviation Upper Bound):**
For any closed set `C` and arbitrary complementary block `Cᶜ`, splicing a block profile `σ_blk`
with a closed-subgame profile `σ_C` increases unilateral deviation payoffs by at most
`n * δ + 2 * B * N_C` relative to `collapseClosedSet G C vC`. -/
lemma sum_stage_splice_dev_le_closed (G : Game A) (C : Finset S) (hC : IsClosedSet G C)
    (vC : {s : S // s ∈ C} → I → ℝ)
    (σ_blk : Profile A) (σ_C : Profile (SubAct A C))
    (i : I) (τ : Strategy A i) {δ B : ℝ} {N_C : ℕ}
    (hδ : 0 ≤ δ) (hBG : G.payoffBound ≤ B)
    (hBv : ∀ s : {s : S // s ∈ C}, |vC s i| ≤ B)
    (hSub : ∀ (m : ℕ), N_C ≤ m → ∀ (s : {s : S // s ∈ C}) (τ_C : Strategy (SubAct A C) i),
      average ((restrictGame G C hC).stream s (Function.update σ_C i τ_C) i) m ≤ vC s i + δ) :
    ∀ (n : ℕ) (h : History A), cPrefix C h = [] → ∀ (s : S),
      (∑ t ∈ Finset.range n,
          G.stage (Function.update (spliceProfile C σ_blk σ_C) i τ) i t h s) ≤
        (∑ t ∈ Finset.range n,
          (collapseClosedSet G C vC).stage (Function.update σ_blk i τ) i t h s) +
          (n : ℝ) * δ + 2 * B * (N_C : ℝ) := by
  have hB0 : 0 ≤ B := le_trans G.payoffBound_nonneg hBG
  intro n
  induction n with
  | zero =>
    intro h _ s
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  | succ n ih =>
    intro h hh s
    by_cases hs : s ∈ C
    · have hlhs :
          (∑ t ∈ Finset.range (n + 1),
            G.stage (Function.update (spliceProfile C σ_blk σ_C) i τ) i t h s) =
          ∑ t ∈ Finset.range (n + 1),
            (restrictGame G C hC).stream ⟨s, hs⟩
              (Function.update σ_C i (tailDev C h τ)) i t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact spliceProfile_dev_stage_mem G C hC σ_blk σ_C i τ t hh hs
      have hrhs :
          (∑ t ∈ Finset.range (n + 1),
            (collapseClosedSet G C vC).stage (Function.update σ_blk i τ) i t h s) =
          ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i := by
        have hconst : ∀ t ∈ Finset.range (n + 1),
            (collapseClosedSet G C vC).stage (Function.update σ_blk i τ) i t h s =
              vC ⟨s, hs⟩ i := fun t _ =>
          collapseClosedSet_stage_of_mem G C vC _ i t h hs
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hlhs, hrhs]
      by_cases hge : N_C ≤ n + 1
      · have havg := hSub (n + 1) hge ⟨s, hs⟩ (tailDev C h τ)
        unfold average at havg
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hmul := (div_le_iff₀ hpos).mp havg
        have hnonneg : 0 ≤ 2 * B * (N_C : ℝ) := by positivity
        push_cast at hmul ⊢
        linarith
      · have hlt : n + 1 ≤ N_C := by omega
        have hcrude :
            (∑ t ∈ Finset.range (n + 1),
              (restrictGame G C hC).stream ⟨s, hs⟩
                (Function.update σ_C i (tailDev C h τ)) i t) ≤
              ((n + 1 : ℕ) : ℝ) * B := by
          calc (∑ t ∈ Finset.range (n + 1),
                (restrictGame G C hC).stream ⟨s, hs⟩
                  (Function.update σ_C i (tailDev C h τ)) i t)
              ≤ ∑ _t ∈ Finset.range (n + 1), B := Finset.sum_le_sum fun t _ => by
                have hst := spliceProfile_dev_stage_mem G C hC σ_blk σ_C i τ t hh hs
                unfold Game.stream
                rw [← hst]
                exact le_trans (le_abs_self _) (le_trans (G.abs_stage_le_payoffBound _ _ _ _ _) hBG)
            _ = ((n + 1 : ℕ) : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        have hv_lo : -B ≤ vC ⟨s, hs⟩ i := (abs_le.mp (hBv ⟨s, hs⟩)).1
        have hleR : ((n + 1 : ℕ) : ℝ) ≤ (N_C : ℝ) := by exact_mod_cast hlt
        have h1 : ((n + 1 : ℕ) : ℝ) * (2 * B) ≤ 2 * B * (N_C : ℝ) := by nlinarith
        have h2 : ((n + 1 : ℕ) : ℝ) * B ≤ ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i +
            ((n + 1 : ℕ) : ℝ) * (2 * B) := by nlinarith
        have h3 : 0 ≤ ((n + 1 : ℕ) : ℝ) * δ := by positivity
        push_cast at hcrude h1 h2 h3 ⊢
        linarith
    · rw [sum_range_succ_stage, sum_range_succ_stage]
      have hlaw : jointLaw (Function.update (spliceProfile C σ_blk σ_C) i τ) h s =
          jointLaw (Function.update σ_blk i τ) h s := by
        unfold jointLaw
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, spliceProfile, hs]
      have hsg := collapseClosedSet_stageGame_of_not_mem G C vC hs
      have htr := collapseClosedSet_transition_of_not_mem G C vC hs
      rw [hlaw, hsg]
      simp_rw [htr]
      have htail :
          (jointLaw (Function.update σ_blk i τ) h s).expect (fun a =>
            (G.transition s a).expect (fun s' =>
              ∑ t ∈ Finset.range n,
                G.stage (Function.update (spliceProfile C σ_blk σ_C) i τ) i t
                  (⟨s, a⟩ :: h) s')) ≤
          (jointLaw (Function.update σ_blk i τ) h s).expect (fun a =>
            (G.transition s a).expect (fun s' =>
              ∑ t ∈ Finset.range n,
                (collapseClosedSet G C vC).stage (Function.update σ_blk i τ) i t
                  (⟨s, a⟩ :: h) s')) + ((n : ℝ) * δ + 2 * B * (N_C : ℝ)) := by
        have hstep_le :
            (jointLaw (Function.update σ_blk i τ) h s).expect (fun a =>
              (G.transition s a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  G.stage (Function.update (spliceProfile C σ_blk σ_C) i τ) i t
                    (⟨s, a⟩ :: h) s')) ≤
            (jointLaw (Function.update σ_blk i τ) h s).expect (fun a =>
              (G.transition s a).expect (fun s' =>
                (∑ t ∈ Finset.range n,
                  (collapseClosedSet G C vC).stage (Function.update σ_blk i τ) i t
                    (⟨s, a⟩ :: h) s') + ((n : ℝ) * δ + 2 * B * (N_C : ℝ)))) := by
          refine FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun s' => ?_
          have hih := ih (⟨s, a⟩ :: h) (cPrefix_cons_not_mem hs a h) s'
          linarith
        simpa only [FinDist.expect_add, FinDist.expect_const] using hstep_le
      push_cast
      linarith

/-- **Multi-State Block Splicing (On-Path Two-Sided Bound):**
For any closed set `C` and arbitrary complementary block `Cᶜ`, the `n`-stage on-path total
payoff of `spliceProfile C σ_blk σ_C` in `G` differs from `σ_blk` in `collapseClosedSet G C vC`
by at most `n * δ + 2 * B * N_C`. -/
lemma abs_sum_stage_splice_sub_le_closed (G : Game A) (C : Finset S) (hC : IsClosedSet G C)
    (vC : {s : S // s ∈ C} → I → ℝ)
    (σ_blk : Profile A) (σ_C : Profile (SubAct A C))
    (i : I) {δ B : ℝ} {N_C : ℕ}
    (hδ : 0 ≤ δ) (hBG : G.payoffBound ≤ B)
    (hBv : ∀ s : {s : S // s ∈ C}, |vC s i| ≤ B)
    (hSub : ∀ (m : ℕ), N_C ≤ m → ∀ (s : {s : S // s ∈ C}),
      |average ((restrictGame G C hC).stream s σ_C i) m - vC s i| ≤ δ) :
    ∀ (n : ℕ) (h : History A), cPrefix C h = [] → ∀ (s : S),
      |(∑ t ∈ Finset.range n, G.stage (spliceProfile C σ_blk σ_C) i t h s) -
        (∑ t ∈ Finset.range n, (collapseClosedSet G C vC).stage σ_blk i t h s)| ≤
        (n : ℝ) * δ + 2 * B * (N_C : ℝ) := by
  have hB0 : 0 ≤ B := le_trans G.payoffBound_nonneg hBG
  intro n
  induction n with
  | zero =>
    intro h _ s
    simp only [Finset.range_zero, Finset.sum_empty, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    positivity
  | succ n ih =>
    intro h hh s
    by_cases hs : s ∈ C
    · have hlhs :
          (∑ t ∈ Finset.range (n + 1), G.stage (spliceProfile C σ_blk σ_C) i t h s) =
          ∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact spliceProfile_stage_mem G C hC σ_blk σ_C i t hh hs
      have hrhs :
          (∑ t ∈ Finset.range (n + 1), (collapseClosedSet G C vC).stage σ_blk i t h s) =
          ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i := by
        have hconst : ∀ t ∈ Finset.range (n + 1),
            (collapseClosedSet G C vC).stage σ_blk i t h s = vC ⟨s, hs⟩ i := fun t _ =>
          collapseClosedSet_stage_of_mem G C vC _ i t h hs
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hlhs, hrhs]
      by_cases hge : N_C ≤ n + 1
      · have havg := hSub (n + 1) hge ⟨s, hs⟩
        unfold average at havg
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
        have heq :
            (∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) -
              ((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i =
            ((n + 1 : ℕ) : ℝ) *
              ((∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) /
                ((n + 1 : ℕ) : ℝ) - vC ⟨s, hs⟩ i) := by
          field_simp [hne]
        rw [heq, abs_mul, abs_of_pos hpos]
        have hmul : ((n + 1 : ℕ) : ℝ) *
            |(∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t) /
              ((n + 1 : ℕ) : ℝ) - vC ⟨s, hs⟩ i| ≤ ((n + 1 : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_left havg hpos.le
        have hnonneg : 0 ≤ 2 * B * (N_C : ℝ) := by positivity
        push_cast at hmul ⊢
        linarith
      · have hlt : n + 1 ≤ N_C := by omega
        have hcrude :
            |∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t| ≤
              ((n + 1 : ℕ) : ℝ) * B := by
          calc |∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t|
              ≤ ∑ t ∈ Finset.range (n + 1),
                  |(restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t ∈ Finset.range (n + 1), B := Finset.sum_le_sum fun t _ => by
                have hst := spliceProfile_stage_mem G C hC σ_blk σ_C i t hh hs
                unfold Game.stream
                rw [← hst]
                exact le_trans (G.abs_stage_le_payoffBound _ _ _ _ _) hBG
            _ = ((n + 1 : ℕ) : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        have hv_abs : |((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i| ≤ ((n + 1 : ℕ) : ℝ) * B := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hBv ⟨s, hs⟩) (Nat.cast_nonneg _)
        have htri := abs_sub
          (∑ t ∈ Finset.range (n + 1), (restrictGame G C hC).stream ⟨s, hs⟩ σ_C i t)
          (((n + 1 : ℕ) : ℝ) * vC ⟨s, hs⟩ i)
        have hleR : ((n + 1 : ℕ) : ℝ) ≤ (N_C : ℝ) := by exact_mod_cast hlt
        have h1 : ((n + 1 : ℕ) : ℝ) * (2 * B) ≤ 2 * B * (N_C : ℝ) := by nlinarith
        have h3 : 0 ≤ ((n + 1 : ℕ) : ℝ) * δ := by positivity
        push_cast at hcrude hv_abs htri h1 h3 ⊢
        linarith
    · rw [sum_range_succ_stage, sum_range_succ_stage]
      have hlaw : jointLaw (spliceProfile C σ_blk σ_C) h s = jointLaw σ_blk h s := by
        unfold jointLaw
        congr 1
        funext j
        simp [spliceProfile, hs]
      have hsg := collapseClosedSet_stageGame_of_not_mem G C vC hs
      have htr := collapseClosedSet_transition_of_not_mem G C vC hs
      rw [hlaw, hsg]
      simp_rw [htr]
      have hdiff :
          ((jointLaw σ_blk h s).expect (fun a => (G.stageGame s).payoff i a) +
              (jointLaw σ_blk h s).expect (fun a =>
                (G.transition s a).expect (fun s' =>
                  ∑ t ∈ Finset.range n,
                    G.stage (spliceProfile C σ_blk σ_C) i t (⟨s, a⟩ :: h) s'))) -
          ((jointLaw σ_blk h s).expect (fun a => (G.stageGame s).payoff i a) +
              (jointLaw σ_blk h s).expect (fun a =>
                (G.transition s a).expect (fun s' =>
                  ∑ t ∈ Finset.range n,
                    (collapseClosedSet G C vC).stage σ_blk i t (⟨s, a⟩ :: h) s'))) =
          (jointLaw σ_blk h s).expect (fun a =>
            (G.transition s a).expect (fun s' =>
              (∑ t ∈ Finset.range n,
                  G.stage (spliceProfile C σ_blk σ_C) i t (⟨s, a⟩ :: h) s') -
                (∑ t ∈ Finset.range n,
                  (collapseClosedSet G C vC).stage σ_blk i t (⟨s, a⟩ :: h) s'))) := by
        have hlin : ∀ a,
            (G.transition s a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  G.stage (spliceProfile C σ_blk σ_C) i t (⟨s, a⟩ :: h) s') -
              (G.transition s a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  (collapseClosedSet G C vC).stage σ_blk i t (⟨s, a⟩ :: h) s') =
            (G.transition s a).expect (fun s' =>
              (∑ t ∈ Finset.range n,
                  G.stage (spliceProfile C σ_blk σ_C) i t (⟨s, a⟩ :: h) s') -
                (∑ t ∈ Finset.range n,
                  (collapseClosedSet G C vC).stage σ_blk i t (⟨s, a⟩ :: h) s')) := by
          intro a
          unfold FinDist.expect
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s' _ => by ring
        have houter :
            (jointLaw σ_blk h s).expect (fun a =>
              (G.transition s a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  G.stage (spliceProfile C σ_blk σ_C) i t (⟨s, a⟩ :: h) s')) -
            (jointLaw σ_blk h s).expect (fun a =>
              (G.transition s a).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  (collapseClosedSet G C vC).stage σ_blk i t (⟨s, a⟩ :: h) s')) =
            (jointLaw σ_blk h s).expect (fun a =>
              (G.transition s a).expect (fun s' =>
                (∑ t ∈ Finset.range n,
                    G.stage (spliceProfile C σ_blk σ_C) i t (⟨s, a⟩ :: h) s') -
                  (∑ t ∈ Finset.range n,
                    (collapseClosedSet G C vC).stage σ_blk i t (⟨s, a⟩ :: h) s'))) := by
          simp_rw [← hlin]
          unfold FinDist.expect
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        linarith
      rw [hdiff]
      calc
        |(jointLaw σ_blk h s).expect (fun a =>
            (G.transition s a).expect (fun s' =>
              (∑ t ∈ Finset.range n,
                  G.stage (spliceProfile C σ_blk σ_C) i t (⟨s, a⟩ :: h) s') -
                (∑ t ∈ Finset.range n,
                  (collapseClosedSet G C vC).stage σ_blk i t (⟨s, a⟩ :: h) s')))|
            ≤ (n : ℝ) * δ + 2 * B * (N_C : ℝ) := by
          refine FinDist.abs_expect_le _ fun a => FinDist.abs_expect_le _ fun s' => ?_
          exact ih (⟨s, a⟩ :: h) (cPrefix_cons_not_mem hs a h) s'
        _ ≤ ((n + 1 : ℕ) : ℝ) * δ + 2 * B * (N_C : ℝ) := by
          push_cast
          linarith

/-- **General Multi-State Closed-Set Insertion Theorem:**
For any finite stochastic game `G`, any closed subset `C`, and any uniform equilibrium payoff
`vC` of `restrictGame G C hC`: if `v : S → I → ℝ` extends `vC` on `C` and is a uniform
equilibrium payoff of the collapsed game `collapseClosedSet G C vC`, then `v` is a uniform
equilibrium payoff of `G` preserving `vC` on `C`. -/
theorem uniformEquilibrium_of_collapsedClosedSet (G : Game A) (C : Finset S)
    (hC : IsClosedSet G C) (vC : {s : S // s ∈ C} → I → ℝ)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC)
    (v : S → I → ℝ) (hext : ∀ s : {s : S // s ∈ C}, v s.val = vC s)
    (hcol : (collapseClosedSet G C vC).IsUniformEquilibriumPayoff v) :
    G.IsUniformEquilibriumPayoff v ∧ ∀ s : {s : S // s ∈ C}, v s.val = vC s := by
  refine ⟨(Game.hasUniformPayoffs_iff_joint G v).mp fun ε hε => ?_, hext⟩
  have hδ : 0 < ε / 8 := by linarith
  obtain ⟨σ_C, N_C, -, hN_C, -, -, havg_C, -⟩ := hvC (ε / 8) hδ
  obtain ⟨σ_blk, N_blk, -, hN_blk, -, -, havg_blk, -⟩ := hcol (ε / 8) hδ
  let B : ℝ := G.payoffBound + 1
  have hBG : G.payoffBound ≤ B := by dsimp only [B]; linarith
  have hBv : ∀ (s : {s : S // s ∈ C}) (i : I), |vC s i| ≤ B := by
    intro s i
    obtain ⟨σ₁, N₁, -, hN₁, -, -, havg₁, -⟩ := hvC 1 one_pos
    have hdel := (Game.delivers_iff _ _ _ _ _).mp (havg₁ N₁ le_rfl) s i
    have hst_bound : |average ((restrictGame G C hC).stream s σ₁ i) N₁| ≤ G.payoffBound := by
      have hn1 : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
      unfold average
      rw [abs_div, abs_of_pos hn1, div_le_iff₀ hn1]
      calc
        |∑ t ∈ Finset.range N₁, (restrictGame G C hC).stream s σ₁ i t|
            ≤ ∑ t ∈ Finset.range N₁, |(restrictGame G C hC).stream s σ₁ i t| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range N₁, G.payoffBound := Finset.sum_le_sum fun t _ => by
            have hst := spliceProfile_stage_mem G C hC σ_blk σ₁ i t (h₀ := []) rfl s.2
            unfold Game.stream
            rw [← hst]
            exact G.abs_stage_le_payoffBound _ _ _ _ _
        _ = G.payoffBound * (N₁ : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have htri := abs_sub_abs_le_abs_sub (vC s i) (average ((restrictGame G C hC).stream s σ₁ i) N₁)
    rw [abs_sub_comm] at htri
    dsimp only [B]
    linarith [hdel.1]
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * B * (N_C : ℝ) / (ε / 8))
  let N : ℕ := max (max N_blk N_C) (max M 1)
  have hN_pos : 1 ≤ N := le_trans (le_max_right M 1) (le_max_right _ _)
  have hN_blk_le : N_blk ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_M_le : M ≤ N := le_trans (le_max_left M 1) (le_max_right _ _)
  refine ⟨spliceProfile C σ_blk σ_C, N, hN_pos, fun n hn => ?_⟩
  rw [Game.delivers_iff]
  intro s i
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans hN_pos hn)
  have htail_err : 2 * B * (N_C : ℝ) / (n : ℝ) ≤ ε / 8 := by
    have h1 : 2 * B * (N_C : ℝ) / (ε / 8) < (n : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast (le_trans hN_M_le hn))
    have h2 : 2 * B * (N_C : ℝ) < (n : ℝ) * (ε / 8) := (div_lt_iff₀ hδ).mp h1
    exact ((div_le_iff₀ hn_pos).mpr (by linarith)).trans_eq rfl
  have hblk_del := (Game.delivers_iff _ _ _ _ _).mp (havg_blk n (le_trans hN_blk_le hn)) s i
  have hSub_on : ∀ (m : ℕ), N_C ≤ m → ∀ (u : {s : S // s ∈ C}),
      |average ((restrictGame G C hC).stream u σ_C i) m - vC u i| ≤ ε / 8 := fun m hm u =>
    ((Game.delivers_iff _ _ _ _ _).mp (havg_C m hm) u i).1
  have hSub_dev : ∀ (m : ℕ), N_C ≤ m → ∀ (u : {s : S // s ∈ C}) (τ_C : Strategy (SubAct A C) i),
      average ((restrictGame G C hC).stream u (Function.update σ_C i τ_C) i) m ≤
        vC u i + ε / 4 := fun m hm u τ_C => by
    have hdu := (Game.delivers_iff _ _ _ _ _).mp (havg_C m hm) u i
    have hreg := hdu.2 τ_C
    have hhi := (abs_le.mp hdu.1).2
    linarith
  have hon_sum := abs_sum_stage_splice_sub_le_closed G C hC vC σ_blk σ_C i hδ.le hBG
    (fun u => hBv u i) hSub_on n [] rfl s
  have hon_avg :
      |average (G.stream s (spliceProfile C σ_blk σ_C) i) n -
        average ((collapseClosedSet G C vC).stream s σ_blk i) n| ≤ ε / 4 := by
    unfold average Game.stream
    rw [← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have h2 : 2 * B * (N_C : ℝ) ≤ (ε / 8) * (n : ℝ) := (div_le_iff₀ hn_pos).mp htail_err
    linarith
  refine ⟨?_, fun τ => ?_⟩
  · have htri :
        |average (G.stream s (spliceProfile C σ_blk σ_C) i) n - v s i| ≤
          |average (G.stream s (spliceProfile C σ_blk σ_C) i) n -
            average ((collapseClosedSet G C vC).stream s σ_blk i) n| +
          |average ((collapseClosedSet G C vC).stream s σ_blk i) n - v s i| := by
      simpa using abs_sub_le
        (average (G.stream s (spliceProfile C σ_blk σ_C) i) n)
        (average ((collapseClosedSet G C vC).stream s σ_blk i) n)
        (v s i)
    linarith [hblk_del.1]
  · have hdev_sum := sum_stage_splice_dev_le_closed G C hC vC σ_blk σ_C i τ
      (by linarith : (0 : ℝ) ≤ ε / 4) hBG (fun u => hBv u i) hSub_dev n [] rfl s
    have hdev_avg :
        average (G.stream s (Function.update (spliceProfile C σ_blk σ_C) i τ) i) n ≤
          average ((collapseClosedSet G C vC).stream s (Function.update σ_blk i τ) i) n +
            (ε / 4 + ε / 8) := by
      unfold average Game.stream
      have hdiv := div_le_div_of_nonneg_right hdev_sum hn_pos.le
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hsimp :
          ((∑ t ∈ Finset.range n,
              (collapseClosedSet G C vC).stage (Function.update σ_blk i τ) i t [] s) +
            (n : ℝ) * (ε / 4) + 2 * B * (N_C : ℝ)) / (n : ℝ) =
          (∑ t ∈ Finset.range n,
              (collapseClosedSet G C vC).stage (Function.update σ_blk i τ) i t [] s) / (n : ℝ) +
            ε / 4 + 2 * B * (N_C : ℝ) / (n : ℝ) := by
        field_simp [hne]
      rw [hsimp] at hdiv
      linarith
    have hblk_reg := hblk_del.2 τ
    have hon_lo := (abs_le.mp hon_avg).1
    linarith [hdev_avg, hblk_reg, hon_lo]

/-- Existential extension corollary: any uniform equilibrium payoff of `collapseClosedSet G C vC`
extending `vC` lifts to an existential uniform equilibrium of `G` preserving `vC` on `C`. -/
theorem exists_uniformEquilibrium_extension_of_collapsedClosedSet (G : Game A) (C : Finset S)
    (hC : IsClosedSet G C) (vC : {s : S // s ∈ C} → I → ℝ)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC)
    (hcol : ∃ v : S → I → ℝ,
      (collapseClosedSet G C vC).IsUniformEquilibriumPayoff v ∧
        ∀ s : {s : S // s ∈ C}, v s.val = vC s) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v ∧ ∀ s : {s : S // s ∈ C}, v s.val = vC s := by
  obtain ⟨v, hv, hext⟩ := hcol
  exact ⟨v, uniformEquilibrium_of_collapsedClosedSet G C hC vC hvC v hext hv⟩

end ClosedSetCollapse

/-! ## Section 3: Positive Recursive Communicating-Block Insertion (`#5`) -/

section PositiveRecursiveBlockInsertion

variable [DecidableEq S] [∀ s i, Nonempty (A s i)]

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-- Extend a closed-set payoff `vC : ↥C → I → ℝ` by a constant block target `c : I → ℝ` on
`Cᶜ`. -/
def extendByConst (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ) (c : I → ℝ) : S → I → ℝ :=
  fun s i => if hs : s ∈ C then vC ⟨s, hs⟩ i else c i

omit [Fintype I] [DecidableEq I] [Fintype S] in
lemma extendByConst_of_mem (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ) (c : I → ℝ)
    (s : {s : S // s ∈ C}) :
    extendByConst C vC c s.val = vC s := by
  funext i
  simp [extendByConst, s.2]

omit [Fintype I] [DecidableEq I] [Fintype S] in
lemma extendByConst_of_not_mem (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ) (c : I → ℝ)
    {s : S} (hs : s ∉ C) (i : I) :
    extendByConst C vC c s i = c i := by
  simp [extendByConst, hs]

omit [∀ s i, Nonempty (A s i)] in
/-- **Collapsed Positive Recursive Block Equilibrium Criterion:**
On a game with zero stage rewards outside `C`, nonnegative continuation `vC ≥ 0` on `C`, and
nonnegative block target `c ≥ 0` on `Cᶜ`: any `ε`-family of behavioral profiles on
`collapseClosedSet G C vC` delivering Cesàro average `c` from states outside `C` and keeping
pure-deviation block-exit drift `≤ 0` on `Cᶜ` proves
`(collapseClosedSet G C vC).IsUniformEquilibriumPayoff (extendByConst C vC c)`. -/
theorem collapseClosedSet_equilibrium_of_exitDrift [∀ s i, DecidableEq (A s i)]
    (G : Game A) (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hblk : ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A) (N : ℕ), 1 ≤ N ∧
        (∀ n ≥ N, ∀ s ∉ C, ∀ i,
          |average ((collapseClosedSet G C vC).stream s σ i) n - c i| ≤ ε) ∧
        (∀ h s, s ∉ C → ∀ i (b : A s i),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
          μ.expect (blockExitDrift G Cᶜ (fun u => extendByConst C vC c u i) (c i) s) ≤ 0)) :
    (collapseClosedSet G C vC).IsUniformEquilibriumPayoff (extendByConst C vC c) := by
  let v := extendByConst C vC c
  refine equilibrium_of_superharmonic_delivery (collapseClosedSet G C vC) v fun ε hε => ?_
  obtain ⟨σ, N, hN, havg_out, hdrift⟩ := hblk ε hε
  refine ⟨σ, N, hN, ?_, ?_⟩
  · intro n hn s i
    by_cases hs : s ∈ C
    · have hst : (collapseClosedSet G C vC).stream s σ i = fun _ => vC ⟨s, hs⟩ i :=
        funext fun t => collapseClosedSet_stage_of_mem G C vC σ i t [] hs
      rw [hst, average_const (vC ⟨s, hs⟩ i) (le_trans hN hn)]
      simp [v, extendByConst, hs, hε.le]
    · simpa [v, extendByConst, hs] using havg_out n hn s hs i
  · intro i h s b
    let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
    by_cases hs : s ∈ C
    · have hpay_eq : ((collapseClosedSet G C vC).stageGame s).payoff i = fun _ => vC ⟨s, hs⟩ i := by
        funext a
        simp [collapseClosedSet, hs]
      have htr_eq : ∀ a, ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i) =
          vC ⟨s, hs⟩ i := fun a => by
        rw [collapseClosedSet_transition_of_mem G C vC hs a, FinDist.expect_pure]
        simp [v, extendByConst, hs]
      refine ⟨?_, ?_⟩
      · change μ.expect (((collapseClosedSet G C vC).stageGame s).payoff i) ≤ v s i + ε
        rw [hpay_eq, FinDist.expect_const]
        simp [v, extendByConst, hs, hε.le]
      · change μ.expect
          (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) ≤ v s i
        simp_rw [htr_eq]
        rw [FinDist.expect_const]
        simp [v, extendByConst, hs]
    · have hpay0 : ((collapseClosedSet G C vC).stageGame s).payoff i = fun _ => 0 := by
        funext a
        rw [collapseClosedSet_stageGame_of_not_mem G C vC hs]
        exact hz s hs i a
      have htr_eq : ∀ a, (collapseClosedSet G C vC).transition s a = G.transition s a :=
        collapseClosedSet_transition_of_not_mem G C vC hs
      have hconstC : ∀ u ∈ Cᶜ, v u i = c i := fun u hu => by
        simp [v, extendByConst, Finset.mem_compl.mp hu]
      refine ⟨?_, ?_⟩
      · change μ.expect (((collapseClosedSet G C vC).stageGame s).payoff i) ≤ v s i + ε
        rw [hpay0, FinDist.expect_const]
        simp only [v, extendByConst, hs, ↓reduceDIte]
        linarith [hc i]
      · change μ.expect
          (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) ≤ v s i
        simp_rw [htr_eq]
        rw [expect_continuation_eq_add_blockExitDrift G Cᶜ (fun u => v u i) (c i) hconstC s μ]
        have hvs : v s i = c i := extendByConst_of_not_mem C vC c hs i
        rw [hvs]
        exact add_le_of_nonpos_right (hdrift h s hs i b)

/-- **#5 Three-Player Positive Recursive Block Insertion (Collapsed-Block Reduction):**
For any three-player game `G` with closed solved core `C`, communicating zero-reward block `Cᶜ`,
and nonnegative continuation `vC ≥ 0`: any uniform equilibrium of `collapseClosedSet G C vC`
extending `vC` lifts to `∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s`. -/
theorem threePlayer_positiveRecursive_blockInsertion_of_collapsed
    {A3 : S → Fin 3 → Type} [∀ s i, Fintype (A3 s i)] [∀ s i, Nonempty (A3 s i)]
    (G : Game (I := Fin 3) (S := S) A3) (C : Finset S)
    (hC : IsClosedSet G C) (vC : ↥C → Fin 3 → ℝ)
    (_hcomm : ∀ s ∉ C, ∀ t ∉ C, Communicates G s t)
    (_hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (_hvC_nn : ∀ s i, 0 ≤ vC s i)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC)
    (hcol : ∃ v : S → Fin 3 → ℝ,
      (collapseClosedSet G C vC).IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s) :
    ∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s :=
  exists_uniformEquilibrium_extension_of_collapsedClosedSet G C hC vC hvC hcol

/-- **#5 Three-Player Positive Recursive Block Insertion (Exit-Drift Criterion):**
Combines `collapseClosedSet_equilibrium_of_exitDrift` and
`uniformEquilibrium_of_collapsedClosedSet`: for a three-player game with closed solved core `C`,
communicating zero-reward block `Cᶜ`, and nonnegative continuation `vC ≥ 0`, any nonnegative
block target `c : Fin 3 → ℝ` backed by an `ε`-family of behavioral profiles on `Cᶜ` with
Cesàro exit delivery to `c` and non-positive pure-deviation block-exit drift yields
`∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s`. -/
theorem threePlayer_positiveRecursive_blockInsertion_of_exitDrift
    {A3 : S → Fin 3 → Type} [∀ s i, Fintype (A3 s i)] [∀ s i, Nonempty (A3 s i)]
    [∀ s i, DecidableEq (A3 s i)]
    (G : Game (I := Fin 3) (S := S) A3) (C : Finset S)
    (hC : IsClosedSet G C) (vC : ↥C → Fin 3 → ℝ)
    (_hcomm : ∀ s ∉ C, ∀ t ∉ C, Communicates G s t)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (_hvC_nn : ∀ s i, 0 ≤ vC s i)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC)
    (c : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hblk : ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A3) (N : ℕ), 1 ≤ N ∧
        (∀ n ≥ N, ∀ s ∉ C, ∀ i,
          |average ((collapseClosedSet G C vC).stream s σ i) n - c i| ≤ ε) ∧
        (∀ h s, s ∉ C → ∀ i (b : A3 s i),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
          μ.expect (blockExitDrift G Cᶜ (fun u => extendByConst C vC c u i) (c i) s) ≤ 0)) :
    ∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s :=
  exists_uniformEquilibrium_extension_of_collapsedClosedSet G C hC vC hvC
    ⟨extendByConst C vC c,
      collapseClosedSet_equilibrium_of_exitDrift G C vC hz c hc hblk,
      extendByConst_of_mem C vC c⟩

/-! ### Vanishing-Discount Nonnegative Target Construction & Positive-Exit Block Insertion -/

open Filter Topology

omit [∀ s i, Nonempty (A s i)] in
/-- Every stationary `l`-discounted equilibrium of `collapseClosedSet G C vC` (`0 < l < 1`)
equals `vC` on every absorbing state in `C`. -/
theorem discountedStationaryEq_collapseClosedSet_eq_vC [∀ s i, DecidableEq (A s i)]
    (G : Game A) (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ)
    {l : ℝ} (hl0 : 0 < l) {w : S → I → ℝ} {x : ∀ s i, FinDist (A s i)}
    (heq : IsDiscountedStationaryEq (collapseClosedSet G C vC) l w x)
    (s : {s : S // s ∈ C}) (i : I) :
    w s.val i = vC s i := by
  have hb := heq.1 s.val i
  have hpay : ((collapseClosedSet G C vC).stageGame s.val).payoff i = fun _ => vC s i := by
    funext a
    simp [collapseClosedSet, s.2]
  have htr : ∀ a, ((collapseClosedSet G C vC).transition s.val a).expect (fun u => w u i) =
      w s.val i := fun a => by
    rw [collapseClosedSet_transition_of_mem G C vC s.2 a, FinDist.expect_pure]
  rw [hpay, FinDist.expect_const] at hb
  simp_rw [htr] at hb
  rw [FinDist.expect_const] at hb
  nlinarith

omit [∀ s i, Nonempty (A s i)] in
/-- Every stationary `l`-discounted equilibrium payoff of a positive-recursive collapsed game
`collapseClosedSet G C vC` (`0 < l < 1`, zero stage payoffs outside `C`, `vC ≥ 0` on `C`) is
globally nonnegative: `0 ≤ w s i` for all `s` and `i`. -/
theorem discountedStationaryEq_collapseClosedSet_nonneg [∀ s i, DecidableEq (A s i)]
    (G : Game A) (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (hvC_nn : ∀ s i, 0 ≤ vC s i)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {w : S → I → ℝ} {x : ∀ s i, FinDist (A s i)}
    (heq : IsDiscountedStationaryEq (collapseClosedSet G C vC) l w x)
    (s : S) (i : I) :
    0 ≤ w s i := by
  have hSne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  obtain ⟨smin, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun u => w u i) hSne
  have hlo : 0 ≤ w smin i := by
    by_cases hs : smin ∈ C
    · rw [discountedStationaryEq_collapseClosedSet_eq_vC G C vC hl0 heq ⟨smin, hs⟩ i]
      exact hvC_nn ⟨smin, hs⟩ i
    · have hb := heq.1 smin i
      have hpay : ((collapseClosedSet G C vC).stageGame smin).payoff i = fun _ => 0 := by
        funext a
        rw [collapseClosedSet_stageGame_of_not_mem G C vC hs]
        exact hz smin hs i a
      have hcont : w smin i ≤ (FinDist.productD (x smin)).expect
          (fun a => ((collapseClosedSet G C vC).transition smin a).expect (fun u => w u i)) := by
        calc w smin i = (FinDist.productD (x smin)).expect (fun _ => w smin i) :=
              (FinDist.expect_const _ _).symm
          _ ≤ (FinDist.productD (x smin)).expect
                (fun a => ((collapseClosedSet G C vC).transition smin a).expect (fun u => w u i)) :=
              FinDist.expect_mono _ fun a =>
                le_trans (by rw [FinDist.expect_const])
                  (FinDist.expect_mono _ fun u => hmin u (Finset.mem_univ u))
      rw [hpay, FinDist.expect_const, mul_zero, zero_add] at hb
      have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1.le
      nlinarith
  exact le_trans hlo (hmin s (Finset.mem_univ s))

omit [∀ s i, Nonempty (A s i)] in
/-- **Vanishing-Discount Nonnegative Harmonic Target Extraction on `collapseClosedSet`:**
From any sequence of stationary `l_n`-discounted equilibria of `collapseClosedSet G C vC`
(`l_n → 0⁺`), compactness extracts a nonnegative target vector `v ≥ 0` extending `vC` on `C`
and a limiting stationary profile `xstar` that is harmonic on path and superharmonic against
all unilateral pure deviations. -/
theorem vanishingDiscount_collapseClosedSet_nonneg_limit [∀ s i, DecidableEq (A s i)]
    (G : Game A) (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (hvC_nn : ∀ s i, 0 ≤ vC s i)
    (l : ℕ → ℝ) (w : ℕ → S → I → ℝ) (x : ℕ → ∀ s i, FinDist (A s i))
    (hl0 : ∀ n, 0 < l n) (hl1 : ∀ n, l n < 1) (hl_tend : Tendsto l atTop (𝓝 0))
    (heq : ∀ n, IsDiscountedStationaryEq (collapseClosedSet G C vC) (l n) (w n) (x n)) :
    ∃ (v : S → I → ℝ) (xstar : ∀ s i, FinDist (A s i)),
      (∀ s : {s : S // s ∈ C}, v s.val = vC s) ∧
      (∀ s i, 0 ≤ v s i) ∧
      (∀ s i,
        (FinDist.productD (xstar s)).expect
          (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) =
          v s i) ∧
      (∀ s i (b : A s i),
        let μ := FinDist.productD (Function.update (xstar s) i (FinDist.pure b))
        μ.expect (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) ≤
          v s i) := by
  obtain ⟨φ, v, xstar, hφ_mono, hw_tend, hx_tend⟩ :=
    vanishingDiscount_cluster_point (collapseClosedSet G C vC) l w x hl0 hl1 heq
  have hl_sub : Tendsto (fun k => l (φ k)) atTop (𝓝 0) :=
    hl_tend.comp hφ_mono.tendsto_atTop
  obtain ⟨hharm, hsup⟩ :=
    vanishingDiscount_limit_bellman (collapseClosedSet G C vC)
      (fun k => l (φ k)) (fun k => w (φ k)) (fun k => x (φ k))
      v xstar hl_sub hw_tend hx_tend (fun k => heq (φ k))
  refine ⟨v, xstar, ?_, ?_, hharm, hsup⟩
  · intro s
    funext i
    have hconst : (fun k => w (φ k) s.val i) = fun _ => vC s i :=
      funext fun k =>
        discountedStationaryEq_collapseClosedSet_eq_vC G C vC (hl0 (φ k)) (heq (φ k)) s i
    have ht := hw_tend s.val i
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro s i
    exact ge_of_tendsto (hw_tend s i) (Eventually.of_forall fun k =>
      discountedStationaryEq_collapseClosedSet_nonneg G C vC hz hvC_nn
        (hl0 (φ k)) (hl1 (φ k)) (heq (φ k)) s i)

/-- Every collapsed zero-reward block with nonnegative continuation values has a
nonnegative stationary Bellman limit, even when the limiting profile can stay indefinitely. -/
theorem exists_collapseClosedSet_nonneg_target [∀ s i, DecidableEq (A s i)]
    (G : Game A) (C : Finset S) (vC : ↥C → I → ℝ)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (hvC_nn : ∀ s i, 0 ≤ vC s i) :
    ∃ (v : S → I → ℝ) (xstar : ∀ s i, FinDist (A s i)),
      (∀ s : ↥C, v s.val = vC s) ∧ (∀ s i, 0 ≤ v s i) ∧
      (∀ s i, (FinDist.productD (xstar s)).expect
        (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) = v s i) ∧
      (∀ s i (b : A s i),
        let μ := FinDist.productD (Function.update (xstar s) i (FinDist.pure b))
        μ.expect (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) ≤
          v s i) := by
  obtain ⟨l, w, x, hl0, hl1, ht, heq⟩ :=
    exists_vanishingDiscount_stationary (collapseClosedSet G C vC)
  exact vanishingDiscount_collapseClosedSet_nonneg_limit G C vC hz hvC_nn l w x hl0 hl1 ht heq

omit [∀ s i, Nonempty (A s i)] in
private lemma collapseClosedSet_stage_sub_harmonic_le
    (G : Game A) (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (v : S → I → ℝ) (xstar : ∀ s i, FinDist (A s i))
    (hext : ∀ s : {s : S // s ∈ C}, v s.val = vC s)
    (hharm : ∀ s i,
      (FinDist.productD (xstar s)).expect
        (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) = v s i)
    {r M : ℝ} (hr0 : 0 ≤ r) (hM : ∀ s i, |v s i| ≤ M)
    (hstay : ∀ s ∉ C, (FinDist.productD (xstar s)).expect (blockStayProb G Cᶜ s) ≤ r)
    (i : I) (t : ℕ) (h : History A) (s : S) :
    |(collapseClosedSet G C vC).stage (stationaryProfile xstar) i t h s - v s i| ≤
      (if s ∈ C then 0 else M) * r ^ t := by
  induction t generalizing h s with
  | zero =>
    rw [pow_zero, mul_one]
    by_cases hs : s ∈ C
    · have hst := collapseClosedSet_stage_of_mem G C vC (stationaryProfile xstar) i 0 h hs
      have hvs : v s i = vC ⟨s, hs⟩ i := congrFun (hext ⟨s, hs⟩) i
      rw [hst, hvs, sub_self, abs_zero]
      simp [hs]
    · have hpay : ((collapseClosedSet G C vC).stageGame s).payoff i = fun _ => 0 := by
        funext a
        rw [collapseClosedSet_stageGame_of_not_mem G C vC hs]
        exact hz s hs i a
      rw [Game.stage, hpay, FinDist.expect_const, zero_sub, abs_neg]
      simp [hs, hM s i]
  | succ t ih =>
    by_cases hs : s ∈ C
    · have hst := collapseClosedSet_stage_of_mem G C vC (stationaryProfile xstar) i (t + 1) h hs
      have hvs : v s i = vC ⟨s, hs⟩ i := congrFun (hext ⟨s, hs⟩) i
      rw [hst, hvs, sub_self, abs_zero]
      simp [hs]
    · simp only [hs, ↓reduceIte]
      have hM0 : 0 ≤ M := le_trans (abs_nonneg (v s i)) (hM s i)
      have hstage :
          (collapseClosedSet G C vC).stage (stationaryProfile xstar) i (t + 1) h s - v s i =
            (FinDist.productD (xstar s)).expect (fun a =>
              ((collapseClosedSet G C vC).transition s a).expect (fun u =>
                (collapseClosedSet G C vC).stage (stationaryProfile xstar) i t (⟨s, a⟩ :: h) u -
                  v u i)) := by
        rw [Game.stage, jointLaw_stationaryProfile]
        conv_lhs => rw [← hharm s i]
        have hinner : ∀ a,
            ((collapseClosedSet G C vC).transition s a).expect (fun u =>
                (collapseClosedSet G C vC).stage (stationaryProfile xstar) i t (⟨s, a⟩ :: h) u) -
              ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i) =
            ((collapseClosedSet G C vC).transition s a).expect (fun u =>
                (collapseClosedSet G C vC).stage (stationaryProfile xstar) i t (⟨s, a⟩ :: h) u -
                  v u i) := fun a => by
          unfold FinDist.expect
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        unfold FinDist.expect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_sub]
        exact congrArg ((FinDist.productD (xstar s)).pmf a * ·) (hinner a)
      rw [hstage]
      calc |(FinDist.productD (xstar s)).expect (fun a =>
              ((collapseClosedSet G C vC).transition s a).expect (fun u =>
                (collapseClosedSet G C vC).stage (stationaryProfile xstar) i t (⟨s, a⟩ :: h) u -
                  v u i))|
          ≤ (FinDist.productD (xstar s)).expect (fun a =>
              ((collapseClosedSet G C vC).transition s a).expect (fun u =>
                (if u ∈ C then 0 else M) * r ^ t)) := by
            unfold FinDist.expect
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
            rw [abs_mul, abs_of_nonneg ((FinDist.productD (xstar s)).nonneg a)]
            refine mul_le_mul_of_nonneg_left ?_ ((FinDist.productD (xstar s)).nonneg a)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
            rw [abs_mul,
              abs_of_nonneg (((collapseClosedSet G C vC).transition s a).nonneg u)]
            exact mul_le_mul_of_nonneg_left (ih (⟨s, a⟩ :: h) u)
              (((collapseClosedSet G C vC).transition s a).nonneg u)
        _ = (FinDist.productD (xstar s)).expect (fun a =>
              blockStayProb G Cᶜ s a * (M * r ^ t)) := by
            refine FinDist.expect_congr _ fun a => ?_
            rw [collapseClosedSet_transition_of_not_mem G C vC hs a]
            unfold FinDist.expect blockStayProb
            rw [Finset.sum_mul]
            have hterm : ∀ u : S,
                (G.transition s a).pmf u * ((if u ∈ C then 0 else M) * r ^ t) =
                  if u ∈ Cᶜ then (G.transition s a).pmf u * (M * r ^ t) else 0 := by
              intro u
              by_cases hu : u ∈ C
              · simp [hu]
              · simp [hu]
            simp_rw [hterm, ← Finset.sum_filter]
            congr 1
            ext u
            simp
        _ = (FinDist.productD (xstar s)).expect (blockStayProb G Cᶜ s) * (M * r ^ t) := by
            unfold FinDist.expect
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ r * (M * r ^ t) :=
            mul_le_mul_of_nonneg_right (hstay s hs) (mul_nonneg hM0 (pow_nonneg hr0 t))
        _ = M * r ^ (t + 1) := by rw [pow_succ]; ring

omit [∀ s i, Nonempty (A s i)] in
/-- **Positive-Exit Harmonic Equilibrium on `collapseClosedSet`:**
Any nonnegative harmonic/superharmonic target `(v, xstar)` on `collapseClosedSet G C vC`
extending `vC` whose stationary profile `xstar` has uniform positive exit hazard from `Cᶜ`
(`E[blockStayProb] ≤ r < 1`) yields `(collapseClosedSet G C vC).IsUniformEquilibriumPayoff v`. -/
theorem collapseClosedSet_equilibrium_of_positiveExit [∀ s i, DecidableEq (A s i)]
    (G : Game A) (C : Finset S) (vC : {s : S // s ∈ C} → I → ℝ)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (v : S → I → ℝ) (xstar : ∀ s i, FinDist (A s i))
    (hext : ∀ s : {s : S // s ∈ C}, v s.val = vC s)
    (hv_nn : ∀ s i, 0 ≤ v s i)
    (hharm : ∀ s i,
      (FinDist.productD (xstar s)).expect
        (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) = v s i)
    (hsup : ∀ s i (b : A s i),
      let μ := FinDist.productD (Function.update (xstar s) i (FinDist.pure b))
      μ.expect (fun a => ((collapseClosedSet G C vC).transition s a).expect (fun u => v u i)) ≤
        v s i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstay : ∀ s ∉ C, (FinDist.productD (xstar s)).expect (blockStayProb G Cᶜ s) ≤ r) :
    (collapseClosedSet G C vC).IsUniformEquilibriumPayoff v := by
  let M : ℝ := ∑ s : S, ∑ i : I, |v s i|
  have hM : ∀ s i, |v s i| ≤ M := fun s i =>
    le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (v s j)) (Finset.mem_univ i))
      (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun j _ => abs_nonneg (v u j))
        (Finset.mem_univ s))
  have hM0 : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine equilibrium_of_superharmonic_delivery (collapseClosedSet G C vC) v fun ε hε => ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M / ((1 - r) * ε))
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  refine ⟨stationaryProfile xstar, N, hN1, ?_, ?_⟩
  · intro n hn s i
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans hN1 hn)
    have hdiff_eq : average ((collapseClosedSet G C vC).stream s (stationaryProfile xstar) i) n -
        v s i =
        (∑ t ∈ Finset.range n,
          ((collapseClosedSet G C vC).stage (stationaryProfile xstar) i t [] s - v s i)) /
          (n : ℝ) := by
      unfold average Game.stream
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
    rw [hdiff_eq, abs_div, abs_of_pos hn_pos]
    have hsum_le : |∑ t ∈ Finset.range n,
        ((collapseClosedSet G C vC).stage (stationaryProfile xstar) i t [] s - v s i)| ≤
        M / (1 - r) := by
      calc |∑ t ∈ Finset.range n,
            ((collapseClosedSet G C vC).stage (stationaryProfile xstar) i t [] s - v s i)|
          ≤ ∑ t ∈ Finset.range n,
              |(collapseClosedSet G C vC).stage (stationaryProfile xstar) i t [] s - v s i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range n, M * r ^ t := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hstep := collapseClosedSet_stage_sub_harmonic_le G C vC hz v xstar hext hharm
              hr0 hM hstay i t [] s
            by_cases hs : s ∈ C
            · simp only [hs, ↓reduceIte, zero_mul] at hstep
              exact le_trans hstep (mul_nonneg hM0 (pow_nonneg hr0 t))
            · simpa [hs] using hstep
        _ = M * ∑ t ∈ Finset.range n, r ^ t := by rw [Finset.mul_sum]
        _ ≤ M * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 n) hM0
        _ = M / (1 - r) := by ring
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hlt : M / ((1 - r) * ε) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast (le_trans (le_max_left N₀ 1) hn))
    have hmul : M < (n : ℝ) * ((1 - r) * ε) := (div_lt_iff₀ (mul_pos h1r hε)).mp hlt
    have hdiv : M / (1 - r) / (n : ℝ) ≤ ε := by
      rw [div_div, div_le_iff₀ (mul_pos h1r hn_pos)]
      linarith
    exact le_trans (div_le_div_of_nonneg_right hsum_le hn_pos.le) hdiv
  · intro i _ s b
    let μ := FinDist.productD (Function.update (xstar s) i (FinDist.pure b))
    refine ⟨?_, hsup s i b⟩
    by_cases hs : s ∈ C
    · have hpay : ((collapseClosedSet G C vC).stageGame s).payoff i = fun _ => vC ⟨s, hs⟩ i := by
        funext a; simp [collapseClosedSet, hs]
      have hvs : v s i = vC ⟨s, hs⟩ i := congrFun (hext ⟨s, hs⟩) i
      change μ.expect (((collapseClosedSet G C vC).stageGame s).payoff i) ≤ v s i + ε
      rw [hpay, FinDist.expect_const, hvs]
      linarith
    · have hpay : ((collapseClosedSet G C vC).stageGame s).payoff i = fun _ => 0 := by
        funext a
        rw [collapseClosedSet_stageGame_of_not_mem G C vC hs]
        exact hz s hs i a
      change μ.expect (((collapseClosedSet G C vC).stageGame s).payoff i) ≤ v s i + ε
      rw [hpay, FinDist.expect_const]
      linarith [hv_nn s i]

/-- **#5 Positive-Recursive Block Insertion via Vanishing-Discount Positive-Exit Limits:**
For any three-player (or general `n`-player) game with closed solved core `C`, zero-reward
block `Cᶜ`, and nonnegative continuation `vC ≥ 0`: if a sequence of stationary `l_n`-discounted
equilibria of `collapseClosedSet G C vC` (`l_n → 0⁺`) admits a limiting stationary profile with
uniform positive exit hazard (`E[blockStayProb] ≤ r < 1` on `Cᶜ`), then the vanishing-discount
limit automatically constructs a feasible nonnegative target `v ≥ 0` extending `vC` and proves
`∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s`. -/
theorem threePlayer_positiveRecursive_blockInsertion_of_vanishingDiscount_exit
    {A3 : S → Fin 3 → Type} [∀ s i, Fintype (A3 s i)] [∀ s i, Nonempty (A3 s i)]
    [∀ s i, DecidableEq (A3 s i)]
    (G : Game (I := Fin 3) (S := S) A3) (C : Finset S)
    (hC : IsClosedSet G C) (vC : ↥C → Fin 3 → ℝ)
    (_hcomm : ∀ s ∉ C, ∀ t ∉ C, Communicates G s t)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (hvC_nn : ∀ s i, 0 ≤ vC s i)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC)
    (l : ℕ → ℝ) (w : ℕ → S → Fin 3 → ℝ) (x : ℕ → ∀ s i, FinDist (A3 s i))
    (hl0 : ∀ n, 0 < l n) (hl1 : ∀ n, l n < 1) (hl_tend : Tendsto l atTop (𝓝 0))
    (heq : ∀ n, IsDiscountedStationaryEq (collapseClosedSet G C vC) (l n) (w n) (x n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstay_seq : ∀ n, ∀ s ∉ C, (FinDist.productD (x n s)).expect (blockStayProb G Cᶜ s) ≤ r) :
    ∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s := by
  obtain ⟨φ, v, xstar, hφ_mono, hw_tend, hx_tend⟩ :=
    vanishingDiscount_cluster_point (collapseClosedSet G C vC) l w x hl0 hl1 heq
  have hl_sub : Tendsto (fun k => l (φ k)) atTop (𝓝 0) :=
    hl_tend.comp hφ_mono.tendsto_atTop
  obtain ⟨hharm, hsup⟩ :=
    vanishingDiscount_limit_bellman (collapseClosedSet G C vC)
      (fun k => l (φ k)) (fun k => w (φ k)) (fun k => x (φ k))
      v xstar hl_sub hw_tend hx_tend (fun k => heq (φ k))
  have hext : ∀ s : {s : S // s ∈ C}, v s.val = vC s := by
    intro s
    funext i
    have hconst : (fun k => w (φ k) s.val i) = fun _ => vC s i :=
      funext fun k =>
        discountedStationaryEq_collapseClosedSet_eq_vC G C vC (hl0 (φ k)) (heq (φ k)) s i
    have ht := hw_tend s.val i
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hv_nn : ∀ s i, 0 ≤ v s i := fun s i =>
    ge_of_tendsto (hw_tend s i) (Eventually.of_forall fun k =>
      discountedStationaryEq_collapseClosedSet_nonneg G C vC hz hvC_nn
        (hl0 (φ k)) (hl1 (φ k)) (heq (φ k)) s i)
  have hstay : ∀ s ∉ C, (FinDist.productD (xstar s)).expect (blockStayProb G Cᶜ s) ≤ r := by
    intro s hs
    have hprod_tend : ∀ a,
        Tendsto (fun k => (FinDist.productD (x (φ k) s)).pmf a) atTop
          (𝓝 ((FinDist.productD (xstar s)).pmf a)) := fun a => by
      change Tendsto (fun k => ∏ j : Fin 3, (x (φ k) s j).pmf (a j)) atTop
        (𝓝 (∏ j : Fin 3, (xstar s j).pmf (a j)))
      exact tendsto_prod_finset Finset.univ _ _ fun j _ => hx_tend s j (a j)
    have hexp_tend : Tendsto
        (fun k => (FinDist.productD (x (φ k) s)).expect (blockStayProb G Cᶜ s)) atTop
        (𝓝 ((FinDist.productD (xstar s)).expect (blockStayProb G Cᶜ s))) :=
      tendsto_sum_finset Finset.univ _ _ fun a _ => (hprod_tend a).mul tendsto_const_nhds
    exact le_of_tendsto hexp_tend (Eventually.of_forall fun k => hstay_seq (φ k) s hs)
  exact exists_uniformEquilibrium_extension_of_collapsedClosedSet G C hC vC hvC
    ⟨v, collapseClosedSet_equilibrium_of_positiveExit G C vC hz v xstar hext hv_nn hharm hsup
      hr0 hr1 hstay, hext⟩

/-- If every joint action has a uniformly positive exit probability, the selected
nonnegative target is delivered by a uniform equilibrium extending the solved core. -/
theorem positiveRecursive_blockInsertion_of_uniform_exit [∀ s i, DecidableEq (A s i)]
    (G : Game A) (C : Finset S) (hC : IsClosedSet G C) (vC : ↥C → I → ℝ)
    (hz : ∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0)
    (hvC_nn : ∀ s i, 0 ≤ vC s i)
    (hvC : (restrictGame G C hC).IsUniformEquilibriumPayoff vC)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstay : ∀ s ∉ C, ∀ a, blockStayProb G Cᶜ s a ≤ r) :
    ∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s := by
  obtain ⟨v, x, hext, hv, hharm, hsup⟩ := exists_collapseClosedSet_nonneg_target G C vC hz hvC_nn
  refine exists_uniformEquilibrium_extension_of_collapsedClosedSet G C hC vC hvC
    ⟨v, collapseClosedSet_equilibrium_of_positiveExit G C vC hz v x hext hv hharm hsup
      hr0 hr1 ?_, hext⟩
  intro s hs
  exact (FinDist.expect_mono _ (hstay s hs)).trans_eq (FinDist.expect_const _ r)

end PositiveRecursiveBlockInsertion

end Uniform.Phase12

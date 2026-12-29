/-
Copyright (c) 2026 Marcos Cardozo, UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcos Cardozo, UNIFORM Contributors
-/
module

public import Mathlib.Probability.StrongLaw
public import Uniform.Phase7.PathwisePunishment

/-!
# Phase 7 Pathwise Safe-Play Monitoring, Joint Coupling, and False-Alarm Bounds

Implements Cardozo (2026) Lemma 4 and Form 2 (`SafePlay`) directly on the measure-theoretic
random-table sample space `Draws.Ω A` and public play space `Play A`:

1. **Presampled i.i.d. Crossing Risk & Strong Law (`Samples`)**:
   Defines conditional excess-payoff crossing probabilities `Samples.risk` and proves `advance`
   and `strong_law_risk` via Mathlib's `strong_law_ae` and dominated convergence.
2. **Public Sentinel & Solo-Watch Monitors (`sentinel`, `soloWatch`, `alarmRisk`, `rho`)**:
   Tracks support violations and post-warmup prefix excess live payoffs, proving `rho_limit`.
3. **Joint Coupling & First Suppressed Alarm (`Paired`, `Paired.prefix`, `Paired.transfer`)**:
   Couples full sentinel play against unmonitored repetition (compliance) and against opponent-
   suppressed `soloWatch` play (unilateral deviation) on the very same random tables, paying the
   total alarm risk `alarmRisk` only once across all finite horizons AND the pathwise `liminf` /
   `limsup` expectations.
4. **Fourth-Moment Fluctuations & Dominated Stopping (`ae_live_error`, `expected_upper_via_alarms`,
   `safe_estimates`, `safe_play`, `clear_forever`)**:
   Closes pathwise `SafePlay` and perpetual quiet-play probability `1 - ε ≤ μ.real (⋂ n, Quiet)`.

Modification Notice (Apache License 2.0, Section 4(b)):
Adapted from `Direct/{Samples,Alarm,JointRisk,SafeCore,Paired,FirstSuppression,Coupling,
Fluctuations,LivePayoffs,RowLaw,AlarmPaths,AlarmExpectation,SafePlay,Quiet}.lean` in Marcos
Cardozo's `mhcardozo/absorbing-games-lean` (commit `a24927e68daff38252fcc16ad356d080651eff94`,
Apache-2.0), modified by UNIFORM Contributors for Lean 4.36.0 (`module`, `autoImplicit = false`),
Mathlib v4.36.0, and integration with `Uniform.MathEconLib991.Game` and `Uniform.Cardozo`.
See `NOTICE`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false

@[expose] public section

namespace Uniform.Phase7

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal
open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

/-! ## 1. Presampled i.i.d. Crossing Risk and Strong Law (`Samples`) -/

namespace Samples

/-- Infinite sequence of discrete tickets over a finite outcome type `T`. -/
abbrev Ω (T : Type) := ℕ → Ticket T

/-- Product i.i.d. probability measure on `Samples.Ω T`. -/
noncomputable def law {T : Type} [Fintype T] (p : FinDist T) : Measure (Ω T) :=
  Measure.infinitePi fun _ : ℕ => finDistMeasure p

instance instIsProbLaw {T : Type} [Fintype T] (p : FinDist T) :
    IsProbabilityMeasure (law p) := by
  unfold law; infer_instance

/-- One-step tail shift of `Samples.Ω T`. -/
def tail {T : Type} (ω : Ω T) : Ω T :=
  fun n => ω (n + 1)

theorem split_draw {T : Type} [Fintype T] (p : FinDist T) :
    (law p).map (fun ω => (ω 0, tail ω)) = (finDistMeasure p).prod (law p) := by
  have hi : iIndepFun (fun n (ω : Ω T) => ω n) (law p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => finDistMeasure p)
      (X := fun _ x => x) (fun _ => measurable_id)
  have sep : Disjoint ({0} : Set ℕ) {n | 0 < n} := by
    rw [Set.disjoint_singleton_left]; exact lt_irrefl (0 : ℕ)
  have h := hi.indepFun_set _ _ sep (fun n => measurable_pi_apply n)
  let g := fun y : {n : ℕ | 0 < n} → Ticket T => fun n : ℕ => y ⟨n + 1, Nat.succ_pos _⟩
  have hg : Measurable g := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hi' : IndepFun (fun ω : Ω T => ω 0) tail (law p) :=
    h.comp (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ))) hg
  have ht : Measurable (tail (T := T)) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [hi'.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable ht.aemeasurable]
  have h₁ : (law p).map tail = law p :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => finDistMeasure p)
      (f := Nat.succ) Nat.succ_injective
  rw [h₁, law, Measure.infinitePi_map_eval]

/-- Evaluate `f : T → ℝ` on the `n`-th presampled ticket. -/
def draw {T : Type} (f : T → ℝ) (n : ℕ) (ω : Ω T) : ℝ :=
  f (ω n).val

theorem meas {T : Type} (f : T → ℝ) (n : ℕ) : Measurable (draw f n) :=
  (show Measurable (fun t : Ticket T => f t.val) from fun _ _ => trivial).comp
    (measurable_pi_apply n)

/-- Indicator that some future prefix `t + m ≥ N` crosses slope `α` starting from `(t, s)`. -/
noncomputable def hit {T : Type} (f : T → ℝ) (α : ℝ) (N t : ℕ) (s : ℝ) (ω : Ω T) : ℝ :=
  if ∃ m : ℕ, N ≤ t + m ∧ α * ((t : ℝ) + (m : ℝ)) < s + ∑ k ∈ Finset.range m, draw f k ω
  then 1 else 0

theorem bounded {T : Type} (f : T → ℝ) (α : ℝ) (N t : ℕ) (s : ℝ) (ω : Ω T) :
    |hit f α N t s ω| ≤ 1 := by
  unfold hit; split_ifs <;> simp

theorem measurable_hit {T : Type} (f : T → ℝ) (α : ℝ) (N t : ℕ) (s : ℝ) :
    Measurable (hit f α N t s) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun m => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (measurable_const.add
      (Finset.measurable_fun_sum (Finset.range m) fun i _ => meas f i)))

/-- Conditional probability of ever crossing threshold `α` from `(t, s)` at or after `N`. -/
noncomputable def risk {T : Type} [Fintype T] (p : FinDist T) (f : T → ℝ)
    (α : ℝ) (N t : ℕ) (s : ℝ) : ℝ :=
  ∫ ω, hit f α N t s ω ∂law p

theorem nonneg {T : Type} [Fintype T] (p : FinDist T) (f : T → ℝ)
    (α : ℝ) (N t : ℕ) (s : ℝ) :
    0 ≤ risk p f α N t s :=
  integral_nonneg fun ω => by unfold hit; split_ifs <;> simp

theorem at_most_one {T : Type} [Fintype T] (p : FinDist T) (f : T → ℝ)
    (α : ℝ) (N t : ℕ) (s : ℝ) :
    risk p f α N t s ≤ 1 := by
  have h := Integrable.of_bound (measurable_hit f α N t s).aestronglyMeasurable
    (μ := law p) 1 (Eventually.of_forall fun ω =>
      (Real.norm_eq_abs _).trans_le (bounded f α N t s ω))
  simpa [risk] using integral_mono h (integrable_const (1 : ℝ))
    fun ω => (abs_le.mp (bounded f α N t s ω)).2

theorem crossed {T : Type} [Fintype T] (p : FinDist T) (f : T → ℝ)
    (α : ℝ) (N t : ℕ) (s : ℝ) (hn : N ≤ t) (hs : α * (t : ℝ) < s) :
    1 ≤ risk p f α N t s := by
  have he : hit f α N t s = fun _ => 1 := by
    funext ω
    exact ite_eq_left ⟨0, by simpa, by simpa using hs⟩
  simp [risk, he]

theorem advance {T : Type} [Fintype T] (p : FinDist T) (f : T → ℝ)
    (α : ℝ) (N t : ℕ) (s : ℝ) :
    p.expect (fun d => risk p f α N (t + 1) (s + f d)) ≤ risk p f α N t s := by
  let F := fun v : Ticket T × Ω T => hit f α N (t + 1) (s + f v.1.val) v.2
  have mf : Measurable F := measurable_from_prod_countable_right fun a =>
    measurable_hit f α N (t + 1) (s + f a.val)
  have hm : Measurable (fun ω : Ω T => (ω 0, tail ω)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hg : Integrable F ((finDistMeasure p).prod (law p)) :=
    Integrable.of_bound mf.aestronglyMeasurable 1
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact bounded _ _ _ _ _ _)
  have hid : (∫ ω, F (ω 0, tail ω) ∂law p) =
      p.expect (fun d => risk p f α N (t + 1) (s + f d)) := by
    rw [← integral_map hm.aemeasurable mf.aestronglyMeasurable, split_draw,
      integral_prod _ hg, integral_finDistMeasure]
    rfl
  rw [← hid]
  refine integral_mono
    (Integrable.of_bound (mf.comp hm).aestronglyMeasurable 1
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact bounded _ _ _ _ _ _))
    (Integrable.of_bound (measurable_hit _ _ _ _ _).aestronglyMeasurable 1
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact bounded _ _ _ _ _ _))
    fun ω => ?_
  simp only [F, hit]
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨m, hm', hs⟩ := h1
    refine (h2 ⟨m + 1, by omega, ?_⟩).elim
    rw [Finset.sum_range_succ', Nat.cast_add, Nat.cast_one]
    simp only [tail, draw, Nat.cast_add, Nat.cast_one] at hs ⊢
    linarith only [hs]
  · norm_num
  · exact le_rfl

theorem strong_law_risk {T : Type} [Fintype T] (p : FinDist T) (f : T → ℝ) (α : ℝ)
    (h0 : p.expect f = 0) (bd : ∀ d, |f d| ≤ 1) (pa : 0 < α) :
    Tendsto (fun n => risk p f α n 0 0) atTop (𝓝 0) := by
  let g := fun d : Ticket T => f d.val
  have mg : Measurable g := fun _ _ => trivial
  have heq (n : ℕ) : (law p).map (draw f n) = (finDistMeasure p).map g := by
    change (law p).map (g ∘ (fun ω : Ω T => ω n)) = _
    rw [← Measure.map_map mg (measurable_pi_apply n), law, Measure.infinitePi_map_eval]
  have he : (∫ ω, draw f 0 ω ∂law p) = 0 := by
    change (∫ ω : Ω T, g (ω 0) ∂law p) = _
    rw [← integral_map (measurable_pi_apply 0).aemeasurable mg.aestronglyMeasurable,
      law, Measure.infinitePi_map_eval, integral_finDistMeasure]
    exact h0
  have hind : iIndepFun (draw f) (law p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => finDistMeasure p) (X := fun _ => g) (fun _ => mg)
  have hint : Integrable (draw f 0) (law p) :=
    Integrable.of_bound (meas f 0).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact bd _)
  have hll := strong_law_ae (draw f) hint (fun _ _ hij => hind.indepFun hij)
    (fun n => ⟨(meas f n).aemeasurable, (meas f 0).aemeasurable, (heq n).trans (heq 0).symm⟩)
  rw [he] at hll
  have hl : ∀ᵐ ω ∂law p, Tendsto (fun n => hit f α n 0 0 ω) atTop (𝓝 0) := by
    filter_upwards [hll] with ω hω
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((hω.eventually (gt_mem_nhds pa)).and (eventually_gt_atTop 0))
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop K] with n hn
    apply ite_eq_right
    rintro ⟨m, hm', htest⟩
    obtain ⟨hb, pm⟩ := hK m (hn.trans (by simpa using hm'))
    rw [smul_eq_mul, inv_mul_lt_iff₀ (Nat.cast_pos.mpr pm)] at hb
    simp only [Nat.cast_zero, zero_add] at htest
    exact htest.not_ge (by rw [mul_comm] at hb; exact hb.le)
  simpa [risk] using tendsto_integral_of_dominated_convergence (μ := law p)
    (F := fun n => hit f α n 0 0) (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (fun _ => (measurable_hit _ _ _ _ _).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact bounded _ _ _ _ _ _)
    hl

end Samples

/-! ## 2. Safe-Play Alarm Clock, Sentinel Monitor, and Joint Risk (`AbsGame`) -/

namespace AbsGame

section SafeMonitoring

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
variable (G : AbsGame A)

/-- Monitoring clock `(t, S)` of elapsed live rounds and cumulative conditional excess payoffs. -/
abbrev Clock (I : Type) := ℕ × (I → ℝ)

/-- Initial clock `(0, 0)` at the start of play. -/
def fresh : Clock I := (0, 0)

/-- Player `j`'s conditional live excess payoff when playing pure action `d` against `x`. -/
noncomputable def excessAt (x : ProductLaw A) (j : I) (d : A j) : ℝ :=
  G.live (soloMove x j d) j - G.live x j

/-- Advance the monitoring clock by one live round with realized action profile `a`. -/
noncomputable def tick (x : ProductLaw A) (s : Clock I) (a : Action A) : Clock I :=
  (s.1 + 1, fun j => s.2 j + G.excessAt x j (a j))

theorem excess_mean (x : ProductLaw A) (j : I) :
    (x j).expect (G.excessAt x j) = 0 := by
  unfold excessAt
  have hfn : (fun d => G.live (soloMove x j d) j - G.live x j) =
      fun d => G.live (soloMove x j d) j + (-G.live x j) := by funext d; ring
  rw [hfn, FinDist.expect_add, FinDist.expect_const]
  have hcond := productMean_cond x j (fun a => G.g a j)
  unfold live
  linarith

theorem excess_bound (x : ProductLaw A) (norm : G.Normalized) (j : I) (d : A j) :
    |G.excessAt x j d| ≤ 1 :=
  (abs_sub _ _).trans ((add_le_add (G.live_bound _ _ norm) (G.live_bound _ _ norm)).trans
    (by norm_num))

/-- Player `j` triggers an alarm if `a j` lies outside `supp(x j)` or if at date `s.1 + 1 ≥ N`
the updated cumulative excess exceeds `α * (s.1 + 1)`. -/
def alert (x : ProductLaw A) (α : ℝ) (N : ℕ) (s : Clock I) (a : Action A) (j : I) : Prop :=
  (x j).pmf (a j) = 0 ∨ (N ≤ s.1 + 1 ∧ α * ((s.1 : ℝ) + 1) < (G.tick x s a).2 j)

/-- Conditional crossing probability for player `j`'s presampled sequence from clock `s`. -/
noncomputable def danger (x : ProductLaw A) (α : ℝ) (N : ℕ) (s : Clock I) (j : I) : ℝ :=
  Samples.risk (x j) (G.excessAt x j) α N s.1 (s.2 j)

/-- Sum of individual crossing risks over player subset `J`. -/
noncomputable def riskSum (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (J : Finset I) (s : Clock I) : ℝ :=
  ∑ j ∈ J, G.danger x α N s j

theorem risk_nn (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I) (s : Clock I) :
    0 ≤ G.riskSum x α N J s :=
  Finset.sum_nonneg fun _ _ => Samples.nonneg _ _ _ _ _ _

theorem risk_alert (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I) (s : Clock I)
    {y : ProductLaw A} (same : ∀ j ∈ J, y j = x j) {a : Action A}
    (ha : 0 < (FinDist.productD y).pmf a) {j : I} (hj : j ∈ J)
    (h : G.alert x α N s a j) :
    1 ≤ G.riskSum x α N J (G.tick x s a) := by
  rcases h with houtside | ⟨hn, htest⟩
  · have hp := (productD_pos_iff y a).mp ha j
    rw [same j hj, houtside] at hp
    exact (lt_irrefl 0 hp).elim
  · refine le_trans ?_ (Finset.single_le_sum (f := G.danger x α N (G.tick x s a))
      (fun _ _ => Samples.nonneg _ _ _ _ _ _) hj)
    apply Samples.crossed _ _ _ _ _ _ hn
    simpa only [tick, Nat.cast_succ] using htest

theorem risk_start (x : ProductLaw A) (α : ℝ) (norm : G.Normalized) (pa : 0 < α) :
    Tendsto (fun n => G.riskSum x α n Finset.univ fresh) atTop (𝓝 0) := by
  have h (j : I) : Tendsto (fun n => G.danger x α n fresh j) atTop (𝓝 0) :=
    Samples.strong_law_risk (x j) _ α (G.excess_mean x j) (G.excess_bound x norm j) pa
  simpa only [riskSum, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun j _ => h j

/-- Exact independent joint probability `1 - ∏_{j ∈ J} (1 - danger j)` that at least one player
in `J` ever crosses the alarm threshold from clock `s`. -/
noncomputable def alarmRisk (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (J : Finset I) (s : Clock I) : ℝ :=
  1 - ∏ j ∈ J, (1 - G.danger x α N s j)

private theorem compare_products (J : Finset I) (f g : I → ℝ)
    (pf : ∀ j ∈ J, 0 ≤ f j) (h : ∀ j ∈ J, f j ≤ g j) :
    ∏ j ∈ J, f j ≤ ∏ j ∈ J, g j := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have ps : ∀ i ∈ J, 0 ≤ f i := fun _ hi => pf _ (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (h j (Finset.mem_insert_self _ _))
      (ih ps fun _ hi => h _ (Finset.mem_insert_of_mem hi)) (Finset.prod_nonneg ps)
      ((pf j (Finset.mem_insert_self _ _)).trans (h j (Finset.mem_insert_self _ _)))

theorem alarm_nn (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I) (s : Clock I) :
    0 ≤ G.alarmRisk x α N J s :=
  sub_nonneg.mpr <| by
    simpa only [Finset.prod_const_one] using compare_products J
      (fun j => 1 - G.danger x α N s j) (fun _ => 1)
      (fun _ _ => sub_nonneg.mpr (Samples.at_most_one _ _ _ _ _ _))
      (fun _ _ => sub_le_self _ (Samples.nonneg _ _ _ _ _ _))

theorem alarm_union (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I) (s : Clock I) :
    G.alarmRisk x α N J s ≤ G.riskSum x α N J s := by
  induction J using Finset.induction_on with
  | empty => simp [alarmRisk, riskSum]
  | insert j J hj ih =>
    have hc := mul_nonneg (Samples.nonneg (x j) (G.excessAt x j) α N s.1 (s.2 j))
      (G.alarm_nn x α N J s)
    unfold alarmRisk riskSum at *
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    dsimp only [danger] at *
    linarith only [ih, hc]

theorem alarm_erase (x : ProductLaw A) (α : ℝ) (N : ℕ) (i : I) (s : Clock I) :
    G.alarmRisk x α N (Finset.univ.erase i) s ≤ G.alarmRisk x α N Finset.univ s := by
  unfold alarmRisk
  rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 - G.danger x α N s j)
    (Finset.mem_univ i)]
  exact sub_le_sub_left (mul_le_of_le_one_left
    (Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (Samples.at_most_one _ _ _ _ _ _))
    (sub_le_self _ (Samples.nonneg _ _ _ _ _ _))) 1

theorem alarm_advance (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I) (s : Clock I)
    {y : ProductLaw A} (same : ∀ j ∈ J, y j = x j) :
    productMean y (fun a => G.alarmRisk x α N J (G.tick x s a)) ≤ G.alarmRisk x α N J s := by
  let f := fun j d => 1 - Samples.risk (x j) (G.excessAt x j) α N (s.1 + 1)
    (s.2 j + G.excessAt x j d)
  change productMean y (fun a => 1 - ∏ j ∈ J, f j (a j)) ≤ _
  rw [productMean_sub, productMean_const, factor_draw y J f]
  apply sub_le_sub_left
  refine compare_products J _ _
    (fun _ _ => sub_nonneg.mpr (Samples.at_most_one _ _ _ _ _ _)) fun j hj => ?_
  rw [same j hj]
  unfold f
  have hfn : (fun d => 1 - Samples.risk (x j) (G.excessAt x j) α N (s.1 + 1)
      (s.2 j + G.excessAt x j d)) =
      fun d => 1 + (-1) * Samples.risk (x j) (G.excessAt x j) α N (s.1 + 1)
        (s.2 j + G.excessAt x j d) := by funext d; ring
  rw [hfn, FinDist.expect_add, FinDist.expect_const, FinDist.expect_mul_const]
  have hadv := Samples.advance (x j) (G.excessAt x j) α N s.1 (s.2 j)
  unfold danger
  linarith

theorem alarm_alert (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I) (s : Clock I)
    {y : ProductLaw A} (same : ∀ j ∈ J, y j = x j) {a : Action A}
    (ha : 0 < (FinDist.productD y).pmf a) {j : I} (hj : j ∈ J)
    (h : G.alert x α N s a j) :
    1 ≤ G.alarmRisk x α N J (G.tick x s a) := by
  have he := G.risk_alert x α N {j} s (y := y) (by simpa using same j hj)
    ha (Finset.mem_singleton_self j) h
  rw [riskSum, Finset.sum_singleton] at he
  have heq : 1 - G.danger x α N (G.tick x s a) j = 0 :=
    sub_eq_zero.mpr (le_antisymm he (Samples.at_most_one _ _ _ _ _ _))
  rw [alarmRisk, Finset.prod_eq_zero hj heq, sub_zero]

/-- Initial joint false-alarm probability `rho x α N = alarmRisk x α N univ fresh`. -/
noncomputable def rho (x : ProductLaw A) (α : ℝ) (N : ℕ) : ℝ :=
  G.alarmRisk x α N Finset.univ fresh

theorem rho_limit (x : ProductLaw A) (α : ℝ) (norm : G.Normalized) (pa : 0 < α) :
    Tendsto (fun n => G.rho x α n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (G.risk_start x α norm pa)
    (fun n => G.alarm_nn x α n Finset.univ fresh)
    (fun n => G.alarm_union x α n Finset.univ fresh)

/-- Canonical tie-breaking selector for simultaneous alarms via `Fintype.equivFin I`. -/
noncomputable def firstFlag (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (s : Clock I) (a : Action A) (h : ∃ j, G.alert x α N s a j) : I :=
  let S := Finset.univ.filter (G.alert x α N s a)
  (S.exists_min_image (Fintype.equivFin I) (by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)).choose

theorem firstFlag_alert (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (s : Clock I) (a : Action A) (h : ∃ j, G.alert x α N s a j) :
    G.alert x α N s a (G.firstFlag x α N s a h) := by
  let S := Finset.univ.filter (G.alert x α N s a)
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  exact (Finset.mem_filter.mp (S.exists_min_image (Fintype.equivFin I) hne).choose_spec.1).2

/-- Full safe-play sentinel monitor prescribing `x` until any player triggers `alert`. -/
noncomputable def sentinel (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (U : I → AbsProfile A) : Monitor A (Clock I) where
  prescribe _ := x
  advance s a :=
    if h : ∃ j, G.alert x α N s a j then .inr (U (G.firstFlag x α N s a h))
    else .inl (G.tick x s a)

theorem sentinel_more (x : ProductLaw A) (α : ℝ) (N : ℕ) (U : I → AbsProfile A)
    (s : Clock I) (a : Action A) (h : ¬ ∃ j, G.alert x α N s a j) :
    absAfter ((G.sentinel x α N U).use s) a = (G.sentinel x α N U).use (G.tick x s a) :=
  Monitor.more _ (by simp [sentinel, h])

theorem sentinel_stop (x : ProductLaw A) (α : ℝ) (N : ℕ) (U : I → AbsProfile A)
    (s : Clock I) (a : Action A) (h : ∃ j, G.alert x α N s a j) :
    absAfter ((G.sentinel x α N U).use s) a = U (G.firstFlag x α N s a h) :=
  Monitor.stop _ (by simp [sentinel, h])

/-- Comparison monitor `soloWatch` in which only player `i`'s alarms can trigger punishment. -/
noncomputable def soloWatch (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (U : I → AbsProfile A) (i : I) : Monitor A (Clock I) where
  prescribe _ := x
  advance s a :=
    if G.alert x α N s a i then .inr (U i) else .inl (G.tick x s a)

theorem solo_more (x : ProductLaw A) (α : ℝ) (N : ℕ) (U : I → AbsProfile A) (i : I)
    (s : Clock I) (a : Action A) (h : ¬ G.alert x α N s a i) :
    absAfter ((G.soloWatch x α N U i).use s) a =
      (G.soloWatch x α N U i).use (G.tick x s a) :=
  Monitor.more _ (by simp [soloWatch, h])

theorem solo_stop (x : ProductLaw A) (α : ℝ) (N : ℕ) (U : I → AbsProfile A) (i : I)
    (s : Clock I) (a : Action A) (h : G.alert x α N s a i) :
    absAfter ((G.soloWatch x α N U i).use s) a = U i :=
  Monitor.stop _ (by simp [soloWatch, h])

/-- Clock invariant for an unflagged player `i`. -/
def cleanAt (α : ℝ) (N : ℕ) (s : Clock I) (i : I) : Prop :=
  s.2 i ≤ (s.1 : ℝ) ∧ (N ≤ s.1 → s.2 i ≤ α * (s.1 : ℝ))

theorem unflagged_start (α : ℝ) (N : ℕ) (i : I) :
    cleanAt α N (fresh (I := I)) i := by
  simp [cleanAt, fresh]

theorem pass_own {x : ProductLaw A} {α : ℝ} {N : ℕ} (norm : G.Normalized)
    {s : Clock I} {a : Action A} {i : I}
    (clean : cleanAt α N s i) (h : ¬ G.alert x α N s a i) :
    cleanAt α N (G.tick x s a) i := by
  constructor
  · simp only [tick, Nat.cast_succ]
    exact add_le_add clean.1 (abs_le.mp (G.excess_bound x norm i _)).2
  · intro hn
    rw [show (G.tick x s a).1 = s.1 + 1 from rfl, Nat.cast_succ]
    exact le_of_not_gt fun ht => h (Or.inr ⟨hn, ht⟩)

/-- Remaining excess allowance `N - (S_i - α t)` before player `i` triggers `alert`. -/
def allowance (α : ℝ) (N : ℕ) (i : I) (s : Clock I) : ℝ :=
  (N : ℝ) - (s.2 i - α * (s.1 : ℝ))

theorem allowance_one {α : ℝ} {N : ℕ} (pa : 0 < α) (pn : 0 < N)
    (s : Clock I) (i : I) (clean : cleanAt α N s i) :
    1 ≤ allowance α N i s := by
  unfold allowance
  rcases le_or_gt N s.1 with hle | hlt
  · have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from pn)
    linarith only [clean.2 hle, hn]
  · have hn : (s.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show s.1 + 1 ≤ N from hlt)
    linarith only [clean.1, hn, mul_nonneg pa.le (Nat.cast_nonneg s.1)]

theorem allowance_tick (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (s : Clock I) (a : Action A) (i : I) :
    allowance α N i (G.tick x s a) =
      allowance α N i s - G.excessAt x i (a i) + α := by
  simp only [allowance, tick, Nat.cast_succ]
  ring

/-- Player `i`'s unilateral pure deviations from `x` have nonpositive absorbing score at `w`. -/
def Below (x : ProductLaw A) (i : I) (w : ℝ) : Prop :=
  ∀ d : A i, G.score (soloMove x i d) i w ≤ 0

theorem below_mono (x : ProductLaw A) (i : I) {v w : ℝ}
    (hb : G.Below x i v) (hvw : v ≤ w) :
    G.Below x i w := by
  intro d
  have hd := hb d
  rw [G.score_eq] at hd ⊢
  nlinarith [G.q_nonneg (soloMove x i d)]

/-- Safe-product hypothesis used by Lemma 4 (`q(x) = 0`, own-receipt cap, and `ℓ_i ≤ g_i(x)`). -/
def SafeForPlay (x : ProductLaw A) (ℓ : I → ℝ) : Prop :=
  G.q x = 0 ∧ ∀ i : I, G.Below x i (ℓ i) ∧ ℓ i ≤ G.live x i

theorem alarm_below {x : ProductLaw A} {α : ℝ} {N : ℕ} {i : I}
    (s : Clock I) (U : I → AbsProfile A) {τ : AbsProfile A}
    (dev : AbsDeviation ((G.soloWatch x α N U i).use s) τ i)
    {w : ℝ} (below : G.Below x i w) :
    G.score (absRow τ) i w ≤ 0 := by
  unfold score
  rw [productMean_cond (absRow τ) i]
  refine (absRow τ i).expect_le_const fun d => ?_
  rw [soloMove_absDeviation dev d, Monitor.start]
  exact below d

theorem alarm_shock {x : ProductLaw A} {α : ℝ} {N : ℕ} {i : I}
    (s : Clock I) (U : I → AbsProfile A) {τ : AbsProfile A}
    (dev : AbsDeviation ((G.soloWatch x α N U i).use s) τ i) :
    0 ≤ productMean (absRow τ) (fun a => G.live (soloMove x i (a i)) i - G.g a i) := by
  rw [productMean_sub, on_player (absRow τ) i (fun d => G.live (soloMove x i d) i),
    productMean_cond (absRow τ) i]
  apply sub_nonneg.mpr
  refine FinDist.expect_mono _ fun d => ?_
  rw [soloMove_absDeviation dev d, Monitor.start]
  exact le_rfl

theorem solo_step {x : ProductLaw A} {α : ℝ} {N : ℕ} {i : I}
    (s : Clock I) (U : I → AbsProfile A) {τ : AbsProfile A}
    (dev : AbsDeviation ((G.soloWatch x α N U i).use s) τ i)
    {w : ℝ} (below : G.Below x i w) :
    -w ≤ G.combine τ i (-1) (fun _ => -w) := by
  have he : G.combine τ i (-1) (fun _ => -w) =
      productMean (absRow τ) (fun a => -w - G.p a * (G.r a i - w)) := by
    unfold combine
    refine productMean_congr_support (absRow τ) fun a _ => by ring
  rw [he, productMean_sub, productMean_const]
  have h := G.alarm_below s U dev below
  unfold score at h
  linarith only [h]

/-! ## 3. Joint Random-Table Coupling and First Suppressed Alarm (`Paired`) -/

/-- Stationary unmonitored repetition of `x : ProductLaw A`. -/
noncomputable def repeated (x : ProductLaw A) : AbsProfile A :=
  fun j _ => x j

/-- Coupled pair of profiles `(σ, τ)`: either compliance (`sentinel` vs. `repeated`, suppressing
all `J = univ` alarms) or unilateral deviation by `i` (`sentinel` vs. `soloWatch i`, suppressing
opponents' alarms `J = univ.erase i`). -/
def Paired (x : ProductLaw A) (α : ℝ) (N : ℕ) (U : I → AbsProfile A)
    (J : Finset I) (s : Clock I) (σ τ : AbsProfile A) : Prop :=
  (J = Finset.univ ∧ σ = (G.sentinel x α N U).use s ∧ τ = repeated x) ∨
  ∃ i : I, J = Finset.univ.erase i ∧
    AbsDeviation ((G.sentinel x α N U).use s) σ i ∧
    AbsDeviation ((G.soloWatch x α N U i).use s) τ i ∧
    σ i = τ i

/-- Coupled pair of infinite public plays read from the same random-table stream `ω`. -/
noncomputable def pairedPlay (σ τ : AbsProfile A) (ω : Draws.Ω A) : Play A × Play A :=
  (G.record σ ω, G.record τ ω)

/-- Joint probability measure on `Play A × Play A` pushing forward `Draws.probability A`. -/
noncomputable def jointPlay (σ τ : AbsProfile A) : Measure (Play A × Play A) :=
  (Draws.probability A).map (G.pairedPlay σ τ)

theorem joint_marginals (σ τ : AbsProfile A) :
    Law G.p (readPlan σ) ((G.jointPlay σ τ).map Prod.fst) ∧
    Law G.p (readPlan τ) ((G.jointPlay σ τ).map Prod.snd) := by
  have hm : Measurable (G.pairedPlay σ τ) :=
    (G.record_measurable σ).prodMk (G.record_measurable τ)
  rw [jointPlay, Measure.map_map measurable_fst hm, Measure.map_map measurable_snd hm]
  constructor
  · have h := G.law (readPlan σ)
    rwa [distribution, internal_read] at h
  · have h := G.law (readPlan τ)
    rwa [distribution, internal_read] at h

theorem Paired.rows {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ} {U : I → AbsProfile A}
    {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) :
    absRow σ = absRow τ ∧ ∀ j ∈ J, absRow σ j = x j := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, rfl, d, e, hsame⟩
  · have hstart : absRow ((G.sentinel x α N U).use s) = x := Monitor.start _ _
    exact ⟨hstart, fun j _ => congrFun hstart j⟩
  · have ha : absRow ((G.sentinel x α N U).use s) = x := Monitor.start _ _
    have hb : absRow ((G.soloWatch x α N U i).use s) = x := Monitor.start _ _
    have hleft (j : I) (hne : j ≠ i) : absRow σ j = x j := by
      rw [← ha]; unfold absRow; rw [d j hne]
    refine ⟨?_, fun j hj => hleft j (Finset.mem_erase.mp hj).1⟩
    funext j
    by_cases hne : j = i
    · subst hne; unfold absRow; rw [hsame]
    · rw [hleft j hne, ← hb]; unfold absRow; rw [e j hne]

theorem Paired.common_draw {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ}
    {U : I → AbsProfile A} {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) (ω : Draws.Ω A) :
    G.draw σ ω = G.draw τ ω := by
  have he : G.stepDist σ = G.stepDist τ := by
    unfold stepDist
    congr 1
    funext y
    rw [h.rows.1]
  rw [draw, draw, he]

theorem Paired.more {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ} {U : I → AbsProfile A}
    {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) {a : Action A}
    (no : ¬ ∃ j, G.alert x α N s a j) :
    G.Paired x α N U J (G.tick x s a) (absAfter σ a) (absAfter τ a) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, rfl, d, e, hsame⟩
  · exact Or.inl ⟨rfl, G.sentinel_more x α N U s a no, rfl⟩
  · have hl := absDeviation_after d a
    have hr := absDeviation_after e a
    rw [G.sentinel_more x α N U s a no] at hl
    rw [G.solo_more x α N U i s a (fun hi => no ⟨i, hi⟩)] at hr
    refine Or.inr ⟨i, rfl, hl, hr, ?_⟩
    unfold absAfter
    rw [hsame]

theorem Paired.stop {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ} {U : I → AbsProfile A}
    {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) {a : Action A}
    (flag : ∃ j, G.alert x α N s a j) (ok : ¬ ∃ j ∈ J, G.alert x α N s a j) :
    absAfter σ a = absAfter τ a := by
  rcases h with ⟨rfl, _, _⟩ | ⟨i, rfl, d, e, hsame⟩
  · obtain ⟨j, hj⟩ := flag
    exact (ok ⟨j, Finset.mem_univ j, hj⟩).elim
  · have hfa := G.firstFlag_alert x α N s a flag
    have heq : G.firstFlag x α N s a flag = i := by
      by_contra hne
      exact ok ⟨_, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hfa⟩
    rw [heq] at hfa
    have hl := absDeviation_after d a
    have hr := absDeviation_after e a
    rw [G.sentinel_stop x α N U s a flag, heq] at hl
    rw [G.solo_stop x α N U i s a hfa] at hr
    funext j
    by_cases hne : j = i
    · subst hne; unfold absAfter; rw [hsame]
    · rw [hl j hne, hr j hne]

/-- Indicator that a suppressed alarm in `J` occurs strictly before any unsuppressed alarm,
absorption, or horizon `n`. -/
noncomputable def splitBy (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I) :
    ℕ → Clock I → AbsProfile A → Draws.Ω A → ℝ
  | 0, _, _, _ => 0
  | n + 1, s, σ, ω =>
    let d := G.draw σ ω
    if ∃ j ∈ J, G.alert x α N s d.1 j then 1
    else if (∃ j, G.alert x α N s d.1 j) ∨ d.2 ≠ none then 0
    else splitBy x α N J n (G.tick x s d.1) (absAfter σ d.1) (Draws.shift ω)

private noncomputable def splitStep (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I)
    (n : ℕ) (s : Clock I) (σ : AbsProfile A)
    (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) : ℝ :=
  if ∃ j ∈ J, G.alert x α N s a j then 1
  else if (∃ j, G.alert x α N s a j) ∨ t ≠ none then 0
  else G.splitBy x α N J n (G.tick x s a) (absAfter σ a) ω

theorem split_meas (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I)
    (n : ℕ) (s : Clock I) (σ : AbsProfile A) :
    Measurable (G.splitBy x α N J n s σ) := by
  induction n generalizing s σ with
  | zero => simp only [splitBy]; exact measurable_const
  | succ n ih =>
    refine G.draw_measurable σ (G.splitStep x α N J n s σ) fun a t => ?_
    unfold splitStep
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact ih _ _

theorem split_binary (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I)
    (n : ℕ) (s : Clock I) (σ : AbsProfile A) (ω : Draws.Ω A) :
    G.splitBy x α N J n s σ ω = 0 ∨ G.splitBy x α N J n s σ ω = 1 := by
  induction n generalizing s σ ω with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [splitBy]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact ih _ _ _

theorem split_bd (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I)
    (n : ℕ) (s : Clock I) (σ : AbsProfile A) (ω : Draws.Ω A) :
    |G.splitBy x α N J n s σ ω| ≤ 1 := by
  rcases G.split_binary x α N J n s σ ω with h | h <;> simp [h]

theorem split_mono (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I)
    (s : Clock I) (σ : AbsProfile A) (ω : Draws.Ω A) :
    Monotone (fun n => G.splitBy x α N J n s σ ω) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing s σ ω with
  | zero =>
    rcases G.split_binary x α N J 1 s σ ω with h | h
    · rw [h, splitBy]
    · rw [h, splitBy]; norm_num
  | succ n ih =>
    rw [splitBy, splitBy]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact ih _ _ _

/-- **Public-Record Prefix Equality (`Paired.prefix`):**
On every draw `ω` where no suppressed alarm in `J` has occurred during the first `n` steps, the
two coupled public records agree identically at date `n` (including on any alarm date itself). -/
theorem Paired.prefix {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ} {U : I → AbsProfile A}
    {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) (ω : Draws.Ω A) (n : ℕ)
    (clear : G.splitBy x α N J n s σ ω = 0) :
    (G.pairedPlay σ τ ω).1 n = (G.pairedPlay σ τ ω).2 n := by
  induction n generalizing s σ τ ω with
  | zero =>
    simp only [pairedPlay, record, h.common_draw ω]
  | succ n ih =>
    let a := (G.draw σ ω).1
    rw [splitBy] at clear
    have hno : ¬ ∃ j ∈ J, G.alert x α N s a j := by
      intro ha
      rw [ite_eq_left ha] at clear
      exact one_ne_zero clear
    simp only [pairedPlay, record, ← h.common_draw ω]
    cases ht : (G.draw σ ω).2 with
    | some _ => rfl
    | none =>
      by_cases hf : ∃ j, G.alert x α N s a j
      · exact congrArg (fun ρ => G.record ρ (Draws.shift ω) n) (h.stop hf hno)
      · have hkeep : ¬ ((∃ j, G.alert x α N s a j) ∨ (G.draw σ ω).2 ≠ none) :=
          not_or.mpr ⟨hf, not_not.mpr ht⟩
        rw [ite_eq_right hno, ite_eq_right hkeep] at clear
        exact ih (h.more hf) (Draws.shift ω) clear

theorem Paired.split_cost {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ}
    {U : I → AbsProfile A} {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) (n : ℕ) :
    (∫ ω, G.splitBy x α N J n s σ ω ∂Draws.probability A) ≤ G.alarmRisk x α N J s := by
  induction n generalizing s σ τ with
  | zero => simpa only [splitBy, integral_zero] using G.alarm_nn x α N J s
  | succ n ih =>
    let f := G.splitStep x α N J n s σ
    have hm (a : Action A) (t : Draws.AbsState A) : Measurable (f a t) := by
      unfold f splitStep
      split_ifs
      · exact measurable_const
      · exact measurable_const
      · exact G.split_meas x α N J n _ _
    have hbd (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) : |f a t ω| ≤ 1 := by
      unfold f splitStep
      split_ifs
      · simp
      · simp
      · exact G.split_bd x α N J n _ _ ω
    refine (G.draw_integral σ f hm hbd).le.trans ?_
    refine le_trans ?_ (G.alarm_advance x α N J s h.rows.2)
    change productMean (absRow σ) (fun a =>
      (1 - G.p a) * (∫ ω, f a none ω ∂Draws.probability A) +
        G.p a * (∫ ω, f a (some a) ω ∂Draws.probability A)) ≤ _
    refine productMean_mono_support (absRow σ) fun a ha => ?_
    by_cases hbad : ∃ j ∈ J, G.alert x α N s a j
    · simp only [f, splitStep, ite_eq_left hbad, integral_const, probReal_univ, one_smul,
        mul_one, sub_add_cancel]
      obtain ⟨j, hj, htest⟩ := hbad
      exact G.alarm_alert x α N J s h.rows.2 ha hj htest
    · by_cases hflag : ∃ j, G.alert x α N s a j
      · simpa [f, splitStep, hbad, hflag] using G.alarm_nn x α N J (G.tick x s a)
      · simp only [f, splitStep, ite_eq_right hbad, hflag, false_or, ne_eq,
          not_true_eq_false, ↓reduceIte, reduceCtorEq, not_false_eq_true,
          integral_zero, mul_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (ih (h.more hflag))
          (sub_nonneg.mpr (G.prob a).2)).trans
          (mul_le_of_le_one_left (G.alarm_nn _ _ _ _ _) (sub_le_self _ (G.prob a).1))

/-- Indicator of ever encountering a suppressed alarm in `J`. -/
noncomputable def splitEver (x : ProductLaw A) (α : ℝ) (N : ℕ) (J : Finset I)
    (s : Clock I) (σ : AbsProfile A) (ω : Draws.Ω A) : ℝ :=
  if ∃ n, G.splitBy x α N J n s σ ω = 1 then 1 else 0

theorem Paired.coupling {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ}
    {U : I → AbsProfile A} {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) :
    let F := G.splitEver x α N J s σ
    Integrable F (Draws.probability A) ∧
    (∫ ω, F ω ∂Draws.probability A) ≤ G.alarmRisk x α N J s ∧
    ∀ ω, F ω = 1 ∨ (F ω = 0 ∧ (G.pairedPlay σ τ ω).1 = (G.pairedPlay σ τ ω).2) := by
  intro F
  let f := fun n => G.splitBy x α N J n s σ
  have hlim : ∀ᵐ ω ∂Draws.probability A, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)) := by
    refine Eventually.of_forall fun ω => tendsto_nhds_of_eventually_eq ?_
    unfold F splitEver
    split_ifs with he
    · obtain ⟨k, hk⟩ := he
      filter_upwards [eventually_ge_atTop k] with n hn
      exact le_antisymm (abs_le.mp (G.split_bd x α N J n s σ ω)).2
        (hk ▸ G.split_mono x α N J s σ ω hn)
    · exact Eventually.of_forall fun n =>
        (G.split_binary x α N J n s σ ω).resolve_right fun eq => he ⟨n, eq⟩
  have hm (n : ℕ) : AEStronglyMeasurable (f n) (Draws.probability A) :=
    (G.split_meas x α N J n s σ).aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ ω ∂Draws.probability A, ‖f n ω‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (G.split_bd x α N J n s σ ω)
  have hcv := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hm
    (integrable_const _) hbd hlim
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) 1 ?_,
    le_of_tendsto hcv (Eventually.of_forall h.split_cost), fun ω => ?_⟩
  · exact Eventually.of_forall fun ω => by unfold F splitEver; split_ifs <;> simp
  · unfold F splitEver
    split_ifs with he
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, funext fun n => h.prefix ω n
        ((G.split_binary x α N J n s σ ω).resolve_right fun eq => he ⟨n, eq⟩)⟩

theorem Paired.joint {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ}
    {U : I → AbsProfile A} {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) :
    Law G.p (readPlan σ) ((G.jointPlay σ τ).map Prod.fst) ∧
    Law G.p (readPlan τ) ((G.jointPlay σ τ).map Prod.snd) ∧
    ∃ F : Draws.Ω A → ℝ, Integrable F (Draws.probability A) ∧
      (∫ ω, F ω ∂Draws.probability A) ≤ G.alarmRisk x α N J s ∧
      ∀ ω, F ω = 1 ∨ (F ω = 0 ∧ (G.pairedPlay σ τ ω).1 = (G.pairedPlay σ τ ω).2) := by
  obtain ⟨hl, hr⟩ := G.joint_marginals σ τ
  exact ⟨hl, hr, _, h.coupling⟩

/-- **Range-One Pathwise Coupling Transfer (`Paired.transfer`):**
Transfers both finite-horizon expected totals (`sums`) and expected realized Cesàro `liminf` /
`limsup` bounds (`tail`) across coupled plays `(σ, τ)`, paying `G.alarmRisk x α N J s` only once. -/
theorem Paired.transfer {G : AbsGame A} {x : ProductLaw A} {α : ℝ} {N : ℕ}
    {U : I → AbsProfile A} {J : Finset I} {s : Clock I} {σ τ : AbsProfile A}
    (h : G.Paired x α N U J s σ τ) (norm : G.Normalized)
    {i : I} {z v C : ℝ} (hz : |z| = 1) (bound : G.RealBound τ i z v C) :
    G.RealBound σ i z (v - G.alarmRisk x α N J s) C := by
  obtain ⟨_, _, F, hF, hcost, hagree⟩ := h.joint
  have hpaths (ω : Draws.Ω A) :
      F ω = 1 ∨ (F ω = 0 ∧ G.payoff i σ ω = G.payoff i τ ω) := by
    rcases hagree ω with he | ⟨he, heq⟩
    · exact Or.inl he
    · refine Or.inr ⟨he, funext fun n => ?_⟩
      change G.record σ ω = G.record τ ω at heq
      rw [← G.payoff_record, ← G.payoff_record, heq]
  have hhalf (ρ : AbsProfile A) (ω : Draws.Ω A) (k : ℕ) :
      |z * G.payoff i ρ ω k| ≤ 1 / 2 := by
    rw [abs_mul, hz, one_mul]
    exact G.payoff_half norm i ρ ω k
  have hcompare (f : (ℕ → ℝ) → ℝ)
      (hint : ∀ ρ, Integrable (fun ω => f (G.payoff i ρ ω)) (Draws.probability A))
      (hbd : ∀ ρ ω, |f (G.payoff i ρ ω)| ≤ 1 / 2) :
      (∫ ω, f (G.payoff i τ ω) ∂Draws.probability A) - G.alarmRisk x α N J s ≤
        ∫ ω, f (G.payoff i σ ω) ∂Draws.probability A := by
    refine (sub_le_sub_left hcost _).trans ?_
    rw [← integral_sub (hint τ) hF]
    refine integral_mono ((hint τ).sub hF) (hint σ) fun ω => ?_
    rcases hpaths ω with hbad | ⟨hok, hsame⟩
    · rw [hbad]
      linarith only [(abs_le.mp (hbd τ ω)).2, (abs_le.mp (hbd σ ω)).1]
    · rw [hok, hsame, sub_zero]
  constructor
  · intro n
    have hcomp (k : ℕ) :
        z * G.stage i τ k - G.alarmRisk x α N J s ≤ z * G.stage i σ k := by
      have hc := hcompare (fun u => z * u k)
        (fun ρ => (G.payoff_integrable i ρ k).const_mul z) (fun ρ ω => hhalf ρ ω k)
      simpa only [integral_const_mul, G.stage_mean] using hc
    have hle := Finset.sum_le_sum (s := Finset.range n) fun k _ => hcomp k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have hb := bound.sums n
    unfold total at hb ⊢
    linarith only [hb, hle]
  · have hr := hcompare (fun u => liminf (Cesaro.avg (fun k => z * u k)) atTop)
      (fun ρ => G.tail_integrable i hz ρ)
      (fun ρ ω => Cesaro.lower_bound (hhalf ρ ω))
    exact (sub_le_sub_right bound.tail _).trans hr

/-! ## 4. Fourth-Moment Live Fluctuations and Safe Repetition (`safe_lower`, `ae_clear_upper`) -/

/-- Centered live payoff innovation: centered on player `i`'s own action when `own = true`, or
on the full product row when `own = false`. -/
noncomputable def innovation (i : I) (own : Bool) (x : ProductLaw A) (a : Action A) : ℝ :=
  G.g a i - G.live (if own then soloMove x i (a i) else x) i

theorem innov_zero (i : I) (own : Bool) (x : ProductLaw A) :
    productMean x (G.innovation i own x) = 0 := by
  cases own
  · unfold innovation
    simp only [Bool.false_eq_true, ↓reduceIte, productMean_sub, productMean_const]
    exact sub_self _
  · rw [productMean_cond x i]
    refine (FinDist.expect_congr _ fun d => ?_).trans ((x i).expect_const 0)
    have h : productMean (soloMove x i d) (G.innovation i true x) =
        productMean (soloMove x i d) (fun a => G.g a i - G.live (soloMove x i d) i) :=
      productMean_congr_support (soloMove x i d) fun a ha => by
        unfold innovation
        rw [pos_soloMove x i d ha]; rfl
    rw [h, productMean_sub, productMean_const]
    exact sub_self _

theorem innov_bound (i : I) (own : Bool) (norm : G.Normalized)
    (x : ProductLaw A) (a : Action A) :
    |G.innovation i own x a| ≤ 1 :=
  (abs_sub _ _).trans <| by
    linarith only [norm.live a i,
      G.live_bound (if own then soloMove x i (a i) else x) i norm]

/-- Continued live-innovation sum over `n` rounds starting from initial offset `c`. -/
noncomputable def fluctuations (i : I) (own : Bool) :
    ℕ → AbsProfile A → ℝ → Draws.Ω A → ℝ
  | 0, _, c, _ => c
  | n + 1, σ, c, ω =>
    let a := (G.draw σ ω).1
    fluctuations i own n (absAfter σ a)
      (c + G.innovation i own (absRow σ) a) (Draws.shift ω)

theorem fluct_meas (i : I) (own : Bool) (n : ℕ) (σ : AbsProfile A) (c : ℝ) :
    Measurable (G.fluctuations i own n σ c) := by
  induction n generalizing σ c with
  | zero => simp only [fluctuations]; exact measurable_const
  | succ n ih =>
    exact G.draw_measurable σ (fun a _ =>
      G.fluctuations i own n (absAfter σ a) (c + G.innovation i own (absRow σ) a))
      fun _ _ => ih _ _

theorem fluct_abs (i : I) (own : Bool) (norm : G.Normalized)
    (n : ℕ) (σ : AbsProfile A) (c : ℝ) (ω : Draws.Ω A) :
    |G.fluctuations i own n σ c ω| ≤ |c| + (n : ℝ) := by
  induction n generalizing σ c ω with
  | zero => simp [fluctuations]
  | succ n ih =>
    rw [fluctuations, Nat.cast_succ]
    refine (ih _ _ _).trans ?_
    linarith only [abs_add_le c (G.innovation i own (absRow σ) (G.draw σ ω).1),
      G.innov_bound i own norm (absRow σ) (G.draw σ ω).1]

private def poly4 (n c : ℝ) : ℝ :=
  c ^ 4 + 8 * n * c ^ 2 + 8 * n ^ 2

private theorem poly_step {n c u : ℝ} (pn : 0 ≤ n) (hu : |u| ≤ 1) :
    poly4 n (c + u) ≤ poly4 (n + 1) c + (4 * c ^ 3 + 16 * n * c) * u := by
  have u2 : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have u4 : u ^ 4 ≤ 1 := (le_abs_self _).trans <| by
    rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg u) hu 4
  have u6 : u ^ 6 ≤ 1 := (le_abs_self _).trans <| by
    rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg u) hu 6
  unfold poly4
  linarith only [mul_le_mul_of_nonneg_left u2 (sq_nonneg c), sq_nonneg (c - u ^ 3), u6, u4,
    mul_le_mul_of_nonneg_left u2 pn, pn]

theorem fluct_moment (i : I) (own : Bool) (norm : G.Normalized)
    (n : ℕ) (σ : AbsProfile A) (c : ℝ) :
    (∫ ω, (G.fluctuations i own n σ c ω) ^ 4 ∂Draws.probability A) ≤
      c ^ 4 + 8 * (n : ℝ) * c ^ 2 + 8 * (n : ℝ) ^ 2 := by
  induction n generalizing σ c with
  | zero => simp [fluctuations]
  | succ n ih =>
    let x := absRow σ
    let f := fun (a : Action A) (_ : Draws.AbsState A) (ω : Draws.Ω A) =>
      (G.fluctuations i own n (absAfter σ a) (c + G.innovation i own x a) ω) ^ 4
    have heq := G.draw_integral σ f
      (fun a _ => (G.fluct_meas i own n _ _).pow_const 4)
      (B := (|c| + 1 + (n : ℝ)) ^ 4)
      (by
        intro a _ ω
        unfold f
        rw [abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        refine (G.fluct_abs i own norm _ _ _ ω).trans ?_
        linarith only [abs_add_le c (G.innovation i own x a), G.innov_bound i own norm x a])
    rw [Nat.cast_succ]
    refine heq.le.trans ?_
    have hupper : productMean x (fun a =>
        (1 - G.p a) * (∫ ω, f a none ω ∂Draws.probability A) +
          G.p a * (∫ ω, f a (some a) ω ∂Draws.probability A)) ≤
        productMean x (fun a =>
          poly4 ((n : ℝ) + 1) c + (4 * c ^ 3 + 16 * (n : ℝ) * c) * G.innovation i own x a) := by
      refine productMean_mono x fun a => ?_
      have hsame : f a (some a) = f a none := rfl
      rw [hsame, show ∀ r : ℝ, (1 - G.p a) * r + G.p a * r = r by intro; ring]
      exact (ih _ _).trans (poly_step (Nat.cast_nonneg n) (G.innov_bound i own norm x a))
    rw [productMean_add x (fun _ => poly4 ((n : ℝ) + 1) c), productMean_mul_const,
      G.innov_zero, mul_zero, add_zero, productMean_const] at hupper
    exact hupper

theorem ae_live_error (i : I) (own : Bool) (norm : G.Normalized) (σ : AbsProfile A) :
    ∀ᵐ ω ∂Draws.probability A,
      Tendsto (fun n : ℕ => G.fluctuations i own n σ 0 ω / (n : ℝ)) atTop (𝓝 0) := by
  apply ae_fourth (f := fun n ω => G.fluctuations i own n σ 0 ω / (n : ℝ))
    (fun n => (G.fluct_meas i own n σ 0).div_const _)
  · intro n
    simp only [div_pow]
    apply Integrable.div_const
    apply Integrable.of_bound ((G.fluct_meas i own n σ 0).pow_const 4).aestronglyMeasurable
      ((|(0 : ℝ)| + (n : ℝ)) ^ 4)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (G.fluct_abs i own norm n σ 0 ω) 4
  · intro n
    simp only [div_pow, integral_div]
    have h := G.fluct_moment i own norm n σ 0
    simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] at h
    refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans ?_
    by_cases hn : n = 0
    · simp [hn]
    · have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp [hne]
      exact le_rfl

/-- Event of remaining unabsorbed for `n` rounds on `Draws.Ω A`. -/
def stillLive : ℕ → AbsProfile A → Draws.Ω A → Prop
  | 0, _, _ => True
  | n + 1, σ, ω =>
    (G.draw σ ω).2 = none ∧ stillLive n (absAfter σ (G.draw σ ω).1) (Draws.shift ω)

/-- Cumulative own-action conditional live means over `n` rounds. -/
noncomputable def condMeans (i : I) : ℕ → AbsProfile A → Draws.Ω A → ℝ
  | 0, _, _ => 0
  | n + 1, σ, ω =>
    let a := (G.draw σ ω).1
    G.live (soloMove (absRow σ) i (a i)) i +
      condMeans i n (absAfter σ a) (Draws.shift ω)

theorem fluct_payoff (i : I) {n : ℕ} {σ : AbsProfile A} {ω : Draws.Ω A}
    (c : ℝ) (h : G.stillLive n σ ω) :
    G.fluctuations i true n σ c ω =
      c + (∑ k ∈ Finset.range n, G.payoff i σ ω k) - G.condMeans i n σ ω := by
  induction n generalizing σ c ω with
  | zero => simp [fluctuations, condMeans]
  | succ n ih =>
    rw [stillLive] at h
    have heq (k : ℕ) : G.payoff i σ ω (k + 1) =
        G.payoff i (absAfter σ (G.draw σ ω).1) (Draws.shift ω) k := by
      rw [payoff, h.1]
    rw [Finset.sum_range_succ', fluctuations, condMeans]
    rw [ih _ h.2]
    simp only [heq]
    rw [payoff]
    unfold innovation
    simp only [↓reduceIte]
    ring

/-- Event of `n` rounds of unabsorbed play without triggering player `i`'s alarm. -/
def clearRun (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ) :
    ℕ → Clock I → AbsProfile A → Draws.Ω A → Prop
  | 0, _, _, _ => True
  | n + 1, s, τ, ω =>
    let d := G.draw τ ω
    d.2 = none ∧ (¬ G.alert x α N s d.1 i) ∧
      clearRun i x α N n (G.tick x s d.1) (absAfter τ d.1) (Draws.shift ω)

theorem clean_means (i : I) {x : ProductLaw A} {α : ℝ} {N : ℕ} {U : I → AbsProfile A}
    (norm : G.Normalized) (pa : 0 < α) (pn : 0 < N)
    {n : ℕ} {s : Clock I} {τ : AbsProfile A} {ω : Draws.Ω A}
    (clean : cleanAt α N s i) (dev : AbsDeviation ((G.soloWatch x α N U i).use s) τ i)
    (h : G.clearRun i x α N n s τ ω) :
    G.stillLive n τ ω ∧
    G.condMeans i n τ ω ≤ (n : ℝ) * (G.live x i + α) + allowance α N i s := by
  induction n generalizing τ s ω with
  | zero =>
    refine ⟨trivial, ?_⟩
    simp only [condMeans, Nat.cast_zero, zero_mul, zero_add]
    exact zero_le_one.trans (allowance_one pa pn s i clean)
  | succ n ih =>
    rw [clearRun] at h
    let a := (G.draw τ ω).1
    have hd := absDeviation_after dev a
    rw [G.solo_more x α N U i s a h.2.1] at hd
    obtain ⟨hl, hm⟩ := ih (G.pass_own norm clean h.2.1) hd h.2.2
    rw [stillLive, condMeans, Nat.cast_succ]
    refine ⟨⟨h.1, hl⟩, ?_⟩
    rw [soloMove_absDeviation dev (a i), Monitor.start]
    rw [G.allowance_tick x α N s a i] at hm
    unfold excessAt at hm
    dsimp only [a, soloWatch] at *
    linarith only [hm]

theorem ae_clear_upper (i : I) {x : ProductLaw A} {α : ℝ} {N : ℕ} {U : I → AbsProfile A}
    (norm : G.Normalized) (pa : 0 < α) (pn : 0 < N)
    {τ : AbsProfile A} (dev : AbsDeviation ((G.soloWatch x α N U i).use fresh) τ i) :
    ∀ᵐ ω ∂Draws.probability A, (∀ n, G.clearRun i x α N n fresh τ ω) →
      limsup (G.average i τ ω) atTop ≤ G.live x i + α := by
  filter_upwards [G.ae_live_error i true norm τ] with ω hlim hstays
  apply le_of_forall_pos_le_add
  intro ε hpe
  have hu := G.payoff_bound i τ ω
  change limsup (Cesaro.avg (G.payoff i τ ω)) atTop ≤ _
  apply neg_le_neg_iff.mp
  rw [← Cesaro.neg_upper hu]
  apply Cesaro.of_debt (b := (N : ℝ)) (fun t => (abs_neg _).trans_le (hu t))
  filter_upwards [hlim.eventually_lt_const hpe, eventually_gt_atTop 0] with n hn hp
  obtain ⟨hl, hm⟩ := G.clean_means i norm pa pn (unflagged_start α N i) dev (hstays n)
  have h := (div_lt_iff₀ (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hp)).mp hn
  rw [G.fluct_payoff i 0 hl] at h
  simp only [allowance, fresh, Pi.zero_apply, Nat.cast_zero, mul_zero, sub_zero] at hm
  rw [Finset.sum_neg_distrib]
  linarith only [hm, h]

/-- Cumulative row live means over `n` rounds. -/
noncomputable def rowMeans (i : I) : ℕ → AbsProfile A → Draws.Ω A → ℝ
  | 0, _, _ => 0
  | n + 1, σ, ω =>
    let d := G.draw σ ω
    G.live (absRow σ) i + rowMeans i n (absAfter σ d.1) (Draws.shift ω)

theorem row_error (i : I) {n : ℕ} {τ : AbsProfile A} {ω : Draws.Ω A}
    (c : ℝ) (h : G.stillLive n τ ω) :
    G.fluctuations i false n τ c ω =
      c + (∑ k ∈ Finset.range n, G.payoff i τ ω k) - G.rowMeans i n τ ω := by
  induction n generalizing τ c ω with
  | zero => simp [fluctuations, rowMeans]
  | succ n ih =>
    rw [stillLive] at h
    have heq (k : ℕ) : G.payoff i τ ω (k + 1) =
        G.payoff i (absAfter τ (G.draw τ ω).1) (Draws.shift ω) k := by
      rw [payoff, h.1]
    rw [Finset.sum_range_succ', fluctuations, rowMeans]
    rw [ih _ h.2]
    simp only [heq]
    rw [payoff]
    unfold innovation
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

theorem never_stop {R : AbsProfile A → Prop}
    (safe : ∀ σ, R σ → G.q (absRow σ) = 0 ∧ ∀ a, R (absAfter σ a))
    {τ : AbsProfile A} (start : R τ) (n : ℕ) :
    ∀ᵐ ω ∂Draws.probability A, G.stillLive n τ ω := by
  induction n generalizing τ with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ n ih =>
    have hchild : ∀ᵐ ω ∂Draws.probability A, ∀ a : Action A,
        G.stillLive n (absAfter τ a) ω :=
      ae_all_iff.mpr fun a => ih ((safe τ start).2 a)
    filter_upwards [Draws.sample_ae (G.stepDist τ), Draws.shift_ae hchild] with ω hp htail
    let d := G.draw τ ω
    change 0 < (FinDist.productD (absRow τ)).pmf d.1 * (G.transition d.1).pmf d.2 at hp
    have hpos := pos_of_mul_pos_left hp ((G.transition d.1).nonneg d.2)
    have hz := finDist_zero_support (FinDist.productD (absRow τ))
      (fun a => (G.prob a).1) (safe τ start).1 hpos
    have hlive : d.2 = none := by
      have hpr := pos_of_mul_pos_right hp hpos.le
      cases ht : d.2 with
      | none => rfl
      | some a => simp [ht, transition, hz] at hpr
    exact ⟨hlive, htail d.1⟩

theorem ae_row_error (i : I) (norm : G.Normalized) {R : AbsProfile A → Prop}
    (safe : ∀ σ, R σ → G.q (absRow σ) = 0 ∧ ∀ a, R (absAfter σ a))
    {τ : AbsProfile A} (start : R τ) :
    ∀ᵐ ω ∂Draws.probability A, Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.range n, G.payoff i τ ω k) - G.rowMeans i n τ ω) / (n : ℝ))
      atTop (𝓝 0) := by
  filter_upwards [G.ae_live_error i false norm τ,
    ae_all_iff.mpr (G.never_stop safe start)] with ω hcv hlife
  refine hcv.congr' (Eventually.of_forall fun n => ?_)
  rw [G.row_error i 0 (hlife n), zero_add]

theorem repeat_limit (i : I) {x : ProductLaw A} (norm : G.Normalized) (safe : G.q x = 0) :
    ∀ᵐ ω ∂Draws.probability A,
      Tendsto (Cesaro.avg (G.payoff i (repeated x) ω)) atTop (𝓝 (G.live x i)) := by
  have hmeans (n : ℕ) (ω : Draws.Ω A) :
      G.rowMeans i n (repeated x) ω = (n : ℝ) * G.live x i := by
    induction n generalizing ω with
    | zero => simp [rowMeans]
    | succ n ih =>
      rw [rowMeans, Nat.cast_succ]
      change G.live x i + G.rowMeans i n (repeated x) (Draws.shift ω) = _
      rw [ih]; ring
  have hcv := G.ae_row_error i norm (R := fun σ => σ = repeated x)
    (by rintro _ rfl; exact ⟨safe, fun _ => rfl⟩) (τ := repeated x) rfl
  filter_upwards [hcv] with ω h
  have hl := h.add_const (G.live x i)
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hmeans, Cesaro.avg]
  have pn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp [pn.ne']
  ring

theorem repeat_total (i : I) {x : ProductLaw A} (safe : G.q x = 0) (n : ℕ) :
    G.total (repeated x) i n = (n : ℝ) * G.live x i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [G.total_succ, Nat.cast_succ]
    have hstep : productMean x (fun a => G.g a i + (n : ℝ) * G.live x i) =
        ((n : ℝ) + 1) * G.live x i := by
      rw [productMean_add, productMean_const]
      unfold live
      ring
    refine (productMean_congr_support x fun a ha => ?_).trans hstep
    have hz := finDist_zero_support (FinDist.productD x) (fun d => (G.prob d).1) safe ha
    have hnext : absAfter (repeated x) a = repeated x := rfl
    rw [hz, zero_mul, mul_zero, add_zero, sub_zero, one_mul, hnext, ih]

theorem safe_lower (i : I) {x : ProductLaw A} (norm : G.Normalized) (safe : G.q x = 0) :
    G.RealBound (repeated x) i 1 (G.live x i) 0 := by
  constructor
  · intro n
    rw [G.repeat_total i safe n, one_mul, sub_zero]
  · have hae := G.repeat_limit i norm safe
    have heq : G.tailValue i 1 (repeated x) =ᵐ[Draws.probability A] fun _ => G.live x i := by
      filter_upwards [hae] with ω hcv
      simpa only [tailValue, one_mul] using hcv.liminf_eq
    unfold tailExpect
    rw [integral_congr_ae heq]
    simp

/-! ## 5. Stopped Alarm Expectation, `safe_estimates`, `safe_play`, and Public `Quiet` Bounds -/

/-- Pathwise `limsup` of Cesàro averages on `Draws.Ω A`. -/
noncomputable def upPath (i : I) (τ : AbsProfile A) (ω : Draws.Ω A) : ℝ :=
  limsup (G.average i τ ω) atTop

theorem up_meas (i : I) (τ : AbsProfile A) : Measurable (G.upPath i τ) :=
  Measurable.limsup fun n =>
    (Finset.measurable_fun_sum (Finset.range n) fun k _ => G.payoff_measurable i τ k).div_const _

theorem up_bd (i : I) (τ : AbsProfile A) (ω : Draws.Ω A) :
    |G.upPath i τ ω| ≤ G.budget := by
  have havg : G.average i τ ω = Cesaro.avg (G.payoff i τ ω) := rfl
  unfold upPath
  rw [havg]
  exact Cesaro.upper_bound (G.payoff_bound i τ ω)

theorem up_drop (i : I) (τ : AbsProfile A) (ω : Draws.Ω A) :
    G.upPath i τ ω ≤
      if (G.draw τ ω).2 = none then
        G.upPath i (absAfter τ (G.draw τ ω).1) (Draws.shift ω)
      else G.r (G.draw τ ω).1 i := by
  have hu := G.payoff_bound i τ ω
  have h := Cesaro.drop (fun k => (abs_neg _).trans_le (hu k))
  rw [Cesaro.neg_upper hu, Cesaro.neg_upper (fun k => hu (k + 1)), neg_le_neg_iff] at h
  have havg0 : G.upPath i τ ω = limsup (Cesaro.avg (G.payoff i τ ω)) atTop := rfl
  rw [← havg0] at h
  refine h.trans ?_
  obtain he | ⟨d, he⟩ : (G.draw τ ω).2 = none ∨ ∃ d, (G.draw τ ω).2 = some d := by
    cases (G.draw τ ω).2 with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · have hfn : (fun k => G.payoff i τ ω (k + 1)) =
        fun k => G.payoff i (absAfter τ (G.draw τ ω).1) (Draws.shift ω) k := by
      funext k; rw [payoff, he]
    rw [he, ite_eq_left rfl, hfn]
    exact le_rfl
  · have hfn : (fun k => G.payoff i τ ω (k + 1)) =
        fun _ => G.r (G.draw τ ω).1 i := by
      funext k; rw [payoff, he]
    simp only [he, reduceCtorEq, ↓reduceIte, hfn]
    exact (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ hp =>
      (Cesaro.avg_constant _ hp).symm)).limsup_eq.le

/-- Stopped upper-payoff process truncated at the first alarm, absorption, or date `n`. -/
noncomputable def cut (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ) :
    ℕ → Clock I → AbsProfile A → Draws.Ω A → ℝ
  | 0, _, _, _ => G.live x i + α
  | n + 1, s, τ, ω =>
    let d := G.draw τ ω
    if d.2 = none then
      if G.alert x α N s d.1 i then G.upPath i (absAfter τ d.1) (Draws.shift ω)
      else cut i x α N n (G.tick x s d.1) (absAfter τ d.1) (Draws.shift ω)
    else G.r d.1 i

private noncomputable def cutStep (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (n : ℕ) (s : Clock I) (τ : AbsProfile A)
    (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) : ℝ :=
  if t = none then
    if G.alert x α N s a i then G.upPath i (absAfter τ a) ω
    else G.cut i x α N n (G.tick x s a) (absAfter τ a) ω
  else G.r a i

theorem cut_meas (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (n : ℕ) (s : Clock I) (τ : AbsProfile A) :
    Measurable (G.cut i x α N n s τ) := by
  induction n generalizing s τ with
  | zero => simp only [cut]; exact measurable_const
  | succ n ih =>
    refine G.draw_measurable τ (G.cutStep i x α N n s τ) fun a t => ?_
    unfold cutStep
    split_ifs
    · exact G.up_meas i _
    · exact ih _ _
    · exact measurable_const

/-- Uniform dominating bound for `cut`. -/
noncomputable def limitCap (i : I) (x : ProductLaw A) (α : ℝ) : ℝ :=
  G.budget + (|G.live x i + α| + 1)

theorem cut_bd (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ) (norm : G.Normalized)
    (n : ℕ) (s : Clock I) (τ : AbsProfile A) (ω : Draws.Ω A) :
    |G.cut i x α N n s τ ω| ≤ G.limitCap i x α := by
  have hp := G.budget_nonneg
  induction n generalizing s τ ω with
  | zero => rw [cut, limitCap]; linarith
  | succ n ih =>
    rw [cut]
    split_ifs
    · exact (G.up_bd i _ _).trans (le_add_of_nonneg_right (by positivity))
    · exact ih _ _ _
    · refine (norm.stop _ i).trans ?_
      unfold limitCap
      linarith [abs_nonneg (G.live x i + α)]

theorem clear_cut (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (n : ℕ) (s : Clock I) (τ : AbsProfile A) (ω : Draws.Ω A)
    (h : G.clearRun i x α N n s τ ω) :
    G.cut i x α N n s τ ω = G.live x i + α := by
  induction n generalizing s τ ω with
  | zero => rfl
  | succ n ih =>
    rw [clearRun] at h
    rw [cut]
    rw [ite_eq_left h.1, ite_eq_right h.2.1]
    exact ih _ _ _ h.2.2

theorem stopped_cut (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ)
    {n : ℕ} {s : Clock I} {τ : AbsProfile A} {ω : Draws.Ω A}
    (h : ¬ G.clearRun i x α N n s τ ω) :
    G.upPath i τ ω ≤ G.cut i x α N n s τ ω ∧
    ∀ m ≥ n, G.cut i x α N m s τ ω = G.cut i x α N n s τ ω := by
  induction n generalizing s τ ω with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rw [clearRun] at h
    have hd := G.up_drop i τ ω
    by_cases ha : (G.draw τ ω).2 = none
    · by_cases hb : G.alert x α N s (G.draw τ ω).1 i
      · refine ⟨by simpa only [cut, ha, ↓reduceIte, hb] using hd, ?_⟩
        rintro (_ | m) hm
        · omega
        · simp only [cut, ha, ↓reduceIte, hb]
      · have hr := ih fun hc => h ⟨ha, hb, hc⟩
        rw [ite_eq_left ha] at hd
        refine ⟨by simpa only [cut, ha, ↓reduceIte, ite_eq_right hb] using hd.trans hr.1, ?_⟩
        rintro (_ | m) hm
        · omega
        · simpa only [cut, ha, ↓reduceIte, ite_eq_right hb] using hr.2 m (by omega)
    · refine ⟨by simpa only [cut, ite_eq_right ha] using hd, ?_⟩
      rintro (_ | m) hm
      · omega
      · simp only [cut, ite_eq_right ha]

theorem cut_step (i : I) (x : ProductLaw A) (α : ℝ) (N : ℕ) (norm : G.Normalized)
    (n : ℕ) (s : Clock I) (ρ : AbsProfile A) :
    (∫ ω, G.cut i x α N (n + 1) s ρ ω ∂Draws.probability A) =
      productMean (absRow ρ) (fun d =>
        G.p d * G.r d i + (1 - G.p d) *
          (if G.alert x α N s d i then G.upper i (absAfter ρ d)
           else ∫ ω, G.cut i x α N n (G.tick x s d) (absAfter ρ d) ω ∂Draws.probability A)) := by
  refine (G.draw_integral ρ (G.cutStep i x α N n s ρ)
    (fun a t => by
      unfold cutStep
      split_ifs
      · exact G.up_meas i _
      · exact G.cut_meas i x α N n _ _
      · exact measurable_const)
    (B := G.limitCap i x α)
    (fun a t ω => by
      unfold cutStep
      split_ifs
      · exact (G.up_bd i _ _).trans (le_add_of_nonneg_right (by positivity))
      · exact G.cut_bd i x α N norm n _ _ ω
      · refine (norm.stop a i).trans ?_
        have hp := G.budget_nonneg
        unfold limitCap
        linarith [abs_nonneg (G.live x i + α)])).trans ?_
  unfold productMean absRow
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [cutStep, ↓reduceIte, reduceCtorEq, integral_const, probReal_univ, one_smul]
  rw [add_comm ((1 - G.p a) * _)]
  by_cases h : G.alert x α N s a i
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]

theorem upper_guarantee {i : I} {τ : AbsProfile A} {v C : ℝ}
    (gu : G.RealBound τ i (-1) v C) :
    G.upper i τ ≤ -v := by
  have h := gu.tail
  rw [G.neg_tailExpect] at h
  exact le_neg.mpr h

theorem cut_bound {i : I} {x : ProductLaw A} {α η : ℝ} {N : ℕ} {ℓ : I → ℝ}
    (norm : G.Normalized) (safe : G.SafeForPlay x ℓ)
    (pa : 0 < α) (ph : 0 ≤ η) (U : G.Sanction ℓ η) (n : ℕ) (s : Clock I)
    {τ : AbsProfile A} (dev : AbsDeviation ((G.soloWatch x α N U.σ i).use s) τ i) :
    (∫ ω, G.cut i x α N n s τ ω ∂Draws.probability A) ≤ G.live x i + η + α := by
  let w := -(G.live x i + η + α)
  induction n generalizing s τ with
  | zero =>
    simp only [cut, integral_const, probReal_univ, one_smul]
    linarith
  | succ n ih =>
    have hstep : w ≤ G.combine τ i (-1) (fun _ => w) :=
      G.solo_step s U.σ dev (G.below_mono x i (safe.2 i).1
        (show ℓ i ≤ G.live x i + η + α by linarith [(safe.2 i).2]))
    rw [G.cut_step i x α N norm]
    refine le_trans ?_ ((neg_le_neg hstep).trans_eq (neg_neg (G.live x i + η + α)))
    unfold combine
    rw [← neg_one_mul (productMean (absRow τ)
      (fun a => G.p a * (-1 * G.r a i) + (1 - G.p a) * w)), ← productMean_mul_const]
    refine productMean_mono_support (absRow τ) fun d _ => ?_
    have hd2 := absDeviation_after dev d
    have hbound :
        (if G.alert x α N s d i then G.upper i (absAfter τ d)
         else ∫ ω, G.cut i x α N n (G.tick x s d) (absAfter τ d) ω ∂Draws.probability A) ≤
          -w := by
      split_ifs with hflag
      · rw [G.solo_stop x α N U.σ i s d hflag] at hd2
        apply G.upper_guarantee ((U.shield i _ hd2).lower _)
        unfold w
        linarith only [(safe.2 i).2, pa]
      · rw [G.solo_more x α N U.σ i s d hflag] at hd2
        simpa only [w, neg_neg] using ih _ hd2
    linarith only [mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr (G.prob d).2)]

theorem expected_upper_via_alarms {i : I} {x : ProductLaw A} {α η : ℝ} {N : ℕ} {ℓ : I → ℝ}
    (norm : G.Normalized) (safe : G.SafeForPlay x ℓ)
    (pa : 0 < α) (ph : 0 ≤ η) (pn : 0 < N) (U : G.Sanction ℓ η)
    {τ : AbsProfile A} (dev : AbsDeviation ((G.soloWatch x α N U.σ i).use fresh) τ i) :
    G.upper i τ ≤ G.live x i + η + α := by
  let F := fun n => G.cut i x α N n fresh τ
  let f := fun ω =>
    if h : ∃ n, ¬ G.clearRun i x α N n fresh τ ω then F h.choose ω else G.live x i + α
  have hconv (ω : Draws.Ω A) : Tendsto (fun n => F n ω) atTop (𝓝 (f ω)) := by
    unfold f
    split_ifs with h
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop h.choose).mono fun n hn =>
        ((G.stopped_cut i x α N h.choose_spec).2 n hn).symm)
    · push Not at h
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (G.clear_cut i x α N n fresh τ ω (h n)).symm)
  have hm : ∀ n, AEStronglyMeasurable (F n) (Draws.probability A) :=
    fun n => (G.cut_meas i x α N n fresh τ).aestronglyMeasurable
  have hbd (n : ℕ) (ω : Draws.Ω A) : ‖F n ω‖ ≤ G.limitCap i x α :=
    (Real.norm_eq_abs _).trans_le (G.cut_bd i x α N norm n fresh τ ω)
  have hlim := Eventually.of_forall (f := ae (Draws.probability A)) hconv
  have hint : Integrable f (Draws.probability A) :=
    Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) _
      (Eventually.of_forall fun ω => le_of_tendsto (hconv ω).norm
        (Eventually.of_forall fun n => hbd n ω))
  have hcv := tendsto_integral_of_dominated_convergence (fun _ => G.limitCap i x α)
    hm (integrable_const _) (fun n => Eventually.of_forall (hbd n)) hlim
  unfold upper
  refine le_trans (b := ∫ ω, f ω ∂Draws.probability A) ?_ ?_
  · apply integral_mono_ae (G.integrable_all i τ).2.2 hint
    filter_upwards [G.ae_clear_upper i norm pa pn dev] with ω h
    unfold f
    split_ifs with he
    · exact (G.stopped_cut i x α N he.choose_spec).1
    · push Not at he
      exact h he
  · apply le_of_tendsto hcv
    exact Eventually.of_forall fun n => G.cut_bound norm safe pa ph U n fresh dev

theorem safe_upper {i : I} {x : ProductLaw A} {α η : ℝ} {N : ℕ} {ℓ : I → ℝ}
    (pn : 0 < N) (norm : G.Normalized) (safe : G.SafeForPlay x ℓ)
    (pa : 0 < α) (ph : 0 ≤ η) (U : G.Sanction ℓ η)
    {τ : AbsProfile A} (dev : AbsDeviation ((G.soloWatch x α N U.σ i).use fresh) τ i) :
    G.RealBound τ i (-1) (-(G.live x i + η + α)) (U.C + (N : ℝ)) := by
  let D := G.soloWatch x α N U.σ i
  let w := -(G.live x i + η + α)
  let R : AbsProfile A → ℝ → ℝ → Prop := fun ρ v b =>
    ∃ s : Clock I, cleanAt α N s i ∧ AbsDeviation (D.use s) ρ i ∧
      v = w ∧ b = allowance α N i s
  have hctrl : G.RealControls i (-1) U.C (2 + η + α) R := by
    rintro ρ _ _ ⟨s, clean, hd, rfl, rfl⟩
    have ha := abs_le.mp (G.live_bound x i norm)
    have hbw : |w| ≤ 2 + η + α := by
      unfold w; rw [abs_le]; constructor <;> linarith
    have hpa := allowance_one pa pn s i clean
    refine ⟨hbw, zero_le_one.trans hpa, fun _ => w,
      fun d => G.live (soloMove x i (d i)) i - G.g d i,
      fun d => allowance α N i (G.tick x s d),
      G.solo_step s U.σ hd
        (G.below_mono x i (safe.2 i).1 (by linarith [(safe.2 i).2])),
      G.alarm_shock s U.σ hd, fun d _ => ?_⟩
    have heq := G.allowance_tick x α N s d i
    refine ⟨(abs_sub _ _).trans ((add_le_add (G.live_bound _ _ norm) (norm.live d i)).trans
        (by linarith only [ph, pa])), ?_, ?_, ?_⟩
    · linarith only [hpa, heq, pa, (abs_le.mp (G.excess_bound x norm i (d i))).2]
    · unfold excessAt at heq
      unfold w
      linarith only [heq, ph]
    · have hd2 := absDeviation_after hd d
      by_cases hflag : G.alert x α N s d i
      · rw [G.solo_stop x α N U.σ i s d hflag] at hd2
        left
        apply (U.shield i _ hd2).lower
        unfold w
        linarith only [(safe.2 i).2, pa]
      · rw [G.solo_more x α N U.σ i s d hflag] at hd2
        exact Or.inr ⟨_, G.pass_own norm clean hflag, hd2, rfl, rfl⟩
  constructor
  · have ha := RealControls.sums G hctrl U.nonneg (σ := τ) (v := w) (b := allowance α N i fresh)
      ⟨fresh, unflagged_start α N i, dev, rfl, rfl⟩
    simpa only [allowance, fresh, Pi.zero_apply, Nat.cast_zero, mul_zero, sub_zero] using ha
  · rw [G.neg_tailExpect]
    exact neg_le_neg (G.expected_upper_via_alarms norm safe pa ph pn U dev)

/-- **Lemma 4 Pathwise Safe-Play Estimates (`safe_estimates`):**
Under `G.sentinel x α N U.σ`, the joint false-alarm probability `G.rho x α N` is paid only once
in both finite totals and expected pathwise `liminf` / `limsup`. -/
theorem safe_estimates {x : ProductLaw A} {α η : ℝ} {N : ℕ} {ℓ : I → ℝ}
    (pn : 0 < N) (norm : G.Normalized) (safe : G.SafeForPlay x ℓ)
    (pa : 0 < α) (ph : 0 ≤ η) (U : G.Sanction ℓ η) (i : I) :
    let σ := (G.sentinel x α N U.σ).use fresh
    G.RealBound σ i 1 (G.live x i - G.rho x α N) 0 ∧
    ∀ τ : AbsProfile A, AbsDeviation σ τ i →
      G.RealBound τ i (-1) (-(G.live x i + η + α + G.rho x α N)) ((N : ℝ) + U.C) := by
  intro σ
  unfold rho
  constructor
  · have hpair : G.Paired x α N U.σ Finset.univ fresh σ (repeated x) :=
      Or.inl ⟨rfl, rfl, rfl⟩
    exact hpair.transfer norm (by norm_num) (G.safe_lower i norm safe.1)
  · intro τ dev
    let D := (G.soloWatch x α N U.σ i).use fresh
    let ν := Function.update D i (τ i)
    have hd : AbsDeviation D ν i := fun j hne => Function.update_of_ne hne _ _
    have hpair : G.Paired x α N U.σ (Finset.univ.erase i) fresh τ ν :=
      Or.inr ⟨i, rfl, dev, hd, (Function.update_self _ _ _).symm⟩
    rw [add_comm (N : ℝ)]
    refine (hpair.transfer norm (by norm_num)
      (G.safe_upper pn norm safe pa ph U hd)).lower ?_
    linarith only [G.alarm_erase x α N i fresh]

theorem safe_play [∀ i, Nonempty (A i)] (norm : G.Normalized) {ℓ : I → ℝ}
    (hl : G.HasMinmaxPair ℓ)
    {x : ProductLaw A} (safe : G.SafeForPlay x ℓ) {ε : ℝ} (he : 0 < ε) :
    ∃ (α : ℝ) (N : ℕ) (U : I → AbsProfile A),
      0 < α ∧ 0 < N ∧
      G.Attains (G.live x) ε ((G.sentinel x α N U).use fresh) ∧
      G.rho x α N ≤ ε := by
  let a : ℝ := ε / 8
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨U⟩ := G.sanctions norm hl pa
  obtain ⟨N, pn, hq, hr⟩ := ((eventually_gt_atTop 0).and
    (((G.rho_limit x a norm pa).eventually (ge_mem_nhds he)).and
      ((G.rho_limit x a norm pa).eventually (ge_mem_nhds pa)))).exists
  have h := G.safe_estimates pn norm safe pa pa.le U
  refine ⟨a, N, U.σ, pa, pn,
    G.attains_of_bounds (C := (N : ℝ) + U.C) he ?_ ?_, hq⟩
  · intro i
    refine ((h i).1.enlarge (add_nonneg (Nat.cast_nonneg _) U.nonneg)).lower ?_
    unfold a at hr ⊢
    linarith only [hr, he]
  · intro i τ hd
    refine ((h i).2 τ hd).lower ?_
    unfold a at hr ⊢
    linarith only [hr, he]

/-! ### Perpetual Quiet-Play Probability on `Play A` (`clear_forever`, `read_safe`) -/

/-- Event of `n` rounds with no absorption and no alarm on `Play A`. -/
def clearSet (x : ProductLaw A) (α : ℝ) (N : ℕ) : Clock I → ℕ → Set (Play A)
  | _, 0 => Set.univ
  | s, n + 1 =>
    {y | (y 0).stopped = false ∧ (¬ ∃ j, G.alert x α N s (y 0).action j) ∧
      tailPlay y ∈ clearSet x α N (G.tick x s (y 0).action) n}

theorem clear_step (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (s : Clock I) (n : ℕ) (a : Action A) (t : Draws.AbsState A) (y : Play A) :
    startPlay a t y ∈ G.clearSet x α N s (n + 1) ↔
      t = none ∧ (¬ ∃ j, G.alert x α N s a j) ∧
        y ∈ G.clearSet x α N (G.tick x s a) n := by
  rw [clearSet]
  cases t with
  | none => simp [show tailPlay (startPlay a none y) = y from rfl, startPlay]
  | some _ => simp [startPlay]

theorem clear_measurable (x : ProductLaw A) (α : ℝ) (N : ℕ) (s : Clock I) (n : ℕ) :
    MeasurableSet (G.clearSet x α N s n) := by
  induction n generalizing s with
  | zero => rw [clearSet]; exact MeasurableSet.univ
  | succ n ih =>
    let F := fun a : Record A =>
      if a.stopped = false ∧ (¬ ∃ j, G.alert x α N s a.action j) then
        tailPlay ⁻¹' G.clearSet x α N (G.tick x s a.action) n
      else ∅
    have heq : G.clearSet x α N s (n + 1) = ⋃ a : Record A, {y : Play A | y 0 = a} ∩ F a := by
      ext y
      rw [clearSet, Set.mem_iUnion]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, exists_eq_left', F]
      split_ifs <;> simp_all only [Set.mem_preimage, Set.mem_empty_iff_false]
      all_goals tauto
    rw [heq]
    refine MeasurableSet.iUnion fun a => MeasurableSet.inter
      ((show Measurable (fun y : Play A => y 0) from measurable_pi_apply 0)
        (measurableSet_singleton a)) ?_
    unfold F
    split_ifs
    · exact tailPlay_measurable (ih _)
    · exact MeasurableSet.empty

theorem clear_anti (x : ProductLaw A) (α : ℝ) (N : ℕ) (s : Clock I) :
    Antitone (G.clearSet x α N s) := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n generalizing s with
  | zero => rw [clearSet, clearSet]; exact Set.subset_univ _
  | succ n ih =>
    intro y hy
    rw [clearSet] at hy ⊢
    exact ⟨hy.1, hy.2.1, ih _ hy.2.2⟩

theorem clear_probability (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (safe : G.q x = 0) (U : I → AbsProfile A) (s : Clock I) (n : ℕ) :
    1 - G.alarmRisk x α N Finset.univ s ≤
      G.probPlay ((G.sentinel x α N U).use s) (G.clearSet x α N s n) := by
  let D := G.sentinel x α N U
  induction n generalizing s with
  | zero =>
    rw [clearSet, G.probPlay_univ]
    exact sub_le_self _ (G.alarm_nn x α N Finset.univ s)
  | succ n ih =>
    let F := fun a : Action A =>
      {y | (¬ ∃ j, G.alert x α N s a j) ∧ y ∈ G.clearSet x α N (G.tick x s a) n}
    have hm (a : Action A) : MeasurableSet (F a) :=
      (MeasurableSet.const _).inter (G.clear_measurable x α N _ _)
    have hstart : absRow (D.use s) = x := D.start s
    rw [G.probPlay_step (D.use s) (G.clear_measurable x α N s (n + 1)) F hm
      (G.clear_step x α N s n), hstart]
    have hdrop := G.alarm_advance x α N Finset.univ s (y := x) (fun _ _ => rfl)
    refine le_trans (sub_le_sub_left hdrop 1) ?_
    refine le_trans (le_of_eq ?_)
      (b := productMean x (fun a => 1 - G.alarmRisk x α N Finset.univ (G.tick x s a))) ?_
    · rw [productMean_sub, productMean_const]
    · refine productMean_mono_support x fun a ha => ?_
      have hz : G.p a = 0 := finDist_zero_support (FinDist.productD x)
        (fun d => (G.prob d).1) safe ha
      rw [hz, sub_zero, one_mul]
      by_cases hf : ∃ j, G.alert x α N s a j
      · obtain ⟨j, hj⟩ := hf
        have hb := G.alarm_alert x α N Finset.univ s (y := x) (fun _ _ => rfl) ha
          (Finset.mem_univ j) hj
        exact (sub_nonpos.mpr hb).trans (G.probPlay_unit _ _).1
      · have heq : F a = G.clearSet x α N (G.tick x s a) n := by
          ext y
          simp only [F, Set.mem_ofPred_eq, hf, not_false_eq_true, true_and]
        rw [heq, G.sentinel_more x α N U s a hf]
        exact ih _

theorem clear_forever [∀ i, Nonempty (A i)] (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (safe : G.q x = 0) (U : I → AbsProfile A) {ε : ℝ}
    (tiny : G.rho x α N ≤ ε) {μ : Measure (Play A)}
    (h : Law G.p (readPlan ((G.sentinel x α N U).use fresh)) μ) :
    1 - ε ≤ μ.real (⋂ n, G.clearSet x α N fresh n) := by
  have : IsProbabilityMeasure μ := h.1
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := G.clearSet x α N fresh)
    (fun n => (G.clear_measurable x α N fresh n).nullMeasurableSet)
    (G.clear_anti x α N fresh) ⟨0, measure_ne_top μ _⟩
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim)
    (Eventually.of_forall fun n => ?_)
  change 1 - ε ≤ μ.real (G.clearSet x α N fresh n)
  rw [h.unique (G.law _)]
  unfold rho at tiny
  exact (sub_le_sub_left tiny 1).trans (G.clear_probability x α N safe U fresh n)

/-- Rescale the running public clock `Running I` by payoff factor `c`. -/
def dilate (c : ℝ) (s : Running I) : Clock I :=
  (s.1, fun i => c * s.2 i)

theorem clock_update (c : ℝ) (x : ProductLaw A) (s : Running I) (a : Action A) :
    (G.scale c).tick x (dilate c s) a = dilate c (countStep G.g x s a) := by
  refine Prod.ext rfl (funext fun i => ?_)
  have hlv : ∀ y : ProductLaw A, (G.scale c).live y i = c * G.live y i := fun y => by
    unfold live scale
    rw [productMean_mul_const]
  simp only [tick, excessAt, hlv, dilate, countStep]
  unfold live
  ring

theorem pass_step {c : ℝ} (pc : 0 < c) (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (s : Running I) (a : Action A) (h : List (Action A)) :
    Passes G.g x (α / c) N s (a :: h) ↔
      (¬ ∃ j, (G.scale c).alert x α N (dilate c s) a j) ∧
        Passes G.g x (α / c) N (countStep G.g x s a) h := by
  rw [Passes]
  refine and_congr ?_ Iff.rfl
  rw [not_exists]
  refine forall_congr' fun i => ?_
  rw [alert, G.clock_update c x s a, not_or, not_and]
  refine and_congr ?_ ?_
  · exact ⟨fun hp => hp.ne', fun hn => lt_of_le_of_ne ((x i).nonneg (a i)) (Ne.symm hn)⟩
  · refine forall_congr' fun _ => ?_
    rw [not_lt, div_mul_eq_mul_div, le_div_iff₀ pc]
    simp only [dilate, mul_comm c]

theorem survives_tail (y : Play A) (n : ℕ) :
    y ∈ Survives A (n + 1) ↔ (y 0).stopped = false ∧ tailPlay y ∈ Survives A n := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.succ_pos n), fun k hk => h (k + 1) (Nat.succ_lt_succ hk)⟩
  · rintro ⟨ha, hb⟩ (_ | k) hk
    · exact ha
    · exact hb k (Nat.lt_of_succ_lt_succ hk)

theorem clear_public {c : ℝ} (pc : 0 < c) (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (s : Running I) (y : Play A) (n : ℕ) :
    y ∈ (G.scale c).clearSet x α N (dilate c s) n ↔
      y ∈ Survives A n ∧ Passes G.g x (α / c) N s (moves A n y) := by
  induction n generalizing s y with
  | zero => simp [clearSet, Survives, Passes, moves]
  | succ n ih =>
    rw [clearSet, Set.mem_ofPred_eq, survives_tail, moves,
      G.pass_step pc x α N, G.clock_update, ih]
    tauto

theorem read_next (ρ : AbsProfile A) (a : Action A) (h : List (Action A)) (i : I) :
    readPlan ρ i (a :: h) = readPlan (absAfter ρ a) i h := by
  simp [readPlan, absAfter]

theorem read_safe {c : ℝ} (pc : 0 < c) (x : ProductLaw A) (α : ℝ) (N : ℕ)
    (U : I → AbsProfile A) (s : Running I) (h : List (Action A))
    (passed : Passes G.g x (α / c) N s h) (i : I) :
    readPlan (((G.scale c).sentinel x α N U).use (dilate c s)) i h = x i := by
  induction h generalizing s with
  | nil =>
    exact congrFun (((G.scale c).sentinel x α N U).start (dilate c s)) i
  | cons a h ih =>
    rw [G.pass_step pc x α N] at passed
    rw [read_next, (G.scale c).sentinel_more x α N U (dilate c s) a passed.1, G.clock_update]
    exact ih _ passed.2

end SafeMonitoring

end AbsGame

end Uniform.Phase7

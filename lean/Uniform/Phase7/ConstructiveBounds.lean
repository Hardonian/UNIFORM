/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase7.PeriodicCertificate

/-!
# Constructive Convergence Thresholds `T₀(ε)` & `l₀(ε)` for Solan--Vieille (Phase 7 P0)

Replaces the existential `∃ N l₀` thresholds in `solanVieille2002_delivers_discounted_of_gt_regret`
and `PeriodTwoReceipt` with explicit computable rational functions `cesaroHorizonN`,
`cesaroHorizonQ`, `discountThresholdL0`, and `discountThresholdQ` matching
`docs/worked_examples/SV02_CONVERGENCE_THRESHOLDS.md` (`C_cycle = 82688 / 6475`,
`C_stage_2B = 68800 / 6475`, `C_stage_g0 = 34400 / 6475`), verified purely by `norm_num`,
`linarith`, and `decide +kernel`.

All pre-existing Phase 5/6/Solan--Vieille theorem signatures in `lean/statement-lock.json`
remain untouched; this module adds strictly stronger constructive theorems covering **both**
finite-horizon Cesàro averages and normalized discounted payoffs across all 17 states and all
arbitrary history-dependent behavioral deviations.
-/

@[expose] public section

open Uniform.Audit.RationalCertificate
open Uniform.MathEconLib991
open Uniform.MathEconLib991.SolanVieille2002
open Uniform.CardozoAbsorbing2026
open Uniform.Cardozo

namespace Uniform.Phase7

/-! ## Section 1: Exact Rational Threshold Formulas (`SV02_CONVERGENCE_THRESHOLDS.md`) -/

/-- One-stage on-path survival probability `s = (1 - x)(1 - z)` for symmetric period-2 `(x, z)`. -/
def svStageSurvival (x z : ℚ) : ℚ := (1 - x) * (1 - z)

/-- Two-stage on-path cycle survival probability `ρ_on = s^2`. -/
def svRhoOn (x z : ℚ) : ℚ := (svStageSurvival x z) ^ 2

/-- Maximum two-stage off-path opponent-only survival `ρ_dev = s * max(1 - x, 1 - z)`. -/
def svRhoDevMax (x z : ℚ) : ℚ := svStageSurvival x z * max (1 - x) (1 - z)

/-- Canonical Phase-3 2-stage cycle constant `C_cycle(B) = 4B/(1 - ρ_on) + 4B/(1 - ρ_dev)`. -/
def svCCycle (B x z : ℚ) : ℚ :=
  4 * B / (1 - svRhoOn x z) + 4 * B / (1 - svRhoDevMax x z)

/-- Exact per-stage geometric sum constant `C_stage_2B(B)` under general payoff bound `2B`. -/
def svCStage2B (B x z : ℚ) : ℚ :=
  let s := svStageSurvival x z
  let r12 := (1 - z) * s
  let r34 := (1 - x) * s
  let offMax := max ((1 + (1 - z)) / (1 - r12))
    (max ((1 + s) / (1 - r12))
      (max ((1 + (1 - x)) / (1 - r34)) ((1 + s) / (1 - r34))))
  2 * B / (1 - s) + 2 * B * offMax

/-- Zero-continuation per-stage constant `C_stage_g0(B) = C_stage_2B(B) / 2`. -/
def svCStageG0 (B x z : ℚ) : ℚ := svCStage2B B x z / 2

/-- Exact computable Cesàro horizon `T₀(C, reg, ε) = max 1 ⌈C / (ε - reg)⌉` in `ℕ` for `ℚ`. -/
def cesaroHorizonQ (C reg ε : ℚ) : ℕ := max 1 (Nat.ceil (C / (ε - reg)))

/-- Exact computable Cesàro horizon `T₀(C, reg, ε) = max 1 ⌈C / (ε - reg)⌉` in `ℕ` for `ℝ`. -/
noncomputable def cesaroHorizonN (C reg ε : ℝ) : ℕ := max 1 (Nat.ceil (C / (ε - reg)))

/-- Exact linear Abel/discounted threshold `λ₀(C, reg, ε) = (ε - reg) / C` in `ℚ`. -/
def discountThresholdQ (C reg ε : ℚ) : ℚ := (ε - reg) / C

/-- Safe real discounted threshold `l₀(C, reg, ε) = min (1 / 2) ((ε - reg) / C) ∈ (0, 1)`. -/
noncomputable def discountThresholdL0 (C reg ε : ℝ) : ℝ := min (1 / 2) ((ε - reg) / C)

/-! ### Exact Rational Constant Verifications (Pure `norm_num`) -/

/-- Rescaled `(1/4, 1/4)` canonical cycle constant equals `82688 / 6475`. -/
theorem svCCycle_rescaled_quarter : svCCycle 1 (1 / 4) (1 / 4) = 82688 / 6475 := by
  unfold svCCycle svRhoOn svRhoDevMax svStageSurvival
  norm_num

/-- Rescaled `(1/4, 1/4)` per-stage `2B` constant equals `2752 / 259 = 68800 / 6475`. -/
theorem svCStage2B_rescaled_quarter : svCStage2B 1 (1 / 4) (1 / 4) = 68800 / 6475 := by
  unfold svCStage2B svStageSurvival
  norm_num

/-- Rescaled `(1/4, 1/4)` zero-continuation constant equals `34400 / 6475 = 1376 / 259`. -/
theorem svCStageG0_rescaled_quarter : svCStageG0 1 (1 / 4) (1 / 4) = 34400 / 6475 := by
  unfold svCStageG0
  rw [svCStage2B_rescaled_quarter]
  norm_num

/-- Raw (`B = 4`) `(1/4, 1/4)` canonical cycle constant equals `330752 / 6475`. -/
theorem svCCycle_raw_quarter : svCCycle 4 (1 / 4) (1 / 4) = 330752 / 6475 := by
  unfold svCCycle svRhoOn svRhoDevMax svStageSurvival
  norm_num

/-- Raw (`B = 4`) `(1/4, 1/4)` zero-continuation constant equals `5504 / 259`. -/
theorem svCStageG0_raw_quarter : svCStageG0 4 (1 / 4) (1 / 4) = 5504 / 259 := by
  unfold svCStageG0 svCStage2B svStageSurvival
  norm_num

/-- Rescaled `(1/4, 4/15)` canonical cycle constant equals `164480 / 13113`. -/
theorem svCCycle_rescaled_refined : svCCycle 1 (1 / 4) (4 / 15) = 164480 / 13113 := by
  unfold svCCycle svRhoOn svRhoDevMax svStageSurvival
  norm_num

/-- Rescaled `(1/4, 4/15)` zero-continuation constant equals `2200 / 423`. -/
theorem svCStageG0_rescaled_refined : svCStageG0 1 (1 / 4) (4 / 15) = 2200 / 423 := by
  unfold svCStageG0 svCStage2B svStageSurvival
  norm_num

/-! ### Worked-Example Threshold Table Verifications (`SV02_CONVERGENCE_THRESHOLDS.md`) -/

/-- Rescaled `(1/4, 1/4)` exact `T₀(cycle)`, `T₀(g = 0)`, and `λ₀(cycle)` at `ε = 1 / 10`. -/
theorem sv02_table_eps_1_10 :
    cesaroHorizonQ (82688 / 6475) (32 / 6475) (1 / 10) = 135 ∧
    cesaroHorizonQ (34400 / 6475) (32 / 6475) (1 / 10) = 56 ∧
    discountThresholdQ (82688 / 6475) (32 / 6475) (1 / 10) = 1231 / 165376 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((82688 / 6475 : ℚ) / (1 / 10 - 32 / 6475)) = 135 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((34400 / 6475 : ℚ) / (1 / 10 - 32 / 6475)) = 56 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold discountThresholdQ; norm_num

/-- Rescaled `(1/4, 1/4)` exact `T₀(cycle)`, `T₀(g = 0)`, and `λ₀(cycle)` at `ε = 1 / 20`. -/
theorem sv02_table_eps_1_20 :
    cesaroHorizonQ (82688 / 6475) (32 / 6475) (1 / 20) = 284 ∧
    cesaroHorizonQ (34400 / 6475) (32 / 6475) (1 / 20) = 118 ∧
    discountThresholdQ (82688 / 6475) (32 / 6475) (1 / 20) = 1167 / 330752 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((82688 / 6475 : ℚ) / (1 / 20 - 32 / 6475)) = 284 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((34400 / 6475 : ℚ) / (1 / 20 - 32 / 6475)) = 118 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold discountThresholdQ; norm_num

/-- Rescaled `(1/4, 1/4)` exact `T₀(cycle)`, `T₀(g = 0)`, and `λ₀(cycle)` at `ε = 1 / 50`. -/
theorem sv02_table_eps_1_50 :
    cesaroHorizonQ (82688 / 6475) (32 / 6475) (1 / 50) = 849 ∧
    cesaroHorizonQ (34400 / 6475) (32 / 6475) (1 / 50) = 353 ∧
    discountThresholdQ (82688 / 6475) (32 / 6475) (1 / 50) = 195 / 165376 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((82688 / 6475 : ℚ) / (1 / 50 - 32 / 6475)) = 849 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((34400 / 6475 : ℚ) / (1 / 50 - 32 / 6475)) = 353 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold discountThresholdQ; norm_num

/-- Rescaled `(1/4, 1/4)` exact `T₀(cycle)`, `T₀(g = 0)`, and `λ₀(cycle)` at `ε = 1 / 200`. -/
theorem sv02_table_eps_1_200 :
    cesaroHorizonQ (82688 / 6475) (32 / 6475) (1 / 200) = 220502 ∧
    cesaroHorizonQ (34400 / 6475) (32 / 6475) (1 / 200) = 91734 ∧
    discountThresholdQ (82688 / 6475) (32 / 6475) (1 / 200) = 3 / 661504 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((82688 / 6475 : ℚ) / (1 / 200 - 32 / 6475)) = 220502 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold cesaroHorizonQ
    have hceil : Nat.ceil ((34400 / 6475 : ℚ) / (1 / 200 - 32 / 6475)) = 91734 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]; norm_num
  · unfold discountThresholdQ; norm_num

/-! ## Section 2: Exact Alignment Between `svRawTable` and `solanVieille2002` -/

lemma bitsToNat_four_eq_maskNat (b : Fin 4 → Bool) :
    bitsToNat b = maskNat b := by
  have hall : ∀ f : Fin 4 → Bool, bitsToNat f = maskNat f := by
    decide +kernel
  exact hall b

/-- `tableToQuittingGame svRawTable` is identically `solanVieilleQuittingGame`. -/
theorem svRawTable_toQuittingGame_eq :
    tableToQuittingGame svRawTable = solanVieilleQuittingGame := by
  unfold tableToQuittingGame solanVieilleQuittingGame
  congr 1
  · funext i
    fin_cases i <;> rfl
  · funext b i
    change rawPayoffNat (bitsToNat b) i = rawPayoffNat (maskNat b) i
    rw [bitsToNat_four_eq_maskNat]

/-- `tableToStochasticGame svRawTable` is identically `solanVieille2002`. -/
theorem svRawTable_toStochasticGame_eq :
    tableToStochasticGame svRawTable = solanVieille2002 := by
  unfold tableToStochasticGame solanVieille2002
  rw [svRawTable_toQuittingGame_eq]

/-- `svRawPeriodicReceipt.profile` equals `SolanVieille2002.periodTwoProfile` verbatim. -/
theorem svRawPeriodicReceipt_profile_eq :
    svRawPeriodicReceipt.profile = periodTwoProfile := by
  funext i h s
  cases s with
  | some b =>
    exact FinDist.ext fun u => by
      have h1 := FinDist.eq_pure_unit (svRawPeriodicReceipt.profile i h (some b))
      have h2 := FinDist.eq_pure_unit (periodTwoProfile i h (some b))
      rw [h1, h2]
  | none =>
    ext a
    unfold PeriodicReceipt.profile periodicProfile Game.PhaseProfile.toProfile
      periodicPhaseProfile periodicPhase
    unfold periodTwoProfile Game.periodTwoProfile Game.periodTwoStrategy
      phase0Profile phase1Profile quittingPhaseProfile
    dsimp only
    by_cases he : h.length % 2 = 0
    · have hph : (⟨h.length % 2, Nat.mod_lt _ (by decide : 0 < 2)⟩ : Fin 2) = ⟨0, by decide⟩ :=
        Fin.ext he
      rw [hph]
      simp [he, svPeriodTwoProfile, periodTwoFin, svPhase0, boolFinDist]
    · have ho : h.length % 2 = 1 := by omega
      have hph : (⟨h.length % 2, Nat.mod_lt _ (by decide : 0 < 2)⟩ : Fin 2) = ⟨1, by decide⟩ :=
        Fin.ext ho
      rw [hph]
      simp [he, svPeriodTwoProfile, periodTwoFin, svPhase1, boolFinDist]

lemma svPeriodicValue0_eq (i : Player) :
    periodicValue svRawTable (by decide : 0 < 2) svPeriodTwoProfile i ⟨0, by decide⟩ =
      Uniform.MathEconLib991.SolanVieille2002.value0 rawPayoff phase0 phase1 i := by
  have h1 : ∀ j : Fin 4,
      periodicValue svRawTable (by decide : 0 < 2) svPeriodTwoProfile j ⟨0, by decide⟩ =
        (![181 / 175, 244 / 175, 172 / 175, 228 / 175] : Fin 4 → ℚ) j := by
    decide +kernel
  have h2 := Uniform.MathEconLib991.SolanVieille2002.value0_exact
  rw [h1 i]
  fin_cases i
  · exact h2.1.symm
  · exact h2.2.1.symm
  · exact h2.2.2.1.symm
  · exact h2.2.2.2.symm

/-- `periodicTargetPayoff` of `svRawPeriodicReceipt` equals `Uniform.Cardozo.svTargetPayoff`. -/
theorem svRawPeriodicReceipt_target_eq :
    periodicTargetPayoff svRawTable (by decide : 0 < 2) svPeriodTwoProfile = svTargetPayoff := by
  funext s i
  unfold periodicTargetPayoff svTargetPayoff extendPayoff
  rw [svRawTable_toStochasticGame_eq]
  split_ifs
  · dsimp only
    exact_mod_cast svPeriodicValue0_eq i
  · rfl

/-- Scaled statewise target payoff `(1 / 4) * svTargetPayoff` for `solanVieille2002Scaled`. -/
noncomputable def svScaledTargetPayoff : QuittingState Player → Player → ℝ :=
  fun s i => (1 / 4 : ℝ) * svTargetPayoff s i

/-! ## Section 3: Explicit Constructive `Delivers` Theorems (Zero Existentials!) -/

/-- Horizon helper: any `T ≥ cesaroHorizonN C reg ε` satisfies `1 ≤ T` and `C ≤ T * (ε - reg)`. -/
lemma cesaroHorizonN_spec {C reg ε : ℝ} (hε : reg < ε) {T : ℕ}
    (hT : cesaroHorizonN C reg ε ≤ T) :
    1 ≤ T ∧ C ≤ (T : ℝ) * (ε - reg) := by
  have hgap : 0 < ε - reg := sub_pos.mpr hε
  have h1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hceil : Nat.ceil (C / (ε - reg)) ≤ T := le_trans (le_max_right _ _) hT
  have hdiv : C / (ε - reg) ≤ (T : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  exact ⟨h1, (div_le_iff₀ hgap).mp hdiv⟩

/-- Discount threshold helper: `0 < discountThresholdL0 C reg ε < 1` for any `C > 0`, `reg < ε`. -/
lemma discountThresholdL0_pos_lt_one {C reg ε : ℝ} (hC : 0 < C) (hε : reg < ε) :
    0 < discountThresholdL0 C reg ε ∧ discountThresholdL0 C reg ε < 1 := by
  unfold discountThresholdL0
  exact ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr hε) hC),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩

/-- **Constructive P0 Raw Cesàro Theorem (`solanVieille2002`):**
For any tail constant `C ≥ 2196 / 1225` (in particular `C_stage_g0(4) = 5504 / 259` or
`C_cycle(4) = 330752 / 6475`), any `ε > 128 / 6475`, and every horizon
`T ≥ cesaroHorizonN C (128 / 6475) ε`, `periodTwoProfile` delivers Cesàro `ε`-equilibrium
across all 17 states and all arbitrary history-dependent deviations. -/
theorem solanVieille2002_delivers_average_explicit {C ε : ℝ}
    (hC : (2196 / 1225 : ℝ) ≤ C) (hε : (128 / 6475 : ℝ) < ε) {T : ℕ}
    (hT : cesaroHorizonN C (128 / 6475) ε ≤ T) :
    solanVieille2002.Delivers (fun x => average x T) svTargetPayoff ε periodTwoProfile := by
  obtain ⟨hT1, hTb⟩ := cesaroHorizonN_spec hε hT
  have hC' : (totalTailConst svRawTable (by decide : 0 < 2)
      svPeriodTwoProfile svRawUpper : ℝ) ≤ C := by
    rw [svRawPeriodicReceipt_tailConst]; push_cast; exact hC
  have hdel := svRawPeriodicReceipt.delivers_average (C := C)
    (by push_cast; exact hε) hC' hT1 (by push_cast; exact hTb)
  rw [svRawTable_toStochasticGame_eq, svRawPeriodicReceipt_target_eq,
    svRawPeriodicReceipt_profile_eq] at hdel
  exact hdel

/-- **Constructive P0 Raw Discounted Theorem (`solanVieille2002`):**
Replaces existential `∃ l₀` with explicit `l ≤ (ε - 128 / 6475) / C` (for any `C ≥ 2196 / 1225`,
including `C_stage_g0(4) = 5504 / 259` and `C_cycle(4) = 330752 / 6475`). -/
theorem solanVieille2002_delivers_discounted_explicit {C ε : ℝ}
    (hC : (2196 / 1225 : ℝ) ≤ C) (hε : (128 / 6475 : ℝ) < ε)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hlbound : l ≤ (ε - 128 / 6475) / C) :
    solanVieille2002.Delivers (fun x => discounted x l) svTargetPayoff ε periodTwoProfile := by
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hlC : l * C ≤ ε - ((128 / 6475 : ℚ) : ℝ) := by
    push_cast
    exact (le_div_iff₀ hCpos).mp hlbound
  have hC' : (totalTailConst svRawTable (by decide : 0 < 2)
      svPeriodTwoProfile svRawUpper : ℝ) ≤ C := by
    rw [svRawPeriodicReceipt_tailConst]; push_cast; exact hC
  have hdel := svRawPeriodicReceipt.delivers_discounted (C := C)
    (by push_cast; exact hε) hC' hl0 hl1 hlC
  rw [svRawTable_toStochasticGame_eq, svRawPeriodicReceipt_target_eq,
    svRawPeriodicReceipt_profile_eq] at hdel
  exact hdel

/-- **Constructive P0 Rescaled (`B = 1`) Cesàro Theorem (`solanVieille2002Scaled`):**
Valid for any `C ≥ 549 / 1225`, explicitly covering both `C_stage_g0 = 34400 / 6475` and
`C_cycle = 82688 / 6475` from `docs/worked_examples/SV02_CONVERGENCE_THRESHOLDS.md`. -/
theorem solanVieille2002Scaled_delivers_average_explicit {C ε : ℝ}
    (hC : (549 / 1225 : ℝ) ≤ C) (hε : (32 / 6475 : ℝ) < ε) {T : ℕ}
    (hT : cesaroHorizonN C (32 / 6475) ε ≤ T) :
    solanVieille2002Scaled.Delivers (fun x => average x T) svScaledTargetPayoff ε
      periodTwoProfile := by
  have hC4 : (2196 / 1225 : ℝ) ≤ 4 * C := by linarith
  have hε4 : (128 / 6475 : ℝ) < 4 * ε := by linarith
  have hratio : (4 * C) / (4 * ε - 128 / 6475) = C / (ε - 32 / 6475) := by
    have h4 : 4 * ε - 128 / 6475 = 4 * (ε - 32 / 6475) := by ring
    rw [h4, mul_div_mul_left _ _ (by norm_num)]
  have hT4 : cesaroHorizonN (4 * C) (128 / 6475) (4 * ε) ≤ T := by
    unfold cesaroHorizonN at hT ⊢
    rw [hratio]
    exact hT
  have hraw := solanVieille2002_delivers_average_explicit hC4 hε4 hT4
  have hsc := solanVieille2002.delivers_scale_average (by norm_num : (0 : ℝ) < 1 / 4) hraw
  have heps : (1 / 4 : ℝ) * (4 * ε) = ε := by ring
  rw [heps] at hsc
  exact hsc

/-- **Constructive P0 Rescaled (`B = 1`) Discounted Theorem (`solanVieille2002Scaled`):**
Valid for any `C ≥ 549 / 1225` (including `C_stage_g0 = 34400 / 6475` and
`C_cycle = 82688 / 6475`) and every `0 < l < 1` with `l ≤ (ε - 32 / 6475) / C`. -/
theorem solanVieille2002Scaled_delivers_discounted_explicit {C ε : ℝ}
    (hC : (549 / 1225 : ℝ) ≤ C) (hε : (32 / 6475 : ℝ) < ε)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hlbound : l ≤ (ε - 32 / 6475) / C) :
    solanVieille2002Scaled.Delivers (fun x => discounted x l) svScaledTargetPayoff ε
      periodTwoProfile := by
  have hC4 : (2196 / 1225 : ℝ) ≤ 4 * C := by linarith
  have hε4 : (128 / 6475 : ℝ) < 4 * ε := by linarith
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hlb4 : l ≤ (4 * ε - 128 / 6475) / (4 * C) := by
    have hEq : (4 * ε - 128 / 6475) / (4 * C) = (ε - 32 / 6475) / C := by
      have hne : C ≠ 0 := ne_of_gt hCpos
      field_simp [hne]
      ring
    rwa [hEq]
  have hraw := solanVieille2002_delivers_discounted_explicit hC4 hε4 hl0 hl1 hlb4
  have hsc := solanVieille2002.delivers_scale_discounted (by norm_num : (0 : ℝ) < 1 / 4) hraw
  have heps : (1 / 4 : ℝ) * (4 * ε) = ε := by ring
  rw [heps] at hsc
  exact hsc

/-- Concrete instantiation at `C_cycle = 82688 / 6475` matching the Phase 3 worked example:
explicit `T₀(ε)` and `l₀(ε)` deliver both Cesàro and discounted `ε`-equilibrium on
`solanVieille2002Scaled` for every `ε > 32 / 6475`. -/
theorem solanVieille2002Scaled_delivers_at_C_cycle {ε : ℝ} (hε : (32 / 6475 : ℝ) < ε) :
    (∀ T : ℕ, cesaroHorizonN (82688 / 6475) (32 / 6475) ε ≤ T →
      solanVieille2002Scaled.Delivers (fun x => average x T) svScaledTargetPayoff ε
        periodTwoProfile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ (ε - 32 / 6475) / (82688 / 6475) →
      solanVieille2002Scaled.Delivers (fun x => discounted x l) svScaledTargetPayoff ε
        periodTwoProfile) :=
  ⟨fun _ hT => solanVieille2002Scaled_delivers_average_explicit (by norm_num) hε hT,
   fun _ hl0 hl1 hlb => solanVieille2002Scaled_delivers_discounted_explicit (by norm_num) hε
     hl0 hl1 hlb⟩

/-- Concrete instantiation at `C_stage_g0 = 34400 / 6475` (`58.4%` tighter than `C_cycle`):
explicit `T₀(ε)` and `l₀(ε)` deliver both Cesàro and discounted `ε`-equilibrium on
`solanVieille2002Scaled` for every `ε > 32 / 6475`. -/
theorem solanVieille2002Scaled_delivers_at_C_stage_g0 {ε : ℝ} (hε : (32 / 6475 : ℝ) < ε) :
    (∀ T : ℕ, cesaroHorizonN (34400 / 6475) (32 / 6475) ε ≤ T →
      solanVieille2002Scaled.Delivers (fun x => average x T) svScaledTargetPayoff ε
        periodTwoProfile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ (ε - 32 / 6475) / (34400 / 6475) →
      solanVieille2002Scaled.Delivers (fun x => discounted x l) svScaledTargetPayoff ε
        periodTwoProfile) :=
  ⟨fun _ hT => solanVieille2002Scaled_delivers_average_explicit (by norm_num) hε hT,
   fun _ hl0 hl1 hlb => solanVieille2002Scaled_delivers_discounted_explicit (by norm_num) hε
     hl0 hl1 hlb⟩

/-! ## Section 4: Constructive Bounds for Refined `(1/4, 4/15)` & Period-3 Witnesses -/

/-- Exact rational tail constant of the refined `(1/4, 4/15)` raw receipt is at most `2`. -/
theorem svRefinedRawPeriodicReceipt_tailConst_le_two :
    totalTailConst svRawTable (by decide : 0 < 2) svRefinedProfile svRefinedRawUpper ≤ 2 := by
  decide +kernel

/-- Constructive Cesàro and discounted delivery for the refined Solan--Vieille `(1/4, 4/15)`
profile on `solanVieille2002` at every `ε > 1 / 93` (nearly 2× tighter than `128 / 6475`). -/
theorem solanVieille2002_refined_delivers_explicit {ε : ℝ} (hε : (1 / 93 : ℝ) < ε) :
    (∀ T : ℕ, cesaroHorizonN 2 (1 / 93) ε ≤ T →
      solanVieille2002.Delivers (fun x => average x T)
        (periodicTargetPayoff svRawTable (by decide : 0 < 2) svRefinedProfile)
        ε svRefinedRawPeriodicReceipt.profile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ (ε - 1 / 93) / 2 →
      solanVieille2002.Delivers (fun x => discounted x l)
        (periodicTargetPayoff svRawTable (by decide : 0 < 2) svRefinedProfile)
        ε svRefinedRawPeriodicReceipt.profile) := by
  have hC : (totalTailConst svRawTable (by decide : 0 < 2)
      svRefinedProfile svRefinedRawUpper : ℝ) ≤ 2 := by
    exact_mod_cast svRefinedRawPeriodicReceipt_tailConst_le_two
  constructor
  · intro T hT
    obtain ⟨hT1, hTb⟩ := cesaroHorizonN_spec hε hT
    have hdel := svRefinedRawPeriodicReceipt.delivers_average (C := 2)
      (by push_cast; exact hε) hC hT1 (by push_cast; exact hTb)
    rwa [svRawTable_toStochasticGame_eq] at hdel
  · intro l hl0 hl1 hlb
    have hlC : l * 2 ≤ ε - ((1 / 93 : ℚ) : ℝ) := by
      push_cast; linarith
    have hdel := svRefinedRawPeriodicReceipt.delivers_discounted (C := 2)
      (by push_cast; exact hε) hC hl0 hl1 hlC
    rwa [svRawTable_toStochasticGame_eq] at hdel

/-- Constructive Cesàro and discounted delivery for the cyclic 3-player period-3 quitting game
witness (`cyclicThreePlayerTable`) at **every** `ε > 0` with explicit horizon
`T ≥ max 1 ⌈2 / ε⌉` and discount step `0 < l ≤ ε / 2`. -/
theorem cyclicThreePlayer_delivers_explicit {ε : ℝ} (hε : 0 < ε) :
    (∀ T : ℕ, cesaroHorizonN 2 0 ε ≤ T →
      (tableToStochasticGame cyclicThreePlayerTable).Delivers (fun x => average x T)
        (periodicTargetPayoff cyclicThreePlayerTable (by decide : 0 < 3) cyclicThreePlayerProfile)
        ε cyclicThreePlayerReceipt.profile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ ε / 2 →
      (tableToStochasticGame cyclicThreePlayerTable).Delivers (fun x => discounted x l)
        (periodicTargetPayoff cyclicThreePlayerTable (by decide : 0 < 3) cyclicThreePlayerProfile)
        ε cyclicThreePlayerReceipt.profile) := by
  have hC : (totalTailConst cyclicThreePlayerTable (by decide : 0 < 3)
      cyclicThreePlayerProfile cyclicThreePlayerUpper : ℝ) ≤ 2 := by
    rw [cyclicThreePlayerReceipt_tailConst]; norm_num
  constructor
  · intro T hT
    obtain ⟨hT1, hTb⟩ := cesaroHorizonN_spec hε hT
    exact cyclicThreePlayerReceipt.delivers_average (C := 2)
      (by push_cast; exact hε) hC hT1 (by push_cast; simpa using hTb)
  · intro l hl0 hl1 hlb
    exact cyclicThreePlayerReceipt.delivers_discounted (C := 2)
      (by push_cast; exact hε) hC hl0 hl1 (by push_cast; linarith)

end Uniform.Phase7

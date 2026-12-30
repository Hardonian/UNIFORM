/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Audit.RationalCertificate
public import Uniform.MathEconLib991BellmanBridge
public import Uniform.Cardozo.AbsorbingModel

/-!
# General Period-`p` Proof-Carrying Certificate Checker & Semantic Bridge (Phase 7 P1)

Generalizes `Uniform.Audit.RationalCertificate.PeriodTwoReceipt` from period `2` to arbitrary
period `p ≥ 1` (`Fin p → Fin n → ℚ`) for finite `n`-player quitting games (`QuittingTable n`),
and connects every verified `PeriodicReceipt` directly to `Uniform.MathEconLib991.Game.Delivers`
for **both** finite-horizon Cesàro averages and normalized discounted sums against **all**
arbitrary history-dependent behavioral deviations via `MathEconLib991BellmanBridge`.

## Key Components

1. **Computable Period-`p` Evaluators (`List.finRange`, zero `Finset`):**
   `nextPhase`, `cycleSurvival`, `cycleReward`, `periodicValue`, `expectedTime`,
   `onTailCoeff`, `onTailConst`, `offTailConst`, and `totalTailConst`.
2. **Linear-Size Bellman Superharmonic Certificate Checker (`verifyPeriodicCert`):**
   Checks probability validity, strict on-path cycle absorption, opponent absorption or
   continuation domination, one-step Bellman superharmonicity for a witness table
   `U : Fin n → Fin p → ℚ` (requiring only `2 * n * p` rational inequalities rather than
   `n * 2 ^ p`), and regret bounds `U i φ - periodicValue i φ ≤ eps`, emitting a
   proof-carrying `PeriodicReceipt`.
3. **Full Semantic Bridge (`PeriodicReceipt.delivers_average` & `delivers_discounted`):**
   Constructs the `n`-player `QuittingGame (Fin n)` via `finMaskEquiv n : (Fin n → Bool) ≃
   Fin (2 ^ n)`, proves exact constructive on-path and off-path Cesàro and discounted tail
   bounds (routing off-path discounted bounds through `Game.onePlayerMDP` and
   `Game.discounted_le_of_bellman_superharmonic`), and delivers explicit rational thresholds
   `T₀(ε)` and `l₀(ε)` with zero existential quantifiers.
4. **Concrete Kernel-Verified Witnesses (`decide +kernel`):**
   - Solan--Vieille (2002/2003) `(1/4, 1/4)` raw (`128 / 6475`) and rescaled (`32 / 6475`),
   - Solan--Vieille (2002/2003) refined `(1/4, 4/15)` raw (`1 / 93`) and rescaled (`1 / 372`),
   - A genuine cyclic 3-player period-3 (`p = 3`) quitting game witness with exact `0` regret
     and non-constant phase values `(2, 2, 1)`.
-/

@[expose] public section

open Finset
open Uniform.Audit.RationalCertificate
open Uniform.MathEconLib991
open Uniform.CardozoAbsorbing2026
open Uniform.Cardozo

namespace Uniform.Phase7

/-! ## Section 1: List-to-Finset Bridges & General `n`-Bit Mask Equivalence -/

/-- `listSum` over `(List.finRange m).map f` equals the `Finset.univ` sum. -/
lemma listSum_finRange {m : ℕ} (f : Fin m → ℚ) :
    listSum ((List.finRange m).map f) = ∑ i : Fin m, f i := by
  have hgen : ∀ l : List (Fin m), listSum (l.map f) = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, listSum, List.sum_cons, ih]
  rw [hgen, ← Fin.sum_univ_def]

/-- `listProd` over `(List.finRange m).map f` equals the `Finset.univ` product. -/
lemma listProd_finRange {m : ℕ} (f : Fin m → ℚ) :
    listProd ((List.finRange m).map f) = ∏ i : Fin m, f i := by
  have hgen : ∀ l : List (Fin m), listProd (l.map f) = (l.map f).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, listProd, List.prod_cons, ih]
  rw [hgen, ← Fin.prod_univ_def]

/-- Value of the `n`-bit quitting mask associated with a boolean action vector. -/
def bitsToNat : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (fun j => b j.succ)

lemma bitsToNat_lt : ∀ {n : ℕ} (b : Fin n → Bool), bitsToNat b < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, b => by
    have ih := bitsToNat_lt (fun j : Fin n => b j.succ)
    change (if b 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin n => b j.succ) < 2 ^ (n + 1)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    cases b 0 <;> simp <;> omega

lemma bitsToNat_eq_zero_iff : ∀ {n : ℕ} (b : Fin n → Bool),
    bitsToNat b = 0 ↔ ∀ i : Fin n, b i = false
  | 0, b => by simp [bitsToNat]
  | n + 1, b => by
    constructor
    · intro h i
      change (if b 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin n => b j.succ) = 0 at h
      have h0 : b 0 = false := by
        cases hb : b 0
        · rfl
        · rw [hb] at h; simp at h
      have htail : bitsToNat (fun j : Fin n => b j.succ) = 0 := by
        rw [h0] at h
        omega
      have hrest := (bitsToNat_eq_zero_iff (fun j : Fin n => b j.succ)).mp htail
      exact Fin.cases h0 hrest i
    · intro hall
      change (if b 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin n => b j.succ) = 0
      have h0 : b 0 = false := hall 0
      have htail : bitsToNat (fun j : Fin n => b j.succ) = 0 :=
        (bitsToNat_eq_zero_iff (fun j : Fin n => b j.succ)).mpr (fun j => hall j.succ)
      simp [h0, htail]

lemma bitsToNat_bit : ∀ {n : ℕ} (b : Fin n → Bool) (i : Fin n),
    decide ((bitsToNat b / 2 ^ i.val) % 2 = 1) = b i
  | 0, _, i => Fin.elim0 i
  | n + 1, b, i => by
    refine Fin.cases ?_ ?_ i
    · change decide (((if b 0 then 1 else 0) +
        2 * bitsToNat (fun j : Fin n => b j.succ)) / 2 ^ 0 % 2 = 1) = b 0
      cases b 0 <;> simp
    · intro j
      have hdiv : bitsToNat b / 2 = bitsToNat (fun k : Fin n => b k.succ) := by
        change ((if b 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin n => b k.succ)) / 2 =
          bitsToNat (fun k : Fin n => b k.succ)
        cases b 0
        · simp
        · simp; omega
      have hpow : 2 ^ j.succ.val = 2 * 2 ^ j.val := by
        simp [Fin.val_succ, pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      exact bitsToNat_bit (fun k : Fin n => b k.succ) j

lemma bitsToNat_of_nat : ∀ {n : ℕ} (m : ℕ), m < 2 ^ n →
    bitsToNat (fun i : Fin n => decide ((m / 2 ^ i.val) % 2 = 1)) = m
  | 0, m, hm => by
    simp at hm
    simp [bitsToNat, hm]
  | n + 1, m, hm => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hhalf : m / 2 < 2 ^ n := by omega
    have ih := bitsToNat_of_nat (n := n) (m / 2) hhalf
    change (if decide ((m / 2 ^ 0) % 2 = 1) then 1 else 0) +
      2 * bitsToNat (fun j : Fin n => decide ((m / 2 ^ j.succ.val) % 2 = 1)) = m
    have hfun : (fun j : Fin n => decide ((m / 2 ^ j.succ.val) % 2 = 1)) =
        (fun j : Fin n => decide (((m / 2) / 2 ^ j.val) % 2 = 1)) := by
      funext j
      have hp : 2 ^ j.succ.val = 2 * 2 ^ j.val := by simp [Fin.val_succ, pow_succ']
      rw [hp, ← Nat.div_div_eq_div_mul]
    rw [hfun, ih]
    simp only [pow_zero, Nat.div_one]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Canonical equivalence between joint binary quitting actions `Fin n → Bool` and
`n`-bit masks `Fin (2 ^ n)`. -/
def finMaskEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun m := fun i => maskBit m i
  left_inv b := funext fun i => bitsToNat_bit b i
  right_inv m := Fin.ext (bitsToNat_of_nat m.val m.isLt)

@[simp]
lemma maskBit_finMaskEquiv {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    maskBit (finMaskEquiv n b) i = b i :=
  bitsToNat_bit b i

lemma finMaskEquiv_val_eq_zero_iff {n : ℕ} (b : Fin n → Bool) :
    (finMaskEquiv n b).val = 0 ↔ ∀ i : Fin n, b i = false :=
  bitsToNat_eq_zero_iff b

lemma finMaskEquiv_eq_zero_iff {n : ℕ} (b : Fin n → Bool) :
    finMaskEquiv n b = ⟨0, pow_pos (by decide) n⟩ ↔ ∀ i : Fin n, b i = false := by
  constructor
  · intro h
    exact (finMaskEquiv_val_eq_zero_iff b).mp (congrArg Fin.val h)
  · intro h
    exact Fin.ext ((finMaskEquiv_val_eq_zero_iff b).mpr h)

lemma weight_zero_eq_survival {n : ℕ} (q : Fin n → ℚ) :
    weight q ⟨0, pow_pos (by decide) n⟩ = survival q := by
  unfold weight survival
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [maskBit]

lemma survival_nonneg {n : ℕ} {q : Fin n → ℚ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    0 ≤ survival q := by
  rw [survival, listProd_finRange]
  exact Finset.prod_nonneg fun i _ => by linarith [(hq i).2]

lemma survival_le_one {n : ℕ} {q : Fin n → ℚ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    survival q ≤ 1 := by
  rw [survival, listProd_finRange]
  have hgen : ∀ s : Finset (Fin n),
      0 ≤ ∏ i ∈ s, (1 - q i) ∧ ∏ i ∈ s, (1 - q i) ≤ 1 := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ 1 - q a := by linarith [(hq a).2]
      have ha1 : 1 - q a ≤ 1 := by linarith [(hq a).1]
      exact ⟨mul_nonneg ha0 ih.1, by nlinarith⟩
  exact (hgen Finset.univ).2

lemma setPlayer_valid {n : ℕ} {q : Fin n → ℚ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (i : Fin n) (a : Bool) : ∀ j, 0 ≤ setPlayer q i a j ∧ setPlayer q i a j ≤ 1 := by
  intro j
  unfold setPlayer
  split_ifs <;> simp [hq j]

lemma survival_setPlayer_true {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    survival (setPlayer q i true) = 0 := by
  rw [survival, listProd_finRange]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [setPlayer])

/-! ## Section 2: Computable Period-`p` Evaluators & Exact Recurrences -/

/-- Advance phase `φ : Fin p` by one step modulo `p` (for `0 < p`). -/
def nextPhase {p : ℕ} (hp : 0 < p) (φ : Fin p) : Fin p :=
  ⟨(φ.val + 1) % p, Nat.mod_lt _ hp⟩

/-- Shift phase `φ : Fin p` forward by `k : ℕ` steps modulo `p`. -/
def shiftPhase {p : ℕ} (hp : 0 < p) (φ : Fin p) (k : ℕ) : Fin p :=
  ⟨(φ.val + k) % p, Nat.mod_lt _ hp⟩

@[simp]
lemma shiftPhase_zero {p : ℕ} (hp : 0 < p) (φ : Fin p) :
    shiftPhase hp φ 0 = φ := by
  apply Fin.ext
  simp [shiftPhase, Nat.mod_eq_of_lt φ.isLt]

@[simp]
lemma shiftPhase_period {p : ℕ} (hp : 0 < p) (φ : Fin p) :
    shiftPhase hp φ p = φ := by
  apply Fin.ext
  simp [shiftPhase, Nat.mod_eq_of_lt φ.isLt]

lemma shiftPhase_nextPhase {p : ℕ} (hp : 0 < p) (φ : Fin p) (k : ℕ) :
    shiftPhase hp (nextPhase hp φ) k = shiftPhase hp φ (k + 1) := by
  apply Fin.ext
  simp only [shiftPhase, nextPhase]
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- `k`-step survival product starting from phase `φ`. -/
def prodSurvAux {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ) (φ : Fin p) : ℕ → ℚ
  | 0 => 1
  | k + 1 => survival (q φ) * prodSurvAux hp q (nextPhase hp φ) k

/-- Full `p`-stage cycle survival probability `∏ φ : Fin p, survival (q φ)`. -/
def cycleSurvival {n p : ℕ} (q : Fin p → Fin n → ℚ) : ℚ :=
  listProd ((List.finRange p).map fun φ => survival (q φ))

/-- `k`-step unnormalized expected absorbing reward starting from phase `φ`. -/
def cycleRewardAux {n p : ℕ} (G : QuittingTable n) (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (i : Fin n) (φ : Fin p) : ℕ → ℚ
  | 0 => 0
  | k + 1 => stageReward G (q φ) i + survival (q φ) * cycleRewardAux G hp q i (nextPhase hp φ) k

/-- Full `p`-stage cycle absorbing reward starting from phase `φ`. -/
def cycleReward {n p : ℕ} (G : QuittingTable n) (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (i : Fin n) (φ : Fin p) : ℚ :=
  cycleRewardAux G hp q i φ p

/-- Exact rational limiting payoff from phase `φ` under period-`p` profile `q`. -/
def periodicValue {n p : ℕ} (G : QuittingTable n) (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (i : Fin n) (φ : Fin p) : ℚ :=
  cycleReward G hp q i φ / (1 - cycleSurvival q)

/-- `k`-step unnormalized expected survival count starting from phase `φ`. -/
def cycleTimeAux {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ) (φ : Fin p) : ℕ → ℚ
  | 0 => 0
  | k + 1 => 1 + survival (q φ) * cycleTimeAux hp q (nextPhase hp φ) k

/-- Exact rational expected number of live stages until absorption from phase `φ`. -/
def expectedTime {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ) (φ : Fin p) : ℚ :=
  cycleTimeAux hp q φ p / (1 - cycleSurvival q)

/-- Exact rational on-path tail multiplier `e_on(φ) = survival(q φ) * expectedTime(φ + 1)`. -/
def onTailCoeff {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ) (φ : Fin p) : ℚ :=
  survival (q φ) * expectedTime hp q (nextPhase hp φ)

/-- Opponent-only periodic profile when player `i` plays always-continue (`false`). -/
def stayProfile {n p : ℕ} (q : Fin p → Fin n → ℚ) (i : Fin n) : Fin p → Fin n → ℚ :=
  fun φ => setPlayer (q φ) i false

/-- Shift equivalence `j ↦ (φ + j) mod p` on `Fin p`. -/
def shiftEquiv {p : ℕ} (hp : 0 < p) (φ : Fin p) : Fin p ≃ Fin p where
  toFun j := shiftPhase hp φ j.val
  invFun ψ := ⟨(ψ.val + p - φ.val) % p, Nat.mod_lt _ hp⟩
  left_inv j := by
    apply Fin.ext
    dsimp only [shiftPhase]
    have h1 : (φ.val + j.val) % p + p - φ.val =
        ((φ.val + j.val) % p + (p - φ.val)) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : φ.val + j.val + (p - φ.val) = j.val + p := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv ψ := by
    apply Fin.ext
    dsimp only [shiftPhase]
    rw [Nat.add_mod_mod]
    have h1 : φ.val + (ψ.val + p - φ.val) = ψ.val + p := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ψ.isLt]

lemma prodSurvAux_eq_prod {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (φ : Fin p) (k : ℕ) :
    prodSurvAux hp q φ k = ∏ j : Fin k, survival (q (shiftPhase hp φ j.val)) := by
  induction k generalizing φ with
  | zero => simp [prodSurvAux]
  | succ k ih =>
    rw [prodSurvAux, Fin.prod_univ_succ, ih (nextPhase hp φ)]
    simp only [Fin.val_zero, shiftPhase_zero]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [shiftPhase_nextPhase]
    rfl

lemma prodSurvAux_period {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ) (φ : Fin p) :
    prodSurvAux hp q φ p = cycleSurvival q := by
  rw [prodSurvAux_eq_prod, cycleSurvival, listProd_finRange]
  exact Equiv.prod_comp (shiftEquiv hp φ) (fun ψ => survival (q ψ))

lemma cycleRewardAux_succ_right {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (i : Fin n) (φ : Fin p) (k : ℕ) :
    cycleRewardAux G hp q i φ (k + 1) =
      cycleRewardAux G hp q i φ k +
        prodSurvAux hp q φ k * stageReward G (q (shiftPhase hp φ k)) i := by
  induction k generalizing φ with
  | zero =>
    simp [cycleRewardAux, prodSurvAux]
  | succ k ih =>
    calc cycleRewardAux G hp q i φ (k + 2)
        = stageReward G (q φ) i +
            survival (q φ) * cycleRewardAux G hp q i (nextPhase hp φ) (k + 1) := rfl
      _ = stageReward G (q φ) i +
            survival (q φ) * (cycleRewardAux G hp q i (nextPhase hp φ) k +
              prodSurvAux hp q (nextPhase hp φ) k *
                stageReward G (q (shiftPhase hp (nextPhase hp φ) k)) i) := by
            rw [ih (nextPhase hp φ)]
      _ = (stageReward G (q φ) i +
            survival (q φ) * cycleRewardAux G hp q i (nextPhase hp φ) k) +
            (survival (q φ) * prodSurvAux hp q (nextPhase hp φ) k) *
              stageReward G (q (shiftPhase hp φ (k + 1))) i := by
            rw [shiftPhase_nextPhase]; ring
      _ = cycleRewardAux G hp q i φ (k + 1) +
            prodSurvAux hp q φ (k + 1) * stageReward G (q (shiftPhase hp φ (k + 1))) i := rfl

/-- Exact one-step Bellman identity for `periodicValue` at any period `p ≥ 1`. -/
theorem periodicValue_step {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (hsurv : cycleSurvival q < 1) (i : Fin n) (φ : Fin p) :
    stageReward G (q φ) i + survival (q φ) * periodicValue G hp q i (nextPhase hp φ) =
      periodicValue G hp q i φ := by
  have hden : 1 - cycleSurvival q ≠ 0 := by linarith
  have hcyc : stageReward G (q φ) i + survival (q φ) * cycleReward G hp q i (nextPhase hp φ) =
      cycleReward G hp q i φ + cycleSurvival q * stageReward G (q φ) i := by
    have h1 : stageReward G (q φ) i + survival (q φ) * cycleReward G hp q i (nextPhase hp φ) =
        cycleRewardAux G hp q i φ (p + 1) := rfl
    rw [h1, cycleRewardAux_succ_right, prodSurvAux_period, shiftPhase_period]
    rfl
  unfold periodicValue
  field_simp [hden]
  linarith

lemma cycleTimeAux_succ_right {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (φ : Fin p) (k : ℕ) :
    cycleTimeAux hp q φ (k + 1) = cycleTimeAux hp q φ k + prodSurvAux hp q φ k := by
  induction k generalizing φ with
  | zero => simp [cycleTimeAux, prodSurvAux]
  | succ k ih =>
    calc cycleTimeAux hp q φ (k + 2)
        = 1 + survival (q φ) * cycleTimeAux hp q (nextPhase hp φ) (k + 1) := rfl
      _ = 1 + survival (q φ) * (cycleTimeAux hp q (nextPhase hp φ) k +
            prodSurvAux hp q (nextPhase hp φ) k) := by rw [ih (nextPhase hp φ)]
      _ = (1 + survival (q φ) * cycleTimeAux hp q (nextPhase hp φ) k) +
            survival (q φ) * prodSurvAux hp q (nextPhase hp φ) k := by ring
      _ = cycleTimeAux hp q φ (k + 1) + prodSurvAux hp q φ (k + 1) := rfl

lemma cycleTimeAux_nonneg {n p : ℕ} (hp : 0 < p) {q : Fin p → Fin n → ℚ}
    (hq : ∀ ψ j, 0 ≤ q ψ j ∧ q ψ j ≤ 1) (φ : Fin p) (k : ℕ) :
    0 ≤ cycleTimeAux hp q φ k := by
  induction k generalizing φ with
  | zero => simp [cycleTimeAux]
  | succ k ih =>
    unfold cycleTimeAux
    have hs : 0 ≤ survival (q φ) := survival_nonneg (hq φ)
    linarith [mul_nonneg hs (ih (nextPhase hp φ))]

/-- Exact one-step recurrence for expected survival time: `1 + s(φ) * τ(φ + 1) = τ(φ)`. -/
theorem expectedTime_step {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (hsurv : cycleSurvival q < 1) (φ : Fin p) :
    1 + survival (q φ) * expectedTime hp q (nextPhase hp φ) = expectedTime hp q φ := by
  have hden : 1 - cycleSurvival q ≠ 0 := by linarith
  have hcyc : 1 + survival (q φ) * cycleTimeAux hp q (nextPhase hp φ) p =
      cycleTimeAux hp q φ p + cycleSurvival q := by
    have h1 : 1 + survival (q φ) * cycleTimeAux hp q (nextPhase hp φ) p =
        cycleTimeAux hp q φ (p + 1) := rfl
    rw [h1, cycleTimeAux_succ_right, prodSurvAux_period]
  unfold expectedTime
  field_simp [hden]
  linarith

lemma one_le_expectedTime {n p : ℕ} (hp : 0 < p) {q : Fin p → Fin n → ℚ}
    (hq : ∀ ψ j, 0 ≤ q ψ j ∧ q ψ j ≤ 1) (hsurv : cycleSurvival q < 1) (φ : Fin p) :
    1 ≤ expectedTime hp q φ := by
  rw [← expectedTime_step hp q hsurv φ]
  have hs : 0 ≤ survival (q φ) := survival_nonneg (hq φ)
  have ht : 0 ≤ expectedTime hp q (nextPhase hp φ) :=
    div_nonneg (cycleTimeAux_nonneg hp hq (nextPhase hp φ) p) (by linarith)
  linarith [mul_nonneg hs ht]

lemma onTailCoeff_nonneg {n p : ℕ} (hp : 0 < p) {q : Fin p → Fin n → ℚ}
    (hq : ∀ ψ j, 0 ≤ q ψ j ∧ q ψ j ≤ 1) (hsurv : cycleSurvival q < 1) (φ : Fin p) :
    0 ≤ onTailCoeff hp q φ := by
  unfold onTailCoeff
  exact mul_nonneg (survival_nonneg (hq φ))
    (le_trans zero_le_one (one_le_expectedTime hp hq hsurv (nextPhase hp φ)))

/-- Exact identity `s(φ) * (1 + onTailCoeff (φ + 1)) = onTailCoeff φ`. -/
lemma onTailCoeff_step {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (hsurv : cycleSurvival q < 1) (φ : Fin p) :
    survival (q φ) * (1 + onTailCoeff hp q (nextPhase hp φ)) = onTailCoeff hp q φ := by
  unfold onTailCoeff
  rw [expectedTime_step hp q hsurv (nextPhase hp φ)]

/-! ## Section 3: Computable Period-`p` Bellman Certificate Checker & Receipt -/

/-- Maximum on-path gap `max_φ |g_i - periodicValue i φ|` for player `i`. -/
def onPathGap {n p : ℕ} (G : QuittingTable n) (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (i : Fin n) : ℚ :=
  listMax 0 ((List.finRange p).map fun φ => |G.continuation i - periodicValue G hp q i φ|)

/-- Explicit rational on-path tail constant for player `i` starting at phase `0`. -/
def onTailConst {n p : ℕ} (G : QuittingTable n) (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (i : Fin n) : ℚ :=
  onPathGap G hp q i * onTailCoeff hp q ⟨0, hp⟩

/-- Maximum continuation excess `max_φ max(0, g_i - U i φ)` for player `i`. -/
def contExcess {n p : ℕ} (G : QuittingTable n) (U : Fin n → Fin p → ℚ) (i : Fin n) : ℚ :=
  listMax 0 ((List.finRange p).map fun φ => G.continuation i - U i φ)

/-- Explicit rational off-path tail constant for player `i` starting at phase `0`:
identically `0` whenever `∀ φ, G.continuation i ≤ U i φ`, and otherwise
`contExcess G U i * expectedTime hp (stayProfile q i) ⟨0, hp⟩`. -/
def offTailConst {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (U : Fin n → Fin p → ℚ) (i : Fin n) : ℚ :=
  if (List.finRange p).all (fun φ => decide (G.continuation i ≤ U i φ)) then 0
  else contExcess G U i * expectedTime hp (stayProfile q i) ⟨0, hp⟩

/-- Uniform explicit rational tail constant across all players `i : Fin n`. -/
def totalTailConst {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (U : Fin n → Fin p → ℚ) : ℚ :=
  listMax 0 ((List.finRange n).map fun i => onTailConst G hp q i + offTailConst G hp q U i)

/-- Decidable certificate checker for a finite `n`-player period-`p` quitting profile `q`
backed by a Bellman superharmonic witness table `U : Fin n → Fin p → ℚ`. -/
def verifyPeriodicCert {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (U : Fin n → Fin p → ℚ) (eps : ℚ) : Bool :=
  decide (0 ≤ eps) &&
  (List.finRange p).all (fun φ =>
    (List.finRange n).all fun i => decide (0 ≤ q φ i ∧ q φ i ≤ 1)) &&
  decide (cycleSurvival q < 1) &&
  (List.finRange n).all (fun i =>
    (List.finRange p).all (fun φ => decide (G.continuation i ≤ U i φ)) ||
      decide (cycleSurvival (stayProfile q i) < 1)) &&
  (List.finRange n).all (fun i =>
    (List.finRange p).all fun φ =>
      decide (stageReward G (setPlayer (q φ) i false) i +
          survival (setPlayer (q φ) i false) * U i (nextPhase hp φ) ≤ U i φ) &&
      decide (stageReward G (setPlayer (q φ) i true) i +
          survival (setPlayer (q φ) i true) * U i (nextPhase hp φ) ≤ U i φ)) &&
  (List.finRange n).all (fun i =>
    (List.finRange p).all fun φ =>
      decide (U i φ - periodicValue G hp q i φ ≤ eps))

/-- Proof-carrying receipt for a finite `n`-player period-`p` quitting-game `ε`-equilibrium. -/
structure PeriodicReceipt {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (U : Fin n → Fin p → ℚ) (eps : ℚ) where
  /-- Computed phase-indexed limiting payoff table. -/
  values : Fin n → Fin p → ℚ
  /-- Certified payoff table matches `periodicValue`. -/
  values_eq : values = periodicValue G hp q
  /-- Certified regret bound is nonnegative. -/
  eps_nonneg : 0 ≤ eps
  /-- Every phase quitting probability lies in `[0, 1]`. -/
  q_valid : ∀ (φ : Fin p) (i : Fin n), 0 ≤ q φ i ∧ q φ i ≤ 1
  /-- Full `p`-stage on-path survival probability is strictly below `1`. -/
  cycle_absorbs : cycleSurvival q < 1
  /-- Either continuation payoffs never exceed `U i φ` or opponents force absorption alone. -/
  cont_or_opp_absorbs : ∀ i : Fin n,
    (∀ φ : Fin p, G.continuation i ≤ U i φ) ∨ cycleSurvival (stayProfile q i) < 1
  /-- One-step Bellman superharmonicity holds for both pure actions `false` and `true`. -/
  bellman_super : ∀ (i : Fin n) (φ : Fin p) (a : Bool),
    stageReward G (setPlayer (q φ) i a) i +
      survival (setPlayer (q φ) i a) * U i (nextPhase hp φ) ≤ U i φ
  /-- Bellman upper bound `U i φ` exceeds `periodicValue` by at most `eps`. -/
  regret_le : ∀ (i : Fin n) (φ : Fin p), U i φ - periodicValue G hp q i φ ≤ eps

/-- Soundness theorem (`verifyPeriodicCert_sound`): passing `verifyPeriodicCert` emits a
kernel-verified `PeriodicReceipt`. -/
def emitPeriodicReceipt {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (h : verifyPeriodicCert G hp q U eps = true) :
    PeriodicReceipt G hp q U eps := by
  unfold verifyPeriodicCert at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨heps, hq⟩, hsurv⟩, hcont⟩, hbell⟩, hreg⟩ := h
  refine
    { values := periodicValue G hp q
      values_eq := rfl
      eps_nonneg := heps
      q_valid := fun φ i => hq φ (List.mem_finRange φ) i (List.mem_finRange i)
      cycle_absorbs := hsurv
      cont_or_opp_absorbs := fun i => ?_
      bellman_super := fun i φ a => ?_
      regret_le := fun i φ => hreg i (List.mem_finRange i) φ (List.mem_finRange φ) }
  · rcases hcont i (List.mem_finRange i) with hc | ho
    · exact Or.inl fun φ => hc φ (List.mem_finRange φ)
    · exact Or.inr ho
  · have hb := hbell i (List.mem_finRange i) φ (List.mem_finRange φ)
    cases a
    · exact hb.1
    · exact hb.2

/-- Nonnegativity of `onPathGap`. -/
lemma onPathGap_nonneg {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (i : Fin n) : 0 ≤ onPathGap G hp q i :=
  le_listMax_base 0 _

/-- Pointwise bound `|g_i - periodicValue i φ| ≤ onPathGap G hp q i`. -/
lemma abs_sub_periodicValue_le_onPathGap {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (i : Fin n) (φ : Fin p) :
    |G.continuation i - periodicValue G hp q i φ| ≤ onPathGap G hp q i :=
  mem_le_listMax (List.mem_map.mpr ⟨φ, List.mem_finRange φ, rfl⟩)

/-- Nonnegativity of `contExcess`. -/
lemma contExcess_nonneg {n p : ℕ} (G : QuittingTable n) (U : Fin n → Fin p → ℚ) (i : Fin n) :
    0 ≤ contExcess G U i :=
  le_listMax_base 0 _

/-- Pointwise bound `g_i - U i φ ≤ contExcess G U i`. -/
lemma sub_upper_le_contExcess {n p : ℕ} (G : QuittingTable n) (U : Fin n → Fin p → ℚ)
    (i : Fin n) (φ : Fin p) :
    G.continuation i - U i φ ≤ contExcess G U i :=
  mem_le_listMax (List.mem_map.mpr ⟨φ, List.mem_finRange φ, rfl⟩)

lemma PeriodicReceipt.onTailConst_nonneg {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n) :
    0 ≤ onTailConst G hp q i :=
  mul_nonneg (onPathGap_nonneg G hp q i) (onTailCoeff_nonneg hp r.q_valid r.cycle_absorbs ⟨0, hp⟩)

lemma PeriodicReceipt.offTailConst_nonneg {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n) :
    0 ≤ offTailConst G hp q U i := by
  unfold offTailConst
  split_ifs with hall
  · exact le_rfl
  · rcases r.cont_or_opp_absorbs i with hc | ho
    · exfalso
      apply hall
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact fun φ _ => hc φ
    · have hstay : ∀ ψ j, 0 ≤ stayProfile q i ψ j ∧ stayProfile q i ψ j ≤ 1 :=
        fun ψ => setPlayer_valid (r.q_valid ψ) i false
      exact mul_nonneg (contExcess_nonneg G U i)
        (le_trans zero_le_one (one_le_expectedTime hp hstay ho ⟨0, hp⟩))

lemma PeriodicReceipt.totalTailConst_nonneg {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (_r : PeriodicReceipt G hp q U eps) :
    0 ≤ totalTailConst G hp q U :=
  le_listMax_base 0 _

lemma PeriodicReceipt.player_tail_le_total {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (_r : PeriodicReceipt G hp q U eps) (i : Fin n) :
    onTailConst G hp q i + offTailConst G hp q U i ≤ totalTailConst G hp q U :=
  mem_le_listMax (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-! ### Positive Scaling Equivariance for `PeriodicReceipt` -/

lemma cycleRewardAux_scale {n p : ℕ} (G : QuittingTable n) (c : ℚ) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (i : Fin n) (φ : Fin p) (k : ℕ) :
    cycleRewardAux (G.scale c) hp q i φ k = c * cycleRewardAux G hp q i φ k := by
  induction k generalizing φ with
  | zero => simp [cycleRewardAux]
  | succ k ih =>
    simp only [cycleRewardAux, stageReward_scale, ih]
    ring

lemma periodicValue_scale {n p : ℕ} (G : QuittingTable n) (c : ℚ) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (i : Fin n) (φ : Fin p) :
    periodicValue (G.scale c) hp q i φ = c * periodicValue G hp q i φ := by
  unfold periodicValue cycleReward
  rw [cycleRewardAux_scale]
  ring

/-- Positive payoff scaling `c > 0` scales a verified `PeriodicReceipt` from `(U, eps)` to
`(c * U, c * eps)`. -/
def PeriodicReceipt.scale {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) {c : ℚ} (hc : 0 < c) :
    PeriodicReceipt (G.scale c) hp q (fun i φ => c * U i φ) (c * eps) where
  values i φ := c * r.values i φ
  values_eq := by
    funext i φ
    rw [r.values_eq, periodicValue_scale]
  eps_nonneg := mul_nonneg hc.le r.eps_nonneg
  q_valid := r.q_valid
  cycle_absorbs := r.cycle_absorbs
  cont_or_opp_absorbs i := by
    rcases r.cont_or_opp_absorbs i with h | h
    · exact Or.inl fun φ => mul_le_mul_of_nonneg_left (h φ) hc.le
    · exact Or.inr h
  bellman_super i φ a := by
    rw [stageReward_scale]
    have hb := r.bellman_super i φ a
    have hmul := mul_le_mul_of_nonneg_left hb hc.le
    linarith
  regret_le i φ := by
    rw [periodicValue_scale]
    have hr := r.regret_le i φ
    have hmul := mul_le_mul_of_nonneg_left hr hc.le
    linarith

/-! ## Section 4: Stochastic-Game Embedding & Periodic Behavioral Profile -/

/-- Convert a rational `QuittingTable n` into a `Uniform.MathEconLib991.QuittingGame (Fin n)`. -/
def tableToQuittingGame {n : ℕ} (G : QuittingTable n) : QuittingGame (Fin n) where
  continuation := G.continuation
  payoff b := G.payoff (finMaskEquiv n b)

/-- Convert a rational `QuittingTable n` into a `Uniform.MathEconLib991.Game`. -/
noncomputable def tableToStochasticGame {n : ℕ} (G : QuittingTable n) :
    Game (@quittingAction (Fin n)) :=
  (tableToQuittingGame G).toStochasticGame

/-- Every `tableToStochasticGame G` is an absorbing stochastic game at `none`. -/
theorem table_isAbsorbingGame {n : ℕ} (G : QuittingTable n) :
    IsAbsorbingGame (tableToStochasticGame G) none :=
  quittingGame_isAbsorbingGame (tableToQuittingGame G)

/-- Public phase readout `h ↦ h.length % p` for period-`p` profiles. -/
def periodicPhase {I S : Type} {A : S → I → Type} {p : ℕ} (hp : 0 < p) (h : History A) : Fin p :=
  ⟨h.length % p, Nat.mod_lt _ hp⟩

@[simp]
lemma periodicPhase_nil {I S : Type} {A : S → I → Type} {p : ℕ} (hp : 0 < p) :
    periodicPhase (A := A) hp [] = ⟨0, hp⟩ := by
  apply Fin.ext
  simp [periodicPhase]

lemma periodicPhase_cons {I S : Type} {A : S → I → Type} {p : ℕ} (hp : 0 < p)
    (st : Σ s, JointAction A s) (h : History A) :
    periodicPhase hp (st :: h) = nextPhase hp (periodicPhase hp h) := by
  apply Fin.ext
  simp only [periodicPhase, nextPhase, List.length_cons]
  exact (Nat.mod_add_mod h.length p 1).symm

/-- Phase-indexed `(QuittingState (Fin n) × Fin p)` behavioral profile for `q`. -/
noncomputable def periodicPhaseProfile {n p : ℕ} (q : Fin p → Fin n → ℚ)
    (hq : ∀ φ i, 0 ≤ q φ i ∧ q φ i ≤ 1) :
    Game.PhaseProfile (@quittingAction (Fin n)) (Fin p) := by
  classical
  exact fun i s φ =>
    match s with
    | none =>
      boolFinDist (q φ i : ℝ) (by exact_mod_cast (hq φ i).1) (by exact_mod_cast (hq φ i).2)
    | some _ => FinDist.pure ()

/-- History-dependent period-`p` behavioral profile lifted from `periodicPhaseProfile`. -/
noncomputable def periodicProfile {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (hq : ∀ φ i, 0 ≤ q φ i ∧ q φ i ≤ 1) : Profile (@quittingAction (Fin n)) :=
  (periodicPhaseProfile q hq).toProfile (periodicPhase hp)

/-- Behavioral profile associated with a verified `PeriodicReceipt`. -/
noncomputable def PeriodicReceipt.profile {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) : Profile (@quittingAction (Fin n)) :=
  periodicProfile hp q r.q_valid

/-- Extended statewise target payoff vector for a period-`p` quitting profile:
`periodicValue G hp q i ⟨0, hp⟩` at `none` and constant terminal payoffs on `some b`. -/
noncomputable def periodicTargetPayoff {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) : QuittingState (Fin n) → Fin n → ℝ :=
  extendPayoff (tableToStochasticGame G) none (fun i => (periodicValue G hp q i ⟨0, hp⟩ : ℝ))

/-! ## Section 5: Core Product-Law & One-Step Expectation Bridges -/

section SemanticBridge

/-- Joint PMF of `periodicProfile` at active state `none` equals `weight (q (periodicPhase))`. -/
lemma periodicProfile_jointLaw_pmf {n p : ℕ} (hp : 0 < p) (q : Fin p → Fin n → ℚ)
    (hq : ∀ φ i, 0 ≤ q φ i ∧ q φ i ≤ 1) (h : History (@quittingAction (Fin n)))
    (b : JointAction (@quittingAction (Fin n)) none) :
    (jointLaw (periodicProfile hp q hq) h none).pmf b =
      (weight (q (periodicPhase hp h)) (finMaskEquiv n fun j => b j) : ℝ) := by
  unfold jointLaw FinDist.productD weight
  rw [listProd_finRange]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbit : maskBit (finMaskEquiv n fun k => b k) j = (b j : Bool) :=
    maskBit_finMaskEquiv (fun k => b k) j
  rw [hbit]
  unfold periodicProfile Game.PhaseProfile.toProfile periodicPhaseProfile boolFinDist
  cases (b j : Bool) <;> simp

/-- Joint PMF in the reduced `(S × Fin p)` MDP matches `weight (setPlayer (q φ) i a)`. -/
lemma periodic_mdpJointLaw_pmf {n p : ℕ} (q : Fin p → Fin n → ℚ)
    (hq : ∀ φ j, 0 ≤ q φ j ∧ q φ j ≤ 1) (i : Fin n) (φ : Fin p)
    (a : quittingAction none i) (b : JointAction (@quittingAction (Fin n)) none) :
    (Game.mdpJointLaw ((periodicPhaseProfile q hq).opponents i) none φ a).pmf b =
      (weight (setPlayer (q φ) i a) (finMaskEquiv n fun j => b j) : ℝ) := by
  classical
  unfold Game.mdpJointLaw FinDist.productD weight
  rw [listProd_finRange]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbit : maskBit (finMaskEquiv n fun k => b k) j = (b j : Bool) :=
    maskBit_finMaskEquiv (fun k => b k) j
  rw [hbit]
  by_cases hj : j = i
  · subst hj
    simp only [↓reduceDIte, setPlayer, ↓reduceIte, FinDist.pure]
    cases (a : Bool) <;> cases (b j : Bool) <;> simp <;> rfl
  · simp only [hj, ↓reduceDIte, setPlayer, ↓reduceIte]
    unfold Game.PhaseProfile.opponents periodicPhaseProfile boolFinDist
    cases (b j : Bool) <;> simp

/-- Reindexing any mask-dependent expectation weighted by `weight q'` splits into
`stageReward` plus `survival * cont`. -/
lemma sum_weight_split {n : ℕ} (G : QuittingTable n) (q' : Fin n → ℚ) (i : Fin n) (cont : ℝ) :
    (∑ b : Fin n → Bool,
      (weight q' (finMaskEquiv n b) : ℝ) *
        (if (finMaskEquiv n b).val = 0 then cont
          else (G.payoff (finMaskEquiv n b) i : ℝ))) =
    (stageReward G q' i : ℝ) + (survival q' : ℝ) * cont := by
  rw [Equiv.sum_comp (finMaskEquiv n)
    (fun m : Fin (2 ^ n) =>
      (weight q' m : ℝ) * (if m.val = 0 then cont else (G.payoff m i : ℝ)))]
  have hsplit : ∀ m : Fin (2 ^ n),
      (weight q' m : ℝ) * (if m.val = 0 then cont else (G.payoff m i : ℝ)) =
      (if m.val = 0 then (0 : ℝ) else (weight q' m : ℝ) * (G.payoff m i : ℝ)) +
      (if m.val = 0 then (weight q' m : ℝ) * cont else 0) := by
    intro m; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · unfold stageReward
    rw [listSum_finRange]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · let m0 : Fin (2 ^ n) := ⟨0, pow_pos (by decide) n⟩
    rw [Finset.sum_eq_single m0]
    · simp only [m0, ↓reduceIte, weight_zero_eq_survival]
    · intro m _ hm
      have hne : m.val ≠ 0 := fun hv => hm (Fin.ext hv)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ m0) hnot

/-- Exact stage-0 expectation of `tableToStochasticGame G` under a `weight`-matching law. -/
lemma expect_stagePayoff_eq_of_pmf_weight {n : ℕ} (G : QuittingTable n) (q' : Fin n → ℚ)
    (d : FinDist (JointAction (@quittingAction (Fin n)) none))
    (hpmf : ∀ b, d.pmf b = (weight q' (finMaskEquiv n fun j => b j) : ℝ)) (i : Fin n) :
    d.expect (((tableToStochasticGame G).stageGame none).payoff i) =
      (stageReward G q' i : ℝ) + (survival q' : ℝ) * (G.continuation i : ℝ) := by
  classical
  unfold FinDist.expect
  have hcongr : ∀ b : JointAction (@quittingAction (Fin n)) none,
      d.pmf b * ((tableToStochasticGame G).stageGame none).payoff i b =
      (weight q' (finMaskEquiv n fun j => b j) : ℝ) *
        (if (finMaskEquiv n fun j => b j).val = 0 then (G.continuation i : ℝ)
          else (G.payoff (finMaskEquiv n fun j => b j) i : ℝ)) := by
    intro b
    let bVec : Fin n → Bool := fun j => b j
    rw [hpmf b]
    congr 1
    change ((tableToQuittingGame G).toStochasticGame.stageGame none).payoff i b = _
    rw [quitting_stagePayoff_none]
    by_cases h0 : (finMaskEquiv n bVec).val = 0
    · have hall := (finMaskEquiv_val_eq_zero_iff bVec).mp h0
      have hno : ¬ ∃ j : Fin n, (b j : Bool) = true := by
        rintro ⟨j, hj⟩; have := hall j; dsimp [bVec] at this; rw [this] at hj
        exact Bool.false_ne_true hj
      simp [bVec, h0, hno, tableToQuittingGame]
    · have hq : ∃ j : Fin n, (b j : Bool) = true := by
        by_contra hno
        apply h0
        rw [finMaskEquiv_val_eq_zero_iff]
        intro j
        cases hbj : (b j : Bool)
        · exact hbj
        · exact absurd ⟨j, hbj⟩ hno
      simp [bVec, h0, hq, tableToQuittingGame]
  rw [Finset.sum_congr rfl fun b _ => hcongr b]
  exact sum_weight_split G q' i (G.continuation i : ℝ)

/-- Exact next-stage decomposition `E[exitReward + stayProb * f(allFalse)] = stageReward +
survival * f(allFalse)` when the joint action PMF matches `weight q'`. -/
lemma expect_exitReward_add_stayProb_eq_of_pmf_weight {n : ℕ} (G : QuittingTable n)
    (q' : Fin n → ℚ) (d : FinDist (JointAction (@quittingAction (Fin n)) none))
    (hpmf : ∀ b, d.pmf b = (weight q' (finMaskEquiv n fun j => b j) : ℝ))
    (i : Fin n) (f : JointAction (@quittingAction (Fin n)) none → ℝ) :
    d.expect (fun b => exitReward (tableToStochasticGame G) none i b +
        stayProb (tableToStochasticGame G) none b * f b) =
      (stageReward G q' i : ℝ) +
        (survival q' : ℝ) * f (fun _ => (false : quittingAction none _)) := by
  classical
  unfold FinDist.expect
  let allF : JointAction (@quittingAction (Fin n)) none := fun _ => false
  have hcongr : ∀ b : JointAction (@quittingAction (Fin n)) none,
      d.pmf b * (exitReward (tableToStochasticGame G) none i b +
          stayProb (tableToStochasticGame G) none b * f b) =
      (weight q' (finMaskEquiv n fun j => b j) : ℝ) *
        (if (finMaskEquiv n fun j => b j).val = 0 then f allF
          else (G.payoff (finMaskEquiv n fun j => b j) i : ℝ)) := by
    intro b
    let bVec : Fin n → Bool := fun j => b j
    rw [hpmf b]
    congr 1
    have hex := quitting_exitReward_none (tableToQuittingGame G) i b
    have hst : stayProb (tableToQuittingGame G).toStochasticGame none b =
        1 - exitProb (tableToQuittingGame G).toStochasticGame none b := by
      have h1 := stayProb_add_exitProb (tableToQuittingGame G).toStochasticGame none b
      linarith
    have hexp := quitting_exitProb_none (tableToQuittingGame G) b
    change exitReward (tableToQuittingGame G).toStochasticGame none i b +
      stayProb (tableToQuittingGame G).toStochasticGame none b * f b = _
    rw [hex, hst, hexp]
    by_cases h0 : (finMaskEquiv n bVec).val = 0
    · have hall := (finMaskEquiv_val_eq_zero_iff bVec).mp h0
      have hno : ¬ ∃ j : Fin n, (b j : Bool) = true := by
        rintro ⟨j, hj⟩; have := hall j; dsimp [bVec] at this; rw [this] at hj
        exact Bool.false_ne_true hj
      have hb_eq : b = allF := funext fun j => hall j
      have h0' : (finMaskEquiv n fun j => b j).val = 0 := h0
      simp only [hno, ↓reduceIte, h0', zero_add, sub_zero, one_mul]
      rw [hb_eq]
    · have hq : ∃ j : Fin n, (b j : Bool) = true := by
        by_contra hno
        apply h0
        rw [finMaskEquiv_val_eq_zero_iff]
        intro j
        cases hbj : (b j : Bool)
        · exact hbj
        · exact absurd ⟨j, hbj⟩ hno
      have h0' : (finMaskEquiv n fun j => b j).val ≠ 0 := h0
      simp only [hq, ↓reduceIte, h0', sub_self, zero_mul, add_zero, tableToQuittingGame]
  rw [Finset.sum_congr rfl fun b _ => hcongr b]
  exact sum_weight_split G q' i (f allF)

/-! ## Section 6: Exact On-Path Cesàro & Discounted Convergence Bounds -/

/-- Phase invariance of `(tableToStochasticGame G).stage` under `periodicProfile`. -/
lemma periodicProfile_stage_phase_invariant {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (hq : ∀ φ i, 0 ≤ q φ i ∧ q φ i ≤ 1) (i : Fin n) (t : ℕ)
    {h₁ h₂ : History (@quittingAction (Fin n))}
    (hφ : periodicPhase hp h₁ = periodicPhase hp h₂) (s : QuittingState (Fin n)) :
    (tableToStochasticGame G).stage (periodicProfile hp q hq) i t h₁ s =
      (tableToStochasticGame G).stage (periodicProfile hp q hq) i t h₂ s := by
  induction t generalizing h₁ h₂ s with
  | zero =>
    unfold Game.stage
    have hjl : jointLaw (periodicProfile hp q hq) h₁ s =
        jointLaw (periodicProfile hp q hq) h₂ s := by
      unfold jointLaw
      congr 1; funext j
      simp [periodicProfile, Game.PhaseProfile.toProfile, hφ]
    rw [hjl]
  | succ t ih =>
    rw [Game.stage_succ, Game.stage_succ]
    have hjl : jointLaw (periodicProfile hp q hq) h₁ s =
        jointLaw (periodicProfile hp q hq) h₂ s := by
      unfold jointLaw
      congr 1; funext j
      simp [periodicProfile, Game.PhaseProfile.toProfile, hφ]
    rw [hjl]
    refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
    refine ih ?_ s'
    rw [periodicPhase_cons, periodicPhase_cons, hφ]

/-- Canonical dummy stage at `none` with all players continuing (`false`). -/
def allContinueStage (n : ℕ) : Σ s, JointAction (@quittingAction (Fin n)) s :=
  ⟨none, fun _ => (false : quittingAction none _)⟩

/-- Exact stage-0 on-path payoff at `(none, h)` under `periodicProfile`. -/
lemma periodicProfile_stage_zero {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (hq : ∀ φ j, 0 ≤ q φ j ∧ q φ j ≤ 1) (i : Fin n)
    (h : History (@quittingAction (Fin n))) :
    (tableToStochasticGame G).stage (periodicProfile hp q hq) i 0 h none =
      (stageReward G (q (periodicPhase hp h)) i : ℝ) +
        (survival (q (periodicPhase hp h)) : ℝ) * (G.continuation i : ℝ) :=
  expect_stagePayoff_eq_of_pmf_weight G (q (periodicPhase hp h))
    (jointLaw (periodicProfile hp q hq) h none)
    (periodicProfile_jointLaw_pmf hp q hq h) i

/-- Exact stage-`(t + 1)` on-path recurrence at `(none, h)` under `periodicProfile`. -/
lemma periodicProfile_stage_succ {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (hq : ∀ φ j, 0 ≤ q φ j ∧ q φ j ≤ 1) (i : Fin n) (t : ℕ)
    (h : History (@quittingAction (Fin n))) :
    (tableToStochasticGame G).stage (periodicProfile hp q hq) i (t + 1) h none =
      (stageReward G (q (periodicPhase hp h)) i : ℝ) +
        (survival (q (periodicPhase hp h)) : ℝ) *
          (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
            (allContinueStage n :: h) none := by
  rw [stage_succ_live_eq (table_isAbsorbingGame G)]
  exact expect_exitReward_add_stayProb_eq_of_pmf_weight G (q (periodicPhase hp h))
    (jointLaw (periodicProfile hp q hq) h none)
    (periodicProfile_jointLaw_pmf hp q hq h) i
    (fun b => (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
      (⟨none, b⟩ :: h) none)

/-- Canonical history of length `φ.val` attaining `periodicPhase hp (phaseHistory n φ) = φ`. -/
def phaseHistory (n : ℕ) {p : ℕ} (φ : Fin p) : History (@quittingAction (Fin n)) :=
  List.replicate φ.val (allContinueStage n)

lemma periodicPhase_phaseHistory {n p : ℕ} (hp : 0 < p) (φ : Fin p) :
    periodicPhase hp (phaseHistory n φ) = φ := by
  apply Fin.ext
  simp [periodicPhase, phaseHistory, Nat.mod_eq_of_lt φ.isLt]

/-- Constructive on-path cumulative Cesàro error bound for every horizon `T : ℕ` and history `h`. -/
theorem periodicProfile_prefixSum_error_le {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (hq : ∀ φ j, 0 ≤ q φ j ∧ q φ j ≤ 1)
    (hsurv : cycleSurvival q < 1) (i : Fin n) (T : ℕ)
    (h : History (@quittingAction (Fin n))) :
    |(∑ t ∈ range T, (tableToStochasticGame G).stage (periodicProfile hp q hq) i t h none) -
        (T : ℝ) * (periodicValue G hp q i (periodicPhase hp h) : ℝ)| ≤
      (onPathGap G hp q i : ℝ) * (onTailCoeff hp q (periodicPhase hp h) : ℝ) := by
  induction T generalizing h with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_self, abs_zero]
    exact_mod_cast mul_nonneg (onPathGap_nonneg G hp q i)
      (onTailCoeff_nonneg hp hq hsurv (periodicPhase hp h))
  | succ T ih =>
    let φ := periodicPhase hp h
    let φ' := nextPhase hp φ
    have hstep :
        (∑ t ∈ range (T + 1),
            (tableToStochasticGame G).stage (periodicProfile hp q hq) i t h none) =
          ((T : ℝ) + 1) * (stageReward G (q φ) i : ℝ) +
            (survival (q φ) : ℝ) * (G.continuation i : ℝ) +
            (survival (q φ) : ℝ) *
              ∑ t ∈ range T,
                (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
                  (allContinueStage n :: h) none := by
      rw [Finset.sum_range_succ']
      rw [periodicProfile_stage_zero G hp q hq i h]
      simp_rw [periodicProfile_stage_succ G hp q hq i _ h, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hv_step : (periodicValue G hp q i φ : ℝ) =
        (stageReward G (q φ) i : ℝ) +
          (survival (q φ) : ℝ) * (periodicValue G hp q i φ' : ℝ) := by
      exact_mod_cast (periodicValue_step G hp q hsurv i φ).symm
    have hdiff :
        (∑ t ∈ range (T + 1),
            (tableToStochasticGame G).stage (periodicProfile hp q hq) i t h none) -
          (((T + 1 : ℕ) : ℝ)) * (periodicValue G hp q i φ : ℝ) =
        (survival (q φ) : ℝ) *
          (((G.continuation i : ℝ) - (periodicValue G hp q i φ' : ℝ)) +
            ((∑ t ∈ range T,
                (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
                  (allContinueStage n :: h) none) -
              (T : ℝ) * (periodicValue G hp q i φ' : ℝ))) := by
      rw [hstep, Nat.cast_add, Nat.cast_one, hv_step]
      ring
    rw [show periodicPhase hp h = φ from rfl, hdiff]
    have hs0 : (0 : ℝ) ≤ (survival (q φ) : ℝ) := by exact_mod_cast survival_nonneg (hq φ)
    have hgap1 : |(G.continuation i : ℝ) - (periodicValue G hp q i φ' : ℝ)| ≤
        (onPathGap G hp q i : ℝ) := by
      exact_mod_cast abs_sub_periodicValue_le_onPathGap G hp q i φ'
    have hih :
        |(∑ t ∈ range T,
            (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
              (allContinueStage n :: h) none) -
          (T : ℝ) * (periodicValue G hp q i φ' : ℝ)| ≤
        (onPathGap G hp q i : ℝ) * (onTailCoeff hp q φ' : ℝ) := by
      simpa [φ', φ, periodicPhase_cons] using ih (allContinueStage n :: h)
    have hcoeff : (survival (q φ) : ℝ) * (1 + (onTailCoeff hp q φ' : ℝ)) =
        (onTailCoeff hp q φ : ℝ) := by
      exact_mod_cast onTailCoeff_step hp q hsurv φ
    calc |(survival (q φ) : ℝ) *
            (((G.continuation i : ℝ) - (periodicValue G hp q i φ' : ℝ)) +
              ((∑ t ∈ range T,
                  (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
                    (allContinueStage n :: h) none) -
                (T : ℝ) * (periodicValue G hp q i φ' : ℝ)))|
        = (survival (q φ) : ℝ) *
            |((G.continuation i : ℝ) - (periodicValue G hp q i φ' : ℝ)) +
              ((∑ t ∈ range T,
                  (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
                    (allContinueStage n :: h) none) -
                (T : ℝ) * (periodicValue G hp q i φ' : ℝ))| := by
            rw [abs_mul, abs_of_nonneg hs0]
      _ ≤ (survival (q φ) : ℝ) *
            (|(G.continuation i : ℝ) - (periodicValue G hp q i φ' : ℝ)| +
              |(∑ t ∈ range T,
                  (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
                    (allContinueStage n :: h) none) -
                (T : ℝ) * (periodicValue G hp q i φ' : ℝ)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hs0
      _ ≤ (survival (q φ) : ℝ) *
            ((onPathGap G hp q i : ℝ) +
              (onPathGap G hp q i : ℝ) * (onTailCoeff hp q φ' : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hgap1 hih) hs0
      _ = (onPathGap G hp q i : ℝ) *
            ((survival (q φ) : ℝ) * (1 + (onTailCoeff hp q φ' : ℝ))) := by ring
      _ = (onPathGap G hp q i : ℝ) * (onTailCoeff hp q φ : ℝ) := by rw [hcoeff]

/-- Constructive on-path Cesàro error bound from the initial empty history (`phase 0`). -/
theorem periodicProfile_average_error_le {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (hq : ∀ φ j, 0 ≤ q φ j ∧ q φ j ≤ 1)
    (hsurv : cycleSurvival q < 1) (i : Fin n) {T : ℕ} (hT : 1 ≤ T) :
    |average ((tableToStochasticGame G).stream none (periodicProfile hp q hq) i) T -
        (periodicValue G hp q i ⟨0, hp⟩ : ℝ)| ≤
      (onTailConst G hp q i : ℝ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hT)
  have hsum := periodicProfile_prefixSum_error_le G hp q hq hsurv i T []
  simp only [periodicPhase_nil] at hsum
  have hrew : average ((tableToStochasticGame G).stream none (periodicProfile hp q hq) i) T -
      (periodicValue G hp q i ⟨0, hp⟩ : ℝ) =
      ((∑ t ∈ range T, (tableToStochasticGame G).stage (periodicProfile hp q hq) i t [] none) -
        (T : ℝ) * (periodicValue G hp q i ⟨0, hp⟩ : ℝ)) / (T : ℝ) := by
    unfold average Game.stream
    field_simp [ne_of_gt hTpos]
  rw [hrew, abs_div, abs_of_pos hTpos]
  have hconst : (onTailConst G hp q i : ℝ) =
      (onPathGap G hp q i : ℝ) * (onTailCoeff hp q ⟨0, hp⟩ : ℝ) := by
    unfold onTailConst; push_cast; rfl
  rw [hconst]
  exact div_le_div_of_nonneg_right hsum hTpos.le

/-- Constructive on-path discounted error bound for every `0 < l < 1` and every phase `φ`. -/
theorem periodicProfile_discounted_error_le {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (hq : ∀ φ j, 0 ≤ q φ j ∧ q φ j ≤ 1)
    (hsurv : cycleSurvival q < 1) (i : Fin n) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    |discounted ((tableToStochasticGame G).stream none (periodicProfile hp q hq) i) l -
        (periodicValue G hp q i ⟨0, hp⟩ : ℝ)| ≤
      (onTailConst G hp q i : ℝ) * l := by
  let D : Fin p → ℝ := fun φ =>
    discounted (fun t => (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
        (phaseHistory n φ) none) l -
      (periodicValue G hp q i φ : ℝ)
  have hD_step : ∀ φ : Fin p,
      D φ = l * (survival (q φ) : ℝ) *
          ((G.continuation i : ℝ) - (periodicValue G hp q i (nextPhase hp φ) : ℝ)) +
        (1 - l) * (survival (q φ) : ℝ) * D (nextPhase hp φ) := by
    intro φ
    let x : ℕ → ℝ := fun t =>
      (tableToStochasticGame G).stage (periodicProfile hp q hq) i t (phaseHistory n φ) none
    let y : ℕ → ℝ := fun t =>
      (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
        (phaseHistory n (nextPhase hp φ)) none
    have hxb : ∀ t, |x t| ≤ (tableToStochasticGame G).payoffBound :=
      fun t => (tableToStochasticGame G).abs_stage_le_payoffBound _ i t _ none
    have hyb : ∀ t, |y t| ≤ (tableToStochasticGame G).payoffBound :=
      fun t => (tableToStochasticGame G).abs_stage_le_payoffBound _ i t _ none
    have h1 := StochasticBellman.discounted_eq_one_step hxb hl0 hl1.le
    have hx0 : x 0 = (stageReward G (q φ) i : ℝ) +
        (survival (q φ) : ℝ) * (G.continuation i : ℝ) := by
      simpa [x, periodicPhase_phaseHistory] using
        periodicProfile_stage_zero G hp q hq i (phaseHistory n φ)
    have hxtail : tail x = fun t =>
        (stageReward G (q φ) i : ℝ) + (survival (q φ) : ℝ) * y t := by
      funext t
      unfold tail
      have hsucc := periodicProfile_stage_succ G hp q hq i t (phaseHistory n φ)
      rw [periodicPhase_phaseHistory] at hsucc
      have hinv : (tableToStochasticGame G).stage (periodicProfile hp q hq) i t
            (allContinueStage n :: phaseHistory n φ) none = y t := by
        refine periodicProfile_stage_phase_invariant G hp q hq i t ?_ none
        rw [periodicPhase_cons, periodicPhase_phaseHistory, periodicPhase_phaseHistory]
      rw [hinv] at hsucc
      exact hsucc
    have hsum1 : Summable (fun t : ℕ => l * (1 - l) ^ t * (stageReward G (q φ) i : ℝ)) :=
      discounted_summable (B := |(stageReward G (q φ) i : ℝ)|) (fun _ => le_rfl) hl0 hl1
    have hsum2 : Summable (fun t : ℕ =>
        l * (1 - l) ^ t * ((survival (q φ) : ℝ) * y t)) :=
      discounted_summable (B := (survival (q φ) : ℝ) * (tableToStochasticGame G).payoffBound)
        (fun t => by
          rw [abs_mul, abs_of_nonneg (by exact_mod_cast survival_nonneg (hq φ))]
          exact mul_le_mul_of_nonneg_left (hyb t) (by exact_mod_cast survival_nonneg (hq φ)))
        hl0 hl1
    have hdisc_tail : discounted (tail x) l =
        (stageReward G (q φ) i : ℝ) + (survival (q φ) : ℝ) * discounted y l := by
      rw [hxtail]
      unfold discounted
      have hsp : (fun t : ℕ => l * (1 - l) ^ t *
            ((stageReward G (q φ) i : ℝ) + (survival (q φ) : ℝ) * y t)) =
          fun t => l * (1 - l) ^ t * (stageReward G (q φ) i : ℝ) +
            l * (1 - l) ^ t * ((survival (q φ) : ℝ) * y t) := by
        funext t; ring
      rw [hsp, hsum1.tsum_add hsum2]
      change discounted (fun _ => (stageReward G (q φ) i : ℝ)) l +
        discounted (fun t => (survival (q φ) : ℝ) * y t) l = _
      rw [discounted_const _ l hl0 hl1, discounted_const_mul]
      rfl
    have hv_step : (periodicValue G hp q i φ : ℝ) =
        (stageReward G (q φ) i : ℝ) +
          (survival (q φ) : ℝ) * (periodicValue G hp q i (nextPhase hp φ) : ℝ) := by
      exact_mod_cast (periodicValue_step G hp q hsurv i φ).symm
    change discounted x l - (periodicValue G hp q i φ : ℝ) = _
    rw [h1, hx0, hdisc_tail, hv_step]
    change _ = _ + (1 - l) * (survival (q φ) : ℝ) *
      (discounted y l - (periodicValue G hp q i (nextPhase hp φ) : ℝ))
    ring
  let E : Fin p → ℝ := fun φ =>
    max 0 (|D φ| - l * (onPathGap G hp q i : ℝ) * (onTailCoeff hp q φ : ℝ))
  have hE_step : ∀ φ : Fin p, E φ ≤ (survival (q φ) : ℝ) * E (nextPhase hp φ) := by
    intro φ
    have hs0 : (0 : ℝ) ≤ (survival (q φ) : ℝ) := by exact_mod_cast survival_nonneg (hq φ)
    have hE_nn : 0 ≤ E (nextPhase hp φ) := le_max_left _ _
    have hgap : |(G.continuation i : ℝ) - (periodicValue G hp q i (nextPhase hp φ) : ℝ)| ≤
        (onPathGap G hp q i : ℝ) := by
      exact_mod_cast abs_sub_periodicValue_le_onPathGap G hp q i (nextPhase hp φ)
    have hcoeff : (survival (q φ) : ℝ) * (1 + (onTailCoeff hp q (nextPhase hp φ) : ℝ)) =
        (onTailCoeff hp q φ : ℝ) := by
      exact_mod_cast onTailCoeff_step hp q hsurv φ
    have hD_le : |D φ| ≤ l * (survival (q φ) : ℝ) * (onPathGap G hp q i : ℝ) +
        (survival (q φ) : ℝ) * |D (nextPhase hp φ)| := by
      rw [hD_step φ]
      have h1 : |l * (survival (q φ) : ℝ) *
            ((G.continuation i : ℝ) - (periodicValue G hp q i (nextPhase hp φ) : ℝ))| ≤
          l * (survival (q φ) : ℝ) * (onPathGap G hp q i : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg hs0]
        exact mul_le_mul_of_nonneg_left hgap (mul_nonneg hl0.le hs0)
      have h2 : |(1 - l) * (survival (q φ) : ℝ) * D (nextPhase hp φ)| ≤
          (survival (q φ) : ℝ) * |D (nextPhase hp φ)| := by
        rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hl1), abs_of_nonneg hs0]
        have h1l : (1 - l) * (survival (q φ) : ℝ) ≤ (survival (q φ) : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1l (abs_nonneg _)
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hdiff_le :
        |D φ| - l * (onPathGap G hp q i : ℝ) * (onTailCoeff hp q φ : ℝ) ≤
        (survival (q φ) : ℝ) *
          (|D (nextPhase hp φ)| -
            l * (onPathGap G hp q i : ℝ) * (onTailCoeff hp q (nextPhase hp φ) : ℝ)) := by
      rw [← hcoeff]
      linarith
    exact max_le (mul_nonneg hs0 hE_nn)
      (le_trans hdiff_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0))
  have hE_iter : ∀ (k : ℕ) (φ : Fin p),
      E φ ≤ (prodSurvAux hp q φ k : ℝ) * E (shiftPhase hp φ k) := by
    intro k
    induction k with
    | zero => intro φ; simp [prodSurvAux]
    | succ k ih =>
      intro φ
      have hs0 : (0 : ℝ) ≤ (survival (q φ) : ℝ) := by exact_mod_cast survival_nonneg (hq φ)
      calc E φ ≤ (survival (q φ) : ℝ) * E (nextPhase hp φ) := hE_step φ
        _ ≤ (survival (q φ) : ℝ) *
              ((prodSurvAux hp q (nextPhase hp φ) k : ℝ) *
                E (shiftPhase hp (nextPhase hp φ) k)) :=
              mul_le_mul_of_nonneg_left (ih (nextPhase hp φ)) hs0
        _ = (prodSurvAux hp q φ (k + 1) : ℝ) * E (shiftPhase hp φ (k + 1)) := by
              rw [prodSurvAux, shiftPhase_nextPhase]
              push_cast
              ring
  have hE0 := hE_iter p ⟨0, hp⟩
  rw [prodSurvAux_period, shiftPhase_period] at hE0
  have hsurvR : (cycleSurvival q : ℝ) < 1 := by exact_mod_cast hsurv
  have hE0_nn : 0 ≤ E ⟨0, hp⟩ := le_max_left _ _
  have hE0_le : E ⟨0, hp⟩ ≤ 0 := by nlinarith
  have hD0_le : |D ⟨0, hp⟩| ≤ l * (onPathGap G hp q i : ℝ) * (onTailCoeff hp q ⟨0, hp⟩ : ℝ) := by
    have := le_trans (le_max_right 0 _) hE0_le
    linarith
  have hhist : phaseHistory n (⟨0, hp⟩ : Fin p) = [] := rfl
  have hconst : (onTailConst G hp q i : ℝ) * l =
      l * (onPathGap G hp q i : ℝ) * (onTailCoeff hp q ⟨0, hp⟩ : ℝ) := by
    unfold onTailConst; push_cast; ring
  rw [hconst]
  unfold Game.stream
  simpa [D, hhist] using hD0_le

/-! ## Section 7: Off-Path Cesàro & Discounted Unilateral Deviation Bounds -/

/-- Phase-indexed off-path tail slack `d_i(φ)`: `0` when continuation never exceeds `U`, else
`contExcess G U i * expectedTime hp (stayProfile q i) φ`. -/
def offTailAt {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (U : Fin n → Fin p → ℚ) (i : Fin n) (φ : Fin p) : ℚ :=
  if (List.finRange p).all (fun ψ => decide (G.continuation i ≤ U i ψ)) then 0
  else contExcess G U i * expectedTime hp (stayProfile q i) φ

lemma offTailAt_zero_eq {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (U : Fin n → Fin p → ℚ) (i : Fin n) :
    offTailAt G hp q U i ⟨0, hp⟩ = offTailConst G hp q U i := rfl

lemma PeriodicReceipt.offTailAt_nonneg {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n) (φ : Fin p) :
    0 ≤ offTailAt G hp q U i φ := by
  unfold offTailAt
  split_ifs with hall
  · exact le_rfl
  · rcases r.cont_or_opp_absorbs i with hc | ho
    · exfalso; apply hall
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact fun ψ _ => hc ψ
    · have hstay : ∀ ψ j, 0 ≤ stayProfile q i ψ j ∧ stayProfile q i ψ j ≤ 1 :=
        fun ψ => setPlayer_valid (r.q_valid ψ) i false
      exact mul_nonneg (contExcess_nonneg G U i)
        (le_trans zero_le_one (one_le_expectedTime hp hstay ho φ))

/-- Key one-step inequality satisfied by `offTailAt` for both pure actions `a ∈ {false, true}`:
`s(a) * ((g_i - U(φ+1)) + offTailAt(φ+1)) ≤ offTailAt(φ)`. -/
lemma PeriodicReceipt.offTailAt_step {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n) (φ : Fin p) (a : Bool) :
    survival (setPlayer (q φ) i a) *
        ((G.continuation i - U i (nextPhase hp φ)) + offTailAt G hp q U i (nextPhase hp φ)) ≤
      offTailAt G hp q U i φ := by
  cases a with
  | true =>
    rw [survival_setPlayer_true, zero_mul]
    exact r.offTailAt_nonneg i φ
  | false =>
    have hs0 : 0 ≤ survival (setPlayer (q φ) i false) :=
      survival_nonneg (setPlayer_valid (r.q_valid φ) i false)
    have hs1 : survival (setPlayer (q φ) i false) ≤ 1 :=
      survival_le_one (setPlayer_valid (r.q_valid φ) i false)
    unfold offTailAt
    split_ifs with hall
    · simp only [List.all_eq_true, decide_eq_true_eq] at hall
      have hle : G.continuation i ≤ U i (nextPhase hp φ) :=
        hall (nextPhase hp φ) (List.mem_finRange _)
      have hsub : G.continuation i - U i (nextPhase hp φ) + 0 ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hs0 hsub
    · rcases r.cont_or_opp_absorbs i with hc | ho
      · exfalso; apply hall
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact fun ψ _ => hc ψ
      · have hD0 : 0 ≤ contExcess G U i := contExcess_nonneg G U i
        have hsub : G.continuation i - U i (nextPhase hp φ) ≤ contExcess G U i :=
          sub_upper_le_contExcess G U i (nextPhase hp φ)
        have ht_step : 1 + survival (setPlayer (q φ) i false) *
              expectedTime hp (stayProfile q i) (nextPhase hp φ) =
            expectedTime hp (stayProfile q i) φ :=
          expectedTime_step hp (stayProfile q i) ho φ
        calc survival (setPlayer (q φ) i false) *
              ((G.continuation i - U i (nextPhase hp φ)) +
                contExcess G U i * expectedTime hp (stayProfile q i) (nextPhase hp φ))
            ≤ survival (setPlayer (q φ) i false) *
                (contExcess G U i +
                  contExcess G U i * expectedTime hp (stayProfile q i) (nextPhase hp φ)) :=
                mul_le_mul_of_nonneg_left (by linarith) hs0
          _ = contExcess G U i *
                (survival (setPlayer (q φ) i false) +
                  survival (setPlayer (q φ) i false) *
                    expectedTime hp (stayProfile q i) (nextPhase hp φ)) := by ring
          _ ≤ contExcess G U i *
                (1 + survival (setPlayer (q φ) i false) *
                    expectedTime hp (stayProfile q i) (nextPhase hp φ)) :=
                mul_le_mul_of_nonneg_left (by linarith) hD0
          _ = contExcess G U i * expectedTime hp (stayProfile q i) φ := by rw [ht_step]

/-- Constructive off-path finite-horizon Cesàro sum bound against **every** arbitrary
history-dependent behavioral deviation `ρ : Strategy (@quittingAction (Fin n)) i`. -/
theorem PeriodicReceipt.deviation_prefixSum_le {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n)
    (ρ : Strategy (@quittingAction (Fin n)) i) (T : ℕ)
    (h : History (@quittingAction (Fin n))) :
    (∑ t ∈ range T,
        (tableToStochasticGame G).stage (Function.update r.profile i ρ) i t h none) ≤
      (T : ℝ) * (U i (periodicPhase hp h) : ℝ) +
        (offTailAt G hp q U i (periodicPhase hp h) : ℝ) := by
  induction T generalizing h with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
    exact_mod_cast r.offTailAt_nonneg i (periodicPhase hp h)
  | succ T ih =>
    let φ := periodicPhase hp h
    let φ' := nextPhase hp φ
    let σ' := Function.update r.profile i ρ
    have hsum_eq :
        (∑ t ∈ range (T + 1), (tableToStochasticGame G).stage σ' i t h none) =
        (jointLaw σ' h none).expect fun b =>
          ((tableToStochasticGame G).stageGame none).payoff i b +
            (T : ℝ) * exitReward (tableToStochasticGame G) none i b +
            stayProb (tableToStochasticGame G) none b *
              ∑ t ∈ range T, (tableToStochasticGame G).stage σ' i t (⟨none, b⟩ :: h) none := by
      rw [Finset.sum_range_succ']
      have htail :
          (∑ t ∈ range T, (tableToStochasticGame G).stage σ' i (t + 1) h none) =
          (jointLaw σ' h none).expect fun b =>
            (T : ℝ) * exitReward (tableToStochasticGame G) none i b +
              stayProb (tableToStochasticGame G) none b *
                ∑ t ∈ range T, (tableToStochasticGame G).stage σ' i t (⟨none, b⟩ :: h) none := by
        simp_rw [stage_succ_live_eq (table_isAbsorbingGame G), ← FinDist.expect_finset_sum]
        refine FinDist.expect_congr _ fun b => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
      rw [htail]
      change _ + (jointLaw σ' h none).expect
        (((tableToStochasticGame G).stageGame none).payoff i) = _
      rw [add_comm, ← FinDist.expect_add]
      refine FinDist.expect_congr _ fun b => by ring
    rw [hsum_eq]
    have hdis :
        (jointLaw σ' h none).expect (fun b =>
          ((tableToStochasticGame G).stageGame none).payoff i b +
            (T : ℝ) * exitReward (tableToStochasticGame G) none i b +
            stayProb (tableToStochasticGame G) none b *
              ∑ t ∈ range T, (tableToStochasticGame G).stage σ' i t (⟨none, b⟩ :: h) none) =
        (ρ h none).expect fun a =>
          (Game.condJointLaw r.profile i h none a).expect fun b =>
            ((tableToStochasticGame G).stageGame none).payoff i b +
              (T : ℝ) * exitReward (tableToStochasticGame G) none i b +
              stayProb (tableToStochasticGame G) none b *
                ∑ t ∈ range T, (tableToStochasticGame G).stage σ' i t (⟨none, b⟩ :: h) none := by
      have hupd : (fun j => σ' j h none) =
          Function.update (fun j => r.profile j h none) i (ρ h none) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [σ']
        · simp [σ', hj]
      unfold jointLaw Game.condJointLaw
      rw [hupd]
      exact FinDist.expect_productD_update _ i (ρ h none) _
    rw [hdis]
    refine FinDist.expect_le_const (ρ h none) fun a => ?_
    have hcond_pmf : ∀ b : JointAction (@quittingAction (Fin n)) none,
        (Game.condJointLaw r.profile i h none a).pmf b =
          (weight (setPlayer (q φ) i a) (finMaskEquiv n fun j => b j) : ℝ) := by
      intro b
      have heq : Game.condJointLaw r.profile i h none a =
          Game.mdpJointLaw ((periodicPhaseProfile q r.q_valid).opponents i) none φ a := by
        classical
        unfold Game.condJointLaw Game.mdpJointLaw
        refine congrArg FinDist.productD (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, PeriodicReceipt.profile, periodicProfile, Game.PhaseProfile.toProfile,
            Game.PhaseProfile.opponents, φ]
      rw [heq]
      exact periodic_mdpJointLaw_pmf q r.q_valid i φ a b
    let boundTail : ℝ := (T : ℝ) * (U i φ' : ℝ) + (offTailAt G hp q U i φ' : ℝ)
    have hmono :
        (Game.condJointLaw r.profile i h none a).expect (fun b =>
          ((tableToStochasticGame G).stageGame none).payoff i b +
            (T : ℝ) * exitReward (tableToStochasticGame G) none i b +
            stayProb (tableToStochasticGame G) none b *
              ∑ t ∈ range T, (tableToStochasticGame G).stage σ' i t (⟨none, b⟩ :: h) none) ≤
        (Game.condJointLaw r.profile i h none a).expect fun b =>
          ((tableToStochasticGame G).stageGame none).payoff i b +
            (T : ℝ) * exitReward (tableToStochasticGame G) none i b +
            stayProb (tableToStochasticGame G) none b * boundTail := by
      refine FinDist.expect_mono _ fun b => ?_
      have hst0 := stayProb_nonneg (tableToStochasticGame G) none b
      have hih_b :
          (∑ t ∈ range T, (tableToStochasticGame G).stage σ' i t (⟨none, b⟩ :: h) none) ≤
            boundTail := by
        simpa [boundTail, φ', φ, periodicPhase_cons] using ih (⟨none, b⟩ :: h)
      linarith [mul_le_mul_of_nonneg_left hih_b hst0]
    have heval :
        (Game.condJointLaw r.profile i h none a).expect (fun b =>
          ((tableToStochasticGame G).stageGame none).payoff i b +
            (T : ℝ) * exitReward (tableToStochasticGame G) none i b +
            stayProb (tableToStochasticGame G) none b * boundTail) =
        (((T + 1 : ℕ) : ℝ)) * (stageReward G (setPlayer (q φ) i a) i : ℝ) +
          (survival (setPlayer (q φ) i a) : ℝ) * ((G.continuation i : ℝ) + boundTail) := by
      have h1 := expect_stagePayoff_eq_of_pmf_weight G (setPlayer (q φ) i a)
        (Game.condJointLaw r.profile i h none a) hcond_pmf i
      have h2 := expect_exitReward_add_stayProb_eq_of_pmf_weight G (setPlayer (q φ) i a)
        (Game.condJointLaw r.profile i h none a) hcond_pmf i (fun _ => (0 : ℝ))
      have h3 := expect_exitReward_add_stayProb_eq_of_pmf_weight G (setPlayer (q φ) i a)
        (Game.condJointLaw r.profile i h none a) hcond_pmf i (fun _ => boundTail)
      have hex_eq : (Game.condJointLaw r.profile i h none a).expect
          (exitReward (tableToStochasticGame G) none i) =
          (stageReward G (setPlayer (q φ) i a) i : ℝ) := by
        simpa using h2
      have hst_eq : (Game.condJointLaw r.profile i h none a).expect
          (fun b => stayProb (tableToStochasticGame G) none b * boundTail) =
          (survival (setPlayer (q φ) i a) : ℝ) * boundTail := by
        rw [FinDist.expect_add] at h3
        linarith [hex_eq, h3]
      rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_mul_const, h1, hex_eq, hst_eq,
        Nat.cast_add, Nat.cast_one]
      ring
    have hbell : (stageReward G (setPlayer (q φ) i a) i : ℝ) +
        (survival (setPlayer (q φ) i a) : ℝ) * (U i φ' : ℝ) ≤ (U i φ : ℝ) := by
      exact_mod_cast r.bellman_super i φ a
    have hoff : (survival (setPlayer (q φ) i a) : ℝ) *
        (((G.continuation i : ℝ) - (U i φ' : ℝ)) + (offTailAt G hp q U i φ' : ℝ)) ≤
        (offTailAt G hp q U i φ : ℝ) := by
      exact_mod_cast r.offTailAt_step i φ a
    have hT1_nn : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by positivity
    have hfinal :
        (((T + 1 : ℕ) : ℝ)) * (stageReward G (setPlayer (q φ) i a) i : ℝ) +
          (survival (setPlayer (q φ) i a) : ℝ) * ((G.continuation i : ℝ) + boundTail) ≤
        (((T + 1 : ℕ) : ℝ)) * (U i φ : ℝ) + (offTailAt G hp q U i φ : ℝ) := by
      dsimp only [boundTail]
      have hmul := mul_le_mul_of_nonneg_left hbell hT1_nn
      have hrew :
          (((T + 1 : ℕ) : ℝ)) * (stageReward G (setPlayer (q φ) i a) i : ℝ) +
            (survival (setPlayer (q φ) i a) : ℝ) *
              ((G.continuation i : ℝ) +
                ((T : ℝ) * (U i φ' : ℝ) + (offTailAt G hp q U i φ' : ℝ))) =
          (((T + 1 : ℕ) : ℝ)) *
              ((stageReward G (setPlayer (q φ) i a) i : ℝ) +
                (survival (setPlayer (q φ) i a) : ℝ) * (U i φ' : ℝ)) +
            (survival (setPlayer (q φ) i a) : ℝ) *
              (((G.continuation i : ℝ) - (U i φ' : ℝ)) + (offTailAt G hp q U i φ' : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hrew]
      linarith
    exact le_trans hmono (by rw [heval]; exact hfinal)

/-- Constructive off-path Cesàro unilateral deviation bound for every horizon `T ≥ 1`. -/
theorem PeriodicReceipt.deviation_average_le {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n)
    (ρ : Strategy (@quittingAction (Fin n)) i) {T : ℕ} (hT : 1 ≤ T) :
    average ((tableToStochasticGame G).stream none (Function.update r.profile i ρ) i) T ≤
      (U i ⟨0, hp⟩ : ℝ) + (offTailConst G hp q U i : ℝ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hT)
  have hsum := r.deviation_prefixSum_le i ρ T []
  simp only [periodicPhase_nil, offTailAt_zero_eq] at hsum
  unfold average Game.stream
  rw [div_le_iff₀ hTpos, add_mul, div_mul_cancel₀ _ (ne_of_gt hTpos)]
  linarith

/-- Bellman superharmonic table on `(QuittingState (Fin n) × Fin p)` for
`MathEconLib991BellmanBridge` at discount step `l ∈ (0, 1]`. -/
noncomputable def periodicBellmanTable {n p : ℕ} (G : QuittingTable n) (hp : 0 < p)
    (q : Fin p → Fin n → ℚ) (U : Fin n → Fin p → ℚ) (i : Fin n) (l : ℝ) :
    QuittingState (Fin n) × Fin p → ℝ
  | (none, φ) => (U i φ : ℝ) + l * (offTailAt G hp q U i φ : ℝ)
  | (some b, _) => (G.payoff (finMaskEquiv n b) i : ℝ)

/-- Every verified `PeriodicReceipt` induces a normalized Bellman-superharmonic table for
`(tableToStochasticGame G).onePlayerMDP` at every discount step `0 < l ≤ 1`. -/
theorem PeriodicReceipt.bellmanTable_superharmonic {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (x : QuittingState (Fin n) × Fin p) :
    l * StochasticBellman.bellman
        ((tableToStochasticGame G).onePlayerMDP i (nextPhase hp)
          ((periodicPhaseProfile q r.q_valid).opponents i))
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * periodicBellmanTable G hp q U i l y) x ≤
      periodicBellmanTable G hp q U i l x := by
  classical
  let M := (tableToStochasticGame G).onePlayerMDP i (nextPhase hp)
    ((periodicPhaseProfile q r.q_valid).opponents i)
  let V := periodicBellmanTable G hp q U i l
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman M hl0 hl1 V x]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le (M.available x) _ fun act hact => ?_
  rcases x with ⟨s, φ⟩
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore M l V (s, φ) ⟨s, a⟩ ≤ V (s, φ)
  unfold StochasticBellman.normalizedScore
  cases s with
  | some b =>
    have hrew : M.reward (some b, φ) ⟨some b, a⟩ = (G.payoff (finMaskEquiv n b) i : ℝ) := by
      simp only [M, Game.onePlayerMDP_reward_mk, Game.mdpReward]
      have hc : ∀ act' : JointAction (@quittingAction (Fin n)) (some b),
          ((tableToStochasticGame G).stageGame (some b)).payoff i act' =
            (G.payoff (finMaskEquiv n b) i : ℝ) := fun _ => rfl
      rw [FinDist.expect_congr _ hc, FinDist.expect_const]
    have hrow : M.row (some b, φ) ⟨some b, a⟩ = FinDist.pure (some b, nextPhase hp φ) := by
      simp only [M, Game.onePlayerMDP_row_mk, Game.mdpTransition]
      ext y
      change (∑ act' : JointAction (@quittingAction (Fin n)) (some b),
          (Game.mdpJointLaw ((periodicPhaseProfile q r.q_valid).opponents i)
            (some b) φ a).pmf act' *
          (((tableToStochasticGame G).transition (some b) act').map
            fun s' => (s', nextPhase hp φ)).pmf y) =
        (FinDist.pure (some b, nextPhase hp φ)).pmf y
      have htr : ∀ act' : JointAction (@quittingAction (Fin n)) (some b),
          (((tableToStochasticGame G).transition (some b) act').map
            fun s' => (s', nextPhase hp φ)).pmf y =
          (FinDist.pure (some b, nextPhase hp φ)).pmf y := by
        intro act'
        have hself : (tableToStochasticGame G).transition (some b) act' = FinDist.pure (some b) :=
          (table_isAbsorbingGame G).absorbing_of_ne (some b) (by simp) act'
        rw [hself, FinDist.map_pure]
      simp_rw [htr]
      rw [← Finset.sum_mul,
        (Game.mdpJointLaw ((periodicPhaseProfile q r.q_valid).opponents i)
          (some b) φ a).sum_one, one_mul]
    rw [hrew, hrow, FinDist.expect_pure]
    dsimp only [V, periodicBellmanTable]
    ring_nf
    exact le_rfl
  | none =>
    simp only [M, Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
    unfold Game.mdpReward Game.mdpTransition
    rw [FinDist.expect_bind, ← FinDist.expect_mul_const, ← FinDist.expect_mul_const,
      ← FinDist.expect_add]
    let φ' := nextPhase hp φ
    let contTerm : ℝ := l * (G.continuation i : ℝ) + (1 - l) * V (none, φ')
    have hpoint : ∀ b : JointAction (@quittingAction (Fin n)) none,
        l * ((tableToStochasticGame G).stageGame none).payoff i b +
          (1 - l) * (((tableToStochasticGame G).transition none b).map
            fun s' => (s', φ')).expect V =
          if (finMaskEquiv n fun j => b j).val = 0 then contTerm
          else (G.payoff (finMaskEquiv n fun j => b j) i : ℝ) := by
      intro b
      let bVec : Fin n → Bool := fun j => b j
      rw [FinDist.expect_map]
      by_cases h0 : (finMaskEquiv n bVec).val = 0
      · have hall := (finMaskEquiv_val_eq_zero_iff bVec).mp h0
        have hno : ¬ ∃ j : Fin n, (b j : Bool) = true := by
          rintro ⟨j, hj⟩; have := hall j; dsimp [bVec] at this; rw [this] at hj
          exact Bool.false_ne_true hj
        have hpay : ((tableToStochasticGame G).stageGame none).payoff i b =
            (G.continuation i : ℝ) := by
          change ((tableToQuittingGame G).toStochasticGame.stageGame none).payoff i b = _
          rw [quitting_stagePayoff_none]; simp [hno, tableToQuittingGame]
        have htr : (tableToStochasticGame G).transition none b = FinDist.pure none := by
          ext s'
          change (quittingTransition none b).pmf s' = (FinDist.pure none).pmf s'
          simp [quittingTransition, hno, FinDist.pure]
        simp only [bVec, h0, ↓reduceIte, hpay, htr, FinDist.expect_pure, contTerm]
      · have hq : ∃ j : Fin n, (b j : Bool) = true := by
          by_contra hno
          apply h0
          rw [finMaskEquiv_val_eq_zero_iff]
          intro j
          cases hbj : (b j : Bool)
          · exact hbj
          · exact absurd ⟨j, hbj⟩ hno
        have hpay : ((tableToStochasticGame G).stageGame none).payoff i b =
            (G.payoff (finMaskEquiv n bVec) i : ℝ) := by
          change ((tableToQuittingGame G).toStochasticGame.stageGame none).payoff i b = _
          rw [quitting_stagePayoff_none]; simp [bVec, hq, tableToQuittingGame]
        have htr : (tableToStochasticGame G).transition none b = FinDist.pure (some bVec) := by
          ext s'
          change (quittingTransition none b).pmf s' = (FinDist.pure (some bVec)).pmf s'
          unfold quittingTransition
          simp only [hq, ↓reduceDIte, FinDist.pure]; rfl
        simp only [bVec, h0, ↓reduceIte, hpay, htr, FinDist.expect_pure]
        dsimp only [V, periodicBellmanTable, bVec]
        ring
    rw [FinDist.expect_congr _ hpoint]
    have hsumEq :
        (Game.mdpJointLaw ((periodicPhaseProfile q r.q_valid).opponents i) none φ a).expect
            (fun b => if (finMaskEquiv n fun j => b j).val = 0 then contTerm
              else (G.payoff (finMaskEquiv n fun j => b j) i : ℝ)) =
        (stageReward G (setPlayer (q φ) i a) i : ℝ) +
          (survival (setPlayer (q φ) i a) : ℝ) * contTerm := by
      unfold FinDist.expect
      change (∑ b : Fin n → Bool, _) = _
      have hcongr : ∀ b : Fin n → Bool,
          (Game.mdpJointLaw ((periodicPhaseProfile q r.q_valid).opponents i) none φ a).pmf b *
            (if (finMaskEquiv n b).val = 0 then contTerm
              else (G.payoff (finMaskEquiv n b) i : ℝ)) =
          (weight (setPlayer (q φ) i a) (finMaskEquiv n b) : ℝ) *
            (if (finMaskEquiv n b).val = 0 then contTerm
              else (G.payoff (finMaskEquiv n b) i : ℝ)) := fun b => by
        rw [periodic_mdpJointLaw_pmf q r.q_valid i φ a b]
      rw [Finset.sum_congr rfl fun b _ => hcongr b]
      exact sum_weight_split G (setPlayer (q φ) i a) i contTerm
    rw [hsumEq]
    have hbell : (stageReward G (setPlayer (q φ) i a) i : ℝ) +
        (survival (setPlayer (q φ) i a) : ℝ) * (U i φ' : ℝ) ≤ (U i φ : ℝ) := by
      exact_mod_cast r.bellman_super i φ a
    have hoff : (survival (setPlayer (q φ) i a) : ℝ) *
        (((G.continuation i : ℝ) - (U i φ' : ℝ)) + (offTailAt G hp q U i φ' : ℝ)) ≤
        (offTailAt G hp q U i φ : ℝ) := by
      exact_mod_cast r.offTailAt_step i φ a
    have hs0 : (0 : ℝ) ≤ (survival (setPlayer (q φ) i a) : ℝ) := by
      exact_mod_cast survival_nonneg (setPlayer_valid (r.q_valid φ) i a)
    have hot0 : (0 : ℝ) ≤ (offTailAt G hp q U i φ' : ℝ) := by
      exact_mod_cast r.offTailAt_nonneg i φ'
    have h1l : (1 - l) * (l * (offTailAt G hp q U i φ' : ℝ)) ≤
        l * (offTailAt G hp q U i φ' : ℝ) := by
      have hlot : 0 ≤ l * (offTailAt G hp q U i φ' : ℝ) := mul_nonneg hl0.le hot0
      nlinarith
    have hcont_le : contTerm ≤ (U i φ' : ℝ) +
        l * (((G.continuation i : ℝ) - (U i φ' : ℝ)) + (offTailAt G hp q U i φ' : ℝ)) := by
      dsimp only [contTerm, V, periodicBellmanTable]
      nlinarith [h1l]
    calc (stageReward G (setPlayer (q φ) i a) i : ℝ) +
            (survival (setPlayer (q φ) i a) : ℝ) * contTerm
        ≤ (stageReward G (setPlayer (q φ) i a) i : ℝ) +
            (survival (setPlayer (q φ) i a) : ℝ) *
              ((U i φ' : ℝ) +
                l * (((G.continuation i : ℝ) - (U i φ' : ℝ)) +
                  (offTailAt G hp q U i φ' : ℝ))) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hcont_le hs0)
      _ = ((stageReward G (setPlayer (q φ) i a) i : ℝ) +
            (survival (setPlayer (q φ) i a) : ℝ) * (U i φ' : ℝ)) +
          l * ((survival (setPlayer (q φ) i a) : ℝ) *
            (((G.continuation i : ℝ) - (U i φ' : ℝ)) +
              (offTailAt G hp q U i φ' : ℝ))) := by ring
      _ ≤ (U i φ : ℝ) + l * (offTailAt G hp q U i φ : ℝ) :=
            add_le_add hbell (mul_le_mul_of_nonneg_left hoff hl0.le)
      _ = V (none, φ) := rfl

/-- Constructive off-path discounted unilateral deviation bound routed directly through
`MathEconLib991BellmanBridge.Game.discounted_le_of_bellman_superharmonic`. -/
theorem PeriodicReceipt.deviation_discounted_le {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) (i : Fin n)
    (ρ : Strategy (@quittingAction (Fin n)) i) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    discounted ((tableToStochasticGame G).stream none (Function.update r.profile i ρ) i) l ≤
      (U i ⟨0, hp⟩ : ℝ) + (offTailConst G hp q U i : ℝ) * l := by
  have h := (tableToStochasticGame G).discounted_le_of_bellman_superharmonic
    (periodicPhase_cons hp)
    ((periodicPhaseProfile q r.q_valid).opponentsFactorThroughPhase i (periodicPhase hp))
    ρ hl0 hl1 (r.bellmanTable_superharmonic i hl0 hl1) none
  simp only [periodicPhase_nil, periodicBellmanTable, offTailAt_zero_eq] at h
  change discounted ((tableToStochasticGame G).stream none
    (Function.update ((periodicPhaseProfile q r.q_valid).toProfile (periodicPhase hp)) i ρ) i) l ≤ _
  linarith

/-! ## Section 8: Master Semantic Bridge (`Game.Delivers` Cesàro & Discounted) -/

/-- **General Period-`p` Cesàro Semantic Bridge (`Delivers`):**
Every verified `PeriodicReceipt` delivers finite-horizon Cesàro `ε`-equilibrium across all
`2 ^ n + 1` states and against all arbitrary history-dependent behavioral deviations for every
`ε > eps` and every horizon `T ≥ 1` with `C ≤ T * (ε - eps)` (for any `C ≥ totalTailConst`). -/
theorem PeriodicReceipt.delivers_average {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) {ε C : ℝ} (hε : (eps : ℝ) < ε)
    (hC : (totalTailConst G hp q U : ℝ) ≤ C) {T : ℕ} (hT : 1 ≤ T)
    (hTbound : C ≤ (T : ℝ) * (ε - (eps : ℝ))) :
    (tableToStochasticGame G).Delivers (fun x => average x T)
      (periodicTargetPayoff G hp q) ε r.profile := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hT)
  have hCT : C / (T : ℝ) ≤ ε - (eps : ℝ) := (div_le_iff₀ hTpos).mpr (by linarith)
  have heps0 : (0 : ℝ) ≤ (eps : ℝ) := by exact_mod_cast r.eps_nonneg
  rw [Game.delivers_iff]
  intro s i
  cases s with
  | some b =>
    have hsne : (some b : QuittingState (Fin n)) ≠ none := by simp
    have hbase := average_stream_eq_absorbingPayoff_of_ne (table_isAbsorbingGame G)
      hsne r.profile i hT
    simp only [periodicTargetPayoff, extendPayoff, hsne, ↓reduceIte]
    constructor
    · rw [hbase, sub_self, abs_zero]; linarith
    · intro ρ
      have hdev := average_stream_eq_absorbingPayoff_of_ne (table_isAbsorbingGame G) hsne
        (Function.update r.profile i ρ) i hT
      rw [hdev, hbase]; linarith
  | none =>
    simp only [periodicTargetPayoff, extendPayoff, ↓reduceIte]
    have hon := periodicProfile_average_error_le G hp q r.q_valid r.cycle_absorbs i hT
    have hoff_nn : (0 : ℝ) ≤ (offTailConst G hp q U i : ℝ) := by
      exact_mod_cast r.offTailConst_nonneg i
    have htot_i : (onTailConst G hp q i : ℝ) + (offTailConst G hp q U i : ℝ) ≤ C :=
      le_trans (by exact_mod_cast r.player_tail_le_total i) hC
    have hon_le : (onTailConst G hp q i : ℝ) / (T : ℝ) ≤ C / (T : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hTpos.le
    constructor
    · exact le_trans hon (le_trans hon_le (by linarith))
    · intro ρ
      have hdev := r.deviation_average_le i ρ hT
      have hreg : (U i ⟨0, hp⟩ : ℝ) - (periodicValue G hp q i ⟨0, hp⟩ : ℝ) ≤ (eps : ℝ) := by
        exact_mod_cast r.regret_le i ⟨0, hp⟩
      have hlow : (periodicValue G hp q i ⟨0, hp⟩ : ℝ) -
          (onTailConst G hp q i : ℝ) / (T : ℝ) ≤
          average ((tableToStochasticGame G).stream none r.profile i) T := by
        have := (abs_le.mp hon).1
        change _ ≤ average
          ((tableToStochasticGame G).stream none (periodicProfile hp q r.q_valid) i) T
        linarith
      have hsum_div : (onTailConst G hp q i : ℝ) / (T : ℝ) +
          (offTailConst G hp q U i : ℝ) / (T : ℝ) ≤ C / (T : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right htot_i hTpos.le
      linarith

/-- **General Period-`p` Discounted Semantic Bridge (`Delivers`):**
Every verified `PeriodicReceipt` delivers normalized discounted `ε`-equilibrium across all
`2 ^ n + 1` states and against all arbitrary history-dependent behavioral deviations for every
`ε > eps` and every discount weight `0 < l < 1` with `l * C ≤ ε - eps`
(for any `C ≥ totalTailConst`). -/
theorem PeriodicReceipt.delivers_discounted {n p : ℕ} {G : QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : PeriodicReceipt G hp q U eps) {ε C : ℝ} (hε : (eps : ℝ) < ε)
    (hC : (totalTailConst G hp q U : ℝ) ≤ C) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hlbound : l * C ≤ ε - (eps : ℝ)) :
    (tableToStochasticGame G).Delivers (fun x => discounted x l)
      (periodicTargetPayoff G hp q) ε r.profile := by
  have heps0 : (0 : ℝ) ≤ (eps : ℝ) := by exact_mod_cast r.eps_nonneg
  rw [Game.delivers_iff]
  intro s i
  cases s with
  | some b =>
    have hsne : (some b : QuittingState (Fin n)) ≠ none := by simp
    have hbase := discounted_stream_eq_absorbingPayoff_of_ne (table_isAbsorbingGame G) hsne
      r.profile i hl0 hl1
    simp only [periodicTargetPayoff, extendPayoff, hsne, ↓reduceIte]
    constructor
    · rw [hbase, sub_self, abs_zero]; linarith
    · intro ρ
      have hdev := discounted_stream_eq_absorbingPayoff_of_ne (table_isAbsorbingGame G) hsne
        (Function.update r.profile i ρ) i hl0 hl1
      rw [hdev, hbase]; linarith
  | none =>
    simp only [periodicTargetPayoff, extendPayoff, ↓reduceIte]
    have hon := periodicProfile_discounted_error_le G hp q r.q_valid r.cycle_absorbs i hl0 hl1
    have hoff_nn : (0 : ℝ) ≤ (offTailConst G hp q U i : ℝ) := by
      exact_mod_cast r.offTailConst_nonneg i
    have htot_i : (onTailConst G hp q i : ℝ) + (offTailConst G hp q U i : ℝ) ≤ C :=
      le_trans (by exact_mod_cast r.player_tail_le_total i) hC
    have hon_le : (onTailConst G hp q i : ℝ) * l ≤ l * C := by nlinarith
    constructor
    · exact le_trans hon (le_trans hon_le (by linarith))
    · intro ρ
      have hdev := r.deviation_discounted_le i ρ hl0 hl1.le
      have hreg : (U i ⟨0, hp⟩ : ℝ) - (periodicValue G hp q i ⟨0, hp⟩ : ℝ) ≤ (eps : ℝ) := by
        exact_mod_cast r.regret_le i ⟨0, hp⟩
      have hlow : (periodicValue G hp q i ⟨0, hp⟩ : ℝ) -
          (onTailConst G hp q i : ℝ) * l ≤
          discounted ((tableToStochasticGame G).stream none r.profile i) l := by
        have := (abs_le.mp hon).1
        change _ ≤ discounted
          ((tableToStochasticGame G).stream none (periodicProfile hp q r.q_valid) i) l
        linarith
      have hsum_mul : (onTailConst G hp q i : ℝ) * l + (offTailConst G hp q U i : ℝ) * l ≤
          l * C := by nlinarith
      linarith

end SemanticBridge

/-! ## Section 9: Concrete Kernel-Verified Witnesses (`p = 2` and `p = 3`) -/

/-- Exact period-2 profile helper packaging `(q0, q1)` into `Fin 2 → Fin n → ℚ`. -/
def periodTwoFin {n : ℕ} (q0 q1 : Fin n → ℚ) : Fin 2 → Fin n → ℚ
  | ⟨0, _⟩ => q0
  | ⟨1, _⟩ => q1

/-- Canonical Bellman upper-bound table extracted from `bestDev0` and `bestDev1`. -/
def periodTwoBestDevTable {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) :
    Fin n → Fin 2 → ℚ :=
  fun i φ =>
    match φ with
    | ⟨0, _⟩ => bestDev0 G q0 q1 i
    | ⟨1, _⟩ => bestDev1 G q0 q1 i

/-- Solan--Vieille `(1/4, 1/4)` period-2 profile in `Fin 2 → Fin 4 → ℚ`. -/
def svPeriodTwoProfile : Fin 2 → Fin 4 → ℚ := periodTwoFin svPhase0 svPhase1

/-- Solan--Vieille `(1/4, 1/4)` raw Bellman upper-bound witness table. -/
def svRawUpper : Fin 4 → Fin 2 → ℚ := periodTwoBestDevTable svRawTable svPhase0 svPhase1

/-- Kernel-decidable check for raw Solan--Vieille `(1/4, 1/4)` at exact regret `128 / 6475`. -/
theorem svRaw_periodic_cert_passes :
    verifyPeriodicCert svRawTable (by decide : 0 < 2)
      svPeriodTwoProfile svRawUpper (128 / 6475) = true := by
  decide +kernel

/-- Proof-carrying period-2 receipt for raw Solan--Vieille `(1/4, 1/4)` at `128 / 6475`. -/
def svRawPeriodicReceipt :
    PeriodicReceipt svRawTable (by decide : 0 < 2)
      svPeriodTwoProfile svRawUpper (128 / 6475) :=
  emitPeriodicReceipt svRaw_periodic_cert_passes

/-- Exact rational tail constant of `svRawPeriodicReceipt` equals `2196 / 1225`. -/
theorem svRawPeriodicReceipt_tailConst :
    totalTailConst svRawTable (by decide : 0 < 2) svPeriodTwoProfile svRawUpper = 2196 / 1225 := by
  decide +kernel

/-- Refined Solan--Vieille `(1/4, 4/15)` phase-0 quitting profile `(1/4, 0, 4/15, 0)`. -/
def svRefinedPhase0 : Fin 4 → ℚ := ![1 / 4, 0, 4 / 15, 0]

/-- Refined Solan--Vieille `(1/4, 4/15)` phase-1 quitting profile `(0, 1/4, 0, 4/15)`. -/
def svRefinedPhase1 : Fin 4 → ℚ := ![0, 1 / 4, 0, 4 / 15]

/-- Refined Solan--Vieille `(1/4, 4/15)` period-2 profile in `Fin 2 → Fin 4 → ℚ`. -/
def svRefinedProfile : Fin 2 → Fin 4 → ℚ := periodTwoFin svRefinedPhase0 svRefinedPhase1

/-- Refined Solan--Vieille `(1/4, 4/15)` raw Bellman upper-bound witness table. -/
def svRefinedRawUpper : Fin 4 → Fin 2 → ℚ :=
  periodTwoBestDevTable svRawTable svRefinedPhase0 svRefinedPhase1

/-- Kernel-decidable check for refined Solan--Vieille `(1/4, 4/15)` at exact raw regret `1 / 93`. -/
theorem svRefinedRaw_periodic_cert_passes :
    verifyPeriodicCert svRawTable (by decide : 0 < 2)
      svRefinedProfile svRefinedRawUpper (1 / 93) = true := by
  decide +kernel

/-- Proof-carrying period-2 receipt for refined Solan--Vieille `(1/4, 4/15)` raw (`1 / 93`). -/
def svRefinedRawPeriodicReceipt :
    PeriodicReceipt svRawTable (by decide : 0 < 2)
      svRefinedProfile svRefinedRawUpper (1 / 93) :=
  emitPeriodicReceipt svRefinedRaw_periodic_cert_passes

/-- Proof-carrying period-2 receipt for refined Solan--Vieille `(1/4, 4/15)` rescaled (`1 / 372`),
obtained directly by positive scaling equivariance `PeriodicReceipt.scale`. -/
def svRefinedRescaledPeriodicReceipt :
    PeriodicReceipt svRescaledTable (by decide : 0 < 2)
      svRefinedProfile (fun i φ => (1 / 4 : ℚ) * svRefinedRawUpper i φ) ((1 / 4) * (1 / 93)) :=
  svRefinedRawPeriodicReceipt.scale (by norm_num : (0 : ℚ) < 1 / 4)

/-- Cyclic 3-player period-3 quitting game: solo exit pays `(2, 0, 3)` cyclically while any
multi-player collision pays `(-1, -1, -1)`. -/
def cyclicThreePlayerTable : QuittingTable 3 where
  continuation := ![0, 0, 0]
  payoff m :=
    match m.val with
    | 0 => ![0, 0, 0]
    | 1 => ![2, 0, 3]
    | 2 => ![3, 2, 0]
    | 4 => ![0, 3, 2]
    | _ => ![-1, -1, -1]

/-- Strict cyclic period-3 mixing profile: players take turns quitting with probability `1 / 2`. -/
def cyclicThreePlayerProfile : Fin 3 → Fin 3 → ℚ
  | ⟨0, _⟩ => ![1 / 2, 0, 0]
  | ⟨1, _⟩ => ![0, 1 / 2, 0]
  | ⟨2, _⟩ => ![0, 0, 1 / 2]

/-- Exact Bellman value table for `cyclicThreePlayerTable` with non-constant phase values
`(2, 2, 1)`, `(1, 2, 2)`, and `(2, 1, 2)`. -/
def cyclicThreePlayerUpper : Fin 3 → Fin 3 → ℚ
  | ⟨0, _⟩ => ![2, 2, 1]
  | ⟨1, _⟩ => ![1, 2, 2]
  | ⟨2, _⟩ => ![2, 1, 2]

/-- Kernel-decidable verification of `cyclicThreePlayerTable` at period `p = 3` and `0` regret. -/
theorem cyclicThreePlayer_cert_passes :
    verifyPeriodicCert cyclicThreePlayerTable (by decide : 0 < 3)
      cyclicThreePlayerProfile cyclicThreePlayerUpper 0 = true := by
  decide +kernel

/-- Proof-carrying period-3 receipt for `cyclicThreePlayerTable` with exact `0` regret. -/
def cyclicThreePlayerReceipt :
    PeriodicReceipt cyclicThreePlayerTable (by decide : 0 < 3)
      cyclicThreePlayerProfile cyclicThreePlayerUpper 0 :=
  emitPeriodicReceipt cyclicThreePlayer_cert_passes

/-- Exact rational tail constant of `cyclicThreePlayerReceipt` equals `2`. -/
theorem cyclicThreePlayerReceipt_tailConst :
    totalTailConst cyclicThreePlayerTable (by decide : 0 < 3)
      cyclicThreePlayerProfile cyclicThreePlayerUpper = 2 := by
  decide +kernel

end Uniform.Phase7

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v2), https://arxiv.org/abs/2209.13423v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic

/-!
# Single-Round Probability Bounds, Meaningful Blocks, and Canonical Wake-Up Reduction

This module establishes two shared foundations for the probabilistic analyses and derandomization
arguments in Sections 2 and 4 of De Marco, Kowalski, and Stachowiak (`arXiv:2209.13423v2`), under
standard Lean axioms:

1. **Single-round contention-resolution probability bounds** (`roundSigma`,
   `stationRoundSuccessProb`, `totalRoundSuccessProb`, `stationRoundSuccessProb_gt`,
   `stationRoundSuccessProb_gt_div_sixteen`, `totalRoundSuccessProb_ge_one_eighth`).
2. **Meaningful round block decomposition and finite canonical wake-up pattern reduction**
   (`stationMeaningfulRounds`, `meaningfulRounds`, `exists_block_partition`, `HasDuration`,
   `compressWakeUpAt`, `canonicalWakeUpPatterns`, `exists_mem_canonicalWakeUpPatterns_equiv`,
   `card_canonicalWakeUpPatterns_le`), reducing worst-case contention resolution over all
   `WakeUpPattern N` to a finite set of at most `N.choose k * (k * D + 1) ^ k` canonical patterns
   for any schedule of finite duration `D`.

## Main declarations

* `Papers.arxiv_2209_13423.roundSigma`, `Papers.arxiv_2209_13423.stationRoundSuccessProb`,
  `Papers.arxiv_2209_13423.totalRoundSuccessProb`: single-round transmission probability sum and
  exact success probability formulas.
* `Papers.arxiv_2209_13423.one_sub_ge_one_fourth_rpow`,
  `Papers.arxiv_2209_13423.stationRoundSuccessProb_gt`,
  `Papers.arxiv_2209_13423.stationRoundSuccessProb_gt_div_sixteen`,
  `Papers.arxiv_2209_13423.totalRoundSuccessProb_ge_one_eighth`: analytical lower bounds on
  single-round contention resolution probabilities when transmission probabilities are at most
  `1 / 2`.
* `Papers.arxiv_2209_13423.stationMeaningfulRounds`,
  `Papers.arxiv_2209_13423.meaningfulRounds`,
  `Papers.arxiv_2209_13423.exists_block_partition`: meaningful global round windows and partition
  into at most `k` disjoint blocks of length at most `k * D`.
* `Papers.arxiv_2209_13423.HasDuration`, `Papers.arxiv_2209_13423.compressWakeUpAt`,
  `Papers.arxiv_2209_13423.canonicalWakeUpPatterns`,
  `Papers.arxiv_2209_13423.exists_mem_canonicalWakeUpPatterns_equiv`,
  `Papers.arxiv_2209_13423.card_canonicalWakeUpPatterns_le`: silent-round compression and finite
  canonical wake-up pattern reduction.

## Source correspondence

* `\label{fact:kt}`: `card_meaningfulRounds_le`, `exists_block_partition`.
* `\label{lemma:cici}`, `\label{success}`: `roundSigma`,
  `stationRoundSuccessProb_gt`, `stationRoundSuccessProb_gt_div_sixteen`,
  `totalRoundSuccessProb_ge_one_eighth`.
* Configuration counting in `\label{t:upper-known}`, `\label{derandack}`:
  `canonicalWakeUpPatterns`, `exists_mem_canonicalWakeUpPatterns_equiv`,
  `card_canonicalWakeUpPatterns_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Single-round probabilistic success bounds -/

/-- The sum of station transmission probabilities `σ(t) = ∑_{v ∈ V} p_v` over a finite set `V` of
active stations at a round. -/
def roundSigma {α : Type*} (V : Finset α) (p : α → ℝ) : ℝ :=
  ∑ v ∈ V, p v

theorem roundSigma_def {α : Type*} (V : Finset α) (p : α → ℝ) :
    roundSigma V p = ∑ v ∈ V, p v := by rfl

@[simp, grind =]
theorem roundSigma_empty {α : Type*} (p : α → ℝ) :
    roundSigma (∅ : Finset α) p = 0 := by
  simp [roundSigma]

/-- Nonnegativity of `roundSigma` when all probabilities on `V` are nonnegative. -/
theorem roundSigma_nonneg {α : Type*} {V : Finset α} {p : α → ℝ}
    (hp : ∀ v ∈ V, 0 ≤ p v) : 0 ≤ roundSigma V p :=
  Finset.sum_nonneg hp

/-- Removing `v ∈ V` subtracts `p v` from `roundSigma V p`. -/
theorem roundSigma_erase {α : Type*} [DecidableEq α] {V : Finset α} {p : α → ℝ} {v : α}
    (hv : v ∈ V) :
    roundSigma (V.erase v) p = roundSigma V p - p v := by
  simp [roundSigma, Finset.sum_erase_eq_sub hv]

/-- The probability that station `v` transmits alone among the active stations `V` when each
station `w ∈ V` transmits independently with probability `p w`:
`p v * ∏_{w ∈ V \ {v}} (1 - p w)` for `v ∈ V`, and `0` otherwise. -/
def stationRoundSuccessProb {α : Type*} [DecidableEq α] (V : Finset α) (p : α → ℝ) (v : α) : ℝ :=
  if v ∈ V then p v * ∏ w ∈ V.erase v, (1 - p w) else 0

theorem stationRoundSuccessProb_def {α : Type*} [DecidableEq α] (V : Finset α) (p : α → ℝ)
    (v : α) :
    stationRoundSuccessProb V p v =
      if v ∈ V then p v * ∏ w ∈ V.erase v, (1 - p w) else 0 := by rfl

@[simp, grind =]
theorem stationRoundSuccessProb_of_mem {α : Type*} [DecidableEq α] {V : Finset α} (p : α → ℝ)
    {v : α} (hv : v ∈ V) :
    stationRoundSuccessProb V p v = p v * ∏ w ∈ V.erase v, (1 - p w) := by
  simp [stationRoundSuccessProb, hv]

@[simp, grind =]
theorem stationRoundSuccessProb_of_notMem {α : Type*} [DecidableEq α] {V : Finset α} (p : α → ℝ)
    {v : α} (hv : v ∉ V) :
    stationRoundSuccessProb V p v = 0 := by
  simp [stationRoundSuccessProb, hv]

/-- Nonnegativity of `stationRoundSuccessProb` when `p w ∈ [0, 1]` on `V`. -/
theorem stationRoundSuccessProb_nonneg {α : Type*} [DecidableEq α] {V : Finset α} {p : α → ℝ}
    (v : α) (hp0 : ∀ w ∈ V, 0 ≤ p w) (hp1 : ∀ w ∈ V, p w ≤ 1) :
    0 ≤ stationRoundSuccessProb V p v := by
  by_cases hv : v ∈ V
  · rw [stationRoundSuccessProb_of_mem p hv]
    refine mul_nonneg (hp0 v hv) (Finset.prod_nonneg fun w hw ↦ ?_)
    linarith [hp1 w (Finset.mem_of_mem_erase hw)]
  · simp [hv]

/-- Upper bound `stationRoundSuccessProb V p v ≤ 1` when `p w ∈ [0, 1]` on `V`. -/
theorem stationRoundSuccessProb_le_one {α : Type*} [DecidableEq α] {V : Finset α} {p : α → ℝ}
    (v : α) (hp0 : ∀ w ∈ V, 0 ≤ p w) (hp1 : ∀ w ∈ V, p w ≤ 1) :
    stationRoundSuccessProb V p v ≤ 1 := by
  by_cases hv : v ∈ V
  · rw [stationRoundSuccessProb_of_mem p hv]
    have hprod : ∏ w ∈ V.erase v, (1 - p w) ≤ ∏ _w ∈ V.erase v, (1 : ℝ) := by
      gcongr with w hw
      · intro u hu; linarith [hp1 u (Finset.mem_of_mem_erase hu)]
      · linarith [hp0 w (Finset.mem_of_mem_erase hw)]
    simp only [Finset.prod_const_one] at hprod
    have hnn : 0 ≤ ∏ w ∈ V.erase v, (1 - p w) :=
      Finset.prod_nonneg fun w hw ↦ sub_nonneg.mpr (hp1 w (Finset.mem_of_mem_erase hw))
    nlinarith [hp0 v hv, hp1 v hv]
  · simp [hv]

/-- The total probability that some active station in `V` transmits successfully in a single round
when the active stations transmit independently with probabilities `p`. -/
def totalRoundSuccessProb {α : Type*} [DecidableEq α] (V : Finset α) (p : α → ℝ) : ℝ :=
  ∑ v ∈ V, stationRoundSuccessProb V p v

theorem totalRoundSuccessProb_def {α : Type*} [DecidableEq α] (V : Finset α) (p : α → ℝ) :
    totalRoundSuccessProb V p = ∑ v ∈ V, stationRoundSuccessProb V p v := by rfl

@[simp, grind =]
theorem totalRoundSuccessProb_empty {α : Type*} [DecidableEq α] (p : α → ℝ) :
    totalRoundSuccessProb (∅ : Finset α) p = 0 := by
  simp [totalRoundSuccessProb]

/-- Nonnegativity of `totalRoundSuccessProb` when `p w ∈ [0, 1]` on `V`. -/
theorem totalRoundSuccessProb_nonneg {α : Type*} [DecidableEq α] {V : Finset α} {p : α → ℝ}
    (hp0 : ∀ w ∈ V, 0 ≤ p w) (hp1 : ∀ w ∈ V, p w ≤ 1) :
    0 ≤ totalRoundSuccessProb V p :=
  Finset.sum_nonneg fun v _ ↦ stationRoundSuccessProb_nonneg v hp0 hp1

/-- For every `x ∈ [0, 1 / 2]`, `(1 / 4) ^ x ≤ 1 - x`. -/
theorem one_sub_ge_one_fourth_rpow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 / 4 : ℝ) ^ x ≤ 1 - x := by
  have hlog : Real.log (1 / 4 : ℝ) = 2 * Real.log (1 / 2 : ℝ) := by
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hsq, Real.log_pow]; norm_num
  have hconv :=
    convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 / 2 : ℝ)))
      (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by linarith)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hconv
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have harg : Real.log (1 / 4 : ℝ) * x = 2 * x * Real.log (1 / 2 : ℝ) := by rw [hlog]; ring
  rw [harg]; linarith

private lemma rpow_sum_finset {α : Type*} {b : ℝ} (hb : 0 < b) (s : Finset α)
    (f : α → ℝ) :
    b ^ (∑ x ∈ s, f x) = ∏ x ∈ s, b ^ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.rpow_add hb, ih]

/-- If every active station `w ∈ V` transmits with probability `p w ∈ [0, 1 / 2]`, then the
probability that station `v ∈ V` transmits successfully in that round is at least
`p v * (1 / 4) ^ (roundSigma V p - p v)`. -/
theorem stationRoundSuccessProb_ge {α : Type*} [DecidableEq α] {V : Finset α} {p : α → ℝ}
    {v : α} (hv : v ∈ V) (hp0 : ∀ w ∈ V, 0 ≤ p w) (hp1 : ∀ w ∈ V, p w ≤ 1 / 2) :
    p v * (1 / 4 : ℝ) ^ (roundSigma V p - p v) ≤ stationRoundSuccessProb V p v := by
  rw [stationRoundSuccessProb_of_mem p hv, ← roundSigma_erase hv, roundSigma_def,
    rpow_sum_finset (by norm_num : (0 : ℝ) < 1 / 4)]
  refine mul_le_mul_of_nonneg_left ?_ (hp0 v hv)
  gcongr with w hw
  have hwV : w ∈ V := Finset.mem_of_mem_erase hw
  exact one_sub_ge_one_fourth_rpow (hp0 w hwV) (hp1 w hwV)

/-- If every active station `w ∈ V` transmits with probability `p w ∈ [0, 1 / 2]` and `p v > 0`
for `v ∈ V`, then `p v * (1 / 4) ^ (roundSigma V p) < stationRoundSuccessProb V p v`. -/
theorem stationRoundSuccessProb_gt {α : Type*} [DecidableEq α] {V : Finset α} {p : α → ℝ}
    {v : α} (hv : v ∈ V) (hpv : 0 < p v) (hp0 : ∀ w ∈ V, 0 ≤ p w)
    (hp1 : ∀ w ∈ V, p w ≤ 1 / 2) :
    p v * (1 / 4 : ℝ) ^ (roundSigma V p) < stationRoundSuccessProb V p v := by
  have hlt : (1 / 4 : ℝ) ^ (roundSigma V p) < (1 / 4 : ℝ) ^ (roundSigma V p - p v) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
  exact (mul_lt_mul_of_pos_left hlt hpv).trans_le (stationRoundSuccessProb_ge hv hp0 hp1)

/-- If every active station `w ∈ V` transmits with probability `p w ∈ [0, 1 / 2]`,
`roundSigma V p ≤ 2`, and `p v > 0` for `v ∈ V`, then
`p v / 16 < stationRoundSuccessProb V p v`. -/
theorem stationRoundSuccessProb_gt_div_sixteen {α : Type*} [DecidableEq α] {V : Finset α}
    {p : α → ℝ} {v : α} (hv : v ∈ V) (hpv : 0 < p v) (hp0 : ∀ w ∈ V, 0 ≤ p w)
    (hp1 : ∀ w ∈ V, p w ≤ 1 / 2) (hσ : roundSigma V p ≤ 2) :
    p v / 16 < stationRoundSuccessProb V p v := by
  have hrpow : (1 / 4 : ℝ) ^ (2 : ℝ) ≤ (1 / 4 : ℝ) ^ (roundSigma V p) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ
  have h16 : p v / 16 ≤ p v * (1 / 4 : ℝ) ^ (roundSigma V p) := by
    have hsq : (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 := by norm_num
    calc
      p v / 16 = p v * (1 / 4 : ℝ) ^ (2 : ℝ) := by rw [hsq]; ring
      _ ≤ p v * (1 / 4 : ℝ) ^ (roundSigma V p) :=
        mul_le_mul_of_nonneg_left hrpow (le_of_lt hpv)
  exact h16.trans_lt (stationRoundSuccessProb_gt hv hpv hp0 hp1)

/-- If every active station `w ∈ V` transmits with probability `p w ∈ [0, 1 / 2]`, then
`roundSigma V p * (1 / 4) ^ (roundSigma V p) ≤ totalRoundSuccessProb V p`. -/
theorem totalRoundSuccessProb_ge {α : Type*} [DecidableEq α] {V : Finset α} {p : α → ℝ}
    (hp0 : ∀ w ∈ V, 0 ≤ p w) (hp1 : ∀ w ∈ V, p w ≤ 1 / 2) :
    roundSigma V p * (1 / 4 : ℝ) ^ (roundSigma V p) ≤ totalRoundSuccessProb V p := by
  rw [totalRoundSuccessProb_def, roundSigma_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hrpow : (1 / 4 : ℝ) ^ (roundSigma V p) ≤ (1 / 4 : ℝ) ^ (roundSigma V p - p v) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hp0 v hv])
  exact (mul_le_mul_of_nonneg_left hrpow (hp0 v hv)).trans (stationRoundSuccessProb_ge hv hp0 hp1)

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    have hsplit : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  exact hexp1

/-- For every `s ∈ [1 / 2, 2]`, `1 / 8 ≤ s * (1 / 4) ^ s`. -/
theorem one_eighth_le_mul_one_fourth_rpow {s : ℝ} (hs1 : 1 / 2 ≤ s) (hs2 : s ≤ 2) :
    (1 / 8 : ℝ) ≤ s * (1 / 4 : ℝ) ^ s := by
  rcases le_total s 1 with hs_le | hs_ge
  · have hrpow : (1 / 4 : ℝ) ^ (1 : ℝ) ≤ (1 / 4 : ℝ) ^ s :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs_le
    rw [Real.rpow_one] at hrpow; nlinarith
  · set u : ℝ := 2 - s
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hrpow_eq : (1 / 4 : ℝ) ^ s = (1 / 16 : ℝ) * Real.exp (u * Real.log 4) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have h16 : (1 / 16 : ℝ) = Real.exp (Real.log (1 / 16 : ℝ)) :=
        (Real.exp_log (by norm_num)).symm
      rw [h16, ← Real.exp_add]; congr 1
      have hlog4 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
      have hlog16 : Real.log (1 / 16 : ℝ) = -2 * Real.log 4 := by
        have hsq : (1 / 16 : ℝ) = (4 : ℝ)⁻¹ ^ (2 : ℕ) := by norm_num
        rw [hsq, Real.log_pow, Real.log_inv]; ring
      rw [hlog4, hlog16]; ring
    have hexp_ge : 1 + u ≤ Real.exp (u * Real.log 4) := by
      have hmul : u ≤ u * Real.log 4 := le_mul_of_one_le_right hu0 one_le_log_four
      linarith [Real.add_one_le_exp (u * Real.log 4)]
    have hquad : 2 ≤ s * (1 + u) := by
      have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
      have hid : s * (1 + u) = 2 + u * (1 - u) := by dsimp [u]; ring
      linarith
    rw [hrpow_eq]
    have hmul : s * (1 + u) ≤ s * Real.exp (u * Real.log 4) :=
      mul_le_mul_of_nonneg_left hexp_ge (by linarith)
    linarith

/-- If every active station `w ∈ V` transmits with probability `p w ∈ [0, 1 / 2]` and
`1 / 2 ≤ roundSigma V p ≤ 2`, then `1 / 8 ≤ totalRoundSuccessProb V p`. -/
theorem totalRoundSuccessProb_ge_one_eighth {α : Type*} [DecidableEq α] {V : Finset α}
    {p : α → ℝ} (hp0 : ∀ w ∈ V, 0 ≤ p w) (hp1 : ∀ w ∈ V, p w ≤ 1 / 2)
    (hσ1 : 1 / 2 ≤ roundSigma V p) (hσ2 : roundSigma V p ≤ 2) :
    1 / 8 ≤ totalRoundSuccessProb V p :=
  (one_eighth_le_mul_one_fourth_rpow hσ1 hσ2).trans (totalRoundSuccessProb_ge hp0 hp1)

/-! ### Meaningful rounds and block decomposition -/

/-- The window `[W.wakeTime v, W.wakeTime v + D)` of `D` global rounds after activation of `v`. -/
def stationMeaningfulRounds {N : ℕ} (W : WakeUpPattern N) (D : ℕ) (v : Fin N) : Finset ℕ :=
  Finset.Ico (W.wakeTime v) (W.wakeTime v + D)

theorem stationMeaningfulRounds_def {N : ℕ} (W : WakeUpPattern N) (D : ℕ) (v : Fin N) :
    stationMeaningfulRounds W D v = Finset.Ico (W.wakeTime v) (W.wakeTime v + D) := by rfl

@[simp, grind =]
theorem mem_stationMeaningfulRounds_iff {N : ℕ} (W : WakeUpPattern N) (D : ℕ) (v : Fin N)
    (t : ℕ) :
    t ∈ stationMeaningfulRounds W D v ↔ W.wakeTime v ≤ t ∧ t < W.wakeTime v + D := by
  simp [stationMeaningfulRounds]

/-- Characterization of `stationMeaningfulRounds` via `W.localRound v t ≤ D`. -/
theorem mem_stationMeaningfulRounds_iff_localRound_le {N : ℕ} (W : WakeUpPattern N) (D : ℕ)
    (v : Fin N) (t : ℕ) :
    t ∈ stationMeaningfulRounds W D v ↔ W.wakeTime v ≤ t ∧ W.localRound v t ≤ D := by
  rw [mem_stationMeaningfulRounds_iff]
  exact and_congr_right fun hwt ↦ by rw [WakeUpPattern.localRound_le_iff hwt]; omega

@[simp, grind =]
theorem card_stationMeaningfulRounds {N : ℕ} (W : WakeUpPattern N) (D : ℕ) (v : Fin N) :
    (stationMeaningfulRounds W D v).card = D := by
  simp [stationMeaningfulRounds]

/-- The union of meaningful round windows `[W.wakeTime v, W.wakeTime v + D)` over `v ∈ W.active`. -/
def meaningfulRounds {N : ℕ} (W : WakeUpPattern N) (D : ℕ) : Finset ℕ :=
  W.active.biUnion (stationMeaningfulRounds W D)

theorem meaningfulRounds_def {N : ℕ} (W : WakeUpPattern N) (D : ℕ) :
    meaningfulRounds W D = W.active.biUnion (stationMeaningfulRounds W D) := by rfl

@[simp, grind =]
theorem mem_meaningfulRounds_iff {N : ℕ} (W : WakeUpPattern N) (D : ℕ) (t : ℕ) :
    t ∈ meaningfulRounds W D ↔ ∃ v ∈ W.active, t ∈ stationMeaningfulRounds W D v := by
  simp [meaningfulRounds]

/-- Each active station's meaningful window is contained in `meaningfulRounds W D`. -/
theorem stationMeaningfulRounds_subset_meaningfulRounds {N : ℕ} (W : WakeUpPattern N) (D : ℕ)
    {v : Fin N} (hv : v ∈ W.active) : stationMeaningfulRounds W D v ⊆ meaningfulRounds W D :=
  Finset.subset_biUnion_of_mem (stationMeaningfulRounds W D) hv

/-- When at most `k` stations are activated (`W.active.card ≤ k`) and each station's protocol
execution lasts `D` rounds, the total number of meaningful global rounds is at most `k * D`. -/
theorem card_meaningfulRounds_le {N : ℕ} (W : WakeUpPattern N) (k D : ℕ)
    (hk : W.active.card ≤ k) : (meaningfulRounds W D).card ≤ k * D := by
  rw [meaningfulRounds_def]
  calc (W.active.biUnion (stationMeaningfulRounds W D)).card
      ≤ ∑ v ∈ W.active, (stationMeaningfulRounds W D v).card := Finset.card_biUnion_le
    _ = W.active.card * D := by simp
    _ ≤ k * D := Nat.mul_le_mul_right D hk

private lemma Ico_union_Ico_of_not_disjoint {a₁ b₁ a₂ b₂ : ℕ}
    (h : ¬ Disjoint (Finset.Ico a₁ b₁) (Finset.Ico a₂ b₂)) :
    Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂ = Finset.Ico (min a₁ a₂) (max b₁ b₂) := by
  rcases Finset.not_disjoint_iff.mp h with ⟨x, hx₁, hx₂⟩
  rw [Finset.mem_Ico] at hx₁ hx₂
  ext y; simp only [Finset.mem_union, Finset.mem_Ico, min_le_iff, lt_max_iff]; omega

private lemma exists_pairwiseDisjoint_interval_merge :
    ∀ (n : ℕ) (B : Finset (ℕ × ℕ)), B.card ≤ n → (∀ iv ∈ B, iv.1 ≤ iv.2) →
      ∃ B' : Finset (ℕ × ℕ),
        B'.card ≤ B.card ∧ (∀ J ∈ B', J.1 ≤ J.2) ∧
        (B' : Set (ℕ × ℕ)).PairwiseDisjoint (fun J ↦ Finset.Ico J.1 J.2) ∧
        B'.biUnion (fun J ↦ Finset.Ico J.1 J.2) = B.biUnion (fun iv ↦ Finset.Ico iv.1 iv.2) ∧
        ∀ iv ∈ B, ∃ J ∈ B', Finset.Ico iv.1 iv.2 ⊆ Finset.Ico J.1 J.2
  | 0, B, hcard, _ => by
    have hB : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hB; exact ⟨∅, le_rfl, by simp, by simp, rfl, by simp⟩
  | n + 1, B, hcard, hle => by
    classical
    by_cases hdisj : (B : Set (ℕ × ℕ)).PairwiseDisjoint (fun iv ↦ Finset.Ico iv.1 iv.2)
    · exact ⟨B, le_rfl, hle, hdisj, rfl, fun iv hiv ↦ ⟨iv, hiv, Finset.Subset.refl _⟩⟩
    · simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, not_forall] at hdisj
      rcases hdisj with ⟨iv₁, hiv₁, iv₂, hiv₂, hne, hnd⟩
      let M : ℕ × ℕ := (min iv₁.1 iv₂.1, max iv₁.2 iv₂.2)
      let B₁ : Finset (ℕ × ℕ) := insert M ((B.erase iv₁).erase iv₂)
      have hcard_er2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, hiv₂⟩)
      have hcard_er1 := Finset.card_erase_add_one hiv₁
      have hins : B₁.card ≤ ((B.erase iv₁).erase iv₂).card + 1 := Finset.card_insert_le _ _
      have hB₁_lt : B₁.card < B.card := by omega
      have hM_le : M.1 ≤ M.2 := by have := hle iv₁ hiv₁; dsimp [M]; omega
      have hle₁ : ∀ J ∈ B₁, J.1 ≤ J.2 := fun J hJ ↦ by
        rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · exact hM_le
        · exact hle J (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hJ'))
      have hM_eq : Finset.Ico iv₁.1 iv₁.2 ∪ Finset.Ico iv₂.1 iv₂.2 = Finset.Ico M.1 M.2 :=
        Ico_union_Ico_of_not_disjoint hnd
      have hbiUnion :
          B₁.biUnion (fun J ↦ Finset.Ico J.1 J.2) = B.biUnion (fun iv ↦ Finset.Ico iv.1 iv.2) := by
        ext x; simp only [B₁, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨J, rfl | ⟨_, _, hJB⟩, hx⟩
          · rw [← hM_eq, Finset.mem_union] at hx
            exact hx.elim (fun hx₁ ↦ ⟨iv₁, hiv₁, hx₁⟩) (fun hx₂ ↦ ⟨iv₂, hiv₂, hx₂⟩)
          · exact ⟨J, hJB, hx⟩
        · rintro ⟨iv, hivB, hx⟩
          by_cases h1 : iv = iv₁
          · subst h1; exact ⟨M, Or.inl rfl, by rw [← hM_eq]; exact Finset.mem_union_left _ hx⟩
          · by_cases h2 : iv = iv₂
            · subst h2; exact ⟨M, Or.inl rfl, by rw [← hM_eq]; exact Finset.mem_union_right _ hx⟩
            · exact ⟨iv, Or.inr ⟨h2, h1, hivB⟩, hx⟩
      have hsub₁ : ∀ iv ∈ B, ∃ J ∈ B₁, Finset.Ico iv.1 iv.2 ⊆ Finset.Ico J.1 J.2 := fun iv hivB ↦ by
        by_cases h1 : iv = iv₁
        · subst h1
          exact ⟨M, Finset.mem_insert_self _ _, by rw [← hM_eq]; exact Finset.subset_union_left⟩
        · by_cases h2 : iv = iv₂
          · subst h2
            exact ⟨M, Finset.mem_insert_self _ _, by rw [← hM_eq]; exact Finset.subset_union_right⟩
          · refine ⟨iv, Finset.mem_insert_of_mem ?_, Finset.Subset.refl _⟩
            exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hivB⟩⟩
      rcases exists_pairwiseDisjoint_interval_merge n B₁ (by omega) hle₁ with
        ⟨B', hcard', hle', hdisj', hbi', hsub'⟩
      refine ⟨B', hcard'.trans hB₁_lt.le, hle', hdisj', hbi'.trans hbiUnion, fun iv hivB ↦ ?_⟩
      rcases hsub₁ iv hivB with ⟨J₁, hJ₁, hs₁⟩
      rcases hsub' J₁ hJ₁ with ⟨J₂, hJ₂, hs₂⟩
      exact ⟨J₂, hJ₂, hs₁.trans hs₂⟩

/-- For any wake-up pattern `W` with `W.active.card ≤ k` and protocol duration `D`,
`meaningfulRounds W D` partitions into a set `B` of at most `k` pairwise-disjoint intervals
`[J.1, J.2)` of length `≤ k * D`, each containing the meaningful window of every active station
that intersects it. -/
theorem exists_block_partition {N : ℕ} (W : WakeUpPattern N) (k D : ℕ)
    (hk : W.active.card ≤ k) :
    ∃ B : Finset (ℕ × ℕ),
      B.card ≤ k ∧ (∀ J ∈ B, J.1 ≤ J.2 ∧ J.2 - J.1 ≤ k * D) ∧
      (B : Set (ℕ × ℕ)).PairwiseDisjoint (fun J ↦ Finset.Ico J.1 J.2) ∧
      B.biUnion (fun J ↦ Finset.Ico J.1 J.2) = meaningfulRounds W D ∧
      ∀ v ∈ W.active, ∃ J ∈ B,
        stationMeaningfulRounds W D v ⊆ Finset.Ico J.1 J.2 := by
  classical
  let B₀ : Finset (ℕ × ℕ) := W.active.image fun v ↦ (W.wakeTime v, W.wakeTime v + D)
  have hB₀_card : B₀.card ≤ W.active.card := Finset.card_image_le
  have hB₀_le : ∀ J ∈ B₀, J.1 ≤ J.2 := by
    intro J hJ; rcases Finset.mem_image.mp hJ with ⟨v, _, rfl⟩; exact Nat.le_add_right _ _
  have hB₀_biUnion : B₀.biUnion (fun J ↦ Finset.Ico J.1 J.2) = meaningfulRounds W D := by
    ext x; simp [B₀, meaningfulRounds, stationMeaningfulRounds]
  rcases exists_pairwiseDisjoint_interval_merge W.active.card B₀ hB₀_card hB₀_le with
    ⟨B, hcard, hle, hdisj, hbi, hsub⟩
  refine ⟨B, hcard.trans (hB₀_card.trans hk), ?_, hdisj, hbi.trans hB₀_biUnion, fun v hv ↦
    hsub _ (Finset.mem_image_of_mem _ hv)⟩
  intro J hJ; refine ⟨hle J hJ, ?_⟩
  have hsub_m : Finset.Ico J.1 J.2 ⊆ meaningfulRounds W D := by
    rw [← hB₀_biUnion, ← hbi]
    exact Finset.subset_biUnion_of_mem (fun iv : ℕ × ℕ ↦ Finset.Ico iv.1 iv.2) hJ
  exact (Nat.card_Ico J.1 J.2).symm.trans_le
    ((Finset.card_le_card hsub_m).trans (card_meaningfulRounds_le W k D hk))

/-! ### Finite-duration schedules, silent-round compression, and canonical wake-up patterns -/

/-- A schedule `S : Schedule N` has finite duration `D` if no station transmits at any local clock
round strictly greater than `D`. -/
def HasDuration {N : ℕ} (S : Schedule N) (D : ℕ) : Prop :=
  ∀ v r, D < r → S v r = false

theorem HasDuration_def {N : ℕ} (S : Schedule N) (D : ℕ) :
    HasDuration S D = (∀ v r, D < r → S v r = false) := by rfl

@[simp, grind =]
theorem hasDuration_iff {N : ℕ} (S : Schedule N) (D : ℕ) :
    HasDuration S D ↔ ∀ v r, D < r → S v r = false := by rfl

/-- Outside `meaningfulRounds W D`, a schedule of duration `D` produces no transmissions in the
no-acknowledgment setting. -/
theorem not_transmitsNoAck_of_notMem_meaningfulRounds {N D : ℕ} {S : Schedule N}
    (hD : HasDuration S D) {W : WakeUpPattern N} {t : ℕ}
    (ht : t ∉ meaningfulRounds W D) (v : Fin N) :
    ¬ transmitsNoAck S W v t := by
  rintro htx
  rcases (transmitsNoAck_iff S W v t).mp htx with ⟨⟨hv, hwt⟩, hS⟩
  have hnot_v : t ∉ stationMeaningfulRounds W D v := fun hm ↦
    ht (stationMeaningfulRounds_subset_meaningfulRounds W D hv hm)
  rw [mem_stationMeaningfulRounds_iff_localRound_le] at hnot_v
  have hgt : D < W.localRound v t := by omega
  rw [hD v _ hgt] at hS
  exact Bool.false_ne_true hS

/-- Delete a silent global round `t₀` by shifting forward-activated stations (`wakeTime v > t₀`)
back by one global round while keeping `active` and earlier activation times unchanged. -/
def compressWakeUpAt {N : ℕ} (W : WakeUpPattern N) (t₀ : ℕ) : WakeUpPattern N where
  active := W.active
  wakeTime v := if W.wakeTime v ≤ t₀ then W.wakeTime v else W.wakeTime v - 1

theorem compressWakeUpAt_def {N : ℕ} (W : WakeUpPattern N) (t₀ : ℕ) :
    compressWakeUpAt W t₀ =
      ⟨W.active, fun v ↦ if W.wakeTime v ≤ t₀ then W.wakeTime v else W.wakeTime v - 1⟩ := by rfl

@[simp, grind =]
theorem compressWakeUpAt_active {N : ℕ} (W : WakeUpPattern N) (t₀ : ℕ) :
    (compressWakeUpAt W t₀).active = W.active := by rfl

@[simp, grind =]
theorem compressWakeUpAt_wakeTime {N : ℕ} (W : WakeUpPattern N) (t₀ : ℕ) (v : Fin N) :
    (compressWakeUpAt W t₀).wakeTime v =
      if W.wakeTime v ≤ t₀ then W.wakeTime v else W.wakeTime v - 1 := by rfl

private lemma transmitsNoAck_compressWakeUpAt_iff {N D : ℕ} {S : Schedule N}
    (hD : HasDuration S D) {W : WakeUpPattern N} {t₀ : ℕ}
    (ht₀ : t₀ ∉ meaningfulRounds W D) (v : Fin N) (t : ℕ) :
    transmitsNoAck S (compressWakeUpAt W t₀) v t ↔
      transmitsNoAck S W v (if t < t₀ then t else t + 1) := by
  by_cases hlt : t < t₀
  · simp only [hlt, ↓reduceIte, transmitsNoAck_iff, compressWakeUpAt_active,
      WakeUpPattern.localRound_def, compressWakeUpAt_wakeTime]
    by_cases hwt : W.wakeTime v ≤ t₀
    · simp [hwt]
    · simp only [hwt, ↓reduceIte]
      constructor <;> rintro ⟨⟨_, hle⟩, _⟩ <;> omega
  · simp only [hlt, ↓reduceIte, transmitsNoAck_iff, compressWakeUpAt_active,
      WakeUpPattern.localRound_def, compressWakeUpAt_wakeTime]
    by_cases hv : v ∈ W.active
    · by_cases hwt : W.wakeTime v ≤ t₀
      · simp only [hwt, ↓reduceIte]
        have hnot_v : t₀ ∉ stationMeaningfulRounds W D v := fun hm ↦
          ht₀ (stationMeaningfulRounds_subset_meaningfulRounds W D hv hm)
        rw [mem_stationMeaningfulRounds_iff] at hnot_v
        have hS1 : S v (t - W.wakeTime v + 1) = false := hD v _ (by omega)
        have hS2 : S v (t + 1 - W.wakeTime v + 1) = false := hD v _ (by omega)
        simp [hS1, hS2]
      · simp only [hwt, ↓reduceIte]
        constructor
        · rintro ⟨⟨_, hle⟩, hS⟩
          refine ⟨⟨hv, by omega⟩, ?_⟩
          rwa [show t + 1 - W.wakeTime v + 1 = t - (W.wakeTime v - 1) + 1 by omega]
        · rintro ⟨⟨_, hle⟩, hS⟩
          refine ⟨⟨hv, by omega⟩, ?_⟩
          rwa [show t - (W.wakeTime v - 1) + 1 = t + 1 - W.wakeTime v + 1 by omega]
    · simp [hv]

private lemma succeedsAtNoAck_compressWakeUpAt_iff {N D : ℕ} {S : Schedule N}
    (hD : HasDuration S D) {W : WakeUpPattern N} {t₀ : ℕ}
    (ht₀ : t₀ ∉ meaningfulRounds W D) (v : Fin N) (t : ℕ) :
    succeedsAtNoAck S (compressWakeUpAt W t₀) v t ↔
      succeedsAtNoAck S W v (if t < t₀ then t else t + 1) := by
  rw [succeedsAtNoAck_def, succeedsAtNoAck_def]
  have htx : transmittingNoAck S (compressWakeUpAt W t₀) t =
      transmittingNoAck S W (if t < t₀ then t else t + 1) := by
    ext u
    rw [mem_transmittingNoAck_iff, mem_transmittingNoAck_iff]
    exact transmitsNoAck_compressWakeUpAt_iff hD ht₀ u t
  rw [htx]

private lemma not_succeedsAtAck_of_notMem_meaningfulRounds {N D : ℕ} {S : Schedule N}
    (hD : HasDuration S D) {W : WakeUpPattern N} {t₀ : ℕ}
    (ht₀ : t₀ ∉ meaningfulRounds W D) (u : Fin N) :
    ¬ succeedsAtAck S W u t₀ := by
  intro hs
  exact not_transmitsNoAck_of_notMem_meaningfulRounds hD ht₀ u
    (transmitsNoAck_of_transmitsAck ((succeedsAtAck_iff S W u t₀).mp hs).1)

private lemma succeededBeforeAck_succ_of_notMem_meaningfulRounds {N D : ℕ} {S : Schedule N}
    (hD : HasDuration S D) {W : WakeUpPattern N} {t₀ : ℕ}
    (ht₀ : t₀ ∉ meaningfulRounds W D) :
    succeededBeforeAck S W (t₀ + 1) = succeededBeforeAck S W t₀ := by
  ext u
  rw [mem_succeededBeforeAck_succ_iff]
  simp [not_succeedsAtAck_of_notMem_meaningfulRounds hD ht₀ u]

private lemma succeededBeforeAck_compressWakeUpAt {N D : ℕ} {S : Schedule N}
    (hD : HasDuration S D) {W : WakeUpPattern N} {t₀ : ℕ}
    (ht₀ : t₀ ∉ meaningfulRounds W D) :
    ∀ t : ℕ, succeededBeforeAck S (compressWakeUpAt W t₀) t =
      succeededBeforeAck S W (if t ≤ t₀ then t else t + 1)
  | 0 => by simp
  | t + 1 => by
    have ih := succeededBeforeAck_compressWakeUpAt hD ht₀ t
    have hsucc_t₀ := succeededBeforeAck_succ_of_notMem_meaningfulRounds hD ht₀
    have htime_eq :
        succeededBeforeAck S (compressWakeUpAt W t₀) t =
          succeededBeforeAck S W (if t < t₀ then t else t + 1) := by
      rw [ih]
      by_cases hlt : t < t₀
      · have hle : t ≤ t₀ := hlt.le
        simp [hlt, hle]
      · by_cases heq : t = t₀
        · subst heq; simp [hsucc_t₀]
        · have hnot_le : ¬ t ≤ t₀ := by omega
          simp [hlt, hnot_le]
    have htx_eq :
        transmittingAck S (compressWakeUpAt W t₀) t =
          transmittingAck S W (if t < t₀ then t else t + 1) := by
      ext v
      rw [mem_transmittingAck_iff, mem_transmittingAck_iff, transmitsAck_iff, transmitsAck_iff]
      have hnoack := transmitsNoAck_compressWakeUpAt_iff hD ht₀ v t
      rw [transmitsNoAck_iff, transmitsNoAck_iff] at hnoack
      rw [compressWakeUpAt_active, htime_eq]
      tauto
    have hs_eq : ∀ u, succeedsAtAck S (compressWakeUpAt W t₀) u t ↔
        succeedsAtAck S W u (if t < t₀ then t else t + 1) := fun u ↦ by
      rw [succeedsAtAck_def, succeedsAtAck_def, htx_eq]
    ext u
    rw [mem_succeededBeforeAck_succ_iff, hs_eq u, htime_eq]
    by_cases hlt : t < t₀
    · have hle : t + 1 ≤ t₀ := hlt
      simp only [hlt, hle, ↓reduceIte]
      exact (mem_succeededBeforeAck_succ_iff S W u t).symm
    · have hnot_le : ¬ t + 1 ≤ t₀ := by omega
      simp only [hlt, hnot_le, ↓reduceIte]
      exact (mem_succeededBeforeAck_succ_iff S W u (t + 1)).symm

private lemma succeedsAtAck_compressWakeUpAt_iff {N D : ℕ} {S : Schedule N}
    (hD : HasDuration S D) {W : WakeUpPattern N} {t₀ : ℕ}
    (ht₀ : t₀ ∉ meaningfulRounds W D) (v : Fin N) (t : ℕ) :
    succeedsAtAck S (compressWakeUpAt W t₀) v t ↔
      succeedsAtAck S W v (if t < t₀ then t else t + 1) := by
  rw [succeedsAtAck_def, succeedsAtAck_def]
  have hsucc := succeededBeforeAck_compressWakeUpAt hD ht₀ t
  have hsucc_t₀ := succeededBeforeAck_succ_of_notMem_meaningfulRounds hD ht₀
  have htime_eq :
      succeededBeforeAck S (compressWakeUpAt W t₀) t =
        succeededBeforeAck S W (if t < t₀ then t else t + 1) := by
    rw [hsucc]
    by_cases hlt : t < t₀
    · have hle : t ≤ t₀ := hlt.le
      simp [hlt, hle]
    · by_cases heq : t = t₀
      · subst heq; simp [hsucc_t₀]
      · have hnot_le : ¬ t ≤ t₀ := by omega
        simp [hlt, hnot_le]
  have htx : transmittingAck S (compressWakeUpAt W t₀) t =
      transmittingAck S W (if t < t₀ then t else t + 1) := by
    ext u
    rw [mem_transmittingAck_iff, mem_transmittingAck_iff, transmitsAck_iff, transmitsAck_iff]
    have hnoack := transmitsNoAck_compressWakeUpAt_iff hD ht₀ u t
    rw [transmitsNoAck_iff, transmitsNoAck_iff] at hnoack
    rw [compressWakeUpAt_active, htime_eq]
    tauto
  rw [htx]

/-- Deleting a non-meaningful global round `t₀ ∉ meaningfulRounds W D` preserves both
`succeedsWithinNoAck` and `succeedsWithinAck` for every active station and every latency bound `L`
whenever `HasDuration S D`. -/
theorem succeedsWithin_compressWakeUpAt_iff {N D : ℕ} {S : Schedule N} (hD : HasDuration S D)
    {W : WakeUpPattern N} {t₀ : ℕ} (ht₀ : t₀ ∉ meaningfulRounds W D)
    {v : Fin N} (hv : v ∈ W.active) (L : ℕ) :
    (succeedsWithinNoAck S (compressWakeUpAt W t₀) v L ↔ succeedsWithinNoAck S W v L) ∧
      (succeedsWithinAck S (compressWakeUpAt W t₀) v L ↔ succeedsWithinAck S W v L) := by
  have hno_beyond_noack : ∀ (W' : WakeUpPattern N) (d : ℕ), D ≤ d →
      ¬ succeedsAtNoAck S W' v (W'.wakeTime v + d) := by
    intro W' d hd hs
    rcases (transmitsNoAck_iff S W' v _).mp ((succeedsAtNoAck_iff S W' v _).mp hs).1 with ⟨_, hS⟩
    rw [WakeUpPattern.localRound_add, hD v (d + 1) (by omega)] at hS
    exact Bool.false_ne_true hS
  have hno_beyond_ack : ∀ (W' : WakeUpPattern N) (d : ℕ), D ≤ d →
      ¬ succeedsAtAck S W' v (W'.wakeTime v + d) := by
    intro W' d hd hs
    rcases (succeedsAtAck_iff S W' v _).mp hs with ⟨htx, _⟩
    rcases (transmitsNoAck_iff S W' v _).mp (transmitsNoAck_of_transmitsAck htx) with ⟨_, hS⟩
    rw [WakeUpPattern.localRound_add, hD v (d + 1) (by omega)] at hS
    exact Bool.false_ne_true hS
  rw [succeedsWithinNoAck_iff_exists_lt, succeedsWithinNoAck_iff_exists_lt,
    succeedsWithinAck_iff_exists_lt, succeedsWithinAck_iff_exists_lt]
  by_cases hwt : W.wakeTime v ≤ t₀
  · have hnot_v : t₀ ∉ stationMeaningfulRounds W D v := fun hm ↦
      ht₀ (stationMeaningfulRounds_subset_meaningfulRounds W D hv hm)
    rw [mem_stationMeaningfulRounds_iff] at hnot_v
    have hwtD : W.wakeTime v + D ≤ t₀ := by omega
    have hwt' : (compressWakeUpAt W t₀).wakeTime v = W.wakeTime v := by simp [hwt]
    constructor
    · refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
      by_cases hd : d < D
      · rw [hwt', succeedsAtNoAck_compressWakeUpAt_iff hD ht₀]
        have hlt : W.wakeTime v + d < t₀ := by omega
        simp [hlt]
      · exact iff_of_false (hno_beyond_noack _ d (by omega)) (hno_beyond_noack _ d (by omega))
    · refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
      by_cases hd : d < D
      · rw [hwt', succeedsAtAck_compressWakeUpAt_iff hD ht₀]
        have hlt : W.wakeTime v + d < t₀ := by omega
        simp [hlt]
      · exact iff_of_false (hno_beyond_ack _ d (by omega)) (hno_beyond_ack _ d (by omega))
  · have hwt' : (compressWakeUpAt W t₀).wakeTime v = W.wakeTime v - 1 := by simp [hwt]
    constructor
    · refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
      rw [hwt', succeedsAtNoAck_compressWakeUpAt_iff hD ht₀]
      have hnot_lt : ¬ W.wakeTime v - 1 + d < t₀ := by omega
      simp only [hnot_lt, ↓reduceIte]
      rw [show W.wakeTime v - 1 + d + 1 = W.wakeTime v + d by omega]
    · refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
      rw [hwt', succeedsAtAck_compressWakeUpAt_iff hD ht₀]
      have hnot_lt : ¬ W.wakeTime v - 1 + d < t₀ := by omega
      simp only [hnot_lt, ↓reduceIte]
      rw [show W.wakeTime v - 1 + d + 1 = W.wakeTime v + d by omega]

private def zeroInactiveWakeUp {N : ℕ} (W : WakeUpPattern N) : WakeUpPattern N where
  active := W.active
  wakeTime v := if v ∈ W.active then W.wakeTime v else 0

private lemma zeroInactiveWakeUp_equiv {N : ℕ} (W : WakeUpPattern N) :
    (zeroInactiveWakeUp W).active = W.active ∧
      (∀ v ∈ W.active, (zeroInactiveWakeUp W).wakeTime v = W.wakeTime v) ∧
      (∀ v ∉ W.active, (zeroInactiveWakeUp W).wakeTime v = 0) ∧
      ∀ (S : Schedule N) (v : Fin N), v ∈ W.active → ∀ L : ℕ,
        (succeedsWithinNoAck S (zeroInactiveWakeUp W) v L ↔ succeedsWithinNoAck S W v L) ∧
        (succeedsWithinAck S (zeroInactiveWakeUp W) v L ↔ succeedsWithinAck S W v L) := by
  have htx_noack : ∀ (S : Schedule N) (t : ℕ),
      transmittingNoAck S (zeroInactiveWakeUp W) t = transmittingNoAck S W t := by
    intro S t; ext u
    simp only [mem_transmittingNoAck_iff, transmitsNoAck_iff, WakeUpPattern.localRound_def,
      zeroInactiveWakeUp]
    by_cases hu : u ∈ W.active <;> simp [hu]
  have hsucc_ack : ∀ (S : Schedule N) (t : ℕ),
      succeededBeforeAck S (zeroInactiveWakeUp W) t = succeededBeforeAck S W t := by
    intro S t
    induction t with
    | zero => simp
    | succ t ih =>
      have htx_ack : transmittingAck S (zeroInactiveWakeUp W) t = transmittingAck S W t := by
        ext u; simp only [mem_transmittingAck_iff, transmitsAck_iff, ih,
          WakeUpPattern.localRound_def]
        change ((u ∈ W.active ∧ (if u ∈ W.active then W.wakeTime u else 0) ≤ t ∧ _) ∧
          S u (t - (if u ∈ W.active then W.wakeTime u else 0) + 1) = true) ↔ _
        by_cases hu : u ∈ W.active <;> simp [hu]
      ext u
      rw [mem_succeededBeforeAck_succ_iff, mem_succeededBeforeAck_succ_iff,
        succeedsAtAck_def, succeedsAtAck_def, htx_ack, ih]
  refine ⟨rfl, fun v hv ↦ by simp [zeroInactiveWakeUp, hv],
    fun v hv ↦ by simp [zeroInactiveWakeUp, hv], fun S v hv L ↦ ?_⟩
  have hwt_v : (zeroInactiveWakeUp W).wakeTime v = W.wakeTime v := by simp [zeroInactiveWakeUp, hv]
  rw [succeedsWithinNoAck_iff_exists_lt, succeedsWithinNoAck_iff_exists_lt,
    succeedsWithinAck_iff_exists_lt, succeedsWithinAck_iff_exists_lt, hwt_v]
  refine ⟨exists_congr fun d ↦ and_congr_right fun _ ↦ ?_,
    exists_congr fun d ↦ and_congr_right fun _ ↦ ?_⟩
  · rw [succeedsAtNoAck_def, succeedsAtNoAck_def, htx_noack]
  · rw [succeedsAtAck_def, succeedsAtAck_def]
    have htx_ack : ∀ t, transmittingAck S (zeroInactiveWakeUp W) t = transmittingAck S W t := by
      intro t; ext u; simp only [mem_transmittingAck_iff, transmitsAck_iff, hsucc_ack S t,
        WakeUpPattern.localRound_def]
      change ((u ∈ W.active ∧ (if u ∈ W.active then W.wakeTime u else 0) ≤ t ∧ _) ∧
        S u (t - (if u ∈ W.active then W.wakeTime u else 0) + 1) = true) ↔ _
      by_cases hu : u ∈ W.active <;> simp [hu]
    rw [htx_ack]

private lemma exists_compressed_wakeUpPattern_aux {N k D : ℕ} :
    ∀ (n : ℕ) (W : WakeUpPattern N),
      W.active.card ≤ k →
      (∑ u ∈ W.active, W.wakeTime u) ≤ n →
      ∃ W' : WakeUpPattern N,
        W'.active = W.active ∧
        (∀ v ∈ W'.active, W'.wakeTime v ≤ (k - 1) * D) ∧
        ∀ (S : Schedule N), HasDuration S D → ∀ v ∈ W.active, ∀ L : ℕ,
          (succeedsWithinNoAck S W' v L ↔ succeedsWithinNoAck S W v L) ∧
          (succeedsWithinAck S W' v L ↔ succeedsWithinAck S W v L)
  | 0, W, _, hsum => by
    refine ⟨W, rfl, fun v hv ↦ ?_, fun _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩
    have h0 : W.wakeTime v ≤ ∑ u ∈ W.active, W.wakeTime u :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
    omega
  | n + 1, W, hk, hsum => by
    classical
    by_cases hbound : ∀ v ∈ W.active, W.wakeTime v ≤ (k - 1) * D
    · exact ⟨W, rfl, hbound, fun _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩
    · push Not at hbound
      rcases hbound with ⟨v₀, hv₀, hgt₀⟩
      let R := Finset.range (W.wakeTime v₀)
      let M_other := (W.active.erase v₀).biUnion (stationMeaningfulRounds W D)
      have hcard_other : M_other.card ≤ (k - 1) * D := by
        calc M_other.card
            ≤ ∑ u ∈ W.active.erase v₀, (stationMeaningfulRounds W D u).card :=
              Finset.card_biUnion_le
          _ = (W.active.erase v₀).card * D := by simp
          _ ≤ (k - 1) * D := by
            rw [Finset.card_erase_of_mem hv₀]
            exact Nat.mul_le_mul_right D (by omega)
      have hsub_inter : R.filter (fun t ↦ t ∈ meaningfulRounds W D) ⊆ M_other := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htR, htM⟩
        rw [Finset.mem_range] at htR
        rcases (mem_meaningfulRounds_iff W D t).mp htM with ⟨u, hu, htu⟩
        have huv₀ : u ≠ v₀ := by
          rintro rfl
          rw [mem_stationMeaningfulRounds_iff] at htu; omega
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huv₀, hu⟩, htu⟩
      have hlt_R : (R.filter fun t ↦ t ∈ meaningfulRounds W D).card < R.card := by
        calc (R.filter fun t ↦ t ∈ meaningfulRounds W D).card
            ≤ M_other.card := Finset.card_le_card hsub_inter
          _ ≤ (k - 1) * D := hcard_other
          _ < W.wakeTime v₀ := hgt₀
          _ = R.card := (Finset.card_range _).symm
      have hex_t₀ : ∃ t₀ ∈ R, t₀ ∉ meaningfulRounds W D := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := R) (fun t ↦ t ∈ meaningfulRounds W D)
        have hpos_not : 0 < (R.filter fun t ↦ t ∉ meaningfulRounds W D).card := by omega
        rcases Finset.card_pos.mp hpos_not with ⟨t₀, ht₀⟩
        exact ⟨t₀, (Finset.mem_filter.mp ht₀).1, (Finset.mem_filter.mp ht₀).2⟩
      rcases hex_t₀ with ⟨t₀, ht₀R, ht₀_notMem⟩
      rw [Finset.mem_range] at ht₀R
      let W₁ := compressWakeUpAt W t₀
      have hsum_lt : (∑ u ∈ W₁.active, W₁.wakeTime u) < ∑ u ∈ W.active, W.wakeTime u := by
        rw [compressWakeUpAt_active]
        refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v₀, hv₀, ?_⟩
        · rw [compressWakeUpAt_wakeTime]; split_ifs <;> omega
        · rw [compressWakeUpAt_wakeTime]; split_ifs with hle <;> omega
      rcases exists_compressed_wakeUpPattern_aux n W₁ (by simpa [W₁] using hk) (by omega) with
        ⟨W', hact', hle', heq'⟩
      refine ⟨W', hact', hle', fun S hD v hv L ↦ ?_⟩
      have h1 := heq' S hD v (by simpa [W₁] using hv) L
      have h2 := succeedsWithin_compressWakeUpAt_iff hD ht₀_notMem hv L
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The finite set of canonical wake-up patterns on `N` stations with at most `k` active stations,
inactive stations fixed at `wakeTime = 0`, and active stations having `wakeTime < M`. -/
def canonicalWakeUpPatterns (N k M : ℕ) : Finset (WakeUpPattern N) :=
  ((Finset.univ : Finset (Fin N)).powerset.filter fun A ↦ A.card ≤ k).biUnion fun A ↦
    (Fintype.piFinset fun v : Fin N ↦ if v ∈ A then Finset.range M else {0}).image
      fun τ ↦ ⟨A, τ⟩

theorem canonicalWakeUpPatterns_def (N k M : ℕ) :
    canonicalWakeUpPatterns N k M =
      ((Finset.univ : Finset (Fin N)).powerset.filter fun A ↦ A.card ≤ k).biUnion fun A ↦
        (Fintype.piFinset fun v : Fin N ↦ if v ∈ A then Finset.range M else {0}).image
          fun τ ↦ ⟨A, τ⟩ := by rfl

/-- Membership characterization for `canonicalWakeUpPatterns N k M`. -/
@[simp, grind =]
theorem mem_canonicalWakeUpPatterns_iff {N k M : ℕ} (W : WakeUpPattern N) :
    W ∈ canonicalWakeUpPatterns N k M ↔
      W.active.card ≤ k ∧
      (∀ v ∈ W.active, W.wakeTime v < M) ∧
      (∀ v ∉ W.active, W.wakeTime v = 0) := by
  rw [canonicalWakeUpPatterns_def]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨A, hAk, τ, hτ, rfl⟩
    refine ⟨hAk, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simpa [hv] using hτ v
    · simpa [hv] using hτ v
  · rintro ⟨hcard, hlt, hzero⟩
    refine ⟨W.active, hcard, W.wakeTime, fun v ↦ ?_, rfl⟩
    by_cases hv : v ∈ W.active
    · simp [hv, hlt v hv]
    · simp [hv, hzero v hv]

/-- Every wake-up pattern `W` of at most `k` active stations is execution-equivalent (simultaneously
for all schedules `S` with `HasDuration S D` and all latency bounds `L`, in both `no-ack` and
`ack`) to a canonical pattern `W' ∈ canonicalWakeUpPatterns N k M` whenever `(k - 1) * D < M`. -/
theorem exists_mem_canonicalWakeUpPatterns_equiv {N k D M : ℕ} (W : WakeUpPattern N)
    (hk : W.active.card ≤ k) (hM : (k - 1) * D < M) :
    ∃ W' ∈ canonicalWakeUpPatterns N k M,
      W'.active = W.active ∧
      ∀ (S : Schedule N), HasDuration S D → ∀ v ∈ W.active, ∀ L : ℕ,
        (succeedsWithinNoAck S W' v L ↔ succeedsWithinNoAck S W v L) ∧
        (succeedsWithinAck S W' v L ↔ succeedsWithinAck S W v L) := by
  rcases exists_compressed_wakeUpPattern_aux (∑ u ∈ W.active, W.wakeTime u) W hk le_rfl with
    ⟨W₁, hact₁, hle₁, heq₁⟩
  let W' := zeroInactiveWakeUp W₁
  rcases zeroInactiveWakeUp_equiv W₁ with ⟨hact', hwt_in, hwt_out, heq_zero⟩
  refine ⟨W', ?_, hact'.trans hact₁, fun S hD v hv L ↦ ?_⟩
  · rw [mem_canonicalWakeUpPatterns_iff]
    refine ⟨by rw [hact', hact₁]; exact hk, fun v hv ↦ ?_, fun v hv ↦ hwt_out v hv⟩
    rw [hact'] at hv
    rw [hwt_in v hv]
    exact (hle₁ v hv).trans_lt hM
  · have h1 := heq_zero S v (hact₁.symm ▸ hv) L
    have h2 := heq₁ S hD v hv L
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private def patternsInSuperset {N : ℕ} (U : Finset (Fin N)) (M : ℕ) : Finset (WakeUpPattern N) :=
  (Fintype.piFinset fun v : Fin N ↦ if v ∈ U then Finset.range (M + 1) else {0}).image
    fun c ↦ ⟨U.filter fun v ↦ c v ≠ 0, fun v ↦ if v ∈ U then c v - 1 else 0⟩

private lemma card_patternsInSuperset_le {N : ℕ} (U : Finset (Fin N)) (M : ℕ) :
    (patternsInSuperset U M).card ≤ (M + 1) ^ U.card := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  have hprod :
      (∏ v : Fin N, (if v ∈ U then Finset.range (M + 1) else {0} : Finset ℕ).card) =
        ∏ v : Fin N, if v ∈ U then M + 1 else 1 := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin N ↦ v ∈ U)]
  have hfilter : (Finset.univ : Finset (Fin N)).filter (fun v ↦ v ∈ U) = U := by
    ext v; simp
  have h1 :
      (∏ x ∈ (Finset.univ : Finset (Fin N)).filter (fun v ↦ ¬ v ∈ U),
        if x ∈ U then M + 1 else 1) = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    have hxU : x ∉ U := (Finset.mem_filter.mp hx).2
    simp [hxU]
  have h2 :
      (∏ x ∈ U, if x ∈ U then M + 1 else 1) = (M + 1) ^ U.card := by
    calc (∏ x ∈ U, if x ∈ U then M + 1 else 1)
        = ∏ _x ∈ U, (M + 1) := Finset.prod_congr rfl fun x hx ↦ by simp [hx]
      _ = (M + 1) ^ U.card := by simp
  rw [hfilter, h1, mul_one, h2]

/-- For `k ≤ N`, the number of canonical wake-up patterns in `canonicalWakeUpPatterns N k M` is at
most `N.choose k * (M + 1) ^ k`. -/
theorem card_canonicalWakeUpPatterns_le {N k M : ℕ} (hkN : k ≤ N) :
    (canonicalWakeUpPatterns N k M).card ≤ N.choose k * (M + 1) ^ k := by
  have hsub :
      canonicalWakeUpPatterns N k M ⊆
        ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion
          (fun U ↦ patternsInSuperset U M) := by
    intro W hW
    rw [mem_canonicalWakeUpPatterns_iff] at hW
    rcases hW with ⟨hk, hlt, hzero⟩
    have hdiff_le : k - W.active.card ≤ ((Finset.univ : Finset (Fin N)) \ W.active).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_subset_card_eq hdiff_le with ⟨C, hC_sub, hC_card⟩
    let U : Finset (Fin N) := W.active ∪ C
    have hdisj : Disjoint W.active C :=
      Disjoint.mono_right hC_sub disjoint_sdiff_self_right
    have hU_card : U.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hC_card]; omega
    have hW_sub_U : W.active ⊆ U := Finset.subset_union_left
    refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU_card⟩,
      ?_⟩
    dsimp [patternsInSuperset]
    refine Finset.mem_image.mpr ⟨fun v ↦ if v ∈ W.active then W.wakeTime v + 1 else 0, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro v
      by_cases hvU : v ∈ U
      · simp only [hvU, ↓reduceIte, Finset.mem_range]
        by_cases hvW : v ∈ W.active
        · have := hlt v hvW; simp [hvW]; omega
        · simp [hvW]
      · have hvW : v ∉ W.active := fun h ↦ hvU (hW_sub_U h)
        simp [hvU, hvW]
    · ext v
      · simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hvW; simp [hvW] at hne
        · intro hvW
          exact ⟨hW_sub_U hvW, by simp [hvW]⟩
      · dsimp
        by_cases hvW : v ∈ W.active
        · have hvU : v ∈ U := hW_sub_U hvW
          simp [hvU, hvW]
        · by_cases hvU : v ∈ U <;> simp [hvU, hvW, hzero v hvW]
  calc (canonicalWakeUpPatterns N k M).card
      ≤ (((Finset.univ : Finset (Fin N)).powersetCard k).biUnion
          (fun U ↦ patternsInSuperset U M)).card := Finset.card_le_card hsub
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (patternsInSuperset U M).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (M + 1) ^ k := by
        refine Finset.sum_le_sum fun U hU ↦ ?_
        have hU_card : U.card = k := (Finset.mem_powersetCard.mp hU).2
        simpa [hU_card] using card_patternsInSuperset_le U M
    _ = N.choose k * (M + 1) ^ k := by
        simp [Finset.card_powersetCard]

end Papers.arxiv_2209_13423
end

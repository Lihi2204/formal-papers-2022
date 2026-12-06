module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleixo Sanchez, Alistair Stewart, Fatemeh
   Shirazi, "Bridging Sapling: Private Cross-Chain Transfers", arXiv:2204.10611,
   https://arxiv.org/abs/2204.10611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2204_10611.BinaryRandomSplit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-Independent Prior, Splitting Protocol, and Lemma 5.2

Formalizes Sections 5.1, 5.2, and Lemma 5.2 (`lem:conditional-ubs`, `main.tex:869-923`) of
Aleixo Sanchez, Alistair Stewart, and Fatemeh Shirazi,
*Bridging Sapling: Private Cross-Chain Transfers* (`arXiv:2204.10611`).

## Main definitions

- `Papers.arxiv_2204_10611.priorPMF`: scale-independent prior `T = 2^N + A` on `[1, 2^h - 1]`
  with `N ~ Unif([0, h - 1])` and `A | N ~ Unif([0, 2^N - 1])` (Section 5.1, `main.tex:871`).
- `Papers.arxiv_2204_10611.maxExp`, `splitFixed`, `splitWindow`, `splitShift`, `splitBound`:
  parameters of the two-regime splitting protocol for `k = 2^r` vaults (Section 5.2,
  `main.tex:875-897`).
- `Papers.arxiv_2204_10611.splitPieces`: concrete assignment of `k = 2^r` piece sizes in
  `{0, 1, …, 2^m}` to vaults for a given `(t, i)`.
- `Papers.arxiv_2204_10611.pieceValue`, `pieceCount`, `vaultPiecePMF`, `condExpX`: piece-count
  random variables `X_0, …, X_{m+1}`, the randomly chosen vault's observed piece `V`, and
  conditional expectations `E[X_j | T = t]` (Section 5.3, `main.tex:901`).

## Main results

- `Papers.arxiv_2204_10611.priorPMF_apply_of_mem`, `mem_support_priorPMF_iff`: exact prior mass
  and support `[1, 2^h - 1]`, plus `prior_endpoint_h_exceeds_range` (`main.tex:871` note) and
  `prior_cond_ge_pow` (Section 5.5 baseline conditioning identity, `main.tex:961`).
- `Papers.arxiv_2204_10611.splitNonzeroPieces_length_le`, `splitPieces_val_mem`,
  `splitPieces_sum`: protocol correctness (`≤ k` pieces, sizes in `{0, 1, …, 2^m}`, sum
  `e * ⌊t / e⌋`).
- `Papers.arxiv_2204_10611.vaultPiecePMF_toReal_eq_condExpX_div`: exact identity
  `Pr[V = pieceValue j | T = t] = E[X_j | T = t] / k`.
- `Papers.arxiv_2204_10611.conditional_ubs`: Lemma 5.2 (`lem:conditional-ubs`,
  `main.tex:916-923`), plus `conditional_ubs_xm_counterexample` refuting the literal `X_m`
  slip in `main.tex:920`.
-/

public section

namespace Papers.arxiv_2204_10611

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Section 5.1: Scale-Independent Prior -/

/-- Scale-independent prior distribution `T = 2^N + A` on `[1, 2^h - 1]` (`main.tex:871`), where
`N` is uniform on `{0, …, h - 1}` and `A | N` is uniform on `{0, …, 2^N - 1}`. -/
@[nolint defsWithUnderscore]
noncomputable def priorPMF (h : ℕ) (_hh : 0 < h) : PMF ℕ :=
  (uniformUpTo (h - 1)).bind fun n ↦
    (uniformUpTo (2 ^ n - 1)).map fun a ↦ 2 ^ n + a

/-- On `[1, 2^h - 1]`, `priorPMF h hh t = (h * 2^(⌊log₂ t⌋))⁻¹`. -/
theorem priorPMF_apply_of_mem {h t : ℕ} (hh : 0 < h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    priorPMF h hh t = ((h * 2 ^ Nat.log 2 t : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold priorPMF
  rw [PMF.bind_apply]
  set n₀ := Nat.log 2 t
  have hn₀_lt : n₀ < h := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hth
  have hpow_le : 2 ^ n₀ ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : t < 2 ^ (n₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have hpow2 : 2 ^ (n₀ + 1) = 2 ^ n₀ + 2 ^ n₀ := by ring
  rw [tsum_eq_single n₀]
  · rw [uniformUpTo_apply_of_le (by omega : n₀ ≤ h - 1), PMF.map_apply]
    have hsub_le : t - 2 ^ n₀ ≤ 2 ^ n₀ - 1 := by omega
    rw [tsum_eq_single (t - 2 ^ n₀)]
    · have heq : t = 2 ^ n₀ + (t - 2 ^ n₀) := (Nat.add_sub_of_le hpow_le).symm
      simp only [← heq, ↓reduceIte, uniformUpTo_apply_of_le hsub_le]
      have h1 : h - 1 + 1 = h := Nat.sub_add_cancel hh
      have h2 : 2 ^ n₀ - 1 + 1 = 2 ^ n₀ := Nat.sub_add_cancel Nat.one_le_two_pow
      rw [h1, h2, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp [hh.ne']))
        (Or.inl (ENNReal.natCast_ne_top h))]
    · intro a ha
      have hne : t ≠ 2 ^ n₀ + a := by omega
      simp [hne]
  · intro n hn
    by_cases hnh : n ≤ h - 1
    · suffices hzero : ((uniformUpTo (2 ^ n - 1)).map (fun a ↦ 2 ^ n + a)) t = 0 by
        rw [hzero, mul_zero]
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      by_cases ha : a ≤ 2 ^ n - 1
      · have hne : t ≠ 2 ^ n + a := by
          intro heq
          have hlog : Nat.log 2 t = n := by
            rw [heq]
            have hge : 2 ^ n ≤ 2 ^ n + a := Nat.le_add_right _ _
            have hlt : 2 ^ n + a < 2 ^ (n + 1) := by
              have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
              have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
              omega
            exact le_antisymm
              (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt))
              ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hge)
          exact hn hlog.symm
        simp [hne]
      · rw [uniformUpTo_apply_of_gt (not_le.mp ha), ite_self]
    · rw [uniformUpTo_apply_of_gt (not_le.mp hnh), zero_mul]

/-- Outside `[1, 2^h - 1]`, `priorPMF h hh t = 0`. -/
theorem priorPMF_apply_of_not_mem {h t : ℕ} (hh : 0 < h) (ht : ¬(1 ≤ t ∧ t < 2 ^ h)) :
    priorPMF h hh t = 0 := by
  unfold priorPMF
  rw [PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  by_cases hnh : n ≤ h - 1
  · suffices hzero : ((uniformUpTo (2 ^ n - 1)).map (fun a ↦ 2 ^ n + a)) t = 0 by
      rw [hzero, mul_zero]
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases ha : a ≤ 2 ^ n - 1
    · have hne : t ≠ 2 ^ n + a := by
        intro heq
        apply ht
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hlt1 : 2 ^ n + a < 2 ^ (n + 1) := by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        have hlt2 : 2 ^ (n + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      simp [hne]
    · rw [uniformUpTo_apply_of_gt (not_le.mp ha), ite_self]
  · rw [uniformUpTo_apply_of_gt (not_le.mp hnh), zero_mul]

/-- Support characterization: the support of `priorPMF h hh` is precisely `[1, 2^h - 1]`. -/
theorem mem_support_priorPMF_iff {h t : ℕ} (hh : 0 < h) :
    t ∈ (priorPMF h hh).support ↔ 1 ≤ t ∧ t < 2 ^ h := by
  rw [PMF.mem_support_iff]
  constructor
  · intro hne
    by_contra hnot
    exact hne (priorPMF_apply_of_not_mem hh hnot)
  · rintro ⟨ht1, hth⟩
    rw [priorPMF_apply_of_mem hh ht1 hth]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Real-valued prior probability mass on `[1, 2^h - 1]`. -/
theorem priorPMF_toReal_of_mem {h t : ℕ} (hh : 0 < h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    (priorPMF h hh t).toReal = ((h : ℝ) * (2 ^ Nat.log 2 t : ℝ))⁻¹ := by
  rw [priorPMF_apply_of_mem hh ht1 hth, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- Real-valued prior probability mass is positive on `[1, 2^h - 1]`. -/
theorem priorPMF_toReal_pos {h t : ℕ} (hh : 0 < h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    0 < (priorPMF h hh t).toReal := by
  rw [priorPMF_toReal_of_mem hh ht1 hth]
  positivity

/-- Section 5.1 source note (`main.tex:871`): choosing `N = h` yields `T = 2^h + A ≥ 2^h`,
outside the stated range `[1, 2^h - 1]`. -/
theorem prior_endpoint_h_exceeds_range (h a : ℕ) : ¬(2 ^ h + a < 2 ^ h) := by
  omega

/-- Prior probability of the dyadic shell `T ∈ [2^n, 2^(n+1) - 1]` is `1 / h` for every `n < h`. -/
theorem sum_priorPMF_dyadic_shell {h n : ℕ} (hh : 0 < h) (hn : n < h) :
    ∑ a ∈ Finset.range (2 ^ n), (priorPMF h hh (2 ^ n + a)).toReal = (h : ℝ)⁻¹ := by
  have hterm : ∀ a ∈ Finset.range (2 ^ n),
      (priorPMF h hh (2 ^ n + a)).toReal = ((h : ℝ) * (2 ^ n : ℝ))⁻¹ := by
    intro a ha
    have halt : a < 2 ^ n := Finset.mem_range.mp ha
    have h1 : 1 ≤ 2 ^ n + a := by have := Nat.one_le_two_pow (n := n); omega
    have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hlt : 2 ^ n + a < 2 ^ (n + 1) := by omega
    have hth : 2 ^ n + a < 2 ^ h :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hn)
    rw [priorPMF_toReal_of_mem hh h1 hth]
    have hlog : Nat.log 2 (2 ^ n + a) = n := le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt))
      ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (Nat.le_add_right _ _))
    rw [hlog]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv]
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Partitioning `Finset.Ico 1 (2^h)` into dyadic shells `n ∈ Finset.range h`. -/
theorem sum_Ico_one_two_pow_eq_sum_shells (h : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico 1 (2 ^ h), f t =
      ∑ n ∈ Finset.range h, ∑ a ∈ Finset.range (2 ^ n), f (2 ^ n + a) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hle : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hle2 : 2 ^ h ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ h)
    rw [← Finset.sum_Ico_consecutive f hle hle2, ih, Finset.sum_range_succ]
    congr 1
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    rw [hpow, Finset.sum_Ico_eq_sum_range]
    have hsub : 2 ^ h + 2 ^ h - 2 ^ h = 2 ^ h := by omega
    rw [hsub]

/-- Section 5.5 baseline conditioning identity (`main.tex:961`, corrected off-by-one from
`T > 2^{j+1}` to `T ≥ 2^j`): conditioning the scale-independent prior on `T ≥ 2^j` (`j < h`)
scales the prior probability of any `t` by `h / (h - j)`. -/
theorem prior_cond_ge_pow {h j t : ℕ} (hh : 0 < h) (hj : j < h) :
    (priorPMF h hh t).toReal /
        (∑ s ∈ Finset.Ico (2 ^ j) (2 ^ h), (priorPMF h hh s).toReal) =
      (priorPMF h hh t).toReal * ((h : ℝ) / ((h - j : ℕ) : ℝ)) := by
  have hsplit : ∑ s ∈ Finset.Ico (2 ^ j) (2 ^ h), (priorPMF h hh s).toReal =
      ∑ n ∈ Finset.Ico j h, ∑ a ∈ Finset.range (2 ^ n), (priorPMF h hh (2 ^ n + a)).toReal := by
    have h1 := sum_Ico_one_two_pow_eq_sum_shells h (fun s ↦ (priorPMF h hh s).toReal)
    have h2 := sum_Ico_one_two_pow_eq_sum_shells j (fun s ↦ (priorPMF h hh s).toReal)
    have hle1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hle2 : 2 ^ j ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hj.le
    rw [← Finset.sum_Ico_consecutive (fun s ↦ (priorPMF h hh s).toReal) hle1 hle2] at h1
    have hr := (Finset.sum_Ico_consecutive
      (fun n ↦ ∑ a ∈ Finset.range (2 ^ n), (priorPMF h hh (2 ^ n + a)).toReal)
      (Nat.zero_le j) hj.le).symm
    simp only [Nat.Ico_zero_eq_range] at hr
    linarith
  have hshells : ∑ n ∈ Finset.Ico j h,
      ∑ a ∈ Finset.range (2 ^ n), (priorPMF h hh (2 ^ n + a)).toReal =
      ((h - j : ℕ) : ℝ) / (h : ℝ) := by
    have heq : ∀ n ∈ Finset.Ico j h,
        ∑ a ∈ Finset.range (2 ^ n), (priorPMF h hh (2 ^ n + a)).toReal = (h : ℝ)⁻¹ :=
      fun n hn ↦ sum_priorPMF_dyadic_shell hh (Finset.mem_Ico.mp hn).2
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsplit, hshells, div_div_eq_mul_div, mul_div_assoc]

/-! ### Section 5.2: Splitting Protocol Parameters and Piece Construction -/

/-- Maximum piece exponent `m = h + 1 - log₂ k = h + 1 - r` (`main.tex:875`). -/
@[nolint defsWithUnderscore]
def maxExp (r h : ℕ) : ℕ :=
  h + 1 - r

/-- Explicit subtraction formula for `maxExp r h`. -/
theorem maxExp_eq (r h : ℕ) : maxExp r h = h + 1 - r := by
  rfl

/-- Under the standing parameter hypotheses (`1 ≤ r`, `1 ≤ h`, and `2^(r-1) + r - 2 ≤ h` when
`3 ≤ r`), `maxExp r h + r = h + 1`. -/
theorem maxExp_add_r {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) :
    maxExp r h + r = h + 1 := by
  unfold maxExp
  have hle : r ≤ h + 1 := by
    by_cases hr3 : 3 ≤ r
    · have h1 := hm hr3
      have h2 : 4 ≤ 2 ^ (r - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · omega
  omega

/-- Number of fixed pieces of maximum size `2^m`: `0` in Case 1 (`t < 2^(m+1)`), and
`d = ⌊t / 2^m⌋ - 1` in Case 2 (`t ≥ 2^(m+1)`) (`main.tex:890-891`). -/
@[nolint defsWithUnderscore]
def splitFixed (r h t : ℕ) : ℕ :=
  let m := maxExp r h
  if t < 2 ^ (m + 1) then 0 else t / 2 ^ m - 1

/-- Bit-window parameter `c` for the random split: `min(⌊log₂ t⌋, k/2 - 1)` in Case 1 and
`⌊(k - d) / 2⌋` in Case 2 (`main.tex:880,890`). -/
@[nolint defsWithUnderscore]
def splitWindow (r h t : ℕ) : ℕ :=
  let m := maxExp r h
  if t < 2 ^ (m + 1) then min (Nat.log 2 t) (2 ^ (r - 1) - 1)
  else (2 ^ r - splitFixed r h t) / 2

/-- Scaling exponent `s` such that `e = 2^s`: `max(0, ⌊log₂ t⌋ + 1 - k/2)` in Case 1 and
`m - c` in Case 2 (`main.tex:880,890`). -/
@[nolint defsWithUnderscore]
def splitShift (r h t : ℕ) : ℕ :=
  let m := maxExp r h
  if t < 2 ^ (m + 1) then (Nat.log 2 t + 1) - 2 ^ (r - 1)
  else m - splitWindow r h t

/-- Upper bound `M` for the uniform choice `i ~ Unif({0, …, M})`: `⌊t / e⌋` in Case 1 and
`⌊t / e⌋ - d * 2^c` in Case 2 (`main.tex:881,893`). -/
@[nolint defsWithUnderscore]
def splitBound (r h t : ℕ) : ℕ :=
  let m := maxExp r h
  let s := splitShift r h t
  if t < 2 ^ (m + 1) then t / 2 ^ s
  else t / 2 ^ s - splitFixed r h t * 2 ^ splitWindow r h t

/-- Case-1 characterization of `splitFixed`, `splitWindow`, `splitShift`, `splitBound`. -/
theorem split_case1_eq {r h t : ℕ} (ht : t < 2 ^ (maxExp r h + 1)) :
    splitFixed r h t = 0 ∧
      splitWindow r h t = min (Nat.log 2 t) (2 ^ (r - 1) - 1) ∧
      splitShift r h t = (Nat.log 2 t + 1) - 2 ^ (r - 1) ∧
      splitBound r h t = t / 2 ^ ((Nat.log 2 t + 1) - 2 ^ (r - 1)) := by
  simp [splitFixed, splitWindow, splitShift, splitBound, ht]

/-- Case-2 characterization of `splitFixed`, `splitWindow`, `splitShift`, `splitBound`. -/
theorem split_case2_eq {r h t : ℕ} (ht : 2 ^ (maxExp r h + 1) ≤ t) :
    splitFixed r h t = t / 2 ^ maxExp r h - 1 ∧
      splitWindow r h t = (2 ^ r - (t / 2 ^ maxExp r h - 1)) / 2 ∧
      splitShift r h t = maxExp r h - (2 ^ r - (t / 2 ^ maxExp r h - 1)) / 2 ∧
      splitBound r h t =
        t / 2 ^ (maxExp r h - (2 ^ r - (t / 2 ^ maxExp r h - 1)) / 2) -
          (t / 2 ^ maxExp r h - 1) * 2 ^ ((2 ^ r - (t / 2 ^ maxExp r h - 1)) / 2) := by
  have hnot : ¬(t < 2 ^ (maxExp r h + 1)) := not_lt.mpr ht
  simp [splitFixed, splitWindow, splitShift, splitBound, hnot]

/-- If `2^(m + 1) ≤ t < 2^h`, then `3 ≤ r`, `1 ≤ splitFixed r h t ≤ 2^(r - 1) - 2`,
and `2^(r - 2) + 1 ≤ splitWindow r h t ≤ 2^(r - 1) - 1`. -/
theorem split_case2_bounds {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht_lo : 2 ^ (maxExp r h + 1) ≤ t) (ht_hi : t < 2 ^ h) :
    3 ≤ r ∧
      1 ≤ splitFixed r h t ∧
      splitFixed r h t ≤ 2 ^ (r - 1) - 2 ∧
      2 ^ (r - 2) + 1 ≤ splitWindow r h t ∧
      splitWindow r h t ≤ 2 ^ (r - 1) - 1 ∧
      splitWindow r h t ≤ maxExp r h := by
  have hmr : maxExp r h + r = h + 1 := maxExp_add_r hr hh hm
  have hlt_exp : maxExp r h + 1 < h := by
    by_contra hge
    have hpow : 2 ^ h ≤ 2 ^ (maxExp r h + 1) := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    omega
  have hr3 : 3 ≤ r := by omega
  have hm_ge : 2 ^ (r - 1) - 1 ≤ maxExp r h := by
    have := hm hr3
    unfold maxExp
    omega
  have hpow_h : 2 ^ h = 2 ^ (r - 1) * 2 ^ maxExp r h := by
    rw [← pow_add]
    congr 1
    omega
  have hdiv_ge : 2 ≤ t / 2 ^ maxExp r h := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : 2 * 2 ^ maxExp r h = 2 ^ (maxExp r h + 1) := by ring
    omega
  have hdiv_lt : t / 2 ^ maxExp r h < 2 ^ (r - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  have hc2 := split_case2_eq ht_lo
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp [pow_succ, mul_comm]
  have h2r1 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    have hr1 : r - 1 ≠ 0 := by omega
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr1
    have hr2 : r - 2 = r' := by omega
    rw [hr', hr2, pow_succ, mul_comm]
  refine ⟨hr3, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- In both Case 1 and Case 2, `splitShift r h t + splitWindow r h t ≤ maxExp r h`. -/
theorem splitShift_add_splitWindow_le {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    splitShift r h t + splitWindow r h t ≤ maxExp r h := by
  by_cases hcase : t < 2 ^ (maxExp r h + 1)
  · rcases split_case1_eq hcase with ⟨_, hw, hs, _⟩
    have hlog : Nat.log 2 t ≤ maxExp r h :=
      Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hcase)
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    rw [hw, hs]
    omega
  · have ht_lo : 2 ^ (maxExp r h + 1) ≤ t := not_lt.mp hcase
    have hb := split_case2_bounds hr hh hm ht_lo hth
    rcases split_case2_eq ht_lo with ⟨_, hw, hs, _⟩
    rw [hw, hs]
    have hle : splitWindow r h t ≤ maxExp r h := hb.2.2.2.2.2
    rw [hw] at hle
    omega

/-- In Case 2, `splitShift r h t + splitWindow r h t = maxExp r h`. -/
theorem splitShift_add_splitWindow_case2 {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht_lo : 2 ^ (maxExp r h + 1) ≤ t) (hth : t < 2 ^ h) :
    splitShift r h t + splitWindow r h t = maxExp r h := by
  have hb := split_case2_bounds hr hh hm ht_lo hth
  rcases split_case2_eq ht_lo with ⟨_, hw, hs, _⟩
  have hle : splitWindow r h t ≤ maxExp r h := hb.2.2.2.2.2
  rw [hw, hs]
  rw [hw] at hle
  omega

/-- Key dyadic window invariant: for every `1 ≤ t < 2^h`, `splitBound r h t` lies in
`[2^c, 2^(c + 1) - 1]` where `c = splitWindow r h t`, so Lemma 5.1 applies uniformly. -/
theorem splitBound_mem_dyadic {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    2 ^ splitWindow r h t ≤ splitBound r h t ∧
      splitBound r h t < 2 ^ (splitWindow r h t + 1) := by
  by_cases hcase : t < 2 ^ (maxExp r h + 1)
  · rcases split_case1_eq hcase with ⟨_, hw, hs, hb⟩
    rw [hw, hb]
    set n := Nat.log 2 t
    set s := (n + 1) - 2 ^ (r - 1)
    set c := min n (2 ^ (r - 1) - 1)
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    have hsc : s + c = n := by omega
    have hlo : 2 ^ n ≤ t := Nat.pow_log_le_self 2 (by omega)
    have hhi : t < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
    constructor
    · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, add_comm, hsc]
      exact hlo
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have hexp : c + 1 + s = n + 1 := by omega
      rw [hexp]
      exact hhi
  · have ht_lo : 2 ^ (maxExp r h + 1) ≤ t := not_lt.mp hcase
    have hsum := splitShift_add_splitWindow_case2 hr hh hm ht_lo hth
    have hdiv_ge : 2 ≤ t / 2 ^ maxExp r h := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have : 2 * 2 ^ maxExp r h = 2 ^ (maxExp r h + 1) := by ring
      omega
    rcases split_case2_eq ht_lo with ⟨hd, hw, hs, hb⟩
    set m := maxExp r h
    set d := splitFixed r h t
    set c := splitWindow r h t
    set s := splitShift r h t
    have hpow_m : 2 ^ m = 2 ^ c * 2 ^ s := by
      rw [← pow_add, add_comm, hsum]
    have ht_ge : (d + 1) * 2 ^ m ≤ t := by
      have : d + 1 = t / 2 ^ m := by omega
      rw [this]
      exact Nat.div_mul_le_self t (2 ^ m)
    have ht_lt : t < (d + 2) * 2 ^ m := by
      have : d + 2 = t / 2 ^ m + 1 := by omega
      rw [this, mul_comm]
      exact Nat.lt_mul_div_succ t (Nat.two_pow_pos m)
    have hq_ge : (d + 1) * 2 ^ c ≤ t / 2 ^ s := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_assoc, ← hpow_m]
      exact ht_ge
    have hq_lt : t / 2 ^ s < (d + 2) * 2 ^ c := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_assoc, ← hpow_m]
      exact ht_lt
    have hM : splitBound r h t = t / 2 ^ s - d * 2 ^ c := by
      unfold splitBound
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht_lo h)
    have h2c : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
    change 2 ^ c ≤ splitBound r h t ∧ splitBound r h t < 2 ^ (c + 1)
    rw [hM]
    have hmul1 : (d + 1) * 2 ^ c = d * 2 ^ c + 2 ^ c := by ring
    have hmul2 : (d + 2) * 2 ^ c = d * 2 ^ c + 2 * 2 ^ c := by ring
    omega

/-- Concrete list of powers of two `2^(shift + b)` for each set bit `b < width` of `x`. -/
@[nolint defsWithUnderscore]
def binaryPowersList (shift width x : ℕ) : List ℕ :=
  ((List.range width).filter (fun b ↦ x.testBit b)).map (fun b ↦ 2 ^ (shift + b))

/-- Length of `binaryPowersList shift width x` equals `bitCount x` when `x < 2^width`. -/
theorem binaryPowersList_length {shift width x : ℕ} (hx : x < 2 ^ width) :
    (binaryPowersList shift width x).length = bitCount x := by
  unfold binaryPowersList
  rw [List.length_map, bitCount_eq_filter_of_lt hx]
  have hnodup : (List.range width).Nodup := List.nodup_range
  have hfilt : ((List.range width).filter (fun b ↦ x.testBit b)).toFinset =
      (Finset.range width).filter (fun b ↦ x.testBit b) := by
    ext b
    simp
  rw [← hfilt, List.toFinset_card_of_nodup (hnodup.filter _)]

/-- Sum of a mapped nodup list equals the Finset sum over its `toFinset`. -/
private theorem list_sum_map_eq_finset_sum {l : List ℕ} (hl : l.Nodup) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ b ∈ l.toFinset, f b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hl.1), ih hl.2]

/-- Sum of `binaryPowersList shift width x` equals `2^shift * x` when `x < 2^width`. -/
theorem binaryPowersList_sum {shift width x : ℕ} (hx : x < 2 ^ width) :
    (binaryPowersList shift width x).sum = 2 ^ shift * x := by
  unfold binaryPowersList
  have hnodup : ((List.range width).filter (fun b ↦ x.testBit b)).Nodup :=
    List.nodup_range.filter _
  have htoFinset : ((List.range width).filter (fun b ↦ x.testBit b)).toFinset =
      (Finset.range width).filter (fun b ↦ x.testBit b) := by
    ext b
    simp
  rw [list_sum_map_eq_finset_sum hnodup, htoFinset]
  have hfact : ∑ b ∈ (Finset.range width).filter (fun b ↦ x.testBit b), 2 ^ (shift + b) =
      2 ^ shift * ∑ b ∈ (Finset.range width).filter (fun b ↦ x.testBit b), 2 ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pow_add]
  rw [hfact, sum_two_pow_filter_testBit hx]

/-- `0` never occurs in `binaryPowersList shift width x`. -/
theorem binaryPowersList_count_zero (shift width x : ℕ) :
    (binaryPowersList shift width x).count 0 = 0 := by
  rw [List.count_eq_zero]
  unfold binaryPowersList
  simp only [List.mem_map, List.mem_filter, List.mem_range, not_exists, not_and]
  intro b _ h0
  exact (Nat.pos_of_ne_zero (by positivity : 2 ^ (shift + b) ≠ 0)).ne' h0

/-- Count of `2^e` in `binaryPowersList shift width x` is `1` iff `shift ≤ e`, `e - shift < width`,
and bit `e - shift` of `x` is `1`. -/
theorem binaryPowersList_count_two_pow (shift width x e : ℕ) :
    (binaryPowersList shift width x).count (2 ^ e) =
      if shift ≤ e ∧ e - shift < width ∧ x.testBit (e - shift) = true then 1 else 0 := by
  unfold binaryPowersList
  have hnodup : (((List.range width).filter (fun b ↦ x.testBit b)).map
      (fun b ↦ 2 ^ (shift + b))).Nodup := by
    refine (List.nodup_range.filter _).map ?_
    intro a b hab
    have hpow := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab
    omega
  by_cases hcond : shift ≤ e ∧ e - shift < width ∧ x.testBit (e - shift) = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
    refine List.count_eq_one_of_mem hnodup ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨e - shift, ⟨hcond.2.1, hcond.2.2⟩, by rw [Nat.add_sub_of_le hcond.1]⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))]
    rw [List.count_eq_zero]
    simp only [List.mem_map, List.mem_filter, List.mem_range, not_exists, not_and]
    rintro b ⟨hbw, hb⟩ heq
    have hexp : shift + b = e := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
    apply hcond
    refine ⟨by omega, by omega, ?_⟩
    have : e - shift = b := by omega
    rw [this]
    exact hb

/-- Nonzero pieces produced by the splitting protocol (`main.tex:879-895`) for `(r, h, t, i)`. -/
@[nolint defsWithUnderscore]
def splitNonzeroPieces (r h t i : ℕ) : List ℕ :=
  let m := maxExp r h
  let s := splitShift r h t
  let w := splitWindow r h t + 1
  let M := splitBound r h t
  List.replicate (splitFixed r h t) (2 ^ m) ++
    binaryPowersList s w i ++
    binaryPowersList s w (M - i)

/-- Protocol piece-count bound (`main.tex:897`): "Note that this never gives the user more than
`k` pieces." -/
theorem splitNonzeroPieces_length_le {r h t i : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hi : i ≤ splitBound r h t) :
    (splitNonzeroPieces r h t i).length ≤ 2 ^ r := by
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  have hilt : i < 2 ^ (splitWindow r h t + 1) := lt_of_le_of_lt hi hM.2
  have hmlt : splitBound r h t - i < 2 ^ (splitWindow r h t + 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _) hM.2
  unfold splitNonzeroPieces
  simp only [List.length_append, List.length_replicate,
    binaryPowersList_length hilt, binaryPowersList_length hmlt]
  by_cases hcase : t < 2 ^ (maxExp r h + 1)
  · rcases split_case1_eq hcase with ⟨hd, hw, _, _⟩
    have hc : splitWindow r h t ≤ 2 ^ (r - 1) - 1 := by rw [hw]; exact Nat.min_le_right _ _
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp [pow_succ, mul_comm]
    have hbi := bitCount_le_of_lt_two_pow hilt
    have hbm := bitCount_le_of_lt_two_pow hmlt
    omega
  · have ht_lo : 2 ^ (maxExp r h + 1) ≤ t := not_lt.mp hcase
    have hb := split_case2_bounds hr hh hm ht_lo hth
    have h2r2 : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
    have hc1 : 1 ≤ splitWindow r h t := by omega
    have hsum_lt : i + (splitBound r h t - i) < 2 ^ (splitWindow r h t + 1) := by
      rw [Nat.add_sub_of_le hi]
      exact hM.2
    have hbc := bitCount_add_le_two_mul hc1 hsum_lt
    have hc_def : splitWindow r h t = (2 ^ r - splitFixed r h t) / 2 := by
      have h2 := split_case2_eq ht_lo
      rw [h2.1, h2.2.1]
    omega

/-- Full length-`k` piece list produced by the splitting protocol (zero-padded to `k = 2^r`). -/
@[nolint defsWithUnderscore]
def splitPiecesList (r h t i : ℕ) : List ℕ :=
  let nz := splitNonzeroPieces r h t i
  nz ++ List.replicate (2 ^ r - nz.length) 0

/-- Length of `splitPiecesList r h t i` is exactly `k = 2^r`. -/
theorem splitPiecesList_length {r h t i : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hi : i ≤ splitBound r h t) :
    (splitPiecesList r h t i).length = 2 ^ r := by
  have hle := splitNonzeroPieces_length_le hr hh hm ht1 hth hi
  unfold splitPiecesList
  simp only [List.length_append, List.length_replicate]
  omega

/-- Concrete assignment of the `k = 2^r` pieces to vaults `Fin (2^r)`. -/
@[nolint defsWithUnderscore]
def splitPieces (r h t i : ℕ) (u : Fin (2 ^ r)) : ℕ :=
  (splitPiecesList r h t i).getD u.val 0

/-- Every piece produced by `splitPieces` is either `0` or a power of two `2^b` with `b ≤ m`
(`main.tex:875`). -/
theorem splitPieces_val_mem {r h t i : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hi : i ≤ splitBound r h t) (u : Fin (2 ^ r)) :
    splitPieces r h t i u = 0 ∨ ∃ b ≤ maxExp r h, splitPieces r h t i u = 2 ^ b := by
  have hlen := splitPiecesList_length hr hh hm ht1 hth hi
  have hu : u.val < (splitPiecesList r h t i).length := by omega
  have hget : splitPieces r h t i u = (splitPiecesList r h t i)[u.val]'hu := by
    unfold splitPieces
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  have hmem : splitPieces r h t i u ∈ splitPiecesList r h t i := by
    rw [hget]
    exact List.getElem_mem hu
  have hsw := splitShift_add_splitWindow_le hr hh hm ht1 hth
  unfold splitPiecesList splitNonzeroPieces binaryPowersList at hmem
  simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_filter,
    List.mem_range] at hmem
  rcases hmem with ((⟨_, hval⟩ | ⟨b, ⟨hb, _⟩, hval⟩) | ⟨b, ⟨hb, _⟩, hval⟩) | ⟨_, hval⟩
  · exact Or.inr ⟨maxExp r h, le_rfl, hval⟩
  · exact Or.inr ⟨splitShift r h t + b, by omega, hval.symm⟩
  · exact Or.inr ⟨splitShift r h t + b, by omega, hval.symm⟩
  · exact Or.inl hval

/-- Sum conservation (`main.tex:882-883,892-893`): the sum of the `k` pieces transferred by
`splitPieces r h t i` equals `e * ⌊t / e⌋` (leaving `t - e * ⌊t / e⌋ < e` untransferred). -/
theorem splitPieces_sum {r h t i : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hi : i ≤ splitBound r h t) :
    ∑ u : Fin (2 ^ r), splitPieces r h t i u =
      2 ^ splitShift r h t * (t / 2 ^ splitShift r h t) := by
  have hlen := splitPiecesList_length hr hh hm ht1 hth hi
  have hfin_sum : ∑ u : Fin (2 ^ r), splitPieces r h t i u = (splitPiecesList r h t i).sum := by
    have heq : ∀ u : Fin (2 ^ r),
        splitPieces r h t i u =
          (splitPiecesList r h t i)[u.val]'(lt_of_lt_of_eq u.isLt hlen.symm) := by
      intro u
      have hu : u.val < (splitPiecesList r h t i).length := lt_of_lt_of_eq u.isLt hlen.symm
      unfold splitPieces
      simp [List.getD_eq_getElem?_getD, hu]
    calc ∑ u : Fin (2 ^ r), splitPieces r h t i u
        = ∑ u : Fin (splitPiecesList r h t i).length, (splitPiecesList r h t i)[u.val] := by
          refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun u ↦ ?_
          simpa using heq u
      _ = (splitPiecesList r h t i).sum := List.sum_ofFn.symm.trans (by simp)
  rw [hfin_sum]
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  have hilt : i < 2 ^ (splitWindow r h t + 1) := lt_of_le_of_lt hi hM.2
  have hmlt : splitBound r h t - i < 2 ^ (splitWindow r h t + 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _) hM.2
  unfold splitPiecesList splitNonzeroPieces
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, add_zero,
    binaryPowersList_sum hilt, binaryPowersList_sum hmlt]
  have hadd : 2 ^ splitShift r h t * i + 2 ^ splitShift r h t * (splitBound r h t - i) =
      2 ^ splitShift r h t * splitBound r h t := by
    rw [← mul_add, Nat.add_sub_of_le hi]
  rw [add_assoc, hadd]
  by_cases hcase : t < 2 ^ (maxExp r h + 1)
  · rcases split_case1_eq hcase with ⟨hd, _, hs, hb⟩
    rw [hd, zero_mul, zero_add, hb, hs]
  · have ht_lo : 2 ^ (maxExp r h + 1) ≤ t := not_lt.mp hcase
    have hsw := splitShift_add_splitWindow_case2 hr hh hm ht_lo hth
    have hpow_m : 2 ^ maxExp r h = 2 ^ splitShift r h t * 2 ^ splitWindow r h t := by
      rw [← pow_add, hsw]
    have hq_ge : splitFixed r h t * 2 ^ splitWindow r h t ≤ t / 2 ^ splitShift r h t := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_assoc, mul_comm (2 ^ splitWindow r h t),
        ← hpow_m]
      have hdiv_le : splitFixed r h t ≤ t / 2 ^ maxExp r h := by
        rw [(split_case2_eq ht_lo).1]
        exact Nat.sub_le _ _
      exact (Nat.mul_le_mul_right _ hdiv_le).trans (Nat.div_mul_le_self t _)
    have hM_eq : splitBound r h t =
        t / 2 ^ splitShift r h t - splitFixed r h t * 2 ^ splitWindow r h t := by
      have hc2 := split_case2_eq ht_lo
      rw [hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2]
    rw [hM_eq, hpow_m]
    calc splitFixed r h t * (2 ^ splitShift r h t * 2 ^ splitWindow r h t) +
          2 ^ splitShift r h t *
            (t / 2 ^ splitShift r h t - splitFixed r h t * 2 ^ splitWindow r h t)
        = 2 ^ splitShift r h t * (splitFixed r h t * 2 ^ splitWindow r h t) +
            2 ^ splitShift r h t *
              (t / 2 ^ splitShift r h t - splitFixed r h t * 2 ^ splitWindow r h t) := by ring
      _ = 2 ^ splitShift r h t *
            (splitFixed r h t * 2 ^ splitWindow r h t +
              (t / 2 ^ splitShift r h t - splitFixed r h t * 2 ^ splitWindow r h t)) := by
          rw [← mul_add]
      _ = 2 ^ splitShift r h t * (t / 2 ^ splitShift r h t) := by
          rw [Nat.add_sub_of_le hq_ge]

/-! ### Section 5.3: Piece Counts `X_j`, Vault Observation `V`, and Lemma 5.2 -/

/-- Piece value indexed by `j ∈ {0, 1, …, m + 1}` (`main.tex:901`):
`pieceValue 0 = 0`, and `pieceValue j = 2^(j - 1)` for `j ≥ 1`. -/
@[nolint defsWithUnderscore]
def pieceValue (j : ℕ) : ℕ :=
  if j = 0 then 0 else 2 ^ (j - 1)

/-- `pieceValue 0 = 0`. -/
@[simp]
theorem pieceValue_zero : pieceValue 0 = 0 := by
  rfl

/-- For `1 ≤ j`, `pieceValue j = 2 ^ (j - 1)`. -/
theorem pieceValue_pos {j : ℕ} (hj : 1 ≤ j) : pieceValue j = 2 ^ (j - 1) := by
  unfold pieceValue
  simp [show j ≠ 0 by omega]

/-- Number of vaults receiving piece value `pieceValue j` for a given `(r, h, t, i)`
(random variable `X_j`, `main.tex:901`). -/
@[nolint defsWithUnderscore]
def pieceCount (r h t i j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 ^ r))).filter
    (fun u ↦ splitPieces r h t i u = pieceValue j)).card

/-- Helper equating `Fin`-filtered cardinality with `List.count`. -/
private theorem card_fin_filter_getD_eq_count {n : ℕ} {l : List ℕ} (hlen : l.length = n) (v : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun u ↦ l.getD u.val 0 = v)).card = l.count v := by
  subst hlen
  have hget : ∀ u : Fin l.length, l.getD u.val 0 = l[u.val] := by
    intro u
    simp [List.getD_eq_getElem?_getD]
  simp_rw [hget]
  have h1 : ((Finset.univ : Finset (Fin l.length)).filter (fun u ↦ l[u.val] = v)).card =
      ∑ u : Fin l.length, if l[u.val] = v then 1 else 0 := by
    rw [Finset.sum_boole]
    simp
  rw [h1]
  have h2 : ∑ u : Fin l.length, (if l[u.val] = v then 1 else 0) =
      (l.map (fun x ↦ if x = v then 1 else 0)).sum := by
    have := List.sum_ofFn (f := fun u : Fin l.length ↦ if l[u.val] = v then 1 else 0)
    rw [← this]
    congr 1
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    simp
  rw [h2]
  clear h1 h2 hget
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq]
    by_cases hxv : x = v <;> simp [hxv, ih, add_comm]

/-- Exact formula for `pieceCount r h t i j` when `1 ≤ j ≤ m + 1`. -/
theorem pieceCount_pos_eq {r h t i j : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hi : i ≤ splitBound r h t)
    (hj1 : 1 ≤ j) :
    pieceCount r h t i j =
      (if j = maxExp r h + 1 then splitFixed r h t else 0) +
        (if splitShift r h t ≤ j - 1 ∧ i.testBit (j - 1 - splitShift r h t) = true then 1 else 0) +
        (if splitShift r h t ≤ j - 1 ∧
            (splitBound r h t - i).testBit (j - 1 - splitShift r h t) = true then 1 else 0) := by
  have hlen := splitPiecesList_length hr hh hm ht1 hth hi
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  have hilt : i < 2 ^ (splitWindow r h t + 1) := lt_of_le_of_lt hi hM.2
  have hmlt : splitBound r h t - i < 2 ^ (splitWindow r h t + 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _) hM.2
  have hpv : pieceValue j = 2 ^ (j - 1) := by
    unfold pieceValue
    simp [show j ≠ 0 by omega]
  unfold pieceCount
  rw [hpv]
  change ((Finset.univ : Finset (Fin (2 ^ r))).filter
    (fun u ↦ (splitPiecesList r h t i).getD u.val 0 = 2 ^ (j - 1))).card = _
  rw [card_fin_filter_getD_eq_count hlen]
  unfold splitPiecesList splitNonzeroPieces
  rw [List.count_append, List.count_append, List.count_append, List.count_replicate,
    List.count_replicate]
  have h0ne : (0 == 2 ^ (j - 1)) = false := by
    simp only [beq_eq_false_iff_ne]
    exact (Nat.pos_of_ne_zero (by positivity : 2 ^ (j - 1) ≠ 0)).ne
  rw [h0ne]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hrep : (if (2 ^ maxExp r h == 2 ^ (j - 1)) = true then splitFixed r h t else 0) =
      if j = maxExp r h + 1 then splitFixed r h t else 0 := by
    have hiff : (2 ^ maxExp r h == 2 ^ (j - 1)) = true ↔ j = maxExp r h + 1 := by
      simp only [beq_iff_eq]
      constructor
      · intro hpow
        have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow
        omega
      · intro hj
        congr 1
        omega
    by_cases hcond : j = maxExp r h + 1
    · simp [hcond]
    · simp [hcond, show (2 ^ maxExp r h == 2 ^ (j - 1)) ≠ true from fun h ↦ hcond (hiff.mp h)]
  rw [hrep, binaryPowersList_count_two_pow, binaryPowersList_count_two_pow]
  have hdrop : ∀ x : ℕ, x < 2 ^ (splitWindow r h t + 1) →
      (if splitShift r h t ≤ j - 1 ∧ j - 1 - splitShift r h t < splitWindow r h t + 1 ∧
          x.testBit (j - 1 - splitShift r h t) = true then 1 else 0) =
      if splitShift r h t ≤ j - 1 ∧ x.testBit (j - 1 - splitShift r h t) = true then 1 else 0 := by
    intro x hx
    by_cases htb : splitShift r h t ≤ j - 1 ∧ x.testBit (j - 1 - splitShift r h t) = true
    · have hltw : j - 1 - splitShift r h t < splitWindow r h t + 1 := by
        by_contra hge
        have hpow : 2 ^ (splitWindow r h t + 1) ≤ 2 ^ (j - 1 - splitShift r h t) :=
          Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
        have hle := two_pow_le_of_testBit htb.2
        omega
      simp [htb.1, htb.2, hltw]
    · have hnot : ¬(splitShift r h t ≤ j - 1 ∧
          j - 1 - splitShift r h t < splitWindow r h t + 1 ∧
          x.testBit (j - 1 - splitShift r h t) = true) := fun ⟨h1, _, h3⟩ ↦ htb ⟨h1, h3⟩
      simp only [htb, hnot, ↓reduceIte]
  rw [hdrop i hilt, hdrop (splitBound r h t - i) hmlt]

/-- Exact formula for `pieceCount r h t i 0` (number of `0`-padded vaults). -/
theorem pieceCount_zero_eq {r h t i : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hi : i ≤ splitBound r h t) :
    pieceCount r h t i 0 =
      2 ^ r - (splitFixed r h t + bitCount i + bitCount (splitBound r h t - i)) := by
  have hlen := splitPiecesList_length hr hh hm ht1 hth hi
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  have hilt : i < 2 ^ (splitWindow r h t + 1) := lt_of_le_of_lt hi hM.2
  have hmlt : splitBound r h t - i < 2 ^ (splitWindow r h t + 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _) hM.2
  unfold pieceCount pieceValue
  simp only [↓reduceIte]
  change ((Finset.univ : Finset (Fin (2 ^ r))).filter
    (fun u ↦ (splitPiecesList r h t i).getD u.val 0 = 0)).card = _
  rw [card_fin_filter_getD_eq_count hlen]
  unfold splitPiecesList splitNonzeroPieces
  rw [List.count_append, List.count_append, List.count_append, List.count_replicate,
    List.count_replicate, binaryPowersList_count_zero, binaryPowersList_count_zero]
  have hpow_ne : (2 ^ maxExp r h == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    positivity
  rw [hpow_ne]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, zero_add, add_zero,
    List.length_append, List.length_replicate,
    binaryPowersList_length hilt, binaryPowersList_length hmlt]

/-- Distribution of the piece size `V` observed by a uniformly chosen vault given `T = t`
(`main.tex:901`). -/
@[nolint defsWithUnderscore]
noncomputable def vaultPiecePMF (r h t : ℕ) : PMF ℕ :=
  (uniformUpTo (splitBound r h t)).bind fun i ↦
    (uniformOfFintype (Fin (2 ^ r))).map fun u ↦ splitPieces r h t i u

/-- Conditional expectation `E[X_j | T = t]` (`main.tex:901`). -/
@[nolint defsWithUnderscore]
noncomputable def condExpX (r h t j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (splitBound r h t + 1),
    (uniformUpTo (splitBound r h t) i).toReal * (pieceCount r h t i j : ℝ)

/-- `condExpX r h t j` is always nonnegative. -/
theorem condExpX_nonneg (r h t j : ℕ) : 0 ≤ condExpX r h t j := by
  unfold condExpX
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- Exact vault-piece probability identity (`main.tex:901`): the probability that a randomly
chosen vault observes `pieceValue j` given `T = t` equals `E[X_j | T = t] / k`. -/
theorem vaultPiecePMF_toReal_eq_condExpX_div (r h t j : ℕ) :
    (vaultPiecePMF r h t (pieceValue j)).toReal = condExpX r h t j / (2 ^ r : ℝ) := by
  unfold vaultPiecePMF condExpX
  rw [PMF.bind_apply, tsum_eq_sum (s := Finset.range (splitBound r h t + 1))]
  · have hinner : ∀ i ∈ Finset.range (splitBound r h t + 1),
        ((uniformOfFintype (Fin (2 ^ r))).map (fun u ↦ splitPieces r h t i u)) (pieceValue j) =
          (pieceCount r h t i j : ℝ≥0∞) * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
      intro i _
      rw [PMF.map_apply, tsum_fintype]
      have hsum : (∑ u : Fin (2 ^ r),
          @ite ℝ≥0∞ (pieceValue j = splitPieces r h t i u) (Classical.propDecidable _)
            (uniformOfFintype (Fin (2 ^ r)) u) 0) =
          ∑ u : Fin (2 ^ r),
            if splitPieces r h t i u = pieceValue j then ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [uniformOfFintype_apply, Fintype.card_fin]
        by_cases heq : splitPieces r h t i u = pieceValue j
        · simp [heq]
        · simp [heq, Ne.symm heq]
      rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    have hfin : ∀ i ∈ Finset.range (splitBound r h t + 1),
        uniformUpTo (splitBound r h t) i *
          ((uniformOfFintype (Fin (2 ^ r))).map (fun u ↦ splitPieces r h t i u)) (pieceValue j) ≠
          ⊤ := by
      intro i _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_sum hfin, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hinner i hi, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, mul_assoc]
    push_cast
    rfl
  · intro i hi
    have hgt : splitBound r h t < i :=
      not_le.mp (Nat.lt_succ_iff.not.mp (Finset.mem_range.not.mp hi))
    rw [uniformUpTo_apply_of_gt hgt, zero_mul]

/-- Closed-form conditional expectation `E[X_j | T = t]` for `1 ≤ j ≤ m + 1` in terms of
`splitFixed` and `bitOneProb`. -/
theorem condExpX_pos_eq {r h t j : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hj1 : 1 ≤ j) :
    condExpX r h t j =
      (if j = maxExp r h + 1 then (splitFixed r h t : ℝ) else 0) +
        if splitShift r h t ≤ j - 1 then
          2 * bitOneProb (splitBound r h t) (j - 1 - splitShift r h t)
        else 0 := by
  set M := splitBound r h t
  set s := splitShift r h t
  set d := splitFixed r h t
  have hsum_unif : ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal = 1 :=
    sum_uniformUpTo_toReal M
  have hbit_sum : ∀ b : ℕ,
      ∑ i ∈ Finset.range (M + 1),
        (uniformUpTo M i).toReal * (if i.testBit b = true then (1 : ℝ) else 0) =
      bitOneProb M b := by
    intro b
    rw [bitOneProb_eq_card_div]
    have hterm : ∀ i ∈ Finset.range (M + 1),
        (uniformUpTo M i).toReal * (if i.testBit b = true then (1 : ℝ) else 0) =
        if i.testBit b = true then ((M + 1 : ℝ))⁻¹ else 0 := by
      intro i hi
      rw [uniformUpTo_toReal_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hbit_sum_reflect : ∀ b : ℕ,
      ∑ i ∈ Finset.range (M + 1),
        (uniformUpTo M i).toReal * (if (M - i).testBit b = true then (1 : ℝ) else 0) =
      bitOneProb M b := by
    intro b
    rw [← hbit_sum b]
    have h1 : ∀ i ∈ Finset.range (M + 1),
        (uniformUpTo M i).toReal * (if (M - i).testBit b = true then (1 : ℝ) else 0) =
        (uniformUpTo M (M - i)).toReal * (if (M - i).testBit b = true then (1 : ℝ) else 0) := by
      intro i hi
      have hle : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [uniformUpTo_toReal_of_le hle, uniformUpTo_toReal_of_le (Nat.sub_le M i)]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_range_reflect
      (fun k ↦ (uniformUpTo M k).toReal * (if k.testBit b = true then (1 : ℝ) else 0)) (M + 1)
  unfold condExpX
  have hsplit : ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal * (pieceCount r h t i j : ℝ) =
      (∑ i ∈ Finset.range (M + 1),
          (uniformUpTo M i).toReal * (if j = maxExp r h + 1 then (d : ℝ) else 0)) +
        (∑ i ∈ Finset.range (M + 1),
          (uniformUpTo M i).toReal *
            (if s ≤ j - 1 ∧ i.testBit (j - 1 - s) = true then (1 : ℝ) else 0)) +
        (∑ i ∈ Finset.range (M + 1),
          (uniformUpTo M i).toReal *
            (if s ≤ j - 1 ∧ (M - i).testBit (j - 1 - s) = true then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [pieceCount_pos_eq hr hh hm ht1 hth hle hj1]
    push_cast
    split_ifs <;> ring
  rw [hsplit, ← Finset.sum_mul, hsum_unif, one_mul, add_assoc]
  congr 1
  by_cases hsj : s ≤ j - 1
  · simp only [hsj, true_and, ↓reduceIte]
    rw [hbit_sum, hbit_sum_reflect]
    ring
  · simp [hsj]

/-- Closed-form conditional expectation `E[X_0 | T = t]` in terms of `splitFixed` and
`expectedBitCount`. -/
theorem condExpX_zero_eq {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    condExpX r h t 0 =
      (2 ^ r : ℝ) - (splitFixed r h t : ℝ) - 2 * expectedBitCount (splitBound r h t) := by
  set M := splitBound r h t
  set d := splitFixed r h t
  have hsum_unif : ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal = 1 :=
    sum_uniformUpTo_toReal M
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  unfold condExpX
  have hterm : ∀ i ∈ Finset.range (M + 1),
      (uniformUpTo M i).toReal * (pieceCount r h t i 0 : ℝ) =
      (uniformUpTo M i).toReal * ((2 ^ r : ℝ) - (d : ℝ)) -
        (uniformUpTo M i).toReal * ((bitCount i : ℝ) + (bitCount (M - i) : ℝ)) := by
    intro i hi
    have hle : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnz := splitNonzeroPieces_length_le hr hh hm ht1 hth hle
    have hilt : i < 2 ^ (splitWindow r h t + 1) := lt_of_le_of_lt hle hM.2
    have hmlt : splitBound r h t - i < 2 ^ (splitWindow r h t + 1) :=
      lt_of_le_of_lt (Nat.sub_le _ _) hM.2
    have hle_k : d + bitCount i + bitCount (M - i) ≤ 2 ^ r := by
      unfold splitNonzeroPieces at hnz
      simp only [List.length_append, List.length_replicate,
        binaryPowersList_length hilt, binaryPowersList_length hmlt] at hnz
      exact hnz
    rw [pieceCount_zero_eq hr hh hm ht1 hth hle, Nat.cast_sub hle_k]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum_unif, one_mul, expectedBitCount_add_reflect M]

/-- Dyadic decomposition of `splitBound r h t` as `2^c + a` with `c = splitWindow r h t` and
`a < 2^c`. -/
theorem splitBound_exists_add {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    ∃ a < 2 ^ splitWindow r h t, splitBound r h t = 2 ^ splitWindow r h t + a := by
  have hM := splitBound_mem_dyadic hr hh hm ht1 hth
  refine ⟨splitBound r h t - 2 ^ splitWindow r h t, ?_, (Nat.add_sub_of_le hM.1).symm⟩
  have : 2 ^ (splitWindow r h t + 1) = 2 ^ splitWindow r h t + 2 ^ splitWindow r h t := by ring
  omega

/-- Extended Lemma 5.2(i) (`lem:conditional-ubs`, `main.tex:919`): `E[X_j | T = t] ≤ 3/2` holds
not only for `1 ≤ j ≤ m - k/2`, but for all `1 ≤ j ≤ m`, and also for `j = m + 1` whenever
`t < 2^(m + 1)`. -/
theorem conditional_ub_nonmax {r h t j : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (hj1 : 1 ≤ j)
    (hcase : j < maxExp r h + 1 ∨ t < 2 ^ (maxExp r h + 1)) :
    condExpX r h t j ≤ 3 / 2 := by
  rw [condExpX_pos_eq hr hh hm ht1 hth hj1]
  have hfixed_zero : (if j = maxExp r h + 1 then (splitFixed r h t : ℝ) else 0) = 0 := by
    rcases hcase with hlt | htlt
    · simp [hlt.ne]
    · simp [(split_case1_eq htlt).1]
  rw [hfixed_zero, zero_add]
  obtain ⟨a, ha, hMeq⟩ := splitBound_exists_add hr hh hm ht1 hth
  split_ifs
  · have hbit : bitOneProb (2 ^ splitWindow r h t + a) (j - 1 - splitShift r h t) ≤ 3 / 4 :=
      binary_random_split_any_bit_le ha
    rw [hMeq]
    linarith
  · norm_num

/-- Stronger bound at `j = m + 1` in Case 1 (`t < 2^(m + 1)`): `E[X_{m+1} | T = t] ≤ 1`. -/
theorem conditional_ub_max_small {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht1 : 1 ≤ t) (hth : t < 2 ^ h) (ht_small : t < 2 ^ (maxExp r h + 1)) :
    condExpX r h t (maxExp r h + 1) ≤ 1 := by
  rw [condExpX_pos_eq hr hh hm ht1 hth (by omega : 1 ≤ maxExp r h + 1)]
  rw [(split_case1_eq ht_small).1]
  simp only [Nat.cast_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel]
  obtain ⟨a, ha, hMeq⟩ := splitBound_exists_add hr hh hm ht1 hth
  have hsw := splitShift_add_splitWindow_le hr hh hm ht1 hth
  split_ifs with hsle
  · rw [hMeq]
    rcases eq_or_lt_of_le (show splitWindow r h t ≤ maxExp r h - splitShift r h t by omega) with
      hceq | hclt
    · rw [← hceq]
      have htop := binary_random_split_top_bit ha
      linarith
    · rw [binary_random_split_above_top ha hclt]
      norm_num
  · norm_num

/-- Lemma 5.2(ii) (`lem:conditional-ubs`, `main.tex:920`, repaired from `X_m` / `2m` to
`X_{m+1}` / `2^m`): for every `1 ≤ t < 2^h`, `E[X_{m+1} | T = t] ≤ ⌊t / 2^m⌋`. -/
theorem conditional_ub_max {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    condExpX r h t (maxExp r h + 1) ≤ ((t / 2 ^ maxExp r h : ℕ) : ℝ) := by
  by_cases hlt_m : t < 2 ^ maxExp r h
  · have hlt_m1 : t < 2 ^ (maxExp r h + 1) := by
      have : 2 ^ (maxExp r h + 1) = 2 * 2 ^ maxExp r h := by ring
      omega
    rw [condExpX_pos_eq hr hh hm ht1 hth (by omega : 1 ≤ maxExp r h + 1),
      (split_case1_eq hlt_m1).1]
    simp only [Nat.cast_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel]
    have hdiv0 : t / 2 ^ maxExp r h = 0 := Nat.div_eq_of_lt hlt_m
    rw [hdiv0, Nat.cast_zero]
    split_ifs with hsle
    · have hM_lt : splitBound r h t < 2 ^ (maxExp r h - splitShift r h t) := by
        have hb := (split_case1_eq hlt_m1).2.2.2
        have hs := (split_case1_eq hlt_m1).2.2.1
        rw [hb, ← hs, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hsle]
        exact hlt_m
      rw [bitOneProb_eq_zero_of_lt_two_pow hM_lt]
      norm_num
    · rfl
  · have hge_m : 2 ^ maxExp r h ≤ t := not_lt.mp hlt_m
    by_cases hlt_m1 : t < 2 ^ (maxExp r h + 1)
    · have h1 : 1 ≤ t / 2 ^ maxExp r h :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge_m)
      have h1r : (1 : ℝ) ≤ ((t / 2 ^ maxExp r h : ℕ) : ℝ) := by exact_mod_cast h1
      exact (conditional_ub_max_small hr hh hm ht1 hth hlt_m1).trans h1r
    · have ht_lo : 2 ^ (maxExp r h + 1) ≤ t := not_lt.mp hlt_m1
      have hsw := splitShift_add_splitWindow_case2 hr hh hm ht_lo hth
      obtain ⟨a, ha, hMeq⟩ := splitBound_exists_add hr hh hm ht1 hth
      rw [condExpX_pos_eq hr hh hm ht1 hth (by omega : 1 ≤ maxExp r h + 1)]
      simp only [↓reduceIte, Nat.add_sub_cancel]
      have hsle : splitShift r h t ≤ maxExp r h := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsle))]
      have hsub : maxExp r h - splitShift r h t = splitWindow r h t := by omega
      rw [hsub, hMeq]
      have htop : bitOneProb (2 ^ splitWindow r h t + a) (splitWindow r h t) ≤ 1 / 2 :=
        binary_random_split_top_bit ha
      have hdiv_ge : 1 ≤ t / 2 ^ maxExp r h :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge_m)
      have hd_eq : (splitFixed r h t : ℝ) + 1 = ((t / 2 ^ maxExp r h : ℕ) : ℝ) := by
        rw [(split_case2_eq ht_lo).1]
        exact_mod_cast Nat.sub_add_cancel hdiv_ge
      linarith

/-- Lemma 5.2(iii) (`lem:conditional-ubs`, `main.tex:921`): `E[X_0 | T = t] ≤ k = 2^r`. -/
theorem conditional_ub_zero (r h t : ℕ) :
    condExpX r h t 0 ≤ (2 ^ r : ℝ) := by
  set M := splitBound r h t
  unfold condExpX
  have hterm : ∀ i ∈ Finset.range (M + 1),
      (uniformUpTo M i).toReal * (pieceCount r h t i 0 : ℝ) ≤
        (uniformUpTo M i).toReal * (2 ^ r : ℝ) := by
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hcard : pieceCount r h t i 0 ≤ 2 ^ r := by
      unfold pieceCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcard
  calc ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal * (pieceCount r h t i 0 : ℝ)
      ≤ ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal * (2 ^ r : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal) * (2 ^ r : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 ^ r : ℝ) := by rw [sum_uniformUpTo_toReal M, one_mul]

/-- **Lemma 5.2** (`lem:conditional-ubs`, `main.tex:916-923`): combined conditional upper bounds
for `1 ≤ t < 2^h`:
(i) `E[X_j | T = t] ≤ 3/2` for all `1 ≤ j ≤ m` (in particular `1 ≤ j ≤ m - k/2`), and for
`j = m + 1` when `t < 2^(m + 1)`;
(ii) `E[X_{m+1} | T = t] ≤ ⌊t / 2^m⌋`;
(iii) `E[X_0 | T = t] ≤ k = 2^r`. -/
theorem conditional_ubs {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) (ht1 : 1 ≤ t) (hth : t < 2 ^ h) :
    (∀ j, 1 ≤ j → (j < maxExp r h + 1 ∨ t < 2 ^ (maxExp r h + 1)) →
        condExpX r h t j ≤ 3 / 2) ∧
      condExpX r h t (maxExp r h + 1) ≤ ((t / 2 ^ maxExp r h : ℕ) : ℝ) ∧
      condExpX r h t 0 ≤ (2 ^ r : ℝ) :=
  ⟨fun _ hj hcase ↦ conditional_ub_nonmax hr hh hm ht1 hth hj hcase,
    conditional_ub_max hr hh hm ht1 hth,
    conditional_ub_zero r h t⟩

/-! ### Compiled-Source Note Counterexample (`main.tex:920`) -/

/-- Counterexample refuting the literal Lemma 5.2(ii) index `X_m` (`main.tex:920`, both with
`⌊t / 2^m⌋` and with `⌊t / (2m)⌋`): for `k = 8` (`r = 3`), `h = 5` (`m = 3`), and `t = 4`,
`E[X_3 | T = 4] = 2 / 5 > 0 = ⌊4 / 2^3⌋ = ⌊4 / (2 * 3)⌋`. -/
theorem conditional_ubs_xm_counterexample :
    maxExp 3 5 = 3 ∧
      condExpX 3 5 4 (maxExp 3 5) = 2 / 5 ∧
      ((4 / 2 ^ maxExp 3 5 : ℕ) : ℝ) < condExpX 3 5 4 (maxExp 3 5) ∧
      ((4 / (2 * maxExp 3 5) : ℕ) : ℝ) < condExpX 3 5 4 (maxExp 3 5) := by
  have hm3 : maxExp 3 5 = 3 := by decide
  have hval : condExpX 3 5 4 3 = 2 / 5 := by
    rw [condExpX_pos_eq (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)]
    have hc1 : 4 < 2 ^ (maxExp 3 5 + 1) := by decide
    have hs0 : splitShift 3 5 4 = 0 := by
      rw [(split_case1_eq hc1).2.2.1]
      have hlog : Nat.log 2 4 = 2 := by
        have h1 : 2 ^ 2 ≤ 4 := by norm_num
        have h2 : 4 < 2 ^ 3 := by norm_num
        exact le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h2))
          ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h1)
      rw [hlog]
      norm_num
    have hM4 : splitBound 3 5 4 = 4 := by
      have := (split_case1_eq hc1).2.2.2
      have hs0' : (Nat.log 2 4 + 1) - 2 ^ (3 - 1) = 0 := by
        have hlog : Nat.log 2 4 = 2 := by
          have h1 : 2 ^ 2 ≤ 4 := by norm_num
          have h2 : 4 < 2 ^ 3 := by norm_num
          exact le_antisymm
            (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h2))
            ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h1)
        rw [hlog]
        norm_num
      rw [this, hs0']
      norm_num
    rw [hm3, hs0, hM4]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, Nat.zero_le, Nat.sub_zero, zero_add]
    have hb : bitOneProb 4 2 = 1 / 5 := by
      simpa using binary_random_split_top_bit_counterexample.1
    rw [hb]
    norm_num
  rw [hm3, hval]
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2204_10611

end

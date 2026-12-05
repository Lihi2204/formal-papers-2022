module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ferrera, "An elementary example of
   Sard's Theorem sharpness", arXiv:2202.08000, https://arxiv.org/abs/2202.08000. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Rescaled Cantor Sets and Gap Measure Decomposition

For any contraction ratio `ρ ∈ (0, 1 / 2)`, removing a countable dyadic family of open intervals
`J_n^k(ρ)` of length `ρ ^ (n + 1)` from `[0, M_ρ]` with total span `M_ρ = ρ / (1 - 2 * ρ)`
produces a compact Lebesgue-null Cantor set `A_ρ = [0, M_ρ] \ J(ρ)`. Specializing to
`ρ = (3 ^ (2 / 3))⁻¹` yields `M = 1 / (3 ^ (2 / 3) - 2)` and
`ℒ(J_n) = 2 ^ (n - 1) * (3 ^ (2 / 3))⁻ⁿ` (in 1-based level indexing), while
`ρ = (3 ^ (1 / (1 + α)))⁻¹` covers the general `C^{1, α}` parameter family for
`-1 < α < log (3 / 2) / log 2`, and `ρ = 1 / 3` recovers the ternary Cantor set `cantorSet`.

## Main declarations

* `Papers.arxiv_2202_08000.cantorSpan`: total interval span `M_ρ = ρ / (1 - 2 * ρ)` and its
  geometric series representation `hasSum_cantorSpan` and `tsum_cantorSpan`.
* `Papers.arxiv_2202_08000.rescaledWordVal`, `rescaledGapLeft`, `rescaledGapRight`,
  `rescaledGap`: endpoints and open intervals `J_n^k(ρ)` indexed by `(n, k) : Σ n, Fin (2 ^ n)`.
* `Papers.arxiv_2202_08000.rescaledGapLevel`, `rescaledGapUnion`, `rescaledCantorSet`:
  level unions `J_n(ρ)`, total removed union `J(ρ)`, and the rescaled Cantor set `A_ρ`.
* `Papers.arxiv_2202_08000.pairwise_disjoint_rescaledGap`: pairwise disjointness of `J_n^k(ρ)`.
* `Papers.arxiv_2202_08000.volume_rescaledGapLevel`, `volume_rescaledGapUnion`,
  `volume_rescaledCantorSet`: Lebesgue measures `ℒ(J_n(ρ)) = 2 ^ n * ρ ^ (n + 1)`,
  `ℒ(J(ρ)) = M_ρ`, and `ℒ(A_ρ) = 0`.
* `Papers.arxiv_2202_08000.rescaledGapRight_le_rescaledGapLeft_iff_of_lt_half`: invariance of the
  relative order of removed gaps across all contraction ratios `ρ₁, ρ₂ ∈ (0, 1 / 2)`.
* `Papers.arxiv_2202_08000.hasSum_rescaledGap_length_of_mem_rescaledCantorSet`: every `x ∈ A_ρ`
  equals the sum of lengths of all removed gaps lying to its left.
* `Papers.arxiv_2202_08000.rescaledCantorSet_one_third`: equality `rescaledCantorSet (1 / 3) =
  cantorSet`.

## Source correspondence

* Main construction and measure calculation in `arXiv:2202.08000`: total span `M`, removed
  intervals `J_n^k`, level measures `ℒ(J_n)`, total gap measure `ℒ(J) = M`, and `ℒ(A) = 0`.
* Remark in `arXiv:2202.08000`: general parameter `ρ = (3 ^ (1 / (1 + α)))⁻¹` under the
  condition `2 < 3 ^ (1 / (1 + α))`, i.e., `α < log (3 / 2) / log 2`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2202_08000

/-! ### Total span and geometric series -/

/-- Total interval span `M_ρ = ρ / (1 - 2 * ρ)` for a rescaled Cantor set with ratio `ρ`. -/
noncomputable def cantorSpan (ρ : ℝ) : ℝ :=
  ρ / (1 - 2 * ρ)

/-- Definitional equation for `cantorSpan`. -/
theorem cantorSpan_def (ρ : ℝ) : cantorSpan ρ = ρ / (1 - 2 * ρ) :=
  rfl

/-- For `0 < ρ < 1 / 2`, the total span `cantorSpan ρ` is strictly positive. -/
theorem cantorSpan_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) : 0 < cantorSpan ρ := by
  rw [cantorSpan_def]
  exact div_pos hρ0 (by linarith)

/-- For `0 ≤ ρ < 1 / 2`, the total span `cantorSpan ρ` is nonnegative. -/
theorem cantorSpan_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2) : 0 ≤ cantorSpan ρ := by
  rw [cantorSpan_def]
  exact div_nonneg hρ0 (by linarith)

/-- Total span for the middle-thirds contraction ratio `1 / 3`: `cantorSpan (1 / 3) = 1`. -/
@[grind =]
theorem cantorSpan_one_third : cantorSpan (1 / 3) = 1 := by
  rw [cantorSpan_def]
  norm_num

/-- Algebraic rewrite `cantorSpan r⁻¹ = 1 / (r - 2)` for `2 < r`. -/
theorem cantorSpan_inv_eq {r : ℝ} (hr : 2 < r) : cantorSpan r⁻¹ = 1 / (r - 2) := by
  rw [cantorSpan_def]
  have hr0 : r ≠ 0 := by linarith
  field_simp [hr0]

/-- Elementary inequality `2 < 3 ^ (2 / 3)` used for the `C^{1, 1/2}` Sard example. -/
theorem two_lt_three_rpow_two_thirds : (2 : ℝ) < (3 : ℝ) ^ (2 / 3 : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Total span for the contraction ratio `(3 ^ (2 / 3))⁻¹`. -/
theorem cantorSpan_three_rpow_neg_two_thirds :
    cantorSpan ((3 : ℝ) ^ (2 / 3 : ℝ))⁻¹ = 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) - 2) :=
  cantorSpan_inv_eq two_lt_three_rpow_two_thirds

/-- For `-1 < α < log (3 / 2) / log 2`, the base `3 ^ (1 / (1 + α))` exceeds `2`. -/
theorem two_lt_three_rpow_inv_one_add {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    (2 : ℝ) < (3 : ℝ) ^ (1 / (1 + α)) := by
  have h1α : 0 < 1 + α := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_div : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlt1 : α < Real.log 3 / Real.log 2 - 1 := by
    rw [hlog_div, sub_div, div_self hlog2.ne'] at hα1
    exact hα1
  have hlt2 : 1 + α < Real.log 3 / Real.log 2 := by linarith
  have hlt3 : Real.log 2 < Real.log 3 * (1 / (1 + α)) := by
    rw [lt_div_iff₀ hlog2] at hlt2
    rw [mul_one_div, lt_div_iff₀ h1α]
    linarith
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_lt_exp.mpr hlt3

@[simp, grind =]
theorem cantorSpan_zero : cantorSpan 0 = 0 := by
  rw [cantorSpan_def]
  norm_num

/-- For `-1 < α < log (3 / 2) / log 2`, the contraction ratio `(3 ^ (1 / (1 + α)))⁻¹`
is strictly less than `1 / 2`. -/
theorem inv_three_rpow_one_add_lt_half {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ((3 : ℝ) ^ (1 / (1 + α)))⁻¹ < 1 / 2 := by
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (two_lt_three_rpow_inv_one_add hα0 hα1)

/-- Total span for the Remark parameter `ρ = (3 ^ (1 / (1 + α)))⁻¹`. -/
theorem cantorSpan_inv_three_rpow_one_add {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    cantorSpan ((3 : ℝ) ^ (1 / (1 + α)))⁻¹ = 1 / ((3 : ℝ) ^ (1 / (1 + α)) - 2) :=
  cantorSpan_inv_eq (two_lt_three_rpow_inv_one_add hα0 hα1)

/-- Geometric series identity `∑' n, 2 ^ n * ρ ^ (n + 1) = cantorSpan ρ` as `HasSum`. -/
theorem hasSum_cantorSpan {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ n * ρ ^ (n + 1)) (cantorSpan ρ) := by
  have hgeom : HasSum (fun n : ℕ ↦ (2 * ρ) ^ n) (1 - 2 * ρ)⁻¹ :=
    hasSum_geometric_of_lt_one (by linarith) (by linarith)
  have hmul : HasSum (fun n : ℕ ↦ ρ * (2 * ρ) ^ n) (ρ * (1 - 2 * ρ)⁻¹) :=
    hgeom.mul_left ρ
  have hfun : (fun n : ℕ ↦ ρ * (2 * ρ) ^ n) = fun n : ℕ ↦ (2 : ℝ) ^ n * ρ ^ (n + 1) := by
    ext n
    ring
  rw [hfun, ← div_eq_mul_inv, ← cantorSpan_def] at hmul
  exact hmul

/-- Summability of the level gap lengths `2 ^ n * ρ ^ (n + 1)` for `0 ≤ ρ < 1 / 2`. -/
theorem summable_cantorSpan {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * ρ ^ (n + 1)) :=
  (hasSum_cantorSpan hρ0 hρ2).summable

/-- `tsum` identity `∑' n, 2 ^ n * ρ ^ (n + 1) = cantorSpan ρ` for `0 ≤ ρ < 1 / 2`. -/
theorem tsum_cantorSpan {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    ∑' n : ℕ, (2 : ℝ) ^ n * ρ ^ (n + 1) = cantorSpan ρ :=
  (hasSum_cantorSpan hρ0 hρ2).tsum_eq

/-- Geometric series identity `∑' n, 2 ^ n / r ^ (n + 1) = 1 / (r - 2)` for `2 < r`. -/
theorem hasSum_two_pow_div_rpow {r : ℝ} (hr : 2 < r) :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ n / r ^ (n + 1)) (1 / (r - 2)) := by
  have hr0 : 0 ≤ r⁻¹ := by positivity
  have hr2 : r⁻¹ < 1 / 2 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hr
  have h := hasSum_cantorSpan hr0 hr2
  rw [cantorSpan_inv_eq hr] at h
  refine h.congr_fun fun n ↦ ?_
  rw [div_eq_mul_inv, inv_pow]

/-- `tsum` identity `∑' n, 2 ^ n / r ^ (n + 1) = 1 / (r - 2)` for `2 < r`. -/
theorem tsum_two_pow_div_rpow {r : ℝ} (hr : 2 < r) :
    ∑' n : ℕ, (2 : ℝ) ^ n / r ^ (n + 1) = 1 / (r - 2) :=
  (hasSum_two_pow_div_rpow hr).tsum_eq

/-- Exact `tsum` value `∑' n, 2 ^ n / (3 ^ (2 / 3)) ^ (n + 1) = 1 / (3 ^ (2 / 3) - 2)`. -/
theorem tsum_three_rpow_two_thirds :
    ∑' n : ℕ, (2 : ℝ) ^ n / ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (n + 1) =
      1 / ((3 : ℝ) ^ (2 / 3 : ℝ) - 2) :=
  tsum_two_pow_div_rpow two_lt_three_rpow_two_thirds

/-! ### Rescaled word values and gap endpoints -/

/-- Left endpoint of the `k`-th pre-Cantor closed interval at level `n` with contraction `ρ`. -/
noncomputable def rescaledWordVal (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  cantorSpan ρ * ∑ i ∈ Finset.range n,
    if Nat.testBit k.1 (n - 1 - i) then (1 - ρ) * ρ ^ i else 0

/-- Definitional equation for `rescaledWordVal`. -/
theorem rescaledWordVal_def (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledWordVal ρ n k = cantorSpan ρ * ∑ i ∈ Finset.range n,
      if Nat.testBit k.1 (n - 1 - i) then (1 - ρ) * ρ ^ i else 0 :=
  rfl

@[simp, grind =]
theorem rescaledWordVal_zero (ρ : ℝ) (k : Fin (2 ^ 0)) : rescaledWordVal ρ 0 k = 0 := by
  simp [rescaledWordVal_def]

/-- For `0 ≤ ρ < 1 / 2`, `rescaledWordVal ρ n k` is nonnegative. -/
theorem rescaledWordVal_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : 0 ≤ rescaledWordVal ρ n k := by
  rw [rescaledWordVal_def]
  refine mul_nonneg (cantorSpan_nonneg hρ0 hρ2) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact mul_nonneg (by linarith) (pow_nonneg hρ0 i)
  · exact le_rfl

/-- Left endpoint of the `k`-th removed open interval `J_n^k(ρ)` at level `n`. -/
noncomputable def rescaledGapLeft (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  rescaledWordVal ρ n k + cantorSpan ρ * ρ ^ (n + 1)

/-- Definitional equation for `rescaledGapLeft`. -/
theorem rescaledGapLeft_def (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapLeft ρ n k = rescaledWordVal ρ n k + cantorSpan ρ * ρ ^ (n + 1) :=
  rfl

@[simp, grind =]
theorem rescaledGapLeft_zero (ρ : ℝ) (k : Fin (2 ^ 0)) :
    rescaledGapLeft ρ 0 k = ρ * cantorSpan ρ := by
  rw [rescaledGapLeft_def, rescaledWordVal_zero]
  ring

/-- Right endpoint of the `k`-th removed open interval `J_n^k(ρ)` at level `n`. -/
noncomputable def rescaledGapRight (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  rescaledGapLeft ρ n k + ρ ^ (n + 1)

/-- Definitional equation for `rescaledGapRight`. -/
theorem rescaledGapRight_def (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapRight ρ n k = rescaledGapLeft ρ n k + ρ ^ (n + 1) :=
  rfl

/-- For `0 ≤ ρ < 1 / 2`, the left endpoint `rescaledGapLeft ρ n k` is nonnegative. -/
theorem rescaledGapLeft_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : 0 ≤ rescaledGapLeft ρ n k := by
  rw [rescaledGapLeft_def]
  exact add_nonneg (rescaledWordVal_nonneg hρ0 hρ2 n k)
    (mul_nonneg (cantorSpan_nonneg hρ0 hρ2) (pow_nonneg hρ0 (n + 1)))

/-- For `0 < ρ < 1 / 2`, the left endpoint `rescaledGapLeft ρ n k` is strictly positive. -/
theorem rescaledGapLeft_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : 0 < rescaledGapLeft ρ n k := by
  rw [rescaledGapLeft_def]
  exact add_pos_of_nonneg_of_pos (rescaledWordVal_nonneg hρ0.le hρ2 n k)
    (mul_pos (cantorSpan_pos hρ0 hρ2) (pow_pos hρ0 (n + 1)))

/-- For `0 < ρ`, every removed interval has `rescaledGapLeft ρ n k < rescaledGapRight ρ n k`. -/
theorem rescaledGapLeft_lt_rescaledGapRight {ρ : ℝ} (hρ0 : 0 < ρ)
    (n : ℕ) (k : Fin (2 ^ n)) : rescaledGapLeft ρ n k < rescaledGapRight ρ n k := by
  rw [rescaledGapRight_def]
  exact lt_add_of_pos_right _ (pow_pos hρ0 (n + 1))

private lemma rescaledWordVal_le_cantorSpan_mul_one_sub_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledWordVal ρ n k ≤ cantorSpan ρ * (1 - ρ ^ n) := by
  rw [rescaledWordVal_def]
  refine mul_le_mul_of_nonneg_left ?_ (cantorSpan_nonneg hρ0 hρ2)
  calc
    ∑ i ∈ Finset.range n, (if Nat.testBit k.1 (n - 1 - i) then (1 - ρ) * ρ ^ i else 0)
      ≤ ∑ i ∈ Finset.range n, (1 - ρ) * ρ ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by linarith) (pow_nonneg hρ0 i)
    _ = ∑ i ∈ Finset.range n, (ρ ^ i - ρ ^ (i + 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = 1 - ρ ^ n := by
        simpa using Finset.sum_range_sub' (fun i ↦ ρ ^ i) n

private lemma rescaledGapRight_le_cantorSpan_mul_one_sub_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ2 : ρ < 1 / 2) (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapRight ρ n k ≤ cantorSpan ρ * (1 - ρ ^ (n + 1)) := by
  rw [rescaledGapRight_def, rescaledGapLeft_def]
  have h1 : rescaledWordVal ρ n k ≤ cantorSpan ρ * (1 - ρ ^ n) :=
    rescaledWordVal_le_cantorSpan_mul_one_sub_pow hρ0 hρ2 n k
  have h2ρ : 1 - 2 * ρ ≠ 0 := by linarith
  have hmul : cantorSpan ρ * (1 - 2 * ρ) = ρ := by
    rw [cantorSpan_def]
    exact div_mul_cancel₀ ρ h2ρ
  have hid : cantorSpan ρ * (1 - ρ ^ n) + cantorSpan ρ * ρ ^ (n + 1) + ρ ^ (n + 1) =
      cantorSpan ρ * (1 - ρ ^ (n + 1)) := by
    calc
      cantorSpan ρ * (1 - ρ ^ n) + cantorSpan ρ * ρ ^ (n + 1) + ρ ^ (n + 1)
        = cantorSpan ρ * (1 - ρ ^ (n + 1)) +
            (ρ ^ (n + 1) - cantorSpan ρ * (1 - 2 * ρ) * ρ ^ n) := by ring
      _ = cantorSpan ρ * (1 - ρ ^ (n + 1)) + (ρ ^ (n + 1) - ρ * ρ ^ n) := by rw [hmul]
      _ = cantorSpan ρ * (1 - ρ ^ (n + 1)) := by ring
  linarith

/-- For `0 ≤ ρ < 1 / 2`, every right gap endpoint satisfies
`rescaledGapRight ρ n k ≤ cantorSpan ρ`. -/
theorem rescaledGapRight_le_cantorSpan {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : rescaledGapRight ρ n k ≤ cantorSpan ρ := by
  refine (rescaledGapRight_le_cantorSpan_mul_one_sub_pow hρ0 hρ2 n k).trans ?_
  have hsub : 1 - ρ ^ (n + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hρ0 (n + 1))
  simpa using mul_le_mul_of_nonneg_left hsub (cantorSpan_nonneg hρ0 hρ2)

/-- For `0 < ρ < 1 / 2`, every right gap endpoint is strictly less than `cantorSpan ρ`. -/
theorem rescaledGapRight_lt_cantorSpan {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : rescaledGapRight ρ n k < cantorSpan ρ := by
  refine (rescaledGapRight_le_cantorSpan_mul_one_sub_pow hρ0.le hρ2 n k).trans_lt ?_
  have hsub : 1 - ρ ^ (n + 1) < 1 := sub_lt_self 1 (pow_pos hρ0 (n + 1))
  simpa using mul_lt_mul_of_pos_left hsub (cantorSpan_pos hρ0 hρ2)

@[simp, grind =]
theorem rescaledGapRight_sub_rescaledGapLeft (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapRight ρ n k - rescaledGapLeft ρ n k = ρ ^ (n + 1) := by
  rw [rescaledGapRight_def]
  ring

/-! ### Removed open intervals, gap levels, union, and rescaled Cantor set -/

/-- The `k`-th removed open interval `J_n^k(ρ)` at level `n`. -/
noncomputable def rescaledGap (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) : Set ℝ :=
  Set.Ioo (rescaledGapLeft ρ n k) (rescaledGapRight ρ n k)

/-- Definitional equation for `rescaledGap`. -/
theorem rescaledGap_def (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGap ρ n k = Set.Ioo (rescaledGapLeft ρ n k) (rescaledGapRight ρ n k) :=
  rfl

@[simp, grind =]
theorem mem_rescaledGap_iff {ρ : ℝ} {n : ℕ} {k : Fin (2 ^ n)} {x : ℝ} :
    x ∈ rescaledGap ρ n k ↔ rescaledGapLeft ρ n k < x ∧ x < rescaledGapRight ρ n k :=
  Iff.rfl

/-- Each removed open interval `J_n^k(ρ)` is contained in `(0, M_ρ)`. -/
theorem rescaledGap_subset_Ioo {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : rescaledGap ρ n k ⊆ Set.Ioo 0 (cantorSpan ρ) :=
  Set.Ioo_subset_Ioo (rescaledGapLeft_nonneg hρ0 hρ2 n k)
    (rescaledGapRight_le_cantorSpan hρ0 hρ2 n k)

/-- Each removed open interval `J_n^k(ρ)` is contained in `[0, M_ρ]`. -/
theorem rescaledGap_subset_Icc {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : rescaledGap ρ n k ⊆ Set.Icc 0 (cantorSpan ρ) :=
  (rescaledGap_subset_Ioo hρ0 hρ2 n k).trans Set.Ioo_subset_Icc_self

/-- Each removed interval `J_n^k(ρ)` is Borel measurable. -/
theorem measurableSet_rescaledGap (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    MeasurableSet (rescaledGap ρ n k) :=
  measurableSet_Ioo

/-- Each removed interval `J_n^k(ρ)` is open. -/
theorem isOpen_rescaledGap (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    IsOpen (rescaledGap ρ n k) :=
  isOpen_Ioo

/-- Supremum of `J_n^k(ρ)` is its right endpoint `rescaledGapRight ρ n k`. -/
theorem sSup_rescaledGap {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) (k : Fin (2 ^ n)) :
    sSup (rescaledGap ρ n k) = rescaledGapRight ρ n k := by
  rw [rescaledGap_def, csSup_Ioo (rescaledGapLeft_lt_rescaledGapRight hρ0 n k)]

/-- Infimum of `J_n^k(ρ)` is its left endpoint `rescaledGapLeft ρ n k`. -/
theorem sInf_rescaledGap {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) (k : Fin (2 ^ n)) :
    sInf (rescaledGap ρ n k) = rescaledGapLeft ρ n k := by
  rw [rescaledGap_def, csInf_Ioo (rescaledGapLeft_lt_rescaledGapRight hρ0 n k)]

/-- Topological frontier of `J_n^k(ρ)` consists of its two endpoints. -/
theorem frontier_rescaledGap {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) (k : Fin (2 ^ n)) :
    frontier (rescaledGap ρ n k) = {rescaledGapLeft ρ n k, rescaledGapRight ρ n k} := by
  rw [rescaledGap_def, frontier_Ioo (rescaledGapLeft_lt_rescaledGapRight hρ0 n k)]

@[simp, grind =]
theorem volume_rescaledGap (ρ : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    volume (rescaledGap ρ n k) = ENNReal.ofReal (ρ ^ (n + 1)) := by
  rw [rescaledGap_def, Real.volume_Ioo, rescaledGapRight_sub_rescaledGapLeft]

/-- Union `J_n(ρ) = ⋃ k, J_n^k(ρ)` of the `2 ^ n` removed open intervals at level `n`. -/
noncomputable def rescaledGapLevel (ρ : ℝ) (n : ℕ) : Set ℝ :=
  ⋃ k : Fin (2 ^ n), rescaledGap ρ n k

/-- Definitional equation for `rescaledGapLevel`. -/
theorem rescaledGapLevel_def (ρ : ℝ) (n : ℕ) :
    rescaledGapLevel ρ n = ⋃ k : Fin (2 ^ n), rescaledGap ρ n k :=
  rfl

@[grind =]
theorem mem_rescaledGapLevel_iff {ρ : ℝ} {n : ℕ} {x : ℝ} :
    x ∈ rescaledGapLevel ρ n ↔ ∃ k : Fin (2 ^ n), x ∈ rescaledGap ρ n k :=
  Set.mem_iUnion

/-- Each level union `J_n(ρ)` is Borel measurable. -/
theorem measurableSet_rescaledGapLevel (ρ : ℝ) (n : ℕ) :
    MeasurableSet (rescaledGapLevel ρ n) :=
  MeasurableSet.iUnion fun k ↦ measurableSet_rescaledGap ρ n k

/-- Each level union `J_n(ρ)` is open. -/
theorem isOpen_rescaledGapLevel (ρ : ℝ) (n : ℕ) :
    IsOpen (rescaledGapLevel ρ n) :=
  isOpen_iUnion fun k ↦ isOpen_rescaledGap ρ n k

/-- Total union `J(ρ) = ⋃ n, J_n(ρ)` of all removed open intervals. -/
noncomputable def rescaledGapUnion (ρ : ℝ) : Set ℝ :=
  ⋃ n : ℕ, rescaledGapLevel ρ n

/-- Definitional equation for `rescaledGapUnion`. -/
theorem rescaledGapUnion_def (ρ : ℝ) :
    rescaledGapUnion ρ = ⋃ n : ℕ, rescaledGapLevel ρ n :=
  rfl

@[grind =]
theorem mem_rescaledGapUnion_iff {ρ : ℝ} {x : ℝ} :
    x ∈ rescaledGapUnion ρ ↔ ∃ n : ℕ, ∃ k : Fin (2 ^ n), x ∈ rescaledGap ρ n k := by
  simp only [rescaledGapUnion_def, rescaledGapLevel_def, Set.mem_iUnion]

/-- Total gap union `J(ρ)` is Borel measurable. -/
theorem measurableSet_rescaledGapUnion (ρ : ℝ) :
    MeasurableSet (rescaledGapUnion ρ) :=
  MeasurableSet.iUnion fun n ↦ measurableSet_rescaledGapLevel ρ n

/-- Total gap union `J(ρ)` is open. -/
theorem isOpen_rescaledGapUnion (ρ : ℝ) :
    IsOpen (rescaledGapUnion ρ) :=
  isOpen_iUnion fun n ↦ isOpen_rescaledGapLevel ρ n

/-- For `0 ≤ ρ < 1 / 2`, `rescaledGapUnion ρ ⊆ Set.Ioo 0 (cantorSpan ρ)`. -/
theorem rescaledGapUnion_subset_Ioo {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    rescaledGapUnion ρ ⊆ Set.Ioo 0 (cantorSpan ρ) :=
  Set.iUnion_subset fun n ↦ Set.iUnion_subset fun k ↦ rescaledGap_subset_Ioo hρ0 hρ2 n k

/-- For `0 ≤ ρ < 1 / 2`, `rescaledGapUnion ρ ⊆ Set.Icc 0 (cantorSpan ρ)`. -/
theorem rescaledGapUnion_subset_Icc {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    rescaledGapUnion ρ ⊆ Set.Icc 0 (cantorSpan ρ) :=
  (rescaledGapUnion_subset_Ioo hρ0 hρ2).trans Set.Ioo_subset_Icc_self

/-- The `ρ`-rescaled Cantor set `A_ρ = [0, M_ρ] \ J(ρ)`. -/
noncomputable def rescaledCantorSet (ρ : ℝ) : Set ℝ :=
  Set.Icc 0 (cantorSpan ρ) \ rescaledGapUnion ρ

/-- Definitional equation for `rescaledCantorSet`. -/
theorem rescaledCantorSet_def (ρ : ℝ) :
    rescaledCantorSet ρ = Set.Icc 0 (cantorSpan ρ) \ rescaledGapUnion ρ :=
  rfl

@[simp, grind =]
theorem mem_rescaledCantorSet_iff {ρ : ℝ} {x : ℝ} :
    x ∈ rescaledCantorSet ρ ↔ 0 ≤ x ∧ x ≤ cantorSpan ρ ∧ x ∉ rescaledGapUnion ρ := by
  simp [rescaledCantorSet_def, and_assoc]

/-! ### Self-similarity, order invariance, and disjointness of removed gaps -/

private lemma testBit_two_pow_add_self {n m : ℕ} (hm : m < 2 ^ n) :
    Nat.testBit (2 ^ n + m) n = true := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  nth_rw 1 [← mul_one (2 ^ n)]
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hm, add_zero]
  rfl

private lemma testBit_two_pow_add_lt {n m i : ℕ} (hi : i < n) :
    Nat.testBit (2 ^ n + m) i = Nat.testBit m i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hn : n = (n - i - 1) + 1 + i := by omega
  have hpow : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
    conv_lhs => rw [hn]
    ring
  rw [hpow, Nat.mul_add_div (by positivity), Nat.mul_add_mod]

private lemma rescaledWordVal_succ_left (ρ : ℝ) {n : ℕ} (k : Fin (2 ^ (n + 1)))
    (hk : k.1 < 2 ^ n) :
    rescaledWordVal ρ (n + 1) k = ρ * rescaledWordVal ρ n ⟨k.1, hk⟩ := by
  rw [rescaledWordVal_def, rescaledWordVal_def, Finset.sum_range_succ']
  have htop : Nat.testBit k.1 ((n + 1) - 1 - 0) = false :=
    Nat.testBit_eq_false_of_lt (by simpa using hk)
  simp only [htop, Bool.false_eq_true, ↓reduceIte, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (n + 1) - 1 - (j + 1) = n - 1 - j := by omega
  rw [hidx]
  split_ifs <;> ring

private lemma rescaledGapLeft_succ_left (ρ : ℝ) {n : ℕ} (k : Fin (2 ^ (n + 1)))
    (hk : k.1 < 2 ^ n) :
    rescaledGapLeft ρ (n + 1) k = ρ * rescaledGapLeft ρ n ⟨k.1, hk⟩ := by
  rw [rescaledGapLeft_def, rescaledWordVal_succ_left ρ k hk, rescaledGapLeft_def]
  ring

private lemma rescaledGapRight_succ_left (ρ : ℝ) {n : ℕ} (k : Fin (2 ^ (n + 1)))
    (hk : k.1 < 2 ^ n) :
    rescaledGapRight ρ (n + 1) k = ρ * rescaledGapRight ρ n ⟨k.1, hk⟩ := by
  rw [rescaledGapRight_def, rescaledGapLeft_succ_left ρ k hk, rescaledGapRight_def]
  ring

private lemma rescaledWordVal_succ_right (ρ : ℝ) {n : ℕ} (k : Fin (2 ^ (n + 1)))
    (hk : ¬ k.1 < 2 ^ n) :
    rescaledWordVal ρ (n + 1) k =
      (1 - ρ) * cantorSpan ρ + ρ * rescaledWordVal ρ n ⟨k.1 - 2 ^ n, by omega⟩ := by
  have hm : k.1 - 2 ^ n < 2 ^ n := by omega
  have hdecomp : k.1 = 2 ^ n + (k.1 - 2 ^ n) := by omega
  rw [rescaledWordVal_def, rescaledWordVal_def, Finset.sum_range_succ']
  have htop : Nat.testBit k.1 ((n + 1) - 1 - 0) = true := by
    rw [hdecomp]
    exact testBit_two_pow_add_self hm
  simp only [htop, ↓reduceIte, pow_zero, mul_one]
  have hsum : ∑ j ∈ Finset.range n,
      (if Nat.testBit k.1 ((n + 1) - 1 - (j + 1)) then (1 - ρ) * ρ ^ (j + 1) else 0) =
      ρ * ∑ j ∈ Finset.range n,
        (if Nat.testBit (k.1 - 2 ^ n) (n - 1 - j) then (1 - ρ) * ρ ^ j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hidx : (n + 1) - 1 - (j + 1) = n - 1 - j := by omega
    conv_lhs => rw [hidx, hdecomp, testBit_two_pow_add_lt (by omega)]
    split_ifs <;> ring
  rw [hsum]
  ring

private lemma rescaledGapLeft_succ_right (ρ : ℝ) {n : ℕ} (k : Fin (2 ^ (n + 1)))
    (hk : ¬ k.1 < 2 ^ n) :
    rescaledGapLeft ρ (n + 1) k =
      (1 - ρ) * cantorSpan ρ + ρ * rescaledGapLeft ρ n ⟨k.1 - 2 ^ n, by omega⟩ := by
  rw [rescaledGapLeft_def, rescaledWordVal_succ_right ρ k hk, rescaledGapLeft_def]
  ring

private lemma rescaledGapRight_succ_right (ρ : ℝ) {n : ℕ} (k : Fin (2 ^ (n + 1)))
    (hk : ¬ k.1 < 2 ^ n) :
    rescaledGapRight ρ (n + 1) k =
      (1 - ρ) * cantorSpan ρ + ρ * rescaledGapRight ρ n ⟨k.1 - 2 ^ n, by omega⟩ := by
  rw [rescaledGapRight_def, rescaledGapLeft_succ_right ρ k hk, rescaledGapRight_def]
  ring

private lemma rescaledGapRight_zero_eq {ρ : ℝ} (hρ2 : ρ < 1 / 2) (k : Fin (2 ^ 0)) :
    rescaledGapRight ρ 0 k = (1 - ρ) * cantorSpan ρ := by
  rw [rescaledGapRight_def, rescaledGapLeft_zero]
  have hmul : cantorSpan ρ * (1 - 2 * ρ) = ρ := by
    rw [cantorSpan_def]
    exact div_mul_cancel₀ ρ (by linarith)
  calc
    ρ * cantorSpan ρ + ρ ^ (0 + 1)
      = ρ * cantorSpan ρ + cantorSpan ρ * (1 - 2 * ρ) := by rw [hmul]; ring
    _ = (1 - ρ) * cantorSpan ρ := by ring

private def gapPrecedes : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, 0, _ => False
  | 0, _, n₂ + 1, k₂ => 2 ^ n₂ ≤ k₂
  | n₁ + 1, k₁, 0, _ => k₁ < 2 ^ n₁
  | n₁ + 1, k₁, n₂ + 1, k₂ =>
    if k₁ < 2 ^ n₁ then
      if k₂ < 2 ^ n₂ then gapPrecedes n₁ k₁ n₂ k₂ else True
    else
      if k₂ < 2 ^ n₂ then False else gapPrecedes n₁ (k₁ - 2 ^ n₁) n₂ (k₂ - 2 ^ n₂)

private lemma rescaledGapRight_le_rescaledGapLeft_iff_gapPrecedes
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    ∀ {n₁ : ℕ} (k₁ : Fin (2 ^ n₁)) {n₂ : ℕ} (k₂ : Fin (2 ^ n₂)),
      rescaledGapRight ρ n₁ k₁ ≤ rescaledGapLeft ρ n₂ k₂ ↔ gapPrecedes n₁ k₁.1 n₂ k₂.1
  | 0, k₁, 0, k₂ => by
    have hk₁ : k₁.1 = 0 := by simp
    have hk₂ : k₂.1 = 0 := by simp
    have hfin : k₁ = k₂ := Fin.ext (hk₁.trans hk₂.symm)
    subst hfin
    simpa [gapPrecedes] using rescaledGapLeft_lt_rescaledGapRight hρ0 0 k₁
  | 0, k₁, n₂ + 1, k₂ => by
    rw [rescaledGapRight_zero_eq hρ2 k₁]
    by_cases h₂ : k₂.1 < 2 ^ n₂
    · rw [rescaledGapLeft_succ_left ρ k₂ h₂]
      have hle : ρ * rescaledGapLeft ρ n₂ ⟨k₂.1, h₂⟩ < (1 - ρ) * cantorSpan ρ := by
        have hlt1 : rescaledGapLeft ρ n₂ ⟨k₂.1, h₂⟩ < cantorSpan ρ :=
          (rescaledGapLeft_lt_rescaledGapRight hρ0 n₂ ⟨k₂.1, h₂⟩).trans
            (rescaledGapRight_lt_cantorSpan hρ0 hρ2 n₂ ⟨k₂.1, h₂⟩)
        have hlt2 : ρ * cantorSpan ρ < (1 - ρ) * cantorSpan ρ :=
          mul_lt_mul_of_pos_right (by linarith) (cantorSpan_pos hρ0 hρ2)
        exact (mul_lt_mul_of_pos_left hlt1 hρ0).trans hlt2
      simp [gapPrecedes, h₂, not_le.mpr hle]
    · rw [rescaledGapLeft_succ_right ρ k₂ h₂]
      have hle : (1 - ρ) * cantorSpan ρ ≤
          (1 - ρ) * cantorSpan ρ + ρ * rescaledGapLeft ρ n₂ ⟨k₂.1 - 2 ^ n₂, by omega⟩ :=
        le_add_of_nonneg_right
          (mul_nonneg hρ0.le (rescaledGapLeft_nonneg hρ0.le hρ2 n₂ ⟨k₂.1 - 2 ^ n₂, by omega⟩))
      simp [gapPrecedes, not_lt.mp h₂, hle]
  | n₁ + 1, k₁, 0, k₂ => by
    rw [rescaledGapLeft_zero]
    by_cases h₁ : k₁.1 < 2 ^ n₁
    · rw [rescaledGapRight_succ_left ρ k₁ h₁]
      have hle : ρ * rescaledGapRight ρ n₁ ⟨k₁.1, h₁⟩ ≤ ρ * cantorSpan ρ :=
        mul_le_mul_of_nonneg_left
          (rescaledGapRight_le_cantorSpan hρ0.le hρ2 n₁ ⟨k₁.1, h₁⟩) hρ0.le
      simp [gapPrecedes, h₁, hle]
    · rw [rescaledGapRight_succ_right ρ k₁ h₁]
      have hlt : ρ * cantorSpan ρ <
          (1 - ρ) * cantorSpan ρ + ρ * rescaledGapRight ρ n₁ ⟨k₁.1 - 2 ^ n₁, by omega⟩ := by
        have hlt1 : ρ * cantorSpan ρ < (1 - ρ) * cantorSpan ρ :=
          mul_lt_mul_of_pos_right (by linarith) (cantorSpan_pos hρ0 hρ2)
        have hnn : 0 ≤ ρ * rescaledGapRight ρ n₁ ⟨k₁.1 - 2 ^ n₁, by omega⟩ :=
          mul_nonneg hρ0.le ((rescaledGapLeft_nonneg hρ0.le hρ2 n₁ _).trans
            (rescaledGapLeft_lt_rescaledGapRight hρ0 n₁ _).le)
        linarith
      simp [gapPrecedes, h₁, not_le.mpr hlt]
  | n₁ + 1, k₁, n₂ + 1, k₂ => by
    by_cases h₁ : k₁.1 < 2 ^ n₁ <;> by_cases h₂ : k₂.1 < 2 ^ n₂
    · rw [rescaledGapRight_succ_left ρ k₁ h₁, rescaledGapLeft_succ_left ρ k₂ h₂,
        mul_le_mul_iff_right₀ hρ0]
      simpa [gapPrecedes, h₁, h₂] using
        rescaledGapRight_le_rescaledGapLeft_iff_gapPrecedes hρ0 hρ2
          ⟨k₁.1, h₁⟩ ⟨k₂.1, h₂⟩
    · rw [rescaledGapRight_succ_left ρ k₁ h₁, rescaledGapLeft_succ_right ρ k₂ h₂]
      have h1 : ρ * rescaledGapRight ρ n₁ ⟨k₁.1, h₁⟩ ≤ ρ * cantorSpan ρ :=
        mul_le_mul_of_nonneg_left
          (rescaledGapRight_le_cantorSpan hρ0.le hρ2 n₁ ⟨k₁.1, h₁⟩) hρ0.le
      have h2 : ρ * cantorSpan ρ < (1 - ρ) * cantorSpan ρ :=
        mul_lt_mul_of_pos_right (by linarith) (cantorSpan_pos hρ0 hρ2)
      have h3 : (1 - ρ) * cantorSpan ρ ≤
          (1 - ρ) * cantorSpan ρ + ρ * rescaledGapLeft ρ n₂ ⟨k₂.1 - 2 ^ n₂, by omega⟩ :=
        le_add_of_nonneg_right
          (mul_nonneg hρ0.le (rescaledGapLeft_nonneg hρ0.le hρ2 n₂ ⟨k₂.1 - 2 ^ n₂, by omega⟩))
      have hle : ρ * rescaledGapRight ρ n₁ ⟨k₁.1, h₁⟩ ≤
          (1 - ρ) * cantorSpan ρ + ρ * rescaledGapLeft ρ n₂ ⟨k₂.1 - 2 ^ n₂, by omega⟩ :=
        h1.trans (h2.le.trans h3)
      simp [gapPrecedes, h₁, h₂, hle]
    · rw [rescaledGapRight_succ_right ρ k₁ h₁, rescaledGapLeft_succ_left ρ k₂ h₂]
      have h1 : ρ * rescaledGapLeft ρ n₂ ⟨k₂.1, h₂⟩ ≤ ρ * cantorSpan ρ :=
        mul_le_mul_of_nonneg_left
          ((rescaledGapLeft_lt_rescaledGapRight hρ0 n₂ ⟨k₂.1, h₂⟩).le.trans
            (rescaledGapRight_le_cantorSpan hρ0.le hρ2 n₂ ⟨k₂.1, h₂⟩)) hρ0.le
      have h2 : ρ * cantorSpan ρ < (1 - ρ) * cantorSpan ρ :=
        mul_lt_mul_of_pos_right (by linarith) (cantorSpan_pos hρ0 hρ2)
      have h3 : (1 - ρ) * cantorSpan ρ ≤
          (1 - ρ) * cantorSpan ρ + ρ * rescaledGapRight ρ n₁ ⟨k₁.1 - 2 ^ n₁, by omega⟩ :=
        le_add_of_nonneg_right
          (mul_nonneg hρ0.le ((rescaledGapLeft_nonneg hρ0.le hρ2 n₁ _).trans
            (rescaledGapLeft_lt_rescaledGapRight hρ0 n₁ _).le))
      have hlt : ρ * rescaledGapLeft ρ n₂ ⟨k₂.1, h₂⟩ <
          (1 - ρ) * cantorSpan ρ + ρ * rescaledGapRight ρ n₁ ⟨k₁.1 - 2 ^ n₁, by omega⟩ :=
        h1.trans_lt (h2.trans_le h3)
      simp [gapPrecedes, h₁, h₂, not_le.mpr hlt]
    · rw [rescaledGapRight_succ_right ρ k₁ h₁, rescaledGapLeft_succ_right ρ k₂ h₂,
        add_le_add_iff_left, mul_le_mul_iff_right₀ hρ0]
      simpa [gapPrecedes, h₁, h₂] using
        rescaledGapRight_le_rescaledGapLeft_iff_gapPrecedes hρ0 hρ2
          ⟨k₁.1 - 2 ^ n₁, by omega⟩ ⟨k₂.1 - 2 ^ n₂, by omega⟩

/-- The relative ordering between removed open intervals is invariant across all contraction
ratios `ρ₁, ρ₂ ∈ (0, 1 / 2)`. -/
theorem rescaledGapRight_le_rescaledGapLeft_iff_of_lt_half
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁2 : ρ₁ < 1 / 2)
    (hρ₂0 : 0 < ρ₂) (hρ₂2 : ρ₂ < 1 / 2)
    (n₁ : ℕ) (k₁ : Fin (2 ^ n₁)) (n₂ : ℕ) (k₂ : Fin (2 ^ n₂)) :
    rescaledGapRight ρ₁ n₁ k₁ ≤ rescaledGapLeft ρ₁ n₂ k₂ ↔
      rescaledGapRight ρ₂ n₁ k₁ ≤ rescaledGapLeft ρ₂ n₂ k₂ :=
  (rescaledGapRight_le_rescaledGapLeft_iff_gapPrecedes hρ₁0 hρ₁2 k₁ k₂).trans
    (rescaledGapRight_le_rescaledGapLeft_iff_gapPrecedes hρ₂0 hρ₂2 k₁ k₂).symm

private lemma gapPrecedes_or_gapPrecedes_of_ne :
    ∀ {n₁ k₁ n₂ k₂ : ℕ}, k₁ < 2 ^ n₁ → k₂ < 2 ^ n₂ →
      (⟨n₁, k₁⟩ : Σ _ : ℕ, ℕ) ≠ ⟨n₂, k₂⟩ →
        gapPrecedes n₁ k₁ n₂ k₂ ∨ gapPrecedes n₂ k₂ n₁ k₁
  | 0, k₁, 0, k₂, hk₁, hk₂, hne => by
    exfalso
    apply hne
    have h1 : k₁ = 0 := by simpa using hk₁
    have h2 : k₂ = 0 := by simpa using hk₂
    rw [h1, h2]
  | 0, _, n₂ + 1, k₂, _, _, _ => by
    by_cases h₂ : k₂ < 2 ^ n₂
    · exact Or.inr (by simp [gapPrecedes, h₂])
    · exact Or.inl (by simp [gapPrecedes, not_lt.mp h₂])
  | n₁ + 1, k₁, 0, _, _, _, _ => by
    by_cases h₁ : k₁ < 2 ^ n₁
    · exact Or.inl (by simp [gapPrecedes, h₁])
    · exact Or.inr (by simp [gapPrecedes, not_lt.mp h₁])
  | n₁ + 1, k₁, n₂ + 1, k₂, hk₁, hk₂, hne => by
    by_cases h₁ : k₁ < 2 ^ n₁ <;> by_cases h₂ : k₂ < 2 ^ n₂
    · have hne' : (⟨n₁, k₁⟩ : Σ _ : ℕ, ℕ) ≠ ⟨n₂, k₂⟩ := by
        intro heq
        apply hne
        have hn : n₁ = n₂ := congrArg Sigma.fst heq
        subst hn
        have hk : k₁ = k₂ := by simpa using heq
        rw [hk]
      simpa [gapPrecedes, h₁, h₂] using gapPrecedes_or_gapPrecedes_of_ne h₁ h₂ hne'
    · exact Or.inl (by simp [gapPrecedes, h₁, h₂])
    · exact Or.inr (by simp [gapPrecedes, h₁, h₂])
    · have hlt₁ : k₁ - 2 ^ n₁ < 2 ^ n₁ := by rw [pow_succ'] at hk₁; omega
      have hlt₂ : k₂ - 2 ^ n₂ < 2 ^ n₂ := by rw [pow_succ'] at hk₂; omega
      have hne' : (⟨n₁, k₁ - 2 ^ n₁⟩ : Σ _ : ℕ, ℕ) ≠ ⟨n₂, k₂ - 2 ^ n₂⟩ := by
        intro heq
        apply hne
        have hn : n₁ = n₂ := congrArg Sigma.fst heq
        subst hn
        have hk : k₁ - 2 ^ n₁ = k₂ - 2 ^ n₁ := by simpa using heq
        have hk' : k₁ = k₂ := by omega
        rw [hk']
      simpa [gapPrecedes, h₁, h₂] using gapPrecedes_or_gapPrecedes_of_ne hlt₁ hlt₂ hne'

/-- Distinct indices `(n₁, k₁) ≠ (n₂, k₂)` yield disjoint removed open intervals `J_{n₁}^{k₁}(ρ)`
and `J_{n₂}^{k₂}(ρ)` whenever `0 < ρ < 1 / 2`. -/
theorem disjoint_rescaledGap_of_ne {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2)
    {n₁ n₂ : ℕ} {k₁ : Fin (2 ^ n₁)} {k₂ : Fin (2 ^ n₂)}
    (h : (⟨n₁, k₁⟩ : Σ n : ℕ, Fin (2 ^ n)) ≠ ⟨n₂, k₂⟩) :
    Disjoint (rescaledGap ρ n₁ k₁) (rescaledGap ρ n₂ k₂) := by
  have hne : (⟨n₁, k₁.1⟩ : Σ _ : ℕ, ℕ) ≠ ⟨n₂, k₂.1⟩ := by
    intro heq
    apply h
    have hn : n₁ = n₂ := congrArg Sigma.fst heq
    subst hn
    have hk : k₁ = k₂ := Fin.ext (by simpa using heq)
    rw [hk]
  rcases gapPrecedes_or_gapPrecedes_of_ne k₁.2 k₂.2 hne with h12 | h21
  · rw [← rescaledGapRight_le_rescaledGapLeft_iff_gapPrecedes hρ0 hρ2 k₁ k₂] at h12
    exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  · rw [← rescaledGapRight_le_rescaledGapLeft_iff_gapPrecedes hρ0 hρ2 k₂ k₁] at h21
    exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]

/-- The family of all removed open intervals `J_n^k(ρ)` is pairwise disjoint. -/
theorem pairwise_disjoint_rescaledGap {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    Pairwise (Function.onFun Disjoint fun p : Σ n : ℕ, Fin (2 ^ n) ↦ rescaledGap ρ p.1 p.2) :=
  fun _ _ h ↦ disjoint_rescaledGap_of_ne hρ0 hρ2 h

/-- Within each level `n`, the `2 ^ n` removed open intervals `J_n^k(ρ)` are pairwise disjoint. -/
theorem pairwise_disjoint_rescaledGap_level {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (rescaledGap ρ n)) := by
  intro k₁ k₂ hk
  refine disjoint_rescaledGap_of_ne hρ0 hρ2 ?_
  intro heq
  apply hk
  simpa using heq

/-- Distinct levels `m ≠ n` have disjoint gap unions `J_m(ρ)` and `J_n(ρ)`. -/
theorem pairwise_disjoint_rescaledGapLevel {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    Pairwise (Function.onFun Disjoint (rescaledGapLevel ρ)) := by
  intro m n hmn
  simp only [Function.onFun, rescaledGapLevel_def, Set.disjoint_iUnion_left,
    Set.disjoint_iUnion_right]
  intro k₁ k₂
  refine disjoint_rescaledGap_of_ne hρ0 hρ2 ?_
  intro heq
  exact hmn (congrArg Sigma.fst heq)

/-! ### Lebesgue measures of gaps and rescaled Cantor sets -/

/-- Lebesgue measure of the `n`-th level union `J_n(ρ)` equals
`ENNReal.ofReal (2 ^ n * ρ ^ (n + 1))`. -/
theorem volume_rescaledGapLevel {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) (n : ℕ) :
    volume (rescaledGapLevel ρ n) = ENNReal.ofReal ((2 : ℝ) ^ n * ρ ^ (n + 1)) := by
  rw [rescaledGapLevel_def,
    measure_iUnion (pairwise_disjoint_rescaledGap_level hρ0 hρ2 n)
      (measurableSet_rescaledGap ρ n)]
  simp only [volume_rescaledGap, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_cast

/-- Lebesgue measure of the total removed gap union `J(ρ)` equals
`ENNReal.ofReal (cantorSpan ρ)`. -/
theorem volume_rescaledGapUnion {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    volume (rescaledGapUnion ρ) = ENNReal.ofReal (cantorSpan ρ) := by
  rw [rescaledGapUnion_def,
    measure_iUnion (pairwise_disjoint_rescaledGapLevel hρ0 hρ2)
      (measurableSet_rescaledGapLevel ρ)]
  simp_rw [volume_rescaledGapLevel hρ0 hρ2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (summable_cantorSpan hρ0.le hρ2),
    tsum_cantorSpan hρ0.le hρ2]

/-- Every `ρ`-rescaled Cantor set `A_ρ` (`0 < ρ < 1 / 2`) has Lebesgue measure zero. -/
theorem volume_rescaledCantorSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    volume (rescaledCantorSet ρ) = 0 := by
  rw [rescaledCantorSet_def,
    measure_sdiff (rescaledGapUnion_subset_Icc hρ0.le hρ2)
      (measurableSet_rescaledGapUnion ρ).nullMeasurableSet
      (by rw [volume_rescaledGapUnion hρ0 hρ2]; exact ENNReal.ofReal_ne_top),
    Real.volume_Icc, sub_zero, volume_rescaledGapUnion hρ0 hρ2, tsub_self]

/-- Lebesgue measure of the `n`-th removed gap level for `ρ = (3 ^ (2 / 3))⁻¹`. -/
theorem volume_rescaledGapLevel_three_rpow_neg_two_thirds (n : ℕ) :
    volume (rescaledGapLevel ((3 : ℝ) ^ (2 / 3 : ℝ))⁻¹ n) =
      ENNReal.ofReal ((2 : ℝ) ^ n * (((3 : ℝ) ^ (2 / 3 : ℝ))⁻¹) ^ (n + 1)) :=
  volume_rescaledGapLevel (by positivity)
    (by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) two_lt_three_rpow_two_thirds) n

/-- Lebesgue measure of the total removed gap union for `ρ = (3 ^ (2 / 3))⁻¹` equals
`ENNReal.ofReal (1 / (3 ^ (2 / 3) - 2))`. -/
theorem volume_rescaledGapUnion_three_rpow_neg_two_thirds :
    volume (rescaledGapUnion ((3 : ℝ) ^ (2 / 3 : ℝ))⁻¹) =
      ENNReal.ofReal (1 / ((3 : ℝ) ^ (2 / 3 : ℝ) - 2)) := by
  rw [volume_rescaledGapUnion (by positivity)
    (by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) two_lt_three_rpow_two_thirds),
    cantorSpan_three_rpow_neg_two_thirds]

/-- The rescaled Cantor set for `ρ = (3 ^ (2 / 3))⁻¹` has Lebesgue measure zero. -/
theorem volume_rescaledCantorSet_three_rpow_neg_two_thirds :
    volume (rescaledCantorSet ((3 : ℝ) ^ (2 / 3 : ℝ))⁻¹) = 0 :=
  volume_rescaledCantorSet (by positivity)
    (by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) two_lt_three_rpow_two_thirds)

/-- Lebesgue measure of the total removed gap union for the Remark parameter
`ρ = (3 ^ (1 / (1 + α)))⁻¹` (`-1 < α < log (3 / 2) / log 2`). -/
theorem volume_rescaledGapUnion_inv_three_rpow_one_add {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    volume (rescaledGapUnion ((3 : ℝ) ^ (1 / (1 + α)))⁻¹) =
      ENNReal.ofReal (1 / ((3 : ℝ) ^ (1 / (1 + α)) - 2)) := by
  rw [volume_rescaledGapUnion (by positivity) (inv_three_rpow_one_add_lt_half hα0 hα1),
    cantorSpan_inv_three_rpow_one_add hα0 hα1]

/-- The rescaled Cantor set for the Remark parameter `ρ = (3 ^ (1 / (1 + α)))⁻¹`
(`-1 < α < log (3 / 2) / log 2`) has Lebesgue measure zero. -/
theorem volume_rescaledCantorSet_inv_three_rpow_one_add {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    volume (rescaledCantorSet ((3 : ℝ) ^ (1 / (1 + α)))⁻¹) = 0 :=
  volume_rescaledCantorSet (by positivity) (inv_three_rpow_one_add_lt_half hα0 hα1)

/-! ### Topological, endpoint, and gap-sum properties -/

/-- `rescaledCantorSet ρ` is a subset of `[0, cantorSpan ρ]`. -/
theorem rescaledCantorSet_subset_Icc (ρ : ℝ) :
    rescaledCantorSet ρ ⊆ Set.Icc 0 (cantorSpan ρ) :=
  Set.sdiff_subset

/-- The left endpoint `0` belongs to `rescaledCantorSet ρ` for `0 < ρ < 1 / 2`. -/
theorem zero_mem_rescaledCantorSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    0 ∈ rescaledCantorSet ρ := by
  rw [mem_rescaledCantorSet_iff, mem_rescaledGapUnion_iff]
  refine ⟨le_rfl, (cantorSpan_pos hρ0 hρ2).le, ?_⟩
  rintro ⟨n, k, hmem⟩
  exact (rescaledGapLeft_pos hρ0 hρ2 n k).not_gt hmem.1

/-- The right endpoint `cantorSpan ρ` belongs to `rescaledCantorSet ρ` for `0 < ρ < 1 / 2`. -/
theorem cantorSpan_mem_rescaledCantorSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    cantorSpan ρ ∈ rescaledCantorSet ρ := by
  rw [mem_rescaledCantorSet_iff, mem_rescaledGapUnion_iff]
  refine ⟨(cantorSpan_pos hρ0 hρ2).le, le_rfl, ?_⟩
  rintro ⟨n, k, hmem⟩
  exact (rescaledGapRight_lt_cantorSpan hρ0 hρ2 n k).not_gt hmem.2

/-- Every left gap endpoint `rescaledGapLeft ρ n k` belongs to `rescaledCantorSet ρ`. -/
theorem rescaledGapLeft_mem_rescaledCantorSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : rescaledGapLeft ρ n k ∈ rescaledCantorSet ρ := by
  rw [mem_rescaledCantorSet_iff, mem_rescaledGapUnion_iff]
  refine ⟨rescaledGapLeft_nonneg hρ0.le hρ2 n k,
    (rescaledGapLeft_lt_rescaledGapRight hρ0 n k).le.trans
      (rescaledGapRight_le_cantorSpan hρ0.le hρ2 n k), ?_⟩
  rintro ⟨m, j, hm1, hm2⟩
  have hne : (⟨n, k⟩ : Σ l : ℕ, Fin (2 ^ l)) ≠ ⟨m, j⟩ := by
    intro heq
    cases heq
    exact lt_irrefl _ hm1
  obtain ⟨z, hz1, hz2⟩ := exists_between
    (lt_min (rescaledGapLeft_lt_rescaledGapRight hρ0 n k) hm2)
  exact (disjoint_rescaledGap_of_ne hρ0 hρ2 hne).notMem_of_mem_left
    ⟨hz1, hz2.trans_le (min_le_left _ _)⟩
    ⟨hm1.trans hz1, hz2.trans_le (min_le_right _ _)⟩

/-- Every right gap endpoint `rescaledGapRight ρ n k` belongs to `rescaledCantorSet ρ`. -/
theorem rescaledGapRight_mem_rescaledCantorSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (n : ℕ) (k : Fin (2 ^ n)) : rescaledGapRight ρ n k ∈ rescaledCantorSet ρ := by
  rw [mem_rescaledCantorSet_iff, mem_rescaledGapUnion_iff]
  refine ⟨(rescaledGapLeft_nonneg hρ0.le hρ2 n k).trans
    (rescaledGapLeft_lt_rescaledGapRight hρ0 n k).le,
    rescaledGapRight_le_cantorSpan hρ0.le hρ2 n k, ?_⟩
  rintro ⟨m, j, hm1, hm2⟩
  have hne : (⟨n, k⟩ : Σ l : ℕ, Fin (2 ^ l)) ≠ ⟨m, j⟩ := by
    intro heq
    cases heq
    exact lt_irrefl _ hm2
  obtain ⟨z, hz1, hz2⟩ := exists_between
    (max_lt (rescaledGapLeft_lt_rescaledGapRight hρ0 n k) hm1)
  exact (disjoint_rescaledGap_of_ne hρ0 hρ2 hne).notMem_of_mem_left
    ⟨(le_max_left _ _).trans_lt hz1, hz2⟩
    ⟨(le_max_right _ _).trans_lt hz1, hz2.trans hm2⟩

/-- Every `rescaledCantorSet ρ` is closed in `ℝ`. -/
theorem isClosed_rescaledCantorSet (ρ : ℝ) : IsClosed (rescaledCantorSet ρ) :=
  isClosed_Icc.sdiff (isOpen_rescaledGapUnion ρ)

/-- Every `rescaledCantorSet ρ` is compact in `ℝ`. -/
theorem isCompact_rescaledCantorSet (ρ : ℝ) : IsCompact (rescaledCantorSet ρ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_rescaledCantorSet ρ) (rescaledCantorSet_subset_Icc ρ)

/-- Every `rescaledCantorSet ρ` is Borel measurable. -/
theorem measurableSet_rescaledCantorSet (ρ : ℝ) : MeasurableSet (rescaledCantorSet ρ) :=
  (isClosed_rescaledCantorSet ρ).measurableSet

/-- Every point `x ∈ A_ρ` equals the sum of the lengths `ρ ^ (n + 1)` of all removed open
intervals `J_n^k(ρ)` lying to its left (`rescaledGapRight ρ n k ≤ x`). -/
theorem hasSum_rescaledGap_length_of_mem_rescaledCantorSet
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) {x : ℝ}
    (hx : x ∈ rescaledCantorSet ρ) :
    HasSum (fun p : {p : Σ n : ℕ, Fin (2 ^ n) // rescaledGapRight ρ p.1 p.2 ≤ x} ↦
      ρ ^ (p.1.1 + 1)) x := by
  rw [mem_rescaledCantorSet_iff] at hx
  rcases hx with ⟨hx0, hxM, hxU⟩
  let S := {p : Σ n : ℕ, Fin (2 ^ n) // rescaledGapRight ρ p.1 p.2 ≤ x}
  let U : Set ℝ := ⋃ p : S, rescaledGap ρ p.1.1 p.1.2
  have hUsub : U ⊆ Set.Icc 0 x := by
    refine Set.iUnion_subset fun p y hy ↦ ?_
    exact ⟨(rescaledGapLeft_nonneg hρ0.le hρ2 p.1.1 p.1.2).trans hy.1.le,
      hy.2.le.trans p.2⟩
  have hdiff_sub : Set.Icc 0 x \ U ⊆ rescaledCantorSet ρ := by
    rintro y ⟨⟨hy0, hyx⟩, hyU⟩
    refine mem_rescaledCantorSet_iff.mpr ⟨hy0, hyx.trans hxM, ?_⟩
    rw [mem_rescaledGapUnion_iff]
    rintro ⟨n, k, hy1, hy2⟩
    have hnot : ¬ (rescaledGapLeft ρ n k < x ∧ x < rescaledGapRight ρ n k) := fun h ↦
      hxU (mem_rescaledGapUnion_iff.mpr ⟨n, k, h⟩)
    have hright : rescaledGapRight ρ n k ≤ x := by
      by_contra hlt
      rw [not_le] at hlt
      exact hnot ⟨hy1.trans_le hyx, hlt⟩
    exact hyU (Set.mem_iUnion.mpr ⟨⟨⟨n, k⟩, hright⟩, hy1, hy2⟩)
  have hdiff_vol : volume (Set.Icc 0 x \ U) = 0 :=
    measure_mono_null hdiff_sub (volume_rescaledCantorSet hρ0 hρ2)
  have hUmeas : MeasurableSet U :=
    MeasurableSet.iUnion fun p ↦ measurableSet_rescaledGap ρ p.1.1 p.1.2
  have hUfin : volume U ≠ ⊤ := ne_top_of_lt <|
    (measure_mono hUsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hUvol : volume U = ENNReal.ofReal x := by
    rw [measure_sdiff hUsub hUmeas.nullMeasurableSet hUfin, Real.volume_Icc, sub_zero,
      tsub_eq_zero_iff_le] at hdiff_vol
    exact le_antisymm ((measure_mono hUsub).trans (by rw [Real.volume_Icc, sub_zero])) hdiff_vol
  have hdisj : Pairwise (fun p q : S ↦
      Disjoint (rescaledGap ρ p.1.1 p.1.2) (rescaledGap ρ q.1.1 q.1.2)) :=
    fun p q hpq ↦ disjoint_rescaledGap_of_ne hρ0 hρ2 (fun h ↦ hpq (Subtype.ext h))
  have htsum_enn : ∑' p : S, ENNReal.ofReal (ρ ^ (p.1.1 + 1)) = ENNReal.ofReal x := by
    rw [← hUvol, measure_iUnion hdisj fun p ↦ measurableSet_rescaledGap ρ p.1.1 p.1.2]
    simp_rw [volume_rescaledGap]
  have hf_nn : ∀ p : S, 0 ≤ ρ ^ (p.1.1 + 1) := fun p ↦ pow_nonneg hρ0.le (p.1.1 + 1)
  have hnn : Summable (fun p : S ↦ (ρ ^ (p.1.1 + 1)).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (htsum_enn ▸ ENNReal.ofReal_ne_top)
  have hsum : Summable (fun p : S ↦ ρ ^ (p.1.1 + 1)) := by
    simpa [Real.coe_toNNReal _ (hf_nn _)] using NNReal.summable_coe.mpr hnn
  have heq : ∑' p : S, ρ ^ (p.1.1 + 1) = x :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nn) hx0).mp
      ((ENNReal.ofReal_tsum_of_nonneg hf_nn hsum).trans htsum_enn)
  have hhas := hsum.hasSum
  rw [heq] at hhas
  exact hhas

/-! ### Specialization to the ternary Cantor set -/

/-- Explicit base-3 expansion formula for `rescaledWordVal (1 / 3) n k`. -/
theorem rescaledWordVal_one_third (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledWordVal (1 / 3) n k = ∑ i ∈ Finset.range n,
      if Nat.testBit k.1 (n - 1 - i) then 2 / (3 : ℝ) ^ (i + 1) else 0 := by
  rw [rescaledWordVal_def, cantorSpan_one_third, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [one_div, inv_pow, div_eq_mul_inv, pow_succ, mul_inv]
    ring
  · rfl

/-- Left endpoint of `J_n^k(1 / 3)` in standard base-3 Cantor form. -/
theorem rescaledGapLeft_one_third (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapLeft (1 / 3) n k =
      (∑ i ∈ Finset.range n,
        if Nat.testBit k.1 (n - 1 - i) then 2 / (3 : ℝ) ^ (i + 1) else 0) +
      1 / (3 : ℝ) ^ (n + 1) := by
  rw [rescaledGapLeft_def, rescaledWordVal_one_third, cantorSpan_one_third, one_mul]
  simp only [one_div, inv_pow]

/-- Right endpoint of `J_n^k(1 / 3)` in standard base-3 Cantor form. -/
theorem rescaledGapRight_one_third (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapRight (1 / 3) n k =
      (∑ i ∈ Finset.range n,
        if Nat.testBit k.1 (n - 1 - i) then 2 / (3 : ℝ) ^ (i + 1) else 0) +
      2 / (3 : ℝ) ^ (n + 1) := by
  rw [rescaledGapRight_def, rescaledGapLeft_one_third]
  simp only [one_div, inv_pow]
  ring

/-- The `k`-th removed open interval `J_n^k(1 / 3)` at level `n` matches the ternary Cantor
middle-third interval formula. -/
theorem rescaledGap_one_third (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGap (1 / 3) n k =
      Set.Ioo
        ((∑ i ∈ Finset.range n,
          if Nat.testBit k.1 (n - 1 - i) then 2 / (3 : ℝ) ^ (i + 1) else 0) +
          1 / (3 : ℝ) ^ (n + 1))
        ((∑ i ∈ Finset.range n,
          if Nat.testBit k.1 (n - 1 - i) then 2 / (3 : ℝ) ^ (i + 1) else 0) +
          2 / (3 : ℝ) ^ (n + 1)) := by
  rw [rescaledGap_def, rescaledGapLeft_one_third, rescaledGapRight_one_third]

private lemma rescaledGap_succ_left_eq_image {ρ : ℝ} (hρ0 : 0 < ρ) {n : ℕ}
    (k : Fin (2 ^ (n + 1))) (hk : k.1 < 2 ^ n) :
    rescaledGap ρ (n + 1) k = (ρ * ·) '' rescaledGap ρ n ⟨k.1, hk⟩ := by
  ext x
  simp only [mem_rescaledGap_iff, Set.mem_image,
    rescaledGapLeft_succ_left ρ k hk, rescaledGapRight_succ_left ρ k hk]
  refine ⟨fun ⟨hx1, hx2⟩ ↦
    ⟨x / ρ, ⟨(lt_div_iff₀' hρ0).mpr hx1, (div_lt_iff₀' hρ0).mpr hx2⟩,
      mul_div_cancel₀ x hρ0.ne'⟩, ?_⟩
  rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
  exact ⟨mul_lt_mul_of_pos_left hy1 hρ0, mul_lt_mul_of_pos_left hy2 hρ0⟩

private lemma rescaledGap_succ_right_eq_image {ρ : ℝ} (hρ0 : 0 < ρ) {n : ℕ}
    (k : Fin (2 ^ (n + 1))) (hk : ¬ k.1 < 2 ^ n) :
    rescaledGap ρ (n + 1) k =
      (fun x ↦ (1 - ρ) * cantorSpan ρ + ρ * x) '' rescaledGap ρ n ⟨k.1 - 2 ^ n, by omega⟩ := by
  ext x
  simp only [mem_rescaledGap_iff, Set.mem_image,
    rescaledGapLeft_succ_right ρ k hk, rescaledGapRight_succ_right ρ k hk]
  refine ⟨fun ⟨hx1, hx2⟩ ↦
    ⟨(x - (1 - ρ) * cantorSpan ρ) / ρ,
      ⟨(lt_div_iff₀' hρ0).mpr (by linarith), (div_lt_iff₀' hρ0).mpr (by linarith)⟩,
      by field_simp [hρ0.ne']; ring⟩, ?_⟩
  rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
  have h1 : ρ * y < ρ * rescaledGapRight ρ n ⟨k.1 - 2 ^ n, by omega⟩ :=
    mul_lt_mul_of_pos_left hy2 hρ0
  have h2 : ρ * rescaledGapLeft ρ n ⟨k.1 - 2 ^ n, by omega⟩ < ρ * y :=
    mul_lt_mul_of_pos_left hy1 hρ0
  exact ⟨by linarith, by linarith⟩

private lemma rescaledGapLevel_one_third_zero :
    rescaledGapLevel (1 / 3) 0 = Set.Ioo (1 / 3) (2 / 3) := by
  ext x
  simp only [rescaledGapLevel_def, Set.mem_iUnion, rescaledGap_one_third, Finset.range_zero,
    Finset.sum_empty, zero_add]
  have h0 : Fin (2 ^ 0) := ⟨0, by norm_num⟩
  refine ⟨fun ⟨_, hx⟩ ↦ by norm_num at hx ⊢; exact hx,
    fun hx ↦ ⟨h0, by norm_num at hx ⊢; exact hx⟩⟩

private lemma rescaledGapLevel_one_third_succ (n : ℕ) :
    rescaledGapLevel (1 / 3) (n + 1) =
      (· / 3) '' rescaledGapLevel (1 / 3) n ∪
        (fun x ↦ (2 + x) / 3) '' rescaledGapLevel (1 / 3) n := by
  ext x
  simp only [rescaledGapLevel_def, Set.mem_union, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hlt : k.1 < 2 ^ n
    · rw [rescaledGap_succ_left_eq_image (by norm_num) k hlt] at hk
      rcases hk with ⟨y, hy, rfl⟩
      exact Or.inl ⟨y, ⟨⟨k.1, hlt⟩, hy⟩, by ring⟩
    · rw [rescaledGap_succ_right_eq_image (by norm_num) k hlt] at hk
      rcases hk with ⟨y, hy, rfl⟩
      refine Or.inr ⟨y, ⟨⟨k.1 - 2 ^ n, by omega⟩, hy⟩, ?_⟩
      rw [cantorSpan_one_third]
      ring
  · rintro (⟨y, ⟨k', hy⟩, rfl⟩ | ⟨y, ⟨k', hy⟩, rfl⟩)
    · refine ⟨⟨k'.1, Nat.lt_trans k'.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))⟩,
        ?_⟩
      rw [rescaledGap_succ_left_eq_image (by norm_num) _ k'.2]
      exact ⟨y, hy, by ring⟩
    · have hge : ¬ 2 ^ n + k'.1 < 2 ^ n := by omega
      have hlt : 2 ^ n + k'.1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
      refine ⟨⟨2 ^ n + k'.1, hlt⟩, ?_⟩
      rw [rescaledGap_succ_right_eq_image (by norm_num) _ hge]
      have hk_eq : (⟨(2 ^ n + k'.1) - 2 ^ n, by omega⟩ : Fin (2 ^ n)) = k' :=
        Fin.ext (by simp)
      rw [hk_eq]
      refine ⟨y, hy, ?_⟩
      rw [cantorSpan_one_third]
      ring

private lemma sdiff_preCantorSet_succ (n : ℕ) :
    Set.Icc 0 1 \ preCantorSet (n + 1) =
      Set.Ioo (1 / 3) (2 / 3) ∪
        ((· / 3) '' (Set.Icc 0 1 \ preCantorSet n) ∪
          (fun x ↦ (2 + x) / 3) '' (Set.Icc 0 1 \ preCantorSet n)) := by
  have hsub : preCantorSet n ⊆ Set.Icc 0 1 := preCantorSet_subset_unitInterval
  ext x
  simp only [Set.mem_sdiff, Set.mem_Icc, preCantorSet_succ, Set.mem_union, Set.mem_image,
    Set.mem_Ioo, not_or, not_exists, not_and]
  by_cases hx0 : 0 ≤ x
  · by_cases hx1 : x ≤ 1
    · by_cases hx13 : x ≤ 1 / 3
      · constructor
        · rintro ⟨_, hL, _⟩
          refine Or.inr (Or.inl ⟨3 * x, ⟨⟨by linarith, by linarith⟩, fun hmem ↦
            hL (3 * x) hmem (by ring)⟩, by ring⟩)
        · rintro (⟨hgt, _⟩ | ⟨⟨y, ⟨⟨hy0, hy1⟩, hyS⟩, rfl⟩ | ⟨y, ⟨⟨hy0, hy1⟩, _⟩, rfl⟩⟩)
          · linarith
          · refine ⟨⟨hx0, hx1⟩, fun z hz hzx ↦ hyS ?_, fun z hz hzx ↦ ?_⟩
            · have hzy : z = y := by linarith
              rwa [← hzy]
            · linarith [(hsub hz).1]
          · linarith
      · push Not at hx13
        by_cases hx23 : x < 2 / 3
        · constructor
          · intro _
            exact Or.inl ⟨hx13, hx23⟩
          · intro _
            refine ⟨⟨hx0, hx1⟩, fun z hz hzx ↦ ?_, fun z hz hzx ↦ ?_⟩
            · linarith [(hsub hz).2]
            · linarith [(hsub hz).1]
        · push Not at hx23
          constructor
          · rintro ⟨_, _, hR⟩
            refine Or.inr (Or.inr ⟨3 * x - 2, ⟨⟨by linarith, by linarith⟩, fun hmem ↦
              hR (3 * x - 2) hmem (by ring)⟩, by ring⟩)
          · rintro (⟨_, hlt⟩ | ⟨⟨y, ⟨⟨hy0, hy1⟩, _⟩, rfl⟩ | ⟨y, ⟨⟨hy0, hy1⟩, hyS⟩, rfl⟩⟩)
            · linarith
            · linarith
            · refine ⟨⟨hx0, hx1⟩, fun z hz hzx ↦ ?_, fun z hz hzx ↦ hyS ?_⟩
              · linarith [(hsub hz).2]
              · have hzy : z = y := by linarith
                rwa [← hzy]
    · constructor
      · rintro ⟨⟨_, hx1'⟩, _⟩
        exact absurd hx1' hx1
      · rintro (⟨_, hlt⟩ | ⟨⟨y, ⟨⟨_, hy1⟩, _⟩, rfl⟩ | ⟨y, ⟨⟨_, hy1⟩, _⟩, rfl⟩⟩)
        · exact absurd (by linarith : x ≤ 1) hx1
        · exact absurd (by linarith : y / 3 ≤ 1) hx1
        · exact absurd (by linarith : (2 + y) / 3 ≤ 1) hx1
  · constructor
    · rintro ⟨⟨hx0', _⟩, _⟩
      exact absurd hx0' hx0
    · rintro (⟨hgt, _⟩ | ⟨⟨y, ⟨⟨hy0, _⟩, _⟩, rfl⟩ | ⟨y, ⟨⟨hy0, _⟩, _⟩, rfl⟩⟩)
      · exact absurd (by linarith : 0 ≤ x) hx0
      · exact absurd (by linarith : 0 ≤ y / 3) hx0
      · exact absurd (by linarith : 0 ≤ (2 + y) / 3) hx0

private lemma sdiff_preCantorSet_eq (n : ℕ) :
    Set.Icc 0 1 \ preCantorSet n = ⋃ m ∈ Finset.range n, rescaledGapLevel (1 / 3) m := by
  induction n with
  | zero =>
    simp [preCantorSet_zero]
  | succ n ih =>
    rw [sdiff_preCantorSet_succ, ih, ← rescaledGapLevel_one_third_zero]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, Finset.mem_range]
    constructor
    · rintro (hx0 | (⟨y, ⟨m, hm, hym⟩, rfl⟩ | ⟨y, ⟨m, hm, hym⟩, rfl⟩))
      · exact ⟨0, Nat.zero_lt_succ n, hx0⟩
      · exact ⟨m + 1, Nat.succ_lt_succ hm,
          by rw [rescaledGapLevel_one_third_succ]; exact Or.inl ⟨y, hym, rfl⟩⟩
      · exact ⟨m + 1, Nat.succ_lt_succ hm,
          by rw [rescaledGapLevel_one_third_succ]; exact Or.inr ⟨y, hym, rfl⟩⟩
    · rintro ⟨m, hm, hmx⟩
      cases m with
      | zero => exact Or.inl hmx
      | succ m =>
        rw [rescaledGapLevel_one_third_succ] at hmx
        rcases hmx with ⟨y, hym, rfl⟩ | ⟨y, hym, rfl⟩
        · exact Or.inr (Or.inl ⟨y, ⟨m, Nat.lt_of_succ_lt_succ hm, hym⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨y, ⟨m, Nat.lt_of_succ_lt_succ hm, hym⟩, rfl⟩)

/-- At `ρ = 1 / 3`, `rescaledCantorSet (1 / 3)` coincides with Mathlib's `cantorSet`. -/
theorem rescaledCantorSet_one_third : rescaledCantorSet (1 / 3) = cantorSet := by
  have hunion : Set.Icc 0 1 \ cantorSet = rescaledGapUnion (1 / 3) := by
    rw [cantorSet, Set.sdiff_iInter]
    simp_rw [sdiff_preCantorSet_eq]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, rescaledGapUnion_def]
    exact ⟨fun ⟨n, m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, m, Nat.lt_succ_self m, hm⟩⟩
  rw [rescaledCantorSet_def, cantorSpan_one_third, ← hunion,
    Set.sdiff_sdiff_cancel_left cantorSet_subset_unitInterval]

end Papers.arxiv_2202_08000

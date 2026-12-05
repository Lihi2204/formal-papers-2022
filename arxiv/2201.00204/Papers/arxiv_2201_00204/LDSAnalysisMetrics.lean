module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00204.LDSAnalysis
public import Papers.arxiv_2201_00204.LDSConstruction

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-1 Algebraic LDS Metrics: TSC, Welch Bound, Asymptotics, Distances, and Specializations

This module completes the formalization of Section V.B ("Analysis", lines 852–873) and its
end-to-end specialization to the Singer + Arasu constructions (Theorems IV.1–IV.3 and Section V.A)
from Millar, Kulhandjian, A. Alaca, S. Alaca, D'Amours, and Yanikomeroglu, *Low-Density Spreading
Design Based on an Algebraic Scheme for NOMA Systems* (`arXiv:2201.00204v1`):

1. **Total Squared Correlation (TSC) Exact Formulas, Welch Bound, and Quadratic Scaling**
   (Section V.B, lines 852–865):
   - Closed-form formulas for both the paper's unordered-pair TSC
     $(q^2 + q + 2) + \frac{(q^2 + q + 1)(q^2 + q)}{2(q + 1)^2} + \frac{1}{q + 1}$ and the
     ordered double-sum TSC
     $(q^2 + q + 2) + \frac{(q^2 + q + 1)(q^2 + q)}{(q + 1)^2} + \frac{2}{q + 1}$ for every
     valid Stage-1 signing `IsStageOneSignedMatrix B Q M` (and the canonical signing
     `stageOneLDSMatrix q B Q`).
   - Welch lower bound $(q^2 + q + 2)^2 / (q^2 + q + 1)$, exact asymptotic expansions, and
     explicit $\Theta(q^2)$ two-sided quadratic bounds.

2. **Exact Asymptotic Limits (`Filter.Tendsto`)** (Section V.B, lines 853, 863–864, 873):
   - `tendsto_minColEuclideanDist_stageOne`: $\sqrt{2q / (q + 1)} \to \sqrt{2}$ as $q \to \infty$.
   - `tendsto_unorderedTotalSquaredCorr_div_welch`: $\mathsf{TSC}_{\mathrm{unord}} / \mathsf{Welch}
     \to 3/2$ as $q \to \infty$.
   - `tendsto_totalSquaredCorr_div_welch`: $\mathsf{TSC}_{\mathrm{ord}} / \mathsf{Welch} \to 2$
     as $q \to \infty$.

3. **Pairwise Support Hamming and Euclidean Distance Classification and Exact $d_{\min}$**
   (Section V.B, lines 867–873):
   - Support Hamming distances in $\{2(q + 1), 2q, 2(q - 1)\}$, Euclidean distances in
     $\{\sqrt{2}, \sqrt{2q / (q + 1)}, \sqrt{(2q + 4) / (q + 1)}\}$, two-sided bounds, and exact
     minimum pairwise column Euclidean distance $d_{\min}(\mathbf{C}) = \sqrt{2q / (q + 1)}$.

4. **Formal Witnesses for Minor Section V.B Statement Discrepancies**:
   - `sum_self_sq_colCrossCorr_stageOneLDSMatrixOfSigned_ne_rows` (diagonal self-correlation sum
     equals $q^2 + q + 2 \ne q^2 + q + 1$, line 854 vs. line 863).
   - `unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_ne_totalSquaredCorr` (unordered vs.
     ordered TSC differ strictly, line 853 vs. line 863).
   - `minColEuclideanDist_stageOneLDSMatrixOfSigned_lt_sqrt_two` (exact minimum pairwise column
     Euclidean distance satisfies $d_{\min} = \sqrt{2q / (q + 1)} < \sqrt{2}$, line 873).

5. **Concrete $7 \times 8$ Matrix Bridge and End-to-End Singer + Arasu Specializations**:
   - `lds7x8SignedMatrixOption` and `isStageOneSignedMatrix_lds7x8SignedMatrixOption` bridging
     `lds7x8SignedMatrix` (Section V.A, lines 803–809) to `IsStageOneSignedMatrix` and
     `fanoStageOneLDSMatrix`.
   - `singerArasuStageOneSignedMatrix`, `singerArasuStageOneLDSMatrix`, and
     `singerArasuStageOneLDSMatrix_properties`, together with concrete $q = 2$ (Fano) and $q = 3$
     ($\mathbf{I}_{13}$) instantiations `fanoStageOneLDSMatrix_metrics` and
     `i13StageOneLDSMatrix_metrics`.
-/

@[expose] public section

namespace Papers.arxiv_2201_00204

open scoped BigOperators Matrix Finset

/-! ### Section V.B: Total Squared Correlation (TSC), Welch Bound, and Asymptotic Bounds -/

/-- **Quadric-Line Contribution to Total Squared Correlation** (Section V.B, lines 860–861): for
any valid Stage-1 signing `hM`, the sum of squared cross-correlations of $\mathbf{g}_Q$ with the
line columns equals $(q + 1) \cdot 1 / (q + 1)^2 = 1 / (q + 1)$. -/
theorem sum_sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_none {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    (∑ j : ZMod n, (colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none) ^ 2) =
      1 / (q + 1 : ℝ) := by
  have hpt : ∀ j : ZMod n,
      (colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none) ^ 2 =
        if lineQuadricInterSize B Q j = 1 then 1 / (q + 1 : ℝ) ^ 2 else 0 := fun j ↦ by
    have hle : lineQuadricInterSize B Q j ≤ 2 := hQ.2.2 j
    have h01 := hQ.entries_zero_or_one
    rcases (by omega : lineQuadricInterSize B Q j = 0 ∨ lineQuadricInterSize B Q j = 1 ∨
        lineQuadricInterSize B Q j = 2) with h0 | h1 | h2
    · simp [h0, colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero q hM h01 h0]
    · simp [h1, colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_one q hM h01 h1]
    · simp [h2, colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_two q hM h01 h2]
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hmult : #(Finset.univ.filter (fun j : ZMod n ↦ lineQuadricInterSize B Q j = 1)) = q + 1 :=
    lineQuadricMultiplicity_one hQ
  rw [hmult]
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hq1]

/-- **Quadric-Line Contribution to Total Squared Correlation** (Section V.B, lines 860–861). -/
theorem sum_sq_colCrossCorr_stageOneLDSMatrix_some_none {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    (∑ j : ZMod n, (colCrossCorr (stageOneLDSMatrix q B Q) (some j) none) ^ 2) =
      1 / (q + 1 : ℝ) :=
  sum_sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_none hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Ordered Line-Line Off-Diagonal Contribution to Total Squared Correlation** (Section V.B,
lines 854–857): for any valid Stage-1 signing `hM`, the ordered off-diagonal line-line sum equals
$(q^2 + q + 1)(q^2 + q) / (q + 1)^2$. -/
theorem sum_offDiag_sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    (∑ j₁ : ZMod n, ∑ j₂ ∈ Finset.univ.erase j₁,
      (colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂)) ^ 2) =
      ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 := by
  have hinner : ∀ j₁ : ZMod n,
      (∑ j₂ ∈ Finset.univ.erase j₁,
        (colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂)) ^ 2) =
        (q ^ 2 + q : ℝ) / (q + 1 : ℝ) ^ 2 := fun j₁ ↦ by
    have hcongr :
        (∑ j₂ ∈ Finset.univ.erase j₁,
          (colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂)) ^ 2) =
        ∑ _j₂ ∈ Finset.univ.erase j₁, (1 / (q + 1 : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun j₂ hj₂ ↦
        sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_some hQ hM
          (Finset.ne_of_mem_erase hj₂).symm
    have hcard : #(Finset.univ.erase j₁) = q ^ 2 + q := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, ZMod.card, hQ.size_eq]
      omega
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]
    push_cast
    rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, hQ.size_eq, nsmul_eq_mul]
  push_cast
  ring

/-- **Ordered Line-Line Off-Diagonal Contribution to Total Squared Correlation** (Section V.B,
lines 854–857). -/
theorem sum_offDiag_sq_colCrossCorr_stageOneLDSMatrix_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    (∑ j₁ : ZMod n, ∑ j₂ ∈ Finset.univ.erase j₁,
      (colCrossCorr (stageOneLDSMatrix q B Q) (some j₁) (some j₂)) ^ 2) =
      ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 :=
  sum_offDiag_sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_some hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Ordered Total Squared Correlation of the Stage-1 LDS Matrix** (Section V.B, lines 853–863):
for any valid Stage-1 signing `hM`, the ordered double-sum TSC equals
$(q^2 + q + 2) + \frac{(q^2 + q + 1)(q^2 + q)}{(q + 1)^2} + \frac{2}{q + 1}$. -/
theorem totalSquaredCorr_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    totalSquaredCorr (stageOneLDSMatrixOfSigned q M) =
      (q ^ 2 + q + 2 : ℝ) +
        ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 +
        2 / (q + 1 : ℝ) := by
  set C := stageOneLDSMatrixOfSigned q M
  have hnorm : IsColumnNormalized C := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  rw [totalSquaredCorr_def, Fintype.sum_option, Fintype.sum_option]
  have hnone_none : (colCrossCorr C none none) ^ 2 = 1 := by
    rw [hnorm.colCrossCorr_self_eq_one, one_pow]
  have hnone_some : (∑ j : ZMod n, (colCrossCorr C none (some j)) ^ 2) = 1 / (q + 1 : ℝ) := by
    simp_rw [colCrossCorr_comm C none]
    exact sum_sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_none hQ hM
  have hsome_all :
      (∑ j₁ : ZMod n, ∑ l : Option (ZMod n), (colCrossCorr C (some j₁) l) ^ 2) =
        1 / (q + 1 : ℝ) + (q ^ 2 + q + 1 : ℝ) +
          ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 := by
    simp_rw [Fintype.sum_option]
    rw [Finset.sum_add_distrib, sum_sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_none hQ hM]
    have hsplit : ∀ j₁ : ZMod n,
        (∑ j₂ : ZMod n, (colCrossCorr C (some j₁) (some j₂)) ^ 2) =
          1 + ∑ j₂ ∈ Finset.univ.erase j₁, (colCrossCorr C (some j₁) (some j₂)) ^ 2 := fun j₁ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
        hnorm.colCrossCorr_self_eq_one, one_pow]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib,
      sum_offDiag_sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_some hQ hM,
      Finset.sum_const, Finset.card_univ, ZMod.card, hQ.size_eq, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [hnone_none, hnone_some, hsome_all]
  ring

/-- **Ordered Total Squared Correlation of the Stage-1 LDS Matrix** (Section V.B, lines 853–863). -/
theorem totalSquaredCorr_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    totalSquaredCorr (stageOneLDSMatrix q B Q) =
      (q ^ 2 + q + 2 : ℝ) +
        ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 +
        2 / (q + 1 : ℝ) :=
  totalSquaredCorr_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Paper's Displayed Unordered-Pair Total Squared Correlation Formula** (Section V.B, line 863):
for any valid Stage-1 signing `hM`,
$\mathsf{TSC} = (q^2 + q + 2) + \frac{(q^2 + q + 1)(q^2 + q)}{2(q + 1)^2} + \frac{1}{q + 1}$. -/
theorem unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) =
      (q ^ 2 + q + 2 : ℝ) +
        ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (2 * (q + 1 : ℝ) ^ 2) +
        1 / (q + 1 : ℝ) := by
  have hnorm := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  have hrel := hnorm.totalSquaredCorr_eq_two_mul_unorderedTotalSquaredCorr_sub_card
  rw [card_cols_stageOneLDSMatrix hQ, totalSquaredCorr_stageOneLDSMatrixOfSigned hQ hM] at hrel
  push_cast at hrel
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  have hdiv :
      ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 =
        2 * (((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (2 * (q + 1 : ℝ) ^ 2)) := by
    field_simp [hq1]
  have htwo : (2 : ℝ) / (q + 1 : ℝ) = 2 * (1 / (q + 1 : ℝ)) := by ring
  linarith

/-- **Paper's Displayed Unordered-Pair Total Squared Correlation Formula**
(Section V.B, line 863). -/
theorem unorderedTotalSquaredCorr_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q) =
      (q ^ 2 + q + 2 : ℝ) +
        ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (2 * (q + 1 : ℝ) ^ 2) +
        1 / (q + 1 : ℝ) :=
  unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Welch Lower Bound on the Stage-1 LDS Matrix TSC** (Section V.B, line 853): for any valid
Stage-1 signing `hM`, $\mathsf{TSC} \ge K^2 / L = (q^2 + q + 2)^2 / (q^2 + q + 1)$. -/
theorem welch_bound_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤
      totalSquaredCorr (stageOneLDSMatrixOfSigned q M) := by
  have hw := welch_bound_totalSquaredCorr (isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM)
  rw [card_cols_stageOneLDSMatrix hQ, card_rows_stageOneLDSMatrix hQ] at hw
  simpa using hw

/-- **Welch Lower Bound on the Stage-1 LDS Matrix TSC** (Section V.B, line 853):
$\mathsf{TSC} \ge \frac{K^2}{L} = \frac{(q^2 + q + 2)^2}{q^2 + q + 1}$. -/
theorem welch_bound_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤
      totalSquaredCorr (stageOneLDSMatrix q B Q) :=
  welch_bound_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- Exact asymptotic expansion of the Stage-1 Welch bound:
$\frac{(q^2 + q + 2)^2}{q^2 + q + 1} = q^2 + q + 3 + \frac{1}{q^2 + q + 1}$
(Section V.B, line 853). -/
theorem welch_bound_stageOne_asymptotic_eq (q : ℕ) :
    (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) =
      (q : ℝ) ^ 2 + (q : ℝ) + 3 + 1 / (q ^ 2 + q + 1 : ℝ) := by
  have hden : (q ^ 2 + q + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Exact asymptotic expansion of `unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M)`:
$\mathsf{TSC}_{\mathrm{unord}} = \frac{3}{2} q^2 + q + \frac{5}{2} + \frac{1}{2(q + 1)}$
(Section V.B, lines 863–864). -/
theorem unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) =
      (3 / 2 : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) + 5 / 2 + 1 / (2 * (q + 1 : ℝ)) := by
  rw [unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned hQ hM]
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hq1]
  ring

/-- Exact asymptotic expansion of `unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q)`:
$\mathsf{TSC}_{\mathrm{unord}} = \frac{3}{2} q^2 + q + \frac{5}{2} + \frac{1}{2(q + 1)}$
(Section V.B, lines 863–864). -/
theorem unorderedTotalSquaredCorr_stageOneLDSMatrix_asymptotic_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q) =
      (3 / 2 : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) + 5 / 2 + 1 / (2 * (q + 1 : ℝ)) :=
  unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- Exact asymptotic expansion of `totalSquaredCorr (stageOneLDSMatrixOfSigned q M)`:
$\mathsf{TSC}_{\mathrm{ord}} = 2 q^2 + q + 3 + \frac{1}{q + 1}$ (Section V.B, lines 853, 864). -/
theorem totalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    totalSquaredCorr (stageOneLDSMatrixOfSigned q M) =
      2 * (q : ℝ) ^ 2 + (q : ℝ) + 3 + 1 / (q + 1 : ℝ) := by
  rw [totalSquaredCorr_stageOneLDSMatrixOfSigned hQ hM]
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hq1]
  ring

/-- Exact asymptotic expansion of `totalSquaredCorr (stageOneLDSMatrix q B Q)`:
$\mathsf{TSC}_{\mathrm{ord}} = 2 q^2 + q + 3 + \frac{1}{q + 1}$ (Section V.B, lines 853, 864). -/
theorem totalSquaredCorr_stageOneLDSMatrix_asymptotic_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    totalSquaredCorr (stageOneLDSMatrix q B Q) =
      2 * (q : ℝ) ^ 2 + (q : ℝ) + 3 + 1 / (q + 1 : ℝ) :=
  totalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- For all $q \ge 2$ and any valid Stage-1 signing `hM`, the unordered-pair TSC formula on
line 863 also exceeds the Welch bound $(q^2 + q + 2)^2 / (q^2 + q + 1)$. -/
theorem welch_bound_le_unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) (hq : 2 ≤ q) :
    (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤
      unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) := by
  rw [welch_bound_stageOne_asymptotic_eq,
    unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq hQ hM]
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : (3 : ℝ) ≤ (q ^ 2 + q + 1 : ℝ) := by nlinarith
  have h1 : 1 / (q ^ 2 + q + 1 : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have h2 : (0 : ℝ) ≤ 1 / (2 * (q + 1 : ℝ)) := by positivity
  nlinarith

/-- For all $q \ge 2$, the unordered-pair TSC formula on line 863 also exceeds the Welch bound
$(q^2 + q + 2)^2 / (q^2 + q + 1)$. -/
theorem welch_bound_le_unorderedTotalSquaredCorr_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (hq : 2 ≤ q) :
    (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤
      unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q) :=
  welch_bound_le_unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hq

/-- Explicit $\Theta(q^2)$ two-sided quadratic bounds on the Stage-1 Welch bound,
`unorderedTotalSquaredCorr`, and `totalSquaredCorr` for any valid Stage-1 signing `hM` and
all $q \ge 1$ (Section V.B, lines 853, 863–864). -/
theorem stageOneLDSMatrixOfSigned_tsc_quadratic_bounds {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) (hq : 1 ≤ q) :
    ((q : ℝ) ^ 2 ≤ (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ∧
      (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤ 6 * (q : ℝ) ^ 2) ∧
    ((3 / 2 : ℝ) * (q : ℝ) ^ 2 ≤ unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) ∧
      unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) ≤ 6 * (q : ℝ) ^ 2) ∧
    (2 * (q : ℝ) ^ 2 ≤ totalSquaredCorr (stageOneLDSMatrixOfSigned q M) ∧
      totalSquaredCorr (stageOneLDSMatrixOfSigned q M) ≤ 7 * (q : ℝ) ^ 2) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hqq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hw_pos : (0 : ℝ) ≤ 1 / (q ^ 2 + q + 1 : ℝ) := by positivity
  have hw_le : 1 / (q ^ 2 + q + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hq1_pos : (0 : ℝ) ≤ 1 / (q + 1 : ℝ) := by positivity
  have hq1_le : 1 / (q + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by positivity)
  have h2q1_pos : (0 : ℝ) ≤ 1 / (2 * (q + 1 : ℝ)) := by positivity
  have h2q1_le : 1 / (2 * (q + 1 : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [welch_bound_stageOne_asymptotic_eq,
    unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq hQ hM,
    totalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq hQ hM]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Explicit $\Theta(q^2)$ two-sided quadratic bounds on the Stage-1 Welch bound,
`unorderedTotalSquaredCorr`, and `totalSquaredCorr` for all $q \ge 1$
(Section V.B, lines 853, 863–864). -/
theorem stageOneLDSMatrix_tsc_quadratic_bounds {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (hq : 1 ≤ q) :
    ((q : ℝ) ^ 2 ≤ (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ∧
      (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤ 6 * (q : ℝ) ^ 2) ∧
    ((3 / 2 : ℝ) * (q : ℝ) ^ 2 ≤ unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q) ∧
      unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q) ≤ 6 * (q : ℝ) ^ 2) ∧
    (2 * (q : ℝ) ^ 2 ≤ totalSquaredCorr (stageOneLDSMatrix q B Q) ∧
      totalSquaredCorr (stageOneLDSMatrix q B Q) ≤ 7 * (q : ℝ) ^ 2) :=
  stageOneLDSMatrixOfSigned_tsc_quadratic_bounds hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hq

/-! ### Section V.B: Exact Asymptotic Limits (`Filter.Tendsto`) -/

private noncomputable def polyInvAddOne (a b c d : ℝ) (q : ℕ) : ℝ :=
  a + b * (1 / ((q : ℝ) + 1)) +
    c * (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) +
    d * (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1))

private theorem tendsto_polyInvAddOne (a b c d : ℝ) :
    Filter.Tendsto (polyInvAddOne a b c d) Filter.atTop (nhds a) := by
  have hu : Filter.Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Filter.Tendsto (fun q : ℕ ↦ b * (1 / ((q : ℝ) + 1))) Filter.atTop (nhds (b * 0)) :=
    (tendsto_const_nhds (x := b)).mul hu
  have h2 : Filter.Tendsto (fun q : ℕ ↦ c * (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)))
      Filter.atTop (nhds (c * 0 * 0)) :=
    ((tendsto_const_nhds (x := c)).mul hu).mul hu
  have h3 : Filter.Tendsto
      (fun q : ℕ ↦ d * (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)) * (1 / ((q : ℝ) + 1)))
      Filter.atTop (nhds (d * 0 * 0 * 0)) :=
    (((tendsto_const_nhds (x := d)).mul hu).mul hu).mul hu
  have hsum := (((tendsto_const_nhds (x := a)).add h1).add h2).add h3
  have hval : a + b * 0 + c * 0 * 0 + d * 0 * 0 * 0 = a := by ring
  rwa [hval] at hsum

private theorem ratio_cancel_helper (P a b c : ℝ) (ha : a ≠ 0) :
    ((P / a) * (b / a)) / ((c / a) * (c / a)) = P / (c ^ 2 / b) := by
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_cancel_right₀ (mul_ne_zero ha ha),
    div_div_eq_mul_div, sq]

/-- **Asymptotic Limit of Stage-1 Minimum Column Euclidean Distance** (Section V.B, line 873):
as $q \to \infty$, the exact minimum pairwise column Euclidean distance $\sqrt{2q / (q + 1)}$
converges to $\sqrt{2}$. -/
theorem tendsto_minColEuclideanDist_stageOne :
    Filter.Tendsto (fun q : ℕ ↦ Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)))
      Filter.atTop (nhds (Real.sqrt 2)) := by
  have hrad : Filter.Tendsto (fun q : ℕ ↦ 2 * (q : ℝ) / (q + 1 : ℝ)) Filter.atTop (nhds 2) :=
    (tendsto_polyInvAddOne 2 (-2) 0 0).congr fun q ↦ by
      have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
      simp only [polyInvAddOne]
      field_simp [hq1]
      ring
  exact hrad.sqrt

/-- **Asymptotic Ratio of Unordered-Pair Stage-1 TSC to the Welch Bound** (Section V.B,
lines 853, 863–864): as $q \to \infty$, $\mathsf{TSC}_{\mathrm{unord}} / (K^2 / L) \to 3 / 2$. -/
theorem tendsto_unorderedTotalSquaredCorr_div_welch :
    Filter.Tendsto
      (fun q : ℕ ↦
        (((q ^ 2 + q + 2 : ℝ) +
            ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (2 * (q + 1 : ℝ) ^ 2) +
            1 / (q + 1 : ℝ)) /
          ((q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ))))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
  have hnum := (tendsto_polyInvAddOne (3 / 2) (-2) 3 (1 / 2)).mul
    (tendsto_polyInvAddOne 1 (-1) 1 0)
  have hden := (tendsto_polyInvAddOne 1 (-1) 2 0).mul (tendsto_polyInvAddOne 1 (-1) 2 0)
  have hdiv :
      Filter.Tendsto
        (fun q : ℕ ↦
          (polyInvAddOne (3 / 2) (-2) 3 (1 / 2) q * polyInvAddOne 1 (-1) 1 0 q) /
            (polyInvAddOne 1 (-1) 2 0 q * polyInvAddOne 1 (-1) 2 0 q))
        Filter.atTop (nhds (((3 / 2 : ℝ) * 1) / (1 * 1))) :=
    hnum.div hden (by norm_num)
  have hval : ((3 / 2 : ℝ) * 1) / (1 * 1) = 3 / 2 := by norm_num
  rw [hval] at hdiv
  refine hdiv.congr fun q ↦ ?_
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  have hq1_sq : (q + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  have h1 :
      polyInvAddOne (3 / 2) (-2) 3 (1 / 2) q =
        ((q ^ 2 + q + 2 : ℝ) +
          ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (2 * (q + 1 : ℝ) ^ 2) +
          1 / (q + 1 : ℝ)) / (q + 1 : ℝ) ^ 2 := by
    simp only [polyInvAddOne]
    field_simp [hq1]
    ring
  have h2 : polyInvAddOne 1 (-1) 1 0 q = (q ^ 2 + q + 1 : ℝ) / (q + 1 : ℝ) ^ 2 := by
    simp only [polyInvAddOne]
    field_simp [hq1]
    ring
  have h3 : polyInvAddOne 1 (-1) 2 0 q = (q ^ 2 + q + 2 : ℝ) / (q + 1 : ℝ) ^ 2 := by
    simp only [polyInvAddOne]
    field_simp [hq1]
    ring
  rw [h1, h2, h3]
  exact ratio_cancel_helper _ _ _ _ hq1_sq

/-- **Asymptotic Ratio of Ordered Stage-1 TSC to the Welch Bound** (Section V.B, lines 853,
863–864): as $q \to \infty$, $\mathsf{TSC}_{\mathrm{ord}} / (K^2 / L) \to 2$. -/
theorem tendsto_totalSquaredCorr_div_welch :
    Filter.Tendsto
      (fun q : ℕ ↦
        (((q ^ 2 + q + 2 : ℝ) +
            ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 +
            2 / (q + 1 : ℝ)) /
          ((q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ))))
      Filter.atTop (nhds (2 : ℝ)) := by
  have hnum := (tendsto_polyInvAddOne 2 (-3) 4 1).mul (tendsto_polyInvAddOne 1 (-1) 1 0)
  have hden := (tendsto_polyInvAddOne 1 (-1) 2 0).mul (tendsto_polyInvAddOne 1 (-1) 2 0)
  have hdiv :
      Filter.Tendsto
        (fun q : ℕ ↦
          (polyInvAddOne 2 (-3) 4 1 q * polyInvAddOne 1 (-1) 1 0 q) /
            (polyInvAddOne 1 (-1) 2 0 q * polyInvAddOne 1 (-1) 2 0 q))
        Filter.atTop (nhds (((2 : ℝ) * 1) / (1 * 1))) :=
    hnum.div hden (by norm_num)
  have hval : ((2 : ℝ) * 1) / (1 * 1) = 2 := by norm_num
  rw [hval] at hdiv
  refine hdiv.congr fun q ↦ ?_
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  have hq1_sq : (q + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  have h1 :
      polyInvAddOne 2 (-3) 4 1 q =
        ((q ^ 2 + q + 2 : ℝ) +
          ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 +
          2 / (q + 1 : ℝ)) / (q + 1 : ℝ) ^ 2 := by
    simp only [polyInvAddOne]
    field_simp [hq1]
    ring
  have h2 : polyInvAddOne 1 (-1) 1 0 q = (q ^ 2 + q + 1 : ℝ) / (q + 1 : ℝ) ^ 2 := by
    simp only [polyInvAddOne]
    field_simp [hq1]
    ring
  have h3 : polyInvAddOne 1 (-1) 2 0 q = (q ^ 2 + q + 2 : ℝ) / (q + 1 : ℝ) ^ 2 := by
    simp only [polyInvAddOne]
    field_simp [hq1]
    ring
  rw [h1, h2, h3]
  exact ratio_cancel_helper _ _ _ _ hq1_sq

/-! ### Section V.B: Pairwise Hamming Distance and Euclidean Distance Classification -/

/-- General identity for any real matrix $\mathbf{C}$: the unsigned support Hamming distance
`colSupportHammingDist C v l` plus twice the common support size equals the sum of the two column
support sizes. -/
theorem colSupportHammingDist_add_two_mul_inter {L K : Type*} [Fintype L]
    (C : Matrix L K ℝ) (v l : K) :
    colSupportHammingDist C v l +
        2 * #(Finset.univ.filter (fun i : L ↦ C i v ≠ 0 ∧ C i l ≠ 0)) =
      #(colSupport C v) + #(colSupport C l) := by
  classical
  rw [colSupportHammingDist_def, colSupport_def, colSupport_def]
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hv : C i v = 0 <;> by_cases hl : C i l = 0 <;> simp [hv, hl]

/-- For any two distinct line columns `some j₁` and `some j₂` ($j_1 \ne j_2$) of
`stageOneLDSMatrixOfSigned q M`, their support Hamming distance is $2q$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrixOfSigned_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂) = 2 * q := by
  have h01 := hQ.entries_zero_or_one
  have hid := colSupportHammingDist_add_two_mul_inter
    (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂)
  rw [card_colSupport_stageOneLDSMatrixOfSigned hQ hM,
    card_colSupport_stageOneLDSMatrixOfSigned hQ hM] at hid
  have hinter :
      #(Finset.univ.filter (fun i : ZMod n ↦
        stageOneLDSMatrixOfSigned q M i (some j₁) ≠ 0 ∧
          stageOneLDSMatrixOfSigned q M i (some j₂) ≠ 0)) = 1 := by
    rw [Finset.card_filter]
    trans (∑ i : ZMod n, B i j₁ * B i j₂)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [stageOneLDSMatrixOfSigned_some_ne_zero_iff q hM h01]
      rcases h01 i j₁ with h1 | h1 <;> rcases h01 i j₂ with h2 | h2 <;> simp [h1, h2]
    · exact hQ.col_dot_eq_one j₁ j₂ hne
  rw [hinter] at hid
  omega

/-- For any two distinct line columns `some j₁` and `some j₂` ($j_1 \ne j_2$) of
`stageOneLDSMatrix q B Q`, their support Hamming distance is $2q$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrix_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    colSupportHammingDist (stageOneLDSMatrix q B Q) (some j₁) (some j₂) = 2 * q :=
  colSupportHammingDist_stageOneLDSMatrixOfSigned_some_some hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- For any line column `some j` and the quadric column `none` of `stageOneLDSMatrixOfSigned q M`,
the support Hamming distance plus twice `lineQuadricInterSize B Q j` equals $2(q + 1)$. -/
theorem colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_add {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) (j : ZMod n) :
    colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none +
      2 * lineQuadricInterSize B Q j = 2 * (q + 1) := by
  have h01 := hQ.entries_zero_or_one
  have hid := colSupportHammingDist_add_two_mul_inter
    (stageOneLDSMatrixOfSigned q M) (some j) none
  rw [card_colSupport_stageOneLDSMatrixOfSigned hQ hM,
    card_colSupport_stageOneLDSMatrixOfSigned hQ hM] at hid
  have hinter :
      #(Finset.univ.filter (fun i : ZMod n ↦
        stageOneLDSMatrixOfSigned q M i (some j) ≠ 0 ∧
          stageOneLDSMatrixOfSigned q M i none ≠ 0)) =
      lineQuadricInterSize B Q j := by
    rw [← card_lineQuadricInterSet_eq_lineQuadricInterSize h01]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineQuadricInterSet_iff]
    rw [stageOneLDSMatrixOfSigned_some_ne_zero_iff q hM h01,
      stageOneLDSMatrixOfSigned_none_ne_zero_iff q hM, and_comm]
  rw [hinter] at hid
  omega

/-- For any line column `some j` and the quadric column `none` of `stageOneLDSMatrix q B Q`, the
support Hamming distance plus twice `lineQuadricInterSize B Q j` equals $2(q + 1)$. -/
theorem colSupportHammingDist_stageOneLDSMatrix_some_none_add {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (j : ZMod n) :
    colSupportHammingDist (stageOneLDSMatrix q B Q) (some j) none +
      2 * lineQuadricInterSize B Q j = 2 * (q + 1) :=
  colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_add hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) j

/-- For an external (0-secant) line `j`, the support Hamming distance between `some j` and `none`
in `stageOneLDSMatrixOfSigned q M` is $2(q + 1)$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero {n q : ℕ}
    [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none = 2 * (q + 1) := by
  have h := colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_add hQ hM j
  rw [hj] at h
  omega

/-- For an external (0-secant) line `j`, the support Hamming distance between `some j` and `none`
is $2(q + 1)$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrix_some_none_of_interSize_zero {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    colSupportHammingDist (stageOneLDSMatrix q B Q) (some j) none = 2 * (q + 1) :=
  colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hj

/-- For a tangent (1-secant) line `j`, the support Hamming distance between `some j` and `none`
in `stageOneLDSMatrixOfSigned q M` is $2q$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_one {n q : ℕ}
    [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none = 2 * q := by
  have h := colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_add hQ hM j
  rw [hj] at h
  omega

/-- For a tangent (1-secant) line `j`, the support Hamming distance between `some j` and `none`
is $2q$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrix_some_none_of_interSize_one {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    colSupportHammingDist (stageOneLDSMatrix q B Q) (some j) none = 2 * q :=
  colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_one hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hj

/-- For a 2-secant line `j`, the support Hamming distance between `some j` and `none` in
`stageOneLDSMatrixOfSigned q M` is $2(q - 1)$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_two {n q : ℕ}
    [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none = 2 * (q - 1) := by
  have h := colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_add hQ hM j
  rw [hj] at h
  omega

/-- For a 2-secant line `j`, the support Hamming distance between `some j` and `none` is
$2(q - 1)$ (Section V.B, line 867). -/
theorem colSupportHammingDist_stageOneLDSMatrix_some_none_of_interSize_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    colSupportHammingDist (stageOneLDSMatrix q B Q) (some j) none = 2 * (q - 1) :=
  colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_two hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hj

/-- **Stage-1 Pairwise Hamming Distance Classification** (Section V.B, line 867): for any valid
Stage-1 signing `hM`, the support Hamming distance between any two distinct columns is $2(q + 1)$,
$2q$, or $2(q - 1)$. -/
theorem colSupportHammingDist_stageOneLDSMatrixOfSigned_mem {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    colSupportHammingDist (stageOneLDSMatrixOfSigned q M) v l = 2 * (q + 1) ∨
      colSupportHammingDist (stageOneLDSMatrixOfSigned q M) v l = 2 * q ∨
      colSupportHammingDist (stageOneLDSMatrixOfSigned q M) v l = 2 * (q - 1) := by
  have haux : ∀ j : ZMod n,
      colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none = 2 * (q + 1) ∨
        colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none = 2 * q ∨
        colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none = 2 * (q - 1) :=
    fun j ↦ by
      have hle : lineQuadricInterSize B Q j ≤ 2 := hQ.2.2 j
      rcases (by omega : lineQuadricInterSize B Q j = 0 ∨ lineQuadricInterSize B Q j = 1 ∨
          lineQuadricInterSize B Q j = 2) with h0 | h1 | h2
      · left
        exact colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero
          hQ hM h0
      · right; left
        exact colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_one
          hQ hM h1
      · right; right
        exact colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_of_interSize_two
          hQ hM h2
  cases v with
  | none =>
    cases l with
    | none => exact (hne rfl).elim
    | some j => rw [colSupportHammingDist_comm]; exact haux j
  | some j₁ =>
    cases l with
    | none => exact haux j₁
    | some j₂ =>
      right; left
      exact colSupportHammingDist_stageOneLDSMatrixOfSigned_some_some hQ hM
        (fun h ↦ hne (congrArg some h))

/-- **Stage-1 Pairwise Hamming Distance Classification** (Section V.B, line 867): the support
Hamming distance between any two distinct columns is $2(q + 1)$, $2q$, or $2(q - 1)$. -/
theorem colSupportHammingDist_stageOneLDSMatrix_mem {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    colSupportHammingDist (stageOneLDSMatrix q B Q) v l = 2 * (q + 1) ∨
      colSupportHammingDist (stageOneLDSMatrix q B Q) v l = 2 * q ∨
      colSupportHammingDist (stageOneLDSMatrix q B Q) v l = 2 * (q - 1) :=
  colSupportHammingDist_stageOneLDSMatrixOfSigned_mem hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- **Euclidean Distance in the $2(q + 1)$ Hamming Distance Case** (Section V.B, line 867). -/
theorem colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_zero {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none =
        Real.sqrt (2 * (q + 1 : ℝ) / (q + 1 : ℝ)) ∧
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none = Real.sqrt 2 := by
  have hnorm := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  have hcorr := colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero q hM
    hQ.entries_zero_or_one hj
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  have h2 : colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none = Real.sqrt 2 := by
    rw [hnorm.colEuclideanDist_eq_sqrt_two_sub_two_mul_colCrossCorr, hcorr]
    ring_nf
  refine ⟨?_, h2⟩
  rw [h2, mul_div_cancel_right₀ 2 hq1]

/-- **Euclidean Distance in the $2(q + 1)$ Hamming Distance Case** (Section V.B, line 867). -/
theorem colEuclideanDist_stageOneLDSMatrix_of_interSize_zero {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    colEuclideanDist (stageOneLDSMatrix q B Q) (some j) none =
        Real.sqrt (2 * (q + 1 : ℝ) / (q + 1 : ℝ)) ∧
      colEuclideanDist (stageOneLDSMatrix q B Q) (some j) none = Real.sqrt 2 :=
  colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_zero hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hj

/-- **Euclidean Distance in the $2(q - 1)$ Hamming Distance Case** (Section V.B, lines 871–872). -/
theorem colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none =
        Real.sqrt ((2 * ((q : ℝ) - 1) + 4) / (q + 1 : ℝ)) ∧
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none = Real.sqrt 2 := by
  have hnorm := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  have hcorr := colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_two q hM
    hQ.entries_zero_or_one hj
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  have h2 : colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none = Real.sqrt 2 := by
    rw [hnorm.colEuclideanDist_eq_sqrt_two_sub_two_mul_colCrossCorr, hcorr]
    ring_nf
  refine ⟨?_, h2⟩
  rw [h2]
  congr 1
  field_simp [hq1]
  ring

/-- **Euclidean Distance in the $2(q - 1)$ Hamming Distance Case** (Section V.B, lines 871–872). -/
theorem colEuclideanDist_stageOneLDSMatrix_of_interSize_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    colEuclideanDist (stageOneLDSMatrix q B Q) (some j) none =
        Real.sqrt ((2 * ((q : ℝ) - 1) + 4) / (q + 1 : ℝ)) ∧
      colEuclideanDist (stageOneLDSMatrix q B Q) (some j) none = Real.sqrt 2 :=
  colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_two hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hj

/-- For a tangent (1-secant) line `j`, the Euclidean distance between `some j` and `none` in
`stageOneLDSMatrixOfSigned q M` is $\sqrt{2q / (q + 1)}$ (Section V.B, line 869). -/
theorem colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_one {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none =
      Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) := by
  have hnorm := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  have hcorr := colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_one q hM
    hQ.entries_zero_or_one hj
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  rw [hnorm.colEuclideanDist_eq_sqrt_two_sub_two_mul_colCrossCorr, hcorr]
  congr 1
  field_simp [hq1]
  ring

/-- For a tangent (1-secant) line `j`, the Euclidean distance between `some j` and `none` is
$\sqrt{2q / (q + 1)}$ (Section V.B, line 869). -/
theorem colEuclideanDist_stageOneLDSMatrix_of_interSize_one {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    colEuclideanDist (stageOneLDSMatrix q B Q) (some j) none =
      Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) :=
  colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_one hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hj

/-- For any two distinct line columns `some j₁` and `some j₂` ($j_1 \ne j_2$) of
`stageOneLDSMatrixOfSigned q M`, the Euclidean distance is $\sqrt{2q / (q + 1)}$ or
$\sqrt{(2q + 4) / (q + 1)}$ (Section V.B, line 869). -/
theorem colEuclideanDist_stageOneLDSMatrixOfSigned_some_some_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂) =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ∨
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂) =
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) := by
  have hnorm := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  rw [hnorm.colEuclideanDist_eq_sqrt_two_sub_two_mul_colCrossCorr]
  rcases colCrossCorr_stageOneLDSMatrixOfSigned_some_some_eq hQ hM hne with hpos | hneg
  · left; rw [hpos]; congr 1; field_simp [hq1]; ring
  · right; rw [hneg]; congr 1; field_simp [hq1]; ring

/-- For any two distinct line columns `some j₁` and `some j₂` ($j_1 \ne j_2$), the Euclidean
distance is either $\sqrt{2q / (q + 1)}$ or $\sqrt{(2q + 4) / (q + 1)}$ (Section V.B, line 869). -/
theorem colEuclideanDist_stageOneLDSMatrix_some_some_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    colEuclideanDist (stageOneLDSMatrix q B Q) (some j₁) (some j₂) =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ∨
      colEuclideanDist (stageOneLDSMatrix q B Q) (some j₁) (some j₂) =
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) :=
  colEuclideanDist_stageOneLDSMatrixOfSigned_some_some_eq hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- **Euclidean Distance in the $2q$ Hamming Distance Case** (Section V.B, line 869): for any
valid Stage-1 signing `hM`, when the support Hamming distance is $2q$, the Euclidean distance is
$\sqrt{2q/(q+1)}$ or $\sqrt{(2q+4)/(q+1)}$. -/
theorem colEuclideanDist_stageOneLDSMatrixOfSigned_of_colSupportHammingDist_eq_two_mul
    {n q : ℕ} [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {v l : Option (ZMod n)} (hne : v ≠ l)
    (hH : colSupportHammingDist (stageOneLDSMatrixOfSigned q M) v l = 2 * q) :
    colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ∨
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l =
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) := by
  have haux : ∀ j : ZMod n,
      colSupportHammingDist (stageOneLDSMatrixOfSigned q M) (some j) none = 2 * q →
        colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none =
          Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) := fun j hjH ↦ by
    have hadd := colSupportHammingDist_stageOneLDSMatrixOfSigned_some_none_add hQ hM j
    have hj1 : lineQuadricInterSize B Q j = 1 := by omega
    exact colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_one hQ hM hj1
  cases v with
  | none =>
    cases l with
    | none => exact (hne rfl).elim
    | some j =>
      rw [colSupportHammingDist_comm] at hH
      rw [colEuclideanDist_comm]
      exact Or.inl (haux j hH)
  | some j₁ =>
    cases l with
    | none => exact Or.inl (haux j₁ hH)
    | some j₂ =>
      exact colEuclideanDist_stageOneLDSMatrixOfSigned_some_some_eq hQ hM
        (fun h ↦ hne (congrArg some h))

/-- **Euclidean Distance in the $2q$ Hamming Distance Case** (Section V.B, line 869). -/
theorem colEuclideanDist_stageOneLDSMatrix_of_colSupportHammingDist_eq_two_mul
    {n q : ℕ} [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hQ : IsProjectiveOval q B Q) {v l : Option (ZMod n)} (hne : v ≠ l)
    (hH : colSupportHammingDist (stageOneLDSMatrix q B Q) v l = 2 * q) :
    colEuclideanDist (stageOneLDSMatrix q B Q) v l =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ∨
      colEuclideanDist (stageOneLDSMatrix q B Q) v l =
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) :=
  colEuclideanDist_stageOneLDSMatrixOfSigned_of_colSupportHammingDist_eq_two_mul hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne hH

/-- **Complete Three-Value Euclidean Distance Classification for Stage-1 LDS Matrices**
(Section V.B, lines 867–872): for any valid Stage-1 signing `hM`, the Euclidean distance between
any two distinct columns is $\sqrt{2}$, $\sqrt{2q / (q + 1)}$, or $\sqrt{(2q + 4) / (q + 1)}$. -/
theorem colEuclideanDist_stageOneLDSMatrixOfSigned_mem {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l = Real.sqrt 2 ∨
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ∨
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l =
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) := by
  have hnorm := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  rw [hnorm.colEuclideanDist_eq_sqrt_two_sub_two_mul_colCrossCorr]
  rcases colCrossCorr_stageOneLDSMatrixOfSigned_mem hQ hM hne with h0 | h1 | hneg1
  · left; rw [h0]; ring_nf
  · right; left; rw [h1]; congr 1; field_simp [hq1]; ring
  · right; right; rw [hneg1]; congr 1; field_simp [hq1]; ring

/-- **Complete Three-Value Euclidean Distance Classification for Stage-1 LDS Matrices**
(Section V.B, lines 867–872). -/
theorem colEuclideanDist_stageOneLDSMatrix_mem {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    colEuclideanDist (stageOneLDSMatrix q B Q) v l = Real.sqrt 2 ∨
      colEuclideanDist (stageOneLDSMatrix q B Q) v l =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ∨
      colEuclideanDist (stageOneLDSMatrix q B Q) v l =
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) :=
  colEuclideanDist_stageOneLDSMatrixOfSigned_mem hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- Two-sided bounds on pairwise column Euclidean distance of `stageOneLDSMatrixOfSigned q M`
(Section V.B, lines 867–873): $\sqrt{2q/(q+1)} \le \|\mathbf{c}_v - \mathbf{c}_\lambda\| \le
\sqrt{(2q+4)/(q+1)}$ for all $v \ne \lambda$. -/
theorem colEuclideanDist_stageOneLDSMatrixOfSigned_bounds {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ≤
        colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l ∧
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l ≤
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) := by
  have hq1 : (0 : ℝ) < (q + 1 : ℝ) := by positivity
  have hle1 : 2 * (q : ℝ) / (q + 1 : ℝ) ≤ 2 := by rw [div_le_iff₀ hq1]; linarith
  have hle2 : (2 : ℝ) ≤ (2 * (q : ℝ) + 4) / (q + 1 : ℝ) := by rw [le_div_iff₀ hq1]; linarith
  rcases colEuclideanDist_stageOneLDSMatrixOfSigned_mem hQ hM hne with h | h | h
  · rw [h]; exact ⟨Real.sqrt_le_sqrt hle1, Real.sqrt_le_sqrt hle2⟩
  · rw [h]; exact ⟨le_rfl, Real.sqrt_le_sqrt (le_trans hle1 hle2)⟩
  · rw [h]; exact ⟨Real.sqrt_le_sqrt (le_trans hle1 hle2), le_rfl⟩

/-- Two-sided bounds on pairwise column Euclidean distance of `stageOneLDSMatrix q B Q`
(Section V.B, lines 867–873). -/
theorem colEuclideanDist_stageOneLDSMatrix_bounds {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ≤ colEuclideanDist (stageOneLDSMatrix q B Q) v l ∧
      colEuclideanDist (stageOneLDSMatrix q B Q) v l ≤
        Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ)) :=
  colEuclideanDist_stageOneLDSMatrixOfSigned_bounds hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- The global minimum pairwise column Euclidean distance $\sqrt{2q / (q + 1)}$ is attained on
`stageOneLDSMatrixOfSigned q M` (on the $B = q + 1 > 0$ tangent line columns paired with
`none`). -/
theorem exists_colEuclideanDist_stageOneLDSMatrixOfSigned_eq_sqrt_two_mul_div {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    ∃ v l : Option (ZMod n), v ≠ l ∧
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) v l =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) := by
  have hpos : 0 < lineQuadricMultiplicity B Q 1 := by
    rw [lineQuadricMultiplicity_one hQ]; exact Nat.succ_pos q
  rw [lineQuadricMultiplicity_def, Finset.card_pos] at hpos
  rcases hpos with ⟨j, hj⟩
  rw [Finset.mem_filter] at hj
  exact ⟨some j, none, by simp,
    colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_one hQ hM hj.2⟩

/-- The global minimum pairwise column Euclidean distance $\sqrt{2q / (q + 1)}$ is attained on
`stageOneLDSMatrix q B Q`. -/
theorem exists_colEuclideanDist_stageOneLDSMatrix_eq_sqrt_two_mul_div {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    ∃ v l : Option (ZMod n), v ≠ l ∧
      colEuclideanDist (stageOneLDSMatrix q B Q) v l =
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) :=
  exists_colEuclideanDist_stageOneLDSMatrixOfSigned_eq_sqrt_two_mul_div hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Exact Minimum Pairwise Column Euclidean Distance** (Section V.B, lines 867–873): for any
valid Stage-1 signing `hM`, `minColEuclideanDist (stageOneLDSMatrixOfSigned q M)` equals
$\sqrt{2q / (q + 1)}$. -/
theorem minColEuclideanDist_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    minColEuclideanDist (stageOneLDSMatrixOfSigned q M) =
      Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) :=
  minColEuclideanDist_eq_of_le_of_exists (stageOneLDSMatrixOfSigned q M)
    (fun _ _ hne ↦ (colEuclideanDist_stageOneLDSMatrixOfSigned_bounds hQ hM hne).1)
    (exists_colEuclideanDist_stageOneLDSMatrixOfSigned_eq_sqrt_two_mul_div hQ hM)

/-- **Exact Minimum Pairwise Column Euclidean Distance** (Section V.B, lines 867–873):
`minColEuclideanDist (stageOneLDSMatrix q B Q)` equals $\sqrt{2q / (q + 1)}$. -/
theorem minColEuclideanDist_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    minColEuclideanDist (stageOneLDSMatrix q B Q) =
      Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) :=
  minColEuclideanDist_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- For $q \ge 1$, the secant-line Euclidean distance $\sqrt{2}$ is attained on
`stageOneLDSMatrixOfSigned q M` between any 2-secant line column and `none`, and
$\sqrt{2q / (q + 1)} < \sqrt{2}$ (Section V.B, lines 871–873). -/
theorem exists_colEuclideanDist_stageOneLDSMatrixOfSigned_eq_sqrt_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) (hq : 1 ≤ q) :
    (∃ j : ZMod n, lineQuadricInterSize B Q j = 2 ∧
      colEuclideanDist (stageOneLDSMatrixOfSigned q M) (some j) none = Real.sqrt 2) ∧
    Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) < Real.sqrt 2 := by
  have hpos : 0 < lineQuadricMultiplicity B Q 2 := by
    rw [lineQuadricMultiplicity_two hQ]
    have h2 : 2 ≤ q ^ 2 + q := by nlinarith
    exact Nat.div_pos h2 (by decide)
  rw [lineQuadricMultiplicity_def, Finset.card_pos] at hpos
  rcases hpos with ⟨j, hj⟩
  rw [Finset.mem_filter] at hj
  refine ⟨⟨j, hj.2, (colEuclideanDist_stageOneLDSMatrixOfSigned_of_interSize_two hQ hM hj.2).2⟩, ?_⟩
  have hq1 : (0 : ℝ) < (q + 1 : ℝ) := by positivity
  have hlt : 2 * (q : ℝ) / (q + 1 : ℝ) < 2 := by
    rw [div_lt_iff₀ hq1]; linarith
  exact Real.sqrt_lt_sqrt (by positivity) hlt

/-- For $q \ge 1$, the secant-line Euclidean distance $\sqrt{2}$ is attained on
`stageOneLDSMatrix q B Q`, and $\sqrt{2q / (q + 1)} < \sqrt{2}$ (Section V.B, lines 871–873). -/
theorem exists_colEuclideanDist_stageOneLDSMatrix_eq_sqrt_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (hq : 1 ≤ q) :
    (∃ j : ZMod n, lineQuadricInterSize B Q j = 2 ∧
      colEuclideanDist (stageOneLDSMatrix q B Q) (some j) none = Real.sqrt 2) ∧
    Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) < Real.sqrt 2 :=
  exists_colEuclideanDist_stageOneLDSMatrixOfSigned_eq_sqrt_two hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hq

/-! ### Section V.B: Formal Disproofs of Source Statement Discrepancies -/

/-- **Section V.B Self-Correlation Contribution Discrepancy** (line 854 vs. line 863): for any
projective oval `hQ` and valid Stage-1 signing `hM`, the sum of diagonal self-correlations
$\sum_k \rho_{k,k}^2$ equals $q^2 + q + 2$ (matching line 863) and is distinct from $q^2 + q + 1$
(stated in prose on line 854). -/
theorem sum_self_sq_colCrossCorr_stageOneLDSMatrixOfSigned_ne_rows {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    (∑ k : Option (ZMod n),
      (colCrossCorr (stageOneLDSMatrixOfSigned q M) k k) ^ 2) = (q ^ 2 + q + 2 : ℝ) ∧
    (∑ k : Option (ZMod n),
      (colCrossCorr (stageOneLDSMatrixOfSigned q M) k k) ^ 2) ≠ (q ^ 2 + q + 1 : ℝ) := by
  have hnorm := isColumnNormalized_stageOneLDSMatrixOfSigned hQ hM
  have hsum :
      (∑ k : Option (ZMod n),
        (colCrossCorr (stageOneLDSMatrixOfSigned q M) k k) ^ 2) = (q ^ 2 + q + 2 : ℝ) := by
    simp only [hnorm.colCrossCorr_self_eq_one, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_cols_stageOneLDSMatrix hQ]
    push_cast
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  intro heq
  linarith

/-- **Section V.B Self-Correlation Contribution Discrepancy** (canonical signing, line 854 vs.
line 863). -/
theorem sum_self_sq_colCrossCorr_stageOneLDSMatrix_ne_rows {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    (∑ k : Option (ZMod n),
      (colCrossCorr (stageOneLDSMatrix q B Q) k k) ^ 2) = (q ^ 2 + q + 2 : ℝ) ∧
    (∑ k : Option (ZMod n),
      (colCrossCorr (stageOneLDSMatrix q B Q) k k) ^ 2) ≠ (q ^ 2 + q + 1 : ℝ) :=
  sum_self_sq_colCrossCorr_stageOneLDSMatrixOfSigned_ne_rows hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Section V.B Unordered vs. Ordered TSC Discrepancy** (line 853 vs. line 863): for any
projective oval `hQ` and valid Stage-1 signing `hM`, the paper's unordered-pair TSC formula
(`unorderedTotalSquaredCorr`, line 863) is strictly smaller than (hence distinct from) the ordered
double-sum TSC (`totalSquaredCorr`, line 853). -/
theorem unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_ne_totalSquaredCorr {n q : ℕ}
    [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) <
        totalSquaredCorr (stageOneLDSMatrixOfSigned q M) ∧
      unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) ≠
        totalSquaredCorr (stageOneLDSMatrixOfSigned q M) := by
  have hlt : unorderedTotalSquaredCorr (stageOneLDSMatrixOfSigned q M) <
      totalSquaredCorr (stageOneLDSMatrixOfSigned q M) := by
    rw [unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq hQ hM,
      totalSquaredCorr_stageOneLDSMatrixOfSigned_asymptotic_eq hQ hM]
    have hq2 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
    have hhalf : 1 / (2 * (q + 1 : ℝ)) ≤ 1 / (q + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact ⟨hlt, ne_of_lt hlt⟩

/-- **Section V.B Unordered vs. Ordered TSC Discrepancy** (canonical signing, line 853 vs.
line 863). -/
theorem unorderedTotalSquaredCorr_stageOneLDSMatrix_ne_totalSquaredCorr {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q) <
        totalSquaredCorr (stageOneLDSMatrix q B Q) ∧
      unorderedTotalSquaredCorr (stageOneLDSMatrix q B Q) ≠
        totalSquaredCorr (stageOneLDSMatrix q B Q) :=
  unorderedTotalSquaredCorr_stageOneLDSMatrixOfSigned_ne_totalSquaredCorr hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Section V.B Minimum Column Euclidean Distance Discrepancy** (line 873): for any projective
oval `hQ` and valid Stage-1 signing `hM`, the minimum pairwise column Euclidean distance of
`stageOneLDSMatrixOfSigned q M` is strictly less than $\sqrt{2}$ (and in particular not equal to
$\sqrt{2}$), because $d_{\min} = \sqrt{2q / (q + 1)} < \sqrt{2}$ for every finite $q$. -/
theorem minColEuclideanDist_stageOneLDSMatrixOfSigned_lt_sqrt_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    minColEuclideanDist (stageOneLDSMatrixOfSigned q M) < Real.sqrt 2 ∧
      minColEuclideanDist (stageOneLDSMatrixOfSigned q M) ≠ Real.sqrt 2 := by
  have hlt : minColEuclideanDist (stageOneLDSMatrixOfSigned q M) < Real.sqrt 2 := by
    rw [minColEuclideanDist_stageOneLDSMatrixOfSigned hQ hM]
    have hq1 : (0 : ℝ) < (q + 1 : ℝ) := by positivity
    have hrad : 2 * (q : ℝ) / (q + 1 : ℝ) < 2 := by
      rw [div_lt_iff₀ hq1]
      linarith
    exact Real.sqrt_lt_sqrt (by positivity) hrad
  exact ⟨hlt, ne_of_lt hlt⟩

/-- **Section V.B Minimum Column Euclidean Distance Discrepancy** (canonical signing, line 873). -/
theorem minColEuclideanDist_stageOneLDSMatrix_lt_sqrt_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    minColEuclideanDist (stageOneLDSMatrix q B Q) < Real.sqrt 2 ∧
      minColEuclideanDist (stageOneLDSMatrix q B Q) ≠ Real.sqrt 2 :=
  minColEuclideanDist_stageOneLDSMatrixOfSigned_lt_sqrt_two hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-! ### Section V.A & V.B: Concrete $7 \times 8$ Bridge and Singer + Arasu Specializations -/

/-- Column reindexing of the paper's concrete $7 \times 8$ Stage-1 signed integer matrix
`lds7x8SignedMatrix` (Section V.A, lines 803–809) from `Fin 8` to `Option (ZMod 7)`, mapping line
columns `some j` to `j.castSucc` and the adjoined quadric column `none` to column `7`. -/
def lds7x8SignedMatrixOption : Matrix (ZMod 7) (Option (ZMod 7)) ℤ :=
  Matrix.of fun i k ↦
    match k with
    | some j => lds7x8SignedMatrix i (⟨j.val, j.val_lt⟩ : Fin 7).castSucc
    | none => lds7x8SignedMatrix i 7

/-- Unfolding lemma for `lds7x8SignedMatrixOption`. -/
theorem lds7x8SignedMatrixOption_def :
    lds7x8SignedMatrixOption =
      Matrix.of fun i k ↦
        match k with
        | some j => lds7x8SignedMatrix i (⟨j.val, j.val_lt⟩ : Fin 7).castSucc
        | none => lds7x8SignedMatrix i 7 := rfl

/-- Evaluation of `lds7x8SignedMatrixOption` at a line column `some j`. -/
@[simp, grind =] theorem lds7x8SignedMatrixOption_some (i j : ZMod 7) :
    lds7x8SignedMatrixOption i (some j) =
      lds7x8SignedMatrix i (⟨j.val, j.val_lt⟩ : Fin 7).castSucc := rfl

/-- Evaluation of `lds7x8SignedMatrixOption` at the quadric column `none`. -/
@[simp, grind =] theorem lds7x8SignedMatrixOption_none (i : ZMod 7) :
    lds7x8SignedMatrixOption i none = lds7x8SignedMatrix i 7 := rfl

/-- The paper's concrete $7 \times 8$ Stage-1 signed matrix `lds7x8SignedMatrix` (reindexed to
`Option (ZMod 7)`) coincides entry-by-entry with the canonical Stage-1 signed matrix
`stageOneSignedMatrix fanoIncidenceMatrix fanoQuadricSet` (Section V.A, lines 803–809). -/
theorem lds7x8SignedMatrixOption_eq_stageOneSignedMatrix :
    lds7x8SignedMatrixOption = stageOneSignedMatrix fanoIncidenceMatrix fanoQuadricSet := by
  ext i k
  cases k with
  | none =>
    simp only [lds7x8SignedMatrixOption_none, stageOneSignedMatrix_none]
    exact lds7x8SignedMatrix_col_seven i
  | some j =>
    revert i j
    decide

/-- **Bridge from Concrete $7 \times 8$ Construction to General Stage-1 Signing Predicate**
(Section V.A, lines 803–809): `lds7x8SignedMatrixOption` satisfies
`IsStageOneSignedMatrix fanoIncidenceMatrix fanoQuadricSet`. -/
theorem isStageOneSignedMatrix_lds7x8SignedMatrixOption :
    IsStageOneSignedMatrix fanoIncidenceMatrix fanoQuadricSet lds7x8SignedMatrixOption := by
  rw [lds7x8SignedMatrixOption_eq_stageOneSignedMatrix]
  exact isStageOneSignedMatrix_stageOneSignedMatrix
    isProjectiveOval_fanoQuadricSet.entries_zero_or_one fanoQuadricSet

/-- The Stage-1 $(q^2 + q + 1) \times (q^2 + q + 2)$ signed integer spreading matrix constructed
end-to-end from Singer's trace incidence matrix `singerTraceIncidenceMatrix q α` (Theorem IV.1) and
Arasu's quadric point set `arasuQuadricSet r (singerTraceSet q α)` (Theorem IV.2). -/
def singerArasuStageOneSignedMatrix {E : Type*} [Field E] [DecidableEq E] (q : ℕ) (α : Eˣ)
    (r : ZMod (q ^ 2 + q + 1)) :
    Matrix (ZMod (q ^ 2 + q + 1)) (Option (ZMod (q ^ 2 + q + 1))) ℤ :=
  stageOneSignedMatrix (singerTraceIncidenceMatrix q α)
    (arasuQuadricSet r (singerTraceSet q α))

/-- Unfolding lemma for `singerArasuStageOneSignedMatrix`. -/
theorem singerArasuStageOneSignedMatrix_def {E : Type*} [Field E] [DecidableEq E] (q : ℕ)
    (α : Eˣ) (r : ZMod (q ^ 2 + q + 1)) :
    singerArasuStageOneSignedMatrix q α r =
      stageOneSignedMatrix (singerTraceIncidenceMatrix q α)
        (arasuQuadricSet r (singerTraceSet q α)) := rfl

/-- Entry evaluation of `singerArasuStageOneSignedMatrix`. -/
@[simp, grind =] theorem singerArasuStageOneSignedMatrix_apply {E : Type*} [Field E]
    [DecidableEq E] (q : ℕ) (α : Eˣ) (r : ZMod (q ^ 2 + q + 1))
    (i : ZMod (q ^ 2 + q + 1)) (k : Option (ZMod (q ^ 2 + q + 1))) :
    singerArasuStageOneSignedMatrix q α r i k =
      stageOneSignedMatrix (singerTraceIncidenceMatrix q α)
        (arasuQuadricSet r (singerTraceSet q α)) i k := rfl

/-- The Stage-1 $(q^2 + q + 1) \times (q^2 + q + 2)$ normalized real low-density spreading (LDS)
code matrix constructed end-to-end from Singer's trace incidence matrix
`singerTraceIncidenceMatrix q α` (Theorem IV.1) and Arasu's quadric point set
`arasuQuadricSet r (singerTraceSet q α)` (Theorem IV.2). -/
noncomputable def singerArasuStageOneLDSMatrix {E : Type*} [Field E] [DecidableEq E] (q : ℕ)
    (α : Eˣ) (r : ZMod (q ^ 2 + q + 1)) :
    Matrix (ZMod (q ^ 2 + q + 1)) (Option (ZMod (q ^ 2 + q + 1))) ℝ :=
  stageOneLDSMatrix q (singerTraceIncidenceMatrix q α)
    (arasuQuadricSet r (singerTraceSet q α))

/-- Unfolding lemma for `singerArasuStageOneLDSMatrix`. -/
theorem singerArasuStageOneLDSMatrix_def {E : Type*} [Field E] [DecidableEq E] (q : ℕ)
    (α : Eˣ) (r : ZMod (q ^ 2 + q + 1)) :
    singerArasuStageOneLDSMatrix q α r =
      stageOneLDSMatrix q (singerTraceIncidenceMatrix q α)
        (arasuQuadricSet r (singerTraceSet q α)) := rfl

/-- Entry evaluation of `singerArasuStageOneLDSMatrix`. -/
@[simp, grind =] theorem singerArasuStageOneLDSMatrix_apply {E : Type*} [Field E]
    [DecidableEq E] (q : ℕ) (α : Eˣ) (r : ZMod (q ^ 2 + q + 1))
    (i : ZMod (q ^ 2 + q + 1)) (k : Option (ZMod (q ^ 2 + q + 1))) :
    singerArasuStageOneLDSMatrix q α r i k =
      (singerArasuStageOneSignedMatrix q α r i k : ℝ) /
        Real.sqrt ((q + 1 : ℕ) : ℝ) :=
  stageOneLDSMatrix_apply q (singerTraceIncidenceMatrix q α)
    (arasuQuadricSet r (singerTraceSet q α)) i k

/-- **End-to-End Algebraic LDS Stage-1 Master Theorem** (Theorems IV.1, IV.2, IV.3 and
Section V.B): for any prime power $q = p^k$ (`p` prime, `0 < k`), finite field `E` of cardinality
$q^3$ in characteristic `p`, primitive generator `α : Eˣ` of order $(q - 1)(q^2 + q + 1)$, and
multiplier $r \in \mathbb{Z}/(q^2 + q + 1)\mathbb{Z}$ satisfying $r \cdot \mathrm{arasuInv}\ q = 1$,
the $(q^2 + q + 1) \times (q^2 + q + 2)$ spreading matrix `singerArasuStageOneLDSMatrix q α r`
satisfies all theoretical properties of Section V.B, including exact minimum pairwise column
Euclidean distance `minColEuclideanDist C = Real.sqrt (2 * q / (q + 1))`. -/
theorem singerArasuStageOneLDSMatrix_properties {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] {k q : ℕ} (hk : 0 < k) (hq_eq : q = p ^ k) {α : Eˣ}
    (hord : orderOf α = (q - 1) * (q ^ 2 + q + 1)) (hcard : Fintype.card E = q ^ 3)
    {r : ZMod (q ^ 2 + q + 1)} (hr : r * arasuInv q = 1) :
    let C := singerArasuStageOneLDSMatrix q α r
    IsScaledTernaryMatrix (q + 1) C ∧
      IsColumnNormalized C ∧
      (∀ col, #(colSupport C col) = q + 1) ∧
      (∀ col, colSparsity C col = (q + 1 : ℝ) / (q ^ 2 + q + 1 : ℝ)) ∧
      maxCrossCorr C = 1 / (q + 1 : ℝ) ∧
      unorderedTotalSquaredCorr C =
        (q ^ 2 + q + 2 : ℝ) +
          ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (2 * (q + 1 : ℝ) ^ 2) +
          1 / (q + 1 : ℝ) ∧
      totalSquaredCorr C =
        (q ^ 2 + q + 2 : ℝ) +
          ((q ^ 2 + q + 1 : ℝ) * (q ^ 2 + q : ℝ)) / (q + 1 : ℝ) ^ 2 +
          2 / (q + 1 : ℝ) ∧
      (q ^ 2 + q + 2 : ℝ) ^ 2 / (q ^ 2 + q + 1 : ℝ) ≤ totalSquaredCorr C ∧
      (∀ v l, v ≠ l →
        colSupportHammingDist C v l = 2 * (q + 1) ∨
          colSupportHammingDist C v l = 2 * q ∨
          colSupportHammingDist C v l = 2 * (q - 1)) ∧
      (∀ v l, v ≠ l →
        colEuclideanDist C v l = Real.sqrt 2 ∨
          colEuclideanDist C v l = Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ∨
          colEuclideanDist C v l = Real.sqrt ((2 * (q : ℝ) + 4) / (q + 1 : ℝ))) ∧
      (∀ v l, v ≠ l →
        Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) ≤ colEuclideanDist C v l) ∧
      minColEuclideanDist C = Real.sqrt (2 * (q : ℝ) / (q + 1 : ℝ)) := by
  have hQ : IsProjectiveOval q (singerTraceIncidenceMatrix q α)
      (arasuQuadricSet r (singerTraceSet q α)) :=
    arasu_quadric_isProjectiveOval p hk hq_eq hord hcard hr
  refine ⟨isScaledTernaryMatrix_stageOneLDSMatrix hQ,
    isColumnNormalized_stageOneLDSMatrix hQ,
    card_colSupport_stageOneLDSMatrix hQ,
    colSparsity_stageOneLDSMatrix hQ,
    maxCrossCorr_stageOneLDSMatrix hQ,
    unorderedTotalSquaredCorr_stageOneLDSMatrix hQ,
    totalSquaredCorr_stageOneLDSMatrix hQ,
    welch_bound_stageOneLDSMatrix hQ,
    fun _ _ hne ↦ colSupportHammingDist_stageOneLDSMatrix_mem hQ hne,
    fun _ _ hne ↦ colEuclideanDist_stageOneLDSMatrix_mem hQ hne,
    fun _ _ hne ↦ (colEuclideanDist_stageOneLDSMatrix_bounds hQ hne).1,
    minColEuclideanDist_stageOneLDSMatrix hQ⟩

/-- The concrete $7 \times 8$ Stage-1 normalized LDS spreading matrix for the Fano plane ($q = 2$,
$r = 5$, Section V.A, lines 803–809). -/
noncomputable def fanoStageOneLDSMatrix : Matrix (ZMod 7) (Option (ZMod 7)) ℝ :=
  stageOneLDSMatrix 2 fanoIncidenceMatrix fanoQuadricSet

/-- Unfolding lemma for `fanoStageOneLDSMatrix`. -/
theorem fanoStageOneLDSMatrix_def :
    fanoStageOneLDSMatrix = stageOneLDSMatrix 2 fanoIncidenceMatrix fanoQuadricSet := rfl

/-- Entry evaluation of `fanoStageOneLDSMatrix`. -/
@[simp, grind =] theorem fanoStageOneLDSMatrix_apply (i : ZMod 7) (k : Option (ZMod 7)) :
    fanoStageOneLDSMatrix i k =
      (stageOneSignedMatrix fanoIncidenceMatrix fanoQuadricSet i k : ℝ) /
        Real.sqrt ((2 + 1 : ℕ) : ℝ) :=
  stageOneLDSMatrix_apply 2 fanoIncidenceMatrix fanoQuadricSet i k

/-- Normalizing the reindexed concrete $7 \times 8$ Stage-1 signed matrix
`lds7x8SignedMatrixOption` by $1 / \sqrt{3}$ yields `fanoStageOneLDSMatrix`. -/
theorem stageOneLDSMatrixOfSigned_lds7x8SignedMatrixOption_eq_fanoStageOneLDSMatrix :
    stageOneLDSMatrixOfSigned 2 lds7x8SignedMatrixOption = fanoStageOneLDSMatrix := by
  rw [lds7x8SignedMatrixOption_eq_stageOneSignedMatrix]
  rfl

/-- Exact theoretical metrics of the $7 \times 8$ Stage-1 Fano LDS matrix ($q = 2$):
$c_{\max} = 1 / 3$, $\mathsf{TSC}_{\mathrm{unord}} = 32 / 3$,
$\mathsf{TSC}_{\mathrm{ord}} = 40 / 3 \ge 64 / 7$, column sparsity $3 / 7$, and minimum column
Euclidean distance $\sqrt{4 / 3}$. -/
theorem fanoStageOneLDSMatrix_metrics :
    IsColumnNormalized fanoStageOneLDSMatrix ∧
      maxCrossCorr fanoStageOneLDSMatrix = 1 / 3 ∧
      unorderedTotalSquaredCorr fanoStageOneLDSMatrix = 32 / 3 ∧
      totalSquaredCorr fanoStageOneLDSMatrix = 40 / 3 ∧
      (∀ k, colSparsity fanoStageOneLDSMatrix k = 3 / 7) ∧
      minColEuclideanDist fanoStageOneLDSMatrix = Real.sqrt (4 / 3) := by
  have hQ := isProjectiveOval_fanoQuadricSet
  refine ⟨isColumnNormalized_stageOneLDSMatrix hQ, ?_, ?_, ?_, ?_, ?_⟩
  · have h := maxCrossCorr_stageOneLDSMatrix hQ; rw [fanoStageOneLDSMatrix, h]; norm_num
  · have h := unorderedTotalSquaredCorr_stageOneLDSMatrix hQ
    rw [fanoStageOneLDSMatrix, h]; norm_num
  · have h := totalSquaredCorr_stageOneLDSMatrix hQ; rw [fanoStageOneLDSMatrix, h]; norm_num
  · intro k; have h := colSparsity_stageOneLDSMatrix hQ k; rw [fanoStageOneLDSMatrix, h]; norm_num
  · have h := minColEuclideanDist_stageOneLDSMatrix hQ
    rw [fanoStageOneLDSMatrix, h]; congr 1; norm_num

/-- The concrete $13 \times 14$ Stage-1 normalized LDS spreading matrix for $P(\mathbb{F}_3^3)$
($q = 3$, $r = 7$, constructed from `F27` and `f27AlphaUnit`). -/
noncomputable def i13StageOneLDSMatrix : Matrix (ZMod 13) (Option (ZMod 13)) ℝ :=
  singerArasuStageOneLDSMatrix 3 f27AlphaUnit 7

/-- Unfolding lemma for `i13StageOneLDSMatrix`. -/
theorem i13StageOneLDSMatrix_def :
    i13StageOneLDSMatrix = singerArasuStageOneLDSMatrix 3 f27AlphaUnit 7 := rfl

/-- Entry evaluation of `i13StageOneLDSMatrix`. -/
@[simp, grind =] theorem i13StageOneLDSMatrix_apply (i : ZMod 13) (k : Option (ZMod 13)) :
    i13StageOneLDSMatrix i k =
      (singerArasuStageOneSignedMatrix 3 f27AlphaUnit 7 i k : ℝ) /
        Real.sqrt ((3 + 1 : ℕ) : ℝ) :=
  singerArasuStageOneLDSMatrix_apply 3 f27AlphaUnit 7 i k

/-- `i13StageOneLDSMatrix` coincides with `stageOneLDSMatrix 3 i13IncidenceMatrix i13QuadricSet`. -/
theorem i13StageOneLDSMatrix_eq_stageOneLDSMatrix :
    i13StageOneLDSMatrix = stageOneLDSMatrix 3 i13IncidenceMatrix i13QuadricSet := by
  rw [i13StageOneLDSMatrix_def, singerArasuStageOneLDSMatrix_def,
    singerTraceIncidenceMatrix_f27_eq_i13IncidenceMatrix,
    singerTraceSet_f27_eq_i13FirstColSet, ← i13QuadricSet_def]

/-- Exact theoretical metrics of the $13 \times 14$ Stage-1 $P(\mathbb{F}_3^3)$ LDS matrix
($q = 3$): $c_{\max} = 1 / 4$, $\mathsf{TSC}_{\mathrm{unord}} = 153 / 8$,
$\mathsf{TSC}_{\mathrm{ord}} = 97 / 4 \ge 196 / 13$, column sparsity $4 / 13$, and minimum column
Euclidean distance $\sqrt{3 / 2}$. -/
theorem i13StageOneLDSMatrix_metrics :
    IsColumnNormalized i13StageOneLDSMatrix ∧
      maxCrossCorr i13StageOneLDSMatrix = 1 / 4 ∧
      unorderedTotalSquaredCorr i13StageOneLDSMatrix = 153 / 8 ∧
      totalSquaredCorr i13StageOneLDSMatrix = 97 / 4 ∧
      (∀ k, colSparsity i13StageOneLDSMatrix k = 4 / 13) ∧
      minColEuclideanDist i13StageOneLDSMatrix = Real.sqrt (3 / 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases singerArasuStageOneLDSMatrix_properties 3 Nat.zero_lt_one (pow_one 3).symm
      orderOf_f27AlphaUnit card_f27 arasu_i13_multiplier_inv with
    ⟨_, hnorm, _, hsp, hmax, hunord, hord, _, _, _, _, hmin⟩
  refine ⟨hnorm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [i13StageOneLDSMatrix, hmax]; push_cast; norm_num
  · rw [i13StageOneLDSMatrix, hunord]; push_cast; norm_num
  · rw [i13StageOneLDSMatrix, hord]; push_cast; norm_num
  · intro k; rw [i13StageOneLDSMatrix, hsp k]; push_cast; norm_num
  · rw [i13StageOneLDSMatrix, hmin]; exact congrArg Real.sqrt (by norm_num)

end Papers.arxiv_2201_00204

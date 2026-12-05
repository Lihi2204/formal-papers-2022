module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Biswas, "Prasatul Matrix: A Direct
   Comparison Approach for Analyzing Evolutionary Optimization Algorithms", arXiv:2212.00671
   (v1), https://arxiv.org/abs/2212.00671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00671.Bounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Algorithm Direct Comparison and Hierarchical Ranking Measures

Formalization of Section 3 (`bare_jrnl_main.tex:467-534`) in Anupam Biswas (`arXiv:2212.00671v1`),
defining the multi-algorithm average measures (`ADO`, `ADC`, `AKO`, `AKC`, `AKT`), the
problem-wise ranking averages (`PDO`, `PDC`, `PKO`, `PKC`, `PKT`), and the overall ranking averages
(`ODO`, `ODC`, `OKO`, `OKC`, `OKT`) directly via `ProbabilityTheory.sampleMean`, together with:

1. **Exact sum-over-count formulas** matching equations `(AD)`, `(AK)`, `(PRD)`, `(PRK)`, `(ORD)`,
   and `(ORK)` of the source paper.
2. **Hierarchical averaging identities**: problem-wise averages equal the dimensionwise mean of
   multi-algorithm averages, and overall averages equal the problemwise mean of problem-wise
   averages.
3. **Range-preservation theorems**: all fifteen multi-algorithm and ranking scores inherit the
   exact sharp intervals `(-1, 1.5)` (`ADO`, `PDO`, `ODO`), `[0, 1.5) ⊂ (-1, 1.5)` (`ADC`, `PDC`,
   `ODC`), `[-1, 1]` (`AKO`, `AKC`, `PKO`, `PKC`, `OKO`, `OKC`), and `[0, 1]` (`AKT`, `PKT`,
   `OKT`).

## Main declarations

- **One-to-many multi-algorithm comparison (Section 3.1)**:
  `Papers.arxiv_2212_00671.avgDirectOptimality`,
  `Papers.arxiv_2212_00671.avgDirectComparability`,
  `Papers.arxiv_2212_00671.avgOverallOptimality`,
  `Papers.arxiv_2212_00671.avgOverallComparability`,
  `Papers.arxiv_2212_00671.avgOverallTogether`,
  `Papers.arxiv_2212_00671.multiAlgorithm_score_ranges`.
- **Problem-wise ranking (Section 3.2.1)**:
  `Papers.arxiv_2212_00671.probDirectOptimality`,
  `Papers.arxiv_2212_00671.probDirectComparability`,
  `Papers.arxiv_2212_00671.probOverallOptimality`,
  `Papers.arxiv_2212_00671.probOverallComparability`,
  `Papers.arxiv_2212_00671.probOverallTogether`,
  `Papers.arxiv_2212_00671.problemWise_ranking_ranges`.
- **Overall ranking (Section 3.2.2)**:
  `Papers.arxiv_2212_00671.overallRankDirectOptimality`,
  `Papers.arxiv_2212_00671.overallRankDirectComparability`,
  `Papers.arxiv_2212_00671.overallRankOverallOptimality`,
  `Papers.arxiv_2212_00671.overallRankOverallComparability`,
  `Papers.arxiv_2212_00671.overallRankOverallTogether`,
  `Papers.arxiv_2212_00671.overall_ranking_ranges`.

## Source correspondence

From `bare_jrnl_main.tex` (`arXiv:2212.00671v1`):
- Section 3.1 (lines 469–488): `avgDirectOptimality` (`ADO`), `avgDirectComparability` (`ADC`),
  `avgOverallOptimality` (`AKO`), `avgOverallComparability` (`AKC`), `avgOverallTogether` (`AKT`).
- Section 3.2.1 (lines 492–512): `probDirectOptimality` (`PDO`), `probDirectComparability`
  (`PDC`), `probOverallOptimality` (`PKO`), `probOverallComparability` (`PKC`),
  `probOverallTogether` (`PKT`).
- Section 3.2.2 (lines 513–534): `overallRankDirectOptimality` (`ODO`),
  `overallRankDirectComparability` (`ODC`), `overallRankOverallOptimality` (`OKO`),
  `overallRankOverallComparability` (`OKC`), `overallRankOverallTogether` (`OKT`).

## Formalization Notes

See `README.md#formalization-notes` for `arXiv:2212.00671v1` notes regarding the sharper lower
bound `0 ≤ DC` propagating to `0 ≤ ADC, PDC, ODC`.
-/

public section

namespace Papers.arxiv_2212_00671

open scoped BigOperators

/-! ### Helper Interval-Preservation Lemmas for `ProbabilityTheory.sampleMean` -/

section SampleMeanBounds

private lemma sampleMean_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {a b : ℝ}
    (hx : ∀ i, a < x i ∧ x i < b) :
    a < ProbabilityTheory.sampleMean x ∧ ProbabilityTheory.sampleMean x < b := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  rw [ProbabilityTheory.sampleMean_apply, lt_div_iff₀ hcard, div_lt_iff₀ hcard]
  have hsum_const : ∑ _ : ι, a = a * (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsum_const_b : ∑ _ : ι, b = b * (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  constructor
  · rw [← hsum_const]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ (hx i).1)
  · rw [← hsum_const_b]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ (hx i).2)

private lemma sampleMean_mem_Ico {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {a b : ℝ}
    (hx : ∀ i, a ≤ x i ∧ x i < b) :
    a ≤ ProbabilityTheory.sampleMean x ∧ ProbabilityTheory.sampleMean x < b := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  rw [ProbabilityTheory.sampleMean_apply, le_div_iff₀ hcard, div_lt_iff₀ hcard]
  have hsum_const : ∑ _ : ι, a = a * (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsum_const_b : ∑ _ : ι, b = b * (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  constructor
  · rw [← hsum_const]
    exact Finset.sum_le_sum (fun i _ ↦ (hx i).1)
  · rw [← hsum_const_b]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ (hx i).2)

private lemma sampleMean_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {a b : ℝ}
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) :
    a ≤ ProbabilityTheory.sampleMean x ∧ ProbabilityTheory.sampleMean x ≤ b := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  rw [ProbabilityTheory.sampleMean_apply, le_div_iff₀ hcard, div_le_iff₀ hcard]
  have hsum_const : ∑ _ : ι, a = a * (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsum_const_b : ∑ _ : ι, b = b * (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  constructor
  · rw [← hsum_const]
    exact Finset.sum_le_sum (fun i _ ↦ (hx i).1)
  · rw [← hsum_const_b]
    exact Finset.sum_le_sum (fun i _ ↦ (hx i).2)

end SampleMeanBounds

/-! ### Section 3.1: Direct Comparison of Multiple Algorithms (`ADO`..`AKT`) -/

section MultiAlgorithm

/-- Average Direct Optimality ($ADO = k^{-1} \sum_{i=1}^k DO_i$) of a primary algorithm `p`
compared against `k` alternative algorithms `qs`. -/
noncomputable def avgDirectOptimality {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun i ↦ directOptimality O p (qs i)

/-- Evaluation lemma for `avgDirectOptimality`. -/
@[simp, grind =]
lemma avgDirectOptimality_apply {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgDirectOptimality O p qs =
      ProbabilityTheory.sampleMean fun i ↦ directOptimality O p (qs i) := by
  rfl

/-- Sum-over-count formula for `avgDirectOptimality`. -/
lemma avgDirectOptimality_eq_div {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgDirectOptimality O p qs = (∑ i : Fin k, directOptimality O p (qs i)) / (k : ℝ) := by
  rw [avgDirectOptimality_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- Average Direct Comparability ($ADC = k^{-1} \sum_{i=1}^k DC_i$) of a primary algorithm `p`
compared against `k` alternative algorithms `qs`. -/
noncomputable def avgDirectComparability {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun i ↦ directComparability O p (qs i)

/-- Evaluation lemma for `avgDirectComparability`. -/
@[simp, grind =]
lemma avgDirectComparability_apply {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgDirectComparability O p qs =
      ProbabilityTheory.sampleMean fun i ↦ directComparability O p (qs i) := by
  rfl

/-- Sum-over-count formula for `avgDirectComparability`. -/
lemma avgDirectComparability_eq_div {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgDirectComparability O p qs = (∑ i : Fin k, directComparability O p (qs i)) / (k : ℝ) := by
  rw [avgDirectComparability_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- Average Overall Optimality ($AKO = k^{-1} \sum_{i=1}^k KO_i$) of a primary algorithm `p`
compared against `k` alternative algorithms `qs`. -/
noncomputable def avgOverallOptimality {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun i ↦ overallOptimality O p (qs i)

/-- Evaluation lemma for `avgOverallOptimality`. -/
@[simp, grind =]
lemma avgOverallOptimality_apply {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgOverallOptimality O p qs =
      ProbabilityTheory.sampleMean fun i ↦ overallOptimality O p (qs i) := by
  rfl

/-- Sum-over-count formula for `avgOverallOptimality`. -/
lemma avgOverallOptimality_eq_div {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgOverallOptimality O p qs = (∑ i : Fin k, overallOptimality O p (qs i)) / (k : ℝ) := by
  rw [avgOverallOptimality_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- Average Overall Comparability ($AKC = k^{-1} \sum_{i=1}^k KC_i$) of a primary algorithm `p`
compared against `k` alternative algorithms `qs`. -/
noncomputable def avgOverallComparability {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun i ↦ overallComparability O p (qs i)

/-- Evaluation lemma for `avgOverallComparability`. -/
@[simp, grind =]
lemma avgOverallComparability_apply {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgOverallComparability O p qs =
      ProbabilityTheory.sampleMean fun i ↦ overallComparability O p (qs i) := by
  rfl

/-- Sum-over-count formula for `avgOverallComparability`. -/
lemma avgOverallComparability_eq_div {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgOverallComparability O p qs =
      (∑ i : Fin k, overallComparability O p (qs i)) / (k : ℝ) := by
  rw [avgOverallComparability_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- Average Overall Together ($AKT = k^{-1} \sum_{i=1}^k KT_i$) of a primary algorithm `p`
compared against `k` alternative algorithms `qs`. -/
noncomputable def avgOverallTogether {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun i ↦ overallTogether O p (qs i)

/-- Evaluation lemma for `avgOverallTogether`. -/
@[simp, grind =]
lemma avgOverallTogether_apply {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgOverallTogether O p qs =
      ProbabilityTheory.sampleMean fun i ↦ overallTogether O p (qs i) := by
  rfl

/-- Sum-over-count formula for `avgOverallTogether`. -/
lemma avgOverallTogether_eq_div {n k : ℕ} [NeZero n] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    avgOverallTogether O p qs = (∑ i : Fin k, overallTogether O p (qs i)) / (k : ℝ) := by
  rw [avgOverallTogether_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- Combined range theorem for the five multi-algorithm average measures (`ADO`, `ADC`, `AKO`,
`AKC`, `AKT`) when comparing against `k ≥ 1` alternatives. -/
theorem multiAlgorithm_score_ranges {n k : ℕ} [NeZero n] [NeZero k] (O : ℝ) (p : Fin n → ℝ)
    (qs : Fin k → Fin n → ℝ) :
    (-1 < avgDirectOptimality O p qs ∧ avgDirectOptimality O p qs < 3 / 2) ∧
      (0 ≤ avgDirectComparability O p qs ∧ avgDirectComparability O p qs < 3 / 2) ∧
      (-1 ≤ avgOverallOptimality O p qs ∧ avgOverallOptimality O p qs ≤ 1) ∧
      (-1 ≤ avgOverallComparability O p qs ∧ avgOverallComparability O p qs ≤ 1) ∧
      (0 ≤ avgOverallTogether O p qs ∧ avgOverallTogether O p qs ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sampleMean_mem_Ioo (fun i ↦ directOptimality_mem_Ioo O p (qs i))
  · exact sampleMean_mem_Ico (fun i ↦ directComparability_mem_Ico O p (qs i))
  · exact sampleMean_mem_Icc (fun i ↦ overallOptimality_mem_Icc O p (qs i))
  · exact sampleMean_mem_Icc (fun i ↦ overallComparability_mem_Icc O p (qs i))
  · exact sampleMean_mem_Icc (fun i ↦ overallTogether_mem_Icc O p (qs i))

end MultiAlgorithm

/-! ### Section 3.2.1: Problem-Wise Ranking (`PDO`..`PKT`) -/

section ProblemWiseRanking

/-- Problem-wise Direct Optimality ($PDO = (k \cdot d)^{-1} \sum_{i=1}^k \sum_{j=1}^d DO_{ij}$)
averaging across `k` alternatives and `d` dimensions. -/
noncomputable def probDirectOptimality {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
    directOptimality (O ij.2) (p ij.2) (qs ij.1 ij.2)

/-- Evaluation lemma for `probDirectOptimality`. -/
@[simp, grind =]
lemma probDirectOptimality_apply {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probDirectOptimality O p qs =
      ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
        directOptimality (O ij.2) (p ij.2) (qs ij.1 ij.2) := by
  rfl

/-- Double-sum formula for `probDirectOptimality`. -/
lemma probDirectOptimality_eq_div {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probDirectOptimality O p qs =
      (∑ i : Fin k, ∑ j : Fin d, directOptimality (O j) (p j) (qs i j)) / ((k * d : ℕ) : ℝ) := by
  rw [probDirectOptimality_apply, ProbabilityTheory.sampleMean_apply, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Hierarchical identity equating `PDO` to the dimensionwise average of `ADO`. -/
theorem probDirectOptimality_eq_sampleMean_avg {n k d : ℕ} [NeZero n]
    (O : Fin d → ℝ) (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probDirectOptimality O p qs =
      ProbabilityTheory.sampleMean fun j ↦ avgDirectOptimality (O j) (p j) (fun i ↦ qs i j) := by
  rw [probDirectOptimality_eq_div, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  simp_rw [avgDirectOptimality_eq_div]
  rw [Finset.sum_comm, ← Finset.sum_div, div_div]
  push_cast
  ring

/-- Problem-wise Direct Comparability ($PDC = (k \cdot d)^{-1} \sum_{i=1}^k \sum_{j=1}^d
DC_{ij}$) averaging across `k` alternatives and `d` dimensions. -/
noncomputable def probDirectComparability {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
    directComparability (O ij.2) (p ij.2) (qs ij.1 ij.2)

/-- Evaluation lemma for `probDirectComparability`. -/
@[simp, grind =]
lemma probDirectComparability_apply {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probDirectComparability O p qs =
      ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
        directComparability (O ij.2) (p ij.2) (qs ij.1 ij.2) := by
  rfl

/-- Double-sum formula for `probDirectComparability`. -/
lemma probDirectComparability_eq_div {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probDirectComparability O p qs =
      (∑ i : Fin k, ∑ j : Fin d, directComparability (O j) (p j) (qs i j)) /
        ((k * d : ℕ) : ℝ) := by
  rw [probDirectComparability_apply, ProbabilityTheory.sampleMean_apply, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Problem-wise Overall Optimality ($PKO = (k \cdot d)^{-1} \sum_{i=1}^k \sum_{j=1}^d KO_{ij}$)
averaging across `k` alternatives and `d` dimensions. -/
noncomputable def probOverallOptimality {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
    overallOptimality (O ij.2) (p ij.2) (qs ij.1 ij.2)

/-- Evaluation lemma for `probOverallOptimality`. -/
@[simp, grind =]
lemma probOverallOptimality_apply {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probOverallOptimality O p qs =
      ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
        overallOptimality (O ij.2) (p ij.2) (qs ij.1 ij.2) := by
  rfl

/-- Double-sum formula for `probOverallOptimality`. -/
lemma probOverallOptimality_eq_div {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probOverallOptimality O p qs =
      (∑ i : Fin k, ∑ j : Fin d, overallOptimality (O j) (p j) (qs i j)) /
        ((k * d : ℕ) : ℝ) := by
  rw [probOverallOptimality_apply, ProbabilityTheory.sampleMean_apply, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Problem-wise Overall Comparability ($PKC = (k \cdot d)^{-1} \sum_{i=1}^k \sum_{j=1}^d
KC_{ij}$) averaging across `k` alternatives and `d` dimensions. -/
noncomputable def probOverallComparability {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
    overallComparability (O ij.2) (p ij.2) (qs ij.1 ij.2)

/-- Evaluation lemma for `probOverallComparability`. -/
@[simp, grind =]
lemma probOverallComparability_apply {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probOverallComparability O p qs =
      ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
        overallComparability (O ij.2) (p ij.2) (qs ij.1 ij.2) := by
  rfl

/-- Double-sum formula for `probOverallComparability`. -/
lemma probOverallComparability_eq_div {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probOverallComparability O p qs =
      (∑ i : Fin k, ∑ j : Fin d, overallComparability (O j) (p j) (qs i j)) /
        ((k * d : ℕ) : ℝ) := by
  rw [probOverallComparability_apply, ProbabilityTheory.sampleMean_apply, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Problem-wise Overall Together ($PKT = (k \cdot d)^{-1} \sum_{i=1}^k \sum_{j=1}^d KT_{ij}$)
averaging across `k` alternatives and `d` dimensions. -/
noncomputable def probOverallTogether {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
    overallTogether (O ij.2) (p ij.2) (qs ij.1 ij.2)

/-- Evaluation lemma for `probOverallTogether`. -/
@[simp, grind =]
lemma probOverallTogether_apply {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probOverallTogether O p qs =
      ProbabilityTheory.sampleMean fun ij : Fin k × Fin d ↦
        overallTogether (O ij.2) (p ij.2) (qs ij.1 ij.2) := by
  rfl

/-- Double-sum formula for `probOverallTogether`. -/
lemma probOverallTogether_eq_div {n k d : ℕ} [NeZero n] (O : Fin d → ℝ)
    (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    probOverallTogether O p qs =
      (∑ i : Fin k, ∑ j : Fin d, overallTogether (O j) (p j) (qs i j)) / ((k * d : ℕ) : ℝ) := by
  rw [probOverallTogether_apply, ProbabilityTheory.sampleMean_apply, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Combined range theorem for the five problem-wise ranking measures (`PDO`, `PDC`, `PKO`,
`PKC`, `PKT`) over `k ≥ 1` alternatives and `d ≥ 1` dimensions. -/
theorem problemWise_ranking_ranges {n k d : ℕ} [NeZero n] [NeZero k] [NeZero d]
    (O : Fin d → ℝ) (p : Fin d → Fin n → ℝ) (qs : Fin k → Fin d → Fin n → ℝ) :
    (-1 < probDirectOptimality O p qs ∧ probDirectOptimality O p qs < 3 / 2) ∧
      (0 ≤ probDirectComparability O p qs ∧ probDirectComparability O p qs < 3 / 2) ∧
      (-1 ≤ probOverallOptimality O p qs ∧ probOverallOptimality O p qs ≤ 1) ∧
      (-1 ≤ probOverallComparability O p qs ∧ probOverallComparability O p qs ≤ 1) ∧
      (0 ≤ probOverallTogether O p qs ∧ probOverallTogether O p qs ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sampleMean_mem_Ioo (fun ij ↦ directOptimality_mem_Ioo (O ij.2) (p ij.2) (qs ij.1 ij.2))
  · exact sampleMean_mem_Ico (fun ij ↦ directComparability_mem_Ico (O ij.2) (p ij.2) (qs ij.1 ij.2))
  · exact sampleMean_mem_Icc (fun ij ↦ overallOptimality_mem_Icc (O ij.2) (p ij.2) (qs ij.1 ij.2))
  · exact sampleMean_mem_Icc
      (fun ij ↦ overallComparability_mem_Icc (O ij.2) (p ij.2) (qs ij.1 ij.2))
  · exact sampleMean_mem_Icc (fun ij ↦ overallTogether_mem_Icc (O ij.2) (p ij.2) (qs ij.1 ij.2))

end ProblemWiseRanking

/-! ### Section 3.2.2: Overall Ranking (`ODO`..`OKT`) -/

section OverallRanking

/-- Overall Direct Optimality ($ODO = (k \cdot d \cdot m)^{-1} \sum_{i=1}^k \sum_{j=1}^d
\sum_{l=1}^m DO_{ijl}$) averaging across `k` alternatives, `d` dimensions, and `m` problems. -/
noncomputable def overallRankDirectOptimality {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
    directOptimality (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1)

/-- Evaluation lemma for `overallRankDirectOptimality`. -/
@[simp, grind =]
lemma overallRankDirectOptimality_apply {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankDirectOptimality O p qs =
      ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
        directOptimality (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1) := by
  rfl

/-- Triple-sum formula for `overallRankDirectOptimality`. -/
lemma overallRankDirectOptimality_eq_div {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankDirectOptimality O p qs =
      (∑ i : Fin k, ∑ j : Fin d, ∑ l : Fin m, directOptimality (O l j) (p l j) (qs i l j)) /
        ((k * d * m : ℕ) : ℝ) := by
  rw [overallRankDirectOptimality_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← mul_assoc]

/-- Hierarchical identity equating `ODO` to the problemwise average of `PDO`. -/
theorem overallRankDirectOptimality_eq_sampleMean_prob {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankDirectOptimality O p qs =
      ProbabilityTheory.sampleMean fun l ↦
        probDirectOptimality (O l) (p l) (fun i j ↦ qs i l j) := by
  rw [overallRankDirectOptimality_eq_div, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  simp_rw [probDirectOptimality_eq_div]
  have hsum :
      ∑ l : Fin m, ∑ i : Fin k, ∑ j : Fin d, directOptimality (O l j) (p l j) (qs i l j) =
        ∑ i : Fin k, ∑ j : Fin d, ∑ l : Fin m, directOptimality (O l j) (p l j) (qs i l j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_comm
  rw [← Finset.sum_div, hsum, div_div]
  push_cast
  ring

/-- Overall Direct Comparability ($ODC = (k \cdot d \cdot m)^{-1} \sum_{i=1}^k \sum_{j=1}^d
\sum_{l=1}^m DC_{ijl}$) averaging across `k` alternatives, `d` dimensions, and `m` problems. -/
noncomputable def overallRankDirectComparability {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
    directComparability (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1)

/-- Evaluation lemma for `overallRankDirectComparability`. -/
@[simp, grind =]
lemma overallRankDirectComparability_apply {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankDirectComparability O p qs =
      ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
        directComparability (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1) := by
  rfl

/-- Triple-sum formula for `overallRankDirectComparability`. -/
lemma overallRankDirectComparability_eq_div {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankDirectComparability O p qs =
      (∑ i : Fin k, ∑ j : Fin d, ∑ l : Fin m, directComparability (O l j) (p l j) (qs i l j)) /
        ((k * d * m : ℕ) : ℝ) := by
  rw [overallRankDirectComparability_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← mul_assoc]

/-- Overall Rank Overall Optimality ($OKO = (k \cdot d \cdot m)^{-1} \sum_{i=1}^k \sum_{j=1}^d
\sum_{l=1}^m KO_{ijl}$) averaging across `k` alternatives, `d` dimensions, and `m` problems. -/
noncomputable def overallRankOverallOptimality {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
    overallOptimality (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1)

/-- Evaluation lemma for `overallRankOverallOptimality`. -/
@[simp, grind =]
lemma overallRankOverallOptimality_apply {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankOverallOptimality O p qs =
      ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
        overallOptimality (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1) := by
  rfl

/-- Triple-sum formula for `overallRankOverallOptimality`. -/
lemma overallRankOverallOptimality_eq_div {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankOverallOptimality O p qs =
      (∑ i : Fin k, ∑ j : Fin d, ∑ l : Fin m, overallOptimality (O l j) (p l j) (qs i l j)) /
        ((k * d * m : ℕ) : ℝ) := by
  rw [overallRankOverallOptimality_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← mul_assoc]

/-- Overall Rank Overall Comparability ($OKC = (k \cdot d \cdot m)^{-1} \sum_{i=1}^k \sum_{j=1}^d
\sum_{l=1}^m KC_{ijl}$) averaging across `k` alternatives, `d` dimensions, and `m` problems. -/
noncomputable def overallRankOverallComparability {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
    overallComparability (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1)

/-- Evaluation lemma for `overallRankOverallComparability`. -/
@[simp, grind =]
lemma overallRankOverallComparability_apply {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankOverallComparability O p qs =
      ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
        overallComparability (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1)
          (qs ijl.1 ijl.2.2 ijl.2.1) := by
  rfl

/-- Triple-sum formula for `overallRankOverallComparability`. -/
lemma overallRankOverallComparability_eq_div {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankOverallComparability O p qs =
      (∑ i : Fin k, ∑ j : Fin d, ∑ l : Fin m,
          overallComparability (O l j) (p l j) (qs i l j)) /
        ((k * d * m : ℕ) : ℝ) := by
  rw [overallRankOverallComparability_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← mul_assoc]

/-- Overall Rank Overall Together ($OKT = (k \cdot d \cdot m)^{-1} \sum_{i=1}^k \sum_{j=1}^d
\sum_{l=1}^m KT_{ijl}$) averaging across `k` alternatives, `d` dimensions, and `m` problems. -/
noncomputable def overallRankOverallTogether {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
    overallTogether (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1)

/-- Evaluation lemma for `overallRankOverallTogether`. -/
@[simp, grind =]
lemma overallRankOverallTogether_apply {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankOverallTogether O p qs =
      ProbabilityTheory.sampleMean fun ijl : Fin k × Fin d × Fin m ↦
        overallTogether (O ijl.2.2 ijl.2.1) (p ijl.2.2 ijl.2.1) (qs ijl.1 ijl.2.2 ijl.2.1) := by
  rfl

/-- Triple-sum formula for `overallRankOverallTogether`. -/
lemma overallRankOverallTogether_eq_div {n k d m : ℕ} [NeZero n]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    overallRankOverallTogether O p qs =
      (∑ i : Fin k, ∑ j : Fin d, ∑ l : Fin m, overallTogether (O l j) (p l j) (qs i l j)) /
        ((k * d * m : ℕ) : ℝ) := by
  rw [overallRankOverallTogether_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← mul_assoc]

/-- Combined range theorem for the five overall ranking measures (`ODO`, `ODC`, `OKO`, `OKC`,
`OKT`) over `k ≥ 1` alternatives, `d ≥ 1` dimensions, and `m ≥ 1` problems. -/
theorem overall_ranking_ranges {n k d m : ℕ} [NeZero n] [NeZero k] [NeZero d] [NeZero m]
    (O : Fin m → Fin d → ℝ) (p : Fin m → Fin d → Fin n → ℝ)
    (qs : Fin k → Fin m → Fin d → Fin n → ℝ) :
    (-1 < overallRankDirectOptimality O p qs ∧ overallRankDirectOptimality O p qs < 3 / 2) ∧
      (0 ≤ overallRankDirectComparability O p qs ∧
        overallRankDirectComparability O p qs < 3 / 2) ∧
      (-1 ≤ overallRankOverallOptimality O p qs ∧ overallRankOverallOptimality O p qs ≤ 1) ∧
      (-1 ≤ overallRankOverallComparability O p qs ∧
        overallRankOverallComparability O p qs ≤ 1) ∧
      (0 ≤ overallRankOverallTogether O p qs ∧ overallRankOverallTogether O p qs ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sampleMean_mem_Ioo fun x ↦
      directOptimality_mem_Ioo (O x.2.2 x.2.1) (p x.2.2 x.2.1) (qs x.1 x.2.2 x.2.1)
  · exact sampleMean_mem_Ico fun x ↦
      directComparability_mem_Ico (O x.2.2 x.2.1) (p x.2.2 x.2.1) (qs x.1 x.2.2 x.2.1)
  · exact sampleMean_mem_Icc fun x ↦
      overallOptimality_mem_Icc (O x.2.2 x.2.1) (p x.2.2 x.2.1) (qs x.1 x.2.2 x.2.1)
  · exact sampleMean_mem_Icc fun x ↦
      overallComparability_mem_Icc (O x.2.2 x.2.1) (p x.2.2 x.2.1) (qs x.1 x.2.2 x.2.1)
  · exact sampleMean_mem_Icc fun x ↦
      overallTogether_mem_Icc (O x.2.2 x.2.1) (p x.2.2 x.2.1) (qs x.1 x.2.2 x.2.1)

end OverallRanking

end Papers.arxiv_2212_00671

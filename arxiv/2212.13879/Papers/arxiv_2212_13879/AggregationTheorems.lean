module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Liang, Teng Huang, Yi He, Song Deng,
   Di Wu, and Xin Luo, "Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data
   Prediction", arXiv:2212.13879 (v1), https://arxiv.org/abs/2212.13879.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2212_13879.AdaptiveEnsemble

/-!
# Evaluation Metrics and Multi-Metric Ensemble Aggregation Theorems

This module formalizes the masked evaluation metrics (`RMSE` and `MAE` from Section 4.1,
Equations (9)–(10) of `Experiment.tex`) and the theoretical ensemble error decomposition and
accuracy bounds supporting the Multi-Metric AutoRec (`MMA`) ensemble (`arXiv:2212.13879v1`).

## Main declarations

- **Masked evaluation metrics (`RMSE` and `MAE`, Equations (9)–(10))**:
  - `Papers.arxiv_2212_13879.maskedMSE`, `Papers.arxiv_2212_13879.maskedMSE_def`,
    `Papers.arxiv_2212_13879.maskedMSE_nonneg`, `Papers.arxiv_2212_13879.maskedMSE_eq_zero_iff`
  - `Papers.arxiv_2212_13879.maskedRMSE`, `Papers.arxiv_2212_13879.maskedRMSE_def`,
    `Papers.arxiv_2212_13879.maskedRMSE_nonneg`, `Papers.arxiv_2212_13879.maskedRMSE_sq`,
    `Papers.arxiv_2212_13879.maskedRMSE_eq_zero_iff`,
    `Papers.arxiv_2212_13879.maskedRMSE_eq_separateLoss`
  - `Papers.arxiv_2212_13879.maskedMAE`, `Papers.arxiv_2212_13879.maskedMAE_def`,
    `Papers.arxiv_2212_13879.maskedMAE_nonneg`, `Papers.arxiv_2212_13879.maskedMAE_eq_zero_iff`
  - `Papers.arxiv_2212_13879.maskedMAE_le_maskedRMSE`
- **Ensemble ambiguity / diversity decomposition and performance improvement**:
  - `Papers.arxiv_2212_13879.ensembleDiversity`, `Papers.arxiv_2212_13879.ensembleDiversity_def`,
    `ensembleDiversity_nonneg`, `ensembleDiversity_pos_iff`
  - `Papers.arxiv_2212_13879.maskedMSE_mmaPrediction_eq`,
    `Papers.arxiv_2212_13879.maskedMSE_mmaPrediction_le_weighted_avg`,
    `Papers.arxiv_2212_13879.maskedMSE_mmaPrediction_lt_weighted_avg_of_diversity_pos`
  - `Papers.arxiv_2212_13879.maskedMAE_mmaPrediction_le_weighted_avg`,
    `Papers.arxiv_2212_13879.maskedRMSE_mmaPrediction_le_weighted_avg`,
    `Papers.arxiv_2212_13879.maskedRMSE_mmaPrediction_lt_of_equal_base_rmse`

## Source correspondence

- `Experiment.tex`, Section 4.1:
  - Equation (9) (`RMSE`, lines 75–78): `maskedRMSE`, `maskedMSE`,
    `maskedRMSE_eq_separateLoss`.
  - Equation (10) (`MAE`, lines 80–83): `maskedMAE`, `maskedMAE_le_maskedRMSE`.
- `The_proposed_MMA_Model.tex`, Section 3.2 (line 58) &
  `Introduction.tex` (line 18):
  - Diversity-driven ensemble error reduction: `ensembleDiversity`,
    `maskedMSE_mmaPrediction_eq`, `ensembleDiversity_pos_iff`,
    `maskedMSE_mmaPrediction_lt_weighted_avg_of_diversity_pos`,
    `maskedRMSE_mmaPrediction_le_weighted_avg`, `maskedMAE_mmaPrediction_le_weighted_avg`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13879

/-! ### Masked Evaluation Metrics (`MSE`, `RMSE`, and `MAE`, Eqs. (9)–(10)) -/

section EvaluationMetrics

/-- Masked mean squared error
`MSE = (∑_{j,k} ((x_{j,k} - xHat_{j,k}) * m_{j,k})^2) / supportCount` over `supportCount`
entries. -/
noncomputable def maskedMSE {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ)
    (supportCount : ℕ) : ℝ :=
  maskedL2SqDataLoss X Xhat M / (supportCount : ℝ)

/-- Definitional expansion of `MultiMetricAutoRec.maskedMSE`. -/
theorem maskedMSE_def {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    maskedMSE X Xhat M supportCount = maskedL2SqDataLoss X Xhat M / (supportCount : ℝ) := rfl

/-- Nonnegativity of `maskedMSE`. -/
theorem maskedMSE_nonneg {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    0 ≤ maskedMSE X Xhat M supportCount :=
  div_nonneg (maskedL2SqDataLoss_nonneg X Xhat M) (Nat.cast_nonneg _)

/-- Zero characterization for `maskedMSE` when `0 < supportCount` and `M` is a binary mask. -/
theorem maskedMSE_eq_zero_iff {m n : ℕ} (X Xhat : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M)
    {supportCount : ℕ} (hsup : 0 < supportCount) :
    maskedMSE X Xhat M supportCount = 0 ↔ ∀ j k, M j k = 1 → Xhat j k = X j k := by
  have hpos : (0 : ℝ) < (supportCount : ℝ) := Nat.cast_pos.mpr hsup
  rw [maskedMSE_def, div_eq_zero_iff, or_iff_left hpos.ne',
    maskedL2SqDataLoss_eq_zero_iff X Xhat hM]

/-- Masked root mean square error `RMSE = √(maskedMSE X Xhat M supportCount)`. -/
noncomputable def maskedRMSE {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ)
    (supportCount : ℕ) : ℝ :=
  Real.sqrt (maskedMSE X Xhat M supportCount)

/-- Definitional expansion of `MultiMetricAutoRec.maskedRMSE`. -/
theorem maskedRMSE_def {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    maskedRMSE X Xhat M supportCount = Real.sqrt (maskedMSE X Xhat M supportCount) := rfl

/-- Nonnegativity of `maskedRMSE`. -/
theorem maskedRMSE_nonneg {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    0 ≤ maskedRMSE X Xhat M supportCount :=
  Real.sqrt_nonneg _

/-- Squaring `maskedRMSE` recovers `maskedMSE`. -/
theorem maskedRMSE_sq {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    (maskedRMSE X Xhat M supportCount) ^ 2 = maskedMSE X Xhat M supportCount :=
  Real.sq_sqrt (maskedMSE_nonneg X Xhat M supportCount)

/-- Zero characterization for `maskedRMSE` when `0 < supportCount` and `M` is a binary mask. -/
theorem maskedRMSE_eq_zero_iff {m n : ℕ} (X Xhat : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M)
    {supportCount : ℕ} (hsup : 0 < supportCount) :
    maskedRMSE X Xhat M supportCount = 0 ↔ ∀ j k, M j k = 1 → Xhat j k = X j k := by
  rw [maskedRMSE_def, Real.sqrt_eq_zero (maskedMSE_nonneg X Xhat M supportCount),
    maskedMSE_eq_zero_iff X Xhat hM hsup]

/-- When `supportCount = matrixL0Norm X`, `maskedRMSE` coincides with `separateLoss`. -/
theorem maskedRMSE_eq_separateLoss {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    maskedRMSE X Xhat M (matrixL0Norm X) = separateLoss X Xhat M := rfl

/-- Masked mean absolute error
`MAE = (∑_{j,k} |(x_{j,k} - xHat_{j,k}) * m_{j,k}|) / supportCount` over `supportCount` entries. -/
noncomputable def maskedMAE {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ)
    (supportCount : ℕ) : ℝ :=
  maskedL1DataLoss X Xhat M / (supportCount : ℝ)

/-- Definitional expansion of `MultiMetricAutoRec.maskedMAE`. -/
theorem maskedMAE_def {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    maskedMAE X Xhat M supportCount = maskedL1DataLoss X Xhat M / (supportCount : ℝ) := rfl

/-- Nonnegativity of `maskedMAE`. -/
theorem maskedMAE_nonneg {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    0 ≤ maskedMAE X Xhat M supportCount :=
  div_nonneg (maskedL1DataLoss_nonneg X Xhat M) (Nat.cast_nonneg _)

/-- Zero characterization for `maskedMAE` when `0 < supportCount` and `M` is a binary mask. -/
theorem maskedMAE_eq_zero_iff {m n : ℕ} (X Xhat : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M)
    {supportCount : ℕ} (hsup : 0 < supportCount) :
    maskedMAE X Xhat M supportCount = 0 ↔ ∀ j k, M j k = 1 → Xhat j k = X j k := by
  have hpos : (0 : ℝ) < (supportCount : ℝ) := Nat.cast_pos.mpr hsup
  rw [maskedMAE_def, div_eq_zero_iff, or_iff_left hpos.ne',
    maskedL1DataLoss_eq_zero_iff X Xhat hM]

/-- Fundamental metric inequality `MAE ≤ RMSE`: for any binary observation mask `M` with
`(matrixL0Norm M : ℝ) ≤ (supportCount : ℝ)`, `maskedMAE X Xhat M supportCount` is at most
`maskedRMSE X Xhat M supportCount`. -/
theorem maskedMAE_le_maskedRMSE {m n : ℕ} (X Xhat : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M)
    {supportCount : ℕ} (hsup : (matrixL0Norm M : ℝ) ≤ (supportCount : ℝ)) :
    maskedMAE X Xhat M supportCount ≤ maskedRMSE X Xhat M supportCount := by
  classical
  by_cases hzero : supportCount = 0
  · subst hzero
    simp only [maskedMAE_def, CharP.cast_eq_zero, div_zero]
    exact maskedRMSE_nonneg X Xhat M 0
  have hpos : (0 : ℝ) < (supportCount : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  let S : Finset (Fin m × Fin n) := Finset.univ.filter fun p : Fin m × Fin n ↦ M p.1 p.2 ≠ 0
  have hsumM : (∑ p : Fin m × Fin n, M p.1 p.2) = ∑ j : Fin m, ∑ k : Fin n, M j k :=
    Fintype.sum_prod_type' (fun j k ↦ M j k)
  have hcard : (S.card : ℝ) = (matrixL0Norm M : ℝ) := by
    rw [matrixL0Norm_isBinaryMask_eq_sum hM, ← hsumM, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases hM p.1 p.2 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsumL1 :
      (∑ p : Fin m × Fin n, |(X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2|) =
        ∑ j : Fin m, ∑ k : Fin n, |(X j k - Xhat j k) * M j k| :=
    Fintype.sum_prod_type' (fun j k ↦ |(X j k - Xhat j k) * M j k|)
  have hsumL2 :
      (∑ p : Fin m × Fin n, ((X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2) ^ 2) =
        ∑ j : Fin m, ∑ k : Fin n, ((X j k - Xhat j k) * M j k) ^ 2 :=
    Fintype.sum_prod_type' (fun j k ↦ ((X j k - Xhat j k) * M j k) ^ 2)
  have hl1 :
      maskedL1DataLoss X Xhat M =
        ∑ p ∈ S, |(X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2| := by
    rw [maskedL1DataLoss_eq_double_sum, ← hsumL1,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin n ↦ M p.1 p.2 ≠ 0)]
    have hrest :
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin n ↦ ¬ M p.1 p.2 ≠ 0),
          |(X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2|) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp0 : M p.1 p.2 = 0 := not_not.mp (Finset.mem_filter.mp hp).2
      simp [hp0]
    rw [hrest, add_zero]
  have hl2 :
      maskedL2SqDataLoss X Xhat M =
        ∑ p ∈ S, ((X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2) ^ 2 := by
    rw [maskedL2SqDataLoss_eq_double_sum, ← hsumL2,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin n ↦ M p.1 p.2 ≠ 0)]
    have hrest :
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin n ↦ ¬ M p.1 p.2 ≠ 0),
          ((X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp0 : M p.1 p.2 = 0 := not_not.mp (Finset.mem_filter.mp hp).2
      simp [hp0]
    rw [hrest, add_zero]
  have hcs :
      (maskedL1DataLoss X Xhat M) ^ 2 ≤ (supportCount : ℝ) * maskedL2SqDataLoss X Xhat M := by
    rw [hl1, hl2]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
      (fun p ↦ |(X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    have habs :
        ∑ p ∈ S, |(X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2| ^ 2 =
          ∑ p ∈ S, ((X p.1 p.2 - Xhat p.1 p.2) * M p.1 p.2) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ sq_abs _
    rw [habs, hcard] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right hsup (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hmse :
      (maskedMAE X Xhat M supportCount) ^ 2 ≤ maskedMSE X Xhat M supportCount := by
    rw [maskedMAE_def, maskedMSE_def, div_pow, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    calc (maskedL1DataLoss X Xhat M) ^ 2 * (supportCount : ℝ)
        ≤ ((supportCount : ℝ) * maskedL2SqDataLoss X Xhat M) * (supportCount : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hpos.le
      _ = maskedL2SqDataLoss X Xhat M * (supportCount : ℝ) ^ 2 := by ring
  rw [maskedRMSE_def, ← Real.sqrt_sq (maskedMAE_nonneg X Xhat M supportCount)]
  exact Real.sqrt_le_sqrt hmse

end EvaluationMetrics

/-! ### Ensemble Diversity Decomposition and Performance Improvement Theorems -/

section EnsembleAggregation

private lemma sum_weighted_double_sum {m n : ℕ} (w : Fin 4 → ℝ)
    (F : Fin 4 → Fin m → Fin n → ℝ) :
    (∑ j : Fin m, ∑ k : Fin n, ∑ t : Fin 4, w t * F t j k) =
      ∑ t : Fin 4, w t * (∑ j : Fin m, ∑ k : Fin n, F t j k) := by
  calc (∑ j : Fin m, ∑ k : Fin n, ∑ t : Fin 4, w t * F t j k)
      = ∑ j : Fin m, ∑ t : Fin 4, ∑ k : Fin n, w t * F t j k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t : Fin 4, ∑ j : Fin m, ∑ k : Fin n, w t * F t j k := Finset.sum_comm
    _ = ∑ t : Fin 4, w t * (∑ j : Fin m, ∑ k : Fin n, F t j k) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp_rw [← Finset.mul_sum]

private lemma weighted_sub_mmaPrediction {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : ∑ t : Fin 4, w t = 1) (X : Matrix (Fin m) (Fin n) ℝ)
    (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin m) (k : Fin n) :
    (X j k - mmaPrediction w xHat j k) * M j k =
      ∑ t : Fin 4, w t * ((X j k - xHat t j k) * M j k) := by
  rw [mmaPrediction_apply]
  have h1 : X j k * M j k = ∑ t : Fin 4, w t * (X j k * M j k) := by
    rw [← Finset.sum_mul, hw, one_mul]
  have h2 : (∑ t : Fin 4, w t * xHat t j k) * M j k =
      ∑ t : Fin 4, w t * (xHat t j k * M j k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ mul_assoc _ _ _
  rw [sub_mul, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Weighted ensemble diversity (ambiguity)
`∑_{t=1}^4 w_t * maskedMSE (mmaPrediction w xHat) (xHat t) M supportCount`
measuring disagreement among the four base models relative to the combined prediction. -/
noncomputable def ensembleDiversity {m n : ℕ} (w : Fin 4 → ℝ)
    (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) : ℝ :=
  ∑ t : Fin 4, w t * maskedMSE (mmaPrediction w xHat) (xHat t) M supportCount

/-- Definitional expansion of `MultiMetricAutoRec.ensembleDiversity`. -/
theorem ensembleDiversity_def {m n : ℕ} (w : Fin 4 → ℝ)
    (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    ensembleDiversity w xHat M supportCount =
      ∑ t : Fin 4, w t * maskedMSE (mmaPrediction w xHat) (xHat t) M supportCount := rfl

/-- Nonnegativity of `ensembleDiversity` for any simplex weight `w` on `Fin 4`. -/
theorem ensembleDiversity_nonneg {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn w)
    (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    0 ≤ ensembleDiversity w xHat M supportCount :=
  Finset.sum_nonneg fun t _ ↦
    mul_nonneg (hw.1 t (Finset.mem_univ t)) (maskedMSE_nonneg _ _ _ _)

/-- Exact Krogh–Vedelsby error decomposition for `MMA`:
for any affine weight vector `w` summing to `1`,
`maskedMSE X (mmaPrediction w xHat) M supportCount` equals
`(∑ t, w t * maskedMSE X (xHat t) M supportCount) - ensembleDiversity w xHat M supportCount`. -/
theorem maskedMSE_mmaPrediction_eq {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : ∑ t : Fin 4, w t = 1)
    (X : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    maskedMSE X (mmaPrediction w xHat) M supportCount =
      (∑ t : Fin 4, w t * maskedMSE X (xHat t) M supportCount) -
        ensembleDiversity w xHat M supportCount := by
  have hpoint : ∀ j k,
      ((X j k - mmaPrediction w xHat j k) * M j k) ^ 2 =
        (∑ t : Fin 4, w t * ((X j k - xHat t j k) * M j k) ^ 2) -
          ∑ t : Fin 4, w t * ((mmaPrediction w xHat j k - xHat t j k) * M j k) ^ 2 := by
    intro j k
    set xBar : ℝ := mmaPrediction w xHat j k
    have hsum_diff :
        ∑ t : Fin 4, w t * ((xBar - xHat t j k) * M j k) = 0 := by
      have h := weighted_sub_mmaPrediction hw (mmaPrediction w xHat) xHat M j k
      simpa only [sub_self, zero_mul] using h.symm
    have hident : ∀ t : Fin 4,
        w t * ((X j k - xHat t j k) * M j k) ^ 2 =
          w t * ((X j k - xBar) * M j k) ^ 2 +
            2 * ((X j k - xBar) * M j k) * (w t * ((xBar - xHat t j k) * M j k)) +
            w t * ((xBar - xHat t j k) * M j k) ^ 2 := fun t ↦ by ring
    simp_rw [hident, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, one_mul,
      hsum_diff, mul_zero, add_zero, add_sub_cancel_right]
  have hl2 :
      maskedL2SqDataLoss X (mmaPrediction w xHat) M =
        (∑ t : Fin 4, w t * maskedL2SqDataLoss X (xHat t) M) -
          ∑ t : Fin 4, w t * maskedL2SqDataLoss (mmaPrediction w xHat) (xHat t) M := by
    rw [maskedL2SqDataLoss_eq_double_sum]
    simp_rw [hpoint, Finset.sum_sub_distrib,
      sum_weighted_double_sum w fun t j k ↦ ((X j k - xHat t j k) * M j k) ^ 2,
      sum_weighted_double_sum w fun t j k ↦ ((mmaPrediction w xHat j k - xHat t j k) * M j k) ^ 2,
      ← maskedL2SqDataLoss_eq_double_sum]
  rw [maskedMSE_def, ensembleDiversity_def, hl2, sub_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [maskedMSE_def, mul_div_assoc]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [maskedMSE_def, mul_div_assoc]

/-- Ensemble MSE upper bound: for any simplex weight `w` on `Fin 4`, the ensemble MSE never
exceeds the `w`-weighted average of the base models' MSEs. -/
theorem maskedMSE_mmaPrediction_le_weighted_avg {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn w)
    (X : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    maskedMSE X (mmaPrediction w xHat) M supportCount ≤
      ∑ t : Fin 4, w t * maskedMSE X (xHat t) M supportCount := by
  rw [maskedMSE_mmaPrediction_eq hw.2 X xHat M supportCount]
  exact sub_le_self _ (ensembleDiversity_nonneg hw xHat M supportCount)

/-- Strict MSE improvement under positive diversity: whenever `ensembleDiversity > 0`, the MMA
ensemble achieves strictly smaller MSE than the weighted average of its base models. -/
theorem maskedMSE_mmaPrediction_lt_weighted_avg_of_diversity_pos {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : ∑ t : Fin 4, w t = 1)
    (X : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ)
    (hdiv : 0 < ensembleDiversity w xHat M supportCount) :
    maskedMSE X (mmaPrediction w xHat) M supportCount <
      ∑ t : Fin 4, w t * maskedMSE X (xHat t) M supportCount := by
  rw [maskedMSE_mmaPrediction_eq hw X xHat M supportCount]
  exact sub_lt_self _ hdiv

/-- Exact characterization of strictly positive ensemble diversity: when `0 < supportCount`,
`M` is a binary mask, and every base model has strictly positive weight `0 < w t` (in particular
for `w = ensembleWeight delta al`), `0 < ensembleDiversity w xHat M supportCount` holds if and
only if some pair of base models disagrees on at least one observed entry `M j k = 1`. -/
theorem ensembleDiversity_pos_iff {m n : ℕ} {w : Fin 4 → ℝ}
    (hwpos : ∀ t : Fin 4, 0 < w t) (hwsum : ∑ t : Fin 4, w t = 1)
    (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMask M)
    {supportCount : ℕ} (hsup : 0 < supportCount) :
    0 < ensembleDiversity w xHat M supportCount ↔
      ∃ (s t : Fin 4) (j : Fin m) (k : Fin n), M j k = 1 ∧ xHat s j k ≠ xHat t j k := by
  have hw : (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn w :=
    ⟨fun t _ ↦ (hwpos t).le, hwsum⟩
  constructor
  · intro hdiv
    by_contra hno
    push Not at hno
    have hzero : ensembleDiversity w xHat M supportCount = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hmse : maskedMSE (mmaPrediction w xHat) (xHat t) M supportCount = 0 := by
        rw [maskedMSE_eq_zero_iff _ _ hM hsup]
        intro j k hjk
        have hconst : ∀ s : Fin 4, xHat s j k = xHat t j k := fun s ↦ hno s t j k hjk
        rw [mmaPrediction_apply]
        symm
        calc ∑ s : Fin 4, w s * xHat s j k
            = ∑ s : Fin 4, w s * xHat t j k := Finset.sum_congr rfl fun s _ ↦ by rw [hconst s]
          _ = xHat t j k := by rw [← Finset.sum_mul, hwsum, one_mul]
      rw [hmse, mul_zero]
    exact hdiv.ne' hzero
  · rintro ⟨s, t, j, k, hjk, hne⟩
    have hex : ∃ r : Fin 4, mmaPrediction w xHat j k ≠ xHat r j k := by
      by_cases hs : mmaPrediction w xHat j k = xHat s j k
      · exact ⟨t, fun ht ↦ hne (hs.symm.trans ht)⟩
      · exact ⟨s, hs⟩
    obtain ⟨r, hr⟩ := hex
    have hterm_pos : 0 < w r * maskedMSE (mmaPrediction w xHat) (xHat r) M supportCount := by
      refine mul_pos (hwpos r) ?_
      have hpos_sup : (0 : ℝ) < (supportCount : ℝ) := Nat.cast_pos.mpr hsup
      rw [maskedMSE_def, div_pos_iff_of_pos_right hpos_sup, maskedL2SqDataLoss_eq_double_sum]
      refine Finset.sum_pos' (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, Finset.sum_pos' (fun k' _ ↦ sq_nonneg _)
          ⟨k, Finset.mem_univ k, ?_⟩⟩
      rw [hjk, mul_one]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hr)
    rw [ensembleDiversity_def]
    exact Finset.sum_pos'
      (fun u _ ↦ mul_nonneg (hw.1 u (Finset.mem_univ u)) (maskedMSE_nonneg _ _ _ _))
      ⟨r, Finset.mem_univ r, hterm_pos⟩

/-- Ensemble `MAE` bound: for any simplex weight `w` on `Fin 4`, `maskedMAE` of
`mmaPrediction w xHat` is at most the `w`-weighted average of the base models' `MAE`s. -/
theorem maskedMAE_mmaPrediction_le_weighted_avg {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn w)
    (X : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    maskedMAE X (mmaPrediction w xHat) M supportCount ≤
      ∑ t : Fin 4, w t * maskedMAE X (xHat t) M supportCount := by
  have hl1 :
      maskedL1DataLoss X (mmaPrediction w xHat) M ≤
        ∑ t : Fin 4, w t * maskedL1DataLoss X (xHat t) M := by
    have hpt : ∀ j k,
        |(X j k - mmaPrediction w xHat j k) * M j k| ≤
          ∑ t : Fin 4, w t * |(X j k - xHat t j k) * M j k| := by
      intro j k
      rw [weighted_sub_mmaPrediction hw.2 X xHat M j k]
      calc |∑ t : Fin 4, w t * ((X j k - xHat t j k) * M j k)|
          ≤ ∑ t : Fin 4, |w t * ((X j k - xHat t j k) * M j k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t : Fin 4, w t * |(X j k - xHat t j k) * M j k| :=
            Finset.sum_congr rfl fun t _ ↦ by
              rw [abs_mul, abs_of_nonneg (hw.1 t (Finset.mem_univ t))]
    rw [maskedL1DataLoss_eq_double_sum]
    calc (∑ j : Fin m, ∑ k : Fin n, |(X j k - mmaPrediction w xHat j k) * M j k|)
        ≤ ∑ j : Fin m, ∑ k : Fin n, ∑ t : Fin 4, w t * |(X j k - xHat t j k) * M j k| :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpt j k
      _ = ∑ t : Fin 4, w t * maskedL1DataLoss X (xHat t) M := by
          rw [sum_weighted_double_sum w fun t j k ↦ |(X j k - xHat t j k) * M j k|]
          simp_rw [← maskedL1DataLoss_eq_double_sum]
  rw [maskedMAE_def]
  calc maskedL1DataLoss X (mmaPrediction w xHat) M / (supportCount : ℝ)
      ≤ (∑ t : Fin 4, w t * maskedL1DataLoss X (xHat t) M) / (supportCount : ℝ) :=
        div_le_div_of_nonneg_right hl1 (Nat.cast_nonneg _)
    _ = ∑ t : Fin 4, w t * maskedMAE X (xHat t) M supportCount := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [maskedMAE_def, mul_div_assoc]

/-- Ensemble `RMSE` Minkowski / convexity bound: for any simplex weight `w` on `Fin 4`,
`maskedRMSE X (mmaPrediction w xHat) M supportCount` is at most the `w`-weighted average of the
base models' `RMSE`s. -/
theorem maskedRMSE_mmaPrediction_le_weighted_avg {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn w)
    (X : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) :
    maskedRMSE X (mmaPrediction w xHat) M supportCount ≤
      ∑ t : Fin 4, w t * maskedRMSE X (xHat t) M supportCount := by
  by_cases hzero : supportCount = 0
  · subst hzero
    simp only [maskedRMSE_def, maskedMSE_def, CharP.cast_eq_zero, div_zero, Real.sqrt_zero,
      mul_zero, Finset.sum_const_zero, le_rfl]
  have hpos : (0 : ℝ) < (supportCount : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  let e : Fin 4 → Fin m × Fin n → ℝ := fun t p ↦ (X p.1 p.2 - xHat t p.1 p.2) * M p.1 p.2
  have hl2_base : ∀ t : Fin 4, maskedL2SqDataLoss X (xHat t) M = ∑ p : Fin m × Fin n, (e t p) ^ 2 :=
    fun t ↦ by
      have hsum :
          (∑ p : Fin m × Fin n, (e t p) ^ 2) =
            ∑ j : Fin m, ∑ k : Fin n, ((X j k - xHat t j k) * M j k) ^ 2 :=
        Fintype.sum_prod_type' (fun j k ↦ ((X j k - xHat t j k) * M j k) ^ 2)
      rw [maskedL2SqDataLoss_eq_double_sum, ← hsum]
  have hl2_ens :
      maskedL2SqDataLoss X (mmaPrediction w xHat) M =
        ∑ p : Fin m × Fin n, (∑ t : Fin 4, w t * e t p) ^ 2 := by
    have hsum :
        (∑ p : Fin m × Fin n, ((X p.1 p.2 - mmaPrediction w xHat p.1 p.2) * M p.1 p.2) ^ 2) =
          ∑ j : Fin m, ∑ k : Fin n, ((X j k - mmaPrediction w xHat j k) * M j k) ^ 2 :=
      Fintype.sum_prod_type' (fun j k ↦ ((X j k - mmaPrediction w xHat j k) * M j k) ^ 2)
    rw [maskedL2SqDataLoss_eq_double_sum, ← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [weighted_sub_mmaPrediction hw.2 X xHat M p.1 p.2]
  have hcs : ∀ s t : Fin 4,
      ∑ p : Fin m × Fin n, e s p * e t p ≤
        Real.sqrt (∑ p : Fin m × Fin n, (e s p) ^ 2) *
          Real.sqrt (∑ p : Fin m × Fin n, (e t p) ^ 2) := by
    intro s t
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
      (fun p ↦ e s p) (fun p ↦ e t p)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hnorm_sq :
      maskedL2SqDataLoss X (mmaPrediction w xHat) M ≤
        (∑ t : Fin 4, w t * Real.sqrt (maskedL2SqDataLoss X (xHat t) M)) ^ 2 := by
    rw [hl2_ens]
    have hexp :
        (∑ p : Fin m × Fin n, (∑ t : Fin 4, w t * e t p) ^ 2) =
          ∑ s : Fin 4, ∑ t : Fin 4, w s * w t * ∑ p : Fin m × Fin n, e s p * e t p := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      calc (∑ p : Fin m × Fin n, w s * e s p * (w t * e t p))
          = ∑ p : Fin m × Fin n, w s * w t * (e s p * e t p) :=
            Finset.sum_congr rfl fun p _ ↦ by ring
        _ = w s * w t * ∑ p : Fin m × Fin n, e s p * e t p :=
            (Finset.mul_sum _ _ _).symm
        _ = ∑ p : Fin m × Fin n, w s * w t * (e s p * e t p) :=
            Finset.mul_sum _ _ _
    have hrhs :
        (∑ t : Fin 4, w t * Real.sqrt (maskedL2SqDataLoss X (xHat t) M)) ^ 2 =
          ∑ s : Fin 4, ∑ t : Fin 4, w s * w t *
            (Real.sqrt (∑ p : Fin m × Fin n, (e s p) ^ 2) *
              Real.sqrt (∑ p : Fin m × Fin n, (e t p) ^ 2)) := by
      simp_rw [hl2_base, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hexp, hrhs]
    refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hcs s t)
      (mul_nonneg (hw.1 s (Finset.mem_univ s)) (hw.1 t (Finset.mem_univ t)))
  have hrhs_nonneg : 0 ≤ ∑ t : Fin 4, w t * maskedRMSE X (xHat t) M supportCount :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hw.1 t (Finset.mem_univ t)) (maskedRMSE_nonneg _ _ _ _)
  rw [maskedRMSE_def, Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  have hsqrt_div :
      (∑ t : Fin 4, w t * Real.sqrt (maskedL2SqDataLoss X (xHat t) M)) /
          Real.sqrt (supportCount : ℝ) =
        ∑ t : Fin 4, w t * maskedRMSE X (xHat t) M supportCount := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [maskedRMSE_def, maskedMSE_def, Real.sqrt_div (maskedL2SqDataLoss_nonneg _ _ _),
      mul_div_assoc]
  calc maskedMSE X (mmaPrediction w xHat) M supportCount
      = maskedL2SqDataLoss X (mmaPrediction w xHat) M / (supportCount : ℝ) := rfl
    _ ≤ (∑ t : Fin 4, w t * Real.sqrt (maskedL2SqDataLoss X (xHat t) M)) ^ 2 /
          (Real.sqrt (supportCount : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hpos.le]
        exact div_le_div_of_nonneg_right hnorm_sq hpos.le
    _ = ((∑ t : Fin 4, w t * Real.sqrt (maskedL2SqDataLoss X (xHat t) M)) /
          Real.sqrt (supportCount : ℝ)) ^ 2 := (div_pow _ _ _).symm
    _ = (∑ t : Fin 4, w t * maskedRMSE X (xHat t) M supportCount) ^ 2 := by rw [hsqrt_div]

/-- Strict `RMSE` improvement over equal-accuracy diverse base models: if all four base models have
equal `RMSE` equal to `r` and `0 < ensembleDiversity w xHat M supportCount`, then the MMA ensemble
achieves strictly lower `RMSE < r`. -/
theorem maskedRMSE_mmaPrediction_lt_of_equal_base_rmse {m n : ℕ} {w : Fin 4 → ℝ}
    (hw : (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn w)
    (X : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin 4 → Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (supportCount : ℕ) {r : ℝ}
    (hbase : ∀ t : Fin 4, maskedRMSE X (xHat t) M supportCount = r)
    (hdiv : 0 < ensembleDiversity w xHat M supportCount) :
    maskedRMSE X (mmaPrediction w xHat) M supportCount < r := by
  have hr_nonneg : 0 ≤ r := by
    rw [← hbase 0]
    exact maskedRMSE_nonneg _ _ _ _
  have hmse_base : ∀ t : Fin 4, maskedMSE X (xHat t) M supportCount = r ^ 2 := fun t ↦ by
    rw [← maskedRMSE_sq, hbase t]
  have hmse_lt : maskedMSE X (mmaPrediction w xHat) M supportCount < r ^ 2 := by
    calc maskedMSE X (mmaPrediction w xHat) M supportCount
        < ∑ t : Fin 4, w t * maskedMSE X (xHat t) M supportCount :=
          maskedMSE_mmaPrediction_lt_weighted_avg_of_diversity_pos hw.2 X xHat M supportCount hdiv
      _ = ∑ t : Fin 4, w t * r ^ 2 := Finset.sum_congr rfl fun t _ ↦ by rw [hmse_base t]
      _ = r ^ 2 := by rw [← Finset.sum_mul, hw.2, one_mul]
  have hr_pos : 0 < r := by nlinarith [maskedMSE_nonneg X (mmaPrediction w xHat) M supportCount]
  rw [maskedRMSE_def, Real.sqrt_lt' hr_pos]
  exact hmse_lt

end EnsembleAggregation

end Papers.arxiv_2212_13879

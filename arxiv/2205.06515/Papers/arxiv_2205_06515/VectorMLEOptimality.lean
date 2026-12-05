module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06515.VectorMLE

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Vector Transmission MLE Gauss–Markov and Cramér–Rao Optimality

This module formalizes the Section IV vector-transmission optimality theory for the
sample-size-weighted maximum likelihood estimator from Xinyi Tong, Jian Xu, and Shao-Lun Huang,
*"An Information-theoretic Method for Collaborative Distributed Learning with Limited
Communication"* (`arXiv:2205.06515v1`), under standard Lean axioms.

## Main declarations

- Algebraic Gauss–Markov optimality for arbitrary full-column-rank statistic matrices:
  `linearVectorEstimator_mle_eq_vectorMLE`, `isUnbiasedLinearVectorEstimator_mle`,
  `linearVectorCovMatrix_mle_eq_inv`, `linearVectorCovMatrix_eq_mle_add_defect`,
  `trace_mul_linearVectorCovMatrix_nonneg`, `trace_mul_inv_le_trace_mul_linearVectorCovMatrix`.
- Exact Gaussian moments and EPR under `vectorObsMeasure` for orthonormal-column statistic matrices:
  `vectorMLEFromObs_eq_vectorMLE`, `integral_vectorMLEFromObs_eq_self`,
  `integral_vectorMLEFromObs_epr_eq_trace_inv`.
- Multivariate Gaussian Cramér–Rao lower bound (Section IV analogue of Theorem 2) and non-vacuity
  witness: `vectorObsScore`, `vectorMLEFromObs_sub_eq_inv_mulVec_score`,
  `integral_sub_mul_vectorScore_eq_kronecker`, `integral_vector_epr_eq_trace_inv_add_excess`,
  `vectorMLEFromObs_isRegularUnbiased`, `theorem2_vector_cramerRao_trace_le`,
  `theorem2_vector_cramerRao_mle_le`, `exists_vector_mle_optimality_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06515

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology

/-! ### Part 1: Algebraic Gauss–Markov optimality for linear vector estimators -/

section VectorGaussMarkov

variable {X : Type*}

private theorem isSymm_gram_inv [Fintype X] {m : ℕ} (F : Matrix X (Fin m) ℝ) :
    ((F.transpose * F)⁻¹).transpose = (F.transpose * F)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem isSymm_inv_vectorPrecisionMatrix [Fintype X] [DecidableEq X] {k m : ℕ}
    (n₀ : ℝ) (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ) :
    (vectorPrecisionMatrix n₀ n F)⁻¹.IsSymm := by
  have hsym : (vectorPrecisionMatrix n₀ n F).IsSymm := by
    rw [Matrix.IsSymm, vectorPrecisionMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul, vectorProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, isSymm_gram_inv, Matrix.mul_assoc]
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym]

private theorem inv_mul_vectorPrecisionMatrix [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, IsUnit ((F i).transpose * F i).det) (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) :
    (vectorPrecisionMatrix n₀ n F)⁻¹ * vectorPrecisionMatrix n₀ n F = 1 :=
  Matrix.nonsing_inv_mul _ <| (Matrix.isUnit_iff_isUnit_det _).mp <|
    (posDef_vectorPrecisionMatrix
      (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (hF i)) hn₀ hn).isUnit

private theorem transpose_mle_weight [Fintype X] [DecidableEq X] {k m : ℕ}
    (n₀ : ℝ) (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ) (i : Fin k) :
    ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹).transpose =
      ((F i).transpose * F i)⁻¹ * (F i).transpose * (vectorPrecisionMatrix n₀ n F)⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, isSymm_gram_inv,
    (isSymm_inv_vectorPrecisionMatrix n₀ n F).eq, Matrix.mul_assoc]

/-- Writing `vectorMLE` as a `linearVectorEstimator` with weights
$\mathbf{L}_0^* = n_0 A^{-1}$ and
$\mathbf{W}_i^* = n_i A^{-1} \bm{F}_i (\bm{F}_i^{\mathrm{T}} \bm{F}_i)^{-1}$. -/
theorem linearVectorEstimator_mle_eq_vectorMLE [Fintype X] [DecidableEq X] {k m : ℕ}
    (n₀ : ℝ) (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    linearVectorEstimator F (n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹)
        (fun i ↦ n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹))
        φHat₀ φHat =
      vectorMLE n₀ n F φHat₀ φHat := by
  rw [linearVectorEstimator_def, vectorMLE_def, mulVec_add, smul_mulVec, mulVec_smul]; congr 1
  rw [mulVec_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, mulVec_smul, mulVec_mulVec, mulVec_mulVec, vectorProjMatrix_def]
  simp only [Matrix.mul_assoc]

/-- The vector MLE weights satisfy the linear unbiasedness condition
$\mathbf{L}_0^* + \sum_{i=1}^k \mathbf{W}_i^* \bm{F}_i^{\mathrm{T}} = \mathbf{I}$. -/
theorem isUnbiasedLinearVectorEstimator_mle [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, IsUnit ((F i).transpose * F i).det) (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) :
    IsUnbiasedLinearVectorEstimator F (n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹)
      (fun i ↦ n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹)) := by
  rw [isUnbiasedLinearVectorEstimator_def]; set A := vectorPrecisionMatrix n₀ n F
  have hterm : ∀ i : Fin k,
      (n i • (A⁻¹ * F i * ((F i).transpose * F i)⁻¹)) * (F i).transpose =
        A⁻¹ * (n i • vectorProjMatrix (F i)) := fun i ↦ by
    rw [Matrix.smul_mul, Matrix.mul_smul, vectorProjMatrix_def]; simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [show n₀ • A⁻¹ = A⁻¹ * (n₀ • (1 : Matrix X X ℝ)) by rw [Matrix.mul_smul, Matrix.mul_one],
    ← Finset.mul_sum, ← Matrix.mul_add, ← vectorPrecisionMatrix_def,
    inv_mul_vectorPrecisionMatrix hF hn₀ hn]

/-- The covariance matrix of the vector MLE equals the inverse precision matrix $A^{-1}$. -/
theorem linearVectorCovMatrix_mle_eq_inv [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, IsUnit ((F i).transpose * F i).det) (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) :
    linearVectorCovMatrix n₀ n F (n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹)
        (fun i ↦ n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹)) =
      (vectorPrecisionMatrix n₀ n F)⁻¹ := by
  rw [linearVectorCovMatrix_def]; set A := vectorPrecisionMatrix n₀ n F
  have hsym : A⁻¹.transpose = A⁻¹ := isSymm_inv_vectorPrecisionMatrix n₀ n F
  have h1 : n₀⁻¹ • ((n₀ • A⁻¹) * (n₀ • A⁻¹).transpose) = A⁻¹ * (n₀ • (1 : Matrix X X ℝ)) * A⁻¹ := by
    rw [Matrix.transpose_smul, hsym, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      inv_mul_cancel₀ hn₀.ne', one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have h2 : ∀ i : Fin k,
      (n i)⁻¹ • ((n i • (A⁻¹ * F i * ((F i).transpose * F i)⁻¹)) * ((F i).transpose * F i) *
          (n i • (A⁻¹ * F i * ((F i).transpose * F i)⁻¹)).transpose) =
        A⁻¹ * (n i • vectorProjMatrix (F i)) * A⁻¹ := fun i ↦ by
    rw [Matrix.transpose_smul, transpose_mle_weight n₀ n F i, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, inv_mul_cancel₀ (hn i).ne', one_mul,
      Matrix.mul_smul, Matrix.smul_mul, vectorProjMatrix_def]
    congr 1
    calc A⁻¹ * F i * ((F i).transpose * F i)⁻¹ * ((F i).transpose * F i) *
          (((F i).transpose * F i)⁻¹ * (F i).transpose * A⁻¹)
        = A⁻¹ * F i * ((((F i).transpose * F i)⁻¹ * ((F i).transpose * F i)) *
            ((F i).transpose * F i)⁻¹) * (F i).transpose * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (F i * ((F i).transpose * F i)⁻¹ * (F i).transpose) * A⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ (hF i), Matrix.one_mul]; simp only [Matrix.mul_assoc]
  simp_rw [h2]
  rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add,
    ← vectorPrecisionMatrix_def, inv_mul_vectorPrecisionMatrix hF hn₀ (fun i ↦ (hn i).le),
    Matrix.one_mul]

/-- Orthogonal covariance decomposition for any unbiased linear vector estimator:
$$\mathrm{Cov}(\mathbf{L}_0, \mathbf{W}) = A^{-1} +
\mathrm{Cov}(\mathbf{L}_0 - \mathbf{L}_0^*, \mathbf{W} - \mathbf{W}^*).$$ -/
theorem linearVectorCovMatrix_eq_mle_add_defect [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, IsUnit ((F i).transpose * F i).det) (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    {L₀ : Matrix X X ℝ} {W : Fin k → Matrix X (Fin m) ℝ}
    (hUnb : IsUnbiasedLinearVectorEstimator F L₀ W) :
    linearVectorCovMatrix n₀ n F L₀ W =
      (vectorPrecisionMatrix n₀ n F)⁻¹ +
        linearVectorCovMatrix n₀ n F
          (L₀ - n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹)
          (fun i ↦ W i -
            n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹)) := by
  set A := vectorPrecisionMatrix n₀ n F; set L₀Star := n₀ • A⁻¹
  set WStar : Fin k → Matrix X (Fin m) ℝ := fun i ↦ n i • (A⁻¹ * F i * ((F i).transpose * F i)⁻¹)
  set ΔL₀ := L₀ - L₀Star; set ΔW : Fin k → Matrix X (Fin m) ℝ := fun i ↦ W i - WStar i
  have hsym : A⁻¹.transpose = A⁻¹ := isSymm_inv_vectorPrecisionMatrix n₀ n F
  have hΔ_unb : ΔL₀ + ∑ i : Fin k, ΔW i * (F i).transpose = 0 := by
    have h1 := (isUnbiasedLinearVectorEstimator_def F L₀ W).mp hUnb
    have h2 := (isUnbiasedLinearVectorEstimator_def F L₀Star WStar).mp
      (isUnbiasedLinearVectorEstimator_mle hF hn₀ (fun i ↦ (hn i).le))
    rw [show (0 : Matrix X X ℝ) = (L₀ + ∑ i, W i * (F i).transpose) -
      (L₀Star + ∑ i, WStar i * (F i).transpose) by rw [h1, h2, sub_self]]
    simp only [ΔL₀, ΔW, Matrix.sub_mul, Finset.sum_sub_distrib]; abel
  have hcross : n₀⁻¹ • (ΔL₀ * L₀Star.transpose) +
      ∑ i : Fin k, (n i)⁻¹ • (ΔW i * ((F i).transpose * F i) * (WStar i).transpose) = 0 := by
    have hc1 : n₀⁻¹ • (ΔL₀ * L₀Star.transpose) = ΔL₀ * A⁻¹ := by
      rw [Matrix.transpose_smul, hsym, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn₀.ne',
        one_smul]
    have hc2 : ∀ i : Fin k, (n i)⁻¹ • (ΔW i * ((F i).transpose * F i) * (WStar i).transpose) =
        ΔW i * (F i).transpose * A⁻¹ := fun i ↦ by
      rw [Matrix.transpose_smul, transpose_mle_weight n₀ n F i, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (hn i).ne', one_smul]
      calc ΔW i * ((F i).transpose * F i) * (((F i).transpose * F i)⁻¹ * (F i).transpose * A⁻¹)
          = ΔW i * (((F i).transpose * F i) * ((F i).transpose * F i)⁻¹) *
              (F i).transpose * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = ΔW i * (F i).transpose * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ (hF i), Matrix.mul_one]
    simp_rw [hc2]; rw [hc1, ← Finset.sum_mul, ← Matrix.add_mul, hΔ_unb, Matrix.zero_mul]
  have hcrossT : n₀⁻¹ • (L₀Star * ΔL₀.transpose) +
      ∑ i : Fin k, (n i)⁻¹ • (WStar i * ((F i).transpose * F i) * (ΔW i).transpose) = 0 := by
    have hT := congr_arg Matrix.transpose hcross
    simp only [Matrix.transpose_zero, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum] at hT
    convert hT using 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; simp only [Matrix.mul_assoc]
  have hL_exp : L₀ * L₀.transpose = L₀Star * L₀Star.transpose + ΔL₀ * ΔL₀.transpose +
      ΔL₀ * L₀Star.transpose + L₀Star * ΔL₀.transpose := by
    rw [show L₀ = L₀Star + ΔL₀ by simp [ΔL₀], Matrix.transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add]; abel
  have hW_exp : ∀ i : Fin k, W i * ((F i).transpose * F i) * (W i).transpose =
      WStar i * ((F i).transpose * F i) * (WStar i).transpose +
        ΔW i * ((F i).transpose * F i) * (ΔW i).transpose +
        ΔW i * ((F i).transpose * F i) * (WStar i).transpose +
        WStar i * ((F i).transpose * F i) * (ΔW i).transpose := fun i ↦ by
    rw [show W i = WStar i + ΔW i by simp [ΔW], Matrix.transpose_add, Matrix.add_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  calc linearVectorCovMatrix n₀ n F L₀ W
      = (n₀⁻¹ • (L₀Star * L₀Star.transpose) +
          ∑ i : Fin k, (n i)⁻¹ • (WStar i * ((F i).transpose * F i) * (WStar i).transpose)) +
        (n₀⁻¹ • (ΔL₀ * ΔL₀.transpose) +
          ∑ i : Fin k, (n i)⁻¹ • (ΔW i * ((F i).transpose * F i) * (ΔW i).transpose)) +
        (n₀⁻¹ • (ΔL₀ * L₀Star.transpose) +
          ∑ i : Fin k, (n i)⁻¹ • (ΔW i * ((F i).transpose * F i) * (WStar i).transpose)) +
        (n₀⁻¹ • (L₀Star * ΔL₀.transpose) +
          ∑ i : Fin k, (n i)⁻¹ • (WStar i * ((F i).transpose * F i) * (ΔW i).transpose)) := by
        rw [linearVectorCovMatrix_def, hL_exp]; simp_rw [hW_exp]
        simp only [smul_add, Finset.sum_add_distrib]; abel
    _ = A⁻¹ + linearVectorCovMatrix n₀ n F ΔL₀ ΔW := by
        rw [hcross, hcrossT, add_zero, add_zero, ← linearVectorCovMatrix_def,
          ← linearVectorCovMatrix_def, linearVectorCovMatrix_mle_eq_inv hF hn₀ hn]

private theorem trace_mul_mul_transpose_nonneg [Fintype X] {H : Matrix X X ℝ}
    (hH : H.PosSemidef) (M : Matrix X X ℝ) : 0 ≤ (H * (M * M.transpose)).trace := by
  have hM : M * M.transpose = ∑ y : X, outerProd (fun x ↦ M x y) := Matrix.ext fun x₁ x₂ ↦ by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, outerProd_apply]
  rw [hM, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_nonneg fun y _ ↦ ?_; rw [trace_mul_outerProd]
  simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (fun x ↦ M x y)

/-- For any positive semidefinite matrix $\mathbf{H}$ and positive sample sizes,
$\mathrm{tr}(\mathbf{H}\,\mathrm{Cov}(\mathbf{L}_0, \mathbf{W})) \ge 0$. -/
theorem trace_mul_linearVectorCovMatrix_nonneg [Fintype X] {k m : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) (F : Fin k → Matrix X (Fin m) ℝ)
    {H : Matrix X X ℝ} (hH : H.PosSemidef)
    (L₀ : Matrix X X ℝ) (W : Fin k → Matrix X (Fin m) ℝ) :
    0 ≤ (H * linearVectorCovMatrix n₀ n F L₀ W).trace := by
  rw [linearVectorCovMatrix_def, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr hn₀.le) (trace_mul_mul_transpose_nonneg hH L₀))
    (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    show W i * ((F i).transpose * F i) * (W i).transpose =
      (W i * (F i).transpose) * (W i * (F i).transpose).transpose by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]]
  exact mul_nonneg (inv_nonneg.mpr (hn i).le)
    (trace_mul_mul_transpose_nonneg hH (W i * (F i).transpose))

/-- Gauss–Markov optimality for vector transmission: among all unbiased linear vector estimators,
the sample-size-weighted vector MLE achieves the minimum $\mathbf{H}$-weighted trace covariance
$\mathrm{tr}(\mathbf{H} A^{-1})$. -/
theorem trace_mul_inv_le_trace_mul_linearVectorCovMatrix [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, IsUnit ((F i).transpose * F i).det) (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    {H : Matrix X X ℝ} (hH : H.PosSemidef)
    {L₀ : Matrix X X ℝ} {W : Fin k → Matrix X (Fin m) ℝ}
    (hUnb : IsUnbiasedLinearVectorEstimator F L₀ W) :
    (H * (vectorPrecisionMatrix n₀ n F)⁻¹).trace ≤
      (H * linearVectorCovMatrix n₀ n F L₀ W).trace := by
  rw [linearVectorCovMatrix_eq_mle_add_defect hF hn₀ hn hUnb, Matrix.mul_add, Matrix.trace_add]
  linarith [trace_mul_linearVectorCovMatrix_nonneg hn₀ hn F hH
    (L₀ - n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹)
    (fun i ↦ W i - n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹))]

end VectorGaussMarkov

/-! ### Part 2: Exact Gaussian moments and EPR under `vectorObsMeasure` -/

section VectorGaussianMoments

variable {X : Type*}

/-- Evaluating `vectorMLEFromObs` at the transmitted vector statistics
$\boldsymbol{s}_i = \bm{F}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i$ equals `vectorMLE`. -/
theorem vectorMLEFromObs_eq_vectorMLE [Fintype X] [DecidableEq X] {k m : ℕ}
    (n₀ : ℝ) (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    vectorMLEFromObs n₀ n F (φHat₀, fun i ↦ (F i).transpose *ᵥ φHat i) =
      vectorMLE n₀ n F φHat₀ φHat := by
  rw [vectorMLEFromObs_def, vectorMLE_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_mulVec, vectorProjMatrix_def]

private lemma memLp_add_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) : MemLp (fun z ↦ f z + g z) 2 ρ := by
  simpa only [Pi.add_def] using hf.add hg
private lemma memLp_sub_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) : MemLp (fun z ↦ f z - g z) 2 ρ := by
  simpa only [Pi.sub_def] using hf.sub hg
private lemma integrable_add_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) : Integrable (fun z ↦ f z + g z) ρ := by
  simpa only [Pi.add_def] using hf.add hg
private lemma integrable_mul_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) : Integrable (fun z ↦ f z * g z) ρ := by
  simpa only [Pi.mul_def] using hf.integrable_mul hg
private lemma memLp_sum_fun {α ι : Type*} [MeasurableSpace α] {ρ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 ρ) : MemLp (fun z ↦ ∑ i ∈ s, f i z) 2 ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact memLp_add_fun (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma integrable_sum_fun {α ι : Type*} [MeasurableSpace α] {ρ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ρ) : Integrable (fun z ↦ ∑ i ∈ s, f i z) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact integrable_add_fun (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma integral_sum_fun {α ι : Type*} [MeasurableSpace α] {ρ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ρ) :
    ∫ z, (∑ i ∈ s, f i z) ∂ρ = ∑ i ∈ s, ∫ z, f i z ∂ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2 := fun i hi ↦ hf i (mem_insert_of_mem hi); simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s)) (integrable_sum_fun s h2), ih h2]
private lemma integral_sum_mul_sum {α ι₁ ι₂ : Type*} [MeasurableSpace α] [Fintype ι₁]
    [Fintype ι₂] {ρ : Measure α} (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ) {f₁ : ι₁ → α → ℝ} {f₂ : ι₂ → α → ℝ}
    (hf₁ : ∀ a, MemLp (f₁ a) 2 ρ) (hf₂ : ∀ b, MemLp (f₂ b) 2 ρ) :
    ∫ z, (∑ a : ι₁, c₁ a * f₁ a z) * (∑ b : ι₂, c₂ b * f₂ b z) ∂ρ =
      ∑ a : ι₁, ∑ b : ι₂, (c₁ a * c₂ b) * ∫ z, f₁ a z * f₂ b z ∂ρ := by
  have hprod : (fun z ↦ (∑ a : ι₁, c₁ a * f₁ a z) * (∑ b : ι₂, c₂ b * f₂ b z)) =
      fun z ↦ ∑ a : ι₁, ∑ b : ι₂, (c₁ a * c₂ b) * (f₁ a z * f₂ b z) := funext fun z ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hprod, integral_sum_fun univ fun a _ ↦ integrable_sum_fun univ fun b _ ↦
    (integrable_mul_fun (hf₁ a) (hf₂ b)).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_sum_fun univ fun b _ ↦ (integrable_mul_fun (hf₁ a) (hf₂ b)).const_mul _]
  exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])]

private lemma bilinear_fun_eq_sum [Fintype X] (H : Matrix X X ℝ) (u v : X → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = ∑ x₁ : X, ∑ x₂ : X, H x₁ x₂ * (u x₁ * v x₂) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
private lemma integrable_bilinear_fun {α : Type*} [MeasurableSpace α] [Fintype X]
    {ρ : Measure α} (H : Matrix X X ℝ) {f g : α → X → ℝ}
    (hf : ∀ x, MemLp (fun z ↦ f z x) 2 ρ) (hg : ∀ x, MemLp (fun z ↦ g z x) 2 ρ) :
    Integrable (fun z ↦ f z ⬝ᵥ (H *ᵥ g z)) ρ := by
  simp_rw [bilinear_fun_eq_sum]
  exact integrable_sum_fun univ fun x₁ _ ↦
    integrable_sum_fun univ fun x₂ _ ↦ (integrable_mul_fun (hf x₁) (hg x₂)).const_mul (H x₁ x₂)
private lemma integral_bilinear_eq_sum {α : Type*} [MeasurableSpace α] [Fintype X]
    {ρ : Measure α} (H : Matrix X X ℝ) {f g : α → X → ℝ}
    (hf : ∀ x, MemLp (fun z ↦ f z x) 2 ρ) (hg : ∀ x, MemLp (fun z ↦ g z x) 2 ρ) :
    ∫ z, f z ⬝ᵥ (H *ᵥ g z) ∂ρ = ∑ x₁ : X, ∑ x₂ : X, H x₁ x₂ * ∫ z, f z x₁ * g z x₂ ∂ρ := by
  simp_rw [bilinear_fun_eq_sum]
  rw [integral_sum_fun univ (f := fun x₁ z ↦ ∑ x₂ : X, H x₁ x₂ * (f z x₁ * g z x₂)) fun x₁ _ ↦
    integrable_sum_fun univ fun x₂ _ ↦ (integrable_mul_fun (hf x₁) (hg x₂)).const_mul (H x₁ x₂)]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [integral_sum_fun univ (f := fun x₂ z ↦ H x₁ x₂ * (f z x₁ * g z x₂)) fun x₂ _ ↦
    (integrable_mul_fun (hf x₁) (hg x₂)).const_mul (H x₁ x₂)]
  exact Finset.sum_congr rfl fun x₂ _ ↦ integral_const_mul _ _
private lemma integral_sub_mean_gaussianReal (m : ℝ) (v : NNReal) :
    ∫ u, (u - m) ∂(gaussianReal m v) = 0 := by
  rw [integral_sub (f := fun u : ℝ ↦ u)
      ((memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl) (integrable_const m),
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self]
private lemma integral_sq_sub_mean_gaussianReal (m : ℝ) (v : NNReal) :
    ∫ u, (u - m) * (u - m) ∂(gaussianReal m v) = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral (memLp_id_gaussianReal (μ := m) (v := v) 2).aemeasurable] at hvar
  simpa [integral_id_gaussianReal, sq] using hvar
private lemma memLp_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → NNReal)
    (i : ι) : MemLp (fun x : ι → ℝ ↦ x i) 2 (Measure.pi fun j ↦ gaussianReal (m j) (v j)) :=
  (memLp_id_gaussianReal (μ := m i) (v := v i) 2).comp_measurePreserving
    (measurePreserving_eval (fun j ↦ gaussianReal (m j) (v j)) i)
private lemma integral_eval_sub_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (v : ι → NNReal) (i : ι) :
    ∫ x : ι → ℝ, (x i - m i) ∂(Measure.pi fun j ↦ gaussianReal (m j) (v j)) = 0 := by
  rw [integral_comp_mp (g := fun u : ℝ ↦ u - m i)
      (measurePreserving_eval (fun j ↦ gaussianReal (m j) (v j)) i)
      (continuous_id.sub continuous_const).aestronglyMeasurable, integral_sub_mean_gaussianReal]
private lemma integral_eval_sub_mul_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (v : ι → NNReal) (i j : ι) :
    ∫ x : ι → ℝ, (x i - m i) * (x j - m j) ∂(Measure.pi fun r ↦ gaussianReal (m r) (v r)) =
      if i = j then (v i : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [integral_comp_mp (g := fun u : ℝ ↦ (u - m i) * (u - m i))
        (measurePreserving_eval (fun r ↦ gaussianReal (m r) (v r)) i)
        ((continuous_id.sub continuous_const).mul
          (continuous_id.sub continuous_const)).aestronglyMeasurable,
      integral_sq_sub_mean_gaussianReal]
  · simp only [hij, ↓reduceIte]
    rw [integral_comp_mp (g := fun p : ℝ × ℝ ↦ (p.1 - m i) * (p.2 - m j))
        (TauCeti.measurePreserving_eval_pair (fun r ↦ gaussianReal (m r) (v r)) hij)
        ((continuous_fst.sub continuous_const).mul
          (continuous_snd.sub continuous_const)).aestronglyMeasurable,
      integral_prod_mul (f := fun u : ℝ ↦ u - m i) (g := fun u : ℝ ↦ u - m j),
      integral_sub_mean_gaussianReal, integral_sub_mean_gaussianReal, mul_zero]

private lemma measurePreserving_eval_snd_row [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (i : Fin k) :
    MeasurePreserving (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦ z.2 i)
      (vectorObsMeasure n₀ n F φStar)
      (Measure.pi fun j : Fin m ↦
        gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)) := by
  rw [vectorObsMeasure_def]
  exact (measurePreserving_eval
    (fun i' ↦ Measure.pi fun j' ↦
      gaussianReal (((F i').transpose *ᵥ φStar) j') (Real.toNNReal (n i')⁻¹)) i).comp
    measurePreserving_snd
private lemma measurePreserving_eval_snd_coord [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (i : Fin k) (j : Fin m) :
    MeasurePreserving (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦ z.2 i j)
      (vectorObsMeasure n₀ n F φStar)
      (gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)) :=
  (measurePreserving_eval
    (fun j' ↦ gaussianReal (((F i).transpose *ᵥ φStar) j') (Real.toNNReal (n i)⁻¹)) j).comp
    (measurePreserving_eval_snd_row n₀ n F φStar i)
private lemma memLp_fst_sub_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (x : X) :
    MemLp (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦ z.1 x - φStar x) 2
      (vectorObsMeasure n₀ n F φStar) := by
  rw [vectorObsMeasure_def, gaussianInfoMeasure_def]
  exact memLp_sub_fun ((memLp_eval_pi_gaussianReal φStar (fun _ ↦ Real.toNNReal n₀⁻¹)
    x).comp_measurePreserving measurePreserving_fst) (memLp_const (φStar x))
private lemma memLp_snd_sub_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (i : Fin k) (j : Fin m) :
    MemLp (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦ z.2 i j - ((F i).transpose *ᵥ φStar) j) 2
      (vectorObsMeasure n₀ n F φStar) :=
  memLp_sub_fun ((memLp_id_gaussianReal (μ := ((F i).transpose *ᵥ φStar) j)
      (v := Real.toNNReal (n i)⁻¹) 2).comp_measurePreserving
    (measurePreserving_eval_snd_coord n₀ n F φStar i j)) (memLp_const _)
private lemma integral_fst_sub_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (x : X) :
    ∫ z, (z.1 x - φStar x) ∂(vectorObsMeasure n₀ n F φStar) = 0 := by
  rw [vectorObsMeasure_def, gaussianInfoMeasure_def,
    integral_comp_mp (g := fun u : X → ℝ ↦ u x - φStar x) measurePreserving_fst
      ((continuous_apply x).sub continuous_const).aestronglyMeasurable,
    integral_eval_sub_pi_gaussianReal]
private lemma integral_snd_sub_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (i : Fin k) (j : Fin m) :
    ∫ z, (z.2 i j - ((F i).transpose *ᵥ φStar) j) ∂(vectorObsMeasure n₀ n F φStar) = 0 := by
  rw [integral_comp_mp (g := fun u : ℝ ↦ u - ((F i).transpose *ᵥ φStar) j)
      (measurePreserving_eval_snd_coord n₀ n F φStar i j)
      (continuous_id.sub continuous_const).aestronglyMeasurable, integral_sub_mean_gaussianReal]
private lemma integral_fst_sub_mul_fst_sub_vectorObsMeasure [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} (hn₀ : 0 < n₀) (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ)
    (x y : X) :
    ∫ z, (z.1 x - φStar x) * (z.1 y - φStar y) ∂(vectorObsMeasure n₀ n F φStar) =
      if x = y then n₀⁻¹ else 0 := by
  rw [vectorObsMeasure_def, gaussianInfoMeasure_def,
    integral_comp_mp (g := fun u : X → ℝ ↦ (u x - φStar x) * (u y - φStar y)) measurePreserving_fst
      (((continuous_apply x).sub continuous_const).mul
        ((continuous_apply y).sub continuous_const)).aestronglyMeasurable,
    integral_eval_sub_mul_pi_gaussianReal]
  simp [Real.coe_toNNReal _ (inv_nonneg.mpr hn₀.le)]
private lemma integral_snd_sub_mul_snd_sub_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ)
    {n : Fin k → ℝ} (hn : ∀ i, 0 < n i) (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ)
    (i₁ i₂ : Fin k) (j₁ j₂ : Fin m) :
    ∫ z, (z.2 i₁ j₁ - ((F i₁).transpose *ᵥ φStar) j₁) *
        (z.2 i₂ j₂ - ((F i₂).transpose *ᵥ φStar) j₂)
      ∂(vectorObsMeasure n₀ n F φStar) =
      if i₁ = i₂ ∧ j₁ = j₂ then (n i₁)⁻¹ else 0 := by
  by_cases hi : i₁ = i₂
  · subst hi
    rw [integral_comp_mp (g := fun u : Fin m → ℝ ↦
          (u j₁ - ((F i₁).transpose *ᵥ φStar) j₁) * (u j₂ - ((F i₁).transpose *ᵥ φStar) j₂))
        (measurePreserving_eval_snd_row n₀ n F φStar i₁)
        (((continuous_apply j₁).sub continuous_const).mul
          ((continuous_apply j₂).sub continuous_const)).aestronglyMeasurable,
      integral_eval_sub_mul_pi_gaussianReal]
    simp [Real.coe_toNNReal _ (inv_nonneg.mpr (hn i₁).le)]
  · let μi : Fin k → Measure (Fin m → ℝ) := fun i ↦
      Measure.pi fun j ↦ gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)
    have hmp : MeasurePreserving (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦ (z.2 i₁ j₁, z.2 i₂ j₂))
        (vectorObsMeasure n₀ n F φStar)
        ((gaussianReal (((F i₁).transpose *ᵥ φStar) j₁) (Real.toNNReal (n i₁)⁻¹)).prod
          (gaussianReal (((F i₂).transpose *ᵥ φStar) j₂) (Real.toNNReal (n i₂)⁻¹))) := by
      rw [vectorObsMeasure_def]
      exact (((measurePreserving_eval (fun j ↦ gaussianReal (((F i₁).transpose *ᵥ φStar) j)
          (Real.toNNReal (n i₁)⁻¹)) j₁).prod
        (measurePreserving_eval (fun j ↦ gaussianReal (((F i₂).transpose *ᵥ φStar) j)
          (Real.toNNReal (n i₂)⁻¹)) j₂)).comp
        (TauCeti.measurePreserving_eval_pair μi hi)).comp measurePreserving_snd
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi),
      integral_comp_mp (g := fun p : ℝ × ℝ ↦
          (p.1 - ((F i₁).transpose *ᵥ φStar) j₁) * (p.2 - ((F i₂).transpose *ᵥ φStar) j₂)) hmp
        ((continuous_fst.sub continuous_const).mul
          (continuous_snd.sub continuous_const)).aestronglyMeasurable,
      integral_prod_mul (f := fun u : ℝ ↦ u - ((F i₁).transpose *ᵥ φStar) j₁)
        (g := fun u : ℝ ↦ u - ((F i₂).transpose *ᵥ φStar) j₂),
      integral_sub_mean_gaussianReal, integral_sub_mean_gaussianReal, mul_zero]
private lemma integral_fst_sub_mul_snd_sub_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (x : X) (i : Fin k)
    (j : Fin m) :
    ∫ z, (z.1 x - φStar x) * (z.2 i j - ((F i).transpose *ᵥ φStar) j)
      ∂(vectorObsMeasure n₀ n F φStar) = 0 := by
  rw [vectorObsMeasure_def, gaussianInfoMeasure_def,
    integral_prod_mul (f := fun u : X → ℝ ↦ u x - φStar x)
      (g := fun s : Fin k → Fin m → ℝ ↦ s i j - ((F i).transpose *ᵥ φStar) j),
    integral_eval_sub_pi_gaussianReal, zero_mul]

private lemma unbiased_linearVector_sub_eq [Fintype X] [DecidableEq X] {k m : ℕ}
    {F : Fin k → Matrix X (Fin m) ℝ} {L₀ : Matrix X X ℝ} {W : Fin k → Matrix X (Fin m) ℝ}
    (hUnb : IsUnbiasedLinearVectorEstimator F L₀ W) (φStar : X → ℝ)
    (z : (X → ℝ) × (Fin k → Fin m → ℝ)) :
    (L₀ *ᵥ z.1 + ∑ i : Fin k, W i *ᵥ z.2 i) - φStar =
      L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar) := by
  have hφ : L₀ *ᵥ φStar + ∑ i : Fin k, W i *ᵥ ((F i).transpose *ᵥ φStar) = φStar := by
    have hx := congr_arg (· *ᵥ φStar) ((isUnbiasedLinearVectorEstimator_def F L₀ W).mp hUnb)
    rw [one_mulVec, add_mulVec, sum_mulVec] at hx; simpa only [mulVec_mulVec] using hx
  ext x; have hφx := congr_fun hφ x; simp only [Pi.add_apply, Finset.sum_apply] at hφx
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, mulVec_sub, Finset.sum_sub_distrib]
  linarith

private lemma memLp_linearVector_err [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (L₀ : Matrix X X ℝ)
    (W : Fin k → Matrix X (Fin m) ℝ) (x : X) :
    MemLp (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x) 2
      (vectorObsMeasure n₀ n F φStar) := by
  refine (memLp_add_fun
      (memLp_sum_fun univ fun y _ ↦
        (memLp_fst_sub_vectorObsMeasure n₀ n F φStar y).const_mul (L₀ x y))
      (memLp_sum_fun univ fun i _ ↦ memLp_sum_fun univ fun j _ ↦
        (memLp_snd_sub_vectorObsMeasure n₀ n F φStar i j).const_mul (W i x j))).ae_eq
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, mulVec, dotProduct, Pi.sub_apply, Finset.sum_apply]

private lemma integral_linearVector_err_mul_eq_cov [Fintype X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {F : Fin k → Matrix X (Fin m) ℝ}
    (hF : ∀ i, (F i).transpose * F i = 1) (φStar : X → ℝ) (L₀ : Matrix X X ℝ)
    (W : Fin k → Matrix X (Fin m) ℝ) (x₁ x₂ : X) :
    ∫ z, (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x₁ *
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x₂
      ∂(vectorObsMeasure n₀ n F φStar) =
      linearVectorCovMatrix n₀ n F L₀ W x₁ x₂ := by
  classical
  set ν := vectorObsMeasure n₀ n F φStar
  have hfst := memLp_fst_sub_vectorObsMeasure n₀ n F φStar
  have hsnd : ∀ p : Fin k × Fin m, MemLp (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦
      z.2 p.1 p.2 - ((F p.1).transpose *ᵥ φStar) p.2) 2 ν :=
    fun p ↦ memLp_snd_sub_vectorObsMeasure n₀ n F φStar p.1 p.2
  set f₁ : (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun z ↦ ∑ a : X, L₀ x₁ a * (z.1 a - φStar a)
  set g₁ : (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun z ↦
    ∑ p : Fin k × Fin m, W p.1 x₁ p.2 * (z.2 p.1 p.2 - ((F p.1).transpose *ᵥ φStar) p.2)
  set f₂ : (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun z ↦ ∑ b : X, L₀ x₂ b * (z.1 b - φStar b)
  set g₂ : (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun z ↦
    ∑ p : Fin k × Fin m, W p.1 x₂ p.2 * (z.2 p.1 p.2 - ((F p.1).transpose *ᵥ φStar) p.2)
  have hf₁ : MemLp f₁ 2 ν := memLp_sum_fun univ fun a _ ↦ (hfst a).const_mul _
  have hg₁ : MemLp g₁ 2 ν := memLp_sum_fun univ fun p _ ↦ (hsnd p).const_mul _
  have hf₂ : MemLp f₂ 2 ν := memLp_sum_fun univ fun b _ ↦ (hfst b).const_mul _
  have hg₂ : MemLp g₂ 2 ν := memLp_sum_fun univ fun p _ ↦ (hsnd p).const_mul _
  have hrewrite : (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x₁ *
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x₂) =
      fun z ↦ ((f₁ z * f₂ z + f₁ z * g₂ z) + g₁ z * f₂ z) + g₁ z * g₂ z := funext fun z ↦ by
    have heq : ∀ x,
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x =
          (∑ a : X, L₀ x a * (z.1 a - φStar a)) +
            ∑ p : Fin k × Fin m, W p.1 x p.2 * (z.2 p.1 p.2 - ((F p.1).transpose *ᵥ φStar) p.2) :=
      fun x ↦ by
        simp only [Pi.add_apply, mulVec, dotProduct, Pi.sub_apply, Finset.sum_apply,
          Fintype.sum_prod_type]
    rw [heq x₁, heq x₂]; dsimp only [f₁, g₁, f₂, g₂]; ring
  have if₁₂ := integrable_mul_fun hf₁ hf₂; have if₁g := integrable_mul_fun hf₁ hg₂
  have ig₁f := integrable_mul_fun hg₁ hf₂; have ig₁₂ := integrable_mul_fun hg₁ hg₂
  rw [hrewrite, integral_add (integrable_add_fun (integrable_add_fun if₁₂ if₁g) ig₁f) ig₁₂,
    integral_add (integrable_add_fun if₁₂ if₁g) ig₁f, integral_add if₁₂ if₁g]
  have hff : ∫ z, f₁ z * f₂ z ∂ν = n₀⁻¹ * (L₀ * L₀.transpose) x₁ x₂ := by
    rw [integral_sum_mul_sum (L₀ x₁) (L₀ x₂) hfst hfst]
    simp_rw [integral_fst_sub_mul_fst_sub_vectorObsMeasure hn₀]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hfg : ∫ z, f₁ z * g₂ z ∂ν = 0 := by
    rw [integral_sum_mul_sum (L₀ x₁) (fun p : Fin k × Fin m ↦ W p.1 x₂ p.2) hfst hsnd]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      rw [integral_fst_sub_mul_snd_sub_vectorObsMeasure, mul_zero]
  have hgf : ∫ z, g₁ z * f₂ z ∂ν = 0 := by
    simp_rw [mul_comm (g₁ _) (f₂ _)]
    rw [integral_sum_mul_sum (L₀ x₂) (fun p : Fin k × Fin m ↦ W p.1 x₁ p.2) hfst hsnd]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      rw [integral_fst_sub_mul_snd_sub_vectorObsMeasure, mul_zero]
  have hgg : ∫ z, g₁ z * g₂ z ∂ν = ∑ i : Fin k, (n i)⁻¹ * (W i * (W i).transpose) x₁ x₂ := by
    rw [integral_sum_mul_sum (fun p : Fin k × Fin m ↦ W p.1 x₁ p.2)
      (fun q : Fin k × Fin m ↦ W q.1 x₂ q.2) hsnd hsnd]
    have h1 : (∑ a : Fin k × Fin m, ∑ b : Fin k × Fin m, (W a.1 x₁ a.2 * W b.1 x₂ b.2) *
        ∫ z, (z.2 a.1 a.2 - ((F a.1).transpose *ᵥ φStar) a.2) *
          (z.2 b.1 b.2 - ((F b.1).transpose *ᵥ φStar) b.2) ∂ν) =
        ∑ a : Fin k × Fin m, (n a.1)⁻¹ * (W a.1 x₁ a.2 * W a.1 x₂ a.2) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · rw [integral_snd_sub_mul_snd_sub_vectorObsMeasure n₀ hn]
        simp only [and_self, ↓reduceIte]; ring
      · intro b _ hb
        rw [integral_snd_sub_mul_snd_sub_vectorObsMeasure n₀ hn,
          ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
      · intro h; exact absurd (mem_univ a) h
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.transpose_apply]
  rw [hff, hfg, hgf, hgg, add_zero, add_zero, linearVectorCovMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hF i, Matrix.mul_one]

private lemma vectorMLEFromObs_eq_linear [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ) (z : (X → ℝ) × (Fin k → Fin m → ℝ)) :
    vectorMLEFromObs n₀ n F z =
      (n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹) *ᵥ z.1 +
        ∑ i : Fin k,
          (n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹)) *ᵥ
            z.2 i := by
  rw [vectorMLEFromObs_def, mulVec_add, smul_mulVec, mulVec_smul]; congr 1
  rw [mulVec_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_mulVec, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]

private lemma isUnit_det_of_transpose_mul_self_eq_one [Fintype X] {m : ℕ}
    {F : Matrix X (Fin m) ℝ} (hF : F.transpose * F = 1) : IsUnit (F.transpose * F).det := by
  rw [hF, Matrix.det_one]; exact isUnit_one

/-- Exact unbiasedness of the sample-size-weighted vector MLE under `vectorObsMeasure` for
orthonormal-column statistic matrices $\bm{F}_i$. -/
theorem integral_vectorMLEFromObs_eq_self [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i)
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, (F i).transpose * F i = 1)
    (φStar : X → ℝ) (x : X) :
    ∫ z, vectorMLEFromObs n₀ n F z x ∂(vectorObsMeasure n₀ n F φStar) = φStar x := by
  set L₀ := n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹
  set W : Fin k → Matrix X (Fin m) ℝ :=
    fun i ↦ n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹)
  have hFdet : ∀ i, IsUnit ((F i).transpose * F i).det :=
    fun i ↦ isUnit_det_of_transpose_mul_self_eq_one (hF i)
  have h_eq : ∀ z, vectorMLEFromObs n₀ n F z x =
      φStar x + (L₀ *ᵥ (z.1 - φStar) +
        ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x := fun z ↦ by
    have h1 := congr_fun (unbiased_linearVector_sub_eq
      (isUnbiasedLinearVectorEstimator_mle hFdet hn₀ hn) φStar z) x
    have h2 := congr_fun (vectorMLEFromObs_eq_linear n₀ n F z) x
    simp only [Pi.sub_apply] at h1; linarith
  simp_rw [h_eq]
  rw [integral_add (integrable_const (φStar x))
      ((memLp_linearVector_err n₀ n F φStar L₀ W x).integrable one_le_two),
    integral_const, probReal_univ, one_smul]
  have hfst := fun y ↦ (memLp_fst_sub_vectorObsMeasure n₀ n F φStar y).integrable one_le_two
  have hsnd := fun i j ↦ (memLp_snd_sub_vectorObsMeasure n₀ n F φStar i j).integrable one_le_two
  rw [show (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x) =
      fun z ↦ (∑ y : X, L₀ x y * (z.1 y - φStar y)) +
        ∑ i : Fin k, ∑ j : Fin m, W i x j * (z.2 i j - ((F i).transpose *ᵥ φStar) j) from
      funext fun z ↦ by simp only [Pi.add_apply, mulVec, dotProduct, Pi.sub_apply,
        Finset.sum_apply],
    integral_add (integrable_sum_fun univ fun y _ ↦ (hfst y).const_mul _)
      (integrable_sum_fun univ fun i _ ↦
        integrable_sum_fun univ fun j _ ↦ (hsnd i j).const_mul _),
    integral_sum_fun univ fun y _ ↦ (hfst y).const_mul _,
    integral_sum_fun univ fun i _ ↦
      integrable_sum_fun univ fun j _ ↦ (hsnd i j).const_mul _]
  simp_rw [integral_const_mul, integral_fst_sub_vectorObsMeasure, mul_zero,
    Finset.sum_const_zero, zero_add]
  have hsum2 : (∑ i : Fin k, ∫ z, ∑ j : Fin m,
      W i x j * (z.2 i j - ((F i).transpose *ᵥ φStar) j) ∂vectorObsMeasure n₀ n F φStar) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_sum_fun univ fun j _ ↦ (hsnd i j).const_mul _]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, integral_snd_sub_vectorObsMeasure, mul_zero]
  rw [hsum2, add_zero]

/-- Exact Gaussian-measure EPR of the sample-size-weighted vector MLE under `vectorObsMeasure`
equals $\mathrm{tr}(\mathbf{H} A^{-1})$ for orthonormal-column statistic matrices $\bm{F}_i$. -/
theorem integral_vectorMLEFromObs_epr_eq_trace_inv [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, (F i).transpose * F i = 1)
    (φStar : X → ℝ) (H : Matrix X X ℝ) :
    ∫ z, (vectorMLEFromObs n₀ n F z - φStar) ⬝ᵥ
        (H *ᵥ (vectorMLEFromObs n₀ n F z - φStar))
      ∂(vectorObsMeasure n₀ n F φStar) =
      (H * (vectorPrecisionMatrix n₀ n F)⁻¹).trace := by
  have hFdet : ∀ i, IsUnit ((F i).transpose * F i).det :=
    fun i ↦ isUnit_det_of_transpose_mul_self_eq_one (hF i)
  set L₀ := n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹
  set W : Fin k → Matrix X (Fin m) ℝ :=
    fun i ↦ n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹)
  simp_rw [vectorMLEFromObs_eq_linear n₀ n F,
    unbiased_linearVector_sub_eq
      (isUnbiasedLinearVectorEstimator_mle hFdet hn₀ (fun i ↦ (hn i).le)) φStar]
  rw [integral_bilinear_eq_sum H (memLp_linearVector_err n₀ n F φStar L₀ W)
    (memLp_linearVector_err n₀ n F φStar L₀ W)]
  have hcov : ∀ x₁ x₂,
      (∫ z, (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x₁ *
          (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, W i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x₂
        ∂vectorObsMeasure n₀ n F φStar) = (vectorPrecisionMatrix n₀ n F)⁻¹ x₁ x₂ := fun x₁ x₂ ↦ by
    rw [integral_linearVector_err_mul_eq_cov hn₀ hn hF,
      linearVectorCovMatrix_mle_eq_inv hFdet hn₀ hn]
  simp_rw [hcov]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  have hsym := congr_fun (congr_fun (isSymm_inv_vectorPrecisionMatrix n₀ n F) x₁) x₂
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]

end VectorGaussianMoments

/-! ### Part 3: Multivariate Gaussian Cramér–Rao Lower Bound and Non-Vacuity Witness -/

section VectorCramerRao

variable {X : Type*}

/-- The score vector
$$S(z) = n_0 (z_0 - \boldsymbol{\phi}^*) +
\sum_{i=1}^k n_i \bm{F}_i (\boldsymbol{s}_i - \bm{F}_i^{\mathrm{T}} \boldsymbol{\phi}^*)$$
of the vector-transmission Gaussian observation model `vectorObsMeasure n₀ n F φStar`. -/
def vectorObsScore [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ)
    (z : (X → ℝ) × (Fin k → Fin m → ℝ)) : X → ℝ :=
  n₀ • (z.1 - φStar) +
    ∑ i : Fin k, n i • (F i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar))

/-- Definitional unfolding of `vectorObsScore`. -/
theorem vectorObsScore_def [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ)
    (z : (X → ℝ) × (Fin k → Fin m → ℝ)) :
    vectorObsScore n₀ n F φStar z =
      n₀ • (z.1 - φStar) +
        ∑ i : Fin k, n i • (F i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) := by rfl

private lemma vectorObsScore_apply_eq [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (z : (X → ℝ) × (Fin k → Fin m → ℝ)) (y : X) :
    vectorObsScore n₀ n F φStar z y =
      n₀ * (z.1 y - φStar y) +
        ∑ i : Fin k, ∑ j : Fin m,
          (n i * F i y j) * (z.2 i j - ((F i).transpose *ᵥ φStar) j) := by
  set mφ : Fin k → Fin m → ℝ := fun i j ↦ ((F i).transpose *ᵥ φStar) j
  rw [vectorObsScore_def]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : (F i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) y =
      ∑ j : Fin m, F i y j * (z.2 i j - mφ i j) := by simp [mulVec, dotProduct, mφ]
  rw [hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [mφ]; ring

/-- The vector MLE error equals the inverse Fisher precision matrix applied to the score vector:
$\tilde{\boldsymbol{\phi}}_{\mathrm{ML}}(z) - \boldsymbol{\phi}^* = A^{-1} S(z)$. -/
theorem vectorMLEFromObs_sub_eq_inv_mulVec_score [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i)
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, (F i).transpose * F i = 1)
    (φStar : X → ℝ) (z : (X → ℝ) × (Fin k → Fin m → ℝ)) :
    vectorMLEFromObs n₀ n F z - φStar =
      (vectorPrecisionMatrix n₀ n F)⁻¹ *ᵥ vectorObsScore n₀ n F φStar z := by
  have hFdet : ∀ i, IsUnit ((F i).transpose * F i).det :=
    fun i ↦ isUnit_det_of_transpose_mul_self_eq_one (hF i)
  have hinv1 : ∀ i, ((F i).transpose * F i)⁻¹ = 1 := fun i ↦ by
    rw [hF i]; exact Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hscore : vectorObsScore n₀ n F φStar z =
      (n₀ • z.1 + ∑ i : Fin k, n i • ((F i * ((F i).transpose * F i)⁻¹) *ᵥ z.2 i)) -
        vectorPrecisionMatrix n₀ n F *ᵥ φStar := by
    rw [vectorObsScore_def, vectorPrecisionMatrix_def, add_mulVec, smul_mulVec, one_mulVec,
      sum_mulVec]
    ext x
    have hproj : ∀ i : Fin k, ((n i • vectorProjMatrix (F i)) *ᵥ φStar) x =
        n i * (F i *ᵥ ((F i).transpose *ᵥ φStar)) x := fun i ↦ by
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul,
        vectorProjMatrix_of_transpose_mul_self_eq_one (hF i), mulVec_mulVec]
    have hterm : ∀ i : Fin k, n i * (F i *ᵥ (z.2 i - (F i).transpose *ᵥ φStar)) x =
        n i * ((F i * ((F i).transpose * F i)⁻¹) *ᵥ z.2 i) x -
          n i * (F i *ᵥ ((F i).transpose *ᵥ φStar)) x := fun i ↦ by
      rw [hinv1 i, Matrix.mul_one, mulVec_sub, Pi.sub_apply, mul_sub]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp_rw [hproj, hterm, Finset.sum_sub_distrib]; ring
  rw [hscore, mulVec_sub, mulVec_mulVec, inv_mul_vectorPrecisionMatrix hFdet hn₀ hn, one_mulVec,
    vectorMLEFromObs_def]

private lemma pi_gaussianReal_shift_eq_withDensity {ι : Type*} [Fintype ι] (m δ : ι → ℝ)
    {v : NNReal} (hv : v ≠ 0) :
    (Measure.pi fun i ↦ gaussianReal (m i + δ i) v) =
      (Measure.pi fun i ↦ gaussianReal (m i) v).withDensity (fun u ↦ ENNReal.ofReal (Real.exp
        (∑ i : ι, (δ i * (u i - m i) / (v : ℝ) - δ i ^ 2 / (2 * (v : ℝ)))))) := by
  have h1 : ∀ i : ι, gaussianReal (m i + δ i) v = (gaussianReal (m i) v).withDensity
      (fun u ↦ ENNReal.ofReal (Real.exp (δ i * (u - m i) / (v : ℝ) -
        δ i ^ 2 / (2 * (v : ℝ))))) := fun i ↦ by
    rw [gaussianReal_of_var_ne_zero (m i + δ i) hv, gaussianReal_of_var_ne_zero (m i) hv,
      ← withDensity_mul]
    · congr 1; ext u; simp only [Pi.mul_apply, gaussianPDF_def]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg (m i) v u)]; congr 1
      simp only [gaussianPDFReal_def]; rw [mul_assoc _ (Real.exp _), ← Real.exp_add]; congr 2
      have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv; field_simp [hv0]; ring
    · exact measurable_gaussianPDF (m i) v
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((((measurable_id.sub_const _).const_mul _).div_const _).sub_const _))
  have hsf : ∀ i : ι, SigmaFinite ((gaussianReal (m i) v).withDensity (fun u ↦
      ENNReal.ofReal (Real.exp (δ i * (u - m i) / (v : ℝ) - δ i ^ 2 / (2 * (v : ℝ)))))) :=
    fun i ↦ by rw [← h1 i]; infer_instance
  have hmeas : ∀ i : ι, Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp
      (δ i * (u - m i) / (v : ℝ) - δ i ^ 2 / (2 * (v : ℝ))))) := fun i ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((((measurable_id.sub_const _).const_mul _).div_const _).sub_const _))
  simp_rw [h1]
  rw [TauCeti.pi_withDensity _ hmeas]
  congr 1; ext u; rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
  congr 1; rw [← Real.exp_sum]

private lemma vectorObsMeasure_shift_eq_withDensity [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (y : X) (t : ℝ) :
    vectorObsMeasure n₀ n F (φStar + t • (Pi.single y (1 : ℝ) : X → ℝ)) =
      (vectorObsMeasure n₀ n F φStar).withDensity (fun z ↦
        ENNReal.ofReal (Real.exp
          (t * vectorObsScore n₀ n F φStar z y -
            t ^ 2 / 2 * (n₀ + ∑ i : Fin k, n i * ∑ j : Fin m, (F i y j) ^ 2)))) := by
  have hv₀ : Real.toNNReal n₀⁻¹ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith [inv_pos.mpr hn₀]
  have hv₀_coe : (Real.toNNReal n₀⁻¹ : ℝ) = n₀⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hn₀.le)
  have hvi : ∀ i, Real.toNNReal (n i)⁻¹ ≠ 0 := fun i ↦ by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith [inv_pos.mpr (hn i)]
  have hvi_coe : ∀ i, (Real.toNNReal (n i)⁻¹ : ℝ) = (n i)⁻¹ :=
    fun i ↦ Real.coe_toNNReal _ (inv_nonneg.mpr (hn i).le)
  set e_y : X → ℝ := Pi.single y (1 : ℝ)
  set r₁ : (X → ℝ) → ℝ := fun u ↦ Real.exp (t * n₀ * (u y - φStar y) - t ^ 2 / 2 * n₀)
  set r₂i : Fin k → (Fin m → ℝ) → ℝ := fun i s ↦ Real.exp (∑ j : Fin m,
    (t * (n i * F i y j * (s j - ((F i).transpose *ᵥ φStar) j)) -
      t ^ 2 / 2 * (n i * (F i y j) ^ 2)))
  set r₂ : (Fin k → Fin m → ℝ) → ℝ := fun s ↦ Real.exp (∑ i : Fin k, ∑ j : Fin m,
    (t * (n i * F i y j * (s i j - ((F i).transpose *ᵥ φStar) j)) -
      t ^ 2 / 2 * (n i * (F i y j) ^ 2)))
  have hr₁_meas : Measurable fun u ↦ ENNReal.ofReal (r₁ u) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((((measurable_pi_apply y).sub_const _).const_mul _).sub_const _))
  have hr₂i_meas : ∀ i, Measurable fun s ↦ ENNReal.ofReal (r₂i i s) := fun i ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum univ fun j _ ↦
      ((((measurable_pi_apply j).sub_const _).const_mul _).const_mul _).sub_const _))
  have hcoord : ∀ i j, Measurable (fun s : Fin k → Fin m → ℝ ↦ s i j) :=
    fun i j ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hr₂_meas : Measurable fun s ↦ ENNReal.ofReal (r₂ s) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (Finset.measurable_sum univ fun i _ ↦ Finset.measurable_sum univ fun j _ ↦
        ((((hcoord i j).sub_const _).const_mul _).const_mul _).sub_const _))
  have h_fst : gaussianInfoMeasure n₀ (φStar + t • e_y) =
      (gaussianInfoMeasure n₀ φStar).withDensity (fun u ↦ ENNReal.ofReal (r₁ u)) := by
    rw [gaussianInfoMeasure_def, gaussianInfoMeasure_def]
    have hshift : (fun x : X ↦ gaussianReal ((φStar + t • e_y) x) (Real.toNNReal n₀⁻¹)) =
        fun x : X ↦ gaussianReal (φStar x + t * e_y x) (Real.toNNReal n₀⁻¹) :=
      funext fun x ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hshift, pi_gaussianReal_shift_eq_withDensity φStar (fun x ↦ t * e_y x) hv₀]
    congr 1; ext u; congr 2; rw [Finset.sum_eq_single y]
    · simp only [e_y, Pi.single_eq_same, mul_one, hv₀_coe]; field_simp [hn₀.ne']
    · intro x _ hxy; simp [e_y, Pi.single_eq_of_ne hxy]
    · intro hy; exact absurd (mem_univ y) hy
  have h_snd_i : ∀ i : Fin k,
      (Measure.pi fun j : Fin m ↦
          gaussianReal (((F i).transpose *ᵥ (φStar + t • e_y)) j) (Real.toNNReal (n i)⁻¹)) =
        (Measure.pi fun j : Fin m ↦
          gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)).withDensity
          (fun s ↦ ENNReal.ofReal (r₂i i s)) := fun i ↦ by
    have hdot : ∀ j : Fin m, ((F i).transpose *ᵥ (φStar + t • e_y)) j =
        ((F i).transpose *ᵥ φStar) j + t * F i y j := fun j ↦ by
      have he : ((F i).transpose *ᵥ e_y) j = F i y j := by
        rw [mulVec, dotProduct_single, Matrix.transpose_apply, mul_one]
      rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    simp_rw [hdot]
    rw [pi_gaussianReal_shift_eq_withDensity (fun j ↦ ((F i).transpose *ᵥ φStar) j)
      (fun j ↦ t * F i y j) (hvi i)]
    congr 1; ext s; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hvi_coe i]; field_simp [(hn i).ne']
  have h_snd :
      (Measure.pi fun i : Fin k ↦ Measure.pi fun j : Fin m ↦
          gaussianReal (((F i).transpose *ᵥ (φStar + t • e_y)) j) (Real.toNNReal (n i)⁻¹)) =
        (Measure.pi fun i : Fin k ↦ Measure.pi fun j : Fin m ↦
          gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)).withDensity
          (fun s ↦ ENNReal.ofReal (r₂ s)) := by
    have hsf : ∀ i : Fin k, SigmaFinite ((Measure.pi fun j : Fin m ↦
        gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)).withDensity
        (fun s ↦ ENNReal.ofReal (r₂i i s))) := fun i ↦ by rw [← h_snd_i i]; infer_instance
    simp_rw [h_snd_i]; rw [TauCeti.pi_withDensity _ hr₂i_meas]
    congr 1; ext s; rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
    congr 1; dsimp only [r₂i, r₂]; rw [← Real.exp_sum]
  rw [vectorObsMeasure_def, vectorObsMeasure_def, h_fst, h_snd]
  have : SFinite ((gaussianInfoMeasure n₀ φStar).withDensity fun u ↦ ENNReal.ofReal (r₁ u)) := by
    rw [← h_fst]; infer_instance
  have : SFinite ((Measure.pi fun i : Fin k ↦ Measure.pi fun j : Fin m ↦
      gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)).withDensity
      fun s ↦ ENNReal.ofReal (r₂ s)) := by rw [← h_snd]; infer_instance
  rw [prod_withDensity_right hr₂_meas, prod_withDensity_left hr₁_meas, ← withDensity_mul]
  · congr 1; ext z; simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; dsimp only [r₁, r₂]; rw [← Real.exp_add]; congr 1; rw [vectorObsScore_apply_eq]
    have hlin : (∑ i : Fin k, ∑ j : Fin m,
        t * (n i * F i y j * (z.2 i j - ((F i).transpose *ᵥ φStar) j))) =
        t * ∑ i : Fin k, ∑ j : Fin m,
          (n i * F i y j) * (z.2 i j - ((F i).transpose *ᵥ φStar) j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    have hquad : (∑ i : Fin k, ∑ j : Fin m, t ^ 2 / 2 * (n i * (F i y j) ^ 2)) =
        t ^ 2 / 2 * ∑ i : Fin k, n i * ∑ j : Fin m, (F i y j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib]; rw [hlin, hquad]; ring
  · exact hr₁_meas.comp measurable_fst
  · exact hr₂_meas.comp measurable_snd

private lemma integrable_exp_mul_abs_gaussianReal (m : ℝ) (v : NNReal) (α : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (α * |u|)) (gaussianReal m v) := by
  refine (integrable_add_fun (integrable_exp_mul_gaussianReal (μ := m) (v := v) α)
      (integrable_exp_mul_gaussianReal (μ := m) (v := v) (-α))).mono'
    (Real.measurable_exp.comp (continuous_abs.measurable.const_mul α)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos ((-α) * u)]
  · rw [abs_of_neg hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (α * u)]

private lemma integrable_fintype_prod_of_nonneg {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (ν i)] (f : ι → β → ℝ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i u, 0 ≤ f i u)
    (hf_int : ∀ i, Integrable (f i) (ν i)) :
    Integrable (fun x : ι → β ↦ ∏ i : ι, f i (x i)) (Measure.pi ν) := by
  refine ⟨(Finset.measurable_prod univ fun i _ ↦
      (hf_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_eq : (fun x : ι → β ↦ ‖∏ i : ι, f i (x i)‖ₑ) =
      fun x : ι → β ↦ ∏ i : ι, ENNReal.ofReal (f i (x i)) := funext fun x ↦ by
    rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ ↦ hf_nn i (x i)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hf_nn i (x i))]
  rw [h_eq, TauCeti.lintegral_fintype_prod_eq_prod ν (f := fun i u ↦ ENNReal.ofReal (f i u))
    (fun i ↦ ENNReal.measurable_ofReal.comp (hf_meas i))]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  have hi := (hf_int i).2; rw [HasFiniteIntegral] at hi
  simpa only [← Real.eNorm_eq_ofReal (hf_nn i _)] using hi

private lemma integrable_exp_absNorm_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (α : ℝ) :
    Integrable (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦
        Real.exp (α * (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|)))
      (vectorObsMeasure n₀ n F φStar) := by
  rw [vectorObsMeasure_def, gaussianInfoMeasure_def]
  have hprod : (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦
      Real.exp (α * (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|))) =
    fun z ↦ (∏ y : X, Real.exp (α * |z.1 y|)) *
      (∏ i : Fin k, ∏ j : Fin m, Real.exp (α * |z.2 i j|)) := funext fun z ↦ by
    rw [mul_add, Real.exp_add, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  have hm : Measurable (fun u : ℝ ↦ Real.exp (α * |u|)) :=
    Real.measurable_exp.comp (continuous_abs.measurable.const_mul α)
  have hm_vec : Measurable (fun s : Fin m → ℝ ↦ ∏ j : Fin m, Real.exp (α * |s j|)) :=
    Finset.measurable_prod univ fun j _ ↦ hm.comp (measurable_pi_apply j)
  exact Integrable.mul_prod (L := ℝ)
    (integrable_fintype_prod_of_nonneg (fun y ↦ gaussianReal (φStar y) (Real.toNNReal n₀⁻¹))
      (fun _ u ↦ Real.exp (α * |u|)) (fun _ ↦ hm) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun y ↦ integrable_exp_mul_abs_gaussianReal (φStar y) (Real.toNNReal n₀⁻¹) α))
    (integrable_fintype_prod_of_nonneg
      (fun i ↦ Measure.pi fun j ↦
        gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹))
      (fun _ s ↦ ∏ j : Fin m, Real.exp (α * |s j|)) (fun _ ↦ hm_vec)
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (fun i ↦ integrable_fintype_prod_of_nonneg
        (fun j ↦ gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹))
        (fun _ u ↦ Real.exp (α * |u|)) (fun _ ↦ hm) (fun _ _ ↦ (Real.exp_pos _).le)
        (fun j ↦ integrable_exp_mul_abs_gaussianReal (((F i).transpose *ᵥ φStar) j)
          (Real.toNNReal (n i)⁻¹) α)))

private lemma abs_le_two_mul_exp_of_poly [Fintype X] {k m : ℕ} {C : ℝ} (hC : 0 ≤ C) {r : ℕ}
    {val : ℝ} {z : (X → ℝ) × (Fin k → Fin m → ℝ)}
    (h : |val| ≤ C * (1 + (∑ u : X, |z.1 u| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ r)) :
    |val| ≤
      (2 * C) * Real.exp ((r : ℝ) * (∑ u : X, |z.1 u| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|)) := by
  set a := ∑ u : X, |z.1 u| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|
  have ha : 0 ≤ a := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h1 : 1 + a ^ r ≤ 2 * Real.exp ((r : ℝ) * a) := by
    have hpow : a ^ r ≤ Real.exp ((r : ℝ) * a) :=
      (pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp a]) r).trans_eq
        (Real.exp_nat_mul a r).symm
    linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg r) ha)]
  linarith [mul_le_mul_of_nonneg_left h1 hC]

private lemma abs_vectorObsScore_le [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (y : X) :
    ∃ B ≥ 0, ∃ D ≥ 0, ∀ z : (X → ℝ) × (Fin k → Fin m → ℝ),
      |vectorObsScore n₀ n F φStar z y| ≤
        B * (∑ x : X, |z.1 x| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) + D := by
  refine ⟨|n₀| + ∑ i : Fin k, ∑ j : Fin m, |n i * F i y j|,
    add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    |n₀ * φStar y| + ∑ i : Fin k, ∑ j : Fin m, |n i * F i y j * ((F i).transpose *ᵥ φStar) j|,
    add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun z ↦ ?_⟩
  set a := ∑ x : X, |z.1 x| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|
  have ha_fst : |z.1 y| ≤ a := by
    linarith [Finset.single_le_sum (fun x _ ↦ abs_nonneg (z.1 x)) (mem_univ y),
      Finset.sum_nonneg fun i (_ : i ∈ univ) ↦
        Finset.sum_nonneg fun j (_ : j ∈ univ) ↦ abs_nonneg (z.2 i j)]
  have ha_snd : ∀ i j, |z.2 i j| ≤ a := fun i j ↦ by
    have h1 := Finset.single_le_sum (fun j' _ ↦ abs_nonneg (z.2 i j')) (mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, |z.2 i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)
    linarith [Finset.sum_nonneg fun x (_ : x ∈ univ) ↦ abs_nonneg (z.1 x)]
  rw [vectorObsScore_apply_eq]
  have h0 : |n₀ * (z.1 y - φStar y)| ≤ |n₀| * a + |n₀ * φStar y| := by
    rw [mul_sub]; exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr)
  have hsum :
      |∑ i : Fin k, ∑ j : Fin m, (n i * F i y j) * (z.2 i j - ((F i).transpose *ᵥ φStar) j)| ≤
        (∑ i : Fin k, ∑ j : Fin m, |n i * F i y j|) * a +
          ∑ i : Fin k, ∑ j : Fin m, |n i * F i y j * ((F i).transpose *ᵥ φStar) j| := by
    calc |∑ i : Fin k, ∑ j : Fin m, (n i * F i y j) * (z.2 i j - ((F i).transpose *ᵥ φStar) j)|
        ≤ ∑ i : Fin k, ∑ j : Fin m,
            |(n i * F i y j) * (z.2 i j - ((F i).transpose *ᵥ φStar) j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin k, ∑ j : Fin m,
            (|n i * F i y j| * a + |n i * F i y j * ((F i).transpose *ᵥ φStar) j|) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [mul_sub]; exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact ha_snd i j)
      _ = (∑ i : Fin k, ∑ j : Fin m, |n i * F i y j|) * a +
            ∑ i : Fin k, ∑ j : Fin m, |n i * F i y j * ((F i).transpose *ᵥ φStar) j| := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith [abs_add_le (n₀ * (z.1 y - φStar y))
    (∑ i : Fin k, ∑ j : Fin m, (n i * F i y j) * (z.2 i j - ((F i).transpose *ᵥ φStar) j))]

private lemma integral_vectorObsScore_eq_zero [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) (y : X) :
    ∫ z, vectorObsScore n₀ n F φStar z y ∂(vectorObsMeasure n₀ n F φStar) = 0 := by
  have hs := fun i j ↦
    ((memLp_snd_sub_vectorObsMeasure n₀ n F φStar i j).integrable one_le_two).const_mul
      (n i * F i y j)
  simp_rw [vectorObsScore_apply_eq]
  rw [integral_add
      (((memLp_fst_sub_vectorObsMeasure n₀ n F φStar y).integrable one_le_two).const_mul _)
      (integrable_sum_fun univ fun i _ ↦ integrable_sum_fun univ fun j _ ↦ hs i j),
    integral_const_mul, integral_fst_sub_vectorObsMeasure, mul_zero, zero_add,
    integral_sum_fun univ fun i _ ↦ integrable_sum_fun univ fun j _ ↦ hs i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [integral_sum_fun univ fun j _ ↦ hs i j]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, integral_snd_sub_vectorObsMeasure, mul_zero]

/-- **Multivariate Gaussian Score Identity for Vector Transmission**: For any measurable, unbiased
estimator $T$ with polynomial growth, differentiating $\mathbb{E}_{\boldsymbol{\phi}}[T(z)_x] =
\phi_x$ under the integral sign yields
$$\mathbb{E}_{\boldsymbol{\phi}^*}\!\left[(T(z)_x - \phi^*_x) S(z)_y\right] =
\delta_{x, y}.$$ -/
theorem integral_sub_mul_vectorScore_eq_kronecker [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ)
    {T : (X → ℝ) × (Fin k → Fin m → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(vectorObsMeasure n₀ n F φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ r))
    (x y : X) :
    ∫ z, (T z x - φStar x) * vectorObsScore n₀ n F φStar z y
      ∂(vectorObsMeasure n₀ n F φStar) = if x = y then 1 else 0 := by
  rcases hT_poly with ⟨C, hC, r, hT_bound⟩
  rcases abs_vectorObsScore_le n₀ n F φStar y with ⟨B, hB, D, hD, hS_bound⟩
  set ν := vectorObsMeasure n₀ n F φStar
  set S : (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun z ↦ vectorObsScore n₀ n F φStar z y
  set q : ℝ := n₀ + ∑ i : Fin k, n i * ∑ j : Fin m, (F i y j) ^ 2
  have hq_nn : 0 ≤ q := add_nonneg hn₀.le (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hn i).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  set L : ℝ → (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun t z ↦ Real.exp (t * S z - t ^ 2 / 2 * q)
  set G : ℝ → (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun t z ↦ L t z * T z x
  set G' : ℝ → (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun t z ↦ (S z - t * q) * L t z * T z x
  have hS_eq : S = fun z ↦ n₀ * (z.1 y - φStar y) +
      ∑ i : Fin k, ∑ j : Fin m, (n i * F i y j) * (z.2 i j - ((F i).transpose *ᵥ φStar) j) :=
    funext fun z ↦ vectorObsScore_apply_eq n₀ n F φStar z y
  have hcoord : ∀ i j, Measurable (fun z : (X → ℝ) × (Fin k → Fin m → ℝ) ↦ z.2 i j) :=
    fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hS_meas : Measurable S := by
    rw [hS_eq]; exact ((((measurable_pi_apply y).comp measurable_fst).sub_const _).const_mul _).add
      (Finset.measurable_sum univ fun i _ ↦ Finset.measurable_sum univ fun j _ ↦
        (((hcoord i j).sub_const _).const_mul _))
  have hL_meas : ∀ t, Measurable (L t) := fun t ↦
    Real.measurable_exp.comp ((hS_meas.const_mul t).sub_const _)
  have hG_meas : ∀ t, AEStronglyMeasurable (G t) ν := fun t ↦
    ((hL_meas t).mul (hT_meas x)).aestronglyMeasurable
  have hG'_meas : AEStronglyMeasurable (G' 0) ν :=
    (((hS_meas.sub_const _).mul (hL_meas 0)).mul (hT_meas x)).aestronglyMeasurable
  have hG0_int : Integrable (G 0) ν :=
    ((integrable_exp_absNorm_vectorObsMeasure n₀ n F φStar (r : ℝ)).const_mul (2 * C)).mono'
      (hG_meas 0) (Filter.Eventually.of_forall fun z ↦ by
        simpa [G, L, Real.norm_eq_abs] using abs_le_two_mul_exp_of_poly hC (hT_bound z x))
  set K : ℝ := (1 + q) * (2 * C) * Real.exp (2 * D)
  set bound : (X → ℝ) × (Fin k → Fin m → ℝ) → ℝ := fun z ↦
    K * Real.exp ((2 * B + (r : ℝ)) * (∑ u : X, |z.1 u| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|))
  have hbound_int : Integrable bound ν :=
    (integrable_exp_absNorm_vectorObsMeasure n₀ n F φStar (2 * B + (r : ℝ))).const_mul K
  have h_bound : ∀ᵐ z ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖G' t z‖ ≤ bound z :=
    Filter.Eventually.of_forall fun z t ht ↦ by
      set a := ∑ u : X, |z.1 u| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|
      have ht_abs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hL_le : L t z ≤ Real.exp |S z| := Real.exp_le_exp.mpr <| by
        have h1 : t * S z ≤ |t| * |S z| := (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 : |t| * |S z| ≤ |S z| := by nlinarith [abs_nonneg (S z)]
        linarith [mul_nonneg (div_nonneg (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 2)) hq_nn]
      have hcoeff_le : |S z - t * q| ≤ (1 + q) * Real.exp |S z| := by
        have h1 : |S z - t * q| ≤ |S z| + |t| * q :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hq_nn])
        have h2 : |S z| ≤ Real.exp |S z| := by linarith [Real.add_one_le_exp |S z|]
        nlinarith [Real.one_le_exp (abs_nonneg (S z))]
      have hexp2 : Real.exp (2 * |S z|) ≤ Real.exp (2 * D) * Real.exp ((2 * B) * a) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hS_bound z])
      rw [Real.norm_eq_abs, show G' t z = (S z - t * q) * L t z * T z x from rfl,
        abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have he2 : Real.exp |S z| * Real.exp |S z| = Real.exp (2 * |S z|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hadd : Real.exp ((2 * B) * a) * Real.exp ((r : ℝ) * a) =
          Real.exp ((2 * B + (r : ℝ)) * a) := by rw [← Real.exp_add]; congr 1; ring
      calc |S z - t * q| * L t z * |T z x|
          ≤ ((1 + q) * Real.exp |S z|) * Real.exp |S z| * ((2 * C) * Real.exp ((r : ℝ) * a)) := by
              gcongr; exact abs_le_two_mul_exp_of_poly hC (hT_bound z x)
        _ = (1 + q) * (2 * C) * Real.exp (2 * |S z|) * Real.exp ((r : ℝ) * a) := by
              linear_combination (1 + q) * (2 * C) * Real.exp ((r : ℝ) * a) * he2
        _ ≤ (1 + q) * (2 * C) * (Real.exp (2 * D) * Real.exp ((2 * B) * a)) *
              Real.exp ((r : ℝ) * a) := by gcongr
        _ = bound z := by
              simp only [bound, K]; linear_combination (1 + q) * (2 * C) * Real.exp (2 * D) * hadd
  have h_diff : ∀ᵐ z ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s ↦ G s z) (G' t z) t :=
    Filter.Eventually.of_forall fun z t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * S z) (S z) t := by
        simpa using (hasDerivAt_id t).mul_const (S z)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * q) (t * q) t := by
        have hp := ((hasDerivAt_pow 2 t).div_const 2).mul_const q
        rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 * q = t * q by norm_num] at hp
      exact (by simpa [L, mul_comm] using (h1.sub h2).exp :
        HasDerivAt (fun s : ℝ ↦ L s z) ((S z - t * q) * L t z) t).mul_const (T z x)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (Filter.Eventually.of_forall hG_meas)
    hG0_int hG'_meas h_bound hbound_int h_diff).2
  set e_y : X → ℝ := Pi.single y (1 : ℝ)
  have hG_eval : ∀ t : ℝ, ∫ z, G t z ∂ν = φStar x + t * e_y x := fun t ↦ by
    have h_unb_t := hT_unb (φStar + t • e_y) x
    rw [vectorObsMeasure_shift_eq_withDensity hn₀ hn F φStar y t] at h_unb_t
    change ∫ z, T z x ∂(ν.withDensity fun z ↦ ENNReal.ofReal (L t z)) = (φStar + t • e_y) x
      at h_unb_t
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z ↦ ENNReal.ofReal (L t z))
      (ENNReal.measurable_ofReal.comp (hL_meas t))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h_unb_t
    simp_rw [show ∀ z, (ENNReal.ofReal (L t z)).toReal • T z x = G t z from fun z ↦ by
      simp [G, L, ENNReal.toReal_ofReal (Real.exp_pos _).le]] at h_unb_t
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h_unb_t
  have h_eq : ∫ z, T z x * S z ∂ν = e_y x := by
    have hrhs : HasDerivAt (fun t : ℝ ↦ ∫ z, G t z ∂ν) (e_y x) 0 := by
      simp_rw [hG_eval]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e_y x)).const_add (φStar x)
    simpa [G', L, mul_comm] using hderiv_int.unique hrhs
  have hTS_int : Integrable (fun z ↦ T z x * S z) ν :=
    hbound_int.mono' ((hT_meas x).mul hS_meas).aestronglyMeasurable (h_bound.mono fun z hz ↦ by
      simpa [G', L, mul_comm] using hz 0 (Metric.mem_ball_self zero_lt_one))
  have hS_int : Integrable S ν := by
    rw [hS_eq]; exact integrable_add_fun
      (((memLp_fst_sub_vectorObsMeasure n₀ n F φStar y).integrable one_le_two).const_mul _)
      (integrable_sum_fun univ fun i _ ↦ integrable_sum_fun univ fun j _ ↦
        ((memLp_snd_sub_vectorObsMeasure n₀ n F φStar i j).integrable one_le_two).const_mul _)
  rw [show (fun z ↦ (T z x - φStar x) * vectorObsScore n₀ n F φStar z y) =
      fun z ↦ T z x * S z - φStar x * S z from funext fun z ↦ by dsimp only [S]; ring,
    integral_sub hTS_int (hS_int.const_mul (φStar x)), integral_const_mul,
    integral_vectorObsScore_eq_zero, mul_zero, sub_zero, h_eq]
  by_cases hxy : x = y <;> simp [e_y, hxy]

/-- **Orthogonal EPR Decomposition for Regular Unbiased Vector Estimators**: For any measurable,
unbiased estimator $T$ with polynomial growth and any matrix $\mathbf{H}$,
$$\mathbb{E}_{\mathtt{G}}\!\left[(T - \boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H}
(T - \boldsymbol{\phi}^*)\right] =
\mathrm{tr}\!\left(\mathbf{H} A^{-1}\right) +
\mathbb{E}_{\mathtt{G}}\!\left[(T - \tilde{\boldsymbol{\phi}}_{\mathrm{ML}})^{\mathrm{T}}
\mathbf{H} (T - \tilde{\boldsymbol{\phi}}_{\mathrm{ML}})\right].$$ -/
theorem integral_vector_epr_eq_trace_inv_add_excess [Fintype X] [DecidableEq X] {k m : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, (F i).transpose * F i = 1)
    (φStar : X → ℝ) (H : Matrix X X ℝ)
    {T : (X → ℝ) × (Fin k → Fin m → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(vectorObsMeasure n₀ n F φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ r)) :
    ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(vectorObsMeasure n₀ n F φStar) =
      (H * (vectorPrecisionMatrix n₀ n F)⁻¹).trace +
        ∫ z, (T z - vectorMLEFromObs n₀ n F z) ⬝ᵥ
          (H *ᵥ (T z - vectorMLEFromObs n₀ n F z)) ∂(vectorObsMeasure n₀ n F φStar) := by
  rcases hT_poly with ⟨C, hC, r, hT_bound⟩
  have hFdet : ∀ i, IsUnit ((F i).transpose * F i).det :=
    fun i ↦ isUnit_det_of_transpose_mul_self_eq_one (hF i)
  set ν := vectorObsMeasure n₀ n F φStar; set A := vectorPrecisionMatrix n₀ n F
  set M : (X → ℝ) × (Fin k → Fin m → ℝ) → X → ℝ := vectorMLEFromObs n₀ n F
  set u : (X → ℝ) × (Fin k → Fin m → ℝ) → X → ℝ := fun z ↦ M z - φStar
  set d : (X → ℝ) × (Fin k → Fin m → ℝ) → X → ℝ := fun z ↦ T z - M z
  have hpoly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ r) :=
    ⟨C, hC, r, hT_bound⟩
  have hu_lin : ∀ z x, u z x = ((n₀ • A⁻¹) *ᵥ (z.1 - φStar) +
      ∑ i : Fin k, (n i • (A⁻¹ * F i * ((F i).transpose * F i)⁻¹)) *ᵥ
        (z.2 i - (F i).transpose *ᵥ φStar)) x := fun z x ↦ by
    have h1 := congr_fun (unbiased_linearVector_sub_eq
      (isUnbiasedLinearVectorEstimator_mle hFdet hn₀ (fun i ↦ (hn i).le)) φStar z) x
    simpa [u, M, congr_fun (vectorMLEFromObs_eq_linear n₀ n F z) x] using h1
  have hu_memLp : ∀ x, MemLp (fun z ↦ u z x) 2 ν := fun x ↦
    (memLp_linearVector_err n₀ n F φStar (n₀ • A⁻¹)
      (fun i ↦ n i • (A⁻¹ * F i * ((F i).transpose * F i)⁻¹)) x).ae_eq
      (Filter.Eventually.of_forall fun z ↦ (hu_lin z x).symm)
  have hT_sub_memLp : ∀ x, MemLp (fun z ↦ T z x - φStar x) 2 ν := fun x ↦
    memLp_sub_fun ((memLp_two_iff_integrable_sq (hT_meas x).aestronglyMeasurable).mpr <|
      ((integrable_exp_absNorm_vectorObsMeasure n₀ n F φStar (2 * r : ℝ)).const_mul
        ((2 * C) ^ 2)).mono' ((hT_meas x).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ by
          set a := ∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          calc |T z x| ^ 2 ≤ ((2 * C) * Real.exp ((r : ℝ) * a)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_le_two_mul_exp_of_poly hC (hT_bound z x)) 2
            _ = (2 * C) ^ 2 * Real.exp ((2 * r : ℝ) * a) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring))
      (memLp_const (φStar x))
  have hd_memLp : ∀ x, MemLp (fun z ↦ d z x) 2 ν := fun x ↦
    (memLp_sub_fun (hT_sub_memLp x) (hu_memLp x)).ae_eq
      (Filter.Eventually.of_forall fun z ↦ by simp [d, u])
  have hS_memLp : ∀ y, MemLp (fun z ↦ vectorObsScore n₀ n F φStar z y) 2 ν := fun y ↦
    (memLp_add_fun ((memLp_fst_sub_vectorObsMeasure n₀ n F φStar y).const_mul n₀)
      (memLp_sum_fun univ fun i _ ↦ memLp_sum_fun univ fun j _ ↦
        (memLp_snd_sub_vectorObsMeasure n₀ n F φStar i j).const_mul (n i * F i y j))).ae_eq
      (Filter.Eventually.of_forall fun z ↦ (vectorObsScore_apply_eq n₀ n F φStar z y).symm)
  have hdu_zero : ∀ x₁ x₂, ∫ z, d z x₁ * u z x₂ ∂ν = 0 := fun x₁ x₂ ↦ by
    have hTu : ∫ z, (T z x₁ - φStar x₁) * u z x₂ ∂ν = A⁻¹ x₂ x₁ := by
      have hu_eq : ∀ z, u z x₂ = ∑ y : X, A⁻¹ x₂ y * vectorObsScore n₀ n F φStar z y := fun z ↦ by
        simpa [u, M, A, mulVec, dotProduct] using congr_fun
          (vectorMLEFromObs_sub_eq_inv_mulVec_score hn₀ (fun i ↦ (hn i).le) hF φStar z) x₂
      have hexp : (fun z ↦ (T z x₁ - φStar x₁) * u z x₂) = fun z ↦
          ∑ y : X, A⁻¹ x₂ y * ((T z x₁ - φStar x₁) * vectorObsScore n₀ n F φStar z y) :=
        funext fun z ↦ by rw [hu_eq z, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, integral_sum_fun univ (f := fun y z ↦ A⁻¹ x₂ y *
            ((T z x₁ - φStar x₁) * vectorObsScore n₀ n F φStar z y)) fun y _ ↦
          (integrable_mul_fun (hT_sub_memLp x₁) (hS_memLp y)).const_mul (A⁻¹ x₂ y)]
      have hterm : ∀ y : X,
          ∫ z, A⁻¹ x₂ y * ((T z x₁ - φStar x₁) * vectorObsScore n₀ n F φStar z y) ∂ν =
            if x₁ = y then A⁻¹ x₂ y else 0 := fun y ↦ by
        rw [integral_const_mul,
          integral_sub_mul_vectorScore_eq_kronecker hn₀ hn F φStar hT_meas hT_unb hpoly]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ x₁) h]
    have huu : ∫ z, u z x₁ * u z x₂ ∂ν = A⁻¹ x₁ x₂ := by
      simp_rw [hu_lin]
      rw [integral_linearVector_err_mul_eq_cov hn₀ hn hF,
        linearVectorCovMatrix_mle_eq_inv hFdet hn₀ hn]
    rw [show (fun z ↦ d z x₁ * u z x₂) = fun z ↦ (T z x₁ - φStar x₁) * u z x₂ - u z x₁ * u z x₂
          from funext fun z ↦ by simp only [d, u, Pi.sub_apply]; ring,
      integral_sub (integrable_mul_fun (hT_sub_memLp x₁) (hu_memLp x₂))
        (integrable_mul_fun (hu_memLp x₁) (hu_memLp x₂)), hTu, huu]
    have hsym := congr_fun (congr_fun (isSymm_inv_vectorPrecisionMatrix n₀ n F) x₁) x₂
    simp only [Matrix.transpose_apply] at hsym; rw [hsym, sub_self]
  have hsplit : (fun z ↦ (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar))) = fun z ↦
      ((u z ⬝ᵥ (H *ᵥ u z) + u z ⬝ᵥ (H *ᵥ d z)) + d z ⬝ᵥ (H *ᵥ u z)) + d z ⬝ᵥ (H *ᵥ d z) :=
    funext fun z ↦ by
      rw [show T z - φStar = u z + d z by ext x; simp [u, d],
        mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
  have iuu := integrable_bilinear_fun H hu_memLp hu_memLp
  have iud := integrable_bilinear_fun H hu_memLp hd_memLp
  have idu := integrable_bilinear_fun H hd_memLp hu_memLp
  have idd := integrable_bilinear_fun H hd_memLp hd_memLp
  have hint_ud : ∫ z, u z ⬝ᵥ (H *ᵥ d z) ∂ν = 0 := by
    rw [integral_bilinear_eq_sum H hu_memLp hd_memLp]
    exact Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦ by
      simp_rw [mul_comm (u _ x₁) (d _ x₂), hdu_zero x₂ x₁, mul_zero]
  have hint_du : ∫ z, d z ⬝ᵥ (H *ᵥ u z) ∂ν = 0 := by
    rw [integral_bilinear_eq_sum H hd_memLp hu_memLp]
    exact Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦ by rw [hdu_zero x₁ x₂]; ring
  rw [hsplit, integral_add (integrable_add_fun (integrable_add_fun iuu iud) idu) idd,
    integral_add (integrable_add_fun iuu iud) idu, integral_add iuu iud,
    hint_ud, hint_du, add_zero, add_zero,
    integral_vectorMLEFromObs_epr_eq_trace_inv hn₀ hn hF φStar H]

/-- The sample-size-weighted vector MLE `vectorMLEFromObs` satisfies all three regularity and
unbiasedness hypotheses of the multivariate Gaussian Cramér–Rao bound: coordinatewise
measurability, exact unbiasedness under `vectorObsMeasure`, and degree-`1` polynomial growth. -/
theorem vectorMLEFromObs_isRegularUnbiased [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i)
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, (F i).transpose * F i = 1) :
    (∀ x, Measurable (fun z ↦ vectorMLEFromObs n₀ n F z x)) ∧
      (∀ φ x, ∫ z, vectorMLEFromObs n₀ n F z x ∂(vectorObsMeasure n₀ n F φ) = φ x) ∧
      (∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
        |vectorMLEFromObs n₀ n F z x| ≤
          C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ r)) := by
  set L₀ : Matrix X X ℝ := n₀ • (vectorPrecisionMatrix n₀ n F)⁻¹
  set W : Fin k → Matrix X (Fin m) ℝ :=
    fun i ↦ n i • ((vectorPrecisionMatrix n₀ n F)⁻¹ * F i * ((F i).transpose * F i)⁻¹)
  have hexp : ∀ x z, vectorMLEFromObs n₀ n F z x =
      (∑ y : X, L₀ x y * z.1 y) + ∑ i : Fin k, ∑ j : Fin m, W i x j * z.2 i j := fun x z ↦ by
    have hlin := congr_fun (vectorMLEFromObs_eq_linear n₀ n F z) x
    simp only [hlin, L₀, W, Pi.add_apply, mulVec, dotProduct, Finset.sum_apply]
  refine ⟨fun x ↦ ?_, fun φ x ↦ integral_vectorMLEFromObs_eq_self hn₀ hn hF φ x, ?_⟩
  · simp_rw [hexp x]
    exact (Finset.measurable_sum univ fun y _ ↦
        measurable_const.mul ((measurable_pi_apply y).comp measurable_fst)).add
      (Finset.measurable_sum univ fun i _ ↦ Finset.measurable_sum univ fun j _ ↦
        measurable_const.mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))
  · set C : ℝ := (∑ x : X, ∑ y : X, |L₀ x y|) + ∑ x : X, ∑ i : Fin k, ∑ j : Fin m, |W i x j|
    have hL_nn : ∀ x, 0 ≤ ∑ y : X, |L₀ x y| := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hW_nn : ∀ x, 0 ≤ ∑ i : Fin k, ∑ j : Fin m, |W i x j| := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun x _ ↦ hL_nn x)
      (Finset.sum_nonneg fun x _ ↦ hW_nn x)
    have hL_le : ∀ x y, |L₀ x y| ≤ C := fun x y ↦ by
      linarith [Finset.single_le_sum (f := fun y' ↦ |L₀ x y'|) (fun _ _ ↦ abs_nonneg _)
          (mem_univ y),
        Finset.single_le_sum (f := fun x' ↦ ∑ y' : X, |L₀ x' y'|) (fun x' _ ↦ hL_nn x')
          (mem_univ x),
        Finset.sum_nonneg fun x' (_ : x' ∈ univ) ↦ hW_nn x']
    have hW_le : ∀ x i j, |W i x j| ≤ C := fun x i j ↦ by
      linarith [Finset.single_le_sum (f := fun j' ↦ |W i x j'|) (fun _ _ ↦ abs_nonneg _)
          (mem_univ j),
        Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, |W i' x j'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i),
        Finset.single_le_sum (f := fun x' ↦ ∑ i' : Fin k, ∑ j' : Fin m, |W i' x' j'|)
          (fun x' _ ↦ hW_nn x') (mem_univ x),
        Finset.sum_nonneg fun x' (_ : x' ∈ univ) ↦ hL_nn x']
    refine ⟨C, hC, 1, fun z x ↦ ?_⟩
    calc |vectorMLEFromObs n₀ n F z x|
        ≤ (∑ y : X, |L₀ x y * z.1 y|) + ∑ i : Fin k, ∑ j : Fin m, |W i x j * z.2 i j| := by
            rw [hexp x z]; exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
              ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ (∑ y : X, C * |z.1 y|) + ∑ i : Fin k, ∑ j : Fin m, C * |z.2 i j| := add_le_add
            (Finset.sum_le_sum fun y _ ↦ by rw [abs_mul]; gcongr; exact hL_le x y)
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; gcongr; exact hW_le x i j)
      _ ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ 1) := by
            simp_rw [← Finset.mul_sum]; rw [pow_one]; nlinarith

/-- **Section IV Multivariate Gaussian Cramér–Rao Lower Bound**: For every positive semidefinite
matrix $\mathbf{H}$, orthonormal-column statistic matrices $\bm{F}_i$, and every measurable,
unbiased estimator $T$ with polynomial growth (possibly nonlinear),
$$\mathrm{tr}\!\left(\mathbf{H} A^{-1}\right) \le
\mathbb{E}_{\mathtt{G}}\!\left[(T - \boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H}
(T - \boldsymbol{\phi}^*)\right].$$ -/
theorem theorem2_vector_cramerRao_trace_le [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, (F i).transpose * F i = 1)
    (φStar : X → ℝ) {H : Matrix X X ℝ} (hH : H.PosSemidef)
    {T : (X → ℝ) × (Fin k → Fin m → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(vectorObsMeasure n₀ n F φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ r)) :
    (H * (vectorPrecisionMatrix n₀ n F)⁻¹).trace ≤
      ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(vectorObsMeasure n₀ n F φStar) := by
  rw [integral_vector_epr_eq_trace_inv_add_excess hn₀ hn hF φStar H hT_meas hT_unb hT_poly]
  have hexcess : 0 ≤ ∫ z, (T z - vectorMLEFromObs n₀ n F z) ⬝ᵥ
      (H *ᵥ (T z - vectorMLEFromObs n₀ n F z)) ∂(vectorObsMeasure n₀ n F φStar) :=
    integral_nonneg fun z ↦ by
      simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (T z - vectorMLEFromObs n₀ n F z)
  linarith

/-- **Section IV Efficiency and Optimality of the Vector MLE**: Among all measurable, unbiased
estimators $T$ with polynomial growth (possibly nonlinear), the sample-size-weighted vector MLE
`vectorMLEFromObs` achieves the minimum $\mathbf{H}$-weighted EPR. -/
theorem theorem2_vector_cramerRao_mle_le [Fintype X] [DecidableEq X] {k m : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i)
    {F : Fin k → Matrix X (Fin m) ℝ} (hF : ∀ i, (F i).transpose * F i = 1)
    (φStar : X → ℝ) {H : Matrix X X ℝ} (hH : H.PosSemidef)
    {T : (X → ℝ) × (Fin k → Fin m → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(vectorObsMeasure n₀ n F φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, ∑ j : Fin m, |z.2 i j|) ^ r)) :
    ∫ z, (vectorMLEFromObs n₀ n F z - φStar) ⬝ᵥ
        (H *ᵥ (vectorMLEFromObs n₀ n F z - φStar))
      ∂(vectorObsMeasure n₀ n F φStar) ≤
      ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(vectorObsMeasure n₀ n F φStar) := by
  rw [integral_vectorMLEFromObs_epr_eq_trace_inv hn₀ hn hF φStar H]
  exact theorem2_vector_cramerRao_trace_le hn₀ hn hF φStar hH hT_meas hT_unb hT_poly

/-- Concrete non-degenerate non-vacuity witness on $\mathcal{X} = \mathrm{Fin}\, 3$, $k = 1$,
$m = 2$, with $n_0 = 1$, $n_1 = 2$, $\mathbf{H} = \mathbf{I}_3$, and orthonormal
$\bm{F}_1 \in \mathbb{R}^{3 \times 2}$, jointly instantiating all standing hypotheses,
strict positivity $\mathrm{tr}(\mathbf{H} A^{-1}) = 5/3 > 0$, Gauss–Markov optimality, and
multivariate Gaussian Cramér–Rao optimality. -/
theorem exists_vector_mle_optimality_witness :
    ∃ (n₀ : ℝ) (n : Fin 1 → ℝ) (F : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ) (φStar : Fin 3 → ℝ)
      (H : Matrix (Fin 3) (Fin 3) ℝ) (L₀ : Matrix (Fin 3) (Fin 3) ℝ)
      (W : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ)
      (T : (Fin 3 → ℝ) × (Fin 1 → Fin 2 → ℝ) → Fin 3 → ℝ),
      0 < n₀ ∧ (∀ i, 0 < n i) ∧ (∀ i, (F i).transpose * F i = 1) ∧
      (∀ i, IsUnit ((F i).transpose * F i).det) ∧ H.PosSemidef ∧
      0 < (H * (vectorPrecisionMatrix n₀ n F)⁻¹).trace ∧
      IsUnbiasedLinearVectorEstimator F L₀ W ∧
      (H * (vectorPrecisionMatrix n₀ n F)⁻¹).trace ≤
        (H * linearVectorCovMatrix n₀ n F L₀ W).trace ∧
      (∀ x, Measurable (fun z ↦ T z x)) ∧
      (∀ φ x, ∫ z, T z x ∂(vectorObsMeasure n₀ n F φ) = φ x) ∧
      (∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
        |T z x| ≤
          C * (1 + (∑ y : Fin 3, |z.1 y| + ∑ i : Fin 1, ∑ j : Fin 2, |z.2 i j|) ^ r)) ∧
      ∫ z, (vectorMLEFromObs n₀ n F z - φStar) ⬝ᵥ
          (H *ᵥ (vectorMLEFromObs n₀ n F z - φStar))
        ∂(vectorObsMeasure n₀ n F φStar) ≤
        ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(vectorObsMeasure n₀ n F φStar) := by
  let n₀ : ℝ := 1; let n : Fin 1 → ℝ := ![2]
  let F₀ : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 1], ![0, 0]]
  let F : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ := ![F₀]
  let φStar : Fin 3 → ℝ := ![1, 2, 3]; let H : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B : Matrix (Fin 3) (Fin 3) ℝ := ![![1 / 3, 0, 0], ![0, 1 / 3, 0], ![0, 0, 1]]
  have hn₀ : 0 < n₀ := by norm_num [n₀]
  have hn : ∀ i : Fin 1, 0 < n i := fun i ↦ by fin_cases i; norm_num [n]
  have hF : ∀ i : Fin 1, (F i).transpose * F i = 1 := fun i ↦ by
    fin_cases i; refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    fin_cases a <;> fin_cases b <;> simp [F, F₀]
  have hFdet : ∀ i : Fin 1, IsUnit ((F i).transpose * F i).det :=
    fun i ↦ isUnit_det_of_transpose_mul_self_eq_one (hF i)
  have hH : H.PosSemidef := Matrix.PosSemidef.one
  have hA : vectorPrecisionMatrix n₀ n F = ![![3, 0, 0], ![0, 3, 0], ![0, 0, 1]] := by
    rw [vectorPrecisionMatrix_def, Fin.sum_univ_one,
      vectorProjMatrix_of_transpose_mul_self_eq_one (hF 0)]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [n₀, n, F, F₀] <;> norm_num
  have hAinv : (vectorPrecisionMatrix n₀ n F)⁻¹ = B := by
    have hmul : vectorPrecisionMatrix n₀ n F * B = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, hA, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [B]
    rw [← Matrix.mul_one (vectorPrecisionMatrix n₀ n F)⁻¹, ← hmul, ← Matrix.mul_assoc,
      inv_mul_vectorPrecisionMatrix hFdet hn₀ (fun i ↦ (hn i).le), Matrix.one_mul]
  have htr : 0 < (H * (vectorPrecisionMatrix n₀ n F)⁻¹).trace := by
    rw [hAinv, show H = 1 from rfl, Matrix.one_mul, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply]; simp [B]; norm_num
  have hUnb : IsUnbiasedLinearVectorEstimator F (1 : Matrix (Fin 3) (Fin 3) ℝ) (fun _ ↦ 0) := by
    simp [isUnbiasedLinearVectorEstimator_def]
  rcases vectorMLEFromObs_isRegularUnbiased hn₀ (fun i ↦ (hn i).le) hF with
    ⟨hT_meas, hT_unb, hT_poly⟩
  exact ⟨n₀, n, F, φStar, H, 1, fun _ ↦ 0, vectorMLEFromObs n₀ n F,
    hn₀, hn, hF, hFdet, hH, htr, hUnb,
    trace_mul_inv_le_trace_mul_linearVectorCovMatrix hFdet hn₀ hn hH hUnb,
    hT_meas, hT_unb, hT_poly,
    theorem2_vector_cramerRao_mle_le hn₀ hn hF φStar hH hT_meas hT_unb hT_poly⟩

end VectorCramerRao

end Papers.arxiv_2205_06515

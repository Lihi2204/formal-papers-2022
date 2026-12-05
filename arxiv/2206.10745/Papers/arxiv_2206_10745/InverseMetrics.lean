module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Peng Chen,
Umberto Villa, and Omar Ghattas, "Derivative-Informed Neural Operator: An Efficient Framework
for High-Dimensional Parametric Derivative Learning", arXiv:2206.10745 (v2),
https://arxiv.org/abs/2206.10745. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2206_10745.BochnerRisk
public import Papers.arxiv_2206_10745.TruncatedSvdError

import TauCeti.Topology.Instances.Matrix

/-!
# Derivative-Informed Training Losses, Inverse-Problem Gradients, and Gauss–Newton Accuracies

This module formalizes the training loss formulations, inverse-problem data-misfit and Gaussian
prior objectives, exact data-misfit gradients, surrogate gradient error propagation, Gauss–Newton
and reduced Gauss–Newton Hessians, nullspace corruption analysis, and generalization accuracy
metrics for Thomas O'Leary-Roseberry, Peng Chen, Umberto Villa, and Omar Ghattas,
*Derivative-Informed Neural Operator: An Efficient Framework for High-Dimensional Parametric
Derivative Learning* (`arXiv:2206.10745v2`).

## Main declarations

* **Training loss formulations**: `l2TrainingLoss`,
  `fullH1TrainingLoss`, `dipnetFullH1TrainingLoss`,
  `truncatedH1TrainingLoss`,
  `subsampledTruncatedH1TrainingLoss`,
  `fullH1TrainingLoss_eq_two_mul_dinoExpectedRisk`,
  `l2TrainingLoss_le_truncatedH1TrainingLoss`,
  `truncatedH1TrainingLoss_le_fullH1TrainingLoss`,
  `dipnetFullH1TrainingLoss_le_fullH1TrainingLoss`,
  `subsampledTruncatedH1TrainingLoss_eq`,
  `subsampledTruncatedH1TrainingLoss_eq_of_isTruncatedSVD`.
* **Inverse-problem data misfit, Gaussian prior, and gradient calculus**:
  `weightedNormSq`, `dataMisfit`,
  `gaussianPriorTerm`, `inverseProblemObjective`,
  `misfitGradient`, `hasGradientAt_half_weightedNormSq`,
  `hasGradientAt_dataMisfit`, `gradient_dataMisfit`,
  `hasGradientAt_dataMisfit_inv`, `gradient_dataMisfit_inv`,
  `misfitGradient_sub_eq`, `norm_misfitGradient_sub_le`.
* **Gauss–Newton & reduced Gauss–Newton Hessians and nullspace corruption**:
  `gaussNewtonHessian`, `reducedGaussNewtonHessian`,
  `isSymm_gaussNewtonHessian`, `posSemidef_gaussNewtonHessian`,
  `isSymm_reducedGaussNewtonHessian`,
  `posSemidef_reducedGaussNewtonHessian`,
  `mulVec_gaussNewtonHessian_eq_zero_iff`,
  `reducedGaussNewtonHessian_eq_sigma_sq`,
  `reducedGaussNewtonHessian_eq_of_mul_right_eq`,
  `frobenius_norm_sq_gaussNewtonHessian_sub_ge_compl`,
  `frobenius_norm_gaussNewtonHessian_sub_pos_of_compl_ne_zero`,
  `gaussNewtonHessian_eq_of_mul_right_eq_and_compl_eq_zero`.
* **Generalization accuracy metrics**: `l2Accuracy`,
  `h1SeminormAccuracy`, `gradientAccuracy`,
  `gaussNewtonAccuracy`, `reducedGaussNewtonAccuracy`,
  `l2Accuracy_eq_one_iff`, `h1SeminormAccuracy_eq_one_iff`,
  `gradientAccuracy_eq_one_iff`,
  `gaussNewtonAccuracy_eq_one_iff`,
  `reducedGaussNewtonAccuracy_eq_one_iff`.

## Source correspondence

Source: `jcp_dino_rev2.tex` (`arXiv:2206.10745v2`).

* Section 3.2, Eqs. (17a)–(17d) (`\label{eq:opt_formulations}`):
  `l2TrainingLoss`, `fullH1TrainingLoss`,
  `dipnetFullH1TrainingLoss`, `truncatedH1TrainingLoss`,
  `subsampledTruncatedH1TrainingLoss`,
  `fullH1TrainingLoss_eq_two_mul_dinoExpectedRisk`,
  `l2TrainingLoss_le_truncatedH1TrainingLoss`,
  `truncatedH1TrainingLoss_le_fullH1TrainingLoss`,
  `subsampledTruncatedH1TrainingLoss_eq`.
* Section 3.3, Eq. (18): `l2Accuracy`, `l2Accuracy_le_one`,
  `l2Accuracy_self`, `l2Accuracy_eq_one_iff`.
* Section 3.4, Eq. (19): `h1SeminormAccuracy`,
  `h1SeminormAccuracy_le_one`, `h1SeminormAccuracy_self`,
  `h1SeminormAccuracy_eq_one_iff`.
* Section 3.4.1, Eq. (20) and Eq. (21): `weightedNormSq`,
  `dataMisfit`, `gaussianPriorTerm`,
  `inverseProblemObjective`, `misfitGradient`,
  `hasGradientAt_dataMisfit`, `gradient_dataMisfit`,
  `misfitGradient_sub_eq`, `norm_misfitGradient_sub_le`,
  `gradientAccuracy`, `gradientAccuracy_eq_one_iff`.
* Section 3.4.1, Eqs. (22a)–(22b) (`\label{gn_accuracy}`, `\label{rgn_accuracy}`) and nullspace
  corruption analysis: `gaussNewtonHessian`,
  `reducedGaussNewtonHessian`,
  `reducedGaussNewtonHessian_eq_sigma_sq`,
  `reducedGaussNewtonHessian_eq_of_mul_right_eq`,
  `frobenius_norm_sq_gaussNewtonHessian_sub_ge_compl`,
  `frobenius_norm_gaussNewtonHessian_sub_pos_of_compl_ne_zero`,
  `gaussNewtonHessian_eq_of_mul_right_eq_and_compl_eq_zero`,
  `gaussNewtonAccuracy`, `reducedGaussNewtonAccuracy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10745

open MeasureTheory
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Training Loss Formulations -/

section TrainingLosses

/-- The $L^2_\nu$ training loss functional $\int \|q(m) - f(m)\|_2^2 \, d\nu(m)$. -/
def l2TrainingLoss {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, ‖q m - f m‖ ^ 2 ∂ν

/-- The full $H^1_\nu$ training loss functional
$\int (\|q(m) - f(m)\|_2^2 + \|\nabla q(m) - \nabla f(m)\|_F^2) \, d\nu(m)$. -/
def fullH1TrainingLoss {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, (‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2) ∂ν

/-- The reduced-basis (DIPNet) full $H^1_\nu$ training loss functional
$\int (\|q(m) - f(m)\|_2^2 + \|\Phi^T (\nabla q(m) - \nabla f(m)) \Psi\|_F^2) \, d\nu(m)$. -/
def dipnetFullH1TrainingLoss {d_M d_Q r_M r_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, (‖q m - f m‖ ^ 2 + ‖Φᵀ * (paramJacobian q m - paramJacobian f m) * Ψ‖ ^ 2) ∂ν

/-- The rank-`r` truncated $H^1_\nu$ training loss functional
$\int (\|q(m) - f(m)\|_2^2 + \|U_r(m)^T (\nabla q(m) - \nabla f(m)) V_r(m)\|_F^2) \, d\nu(m)$. -/
def truncatedH1TrainingLoss {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, (‖q m - f m‖ ^ 2 + ‖(U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * (V_r m)‖ ^ 2) ∂ν

/-- The matrix-subsampled (MS) rank-`r` truncated $H^1_\nu$ training loss functional
$\int \left(\|q(m) - f(m)\|_2^2 +
  \mathbb{E}_{S \sim \kappa}\left[\|U_S(m)^T (\nabla q(m) - \nabla f(m)) V_S(m)\|_F^2\right]
  \right) d\nu(m)$ with dependent `k`-subset column samples `S`. -/
def subsampledTruncatedH1TrainingLoss {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (k : ℕ) (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, (‖q m - f m‖ ^ 2 +
    ∫ S, ‖(subsampleCols (U_r m) S)ᵀ * (paramJacobian q m - paramJacobian f m) *
      (subsampleCols (V_r m) S)‖ ^ 2 ∂uniformSubsetMeasure r k) ∂ν

theorem l2TrainingLoss_def {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    l2TrainingLoss ν q f = ∫ m, ‖q m - f m‖ ^ 2 ∂ν := by rfl

theorem fullH1TrainingLoss_def {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    fullH1TrainingLoss ν q f =
      ∫ m, (‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2) ∂ν := by rfl

theorem dipnetFullH1TrainingLoss_def {d_M d_Q r_M r_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dipnetFullH1TrainingLoss ν Φ Ψ q f =
      ∫ m, (‖q m - f m‖ ^ 2 + ‖Φᵀ * (paramJacobian q m - paramJacobian f m) * Ψ‖ ^ 2) ∂ν := by rfl

theorem truncatedH1TrainingLoss_def {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    truncatedH1TrainingLoss ν U_r V_r q f =
      ∫ m, (‖q m - f m‖ ^ 2 +
        ‖(U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * (V_r m)‖ ^ 2) ∂ν := by rfl

theorem subsampledTruncatedH1TrainingLoss_def {d_M d_Q r : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (k : ℕ)
    (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    subsampledTruncatedH1TrainingLoss ν k U_r V_r q f =
      ∫ m, (‖q m - f m‖ ^ 2 +
        ∫ S, ‖(subsampleCols (U_r m) S)ᵀ * (paramJacobian q m - paramJacobian f m) *
          (subsampleCols (V_r m) S)‖ ^ 2 ∂uniformSubsetMeasure r k) ∂ν := by rfl

/-- Nonnegativity of `l2TrainingLoss`. -/
theorem l2TrainingLoss_nonneg {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ l2TrainingLoss ν q f :=
  l2TrainingLoss_def ν q f ▸ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `fullH1TrainingLoss`. -/
theorem fullH1TrainingLoss_nonneg {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ fullH1TrainingLoss ν q f :=
  fullH1TrainingLoss_def ν q f ▸ integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity of `dipnetFullH1TrainingLoss`. -/
theorem dipnetFullH1TrainingLoss_nonneg {d_M d_Q r_M r_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ dipnetFullH1TrainingLoss ν Φ Ψ q f :=
  dipnetFullH1TrainingLoss_def ν Φ Ψ q f ▸
    integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity of `truncatedH1TrainingLoss`. -/
theorem truncatedH1TrainingLoss_nonneg {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ truncatedH1TrainingLoss ν U_r V_r q f :=
  truncatedH1TrainingLoss_def ν U_r V_r q f ▸
    integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity of `subsampledTruncatedH1TrainingLoss`. -/
theorem subsampledTruncatedH1TrainingLoss_nonneg {d_M d_Q r : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (k : ℕ)
    (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ subsampledTruncatedH1TrainingLoss ν k U_r V_r q f :=
  subsampledTruncatedH1TrainingLoss_def ν k U_r V_r q f ▸
    integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp, grind =]
theorem l2TrainingLoss_self {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    l2TrainingLoss ν q q = 0 := by
  simp [l2TrainingLoss_def]

@[simp, grind =]
theorem fullH1TrainingLoss_self {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    fullH1TrainingLoss ν q q = 0 := by
  simp [fullH1TrainingLoss_def]

@[simp, grind =]
theorem dipnetFullH1TrainingLoss_self {d_M d_Q r_M r_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dipnetFullH1TrainingLoss ν Φ Ψ q q = 0 := by
  simp [dipnetFullH1TrainingLoss_def]

@[simp, grind =]
theorem truncatedH1TrainingLoss_self {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    truncatedH1TrainingLoss ν U_r V_r q q = 0 := by
  simp [truncatedH1TrainingLoss_def]

@[simp, grind =]
theorem subsampledTruncatedH1TrainingLoss_self {d_M d_Q r : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (k : ℕ)
    (U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    subsampledTruncatedH1TrainingLoss ν k U_r V_r q q = 0 := by
  simp [subsampledTruncatedH1TrainingLoss_def]

/-- The full $H^1_\nu$ training loss equals twice `dinoExpectedRisk ν q f`. -/
theorem fullH1TrainingLoss_eq_two_mul_dinoExpectedRisk {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    fullH1TrainingLoss ν q f = 2 * dinoExpectedRisk ν q f := by
  rw [fullH1TrainingLoss_def, dinoExpectedRisk_def]; ring

private theorem integrable_compressed_jacobian_sq {d_M d_Q r_Q r_M : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {P : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Q : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r_M) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hPm : AEStronglyMeasurable P ν) (hQm : AEStronglyMeasurable Q ν)
    (hP : ∀ m, (P m)ᵀ * P m = 1) (hQ : ∀ m, (Q m)ᵀ * Q m = 1)
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    Integrable (fun m ↦ ‖(P m)ᵀ * (paramJacobian q m - paramJacobian f m) * (Q m)‖ ^ 2) ν := by
  have hdom : Integrable (fun m ↦ ‖q m - f m‖ ^ 2 +
      ‖paramJacobian q m - paramJacobian f m‖ ^ 2) ν :=
    integrable_dinoExpectedRisk_integrand hq hf
  have hmeas : AEStronglyMeasurable
      (fun m ↦ ‖(P m)ᵀ * (paramJacobian q m - paramJacobian f m) * (Q m)‖ ^ 2) ν := by
    have hPT : AEStronglyMeasurable (fun m ↦ (P m)ᵀ) ν :=
      continuous_id.matrix_transpose.comp_aestronglyMeasurable hPm
    have hJ : AEStronglyMeasurable (fun m ↦ paramJacobian q m - paramJacobian f m) ν :=
      hq.aestronglyMeasurable.sub hf.aestronglyMeasurable
    have hmul1 : AEStronglyMeasurable
        (fun m ↦ (P m)ᵀ * (paramJacobian q m - paramJacobian f m)) ν :=
      (continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable (hPT.prodMk hJ)
    have hmul2 : AEStronglyMeasurable
        (fun m ↦ (P m)ᵀ * (paramJacobian q m - paramJacobian f m) * Q m) ν :=
      (continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable (hmul1.prodMk hQm)
    exact (hmul2.norm).pow 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h4 := frobenius_norm_sq_four_way_decomp (hP m)
    (paramJacobian q m - paramJacobian f m) (hQ m)
  linarith [sq_nonneg ‖q m - f m‖,
    sq_nonneg ‖(1 - P m * (P m)ᵀ) * (paramJacobian q m - paramJacobian f m) *
      (1 - Q m * (Q m)ᵀ)‖,
    sq_nonneg ‖(1 - P m * (P m)ᵀ) * (paramJacobian q m - paramJacobian f m) * Q m‖,
    sq_nonneg ‖(P m)ᵀ * (paramJacobian q m - paramJacobian f m) * (1 - Q m * (Q m)ᵀ)‖]

/-- Monotonicity `l2TrainingLoss ≤ truncatedH1TrainingLoss` when both integrands are integrable
(in particular whenever `q, f ∈ H^1_ν` and `U_r, V_r` are a.e. strongly measurable with orthonormal
columns). -/
theorem l2TrainingLoss_le_truncatedH1TrainingLoss {d_M d_Q r : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ}
    {V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hUm : AEStronglyMeasurable U_r ν) (hVm : AEStronglyMeasurable V_r ν)
    (hU : ∀ m, (U_r m)ᵀ * U_r m = 1) (hV : ∀ m, (V_r m)ᵀ * V_r m = 1)
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    l2TrainingLoss ν q f ≤ truncatedH1TrainingLoss ν U_r V_r q f := by
  rw [l2TrainingLoss_def, truncatedH1TrainingLoss_def]
  have hL2 : Integrable (fun m ↦ ‖q m - f m‖ ^ 2) ν :=
    (hq.memBochnerL2.sub hf.memBochnerL2).integrable_norm_sq
  have htr : Integrable
      (fun m ↦ ‖(U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * (V_r m)‖ ^ 2) ν :=
    integrable_compressed_jacobian_sq hUm hVm hU hV hq hf
  exact integral_mono hL2 (hL2.add htr) fun m ↦
    le_add_of_nonneg_right (sq_nonneg _)

/-- Monotonicity `truncatedH1TrainingLoss ≤ fullH1TrainingLoss` under column orthonormality
`(U_r m)ᵀ * U_r m = 1` and `(V_r m)ᵀ * V_r m = 1` for maps in `MemBochnerH1 ν`. -/
theorem truncatedH1TrainingLoss_le_fullH1TrainingLoss {d_M d_Q r : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ}
    {V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hUm : AEStronglyMeasurable U_r ν) (hVm : AEStronglyMeasurable V_r ν)
    (hU : ∀ m, (U_r m)ᵀ * U_r m = 1) (hV : ∀ m, (V_r m)ᵀ * V_r m = 1)
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    truncatedH1TrainingLoss ν U_r V_r q f ≤ fullH1TrainingLoss ν q f := by
  rw [truncatedH1TrainingLoss_def, fullH1TrainingLoss_def]
  have hL2 : Integrable (fun m ↦ ‖q m - f m‖ ^ 2) ν :=
    (hq.memBochnerL2.sub hf.memBochnerL2).integrable_norm_sq
  have htr : Integrable
      (fun m ↦ ‖(U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * (V_r m)‖ ^ 2) ν :=
    integrable_compressed_jacobian_sq hUm hVm hU hV hq hf
  refine integral_mono (hL2.add htr) (integrable_dinoExpectedRisk_integrand hq hf) fun m ↦ ?_
  have h4 := frobenius_norm_sq_four_way_decomp (hU m)
    (paramJacobian q m - paramJacobian f m) (hV m)
  linarith [sq_nonneg ‖(1 - U_r m * (U_r m)ᵀ) * (paramJacobian q m - paramJacobian f m) *
      (1 - V_r m * (V_r m)ᵀ)‖,
    sq_nonneg ‖(1 - U_r m * (U_r m)ᵀ) * (paramJacobian q m - paramJacobian f m) * V_r m‖,
    sq_nonneg ‖(U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * (1 - V_r m * (V_r m)ᵀ)‖]

/-- Monotonicity `dipnetFullH1TrainingLoss ≤ fullH1TrainingLoss` under orthonormal reduced bases
`Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1` for maps in `MemBochnerH1 ν`. -/
theorem dipnetFullH1TrainingLoss_le_fullH1TrainingLoss {d_M d_Q r_M r_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1) (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    dipnetFullH1TrainingLoss ν Φ Ψ q f ≤ fullH1TrainingLoss ν q f := by
  rw [dipnetFullH1TrainingLoss_def, fullH1TrainingLoss_def]
  have hL2 : Integrable (fun m ↦ ‖q m - f m‖ ^ 2) ν :=
    (hq.memBochnerL2.sub hf.memBochnerL2).integrable_norm_sq
  have htr : Integrable
      (fun m ↦ ‖Φᵀ * (paramJacobian q m - paramJacobian f m) * Ψ‖ ^ 2) ν :=
    integrable_compressed_jacobian_sq aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ ↦ hΦ) (fun _ ↦ hΨ) hq hf
  refine integral_mono (hL2.add htr) (integrable_dinoExpectedRisk_integrand hq hf) fun m ↦ ?_
  have h4 := frobenius_norm_sq_four_way_decomp hΦ
    (paramJacobian q m - paramJacobian f m) hΨ
  linarith [sq_nonneg ‖(1 - Φ * Φᵀ) * (paramJacobian q m - paramJacobian f m) * (1 - Ψ * Ψᵀ)‖,
    sq_nonneg ‖(1 - Φ * Φᵀ) * (paramJacobian q m - paramJacobian f m) * Ψ‖,
    sq_nonneg ‖Φᵀ * (paramJacobian q m - paramJacobian f m) * (1 - Ψ * Ψᵀ)‖]

/-- Expectation identity for `subsampledTruncatedH1TrainingLoss` under dependent uniform `k`-subset
sampling (`1 < r`, `k ≤ r`, `(U_r m)ᵀ * U_r m = 1`, `(V_r m)ᵀ * V_r m = 1`), decomposing the inner
subsampled expectation into diagonal weight `k / r` and off-diagonal weight
`k (k - 1) / (r (r - 1))`. -/
theorem subsampledTruncatedH1TrainingLoss_eq {d_M d_Q r k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    {U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ}
    {V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ}
    (hU : ∀ m, (U_r m)ᵀ * U_r m = 1) (hV : ∀ m, (V_r m)ᵀ * V_r m = 1)
    (hr : 1 < r) (hk : k ≤ r)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    subsampledTruncatedH1TrainingLoss ν k U_r V_r q f =
      ∫ m, (‖q m - f m‖ ^ 2 +
        (((k : ℝ) / (r : ℝ)) *
            ‖((U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * (V_r m)).diagPart‖ ^ 2 +
          (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) *
            ‖((U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * (V_r m)).offDiagPart‖ ^ 2))
        ∂ν := by
  rw [subsampledTruncatedH1TrainingLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  congr 1
  have hsub := integral_subsampledSigma_sub_sq_shared (S_r := 0) (hU m) (hV m) hr hk
    (paramJacobian f m - paramJacobian q m)
  have hsigma0 : ∀ S : {S : Finset (Fin r) // S.card = k},
      subsampledSigma (U_r m) 0 (V_r m) S S = 0 := fun S ↦ by
    simp [subsampledSigma_def]
  have hneg : ∀ S : {S : Finset (Fin r) // S.card = k},
      0 - (subsampleCols (U_r m) S)ᵀ * (paramJacobian f m - paramJacobian q m) *
          (subsampleCols (V_r m) S) =
        (subsampleCols (U_r m) S)ᵀ * (paramJacobian q m - paramJacobian f m) *
          (subsampleCols (V_r m) S) := fun S ↦ by
    rw [zero_sub, ← Matrix.neg_mul, ← Matrix.mul_neg (subsampleCols (U_r m) S)ᵀ, neg_sub]
  have hcore : (0 : Matrix (Fin r) (Fin r) ℝ) -
      (U_r m)ᵀ * (paramJacobian f m - paramJacobian q m) * V_r m =
      (U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * V_r m := by
    rw [zero_sub, ← Matrix.neg_mul, ← Matrix.mul_neg (U_r m)ᵀ, neg_sub]
  simp_rw [hsigma0, hneg, hcore] at hsub
  exact hsub

/-- Under `IsTruncatedSVD (paramJacobian q m) (U_r m) (S_r m) (V_r m)`, the subsampled truncated
$H^1_\nu$ loss integrand rewrites directly in terms of the singular-value residual
`S_r m - (U_r m)ᵀ * paramJacobian f m * (V_r m)`. -/
theorem subsampledTruncatedH1TrainingLoss_eq_of_isTruncatedSVD {d_M d_Q r k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    {U_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin r) ℝ}
    {S_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin r) (Fin r) ℝ}
    {V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hSVD : ∀ m, IsTruncatedSVD (paramJacobian q m) (U_r m) (S_r m) (V_r m))
    (hr : 1 < r) (hk : k ≤ r)
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    subsampledTruncatedH1TrainingLoss ν k U_r V_r q f =
      ∫ m, (‖q m - f m‖ ^ 2 +
        (((k : ℝ) / (r : ℝ)) *
            ‖(S_r m - (U_r m)ᵀ * paramJacobian f m * V_r m).diagPart‖ ^ 2 +
          (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) *
            ‖(S_r m - (U_r m)ᵀ * paramJacobian f m * V_r m).offDiagPart‖ ^ 2)) ∂ν := by
  rw [subsampledTruncatedH1TrainingLoss_eq ν (fun m ↦ (hSVD m).left_orth)
    (fun m ↦ (hSVD m).right_orth) hr hk q f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  have hcore : (U_r m)ᵀ * (paramJacobian q m - paramJacobian f m) * V_r m =
      S_r m - (U_r m)ᵀ * paramJacobian f m * V_r m := by
    rw [Matrix.mul_sub, Matrix.sub_mul, (hSVD m).left_transpose_mul_right_eq_sigma]
  rw [hcore]

end TrainingLosses

/-! ### 2. Inverse-Problem Data Misfit, Gaussian Prior, Exact Gradient, and Error Propagation -/

section InverseProblemMisfit

/-- Matrix-weighted squared Euclidean quadratic form $v^T A v = \langle v, A v \rangle$ for
`A : Matrix (Fin d) (Fin d) ℝ` and `v : EuclideanSpace ℝ (Fin d)`. -/
def weightedNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct v.ofLp (A.mulVec v.ofLp)

theorem weightedNormSq_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq A v = dotProduct v.ofLp (A.mulVec v.ofLp) := by rfl

@[simp, grind =]
theorem weightedNormSq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    weightedNormSq A 0 = 0 := by
  simp [weightedNormSq_def]

@[simp, grind =]
theorem weightedNormSq_zero_matrix {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq (0 : Matrix (Fin d) (Fin d) ℝ) v = 0 := by
  simp [weightedNormSq_def]

@[simp, grind =]
theorem weightedNormSq_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq A (-v) = weightedNormSq A v := by
  simp [weightedNormSq_def, Matrix.mulVec_neg]

/-- Homogeneity of degree `2` for `weightedNormSq` under scalar multiplication. -/
theorem weightedNormSq_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq A (c • v) = c ^ 2 * weightedNormSq A v := by
  simp only [weightedNormSq_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- With the identity matrix `1`, `weightedNormSq 1 v` equals `‖v‖ ^ 2`. -/
@[simp, grind =]
theorem weightedNormSq_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq (1 : Matrix (Fin d) (Fin d) ℝ) v = ‖v‖ ^ 2 := by
  rw [weightedNormSq_def, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Nonnegativity of `weightedNormSq A v` when `A` is positive semidefinite. -/
theorem weightedNormSq_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ weightedNormSq A v := by
  simpa only [weightedNormSq_def, star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of `weightedNormSq A v` when `A` is positive definite and `v ≠ 0`. -/
theorem weightedNormSq_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : 0 < weightedNormSq A v := by
  have hv_ofLp : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_eq_zero 2).mp h)
  simpa only [weightedNormSq_def, star_trivial] using hA.dotProduct_mulVec_pos hv_ofLp

/-- For a positive definite matrix `A`, `weightedNormSq A v = 0` if and only if `v = 0`. -/
theorem weightedNormSq_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} : weightedNormSq A v = 0 ↔ v = 0 :=
  ⟨fun h ↦ Classical.byContradiction fun hv ↦ (weightedNormSq_pos hA hv).ne' h,
    fun h ↦ h ▸ weightedNormSq_zero A⟩

/-- Inverse-problem data misfit functional
$\frac{1}{2} \|q(m) - d\|_{\Gamma_{\mathrm{noise}}^{-1}}^2$ at parameter `m`. -/
def dataMisfit {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq Γ_inv (q m - d)

/-- Gaussian prior penalty $\|m - m_0\|_{\mathcal{C}^{-1}}^2$ around mean `m₀` with precision matrix
`C_inv`. -/
def gaussianPriorTerm {d_M : ℕ} (C_inv : Matrix (Fin d_M) (Fin d_M) ℝ)
    (m₀ m : EuclideanSpace ℝ (Fin d_M)) : ℝ :=
  weightedNormSq C_inv (m - m₀)

/-- Regularized deterministic/Bayesian inverse-problem objective
$\Phi(m) = \frac{1}{2} \|q(m) - d\|_{\Gamma_{\mathrm{noise}}^{-1}}^2 + \mathcal{R}(m)$. -/
def inverseProblemObjective {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (reg : EuclideanSpace ℝ (Fin d_M) → ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) : ℝ :=
  dataMisfit Γ_inv q d m + reg m

/-- Parametric gradient $g(m) = \nabla q(m)^T \Gamma_{\mathrm{noise}}^{-1} (q(m) - d)$ of the
inverse-problem data misfit at `m`. -/
def misfitGradient {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    EuclideanSpace ℝ (Fin d_M) :=
  WithLp.toLp 2 ((paramJacobian q m)ᵀ.mulVec (Γ_inv.mulVec (q m - d).ofLp))

theorem dataMisfit_def {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    dataMisfit Γ_inv q d m = (1 / 2 : ℝ) * weightedNormSq Γ_inv (q m - d) := by rfl

theorem gaussianPriorTerm_def {d_M : ℕ} (C_inv : Matrix (Fin d_M) (Fin d_M) ℝ)
    (m₀ m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianPriorTerm C_inv m₀ m = weightedNormSq C_inv (m - m₀) := by rfl

theorem inverseProblemObjective_def {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (reg : EuclideanSpace ℝ (Fin d_M) → ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) :
    inverseProblemObjective Γ_inv q d reg m = dataMisfit Γ_inv q d m + reg m := by rfl

theorem misfitGradient_def {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    misfitGradient Γ_inv q d m =
      WithLp.toLp 2 ((paramJacobian q m)ᵀ.mulVec (Γ_inv.mulVec (q m - d).ofLp)) := by rfl

/-- Nonnegativity of `dataMisfit` when `Γ_inv` is positive semidefinite. -/
theorem dataMisfit_nonneg {d_M d_Q : ℕ} {Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    (hΓ : Γ_inv.PosSemidef) (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    0 ≤ dataMisfit Γ_inv q d m :=
  dataMisfit_def Γ_inv q d m ▸ mul_nonneg (by positivity) (weightedNormSq_nonneg hΓ _)

/-- Nonnegativity of `gaussianPriorTerm` when `C_inv` is positive semidefinite. -/
theorem gaussianPriorTerm_nonneg {d_M : ℕ} {C_inv : Matrix (Fin d_M) (Fin d_M) ℝ}
    (hC : C_inv.PosSemidef) (m₀ m : EuclideanSpace ℝ (Fin d_M)) :
    0 ≤ gaussianPriorTerm C_inv m₀ m :=
  gaussianPriorTerm_def C_inv m₀ m ▸ weightedNormSq_nonneg hC _

@[simp, grind =]
theorem gaussianPriorTerm_self {d_M : ℕ} (C_inv : Matrix (Fin d_M) (Fin d_M) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d_M)) : gaussianPriorTerm C_inv m₀ m₀ = 0 := by
  simp [gaussianPriorTerm_def]

/-- For a positive definite precision matrix `Γ_inv`, `dataMisfit Γ_inv q d m = 0` if and only if
`q m = d`. -/
theorem dataMisfit_eq_zero_iff {d_M d_Q : ℕ} {Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    (hΓ : Γ_inv.PosDef) (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    dataMisfit Γ_inv q d m = 0 ↔ q m = d := by
  rw [dataMisfit_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    weightedNormSq_eq_zero_iff hΓ, sub_eq_zero]

private theorem norm_toLp_mulVec_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (A.mulVec x.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤ ‖A‖ * ‖x‖ := by
  have hx_eq : (WithLp.toLp 2 (A.mulVec x.ofLp) : EuclideanSpace ℝ (Fin m)) =
      fderiv ℝ (⇑(Matrix.toEuclideanLin A)) 0 x := by
    have hjac := mulVec_paramJacobian (⇑(Matrix.toEuclideanLin A)) 0 x
    rw [paramJacobian_toEuclideanLin] at hjac
    exact (WithLp.ofLp_injective 2) hjac
  rw [hx_eq]
  refine (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  simpa only [paramJacobian_toEuclideanLin] using
    opNorm_fderiv_le_frobenius_paramJacobian (⇑(Matrix.toEuclideanLin A)) 0

/-- Fréchet derivative of the symmetric quadratic form `v ↦ (1 / 2) * weightedNormSq A v` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasGradientAt_half_weightedNormSq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x ↦ (1 / 2 : ℝ) * weightedNormSq A x)
      (WithLp.toLp 2 (A.mulVec v.ofLp)) v := by
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun x ↦
          { toFun := fun y ↦ dotProduct x.ofLp (A.mulVec y.ofLp)
            map_add' := fun y₁ y₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add]
            map_smul' := fun c y ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
        map_add' := fun x₁ x₂ ↦ by ext y; simp [add_dotProduct]
        map_smul' := fun c x ↦ by ext y; simp [smul_dotProduct] }
      ‖A‖ (fun x y ↦ by
        have h1 : |dotProduct x.ofLp (A.mulVec y.ofLp)| ≤
            ‖x‖ * ‖(WithLp.toLp 2 (A.mulVec y.ofLp) : EuclideanSpace ℝ (Fin d))‖ := by
          have hinner : dotProduct x.ofLp (A.mulVec y.ofLp) =
              ⟪x, (WithLp.toLp 2 (A.mulVec y.ofLp) : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [hinner, ← Real.norm_eq_abs]
          exact norm_inner_le_norm x _
        have h2 := norm_toLp_mulVec_le_frobenius A y
        rw [Real.norm_eq_abs]
        exact h1.trans (by nlinarith [norm_nonneg x]))
  have hBderiv : HasFDerivAt (fun x ↦ weightedNormSq A x) (B v + B.flip v) v :=
    HasFDerivAt.comp (g := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ B p.1 p.2)
      (f := fun x ↦ (x, x)) v (B.isBoundedBilinearMap.hasFDerivAt (v, v))
      ((hasFDerivAt_id v).prodMk (hasFDerivAt_id v))
  have hhalf : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * weightedNormSq A x)
      ((1 / 2 : ℝ) • (B v + B.flip v)) v :=
    hBderiv.const_smul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hhalf.congr_fderiv ?_
  ext h
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    InnerProductSpace.toDual_apply_apply, B, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul]
  have hsymm_dot : dotProduct h.ofLp (A.mulVec v.ofLp) = dotProduct v.ofLp (A.mulVec h.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
  have hinner : ⟪(WithLp.toLp 2 (A.mulVec v.ofLp) : EuclideanSpace ℝ (Fin d)), h⟫_ℝ =
      dotProduct v.ofLp (A.mulVec h.ofLp) := by
    rw [← hsymm_dot]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  rw [hinner, hsymm_dot]; ring

/-- Exact gradient theorem for the inverse-problem data misfit: if `Γ_inv` is symmetric and `q` is
Fréchet differentiable at `m`, then `dataMisfit Γ_inv q d` has gradient `misfitGradient Γ_inv q d m`
at `m`. -/
theorem hasGradientAt_dataMisfit {d_M d_Q : ℕ} {Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hSymm : Γ_inv.IsSymm) (d : EuclideanSpace ℝ (Fin d_Q)) {m : EuclideanSpace ℝ (Fin d_M)}
    (hq : DifferentiableAt ℝ q m) :
    HasGradientAt (dataMisfit Γ_inv q d) (misfitGradient Γ_inv q d m) m := by
  have houter := (hasGradientAt_half_weightedNormSq hSymm (q m - d)).hasFDerivAt
  have hinner : HasFDerivAt (fun x ↦ q x - d) (fderiv ℝ q m) m :=
    hq.hasFDerivAt.sub_const d
  have hcomp : HasFDerivAt (dataMisfit Γ_inv q d)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d_Q))
        (WithLp.toLp 2 (Γ_inv.mulVec (q m - d).ofLp))).comp (fderiv ℝ q m)) m :=
    HasFDerivAt.comp (g := fun y ↦ (1 / 2 : ℝ) * weightedNormSq Γ_inv y)
      (f := fun x ↦ q x - d) m houter hinner
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  let w : EuclideanSpace ℝ (Fin d_Q) := WithLp.toLp 2 (Γ_inv.mulVec (q m - d).ofLp)
  have hadj : ⟪w, fderiv ℝ q m h⟫_ℝ =
      ⟪Matrix.toEuclideanLin (paramJacobian q m)ᵀ w, h⟫_ℝ := by
    rw [toEuclideanLin_transpose_paramJacobian, LinearMap.adjoint_inner_left]; rfl
  rw [show WithLp.toLp 2 (Γ_inv.mulVec (q m - d).ofLp) = w from rfl, hadj]
  rfl

/-- Under `Γ_inv.IsSymm` and `DifferentiableAt ℝ q m`, Mathlib's `gradient` of
`dataMisfit Γ_inv q d` at `m` equals `misfitGradient Γ_inv q d m`. -/
theorem gradient_dataMisfit {d_M d_Q : ℕ} {Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hSymm : Γ_inv.IsSymm) (d : EuclideanSpace ℝ (Fin d_Q)) {m : EuclideanSpace ℝ (Fin d_M)}
    (hq : DifferentiableAt ℝ q m) :
    gradient (dataMisfit Γ_inv q d) m = misfitGradient Γ_inv q d m :=
  (hasGradientAt_dataMisfit hSymm d hq).gradient

/-- Specialization of `hasGradientAt_dataMisfit` to a positive definite noise covariance matrix
`Γ_noise` via its precision matrix `Γ_noise⁻¹`. -/
theorem hasGradientAt_dataMisfit_inv {d_M d_Q : ℕ} {Γ_noise : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hPos : Γ_noise.PosDef) (d : EuclideanSpace ℝ (Fin d_Q)) {m : EuclideanSpace ℝ (Fin d_M)}
    (hq : DifferentiableAt ℝ q m) :
    HasGradientAt (dataMisfit Γ_noise⁻¹ q d) (misfitGradient Γ_noise⁻¹ q d m) m :=
  hasGradientAt_dataMisfit (Matrix.isHermitian_iff_isSymm.mp hPos.inv.isHermitian) d hq

/-- Specialization of `gradient_dataMisfit` to a positive definite noise covariance matrix
`Γ_noise` via its precision matrix `Γ_noise⁻¹`. -/
theorem gradient_dataMisfit_inv {d_M d_Q : ℕ} {Γ_noise : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hPos : Γ_noise.PosDef) (d : EuclideanSpace ℝ (Fin d_Q)) {m : EuclideanSpace ℝ (Fin d_M)}
    (hq : DifferentiableAt ℝ q m) :
    gradient (dataMisfit Γ_noise⁻¹ q d) m = misfitGradient Γ_noise⁻¹ q d m :=
  (hasGradientAt_dataMisfit_inv hPos d hq).gradient

/-- Exact decomposition of the surrogate gradient error `misfitGradient Γ_inv q d m -
misfitGradient Γ_inv f d m` into a state-error term propagated through `(paramJacobian q m)ᵀ` and a
Jacobian-transpose-error term acting on the surrogate residual `Γ_inv (f m - d)`. -/
theorem misfitGradient_sub_eq {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    misfitGradient Γ_inv q d m - misfitGradient Γ_inv f d m =
      WithLp.toLp 2 ((paramJacobian q m)ᵀ.mulVec (Γ_inv.mulVec (q m - f m).ofLp)) +
        WithLp.toLp 2 ((paramJacobian q m - paramJacobian f m)ᵀ.mulVec
          (Γ_inv.mulVec (f m - d).ofLp)) := by
  ext i
  simp only [misfitGradient_def, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply]
  have hres : (q m - d).ofLp = (q m - f m).ofLp + (f m - d).ofLp := by
    ext j; simp
  have hmat : (paramJacobian q m)ᵀ.mulVec (Γ_inv.mulVec (q m - d).ofLp) -
      (paramJacobian f m)ᵀ.mulVec (Γ_inv.mulVec (f m - d).ofLp) =
      (paramJacobian q m)ᵀ.mulVec (Γ_inv.mulVec (q m - f m).ofLp) +
        (paramJacobian q m - paramJacobian f m)ᵀ.mulVec (Γ_inv.mulVec (f m - d).ofLp) := by
    rw [hres, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.transpose_sub, Matrix.sub_mulVec]
    abel
  exact congrFun hmat i

/-- Pointwise Euclidean norm bound on the surrogate misfit-gradient error in terms of the forward
function error `‖q m - f m‖` and the directional Jacobian-transpose action error along the surrogate
data residual `Γ_inv (f m - d)`. -/
theorem norm_misfitGradient_sub_le {d_M d_Q : ℕ} (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (d : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    ‖misfitGradient Γ_inv q d m - misfitGradient Γ_inv f d m‖ ≤
      ‖paramJacobian q m‖ * ‖Γ_inv‖ * ‖q m - f m‖ +
        ‖(WithLp.toLp 2 ((paramJacobian q m - paramJacobian f m)ᵀ.mulVec
          (Γ_inv.mulVec (f m - d).ofLp)) : EuclideanSpace ℝ (Fin d_M))‖ := by
  rw [misfitGradient_sub_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  let u : EuclideanSpace ℝ (Fin d_Q) := WithLp.toLp 2 (Γ_inv.mulVec (q m - f m).ofLp)
  have h1 : ‖(WithLp.toLp 2 ((paramJacobian q m)ᵀ.mulVec u.ofLp) : EuclideanSpace ℝ (Fin d_M))‖ ≤
      ‖(paramJacobian q m)ᵀ‖ * ‖u‖ :=
    norm_toLp_mulVec_le_frobenius (paramJacobian q m)ᵀ u
  have h2 : ‖u‖ ≤ ‖Γ_inv‖ * ‖q m - f m‖ :=
    norm_toLp_mulVec_le_frobenius Γ_inv (q m - f m)
  have htr : ‖(paramJacobian q m)ᵀ‖ = ‖paramJacobian q m‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose,
      frobenius_norm_sq_eq_trace_mul_transpose]
  rw [htr] at h1
  calc ‖(WithLp.toLp 2 ((paramJacobian q m)ᵀ.mulVec (Γ_inv.mulVec (q m - f m).ofLp)) :
          EuclideanSpace ℝ (Fin d_M))‖
      ≤ ‖paramJacobian q m‖ * ‖u‖ := h1
    _ ≤ ‖paramJacobian q m‖ * (‖Γ_inv‖ * ‖q m - f m‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖paramJacobian q m‖ * ‖Γ_inv‖ * ‖q m - f m‖ := (mul_assoc _ _ _).symm

end InverseProblemMisfit

/-! ### 3. Gauss–Newton & Reduced Gauss–Newton Hessians and Nullspace Corruption -/

section GaussNewtonHessians

/-- The Gauss–Newton Hessian matrix $\nabla q(m)^T \nabla q(m) \in \mathbb{R}^{d_M \times d_M}$ of
the forward map `q` at parameter `m`. -/
def gaussNewtonHessian {d_M d_Q : ℕ}
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : Matrix (Fin d_M) (Fin d_M) ℝ :=
  (paramJacobian q m)ᵀ * paramJacobian q m

/-- The reduced Gauss–Newton Hessian matrix
$V_r^T \nabla q(m)^T \nabla q(m) V_r \in \mathbb{R}^{r \times r}$ compressed along right singular
(or reduced-basis) columns `V_r`. -/
def reducedGaussNewtonHessian {d_M d_Q r : ℕ} (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : Matrix (Fin r) (Fin r) ℝ :=
  V_rᵀ * gaussNewtonHessian q m * V_r

theorem gaussNewtonHessian_def {d_M d_Q : ℕ}
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussNewtonHessian q m = (paramJacobian q m)ᵀ * paramJacobian q m := by rfl

theorem reducedGaussNewtonHessian_def {d_M d_Q r : ℕ} (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    reducedGaussNewtonHessian V_r q m = V_rᵀ * gaussNewtonHessian q m * V_r := by rfl

/-- The reduced Gauss–Newton Hessian equals
`(paramJacobian q m * V_r)ᵀ * (paramJacobian q m * V_r)`. -/
theorem reducedGaussNewtonHessian_eq_transpose_mul_self {d_M d_Q r : ℕ}
    (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    reducedGaussNewtonHessian V_r q m =
      (paramJacobian q m * V_r)ᵀ * (paramJacobian q m * V_r) := by
  rw [reducedGaussNewtonHessian_def, gaussNewtonHessian_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

@[simp, grind =]
theorem gaussNewtonHessian_zero {d_M d_Q : ℕ} (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussNewtonHessian (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) m = 0 := by
  simp [gaussNewtonHessian_def]

@[simp, grind =]
theorem reducedGaussNewtonHessian_zero {d_M d_Q r : ℕ} (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) :
    reducedGaussNewtonHessian V_r
      (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) m = 0 := by
  simp [reducedGaussNewtonHessian_def]

/-- Symmetry of `gaussNewtonHessian q m`. -/
theorem isSymm_gaussNewtonHessian {d_M d_Q : ℕ}
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : (gaussNewtonHessian q m).IsSymm := by
  rw [gaussNewtonHessian_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `gaussNewtonHessian q m`. -/
theorem posSemidef_gaussNewtonHessian {d_M d_Q : ℕ}
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : (gaussNewtonHessian q m).PosSemidef := by
  rw [gaussNewtonHessian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (paramJacobian q m)

/-- Symmetry of `reducedGaussNewtonHessian V_r q m`. -/
theorem isSymm_reducedGaussNewtonHessian {d_M d_Q r : ℕ} (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : (reducedGaussNewtonHessian V_r q m).IsSymm := by
  rw [reducedGaussNewtonHessian_eq_transpose_mul_self, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of `reducedGaussNewtonHessian V_r q m`. -/
theorem posSemidef_reducedGaussNewtonHessian {d_M d_Q r : ℕ} (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : (reducedGaussNewtonHessian V_r q m).PosSemidef := by
  rw [reducedGaussNewtonHessian_eq_transpose_mul_self,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (paramJacobian q m * V_r)

/-- Nullspace equivalence `ker(∇q(m)ᵀ ∇q(m)) = ker(∇q(m))`: a vector `x : Fin d_M → ℝ` lies in the
kernel of `gaussNewtonHessian q m` if and only if `(paramJacobian q m).mulVec x = 0`. -/
theorem mulVec_gaussNewtonHessian_eq_zero_iff {d_M d_Q : ℕ}
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) (x : Fin d_M → ℝ) :
    (gaussNewtonHessian q m).mulVec x = 0 ↔ (paramJacobian q m).mulVec x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [gaussNewtonHessian_def, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero]⟩
  have hdot : dotProduct ((paramJacobian q m).mulVec x) ((paramJacobian q m).mulVec x) = 0 := by
    calc dotProduct ((paramJacobian q m).mulVec x) ((paramJacobian q m).mulVec x)
        = dotProduct x ((paramJacobian q m)ᵀ.mulVec ((paramJacobian q m).mulVec x)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct x ((gaussNewtonHessian q m).mulVec x) := by
            rw [gaussNewtonHessian_def, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hx, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp hdot

/-- Under a rank-`r` truncated SVD `(U_r, S_r, V_r)` of `paramJacobian q m`, the reduced
Gauss–Newton Hessian equals the squared singular-value matrix `S_r ^ 2`. -/
theorem reducedGaussNewtonHessian_eq_sigma_sq {d_M d_Q r : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r) :
    reducedGaussNewtonHessian V_r q m = S_r ^ 2 := by
  rw [reducedGaussNewtonHessian_eq_transpose_mul_self, hSVD.mul_right, Matrix.transpose_mul,
    hSVD.sigma_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U_rᵀ U_r S_r, hSVD.left_orth,
    Matrix.one_mul, sq]

/-- If a surrogate `f` matches the action of `paramJacobian q m` on the right subspace `V_r`
(`paramJacobian f m * V_r = paramJacobian q m * V_r`), then `f` and `q` have identical reduced
Gauss–Newton Hessians regardless of any error in the orthogonal complement `1 - V_r * V_rᵀ`. -/
theorem reducedGaussNewtonHessian_eq_of_mul_right_eq {d_M d_Q r : ℕ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hmul : paramJacobian f m * V_r = paramJacobian q m * V_r) :
    reducedGaussNewtonHessian V_r f m = reducedGaussNewtonHessian V_r q m := by
  rw [reducedGaussNewtonHessian_eq_transpose_mul_self,
    reducedGaussNewtonHessian_eq_transpose_mul_self, hmul]

/-- Nullspace corruption lower bound for the full Gauss–Newton Hessian: when `(U_r, S_r, V_r)` is
an exact reduced SVD of `paramJacobian q m` (`σ_i = 0` for `i ≥ r`), the squared Frobenius error
`‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2` dominates the squared Frobenius norm of the
surrogate's complementary Gauss–Newton block `(∇f(m) (I - V_r V_rᵀ))ᵀ (∇f(m) (I - V_r V_rᵀ))`. -/
theorem frobenius_norm_sq_gaussNewtonHessian_sub_ge_compl {d_M d_Q r : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), (paramJacobian q m).singularValue i = 0)
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    ‖(paramJacobian f m * (1 - V_r * V_rᵀ))ᵀ * (paramJacobian f m * (1 - V_r * V_rᵀ))‖ ^ 2 ≤
      ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2 := by
  set P_perp : Matrix (Fin d_M) (Fin d_M) ℝ := 1 - V_r * V_rᵀ
  set Δ : Matrix (Fin d_M) (Fin d_M) ℝ := gaussNewtonHessian q m - gaussNewtonHessian f m
  have hPsymm : P_perpᵀ = P_perp := by
    simp [P_perp, Matrix.transpose_sub, Matrix.transpose_mul]
  have hJq_perp : paramJacobian q m * P_perp = 0 := by
    rw [hSVD.eq_mul_sigma_mul_transpose_of_tail_zero htail]
    dsimp only [P_perp]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (U_r * S_r) V_rᵀ (V_r * V_rᵀ),
      ← Matrix.mul_assoc V_rᵀ V_r V_rᵀ, hSVD.right_orth, Matrix.one_mul, sub_self]
  have hGNq_right : gaussNewtonHessian q m * P_perp = 0 := by
    rw [gaussNewtonHessian_def, Matrix.mul_assoc, hJq_perp, Matrix.mul_zero]
  have hGNq_left : P_perp * gaussNewtonHessian q m = 0 := by
    have ht := congrArg Matrix.transpose hGNq_right
    rwa [Matrix.transpose_mul, hPsymm, (isSymm_gaussNewtonHessian q m).eq,
      Matrix.transpose_zero] at ht
  have hblock : P_perp * Δ * P_perp =
      -((paramJacobian f m * P_perp)ᵀ * (paramJacobian f m * P_perp)) := by
    dsimp only [Δ]
    rw [Matrix.mul_sub P_perp (gaussNewtonHessian q m) (gaussNewtonHessian f m), hGNq_left,
      zero_sub, Matrix.neg_mul, gaussNewtonHessian_def, Matrix.transpose_mul, hPsymm]
    simp only [Matrix.mul_assoc]
  have hdecomp := frobenius_norm_sq_four_way_decomp hSVD.right_orth Δ hSVD.right_orth
  have h1 : 0 ≤ ‖V_rᵀ * Δ * V_r‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖P_perp * Δ * V_r‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖V_rᵀ * Δ * P_perp‖ ^ 2 := sq_nonneg _
  change ‖(paramJacobian f m * P_perp)ᵀ * (paramJacobian f m * P_perp)‖ ^ 2 ≤ ‖Δ‖ ^ 2
  rw [← norm_neg ((paramJacobian f m * P_perp)ᵀ * (paramJacobian f m * P_perp)), ← hblock]
  linarith

/-- Strict nullspace corruption: under an exact reduced SVD of `paramJacobian q m`, any nonzero
component of `paramJacobian f m` on the nullspace projector `1 - V_r * V_rᵀ` forces a strictly
positive Frobenius error `0 < ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖` in the full
Gauss–Newton Hessian (even when `reducedGaussNewtonHessian V_r f m =
reducedGaussNewtonHessian V_r q m`). -/
theorem frobenius_norm_gaussNewtonHessian_sub_pos_of_compl_ne_zero {d_M d_Q r : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), (paramJacobian q m).singularValue i = 0)
    (hcompl : paramJacobian f m * (1 - V_r * V_rᵀ) ≠ 0) :
    0 < ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ := by
  set B : Matrix (Fin d_Q) (Fin d_M) ℝ := paramJacobian f m * (1 - V_r * V_rᵀ)
  have hBTB_ne : Bᵀ * B ≠ 0 := by
    intro h0
    have htr : (Bᵀ * B).trace = 0 := by rw [h0, Matrix.trace_zero]
    rw [← frobenius_norm_sq_eq_trace_transpose_mul] at htr
    exact hcompl (norm_eq_zero.mp (sq_eq_zero_iff.mp htr))
  have hpos_sq : 0 < ‖Bᵀ * B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hBTB_ne)
  have hle := frobenius_norm_sq_gaussNewtonHessian_sub_ge_compl hSVD htail f
  have hpos_rhs : 0 < ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2 :=
    lt_of_lt_of_le hpos_sq hle
  nlinarith [norm_nonneg (gaussNewtonHessian q m - gaussNewtonHessian f m)]

/-- Complement-free exactness of the full Gauss–Newton Hessian: under an exact reduced SVD of
`paramJacobian q m`, if `paramJacobian f m` agrees with `paramJacobian q m` on `V_r` and vanishes
on the nullspace projector `1 - V_r * V_rᵀ`, then `gaussNewtonHessian f m = gaussNewtonHessian q m`
(and in fact `paramJacobian f m = paramJacobian q m`). -/
theorem gaussNewtonHessian_eq_of_mul_right_eq_and_compl_eq_zero {d_M d_Q r : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), (paramJacobian q m).singularValue i = 0)
    (hmul : paramJacobian f m * V_r = paramJacobian q m * V_r)
    (hcompl : paramJacobian f m * (1 - V_r * V_rᵀ) = 0) :
    gaussNewtonHessian f m = gaussNewtonHessian q m := by
  have hJf : paramJacobian f m = paramJacobian q m := by
    have hsplit_f : paramJacobian f m =
        paramJacobian f m * (1 - V_r * V_rᵀ) + (paramJacobian f m * V_r) * V_rᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
    rw [hsplit_f, hcompl, zero_add, hmul, hSVD.mul_right,
      ← hSVD.eq_mul_sigma_mul_transpose_of_tail_zero htail]
  rw [gaussNewtonHessian_def, gaussNewtonHessian_def, hJf]

end GaussNewtonHessians

/-! ### 4. Generalization Accuracy Metrics -/

section AccuracyMetrics

/-- Expected $L^2_\nu$ relative accuracy
$1 - \sqrt{\int \frac{\|q(m) - f(m)\|_2^2}{\|q(m)\|_2^2} \, d\nu(m)}$. -/
def l2Accuracy {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  1 - √(∫ m, ‖q m - f m‖ ^ 2 / ‖q m‖ ^ 2 ∂ν)

/-- Expected $H^1_\nu$ seminorm relative accuracy
$1 - \sqrt{\int \frac{\|\nabla q(m) - \nabla f(m)\|_F^2}{\|\nabla q(m)\|_F^2} \, d\nu(m)}$. -/
def h1SeminormAccuracy {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  1 - √(∫ m, ‖paramJacobian q m - paramJacobian f m‖ ^ 2 / ‖paramJacobian q m‖ ^ 2 ∂ν)

/-- Expected inverse-problem gradient relative accuracy
$1 - \sqrt{\int \frac{\|g_q(m) - g_f(m)\|_2^2}{\|g_q(m)\|_2^2} \, d\nu(m)}$. -/
def gradientAccuracy {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ) (d : EuclideanSpace ℝ (Fin d_Q))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  1 - √(∫ m, ‖misfitGradient Γ_inv q d m - misfitGradient Γ_inv f d m‖ ^ 2 /
    ‖misfitGradient Γ_inv q d m‖ ^ 2 ∂ν)

/-- Expected full Gauss–Newton Hessian relative accuracy
`1 - √(∫ m, ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2 /
  ‖gaussNewtonHessian q m‖ ^ 2 ∂ν)`. -/
def gaussNewtonAccuracy {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  1 - √(∫ m, ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2 /
    ‖gaussNewtonHessian q m‖ ^ 2 ∂ν)

/-- Expected reduced Gauss–Newton Hessian relative accuracy
`1 - √(∫ m, ‖reducedGaussNewtonHessian (V_r m) q m - reducedGaussNewtonHessian (V_r m) f m‖ ^ 2 /
  ‖reducedGaussNewtonHessian (V_r m) q m‖ ^ 2 ∂ν)`. -/
def reducedGaussNewtonAccuracy {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  1 - √(∫ m, ‖reducedGaussNewtonHessian (V_r m) q m -
    reducedGaussNewtonHessian (V_r m) f m‖ ^ 2 /
      ‖reducedGaussNewtonHessian (V_r m) q m‖ ^ 2 ∂ν)

theorem l2Accuracy_def {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    l2Accuracy ν q f = 1 - √(∫ m, ‖q m - f m‖ ^ 2 / ‖q m‖ ^ 2 ∂ν) := by rfl

theorem h1SeminormAccuracy_def {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    h1SeminormAccuracy ν q f =
      1 - √(∫ m, ‖paramJacobian q m - paramJacobian f m‖ ^ 2 / ‖paramJacobian q m‖ ^ 2 ∂ν) := by
  rfl

theorem gradientAccuracy_def {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ) (d : EuclideanSpace ℝ (Fin d_Q))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    gradientAccuracy ν Γ_inv d q f =
      1 - √(∫ m, ‖misfitGradient Γ_inv q d m - misfitGradient Γ_inv f d m‖ ^ 2 /
        ‖misfitGradient Γ_inv q d m‖ ^ 2 ∂ν) := by rfl

theorem gaussNewtonAccuracy_def {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    gaussNewtonAccuracy ν q f =
      1 - √(∫ m, ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2 /
        ‖gaussNewtonHessian q m‖ ^ 2 ∂ν) := by rfl

theorem reducedGaussNewtonAccuracy_def {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    reducedGaussNewtonAccuracy ν V_r q f =
      1 - √(∫ m, ‖reducedGaussNewtonHessian (V_r m) q m -
        reducedGaussNewtonHessian (V_r m) f m‖ ^ 2 /
          ‖reducedGaussNewtonHessian (V_r m) q m‖ ^ 2 ∂ν) := by rfl

/-- Upper bound `l2Accuracy ν q f ≤ 1`. -/
theorem l2Accuracy_le_one {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    l2Accuracy ν q f ≤ 1 := by
  rw [l2Accuracy_def]; linarith [Real.sqrt_nonneg (∫ m, ‖q m - f m‖ ^ 2 / ‖q m‖ ^ 2 ∂ν)]

/-- Upper bound `h1SeminormAccuracy ν q f ≤ 1`. -/
theorem h1SeminormAccuracy_le_one {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    h1SeminormAccuracy ν q f ≤ 1 := by
  rw [h1SeminormAccuracy_def]
  linarith [Real.sqrt_nonneg (∫ m, ‖paramJacobian q m - paramJacobian f m‖ ^ 2 /
    ‖paramJacobian q m‖ ^ 2 ∂ν)]

/-- Upper bound `gradientAccuracy ν Γ_inv d q f ≤ 1`. -/
theorem gradientAccuracy_le_one {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ) (d : EuclideanSpace ℝ (Fin d_Q))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    gradientAccuracy ν Γ_inv d q f ≤ 1 := by
  rw [gradientAccuracy_def]
  linarith [Real.sqrt_nonneg (∫ m, ‖misfitGradient Γ_inv q d m - misfitGradient Γ_inv f d m‖ ^ 2 /
    ‖misfitGradient Γ_inv q d m‖ ^ 2 ∂ν)]

/-- Upper bound `gaussNewtonAccuracy ν q f ≤ 1`. -/
theorem gaussNewtonAccuracy_le_one {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    gaussNewtonAccuracy ν q f ≤ 1 := by
  rw [gaussNewtonAccuracy_def]
  linarith [Real.sqrt_nonneg (∫ m, ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2 /
    ‖gaussNewtonHessian q m‖ ^ 2 ∂ν)]

/-- Upper bound `reducedGaussNewtonAccuracy ν V_r q f ≤ 1`. -/
theorem reducedGaussNewtonAccuracy_le_one {d_M d_Q r : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    reducedGaussNewtonAccuracy ν V_r q f ≤ 1 := by
  rw [reducedGaussNewtonAccuracy_def]
  linarith [Real.sqrt_nonneg (∫ m, ‖reducedGaussNewtonHessian (V_r m) q m -
    reducedGaussNewtonHessian (V_r m) f m‖ ^ 2 /
      ‖reducedGaussNewtonHessian (V_r m) q m‖ ^ 2 ∂ν)]

@[simp, grind =]
theorem l2Accuracy_self {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    l2Accuracy ν q q = 1 := by
  simp [l2Accuracy_def]

@[simp, grind =]
theorem h1SeminormAccuracy_self {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    h1SeminormAccuracy ν q q = 1 := by
  simp [h1SeminormAccuracy_def]

@[simp, grind =]
theorem gradientAccuracy_self {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ) (d : EuclideanSpace ℝ (Fin d_Q))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    gradientAccuracy ν Γ_inv d q q = 1 := by
  simp [gradientAccuracy_def]

@[simp, grind =]
theorem gaussNewtonAccuracy_self {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    gaussNewtonAccuracy ν q q = 1 := by
  simp [gaussNewtonAccuracy_def]

@[simp, grind =]
theorem reducedGaussNewtonAccuracy_self {d_M d_Q r : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    reducedGaussNewtonAccuracy ν V_r q q = 1 := by
  simp [reducedGaussNewtonAccuracy_def]

private theorem one_sub_sqrt_integral_div_sq_eq_one_iff
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {ν : Measure Ω} {u v : Ω → E}
    (hu : ∀ᵐ m ∂ν, u m ≠ 0) (hint : Integrable (fun m ↦ ‖u m - v m‖ ^ 2 / ‖u m‖ ^ 2) ν) :
    1 - √(∫ m, ‖u m - v m‖ ^ 2 / ‖u m‖ ^ 2 ∂ν) = 1 ↔ u =ᵐ[ν] v := by
  have hnonneg : 0 ≤ ∫ m, ‖u m - v m‖ ^ 2 / ‖u m‖ ^ 2 ∂ν :=
    integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 : 1 - √(∫ m, ‖u m - v m‖ ^ 2 / ‖u m‖ ^ 2 ∂ν) = 1 ↔
      √(∫ m, ‖u m - v m‖ ^ 2 / ‖u m‖ ^ 2 ∂ν) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, Real.sqrt_eq_zero hnonneg,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hint]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hu] with m hm hum
    have hden : ‖u m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hum)
    have hnum : ‖u m - v m‖ ^ 2 = 0 := (div_eq_zero_iff.mp hm).resolve_right hden
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnum))
  · filter_upwards [h] with m hm
    change ‖u m - v m‖ ^ 2 / ‖u m‖ ^ 2 = 0
    simp [hm]

/-- Assuming a.e. nonvanishing reference `q m ≠ 0` and integrability of the relative squared error,
`l2Accuracy ν q f = 1` holds if and only if `q =ᵐ[ν] f`. -/
theorem l2Accuracy_eq_one_iff {d_M d_Q : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ∀ᵐ m ∂ν, q m ≠ 0)
    (hint : Integrable (fun m ↦ ‖q m - f m‖ ^ 2 / ‖q m‖ ^ 2) ν) :
    l2Accuracy ν q f = 1 ↔ q =ᵐ[ν] f :=
  l2Accuracy_def ν q f ▸ one_sub_sqrt_integral_div_sq_eq_one_iff hq hint

/-- Assuming a.e. nonvanishing reference Jacobian `paramJacobian q m ≠ 0` and integrability of the
relative squared Frobenius error, `h1SeminormAccuracy ν q f = 1` holds if and only if
`paramJacobian q =ᵐ[ν] paramJacobian f`. -/
theorem h1SeminormAccuracy_eq_one_iff {d_M d_Q : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ∀ᵐ m ∂ν, paramJacobian q m ≠ 0)
    (hint : Integrable
      (fun m ↦ ‖paramJacobian q m - paramJacobian f m‖ ^ 2 / ‖paramJacobian q m‖ ^ 2) ν) :
    h1SeminormAccuracy ν q f = 1 ↔ paramJacobian q =ᵐ[ν] paramJacobian f :=
  h1SeminormAccuracy_def ν q f ▸ one_sub_sqrt_integral_div_sq_eq_one_iff hq hint

/-- Assuming a.e. nonvanishing reference gradient `misfitGradient Γ_inv q d m ≠ 0` and integrability
of the relative squared error, `gradientAccuracy ν Γ_inv d q f = 1` holds if and only if
`misfitGradient Γ_inv q d =ᵐ[ν] misfitGradient Γ_inv f d`. -/
theorem gradientAccuracy_eq_one_iff {d_M d_Q : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {Γ_inv : Matrix (Fin d_Q) (Fin d_Q) ℝ} {d : EuclideanSpace ℝ (Fin d_Q)}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hg : ∀ᵐ m ∂ν, misfitGradient Γ_inv q d m ≠ 0)
    (hint : Integrable
      (fun m ↦ ‖misfitGradient Γ_inv q d m - misfitGradient Γ_inv f d m‖ ^ 2 /
        ‖misfitGradient Γ_inv q d m‖ ^ 2) ν) :
    gradientAccuracy ν Γ_inv d q f = 1 ↔
      misfitGradient Γ_inv q d =ᵐ[ν] misfitGradient Γ_inv f d :=
  gradientAccuracy_def ν Γ_inv d q f ▸ one_sub_sqrt_integral_div_sq_eq_one_iff hg hint

/-- Assuming a.e. nonvanishing reference Gauss–Newton Hessian `gaussNewtonHessian q m ≠ 0` and
integrability of the relative squared Frobenius error, `gaussNewtonAccuracy ν q f = 1` holds if and
only if `gaussNewtonHessian q =ᵐ[ν] gaussNewtonHessian f`. -/
theorem gaussNewtonAccuracy_eq_one_iff {d_M d_Q : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hgn : ∀ᵐ m ∂ν, gaussNewtonHessian q m ≠ 0)
    (hint : Integrable
      (fun m ↦ ‖gaussNewtonHessian q m - gaussNewtonHessian f m‖ ^ 2 /
        ‖gaussNewtonHessian q m‖ ^ 2) ν) :
    gaussNewtonAccuracy ν q f = 1 ↔ gaussNewtonHessian q =ᵐ[ν] gaussNewtonHessian f :=
  gaussNewtonAccuracy_def ν q f ▸ one_sub_sqrt_integral_div_sq_eq_one_iff hgn hint

/-- Assuming a.e. nonvanishing reference reduced Gauss–Newton Hessian
`reducedGaussNewtonHessian (V_r m) q m ≠ 0` and integrability of the relative squared Frobenius
error, `reducedGaussNewtonAccuracy ν V_r q f = 1` holds if and only if
`(fun m ↦ reducedGaussNewtonHessian (V_r m) q m) =ᵐ[ν]
(fun m ↦ reducedGaussNewtonHessian (V_r m) f m)`. -/
theorem reducedGaussNewtonAccuracy_eq_one_iff {d_M d_Q r : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {V_r : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_M) (Fin r) ℝ}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hrgn : ∀ᵐ m ∂ν, reducedGaussNewtonHessian (V_r m) q m ≠ 0)
    (hint : Integrable
      (fun m ↦ ‖reducedGaussNewtonHessian (V_r m) q m -
        reducedGaussNewtonHessian (V_r m) f m‖ ^ 2 /
          ‖reducedGaussNewtonHessian (V_r m) q m‖ ^ 2) ν) :
    reducedGaussNewtonAccuracy ν V_r q f = 1 ↔
      (fun m ↦ reducedGaussNewtonHessian (V_r m) q m) =ᵐ[ν]
        (fun m ↦ reducedGaussNewtonHessian (V_r m) f m) :=
  reducedGaussNewtonAccuracy_def ν V_r q f ▸ one_sub_sqrt_integral_div_sq_eq_one_iff hrgn hint

end AccuracyMetrics

end Papers.arxiv_2206_10745

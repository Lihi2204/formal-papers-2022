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

public import Papers.arxiv_2205_06515.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Scalar Maximum Likelihood Estimation and Cramér–Rao Optimality

This module formalizes Section III Step (i) (eqs. (14)–(16)), Theorem 2 (`\label{thm:1}`), and
Appendix B (`\label{pf:1}`, eqs. (42)–(43)) of Xinyi Tong, Jian Xu, and Shao-Lun Huang,
*"An Information-theoretic Method for Collaborative Distributed Learning with Limited
Communication"* (`arXiv:2205.06515v1`), under standard Lean axioms.

## Main results

- Precision matrix algebra and Gaussian negative log-likelihood minimization:
  `scalarPrecisionMatrix_eq_unitScalarPrecisionMatrix`, `isSymm_scalarPrecisionMatrix`,
  `isSymm_inv_scalarPrecisionMatrix`, `isUnit_scalarPrecisionMatrix`,
  `mul_inv_scalarPrecisionMatrix`, `inv_mul_scalarPrecisionMatrix`, `scalarMLE_const_self`,
  `scalarMLEFromObs_eq_scalarMLE`, `scalarNegLogLikelihood_sub_mle_eq_quadratic`,
  `scalarNegLogLikelihood_mle_le`.
- Algebraic Gauss–Markov optimality for unbiased linear estimators:
  `linearScalarEstimator_mle_eq_scalarMLE`, `isUnbiasedLinearScalarEstimator_mle`,
  `linearScalarCovMatrix_mle_eq_inv`, `linearScalarCovMatrix_eq_mle_add_defect`,
  `trace_mul_linearScalarCovMatrix_nonneg`, `trace_mul_inv_le_trace_mul_linearScalarCovMatrix`.
- Exact Gaussian-measure moments and EPR evaluation (Appendix B eq. (42) `\label{eq:mnb}`):
  `integral_linearScalarEstimator_epr_eq_trace_cov`, `integral_scalarMLEFromObs_eq_self`,
  `integral_scalarMLEFromObs_epr_eq_trace_inv`.
- Multivariate Gaussian Cramér–Rao lower bound and Theorem 2 (`\label{thm:1}`, Appendix B eq. (43)
  `\label{eq:cxd}`) for all measurable, unbiased, polynomially bounded (possibly nonlinear)
  estimators: `scalarObsScore`, `scalarMLEFromObs_sub_eq_inv_mulVec_score`,
  `integral_sub_mul_score_eq_kronecker`, `integral_epr_eq_trace_inv_add_excess`,
  `scalarMLEFromObs_isRegularUnbiased`, `theorem2_cramerRao_trace_le`,
  `theorem2_cramerRao_scalarMLE_le`, `exists_theorem2_witness`.
- Counterexample for literal eq. (16) (`\label{eq:tre}`):
  `scalarMLELiteral_biased_and_mse_ne_trace_counterexample`.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2205_06515

/-! ### Part 1: Precision matrix algebra and Gaussian negative log-likelihood -/

section PrecisionAndNLL

variable {X : Type*}

/-- When all transmission vectors $\boldsymbol{\mu}_i$ have unit Euclidean norm,
`scalarPrecisionMatrix` agrees with `unitScalarPrecisionMatrix`. -/
theorem scalarPrecisionMatrix_eq_unitScalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ}
    (n₀ : ℝ) (n : Fin k → ℝ) {μ : Fin k → X → ℝ} (hμ : ∀ i, μ i ⬝ᵥ μ i = 1) :
    scalarPrecisionMatrix n₀ n μ = unitScalarPrecisionMatrix n₀ n μ := by
  rw [scalarPrecisionMatrix_def, unitScalarPrecisionMatrix_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [rankOneProj_of_dotProduct_eq_one (hμ i)]

/-- The scalar precision matrix $A(\boldsymbol{\mu})$ is symmetric. -/
theorem isSymm_scalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) : (scalarPrecisionMatrix n₀ n μ).IsSymm := by
  rw [scalarPrecisionMatrix_def]; refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, smul_eq_mul, eq_comm (a := x₂)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := congr_fun (congr_fun (transpose_rankOneProj (μ i)) x₁) x₂
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]

/-- The inverse of the scalar precision matrix $A(\boldsymbol{\mu})^{-1}$ is symmetric. -/
theorem isSymm_inv_scalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (μ : Fin k → X → ℝ) : (scalarPrecisionMatrix n₀ n μ)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, isSymm_scalarPrecisionMatrix]

/-- When $n_0 > 0$ and $n_i \ge 0$, the scalar precision matrix $A(\boldsymbol{\mu})$ is
invertible. -/
theorem isUnit_scalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) :
    IsUnit (scalarPrecisionMatrix n₀ n μ) :=
  (posDef_scalarPrecisionMatrix hn₀ hn μ).isUnit

/-- Right-inverse identity $A(\boldsymbol{\mu}) A(\boldsymbol{\mu})^{-1} = \mathbf{I}$. -/
theorem mul_inv_scalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) :
    scalarPrecisionMatrix n₀ n μ * (scalarPrecisionMatrix n₀ n μ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_scalarPrecisionMatrix hn₀ hn μ))

/-- Left-inverse identity $A(\boldsymbol{\mu})^{-1} A(\boldsymbol{\mu}) = \mathbf{I}$. -/
theorem inv_mul_scalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) :
    (scalarPrecisionMatrix n₀ n μ)⁻¹ * scalarPrecisionMatrix n₀ n μ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_scalarPrecisionMatrix hn₀ hn μ))

private theorem scalarPrecisionMatrix_mulVec [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (μ : Fin k → X → ℝ) (v : X → ℝ) :
    scalarPrecisionMatrix n₀ n μ *ᵥ v = n₀ • v + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ v) := by
  rw [scalarPrecisionMatrix_def, add_mulVec, smul_mulVec, one_mulVec, sum_mulVec]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ smul_mulVec (n i) (rankOneProj (μ i)) v)

/-- On noiseless observations $\hat{\boldsymbol{\phi}}_0 = \hat{\boldsymbol{\phi}}_i =
\boldsymbol{\phi}$, the sample-size-weighted scalar MLE recovers $\boldsymbol{\phi}$ exactly. -/
theorem scalarMLE_const_self [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) (φ : X → ℝ) :
    scalarMLE n₀ n μ φ (fun _ ↦ φ) = φ := by
  rw [scalarMLE_def, ← scalarPrecisionMatrix_mulVec, mulVec_mulVec,
    inv_mul_scalarPrecisionMatrix hn₀ hn μ, one_mulVec]

/-- Evaluating `scalarMLEFromObs` on the transmitted scalar statistics
$s_i = \boldsymbol{\mu}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i$ equals `scalarMLE`. -/
theorem scalarMLEFromObs_eq_scalarMLE [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    scalarMLEFromObs n₀ n μ (φHat₀, fun i ↦ μ i ⬝ᵥ φHat i) = scalarMLE n₀ n μ φHat₀ φHat := by
  rw [scalarMLEFromObs_def, scalarMLE_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [rankOneProj_mulVec, smul_smul, mul_div_assoc]

/-- Completing the square for the Gaussian negative log-likelihood around `scalarMLE`:
$$L(\boldsymbol{\phi}) - L(\tilde{\boldsymbol{\phi}}_{\mathrm{ML}}) =
\frac{1}{2} (\boldsymbol{\phi} - \tilde{\boldsymbol{\phi}}_{\mathrm{ML}})^{\mathrm{T}}
A(\boldsymbol{\mu}) (\boldsymbol{\phi} - \tilde{\boldsymbol{\phi}}_{\mathrm{ML}}).$$ -/
theorem scalarNegLogLikelihood_sub_mle_eq_quadratic [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) :
    scalarNegLogLikelihood n₀ n μ φHat₀ φHat φ -
        scalarNegLogLikelihood n₀ n μ φHat₀ φHat (scalarMLE n₀ n μ φHat₀ φHat) =
      (1 / 2) * ((φ - scalarMLE n₀ n μ φHat₀ φHat) ⬝ᵥ
        (scalarPrecisionMatrix n₀ n μ *ᵥ (φ - scalarMLE n₀ n μ φHat₀ φHat))) := by
  set m := scalarMLE n₀ n μ φHat₀ φHat with hm_def
  set δ := φ - m
  have hm_eq : scalarPrecisionMatrix n₀ n μ *ᵥ m =
      n₀ • φHat₀ + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ φHat i) := by
    rw [hm_def, scalarMLE_def, mulVec_mulVec, mul_inv_scalarPrecisionMatrix hn₀ hn μ, one_mulVec]
  have hbase : (φHat₀ - φ) ⬝ᵥ (φHat₀ - φ) - (φHat₀ - m) ⬝ᵥ (φHat₀ - m) =
      δ ⬝ᵥ δ - 2 * (δ ⬝ᵥ (φHat₀ - m)) := by
    rw [show φHat₀ - φ = (φHat₀ - m) - δ by ext x; simp [δ]]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (φHat₀ - m) δ]; ring
  have hproj : ∀ i : Fin k,
      (φHat i - φ) ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - φ)) -
          (φHat i - m) ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - m)) =
        δ ⬝ᵥ (rankOneProj (μ i) *ᵥ δ) - 2 * (δ ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - m))) := fun i ↦ by
    have hsym : (φHat i - m) ⬝ᵥ (rankOneProj (μ i) *ᵥ δ) =
        δ ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - m)) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, transpose_rankOneProj]
    rw [show φHat i - φ = (φHat i - m) - δ by ext x; simp [δ], mulVec_sub]
    simp only [sub_dotProduct, dotProduct_sub, hsym]; ring
  have hres : n₀ • (φHat₀ - m) + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ (φHat i - m)) = 0 := by
    have h1 : n₀ • (φHat₀ - m) + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ (φHat i - m)) =
        (n₀ • φHat₀ + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ φHat i)) -
          (n₀ • m + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ m)) := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        mulVec_sub, mul_sub, Finset.sum_sub_distrib]; ring
    rw [h1, ← scalarPrecisionMatrix_mulVec, hm_eq, sub_self]
  have hlin : n₀ * (δ ⬝ᵥ (φHat₀ - m)) +
      ∑ i : Fin k, n i * (δ ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - m))) = 0 := by
    have h0 : δ ⬝ᵥ (n₀ • (φHat₀ - m) +
        ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ (φHat i - m))) = 0 := by rw [hres, dotProduct_zero]
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum] using h0
  rw [scalarNegLogLikelihood_def, scalarNegLogLikelihood_def, scalarPrecisionMatrix_mulVec]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  have hdiff :
      ∑ i : Fin k, (n i / 2) * ((φHat i - φ) ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - φ))) -
        ∑ i : Fin k, (n i / 2) * ((φHat i - m) ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - m))) =
      (1 / 2) * (∑ i : Fin k, n i * (δ ⬝ᵥ (rankOneProj (μ i) *ᵥ δ))) -
        ∑ i : Fin k, n i * (δ ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - m))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination (n i / 2) * hproj i
  linear_combination (n₀ / 2) * hbase + hdiff - hlin

/-- The sample-size-weighted scalar MLE globally minimizes the Gaussian negative log-likelihood
objective `scalarNegLogLikelihood`. -/
theorem scalarNegLogLikelihood_mle_le [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) :
    scalarNegLogLikelihood n₀ n μ φHat₀ φHat (scalarMLE n₀ n μ φHat₀ φHat) ≤
      scalarNegLogLikelihood n₀ n μ φHat₀ φHat φ := by
  have hquad := scalarNegLogLikelihood_sub_mle_eq_quadratic hn₀ hn μ φHat₀ φHat φ
  have hnn : 0 ≤ (φ - scalarMLE n₀ n μ φHat₀ φHat) ⬝ᵥ
      (scalarPrecisionMatrix n₀ n μ *ᵥ (φ - scalarMLE n₀ n μ φHat₀ φHat)) := by
    simpa [star_trivial] using
      (posDef_scalarPrecisionMatrix hn₀ hn μ).posSemidef.dotProduct_mulVec_nonneg
        (φ - scalarMLE n₀ n μ φHat₀ φHat)
  linarith

end PrecisionAndNLL

/-! ### Part 2: Algebraic Gauss–Markov optimality for linear estimators -/

section LinearGaussMarkov

variable {X : Type*}

/-- Writing `scalarMLE` as a `linearScalarEstimator` with weights
$\mathbf{L}_0^* = n_0 A(\boldsymbol{\mu})^{-1}$ and
$\boldsymbol{w}_i^* = \frac{n_i}{\boldsymbol{\mu}_i^{\mathrm{T}} \boldsymbol{\mu}_i}
A(\boldsymbol{\mu})^{-1} \boldsymbol{\mu}_i$. -/
theorem linearScalarEstimator_mle_eq_scalarMLE [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (μ : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    linearScalarEstimator μ (n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹)
        (fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i))
        φHat₀ φHat =
      scalarMLE n₀ n μ φHat₀ φHat := by
  rw [linearScalarEstimator_def, scalarMLE_def, mulVec_add, smul_mulVec, mulVec_smul]; congr 1
  rw [mulVec_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [rankOneProj_mulVec, smul_smul, smul_smul, mulVec_smul]; congr 1; ring

private theorem of_mulVec_mul_eq_mul_of [Fintype X] (M : Matrix X X ℝ) (u v : X → ℝ) :
    Matrix.of (fun x₁ x₂ ↦ (M *ᵥ u) x₁ * v x₂) = M * Matrix.of (fun x₁ x₂ ↦ u x₁ * v x₂) := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp only [Matrix.of_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private theorem outerProd_mulVec_eq [Fintype X] (M : Matrix X X ℝ) (u : X → ℝ) :
    outerProd (M *ᵥ u) = M * outerProd u * M.transpose := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp only [outerProd_apply, Matrix.mul_apply, Matrix.transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ by ring

/-- The MLE weights satisfy the linear unbiasedness condition
$\mathbf{L}_0^* + \sum_{i=1}^k \boldsymbol{w}_i^* \boldsymbol{\mu}_i^{\mathrm{T}} = \mathbf{I}$. -/
theorem isUnbiasedLinearScalarEstimator_mle [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) :
    IsUnbiasedLinearScalarEstimator μ (n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹)
      (fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i)) := by
  rw [isUnbiasedLinearScalarEstimator_def]; set A := scalarPrecisionMatrix n₀ n μ
  have hterm : ∀ i : Fin k,
      Matrix.of (fun x₁ x₂ ↦ ((n i / (μ i ⬝ᵥ μ i)) • (A⁻¹ *ᵥ μ i)) x₁ * μ i x₂) =
        A⁻¹ * (n i • rankOneProj (μ i)) := fun i ↦ by
    have h1 : Matrix.of (fun x₁ x₂ ↦ ((n i / (μ i ⬝ᵥ μ i)) • (A⁻¹ *ᵥ μ i)) x₁ * μ i x₂) =
        (n i / (μ i ⬝ᵥ μ i)) • Matrix.of (fun x₁ x₂ ↦ (A⁻¹ *ᵥ μ i) x₁ * μ i x₂) :=
      Matrix.ext fun x₁ x₂ ↦ by
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring
    rw [h1, of_mulVec_mul_eq_mul_of, ← outerProd_def, rankOneProj_def, Matrix.mul_smul,
      Matrix.mul_smul, div_eq_mul_inv, smul_smul]
  simp_rw [hterm]
  rw [show n₀ • A⁻¹ = A⁻¹ * (n₀ • (1 : Matrix X X ℝ)) by rw [Matrix.mul_smul, Matrix.mul_one],
    ← Finset.mul_sum, ← Matrix.mul_add, ← scalarPrecisionMatrix_def,
    inv_mul_scalarPrecisionMatrix hn₀ hn μ]

/-- The covariance matrix of the scalar MLE equals $A(\boldsymbol{\mu})^{-1}$. -/
theorem linearScalarCovMatrix_mle_eq_inv [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) :
    linearScalarCovMatrix n₀ n μ (n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹)
        (fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i)) =
      (scalarPrecisionMatrix n₀ n μ)⁻¹ := by
  rw [linearScalarCovMatrix_def]; set A := scalarPrecisionMatrix n₀ n μ
  have hsym : A⁻¹.transpose = A⁻¹ := isSymm_inv_scalarPrecisionMatrix n₀ n μ
  have h1 : n₀⁻¹ • ((n₀ • A⁻¹) * (n₀ • A⁻¹).transpose) = A⁻¹ * (n₀ • (1 : Matrix X X ℝ)) * A⁻¹ := by
    rw [Matrix.transpose_smul, hsym, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      inv_mul_cancel₀ hn₀.ne', one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have h2 : ∀ i : Fin k,
      ((μ i ⬝ᵥ μ i) / n i) • outerProd ((n i / (μ i ⬝ᵥ μ i)) • (A⁻¹ *ᵥ μ i)) =
        A⁻¹ * (n i • rankOneProj (μ i)) * A⁻¹ := fun i ↦ by
    rw [outerProd_smul, outerProd_mulVec_eq, hsym, smul_smul, rankOneProj_def,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    congr 1; have hni := (hn i).ne'; have hμi := hμ i; field_simp [hni, hμi]
  simp_rw [h2]
  rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add,
    ← scalarPrecisionMatrix_def, inv_mul_scalarPrecisionMatrix hn₀ (fun i ↦ (hn i).le) μ,
    Matrix.one_mul]

/-- Orthogonal covariance decomposition for any unbiased linear estimator:
$$\mathrm{Cov}(\mathbf{L}_0, \boldsymbol{w}) = A(\boldsymbol{\mu})^{-1} +
\mathrm{Cov}(\mathbf{L}_0 - \mathbf{L}_0^*, \boldsymbol{w} - \boldsymbol{w}^*).$$ -/
theorem linearScalarCovMatrix_eq_mle_add_defect [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) {L₀ : Matrix X X ℝ} {w : Fin k → X → ℝ}
    (hUnb : IsUnbiasedLinearScalarEstimator μ L₀ w) :
    linearScalarCovMatrix n₀ n μ L₀ w =
      (scalarPrecisionMatrix n₀ n μ)⁻¹ +
        linearScalarCovMatrix n₀ n μ (L₀ - n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹)
          (fun i ↦ w i - (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i)) := by
  set A := scalarPrecisionMatrix n₀ n μ; set L₀Star := n₀ • A⁻¹
  set wStar : Fin k → X → ℝ := fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • (A⁻¹ *ᵥ μ i)
  set D₀ := L₀ - L₀Star; set d : Fin k → X → ℝ := fun i ↦ w i - wStar i
  have hsym : A⁻¹.transpose = A⁻¹ := isSymm_inv_scalarPrecisionMatrix n₀ n μ
  have hL₀ : L₀ = L₀Star + D₀ := by simp [D₀]
  have hw : ∀ i, w i = wStar i + d i := fun i ↦ by simp [d]
  have hD_unb : D₀ + ∑ i : Fin k, Matrix.of (fun x₁ x₂ ↦ d i x₁ * μ i x₂) = 0 := by
    have h1 := (isUnbiasedLinearScalarEstimator_def μ L₀ w).mp hUnb
    have h2 := (isUnbiasedLinearScalarEstimator_def μ L₀Star wStar).mp
      (isUnbiasedLinearScalarEstimator_mle hn₀ (fun i ↦ (hn i).le) μ)
    rw [show (0 : Matrix X X ℝ) = (L₀ + ∑ i, Matrix.of (fun x₁ x₂ ↦ w i x₁ * μ i x₂)) -
      (L₀Star + ∑ i, Matrix.of (fun x₁ x₂ ↦ wStar i x₁ * μ i x₂)) by rw [h1, h2, sub_self]]
    exact Matrix.ext fun x₁ x₂ ↦ by
      simp only [D₀, d, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply,
        Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
  have hcross :
      n₀⁻¹ • (D₀ * L₀Star.transpose) +
        ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • Matrix.of (fun x₁ x₂ ↦ d i x₁ * wStar i x₂) = 0 := by
    have hc1 : n₀⁻¹ • (D₀ * L₀Star.transpose) = D₀ * A⁻¹ := by
      rw [Matrix.transpose_smul, hsym, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn₀.ne',
        one_smul]
    have hc2 : ∀ i : Fin k,
        ((μ i ⬝ᵥ μ i) / n i) • Matrix.of (fun x₁ x₂ ↦ d i x₁ * wStar i x₂) =
          Matrix.of (fun x₁ x₂ ↦ d i x₁ * μ i x₂) * A⁻¹ := fun i ↦ by
      have hni := (hn i).ne'; have hμi := hμ i; refine Matrix.ext fun x₁ x₂ ↦ ?_
      simp only [wStar, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Pi.smul_apply,
        smul_eq_mul, mulVec]
      have hsym_e : ∀ y, A⁻¹ x₂ y = A⁻¹ y x₂ := fun y ↦ by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym y) x₂
      simp only [show A⁻¹ x₂ ⬝ᵥ μ i = ∑ y, A⁻¹ y x₂ * μ i y by simp only [dotProduct, hsym_e]]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by field_simp [hni, hμi]
    simp_rw [hc2]; rw [hc1, ← Finset.sum_mul, ← Matrix.add_mul, hD_unb, Matrix.zero_mul]
  have hcrossT :
      n₀⁻¹ • (L₀Star * D₀.transpose) +
        ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • Matrix.of (fun x₁ x₂ ↦ wStar i x₁ * d i x₂) = 0 := by
    have hT := congr_arg Matrix.transpose hcross
    simp only [Matrix.transpose_zero, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum] at hT
    convert hT using 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; exact Matrix.ext fun x₁ x₂ ↦ by simp [Matrix.transpose_apply, mul_comm]
  have hL_exp : L₀ * L₀.transpose =
      L₀Star * L₀Star.transpose + D₀ * D₀.transpose +
        D₀ * L₀Star.transpose + L₀Star * D₀.transpose := by
    rw [hL₀, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hw_exp : ∀ i : Fin k, outerProd (w i) =
      outerProd (wStar i) + outerProd (d i) +
        Matrix.of (fun x₁ x₂ ↦ d i x₁ * wStar i x₂) +
        Matrix.of (fun x₁ x₂ ↦ wStar i x₁ * d i x₂) := fun i ↦ Matrix.ext fun x₁ x₂ ↦ by
    simp only [hw i, outerProd_apply, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]; ring
  calc linearScalarCovMatrix n₀ n μ L₀ w
      = (n₀⁻¹ • (L₀Star * L₀Star.transpose) +
          ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • outerProd (wStar i)) +
        (n₀⁻¹ • (D₀ * D₀.transpose) +
          ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • outerProd (d i)) +
        (n₀⁻¹ • (D₀ * L₀Star.transpose) +
          ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • Matrix.of (fun x₁ x₂ ↦ d i x₁ * wStar i x₂)) +
        (n₀⁻¹ • (L₀Star * D₀.transpose) +
          ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • Matrix.of (fun x₁ x₂ ↦ wStar i x₁ * d i x₂)) := by
        rw [linearScalarCovMatrix_def, hL_exp]; simp_rw [hw_exp]
        simp only [smul_add, Finset.sum_add_distrib]; abel
    _ = (scalarPrecisionMatrix n₀ n μ)⁻¹ + linearScalarCovMatrix n₀ n μ D₀ d := by
        rw [hcross, hcrossT, add_zero, add_zero, ← linearScalarCovMatrix_def,
          ← linearScalarCovMatrix_def, linearScalarCovMatrix_mle_eq_inv hn₀ hn hμ]

/-- For any positive semidefinite matrix $\mathbf{H}$ and positive sample sizes,
$\mathrm{tr}(\mathbf{H} \, \mathrm{Cov}(\mathbf{L}_0, \boldsymbol{w})) \ge 0$. -/
theorem trace_mul_linearScalarCovMatrix_nonneg [Fintype X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) (μ : Fin k → X → ℝ) {H : Matrix X X ℝ}
    (hH : H.PosSemidef) (L₀ : Matrix X X ℝ) (w : Fin k → X → ℝ) :
    0 ≤ (H * linearScalarCovMatrix n₀ n μ L₀ w).trace := by
  rw [linearScalarCovMatrix_def, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr hn₀.le) ?_) (Finset.sum_nonneg fun i _ ↦ ?_)
  · have hL : L₀ * L₀.transpose = ∑ y : X, outerProd (fun x ↦ L₀ x y) := Matrix.ext fun x₁ x₂ ↦ by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, outerProd_apply]
    rw [hL, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_nonneg fun y _ ↦ ?_; rw [trace_mul_outerProd]
    simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (fun x ↦ L₀ x y)
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_outerProd]
    refine mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (hn i).le) ?_
    simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (w i)

/-- Gauss–Markov optimality: among all unbiased linear estimators, the scalar MLE achieves the
minimum $\mathbf{H}$-weighted trace covariance $\mathrm{tr}(\mathbf{H} A(\boldsymbol{\mu})^{-1})$.
-/
theorem trace_mul_inv_le_trace_mul_linearScalarCovMatrix [Fintype X] [DecidableEq X] {k : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) {H : Matrix X X ℝ} (hH : H.PosSemidef)
    {L₀ : Matrix X X ℝ} {w : Fin k → X → ℝ} (hUnb : IsUnbiasedLinearScalarEstimator μ L₀ w) :
    (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace ≤
      (H * linearScalarCovMatrix n₀ n μ L₀ w).trace := by
  rw [linearScalarCovMatrix_eq_mle_add_defect hn₀ hn hμ hUnb, Matrix.mul_add, Matrix.trace_add]
  linarith [trace_mul_linearScalarCovMatrix_nonneg hn₀ hn μ hH
    (L₀ - n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹)
    (fun i ↦ w i - (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i))]

end LinearGaussMarkov

/-! ### Part 3: Exact Gaussian-measure moments and EPR (Appendix B eq. (42)) -/

section GaussianMoments

variable {X : Type*}

private lemma memLp_add_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) : MemLp (fun z ↦ f z + g z) 2 ρ := hf.add hg
private lemma memLp_sub_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) : MemLp (fun z ↦ f z - g z) 2 ρ := hf.sub hg
private lemma integrable_add_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) : Integrable (fun z ↦ f z + g z) ρ := hf.add hg
private lemma integrable_mul_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) : Integrable (fun z ↦ f z * g z) ρ :=
  hf.integrable_mul hg
private lemma integral_add_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) :
    ∫ z, (f z + g z) ∂ρ = (∫ z, f z ∂ρ) + ∫ z, g z ∂ρ := integral_add hf hg
private lemma integral_sub_fun {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) :
    ∫ z, (f z - g z) ∂ρ = (∫ z, f z ∂ρ) - ∫ z, g z ∂ρ := integral_sub hf hg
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
    rw [integral_add_fun (hf a (mem_insert_self a s)) (integrable_sum_fun s h2), ih h2]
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
  rw [integral_sub_fun (f := fun u : ℝ ↦ u)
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
private lemma memLp_fst_sub_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φStar : X → ℝ) (x : X) :
    MemLp (fun z : (X → ℝ) × (Fin k → ℝ) ↦ z.1 x - φStar x) 2
      (scalarObsMeasure n₀ n μ φStar) := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def]
  exact memLp_sub_fun ((memLp_eval_pi_gaussianReal φStar (fun _ ↦ Real.toNNReal n₀⁻¹)
    x).comp_measurePreserving measurePreserving_fst) (memLp_const (φStar x))
private lemma memLp_snd_sub_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φStar : X → ℝ) (i : Fin k) :
    MemLp (fun z : (X → ℝ) × (Fin k → ℝ) ↦ z.2 i - μ i ⬝ᵥ φStar) 2
      (scalarObsMeasure n₀ n μ φStar) := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def]
  exact memLp_sub_fun ((memLp_eval_pi_gaussianReal (fun j ↦ μ j ⬝ᵥ φStar)
    (fun j ↦ Real.toNNReal ((μ j ⬝ᵥ μ j) / n j)) i).comp_measurePreserving
    measurePreserving_snd) (memLp_const (μ i ⬝ᵥ φStar))
private lemma integral_fst_sub_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φStar : X → ℝ) (x : X) :
    ∫ z, (z.1 x - φStar x) ∂(scalarObsMeasure n₀ n μ φStar) = 0 := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def,
    integral_comp_mp (g := fun u : X → ℝ ↦ u x - φStar x) measurePreserving_fst
      ((continuous_apply x).sub continuous_const).aestronglyMeasurable,
    integral_eval_sub_pi_gaussianReal]
private lemma integral_snd_sub_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φStar : X → ℝ) (i : Fin k) :
    ∫ z, (z.2 i - μ i ⬝ᵥ φStar) ∂(scalarObsMeasure n₀ n μ φStar) = 0 := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def,
    integral_comp_mp (g := fun u : Fin k → ℝ ↦ u i - μ i ⬝ᵥ φStar) measurePreserving_snd
      ((continuous_apply i).sub continuous_const).aestronglyMeasurable,
    integral_eval_sub_pi_gaussianReal]
private lemma integral_fst_sub_mul_fst_sub_scalarObsMeasure [Fintype X] [DecidableEq X] {k : ℕ}
    {n₀ : ℝ} (hn₀ : 0 < n₀) (n : Fin k → ℝ) (μ : Fin k → X → ℝ) (φStar : X → ℝ) (x y : X) :
    ∫ z, (z.1 x - φStar x) * (z.1 y - φStar y) ∂(scalarObsMeasure n₀ n μ φStar) =
      if x = y then n₀⁻¹ else 0 := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def,
    integral_comp_mp (g := fun u : X → ℝ ↦ (u x - φStar x) * (u y - φStar y)) measurePreserving_fst
      (((continuous_apply x).sub continuous_const).mul
        ((continuous_apply y).sub continuous_const)).aestronglyMeasurable,
    integral_eval_sub_mul_pi_gaussianReal]
  simp [Real.coe_toNNReal _ (inv_nonneg.mpr hn₀.le)]
private lemma integral_snd_sub_mul_snd_sub_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ)
    {n : Fin k → ℝ} (hn : ∀ i, 0 < n i) (μ : Fin k → X → ℝ) (φStar : X → ℝ) (i j : Fin k) :
    ∫ z, (z.2 i - μ i ⬝ᵥ φStar) * (z.2 j - μ j ⬝ᵥ φStar) ∂(scalarObsMeasure n₀ n μ φStar) =
      if i = j then (μ i ⬝ᵥ μ i) / n i else 0 := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def,
    integral_comp_mp (g := fun u : Fin k → ℝ ↦ (u i - μ i ⬝ᵥ φStar) * (u j - μ j ⬝ᵥ φStar))
      measurePreserving_snd (((continuous_apply i).sub continuous_const).mul
        ((continuous_apply j).sub continuous_const)).aestronglyMeasurable,
    integral_eval_sub_mul_pi_gaussianReal]
  rw [Real.coe_toNNReal _ (show 0 ≤ (μ i ⬝ᵥ μ i) / n i from
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (hn i).le)]
private lemma integral_fst_sub_mul_snd_sub_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (μ : Fin k → X → ℝ) (φStar : X → ℝ) (x : X) (i : Fin k) :
    ∫ z, (z.1 x - φStar x) * (z.2 i - μ i ⬝ᵥ φStar) ∂(scalarObsMeasure n₀ n μ φStar) = 0 := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def,
    integral_prod_mul (f := fun u : X → ℝ ↦ u x - φStar x)
      (g := fun s : Fin k → ℝ ↦ s i - μ i ⬝ᵥ φStar),
    integral_eval_sub_pi_gaussianReal, integral_eval_sub_pi_gaussianReal, mul_zero]

private lemma unbiased_linear_sub_eq [Fintype X] [DecidableEq X] {k : ℕ} {μ : Fin k → X → ℝ}
    {L₀ : Matrix X X ℝ} {w : Fin k → X → ℝ} (hUnb : IsUnbiasedLinearScalarEstimator μ L₀ w)
    (φStar : X → ℝ) (z : (X → ℝ) × (Fin k → ℝ)) :
    (L₀ *ᵥ z.1 + ∑ i : Fin k, z.2 i • w i) - φStar =
      L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i := by
  have h1 := (isUnbiasedLinearScalarEstimator_def μ L₀ w).mp hUnb
  have hφ : ∀ x, (L₀ *ᵥ φStar) x + ∑ i : Fin k, (μ i ⬝ᵥ φStar) * w i x = φStar x := fun x ↦ by
    have hx := congr_fun (congr_arg (· *ᵥ φStar) h1) x
    rw [one_mulVec] at hx; rw [← hx, add_mulVec, Pi.add_apply]; congr 1
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    mulVec_sub, sub_mul, Finset.sum_sub_distrib]; linarith [hφ x]

private lemma memLp_linear_err [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (φStar : X → ℝ) (L₀ : Matrix X X ℝ) (w : Fin k → X → ℝ) (x : X) :
    MemLp (fun z : (X → ℝ) × (Fin k → ℝ) ↦
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x) 2
      (scalarObsMeasure n₀ n μ φStar) := by
  have h1 := memLp_sum_fun Finset.univ fun y _ ↦
    (memLp_fst_sub_scalarObsMeasure n₀ n μ φStar y).const_mul (L₀ x y)
  have h2 := memLp_sum_fun Finset.univ fun i _ ↦
    (memLp_snd_sub_scalarObsMeasure n₀ n μ φStar i).const_mul (w i x)
  refine (memLp_add_fun h1 h2).ae_eq (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, mulVec, dotProduct, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma integral_linear_err_mul_eq_cov [Fintype X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) (μ : Fin k → X → ℝ) (φStar : X → ℝ)
    (L₀ : Matrix X X ℝ) (w : Fin k → X → ℝ) (x₁ x₂ : X) :
    ∫ z, (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x₁ *
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x₂
      ∂(scalarObsMeasure n₀ n μ φStar) =
      linearScalarCovMatrix n₀ n μ L₀ w x₁ x₂ := by
  classical
  set ν := scalarObsMeasure n₀ n μ φStar
  have hfst := memLp_fst_sub_scalarObsMeasure n₀ n μ φStar
  have hsnd := memLp_snd_sub_scalarObsMeasure n₀ n μ φStar
  set f₁ : (X → ℝ) × (Fin k → ℝ) → ℝ := fun z ↦ ∑ a : X, L₀ x₁ a * (z.1 a - φStar a)
  set g₁ : (X → ℝ) × (Fin k → ℝ) → ℝ := fun z ↦ ∑ i : Fin k, w i x₁ * (z.2 i - μ i ⬝ᵥ φStar)
  set f₂ : (X → ℝ) × (Fin k → ℝ) → ℝ := fun z ↦ ∑ b : X, L₀ x₂ b * (z.1 b - φStar b)
  set g₂ : (X → ℝ) × (Fin k → ℝ) → ℝ := fun z ↦ ∑ j : Fin k, w j x₂ * (z.2 j - μ j ⬝ᵥ φStar)
  have hf₁ : MemLp f₁ 2 ν := memLp_sum_fun univ fun a _ ↦ (hfst a).const_mul _
  have hg₁ : MemLp g₁ 2 ν := memLp_sum_fun univ fun i _ ↦ (hsnd i).const_mul _
  have hf₂ : MemLp f₂ 2 ν := memLp_sum_fun univ fun b _ ↦ (hfst b).const_mul _
  have hg₂ : MemLp g₂ 2 ν := memLp_sum_fun univ fun j _ ↦ (hsnd j).const_mul _
  have hrewrite :
      (fun z : (X → ℝ) × (Fin k → ℝ) ↦
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x₁ *
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x₂) =
      fun z ↦ ((f₁ z * f₂ z + f₁ z * g₂ z) + g₁ z * f₂ z) + g₁ z * g₂ z := by
    ext z
    have heq : ∀ x, (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x =
        (∑ a : X, L₀ x a * (z.1 a - φStar a)) +
          ∑ i : Fin k, w i x * (z.2 i - μ i ⬝ᵥ φStar) := fun x ↦ by
      simp only [Pi.add_apply, mulVec, dotProduct, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [heq x₁, heq x₂]; dsimp only [f₁, g₁, f₂, g₂]; ring
  have if₁₂ := integrable_mul_fun hf₁ hf₂; have if₁g := integrable_mul_fun hf₁ hg₂
  have ig₁f := integrable_mul_fun hg₁ hf₂; have ig₁₂ := integrable_mul_fun hg₁ hg₂
  rw [hrewrite, integral_add_fun (integrable_add_fun (integrable_add_fun if₁₂ if₁g) ig₁f) ig₁₂,
    integral_add_fun (integrable_add_fun if₁₂ if₁g) ig₁f, integral_add_fun if₁₂ if₁g]
  have hff : ∫ z, f₁ z * f₂ z ∂ν = n₀⁻¹ * (L₀ * L₀.transpose) x₁ x₂ := by
    have hprod : (fun z ↦ f₁ z * f₂ z) = fun z ↦ ∑ a : X, ∑ b : X,
        (L₀ x₁ a * L₀ x₂ b) * ((z.1 a - φStar a) * (z.1 b - φStar b)) := funext fun z ↦ by
      dsimp only [f₁, f₂]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hprod, integral_sum_fun univ fun a _ ↦ integrable_sum_fun univ fun b _ ↦
      (integrable_mul_fun (hfst a) (hfst b)).const_mul _]
    simp_rw [integral_sum_fun univ fun b _ ↦ (integrable_mul_fun (hfst _) (hfst b)).const_mul _,
      integral_const_mul, integral_fst_sub_mul_fst_sub_scalarObsMeasure hn₀]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hcross_zero : ∀ (c : X → ℝ) (d : Fin k → ℝ),
      ∫ z, (∑ a : X, c a * (z.1 a - φStar a)) * (∑ i : Fin k, d i * (z.2 i - μ i ⬝ᵥ φStar))
        ∂ν = 0 := fun c d ↦ by
    have hprod : (fun z : (X → ℝ) × (Fin k → ℝ) ↦
        (∑ a : X, c a * (z.1 a - φStar a)) * (∑ i : Fin k, d i * (z.2 i - μ i ⬝ᵥ φStar))) =
        fun z ↦ ∑ a : X, ∑ i : Fin k,
          (c a * d i) * ((z.1 a - φStar a) * (z.2 i - μ i ⬝ᵥ φStar)) := funext fun z ↦ by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hprod, integral_sum_fun univ fun a _ ↦ integrable_sum_fun univ fun i _ ↦
      (integrable_mul_fun (hfst a) (hsnd i)).const_mul _]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_sum_fun univ fun i _ ↦ (integrable_mul_fun (hfst a) (hsnd i)).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_fst_sub_mul_snd_sub_scalarObsMeasure, mul_zero]
  have hfg : ∫ z, f₁ z * g₂ z ∂ν = 0 := hcross_zero (L₀ x₁) (fun j ↦ w j x₂)
  have hgf : ∫ z, g₁ z * f₂ z ∂ν = 0 := by
    simp_rw [mul_comm (g₁ _) (f₂ _)]; exact hcross_zero (L₀ x₂) (fun i ↦ w i x₁)
  have hgg : ∫ z, g₁ z * g₂ z ∂ν =
      ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) * outerProd (w i) x₁ x₂ := by
    have hprod : (fun z ↦ g₁ z * g₂ z) = fun z ↦ ∑ i : Fin k, ∑ j : Fin k,
        (w i x₁ * w j x₂) * ((z.2 i - μ i ⬝ᵥ φStar) * (z.2 j - μ j ⬝ᵥ φStar)) := funext fun z ↦ by
      dsimp only [g₁, g₂]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hprod, integral_sum_fun univ fun i _ ↦ integrable_sum_fun univ fun j _ ↦
      (integrable_mul_fun (hsnd i) (hsnd j)).const_mul _]
    simp_rw [integral_sum_fun univ fun j _ ↦ (integrable_mul_fun (hsnd _) (hsnd j)).const_mul _,
      integral_const_mul, integral_snd_sub_mul_snd_sub_scalarObsMeasure n₀ hn]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, outerProd_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hff, hfg, hgf, hgg, add_zero, add_zero, linearScalarCovMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Exact Gaussian-measure EPR of any unbiased linear estimator $(\mathbf{L}_0, \boldsymbol{w})$:
$$\mathbb{E}_{\mathtt{G}}\left[(\tilde{\boldsymbol{\phi}} - \boldsymbol{\phi}^*)^{\mathrm{T}}
\mathbf{H} (\tilde{\boldsymbol{\phi}} - \boldsymbol{\phi}^*)\right] =
\mathrm{tr}\!\left(\mathbf{H}\,\mathrm{Cov}(\mathbf{L}_0, \boldsymbol{w})\right).$$ -/
theorem integral_linearScalarEstimator_epr_eq_trace_cov [Fintype X] [DecidableEq X] {k : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) (μ : Fin k → X → ℝ)
    (φStar : X → ℝ) (H : Matrix X X ℝ) {L₀ : Matrix X X ℝ} {w : Fin k → X → ℝ}
    (hUnb : IsUnbiasedLinearScalarEstimator μ L₀ w) :
    ∫ z, ((L₀ *ᵥ z.1 + ∑ i : Fin k, z.2 i • w i) - φStar) ⬝ᵥ
        (H *ᵥ ((L₀ *ᵥ z.1 + ∑ i : Fin k, z.2 i • w i) - φStar))
      ∂(scalarObsMeasure n₀ n μ φStar) =
      (H * linearScalarCovMatrix n₀ n μ L₀ w).trace := by
  simp_rw [unbiased_linear_sub_eq hUnb φStar]
  rw [integral_bilinear_eq_sum H (memLp_linear_err n₀ n μ φStar L₀ w)
    (memLp_linear_err n₀ n μ φStar L₀ w)]
  simp_rw [integral_linear_err_mul_eq_cov hn₀ hn]
  have hCsym : (linearScalarCovMatrix n₀ n μ L₀ w).IsSymm := by
    rw [linearScalarCovMatrix_def]; refine Matrix.ext fun x₁ x₂ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.mul_apply, outerProd_apply, smul_eq_mul]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  have hsym := congr_fun (congr_fun hCsym x₁) x₂
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]

private lemma scalarMLEFromObs_eq_linear [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (μ : Fin k → X → ℝ) (z : (X → ℝ) × (Fin k → ℝ)) :
    scalarMLEFromObs n₀ n μ z =
      (n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹) *ᵥ z.1 +
        ∑ i : Fin k, z.2 i •
          ((n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i)) := by
  rw [scalarMLEFromObs_def, mulVec_add, smul_mulVec, mulVec_smul]; congr 1; rw [mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_smul, smul_smul]; congr 1; ring

/-- Exact unbiasedness of the sample-size-weighted scalar MLE under the canonical Gaussian
observation measure `scalarObsMeasure`. -/
theorem integral_scalarMLEFromObs_eq_self [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ)
    (φStar : X → ℝ) (x : X) :
    ∫ z, scalarMLEFromObs n₀ n μ z x ∂(scalarObsMeasure n₀ n μ φStar) = φStar x := by
  set L₀ := n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹
  set w : Fin k → X → ℝ :=
    fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i)
  have h_eq : ∀ z, scalarMLEFromObs n₀ n μ z x =
      φStar x + (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x := fun z ↦ by
    have h1 := congr_fun (unbiased_linear_sub_eq (isUnbiasedLinearScalarEstimator_mle hn₀ hn μ)
      φStar z) x
    have h2 := congr_fun (scalarMLEFromObs_eq_linear n₀ n μ z) x
    simp only [Pi.sub_apply] at h1; linarith
  simp_rw [h_eq]; rw [integral_add_fun (integrable_const (φStar x))
      ((memLp_linear_err n₀ n μ φStar L₀ w x).integrable one_le_two),
    integral_const, probReal_univ, one_smul]
  have hfst := fun y ↦ (memLp_fst_sub_scalarObsMeasure n₀ n μ φStar y).integrable one_le_two
  have hsnd := fun i ↦ (memLp_snd_sub_scalarObsMeasure n₀ n μ φStar i).integrable one_le_two
  rw [show (fun z : (X → ℝ) × (Fin k → ℝ) ↦
        (L₀ *ᵥ (z.1 - φStar) + ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) • w i) x) =
      fun z ↦ (∑ y : X, L₀ x y * (z.1 y - φStar y)) +
        (∑ i : Fin k, w i x * (z.2 i - μ i ⬝ᵥ φStar)) from funext fun z ↦ by
      simp only [Pi.add_apply, mulVec, dotProduct, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
    integral_add_fun (integrable_sum_fun univ fun y _ ↦ (hfst y).const_mul _)
      (integrable_sum_fun univ fun i _ ↦ (hsnd i).const_mul _),
    integral_sum_fun univ fun y _ ↦ (hfst y).const_mul _,
    integral_sum_fun univ fun i _ ↦ (hsnd i).const_mul _]
  simp_rw [integral_const_mul, integral_fst_sub_scalarObsMeasure,
    integral_snd_sub_scalarObsMeasure, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Appendix B eq. (42) (`\label{eq:mnb}`)**: The exact Gaussian-measure EPR of the
sample-size-weighted scalar MLE equals
$\mathrm{tr}\!\left(\mathbf{H} A(\boldsymbol{\mu})^{-1}\right)$. -/
theorem integral_scalarMLEFromObs_epr_eq_trace_inv [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) (φStar : X → ℝ) (H : Matrix X X ℝ) :
    ∫ z, (scalarMLEFromObs n₀ n μ z - φStar) ⬝ᵥ
        (H *ᵥ (scalarMLEFromObs n₀ n μ z - φStar))
      ∂(scalarObsMeasure n₀ n μ φStar) =
      (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace := by
  simp_rw [scalarMLEFromObs_eq_linear n₀ n μ]
  rw [integral_linearScalarEstimator_epr_eq_trace_cov hn₀ hn μ φStar H
    (isUnbiasedLinearScalarEstimator_mle hn₀ (fun i ↦ (hn i).le) μ),
    linearScalarCovMatrix_mle_eq_inv hn₀ hn hμ]

end GaussianMoments

/-! ### Part 4: Multivariate Gaussian Cramér–Rao Lower Bound (Theorem 2, Appendix B eq. (43)) -/

section CramerRao

variable {X : Type*}

/-- The score vector
$$S(z) = n_0 (z_0 - \boldsymbol{\phi}^*) +
\sum_{i=1}^k \frac{n_i (s_i - \boldsymbol{\mu}_i^{\mathrm{T}} \boldsymbol{\phi}^*)}{
\boldsymbol{\mu}_i^{\mathrm{T}} \boldsymbol{\mu}_i} \boldsymbol{\mu}_i$$
of the Gaussian observation model `scalarObsMeasure n₀ n μ φStar`. -/
def scalarObsScore [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (φStar : X → ℝ) (z : (X → ℝ) × (Fin k → ℝ)) : X → ℝ :=
  n₀ • (z.1 - φStar) +
    ∑ i : Fin k, (n i * (z.2 i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i)) • μ i

/-- Definitional unfolding of `scalarObsScore`. -/
theorem scalarObsScore_def [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (φStar : X → ℝ) (z : (X → ℝ) × (Fin k → ℝ)) :
    scalarObsScore n₀ n μ φStar z =
      n₀ • (z.1 - φStar) +
        ∑ i : Fin k, (n i * (z.2 i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i)) • μ i := by rfl

/-- The MLE error is the inverse Fisher precision matrix applied to the score vector:
$\tilde{\boldsymbol{\phi}}_{\mathrm{ML}}(z) - \boldsymbol{\phi}^* =
A(\boldsymbol{\mu})^{-1} S(z)$. -/
theorem scalarMLEFromObs_sub_eq_inv_mulVec_score [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) (φStar : X → ℝ)
    (z : (X → ℝ) × (Fin k → ℝ)) :
    scalarMLEFromObs n₀ n μ z - φStar =
      (scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ scalarObsScore n₀ n μ φStar z := by
  have hscore : scalarObsScore n₀ n μ φStar z =
      (n₀ • z.1 + ∑ i : Fin k, (n i * z.2 i / (μ i ⬝ᵥ μ i)) • μ i) -
        scalarPrecisionMatrix n₀ n μ *ᵥ φStar := by
    rw [scalarObsScore_def, scalarPrecisionMatrix_mulVec]
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      rankOneProj_mulVec]
    have hterm : ∀ i : Fin k,
        n i * (z.2 i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i) * μ i x =
          n i * z.2 i / (μ i ⬝ᵥ μ i) * μ i x -
            n i * ((μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i) * μ i x) := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    ring
  rw [hscore, mulVec_sub, mulVec_mulVec, inv_mul_scalarPrecisionMatrix hn₀ hn μ, one_mulVec,
    scalarMLEFromObs_def]

private lemma gaussianReal_shift_eq_withDensity {m δ : ℝ} {v : NNReal} (hv : v ≠ 0) :
    gaussianReal (m + δ) v =
      (gaussianReal m v).withDensity
        (fun u ↦ ENNReal.ofReal (Real.exp (δ * (u - m) / (v : ℝ) - δ ^ 2 / (2 * (v : ℝ))))) := by
  rw [gaussianReal_of_var_ne_zero (m + δ) hv, gaussianReal_of_var_ne_zero m hv, ← withDensity_mul]
  · congr 1; ext u
    simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m v u)]
    congr 1; simp only [gaussianPDFReal_def]; rw [mul_assoc _ (Real.exp _), ← Real.exp_add]; congr 2
    have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv; field_simp [hv0]; ring
  · exact measurable_gaussianPDF m v
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((((measurable_id.sub_const m).const_mul δ).div_const (v : ℝ)).sub_const _))

private lemma scalarObsMeasure_shift_eq_withDensity [Fintype X] [DecidableEq X] {k : ℕ}
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) (φStar : X → ℝ) (y : X) (t : ℝ) :
    scalarObsMeasure n₀ n μ (φStar + t • (Pi.single y (1 : ℝ) : X → ℝ)) =
      (scalarObsMeasure n₀ n μ φStar).withDensity (fun z ↦
        ENNReal.ofReal (Real.exp
          (t * scalarObsScore n₀ n μ φStar z y -
            t ^ 2 / 2 * (n₀ + ∑ i : Fin k, n i * (μ i y) ^ 2 / (μ i ⬝ᵥ μ i))))) := by
  have hv₀_pos : (0 : ℝ) < n₀⁻¹ := inv_pos.mpr hn₀
  have hv₀ : Real.toNNReal n₀⁻¹ ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv₀_coe : (Real.toNNReal n₀⁻¹ : ℝ) = n₀⁻¹ := Real.coe_toNNReal _ hv₀_pos.le
  have hvi_pos : ∀ i, 0 < (μ i ⬝ᵥ μ i) / n i := fun i ↦
    div_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (hμ i).symm) (hn i)
  have hvi : ∀ i, Real.toNNReal ((μ i ⬝ᵥ μ i) / n i) ≠ 0 := fun i ↦ by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith [hvi_pos i]
  have hvi_coe : ∀ i, (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i) : ℝ) = (μ i ⬝ᵥ μ i) / n i :=
    fun i ↦ Real.coe_toNNReal _ (hvi_pos i).le
  set e_y : X → ℝ := Pi.single y (1 : ℝ)
  set r₁ : (X → ℝ) → ℝ := fun u ↦ Real.exp (t * n₀ * (u y - φStar y) - t ^ 2 / 2 * n₀)
  set r₂ : (Fin k → ℝ) → ℝ := fun s ↦ Real.exp (∑ i : Fin k,
    (t * (n i * (s i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i) * μ i y) -
      t ^ 2 / 2 * (n i * (μ i y) ^ 2 / (μ i ⬝ᵥ μ i))))
  have hr₁_meas : Measurable fun u ↦ ENNReal.ofReal (r₁ u) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((((measurable_pi_apply y).sub_const _).const_mul _).sub_const _))
  have hr₂_meas : Measurable fun s ↦ ENNReal.ofReal (r₂ s) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum univ fun i _ ↦
      ((((((measurable_pi_apply i).sub_const _).const_mul _).div_const _).mul_const _).const_mul
        _).sub_const _))
  have h_fst : gaussianInfoMeasure n₀ (φStar + t • e_y) =
      (gaussianInfoMeasure n₀ φStar).withDensity (fun u ↦ ENNReal.ofReal (r₁ u)) := by
    rw [gaussianInfoMeasure_def, gaussianInfoMeasure_def]; set v₀ := Real.toNNReal n₀⁻¹
    have hshift : (fun x : X ↦ gaussianReal ((φStar + t • e_y) x) v₀) =
      fun x : X ↦ (gaussianReal (φStar x) v₀).withDensity (fun u ↦ ENNReal.ofReal (Real.exp
        ((t * e_y x) * (u - φStar x) / (v₀ : ℝ) - (t * e_y x) ^ 2 / (2 * (v₀ : ℝ))))) :=
      funext fun x ↦ by
        simp only [Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; exact gaussianReal_shift_eq_withDensity hv₀
    have hsf : ∀ x : X, SigmaFinite ((gaussianReal (φStar x) v₀).withDensity (fun u ↦
        ENNReal.ofReal (Real.exp ((t * e_y x) * (u - φStar x) / (v₀ : ℝ) -
          (t * e_y x) ^ 2 / (2 * (v₀ : ℝ)))))) := fun x ↦ by
      rw [← gaussianReal_shift_eq_withDensity hv₀]; infer_instance
    rw [hshift, TauCeti.pi_withDensity]
    · congr 1; ext u; rw [← ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ (Real.exp_pos _).le)]
      congr 1; rw [← Real.exp_sum]; congr 1; rw [Finset.sum_eq_single y]
      · simp only [e_y, Pi.single_eq_same, mul_one, v₀, hv₀_coe]; field_simp [hn₀.ne']
      · intro x _ hxy; simp [e_y, Pi.single_eq_of_ne hxy]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro x; exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((((measurable_id.sub_const _).const_mul _).div_const _).sub_const _))
  have h_snd : (Measure.pi fun i : Fin k ↦
        gaussianReal (μ i ⬝ᵥ (φStar + t • e_y)) (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i))) =
      (Measure.pi fun i : Fin k ↦
        gaussianReal (μ i ⬝ᵥ φStar) (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i))).withDensity
        (fun s ↦ ENNReal.ofReal (r₂ s)) := by
    set vi : Fin k → NNReal := fun i ↦ Real.toNNReal ((μ i ⬝ᵥ μ i) / n i)
    have hdot : ∀ i : Fin k, μ i ⬝ᵥ (φStar + t • e_y) = μ i ⬝ᵥ φStar + t * μ i y := fun i ↦ by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
    have hshift : (fun i : Fin k ↦ gaussianReal (μ i ⬝ᵥ (φStar + t • e_y)) (vi i)) =
      fun i : Fin k ↦ (gaussianReal (μ i ⬝ᵥ φStar) (vi i)).withDensity (fun s ↦ ENNReal.ofReal
        (Real.exp ((t * μ i y) * (s - μ i ⬝ᵥ φStar) / (vi i : ℝ) -
          (t * μ i y) ^ 2 / (2 * (vi i : ℝ))))) :=
      funext fun i ↦ by rw [hdot i]; exact gaussianReal_shift_eq_withDensity (hvi i)
    have hsf : ∀ i : Fin k, SigmaFinite ((gaussianReal (μ i ⬝ᵥ φStar) (vi i)).withDensity (fun s ↦
        ENNReal.ofReal (Real.exp ((t * μ i y) * (s - μ i ⬝ᵥ φStar) / (vi i : ℝ) -
          (t * μ i y) ^ 2 / (2 * (vi i : ℝ)))))) := fun i ↦ by
      rw [← gaussianReal_shift_eq_withDensity (hvi i)]; infer_instance
    rw [hshift, TauCeti.pi_withDensity]
    · congr 1; ext s; rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
      congr 1; rw [← Real.exp_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [vi, hvi_coe i]; have hni := (hn i).ne'; have hμi := hμ i; field_simp [hni, hμi]
    · intro i; exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((((measurable_id.sub_const _).const_mul _).div_const _).sub_const _))
  rw [scalarObsMeasure_def, scalarObsMeasure_def, h_fst, h_snd]
  have : SFinite ((gaussianInfoMeasure n₀ φStar).withDensity fun u ↦ ENNReal.ofReal (r₁ u)) := by
    rw [← h_fst]; infer_instance
  have : SFinite ((Measure.pi fun i : Fin k ↦ gaussianReal (μ i ⬝ᵥ φStar)
      (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i))).withDensity fun s ↦ ENNReal.ofReal (r₂ s)) := by
    rw [← h_snd]; infer_instance
  rw [prod_withDensity_right hr₂_meas, prod_withDensity_left hr₁_meas, ← withDensity_mul]
  · congr 1; ext z; simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; dsimp only [r₁, r₂]; rw [← Real.exp_add]; congr 1
    simp only [scalarObsScore_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  · exact hr₁_meas.comp measurable_fst
  · exact hr₂_meas.comp measurable_snd

private lemma integrable_exp_mul_abs_gaussianReal (m : ℝ) (v : NNReal) (α : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (α * |u|)) (gaussianReal m v) := by
  have hdom := integrable_add_fun (integrable_exp_mul_gaussianReal (μ := m) (v := v) α)
    (integrable_exp_mul_gaussianReal (μ := m) (v := v) (-α))
  refine hdom.mono' (Real.measurable_exp.comp
      (continuous_abs.measurable.const_mul α)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos ((-α) * u)]
  · rw [abs_of_neg hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (α * u)]
private lemma integrable_fintype_prod_of_nonneg {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (f : ι → ℝ → ℝ) (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i u, 0 ≤ f i u) (hf_int : ∀ i, Integrable (f i) (ν i)) :
    Integrable (fun x : ι → ℝ ↦ ∏ i : ι, f i (x i)) (Measure.pi ν) := by
  refine ⟨(Finset.measurable_prod univ fun i _ ↦
      (hf_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_eq : (fun x : ι → ℝ ↦ ‖∏ i : ι, f i (x i)‖ₑ) =
      fun x : ι → ℝ ↦ ∏ i : ι, ENNReal.ofReal (f i (x i)) := funext fun x ↦ by
    rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ ↦ hf_nn i (x i)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hf_nn i (x i))]
  rw [h_eq, TauCeti.lintegral_fintype_prod_eq_prod ν (f := fun i u ↦ ENNReal.ofReal (f i u))
    (fun i ↦ ENNReal.measurable_ofReal.comp (hf_meas i))]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  have hi := (hf_int i).2; rw [HasFiniteIntegral] at hi
  simpa only [← Real.eNorm_eq_ofReal (hf_nn i _)] using hi
private lemma integrable_exp_absNorm_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ)
    (n : Fin k → ℝ) (μ : Fin k → X → ℝ) (φStar : X → ℝ) (α : ℝ) :
    Integrable (fun z : (X → ℝ) × (Fin k → ℝ) ↦
        Real.exp (α * (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|)))
      (scalarObsMeasure n₀ n μ φStar) := by
  rw [scalarObsMeasure_def, gaussianInfoMeasure_def]
  have hprod : (fun z : (X → ℝ) × (Fin k → ℝ) ↦
      Real.exp (α * (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|))) =
    fun z ↦ (∏ y : X, Real.exp (α * |z.1 y|)) * (∏ i : Fin k, Real.exp (α * |z.2 i|)) :=
    funext fun z ↦ by
      rw [mul_add, Real.exp_add, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
  rw [hprod]
  have hm : Measurable (fun u : ℝ ↦ Real.exp (α * |u|)) :=
    Real.measurable_exp.comp (continuous_abs.measurable.const_mul α)
  exact Integrable.mul_prod (L := ℝ)
    (integrable_fintype_prod_of_nonneg (fun y ↦ gaussianReal (φStar y) (Real.toNNReal n₀⁻¹))
      (fun _ u ↦ Real.exp (α * |u|)) (fun _ ↦ hm) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun y ↦ integrable_exp_mul_abs_gaussianReal (φStar y) (Real.toNNReal n₀⁻¹) α))
    (integrable_fintype_prod_of_nonneg
      (fun i ↦ gaussianReal (μ i ⬝ᵥ φStar) (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i)))
      (fun _ u ↦ Real.exp (α * |u|)) (fun _ ↦ hm) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun i ↦ integrable_exp_mul_abs_gaussianReal (μ i ⬝ᵥ φStar)
        (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i)) α))
private lemma one_add_pow_le_two_mul_exp {a : ℝ} (ha : 0 ≤ a) (r : ℕ) :
    1 + a ^ r ≤ 2 * Real.exp ((r : ℝ) * a) := by
  have h1 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have h2 : a ^ r ≤ Real.exp ((r : ℝ) * a) :=
    (pow_le_pow_left₀ ha h1 r).trans_eq (Real.exp_nat_mul a r).symm
  linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg r) ha)]
private lemma abs_scalarObsScore_le [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φStar : X → ℝ) (y : X) :
    ∃ B ≥ 0, ∃ D ≥ 0, ∀ z : (X → ℝ) × (Fin k → ℝ),
      |scalarObsScore n₀ n μ φStar z y| ≤
        B * (∑ x : X, |z.1 x| + ∑ i : Fin k, |z.2 i|) + D := by
  refine ⟨|n₀| + ∑ i : Fin k, |n i * μ i y / (μ i ⬝ᵥ μ i)|,
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    |n₀ * φStar y| + ∑ i : Fin k, |n i * (μ i ⬝ᵥ φStar) * μ i y / (μ i ⬝ᵥ μ i)|,
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun z ↦ ?_⟩
  set a := ∑ x : X, |z.1 x| + ∑ i : Fin k, |z.2 i|
  have ha_fst : |z.1 y| ≤ a := by
    have h1 := Finset.single_le_sum (fun x _ ↦ abs_nonneg (z.1 x)) (Finset.mem_univ y)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ univ) ↦ abs_nonneg (z.2 i)]
  have ha_snd : ∀ i : Fin k, |z.2 i| ≤ a := fun i ↦ by
    have h2 := Finset.single_le_sum (fun j _ ↦ abs_nonneg (z.2 j)) (Finset.mem_univ i)
    linarith [Finset.sum_nonneg fun x (_ : x ∈ univ) ↦ abs_nonneg (z.1 x)]
  rw [scalarObsScore_def]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply]
  have htri1 := abs_add_le (n₀ * (z.1 y - φStar y))
    (∑ i : Fin k, n i * (z.2 i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i) * μ i y)
  have htri2 := Finset.abs_sum_le_sum_abs
    (fun i : Fin k ↦ n i * (z.2 i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i) * μ i y) univ
  have h0 : |n₀ * (z.1 y - φStar y)| ≤ |n₀| * a + |n₀ * φStar y| := by
    rw [mul_sub]; exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr)
  have hsum : ∑ i : Fin k, |n i * (z.2 i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i) * μ i y| ≤
      (∑ i : Fin k, |n i * μ i y / (μ i ⬝ᵥ μ i)|) * a +
        ∑ i : Fin k, |n i * (μ i ⬝ᵥ φStar) * μ i y / (μ i ⬝ᵥ μ i)| := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show n i * (z.2 i - μ i ⬝ᵥ φStar) / (μ i ⬝ᵥ μ i) * μ i y =
        (n i * μ i y / (μ i ⬝ᵥ μ i)) * z.2 i -
          n i * (μ i ⬝ᵥ φStar) * μ i y / (μ i ⬝ᵥ μ i) by ring]
    exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact ha_snd i)
  linarith
private lemma integral_scalarObsScore_eq_zero [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φStar : X → ℝ) (y : X) :
    ∫ z, scalarObsScore n₀ n μ φStar z y ∂(scalarObsMeasure n₀ n μ φStar) = 0 := by
  have hexp : (fun z : (X → ℝ) × (Fin k → ℝ) ↦ scalarObsScore n₀ n μ φStar z y) =
      fun z ↦ n₀ * (z.1 y - φStar y) +
        ∑ i : Fin k, (n i * μ i y / (μ i ⬝ᵥ μ i)) * (z.2 i - μ i ⬝ᵥ φStar) := funext fun z ↦ by
    simp only [scalarObsScore_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hs := fun i ↦
    ((memLp_snd_sub_scalarObsMeasure n₀ n μ φStar i).integrable one_le_two).const_mul
      (n i * μ i y / (μ i ⬝ᵥ μ i))
  rw [hexp, integral_add_fun
      (((memLp_fst_sub_scalarObsMeasure n₀ n μ φStar y).integrable one_le_two).const_mul _)
      (integrable_sum_fun univ fun i _ ↦ hs i),
    integral_const_mul, integral_fst_sub_scalarObsMeasure, mul_zero, zero_add,
    integral_sum_fun univ fun i _ ↦ hs i]
  simp_rw [integral_const_mul, integral_snd_sub_scalarObsMeasure, mul_zero, Finset.sum_const_zero]

/-- **Multivariate Gaussian Score Identity**: For any measurable, unbiased estimator $T$ with
polynomial growth, differentiating $\mathbb{E}_{\boldsymbol{\phi}}[T(z)_x] = \phi_x$ under the
integral sign yields
$$\mathbb{E}_{\boldsymbol{\phi}^*}\!\left[(T(z)_x - \phi^*_x) S(z)_y\right] =
\delta_{x, y}.$$ -/
theorem integral_sub_mul_score_eq_kronecker [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) (φStar : X → ℝ)
    {T : (X → ℝ) × (Fin k → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(scalarObsMeasure n₀ n μ φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) ^ r))
    (x y : X) :
    ∫ z, (T z x - φStar x) * scalarObsScore n₀ n μ φStar z y
      ∂(scalarObsMeasure n₀ n μ φStar) = if x = y then 1 else 0 := by
  rcases hT_poly with ⟨C, hC, r, hT_bound⟩
  rcases abs_scalarObsScore_le n₀ n μ φStar y with ⟨B, hB, D, hD, hS_bound⟩
  set ν := scalarObsMeasure n₀ n μ φStar
  set S : (X → ℝ) × (Fin k → ℝ) → ℝ := fun z ↦ scalarObsScore n₀ n μ φStar z y
  set q : ℝ := n₀ + ∑ i : Fin k, n i * (μ i y) ^ 2 / (μ i ⬝ᵥ μ i)
  have hq_nn : 0 ≤ q := add_nonneg hn₀.le (Finset.sum_nonneg fun i _ ↦
    div_nonneg (mul_nonneg (hn i).le (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  set L : ℝ → (X → ℝ) × (Fin k → ℝ) → ℝ := fun t z ↦ Real.exp (t * S z - t ^ 2 / 2 * q)
  set F : ℝ → (X → ℝ) × (Fin k → ℝ) → ℝ := fun t z ↦ L t z * T z x
  set F' : ℝ → (X → ℝ) × (Fin k → ℝ) → ℝ := fun t z ↦ (S z - t * q) * L t z * T z x
  have hS_eq : S = fun z ↦ n₀ * (z.1 y - φStar y) +
      ∑ i : Fin k, (n i * μ i y / (μ i ⬝ᵥ μ i)) * (z.2 i - μ i ⬝ᵥ φStar) := funext fun z ↦ by
    simp only [S, scalarObsScore_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hS_meas : Measurable S := by
    rw [hS_eq]; exact ((((measurable_pi_apply y).comp measurable_fst).sub_const _).const_mul _).add
      (Finset.measurable_sum univ fun i _ ↦
        (((measurable_pi_apply i).comp measurable_snd).sub_const _).const_mul _)
  have hL_meas : ∀ t, Measurable (L t) := fun t ↦
    Real.measurable_exp.comp ((hS_meas.const_mul t).sub_const _)
  have hF_meas : ∀ t, AEStronglyMeasurable (F t) ν := fun t ↦
    ((hL_meas t).mul (hT_meas x)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) ν :=
    (((hS_meas.sub_const _).mul (hL_meas 0)).mul (hT_meas x)).aestronglyMeasurable
  have hT_exp : ∀ z, |T z x| ≤
      (2 * C) * Real.exp ((r : ℝ) * (∑ u : X, |z.1 u| + ∑ i : Fin k, |z.2 i|)) := fun z ↦ by
    set a := ∑ u : X, |z.1 u| + ∑ i : Fin k, |z.2 i|
    have ha_nn : 0 ≤ a := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc |T z x| ≤ C * (1 + a ^ r) := hT_bound z x
      _ ≤ C * (2 * Real.exp ((r : ℝ) * a)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le_two_mul_exp ha_nn r) hC
      _ = (2 * C) * Real.exp ((r : ℝ) * a) := by ring
  have hF0_int : Integrable (F 0) ν :=
    ((integrable_exp_absNorm_scalarObsMeasure n₀ n μ φStar (r : ℝ)).const_mul (2 * C)).mono'
      (hF_meas 0) (Filter.Eventually.of_forall fun z ↦ by
        simpa [F, L, Real.norm_eq_abs] using hT_exp z)
  set K : ℝ := (1 + q) * (2 * C) * Real.exp (2 * D)
  set bound : (X → ℝ) × (Fin k → ℝ) → ℝ := fun z ↦
    K * Real.exp ((2 * B + (r : ℝ)) * (∑ u : X, |z.1 u| + ∑ i : Fin k, |z.2 i|))
  have hbound_int : Integrable bound ν :=
    (integrable_exp_absNorm_scalarObsMeasure n₀ n μ φStar (2 * B + (r : ℝ))).const_mul K
  have h_bound : ∀ᵐ z ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t z‖ ≤ bound z :=
    Filter.Eventually.of_forall fun z t ht ↦ by
      set a := ∑ u : X, |z.1 u| + ∑ i : Fin k, |z.2 i|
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
      rw [Real.norm_eq_abs, show F' t z = (S z - t * q) * L t z * T z x from rfl,
        abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have he2 : Real.exp |S z| * Real.exp |S z| = Real.exp (2 * |S z|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hadd : Real.exp ((2 * B) * a) * Real.exp ((r : ℝ) * a) =
          Real.exp ((2 * B + (r : ℝ)) * a) := by rw [← Real.exp_add]; congr 1; ring
      calc |S z - t * q| * L t z * |T z x|
          ≤ ((1 + q) * Real.exp |S z|) * Real.exp |S z| * ((2 * C) * Real.exp ((r : ℝ) * a)) := by
              gcongr; exact hT_exp z
        _ = (1 + q) * (2 * C) * Real.exp (2 * |S z|) * Real.exp ((r : ℝ) * a) := by
              linear_combination (1 + q) * (2 * C) * Real.exp ((r : ℝ) * a) * he2
        _ ≤ (1 + q) * (2 * C) * (Real.exp (2 * D) * Real.exp ((2 * B) * a)) *
              Real.exp ((r : ℝ) * a) := by gcongr
        _ = bound z := by
              simp only [bound, K]; linear_combination (1 + q) * (2 * C) * Real.exp (2 * D) * hadd
  have h_diff : ∀ᵐ z ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s ↦ F s z) (F' t z) t :=
    Filter.Eventually.of_forall fun z t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * S z) (S z) t := by
        simpa using (hasDerivAt_id t).mul_const (S z)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * q) (t * q) t := by
        have hp := ((hasDerivAt_pow 2 t).div_const 2).mul_const q
        rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 * q = t * q by norm_num] at hp
      exact (by simpa [L, mul_comm] using (h1.sub h2).exp :
        HasDerivAt (fun s : ℝ ↦ L s z) ((S z - t * q) * L t z) t).mul_const (T z x)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (Filter.Eventually.of_forall hF_meas)
    hF0_int hF'_meas h_bound hbound_int h_diff).2
  set e_y : X → ℝ := Pi.single y (1 : ℝ)
  have hF_eval : ∀ t : ℝ, ∫ z, F t z ∂ν = φStar x + t * e_y x := fun t ↦ by
    have h_unb_t := hT_unb (φStar + t • e_y) x
    rw [scalarObsMeasure_shift_eq_withDensity hn₀ hn hμ φStar y t] at h_unb_t
    change ∫ z, T z x ∂(ν.withDensity fun z ↦ ENNReal.ofReal (L t z)) = (φStar + t • e_y) x
      at h_unb_t
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z ↦ ENNReal.ofReal (L t z))
      (ENNReal.measurable_ofReal.comp (hL_meas t))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h_unb_t
    simp_rw [show ∀ z, (ENNReal.ofReal (L t z)).toReal • T z x = F t z from fun z ↦ by
      simp [F, L, ENNReal.toReal_ofReal (Real.exp_pos _).le]] at h_unb_t
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h_unb_t
  have hderiv_rhs : HasDerivAt (fun t : ℝ ↦ ∫ z, F t z ∂ν) (e_y x) 0 := by
    simp_rw [hF_eval]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e_y x)).const_add (φStar x)
  have h_eq : ∫ z, T z x * S z ∂ν = e_y x := by
    simpa [F', L, mul_comm] using hderiv_int.unique hderiv_rhs
  have hTS_int : Integrable (fun z ↦ T z x * S z) ν :=
    hbound_int.mono' ((hT_meas x).mul hS_meas).aestronglyMeasurable
      (h_bound.mono fun z hz ↦ by
        simpa [F', L, mul_comm] using hz 0 (Metric.mem_ball_self zero_lt_one))
  have hS_int : Integrable S ν := by
    rw [hS_eq]; exact integrable_add_fun
      (((memLp_fst_sub_scalarObsMeasure n₀ n μ φStar y).integrable one_le_two).const_mul _)
      (integrable_sum_fun univ fun i _ ↦
        ((memLp_snd_sub_scalarObsMeasure n₀ n μ φStar i).integrable one_le_two).const_mul _)
  rw [show (fun z ↦ (T z x - φStar x) * scalarObsScore n₀ n μ φStar z y) =
      fun z ↦ T z x * S z - φStar x * S z from funext fun z ↦ by dsimp only [S]; ring,
    integral_sub_fun hTS_int (hS_int.const_mul (φStar x)), integral_const_mul,
    integral_scalarObsScore_eq_zero, mul_zero, sub_zero, h_eq]
  by_cases hxy : x = y <;> simp [e_y, hxy]

/-- **Orthogonal EPR Decomposition for Regular Unbiased Estimators**: For any measurable, unbiased
estimator $T$ with polynomial growth and any matrix $\mathbf{H} \in \mathbb{R}^{|\mathcal{X}|
\times |\mathcal{X}|}$, the cross-term between $T - \tilde{\boldsymbol{\phi}}_{\mathrm{ML}}$ and
$\tilde{\boldsymbol{\phi}}_{\mathrm{ML}} - \boldsymbol{\phi}^*$ vanishes identically, giving
$$\mathbb{E}_{\mathtt{G}}\!\left[(T - \boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H}
(T - \boldsymbol{\phi}^*)\right] =
\mathrm{tr}\!\left(\mathbf{H} A(\boldsymbol{\mu})^{-1}\right) +
\mathbb{E}_{\mathtt{G}}\!\left[(T - \tilde{\boldsymbol{\phi}}_{\mathrm{ML}})^{\mathrm{T}}
\mathbf{H} (T - \tilde{\boldsymbol{\phi}}_{\mathrm{ML}})\right].$$ -/
theorem integral_epr_eq_trace_inv_add_excess [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) (φStar : X → ℝ) (H : Matrix X X ℝ)
    {T : (X → ℝ) × (Fin k → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(scalarObsMeasure n₀ n μ φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) ^ r)) :
    ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(scalarObsMeasure n₀ n μ φStar) =
      (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace +
        ∫ z, (T z - scalarMLEFromObs n₀ n μ z) ⬝ᵥ
          (H *ᵥ (T z - scalarMLEFromObs n₀ n μ z)) ∂(scalarObsMeasure n₀ n μ φStar) := by
  rcases hT_poly with ⟨C, hC, r, hT_bound⟩
  set ν := scalarObsMeasure n₀ n μ φStar; set A := scalarPrecisionMatrix n₀ n μ
  set M : (X → ℝ) × (Fin k → ℝ) → X → ℝ := scalarMLEFromObs n₀ n μ
  set u : (X → ℝ) × (Fin k → ℝ) → X → ℝ := fun z ↦ M z - φStar
  set d : (X → ℝ) × (Fin k → ℝ) → X → ℝ := fun z ↦ T z - M z
  have hpoly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) ^ r) := ⟨C, hC, r, hT_bound⟩
  have hu_lin : ∀ z x, u z x =
      ((n₀ • A⁻¹) *ᵥ (z.1 - φStar) +
        ∑ i : Fin k, (z.2 i - μ i ⬝ᵥ φStar) •
          ((n i / (μ i ⬝ᵥ μ i)) • (A⁻¹ *ᵥ μ i))) x := fun z x ↦ by
    have h1 := congr_fun (unbiased_linear_sub_eq
      (isUnbiasedLinearScalarEstimator_mle hn₀ (fun i ↦ (hn i).le) μ) φStar z) x
    simpa [u, M, congr_fun (scalarMLEFromObs_eq_linear n₀ n μ z) x] using h1
  have hu_memLp : ∀ x, MemLp (fun z ↦ u z x) 2 ν := fun x ↦
    (memLp_linear_err n₀ n μ φStar (n₀ • A⁻¹)
      (fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • (A⁻¹ *ᵥ μ i)) x).ae_eq
      (Filter.Eventually.of_forall fun z ↦ (hu_lin z x).symm)
  have hT_sub_memLp : ∀ x, MemLp (fun z ↦ T z x - φStar x) 2 ν := fun x ↦ by
    have hT_memLp : MemLp (fun z ↦ T z x) 2 ν := by
      refine (memLp_two_iff_integrable_sq (hT_meas x).aestronglyMeasurable).mpr ?_
      refine ((integrable_exp_absNorm_scalarObsMeasure n₀ n μ φStar (2 * r : ℝ)).const_mul
        ((2 * C) ^ 2)).mono' ((hT_meas x).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      set a := ∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|
      have ha_nn : 0 ≤ a := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hT_le : |T z x| ≤ (2 * C) * Real.exp ((r : ℝ) * a) := by
        calc |T z x| ≤ C * (1 + a ^ r) := hT_bound z x
          _ ≤ C * (2 * Real.exp ((r : ℝ) * a)) :=
              mul_le_mul_of_nonneg_left (one_add_pow_le_two_mul_exp ha_nn r) hC
          _ = (2 * C) * Real.exp ((r : ℝ) * a) := by ring
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      calc |T z x| ^ 2 ≤ ((2 * C) * Real.exp ((r : ℝ) * a)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hT_le 2
        _ = (2 * C) ^ 2 * Real.exp ((2 * r : ℝ) * a) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    exact memLp_sub_fun hT_memLp (memLp_const (φStar x))
  have hd_memLp : ∀ x, MemLp (fun z ↦ d z x) 2 ν := fun x ↦
    (memLp_sub_fun (hT_sub_memLp x) (hu_memLp x)).ae_eq
      (Filter.Eventually.of_forall fun z ↦ by simp [d, u])
  have hS_memLp : ∀ y, MemLp (fun z ↦ scalarObsScore n₀ n μ φStar z y) 2 ν := fun y ↦ by
    refine (memLp_add_fun ((memLp_fst_sub_scalarObsMeasure n₀ n μ φStar y).const_mul n₀)
      (memLp_sum_fun univ fun i _ ↦ (memLp_snd_sub_scalarObsMeasure n₀ n μ φStar i).const_mul
        (n i * μ i y / (μ i ⬝ᵥ μ i)))).ae_eq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [scalarObsScore_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdu_zero : ∀ x₁ x₂, ∫ z, d z x₁ * u z x₂ ∂ν = 0 := fun x₁ x₂ ↦ by
    have hTu : ∫ z, (T z x₁ - φStar x₁) * u z x₂ ∂ν = A⁻¹ x₂ x₁ := by
      have hu_eq : ∀ z, u z x₂ = ∑ y : X, A⁻¹ x₂ y * scalarObsScore n₀ n μ φStar z y := fun z ↦ by
        simpa [u, M, A, mulVec, dotProduct] using congr_fun
          (scalarMLEFromObs_sub_eq_inv_mulVec_score hn₀ (fun i ↦ (hn i).le) μ φStar z) x₂
      have hexp : (fun z ↦ (T z x₁ - φStar x₁) * u z x₂) = fun z ↦
          ∑ y : X, A⁻¹ x₂ y * ((T z x₁ - φStar x₁) * scalarObsScore n₀ n μ φStar z y) :=
        funext fun z ↦ by rw [hu_eq z, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, integral_sum_fun univ (f := fun y z ↦ A⁻¹ x₂ y *
            ((T z x₁ - φStar x₁) * scalarObsScore n₀ n μ φStar z y)) fun y _ ↦
          (integrable_mul_fun (hT_sub_memLp x₁) (hS_memLp y)).const_mul (A⁻¹ x₂ y)]
      have hterm : ∀ y : X,
          ∫ z, A⁻¹ x₂ y * ((T z x₁ - φStar x₁) * scalarObsScore n₀ n μ φStar z y) ∂ν =
            if x₁ = y then A⁻¹ x₂ y else 0 := fun y ↦ by
        rw [integral_const_mul,
          integral_sub_mul_score_eq_kronecker hn₀ hn hμ φStar hT_meas hT_unb hpoly]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ x₁) h]
    have huu : ∫ z, u z x₁ * u z x₂ ∂ν = A⁻¹ x₁ x₂ := by
      simp_rw [hu_lin]
      rw [integral_linear_err_mul_eq_cov hn₀ hn, linearScalarCovMatrix_mle_eq_inv hn₀ hn hμ]
    rw [show (fun z ↦ d z x₁ * u z x₂) = fun z ↦ (T z x₁ - φStar x₁) * u z x₂ - u z x₁ * u z x₂
          from funext fun z ↦ by simp only [d, u, Pi.sub_apply]; ring,
      integral_sub_fun (integrable_mul_fun (hT_sub_memLp x₁) (hu_memLp x₂))
        (integrable_mul_fun (hu_memLp x₁) (hu_memLp x₂)), hTu, huu]
    have hsym := congr_fun (congr_fun (isSymm_inv_scalarPrecisionMatrix n₀ n μ) x₁) x₂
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
  rw [hsplit, integral_add_fun (integrable_add_fun (integrable_add_fun iuu iud) idu) idd,
    integral_add_fun (integrable_add_fun iuu iud) idu, integral_add_fun iuu iud,
    hint_ud, hint_du, add_zero, add_zero,
    integral_scalarMLEFromObs_epr_eq_trace_inv hn₀ hn hμ φStar H]

/-- The sample-size-weighted scalar MLE `scalarMLEFromObs` satisfies all three regularity and
unbiasedness hypotheses of the multivariate Gaussian Cramér–Rao bound: coordinatewise
measurability, exact unbiasedness under `scalarObsMeasure`, and linear (degree-`1` polynomial)
growth. -/
theorem scalarMLEFromObs_isRegularUnbiased [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) :
    (∀ x, Measurable (fun z ↦ scalarMLEFromObs n₀ n μ z x)) ∧
      (∀ φ x, ∫ z, scalarMLEFromObs n₀ n μ z x ∂(scalarObsMeasure n₀ n μ φ) = φ x) ∧
      (∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
        |scalarMLEFromObs n₀ n μ z x| ≤
          C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) ^ r)) := by
  set L₀ : Matrix X X ℝ := n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹
  set w : Fin k → X → ℝ :=
    fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i)
  have hexp : ∀ x z, scalarMLEFromObs n₀ n μ z x =
      (∑ y : X, L₀ x y * z.1 y) + ∑ i : Fin k, w i x * z.2 i := fun x z ↦ by
    have hlin := congr_fun (scalarMLEFromObs_eq_linear n₀ n μ z) x
    simp only [hlin, L₀, w, Pi.add_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨fun x ↦ ?_, fun φ x ↦ integral_scalarMLEFromObs_eq_self hn₀ hn μ φ x, ?_⟩
  · simp_rw [hexp x]; exact (Finset.measurable_sum univ fun y _ ↦
        measurable_const.mul ((measurable_pi_apply y).comp measurable_fst)).add
      (Finset.measurable_sum univ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  · set C : ℝ := (∑ x : X, ∑ y : X, |L₀ x y|) + ∑ x : X, ∑ i : Fin k, |w i x|
    have hL_nn : ∀ x, 0 ≤ ∑ y : X, |L₀ x y| := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hw_nn : ∀ x, 0 ≤ ∑ i : Fin k, |w i x| := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun x _ ↦ hL_nn x)
      (Finset.sum_nonneg fun x _ ↦ hw_nn x)
    have hL_le : ∀ x y, |L₀ x y| ≤ C := fun x y ↦
      (Finset.single_le_sum (f := fun y' ↦ |L₀ x y'|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)).trans
        ((Finset.single_le_sum (f := fun x' ↦ ∑ y' : X, |L₀ x' y'|) (fun x' _ ↦ hL_nn x')
          (mem_univ x)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun x' _ ↦ hw_nn x')))
    have hw_le : ∀ x i, |w i x| ≤ C := fun x i ↦
      (Finset.single_le_sum (f := fun i' ↦ |w i' x|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans
        ((Finset.single_le_sum (f := fun x' ↦ ∑ i' : Fin k, |w i' x'|) (fun x' _ ↦ hw_nn x')
          (mem_univ x)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun x' _ ↦ hL_nn x')))
    refine ⟨C, hC, 1, fun z x ↦ ?_⟩
    calc |scalarMLEFromObs n₀ n μ z x|
        ≤ |∑ y : X, L₀ x y * z.1 y| + |∑ i : Fin k, w i x * z.2 i| := by
            rw [hexp x z]; exact abs_add_le _ _
      _ ≤ (∑ y : X, |L₀ x y * z.1 y|) + ∑ i : Fin k, |w i x * z.2 i| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ y : X, C * |z.1 y|) + ∑ i : Fin k, C * |z.2 i| := add_le_add
            (Finset.sum_le_sum fun y _ ↦ by rw [abs_mul]; gcongr; exact hL_le x y)
            (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul]; gcongr; exact hw_le x i)
      _ = C * (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      _ ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) ^ 1) := by rw [pow_one]; nlinarith

/-- **Theorem 2 (`\label{thm:1}`) & Appendix B eq. (43) (`\label{eq:cxd}`) — Multivariate Gaussian
Cramér–Rao Lower Bound**: For every positive semidefinite matrix $\mathbf{H}$ and every measurable,
unbiased estimator $T$ with polynomial growth (possibly nonlinear),
$$\mathrm{tr}\!\left(\mathbf{H} A(\boldsymbol{\mu})^{-1}\right) \le
\mathbb{E}_{\mathtt{G}}\!\left[(T - \boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H}
(T - \boldsymbol{\phi}^*)\right].$$ -/
theorem theorem2_cramerRao_trace_le [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ} (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0)
    (φStar : X → ℝ) {H : Matrix X X ℝ} (hH : H.PosSemidef)
    {T : (X → ℝ) × (Fin k → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(scalarObsMeasure n₀ n μ φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) ^ r)) :
    (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace ≤
      ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(scalarObsMeasure n₀ n μ φStar) := by
  rw [integral_epr_eq_trace_inv_add_excess hn₀ hn hμ φStar H hT_meas hT_unb hT_poly]
  have hexcess : 0 ≤ ∫ z, (T z - scalarMLEFromObs n₀ n μ z) ⬝ᵥ
      (H *ᵥ (T z - scalarMLEFromObs n₀ n μ z)) ∂(scalarObsMeasure n₀ n μ φStar) :=
    integral_nonneg fun z ↦ by
      simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (T z - scalarMLEFromObs n₀ n μ z)
  linarith

/-- **Theorem 2 (`\label{thm:1}`) — Efficiency and Optimality of the Scalar MLE**: Among all
measurable, unbiased estimators $T$ with polynomial growth (possibly nonlinear), the
sample-size-weighted scalar MLE `scalarMLEFromObs` achieves the minimum $\mathbf{H}$-weighted EPR.
-/
theorem theorem2_cramerRao_scalarMLE_le [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 < n i) {μ : Fin k → X → ℝ}
    (hμ : ∀ i, μ i ⬝ᵥ μ i ≠ 0) (φStar : X → ℝ) {H : Matrix X X ℝ} (hH : H.PosSemidef)
    {T : (X → ℝ) × (Fin k → ℝ) → X → ℝ}
    (hT_meas : ∀ x, Measurable (fun z ↦ T z x))
    (hT_unb : ∀ φ x, ∫ z, T z x ∂(scalarObsMeasure n₀ n μ φ) = φ x)
    (hT_poly : ∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
      |T z x| ≤ C * (1 + (∑ y : X, |z.1 y| + ∑ i : Fin k, |z.2 i|) ^ r)) :
    ∫ z, (scalarMLEFromObs n₀ n μ z - φStar) ⬝ᵥ
        (H *ᵥ (scalarMLEFromObs n₀ n μ z - φStar))
      ∂(scalarObsMeasure n₀ n μ φStar) ≤
      ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(scalarObsMeasure n₀ n μ φStar) := by
  rw [integral_scalarMLEFromObs_epr_eq_trace_inv hn₀ hn hμ φStar H]
  exact theorem2_cramerRao_trace_le hn₀ hn hμ φStar hH hT_meas hT_unb hT_poly

/-- Concrete non-vacuity witness for Theorem 2 (`\label{thm:1}`) on $\mathcal{X} = \mathrm{Fin}\, 2$
and $k = 1$ helper node with $n_0 = 1$, $n_1 = 2$, $\boldsymbol{\mu}_1 = (1, 1)$,
$\boldsymbol{\phi}^* = (1, 0)$, and $\mathbf{H} = \mathbf{I}_2$, jointly instantiating the
standing hypotheses, linear unbiasedness, MLE regularity (`scalarMLEFromObs_isRegularUnbiased`),
strict positivity of $\mathrm{tr}(\mathbf{H} A(\boldsymbol{\mu})^{-1}) = 4/3 > 0$, and the
Theorem 2 Cramér–Rao optimality inequality (`theorem2_cramerRao_scalarMLE_le`). -/
theorem exists_theorem2_witness :
    ∃ (n₀ : ℝ) (n : Fin 1 → ℝ) (μ : Fin 1 → Fin 2 → ℝ) (φStar : Fin 2 → ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (L₀ : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 1 → Fin 2 → ℝ)
      (T : (Fin 2 → ℝ) × (Fin 1 → ℝ) → Fin 2 → ℝ),
      0 < n₀ ∧ (∀ i, 0 < n i) ∧ (∀ i, μ i ⬝ᵥ μ i ≠ 0) ∧ H.PosSemidef ∧
      0 < (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace ∧
      IsUnbiasedLinearScalarEstimator μ L₀ w ∧
      (∀ x, Measurable (fun z ↦ T z x)) ∧
      (∀ φ x, ∫ z, T z x ∂(scalarObsMeasure n₀ n μ φ) = φ x) ∧
      (∃ C ≥ 0, ∃ r : ℕ, ∀ z x,
        |T z x| ≤ C * (1 + (∑ y : Fin 2, |z.1 y| + ∑ i : Fin 1, |z.2 i|) ^ r)) ∧
      ∫ z, (scalarMLEFromObs n₀ n μ z - φStar) ⬝ᵥ
          (H *ᵥ (scalarMLEFromObs n₀ n μ z - φStar))
        ∂(scalarObsMeasure n₀ n μ φStar) ≤
        ∫ z, (T z - φStar) ⬝ᵥ (H *ᵥ (T z - φStar)) ∂(scalarObsMeasure n₀ n μ φStar) := by
  let n₀ : ℝ := 1; let n : Fin 1 → ℝ := ![2]; let μ : Fin 1 → Fin 2 → ℝ := ![fun _ ↦ 1]
  let φStar : Fin 2 → ℝ := ![1, 0]; let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![2 / 3, -(1 / 3)], ![-(1 / 3), 2 / 3]]
  have hH : H.PosSemidef := Matrix.PosSemidef.one; have hn₀ : 0 < n₀ := by norm_num [n₀]
  have hn : ∀ i : Fin 1, 0 < n i := fun i ↦ by fin_cases i; norm_num [n]
  have hμ : ∀ i : Fin 1, μ i ⬝ᵥ μ i ≠ 0 := fun i ↦ by fin_cases i; simp [dotProduct, μ]
  have hA : scalarPrecisionMatrix n₀ n μ = ![![2, 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [scalarPrecisionMatrix_def, rankOneProj_def, outerProd_apply, dotProduct, n₀, n, μ] <;>
      norm_num
  have hAinv : (scalarPrecisionMatrix n₀ n μ)⁻¹ = B := by
    have hmul : scalarPrecisionMatrix n₀ n μ * B = 1 := by
      refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, hA]
      fin_cases i <;> fin_cases j <;> simp [B, Fin.sum_univ_two] <;> norm_num
    rw [← Matrix.mul_one (scalarPrecisionMatrix n₀ n μ)⁻¹, ← hmul, ← Matrix.mul_assoc,
      inv_mul_scalarPrecisionMatrix hn₀ (fun i ↦ (hn i).le) μ, Matrix.one_mul]
  have htr : 0 < (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace := by
    rw [hAinv, show H = 1 from rfl, Matrix.one_mul]; simp [B, Matrix.trace, Matrix.diag]
  rcases scalarMLEFromObs_isRegularUnbiased hn₀ (fun i ↦ (hn i).le) μ with
    ⟨hT_meas, hT_unb, hT_poly⟩
  exact ⟨n₀, n, μ, φStar, H, n₀ • (scalarPrecisionMatrix n₀ n μ)⁻¹,
    fun i ↦ (n i / (μ i ⬝ᵥ μ i)) • ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ μ i),
    scalarMLEFromObs n₀ n μ, hn₀, hn, hμ, hH, htr,
    isUnbiasedLinearScalarEstimator_mle hn₀ (fun i ↦ (hn i).le) μ,
    hT_meas, hT_unb, hT_poly,
    theorem2_cramerRao_scalarMLE_le hn₀ hn hμ φStar hH hT_meas hT_unb hT_poly⟩

end CramerRao

/-! ### Part 5: Counterexample for literal eq. (16) (`\label{eq:tre}`) -/

section LiteralMLECounterexample

/-- **Counterexample for literal eq. (16) (`\label{eq:tre}`)**:
On $|\mathcal{X}| = 1$, $k = 1$, $n_0 = 1$, $n_1 = 2$, $\boldsymbol{\mu}_1 = (1)$,
$\boldsymbol{\phi}^* = (1)$, and $\mathbf{H} = (1)$, the literal unweighted expression
`scalarMLELiteral` (omitting $n_i$ in the second sum of eq. (16)) evaluates to $2/3 \ne 1$ on
noiseless observations and has Gaussian MSE $5/18 \ne 1/3 =
\mathrm{tr}(\mathbf{H} A(\boldsymbol{\mu})^{-1})$, whereas the sample-size-weighted `scalarMLE`
recovers $\boldsymbol{\phi}^*$ exactly and achieves MSE $1/3$. -/
theorem scalarMLELiteral_biased_and_mse_ne_trace_counterexample :
    let n₀ : ℝ := 1; let n : Fin 1 → ℝ := fun _ ↦ 2
    let μ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let φStar : Fin 1 → ℝ := fun _ ↦ 1; let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    scalarMLE n₀ n μ φStar (fun _ ↦ φStar) = φStar ∧
      scalarMLELiteral n₀ n μ φStar (fun _ ↦ φStar) ≠ φStar ∧
      (∫ z, ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
          (n₀ • z.1 + ∑ i : Fin 1, (z.2 i / (μ i ⬝ᵥ μ i)) • μ i) - φStar) ⬝ᵥ
          (H *ᵥ ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
            (n₀ • z.1 + ∑ i : Fin 1, (z.2 i / (μ i ⬝ᵥ μ i)) • μ i) - φStar))
        ∂(scalarObsMeasure n₀ n μ φStar)) ≠
        (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace := by
  intro n₀ n μ φStar H
  have hn₀ : 0 < n₀ := by norm_num [n₀]
  have hn : ∀ i : Fin 1, 0 < n i := fun _ ↦ by norm_num [n]
  have hA : scalarPrecisionMatrix n₀ n μ = Matrix.of (fun (_ _ : Fin 1) ↦ (3 : ℝ)) := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    simp [scalarPrecisionMatrix_def, outerProd_apply, dotProduct, n₀, n, μ]; norm_num
  have hAinv : (scalarPrecisionMatrix n₀ n μ)⁻¹ = Matrix.of (fun (_ _ : Fin 1) ↦ (3 : ℝ)⁻¹) := by
    have hmul : scalarPrecisionMatrix n₀ n μ * Matrix.of (fun (_ _ : Fin 1) ↦ (3 : ℝ)⁻¹) = 1 := by
      rw [hA]; refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [← Matrix.mul_one (scalarPrecisionMatrix n₀ n μ)⁻¹, ← hmul, ← Matrix.mul_assoc,
      inv_mul_scalarPrecisionMatrix hn₀ (fun i ↦ (hn i).le) μ, Matrix.one_mul]
  refine ⟨scalarMLE_const_self hn₀ (fun i ↦ (hn i).le) μ φStar, ?_, ?_⟩
  · intro hEq; have h0 := congr_fun hEq 0; rw [scalarMLELiteral_def, hAinv] at h0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, rankOneProj_mulVec, n₀, μ, φStar] at h0; norm_num at h0
  · set ν := scalarObsMeasure n₀ n μ φStar
    have htr : (H * (scalarPrecisionMatrix n₀ n μ)⁻¹).trace = (3 : ℝ)⁻¹ := by
      rw [hAinv]; simp [H, Matrix.trace, Matrix.diag_apply]
    have hexpr : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ),
        ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
            (n₀ • z.1 + ∑ i : Fin 1, (z.2 i / (μ i ⬝ᵥ μ i)) • μ i) - φStar) ⬝ᵥ
          (H *ᵥ ((scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
            (n₀ • z.1 + ∑ i : Fin 1, (z.2 i / (μ i ⬝ᵥ μ i)) • μ i) - φStar)) =
        ((((((9 : ℝ)⁻¹ * ((z.1 0 - 1) * (z.1 0 - 1)) + (9 : ℝ)⁻¹ * ((z.2 0 - 1) * (z.2 0 - 1))) +
          (2 / 9 : ℝ) * ((z.1 0 - 1) * (z.2 0 - 1))) + (-(2 / 9) : ℝ) * (z.1 0 - 1)) +
          (-(2 / 9) : ℝ) * (z.2 0 - 1)) + (9 : ℝ)⁻¹) := fun z ↦ by
      rw [hAinv, show H = (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl, one_mulVec]
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, n₀, μ, φStar]; ring
    simp_rw [hexpr]; have hμ0 : μ 0 ⬝ᵥ φStar = 1 := by simp [dotProduct, μ, φStar]
    have h1' : MemLp (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0 - 1) 2 ν := by
      simpa [φStar] using memLp_fst_sub_scalarObsMeasure n₀ n μ φStar (0 : Fin 1)
    have h2' : MemLp (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0 - 1) 2 ν := by
      simpa [hμ0] using memLp_snd_sub_scalarObsMeasure n₀ n μ φStar (0 : Fin 1)
    have hi1 := (integrable_mul_fun h1' h1').const_mul (9 : ℝ)⁻¹
    have hi2 := (integrable_mul_fun h2' h2').const_mul (9 : ℝ)⁻¹
    have hi3 := (integrable_mul_fun h1' h2').const_mul (2 / 9 : ℝ)
    have hi4 := (h1'.integrable one_le_two).const_mul (-(2 / 9) : ℝ)
    have hi5 := (h2'.integrable one_le_two).const_mul (-(2 / 9) : ℝ)
    have hi12 := integrable_add_fun hi1 hi2; have hi13 := integrable_add_fun hi12 hi3
    have hi14 := integrable_add_fun hi13 hi4
    rw [integral_add_fun (integrable_add_fun hi14 hi5) (integrable_const _),
      integral_add_fun hi14 hi5, integral_add_fun hi13 hi4, integral_add_fun hi12 hi3,
      integral_add_fun hi1 hi2]
    simp_rw [integral_const_mul]
    have hI1 := integral_fst_sub_mul_fst_sub_scalarObsMeasure hn₀ n μ φStar 0 0
    have hI2 := integral_snd_sub_mul_snd_sub_scalarObsMeasure n₀ hn μ φStar 0 0
    have hI3 := integral_fst_sub_mul_snd_sub_scalarObsMeasure n₀ n μ φStar 0 0
    have hI4 := integral_fst_sub_scalarObsMeasure n₀ n μ φStar 0
    have hI5 := integral_snd_sub_scalarObsMeasure n₀ n μ φStar 0
    simp only [φStar, n₀, dotProduct, μ, n, Fin.sum_univ_one, mul_one, ↓reduceIte, inv_one]
      at hI1 hI2 hI3 hI4 hI5
    rw [hI1, hI2, hI3, hI4, hI5, integral_const, probReal_univ, one_smul, htr]; norm_num

end LiteralMLECounterexample

end Papers.arxiv_2205_06515

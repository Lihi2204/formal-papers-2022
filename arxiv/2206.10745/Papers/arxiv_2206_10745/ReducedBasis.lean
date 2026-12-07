module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Peng Chen,
Umberto Villa, and Omar Ghattas, "Derivative-Informed Neural Operator: An Efficient Framework
for High-Dimensional Parametric Derivative Learning", arXiv:2206.10745 (v4),
https://arxiv.org/abs/2206.10745. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2206_10745.InverseMetrics

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Topology.Instances.Matrix

/-!
# Reduced-Basis Neural Operators, Parametric Truncated SVD Bounds, and Active Subspaces

Formalization of Gaussian Bochner $H^1_\nu$ membership, parametric-Jacobian truncated SVD error
bounds and subsampling expectations, projected automatic differentiation, reduced-basis neural
operator calculus and nullspace orthogonality, dimension-independent derivative training, and
derivative-informed input/output subspace matrices for Thomas O'Leary-Roseberry, Peng Chen,
Umberto Villa, and Omar Ghattas, *Derivative-Informed Neural Operator: An Efficient Framework for
High-Dimensional Parametric Derivative Learning* (`arXiv:2206.10745v4`).

## Main declarations

* **Gaussian $H^1_\nu$ criterion**: `integrable_norm_sq_of_isGaussian`,
  `MemBochnerH1.of_isGaussian_contDiff_bounded_jacobian`.
* **Parametric-Jacobian truncated SVD bounds, AD projection, and Gaussian counterexample**:
  `paramJacobian_frobenius_norm_sq_sub_eq`, `paramJacobian_frobenius_norm_sq_sub_le`,
  `paramJacobian_frobenius_norm_sub_le`, `paramJacobian_frobenius_norm_sq_sub_eq_of_tail_zero`,
  `projectedOutput`, `paramJacobian_projectedOutput`, `paramJacobian_projectedOutput_mul_right`,
  `paramJacobian_projectedOutput_subsampleCols`, `prop1CounterexampleMapQ`,
  `prop1CounterexampleMapF`, `exists_memBochnerH1_stdGaussian_unscaled_prop1_false`.
* **Parametric-Jacobian submatrix SVD expectations**:
  `integral_subsampledSigma_paramJacobian_indep`, `integral_subsampledSigma_paramJacobian_shared`.
* **Reduced-basis neural operator calculus and orthogonality**: `reducedInput`, `reducedBasisOp`,
  `differentiableAt_reducedBasisOp_iff`, `paramJacobian_reducedBasisOp`,
  `compressed_paramJacobian_reducedBasisOp`, `mulVec_paramJacobian_reducedBasisOp_eq_zero`,
  `transpose_mulVec_paramJacobian_reducedBasisOp_eq_zero`,
  `paramJacobian_reducedBasisOp_mul_eq_zero`, `transpose_mul_paramJacobian_reducedBasisOp_eq_zero`,
  `reducedBasisOp_jacobian_orthogonality`, `paramJacobian_reducedBasisOp_mul_compl_eq_zero`,
  `compl_mul_paramJacobian_reducedBasisOp_eq_zero`, `contDiff_reducedBasisOp`,
  `frobenius_norm_paramJacobian_reducedBasisOp`, `MemBochnerH1.reducedBasisOp`,
  `MemBochnerH1.reducedBasisOp_of_isGaussian_contDiff_bounded_jacobian`.
* **Dimension-independent reduced-basis derivative training**: `reducedBasisJacobianResidual`,
  `frobenius_norm_sq_paramJacobian_sub_reducedBasisOp`, `isMinOn_reducedBasis_jacobian_iff`,
  `forall_le_reducedBasis_jacobian_iff`, `isLocalMin_reducedBasis_jacobian_iff`,
  `fderiv_reducedBasis_jacobian_eq`, `gradient_reducedBasis_jacobian_eq`, `reducedTarget`,
  `reducedSpaceTrainingLoss`, `pointwise_h1_loss_reducedBasisOp_eq`,
  `isMinOn_reducedSpace_dinoEmpiricalRisk_iff`,
  `fullH1TrainingLoss_reducedBasisOp_eq_dipnetFullH1TrainingLoss_add`,
  `isMinOn_dipnetFullH1TrainingLoss_iff`,
  `fullH1TrainingLoss_reducedBasisOp_eq_reducedSpaceTrainingLoss_add`,
  `isMinOn_reducedSpaceTrainingLoss_iff`.
* **Active subspace and output basis matrices**: `activeSubspaceMatrix`, `outputSubspaceMatrix`,
  `isSymm_activeSubspaceMatrix`, `posSemidef_activeSubspaceMatrix`,
  `isSymm_outputSubspaceMatrix`, `posSemidef_outputSubspaceMatrix`,
  `trace_activeSubspaceMatrix_eq_bochnerH1Seminorm_sq`,
  `trace_outputSubspaceMatrix_eq_bochnerH1Seminorm_sq`,
  `mulVec_activeSubspaceMatrix_eq_zero_iff`, `mulVec_outputSubspaceMatrix_eq_zero_iff`.

## Source correspondence

Source: `jcp_dino_rev2.tex` (`arXiv:2206.10745v4`).

* Section 2 & Section 3.1 (`\label{eq:matern_covariance}`): `integrable_norm_sq_of_isGaussian`,
  `MemBochnerH1.of_isGaussian_contDiff_bounded_jacobian`.
* Section 2.2 Proposition 1 (`\label{prop:decompose_h1_seminorm}`) & Appendix B Figure 1
  (`\label{derivative_schematic}`, lines 742–772): `paramJacobian_frobenius_norm_sq_sub_eq`,
  `paramJacobian_frobenius_norm_sq_sub_le`, `paramJacobian_frobenius_norm_sub_le`,
  `paramJacobian_frobenius_norm_sq_sub_eq_of_tail_zero`, `projectedOutput`,
  `paramJacobian_projectedOutput`, `paramJacobian_projectedOutput_mul_right`,
  `paramJacobian_projectedOutput_subsampleCols`,
  `exists_memBochnerH1_stdGaussian_unscaled_prop1_false`.
* Section 2.2 Proposition 2 (`\label{prop:submatrix_svd_convergence}`, Eqs. 8–9
  `\label{eq:dependent_samples}`): `integral_subsampledSigma_paramJacobian_indep`,
  `integral_subsampledSigma_paramJacobian_shared`.
* Section 2.3 Eq. (10) (`\label{ridge_function}`), Eq. (11), & Proposition 3
  (`\label{prop:jacobian_ridge_orthogonality}`): `reducedInput`, `reducedBasisOp`,
  `differentiableAt_reducedBasisOp_iff`, `paramJacobian_reducedBasisOp`,
  `compressed_paramJacobian_reducedBasisOp`, `reducedBasisOp_jacobian_orthogonality`,
  `paramJacobian_reducedBasisOp_mul_compl_eq_zero`,
  `compl_mul_paramJacobian_reducedBasisOp_eq_zero`.
* Section 2.3 Theorem 1 (`\label{theorem:dim_independent_dino}`), Section 3.2 Eq. (17b)
  (`\label{eq:opt_formulations}`), & Appendix B Figure 2 (`\label{rb_dino_schematic}`):
  `frobenius_norm_sq_paramJacobian_sub_reducedBasisOp`, `isMinOn_reducedBasis_jacobian_iff`,
  `forall_le_reducedBasis_jacobian_iff`, `isLocalMin_reducedBasis_jacobian_iff`,
  `fderiv_reducedBasis_jacobian_eq`, `gradient_reducedBasis_jacobian_eq`, `reducedTarget`,
  `reducedSpaceTrainingLoss`, `pointwise_h1_loss_reducedBasisOp_eq`,
  `isMinOn_reducedSpace_dinoEmpiricalRisk_iff`, `isMinOn_dipnetFullH1TrainingLoss_iff`,
  `isMinOn_reducedSpaceTrainingLoss_iff`.
* Section 2.3 Eqs. (13)–(14) (`\label{eq:active_subspace}`, `\label{eq:derivative_output_basis}`):
  `activeSubspaceMatrix`, `outputSubspaceMatrix`, `isSymm_activeSubspaceMatrix`,
  `posSemidef_activeSubspaceMatrix`, `isSymm_outputSubspaceMatrix`,
  `posSemidef_outputSubspaceMatrix`, `trace_activeSubspaceMatrix_eq_bochnerH1Seminorm_sq`,
  `trace_outputSubspaceMatrix_eq_bochnerH1Seminorm_sq`,
  `mulVec_activeSubspaceMatrix_eq_zero_iff`, `mulVec_outputSubspaceMatrix_eq_zero_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10745

open Matrix MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Gaussian Second Moments and `MemBochnerH1` Criterion -/

section GaussianBochnerH1

/-- Every Gaussian measure `ν` on `EuclideanSpace ℝ (Fin d_M)` has integrable squared norm. -/
theorem integrable_norm_sq_of_isGaussian {d_M : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsGaussian ν] :
    Integrable (fun m ↦ ‖m‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
    (IsGaussian.memLp_id ν 2 (by norm_num))

/-- Any $C^1$ map `q` with uniformly bounded Frobenius Jacobian belongs to `MemBochnerH1 ν q` for
every Gaussian measure `ν` on `EuclideanSpace ℝ (Fin d_M)`. -/
theorem MemBochnerH1.of_isGaussian_contDiff_bounded_jacobian {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsGaussian ν]
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ContDiff ℝ 1 q) (hJ : ∃ C ≥ 0, ∀ m, ‖paramJacobian q m‖ ≤ C) :
    MemBochnerH1 ν q :=
  MemBochnerH1.of_contDiff_bounded_jacobian (integrable_norm_sq_of_isGaussian ν) hq hJ

end GaussianBochnerH1

/-! ### 2. Parametric-Jacobian Truncated SVD Bounds, AD Projection, and Smooth Counterexample -/

section ParamJacobianTruncatedSVD

variable {d_M d_Q r : ℕ} {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
  (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) {m : EuclideanSpace ℝ (Fin d_M)}
  {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
  {V_r : Matrix (Fin d_M) (Fin r) ℝ}

/-- Exact four-term Frobenius error identity for `paramJacobian q m - paramJacobian f m` along a
rank-`r` truncated SVD `(U_r, S_r, V_r)` of `paramJacobian q m`. -/
theorem paramJacobian_frobenius_norm_sq_sub_eq
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r) :
    ‖paramJacobian q m - paramJacobian f m‖ ^ 2 =
      ‖S_r - U_rᵀ * paramJacobian f m * V_r‖ ^ 2 +
        ‖(paramJacobian q m - U_r * S_r * V_rᵀ) -
          (1 - U_r * U_rᵀ) * paramJacobian f m * (1 - V_r * V_rᵀ)‖ ^ 2 +
        ‖(1 - U_r * U_rᵀ) * paramJacobian f m * V_r‖ ^ 2 +
        ‖U_rᵀ * paramJacobian f m * (1 - V_r * V_rᵀ)‖ ^ 2 :=
  hSVD.frobenius_norm_sq_sub_eq (paramJacobian f m)

/-- Sharp squared Frobenius error bound for `paramJacobian q m - paramJacobian f m` along a
rank-`r` truncated SVD of `paramJacobian q m`, with factor `2` on the tail and complementary
terms. -/
theorem paramJacobian_frobenius_norm_sq_sub_le
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r) :
    ‖paramJacobian q m - paramJacobian f m‖ ^ 2 ≤
      ‖S_r - U_rᵀ * paramJacobian f m * V_r‖ ^ 2 +
        2 * (∑ i ∈ Finset.Ico r (min d_Q d_M), (paramJacobian q m).singularValue i ^ 2) +
        2 * ‖(1 - U_r * U_rᵀ) * paramJacobian f m * (1 - V_r * V_rᵀ)‖ ^ 2 +
        ‖(1 - U_r * U_rᵀ) * paramJacobian f m * V_r‖ ^ 2 +
        ‖U_rᵀ * paramJacobian f m * (1 - V_r * V_rᵀ)‖ ^ 2 :=
  hSVD.frobenius_norm_sq_sub_le (paramJacobian f m)

/-- Unsquared Frobenius triangle bound for `‖paramJacobian q m - paramJacobian f m‖_F` along a
rank-`r` truncated SVD of `paramJacobian q m`. -/
theorem paramJacobian_frobenius_norm_sub_le
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r) :
    ‖paramJacobian q m - paramJacobian f m‖ ≤
      ‖S_r - U_rᵀ * paramJacobian f m * V_r‖ +
        √(∑ i ∈ Finset.Ico r (min d_Q d_M), (paramJacobian q m).singularValue i ^ 2) +
        ‖(1 - U_r * U_rᵀ) * paramJacobian f m * (1 - V_r * V_rᵀ)‖ +
        ‖(1 - U_r * U_rᵀ) * paramJacobian f m * V_r‖ +
        ‖U_rᵀ * paramJacobian f m * (1 - V_r * V_rᵀ)‖ :=
  hSVD.frobenius_norm_sub_le (paramJacobian f m)

/-- Exact reduced-SVD squared Frobenius error identity for `paramJacobian q m - paramJacobian f m`
when all trailing singular values `σ_i(∇q(m))` for `r ≤ i < min d_Q d_M` vanish. -/
theorem paramJacobian_frobenius_norm_sq_sub_eq_of_tail_zero
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), (paramJacobian q m).singularValue i = 0) :
    ‖paramJacobian q m - paramJacobian f m‖ ^ 2 =
      ‖S_r - U_rᵀ * paramJacobian f m * V_r‖ ^ 2 +
        (∑ i ∈ Finset.Ico r (min d_Q d_M), (paramJacobian q m).singularValue i ^ 2) +
        ‖(1 - U_r * U_rᵀ) * paramJacobian f m * (1 - V_r * V_rᵀ)‖ ^ 2 +
        ‖(1 - U_r * U_rᵀ) * paramJacobian f m * V_r‖ ^ 2 +
        ‖U_rᵀ * paramJacobian f m * (1 - V_r * V_rᵀ)‖ ^ 2 :=
  hSVD.frobenius_norm_sq_sub_eq_of_tail_zero htail (paramJacobian f m)

omit q f m U_r S_r V_r in
/-- Left-projected output $m \mapsto U_k^T f(m) \in \mathbb{R}^k$ for automatic-differentiation
Jacobian extraction. -/
def projectedOutput {k : ℕ} (U_k : Matrix (Fin d_Q) (Fin k) ℝ)
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (U_kᵀ.mulVec (f m).ofLp)

omit q f m U_r S_r V_r in
theorem projectedOutput_def {k : ℕ} (U_k : Matrix (Fin d_Q) (Fin k) ℝ)
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    projectedOutput U_k f m = WithLp.toLp 2 (U_kᵀ.mulVec (f m).ofLp) := by rfl

omit q f m U_r S_r V_r in
@[simp, grind =]
theorem ofLp_projectedOutput {k : ℕ} (U_k : Matrix (Fin d_Q) (Fin k) ℝ)
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    (projectedOutput U_k f m).ofLp = U_kᵀ.mulVec (f m).ofLp := by rfl

omit q f U_r S_r V_r in
/-- Differentiating `projectedOutput U_k f` at `m` when `f` is differentiable at `m` yields
`U_kᵀ * paramJacobian f m`. -/
theorem paramJacobian_projectedOutput {k : ℕ} (U_k : Matrix (Fin d_Q) (Fin k) ℝ)
    {f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hf : DifferentiableAt ℝ f m) :
    paramJacobian (projectedOutput U_k f) m = U_kᵀ * paramJacobian f m := by
  let L := (Matrix.toEuclideanLin U_kᵀ).toContinuousLinearMap
  have hcomp : projectedOutput U_k f = L ∘ f := rfl
  rw [hcomp, paramJacobian_comp L.differentiableAt hf]
  exact congrArg (· * paramJacobian f m) (paramJacobian_toEuclideanLin U_kᵀ (f m))

omit q f U_r S_r V_r in
/-- Right-multiplying `paramJacobian (projectedOutput U_k f) m` by `V_k` extracts
`U_kᵀ * paramJacobian f m * V_k`. -/
theorem paramJacobian_projectedOutput_mul_right {k l : ℕ} (U_k : Matrix (Fin d_Q) (Fin k) ℝ)
    (V_k : Matrix (Fin d_M) (Fin l) ℝ)
    {f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hf : DifferentiableAt ℝ f m) :
    paramJacobian (projectedOutput U_k f) m * V_k = U_kᵀ * paramJacobian f m * V_k := by
  rw [paramJacobian_projectedOutput U_k hf]

omit q f S_r in
/-- Specialization of projected automatic-differentiation Jacobian extraction to subsampled columns
`subsampleCols U_r S` and `subsampleCols V_r T`. -/
theorem paramJacobian_projectedOutput_subsampleCols {k : ℕ} (U_r : Matrix (Fin d_Q) (Fin r) ℝ)
    (V_r : Matrix (Fin d_M) (Fin r) ℝ) (S T : {S : Finset (Fin r) // S.card = k})
    {f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hf : DifferentiableAt ℝ f m) :
    paramJacobian (projectedOutput (subsampleCols U_r S) f) m * subsampleCols V_r T =
      (subsampleCols U_r S)ᵀ * paramJacobian f m * subsampleCols V_r T :=
  paramJacobian_projectedOutput_mul_right (subsampleCols U_r S) (subsampleCols V_r T) hf

omit d_M d_Q r q f m U_r S_r V_r in
/-- Linear target map `m ↦ diag(2, 1) m` on `EuclideanSpace ℝ (Fin 2)`. -/
def prop1CounterexampleMapQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ⇑(Matrix.toEuclideanLin truncatedSvdCounterexampleJ)

omit d_M d_Q r q f m U_r S_r V_r in
theorem prop1CounterexampleMapQ_def :
    prop1CounterexampleMapQ = ⇑(Matrix.toEuclideanLin truncatedSvdCounterexampleJ) := by rfl

omit d_M d_Q r q f m U_r S_r V_r in
/-- Linear surrogate map `m ↦ diag(2, -1) m` on `EuclideanSpace ℝ (Fin 2)`. -/
def prop1CounterexampleMapF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ⇑(Matrix.toEuclideanLin truncatedSvdCounterexampleJf)

omit d_M d_Q r q f m U_r S_r V_r in
theorem prop1CounterexampleMapF_def :
    prop1CounterexampleMapF = ⇑(Matrix.toEuclideanLin truncatedSvdCounterexampleJf) := by rfl

omit d_M d_Q r q f m U_r S_r V_r in
@[simp, grind =]
theorem paramJacobian_prop1CounterexampleMapQ (m : EuclideanSpace ℝ (Fin 2)) :
    paramJacobian prop1CounterexampleMapQ m = truncatedSvdCounterexampleJ := by
  rw [prop1CounterexampleMapQ_def, paramJacobian_toEuclideanLin]

omit d_M d_Q r q f m U_r S_r V_r in
@[simp, grind =]
theorem paramJacobian_prop1CounterexampleMapF (m : EuclideanSpace ℝ (Fin 2)) :
    paramJacobian prop1CounterexampleMapF m = truncatedSvdCounterexampleJf := by
  rw [prop1CounterexampleMapF_def, paramJacobian_toEuclideanLin]

omit d_M d_Q r q f m U_r S_r V_r in
/-- Smooth Gaussian `MemBochnerH1` counterexample on `stdGaussian (EuclideanSpace ℝ (Fin 2))`:
at every `m`, the unscaled squared Frobenius inequality fails (`4 > 2`) while the factor-of-`2`
bound holds with equality (`4 = 4`). -/
theorem exists_memBochnerH1_stdGaussian_unscaled_prop1_false :
    let ν := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let q := prop1CounterexampleMapQ
    let f := prop1CounterexampleMapF
    let U_1 := truncatedSvdCounterexampleVec
    let S_1 := truncatedSvdCounterexampleSigma
    let V_1 := truncatedSvdCounterexampleVec
    IsProbabilityMeasure ν ∧ ContDiff ℝ ⊤ q ∧ ContDiff ℝ ⊤ f ∧
      MemBochnerH1 ν q ∧ MemBochnerH1 ν f ∧
      ∀ m : EuclideanSpace ℝ (Fin 2),
        IsTruncatedSVD (paramJacobian q m) U_1 S_1 V_1 ∧
        ‖paramJacobian q m - paramJacobian f m‖ ^ 2 = 4 ∧
        ‖S_1 - U_1ᵀ * paramJacobian f m * V_1‖ ^ 2 +
            (∑ i ∈ Finset.Ico 1 (min 2 2), (paramJacobian q m).singularValue i ^ 2) +
            ‖(1 - U_1 * U_1ᵀ) * paramJacobian f m * (1 - V_1 * V_1ᵀ)‖ ^ 2 +
            ‖(1 - U_1 * U_1ᵀ) * paramJacobian f m * V_1‖ ^ 2 +
            ‖U_1ᵀ * paramJacobian f m * (1 - V_1 * V_1ᵀ)‖ ^ 2 = 2 ∧
        ¬ (‖paramJacobian q m - paramJacobian f m‖ ^ 2 ≤
            ‖S_1 - U_1ᵀ * paramJacobian f m * V_1‖ ^ 2 +
              (∑ i ∈ Finset.Ico 1 (min 2 2), (paramJacobian q m).singularValue i ^ 2) +
              ‖(1 - U_1 * U_1ᵀ) * paramJacobian f m * (1 - V_1 * V_1ᵀ)‖ ^ 2 +
              ‖(1 - U_1 * U_1ᵀ) * paramJacobian f m * V_1‖ ^ 2 +
              ‖U_1ᵀ * paramJacobian f m * (1 - V_1 * V_1ᵀ)‖ ^ 2) ∧
        ‖paramJacobian q m - paramJacobian f m‖ ^ 2 =
          ‖S_1 - U_1ᵀ * paramJacobian f m * V_1‖ ^ 2 +
            2 * (∑ i ∈ Finset.Ico 1 (min 2 2), (paramJacobian q m).singularValue i ^ 2) +
            2 * ‖(1 - U_1 * U_1ᵀ) * paramJacobian f m * (1 - V_1 * V_1ᵀ)‖ ^ 2 +
            ‖(1 - U_1 * U_1ᵀ) * paramJacobian f m * V_1‖ ^ 2 +
            ‖U_1ᵀ * paramJacobian f m * (1 - V_1 * V_1ᵀ)‖ ^ 2 := by
  dsimp only
  have hcq : ContDiff ℝ ⊤ prop1CounterexampleMapQ :=
    prop1CounterexampleMapQ_def ▸
      (Matrix.toEuclideanLin truncatedSvdCounterexampleJ).toContinuousLinearMap.contDiff
  have hcf : ContDiff ℝ ⊤ prop1CounterexampleMapF :=
    prop1CounterexampleMapF_def ▸
      (Matrix.toEuclideanLin truncatedSvdCounterexampleJf).toContinuousLinearMap.contDiff
  have hhq : MemBochnerH1 (stdGaussian (EuclideanSpace ℝ (Fin 2))) prop1CounterexampleMapQ :=
    MemBochnerH1.of_isGaussian_contDiff_bounded_jacobian _ (hcq.of_le le_top)
      ⟨‖truncatedSvdCounterexampleJ‖, norm_nonneg _, fun m ↦ by simp⟩
  have hhf : MemBochnerH1 (stdGaussian (EuclideanSpace ℝ (Fin 2))) prop1CounterexampleMapF :=
    MemBochnerH1.of_isGaussian_contDiff_bounded_jacobian _ (hcf.of_le le_top)
      ⟨‖truncatedSvdCounterexampleJf‖, norm_nonneg _, fun m ↦ by simp⟩
  have ht1 : ‖truncatedSvdCounterexampleSigma -
      truncatedSvdCounterexampleVecᵀ * truncatedSvdCounterexampleJf *
        truncatedSvdCounterexampleVec‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp [Matrix.mul_apply, Matrix.diagonal]
  have ht2 : (∑ i ∈ Finset.Ico 1 (min 2 2),
      truncatedSvdCounterexampleJ.singularValue i ^ 2) = 1 := by
    have hIco : Finset.Ico 1 (min 2 2) = {1} := by decide
    rw [hIco, Finset.sum_singleton, singularValue_truncatedSvdCounterexampleJ_one]; norm_num
  have ht3 : ‖(1 - truncatedSvdCounterexampleVec * truncatedSvdCounterexampleVecᵀ) *
      truncatedSvdCounterexampleJf *
      (1 - truncatedSvdCounterexampleVec * truncatedSvdCounterexampleVecᵀ)‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  have ht4 : ‖(1 - truncatedSvdCounterexampleVec * truncatedSvdCounterexampleVecᵀ) *
      truncatedSvdCounterexampleJf * truncatedSvdCounterexampleVec‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp [Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  have ht5 : ‖truncatedSvdCounterexampleVecᵀ * truncatedSvdCounterexampleJf *
      (1 - truncatedSvdCounterexampleVec * truncatedSvdCounterexampleVecᵀ)‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  refine ⟨inferInstance, hcq, hcf, hhq, hhf, fun m ↦ ?_⟩
  simp only [paramJacobian_prop1CounterexampleMapQ, paramJacobian_prop1CounterexampleMapF]
  have hlhs := frobenius_norm_sq_sub_truncatedSvdCounterexample
  exact ⟨isTruncatedSVD_truncatedSvdCounterexample, hlhs, by linarith, by linarith, by linarith⟩

end ParamJacobianTruncatedSVD

/-! ### 3. Parametric-Jacobian Submatrix SVD Error Expectations -/

section SubmatrixParamJacobian

/-- Expectation of the squared Frobenius subsampled truncated SVD residual of `paramJacobian f m`
under independent uniform `k`-subset column sampling (`0 < r`, `k ≤ r`). -/
theorem integral_subsampledSigma_paramJacobian_indep {d_M d_Q r k : ℕ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    {m : EuclideanSpace ℝ (Fin d_M)}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r) (hr : 0 < r) (hk : k ≤ r) :
    ∫ p, ‖subsampledSigma U_r S_r V_r p.1 p.2 -
          (subsampleCols U_r p.1)ᵀ * paramJacobian f m * (subsampleCols V_r p.2)‖ ^ 2
      ∂((uniformSubsetMeasure r k).prod (uniformSubsetMeasure r k)) =
    ((k : ℝ) ^ 2 / (r : ℝ) ^ 2) * ‖S_r - U_rᵀ * paramJacobian f m * V_r‖ ^ 2 :=
  integral_subsampledSigma_sub_sq_indep hSVD.left_orth hSVD.right_orth hr hk (paramJacobian f m)

/-- Expectation of the squared Frobenius subsampled truncated SVD residual of `paramJacobian f m`
under shared uniform `k`-subset column sampling (`1 < r`, `k ≤ r`). -/
theorem integral_subsampledSigma_paramJacobian_shared {d_M d_Q r k : ℕ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    {m : EuclideanSpace ℝ (Fin d_M)}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    (hSVD : IsTruncatedSVD (paramJacobian q m) U_r S_r V_r) (hr : 1 < r) (hk : k ≤ r) :
    ∫ S, ‖subsampledSigma U_r S_r V_r S S -
          (subsampleCols U_r S)ᵀ * paramJacobian f m * (subsampleCols V_r S)‖ ^ 2
      ∂(uniformSubsetMeasure r k) =
    ((k : ℝ) / (r : ℝ)) * ‖(S_r - U_rᵀ * paramJacobian f m * V_r).diagPart‖ ^ 2 +
      (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) *
        ‖(S_r - U_rᵀ * paramJacobian f m * V_r).offDiagPart‖ ^ 2 :=
  integral_subsampledSigma_sub_sq_shared hSVD.left_orth hSVD.right_orth hr hk (paramJacobian f m)

end SubmatrixParamJacobian

/-! ### 4. Reduced-Basis Neural Operator Calculus and Jacobian Orthogonality -/

section ReducedBasisCalculus

variable {d_M d_Q r_M r_Q : ℕ}

/-- Reduced parameter coordinate $m_r = \Psi^T m \in \mathbb{R}^{r_M}$. -/
def reducedInput (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ) (m : EuclideanSpace ℝ (Fin d_M)) :
    EuclideanSpace ℝ (Fin r_M) :=
  WithLp.toLp 2 (Ψᵀ.mulVec m.ofLp)

theorem reducedInput_def (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ) (m : EuclideanSpace ℝ (Fin d_M)) :
    reducedInput Ψ m = WithLp.toLp 2 (Ψᵀ.mulVec m.ofLp) := by rfl

@[simp, grind =]
theorem ofLp_reducedInput (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ) (m : EuclideanSpace ℝ (Fin d_M)) :
    (reducedInput Ψ m).ofLp = Ψᵀ.mulVec m.ofLp := by rfl

@[simp, grind =]
theorem paramJacobian_reducedInput (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) : paramJacobian (reducedInput Ψ) m = Ψᵀ :=
  paramJacobian_toLp_mulVec Ψᵀ m

/-- Reduced-basis neural operator $f(m) = \Phi \, \phi(\Psi^T m) + b$. -/
def reducedBasisOp (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    EuclideanSpace ℝ (Fin d_Q) :=
  WithLp.toLp 2 (Φ.mulVec (ϕ (reducedInput Ψ m)).ofLp) + b

theorem reducedBasisOp_def (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    reducedBasisOp Φ Ψ ϕ b m = WithLp.toLp 2 (Φ.mulVec (ϕ (reducedInput Ψ m)).ofLp) + b := by rfl

private lemma paramJacobian_eq_zero_of_not_differentiableAt {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {x : EuclideanSpace ℝ (Fin d₁)} (hg : ¬ DifferentiableAt ℝ g x) :
    paramJacobian g x = 0 := by
  ext i j; simp [fderiv_zero_of_not_differentiableAt hg]

/-- Under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`, `reducedBasisOp Φ Ψ ϕ b` is Fréchet differentiable at `m`
if and only if `ϕ` is Fréchet differentiable at `reducedInput Ψ m`. -/
theorem differentiableAt_reducedBasisOp_iff {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    DifferentiableAt ℝ (reducedBasisOp Φ Ψ ϕ b) m ↔
      DifferentiableAt ℝ ϕ (reducedInput Ψ m) := by
  let LΦ := (Matrix.toEuclideanLin Φ).toContinuousLinearMap
  let LΨ := (Matrix.toEuclideanLin Ψᵀ).toContinuousLinearMap
  refine ⟨fun hf ↦ ?_, fun hϕ ↦ ?_⟩
  · let ι : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_M) := fun z ↦
      m + (Matrix.toEuclideanLin Ψ).toContinuousLinearMap (z - reducedInput Ψ m)
    let π : EuclideanSpace ℝ (Fin d_Q) → EuclideanSpace ℝ (Fin r_Q) := fun y ↦
      (Matrix.toEuclideanLin Φᵀ).toContinuousLinearMap (y - b)
    have hιm : ι (reducedInput Ψ m) = m := by simp [ι]
    have hred_ι : ∀ z, reducedInput Ψ (ι z) = z := fun z ↦ by
      apply WithLp.ofLp_injective 2
      change Ψᵀ.mulVec (m.ofLp + Ψ.mulVec (z.ofLp - Ψᵀ.mulVec m.ofLp)) = z.ofLp
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hΨ, Matrix.one_mulVec, add_sub_cancel]
    have hrec : (π ∘ reducedBasisOp Φ Ψ ϕ b ∘ ι) = ϕ := by
      ext z i
      have hsub : (reducedBasisOp Φ Ψ ϕ b (ι z) - b).ofLp = Φ.mulVec (ϕ z).ofLp := by
        rw [reducedBasisOp_def, hred_ι z, add_sub_cancel_right]
      change (Φᵀ.mulVec (reducedBasisOp Φ Ψ ϕ b (ι z) - b).ofLp) i = (ϕ z).ofLp i
      rw [hsub, Matrix.mulVec_mulVec, hΦ, Matrix.one_mulVec]
    have hι_diff : DifferentiableAt ℝ ι (reducedInput Ψ m) :=
      (differentiableAt_const m).add
        ((Matrix.toEuclideanLin Ψ).toContinuousLinearMap.differentiableAt.comp _
          (differentiableAt_id.sub (differentiableAt_const _)))
    have hπ_diff : DifferentiableAt ℝ π (reducedBasisOp Φ Ψ ϕ b (ι (reducedInput Ψ m))) :=
      (Matrix.toEuclideanLin Φᵀ).toContinuousLinearMap.differentiableAt.comp _
        (differentiableAt_id.sub (differentiableAt_const b))
    rw [← hrec]
    exact hπ_diff.comp (reducedInput Ψ m) ((hιm.symm ▸ hf).comp (reducedInput Ψ m) hι_diff)
  · change DifferentiableAt ℝ (fun x ↦ LΦ (ϕ (LΨ x)) + b) m
    exact (LΦ.differentiableAt.comp m (hϕ.comp m LΨ.differentiableAt)).add
      (differentiableAt_const b)

/-- Unconditional reduced-basis Jacobian chain rule: when `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`,
`paramJacobian (reducedBasisOp Φ Ψ ϕ b) m = Φ * paramJacobian ϕ (reducedInput Ψ m) * Ψᵀ`. -/
theorem paramJacobian_reducedBasisOp {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (reducedBasisOp Φ Ψ ϕ b) m =
      Φ * paramJacobian ϕ (reducedInput Ψ m) * Ψᵀ := by
  by_cases hϕ : DifferentiableAt ℝ ϕ (reducedInput Ψ m)
  · let LΦ := (Matrix.toEuclideanLin Φ).toContinuousLinearMap
    have hfun : reducedBasisOp Φ Ψ ϕ b = fun x ↦ (LΦ ∘ (ϕ ∘ reducedInput Ψ)) x + b := rfl
    have hψ_diff : DifferentiableAt ℝ (reducedInput Ψ) m :=
      (Matrix.toEuclideanLin Ψᵀ).toContinuousLinearMap.differentiableAt
    rw [hfun, paramJacobian_add_const,
      paramJacobian_comp LΦ.differentiableAt (hϕ.comp m hψ_diff),
      paramJacobian_comp hϕ hψ_diff, paramJacobian_reducedInput, Matrix.mul_assoc]
    exact congrArg (· * (paramJacobian ϕ (reducedInput Ψ m) * Ψᵀ))
      (paramJacobian_toEuclideanLin Φ _)
  · have hf : ¬ DifferentiableAt ℝ (reducedBasisOp Φ Ψ ϕ b) m :=
      mt (differentiableAt_reducedBasisOp_iff hΦ hΨ ϕ b m).mp hϕ
    rw [paramJacobian_eq_zero_of_not_differentiableAt hf,
      paramJacobian_eq_zero_of_not_differentiableAt hϕ, Matrix.mul_zero, Matrix.zero_mul]

/-- Two-sided projection of `paramJacobian (reducedBasisOp Φ Ψ ϕ b) m` onto `Φ` and `Ψ` recovers
`paramJacobian ϕ (reducedInput Ψ m)` when `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem compressed_paramJacobian_reducedBasisOp {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    Φᵀ * paramJacobian (reducedBasisOp Φ Ψ ϕ b) m * Ψ =
      paramJacobian ϕ (reducedInput Ψ m) := by
  rw [paramJacobian_reducedBasisOp hΦ hΨ]
  calc Φᵀ * (Φ * paramJacobian ϕ (reducedInput Ψ m) * Ψᵀ) * Ψ
      = (Φᵀ * Φ) * paramJacobian ϕ (reducedInput Ψ m) * (Ψᵀ * Ψ) := by simp only [Matrix.mul_assoc]
    _ = paramJacobian ϕ (reducedInput Ψ m) := by rw [hΦ, hΨ, Matrix.one_mul, Matrix.mul_one]

/-- Right vector orthogonality: `Ψᵀ.mulVec X = 0` implies
`(paramJacobian (reducedBasisOp Φ Ψ ϕ b) m).mulVec X = 0` under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem mulVec_paramJacobian_reducedBasisOp_eq_zero {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M))
    {X : Fin d_M → ℝ} (hX : Ψᵀ.mulVec X = 0) :
    (paramJacobian (reducedBasisOp Φ Ψ ϕ b) m).mulVec X = 0 := by
  rw [paramJacobian_reducedBasisOp hΦ hΨ, ← Matrix.mulVec_mulVec, hX, Matrix.mulVec_zero]

/-- Left vector orthogonality: `Φᵀ.mulVec Y = 0` implies
`(paramJacobian (reducedBasisOp Φ Ψ ϕ b) m)ᵀ.mulVec Y = 0` under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem transpose_mulVec_paramJacobian_reducedBasisOp_eq_zero {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M))
    {Y : Fin d_Q → ℝ} (hY : Φᵀ.mulVec Y = 0) :
    (paramJacobian (reducedBasisOp Φ Ψ ϕ b) m)ᵀ.mulVec Y = 0 := by
  rw [paramJacobian_reducedBasisOp hΦ hΨ, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hY,
    Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Right matrix orthogonality: `Ψᵀ * X = 0` implies
`paramJacobian (reducedBasisOp Φ Ψ ϕ b) m * X = 0` under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem paramJacobian_reducedBasisOp_mul_eq_zero {ι : Type*}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M))
    {X : Matrix (Fin d_M) ι ℝ} (hX : Ψᵀ * X = 0) :
    paramJacobian (reducedBasisOp Φ Ψ ϕ b) m * X = 0 := by
  rw [paramJacobian_reducedBasisOp hΦ hΨ, Matrix.mul_assoc _ Ψᵀ X, hX, Matrix.mul_zero]

/-- Left matrix orthogonality: `Yᵀ * Φ = 0` implies
`Yᵀ * paramJacobian (reducedBasisOp Φ Ψ ϕ b) m = 0` under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem transpose_mul_paramJacobian_reducedBasisOp_eq_zero {ι : Type*}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M))
    {Y : Matrix (Fin d_Q) ι ℝ} (hY : Yᵀ * Φ = 0) :
    Yᵀ * paramJacobian (reducedBasisOp Φ Ψ ϕ b) m = 0 := by
  rw [paramJacobian_reducedBasisOp hΦ hΨ, ← Matrix.mul_assoc Yᵀ, ← Matrix.mul_assoc Yᵀ Φ, hY,
    Matrix.zero_mul, Matrix.zero_mul]

/-- Combined right and left Jacobian orthogonality conditions for an equal-rank (`r_Q = r_M = r`)
reduced-basis neural operator under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem reducedBasisOp_jacobian_orthogonality {r : ℕ} {ι₁ ι₂ : Type*}
    {Φ : Matrix (Fin d_Q) (Fin r) ℝ} {Ψ : Matrix (Fin d_M) (Fin r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    (∀ X : Matrix (Fin d_M) ι₁ ℝ,
        Ψᵀ * X = 0 → paramJacobian (reducedBasisOp Φ Ψ ϕ b) m * X = 0) ∧
      (∀ Y : Matrix (Fin d_Q) ι₂ ℝ,
        Yᵀ * Φ = 0 → Yᵀ * paramJacobian (reducedBasisOp Φ Ψ ϕ b) m = 0) :=
  ⟨fun _ hX ↦ paramJacobian_reducedBasisOp_mul_eq_zero hΦ hΨ ϕ b m hX,
    fun _ hY ↦ transpose_mul_paramJacobian_reducedBasisOp_eq_zero hΦ hΨ ϕ b m hY⟩

/-- Right complementary projector annihilation `paramJacobian (reducedBasisOp Φ Ψ ϕ b) m *
(1 - Ψ * Ψᵀ) = 0` under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem paramJacobian_reducedBasisOp_mul_compl_eq_zero {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (reducedBasisOp Φ Ψ ϕ b) m * (1 - Ψ * Ψᵀ) = 0 := by
  refine paramJacobian_reducedBasisOp_mul_eq_zero hΦ hΨ ϕ b m ?_
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hΨ, Matrix.one_mul, sub_self]

/-- Left complementary projector annihilation `(1 - Φ * Φᵀ) *
paramJacobian (reducedBasisOp Φ Ψ ϕ b) m = 0` under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem compl_mul_paramJacobian_reducedBasisOp_eq_zero {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    (1 - Φ * Φᵀ) * paramJacobian (reducedBasisOp Φ Ψ ϕ b) m = 0 := by
  have hsymm : (1 - Φ * Φᵀ)ᵀ = 1 - Φ * Φᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [← hsymm]
  refine transpose_mul_paramJacobian_reducedBasisOp_eq_zero hΦ hΨ ϕ b m ?_
  rw [hsymm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hΦ, Matrix.mul_one, sub_self]

/-- Smoothness preservation: if `ϕ` is $C^n$, then `reducedBasisOp Φ Ψ ϕ b` is $C^n$. -/
theorem contDiff_reducedBasisOp {n : WithTop ℕ∞} (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)}
    (b : EuclideanSpace ℝ (Fin d_Q)) (hϕ : ContDiff ℝ n ϕ) :
    ContDiff ℝ n (reducedBasisOp Φ Ψ ϕ b) :=
  ((Matrix.toEuclideanLin Φ).toContinuousLinearMap.contDiff.comp
    (hϕ.comp (Matrix.toEuclideanLin Ψᵀ).toContinuousLinearMap.contDiff)).add contDiff_const

/-- Frobenius norm isometry of `paramJacobian (reducedBasisOp Φ Ψ ϕ b) m` under `Φᵀ * Φ = 1`
and `Ψᵀ * Ψ = 1`. -/
theorem frobenius_norm_paramJacobian_reducedBasisOp {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    ‖paramJacobian (reducedBasisOp Φ Ψ ϕ b) m‖ =
      ‖paramJacobian ϕ (reducedInput Ψ m)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  set A := paramJacobian ϕ (reducedInput Ψ m)
  rw [paramJacobian_reducedBasisOp hΦ hΨ, frobenius_norm_sq_eq_trace_transpose_mul,
    frobenius_norm_sq_eq_trace_transpose_mul]
  have hmat : (Φ * A * Ψᵀ)ᵀ * (Φ * A * Ψᵀ) = Ψ * (Aᵀ * A) * Ψᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Φᵀ Φ (A * Ψᵀ), hΦ, Matrix.one_mul]
  rw [hmat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hΨ, Matrix.one_mul]

/-- Preservation of `MemBochnerH1` under `reducedBasisOp` on a finite measure `ν` when
`Φᵀ * Φ = 1`, `Ψᵀ * Ψ = 1`, `ϕ ∈ MemBochnerH1 (ν.map (reducedInput Ψ))`, and `ϕ` is
differentiable. -/
theorem MemBochnerH1.reducedBasisOp {ν : Measure (EuclideanSpace ℝ (Fin d_M))} [IsFiniteMeasure ν]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    {ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)}
    (b : EuclideanSpace ℝ (Fin d_Q))
    (hϕ : MemBochnerH1 (ν.map (reducedInput Ψ)) ϕ) (hdiff : Differentiable ℝ ϕ) :
    MemBochnerH1 ν (Papers.arxiv_2206_10745.reducedBasisOp Φ Ψ ϕ b) := by
  let LΦ := (Matrix.toEuclideanLin Φ).toContinuousLinearMap
  have hmeas_in : Measurable (reducedInput Ψ) :=
    (Matrix.toEuclideanLin Ψᵀ).toContinuousLinearMap.continuous.measurable
  have hLp_comp : MemLp (ϕ ∘ reducedInput Ψ) 2 ν :=
    (memLp_map_measure_iff hϕ.memBochnerL2.aestronglyMeasurable hmeas_in.aemeasurable).mp
      (memBochnerL2_iff.mp hϕ.memBochnerL2)
  have hL2 : MemBochnerL2 ν (Papers.arxiv_2206_10745.reducedBasisOp Φ Ψ ϕ b) :=
    (memBochnerL2_iff.mpr (LΦ.comp_memLp' hLp_comp)).add (memBochnerL2_const ν b)
  have hJ_comp : AEStronglyMeasurable (fun m ↦ paramJacobian ϕ (reducedInput Ψ m)) ν :=
    hϕ.aestronglyMeasurable.comp_measurable hmeas_in
  have hJ_meas : AEStronglyMeasurable
      (paramJacobian (Papers.arxiv_2206_10745.reducedBasisOp Φ Ψ ϕ b)) ν := by
    have hmul : AEStronglyMeasurable (fun m ↦ Φ * paramJacobian ϕ (reducedInput Ψ m) * Ψᵀ) ν :=
      (continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable
        (((continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable
          (aestronglyMeasurable_const.prodMk hJ_comp)).prodMk aestronglyMeasurable_const)
    exact hmul.congr (Filter.Eventually.of_forall fun m ↦
      (paramJacobian_reducedBasisOp hΦ hΨ ϕ b m).symm)
  have hJ_int : Integrable
      (fun m ↦ ‖paramJacobian (Papers.arxiv_2206_10745.reducedBasisOp Φ Ψ ϕ b) m‖ ^ 2) ν := by
    simp_rw [frobenius_norm_paramJacobian_reducedBasisOp hΦ hΨ ϕ b]
    exact (integrable_map_measure (hϕ.aestronglyMeasurable.norm.pow 2) hmeas_in.aemeasurable).mp
      hϕ.integrable_paramJacobian_norm_sq
  rw [memBochnerH1_iff]
  exact ⟨hL2, hJ_meas, hJ_int, Filter.Eventually.of_forall fun m ↦
    (differentiableAt_reducedBasisOp_iff hΦ hΨ ϕ b m).mpr (hdiff (reducedInput Ψ m))⟩

/-- Any $C^1$ reduced-space map `ϕ` with uniformly bounded Frobenius Jacobian induces a
`MemBochnerH1 ν` reduced-basis neural operator for every Gaussian measure `ν`. -/
theorem MemBochnerH1.reducedBasisOp_of_isGaussian_contDiff_bounded_jacobian
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsGaussian ν]
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)}
    (b : EuclideanSpace ℝ (Fin d_Q)) (hϕ : ContDiff ℝ 1 ϕ)
    (hJ : ∃ C ≥ 0, ∀ z, ‖paramJacobian ϕ z‖ ≤ C) :
    MemBochnerH1 ν (Papers.arxiv_2206_10745.reducedBasisOp Φ Ψ ϕ b) := by
  obtain ⟨C, _, hC⟩ := hJ
  refine MemBochnerH1.of_isGaussian_contDiff_bounded_jacobian ν (contDiff_reducedBasisOp Φ Ψ b hϕ)
    ⟨‖Φ‖ * C * ‖Ψᵀ‖, by positivity, fun m ↦ ?_⟩
  let LΦ := (Matrix.toEuclideanLin Φ).toContinuousLinearMap
  have hfun : Papers.arxiv_2206_10745.reducedBasisOp Φ Ψ ϕ b =
      fun x ↦ (LΦ ∘ (ϕ ∘ reducedInput Ψ)) x + b := rfl
  have hψ_diff : DifferentiableAt ℝ (reducedInput Ψ) m :=
    (Matrix.toEuclideanLin Ψᵀ).toContinuousLinearMap.differentiableAt
  have hϕ_diff : DifferentiableAt ℝ ϕ (reducedInput Ψ m) :=
    (hϕ.differentiable one_ne_zero) (reducedInput Ψ m)
  have hLΦ_jac : paramJacobian (⇑LΦ) ((ϕ ∘ reducedInput Ψ) m) = Φ :=
    paramJacobian_toEuclideanLin Φ ((ϕ ∘ reducedInput Ψ) m)
  rw [hfun, paramJacobian_add_const,
    paramJacobian_comp LΦ.differentiableAt (hϕ_diff.comp m hψ_diff),
    paramJacobian_comp hϕ_diff hψ_diff, hLΦ_jac, paramJacobian_reducedInput, ← Matrix.mul_assoc]
  exact (Matrix.frobenius_norm_mul _ Ψᵀ).trans (mul_le_mul_of_nonneg_right
    ((Matrix.frobenius_norm_mul Φ _).trans
      (mul_le_mul_of_nonneg_left (hC (reducedInput Ψ m)) (norm_nonneg Φ))) (norm_nonneg Ψᵀ))

end ReducedBasisCalculus

/-! ### 5. Dimension-Independent Reduced-Basis Derivative Training -/

section ReducedBasisTraining

variable {d_M d_Q r_M r_Q : ℕ}

/-- Weight-independent squared Frobenius residual of `paramJacobian q m` in the three subspaces
complementary to the reduced bases `Φ` and `Ψ`. -/
def reducedBasisJacobianResidual (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : ℝ :=
  ‖(1 - Φ * Φᵀ) * paramJacobian q m * (1 - Ψ * Ψᵀ)‖ ^ 2 +
    ‖(1 - Φ * Φᵀ) * paramJacobian q m * Ψ‖ ^ 2 +
    ‖Φᵀ * paramJacobian q m * (1 - Ψ * Ψᵀ)‖ ^ 2

theorem reducedBasisJacobianResidual_def (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    reducedBasisJacobianResidual Φ Ψ q m =
      ‖(1 - Φ * Φᵀ) * paramJacobian q m * (1 - Ψ * Ψᵀ)‖ ^ 2 +
        ‖(1 - Φ * Φᵀ) * paramJacobian q m * Ψ‖ ^ 2 +
        ‖Φᵀ * paramJacobian q m * (1 - Ψ * Ψᵀ)‖ ^ 2 := by rfl

theorem reducedBasisJacobianResidual_nonneg (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : 0 ≤ reducedBasisJacobianResidual Φ Ψ q m :=
  reducedBasisJacobianResidual_def Φ Ψ q m ▸ by positivity

/-- Exact affine-shift decomposition of `‖paramJacobian q m - paramJacobian (reducedBasisOp Φ Ψ ϕ b)
m‖ ^ 2` into the reduced-space Jacobian error plus `reducedBasisJacobianResidual Φ Ψ q m`. -/
theorem frobenius_norm_sq_paramJacobian_sub_reducedBasisOp {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    ‖paramJacobian q m - paramJacobian (reducedBasisOp Φ Ψ ϕ b) m‖ ^ 2 =
      ‖Φᵀ * paramJacobian q m * Ψ - paramJacobian ϕ (reducedInput Ψ m)‖ ^ 2 +
        reducedBasisJacobianResidual Φ Ψ q m := by
  set J_f := paramJacobian (reducedBasisOp Φ Ψ ϕ b) m
  rw [frobenius_norm_sq_four_way_decomp hΦ (paramJacobian q m - J_f) hΨ,
    reducedBasisJacobianResidual_def]
  have h1 : Φᵀ * (paramJacobian q m - J_f) * Ψ =
      Φᵀ * paramJacobian q m * Ψ - paramJacobian ϕ (reducedInput Ψ m) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, compressed_paramJacobian_reducedBasisOp hΦ hΨ]
  have hleft0 : (1 - Φ * Φᵀ) * J_f = 0 := compl_mul_paramJacobian_reducedBasisOp_eq_zero hΦ hΨ ϕ b m
  have hright0 : J_f * (1 - Ψ * Ψᵀ) = 0 :=
    paramJacobian_reducedBasisOp_mul_compl_eq_zero hΦ hΨ ϕ b m
  have h2 : (1 - Φ * Φᵀ) * (paramJacobian q m - J_f) * (1 - Ψ * Ψᵀ) =
      (1 - Φ * Φᵀ) * paramJacobian q m * (1 - Ψ * Ψᵀ) := by
    rw [Matrix.mul_sub (1 - Φ * Φᵀ) (paramJacobian q m) J_f, hleft0, sub_zero]
  have h3 : (1 - Φ * Φᵀ) * (paramJacobian q m - J_f) * Ψ =
      (1 - Φ * Φᵀ) * paramJacobian q m * Ψ := by
    rw [Matrix.mul_sub (1 - Φ * Φᵀ) (paramJacobian q m) J_f, hleft0, sub_zero]
  have h4 : Φᵀ * (paramJacobian q m - J_f) * (1 - Ψ * Ψᵀ) =
      Φᵀ * paramJacobian q m * (1 - Ψ * Ψᵀ) := by
    rw [Matrix.mul_sub Φᵀ (paramJacobian q m) J_f, Matrix.sub_mul _ _ (1 - Ψ * Ψᵀ),
      Matrix.mul_assoc Φᵀ J_f, hright0, Matrix.mul_zero, sub_zero]
  rw [h1, h2, h3, h4]; ring

/-- Constrained minimizer equivalence (`IsMinOn` on `S : Set W`) between the reduced-space and
full-space Jacobian objectives for `reducedBasisOp Φ Ψ (ϕ w) (b w)`. -/
theorem isMinOn_reducedBasis_jacobian_iff {W : Type*} {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : W → EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) (S : Set W) (w₀ : W) :
    IsMinOn (fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ -
        paramJacobian (ϕ w) (reducedInput Ψ m)‖ ^ 2) S w₀ ↔
      IsMinOn (fun w ↦ ‖paramJacobian q m -
        paramJacobian (reducedBasisOp Φ Ψ (ϕ w) (b w)) m‖ ^ 2) S w₀ := by
  simp_rw [IsMinOn, IsMinFilter, Filter.eventually_principal,
    frobenius_norm_sq_paramJacobian_sub_reducedBasisOp hΦ hΨ, add_le_add_iff_right]

/-- Unconstrained global minimizer equivalence over all `w : W` between the reduced-space and
full-space Jacobian objectives for `reducedBasisOp Φ Ψ (ϕ w) (b w)`. -/
theorem forall_le_reducedBasis_jacobian_iff {W : Type*} {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : W → EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) (w₀ : W) :
    (∀ w : W, ‖Φᵀ * paramJacobian q m * Ψ -
          paramJacobian (ϕ w₀) (reducedInput Ψ m)‖ ^ 2 ≤
        ‖Φᵀ * paramJacobian q m * Ψ -
          paramJacobian (ϕ w) (reducedInput Ψ m)‖ ^ 2) ↔
      (∀ w : W, ‖paramJacobian q m -
          paramJacobian (reducedBasisOp Φ Ψ (ϕ w₀) (b w₀)) m‖ ^ 2 ≤
        ‖paramJacobian q m -
          paramJacobian (reducedBasisOp Φ Ψ (ϕ w) (b w)) m‖ ^ 2) := by
  simp_rw [frobenius_norm_sq_paramJacobian_sub_reducedBasisOp hΦ hΨ, add_le_add_iff_right]

/-- Local minimizer equivalence (`IsLocalMin`) between the reduced-space and full-space Jacobian
objectives for `reducedBasisOp Φ Ψ (ϕ w) (b w)`. -/
theorem isLocalMin_reducedBasis_jacobian_iff {W : Type*} [TopologicalSpace W]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : W → EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) (w₀ : W) :
    IsLocalMin (fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ -
        paramJacobian (ϕ w) (reducedInput Ψ m)‖ ^ 2) w₀ ↔
      IsLocalMin (fun w ↦ ‖paramJacobian q m -
        paramJacobian (reducedBasisOp Φ Ψ (ϕ w) (b w)) m‖ ^ 2) w₀ := by
  simp_rw [IsLocalMin, IsMinFilter,
    frobenius_norm_sq_paramJacobian_sub_reducedBasisOp hΦ hΨ, add_le_add_iff_right]

/-- Weight-space Fréchet derivative equality (`fderiv ℝ`) between the full-space and reduced-space
Jacobian objectives for `reducedBasisOp Φ Ψ (ϕ w) (b w)`. -/
theorem fderiv_reducedBasis_jacobian_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : W → EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) (w₀ : W) :
    fderiv ℝ (fun w ↦ ‖paramJacobian q m -
        paramJacobian (reducedBasisOp Φ Ψ (ϕ w) (b w)) m‖ ^ 2) w₀ =
      fderiv ℝ (fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ -
        paramJacobian (ϕ w) (reducedInput Ψ m)‖ ^ 2) w₀ := by
  have hfun : (fun w ↦ ‖paramJacobian q m -
        paramJacobian (reducedBasisOp Φ Ψ (ϕ w) (b w)) m‖ ^ 2) =
      fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ - paramJacobian (ϕ w) (reducedInput Ψ m)‖ ^ 2 +
        reducedBasisJacobianResidual Φ Ψ q m :=
    funext fun w ↦ frobenius_norm_sq_paramJacobian_sub_reducedBasisOp hΦ hΨ q (ϕ w) (b w) m
  rw [hfun, fderiv_add_const]

/-- Weight-space Hilbert gradient equality (`gradient`) between the full-space and reduced-space
Jacobian objectives on any complete real inner product space `W` (including
`EuclideanSpace ℝ (Fin d_W)`). -/
theorem gradient_reducedBasis_jacobian_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : W → EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) (w₀ : W) :
    gradient (fun w ↦ ‖paramJacobian q m -
        paramJacobian (reducedBasisOp Φ Ψ (ϕ w) (b w)) m‖ ^ 2) w₀ =
      gradient (fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ -
        paramJacobian (ϕ w) (reducedInput Ψ m)‖ ^ 2) w₀ :=
  (InnerProductSpace.toDual ℝ W).injective <|
    toDual_gradient.trans <|
      (fderiv_reducedBasis_jacobian_eq hΦ hΨ q ϕ b m w₀).trans toDual_gradient.symm

/-- Reduced output target $\widehat{q}_r(m) = \Phi^T (q(m) - b) \in \mathbb{R}^{r_Q}$. -/
def reducedTarget (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (b : EuclideanSpace ℝ (Fin d_Q))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin r_Q) :=
  WithLp.toLp 2 (Φᵀ.mulVec (q m - b).ofLp)

theorem reducedTarget_def (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (b : EuclideanSpace ℝ (Fin d_Q))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    reducedTarget Φ b q m = WithLp.toLp 2 (Φᵀ.mulVec (q m - b).ofLp) := by rfl

@[simp, grind =]
theorem ofLp_reducedTarget (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (b : EuclideanSpace ℝ (Fin d_Q))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    (reducedTarget Φ b q m).ofLp = Φᵀ.mulVec (q m - b).ofLp := by rfl

/-- Dimension-reduced expected $H^1_\nu$ training loss
$\int (\|\widehat{q}_r(m) - \phi(\Psi^T m)\|_2^2 + \|\Phi^T \nabla q(m) \Psi -
  \nabla\phi(\Psi^T m)\|_F^2) \, d\nu(m)$. -/
def reducedSpaceTrainingLoss (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)) : ℝ :=
  ∫ m, (‖reducedTarget Φ b q m - ϕ (reducedInput Ψ m)‖ ^ 2 +
    ‖Φᵀ * paramJacobian q m * Ψ - paramJacobian ϕ (reducedInput Ψ m)‖ ^ 2) ∂ν

theorem reducedSpaceTrainingLoss_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)) :
    reducedSpaceTrainingLoss ν Φ Ψ b q ϕ =
      ∫ m, (‖reducedTarget Φ b q m - ϕ (reducedInput Ψ m)‖ ^ 2 +
        ‖Φᵀ * paramJacobian q m * Ψ - paramJacobian ϕ (reducedInput Ψ m)‖ ^ 2) ∂ν := by rfl

theorem reducedSpaceTrainingLoss_nonneg (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)) :
    0 ≤ reducedSpaceTrainingLoss ν Φ Ψ b q ϕ :=
  reducedSpaceTrainingLoss_def ν Φ Ψ b q ϕ ▸
    integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Pointwise $H^1$ squared-error decomposition for `reducedBasisOp Φ Ψ ϕ b` under `Φᵀ * Φ = 1`
and `Ψᵀ * Ψ = 1`. -/
theorem pointwise_h1_loss_reducedBasisOp_eq {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    ‖q m - reducedBasisOp Φ Ψ ϕ b m‖ ^ 2 +
        ‖paramJacobian q m - paramJacobian (reducedBasisOp Φ Ψ ϕ b) m‖ ^ 2 =
      (‖reducedTarget Φ b q m - ϕ (reducedInput Ψ m)‖ ^ 2 +
        ‖Φᵀ * paramJacobian q m * Ψ - paramJacobian ϕ (reducedInput Ψ m)‖ ^ 2) +
      (‖(WithLp.toLp 2 ((1 - Φ * Φᵀ).mulVec (q m - b).ofLp) :
          EuclideanSpace ℝ (Fin d_Q))‖ ^ 2 +
        reducedBasisJacobianResidual Φ Ψ q m) := by
  have hsub : q m - reducedBasisOp Φ Ψ ϕ b m =
      (q m - b) - (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (Φ.mulVec (ϕ (reducedInput Ψ m)).ofLp) := by
    ext i; simp [reducedBasisOp_def]; ring
  have hl2 := euclid_norm_sq_sub_orth_decomp hΦ (q m - b) (ϕ (reducedInput Ψ m))
  have hjac := frobenius_norm_sq_paramJacobian_sub_reducedBasisOp hΦ hΨ q ϕ b m
  have hred : (WithLp.equiv 2 (Fin r_Q → ℝ)).symm (Φᵀ.mulVec (q m - b).ofLp) =
      reducedTarget Φ b q m := rfl
  have hperp : (WithLp.equiv 2 (Fin d_Q → ℝ)).symm ((1 - Φ * Φᵀ).mulVec (q m - b).ofLp) =
      (WithLp.toLp 2 ((1 - Φ * Φᵀ).mulVec (q m - b).ofLp) : EuclideanSpace ℝ (Fin d_Q)) := rfl
  rw [hsub, hl2, hred, hperp, hjac]; ring

/-- Empirical DINO risk minimization equivalence for fixed output shift `b`. -/
theorem isMinOn_reducedSpace_dinoEmpiricalRisk_iff {W : Type*} {N : ℕ}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (S : Set W) (w₀ : W) :
    IsMinOn (fun w ↦ (1 / (2 * (N : ℝ))) * ∑ i : Fin N,
        (‖reducedTarget Φ b q (samples i) - ϕ w (reducedInput Ψ (samples i))‖ ^ 2 +
          ‖Φᵀ * paramJacobian q (samples i) * Ψ -
            paramJacobian (ϕ w) (reducedInput Ψ (samples i))‖ ^ 2)) S w₀ ↔
      IsMinOn (fun w ↦ dinoEmpiricalRisk samples q (reducedBasisOp Φ Ψ (ϕ w) b)) S w₀ := by
  have hshift : ∀ w : W, dinoEmpiricalRisk samples q (reducedBasisOp Φ Ψ (ϕ w) b) =
      (1 / (2 * (N : ℝ))) * (∑ i : Fin N,
        (‖reducedTarget Φ b q (samples i) - ϕ w (reducedInput Ψ (samples i))‖ ^ 2 +
          ‖Φᵀ * paramJacobian q (samples i) * Ψ -
            paramJacobian (ϕ w) (reducedInput Ψ (samples i))‖ ^ 2)) +
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N,
        (‖(WithLp.toLp 2 ((1 - Φ * Φᵀ).mulVec (q (samples i) - b).ofLp) :
            EuclideanSpace ℝ (Fin d_Q))‖ ^ 2 +
          reducedBasisJacobianResidual Φ Ψ q (samples i)) := fun w ↦ by
    rw [dinoEmpiricalRisk_def]
    simp_rw [pointwise_h1_loss_reducedBasisOp_eq hΦ hΨ q (ϕ w) b]
    rw [Finset.sum_add_distrib, mul_add]
  simp_rw [IsMinOn, IsMinFilter, Filter.eventually_principal, hshift, add_le_add_iff_right]

private theorem aesm_const_mul_mat_mul_const {m₁ m₂ m₃ m₄ : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))} (A : Matrix (Fin m₁) (Fin m₂) ℝ)
    {B : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin m₂) (Fin m₃) ℝ}
    (hB : AEStronglyMeasurable B ν) (C : Matrix (Fin m₃) (Fin m₄) ℝ) :
    AEStronglyMeasurable (fun m ↦ A * B m * C) ν :=
  (continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable
    (((continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hB)).prodMk aestronglyMeasurable_const)

private theorem integrable_reducedBasisJacobianResidual
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) :
    Integrable (reducedBasisJacobianResidual Φ Ψ q) ν := by
  have hm := (((aesm_const_mul_mat_mul_const (1 - Φ * Φᵀ) hq.aestronglyMeasurable
    (1 - Ψ * Ψᵀ)).norm.pow 2).add
    ((aesm_const_mul_mat_mul_const (1 - Φ * Φᵀ) hq.aestronglyMeasurable Ψ).norm.pow 2)).add
    ((aesm_const_mul_mat_mul_const Φᵀ hq.aestronglyMeasurable (1 - Ψ * Ψᵀ)).norm.pow 2)
  refine hq.integrable_paramJacobian_norm_sq.mono' hm (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (reducedBasisJacobianResidual_nonneg Φ Ψ q m),
    frobenius_norm_sq_four_way_decomp hΦ (paramJacobian q m) hΨ, reducedBasisJacobianResidual_def]
  linarith [sq_nonneg ‖Φᵀ * paramJacobian q m * Ψ‖]

/-- Expected $H^1_\nu$ loss shift identity between `fullH1TrainingLoss` and
`dipnetFullH1TrainingLoss` for `q` and `reducedBasisOp Φ Ψ ϕ b` in `MemBochnerH1 ν`. -/
theorem fullH1TrainingLoss_reducedBasisOp_eq_dipnetFullH1TrainingLoss_add
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)}
    {b : EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν (reducedBasisOp Φ Ψ ϕ b)) :
    fullH1TrainingLoss ν q (reducedBasisOp Φ Ψ ϕ b) =
      dipnetFullH1TrainingLoss ν Φ Ψ q (reducedBasisOp Φ Ψ ϕ b) +
        ∫ m, reducedBasisJacobianResidual Φ Ψ q m ∂ν := by
  set f := reducedBasisOp Φ Ψ ϕ b
  have hfull_int := integrable_dinoExpectedRisk_integrand hq hf
  have hres_int := integrable_reducedBasisJacobianResidual hΦ hΨ hq
  have hpt : ∀ m, (‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2) =
      (‖q m - f m‖ ^ 2 + ‖Φᵀ * (paramJacobian q m - paramJacobian f m) * Ψ‖ ^ 2) +
        reducedBasisJacobianResidual Φ Ψ q m := fun m ↦ by
    have hcore : Φᵀ * (paramJacobian q m - paramJacobian f m) * Ψ =
        Φᵀ * paramJacobian q m * Ψ - paramJacobian ϕ (reducedInput Ψ m) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, compressed_paramJacobian_reducedBasisOp hΦ hΨ]
    rw [hcore, frobenius_norm_sq_paramJacobian_sub_reducedBasisOp hΦ hΨ]; ring
  have hdip_int : Integrable
      (fun m ↦ ‖q m - f m‖ ^ 2 + ‖Φᵀ * (paramJacobian q m - paramJacobian f m) * Ψ‖ ^ 2) ν := by
    refine (hfull_int.sub hres_int).congr (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [hpt m]; ring
  rw [fullH1TrainingLoss_def, dipnetFullH1TrainingLoss_def]
  simp_rw [hpt]
  exact integral_add hdip_int hres_int

/-- Equivalence between `dipnetFullH1TrainingLoss` and `fullH1TrainingLoss` minimization on `S`
when `hq : MemBochnerH1 ν q`, `w₀ ∈ S`, and `∀ w ∈ S, MemBochnerH1 ν (reducedBasisOp ...)`. -/
theorem isMinOn_dipnetFullH1TrainingLoss_iff {W : Type*}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (b : W → EuclideanSpace ℝ (Fin d_Q))
    (hq : MemBochnerH1 ν q) {S : Set W} {w₀ : W} (hw₀ : w₀ ∈ S)
    (hf : ∀ w ∈ S, MemBochnerH1 ν (reducedBasisOp Φ Ψ (ϕ w) (b w))) :
    IsMinOn (fun w ↦ dipnetFullH1TrainingLoss ν Φ Ψ q (reducedBasisOp Φ Ψ (ϕ w) (b w))) S w₀ ↔
      IsMinOn (fun w ↦ fullH1TrainingLoss ν q (reducedBasisOp Φ Ψ (ϕ w) (b w))) S w₀ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun w hw ↦ ?_
  rw [fullH1TrainingLoss_reducedBasisOp_eq_dipnetFullH1TrainingLoss_add hΦ hΨ hq (hf w₀ hw₀),
    fullH1TrainingLoss_reducedBasisOp_eq_dipnetFullH1TrainingLoss_add hΦ hΨ hq (hf w hw),
    add_le_add_iff_right]

/-- Expected reduced-space training loss shift identity on a finite measure `ν` for fixed `b` and
`q, reducedBasisOp Φ Ψ ϕ b` in `MemBochnerH1 ν`. -/
theorem fullH1TrainingLoss_reducedBasisOp_eq_reducedSpaceTrainingLoss_add
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))} [IsFiniteMeasure ν]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1) (b : EuclideanSpace ℝ (Fin d_Q))
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {ϕ : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)}
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν (reducedBasisOp Φ Ψ ϕ b)) :
    fullH1TrainingLoss ν q (reducedBasisOp Φ Ψ ϕ b) =
      reducedSpaceTrainingLoss ν Φ Ψ b q ϕ +
        ∫ m, (‖(WithLp.toLp 2 ((1 - Φ * Φᵀ).mulVec (q m - b).ofLp) :
            EuclideanSpace ℝ (Fin d_Q))‖ ^ 2 +
          reducedBasisJacobianResidual Φ Ψ q m) ∂ν := by
  let Lperp := (Matrix.toEuclideanLin (1 - Φ * Φᵀ)).toContinuousLinearMap
  have hqb : MemBochnerL2 ν (fun m ↦ q m - b) := hq.memBochnerL2.sub (memBochnerL2_const ν b)
  have hout_int : Integrable (fun m ↦ ‖(WithLp.toLp 2 ((1 - Φ * Φᵀ).mulVec (q m - b).ofLp) :
      EuclideanSpace ℝ (Fin d_Q))‖ ^ 2) ν :=
    (memBochnerL2_iff.mpr (Lperp.comp_memLp' (memBochnerL2_iff.mp hqb))).integrable_norm_sq
  have hrem_int := hout_int.add (integrable_reducedBasisJacobianResidual hΦ hΨ hq)
  have hfull_int := integrable_dinoExpectedRisk_integrand hq hf
  have hred_int : Integrable (fun m ↦ ‖reducedTarget Φ b q m - ϕ (reducedInput Ψ m)‖ ^ 2 +
      ‖Φᵀ * paramJacobian q m * Ψ - paramJacobian ϕ (reducedInput Ψ m)‖ ^ 2) ν := by
    refine (hfull_int.sub hrem_int).congr (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [pointwise_h1_loss_reducedBasisOp_eq hΦ hΨ q ϕ b m]; ring
  rw [fullH1TrainingLoss_def, reducedSpaceTrainingLoss_def]
  simp_rw [pointwise_h1_loss_reducedBasisOp_eq hΦ hΨ q ϕ b]
  exact integral_add hred_int hrem_int

/-- Equivalence between `reducedSpaceTrainingLoss` and `fullH1TrainingLoss` minimization on `S`
over a finite measure `ν` when `hq : MemBochnerH1 ν q`, `w₀ ∈ S`, and `∀ w ∈ S, MemBochnerH1 ν
(reducedBasisOp Φ Ψ (ϕ w) b)`. -/
theorem isMinOn_reducedSpaceTrainingLoss_iff {W : Type*}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))} [IsFiniteMeasure ν]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1) (b : EuclideanSpace ℝ (Fin d_Q))
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (ϕ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (hq : MemBochnerH1 ν q) {S : Set W} {w₀ : W} (hw₀ : w₀ ∈ S)
    (hf : ∀ w ∈ S, MemBochnerH1 ν (reducedBasisOp Φ Ψ (ϕ w) b)) :
    IsMinOn (fun w ↦ reducedSpaceTrainingLoss ν Φ Ψ b q (ϕ w)) S w₀ ↔
      IsMinOn (fun w ↦ fullH1TrainingLoss ν q (reducedBasisOp Φ Ψ (ϕ w) b)) S w₀ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun w hw ↦ ?_
  rw [fullH1TrainingLoss_reducedBasisOp_eq_reducedSpaceTrainingLoss_add hΦ hΨ b hq (hf w₀ hw₀),
    fullH1TrainingLoss_reducedBasisOp_eq_reducedSpaceTrainingLoss_add hΦ hΨ b hq (hf w hw),
    add_le_add_iff_right]

end ReducedBasisTraining

/-! ### 6. Active Subspace and Derivative-Informed Output Basis Matrices -/

section SubspaceMatrices

variable {d_M d_Q : ℕ}

/-- Expected active-subspace (derivative-informed input basis) matrix
$\mathbb{E}_\nu[\nabla q(m)^T \nabla q(m)] \in \mathbb{R}^{d_M \times d_M}$. -/
def activeSubspaceMatrix (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    Matrix (Fin d_M) (Fin d_M) ℝ :=
  ∫ m, (paramJacobian q m)ᵀ * paramJacobian q m ∂ν

/-- Expected derivative-informed output basis matrix
$\mathbb{E}_\nu[\nabla q(m) \nabla q(m)^T] \in \mathbb{R}^{d_Q \times d_Q}$. -/
def outputSubspaceMatrix (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    Matrix (Fin d_Q) (Fin d_Q) ℝ :=
  ∫ m, paramJacobian q m * (paramJacobian q m)ᵀ ∂ν

theorem activeSubspaceMatrix_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    activeSubspaceMatrix ν q = ∫ m, (paramJacobian q m)ᵀ * paramJacobian q m ∂ν := by rfl

theorem outputSubspaceMatrix_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    outputSubspaceMatrix ν q = ∫ m, paramJacobian q m * (paramJacobian q m)ᵀ ∂ν := by rfl

private lemma entry_le_frobenius_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ ‖M‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Matrix.frobenius_norm_sq_eq_sum_sq]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma entry_integrable_of_matrix_integrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ν : Measure Ω} {F : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hF : @Integrable _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ F ν)
    (i j : Fin d) : Integrable (fun m ↦ F m i j) ν := by
  have hcont : @Continuous (Matrix (Fin d) (Fin d) ℝ) ℝ
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (fun M ↦ M i j) :=
    continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun N hN ↦ by
        rw [Real.dist_eq]; exact (entry_le_frobenius_norm (N - M) i j).trans_lt hN⟩
  exact hF.norm.mono' (hcont.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun m ↦ by
      rw [Real.norm_eq_abs]; exact entry_le_frobenius_norm _ i j)

private theorem matrix_integral_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ν : Measure Ω} {F : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, Integrable (fun m ↦ F m i j) ν) (i j : Fin d) :
    (∫ m, F m ∂ν) i j = ∫ m, F m i j ∂ν := by
  have hsum : F = fun m ↦ ∑ p : Fin d × Fin d, F m p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
    ext m a b; rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F m)]
    simp [Matrix.sum_apply, Matrix.single]
  have hint_sum : (∫ m, F m ∂ν) =
      ∑ p : Fin d × Fin d, (∫ m, F m p.1 p.2 ∂ν) • Matrix.single p.1 p.2 (1 : ℝ) := by
    conv_lhs => rw [hsum]
    rw [integral_finsetSum Finset.univ fun p _ ↦ (h p.1 p.2).smul_const _]
    exact Finset.sum_congr rfl fun p _ ↦ integral_smul_const _ _
  rw [hint_sum, Matrix.sum_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_eq_right_iff]; exact fun h ↦ absurd h.1 ha) (by simp),
    Finset.sum_eq_single j (fun b _ hb ↦ by
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_eq_right_iff]; exact fun h ↦ absurd h.2 hb) (by simp)]
  simp [Matrix.single]

private theorem matrix_integral_dotProduct_mulVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ν : Measure Ω} {F : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, Integrable (fun m ↦ F m i j) ν) (x : Fin d → ℝ) :
    dotProduct x ((∫ m, F m ∂ν).mulVec x) = ∫ m, dotProduct x ((F m).mulVec x) ∂ν := by
  simp only [dotProduct, Matrix.mulVec, matrix_integral_apply h, Finset.mul_sum]
  have h1 : ∀ i, (∑ j, x i * ((∫ m, F m i j ∂ν) * x j)) =
      ∫ m, ∑ j, x i * (F m i j * x j) ∂ν := fun i ↦
    Eq.trans
      (Finset.sum_congr rfl fun j _ ↦ by rw [← integral_mul_const, ← integral_const_mul])
      (integral_finsetSum Finset.univ fun j _ ↦ ((h i j).mul_const (x j)).const_mul (x i)).symm
  exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ h1 i)
    (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((h i j).mul_const (x j)).const_mul (x i)).symm

private theorem isSymm_integral_of_forall {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hSymm : ∀ m, (F m).IsSymm) :
    (∫ m, F m ∂ν).IsSymm := by
  by_cases h : ∀ i j, Integrable (fun m ↦ F m i j) ν
  · ext i j
    rw [Matrix.transpose_apply, matrix_integral_apply h j i, matrix_integral_apply h i j]
    exact integral_congr_ae (Filter.Eventually.of_forall fun m ↦ (hSymm m).apply i j)
  · have hnot : ¬ @Integrable _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ F ν :=
      fun hF ↦ h fun i j ↦ entry_integrable_of_matrix_integrable hF i j
    rw [@integral_undef _ (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusNormedSpace _ ν F hnot]
    exact Matrix.isSymm_zero

private theorem posSemidef_integral_of_forall {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hPSD : ∀ m, (F m).PosSemidef) :
    (∫ m, F m ∂ν).PosSemidef := by
  by_cases h : ∀ i j, Integrable (fun m ↦ F m i j) ν
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_integral_of_forall ν fun m ↦ Matrix.isHermitian_iff_isSymm.mp (hPSD m).1))
      fun x ↦ ?_
    simp only [star_trivial]
    rw [matrix_integral_dotProduct_mulVec h x]
    exact integral_nonneg fun m ↦ (by simpa only [star_trivial] using
      (hPSD m).dotProduct_mulVec_nonneg x : (0 : ℝ) ≤ dotProduct x ((F m).mulVec x))
  · have hnot : ¬ @Integrable _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ F ν :=
      fun hF ↦ h fun i j ↦ entry_integrable_of_matrix_integrable hF i j
    rw [@integral_undef _ (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusNormedSpace _ ν F hnot]
    exact Matrix.PosSemidef.zero

/-- Symmetry of `activeSubspaceMatrix ν q`. -/
theorem isSymm_activeSubspaceMatrix (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    (activeSubspaceMatrix ν q).IsSymm :=
  activeSubspaceMatrix_def ν q ▸ isSymm_integral_of_forall ν fun m ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `activeSubspaceMatrix ν q`. -/
theorem posSemidef_activeSubspaceMatrix (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    (activeSubspaceMatrix ν q).PosSemidef :=
  activeSubspaceMatrix_def ν q ▸ posSemidef_integral_of_forall ν fun m ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self (paramJacobian q m)

/-- Symmetry of `outputSubspaceMatrix ν q`. -/
theorem isSymm_outputSubspaceMatrix (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    (outputSubspaceMatrix ν q).IsSymm :=
  outputSubspaceMatrix_def ν q ▸ isSymm_integral_of_forall ν fun m ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `outputSubspaceMatrix ν q`. -/
theorem posSemidef_outputSubspaceMatrix (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    (outputSubspaceMatrix ν q).PosSemidef :=
  outputSubspaceMatrix_def ν q ▸ posSemidef_integral_of_forall ν fun m ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose (paramJacobian q m)

private theorem integrable_entry_gram {m n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {A : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin m) (Fin n) ℝ}
    (hAm : AEStronglyMeasurable A ν) (hAi : Integrable (fun x ↦ ‖A x‖ ^ 2) ν)
    (i j : Fin n) : Integrable (fun x ↦ ((A x)ᵀ * A x) i j) ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ((A x)ᵀ * A x) i j) ν := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      ((continuous_apply_apply k i).comp_aestronglyMeasurable hAm).mul
        ((continuous_apply_apply k j).comp_aestronglyMeasurable hAm)
  refine hAi.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  have habs : |∑ k : Fin m, (A x)ᵀ i k * A x k j| ≤ ∑ k : Fin m, |A x k i| * |A x k j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ by rw [Matrix.transpose_apply, abs_mul])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ |A x k i|) (fun k ↦ |A x k j|)
  have hi : (∑ k : Fin m, |A x k i| ^ 2) ≤ ‖A x‖ ^ 2 := by
    simp_rw [sq_abs]
    rw [Matrix.frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
    exact Finset.single_le_sum (f := fun b : Fin n ↦ ∑ a : Fin m, A x a b ^ 2)
      (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hj : (∑ k : Fin m, |A x k j| ^ 2) ≤ ‖A x‖ ^ 2 := by
    simp_rw [sq_abs]
    rw [Matrix.frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
    exact Finset.single_le_sum (f := fun b : Fin n ↦ ∑ a : Fin m, A x a b ^ 2)
      (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsq : (∑ k : Fin m, |A x k i| * |A x k j|) ^ 2 ≤ (‖A x‖ ^ 2) ^ 2 := by
    rw [sq (‖A x‖ ^ 2)]
    exact hcs.trans (mul_le_mul hi hj (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
  exact habs.trans
    ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (sq_nonneg _)).mp hsq)

private theorem mulVec_integral_gram_eq_zero_iff {m n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {A : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin m) (Fin n) ℝ}
    (hAm : AEStronglyMeasurable A ν) (hAi : Integrable (fun x ↦ ‖A x‖ ^ 2) ν)
    (x : Fin n → ℝ) :
    (∫ z, (A z)ᵀ * A z ∂ν).mulVec x = 0 ↔ ∀ᵐ z ∂ν, (A z).mulVec x = 0 := by
  have hint := integrable_entry_gram hAm hAi
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hquad : ∫ z, dotProduct x (((A z)ᵀ * A z).mulVec x) ∂ν = 0 := by
      rw [← matrix_integral_dotProduct_mulVec hint x, hx, dotProduct_zero]
    have hdot_eq : ∀ z, dotProduct x (((A z)ᵀ * A z).mulVec x) =
        dotProduct ((A z).mulVec x) ((A z).mulVec x) := fun z ↦ by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hq_int : Integrable (fun z ↦ dotProduct x (((A z)ᵀ * A z).mulVec x)) ν := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ((hint i j).mul_const (x j)).const_mul (x i)
    have hae := (integral_eq_zero_iff_of_nonneg (fun z ↦ (by
      rw [hdot_eq]; simpa only [star_trivial] using dotProduct_self_star_nonneg ((A z).mulVec x) :
      (0 : ℝ) ≤ dotProduct x (((A z)ᵀ * A z).mulVec x))) hq_int).mp hquad
    filter_upwards [hae] with z hz
    exact dotProduct_self_eq_zero.mp (hdot_eq z ▸ hz)
  · ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp_rw [matrix_integral_apply hint i, ← integral_mul_const]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const (x j)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hx] with z hz
    have hi : (((A z)ᵀ * A z).mulVec x) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, Pi.zero_apply]
    change ∑ j, ((A z)ᵀ * A z) i j * x j = 0
    exact hi

/-- For `q` in `MemBochnerH1 ν q`, the trace of `activeSubspaceMatrix ν q` equals
`bochnerH1Seminorm ν q ^ 2`. -/
theorem trace_activeSubspaceMatrix_eq_bochnerH1Seminorm_sq
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) :
    (activeSubspaceMatrix ν q).trace = bochnerH1Seminorm ν q ^ 2 := by
  have hint := integrable_entry_gram hq.aestronglyMeasurable hq.integrable_paramJacobian_norm_sq
  rw [activeSubspaceMatrix_def, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ matrix_integral_apply hint i i,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint i i, bochnerH1Seminorm_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun m ↦
    (frobenius_norm_sq_eq_trace_transpose_mul (paramJacobian q m)).symm)

/-- For `q` in `MemBochnerH1 ν q`, the trace of `outputSubspaceMatrix ν q` equals
`bochnerH1Seminorm ν q ^ 2`. -/
theorem trace_outputSubspaceMatrix_eq_bochnerH1Seminorm_sq
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) :
    (outputSubspaceMatrix ν q).trace = bochnerH1Seminorm ν q ^ 2 := by
  have hTm : AEStronglyMeasurable (fun m ↦ (paramJacobian q m)ᵀ) ν :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable hq.aestronglyMeasurable
  have hTi : Integrable (fun m ↦ ‖(paramJacobian q m)ᵀ‖ ^ 2) ν := by
    simp_rw [Matrix.frobenius_norm_transpose]; exact hq.integrable_paramJacobian_norm_sq
  have hint := integrable_entry_gram hTm hTi
  simp only [Matrix.transpose_transpose] at hint
  rw [outputSubspaceMatrix_def, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ matrix_integral_apply hint i i,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint i i, bochnerH1Seminorm_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun m ↦
    (frobenius_norm_sq_eq_trace_mul_transpose (paramJacobian q m)).symm)

/-- Nullspace characterization of `activeSubspaceMatrix ν q` under `hq : MemBochnerH1 ν q`:
`(activeSubspaceMatrix ν q).mulVec x = 0` holds if and only if `(paramJacobian q m).mulVec x = 0`
for `ν`-almost every `m`. -/
theorem mulVec_activeSubspaceMatrix_eq_zero_iff {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) (x : Fin d_M → ℝ) :
    (activeSubspaceMatrix ν q).mulVec x = 0 ↔ ∀ᵐ m ∂ν, (paramJacobian q m).mulVec x = 0 :=
  mulVec_integral_gram_eq_zero_iff hq.aestronglyMeasurable hq.integrable_paramJacobian_norm_sq x

/-- Nullspace characterization of `outputSubspaceMatrix ν q` under `hq : MemBochnerH1 ν q`:
`(outputSubspaceMatrix ν q).mulVec y = 0` holds if and only if `(paramJacobian q m)ᵀ.mulVec y = 0`
for `ν`-almost every `m`. -/
theorem mulVec_outputSubspaceMatrix_eq_zero_iff {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) (y : Fin d_Q → ℝ) :
    (outputSubspaceMatrix ν q).mulVec y = 0 ↔ ∀ᵐ m ∂ν, (paramJacobian q m)ᵀ.mulVec y = 0 := by
  have hTm : AEStronglyMeasurable (fun m ↦ (paramJacobian q m)ᵀ) ν :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable hq.aestronglyMeasurable
  have hTi : Integrable (fun m ↦ ‖(paramJacobian q m)ᵀ‖ ^ 2) ν := by
    simp_rw [Matrix.frobenius_norm_transpose]; exact hq.integrable_paramJacobian_norm_sq
  have h := mulVec_integral_gram_eq_zero_iff hTm hTi y
  simp only [Matrix.transpose_transpose] at h
  exact h

end SubspaceMatrices

end Papers.arxiv_2206_10745

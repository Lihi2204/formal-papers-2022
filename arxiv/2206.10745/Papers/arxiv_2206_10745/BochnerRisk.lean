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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Topology.Instances.Matrix

/-!
# Parametric Jacobians, Discrete Bochner Risk, and Implicit State Differentiation

This module develops the foundational parametric derivative calculus, discrete Bochner function
spaces $L^2_\nu$ and $H^1_\nu$, derivative-informed expected and empirical risk functionals, and
state-constrained implicit Jacobian identities for Thomas O'Leary-Roseberry, Peng Chen, Umberto
Villa, and Omar Ghattas, *Derivative-Informed Neural Operator: An Efficient Framework for
High-Dimensional Parametric Derivative Learning* (`arXiv:2206.10745v2`).

Given finite-dimensional discretized parameter, state, and quantity-of-interest spaces modeled on
canonical Euclidean spaces `EuclideanSpace ℝ (Fin d_M)`, `EuclideanSpace ℝ (Fin d_U)`, and
`EuclideanSpace ℝ (Fin d_Q)`, we represent the parametric Jacobian $\nabla q(m) \in
\mathbb{R}^{d_Q \times d_M}$ as the matrix of the Fréchet derivative `fderiv ℝ q m` in the
standard orthonormal bases, equipped with the Frobenius norm from `Matrix.Norms.Frobenius`.

## Main declarations

* **Parametric Jacobian calculus**: `paramJacobian`, `paramJacobian_def`, `paramJacobian_apply`,
  `toEuclideanLin_paramJacobian`, `toEuclideanLin_transpose_paramJacobian`,
  `mulVec_paramJacobian`, `frobenius_norm_paramJacobian`,
  `opNorm_fderiv_le_frobenius_paramJacobian`, `paramJacobian_zero`, `paramJacobian_const`,
  `paramJacobian_id`, `paramJacobian_add`, `paramJacobian_sub`, `paramJacobian_neg`,
  `paramJacobian_smul`, `paramJacobian_add_const`, `paramJacobian_sub_const`,
  `paramJacobian_linear`, `paramJacobian_affine`, `paramJacobian_toEuclideanLin`,
  `paramJacobian_comp`, `continuous_paramJacobian`, `aestronglyMeasurable_paramJacobian`.
* **Discrete Bochner spaces $L^2_\nu$ and $H^1_\nu$**: `bochnerL2Norm`, `bochnerH1Seminorm`,
  `bochnerH1Norm`, `MemBochnerL2`, `MemBochnerH1`, `memBochnerL2_iff_integrable_norm_sq`,
  `MemBochnerH1.memBochnerL2`, `bochnerH1Norm_sq_eq_add`, `bochnerL2Norm_le_bochnerH1Norm`,
  `bochnerH1Seminorm_le_bochnerH1Norm`, `MemBochnerH1.of_contDiff_bounded_jacobian`.
* **Expected and empirical DINO risk minimization**: `dinoExpectedRisk`, `dinoEmpiricalRisk`,
  `dinoExpectedRisk_nonneg`, `dinoExpectedRisk_self`, `dinoExpectedRisk_comm`,
  `dinoExpectedRisk_eq_half_bochnerH1Norm_sub_sq`, `dinoExpectedRisk_eq_zero_iff`,
  `isMinOn_dinoExpectedRisk_of_eq`, `dinoEmpiricalRisk_nonneg`, `dinoEmpiricalRisk_self`,
  `dinoEmpiricalRisk_comm`, `dinoEmpiricalRisk_eq_zero_iff`, `isMinOn_dinoEmpiricalRisk_of_eq`,
  `integral_dinoEmpiricalRisk_eq_dinoExpectedRisk`.
* **State-constrained implicit Jacobian and matrix-free reduced actions**:
  `paramJacobian_implicit_state_solution`, `paramJacobian_implicit_state`,
  `rightReducedJacobian_via_forward_solves`, `reducedJacobian_via_forward_solves`,
  `leftReducedJacobian_via_adjoint_solves`, `reducedJacobian_via_adjoint_solves`.

## Source correspondence

* Section 1, Eq. (1) (`\label{eq:state}`) and Section 2.1, Eq. (5) (`\label{eq:implicit_jacobian}`):
  `paramJacobian_implicit_state_solution`, `paramJacobian_implicit_state`.
* Section 2, Eq. (2): `bochnerL2Norm`, `bochnerH1Seminorm`, `bochnerH1Norm`, `MemBochnerL2`,
  `MemBochnerH1`, `bochnerH1Norm_sq_eq_add`.
* Section 2, Eq. (3) (`\label{h1_exp_risk}`): `dinoExpectedRisk`,
  `dinoExpectedRisk_eq_half_bochnerH1Norm_sub_sq`, `dinoExpectedRisk_eq_zero_iff`,
  `isMinOn_dinoExpectedRisk_of_eq`.
* Section 2, Eq. (4) (`\label{h1_emp_risk}`): `dinoEmpiricalRisk`,
  `dinoEmpiricalRisk_eq_zero_iff`, `isMinOn_dinoEmpiricalRisk_of_eq`,
  `integral_dinoEmpiricalRisk_eq_dinoExpectedRisk`.
* Appendix A, Algorithm 1 (`\label{alg:data_gen}`):
  `rightReducedJacobian_via_forward_solves`, `reducedJacobian_via_forward_solves`,
  `leftReducedJacobian_via_adjoint_solves`, `reducedJacobian_via_adjoint_solves`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10745

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Parametric Jacobian Calculus -/

section ParamJacobian

variable {d_M d_Q : ℕ}

/-- The parametric Jacobian matrix $\nabla q(m) \in \mathbb{R}^{d_Q \times d_M}$ of a map
`q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)` at `m`, defined as the matrix of
`(fderiv ℝ q m).toLinearMap` in the standard orthonormal bases of `EuclideanSpace ℝ (Fin d_M)` and
`EuclideanSpace ℝ (Fin d_Q)`. -/
def paramJacobian (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : Matrix (Fin d_Q) (Fin d_M) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d_M) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d_Q) ℝ).toBasis (fderiv ℝ q m).toLinearMap

/-- Definitional unfolding of `paramJacobian` as `LinearMap.toMatrix` in the standard orthonormal
bases of `EuclideanSpace`. -/
theorem paramJacobian_def (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian q m =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d_M) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d_Q) ℝ).toBasis (fderiv ℝ q m).toLinearMap := by rfl

/-- Entry `(i, j)` of `paramJacobian q m` is the `i`-th Euclidean coordinate of the directional
derivative of `q` at `m` along the `j`-th standard basis vector `EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem paramJacobian_apply (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) (i : Fin d_Q) (j : Fin d_M) :
    paramJacobian q m i j = (fderiv ℝ q m (EuclideanSpace.single j 1)).ofLp i := by
  simp [paramJacobian_def, LinearMap.toMatrix_apply]

/-- `Matrix.toEuclideanLin` converts `paramJacobian q m` back into the underlying linear map of
`fderiv ℝ q m`. -/
@[simp, grind =]
theorem toEuclideanLin_paramJacobian (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    Matrix.toEuclideanLin (paramJacobian q m) = (fderiv ℝ q m).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, paramJacobian_def, Matrix.toLin_toMatrix]

/-- `Matrix.toEuclideanLin` sends the transpose `(paramJacobian q m)ᵀ` to the Hilbert-space adjoint
of `(fderiv ℝ q m).toLinearMap`. -/
theorem toEuclideanLin_transpose_paramJacobian
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    Matrix.toEuclideanLin (paramJacobian q m)ᵀ =
      LinearMap.adjoint (fderiv ℝ q m).toLinearMap := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_paramJacobian]

/-- Multiplying `paramJacobian q m` by the coordinate vector `v.ofLp` computes the coordinates of
`fderiv ℝ q m v`. -/
@[simp, grind =]
theorem mulVec_paramJacobian (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m v : EuclideanSpace ℝ (Fin d_M)) :
    (paramJacobian q m).mulVec v.ofLp = (fderiv ℝ q m v).ofLp :=
  congrArg WithLp.ofLp (DFunLike.congr_fun (toEuclideanLin_paramJacobian q m) v)

/-- Evaluating `Matrix.toEuclideanLin (paramJacobian q m)` at `v` recovers `fderiv ℝ q m v`. -/
theorem toEuclideanLin_paramJacobian_apply
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m v : EuclideanSpace ℝ (Fin d_M)) :
    Matrix.toEuclideanLin (paramJacobian q m) v = fderiv ℝ q m v := by
  rw [toEuclideanLin_paramJacobian]; rfl

/-- The Frobenius norm of `paramJacobian q m` equals the unitarily invariant Frobenius
(Hilbert–Schmidt) seminorm of `(fderiv ℝ q m).toLinearMap`. -/
theorem frobenius_norm_paramJacobian (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    ‖paramJacobian q m‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin d_M)) (EuclideanSpace ℝ (Fin d_Q))
        (fderiv ℝ q m).toLinearMap := by
  rw [paramJacobian_def, LinearMap.frobenius_norm_toMatrix]

/-- The operator norm of the Fréchet derivative `fderiv ℝ q m` is bounded above by the Frobenius
norm of `paramJacobian q m`. -/
theorem opNorm_fderiv_le_frobenius_paramJacobian
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    ‖fderiv ℝ q m‖ ≤ ‖paramJacobian q m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hsq : ‖fderiv ℝ q m v‖ ^ 2 ≤ ‖paramJacobian q m‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hv : ∀ i, (fderiv ℝ q m v).ofLp i = ((paramJacobian q m).mulVec v.ofLp) i := fun i ↦ by
      rw [mulVec_paramJacobian]
    simp_rw [hv, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ paramJacobian q m i j) (fun j ↦ v.ofLp j)
  nlinarith [norm_nonneg (fderiv ℝ q m v), norm_nonneg (paramJacobian q m), norm_nonneg v,
    mul_nonneg (norm_nonneg (paramJacobian q m)) (norm_nonneg v)]

@[simp, grind =]
theorem paramJacobian_zero (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) m = 0 := by
  ext i j; simp

@[simp]
theorem paramJacobian_const (c : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (fun _ : EuclideanSpace ℝ (Fin d_M) ↦ c) m = 0 := by ext i j; simp

@[simp, grind =]
theorem paramJacobian_function_const (c : EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (Function.const (EuclideanSpace ℝ (Fin d_M)) c) m = 0 := paramJacobian_const c m

/-- The parametric Jacobian of the identity map on `EuclideanSpace ℝ (Fin d)` is the identity
matrix. -/
@[simp, grind =]
theorem paramJacobian_id {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    paramJacobian (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) m = 1 := by
  rw [paramJacobian_def, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]

@[simp, grind =]
theorem paramJacobian_fun_id {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    paramJacobian (fun x : EuclideanSpace ℝ (Fin d) ↦ x) m = 1 := paramJacobian_id m

/-- Linearity of `paramJacobian` under addition of differentiable maps. -/
theorem paramJacobian_add {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)} (hq₁ : DifferentiableAt ℝ q₁ m)
    (hq₂ : DifferentiableAt ℝ q₂ m) :
    paramJacobian (q₁ + q₂) m = paramJacobian q₁ m + paramJacobian q₂ m := by
  rw [paramJacobian_def, paramJacobian_def, paramJacobian_def, fderiv_add hq₁ hq₂,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Linearity of `paramJacobian` under negation. -/
@[simp, grind =]
theorem paramJacobian_neg (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : paramJacobian (-q) m = -paramJacobian q m := by
  rw [paramJacobian_def, paramJacobian_def, fderiv_neg, ContinuousLinearMap.toLinearMap_neg,
    map_neg]

/-- Linearity of `paramJacobian` under subtraction of differentiable maps. -/
theorem paramJacobian_sub {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)} (hq₁ : DifferentiableAt ℝ q₁ m)
    (hq₂ : DifferentiableAt ℝ q₂ m) :
    paramJacobian (q₁ - q₂) m = paramJacobian q₁ m - paramJacobian q₂ m := by
  rw [paramJacobian_def, paramJacobian_def, paramJacobian_def, fderiv_sub hq₁ hq₂,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- Linearity of `paramJacobian` under real scalar multiplication. -/
theorem paramJacobian_smul {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)} (c : ℝ) (hq : DifferentiableAt ℝ q m) :
    paramJacobian (c • q) m = c • paramJacobian q m := by
  rw [paramJacobian_def, paramJacobian_def, fderiv_const_smul hq c,
    ContinuousLinearMap.toLinearMap_smul, map_smul]

@[simp]
theorem paramJacobian_add_const (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (fun x ↦ q x + b) m = paramJacobian q m := by
  rw [paramJacobian_def, paramJacobian_def, fderiv_add_const]

@[simp]
theorem paramJacobian_sub_const (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (fun x ↦ q x - b) m = paramJacobian q m := by
  rw [paramJacobian_def, paramJacobian_def, fderiv_sub_const]

/-- The parametric Jacobian of `Matrix.toEuclideanLin A` at any point `m` is `A`. -/
@[simp, grind =]
theorem paramJacobian_toEuclideanLin (A : Matrix (Fin d_Q) (Fin d_M) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (⇑(Matrix.toEuclideanLin A)) m = A := by
  let L : EuclideanSpace ℝ (Fin d_M) →L[ℝ] EuclideanSpace ℝ (Fin d_Q) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hfun : (⇑(Matrix.toEuclideanLin A)) = ⇑L := rfl
  rw [hfun, paramJacobian_def, L.fderiv]
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d_M) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d_Q) ℝ).toBasis (Matrix.toEuclideanLin A) = A
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- The parametric Jacobian of `x ↦ WithLp.toLp 2 (A.mulVec x.ofLp)` at any point `m` is `A`. -/
@[simp]
theorem paramJacobian_toLp_mulVec (A : Matrix (Fin d_Q) (Fin d_M) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp)) m = A :=
  paramJacobian_toEuclideanLin A m

/-- The parametric Jacobian of the pure linear map
`x ↦ (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (A.mulVec x.ofLp)` at any point `m` is `A`. -/
theorem paramJacobian_linear (A : Matrix (Fin d_Q) (Fin d_M) ℝ) (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (fun x ↦ (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (A.mulVec x.ofLp)) m = A :=
  paramJacobian_toEuclideanLin A m

/-- The parametric Jacobian of the affine map
`x ↦ (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (A.mulVec x.ofLp) + b` at any point `m` is `A`. -/
theorem paramJacobian_affine (A : Matrix (Fin d_Q) (Fin d_M) ℝ) (b : EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    paramJacobian (fun x ↦ (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (A.mulVec x.ofLp) + b) m = A := by
  rw [paramJacobian_add_const, paramJacobian_linear]

/-- Matrix chain rule for parametric Jacobians:
$\nabla (g \circ f)(m) = \nabla g(f(m)) \, \nabla f(m)$. -/
theorem paramJacobian_comp {d₁ d₂ d₃ : ℕ}
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {g : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₃)} {m : EuclideanSpace ℝ (Fin d₁)}
    (hg : DifferentiableAt ℝ g (f m)) (hf : DifferentiableAt ℝ f m) :
    paramJacobian (g ∘ f) m = paramJacobian g (f m) * paramJacobian f m := by
  rw [paramJacobian_def, paramJacobian_def, paramJacobian_def, fderiv_comp m hg hf,
    ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin d₁) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d₂) ℝ).toBasis (EuclideanSpace.basisFun (Fin d₃) ℝ).toBasis]

/-- If `q` is $C^1$, then `paramJacobian q` is continuous. -/
theorem continuous_paramJacobian {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ContDiff ℝ 1 q) : Continuous (paramJacobian q) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [paramJacobian_apply]
  exact (PiLp.continuous_apply 2 _ i).comp
    ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- If `q` is $C^1$, then `paramJacobian q` is a.e. strongly measurable with respect to any
measure `ν` on `EuclideanSpace ℝ (Fin d_M)`. -/
theorem aestronglyMeasurable_paramJacobian
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (hq : ContDiff ℝ 1 q) :
    AEStronglyMeasurable (paramJacobian q) ν := (continuous_paramJacobian hq).aestronglyMeasurable

end ParamJacobian

/-! ### 2. Discrete Bochner Spaces $L^2_\nu$ and $H^1_\nu$ -/

section BochnerSpaces

variable {d_M d_Q : ℕ}

/-- The discrete Bochner $L^2_\nu$ norm $\sqrt{\int \|q(m)\|_2^2 \, d\nu(m)}$. -/
def bochnerL2Norm (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ := √(∫ m, ‖q m‖ ^ 2 ∂ν)

/-- The discrete Bochner $H^1_\nu$ seminorm $\sqrt{\int \|\nabla q(m)\|_F^2 \, d\nu(m)}$. -/
def bochnerH1Seminorm (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  √(∫ m, ‖paramJacobian q m‖ ^ 2 ∂ν)

/-- The discrete Bochner $H^1_\nu$ norm
$\sqrt{\int (\|q(m)\|_2^2 + \|\nabla q(m)\|_F^2) \, d\nu(m)}$. -/
def bochnerH1Norm (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  √(∫ m, (‖q m‖ ^ 2 + ‖paramJacobian q m‖ ^ 2) ∂ν)

/-- Membership in the discrete Bochner space $L^2_\nu = L^2(\mathbb{R}^{d_M}, \nu;
\mathbb{R}^{d_Q})$. -/
def MemBochnerL2 (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : Prop := MemLp q 2 ν

/-- Membership in the discrete Bochner space $H^1_\nu = H^1(\mathbb{R}^{d_M}, \nu;
\mathbb{R}^{d_Q})$ of $\nu$-square-integrable maps that are $\nu$-a.e. differentiable with
$\nu$-square-integrable Frobenius parametric Jacobian. -/
def MemBochnerH1 (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : Prop :=
  MemBochnerL2 ν q ∧ AEStronglyMeasurable (paramJacobian q) ν ∧
    Integrable (fun m ↦ ‖paramJacobian q m‖ ^ 2) ν ∧ (∀ᵐ m ∂ν, DifferentiableAt ℝ q m)

theorem bochnerL2Norm_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    bochnerL2Norm ν q = √(∫ m, ‖q m‖ ^ 2 ∂ν) := by rfl

theorem bochnerH1Seminorm_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    bochnerH1Seminorm ν q = √(∫ m, ‖paramJacobian q m‖ ^ 2 ∂ν) := by rfl

theorem bochnerH1Norm_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    bochnerH1Norm ν q = √(∫ m, (‖q m‖ ^ 2 + ‖paramJacobian q m‖ ^ 2) ∂ν) := by rfl

theorem memBochnerL2_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    MemBochnerL2 ν q ↔ MemLp q 2 ν := by rfl

@[simp, grind =]
theorem memBochnerL2_iff {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} :
    MemBochnerL2 ν q ↔ MemLp q 2 ν := by rfl

theorem memBochnerH1_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    MemBochnerH1 ν q ↔ MemBochnerL2 ν q ∧ AEStronglyMeasurable (paramJacobian q) ν ∧
      Integrable (fun m ↦ ‖paramJacobian q m‖ ^ 2) ν ∧ (∀ᵐ m ∂ν, DifferentiableAt ℝ q m) := by rfl

theorem memBochnerH1_iff {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} :
    MemBochnerH1 ν q ↔ MemBochnerL2 ν q ∧ AEStronglyMeasurable (paramJacobian q) ν ∧
      Integrable (fun m ↦ ‖paramJacobian q m‖ ^ 2) ν ∧ (∀ᵐ m ∂ν, DifferentiableAt ℝ q m) := by rfl

/-- Characterization of `MemBochnerL2 ν q` via a.e. strong measurability and integrability of the
squared Euclidean norm `m ↦ ‖q m‖ ^ 2`. -/
theorem memBochnerL2_iff_integrable_norm_sq {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} :
    MemBochnerL2 ν q ↔ AEStronglyMeasurable q ν ∧ Integrable (fun m ↦ ‖q m‖ ^ 2) ν := by
  rw [memBochnerL2_iff]
  exact ⟨fun h ↦ ⟨h.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h⟩,
    fun ⟨hqm, hqi⟩ ↦ (memLp_two_iff_integrable_sq_norm hqm).mpr hqi⟩

/-- Every map in `MemBochnerL2 ν q` is a.e. strongly measurable. -/
theorem MemBochnerL2.aestronglyMeasurable {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerL2 ν q) :
    AEStronglyMeasurable q ν := (memBochnerL2_iff.mp hq).aestronglyMeasurable

/-- Every map in `MemBochnerL2 ν q` has $\nu$-integrable squared Euclidean norm. -/
theorem MemBochnerL2.integrable_norm_sq {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerL2 ν q) :
    Integrable (fun m ↦ ‖q m‖ ^ 2) ν := (memBochnerL2_iff_integrable_norm_sq.mp hq).2

/-- Almost-everywhere congruence for `MemBochnerL2`. -/
theorem MemBochnerL2.congr_ae {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq₁ : MemBochnerL2 ν q₁) (h : q₁ =ᵐ[ν] q₂) : MemBochnerL2 ν q₂ :=
  memBochnerL2_iff.mpr ((memBochnerL2_iff.mp hq₁).ae_eq h)

/-- Inclusion $H^1_\nu \subseteq L^2_\nu$: every map in `MemBochnerH1 ν q` belongs to
`MemBochnerL2 ν q`. -/
theorem MemBochnerH1.memBochnerL2 {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q) :
    MemBochnerL2 ν q := hq.1

/-- Every map in `MemBochnerH1 ν q` has an a.e. strongly measurable parametric Jacobian. -/
theorem MemBochnerH1.aestronglyMeasurable {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q) :
    AEStronglyMeasurable (paramJacobian q) ν := hq.2.1

/-- Every map in `MemBochnerH1 ν q` has $\nu$-integrable squared Frobenius parametric Jacobian. -/
theorem MemBochnerH1.integrable_paramJacobian_norm_sq {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q) :
    Integrable (fun m ↦ ‖paramJacobian q m‖ ^ 2) ν := hq.2.2.1

/-- Every map in `MemBochnerH1 ν q` is $\nu$-almost everywhere Fréchet differentiable. -/
theorem MemBochnerH1.ae_differentiableAt {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q) :
    ∀ᵐ m ∂ν, DifferentiableAt ℝ q m := hq.2.2.2

private theorem integrable_frobenius_norm_sq_of_ae_eq {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {A B : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin d_M) ℝ}
    (hB : Integrable (fun m ↦ ‖B m‖ ^ 2) ν) (hAB : A =ᵐ[ν] B) :
    Integrable (fun m ↦ ‖A m‖ ^ 2) ν :=
  hB.congr (by filter_upwards [hAB] with m hm; rw [hm])

private theorem integrable_frobenius_norm_sq_add {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {A B : EuclideanSpace ℝ (Fin d_M) → Matrix (Fin d_Q) (Fin d_M) ℝ}
    (hAm : AEStronglyMeasurable A ν) (hBm : AEStronglyMeasurable B ν)
    (hAi : Integrable (fun m ↦ ‖A m‖ ^ 2) ν) (hBi : Integrable (fun m ↦ ‖B m‖ ^ 2) ν) :
    Integrable (fun m ↦ ‖A m + B m‖ ^ 2) ν := by
  refine (hAi.const_mul 2 |>.add (hBi.const_mul 2)).mono' (((hAm.add hBm).norm).pow 2)
    (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have hsq : ‖A m + B m‖ ^ 2 ≤ (‖A m‖ + ‖B m‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A m) (B m)) 2
  nlinarith [sq_nonneg (‖A m‖ - ‖B m‖)]

/-- The zero map belongs to `MemBochnerL2 ν` for any measure `ν`. -/
theorem memBochnerL2_zero (ν : Measure (EuclideanSpace ℝ (Fin d_M))) :
    MemBochnerL2 ν (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :=
  memBochnerL2_iff.mpr MemLp.zero

/-- Any constant map belongs to `MemBochnerL2 ν` when `ν` is a finite measure. -/
theorem memBochnerL2_const (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsFiniteMeasure ν]
    (c : EuclideanSpace ℝ (Fin d_Q)) : MemBochnerL2 ν (fun _ ↦ c) :=
  memBochnerL2_iff.mpr (memLp_const c)

/-- Closure of `MemBochnerL2` under addition. -/
theorem MemBochnerL2.add {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq₁ : MemBochnerL2 ν q₁) (hq₂ : MemBochnerL2 ν q₂) : MemBochnerL2 ν (q₁ + q₂) :=
  memBochnerL2_iff.mpr ((memBochnerL2_iff.mp hq₁).add (memBochnerL2_iff.mp hq₂))

/-- Closure of `MemBochnerL2` under negation. -/
theorem MemBochnerL2.neg {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerL2 ν q) : MemBochnerL2 ν (-q) :=
  memBochnerL2_iff.mpr (memBochnerL2_iff.mp hq).neg

/-- Closure of `MemBochnerL2` under subtraction. -/
theorem MemBochnerL2.sub {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq₁ : MemBochnerL2 ν q₁) (hq₂ : MemBochnerL2 ν q₂) : MemBochnerL2 ν (q₁ - q₂) :=
  memBochnerL2_iff.mpr ((memBochnerL2_iff.mp hq₁).sub (memBochnerL2_iff.mp hq₂))

/-- Closure of `MemBochnerL2` under real scalar multiplication. -/
theorem MemBochnerL2.smul {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (c : ℝ) (hq : MemBochnerL2 ν q) : MemBochnerL2 ν (c • q) :=
  memBochnerL2_iff.mpr ((memBochnerL2_iff.mp hq).const_smul c)

@[simp]
theorem memBochnerH1_zero (ν : Measure (EuclideanSpace ℝ (Fin d_M))) :
    MemBochnerH1 ν (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) := by
  refine ⟨memBochnerL2_zero ν, ?_, by simp,
    Filter.Eventually.of_forall fun _ ↦ differentiableAt_const (0 : EuclideanSpace ℝ (Fin d_Q))⟩
  have h0 : paramJacobian (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) = 0 := by
    ext m i j; simp
  rw [h0]; exact aestronglyMeasurable_zero

/-- Any constant map belongs to `MemBochnerH1 ν` when `ν` is a finite measure. -/
theorem memBochnerH1_const (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsFiniteMeasure ν]
    (c : EuclideanSpace ℝ (Fin d_Q)) : MemBochnerH1 ν (fun _ ↦ c) := by
  refine ⟨memBochnerL2_const ν c, ?_, by simp,
    Filter.Eventually.of_forall fun _ ↦ differentiableAt_const c⟩
  have hc : paramJacobian (fun _ : EuclideanSpace ℝ (Fin d_M) ↦ c) = 0 := by ext m i j; simp
  rw [hc]; exact aestronglyMeasurable_zero

/-- Closure of `MemBochnerH1` under addition. -/
theorem MemBochnerH1.add {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq₁ : MemBochnerH1 ν q₁) (hq₂ : MemBochnerH1 ν q₂) : MemBochnerH1 ν (q₁ + q₂) := by
  have hae_diff := hq₁.ae_differentiableAt.and hq₂.ae_differentiableAt
  have hae_jac : paramJacobian (q₁ + q₂) =ᵐ[ν] paramJacobian q₁ + paramJacobian q₂ := by
    filter_upwards [hae_diff] with m ⟨hd₁, hd₂⟩; exact paramJacobian_add hd₁ hd₂
  have hmeas := (hq₁.aestronglyMeasurable.add hq₂.aestronglyMeasurable).congr hae_jac.symm
  have hint := integrable_frobenius_norm_sq_add hq₁.aestronglyMeasurable hq₂.aestronglyMeasurable
    hq₁.integrable_paramJacobian_norm_sq hq₂.integrable_paramJacobian_norm_sq
  refine ⟨hq₁.memBochnerL2.add hq₂.memBochnerL2, hmeas,
    integrable_frobenius_norm_sq_of_ae_eq hint hae_jac, ?_⟩
  filter_upwards [hae_diff] with m ⟨hd₁, hd₂⟩; exact hd₁.add hd₂

/-- Closure of `MemBochnerH1` under negation. -/
theorem MemBochnerH1.neg {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) : MemBochnerH1 ν (-q) := by
  have heq : paramJacobian (-q) = -paramJacobian q := funext (paramJacobian_neg q)
  refine ⟨hq.memBochnerL2.neg, heq ▸ hq.aestronglyMeasurable.neg, ?_, ?_⟩
  · simp_rw [paramJacobian_neg, norm_neg]; exact hq.integrable_paramJacobian_norm_sq
  · filter_upwards [hq.ae_differentiableAt] with m hd; exact hd.neg

/-- Closure of `MemBochnerH1` under subtraction. -/
theorem MemBochnerH1.sub {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq₁ : MemBochnerH1 ν q₁) (hq₂ : MemBochnerH1 ν q₂) : MemBochnerH1 ν (q₁ - q₂) := by
  simpa only [sub_eq_add_neg] using hq₁.add hq₂.neg

/-- Closure of `MemBochnerH1` under real scalar multiplication. -/
theorem MemBochnerH1.smul {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (c : ℝ) (hq : MemBochnerH1 ν q) : MemBochnerH1 ν (c • q) := by
  have hae_jac : paramJacobian (c • q) =ᵐ[ν] c • paramJacobian q := by
    filter_upwards [hq.ae_differentiableAt] with m hd; exact paramJacobian_smul c hd
  have hmeas := (hq.aestronglyMeasurable.const_smul c).congr hae_jac.symm
  have hint : Integrable (fun m ↦ ‖c • paramJacobian q m‖ ^ 2) ν := by
    have hnorm : (fun m ↦ ‖c • paramJacobian q m‖ ^ 2) = fun m ↦ c ^ 2 * ‖paramJacobian q m‖ ^ 2 :=
      funext fun m ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact hnorm ▸ hq.integrable_paramJacobian_norm_sq.const_mul (c ^ 2)
  refine ⟨hq.memBochnerL2.smul c, hmeas, integrable_frobenius_norm_sq_of_ae_eq hint hae_jac, ?_⟩
  filter_upwards [hq.ae_differentiableAt] with m hd; exact hd.const_smul c

/-- Nonnegativity of `bochnerL2Norm`. -/
theorem bochnerL2Norm_nonneg (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : 0 ≤ bochnerL2Norm ν q :=
  bochnerL2Norm_def ν q ▸ Real.sqrt_nonneg _

/-- Nonnegativity of `bochnerH1Seminorm`. -/
theorem bochnerH1Seminorm_nonneg (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : 0 ≤ bochnerH1Seminorm ν q :=
  bochnerH1Seminorm_def ν q ▸ Real.sqrt_nonneg _

/-- Nonnegativity of `bochnerH1Norm`. -/
theorem bochnerH1Norm_nonneg (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : 0 ≤ bochnerH1Norm ν q :=
  bochnerH1Norm_def ν q ▸ Real.sqrt_nonneg _

@[simp, grind =]
theorem bochnerL2Norm_zero (ν : Measure (EuclideanSpace ℝ (Fin d_M))) :
    bochnerL2Norm ν (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) = 0 := by
  simp [bochnerL2Norm_def]

@[simp, grind =]
theorem bochnerH1Seminorm_zero (ν : Measure (EuclideanSpace ℝ (Fin d_M))) :
    bochnerH1Seminorm ν (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) = 0 := by
  simp [bochnerH1Seminorm_def]

@[simp]
theorem bochnerH1Seminorm_const (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (c : EuclideanSpace ℝ (Fin d_Q)) : bochnerH1Seminorm ν (fun _ ↦ c) = 0 := by
  simp [bochnerH1Seminorm_def]

@[simp, grind =]
theorem bochnerH1Norm_zero (ν : Measure (EuclideanSpace ℝ (Fin d_M))) :
    bochnerH1Norm ν (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) = 0 := by
  simp [bochnerH1Norm_def]

/-- Squared $L^2_\nu$ norm formula $\|q\|_{L^2_\nu}^2 = \int \|q(m)\|_2^2 \, d\nu(m)$. -/
theorem bochnerL2Norm_sq (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    bochnerL2Norm ν q ^ 2 = ∫ m, ‖q m‖ ^ 2 ∂ν :=
  bochnerL2Norm_def ν q ▸ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Squared $H^1_\nu$ seminorm formula $|q|_{H^1_\nu}^2 = \int \|\nabla q(m)\|_F^2 \, d\nu(m)$. -/
theorem bochnerH1Seminorm_sq (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    bochnerH1Seminorm ν q ^ 2 = ∫ m, ‖paramJacobian q m‖ ^ 2 ∂ν :=
  bochnerH1Seminorm_def ν q ▸ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Squared $H^1_\nu$ norm formula
$\|q\|_{H^1_\nu}^2 = \int (\|q(m)\|_2^2 + \|\nabla q(m)\|_F^2) \, d\nu(m)$. -/
theorem bochnerH1Norm_sq (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    bochnerH1Norm ν q ^ 2 = ∫ m, (‖q m‖ ^ 2 + ‖paramJacobian q m‖ ^ 2) ∂ν :=
  bochnerH1Norm_def ν q ▸
    Real.sq_sqrt (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Decomposition $\|q\|_{H^1_\nu}^2 = \|q\|_{L^2_\nu}^2 + |q|_{H^1_\nu}^2$ for any
`q` in `MemBochnerH1 ν q`. -/
theorem bochnerH1Norm_sq_eq_add {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q) :
    bochnerH1Norm ν q ^ 2 = bochnerL2Norm ν q ^ 2 + bochnerH1Seminorm ν q ^ 2 := by
  rw [bochnerH1Norm_sq, bochnerL2Norm_sq, bochnerH1Seminorm_sq,
    integral_add hq.memBochnerL2.integrable_norm_sq hq.integrable_paramJacobian_norm_sq]

/-- The $L^2_\nu$ norm is bounded above by the $H^1_\nu$ norm for any `q` in `MemBochnerH1 ν q`. -/
theorem bochnerL2Norm_le_bochnerH1Norm {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q) :
    bochnerL2Norm ν q ≤ bochnerH1Norm ν q := by
  have hsq : bochnerL2Norm ν q ^ 2 ≤ bochnerH1Norm ν q ^ 2 := by
    rw [bochnerH1Norm_sq_eq_add hq]; linarith [sq_nonneg (bochnerH1Seminorm ν q)]
  nlinarith [bochnerL2Norm_nonneg ν q, bochnerH1Norm_nonneg ν q]

/-- The $H^1_\nu$ seminorm is bounded above by the $H^1_\nu$ norm for any `q` in
`MemBochnerH1 ν q`. -/
theorem bochnerH1Seminorm_le_bochnerH1Norm {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q) :
    bochnerH1Seminorm ν q ≤ bochnerH1Norm ν q := by
  have hsq : bochnerH1Seminorm ν q ^ 2 ≤ bochnerH1Norm ν q ^ 2 := by
    rw [bochnerH1Norm_sq_eq_add hq]; linarith [sq_nonneg (bochnerL2Norm ν q)]
  nlinarith [bochnerH1Seminorm_nonneg ν q, bochnerH1Norm_nonneg ν q]

/-- Any $C^1$ map `q` with uniformly bounded Frobenius Jacobian belongs to `MemBochnerH1 ν q`
whenever `ν` is a finite measure with finite second moment $\int \|m\|^2 \, d\nu(m) < \infty$. -/
theorem MemBochnerH1.of_contDiff_bounded_jacobian
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))} [IsFiniteMeasure ν]
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hm : Integrable (fun m ↦ ‖m‖ ^ 2) ν) (hq : ContDiff ℝ 1 q)
    (hJ : ∃ C ≥ 0, ∀ m, ‖paramJacobian q m‖ ≤ C) : MemBochnerH1 ν q := by
  obtain ⟨C, _, hC⟩ := hJ
  have hdiff : Differentiable ℝ q := hq.differentiable one_ne_zero
  have hop : ∀ m, ‖fderiv ℝ q m‖ ≤ C := fun m ↦
    (opNorm_fderiv_le_frobenius_paramJacobian q m).trans (hC m)
  have hlip : ∀ m, ‖q m - q 0‖ ≤ C * ‖m‖ := fun m ↦ by
    simpa only [sub_zero] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hdiff x) (fun x _ ↦ hop x) (Set.mem_univ 0) (Set.mem_univ m)
  have hq_meas : AEStronglyMeasurable q ν := hq.continuous.aestronglyMeasurable
  have hq_int : Integrable (fun m ↦ ‖q m‖ ^ 2) ν := by
    refine ((integrable_const (2 * ‖q 0‖ ^ 2)).add (hm.const_mul (2 * C ^ 2))).mono'
      (hq_meas.norm.pow 2) (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hnorm : ‖q m‖ ≤ ‖q 0‖ + C * ‖m‖ :=
      (by abel_nf : ‖q m‖ = ‖q 0 + (q m - q 0)‖).trans_le
        ((norm_add_le _ _).trans (add_le_add_right (hlip m) _))
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖q 0‖ - C * ‖m‖)]
  have hJ_meas := aestronglyMeasurable_paramJacobian ν hq
  have hJ_int : Integrable (fun m ↦ ‖paramJacobian q m‖ ^ 2) ν :=
    (integrable_const (C ^ 2)).mono' (hJ_meas.norm.pow 2) (Filter.Eventually.of_forall fun m ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC m) 2)
  exact ⟨memBochnerL2_iff_integrable_norm_sq.mpr ⟨hq_meas, hq_int⟩, hJ_meas, hJ_int,
    Filter.Eventually.of_forall hdiff⟩

end BochnerSpaces

/-! ### 3. Expected and Empirical DINO Risk Minimization -/

section DinoRisk

variable {d_M d_Q : ℕ}

/-- The derivative-informed expected risk functional
$\frac{1}{2} \int (\|q(m) - f(m)\|_2^2 + \|\nabla q(m) - \nabla f(m)\|_F^2) \, d\nu(m)$. -/
def dinoExpectedRisk (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  (1 / 2 : ℝ) * ∫ m, (‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2) ∂ν

/-- The derivative-informed empirical risk functional
$\frac{1}{2N} \sum_{i=1}^N (\|q(m_i) - f(m_i)\|_2^2 + \|\nabla q(m_i) - \nabla f(m_i)\|_F^2)$
over `N` parameter samples. -/
def dinoEmpiricalRisk {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  (1 / (2 * (N : ℝ))) *
    ∑ i : Fin N, (‖q (samples i) - f (samples i)‖ ^ 2 +
      ‖paramJacobian q (samples i) - paramJacobian f (samples i)‖ ^ 2)

theorem dinoExpectedRisk_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dinoExpectedRisk ν q f =
      (1 / 2 : ℝ) * ∫ m, (‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2) ∂ν := by
  rfl

theorem dinoEmpiricalRisk_def {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dinoEmpiricalRisk samples q f =
      (1 / (2 * (N : ℝ))) *
        ∑ i : Fin N, (‖q (samples i) - f (samples i)‖ ^ 2 +
          ‖paramJacobian q (samples i) - paramJacobian f (samples i)‖ ^ 2) := by rfl

/-- Nonnegativity of `dinoExpectedRisk`. -/
theorem dinoExpectedRisk_nonneg (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : 0 ≤ dinoExpectedRisk ν q f :=
  dinoExpectedRisk_def ν q f ▸
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp, grind =]
theorem dinoExpectedRisk_self (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : dinoExpectedRisk ν q q = 0 := by
  simp [dinoExpectedRisk_def]

/-- Symmetry of `dinoExpectedRisk` in the target map `q` and surrogate `f`. -/
theorem dinoExpectedRisk_comm (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dinoExpectedRisk ν q f = dinoExpectedRisk ν f q := by
  simp_rw [dinoExpectedRisk_def, norm_sub_rev (q _) (f _),
    norm_sub_rev (paramJacobian q _) (paramJacobian f _)]

/-- Integrability of the pointwise `H^1` squared-error integrand for maps in `MemBochnerH1`. -/
theorem integrable_dinoExpectedRisk_integrand {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    Integrable (fun m ↦ ‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2) ν := by
  have hsub_jac : Integrable (fun m ↦ ‖paramJacobian q m + (-paramJacobian f m)‖ ^ 2) ν :=
    integrable_frobenius_norm_sq_add hq.aestronglyMeasurable hf.aestronglyMeasurable.neg
      hq.integrable_paramJacobian_norm_sq
      (by simp_rw [norm_neg]; exact hf.integrable_paramJacobian_norm_sq)
  simp_rw [← sub_eq_add_neg] at hsub_jac
  exact (hq.memBochnerL2.sub hf.memBochnerL2).integrable_norm_sq.add hsub_jac

/-- For `q` and `f` in `MemBochnerH1 ν`, `dinoExpectedRisk ν q f` equals
$\frac{1}{2} \|q - f\|_{H^1_\nu}^2$. -/
theorem dinoExpectedRisk_eq_half_bochnerH1Norm_sub_sq {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    dinoExpectedRisk ν q f = (1 / 2 : ℝ) * bochnerH1Norm ν (q - f) ^ 2 := by
  rw [dinoExpectedRisk_def, bochnerH1Norm_sq]; congr 1; refine integral_congr_ae ?_
  filter_upwards [hq.ae_differentiableAt, hf.ae_differentiableAt] with m hqm hfm
  rw [Pi.sub_apply, paramJacobian_sub hqm hfm]

/-- For `q` and `f` in `MemBochnerH1 ν`, `dinoExpectedRisk ν q f = 0` if and only if `q =ᵐ[ν] f`
and `paramJacobian q =ᵐ[ν] paramJacobian f`. -/
theorem dinoExpectedRisk_eq_zero_iff {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    dinoExpectedRisk ν q f = 0 ↔
      q =ᵐ[ν] f ∧ paramJacobian q =ᵐ[ν] paramJacobian f := by
  rw [dinoExpectedRisk_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    integral_eq_zero_iff_of_nonneg (fun m ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (integrable_dinoExpectedRisk_integrand hq hf)]
  have hpt : ∀ m, ‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2 = 0 ↔
      q m = f m ∧ paramJacobian q m = paramJacobian f m := fun m ↦
    ⟨fun h ↦ ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg ‖q m - f m‖, sq_nonneg ‖paramJacobian q m - paramJacobian f m‖]))),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg ‖q m - f m‖,
          sq_nonneg ‖paramJacobian q m - paramJacobian f m‖])))⟩,
      fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  simp_rw [Filter.EventuallyEq, Pi.zero_apply, hpt, Filter.eventually_and]

/-- Nonnegativity of `dinoEmpiricalRisk`. -/
theorem dinoEmpiricalRisk_nonneg {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ dinoEmpiricalRisk samples q f :=
  dinoEmpiricalRisk_def samples q f ▸ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp, grind =]
theorem dinoEmpiricalRisk_self {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dinoEmpiricalRisk samples q q = 0 := by simp [dinoEmpiricalRisk_def]

/-- Symmetry of `dinoEmpiricalRisk` in the target map `q` and surrogate `f`. -/
theorem dinoEmpiricalRisk_comm {N : ℕ} (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dinoEmpiricalRisk samples q f = dinoEmpiricalRisk samples f q := by
  simp_rw [dinoEmpiricalRisk_def, norm_sub_rev (q _) (f _),
    norm_sub_rev (paramJacobian q _) (paramJacobian f _)]

/-- For a positive sample size `N` (`[NeZero N]`), `dinoEmpiricalRisk samples q f = 0` if and only
if both the function values and the parametric Jacobians of `q` and `f` match at every sample
point `samples i`. -/
theorem dinoEmpiricalRisk_eq_zero_iff {N : ℕ} [NeZero N]
    (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    dinoEmpiricalRisk samples q f = 0 ↔
      ∀ i : Fin N, q (samples i) = f (samples i) ∧
        paramJacobian q (samples i) = paramJacobian f (samples i) := by
  have hN : (1 / (2 * (N : ℝ))) ≠ 0 := by
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); positivity
  rw [dinoEmpiricalRisk_def, mul_eq_zero, or_iff_right hN,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by obtain ⟨h1, h2⟩ := h i; simp [h1, h2]⟩
  specialize h i (Finset.mem_univ i)
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖q (samples i) - f (samples i)‖,
        sq_nonneg ‖paramJacobian q (samples i) - paramJacobian f (samples i)‖]))),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖q (samples i) - f (samples i)‖,
        sq_nonneg ‖paramJacobian q (samples i) - paramJacobian f (samples i)‖])))⟩

/-- Unbiasedness of `dinoEmpiricalRisk` over `N` independent and identically distributed samples
drawn from a probability measure `ν`: its expectation with respect to the product measure
`Measure.pi (fun _ : Fin N ↦ ν)` equals `dinoExpectedRisk ν q f`. -/
theorem integral_dinoEmpiricalRisk_eq_dinoExpectedRisk {N : ℕ} [NeZero N]
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsProbabilityMeasure ν]
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemBochnerH1 ν q) (hf : MemBochnerH1 ν f) :
    ∫ samples, dinoEmpiricalRisk samples q f ∂Measure.pi (fun _ : Fin N ↦ ν) =
      dinoExpectedRisk ν q f := by
  let g : EuclideanSpace ℝ (Fin d_M) → ℝ := fun m ↦
    ‖q m - f m‖ ^ 2 + ‖paramJacobian q m - paramJacobian f m‖ ^ 2
  have hg : Integrable g ν := integrable_dinoExpectedRisk_integrand hq hf
  have hmp : ∀ i : Fin N, MeasurePreserving (Function.eval i) (Measure.pi (fun _ : Fin N ↦ ν)) ν :=
    fun i ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) i
  have hint_i : ∀ i : Fin N,
      Integrable (fun samples : Fin N → EuclideanSpace ℝ (Fin d_M) ↦ g (samples i))
        (Measure.pi (fun _ : Fin N ↦ ν)) := fun i ↦ (hmp i).integrable_comp_of_integrable hg
  have heval_i : ∀ i : Fin N,
      ∫ samples : Fin N → EuclideanSpace ℝ (Fin d_M), g (samples i)
        ∂Measure.pi (fun _ : Fin N ↦ ν) = ∫ m, g m ∂ν := fun i ↦ by
    have hmap := (hmp i).map_eq
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (hmap.symm ▸ hg.aestronglyMeasurable)).symm.trans (by rw [hmap])
  simp_rw [dinoEmpiricalRisk_def]
  change ∫ samples, (1 / (2 * (N : ℝ))) * ∑ i : Fin N, g (samples i)
      ∂Measure.pi (fun _ : Fin N ↦ ν) = dinoExpectedRisk ν q f
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [heval_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dinoExpectedRisk_def]
  change (1 / (2 * (N : ℝ))) * ((N : ℝ) * ∫ m, g m ∂ν) = (1 / 2 : ℝ) * ∫ m, g m ∂ν
  field_simp [hN]

end DinoRisk

section DinoRiskMin

/-- Any parameter `w₀` realizing the exact target map `f w₀ = q` achieves the global minimum `0`
of `w ↦ dinoExpectedRisk ν q (f w)` on every subset `S` of parameter space. -/
theorem isMinOn_dinoExpectedRisk_of_eq {W : Type*} {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {f : W → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (S : Set W) {w₀ : W} (hw₀ : f w₀ = q) :
    IsMinOn (fun w ↦ dinoExpectedRisk ν q (f w)) S w₀ := fun w _ ↦ by
  change dinoExpectedRisk ν q (f w₀) ≤ dinoExpectedRisk ν q (f w)
  rw [hw₀, dinoExpectedRisk_self]; exact dinoExpectedRisk_nonneg ν q (f w)

/-- Any parameter `w₀` realizing the exact target map `f w₀ = q` achieves the global minimum `0`
of `w ↦ dinoEmpiricalRisk samples q (f w)` on every subset `S` of parameter space. -/
theorem isMinOn_dinoEmpiricalRisk_of_eq {W : Type*} {d_M d_Q N : ℕ}
    (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {f : W → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (S : Set W) {w₀ : W} (hw₀ : f w₀ = q) :
    IsMinOn (fun w ↦ dinoEmpiricalRisk samples q (f w)) S w₀ := fun w _ ↦ by
  change dinoEmpiricalRisk samples q (f w₀) ≤ dinoEmpiricalRisk samples q (f w)
  rw [hw₀, dinoEmpiricalRisk_self]; exact dinoEmpiricalRisk_nonneg samples q (f w)

end DinoRiskMin

/-! ### 4. Implicit State-Constrained Jacobian & Matrix-Free Forward/Adjoint Actions -/

section ImplicitStateJacobian

/-- Implicit differentiation of the state solution map `m ↦ u(m)` satisfying `R(u(m'), m') = 0` on
a neighborhood of `m`: when the state Jacobian $J_u = \frac{\partial R}{\partial u}(u(m), m)$ is
invertible, $\nabla u(m) = - J_u^{-1} \frac{\partial R}{\partial m}(u(m), m)$. -/
theorem paramJacobian_implicit_state_solution {d_U d_M : ℕ}
    {R : EuclideanSpace ℝ (Fin d_U) × EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hR_eq : ∀ᶠ m' in nhds m, R (u m', m') = 0) (hu : DifferentiableAt ℝ u m)
    (hR : DifferentiableAt ℝ R (u m, m))
    (hJu : IsUnit (paramJacobian (fun x ↦ R (x, m)) (u m))) :
    paramJacobian u m =
      -((paramJacobian (fun x ↦ R (x, m)) (u m))⁻¹ *
        paramJacobian (fun m' ↦ R (u m, m')) m) := by
  have hzero : HasFDerivAt (fun m' ↦ R (u m', m'))
      (0 : EuclideanSpace ℝ (Fin d_M) →L[ℝ] EuclideanSpace ℝ (Fin d_U)) m :=
    (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d_U)) m).congr_of_eventuallyEq hR_eq
  have hchain : HasFDerivAt (fun m' ↦ R (u m', m')) ((fderiv ℝ R (u m, m)).comp
      ((fderiv ℝ u m).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d_M))))) m :=
    HasFDerivAt.comp (f := fun m' ↦ (u m', m')) m hR.hasFDerivAt
      (hu.hasFDerivAt.prodMk (hasFDerivAt_id m))
  have hlin_zero := hchain.unique hzero
  have hRu : HasFDerivAt (fun x ↦ R (x, m)) ((fderiv ℝ R (u m, m)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d_U)) (EuclideanSpace ℝ (Fin d_M))))
      (u m) :=
    HasFDerivAt.comp (f := fun x ↦ (x, m)) (u m) hR.hasFDerivAt (hasFDerivAt_prodMk_left (u m) m)
  have hRm : HasFDerivAt (fun m' ↦ R (u m, m')) ((fderiv ℝ R (u m, m)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d_U)) (EuclideanSpace ℝ (Fin d_M)))) m :=
    HasFDerivAt.comp (f := fun m' ↦ (u m, m')) m hR.hasFDerivAt (hasFDerivAt_prodMk_right (u m) m)
  have hmat_sum : paramJacobian (fun x ↦ R (x, m)) (u m) * paramJacobian u m +
      paramJacobian (fun m' ↦ R (u m, m')) m = 0 := by
    have hop : (fderiv ℝ (fun x ↦ R (x, m)) (u m)).toLinearMap.comp (fderiv ℝ u m).toLinearMap +
        (fderiv ℝ (fun m' ↦ R (u m, m')) m).toLinearMap = 0 := by
      apply LinearMap.ext; intro v
      have hv := ContinuousLinearMap.ext_iff.mp hlin_zero v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at hv
      have split_v : (fderiv ℝ u m v, v) = (fderiv ℝ u m v, 0) + (0, v) := by ext <;> simp
      rw [hRu.fderiv, hRm.fderiv]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, LinearMap.zero_apply]
      rw [← map_add, ← split_v]; exact hv
    rw [paramJacobian_def, paramJacobian_def, paramJacobian_def,
      ← LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin d_M) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d_U) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d_U) ℝ).toBasis, ← map_add, hop, map_zero]
  have hJu_det := (Matrix.isUnit_iff_isUnit_det _).mp hJu
  have hmul := eq_neg_of_add_eq_zero_left hmat_sum
  rw [← Matrix.one_mul (paramJacobian u m), ← Matrix.nonsing_inv_mul _ hJu_det, Matrix.mul_assoc,
    hmul, Matrix.mul_neg]

/-- Implicit differentiation of a state-constrained quantity-of-interest map $q(m) = Q(u(m))$ where
$R(u(m'), m') = 0$ near $m$:
$$\nabla (Q \circ u)(m) = - \frac{dQ}{du}(u(m))
  \left[\frac{\partial R}{\partial u}(u(m), m)\right]^{-1} \frac{\partial R}{\partial m}(u(m), m).$$
-/
theorem paramJacobian_implicit_state {d_U d_M d_Q : ℕ}
    {R : EuclideanSpace ℝ (Fin d_U) × EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {Q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q)} {m : EuclideanSpace ℝ (Fin d_M)}
    (hR_eq : ∀ᶠ m' in nhds m, R (u m', m') = 0) (hu : DifferentiableAt ℝ u m)
    (hR : DifferentiableAt ℝ R (u m, m)) (hQ : DifferentiableAt ℝ Q (u m))
    (hJu : IsUnit (paramJacobian (fun x ↦ R (x, m)) (u m))) :
    paramJacobian (Q ∘ u) m =
      -(paramJacobian Q (u m) * (paramJacobian (fun x ↦ R (x, m)) (u m))⁻¹ *
        paramJacobian (fun m' ↦ R (u m, m')) m) := by
  rw [paramJacobian_comp hQ hu, paramJacobian_implicit_state_solution hR_eq hu hR hJu,
    Matrix.mul_neg, Matrix.mul_assoc]

/-- Matrix-free right-reduced Jacobian identity via linearized forward solves: if
$J_u Z = - J_m \Psi$ with $J_u$ invertible, then $(- B J_u^{-1} J_m) \Psi = B Z$. -/
theorem rightReducedJacobian_via_forward_solves {d_U d_M d_Q r_M : ℕ}
    (B : Matrix (Fin d_Q) (Fin d_U) ℝ) {J_u : Matrix (Fin d_U) (Fin d_U) ℝ}
    {J_m : Matrix (Fin d_U) (Fin d_M) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    {Z : Matrix (Fin d_U) (Fin r_M) ℝ} (hJu : IsUnit J_u) (hZ : J_u * Z = -(J_m * Ψ)) :
    (-(B * J_u⁻¹ * J_m)) * Ψ = B * Z := by
  have hdet : IsUnit J_u.det := (Matrix.isUnit_iff_isUnit_det _).mp hJu
  have hZ_eq : Z = -(J_u⁻¹ * (J_m * Ψ)) := by
    rw [← Matrix.one_mul Z, ← Matrix.nonsing_inv_mul _ hdet, Matrix.mul_assoc, hZ, Matrix.mul_neg]
  rw [hZ_eq, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]

/-- Matrix-free forward-solve identities for both the right-reduced Jacobian
$(- B J_u^{-1} J_m) \Psi$ and the doubly reduced Jacobian $\Phi^T (- B J_u^{-1} J_m) \Psi$: if
$J_u Z = - J_m \Psi$ with $J_u$ invertible, then $(- B J_u^{-1} J_m) \Psi = B Z$ and
$\Phi^T (- B J_u^{-1} J_m) \Psi = \Phi^T B Z$. -/
theorem reducedJacobian_via_forward_solves {d_U d_M d_Q r_M r_Q : ℕ}
    (B : Matrix (Fin d_Q) (Fin d_U) ℝ) (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    {J_u : Matrix (Fin d_U) (Fin d_U) ℝ} {J_m : Matrix (Fin d_U) (Fin d_M) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} {Z : Matrix (Fin d_U) (Fin r_M) ℝ}
    (hJu : IsUnit J_u) (hZ : J_u * Z = -(J_m * Ψ)) :
    (-(B * J_u⁻¹ * J_m)) * Ψ = B * Z ∧ Φᵀ * (-(B * J_u⁻¹ * J_m)) * Ψ = Φᵀ * B * Z := by
  have hright := rightReducedJacobian_via_forward_solves B hJu hZ
  exact ⟨hright, by rw [Matrix.mul_assoc, hright, Matrix.mul_assoc]⟩

/-- Matrix-free left-reduced Jacobian identity via linearized adjoint solves: if
$J_u^T \Lambda = - B^T \Phi$ with $J_u$ invertible, then
$(- B J_u^{-1} J_m)^T \Phi = J_m^T \Lambda$. -/
theorem leftReducedJacobian_via_adjoint_solves {d_U d_M d_Q r_Q : ℕ}
    (J_m : Matrix (Fin d_U) (Fin d_M) ℝ) {B : Matrix (Fin d_Q) (Fin d_U) ℝ}
    {J_u : Matrix (Fin d_U) (Fin d_U) ℝ} {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Λ : Matrix (Fin d_U) (Fin r_Q) ℝ} (hJu : IsUnit J_u) (hΛ : J_uᵀ * Λ = -(Bᵀ * Φ)) :
    (-(B * J_u⁻¹ * J_m))ᵀ * Φ = J_mᵀ * Λ := by
  have hdetT : IsUnit J_uᵀ.det := J_u.det_transpose ▸ (Matrix.isUnit_iff_isUnit_det _).mp hJu
  have hΛ_eq : Λ = -((J_uᵀ)⁻¹ * (Bᵀ * Φ)) := by
    rw [← Matrix.one_mul Λ, ← Matrix.nonsing_inv_mul _ hdetT, Matrix.mul_assoc, hΛ, Matrix.mul_neg]
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.neg_mul, hΛ_eq, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]

/-- Matrix-free adjoint-solve identities for both the left-reduced Jacobian
$(- B J_u^{-1} J_m)^T \Phi$ and the doubly reduced Jacobian $\Phi^T (- B J_u^{-1} J_m) \Psi$: if
$J_u^T \Lambda = - B^T \Phi$ with $J_u$ invertible, then
$(- B J_u^{-1} J_m)^T \Phi = J_m^T \Lambda$ and
$\Phi^T (- B J_u^{-1} J_m) \Psi = \Lambda^T J_m \Psi$. -/
theorem reducedJacobian_via_adjoint_solves {d_U d_M d_Q r_M r_Q : ℕ}
    (J_m : Matrix (Fin d_U) (Fin d_M) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    {B : Matrix (Fin d_Q) (Fin d_U) ℝ} {J_u : Matrix (Fin d_U) (Fin d_U) ℝ}
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Λ : Matrix (Fin d_U) (Fin r_Q) ℝ}
    (hJu : IsUnit J_u) (hΛ : J_uᵀ * Λ = -(Bᵀ * Φ)) :
    (-(B * J_u⁻¹ * J_m))ᵀ * Φ = J_mᵀ * Λ ∧ Φᵀ * (-(B * J_u⁻¹ * J_m)) * Ψ = Λᵀ * J_m * Ψ := by
  have hleft := leftReducedJacobian_via_adjoint_solves J_m hJu hΛ
  have htr : Φᵀ * (-(B * J_u⁻¹ * J_m)) = Λᵀ * J_m := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hleft
  exact ⟨hleft, by rw [htr]⟩

end ImplicitStateJacobian

end Papers.arxiv_2206_10745

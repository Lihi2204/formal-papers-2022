module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Monotonicity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Core Definitions for Improved SVGD with Importance Weights

Core mathematical definitions, canonical carrier bridges, and standing assumptions for the
formalization of *Improved Stein Variational Gradient Descent with Importance Weights*
(`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik).

## Main declarations

* `eucDiv`, `jacobianMatrix`, `hessianMatrix`, `frobeniusNorm`, `l2OpNorm`: Euclidean divergence,
  Jacobian, Hessian, Frobenius norm, and spectral operator norm on `EuclideanSpace ℝ (Fin d)`.
* `densityMeasure`, `IsSmoothProbDensity`, `rnDeriv_densityMeasure`,
  `exp_mul_renyiDiv_densityMeasure`, `renyiDiv_densityMeasure_eq`, `klDiv_densityMeasure_eq`:
  Lebesgue-density measures on $\mathbb{R}^d$ bridged to `InformationTheory.renyiDiv`,
  `InformationTheory.klDiv`, and `TauCeti.WassersteinSpace`.
* `productRKHS`, `rkhsKernel`, `logRatioGrad`, `kernelizedWassersteinGrad`, `steinFisherInfo`,
  `betaSVGDFlow`, `SteinLogSobolev`, `SteinPoincare`: Stein Fisher information, kernelized
  Wasserstein gradient, $\beta$-SVGD flow, and Stein log-Sobolev / Poincaré inequalities.
* `steinKernel`, `steinMatrix`, `steinQuadObj`, `mirrorDescentStep`, `betaSVGDStep`,
  `betaSVGDAlgorithm`, `popLimitVecField`, `popLimitMap`, `popLimitPushforward`: Stein
  importance weights, mirror descent, Algorithm 1, and the population-limit $\beta$-SVGD update.
* `IsPotentialLSmooth`, `IsKernelBoundedDeriv`, `HasUniformSteinFisherBound`,
  `HasTruncationApprox`, `HasTruncatedWeightGradBound`: Assumptions 1–5.

## Source correspondence

* `iclr2023_conference.tex:140-216` (`\label{sec:pre}`): notation, Rényi divergence, SVGD,
  Stein Fisher information (`\label{def:steinfisher}`), Stein log-Sobolev (`\label{eq:sli}`).
* `iclr2023_conference.tex:228-290` (`\label{def:betaflow}`, `\label{eq:flowone}`,
  `\label{eq:spi}`): $\beta$-SVGD flow, $1$-SVGD flow, Stein Poincaré inequality.
* `iclr2023_conference.tex:321-378` (`\label{eq:optimi}`, `\label{eq:mirror}`,
  `\label{alg:betasvgd}`): Stein importance weight optimization, mirror descent, Algorithm 1,
  and population-limit $\beta$-SVGD update.
* `iclr2023_conference.tex:382-419` (`\label{asp:4}`, `\label{asp:2}`, `\label{asp:3}`,
  `\label{asp:1}`, `\label{asp:5}`): Assumptions 1–5.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2210_00462

/-! ### Euclidean Differential Operators and Matrix Norms -/

section CalculusAndMatrices

/-- The Euclidean divergence $\mathrm{div}(v)(x) = \mathrm{tr}(\mathrm{D}v(x))$ of a
vector field $v : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def eucDiv {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `eucDiv`. -/
theorem eucDiv_def {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv v x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := (rfl)

/-- The Jacobian matrix $\mathrm{D}v(x) \in \mathbb{R}^{d \times d}$ of a map
$v : \mathbb{R}^d \to \mathbb{R}^d$ in the standard orthonormal basis. -/
noncomputable def jacobianMatrix {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix v x = LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := (rfl)

/-- Entry `(i, j)` of `jacobianMatrix v x` is the directional derivative of component `i` along
standard basis vector `j`. -/
@[simp]
theorem jacobianMatrix_apply {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobianMatrix v x i j =
      fderiv ℝ v x (EuclideanSpace.basisFun (Fin d) ℝ j) i := by
  rw [jacobianMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun]

/-- The trace of `jacobianMatrix v x` equals `eucDiv v x`. -/
@[simp]
theorem trace_jacobianMatrix {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix v x).trace = eucDiv v x := by
  rw [jacobianMatrix_def, eucDiv_def,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]

/-- The determinant of `jacobianMatrix v x` equals `LinearMap.det (fderiv ℝ v x)`. -/
@[simp]
theorem det_jacobianMatrix {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix v x).det =
      LinearMap.det (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [jacobianMatrix_def, LinearMap.det_toMatrix]

/-- The Hessian matrix $\nabla^2 V(x) = \mathrm{D}(\nabla V)(x)$ of a scalar function
$V : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def hessianMatrix {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  jacobianMatrix (gradient V) x

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix V x = jacobianMatrix (gradient V) x := (rfl)

/-- The Frobenius norm $\|B\|_F$ of a real matrix, defined via Mathlib's canonical
`Matrix.frobeniusSeminormedAddCommGroup`. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : ℝ :=
  let _ : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  ‖B‖

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobeniusNorm B =
      let _ : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
      ‖B‖ := (rfl)

/-- `frobeniusNorm B` agrees with `‖B‖` under `Matrix.Norms.Frobenius`. -/
theorem frobeniusNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
    frobeniusNorm B = ‖B‖ := (rfl)

/-- Nonnegativity of `frobeniusNorm`. -/
@[simp]
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 ≤ frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_nonneg B

/-- Squared Frobenius norm equals the sum of squared matrix entries. -/
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobeniusNorm B ^ 2 = ∑ i, ∑ j, B i j ^ 2 := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- `frobeniusNorm B` equals `√(∑ i, ∑ j, B i j ^ 2)`. -/
theorem frobeniusNorm_eq_sqrt_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    frobeniusNorm B = √(∑ i, ∑ j, B i j ^ 2) := by
  rw [← frobeniusNorm_sq, Real.sqrt_sq (frobeniusNorm_nonneg B)]

/-- `frobeniusNorm` equals `√(B * Bᵀ).trace`. -/
theorem frobeniusNorm_eq_sqrt_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    frobeniusNorm B = √(B * Bᵀ).trace := by
  rw [frobeniusNorm_eq_sqrt_sum_sq]
  congr 1
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]

/-- `(B * Bᵀ).trace = frobeniusNorm B ^ 2`. -/
theorem trace_mul_transpose_eq_frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    (B * Bᵀ).trace = frobeniusNorm B ^ 2 := by
  rw [frobeniusNorm_sq]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]

/-- `frobeniusNorm` is invariant under transposition. -/
@[simp]
theorem frobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobeniusNorm Bᵀ = frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact Matrix.frobenius_norm_transpose B

/-- `frobeniusNorm` is homogeneous under scalar multiplication. -/
@[simp]
theorem frobeniusNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (B : Matrix m n ℝ) :
    frobeniusNorm (c • B) = |c| * frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℝ)
  simpa [frobeniusNorm_def, Real.norm_eq_abs] using norm_smul c B

/-- Triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact norm_add_le A B

/-- Submultiplicativity of `frobeniusNorm` on square matrices. -/
theorem frobeniusNorm_mul_le {m : Type*} [Fintype m] (A B : Matrix m m ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  classical
  let _ := Matrix.frobeniusNormedRing (m := m) (α := ℝ)
  exact norm_mul_le A B

/-- Frobenius norm of a rank-one outer product matrix `vecMulVec u v`. -/
theorem frobeniusNorm_vecMulVec {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    frobeniusNorm (Matrix.vecMulVec u v) = ‖u‖ * ‖v‖ := by
  rw [frobeniusNorm_eq_sqrt_sum_sq]
  have hu : ‖u‖ ^ 2 = ∑ i, u i ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u
  have hv : ‖v‖ ^ 2 = ∑ j, v j ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq v
  have hsum : ∑ i : Fin d, ∑ j : Fin d, Matrix.vecMulVec u v i j ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    simp only [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hu, hv]
  rw [hsum, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

/-- The Euclidean spectral operator norm $\|B\|_{op}$ of a real matrix, defined via Mathlib's
canonical `Matrix.Norms.L2Operator` norm. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) : ℝ :=
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.instL2OpNormedAddCommGroup
  ‖B‖

/-- Definitional unfolding of `l2OpNorm`. -/
theorem l2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    l2OpNorm B =
      let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.instL2OpNormedAddCommGroup
      ‖B‖ := (rfl)

/-- Nonnegativity of `l2OpNorm`. -/
@[simp]
theorem l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    0 ≤ l2OpNorm B := by
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.instL2OpNormedAddCommGroup
  exact norm_nonneg B

/-- `l2OpNorm B` equals the Euclidean operator norm `‖B.toEuclideanLin‖`. -/
theorem l2OpNorm_eq_norm_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    l2OpNorm B =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n) B).toContinuousLinearMap‖ := by
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := m) (n := n)
  exact Matrix.l2_opNorm_def B

/-- Linearity of `eucDiv` under addition when both fields are differentiable. -/
theorem eucDiv_add {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucDiv (fun y ↦ u y + v y) x = eucDiv u x + eucDiv v x := by
  simp only [eucDiv_def]
  rw [show (fun y ↦ u y + v y) = u + v from rfl, fderiv_add hu hv]
  simp [LinearMap.map_add]

/-- Linearity of `eucDiv` under constant scalar multiplication. -/
theorem eucDiv_const_smul {d : ℕ} (c : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    eucDiv (fun y ↦ c • v y) x = c * eucDiv v x := by
  simp only [eucDiv_def]
  rw [show (fun y ↦ c • v y) = c • v from rfl, fderiv_const_smul hv]
  simp [smul_eq_mul]

/-- Product rule for `eucDiv` of a scalar-multiplied vector field:
$\mathrm{div}(c v)(x) = c(x)\mathrm{div}(v)(x) + \langle \nabla c(x), v(x) \rangle$. -/
theorem eucDiv_smul {d : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) :
    eucDiv (fun y ↦ c y • v y) x =
      c x * eucDiv v x + ⟪gradient c x, v x⟫_ℝ := by
  simp only [eucDiv_def]
  have hfd : fderiv ℝ (fun y ↦ c y • v y) x =
      c x • fderiv ℝ v x + (fderiv ℝ c x).smulRight (v x) :=
    (hc.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  rw [hfd]
  have hlin : ((c x • fderiv ℝ v x + (fderiv ℝ c x).smulRight (v x) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      c x • (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) +
      ((fderiv ℝ c x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).smulRight (v x)) := rfl
  rw [hlin, map_add, map_smul, smul_eq_mul]
  congr 1
  rw [LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, inner_gradient_left]

end CalculusAndMatrices

/-! ### Lebesgue Density Measures and Rényi / KL Divergence Bridges -/

section DensityMeasures

variable {d : ℕ}

/-- The measure on $\mathbb{R}^d$ with Lebesgue density $\max(p(x), 0)$. -/
noncomputable def densityMeasure (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure p = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := (rfl)

/-- Predicate stating that `p` is a continuously differentiable, strictly positive probability
density on $\mathbb{R}^d$. -/
def IsSmoothProbDensity (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 p ∧ (∀ x, 0 < p x) ∧ ∫ x, p x = 1

/-- Definitional unfolding of `IsSmoothProbDensity`. -/
theorem isSmoothProbDensity_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothProbDensity p ↔ ContDiff ℝ 1 p ∧ (∀ x, 0 < p x) ∧ ∫ x, p x = 1 := Iff.rfl

/-- A `IsSmoothProbDensity` function is integrable on $\mathbb{R}^d$. -/
theorem IsSmoothProbDensity.integrable {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : Integrable p := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [hp.2.2] at h0
  exact one_ne_zero h0

/-- A `IsSmoothProbDensity` function is `C^1` on $\mathbb{R}^d$. -/
theorem IsSmoothProbDensity.contDiff {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : ContDiff ℝ 1 p :=
  hp.1

/-- A `IsSmoothProbDensity` function is strictly positive everywhere. -/
theorem IsSmoothProbDensity.pos {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) (x : EuclideanSpace ℝ (Fin d)) : 0 < p x :=
  hp.2.1 x

/-- A `IsSmoothProbDensity` function integrates to `1` over $\mathbb{R}^d$. -/
theorem IsSmoothProbDensity.integral_eq_one {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : ∫ x, p x = 1 :=
  hp.2.2

/-- A `IsSmoothProbDensity` function is continuous. -/
theorem IsSmoothProbDensity.continuous {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : Continuous p :=
  hp.1.continuous

/-- A `IsSmoothProbDensity` function is measurable. -/
theorem IsSmoothProbDensity.measurable {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : Measurable p :=
  hp.1.continuous.measurable

/-- A `IsSmoothProbDensity` function is differentiable everywhere. -/
theorem IsSmoothProbDensity.differentiable {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : Differentiable ℝ p :=
  hp.1.differentiable one_ne_zero

/-- `densityMeasure p` is sigma-finite for any density `p`. -/
theorem sigmaFinite_densityMeasure (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    SigmaFinite (densityMeasure p) := by
  rw [densityMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- `densityMeasure p` is a probability measure whenever `p` is nonnegative and integrates
to `1`. -/
theorem isProbabilityMeasure_densityMeasure {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : ∫ x, p x = 1) :
    IsProbabilityMeasure (densityMeasure p) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable p := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hp_int] at h0
    exact one_ne_zero h0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hp_nonneg), hp_int,
    ENNReal.ofReal_one]

/-- `densityMeasure p` is a probability measure whenever `IsSmoothProbDensity p` holds. -/
theorem IsSmoothProbDensity.isProbabilityMeasure {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : IsProbabilityMeasure (densityMeasure p) :=
  isProbabilityMeasure_densityMeasure (fun x ↦ (hp.2.1 x).le) hp.2.2

/-- Bochner integration against `densityMeasure p` equals Lebesgue integration weighted by `p`. -/
theorem integral_densityMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, f x ∂(densityMeasure p) = ∫ x, p x • f x := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_nonneg x)]

/-- Integrability against `densityMeasure p` is equivalent to Lebesgue integrability of `p • f`. -/
theorem integrable_densityMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {f : EuclideanSpace ℝ (Fin d) → F} :
    Integrable f (densityMeasure p) ↔ Integrable (fun x ↦ p x • f x) := by
  rw [densityMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    hp_meas.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_nonneg x)]

/-- Absolute continuity between Lebesgue density measures when `q` is strictly positive. -/
theorem densityMeasure_ac_of_pos {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x) :
    densityMeasure p ≪ densityMeasure q := by
  refine (withDensity_absolutelyContinuous volume _).trans ?_
  exact absolutelyContinuous_withDensity_ofReal hq_meas.aemeasurable (ae_of_all _ hq_pos)

/-- Radon–Nikodym derivative between Lebesgue density measures for a strictly positive
denominator density `q`. -/
theorem rnDeriv_densityMeasure {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x) :
    (densityMeasure p).rnDeriv (densityMeasure q) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (p x / q x) := by
  have : SigmaFinite (densityMeasure p) := sigmaFinite_densityMeasure p
  have h1 : (densityMeasure p).rnDeriv (densityMeasure q) =ᵐ[volume]
      fun x ↦ (ENNReal.ofReal (q x))⁻¹ * (densityMeasure p).rnDeriv volume x :=
    Measure.rnDeriv_withDensity_right (densityMeasure p) volume hq_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.2 (hq_pos x)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h2 : (densityMeasure p).rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (p x) :=
    Measure.rnDeriv_withDensity volume hp_meas.ennreal_ofReal
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, ← ENNReal.ofReal_inv_of_pos (hq_pos x),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (hq_pos x).le), div_eq_inv_mul]

/-- The log-likelihood ratio `MeasureTheory.llr` between `densityMeasure p` and
`densityMeasure q` agrees with `Real.log (p x / q x)` Lebesgue-a.e. -/
theorem llr_densityMeasure {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x) :
    MeasureTheory.llr (densityMeasure p) (densityMeasure q) =ᵐ[volume]
      fun x ↦ Real.log (p x / q x) := by
  filter_upwards [rnDeriv_densityMeasure hp_meas hq_meas hq_pos] with x hx
  rw [MeasureTheory.llr_def]
  dsimp only
  rw [hx, ENNReal.toReal_ofReal (div_pos (hp_pos x) (hq_pos x)).le]

/-- Pointwise bridge for the Hellinger integral of two smooth probability densities. -/
theorem hellingerIntegral_densityMeasure_eq {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π) {β : ℝ} (hβ : -1 < β)
    (hint : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x)) :
    InformationTheory.hellingerIntegral (β + 1) (densityMeasure ρ) (densityMeasure π) =
      ENNReal.ofReal (∫ x, (ρ x / π x) ^ β * ρ x) := by
  have hα : 0 < β + 1 := by linarith
  have hac := densityMeasure_ac_of_pos (p := ρ) hπ.measurable hπ.2.1
  rw [InformationTheory.hellingerIntegral_of_pos_of_ac hα hac]
  have hrn : (densityMeasure ρ).rnDeriv (densityMeasure π) =ᵐ[densityMeasure π]
      fun x ↦ ENNReal.ofReal (ρ x / π x) :=
    (withDensity_absolutelyContinuous volume _).ae_eq
      (rnDeriv_densityMeasure hρ.measurable hπ.measurable hπ.2.1)
  have hcongr : (fun x ↦ (densityMeasure ρ).rnDeriv (densityMeasure π) x ^ (β + 1))
      =ᵐ[densityMeasure π] fun x ↦ ENNReal.ofReal ((ρ x / π x) ^ (β + 1)) := by
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.ofReal_rpow_of_nonneg (div_pos (hρ.2.1 x) (hπ.2.1 x)).le hα.le]
  have hg : Measurable (fun x ↦ ENNReal.ofReal ((ρ x / π x) ^ (β + 1))) :=
    ((hρ.measurable.div hπ.measurable).pow_const (β + 1)).ennreal_ofReal
  rw [lintegral_congr_ae hcongr, densityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hπ.measurable.ennreal_ofReal.aemeasurable
      hg.aemeasurable]
  have hfun : ∀ x, ((fun x ↦ ENNReal.ofReal (π x)) *
      fun x ↦ ENNReal.ofReal ((ρ x / π x) ^ (β + 1))) x =
      ENNReal.ofReal ((ρ x / π x) ^ β * ρ x) := by
    intro x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hπ.2.1 x).le]
    congr 1
    have hr := hρ.2.1 x
    have hp := hπ.2.1 x
    rw [Real.rpow_add (div_pos hr hp), Real.rpow_one]
    field_simp [hp.ne']
  rw [lintegral_congr hfun, ofReal_integral_eq_lintegral_ofReal hint]
  exact ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (div_pos (hρ.2.1 x) (hπ.2.1 x)).le _)
    (hρ.2.1 x).le

/-- Subcritical integrability of $(ρ/π)^β ρ$ for $-1 < β ≤ 0$ by AM-GM / pointwise domination
by `ρ + π`. -/
theorem integrable_rpow_ratio_mul_of_nonpos {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π) {β : ℝ}
    (hβ₀ : -1 < β) (hβ₁ : β ≤ 0) :
    Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (ρ x / π x) ^ β * ρ x) volume :=
    ((hρ.measurable.div hπ.measurable).pow_const β |>.mul hρ.measurable).aestronglyMeasurable
  refine (hρ.integrable.add hπ.integrable).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hr := hρ.2.1 x
  have hp := hπ.2.1 x
  have hpos : 0 ≤ (ρ x / π x) ^ β * ρ x :=
    mul_nonneg (Real.rpow_nonneg (div_pos hr hp).le _) hr.le
  rw [Real.norm_of_nonneg hpos]
  by_cases hcmp : ρ x ≤ π x
  · have h1 : ρ x / π x ≤ 1 := (div_le_one hp).2 hcmp
    have hpow : (ρ x / π x) ^ (β + 1) ≤ 1 := Real.rpow_le_one (div_pos hr hp).le h1 (by linarith)
    calc
      (ρ x / π x) ^ β * ρ x = (ρ x / π x) ^ (β + 1) * π x := by
        rw [Real.rpow_add (div_pos hr hp), Real.rpow_one]; field_simp [hp.ne']
      _ ≤ 1 * π x := mul_le_mul_of_nonneg_right hpow hp.le
      _ ≤ ρ x + π x := by linarith [hr]
  · push Not at hcmp
    have h1 : 1 ≤ ρ x / π x := (one_le_div hp).2 hcmp.le
    have hpow : (ρ x / π x) ^ β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 hβ₁
    calc
      (ρ x / π x) ^ β * ρ x ≤ 1 * ρ x := mul_le_mul_of_nonneg_right hpow hr.le
      _ ≤ ρ x + π x := by linarith [hp]

/-- Exponential identity $\exp(\beta D_{\beta+1}(\rho \mid \pi)) = \int (\rho/\pi)^\beta \rho$
for smooth probability densities whenever $(\rho/\pi)^\beta \rho$ is integrable. -/
theorem exp_mul_renyiDiv_densityMeasure {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    {β : ℝ} (hβ_gt : -1 < β) (hβ_ne : β ≠ 0)
    (hint : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x)) :
    Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure ρ) (densityMeasure π)).toReal) =
      ∫ x, (ρ x / π x) ^ β * ρ x := by
  have := hρ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure
  have hα_pos : 0 < β + 1 := by linarith
  have hα_ne1 : β + 1 ≠ 1 := fun h ↦ hβ_ne (by linarith)
  have h0 : ENNReal.ofReal (β + 1) ≠ 0 := (ENNReal.ofReal_pos.2 hα_pos).ne'
  have h1 : ENNReal.ofReal (β + 1) ≠ 1 := fun h ↦
    hα_ne1 (by simpa [hα_pos.le] using congrArg ENNReal.toReal h)
  have hexp := InformationTheory.exp_mul_renyiDiv (μ := densityMeasure ρ) (ν := densityMeasure π)
    h0 h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα_pos.le, add_sub_cancel_right,
    hellingerIntegral_densityMeasure_eq hρ hπ hβ_gt hint] at hexp
  have hint_pos : 0 < ∫ x, (ρ x / π x) ^ β * ρ x := by
    rw [integral_pos_iff_support_of_nonneg]
    · have hsupp : Function.support (fun x ↦ (ρ x / π x) ^ β * ρ x) = univ := by
        ext x
        simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
        exact (mul_pos (Real.rpow_pos_of_pos (div_pos (hρ.2.1 x) (hπ.2.1 x)) _) (hρ.2.1 x)).ne'
      rw [hsupp]
      exact isOpen_univ.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) univ_nonempty
    · exact fun x ↦ mul_nonneg (Real.rpow_nonneg (div_pos (hρ.2.1 x) (hπ.2.1 x)).le _) (hρ.2.1 x).le
    · exact hint
  have hne_top : InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure ρ) (densityMeasure π) ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hexp
    rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
    · rw [EReal.coe_mul_top_of_neg hneg, EReal.exp_bot, eq_comm, ENNReal.ofReal_eq_zero] at hexp
      linarith
    · rw [EReal.coe_mul_top_of_pos hpos, EReal.exp_top] at hexp
      exact absurd hexp.symm ENNReal.ofReal_ne_top
  rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_mul, EReal.exp_coe] at hexp
  have hcast := congrArg ENNReal.toReal hexp
  simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hint_pos.le] using hcast

/-- Finiteness of `(β + 1)`-Rényi divergence between smooth probability densities whenever
`(ρ/π)^β ρ` is integrable. -/
theorem renyiDiv_densityMeasure_ne_top {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    {β : ℝ} (hβ_gt : -1 < β) (hβ_ne : β ≠ 0)
    (hint : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x)) :
    InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure ρ) (densityMeasure π) ≠ ∞ := by
  have := hρ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure
  have hα_pos : 0 < β + 1 := by linarith
  have hα_ne1 : β + 1 ≠ 1 := fun h ↦ hβ_ne (by linarith)
  have h0 : ENNReal.ofReal (β + 1) ≠ 0 := (ENNReal.ofReal_pos.2 hα_pos).ne'
  have h1 : ENNReal.ofReal (β + 1) ≠ 1 := fun h ↦
    hα_ne1 (by simpa [hα_pos.le] using congrArg ENNReal.toReal h)
  have hexp := InformationTheory.exp_mul_renyiDiv (μ := densityMeasure ρ) (ν := densityMeasure π)
    h0 h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα_pos.le, add_sub_cancel_right,
    hellingerIntegral_densityMeasure_eq hρ hπ hβ_gt hint] at hexp
  have hint_pos : 0 < ∫ x, (ρ x / π x) ^ β * ρ x := by
    rw [integral_pos_iff_support_of_nonneg]
    · have hsupp : Function.support (fun x ↦ (ρ x / π x) ^ β * ρ x) = univ := by
        ext x
        simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
        exact (mul_pos (Real.rpow_pos_of_pos (div_pos (hρ.2.1 x) (hπ.2.1 x)) _) (hρ.2.1 x)).ne'
      rw [hsupp]
      exact isOpen_univ.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) univ_nonempty
    · exact fun x ↦ mul_nonneg (Real.rpow_nonneg (div_pos (hρ.2.1 x) (hπ.2.1 x)).le _) (hρ.2.1 x).le
    · exact hint
  intro htop
  rw [htop, EReal.coe_ennreal_top] at hexp
  rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
  · rw [EReal.coe_mul_top_of_neg hneg, EReal.exp_bot, eq_comm, ENNReal.ofReal_eq_zero] at hexp
    linarith
  · rw [EReal.coe_mul_top_of_pos hpos, EReal.exp_top] at hexp
    exact absurd hexp.symm ENNReal.ofReal_ne_top

/-- Closed-form Rényi divergence formula $D_{\beta+1}(\rho \mid \pi) = \beta^{-1} \log \int
(\rho/\pi)^\beta \rho$ for smooth probability densities. -/
theorem renyiDiv_densityMeasure_eq {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    {β : ℝ} (hβ_gt : -1 < β) (hβ_ne : β ≠ 0)
    (hint : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x)) :
    (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure ρ) (densityMeasure π)).toReal =
      Real.log (∫ x, (ρ x / π x) ^ β * ρ x) / β := by
  have hexp := exp_mul_renyiDiv_densityMeasure hρ hπ hβ_gt hβ_ne hint
  have hlog := congrArg Real.log hexp
  rw [Real.log_exp] at hlog
  field_simp [hβ_ne] at hlog ⊢
  linarith

/-- Closed-form KL divergence formula $\mathrm{KL}(\rho \mid \pi) = \int \log(\rho/\pi) \rho$ for
smooth probability densities. -/
theorem klDiv_densityMeasure_eq {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π) :
    (InformationTheory.klDiv (densityMeasure ρ) (densityMeasure π)).toReal =
      ∫ x, Real.log (ρ x / π x) * ρ x := by
  have := hρ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure
  have hac := densityMeasure_ac_of_pos (p := ρ) hπ.measurable hπ.2.1
  have hmeas_eq : densityMeasure ρ Set.univ = densityMeasure π Set.univ := by simp
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac hmeas_eq,
    integral_densityMeasure hρ.measurable (fun x ↦ (hρ.2.1 x).le)]
  refine integral_congr_ae ?_
  have hae : MeasureTheory.llr (densityMeasure ρ) (densityMeasure π) =ᵐ[volume]
      fun x ↦ Real.log (ρ x / π x) :=
    llr_densityMeasure hρ.measurable hπ.measurable hρ.2.1 hπ.2.1
  filter_upwards [hae] with x hx
  simp [hx, smul_eq_mul, mul_comm]

/-- Continuity of Rényi divergence at order `1` (recovering `klDiv`) specialized to density
measures. -/
theorem tendsto_renyiDiv_densityMeasure_nhds_one {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    {α₀ : ℝ} (hα₀ : 1 < α₀)
    (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α₀)
      (densityMeasure ρ) (densityMeasure π) ≠ ∞) :
    Tendsto (fun α : ℝ ↦ InformationTheory.renyiDiv (ENNReal.ofReal α)
        (densityMeasure ρ) (densityMeasure π))
      (𝓝 1) (𝓝 (InformationTheory.klDiv (densityMeasure ρ) (densityMeasure π))) := by
  have := hρ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure
  have hlt := InformationTheory.tendsto_renyiDiv_ofReal_nhdsLT_one
    (μ := densityMeasure ρ) (ν := densityMeasure π)
  have hgt := InformationTheory.tendsto_renyiDiv_ofReal_nhdsGT_one
    (μ := densityMeasure ρ) (ν := densityMeasure π) hα₀ hfin
  have hp : Tendsto (fun α : ℝ ↦ InformationTheory.renyiDiv (ENNReal.ofReal α)
      (densityMeasure ρ) (densityMeasure π))
      (pure 1) (𝓝 (InformationTheory.klDiv (densityMeasure ρ) (densityMeasure π))) := by
    simpa using tendsto_pure_nhds
      (fun α : ℝ ↦ InformationTheory.renyiDiv (ENNReal.ofReal α)
        (densityMeasure ρ) (densityMeasure π)) 1
  rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT]
  exact (hlt.sup hgt).sup hp

end DensityMeasures

/-! ### RKHS, Stein Fisher Information, $\beta$-SVGD Flow, and Functional Inequalities -/

section SteinAndFlow

/-- The $d$-fold Cartesian product RKHS $\mathcal{H} = \mathcal{H}_0^d$ equipped with the sum
inner product $\langle f, g \rangle_{\mathcal{H}} = \sum_{i=1}^d \langle f_i, g_i \rangle$. -/
abbrev productRKHS (d : ℕ) (H₀ : Type*) := PiLp 2 (fun _ : Fin d ↦ H₀)

/-- Scalar reproducing kernel $k(x, y) = \langle k(y, \cdot), k(x, \cdot) \rangle_{\mathcal{H}_0}$
associated to a scalar RKHS `H₀`. -/
noncomputable def rkhsKernel {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RKHS.kernel H₀ x y 1

/-- Definitional unfolding of `rkhsKernel`. -/
theorem rkhsKernel_def {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (x y : EuclideanSpace ℝ (Fin d)) :
    rkhsKernel H₀ x y = RKHS.kernel H₀ x y 1 := (rfl)

/-- Reproducing evaluation for `rkhsKernel`: `rkhsKernel H₀ x y = (RKHS.kerFun H₀ y 1) x`. -/
@[simp]
theorem rkhsKernel_eq_kerFun {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (x y : EuclideanSpace ℝ (Fin d)) :
    rkhsKernel H₀ x y = RKHS.kerFun H₀ y 1 x := by
  rw [rkhsKernel_def, RKHS.kerFun_apply]

/-- Inner product representation of `rkhsKernel`:
$k(x, y) = \langle k(\cdot, y), k(\cdot, x) \rangle_{\mathcal{H}_0}$. -/
theorem rkhsKernel_eq_inner {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (x y : EuclideanSpace ℝ (Fin d)) :
    rkhsKernel H₀ x y = ⟪RKHS.kerFun H₀ y 1, RKHS.kerFun H₀ x 1⟫_ℝ := by
  rw [rkhsKernel_def, ← RKHS.kernel_inner H₀ x y 1 1]
  simp

/-- Symmetry of `rkhsKernel`. -/
theorem rkhsKernel_symm {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (x y : EuclideanSpace ℝ (Fin d)) :
    rkhsKernel H₀ x y = rkhsKernel H₀ y x := by
  rw [rkhsKernel_eq_inner, real_inner_comm, ← rkhsKernel_eq_inner]

/-- Nonnegativity on the diagonal `0 ≤ rkhsKernel H₀ x x`. -/
theorem rkhsKernel_diag_nonneg {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rkhsKernel H₀ x x := by
  rw [rkhsKernel_eq_inner, real_inner_self_eq_norm_sq]
  positivity

/-- The log-ratio gradient $\nabla \log(\rho/\pi)(x)$. -/
noncomputable def logRatioGrad {d : ℕ} (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ Real.log (ρ y / π y)) x

/-- Definitional unfolding of `logRatioGrad`. -/
theorem logRatioGrad_def {d : ℕ} (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logRatioGrad ρ π x = gradient (fun y ↦ Real.log (ρ y / π y)) x := (rfl)

/-- The kernelized Wasserstein gradient of KL divergence:
$g_\rho(x) = \int k(x, y) \nabla \log(\rho/\pi)(y)\, d\rho(y)$. -/
noncomputable def kernelizedWassersteinGrad {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, k x y • logRatioGrad ρ π y ∂(densityMeasure ρ)

/-- Definitional unfolding of `kernelizedWassersteinGrad`. -/
theorem kernelizedWassersteinGrad_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelizedWassersteinGrad k ρ π x =
      ∫ y, k x y • logRatioGrad ρ π y ∂(densityMeasure ρ) := (rfl)

/-- Stein Fisher information (Definition `\ref{def:steinfisher}`):
$I_{\mathrm{Stein}}(\rho \mid \pi) =
\iint k(x, y) \langle \nabla\log(\rho/\pi)(x), \nabla\log(\rho/\pi)(y)\rangle\,
d\rho(x)\, d\rho(y)$. -/
noncomputable def steinFisherInfo {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ∫ y, k x y * ⟪logRatioGrad ρ π x, logRatioGrad ρ π y⟫_ℝ
    ∂(densityMeasure ρ) ∂(densityMeasure ρ)

/-- Definitional unfolding of `steinFisherInfo`. -/
theorem steinFisherInfo_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) :
    steinFisherInfo k ρ π =
      ∫ x, ∫ y, k x y * ⟪logRatioGrad ρ π x, logRatioGrad ρ π y⟫_ℝ
        ∂(densityMeasure ρ) ∂(densityMeasure ρ) := (rfl)

/-- The $\beta$-SVGD flow velocity field (`\label{def:betaflow}`, `\label{eq:flowbeta}`):
$v_t^\beta(x) = -(\pi(x)/\rho_t(x))^\beta \int k(x, y) \nabla \log(\rho_t/\pi)(y)\, d\rho_t(y)$. -/
noncomputable def betaSVGDFlow {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((π x / ρ x) ^ β • kernelizedWassersteinGrad k ρ π x)

/-- Definitional unfolding of `betaSVGDFlow`. -/
theorem betaSVGDFlow_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    betaSVGDFlow k β ρ π x =
      -((π x / ρ x) ^ β • kernelizedWassersteinGrad k ρ π x) := (rfl)

/-- For $\beta = 0$ and strictly positive densities $\pi, \rho$, `betaSVGDFlow` reduces to the
negative kernelized Wasserstein gradient of KL divergence. -/
theorem betaSVGDFlow_zero {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    betaSVGDFlow k 0 ρ π x = -kernelizedWassersteinGrad k ρ π x := by
  rw [betaSVGDFlow_def, Real.rpow_zero, one_smul]

/-- Admissibility condition on a probability density `ρ` relative to target `π` and kernel `k`
for Stein functional inequalities: `ρ` is a smooth positive probability density with finite second
moment, finite KL divergence, and product-integrable Stein Fisher kernel. -/
def IsSteinRegular {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSmoothProbDensity ρ ∧
    TauCeti.HasFiniteMoment 2 (densityMeasure ρ) ∧
    Integrable (fun x ↦ Real.log (ρ x / π x) * ρ x) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k p.1 p.2 * ⟪logRatioGrad ρ π p.1, logRatioGrad ρ π p.2⟫_ℝ)
      ((densityMeasure ρ).prod (densityMeasure ρ))

/-- Definitional unfolding of `IsSteinRegular`. -/
theorem isSteinRegular_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSteinRegular k ρ π ↔
      IsSmoothProbDensity ρ ∧
        TauCeti.HasFiniteMoment 2 (densityMeasure ρ) ∧
        Integrable (fun x ↦ Real.log (ρ x / π x) * ρ x) ∧
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          k p.1 p.2 * ⟪logRatioGrad ρ π p.1, logRatioGrad ρ π p.2⟫_ℝ)
          ((densityMeasure ρ).prod (densityMeasure ρ)) := Iff.rfl

/-- Stein log-Sobolev inequality (`\label{eq:sli}`): $\pi$ satisfies Stein-LSI with constant
$\lambda > 0$ if
$\mathrm{KL}(\rho \mid \pi) \le \frac{1}{2\lambda} I_{\mathrm{Stein}}(\rho \mid \pi)$
for every `IsSteinRegular` density $\rho$. -/
def SteinLogSobolev {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ ρ : EuclideanSpace ℝ (Fin d) → ℝ, IsSteinRegular k ρ π →
    InformationTheory.klDiv (densityMeasure ρ) (densityMeasure π) ≤
      ENNReal.ofReal ((1 / (2 * lam)) * steinFisherInfo k ρ π)

/-- Definitional unfolding of `SteinLogSobolev`. -/
theorem steinLogSobolev_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    SteinLogSobolev k π lam ↔
      0 < lam ∧ ∀ ρ : EuclideanSpace ℝ (Fin d) → ℝ, IsSteinRegular k ρ π →
        InformationTheory.klDiv (densityMeasure ρ) (densityMeasure π) ≤
          ENNReal.ofReal ((1 / (2 * lam)) * steinFisherInfo k ρ π) := Iff.rfl

/-- Admissibility condition on a mean-zero $C^1$ test function `g` for the Stein Poincaré
inequality: $g \in L^2(\pi)$ and the kernelized gradient energy
$(x,y) \mapsto k(x,y) \langle \nabla g(x), \nabla g(y) \rangle$ is
$(\pi \otimes \pi)$-integrable. -/
def IsSteinPoincareTest {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧
    Integrable (fun x ↦ g x ^ 2) (densityMeasure π) ∧
    ∫ x, g x ∂(densityMeasure π) = 0 ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k p.1 p.2 * ⟪gradient g p.1, gradient g p.2⟫_ℝ)
      ((densityMeasure π).prod (densityMeasure π))

/-- Definitional unfolding of `IsSteinPoincareTest`. -/
theorem isSteinPoincareTest_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSteinPoincareTest k π g ↔
      ContDiff ℝ 1 g ∧
        Integrable (fun x ↦ g x ^ 2) (densityMeasure π) ∧
        ∫ x, g x ∂(densityMeasure π) = 0 ∧
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          k p.1 p.2 * ⟪gradient g p.1, gradient g p.2⟫_ℝ)
          ((densityMeasure π).prod (densityMeasure π)) := Iff.rfl

/-- Stein Poincaré inequality (`\label{eq:spi}`): $\pi$ satisfies the Stein Poincaré inequality
with constant $\lambda > 0$ if
$\int g^2\, d\pi \le \frac{1}{\lambda} \iint k(x, y) \langle \nabla g(x), \nabla g(y)\rangle\,
d\pi(x)\, d\pi(y)$
for every mean-zero `IsSteinPoincareTest` function $g$. -/
def SteinPoincare {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IsSteinPoincareTest k π g →
    ∫ x, g x ^ 2 ∂(densityMeasure π) ≤
      (1 / lam) * ∫ x, ∫ y, k x y * ⟪gradient g x, gradient g y⟫_ℝ
        ∂(densityMeasure π) ∂(densityMeasure π)

/-- Definitional unfolding of `SteinPoincare`. -/
theorem steinPoincare_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    SteinPoincare k π lam ↔
      0 < lam ∧ ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IsSteinPoincareTest k π g →
        ∫ x, g x ^ 2 ∂(densityMeasure π) ≤
          (1 / lam) * ∫ x, ∫ y, k x y * ⟪gradient g x, gradient g y⟫_ℝ
            ∂(densityMeasure π) ∂(densityMeasure π) := Iff.rfl

end SteinAndFlow

/-! ### Stein Importance Weights, Algorithm 1, Population Update, and Assumptions 1–5 -/

section AlgorithmAndAssumptions

/-- The Stein kernel $k_\pi(x, y)$ (`iclr2023_conference.tex:328-330`) associated with potential
$V$ and reproducing kernel $k$. -/
noncomputable def steinKernel {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  k x y * ⟪gradient V x, gradient V y⟫_ℝ -
    ⟪gradient V x, gradient (fun z ↦ k x z) y⟫_ℝ -
    ⟪gradient V y, gradient (fun z ↦ k z y) x⟫_ℝ +
    eucDiv (fun z ↦ gradient (fun w ↦ k z w) y) x

/-- Definitional unfolding of `steinKernel`. -/
theorem steinKernel_def {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    steinKernel V k x y =
      k x y * ⟪gradient V x, gradient V y⟫_ℝ -
        ⟪gradient V x, gradient (fun z ↦ k x z) y⟫_ℝ -
        ⟪gradient V y, gradient (fun z ↦ k z y) x⟫_ℝ +
        eucDiv (fun z ↦ gradient (fun w ↦ k z w) y) x := (rfl)

/-- The Stein matrix $\boldsymbol{K}_\pi = \{k_\pi(x_i, x_j)\}_{i, j = 1}^N$. -/
noncomputable def steinMatrix {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ steinKernel V k (x i) (x j)

/-- Definitional unfolding of `steinMatrix`. -/
theorem steinMatrix_def {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    steinMatrix V k x = Matrix.of fun i j ↦ steinKernel V k (x i) (x j) := (rfl)

@[simp]
theorem steinMatrix_apply {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    steinMatrix V k x i j = steinKernel V k (x i) (x j) := by
  rw [steinMatrix_def, Matrix.of_apply]

/-- The quadratic objective $\frac{1}{2} w^\top K_\pi w$ of `\label{eq:optimi}` over the
probability simplex `stdSimplex ℝ (Fin N)`. -/
noncomputable def steinQuadObj {N : ℕ} (Kπ : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct w (Kπ *ᵥ w)

/-- Definitional unfolding of `steinQuadObj`. -/
theorem steinQuadObj_def {N : ℕ} (Kπ : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    steinQuadObj Kπ w = (1 / 2 : ℝ) * dotProduct w (Kπ *ᵥ w) := (rfl)

/-- One entropic mirror-descent step (`\label{eq:mirror}`) on the probability simplex with
step size `r`. -/
noncomputable def mirrorDescentStep {N : ℕ} (Kπ : Matrix (Fin N) (Fin N) ℝ)
    (r : ℝ) (ω : Fin N → ℝ) : Fin N → ℝ :=
  let denom := ∑ l : Fin N, ω l * Real.exp (-r * (Kπ *ᵥ ω) l)
  fun i ↦ (ω i * Real.exp (-r * (Kπ *ᵥ ω) i)) / denom

/-- Definitional unfolding of `mirrorDescentStep`. -/
theorem mirrorDescentStep_def {N : ℕ} (Kπ : Matrix (Fin N) (Fin N) ℝ)
    (r : ℝ) (ω : Fin N → ℝ) :
    mirrorDescentStep Kπ r ω =
      let denom := ∑ l : Fin N, ω l * Real.exp (-r * (Kπ *ᵥ ω) l)
      fun i ↦ (ω i * Real.exp (-r * (Kπ *ᵥ ω) i)) / denom := (rfl)

/-- One outer iteration of Algorithm 1 (`\label{alg:betasvgd}`): optionally refreshes the Stein
importance weights using `m + 1` mirror-descent steps whenever `g ∣ l` (or `g = 0` skips), then
updates all `N` particles using the truncated importance weights `(max (N * ω_i) τ) ^ β`. -/
noncomputable def betaSVGDStep {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g l : ℕ)
    (state : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)) :
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) :=
  let x := state.1
  let ω := if g ≠ 0 ∧ l % g = 0 then
    (mirrorDescentStep (steinMatrix V k_weight x) r)^[m + 1] state.2
  else
    state.2
  let xNext : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
    x i + (γ * (max ((N : ℝ) * ω i) τ) ^ β) •
      ∑ j : Fin N, (-(k (x i) (x j) • gradient V (x j)) + gradient (fun z ↦ k (x i) z) (x j))
  (xNext, ω)

/-- Definitional unfolding of `betaSVGDStep`. -/
theorem betaSVGDStep_def {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g l : ℕ)
    (state : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)) :
    betaSVGDStep V k k_weight β γ r τ m g l state =
      let x := state.1
      let ω := if g ≠ 0 ∧ l % g = 0 then
        (mirrorDescentStep (steinMatrix V k_weight x) r)^[m + 1] state.2
      else
        state.2
      let xNext : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
        x i + (γ * (max ((N : ℝ) * ω i) τ) ^ β) •
          ∑ j : Fin N,
            (-(k (x i) (x j) • gradient V (x j)) + gradient (fun z ↦ k (x i) z) (x j))
      (xNext, ω) := (rfl)

/-- State `(x_l, ω_l)` after `l` outer steps of Algorithm 1 (`\label{alg:betasvgd}`) initialized
at particles `x₀` and uniform weights `ω_i = 1 / N`. -/
noncomputable def betaSVGDStates {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)
  | 0 => (x₀, fun _ ↦ (N : ℝ)⁻¹)
  | l + 1 => betaSVGDStep V k k_weight β γ r τ m g l
      (betaSVGDStates V k k_weight β γ r τ m g x₀ l)

/-- Initial state of `betaSVGDStates`. -/
@[simp]
theorem betaSVGDStates_zero {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    betaSVGDStates V k k_weight β γ r τ m g x₀ 0 = (x₀, fun _ ↦ (N : ℝ)⁻¹) := (rfl)

/-- Recursive step equation of `betaSVGDStates`. -/
@[simp]
theorem betaSVGDStates_succ {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g l : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    betaSVGDStates V k k_weight β γ r τ m g x₀ (l + 1) =
      betaSVGDStep V k k_weight β γ r τ m g l
        (betaSVGDStates V k k_weight β γ r τ m g x₀ l) := (rfl)

/-- Complete `n + 1`-step $\beta$-SVGD algorithm (`\label{alg:betasvgd}`) initialized at uniform
weights `ω_i = 1 / N`. -/
noncomputable def betaSVGDAlgorithm {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (n m g : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  (betaSVGDStates V k k_weight β γ r τ m g x₀ (n + 1)).1

/-- Definitional unfolding of `betaSVGDAlgorithm`. -/
theorem betaSVGDAlgorithm_def {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (n m g : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    betaSVGDAlgorithm V k k_weight β γ r τ n m g x₀ =
      (betaSVGDStates V k k_weight β γ r τ m g x₀ (n + 1)).1 := (rfl)

/-- The truncated population-limit vector field
$g_n(x) = [(\pi/\rho_n)^\beta(x) \wedge M] \int k(x, y) \nabla \log(\rho_n/\pi)(y)\, d\rho_n(y)$
from `iclr2023_conference.tex:375, 662`. -/
noncomputable def popLimitVecField {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  min ((π x / ρ x) ^ β) M • kernelizedWassersteinGrad k ρ π x

/-- Definitional unfolding of `popLimitVecField`. -/
theorem popLimitVecField_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    popLimitVecField k ρ π β M x =
      min ((π x / ρ x) ^ β) M • kernelizedWassersteinGrad k ρ π x := (rfl)

/-- The population-limit $\beta$-SVGD transport map $\phi_n(x) = x - \gamma g_n(x)$. -/
noncomputable def popLimitMap {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - γ • popLimitVecField k ρ π β M x

/-- Definitional unfolding of `popLimitMap`. -/
theorem popLimitMap_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    popLimitMap k ρ π β M γ x = x - γ • popLimitVecField k ρ π β M x := (rfl)

/-- Push-forward distribution $(\phi_n)_\# \rho_n$ for one population-limit $\beta$-SVGD step. -/
noncomputable def popLimitPushforward {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M γ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (densityMeasure ρ).map (popLimitMap k ρ π β M γ)

/-- Definitional unfolding of `popLimitPushforward`. -/
theorem popLimitPushforward_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M γ : ℝ) :
    popLimitPushforward k ρ π β M γ =
      (densityMeasure ρ).map (popLimitMap k ρ π β M γ) := (rfl)

/-- Assumption 1 (`\label{asp:4}`): $V$ is $C^2$ and $L$-smooth, i.e.,
$\|\nabla^2 V(x)\|_{op} \le L$ for all $x \in \mathbb{R}^d$. -/
def IsPotentialLSmooth {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ContDiff ℝ 2 V ∧ ∀ x : EuclideanSpace ℝ (Fin d), l2OpNorm (hessianMatrix V x) ≤ L

/-- Definitional unfolding of `IsPotentialLSmooth`. -/
theorem isPotentialLSmooth_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    IsPotentialLSmooth V L ↔
      0 ≤ L ∧ ContDiff ℝ 2 V ∧
        ∀ x : EuclideanSpace ℝ (Fin d), l2OpNorm (hessianMatrix V x) ≤ L := Iff.rfl

/-- Assumption 2 (`\label{asp:2}`): the feature map $x \mapsto k(x, \cdot) \in \mathcal{H}_0$ is
$C^1$ and uniformly bounded together with its partial derivatives by $B > 0$:
$\|k(x, \cdot)\|_{\mathcal{H}_0} \le B$ and
$\sum_{i=1}^d \|\partial_{x_i} k(x, \cdot)\|_{\mathcal{H}_0}^2 \le B^2$. -/
def IsKernelBoundedDeriv {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] (B : ℝ) : Prop :=
  0 < B ∧
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ RKHS.kerFun H₀ x 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ‖RKHS.kerFun H₀ x 1‖ ≤ B) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d,
        ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ RKHS.kerFun H₀ z 1) x
          (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ≤ B ^ 2)

/-- Definitional unfolding of `IsKernelBoundedDeriv`. -/
theorem isKernelBoundedDeriv_def {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] (B : ℝ) :
    IsKernelBoundedDeriv H₀ B ↔
      0 < B ∧
        ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ RKHS.kerFun H₀ x 1) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ‖RKHS.kerFun H₀ x 1‖ ≤ B) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          ∑ i : Fin d,
            ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ RKHS.kerFun H₀ z 1) x
              (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ≤ B ^ 2) := Iff.rfl

/-- Assumption 3 (`\label{asp:3}`): uniform bound $\sqrt{I_{\mathrm{Stein}}(\rho_n \mid \pi)} \le C$
over iterations $n \le N$. -/
def HasUniformSteinFisherBound {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ n ≤ N, Real.sqrt (steinFisherInfo k (ρs n) π) ≤ C

/-- Definitional unfolding of `HasUniformSteinFisherBound`. -/
theorem hasUniformSteinFisherBound_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (C : ℝ) :
    HasUniformSteinFisherBound k ρs π N C ↔
      0 < C ∧ ∀ n ≤ N, Real.sqrt (steinFisherInfo k (ρs n) π) ≤ C := Iff.rfl

/-- The Stein kernel integrand
$Z_n(x, y) = k(x, y) \langle \nabla \log(\rho/\pi)(x), \nabla \log(\rho/\pi)(y)\rangle$. -/
noncomputable def steinIntegrand {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  k x y * ⟪logRatioGrad ρ π x, logRatioGrad ρ π y⟫_ℝ

/-- Definitional unfolding of `steinIntegrand`. -/
theorem steinIntegrand_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    steinIntegrand k ρ π x y = k x y * ⟪logRatioGrad ρ π x, logRatioGrad ρ π y⟫_ℝ := (rfl)

/-- Assumption 4 (`\label{asp:1}`): truncation approximation error bound $\le \delta$ for the
truncated Stein Fisher integral with threshold $M > 0$. -/
def HasTruncationApprox {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β δ M : ℝ) : Prop :=
  0 < M ∧
    |steinFisherInfo k ρ π -
      ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M * steinIntegrand k ρ π x y
        ∂(densityMeasure ρ) ∂(densityMeasure ρ)| ≤ δ

/-- Definitional unfolding of `HasTruncationApprox`. -/
theorem hasTruncationApprox_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β δ M : ℝ) :
    HasTruncationApprox k ρ π β δ M ↔
      0 < M ∧
        |steinFisherInfo k ρ π -
          ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M * steinIntegrand k ρ π x y
            ∂(densityMeasure ρ) ∂(densityMeasure ρ)| ≤ δ := Iff.rfl

/-- Assumption 5 (`\label{asp:5}`): gradient bound on the importance weight on the sublevel set
$\{x \mid (\pi(x)/\rho(x))^\beta \le M\}$. -/
def HasTruncatedWeightGradBound {d : ℕ}
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), (π x / ρ x) ^ β ≤ M →
    ‖gradient (fun z ↦ (π z / ρ z) ^ β) x‖ ≤ C

/-- Definitional unfolding of `HasTruncatedWeightGradBound`. -/
theorem hasTruncatedWeightGradBound_def {d : ℕ}
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (β M C : ℝ) :
    HasTruncatedWeightGradBound ρ π β M C ↔
      0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), (π x / ρ x) ^ β ≤ M →
        ‖gradient (fun z ↦ (π z / ρ z) ^ β) x‖ ≤ C := Iff.rfl

end AlgorithmAndAssumptions

end Papers.arxiv_2210_00462

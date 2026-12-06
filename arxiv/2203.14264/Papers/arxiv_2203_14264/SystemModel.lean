module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Section II: CAP-MIMO System Model and Sum-Rate Maximization Problem

This module formalizes the electromagnetic system model and sum-rate maximization problem for
continuous-aperture multiple-input multiple-output (CAP-MIMO) communications from Section II and
the aperture geometry from Section IV-A of Zijian Zhang and Linglong Dai, "Pattern-Division
Multiplexing for Continuous-Aperture MIMO" (`arXiv:2203.14264v1`), under standard Lean axioms.

## Main declarations

- `matVecMul`, `outerProd`: 3D complex matrix-vector action and rank-one outer product on
  `EuclideanSpace ℂ (Fin 3)` and `Matrix (Fin 3) (Fin 3) ℂ`, together with adjoint inner-product
  identities, Bochner integral commutativity, positive semidefiniteness, and the rank-one
  Sylvester determinant identity (`det_one_add_outerProd`, `det_one_add_outerProd_mul`,
  `det_one_add_outerProd_self_mul_of_isHermitian`).
- `currentDist`: Linear pattern superposition current distribution $\mathbf{j}(\mathbf{s})$ on the
  transmit aperture $\mathcal{S}_{\mathrm{T}}$.
- `electricField`: Radiated electric field integral $\mathbf{e}(\mathbf{r})$ over
  $\mathcal{S}_{\mathrm{T}}$.
- `helmholtzWave`, `secondDirDeriv`, `spatialHessian`, `freeSpaceGreen`: Scalar spherical Helmholtz
  wave kernel, directional second derivative operator, spatial Hessian $\nabla_{\mathbf{r}}
  \nabla_{\mathbf{r}}^{\mathrm{T}}$, and free-space dyadic Green function $\mathbf{G}(\mathbf{r},
  \mathbf{s})$, with symmetry (`freeSpaceGreen_transpose`), spatial reciprocity
  (`freeSpaceGreen_reciprocity`), and translation invariance (`freeSpaceGreen_translate`).
- `channelGainVec`, `desiredSignal`, `interferenceSignal`, `receivedSignal`,
  `receivedSignal_eq_desired_add_interference_add_noise`: Multi-user received signal decomposition
  into desired signal, inter-user interference, and additive noise.
- `alphaVec`, `interferenceNoiseCov`, `userSINR`, `userRate`, `sumRate`: Effective channel vector
  $\bm{\alpha}_k$, interference-plus-noise covariance matrix $\mathbf{J}_k$, Hermitian positive
  definiteness and invertibility of $\mathbf{J}_k$ for $\sigma \neq 0$, determinant-to-SINR
  reduction (`det_rateMatrix_eq_one_add_userSINR`, `userRate_eq_logb_one_add_userSINR`), and
  nonnegativity (`userSINR_nonneg`, `userRate_nonneg`, `sumRate_nonneg`).
- `interferenceFreeUserRate`, `interferenceFreeSumRate`,
  `userRate_eq_interferenceFreeUserRate_of_ortho`, `userSINR_le_interferenceFree`,
  `userRate_le_interferenceFreeUserRate`, `sumRate_le_interferenceFreeSumRate`: Interference-free
  sum-rate upper bound and attainment under orthogonal received channel responses.
- `patternPower`, `totalTransmitPower`, `IsPowerFeasible`, `IsOriginalSumRateOptimal`: Transmit
  current power functional, $L^2(\mathcal{S}_{\mathrm{T}}, \mu)$-guarded power feasibility, and
  original functional sum-rate maximization problem $\mathcal{P}_o$, together with `MemLp 2`
  integrability helpers (`integrableOn_norm_sq_of_memLp`,
  `isPowerFeasible_of_isCompact_continuousOn`, `integrableOn_matVecMul_of_memLp_two`).
- `apertureBox3D`, `planarAperture2D`: 3D rectangular bounding box and 2D planar transmit aperture
  geometry.

## Source correspondence

- Section II-A, Eq. (1): `currentDist`.
- Section II-A, Eq. (2): `electricField`.
- Section II-A, Eq. (3): `helmholtzWave`, `spatialHessian`,
  `freeSpaceGreen`. Note that the scalar wave kernel $\frac{e^{\mathrm{j}\kappa\|\mathbf{r} -
  \mathbf{s}\|}}{\|\mathbf{r}-\mathbf{s}\|}$ is real-differentiable with respect to $\mathbf{r} \in
  \mathbb{R}^3$, so the spatial second-derivative operator in Eq. (3) is the real spatial Hessian
  $\nabla_{\mathbf{r}}\nabla_{\mathbf{r}}^{\mathrm{T}}$ acting on the spherical wave function.
- Section II-A, Eq. (4): `desiredSignal`, `interferenceSignal`,
  `receivedSignal`, `receivedSignal_eq_desired_add_interference_add_noise`.
- Section II-B, Eq. (5): `userRate`, `sumRate`,
  `userRate_eq_logb_one_add_userSINR`.
- Section II-B, Eq. (6): `channelGainVec`, `alphaVec`,
  `interferenceNoiseCov`.
- Section II-B, Eq. (7): `patternPower`, `totalTransmitPower`,
  `IsPowerFeasible`.
- Section II-B, Eqs. (8a)–(8b): `IsOriginalSumRateOptimal`.
- Section IV-A, Eq. (29) and simulation upper bound: `apertureBox3D`, `planarAperture2D`,
  `interferenceFreeUserRate`, `interferenceFreeSumRate`, `sumRate_le_interferenceFreeSumRate`.

## Formalization Notes

- **Section II-B, Eq. (8b)**: `IsPowerFeasible` requires square-integrability
  `∀ k, MemLp (θ k) 2 (μ.restrict S_T)` in addition to `totalTransmitPower μ S_T θ ≤ P_T`,
  ruling out Mathlib's totalized zero Bochner integral on non-$L^2$ patterns while holding
  automatically for compact continuous patterns (`isPowerFeasible_of_isCompact_continuousOn`) and
  reconstructed Fourier patterns (`memLp_two_reconstructOptPattern`).
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Elementwise

/-- Scoped `ContinuousENorm` on $3 \times 3$ complex matrices aligned with
`instTopologicalSpaceMatrix` and `Matrix.Norms.Elementwise`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instContinuousENormMatrixFinThree :
    ContinuousENorm (Matrix (Fin 3) (Fin 3) ℂ) :=
  inferInstanceAs (ContinuousENorm (Fin 3 → Fin 3 → ℂ))

/-! ### 3D Complex Matrix-Vector and Outer-Product Algebra -/

/-- Action of a $3 \times 3$ complex matrix on a 3D complex Euclidean vector
$\mathbf{M}\mathbf{v} \in \mathbb{C}^3$. -/
@[nolint defsWithUnderscore]
def matVecMul (M : Matrix (Fin 3) (Fin 3) ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

theorem matVecMul_def (M : Matrix (Fin 3) (Fin 3) ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by
  rfl

/-- Component evaluation of `matVecMul`. -/
@[simp, grind =]
theorem matVecMul_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (v : EuclideanSpace ℂ (Fin 3))
    (i : Fin 3) :
    matVecMul M v i = (M *ᵥ v.ofLp) i := by
  rfl

@[simp]
theorem matVecMul_zero (M : Matrix (Fin 3) (Fin 3) ℂ) :
    matVecMul M 0 = 0 := by
  ext i
  simp [matVecMul]

@[simp]
theorem matVecMul_zero_left (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul 0 v = 0 := by
  ext i
  simp [matVecMul]

@[simp]
theorem matVecMul_add (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul M (u + v) = matVecMul M u + matVecMul M v := by
  ext i
  simp [matVecMul, mulVec_add]

theorem matVecMul_add_left (A B : Matrix (Fin 3) (Fin 3) ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul (A + B) v = matVecMul A v + matVecMul B v := by
  ext i
  simp [matVecMul, add_mulVec]

@[simp]
theorem matVecMul_sub (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul M (u - v) = matVecMul M u - matVecMul M v := by
  ext i
  simp [matVecMul, mulVec_sub]

@[simp]
theorem matVecMul_neg (M : Matrix (Fin 3) (Fin 3) ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul M (-v) = -matVecMul M v := by
  ext i
  simp [matVecMul, mulVec_neg]

@[simp]
theorem matVecMul_smul (M : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul M (c • v) = c • matVecMul M v := by
  ext i
  simp [matVecMul, mulVec_smul]

theorem matVecMul_smul_left (c : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul (c • M) v = c • matVecMul M v := by
  ext i
  simp [matVecMul, smul_mulVec]

@[simp]
theorem matVecMul_one (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul 1 v = v := by
  ext i
  simp [matVecMul]

theorem matVecMul_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    matVecMul (A * B) v = matVecMul A (matVecMul B v) := by
  ext i
  simp [matVecMul, mulVec_mulVec]

/-- The complex inner product $\langle \mathbf{u}, \mathbf{M}\mathbf{v} \rangle_{\mathbb{C}}$
equals the dot product $\mathbf{u}^{\mathrm{H}}(\mathbf{M}\mathbf{v})$. -/
theorem inner_matVecMul_eq_dotProduct (M : Matrix (Fin 3) (Fin 3) ℂ)
    (u v : EuclideanSpace ℂ (Fin 3)) :
    ⟪u, matVecMul M v⟫_ℂ = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, matVecMul_apply, dotProduct, Pi.star_apply, RCLike.inner_apply,
    starRingEnd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Adjoint relation $\langle \mathbf{M}\mathbf{u}, \mathbf{v} \rangle_{\mathbb{C}} =
\langle \mathbf{u}, \mathbf{M}^{\mathrm{H}}\mathbf{v} \rangle_{\mathbb{C}}$. -/
theorem inner_matVecMul_left (M : Matrix (Fin 3) (Fin 3) ℂ)
    (u v : EuclideanSpace ℂ (Fin 3)) :
    ⟪matVecMul M u, v⟫_ℂ = ⟪u, matVecMul M.conjTranspose v⟫_ℂ := by
  simp only [PiLp.inner_apply, matVecMul_apply, mulVec, dotProduct, conjTranspose_apply,
    RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul']
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Adjoint relation $\langle \mathbf{u}, \mathbf{M}\mathbf{v} \rangle_{\mathbb{C}} =
\langle \mathbf{M}^{\mathrm{H}}\mathbf{u}, \mathbf{v} \rangle_{\mathbb{C}}$. -/
theorem inner_matVecMul_right (M : Matrix (Fin 3) (Fin 3) ℂ)
    (u v : EuclideanSpace ℂ (Fin 3)) :
    ⟪u, matVecMul M v⟫_ℂ = ⟪matVecMul M.conjTranspose u, v⟫_ℂ := by
  rw [inner_matVecMul_left, conjTranspose_conjTranspose]

/-- Linear map packaging of `matVecMul M`. -/
@[nolint defsWithUnderscore]
def linearMap_matVecMul (M : Matrix (Fin 3) (Fin 3) ℂ) :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun := matVecMul M
  map_add' := matVecMul_add M
  map_smul' := matVecMul_smul M

@[simp]
theorem linearMap_matVecMul_apply (M : Matrix (Fin 3) (Fin 3) ℂ)
    (v : EuclideanSpace ℂ (Fin 3)) :
    linearMap_matVecMul M v = matVecMul M v := by
  rfl

/-- Continuous linear map packaging of `matVecMul M` on `EuclideanSpace ℂ (Fin 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def continuousLinearMap_matVecMul (M : Matrix (Fin 3) (Fin 3) ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  { linearMap_matVecMul M with
    cont := (linearMap_matVecMul M).continuous_of_finiteDimensional }

@[simp]
theorem continuousLinearMap_matVecMul_apply (M : Matrix (Fin 3) (Fin 3) ℂ)
    (v : EuclideanSpace ℂ (Fin 3)) :
    continuousLinearMap_matVecMul M v = matVecMul M v := by
  rfl

/-- Matrix-vector multiplication `matVecMul M` is continuous. -/
theorem continuous_matVecMul_right (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Continuous (matVecMul M) :=
  (continuousLinearMap_matVecMul M).continuous

/-- Matrix-vector multiplication by a constant matrix commutes with Bochner integration. -/
theorem integral_matVecMul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (M : Matrix (Fin 3) (Fin 3) ℂ) {f : α → EuclideanSpace ℂ (Fin 3)}
    (hf : Integrable f μ) :
    (∫ a, matVecMul M (f a) ∂μ) = matVecMul M (∫ a, f a ∂μ) :=
  (continuousLinearMap_matVecMul M).integral_comp_comm hf

/-- Matrix-vector multiplication by a constant matrix commutes with set Bochner integration. -/
theorem setIntegral_matVecMul {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α)
    (M : Matrix (Fin 3) (Fin 3) ℂ) {f : α → EuclideanSpace ℂ (Fin 3)}
    (hf : IntegrableOn f s μ) :
    (∫ a in s, matVecMul M (f a) ∂μ) = matVecMul M (∫ a in s, f a ∂μ) :=
  (continuousLinearMap_matVecMul M).integral_comp_comm hf

/-- Rank-one outer product $\mathbf{u}\mathbf{v}^{\mathrm{H}} \in \mathbb{C}^{3 \times 3}$ of two
3D complex Euclidean vectors. -/
@[nolint defsWithUnderscore]
def outerProd (u v : EuclideanSpace ℂ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)

theorem outerProd_def (u v : EuclideanSpace ℂ (Fin 3)) :
    outerProd u v = Matrix.vecMulVec u.ofLp (star v.ofLp) := by
  rfl

/-- Entrywise evaluation of `outerProd`: $(\mathbf{u}\mathbf{v}^{\mathrm{H}})_{i,j} =
u_i \overline{v_j}$. -/
@[simp, grind =]
theorem outerProd_apply (u v : EuclideanSpace ℂ (Fin 3)) (i j : Fin 3) :
    outerProd u v i j = u i * star (v j) := by
  rfl

@[simp]
theorem outerProd_zero_left (v : EuclideanSpace ℂ (Fin 3)) :
    outerProd 0 v = 0 := by
  ext i j
  simp [outerProd]

@[simp]
theorem outerProd_zero_right (u : EuclideanSpace ℂ (Fin 3)) :
    outerProd u 0 = 0 := by
  ext i j
  simp [outerProd]

/-- Conjugate transpose of a rank-one outer product:
$(\mathbf{u}\mathbf{v}^{\mathrm{H}})^{\mathrm{H}} = \mathbf{v}\mathbf{u}^{\mathrm{H}}$. -/
@[simp]
theorem outerProd_conjTranspose (u v : EuclideanSpace ℂ (Fin 3)) :
    (outerProd u v).conjTranspose = outerProd v u := by
  ext i j
  simp [outerProd, vecMulVec_apply, mul_comm]

/-- Self outer product $\mathbf{u}\mathbf{u}^{\mathrm{H}}$ is Hermitian. -/
theorem isHermitian_outerProd_self (u : EuclideanSpace ℂ (Fin 3)) :
    (outerProd u u).IsHermitian :=
  outerProd_conjTranspose u u

/-- Self outer product $\mathbf{u}\mathbf{u}^{\mathrm{H}}$ is positive semidefinite. -/
theorem posSemidef_outerProd_self (u : EuclideanSpace ℂ (Fin 3)) :
    (outerProd u u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star u.ofLp

/-- Action of a rank-one outer product on a vector:
$(\mathbf{u}\mathbf{v}^{\mathrm{H}})\mathbf{w} = \langle \mathbf{v}, \mathbf{w}
\rangle_{\mathbb{C}} \mathbf{u}$. -/
@[simp]
theorem matVecMul_outerProd (u v w : EuclideanSpace ℂ (Fin 3)) :
    matVecMul (outerProd u v) w = ⟪v, w⟫_ℂ • u := by
  ext i
  simp only [matVecMul_apply, mulVec, dotProduct, outerProd_apply, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right multiplication of a rank-one outer product by a matrix:
$(\mathbf{u}\mathbf{v}^{\mathrm{H}})\mathbf{M} =
\mathbf{u}(\mathbf{M}^{\mathrm{H}}\mathbf{v})^{\mathrm{H}}$. -/
theorem outerProd_mul (u v : EuclideanSpace ℂ (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    outerProd u v * M = outerProd u (matVecMul M.conjTranspose v) := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, matVecMul_apply, mulVec, dotProduct,
    conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Left multiplication of a rank-one outer product by a matrix:
$\mathbf{M}(\mathbf{u}\mathbf{v}^{\mathrm{H}}) = (\mathbf{M}\mathbf{u})\mathbf{v}^{\mathrm{H}}$. -/
theorem mul_outerProd (M : Matrix (Fin 3) (Fin 3) ℂ) (u v : EuclideanSpace ℂ (Fin 3)) :
    M * outerProd u v = outerProd (matVecMul M u) v := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, matVecMul_apply, mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

/-- Quadratic form of a self outer product:
$\langle \mathbf{v}, (\mathbf{u}\mathbf{u}^{\mathrm{H}})\mathbf{v} \rangle_{\mathbb{C}} =
|\langle \mathbf{v}, \mathbf{u} \rangle_{\mathbb{C}}|^2$. -/
theorem inner_matVecMul_outerProd_self (u v : EuclideanSpace ℂ (Fin 3)) :
    ⟪v, matVecMul (outerProd u u) v⟫_ℂ = ((‖⟪v, u⟫_ℂ‖ : ℂ) ^ 2) := by
  rw [matVecMul_outerProd, inner_smul_right, ← inner_conj_symm u v]
  exact RCLike.conj_mul ⟪v, u⟫_ℂ

/-- Symmetric form of `inner_matVecMul_outerProd_self`:
$\langle \mathbf{v}, (\mathbf{u}\mathbf{u}^{\mathrm{H}})\mathbf{v} \rangle_{\mathbb{C}} =
|\langle \mathbf{u}, \mathbf{v} \rangle_{\mathbb{C}}|^2$. -/
theorem inner_matVecMul_outerProd_self' (u v : EuclideanSpace ℂ (Fin 3)) :
    ⟪v, matVecMul (outerProd u u) v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ : ℂ) ^ 2) := by
  rw [inner_matVecMul_outerProd_self, norm_inner_symm]

/-- Rank-one Sylvester determinant identity on $\mathbb{C}^{3 \times 3}$:
$\det(\mathbf{I}_3 + \mathbf{u}\mathbf{v}^{\mathrm{H}}) =
1 + \langle \mathbf{v}, \mathbf{u} \rangle_{\mathbb{C}}$. -/
theorem det_one_add_outerProd (u v : EuclideanSpace ℂ (Fin 3)) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) + outerProd u v).det = 1 + ⟪v, u⟫_ℂ := by
  rw [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp [Matrix.add_apply, outerProd_apply, RCLike.inner_apply]
  ring

/-- Rank-one Sylvester determinant identity with a right matrix factor:
$\det(\mathbf{I}_3 + \mathbf{u}\mathbf{v}^{\mathrm{H}}\mathbf{M}) =
1 + \langle \mathbf{M}^{\mathrm{H}}\mathbf{v}, \mathbf{u} \rangle_{\mathbb{C}}$. -/
theorem det_one_add_outerProd_mul (u v : EuclideanSpace ℂ (Fin 3))
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) + outerProd u v * M).det =
      1 + ⟪matVecMul M.conjTranspose v, u⟫_ℂ := by
  rw [outerProd_mul, det_one_add_outerProd]

/-- Rank-one Sylvester determinant identity for a self outer product multiplied by a Hermitian
matrix $\mathbf{M}$:
$\det(\mathbf{I}_3 + \mathbf{u}\mathbf{u}^{\mathrm{H}}\mathbf{M}) =
1 + \langle \mathbf{u}, \mathbf{M}\mathbf{u} \rangle_{\mathbb{C}}$. -/
theorem det_one_add_outerProd_self_mul_of_isHermitian {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.IsHermitian) (u : EuclideanSpace ℂ (Fin 3)) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) + outerProd u u * M).det = 1 + ⟪u, matVecMul M u⟫_ℂ := by
  rw [det_one_add_outerProd_mul, hM.eq, inner_matVecMul_left, hM.eq]

/-! ### Section II-A: Current Distribution, Electric Field, Green Tensor, and Signal Model -/

/-- Information-carrying current distribution $\mathbf{j}(\mathbf{s}) = \sum_{k=1}^K x_k
\bm{\theta}_k(\mathbf{s})$ on the CAP-MIMO transmit aperture. -/
@[nolint defsWithUnderscore]
def currentDist {K : ℕ} (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ∑ k : Fin K, x k • θ k s

theorem currentDist_def {K : ℕ}
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (s : EuclideanSpace ℝ (Fin 3)) :
    currentDist θ x s = ∑ k : Fin K, x k • θ k s := by
  rfl

/-- Componentwise evaluation of `currentDist`. -/
@[simp, grind =]
theorem currentDist_apply {K : ℕ}
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (s : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    currentDist θ x s i = ∑ k : Fin K, x k * θ k s i := by
  simp [currentDist]

@[simp]
theorem currentDist_zero {K : ℕ}
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 3)) :
    currentDist θ 0 s = 0 := by
  simp [currentDist]

theorem currentDist_add {K : ℕ}
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x y : Fin K → ℂ) (s : EuclideanSpace ℝ (Fin 3)) :
    currentDist θ (x + y) s = currentDist θ x s + currentDist θ y s := by
  simp [currentDist, add_smul, Finset.sum_add_distrib]

theorem currentDist_smul {K : ℕ}
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (c : ℂ) (x : Fin K → ℂ) (s : EuclideanSpace ℝ (Fin 3)) :
    currentDist θ (c • x) s = c • currentDist θ x s := by
  simp [currentDist, mul_smul, Finset.smul_sum]

/-- Radiated electric field $\mathbf{e}(\mathbf{r}) = \int_{\mathcal{S}_{\mathrm{T}}}
\mathbf{G}(\mathbf{r}, \mathbf{s})\mathbf{j}(\mathbf{s})\,\mathrm{d}\mathbf{s}$ at spatial
point $\mathbf{r} \in \mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def electricField (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ∫ s in S_T, matVecMul (G r s) (j s) ∂μ

theorem electricField_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    electricField μ S_T G j r = ∫ s in S_T, matVecMul (G r s) (j s) ∂μ := by
  rfl

/-- Scalar spherical Helmholtz wave kernel
$g_{\kappa}(\mathbf{r}, \mathbf{s}) = \frac{e^{\mathrm{j}\kappa\|\mathbf{r}-\mathbf{s}\|}}
{\|\mathbf{r}-\mathbf{s}\|}$. -/
@[nolint defsWithUnderscore]
noncomputable def helmholtzWave (κ : ℝ) (r s : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * (‖r - s‖ : ℂ)) / (‖r - s‖ : ℂ)

theorem helmholtzWave_def (κ : ℝ) (r s : EuclideanSpace ℝ (Fin 3)) :
    helmholtzWave κ r s = Complex.exp (Complex.I * (κ : ℂ) * (‖r - s‖ : ℂ)) / (‖r - s‖ : ℂ) := by
  rfl

/-- The scalar spherical Helmholtz wave kernel is symmetric in $\mathbf{r}$ and $\mathbf{s}$. -/
theorem helmholtzWave_comm (κ : ℝ) (r s : EuclideanSpace ℝ (Fin 3)) :
    helmholtzWave κ r s = helmholtzWave κ s r := by
  simp only [helmholtzWave, norm_sub_rev]

/-- The scalar spherical Helmholtz wave kernel is translation-invariant. -/
theorem helmholtzWave_translate (κ : ℝ) (r s d : EuclideanSpace ℝ (Fin 3)) :
    helmholtzWave κ (r + d) (s + d) = helmholtzWave κ r s := by
  simp only [helmholtzWave, add_sub_add_right_eq_sub]

/-- Standard basis vector $\mathbf{e}_i \in \mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def spatialBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i (1 : ℝ)

theorem spatialBasisVec_def (i : Fin 3) :
    spatialBasisVec i = EuclideanSpace.single i (1 : ℝ) := by
  rfl

/-- Second directional derivative $\left.\frac{\mathrm{d}^2}{\mathrm{d}t^2}\right|_{t=0}
\phi(\mathbf{r} + t\mathbf{v})$ of a complex scalar field $\phi : \mathbb{R}^3 \to \mathbb{C}$
at $\mathbf{r}$ along direction $\mathbf{v} \in \mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def secondDirDeriv (φ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  deriv (deriv (fun t : ℝ ↦ φ (r + t • v))) 0

theorem secondDirDeriv_def (φ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    secondDirDeriv φ r v = deriv (deriv (fun t : ℝ ↦ φ (r + t • v))) 0 := by
  rfl

private theorem deriv_comp_neg_zero (g : ℝ → ℂ) :
    deriv (deriv (fun t : ℝ ↦ g (-t))) 0 = deriv (deriv g) 0 := by
  have h1 : deriv (fun t : ℝ ↦ g (-t)) = fun u : ℝ ↦ -deriv g (-u) := by
    ext u
    exact deriv_comp_neg g u
  rw [h1]
  have h2 : deriv (fun u : ℝ ↦ -deriv g (-u)) 0 = -deriv (fun u : ℝ ↦ deriv g (-u)) 0 :=
    deriv.neg
  rw [h2, deriv_comp_neg (deriv g) 0, neg_zero, neg_neg]

/-- Reversing the direction $\mathbf{v} \mapsto -\mathbf{v}$ leaves `secondDirDeriv` invariant. -/
@[simp]
theorem secondDirDeriv_neg (φ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    secondDirDeriv φ r (-v) = secondDirDeriv φ r v := by
  unfold secondDirDeriv
  have hfun : (fun t : ℝ ↦ φ (r + t • -v)) = (fun t : ℝ ↦ φ (r + (-t) • v)) := by
    ext t
    rw [smul_neg, neg_smul]
  rw [hfun]
  exact deriv_comp_neg_zero (fun t : ℝ ↦ φ (r + t • v))

/-- Spatial Hessian operator $(\nabla_{\mathbf{r}}\nabla_{\mathbf{r}}^{\mathrm{T}}\phi)(\mathbf{r})
\in \mathbb{C}^{3 \times 3}$ of a complex scalar field $\phi : \mathbb{R}^3 \to \mathbb{C}$,
defined via directional second derivatives along $\mathbf{e}_i \pm \mathbf{e}_j$. -/
@[nolint defsWithUnderscore]
noncomputable def spatialHessian (φ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    ((4 : ℂ)⁻¹) *
      (secondDirDeriv φ r (spatialBasisVec i + spatialBasisVec j) -
        secondDirDeriv φ r (spatialBasisVec i - spatialBasisVec j))

@[simp, grind =]
theorem spatialHessian_apply (φ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    spatialHessian φ r i j =
      ((4 : ℂ)⁻¹) *
        (secondDirDeriv φ r (spatialBasisVec i + spatialBasisVec j) -
          secondDirDeriv φ r (spatialBasisVec i - spatialBasisVec j)) := by
  rfl

/-- The spatial Hessian matrix $\nabla_{\mathbf{r}}\nabla_{\mathbf{r}}^{\mathrm{T}}\phi(\mathbf{r})$
is symmetric. -/
theorem spatialHessian_transpose (φ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (spatialHessian φ r).transpose = spatialHessian φ r := by
  ext i j
  simp only [transpose_apply, spatialHessian_apply]
  rw [add_comm (spatialBasisVec j) (spatialBasisVec i),
    ← neg_sub (spatialBasisVec i) (spatialBasisVec j), secondDirDeriv_neg]

/-- Free-space dyadic Green function
$\mathbf{G}(\mathbf{r}, \mathbf{s}) = \frac{\mathrm{j}\kappa Z_0}{4\pi}\left(
\frac{e^{\mathrm{j}\kappa\|\mathbf{r}-\mathbf{s}\|}}{\|\mathbf{r}-\mathbf{s}\|}\mathbf{I}_3 +
\frac{1}{\kappa^2}\nabla_{\mathbf{r}}\nabla_{\mathbf{r}}^{\mathrm{T}}
\frac{e^{\mathrm{j}\kappa\|\mathbf{r}-\mathbf{s}\|}}{\|\mathbf{r}-\mathbf{s}\|}\right)$
in an unbounded homogeneous medium. -/
@[nolint defsWithUnderscore]
noncomputable def freeSpaceGreen (κ Z₀ : ℝ) (r s : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  ((Complex.I * (κ : ℂ) * (Z₀ : ℂ)) / (4 * (Real.pi : ℂ))) •
    (helmholtzWave κ r s • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (((κ : ℂ) ^ 2)⁻¹) • spatialHessian (fun x ↦ helmholtzWave κ x s) r)

theorem freeSpaceGreen_def (κ Z₀ : ℝ) (r s : EuclideanSpace ℝ (Fin 3)) :
    freeSpaceGreen κ Z₀ r s =
      ((Complex.I * (κ : ℂ) * (Z₀ : ℂ)) / (4 * (Real.pi : ℂ))) •
        (helmholtzWave κ r s • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          (((κ : ℂ) ^ 2)⁻¹) • spatialHessian (fun x ↦ helmholtzWave κ x s) r) := by
  rfl

/-- The free-space dyadic Green function is symmetric:
$\mathbf{G}(\mathbf{r}, \mathbf{s})^{\mathrm{T}} = \mathbf{G}(\mathbf{r}, \mathbf{s})$. -/
theorem freeSpaceGreen_transpose (κ Z₀ : ℝ) (r s : EuclideanSpace ℝ (Fin 3)) :
    (freeSpaceGreen κ Z₀ r s).transpose = freeSpaceGreen κ Z₀ r s := by
  simp only [freeSpaceGreen, transpose_smul, transpose_add, transpose_one,
    spatialHessian_transpose]

private theorem secondDirDeriv_helmholtzWave_comm (κ : ℝ)
    (r s v : EuclideanSpace ℝ (Fin 3)) :
    secondDirDeriv (fun x ↦ helmholtzWave κ x s) r v =
      secondDirDeriv (fun x ↦ helmholtzWave κ x r) s v := by
  rw [← secondDirDeriv_neg (fun x ↦ helmholtzWave κ x r) s v]
  unfold secondDirDeriv
  have hfun :
      (fun t : ℝ ↦ helmholtzWave κ (r + t • v) s) =
        (fun t : ℝ ↦ helmholtzWave κ (s + t • -v) r) := by
    ext t
    simp only [helmholtzWave]
    have hnorm : ‖r + t • v - s‖ = ‖s + t • -v - r‖ := by
      rw [smul_neg, ← norm_neg (r + t • v - s)]
      congr 1
      abel
    rw [hnorm]
  rw [hfun]

/-- Spatial reciprocity of the free-space dyadic Green function:
$\mathbf{G}(\mathbf{r}, \mathbf{s}) = \mathbf{G}(\mathbf{s}, \mathbf{r})$. -/
theorem freeSpaceGreen_reciprocity (κ Z₀ : ℝ) (r s : EuclideanSpace ℝ (Fin 3)) :
    freeSpaceGreen κ Z₀ r s = freeSpaceGreen κ Z₀ s r := by
  have hH :
      spatialHessian (fun x ↦ helmholtzWave κ x s) r =
        spatialHessian (fun x ↦ helmholtzWave κ x r) s := by
    ext i j
    simp only [spatialHessian_apply, secondDirDeriv_helmholtzWave_comm]
  simp only [freeSpaceGreen, helmholtzWave_comm κ r s, hH]

/-- Translation invariance of the free-space dyadic Green function:
$\mathbf{G}(\mathbf{r} + \mathbf{d}, \mathbf{s} + \mathbf{d}) =
\mathbf{G}(\mathbf{r}, \mathbf{s})$. -/
theorem freeSpaceGreen_translate (κ Z₀ : ℝ) (r s d : EuclideanSpace ℝ (Fin 3)) :
    freeSpaceGreen κ Z₀ (r + d) (s + d) = freeSpaceGreen κ Z₀ r s := by
  have hD : ∀ v : EuclideanSpace ℝ (Fin 3),
      secondDirDeriv (fun x ↦ helmholtzWave κ x (s + d)) (r + d) v =
        secondDirDeriv (fun x ↦ helmholtzWave κ x s) r v := by
    intro v
    unfold secondDirDeriv
    have hfun :
        (fun t : ℝ ↦ helmholtzWave κ (r + d + t • v) (s + d)) =
          (fun t : ℝ ↦ helmholtzWave κ (r + t • v) s) := by
      ext t
      have hadd : r + d + t • v = r + t • v + d := by abel
      rw [hadd, helmholtzWave_translate]
    rw [hfun]
  have hH :
      spatialHessian (fun x ↦ helmholtzWave κ x (s + d)) (r + d) =
        spatialHessian (fun x ↦ helmholtzWave κ x s) r := by
    ext i j
    simp only [spatialHessian_apply, hD]
  simp only [freeSpaceGreen, helmholtzWave_translate, hH]

/-- Effective channel response vector $\int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})
\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mathbf{s} \in \mathbb{C}^3$ from transmit pattern $j$
to receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def channelGainVec (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  ∫ s in S_T, matVecMul (G_k s) (θ_j s) ∂μ

theorem channelGainVec_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    channelGainVec μ S_T G_k θ_j = ∫ s in S_T, matVecMul (G_k s) (θ_j s) ∂μ := by
  rfl

/-- Desired signal component $x_k \int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})
\bm{\theta}_k(\mathbf{s})\,\mathrm{d}\mathbf{s}$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def desiredSignal {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (k : Fin K) : EuclideanSpace ℂ (Fin 3) :=
  x k • channelGainVec μ S_T (G k) (θ k)

theorem desiredSignal_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (k : Fin K) :
    desiredSignal μ S_T G θ x k = x k • channelGainVec μ S_T (G k) (θ k) := by
  rfl

/-- Inter-receiver interference component $\sum_{j \neq k} x_j \int_{\mathcal{S}_{\mathrm{T}}}
\mathbf{G}_k(\mathbf{s})\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mathbf{s}$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def interferenceSignal {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (k : Fin K) : EuclideanSpace ℂ (Fin 3) :=
  ∑ j ∈ Finset.univ.erase k, x j • channelGainVec μ S_T (G k) (θ j)

theorem interferenceSignal_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (k : Fin K) :
    interferenceSignal μ S_T G θ x k =
      ∑ j ∈ Finset.univ.erase k, x j • channelGainVec μ S_T (G k) (θ j) := by
  rfl

/-- Total received electromagnetic wave vector $\mathbf{y}_k = \mathbf{e}_k + \mathbf{n}_k$
at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def receivedSignal {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (n : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    EuclideanSpace ℂ (Fin 3) :=
  (∫ s in S_T, matVecMul (G k s) (currentDist θ x s) ∂μ) + n k

theorem receivedSignal_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (n : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    receivedSignal μ S_T G θ x n k =
      (∫ s in S_T, matVecMul (G k s) (currentDist θ x s) ∂μ) + n k := by
  rfl

/-- Decomposition of the received electromagnetic signal $\mathbf{y}_k$ into desired signal,
inter-receiver interference, and additive noise. -/
theorem receivedSignal_eq_desired_add_interference_add_noise {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : Fin K → ℂ) (n : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K)
    (hInt : ∀ j : Fin K, IntegrableOn (fun s ↦ matVecMul (G k s) (θ j s)) S_T μ) :
    receivedSignal μ S_T G θ x n k =
      desiredSignal μ S_T G θ x k + interferenceSignal μ S_T G θ x k + n k := by
  unfold receivedSignal desiredSignal interferenceSignal channelGainVec
  congr 1
  have hsum :
      (fun s ↦ matVecMul (G k s) (currentDist θ x s)) =
        fun s ↦ ∑ j : Fin K, x j • matVecMul (G k s) (θ j s) := by
    ext s i
    change (linearMap_matVecMul (G k s) (∑ j : Fin K, x j • θ j s)) i = _
    simp [map_sum, linearMap_matVecMul]
  rw [hsum, MeasureTheory.integral_finsetSum Finset.univ
    (f := fun j s ↦ x j • matVecMul (G k s) (θ j s))
    (fun j _ ↦ (hInt j).smul (x j))]
  have hsmul :
      (∑ j : Fin K, ∫ s in S_T, x j • matVecMul (G k s) (θ j s) ∂μ) =
        ∑ j : Fin K, x j • ∫ s in S_T, matVecMul (G k s) (θ j s) ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact MeasureTheory.integral_smul (x j) (fun s ↦ matVecMul (G k s) (θ j s))
  rw [hsmul, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ x j • ∫ s in S_T, matVecMul (G k s) (θ j s) ∂μ) (Finset.mem_univ k)]

/-! ### Section II-B: Sum-Rate, Interference-Plus-Noise Covariance, and Problem $\mathcal{P}_o$ -/

/-- Desired effective channel vector $\bm{\alpha}_k = \int_{\mathcal{S}_{\mathrm{T}}}
\mathbf{G}_k(\mathbf{s})\bm{\theta}_k(\mathbf{s})\,\mathrm{d}\mathbf{s} \in \mathbb{C}^3$
for receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def alphaVec {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (k : Fin K) : EuclideanSpace ℂ (Fin 3) :=
  channelGainVec μ S_T (G k) (θ k)

theorem alphaVec_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (k : Fin K) :
    alphaVec μ S_T G θ k = channelGainVec μ S_T (G k) (θ k) := by
  rfl

/-- Interference-plus-noise covariance matrix
$\mathbf{J}_k = \sum_{j \neq k} \mathbf{g}_{k,j}\mathbf{g}_{k,j}^{\mathrm{H}} +
\sigma^2 \mathbf{I}_3 \in \mathbb{C}^{3 \times 3}$ at receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) : Matrix (Fin 3) (Fin 3) ℂ :=
  (∑ j ∈ Finset.univ.erase k,
    outerProd (channelGainVec μ S_T (G k) (θ j)) (channelGainVec μ S_T (G k) (θ j))) +
    ((σ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem interferenceNoiseCov_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    interferenceNoiseCov μ S_T G θ σ k =
      (∑ j ∈ Finset.univ.erase k,
        outerProd (channelGainVec μ S_T (G k) (θ j)) (channelGainVec μ S_T (G k) (θ j))) +
        ((σ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rfl

private theorem posSemidef_sum_outerProd {K : ℕ}
    (s : Finset (Fin K)) (u : Fin K → EuclideanSpace ℂ (Fin 3)) :
    (∑ j ∈ s, outerProd (u j) (u j)).PosSemidef := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using Matrix.PosSemidef.zero
  · intro j t hj ht
    rw [Finset.sum_insert hj]
    exact (posSemidef_outerProd_self (u j)).add ht

private theorem eq_real_smul_one (σ : ℝ) :
    ((σ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (σ ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp [Complex.real_smul]

/-- The interference-plus-noise covariance matrix $\mathbf{J}_k$ is positive semidefinite for all
$\sigma \in \mathbb{R}$. -/
theorem posSemidef_interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    (interferenceNoiseCov μ S_T G θ σ k).PosSemidef := by
  unfold interferenceNoiseCov
  rw [eq_real_smul_one]
  exact (posSemidef_sum_outerProd (Finset.univ.erase k)
    (fun j ↦ channelGainVec μ S_T (G k) (θ j))).add
    (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- The interference-plus-noise covariance matrix $\mathbf{J}_k$ is Hermitian for all
$\sigma \in \mathbb{R}$. -/
theorem isHermitian_interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    (interferenceNoiseCov μ S_T G θ σ k).IsHermitian :=
  (posSemidef_interferenceNoiseCov μ S_T G θ σ k).isHermitian

/-- For nonzero noise standard deviation $\sigma \neq 0$, the interference-plus-noise covariance
matrix $\mathbf{J}_k$ is strictly positive definite. -/
theorem posDef_interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    (interferenceNoiseCov μ S_T G θ σ k).PosDef := by
  unfold interferenceNoiseCov
  rw [eq_real_smul_one]
  exact Matrix.PosDef.posSemidef_add
    (posSemidef_sum_outerProd (Finset.univ.erase k)
      (fun j ↦ channelGainVec μ S_T (G k) (θ j)))
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ))

/-- For $\sigma \neq 0$, $\mathbf{J}_k$ is invertible (`IsUnit`). -/
theorem isUnit_interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    IsUnit (interferenceNoiseCov μ S_T G θ σ k) :=
  (posDef_interferenceNoiseCov μ S_T G θ hσ k).isUnit

/-- For $\sigma \neq 0$, the determinant of $\mathbf{J}_k$ is a unit (nonzero). -/
theorem isUnit_det_interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    IsUnit (interferenceNoiseCov μ S_T G θ σ k).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_interferenceNoiseCov μ S_T G θ hσ k)

/-- For $\sigma \neq 0$, the inverse covariance matrix $\mathbf{J}_k^{-1}$ is strictly positive
definite. -/
theorem posDef_inv_interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    (interferenceNoiseCov μ S_T G θ σ k)⁻¹.PosDef :=
  (posDef_interferenceNoiseCov μ S_T G θ hσ k).inv

/-- The inverse covariance matrix $\mathbf{J}_k^{-1}$ is Hermitian for all
$\sigma \in \mathbb{R}$. -/
theorem isHermitian_inv_interferenceNoiseCov {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    (interferenceNoiseCov μ S_T G θ σ k)⁻¹.IsHermitian :=
  (isHermitian_interferenceNoiseCov μ S_T G θ σ k).inv

/-- Signal-to-interference-plus-noise ratio (SINR) quadratic form
$\mathrm{SINR}_k = \mathrm{Re}\langle \bm{\alpha}_k, \mathbf{J}_k^{-1}\bm{\alpha}_k
\rangle_{\mathbb{C}} = \bm{\alpha}_k^{\mathrm{H}}\mathbf{J}_k^{-1}\bm{\alpha}_k$ of receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def userSINR {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) : ℝ :=
  (⟪alphaVec μ S_T G θ k,
    matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ).re

theorem userSINR_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    userSINR μ S_T G θ σ k =
      (⟪alphaVec μ S_T G θ k,
        matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ).re := by
  rfl

/-- The Hermitian quadratic form $\langle \bm{\alpha}_k, \mathbf{J}_k^{-1}\bm{\alpha}_k
\rangle_{\mathbb{C}}$ has zero imaginary part. -/
theorem im_inner_inv_interferenceNoiseCov_self {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    (⟪alphaVec μ S_T G θ k,
      matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ).im = 0 := by
  have hH := isHermitian_inv_interferenceNoiseCov μ S_T G θ σ k
  have hsymm :
      (starRingEnd ℂ) ⟪alphaVec μ S_T G θ k,
        matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ =
      ⟪alphaVec μ S_T G θ k,
        matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ := by
    rw [inner_conj_symm, inner_matVecMul_left, hH.eq]
  have him := congrArg Complex.im hsymm
  simp only [Complex.conj_im, neg_eq_self] at him
  exact him

/-- The complex inner product $\langle \bm{\alpha}_k, \mathbf{J}_k^{-1}\bm{\alpha}_k
\rangle_{\mathbb{C}}$ equals the real scalar `userSINR` coerced to $\mathbb{C}$. -/
theorem inner_inv_interferenceNoiseCov_self_eq_userSINR {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    ⟪alphaVec μ S_T G θ k,
      matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)⟫_ℂ =
      (userSINR μ S_T G θ σ k : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [im_inner_inv_interferenceNoiseCov_self]

/-- For $\sigma \neq 0$, the user SINR $\bm{\alpha}_k^{\mathrm{H}}\mathbf{J}_k^{-1}\bm{\alpha}_k$
is nonnegative. -/
theorem userSINR_nonneg {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    0 ≤ userSINR μ S_T G θ σ k := by
  have hpos := (posDef_inv_interferenceNoiseCov μ S_T G θ hσ k).posSemidef.re_dotProduct_nonneg
    (alphaVec μ S_T G θ k).ofLp
  simpa [userSINR, inner_matVecMul_eq_dotProduct] using hpos

/-- Rank-one determinant reduction for the CAP-MIMO rate matrix:
$\det(\mathbf{I}_3 + \bm{\alpha}_k\bm{\alpha}_k^{\mathrm{H}}\mathbf{J}_k^{-1}) =
1 + \mathrm{SINR}_k$. -/
theorem det_rateMatrix_eq_one_add_userSINR {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) +
      outerProd (alphaVec μ S_T G θ k) (alphaVec μ S_T G θ k) *
        (interferenceNoiseCov μ S_T G θ σ k)⁻¹).det =
      ((1 + userSINR μ S_T G θ σ k : ℝ) : ℂ) := by
  rw [det_one_add_outerProd_self_mul_of_isHermitian
    (isHermitian_inv_interferenceNoiseCov μ S_T G θ σ k),
    inner_inv_interferenceNoiseCov_self_eq_userSINR]
  push_cast
  ring

/-- For $\sigma \neq 0$, the modulus of the rate-matrix determinant equals $1 + \mathrm{SINR}_k$. -/
theorem norm_det_rateMatrix_eq_one_add_userSINR {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    ‖((1 : Matrix (Fin 3) (Fin 3) ℂ) +
      outerProd (alphaVec μ S_T G θ k) (alphaVec μ S_T G θ k) *
        (interferenceNoiseCov μ S_T G θ σ k)⁻¹).det‖ =
      1 + userSINR μ S_T G θ σ k := by
  rw [det_rateMatrix_eq_one_add_userSINR, Complex.norm_real, Real.norm_of_nonneg]
  linarith [userSINR_nonneg μ S_T G θ hσ k]

/-- Achievable rate $R_k = \log_2 \left|\det(\mathbf{I}_3 +
\bm{\alpha}_k\bm{\alpha}_k^{\mathrm{H}}\mathbf{J}_k^{-1})\right|$ of receiver $k$. -/
@[nolint defsWithUnderscore]
noncomputable def userRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 ‖((1 : Matrix (Fin 3) (Fin 3) ℂ) +
    outerProd (alphaVec μ S_T G θ k) (alphaVec μ S_T G θ k) *
      (interferenceNoiseCov μ S_T G θ σ k)⁻¹).det‖

theorem userRate_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    userRate μ S_T G θ σ k =
      Real.logb 2 ‖((1 : Matrix (Fin 3) (Fin 3) ℂ) +
        outerProd (alphaVec μ S_T G θ k) (alphaVec μ S_T G θ k) *
          (interferenceNoiseCov μ S_T G θ σ k)⁻¹).det‖ := by
  rfl

/-- Total downlink sum-rate $R_{\mathrm{sum}} = \sum_{k=1}^K R_k$ across all $K$ receivers. -/
@[nolint defsWithUnderscore]
noncomputable def sumRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) : ℝ :=
  ∑ k : Fin K, userRate μ S_T G θ σ k

theorem sumRate_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) :
    sumRate μ S_T G θ σ = ∑ k : Fin K, userRate μ S_T G θ σ k := by
  rfl

/-- For $\sigma \neq 0$, receiver $k$'s rate simplifies to
$R_k = \log_2(1 + \bm{\alpha}_k^{\mathrm{H}}\mathbf{J}_k^{-1}\bm{\alpha}_k)$. -/
theorem userRate_eq_logb_one_add_userSINR {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    userRate μ S_T G θ σ k = Real.logb 2 (1 + userSINR μ S_T G θ σ k) := by
  rw [userRate, norm_det_rateMatrix_eq_one_add_userSINR μ S_T G θ hσ k]

/-- For $\sigma \neq 0$, receiver $k$'s achievable rate is nonnegative. -/
theorem userRate_nonneg {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    0 ≤ userRate μ S_T G θ σ k := by
  rw [userRate_eq_logb_one_add_userSINR μ S_T G θ hσ k]
  exact Real.logb_nonneg (by norm_num) (by linarith [userSINR_nonneg μ S_T G θ hσ k])

/-- For $\sigma \neq 0$, the multi-user sum-rate $R_{\mathrm{sum}}$ is nonnegative. -/
theorem sumRate_nonneg {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) :
    0 ≤ sumRate μ S_T G θ σ :=
  Finset.sum_nonneg fun k _ ↦ userRate_nonneg μ S_T G θ hσ k

/-- Interference-free achievable rate $\log_2(1 + \|\bm{\alpha}_k\|^2 / \sigma^2)$ of receiver $k$
when all inter-receiver interference is eliminated. -/
@[nolint defsWithUnderscore]
noncomputable def interferenceFreeUserRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + ‖alphaVec μ S_T G θ k‖ ^ 2 / σ ^ 2)

theorem interferenceFreeUserRate_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (k : Fin K) :
    interferenceFreeUserRate μ S_T G θ σ k =
      Real.logb 2 (1 + ‖alphaVec μ S_T G θ k‖ ^ 2 / σ ^ 2) := by
  rfl

/-- Interference-free sum-rate upper bound $\sum_{k=1}^K \log_2(1 + \|\bm{\alpha}_k\|^2 / \sigma^2)$
across all $K$ receivers. -/
@[nolint defsWithUnderscore]
noncomputable def interferenceFreeSumRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) : ℝ :=
  ∑ k : Fin K, interferenceFreeUserRate μ S_T G θ σ k

theorem interferenceFreeSumRate_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) :
    interferenceFreeSumRate μ S_T G θ σ =
      ∑ k : Fin K, interferenceFreeUserRate μ S_T G θ σ k := by
  rfl

/-- When all interfering patterns $j \neq k$ produce zero channel response at receiver $k$,
receiver $k$'s rate equals the interference-free rate
$\log_2(1 + \|\bm{\alpha}_k\|^2 / \sigma^2)$. -/
theorem userRate_eq_interferenceFreeUserRate_of_ortho {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K)
    (hortho : ∀ j ∈ Finset.univ.erase k, channelGainVec μ S_T (G k) (θ j) = 0) :
    userRate μ S_T G θ σ k = interferenceFreeUserRate μ S_T G θ σ k := by
  rw [userRate_eq_logb_one_add_userSINR μ S_T G θ hσ k, interferenceFreeUserRate]
  congr 1
  congr 1
  have hsum :
      (∑ j ∈ Finset.univ.erase k,
        outerProd (channelGainVec μ S_T (G k) (θ j)) (channelGainVec μ S_T (G k) (θ j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hortho j hj, outerProd_zero_left]
  have hJ : interferenceNoiseCov μ S_T G θ σ k =
      ((σ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [interferenceNoiseCov, hsum]
  have hσc : ((σ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ)
  have hJinv : (interferenceNoiseCov μ S_T G θ σ k)⁻¹ =
      (((σ : ℂ) ^ 2)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [hJ]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hσc, one_mul, one_smul]
  unfold userSINR
  rw [hJinv, matVecMul_smul_left, matVecMul_one, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hcast : ((σ : ℂ) ^ 2)⁻¹ * (‖alphaVec μ S_T G θ k‖ : ℂ) ^ 2 =
      ((‖alphaVec μ S_T G θ k‖ ^ 2 / σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  exact (congrArg Complex.re hcast).trans (Complex.ofReal_re _)

/-- Inter-receiver interference can only reduce SINR: for $\sigma \neq 0$,
$\mathrm{SINR}_k \le \|\bm{\alpha}_k\|^2 / \sigma^2$. -/
theorem userSINR_le_interferenceFree {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    userSINR μ S_T G θ σ k ≤ ‖alphaVec μ S_T G θ k‖ ^ 2 / σ ^ 2 := by
  let J := interferenceNoiseCov μ S_T G θ σ k
  let S := ∑ j ∈ Finset.univ.erase k,
    outerProd (channelGainVec μ S_T (G k) (θ j)) (channelGainVec μ S_T (G k) (θ j))
  let α := alphaVec μ S_T G θ k
  let v := matVecMul J⁻¹ α
  have hJu : IsUnit J.det := isUnit_det_interferenceNoiseCov μ S_T G θ hσ k
  have hJv : matVecMul J v = α := by
    dsimp [v]
    rw [← matVecMul_mul, Matrix.mul_nonsing_inv J hJu, matVecMul_one]
  have hJS : matVecMul J v = matVecMul S v + ((σ : ℂ) ^ 2) • v := by
    change matVecMul (S + ((σ : ℂ) ^ 2) • 1) v = _
    rw [matVecMul_add_left, matVecMul_smul_left, matVecMul_one]
  have hS_pos : 0 ≤ (⟪v, matVecMul S v⟫_ℂ).re := by
    have hpos := (posSemidef_sum_outerProd (Finset.univ.erase k)
      (fun j ↦ channelGainVec μ S_T (G k) (θ j))).re_dotProduct_nonneg v.ofLp
    simpa [S, inner_matVecMul_eq_dotProduct] using hpos
  have hSv_re : (⟪matVecMul S v, v⟫_ℂ).re = (⟪v, matVecMul S v⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hJv_re : (⟪v, matVecMul J v⟫_ℂ).re = userSINR μ S_T G θ σ k := by
    rw [hJv, ← inner_conj_symm, Complex.conj_re]
    rfl
  have hexpand :
      (⟪matVecMul J v, matVecMul J v⟫_ℂ).re =
        ‖matVecMul S v‖ ^ 2 + σ ^ 2 * (⟪v, matVecMul S v⟫_ℂ).re +
          σ ^ 2 * userSINR μ S_T G θ σ k := by
    calc
      (⟪matVecMul J v, matVecMul J v⟫_ℂ).re
          = (⟪matVecMul S v + ((σ : ℂ) ^ 2) • v, matVecMul J v⟫_ℂ).re := by
            rw [← hJS]
      _ = (⟪matVecMul S v, matVecMul S v + ((σ : ℂ) ^ 2) • v⟫_ℂ).re +
            (⟪((σ : ℂ) ^ 2) • v, matVecMul J v⟫_ℂ).re := by
            rw [inner_add_left, Complex.add_re, hJS]
      _ = (⟪matVecMul S v, matVecMul S v⟫_ℂ).re +
            (⟪matVecMul S v, ((σ : ℂ) ^ 2) • v⟫_ℂ).re +
            (⟪((σ : ℂ) ^ 2) • v, matVecMul J v⟫_ℂ).re := by
            rw [inner_add_right, Complex.add_re]
      _ = ‖matVecMul S v‖ ^ 2 + σ ^ 2 * (⟪v, matVecMul S v⟫_ℂ).re +
            σ ^ 2 * userSINR μ S_T G θ σ k := by
            have h1 : (⟪matVecMul S v, matVecMul S v⟫_ℂ).re = ‖matVecMul S v‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K]
              norm_cast
            have h2 : (⟪matVecMul S v, ((σ : ℂ) ^ 2) • v⟫_ℂ).re =
                σ ^ 2 * (⟪v, matVecMul S v⟫_ℂ).re := by
              rw [inner_smul_right]
              have hsc : ((σ : ℂ) ^ 2) = ((σ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
              rw [hsc, Complex.re_ofReal_mul, hSv_re]
            have h3 : (⟪((σ : ℂ) ^ 2) • v, matVecMul J v⟫_ℂ).re =
                σ ^ 2 * userSINR μ S_T G θ σ k := by
              rw [inner_smul_left]
              have hsc : (starRingEnd ℂ) ((σ : ℂ) ^ 2) = ((σ ^ 2 : ℝ) : ℂ) := by
                simp
              rw [hsc, Complex.re_ofReal_mul, hJv_re]
            rw [h1, h2, h3]
  have hnorm_α : (⟪matVecMul J v, matVecMul J v⟫_ℂ).re = ‖α‖ ^ 2 := by
    rw [hJv, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hle : σ ^ 2 * userSINR μ S_T G θ σ k ≤ ‖α‖ ^ 2 := by
    rw [← hnorm_α, hexpand]
    have hsq : 0 ≤ ‖matVecMul S v‖ ^ 2 := sq_nonneg _
    have hmul : 0 ≤ σ ^ 2 * (⟪v, matVecMul S v⟫_ℂ).re := mul_nonneg (sq_nonneg σ) hS_pos
    linarith
  rw [le_div_iff₀ (sq_pos_of_ne_zero hσ), mul_comm]
  exact hle

/-- Receiver $k$'s achievable rate is bounded above by its interference-free rate. -/
theorem userRate_le_interferenceFreeUserRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    userRate μ S_T G θ σ k ≤ interferenceFreeUserRate μ S_T G θ σ k := by
  rw [userRate_eq_logb_one_add_userSINR μ S_T G θ hσ k, interferenceFreeUserRate]
  refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
  · linarith [userSINR_nonneg μ S_T G θ hσ k]
  · linarith [userSINR_le_interferenceFree μ S_T G θ hσ k]

/-- The multi-user sum-rate $R_{\mathrm{sum}}$ is bounded above by the interference-free
sum-rate. -/
theorem sumRate_le_interferenceFreeSumRate {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) :
    sumRate μ S_T G θ σ ≤ interferenceFreeSumRate μ S_T G θ σ :=
  Finset.sum_le_sum fun k _ ↦ userRate_le_interferenceFreeUserRate μ S_T G θ hσ k

/-- Transmit pattern power $\int_{\mathcal{S}_{\mathrm{T}}} \|\bm{\theta}_k(\mathbf{s})\|^2
\,\mathrm{d}\mathbf{s}$ of pattern $k$. -/
@[nolint defsWithUnderscore]
noncomputable def patternPower (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) : ℝ :=
  ∫ s in S_T, ‖θ_k s‖ ^ 2 ∂μ

theorem patternPower_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    patternPower μ S_T θ_k = ∫ s in S_T, ‖θ_k s‖ ^ 2 ∂μ := by
  rfl

/-- Pattern power is always nonnegative. -/
theorem patternPower_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    0 ≤ patternPower μ S_T θ_k := by
  unfold patternPower
  exact MeasureTheory.integral_nonneg fun s ↦ sq_nonneg ‖θ_k s‖

/-- Total CAP-MIMO transmit power $\sum_{k=1}^K \int_{\mathcal{S}_{\mathrm{T}}}
\|\bm{\theta}_k(\mathbf{s})\|^2\,\mathrm{d}\mathbf{s}$ across all $K$ patterns. -/
@[nolint defsWithUnderscore]
noncomputable def totalTransmitPower {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) : ℝ :=
  ∑ k : Fin K, patternPower μ S_T (θ k)

theorem totalTransmitPower_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    totalTransmitPower μ S_T θ = ∑ k : Fin K, patternPower μ S_T (θ k) := by
  rfl

/-- Total transmit power is always nonnegative. -/
theorem totalTransmitPower_nonneg {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    0 ≤ totalTransmitPower μ S_T θ :=
  Finset.sum_nonneg fun k _ ↦ patternPower_nonneg μ S_T (θ k)

/-- Transmit power constraint $\bm{\theta}_k \in L^2(\mathcal{S}_{\mathrm{T}}, \mu)$ for all
$k$ and $\sum_{k=1}^K \int_{\mathcal{S}_{\mathrm{T}}} \|\bm{\theta}_k(\mathbf{s})\|^2\,
\mathrm{d}\mu(\mathbf{s}) \le P_{\mathrm{T}}$, ruling out totalized zero-integral
non-$L^2$ patterns. -/
@[nolint defsWithUnderscore]
def IsPowerFeasible {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (P_T : ℝ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) : Prop :=
  (∀ k : Fin K, MemLp (θ k) 2 (μ.restrict S_T)) ∧ totalTransmitPower μ S_T θ ≤ P_T

@[simp, grind =]
theorem isPowerFeasible_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (P_T : ℝ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsPowerFeasible μ S_T P_T θ ↔
      (∀ k : Fin K, MemLp (θ k) 2 (μ.restrict S_T)) ∧ totalTransmitPower μ S_T θ ≤ P_T :=
  Iff.rfl

/-- Every pattern in a power-feasible profile is square-integrable on $\mathcal{S}_{\mathrm{T}}$. -/
theorem memLp_of_isPowerFeasible {K : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {S_T : Set (EuclideanSpace ℝ (Fin 3))} {P_T : ℝ}
    {θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (h : IsPowerFeasible μ S_T P_T θ) (k : Fin K) :
    MemLp (θ k) 2 (μ.restrict S_T) :=
  h.1 k

/-- Every power-feasible profile satisfies `totalTransmitPower μ S_T θ ≤ P_T`. -/
theorem totalTransmitPower_le_of_isPowerFeasible {K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {P_T : ℝ} {θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (h : IsPowerFeasible μ S_T P_T θ) :
    totalTransmitPower μ S_T θ ≤ P_T :=
  h.2

/-- Any $L^2(\mathcal{S}_{\mathrm{T}}, \mu)$ function has integrable squared norm on
$\mathcal{S}_{\mathrm{T}}$. -/
theorem integrableOn_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : MemLp f 2 (μ.restrict S_T)) :
    IntegrableOn (fun s ↦ ‖f s‖ ^ 2) S_T μ := by
  simpa [IntegrableOn] using hf.integrable_norm_rpow (by norm_num) (by norm_num)

/-- Any function continuous on a compact set $S_T$ of finite measure is $L^2$ on
$(S_T, \mu)$. -/
theorem memLp_two_of_isCompact_continuousOn {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact S_T) (hμ : μ S_T ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : ContinuousOn f S_T) :
    MemLp f 2 (μ.restrict S_T) := by
  have : IsFiniteMeasure (μ.restrict S_T) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hμ.lt_top⟩
  exact (hf.memLp_top_restrict_of_subset_isCompact hK hK.isClosed.measurableSet
    Set.Subset.rfl).mono_exponent le_top

/-- Any continuous globally bounded function on a finite-measure set $S_T$ is $L^2$ on
$(S_T, \mu)$. -/
theorem memLp_two_of_continuous_bound {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hμ : μ S_T ≠ ⊤) {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Continuous f)
    (C : ℝ) (hC : ∀ s, ‖f s‖ ≤ C) :
    MemLp f 2 (μ.restrict S_T) := by
  have : IsFiniteMeasure (μ.restrict S_T) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hμ.lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Any continuous function bounded on a measurable finite-measure set $S_T$ is $L^2$ on
$(S_T, \mu)$. -/
theorem memLp_two_of_continuousOn_bound {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : MeasurableSet S_T) (hμ : μ S_T ≠ ⊤) {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : ContinuousOn f S_T) (C : ℝ) (hC : ∀ s ∈ S_T, ‖f s‖ ≤ C) :
    MemLp f 2 (μ.restrict S_T) := by
  have : IsFiniteMeasure (μ.restrict S_T) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hμ.lt_top⟩
  refine MemLp.of_bound (hf.aestronglyMeasurable hS) C ?_
  filter_upwards [ae_restrict_mem hS] with s hs using hC s hs

/-- Any constant vector field on a finite-measure set $S_T$ is $L^2$ on $(S_T, \mu)$. -/
theorem memLp_two_const_of_ne_top {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hμ : μ S_T ≠ ⊤) (c : E) :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) 2 (μ.restrict S_T) := by
  have : IsFiniteMeasure (μ.restrict S_T) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hμ.lt_top⟩
  exact memLp_const c

/-- Compactly supported continuous patterns satisfying the total power budget are power-feasible.
-/
theorem isPowerFeasible_of_isCompact_continuousOn {K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact S_T) (hμ : μ S_T ≠ ⊤) {P_T : ℝ}
    {θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hcont : ∀ k : Fin K, ContinuousOn (θ k) S_T)
    (hpow : totalTransmitPower μ S_T θ ≤ P_T) :
    IsPowerFeasible μ S_T P_T θ :=
  ⟨fun k ↦ memLp_two_of_isCompact_continuousOn hK hμ (hcont k), hpow⟩

/-- Constant vector patterns on a finite-measure aperture satisfying the total power budget are
power-feasible. -/
theorem isPowerFeasible_const_of_ne_top {K : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    (hμ : μ S_T ≠ ⊤) {P_T : ℝ}
    (v : Fin K → EuclideanSpace ℂ (Fin 3))
    (hpow : totalTransmitPower μ S_T (fun k _ ↦ v k) ≤ P_T) :
    IsPowerFeasible μ S_T P_T (fun k _ ↦ v k) :=
  ⟨fun k ↦ memLp_two_const_of_ne_top hμ (v k), hpow⟩

private theorem memLp_two_coord_of_memLp_two
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hf : MemLp f 2 (μ.restrict S_T)) (l : Fin 3) :
    MemLp (fun s ↦ f s l) 2 (μ.restrict S_T) := by
  let projL : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
    { toFun := fun v ↦ v l
      map_add' := fun u v ↦ rfl
      map_smul' := fun c v ↦ rfl
      cont := PiLp.continuous_apply 2 _ l }
  exact projL.comp_memLp' hf

/-- Product integrability of $\mathbf{G}_k(\mathbf{s})\bm{\theta}_j(\mathbf{s})$ when every
entry of $\mathbf{G}_k$ and the pattern $\bm{\theta}_j$ lie in $L^2(\mathcal{S}_{\mathrm{T}},
\mu)$. -/
theorem integrableOn_matVecMul_of_entrywise_memLp_two
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hG : ∀ i l : Fin 3, MemLp (fun s ↦ G_k s i l) 2 (μ.restrict S_T))
    (hθ : MemLp θ_j 2 (μ.restrict S_T)) :
    IntegrableOn (fun s ↦ matVecMul (G_k s) (θ_j s)) S_T μ := by
  have hcomp : ∀ i : Fin 3, IntegrableOn (fun s ↦ matVecMul (G_k s) (θ_j s) i) S_T μ := by
    intro i
    have hsum :
        (fun s ↦ matVecMul (G_k s) (θ_j s) i) =
          fun s ↦ ∑ l : Fin 3, G_k s i l * θ_j s l := by
      ext s
      simp [matVecMul_apply, mulVec, dotProduct]
    rw [hsum]
    refine integrable_finsetSum Finset.univ fun l _ ↦ ?_
    exact (hG i l).integrable_mul (memLp_two_coord_of_memLp_two hθ l)
  have hdecomp :
      (fun s ↦ matVecMul (G_k s) (θ_j s)) =
        fun s ↦ ∑ i : Fin 3, matVecMul (G_k s) (θ_j s) i • EuclideanSpace.single i (1 : ℂ) := by
    ext s j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (hcomp i).smul_const (EuclideanSpace.single i (1 : ℂ))

/-- Product integrability of $\mathbf{G}_k(\mathbf{s})\bm{\theta}_j(\mathbf{s})$ when both
$\mathbf{G}_k$ (with elementwise matrix norm) and $\bm{\theta}_j$ lie in
$L^2(\mathcal{S}_{\mathrm{T}}, \mu)$. -/
theorem integrableOn_matVecMul_of_memLp_two
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hG : MemLp G_k 2 (μ.restrict S_T))
    (hθ : MemLp θ_j 2 (μ.restrict S_T)) :
    IntegrableOn (fun s ↦ matVecMul (G_k s) (θ_j s)) S_T μ := by
  refine integrableOn_matVecMul_of_entrywise_memLp_two (fun i l ↦ ?_) hθ
  let entryL : Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M i l
      map_add' := fun A B ↦ rfl
      map_smul' := fun c M ↦ rfl
      cont := (continuous_apply l).comp (continuous_apply i) }
  exact entryL.comp_memLp' hG

/-- Optimality predicate for the original CAP-MIMO sum-rate maximization problem $\mathcal{P}_o$:
$\bm{\theta}_{\mathrm{opt}}$ satisfies the transmit power budget $P_{\mathrm{T}}$ and achieves at
least the sum-rate of any power-feasible pattern family $\bm{\theta}$. -/
@[nolint defsWithUnderscore]
def IsOriginalSumRateOptimal {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (σ P_T : ℝ)
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) : Prop :=
  IsPowerFeasible μ S_T P_T θ_opt ∧
    ∀ θ, IsPowerFeasible μ S_T P_T θ → sumRate μ S_T G θ σ ≤ sumRate μ S_T G θ_opt σ

@[simp, grind =]
theorem isOriginalSumRateOptimal_iff {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (σ P_T : ℝ)
    (θ_opt : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    IsOriginalSumRateOptimal μ S_T G σ P_T θ_opt ↔
      IsPowerFeasible μ S_T P_T θ_opt ∧
        ∀ θ, IsPowerFeasible μ S_T P_T θ → sumRate μ S_T G θ σ ≤ sumRate μ S_T G θ_opt σ :=
  Iff.rfl

/-! ### Section IV-A: 3D Bounding Box and 2D Planar Aperture Geometry -/

/-- Centered 3D rectangular bounding box
$\{\mathbf{s} \in \mathbb{R}^3 \mid \forall i \in \{x, y, z\},\; |s_i| \le L_i / 2\}$. -/
@[nolint defsWithUnderscore]
def apertureBox3D (L : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {s | ∀ i : Fin 3, |s i| ≤ L i / 2}

@[simp, grind =]
theorem mem_apertureBox3D_iff (L : Fin 3 → ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    s ∈ apertureBox3D L ↔ ∀ i : Fin 3, |s i| ≤ L i / 2 :=
  Iff.rfl

/-- Centered 2D planar transmit aperture deployed on the $xy$-plane:
$\mathcal{S}_{\mathrm{T}} = \{(s_x, s_y, s_z) \in \mathbb{R}^3 \mid
|s_x| \le L_x / 2,\; |s_y| \le L_y / 2,\; s_z = 0\}$. -/
@[nolint defsWithUnderscore]
def planarAperture2D (L_x L_y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {s | |s 0| ≤ L_x / 2 ∧ |s 1| ≤ L_y / 2 ∧ s 2 = 0}

@[simp, grind =]
theorem mem_planarAperture2D_iff (L_x L_y : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    s ∈ planarAperture2D L_x L_y ↔ |s 0| ≤ L_x / 2 ∧ |s 1| ≤ L_y / 2 ∧ s 2 = 0 :=
  Iff.rfl

/-- The 2D planar aperture $\mathcal{S}_{\mathrm{T}}$ is contained in the 3D bounding box with
nonnegative thickness $L_z \ge 0$. -/
theorem planarAperture2D_subset_apertureBox3D (L_x L_y L_z : ℝ) (hLz : 0 ≤ L_z) :
    planarAperture2D L_x L_y ⊆ apertureBox3D ![L_x, L_y, L_z] := by
  intro s hs
  rw [mem_planarAperture2D_iff] at hs
  rw [mem_apertureBox3D_iff]
  intro i
  fin_cases i
  · exact hs.1
  · exact hs.2.1
  · change |s 2| ≤ L_z / 2
    rw [hs.2.2, abs_zero]
    linarith

end Papers.arxiv_2203_14264

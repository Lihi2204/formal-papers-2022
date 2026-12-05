module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Derr, Chris H. Rycroft, "A
   projection method for porous media flow", arXiv:2206.14379 (v1),
   https://arxiv.org/abs/2206.14379. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constitutive Stress Laws and Reference Map Kinematics

Formalization of Section 3.5 (*Stress specification*, Eqs. 42–45) of Nicholas J. Derr and
Chris H. Rycroft, *"A projection method for porous media flow"*, `arXiv:2206.14379v1`, proven
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Reference Map Technique (RMT) kinematics**: `leftCauchyGreen`, `isSymm_leftCauchyGreen`,
  `posSemidef_leftCauchyGreen`, `leftCauchyGreen_conj_orthogonal`, `invDeformationMatrix`,
  `invDeformationMatrix_mul_deformationMatrix`, `deformationMatrix_eq_inv_invDeformationMatrix`,
  `solidMaterialDeriv`, `deriv_timeLagrangian_eq_zero_of_const`,
  `solidMaterialDeriv_referenceMap_eq_zero`, and `euclidean_advection_referenceMap_eq_zero`.
- **Neo-Hookean elastic Cauchy stress**: `neoHookeanStress`, `isSymm_neoHookeanStress`,
  `neoHookeanStress_one`, `trace_neoHookeanStress`, `deviatoric_neoHookeanStress`,
  `neoHookeanStress_of_det_eq_one`, `neoHookeanStress_conj_orthogonal`, and
  `neoHookeanStress_mul_right_orthogonal`.
- **Volume-fraction Jacobian identity**: `hasDerivAt_phi_mul_jacobian_eq_zero`,
  `phi_mul_jacobian_eq_init`, `jacobian_eq_init_div_phi`,
  `jacobian_eq_init_div_phi_of_trajectory`, `jacobian_lt_one_iff_init_lt_phi`,
  `one_lt_jacobian_iff_phi_lt_init`, and `jacobian_eq_one_iff_phi_eq_init`.
- **Kelvin–Voigt viscous stress and dissipation**: `strainRateTensor`, `kelvinVoigtStress`,
  `isSymm_kelvinVoigtStress`, `trace_kelvinVoigtStress`, `deviatoric_kelvinVoigtStress`,
  `kelvinVoigtStress_conj_orthogonal`, `viscoelasticStress`, `frobenius_inner_kelvinVoigtStress`,
  `frobenius_inner_kelvinVoigtStress_nonneg`, and `frobenius_inner_kelvinVoigtStress_pos`.

## Source correspondence

- `main_arxiv.tex`, Section 3.5 (`\paragraph{Stress specification}`):
  - Line 450: total stress decomposition $\boldsymbol{\sigma} = \boldsymbol{\sigma}_e +
    \boldsymbol{\sigma}_v$ (`viscoelasticStress`).
  - Lines 458–461: deformation gradient $\mathbf{F}$ (`Continuum.deformationGrad`,
    `Matrix.deformationMatrix`) and left/right Cauchy–Green tensors $\mathbf{B} = \mathbf{F}
    \mathbf{F}^\mathsf{T}$, $\mathbf{C} = \mathbf{F}^\mathsf{T} \mathbf{F}$ (`leftCauchyGreen`,
    `Matrix.rightCauchyGreen`).
  - Lines 464–469, Eq. 42: inverse reference map $\mathbf{X} = \boldsymbol{\chi}[t]^{-1}$,
    $\mathbf{F}^{-1} = \partial \mathbf{X} / \partial \mathbf{x}$ (`invDeformationMatrix`), and
    material advection constraint $D^s \mathbf{X} / Dt = 0$
    (`solidMaterialDeriv_referenceMap_eq_zero`).
  - Lines 473–476, Eq. 43: neo-Hookean elastic stress $\boldsymbol{\sigma}_e$ (`neoHookeanStress`).
  - Lines 479–484, Eq. 44 (`\eqref{eq:J_to_phi}`): volume-fraction Jacobian relation
    $J = \phi_0 / \phi$ (`jacobian_eq_init_div_phi`) and contraction/expansion regimes.
  - Lines 486–491, Eq. 45 (`\eqref{eq:gel:visc}`): deformation-rate tensor $\mathbf{D}$
    (`strainRateTensor`) and Kelvin–Voigt viscous stress $\boldsymbol{\sigma}_v$
    (`kelvinVoigtStress`) with Clausius–Duhem dissipation
    (`frobenius_inner_kelvinVoigtStress_nonneg`).

## Formalization notes

- In Section 3.5 (line 484 of `arXiv:2206.14379v1`), solid contraction is parenthetically written
  as `($J < 0$)` rather than `($0 < J < 1$)`. Under $J = \phi_0 / \phi$ with $\phi_0 > 0$ and
  $\phi > 0$, the determinant $J$ is strictly positive, contraction ($\phi > \phi_0$) corresponds
  to $0 < J < 1$ (`jacobian_lt_one_iff_init_lt_phi`), and expansion ($\phi < \phi_0$) corresponds
  to $1 < J$ (`one_lt_jacobian_iff_phi_lt_init`).
-/

public section

namespace Papers.arxiv_2206_14379

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma orthogonal_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp hQ)

private lemma orthogonal_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp hQ)

private lemma frobenius_inner_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_one, Matrix.one_mul]

/-! ### Reference Map Technique (RMT) Kinematics -/

section LeftCauchyGreen

/-- The left Cauchy–Green deformation tensor `B = F * Fᵀ` of a real matrix `F : Matrix m n ℝ`. -/
def leftCauchyGreen {m n : Type*} [Fintype n] (F : Matrix m n ℝ) : Matrix m m ℝ := F * Fᵀ

theorem leftCauchyGreen_def {m n : Type*} [Fintype n] (F : Matrix m n ℝ) :
    leftCauchyGreen F = F * Fᵀ := by rfl

@[simp, grind =]
theorem leftCauchyGreen_apply {m n : Type*} [Fintype n] (F : Matrix m n ℝ) (i j : m) :
    leftCauchyGreen F i j = ∑ k : n, F i k * F j k := by
  simp only [leftCauchyGreen_def, Matrix.mul_apply, transpose_apply]

@[simp, grind =]
theorem leftCauchyGreen_zero {m n : Type*} [Fintype n] :
    leftCauchyGreen (0 : Matrix m n ℝ) = 0 := by simp [leftCauchyGreen_def]

@[simp, grind =]
theorem leftCauchyGreen_one {n : Type*} [Fintype n] [DecidableEq n] :
    leftCauchyGreen (1 : Matrix n n ℝ) = 1 := by simp [leftCauchyGreen_def]

/-- Transpose duality `leftCauchyGreen Fᵀ = Matrix.rightCauchyGreen F`. -/
theorem leftCauchyGreen_transpose_eq_rightCauchyGreen {m n : Type*} [Fintype m]
    (F : Matrix m n ℝ) : leftCauchyGreen Fᵀ = Matrix.rightCauchyGreen F := by
  rw [leftCauchyGreen_def, transpose_transpose, Matrix.rightCauchyGreen_def]

/-- The left Cauchy–Green tensor `F * Fᵀ` is symmetric. -/
theorem isSymm_leftCauchyGreen {m n : Type*} [Fintype n] (F : Matrix m n ℝ) :
    (leftCauchyGreen F).IsSymm := by
  rw [IsSymm, leftCauchyGreen_def, transpose_mul, transpose_transpose]

/-- The left Cauchy–Green tensor `F * Fᵀ` is positive semidefinite. -/
theorem posSemidef_leftCauchyGreen {m n : Type*} [Finite m] [Fintype n] (F : Matrix m n ℝ) :
    (leftCauchyGreen F).PosSemidef := by
  rw [← transpose_transpose F, leftCauchyGreen_transpose_eq_rightCauchyGreen]
  exact Matrix.posSemidef_rightCauchyGreen Fᵀ

/-- For an invertible square matrix `F`, `leftCauchyGreen F` is positive definite. -/
theorem posDef_leftCauchyGreen_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : IsUnit F) : (leftCauchyGreen F).PosDef := by
  rw [← transpose_transpose F, leftCauchyGreen_transpose_eq_rightCauchyGreen]
  exact Matrix.posDef_rightCauchyGreen_of_isUnit
    ((isUnit_iff_isUnit_det Fᵀ).mpr
      (by rw [Matrix.det_transpose]; exact (isUnit_iff_isUnit_det F).mp hF))

/-- Spatial observer transformation law `leftCauchyGreen (Q * F) = Q * leftCauchyGreen F * Qᵀ`. -/
theorem leftCauchyGreen_conj_orthogonal {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m m ℝ) (F : Matrix m n ℝ) :
    leftCauchyGreen (Q * F) = Q * leftCauchyGreen F * Qᵀ := by
  calc leftCauchyGreen (Q * F) = (Q * F) * (Q * F)ᵀ := leftCauchyGreen_def _
    _ = (Q * F) * (Fᵀ * Qᵀ) := by rw [transpose_mul]
    _ = Q * (F * Fᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * leftCauchyGreen F * Qᵀ := by rw [← leftCauchyGreen_def]

/-- Material frame-indifference of `leftCauchyGreen` under right orthogonal rotation
`Q ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem leftCauchyGreen_mul_of_mem_orthogonalGroup {m n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (F : Matrix m n ℝ) :
    leftCauchyGreen (F * Q) = leftCauchyGreen F := by
  calc leftCauchyGreen (F * Q) = (F * Q) * (F * Q)ᵀ := leftCauchyGreen_def _
    _ = (F * Q) * (Qᵀ * Fᵀ) := by rw [transpose_mul]
    _ = F * (Q * Qᵀ) * Fᵀ := by simp only [Matrix.mul_assoc]
    _ = F * (1 : Matrix n n ℝ) * Fᵀ := by rw [orthogonal_mul_transpose_self hQ]
    _ = leftCauchyGreen F := by rw [Matrix.mul_one, ← leftCauchyGreen_def]

end LeftCauchyGreen

section InverseReferenceMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse deformation gradient matrix `F⁻¹ = ∂X/∂x` computed from the Eulerian reference map
`X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`. -/
noncomputable def invDeformationMatrix
    (X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.deformationMatrix X x

theorem invDeformationMatrix_def
    (X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    invDeformationMatrix X x = Matrix.deformationMatrix X x := by rfl

@[simp, grind =]
theorem invDeformationMatrix_mulVec
    (X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x v : EuclideanSpace ℝ ι) :
    (invDeformationMatrix X x).toEuclideanLin v = fderiv ℝ X x v :=
  Matrix.deformationMatrix_mulVec X x v

/-- Inverse deformation gradient product identity: if `X (χ ξ) = ξ` in a neighborhood of `ξ₀`
with `χ` differentiable at `ξ₀` and `X` differentiable at `χ ξ₀`, then
`invDeformationMatrix X (χ ξ₀) * Matrix.deformationMatrix χ ξ₀ = 1`. -/
theorem invDeformationMatrix_mul_deformationMatrix
    {X χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ξ₀ : EuclideanSpace ℝ ι}
    (hinv : ∀ᶠ ξ in nhds ξ₀, X (χ ξ) = ξ)
    (hχ : DifferentiableAt ℝ χ ξ₀) (hX : DifferentiableAt ℝ X (χ ξ₀)) :
    invDeformationMatrix X (χ ξ₀) * Matrix.deformationMatrix χ ξ₀ = 1 := by
  have hcomp_eq : (X ∘ χ) = fun x ↦ X (χ x) := rfl
  rw [invDeformationMatrix_def, ← Matrix.deformationMatrix_comp hX hχ,
    Matrix.deformationMatrix_def, hcomp_eq, Filter.EventuallyEq.fderiv_eq hinv,
    ← Matrix.deformationMatrix_def]
  exact Matrix.deformationMatrix_id ξ₀

/-- Under a local left-inverse reference map `X (χ ξ) = ξ`, `invDeformationMatrix X (χ ξ₀)` is
invertible (`IsUnit`). -/
theorem isUnit_invDeformationMatrix
    {X χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ξ₀ : EuclideanSpace ℝ ι}
    (hinv : ∀ᶠ ξ in nhds ξ₀, X (χ ξ) = ξ)
    (hχ : DifferentiableAt ℝ χ ξ₀) (hX : DifferentiableAt ℝ X (χ ξ₀)) :
    IsUnit (invDeformationMatrix X (χ ξ₀)) := by
  have hmul := invDeformationMatrix_mul_deformationMatrix hinv hχ hX
  have hdet : (invDeformationMatrix X (χ ξ₀)).det * (Matrix.deformationMatrix χ ξ₀).det = 1 := by
    rw [← det_mul, hmul, det_one]
  rw [isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- Under a local left-inverse reference map `X (χ ξ) = ξ`, `Matrix.deformationMatrix χ ξ₀` is
invertible (`IsUnit`). -/
theorem isUnit_deformationMatrix_of_leftInverse
    {X χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ξ₀ : EuclideanSpace ℝ ι}
    (hinv : ∀ᶠ ξ in nhds ξ₀, X (χ ξ) = ξ)
    (hχ : DifferentiableAt ℝ χ ξ₀) (hX : DifferentiableAt ℝ X (χ ξ₀)) :
    IsUnit (Matrix.deformationMatrix χ ξ₀) := by
  have hmul := invDeformationMatrix_mul_deformationMatrix hinv hχ hX
  have hdet : (invDeformationMatrix X (χ ξ₀)).det * (Matrix.deformationMatrix χ ξ₀).det = 1 := by
    rw [← det_mul, hmul, det_one]
  rw [isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)

/-- If `invDeformationMatrix X x * F = 1` and `IsUnit (invDeformationMatrix X x)`, then
`F = (invDeformationMatrix X x)⁻¹`. -/
theorem deformationMatrix_eq_inv_of_isUnit
    {X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    {F : Matrix ι ι ℝ} (hF : invDeformationMatrix X x * F = 1)
    (hU : IsUnit (invDeformationMatrix X x)) :
    F = (invDeformationMatrix X x)⁻¹ := by
  calc F = 1 * F := (Matrix.one_mul F).symm
    _ = ((invDeformationMatrix X x)⁻¹ * invDeformationMatrix X x) * F := by
      rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU)]
    _ = (invDeformationMatrix X x)⁻¹ * (invDeformationMatrix X x * F) := Matrix.mul_assoc _ _ _
    _ = (invDeformationMatrix X x)⁻¹ := by rw [hF, Matrix.mul_one]

/-- Recovery of the deformation gradient `F = (∂X/∂x)⁻¹` from the inverse reference map `X`. -/
theorem deformationMatrix_eq_inv_invDeformationMatrix
    {X χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ξ₀ : EuclideanSpace ℝ ι}
    (hinv : ∀ᶠ ξ in nhds ξ₀, X (χ ξ) = ξ)
    (hχ : DifferentiableAt ℝ χ ξ₀) (hX : DifferentiableAt ℝ X (χ ξ₀)) :
    Matrix.deformationMatrix χ ξ₀ = (invDeformationMatrix X (χ ξ₀))⁻¹ :=
  deformationMatrix_eq_inv_of_isUnit
    (invDeformationMatrix_mul_deformationMatrix hinv hχ hX)
    (isUnit_invDeformationMatrix hinv hχ hX)

/-- Right-inverse identity `Matrix.deformationMatrix χ ξ₀ * invDeformationMatrix X (χ ξ₀) = 1`
implied by `X (χ ξ) = ξ` near `ξ₀`. -/
theorem deformationMatrix_mul_invDeformationMatrix
    {X χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ξ₀ : EuclideanSpace ℝ ι}
    (hinv : ∀ᶠ ξ in nhds ξ₀, X (χ ξ) = ξ)
    (hχ : DifferentiableAt ℝ χ ξ₀) (hX : DifferentiableAt ℝ X (χ ξ₀)) :
    Matrix.deformationMatrix χ ξ₀ * invDeformationMatrix X (χ ξ₀) = 1 := by
  rw [deformationMatrix_eq_inv_invDeformationMatrix hinv hχ hX]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_invDeformationMatrix hinv hχ hX))

end InverseReferenceMap

section MaterialAdvection

/-- Solid material derivative `D^s ψ / Dt = ∂_t ψ + (D_x ψ) v_s` of a time-dependent field `ψ`
along the solid velocity field `v_s`. -/
noncomputable def solidMaterialDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : E → ℝ → F) (vs : E → ℝ → E) (x : E) (t : ℝ) : F :=
  deriv (fun s ↦ ψ x s) t + Continuum.deformationGrad (fun y ↦ ψ y t) x (vs x t)

theorem solidMaterialDeriv_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : E → ℝ → F) (vs : E → ℝ → E) (x : E) (t : ℝ) :
    solidMaterialDeriv ψ vs x t =
      deriv (fun s ↦ ψ x s) t + Continuum.deformationGrad (fun y ↦ ψ y t) x (vs x t) := by rfl

/-- Total time-derivative chain rule along a Lagrangian trajectory: if `X (χ ξ t) t = ξ` near `t₀`
with `X` jointly Fréchet differentiable at `(χ ξ t₀, t₀)` and `t ↦ χ ξ t` differentiable at `t₀`,
then `∂_t X(χ(ξ, t₀), t₀) + D_x X(χ(ξ, t₀), t₀) (∂_t χ(ξ, t₀)) = 0`. -/
theorem deriv_timeLagrangian_eq_zero_of_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X χ : E → ℝ → E} {ξ : E} {t₀ : ℝ}
    (hX : DifferentiableAt ℝ (Function.uncurry X) (χ ξ t₀, t₀))
    (hχ : DifferentiableAt ℝ (fun t ↦ χ ξ t) t₀)
    (hinv : ∀ᶠ t in nhds t₀, X (χ ξ t) t = ξ) :
    deriv (fun s ↦ X (χ ξ t₀) s) t₀ +
      Continuum.deformationGrad (fun y ↦ X y t₀) (χ ξ t₀) (deriv (fun s ↦ χ ξ s) t₀) = 0 := by
  have hpair : HasDerivAt (fun t ↦ (χ ξ t, t)) (deriv (fun s ↦ χ ξ s) t₀, (1 : ℝ)) t₀ :=
    hχ.hasDerivAt.prodMk (hasDerivAt_id t₀)
  have hcomp : HasDerivAt (Function.uncurry X ∘ fun t ↦ (χ ξ t, t))
      (fderiv ℝ (Function.uncurry X) (χ ξ t₀, t₀) (deriv (fun s ↦ χ ξ s) t₀, (1 : ℝ))) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun t ↦ (χ ξ t, t)) t₀ hX.hasFDerivAt hpair
  have hzero : deriv (Function.uncurry X ∘ fun t ↦ (χ ξ t, t)) t₀ = 0 := by
    have heq : (Function.uncurry X ∘ fun t ↦ (χ ξ t, t)) = fun t ↦ X (χ ξ t) t := rfl
    rw [heq, Filter.EventuallyEq.deriv_eq hinv, deriv_const]
  have hsplit : (deriv (fun s ↦ χ ξ s) t₀, (1 : ℝ)) =
      (deriv (fun s ↦ χ ξ s) t₀, (0 : ℝ)) + ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  have ht_slice : HasDerivAt (fun s ↦ X (χ ξ t₀) s)
      (fderiv ℝ (Function.uncurry X) (χ ξ t₀, t₀) ((0 : E), (1 : ℝ))) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (χ ξ t₀, s)) t₀ hX.hasFDerivAt
      ((hasDerivAt_const t₀ (χ ξ t₀)).prodMk (hasDerivAt_id t₀))
  have hx_slice : HasFDerivAt (fun y ↦ X y t₀)
      ((fderiv ℝ (Function.uncurry X) (χ ξ t₀, t₀)).comp
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) (χ ξ t₀) :=
    HasFDerivAt.comp (f := fun y ↦ (y, t₀)) (χ ξ t₀) hX.hasFDerivAt
      ((hasFDerivAt_id (χ ξ t₀)).prodMk (hasFDerivAt_const t₀ (χ ξ t₀)))
  rw [ht_slice.deriv, Continuum.deformationGrad_def, hx_slice.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, add_comm,
    ← map_add, ← hsplit, ← hcomp.deriv, hzero]

/-- Advection constraint `D^s X / Dt = 0` for the inverse reference map `X` along a solid trajectory
`∂_t χ(ξ, t₀) = v_s(χ(ξ, t₀), t₀)`. -/
theorem solidMaterialDeriv_referenceMap_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X χ vs : E → ℝ → E} {ξ : E} {t₀ : ℝ}
    (hX : DifferentiableAt ℝ (Function.uncurry X) (χ ξ t₀, t₀))
    (hχ : DifferentiableAt ℝ (fun t ↦ χ ξ t) t₀)
    (hinv : ∀ᶠ t in nhds t₀, X (χ ξ t) t = ξ)
    (hvs : vs (χ ξ t₀) t₀ = deriv (fun s ↦ χ ξ s) t₀) :
    solidMaterialDeriv X vs (χ ξ t₀) t₀ = 0 := by
  rw [solidMaterialDeriv_def, hvs]
  exact deriv_timeLagrangian_eq_zero_of_const hX hχ hinv

/-- Euclidean matrix-vector form of the reference-map advection law
`∂_t X + F⁻¹ (∂_t χ) = 0` on `EuclideanSpace ℝ (Fin d)`. -/
theorem euclidean_advection_referenceMap_eq_zero {d : ℕ}
    {X χ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ξ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hX : DifferentiableAt ℝ (Function.uncurry X) (χ ξ t₀, t₀))
    (hχ : DifferentiableAt ℝ (fun t ↦ χ ξ t) t₀)
    (hinv : ∀ᶠ t in nhds t₀, X (χ ξ t) t = ξ) :
    deriv (fun s ↦ X (χ ξ t₀) s) t₀ +
      (invDeformationMatrix (fun y ↦ X y t₀) (χ ξ t₀)).toEuclideanLin
        (deriv (fun s ↦ χ ξ s) t₀) = 0 := by
  rw [invDeformationMatrix_mulVec, ← Continuum.deformationGrad_def]
  exact deriv_timeLagrangian_eq_zero_of_const hX hχ hinv

end MaterialAdvection

/-! ### Neo-Hookean Elastic Cauchy Stress -/

section NeoHookeanStress

/-- Compressible neo-Hookean elastic Cauchy stress tensor
`σ_e = κ (J - 1) I + (G / J ^ (1 + 2 / d)) dev(F * Fᵀ)` with `J = det F`. -/
noncomputable def neoHookeanStress {d : ℕ} (κ G : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (κ * (F.det - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (G / Real.rpow F.det (1 + 2 / (d : ℝ))) • Elasticity.deviatoric (leftCauchyGreen F)

theorem neoHookeanStress_def {d : ℕ} (κ G : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) :
    neoHookeanStress κ G F =
      (κ * (F.det - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (G / Real.rpow F.det (1 + 2 / (d : ℝ))) • Elasticity.deviatoric (leftCauchyGreen F) := by
  rfl

/-- Symmetry of the neo-Hookean Cauchy stress tensor. -/
theorem isSymm_neoHookeanStress {d : ℕ} (κ G : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) : (neoHookeanStress κ G F).IsSymm := by
  rw [neoHookeanStress_def]
  exact (isSymm_one.smul _).add
    ((Elasticity.isSymm_deviatoric (isSymm_leftCauchyGreen F)).smul _)

/-- The undeformed reference state `F = 1` is stress-free: `neoHookeanStress κ G 1 = 0`. -/
@[simp, grind =]
theorem neoHookeanStress_one {d : ℕ} [NeZero d] (κ G : ℝ) :
    neoHookeanStress κ G (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [neoHookeanStress_def]

/-- Trace of the neo-Hookean Cauchy stress: `tr(σ_e) = d * κ * (det F - 1)`. -/
theorem trace_neoHookeanStress {d : ℕ} [NeZero d] (κ G : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) :
    (neoHookeanStress κ G F).trace = (d : ℝ) * κ * (F.det - 1) := by
  rw [neoHookeanStress_def, trace_add, trace_smul, trace_smul, trace_one, Fintype.card_fin,
    Elasticity.trace_deviatoric, smul_eq_mul, smul_eq_mul]
  ring

/-- Deviatoric part of the neo-Hookean Cauchy stress:
`dev(σ_e) = (G / J ^ (1 + 2 / d)) dev(F * Fᵀ)`. -/
theorem deviatoric_neoHookeanStress {d : ℕ} [NeZero d] (κ G : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) :
    Elasticity.deviatoric (neoHookeanStress κ G F) =
      (G / Real.rpow F.det (1 + 2 / (d : ℝ))) • Elasticity.deviatoric (leftCauchyGreen F) := by
  rw [neoHookeanStress_def, Elasticity.deviatoric_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_one, smul_zero, zero_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_deviatoric]

/-- Specialization of `neoHookeanStress` to volume-preserving deformations `det F = 1`. -/
theorem neoHookeanStress_of_det_eq_one {d : ℕ} (κ G : ℝ)
    {F : Matrix (Fin d) (Fin d) ℝ} (hJ : F.det = 1) :
    neoHookeanStress κ G F = G • Elasticity.deviatoric (leftCauchyGreen F) := by
  simp [neoHookeanStress_def, hJ]

/-- Spatial frame-indifference (objectivity) of the neo-Hookean Cauchy stress under proper
orthogonal observer rotations `Q ∈ SO(d)`: `σ_e(Q * F) = Q * σ_e(F) * Qᵀ`. -/
theorem neoHookeanStress_conj_orthogonal {d : ℕ} (κ G : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hQdet : Q.det = 1) (F : Matrix (Fin d) (Fin d) ℝ) :
    neoHookeanStress κ G (Q * F) = Q * neoHookeanStress κ G F * Qᵀ := by
  have hdet : (Q * F).det = F.det := by rw [det_mul, hQdet, one_mul]
  have hQQ : Q * Qᵀ = 1 := orthogonal_mul_transpose_self hQ
  rw [neoHookeanStress_def, neoHookeanStress_def, hdet, leftCauchyGreen_conj_orthogonal,
    Elasticity.deviatoric_conj_orthogonal hQ, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Material isotropy of the neo-Hookean Cauchy stress under proper orthogonal reference
rotations `Q ∈ SO(d)`: `σ_e(F * Q) = σ_e(F)`. -/
theorem neoHookeanStress_mul_right_orthogonal {d : ℕ} (κ G : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hQdet : Q.det = 1) (F : Matrix (Fin d) (Fin d) ℝ) :
    neoHookeanStress κ G (F * Q) = neoHookeanStress κ G F := by
  have hdet : (F * Q).det = F.det := by rw [det_mul, hQdet, mul_one]
  rw [neoHookeanStress_def, neoHookeanStress_def, hdet,
    leftCauchyGreen_mul_of_mem_orthogonalGroup hQ]

end NeoHookeanStress

/-! ### Volume-Fraction Jacobian Relation and Contraction/Expansion Regimes -/

section VolumeFractionJacobian

/-- Along a solid trajectory satisfying `dφ/dt = -φ (∇ · v_s)` and Euler's determinant rate
`dJ/dt = J (∇ · v_s)`, the product `φ(t) * J(t)` has zero time derivative. -/
theorem hasDerivAt_phi_mul_jacobian_eq_zero {φ J divVs : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (-φ t * divVs t) t) (hJ : HasDerivAt J (J t * divVs t) t) :
    HasDerivAt (fun s ↦ φ s * J s) 0 t := by
  have hmul : HasDerivAt (fun s ↦ φ s * J s)
      ((-φ t * divVs t) * J t + φ t * (J t * divVs t)) t := hφ.mul hJ
  have hzero : (-φ t * divVs t) * J t + φ t * (J t * divVs t) = 0 := by ring
  rwa [hzero] at hmul

/-- Conservation of `φ(t) * J(t) = φ₀` along a trajectory with `φ(0) = φ₀` and `J(0) = 1`. -/
theorem phi_mul_jacobian_eq_init {φ J : ℝ → ℝ} {φ₀ : ℝ}
    (hφJ : ∀ t : ℝ, HasDerivAt (fun s ↦ φ s * J s) 0 t)
    (hφ0 : φ 0 = φ₀) (hJ0 : J 0 = 1) (t : ℝ) :
    φ t * J t = φ₀ := by
  have hconst : (fun s ↦ φ s * J s) t = (fun s ↦ φ s * J s) 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hφJ s).differentiableAt) (fun s ↦ (hφJ s).deriv) t 0
  dsimp only at hconst
  rw [hφ0, hJ0, mul_one] at hconst
  exact hconst

/-- Volume-fraction Jacobian formula `J(t) = φ₀ / φ(t)` when `φ(t) ≠ 0`. -/
theorem jacobian_eq_init_div_phi {φ J : ℝ → ℝ} {φ₀ : ℝ}
    (hφJ : ∀ t : ℝ, HasDerivAt (fun s ↦ φ s * J s) 0 t)
    (hφ0 : φ 0 = φ₀) (hJ0 : J 0 = 1) {t : ℝ} (hφt : φ t ≠ 0) :
    J t = φ₀ / φ t := by
  have hprod := phi_mul_jacobian_eq_init hφJ hφ0 hJ0 t
  exact (eq_div_iff_mul_eq hφt).mpr (by rw [mul_comm, hprod])

/-- End-to-end derivation of `J(t) = φ₀ / φ(t)` from solid volume-fraction conservation and
Euler's Jacobian evolution law along a trajectory. -/
theorem jacobian_eq_init_div_phi_of_trajectory {φ J divVs : ℝ → ℝ} {φ₀ : ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (-φ t * divVs t) t)
    (hJ : ∀ t : ℝ, HasDerivAt J (J t * divVs t) t)
    (hφ0 : φ 0 = φ₀) (hJ0 : J 0 = 1) {t : ℝ} (hφt : φ t ≠ 0) :
    J t = φ₀ / φ t :=
  jacobian_eq_init_div_phi (fun s ↦ hasDerivAt_phi_mul_jacobian_eq_zero (hφ s) (hJ s))
    hφ0 hJ0 hφt

/-- Strict positivity of `J = φ₀ / φ` when `φ₀ > 0` and `φ > 0`. -/
theorem jacobian_pos_of_phi_pos {J φ₀ φ : ℝ} (hφ₀ : 0 < φ₀) (hφ : 0 < φ) (hJ : J = φ₀ / φ) :
    0 < J := by
  rw [hJ]
  exact div_pos hφ₀ hφ

/-- Contraction regime characterization: for `φ₀ > 0` and `φ > 0` with `J = φ₀ / φ`,
`0 < J ∧ J < 1 ↔ φ₀ < φ`. -/
theorem jacobian_lt_one_iff_init_lt_phi {J φ₀ φ : ℝ} (hφ₀ : 0 < φ₀) (hφ : 0 < φ)
    (hJ : J = φ₀ / φ) :
    0 < J ∧ J < 1 ↔ φ₀ < φ := by
  have hpos : 0 < J := jacobian_pos_of_phi_pos hφ₀ hφ hJ
  rw [hJ] at hpos ⊢
  rw [div_lt_one hφ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpos, h⟩⟩

/-- Expansion regime characterization: for `φ > 0` with `J = φ₀ / φ`,
`1 < J ↔ φ < φ₀`. -/
theorem one_lt_jacobian_iff_phi_lt_init {J φ₀ φ : ℝ} (hφ : 0 < φ) (hJ : J = φ₀ / φ) :
    1 < J ↔ φ < φ₀ := by
  rw [hJ, one_lt_div hφ]

/-- Undeformed volume characterization: for `φ > 0` with `J = φ₀ / φ`,
`J = 1 ↔ φ = φ₀`. -/
theorem jacobian_eq_one_iff_phi_eq_init {J φ₀ φ : ℝ} (hφ : 0 < φ) (hJ : J = φ₀ / φ) :
    J = 1 ↔ φ = φ₀ := by
  rw [hJ, div_eq_one_iff_eq hφ.ne', eq_comm]

end VolumeFractionJacobian

/-! ### Kelvin–Voigt Viscous Stress and Clausius–Duhem Dissipation -/

section KelvinVoigtStress

/-- Deformation-rate tensor `D = (1 / 2) • (∇v_s + (∇v_s)ᵀ)`. -/
noncomputable def strainRateTensor {ι : Type*} (gradVs : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (gradVs + gradVsᵀ)

theorem strainRateTensor_def {ι : Type*} (gradVs : Matrix ι ι ℝ) :
    strainRateTensor gradVs = (1 / 2 : ℝ) • (gradVs + gradVsᵀ) := by rfl

@[simp, grind =]
theorem strainRateTensor_apply {ι : Type*} (gradVs : Matrix ι ι ℝ) (i j : ι) :
    strainRateTensor gradVs i j = (1 / 2 : ℝ) * (gradVs i j + gradVs j i) := by
  simp only [strainRateTensor_def, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    smul_eq_mul]

/-- Symmetry of the deformation-rate tensor `strainRateTensor gradVs`. -/
theorem isSymm_strainRateTensor {ι : Type*} (gradVs : Matrix ι ι ℝ) :
    (strainRateTensor gradVs).IsSymm := by
  rw [IsSymm, strainRateTensor_def, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- Trace identity `tr(strainRateTensor gradVs) = tr(gradVs)`. -/
@[simp, grind =]
theorem trace_strainRateTensor {ι : Type*} [Fintype ι] (gradVs : Matrix ι ι ℝ) :
    (strainRateTensor gradVs).trace = gradVs.trace := by
  rw [strainRateTensor_def, trace_smul, trace_add, trace_transpose, smul_eq_mul]
  ring

/-- Kelvin–Voigt viscous Cauchy stress tensor
`σ_v = φ η_b tr(D) I + 2 φ η_s dev(D)`. -/
noncomputable def kelvinVoigtStress {d : ℕ} (φ ηb ηs : ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (φ * ηb * D.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (2 * φ * ηs) • Elasticity.deviatoric D

theorem kelvinVoigtStress_def {d : ℕ} (φ ηb ηs : ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    kelvinVoigtStress φ ηb ηs D =
      (φ * ηb * D.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * φ * ηs) • Elasticity.deviatoric D := by rfl

@[simp, grind =]
theorem kelvinVoigtStress_zero {d : ℕ} (φ ηb ηs : ℝ) :
    kelvinVoigtStress φ ηb ηs (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [kelvinVoigtStress_def, Elasticity.deviatoric_zero]

@[simp, grind =]
theorem kelvinVoigtStress_zero_phi {d : ℕ} (ηb ηs : ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    kelvinVoigtStress 0 ηb ηs D = 0 := by
  simp [kelvinVoigtStress_def]

/-- Symmetry of `kelvinVoigtStress φ ηb ηs D` for symmetric deformation rate `D`. -/
theorem isSymm_kelvinVoigtStress {d : ℕ} (φ ηb ηs : ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) :
    (kelvinVoigtStress φ ηb ηs D).IsSymm := by
  rw [kelvinVoigtStress_def]
  exact (isSymm_one.smul _).add ((Elasticity.isSymm_deviatoric hD).smul _)

/-- Trace of the Kelvin–Voigt viscous stress: `tr(σ_v) = d * φ * η_b * tr(D)`. -/
theorem trace_kelvinVoigtStress {d : ℕ} [NeZero d] (φ ηb ηs : ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    (kelvinVoigtStress φ ηb ηs D).trace = (d : ℝ) * φ * ηb * D.trace := by
  rw [kelvinVoigtStress_def, trace_add, trace_smul, trace_smul, trace_one, Fintype.card_fin,
    Elasticity.trace_deviatoric, smul_eq_mul, smul_eq_mul]
  ring

/-- Deviatoric part of the Kelvin–Voigt viscous stress:
`dev(σ_v) = (2 * φ * η_s) • dev(D)`. -/
theorem deviatoric_kelvinVoigtStress {d : ℕ} [NeZero d] (φ ηb ηs : ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    Elasticity.deviatoric (kelvinVoigtStress φ ηb ηs D) =
      (2 * φ * ηs) • Elasticity.deviatoric D := by
  rw [kelvinVoigtStress_def, Elasticity.deviatoric_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_one, smul_zero, zero_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_deviatoric]

/-- Orthogonal frame-indifference (objectivity) of the Kelvin–Voigt viscous stress under
`Q ∈ Matrix.orthogonalGroup (Fin d) ℝ`: `σ_v(Q * D * Qᵀ) = Q * σ_v(D) * Qᵀ`. -/
theorem kelvinVoigtStress_conj_orthogonal {d : ℕ} (φ ηb ηs : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    kelvinVoigtStress φ ηb ηs (Q * D * Qᵀ) = Q * kelvinVoigtStress φ ηb ηs D * Qᵀ := by
  have htr : (Q * D * Qᵀ).trace = D.trace := by
    rw [Matrix.trace_mul_cycle, orthogonal_transpose_mul_self hQ, Matrix.one_mul]
  have hQQ : Q * Qᵀ = 1 := orthogonal_mul_transpose_self hQ
  rw [kelvinVoigtStress_def, kelvinVoigtStress_def, htr,
    Elasticity.deviatoric_conj_orthogonal hQ, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Total viscoelastic solid Cauchy stress `σ = σ_e + σ_v`. -/
noncomputable def viscoelasticStress {d : ℕ} (κ G φ ηb ηs : ℝ)
    (F D : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  neoHookeanStress κ G F + kelvinVoigtStress φ ηb ηs D

theorem viscoelasticStress_def {d : ℕ} (κ G φ ηb ηs : ℝ)
    (F D : Matrix (Fin d) (Fin d) ℝ) :
    viscoelasticStress κ G φ ηb ηs F D =
      neoHookeanStress κ G F + kelvinVoigtStress φ ηb ηs D := by rfl

/-- Symmetry of the total viscoelastic Cauchy stress when `D` is symmetric. -/
theorem isSymm_viscoelasticStress {d : ℕ} (κ G φ ηb ηs : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) :
    (viscoelasticStress κ G φ ηb ηs F D).IsSymm :=
  (isSymm_neoHookeanStress κ G F).add (isSymm_kelvinVoigtStress φ ηb ηs hD)

/-- Trace of the total viscoelastic Cauchy stress. -/
theorem trace_viscoelasticStress {d : ℕ} [NeZero d] (κ G φ ηb ηs : ℝ)
    (F D : Matrix (Fin d) (Fin d) ℝ) :
    (viscoelasticStress κ G φ ηb ηs F D).trace =
      (d : ℝ) * (κ * (F.det - 1) + φ * ηb * D.trace) := by
  rw [viscoelasticStress_def, trace_add, trace_neoHookeanStress, trace_kelvinVoigtStress]
  ring

/-- Frame-indifference of the total viscoelastic Cauchy stress under proper orthogonal observer
rotations `Q ∈ SO(d)`. -/
theorem viscoelasticStress_conj_orthogonal {d : ℕ} (κ G φ ηb ηs : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hQdet : Q.det = 1) (F D : Matrix (Fin d) (Fin d) ℝ) :
    viscoelasticStress κ G φ ηb ηs (Q * F) (Q * D * Qᵀ) =
      Q * viscoelasticStress κ G φ ηb ηs F D * Qᵀ := by
  rw [viscoelasticStress_def, viscoelasticStress_def,
    neoHookeanStress_conj_orthogonal κ G hQ hQdet F,
    kelvinVoigtStress_conj_orthogonal φ ηb ηs hQ D, Matrix.mul_add, Matrix.add_mul]

/-- Exact Frobenius viscous dissipation identity:
`⟪σ_v, D⟫_ℝ = φ * η_b * tr(D) ^ 2 + 2 * φ * η_s * ‖dev(D)‖ ^ 2`. -/
theorem frobenius_inner_kelvinVoigtStress {d : ℕ} [NeZero d] (φ ηb ηs : ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    ⟪kelvinVoigtStress φ ηb ηs D, D⟫_ℝ =
      φ * ηb * D.trace ^ 2 + 2 * φ * ηs * ‖Elasticity.deviatoric D‖ ^ 2 := by
  rw [kelvinVoigtStress_def, inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, frobenius_inner_one_left,
    Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
  ring

/-- Clausius–Duhem viscous dissipation inequality: for nonnegative volume fraction `φ ≥ 0` and
nonnegative bulk and shear viscosities `η_b ≥ 0`, `η_s ≥ 0`, the viscous power `⟪σ_v, D⟫_ℝ` is
nonnegative for every deformation rate `D`. -/
theorem frobenius_inner_kelvinVoigtStress_nonneg {d : ℕ} [NeZero d] {φ ηb ηs : ℝ}
    (hφ : 0 ≤ φ) (hηb : 0 ≤ ηb) (hηs : 0 ≤ ηs) (D : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ ⟪kelvinVoigtStress φ ηb ηs D, D⟫_ℝ := by
  rw [frobenius_inner_kelvinVoigtStress]
  positivity

/-- Strict Clausius–Duhem viscous dissipation: for strictly positive `φ > 0`, `η_b > 0`, `η_s > 0`,
and any nonzero deformation rate `D ≠ 0`, the viscous dissipation power is strictly positive:
`0 < ⟪σ_v, D⟫_ℝ`. -/
theorem frobenius_inner_kelvinVoigtStress_pos {d : ℕ} [NeZero d] {φ ηb ηs : ℝ}
    (hφ : 0 < φ) (hηb : 0 < ηb) (hηs : 0 < ηs)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D ≠ 0) :
    0 < ⟪kelvinVoigtStress φ ηb ηs D, D⟫_ℝ := by
  rw [frobenius_inner_kelvinVoigtStress]
  have hnorm_sq : 0 < ‖D‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hD)
  have hpyth := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric D
  by_cases htr : D.trace = 0
  · have hdev : 0 < ‖Elasticity.deviatoric D‖ ^ 2 := by
      rw [htr] at hpyth
      linarith [show (1 / (d : ℝ)) * (0 : ℝ) ^ 2 = 0 by ring]
    have hterm1 : 0 ≤ φ * ηb * D.trace ^ 2 := by positivity
    have hterm2 : 0 < 2 * φ * ηs * ‖Elasticity.deviatoric D‖ ^ 2 := by positivity
    linarith
  · have htr_sq : 0 < D.trace ^ 2 := sq_pos_of_ne_zero htr
    have hterm1 : 0 < φ * ηb * D.trace ^ 2 := by positivity
    have hterm2 : 0 ≤ 2 * φ * ηs * ‖Elasticity.deviatoric D‖ ^ 2 := by positivity
    linarith

end KelvinVoigtStress

end Papers.arxiv_2206_14379

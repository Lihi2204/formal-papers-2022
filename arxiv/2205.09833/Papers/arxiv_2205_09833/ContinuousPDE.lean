module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Taghibakhshi, Nicolas Nytko,
Tareq Zaman, Scott MacLachlan, Luke Olson, Matthew West, "Learning Interface Conditions
in Domain Decomposition Solvers", arXiv:2205.09833 (v1), https://arxiv.org/abs/2205.09833.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous 2D PDE Operators and 5-Point Finite-Difference Helmholtz Matrix

Formalization of the canonical continuous 2D Helmholtz operator, Dirichlet/Neumann/Robin boundary
operators, exact trigonometric benchmark eigenfunction, discontinuous-diffusion Poisson divergence
operator, and 2D 5-point finite-difference Helmholtz matrix from Taghibakhshi et al., *Learning
Interface Conditions in Domain Decomposition Solvers* (`arXiv:2205.09833v1`), under standard Lean
axioms.

## Main declarations

- **Continuous 2D Helmholtz operator**: `helmholtzOp2D`, `helmholtzOp2D_eq_zero_add`,
  `helmholtzOp2D_add_shift`, `helmholtzOp2D_zero`, `helmholtzOp2D_const`, `helmholtzOp2D_neg`,
  `helmholtzOp2D_smul`, `helmholtzOp2D_add`, `helmholtzOp2D_sub`.
- **Canonical boundary operators**: `dirichletBoundaryOp`, `neumannBoundaryOp`, `robinBoundaryOp`,
  `robinBoundaryOp_zero`, `robinBoundaryOp_eq_add`, `neumannBoundaryOp_helmholtzTrueSolution`,
  `robinBoundaryOp_helmholtzTrueSolution`.
- **Trigonometric benchmark true solution**: `helmholtzTrueSolution`,
  `gradient_helmholtzTrueSolution`, `gradient_helmholtzTrueSolution_apply`,
  `helmholtzOp2D_helmholtzTrueSolution`.
- **Discontinuous-diffusion Poisson operator**: `discontinuousPoissonKappa`,
  `discontinuousPoissonKappa_pos_of_mem_Ioo`, `one_le_discontinuousPoissonKappa_of_mem_Ioo`,
  `discontinuousPoissonKappa_le_of_mem_Ioo`, `discontinuousPoissonKappa_contrast_ratio`,
  `poissonDivOp`, `poissonDivOp_const_kappa`.
- **2D 5-point finite-difference Helmholtz matrix**: `helmholtzGridSpacing`,
  `helmholtzGridSpacing_pos`, `helmholtz1DTridiag`, `isSymm_helmholtz1DTridiag`,
  `offDiagRowSum_helmholtz1DTridiag_le`, `helmholtz2DGridMatrix`, `helmholtz2DGridMatrix_apply`,
  `isSymm_helmholtz2DGridMatrix`, `helmholtz2DGridMatrix_diag`, `helmholtz2DGridMatrix_diag_pos`,
  `offDiagRowSum_helmholtz2DGridMatrix_le`, `isStrictlyRowDiagDominant_helmholtz2DGridMatrix`,
  `posDef_helmholtz2DGridMatrix`.

## Source correspondence

- `paper-oras-neurips.tex` (`arXiv:2205.09833v1`):
  - Section 2, Eq. (1): `helmholtzOp2D`.
  - Section 2, Eq. (3): `dirichletBoundaryOp`, `neumannBoundaryOp`, `robinBoundaryOp`.
  - Section 4.1: `helmholtzGridSpacing`, `helmholtz1DTridiag`,
    `helmholtz2DGridMatrix`, `isSymm_helmholtz2DGridMatrix`, `posDef_helmholtz2DGridMatrix`.
  - Appendix B: `helmholtzTrueSolution`, `helmholtzOp2D_helmholtzTrueSolution`.
  - Appendix D: `discontinuousPoissonKappa`, `poissonDivOp`,
    `poissonDivOp_const_kappa`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09833

open Matrix
open scoped InnerProductSpace

/-! ### 1. Canonical Euclidean 2D Continuous Helmholtz Operator -/

section ContinuousHelmholtz

/-- The 2D positive-definite Helmholtz differential operator `(η - Δ) u` on
`EuclideanSpace ℝ (Fin 2)` with shift parameter `η : ℝ`. -/
noncomputable def helmholtzOp2D (η : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  η * u x - Laplacian.laplacian u x

/-- Definitional expansion of `helmholtzOp2D`. -/
theorem helmholtzOp2D_def (η : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D η u x = η * u x - Laplacian.laplacian u x := by
  rfl

/-- Splitting `helmholtzOp2D η` into the negative Laplacian term (`η = 0`) plus `η * u x`. -/
theorem helmholtzOp2D_eq_zero_add (η : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D η u x = helmholtzOp2D 0 u x + η * u x := by
  simp only [helmholtzOp2D_def, zero_mul, zero_sub]
  ring

/-- Additive shift law for `helmholtzOp2D` in the shift parameter `η`. -/
theorem helmholtzOp2D_add_shift (η₁ η₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D (η₁ + η₂) u x = helmholtzOp2D η₁ u x + η₂ * u x := by
  simp only [helmholtzOp2D_def]
  ring

/-- On any constant function, `helmholtzOp2D η` evaluates to `η * c`. -/
@[simp]
theorem helmholtzOp2D_const (η c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D η (fun _ ↦ c) x = η * c := by
  rw [helmholtzOp2D_def, InnerProductSpace.laplacian_const]
  simp

/-- `helmholtzOp2D` vanishes on the zero function. -/
@[simp, grind =]
theorem helmholtzOp2D_zero (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D η (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  change helmholtzOp2D η (fun _ ↦ 0) x = 0
  simp

/-- `helmholtzOp2D` commutes with negation of functions. -/
@[simp, grind =]
theorem helmholtzOp2D_neg (η : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D η (-u) x = -helmholtzOp2D η u x := by
  rw [helmholtzOp2D_def, Pi.neg_apply, InnerProductSpace.laplacian_neg, Pi.neg_apply,
    helmholtzOp2D_def]
  ring

/-- `helmholtzOp2D` commutes with scalar multiplication for `C²` functions at `x`. -/
theorem helmholtzOp2D_smul (η c : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    helmholtzOp2D η (c • u) x = c * helmholtzOp2D η u x := by
  rw [helmholtzOp2D_def, Pi.smul_apply, smul_eq_mul, InnerProductSpace.laplacian_smul c hu,
    smul_eq_mul, helmholtzOp2D_def]
  ring

/-- Additivity of `helmholtzOp2D` for `C²` functions at `x`. -/
theorem helmholtzOp2D_add (η : ℝ) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    helmholtzOp2D η (u + v) x = helmholtzOp2D η u x + helmholtzOp2D η v x := by
  rw [helmholtzOp2D_def, Pi.add_apply, hu.laplacian_add hv, helmholtzOp2D_def, helmholtzOp2D_def]
  ring

/-- Subtractivity of `helmholtzOp2D` for `C²` functions at `x`. -/
theorem helmholtzOp2D_sub (η : ℝ) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    helmholtzOp2D η (u - v) x = helmholtzOp2D η u x - helmholtzOp2D η v x := by
  rw [helmholtzOp2D_def, Pi.sub_apply, hu.laplacian_sub hv, helmholtzOp2D_def, helmholtzOp2D_def]
  ring

end ContinuousHelmholtz

/-! ### 2. Canonical Boundary Operators -/

section BoundaryOperators

/-- The Dirichlet boundary operator evaluating `u` at `x : EuclideanSpace ℝ (Fin 2)`. -/
def dirichletBoundaryOp (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := u x

/-- Definitional expansion of `dirichletBoundaryOp`. -/
theorem dirichletBoundaryOp_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dirichletBoundaryOp u x = u x := by
  rfl

/-- `dirichletBoundaryOp` vanishes on the zero function. -/
@[simp, grind =]
theorem dirichletBoundaryOp_zero (x : EuclideanSpace ℝ (Fin 2)) :
    dirichletBoundaryOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  rfl

/-- `dirichletBoundaryOp` evaluates a constant function to that constant. -/
@[simp]
theorem dirichletBoundaryOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirichletBoundaryOp (fun _ ↦ c) x = c := by
  rfl

/-- The Neumann boundary operator `⟪n x, ∇ u x⟫_ℝ` along the outward normal field `n`. -/
noncomputable def neumannBoundaryOp
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪n x, gradient u x⟫_ℝ

/-- Definitional expansion of `neumannBoundaryOp`. -/
theorem neumannBoundaryOp_def
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    neumannBoundaryOp n u x = ⟪n x, gradient u x⟫_ℝ := by
  rfl

/-- `neumannBoundaryOp` agrees with the directional Fréchet derivative along `n x`. -/
theorem neumannBoundaryOp_eq_fderiv
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    neumannBoundaryOp n u x = fderiv ℝ u x (n x) := by
  rw [neumannBoundaryOp_def, real_inner_comm, inner_gradient_left]

/-- `neumannBoundaryOp` vanishes on any constant function. -/
@[simp]
theorem neumannBoundaryOp_const
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    neumannBoundaryOp n (fun _ ↦ c) x = 0 := by
  rw [neumannBoundaryOp_def, gradient_fun_const, inner_zero_right]

/-- `neumannBoundaryOp` vanishes on the zero function. -/
@[simp, grind =]
theorem neumannBoundaryOp_zero
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    neumannBoundaryOp n (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  change neumannBoundaryOp n (fun _ ↦ 0) x = 0
  simp

/-- The Robin boundary operator `α * u x + ⟪n x, ∇ u x⟫_ℝ` with parameter `α : ℝ`. -/
noncomputable def robinBoundaryOp (α : ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  α * u x + ⟪n x, gradient u x⟫_ℝ

/-- Definitional expansion of `robinBoundaryOp`. -/
theorem robinBoundaryOp_def (α : ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOp α n u x = α * u x + ⟪n x, gradient u x⟫_ℝ := by
  rfl

/-- Setting `α = 0` in `robinBoundaryOp` recovers `neumannBoundaryOp`. -/
@[simp, grind =]
theorem robinBoundaryOp_zero
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOp 0 n u x = neumannBoundaryOp n u x := by
  simp [robinBoundaryOp_def, neumannBoundaryOp_def]

/-- Decomposition of the Robin operator into scaled Dirichlet and Neumann boundary operators. -/
theorem robinBoundaryOp_eq_add (α : ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOp α n u x =
      α * dirichletBoundaryOp u x + neumannBoundaryOp n u x := by
  rfl

/-- On any constant function, `robinBoundaryOp α n` evaluates to `α * c`. -/
@[simp]
theorem robinBoundaryOp_const (α c : ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOp α n (fun _ ↦ c) x = α * c := by
  rw [robinBoundaryOp_eq_add, dirichletBoundaryOp_const, neumannBoundaryOp_const, add_zero]

end BoundaryOperators

/-! ### 3. Benchmark True Solution and Discontinuous-Diffusion Poisson Operator -/

section BenchmarkAndDiscontinuousPoisson

private lemma toDual_single_eq_proj (i : Fin 2) (c : ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (c • EuclideanSpace.single i 1) =
      c • EuclideanSpace.proj (𝕜 := ℝ) i := by
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma gradient_apply_eq_fderiv_single (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have h1 : gradient u x i = ⟪EuclideanSpace.single i 1, gradient u x⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [h1, real_inner_comm, inner_gradient_left]

private lemma sum_fderiv_gradient_eq_laplacian {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ gradient u y i) x (EuclideanSpace.single i 1) =
      Laplacian.laplacian u x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  have hfun : (fun y ↦ gradient u y i) =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (fderiv ℝ u y) := by
    ext y
    exact gradient_apply_eq_fderiv_single u y i
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [hfun]
  have hcomp : fderiv ℝ
      (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (fderiv ℝ u y)) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    iteratedFDeriv_two_apply]
  rfl

/-- Benchmark true solution `u*(x₀, x₁) = sin(8π x₀) + sin(8π x₁)` for the 2D Helmholtz problem
on `(0, 1) × (0, 1)`. -/
noncomputable def helmholtzTrueSolution (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (8 * Real.pi * x 0) + Real.sin (8 * Real.pi * x 1)

/-- Definitional expansion of `helmholtzTrueSolution`. -/
theorem helmholtzTrueSolution_def (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzTrueSolution x = Real.sin (8 * Real.pi * x 0) + Real.sin (8 * Real.pi * x 1) := by
  rfl

/-- `helmholtzTrueSolution` vanishes at the origin. -/
@[simp, grind =]
theorem helmholtzTrueSolution_zero : helmholtzTrueSolution 0 = 0 := by
  simp [helmholtzTrueSolution_def]

private lemma hasFDerivAt_sin_coord (a : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (a * y i))
      ((a * Real.cos (a * x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (a * Real.cos (a * x i)) (x i) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a (x i) := by
      simpa using (hasDerivAt_id (x i)).const_mul a
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * x i) * a) (x i) :=
      (Real.hasDerivAt_sin (a * x i)).comp (x i) hmul
    convert hsin using 1
    ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact HasDerivAt.comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x h1 h2

private lemma hasFDerivAt_cos_coord (a : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * Real.cos (a * y i))
      ((-(a ^ 2 * Real.sin (a * x i))) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * Real.cos (a * t))
      (-(a ^ 2 * Real.sin (a * x i))) (x i) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a (x i) := by
      simpa using (hasDerivAt_id (x i)).const_mul a
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * x i) * a) (x i) :=
      (Real.hasDerivAt_cos (a * x i)).comp (x i) hmul
    convert hcos.const_mul a using 1
    ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact HasDerivAt.comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x h1 h2

private lemma contDiff_helmholtzTrueSolution :
    ContDiff ℝ 2 helmholtzTrueSolution := by
  have hcoord : ∀ i : Fin 2,
      ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (8 * Real.pi * y i)) := fun i ↦
    Real.contDiff_sin.comp
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).of_le le_top)
  have heq : helmholtzTrueSolution =
      fun y ↦ Real.sin (8 * Real.pi * y 0) + Real.sin (8 * Real.pi * y 1) := by
    ext y
    exact helmholtzTrueSolution_def y
  rw [heq]
  exact (hcoord 0).add (hcoord 1)

/-- Explicit gradient of `helmholtzTrueSolution` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem gradient_helmholtzTrueSolution (x : EuclideanSpace ℝ (Fin 2)) :
    gradient helmholtzTrueSolution x =
      (8 * Real.pi * Real.cos (8 * Real.pi * x 0)) • EuclideanSpace.single 0 1 +
        (8 * Real.pi * Real.cos (8 * Real.pi * x 1)) • EuclideanSpace.single 1 1 := by
  have hf : HasFDerivAt helmholtzTrueSolution
      ((8 * Real.pi * Real.cos (8 * Real.pi * x 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (8 * Real.pi * Real.cos (8 * Real.pi * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) x :=
    (hasFDerivAt_sin_coord (8 * Real.pi) 0 x).add (hasFDerivAt_sin_coord (8 * Real.pi) 1 x)
  have hg : HasGradientAt helmholtzTrueSolution
      ((8 * Real.pi * Real.cos (8 * Real.pi * x 0)) • EuclideanSpace.single 0 1 +
        (8 * Real.pi * Real.cos (8 * Real.pi * x 1)) • EuclideanSpace.single 1 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, toDual_single_eq_proj, toDual_single_eq_proj]
    exact hf
  exact hg.gradient

/-- Coordinate-wise formula for the gradient of `helmholtzTrueSolution`. -/
@[simp]
theorem gradient_helmholtzTrueSolution_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient helmholtzTrueSolution x i = 8 * Real.pi * Real.cos (8 * Real.pi * x i) := by
  rw [gradient_helmholtzTrueSolution]
  fin_cases i <;> simp [EuclideanSpace.single]

/-- Evaluation of `neumannBoundaryOp` on the benchmark solution `helmholtzTrueSolution`. -/
theorem neumannBoundaryOp_helmholtzTrueSolution
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    neumannBoundaryOp n helmholtzTrueSolution x =
      8 * Real.pi *
        (n x 0 * Real.cos (8 * Real.pi * x 0) + n x 1 * Real.cos (8 * Real.pi * x 1)) := by
  rw [neumannBoundaryOp_def, gradient_helmholtzTrueSolution, inner_add_right,
    inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real]
  ring

/-- Evaluation of `robinBoundaryOp` on the benchmark solution `helmholtzTrueSolution`. -/
theorem robinBoundaryOp_helmholtzTrueSolution (α : ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOp α n helmholtzTrueSolution x =
      α * (Real.sin (8 * Real.pi * x 0) + Real.sin (8 * Real.pi * x 1)) +
        8 * Real.pi *
          (n x 0 * Real.cos (8 * Real.pi * x 0) + n x 1 * Real.cos (8 * Real.pi * x 1)) := by
  rw [robinBoundaryOp_eq_add, dirichletBoundaryOp_def, helmholtzTrueSolution_def,
    neumannBoundaryOp_helmholtzTrueSolution]

/-- `helmholtzTrueSolution` is an eigenfunction of `helmholtzOp2D η` with exact eigenvalue
`η + 64 π²`. -/
theorem helmholtzOp2D_helmholtzTrueSolution (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D η helmholtzTrueSolution x =
      (η + 64 * Real.pi ^ 2) * helmholtzTrueSolution x := by
  have hlap : Laplacian.laplacian helmholtzTrueSolution x =
      -(64 * Real.pi ^ 2) * helmholtzTrueSolution x := by
    rw [← sum_fderiv_gradient_eq_laplacian (contDiff_helmholtzTrueSolution.contDiffAt)]
    have hterm : ∀ i : Fin 2,
        fderiv ℝ (fun y ↦ gradient helmholtzTrueSolution y i) x (EuclideanSpace.single i 1) =
          -((8 * Real.pi) ^ 2 * Real.sin (8 * Real.pi * x i)) := fun i ↦ by
      have hfun : (fun y ↦ gradient helmholtzTrueSolution y i) =
          fun y ↦ 8 * Real.pi * Real.cos (8 * Real.pi * y i) := by
        ext y
        exact gradient_helmholtzTrueSolution_apply y i
      rw [hfun, (hasFDerivAt_cos_coord (8 * Real.pi) i x).fderiv]
      simp [EuclideanSpace.single]
    simp_rw [hterm, Fin.sum_univ_two, helmholtzTrueSolution_def]
    ring
  rw [helmholtzOp2D_def, hlap]
  ring

/-- Discontinuous diffusion coefficient `κ(x₀, x₁)` on `(0, 1) × (0, 1)`, equal to `1000` for
`0 < x₀ < 1/2`, `1` for `1/2 ≤ x₀ < 1`, and `0` outside `(0, 1)`. -/
noncomputable def discontinuousPoissonKappa (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < x 0 ∧ x 0 < 1 / 2 then 1000
  else if 1 / 2 ≤ x 0 ∧ x 0 < 1 then 1
  else 0

/-- Definitional expansion of `discontinuousPoissonKappa`. -/
theorem discontinuousPoissonKappa_def (x : EuclideanSpace ℝ (Fin 2)) :
    discontinuousPoissonKappa x =
      if 0 < x 0 ∧ x 0 < 1 / 2 then 1000
      else if 1 / 2 ≤ x 0 ∧ x 0 < 1 then 1
      else 0 := by
  rfl

/-- `discontinuousPoissonKappa` vanishes at the origin. -/
@[simp, grind =]
theorem discontinuousPoissonKappa_zero : discontinuousPoissonKappa 0 = 0 := by
  rw [discontinuousPoissonKappa_def]
  norm_num

/-- Evaluation of `discontinuousPoissonKappa` on the high-diffusivity half `0 < x₀ < 1/2`. -/
theorem discontinuousPoissonKappa_of_mem_Ioo_left {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : x 0 < 1 / 2) :
    discontinuousPoissonKappa x = 1000 := by
  rw [discontinuousPoissonKappa_def, ite_eq_left_iff]
  intro h
  exact (h ⟨hx0, hx1⟩).elim

/-- Evaluation of `discontinuousPoissonKappa` on the unit-diffusivity half `1/2 ≤ x₀ < 1`. -/
theorem discontinuousPoissonKappa_of_mem_Ico_right {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 1 / 2 ≤ x 0) (hx1 : x 0 < 1) :
    discontinuousPoissonKappa x = 1 := by
  rw [discontinuousPoissonKappa_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
    ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx0, hx1⟩).elim)]

/-- Strict positivity of `discontinuousPoissonKappa` on `(0, 1)`. -/
theorem discontinuousPoissonKappa_pos_of_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo 0 1) :
    0 < discontinuousPoissonKappa x := by
  rcases lt_or_ge (x 0) (1 / 2) with hlt | hge
  · rw [discontinuousPoissonKappa_of_mem_Ioo_left hx.1 hlt]; norm_num
  · rw [discontinuousPoissonKappa_of_mem_Ico_right hge hx.2]; norm_num

/-- Uniform lower bound `1 ≤ κ(x)` on `(0, 1)`. -/
theorem one_le_discontinuousPoissonKappa_of_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo 0 1) :
    1 ≤ discontinuousPoissonKappa x := by
  rcases lt_or_ge (x 0) (1 / 2) with hlt | hge
  · rw [discontinuousPoissonKappa_of_mem_Ioo_left hx.1 hlt]; norm_num
  · rw [discontinuousPoissonKappa_of_mem_Ico_right hge hx.2]

/-- Uniform upper bound `κ(x) ≤ 1000` on `(0, 1)`. -/
theorem discontinuousPoissonKappa_le_of_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo 0 1) :
    discontinuousPoissonKappa x ≤ 1000 := by
  rcases lt_or_ge (x 0) (1 / 2) with hlt | hge
  · rw [discontinuousPoissonKappa_of_mem_Ioo_left hx.1 hlt]
  · rw [discontinuousPoissonKappa_of_mem_Ico_right hge hx.2]; norm_num

/-- Exact contrast ratio `κ(x) / κ(y) = 1000` across the interface `x₀ = 1/2`. -/
theorem discontinuousPoissonKappa_contrast_ratio {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo 0 (1 / 2)) (hy : y 0 ∈ Set.Ico (1 / 2) 1) :
    discontinuousPoissonKappa x / discontinuousPoissonKappa y = 1000 := by
  rw [discontinuousPoissonKappa_of_mem_Ioo_left hx.1 hx.2,
    discontinuousPoissonKappa_of_mem_Ico_right hy.1 hy.2, div_one]

/-- Divergence-form variable-coefficient Poisson operator `-∇ · (κ ∇ u)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def poissonDivOp (κ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -∑ i : Fin 2, fderiv ℝ (fun y ↦ κ y * gradient u y i) x (EuclideanSpace.single i 1)

/-- Definitional expansion of `poissonDivOp`. -/
theorem poissonDivOp_def (κ u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonDivOp κ u x =
      -∑ i : Fin 2, fderiv ℝ (fun y ↦ κ y * gradient u y i) x (EuclideanSpace.single i 1) := by
  rfl

/-- `poissonDivOp` vanishes when the diffusion coefficient is identically zero. -/
@[simp, grind =]
theorem poissonDivOp_zero_kappa (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonDivOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ) u x = 0 := by
  simp [poissonDivOp_def]

/-- `poissonDivOp` vanishes on any constant function `u`. -/
@[simp]
theorem poissonDivOp_const_fun (κ : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonDivOp κ (fun _ ↦ c) x = 0 := by
  simp [poissonDivOp_def, gradient_fun_const]

/-- `poissonDivOp` vanishes on the zero function `u`. -/
@[simp, grind =]
theorem poissonDivOp_zero_fun (κ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poissonDivOp κ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  change poissonDivOp κ (fun _ ↦ 0) x = 0
  simp

/-- For a constant diffusion coefficient `κ ≡ c` and a `C²` function `u` at `x`,
`poissonDivOp (fun _ ↦ c) u x` agrees with `-c * Δ u x`. -/
theorem poissonDivOp_const_kappa (c : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    poissonDivOp (fun _ ↦ c) u x = -c * Laplacian.laplacian u x := by
  rw [poissonDivOp_def, ← sum_fderiv_gradient_eq_laplacian hu]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hterm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ c * gradient u y i) x (EuclideanSpace.single i 1) =
        c * fderiv ℝ (fun y ↦ gradient u y i) x (EuclideanSpace.single i 1) := fun i ↦ by
    have hgi : DifferentiableAt ℝ (fun y ↦ gradient u y i) x := by
      have hfun : (fun y ↦ gradient u y i) =
          fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (fderiv ℝ u y) := by
        ext y
        exact gradient_apply_eq_fderiv_single u y i
      rw [hfun]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp
        x hdiff
    rw [fderiv_const_mul hgi, smul_apply, smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

end BenchmarkAndDiscontinuousPoisson

/-! ### 4. 2D 5-Point Finite-Difference Helmholtz Matrix -/

section GridHelmholtzMatrix

/-- Uniform grid spacing `h = 1 / (N + 1)` on an `N × N` interior finite-difference grid of
`(0, 1) × (0, 1)`. -/
noncomputable def helmholtzGridSpacing (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

/-- Definitional expansion of `helmholtzGridSpacing`. -/
theorem helmholtzGridSpacing_def (N : ℕ) :
    helmholtzGridSpacing N = 1 / ((N : ℝ) + 1) := by
  rfl

/-- Evaluation of `helmholtzGridSpacing` at `N = 0`. -/
@[simp, grind =]
theorem helmholtzGridSpacing_zero : helmholtzGridSpacing 0 = 1 := by
  simp [helmholtzGridSpacing_def]

/-- Strict positivity of `helmholtzGridSpacing N` for every `N : ℕ`. -/
theorem helmholtzGridSpacing_pos (N : ℕ) : 0 < helmholtzGridSpacing N := by
  rw [helmholtzGridSpacing_def]
  positivity

/-- The `N × N` 1D tridiagonal second-difference matrix with diagonal `2` and sub- and
super-diagonal entries `-1`. -/
def helmholtz1DTridiag (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- Definitional expansion of `helmholtz1DTridiag`. -/
theorem helmholtz1DTridiag_def (N : ℕ) :
    helmholtz1DTridiag N =
      Matrix.of fun i j ↦
        if i.1 = j.1 then 2
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
        else 0 := by
  rfl

/-- Entry formula for `helmholtz1DTridiag`. -/
@[simp, grind =]
theorem helmholtz1DTridiag_apply (N : ℕ) (i j : Fin N) :
    helmholtz1DTridiag N i j =
      if i.1 = j.1 then 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0 := by
  rfl

/-- Symmetry of `helmholtz1DTridiag N`. -/
theorem isSymm_helmholtz1DTridiag (N : ℕ) : (helmholtz1DTridiag N).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [helmholtz1DTridiag_apply]
  by_cases h1 : i.1 = j.1
  · simp [h1]
  · have h1' : j.1 ≠ i.1 := Ne.symm h1
    by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · simp [h1, h1', h2, h2.symm]
    · have h2' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := fun h ↦ h2 h.symm
      simp [h1, h1', h2, h2']

private lemma sum_ite_le_one_of_subsingleton {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (huniq : ∀ a b, p a → p b → a = b) :
    ∑ a ∈ s, (if p a then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have hcard : (s.filter p).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    huniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  exact_mod_cast hcard

/-- Row off-diagonal norm sum of `helmholtz1DTridiag N` is at most `2`. -/
theorem offDiagRowSum_helmholtz1DTridiag_le (N : ℕ) (i : Fin N) :
    (helmholtz1DTridiag N).offDiagRowSum i ≤ 2 := by
  rw [offDiagRowSum_def]
  have hbound : ∀ j ∈ Finset.univ.erase i,
      ‖helmholtz1DTridiag N i j‖ ≤
        (if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
          (if j.1 + 1 = i.1 then (1 : ℝ) else 0) := fun j hj ↦ by
    have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
    rw [helmholtz1DTridiag_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    by_cases hsucc : i.1 + 1 = j.1
    · simp [hsucc, show j.1 + 1 ≠ i.1 by omega]
    · by_cases hpred : j.1 + 1 = i.1 <;> simp [hsucc, hpred]
  have h1 : ∑ j ∈ Finset.univ.erase i, (if i.1 + 1 = j.1 then (1 : ℝ) else 0) ≤ 1 :=
    sum_ite_le_one_of_subsingleton _ _ fun _ _ ha hb ↦ Fin.ext (ha.symm.trans hb)
  have h2 : ∑ j ∈ Finset.univ.erase i, (if j.1 + 1 = i.1 then (1 : ℝ) else 0) ≤ 1 :=
    sum_ite_le_one_of_subsingleton _ _ fun _ _ ha hb ↦ Fin.ext (by omega)
  calc
    ∑ j ∈ Finset.univ.erase i, ‖helmholtz1DTridiag N i j‖
        ≤ (∑ j ∈ Finset.univ.erase i, if i.1 + 1 = j.1 then (1 : ℝ) else 0) +
            ∑ j ∈ Finset.univ.erase i, if j.1 + 1 = i.1 then (1 : ℝ) else 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hbound
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- Standard 5-point finite-difference discretization of `(η - Δ) u = f` on an `N × N` interior
grid of `(0, 1) × (0, 1)` with spacing `h = 1 / (N + 1)`. -/
noncomputable def helmholtz2DGridMatrix (N : ℕ) (η : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  (1 / helmholtzGridSpacing N ^ 2) •
      kroneckerSum (helmholtz1DTridiag N) (helmholtz1DTridiag N) +
    η • 1

/-- Definitional expansion of `helmholtz2DGridMatrix`. -/
theorem helmholtz2DGridMatrix_def (N : ℕ) (η : ℝ) :
    helmholtz2DGridMatrix N η =
      (1 / helmholtzGridSpacing N ^ 2) •
          kroneckerSum (helmholtz1DTridiag N) (helmholtz1DTridiag N) +
        η • 1 := by
  rfl

/-- Entrywise 5-point stencil formula for `helmholtz2DGridMatrix`. -/
theorem helmholtz2DGridMatrix_apply (N : ℕ) (η : ℝ) (i j : Fin N × Fin N) :
    helmholtz2DGridMatrix N η i j =
      if i = j then 4 / helmholtzGridSpacing N ^ 2 + η
      else if (i.2 = j.2 ∧ (i.1.1 + 1 = j.1.1 ∨ j.1.1 + 1 = i.1.1)) ∨
          (i.1 = j.1 ∧ (i.2.1 + 1 = j.2.1 ∨ j.2.1 + 1 = i.2.1))
        then -(1 / helmholtzGridSpacing N ^ 2)
      else 0 := by
  rw [helmholtz2DGridMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    kroneckerSum_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · subst h1; subst h2
    simp only [helmholtz1DTridiag_apply, ↓reduceIte, mul_one]
    ring
  · subst h1
    have hneq : (i₁, i₂) ≠ (i₁, j₂) := fun h ↦ h2 (congrArg Prod.snd h)
    have hval : i₂.1 ≠ j₂.1 := fun h ↦ h2 (Fin.ext h)
    simp only [hneq, ↓reduceIte, mul_zero, add_zero, helmholtz1DTridiag_apply, hval, h2,
      false_and, false_or]
    by_cases hadj : i₂.1 + 1 = j₂.1 ∨ j₂.1 + 1 = i₂.1
    · simp only [hadj, ↓reduceIte, true_and]; ring
    · simp [hadj]
  · subst h2
    have hneq : (i₁, i₂) ≠ (j₁, i₂) := fun h ↦ h1 (congrArg Prod.fst h)
    have hval : i₁.1 ≠ j₁.1 := fun h ↦ h1 (Fin.ext h)
    simp only [hneq, ↓reduceIte, mul_zero, add_zero, helmholtz1DTridiag_apply, hval, h1,
      false_and, or_false]
    by_cases hadj : i₁.1 + 1 = j₁.1 ∨ j₁.1 + 1 = i₁.1
    · simp only [hadj, ↓reduceIte, true_and]; ring
    · simp [hadj]
  · have hneq : (i₁, i₂) ≠ (j₁, j₂) := fun h ↦ h1 (congrArg Prod.fst h)
    simp [hneq, h1, h2]

/-- Symmetry of the 5-point finite-difference Helmholtz matrix `helmholtz2DGridMatrix`. -/
theorem isSymm_helmholtz2DGridMatrix (N : ℕ) (η : ℝ) :
    (helmholtz2DGridMatrix N η).IsSymm := by
  rw [helmholtz2DGridMatrix_def]
  exact ((isSymm_helmholtz1DTridiag N).kroneckerSum (isSymm_helmholtz1DTridiag N)).smul _ |>.add
    ((isSymm_one).smul _)

/-- Diagonal entries of `helmholtz2DGridMatrix N η` equal `4 / h² + η`. -/
@[simp, grind =]
theorem helmholtz2DGridMatrix_diag (N : ℕ) (η : ℝ) (i : Fin N × Fin N) :
    helmholtz2DGridMatrix N η i i = 4 / helmholtzGridSpacing N ^ 2 + η := by
  rw [helmholtz2DGridMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- For `0 < η`, every diagonal entry of `helmholtz2DGridMatrix N η` is strictly positive. -/
theorem helmholtz2DGridMatrix_diag_pos (N : ℕ) {η : ℝ} (hη : 0 < η) (i : Fin N × Fin N) :
    0 < helmholtz2DGridMatrix N η i i := by
  rw [helmholtz2DGridMatrix_diag]
  have hh : 0 < helmholtzGridSpacing N := helmholtzGridSpacing_pos N
  positivity

private lemma sum_erase_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b : α, if b = a then 0 else f b := by
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else f b) (Finset.mem_univ a)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]

private lemma offDiagRowSum_kroneckerSum {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [NormedRing R]
    (A : Matrix m m R) (B : Matrix n n R) (i : m × n) :
    (kroneckerSum A B).offDiagRowSum i = A.offDiagRowSum i.1 + B.offDiagRowSum i.2 := by
  rcases i with ⟨i₁, i₂⟩
  rw [offDiagRowSum_def, offDiagRowSum_def, offDiagRowSum_def, sum_erase_eq_sum_ite (i₁, i₂),
    sum_erase_eq_sum_ite i₁, sum_erase_eq_sum_ite i₂, Fintype.sum_prod_type]
  have hpt : ∀ j₁ : m, ∀ j₂ : n,
      (if (j₁, j₂) = (i₁, i₂) then 0 else ‖kroneckerSum A B (i₁, i₂) (j₁, j₂)‖) =
        if j₁ = i₁ then (if j₂ = i₂ then 0 else ‖B i₂ j₂‖)
        else (if j₂ = i₂ then ‖A i₁ j₁‖ else 0) := by
    intro j₁ j₂
    by_cases h1 : j₁ = i₁ <;> by_cases h2 : j₂ = i₂
    · subst h1; subst h2; simp
    · subst h1
      have hne : (j₁, j₂) ≠ (j₁, i₂) := fun h ↦ h2 (congrArg Prod.snd h)
      simp [hne, h2, Ne.symm h2]
    · subst h2
      have hne : (j₁, j₂) ≠ (i₁, j₂) := fun h ↦ h1 (congrArg Prod.fst h)
      simp [hne, h1, Ne.symm h1]
    · have hne : (j₁, j₂) ≠ (i₁, i₂) := fun h ↦ h1 (congrArg Prod.fst h)
      simp [hne, h1, h2, Ne.symm h1, Ne.symm h2]
  have hinner : ∀ j₁ : m,
      (∑ j₂ : n, if (j₁, j₂) = (i₁, i₂) then 0 else ‖kroneckerSum A B (i₁, i₂) (j₁, j₂)‖) =
        if j₁ = i₁ then ∑ j₂ : n, (if j₂ = i₂ then 0 else ‖B i₂ j₂‖) else ‖A i₁ j₁‖ := by
    intro j₁
    simp_rw [hpt j₁]
    by_cases h1 : j₁ = i₁
    · simp [h1]
    · simp [h1]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j₁ ↦ if j₁ = i₁ then ∑ j₂ : n, (if j₂ = i₂ then 0 else ‖B i₂ j₂‖) else ‖A i₁ j₁‖)
    (Finset.mem_univ i₁)]
  simp only [↓reduceIte]
  rw [add_comm, ← sum_erase_eq_sum_ite i₁]
  congr 1
  exact Finset.sum_congr rfl fun j₁ hj₁ ↦ by simp [Finset.ne_of_mem_erase hj₁]

/-- Off-diagonal row norm sum of `helmholtz2DGridMatrix N η` is at most `4 / h²`. -/
theorem offDiagRowSum_helmholtz2DGridMatrix_le (N : ℕ) (η : ℝ) (i : Fin N × Fin N) :
    (helmholtz2DGridMatrix N η).offDiagRowSum i ≤ 4 / helmholtzGridSpacing N ^ 2 := by
  have hsum : (helmholtz2DGridMatrix N η).offDiagRowSum i =
      (1 / helmholtzGridSpacing N ^ 2) *
        ((helmholtz1DTridiag N).offDiagRowSum i.1 +
          (helmholtz1DTridiag N).offDiagRowSum i.2) := by
    rw [← offDiagRowSum_kroneckerSum (helmholtz1DTridiag N) (helmholtz1DTridiag N) i,
      offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [helmholtz2DGridMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), smul_zero, add_zero,
      smul_eq_mul, norm_mul, Real.norm_of_nonneg (by positivity)]
  rw [hsum]
  have hle : (helmholtz1DTridiag N).offDiagRowSum i.1 +
      (helmholtz1DTridiag N).offDiagRowSum i.2 ≤ 4 := by
    linarith [offDiagRowSum_helmholtz1DTridiag_le N i.1, offDiagRowSum_helmholtz1DTridiag_le N i.2]
  calc
    (1 / helmholtzGridSpacing N ^ 2) *
        ((helmholtz1DTridiag N).offDiagRowSum i.1 +
          (helmholtz1DTridiag N).offDiagRowSum i.2)
        ≤ (1 / helmholtzGridSpacing N ^ 2) * 4 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 4 / helmholtzGridSpacing N ^ 2 := by ring

/-- For `0 < η`, `helmholtz2DGridMatrix N η` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_helmholtz2DGridMatrix (N : ℕ) {η : ℝ} (hη : 0 < η) :
    (helmholtz2DGridMatrix N η).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff]
  intro i
  have hpos := helmholtz2DGridMatrix_diag_pos N hη i
  rw [Real.norm_of_nonneg hpos.le, helmholtz2DGridMatrix_diag]
  linarith [offDiagRowSum_helmholtz2DGridMatrix_le N η i]

/-- For `0 < η`, the 5-point finite-difference Helmholtz matrix `helmholtz2DGridMatrix N η` is
symmetric positive definite. -/
theorem posDef_helmholtz2DGridMatrix (N : ℕ) {η : ℝ} (hη : 0 < η) :
    (helmholtz2DGridMatrix N η).PosDef := by
  have hH : (helmholtz2DGridMatrix N η).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_helmholtz2DGridMatrix N η)
  exact hH.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ (helmholtz2DGridMatrix_diag_pos N hη i).le)
    (isStrictlyRowDiagDominant_helmholtz2DGridMatrix N hη)

end GridHelmholtzMatrix

end Papers.arxiv_2205_09833

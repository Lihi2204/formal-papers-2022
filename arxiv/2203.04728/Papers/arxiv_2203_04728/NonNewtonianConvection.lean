module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Martin Horvat, Gregor Kosec,
   "Dynamic mode decomposition as an analysis tool for time-dependent partial differential
   equations", arXiv:2203.04728 (v1), https://arxiv.org/abs/2203.04728 (DOI:
   10.23919/SpliTech55088.2022.9854243). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Non-Newtonian Boussinesq Natural Convection and Ostwald–de Waele Power-Law Rheology

This module formalizes the continuum partial differential equation system and scalar observables
governing two-dimensional incompressible non-Newtonian natural convection with Ostwald–de Waele
power-law rheology in a differentially heated square cavity.

## Main declarations

* `Papers.arxiv_2203_04728.velocityGradMatrix`, `Papers.arxiv_2203_04728.symmGradMatrix`: planar
  velocity
  gradient matrix $(\nabla \mathbf{v})_{ij} = \partial_j v_i$ and symmetric strain-rate tensor
  $S(\mathbf{v}) = \nabla \mathbf{v} + (\nabla \mathbf{v})^\top$, together with symmetry
  (`Papers.arxiv_2203_04728.isSymm_symmGradMatrix`) and divergence trace identity
  (`Papers.arxiv_2203_04728.trace_symmGradMatrix`).
* `Papers.arxiv_2203_04728.frobeniusNorm2D`, `Papers.arxiv_2203_04728.shearRate`:
  two-dimensional matrix
  Frobenius norm (with orthogonal conjugation invariance
  `Papers.arxiv_2203_04728.frobeniusNorm2D_conj_orthogonal`) and scalar shear-rate invariant
  $\dot{\gamma}(\mathbf{v}) = \sqrt{\frac{1}{2} \|S(\mathbf{v})\|_F^2}$.
* `Papers.arxiv_2203_04728.powerLawViscosity`, `Papers.arxiv_2203_04728.literalPaperViscosity`:
  standard
  Ostwald–de Waele power-law viscosity $\eta_0 (\frac{1}{2} \|S(\mathbf{v})\|_F^2)^{(n-1)/2}
  = \eta_0 \dot{\gamma}^{n-1}$ and the literal printed viscosity expression
  $\eta_0 (\frac{1}{2} \|S(\mathbf{v})\|_F)^{(n-1)/2}$, with unconditional Newtonian reduction at
  $n = 1$, strict shear-thinning ($n < 1$) and shear-thickening ($1 < n$) monotonicity, and planar
  Couette shear (`Papers.arxiv_2203_04728.couetteShear`) scaling comparisons.
* `Papers.arxiv_2203_04728.divWeightedGrad`, `Papers.arxiv_2203_04728.divWeightedVelGrad`:
  variable-coefficient
  scalar and vector gradient-divergence operators reducing to $\kappa_0 \Delta T$ and
  $\eta_0 \Delta \mathbf{v}$ on $C^2$ fields for constant coefficients.
* `Papers.arxiv_2203_04728.BoussinesqParams`,
  `Papers.arxiv_2203_04728.IsNonNewtonianBoussinesqSolutionOn`:
  physical parameter bundle and classical solution predicate for the coupled incompressible
  non-Newtonian Boussinesq momentum and thermal advection-diffusion system, together with reduction
  to `TauCeti.PDE.IsClassicalNavierStokesOn` in the Newtonian isothermal regime ($n = 1$,
  $\beta = 0$) and smooth stratified Couette–Boussinesq solutions across all positive physical
  parameters (instantiated at both $n = 3/5$ and $n = 1$).
* `Papers.arxiv_2203_04728.IsDifferentiallyHeatedCavityBC`,
  `Papers.arxiv_2203_04728.rayleighNumber`,
  `Papers.arxiv_2203_04728.wallNusseltNumber`, `Papers.arxiv_2203_04728.conductionTemp`:
  differentially heated
  unit-cavity boundary conditions, generalized Ostwald–de Waele Rayleigh number, boundary Nusselt
  number observable, and the harmonic pure-conduction profile achieving baseline $\mathrm{Nu} = 1$.

## Source correspondence

* Source file: `conference_dmd.tex`.
* Boundary Nusselt number observable (Introduction, lines 90–94, and Section IV,
  lines 516–519): `Papers.arxiv_2203_04728.wallNusseltNumber`,
  `Papers.arxiv_2203_04728.conductionTemp`,
  `Papers.arxiv_2203_04728.wallNusseltNumber_conductionTemp`.
* Coupled non-Newtonian Boussinesq PDE system (Section IV, Eqs. `(17)`–`(20)`,
  lines 458–476):
  `Papers.arxiv_2203_04728.divWeightedGrad`, `Papers.arxiv_2203_04728.divWeightedVelGrad`,
  `Papers.arxiv_2203_04728.BoussinesqParams`,
  `Papers.arxiv_2203_04728.IsNonNewtonianBoussinesqSolutionOn`,
  `Papers.arxiv_2203_04728.IsNonNewtonianBoussinesqSolutionOn.isClassicalNavierStokesOn`,
  `Papers.arxiv_2203_04728.isNonNewtonianBoussinesqSolutionOn_couetteShear`,
  `Papers.arxiv_2203_04728.isNonNewtonianBoussinesqSolutionOn_oscillatoryCouetteShear`.
* Ostwald–de Waele power-law rheology, Newtonian limit $n = 1$, and shear-thinning regime
  (Section IV, Eq. `(20)`, lines 468–485 and 551–554):
  `Papers.arxiv_2203_04728.velocityGradMatrix`, `Papers.arxiv_2203_04728.symmGradMatrix`,
  `Papers.arxiv_2203_04728.frobeniusNorm2D`, `Papers.arxiv_2203_04728.shearRate`,
  `Papers.arxiv_2203_04728.powerLawViscosity`, `Papers.arxiv_2203_04728.literalPaperViscosity`,
  `Papers.arxiv_2203_04728.powerLawViscosity_one`,
  `Papers.arxiv_2203_04728.literalPaperViscosity_one`,
  `Papers.arxiv_2203_04728.powerLawViscosity_strictAnti_of_lt_one`,
  `Papers.arxiv_2203_04728.powerLawViscosity_lt_of_powerIndex_lt`,
  `Papers.arxiv_2203_04728.couetteShear`.
* Differentially heated square cavity boundary conditions and Rayleigh number
  (Section IV, lines 486–514):
  `Papers.arxiv_2203_04728.IsDifferentiallyHeatedCavityBC`,
  `Papers.arxiv_2203_04728.rayleighNumber`,
  `Papers.arxiv_2203_04728.rayleighNumber_powerIndex_one`,
  `Papers.arxiv_2203_04728.isDifferentiallyHeatedCavityBC_zero_conductionTemp`.

## Formalization Notes

* Statement discrepancy in Eq. `(20)` (lines 468–470): the printed viscosity formula
  $\eta = \eta_0 (\frac{1}{2} \|\nabla \mathbf{v} + (\nabla \mathbf{v})^\top\|)^{(n-1)/2}$ omits
  the square on the Frobenius norm inside the second strain-rate invariant
  $\dot{\gamma}^2 = \frac{1}{2} \|\nabla \mathbf{v} + (\nabla \mathbf{v})^\top\|_F^2$ (cf.
  Kosec and Šarler, 2013, and Rot and Kosec, 2022). On the unit planar Couette shear
  $\mathbf{v}(x_0, x_1) = (x_1, 0)$ where $\dot{\gamma} = 1$, the standard Ostwald–de Waele law
  `Papers.arxiv_2203_04728.powerLawViscosity` evaluates to $\eta_0$ and scales homogeneous shear
  rates by
  $c^{n-1}$, whereas the literal printed expression
  `Papers.arxiv_2203_04728.literalPaperViscosity`
  evaluates to $\eta_0 (\sqrt{2}/2)^{(n-1)/2} \neq \eta_0$ for $\eta_0 > 0$ and $n \neq 1$ (in
  particular at $n = 3/5$) and scales by $c^{(n-1)/2}$. Both expressions coincide unconditionally
  with $\eta_0$ in the Newtonian limit $n = 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_04728

open InnerProductSpace Laplacian Matrix Set
open scoped ContDiff Gradient InnerProductSpace Matrix

/-! ### Planar velocity gradient, symmetric strain-rate tensor, Frobenius norm, and shear rate -/

/-- Planar velocity gradient matrix $(\nabla \mathbf{v}(x))_{ij} = D\mathbf{v}(x)(e_j)_i$ of a
vector field $\mathbf{v} : \mathbb{R}^2 \to \mathbb{R}^2$ at $x \in \mathbb{R}^2$ with respect to
the standard orthonormal basis of $\mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def velocityGradMatrix (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ fderiv ℝ v x (EuclideanSpace.single j 1) i

/-- Defining equation for `velocityGradMatrix` as a $2 \times 2$ real matrix. -/
theorem velocityGradMatrix_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGradMatrix v x = fun i j ↦ fderiv ℝ v x (EuclideanSpace.single j 1) i := rfl

@[simp, grind =]
theorem velocityGradMatrix_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    velocityGradMatrix v x i j = fderiv ℝ v x (EuclideanSpace.single j 1) i := rfl

@[simp, grind =]
theorem velocityGradMatrix_zero (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGradMatrix 0 x = 0 := by
  ext i j
  simp

/-- The matrix trace of the planar velocity gradient equals the coordinate-free pointwise
divergence $\mathrm{div}\,\mathbf{v}(x) = \mathrm{tr}(D\mathbf{v}(x))$. -/
theorem trace_velocityGradMatrix (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (velocityGradMatrix v x) = TauCeti.PDE.pointwiseDiv v x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis (fderiv ℝ v x : _ →ₗ[ℝ] _)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Symmetric strain-rate tensor
$S(\mathbf{v})(x) = \nabla \mathbf{v}(x) + (\nabla \mathbf{v}(x))^\top$ of a planar velocity field
$\mathbf{v} : \mathbb{R}^2 \to \mathbb{R}^2$ at $x \in \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def symmGradMatrix (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  velocityGradMatrix v x + (velocityGradMatrix v x)ᵀ

/-- Defining equation for `symmGradMatrix`. -/
theorem symmGradMatrix_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    symmGradMatrix v x = velocityGradMatrix v x + (velocityGradMatrix v x)ᵀ := rfl

@[simp, grind =]
theorem symmGradMatrix_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    symmGradMatrix v x i j = velocityGradMatrix v x i j + velocityGradMatrix v x j i := rfl

@[simp, grind =]
theorem symmGradMatrix_zero (x : EuclideanSpace ℝ (Fin 2)) :
    symmGradMatrix 0 x = 0 := by
  ext i j
  simp

/-- The strain-rate matrix $S(\mathbf{v})(x) = \nabla \mathbf{v}(x) + (\nabla \mathbf{v}(x))^\top$
is symmetric at every point $x \in \mathbb{R}^2$. -/
theorem isSymm_symmGradMatrix (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (symmGradMatrix v x).IsSymm := by
  rw [Matrix.IsSymm, symmGradMatrix_def, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

/-- The trace of the symmetric strain-rate matrix equals twice the pointwise divergence
$\mathrm{tr}(S(\mathbf{v})(x)) = 2\,\mathrm{div}\,\mathbf{v}(x)$. -/
theorem trace_symmGradMatrix (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (symmGradMatrix v x) = 2 * TauCeti.PDE.pointwiseDiv v x := by
  rw [symmGradMatrix_def, Matrix.trace_add, Matrix.trace_transpose, trace_velocityGradMatrix,
    two_mul]

/-- Frobenius norm $\|M\|_F = \sqrt{\sum_{i,j} M_{ij}^2}$ of a $2 \times 2$ real matrix. -/
@[expose, nolint defsWithUnderscore]
def frobeniusNorm2D (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2)

/-- Defining equation for `frobeniusNorm2D`. -/
theorem frobeniusNorm2D_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNorm2D M = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) := rfl

@[simp, grind =]
theorem frobeniusNorm2D_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNorm2D M ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2 := by
  rw [frobeniusNorm2D_def, Real.sq_sqrt]
  positivity

/-- The Frobenius norm of any $2 \times 2$ real matrix is nonnegative. -/
theorem frobeniusNorm2D_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ frobeniusNorm2D M :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem frobeniusNorm2D_zero : frobeniusNorm2D 0 = 0 := by
  simp [frobeniusNorm2D_def]

@[simp, grind =]
theorem frobeniusNorm2D_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNorm2D Mᵀ = frobeniusNorm2D M := by
  rw [frobeniusNorm2D_def, frobeniusNorm2D_def, Finset.sum_comm]
  rfl

private lemma sum_sq_eq_trace_transpose_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2) = Matrix.trace (Aᵀ * A) := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- **Orthogonal frame invariance of the Frobenius norm.** Conjugating a $2 \times 2$ real matrix
$M$ by an orthogonal matrix $Q$ satisfying $Q^\top Q = I$ preserves $\|M\|_F$. -/
theorem frobeniusNorm2D_conj_orthogonal {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qᵀ * Q = 1)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNorm2D (Q * M * Qᵀ) = frobeniusNorm2D M := by
  rw [frobeniusNorm2D_def, frobeniusNorm2D_def, sum_sq_eq_trace_transpose_mul,
    sum_sq_eq_trace_transpose_mul]
  congr 1
  have hgram : (Q * M * Qᵀ)ᵀ * (Q * M * Qᵀ) = Q * (Mᵀ * M) * Qᵀ := by
    calc (Q * M * Qᵀ)ᵀ * (Q * M * Qᵀ)
        = Q * Mᵀ * (Qᵀ * Q) * M * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Q * (Mᵀ * M) * Qᵀ := by
          rw [hQ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- Scalar shear-rate magnitude $\dot{\gamma}(\mathbf{v})(x) =
\sqrt{\frac{1}{2} \sum_{i,j} S(\mathbf{v})(x)_{ij}^2}$ of a planar velocity field $\mathbf{v}$ at
$x \in \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def shearRate (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, (symmGradMatrix v x i j) ^ 2)

/-- Defining equation for `shearRate`. -/
theorem shearRate_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearRate v x =
      Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, (symmGradMatrix v x i j) ^ 2) := rfl

/-- The scalar shear rate is nonnegative everywhere. -/
theorem shearRate_nonneg (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ shearRate v x :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem shearRate_zero (x : EuclideanSpace ℝ (Fin 2)) :
    shearRate 0 x = 0 := by
  simp [shearRate_def]

@[simp, grind =]
theorem shearRate_apply_sq (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearRate v x ^ 2 = (1 / 2 : ℝ) * frobeniusNorm2D (symmGradMatrix v x) ^ 2 := by
  rw [shearRate_def, Real.sq_sqrt (by positivity), frobeniusNorm2D_apply]

/-- Relation between the scalar shear rate and the Frobenius norm of the symmetric strain-rate
tensor: $\dot{\gamma}(\mathbf{v})(x) = \sqrt{1/2}\,\|S(\mathbf{v})(x)\|_F$. -/
theorem shearRate_eq_frobeniusNorm2D (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearRate v x = Real.sqrt (1 / 2) * frobeniusNorm2D (symmGradMatrix v x) := by
  rw [shearRate_def, frobeniusNorm2D_def, Real.sqrt_mul (by positivity)]

/-! ### Ostwald–de Waele power-law viscosity, Newtonian limit, and Couette shear rheology -/

/-- Standard Ostwald–de Waele power-law dynamic viscosity
$\eta(\mathbf{v})(x) = \eta_0 \left(\frac{1}{2} \|S(\mathbf{v})(x)\|_F^2\right)^{(n - 1) / 2}$
with consistency constant $\eta_0$ and power-law index $n$. -/
@[expose, nolint defsWithUnderscore]
def powerLawViscosity (η₀ n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  η₀ * ((1 / 2 : ℝ) * frobeniusNorm2D (symmGradMatrix v x) ^ 2) ^ ((n - 1) / 2)

/-- Defining equation for `powerLawViscosity`. -/
theorem powerLawViscosity_def (η₀ n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ n v x =
      η₀ * ((1 / 2 : ℝ) * frobeniusNorm2D (symmGradMatrix v x) ^ 2) ^ ((n - 1) / 2) := rfl

/-- The Ostwald–de Waele viscosity equals $\eta_0 \dot{\gamma}(\mathbf{v})(x)^{n - 1}$ for all
parameters $\eta_0, n \in \mathbb{R}$, velocity fields $\mathbf{v}$, and points $x$. -/
@[grind =]
theorem powerLawViscosity_eq_shearRate_rpow (η₀ n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ n v x = η₀ * shearRate v x ^ (n - 1) := by
  rw [powerLawViscosity_def, ← shearRate_apply_sq, ← Real.rpow_natCast (shearRate v x) 2,
    Nat.cast_ofNat, ← Real.rpow_mul (shearRate_nonneg v x)]
  ring_nf

/-- Literal viscosity expression $\eta_0 \left(\frac{1}{2} \|S(\mathbf{v})(x)\|_F\right)^{(n-1)/2}$
obtained when the Frobenius norm of the symmetric strain-rate tensor is left unsquared. -/
@[expose, nolint defsWithUnderscore]
def literalPaperViscosity (η₀ n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  η₀ * ((1 / 2 : ℝ) * frobeniusNorm2D (symmGradMatrix v x)) ^ ((n - 1) / 2)

/-- Defining equation for `literalPaperViscosity`. -/
theorem literalPaperViscosity_def (η₀ n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ n v x =
      η₀ * ((1 / 2 : ℝ) * frobeniusNorm2D (symmGradMatrix v x)) ^ ((n - 1) / 2) := rfl

@[simp, grind =]
theorem literalPaperViscosity_apply (η₀ n : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ n v x =
      η₀ * ((1 / 2 : ℝ) * frobeniusNorm2D (symmGradMatrix v x)) ^ ((n - 1) / 2) := rfl

/-- **Newtonian limit of the Ostwald–de Waele law ($n = 1$).** At unit power-law index $n = 1$,
`powerLawViscosity` reduces identically to the constant viscosity $\eta_0$. -/
@[simp, grind =]
theorem powerLawViscosity_one (η₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ 1 v x = η₀ := by
  simp [powerLawViscosity_def]

/-- **Newtonian limit of the unsquared viscosity formula ($n = 1$).** At unit power-law index
$n = 1$, `literalPaperViscosity` also reduces identically to $\eta_0$. -/
@[grind =]
theorem literalPaperViscosity_one (η₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ 1 v x = η₀ := by
  simp

/-- For $\eta_0 > 0$ and $\dot{\gamma}(\mathbf{v})(x) > 0$, the Ostwald–de Waele viscosity is
strictly positive for every real power-law index $n$. -/
theorem powerLawViscosity_pos {η₀ : ℝ} (hη₀ : 0 < η₀) (n : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 < shearRate v x) :
    0 < powerLawViscosity η₀ n v x := by
  rw [powerLawViscosity_eq_shearRate_rpow]
  exact mul_pos hη₀ (Real.rpow_pos_of_pos hγ (n - 1))

/-- **Strict shear-thinning monotonicity ($n < 1$).** When $\eta_0 > 0$ and $n < 1$, strictly
larger positive shear rates yield strictly smaller effective viscosity. -/
theorem powerLawViscosity_strictAnti_of_lt_one {η₀ n : ℝ} (hη₀ : 0 < η₀) (hn : n < 1)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : 0 < shearRate v₁ x₁) (hγ : shearRate v₁ x₁ < shearRate v₂ x₂) :
    powerLawViscosity η₀ n v₂ x₂ < powerLawViscosity η₀ n v₁ x₁ := by
  rw [powerLawViscosity_eq_shearRate_rpow, powerLawViscosity_eq_shearRate_rpow]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hγ₁ hγ (sub_neg.mpr hn)) hη₀

/-- **Strict shear-thickening monotonicity ($1 < n$).** When $\eta_0 > 0$ and $1 < n$, strictly
larger shear rates yield strictly larger effective viscosity. -/
theorem powerLawViscosity_strictMono_of_one_lt {η₀ n : ℝ} (hη₀ : 0 < η₀) (hn : 1 < n)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hγ : shearRate v₁ x₁ < shearRate v₂ x₂) :
    powerLawViscosity η₀ n v₁ x₁ < powerLawViscosity η₀ n v₂ x₂ := by
  rw [powerLawViscosity_eq_shearRate_rpow, powerLawViscosity_eq_shearRate_rpow]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (shearRate_nonneg v₁ x₁) hγ (sub_pos.mpr hn)) hη₀

/-- **Reduced high-gradient penalty for smaller power-law indices.** At any point with super-unit
shear rate $\dot{\gamma}(\mathbf{v})(x) > 1$ and $\eta_0 > 0$, decreasing the power-law index from
$n_2$ to $n_1 < n_2$ strictly decreases the effective viscosity. -/
theorem powerLawViscosity_lt_of_powerIndex_lt {η₀ n₁ n₂ : ℝ} (hη₀ : 0 < η₀) (hn : n₁ < n₂)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < shearRate v x) :
    powerLawViscosity η₀ n₁ v x < powerLawViscosity η₀ n₂ v x := by
  rw [powerLawViscosity_eq_shearRate_rpow, powerLawViscosity_eq_shearRate_rpow]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hγ (sub_lt_sub_right hn 1)) hη₀

/-- Planar Couette simple-shear velocity field $\mathbf{v}_{\dot{\gamma}}(x_0, x_1) =
(\dot{\gamma} x_1, 0)$ on $\mathbb{R}^2$ with shear rate parameter $\dot{\gamma} \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def couetteShear (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![γDot * x 1, 0]

/-- Defining equation for `couetteShear`. -/
theorem couetteShear_def (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    couetteShear γDot x = WithLp.toLp 2 ![γDot * x 1, 0] := rfl

@[simp, grind =]
theorem couetteShear_apply_zero (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    couetteShear γDot x 0 = γDot * x 1 := rfl

@[simp, grind =]
theorem couetteShear_apply_one (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    couetteShear γDot x 1 = 0 := rfl

private def couetteShearCLM (γDot : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (γDot • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
    (EuclideanSpace.single (0 : Fin 2) 1)

private lemma couetteShear_eq_clm (γDot : ℝ) :
    couetteShear γDot = ⇑(couetteShearCLM γDot) := by
  ext x i
  fin_cases i <;> simp [couetteShear_def, couetteShearCLM]

private lemma fderiv_couetteShear (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (couetteShear γDot) x = couetteShearCLM γDot := by
  rw [couetteShear_eq_clm]
  exact (couetteShearCLM γDot).fderiv

/-- The planar Couette shear field is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_couetteShear {n : WithTop ℕ∞} (γDot : ℝ) :
    ContDiff ℝ n (couetteShear γDot) := by
  rw [couetteShear_eq_clm]
  exact (couetteShearCLM γDot).contDiff

private lemma velocityGradMatrix_couetteShear (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGradMatrix (couetteShear γDot) x = Matrix.of ![![0, γDot], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [velocityGradMatrix_apply, fderiv_couetteShear, couetteShearCLM]

/-- The planar Couette shear field is classically divergence-free on all of $\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_couetteShear (γDot : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (couetteShear γDot) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  refine ⟨(contDiff_couetteShear (n := 1) γDot).differentiable one_ne_zero |>.differentiableOn,
    fun x _ ↦ ?_⟩
  rw [← trace_velocityGradMatrix, velocityGradMatrix_couetteShear]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Directional self-convection $(\mathbf{v}_{\dot{\gamma}} \cdot \nabla)\mathbf{v}_{\dot{\gamma}}$
vanishes identically on $\mathbb{R}^2$. -/
@[grind =]
theorem directionalConvection_couetteShear_self (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.directionalConvection (couetteShear γDot) (couetteShear γDot) x = 0 := by
  rw [TauCeti.PDE.directionalConvection_apply, fderiv_couetteShear]
  ext i
  fin_cases i <;> simp [couetteShearCLM]

/-- On planar Couette shear $\mathbf{v}_{\dot{\gamma}}$, the symmetric strain-rate matrix has
constant Frobenius norm $\sqrt{2}\,|\dot{\gamma}|$ at every $x \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem frobeniusNorm2D_symmGradMatrix_couetteShear (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    frobeniusNorm2D (symmGradMatrix (couetteShear γDot) x) = Real.sqrt 2 * |γDot| := by
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, (symmGradMatrix (couetteShear γDot) x i j) ^ 2) =
      2 * γDot ^ 2 := by
    simp only [Fin.sum_univ_two, symmGradMatrix_apply, velocityGradMatrix_couetteShear,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  rw [frobeniusNorm2D_def, hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- The scalar shear rate of planar Couette shear $\mathbf{v}_{\dot{\gamma}}$ equals
$|\dot{\gamma}|$ at every point $x \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem shearRate_couetteShear (γDot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearRate (couetteShear γDot) x = |γDot| := by
  rw [shearRate_eq_frobeniusNorm2D, frobeniusNorm2D_symmGradMatrix_couetteShear, ← mul_assoc,
    ← Real.sqrt_mul (by positivity)]
  norm_num

/-- For $\dot{\gamma} > 0$, the scalar shear rate of $\mathbf{v}_{\dot{\gamma}}$ equals
$\dot{\gamma}$. -/
theorem shearRate_couetteShear_of_pos {γDot : ℝ} (hγ : 0 < γDot)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearRate (couetteShear γDot) x = γDot := by
  rw [shearRate_couetteShear, abs_of_pos hγ]

/-- **Ostwald–de Waele viscosity on planar Couette shear.** For $\dot{\gamma} > 0$, the power-law
viscosity evaluates to $\eta_0 \dot{\gamma}^{n - 1}$. -/
theorem powerLawViscosity_couetteShear (η₀ n : ℝ) {γDot : ℝ} (hγ : 0 < γDot)
    (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ n (couetteShear γDot) x = η₀ * γDot ^ (n - 1) := by
  rw [powerLawViscosity_eq_shearRate_rpow, shearRate_couetteShear_of_pos hγ]

/-- **Ostwald–de Waele shear-stress power law.** For $\dot{\gamma} > 0$, the Couette shear stress
$\tau = \eta(\mathbf{v}_{\dot{\gamma}}) \dot{\gamma}$ equals $\eta_0 \dot{\gamma}^n$. -/
theorem powerLawViscosity_couetteShear_mul_shear (η₀ n : ℝ) {γDot : ℝ} (hγ : 0 < γDot)
    (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ n (couetteShear γDot) x * γDot = η₀ * γDot ^ n := by
  rw [powerLawViscosity_couetteShear η₀ n hγ, mul_assoc, ← Real.rpow_add_one hγ.ne', sub_add_cancel]

/-- **Homogeneous index-$n$ scaling of Ostwald–de Waele viscosity.** Rescaling a positive Couette
shear rate $\dot{\gamma} > 0$ by $c > 0$ scales `powerLawViscosity` by $c^{n - 1}$. -/
theorem powerLawViscosity_couetteShear_scale (η₀ n : ℝ) {c γDot : ℝ} (hc : 0 < c)
    (hγ : 0 < γDot) (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ n (couetteShear (c * γDot)) x =
      c ^ (n - 1) * powerLawViscosity η₀ n (couetteShear γDot) x := by
  rw [powerLawViscosity_couetteShear η₀ n (mul_pos hc hγ),
    powerLawViscosity_couetteShear η₀ n hγ, Real.mul_rpow hc.le hγ.le]
  ring

/-- At unit Couette shear $\dot{\gamma} = 1$, `powerLawViscosity` equals $\eta_0$ for every real
power-law index $n$. -/
@[simp, grind =]
theorem powerLawViscosity_couetteShear_one (η₀ n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ n (couetteShear 1) x = η₀ := by
  rw [powerLawViscosity_couetteShear η₀ n zero_lt_one, Real.one_rpow, mul_one]

/-- At unit Couette shear $\dot{\gamma} = 1$, the unsquared viscosity expression
`literalPaperViscosity` evaluates to $\eta_0 (\sqrt{2}/2)^{(n - 1)/2}$. -/
theorem literalPaperViscosity_couetteShear_one (η₀ n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ n (couetteShear 1) x =
      η₀ * (Real.sqrt 2 / 2) ^ ((n - 1) / 2) := by
  rw [literalPaperViscosity_def, frobeniusNorm2D_symmGradMatrix_couetteShear, abs_one, mul_one]
  ring_nf

private lemma sqrt_two_div_two_lt_one : Real.sqrt 2 / 2 < 1 := by
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]
    norm_num
  linarith

/-- **Unit-shear discrepancy of the unsquared viscosity expression.** For every $\eta_0 > 0$ and
non-Newtonian index $n \neq 1$, `literalPaperViscosity` at unit Couette shear $\dot{\gamma} = 1$
differs from $\eta_0$. -/
theorem literalPaperViscosity_couetteShear_one_ne {η₀ n : ℝ} (hη₀ : 0 < η₀) (hn : n ≠ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ n (couetteShear 1) x ≠ η₀ := by
  rw [literalPaperViscosity_couetteShear_one]
  intro heq
  have hbase_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have hpow_eq_one : (Real.sqrt 2 / 2) ^ ((n - 1) / 2) = 1 :=
    mul_left_cancel₀ hη₀.ne' (heq.trans (mul_one η₀).symm)
  have hexp_ne : (n - 1) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hn) two_ne_zero
  rcases lt_or_gt_of_ne hexp_ne with hneg | hpos
  · have hgt : 1 < (Real.sqrt 2 / 2) ^ ((n - 1) / 2) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hbase_pos sqrt_two_div_two_lt_one hneg
    linarith
  · have hlt : (Real.sqrt 2 / 2) ^ ((n - 1) / 2) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hbase_pos sqrt_two_div_two_lt_one hpos
    linarith

/-- For every $\eta_0 > 0$ and $n \neq 1$, `literalPaperViscosity` and `powerLawViscosity` disagree
at unit Couette shear $\dot{\gamma} = 1$. -/
theorem literalPaperViscosity_ne_powerLawViscosity_couetteShear_one {η₀ n : ℝ} (hη₀ : 0 < η₀)
    (hn : n ≠ 1) (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ n (couetteShear 1) x ≠
      powerLawViscosity η₀ n (couetteShear 1) x := by
  rw [powerLawViscosity_couetteShear_one]
  exact literalPaperViscosity_couetteShear_one_ne hη₀ hn x

/-- Explicit instantiation of the unit-shear viscosity discrepancy at the shear-thinning benchmark
index $n = 3 / 5$. -/
theorem literalPaperViscosity_ne_powerLawViscosity_three_fifths {η₀ : ℝ} (hη₀ : 0 < η₀)
    (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ (3 / 5) (couetteShear 1) x ≠
      powerLawViscosity η₀ (3 / 5) (couetteShear 1) x :=
  literalPaperViscosity_ne_powerLawViscosity_couetteShear_one hη₀ (by norm_num) x

/-- **Half-exponent scaling of the unsquared viscosity expression.** Rescaling a positive Couette
shear rate $\dot{\gamma} > 0$ by $c > 0$ scales `literalPaperViscosity` by $c^{(n - 1)/2}$ rather
than the Ostwald–de Waele factor $c^{n - 1}$. -/
theorem literalPaperViscosity_couetteShear_scale (η₀ n : ℝ) {c γDot : ℝ} (hc : 0 < c)
    (hγ : 0 < γDot) (x : EuclideanSpace ℝ (Fin 2)) :
    literalPaperViscosity η₀ n (couetteShear (c * γDot)) x =
      c ^ ((n - 1) / 2) * literalPaperViscosity η₀ n (couetteShear γDot) x := by
  have hcγ : 0 < c * γDot := mul_pos hc hγ
  have hbase : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * γDot) := by positivity
  rw [literalPaperViscosity_def, literalPaperViscosity_def,
    frobeniusNorm2D_symmGradMatrix_couetteShear, frobeniusNorm2D_symmGradMatrix_couetteShear,
    abs_of_pos hcγ, abs_of_pos hγ]
  have hsplit : (1 / 2 : ℝ) * (Real.sqrt 2 * (c * γDot)) =
      c * ((1 / 2 : ℝ) * (Real.sqrt 2 * γDot)) := by ring
  rw [hsplit, Real.mul_rpow hc.le hbase]
  ring

/-! ### Variable-coefficient divergence operators, Boussinesq PDE system, and Navier–Stokes limit -/

/-- Variable-conductivity scalar gradient-divergence operator
$\mathrm{div}(\kappa \nabla T)(x)$ on $\mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def divWeightedGrad (κ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.PDE.pointwiseDiv (fun y ↦ κ y • gradient T y) x

/-- Defining equation for `divWeightedGrad`. -/
theorem divWeightedGrad_def (κ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    divWeightedGrad κ T x = TauCeti.PDE.pointwiseDiv (fun y ↦ κ y • gradient T y) x := rfl

@[simp, grind =]
theorem divWeightedGrad_apply (κ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    divWeightedGrad κ T x = TauCeti.PDE.pointwiseDiv (fun y ↦ κ y • gradient T y) x := rfl

/-- For a constant conductivity $\kappa_0$ and a scalar field $T$ of class $C^2$ at $x$,
$\mathrm{div}(\kappa_0 \nabla T)(x) = \kappa_0 \Delta T(x)$. -/
theorem divWeightedGrad_const (κ₀ : ℝ) {T : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hT : ContDiffAt ℝ 2 T x) :
    divWeightedGrad (fun _ ↦ κ₀) T x = κ₀ * Δ T x := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hgrad_diff : DifferentiableAt ℝ (gradient T) x :=
    (hT.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_eq : gradient T = ⇑(toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ T := rfl
  have hsmul : fderiv ℝ (fun y ↦ κ₀ • gradient T y) x = κ₀ • fderiv ℝ (gradient T) x :=
    (hgrad_diff.hasFDerivAt.const_smul κ₀).fderiv
  rw [divWeightedGrad_apply, TauCeti.PDE.pointwiseDiv_apply, hsmul,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul]
  congr 1
  rw [hgrad_eq, ContinuousLinearEquiv.comp_fderiv,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E), TauCeti.laplacian_eq_traceL,
    TauCeti.traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪stdOrthonormalBasis ℝ E i,
    (toDual ℝ E).symm (fderiv ℝ (fderiv ℝ T) x (stdOrthonormalBasis ℝ E i))⟫_ℝ = _
  rw [real_inner_comm, toDual_symm_apply]

/-- Variable-viscosity vector gradient-divergence operator
$(\mathrm{div}(\eta \nabla \mathbf{v})(x))_i = \mathrm{div}(\eta \nabla v_i)(x)$ on
$\mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def divWeightedVelGrad (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ divWeightedGrad η (fun y ↦ v y i) x

/-- Defining equation for `divWeightedVelGrad`. -/
theorem divWeightedVelGrad_def (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    divWeightedVelGrad η v x = WithLp.toLp 2 fun i ↦ divWeightedGrad η (fun y ↦ v y i) x := rfl

@[simp, grind =]
theorem divWeightedVelGrad_apply (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    divWeightedVelGrad η v x i = divWeightedGrad η (fun y ↦ v y i) x := rfl

/-- For a constant viscosity $\eta_0$ and a vector field $\mathbf{v}$ of class $C^2$ at $x$,
$\mathrm{div}(\eta_0 \nabla \mathbf{v})(x) = \eta_0 \Delta \mathbf{v}(x)$. -/
theorem divWeightedVelGrad_const (η₀ : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v x) :
    divWeightedVelGrad (fun _ ↦ η₀) v x = η₀ • Δ v x := by
  ext i
  let πi : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hvi : ContDiffAt ℝ 2 (πi ∘ v) x := πi.contDiff.contDiffAt.comp x hv
  have hlap : Δ (πi ∘ v) x = (Δ v x) i := hv.laplacian_CLM_comp_left (l := πi)
  change divWeightedGrad (fun _ ↦ η₀) (πi ∘ v) x = η₀ * (Δ v x) i
  rw [divWeightedGrad_const η₀ hvi, hlap]

/-- Physical material and body-force parameters for two-dimensional non-Newtonian Boussinesq
natural convection with Ostwald–de Waele power-law rheology. -/
@[ext]
structure BoussinesqParams where
  /-- Fluid mass density $\rho$. -/
  rho : ℝ
  /-- Specific heat capacity at constant pressure $c_p$. -/
  cp : ℝ
  /-- Thermal conductivity $\lambda$. -/
  thermalCond : ℝ
  /-- Volumetric thermal expansion coefficient $\beta$. -/
  beta : ℝ
  /-- Ostwald–de Waele consistency (viscosity) constant $\eta_0$. -/
  etaZero : ℝ
  /-- Dimensionless Ostwald–de Waele power-law index $n$. -/
  powerIndex : ℝ
  /-- Reference temperature $T_0$ defining the thermal offset $T_\Delta = T - T_0$. -/
  refTemp : ℝ
  /-- Gravitational acceleration vector $\mathbf{g} \in \mathbb{R}^2$. -/
  gravity : EuclideanSpace ℝ (Fin 2)

attribute [nolint defsWithUnderscore] BoussinesqParams.rho BoussinesqParams.cp
  BoussinesqParams.thermalCond BoussinesqParams.beta BoussinesqParams.etaZero
  BoussinesqParams.powerIndex BoussinesqParams.refTemp BoussinesqParams.gravity

/-- Classical solution predicate for the coupled incompressible non-Newtonian Boussinesq PDE system
on a space-time domain $I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^2$, enforcing
pointwise ambient spatial, temporal, and viscous and thermal flux Fréchet differentiability at
every $(t, x) \in I \times \Omega$ together with pointwise incompressibility, momentum balance with
Ostwald–de Waele viscosity and linear Boussinesq buoyancy, and thermal advection-diffusion. -/
@[expose, nolint defsWithUnderscore]
def IsNonNewtonianBoussinesqSolutionOn (P : BoussinesqParams) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (p t) x ∧ DifferentiableAt ℝ (T t) x) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ v s x) t ∧ DifferentiableAt ℝ (fun s ↦ T s x) t) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    (∀ i : Fin 2,
      DifferentiableAt ℝ
        (fun y ↦ powerLawViscosity P.etaZero P.powerIndex (v t) y • gradient (fun z ↦ v t z i) y)
        x) ∧
    DifferentiableAt ℝ (fun y ↦ P.thermalCond • gradient (T t) y) x) ∧
  ∀ t ∈ I, ∀ x ∈ Ω,
    TauCeti.PDE.pointwiseDiv (v t) x = 0 ∧
    P.rho • (deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (v t) (v t) x) =
      -gradient (p t) x +
        divWeightedVelGrad (powerLawViscosity P.etaZero P.powerIndex (v t)) (v t) x -
        (P.rho * P.beta * (T t x - P.refTemp)) • P.gravity ∧
    P.rho * P.cp * (deriv (fun s ↦ T s x) t + inner ℝ (v t x) (gradient (T t) x)) =
      divWeightedGrad (fun _ ↦ P.thermalCond) (T t) x

/-- Defining equation for `IsNonNewtonianBoussinesqSolutionOn`. -/
theorem isNonNewtonianBoussinesqSolutionOn_def (P : BoussinesqParams) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsNonNewtonianBoussinesqSolutionOn P I Ω v p T ↔
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (p t) x ∧ DifferentiableAt ℝ (T t) x) ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ DifferentiableAt ℝ (fun s ↦ T s x) t) ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        (∀ i : Fin 2,
          DifferentiableAt ℝ
            (fun y ↦
              powerLawViscosity P.etaZero P.powerIndex (v t) y • gradient (fun z ↦ v t z i) y)
            x) ∧
        DifferentiableAt ℝ (fun y ↦ P.thermalCond • gradient (T t) y) x) ∧
      ∀ t ∈ I, ∀ x ∈ Ω,
        TauCeti.PDE.pointwiseDiv (v t) x = 0 ∧
        P.rho • (deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (v t) (v t) x) =
          -gradient (p t) x +
            divWeightedVelGrad (powerLawViscosity P.etaZero P.powerIndex (v t)) (v t) x -
            (P.rho * P.beta * (T t x - P.refTemp)) • P.gravity ∧
        P.rho * P.cp * (deriv (fun s ↦ T s x) t + inner ℝ (v t x) (gradient (T t) x)) =
          divWeightedGrad (fun _ ↦ P.thermalCond) (T t) x := by rfl

@[simp, grind =]
theorem isNonNewtonianBoussinesqSolutionOn_iff {P : BoussinesqParams} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsNonNewtonianBoussinesqSolutionOn P I Ω v p T ↔
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (p t) x ∧ DifferentiableAt ℝ (T t) x) ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ DifferentiableAt ℝ (fun s ↦ T s x) t) ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        (∀ i : Fin 2,
          DifferentiableAt ℝ
            (fun y ↦
              powerLawViscosity P.etaZero P.powerIndex (v t) y • gradient (fun z ↦ v t z i) y)
            x) ∧
        DifferentiableAt ℝ (fun y ↦ P.thermalCond • gradient (T t) y) x) ∧
      ∀ t ∈ I, ∀ x ∈ Ω,
        TauCeti.PDE.pointwiseDiv (v t) x = 0 ∧
        P.rho • (deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (v t) (v t) x) =
          -gradient (p t) x +
            divWeightedVelGrad (powerLawViscosity P.etaZero P.powerIndex (v t)) (v t) x -
            (P.rho * P.beta * (T t x - P.refTemp)) • P.gravity ∧
        P.rho * P.cp * (deriv (fun s ↦ T s x) t + inner ℝ (v t x) (gradient (T t) x)) =
          divWeightedGrad (fun _ ↦ P.thermalCond) (T t) x := Iff.rfl

/-- Every classical solution of the non-Newtonian Boussinesq system has classically divergence-free
spatial velocity field at each time $t \in I$. -/
theorem IsNonNewtonianBoussinesqSolutionOn.isClassicalDivergenceFreeOn
    {P : BoussinesqParams} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNonNewtonianBoussinesqSolutionOn P I Ω v p T) {t : ℝ} (ht : t ∈ I) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (v t) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  exact ⟨fun x hx ↦ (hsol.1 t ht x hx).1.differentiableWithinAt,
    fun x hx ↦ (hsol.2.2.2 t ht x hx).1⟩

/-- **Newtonian isothermal Navier–Stokes reduction.** When $n = 1$, $\beta = 0$, and $\rho \neq 0$
on a time set $I \subseteq \mathbb{R}$ and an open domain $\Omega \subseteq \mathbb{R}^2$, any
solution $(\mathbf{v}, p, T)$ of `IsNonNewtonianBoussinesqSolutionOn` with spatial $C^2$ velocity
satisfies the classical incompressible Navier–Stokes equations
`TauCeti.PDE.IsClassicalNavierStokesOn` with kinematic viscosity $\nu = \eta_0 / \rho$, zero body
force, and kinematic pressure $q = p / \rho$. -/
theorem IsNonNewtonianBoussinesqSolutionOn.isClassicalNavierStokesOn
    {P : BoussinesqParams} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNonNewtonianBoussinesqSolutionOn P I Ω v p T)
    (hn : P.powerIndex = 1) (hbeta : P.beta = 0) (hrho : P.rho ≠ 0)
    (hv2 : ∀ t ∈ I, ContDiffOn ℝ 2 (v t) Ω) (hΩ : IsOpen Ω) :
    TauCeti.PDE.IsClassicalNavierStokesOn (P.etaZero / P.rho) 0 I Ω
      (fun z ↦ v z.1 z.2) (fun z ↦ p z.1 z.2 / P.rho) := by
  rw [TauCeti.PDE.isClassicalNavierStokesOn_iff]
  intro t ht
  have hp_on : DifferentiableOn ℝ (p t) Ω :=
    fun x hx ↦ (hsol.1 t ht x hx).2.1.differentiableWithinAt
  have hp_div : DifferentiableOn ℝ (fun x ↦ p t x / P.rho) Ω := by
    simpa only [div_eq_inv_mul] using hp_on.const_mul P.rho⁻¹
  refine ⟨hv2 t ht, hsol.isClassicalDivergenceFreeOn ht, hp_div, fun x hx ↦ ?_⟩
  refine ⟨(hsol.2.1 t ht x hx).1, ?_⟩
  have hmom := (hsol.2.2.2 t ht x hx).2.1
  have hvisc_fn : powerLawViscosity P.etaZero P.powerIndex (v t) = fun _ ↦ P.etaZero := by
    ext y
    rw [hn, powerLawViscosity_one]
  have hv_c2 : ContDiffAt ℝ 2 (v t) x := (hv2 t ht).contDiffAt (hΩ.mem_nhds hx)
  rw [hvisc_fn, divWeightedVelGrad_const P.etaZero hv_c2, hbeta, mul_zero, zero_mul, zero_smul,
    sub_zero] at hmom
  have hgrad_q : gradient (fun y ↦ p t y / P.rho) x = P.rho⁻¹ • gradient (p t) x := by
    have hfun : (fun y ↦ p t y / P.rho) = (P.rho⁻¹ : ℝ) • p t := by
      ext y
      simp [div_eq_inv_mul]
    rw [hfun, TauCeti.gradient_const_smul, RCLike.conj_to_real]
  have hscaled : deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (v t) (v t) x =
      P.rho⁻¹ • (-gradient (p t) x + P.etaZero • Δ (v t) x) := by
    calc deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (v t) (v t) x
        = P.rho⁻¹ • (P.rho • (deriv (fun s ↦ v s x) t +
            TauCeti.PDE.directionalConvection (v t) (v t) x)) := by
          rw [inv_smul_smul₀ hrho]
      _ = P.rho⁻¹ • (-gradient (p t) x + P.etaZero • Δ (v t) x) := by rw [hmom]
  change deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (v t) (v t) x -
      (P.etaZero / P.rho) • Δ (v t) x + gradient (fun y ↦ p t y / P.rho) x = 0
  rw [hscaled, hgrad_q, smul_add, smul_neg, smul_smul, div_eq_inv_mul]
  abel

/-! ### Smooth stratified Couette–Boussinesq solutions and intended-domain witnesses -/

/-- Vertically stratified affine temperature profile $T(x_0, x_1) = T_0 + \alpha x_1$ on
$\mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def stratifiedTemp (T₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  T₀ + α * x 1

/-- Defining equation for `stratifiedTemp`. -/
theorem stratifiedTemp_def (T₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stratifiedTemp T₀ α x = T₀ + α * x 1 := rfl

@[simp, grind =]
theorem stratifiedTemp_apply (T₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stratifiedTemp T₀ α x = T₀ + α * x 1 := rfl

/-- Hydrostatic Boussinesq buoyancy pressure profile
$p(x_0, x_1) = \rho g_0 \beta \left((T_0 - T_{\mathrm{ref}}) x_1 + \frac{\alpha}{2} x_1^2\right)$
balancing vertical thermal stratification under gravity $\mathbf{g} = (0, -g_0)$. -/
@[expose, nolint defsWithUnderscore]
def stratifiedPressure (P : BoussinesqParams) (g₀ T₀ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  P.rho * g₀ * P.beta * ((T₀ - P.refTemp) * x 1 + (α / 2) * x 1 ^ 2)

/-- Defining equation for `stratifiedPressure`. -/
theorem stratifiedPressure_def (P : BoussinesqParams) (g₀ T₀ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    stratifiedPressure P g₀ T₀ α x =
      P.rho * g₀ * P.beta * ((T₀ - P.refTemp) * x 1 + (α / 2) * x 1 ^ 2) := rfl

@[simp, grind =]
theorem stratifiedPressure_apply (P : BoussinesqParams) (g₀ T₀ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    stratifiedPressure P g₀ T₀ α x =
      P.rho * g₀ * P.beta * ((T₀ - P.refTemp) * x 1 + (α / 2) * x 1 ^ 2) := rfl

private lemma hasGradientAt_coord (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) (EuclideanSpace.single j 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_single_left]

private lemma hasGradientAt_stratifiedTemp (T₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (stratifiedTemp T₀ α) (α • EuclideanSpace.single 1 1) x := by
  have h1d : HasDerivAt (fun s : ℝ ↦ T₀ + α * s) α (x 1) := by
    simpa only [mul_one] using ((hasDerivAt_id' (x 1)).const_mul α).const_add T₀
  exact HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
    h1d (hasGradientAt_coord 1 x)

private lemma gradient_stratifiedTemp (T₀ α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (stratifiedTemp T₀ α) x = α • EuclideanSpace.single 1 1 :=
  (hasGradientAt_stratifiedTemp T₀ α x).gradient

private lemma hasGradientAt_stratifiedPressure (P : BoussinesqParams) (g₀ T₀ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (stratifiedPressure P g₀ T₀ α)
      ((P.rho * g₀ * P.beta * (stratifiedTemp T₀ α x - P.refTemp)) •
        EuclideanSpace.single 1 1) x := by
  let φ : ℝ → ℝ := fun s ↦ P.rho * g₀ * P.beta * ((T₀ - P.refTemp) * s + (α / 2) * s ^ 2)
  have hφ : HasDerivAt φ (P.rho * g₀ * P.beta * (stratifiedTemp T₀ α x - P.refTemp)) (x 1) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (T₀ - P.refTemp) * s) (T₀ - P.refTemp) (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul (T₀ - P.refTemp)
    have hquad : HasDerivAt (fun s : ℝ ↦ (α / 2) * s ^ 2) (α * x 1) (x 1) := by
      convert ((hasDerivAt_pow 2 (x 1)).const_mul (α / 2)) using 1
      ring
    convert (hlin.add hquad).const_mul (P.rho * g₀ * P.beta) using 1
    simp only [stratifiedTemp_apply]
    ring
  exact HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
    hφ (hasGradientAt_coord 1 x)

private lemma gradient_stratifiedPressure (P : BoussinesqParams) (g₀ T₀ α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (stratifiedPressure P g₀ T₀ α) x =
      (P.rho * g₀ * P.beta * (stratifiedTemp T₀ α x - P.refTemp)) •
        EuclideanSpace.single 1 1 :=
  (hasGradientAt_stratifiedPressure P g₀ T₀ α x).gradient

/-- **Exact smooth stratified Couette–Boussinesq solution.** Under vertical gravity
$\mathbf{g} = (0, -g_0)$, stationary planar Couette shear $\mathbf{v}(t, x) = (\dot{\gamma} x_1, 0)$
coupled with vertically stratified temperature $T(t, x) = T_0 + \alpha x_1$ and hydrostatic
buoyancy pressure $p(t, x)$ solves `IsNonNewtonianBoussinesqSolutionOn` on $I \times \Omega$ for
every power-law index $n \in \mathbb{R}$ and all material parameters. -/
theorem isNonNewtonianBoussinesqSolutionOn_couetteShear (P : BoussinesqParams)
    {g₀ : ℝ} (hgrav : P.gravity = WithLp.toLp 2 ![0, -g₀]) (T₀ α γDot : ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsNonNewtonianBoussinesqSolutionOn P I Ω
      (fun _ ↦ couetteShear γDot)
      (fun _ ↦ stratifiedPressure P g₀ T₀ α)
      (fun _ ↦ stratifiedTemp T₀ α) := by
  have hv_diff : Differentiable ℝ (couetteShear γDot) :=
    (contDiff_couetteShear (n := 1) γDot).differentiable one_ne_zero
  have hT_diff : Differentiable ℝ (stratifiedTemp T₀ α) := fun x ↦
    (hasGradientAt_stratifiedTemp T₀ α x).hasFDerivAt.differentiableAt
  have hp_diff : Differentiable ℝ (stratifiedPressure P g₀ T₀ α) := fun x ↦
    (hasGradientAt_stratifiedPressure P g₀ T₀ α x).hasFDerivAt.differentiableAt
  let ηc : ℝ := P.etaZero * ((1 / 2 : ℝ) * (Real.sqrt 2 * |γDot|) ^ 2) ^ ((P.powerIndex - 1) / 2)
  have hη_const : powerLawViscosity P.etaZero P.powerIndex (couetteShear γDot) = fun _ ↦ ηc := by
    ext y
    simp [powerLawViscosity_def, ηc]
  have hgradT_const : gradient (stratifiedTemp T₀ α) = fun _ ↦ α • EuclideanSpace.single 1 1 :=
    funext (gradient_stratifiedTemp T₀ α)
  rw [isNonNewtonianBoussinesqSolutionOn_iff]
  refine ⟨fun _ _ x _ ↦ ⟨hv_diff x, hp_diff x, hT_diff x⟩,
    fun _ _ _ _ ↦ ⟨differentiableAt_const _, differentiableAt_const _⟩,
    fun _ _ x _ ↦ ⟨fun i ↦ ?_, ?_⟩, fun t _ x _ ↦ ?_⟩
  · let πi : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hvi : ContDiffAt ℝ 2 (πi ∘ couetteShear γDot) x :=
      πi.contDiff.contDiffAt.comp x (contDiff_couetteShear (n := 2) γDot).contDiffAt
    have hgi : DifferentiableAt ℝ (gradient (fun z ↦ couetteShear γDot z i)) x :=
      (hvi.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [hη_const]
    exact (hgi.hasFDerivAt.const_smul ηc).differentiableAt
  · rw [hgradT_const]
    exact differentiableAt_const _
  · refine ⟨(isClassicalDivergenceFreeOn_couetteShear γDot).pointwiseDiv_eq_zero (mem_univ x),
      ?_, ?_⟩
    · -- Momentum balance
      have hlap_v : Δ (couetteShear γDot) x = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        have hf1 : fderiv ℝ (couetteShear γDot) = fun _ ↦ couetteShearCLM γDot :=
          funext (fderiv_couetteShear γDot)
        rw [hf1, fderiv_fun_const, Pi.zero_apply, map_zero]
      rw [deriv_const, directionalConvection_couetteShear_self, add_zero, smul_zero, hη_const,
        divWeightedVelGrad_const ηc (contDiff_couetteShear (n := 2) γDot).contDiffAt, hlap_v,
        smul_zero, add_zero, gradient_stratifiedPressure, hgrav]
      ext i
      fin_cases i <;> simp
      ring
    · -- Thermal advection-diffusion
      have horth : ⟪couetteShear γDot x, α • (EuclideanSpace.single 1 1 :
          EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp
      rw [deriv_const, gradient_stratifiedTemp, horth, add_zero, mul_zero, divWeightedGrad_apply,
        hgradT_const, TauCeti.PDE.pointwiseDiv_const]

/-- Time-dependent oscillatory planar Couette velocity field
$\mathbf{v}(t, x_0, x_1) = (a_0 + a_1 \cos(\omega t) + \dot{\gamma} x_1, 0)$ combining a steady
shear profile with a spatially uniform harmonic oscillation at angular frequency $\omega$. -/
@[expose, nolint defsWithUnderscore]
def oscillatoryCouetteShear (a₀ a₁ omega γDot t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a₀ + a₁ * Real.cos (omega * t) + γDot * x 1, 0]

/-- Defining equation for `oscillatoryCouetteShear`. -/
theorem oscillatoryCouetteShear_def (a₀ a₁ omega γDot t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatoryCouetteShear a₀ a₁ omega γDot t x =
      WithLp.toLp 2 ![a₀ + a₁ * Real.cos (omega * t) + γDot * x 1, 0] := rfl

@[simp, grind =]
theorem oscillatoryCouetteShear_apply_zero (a₀ a₁ omega γDot t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatoryCouetteShear a₀ a₁ omega γDot t x 0 =
      a₀ + a₁ * Real.cos (omega * t) + γDot * x 1 := rfl

@[simp, grind =]
theorem oscillatoryCouetteShear_apply_one (a₀ a₁ omega γDot t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatoryCouetteShear a₀ a₁ omega γDot t x 1 = 0 := rfl

/-- Time-dependent hydrostatic plus oscillatory longitudinal pressure gradient field balancing
`oscillatoryCouetteShear` under vertical gravity $\mathbf{g} = (0, -g_0)$. -/
@[expose, nolint defsWithUnderscore]
def oscillatoryStratifiedPressure (P : BoussinesqParams) (g₀ T₀ α a₁ omega t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stratifiedPressure P g₀ T₀ α x + P.rho * a₁ * omega * Real.sin (omega * t) * x 0

/-- Defining equation for `oscillatoryStratifiedPressure`. -/
theorem oscillatoryStratifiedPressure_def (P : BoussinesqParams) (g₀ T₀ α a₁ omega t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatoryStratifiedPressure P g₀ T₀ α a₁ omega t x =
      stratifiedPressure P g₀ T₀ α x + P.rho * a₁ * omega * Real.sin (omega * t) * x 0 := rfl

@[simp, grind =]
theorem oscillatoryStratifiedPressure_apply (P : BoussinesqParams) (g₀ T₀ α a₁ omega t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatoryStratifiedPressure P g₀ T₀ α a₁ omega t x =
      stratifiedPressure P g₀ T₀ α x + P.rho * a₁ * omega * Real.sin (omega * t) * x 0 := rfl

private lemma oscillatoryCouetteShear_eq_add_const (a₀ a₁ omega γDot t : ℝ) :
    oscillatoryCouetteShear a₀ a₁ omega γDot t =
      fun x ↦ couetteShear γDot x +
        (a₀ + a₁ * Real.cos (omega * t)) • EuclideanSpace.single (0 : Fin 2) 1 := by
  ext x i
  fin_cases i <;> simp [add_comm, add_assoc]

private lemma fderiv_oscillatoryCouetteShear (a₀ a₁ omega γDot t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (oscillatoryCouetteShear a₀ a₁ omega γDot t) x = couetteShearCLM γDot := by
  rw [oscillatoryCouetteShear_eq_add_const, fderiv_add_const, fderiv_couetteShear]

private lemma contDiff_oscillatoryCouetteShear {n : WithTop ℕ∞} (a₀ a₁ omega γDot t : ℝ) :
    ContDiff ℝ n (oscillatoryCouetteShear a₀ a₁ omega γDot t) := by
  rw [oscillatoryCouetteShear_eq_add_const]
  exact (contDiff_couetteShear γDot).add contDiff_const

private lemma velocityGradMatrix_oscillatoryCouetteShear (a₀ a₁ omega γDot t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGradMatrix (oscillatoryCouetteShear a₀ a₁ omega γDot t) x =
      velocityGradMatrix (couetteShear γDot) x := by
  ext i j
  simp [velocityGradMatrix_apply, fderiv_oscillatoryCouetteShear, fderiv_couetteShear]

/-- The scalar shear rate of `oscillatoryCouetteShear` equals `|γDot|` identically in space
and time. -/
@[simp, grind =]
theorem shearRate_oscillatoryCouetteShear (a₀ a₁ omega γDot t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearRate (oscillatoryCouetteShear a₀ a₁ omega γDot t) x = |γDot| := by
  have hsymm : symmGradMatrix (oscillatoryCouetteShear a₀ a₁ omega γDot t) x =
      symmGradMatrix (couetteShear γDot) x := by
    simp [symmGradMatrix_def, velocityGradMatrix_oscillatoryCouetteShear]
  rw [shearRate_def, hsymm, ← shearRate_def, shearRate_couetteShear]

/-- The Ostwald–de Waele power-law viscosity of `oscillatoryCouetteShear` equals that of
`couetteShear γDot` identically in space and time. -/
@[simp, grind =]
theorem powerLawViscosity_oscillatoryCouetteShear (η₀ n a₀ a₁ omega γDot t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    powerLawViscosity η₀ n (oscillatoryCouetteShear a₀ a₁ omega γDot t) x =
      powerLawViscosity η₀ n (couetteShear γDot) x := by
  rw [powerLawViscosity_eq_shearRate_rpow, powerLawViscosity_eq_shearRate_rpow,
    shearRate_oscillatoryCouetteShear, shearRate_couetteShear]

private lemma hasDerivAt_oscillatoryCouetteShear_time (a₀ a₁ omega γDot t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ oscillatoryCouetteShear a₀ a₁ omega γDot s x)
      ((-a₁ * omega * Real.sin (omega * t)) • EuclideanSpace.single (0 : Fin 2) 1) t := by
  have hfun : (fun s ↦ oscillatoryCouetteShear a₀ a₁ omega γDot s x) =
      fun s ↦ (a₀ + a₁ * Real.cos (omega * s)) • EuclideanSpace.single (0 : Fin 2) 1 +
        couetteShear γDot x := by
    ext s i
    fin_cases i <;> simp [add_comm, add_assoc]
  rw [hfun]
  have hcos : HasDerivAt (fun s ↦ a₀ + a₁ * Real.cos (omega * s))
      (-a₁ * omega * Real.sin (omega * t)) t := by
    have hmul : HasDerivAt (fun s ↦ omega * s) omega t := by
      simpa using (hasDerivAt_id t).const_mul omega
    have h1 := ((Real.hasDerivAt_cos (omega * t)).comp t hmul).const_mul a₁
    exact (h1.const_add a₀).congr_deriv (by ring)
  exact (hcos.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (couetteShear γDot x)

private lemma hasGradientAt_oscillatoryStratifiedPressure (P : BoussinesqParams)
    (g₀ T₀ α a₁ omega t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (oscillatoryStratifiedPressure P g₀ T₀ α a₁ omega t)
      ((P.rho * g₀ * P.beta * (stratifiedTemp T₀ α x - P.refTemp)) •
          EuclideanSpace.single 1 1 +
        (P.rho * a₁ * omega * Real.sin (omega * t)) • EuclideanSpace.single 0 1) x := by
  have h1d : HasDerivAt (fun s : ℝ ↦ P.rho * a₁ * omega * Real.sin (omega * t) * s)
      (P.rho * a₁ * omega * Real.sin (omega * t)) (x 0) := by
    simpa only [mul_one] using
      (hasDerivAt_id' (x 0)).const_mul (P.rho * a₁ * omega * Real.sin (omega * t))
  have hlin := HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
    h1d (hasGradientAt_coord 0 x)
  rw [hasGradientAt_iff_hasFDerivAt] at hlin ⊢
  rw [map_add]
  exact (hasGradientAt_stratifiedPressure P g₀ T₀ α x).hasFDerivAt.add hlin

/-- **Exact smooth oscillatory Couette–Boussinesq solution.** Under vertical gravity
$\mathbf{g} = (0, -g_0)$, the time-periodic velocity
$\mathbf{v}(t, x) = (a_0 + a_1 \cos(\omega t) + \dot{\gamma} x_1, 0)$ coupled with
`oscillatoryStratifiedPressure` and vertically stratified temperature $T(t, x) = T_0 + \alpha x_1$
solves `IsNonNewtonianBoussinesqSolutionOn` on $I \times \Omega$ for every power-law index
$n \in \mathbb{R}$ and all material parameters. -/
theorem isNonNewtonianBoussinesqSolutionOn_oscillatoryCouetteShear (P : BoussinesqParams)
    {g₀ : ℝ} (hgrav : P.gravity = WithLp.toLp 2 ![0, -g₀]) (T₀ α a₀ a₁ omega γDot : ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsNonNewtonianBoussinesqSolutionOn P I Ω
      (oscillatoryCouetteShear a₀ a₁ omega γDot)
      (oscillatoryStratifiedPressure P g₀ T₀ α a₁ omega)
      (fun _ ↦ stratifiedTemp T₀ α) := by
  have hT_diff : Differentiable ℝ (stratifiedTemp T₀ α) := fun x ↦
    (hasGradientAt_stratifiedTemp T₀ α x).hasFDerivAt.differentiableAt
  let ηc : ℝ := P.etaZero * ((1 / 2 : ℝ) * (Real.sqrt 2 * |γDot|) ^ 2) ^ ((P.powerIndex - 1) / 2)
  have hη_const : ∀ t,
      powerLawViscosity P.etaZero P.powerIndex (oscillatoryCouetteShear a₀ a₁ omega γDot t) =
        fun _ ↦ ηc := fun t ↦ by
    ext y
    rw [powerLawViscosity_oscillatoryCouetteShear]
    simp [powerLawViscosity_def, ηc]
  have hgradT_const : gradient (stratifiedTemp T₀ α) = fun _ ↦ α • EuclideanSpace.single 1 1 :=
    funext (gradient_stratifiedTemp T₀ α)
  rw [isNonNewtonianBoussinesqSolutionOn_iff]
  refine ⟨fun t _ x _ ↦
    ⟨(contDiff_oscillatoryCouetteShear (n := 1) a₀ a₁ omega γDot t).differentiable
      one_ne_zero x,
    (hasGradientAt_oscillatoryStratifiedPressure P g₀ T₀ α a₁ omega t x).hasFDerivAt
      |>.differentiableAt,
    hT_diff x⟩,
    fun t _ x _ ↦ ⟨(hasDerivAt_oscillatoryCouetteShear_time a₀ a₁ omega γDot t x).differentiableAt,
      differentiableAt_const _⟩,
    fun t _ x _ ↦ ⟨fun i ↦ ?_, ?_⟩, fun t _ x _ ↦ ?_⟩
  · let πi : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hvi : ContDiffAt ℝ 2 (πi ∘ oscillatoryCouetteShear a₀ a₁ omega γDot t) x :=
      πi.contDiff.contDiffAt.comp x
        (contDiff_oscillatoryCouetteShear (n := 2) a₀ a₁ omega γDot t).contDiffAt
    have hgi : DifferentiableAt ℝ
        (gradient (fun z ↦ oscillatoryCouetteShear a₀ a₁ omega γDot t z i)) x :=
      (hvi.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [hη_const t]
    exact (hgi.hasFDerivAt.const_smul ηc).differentiableAt
  · rw [hgradT_const]
    exact differentiableAt_const _
  · refine ⟨?_, ?_, ?_⟩
    · rw [← trace_velocityGradMatrix, velocityGradMatrix_oscillatoryCouetteShear,
        velocityGradMatrix_couetteShear]
      simp [Matrix.trace, Fin.sum_univ_two]
    · -- Momentum balance
      have hconv : TauCeti.PDE.directionalConvection
          (oscillatoryCouetteShear a₀ a₁ omega γDot t)
          (oscillatoryCouetteShear a₀ a₁ omega γDot t) x = 0 := by
        rw [TauCeti.PDE.directionalConvection_apply, fderiv_oscillatoryCouetteShear]
        ext i
        fin_cases i <;> simp [couetteShearCLM]
      have hlap_v : Δ (oscillatoryCouetteShear a₀ a₁ omega γDot t) x = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        have hf1 : fderiv ℝ (oscillatoryCouetteShear a₀ a₁ omega γDot t) =
            fun _ ↦ couetteShearCLM γDot :=
          funext (fderiv_oscillatoryCouetteShear a₀ a₁ omega γDot t)
        rw [hf1, fderiv_fun_const, Pi.zero_apply, map_zero]
      rw [(hasDerivAt_oscillatoryCouetteShear_time a₀ a₁ omega γDot t x).deriv, hconv, add_zero,
        hη_const t,
        divWeightedVelGrad_const ηc
          (contDiff_oscillatoryCouetteShear (n := 2) a₀ a₁ omega γDot t).contDiffAt,
        hlap_v, smul_zero, add_zero,
        (hasGradientAt_oscillatoryStratifiedPressure P g₀ T₀ α a₁ omega t x).gradient, hgrav]
      ext i
      fin_cases i <;> simp <;> ring
    · -- Thermal advection-diffusion
      have horth : ⟪oscillatoryCouetteShear a₀ a₁ omega γDot t x,
          α • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp
      rw [deriv_const, gradient_stratifiedTemp, horth, add_zero, mul_zero, divWeightedGrad_apply,
        hgradT_const, TauCeti.PDE.pointwiseDiv_const]

/-- **Parameterized positive-parameter Couette–Boussinesq witness.** For all strictly positive
physical material constants ($\rho, c_p, \lambda, \beta, \eta_0, g_0, \dot{\gamma} > 0$), nonzero
vertical temperature gradient $\alpha \neq 0$, and arbitrary power-law index $n \in \mathbb{R}$,
the stratified Couette–Boussinesq fields form an exact solution on $\mathbb{R} \times \Omega$ with
strictly positive shear rate $\dot{\gamma}$, strictly positive effective viscosity, positive
thermal diffusivity, nonzero gravity, and nonzero temperature gradient. -/
theorem stratified_couette_boussinesq_of_pos_params (P : BoussinesqParams)
    (hrho : 0 < P.rho) (hcp : 0 < P.cp) (htherm : 0 < P.thermalCond) (hbeta : 0 < P.beta)
    (heta : 0 < P.etaZero) {g₀ : ℝ} (hg₀ : 0 < g₀)
    (hgrav : P.gravity = WithLp.toLp 2 ![0, -g₀])
    (T₀ : ℝ) {α : ℝ} (hα : α ≠ 0) {γDot : ℝ} (hγ : 0 < γDot)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsNonNewtonianBoussinesqSolutionOn P Set.univ Ω
        (fun _ ↦ couetteShear γDot)
        (fun _ ↦ stratifiedPressure P g₀ T₀ α)
        (fun _ ↦ stratifiedTemp T₀ α) ∧
      0 < P.thermalCond / (P.rho * P.cp) ∧
      0 < P.rho * g₀ * P.beta ∧
      P.gravity ≠ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        shearRate (couetteShear γDot) x = γDot ∧
        0 < shearRate (couetteShear γDot) x ∧
        0 < powerLawViscosity P.etaZero P.powerIndex (couetteShear γDot) x ∧
        gradient (stratifiedTemp T₀ α) x ≠ 0 := by
  refine ⟨isNonNewtonianBoussinesqSolutionOn_couetteShear P hgrav T₀ α γDot Set.univ Ω,
    div_pos htherm (mul_pos hrho hcp), mul_pos (mul_pos hrho hg₀) hbeta, ?_, fun x ↦ ?_⟩
  · rw [hgrav]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    change -g₀ = 0 at h1
    exact hg₀.ne' (neg_eq_zero.mp h1)
  · have hsr : shearRate (couetteShear γDot) x = γDot := shearRate_couetteShear_of_pos hγ x
    have hsr_pos : 0 < shearRate (couetteShear γDot) x := hsr.symm ▸ hγ
    refine ⟨hsr, hsr_pos, powerLawViscosity_pos heta P.powerIndex hsr_pos, ?_⟩
    rw [gradient_stratifiedTemp]
    intro hg
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    exact hα (by simpa using hc1)

/-- **Shear-thinning intended-domain non-vacuity witness ($n = 3 / 5$).** On any spatial domain
$\Omega \subseteq \mathbb{R}^2$, there exist strictly positive physical Boussinesq parameters with
shear-thinning power-law index $n = 3 / 5$ and smooth fields $(\mathbf{v}, p, T)$ solving
`IsNonNewtonianBoussinesqSolutionOn` on $\mathbb{R} \times \Omega$ with strictly positive shear
rate and genuinely non-Newtonian viscosity $\eta(\mathbf{v})(x) \neq \eta_0$. -/
theorem exists_shearThinning_boussinesq_solution (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    ∃ (P : BoussinesqParams)
      (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      P.powerIndex = 3 / 5 ∧
      0 < P.rho ∧ 0 < P.cp ∧ 0 < P.thermalCond ∧ 0 < P.beta ∧ 0 < P.etaZero ∧
      P.gravity ≠ 0 ∧
      IsNonNewtonianBoussinesqSolutionOn P Set.univ Ω v p T ∧
      ∀ t x, 0 < shearRate (v t) x ∧
        powerLawViscosity P.etaZero P.powerIndex (v t) x ≠ P.etaZero := by
  let P : BoussinesqParams := ⟨1, 1, 1, 1, 1, 3 / 5, 0, WithLp.toLp 2 ![0, -1]⟩
  have hmain := stratified_couette_boussinesq_of_pos_params P
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one rfl
    0 one_ne_zero zero_lt_two Ω
  refine ⟨P, fun _ ↦ couetteShear 2, fun _ ↦ stratifiedPressure P 1 0 1,
    fun _ ↦ stratifiedTemp 0 1, rfl, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, hmain.2.2.2.1, hmain.1, fun _ x ↦ ⟨(hmain.2.2.2.2 x).2.1, ?_⟩⟩
  change powerLawViscosity 1 (3 / 5) (couetteShear 2) x ≠ 1
  rw [powerLawViscosity_couetteShear 1 (3 / 5) zero_lt_two x, one_mul]
  have hlt : (2 : ℝ) ^ ((3 / 5 : ℝ) - 1) < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  rw [Real.rpow_zero] at hlt
  exact hlt.ne

/-- **Newtonian intended-domain non-vacuity witness ($n = 1$).** On any spatial domain
$\Omega \subseteq \mathbb{R}^2$, there exist strictly positive physical Boussinesq parameters with
Newtonian index $n = 1$ and smooth fields $(\mathbf{v}, p, T)$ solving
`IsNonNewtonianBoussinesqSolutionOn` on $\mathbb{R} \times \Omega$ with strictly positive shear
rate and constant viscosity $\eta(\mathbf{v})(x) = \eta_0$. -/
theorem exists_newtonian_boussinesq_solution (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    ∃ (P : BoussinesqParams)
      (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      P.powerIndex = 1 ∧
      0 < P.rho ∧ 0 < P.cp ∧ 0 < P.thermalCond ∧ 0 < P.beta ∧ 0 < P.etaZero ∧
      P.gravity ≠ 0 ∧
      IsNonNewtonianBoussinesqSolutionOn P Set.univ Ω v p T ∧
      ∀ t x, 0 < shearRate (v t) x ∧
        powerLawViscosity P.etaZero P.powerIndex (v t) x = P.etaZero := by
  let P : BoussinesqParams := ⟨1, 1, 1, 1, 1, 1, 0, WithLp.toLp 2 ![0, -1]⟩
  have hmain := stratified_couette_boussinesq_of_pos_params P
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one rfl
    0 one_ne_zero zero_lt_two Ω
  exact ⟨P, fun _ ↦ couetteShear 2, fun _ ↦ stratifiedPressure P 1 0 1,
    fun _ ↦ stratifiedTemp 0 1, rfl, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, hmain.2.2.2.1, hmain.1,
    fun _ x ↦ ⟨(hmain.2.2.2.2 x).2.1, powerLawViscosity_one P.etaZero (couetteShear 2) x⟩⟩

/-! ### Differentially heated square cavity, Rayleigh number, and boundary Nusselt number -/

/-- Boundary conditions on the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ for the differentially
heated cavity: no-slip zero velocity on all four walls, isothermal left wall $T(0, y) =
T_{\mathrm{cold}}$ and right wall $T(1, y) = T_{\mathrm{hot}}$, and adiabatic horizontal walls
$\partial_y T(x, 0) = \partial_y T(x, 1) = 0$. -/
@[nolint defsWithUnderscore]
def IsDifferentiallyHeatedCavityBC (tCold tHot : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) 1,
    v (WithLp.toLp 2 ![0, s]) = 0 ∧
    v (WithLp.toLp 2 ![1, s]) = 0 ∧
    v (WithLp.toLp 2 ![s, 0]) = 0 ∧
    v (WithLp.toLp 2 ![s, 1]) = 0) ∧
  (∀ y ∈ Set.Icc (0 : ℝ) 1,
    T (WithLp.toLp 2 ![0, y]) = tCold ∧
    T (WithLp.toLp 2 ![1, y]) = tHot) ∧
  ∀ x ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableAt ℝ T (WithLp.toLp 2 ![x, 0]) ∧
    DifferentiableAt ℝ T (WithLp.toLp 2 ![x, 1]) ∧
    fderiv ℝ T (WithLp.toLp 2 ![x, 0]) (EuclideanSpace.single 1 1) = 0 ∧
    fderiv ℝ T (WithLp.toLp 2 ![x, 1]) (EuclideanSpace.single 1 1) = 0

/-- Defining equation for `IsDifferentiallyHeatedCavityBC`. -/
theorem isDifferentiallyHeatedCavityBC_def (tCold tHot : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsDifferentiallyHeatedCavityBC tCold tHot v T ↔
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        v (WithLp.toLp 2 ![0, s]) = 0 ∧
        v (WithLp.toLp 2 ![1, s]) = 0 ∧
        v (WithLp.toLp 2 ![s, 0]) = 0 ∧
        v (WithLp.toLp 2 ![s, 1]) = 0) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        T (WithLp.toLp 2 ![0, y]) = tCold ∧
        T (WithLp.toLp 2 ![1, y]) = tHot) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ T (WithLp.toLp 2 ![x, 0]) ∧
        DifferentiableAt ℝ T (WithLp.toLp 2 ![x, 1]) ∧
        fderiv ℝ T (WithLp.toLp 2 ![x, 0]) (EuclideanSpace.single 1 1) = 0 ∧
        fderiv ℝ T (WithLp.toLp 2 ![x, 1]) (EuclideanSpace.single 1 1) = 0 := Iff.rfl

@[simp, grind =]
theorem isDifferentiallyHeatedCavityBC_iff {tCold tHot : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {T : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDifferentiallyHeatedCavityBC tCold tHot v T ↔
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        v (WithLp.toLp 2 ![0, s]) = 0 ∧
        v (WithLp.toLp 2 ![1, s]) = 0 ∧
        v (WithLp.toLp 2 ![s, 0]) = 0 ∧
        v (WithLp.toLp 2 ![s, 1]) = 0) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        T (WithLp.toLp 2 ![0, y]) = tCold ∧
        T (WithLp.toLp 2 ![1, y]) = tHot) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ T (WithLp.toLp 2 ![x, 0]) ∧
        DifferentiableAt ℝ T (WithLp.toLp 2 ![x, 1]) ∧
        fderiv ℝ T (WithLp.toLp 2 ![x, 0]) (EuclideanSpace.single 1 1) = 0 ∧
        fderiv ℝ T (WithLp.toLp 2 ![x, 1]) (EuclideanSpace.single 1 1) = 0 := Iff.rfl

/-- Dimensionless Ostwald–de Waele Rayleigh number
$\mathrm{Ra} = \frac{\rho \|\mathbf{g}\| \beta \Delta T L^{2n + 1}}{\eta_0
(\lambda / (\rho c_p))^n}$ for natural convection with characteristic temperature differential
$\Delta T$ and length $L$. -/
@[expose, nolint defsWithUnderscore]
def rayleighNumber (P : BoussinesqParams) (tempDiff charLength : ℝ) : ℝ :=
  P.rho * ‖P.gravity‖ * P.beta * tempDiff * charLength ^ (2 * P.powerIndex + 1) /
    (P.etaZero * (P.thermalCond / (P.rho * P.cp)) ^ P.powerIndex)

/-- Defining equation for `rayleighNumber`. -/
theorem rayleighNumber_def (P : BoussinesqParams) (tempDiff charLength : ℝ) :
    rayleighNumber P tempDiff charLength =
      P.rho * ‖P.gravity‖ * P.beta * tempDiff * charLength ^ (2 * P.powerIndex + 1) /
        (P.etaZero * (P.thermalCond / (P.rho * P.cp)) ^ P.powerIndex) := rfl

@[simp, grind =]
theorem rayleighNumber_zero_tempDiff (P : BoussinesqParams) (charLength : ℝ) :
    rayleighNumber P 0 charLength = 0 := by
  rw [rayleighNumber_def P 0 charLength]; simp

/-- **Newtonian reduction of the Rayleigh number ($n = 1$).** For $n = 1$ with $\rho \neq 0$,
$c_p \neq 0$, $\eta_0 \neq 0$, and $\lambda \neq 0$, `rayleighNumber` reduces to the classical
Boussinesq Rayleigh number $\frac{\rho^2 c_p \|\mathbf{g}\| \beta \Delta T L^3}{\eta_0 \lambda}$. -/
theorem rayleighNumber_powerIndex_one {P : BoussinesqParams} (hn : P.powerIndex = 1)
    (hrho : P.rho ≠ 0) (hcp : P.cp ≠ 0) (heta : P.etaZero ≠ 0) (htherm : P.thermalCond ≠ 0)
    (tempDiff charLength : ℝ) :
    rayleighNumber P tempDiff charLength =
      P.rho ^ 2 * P.cp * ‖P.gravity‖ * P.beta * tempDiff * charLength ^ 3 /
        (P.etaZero * P.thermalCond) := by
  rw [rayleighNumber_def, hn]
  have hpowL : charLength ^ ((2 : ℝ) * 1 + 1) = charLength ^ 3 := by norm_num
  rw [hpowL, Real.rpow_one]
  have hrc : P.rho * P.cp ≠ 0 := mul_ne_zero hrho hcp
  have hden₁ : P.etaZero * (P.thermalCond / (P.rho * P.cp)) ≠ 0 :=
    mul_ne_zero heta (div_ne_zero htherm hrc)
  have hden₂ : P.etaZero * P.thermalCond ≠ 0 := mul_ne_zero heta htherm
  rw [div_eq_div_iff hden₁ hden₂]
  calc P.rho * ‖P.gravity‖ * P.beta * tempDiff * charLength ^ 3 *
          (P.etaZero * P.thermalCond)
      = P.rho * ‖P.gravity‖ * P.beta * tempDiff * charLength ^ 3 * P.etaZero *
          ((P.rho * P.cp) * (P.thermalCond / (P.rho * P.cp))) := by
        rw [mul_div_cancel₀ P.thermalCond hrc]
        ring
    _ = P.rho ^ 2 * P.cp * ‖P.gravity‖ * P.beta * tempDiff * charLength ^ 3 *
          (P.etaZero * (P.thermalCond / (P.rho * P.cp))) := by
        ring

/-- For strictly positive physical parameters and characteristic length $L > 0$, the Rayleigh
number is strictly increasing with respect to the imposed temperature differential $\Delta T$. -/
theorem rayleighNumber_strictMono_tempDiff {P : BoussinesqParams}
    (hrho : 0 < P.rho) (hcp : 0 < P.cp) (htherm : 0 < P.thermalCond) (hbeta : 0 < P.beta)
    (heta : 0 < P.etaZero) (hgrav : P.gravity ≠ 0) {charLength : ℝ} (hL : 0 < charLength)
    {ΔT₁ ΔT₂ : ℝ} (hΔT : ΔT₁ < ΔT₂) :
    rayleighNumber P ΔT₁ charLength < rayleighNumber P ΔT₂ charLength := by
  rw [rayleighNumber_def, rayleighNumber_def]
  have hα : 0 < P.thermalCond / (P.rho * P.cp) := div_pos htherm (mul_pos hrho hcp)
  have hden : 0 < P.etaZero * (P.thermalCond / (P.rho * P.cp)) ^ P.powerIndex :=
    mul_pos heta (Real.rpow_pos_of_pos hα P.powerIndex)
  have hLpow : 0 < charLength ^ (2 * P.powerIndex + 1) :=
    Real.rpow_pos_of_pos hL (2 * P.powerIndex + 1)
  have hg : 0 < ‖P.gravity‖ := norm_pos_iff.mpr hgrav
  have hpref : 0 < P.rho * ‖P.gravity‖ * P.beta := mul_pos (mul_pos hrho hg) hbeta
  have hnum : P.rho * ‖P.gravity‖ * P.beta * ΔT₁ * charLength ^ (2 * P.powerIndex + 1) <
      P.rho * ‖P.gravity‖ * P.beta * ΔT₂ * charLength ^ (2 * P.powerIndex + 1) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hΔT hpref) hLpow
  exact div_lt_div_of_pos_right hnum hden

/-- Dimensionless vertical-wall Nusselt number
$\mathrm{Nu}(x_{\mathrm{wall}}) = (T_{\mathrm{hot}} - T_{\mathrm{cold}})^{-1}
\int_0^1 \partial_x T(x_{\mathrm{wall}}, y)\,dy$ measuring the ratio of total boundary heat flux to
pure conductive heat flux across the vertical line $x = x_{\mathrm{wall}}$ of $[0, 1]^2$. -/
@[expose, nolint defsWithUnderscore]
def wallNusseltNumber (tCold tHot xWall : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (tHot - tCold)⁻¹ *
    ∫ y in (0 : ℝ)..1, fderiv ℝ T (WithLp.toLp 2 ![xWall, y]) (EuclideanSpace.single 0 1)

/-- Defining equation for `wallNusseltNumber`. -/
theorem wallNusseltNumber_def (tCold tHot xWall : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) :
    wallNusseltNumber tCold tHot xWall T =
      (tHot - tCold)⁻¹ *
        ∫ y in (0 : ℝ)..1,
          fderiv ℝ T (WithLp.toLp 2 ![xWall, y]) (EuclideanSpace.single 0 1) := rfl

@[simp, grind =]
theorem wallNusseltNumber_apply (tCold tHot xWall : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) → ℝ) :
    wallNusseltNumber tCold tHot xWall T =
      (tHot - tCold)⁻¹ *
        ∫ y in (0 : ℝ)..1,
          fderiv ℝ T (WithLp.toLp 2 ![xWall, y]) (EuclideanSpace.single 0 1) := rfl

/-- Pure horizontal linear conduction temperature profile
$T_{\mathrm{cond}}(x_0, x_1) = T_{\mathrm{cold}} + (T_{\mathrm{hot}} - T_{\mathrm{cold}}) x_0$
across the differentially heated unit square cavity. -/
@[expose, nolint defsWithUnderscore]
def conductionTemp (tCold tHot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  tCold + (tHot - tCold) * x 0

/-- Defining equation for `conductionTemp`. -/
theorem conductionTemp_def (tCold tHot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    conductionTemp tCold tHot x = tCold + (tHot - tCold) * x 0 := rfl

@[simp, grind =]
theorem conductionTemp_apply (tCold tHot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    conductionTemp tCold tHot x = tCold + (tHot - tCold) * x 0 := rfl

private lemma hasFDerivAt_conductionTemp (tCold tHot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (conductionTemp tCold tHot)
      ((tHot - tCold) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (tHot - tCold) * z 0)
      ((tHot - tCold) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (tHot - tCold)
  exact hlin.const_add tCold

private lemma fderiv_conductionTemp (tCold tHot : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (conductionTemp tCold tHot) x =
      (tHot - tCold) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
  (hasFDerivAt_conductionTemp tCold tHot x).fderiv

/-- The pure conduction profile together with zero velocity satisfies all differentially heated
square-cavity boundary conditions (no-slip walls, isothermal vertical walls at $T_{\mathrm{cold}}$
and $T_{\mathrm{hot}}$, and adiabatic horizontal walls). -/
theorem isDifferentiallyHeatedCavityBC_zero_conductionTemp (tCold tHot : ℝ) :
    IsDifferentiallyHeatedCavityBC tCold tHot 0 (conductionTemp tCold tHot) := by
  rw [isDifferentiallyHeatedCavityBC_iff]
  refine ⟨fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp [conductionTemp_apply]
  · refine ⟨(hasFDerivAt_conductionTemp tCold tHot _).differentiableAt,
      (hasFDerivAt_conductionTemp tCold tHot _).differentiableAt, ?_, ?_⟩ <;>
    simp [fderiv_conductionTemp]

/-- The pure conduction temperature profile $T_{\mathrm{cond}}$ is harmonic
($\Delta T_{\mathrm{cond}} = 0$) on all of $\mathbb{R}^2$. -/
@[simp, grind =]
theorem laplacian_conductionTemp (tCold tHot : ℝ) :
    Δ (conductionTemp tCold tHot) = 0 := by
  ext x
  rw [Pi.zero_apply, TauCeti.laplacian_eq_traceL]
  have hf1 : fderiv ℝ (conductionTemp tCold tHot) =
      fun _ ↦ (tHot - tCold) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
    funext (fderiv_conductionTemp tCold tHot)
  rw [hf1, fderiv_fun_const, Pi.zero_apply, map_zero]

/-- **Pure-conduction Nusselt number baseline ($\mathrm{Nu} = 1$).** Whenever $T_{\mathrm{cold}}
\neq T_{\mathrm{hot}}$, the pure conduction profile $T_{\mathrm{cond}}$ has unit boundary Nusselt
number $\mathrm{Nu}(x_{\mathrm{wall}}) = 1$ across any vertical plane $x = x_{\mathrm{wall}}$. -/
theorem wallNusseltNumber_conductionTemp {tCold tHot : ℝ} (hT : tCold ≠ tHot) (xWall : ℝ) :
    wallNusseltNumber tCold tHot xWall (conductionTemp tCold tHot) = 1 := by
  rw [wallNusseltNumber_apply]
  have hderiv : ∀ y : ℝ,
      fderiv ℝ (conductionTemp tCold tHot) (WithLp.toLp 2 ![xWall, y])
        (EuclideanSpace.single 0 1) = tHot - tCold := fun y ↦ by
    simp [fderiv_conductionTemp]
  simp_rw [hderiv, intervalIntegral.integral_const, sub_zero, one_smul]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hT.symm)

end Papers.arxiv_2203_04728

end

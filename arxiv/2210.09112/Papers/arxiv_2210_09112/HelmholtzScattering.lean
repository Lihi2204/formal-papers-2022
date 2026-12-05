module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loc H. Nguyen, Huong T. Vu, "Reconstructing
   a space-dependent source term via the quasi-reversibility method", arXiv:2210.09112,
   https://arxiv.org/abs/2210.09112, DOI: https://doi.org/10.1090/conm/784/15755. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Helmholtz Scattering, Sommerfeld Radiation, and Born Linearization

Formalization of Sections 1 and 2 of Loc H. Nguyen and Huong T. T. Vu,
*Reconstructing a space-dependent source term via the quasi-reversibility method*
(`LocNguyenR1.tex`, arXiv:2210.09112), covering the Helmholtz
source equation with the Sommerfeld radiation condition, the inverse source problem on smooth
bounded domains, incident plane waves, the nonlinear inverse scattering problem, and its Born
perturbation linearization.

## Main declarations

* **Complex-valued differential operators**:
  * `Papers.arxiv_2210_09112.complexLaplacian`: Euclidean Laplacian $\Delta u(x)$ for
    complex-valued fields $u : \mathbb{R}^d \to \mathbb{C}$, defined via real and imaginary parts,
    together with `complexLaplacian_def`, `complexLaplacian_apply`, `re_complexLaplacian`,
    `im_complexLaplacian`, `complexLaplacian_ofReal`, `complexLaplacian_const`,
    `complexLaplacian_add`, `complexLaplacian_neg`, `complexLaplacian_sub`,
    `complexLaplacian_const_mul`, and `complexLaplacian_eq_laplacian`.
  * `Papers.arxiv_2210_09112.complexGradient`: Euclidean gradient $\nabla u(x) \in \mathbb{C}^d$
    for complex-valued fields $u : \mathbb{R}^d \to \mathbb{C}$, together with
    `complexGradient_def`, `complexGradient_apply`, `re_complexGradient`, `im_complexGradient`,
    `complexGradient_const`, `complexGradient_apply_eq_fderiv`, `complexGradient_add`,
    `complexGradient_neg`, `complexGradient_sub`, and `complexGradient_const_mul`.
  * `Papers.arxiv_2210_09112.complexNormalDeriv`: outward normal derivative
    $\partial_\nu u(x) = \nabla u(x) \cdot \nu(x)$ on a `MeasureTheory.GaussGreenBundle d`,
    together with `complexNormalDeriv_def`, `complexNormalDeriv_apply`,
    `complexNormalDeriv_add`, `complexNormalDeriv_sub`, and `complexNormalDeriv_const_mul`.
* **Sommerfeld radiation, Helmholtz source equation, and Problem 1.1**:
  * `Papers.arxiv_2210_09112.SatisfiesSommerfeldRadiation`: outgoing Sommerfeld radiation
    condition $\partial_{|x|} u(x) - i k u(x) = o(|x|^{(1 - d)/2})$ as $|x| \to \infty$, with
    `satisfiesSommerfeldRadiation_def`, `satisfiesSommerfeldRadiation_iff`,
    `satisfiesSommerfeldRadiation_zero`, and `satisfiesSommerfeldRadiation_const_mul`.
  * `Papers.arxiv_2210_09112.IsHelmholtzSourceSolution`: classical $C^2$ multi-angle solution
    predicate for the inhomogeneous Helmholtz equation with Sommerfeld radiation, with
    `isHelmholtzSourceSolution_def` and `isHelmholtzSourceSolution_iff`.
  * `Papers.arxiv_2210_09112.IsInverseSourceSolution`: formulation of the inverse source
    problem on a smooth bounded domain `TauCeti.PDE.IsSmoothNeumannDomain θ_reg D` with Cauchy
    boundary data $(f, g) = (u, \partial_\nu u)$ on $\partial\Omega \times [a, b]$, with
    `isInverseSourceSolution_def`, `isInverseSourceSolution_iff`,
    `IsInverseSourceSolution.isSmoothNeumannDomain`, and `IsInverseSourceSolution.exists_solution`.
* **Incident plane waves, inverse scattering, and Born linearization**:
  * `Papers.arxiv_2210_09112.incidentDirection`,
    `Papers.arxiv_2210_09112.norm_incidentDirection_eq_one`,
    `Papers.arxiv_2210_09112.norm_sq_incidentDirection_eq_one`: planar unit propagation
    direction $\xi(\theta) = (\cos\theta, \sin\theta, 0, \dots, 0) \in \mathbb{S}^{d-1}$ for
    $d \ge 2$.
  * `Papers.arxiv_2210_09112.incidentPlaneWave`,
    `Papers.arxiv_2210_09112.incidentPlaneWave_ne_zero`,
    `Papers.arxiv_2210_09112.contDiff_incidentPlaneWave`,
    `Papers.arxiv_2210_09112.fderiv_incidentPlaneWave_apply`,
    `Papers.arxiv_2210_09112.complexGradient_incidentPlaneWave_apply`,
    `Papers.arxiv_2210_09112.helmholtz_incidentPlaneWave`: incident plane wave
    $v_0(x, \theta) = e^{i k x \cdot \xi(\theta)}$ and verification that
    $\Delta v_0 + k^2 v_0 = 0$ for $d \ge 2$.
  * `Papers.arxiv_2210_09112.scatteredWave`,
    `Papers.arxiv_2210_09112.IsTotalScatteringSolution`,
    `Papers.arxiv_2210_09112.isTotalScatteringSolution_incidentPlaneWave`,
    `Papers.arxiv_2210_09112.IsInverseScatteringSolution`: scattered wave
    $v_{\mathrm{sc}} = v - v_0$, total scattering Helmholtz problem, homogeneous-medium witness,
    and inverse scattering boundary value problem.
  * `Papers.arxiv_2210_09112.born_perturbation_helmholtz`,
    `Papers.arxiv_2210_09112.born_perturbation_helmholtz_real`,
    `Papers.arxiv_2210_09112.tendsto_born_rhs_zero`: exact perturbation identity for
    $c = 1 + \eta p$, $u = (v - v_0)/\eta$ ($\eta \ne 0$), and Born right-hand-side limit as
    $\eta \to 0$.

## Source correspondence

Corresponds to `LocNguyenR1.tex` (Sections 1 and 2, lines 109–305):
* Section 1,  (lines 118–126): `SatisfiesSommerfeldRadiation`,
  `IsHelmholtzSourceSolution`.
* Section 1, Problem 1.1 (, , lines 133–146): `complexNormalDeriv`,
  `IsInverseSourceSolution`.
* Section 2 (, lines 177–182): `incidentDirection`,
  `norm_incidentDirection_eq_one`.
* Section 2,  (lines 184–189): `incidentPlaneWave`,
  `incidentPlaneWave_ne_zero`, `contDiff_incidentPlaneWave`.
* Section 2,  (lines 204–219): `scatteredWave`, `IsTotalScatteringSolution`,
  `isTotalScatteringSolution_incidentPlaneWave`.
* Section 2, Problem 2.1 (, lines 227–232): `IsInverseScatteringSolution`.
* Section 2, – (lines 246–286): `helmholtz_incidentPlaneWave`,
  `born_perturbation_helmholtz`, `born_perturbation_helmholtz_real`, `tendsto_born_rhs_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2210_09112

/-! ### Complex-Valued Euclidean Differential Operators -/

section ComplexOperators

variable {d : ℕ}

/-- Euclidean Laplacian $\Delta u(x) = \Delta(\mathrm{Re}\,u)(x) + i\,\Delta(\mathrm{Im}\,u)(x)$
for a complex-valued function $u : \mathbb{R}^d \to \mathbb{C}$. -/
def complexLaplacian (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Δ (fun y ↦ (u y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (u y).im) x : ℂ)

/-- Function-level unfolding of `complexLaplacian`. -/
theorem complexLaplacian_def (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    complexLaplacian u =
      fun x ↦ (Δ (fun y ↦ (u y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (u y).im) x : ℂ) := by
  rfl

/-- Pointwise evaluation of `complexLaplacian`. -/
@[grind =] theorem complexLaplacian_apply (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexLaplacian u x =
      (Δ (fun y ↦ (u y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (u y).im) x : ℂ) := by
  rfl

/-- Real part of `complexLaplacian u x`. -/
@[simp, grind =] theorem re_complexLaplacian (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (complexLaplacian u x).re = Δ (fun y ↦ (u y).re) x := by
  simp [complexLaplacian_apply]

/-- Imaginary part of `complexLaplacian u x`. -/
@[simp, grind =] theorem im_complexLaplacian (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (complexLaplacian u x).im = Δ (fun y ↦ (u y).im) x := by
  simp [complexLaplacian_apply]

/-- `complexLaplacian` of a real-valued function coerced into `ℂ`. -/
theorem complexLaplacian_ofReal (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexLaplacian (fun y ↦ (f y : ℂ)) x = (Δ f x : ℂ) := by
  simp [complexLaplacian_apply]

/-- `complexLaplacian` of a constant function vanishes. -/
@[simp] theorem complexLaplacian_const (c : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    complexLaplacian (fun _ ↦ c) x = 0 := by
  simp [complexLaplacian_apply]

/-- Additivity of `complexLaplacian` on functions of class $C^2$ at $x$. -/
theorem complexLaplacian_add {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    complexLaplacian (u₁ + u₂) x = complexLaplacian u₁ x + complexLaplacian u₂ x := by
  have hre₁ : ContDiffAt ℝ 2 (fun y ↦ (u₁ y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hu₁
  have hre₂ : ContDiffAt ℝ 2 (fun y ↦ (u₂ y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hu₂
  have him₁ : ContDiffAt ℝ 2 (fun y ↦ (u₁ y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hu₁
  have him₂ : ContDiffAt ℝ 2 (fun y ↦ (u₂ y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hu₂
  have hre_fn : (fun y ↦ ((u₁ + u₂) y).re) =
      (fun y ↦ (u₁ y).re) + (fun y ↦ (u₂ y).re) := rfl
  have him_fn : (fun y ↦ ((u₁ + u₂) y).im) =
      (fun y ↦ (u₁ y).im) + (fun y ↦ (u₂ y).im) := rfl
  simp only [complexLaplacian_apply, hre_fn, him_fn, hre₁.laplacian_add hre₂,
    him₁.laplacian_add him₂]
  push_cast
  ring

/-- Negation commutes with `complexLaplacian`. -/
theorem complexLaplacian_neg (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexLaplacian (-u) x = -complexLaplacian u x := by
  have hre_fn : (fun y ↦ ((-u) y).re) = -(fun y ↦ (u y).re) := rfl
  have him_fn : (fun y ↦ ((-u) y).im) = -(fun y ↦ (u y).im) := rfl
  rw [complexLaplacian_apply, complexLaplacian_apply, hre_fn, him_fn,
    InnerProductSpace.laplacian_neg, InnerProductSpace.laplacian_neg, Pi.neg_apply, Pi.neg_apply]
  push_cast
  ring

/-- Subtraction commutes with `complexLaplacian` on functions of class $C^2$ at $x$. -/
theorem complexLaplacian_sub {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    complexLaplacian (u₁ - u₂) x = complexLaplacian u₁ x - complexLaplacian u₂ x := by
  change complexLaplacian (u₁ + fun y ↦ -u₂ y) x = _
  rw [complexLaplacian_add hu₁ hu₂.neg]
  change complexLaplacian u₁ x + complexLaplacian (-u₂) x = _
  rw [complexLaplacian_neg, ← sub_eq_add_neg]

/-- Complex scalar multiplication commutes with `complexLaplacian` on functions of class $C^2$
at $x$. -/
theorem complexLaplacian_const_mul (c : ℂ) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    complexLaplacian (fun y ↦ c * u y) x = c * complexLaplacian u x := by
  have hre : ContDiffAt ℝ 2 (fun y ↦ (u y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hu
  have him : ContDiffAt ℝ 2 (fun y ↦ (u y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hu
  have hre_fn : (fun y ↦ (c * u y).re) =
      (fun y ↦ c.re • (u y).re) - (fun y ↦ c.im • (u y).im) := by
    ext y; simp [Complex.mul_re]
  have him_fn : (fun y ↦ (c * u y).im) =
      (fun y ↦ c.re • (u y).im) + (fun y ↦ c.im • (u y).re) := by
    ext y; simp [Complex.mul_im]
  have hre_lap : Δ (fun y ↦ (c * u y).re) x =
      c.re * Δ (fun y ↦ (u y).re) x - c.im * Δ (fun y ↦ (u y).im) x := by
    rw [hre_fn, (hre.const_smul c.re).laplacian_sub (him.const_smul c.im)]
    change Δ (c.re • fun y ↦ (u y).re) x - Δ (c.im • fun y ↦ (u y).im) x = _
    rw [InnerProductSpace.laplacian_smul c.re hre, InnerProductSpace.laplacian_smul c.im him,
      smul_eq_mul, smul_eq_mul]
  have him_lap : Δ (fun y ↦ (c * u y).im) x =
      c.re * Δ (fun y ↦ (u y).im) x + c.im * Δ (fun y ↦ (u y).re) x := by
    rw [him_fn, (him.const_smul c.re).laplacian_add (hre.const_smul c.im)]
    change Δ (c.re • fun y ↦ (u y).im) x + Δ (c.im • fun y ↦ (u y).re) x = _
    rw [InnerProductSpace.laplacian_smul c.re him, InnerProductSpace.laplacian_smul c.im hre,
      smul_eq_mul, smul_eq_mul]
  apply Complex.ext
  · rw [re_complexLaplacian, hre_lap, Complex.mul_re, re_complexLaplacian, im_complexLaplacian]
  · rw [im_complexLaplacian, him_lap, Complex.mul_im, re_complexLaplacian, im_complexLaplacian]

/-- On functions of class $C^2$ at $x$, `complexLaplacian u x` agrees with Mathlib's
`InnerProductSpace.laplacian u x`. -/
theorem complexLaplacian_eq_laplacian {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    complexLaplacian u x = Δ u x := by
  apply Complex.ext
  · simp only [re_complexLaplacian]
    change Δ (Complex.reCLM ∘ u) x = (Complex.reCLM ∘ Δ u) x
    exact hu.laplacian_CLM_comp_left (l := Complex.reCLM)
  · simp only [im_complexLaplacian]
    change Δ (Complex.imCLM ∘ u) x = (Complex.imCLM ∘ Δ u) x
    exact hu.laplacian_CLM_comp_left (l := Complex.imCLM)

/-- Coordinate Euclidean gradient $\nabla u(x) \in \mathbb{C}^d$ defined componentwise via real
and imaginary parts for $u : \mathbb{R}^d \to \mathbb{C}$. -/
def complexGradient (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : ℂ :=
  (WithLp.ofLp (gradient (fun y ↦ (u y).re) x) i : ℂ) +
    Complex.I * (WithLp.ofLp (gradient (fun y ↦ (u y).im) x) i : ℂ)

/-- Function-level unfolding of `complexGradient`. -/
theorem complexGradient_def (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    complexGradient u =
      fun x i ↦
        (WithLp.ofLp (gradient (fun y ↦ (u y).re) x) i : ℂ) +
          Complex.I * (WithLp.ofLp (gradient (fun y ↦ (u y).im) x) i : ℂ) := by
  rfl

/-- Componentwise evaluation of `complexGradient`. -/
@[grind =] theorem complexGradient_apply (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    complexGradient u x i =
      (WithLp.ofLp (gradient (fun y ↦ (u y).re) x) i : ℂ) +
        Complex.I * (WithLp.ofLp (gradient (fun y ↦ (u y).im) x) i : ℂ) := by
  rfl

/-- Real part of the $i$-th component of `complexGradient u x`. -/
@[simp, grind =] theorem re_complexGradient (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (complexGradient u x i).re = WithLp.ofLp (gradient (fun y ↦ (u y).re) x) i := by
  simp [complexGradient_apply]

/-- Imaginary part of the $i$-th component of `complexGradient u x`. -/
@[simp, grind =] theorem im_complexGradient (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (complexGradient u x i).im = WithLp.ofLp (gradient (fun y ↦ (u y).im) x) i := by
  simp [complexGradient_apply]

/-- `complexGradient` of a constant function vanishes. -/
@[simp] theorem complexGradient_const (c : ℂ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    complexGradient (fun _ ↦ c) x i = 0 := by
  simp [complexGradient_apply, gradient]

/-- When $u : \mathbb{R}^d \to \mathbb{C}$ is Fréchet differentiable at $x$, the $i$-th component
of `complexGradient u x` equals the $i$-th partial derivative
`fderiv ℝ u x (EuclideanSpace.single i 1)`. -/
theorem complexGradient_apply_eq_fderiv {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    complexGradient u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have hre_fderiv : fderiv ℝ (fun y ↦ (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) :=
    (Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  have him_fderiv : fderiv ℝ (fun y ↦ (u y).im) x = Complex.imCLM.comp (fderiv ℝ u x) :=
    (Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  apply Complex.ext
  · simp [gradient_apply_eq_fderiv, hre_fderiv]
  · simp [gradient_apply_eq_fderiv, him_fderiv]

/-- Additivity of `complexGradient` at points of differentiability. -/
theorem complexGradient_add {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) (i : Fin d) :
    complexGradient (u₁ + u₂) x i = complexGradient u₁ x i + complexGradient u₂ x i := by
  rw [complexGradient_apply_eq_fderiv (hu₁.add hu₂) i,
    complexGradient_apply_eq_fderiv hu₁ i, complexGradient_apply_eq_fderiv hu₂ i,
    fderiv_add hu₁ hu₂, add_apply]

/-- Subtraction commutes with `complexGradient` at points of differentiability. -/
theorem complexGradient_sub {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) (i : Fin d) :
    complexGradient (u₁ - u₂) x i = complexGradient u₁ x i - complexGradient u₂ x i := by
  rw [complexGradient_apply_eq_fderiv (hu₁.sub hu₂) i,
    complexGradient_apply_eq_fderiv hu₁ i, complexGradient_apply_eq_fderiv hu₂ i,
    fderiv_sub hu₁ hu₂, sub_apply]

/-- Complex scalar multiplication commutes with `complexGradient` at points of
differentiability. -/
theorem complexGradient_const_mul (c : ℂ) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    complexGradient (fun y ↦ c * u y) x i = c * complexGradient u x i := by
  rw [complexGradient_apply_eq_fderiv (hu.const_mul c) i,
    complexGradient_apply_eq_fderiv hu i, fderiv_const_mul hu c,
    smul_apply, smul_eq_mul]

/-- Outward normal derivative $\partial_\nu u(x) = \sum_{i=0}^{d-1} (\nabla u(x))_i \nu_i(x)$ on a
Gauss--Green boundary bundle $D$. -/
def complexNormalDeriv (D : GaussGreenBundle d) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin d, complexGradient u x i * (D.outwardNormal x i : ℂ)

/-- Function-level unfolding of `complexNormalDeriv`. -/
theorem complexNormalDeriv_def (D : GaussGreenBundle d) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    complexNormalDeriv D u =
      fun x ↦ ∑ i : Fin d, complexGradient u x i * (D.outwardNormal x i : ℂ) := by
  rfl

/-- Pointwise evaluation of `complexNormalDeriv`. -/
@[grind =] theorem complexNormalDeriv_apply (D : GaussGreenBundle d)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    complexNormalDeriv D u x =
      ∑ i : Fin d, complexGradient u x i * (D.outwardNormal x i : ℂ) := by
  rfl

/-- Additivity of `complexNormalDeriv` at points of differentiability. -/
theorem complexNormalDeriv_add (D : GaussGreenBundle d) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) :
    complexNormalDeriv D (u₁ + u₂) x = complexNormalDeriv D u₁ x + complexNormalDeriv D u₂ x := by
  simp only [complexNormalDeriv_apply, complexGradient_add hu₁ hu₂, add_mul,
    Finset.sum_add_distrib]

/-- Subtraction commutes with `complexNormalDeriv` at points of differentiability. -/
theorem complexNormalDeriv_sub (D : GaussGreenBundle d) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) :
    complexNormalDeriv D (u₁ - u₂) x = complexNormalDeriv D u₁ x - complexNormalDeriv D u₂ x := by
  simp only [complexNormalDeriv_apply, complexGradient_sub hu₁ hu₂, sub_mul,
    Finset.sum_sub_distrib]

/-- Complex scalar multiplication commutes with `complexNormalDeriv` at points of
differentiability. -/
theorem complexNormalDeriv_const_mul (D : GaussGreenBundle d) (c : ℂ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    complexNormalDeriv D (fun y ↦ c * u y) x = c * complexNormalDeriv D u x := by
  simp only [complexNormalDeriv_apply, complexGradient_const_mul c hu, mul_assoc,
    ← Finset.mul_sum]

end ComplexOperators

/-! ### Section 1: Sommerfeld Radiation, Helmholtz Source Equation, and Problem 1.1 -/

section InverseSourceProblem

/-- Outgoing Sommerfeld radiation condition $\partial_{|x|} u(x) - i k u(x) = o(|x|^{(1 - d)/2})$
as $|x| \to \infty$. -/
def SatisfiesSommerfeldRadiation (d : ℕ) (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (fun x : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * u x) =o[cocompact (EuclideanSpace ℝ (Fin d))]
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ ((1 - (d : ℝ)) / 2))

/-- Definitional unfolding of `SatisfiesSommerfeldRadiation`. -/
theorem satisfiesSommerfeldRadiation_def (d : ℕ) (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeldRadiation d k u =
      ((fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * u x)
        =o[cocompact (EuclideanSpace ℝ (Fin d))]
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ ((1 - (d : ℝ)) / 2))) := by
  rfl

/-- Characterization of `SatisfiesSommerfeldRadiation`. -/
@[simp, grind =] theorem satisfiesSommerfeldRadiation_iff {d : ℕ} {k : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} :
    SatisfiesSommerfeldRadiation d k u ↔
      (fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * u x)
        =o[cocompact (EuclideanSpace ℝ (Fin d))]
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ ((1 - (d : ℝ)) / 2)) := by
  rfl

/-- The identically zero field satisfies the Sommerfeld radiation condition. -/
theorem satisfiesSommerfeldRadiation_zero (d : ℕ) (k : ℝ) :
    SatisfiesSommerfeldRadiation d k 0 := by
  rw [satisfiesSommerfeldRadiation_iff]
  have hzero :
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℂ) x (‖x‖⁻¹ • x) -
          Complex.I * (k : ℂ) * (0 : EuclideanSpace ℝ (Fin d) → ℂ) x) = 0 := by
    ext x; simp
  rw [hzero]
  exact isLittleO_zero _ _

/-- Scaling a differentiable radiating field by a complex constant preserves the Sommerfeld
radiation condition. -/
theorem satisfiesSommerfeldRadiation_const_mul {d : ℕ} {k : ℝ} (c : ℂ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hdiff : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x)
    (hu : SatisfiesSommerfeldRadiation d k u) :
    SatisfiesSommerfeldRadiation d k (fun x ↦ c * u x) := by
  rw [satisfiesSommerfeldRadiation_iff] at hu ⊢
  have hcongr :
      (fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun y ↦ c * u y) x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * (c * u x))
        =ᶠ[cocompact (EuclideanSpace ℝ (Fin d))]
      (fun x : EuclideanSpace ℝ (Fin d) ↦
          c * (fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * u x)) := by
    filter_upwards [hdiff] with x hx
    rw [fderiv_const_mul hx c, smul_apply, smul_eq_mul]
    ring
  exact (hu.const_mul_left c).congr' hcongr.symm EventuallyEq.rfl

/-- Classical $C^2$ multi-angle solution predicate for the Helmholtz source equation
$\Delta u(x, \theta) + k^2 c_0(x) u(x, \theta) = -k^2 p(x) u_0(x, \theta)$ with the outgoing
Sommerfeld radiation condition for all $\theta \in [a, b]$. -/
def IsHelmholtzSourceSolution (d : ℕ) (k : ℝ) (a b : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin d) → ℂ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : Prop :=
  ∀ θ ∈ Icc a b,
    ContDiff ℝ 2 (fun x ↦ u x θ) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      complexLaplacian (fun y ↦ u y θ) x + ((k : ℂ) ^ 2 * (c₀ x : ℂ)) * u x θ =
        -((k : ℂ) ^ 2) * p x * u₀ x θ) ∧
    SatisfiesSommerfeldRadiation d k (fun x ↦ u x θ)

/-- Definitional unfolding of `IsHelmholtzSourceSolution`. -/
theorem isHelmholtzSourceSolution_def (d : ℕ) (k : ℝ) (a b : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin d) → ℂ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    IsHelmholtzSourceSolution d k a b c₀ u₀ p u =
      (∀ θ ∈ Icc a b,
        ContDiff ℝ 2 (fun x ↦ u x θ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          complexLaplacian (fun y ↦ u y θ) x + ((k : ℂ) ^ 2 * (c₀ x : ℂ)) * u x θ =
            -((k : ℂ) ^ 2) * p x * u₀ x θ) ∧
        SatisfiesSommerfeldRadiation d k (fun x ↦ u x θ)) := by
  rfl

/-- Characterization of `IsHelmholtzSourceSolution`. -/
@[simp, grind =] theorem isHelmholtzSourceSolution_iff {d : ℕ} {k a b : ℝ}
    {c₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} :
    IsHelmholtzSourceSolution d k a b c₀ u₀ p u ↔
      ∀ θ ∈ Icc a b,
        ContDiff ℝ 2 (fun x ↦ u x θ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          complexLaplacian (fun y ↦ u y θ) x + ((k : ℂ) ^ 2 * (c₀ x : ℂ)) * u x θ =
            -((k : ℂ) ^ 2) * p x * u₀ x θ) ∧
        SatisfiesSommerfeldRadiation d k (fun x ↦ u x θ) := by
  rfl

/-- Solution predicate for the inverse source problem: on a smooth
bounded domain `D` (`IsSmoothNeumannDomain θ_reg D`), the source $p$ generates a Helmholtz
radiating wave $u$ matching the Dirichlet and Neumann measurements $f = u$ and
$g = \partial_\nu u$ on $\partial\Omega \times [a, b]$. -/
def IsInverseSourceSolution (d : ℕ) (θ_reg k a b : ℝ) (D : GaussGreenBundle d)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (p : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  IsSmoothNeumannDomain θ_reg D ∧
  ∃ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
    IsHelmholtzSourceSolution d k a b c₀ u₀ p u ∧
    ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
      u x θ = f x θ ∧ complexNormalDeriv D (fun y ↦ u y θ) x = g x θ

/-- Definitional unfolding of `IsInverseSourceSolution`. -/
theorem isInverseSourceSolution_def (d : ℕ) (θ_reg k a b : ℝ) (D : GaussGreenBundle d)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (p : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsInverseSourceSolution d θ_reg k a b D c₀ u₀ f g p =
      (IsSmoothNeumannDomain θ_reg D ∧
        ∃ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
          IsHelmholtzSourceSolution d k a b c₀ u₀ p u ∧
          ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
            u x θ = f x θ ∧ complexNormalDeriv D (fun y ↦ u y θ) x = g x θ) := by
  rfl

/-- Characterization of `IsInverseSourceSolution`. -/
@[simp, grind =] theorem isInverseSourceSolution_iff {d : ℕ} {θ_reg k a b : ℝ}
    {D : GaussGreenBundle d} {c₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsInverseSourceSolution d θ_reg k a b D c₀ u₀ f g p ↔
      IsSmoothNeumannDomain θ_reg D ∧
      ∃ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
        IsHelmholtzSourceSolution d k a b c₀ u₀ p u ∧
        ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
          u x θ = f x θ ∧ complexNormalDeriv D (fun y ↦ u y θ) x = g x θ := by
  rfl

/-- Projection to domain smoothness from `IsInverseSourceSolution`. -/
theorem IsInverseSourceSolution.isSmoothNeumannDomain {d : ℕ} {θ_reg k a b : ℝ}
    {D : GaussGreenBundle d} {c₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : IsInverseSourceSolution d θ_reg k a b D c₀ u₀ f g p) :
    IsSmoothNeumannDomain θ_reg D :=
  h.1

/-- Projection to the radiating wave field from `IsInverseSourceSolution`. -/
theorem IsInverseSourceSolution.exists_solution {d : ℕ} {θ_reg k a b : ℝ}
    {D : GaussGreenBundle d} {c₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : IsInverseSourceSolution d θ_reg k a b D c₀ u₀ f g p) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
      IsHelmholtzSourceSolution d k a b c₀ u₀ p u ∧
      ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
        u x θ = f x θ ∧ complexNormalDeriv D (fun y ↦ u y θ) x = g x θ :=
  h.2

end InverseSourceProblem

/-! ### Section 2: Incident Plane Waves, Inverse Scattering, and Born Linearization -/

section IncidentAndScattering

/-- Planar unit propagation direction $\xi(\theta) = (\cos\theta, \sin\theta, 0, \dots, 0)
\in \mathbb{R}^d$ in the $x_1 x_2$-plane. -/
def incidentDirection (d : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if i.val = 0 then Real.cos θ else if i.val = 1 then Real.sin θ else 0

/-- Definitional unfolding of `incidentDirection`. -/
theorem incidentDirection_def (d : ℕ) (θ : ℝ) :
    incidentDirection d θ =
      WithLp.toLp 2 fun i : Fin d ↦
        if i.val = 0 then Real.cos θ else if i.val = 1 then Real.sin θ else 0 := by
  rfl

/-- Coordinate evaluation of `incidentDirection`. -/
@[simp, grind =] theorem incidentDirection_apply (d : ℕ) (θ : ℝ) (i : Fin d) :
    incidentDirection d θ i =
      if i.val = 0 then Real.cos θ else if i.val = 1 then Real.sin θ else 0 := by
  rfl

/-- For $d \ge 2$, the squared Euclidean norm of $\xi(\theta)$ equals $1$. -/
theorem norm_sq_incidentDirection_eq_one {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    ‖incidentDirection d θ‖ ^ 2 = 1 := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hd1 : 1 < d := hd
  let i₀ : Fin d := ⟨0, hd0⟩
  let i₁ : Fin d := ⟨1, hd1⟩
  have hi₀₁ : i₁ ≠ i₀ := by
    intro h
    exact absurd (congrArg Fin.val h) Nat.one_ne_zero
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _
    (Finset.mem_erase.mpr ⟨hi₀₁, Finset.mem_univ i₁⟩)]
  have hrest :
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ‖incidentDirection d θ i‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
    simp [hv0, hv1]
  rw [hrest, add_zero]
  simp [i₀, i₁, Real.cos_sq_add_sin_sq]

/-- For $d \ge 2$, $\xi(\theta)$ lies on the unit sphere $\mathbb{S}^{d-1} \subset \mathbb{R}^d$. -/
theorem norm_incidentDirection_eq_one {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    ‖incidentDirection d θ‖ = 1 := by
  have hsq : ‖incidentDirection d θ‖ ^ 2 = 1 := norm_sq_incidentDirection_eq_one hd θ
  have hnonneg : 0 ≤ ‖incidentDirection d θ‖ := norm_nonneg _
  nlinarith

/-- Incident plane wave $v_0(x, \theta) = e^{i k \langle x, \xi(\theta) \rangle}$ illuminating the
medium at angle $\theta$. -/
def incidentPlaneWave (d : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, incidentDirection d θ⟫_ℝ : ℂ))

/-- Function-level unfolding of `incidentPlaneWave`. -/
theorem incidentPlaneWave_def (d : ℕ) (k : ℝ) :
    incidentPlaneWave d k =
      fun x θ ↦ Complex.exp (Complex.I * (k : ℂ) * (⟪x, incidentDirection d θ⟫_ℝ : ℂ)) := by
  rfl

/-- Pointwise evaluation of `incidentPlaneWave`. -/
@[grind =] theorem incidentPlaneWave_apply (d : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) :
    incidentPlaneWave d k x θ =
      Complex.exp (Complex.I * (k : ℂ) * (⟪x, incidentDirection d θ⟫_ℝ : ℂ)) := by
  rfl

/-- The incident plane wave is nowhere zero on $\mathbb{R}^d \times \mathbb{R}$. -/
@[simp] theorem incidentPlaneWave_ne_zero (d : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) :
    incidentPlaneWave d k x θ ≠ 0 :=
  Complex.exp_ne_zero _

private def incidentPhaseCLM (d : ℕ) (k θ : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  ((Complex.I * (k : ℂ)) • Complex.ofRealCLM).comp (innerSL ℝ (incidentDirection d θ))

private lemma incidentPhaseCLM_apply (d : ℕ) (k θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    incidentPhaseCLM d k θ y =
      Complex.I * (k : ℂ) * (⟪y, incidentDirection d θ⟫_ℝ : ℂ) := by
  simp [incidentPhaseCLM, Complex.ofRealCLM_apply, smul_eq_mul, mul_assoc, real_inner_comm]

/-- Smoothness of the incident plane wave $x \mapsto v_0(x, \theta)$ of every order $n$. -/
theorem contDiff_incidentPlaneWave (d : ℕ) (k θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ incidentPlaneWave d k x θ) := by
  have hfun : (fun x ↦ incidentPlaneWave d k x θ) =
      fun x ↦ Complex.exp (incidentPhaseCLM d k θ x) := by
    ext x; rw [incidentPlaneWave_apply, incidentPhaseCLM_apply]
  rw [hfun]
  exact (incidentPhaseCLM d k θ).contDiff.cexp

private lemma hasFDerivAt_incidentPlaneWave (d : ℕ) (k θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ incidentPlaneWave d k y θ)
      (incidentPlaneWave d k x θ • incidentPhaseCLM d k θ) x := by
  have hfun : (fun y ↦ incidentPlaneWave d k y θ) =
      fun y ↦ Complex.exp (incidentPhaseCLM d k θ y) := by
    ext y; rw [incidentPlaneWave_apply, incidentPhaseCLM_apply]
  rw [hfun]
  simpa [incidentPlaneWave_apply, incidentPhaseCLM_apply] using
    (incidentPhaseCLM d k θ).hasFDerivAt.cexp

/-- Directional Fréchet derivative of the incident plane wave:
$D v_0(x, \theta)(v) = i k \langle v, \xi(\theta) \rangle v_0(x, \theta)$. -/
theorem fderiv_incidentPlaneWave_apply (d : ℕ) (k : ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) :
    fderiv ℝ (fun y ↦ incidentPlaneWave d k y θ) x v =
      Complex.I * (k : ℂ) * (⟪v, incidentDirection d θ⟫_ℝ : ℂ) * incidentPlaneWave d k x θ := by
  rw [(hasFDerivAt_incidentPlaneWave d k θ x).fderiv, smul_apply,
    incidentPhaseCLM_apply, smul_eq_mul]
  ring

/-- Componentwise complex gradient of the incident plane wave:
$(\nabla v_0(x, \theta))_i = i k\,\xi_i(\theta)\,v_0(x, \theta)$. -/
theorem complexGradient_incidentPlaneWave_apply (d : ℕ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (i : Fin d) :
    complexGradient (fun y ↦ incidentPlaneWave d k y θ) x i =
      Complex.I * (k : ℂ) * (incidentDirection d θ i : ℂ) * incidentPlaneWave d k x θ := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ incidentPlaneWave d k y θ) x :=
    (hasFDerivAt_incidentPlaneWave d k θ x).differentiableAt
  rw [complexGradient_apply_eq_fderiv hdiff i, fderiv_incidentPlaneWave_apply,
    EuclideanSpace.inner_single_left]
  simp

/-- **Equation (2.5)**: for $d \ge 2$, the incident plane wave $v_0(x, \theta)$ solves the
free-space homogeneous Helmholtz equation $\Delta v_0(x, \theta) + k^2 v_0(x, \theta) = 0$. -/
theorem helmholtz_incidentPlaneWave {d : ℕ} (hd : 2 ≤ d) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    complexLaplacian (fun y ↦ incidentPlaneWave d k y θ) x +
      (k : ℂ) ^ 2 * incidentPlaneWave d k x θ = 0 := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ incidentPlaneWave d k y θ
  have hf2 : ContDiff ℝ 2 f := contDiff_incidentPlaneWave d k θ
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hsecond : ∀ v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v =
        -((k : ℂ) ^ 2) * ((⟪v, incidentDirection d θ⟫_ℝ : ℂ) ^ 2) * incidentPlaneWave d k x θ := by
    intro v
    set α : ℂ := Complex.I * (k : ℂ) * (⟪v, incidentDirection d θ⟫_ℝ : ℂ)
    have hfun : (fun y ↦ fderiv ℝ f y v) = fun y ↦ α * f y := by
      ext y; exact fderiv_incidentPlaneWave_apply d k y v θ
    have hfd : HasFDerivAt (fun y ↦ α * f y)
        (α • (incidentPlaneWave d k x θ • incidentPhaseCLM d k θ)) x :=
      (hasFDerivAt_incidentPlaneWave d k θ x).const_mul α
    rw [hfun, hfd.fderiv, smul_apply, smul_apply,
      incidentPhaseCLM_apply, smul_eq_mul, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      α * (incidentPlaneWave d k x θ * α)
          = (Complex.I * Complex.I) * ((k : ℂ) ^ 2) *
              ((⟪v, incidentDirection d θ⟫_ℝ : ℂ) ^ 2) * incidentPlaneWave d k x θ := by
            dsimp [α]; ring
      _ = -((k : ℂ) ^ 2) * ((⟪v, incidentDirection d θ⟫_ℝ : ℂ) ^ 2) *
            incidentPlaneWave d k x θ := by
            rw [hI]; ring
  rw [complexLaplacian_eq_laplacian hf2.contDiffAt,
    laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff1]
  have hsum :
      (∑ i : Fin d,
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
            (EuclideanSpace.basisFun (Fin d) ℝ i)) =
        -((k : ℂ) ^ 2) * incidentPlaneWave d k x θ := by
    have hterm : ∀ i : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
            (EuclideanSpace.basisFun (Fin d) ℝ i) =
          -((k : ℂ) ^ 2) * (incidentDirection d θ i : ℂ) ^ 2 * incidentPlaneWave d k x θ := by
      intro i
      rw [hsecond, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp
    simp_rw [hterm]
    have hpull :
        (∑ i : Fin d,
            -((k : ℂ) ^ 2) * (incidentDirection d θ i : ℂ) ^ 2 * incidentPlaneWave d k x θ) =
          -((k : ℂ) ^ 2) * (∑ i : Fin d, (incidentDirection d θ i : ℂ) ^ 2) *
            incidentPlaneWave d k x θ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hpull]
    have hnorm : (∑ i : Fin d, (incidentDirection d θ i : ℂ) ^ 2) = 1 := by
      have hreal : ∑ i : Fin d, (incidentDirection d θ i) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq]
        exact norm_sq_incidentDirection_eq_one hd θ
      exact_mod_cast hreal
    rw [hnorm, mul_one]
  rw [hsum]
  ring

/-- Scattered wave $v_{\mathrm{sc}}(x, \theta) = v(x, \theta) - v_0(x, \theta)$ associated with a
total wave $v$ and incident plane wave $v_0$. -/
def scatteredWave (d : ℕ) (k : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℂ :=
  v x θ - incidentPlaneWave d k x θ

/-- Function-level unfolding of `scatteredWave`. -/
theorem scatteredWave_def (d : ℕ) (k : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    scatteredWave d k v = fun x θ ↦ v x θ - incidentPlaneWave d k x θ := by
  rfl

/-- Pointwise evaluation of `scatteredWave`. -/
@[simp, grind =] theorem scatteredWave_apply (d : ℕ) (k : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    scatteredWave d k v x θ = v x θ - incidentPlaneWave d k x θ := by
  rfl

/-- Classical $C^2$ multi-angle total wave solution predicate:
$\Delta v(x, \theta) + k^2 c(x) v(x, \theta) = 0$ on $\mathbb{R}^d$ and the scattered wave
$v_{\mathrm{sc}} = v - v_0$ satisfies the outgoing Sommerfeld radiation condition for all
$\theta \in [a, b]$. -/
def IsTotalScatteringSolution (d : ℕ) (k : ℝ) (a b : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : Prop :=
  ∀ θ ∈ Icc a b,
    ContDiff ℝ 2 (fun x ↦ v x θ) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      complexLaplacian (fun y ↦ v y θ) x + ((k : ℂ) ^ 2 * (c x : ℂ)) * v x θ = 0) ∧
    SatisfiesSommerfeldRadiation d k (fun x ↦ scatteredWave d k v x θ)

/-- Definitional unfolding of `IsTotalScatteringSolution`. -/
theorem isTotalScatteringSolution_def (d : ℕ) (k : ℝ) (a b : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    IsTotalScatteringSolution d k a b c v =
      (∀ θ ∈ Icc a b,
        ContDiff ℝ 2 (fun x ↦ v x θ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          complexLaplacian (fun y ↦ v y θ) x + ((k : ℂ) ^ 2 * (c x : ℂ)) * v x θ = 0) ∧
        SatisfiesSommerfeldRadiation d k (fun x ↦ scatteredWave d k v x θ)) := by
  rfl

/-- Characterization of `IsTotalScatteringSolution`. -/
@[simp, grind =] theorem isTotalScatteringSolution_iff {d : ℕ} {k a b : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} :
    IsTotalScatteringSolution d k a b c v ↔
      ∀ θ ∈ Icc a b,
        ContDiff ℝ 2 (fun x ↦ v x θ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          complexLaplacian (fun y ↦ v y θ) x + ((k : ℂ) ^ 2 * (c x : ℂ)) * v x θ = 0) ∧
        SatisfiesSommerfeldRadiation d k (fun x ↦ scatteredWave d k v x θ) := by
  rfl

/-- In a homogeneous medium ($c \equiv 1$, $d \ge 2$), the incident plane wave $v_0$ itself is a
total scattering solution with vanishing scattered field $v_{\mathrm{sc}} = 0$. -/
theorem isTotalScatteringSolution_incidentPlaneWave {d : ℕ} (hd : 2 ≤ d) (k a b : ℝ) :
    IsTotalScatteringSolution d k a b (fun _ ↦ 1) (incidentPlaneWave d k) := by
  intro θ _
  refine ⟨contDiff_incidentPlaneWave d k θ, fun x ↦ ?_, ?_⟩
  · simpa using helmholtz_incidentPlaneWave hd k x θ
  · have hsc : (fun x ↦ scatteredWave d k (incidentPlaneWave d k) x θ) = 0 := by
      ext x; simp
    rw [hsc]
    exact satisfiesSommerfeldRadiation_zero d k

/-- Solution predicate for the nonlinear inverse scattering problem: on a smooth
bounded domain `D` (`IsSmoothNeumannDomain θ_reg D`), the dielectric constant $c$ produces a
total wave $v$ whose scattered field $v_{\mathrm{sc}} = v - v_0$ matches the boundary data
$f = v_{\mathrm{sc}}$ and $g = \partial_\nu v_{\mathrm{sc}}$ on
$\partial\Omega \times [a, b]$. -/
def IsInverseScatteringSolution (d : ℕ) (θ_reg k a b : ℝ) (D : GaussGreenBundle d)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (c : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSmoothNeumannDomain θ_reg D ∧
  ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
    IsTotalScatteringSolution d k a b c v ∧
    ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
      scatteredWave d k v x θ = f x θ ∧
        complexNormalDeriv D (fun y ↦ scatteredWave d k v y θ) x = g x θ

/-- Definitional unfolding of `IsInverseScatteringSolution`. -/
theorem isInverseScatteringSolution_def (d : ℕ) (θ_reg k a b : ℝ) (D : GaussGreenBundle d)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsInverseScatteringSolution d θ_reg k a b D f g c =
      (IsSmoothNeumannDomain θ_reg D ∧
        ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
          IsTotalScatteringSolution d k a b c v ∧
          ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
            scatteredWave d k v x θ = f x θ ∧
              complexNormalDeriv D (fun y ↦ scatteredWave d k v y θ) x = g x θ) := by
  rfl

/-- Characterization of `IsInverseScatteringSolution`. -/
@[simp, grind =] theorem isInverseScatteringSolution_iff {d : ℕ} {θ_reg k a b : ℝ}
    {D : GaussGreenBundle d} {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsInverseScatteringSolution d θ_reg k a b D f g c ↔
      IsSmoothNeumannDomain θ_reg D ∧
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
        IsTotalScatteringSolution d k a b c v ∧
        ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
          scatteredWave d k v x θ = f x θ ∧
            complexNormalDeriv D (fun y ↦ scatteredWave d k v y θ) x = g x θ := by
  rfl

/-- Projection to domain smoothness from `IsInverseScatteringSolution`. -/
theorem IsInverseScatteringSolution.isSmoothNeumannDomain {d : ℕ} {θ_reg k a b : ℝ}
    {D : GaussGreenBundle d} {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsInverseScatteringSolution d θ_reg k a b D f g c) :
    IsSmoothNeumannDomain θ_reg D :=
  h.1

/-- Projection to the total scattering wave field from `IsInverseScatteringSolution`. -/
theorem IsInverseScatteringSolution.exists_solution {d : ℕ} {θ_reg k a b : ℝ}
    {D : GaussGreenBundle d} {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsInverseScatteringSolution d θ_reg k a b D f g c) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℂ,
      IsTotalScatteringSolution d k a b c v ∧
      ∀ θ ∈ Icc a b, ∀ x ∈ D.boundarySet,
        scatteredWave d k v x θ = f x θ ∧
          complexNormalDeriv D (fun y ↦ scatteredWave d k v y θ) x = g x θ :=
  h.2

/-! ### Born Perturbation Linearization -/

/-- **Born perturbation identity** (–): if $c(x) = 1 + \eta p(x)$ with
$\eta \ne 0$, $\Delta v(x) + k^2 c(x) v(x) = 0$, $\Delta v_0(x) + k^2 v_0(x) = 0$, and
$u(y) = (v(y) - v_0(y)) / \eta$ with $v, v_0 \in C^2$ at $x$, then
$\Delta u(x) + k^2 u(x) = -k^2 p(x) v(x)$. -/
theorem born_perturbation_helmholtz {d : ℕ} {k : ℝ} {η : ℂ}
    {c p v v₀ u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hη : η ≠ 0) (hc : c x = 1 + η * p x)
    (hv_diff : ContDiffAt ℝ 2 v x) (hv₀_diff : ContDiffAt ℝ 2 v₀ x)
    (hu : ∀ y, u y = (v y - v₀ y) / η)
    (hv : complexLaplacian v x + (k : ℂ) ^ 2 * c x * v x = 0)
    (hv₀ : complexLaplacian v₀ x + (k : ℂ) ^ 2 * v₀ x = 0) :
    complexLaplacian u x + (k : ℂ) ^ 2 * u x = -((k : ℂ) ^ 2) * p x * v x := by
  have hufun : u = fun y ↦ η⁻¹ * (v y - v₀ y) := by
    ext y
    rw [hu y, div_eq_inv_mul]
  have hlap_u : complexLaplacian u x = η⁻¹ * (complexLaplacian v x - complexLaplacian v₀ x) := by
    have hsub : (fun y ↦ v y - v₀ y) = v - v₀ := rfl
    rw [hufun, complexLaplacian_const_mul η⁻¹ (hv_diff.sub hv₀_diff), hsub,
      complexLaplacian_sub hv_diff hv₀_diff]
  have hlap_v : complexLaplacian v x = -((k : ℂ) ^ 2 * (1 + η * p x) * v x) := by
    rw [hc] at hv
    exact eq_neg_of_add_eq_zero_left hv
  have hlap_v₀ : complexLaplacian v₀ x = -((k : ℂ) ^ 2 * v₀ x) :=
    eq_neg_of_add_eq_zero_left hv₀
  rw [hlap_u, hlap_v, hlap_v₀, hu x]
  field_simp [hη]
  ring

/-- Real-parameter Born perturbation identity (–) for real perturbation
amplitude $\eta \ne 0$, dielectric $c(x) = 1 + \eta p(x)$, and $u(y) = (v(y) - v_0(y)) / \eta$. -/
theorem born_perturbation_helmholtz_real {d : ℕ} {k η : ℝ}
    {c p : EuclideanSpace ℝ (Fin d) → ℝ} {v v₀ u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hη : η ≠ 0) (hc : c x = 1 + η * p x)
    (hv_diff : ContDiffAt ℝ 2 v x) (hv₀_diff : ContDiffAt ℝ 2 v₀ x)
    (hu : ∀ y, u y = (v y - v₀ y) / (η : ℂ))
    (hv : complexLaplacian v x + (k : ℂ) ^ 2 * (c x : ℂ) * v x = 0)
    (hv₀ : complexLaplacian v₀ x + (k : ℂ) ^ 2 * v₀ x = 0) :
    complexLaplacian u x + (k : ℂ) ^ 2 * u x = -((k : ℂ) ^ 2) * (p x : ℂ) * v x := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hcc : (c x : ℂ) = 1 + (η : ℂ) * (p x : ℂ) := by exact_mod_cast hc
  exact born_perturbation_helmholtz (c := fun y ↦ (c y : ℂ)) (p := fun y ↦ (p y : ℂ))
    hηc hcc hv_diff hv₀_diff hu hv hv₀

/-- **Born right-hand-side limit**: as $\eta \to 0$, if $v(\eta) \to v_0$, then
$-k^2 p v(\eta) \to -k^2 p v_0$. -/
theorem tendsto_born_rhs_zero (k : ℝ) (p v₀ : ℂ) {v : ℝ → ℂ}
    (hv : Tendsto v (nhds 0) (nhds v₀)) :
    Tendsto (fun η : ℝ ↦ -((k : ℂ) ^ 2) * p * v η) (nhds 0)
      (nhds (-((k : ℂ) ^ 2) * p * v₀)) :=
  tendsto_const_nhds.mul hv

end IncidentAndScattering

end Papers.arxiv_2210_09112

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

public import PaperLib.Analysis.OrthogonalPolynomials.KlibanovBasis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2210_09112.HelmholtzScattering

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Elliptic Reduction, Klibanov--Galerkin System, and Source Reconstruction

Formalization of Section 3 (, lines 306--562) and the equivalent uninverted
elliptic system (, lines 735--746) of Loc H. Nguyen and Huong T. T. Vu,
*Reconstructing a space-dependent source term via the quasi-reversibility method*
(`LocNguyenR1.tex`, arXiv:2210.09112).

## Main declarations

* **Change of variables and second-order PDE**:
  * `Papers.arxiv_2210_09112.transformedWave`, `transformedWave_def`, `transformedWave_apply`,
    `eq_neg_sq_mul_mul_iff_eq_transformedWave`, `contDiffAt_transformedWave`: auxiliary wave
    $w(x, \theta) = -u(x, \theta) / (k^2 u_0(x, \theta))$.
  * `Papers.arxiv_2210_09112.complexLaplacian_mul`, `complexLaplacian_transformed_eq`: product
    rule $\Delta(w u_0) = w \Delta u_0 + u_0 \Delta w + 2 \nabla w \cdot \nabla u_0$ and its
    specialization to $u = -k^2 w u_0$.
  * `Papers.arxiv_2210_09112.transformedWaveOp`, `transformedWaveOp_def`,
    `transformedWaveOp_apply`, `transformedWaveOp_eq_source`: second-order linear elliptic
    operator $\mathcal{L}_w(w)(x, \theta) = p(x)$.
* **Source elimination**:
  * `Papers.arxiv_2210_09112.thetaEliminatedOp`, `thetaEliminatedOp_def`,
    `thetaEliminatedOp_apply`, `thetaEliminatedOp_eq_zero`: third-order $\theta$-differentiated
    PDE eliminating the unknown space-dependent source $p(x)$.
* **Klibanov basis and derivative matrix**:
  * `Papers.arxiv_2210_09112.klibanovDerivEntry_eq_ite_of_le`,
    `det_klibanovDerivMatrix_eq_one_and_isUnit`: lower-triangular vanishing with unit diagonal
    ($s_{mn} = \delta_{mn}$ for $n \le m$) and unit determinant / invertibility of $S$.
* **Fourier truncation, Galerkin system, and boundary data (--,
  )**:
  * `Papers.arxiv_2210_09112.fourierCoeffKlibanov`, `fourierTruncKlibanov`,
    `truncationResidualSup`: Fourier coefficients $w_n(x)$, $N$-term Klibanov truncation, and
    supremum residual $\varphi(N)$.
  * `Papers.arxiv_2210_09112.galerkinZeroOrderCoeff`, `galerkinFirstOrderCoeff`,
    `galerkin_projection_eq`: Galerkin projection of the truncated PDE onto $\Psi_m$.
  * `Papers.arxiv_2210_09112.boundaryDirichletFourier`, `boundaryNeumannFourier`,
    `complexNormalDeriv_transformedWave`, `uninvertedEllipticSystemOp`,
    `invertedEllipticSystemOp`, `ellipticSystem_equiv_inv`: Cauchy boundary projections $(F, G)$
    and equivalence between $S\Delta W + A W + \mathbf{B}\cdot\nabla W = 0$ and
    $\Delta W + S^{-1}A W + S^{-1}\mathbf{B}\cdot\nabla W = 0$.
* **Algorithm 1 reconstruction formula**:
  * `Papers.arxiv_2210_09112.reconstructSourceAvg`, `reconstructSourceAlg1`,
    `reconstructSourceAvg_eq_of_transformedWaveOp_eq`,
    `reconstructSourceAlg1_eq_neg_reconstructSourceAvg`.

## Formalization Notes

* **Sign in Step 4 of Algorithm 1 (, lines 546--553)**: Step 4 writes
  $p^{\mathrm{comp}}(\mathbf{x}) = \frac{-1}{\overline{\theta} - \underline{\theta}}
  \int_{\underline{\theta}}^{\overline{\theta}} [\Delta w^{\mathrm{comp}} + \dots]\,d\theta$,
  whereas  (lines 343--346) gives $[\Delta w + \dots] = +p(\mathbf{x})$. Both the
  positive average `reconstructSourceAvg` (which recovers $+p(\mathbf{x})$) and the literal
  Algorithm 1 expression `reconstructSourceAlg1` (which equals `-reconstructSourceAvg`) are
  formalized.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Laplacian Matrix Topology

namespace Papers.arxiv_2210_09112

/-! ### Change of Variables and Complex Laplacian Product Rule -/

section TransformedWave

variable {d : ℕ}

/-- Auxiliary field $w(x, \theta) = -u(x, \theta) / (k^2 u_0(x, \theta))$. -/
def transformedWave (k : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℂ :=
  -(u x θ / ((k : ℂ) ^ 2 * u₀ x θ))

/-- Function-level unfolding of `transformedWave`. -/
theorem transformedWave_def (k : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    transformedWave k u₀ u = fun x θ ↦ -(u x θ / ((k : ℂ) ^ 2 * u₀ x θ)) := by
  rfl

/-- Pointwise evaluation of `transformedWave`. -/
@[simp, grind =] theorem transformedWave_apply (k : ℝ) (u₀ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    transformedWave k u₀ u x θ = -(u x θ / ((k : ℂ) ^ 2 * u₀ x θ)) := by
  rfl

/-- Equivalence between $u(x, \theta) = -k^2 w(x, \theta) u_0(x, \theta)$ and
$w(x, \theta) = -u(x, \theta) / (k^2 u_0(x, \theta))$ for $k \ne 0$ and
$u_0(x, \theta) \ne 0$. -/
theorem eq_neg_sq_mul_mul_iff_eq_transformedWave {k : ℝ} (hk : (k : ℂ) ≠ 0)
    {u₀ u w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hu₀ : u₀ x θ ≠ 0) :
    u x θ = -((k : ℂ) ^ 2) * w x θ * u₀ x θ ↔ w x θ = transformedWave k u₀ u x θ := by
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rw [transformedWave_apply]
  constructor
  · intro hu; rw [hu]; field_simp [hk2, hu₀]
  · intro hw; rw [hw]; field_simp [hk2, hu₀]

/-- Spatial $C^2$ regularity of `transformedWave k u₀ u · θ` at $x$ when $u(\cdot, \theta)$ and
$u_0(\cdot, \theta)$ are $C^2$ at $x$ and $u_0(x, \theta) \ne 0$. -/
theorem contDiffAt_transformedWave {k : ℝ} {u₀ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun y ↦ u y θ) x) (hu₀ : ContDiffAt ℝ 2 (fun y ↦ u₀ y θ) x)
    (hk : (k : ℂ) ≠ 0) (hu₀_ne : u₀ x θ ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ transformedWave k u₀ u y θ) x := by
  have hden : ((k : ℂ) ^ 2 * u₀ x θ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hk) hu₀_ne
  have hden_cd : ContDiffAt ℝ 2 (fun y ↦ (k : ℂ) ^ 2 * u₀ y θ) x :=
    contDiffAt_const.mul hu₀
  have heq : (fun y ↦ transformedWave k u₀ u y θ) =
      fun y ↦ -(u y θ * ((k : ℂ) ^ 2 * u₀ y θ)⁻¹) := by
    ext y; rw [transformedWave_apply, div_eq_mul_inv]
  rw [heq]
  exact (hu.mul (hden_cd.inv hden)).neg

private lemma inner_gradient_eq_sum (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ f x, ∇ g x⟫_ℝ =
      ∑ i : Fin d, WithLp.ofLp (gradient f x) i * WithLp.ofLp (gradient g x) i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Product rule for `complexLaplacian` at a point where both factors are $C^2$:
$\Delta(w u_0)(x) = w(x) \Delta u_0(x) + u_0(x) \Delta w(x) + 2 \nabla w(x) \cdot \nabla u_0(x)$. -/
theorem complexLaplacian_mul {w u₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : ContDiffAt ℝ 2 w x) (hu₀ : ContDiffAt ℝ 2 u₀ x) :
    complexLaplacian (fun y ↦ w y * u₀ y) x =
      w x * complexLaplacian u₀ x + u₀ x * complexLaplacian w x +
        2 * ∑ i : Fin d, complexGradient w x i * complexGradient u₀ x i := by
  have hwr : ContDiffAt ℝ 2 (fun y ↦ (w y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hw
  have hwi : ContDiffAt ℝ 2 (fun y ↦ (w y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hw
  have hur : ContDiffAt ℝ 2 (fun y ↦ (u₀ y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hu₀
  have hui : ContDiffAt ℝ 2 (fun y ↦ (u₀ y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hu₀
  have hre_fn : (fun y ↦ (w y * u₀ y).re) =
      (fun y ↦ (w y).re * (u₀ y).re) - (fun y ↦ (w y).im * (u₀ y).im) := by
    ext y; simp [Complex.mul_re]
  have him_fn : (fun y ↦ (w y * u₀ y).im) =
      (fun y ↦ (w y).re * (u₀ y).im) + (fun y ↦ (w y).im * (u₀ y).re) := by
    ext y; simp [Complex.mul_im]
  have hre_lap : Δ (fun y ↦ (w y * u₀ y).re) x =
      ((w x).re * Δ (fun y ↦ (u₀ y).re) x +
        2 * ⟪∇ (fun y ↦ (w y).re) x, ∇ (fun y ↦ (u₀ y).re) x⟫_ℝ +
        (u₀ x).re * Δ (fun y ↦ (w y).re) x) -
      ((w x).im * Δ (fun y ↦ (u₀ y).im) x +
        2 * ⟪∇ (fun y ↦ (w y).im) x, ∇ (fun y ↦ (u₀ y).im) x⟫_ℝ +
        (u₀ x).im * Δ (fun y ↦ (w y).im) x) := by
    rw [hre_fn, (hwr.mul hur).laplacian_sub (hwi.mul hui)]
    change Δ (fun y ↦ (w y).re * (u₀ y).re) x - Δ (fun y ↦ (w y).im * (u₀ y).im) x = _
    rw [hwr.laplacian_fun_mul hur, hwi.laplacian_fun_mul hui]
  have him_lap : Δ (fun y ↦ (w y * u₀ y).im) x =
      ((w x).re * Δ (fun y ↦ (u₀ y).im) x +
        2 * ⟪∇ (fun y ↦ (w y).re) x, ∇ (fun y ↦ (u₀ y).im) x⟫_ℝ +
        (u₀ x).im * Δ (fun y ↦ (w y).re) x) +
      ((w x).im * Δ (fun y ↦ (u₀ y).re) x +
        2 * ⟪∇ (fun y ↦ (w y).im) x, ∇ (fun y ↦ (u₀ y).re) x⟫_ℝ +
        (u₀ x).re * Δ (fun y ↦ (w y).im) x) := by
    rw [him_fn, (hwr.mul hui).laplacian_add (hwi.mul hur)]
    change Δ (fun y ↦ (w y).re * (u₀ y).im) x + Δ (fun y ↦ (w y).im * (u₀ y).re) x = _
    rw [hwr.laplacian_fun_mul hui, hwi.laplacian_fun_mul hur]
  have h2re : (2 : ℂ).re = 2 := by norm_num
  have h2im : (2 : ℂ).im = 0 := by norm_num
  apply Complex.ext
  · rw [re_complexLaplacian, hre_lap, inner_gradient_eq_sum, inner_gradient_eq_sum]
    simp only [add_re, re_complexLaplacian, im_complexLaplacian, Complex.re_sum,
      Finset.mul_sum, mul_re, re_complexGradient, im_complexGradient, h2re, h2im,
      zero_mul, sub_zero, mul_sub, Finset.sum_sub_distrib]
    ring
  · rw [im_complexLaplacian, him_lap, inner_gradient_eq_sum, inner_gradient_eq_sum]
    simp only [add_im, re_complexLaplacian, im_complexLaplacian, Complex.im_sum,
      Finset.mul_sum, mul_im, mul_re, re_complexGradient, im_complexGradient, h2re, h2im,
      zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
    ring

/-- Expansion of $\Delta u(x)$ for $u(y) = -k^2 w(y) u_0(y)$. -/
theorem complexLaplacian_transformed_eq (k : ℝ) {u₀ u w : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : ContDiffAt ℝ 2 w x) (hu₀ : ContDiffAt ℝ 2 u₀ x)
    (hu_eq : ∀ y, u y = -((k : ℂ) ^ 2) * w y * u₀ y) :
    complexLaplacian u x =
      -((k : ℂ) ^ 2) *
        (w x * complexLaplacian u₀ x + u₀ x * complexLaplacian w x +
          2 * ∑ i : Fin d, complexGradient w x i * complexGradient u₀ x i) := by
  have hu_fun : u = fun y ↦ -((k : ℂ) ^ 2) * (w y * u₀ y) := by
    ext y; rw [hu_eq y]; ring
  rw [hu_fun, complexLaplacian_const_mul (-((k : ℂ) ^ 2)) (hw.mul hu₀),
    complexLaplacian_mul hw hu₀]

end TransformedWave

/-! ### Second-Order Elliptic PDE and Source Elimination -/

section SecondOrderAndElimination

variable {d : ℕ}

/-- Second-order linear differential operator acting on $w(x, \theta)$:
$\mathcal{L}_w(w)(x, \theta) = \Delta w(x, \theta) + (\Delta u_0 / u_0 + k^2 c_0(x)) w(x, \theta)
+ 2 \nabla w(x, \theta) \cdot (\nabla u_0 / u_0)$. -/
def transformedWaveOp (k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℂ :=
  complexLaplacian (fun y ↦ w y θ) x +
    (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) * w x θ +
    2 * ∑ i : Fin d,
      complexGradient (fun y ↦ w y θ) x i * (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ)

/-- Function-level unfolding of `transformedWaveOp`. -/
theorem transformedWaveOp_def (k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    transformedWaveOp k c₀ u₀ w = fun x θ ↦
      complexLaplacian (fun y ↦ w y θ) x +
        (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) * w x θ +
        2 * ∑ i : Fin d,
          complexGradient (fun y ↦ w y θ) x i *
            (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) := by
  rfl

/-- Pointwise evaluation of `transformedWaveOp`. -/
@[grind =] theorem transformedWaveOp_apply (k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    transformedWaveOp k c₀ u₀ w x θ =
      complexLaplacian (fun y ↦ w y θ) x +
        (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) * w x θ +
        2 * ∑ i : Fin d,
          complexGradient (fun y ↦ w y θ) x i *
            (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) := by
  rfl

/-- Derivation of the second-order PDE  for $w$: if $u$ satisfies the Helmholtz
source equation at $(x, \theta)$ and $u(y, \theta) = -k^2 w(y, \theta) u_0(y, \theta)$ with
$k \ne 0$ and $u_0(x, \theta) \ne 0$, then $\mathcal{L}_w(w)(x, \theta) = p(x)$. -/
theorem transformedWaveOp_eq_source {k : ℝ} (hk : (k : ℂ) ≠ 0)
    {c₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u₀ u w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hu₀_ne : u₀ x θ ≠ 0)
    (hw : ContDiffAt ℝ 2 (fun y ↦ w y θ) x) (hu₀ : ContDiffAt ℝ 2 (fun y ↦ u₀ y θ) x)
    (hu_eq : ∀ y, u y θ = -((k : ℂ) ^ 2) * w y θ * u₀ y θ)
    (hhelm : complexLaplacian (fun y ↦ u y θ) x + ((k : ℂ) ^ 2 * (c₀ x : ℂ)) * u x θ =
      -((k : ℂ) ^ 2) * p x * u₀ x θ) :
    transformedWaveOp k c₀ u₀ w x θ = p x := by
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hlap := complexLaplacian_transformed_eq k hw hu₀ hu_eq
  rw [hlap, hu_eq x] at hhelm
  rw [transformedWaveOp_apply]
  have hdiv := congrArg (· / (-((k : ℂ) ^ 2) * u₀ x θ)) hhelm
  have hsum :
      (-((k : ℂ) ^ 2) *
        (2 * ∑ i : Fin d,
          complexGradient (fun y ↦ w y θ) x i * complexGradient (fun y ↦ u₀ y θ) x i)) /
        (-((k : ℂ) ^ 2) * u₀ x θ) =
      2 * ∑ i : Fin d,
        complexGradient (fun y ↦ w y θ) x i * (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) := by
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hk2, hu₀_ne]
  have hlhs :
      (-((k : ℂ) ^ 2) *
          (w x θ * complexLaplacian (fun y ↦ u₀ y θ) x +
            u₀ x θ * complexLaplacian (fun y ↦ w y θ) x +
            2 * ∑ i : Fin d,
              complexGradient (fun y ↦ w y θ) x i * complexGradient (fun y ↦ u₀ y θ) x i) +
        (k : ℂ) ^ 2 * (c₀ x : ℂ) * (-((k : ℂ) ^ 2) * w x θ * u₀ x θ)) /
      (-((k : ℂ) ^ 2) * u₀ x θ) =
      complexLaplacian (fun y ↦ w y θ) x +
        (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) * w x θ +
        2 * ∑ i : Fin d,
          complexGradient (fun y ↦ w y θ) x i *
            (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) := by
    rw [← hsum]
    field_simp [hk2, hu₀_ne]
    ring
  have hrhs : (-((k : ℂ) ^ 2) * p x * u₀ x θ) / (-((k : ℂ) ^ 2) * u₀ x θ) = p x := by
    field_simp [hk2, hu₀_ne]
  rw [← hlhs, hdiv, hrhs]

/-- Third-order $\theta$-differentiated PDE operator obtained by differentiating
 with respect to $\theta$ to eliminate the source $p(x)$. -/
def thetaEliminatedOp (k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℂ :=
  complexLaplacian (fun y ↦ deriv (fun t ↦ w y t) θ) x +
    deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
        (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ * w x θ +
    (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) *
      deriv (fun t ↦ w x t) θ +
    2 * ∑ i : Fin d,
      complexGradient (fun y ↦ deriv (fun t ↦ w y t) θ) x i *
        (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) +
    2 * ∑ i : Fin d,
      complexGradient (fun y ↦ w y θ) x i *
        deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ

/-- Function-level unfolding of `thetaEliminatedOp`. -/
theorem thetaEliminatedOp_def (k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    thetaEliminatedOp k c₀ u₀ w = fun x θ ↦
      complexLaplacian (fun y ↦ deriv (fun t ↦ w y t) θ) x +
        deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
            (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ * w x θ +
        (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) *
          deriv (fun t ↦ w x t) θ +
        2 * ∑ i : Fin d,
          complexGradient (fun y ↦ deriv (fun t ↦ w y t) θ) x i *
            (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) +
        2 * ∑ i : Fin d,
          complexGradient (fun y ↦ w y θ) x i *
            deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ := by
  rfl

/-- Pointwise evaluation of `thetaEliminatedOp`. -/
@[grind =] theorem thetaEliminatedOp_apply (k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    thetaEliminatedOp k c₀ u₀ w x θ =
      complexLaplacian (fun y ↦ deriv (fun t ↦ w y t) θ) x +
        deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
            (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ * w x θ +
        (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) *
          deriv (fun t ↦ w x t) θ +
        2 * ∑ i : Fin d,
          complexGradient (fun y ↦ deriv (fun t ↦ w y t) θ) x i *
            (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) +
        2 * ∑ i : Fin d,
          complexGradient (fun y ↦ w y θ) x i *
            deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ := by
  rfl

private lemma hasDerivAt_fderiv_real_uncurry {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, θ)) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ fderiv ℝ (fun y ↦ f y t) x v)
      (fderiv ℝ (fun y ↦ deriv (fun t ↦ f y t) θ) x v) θ := by
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := Function.uncurry f
  have hF1 : ContDiffAt ℝ 1 (fderiv ℝ F) (x, θ) := hf.fderiv_right (m := 1) le_rfl
  have hd_F' : DifferentiableAt ℝ (fderiv ℝ F) (x, θ) := hF1.differentiableAt one_ne_zero
  have hF_nhds : ∀ᶠ p in 𝓝 (x, θ), ContDiffAt ℝ 2 F p := hf.eventually (by simp)
  have hslice_t : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, (1 : ℝ)) θ :=
    (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  have hd_left : HasDerivAt (fun t ↦ fderiv ℝ F (x, t) (v, 0))
      (fderiv ℝ (fderiv ℝ F) (x, θ) (0, 1) (v, 0)) θ := by
    have hcomp := (hd_F'.hasFDerivAt.comp_hasDerivAt θ hslice_t).clm_apply
      (hasDerivAt_const θ (v, (0 : ℝ)))
    simpa using hcomp
  have h_ev_t : (fun t ↦ fderiv ℝ (fun y ↦ f y t) x v) =ᶠ[𝓝 θ]
      fun t ↦ fderiv ℝ F (x, t) (v, 0) := by
    filter_upwards [hslice_t.continuousAt.tendsto.eventually hF_nhds] with t ht
    have hFt : DifferentiableAt ℝ F (x, t) := ht.differentiableAt two_ne_zero
    have hinl : HasFDerivAt (fun y ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hcomp : HasFDerivAt (F ∘ fun y ↦ (y, t))
        ((fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) x :=
      hFt.hasFDerivAt.comp x hinl
    change (fderiv ℝ (F ∘ fun y ↦ (y, t)) x) v = fderiv ℝ F (x, t) (v, 0)
    rw [hcomp.fderiv]
    simp
  have hslice_x : ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun z ↦ (z, θ)) (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) y :=
    fun y ↦ (hasFDerivAt_id y).prodMk (hasFDerivAt_const θ y)
  have h_ev_x : (fun y ↦ deriv (fun t ↦ f y t) θ) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ F (y, θ) (0, 1) := by
    filter_upwards [(hslice_x x).continuousAt.tendsto.eventually hF_nhds] with y hy
    have hFy : DifferentiableAt ℝ F (y, θ) := hy.differentiableAt two_ne_zero
    have hinr : HasDerivAt (fun t : ℝ ↦ (y, t)) (0, (1 : ℝ)) θ :=
      (hasDerivAt_const θ y).prodMk (hasDerivAt_id θ)
    exact (hFy.hasFDerivAt.comp_hasDerivAt θ hinr).deriv
  have hd_right := (hd_F'.hasFDerivAt.comp x (hslice_x x)).clm_apply
    (hasFDerivAt_const ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) x)
  change HasFDerivAt (fun y ↦ fderiv ℝ F (y, θ) (0, 1)) _ x at hd_right
  have hsymm : fderiv ℝ (fderiv ℝ F) (x, θ) (0, 1) (v, 0) =
      fderiv ℝ (fun y ↦ deriv (fun t ↦ f y t) θ) x v := by
    rw [h_ev_x.fderiv_eq, hd_right.fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_comp,
      zero_apply, Function.comp_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.inl_apply]
    exact (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (v, 0)
  exact hsymm ▸ hd_left.congr_of_eventuallyEq h_ev_t

private lemma hasDerivAt_laplacian_real_uncurry {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (x, θ)) :
    HasDerivAt (fun t ↦ Δ (fun y ↦ f y t) x) (Δ (fun y ↦ deriv (fun t ↦ f y t) θ) x) θ := by
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := Function.uncurry f
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hF_nhds : ∀ᶠ p in 𝓝 (x, θ), ContDiffAt ℝ 3 F p := hf.eventually (by simp)
  have hF' : ContDiffAt ℝ 2 (fderiv ℝ F) (x, θ) := hf.fderiv_right (m := 2) (by norm_num)
  let g : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun i y t ↦ fderiv ℝ F (y, t) (b i, 0)
  have hg_cd : ∀ i, ContDiffAt ℝ 2 (Function.uncurry (g i)) (x, θ) :=
    fun i ↦ hF'.clm_apply contDiffAt_const
  have h_term : ∀ i,
      HasDerivAt (fun t ↦ fderiv ℝ (fun y ↦ g i y t) x (b i))
        (fderiv ℝ (fun y ↦ deriv (fun t ↦ g i y t) θ) x (b i)) θ :=
    fun i ↦ hasDerivAt_fderiv_real_uncurry (hg_cd i) (b i)
  have h_lap_t : (fun t ↦ Δ (fun y ↦ f y t) x) =ᶠ[𝓝 θ]
      fun t ↦ ∑ i, fderiv ℝ (fun y ↦ g i y t) x (b i) := by
    have hslice_t : ContinuousAt (fun t : ℝ ↦ (x, t)) θ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hslice_t.tendsto.eventually hF_nhds] with t ht
    have hslice_x : ContinuousAt (fun y ↦ (y, t)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hy_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 F (y, t) :=
      hslice_x.tendsto.eventually (ht.eventually (by simp))
    have hft : ContDiffAt ℝ 3 (fun y ↦ f y t) x :=
      ht.comp x ((contDiffAt_id (x := x)).prodMk contDiffAt_const)
    have hft' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ f y t)) x :=
      (hft.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hft']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy_eq : (fun y ↦ fderiv ℝ (fun z ↦ f z t) y (b i)) =ᶠ[𝓝 x] fun y ↦ g i y t := by
      filter_upwards [hy_nhds] with y hy
      have hFy : DifferentiableAt ℝ F (y, t) := hy.differentiableAt (by norm_num)
      have hinl : HasFDerivAt (fun z ↦ (z, t))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
      change (fderiv ℝ (F ∘ fun z ↦ (z, t)) y) (b i) = g i y t
      rw [(hFy.hasFDerivAt.comp y hinl).fderiv]
      simp [g]
    rw [hy_eq.fderiv_eq]
  have h_lap_θ : Δ (fun y ↦ deriv (fun t ↦ f y t) θ) x =
      ∑ i, fderiv ℝ (fun y ↦ deriv (fun t ↦ g i y t) θ) x (b i) := by
    have hslice_x : ContinuousAt (fun y ↦ (y, θ)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hy_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 F (y, θ) :=
      hslice_x.tendsto.eventually hF_nhds
    have hderiv_cd : ContDiffAt ℝ 2 (fun y ↦ deriv (fun t ↦ f y t) θ) x := by
      have h_eq : (fun y ↦ deriv (fun t ↦ f y t) θ) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ F (y, θ) (0, 1) := by
        filter_upwards [hy_nhds] with y hy
        have hFy : DifferentiableAt ℝ F (y, θ) := hy.differentiableAt (by norm_num)
        have hinr : HasDerivAt (fun t : ℝ ↦ (y, t)) (0, (1 : ℝ)) θ :=
          (hasDerivAt_const θ y).prodMk (hasDerivAt_id θ)
        exact (hFy.hasFDerivAt.comp_hasDerivAt θ hinr).deriv
      have hcomp_cd : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ F (y, θ) (0, 1)) x :=
        (hF'.clm_apply contDiffAt_const).comp x
          ((contDiffAt_id (x := x)).prodMk contDiffAt_const)
      exact hcomp_cd.congr_of_eventuallyEq h_eq
    have hderiv_d' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ deriv (fun t ↦ f y t) θ)) x :=
      (hderiv_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hderiv_d']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy_eq : (fun y ↦ fderiv ℝ (fun z ↦ deriv (fun t ↦ f z t) θ) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun t ↦ g i y t) θ := by
      filter_upwards [hy_nhds] with y hy
      have hy2 : ContDiffAt ℝ 2 (Function.uncurry f) (y, θ) := hy.of_le (by norm_num)
      have hd1 := (hasDerivAt_fderiv_real_uncurry hy2 (b i)).deriv
      have hd2 : deriv (fun t ↦ fderiv ℝ (fun z ↦ f z t) y (b i)) θ =
          deriv (fun t ↦ g i y t) θ := by
        refine Filter.EventuallyEq.deriv_eq ?_
        have hslice_t : ContinuousAt (fun t : ℝ ↦ (y, t)) θ :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hslice_t.tendsto.eventually (hy.eventually (by simp))] with t ht
        have hFt : DifferentiableAt ℝ F (y, t) := ht.differentiableAt (by norm_num)
        have hinl : HasFDerivAt (fun z ↦ (z, t))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) y :=
          (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
        change (fderiv ℝ (F ∘ fun z ↦ (z, t)) y) (b i) = g i y t
        rw [(hFt.hasFDerivAt.comp y hinl).fderiv]
        simp [g]
      rw [← hd1, hd2]
    rw [hy_eq.fderiv_eq]
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ i, fderiv ℝ (fun y ↦ g i y t) x (b i))
      (∑ i, fderiv ℝ (fun y ↦ deriv (fun t ↦ g i y t) θ) x (b i)) θ := by
    have hraw := HasDerivAt.sum (u := Finset.univ) (𝕜 := ℝ) (F := ℝ) fun i _ ↦ h_term i
    convert hraw using 1
    ext t; simp
  rw [h_lap_θ]
  exact hsum_deriv.congr_of_eventuallyEq h_lap_t

private lemma gradient_eq_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    gradient f x = gradient g x := by
  ext i
  simp [gradient_apply_eq_fderiv, h.fderiv_eq]

private lemma laplacian_eq_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    Δ f x = Δ g x := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g :=
    h.eventuallyEq_nhds.mono fun y hy ↦ hy.fderiv_eq
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, h1.fderiv_eq]

private lemma hasDerivAt_complexGradient {w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hw : ContDiffAt ℝ 2 (Function.uncurry w) (x, θ)) (i : Fin d) :
    HasDerivAt (fun t ↦ complexGradient (fun y ↦ w y t) x i)
      (complexGradient (fun y ↦ deriv (fun t ↦ w y t) θ) x i) θ := by
  have hre : ContDiffAt ℝ 2 (Function.uncurry fun y t ↦ (w y t).re) (x, θ) :=
    Complex.reCLM.contDiff.contDiffAt.comp (x, θ) hw
  have him : ContDiffAt ℝ 2 (Function.uncurry fun y t ↦ (w y t).im) (x, θ) :=
    Complex.imCLM.contDiff.contDiffAt.comp (x, θ) hw
  have hw_nhds : ∀ᶠ p in 𝓝 (x, θ), ContDiffAt ℝ 2 (Function.uncurry w) p :=
    hw.eventually (by simp)
  have hx_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (Function.uncurry w) (y, θ) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hw_nhds
  have hre_ev : (fun y ↦ (deriv (fun t ↦ w y t) θ).re) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun t ↦ (w y t).re) θ := by
    filter_upwards [hx_nhds] with y hy
    have hy_slice : ContDiffAt ℝ 2 (fun t ↦ w y t) θ :=
      hy.comp θ (contDiffAt_const.prodMk (contDiffAt_id (x := θ)))
    have hdw : HasDerivAt (fun t ↦ w y t) (deriv (fun t ↦ w y t) θ) θ :=
      (hy_slice.differentiableAt two_ne_zero).hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hdw).deriv.symm
  have him_ev : (fun y ↦ (deriv (fun t ↦ w y t) θ).im) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun t ↦ (w y t).im) θ := by
    filter_upwards [hx_nhds] with y hy
    have hy_slice : ContDiffAt ℝ 2 (fun t ↦ w y t) θ :=
      hy.comp θ (contDiffAt_const.prodMk (contDiffAt_id (x := θ)))
    have hdw : HasDerivAt (fun t ↦ w y t) (deriv (fun t ↦ w y t) θ) θ :=
      (hy_slice.differentiableAt two_ne_zero).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hdw).deriv.symm
  have hd_re : HasDerivAt (fun t ↦ (WithLp.ofLp (gradient (fun y ↦ (w y t).re) x) i : ℂ))
      (WithLp.ofLp (gradient (fun y ↦ deriv (fun t ↦ (w y t).re) θ) x) i : ℂ) θ := by
    have h1 := hasDerivAt_fderiv_real_uncurry hre (EuclideanSpace.single i 1)
    simpa [gradient_apply_eq_fderiv] using h1.ofReal_comp
  have hd_im : HasDerivAt (fun t ↦ (WithLp.ofLp (gradient (fun y ↦ (w y t).im) x) i : ℂ))
      (WithLp.ofLp (gradient (fun y ↦ deriv (fun t ↦ (w y t).im) θ) x) i : ℂ) θ := by
    have h1 := hasDerivAt_fderiv_real_uncurry him (EuclideanSpace.single i 1)
    simpa [gradient_apply_eq_fderiv] using h1.ofReal_comp
  rw [complexGradient_apply, gradient_eq_of_eventuallyEq hre_ev,
    gradient_eq_of_eventuallyEq him_ev]
  have hsum := hd_re.add (hd_im.const_mul Complex.I)
  convert hsum using 1
  ext t
  exact complexGradient_apply (fun y ↦ w y t) x i

private lemma hasDerivAt_complexLaplacian {w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) (x, θ)) :
    HasDerivAt (fun t ↦ complexLaplacian (fun y ↦ w y t) x)
      (complexLaplacian (fun y ↦ deriv (fun t ↦ w y t) θ) x) θ := by
  have hre : ContDiffAt ℝ 3 (Function.uncurry fun y t ↦ (w y t).re) (x, θ) :=
    Complex.reCLM.contDiff.contDiffAt.comp (x, θ) hw
  have him : ContDiffAt ℝ 3 (Function.uncurry fun y t ↦ (w y t).im) (x, θ) :=
    Complex.imCLM.contDiff.contDiffAt.comp (x, θ) hw
  have hw_nhds : ∀ᶠ p in 𝓝 (x, θ), ContDiffAt ℝ 3 (Function.uncurry w) p :=
    hw.eventually (by simp)
  have hx_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 (Function.uncurry w) (y, θ) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hw_nhds
  have hre_ev : (fun y ↦ (deriv (fun t ↦ w y t) θ).re) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun t ↦ (w y t).re) θ := by
    filter_upwards [hx_nhds] with y hy
    have hy_slice : ContDiffAt ℝ 3 (fun t ↦ w y t) θ :=
      hy.comp θ (contDiffAt_const.prodMk (contDiffAt_id (x := θ)))
    have hdw : HasDerivAt (fun t ↦ w y t) (deriv (fun t ↦ w y t) θ) θ :=
      (hy_slice.differentiableAt (by norm_num)).hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hdw).deriv.symm
  have him_ev : (fun y ↦ (deriv (fun t ↦ w y t) θ).im) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun t ↦ (w y t).im) θ := by
    filter_upwards [hx_nhds] with y hy
    have hy_slice : ContDiffAt ℝ 3 (fun t ↦ w y t) θ :=
      hy.comp θ (contDiffAt_const.prodMk (contDiffAt_id (x := θ)))
    have hdw : HasDerivAt (fun t ↦ w y t) (deriv (fun t ↦ w y t) θ) θ :=
      (hy_slice.differentiableAt (by norm_num)).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hdw).deriv.symm
  have hd_re : HasDerivAt (fun t ↦ (Δ (fun y ↦ (w y t).re) x : ℂ))
      (Δ (fun y ↦ deriv (fun t ↦ (w y t).re) θ) x : ℂ) θ :=
    (hasDerivAt_laplacian_real_uncurry hre).ofReal_comp
  have hd_im : HasDerivAt (fun t ↦ (Δ (fun y ↦ (w y t).im) x : ℂ))
      (Δ (fun y ↦ deriv (fun t ↦ (w y t).im) θ) x : ℂ) θ :=
    (hasDerivAt_laplacian_real_uncurry him).ofReal_comp
  rw [complexLaplacian_apply, laplacian_eq_of_eventuallyEq hre_ev,
    laplacian_eq_of_eventuallyEq him_ev]
  have hsum := hd_re.add (hd_im.const_mul Complex.I)
  convert hsum using 1
  ext t
  exact complexLaplacian_apply (fun y ↦ w y t) x

/-- Source elimination theorem: differentiating the $\theta$-independent identity
$\mathcal{L}_w(w)(x, \theta) = p(x)$ with respect to $\theta$ at a point where
$w$ and $u_0$ are jointly $C^3$ and $u_0(x, \theta) \ne 0$ yields the third-order PDE
$\mathcal{T}_w(w)(x, \theta) = 0$. -/
theorem thetaEliminatedOp_eq_zero {k : ℝ} {c₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {p : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) (x, θ))
    (hu₀ : ContDiffAt ℝ 3 (Function.uncurry u₀) (x, θ))
    (hu₀_ne : u₀ x θ ≠ 0)
    (hp : ∀ᶠ t in 𝓝 θ, transformedWaveOp k c₀ u₀ w x t = p x) :
    thetaEliminatedOp k c₀ u₀ w x θ = 0 := by
  have hw2 : ContDiffAt ℝ 2 (Function.uncurry w) (x, θ) := hw.of_le (by norm_num)
  have hu₀2 : ContDiffAt ℝ 2 (Function.uncurry u₀) (x, θ) := hu₀.of_le (by norm_num)
  have hwt : HasDerivAt (fun t ↦ w x t) (deriv (fun t ↦ w x t) θ) θ :=
    ((hw.comp θ (contDiffAt_const.prodMk (contDiffAt_id (x := θ)))).differentiableAt
      (by norm_num)).hasDerivAt
  have hu₀t : DifferentiableAt ℝ (fun t ↦ u₀ x t) θ :=
    (hu₀.comp θ (contDiffAt_const.prodMk (contDiffAt_id (x := θ)))).differentiableAt
      (by norm_num)
  have hΔw : HasDerivAt (fun t ↦ complexLaplacian (fun y ↦ w y t) x)
      (complexLaplacian (fun y ↦ deriv (fun t ↦ w y t) θ) x) θ :=
    hasDerivAt_complexLaplacian hw
  have hΔu₀ : DifferentiableAt ℝ (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x) θ :=
    (hasDerivAt_complexLaplacian hu₀).differentiableAt
  have hcoeff0 : HasDerivAt
      (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t + (k : ℂ) ^ 2 * (c₀ x : ℂ))
      (deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
        (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ) θ :=
    ((hΔu₀.div hu₀t hu₀_ne).add (differentiableAt_const _)).hasDerivAt
  have hsum : HasDerivAt
      (fun t ↦ ∑ i : Fin d,
        complexGradient (fun y ↦ w y t) x i * (complexGradient (fun y ↦ u₀ y t) x i / u₀ x t))
      (∑ i : Fin d,
        (complexGradient (fun y ↦ deriv (fun t ↦ w y t) θ) x i *
            (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) +
          complexGradient (fun y ↦ w y θ) x i *
            deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ)) θ := by
    have hraw := HasDerivAt.sum (u := (Finset.univ : Finset (Fin d))) (𝕜 := ℝ) (F := ℂ)
      fun i _ ↦ by
        have hgi_w := hasDerivAt_complexGradient hw2 i
        have hgi_u₀ : DifferentiableAt ℝ (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i) θ :=
          (hasDerivAt_complexGradient hu₀2 i).differentiableAt
        have hgi_q : HasDerivAt (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t)
            (deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ) θ :=
          (hgi_u₀.div hu₀t hu₀_ne).hasDerivAt
        exact hgi_w.mul hgi_q
    convert hraw using 1
    ext t; simp
  have htot : HasDerivAt (fun t ↦ transformedWaveOp k c₀ u₀ w x t)
      (thetaEliminatedOp k c₀ u₀ w x θ) θ := by
    have hraw := (hΔw.add (hcoeff0.mul hwt)).add (hsum.const_mul (2 : ℂ))
    change HasDerivAt (fun t ↦ transformedWaveOp k c₀ u₀ w x t) _ θ at hraw
    convert hraw using 1
    rw [thetaEliminatedOp_apply]
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    ring
  have hconst : HasDerivAt (fun _ : ℝ ↦ p x) 0 θ := hasDerivAt_const θ (p x)
  exact htot.unique (hconst.congr_of_eventuallyEq hp)

end SecondOrderAndElimination

/-! ### Klibanov Basis Derivative Matrix -/

section KlibanovMatrix

/-- Lower-triangular vanishing and unit diagonal of Klibanov's derivative matrix entries
$s_{mn} = \int_a^b \Psi_m(\theta)\Psi_n'(\theta)\,d\theta$ for $n \le m$. -/
theorem klibanovDerivEntry_eq_ite_of_le {a b : ℝ} (hab : a < b) {m n : ℕ} (hnm : n ≤ m) :
    Polynomial.klibanovDerivEntry a b m n = if n = m then 1 else 0 := by
  rcases lt_or_eq_of_le hnm with hlt | rfl
  · simp [Polynomial.klibanovDerivEntry_of_lt hab hlt, hlt.ne]
  · simp [Polynomial.klibanovDerivEntry_self hab]

/-- Proposition 3.1: for $a < b$ and every $N \in
\mathbb{N}$, the $N \times N$ Klibanov derivative matrix $S = (s_{mn})$ has determinant $1$ and is
invertible. -/
theorem det_klibanovDerivMatrix_eq_one_and_isUnit {a b : ℝ} (hab : a < b) (N : ℕ) :
    (Polynomial.klibanovDerivMatrix a b N).det = 1 ∧
      IsUnit (Polynomial.klibanovDerivMatrix a b N) :=
  ⟨Polynomial.det_klibanovDerivMatrix_eq_one hab N,
    (Matrix.isUnit_iff_isUnit_det _).mpr (Polynomial.isUnit_det_klibanovDerivMatrix hab N)⟩

end KlibanovMatrix

/-! ### Fourier Truncation, Galerkin Elliptic System, and Boundary Data
(--, ) -/

section GalerkinSystem

variable {d : ℕ}

/-- $n$-th Klibanov Fourier coefficient $w_n(x) = \int_a^b w(x, \theta) \Psi_n(\theta)\,d\theta$. -/
def fourierCoeffKlibanov (a b : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ θ in a..b, w x θ * (Polynomial.klibanovBasisFun a b n θ : ℂ)

/-- Function-level unfolding of `fourierCoeffKlibanov`. -/
theorem fourierCoeffKlibanov_def (a b : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (n : ℕ) :
    fourierCoeffKlibanov a b w n =
      fun x ↦ ∫ θ in a..b, w x θ * (Polynomial.klibanovBasisFun a b n θ : ℂ) := by
  rfl

/-- Pointwise evaluation of `fourierCoeffKlibanov`. -/
@[grind =] theorem fourierCoeffKlibanov_apply (a b : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierCoeffKlibanov a b w n x =
      ∫ θ in a..b, w x θ * (Polynomial.klibanovBasisFun a b n θ : ℂ) := by
  rfl

/-- $N$-term Klibanov Fourier expansion $\sum_{n=0}^{N-1} W_n(x) \Psi_n(\theta)$.
-/
def fourierTruncKlibanov (a b : ℝ) (N : ℕ) (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℂ :=
  ∑ n : Fin N, W n x * (Polynomial.klibanovBasisFun a b n.val θ : ℂ)

/-- Function-level unfolding of `fourierTruncKlibanov`. -/
theorem fourierTruncKlibanov_def (a b : ℝ) (N : ℕ) (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) :
    fourierTruncKlibanov a b N W =
      fun x θ ↦ ∑ n : Fin N, W n x * (Polynomial.klibanovBasisFun a b n.val θ : ℂ) := by
  rfl

/-- Pointwise evaluation of `fourierTruncKlibanov`. -/
@[grind =] theorem fourierTruncKlibanov_apply (a b : ℝ) (N : ℕ)
    (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    fourierTruncKlibanov a b N W x θ =
      ∑ n : Fin N, W n x * (Polynomial.klibanovBasisFun a b n.val θ : ℂ) := by
  rfl

/-- Supremum residual
$\varphi(N) = \|w - \sum_{n < N} w_n \Psi_n\|_{L^\infty(\Gamma \times [a, b])}$
from Remark . -/
def truncationResidualSup (a b : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
    ‖w p.1 p.2 - fourierTruncKlibanov a b N
      (fun n ↦ fourierCoeffKlibanov a b w n.val) p.1 p.2‖) '' (Γ ×ˢ Icc a b))

/-- Definitional unfolding of `truncationResidualSup`. -/
theorem truncationResidualSup_def (a b : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ) :
    truncationResidualSup a b Γ w N =
      sSup ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ‖w p.1 p.2 - fourierTruncKlibanov a b N
          (fun n ↦ fourierCoeffKlibanov a b w n.val) p.1 p.2‖) '' (Γ ×ˢ Icc a b)) := by
  rfl

/-- Zero-order Galerkin matrix entry $a_{mn}(x)$. -/
def galerkinZeroOrderCoeff (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ θ in a..b,
    (deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
        (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ *
      (Polynomial.klibanovBasisFun a b n θ : ℂ) +
     (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) *
      Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n) θ)) *
    (Polynomial.klibanovBasisFun a b m θ : ℂ)

/-- Pointwise evaluation of `galerkinZeroOrderCoeff`. -/
@[grind =] theorem galerkinZeroOrderCoeff_apply (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    galerkinZeroOrderCoeff a b k c₀ u₀ m n x =
      ∫ θ in a..b,
        (deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
            (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ *
          (Polynomial.klibanovBasisFun a b n θ : ℂ) +
         (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) *
          Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n) θ)) *
        (Polynomial.klibanovBasisFun a b m θ : ℂ) := by
  rfl

/-- First-order Galerkin vector-matrix entry $b_{mn, i}(x)$. -/
def galerkinFirstOrderCoeff (a b : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (m n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℂ :=
  2 * ∫ θ in a..b,
    ((complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) *
      Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n) θ) +
     deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ *
      (Polynomial.klibanovBasisFun a b n θ : ℂ)) *
    (Polynomial.klibanovBasisFun a b m θ : ℂ)

/-- Pointwise evaluation of `galerkinFirstOrderCoeff`. -/
@[grind =] theorem galerkinFirstOrderCoeff_apply (a b : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    galerkinFirstOrderCoeff a b u₀ m n x i =
      2 * ∫ θ in a..b,
        ((complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) *
          Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n) θ) +
         deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ *
          (Polynomial.klibanovBasisFun a b n θ : ℂ)) *
        (Polynomial.klibanovBasisFun a b m θ : ℂ) := by
  rfl

private lemma deriv_fourierTruncKlibanov (a b : ℝ) (N : ℕ)
    (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) (y : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    deriv (fun t ↦ fourierTruncKlibanov a b N W y t) θ =
      ∑ n : Fin N, W n y * Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n.val) θ) := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ n : Fin N, W n y * (Polynomial.klibanovBasisFun a b n.val t : ℂ))
      (∑ n : Fin N, W n y * Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n.val) θ))
      θ := by
    have hraw := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N))) (𝕜 := ℝ) (F := ℂ)
      fun n _ ↦ by
        have hd : HasDerivAt (fun t ↦ (Polynomial.klibanovBasisFun a b n.val t : ℂ))
            (Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n.val) θ)) θ :=
          ((Polynomial.contDiff_klibanovBasisFun a b n.val (m := 1)).differentiable
            one_ne_zero θ).hasDerivAt.ofReal_comp
        exact hd.const_mul (W n y)
    convert hraw using 1
    ext t; simp
  exact hsum.deriv

private lemma complexLaplacian_sum_const_mul {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) (c : ι → ℂ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ n ∈ s, ContDiffAt ℝ 2 (f n) x) :
    complexLaplacian (fun y ↦ ∑ n ∈ s, f n y * c n) x =
      ∑ n ∈ s, complexLaplacian (f n) x * c n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ 2 (fun y ↦ f a y * c a) x :=
      (hf a (Finset.mem_insert_self a s)).mul (contDiffAt_const (c := c a))
    have hs_cd : ContDiffAt ℝ 2 (fun y ↦ ∑ n ∈ s, f n y * c n) x :=
      ContDiffAt.sum fun n hn ↦
        (hf n (Finset.mem_insert_of_mem hn)).mul (contDiffAt_const (c := c n))
    have hsplit : (fun y ↦ ∑ n ∈ insert a s, f n y * c n) =
        (fun y ↦ f a y * c a) + (fun y ↦ ∑ n ∈ s, f n y * c n) := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsplit, complexLaplacian_add ha_cd hs_cd, Finset.sum_insert ha,
      ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn)]
    congr 1
    have hcomm : (fun y ↦ f a y * c a) = (fun y ↦ c a * f a y) := by ext y; ring
    rw [hcomm, complexLaplacian_const_mul (c a) (hf a (Finset.mem_insert_self a s)), mul_comm]

private lemma complexGradient_sum_const_mul {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) (c : ι → ℂ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ n ∈ s, DifferentiableAt ℝ (f n) x) (i : Fin d) :
    complexGradient (fun y ↦ ∑ n ∈ s, f n y * c n) x i =
      ∑ n ∈ s, complexGradient (f n) x i * c n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_d : DifferentiableAt ℝ (fun y ↦ f a y * c a) x :=
      (hf a (Finset.mem_insert_self a s)).mul_const (c a)
    have hs_d : DifferentiableAt ℝ (fun y ↦ ∑ n ∈ s, f n y * c n) x := by
      have hraw := DifferentiableAt.sum fun n hn ↦
        (hf n (Finset.mem_insert_of_mem hn)).mul_const (c n)
      convert hraw using 1
      ext y; simp
    have hsplit : (fun y ↦ ∑ n ∈ insert a s, f n y * c n) =
        (fun y ↦ f a y * c a) + (fun y ↦ ∑ n ∈ s, f n y * c n) := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsplit, complexGradient_add ha_d hs_d i, Finset.sum_insert ha,
      ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn)]
    congr 1
    have hcomm : (fun y ↦ f a y * c a) = (fun y ↦ c a * f a y) := by ext y; ring
    rw [hcomm, complexGradient_const_mul (c a) (hf a (Finset.mem_insert_self a s)) i, mul_comm]

/-- Expansion of `thetaEliminatedOp` on a finite Klibanov truncation. -/
theorem thetaEliminatedOp_fourierTruncKlibanov (a b k : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (N : ℕ) (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hW : ∀ n : Fin N, ContDiffAt ℝ 2 (W n) x) (θ : ℝ) :
    thetaEliminatedOp k c₀ u₀ (fourierTruncKlibanov a b N W) x θ =
      ∑ n : Fin N,
        complexLaplacian (W n) x *
          Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n.val) θ) +
      deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
          (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ *
        ∑ n : Fin N, W n x * (Polynomial.klibanovBasisFun a b n.val θ : ℂ) +
      (complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)) *
        ∑ n : Fin N,
          W n x * Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n.val) θ) +
      2 * ∑ i : Fin d,
        (∑ n : Fin N, complexGradient (W n) x i *
          Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n.val) θ)) *
        (complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) +
      2 * ∑ i : Fin d,
        (∑ n : Fin N, complexGradient (W n) x i *
          (Polynomial.klibanovBasisFun a b n.val θ : ℂ)) *
        deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ := by
  have hWd : ∀ n : Fin N, DifferentiableAt ℝ (W n) x :=
    fun n ↦ (hW n).differentiableAt two_ne_zero
  rw [thetaEliminatedOp_apply]
  have h1 : (fun y ↦ deriv (fun t ↦ fourierTruncKlibanov a b N W y t) θ) =
      fun y ↦ ∑ n : Fin N,
        W n y * Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n.val) θ) :=
    funext fun y ↦ deriv_fourierTruncKlibanov a b N W y θ
  rw [h1, deriv_fourierTruncKlibanov a b N W x θ]
  simp only [fourierTruncKlibanov_apply,
    complexLaplacian_sum_const_mul Finset.univ W _ (fun n _ ↦ hW n),
    complexGradient_sum_const_mul Finset.univ W _ (fun n _ ↦ hWd n)]

private lemma continuous_klibanovBasisFun_complex (a b : ℝ) (n : ℕ) :
    Continuous fun θ : ℝ ↦ (Polynomial.klibanovBasisFun a b n θ : ℂ) :=
  Complex.continuous_ofReal.comp
    (Polynomial.contDiff_klibanovBasisFun a b n (m := 0)).continuous

private lemma continuous_deriv_klibanovBasisFun_complex (a b : ℝ) (n : ℕ) :
    Continuous fun θ : ℝ ↦ Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b n) θ) := by
  have heq : deriv (Polynomial.klibanovBasisFun a b n) =
      fun θ : ℝ ↦
        ((Polynomial.klibanovBasisPoly a b n).derivative.eval θ +
          (Polynomial.klibanovBasisPoly a b n).eval θ) *
          Real.exp (θ - Polynomial.klibanovMidpoint a b) :=
    funext (Polynomial.deriv_klibanovBasisFun a b n)
  rw [heq]
  exact Complex.continuous_ofReal.comp
    (((Polynomial.klibanovBasisPoly a b n).derivative.continuous.add
      (Polynomial.klibanovBasisPoly a b n).continuous).mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hadd := intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [← ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    simpa using hadd

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = fun θ ↦ ∑ i ∈ s, f i θ := by
    ext θ; simp
  rwa [heq] at h

/-- Galerkin projection identity ( $\to$ ): multiplying the truncated
third-order operator by $\Psi_m(\theta)$ and integrating over $\theta \in [a, b]$ produces the
$m$-th equation of the elliptic Galerkin system. -/
theorem galerkin_projection_eq (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) {x : EuclideanSpace ℝ (Fin d)}
    (hW : ∀ n : Fin N, ContDiffAt ℝ 2 (W n) x)
    (hint_a1 : IntervalIntegrable
      (fun θ ↦ deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t +
        (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ) volume a b)
    (hint_a2 : IntervalIntegrable
      (fun θ ↦ complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ))
      volume a b)
    (hint_b1 : ∀ i : Fin d, IntervalIntegrable
      (fun θ ↦ complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ) volume a b)
    (hint_b2 : ∀ i : Fin d, IntervalIntegrable
      (fun θ ↦ deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ) volume a b)
    (m : Fin N) :
    (∫ θ in a..b,
      thetaEliminatedOp k c₀ u₀ (fourierTruncKlibanov a b N W) x θ *
        (Polynomial.klibanovBasisFun a b m.val θ : ℂ)) =
      ∑ n : Fin N,
        (Polynomial.klibanovDerivEntry a b m.val n.val : ℂ) * complexLaplacian (W n) x +
      ∑ n : Fin N,
        galerkinZeroOrderCoeff a b k c₀ u₀ m.val n.val x * W n x +
      ∑ n : Fin N, ∑ i : Fin d,
        galerkinFirstOrderCoeff a b u₀ m.val n.val x i * complexGradient (W n) x i := by
  let ψ : ℕ → ℝ → ℂ := fun r θ ↦ (Polynomial.klibanovBasisFun a b r θ : ℂ)
  let dψ : ℕ → ℝ → ℂ := fun r θ ↦ Complex.ofReal (deriv (Polynomial.klibanovBasisFun a b r) θ)
  let α : ℝ → ℂ := fun θ ↦
    complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ + (k : ℂ) ^ 2 * (c₀ x : ℂ)
  let dα : ℝ → ℂ := fun θ ↦
    deriv (fun t ↦ complexLaplacian (fun y ↦ u₀ y t) x / u₀ x t + (k : ℂ) ^ 2 * (c₀ x : ℂ)) θ
  let β : Fin d → ℝ → ℂ := fun i θ ↦ complexGradient (fun y ↦ u₀ y θ) x i / u₀ x θ
  let dβ : Fin d → ℝ → ℂ := fun i θ ↦
    deriv (fun t ↦ complexGradient (fun y ↦ u₀ y t) x i / u₀ x t) θ
  have hψc : ∀ r, Continuous (ψ r) := continuous_klibanovBasisFun_complex a b
  have hdψc : ∀ r, Continuous (dψ r) := continuous_deriv_klibanovBasisFun_complex a b
  have hint_s : ∀ n : Fin N,
      IntervalIntegrable (fun θ ↦ complexLaplacian (W n) x * (dψ n.val θ * ψ m.val θ))
        volume a b := fun n ↦
    (((hdψc n.val).mul (hψc m.val)).intervalIntegrable a b).const_mul _
  have hint_a : ∀ n : Fin N,
      IntervalIntegrable (fun θ ↦ W n x * ((dα θ * ψ n.val θ + α θ * dψ n.val θ) * ψ m.val θ))
        volume a b := by
    intro n
    have h1 := hint_a1.mul_continuousOn (((hψc n.val).mul (hψc m.val)).continuousOn)
    have h2 := hint_a2.mul_continuousOn (((hdψc n.val).mul (hψc m.val)).continuousOn)
    have hsum : (fun θ ↦ W n x * ((dα θ * ψ n.val θ + α θ * dψ n.val θ) * ψ m.val θ)) =
        fun θ ↦ W n x * (dα θ * (ψ n.val θ * ψ m.val θ) + α θ * (dψ n.val θ * ψ m.val θ)) := by
      ext θ; ring
    rw [hsum]
    exact (h1.add h2).const_mul _
  have hint_b : ∀ (n : Fin N) (i : Fin d),
      IntervalIntegrable
        (fun θ ↦ complexGradient (W n) x i * (2 * ((β i θ * dψ n.val θ + dβ i θ * ψ n.val θ) *
          ψ m.val θ))) volume a b := by
    intro n i
    have h1 := (hint_b1 i).mul_continuousOn (((hdψc n.val).mul (hψc m.val)).continuousOn)
    have h2 := (hint_b2 i).mul_continuousOn (((hψc n.val).mul (hψc m.val)).continuousOn)
    have hsum :
        (fun θ ↦ complexGradient (W n) x i *
          (2 * ((β i θ * dψ n.val θ + dβ i θ * ψ n.val θ) * ψ m.val θ))) =
        fun θ ↦ complexGradient (W n) x i *
          (2 * (β i θ * (dψ n.val θ * ψ m.val θ) + dβ i θ * (ψ n.val θ * ψ m.val θ))) := by
      ext θ; ring
    rw [hsum]
    exact ((h1.add h2).const_mul 2).const_mul _
  have hpoint : (fun θ ↦
      thetaEliminatedOp k c₀ u₀ (fourierTruncKlibanov a b N W) x θ * ψ m.val θ) =
      fun θ ↦
        (∑ n : Fin N, complexLaplacian (W n) x * (dψ n.val θ * ψ m.val θ)) +
        (∑ n : Fin N, W n x * ((dα θ * ψ n.val θ + α θ * dψ n.val θ) * ψ m.val θ)) +
        (∑ n : Fin N, ∑ i : Fin d,
          complexGradient (W n) x i * (2 * ((β i θ * dψ n.val θ + dβ i θ * ψ n.val θ) *
            ψ m.val θ))) := by
    ext θ
    rw [thetaEliminatedOp_fourierTruncKlibanov a b k c₀ u₀ N W hW θ]
    simp only [add_mul, Finset.sum_mul, Finset.mul_sum]
    have hcomm1 :
        (∑ i : Fin d, ∑ n : Fin N,
          2 * (complexGradient (W n) x i * dψ n.val θ * β i θ) * ψ m.val θ) =
        ∑ n : Fin N, ∑ i : Fin d,
          2 * (complexGradient (W n) x i * dψ n.val θ * β i θ) * ψ m.val θ :=
      Finset.sum_comm
    have hcomm2 :
        (∑ i : Fin d, ∑ n : Fin N,
          2 * (complexGradient (W n) x i * ψ n.val θ * dβ i θ) * ψ m.val θ) =
        ∑ n : Fin N, ∑ i : Fin d,
          2 * (complexGradient (W n) x i * ψ n.val θ * dβ i θ) * ψ m.val θ :=
      Finset.sum_comm
    rw [hcomm1, hcomm2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [mul_add, Finset.sum_add_distrib]
    change complexLaplacian (W n) x * dψ n.val θ * ψ m.val θ +
        dα θ * (W n x * ψ n.val θ) * ψ m.val θ +
        ((complexLaplacian (fun y ↦ u₀ y θ) x / u₀ x θ) * (W n x * dψ n.val θ) * ψ m.val θ +
          (k : ℂ) ^ 2 * (c₀ x : ℂ) * (W n x * dψ n.val θ) * ψ m.val θ) +
        ∑ i : Fin d, 2 * (complexGradient (W n) x i * dψ n.val θ * β i θ) * ψ m.val θ +
        ∑ i : Fin d, 2 * (complexGradient (W n) x i * ψ n.val θ * dβ i θ) * ψ m.val θ =
      complexLaplacian (W n) x * (dψ n.val θ * ψ m.val θ) +
        (W n x * (dα θ * ψ n.val θ * ψ m.val θ) + W n x * (α θ * dψ n.val θ * ψ m.val θ)) +
        ((∑ i : Fin d, complexGradient (W n) x i * (2 * (β i θ * dψ n.val θ * ψ m.val θ))) +
          ∑ i : Fin d, complexGradient (W n) x i * (2 * (dβ i θ * ψ n.val θ * ψ m.val θ)))
    dsimp only [α]
    have hs1 :
        (∑ i : Fin d, 2 * (complexGradient (W n) x i * dψ n.val θ * β i θ) * ψ m.val θ) =
        ∑ i : Fin d, complexGradient (W n) x i * (2 * (β i θ * dψ n.val θ * ψ m.val θ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hs2 :
        (∑ i : Fin d, 2 * (complexGradient (W n) x i * ψ n.val θ * dβ i θ) * ψ m.val θ) =
        ∑ i : Fin d, complexGradient (W n) x i * (2 * (dβ i θ * ψ n.val θ * ψ m.val θ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs1, hs2]
    ring
  rw [hpoint]
  have hint_s_sum : IntervalIntegrable
      (fun θ ↦ ∑ n : Fin N, complexLaplacian (W n) x * (dψ n.val θ * ψ m.val θ)) volume a b :=
    intervalIntegrable_finset_sum Finset.univ _ a b fun n _ ↦ hint_s n
  have hint_a_sum : IntervalIntegrable
      (fun θ ↦ ∑ n : Fin N, W n x * ((dα θ * ψ n.val θ + α θ * dψ n.val θ) * ψ m.val θ))
      volume a b :=
    intervalIntegrable_finset_sum Finset.univ _ a b fun n _ ↦ hint_a n
  have hint_b_sum : IntervalIntegrable
      (fun θ ↦ ∑ n : Fin N, ∑ i : Fin d,
        complexGradient (W n) x i * (2 * ((β i θ * dψ n.val θ + dβ i θ * ψ n.val θ) *
          ψ m.val θ))) volume a b :=
    intervalIntegrable_finset_sum Finset.univ _ a b fun n _ ↦
      intervalIntegrable_finset_sum Finset.univ _ a b fun i _ ↦ hint_b n i
  rw [intervalIntegral.integral_add (hint_s_sum.add hint_a_sum) hint_b_sum,
    intervalIntegral.integral_add hint_s_sum hint_a_sum,
    intervalIntegral_sum Finset.univ _ a b fun n _ ↦ hint_s n,
    intervalIntegral_sum Finset.univ _ a b fun n _ ↦ hint_a n,
    intervalIntegral_sum Finset.univ _ a b fun n _ ↦
      intervalIntegrable_finset_sum Finset.univ _ a b fun i _ ↦ hint_b n i]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_comm]
      congr 1
      have hreal : (∫ θ in a..b, dψ n.val θ * ψ m.val θ) =
          ((∫ θ in a..b, Polynomial.klibanovBasisFun a b m.val θ *
            deriv (Polynomial.klibanovBasisFun a b n.val) θ : ℝ) : ℂ) := by
        have hcongr : (fun θ ↦ dψ n.val θ * ψ m.val θ) =
            fun θ ↦ ((Polynomial.klibanovBasisFun a b m.val θ *
              deriv (Polynomial.klibanovBasisFun a b n.val) θ : ℝ) : ℂ) := by
          ext θ; dsimp only [ψ, dψ]; push_cast; ring
        rw [hcongr, intervalIntegral.integral_ofReal]
      rw [hreal, Polynomial.klibanovDerivEntry_def]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_comm, galerkinZeroOrderCoeff_apply]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral_sum Finset.univ _ a b fun i _ ↦ hint_b n i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, mul_comm, galerkinFirstOrderCoeff_apply,
      intervalIntegral.integral_const_mul]

/-- Cauchy Dirichlet Fourier projection $F_n(x) = \int_a^b \frac{f(x, \theta)}{-k^2 u_0(x, \theta)}
\Psi_n(\theta)\,d\theta$. -/
def boundaryDirichletFourier (a b k : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ θ in a..b,
    (f x θ / (-((k : ℂ) ^ 2) * u₀ x θ)) * (Polynomial.klibanovBasisFun a b n θ : ℂ)

/-- Pointwise evaluation of `boundaryDirichletFourier`. -/
@[grind =] theorem boundaryDirichletFourier_apply (a b k : ℝ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDirichletFourier a b k u₀ f n x =
      ∫ θ in a..b,
        (f x θ / (-((k : ℂ) ^ 2) * u₀ x θ)) * (Polynomial.klibanovBasisFun a b n θ : ℂ) := by
  rfl

/-- `boundaryDirichletFourier` equals the $n$-th Klibanov Fourier coefficient of
`transformedWave k u₀ f`. -/
theorem boundaryDirichletFourier_eq_fourierCoeffKlibanov (a b k : ℝ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDirichletFourier a b k u₀ f n x =
      fourierCoeffKlibanov a b (transformedWave k u₀ f) n x := by
  rw [boundaryDirichletFourier_apply, fourierCoeffKlibanov_apply]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [transformedWave_apply]
  ring

private lemma hasFDerivAt_fun_div_complex {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg_ne : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      (-(f x • ((ContinuousLinearMap.mulLeftRight ℝ ℂ (g x)⁻¹ (g x)⁻¹).comp (fderiv ℝ g x))) +
        (g x)⁻¹ • fderiv ℝ f x) x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℂ (g x)⁻¹ (g x)⁻¹).comp (fderiv ℝ g x)) x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hg_ne).comp x hg.hasFDerivAt
  have hmul := hf.hasFDerivAt.mul hinv
  change HasFDerivAt (fun y ↦ f y * (g y)⁻¹) _ x at hmul
  simpa [div_eq_mul_inv] using hmul

private lemma complexGradient_div {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg_ne : g x ≠ 0) (i : Fin d) :
    complexGradient (fun y ↦ f y / g y) x i =
      (complexGradient f x i * g x - f x * complexGradient g x i) / (g x ^ 2) := by
  have hdiv := hasFDerivAt_fun_div_complex hf hg hg_ne
  rw [complexGradient_apply_eq_fderiv hdiv.differentiableAt i,
    complexGradient_apply_eq_fderiv hf i, complexGradient_apply_eq_fderiv hg i, hdiv.fderiv]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  field_simp [hg_ne]
  ring

/-- Normal derivative quotient rule:
$\partial_\nu\!\left(\frac{u}{-k^2 u_0}\right)(x, \theta) =
\frac{\partial_\nu u(x, \theta)\,u_0(x, \theta) - u(x, \theta)\,\partial_\nu u_0(x, \theta)}
{-k^2 u_0(x, \theta)^2}$. -/
theorem complexNormalDeriv_transformedWave (D : GaussGreenBundle d) {k : ℝ}
    (hk : (k : ℂ) ≠ 0) {u₀ u : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y θ) x)
    (hu₀ : DifferentiableAt ℝ (fun y ↦ u₀ y θ) x)
    (hu₀_ne : u₀ x θ ≠ 0) :
    complexNormalDeriv D (fun y ↦ transformedWave k u₀ u y θ) x =
      (complexNormalDeriv D (fun y ↦ u y θ) x * u₀ x θ -
        u x θ * complexNormalDeriv D (fun y ↦ u₀ y θ) x) /
      (-((k : ℂ) ^ 2) * u₀ x θ ^ 2) := by
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hfun : (fun y ↦ transformedWave k u₀ u y θ) =
      fun y ↦ (-((k : ℂ) ^ 2))⁻¹ * (u y θ / u₀ y θ) := by
    ext y; rw [transformedWave_apply]; ring
  have hdiv : DifferentiableAt ℝ (fun y ↦ u y θ / u₀ y θ) x :=
    (hasFDerivAt_fun_div_complex hu hu₀ hu₀_ne).differentiableAt
  rw [hfun, complexNormalDeriv_const_mul D (-((k : ℂ) ^ 2))⁻¹ hdiv,
    complexNormalDeriv_apply, complexNormalDeriv_apply, complexNormalDeriv_apply]
  simp only [complexGradient_div hu hu₀ hu₀_ne, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hk2, hu₀_ne]

/-- Cauchy Neumann Fourier projection
$G_n(x) = \int_a^b \frac{g(x, \theta) u_0(x, \theta) - f(x, \theta) \partial_\nu u_0(x, \theta)}
{-k^2 u_0(x, \theta)^2} \Psi_n(\theta)\,d\theta$. -/
def boundaryNeumannFourier (D : GaussGreenBundle d) (a b k : ℝ)
    (u₀ f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ θ in a..b,
    ((g x θ * u₀ x θ - f x θ * complexNormalDeriv D (fun y ↦ u₀ y θ) x) /
      (-((k : ℂ) ^ 2) * u₀ x θ ^ 2)) *
    (Polynomial.klibanovBasisFun a b n θ : ℂ)

/-- Pointwise evaluation of `boundaryNeumannFourier`. -/
@[grind =] theorem boundaryNeumannFourier_apply (D : GaussGreenBundle d) (a b k : ℝ)
    (u₀ f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryNeumannFourier D a b k u₀ f g n x =
      ∫ θ in a..b,
        ((g x θ * u₀ x θ - f x θ * complexNormalDeriv D (fun y ↦ u₀ y θ) x) /
          (-((k : ℂ) ^ 2) * u₀ x θ ^ 2)) *
        (Polynomial.klibanovBasisFun a b n θ : ℂ) := by
  rfl

/-- Cauchy Neumann Fourier projection identity: when $f(x, \theta) = u(x, \theta)$
and $g(x, \theta) = \partial_\nu u(x, \theta)$ on $[a, b]$ ($a \le b$), $k \ne 0$, and
$u_0(x, \theta) \ne 0$, integrating $\partial_\nu w(x, \theta)\,\Psi_n(\theta)$ over $[a, b]$
yields `boundaryNeumannFourier D a b k u₀ f g n x`. -/
theorem boundaryNeumannFourier_eq_integral_complexNormalDeriv (D : GaussGreenBundle d)
    {a b k : ℝ} (hab : a ≤ b) (hk : (k : ℂ) ≠ 0)
    {u₀ u f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ θ ∈ Icc a b, DifferentiableAt ℝ (fun y ↦ u y θ) x)
    (hu₀ : ∀ θ ∈ Icc a b, DifferentiableAt ℝ (fun y ↦ u₀ y θ) x)
    (hu₀_ne : ∀ θ ∈ Icc a b, u₀ x θ ≠ 0)
    (hf : ∀ θ ∈ Icc a b, u x θ = f x θ)
    (hg : ∀ θ ∈ Icc a b, complexNormalDeriv D (fun y ↦ u y θ) x = g x θ)
    (n : ℕ) :
    (∫ θ in a..b,
      complexNormalDeriv D (fun y ↦ transformedWave k u₀ u y θ) x *
        (Polynomial.klibanovBasisFun a b n θ : ℂ)) =
      boundaryNeumannFourier D a b k u₀ f g n x := by
  rw [boundaryNeumannFourier_apply]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hab] at hθ
  rw [complexNormalDeriv_transformedWave D hk (hu θ hθ) (hu₀ θ hθ) (hu₀_ne θ hθ),
    hf θ hθ, hg θ hθ]

/-- Complexified $N \times N$ Klibanov derivative matrix $S$ over $\mathbb{C}$. -/
def klibanovDerivMatrixComplex (a b : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Polynomial.klibanovDerivMatrix a b N).map Complex.ofRealHom

/-- Determinant and invertibility of `klibanovDerivMatrixComplex a b N` for $a < b$. -/
theorem det_klibanovDerivMatrixComplex_eq_one_and_isUnit {a b : ℝ} (hab : a < b) (N : ℕ) :
    (klibanovDerivMatrixComplex a b N).det = 1 ∧
      IsUnit (klibanovDerivMatrixComplex a b N) := by
  have hdet : (klibanovDerivMatrixComplex a b N).det = 1 := by
    change (Complex.ofRealHom.mapMatrix (Polynomial.klibanovDerivMatrix a b N)).det = 1
    rw [← RingHom.map_det, Polynomial.det_klibanovDerivMatrix_eq_one hab N, map_one]
  exact ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one)⟩

/-- $N \times N$ zero-order Galerkin coefficient matrix $A(x) = (a_{mn}(x))_{m, n < N}$. -/
@[expose] def galerkinZeroOrderMatrix (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ galerkinZeroOrderCoeff a b k c₀ u₀ m.val n.val x

/-- Entrywise evaluation of `galerkinZeroOrderMatrix`. -/
@[simp, grind =]
theorem galerkinZeroOrderMatrix_apply (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (m n : Fin N) :
    galerkinZeroOrderMatrix a b k c₀ u₀ N x m n =
      galerkinZeroOrderCoeff a b k c₀ u₀ m.val n.val x :=
  rfl

/-- $N \times N$ first-order Galerkin coefficient matrix $B_i(x) = (b_{mn, i}(x))_{m, n < N}$. -/
@[expose] def galerkinFirstOrderMatrix (a b : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ galerkinFirstOrderCoeff a b u₀ m.val n.val x i

/-- Entrywise evaluation of `galerkinFirstOrderMatrix`. -/
@[simp, grind =]
theorem galerkinFirstOrderMatrix_apply (a b : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (m n : Fin N) :
    galerkinFirstOrderMatrix a b u₀ N x i m n =
      galerkinFirstOrderCoeff a b u₀ m.val n.val x i :=
  rfl

/-- Componentwise complex Laplacian $\Delta W(x)$ of a vector field $W : \mathrm{Fin}\,N \to
\mathbb{R}^d \to \mathbb{C}$. -/
def vecComplexLaplacian {N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (n : Fin N) : ℂ :=
  complexLaplacian (W n) x

/-- Componentwise $i$-th partial derivative $\partial_i W(x)$ of a vector field $W$. -/
def vecComplexGradient {N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : Fin N) : ℂ :=
  complexGradient (W n) x i

/-- Componentwise outward normal derivative $\partial_\nu W(x)$ of a vector field $W$. -/
def vecComplexNormalDeriv (D : GaussGreenBundle d) {N : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (n : Fin N) : ℂ :=
  complexNormalDeriv D (W n) x

/-- Uninverted Galerkin elliptic PDE operator:
$S \Delta W(x) + A(x) W(x) + \mathbf{B}(x) \cdot \nabla W(x)$. -/
def uninvertedEllipticSystemOp (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin N → ℂ :=
  klibanovDerivMatrixComplex a b N *ᵥ vecComplexLaplacian W x +
    galerkinZeroOrderMatrix a b k c₀ u₀ N x *ᵥ (fun n ↦ W n x) +
    ∑ i : Fin d, galerkinFirstOrderMatrix a b u₀ N x i *ᵥ vecComplexGradient W x i

/-- $S^{-1}$-premultiplied Galerkin elliptic PDE operator:
$\Delta W(x) + S^{-1} A(x) W(x) + S^{-1} \mathbf{B}(x) \cdot \nabla W(x)$. -/
def invertedEllipticSystemOp (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin N → ℂ :=
  vecComplexLaplacian W x +
    ((klibanovDerivMatrixComplex a b N)⁻¹ * galerkinZeroOrderMatrix a b k c₀ u₀ N x) *ᵥ
      (fun n ↦ W n x) +
    ∑ i : Fin d,
      ((klibanovDerivMatrixComplex a b N)⁻¹ * galerkinFirstOrderMatrix a b u₀ N x i) *ᵥ
        vecComplexGradient W x i

/-- Equivalence of the uninverted elliptic PDE ( / ) and the
$S^{-1}$-premultiplied elliptic PDE at every point $x$ when $a < b$. -/
theorem uninvertedEllipticSystemOp_eq_zero_iff_invertedEllipticSystemOp_eq_zero
    {a b : ℝ} (hab : a < b) (k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    uninvertedEllipticSystemOp a b k c₀ u₀ N W x = 0 ↔
      invertedEllipticSystemOp a b k c₀ u₀ N W x = 0 := by
  set S := klibanovDerivMatrixComplex a b N
  have hS : IsUnit S.det := (det_klibanovDerivMatrixComplex_eq_one_and_isUnit hab N).1 ▸ isUnit_one
  have hmul : uninvertedEllipticSystemOp a b k c₀ u₀ N W x =
      S *ᵥ invertedEllipticSystemOp a b k c₀ u₀ N W x := by
    change S *ᵥ vecComplexLaplacian W x +
        galerkinZeroOrderMatrix a b k c₀ u₀ N x *ᵥ (fun n ↦ W n x) +
        ∑ i : Fin d, galerkinFirstOrderMatrix a b u₀ N x i *ᵥ vecComplexGradient W x i =
      S *ᵥ (vecComplexLaplacian W x +
        (S⁻¹ * galerkinZeroOrderMatrix a b k c₀ u₀ N x) *ᵥ (fun n ↦ W n x) +
        ∑ i : Fin d,
          (S⁻¹ * galerkinFirstOrderMatrix a b u₀ N x i) *ᵥ vecComplexGradient W x i)
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S hS, Matrix.one_mul]
  constructor
  · intro h
    calc
      invertedEllipticSystemOp a b k c₀ u₀ N W x
        = (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ invertedEllipticSystemOp a b k c₀ u₀ N W x := by
          rw [Matrix.one_mulVec]
      _ = (S⁻¹ * S) *ᵥ invertedEllipticSystemOp a b k c₀ u₀ N W x := by
          rw [Matrix.nonsing_inv_mul S hS]
      _ = S⁻¹ *ᵥ (S *ᵥ invertedEllipticSystemOp a b k c₀ u₀ N W x) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [← hmul, h, Matrix.mulVec_zero]
  · intro h
    rw [hmul, h, Matrix.mulVec_zero]

/-- Overdetermined elliptic boundary-value problem in uninverted form. -/
def IsUninvertedEllipticSystemSolution (d : ℕ) (a b k : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (N : ℕ) (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ x ∈ Ω, uninvertedEllipticSystemOp a b k c₀ u₀ N W x = 0) ∧
  (∀ x ∈ D.boundarySet, ∀ n : Fin N,
    W n x = boundaryDirichletFourier a b k u₀ f n.val x ∧
    vecComplexNormalDeriv D W x n = boundaryNeumannFourier D a b k u₀ f g n.val x)

/-- Overdetermined elliptic boundary-value problem in $S^{-1}$-premultiplied form.
-/
def IsInvertedEllipticSystemSolution (d : ℕ) (a b k : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (N : ℕ) (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ x ∈ Ω, invertedEllipticSystemOp a b k c₀ u₀ N W x = 0) ∧
  (∀ x ∈ D.boundarySet, ∀ n : Fin N,
    W n x = boundaryDirichletFourier a b k u₀ f n.val x ∧
    vecComplexNormalDeriv D W x n = boundaryNeumannFourier D a b k u₀ f g n.val x)

/-- Equivalence between  (`IsUninvertedEllipticSystemSolution`) and
(`IsInvertedEllipticSystemSolution`) whenever $a < b$. -/
theorem ellipticSystem_equiv_inv {a b : ℝ} (hab : a < b) (k : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ f g : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (N : ℕ) (W : Fin N → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsUninvertedEllipticSystemSolution d a b k Ω D c₀ u₀ f g N W ↔
      IsInvertedEllipticSystemSolution d a b k Ω D c₀ u₀ f g N W := by
  simp only [IsUninvertedEllipticSystemSolution, IsInvertedEllipticSystemSolution,
    uninvertedEllipticSystemOp_eq_zero_iff_invertedEllipticSystemOp_eq_zero hab]

end GalerkinSystem

/-! ### Algorithm 1 Source Reconstruction Formula -/

section Algorithm1

variable {d : ℕ}

/-- Angular average $\frac{1}{b - a} \int_a^b \mathcal{L}_w(w_{\mathrm{comp}})(x, \theta)\,d\theta$
recovering $+p(x)$ from . -/
def reconstructSourceAvg (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w_comp : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (1 / ((b : ℂ) - (a : ℂ))) * ∫ θ in a..b, transformedWaveOp k c₀ u₀ w_comp x θ

/-- Pointwise evaluation of `reconstructSourceAvg`. -/
@[grind =] theorem reconstructSourceAvg_apply (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w_comp : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reconstructSourceAvg a b k c₀ u₀ w_comp x =
      (1 / ((b : ℂ) - (a : ℂ))) * ∫ θ in a..b, transformedWaveOp k c₀ u₀ w_comp x θ := by
  rfl

/-- Literal formula written in Step 4 of Algorithm 1 (, lines 546--553), with the
leading factor $\frac{-1}{b - a}$. -/
def reconstructSourceAlg1 (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w_comp : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (-1 / ((b : ℂ) - (a : ℂ))) * ∫ θ in a..b, transformedWaveOp k c₀ u₀ w_comp x θ

/-- Pointwise evaluation of `reconstructSourceAlg1`. -/
@[grind =] theorem reconstructSourceAlg1_apply (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ w_comp : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reconstructSourceAlg1 a b k c₀ u₀ w_comp x =
      (-1 / ((b : ℂ) - (a : ℂ))) * ∫ θ in a..b, transformedWaveOp k c₀ u₀ w_comp x θ := by
  rfl

/-- Exact recovery of $p(x)$ by `reconstructSourceAvg` when $a < b$ and
$\mathcal{L}_w(w_{\mathrm{comp}})(x, \theta) = p(x)$ for all $\theta \in [a, b]$. -/
theorem reconstructSourceAvg_eq_of_transformedWaveOp_eq {a b : ℝ} (hab : a < b) (k : ℝ)
    {c₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u₀ w_comp : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ θ ∈ uIcc a b, transformedWaveOp k c₀ u₀ w_comp x θ = p x) :
    reconstructSourceAvg a b k c₀ u₀ w_comp x = p x := by
  have hba : ((b : ℂ) - (a : ℂ)) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  rw [reconstructSourceAvg_apply, intervalIntegral.integral_congr hw,
    intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  field_simp [hba]

/-- `reconstructSourceAlg1` equals `-reconstructSourceAvg`. -/
theorem reconstructSourceAlg1_eq_neg_reconstructSourceAvg (a b k : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ w_comp : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reconstructSourceAlg1 a b k c₀ u₀ w_comp x =
      -reconstructSourceAvg a b k c₀ u₀ w_comp x := by
  rw [reconstructSourceAlg1_apply, reconstructSourceAvg_apply]
  ring

/-- Concrete 2D counterexample to the literal leading factor
$\frac{-1}{\overline{\theta}-\underline{\theta}}$ in Step 4 of Algorithm 1
(, `LocNguyenR1.tex`, lines 546--553, `arXiv:2210.09112v1`):
for $d = 2$, $[\underline{\theta}, \overline{\theta}] = [0, 2\pi]$, $k = 1$,
background $c_0 \equiv 2$, incident plane wave $u_0(x, \theta) = e^{i x \cdot \xi(\theta)}$,
constant $w_{\mathrm{comp}} \equiv 1$, and nonzero source $p \equiv 1$, the PDE
holds identically ($\mathcal{L}_w(w_{\mathrm{comp}})(x, \theta) = 1 = p(x)$), `reconstructSourceAvg`
returns $1$, and `reconstructSourceAlg1` returns $-1 \ne 1$. -/
theorem reconstructSourceAlg1_counterexample (x : EuclideanSpace ℝ (Fin 2)) :
    let c₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ := incidentPlaneWave 2 1
    let w_comp : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ := fun _ _ ↦ 1
    (∀ θ : ℝ, transformedWaveOp 1 c₀ u₀ w_comp x θ = 1) ∧
      reconstructSourceAvg 0 (2 * Real.pi) 1 c₀ u₀ w_comp x = 1 ∧
      reconstructSourceAlg1 0 (2 * Real.pi) 1 c₀ u₀ w_comp x = -1 ∧
      reconstructSourceAlg1 0 (2 * Real.pi) 1 c₀ u₀ w_comp x ≠ 1 := by
  intro c₀ u₀ w_comp
  have hw : ∀ θ : ℝ, transformedWaveOp 1 c₀ u₀ w_comp x θ = 1 := by
    intro θ
    have hgrad0 :
        ∀ i : Fin 2, complexGradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ)) x i = 0 := by
      intro i
      simp [complexGradient_apply]
    have hh := helmholtz_incidentPlaneWave (by norm_num : 2 ≤ 2) 1 x θ
    push_cast at hh
    have hne := incidentPlaneWave_ne_zero 2 1 x θ
    have hlap : complexLaplacian (fun y ↦ u₀ y θ) x = -u₀ x θ := by
      dsimp only [u₀] at hh ⊢
      linear_combination hh
    simp only [transformedWaveOp_apply, w_comp, c₀, complexLaplacian_const, hgrad0,
      zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add, hlap]
    rw [neg_div, div_self hne]
    norm_num
  have havg : reconstructSourceAvg 0 (2 * Real.pi) 1 c₀ u₀ w_comp x = 1 :=
    reconstructSourceAvg_eq_of_transformedWaveOp_eq Real.two_pi_pos 1 (p := fun _ ↦ (1 : ℂ))
      (fun θ _ ↦ hw θ)
  have halg : reconstructSourceAlg1 0 (2 * Real.pi) 1 c₀ u₀ w_comp x = -1 := by
    rw [reconstructSourceAlg1_eq_neg_reconstructSourceAvg, havg]
  refine ⟨hw, havg, halg, ?_⟩
  rw [halg]
  norm_num

end Algorithm1

end Papers.arxiv_2210_09112

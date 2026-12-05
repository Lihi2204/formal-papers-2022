module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu, "Thermodynamically Consistent Diffuse Interface
Model for Cell Adhesion and Aggregation", arXiv:2205.07190, https://arxiv.org/abs/2205.07190v1.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2205_07190.Calculus
public import Papers.arxiv_2205_07190.Potentials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Discrete Midpoint Integration-by-Parts Lemmas

This module proves the two key discrete midpoint integration-by-parts identities on smooth bounded
domains $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) used to establish discrete energy stability of
the temporal discretization scheme:

1. **Surface area functional and midpoint chemical-potential identity** (`surfaceAreaFunctional`,
   `discreteSurfaceEnergy_identity`, Lemma `\label{lma:1}`):
   with $G_\varepsilon(\phi) = \frac{\varepsilon}{2}\|\nabla \phi\|^2
   + \frac{1}{4\varepsilon}(\phi^2 - 1)^2$,
   $S(\phi) = \int_\Omega G_\varepsilon(\phi)\,dx$, and
   $f(\phi^{n+1}, \phi^n) = -\varepsilon \Delta \phi^{n+1/2}
   + \frac{1}{4\varepsilon}((\phi^{n+1})^2 + (\phi^n)^2 - 2)(\phi^{n+1} + \phi^n)$,
   we prove
   $$\int_\Omega f(\phi^{n+1}, \phi^n)(\phi^{n+1} - \phi^n)\,dx
     = S(\phi^{n+1}) - S(\phi^n)
       - \int_{\partial\Omega} \varepsilon\,\partial_{\mathbf{n}}\phi^{n+1/2}
         (\phi^{n+1} - \phi^n)\,ds.$$
2. **Bending-energy midpoint variation identity** (`phaseCurvature`, `discretePhaseCurvature`,
   `discreteBendingVariation`, `discreteBendingEnergy_identity`, Lemma `\label{lma:2}`):
   with $f^k = -\varepsilon \Delta \phi^k + \frac{1}{\varepsilon}((\phi^k)^2 - 1)\phi^k$ and
   $g(\phi^{n+1}, \phi^n) = -\Delta f^{n+1/2}
   + \frac{1}{\varepsilon^2}((\phi^{n+1})^2 + (\phi^n)^2 + \phi^{n+1}\phi^n - 1)f^{n+1/2}$,
   under the boundary condition $f^{n+1} = f^n = 0$ on $\partial\Omega$ (implied by the
   paper's standing boundary space $\mathbf{W}_F^{1,3}(\Omega)$), we prove
   $$\int_\Omega g(\phi^{n+1}, \phi^n)(\phi^{n+1} - \phi^n)\,dx
     = \int_\Omega \frac{1}{2\varepsilon}((f^{n+1})^2 - (f^n)^2)\,dx
       - \int_{\partial\Omega} \partial_{\mathbf{n}} f^{n+1/2} (\phi^{n+1} - \phi^n)\,ds.$$
   We also prove the exact general identity without assuming $f^{n+1/2} = 0$ on
   $\partial\Omega$ (`discreteBendingEnergy_identity_general`), exhibiting the additional
   boundary term $\int_{\partial\Omega} f^{n+1/2} \partial_{\mathbf{n}}(\phi^{n+1} - \phi^n)\,ds$,
   and a concrete smooth counterexample on the unit disc showing that the boundary condition
   $f^{n+1/2} = 0$ on $\partial\Omega$ is strictly necessary for the stated identity of
   Lemma `\label{lma:2}` (`discreteBendingEnergy_counterexample_nonzero_boundary`).

## Main declarations

* `Papers.arxiv_2205_07190.surfaceAreaDensity`,
  `Papers.arxiv_2205_07190.surfaceAreaFunctional`.
* `Papers.arxiv_2205_07190.phaseCurvature`, `Papers.arxiv_2205_07190.bendingVariation`,
  `Papers.arxiv_2205_07190.discretePhaseCurvature`,
  `Papers.arxiv_2205_07190.discreteBendingVariation`.
* `Papers.arxiv_2205_07190.discreteSurfaceEnergy_identity` (Lemma `\label{lma:1}`).
* `Papers.arxiv_2205_07190.discreteBendingEnergy_identity_general`,
  `Papers.arxiv_2205_07190.discreteBendingEnergy_identity` (Lemma `\label{lma:2}`).
* `Papers.arxiv_2205_07190.discreteBendingEnergy_counterexample_nonzero_boundary`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.07190`), Section 3.1:
* Lemma `\label{lma:1}` (lines 692–702): `Papers.arxiv_2205_07190.discreteSurfaceEnergy_identity`.
* Lemma `\label{lma:2}` (lines 704–713): `Papers.arxiv_2205_07190.discreteBendingEnergy_identity`.

## Formalization Notes

* Lemma `\label{lma:2}` (lines 704–713) omits the explicit boundary hypothesis
  $f^{n+1/2} = 0$ on $\partial\Omega$ (present in the model space $\mathbf{W}_F^{1,3}(\Omega)$,
  Eq. (28), and the scheme boundary conditions Eq. `\eqref{bd_nd_dis}`); without it,
  Green's second identity leaves a nonzero boundary integral
  $\int_{\partial\Omega} f^{n+1/2} \partial_{\mathbf{n}}(\phi^{n+1} - \phi^n)\,ds$
  (see `Papers.arxiv_2205_07190.discreteBendingEnergy_counterexample_nonzero_boundary`).
  See `Papers/arxiv_2205_07190/README.md`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2205_07190

/-! ### Phase-Field Surface Area, Curvature, and Discrete Midpoint Operators -/

section Operators

variable {d : ℕ}

/-- Dimensionless surface-area energy density
$G_\varepsilon(\phi)(x) = \frac{\varepsilon}{2} \|\nabla \phi(x)\|^2
+ \frac{1}{4\varepsilon}(\phi(x)^2 - 1)^2$. -/
def surfaceAreaDensity (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε / 2) * ‖gradient φ x‖ ^ 2 + doubleWell (φ x) / ε

/-- Unfolding lemma for `surfaceAreaDensity`. -/
theorem surfaceAreaDensity_def (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    surfaceAreaDensity ε φ x = (ε / 2) * ‖gradient φ x‖ ^ 2 + doubleWell (φ x) / ε := rfl

/-- Dimensionless cell surface area functional $S(\phi) = \int_\Omega G_\varepsilon(\phi)\,dx$. -/
def surfaceAreaFunctional (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, surfaceAreaDensity ε φ x

/-- Unfolding lemma for `surfaceAreaFunctional`. -/
theorem surfaceAreaFunctional_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    surfaceAreaFunctional Ω ε φ = ∫ x in Ω, surfaceAreaDensity ε φ x := rfl

/-- Dimensionless phase curvature $f(\phi) = -\varepsilon \Delta \phi
+ \frac{1}{\varepsilon}(\phi^2 - 1)\phi$. -/
def phaseCurvature (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ε * Laplacian.laplacian φ x + doubleWellDeriv (φ x) / ε

/-- Unfolding lemma for `phaseCurvature`. -/
theorem phaseCurvature_def (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    phaseCurvature ε φ x = -ε * Laplacian.laplacian φ x + doubleWellDeriv (φ x) / ε := rfl

/-- Dimensionless bending variation $g(\phi) = -\Delta f(\phi)
+ \frac{1}{\varepsilon^2}(3\phi^2 - 1)f(\phi)$. -/
def bendingVariation (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Laplacian.laplacian (phaseCurvature ε φ) x +
    (doubleWellDeriv₂ (φ x) / ε ^ 2) * phaseCurvature ε φ x

/-- Unfolding lemma for `bendingVariation`. -/
theorem bendingVariation_def (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bendingVariation ε φ x =
      -Laplacian.laplacian (phaseCurvature ε φ) x +
        (doubleWellDeriv₂ (φ x) / ε ^ 2) * phaseCurvature ε φ x := rfl

/-- Midpoint average $\frac{1}{2}(a + b)$ of two functions. -/
def midpointFn {α : Type*} (a b : α → ℝ) (x : α) : ℝ :=
  (a x + b x) / 2

/-- Unfolding lemma for `midpointFn`. -/
theorem midpointFn_def {α : Type*} (a b : α → ℝ) (x : α) :
    midpointFn a b x = (a x + b x) / 2 := rfl

/-- Discrete midpoint phase curvature
$f(\phi^{n+1}, \phi^n) = -\varepsilon \Delta \phi^{n+1/2}
+ \frac{1}{4\varepsilon}((\phi^{n+1})^2 + (\phi^n)^2 - 2)(\phi^{n+1} + \phi^n)$. -/
def discretePhaseCurvature (ε : ℝ) (φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ε * Laplacian.laplacian (midpointFn φ₁ φ₀) x +
    doubleWellDiscreteDeriv (φ₁ x) (φ₀ x) / ε

/-- Unfolding lemma for `discretePhaseCurvature`. -/
theorem discretePhaseCurvature_def (ε : ℝ) (φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discretePhaseCurvature ε φ₁ φ₀ x =
      -ε * Laplacian.laplacian (midpointFn φ₁ φ₀) x +
        doubleWellDiscreteDeriv (φ₁ x) (φ₀ x) / ε := rfl

/-- Discrete midpoint bending variation
$g(\phi^{n+1}, \phi^n) = -\Delta f^{n+1/2}
+ \frac{1}{\varepsilon^2}((\phi^{n+1})^2 + (\phi^n)^2 + \phi^{n+1}\phi^n - 1)f^{n+1/2}$,
where $f^{n+1/2} = \frac{1}{2}(f(\phi^{n+1}) + f(\phi^n))$. -/
def discreteBendingVariation (ε : ℝ) (φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Laplacian.laplacian (midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀)) x +
    (doubleWellDiscreteSecondDeriv (φ₁ x) (φ₀ x) / ε ^ 2) *
      midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀) x

/-- Unfolding lemma for `discreteBendingVariation`. -/
theorem discreteBendingVariation_def (ε : ℝ) (φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteBendingVariation ε φ₁ φ₀ x =
      -Laplacian.laplacian (midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀)) x +
        (doubleWellDiscreteSecondDeriv (φ₁ x) (φ₀ x) / ε ^ 2) *
          midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀) x := rfl

/-- Smoothness of `midpointFn`. -/
theorem contDiff_midpointFn {k : WithTop ℕ∞} {φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : ContDiff ℝ k φ₁) (h₀ : ContDiff ℝ k φ₀) :
    ContDiff ℝ k (midpointFn φ₁ φ₀) :=
  (h₁.add h₀).div_const 2

/-- Smoothness of `phaseCurvature ε φ` for a $C^{k+2}$ phase field $\phi$. -/
theorem contDiff_phaseCurvature {k : ℕ} (ε : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (k + 2 : ℕ) φ) :
    ContDiff ℝ (k : ℕ) (phaseCurvature ε φ) := by
  have hlap : ContDiff ℝ (k : ℕ) (Laplacian.laplacian φ) := hφ.laplacian (by norm_cast)
  have hdw : ContDiff ℝ (k : ℕ) (fun x ↦ doubleWellDeriv (φ x)) :=
    contDiff_doubleWellDeriv.comp (hφ.of_le (by norm_cast; omega))
  exact (contDiff_const.mul hlap).add (hdw.div_const ε)

/-- Gradient of `midpointFn φ₁ φ₀` equals the midpoint of the gradients. -/
theorem gradient_midpointFn {φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ φ₁ x) (h₀ : DifferentiableAt ℝ φ₀ x) :
    gradient (midpointFn φ₁ φ₀) x = (1 / 2 : ℝ) • (gradient φ₁ x + gradient φ₀ x) := by
  have hfg : HasGradientAt (midpointFn φ₁ φ₀)
      ((1 / 2 : ℝ) • (gradient φ₁ x + gradient φ₀ x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_add]
    have hadd := (hasGradientAt_iff_hasFDerivAt.mp h₁.hasGradientAt).fun_add
      (hasGradientAt_iff_hasFDerivAt.mp h₀.hasGradientAt)
    have hmul := hadd.const_mul (1 / 2 : ℝ)
    have hfun : (fun y ↦ (1 / 2 : ℝ) * (φ₁ y + φ₀ y)) = midpointFn φ₁ φ₀ := by
      ext y; rw [midpointFn_def]; ring
    rwa [hfun] at hmul
  exact hfg.gradient

/-- Gradient of a difference of differentiable scalar functions. -/
theorem gradient_sub_fn {φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ φ₁ x) (h₀ : DifferentiableAt ℝ φ₀ x) :
    gradient (fun y ↦ φ₁ y - φ₀ y) x = gradient φ₁ x - gradient φ₀ x := by
  have hfg : HasGradientAt (fun y ↦ φ₁ y - φ₀ y) (gradient φ₁ x - gradient φ₀ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_iff_hasFDerivAt.mp h₁.hasGradientAt).fun_sub
      (hasGradientAt_iff_hasFDerivAt.mp h₀.hasGradientAt)
  exact hfg.gradient

end Operators

/-! ### Lemma 3.1: Discrete Surface-Area Energy Identity -/

section DiscreteLemmas

variable {d : ℕ}

/-- **Lemma 3.1**: For smooth scalar fields
$\phi^{n+1}, \phi^n \in C^2(\mathbb{R}^d)$ on a smooth bounded domain $\Omega \subset \mathbb{R}^d$
($d \ge 2$) and any $\varepsilon \ne 0$,
$$\int_\Omega f(\phi^{n+1}, \phi^n)(\phi^{n+1} - \phi^n)\,dx
  = S(\phi^{n+1}) - S(\phi^n)
    - \int_{\partial\Omega} \varepsilon\,\partial_{\mathbf{n}}\phi^{n+1/2}
      (\phi^{n+1} - \phi^n)\,ds.$$ -/
theorem discreteSurfaceEnergy_identity (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {ε : ℝ} (hε : ε ≠ 0)
    {φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₀ : ContDiff ℝ 2 φ₀) :
    ∫ x in Ω, discretePhaseCurvature ε φ₁ φ₀ x * (φ₁ x - φ₀ x) =
      surfaceAreaFunctional Ω ε φ₁ - surfaceAreaFunctional Ω ε φ₀ -
        ∫ x, ε * normalDeriv ρ (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)
          ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hmid : ContDiff ℝ 2 (midpointFn φ₁ φ₀) := contDiff_midpointFn hφ₁ hφ₀
  have hdiff : ContDiff ℝ 1 (fun x ↦ φ₁ x - φ₀ x) :=
    (hφ₁.of_le (by norm_num)).sub (hφ₀.of_le (by norm_num))
  have hgreen := greenFirstIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hmid hdiff
  have hgrad_cont : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 w →
      Continuous (gradient w) := fun hw ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hw.continuous_fderiv (by simp))
  have hpt : ∀ x,
      discretePhaseCurvature ε φ₁ φ₀ x * (φ₁ x - φ₀ x) =
        (-ε) * (Laplacian.laplacian (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)) +
          (doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε) := fun x ↦ by
    rw [discretePhaseCurvature_def, add_mul]
    have hdw := doubleWellDiscreteDeriv_mul_sub (φ₁ x) (φ₀ x)
    have hdiv : doubleWellDiscreteDeriv (φ₁ x) (φ₀ x) / ε * (φ₁ x - φ₀ x) =
        doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε := by
      field_simp [hε]
      linarith
    rw [hdiv]
    ring
  have hint_lap : IntegrableOn
      (fun x ↦ (-ε) * (Laplacian.laplacian (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x))) Ω :=
    ((continuous_const.mul (hmid.continuous_laplacian.mul hdiff.continuous)).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint_dw : IntegrableOn (fun x ↦ doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε) Ω :=
    (((((contDiff_doubleWell (k := 0)).continuous.comp hφ₁.continuous).div_const ε).sub
      (((contDiff_doubleWell (k := 0)).continuous.comp hφ₀.continuous).div_const ε)).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint_s1 : IntegrableOn (surfaceAreaDensity ε φ₁) Ω :=
    (((continuous_const.mul ((hgrad_cont hφ₁).norm.pow 2)).add
      (((contDiff_doubleWell (k := 0)).continuous.comp hφ₁.continuous).div_const ε)).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint_s0 : IntegrableOn (surfaceAreaDensity ε φ₀) Ω :=
    (((continuous_const.mul ((hgrad_cont hφ₀).norm.pow 2)).add
      (((contDiff_doubleWell (k := 0)).continuous.comp hφ₀.continuous).div_const ε)).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hinner_eq : ∀ x,
      ε * ⟪gradient (midpointFn φ₁ φ₀) x, gradient (fun y ↦ φ₁ y - φ₀ y) x⟫_ℝ =
        (ε / 2) * ‖gradient φ₁ x‖ ^ 2 - (ε / 2) * ‖gradient φ₀ x‖ ^ 2 := fun x ↦ by
    rw [gradient_midpointFn (hφ₁.differentiable (by simp) x) (hφ₀.differentiable (by simp) x),
      gradient_sub_fn (hφ₁.differentiable (by simp) x) (hφ₀.differentiable (by simp) x),
      real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (gradient φ₀ x) (gradient φ₁ x)]
    ring
  have hsurf_eq :
      ε * (∫ x, (φ₁ x - φ₀ x) * normalDeriv ρ (midpointFn φ₁ φ₀) x
        ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x, ε * normalDeriv ρ (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  have hvol_grad :
      ε * (∫ x in Ω, ⟪gradient (midpointFn φ₁ φ₀) x, gradient (fun y ↦ φ₁ y - φ₀ y) x⟫_ℝ) =
        ∫ x in Ω, ((ε / 2) * ‖gradient φ₁ x‖ ^ 2 - (ε / 2) * ‖gradient φ₀ x‖ ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hinner_eq x
  have hint_gdiff : IntegrableOn
      (fun x ↦ (ε / 2) * ‖gradient φ₁ x‖ ^ 2 - (ε / 2) * ‖gradient φ₀ x‖ ^ 2) Ω :=
    (((continuous_const.mul ((hgrad_cont hφ₁).norm.pow 2)).sub
      (continuous_const.mul ((hgrad_cont hφ₀).norm.pow 2))).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  calc ∫ x in Ω, discretePhaseCurvature ε φ₁ φ₀ x * (φ₁ x - φ₀ x)
      = ∫ x in Ω, ((-ε) * (Laplacian.laplacian (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)) +
          (doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε)) :=
        setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hpt x
    _ = (-ε) * (∫ x in Ω, Laplacian.laplacian (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)) +
          ∫ x in Ω, (doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε) := by
        rw [integral_add hint_lap hint_dw, integral_const_mul]
    _ = ε * (∫ x in Ω, ⟪gradient (midpointFn φ₁ φ₀) x, gradient (fun y ↦ φ₁ y - φ₀ y) x⟫_ℝ) -
          ε * (∫ x, (φ₁ x - φ₀ x) * normalDeriv ρ (midpointFn φ₁ φ₀) x
            ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          ∫ x in Ω, (doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε) := by
        rw [hgreen]; ring
    _ = (∫ x in Ω, ((ε / 2) * ‖gradient φ₁ x‖ ^ 2 - (ε / 2) * ‖gradient φ₀ x‖ ^ 2)) +
          (∫ x in Ω, (doubleWell (φ₁ x) / ε - doubleWell (φ₀ x) / ε)) -
          ∫ x, ε * normalDeriv ρ (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)
            ∂(TauCeti.PDE.surfaceMeasure Ω) := by
        rw [hvol_grad, hsurf_eq]; ring
    _ = (∫ x in Ω, (surfaceAreaDensity ε φ₁ x - surfaceAreaDensity ε φ₀ x)) -
          ∫ x, ε * normalDeriv ρ (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)
            ∂(TauCeti.PDE.surfaceMeasure Ω) := by
        rw [← integral_add hint_gdiff hint_dw]
        congr 1
        refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
        rw [surfaceAreaDensity_def, surfaceAreaDensity_def]
        ring
    _ = surfaceAreaFunctional Ω ε φ₁ - surfaceAreaFunctional Ω ε φ₀ -
          ∫ x, ε * normalDeriv ρ (midpointFn φ₁ φ₀) x * (φ₁ x - φ₀ x)
            ∂(TauCeti.PDE.surfaceMeasure Ω) := by
        rw [integral_sub hint_s1 hint_s0, surfaceAreaFunctional_def, surfaceAreaFunctional_def]

/-- Exact general version of Lemma 3.2 without assuming $f^{n+1/2} = 0$ on
$\partial\Omega$: Green's second identity yields an additional boundary integral
$\int_{\partial\Omega} f^{n+1/2} \partial_{\mathbf{n}}(\phi^{n+1} - \phi^n)\,ds$. -/
theorem discreteBendingEnergy_identity_general (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {ε : ℝ} (hε : ε ≠ 0)
    {φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ₁ : ContDiff ℝ 4 φ₁) (hφ₀ : ContDiff ℝ 4 φ₀) :
    ∫ x in Ω, discreteBendingVariation ε φ₁ φ₀ x * (φ₁ x - φ₀ x) =
      (∫ x in Ω, (1 / (2 * ε)) * (phaseCurvature ε φ₁ x ^ 2 - phaseCurvature ε φ₀ x ^ 2)) -
        (∫ x, normalDeriv ρ (midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀)) x *
            (φ₁ x - φ₀ x) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∫ x, midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀) x *
            normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  let f₁ := phaseCurvature ε φ₁
  let f₀ := phaseCurvature ε φ₀
  let fmid := midpointFn f₁ f₀
  have hf₁_cd : ContDiff ℝ 2 f₁ := contDiff_phaseCurvature (k := 2) ε hφ₁
  have hf₀_cd : ContDiff ℝ 2 f₀ := contDiff_phaseCurvature (k := 2) ε hφ₀
  have hfmid_cd : ContDiff ℝ 2 fmid := contDiff_midpointFn hf₁_cd hf₀_cd
  have hdiff_cd : ContDiff ℝ 2 (fun y ↦ φ₁ y - φ₀ y) :=
    (hφ₁.of_le (by norm_num)).sub (hφ₀.of_le (by norm_num))
  have hgreen2 := greenSecondIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hfmid_cd hdiff_cd
  have hlap_sub : ∀ x,
      Laplacian.laplacian (fun y ↦ φ₁ y - φ₀ y) x =
        Laplacian.laplacian φ₁ x - Laplacian.laplacian φ₀ x := fun x ↦ by
    have h1 : ContDiffAt ℝ 2 φ₁ x := (hφ₁.of_le (by norm_num)).contDiffAt
    have h0 : ContDiffAt ℝ 2 φ₀ x := (hφ₀.of_le (by norm_num)).contDiffAt
    have hadd := TauCeti.laplacian_eq_traceL (fun y ↦ φ₁ y - φ₀ y) x
    have h1' := TauCeti.laplacian_eq_traceL φ₁ x
    have h0' := TauCeti.laplacian_eq_traceL φ₀ x
    have hfd_sub : fderiv ℝ (fun y ↦ φ₁ y - φ₀ y) = fun y ↦ fderiv ℝ φ₁ y - fderiv ℝ φ₀ y := by
      ext y v
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v)
        (fderiv_fun_sub (hφ₁.differentiable (by simp) y) (hφ₀.differentiable (by simp) y))
    have hfd2_sub : fderiv ℝ (fderiv ℝ (fun y ↦ φ₁ y - φ₀ y)) x =
        fderiv ℝ (fderiv ℝ φ₁) x - fderiv ℝ (fderiv ℝ φ₀) x := by
      rw [hfd_sub]
      exact fderiv_fun_sub
        ((hφ₁.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)
        ((hφ₀.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)
    rw [hadd, h1', h0', hfd2_sub, map_sub]
  have hpt : ∀ x,
      discreteBendingVariation ε φ₁ φ₀ x * (φ₁ x - φ₀ x) =
        -(Laplacian.laplacian fmid x * (φ₁ x - φ₀ x) -
            Laplacian.laplacian (fun y ↦ φ₁ y - φ₀ y) x * fmid x) +
          (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2) := fun x ↦ by
    rw [discreteBendingVariation_def, hlap_sub x]
    have hdw2 := doubleWellDiscreteSecondDeriv_mul_sub (φ₁ x) (φ₀ x)
    have hf1_eq : f₁ x = -ε * Laplacian.laplacian φ₁ x + doubleWellDeriv (φ₁ x) / ε := rfl
    have hf0_eq : f₀ x = -ε * Laplacian.laplacian φ₀ x + doubleWellDeriv (φ₀ x) / ε := rfl
    have hfmid_eq : fmid x = (f₁ x + f₀ x) / 2 := rfl
    have hdiff_f : f₁ x - f₀ x =
        -ε * (Laplacian.laplacian φ₁ x - Laplacian.laplacian φ₀ x) +
          (doubleWellDeriv (φ₁ x) - doubleWellDeriv (φ₀ x)) / ε := by
      rw [hf1_eq, hf0_eq]; ring
    have halg : (doubleWellDiscreteSecondDeriv (φ₁ x) (φ₀ x) / ε ^ 2) * fmid x * (φ₁ x - φ₀ x) -
        (Laplacian.laplacian φ₁ x - Laplacian.laplacian φ₀ x) * fmid x =
        (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2) := by
      have hmid_mul : (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2) = (1 / ε) * fmid x * (f₁ x - f₀ x) := by
        rw [hfmid_eq]; ring
      rw [hmid_mul, hdiff_f]
      field_simp [hε]
      rw [hdw2]
      ring
    change (-Laplacian.laplacian fmid x +
        doubleWellDiscreteSecondDeriv (φ₁ x) (φ₀ x) / ε ^ 2 * fmid x) * (φ₁ x - φ₀ x) = _
    linarith
  have hint_g2 : IntegrableOn
      (fun x ↦ -(Laplacian.laplacian fmid x * (φ₁ x - φ₀ x) -
        Laplacian.laplacian (fun y ↦ φ₁ y - φ₀ y) x * fmid x)) Ω :=
    ((((hfmid_cd.continuous_laplacian.mul hdiff_cd.continuous).sub
      (hdiff_cd.continuous_laplacian.mul hfmid_cd.continuous)).neg).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint_sq : IntegrableOn
      (fun x ↦ (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2)) Ω :=
    ((continuous_const.mul ((hf₁_cd.continuous.pow 2).sub (hf₀_cd.continuous.pow 2))).continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgrad_cont : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 w →
      Continuous (gradient w) := fun hw ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hw.continuous_fderiv (by simp))
  have hout_cont : Continuous (outwardNormal ρ) := (hgrad_cont (hρ_cd.of_le (by simp))).neg
  have hsurf_int : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous h →
      Integrable h (TauCeti.PDE.surfaceMeasure Ω) := fun {h} hh ↦ by
    obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hh.continuousOn
    refine Integrable.of_bound hh.aestronglyMeasurable C ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact hC x hx
  have hs1 : Integrable (fun x ↦ (φ₁ x - φ₀ x) * normalDeriv ρ fmid x)
      (TauCeti.PDE.surfaceMeasure Ω) :=
    hsurf_int (hdiff_cd.continuous.mul
      ((hgrad_cont (hfmid_cd.of_le (by norm_num))).inner hout_cont))
  have hs2 : Integrable (fun x ↦ fmid x * normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x)
      (TauCeti.PDE.surfaceMeasure Ω) :=
    hsurf_int (hfmid_cd.continuous.mul
      ((hgrad_cont (hdiff_cd.of_le (by norm_num))).inner hout_cont))
  have hcomm_s1 : (∫ x, (φ₁ x - φ₀ x) * normalDeriv ρ fmid x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x, normalDeriv ρ fmid x * (φ₁ x - φ₀ x) ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  calc ∫ x in Ω, discreteBendingVariation ε φ₁ φ₀ x * (φ₁ x - φ₀ x)
      = ∫ x in Ω, (-(Laplacian.laplacian fmid x * (φ₁ x - φ₀ x) -
            Laplacian.laplacian (fun y ↦ φ₁ y - φ₀ y) x * fmid x) +
          (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2)) :=
        setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hpt x
    _ = -(∫ x in Ω, (Laplacian.laplacian fmid x * (φ₁ x - φ₀ x) -
            Laplacian.laplacian (fun y ↦ φ₁ y - φ₀ y) x * fmid x)) +
          ∫ x in Ω, (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2) := by
        rw [integral_add hint_g2 hint_sq, integral_neg]
    _ = -(∫ x, ((φ₁ x - φ₀ x) * normalDeriv ρ fmid x -
            fmid x * normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x)
            ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          ∫ x in Ω, (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2) := by
        rw [hgreen2]
    _ = (∫ x in Ω, (1 / (2 * ε)) * (f₁ x ^ 2 - f₀ x ^ 2)) -
          (∫ x, normalDeriv ρ fmid x * (φ₁ x - φ₀ x) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          ∫ x, fmid x * normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x
            ∂(TauCeti.PDE.surfaceMeasure Ω) := by
        rw [integral_sub hs1 hs2, hcomm_s1]
        ring

/-- **Lemma 3.2 (`\label{lma:2}`, repaired with boundary condition $f^{n+1/2} = 0$ on
$\partial\Omega$)**: Under the standing boundary condition $f^{n+1/2} = 0$ on $\partial\Omega$,
$$\int_\Omega g(\phi^{n+1}, \phi^n)(\phi^{n+1} - \phi^n)\,dx
  = \int_\Omega \frac{1}{2\varepsilon}((f^{n+1})^2 - (f^n)^2)\,dx
    - \int_{\partial\Omega} \partial_{\mathbf{n}} f^{n+1/2} (\phi^{n+1} - \phi^n)\,ds.$$ -/
theorem discreteBendingEnergy_identity (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {ε : ℝ} (hε : ε ≠ 0)
    {φ₁ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ₁ : ContDiff ℝ 4 φ₁) (hφ₀ : ContDiff ℝ 4 φ₀)
    (hf_bd : ∀ x ∈ frontier Ω,
      midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀) x = 0) :
    ∫ x in Ω, discreteBendingVariation ε φ₁ φ₀ x * (φ₁ x - φ₀ x) =
      (∫ x in Ω, (1 / (2 * ε)) * (phaseCurvature ε φ₁ x ^ 2 - phaseCurvature ε φ₀ x ^ 2)) -
        ∫ x, normalDeriv ρ (midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀)) x *
          (φ₁ x - φ₀ x) ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rw [discreteBendingEnergy_identity_general hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hε hφ₁ hφ₀]
  have hzero :
      ∫ x, midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀) x *
        normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    change midpointFn (phaseCurvature ε φ₁) (phaseCurvature ε φ₀) x *
      normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x = 0
    rw [hf_bd x hx, zero_mul]
  rw [hzero, add_zero]

/-- Sharpness counterexample for Lemma `\label{lma:2}` on the open unit disc
$B(0, 1) \subset \mathbb{R}^2$ with $\varepsilon = 1$, $\phi^n(x) = 0$, and
$\phi^{n+1}(x) = \frac{1}{2}\|x\|^2$ (which satisfies $-1 \le \phi^n, \phi^{n+1} \le 1$
everywhere on $B(0, 1)$): the omitted boundary term
$\int_{\partial B(0, 1)} f^{n+1/2} \partial_{\mathbf{n}}(\phi^{n+1} - \phi^n)\,ds$ is strictly
negative, so the identity of Lemma `\label{lma:2}` fails without $f^{n+1/2} = 0$ on
$\partial\Omega$. -/
theorem discreteBendingEnergy_counterexample_nonzero_boundary :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
    let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧
    ContDiff ℝ ∞ ρ ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧
    (∀ x ∈ frontier Ω, ρ x = 0) ∧
    (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧
    ContDiff ℝ 4 φ₀ ∧
    ContDiff ℝ 4 φ₁ ∧
    (∀ x ∈ Ω, φ₀ x ∈ Set.Icc (-1 : ℝ) 1 ∧ φ₁ x ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∫ x in Ω, discreteBendingVariation 1 φ₁ φ₀ x * (φ₁ x - φ₀ x)) ≠
      (∫ x in Ω, (1 / (2 * (1 : ℝ))) *
          (phaseCurvature 1 φ₁ x ^ 2 - phaseCurvature 1 φ₀ x ^ 2)) -
        ∫ x, normalDeriv ρ (midpointFn (phaseCurvature 1 φ₁) (phaseCurvature 1 φ₀)) x *
          (φ₁ x - φ₀ x) ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  intro Ω ρ φ₀ φ₁
  have hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hnormsq_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ := by
      ext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hρ_cd : ContDiff ℝ ∞ ρ := (contDiff_const.sub hnormsq_cd).div_const 2
  have hφ₀_cd : ContDiff ℝ 4 φ₀ := contDiff_const
  have hφ₁_cd : ContDiff ℝ 4 φ₁ := (contDiff_const.mul hnormsq_cd).of_le (by simp)
  have hfr_eq : ∀ x ∈ frontier Ω, ‖x‖ = 1 := fun x hx ↦ by
    have hcl : ‖x‖ ≤ 1 := by
      have h1 := Metric.closure_ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
        (ε := 1) hx.1
      simpa [Metric.mem_closedBall, dist_zero_right] using h1
    have hnot : ¬ ‖x‖ < 1 := by
      intro hlt
      exact hx.2 (hΩ.isOpen.interior_eq.symm ▸ (by simpa [Ω, Metric.mem_ball] using hlt))
    linarith
  have hgrad_normsq : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (fun y ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := fun x ↦ by
    have h := TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
    simpa only [sub_zero] using h
  have hgrad_ρ : ∀ x : EuclideanSpace ℝ (Fin 2), gradient ρ x = -x := fun x ↦ by
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [← hgrad_normsq x]
      exact (hnormsq_cd.differentiable (by simp) x).hasGradientAt
    have h2 : HasGradientAt ρ (-x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsub := (hasFDerivAt_const (1 : ℝ) x).fun_sub (hasGradientAt_iff_hasFDerivAt.mp h1)
      have hdiv := hsub.const_mul (1 / 2 : ℝ)
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (1 - ‖y‖ ^ 2)) = ρ := by
        ext y; change (1 / 2 : ℝ) * (1 - ‖y‖ ^ 2) = (1 - ‖y‖ ^ 2) / 2; ring
      rw [hfun] at hdiv
      refine hdiv.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    exact h2.gradient
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball] using hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    change 0 < (1 - ‖x‖ ^ 2) / 2
    linarith
  have hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0 := fun x hx ↦ by
    have h1 := hfr_eq x hx
    change (1 - ‖x‖ ^ 2) / 2 = 0
    rw [h1]; norm_num
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ by
    rw [hgrad_ρ x, norm_neg, hfr_eq x hx]
  have hgrad_φ₁ : ∀ x : EuclideanSpace ℝ (Fin 2), gradient φ₁ x = x := fun x ↦ by
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [← hgrad_normsq x]
      exact (hnormsq_cd.differentiable (by simp) x).hasGradientAt
    have h2 : HasGradientAt φ₁ x x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hmul := (hasGradientAt_iff_hasFDerivAt.mp h1).const_mul (1 / 2 : ℝ)
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = φ₁ := rfl
      rw [hfun] at hmul
      refine hmul.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    exact h2.gradient
  have hlap_φ₁ : ∀ x : EuclideanSpace ℝ (Fin 2), Laplacian.laplacian φ₁ x = 2 := fun x ↦ by
    have hdiv := TauCeti.PDE.divVec_gradient_eq_laplacian ((hφ₁_cd.of_le (by norm_num)).contDiffAt
      (x := x))
    rw [← hdiv]
    have hg : gradient φ₁ = id := funext hgrad_φ₁
    rw [hg, TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [fderiv_id]
  refine ⟨hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hφ₀_cd, hφ₁_cd, ?_, ?_⟩
  · intro x hx
    have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball] using hx
    refine ⟨by simp [φ₀], ?_⟩
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 ∈ Set.Icc (-1 : ℝ) 1
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · nlinarith [norm_nonneg x]
  · rw [discreteBendingEnergy_identity_general (by decide) hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      one_ne_zero hφ₁_cd hφ₀_cd]
    intro heq
    have hbd_zero :
        ∫ x, midpointFn (phaseCurvature 1 φ₁) (phaseCurvature 1 φ₀) x *
          normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
      linarith
    have hconst : ∀ x ∈ frontier Ω,
        midpointFn (phaseCurvature 1 φ₁) (phaseCurvature 1 φ₀) x *
          normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x = -(19 / 16 : ℝ) := fun x hx ↦ by
      have hx1 : ‖x‖ = 1 := hfr_eq x hx
      have hf0 : phaseCurvature 1 φ₀ x = 0 := by
        rw [phaseCurvature_def]
        have hlap0 : Laplacian.laplacian φ₀ x = 0 := by
          rw [← TauCeti.PDE.divVec_gradient_eq_laplacian
            ((hφ₀_cd.of_le (by norm_num)).contDiffAt (x := x))]
          have hg0 : gradient φ₀ = fun _ ↦ 0 := by
            ext y i
            change (gradient (fun _ ↦ (0 : ℝ)) y).ofLp i = 0
            simp [gradient]
          rw [hg0, TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]
          simp
        rw [hlap0]
        simp [φ₀]
      have hf1 : phaseCurvature 1 φ₁ x = -(19 / 8 : ℝ) := by
        rw [phaseCurvature_def, hlap_φ₁ x, doubleWellDeriv_def]
        change -1 * 2 + (((1 / 2 : ℝ) * ‖x‖ ^ 2) ^ 2 - 1) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) / 1 = _
        rw [hx1]; norm_num
      have hnd : normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x = 1 := by
        have hsub_eq : (fun y ↦ φ₁ y - φ₀ y) = φ₁ := by ext y; simp [φ₀]
        rw [hsub_eq, normalDeriv_def, outwardNormal_def, hgrad_ρ x, neg_neg, hgrad_φ₁ x,
          real_inner_self_eq_norm_sq, hx1]
        norm_num
      rw [midpointFn_def, hf1, hf0, hnd]
      norm_num
    have hsurf_eval :
        ∫ x, midpointFn (phaseCurvature 1 φ₁) (phaseCurvature 1 φ₀) x *
          normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x ∂(TauCeti.PDE.surfaceMeasure Ω) =
        -(19 / 16 : ℝ) * (TauCeti.PDE.surfaceMeasure Ω Set.univ).toReal := by
      have hae : (fun x ↦ midpointFn (phaseCurvature 1 φ₁) (phaseCurvature 1 φ₀) x *
          normalDeriv ρ (fun y ↦ φ₁ y - φ₀ y) x) =ᵐ[TauCeti.PDE.surfaceMeasure Ω]
          fun _ ↦ -(19 / 16 : ℝ) := by
        filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
        exact hconst x hx
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
      TauCeti.PDE.isFiniteMeasure_surfaceMeasure (by decide) hΩ
    have hx₀_fr : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ frontier Ω := by
      have hnorm1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      constructor
      · rw [Metric.mem_closure_iff]
        intro r hr
        let s : ℝ := max 0 (1 - r / 2)
        refine ⟨s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_, ?_⟩
        · simp only [Ω, Metric.mem_ball, dist_zero_right, norm_smul, hnorm1, mul_one,
            Real.norm_eq_abs]
          rw [abs_of_nonneg (le_max_left 0 _)]
          exact max_lt zero_lt_one (by linarith)
        · rw [dist_eq_norm]
          have hsub : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
              s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
              (1 - s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
            rw [sub_smul, one_smul]
          rw [hsub, norm_smul, hnorm1, mul_one, Real.norm_eq_abs]
          have h1s : 0 ≤ 1 - s := by
            have : s ≤ 1 := max_le zero_le_one (by linarith)
            linarith
          rw [abs_of_nonneg h1s]
          have : 1 - r / 2 ≤ s := le_max_right _ _
          linarith
      · rw [hΩ.isOpen.interior_eq]
        simp [Ω, Metric.mem_ball, hnorm1]
    have hpos_m : 0 < (TauCeti.PDE.surfaceMeasure Ω Set.univ).toReal := by
      have hball_pos := TauCeti.PDE.surfaceMeasure_ball_pos (by decide) hΩ hx₀_fr zero_lt_one
      have huniv_pos : 0 < TauCeti.PDE.surfaceMeasure Ω Set.univ :=
        hball_pos.trans_le (measure_mono (Set.subset_univ _))
      exact ENNReal.toReal_pos huniv_pos.ne' (measure_lt_top _ _).ne
    rw [hsurf_eval] at hbd_zero
    nlinarith

end DiscreteLemmas

end Papers.arxiv_2205_07190

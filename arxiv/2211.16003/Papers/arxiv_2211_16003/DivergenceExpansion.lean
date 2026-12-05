module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Pointwise Divergence Expansions and Flux Viscosity Equivalences

Establishes classical pointwise divergence identities for smooth functions with nonvanishing
gradients on $\mathbb{R}^N$, together with the equivalence between divergence-form flux viscosity
solutions and expanded second-order viscosity solutions on open domains
$\Omega \subset \mathbb{R}^N$ under $C^1(\Omega)$ regularity of variable coefficients and
exponents, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_16003.pointwiseDiv_smul_gradient`: product rule
  $\mathrm{div}(f \nabla \phi)(x) = \langle \nabla f(x), \nabla \phi(x) \rangle + f(x)\Delta\phi(x)$
  on `EuclideanSpace ℝ (Fin N)`.
* `Papers.arxiv_2211_16003.pointwiseDiv_pLaplaceFlux_eq`,
  `neg_pointwiseDiv_pLaplaceFlux_eq_zero_iff`: $p$-Laplace flux (`TauCeti.PDE.pLaplaceVec`)
  divergence expansion and classical solution equivalence.
* `Papers.arxiv_2211_16003.pointwiseDiv_ellipticDoublePhaseFlux_eq`,
  `neg_pointwiseDiv_ellipticDoublePhaseFlux_eq_zero_iff`,
  `norm_spaceGrad_rpow_two_sub_mul_pointwiseDiv_eq`: elliptic and normalized parabolic double phase
  flux divergence expansions and classical solution equivalence.
* `Papers.arxiv_2211_16003.pointwiseDiv_variableCoeffPLaplaceFlux_eq`,
  `neg_pointwiseDiv_variableCoeffPLaplaceFlux_eq_zero_iff`: variable-coefficient $p$-Laplace flux
  divergence expansion and classical solution equivalence.
* `Papers.arxiv_2211_16003.pointwiseDiv_variableExponentPLaplaceFlux_eq`,
  `neg_pointwiseDiv_variableExponentPLaplaceFlux_eq_zero_iff`: variable-exponent $p(x)$-Laplace
  flux divergence expansion and classical solution equivalence.
* `Papers.arxiv_2211_16003.isEllipticDoublePhaseFluxViscositySolution_iff`,
  `isVariableExponentPLaplaceFluxViscositySolution_iff`: equivalence of flux-divergence and
  expanded-operator viscosity solutions on open domains.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`):
* `\eqref{1-1}`, `\eqref{2-3}`,  (`main.tex:212-253`):
  `pointwiseDiv_ellipticDoublePhaseFlux_eq`,
  `neg_pointwiseDiv_ellipticDoublePhaseFlux_eq_zero_iff`,
  `isEllipticDoublePhaseFluxViscositySolution_iff`.
* `\eqref{1-6}` (`main.tex:143-145`):
  `norm_spaceGrad_rpow_two_sub_mul_pointwiseDiv_eq`.
* ,  (`main.tex:421-462`):
  `pointwiseDiv_pLaplaceFlux_eq`, `neg_pointwiseDiv_pLaplaceFlux_eq_zero_iff`,
  `pointwiseDiv_variableCoeffPLaplaceFlux_eq`,
  `neg_pointwiseDiv_variableCoeffPLaplaceFlux_eq_zero_iff`.
* `\eqref{3-1}`,  (`main.tex:468-496`):
  `pointwiseDiv_variableExponentPLaplaceFlux_eq`,
  `neg_pointwiseDiv_variableExponentPLaplaceFlux_eq_zero_iff`,
  `isVariableExponentPLaplaceFluxViscositySolution_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Laplacian

/-! ### Section 1: Divergence Product Rule and Gradient Calculus Helpers -/

section DivergenceCalculus

variable {N : ℕ}

private lemma pointwiseDiv_gradient_eq_laplacian (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    TauCeti.PDE.pointwiseDiv (∇ φ) x = Δ φ x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

private lemma pointwiseDiv_add {u v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ u y + v y) x =
      TauCeti.PDE.pointwiseDiv u x + TauCeti.PDE.pointwiseDiv v x := by
  rw [show (fun y ↦ u y + v y) = u + v from rfl, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_add hu hv,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Product rule for the pointwise divergence of a scalar multiple of a gradient on
$\mathbb{R}^N$: for $f$ differentiable at $x$ and $\phi$ of class $C^2$ at $x$,
$\mathrm{div}(f \nabla \phi)(x) = \langle \nabla f(x), \nabla \phi(x) \rangle +
f(x)\Delta \phi(x)$. -/
theorem pointwiseDiv_smul_gradient {f φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x)
    (hφ : ContDiffAt ℝ 2 φ x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ f y • ∇ φ y) x =
      ⟪∇ f x, ∇ φ x⟫_ℝ + f x * Δ φ x := by
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) x := hφ.hasFDerivAt_gradient.differentiableAt
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.trace_fderiv_smul hf hgrad_diff,
    inner_gradient_left, add_comm, ← TauCeti.PDE.pointwiseDiv_apply,
    pointwiseDiv_gradient_eq_laplacian]

private lemma hasGradientAt_mul_scalar {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {df dg x : EuclideanSpace ℝ (Fin N)} (hf : HasGradientAt f df x)
    (hg : HasGradientAt g dg x) :
    HasGradientAt (fun y ↦ f y * g y) (g x • df + f x • dg) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.mul hg using 1
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, smul_eq_mul]
  ring

private lemma hasGradientAt_norm_gradient_rpow (r : ℝ) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    HasGradientAt (fun y ↦ ‖∇ φ y‖ ^ r)
      ((r * ‖∇ φ x‖ ^ (r - 2)) • TauCeti.hessianOperator φ x (∇ φ x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (TauCeti.hasFDerivAt_norm_rpow_of_ne r hgrad).comp x hφ.hasFDerivAt_gradient
  have hsymm := hφ.isSelfAdjoint_hessianOperator
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsymm
  have hclm :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)))
          ((r * ‖∇ φ x‖ ^ (r - 2)) • TauCeti.hessianOperator φ x (∇ φ x)) =
        (((r * ‖∇ φ x‖ ^ (r - 2)) • innerSL ℝ (∇ φ x)).comp
          (TauCeti.hessianOperator φ x)) := by
    ext v
    have hsymm_eq :
        ⟪TauCeti.hessianOperator φ x (∇ φ x), v⟫_ℝ =
          ⟪∇ φ x, TauCeti.hessianOperator φ x v⟫_ℝ := hsymm (∇ φ x) v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, hsymm_eq]
  rw [hclm]
  exact h1

private lemma inner_hessian_gradient_eq_mul_normalizedInfLaplacian
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hgrad : ∇ φ x ≠ 0) :
    ⟪TauCeti.hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ =
      ‖∇ φ x‖ ^ 2 * EllipticPDE.normalizedInfinityLaplacian φ x := by
  have hnorm_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hsq_ne : ‖∇ φ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  rw [EllipticPDE.normalizedInfinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
    mul_div_cancel₀ _ hsq_ne]

private lemma rpow_sub_two_mul_sq {t : ℝ} (ht : 0 < t) (r : ℝ) :
    t ^ (r - 2) * t ^ 2 = t ^ r := by
  have h2 : (t ^ 2 : ℝ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
  rw [h2, ← Real.rpow_add ht]
  ring_nf

private lemma inner_gradient_norm_gradient_rpow (r : ℝ) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    ⟪∇ (fun y ↦ ‖∇ φ y‖ ^ r) x, ∇ φ x⟫_ℝ =
      r * ‖∇ φ x‖ ^ r * EllipticPDE.normalizedInfinityLaplacian φ x := by
  have hfg := hasGradientAt_norm_gradient_rpow r hφ hgrad
  rw [hfg.gradient, real_inner_smul_left,
    inner_hessian_gradient_eq_mul_normalizedInfLaplacian hgrad]
  have hnorm_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  calc
    (r * ‖∇ φ x‖ ^ (r - 2)) * (‖∇ φ x‖ ^ 2 * EllipticPDE.normalizedInfinityLaplacian φ x)
      = r * (‖∇ φ x‖ ^ (r - 2) * ‖∇ φ x‖ ^ 2) *
          EllipticPDE.normalizedInfinityLaplacian φ x := by ring
    _ = r * ‖∇ φ x‖ ^ r * EllipticPDE.normalizedInfinityLaplacian φ x := by
        rw [rpow_sub_two_mul_sq hnorm_pos r]

private lemma hasGradientAt_log_norm_gradient {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    HasGradientAt (fun y ↦ Real.log ‖∇ φ y‖)
      ((‖∇ φ x‖ ^ 2)⁻¹ • TauCeti.hessianOperator φ x (∇ φ x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (TauCeti.hasFDerivAt_log_norm_of_ne hgrad).comp x hφ.hasFDerivAt_gradient
  have hsymm := hφ.isSelfAdjoint_hessianOperator
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsymm
  have hclm :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)))
          ((‖∇ φ x‖ ^ 2)⁻¹ • TauCeti.hessianOperator φ x (∇ φ x)) =
        (((‖∇ φ x‖ ^ 2)⁻¹ • innerSL ℝ (∇ φ x)).comp (TauCeti.hessianOperator φ x)) := by
    ext v
    have hsymm_eq :
        ⟪TauCeti.hessianOperator φ x (∇ φ x), v⟫_ℝ =
          ⟪∇ φ x, TauCeti.hessianOperator φ x v⟫_ℝ := hsymm (∇ φ x) v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, hsymm_eq]
  rw [hclm]
  exact h1

private lemma hasGradientAt_norm_gradient_varRpow {p φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hp : DifferentiableAt ℝ p x)
    (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    HasGradientAt (fun y ↦ ‖∇ φ y‖ ^ (p y - 2))
      (‖∇ φ x‖ ^ (p x - 2) •
        (Real.log ‖∇ φ x‖ • ∇ p x +
          (p x - 2) • ((‖∇ φ x‖ ^ 2)⁻¹ • TauCeti.hessianOperator φ x (∇ φ x)))) x := by
  have hp_sub : HasGradientAt (fun y ↦ p y - 2) (∇ p x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [toDual_gradient] using hp.hasFDerivAt.sub_const (2 : ℝ)
  have hlog := hasGradientAt_log_norm_gradient hφ hgrad
  have hmul := hasGradientAt_mul_scalar hp_sub hlog
  have hexp :
      HasGradientAt (fun y ↦ Real.exp ((p y - 2) * Real.log ‖∇ φ y‖))
        (Real.exp ((p x - 2) * Real.log ‖∇ φ x‖) •
          (Real.log ‖∇ φ x‖ • ∇ p x +
            (p x - 2) • ((‖∇ φ x‖ ^ 2)⁻¹ • TauCeti.hessianOperator φ x (∇ φ x)))) x :=
    HasDerivAt.comp_hasGradientAt (g := fun y ↦ (p y - 2) * Real.log ‖∇ φ y‖)
      (Real.hasDerivAt_exp ((p x - 2) * Real.log ‖∇ φ x‖)) hmul
  have hnorm_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hrpow_x : Real.exp ((p x - 2) * Real.log ‖∇ φ x‖) = ‖∇ φ x‖ ^ (p x - 2) := by
    rw [Real.rpow_def_of_pos hnorm_pos, mul_comm]
  rw [hrpow_x] at hexp
  have hgrad_cont : ContinuousAt (fun y ↦ ‖∇ φ y‖) x :=
    continuous_norm.continuousAt.comp hφ.hasFDerivAt_gradient.continuousAt
  have hev_pos : ∀ᶠ y in 𝓝 x, 0 < ‖∇ φ y‖ := hgrad_cont.eventually (lt_mem_nhds hnorm_pos)
  have hev_eq :
      (fun y ↦ ‖∇ φ y‖ ^ (p y - 2)) =ᶠ[𝓝 x]
        fun y ↦ Real.exp ((p y - 2) * Real.log ‖∇ φ y‖) := by
    filter_upwards [hev_pos] with y hy
    rw [Real.rpow_def_of_pos hy, mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt] at hexp ⊢
  exact hexp.congr_of_eventuallyEq hev_eq

end DivergenceCalculus

/-! ### Section 2: Pointwise Divergence Expansions of Flux Operators -/

section FluxExpansions

variable {N : ℕ}

/-- Pointwise divergence expansion of the standard $p$-Laplace flux
$|\nabla \phi|^{p-2}\nabla \phi$ at a point $x \in \mathbb{R}^N$ where $\phi$ is $C^2$ and
$\nabla \phi(x) \neq 0$:
$-\mathrm{div}(|\nabla \phi|^{p-2}\nabla \phi)(x) =
-\|\nabla \phi(x)\|^{p-2}((p - 2)\Delta_\infty \phi(x) + \Delta \phi(x))$. -/
theorem pointwiseDiv_pLaplaceFlux_eq (p : ℝ) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x =
      -‖∇ φ x‖ ^ (p - 2) * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) := by
  have hfun : (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) =
      fun y ↦ ‖∇ φ y‖ ^ (p - 2) • ∇ φ y :=
    funext fun y ↦ TauCeti.PDE.pLaplaceVec_def p (∇ φ y)
  have hf_diff : DifferentiableAt ℝ (fun y ↦ ‖∇ φ y‖ ^ (p - 2)) x :=
    (hasGradientAt_norm_gradient_rpow (p - 2) hφ hgrad).differentiableAt
  rw [hfun, pointwiseDiv_smul_gradient hf_diff hφ,
    inner_gradient_norm_gradient_rpow (p - 2) hφ hgrad]
  ring

/-- Classical smooth solution equivalence for the $p$-Laplace flux at $x \in \mathbb{R}^N$ with
$\nabla u(x) \neq 0$. -/
theorem neg_pointwiseDiv_pLaplaceFlux_eq_zero_iff (p : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (hgrad : ∇ u x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ u y)) x = 0 ↔
      -((p - 2) * EllipticPDE.normalizedInfinityLaplacian u x + Δ u x) = 0 := by
  have hrpow_ne : (‖∇ u x‖ ^ (p - 2) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2)).ne'
  rw [pointwiseDiv_pLaplaceFlux_eq p hu hgrad,
    show -‖∇ u x‖ ^ (p - 2) * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian u x + Δ u x) =
      ‖∇ u x‖ ^ (p - 2) * (-((p - 2) * EllipticPDE.normalizedInfinityLaplacian u x + Δ u x))
        by ring,
    mul_eq_zero]
  simp [hrpow_ne]

/-- Pointwise divergence expansion of the variable-coefficient $p$-Laplace flux
$\tilde{a}(y)|\nabla \phi(y)|^{p-2}\nabla \phi(y)$ at a point $x \in \mathbb{R}^N$ where
$\tilde{a}$ is differentiable, $\phi$ is $C^2$, and $\nabla \phi(x) \neq 0$. -/
theorem pointwiseDiv_variableCoeffPLaplaceFlux_eq (p : ℝ)
    {aTilde φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (haTilde : DifferentiableAt ℝ aTilde x) (hφ : ContDiffAt ℝ 2 φ x)
    (hgrad : ∇ φ x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux p aTilde φ) x =
      -‖∇ φ x‖ ^ (p - 2) *
        (aTilde x * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) +
          ⟪∇ aTilde x, ∇ φ x⟫_ℝ) := by
  have hfun :
      variableCoeffPLaplaceFlux p aTilde φ =
        fun y ↦ (aTilde y * ‖∇ φ y‖ ^ (p - 2)) • ∇ φ y := by
    ext y
    rw [variableCoeffPLaplaceFlux_def, TauCeti.PDE.pLaplaceVec_def, smul_smul]
  have hrpow_grad := hasGradientAt_norm_gradient_rpow (p - 2) hφ hgrad
  have hprod_grad := hasGradientAt_mul_scalar haTilde.hasGradientAt hrpow_grad
  rw [hfun, pointwiseDiv_smul_gradient hprod_grad.differentiableAt hφ, hprod_grad.gradient,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_hessian_gradient_eq_mul_normalizedInfLaplacian hgrad]
  have hnorm_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hexp : ‖∇ φ x‖ ^ (p - 2 - 2) * ‖∇ φ x‖ ^ 2 = ‖∇ φ x‖ ^ (p - 2) :=
    rpow_sub_two_mul_sq hnorm_pos (p - 2)
  linear_combination
    -(aTilde x * (p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x) * hexp

/-- Classical smooth solution equivalence for the variable-coefficient $p$-Laplace flux at
$x \in \mathbb{R}^N$ with $\nabla u(x) \neq 0$. -/
theorem neg_pointwiseDiv_variableCoeffPLaplaceFlux_eq_zero_iff (p : ℝ)
    {aTilde u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (haTilde : DifferentiableAt ℝ aTilde x) (hu : ContDiffAt ℝ 2 u x)
    (hgrad : ∇ u x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux p aTilde u) x = 0 ↔
      -aTilde x * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian u x + Δ u x) -
        ⟪∇ aTilde x, ∇ u x⟫_ℝ = 0 := by
  have hrpow_ne : (‖∇ u x‖ ^ (p - 2) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2)).ne'
  rw [pointwiseDiv_variableCoeffPLaplaceFlux_eq p haTilde hu hgrad,
    show -‖∇ u x‖ ^ (p - 2) *
        (aTilde x * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian u x + Δ u x) +
          ⟪∇ aTilde x, ∇ u x⟫_ℝ) =
      ‖∇ u x‖ ^ (p - 2) *
        (-aTilde x * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian u x + Δ u x) -
          ⟪∇ aTilde x, ∇ u x⟫_ℝ) by ring,
    mul_eq_zero]
  simp [hrpow_ne]

/-- Pointwise divergence expansion of the elliptic double phase flux
$|\nabla \phi|^{p-2}\nabla \phi + a(y)|\nabla \phi|^{q-2}\nabla \phi$ at $x \in \mathbb{R}^N$
where $a$ is differentiable, $\phi$ is $C^2$, and $\nabla \phi(x) \neq 0$:
$-\mathrm{div}(|\nabla \phi|^{p-2}\nabla \phi + a|\nabla \phi|^{q-2}\nabla \phi)(x) =
\|\nabla \phi(x)\|^{p-2} L_{p,q,a}\phi(x)$. -/
theorem pointwiseDiv_ellipticDoublePhaseFlux_eq (p q : ℝ)
    {a φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (ha : DifferentiableAt ℝ a x) (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a φ) x =
      ‖∇ φ x‖ ^ (p - 2) * ellipticDoublePhaseOp p q (a x) (∇ a x) φ x := by
  have hdecomp :
      ellipticDoublePhaseFlux p q a φ =
        fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y) + variableCoeffPLaplaceFlux q a φ y := by
    ext y
    rw [ellipticDoublePhaseFlux_def, variableCoeffPLaplaceFlux_def]
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) x := hφ.hasFDerivAt_gradient.differentiableAt
  have hp_diff : DifferentiableAt ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x := by
    rw [show (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) =
        fun y ↦ ‖∇ φ y‖ ^ (p - 2) • ∇ φ y from
      funext fun y ↦ TauCeti.PDE.pLaplaceVec_def p (∇ φ y)]
    exact (hasGradientAt_norm_gradient_rpow (p - 2) hφ hgrad).differentiableAt.smul hgrad_diff
  have hq_diff : DifferentiableAt ℝ (variableCoeffPLaplaceFlux q a φ) x := by
    rw [show variableCoeffPLaplaceFlux q a φ = fun y ↦ (a y * ‖∇ φ y‖ ^ (q - 2)) • ∇ φ y from
      funext fun y ↦ by rw [variableCoeffPLaplaceFlux_def, TauCeti.PDE.pLaplaceVec_def, smul_smul]]
    exact (ha.mul (hasGradientAt_norm_gradient_rpow (q - 2) hφ hgrad).differentiableAt).smul
      hgrad_diff
  have hdiv_add :
      -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a φ) x =
        -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x +
          (-TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux q a φ) x) := by
    rw [hdecomp, pointwiseDiv_add hp_diff hq_diff]
    ring
  rw [hdiv_add, pointwiseDiv_pLaplaceFlux_eq p hφ hgrad,
    pointwiseDiv_variableCoeffPLaplaceFlux_eq q ha hφ hgrad, ellipticDoublePhaseOp_def]
  have hnorm_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hrpow_mul : ‖∇ φ x‖ ^ (p - 2) * ‖∇ φ x‖ ^ (q - p) = ‖∇ φ x‖ ^ (q - 2) := by
    rw [← Real.rpow_add hnorm_pos]
    ring_nf
  linear_combination
    (a x * ((q - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) +
      ⟪∇ a x, ∇ φ x⟫_ℝ) * hrpow_mul

/-- Classical smooth solution equivalence for the elliptic double phase equation: at a point
$x \in \mathbb{R}^N$ where $a$ is differentiable, $u$ is $C^2$, and $\nabla u(x) \neq 0$,
$-\mathrm{div}(|\nabla u|^{p-2}\nabla u + a|\nabla u|^{q-2}\nabla u)(x) = 0$ holds if and only if
the expanded double phase operator vanishes at $x$. -/
theorem neg_pointwiseDiv_ellipticDoublePhaseFlux_eq_zero_iff (p q : ℝ)
    {a u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 2 u x) (hgrad : ∇ u x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a u) x = 0 ↔
      ellipticDoublePhaseOp p q (a x) (∇ a x) u x = 0 := by
  have hrpow_ne : (‖∇ u x‖ ^ (p - 2) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2)).ne'
  rw [pointwiseDiv_ellipticDoublePhaseFlux_eq p q ha hu hgrad, mul_eq_zero]
  simp [hrpow_ne]

/-- Normalized spatial divergence expansion for the parabolic double phase operator: when the
spatial coefficient slice $y \mapsto a(y, t)$ is differentiable at $x$, the spatial slice
$y \mapsto \phi(y, t)$ is $C^2$ at $x$, and $\nabla_x \phi(x, t) \neq 0$,
$\|\nabla_x \phi(x, t)\|^{2 - p} \mathrm{div}_x(|\nabla_x \phi|^{p-2}\nabla_x \phi +
a(\cdot, t)|\nabla_x \phi|^{q-2}\nabla_x \phi)(x)$ coincides with `parabolicDoublePhaseRHS`. -/
theorem norm_spaceGrad_rpow_two_sub_mul_pointwiseDiv_eq (p q : ℝ)
    {a φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (ha : DifferentiableAt ℝ (spaceSlice a t) x)
    (hφ : ContDiffAt ℝ 2 (spaceSlice φ t) x) (hgrad : spaceGrad φ x t ≠ 0) :
    ‖spaceGrad φ x t‖ ^ (2 - p) *
        TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q (spaceSlice a t) (spaceSlice φ t))
          x =
      parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t := by
  have hgrad' : ∇ (spaceSlice φ t) x ≠ 0 := by rwa [← spaceGrad_def]
  have hdiv := pointwiseDiv_ellipticDoublePhaseFlux_eq p q ha hφ hgrad'
  have hpos : 0 < ‖∇ (spaceSlice φ t) x‖ := norm_pos_iff.mpr hgrad'
  have hmul : ‖∇ (spaceSlice φ t) x‖ ^ (2 - p) * ‖∇ (spaceSlice φ t) x‖ ^ (p - 2) = 1 := by
    rw [← Real.rpow_add hpos]
    simp
  have hdiv' :
      TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q (spaceSlice a t) (spaceSlice φ t)) x =
        -(‖∇ (spaceSlice φ t) x‖ ^ (p - 2) *
          ellipticDoublePhaseOp p q (spaceSlice a t x) (∇ (spaceSlice a t) x)
            (spaceSlice φ t) x) := by
    linarith
  rw [spaceGrad_def, spaceGrad_def, hdiv', parabolicDoublePhaseRHS_def,
    ellipticDoublePhaseOp_def, spaceNormalizedInfLaplacian_def, spaceLaplacian_def, spaceGrad_def,
    spaceSlice_def]
  linear_combination
    (((p - 2) * EllipticPDE.normalizedInfinityLaplacian (spaceSlice φ t) x +
        Δ (spaceSlice φ t) x) +
      a (x, t) * ‖∇ (spaceSlice φ t) x‖ ^ (q - p) *
        ((q - 2) * EllipticPDE.normalizedInfinityLaplacian (spaceSlice φ t) x +
          Δ (spaceSlice φ t) x) +
      ‖∇ (spaceSlice φ t) x‖ ^ (q - p) * ⟪∇ (spaceSlice a t) x, ∇ (spaceSlice φ t) x⟫_ℝ) * hmul

/-- Pointwise divergence expansion of the variable-exponent $p(x)$-Laplace flux
$|\nabla \phi(y)|^{p(y)-2}\nabla \phi(y)$ at $x \in \mathbb{R}^N$ where $p$ is differentiable,
$\phi$ is $C^2$, and $\nabla \phi(x) \neq 0$:
$-\mathrm{div}(|\nabla \phi|^{p(\cdot)-2}\nabla \phi)(x) =
\|\nabla \phi(x)\|^{p(x)-2} L_{p(\cdot)}\phi(x)$. -/
theorem pointwiseDiv_variableExponentPLaplaceFlux_eq
    {p φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp : DifferentiableAt ℝ p x) (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (variableExponentPLaplaceFlux p φ) x =
      ‖∇ φ x‖ ^ (p x - 2) * variableExponentPLaplaceOp p φ x := by
  have hfun :
      variableExponentPLaplaceFlux p φ = fun y ↦ ‖∇ φ y‖ ^ (p y - 2) • ∇ φ y := by
    ext y
    rw [variableExponentPLaplaceFlux_def, TauCeti.PDE.pLaplaceVec_def]
  have hvar_grad := hasGradientAt_norm_gradient_varRpow hp hφ hgrad
  have hgnorm : ‖∇ φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  rw [hfun, pointwiseDiv_smul_gradient hvar_grad.differentiableAt hφ, hvar_grad.gradient,
    real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, variableExponentPLaplaceOp_def,
    EllipticPDE.normalizedInfinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def]
  field_simp [hgnorm]
  ring

/-- Classical smooth solution equivalence for the variable-exponent $p(x)$-Laplace equation at
$x \in \mathbb{R}^N$ where $p$ is differentiable, $u$ is $C^2$, and $\nabla u(x) \neq 0$. -/
theorem neg_pointwiseDiv_variableExponentPLaplaceFlux_eq_zero_iff
    {p u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp : DifferentiableAt ℝ p x) (hu : ContDiffAt ℝ 2 u x) (hgrad : ∇ u x ≠ 0) :
    -TauCeti.PDE.pointwiseDiv (variableExponentPLaplaceFlux p u) x = 0 ↔
      variableExponentPLaplaceOp p u x = 0 := by
  have hrpow_ne : (‖∇ u x‖ ^ (p x - 2) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p x - 2)).ne'
  rw [pointwiseDiv_variableExponentPLaplaceFlux_eq hp hu hgrad, mul_eq_zero]
  simp [hrpow_ne]

end FluxExpansions

/-! ### Section 3: Equivalence of Flux-Divergence and Expanded Viscosity Solutions -/

section ViscosityEquivalences

variable {N : ℕ}

private lemma mul_nonpos_iff_of_pos_left_aux {c b : ℝ} (hc : 0 < c) :
    c * b ≤ 0 ↔ b ≤ 0 :=
  ⟨fun h ↦ nonpos_of_mul_nonpos_right h hc, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h⟩

/-- On an open domain $\Omega \subset \mathbb{R}^N$ with $a \in C^1(\Omega)$, divergence-form flux
viscosity solutions of $-\mathrm{div}(|\nabla u|^{p-2}\nabla u + a(x)|\nabla u|^{q-2}\nabla u) = 0$
coincide with expanded-operator viscosity solutions. -/
theorem isEllipticDoublePhaseFluxViscositySolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (p q : ℝ)
    {a : EuclideanSpace ℝ (Fin N) → ℝ} (ha_c1 : ContDiffOn ℝ 1 a Ω)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsEllipticDoublePhaseFluxViscositySolution Ω p q a u ↔
      IsEllipticDoublePhaseViscositySolution Ω p q a u := by
  rw [isEllipticDoublePhaseFluxViscositySolution_def, isEllipticDoublePhaseViscositySolution_def,
    isEllipticDoublePhaseViscositySupersolution_def,
    isEllipticDoublePhaseViscositySubsolution_def]
  have hdiv : ∀ {x : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiffOn ℝ 2 φ Ω → ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a φ) x =
        ‖∇ φ x‖ ^ (p - 2) * ellipticDoublePhaseOp p q (a x) (∇ a x) φ x := by
    intro x hx φ hφ hgrad
    have hΩ_nhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
    have ha_diff := ((ha_c1 x hx).differentiableWithinAt one_ne_zero).differentiableAt hΩ_nhds
    exact pointwiseDiv_ellipticDoublePhaseFlux_eq p q ha_diff (hφ.contDiffAt hΩ_nhds) hgrad
  refine and_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hdiv hx hφ hgrad,
      mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2))]
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hdiv hx hφ hgrad,
      mul_nonpos_iff_of_pos_left_aux (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2))]

/-- On an open domain $\Omega \subset \mathbb{R}^N$ with $p \in C^1(\Omega)$, divergence-form flux
viscosity solutions of $-\mathrm{div}(|\nabla u|^{p(x)-2}\nabla u) = 0$ coincide with
expanded-operator viscosity solutions. -/
theorem isVariableExponentPLaplaceFluxViscositySolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {p : EuclideanSpace ℝ (Fin N) → ℝ} (hp_c1 : ContDiffOn ℝ 1 p Ω)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVariableExponentPLaplaceFluxViscositySolution Ω p u ↔
      IsVariableExponentPLaplaceViscositySolution Ω p u := by
  rw [isVariableExponentPLaplaceFluxViscositySolution_def,
    isVariableExponentPLaplaceViscositySolution_def]
  have hdiv : ∀ {x : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiffOn ℝ 2 φ Ω → ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (variableExponentPLaplaceFlux p φ) x =
        ‖∇ φ x‖ ^ (p x - 2) * variableExponentPLaplaceOp p φ x := by
    intro x hx φ hφ hgrad
    have hΩ_nhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
    have hp_diff := ((hp_c1 x hx).differentiableWithinAt one_ne_zero).differentiableAt hΩ_nhds
    exact pointwiseDiv_variableExponentPLaplaceFlux_eq hp_diff (hφ.contDiffAt hΩ_nhds) hgrad
  refine and_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hdiv hx hφ hgrad,
      mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p x - 2))]
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hdiv hx hφ hgrad,
      mul_nonpos_iff_of_pos_left_aux (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p x - 2))]

end ViscosityEquivalences

end Papers.arxiv_2211_16003

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2206_09709.Kernel

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Target Gibbs Measures, Mirrored Stein Operator, and MSVGD Dynamics

Canonical dual and primal target Gibbs distributions, score-free mirrored Stein operator direction
and Mirrored Stein Fisher information (together with its upper bound in terms of the expected
potential gradient norm), and population-limit and finite-particle MSVGD dynamics, following Lukang
Sun and Peter Richtárik (`arXiv:2206.09709v1`).

## Main declarations

* Target Gibbs measures: `unnormGibbsMeasure`, `gibbsMeasure`, `primalGibbsMeasure`,
  `gibbsMeasure_eq_unnormGibbsMeasure`, `isProbabilityMeasure_gibbsMeasure`,
  `gibbsMeasure_eq_unnormGibbsMeasure_add_log`, `isProbabilityMeasure_primalGibbsMeasure`,
  `primalGibbsMeasure_compl_interior_eq_zero`, `map_gradient_primalGibbsMeasure`.
* Mirrored Stein operator & Fisher information bound: `mirroredSteinIntegrand`,
  `mirroredSteinDir`, `mirroredSteinInfo`, `norm_mirroredSteinIntegrand_le`,
  `integrable_mirroredSteinIntegrand`, `mirroredSteinDir_eq_integral`,
  `inner_mirroredSteinDir_eq_integral`, `norm_mirroredSteinDir_le`, `sqrt_mirroredSteinInfo_le`.
* Population-limit and empirical MSVGD dynamics: `msvgdPushforward`, `msvgdDualStep`,
  `msvgdStep`, `msvgdIter`, `sqrt_mirroredSteinInfo_msvgdIter_le`, `empiricalMeasure`,
  `empiricalMeasure_map_gradient`, `mirroredSteinDir_empiricalMeasure`,
  `msvgdStep_empiricalMeasure`.

## Source correspondence

* `\label{sec:prelimi}`, `\label{alg:1}` (`arxiv.tex`):
  `unnormGibbsMeasure`, `gibbsMeasure`, `primalGibbsMeasure`, `mirroredSteinIntegrand`,
  `mirroredSteinDir`, `mirroredSteinInfo`, `msvgdPushforward`, `msvgdDualStep`, `msvgdStep`,
  `msvgdIter`, `empiricalMeasure`, `msvgdStep_empiricalMeasure`.
* `\label{eq:phi'(0)}` (`arxiv.tex`):
  `inner_mirroredSteinDir_eq_integral`.
* `\label{lem:A3impliesA3}`, `\label{eq:gmun}` (`arxiv.tex`):
  `norm_mirroredSteinDir_le`, `sqrt_mirroredSteinInfo_le`,
  `sqrt_mirroredSteinInfo_msvgdIter_le`.

## Implementation notes

* `\label{lem:A3impliesA3}` writes `\mathbb{E}_{X \sim \bar{\mu}_n}[\|\nabla V(X)\|]` with Bochner
  integrability tacit; because totalized Lean integrals vanish on non-integrable functions,
  `Integrable (fun x ↦ ‖gradient V x‖)` is required explicitly on `sqrt_mirroredSteinInfo_le` and
  discharged automatically in downstream theorems from finite Wasserstein moments and polynomial
  gradient growth.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open MeasureTheory Set InnerProductSpace
open scoped Matrix Gradient ENNReal BigOperators

section TargetAndDynamics

variable {d : ℕ}

/-! ### Target Gibbs measures in dual and primal spaces -/

/-- Unnormalized Gibbs measure `exp(-V(x)) dx` on the dual space `ℝ^d` with respect to `volume`. -/
def unnormGibbsMeasure (V : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))

theorem unnormGibbsMeasure_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    unnormGibbsMeasure V = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by rfl

/-- Normalized Gibbs probability measure `π̄ ∝ exp(-V(x)) dx` on the dual space `ℝ^d`. -/
def gibbsMeasure (V : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (unnormGibbsMeasure V Set.univ)⁻¹ • unnormGibbsMeasure V

theorem gibbsMeasure_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure V = (unnormGibbsMeasure V Set.univ)⁻¹ • unnormGibbsMeasure V := by rfl

/-- Primal target measure `π = (∇Ψ*)_# π̄` on `Ω ⊆ ℝ^d` corresponding to `gibbsMeasure V`. -/
def primalGibbsMeasure (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (gibbsMeasure V).map (gradient ΨStar)

theorem primalGibbsMeasure_def (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) :
    primalGibbsMeasure ΨStar V = (gibbsMeasure V).map (gradient ΨStar) := by rfl

/-- When `unnormGibbsMeasure V` is already normalized, `gibbsMeasure V = unnormGibbsMeasure V`. -/
theorem gibbsMeasure_eq_unnormGibbsMeasure (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [IsProbabilityMeasure (unnormGibbsMeasure V)] :
    gibbsMeasure V = unnormGibbsMeasure V := by simp [gibbsMeasure]

private theorem integral_exp_neg_pos {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) : 0 < ∫ x, Real.exp (-V x) := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos (-V x)).le) hZ]
  have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-V x)) =
      Set.univ := by ext x; simp [(Real.exp_pos (-V x)).ne']
  rw [hsupp]; exact isOpen_univ.measure_pos volume Set.univ_nonempty

private theorem unnormGibbsMeasure_univ_eq_ofReal {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    unnormGibbsMeasure V Set.univ = ENNReal.ofReal (∫ x, Real.exp (-V x)) := by
  rw [unnormGibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hZ (ae_of_all _ fun x ↦ (Real.exp_pos (-V x)).le)]

/-- Whenever `exp(-V)` is integrable on `ℝ^d`, `gibbsMeasure V` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    IsProbabilityMeasure (gibbsMeasure V) := by
  refine ⟨?_⟩
  rw [gibbsMeasure, smul_apply, smul_eq_mul, unnormGibbsMeasure_univ_eq_ofReal hZ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (integral_exp_neg_pos hZ)).ne'
    ENNReal.ofReal_ne_top

/-- Absorbing `log(∫ exp(-V(y)) dy)` into `V` turns `gibbsMeasure V` into `unnormGibbsMeasure`. -/
theorem gibbsMeasure_eq_unnormGibbsMeasure_add_log {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    gibbsMeasure V = unnormGibbsMeasure (fun x ↦ V x + Real.log (∫ y, Real.exp (-V y))) := by
  set Z := ∫ y, Real.exp (-V y)
  have hZpos : 0 < Z := integral_exp_neg_pos hZ
  ext s hs
  rw [gibbsMeasure, smul_apply, smul_eq_mul, unnormGibbsMeasure_univ_eq_ofReal hZ,
    unnormGibbsMeasure, unnormGibbsMeasure, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul'' _ hZ.aemeasurable.ennreal_ofReal.restrict]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hexp : Real.exp (-(V x + Real.log Z)) = Z⁻¹ * Real.exp (-V x) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZpos, mul_comm]
  rw [hexp, ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), ENNReal.ofReal_inv_of_pos hZpos]

/-- Whenever `exp(-V)` is integrable on `ℝ^d`, `primalGibbsMeasure ΨStar V` is a probability
measure. -/
theorem isProbabilityMeasure_primalGibbsMeasure (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    IsProbabilityMeasure (primalGibbsMeasure ΨStar V) := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  rw [primalGibbsMeasure]; exact inferInstance

/-- Under `IsMirrorMap Ω Ψ ΨStar K`, `primalGibbsMeasure ΨStar V` assigns zero mass to
`(interior Ω)ᶜ`. -/
theorem primalGibbsMeasure_compl_interior_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    primalGibbsMeasure ΨStar V (interior Ω)ᶜ = 0 :=
  hΨ.map_gradient_psiStar_compl_interior_eq_zero (gibbsMeasure V)

/-- Pushing `primalGibbsMeasure ΨStar V` forward along `∇Ψ` recovers `gibbsMeasure V`. -/
theorem map_gradient_primalGibbsMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    (primalGibbsMeasure ΨStar V).map (gradient Ψ) = gibbsMeasure V :=
  hΨ.map_gradient_psi_map_gradient_psiStar (gibbsMeasure V)

/-! ### Canonical Stein operator direction and discrepancy -/

section SteinDefs

variable (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- Pointwise mirrored Stein operator integrand `x ↦ ∇V(x) ⊗ k_Ψ(x, ·) - ∇_x k_Ψ(x, ·)` in
`H₀^d = PiLp 2 (fun _ : Fin d ↦ H₀)`. -/
def mirroredSteinIntegrand (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : PiLp 2 (fun _ : Fin d ↦ H₀) :=
  WithLp.toLp 2 (fun i ↦ gradient V x i • mirroredKerFeature H₀ ΨStar x -
    fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (EuclideanSpace.basisFun (Fin d) ℝ i))

/-- Canonical dual MSVGD update direction `g_{μ̄} ∈ H₀^d`, defined coordinatewise by integrating
`mirroredSteinIntegrand H₀ ΨStar V` against `μ̄`. -/
def mirroredSteinDir (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) : PiLp 2 (fun _ : Fin d ↦ H₀) :=
  WithLp.toLp 2 (fun i ↦ ∫ x, mirroredSteinIntegrand H₀ ΨStar V x i ∂μBar)

/-- Canonical score-free Mirrored Stein discrepancy `I_MStein(μ | π) = ‖g_{(∇Ψ)_# μ}‖_{H₀^d}²`. -/
def mirroredSteinInfo (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ‖mirroredSteinDir H₀ ΨStar V (μ.map (gradient Ψ))‖ ^ 2

end SteinDefs

section SteinOperator

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

theorem mirroredSteinIntegrand_def (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mirroredSteinIntegrand H₀ ΨStar V x = WithLp.toLp 2 (fun i ↦
      gradient V x i • mirroredKerFeature H₀ ΨStar x -
        fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (EuclideanSpace.basisFun (Fin d) ℝ i)) := by rfl

@[simp, grind =]
theorem mirroredSteinIntegrand_apply (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    mirroredSteinIntegrand H₀ ΨStar V x i = gradient V x i • mirroredKerFeature H₀ ΨStar x -
      fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (EuclideanSpace.basisFun (Fin d) ℝ i) := by rfl

theorem mirroredSteinDir_def (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) :
    mirroredSteinDir H₀ ΨStar V μBar =
      WithLp.toLp 2 (fun i ↦ ∫ x, mirroredSteinIntegrand H₀ ΨStar V x i ∂μBar) := by rfl

@[simp, grind =]
theorem mirroredSteinDir_apply (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    mirroredSteinDir H₀ ΨStar V μBar i = ∫ x, mirroredSteinIntegrand H₀ ΨStar V x i ∂μBar := by rfl

theorem mirroredSteinInfo_def (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    mirroredSteinInfo H₀ Ψ ΨStar V μ =
      ‖mirroredSteinDir H₀ ΨStar V (μ.map (gradient Ψ))‖ ^ 2 := by rfl

/-- `mirroredSteinInfo` is always nonnegative. -/
theorem mirroredSteinInfo_nonneg (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ mirroredSteinInfo H₀ Ψ ΨStar V μ := sq_nonneg _

/-- The square root of `mirroredSteinInfo` equals the RKHS norm of `mirroredSteinDir`. -/
@[simp]
theorem sqrt_mirroredSteinInfo_eq_norm (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V μ) =
      ‖mirroredSteinDir H₀ ΨStar V (μ.map (gradient Ψ))‖ := by
  rw [mirroredSteinInfo, Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise norm bound on the mirrored Stein integrand:
`‖mirroredSteinIntegrand H₀ ΨStar V x‖ ≤ B₁ * ‖∇V(x)‖ + B₂ * d / K`. -/
theorem norm_mirroredSteinIntegrand_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖mirroredSteinIntegrand H₀ ΨStar V x‖ ≤ B₁ * ‖gradient V x‖ + B₂ * d / K := by
  let u : PiLp 2 (fun _ : Fin d ↦ H₀) :=
    WithLp.toLp 2 (fun i : Fin d ↦ gradient V x i • mirroredKerFeature H₀ ΨStar x)
  let w : PiLp 2 (fun _ : Fin d ↦ H₀) := WithLp.toLp 2 (fun i : Fin d ↦
    fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (EuclideanSpace.basisFun (Fin d) ℝ i))
  have hF_eq : mirroredSteinIntegrand H₀ ΨStar V x = u - w := by apply PiLp.ext; intro _; rfl
  rw [hF_eq]
  have hu : ‖u‖ ≤ B₁ * ‖gradient V x‖ := by
    have hu_eq : ‖u‖ ^ 2 = ‖gradient V x‖ ^ 2 * ‖kerFeature H₀ (gradient ΨStar x)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Finset.sum_mul,
        ← mirroredKerFeature_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [u, norm_smul, mul_pow]
    have hker := hk.norm_kerFeature_le (hΨ.gradient_psiStar_mem_interior x)
    have hsq : ‖u‖ ^ 2 ≤ (B₁ * ‖gradient V x‖) ^ 2 := by
      rw [hu_eq, mul_pow, mul_comm (B₁ ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hker 2) (sq_nonneg _)
    nlinarith [norm_nonneg u, mul_nonneg hk.pos_B₁.le (norm_nonneg (gradient V x))]
  have hw : ‖w‖ ≤ B₂ * d / K := by
    have hw_sq : ‖w‖ ^ 2 ≤ (B₂ * d / K) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; exact hk.sum_norm_deriv_mirroredKerFeature_sq_le hΨ x
    have hB2dK : 0 ≤ B₂ * d / K := by have := hk.pos_B₂.le; have := hΨ.pos_K.le; positivity
    nlinarith [norm_nonneg w, hB2dK]
  exact (norm_sub_le u w).trans (add_le_add hu hw)

/-- Bochner integrability of `mirroredSteinIntegrand H₀ ΨStar V` for any finite measure `μBar`
under which `‖∇V‖` is integrable, without requiring `SeparableSpace H₀`. -/
theorem integrable_mirroredSteinIntegrand
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μBar]
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_int : Integrable (fun x ↦ ‖gradient V x‖) μBar) :
    Integrable (mirroredSteinIntegrand H₀ ΨStar V) μBar := by
  rw [integrable_piLp_iff]; intro i
  have hmk_cd : ContDiff ℝ 1 (mirroredKerFeature H₀ ΨStar) := hk.contDiff_mirroredKerFeature hΨ
  have hproj_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
  have hgv : StronglyMeasurable (fun x ↦ gradient V x i) :=
    (hproj_meas.comp (TauCeti.measurable_gradient V)).stronglyMeasurable
  have hfd : StronglyMeasurable (fun x ↦ fderiv ℝ (mirroredKerFeature H₀ ΨStar) x
      (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    ((hmk_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).stronglyMeasurable
  have hsm : StronglyMeasurable (fun x ↦ mirroredSteinIntegrand H₀ ΨStar V x i) :=
    (hgv.smul hmk_cd.continuous.stronglyMeasurable).sub hfd
  refine ((hV_int.const_mul B₁).add (integrable_const (B₂ * d / K))).mono'
    hsm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  exact (PiLp.norm_apply_le (mirroredSteinIntegrand H₀ ΨStar V x) i).trans
    (norm_mirroredSteinIntegrand_le hΨ hk V x)

/-- When `mirroredSteinIntegrand H₀ ΨStar V` is Bochner integrable, `mirroredSteinDir` equals its
`PiLp 2`-valued Bochner integral. -/
theorem mirroredSteinDir_eq_integral {ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μBar : Measure (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (mirroredSteinIntegrand H₀ ΨStar V) μBar) :
    mirroredSteinDir H₀ ΨStar V μBar = ∫ x, mirroredSteinIntegrand H₀ ΨStar V x ∂μBar := by
  apply PiLp.ext; intro i; exact (eval_integral_piLp (integrable_piLp_iff.mp hint) i).symm

/-- Reproducing inner-product identity for `mirroredSteinDir`: for every `h ∈ H₀^d`,
`⟪mirroredSteinDir H₀ ΨStar V μBar, h⟫ = ∫ (⟪∇V(x), h_Ψ(x)⟫ - \mathrm{tr}(J h_Ψ(x))) dμ̄(x)`. -/
theorem inner_mirroredSteinDir_eq_integral
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μBar]
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_int : Integrable (fun x ↦ ‖gradient V x‖) μBar)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) :
    ⟪mirroredSteinDir H₀ ΨStar V μBar, h⟫_ℝ =
      ∫ x, (⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ -
        (jacobianMatrix (evalMirrored ΨStar h) x).trace) ∂μBar := by
  have hint := integrable_mirroredSteinIntegrand (H₀ := H₀) hΨ hk hV_int
  have hclm := (innerSL ℝ h).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hclm
  rw [mirroredSteinDir_eq_integral hint, real_inner_comm, ← hclm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [real_inner_comm, PiLp.inner_apply, PiLp.inner_apply (𝕜 := ℝ), Matrix.trace]
  simp only [mirroredSteinIntegrand_apply, inner_sub_left, real_inner_smul_left,
    Finset.sum_sub_distrib, Matrix.diag_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalMirrored_apply, real_inner_comm (h i) (mirroredKerFeature H₀ ΨStar x), mul_comm]; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, hk.jacobianMatrix_evalMirrored_apply hΨ h x i i]

/-- Norm bound on the dual Stein direction: for any probability measure `μBar` under which
`‖∇V‖` is integrable,
`‖mirroredSteinDir H₀ ΨStar V μBar‖ ≤ B₁ * ∫ x, ‖∇V(x)‖ ∂μBar + B₂ * d / K`. -/
theorem norm_mirroredSteinDir_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_int : Integrable (fun x ↦ ‖gradient V x‖) μBar) :
    ‖mirroredSteinDir H₀ ΨStar V μBar‖ ≤
      B₁ * (∫ x, ‖gradient V x‖ ∂μBar) + B₂ * d / K := by
  have hint := integrable_mirroredSteinIntegrand (H₀ := H₀) hΨ hk hV_int
  rw [mirroredSteinDir_eq_integral hint]
  have hdom : Integrable (fun x ↦ B₁ * ‖gradient V x‖ + B₂ * d / K) μBar :=
    (hV_int.const_mul B₁).add (integrable_const (B₂ * d / K))
  calc ‖∫ x, mirroredSteinIntegrand H₀ ΨStar V x ∂μBar‖
      ≤ ∫ x, ‖mirroredSteinIntegrand H₀ ΨStar V x‖ ∂μBar := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (B₁ * ‖gradient V x‖ + B₂ * d / K) ∂μBar :=
        integral_mono hint.norm hdom fun x ↦ norm_mirroredSteinIntegrand_le hΨ hk V x
    _ = B₁ * (∫ x, ‖gradient V x‖ ∂μBar) + B₂ * d / K := by
        rw [integral_add (hV_int.const_mul B₁) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]

/-- Upper bound on the square root of the Mirrored Stein Fisher information:
`I_MStein(μ | π)^{1/2} ≤ B₁ * ∫ x, ‖∇V(x)‖ ∂(μ.map (∇Ψ)) + B₂ * d / K`. -/
theorem sqrt_mirroredSteinInfo_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖) (μ.map (gradient Ψ))) :
    Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V μ) ≤
      B₁ * (∫ x, ‖gradient V x‖ ∂(μ.map (gradient Ψ))) + B₂ * d / K := by
  have : IsProbabilityMeasure (μ.map (gradient Ψ)) :=
    ⟨by rw [Measure.map_apply (TauCeti.measurable_gradient Ψ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [sqrt_mirroredSteinInfo_eq_norm]
  exact norm_mirroredSteinDir_le hΨ hk hV_int

end SteinOperator

/-! ### Population-limit and finite-particle MSVGD dynamics -/

section Dynamics

/-- One dual-space pushforward step `μ̄ ↦ (I - γ g)_# μ̄` along a vector field `g`. -/
def msvgdPushforward (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  μBar.map (fun x ↦ x - γ • g x)

theorem msvgdPushforward_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) :
    msvgdPushforward g γ μBar = μBar.map (fun x ↦ x - γ • g x) := by rfl

section ExplicitDynamicsDefs

variable (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- One population-limit MSVGD step in dual coordinates:
`μ̄ ↦ (I - γ evalMirrored ΨStar (mirroredSteinDir H₀ ΨStar V μ̄))_# μ̄`. -/
def msvgdDualStep (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  msvgdPushforward (evalMirrored ΨStar (mirroredSteinDir H₀ ΨStar V μBar)) γ μBar

/-- One population-limit MSVGD step in primal coordinates:
`μ ↦ (∇Ψ*)_# (msvgdDualStep H₀ ΨStar V γ ((∇Ψ)_# μ))`. -/
def msvgdStep (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (msvgdDualStep H₀ ΨStar V γ (μ.map (gradient Ψ))).map (gradient ΨStar)

/-- Population-limit MSVGD iterate sequence `n ↦ (msvgdStep H₀ Ψ ΨStar V γ)^[n] μ₀`. -/
def msvgdIter (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
  fun n ↦ (msvgdStep H₀ Ψ ΨStar V γ)^[n] μ₀

end ExplicitDynamicsDefs

section DynamicsProperties

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

theorem msvgdDualStep_def (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) :
    msvgdDualStep H₀ ΨStar V γ μBar =
      msvgdPushforward (evalMirrored ΨStar (mirroredSteinDir H₀ ΨStar V μBar)) γ μBar := by rfl

theorem msvgdStep_def (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    msvgdStep H₀ Ψ ΨStar V γ μ =
      (msvgdDualStep H₀ ΨStar V γ (μ.map (gradient Ψ))).map (gradient ΨStar) := by rfl

theorem msvgdIter_def (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    msvgdIter H₀ Ψ ΨStar V γ μ₀ = fun n ↦ (msvgdStep H₀ Ψ ΨStar V γ)^[n] μ₀ := by rfl

@[simp, grind =]
theorem msvgdIter_zero (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    msvgdIter H₀ Ψ ΨStar V γ μ₀ 0 = μ₀ := by rfl

@[simp, grind =]
theorem msvgdIter_succ (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1) =
      msvgdStep H₀ Ψ ΨStar V γ (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) := by
  exact Function.iterate_succ_apply' _ n μ₀

/-- `msvgdDualStep` preserves probability measures. -/
theorem isProbabilityMeasure_msvgdDualStep (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μBar] :
    IsProbabilityMeasure (msvgdDualStep H₀ ΨStar V γ μBar) := by
  rw [msvgdDualStep, msvgdPushforward]; exact inferInstance

/-- `msvgdStep` preserves probability measures. -/
theorem isProbabilityMeasure_msvgdStep (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (msvgdStep H₀ Ψ ΨStar V γ μ) := by
  have : IsProbabilityMeasure (msvgdDualStep H₀ ΨStar V γ (μ.map (gradient Ψ))) :=
    isProbabilityMeasure_msvgdDualStep ΨStar V γ (μ.map (gradient Ψ))
  rw [msvgdStep]; exact inferInstance

/-- Every `msvgdStep` output assigns zero mass to `(interior Ω)ᶜ`. -/
theorem msvgdStep_compl_interior_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    msvgdStep H₀ Ψ ΨStar V γ μ (interior Ω)ᶜ = 0 :=
  hΨ.map_gradient_psiStar_compl_interior_eq_zero _

/-- Pushing `msvgdStep` forward along `∇Ψ` recovers `msvgdDualStep` on `μ.map (gradient Ψ)`. -/
theorem map_gradient_msvgdStep
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (msvgdStep H₀ Ψ ΨStar V γ μ).map (gradient Ψ) =
      msvgdDualStep H₀ ΨStar V γ (μ.map (gradient Ψ)) :=
  hΨ.map_gradient_psi_map_gradient_psiStar _

/-- All iterates of `msvgdIter` remain probability measures when `μ₀` is a probability measure. -/
theorem isProbabilityMeasure_msvgdIter (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (n : ℕ) :
    IsProbabilityMeasure (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) := by
  induction n with
  | zero => simpa [msvgdIter_zero] using (inferInstance : IsProbabilityMeasure μ₀)
  | succ k _ => rw [msvgdIter_succ]; exact isProbabilityMeasure_msvgdStep Ψ ΨStar V γ _

/-- All iterates of `msvgdIter` remain supported on `interior Ω` when `μ₀` is supported on
`interior Ω`. -/
theorem msvgdIter_compl_interior_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (n : ℕ) :
    msvgdIter H₀ Ψ ΨStar V γ μ₀ n (interior Ω)ᶜ = 0 := by
  cases n with
  | zero => exact hμ₀
  | succ _ => rw [msvgdIter_succ]; exact msvgdStep_compl_interior_eq_zero hΨ V γ _

/-- Specialization of `\label{lem:A3impliesA3}` along the MSVGD trajectory `msvgdIter`. -/
theorem sqrt_mirroredSteinInfo_msvgdIter_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (γ : ℝ) (n : ℕ)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖)
      ((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ))) :
    Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n)) ≤
      B₁ * (∫ x, ‖gradient V x‖ ∂((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ))) +
        B₂ * d / K := by
  have : IsProbabilityMeasure (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) :=
    isProbabilityMeasure_msvgdIter Ψ ΨStar V γ μ₀ n
  exact sqrt_mirroredSteinInfo_le hΨ hk hV_int

end DynamicsProperties

/-- Empirical measure `(1 / N) ∑_{j=1}^N δ_{θ_j}` of an `N`-particle configuration in `ℝ^d`. -/
def empiricalMeasure {N : ℕ} (θs : Fin N → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (θs j)

theorem empiricalMeasure_def {N : ℕ} (θs : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure θs = (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (θs j) := by rfl

/-- Pushing an empirical measure forward along any measurable map `T` transforms the particle
locations by `T`. -/
theorem empiricalMeasure_map {N : ℕ} {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : Measurable T) (θs : Fin N → EuclideanSpace ℝ (Fin d)) :
    (empiricalMeasure θs).map T = empiricalMeasure (T ∘ θs) := by
  ext s hs
  rw [Measure.map_apply hT hs, empiricalMeasure, empiricalMeasure]
  simp only [smul_apply, sum_apply, smul_eq_mul]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.dirac_apply' _ (hs.preimage hT), Measure.dirac_apply' _ hs]; rfl

/-- Pushing an empirical measure forward along `∇Ψ` yields the empirical measure of `∇Ψ ∘ θs`. -/
theorem empiricalMeasure_map_gradient {N : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θs : Fin N → EuclideanSpace ℝ (Fin d)) :
    (empiricalMeasure θs).map (gradient Ψ) = empiricalMeasure (gradient Ψ ∘ θs) :=
  empiricalMeasure_map (TauCeti.measurable_gradient Ψ) θs

/-- Evaluating `mirroredSteinDir` on an `N`-particle empirical measure reduces the integral to the
empirical average `(1 / N) ∑_j mirroredSteinIntegrand H₀ ΨStar V (xs j)`. -/
theorem mirroredSteinDir_empiricalMeasure
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {N : ℕ} (ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    mirroredSteinDir H₀ ΨStar V (empiricalMeasure xs) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, mirroredSteinIntegrand H₀ ΨStar V (xs j) := by
  apply PiLp.ext; intro i
  rw [mirroredSteinDir_apply, empiricalMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun j _ ↦ integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- One step of `msvgdStep` on an empirical measure coincides with the finite-particle MSVGD update
on the particle locations. -/
theorem msvgdStep_empiricalMeasure
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {N : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (θs : Fin N → EuclideanSpace ℝ (Fin d)) :
    msvgdStep H₀ Ψ ΨStar V γ (empiricalMeasure θs) =
      empiricalMeasure (fun j ↦ gradient ΨStar (gradient Ψ (θs j) - γ • evalMirrored ΨStar
        (mirroredSteinDir H₀ ΨStar V (empiricalMeasure (gradient Ψ ∘ θs)))
        (gradient Ψ (θs j)))) := by
  have hcont : Continuous (fun x ↦ x - γ • evalMirrored ΨStar
      (mirroredSteinDir H₀ ΨStar V (empiricalMeasure (gradient Ψ ∘ θs))) x) :=
    continuous_id.sub ((hk.contDiff_evalMirrored hΨ _).continuous.const_smul γ)
  rw [msvgdStep, empiricalMeasure_map_gradient, msvgdDualStep, msvgdPushforward,
    empiricalMeasure_map hcont.measurable, empiricalMeasure_map (TauCeti.measurable_gradient ΨStar)]
  rfl

end Dynamics

end TargetAndDynamics

end Papers.arxiv_2206_09709

end

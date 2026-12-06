module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2203_12191.Algorithm
public import Papers.arxiv_2203_12191.StochasticStability

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.CondExp

/-!
# Stochastic Assumptions, Freezing Lemmas, and Auxiliary Estimates for AEGDM

This module formalizes Assumption 4.1, the independence-freezing conditional
expectation identities for stochastic objective values and gradients along `sampleSigma`, and all
five stochastic transformation bounds of Lemma A.3 from Hailiang Liu and Xuping
Tian, *An Adaptive Gradient Method with Energy and Momentum* (`arXiv:2203.12191`).

## Main declarations

- **Assumption 4.1**: `IsStochasticSmoothObj`, `isStochasticSmoothObj_def`,
  `isStochasticSmoothObj_iff`, and named projection lemmas (`IsStochasticSmoothObj.σg_nonneg`,
  `IsStochasticSmoothObj.σf_nonneg`, `IsStochasticSmoothObj.hasLipschitzGrad`,
  `IsStochasticSmoothObj.measurable_sample`, `IsStochasticSmoothObj.iIndepFun`,
  `IsStochasticSmoothObj.measurable_uncurry_fStoch`,
  `IsStochasticSmoothObj.measurable_uncurry_gradient`,
  `IsStochasticSmoothObj.integrable_fStoch`, `IsStochasticSmoothObj.integrable_gradient`,
  `IsStochasticSmoothObj.integral_fStoch`, `IsStochasticSmoothObj.integral_gradient`,
  `IsStochasticSmoothObj.memLp_fStoch_sub`, `IsStochasticSmoothObj.memLp_gradient_sub`,
  `IsStochasticSmoothObj.variance_gradient_le`, `IsStochasticSmoothObj.variance_fStoch_le`).
- **Transformed gradient identity**: `gradient_sqrt_add_const_eq_transformedGrad`.
- **Conditional freezing & trajectory bound transfers**: `stochAegdm_condExp_fStoch_ae_eq`,
  `stochAegdm_condExp_gradient_ae_eq`, `stochAegdm_add_const_ge_ae`,
  `stochAegdm_add_const_le_ae`, `stochAegdm_norm_gradient_le_ae`.
- **Lemma A.3**: `stochAegdm_gradient_norm_le_of_bound`,
  `stochAegdm_integral_sqrt_sq_eq`, `stochAegdm_condExp_sqrt_le_ae`,
  `stochAegdm_integral_sqrt_le`, `stochAegdm_integral_sq_sqrt_sub_le`,
  `stochAegdm_integral_abs_sqrt_sub_le`,
  `stochAegdm_integral_norm_transformedGrad_sub_sq_le`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 4.2 (Assumption 4.1, lines 532–548): `IsStochasticSmoothObj`.
- Appendix A (Lemma A.3, lines 1225–1282): `stochAegdm_gradient_norm_le_of_bound`,
  `stochAegdm_integral_sqrt_sq_eq`, `stochAegdm_integral_sqrt_le`,
  `stochAegdm_integral_abs_sqrt_sub_le`,
  `stochAegdm_integral_norm_transformedGrad_sub_sq_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2203_12191

section AssumptionAndLem3

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
variable {n : ℕ}

/-- **Assumption 4.1**: smoothness of the expected objective `f`, independence
of the sample sequence `ξ`, unbiasedness of the stochastic objective `fStoch` and its gradient
`gradient (fStoch (ξ t ω))`, and bounded variance `(σ_f^2, σ_g^2)`. -/
@[nolint defsWithUnderscore]
def IsStochasticSmoothObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ)
    (L σg σf : ℝ) : Prop :=
  0 ≤ σg ∧ 0 ≤ σf ∧
    TauCeti.HasLipschitzGrad L f (gradient f) ∧
    (∀ t, Measurable (ξ t)) ∧
    iIndepFun ξ P ∧
    Measurable (Function.uncurry fStoch) ∧
    Measurable (Function.uncurry fun z θ ↦ gradient (fStoch z) θ) ∧
    (∀ t θ, Integrable (fun ω ↦ fStoch (ξ t ω) θ) P) ∧
    (∀ t θ, Integrable (fun ω ↦ gradient (fStoch (ξ t ω)) θ) P) ∧
    (∀ t θ, ∫ ω, fStoch (ξ t ω) θ ∂P = f θ) ∧
    (∀ t θ, ∫ ω, gradient (fStoch (ξ t ω)) θ ∂P = gradient f θ) ∧
    (∀ t θ, MemLp (fun ω ↦ fStoch (ξ t ω) θ - f θ) 2 P) ∧
    (∀ t θ, MemLp (fun ω ↦ gradient (fStoch (ξ t ω)) θ - gradient f θ) 2 P) ∧
    (∀ t θ, ∫ ω, ‖gradient (fStoch (ξ t ω)) θ - gradient f θ‖ ^ 2 ∂P ≤ σg ^ 2) ∧
    (∀ t θ, ∫ ω, |fStoch (ξ t ω) θ - f θ| ^ 2 ∂P ≤ σf ^ 2)

/-- Definitional unfolding of `IsStochasticSmoothObj`. -/
theorem isStochasticSmoothObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ)
    (L σg σf : ℝ) :
    IsStochasticSmoothObj f fStoch P ξ L σg σf =
      (0 ≤ σg ∧ 0 ≤ σf ∧
        TauCeti.HasLipschitzGrad L f (gradient f) ∧
        (∀ t, Measurable (ξ t)) ∧
        iIndepFun ξ P ∧
        Measurable (Function.uncurry fStoch) ∧
        Measurable (Function.uncurry fun z θ ↦ gradient (fStoch z) θ) ∧
        (∀ t θ, Integrable (fun ω ↦ fStoch (ξ t ω) θ) P) ∧
        (∀ t θ, Integrable (fun ω ↦ gradient (fStoch (ξ t ω)) θ) P) ∧
        (∀ t θ, ∫ ω, fStoch (ξ t ω) θ ∂P = f θ) ∧
        (∀ t θ, ∫ ω, gradient (fStoch (ξ t ω)) θ ∂P = gradient f θ) ∧
        (∀ t θ, MemLp (fun ω ↦ fStoch (ξ t ω) θ - f θ) 2 P) ∧
        (∀ t θ, MemLp (fun ω ↦ gradient (fStoch (ξ t ω)) θ - gradient f θ) 2 P) ∧
        (∀ t θ, ∫ ω, ‖gradient (fStoch (ξ t ω)) θ - gradient f θ‖ ^ 2 ∂P ≤ σg ^ 2) ∧
        (∀ t θ, ∫ ω, |fStoch (ξ t ω) θ - f θ| ^ 2 ∂P ≤ σf ^ 2)) := by rfl

/-- Characterization of `IsStochasticSmoothObj`. -/
@[grind =]
theorem isStochasticSmoothObj_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ)
    (L σg σf : ℝ) :
    IsStochasticSmoothObj f fStoch P ξ L σg σf ↔
      0 ≤ σg ∧ 0 ≤ σf ∧
        TauCeti.HasLipschitzGrad L f (gradient f) ∧
        (∀ t, Measurable (ξ t)) ∧
        iIndepFun ξ P ∧
        Measurable (Function.uncurry fStoch) ∧
        Measurable (Function.uncurry fun z θ ↦ gradient (fStoch z) θ) ∧
        (∀ t θ, Integrable (fun ω ↦ fStoch (ξ t ω) θ) P) ∧
        (∀ t θ, Integrable (fun ω ↦ gradient (fStoch (ξ t ω)) θ) P) ∧
        (∀ t θ, ∫ ω, fStoch (ξ t ω) θ ∂P = f θ) ∧
        (∀ t θ, ∫ ω, gradient (fStoch (ξ t ω)) θ ∂P = gradient f θ) ∧
        (∀ t θ, MemLp (fun ω ↦ fStoch (ξ t ω) θ - f θ) 2 P) ∧
        (∀ t θ, MemLp (fun ω ↦ gradient (fStoch (ξ t ω)) θ - gradient f θ) 2 P) ∧
        (∀ t θ, ∫ ω, ‖gradient (fStoch (ξ t ω)) θ - gradient f θ‖ ^ 2 ∂P ≤ σg ^ 2) ∧
        (∀ t θ, ∫ ω, |fStoch (ξ t ω) θ - f θ| ^ 2 ∂P ≤ σf ^ 2) := Iff.rfl

section IsStochasticSmoothObjAPI

variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
  {ξ : ℕ → Ω → Ξ} {L σg σf : ℝ}

/-- Nonnegativity of `σg` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.σg_nonneg (h : IsStochasticSmoothObj f fStoch P ξ L σg σf) :
    0 ≤ σg := h.1

/-- Nonnegativity of `σf` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.σf_nonneg (h : IsStochasticSmoothObj f fStoch P ξ L σg σf) :
    0 ≤ σf := h.2.1

/-- `L`-smoothness of `f` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.hasLipschitzGrad (h : IsStochasticSmoothObj f fStoch P ξ L σg σf) :
    TauCeti.HasLipschitzGrad L f (gradient f) := h.2.2.1

/-- Measurability of each sample `ξ t` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.measurable_sample (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) : Measurable (ξ t) := h.2.2.2.1 t

/-- Mutual independence of the sample sequence `ξ` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.iIndepFun (h : IsStochasticSmoothObj f fStoch P ξ L σg σf) :
    iIndepFun ξ P := h.2.2.2.2.1

/-- Joint measurability of `Function.uncurry fStoch` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.measurable_uncurry_fStoch
    (h : IsStochasticSmoothObj f fStoch P ξ L σg σf) :
    Measurable (Function.uncurry fStoch) := h.2.2.2.2.2.1

/-- Joint measurability of `fun (z, θ) ↦ gradient (fStoch z) θ` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.measurable_uncurry_gradient
    (h : IsStochasticSmoothObj f fStoch P ξ L σg σf) :
    Measurable (Function.uncurry fun z θ ↦ gradient (fStoch z) θ) := h.2.2.2.2.2.2.1

/-- Pointwise integrability of `ω ↦ fStoch (ξ t ω) θ` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.integrable_fStoch (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ fStoch (ξ t ω) θ) P := h.2.2.2.2.2.2.2.1 t θ

/-- Pointwise integrability of `ω ↦ gradient (fStoch (ξ t ω)) θ` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.integrable_gradient (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ gradient (fStoch (ξ t ω)) θ) P := h.2.2.2.2.2.2.2.2.1 t θ

/-- Objective unbiasedness `∫ ω, fStoch (ξ t ω) θ ∂P = f θ` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.integral_fStoch (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, fStoch (ξ t ω) θ ∂P = f θ := h.2.2.2.2.2.2.2.2.2.1 t θ

/-- Gradient unbiasedness `∫ ω, gradient (fStoch (ξ t ω)) θ ∂P = gradient f θ` under
`IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.integral_gradient (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, gradient (fStoch (ξ t ω)) θ ∂P = gradient f θ := h.2.2.2.2.2.2.2.2.2.2.1 t θ

/-- `L²(P)` membership of `ω ↦ fStoch (ξ t ω) θ - f θ` under `IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.memLp_fStoch_sub (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun ω ↦ fStoch (ξ t ω) θ - f θ) 2 P := h.2.2.2.2.2.2.2.2.2.2.2.1 t θ

/-- `L²(P)` membership of `ω ↦ gradient (fStoch (ξ t ω)) θ - gradient f θ` under
`IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.memLp_gradient_sub (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun ω ↦ gradient (fStoch (ξ t ω)) θ - gradient f θ) 2 P :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 t θ

/-- Gradient variance bound `∫ ω, ‖gradient (fStoch (ξ t ω)) θ - gradient f θ‖^2 ∂P ≤ σg^2` under
`IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.variance_gradient_le (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, ‖gradient (fStoch (ξ t ω)) θ - gradient f θ‖ ^ 2 ∂P ≤ σg ^ 2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t θ

/-- Objective variance bound `∫ ω, |fStoch (ξ t ω) θ - f θ|^2 ∂P ≤ σf^2` under
`IsStochasticSmoothObj`. -/
theorem IsStochasticSmoothObj.variance_fStoch_le (h : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, |fStoch (ξ t ω) θ - f θ| ^ 2 ∂P ≤ σf ^ 2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t θ

end IsStochasticSmoothObjAPI

/-- Coordinatewise gradient of `F(θ) = √(f(θ) + c)` equals `transformedGrad f c θ`. -/
theorem gradient_sqrt_add_const_eq_transformedGrad (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c) :
    gradient (fun y ↦ Real.sqrt (f y + c)) θ = transformedGrad f c θ := by
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt (f θ + c))⁻¹ (f θ + c) := by
    simpa only [one_div] using Real.hasDerivAt_sqrt hpos.ne'
  have hg : HasGradientAt (fun y ↦ Real.sqrt (f y + c))
      ((2 * Real.sqrt (f θ + c))⁻¹ • gradient f θ) θ :=
    hsqrt.comp_hasGradientAt (g := fun y ↦ f y + c) (by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using hf.hasGradientAt.hasFDerivAt.add_const c)
  simpa [transformedGrad_def] using hg.gradient

/-- Freezing lemma for `fStoch (ξ t ·) (θ_t ·)` given `sampleSigma ξ k` (`k ≤ t`). -/
theorem stochAegdm_condExp_fStoch_ae_eq [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (hint : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P) :
    P[fun ω ↦ fStoch (ξ t ω) (θt ω) | sampleSigma ξ k] =ᵐ[P] fun ω ↦ f (θt ω) := by
  have hind := indep_sampleSigma_of_le hasp.iIndepFun hasp.measurable_sample hkt
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (sampleSigma_le hasp.measurable_sample k) hθt (hasp.measurable_sample t) hind
    (f := fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦ fStoch p.2 p.1)
    (hasp.measurable_uncurry_fStoch.comp measurable_swap).stronglyMeasurable hint
  dsimp only at hce
  refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
  change ∫ (y : Ξ), fStoch y (θt ω) ∂Measure.map (ξ t) P = f (θt ω)
  rw [integral_map (hasp.measurable_sample t).aemeasurable
    ((hasp.measurable_uncurry_fStoch.of_uncurry_right (y := θt ω)).aestronglyMeasurable)]
  exact hasp.integral_fStoch t (θt ω)

/-- Freezing lemma for `gradient (fStoch (ξ t ·)) (θ_t ·)` given `sampleSigma ξ k` (`k ≤ t`). -/
theorem stochAegdm_condExp_gradient_ae_eq [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (hint : Integrable (fun ω ↦ gradient (fStoch (ξ t ω)) (θt ω)) P) :
    P[fun ω ↦ gradient (fStoch (ξ t ω)) (θt ω) | sampleSigma ξ k] =ᵐ[P]
      fun ω ↦ gradient f (θt ω) := by
  have hind := indep_sampleSigma_of_le hasp.iIndepFun hasp.measurable_sample hkt
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (sampleSigma_le hasp.measurable_sample k) hθt (hasp.measurable_sample t) hind
    (f := fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦ gradient (fStoch p.2) p.1)
    (hasp.measurable_uncurry_gradient.comp measurable_swap).stronglyMeasurable hint
  dsimp only at hce
  refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
  have hm_slice : Measurable (fun z : Ξ ↦ gradient (fStoch z) (θt ω)) :=
    hasp.measurable_uncurry_gradient.of_uncurry_right (y := θt ω)
  change ∫ (y : Ξ), gradient (fStoch y) (θt ω) ∂Measure.map (ξ t) P = gradient f (θt ω)
  rw [integral_map (hasp.measurable_sample t).aemeasurable hm_slice.aestronglyMeasurable]
  exact hasp.integral_gradient t (θt ω)

/-- Trajectory-level lower bound transfer: if `a ≤ fStoch (ξ t ω) (θ_t ω) + c` holds along an
adapted iterate `θ_t`, then `a ≤ f (θ_t ω) + c` holds `P`-almost everywhere. -/
theorem stochAegdm_add_const_ge_ae [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c a : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (ha_stoch : ∀ ω, a ≤ fStoch (ξ t ω) (θt ω) + c)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P) :
    ∀ᵐ ω ∂P, a ≤ f (θt ω) + c := by
  have hm := sampleSigma_le hasp.measurable_sample k
  have hce := stochAegdm_condExp_fStoch_ae_eq hasp hkt hθt hf_int
  have hmono := condExp_mono (m := sampleSigma ξ k) (μ := P)
    (integrable_const (a - c)) hf_int (Eventually.of_forall fun ω ↦ by linarith [ha_stoch ω])
  rw [condExp_const hm (a - c)] at hmono
  filter_upwards [hce, hmono] with ω h1 h2
  linarith

/-- Trajectory-level upper bound transfer: if `fStoch (ξ t ω) (θ_t ω) + c ≤ B` holds along an
adapted iterate `θ_t`, then `f (θ_t ω) + c ≤ B` holds `P`-almost everywhere. -/
theorem stochAegdm_add_const_le_ae [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c B : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (hB_stoch : ∀ ω, fStoch (ξ t ω) (θt ω) + c ≤ B)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P) :
    ∀ᵐ ω ∂P, f (θt ω) + c ≤ B := by
  have hm := sampleSigma_le hasp.measurable_sample k
  have hce := stochAegdm_condExp_fStoch_ae_eq hasp hkt hθt hf_int
  have hmono := condExp_mono (m := sampleSigma ξ k) (μ := P)
    hf_int (integrable_const (B - c)) (Eventually.of_forall fun ω ↦ by linarith [hB_stoch ω])
  rw [condExp_const hm (B - c)] at hmono
  filter_upwards [hce, hmono] with ω h1 h2
  linarith

/-- Trajectory-level **Lemma A.3(i)**: if
`‖gradient (fStoch (ξ t ω)) (θ_t ω)‖ ≤ Ginf` holds along an adapted iterate `θ_t`, then
`‖gradient f (θ_t ω)‖ ≤ Ginf` (and hence `|gradient f (θ_t ω) i| ≤ Ginf`) holds `P`-almost
everywhere. -/
theorem stochAegdm_norm_gradient_le_ae [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf Ginf : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (hg_bdd : ∀ ω, ‖gradient (fStoch (ξ t ω)) (θt ω)‖ ≤ Ginf) :
    ∀ᵐ ω ∂P, ‖gradient f (θt ω)‖ ≤ Ginf := by
  have hm := sampleSigma_le hasp.measurable_sample k
  have hθ_amb : Measurable θt := hθt.mono hm le_rfl
  have hg_meas : Measurable (fun ω ↦ gradient (fStoch (ξ t ω)) (θt ω)) := by
    have hcomp : (fun ω ↦ gradient (fStoch (ξ t ω)) (θt ω)) =
        (Function.uncurry fun z x ↦ gradient (fStoch z) x) ∘ fun ω ↦ (ξ t ω, θt ω) := rfl
    rw [hcomp]
    exact hasp.measurable_uncurry_gradient.comp ((hasp.measurable_sample t).prodMk hθ_amb)
  have hg_int : Integrable (fun ω ↦ gradient (fStoch (ξ t ω)) (θt ω)) P :=
    (MemLp.of_bound hg_meas.aestronglyMeasurable Ginf
      (Eventually.of_forall hg_bdd)).integrable le_rfl
  have hce := stochAegdm_condExp_gradient_ae_eq hasp hkt hθt hg_int
  have hnorm_ce := ae_bdd_norm_condExp_of_ae_bdd_norm (μ := P) (m := sampleSigma ξ k)
    (Eventually.of_forall hg_bdd)
  filter_upwards [hce, hnorm_ce] with ω h1 h2
  rwa [← h1]

/-- **Lemma A.3(i)**: if `‖gradient (fStoch (ξ t ω)) θ‖ ≤ Ginf` for all `ω`,
then both the full gradient `‖gradient f θ‖ ≤ Ginf` and every coordinate
`|gradient f θ i| ≤ Ginf` hold uniformly. -/
theorem stochAegdm_gradient_norm_le_of_bound [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (Ginf : ℝ) (t : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (hbdd : ∀ ω, ‖gradient (fStoch (ξ t ω)) θ‖ ≤ Ginf) :
    ‖gradient f θ‖ ≤ Ginf ∧ ∀ i : Fin n, |gradient f θ i| ≤ Ginf := by
  have hg_int := hasp.integrable_gradient t θ
  have hg_unb := hasp.integral_gradient t θ
  have hnorm : ‖gradient f θ‖ ≤ Ginf := by
    rw [← hg_unb]
    calc ‖∫ ω, gradient (fStoch (ξ t ω)) θ ∂P‖
        ≤ ∫ ω, ‖gradient (fStoch (ξ t ω)) θ‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, Ginf ∂P := integral_mono hg_int.norm (integrable_const Ginf) hbdd
      _ = Ginf := by simp
  refine ⟨hnorm, fun i ↦ ?_⟩
  have hcoord : |gradient f θ i| ≤ ‖gradient f θ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f θ) i
  exact hcoord.trans hnorm

/-- Pointwise rationalized square-root difference bound
`|√(u + c) - √(v + c)|^2 ≤ (4 a)⁻¹ (v - u)^2` when `0 < a ≤ u + c` and `a ≤ v + c`. -/
private lemma abs_sqrt_sub_sq_le {u v c a : ℝ} (ha : 0 < a) (hu : a ≤ u + c) (hv : a ≤ v + c) :
    |Real.sqrt (u + c) - Real.sqrt (v + c)| ^ 2 ≤ (4 * a)⁻¹ * (v - u) ^ 2 := by
  set F := Real.sqrt (u + c)
  set Ft := Real.sqrt (v + c)
  have hsum_ge : 2 * Real.sqrt a ≤ F + Ft := by
    linarith [Real.sqrt_le_sqrt hu, Real.sqrt_le_sqrt hv]
  have hden_pos : 0 < F + Ft := lt_of_lt_of_le (by positivity) hsum_ge
  have hdiff_sq : (F - Ft) * (F + Ft) = u - v := by
    have h1 : F ^ 2 = u + c := Real.sq_sqrt (ha.le.trans hu)
    have h2 : Ft ^ 2 = v + c := Real.sq_sqrt (ha.le.trans hv)
    linarith [show (F - Ft) * (F + Ft) = F ^ 2 - Ft ^ 2 by ring]
  have hquot : |F - Ft| = |v - u| / (F + Ft) := by
    have h1 : F - Ft = -(v - u) / (F + Ft) := by
      rw [eq_div_iff hden_pos.ne']; linarith
    rw [h1, abs_div, abs_neg, abs_of_pos hden_pos]
  have hle_div : |F - Ft| ≤ |v - u| / (2 * Real.sqrt a) := by
    rw [hquot]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_ge
  have hsq_div : |F - Ft| ^ 2 ≤ (|v - u| / (2 * Real.sqrt a)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hle_div 2
  refine hsq_div.trans_eq ?_
  rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt ha.le, div_eq_inv_mul]
  ring_nf

private lemma integrable_abs_sqrt_sub_sq [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c a : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (ha : 0 < a) {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (ha_stoch : ∀ ω, a ≤ fStoch (ξ t ω) (θt ω) + c)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P)
    (hf_sq_int : Integrable (fun ω ↦ (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2) P) :
    Integrable (fun ω ↦
      |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2) P := by
  have ha_mean_ae : ∀ᵐ ω ∂P, a ≤ f (θt ω) + c :=
    stochAegdm_add_const_ge_ae hasp hkt hθt ha_stoch hf_int
  have hθ_amb : Measurable θt := hθt.mono (sampleSigma_le hasp.measurable_sample k) le_rfl
  have hf_unc := hasp.measurable_uncurry_fStoch
  have hF_meas : Measurable (fun ω ↦ Real.sqrt (f (θt ω) + c)) :=
    ((hasp.hasLipschitzGrad.continuous.measurable.comp hθ_amb).add_const c).sqrt
  have hFt_meas : Measurable (fun ω ↦ Real.sqrt (fStoch (ξ t ω) (θt ω) + c)) :=
    ((hf_unc.comp ((hasp.measurable_sample t).prodMk hθ_amb)).add_const c).sqrt
  have hL_meas : Measurable (fun ω ↦
      |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2) :=
    (continuous_abs.measurable.comp (hF_meas.sub hFt_meas)).pow_const 2
  refine (hf_sq_int.const_mul (4 * a)⁻¹).mono' hL_meas.aestronglyMeasurable ?_
  filter_upwards [ha_mean_ae] with ω ha_m
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact abs_sqrt_sub_sq_le ha ha_m (ha_stoch ω)

/-- **Lemma A.3(ii)**: for `0 ≤ fStoch (ξ t ω) (θ_t ω) + c`,
`E[(√(fStoch(θ_t; ξ_t) + c))^2] = E[f(θ_t) + c]`. -/
theorem stochAegdm_integral_sqrt_sq_eq [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (hpos : ∀ ω, 0 ≤ fStoch (ξ t ω) (θt ω) + c)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P) :
    ∫ ω, (Real.sqrt (fStoch (ξ t ω) (θt ω) + c)) ^ 2 ∂P = ∫ ω, (f (θt ω) + c) ∂P := by
  have hsq : (fun ω ↦ (Real.sqrt (fStoch (ξ t ω) (θt ω) + c)) ^ 2) =
      fun ω ↦ fStoch (ξ t ω) (θt ω) + c := funext fun ω ↦ Real.sq_sqrt (hpos ω)
  rw [hsq]
  have hf_ce := stochAegdm_condExp_fStoch_ae_eq hasp hkt hθt hf_int
  have hm := sampleSigma_le hasp.measurable_sample k
  have hf_mean : ∫ ω, fStoch (ξ t ω) (θt ω) ∂P = ∫ ω, f (θt ω) ∂P := by
    rw [← integral_condExp hm (f := fun ω ↦ fStoch (ξ t ω) (θt ω))]
    exact integral_congr_ae hf_ce
  have hf_det_int : Integrable (fun ω ↦ f (θt ω)) P :=
    (integrable_condExp (m := sampleSigma ξ k) (μ := P)
      (f := fun ω ↦ fStoch (ξ t ω) (θt ω))).congr hf_ce
  rw [integral_add hf_int (integrable_const c), hf_mean,
    ← integral_add hf_det_int (integrable_const c)]

/-- Conditional form of **Lemma A.3(iii)**:
`P[√(fStoch (ξ t ·) (θ_t ·) + c) | sampleSigma ξ k] ≤ √(f(θ_t ·) + c)` almost everywhere under
the trajectory-level nonnegativity `0 ≤ fStoch (ξ t ω) (θ_t ω) + c`. -/
theorem stochAegdm_condExp_sqrt_le_ae [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (hpos : ∀ ω, 0 ≤ fStoch (ξ t ω) (θt ω) + c)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P) :
    P[fun ω ↦ Real.sqrt (fStoch (ξ t ω) (θt ω) + c) | sampleSigma ξ k] ≤ᵐ[P]
      fun ω ↦ Real.sqrt (f (θt ω) + c) := by
  have hm := sampleSigma_le hasp.measurable_sample k
  let Y : Ω → ℝ := fun ω ↦ fStoch (ξ t ω) (θt ω) + c
  have hY_int : Integrable Y P := hf_int.add (integrable_const c)
  have hsqrt_int : Integrable (Real.sqrt ∘ Y) P :=
    integrable_sqrt_of_integrable_add hpos hY_int
  have hjensen := Real.strictConcaveOn_sqrt.concaveOn.condExp_map_le hm
    Real.continuous_sqrt.continuousOn.upperSemicontinuousOn
    (Eventually.of_forall hpos) isClosed_Ici hY_int hsqrt_int
  have hce_Y : P[Y | sampleSigma ξ k] =ᵐ[P] fun ω ↦ f (θt ω) + c := by
    have hadd := condExp_add hf_int (integrable_const c) (sampleSigma ξ k)
    have hconst : P[fun _ : Ω ↦ c | sampleSigma ξ k] = fun _ ↦ c := condExp_const hm c
    filter_upwards [hadd, stochAegdm_condExp_fStoch_ae_eq hasp hkt hθt hf_int] with ω h1 h2
    rw [show Y = (fun ω ↦ fStoch (ξ t ω) (θt ω)) + fun _ ↦ c from rfl, h1, Pi.add_apply, h2,
      hconst]
  filter_upwards [hjensen, hce_Y] with ω hj hce
  dsimp only [Function.comp_apply] at hj
  rwa [hce] at hj

/-- **Lemma A.3(iii)**: `E[√(fStoch (ξ t ·) (θ_t ·) + c)] ≤ E[√(f(θ_t ·) + c)]`
under trajectory-level nonnegativity `0 ≤ fStoch (ξ t ω) (θ_t ω) + c`. -/
theorem stochAegdm_integral_sqrt_le [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (hpos : ∀ ω, 0 ≤ fStoch (ξ t ω) (θt ω) + c)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P)
    (hF_int : Integrable (fun ω ↦ Real.sqrt (f (θt ω) + c)) P) :
    ∫ ω, Real.sqrt (fStoch (ξ t ω) (θt ω) + c) ∂P ≤
      ∫ ω, Real.sqrt (f (θt ω) + c) ∂P := by
  have hm := sampleSigma_le hasp.measurable_sample k
  have hce := stochAegdm_condExp_sqrt_le_ae hasp hkt hθt hpos hf_int
  calc ∫ ω, Real.sqrt (fStoch (ξ t ω) (θt ω) + c) ∂P
      = ∫ ω, P[fun ω ↦ Real.sqrt (fStoch (ξ t ω) (θt ω) + c) | sampleSigma ξ k] ω ∂P :=
        (integral_condExp hm).symm
    _ ≤ ∫ ω, Real.sqrt (f (θt ω) + c) ∂P :=
        integral_mono_ae integrable_condExp hF_int hce

/-- Second-moment version of **Lemma A.3(iv)**:
`E[|√(f(θ_t) + c) - √(fStoch(θ_t; ξ_t) + c)|^2] ≤ σ_f^2 / (4 a)` under trajectory-level
`0 < a ≤ fStoch (ξ t ω) (θ_t ω) + c`. -/
theorem stochAegdm_integral_sq_sqrt_sub_le [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c a : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (ha : 0 < a) {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (ha_stoch : ∀ ω, a ≤ fStoch (ξ t ω) (θt ω) + c)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P)
    (hf_sq_int : Integrable (fun ω ↦ (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2) P) :
    ∫ ω, |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2 ∂P ≤
      σf ^ 2 / (4 * a) := by
  have ha_mean_ae : ∀ᵐ ω ∂P, a ≤ f (θt ω) + c :=
    stochAegdm_add_const_ge_ae hasp hkt hθt ha_stoch hf_int
  have hL_int := integrable_abs_sqrt_sub_sq hasp ha hkt hθt ha_stoch hf_int hf_sq_int
  have h1 : ∫ ω, |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2 ∂P ≤
      (4 * a)⁻¹ * ∫ ω, (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae hL_int (hf_sq_int.const_mul _) ?_
    filter_upwards [ha_mean_ae] with ω ha_m
    exact abs_sqrt_sub_sq_le ha ha_m (ha_stoch ω)
  have hm := sampleSigma_le hasp.measurable_sample k
  have hind := indep_sampleSigma_of_le hasp.iIndepFun hasp.measurable_sample hkt
  have hf_unc := hasp.measurable_uncurry_fStoch
  have hsq_meas : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦ (fStoch p.2 p.1 - f p.1) ^ 2) :=
    (((hf_unc.comp measurable_swap).sub
      (hasp.hasLipschitzGrad.continuous.measurable.comp measurable_fst)).pow_const 2
      ).stronglyMeasurable
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hθt (hasp.measurable_sample t) hind hsq_meas hf_sq_int
  dsimp only at hce
  have hce_le : P[fun ω ↦ (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2 | sampleSigma ξ k] ≤ᵐ[P]
      fun _ ↦ σf ^ 2 := by
    refine hce.le.trans (Eventually.of_forall fun ω ↦ ?_)
    have hm_slice : Measurable (fun z : Ξ ↦ (fStoch z (θt ω) - f (θt ω)) ^ 2) :=
      ((hf_unc.of_uncurry_right (y := θt ω)).sub_const _).pow_const 2
    change ∫ (y : Ξ), (fStoch y (θt ω) - f (θt ω)) ^ 2 ∂Measure.map (ξ t) P ≤ σf ^ 2
    rw [integral_map (hasp.measurable_sample t).aemeasurable hm_slice.aestronglyMeasurable]
    simpa only [sq_abs] using hasp.variance_fStoch_le t (θt ω)
  have hvar_int : ∫ ω, (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2 ∂P ≤ σf ^ 2 := by
    calc ∫ ω, (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2 ∂P
        = ∫ ω, P[fun ω ↦ (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2 | sampleSigma ξ k] ω ∂P :=
          (integral_condExp hm).symm
      _ ≤ ∫ _ω, σf ^ 2 ∂P := integral_mono_ae integrable_condExp (integrable_const _) hce_le
      _ = σf ^ 2 := by simp
  calc ∫ ω, |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2 ∂P
      ≤ (4 * a)⁻¹ * ∫ ω, (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2 ∂P := h1
    _ ≤ (4 * a)⁻¹ * σf ^ 2 := mul_le_mul_of_nonneg_left hvar_int (by positivity)
    _ = σf ^ 2 / (4 * a) := by ring

/-- **Lemma A.3(iv)**:
`E[|√(f(θ_t) + c) - √(fStoch(θ_t; ξ_t) + c)|] ≤ σ_f / (2 a^{1/2})` under trajectory-level
`0 < a ≤ fStoch (ξ t ω) (θ_t ω) + c`. -/
theorem stochAegdm_integral_abs_sqrt_sub_le [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c a : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (ha : 0 < a) {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (ha_stoch : ∀ ω, a ≤ fStoch (ξ t ω) (θt ω) + c)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P)
    (hf_sq_int : Integrable (fun ω ↦ (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2) P) :
    ∫ ω, |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ∂P ≤
      σf / (2 * Real.sqrt a) := by
  have hθ_amb : Measurable θt := hθt.mono (sampleSigma_le hasp.measurable_sample k) le_rfl
  have hf_unc := hasp.measurable_uncurry_fStoch
  have hF_meas : Measurable (fun ω ↦ Real.sqrt (f (θt ω) + c)) :=
    ((hasp.hasLipschitzGrad.continuous.measurable.comp hθ_amb).add_const c).sqrt
  have hFt_meas : Measurable (fun ω ↦ Real.sqrt (fStoch (ξ t ω) (θt ω) + c)) :=
    ((hf_unc.comp ((hasp.measurable_sample t).prodMk hθ_amb)).add_const c).sqrt
  have habs_meas : Measurable (fun ω ↦
      |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)|) :=
    continuous_abs.measurable.comp (hF_meas.sub hFt_meas)
  have hsq_bound := stochAegdm_integral_sq_sqrt_sub_le hasp ha hkt hθt ha_stoch hf_int hf_sq_int
  have hsq_int := integrable_abs_sqrt_sub_sq hasp ha hkt hθt ha_stoch hf_int hf_sq_int
  have hmem2 : MemLp (fun ω ↦
      |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)|) 2 P :=
    (memLp_two_iff_integrable_sq habs_meas.aestronglyMeasurable).mpr hsq_int
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := P) (memLp_const (1 : ℝ)) hmem2
  simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
  have hle_rt : (∫ ω, |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ∂P) ^ 2 ≤
      (σf / (2 * Real.sqrt a)) ^ 2 := by
    refine hcs.trans (hsq_bound.trans_eq ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt ha.le]
    ring_nf
  have hpos_rhs : 0 ≤ σf / (2 * Real.sqrt a) := div_nonneg hasp.σf_nonneg (by positivity)
  exact le_of_sq_le_sq hle_rt hpos_rhs

omit [MeasurableSpace Ξ] in
private lemma norm_transformedGrad_sub_sq_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {c a Ginf : ℝ} (ha : 0 < a) (z : Ξ) (θ : EuclideanSpace ℝ (Fin n))
    (ha_mean : a ≤ f θ + c) (ha_stoch : a ≤ fStoch z θ + c) (hGinf : ‖gradient f θ‖ ≤ Ginf) :
    ‖transformedGrad f c θ - transformedGrad (fStoch z) c θ‖ ^ 2 ≤
      Ginf ^ 2 / (2 * a ^ 2) * |Real.sqrt (f θ + c) - Real.sqrt (fStoch z θ + c)| ^ 2 +
        1 / (2 * a) * ‖gradient f θ - gradient (fStoch z) θ‖ ^ 2 := by
  set F := Real.sqrt (f θ + c)
  set Ft := Real.sqrt (fStoch z θ + c)
  have hF_sq : F ^ 2 = f θ + c := Real.sq_sqrt (ha.le.trans ha_mean)
  have hFt_sq : Ft ^ 2 = fStoch z θ + c := Real.sq_sqrt (ha.le.trans ha_stoch)
  have hF_pos : 0 < F := Real.sqrt_pos.mpr (lt_of_lt_of_le ha ha_mean)
  have hFt_pos : 0 < Ft := Real.sqrt_pos.mpr (lt_of_lt_of_le ha ha_stoch)
  set u := ((Ft - F) / (F * Ft)) • gradient f θ
  set w := Ft⁻¹ • (gradient f θ - gradient (fStoch z) θ)
  have hid_inv : F⁻¹ = (Ft - F) / (F * Ft) + Ft⁻¹ := by
    field_simp [hF_pos.ne', hFt_pos.ne']
    ring
  have hsplit : transformedGrad f c θ - transformedGrad (fStoch z) c θ = (2 : ℝ)⁻¹ • (u + w) := by
    simp only [transformedGrad_def]
    change (2 * F)⁻¹ • gradient f θ - (2 * Ft)⁻¹ • gradient (fStoch z) θ = (2 : ℝ)⁻¹ • (u + w)
    rw [mul_inv, mul_inv]
    have hid : ∀ (s1 s2 : ℝ) (g1 g2 : EuclideanSpace ℝ (Fin n)),
        ((2 : ℝ)⁻¹ * s1) • g1 - ((2 : ℝ)⁻¹ * s2) • g2 = (2 : ℝ)⁻¹ • (s1 • g1 - s2 • g2) :=
      fun s1 s2 g1 g2 ↦ by rw [smul_sub, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
    rw [hid]
    congr 1
    rw [hid_inv, add_smul, add_sub_assoc, ← smul_sub]
  have hnorm_half :
      ‖(2 : ℝ)⁻¹ • (u + w)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have htri : ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have h1 : ‖u + w‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
      nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
    linarith
  have hu_sq : ‖u‖ ^ 2 ≤ Ginf ^ 2 / a ^ 2 * |F - Ft| ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_div, abs_of_pos (mul_pos hF_pos hFt_pos),
      div_pow, sq_abs, mul_pow]
    have hgrad_sq : ‖gradient f θ‖ ^ 2 ≤ Ginf ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGinf 2
    have hden : a ^ 2 ≤ F ^ 2 * Ft ^ 2 := by nlinarith [hF_sq, hFt_sq]
    have hdiv : (Ft - F) ^ 2 / (F ^ 2 * Ft ^ 2) ≤ (F - Ft) ^ 2 / a ^ 2 := by
      rw [show (Ft - F) ^ 2 = (F - Ft) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    calc (Ft - F) ^ 2 / (F ^ 2 * Ft ^ 2) * ‖gradient f θ‖ ^ 2
        ≤ ((F - Ft) ^ 2 / a ^ 2) * Ginf ^ 2 :=
          mul_le_mul hdiv hgrad_sq (sq_nonneg _) (by positivity)
      _ = Ginf ^ 2 / a ^ 2 * |F - Ft| ^ 2 := by rw [sq_abs]; ring
  have hw_sq : ‖w‖ ^ 2 ≤ (1 / a) * ‖gradient f θ - gradient (fStoch z) θ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hFt_pos.le), mul_pow, inv_pow]
    have hdiv : (Ft ^ 2)⁻¹ ≤ 1 / a := by rw [one_div]; exact inv_anti₀ ha (by linarith [hFt_sq])
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  rw [hsplit]
  calc ‖(2 : ℝ)⁻¹ • (u + w)‖ ^ 2
      ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 := hnorm_half
    _ ≤ (1 / 2 : ℝ) * (Ginf ^ 2 / a ^ 2 * |F - Ft| ^ 2) +
          (1 / 2 : ℝ) * ((1 / a) * ‖gradient f θ - gradient (fStoch z) θ‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hu_sq (by positivity))
          (mul_le_mul_of_nonneg_left hw_sq (by positivity))
    _ = Ginf ^ 2 / (2 * a ^ 2) * |F - Ft| ^ 2 +
          1 / (2 * a) * ‖gradient f θ - gradient (fStoch z) θ‖ ^ 2 := by ring

/-- **Lemma A.3(v)**:
`E[‖∇F(θ_t) - v_t‖^2] ≤ G_∞^2 / (8 a^3) * σ_f^2 + 1 / (2 a) * σ_g^2` under trajectory-level
bounds `0 < a ≤ fStoch (ξ t ω) (θ_t ω) + c` and `‖gradient (fStoch (ξ t ω)) (θ_t ω)‖ ≤ Ginf`. -/
theorem stochAegdm_integral_norm_transformedGrad_sub_sq_le [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c a Ginf : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (ha : 0 < a) {k t : ℕ} (hkt : k ≤ t) {θt : Ω → EuclideanSpace ℝ (Fin n)}
    (hθt : Measurable[sampleSigma ξ k] θt)
    (ha_stoch : ∀ ω, a ≤ fStoch (ξ t ω) (θt ω) + c)
    (hg_bdd : ∀ ω, ‖gradient (fStoch (ξ t ω)) (θt ω)‖ ≤ Ginf)
    (hf_int : Integrable (fun ω ↦ fStoch (ξ t ω) (θt ω)) P)
    (hf_sq_int : Integrable (fun ω ↦ (fStoch (ξ t ω) (θt ω) - f (θt ω)) ^ 2) P)
    (hg_sq_int : Integrable (fun ω ↦
      ‖gradient (fStoch (ξ t ω)) (θt ω) - gradient f (θt ω)‖ ^ 2) P) :
    ∫ ω, ‖transformedGrad f c (θt ω) -
        transformedGrad (fStoch (ξ t ω)) c (θt ω)‖ ^ 2 ∂P ≤
      Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2 := by
  have ha_mean_ae : ∀ᵐ ω ∂P, a ≤ f (θt ω) + c :=
    stochAegdm_add_const_ge_ae hasp hkt hθt ha_stoch hf_int
  have hGinf_mean_ae : ∀ᵐ ω ∂P, ‖gradient f (θt ω)‖ ≤ Ginf :=
    stochAegdm_norm_gradient_le_ae hasp hkt hθt hg_bdd
  have hpoint_ae : ∀ᵐ ω ∂P,
      ‖transformedGrad f c (θt ω) - transformedGrad (fStoch (ξ t ω)) c (θt ω)‖ ^ 2 ≤
        Ginf ^ 2 / (2 * a ^ 2) *
          |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2 +
          1 / (2 * a) * ‖gradient f (θt ω) - gradient (fStoch (ξ t ω)) (θt ω)‖ ^ 2 := by
    filter_upwards [ha_mean_ae, hGinf_mean_ae] with ω ha_m hG_m
    exact norm_transformedGrad_sub_sq_le ha (ξ t ω) (θt ω) ha_m (ha_stoch ω) hG_m
  have hθ_amb : Measurable θt := hθt.mono (sampleSigma_le hasp.measurable_sample k) le_rfl
  have hf_unc := hasp.measurable_uncurry_fStoch
  have hg_unc := hasp.measurable_uncurry_gradient
  have hF_sq_int := integrable_abs_sqrt_sub_sq hasp ha hkt hθt ha_stoch hf_int hf_sq_int
  have hLHS_meas : Measurable (fun ω ↦
      ‖transformedGrad f c (θt ω) - transformedGrad (fStoch (ξ t ω)) c (θt ω)‖ ^ 2) := by
    have hv1 : Measurable (fun ω ↦ transformedGrad f c (θt ω)) :=
      ((measurable_const.mul
        ((hasp.hasLipschitzGrad.continuous.measurable.comp hθ_amb).add_const c).sqrt).inv).smul
        ((TauCeti.measurable_gradient f).comp hθ_amb)
    have hv2 : Measurable (fun ω ↦ transformedGrad (fStoch (ξ t ω)) c (θt ω)) :=
      ((measurable_const.mul
        ((hf_unc.comp ((hasp.measurable_sample t).prodMk hθ_amb)).add_const c).sqrt).inv).smul
        (hg_unc.comp ((hasp.measurable_sample t).prodMk hθ_amb))
    exact ((hv1.sub hv2).norm).pow_const 2
  have hg_sq_rev_int : Integrable (fun ω ↦
      ‖gradient f (θt ω) - gradient (fStoch (ξ t ω)) (θt ω)‖ ^ 2) P := by
    simpa only [norm_sub_rev] using hg_sq_int
  have hRHS_int : Integrable (fun ω ↦
      Ginf ^ 2 / (2 * a ^ 2) *
          |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2 +
        1 / (2 * a) * ‖gradient f (θt ω) - gradient (fStoch (ξ t ω)) (θt ω)‖ ^ 2) P :=
    (hF_sq_int.const_mul _).add (hg_sq_rev_int.const_mul _)
  have hLHS_int : Integrable (fun ω ↦
      ‖transformedGrad f c (θt ω) - transformedGrad (fStoch (ξ t ω)) c (θt ω)‖ ^ 2) P :=
    hRHS_int.mono' hLHS_meas.aestronglyMeasurable (by
      filter_upwards [hpoint_ae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hω)
  have hmono : ∫ ω, ‖transformedGrad f c (θt ω) -
        transformedGrad (fStoch (ξ t ω)) c (θt ω)‖ ^ 2 ∂P ≤
      Ginf ^ 2 / (2 * a ^ 2) *
          ∫ ω, |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2 ∂P +
        1 / (2 * a) * ∫ ω, ‖gradient (fStoch (ξ t ω)) (θt ω) - gradient f (θt ω)‖ ^ 2 ∂P := by
    have he := integral_mono_ae hLHS_int hRHS_int hpoint_ae
    rw [integral_add (hF_sq_int.const_mul _) (hg_sq_rev_int.const_mul _),
      integral_const_mul, integral_const_mul] at he
    simpa only [norm_sub_rev] using he
  have hF_sq_bound := stochAegdm_integral_sq_sqrt_sub_le hasp ha hkt hθt ha_stoch hf_int hf_sq_int
  have hm := sampleSigma_le hasp.measurable_sample k
  have hind := indep_sampleSigma_of_le hasp.iIndepFun hasp.measurable_sample hkt
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hθt (hasp.measurable_sample t) hind
    (f := fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦
      ‖gradient (fStoch p.2) p.1 - gradient f p.1‖ ^ 2)
    (((((hg_unc.comp measurable_swap).sub
      ((TauCeti.measurable_gradient f).comp measurable_fst)).norm).pow_const 2)).stronglyMeasurable
    hg_sq_int
  dsimp only at hce
  have hce_le : P[fun ω ↦ ‖gradient (fStoch (ξ t ω)) (θt ω) - gradient f (θt ω)‖ ^ 2 |
        sampleSigma ξ k] ≤ᵐ[P] fun _ ↦ σg ^ 2 := by
    refine hce.le.trans (Eventually.of_forall fun ω ↦ ?_)
    have hm_slice : Measurable (fun z : Ξ ↦ ‖gradient (fStoch z) (θt ω) - gradient f (θt ω)‖ ^ 2) :=
      (((hg_unc.of_uncurry_right (y := θt ω)).sub_const _).norm).pow_const 2
    change ∫ (y : Ξ), ‖gradient (fStoch y) (θt ω) - gradient f (θt ω)‖ ^ 2 ∂Measure.map (ξ t) P ≤
      σg ^ 2
    rw [integral_map (hasp.measurable_sample t).aemeasurable hm_slice.aestronglyMeasurable]
    exact hasp.variance_gradient_le t (θt ω)
  have hg_var_bound :
      ∫ ω, ‖gradient (fStoch (ξ t ω)) (θt ω) - gradient f (θt ω)‖ ^ 2 ∂P ≤ σg ^ 2 := by
    calc ∫ ω, ‖gradient (fStoch (ξ t ω)) (θt ω) - gradient f (θt ω)‖ ^ 2 ∂P
        = ∫ ω, P[fun ω ↦ ‖gradient (fStoch (ξ t ω)) (θt ω) - gradient f (θt ω)‖ ^ 2 |
            sampleSigma ξ k] ω ∂P := (integral_condExp hm).symm
      _ ≤ ∫ _ω, σg ^ 2 ∂P := integral_mono_ae integrable_condExp (integrable_const _) hce_le
      _ = σg ^ 2 := by simp
  calc ∫ ω, ‖transformedGrad f c (θt ω) -
          transformedGrad (fStoch (ξ t ω)) c (θt ω)‖ ^ 2 ∂P
      ≤ Ginf ^ 2 / (2 * a ^ 2) *
            ∫ ω, |Real.sqrt (f (θt ω) + c) - Real.sqrt (fStoch (ξ t ω) (θt ω) + c)| ^ 2 ∂P +
          1 / (2 * a) * ∫ ω, ‖gradient (fStoch (ξ t ω)) (θt ω) - gradient f (θt ω)‖ ^ 2 ∂P :=
        hmono
    _ ≤ Ginf ^ 2 / (2 * a ^ 2) * (σf ^ 2 / (4 * a)) + 1 / (2 * a) * σg ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hF_sq_bound (by positivity))
          (mul_le_mul_of_nonneg_left hg_var_bound (by positivity))
    _ = Ginf ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σg ^ 2 := by ring

end AssumptionAndLem3

end Papers.arxiv_2203_12191

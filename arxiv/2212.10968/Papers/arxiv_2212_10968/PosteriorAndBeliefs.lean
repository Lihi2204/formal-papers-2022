module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Marcos M. Vasconcelos, "Strategic
   multi-task coordination over regular networks of robots with limited computation and
   communication capabilities", arXiv:2212.10968 (v1), https://arxiv.org/abs/2212.10968.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2212_10968.Defs
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Convolutions and Bayesian Conjugate Posterior Disintegration

This module formalizes closed-form Gaussian CDF/PDF convolution expectations, the Bayesian
conjugate Gaussian posterior (`Θ | Y^{(i)} = y`), its exact `ProbabilityTheory.condDistrib`
disintegration on `exogenousMeasure N`, and observation-space integrability lemmas for
`arXiv:2212.10968v1`, in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10968.integral_stdNormalCdf_sub_gaussianReal`,
  `integral_stdNormalPdf_sub_gaussianReal`, `hasDerivAt_integral_stdNormalCdf_sub`,
  `integral_exp_neg_sq_div_two_gaussianReal_pos`: Gaussian CDF / PDF convolutions and derivative.
* `Papers.arxiv_2212_10968.GaussianGameParams.posteriorMean`, `posteriorCoordMeasure`,
  `posteriorMeasure`, `posteriorCoordKernel`, `posteriorKernel`: Conjugate Gaussian posterior
  distributions and Markov kernels.
* `Papers.arxiv_2212_10968.bayes_gaussianPDFReal_mul_eq`, `posterior_gaussianPDFReal_eq_bayes`,
  `map_add_fst_prior_noiseVec_eq_compProd`, `map_agentObs_fst_exogenousMeasure`,
  `condDistrib_fst_agentObs_ae_eq`, `map_agentObs_fst_noise_exogenousMeasure`: Bayes' rule density
  identity and exact `condDistrib` / neighbor-noise joint disintegration.
* `Papers.arxiv_2212_10968.pi_gaussianReal_map_centered_linear`,
  `integrable_abs_eval_priorMeasure`, `integrable_eval_obsMarginalMeasure`,
  `memLp_eval_obsMarginalMeasure`, `integrable_eval_posteriorMeasure`: Linear Gaussian combinations
  and coordinate integrability under prior, observation, and posterior measures.

## Source correspondence

* Section IV-A, Equations (17)–(22): `GaussianGameParams.posteriorMean`, `posteriorCoordMeasure`,
  `posteriorMeasure`, `posteriorKernel`, `bayes_gaussianPDFReal_mul_eq`,
  `condDistrib_fst_agentObs_ae_eq`, `integral_stdNormalCdf_sub_gaussianReal`.
* Section V & Section VI: `hasDerivAt_integral_stdNormalCdf_sub`,
  `integral_exp_neg_sq_div_two_gaussianReal_pos`, `pi_gaussianReal_map_centered_linear`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped Topology NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

/-! ### Section 1: Gaussian CDF / PDF Convolutions and Parametric Derivatives -/

/-- Closed-form evaluation of the Gaussian expectation of a shifted standard normal CDF:
for any `m : ℝ` and `v : ℝ≥0`, `∫ w, Φ(m - w) ∂N(0, v) = Φ(m / √(1 + v))`. -/
theorem integral_stdNormalCdf_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ w, stdNormalCdf (m - w) ∂gaussianReal 0 v = stdNormalCdf (m / √(1 + (v : ℝ))) := by
  have hv1 : (1 + v : ℝ≥0) ≠ 0 := by positivity
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ m} :=
    measurableSet_le (by fun_prop) measurable_const
  have hconv : gaussianReal 0 (1 + v) (Iic m) =
      ((gaussianReal 0 1).prod (gaussianReal 0 v)) {p : ℝ × ℝ | p.1 + p.2 ≤ m} := by
    have h1 : (gaussianReal (0 : ℝ) 1) ∗ (gaussianReal 0 v) = gaussianReal 0 (1 + v) := by
      simpa using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := v)
    rw [← h1, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 v)) {p : ℝ × ℝ | p.1 + p.2 ≤ m} =
      ∫⁻ w, gaussianReal 0 1 (Iic (m - w)) ∂gaussianReal 0 v := by
    rw [Measure.prod_apply_symm hS]
    refine lintegral_congr fun w ↦ congrArg (gaussianReal 0 1) ?_
    ext x
    simp [le_sub_iff_add_le]
  have hmeas : AEMeasurable (fun w : ℝ ↦ gaussianReal 0 1 (Iic (m - w))) (gaussianReal 0 v) := by
    have hcdf_meas : Measurable (fun w : ℝ ↦ stdNormalCdf (m - w)) :=
      measurable_stdNormalCdf.comp (measurable_const.sub measurable_id)
    have heq : (fun w : ℝ ↦ gaussianReal 0 1 (Iic (m - w))) =
        fun w : ℝ ↦ ENNReal.ofReal (stdNormalCdf (m - w)) := by
      funext w
      rw [stdNormalCdf_def, cdf_eq_real, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq]
    exact hcdf_meas.ennreal_ofReal.aemeasurable
  have hint : ∫ w, stdNormalCdf (m - w) ∂gaussianReal 0 v =
      (∫⁻ w, gaussianReal 0 1 (Iic (m - w)) ∂gaussianReal 0 v).toReal := by
    rw [← integral_toReal hmeas (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [stdNormalCdf_def, cdf_eq_real, measureReal_def]
  rw [hint, ← hprod, ← hconv, ← measureReal_def, ← cdf_eq_real,
    cdf_gaussianReal_eq_cdf_zero_one 0 hv1 m]
  simp [stdNormalCdf_def]

/-- Closed-form evaluation of `(√(2 * π))⁻¹ * ∫ w, exp (-((m - w)^2) / 2) ∂gaussianReal 0 v`. -/
theorem integral_exp_neg_sq_div_two_gaussianReal_eq (m : ℝ) (v : ℝ≥0) :
    (√(2 * π))⁻¹ * ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 v =
      stdNormalPdf (m / √(1 + (v : ℝ))) / √(1 + (v : ℝ)) := by
  have h1 : (√(2 * π))⁻¹ * ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 v =
      ∫ w, stdNormalPdf (m - w) ∂gaussianReal 0 v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [stdNormalPdf_eq (m - w), neg_div]
  rw [h1]
  by_cases hv : v = 0
  · subst hv
    simp [stdNormalPdf_def]
  · let P0 : GaussianGameParams :=
      { σ := fun _ ↦ √(v : ℝ)
        α := fun _ ↦ 1
        hσ := fun _ ↦ Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
        hα := fun _ ↦ one_pos }
    have hbayes : ∀ w : ℝ,
        gaussianPDFReal 0 v w * stdNormalPdf (m - w) =
          gaussianPDFReal 0 (1 + v) m *
            gaussianPDFReal (P0.posteriorShrinkage 0 * m) (P0.posteriorVar 0) w := by
      intro w
      have hσ2 : (P0.σ 0) ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
      have hα2 : (P0.α 0) ^ 2 = 1 := by simp [P0]
      have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      rw [stdNormalPdf_def, gaussianPDFReal_sub, zero_add]
      simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_one,
        GaussianGameParams.coe_posteriorVar, GaussianGameParams.posteriorShrinkage_def,
        GaussianGameParams.posteriorVarReal_def, hσ2, hα2, sub_zero]
      have hmul1 :
          ((√(2 * π * (v : ℝ)))⁻¹ * rexp (-w ^ 2 / (2 * (v : ℝ)))) *
            ((√(2 * π * 1))⁻¹ * rexp (-(m - w) ^ 2 / (2 * 1))) =
          ((√(2 * π * (v : ℝ)))⁻¹ * (√(2 * π * 1))⁻¹) *
            rexp (-w ^ 2 / (2 * (v : ℝ)) + -(m - w) ^ 2 / (2 * 1)) := by
        rw [Real.exp_add]; ring
      have hmul2 :
          ((√(2 * π * (1 + (v : ℝ))))⁻¹ * rexp (-m ^ 2 / (2 * (1 + (v : ℝ))))) *
            ((√(2 * π * (1 * (v : ℝ) / (1 + (v : ℝ)))))⁻¹ *
              rexp (-(w - (v : ℝ) / (1 + (v : ℝ)) * m) ^ 2 /
                (2 * (1 * (v : ℝ) / (1 + (v : ℝ)))))) =
          ((√(2 * π * (1 + (v : ℝ))))⁻¹ *
            (√(2 * π * (1 * (v : ℝ) / (1 + (v : ℝ)))))⁻¹) *
            rexp (-m ^ 2 / (2 * (1 + (v : ℝ))) +
              -(w - (v : ℝ) / (1 + (v : ℝ)) * m) ^ 2 /
                (2 * (1 * (v : ℝ) / (1 + (v : ℝ))))) := by
        rw [Real.exp_add]; ring
      rw [hmul1, hmul2]
      congr 1
      · rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_mul (by positivity)]
        congr 2; field_simp
      · congr 1; field_simp; ring
    rw [integral_gaussianReal_eq_integral_smul hv]
    have hcongr : (fun w : ℝ ↦ gaussianPDFReal 0 v w • stdNormalPdf (m - w)) =
        fun w : ℝ ↦ gaussianPDFReal 0 (1 + v) m *
          gaussianPDFReal (P0.posteriorShrinkage 0 * m) (P0.posteriorVar 0) w := by
      funext w
      rw [smul_eq_mul, hbayes w]
    have hpv : P0.posteriorVar 0 ≠ 0 := P0.posteriorVar_ne_zero 0
    rw [hcongr, integral_const_mul, integral_gaussianPDFReal_eq_one _ hpv, mul_one,
      gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 (1 + v) m]
    simp [stdNormalPdf_def]

/-- Closed-form Gaussian convolution identity for the standard normal density:
`∫ w, φ(m - w) ∂N(0, v) = φ(m / √(1 + v)) / √(1 + v)`. -/
theorem integral_stdNormalPdf_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ w, stdNormalPdf (m - w) ∂gaussianReal 0 v =
      stdNormalPdf (m / √(1 + (v : ℝ))) / √(1 + (v : ℝ)) := by
  have heq : ∫ w, stdNormalPdf (m - w) ∂gaussianReal 0 v =
      (√(2 * π))⁻¹ * ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [stdNormalPdf_eq (m - w), neg_div]
  rw [heq, integral_exp_neg_sq_div_two_gaussianReal_eq]

/-- Parametric derivative of `m ↦ ∫ w, stdNormalCdf (m - w) ∂gaussianReal 0 v`
with respect to `m`. -/
theorem hasDerivAt_integral_stdNormalCdf_sub_stdNormalPdf (m : ℝ) (v : ℝ≥0) :
    HasDerivAt (fun x ↦ ∫ w, stdNormalCdf (x - w) ∂gaussianReal 0 v)
      (∫ w, stdNormalPdf (m - w) ∂gaussianReal 0 v) m := by
  simp_rw [integral_stdNormalCdf_sub_gaussianReal, integral_stdNormalPdf_sub_gaussianReal]
  have hinner : HasDerivAt (fun x : ℝ ↦ x / √(1 + (v : ℝ))) (1 / √(1 + (v : ℝ))) m :=
    (hasDerivAt_id' m).div_const √(1 + (v : ℝ))
  exact ((hasDerivAt_stdNormalCdf (m / √(1 + (v : ℝ)))).comp m hinner).congr_deriv (by ring)

/-- Parametric derivative of `m ↦ ∫ w, stdNormalCdf (m - w) ∂gaussianReal 0 v` expressed in terms
of the Gaussian expectation `∫ w, exp (-((m - w)^2) / 2) ∂gaussianReal 0 v`. -/
theorem hasDerivAt_integral_stdNormalCdf_sub (m : ℝ) (v : ℝ≥0) :
    HasDerivAt (fun x ↦ ∫ w, stdNormalCdf (x - w) ∂gaussianReal 0 v)
      ((√(2 * π))⁻¹ * ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 v) m := by
  have h := hasDerivAt_integral_stdNormalCdf_sub_stdNormalPdf m v
  have heq : ∫ w, stdNormalPdf (m - w) ∂gaussianReal 0 v =
      (√(2 * π))⁻¹ * ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [stdNormalPdf_eq (m - w), neg_div]
  rwa [heq] at h

/-- For every `m : ℝ` and `v : ℝ≥0`, the Gaussian expectation
`∫ w, exp (-((m - w)^2) / 2) ∂gaussianReal 0 v` is strictly positive. -/
theorem integral_exp_neg_sq_div_two_gaussianReal_pos (m : ℝ) (v : ℝ≥0) :
    0 < ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 v := by
  have hprod : 0 < (√(2 * π))⁻¹ * ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 v := by
    rw [integral_exp_neg_sq_div_two_gaussianReal_eq]
    exact div_pos (stdNormalPdf_pos _) (Real.sqrt_pos.mpr (by positivity))
  exact pos_of_mul_pos_right hprod (by positivity)

/-! ### Section 2: Bayesian Conjugate Posterior and `condDistrib` Disintegration -/

namespace GaussianGameParams

/-- Posterior mean `d_t * y_t = (σ_t^2 / (α_t^2 + σ_t^2)) * y_t` of task difficulty `Θ_t` given
observation `Y^{(i)}_t = y_t`. -/
def posteriorMean (P : GaussianGameParams) (t : Fin 2) (y_t : ℝ) : ℝ :=
  P.posteriorShrinkage t * y_t

theorem posteriorMean_def (P : GaussianGameParams) (t : Fin 2) (y_t : ℝ) :
    P.posteriorMean t y_t = P.posteriorShrinkage t * y_t := (rfl)

@[simp]
theorem posteriorMean_zero (P : GaussianGameParams) (t : Fin 2) :
    P.posteriorMean t 0 = 0 := by
  simp [posteriorMean_def]

/-- Posterior 1D Gaussian distribution `N(d_t * y_t, σ̃_t^2)` of task difficulty `Θ_t` given
observation `Y^{(i)}_t = y_t`. -/
def posteriorCoordMeasure (P : GaussianGameParams) (t : Fin 2) (y_t : ℝ) : Measure ℝ :=
  gaussianReal (P.posteriorMean t y_t) (P.posteriorVar t)

theorem posteriorCoordMeasure_def (P : GaussianGameParams) (t : Fin 2) (y_t : ℝ) :
    P.posteriorCoordMeasure t y_t =
      gaussianReal (P.posteriorMean t y_t) (P.posteriorVar t) := (rfl)

instance instIsProbabilityMeasurePosteriorCoordMeasure (P : GaussianGameParams)
    (t : Fin 2) (y_t : ℝ) : IsProbabilityMeasure (P.posteriorCoordMeasure t y_t) := by
  rw [posteriorCoordMeasure_def]
  infer_instance

/-- Posterior 2D product Gaussian distribution of `Θ = (Θ_1, Θ_2)` given agent observation
`Y^{(i)} = y`. -/
def posteriorMeasure (P : GaussianGameParams) (y : Fin 2 → ℝ) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun t ↦ P.posteriorCoordMeasure t (y t)

theorem posteriorMeasure_def (P : GaussianGameParams) (y : Fin 2 → ℝ) :
    P.posteriorMeasure y = Measure.pi fun t ↦ P.posteriorCoordMeasure t (y t) := (rfl)

instance instIsProbabilityMeasurePosteriorMeasure (P : GaussianGameParams) (y : Fin 2 → ℝ) :
    IsProbabilityMeasure (P.posteriorMeasure y) := by
  rw [posteriorMeasure_def]
  infer_instance

/-- Markov kernel `y_t ↦ N(d_t * y_t, σ̃_t^2)` representing the 1D posterior distribution of `Θ_t`
given observation `Y^{(i)}_t = y_t`. -/
def posteriorCoordKernel (P : GaussianGameParams) (t : Fin 2) : Kernel ℝ ℝ :=
  Kernel.mk (fun y_t ↦ P.posteriorCoordMeasure t y_t)
    (by
      rw [show (fun y_t ↦ P.posteriorCoordMeasure t y_t) =
          fun y_t ↦ gaussianReal (P.posteriorMean t y_t) (P.posteriorVar t)
        from funext (P.posteriorCoordMeasure_def t)]
      refine measurable_gaussianReal.comp (Measurable.prodMk ?_ measurable_const)
      change Measurable (fun y_t ↦ P.posteriorShrinkage t * y_t)
      exact measurable_const.mul measurable_id)

@[simp]
theorem posteriorCoordKernel_apply (P : GaussianGameParams) (t : Fin 2) (y_t : ℝ) :
    P.posteriorCoordKernel t y_t = P.posteriorCoordMeasure t y_t := (rfl)

instance instIsMarkovKernelPosteriorCoordKernel (P : GaussianGameParams) (t : Fin 2) :
    IsMarkovKernel (P.posteriorCoordKernel t) :=
  ⟨fun y_t ↦ by rw [posteriorCoordKernel_apply]; infer_instance⟩

/-- Markov kernel `y ↦ P.posteriorMeasure y` representing the 2D Gaussian posterior distribution
of `Θ` given `Y^{(i)} = y`. -/
def posteriorKernel (P : GaussianGameParams) : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  Kernel.map
    ((Kernel.comap (P.posteriorCoordKernel 0) (fun y : Fin 2 → ℝ ↦ y 0) (measurable_pi_apply 0)) ×ₖ
      (Kernel.comap (P.posteriorCoordKernel 1) (fun y : Fin 2 → ℝ ↦ y 1)
        (measurable_pi_apply 1)))
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm

@[simp]
theorem posteriorKernel_apply (P : GaussianGameParams) (y : Fin 2 → ℝ) :
    P.posteriorKernel y = P.posteriorMeasure y := by
  rw [posteriorKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.comap_apply, Kernel.comap_apply, posteriorCoordKernel_apply,
    posteriorCoordKernel_apply, posteriorMeasure_def]
  have hpi := (measurePreserving_piFinTwo fun t : Fin 2 ↦ P.posteriorCoordMeasure t (y t)).symm
  exact hpi.map_eq

instance instIsMarkovKernelPosteriorKernel (P : GaussianGameParams) :
    IsMarkovKernel P.posteriorKernel :=
  ⟨fun y ↦ by rw [posteriorKernel_apply]; infer_instance⟩

/-- Posterior expectation `E[Θ_t | Y^{(i)}_t = y_t] = d_t * y_t` of coordinate `t`. -/
@[simp]
theorem integral_id_posteriorCoordMeasure (P : GaussianGameParams) (t : Fin 2) (y_t : ℝ) :
    ∫ θ_t, θ_t ∂P.posteriorCoordMeasure t y_t = P.posteriorMean t y_t := by
  rw [posteriorCoordMeasure_def, integral_id_gaussianReal]

/-- Posterior expectation `E[Θ_t | Y^{(i)} = y] = d_t * y_t` under the 2D posterior measure. -/
@[simp]
theorem integral_eval_posteriorMeasure (P : GaussianGameParams) (y : Fin 2 → ℝ) (t : Fin 2) :
    ∫ θ, θ t ∂P.posteriorMeasure y = P.posteriorMean t (y t) := by
  rw [posteriorMeasure_def]
  have heval := (measurePreserving_eval (fun s ↦ P.posteriorCoordMeasure s (y s)) t).hasLaw
  exact heval.integral_eq.trans (P.integral_id_posteriorCoordMeasure t (y t))

end GaussianGameParams

/-- Exact Bayesian Gaussian conjugate density identity: for each task `t ∈ {1, 2}`,
`f_{Θ_t}(θ_t) * f_{Y_t | Θ_t}(y_t | θ_t) = f_{Y_t}(y_t) * f_{Θ_t | Y_t}(θ_t | y_t)`. -/
theorem bayes_gaussianPDFReal_mul_eq (P : GaussianGameParams) (t : Fin 2) (θ_t y_t : ℝ) :
    gaussianPDFReal 0 (P.priorVar t) θ_t * gaussianPDFReal θ_t (P.noiseVar t) y_t =
      gaussianPDFReal 0 (P.priorVar t + P.noiseVar t) y_t *
        gaussianPDFReal (P.posteriorMean t y_t) (P.posteriorVar t) θ_t := by
  have hσ2 : 0 < P.σ t ^ 2 := sq_pos_of_pos (P.hσ t)
  have hα2 : 0 < P.α t ^ 2 := sq_pos_of_pos (P.hα t)
  have hσ_ne : P.σ t ≠ 0 := (P.hσ t).ne'
  have hα_ne : P.α t ≠ 0 := (P.hα t).ne'
  have hsum : 0 < P.α t ^ 2 + P.σ t ^ 2 := by positivity
  have hsum_ne : P.α t ^ 2 + P.σ t ^ 2 ≠ 0 := hsum.ne'
  have hsum_ne' : P.σ t ^ 2 + P.α t ^ 2 ≠ 0 := by linarith
  simp only [gaussianPDFReal, NNReal.coe_add, GaussianGameParams.coe_priorVar,
    GaussianGameParams.coe_noiseVar, GaussianGameParams.coe_posteriorVar,
    GaussianGameParams.posteriorMean_def, GaussianGameParams.posteriorShrinkage_def,
    GaussianGameParams.posteriorVarReal_def, sub_zero]
  have hmul :
      ((√(2 * π * P.σ t ^ 2))⁻¹ * rexp (-θ_t ^ 2 / (2 * P.σ t ^ 2))) *
        ((√(2 * π * P.α t ^ 2))⁻¹ * rexp (-(y_t - θ_t) ^ 2 / (2 * P.α t ^ 2))) =
      ((√(2 * π * P.σ t ^ 2))⁻¹ * (√(2 * π * P.α t ^ 2))⁻¹) *
        rexp (-θ_t ^ 2 / (2 * P.σ t ^ 2) + -(y_t - θ_t) ^ 2 / (2 * P.α t ^ 2)) := by
    rw [Real.exp_add]; ring
  have hmul2 :
      ((√(2 * π * (P.σ t ^ 2 + P.α t ^ 2)))⁻¹ *
        rexp (-y_t ^ 2 / (2 * (P.σ t ^ 2 + P.α t ^ 2)))) *
      ((√(2 * π * (P.α t ^ 2 * P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2))))⁻¹ *
        rexp (-(θ_t - P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2) * y_t) ^ 2 /
          (2 * (P.α t ^ 2 * P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2))))) =
      ((√(2 * π * (P.σ t ^ 2 + P.α t ^ 2)))⁻¹ *
        (√(2 * π * (P.α t ^ 2 * P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2))))⁻¹) *
        rexp (-y_t ^ 2 / (2 * (P.σ t ^ 2 + P.α t ^ 2)) +
          -(θ_t - P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2) * y_t) ^ 2 /
            (2 * (P.α t ^ 2 * P.σ t ^ 2 / (P.α t ^ 2 + P.σ t ^ 2)))) := by
    rw [Real.exp_add]; ring
  rw [hmul, hmul2]
  congr 1
  · rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp; ring
  · congr 1; field_simp; ring

/-- Bayes' rule form of the posterior Gaussian density:
`f_{Θ_t | Y_t}(θ_t | y_t) = f_{Θ_t}(θ_t) * f_{Y_t | Θ_t}(y_t | θ_t) / f_{Y_t}(y_t)`. -/
theorem posterior_gaussianPDFReal_eq_bayes (P : GaussianGameParams) (t : Fin 2) (θ_t y_t : ℝ) :
    gaussianPDFReal (P.posteriorMean t y_t) (P.posteriorVar t) θ_t =
      (gaussianPDFReal 0 (P.priorVar t) θ_t * gaussianPDFReal θ_t (P.noiseVar t) y_t) /
        gaussianPDFReal 0 (P.priorVar t + P.noiseVar t) y_t := by
  have hpos : 0 < gaussianPDFReal 0 (P.priorVar t + P.noiseVar t) y_t :=
    gaussianPDFReal_pos 0 (P.priorVar t + P.noiseVar t) y_t
      (add_pos (P.priorVar_pos t) (P.noiseVar_pos t)).ne'
  rw [bayes_gaussianPDFReal_mul_eq, mul_div_cancel_left₀ _ hpos.ne']

/-- 1D Bayes disintegration: the joint law of `(Θ_t + Z_t, Θ_t)` under `N(0, σ_t^2) ⊗ N(0, α_t^2)`
equals `N(0, σ_t^2 + α_t^2) ⊗ₘ posteriorCoordKernel t`. -/
theorem map_add_fst_prior_noise_eq_compProd (P : GaussianGameParams) (t : Fin 2) :
    ((gaussianReal 0 (P.priorVar t)).prod (gaussianReal 0 (P.noiseVar t))).map
      (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) =
      (gaussianReal 0 (P.priorVar t + P.noiseVar t)) ⊗ₘ (P.posteriorCoordKernel t) := by
  have hpv : P.priorVar t ≠ 0 := P.priorVar_ne_zero t
  have hnv : P.noiseVar t ≠ 0 := P.noiseVar_ne_zero t
  have hmv : P.priorVar t + P.noiseVar t ≠ 0 := (add_pos (P.priorVar_pos t) (P.noiseVar_pos t)).ne'
  have hpostv : P.posteriorVar t ≠ 0 := P.posteriorVar_ne_zero t
  refine Measure.ext_prod fun {s u} hs hu ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod hu),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1))
      (hs.prod hu)),
    Measure.compProd_apply_prod hs hu]
  have hstep1 : (fun θ : ℝ ↦ gaussianReal 0 (P.noiseVar t)
      (Prod.mk θ ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) ⁻¹' (s ×ˢ u)))) =
      u.indicator fun θ ↦ ∫⁻ y in s, gaussianPDF θ (P.noiseVar t) y := by
    funext θ
    by_cases hθ : θ ∈ u
    · rw [Set.indicator_of_mem hθ]
      have hpre : Prod.mk θ ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) ⁻¹' (s ×ˢ u)) =
          (fun z : ℝ ↦ θ + z) ⁻¹' s := by
        ext z; simp [hθ]
      rw [hpre, ← Measure.map_apply (measurable_const_add θ) hs,
        gaussianReal_map_const_add θ, zero_add, gaussianReal_apply θ hnv s]
    · rw [Set.indicator_of_notMem hθ]
      have hpre : Prod.mk θ ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) ⁻¹' (s ×ˢ u)) = ∅ := by
        ext z; simp [hθ]
      rw [hpre, measure_empty]
  have hm_noise : Measurable fun p : ℝ × ℝ ↦ gaussianPDF p.1 (P.noiseVar t) p.2 :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h_inner_meas :
      Measurable (fun θ : ℝ ↦ ∫⁻ y in s, gaussianPDF θ (P.noiseVar t) y) :=
    hm_noise.lintegral_prod_right'
  have hpdf_eq (p : ℝ × ℝ) :
      gaussianPDF 0 (P.priorVar t) p.1 * gaussianPDF p.1 (P.noiseVar t) p.2 =
        gaussianPDF 0 (P.priorVar t + P.noiseVar t) p.2 *
          gaussianPDF (P.posteriorMean t p.2) (P.posteriorVar t) p.1 := by
    simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      bayes_gaussianPDFReal_mul_eq]
  rw [hstep1, lintegral_indicator hu, gaussianReal_of_var_ne_zero 0 hpv,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (measurable_gaussianPDF 0 (P.priorVar t)) h_inner_meas hu]
  have hL1 :
      (∫⁻ θ in u, (gaussianPDF 0 (P.priorVar t) *
        fun θ ↦ ∫⁻ y in s, gaussianPDF θ (P.noiseVar t) y) θ) =
        ∫⁻ θ in u, ∫⁻ y in s,
          gaussianPDF 0 (P.priorVar t) θ * gaussianPDF θ (P.noiseVar t) y := by
    refine setLIntegral_congr_fun hu fun θ _ ↦ ?_
    dsimp only [Pi.mul_apply]
    exact (lintegral_const_mul (gaussianPDF 0 (P.priorVar t) θ)
      (measurable_gaussianPDF θ (P.noiseVar t))).symm
  have h_prod_meas :
      Measurable (fun p : ℝ × ℝ ↦
        gaussianPDF 0 (P.priorVar t) p.1 * gaussianPDF p.1 (P.noiseVar t) p.2) :=
    ((measurable_gaussianPDF 0 (P.priorVar t)).comp measurable_fst).mul hm_noise
  have hswap :
      (∫⁻ θ in u, ∫⁻ y in s,
        gaussianPDF 0 (P.priorVar t) θ * gaussianPDF θ (P.noiseVar t) y) =
      ∫⁻ y in s, ∫⁻ θ in u,
        gaussianPDF 0 (P.priorVar t) θ * gaussianPDF θ (P.noiseVar t) y :=
    lintegral_lintegral_swap (μ := volume.restrict u) (ν := volume.restrict s)
      h_prod_meas.aemeasurable
  have hL2 :
      (∫⁻ y in s, ∫⁻ θ in u,
        gaussianPDF 0 (P.priorVar t) θ * gaussianPDF θ (P.noiseVar t) y) =
      ∫⁻ y in s, (gaussianPDF 0 (P.priorVar t + P.noiseVar t) *
        fun y ↦ P.posteriorCoordKernel t y u) y := by
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    have hinner :
        (∫⁻ θ in u, gaussianPDF 0 (P.priorVar t) θ * gaussianPDF θ (P.noiseVar t) y) =
          ∫⁻ θ in u, gaussianPDF 0 (P.priorVar t + P.noiseVar t) y *
            gaussianPDF (P.posteriorMean t y) (P.posteriorVar t) θ :=
      setLIntegral_congr_fun hu fun θ _ ↦ hpdf_eq (θ, y)
    rw [hinner, lintegral_const_mul _ (measurable_gaussianPDF _ _), Pi.mul_apply,
      P.posteriorCoordKernel_apply, P.posteriorCoordMeasure_def, gaussianReal_apply _ hpostv u]
  rw [hL1, hswap, hL2, ← setLIntegral_withDensity_eq_setLIntegral_mul volume
    (measurable_gaussianPDF 0 (P.priorVar t + P.noiseVar t))
    (Kernel.measurable_coe _ hu) hs, ← gaussianReal_of_var_ne_zero 0 hmv]

private theorem ext_prod_prod_real {μ ν : Measure ((ℝ × ℝ) × (ℝ × ℝ))} [IsFiniteMeasure μ]
    (h : ∀ s₀ s₁ u₀ u₁ : Set ℝ,
      MeasurableSet s₀ → MeasurableSet s₁ → MeasurableSet u₀ → MeasurableSet u₁ →
      μ ((s₀ ×ˢ s₁) ×ˢ (u₀ ×ˢ u₁)) = ν ((s₀ ×ˢ s₁) ×ˢ (u₀ ×ˢ u₁))) :
    μ = ν := by
  have hbox : ∀ (A : Set (ℝ × ℝ)) (u₀ u₁ : Set ℝ),
      MeasurableSet A → MeasurableSet u₀ → MeasurableSet u₁ →
      μ (A ×ˢ (u₀ ×ˢ u₁)) = ν (A ×ˢ (u₀ ×ˢ u₁)) := by
    intro A u₀ u₁ hA hu₀ hu₁
    let B : Set (ℝ × ℝ) := u₀ ×ˢ u₁
    have hfst : (μ.restrict (Set.univ ×ˢ B)).fst = (ν.restrict (Set.univ ×ˢ B)).fst := by
      refine Measure.ext_prod fun {s₀ s₁} hs₀ hs₁ ↦ ?_
      have hpre : Prod.fst ⁻¹' (s₀ ×ˢ s₁) ∩ (Set.univ ×ˢ B) = (s₀ ×ˢ s₁) ×ˢ B := by
        ext p; simp
      rw [Measure.fst_apply (hs₀.prod hs₁), Measure.fst_apply (hs₀.prod hs₁),
        Measure.restrict_apply (measurable_fst (hs₀.prod hs₁)),
        Measure.restrict_apply (measurable_fst (hs₀.prod hs₁)), hpre, h s₀ s₁ u₀ u₁ hs₀ hs₁ hu₀ hu₁]
    have hA_eq := congrArg (fun m : Measure (ℝ × ℝ) ↦ m A) hfst
    have hpreA : Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ B) = A ×ˢ B := by
      ext p; simp
    simpa only [Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA), hpreA] using hA_eq
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hsnd : (μ.restrict (A ×ˢ Set.univ)).snd = (ν.restrict (A ×ˢ Set.univ)).snd := by
    refine Measure.ext_prod fun {u₀ u₁} hu₀ hu₁ ↦ ?_
    have hpre : Prod.snd ⁻¹' (u₀ ×ˢ u₁) ∩ (A ×ˢ Set.univ) = A ×ˢ (u₀ ×ˢ u₁) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      tauto
    rw [Measure.snd_apply (hu₀.prod hu₁), Measure.snd_apply (hu₀.prod hu₁),
      Measure.restrict_apply (measurable_snd (hu₀.prod hu₁)),
      Measure.restrict_apply (measurable_snd (hu₀.prod hu₁)), hpre, hbox A u₀ u₁ hA hu₀ hu₁]
  have hB_eq := congrArg (fun m : Measure (ℝ × ℝ) ↦ m B) hsnd
  have hpreB : Prod.snd ⁻¹' B ∩ (A ×ˢ Set.univ) = A ×ˢ B := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    tauto
  simpa only [Measure.snd_apply hB, Measure.restrict_apply (measurable_snd hB), hpreB] using hB_eq

private def swapMidPair : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-- 2D Bayes disintegration on the single-agent observation space `(Θ, Z^{(i)})`:
pushing forward `priorMeasure × noiseVecMeasure` by `(θ, z) ↦ (θ + z, θ)` equals
`obsMarginalMeasure ⊗ₘ posteriorKernel`. -/
theorem map_add_fst_prior_noiseVec_eq_compProd (P : GaussianGameParams) :
    (P.priorMeasure.prod P.noiseVecMeasure).map
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1)) =
      P.obsMarginalMeasure ⊗ₘ P.posteriorKernel := by
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo fun _ ↦ ℝ
  let Ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (e2.prodCongr e2).trans swapMidPair
  have hΨ_apply (x y : Fin 2 → ℝ) : Ψ (x, y) = ((x 0, y 0), (x 1, y 1)) := rfl
  let μp₀ := gaussianReal 0 (P.priorVar 0)
  let μp₁ := gaussianReal 0 (P.priorVar 1)
  let μn₀ := gaussianReal 0 (P.noiseVar 0)
  let μn₁ := gaussianReal 0 (P.noiseVar 1)
  let μm₀ := gaussianReal 0 (P.priorVar 0 + P.noiseVar 0)
  let μm₁ := gaussianReal 0 (P.priorVar 1 + P.noiseVar 1)
  have h_e2_prior : P.priorMeasure.map e2 = μp₀.prod μp₁ := by
    rw [GaussianGameParams.priorMeasure_def]
    exact (measurePreserving_piFinTwo fun t ↦ gaussianReal 0 (P.priorVar t)).map_eq
  have h_e2_noise : P.noiseVecMeasure.map e2 = μn₀.prod μn₁ := by
    rw [GaussianGameParams.noiseVecMeasure_def]
    exact (measurePreserving_piFinTwo fun t ↦ gaussianReal 0 (P.noiseVar t)).map_eq
  have h_e2_marg : P.obsMarginalMeasure.map e2 = μm₀.prod μm₁ := by
    rw [GaussianGameParams.obsMarginalMeasure_def]
    exact (measurePreserving_piFinTwo fun t ↦ gaussianReal 0 (P.priorVar t + P.noiseVar t)).map_eq
  have h_prior_noise_Ψ :
      (P.priorMeasure.prod P.noiseVecMeasure).map Ψ = (μp₀.prod μn₀).prod (μp₁.prod μn₁) := by
    refine ext_prod_prod_real fun a b c d ha hb hc hd ↦ ?_
    have hpre : Ψ ⁻¹' ((a ×ˢ b) ×ˢ (c ×ˢ d)) = (e2 ⁻¹' (a ×ˢ c)) ×ˢ (e2 ⁻¹' (b ×ˢ d)) := by
      ext ⟨θ, z⟩
      simp only [Set.mem_preimage, Set.mem_prod, hΨ_apply, e2, MeasurableEquiv.piFinTwo_apply]
      tauto
    rw [Measure.map_apply Ψ.measurable ((ha.prod hb).prod (hc.prod hd)), hpre,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      ← Measure.map_apply e2.measurable (ha.prod hc), h_e2_prior, Measure.prod_prod,
      ← Measure.map_apply e2.measurable (hb.prod hd), h_e2_noise, Measure.prod_prod]
    ring
  have hLHS_Ψ :
      (((P.priorMeasure.prod P.noiseVecMeasure).map
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1))).map Ψ) =
        (μm₀ ⊗ₘ P.posteriorCoordKernel 0).prod (μm₁ ⊗ₘ P.posteriorCoordKernel 1) := by
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1)
    have hcomp :
        (⇑Ψ ∘ fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1)) =
          Prod.map f f ∘ ⇑Ψ := by
      funext ⟨θ, z⟩; simp [hΨ_apply, f]
    rw [Measure.map_map Ψ.measurable (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) Ψ.measurable, h_prior_noise_Ψ,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      map_add_fst_prior_noise_eq_compProd P 0, map_add_fst_prior_noise_eq_compProd P 1]
  have hRHS_Ψ :
      ((P.obsMarginalMeasure ⊗ₘ P.posteriorKernel).map Ψ) =
        (μm₀ ⊗ₘ P.posteriorCoordKernel 0).prod (μm₁ ⊗ₘ P.posteriorCoordKernel 1) := by
    refine ext_prod_prod_real fun s₀ u₀ s₁ u₁ hs₀ hu₀ hs₁ hu₁ ↦ ?_
    have hpre : Ψ ⁻¹' ((s₀ ×ˢ u₀) ×ˢ (s₁ ×ˢ u₁)) =
        (e2 ⁻¹' (s₀ ×ˢ s₁)) ×ˢ (e2 ⁻¹' (u₀ ×ˢ u₁)) := by
      ext ⟨y, θ⟩
      simp only [Set.mem_preimage, Set.mem_prod, hΨ_apply, e2, MeasurableEquiv.piFinTwo_apply]
      tauto
    rw [Measure.map_apply Ψ.measurable ((hs₀.prod hu₀).prod (hs₁.prod hu₁)), hpre,
      Measure.compProd_apply_prod (e2.measurable (hs₀.prod hs₁)) (e2.measurable (hu₀.prod hu₁)),
      Measure.prod_prod, Measure.compProd_apply_prod hs₀ hu₀, Measure.compProd_apply_prod hs₁ hu₁]
    have hker (y : Fin 2 → ℝ) :
        P.posteriorKernel y (e2 ⁻¹' (u₀ ×ˢ u₁)) =
          P.posteriorCoordKernel 0 (y 0) u₀ * P.posteriorCoordKernel 1 (y 1) u₁ := by
      rw [P.posteriorKernel_apply, P.posteriorMeasure_def,
        ← Measure.map_apply e2.measurable (hu₀.prod hu₁),
        (measurePreserving_piFinTwo fun t ↦ P.posteriorCoordMeasure t (y t)).map_eq,
        Measure.prod_prod, P.posteriorCoordKernel_apply, P.posteriorCoordKernel_apply]
    simp_rw [hker]
    have hm₀ : Measurable fun x : ℝ ↦ P.posteriorCoordKernel 0 x u₀ := Kernel.measurable_coe _ hu₀
    have hm₁ : Measurable fun x : ℝ ↦ P.posteriorCoordKernel 1 x u₁ := Kernel.measurable_coe _ hu₁
    rw [← lintegral_indicator (e2.measurable (hs₀.prod hs₁))]
    have hind_eq :
        ((e2 ⁻¹' (s₀ ×ˢ s₁)).indicator fun y ↦
            P.posteriorCoordKernel 0 (y 0) u₀ * P.posteriorCoordKernel 1 (y 1) u₁) =
          (fun p : ℝ × ℝ ↦
            s₀.indicator (fun x ↦ P.posteriorCoordKernel 0 x u₀) p.1 *
              s₁.indicator (fun x ↦ P.posteriorCoordKernel 1 x u₁) p.2) ∘ e2 := by
      funext y
      by_cases hy₀ : y 0 ∈ s₀ <;> by_cases hy₁ : y 1 ∈ s₁ <;>
        simp [Set.indicator, e2, hy₀, hy₁]
    have hind_prod_meas :
        Measurable (fun p : ℝ × ℝ ↦
          s₀.indicator (fun x ↦ P.posteriorCoordKernel 0 x u₀) p.1 *
            s₁.indicator (fun x ↦ P.posteriorCoordKernel 1 x u₁) p.2) :=
      ((hm₀.indicator hs₀).comp measurable_fst).mul ((hm₁.indicator hs₁).comp measurable_snd)
    rw [hind_eq]
    change ∫⁻ a : Fin 2 → ℝ,
        (s₀.indicator (fun x ↦ P.posteriorCoordKernel 0 x u₀) (e2 a).1 *
          s₁.indicator (fun x ↦ P.posteriorCoordKernel 1 x u₁) (e2 a).2)
        ∂P.obsMarginalMeasure = _
    rw [← lintegral_map hind_prod_meas e2.measurable, h_e2_marg,
      lintegral_prod _ hind_prod_meas.aemeasurable]
    simp_rw [lintegral_const_mul _ (hm₁.indicator hs₁), lintegral_mul_const _ (hm₀.indicator hs₀),
      lintegral_indicator hs₀, lintegral_indicator hs₁]
  have hΨ_eq :
      ((P.priorMeasure.prod P.noiseVecMeasure).map
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1))).map Ψ =
        (P.obsMarginalMeasure ⊗ₘ P.posteriorKernel).map Ψ :=
    hLHS_Ψ.trans hRHS_Ψ.symm
  calc
    (P.priorMeasure.prod P.noiseVecMeasure).map
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1))
      = (((P.priorMeasure.prod P.noiseVecMeasure).map
          (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1))).map Ψ).map
            Ψ.symm := by
          rw [Measure.map_map Ψ.symm.measurable Ψ.measurable]; simp
    _ = ((P.obsMarginalMeasure ⊗ₘ P.posteriorKernel).map Ψ).map Ψ.symm := by rw [hΨ_eq]
    _ = P.obsMarginalMeasure ⊗ₘ P.posteriorKernel := by
          rw [Measure.map_map Ψ.symm.measurable Ψ.measurable]; simp

/-- 2D Bayes joint disintegration on the exogenous space `(Θ, Z)`:
the joint law of `(Y^{(i)}, Θ)` under `P.exogenousMeasure N` equals
`P.obsMarginalMeasure ⊗ₘ P.posteriorKernel`. -/
theorem map_agentObs_fst_exogenousMeasure {N : ℕ} (P : GaussianGameParams) (i : Fin N) :
    (P.exogenousMeasure N).map (fun ω ↦ (agentObs i ω, ω.1)) =
      P.obsMarginalMeasure ⊗ₘ P.posteriorKernel := by
  have hmp_eval :
      MeasurePreserving (fun Z : Fin N → Fin 2 → ℝ ↦ Z i)
        (P.noiseMeasure N) P.noiseVecMeasure := by
    rw [GaussianGameParams.noiseMeasure_def]
    exact measurePreserving_eval (fun _ ↦ P.noiseVecMeasure) i
  have hmp_pair :
      MeasurePreserving (Prod.map id (fun Z : Fin N → Fin 2 → ℝ ↦ Z i))
        (P.exogenousMeasure N) (P.priorMeasure.prod P.noiseVecMeasure) := by
    rw [GaussianGameParams.exogenousMeasure_def]
    exact (MeasurePreserving.id P.priorMeasure).prod hmp_eval
  have hcomp :
      (fun ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ) ↦ (agentObs i ω, ω.1)) =
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1)) ∘
          Prod.map id (fun Z : Fin N → Fin 2 → ℝ ↦ Z i) := by
    funext ω; simp [agentObs_def]
  rw [hcomp, ← Measure.map_map (by fun_prop) hmp_pair.measurable, hmp_pair.map_eq]
  exact map_add_fst_prior_noiseVec_eq_compProd P

/-- Marginal law of agent `i`'s observation vector `Y^{(i)}` under `P.exogenousMeasure N`. -/
theorem map_agentObs_exogenousMeasure {N : ℕ} (P : GaussianGameParams) (i : Fin N) :
    (P.exogenousMeasure N).map (agentObs i) = P.obsMarginalMeasure := by
  rw [← Measure.fst_map_prodMk (measurable_agentObs i) measurable_fst,
    map_agentObs_fst_exogenousMeasure P i, Measure.fst_compProd]

/-- Exact `ProbabilityTheory.condDistrib` disintegration of task difficulties `Θ` given agent `i`'s
observation `Y^{(i)}`: `condDistrib Prod.fst (agentObs i) (P.exogenousMeasure N)` agrees
`P.obsMarginalMeasure`-almost everywhere with `P.posteriorKernel`. -/
theorem condDistrib_fst_agentObs_ae_eq {N : ℕ} (P : GaussianGameParams) (i : Fin N) :
    condDistrib Prod.fst (agentObs i) (P.exogenousMeasure N) =ᵐ[P.obsMarginalMeasure]
      P.posteriorKernel := by
  have h := condDistrib_ae_eq_of_measure_eq_compProd
    (μ := P.exogenousMeasure N) (measurable_agentObs i).aemeasurable measurable_fst.aemeasurable
    (κ := P.posteriorKernel)
  rw [map_agentObs_exogenousMeasure P i] at h
  exact h (map_agentObs_fst_exogenousMeasure P i)

/-- Joint law of `(Y^{(i)}, Θ, Z^{(j)})` for any distinct neighbor `j ≠ i` under
`P.exogenousMeasure N`. -/
theorem map_agentObs_fst_noise_exogenousMeasure {N : ℕ} (P : GaussianGameParams)
    {i j : Fin N} (hji : j ≠ i) :
    (P.exogenousMeasure N).map (fun ω ↦ ((agentObs i ω, ω.1), ω.2 j)) =
      (P.obsMarginalMeasure ⊗ₘ P.posteriorKernel).prod P.noiseVecMeasure := by
  have hmp_pair :
      MeasurePreserving (fun Z : Fin N → Fin 2 → ℝ ↦ (Z i, Z j))
        (P.noiseMeasure N) (P.noiseVecMeasure.prod P.noiseVecMeasure) := by
    rw [GaussianGameParams.noiseMeasure_def]
    exact TauCeti.measurePreserving_eval_pair (fun _ ↦ P.noiseVecMeasure) hji.symm
  have hmp_exo :
      MeasurePreserving (Prod.map id (fun Z : Fin N → Fin 2 → ℝ ↦ (Z i, Z j)))
        (P.exogenousMeasure N)
        (P.priorMeasure.prod (P.noiseVecMeasure.prod P.noiseVecMeasure)) := by
    rw [GaussianGameParams.exogenousMeasure_def]
    exact (MeasurePreserving.id P.priorMeasure).prod hmp_pair
  have hmp_assoc :
      MeasurePreserving
        (MeasurableEquiv.prodAssoc (α := Fin 2 → ℝ) (β := Fin 2 → ℝ) (γ := Fin 2 → ℝ)).symm
        (P.priorMeasure.prod (P.noiseVecMeasure.prod P.noiseVecMeasure))
        ((P.priorMeasure.prod P.noiseVecMeasure).prod P.noiseVecMeasure) :=
    (measurePreserving_prodAssoc P.priorMeasure P.noiseVecMeasure P.noiseVecMeasure).symm
  have hcomp :
      (fun ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ) ↦ ((agentObs i ω, ω.1), ω.2 j)) =
        Prod.map (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (fun t ↦ q.1 t + q.2 t, q.1)) id ∘
          ⇑(MeasurableEquiv.prodAssoc
            (α := Fin 2 → ℝ) (β := Fin 2 → ℝ) (γ := Fin 2 → ℝ)).symm ∘
          Prod.map id (fun Z : Fin N → Fin 2 → ℝ ↦ (Z i, Z j)) := by
    funext ω; simp [agentObs_def, MeasurableEquiv.prodAssoc]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) hmp_exo.measurable, hmp_exo.map_eq, hmp_assoc.map_eq,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id,
    map_add_fst_prior_noiseVec_eq_compProd P]

/-! ### Section 3: Linear Gaussian Law and Coordinate Integrability Helpers -/

/-- Centered linear combination of two independent Gaussian coordinates is centered Gaussian with
variance `c₀^2 v₀ + c₁^2 v₁`. -/
theorem pi_gaussianReal_map_centered_linear (m : Fin 2 → ℝ) (v : Fin 2 → ℝ≥0)
    (c : Fin 2 → ℝ) :
    (Measure.pi fun t : Fin 2 ↦ gaussianReal (m t) (v t)).map
      (fun θ : Fin 2 → ℝ ↦ c 0 * (θ 0 - m 0) + c 1 * (θ 1 - m 1)) =
      gaussianReal 0 ⟨c 0 ^ 2 * (v 0 : ℝ) + c 1 ^ 2 * (v 1 : ℝ), by positivity⟩ := by
  have hcomp : (fun θ : Fin 2 → ℝ ↦ c 0 * (θ 0 - m 0) + c 1 * (θ 1 - m 1)) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        (Prod.map (fun x : ℝ ↦ -(c 0 * m 0) + c 0 * x) (fun x : ℝ ↦ -(c 1 * m 1) + c 1 * x)) ∘
        (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) := by
    funext θ
    simp only [Function.comp_apply, MeasurableEquiv.piFinTwo_apply, Prod.map_apply]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_piFinTwo (fun t : Fin 2 ↦ gaussianReal (m t) (v t))).map_eq,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_add_const_mul, gaussianReal_map_const_add_const_mul]
  simp only [neg_add_cancel]
  change (gaussianReal 0 (⟨c 0 ^ 2, sq_nonneg _⟩ * v 0)) ∗
    (gaussianReal 0 (⟨c 1 ^ 2, sq_nonneg _⟩ * v 1)) = _
  rw [gaussianReal_conv_gaussianReal, add_zero]
  rfl

theorem integrable_abs_eval_priorMeasure (P : GaussianGameParams) (t : Fin 2) :
    Integrable (fun θ : Fin 2 → ℝ ↦ |θ t|) P.priorMeasure := by
  have hmp : MeasurePreserving (fun θ : Fin 2 → ℝ ↦ θ t) P.priorMeasure
      (gaussianReal 0 (P.priorVar t)) := by
    rw [GaussianGameParams.priorMeasure_def]
    exact measurePreserving_eval (fun s ↦ gaussianReal 0 (P.priorVar s)) t
  have hid : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 (P.priorVar t)) := by
    simpa [Real.norm_eq_abs] using ((memLp_id_gaussianReal 1).integrable le_rfl).norm
  exact hmp.integrable_comp_of_integrable hid

theorem memLp_eval_obsMarginalMeasure (P : GaussianGameParams) (t : Fin 2) (p : ℝ≥0) :
    MemLp (fun y : Fin 2 → ℝ ↦ y t) p P.obsMarginalMeasure := by
  have hmp : MeasurePreserving (fun y : Fin 2 → ℝ ↦ y t) P.obsMarginalMeasure
      (gaussianReal 0 (P.priorVar t + P.noiseVar t)) := by
    rw [GaussianGameParams.obsMarginalMeasure_def]
    exact measurePreserving_eval (fun s ↦ gaussianReal 0 (P.priorVar s + P.noiseVar s)) t
  exact (memLp_id_gaussianReal p).comp_measurePreserving hmp

theorem integrable_eval_obsMarginalMeasure (P : GaussianGameParams) (t : Fin 2) :
    Integrable (fun y : Fin 2 → ℝ ↦ y t) P.obsMarginalMeasure :=
  (memLp_eval_obsMarginalMeasure P t 1).integrable le_rfl

theorem integrable_abs_eval_obsMarginalMeasure (P : GaussianGameParams) (t : Fin 2) :
    Integrable (fun y : Fin 2 → ℝ ↦ |y t|) P.obsMarginalMeasure :=
  (integrable_eval_obsMarginalMeasure P t).abs

theorem integrable_eval_posteriorMeasure (P : GaussianGameParams)
    (y : Fin 2 → ℝ) (t : Fin 2) :
    Integrable (fun θ : Fin 2 → ℝ ↦ θ t) (P.posteriorMeasure y) := by
  have hmp : MeasurePreserving (fun θ : Fin 2 → ℝ ↦ θ t) (P.posteriorMeasure y)
      (P.posteriorCoordMeasure t (y t)) := by
    rw [GaussianGameParams.posteriorMeasure_def]
    exact measurePreserving_eval (fun s ↦ P.posteriorCoordMeasure s (y s)) t
  have hid : Integrable id (P.posteriorCoordMeasure t (y t)) := by
    rw [GaussianGameParams.posteriorCoordMeasure_def]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact hmp.integrable_comp_of_integrable hid

end Papers.arxiv_2212_10968

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "The Bayes Estimator of
   a Conditional Density: Consistency", arXiv:2206.12379 (v1), https://arxiv.org/abs/2206.12379.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12379.DoobIdentifiability
public import Papers.arxiv_2206_12379.Framework

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving

/-!
# Conditional Densities, Posterior Predictive Conditional Densities, and Lemma 1

This module formalizes the conditional density calculus, the posterior predictive conditional
density, and the complete proof of Lemma 1 in Sections 3 and 4 of
Agustín G. Nogales, *"The Bayes Estimator of a Conditional Density: Consistency"*,
`arXiv:2206.12379v1`, under standard Lean axioms.

## Main declarations

- **Marginal and conditional densities**:
  `margDensityFst`, `condDensity`, `measurable_margDensityFst`, `measurable_condDensity`,
  `map_fst_withDensity_eq`, `ae_map_fst_withDensity_pos`, `condDistrib_snd_fst_withDensity_ae_eq`,
  `condDensity_rescaled_ae_eq`.
- **Posterior predictive conditional densities**:
  `postPredDensity`, `postPredCondDensity`, `measurable_uncurry_postPredDensity`,
  `measurable_postPredCondDensity`, `samplePosteriorPredictive_eq_withDensity`,
  `condDistrib_samplePosteriorPredictive_ae_eq`, `postPredCondDensity_rescaled_eq`.
- **Auxiliary space $\mu_2 \times \Pi_I$ and Lemma 1**:
  `auxJointMeasure`, `auxProjTestSnd`, `auxProjSample`, `auxProjSampleCoord`,
  `auxProjSamplePrefix`, `auxProjTest`, `auxProjTestFst`, `auxProjTestSndObs`, `auxProjParam`,
  `integrable_condDensity_auxJointMeasure`, `setIntegral_condDensity_eq_postPredCondDensity`,
  `lemma1_fin_condExp_ae_eq`, `lemma1_fin_condDistrib_ae_eq`, `lemma1_nat_condExp_ae_eq`.

## Source correspondence

- **Section 3, conditional density and posterior predictive conditional density** (lines 208–218):
  $f_\theta^{X_2 \mid X_1 = x_1}(x_2) = f_\theta(x_1, x_2) / f_{\theta, X_1}(x_1)$ (`condDensity`)
  and $(f_{n, x'}^*)^{X_2 \mid X_1 = x_1}(x_2)$ (`postPredCondDensity`).
- **Section 3, auxiliary Bayesian experiment and Lemma 1 (`\label{lemma1}`, lines 248–273) and
  Section 4, Proof of the Lemma (lines 359–442)**: auxiliary probability space
  $(\Omega_2 \times (\Omega_1 \times \Omega_2)^{\mathbb{N}} \times (\Omega_1 \times \Omega_2) \times
  \Theta, \mu_2 \times \Pi_{\mathbb{N}})$, projections $K, I', I'_n, I'_{(n)}, I, I_1, I_2, J$,
  disintegration equations (6)–(9), and both parts of Lemma 1 (`lemma1_fin_condExp_ae_eq`,
  `lemma1_fin_condDistrib_ae_eq`, `lemma1_nat_condExp_ae_eq`).

## Formalization Notes

None in the conditional density definitions and Lemma 1 formalized in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2206_12379

/-! ### 1. Marginal and Conditional Densities -/

section ConditionalDensityCalculus

variable {Ω₁ Ω₂ : Type*}

/-- First marginal density $g_1(x_1) := \int_{\Omega_2} g(x_1, t)\,\mathrm{d}\mu_2(t)$ of a joint
density $g : \Omega_1 \times \Omega_2 \to \mathbb{R}$ with respect to $\mu_2$. -/
noncomputable def margDensityFst [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) (g : Ω₁ × Ω₂ → ℝ) (x₁ : Ω₁) : ℝ :=
  ∫ t, g (x₁, t) ∂μ₂

/-- Unfolding equation for `margDensityFst`. -/
@[grind =] theorem margDensityFst_def [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) (g : Ω₁ × Ω₂ → ℝ) (x₁ : Ω₁) :
    margDensityFst μ₂ g x₁ = ∫ t, g (x₁, t) ∂μ₂ := rfl

/-- Conditional density $g^{X_2 \mid X_1 = x_1}(x_2) := g(x_1, x_2) / g_1(x_1)$ of $X_2$ given
$X_1 = x_1$ with respect to $\mu_2$ (evaluating to `0` on the null set where $g_1(x_1) = 0$). -/
noncomputable def condDensity {Θ : Type*} [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) (f : Θ → Ω₁ × Ω₂ → ℝ) (θ : Θ) (x₁ : Ω₁) (x₂ : Ω₂) : ℝ :=
  f θ (x₁, x₂) / margDensityFst μ₂ (f θ) x₁

/-- Unfolding equation for `condDensity`. -/
@[grind =] theorem condDensity_def {Θ : Type*} [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) (f : Θ → Ω₁ × Ω₂ → ℝ) (θ : Θ) (x₁ : Ω₁) (x₂ : Ω₂) :
    condDensity μ₂ f θ x₁ x₂ = f θ (x₁, x₂) / margDensityFst μ₂ (f θ) x₁ := rfl

/-- Measurability of `margDensityFst μ₂ g` when `g` is measurable and `μ₂` is $\sigma$-finite. -/
theorem measurable_margDensityFst [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) [SigmaFinite μ₂] {g : Ω₁ × Ω₂ → ℝ} (hg : Measurable g) :
    Measurable (margDensityFst μ₂ g) :=
  hg.stronglyMeasurable.integral_prod_right'.measurable

/-- Joint measurability of `(θ, x₁, x₂) ↦ condDensity μ₂ f θ x₁ x₂` when `Function.uncurry f` is
measurable and `μ₂` is $\sigma$-finite. -/
theorem measurable_condDensity {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) [SigmaFinite μ₂] {f : Θ → Ω₁ × Ω₂ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : Θ × Ω₁ × Ω₂ ↦ condDensity μ₂ f p.1 p.2.1 p.2.2) := by
  have hm_pair : Measurable (fun q : (Θ × Ω₁) × Ω₂ ↦ f q.1.1 (q.1.2, q.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hm_marg : Measurable (fun r : Θ × Ω₁ ↦ margDensityFst μ₂ (f r.1) r.2) :=
    hm_pair.stronglyMeasurable.integral_prod_right'.measurable
  exact hf.div (hm_marg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- Nonnegativity of `margDensityFst μ₂ g` when `0 ≤ g`. -/
theorem margDensityFst_nonneg [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) {g : Ω₁ × Ω₂ → ℝ} (hg : ∀ x, 0 ≤ g x) (x₁ : Ω₁) :
    0 ≤ margDensityFst μ₂ g x₁ :=
  integral_nonneg fun t ↦ hg (x₁, t)

/-- Nonnegativity of `condDensity μ₂ f θ x₁ x₂` when `0 ≤ f`. -/
theorem condDensity_nonneg {Θ : Type*} [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) {f : Θ → Ω₁ × Ω₂ → ℝ}
    (hf : ∀ θ x, 0 ≤ f θ x) (θ : Θ) (x₁ : Ω₁) (x₂ : Ω₂) :
    0 ≤ condDensity μ₂ f θ x₁ x₂ :=
  div_nonneg (hf θ (x₁, x₂)) (margDensityFst_nonneg μ₂ (hf θ) x₁)

private lemma ae_integrable_snd_of_integrable_prod [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    {g : Ω₁ × Ω₂ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (μ₁.prod μ₂)) :
    ∀ᵐ x₁ ∂μ₁, Integrable (fun t ↦ g (x₁, t)) μ₂ ∧
      ENNReal.ofReal (margDensityFst μ₂ g x₁) = ∫⁻ t, ENNReal.ofReal (g (x₁, t)) ∂μ₂ := by
  have hae_lt : ∀ᵐ x₁ ∂μ₁, ∫⁻ t, ENNReal.ofReal (g (x₁, t)) ∂μ₂ < ⊤ := by
    refine ae_lt_top ((ENNReal.measurable_ofReal.comp hg_meas).lintegral_prod_right') ?_
    rw [← lintegral_prod (fun x ↦ ENNReal.ofReal (g x))
      (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nonneg)).mp hg_int.2).ne
  filter_upwards [hae_lt] with x₁ hlt
  have hint : Integrable (fun t ↦ g (x₁, t)) μ₂ :=
    ⟨(hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ₂ fun t ↦ hg_nonneg (x₁, t))).mpr hlt⟩
  exact ⟨hint,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ₂ fun t ↦ hg_nonneg (x₁, t))⟩

/-- First marginal of `(μ₁.prod μ₂).withDensity (ofReal ∘ g)` has $\mu_1$-density
`margDensityFst μ₂ g`. -/
theorem map_fst_withDensity_eq [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    {g : Ω₁ × Ω₂ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (μ₁.prod μ₂)) :
    ((μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (g x))).map Prod.fst =
      μ₁.withDensity (fun x₁ ↦ ENNReal.ofReal (margDensityFst μ₂ g x₁)) := by
  ext A₁ hA₁
  rw [Measure.map_apply measurable_fst hA₁, withDensity_apply _ (measurable_fst hA₁),
    withDensity_apply _ hA₁]
  have hpre : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' A₁ = A₁ ×ˢ Set.univ := by ext x; simp
  rw [hpre, setLIntegral_prod (fun x ↦ ENNReal.ofReal (g x))
      (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable, Measure.restrict_univ]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_integrable_snd_of_integrable_prod μ₁ μ₂ hg_meas hg_nonneg hg_int]
    with x₁ hx₁
  exact hx₁.2.symm

/-- For `(((μ₁.prod μ₂).withDensity (ofReal ∘ g)).map Prod.fst)`-almost every $x_1$, the slice
$t \mapsto g(x_1, t)$ is $\mu_2$-integrable with strictly positive `margDensityFst μ₂ g x₁`,
and the conditional density integrates to `1`. -/
theorem ae_map_fst_withDensity_pos [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    {g : Ω₁ × Ω₂ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (μ₁.prod μ₂)) :
    let P := (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (g x))
    ∀ᵐ x₁ ∂(P.map Prod.fst),
      Integrable (fun t ↦ g (x₁, t)) μ₂ ∧ 0 < margDensityFst μ₂ g x₁ ∧
      Integrable (fun t ↦ g (x₁, t) / margDensityFst μ₂ g x₁) μ₂ ∧
      ∫ t, g (x₁, t) / margDensityFst μ₂ g x₁ ∂μ₂ = 1 := by
  intro P
  have hmap : P.map Prod.fst =
      μ₁.withDensity (fun x₁ ↦ ENNReal.ofReal (margDensityFst μ₂ g x₁)) :=
    map_fst_withDensity_eq μ₁ μ₂ hg_meas hg_nonneg hg_int
  have hac : P.map Prod.fst ≪ μ₁ := hmap ▸ withDensity_absolutelyContinuous μ₁ _
  have hm_meas : Measurable (margDensityFst μ₂ g) := measurable_margDensityFst μ₂ hg_meas
  have hpos : ∀ᵐ x₁ ∂(P.map Prod.fst), 0 < margDensityFst μ₂ g x₁ := by
    rw [ae_iff]
    have hZ : MeasurableSet {x₁ : Ω₁ | ¬ 0 < margDensityFst μ₂ g x₁} :=
      (measurableSet_lt measurable_const hm_meas).compl
    rw [hmap, withDensity_apply _ hZ]
    refine (setLIntegral_eq_zero_iff hZ hm_meas.ennreal_ofReal).mpr (ae_of_all μ₁ fun x₁ hx₁ ↦ ?_)
    exact ENNReal.ofReal_of_nonpos (not_lt.mp hx₁)
  filter_upwards [hac.ae_le (ae_integrable_snd_of_integrable_prod μ₁ μ₂ hg_meas hg_nonneg hg_int),
    hpos] with x₁ ⟨hint, _⟩ hgt
  refine ⟨hint, hgt, hint.div_const _, ?_⟩
  rw [integral_div, ← margDensityFst_def, div_self hgt.ne']

/-- Regular conditional distribution of `Prod.snd` given `Prod.fst` under
`P = (μ₁.prod μ₂).withDensity (ofReal ∘ g)` agrees `(P.map Prod.fst)`-almost everywhere with
$x_1 \mapsto \mu_2.\mathrm{withDensity}(\mathrm{ofReal} \circ (g(x_1, \cdot) / g_1(x_1)))$. -/
theorem condDistrib_snd_fst_withDensity_ae_eq [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    {g : Ω₁ × Ω₂ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (μ₁.prod μ₂))
    [IsFiniteMeasure ((μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (g x)))] :
    let P := (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (g x))
    condDistrib Prod.snd Prod.fst P =ᵐ[P.map Prod.fst]
      fun x₁ ↦ μ₂.withDensity
        (fun x₂ ↦ ENNReal.ofReal (g (x₁, x₂) / margDensityFst μ₂ g x₁)) := by
  intro P
  let dens : Ω₁ → Ω₂ → ℝ≥0∞ :=
    fun x₁ x₂ ↦ ENNReal.ofReal (g (x₁, x₂) / margDensityFst μ₂ g x₁)
  have hdens_meas : Measurable (Function.uncurry dens) :=
    ENNReal.measurable_ofReal.comp
      (hg_meas.div ((measurable_margDensityFst μ₂ hg_meas).comp measurable_fst))
  let κ : Kernel Ω₁ Ω₂ := (Kernel.const Ω₁ μ₂).withDensity dens
  have hκ_sub : ∀ x₁, κ x₁ Set.univ ≤ 1 := by
    intro x₁
    rw [Kernel.withDensity_apply (Kernel.const Ω₁ μ₂) hdens_meas, Kernel.const_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    by_cases hm : 0 < margDensityFst μ₂ g x₁
    · have hint : Integrable (fun t ↦ g (x₁, t)) μ₂ := by
        by_contra hnot
        have h0 : margDensityFst μ₂ g x₁ = 0 := integral_undef hnot
        exact hm.ne' h0
      have hdiv_int : Integrable (fun x₂ ↦ g (x₁, x₂) / margDensityFst μ₂ g x₁) μ₂ :=
        hint.div_const _
      have hdiv_nn : ∀ x₂, 0 ≤ g (x₁, x₂) / margDensityFst μ₂ g x₁ :=
        fun x₂ ↦ div_nonneg (hg_nonneg (x₁, x₂)) hm.le
      rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int (ae_of_all μ₂ hdiv_nn),
        integral_div, ← margDensityFst_def, div_self hm.ne', ENNReal.ofReal_one]
    · have hm0 : margDensityFst μ₂ g x₁ ≤ 0 := not_lt.mp hm
      have h0 : ∀ x₂, dens x₁ x₂ = 0 := fun x₂ ↦
        ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (hg_nonneg (x₁, x₂)) hm0)
      simp [h0]
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, hκ_sub⟩⟩
  have hcomp : (P.map Prod.fst) ⊗ₘ κ = P := by
    refine Measure.ext_prod fun {A₁} {A₂} hA₁ hA₂ ↦ ?_
    rw [Measure.compProd_apply_prod hA₁ hA₂,
      map_fst_withDensity_eq μ₁ μ₂ hg_meas hg_nonneg hg_int, restrict_withDensity hA₁,
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_margDensityFst μ₂ hg_meas).ennreal_ofReal (κ.measurable_coe hA₂),
      withDensity_apply _ (hA₁.prod hA₂),
      setLIntegral_prod (fun x ↦ ENNReal.ofReal (g x))
        (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable.restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_integrable_snd_of_integrable_prod μ₁ μ₂ hg_meas hg_nonneg hg_int]
      with x₁ ⟨hint, _⟩
    dsimp only [Pi.mul_apply]
    rw [Kernel.withDensity_apply (Kernel.const Ω₁ μ₂) hdens_meas, Kernel.const_apply,
      withDensity_apply _ hA₂]
    by_cases hm : 0 < margDensityFst μ₂ g x₁
    · have hnn : 0 ≤ margDensityFst μ₂ g x₁ := hm.le
      have hmeas_x₁ : Measurable (dens x₁) :=
        hdens_meas.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hmeas_x₁]
      refine setLIntegral_congr_fun hA₂ fun x₂ _ ↦ ?_
      dsimp only [dens]
      rw [← ENNReal.ofReal_mul hnn, mul_div_cancel₀ _ hm.ne']
    · have hm_le : margDensityFst μ₂ g x₁ ≤ 0 := not_lt.mp hm
      have hm_eq : margDensityFst μ₂ g x₁ = 0 :=
        le_antisymm hm_le (margDensityFst_nonneg μ₂ hg_nonneg x₁)
      have hae0 : (fun t ↦ g (x₁, t)) =ᵐ[μ₂] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ₂ fun t ↦ hg_nonneg (x₁, t)) hint).mp hm_eq
      have hmeas_x₁ : Measurable (fun x₂ ↦ ENNReal.ofReal (g (x₁, x₂))) :=
        ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_const.prodMk measurable_id))
      have hrhs0 : ∫⁻ x₂ in A₂, ENNReal.ofReal (g (x₁, x₂)) ∂μ₂ = 0 := by
        refine (setLIntegral_eq_zero_iff hA₂ hmeas_x₁).mpr ?_
        exact hae0.mono fun x₂ hx₂ _ ↦ by
          simp only [Pi.zero_apply] at hx₂
          simp only [hx₂, ENNReal.ofReal_zero]
      simp [hm_eq, hrhs0]
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
    measurable_fst.aemeasurable measurable_snd.aemeasurable (κ := κ)
    (by rw [Measure.map_id', hcomp])
  filter_upwards [hcd] with x₁ hx₁
  rw [hx₁, Kernel.withDensity_apply (Kernel.const Ω₁ μ₂) hdens_meas, Kernel.const_apply]

/-- Rescaling `μ₂` by a strictly positive measurable density `w : Ω₂ → ℝ` and dividing a joint
density by `w x₂` leaves `margDensityFst` unchanged and divides `condDensity` by `w x₂`. -/
theorem condDensity_rescaled_ae_eq {Θ : Type*} [MeasurableSpace Ω₂] (μ₂ : Measure Ω₂)
    {w : Ω₂ → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x₂, 0 < w x₂)
    (f : Θ → Ω₁ × Ω₂ → ℝ) (θ : Θ) (x₁ : Ω₁) (x₂ : Ω₂) :
    let μ'₂ := μ₂.withDensity (fun t ↦ ENNReal.ofReal (w t))
    let f' : Θ → Ω₁ × Ω₂ → ℝ := fun θ' x ↦ f θ' x / w x.2
    margDensityFst μ'₂ (f' θ) x₁ = margDensityFst μ₂ (f θ) x₁ ∧
      condDensity μ'₂ f' θ x₁ x₂ = condDensity μ₂ f θ x₁ x₂ / w x₂ := by
  intro μ'₂ f'
  have hmarg : margDensityFst μ'₂ (f' θ) x₁ = margDensityFst μ₂ (f θ) x₁ := by
    rw [margDensityFst_def, margDensityFst_def,
      integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (ae_of_all μ₂ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all μ₂ fun t ↦ ?_)
    dsimp only [f']
    rw [ENNReal.toReal_ofReal (hw_pos t).le, smul_eq_mul, mul_div_cancel₀ _ (hw_pos t).ne']
  refine ⟨hmarg, ?_⟩
  rw [condDensity_def, condDensity_def, hmarg]
  dsimp only [f']
  rw [div_div, mul_comm (w x₂), ← div_div]

end ConditionalDensityCalculus

/-! ### 2. Posterior Predictive Conditional Density -/

section PostPredConditionalDensity

variable {Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]

/-- Posterior predictive joint density $f^*_{I, x'}(x) := \int_\Theta f_\theta(x)\,
\mathrm{d}R^*_{I, x'}(\theta)$ on $\Omega_1 \times \Omega_2$ given an $I$-indexed sample $x'$. -/
noncomputable def postPredDensity (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (x' : I → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) : ℝ :=
  ∫ θ, f θ x ∂(samplePosterior I Q R x')

/-- Unfolding equation for `postPredDensity`. -/
@[grind =] theorem postPredDensity_def (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (x' : I → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) :
    postPredDensity I Q R f x' x = ∫ θ, f θ x ∂(samplePosterior I Q R x') := rfl

/-- Posterior predictive conditional density
$(f^*_{I, x'})^{X_2 \mid X_1 = x_1}(x_2) := f^*_{I, x'}(x_1, x_2) /
\int_{\Omega_2} f^*_{I, x'}(x_1, t)\,\mathrm{d}\mu_2(t)$ on $\Omega_2$. -/
noncomputable def postPredCondDensity (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) (x₂ : Ω₂) : ℝ :=
  condDensity (Θ := I → Ω₁ × Ω₂) μ₂ (postPredDensity I Q R f) x' x₁ x₂

/-- Unfolding equation for `postPredCondDensity`. -/
@[grind =] theorem postPredCondDensity_def (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) (x₂ : Ω₂) :
    postPredCondDensity I μ₂ Q R f x' x₁ x₂ =
      condDensity (Θ := I → Ω₁ × Ω₂) μ₂ (postPredDensity I Q R f) x' x₁ x₂ := rfl

/-- Joint measurability of `Function.uncurry (postPredDensity I Q R f)`. -/
theorem measurable_uncurry_postPredDensity (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (postPredDensity I Q R f)) := by
  have hm_swap : Measurable
      (Function.uncurry fun (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) (θ : Θ) ↦ f θ p.2) :=
    hf_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hint_m : Measurable (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
      ∫ θ, f θ p.2 ∂((samplePosterior I Q R).comap Prod.fst measurable_fst p)) :=
    (StronglyMeasurable.integral_kernel_prod_right
      (κ := (samplePosterior I Q R).comap Prod.fst measurable_fst)
      hm_swap.stronglyMeasurable).measurable
  simp only [Kernel.comap_apply] at hint_m
  exact hint_m

/-- Joint measurability of `(x', x₁, x₂) ↦ postPredCondDensity I μ₂ Q R f x' x₁ x₂`. -/
theorem measurable_postPredCondDensity (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f)) :
    Measurable (fun p : (I → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦
      postPredCondDensity I μ₂ Q R f p.1 p.2.1 p.2.2) :=
  measurable_condDensity (Θ := I → Ω₁ × Ω₂) μ₂
    (measurable_uncurry_postPredDensity I Q R hf_meas)

/-- Nonnegativity of `postPredDensity` when `0 ≤ f`. -/
theorem postPredDensity_nonneg (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (x' : I → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) :
    0 ≤ postPredDensity I Q R f x' x :=
  integral_nonneg fun θ ↦ hf_nonneg θ x

/-- Nonnegativity of `postPredCondDensity` when `0 ≤ f`. -/
theorem postPredCondDensity_nonneg (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) (x₂ : Ω₂) :
    0 ≤ postPredCondDensity I μ₂ Q R f x' x₁ x₂ :=
  condDensity_nonneg (Θ := I → Ω₁ × Ω₂) μ₂ (postPredDensity_nonneg I Q R hf_nonneg) x' x₁ x₂

/-- Exact $(\mu_1 \times \mu_2)$-density representation of `samplePosteriorPredictive I Q R x'` at
every sample $x'$. -/
theorem samplePosteriorPredictive_eq_withDensity (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (x' : I → Ω₁ × Ω₂) :
    samplePosteriorPredictive I Q R x' =
      (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (postPredDensity I Q R f x' x)) :=
  priorPredictive_eq_withDensity (samplePosterior I Q R x') R (μ₁.prod μ₂) hf_meas hf_nonneg hR

/-- Integrability of `postPredDensity I Q R f x'` with respect to `μ₁.prod μ₂` at every $x'$. -/
theorem integrable_postPredDensity (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (x' : I → Ω₁ × Ω₂) :
    Integrable (postPredDensity I Q R f x') (μ₁.prod μ₂) := by
  have hm : Measurable (postPredDensity I Q R f x') :=
    (measurable_uncurry_postPredDensity I Q R hf_meas).comp
      (measurable_const.prodMk measurable_id)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (postPredDensity_nonneg I Q R hf_nonneg x'))]
  have huniv := congr_arg (fun ν : Measure (Ω₁ × Ω₂) ↦ ν Set.univ)
    (samplePosteriorPredictive_eq_withDensity I Q R μ₁ μ₂ hf_meas hf_nonneg hR x')
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [← huniv]
  exact measure_lt_top _ Set.univ

/-- Regular conditional distribution of `Prod.snd` given `Prod.fst` under
`samplePosteriorPredictive I Q R x'` agrees with `μ₂.withDensity (ofReal ∘ postPredCondDensity ...)`
almost everywhere with respect to `(samplePosteriorPredictive I Q R x').map Prod.fst`. -/
theorem condDistrib_samplePosteriorPredictive_ae_eq (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (x' : I → Ω₁ × Ω₂) :
    condDistrib Prod.snd Prod.fst (samplePosteriorPredictive I Q R x') =ᵐ[
        (samplePosteriorPredictive I Q R x').map Prod.fst]
      fun x₁ ↦ μ₂.withDensity
        (fun x₂ ↦ ENNReal.ofReal (postPredCondDensity I μ₂ Q R f x' x₁ x₂)) := by
  have hP := samplePosteriorPredictive_eq_withDensity I Q R μ₁ μ₂ hf_meas hf_nonneg hR x'
  have hint := integrable_postPredDensity I Q R μ₁ μ₂ hf_meas hf_nonneg hR x'
  have hm : Measurable (postPredDensity I Q R f x') :=
    (measurable_uncurry_postPredDensity I Q R hf_meas).comp
      (measurable_const.prodMk measurable_id)
  have hfin : IsFiniteMeasure ((μ₁.prod μ₂).withDensity
      (fun x ↦ ENNReal.ofReal (postPredDensity I Q R f x' x))) := by
    rw [← hP]; infer_instance
  have hcd := condDistrib_snd_fst_withDensity_ae_eq μ₁ μ₂ hm
    (postPredDensity_nonneg I Q R hf_nonneg x') hint
  have h1 : condDistrib Prod.snd Prod.fst (samplePosteriorPredictive I Q R x') =
      condDistrib Prod.snd Prod.fst
        ((μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (postPredDensity I Q R f x' x))) := by
    congr 1
  rw [h1, hP]
  exact hcd

/-- Rescaling invariance of `postPredDensity` and `postPredCondDensity` under replacing `μ₂` by
`μ₂.withDensity (ofReal ∘ w)` and `f θ x` by `f θ x / w x.2`. -/
theorem postPredCondDensity_rescaled_eq (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) {w : Ω₂ → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x₂, 0 < w x₂)
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) (x₂ : Ω₂) :
    let μ'₂ := μ₂.withDensity (fun t ↦ ENNReal.ofReal (w t))
    let f' : Θ → Ω₁ × Ω₂ → ℝ := fun θ x ↦ f θ x / w x.2
    postPredDensity I Q R f' x' (x₁, x₂) = postPredDensity I Q R f x' (x₁, x₂) / w x₂ ∧
      postPredCondDensity I μ'₂ Q R f' x' x₁ x₂ =
        postPredCondDensity I μ₂ Q R f x' x₁ x₂ / w x₂ := by
  intro μ'₂ f'
  have hpd : ∀ t : Ω₂, postPredDensity I Q R f' x' (x₁, t) =
      postPredDensity I Q R f x' (x₁, t) / w t := fun t ↦ by
    rw [postPredDensity_def, postPredDensity_def]
    dsimp only [f']
    simp_rw [div_eq_mul_inv]
    exact integral_mul_const _ _
  refine ⟨hpd x₂, ?_⟩
  have hresc := condDensity_rescaled_ae_eq (Θ := I → Ω₁ × Ω₂) μ₂ hw_meas hw_pos
    (postPredDensity I Q R f) x' x₁ x₂
  have hfun : (fun (z' : I → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) ↦ postPredDensity I Q R f z' x / w x.2) x' =
      postPredDensity I Q R f' x' := by
    ext ⟨a₁, a₂⟩
    dsimp only [f']
    rw [postPredDensity_def, postPredDensity_def]
    simp_rw [div_eq_mul_inv]
    exact (integral_mul_const _ _).symm
  rw [postPredCondDensity_def, postPredCondDensity_def, condDensity_def, condDensity_def,
    hpd x₂, ← hfun, margDensityFst_def, margDensityFst_def]
  have hmarg_eq :
      (∫ t, (fun (z' : I → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) ↦
        postPredDensity I Q R f z' x / w x.2) x' (x₁, t) ∂μ'₂) =
      ∫ t, postPredDensity I Q R f x' (x₁, t) ∂μ₂ := hresc.1
  rw [hmarg_eq, div_div, mul_comm (w x₂), ← div_div]

end PostPredConditionalDensity

/-! ### 3. Auxiliary Space $\mu_2 \times \Pi_I$ and Proof of Lemma 1 -/

section AuxiliarySpaceAndLemma1

variable {Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]

/-- Auxiliary product probability measure $\mu_2 \times \Pi_I$ on
$\Omega_2 \times (I \to \Omega_1 \times \Omega_2) \times (\Omega_1 \times \Omega_2) \times \Theta$.
-/
noncomputable def auxJointMeasure (I : Type*) (μ₂ : Measure Ω₂) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    Measure (Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
  μ₂.prod (extendedJointMeasure I Q R)

/-- Unfolding equation for `auxJointMeasure`. -/
@[grind =] theorem auxJointMeasure_def (I : Type*) (μ₂ : Measure Ω₂) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    auxJointMeasure I μ₂ Q R = μ₂.prod (extendedJointMeasure I Q R) := rfl

instance (I : Type*) (μ₂ : Measure Ω₂) [IsFiniteMeasure μ₂] (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsFiniteMeasure (auxJointMeasure I μ₂ Q R) := by unfold auxJointMeasure; infer_instance

instance (I : Type*) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsProbabilityMeasure Q] [IsMarkovKernel R] :
    IsProbabilityMeasure (auxJointMeasure I μ₂ Q R) := by unfold auxJointMeasure; infer_instance

/-- Dummy second-coordinate projection $K(t, x', x, \theta) = t$. -/
def auxProjTestSnd {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₂ := q.1

/-- Sample-sequence projection $I'(t, x', x, \theta) = x'$. -/
def auxProjSample {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : I → Ω₁ × Ω₂ := q.2.1

/-- $i$-th sample coordinate projection $I'_i(t, x', x, \theta) = x'_i$. -/
def auxProjSampleCoord {I Ω₁ Ω₂ Θ : Type*} (i : I)
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := q.2.1 i

/-- Length-$n$ sample prefix projection $I'_{(n)}(t, x', x, \theta) = (x'_0, \dots, x'_{n-1})$. -/
def auxProjSamplePrefix {Ω₁ Ω₂ Θ : Type*} (n : ℕ)
    (q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Fin n → Ω₁ × Ω₂ := fun i ↦ q.2.1 i

/-- Fresh-observation projection $I(t, x', x, \theta) = x$. -/
def auxProjTest {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := q.2.2.1

/-- First fresh-observation projection $I_1(t, x', x, \theta) = x_1$. -/
def auxProjTestFst {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ := q.2.2.1.1

/-- Second fresh-observation projection $I_2(t, x', x, \theta) = x_2$. -/
def auxProjTestSndObs {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₂ := q.2.2.1.2

/-- Parameter projection $J(t, x', x, \theta) = \theta$. -/
def auxProjParam {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Θ := q.2.2.2

@[simp, grind =] theorem auxProjTestSnd_apply {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : auxProjTestSnd q = q.1 := rfl
@[simp, grind =] theorem auxProjSample_apply {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : auxProjSample q = q.2.1 := rfl
@[simp, grind =] theorem auxProjSampleCoord_apply {I Ω₁ Ω₂ Θ : Type*} (i : I)
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : auxProjSampleCoord i q = q.2.1 i := rfl
@[simp, grind =] theorem auxProjSamplePrefix_apply {Ω₁ Ω₂ Θ : Type*} (n : ℕ)
    (q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) (i : Fin n) :
    auxProjSamplePrefix n q i = q.2.1 i := rfl
@[simp, grind =] theorem auxProjTest_apply {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : auxProjTest q = q.2.2.1 := rfl
@[simp, grind =] theorem auxProjTestFst_apply {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : auxProjTestFst q = q.2.2.1.1 := rfl
@[simp, grind =] theorem auxProjTestSndObs_apply {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : auxProjTestSndObs q = q.2.2.1.2 := rfl
@[simp, grind =] theorem auxProjParam_apply {I Ω₁ Ω₂ Θ : Type*}
    (q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : auxProjParam q = q.2.2.2 := rfl

section AuxMeasurability

variable {I : Type*}

@[fun_prop] theorem measurable_auxProjTestSnd :
    Measurable (auxProjTestSnd : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₂) := measurable_fst
@[fun_prop] theorem measurable_auxProjSample :
    Measurable (auxProjSample : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → I → Ω₁ × Ω₂) :=
  measurable_fst.comp measurable_snd
@[fun_prop] theorem measurable_auxProjSampleCoord (i : I) :
    Measurable (auxProjSampleCoord i : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
@[fun_prop] theorem measurable_auxProjSamplePrefix (n : ℕ) :
    Measurable (auxProjSamplePrefix n : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Fin n → Ω₁ × Ω₂) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply (i : ℕ)).comp (measurable_fst.comp measurable_snd)
@[fun_prop] theorem measurable_auxProjTest :
    Measurable (auxProjTest : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)
@[fun_prop] theorem measurable_auxProjTestFst :
    Measurable (auxProjTestFst : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁) :=
  measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
@[fun_prop] theorem measurable_auxProjTestSndObs :
    Measurable (auxProjTestSndObs : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₂) :=
  measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
@[fun_prop] theorem measurable_auxProjParam :
    Measurable (auxProjParam : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

end AuxMeasurability

/-- Pushing `auxJointMeasure ℕ μ₂ Q R` forward along the length-$n$ prefix map
`(t, x', x, θ) ↦ (t, x'_{(n)}, x, θ)` recovers `auxJointMeasure (Fin n) μ₂ Q R`. -/
theorem map_prefix_auxJointMeasure (n : ℕ) (μ₂ : Measure Ω₂) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (auxJointMeasure ℕ μ₂ Q R).map
        (fun q ↦ (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTest q, auxProjParam q)) =
      auxJointMeasure (Fin n) μ₂ Q R := by
  have hcomp :
      (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTest q, auxProjParam q)) =
      Prod.map id
        (fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (projSamplePrefix n p, projTest p, projParam p)) :=
    rfl
  rw [auxJointMeasure_def, auxJointMeasure_def, hcomp,
    ← Measure.map_prod_map μ₂ (extendedJointMeasure ℕ Q R) measurable_id (by fun_prop),
    Measure.map_id, map_prefix_test_param_extendedJointMeasure n Q R]

/-- Measure-preserving property of the length-$n$ prefix projection from
`auxJointMeasure ℕ μ₂ Q R` to `auxJointMeasure (Fin n) μ₂ Q R`. -/
theorem measurePreserving_prefix_auxJointMeasure (n : ℕ) (μ₂ : Measure Ω₂)
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    MeasurePreserving
      (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTest q, auxProjParam q))
      (auxJointMeasure ℕ μ₂ Q R) (auxJointMeasure (Fin n) μ₂ Q R) :=
  ⟨by fun_prop, map_prefix_auxJointMeasure n μ₂ Q R⟩

/-- Integrability of $Y(t, x', x, \theta) = f_\theta^{X_2 \mid X_1 = x_1}(t)$ with respect to
`auxJointMeasure I μ₂ Q R` whenever $\mu_2$ and $Q$ are probability measures. -/
theorem integrable_condDensity_auxJointMeasure (I : Type*)
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    Integrable (fun q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
      condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q))
      (auxJointMeasure I μ₂ Q R) := by
  let Y : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  have hY_meas : Measurable Y :=
    (measurable_condDensity μ₂ hf_meas).comp
      (measurable_auxProjParam.prodMk (measurable_auxProjTestFst.prodMk measurable_auxProjTestSnd))
  have hY_nn : ∀ q, 0 ≤ Y q :=
    fun q ↦ condDensity_nonneg μ₂ hf_nonneg (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  have hmeas_p : Measurable (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
      ∫⁻ t, ENNReal.ofReal (Y (t, p)) ∂μ₂) :=
    (ENNReal.measurable_ofReal.comp hY_meas).lintegral_prod_left'
  refine ⟨hY_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hY_nn), auxJointMeasure_def,
    lintegral_prod (fun q ↦ ENNReal.ofReal (Y q))
      (ENNReal.measurable_ofReal.comp hY_meas).aemeasurable,
    lintegral_lintegral_swap
      (f := fun t (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) ↦ ENNReal.ofReal (Y (t, p)))
      (ENNReal.measurable_ofReal.comp hY_meas).aemeasurable,
    lintegral_extendedJointMeasure I Q R hmeas_p]
  have hinner : ∀ θ : Θ,
      ∫⁻ x', ∫⁻ x, ∫⁻ t, ENNReal.ofReal (condDensity μ₂ f θ x.1 t) ∂μ₂
        ∂(R θ) ∂(iidSampleKernel I R θ) ≤ 1 := by
    intro θ
    have hfθ_meas : Measurable (f θ) := hf_meas.comp (measurable_const.prodMk measurable_id)
    have hfθ_int : Integrable (f θ) (μ₁.prod μ₂) := by
      refine ⟨hfθ_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf_nonneg θ))]
      have huniv := congr_arg (fun ν : Measure (Ω₁ × Ω₂) ↦ ν Set.univ) (hR θ)
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
      rw [← huniv]
      exact measure_lt_top (R θ) Set.univ
    have hae_x₁ := ae_map_fst_withDensity_pos μ₁ μ₂ hfθ_meas (hf_nonneg θ) hfθ_int
    rw [← hR θ] at hae_x₁
    have hae_x : ∀ᵐ x ∂(R θ),
        ∫⁻ t, ENNReal.ofReal (condDensity μ₂ f θ x.1 t) ∂μ₂ = 1 := by
      refine ae_of_ae_map (p := fun x₁ ↦
          ∫⁻ t, ENNReal.ofReal (condDensity μ₂ f θ x₁ t) ∂μ₂ = 1)
        measurable_fst.aemeasurable ?_
      filter_upwards [hae_x₁] with x₁ ⟨_, _, hint, hone⟩
      simp_rw [condDensity_def]
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all μ₂ fun t ↦ div_nonneg (hf_nonneg θ (x₁, t))
          (margDensityFst_nonneg μ₂ (hf_nonneg θ) x₁)),
        hone, ENNReal.ofReal_one]
    have hRx : ∫⁻ x, ∫⁻ t, ENNReal.ofReal (condDensity μ₂ f θ x.1 t) ∂μ₂ ∂(R θ) = 1 := by
      rw [lintegral_congr_ae hae_x, lintegral_one, measure_univ]
    simp only [hRx, lintegral_one, measure_univ, le_rfl]
  calc
    ∫⁻ θ, ∫⁻ x', ∫⁻ x, ∫⁻ t, ENNReal.ofReal (condDensity μ₂ f θ x.1 t) ∂μ₂
        ∂(R θ) ∂(iidSampleKernel I R θ) ∂Q
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q := lintegral_mono hinner
    _ = 1 := by simp
    _ < ⊤ := ENNReal.one_lt_top

/-- Measurability of `(θ, x₁) ↦ ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f θ x₁ t) ∂μ₂`. -/
theorem measurable_setLIntegral_condDensity (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (A₂ : Set Ω₂) :
    Measurable (fun p : Θ × Ω₁ ↦ ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f p.1 p.2 t) ∂μ₂) := by
  have hm : Measurable (fun q : (Θ × Ω₁) × Ω₂ ↦
      ENNReal.ofReal (condDensity μ₂ f q.1.1 q.1.2 q.2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_condDensity μ₂ hf_meas).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact hm.lintegral_prod_right'

/-- **Disintegration and rectangle identity (equations (6)–(9) in Section 4 of
`arXiv:2206.12379v1`)**: for any index type `I` (`Fin n` or `ℕ`) and any measurable sets
`A₂ ⊆ Ω₂`, `A' ⊆ I → Ω₁ × Ω₂`, and `A₁ ⊆ Ω₁`, the integral of
`condDensity μ₂ f θ x₁ t` over `A₂ × A' × (A₁ × Ω₂) × Θ` under `auxJointMeasure I μ₂ Q R`
equals the integral of `postPredCondDensity I μ₂ Q R f x' x₁ t` over the same rectangle. -/
theorem setIntegral_condDensity_eq_postPredCondDensity (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    {A₂ : Set Ω₂} {A' : Set (I → Ω₁ × Ω₂)} {A₁ : Set Ω₁}
    (hA₂ : MeasurableSet A₂) (hA' : MeasurableSet A') (hA₁ : MeasurableSet A₁) :
    let S : Set (Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
      A₂ ×ˢ A' ×ˢ (A₁ ×ˢ Set.univ) ×ˢ Set.univ
    ∫ q in S, condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
        ∂(auxJointMeasure I μ₂ Q R) =
      ∫ q in S, postPredCondDensity I μ₂ Q R f (auxProjSample q) (auxProjTestFst q)
        (auxProjTestSnd q) ∂(auxJointMeasure I μ₂ Q R) := by
  intro S
  let S' : Set ((I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
    A' ×ˢ (A₁ ×ˢ Set.univ) ×ˢ Set.univ
  have hS'_meas : MeasurableSet S' :=
    hA'.prod ((hA₁.prod MeasurableSet.univ).prod MeasurableSet.univ)
  let Y₁ : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  let Y₂ : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ postPredCondDensity I μ₂ Q R f (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)
  have hY₁_meas : Measurable Y₁ :=
    (measurable_condDensity μ₂ hf_meas).comp
      (measurable_auxProjParam.prodMk (measurable_auxProjTestFst.prodMk measurable_auxProjTestSnd))
  have hY₂_meas : Measurable Y₂ :=
    (measurable_postPredCondDensity I μ₂ Q R hf_meas).comp
      (measurable_auxProjSample.prodMk (measurable_auxProjTestFst.prodMk measurable_auxProjTestSnd))
  have hS_meas : MeasurableSet S := hA₂.prod hS'_meas
  have hLHS_lint :
      ∫⁻ q in S, ENNReal.ofReal (Y₁ q) ∂(auxJointMeasure I μ₂ Q R) =
        ∫⁻ θ, iidSampleKernel I R θ A' * R θ (A₁ ×ˢ A₂) ∂Q := by
    rw [auxJointMeasure_def, ← lintegral_indicator hS_meas,
      lintegral_prod (fun q ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₁ r)) q)
        ((ENNReal.measurable_ofReal.comp hY₁_meas).indicator hS_meas).aemeasurable,
      lintegral_lintegral_swap
        (f := fun t (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) ↦
          S.indicator (fun r ↦ ENNReal.ofReal (Y₁ r)) (t, p))
        ((ENNReal.measurable_ofReal.comp hY₁_meas).indicator hS_meas).aemeasurable]
    have hsplit :
        (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          ∫⁻ t, S.indicator (fun r ↦ ENNReal.ofReal (Y₁ r)) (t, p) ∂μ₂) =
        S'.indicator (fun p ↦
          ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f p.2.2 p.2.1.1 t) ∂μ₂) := by
      ext p
      by_cases hp : p ∈ S'
      · rw [Set.indicator_of_mem hp]
        have ht_ind :
            (fun t : Ω₂ ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₁ r)) (t, p)) =
            A₂.indicator (fun t ↦ ENNReal.ofReal (condDensity μ₂ f p.2.2 p.2.1.1 t)) := by
          ext t
          by_cases ht : t ∈ A₂ <;> simp [S, S', Y₁, hp, ht]
        rw [ht_ind, lintegral_indicator hA₂]
      · rw [Set.indicator_of_notMem hp]
        have ht0 : (fun t : Ω₂ ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₁ r)) (t, p)) = 0 := by
          ext t; simp [S, S', hp]
        rw [ht0]
        exact lintegral_zero
    have hmeas_in1 : Measurable (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f p.2.2 p.2.1.1 t) ∂μ₂) :=
      (measurable_setLIntegral_condDensity μ₂ hf_meas A₂).comp
        ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    rw [hsplit, lintegral_extendedJointMeasure I Q R (hmeas_in1.indicator hS'_meas)]
    refine lintegral_congr fun θ ↦ ?_
    have hfθ_meas : Measurable (f θ) := hf_meas.comp (measurable_const.prodMk measurable_id)
    have hfθ_int : Integrable (f θ) (μ₁.prod μ₂) := by
      refine ⟨hfθ_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf_nonneg θ))]
      have huniv := congr_arg (fun ν : Measure (Ω₁ × Ω₂) ↦ ν Set.univ) (hR θ)
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
      rw [← huniv]
      exact measure_lt_top (R θ) Set.univ
    have hRθ_fst : (R θ).map Prod.fst =
        μ₁.withDensity (fun x₁ ↦ ENNReal.ofReal (margDensityFst μ₂ (f θ) x₁)) := by
      rw [hR θ]; exact map_fst_withDensity_eq μ₁ μ₂ hfθ_meas (hf_nonneg θ) hfθ_int
    have hRθ_rect : R θ (A₁ ×ˢ A₂) =
        ∫⁻ x₁ in A₁, ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f θ x₁ t) ∂μ₂
          ∂((R θ).map Prod.fst) := by
      rw [hR θ, withDensity_apply _ (hA₁.prod hA₂),
        setLIntegral_prod (fun x ↦ ENNReal.ofReal (f θ x))
          (ENNReal.measurable_ofReal.comp hfθ_meas).aemeasurable.restrict,
        ← hR θ, hRθ_fst, restrict_withDensity hA₁,
        lintegral_withDensity_eq_lintegral_mul
          (f := fun x₁ ↦ ENNReal.ofReal (margDensityFst μ₂ (f θ) x₁))
          (g := fun x₁ ↦ ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f θ x₁ t) ∂μ₂)
          (μ₁.restrict A₁)
          (measurable_margDensityFst μ₂ hfθ_meas).ennreal_ofReal
          ((measurable_setLIntegral_condDensity μ₂ hf_meas A₂).comp
            (measurable_const.prodMk measurable_id))]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_integrable_snd_of_integrable_prod μ₁ μ₂ hfθ_meas (hf_nonneg θ) hfθ_int]
        with x₁ ⟨hint, _⟩
      dsimp only [Pi.mul_apply]
      by_cases hm : 0 < margDensityFst μ₂ (f θ) x₁
      · rw [← lintegral_const_mul
          (f := fun t ↦ ENNReal.ofReal (condDensity μ₂ f θ x₁ t)) _
          (ENNReal.measurable_ofReal.comp
            ((measurable_condDensity μ₂ hf_meas).comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id))))]
        refine setLIntegral_congr_fun hA₂ fun t _ ↦ ?_
        rw [condDensity_def, ← ENNReal.ofReal_mul hm.le, mul_div_cancel₀ _ hm.ne']
      · have hm_eq : margDensityFst μ₂ (f θ) x₁ = 0 :=
          le_antisymm (not_lt.mp hm) (margDensityFst_nonneg μ₂ (hf_nonneg θ) x₁)
        have hae0 : (fun t ↦ f θ (x₁, t)) =ᵐ[μ₂] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ₂ fun t ↦ hf_nonneg θ (x₁, t)) hint).mp
            hm_eq
        have hmeas_t : Measurable (fun t ↦ ENNReal.ofReal (f θ (x₁, t))) :=
          ENNReal.measurable_ofReal.comp (hfθ_meas.comp (measurable_const.prodMk measurable_id))
        have hrhs0 : ∫⁻ t in A₂, ENNReal.ofReal (f θ (x₁, t)) ∂μ₂ = 0 := by
          refine (setLIntegral_eq_zero_iff hA₂ hmeas_t).mpr ?_
          exact hae0.mono fun t ht _ ↦ by
            simp only [Pi.zero_apply] at ht
            simp only [ht, ENNReal.ofReal_zero]
        simp [hm_eq, condDensity_def, hrhs0]
    have hx_eval : ∀ x' : I → Ω₁ × Ω₂,
        ∫⁻ x, S'.indicator
          (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f p.2.2 p.2.1.1 t) ∂μ₂)
          (x', x, θ) ∂(R θ) =
        A'.indicator (fun _ ↦ R θ (A₁ ×ˢ A₂)) x' := by
      intro x'
      by_cases hx' : x' ∈ A'
      · rw [Set.indicator_of_mem hx']
        have hind_x :
            (fun x : Ω₁ × Ω₂ ↦
              S'.indicator
                (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
                  ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f p.2.2 p.2.1.1 t) ∂μ₂)
                (x', x, θ)) =
            ((Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' A₁).indicator
              (fun x ↦ ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f θ x.1 t) ∂μ₂) := by
          ext x
          by_cases hx1 : x.1 ∈ A₁ <;> simp [S', hx', hx1]
        have hg_m : Measurable (fun x₁ : Ω₁ ↦
            ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f θ x₁ t) ∂μ₂) :=
          (measurable_setLIntegral_condDensity μ₂ hf_meas A₂).comp
            (measurable_const.prodMk measurable_id)
        rw [hind_x, lintegral_indicator (measurable_fst hA₁),
          ← setLIntegral_map hA₁ hg_m measurable_fst, ← hRθ_rect]
      · rw [Set.indicator_of_notMem hx']
        have hind0 :
            (fun x : Ω₁ × Ω₂ ↦
              S'.indicator
                (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
                  ∫⁻ t in A₂, ENNReal.ofReal (condDensity μ₂ f p.2.2 p.2.1.1 t) ∂μ₂)
                (x', x, θ)) = 0 := by
          ext x; simp [S', hx']
        rw [hind0]
        exact lintegral_zero
    simp_rw [hx_eval]
    rw [lintegral_indicator hA', MeasureTheory.setLIntegral_const, mul_comm]
  have hRHS_lint :
      ∫⁻ q in S, ENNReal.ofReal (Y₂ q) ∂(auxJointMeasure I μ₂ Q R) =
        ∫⁻ x' in A', samplePosteriorPredictive I Q R x' (A₁ ×ˢ A₂)
          ∂(samplePriorPredictive I Q R) := by
    rw [auxJointMeasure_def, ← lintegral_indicator hS_meas,
      lintegral_prod (fun q ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₂ r)) q)
        ((ENNReal.measurable_ofReal.comp hY₂_meas).indicator hS_meas).aemeasurable,
      lintegral_lintegral_swap
        (f := fun t (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) ↦
          S.indicator (fun r ↦ ENNReal.ofReal (Y₂ r)) (t, p))
        ((ENNReal.measurable_ofReal.comp hY₂_meas).indicator hS_meas).aemeasurable]
    have hsplit2 :
        (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          ∫⁻ t, S.indicator (fun r ↦ ENNReal.ofReal (Y₂ r)) (t, p) ∂μ₂) =
        ((A' ×ˢ (A₁ ×ˢ Set.univ)).indicator
          (fun z : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
            ∫⁻ t in A₂, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f z.1 z.2.1 t) ∂μ₂)) ∘
          (fun p ↦ (projSample p, projTest p)) := by
      ext p
      dsimp only [Function.comp_apply, projSample_apply, projTest_apply]
      by_cases hx' : p.1 ∈ A' <;> by_cases hx1 : p.2.1.1 ∈ A₁
      · rw [Set.indicator_of_mem (Set.mk_mem_prod hx' (Set.mk_mem_prod hx1 (Set.mem_univ _)))]
        have ht_ind :
            (fun t : Ω₂ ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₂ r)) (t, p)) =
            A₂.indicator
              (fun t ↦ ENNReal.ofReal (postPredCondDensity I μ₂ Q R f p.1 p.2.1.1 t)) := by
          ext t; by_cases ht : t ∈ A₂ <;> simp [S, Y₂, hx', hx1, ht]
        rw [ht_ind, lintegral_indicator hA₂]
      · rw [Set.indicator_of_notMem (by simp [hx1])]
        have ht0 : (fun t : Ω₂ ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₂ r)) (t, p)) = 0 := by
          ext t; simp [S, hx1]
        rw [ht0]; exact lintegral_zero
      · rw [Set.indicator_of_notMem (by simp [hx'])]
        have ht0 : (fun t : Ω₂ ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₂ r)) (t, p)) = 0 := by
          ext t; simp [S, hx']
        rw [ht0]; exact lintegral_zero
      · rw [Set.indicator_of_notMem (by simp [hx'])]
        have ht0 : (fun t : Ω₂ ↦ S.indicator (fun r ↦ ENNReal.ofReal (Y₂ r)) (t, p)) = 0 := by
          ext t; simp [S, hx']
        rw [ht0]; exact lintegral_zero
    have hmeas_z : Measurable
        ((A' ×ˢ (A₁ ×ˢ Set.univ)).indicator
          (fun z : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
            ∫⁻ t in A₂, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f z.1 z.2.1 t) ∂μ₂)) :=
      ((measurable_setLIntegral_condDensity μ₂
        (measurable_uncurry_postPredDensity I Q R hf_meas) A₂).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).indicator
        (hA'.prod (hA₁.prod MeasurableSet.univ))
    have hmeas_z0 : Measurable
        (fun z : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
          ∫⁻ t in A₂, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f z.1 z.2.1 t) ∂μ₂) :=
      (measurable_setLIntegral_condDensity μ₂
        (measurable_uncurry_postPredDensity I Q R hf_meas) A₂).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    rw [hsplit2, Function.comp_def,
      ← lintegral_map hmeas_z (measurable_projSample.prodMk measurable_projTest),
      map_projSample_projTest_extendedJointMeasure,
      lintegral_indicator (hA'.prod (hA₁.prod MeasurableSet.univ)),
      Measure.setLIntegral_compProd
        (f := fun z : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
          ∫⁻ t in A₂, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f z.1 z.2.1 t) ∂μ₂)
        hmeas_z0 hA' (hA₁.prod MeasurableSet.univ)]
    refine setLIntegral_congr_fun hA' fun x' _ ↦ ?_
    have hPP_eq := samplePosteriorPredictive_eq_withDensity I Q R μ₁ μ₂ hf_meas hf_nonneg hR x'
    have hPP_int := integrable_postPredDensity I Q R μ₁ μ₂ hf_meas hf_nonneg hR x'
    have hPP_meas : Measurable (postPredDensity I Q R f x') :=
      (measurable_uncurry_postPredDensity I Q R hf_meas).comp
        (measurable_const.prodMk measurable_id)
    have hPP_fst : (samplePosteriorPredictive I Q R x').map Prod.fst =
        μ₁.withDensity
          (fun x₁ ↦ ENNReal.ofReal (margDensityFst μ₂ (postPredDensity I Q R f x') x₁)) := by
      rw [hPP_eq]
      exact map_fst_withDensity_eq μ₁ μ₂ hPP_meas
        (postPredDensity_nonneg I Q R hf_nonneg x') hPP_int
    have hPP_rect : samplePosteriorPredictive I Q R x' (A₁ ×ˢ A₂) =
        ∫⁻ x₁ in A₁, ∫⁻ t in A₂, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f x' x₁ t) ∂μ₂
          ∂((samplePosteriorPredictive I Q R x').map Prod.fst) := by
      rw [hPP_eq, withDensity_apply _ (hA₁.prod hA₂),
        setLIntegral_prod (fun x ↦ ENNReal.ofReal (postPredDensity I Q R f x' x))
          (ENNReal.measurable_ofReal.comp hPP_meas).aemeasurable.restrict,
        ← hPP_eq, hPP_fst, restrict_withDensity hA₁,
        lintegral_withDensity_eq_lintegral_mul
          (f := fun x₁ ↦ ENNReal.ofReal (margDensityFst μ₂ (postPredDensity I Q R f x') x₁))
          (g := fun x₁ ↦ ∫⁻ t in A₂, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f x' x₁ t) ∂μ₂)
          (μ₁.restrict A₁)
          (measurable_margDensityFst μ₂ hPP_meas).ennreal_ofReal
          ((measurable_setLIntegral_condDensity μ₂
            (measurable_uncurry_postPredDensity I Q R hf_meas) A₂).comp
            (measurable_const.prodMk measurable_id))]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_integrable_snd_of_integrable_prod μ₁ μ₂ hPP_meas
        (postPredDensity_nonneg I Q R hf_nonneg x') hPP_int] with x₁ ⟨hint, _⟩
      dsimp only [Pi.mul_apply]
      by_cases hm : 0 < margDensityFst μ₂ (postPredDensity I Q R f x') x₁
      · rw [← lintegral_const_mul
          (f := fun t ↦ ENNReal.ofReal (postPredCondDensity I μ₂ Q R f x' x₁ t)) _
          (ENNReal.measurable_ofReal.comp
            ((measurable_postPredCondDensity I μ₂ Q R hf_meas).comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id))))]
        refine setLIntegral_congr_fun hA₂ fun t _ ↦ ?_
        rw [postPredCondDensity_def, condDensity_def, ← ENNReal.ofReal_mul hm.le,
          mul_div_cancel₀ _ hm.ne']
      · have hm_eq : margDensityFst μ₂ (postPredDensity I Q R f x') x₁ = 0 :=
          le_antisymm (not_lt.mp hm)
            (margDensityFst_nonneg μ₂ (postPredDensity_nonneg I Q R hf_nonneg x') x₁)
        have hae0 : (fun t ↦ postPredDensity I Q R f x' (x₁, t)) =ᵐ[μ₂] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all μ₂ fun t ↦ postPredDensity_nonneg I Q R hf_nonneg x' (x₁, t)) hint).mp hm_eq
        have hmeas_t : Measurable (fun t ↦ ENNReal.ofReal (postPredDensity I Q R f x' (x₁, t))) :=
          ENNReal.measurable_ofReal.comp (hPP_meas.comp (measurable_const.prodMk measurable_id))
        have hrhs0 : ∫⁻ t in A₂, ENNReal.ofReal (postPredDensity I Q R f x' (x₁, t)) ∂μ₂ = 0 := by
          refine (setLIntegral_eq_zero_iff hA₂ hmeas_t).mpr ?_
          exact hae0.mono fun t ht _ ↦ by
            simp only [Pi.zero_apply] at ht
            simp only [ht, ENNReal.ofReal_zero]
        simp [hm_eq, postPredCondDensity_def, condDensity_def, hrhs0]
    have hg_meas : Measurable
        (fun x₁ : Ω₁ ↦ ∫⁻ t in A₂, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f x' x₁ t) ∂μ₂) :=
      (measurable_setLIntegral_condDensity μ₂
        (measurable_uncurry_postPredDensity I Q R hf_meas) A₂).comp
        (measurable_const.prodMk measurable_id)
    have hpre1 : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' A₁ = A₁ ×ˢ Set.univ := by ext x; simp
    dsimp only
    rw [← hpre1, hPP_rect, ← setLIntegral_map hA₁ hg_meas measurable_fst]
  have h7_eq_9 :
      ∫⁻ θ, iidSampleKernel I R θ A' * R θ (A₁ ×ˢ A₂) ∂Q =
        ∫⁻ x' in A', samplePosteriorPredictive I Q R x' (A₁ ×ˢ A₂)
          ∂(samplePriorPredictive I Q R) := by
    calc
      ∫⁻ θ, iidSampleKernel I R θ A' * R θ (A₁ ×ˢ A₂) ∂Q
        = ∫⁻ θ, ∫⁻ x', (A' ×ˢ (Set.univ : Set Θ)).indicator (fun p ↦ R p.2 (A₁ ×ˢ A₂)) (x', θ)
            ∂(iidSampleKernel I R θ) ∂Q := by
          refine lintegral_congr fun θ ↦ ?_
          have hind : (fun x' : I → Ω₁ × Ω₂ ↦
                (A' ×ˢ (Set.univ : Set Θ)).indicator (fun p ↦ R p.2 (A₁ ×ˢ A₂)) (x', θ)) =
              A'.indicator (fun _ ↦ R θ (A₁ ×ˢ A₂)) := by
            ext x'; by_cases hx' : x' ∈ A' <;> simp [hx']
          rw [hind, lintegral_indicator hA', MeasureTheory.setLIntegral_const, mul_comm]
      _ = ∫⁻ p, (A' ×ˢ (Set.univ : Set Θ)).indicator (fun q ↦ R q.2 (A₁ ×ˢ A₂)) p
            ∂(jointSampleMeasure I Q R) :=
          (lintegral_jointSampleParam Q (iidSampleKernel I R)
            (((R.measurable_coe (hA₁.prod hA₂)).comp measurable_snd).indicator
              (hA'.prod MeasurableSet.univ))).symm
      _ = ∫⁻ p in A' ×ˢ (Set.univ : Set Θ), R p.2 (A₁ ×ˢ A₂)
            ∂(samplePriorPredictive I Q R ⊗ₘ samplePosterior I Q R) := by
          rw [← jointSampleMeasure_eq_compProd_samplePosterior,
            lintegral_indicator (hA'.prod MeasurableSet.univ)]
      _ = ∫⁻ x' in A', samplePosteriorPredictive I Q R x' (A₁ ×ˢ A₂)
            ∂(samplePriorPredictive I Q R) := by
          rw [Measure.setLIntegral_compProd (f := fun p : (I → Ω₁ × Ω₂) × Θ ↦ R p.2 (A₁ ×ˢ A₂))
            ((R.measurable_coe (hA₁.prod hA₂)).comp measurable_snd) hA' MeasurableSet.univ]
          refine setLIntegral_congr_fun hA' fun x' _ ↦ ?_
          rw [Measure.restrict_univ, samplePosteriorPredictive_apply' I Q R x' (hA₁.prod hA₂)]
  have hY₁_int : IntegrableOn Y₁ S (auxJointMeasure I μ₂ Q R) :=
    (integrable_condDensity_auxJointMeasure I μ₁ μ₂ Q R hf_meas hf_nonneg hR).integrableOn
  have hY₂_int : IntegrableOn Y₂ S (auxJointMeasure I μ₂ Q R) := by
    refine ⟨hY₂_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun q ↦ postPredCondDensity_nonneg I μ₂ Q R hf_nonneg _ _ _)]
    change ∫⁻ q in S, ENNReal.ofReal (Y₂ q) ∂(auxJointMeasure I μ₂ Q R) < ⊤
    rw [hRHS_lint, ← h7_eq_9, ← hLHS_lint]
    exact (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun q ↦ condDensity_nonneg μ₂ hf_nonneg _ _ _)).mp hY₁_int.2
  have hofReal_eq :
      ENNReal.ofReal (∫ q in S, Y₁ q ∂(auxJointMeasure I μ₂ Q R)) =
        ENNReal.ofReal (∫ q in S, Y₂ q ∂(auxJointMeasure I μ₂ Q R)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hY₁_int
        (ae_of_all _ fun q ↦ condDensity_nonneg μ₂ hf_nonneg _ _ _),
      ofReal_integral_eq_lintegral_ofReal hY₂_int
        (ae_of_all _ fun q ↦ postPredCondDensity_nonneg I μ₂ Q R hf_nonneg _ _ _),
      hLHS_lint, h7_eq_9, hRHS_lint]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hS_meas fun q _ ↦ condDensity_nonneg μ₂ hf_nonneg _ _ _)
    (setIntegral_nonneg hS_meas fun q _ ↦ postPredCondDensity_nonneg I μ₂ Q R hf_nonneg _ _ _)).mp
    hofReal_eq

/-- General $I$-indexed conditional expectation identity: under `auxJointMeasure I μ₂ Q R`,
the conditional expectation of $Y(t, x', x, \theta) = f_\theta^{X_2 \mid X_1 = x_1}(t)$ given
$(K, I', I_1)$ equals $(f^*_{I, x'})^{X_2 \mid X_1 = x_1}(t)$ almost everywhere. -/
theorem condExp_condDensity_auxJointMeasure_ae_eq (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    (auxJointMeasure I μ₂ Q R)[
      fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q) |
      MeasurableSpace.comap
        (fun q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (I → Ω₁ × Ω₂) × Ω₁))]
      =ᵐ[auxJointMeasure I μ₂ Q R]
    fun q ↦ postPredCondDensity I μ₂ Q R f (auxProjSample q) (auxProjTestFst q)
      (auxProjTestSnd q) := by
  let μ₀ := auxJointMeasure I μ₂ Q R
  let m₀ : MeasurableSpace (Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
    MeasurableSpace.comap
      (fun q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
      (inferInstance : MeasurableSpace (Ω₂ × (I → Ω₁ × Ω₂) × Ω₁))
  let Y₁ : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  let Y₂ : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ postPredCondDensity I μ₂ Q R f (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)
  have hm₀_le : m₀ ≤ Prod.instMeasurableSpace :=
    (measurable_auxProjTestSnd.prodMk
      (measurable_auxProjSample.prodMk measurable_auxProjTestFst)).comap_le
  have hY₁_int : Integrable Y₁ μ₀ :=
    integrable_condDensity_auxJointMeasure I μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hY₂_meas_m₀ : Measurable[m₀] Y₂ := by
    have hcomp : Y₂ =
        (fun p : Ω₂ × (I → Ω₁ × Ω₂) × Ω₁ ↦ postPredCondDensity I μ₂ Q R f p.2.1 p.2.2 p.1) ∘
          (fun q ↦ (auxProjTestSnd q, auxProjSample q, auxProjTestFst q)) := rfl
    rw [hcomp]
    exact ((measurable_postPredCondDensity I μ₂ Q R hf_meas).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))).comp
      (Measurable.of_comap_le le_rfl)
  have hY₂_int : Integrable Y₂ μ₀ := by
    refine ⟨(hY₂_meas_m₀.mono hm₀_le le_rfl).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun q ↦ postPredCondDensity_nonneg I μ₂ Q R hf_nonneg _ _ _)]
    have hbound : ∫⁻ q, ENNReal.ofReal (Y₂ q) ∂μ₀ ≤ 1 := by
      dsimp only [μ₀]
      rw [auxJointMeasure_def,
        lintegral_prod (fun q ↦ ENNReal.ofReal (Y₂ q))
          (ENNReal.measurable_ofReal.comp (hY₂_meas_m₀.mono hm₀_le le_rfl)).aemeasurable,
        lintegral_lintegral_swap
          (f := fun t (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) ↦ ENNReal.ofReal (Y₂ (t, p)))
          (ENNReal.measurable_ofReal.comp (hY₂_meas_m₀.mono hm₀_le le_rfl)).aemeasurable]
      have hcomp2 :
          (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            ∫⁻ t, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f p.1 p.2.1.1 t) ∂μ₂) =
          (fun z : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
            ∫⁻ t, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f z.1 z.2.1 t) ∂μ₂) ∘
            (fun p ↦ (projSample p, projTest p)) := rfl
      have hmeas_z2 : Measurable (fun z : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
          ∫⁻ t, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f z.1 z.2.1 t) ∂μ₂) := by
        simpa only [Measure.restrict_univ, postPredCondDensity_def, Function.comp_def] using
          (measurable_setLIntegral_condDensity μ₂
            (measurable_uncurry_postPredDensity I Q R hf_meas) Set.univ).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      dsimp only [Y₂, auxProjSample, auxProjTestFst, auxProjTestSnd]
      rw [hcomp2, Function.comp_def,
        ← lintegral_map hmeas_z2 (measurable_projSample.prodMk measurable_projTest),
        map_projSample_projTest_extendedJointMeasure,
        Measure.lintegral_compProd hmeas_z2]
      refine (lintegral_mono fun x' ↦ ?_).trans (by rw [lintegral_one, measure_univ])
      have hPP_eq := samplePosteriorPredictive_eq_withDensity I Q R μ₁ μ₂ hf_meas hf_nonneg hR x'
      have hPP_int := integrable_postPredDensity I Q R μ₁ μ₂ hf_meas hf_nonneg hR x'
      have hPP_meas : Measurable (postPredDensity I Q R f x') :=
        (measurable_uncurry_postPredDensity I Q R hf_meas).comp
          (measurable_const.prodMk measurable_id)
      have hpos_x' := ae_map_fst_withDensity_pos μ₁ μ₂ hPP_meas
        (postPredDensity_nonneg I Q R hf_nonneg x') hPP_int
      rw [← hPP_eq] at hpos_x'
      have hae_x : ∀ᵐ x ∂(samplePosteriorPredictive I Q R x'),
          ∫⁻ t, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f x' x.1 t) ∂μ₂ = 1 := by
        refine ae_of_ae_map (p := fun x₁ ↦
            ∫⁻ t, ENNReal.ofReal (postPredCondDensity I μ₂ Q R f x' x₁ t) ∂μ₂ = 1)
          measurable_fst.aemeasurable ?_
        filter_upwards [hpos_x'] with x₁ ⟨_, _, hint, hone⟩
        simp only [postPredCondDensity_def, condDensity_def]
        rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all μ₂ fun t ↦ postPredCondDensity_nonneg I μ₂ Q R hf_nonneg x' x₁ t),
          hone, ENNReal.ofReal_one]
      rw [lintegral_congr_ae hae_x, lintegral_one, measure_univ]
    exact hbound.trans_lt ENNReal.one_lt_top
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀_le hY₁_int
    (fun s _ _ ↦ hY₂_int.integrableOn) ?_
    hY₂_meas_m₀.aestronglyMeasurable).symm
  let C : Set (Set (Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ)) :=
    {s | ∃ (A₂ : Set Ω₂) (A' : Set (I → Ω₁ × Ω₂)) (A₁ : Set Ω₁),
      MeasurableSet A₂ ∧ MeasurableSet A' ∧ MeasurableSet A₁ ∧
      s = A₂ ×ˢ A' ×ˢ (A₁ ×ˢ Set.univ) ×ˢ Set.univ}
  have hm₀_eq : m₀ = MeasurableSpace.generateFrom C := by
    let R₀ : Set (Set (Ω₂ × (I → Ω₁ × Ω₂) × Ω₁)) :=
      {r | ∃ (A₂ : Set Ω₂) (A' : Set (I → Ω₁ × Ω₂)) (A₁ : Set Ω₁),
        MeasurableSet A₂ ∧ MeasurableSet A' ∧ MeasurableSet A₁ ∧
        r = A₂ ×ˢ A' ×ˢ A₁}
    have hprod_gen :
        (inferInstance : MeasurableSpace (Ω₂ × (I → Ω₁ × Ω₂) × Ω₁)) =
          MeasurableSpace.generateFrom R₀ := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rw [generateFrom_prod.symm]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨A₂, hA₂, U, hU, rfl⟩
        rw [generateFrom_prod.symm] at hU
        induction hU with
        | basic U hU_mem =>
          rcases hU_mem with ⟨B', hB', B₁, hB₁, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom ⟨A₂, B', B₁, hA₂, hB', hB₁, rfl⟩
        | empty =>
          dsimp only
          have hemp : A₂ ×ˢ (∅ : Set ((I → Ω₁ × Ω₂) × Ω₁)) = ∅ := Set.prod_empty
          rw [hemp]
          exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom R₀)
        | compl U _ ih =>
          dsimp only
          have hcompl : A₂ ×ˢ Uᶜ = (A₂ ×ˢ Set.univ) \ (A₂ ×ˢ U) := by ext p; simp; tauto
          rw [hcompl]
          have huniv : MeasurableSet[MeasurableSpace.generateFrom R₀]
              (A₂ ×ˢ (Set.univ : Set ((I → Ω₁ × Ω₂) × Ω₁))) :=
            MeasurableSpace.measurableSet_generateFrom
              ⟨A₂, Set.univ, Set.univ, hA₂, MeasurableSet.univ, MeasurableSet.univ, by
                ext p; simp⟩
          exact huniv.diff ih
        | iUnion f _ ih =>
          dsimp only
          rw [Set.prod_iUnion]
          exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom R₀) _ _ ih
      · rintro _ ⟨A₂, A', A₁, hA₂, hA', hA₁, rfl⟩
        exact hA₂.prod (hA'.prod hA₁)
    have hpre_eq : C = (Set.preimage
        (fun q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))) '' R₀ := by
      ext s
      constructor
      · rintro ⟨A₂, A', A₁, hA₂, hA', hA₁, rfl⟩
        refine ⟨A₂ ×ˢ A' ×ˢ A₁, ⟨A₂, A', A₁, hA₂, hA', hA₁, rfl⟩, ?_⟩
        ext q; simp
      · rintro ⟨_, ⟨A₂, A', A₁, hA₂, hA', hA₁, rfl⟩, rfl⟩
        refine ⟨A₂, A', A₁, hA₂, hA', hA₁, ?_⟩
        ext q; simp
    rw [hpre_eq, ← MeasurableSpace.comap_generateFrom, ← hprod_gen]
  have hpi : IsPiSystem C := by
    rintro _ ⟨A₂, A', A₁, hA₂, hA', hA₁, rfl⟩ _ ⟨B₂, B', B₁, hB₂, hB', hB₁, rfl⟩ _
    refine ⟨A₂ ∩ B₂, A' ∩ B', A₁ ∩ B₁, hA₂.inter hB₂, hA'.inter hB', hA₁.inter hB₁, ?_⟩
    ext q; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]; tauto
  intro s hs _
  induction s, hs using MeasurableSpace.induction_on_inter with
  | h_eq => exact hm₀_eq
  | h_inter => exact hpi
  | empty => simp
  | basic s hs_mem =>
    rcases hs_mem with ⟨A₂, A', A₁, hA₂, hA', hA₁, rfl⟩
    exact (setIntegral_condDensity_eq_postPredCondDensity I μ₁ μ₂ Q R hf_meas hf_nonneg hR
      hA₂ hA' hA₁).symm
  | compl t ht ih =>
    have ht' : MeasurableSet[Prod.instMeasurableSpace] t := hm₀_le t ht
    have h1 := integral_add_compl ht' hY₂_int
    have h2 := integral_add_compl ht' hY₁_int
    have huniv := setIntegral_condDensity_eq_postPredCondDensity I μ₁ μ₂ Q R hf_meas hf_nonneg hR
      MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    have hrect : (Set.univ : Set Ω₂) ×ˢ (Set.univ : Set (I → Ω₁ × Ω₂)) ×ˢ
        ((Set.univ : Set Ω₁) ×ˢ (Set.univ : Set Ω₂)) ×ˢ (Set.univ : Set Θ) = Set.univ := by
      ext q; simp
    dsimp only at huniv
    rw [hrect, setIntegral_univ, setIntegral_univ] at huniv
    have hih := ih (measure_lt_top μ₀ t)
    linarith
  | iUnion f_seq hdisj hmeas_seq ih =>
    have hmeas_seq' : ∀ n, MeasurableSet[Prod.instMeasurableSpace] (f_seq n) :=
      fun n ↦ hm₀_le _ (hmeas_seq n)
    rw [integral_iUnion hmeas_seq' hdisj hY₂_int.integrableOn,
      integral_iUnion hmeas_seq' hdisj hY₁_int.integrableOn]
    exact tsum_congr fun n ↦ ih n ((measure_mono (Set.subset_iUnion f_seq n)).trans_lt
      ‹μ₀ (⋃ i, f_seq i) < ∞›)

/-- **Lemma 1 (ii) (`\label{lemma1}`, line 271 of `arXiv:2206.12379v1`)**: on
$(\Omega_2 \times (\Omega_1 \times \Omega_2)^{\mathbb{N}} \times (\Omega_1 \times \Omega_2) \times
\Theta, \mu_2 \times \Pi_{\mathbb{N}})$, the conditional expectation of
$Y(t, x', x, \theta) = f_\theta^{X_2 \mid X_1 = x_1}(t)$ given $(K, I', I_1)$ equals
$(f^*_{\mathbb{N}, x'})^{X_2 \mid X_1 = x_1}(t)$ almost everywhere. -/
theorem lemma1_nat_condExp_ae_eq [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    (auxJointMeasure ℕ μ₂ Q R)[
      fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q) |
      MeasurableSpace.comap
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × Ω₁))]
      =ᵐ[auxJointMeasure ℕ μ₂ Q R]
    fun q ↦ postPredCondDensity ℕ μ₂ Q R f (auxProjSample q) (auxProjTestFst q)
      (auxProjTestSnd q) :=
  condExp_condDensity_auxJointMeasure_ae_eq ℕ μ₁ μ₂ Q R hf_meas hf_nonneg hR

/-- **Lemma 1 (i), first equality (`\label{lemma1}`, line 265 of `arXiv:2206.12379v1`)**:
for every $n \in \mathbb{N}$, on $(\Omega_2 \times (\Omega_1 \times \Omega_2)^{\mathbb{N}} \times
(\Omega_1 \times \Omega_2) \times \Theta, \mu_2 \times \Pi_{\mathbb{N}})$, the conditional
expectation of $Y(t, x', x, \theta) = f_\theta^{X_2 \mid X_1 = x_1}(t)$ given $(K, I'_{(n)}, I_1)$
equals $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}(t)$ almost everywhere. -/
theorem lemma1_fin_condExp_ae_eq (n : ℕ) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    (auxJointMeasure ℕ μ₂ Q R)[
      fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q) |
      MeasurableSpace.comap
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))]
      =ᵐ[auxJointMeasure ℕ μ₂ Q R]
    fun q ↦ postPredCondDensity (Fin n) μ₂ Q R f (auxProjSamplePrefix n q) (auxProjTestFst q)
      (auxProjTestSnd q) := by
  let φ : (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) →
      (Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
    fun q ↦ (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTest q, auxProjParam q)
  have hmp : MeasurePreserving φ (auxJointMeasure ℕ μ₂ Q R) (auxJointMeasure (Fin n) μ₂ Q R) :=
    measurePreserving_prefix_auxJointMeasure n μ₂ Q R
  have hmf_le :
      MeasurableSpace.comap
        (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁)) ≤
      Prod.instMeasurableSpace :=
    (measurable_auxProjTestSnd.prodMk
      (measurable_auxProjSample.prodMk measurable_auxProjTestFst)).comap_le
  have hcomap_eq :
      MeasurableSpace.comap
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁)) =
      (MeasurableSpace.comap
        (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))).comap φ := by
    rw [MeasurableSpace.comap_comp]
    rfl
  let Y_fin : (Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) → ℝ :=
    fun r ↦ condDensity μ₂ f (auxProjParam r) (auxProjTestFst r) (auxProjTestSnd r)
  have hY_fin_int : Integrable Y_fin (auxJointMeasure (Fin n) μ₂ Q R) :=
    integrable_condDensity_auxJointMeasure (Fin n) μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hset_eq : ∀ {g : (Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) → ℝ}
      {t : Set (Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ)},
      MeasurableSet t → Integrable g (auxJointMeasure (Fin n) μ₂ Q R) →
      ∫ q in φ ⁻¹' t, g (φ q) ∂(auxJointMeasure ℕ μ₂ Q R) =
        ∫ r in t, g r ∂(auxJointMeasure (Fin n) μ₂ Q R) := by
    intro g t ht hg
    have hg' : AEStronglyMeasurable g ((auxJointMeasure ℕ μ₂ Q R).map φ) := by
      rw [hmp.map_eq]; exact hg.aestronglyMeasurable
    rw [← hmp.map_eq, setIntegral_map ht hg' hmp.measurable.aemeasurable]
  have hpull :
      (auxJointMeasure ℕ μ₂ Q R)[Y_fin ∘ φ |
        (MeasurableSpace.comap
          (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
          (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))).comap φ]
        =ᵐ[auxJointMeasure ℕ μ₂ Q R]
      (auxJointMeasure (Fin n) μ₂ Q R)[Y_fin |
        MeasurableSpace.comap
          (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
          (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))] ∘ φ := by
    have hm_le :
        (MeasurableSpace.comap
          (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
          (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))).comap φ ≤
        Prod.instMeasurableSpace :=
      (MeasurableSpace.comap_mono hmf_le).trans hmp.measurable.comap_le
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le
      (hmp.integrable_comp_of_integrable hY_fin_int)
      (fun s _ _ ↦ (hmp.integrable_comp_of_integrable
        (integrable_condExp (m := MeasurableSpace.comap
          (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
          (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))))).integrableOn)
      (fun s hs _ ↦ ?_)
      ((stronglyMeasurable_condExp (m := MeasurableSpace.comap
          (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
          (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁)))).comp_measurable
        (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
    rcases hs with ⟨t, ht, rfl⟩
    dsimp only [Function.comp_def]
    rw [hset_eq (hmf_le t ht) (integrable_condExp),
      hset_eq (hmf_le t ht) hY_fin_int,
      setIntegral_condExp hmf_le hY_fin_int ht]
  have hcd_fin :=
    condExp_condDensity_auxJointMeasure_ae_eq (Fin n) μ₁ μ₂ Q R hf_meas hf_nonneg hR
  rw [hcomap_eq]
  refine hpull.trans ?_
  exact hmp.quasiMeasurePreserving.ae_eq_comp hcd_fin

/-- **Lemma 1 (i), second equality (`\label{lemma1}`, line 266 of `arXiv:2206.12379v1`)**:
disintegrating $\mu_2 \times \Pi_{\mathbb{N}}$ along $(K, I'_{(n)}, I_1)$ expresses
$(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}(t)$ almost everywhere as the posterior integral
$\int_\Theta f_\theta^{X_2 \mid X_1 = x_1}(t)\,
\mathrm{d}(\mu_2 \times \Pi_{\mathbb{N}})^{J \mid (K, I'_{(n)}, I_1) = (t, x'_{(n)}, x_1)}(\theta)$.
-/
theorem lemma1_fin_condDistrib_ae_eq (n : ℕ) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    let μ₀ := auxJointMeasure ℕ μ₂ Q R
    let proj := fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
      (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTestFst q)
    (fun q ↦ postPredCondDensity (Fin n) μ₂ Q R f (auxProjSamplePrefix n q) (auxProjTestFst q)
        (auxProjTestSnd q)) =ᵐ[μ₀]
      fun q ↦ ∫ θ, condDensity μ₂ f θ (auxProjTestFst q) (auxProjTestSnd q)
        ∂(condDistrib auxProjParam proj μ₀ (proj q)) := by
  intro μ₀ proj
  have hproj_meas : Measurable proj :=
    measurable_auxProjTestSnd.prodMk
      ((measurable_auxProjSamplePrefix n).prodMk measurable_auxProjTestFst)
  let g : (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁) → Θ → ℝ :=
    fun p θ ↦ condDensity μ₂ f θ p.2.2 p.1
  have hg_meas : Measurable (Function.uncurry g) :=
    (measurable_condDensity μ₂ hf_meas).comp
      (measurable_snd.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_fst)))
  have hY_int : Integrable (fun q ↦ g (proj q) (auxProjParam q)) μ₀ :=
    integrable_condDensity_auxJointMeasure ℕ μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hcd := condExp_prod_ae_eq_integral_condDistrib (μ := μ₀) hproj_meas
    measurable_auxProjParam.aemeasurable hg_meas.stronglyMeasurable hY_int
  have hl1 := lemma1_fin_condExp_ae_eq n μ₁ μ₂ Q R hf_meas hf_nonneg hR
  exact hl1.symm.trans hcd

end AuxiliarySpaceAndLemma1

end Papers.arxiv_2206_12379

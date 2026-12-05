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

public import Papers.arxiv_2206_12379.ConditionalDensity

import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Sample Bayes Optimality and Squared-$L^1$ / Squared-TV Counterexample

This module formalizes the finite-sample ($m = n$) Bayes optimality results in Section 3 of
Agustín G. Nogales, *"The Bayes Estimator of a Conditional Density: Consistency"*,
`arXiv:2206.12379v1` (lines 183–236), together with the explicit 3-point counterexample refuting
the finite-$n$ squared-$L^1$ and squared total-variation formulations (Discrepancy 1).

## Main declarations

- **Conditional event probabilities and repaired finite-$n$ Bayes optimality**:
  `postPredCondEventProb`, `trueCondEventProb`, `postPredCondEventProb_sq_error_le`,
  `iSup_postPredCondEventProb_sq_error_le`, `postPredCondDensity_L2_error_le`.
- **Discrepancy 1 counterexample**:
  `threePointPrior`, `threePointDensity`, `threePointKernel`,
  `not_postPredCondDensity_sq_L1_error_le`, `not_postPredCondEventProb_sq_tv_error_le`.

## Source correspondence

- **Section 3, finite-$n$ Bayes optimality** (lines 183–236): conditional event probabilities
  and densities minimize expected squared error (`postPredCondEventProb_sq_error_le`,
  `postPredCondDensity_L2_error_le`), whereas squared $L^1$ and squared total variation fail for
  finite $n$ (`not_postPredCondDensity_sq_L1_error_le`,
  `not_postPredCondEventProb_sq_tv_error_le`).

## Formalization Notes

- **Discrepancy 1 (lines 187–194 and 220–224)**: `arXiv:2206.12379v1` states that the posterior
  predictive conditional distribution and conditional density minimize the expected *squared* total
  variation and *squared* $L^1$ errors (quoting Nogales 2022a/2022b with the supremum / $L^1$
  norm inside the square). For finite $n$, conditional expectation minimizes expected $L^2$ error
  (`postPredCondEventProb_sq_error_le`, `postPredCondDensity_L2_error_le`), whereas squared $L^1$
  and squared total variation fail on the 3-point model $\Omega_2 = \Theta = \{0, 1, 2\}$ with
  prior $(1/2, 1/4, 1/4)$ (`not_postPredCondDensity_sq_L1_error_le`,
  `not_postPredCondEventProb_sq_tv_error_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2206_12379

/-! ### 1. Finite-$n$ Repaired Bayes Optimality -/

section FiniteSampleOptimality

variable {Ω₁ Ω₂ Θ : Type*}

/-- Predictive conditional probability $\int_{A_2} (f^*_{I, x'})^{X_2 \mid X_1 = x_1}(t)\,
\mathrm{d}\mu_2(t)$ of an event $A_2 \subseteq \Omega_2$ given $(x', x_1)$. -/
noncomputable def postPredCondEventProb [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (A₂ : Set Ω₂) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) : ℝ :=
  ∫ t in A₂, postPredCondDensity I μ₂ Q R f x' x₁ t ∂μ₂

/-- True conditional probability $\int_{A_2} f_\theta^{X_2 \mid X_1 = x_1}(t)\,\mathrm{d}\mu_2(t)$
of an event $A_2 \subseteq \Omega_2$ given $X_1 = x_1$ under parameter $\theta$. -/
noncomputable def trueCondEventProb [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) (f : Θ → Ω₁ × Ω₂ → ℝ)
    (A₂ : Set Ω₂) (θ : Θ) (x₁ : Ω₁) : ℝ :=
  ∫ t in A₂, condDensity μ₂ f θ x₁ t ∂μ₂

theorem postPredCondEventProb_def [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (A₂ : Set Ω₂) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) :
    postPredCondEventProb I μ₂ Q R f A₂ x' x₁ =
      ∫ t in A₂, postPredCondDensity I μ₂ Q R f x' x₁ t ∂μ₂ := rfl

theorem trueCondEventProb_def [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) (f : Θ → Ω₁ × Ω₂ → ℝ)
    (A₂ : Set Ω₂) (θ : Θ) (x₁ : Ω₁) :
    trueCondEventProb μ₂ f A₂ θ x₁ = ∫ t in A₂, condDensity μ₂ f θ x₁ t ∂μ₂ := rfl

theorem postPredCondEventProb_nonneg [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (A₂ : Set Ω₂) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) :
    0 ≤ postPredCondEventProb I μ₂ Q R f A₂ x' x₁ :=
  setIntegral_nonneg_of_ae
    (ae_of_all _ fun t ↦ postPredCondDensity_nonneg I μ₂ Q R hf_nonneg x' x₁ t)

theorem trueCondEventProb_nonneg [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) {f : Θ → Ω₁ × Ω₂ → ℝ}
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (A₂ : Set Ω₂) (θ : Θ) (x₁ : Ω₁) :
    0 ≤ trueCondEventProb μ₂ f A₂ θ x₁ :=
  setIntegral_nonneg_of_ae (ae_of_all _ fun t ↦ condDensity_nonneg μ₂ hf_nonneg θ x₁ t)

theorem postPredCondEventProb_le_one [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (A₂ : Set Ω₂) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) :
    postPredCondEventProb I μ₂ Q R f A₂ x' x₁ ≤ 1 := by
  by_cases hpos : 0 < margDensityFst μ₂ (postPredDensity I Q R f x') x₁
  · by_cases hint : Integrable (fun t ↦ postPredDensity I Q R f x' (x₁, t)) μ₂
    · have hdiv_int :
          Integrable (fun t ↦ postPredCondDensity I μ₂ Q R f x' x₁ t) μ₂ := by
        simpa only [postPredCondDensity_def, condDensity_def] using hint.div_const _
      calc
        postPredCondEventProb I μ₂ Q R f A₂ x' x₁
          ≤ ∫ t, postPredCondDensity I μ₂ Q R f x' x₁ t ∂μ₂ :=
            setIntegral_le_integral hdiv_int
              (ae_of_all _ fun t ↦ postPredCondDensity_nonneg I μ₂ Q R hf_nonneg x' x₁ t)
        _ = 1 := by
            simp only [postPredCondDensity_def, condDensity_def, integral_div, ← margDensityFst_def]
            exact div_self hpos.ne'
    · have h0 : margDensityFst μ₂ (postPredDensity I Q R f x') x₁ = 0 := integral_undef hint
      exact absurd h0 hpos.ne'
  · have hm0 : margDensityFst μ₂ (postPredDensity I Q R f x') x₁ = 0 :=
      le_antisymm (not_lt.mp hpos)
        (margDensityFst_nonneg μ₂ (postPredDensity_nonneg I Q R hf_nonneg x') x₁)
    have h0 : postPredCondEventProb I μ₂ Q R f A₂ x' x₁ = 0 := by
      simp [postPredCondEventProb_def, postPredCondDensity_def, condDensity_def, hm0]
    linarith

theorem trueCondEventProb_le_one [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) {f : Θ → Ω₁ × Ω₂ → ℝ}
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (A₂ : Set Ω₂) (θ : Θ) (x₁ : Ω₁) :
    trueCondEventProb μ₂ f A₂ θ x₁ ≤ 1 := by
  by_cases hpos : 0 < margDensityFst μ₂ (f θ) x₁
  · by_cases hint : Integrable (fun t ↦ f θ (x₁, t)) μ₂
    · have hdiv_int : Integrable (fun t ↦ condDensity μ₂ f θ x₁ t) μ₂ := by
        simpa only [condDensity_def] using hint.div_const _
      calc
        trueCondEventProb μ₂ f A₂ θ x₁
          ≤ ∫ t, condDensity μ₂ f θ x₁ t ∂μ₂ :=
            setIntegral_le_integral hdiv_int
              (ae_of_all _ fun t ↦ condDensity_nonneg μ₂ hf_nonneg θ x₁ t)
        _ = 1 := by
            simp only [condDensity_def, integral_div, ← margDensityFst_def]
            exact div_self hpos.ne'
    · have h0 : margDensityFst μ₂ (f θ) x₁ = 0 := integral_undef hint
      exact absurd h0 hpos.ne'
  · have hm0 : margDensityFst μ₂ (f θ) x₁ = 0 :=
      le_antisymm (not_lt.mp hpos) (margDensityFst_nonneg μ₂ (hf_nonneg θ) x₁)
    have h0 : trueCondEventProb μ₂ f A₂ θ x₁ = 0 := by
      simp [trueCondEventProb_def, condDensity_def, hm0]
    linarith

/-- Measurability of `(x', x₁) ↦ postPredCondEventProb I μ₂ Q R f A₂ x' x₁`. -/
theorem measurable_postPredCondEventProb [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₂ : Measure Ω₂) [SigmaFinite μ₂] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {A₂ : Set Ω₂} (hA₂ : MeasurableSet A₂) :
    Measurable (fun p : (I → Ω₁ × Ω₂) × Ω₁ ↦ postPredCondEventProb I μ₂ Q R f A₂ p.1 p.2) := by
  have hm : Measurable (fun q : ((I → Ω₁ × Ω₂) × Ω₁) × Ω₂ ↦
      A₂.indicator (fun t ↦ postPredCondDensity I μ₂ Q R f q.1.1 q.1.2 t) q.2) :=
    ((measurable_postPredCondDensity I μ₂ Q R hf_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).indicator
      (hA₂.preimage measurable_snd)
  have hfun : (fun p : (I → Ω₁ × Ω₂) × Ω₁ ↦ postPredCondEventProb I μ₂ Q R f A₂ p.1 p.2) =
      fun p ↦ ∫ t, A₂.indicator (fun s ↦ postPredCondDensity I μ₂ Q R f p.1 p.2 s) t ∂μ₂ := by
    ext p
    rw [postPredCondEventProb_def, integral_indicator hA₂]
  rw [hfun]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `(θ, x₁) ↦ trueCondEventProb μ₂ f A₂ θ x₁`. -/
theorem measurable_trueCondEventProb [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {A₂ : Set Ω₂} (hA₂ : MeasurableSet A₂) :
    Measurable (fun p : Θ × Ω₁ ↦ trueCondEventProb μ₂ f A₂ p.1 p.2) := by
  have hm : Measurable (fun q : (Θ × Ω₁) × Ω₂ ↦
      A₂.indicator (fun t ↦ condDensity μ₂ f q.1.1 q.1.2 t) q.2) :=
    ((measurable_condDensity μ₂ hf_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).indicator
      (hA₂.preimage measurable_snd)
  have hfun : (fun p : Θ × Ω₁ ↦ trueCondEventProb μ₂ f A₂ p.1 p.2) =
      fun p ↦ ∫ t, A₂.indicator (fun s ↦ condDensity μ₂ f p.1 p.2 s) t ∂μ₂ := by
    ext p
    rw [trueCondEventProb_def, integral_indicator hA₂]
  rw [hfun]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Under `extendedJointMeasure I Q R`, the conditional expectation of
`(x', x, θ) ↦ trueCondEventProb μ₂ f A₂ θ x.1` given `(x', x.1)` equals
`postPredCondEventProb I μ₂ Q R f A₂ x' x.1` almost everywhere. -/
theorem condExp_trueCondEventProb_ae_eq [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    {A₂ : Set Ω₂} (hA₂ : MeasurableSet A₂) :
    (extendedJointMeasure I Q R)[
      fun p ↦ trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p) |
      MeasurableSpace.comap
        (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p))
        (inferInstance : MeasurableSpace ((I → Ω₁ × Ω₂) × Ω₁))]
      =ᵐ[extendedJointMeasure I Q R]
    fun p ↦ postPredCondEventProb I μ₂ Q R f A₂ (projSample p) (projTestFst p) := by
  let extJ := extendedJointMeasure I Q R
  let Z₁ : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun p ↦ trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)
  let Z₂ : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun p ↦ postPredCondEventProb I μ₂ Q R f A₂ (projSample p) (projTestFst p)
  have hm₀_le :
      MeasurableSpace.comap
        (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p))
        (inferInstance : MeasurableSpace ((I → Ω₁ × Ω₂) × Ω₁)) ≤
      Prod.instMeasurableSpace :=
    (measurable_projSample.prodMk measurable_projTestFst).comap_le
  have hZ₁_meas : Measurable Z₁ :=
    (measurable_trueCondEventProb μ₂ hf_meas hA₂).comp
      (measurable_projParam.prodMk measurable_projTestFst)
  have hZ₁_int : Integrable Z₁ extJ := by
    refine Integrable.of_bound hZ₁_meas.aestronglyMeasurable 1 (ae_of_all extJ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (trueCondEventProb_nonneg μ₂ hf_nonneg _ _ _)]
    exact trueCondEventProb_le_one μ₂ hf_nonneg _ _ _
  have hZ₂_meas_m₀ :
      Measurable[MeasurableSpace.comap
        (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p))
        (inferInstance : MeasurableSpace ((I → Ω₁ × Ω₂) × Ω₁))] Z₂ := by
    have hcomp : Z₂ =
        (fun r : (I → Ω₁ × Ω₂) × Ω₁ ↦ postPredCondEventProb I μ₂ Q R f A₂ r.1 r.2) ∘
          (fun p ↦ (projSample p, projTestFst p)) := rfl
    rw [hcomp]
    exact (measurable_postPredCondEventProb I μ₂ Q R hf_meas hA₂).comp
      (Measurable.of_comap_le le_rfl)
  have hZ₂_int : Integrable Z₂ extJ := by
    refine Integrable.of_bound (hZ₂_meas_m₀.mono hm₀_le le_rfl).aestronglyMeasurable 1
      (ae_of_all extJ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (postPredCondEventProb_nonneg I μ₂ Q R hf_nonneg _ _ _)]
    exact postPredCondEventProb_le_one I μ₂ Q R hf_nonneg _ _ _
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀_le hZ₁_int
    (fun s _ _ ↦ hZ₂_int.integrableOn) ?_ hZ₂_meas_m₀.aestronglyMeasurable).symm
  rintro s ⟨U, hU, rfl⟩ _
  let S : Set (Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
    A₂ ×ˢ ((fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p)) ⁻¹' U)
  have hpre_meas : MeasurableSet
      ((fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p)) ⁻¹' U) :=
    (measurable_projSample.prodMk measurable_projTestFst) hU
  have hS : MeasurableSet S := hA₂.prod hpre_meas
  let Y₁ : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  let Y₂ : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ postPredCondDensity I μ₂ Q R f (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)
  have hY₁_int : IntegrableOn Y₁ S (auxJointMeasure I μ₂ Q R) :=
    (integrable_condDensity_auxJointMeasure I μ₁ μ₂ Q R hf_meas hf_nonneg hR).integrableOn
  have hce_aux := condExp_condDensity_auxJointMeasure_ae_eq I μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hY₂_full_int : Integrable Y₂ (auxJointMeasure I μ₂ Q R) :=
    integrable_condExp.congr hce_aux
  have hY₂_int : IntegrableOn Y₂ S (auxJointMeasure I μ₂ Q R) := hY₂_full_int.integrableOn
  have hS_m₀ : MeasurableSet[MeasurableSpace.comap
      (fun q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
      (inferInstance : MeasurableSpace (Ω₂ × (I → Ω₁ × Ω₂) × Ω₁))] S := by
    refine ⟨A₂ ×ˢ U, hA₂.prod hU, ?_⟩
    ext q; simp [S]
  have hm₀_aux_le : MeasurableSpace.comap
      (fun q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
      (inferInstance : MeasurableSpace (Ω₂ × (I → Ω₁ × Ω₂) × Ω₁)) ≤
    Prod.instMeasurableSpace :=
    (measurable_auxProjTestSnd.prodMk
      (measurable_auxProjSample.prodMk measurable_auxProjTestFst)).comap_le
  have hset_eq : ∫ q in S, Y₂ q ∂(auxJointMeasure I μ₂ Q R) =
      ∫ q in S, Y₁ q ∂(auxJointMeasure I μ₂ Q R) := by
    calc
      ∫ q in S, Y₂ q ∂(auxJointMeasure I μ₂ Q R)
        = ∫ q in S, (auxJointMeasure I μ₂ Q R)[Y₁ | MeasurableSpace.comap
            (fun q : Ω₂ × (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
              (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
            (inferInstance : MeasurableSpace (Ω₂ × (I → Ω₁ × Ω₂) × Ω₁))] q
            ∂(auxJointMeasure I μ₂ Q R) :=
          setIntegral_congr_ae hS (hce_aux.symm.mono fun q hq _ ↦ hq)
      _ = ∫ q in S, Y₁ q ∂(auxJointMeasure I μ₂ Q R) :=
          setIntegral_condExp hm₀_aux_le
            (integrable_condDensity_auxJointMeasure I μ₁ μ₂ Q R hf_meas hf_nonneg hR) hS_m₀
  have hS_fub1 : ∫ q in S, Y₁ q ∂(auxJointMeasure I μ₂ Q R) =
      ∫ p in (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p)) ⁻¹' U,
        Z₁ p ∂extJ := by
    have hY₁_r : Integrable (Function.uncurry fun t p ↦ Y₁ (t, p))
        ((μ₂.restrict A₂).prod
          (extJ.restrict ((fun p ↦ (projSample p, projTestFst p)) ⁻¹' U))) := by
      rw [auxJointMeasure_def, IntegrableOn, ← Measure.prod_restrict] at hY₁_int
      exact hY₁_int
    rw [auxJointMeasure_def, setIntegral_prod _ hY₁_int, integral_integral_swap hY₁_r]
    rfl
  have hS_fub2 : ∫ q in S, Y₂ q ∂(auxJointMeasure I μ₂ Q R) =
      ∫ p in (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p)) ⁻¹' U,
        Z₂ p ∂extJ := by
    have hY₂_r : Integrable (Function.uncurry fun t p ↦ Y₂ (t, p))
        ((μ₂.restrict A₂).prod
          (extJ.restrict ((fun p ↦ (projSample p, projTestFst p)) ⁻¹' U))) := by
      rw [auxJointMeasure_def, IntegrableOn, ← Measure.prod_restrict] at hY₂_int
      exact hY₂_int
    rw [auxJointMeasure_def, setIntegral_prod _ hY₂_int, integral_integral_swap hY₂_r]
    rfl
  rw [← hS_fub2, ← hS_fub1, hset_eq]

/-- **Repaired finite-$n$ eventwise Bayes optimality**: for every measurable event $A_2 \in
\mathcal{A}_2$ and every Markov kernel estimator $M : \mathrm{Kernel}\,((\mathrm{Fin}\,n \to
\Omega_1 \times \Omega_2) \times \Omega_1)\,\Omega_2$, the posterior predictive conditional
probability minimizes the expected squared error under $\Pi_n$. -/
theorem postPredCondEventProb_sq_error_le [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (n : ℕ) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (M : Kernel ((Fin n → Ω₁ × Ω₂) × Ω₁) Ω₂) [IsMarkovKernel M]
    {A₂ : Set Ω₂} (hA₂ : MeasurableSet A₂) :
    ∫ p, (postPredCondEventProb (Fin n) μ₂ Q R f A₂ (projSample p) (projTestFst p) -
        trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2
        ∂(extendedJointMeasure (Fin n) Q R) ≤
      ∫ p, ((M (projSample p, projTestFst p)).real A₂ -
        trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2
        ∂(extendedJointMeasure (Fin n) Q R) := by
  let extJn := extendedJointMeasure (Fin n) Q R
  let Z₁ : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun p ↦ trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)
  let Z₂ : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun p ↦ postPredCondEventProb (Fin n) μ₂ Q R f A₂ (projSample p) (projTestFst p)
  let gM : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun p ↦ (M (projSample p, projTestFst p)).real A₂
  have hm₀_le :
      MeasurableSpace.comap
        (fun p : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p))
        (inferInstance : MeasurableSpace ((Fin n → Ω₁ × Ω₂) × Ω₁)) ≤
      Prod.instMeasurableSpace :=
    (measurable_projSample.prodMk measurable_projTestFst).comap_le
  have hZ₁_meas : Measurable Z₁ :=
    (measurable_trueCondEventProb μ₂ hf_meas hA₂).comp
      (measurable_projParam.prodMk measurable_projTestFst)
  have hZ₁_lp : MemLp Z₁ 2 extJn := by
    refine MemLp.of_bound hZ₁_meas.aestronglyMeasurable 1 (ae_of_all extJn fun p ↦ ?_)
    rw [Real.norm_of_nonneg (trueCondEventProb_nonneg μ₂ hf_nonneg _ _ _)]
    exact trueCondEventProb_le_one μ₂ hf_nonneg _ _ _
  have hgM_meas_m₀ :
      Measurable[MeasurableSpace.comap
        (fun p : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p))
        (inferInstance : MeasurableSpace ((Fin n → Ω₁ × Ω₂) × Ω₁))] gM := by
    have hcomp : gM = (fun r : (Fin n → Ω₁ × Ω₂) × Ω₁ ↦ (M r).real A₂) ∘
        (fun p ↦ (projSample p, projTestFst p)) := rfl
    rw [hcomp]
    exact ((M.measurable_coe hA₂).ennreal_toReal).comp (Measurable.of_comap_le le_rfl)
  have hgM_lp : MemLp gM 2 extJn := by
    refine MemLp.of_bound (hgM_meas_m₀.mono hm₀_le le_rfl).aestronglyMeasurable 1
      (ae_of_all extJn fun p ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    simpa only [probReal_univ] using
      measureReal_mono (Set.subset_univ A₂) (measure_ne_top (M (projSample p, projTestFst p)) univ)
  have hce := condExp_trueCondEventProb_ae_eq (Fin n) μ₁ μ₂ Q R hf_meas hf_nonneg hR hA₂
  have hopt := ProbabilityTheory.integral_sub_condExp_sq_le hm₀_le hZ₁_lp
    hgM_meas_m₀.aestronglyMeasurable hgM_lp
  have hlhs : ∫ p, (Z₂ p - Z₁ p) ^ 2 ∂extJn =
      ∫ p, (Z₁ p - extJn[Z₁ | MeasurableSpace.comap
        (fun q : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample q, projTestFst q))
        (inferInstance : MeasurableSpace ((Fin n → Ω₁ × Ω₂) × Ω₁))] p) ^ 2 ∂extJn := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with p hp
    rw [hp, sub_sq_comm]
  have hrhs : ∫ p, (gM p - Z₁ p) ^ 2 ∂extJn = ∫ p, (Z₁ p - gM p) ^ 2 ∂extJn :=
    integral_congr_ae (ae_of_all _ fun p ↦ sub_sq_comm (gM p) (Z₁ p))
  rw [hlhs, hrhs]
  exact hopt

/-- **Repaired finite-$n$ supremum-outside-expectation Bayes optimality**: taking the supremum
over measurable events $A_2 \in \mathcal{A}_2$ outside the $\Pi_n$-expectation preserves Bayes
optimality of the posterior predictive conditional distribution. -/
theorem iSup_postPredCondEventProb_sq_error_le [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (n : ℕ) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (M : Kernel ((Fin n → Ω₁ × Ω₂) × Ω₁) Ω₂) [IsMarkovKernel M] :
    (⨆ (A₂ : Set Ω₂) (_ : MeasurableSet A₂),
      ∫ p, (postPredCondEventProb (Fin n) μ₂ Q R f A₂ (projSample p) (projTestFst p) -
        trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2
        ∂(extendedJointMeasure (Fin n) Q R)) ≤
    (⨆ (A₂ : Set Ω₂) (_ : MeasurableSet A₂),
      ∫ p, ((M (projSample p, projTestFst p)).real A₂ -
        trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2
        ∂(extendedJointMeasure (Fin n) Q R)) := by
  let extJn := extendedJointMeasure (Fin n) Q R
  have hbdd : BddAbove (Set.range fun A₂ : Set Ω₂ ↦ ⨆ (_ : MeasurableSet A₂),
      ∫ p, ((M (projSample p, projTestFst p)).real A₂ -
        trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2 ∂extJn) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨A₂, rfl⟩
    by_cases hA₂ : MeasurableSet A₂
    · have : Nonempty (MeasurableSet A₂) := ⟨hA₂⟩
      refine ciSup_le fun _ ↦ ?_
      have hpt : ∀ p, ((M (projSample p, projTestFst p)).real A₂ -
          trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2 ≤ 1 := fun p ↦ by
        have hM1 : (M (projSample p, projTestFst p)).real A₂ ≤ 1 := by
          simpa only [probReal_univ] using
            measureReal_mono (Set.subset_univ A₂)
              (measure_ne_top (M (projSample p, projTestFst p)) univ)
        nlinarith [measureReal_nonneg (μ := M (projSample p, projTestFst p)) (s := A₂), hM1,
          trueCondEventProb_nonneg μ₂ hf_nonneg A₂ (projParam p) (projTestFst p),
          trueCondEventProb_le_one μ₂ hf_nonneg A₂ (projParam p) (projTestFst p)]
      calc
        ∫ p, ((M (projSample p, projTestFst p)).real A₂ -
            trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2 ∂extJn
          ≤ ∫ _, (1 : ℝ) ∂extJn :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
              (ae_of_all _ hpt)
        _ = 1 := by simp
    · have : IsEmpty (MeasurableSet A₂) := ⟨hA₂⟩
      dsimp only; rw [Real.iSup_of_isEmpty]; exact zero_le_one
  refine ciSup_le fun A₂ ↦ ?_
  by_cases hA₂ : MeasurableSet A₂
  · have : Nonempty (MeasurableSet A₂) := ⟨hA₂⟩
    refine ciSup_le fun _ ↦ le_ciSup_of_le hbdd A₂ ?_
    have hbdd' : BddAbove (Set.range fun _ : MeasurableSet A₂ ↦
        ∫ p, ((M (projSample p, projTestFst p)).real A₂ -
          trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2 ∂extJn) :=
      ⟨∫ p, ((M (projSample p, projTestFst p)).real A₂ -
        trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)) ^ 2 ∂extJn,
        by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    exact le_ciSup_of_le hbdd' hA₂
      (postPredCondEventProb_sq_error_le n μ₁ μ₂ Q R hf_meas hf_nonneg hR M hA₂)
  · have : IsEmpty (MeasurableSet A₂) := ⟨hA₂⟩
    rw [Real.iSup_of_isEmpty]
    refine le_ciSup_of_le hbdd ∅ ?_
    have hbdd' : BddAbove (Set.range fun _ : MeasurableSet (∅ : Set Ω₂) ↦
        ∫ p, ((M (projSample p, projTestFst p)).real ∅ -
          trueCondEventProb μ₂ f ∅ (projParam p) (projTestFst p)) ^ 2 ∂extJn) :=
      ⟨∫ p, ((M (projSample p, projTestFst p)).real ∅ -
        trueCondEventProb μ₂ f ∅ (projParam p) (projTestFst p)) ^ 2 ∂extJn,
        by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    exact le_ciSup_of_le hbdd' MeasurableSet.empty (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Repaired finite-$n$ $L^2(\mu_2 \times \Pi_n)$ Bayes optimality**: the posterior predictive
conditional density minimizes the integrated squared pointwise error
$\int_{\mu_2 \times \Pi_n} \bigl(d(x', x_1, t) - f_\theta^{X_2 \mid X_1 = x_1}(t)\bigr)^2$
among all $L^2(\mu_2 \times \Pi_n)$ conditional density estimators $d$. -/
theorem postPredCondDensity_L2_error_le [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Θ] (n : ℕ) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (hY₁_lp : MemLp (fun q : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
      condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)) 2
      (auxJointMeasure (Fin n) μ₂ Q R))
    {d : (Fin n → Ω₁ × Ω₂) → Ω₁ → Ω₂ → ℝ}
    (hd_meas : Measurable (fun p : ((Fin n → Ω₁ × Ω₂) × Ω₁) × Ω₂ ↦ d p.1.1 p.1.2 p.2))
    (hd_lp : MemLp (fun q : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
      d (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)) 2
      (auxJointMeasure (Fin n) μ₂ Q R)) :
    ∫ q, (postPredCondDensity (Fin n) μ₂ Q R f (auxProjSample q) (auxProjTestFst q)
        (auxProjTestSnd q) -
      condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)) ^ 2
      ∂(auxJointMeasure (Fin n) μ₂ Q R) ≤
    ∫ q, (d (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q) -
      condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)) ^ 2
      ∂(auxJointMeasure (Fin n) μ₂ Q R) := by
  let μ₀ := auxJointMeasure (Fin n) μ₂ Q R
  let Y₁ : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  let Y₂ : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ postPredCondDensity (Fin n) μ₂ Q R f (auxProjSample q) (auxProjTestFst q)
      (auxProjTestSnd q)
  let Yd : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ d (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)
  have hm₀_le :
      MeasurableSpace.comap
        (fun q : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁)) ≤
      Prod.instMeasurableSpace :=
    (measurable_auxProjTestSnd.prodMk
      (measurable_auxProjSample.prodMk measurable_auxProjTestFst)).comap_le
  have hYd_meas_m₀ :
      Measurable[MeasurableSpace.comap
        (fun q : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))] Yd := by
    have hcomp : Yd =
        (fun p : Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁ ↦ d p.2.1 p.2.2 p.1) ∘
          (fun q ↦ (auxProjTestSnd q, auxProjSample q, auxProjTestFst q)) := rfl
    rw [hcomp]
    exact (hd_meas.comp (((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)).prodMk measurable_fst)).comp
      (Measurable.of_comap_le le_rfl)
  have hce := condExp_condDensity_auxJointMeasure_ae_eq (Fin n) μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hopt := ProbabilityTheory.integral_sub_condExp_sq_le hm₀_le hY₁_lp
    hYd_meas_m₀.aestronglyMeasurable hd_lp
  have hlhs : ∫ q, (Y₂ q - Y₁ q) ^ 2 ∂μ₀ =
      ∫ q, (Y₁ q - μ₀[Y₁ | MeasurableSpace.comap
        (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd r, auxProjSample r, auxProjTestFst r))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))] q) ^ 2 ∂μ₀ := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with q hq
    rw [hq, sub_sq_comm]
  have hrhs : ∫ q, (Yd q - Y₁ q) ^ 2 ∂μ₀ = ∫ q, (Y₁ q - Yd q) ^ 2 ∂μ₀ :=
    integral_congr_ae (ae_of_all _ fun q ↦ sub_sq_comm (Yd q) (Y₁ q))
  rw [hlhs, hrhs]
  exact hopt

end FiniteSampleOptimality

/-! ### 2. Discrepancy 1: 3-Point Counterexample to Squared-$L^1$ / Squared-TV Optimality -/

section Discrepancy1Counterexample

private lemma ennreal_half_add_quarter_add_quarter :
    (1 / 2 : ℝ≥0∞) + ((1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞)) = 1 := by
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  rw [h2, h4, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma ennreal_three_fifths_add_fifth_add_fifth :
    (3 / 5 : ℝ≥0∞) + ((1 / 5 : ℝ≥0∞) + (1 / 5 : ℝ≥0∞)) = 1 := by
  have h35 : (3 / 5 : ℝ≥0∞) = ENNReal.ofReal (3 / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  have h15 : (1 / 5 : ℝ≥0∞) = ENNReal.ofReal (1 / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  rw [h35, h15, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Discrete prior on $\Theta = \mathrm{Fin}\,3$ assigning weights $(1/2, 1/4, 1/4)$. -/
noncomputable def threePointPrior : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    ((1 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 4 : ℝ≥0∞) • Measure.dirac 2)

instance : IsProbabilityMeasure threePointPrior := by
  refine ⟨?_⟩
  simp only [threePointPrior, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact ennreal_half_add_quarter_add_quarter

/-- Joint density $f_\theta((), t) = \mathbf{1}_{t = \theta}$ on
$\mathrm{Unit} \times \mathrm{Fin}\,3$ with respect to counting measure. -/
def threePointDensity (θ : Fin 3) (x : Unit × Fin 3) : ℝ :=
  if x.2 = θ then 1 else 0

/-- Deterministic sampling kernel $R_\theta = \delta_{((), \theta)}$ on
$\mathrm{Unit} \times \mathrm{Fin}\,3$. -/
noncomputable def threePointKernel : Kernel (Fin 3) (Unit × Fin 3) :=
  Kernel.deterministic (fun θ : Fin 3 ↦ ((), θ)) (measurable_of_countable _)

theorem threePointKernel_def :
    threePointKernel =
      Kernel.deterministic (fun θ : Fin 3 ↦ ((), θ)) (measurable_of_countable _) := rfl

instance : IsMarkovKernel threePointKernel := by
  unfold threePointKernel; infer_instance

theorem threePointKernel_eq_withDensity (θ : Fin 3) :
    threePointKernel θ =
      (Measure.count.prod Measure.count).withDensity
        (fun x ↦ ENNReal.ofReal (threePointDensity θ x)) := by
  ext s _
  rw [threePointKernel_def, Kernel.deterministic_apply, withDensity_apply' _ s,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_prod]
  · simp only [lintegral_count, tsum_fintype, Fintype.univ_punit, Finset.sum_singleton,
      Fin.sum_univ_three, threePointDensity, Set.indicator]
    fin_cases θ <;> by_cases h0 : ((), (0 : Fin 3)) ∈ s <;>
      by_cases h1 : ((), (1 : Fin 3)) ∈ s <;> by_cases h2 : ((), (2 : Fin 3)) ∈ s <;>
      simp [h0, h1, h2]
  · exact ((ENNReal.measurable_ofReal.comp (measurable_of_countable _)).indicator
      MeasurableSet.of_discrete).aemeasurable

theorem threePoint_condDensity_eq (θ : Fin 3) (x₁ : Unit) (t : Fin 3) :
    condDensity Measure.count threePointDensity θ x₁ t = if t = θ then 1 else 0 := by
  have hmarg : margDensityFst Measure.count (threePointDensity θ) x₁ = 1 := by
    rw [margDensityFst_def, integral_count]
    fin_cases θ <;> simp [threePointDensity]
  rw [condDensity_def, hmarg, div_one]
  rfl

private lemma threePointPrior_real_apply (θ : Fin 3) :
    threePointPrior.real {θ} = ![1 / 2, 1 / 4, 1 / 4] θ := by
  rw [measureReal_def]
  fin_cases θ <;> simp [threePointPrior]

theorem threePoint_postPredCondDensity_eq (x' : Fin 0 → Unit × Fin 3) (x₁ : Unit) (t : Fin 3) :
    postPredCondDensity (Fin 0) Measure.count threePointPrior threePointKernel
      threePointDensity x' x₁ t = ![1 / 2, 1 / 4, 1 / 4] t := by
  have hpost : samplePosterior (Fin 0) threePointPrior threePointKernel x' = threePointPrior := by
    have hconst : iidSampleKernel (Fin 0) threePointKernel =
        Kernel.const (Fin 3) (Measure.dirac default) := by
      ext θ s _
      rw [iidSampleKernel_apply, Kernel.const_apply]
      have hfin : (Measure.infinitePi fun _ : Fin 0 ↦ threePointKernel θ) =
          Measure.pi fun _ : Fin 0 ↦ threePointKernel θ :=
        Measure.infinitePi_eq_pi _
      have huniq : (Measure.pi fun _ : Fin 0 ↦ threePointKernel θ) = Measure.dirac default := by
        refine Measure.pi_eq fun E _ ↦ ?_
        simp
      rw [hfin, huniq]
    have hcomp : jointSampleMeasure (Fin 0) threePointPrior threePointKernel =
        (Measure.dirac (default : Fin 0 → Unit × Fin 3)).prod threePointPrior := by
      refine Measure.ext_prod fun hA' hT ↦ ?_
      rw [jointSampleMeasure_prod _ _ _ hA' hT, Measure.prod_prod, hconst]
      simp [lintegral_const, mul_comm]
    have hpp : samplePriorPredictive (Fin 0) threePointPrior threePointKernel =
        Measure.dirac (default : Fin 0 → Unit × Fin 3) := by
      rw [samplePriorPredictive_def, ← map_fst_jointSampleParam, ← jointSampleMeasure_def,
        hcomp, Measure.map_fst_prod]
      simp [measure_univ]
    have hdisint : (samplePriorPredictive (Fin 0) threePointPrior threePointKernel) ⊗ₘ
        (Kernel.const (Fin 0 → Unit × Fin 3) threePointPrior) =
        jointSampleMeasure (Fin 0) threePointPrior threePointKernel := by
      rw [hpp, hcomp, Measure.compProd_const]
    have hae := (ae_eq_posterior_of_compProd_eq hdisint).symm
    have hpp' : (iidSampleKernel (Fin 0) threePointKernel) ∘ₘ threePointPrior =
        Measure.dirac default := hpp
    rw [samplePosterior_def]
    rw [hpp', Filter.EventuallyEq, ae_dirac_iff MeasurableSet.of_discrete] at hae
    have hx' : x' = default := Subsingleton.elim x' default
    rw [hx']
    exact hae
  have hpd : ∀ s : Fin 3,
      postPredDensity (Fin 0) threePointPrior threePointKernel threePointDensity x' (x₁, s) =
        ![1 / 2, 1 / 4, 1 / 4] s := by
    intro s
    rw [postPredDensity_def, hpost, integral_fintype Integrable.of_finite]
    simp only [threePointPrior_real_apply, Fin.sum_univ_three, smul_eq_mul]
    fin_cases s <;> norm_num [threePointDensity]
  have hmarg : margDensityFst Measure.count
      (postPredDensity (Fin 0) threePointPrior threePointKernel threePointDensity x') x₁ = 1 := by
    rw [margDensityFst_def, integral_count]
    simp only [hpd, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  rw [postPredCondDensity_def, condDensity_def, hmarg, div_one, hpd]

/-- **Refutation of Discrepancy 1 (lines 220–224 of `arXiv:2206.12379v1`)**: for $n = 0$ on the
3-point model $\Omega_2 = \Theta = \{0, 1, 2\}$ with prior $(1/2, 1/4, 1/4)$, the Bayes
conditional density $(1/2, 1/4, 1/4)$ has expected squared $L^1$ error $13/8 = 1.625$, whereas
the alternative estimator $d_{\mathrm{alt}} = (3/5, 1/5, 1/5)$ strictly beats it with expected
squared $L^1$ error $8/5 = 1.6 < 13/8$. -/
theorem not_postPredCondDensity_sq_L1_error_le :
    let dAlt : (Fin 0 → Unit × Fin 3) → Unit → Fin 3 → ℝ :=
      fun _ _ t ↦ ![3 / 5, 1 / 5, 1 / 5] t
    ∫ p, (∫ t, |dAlt (projSample p) (projTestFst p) t -
        condDensity Measure.count threePointDensity (projParam p) (projTestFst p) t|
        ∂Measure.count) ^ 2
        ∂(extendedJointMeasure (Fin 0) threePointPrior threePointKernel) <
      ∫ p, (∫ t, |postPredCondDensity (Fin 0) Measure.count threePointPrior threePointKernel
        threePointDensity (projSample p) (projTestFst p) t -
        condDensity Measure.count threePointDensity (projParam p) (projTestFst p) t|
        ∂Measure.count) ^ 2
        ∂(extendedJointMeasure (Fin 0) threePointPrior threePointKernel) := by
  intro dAlt
  have htk : ∀ θ : Fin 3, threePointKernel θ = Measure.dirac ((), θ) := fun θ ↦ by
    rw [threePointKernel_def, Kernel.deterministic_apply]
  rw [integral_extendedJointMeasure _ _ _ Integrable.of_finite,
    integral_extendedJointMeasure _ _ _ Integrable.of_finite]
  simp only [projSample_apply, projTestFst_apply, projParam_apply]
  have hinner : ∀ (g : (Fin 0 → Unit × Fin 3) → Unit → Fin 3 → ℝ) (θ : Fin 3),
      ∫ x', ∫ x, (∫ t, |g x' x.1 t - condDensity Measure.count threePointDensity θ x.1 t|
        ∂Measure.count) ^ 2 ∂(threePointKernel θ) ∂(iidSampleKernel (Fin 0) threePointKernel θ) =
        (∑ t : Fin 3, |g default () t - (if t = θ then (1 : ℝ) else 0)|) ^ 2 := by
    intro g θ
    rw [integral_fintype Integrable.of_finite, htk θ]
    simp_rw [integral_dirac]
    rw [Finset.sum_eq_single default]
    · have huniv : ((iidSampleKernel (Fin 0) threePointKernel θ)).real {default} = 1 := by
        have hset : ({default} : Set (Fin 0 → Unit × Fin 3)) = univ := by
          ext y; simp [Subsingleton.elim y default]
        rw [hset, probReal_univ]
      rw [huniv, one_smul, integral_count]
      simp [threePoint_condDensity_eq]
    · intro x' _ hx'
      exact absurd (Subsingleton.elim x' default) hx'
    · intro hmem
      exact absurd (Finset.mem_univ default) hmem
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [threePointPrior_real_apply, Fin.sum_univ_three, smul_eq_mul,
    threePoint_postPredCondDensity_eq, dAlt]
  norm_num [abs_of_pos, abs_of_neg]

/-- **Refutation of Discrepancy 1 (lines 187–194 of `arXiv:2206.12379v1`)**: on the same 3-point
model, the Markov kernel estimator $M_{\mathrm{alt}}(x', x_1) = \sum_{t=0}^2 d_{\mathrm{alt}}(t)\,
\delta_t$ strictly beats the posterior predictive conditional distribution in expected squared
total variation error ($2/5 = 0.4 < 13/32 = 0.40625$). -/
theorem not_postPredCondEventProb_sq_tv_error_le :
    let MAlt : Kernel ((Fin 0 → Unit × Fin 3) × Unit) (Fin 3) :=
      Kernel.const _ ((3 / 5 : ℝ≥0∞) • Measure.dirac 0 +
        ((1 / 5 : ℝ≥0∞) • Measure.dirac 1 + (1 / 5 : ℝ≥0∞) • Measure.dirac 2))
    ∫ p, (⨆ (A₂ : Set (Fin 3)) (_ : MeasurableSet A₂),
        |(MAlt (projSample p, projTestFst p)).real A₂ -
          trueCondEventProb Measure.count threePointDensity A₂ (projParam p) (projTestFst p)|) ^ 2
        ∂(extendedJointMeasure (Fin 0) threePointPrior threePointKernel) <
      ∫ p, (⨆ (A₂ : Set (Fin 3)) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin 0) Measure.count threePointPrior threePointKernel
          threePointDensity A₂ (projSample p) (projTestFst p) -
          trueCondEventProb Measure.count threePointDensity A₂ (projParam p) (projTestFst p)|) ^ 2
        ∂(extendedJointMeasure (Fin 0) threePointPrior threePointKernel) := by
  intro MAlt
  have : IsMarkovKernel MAlt := by
    refine IsMarkovKernel.mk fun _ ↦ ⟨?_⟩
    simp only [MAlt, Kernel.const_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ennreal_three_fifths_add_fifth_add_fifth
  have htk : ∀ θ : Fin 3, threePointKernel θ = Measure.dirac ((), θ) := fun θ ↦ by
    rw [threePointKernel_def, Kernel.deterministic_apply]
  have hscheffe : ∀ (g : Fin 3 → ℝ) (θ : Fin 3),
      (∀ t, 0 ≤ g t) → (∑ t : Fin 3, g t = 1) →
      (⨆ (A₂ : Set (Fin 3)) (_ : MeasurableSet A₂),
        |((Measure.count : Measure (Fin 3)).withDensity
            (fun t ↦ ENNReal.ofReal (g t))).real A₂ -
          trueCondEventProb Measure.count threePointDensity A₂ θ ()|) =
        (1 / 2 : ℝ) * ∑ t : Fin 3, |g t - (if t = θ then 1 else 0)| := by
    intro g θ hg_nn hg_sum
    have htrue_eq : ∀ A₂ : Set (Fin 3),
        trueCondEventProb Measure.count threePointDensity A₂ θ () =
          ((Measure.count : Measure (Fin 3)).withDensity
            (fun t ↦
              ENNReal.ofReal (condDensity Measure.count threePointDensity θ () t))).real A₂ := by
      intro A₂
      rw [trueCondEventProb_def, withDensity_real_apply _ MeasurableSet.of_discrete,
        ← ofReal_integral_eq_lintegral_ofReal
          (f := fun t ↦ condDensity Measure.count threePointDensity θ () t) Integrable.of_finite
          (ae_of_all _ fun t ↦ condDensity_nonneg _
            (fun θ' x ↦ by dsimp only [threePointDensity]; split_ifs <;> norm_num) θ () t),
        ENNReal.toReal_ofReal (setIntegral_nonneg MeasurableSet.of_discrete fun t _ ↦
          condDensity_nonneg _
            (fun θ' x ↦ by dsimp only [threePointDensity]; split_ifs <;> norm_num) θ () t)]
    simp_rw [htrue_eq]
    rw [iSup_abs_withDensity_ofReal_sub_eq_half_integral Measure.count hg_nn
      (fun t ↦ condDensity_nonneg _
        (fun θ' x ↦ by dsimp only [threePointDensity]; split_ifs <;> norm_num) θ () t)
      Integrable.of_finite Integrable.of_finite
      (by rw [integral_count]; exact hg_sum)
      (by rw [integral_count]; fin_cases θ <;> simp [threePoint_condDensity_eq]),
      integral_count]
    simp [threePoint_condDensity_eq]
  have hMAlt_wd : ∀ (x' : Fin 0 → Unit × Fin 3) (x₁ : Unit),
      MAlt (x', x₁) = (Measure.count : Measure (Fin 3)).withDensity
        (fun t ↦ ENNReal.ofReal (![3 / 5, 1 / 5, 1 / 5] t)) := by
    intro x' x₁
    ext s _
    dsimp only [MAlt]
    rw [Kernel.const_apply, withDensity_apply' _ s, ← lintegral_indicator MeasurableSet.of_discrete,
      lintegral_count, tsum_fintype]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Set.indicator]
    have h0 : ENNReal.ofReal (3 / 5 : ℝ) = (3 / 5 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_ofNat]
    have h1 : ENNReal.ofReal (1 / 5 : ℝ) = (1 / 5 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    rw [h0, h1]
    by_cases h0s : (0 : Fin 3) ∈ s <;> by_cases h1s : (1 : Fin 3) ∈ s <;>
      by_cases h2s : (2 : Fin 3) ∈ s <;> simp [h0s, h1s, h2s]; ring
  have hpp_wd : ∀ (x' : Fin 0 → Unit × Fin 3) (x₁ : Unit) (A₂ : Set (Fin 3)),
      postPredCondEventProb (Fin 0) Measure.count threePointPrior threePointKernel
        threePointDensity A₂ x' x₁ =
        ((Measure.count : Measure (Fin 3)).withDensity
          (fun t ↦ ENNReal.ofReal (![1 / 2, 1 / 4, 1 / 4] t))).real A₂ := by
    intro x' x₁ A₂
    rw [postPredCondEventProb_def]
    simp_rw [threePoint_postPredCondDensity_eq]
    rw [withDensity_real_apply _ MeasurableSet.of_discrete,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all _ fun t ↦ by fin_cases t <;> norm_num),
      ENNReal.toReal_ofReal (setIntegral_nonneg MeasurableSet.of_discrete fun t _ ↦ by
        fin_cases t <;> norm_num)]
  rw [integral_extendedJointMeasure _ _ _ Integrable.of_finite,
    integral_extendedJointMeasure _ _ _ Integrable.of_finite]
  simp only [projSample_apply, projTestFst_apply, projParam_apply]
  have hinner_alt : ∀ θ : Fin 3,
      ∫ x', ∫ x, (⨆ (A₂ : Set (Fin 3)) (_ : MeasurableSet A₂),
        |(MAlt (x', x.1)).real A₂ - trueCondEventProb Measure.count threePointDensity A₂ θ x.1|) ^ 2
        ∂(threePointKernel θ) ∂(iidSampleKernel (Fin 0) threePointKernel θ) =
        ((1 / 2 : ℝ) * ∑ t : Fin 3, |![3 / 5, 1 / 5, 1 / 5] t - (if t = θ then 1 else 0)|) ^ 2 := by
    intro θ
    rw [integral_fintype Integrable.of_finite, htk θ]
    simp_rw [integral_dirac]
    rw [Finset.sum_eq_single default]
    · have huniv : ((iidSampleKernel (Fin 0) threePointKernel θ)).real {default} = 1 := by
        have hset : ({default} : Set (Fin 0 → Unit × Fin 3)) = univ := by
          ext y; simp [Subsingleton.elim y default]
        rw [hset, probReal_univ]
      rw [huniv, one_smul]
      simp_rw [hMAlt_wd]
      rw [hscheffe _ θ (fun t ↦ by fin_cases t <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)]
    · intro x' _ hx'
      exact absurd (Subsingleton.elim x' default) hx'
    · intro hmem
      exact absurd (Finset.mem_univ default) hmem
  have hinner_pp : ∀ θ : Fin 3,
      ∫ x', ∫ x, (⨆ (A₂ : Set (Fin 3)) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin 0) Measure.count threePointPrior threePointKernel
          threePointDensity A₂ x' x.1 -
          trueCondEventProb Measure.count threePointDensity A₂ θ x.1|) ^ 2
        ∂(threePointKernel θ) ∂(iidSampleKernel (Fin 0) threePointKernel θ) =
        ((1 / 2 : ℝ) * ∑ t : Fin 3, |![1 / 2, 1 / 4, 1 / 4] t - (if t = θ then 1 else 0)|) ^ 2 := by
    intro θ
    rw [integral_fintype Integrable.of_finite, htk θ]
    simp_rw [integral_dirac]
    rw [Finset.sum_eq_single default]
    · have huniv : ((iidSampleKernel (Fin 0) threePointKernel θ)).real {default} = 1 := by
        have hset : ({default} : Set (Fin 0 → Unit × Fin 3)) = univ := by
          ext y; simp [Subsingleton.elim y default]
        rw [hset, probReal_univ]
      rw [huniv, one_smul]
      simp_rw [hpp_wd]
      rw [hscheffe _ θ (fun t ↦ by fin_cases t <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)]
    · intro x' _ hx'
      exact absurd (Subsingleton.elim x' default) hx'
    · intro hmem
      exact absurd (Finset.mem_univ default) hmem
  simp_rw [hinner_alt, hinner_pp]
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [threePointPrior_real_apply, Fin.sum_univ_three, smul_eq_mul]
  norm_num [abs_of_pos, abs_of_neg]

end Discrepancy1Counterexample

end Papers.arxiv_2206_12379

end

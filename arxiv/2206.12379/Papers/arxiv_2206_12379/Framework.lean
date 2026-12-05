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

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.WithDensity
import PaperLib.Statistics.Bayesian.MeanSquareError
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Bayesian Statistical Experiments, Posterior Predictive Kernels, and Sample Spaces

This module formalizes the measure-theoretic Bayesian framework and Markov-kernel calculus of
Agustín G. Nogales, *"The Bayes Estimator of a Conditional Density: Consistency"*,
`arXiv:2206.12379v1` (Sections 2 and 6), under standard Lean axioms.

## Main declarations

- **Markov kernel calculus and regular conditional distributions**:
  `comp_measure_apply`, `comp_measure_real_apply`, `kernel_comp_apply_set`,
  `kernel_comp_real_apply`, `deterministic_apply_indicator`, `deterministic_comp_measure_eq_map`,
  `deterministic_comp_kernel_eq_map`, `deterministic_comp_kernel_apply`,
  `compProd_prod_eq_setLIntegral`, `compProd_real_prod_eq_setIntegral`,
  `map_pair_eq_compProd_condDistrib`, `map_pair_prod_eq_setLIntegral_condDistrib`.
- **General Bayesian statistical experiment on $(\Omega, \Theta)$**:
  `jointSampleParam`, `priorPredictive`, `posteriorPredictiveKernel`, `jointSampleParam_prod`,
  `map_fst_jointSampleParam`, `map_snd_jointSampleParam`,
  `jointSampleParam_eq_compProd_posterior`, `posteriorPredictiveKernel_apply'`,
  `integral_posteriorPredictiveKernel`, `priorPredictive_eq_withDensity`,
  `ae_priorPredictive_pos_integral_density`, `posterior_ae_eq_withDensity`,
  `posteriorPredictiveKernel_eq_withDensity`, `posteriorPredictiveKernel_ae_eq_withDensity`,
  `posteriorMean_sq_error_le`, `posteriorPredictiveMean_sq_error_le`,
  `posteriorPredictiveKernel_event_sq_error_le`, `iSup_posteriorPredictiveKernel_event_sq_error_le`.
- **Image experiment of $(X_1, X_2)$ and $I$-indexed sample experiments**:
  `pairImageKernel`, `map_X₁_eq_map_fst_pairImageKernel`, `condDistrib_eq_ae_pairImageKernel`,
  `condExp_eq_ae_pairImageKernel`, `iidSampleKernel`, `iidSampleKernel_eq_pi`,
  `map_prefix_iidSampleKernel`, `jointSampleMeasure`, `samplePriorPredictive`, `samplePosterior`,
  `samplePosteriorPredictive`, `sampleBlockPosteriorPredictive`.
- **Extended sample-test-parameter space $\Pi_I$ and marginal/conditional laws**:
  `projSample`, `projTest`, `projTestFst`, `projTestSnd`, `projParam`, `projSampleCoord`,
  `projSamplePrefix`, `projSampleFinPrefix`, `extendedJointMeasure`, `extendedJointMeasure_prod`,
  `lintegral_extendedJointMeasure`, `integral_extendedJointMeasure`,
  `integral_test_param_extendedJointMeasure`, `map_prefix_test_param_extendedJointMeasure`,
  `map_prefix_testFst_extendedJointMeasure`, `map_projParam_extendedJointMeasure`,
  `map_projSample_projParam_extendedJointMeasure`, `map_projSample_extendedJointMeasure`,
  `map_projTest_projParam_extendedJointMeasure`, `map_projTest_extendedJointMeasure`,
  `condDistrib_projSample_projParam_extendedJointMeasure`,
  `condDistrib_projTest_projParam_extendedJointMeasure`,
  `condDistrib_projParam_projSample_extendedJointMeasure`,
  `condDistrib_projParam_projTest_extendedJointMeasure`,
  `map_projSample_projTest_extendedJointMeasure`,
  `condDistrib_projTest_projSample_extendedJointMeasure`.

## Source correspondence

- **Section 6 (Appendix)** (lines 530–598): Markov kernel operations (Definition 1, Remarks 1–4),
  Bayesian statistical experiments $(\Omega, \Theta, P, Q)$, Bayes' rule for posterior and
  posterior predictive densities, and squared-error Bayes optimality (lines 591–593 quote Nogales
  2022a with the supremum inside the expectation under a separable $\sigma$-field; here we prove
  unconditional eventwise optimality and its supremum-outside-expectation consequence).
- **Section 2, The framework and Proposition 1** (`\label{prop1}`, lines 84–176): bivariate image
  experiment $R_\theta$, $I$-indexed sample experiments ($I = \mathrm{Fin}\,n$ and
  $I = \mathbb{N}$), extended joint measure $\Pi_m$ with Fubini eq. (3), all eleven marginal and
  conditional identities of Proposition 1, `Fin 1` bridges, and sample-test disintegration.

## Formalization Notes

Two minor typographical slips in Proposition 1 of `arXiv:2206.12379v1` are corrected silently:
- Line 171 writes $\pi_{1, \mathbb{N}}$ in $\Pi_{\mathbb{N}}^{(\pi'_{(n), \mathbb{N}},
  \pi_{1, \mathbb{N}}, q_{\mathbb{N}})} = \Pi_n$; the middle coordinate is $\pi_{\mathbb{N}}$
  (`projTest`).
- Line 175 writes $\Pi_m^{q_m \mid \pi_m = x} = R_{1, x'}^*$; the free subscript $x'$ is $x$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2206_12379

/-! ### Markov kernel operations and regular conditional distributions -/

section AppendixKernels

variable {Ω Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]

/-- Evaluation of $M_1 \circ_{\mathrm{m}} P$ on a measurable set as a Lebesgue integral. -/
theorem comp_measure_apply (P : Measure Ω) (M₁ : Kernel Ω Ω₁) {A₁ : Set Ω₁}
    (hA₁ : MeasurableSet A₁) : (M₁ ∘ₘ P) A₁ = ∫⁻ ω, M₁ ω A₁ ∂P :=
  Measure.bind_apply hA₁ M₁.aemeasurable

/-- Real-valued probability evaluation of $M_1 \circ_{\mathrm{m}} P$ as a Bochner integral. -/
theorem comp_measure_real_apply (P : Measure Ω) (M₁ : Kernel Ω Ω₁)
    [IsFiniteKernel M₁] {A₁ : Set Ω₁} (hA₁ : MeasurableSet A₁) :
    (M₁ ∘ₘ P).real A₁ = ∫ ω, (M₁ ω).real A₁ ∂P := by
  simp_rw [measureReal_def, comp_measure_apply P M₁ hA₁]
  exact (integral_toReal (M₁.measurable_coe hA₁).aemeasurable
    (ae_of_all P fun ω ↦ measure_lt_top (M₁ ω) A₁)).symm

/-- Evaluation of $M_2 \circ_{\mathrm{k}} M_1$ on a measurable set as a Lebesgue integral. -/
theorem kernel_comp_apply_set (M₁ : Kernel Ω₁ Ω₂) (M₂ : Kernel Ω₂ Ω₃) (ω₁ : Ω₁) {A₃ : Set Ω₃}
    (hA₃ : MeasurableSet A₃) : (M₂ ∘ₖ M₁) ω₁ A₃ = ∫⁻ ω₂, M₂ ω₂ A₃ ∂(M₁ ω₁) :=
  Kernel.comp_apply' M₂ M₁ ω₁ hA₃

/-- Real-valued evaluation of $M_2 \circ_{\mathrm{k}} M_1$ on a measurable set. -/
theorem kernel_comp_real_apply (M₁ : Kernel Ω₁ Ω₂) (M₂ : Kernel Ω₂ Ω₃)
    [IsFiniteKernel M₂] (ω₁ : Ω₁) {A₃ : Set Ω₃} (hA₃ : MeasurableSet A₃) :
    ((M₂ ∘ₖ M₁) ω₁).real A₃ = ∫ ω₂, (M₂ ω₂).real A₃ ∂(M₁ ω₁) := by
  simp_rw [measureReal_def, Kernel.comp_apply' M₂ M₁ ω₁ hA₃]
  exact (integral_toReal (M₂.measurable_coe hA₃).aemeasurable
    (ae_of_all (M₁ ω₁) fun ω₂ ↦ measure_lt_top (M₂ ω₂) A₃)).symm

/-- A deterministic kernel evaluates on measurable sets as an indicator function. -/
theorem deterministic_apply_indicator {T₁ : Ω → Ω₁} (hT₁ : Measurable T₁) (ω : Ω) {A₁ : Set Ω₁}
    (hA₁ : MeasurableSet A₁) : Kernel.deterministic T₁ hT₁ ω A₁ = A₁.indicator 1 (T₁ ω) :=
  Kernel.deterministic_apply' hT₁ ω hA₁

/-- Image of a measure under `Kernel.deterministic T₁ hT₁` equals `P.map T₁`. -/
@[simp, grind =] theorem deterministic_comp_measure_eq_map (P : Measure Ω) {T₁ : Ω → Ω₁}
    (hT₁ : Measurable T₁) : Kernel.deterministic T₁ hT₁ ∘ₘ P = P.map T₁ :=
  Measure.deterministic_comp_eq_map hT₁

/-- Left-composing $M_1$ with `Kernel.deterministic X₂ hX₂` equals `M₁.map X₂`. -/
@[simp, grind =] theorem deterministic_comp_kernel_eq_map (M₁ : Kernel Ω₁ Ω₂) {X₂ : Ω₂ → Ω₃}
    (hX₂ : Measurable X₂) : Kernel.deterministic X₂ hX₂ ∘ₖ M₁ = M₁.map X₂ :=
  Kernel.deterministic_comp_eq_map hX₂ M₁

/-- Evaluating `Kernel.deterministic X₂ hX₂ ∘ₖ M₁` pulls back measurable sets along $X_2$. -/
theorem deterministic_comp_kernel_apply (M₁ : Kernel Ω₁ Ω₂) {X₂ : Ω₂ → Ω₃} (hX₂ : Measurable X₂)
    (ω₁ : Ω₁) {A₃ : Set Ω₃} (hA₃ : MeasurableSet A₃) :
    (Kernel.deterministic X₂ hX₂ ∘ₖ M₁) ω₁ A₃ = M₁ ω₁ (X₂ ⁻¹' A₃) := by
  rw [deterministic_comp_kernel_eq_map M₁ hX₂, Kernel.map_apply' M₁ hX₂ ω₁ hA₃]

/-- Evaluation of the semidirect product $P_1 \otimes_{\mathrm{m}} M_1$ on $A_1 \times A_2$. -/
theorem compProd_prod_eq_setLIntegral (P₁ : Measure Ω₁) [SFinite P₁] (M₁ : Kernel Ω₁ Ω₂)
    [IsSFiniteKernel M₁] {A₁ : Set Ω₁} {A₂ : Set Ω₂}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    (P₁ ⊗ₘ M₁) (A₁ ×ˢ A₂) = ∫⁻ ω₁ in A₁, M₁ ω₁ A₂ ∂P₁ :=
  Measure.compProd_apply_prod hA₁ hA₂

/-- Real-valued evaluation of $P_1 \otimes_{\mathrm{m}} M_1$ on $A_1 \times A_2$. -/
theorem compProd_real_prod_eq_setIntegral (P₁ : Measure Ω₁) [SFinite P₁]
    (M₁ : Kernel Ω₁ Ω₂) [IsFiniteKernel M₁] {A₁ : Set Ω₁} {A₂ : Set Ω₂}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    (P₁ ⊗ₘ M₁).real (A₁ ×ˢ A₂) = ∫ ω₁ in A₁, (M₁ ω₁).real A₂ ∂P₁ := by
  simp_rw [measureReal_def, Measure.compProd_apply_prod hA₁ hA₂]
  exact (integral_toReal (M₁.measurable_coe hA₂).aemeasurable
    (ae_of_all _ fun ω₁ ↦ measure_lt_top (M₁ ω₁) A₂)).symm

/-- Disintegration of the joint distribution of $(X_1, X_2)$ into `P.map X₁` and `condDistrib`. -/
theorem map_pair_eq_compProd_condDistrib [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (P : Measure Ω) [IsFiniteMeasure P] {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    P.map (fun ω ↦ (X₁ ω, X₂ ω)) = P.map X₁ ⊗ₘ condDistrib X₂ X₁ P :=
  (compProd_map_condDistrib hX₁.aemeasurable hX₂.aemeasurable).symm

/-- Rectangle evaluation of the joint law of $(X_1, X_2)$ via `condDistrib`. -/
theorem map_pair_prod_eq_setLIntegral_condDistrib [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (P : Measure Ω) [IsFiniteMeasure P] {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) {A₁ : Set Ω₁} {A₂ : Set Ω₂}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    P.map (fun ω ↦ (X₁ ω, X₂ ω)) (A₁ ×ˢ A₂) =
      ∫⁻ x₁ in A₁, condDistrib X₂ X₁ P x₁ A₂ ∂(P.map X₁) := by
  rw [map_pair_eq_compProd_condDistrib P hX₁ hX₂, Measure.compProd_apply_prod hA₁ hA₂]

end AppendixKernels

/-! ### Bayesian statistical experiment on $(\Omega, \Theta)$ -/

section BayesianExperiment

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- Joint sample-parameter measure $\Pi$ on $\Omega \times \Theta$ (sample first, parameter second):
$\Pi(A \times T) = \int_T P_\theta(A)\,\mathrm{d}Q(\theta)$. -/
noncomputable def jointSampleParam (Q : Measure Θ) (P : Kernel Θ Ω) : Measure (Ω × Θ) :=
  (Q ⊗ₘ P).map Prod.swap

/-- Unfolding equation for `jointSampleParam`. -/
@[grind =] theorem jointSampleParam_def (Q : Measure Θ) (P : Kernel Θ Ω) :
    jointSampleParam Q P = (Q ⊗ₘ P).map Prod.swap := rfl

instance (Q : Measure Θ) (P : Kernel Θ Ω) [IsFiniteMeasure Q] [IsFiniteKernel P] :
    IsFiniteMeasure (jointSampleParam Q P) := by unfold jointSampleParam; infer_instance
instance (Q : Measure Θ) (P : Kernel Θ Ω) [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    IsProbabilityMeasure (jointSampleParam Q P) := by unfold jointSampleParam; infer_instance

/-- Prior predictive measure $\beta_Q^* = P \circ_{\mathrm{m}} Q$ on $\Omega$. -/
noncomputable def priorPredictive (Q : Measure Θ) (P : Kernel Θ Ω) : Measure Ω := P ∘ₘ Q

/-- Unfolding equation for `priorPredictive`. -/
@[grind =] theorem priorPredictive_def (Q : Measure Θ) (P : Kernel Θ Ω) :
    priorPredictive Q P = P ∘ₘ Q := rfl

instance (Q : Measure Θ) (P : Kernel Θ Ω) [IsFiniteMeasure Q] [IsFiniteKernel P] :
    IsFiniteMeasure (priorPredictive Q P) := by unfold priorPredictive; infer_instance
instance (Q : Measure Θ) (P : Kernel Θ Ω) [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    IsProbabilityMeasure (priorPredictive Q P) := by unfold priorPredictive; infer_instance

/-- Posterior predictive kernel $P \circ_{\mathrm{k}} (P^\dagger Q)$ on $\Omega$. -/
noncomputable def posteriorPredictiveKernel (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P] :
    Kernel Ω Ω := P ∘ₖ (P†Q)

/-- Unfolding equation for `posteriorPredictiveKernel`. -/
@[grind =] theorem posteriorPredictiveKernel_def (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P] :
    posteriorPredictiveKernel Q P = P ∘ₖ (P†Q) := rfl

instance (Q : Measure Θ) (P : Kernel Θ Ω) [StandardBorelSpace Θ] [Nonempty Θ]
    [IsFiniteMeasure Q] [IsFiniteKernel P] :
    IsFiniteKernel (posteriorPredictiveKernel Q P) := by
  unfold posteriorPredictiveKernel; infer_instance
instance (Q : Measure Θ) (P : Kernel Θ Ω) [StandardBorelSpace Θ] [Nonempty Θ]
    [IsFiniteMeasure Q] [IsMarkovKernel P] :
    IsMarkovKernel (posteriorPredictiveKernel Q P) := by
  unfold posteriorPredictiveKernel; infer_instance

/-- Evaluation of `priorPredictive` on a measurable event $A \subseteq \Omega$. -/
theorem priorPredictive_apply (Q : Measure Θ) (P : Kernel Θ Ω)
    {A : Set Ω} (hA : MeasurableSet A) :
    priorPredictive Q P A = ∫⁻ θ, P θ A ∂Q := Measure.bind_apply hA P.aemeasurable

/-- Real-valued evaluation of `priorPredictive` on a measurable event $A \subseteq \Omega$. -/
theorem priorPredictive_real_apply (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteKernel P] {A : Set Ω} (hA : MeasurableSet A) :
    (priorPredictive Q P).real A = ∫ θ, (P θ).real A ∂Q := comp_measure_real_apply Q P hA

/-- Rectangle formula $\Pi(A \times T) = \int_T P_\theta(A)\,\mathrm{d}Q(\theta)$. -/
theorem jointSampleParam_prod (Q : Measure Θ) (P : Kernel Θ Ω) [IsFiniteMeasure Q]
    [IsFiniteKernel P] {A : Set Ω} {T : Set Θ} (hA : MeasurableSet A) (hT : MeasurableSet T) :
    jointSampleParam Q P (A ×ˢ T) = ∫⁻ θ in T, P θ A ∂Q := by
  rw [jointSampleParam, Measure.map_apply measurable_swap (hA.prod hT),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hT hA]

/-- Real-valued rectangle formula for `jointSampleParam`. -/
theorem jointSampleParam_real_prod (Q : Measure Θ) (P : Kernel Θ Ω) [IsFiniteMeasure Q]
    [IsFiniteKernel P] {A : Set Ω} {T : Set Θ} (hA : MeasurableSet A) (hT : MeasurableSet T) :
    (jointSampleParam Q P).real (A ×ˢ T) = ∫ θ in T, (P θ).real A ∂Q := by
  simp_rw [measureReal_def, jointSampleParam_prod Q P hA hT]
  exact (integral_toReal (P.measurable_coe hA).aemeasurable
    (ae_of_all _ fun θ ↦ measure_lt_top (P θ) A)).symm

/-- First marginal of `jointSampleParam` recovers `priorPredictive Q P`. -/
@[simp, grind =] theorem map_fst_jointSampleParam (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsFiniteKernel P] :
    (jointSampleParam Q P).map Prod.fst = priorPredictive Q P := by
  rw [jointSampleParam, Measure.map_map measurable_fst measurable_swap]
  exact Measure.snd_compProd Q P

/-- Second marginal of `jointSampleParam` recovers the prior measure $Q$. -/
@[simp, grind =] theorem map_snd_jointSampleParam (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsMarkovKernel P] : (jointSampleParam Q P).map Prod.snd = Q := by
  rw [jointSampleParam, Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd Q P

/-- Posterior disintegration of `jointSampleParam` into `priorPredictive Q P` and `P†Q`. -/
theorem jointSampleParam_eq_compProd_posterior (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P] :
    jointSampleParam Q P = priorPredictive Q P ⊗ₘ (P†Q) :=
  (compProd_posterior_eq_map_swap (κ := P) (μ := Q)).symm

/-- Rectangle disintegration via the posterior kernel `P†Q`. -/
theorem jointSampleParam_prod_eq_posterior (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    {A : Set Ω} {T : Set Θ} (hA : MeasurableSet A) (hT : MeasurableSet T) :
    jointSampleParam Q P (A ×ˢ T) = ∫⁻ ω in A, (P†Q) ω T ∂(priorPredictive Q P) := by
  rw [jointSampleParam_eq_compProd_posterior, Measure.compProd_apply_prod hA hT]

/-- Regular conditional distribution of parameter given sample agrees a.e. with `P†Q`. -/
theorem condDistrib_snd_fst_jointSampleParam (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P] :
    condDistrib Prod.snd Prod.fst (jointSampleParam Q P) =ᵐ[priorPredictive Q P] P†Q := by
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := jointSampleParam Q P)
    measurable_fst.aemeasurable measurable_snd.aemeasurable (κ := P†Q)
    (by rw [Measure.map_id', map_fst_jointSampleParam, jointSampleParam_eq_compProd_posterior])
  rwa [map_fst_jointSampleParam] at hcd

/-- Lebesgue Fubini integration under `jointSampleParam` via $P_\theta$ and $Q$. -/
theorem lintegral_jointSampleParam (Q : Measure Θ) (P : Kernel Θ Ω) [IsFiniteMeasure Q]
    [IsFiniteKernel P] {f : Ω × Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(jointSampleParam Q P) = ∫⁻ θ, ∫⁻ ω, f (ω, θ) ∂(P θ) ∂Q := by
  rw [jointSampleParam, lintegral_map hf measurable_swap]
  exact Measure.lintegral_compProd (f := fun a : Θ × Ω ↦ f a.swap) (hf.comp measurable_swap)

/-- Lebesgue Fubini integration under `jointSampleParam` via posterior disintegration. -/
theorem lintegral_jointSampleParam_posterior (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    {f : Ω × Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(jointSampleParam Q P) =
      ∫⁻ ω, ∫⁻ θ, f (ω, θ) ∂((P†Q) ω) ∂(priorPredictive Q P) := by
  rw [jointSampleParam_eq_compProd_posterior, Measure.lintegral_compProd hf]

/-- Bochner Fubini integration under `jointSampleParam` via $P_\theta$ and $Q$. -/
theorem integral_jointSampleParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (P : Kernel Θ Ω) [IsFiniteMeasure Q] [IsFiniteKernel P]
    {f : Ω × Θ → E} (hf : Integrable f (jointSampleParam Q P)) :
    ∫ p, f p ∂(jointSampleParam Q P) = ∫ θ, ∫ ω, f (ω, θ) ∂(P θ) ∂Q := by
  have hf_swap : Integrable (fun x : Θ × Ω ↦ f x.swap) (Q ⊗ₘ P) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable).mp hf
  rw [jointSampleParam, integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
  exact Measure.integral_compProd hf_swap

/-- Bochner Fubini integration under `jointSampleParam` via posterior disintegration. -/
theorem integral_jointSampleParam_posterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (P : Kernel Θ Ω) [StandardBorelSpace Θ] [Nonempty Θ]
    [IsFiniteMeasure Q] [IsFiniteKernel P]
    {f : Ω × Θ → E} (hf : Integrable f (jointSampleParam Q P)) :
    ∫ p, f p ∂(jointSampleParam Q P) =
      ∫ ω, ∫ θ, f (ω, θ) ∂((P†Q) ω) ∂(priorPredictive Q P) := by
  rw [jointSampleParam_eq_compProd_posterior] at hf ⊢; exact Measure.integral_compProd hf

/-- Measure-level evaluation of `posteriorPredictiveKernel` at $\omega \in \Omega$. -/
@[simp, grind =] theorem posteriorPredictiveKernel_apply (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P] (ω : Ω) :
    posteriorPredictiveKernel Q P ω = ((P†Q) ω).bind P := rfl

/-- Event evaluation of `posteriorPredictiveKernel` at $\omega \in \Omega$ and measurable $A$. -/
theorem posteriorPredictiveKernel_apply' (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    (ω : Ω) {A : Set Ω} (hA : MeasurableSet A) :
    posteriorPredictiveKernel Q P ω A = ∫⁻ θ, P θ A ∂((P†Q) ω) :=
  Kernel.comp_apply' P (P†Q) ω hA

/-- Real-valued event evaluation of `posteriorPredictiveKernel`. -/
theorem posteriorPredictiveKernel_real_apply (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    (ω : Ω) {A : Set Ω} (hA : MeasurableSet A) :
    (posteriorPredictiveKernel Q P ω).real A = ∫ θ, (P θ).real A ∂((P†Q) ω) :=
  kernel_comp_real_apply (P†Q) P ω hA

/-- Composing `posteriorPredictiveKernel` with `priorPredictive` leaves it invariant. -/
@[simp, grind =] theorem posteriorPredictiveKernel_comp_priorPredictive (Q : Measure Θ)
    (P : Kernel Θ Ω) [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    posteriorPredictiveKernel Q P ∘ₘ priorPredictive Q P = priorPredictive Q P := by
  rw [posteriorPredictiveKernel, priorPredictive, ← Measure.comp_assoc, posterior_comp_self]

/-- Lebesgue Fubini integration against `posteriorPredictiveKernel Q P ω`. -/
theorem lintegral_posteriorPredictiveKernel (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    (ω : Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω', f ω' ∂(posteriorPredictiveKernel Q P ω) =
      ∫⁻ θ, ∫⁻ ω', f ω' ∂(P θ) ∂((P†Q) ω) :=
  Kernel.lintegral_comp P (P†Q) ω hf

/-- Bochner Fubini integration against `posteriorPredictiveKernel Q P ω`. -/
theorem integral_posteriorPredictiveKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (P : Kernel Θ Ω) [StandardBorelSpace Θ] [Nonempty Θ]
    [IsFiniteMeasure Q] [IsFiniteKernel P] (ω : Ω)
    {f : Ω → E} (hf : Integrable f (posteriorPredictiveKernel Q P ω)) :
    ∫ ω', f ω' ∂(posteriorPredictiveKernel Q P ω) =
      ∫ θ, ∫ ω', f ω' ∂(P θ) ∂((P†Q) ω) :=
  Kernel.integral_comp hf

/-! ### Posterior density and posterior predictive density (Bayes' theorem) -/

/-- Lebesgue-integral density representation of `priorPredictive` when $P_\theta$ admits a jointly
measurable density $p_\theta(\omega)$ with respect to a $\sigma$-finite measure $\mu$. -/
theorem priorPredictive_eq_withDensity_lintegral (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] (μ : Measure Ω) [SigmaFinite μ]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) :
    priorPredictive Q P = μ.withDensity (fun ω ↦ ∫⁻ θ, ENNReal.ofReal (p θ ω) ∂Q) := by
  ext A hA
  rw [priorPredictive_apply Q P hA, withDensity_apply _ hA]
  calc
    ∫⁻ θ, P θ A ∂Q = ∫⁻ θ, ∫⁻ ω in A, ENNReal.ofReal (p θ ω) ∂μ ∂Q :=
      lintegral_congr fun θ ↦ by rw [hP θ, withDensity_apply _ hA]
    _ = ∫⁻ ω in A, ∫⁻ θ, ENNReal.ofReal (p θ ω) ∂Q ∂μ :=
      lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hp_meas).aemeasurable

private theorem ae_mu_lintegral_density_lt_top (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsFiniteKernel P] (μ : Measure Ω) [SigmaFinite μ]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) :
    ∀ᵐ ω ∂μ, ∫⁻ θ, ENNReal.ofReal (p θ ω) ∂Q < ⊤ := by
  refine ae_lt_top ((ENNReal.measurable_ofReal.comp hp_meas).lintegral_prod_left') ?_
  have huniv := congr_arg (fun ν : Measure Ω ↦ ν Set.univ)
    (priorPredictive_eq_withDensity_lintegral Q P μ hp_meas hP)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [← huniv]
  exact measure_ne_top (priorPredictive Q P) Set.univ

private theorem ae_mu_integrable_and_ofReal_integral_density (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsFiniteKernel P] (μ : Measure Ω) [SigmaFinite μ]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ ω, 0 ≤ p θ ω)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) :
    ∀ᵐ ω ∂μ, Integrable (fun θ ↦ p θ ω) Q ∧
      ENNReal.ofReal (∫ θ, p θ ω ∂Q) = ∫⁻ θ, ENNReal.ofReal (p θ ω) ∂Q := by
  filter_upwards [ae_mu_lintegral_density_lt_top Q P μ hp_meas hP] with ω hlt
  have hθ_meas : Measurable fun θ ↦ p θ ω :=
    hp_meas.comp (measurable_id.prodMk measurable_const)
  have hint : Integrable (fun θ ↦ p θ ω) Q :=
    ⟨hθ_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all Q fun θ ↦ hp_nonneg θ ω)).mpr hlt⟩
  exact ⟨hint, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all Q fun θ ↦ hp_nonneg θ ω)⟩

/-- Bochner-integral density representation of `priorPredictive` with respect to $\mu$. -/
theorem priorPredictive_eq_withDensity (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsFiniteKernel P] (μ : Measure Ω) [SigmaFinite μ]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ ω, 0 ≤ p θ ω)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) :
    priorPredictive Q P = μ.withDensity (fun ω ↦ ENNReal.ofReal (∫ θ, p θ ω ∂Q)) := by
  rw [priorPredictive_eq_withDensity_lintegral Q P μ hp_meas hP]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_mu_integrable_and_ofReal_integral_density Q P μ hp_meas hp_nonneg hP]
    with ω hω using hω.2.symm

/-- For `(priorPredictive Q P)`-a.e. $\omega$, $\theta \mapsto p_\theta(\omega)$ is $Q$-integrable
and $\int_\Theta p_\theta(\omega)\,\mathrm{d}Q(\theta) > 0$. -/
theorem ae_priorPredictive_pos_integral_density (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsFiniteKernel P] (μ : Measure Ω) [SigmaFinite μ]
    {p : Θ → Ω → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ ω, 0 ≤ p θ ω)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) :
    ∀ᵐ ω ∂(priorPredictive Q P),
      Integrable (fun θ ↦ p θ ω) Q ∧ 0 < ∫ θ, p θ ω ∂Q := by
  let m : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ θ, ENNReal.ofReal (p θ ω) ∂Q
  have hm_meas : Measurable m :=
    (ENNReal.measurable_ofReal.comp hp_meas).lintegral_prod_left'
  have h_eq : priorPredictive Q P = μ.withDensity m :=
    priorPredictive_eq_withDensity_lintegral Q P μ hp_meas hP
  have hac : priorPredictive Q P ≪ μ := h_eq ▸ withDensity_absolutelyContinuous μ m
  have hm_ne_zero : ∀ᵐ ω ∂(priorPredictive Q P), m ω ≠ 0 := by
    rw [ae_iff]
    have hZ : MeasurableSet {ω : Ω | ¬ m ω ≠ 0} := by
      have h0 : {ω : Ω | ¬ m ω ≠ 0} = m ⁻¹' {0} := by ext ω; simp
      exact h0 ▸ hm_meas (measurableSet_singleton 0)
    rw [h_eq, withDensity_apply _ hZ]
    exact (setLIntegral_eq_zero_iff hZ hm_meas).mpr (ae_of_all μ fun _ hω ↦ not_not.mp hω)
  filter_upwards [hac.ae_le (ae_mu_integrable_and_ofReal_integral_density Q P μ hp_meas hp_nonneg
    hP), hm_ne_zero] with ω ⟨hint, hofReal⟩ hne
  refine ⟨hint, ?_⟩
  by_contra hle
  push Not at hle
  exact hne (hofReal.symm.trans (ENNReal.ofReal_of_nonpos hle))

/-- Bayes' theorem for the posterior $Q$-density: for `(priorPredictive Q P)`-almost every $\omega$,
$(P^\dagger Q)_\omega = Q.\mathrm{withDensity}(\theta \mapsto p_\theta(\omega) /
\int_\Theta p_{\theta'}(\omega)\,\mathrm{d}Q(\theta'))$. -/
theorem posterior_ae_eq_withDensity (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    (μ : Measure Ω) [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ ω, 0 ≤ p θ ω)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) :
    ∀ᵐ ω ∂(priorPredictive Q P),
      (P†Q) ω = Q.withDensity (fun θ ↦ ENNReal.ofReal (p θ ω / ∫ θ', p θ' ω ∂Q)) := by
  classical
  let m : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ θ', ENNReal.ofReal (p θ' ω) ∂Q
  have hm_meas : Measurable m :=
    (ENNReal.measurable_ofReal.comp hp_meas).lintegral_prod_left'
  have hbad : MeasurableSet {ω : Ω | m ω = 0 ∨ m ω = ⊤} :=
    (hm_meas (measurableSet_singleton 0)).union (hm_meas (measurableSet_singleton ⊤))
  let g : Ω → Θ → ℝ≥0∞ := fun ω θ ↦
    if m ω = 0 ∨ m ω = ⊤ then 0 else ENNReal.ofReal (p θ ω) * (m ω)⁻¹
  have hg_meas : Measurable (Function.uncurry g) :=
    Measurable.ite (hbad.preimage measurable_fst) measurable_const
      ((ENNReal.measurable_ofReal.comp (hp_meas.comp measurable_swap)).mul
        ((hm_meas.comp measurable_fst).inv))
  let η : Kernel Ω Θ := (Kernel.const Ω Q).withDensity g
  have hη_univ : ∀ ω, η ω Set.univ ≤ 1 := by
    intro ω
    rw [Kernel.withDensity_apply (Kernel.const Ω Q) hg_meas, Kernel.const_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    by_cases hω : m ω = 0 ∨ m ω = ⊤
    · have hg0 : (fun θ ↦ g ω θ) = 0 := funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hω h
      simp [hg0]
    · have hpω : Measurable fun θ ↦ ENNReal.ofReal (p θ ω) :=
        ENNReal.measurable_ofReal.comp (hp_meas.comp (measurable_id.prodMk measurable_const))
      have hg1 : (fun θ ↦ g ω θ) = fun θ ↦ ENNReal.ofReal (p θ ω) * (m ω)⁻¹ :=
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hω
      push Not at hω
      rw [hg1, lintegral_mul_const _ hpω]
      exact le_of_eq (ENNReal.mul_inv_cancel hω.1 hω.2)
  have : IsFiniteKernel η := ⟨⟨1, ENNReal.one_lt_top, hη_univ⟩⟩
  have hcomp : (P ∘ₘ Q) ⊗ₘ η = (Q ⊗ₘ P).map Prod.swap := by
    refine Measure.ext_prod fun {A} {T} hA hT ↦ ?_
    rw [Measure.compProd_apply_prod hA hT, Measure.map_apply measurable_swap (hA.prod hT),
      Set.preimage_swap_prod, Measure.compProd_apply_prod hT hA]
    have hPQ_eq : P ∘ₘ Q = μ.withDensity m :=
      priorPredictive_eq_withDensity_lintegral Q P μ hp_meas hP
    rw [hPQ_eq, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul _ hm_meas (η.measurable_coe hT)]
    have h_ae_eq : ∀ᵐ ω ∂(μ.restrict A),
        (m * fun a ↦ η a T) ω = ∫⁻ θ in T, ENNReal.ofReal (p θ ω) ∂Q := by
      filter_upwards [ae_restrict_of_ae (ae_mu_lintegral_density_lt_top Q P μ hp_meas hP)]
        with ω hlt
      dsimp only [Pi.mul_apply]
      rw [Kernel.withDensity_apply (Kernel.const Ω Q) hg_meas, Kernel.const_apply,
        withDensity_apply _ hT]
      by_cases hm0 : m ω = 0
      · have hT0 : ∫⁻ θ in T, ENNReal.ofReal (p θ ω) ∂Q = 0 :=
          nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral T _).trans_eq hm0)
        simp [hm0, hT0]
      · have hnot : ¬ (m ω = 0 ∨ m ω = ⊤) := not_or.mpr ⟨hm0, hlt.ne⟩
        have hgω : (fun θ ↦ g ω θ) = fun θ ↦ ENNReal.ofReal (p θ ω) * (m ω)⁻¹ :=
          funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        have hpω : Measurable fun θ ↦ ENNReal.ofReal (p θ ω) :=
          ENNReal.measurable_ofReal.comp (hp_meas.comp (measurable_id.prodMk measurable_const))
        rw [hgω, lintegral_mul_const _ hpω, ← mul_assoc, mul_comm (m ω), mul_assoc,
          ENNReal.mul_inv_cancel hm0 hlt.ne, mul_one]
    rw [lintegral_congr_ae h_ae_eq,
      lintegral_lintegral_swap (f := fun ω θ ↦ ENNReal.ofReal (p θ ω))
        (ENNReal.measurable_ofReal.comp (hp_meas.comp measurable_swap)).aemeasurable]
    exact lintegral_congr fun θ ↦ by rw [hP θ, withDensity_apply _ hA]
  have hpost : η =ᵐ[priorPredictive Q P] P†Q := ae_eq_posterior_of_compProd_eq hcomp
  have hac : priorPredictive Q P ≪ μ :=
    (priorPredictive_eq_withDensity_lintegral Q P μ hp_meas hP) ▸
      withDensity_absolutelyContinuous μ m
  filter_upwards [hpost, ae_priorPredictive_pos_integral_density Q P μ hp_meas hp_nonneg hP,
    hac.ae_le (ae_mu_integrable_and_ofReal_integral_density Q P μ hp_meas hp_nonneg hP)]
    with ω hω ⟨_, hpos⟩ ⟨_, hofReal⟩
  rw [← hω, Kernel.withDensity_apply (Kernel.const Ω Q) hg_meas, Kernel.const_apply]
  have hm_eq : m ω = ENNReal.ofReal (∫ θ', p θ' ω ∂Q) := hofReal.symm
  have hnot : ¬ (m ω = 0 ∨ m ω = ⊤) :=
    not_or.mpr ⟨hm_eq ▸ (ENNReal.ofReal_pos.mpr hpos).ne', hm_eq ▸ ENNReal.ofReal_ne_top⟩
  congr 1; ext θ; dsimp only [g]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hm_eq, ← div_eq_mul_inv,
    ENNReal.ofReal_div_of_pos hpos]

/-- Exact $\mu$-density representation of `posteriorPredictiveKernel Q P ω` at every $\omega$. -/
theorem posteriorPredictiveKernel_eq_withDensity (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    (μ : Measure Ω) [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ ω, 0 ≤ p θ ω)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) (ω : Ω) :
    posteriorPredictiveKernel Q P ω =
      μ.withDensity (fun ω' ↦ ENNReal.ofReal (∫ θ, p θ ω' ∂((P†Q) ω))) :=
  priorPredictive_eq_withDensity ((P†Q) ω) P μ hp_meas hp_nonneg hP

/-- Posterior predictive $\mu$-density formula via the Bayes posterior $Q$-density for
`(priorPredictive Q P)`-almost every $\omega$. -/
theorem posteriorPredictiveKernel_ae_eq_withDensity (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsFiniteKernel P]
    (μ : Measure Ω) [SigmaFinite μ] {p : Θ → Ω → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ ω, 0 ≤ p θ ω)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω))) :
    ∀ᵐ ω ∂(priorPredictive Q P),
      (∀ ω', ∫ θ, p θ ω' ∂((P†Q) ω) =
        ∫ θ, p θ ω' * (p θ ω / ∫ θ'', p θ'' ω ∂Q) ∂Q) ∧
      posteriorPredictiveKernel Q P ω =
        μ.withDensity (fun ω' ↦
          ENNReal.ofReal (∫ θ, p θ ω' * (p θ ω / ∫ θ'', p θ'' ω ∂Q) ∂Q)) := by
  filter_upwards [posterior_ae_eq_withDensity Q P μ hp_meas hp_nonneg hP,
    ae_priorPredictive_pos_integral_density Q P μ hp_meas hp_nonneg hP] with ω hpost ⟨_, hpos⟩
  have hr_meas : Measurable fun θ ↦ ENNReal.ofReal (p θ ω / ∫ θ'', p θ'' ω ∂Q) :=
    ENNReal.measurable_ofReal.comp
      ((hp_meas.comp (measurable_id.prodMk measurable_const)).div measurable_const)
  have hpt : ∀ ω', ∫ θ, p θ ω' ∂((P†Q) ω) =
      ∫ θ, p θ ω' * (p θ ω / ∫ θ'', p θ'' ω ∂Q) ∂Q := fun ω' ↦ by
    rw [hpost, integral_withDensity_eq_integral_toReal_smul hr_meas
      (ae_of_all Q fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all Q fun θ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (hp_nonneg θ ω) hpos.le), smul_eq_mul, mul_comm]
  refine ⟨hpt, ?_⟩
  rw [posteriorPredictiveKernel_eq_withDensity Q P μ hp_meas hp_nonneg hP ω]
  simp_rw [hpt]

/-! ### Posterior predictive mean and squared-error Bayes optimality -/

/-- For an integrable statistic $X$ on `priorPredictive Q P`, the posterior predictive expectation
equals the posterior expectation of $\theta \mapsto \int X\,\mathrm{d}P_\theta$ a.e. -/
theorem ae_integral_posteriorPredictiveKernel_eq (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {X : Ω → ℝ} (hX : Integrable X (priorPredictive Q P)) :
    ∀ᵐ ω ∂(priorPredictive Q P),
      ∫ ω', X ω' ∂(posteriorPredictiveKernel Q P ω) =
        ∫ θ, (∫ ω', X ω' ∂(P θ)) ∂((P†Q) ω) := by
  have hcomp : Integrable X (posteriorPredictiveKernel Q P ∘ₘ priorPredictive Q P) := by
    rwa [posteriorPredictiveKernel_comp_priorPredictive]
  filter_upwards [Measure.ae_integrable_of_integrable_comp hcomp] with ω hω
  exact integral_posteriorPredictiveKernel Q P ω hω

/-- Posterior mean squared-error Bayes optimality: for any measurable $g \in L^2(Q)$, the posterior
mean minimizes the expected squared error on `jointSampleParam Q P` among all $L^2(\beta_Q^*)$
estimators $\delta : \Omega \to \mathbb{R}$. -/
theorem posteriorMean_sq_error_le (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {g : Θ → ℝ} (hg_meas : Measurable g) (hg_lp : MemLp g 2 Q)
    {δ : Ω → ℝ} (hδ_meas : AEStronglyMeasurable δ (priorPredictive Q P))
    (hδ_lp : MemLp δ 2 (priorPredictive Q P)) :
    ∫ p, (∫ θ, g θ ∂((P†Q) p.1) - g p.2) ^ 2 ∂(jointSampleParam Q P) ≤
      ∫ p, (δ p.1 - g p.2) ^ 2 ∂(jointSampleParam Q P) := by
  have hm₁ : MeasurableSpace.comap (Prod.fst : Ω × Θ → Ω) ‹MeasurableSpace Ω› ≤
      (Prod.instMeasurableSpace : MeasurableSpace (Ω × Θ)) := measurable_fst.comap_le
  have hg_joint_lp : MemLp (fun p : Ω × Θ ↦ g p.2) 2 (jointSampleParam Q P) := by
    have hmap : MemLp g 2 ((jointSampleParam Q P).map Prod.snd) := by rwa [map_snd_jointSampleParam]
    exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable measurable_snd.aemeasurable).mp hmap
  have hδ_ae' : AEStronglyMeasurable δ ((jointSampleParam Q P).map Prod.fst) := by
    rwa [map_fst_jointSampleParam]
  have hδ_joint_lp : MemLp (fun p : Ω × Θ ↦ δ p.1) 2 (jointSampleParam Q P) := by
    have hmap : MemLp δ 2 ((jointSampleParam Q P).map Prod.fst) := by rwa [map_fst_jointSampleParam]
    exact (memLp_map_measure_iff hδ_ae' measurable_fst.aemeasurable).mp hmap
  have hδ_comap : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst ‹MeasurableSpace Ω›]
      (fun p : Ω × Θ ↦ δ p.1) (jointSampleParam Q P) :=
    hδ_ae'.comp_ae_measurable' measurable_fst.aemeasurable
  have hcond_cd := condExp_ae_eq_integral_condDistrib (μ := jointSampleParam Q P)
    measurable_fst measurable_snd.aemeasurable hg_meas.stronglyMeasurable
    (hg_joint_lp.integrable one_le_two)
  have hpost_ae : ∀ᵐ p ∂(jointSampleParam Q P),
      condDistrib Prod.snd Prod.fst (jointSampleParam Q P) p.1 = (P†Q) p.1 := by
    refine ae_of_ae_map (p := fun ω ↦
      condDistrib Prod.snd Prod.fst (jointSampleParam Q P) ω = (P†Q) ω)
      measurable_fst.aemeasurable ?_
    rw [map_fst_jointSampleParam]; exact condDistrib_snd_fst_jointSampleParam Q P
  have hcond_post : (jointSampleParam Q P)[fun p : Ω × Θ ↦ g p.2 |
        MeasurableSpace.comap Prod.fst ‹MeasurableSpace Ω›] =ᵐ[jointSampleParam Q P]
      fun p : Ω × Θ ↦ ∫ θ, g θ ∂((P†Q) p.1) := by
    filter_upwards [hcond_cd, hpost_ae] with p hp hpost_p using hp.trans (by rw [hpost_p])
  have hopt := ProbabilityTheory.integral_sub_condExp_sq_le hm₁ hg_joint_lp hδ_comap hδ_joint_lp
  have hlhs : ∫ p, (∫ θ, g θ ∂((P†Q) p.1) - g p.2) ^ 2 ∂(jointSampleParam Q P) =
      ∫ p, (g p.2 - (jointSampleParam Q P)[fun q : Ω × Θ ↦ g q.2 |
        MeasurableSpace.comap Prod.fst ‹MeasurableSpace Ω›] p) ^ 2 ∂(jointSampleParam Q P) := by
    refine integral_congr_ae ?_; filter_upwards [hcond_post] with p hp; rw [hp, sub_sq_comm]
  have hrhs : ∫ p, (δ p.1 - g p.2) ^ 2 ∂(jointSampleParam Q P) =
      ∫ p, (g p.2 - δ p.1) ^ 2 ∂(jointSampleParam Q P) :=
    integral_congr_ae (ae_of_all _ fun p ↦ sub_sq_comm (δ p.1) (g p.2))
  rw [hlhs, hrhs]; exact hopt

/-- Squared-error Bayes optimality of the posterior predictive mean $\omega \mapsto
\int_{\Omega} X(\omega')\,\mathrm{d}(P_\omega^*)^P(\omega')$ for estimating $\theta \mapsto
\int_\Omega X(\omega')\,\mathrm{d}P_\theta(\omega')$. -/
theorem posteriorPredictiveMean_sq_error_le (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_lp : MemLp X 2 (priorPredictive Q P))
    {δ : Ω → ℝ} (hδ_meas : AEStronglyMeasurable δ (priorPredictive Q P))
    (hδ_lp : MemLp δ 2 (priorPredictive Q P)) :
    ∫ p, (∫ ω', X ω' ∂(posteriorPredictiveKernel Q P p.1) - ∫ ω', X ω' ∂(P p.2)) ^ 2
        ∂(jointSampleParam Q P) ≤
      ∫ p, (δ p.1 - ∫ ω', X ω' ∂(P p.2)) ^ 2 ∂(jointSampleParam Q P) := by
  let g : Θ → ℝ := fun θ ↦ ∫ ω', X ω' ∂(P θ)
  have hg_meas : Measurable g := hX_meas.stronglyMeasurable.integral_kernel.measurable
  have hX_sq_int : Integrable (fun ω' ↦ X ω' ^ 2) (priorPredictive Q P) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hX_lp.integrable_norm_pow two_ne_zero
  have hX_sq_comp := (Measure.integrable_comp_iff
    (hX_meas.pow_const 2).aestronglyMeasurable).mp hX_sq_int
  have hg_sq_int : Integrable (fun θ ↦ g θ ^ 2) Q := by
    refine Integrable.mono' hX_sq_comp.2 (hg_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hX_sq_comp.1] with θ hθ_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hθ_int : Integrable X (P θ) :=
      ((memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable).mpr hθ_sq).integrable one_le_two
    have hnonneg : 0 ≤ ∫ ω', (X ω' - g θ) ^ 2 ∂(P θ) := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω', (X ω' - g θ) ^ 2 ∂(P θ) = ∫ ω', X ω' ^ 2 ∂(P θ) - g θ ^ 2 := by
      have hlin := hθ_int.const_mul (2 * g θ)
      have hdiff := hθ_sq.sub hlin
      calc
        ∫ ω', (X ω' - g θ) ^ 2 ∂(P θ)
          = ∫ ω', ((X ω' ^ 2 - (2 * g θ) * X ω') + g θ ^ 2) ∂(P θ) :=
            integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
        _ = ∫ ω', (X ω' ^ 2 - (2 * g θ) * X ω') ∂(P θ) + ∫ _, g θ ^ 2 ∂(P θ) :=
            integral_add hdiff (integrable_const _)
        _ = (∫ ω', X ω' ^ 2 ∂(P θ) - ∫ ω', (2 * g θ) * X ω' ∂(P θ)) + g θ ^ 2 := by
            rw [integral_sub hθ_sq hlin, MeasureTheory.integral_const, probReal_univ, one_smul]
        _ = ∫ ω', X ω' ^ 2 ∂(P θ) - g θ ^ 2 := by
            rw [integral_const_mul]; change _ - 2 * g θ * g θ + _ = _; ring
    have hle : g θ ^ 2 ≤ ∫ ω', X ω' ^ 2 ∂(P θ) := by linarith
    exact hle.trans_eq
      (integral_congr_ae (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm))
  have hg_lp : MemLp g 2 Q :=
    (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hg_sq_int
  have hae_eq : ∀ᵐ p ∂(jointSampleParam Q P),
      ∫ ω', X ω' ∂(posteriorPredictiveKernel Q P p.1) = ∫ θ, g θ ∂((P†Q) p.1) := by
    refine ae_of_ae_map (p := fun ω ↦
      ∫ ω', X ω' ∂(posteriorPredictiveKernel Q P ω) = ∫ θ, g θ ∂((P†Q) ω))
      measurable_fst.aemeasurable ?_
    rw [map_fst_jointSampleParam]
    exact ae_integral_posteriorPredictiveKernel_eq Q P (hX_lp.integrable one_le_two)
  have hlhs : ∫ p, (∫ ω', X ω' ∂(posteriorPredictiveKernel Q P p.1) - g p.2) ^ 2
        ∂(jointSampleParam Q P) =
      ∫ p, (∫ θ, g θ ∂((P†Q) p.1) - g p.2) ^ 2 ∂(jointSampleParam Q P) := by
    refine integral_congr_ae ?_; filter_upwards [hae_eq] with p hp; rw [hp]
  rw [hlhs]; exact posteriorMean_sq_error_le Q P hg_meas hg_lp hδ_meas hδ_lp

private lemma prob_measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A : Set α) : μ.real A ≤ 1 := by
  simpa only [probReal_univ] using measureReal_mono (Set.subset_univ A) (measure_ne_top μ Set.univ)

/-- Eventwise squared-error Bayes optimality of `posteriorPredictiveKernel`: for every measurable
event $A \subseteq \Omega$ and every Markov kernel $M : \mathrm{Kernel}\,\Omega\,\Omega$, the
posterior predictive probability minimizes expected squared error under `jointSampleParam Q P`. -/
theorem posteriorPredictiveKernel_event_sq_error_le (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (M : Kernel Ω Ω) [IsMarkovKernel M] {A : Set Ω} (hA : MeasurableSet A) :
    ∫ p, ((posteriorPredictiveKernel Q P p.1).real A - (P p.2).real A) ^ 2
        ∂(jointSampleParam Q P) ≤
      ∫ p, ((M p.1).real A - (P p.2).real A) ^ 2 ∂(jointSampleParam Q P) := by
  have hg_meas : Measurable fun θ ↦ (P θ).real A := (P.measurable_coe hA).ennreal_toReal
  have hg_lp : MemLp (fun θ ↦ (P θ).real A) 2 Q := by
    refine MemLp.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all Q fun θ ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_measureReal_le_one (P θ) A
  have hδ_meas : Measurable fun ω ↦ (M ω).real A := (M.measurable_coe hA).ennreal_toReal
  have hδ_lp : MemLp (fun ω ↦ (M ω).real A) 2 (priorPredictive Q P) := by
    refine MemLp.of_bound hδ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_measureReal_le_one (M ω) A
  have hopt := posteriorMean_sq_error_le Q P hg_meas hg_lp hδ_meas.aestronglyMeasurable hδ_lp
  simpa only [posteriorPredictiveKernel_real_apply Q P _ hA] using hopt

/-- Supremum-outside-expectation squared-error Bayes optimality of `posteriorPredictiveKernel`
across all measurable events $A \subseteq \Omega$. -/
theorem iSup_posteriorPredictiveKernel_event_sq_error_le (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsProbabilityMeasure Q] [IsMarkovKernel P]
    (M : Kernel Ω Ω) [IsMarkovKernel M] :
    (⨆ (A : Set Ω) (_ : MeasurableSet A),
      ∫ p, ((posteriorPredictiveKernel Q P p.1).real A - (P p.2).real A) ^ 2
        ∂(jointSampleParam Q P)) ≤
    (⨆ (A : Set Ω) (_ : MeasurableSet A),
      ∫ p, ((M p.1).real A - (P p.2).real A) ^ 2 ∂(jointSampleParam Q P)) := by
  have hbdd : BddAbove (Set.range fun A : Set Ω ↦ ⨆ (_ : MeasurableSet A),
      ∫ p, ((M p.1).real A - (P p.2).real A) ^ 2 ∂(jointSampleParam Q P)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨A, rfl⟩
    by_cases hA : MeasurableSet A
    · have : Nonempty (MeasurableSet A) := ⟨hA⟩
      refine ciSup_le fun _ ↦ ?_
      have hpt : ∀ p : Ω × Θ, ((M p.1).real A - (P p.2).real A) ^ 2 ≤ 1 := fun p ↦ by
        nlinarith [measureReal_nonneg (μ := M p.1) (s := A), prob_measureReal_le_one (M p.1) A,
          measureReal_nonneg (μ := P p.2) (s := A), prob_measureReal_le_one (P p.2) A]
      calc
        ∫ p, ((M p.1).real A - (P p.2).real A) ^ 2 ∂(jointSampleParam Q P)
          ≤ ∫ _, (1 : ℝ) ∂(jointSampleParam Q P) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
              (ae_of_all _ hpt)
        _ = 1 := by simp
    · have : IsEmpty (MeasurableSet A) := ⟨hA⟩
      dsimp only; rw [Real.iSup_of_isEmpty]; exact zero_le_one
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · have : Nonempty (MeasurableSet A) := ⟨hA⟩
    refine ciSup_le fun _ ↦ le_ciSup_of_le hbdd A ?_
    have hbdd' : BddAbove (Set.range fun _ : MeasurableSet A ↦
        ∫ p, ((M p.1).real A - (P p.2).real A) ^ 2 ∂(jointSampleParam Q P)) :=
      ⟨∫ p, ((M p.1).real A - (P p.2).real A) ^ 2 ∂(jointSampleParam Q P),
        by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    exact le_ciSup_of_le hbdd' hA (posteriorPredictiveKernel_event_sq_error_le Q P M hA)
  · have : IsEmpty (MeasurableSet A) := ⟨hA⟩
    rw [Real.iSup_of_isEmpty]
    refine le_ciSup_of_le hbdd ∅ ?_
    have hbdd' : BddAbove (Set.range fun _ : MeasurableSet (∅ : Set Ω) ↦
        ∫ p, ((M p.1).real ∅ - (P p.2).real ∅) ^ 2 ∂(jointSampleParam Q P)) :=
      ⟨∫ p, ((M p.1).real ∅ - (P p.2).real ∅) ^ 2 ∂(jointSampleParam Q P),
        by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    exact le_ciSup_of_le hbdd' MeasurableSet.empty (integral_nonneg fun _ ↦ sq_nonneg _)

end BayesianExperiment

/-! ### Image experiment of $(X_1, X_2)$ -/

section PairImageExperiment

variable {Ω Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [MeasurableSpace Θ]

/-- Image sampling kernel $R_\theta = P_\theta^{(X_1, X_2)}$ of two measurable statistics. -/
noncomputable def pairImageKernel (P : Kernel Θ Ω) (X₁ : Ω → Ω₁) (X₂ : Ω → Ω₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) : Kernel Θ (Ω₁ × Ω₂) :=
  Kernel.deterministic (fun ω ↦ (X₁ ω, X₂ ω)) (hX₁.prodMk hX₂) ∘ₖ P

/-- Characterization of `pairImageKernel` as `P.map (fun ω ↦ (X₁ ω, X₂ ω))`. -/
@[grind =] theorem pairImageKernel_def (P : Kernel Θ Ω) (X₁ : Ω → Ω₁) (X₂ : Ω → Ω₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    pairImageKernel P X₁ X₂ hX₁ hX₂ = P.map (fun ω ↦ (X₁ ω, X₂ ω)) :=
  Kernel.deterministic_comp_eq_map (hX₁.prodMk hX₂) P

/-- Evaluation of `pairImageKernel` at $\theta \in \Theta$. -/
@[simp, grind =] theorem pairImageKernel_apply (P : Kernel Θ Ω) (X₁ : Ω → Ω₁) (X₂ : Ω → Ω₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    pairImageKernel P X₁ X₂ hX₁ hX₂ θ = (P θ).map (fun ω ↦ (X₁ ω, X₂ ω)) := by
  rw [pairImageKernel_def, Kernel.map_apply _ (hX₁.prodMk hX₂)]

instance (P : Kernel Θ Ω) [IsFiniteKernel P] (X₁ : Ω → Ω₁) (X₂ : Ω → Ω₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    IsFiniteKernel (pairImageKernel P X₁ X₂ hX₁ hX₂) := by unfold pairImageKernel; infer_instance
instance (P : Kernel Θ Ω) [IsMarkovKernel P] (X₁ : Ω → Ω₁) (X₂ : Ω → Ω₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    IsMarkovKernel (pairImageKernel P X₁ X₂ hX₁ hX₂) := by unfold pairImageKernel; infer_instance

/-- First marginal identity $P_\theta^{X_1} = R_\theta^{p_1}$ for `pairImageKernel`. -/
theorem map_X₁_eq_map_fst_pairImageKernel (P : Kernel Θ Ω) (X₁ : Ω → Ω₁) (X₂ : Ω → Ω₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    (P θ).map X₁ = (pairImageKernel P X₁ X₂ hX₁ hX₂ θ).map Prod.fst := by
  rw [pairImageKernel_apply, Measure.map_map measurable_fst (hX₁.prodMk hX₂)]; rfl

/-- Regular conditional distribution identity $P_\theta^{X_2 \mid X_1} = R_\theta^{p_2 \mid p_1}$
for `(P θ).map X₁`-almost every $x_1$. -/
theorem condDistrib_eq_ae_pairImageKernel [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (P : Kernel Θ Ω) [IsMarkovKernel P] (X₁ : Ω → Ω₁) (X₂ : Ω → Ω₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    condDistrib X₂ X₁ (P θ) =ᵐ[(P θ).map X₁]
      condDistrib Prod.snd Prod.fst (pairImageKernel P X₁ X₂ hX₁ hX₂ θ) := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hX₁.aemeasurable hX₂.aemeasurable ?_
  rw [← pairImageKernel_apply P X₁ X₂ hX₁ hX₂ θ,
    map_X₁_eq_map_fst_pairImageKernel P X₁ X₂ hX₁ hX₂ θ]
  have hid : (fun x : Ω₁ × Ω₂ ↦ (x.1, x.2)) = id := rfl
  rw [compProd_map_condDistrib (μ := pairImageKernel P X₁ X₂ hX₁ hX₂ θ)
    measurable_fst.aemeasurable measurable_snd.aemeasurable, hid, Measure.map_id]

/-- Fiberwise conditional expectation identity for real-valued $X_2$ and `pairImageKernel`. -/
theorem integral_condDistrib_eq_ae_pairImageKernel (P : Kernel Θ Ω) [IsMarkovKernel P]
    (X₁ : Ω → Ω₁) (X₂ : Ω → ℝ) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    ∀ᵐ x₁ ∂((P θ).map X₁),
      ∫ x₂, x₂ ∂(condDistrib X₂ X₁ (P θ) x₁) =
        ∫ x₂, x₂ ∂(condDistrib Prod.snd Prod.fst (pairImageKernel P X₁ X₂ hX₁ hX₂ θ) x₁) := by
  filter_upwards [condDistrib_eq_ae_pairImageKernel P X₁ X₂ hX₁ hX₂ θ] with x₁ hx₁ using by rw [hx₁]

/-- Conditional expectation identity $E_{P_\theta}(X_2 \mid X_1) = E_{R_\theta}(p_2 \mid p_1 = X_1)$
for an integrable real-valued statistic $X_2$. -/
theorem condExp_eq_ae_pairImageKernel (P : Kernel Θ Ω) [IsMarkovKernel P]
    (X₁ : Ω → Ω₁) (X₂ : Ω → ℝ) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ)
    (hX₂_int : Integrable X₂ (P θ)) :
    (P θ)[X₂ | MeasurableSpace.comap X₁ ‹MeasurableSpace Ω₁›] =ᵐ[P θ]
      fun ω ↦ ∫ x₂, x₂ ∂(condDistrib Prod.snd Prod.fst
        (pairImageKernel P X₁ X₂ hX₁ hX₂ θ) (X₁ ω)) := by
  have hcd := condExp_ae_eq_integral_condDistrib' (μ := P θ) hX₁ hX₂_int
  have hae := ae_of_ae_map (p := fun x₁ ↦
      ∫ x₂, x₂ ∂(condDistrib X₂ X₁ (P θ) x₁) =
        ∫ x₂, x₂ ∂(condDistrib Prod.snd Prod.fst (pairImageKernel P X₁ X₂ hX₁ hX₂ θ) x₁))
    hX₁.aemeasurable (integral_condDistrib_eq_ae_pairImageKernel P X₁ X₂ hX₁ hX₂ θ)
  filter_upwards [hcd, hae] with ω hω₁ hω₂ using hω₁.trans hω₂

end PairImageExperiment

/-! ### Sample experiment of index type $I$ -/

section SampleExperiment

variable {Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]

/-- Sampling Markov kernel $R^I : \mathrm{Kernel}\,\Theta\,(I \to \Omega_1 \times \Omega_2)$ of an
$I$-indexed i.i.d. sample from $R_\theta$, unifying $I = \mathrm{Fin}\,n$ and $I = \mathbb{N}$. -/
noncomputable def iidSampleKernel (I : Type*) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    Kernel Θ (I → Ω₁ × Ω₂) where
  toFun θ := Measure.infinitePi fun _ : I ↦ R θ
  measurable' := by
    let rProb : Θ → ProbabilityMeasure (Ω₁ × Ω₂) := fun θ ↦ ⟨R θ, inferInstance⟩
    have hprob : Measurable rProb := fun _ ⟨t, ht, hpre⟩ ↦ hpre ▸ R.measurable ht
    exact TauCeti.MeasureTheory.measurable_infinitePi.comp
      (Measurable.of_eval (f := fun θ (_ : I) ↦ rProb θ) fun _ ↦ hprob)

/-- Unfolding equation for `iidSampleKernel` at $\theta \in \Theta$. -/
@[simp, grind =] theorem iidSampleKernel_apply (I : Type*) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] (θ : Θ) : iidSampleKernel I R θ = Measure.infinitePi fun _ : I ↦ R θ := rfl

instance (I : Type*) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    IsMarkovKernel (iidSampleKernel I R) := ⟨fun θ ↦ by rw [iidSampleKernel_apply]; infer_instance⟩

/-- For `[Fintype I]`, `iidSampleKernel I R θ` equals `Measure.pi (fun _ : I ↦ R θ)`. -/
theorem iidSampleKernel_eq_pi (I : Type*) [Fintype I] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (θ : Θ) : iidSampleKernel I R θ = Measure.pi fun _ : I ↦ R θ := by
  rw [iidSampleKernel_apply, Measure.infinitePi_eq_pi]

/-- Evaluation of `iidSampleKernel I R θ` on a finite product rectangle $\prod_{i \in I} B_i$. -/
theorem iidSampleKernel_univ_pi (I : Type*) [Fintype I] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (θ : Θ) (B : I → Set (Ω₁ × Ω₂)) :
    iidSampleKernel I R θ (Set.univ.pi B) = ∏ i : I, R θ (B i) := by
  rw [iidSampleKernel_eq_pi, Measure.pi_pi]

/-- Restricting `iidSampleKernel ℕ R` to its first $n$ coordinates yields
`iidSampleKernel (Fin n) R`. -/
theorem map_prefix_iidSampleKernel (n : ℕ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    (iidSampleKernel ℕ R).map (fun (x' : ℕ → Ω₁ × Ω₂) (i : Fin n) ↦ x' i) =
      iidSampleKernel (Fin n) R := by
  have hmeas : Measurable fun (x' : ℕ → Ω₁ × Ω₂) (i : Fin n) ↦ x' i :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  ext θ : 1; rw [Kernel.map_apply _ hmeas, iidSampleKernel_apply, iidSampleKernel_eq_pi]
  exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨R θ, inferInstance⟩ n

/-- Evaluating `iidSampleKernel (Fin 1) R` at coordinate `0` recovers $R$. -/
theorem map_eval_zero_iidSampleKernel_fin_one (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    (iidSampleKernel (Fin 1) R).map (fun x' : Fin 1 → Ω₁ × Ω₂ ↦ x' 0) = R := by
  have hmeas : Measurable fun x' : Fin 1 → Ω₁ × Ω₂ ↦ x' 0 := measurable_pi_apply 0
  ext θ s hs; rw [Kernel.map_apply' _ hmeas θ hs, iidSampleKernel_eq_pi]
  have hpre : (fun x' : Fin 1 → Ω₁ × Ω₂ ↦ x' 0) ⁻¹' s = Set.univ.pi (fun _ : Fin 1 ↦ s) := by
    ext x'; simp [Fin.forall_fin_one]
  rw [hpre, Measure.pi_pi, Fin.prod_univ_one]

/-- Joint sample-parameter measure $\Pi_{12, I}$ on
$(I \to \Omega_1 \times \Omega_2) \times \Theta$. -/
noncomputable def jointSampleMeasure (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] : Measure ((I → Ω₁ × Ω₂) × Θ) :=
  jointSampleParam Q (iidSampleKernel I R)

/-- Unfolding equation for `jointSampleMeasure`. -/
@[grind =] theorem jointSampleMeasure_def (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] :
    jointSampleMeasure I Q R = jointSampleParam Q (iidSampleKernel I R) := rfl

instance (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsFiniteMeasure (jointSampleMeasure I Q R) := by unfold jointSampleMeasure; infer_instance
instance (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] :
    IsProbabilityMeasure (jointSampleMeasure I Q R) := by unfold jointSampleMeasure; infer_instance

/-- Rectangle formula $\Pi_{12, I}(A' \times T) = \int_T R_\theta^I(A')\,\mathrm{d}Q(\theta)$. -/
theorem jointSampleMeasure_prod (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] {A' : Set (I → Ω₁ × Ω₂)} {T : Set Θ}
    (hA' : MeasurableSet A') (hT : MeasurableSet T) :
    jointSampleMeasure I Q R (A' ×ˢ T) = ∫⁻ θ in T, iidSampleKernel I R θ A' ∂Q :=
  jointSampleParam_prod Q (iidSampleKernel I R) hA' hT

/-- Prior predictive distribution $\beta_{12, I, Q}^*$ on $I \to \Omega_1 \times \Omega_2$. -/
noncomputable def samplePriorPredictive (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] : Measure (I → Ω₁ × Ω₂) :=
  priorPredictive Q (iidSampleKernel I R)

/-- Unfolding equation for `samplePriorPredictive`. -/
@[grind =] theorem samplePriorPredictive_def (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] :
    samplePriorPredictive I Q R = priorPredictive Q (iidSampleKernel I R) := rfl

instance (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsFiniteMeasure (samplePriorPredictive I Q R) := by unfold samplePriorPredictive; infer_instance
instance (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] :
    IsProbabilityMeasure (samplePriorPredictive I Q R) := by
  unfold samplePriorPredictive; infer_instance

/-- Evaluation of `samplePriorPredictive` on a measurable sample event. -/
theorem samplePriorPredictive_apply (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] {A' : Set (I → Ω₁ × Ω₂)} (hA' : MeasurableSet A') :
    samplePriorPredictive I Q R A' = ∫⁻ θ, iidSampleKernel I R θ A' ∂Q :=
  priorPredictive_apply Q (iidSampleKernel I R) hA'

/-- Posterior Markov kernel $R_I^* = (R^I)^\dagger Q$ given an $I$-indexed sample. -/
noncomputable def samplePosterior (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    Kernel (I → Ω₁ × Ω₂) Θ := (iidSampleKernel I R)†Q

/-- Unfolding equation for `samplePosterior`. -/
@[grind =] theorem samplePosterior_def (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    samplePosterior I Q R = (iidSampleKernel I R)†Q := rfl

instance (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsMarkovKernel (samplePosterior I Q R) := by unfold samplePosterior; infer_instance

/-- Disintegration $\Pi_{12, I} = \beta_{12, I, Q}^* \otimes_{\mathrm{m}} R_I^*$. -/
theorem jointSampleMeasure_eq_compProd_samplePosterior (I : Type*) [StandardBorelSpace Θ]
    [Nonempty Θ] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    jointSampleMeasure I Q R = samplePriorPredictive I Q R ⊗ₘ samplePosterior I Q R :=
  jointSampleParam_eq_compProd_posterior Q (iidSampleKernel I R)

/-- Rectangle disintegration formula for `jointSampleMeasure` via `samplePosterior`. -/
theorem jointSampleMeasure_prod_eq_samplePosterior (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    {A' : Set (I → Ω₁ × Ω₂)} {T : Set Θ} (hA' : MeasurableSet A') (hT : MeasurableSet T) :
    jointSampleMeasure I Q R (A' ×ˢ T) =
      ∫⁻ x' in A', samplePosterior I Q R x' T ∂(samplePriorPredictive I Q R) :=
  jointSampleParam_prod_eq_posterior Q (iidSampleKernel I R) hA' hT

/-- Single-observation posterior predictive kernel $(R_I^*)^R = R \circ_{\mathrm{k}} R_I^*$. -/
noncomputable def samplePosteriorPredictive (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    Kernel (I → Ω₁ × Ω₂) (Ω₁ × Ω₂) := R ∘ₖ samplePosterior I Q R

/-- Unfolding equation for `samplePosteriorPredictive`. -/
@[grind =] theorem samplePosteriorPredictive_def (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    samplePosteriorPredictive I Q R = R ∘ₖ samplePosterior I Q R := rfl

instance (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsMarkovKernel (samplePosteriorPredictive I Q R) := by
  unfold samplePosteriorPredictive; infer_instance

/-- Measure-level evaluation of `samplePosteriorPredictive` at a sample $x'$. -/
@[simp, grind =] theorem samplePosteriorPredictive_apply (I : Type*) [StandardBorelSpace Θ]
    [Nonempty Θ] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : I → Ω₁ × Ω₂) :
    samplePosteriorPredictive I Q R x' = (samplePosterior I Q R x').bind R := rfl

/-- Event evaluation of `samplePosteriorPredictive`. -/
theorem samplePosteriorPredictive_apply' (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : I → Ω₁ × Ω₂) {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    samplePosteriorPredictive I Q R x' A = ∫⁻ θ, R θ A ∂(samplePosterior I Q R x') :=
  Kernel.comp_apply' R (samplePosterior I Q R) x' hA

/-- Real-valued event evaluation of `samplePosteriorPredictive`. -/
theorem samplePosteriorPredictive_real_apply (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : I → Ω₁ × Ω₂) {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    (samplePosteriorPredictive I Q R x').real A =
      ∫ θ, (R θ).real A ∂(samplePosterior I Q R x') :=
  kernel_comp_real_apply (samplePosterior I Q R) R x' hA

/-- Lebesgue Fubini integration against `samplePosteriorPredictive I Q R x'`. -/
theorem lintegral_samplePosteriorPredictive (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : I → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(samplePosteriorPredictive I Q R x') =
      ∫⁻ θ, ∫⁻ x, f x ∂(R θ) ∂(samplePosterior I Q R x') :=
  Kernel.lintegral_comp R (samplePosterior I Q R) x' hf

/-- Bochner Fubini integration against `samplePosteriorPredictive I Q R x'`. -/
theorem integral_samplePosteriorPredictive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : I → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → E}
    (hf : Integrable f (samplePosteriorPredictive I Q R x')) :
    ∫ x, f x ∂(samplePosteriorPredictive I Q R x') =
      ∫ θ, ∫ x, f x ∂(R θ) ∂(samplePosterior I Q R x') :=
  Kernel.integral_comp hf

/-- Block posterior predictive kernel $(R_I^*)^{R^I} = R^I \circ_{\mathrm{k}} R_I^*$. -/
noncomputable def sampleBlockPosteriorPredictive (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    Kernel (I → Ω₁ × Ω₂) (I → Ω₁ × Ω₂) := iidSampleKernel I R ∘ₖ samplePosterior I Q R

/-- Unfolding equation for `sampleBlockPosteriorPredictive`. -/
@[grind =] theorem sampleBlockPosteriorPredictive_def (I : Type*) [StandardBorelSpace Θ]
    [Nonempty Θ] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    sampleBlockPosteriorPredictive I Q R = iidSampleKernel I R ∘ₖ samplePosterior I Q R := rfl

/-- `sampleBlockPosteriorPredictive I Q R` coincides with
`posteriorPredictiveKernel Q (iidSampleKernel I R)`. -/
theorem sampleBlockPosteriorPredictive_eq_posteriorPredictiveKernel (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    sampleBlockPosteriorPredictive I Q R = posteriorPredictiveKernel Q (iidSampleKernel I R) := rfl

instance (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsMarkovKernel (sampleBlockPosteriorPredictive I Q R) := by
  unfold sampleBlockPosteriorPredictive; infer_instance

/-- Event evaluation of `sampleBlockPosteriorPredictive`. -/
theorem sampleBlockPosteriorPredictive_apply' (I : Type*) [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : I → Ω₁ × Ω₂) {A' : Set (I → Ω₁ × Ω₂)} (hA' : MeasurableSet A') :
    sampleBlockPosteriorPredictive I Q R x' A' =
      ∫⁻ θ, iidSampleKernel I R θ A' ∂(samplePosterior I Q R x') :=
  Kernel.comp_apply' (iidSampleKernel I R) (samplePosterior I Q R) x' hA'

end SampleExperiment

/-! ### Coordinate projections and extended joint space $\Pi_I$ -/

section ExtendedJointSpace

/-- Sample-sequence coordinate projection $\pi'_I(x', x, \theta) = x'$. -/
def projSample {I Ω₁ Ω₂ Θ : Type*} (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : I → Ω₁ × Ω₂ := p.1
/-- Fresh-observation coordinate projection $\pi_I(x', x, \theta) = x$. -/
def projTest {I Ω₁ Ω₂ Θ : Type*} (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := p.2.1
/-- First fresh-observation coordinate projection $\pi_{1, I}(x', x, \theta) = x_1$. -/
def projTestFst {I Ω₁ Ω₂ Θ : Type*} (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ := p.2.1.1
/-- Second fresh-observation coordinate projection $\pi_{2, I}(x', x, \theta) = x_2$. -/
def projTestSnd {I Ω₁ Ω₂ Θ : Type*} (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₂ := p.2.1.2
/-- Parameter coordinate projection $q_I(x', x, \theta) = \theta$. -/
def projParam {I Ω₁ Ω₂ Θ : Type*} (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Θ := p.2.2
/-- $i$-th sample observation coordinate projection $\pi'_{i, I}(x', x, \theta) = x'_i$. -/
def projSampleCoord {I Ω₁ Ω₂ Θ : Type*} (i : I)
    (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := p.1 i
/-- Length-$n$ prefix projection $\pi'_{(n), \mathbb{N}}(x', x, \theta)$ on the $\mathbb{N}$-sample
extended space. -/
def projSamplePrefix {Ω₁ Ω₂ Θ : Type*} (n : ℕ)
    (p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Fin n → Ω₁ × Ω₂ := fun i ↦ p.1 i
/-- Full length-$n$ sample projection $\pi'_{(n), n}(x', x, \theta) = x'$ on the `Fin n`-sample
extended space. -/
def projSampleFinPrefix {Ω₁ Ω₂ Θ : Type*} (n : ℕ)
    (p : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Fin n → Ω₁ × Ω₂ := p.1

@[simp, grind =] theorem projSample_apply {I Ω₁ Ω₂ Θ : Type*}
    (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projSample p = p.1 := rfl
@[simp, grind =] theorem projTest_apply {I Ω₁ Ω₂ Θ : Type*}
    (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projTest p = p.2.1 := rfl
@[simp, grind =] theorem projTestFst_apply {I Ω₁ Ω₂ Θ : Type*}
    (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projTestFst p = p.2.1.1 := rfl
@[simp, grind =] theorem projTestSnd_apply {I Ω₁ Ω₂ Θ : Type*}
    (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projTestSnd p = p.2.1.2 := rfl
@[simp, grind =] theorem projParam_apply {I Ω₁ Ω₂ Θ : Type*}
    (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projParam p = p.2.2 := rfl
@[simp, grind =] theorem projSampleCoord_apply {I Ω₁ Ω₂ Θ : Type*} (i : I)
    (p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projSampleCoord i p = p.1 i := rfl
@[simp, grind =] theorem projSamplePrefix_apply {Ω₁ Ω₂ Θ : Type*} (n : ℕ)
    (p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) (i : Fin n) : projSamplePrefix n p i = p.1 i := rfl
@[simp, grind =] theorem projSampleFinPrefix_apply {Ω₁ Ω₂ Θ : Type*} (n : ℕ)
    (p : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projSampleFinPrefix n p = p.1 := rfl

section ProjectionMeasurability

variable {I Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]

@[fun_prop] theorem measurable_projSample :
    Measurable (projSample : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → I → Ω₁ × Ω₂) := measurable_fst
@[fun_prop] theorem measurable_projTest :
    Measurable (projTest : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  measurable_fst.comp measurable_snd
@[fun_prop] theorem measurable_projTestFst :
    Measurable (projTestFst : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁) :=
  measurable_fst.comp (measurable_fst.comp measurable_snd)
@[fun_prop] theorem measurable_projTestSnd :
    Measurable (projTestSnd : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₂) :=
  measurable_snd.comp (measurable_fst.comp measurable_snd)
@[fun_prop] theorem measurable_projParam :
    Measurable (projParam : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ) :=
  measurable_snd.comp measurable_snd
@[fun_prop] theorem measurable_projSampleCoord (i : I) :
    Measurable (projSampleCoord i : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  (measurable_pi_apply i).comp measurable_fst
@[fun_prop] theorem measurable_projSamplePrefix (n : ℕ) :
    Measurable (projSamplePrefix n : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Fin n → Ω₁ × Ω₂) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply (i : ℕ)).comp measurable_fst
@[fun_prop] theorem measurable_projSampleFinPrefix (n : ℕ) :
    Measurable (projSampleFinPrefix n : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Fin n → Ω₁ × Ω₂) :=
  measurable_fst

end ProjectionMeasurability

variable {Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]

/-- Extended joint measure $\Pi_I$ on $(I \to \Omega_1 \times \Omega_2) \times (\Omega_1 \times
\Omega_2) \times \Theta$ coupling an $I$-indexed training sample $x' \sim R_\theta^I$, an
independent fresh test pair $x \sim R_\theta$, and the parameter $\theta \sim Q$. -/
noncomputable def extendedJointMeasure (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] :
    Measure ((I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
  (Q ⊗ₘ (iidSampleKernel I R ×ₖ R)).map (fun p ↦ (p.2.1, p.2.2, p.1))

/-- Unfolding equation for `extendedJointMeasure`. -/
@[grind =] theorem extendedJointMeasure_def (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] :
    extendedJointMeasure I Q R =
      (Q ⊗ₘ (iidSampleKernel I R ×ₖ R)).map (fun p ↦ (p.2.1, p.2.2, p.1)) := rfl

instance (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsFiniteMeasure (extendedJointMeasure I Q R) := by unfold extendedJointMeasure; infer_instance
instance (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] :
    IsProbabilityMeasure (extendedJointMeasure I Q R) := by
  unfold extendedJointMeasure; infer_instance

/-- Rectangle evaluation for `extendedJointMeasure`:
$\Pi_I(A' \times A \times T) = \int_T R_\theta(A)\,R_\theta^I(A')\,\mathrm{d}Q(\theta)$. -/
theorem extendedJointMeasure_prod (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R]
    {A' : Set (I → Ω₁ × Ω₂)} {A : Set (Ω₁ × Ω₂)} {T : Set Θ}
    (hA' : MeasurableSet A') (hA : MeasurableSet A) (hT : MeasurableSet T) :
    extendedJointMeasure I Q R (A' ×ˢ A ×ˢ T) =
      ∫⁻ θ in T, R θ A * iidSampleKernel I R θ A' ∂Q := by
  have hpre : (fun p : Θ × ((I → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) ↦ (p.2.1, p.2.2, p.1)) ⁻¹'
      (A' ×ˢ A ×ˢ T) = T ×ˢ (A' ×ˢ A) := by ext p; simp; tauto
  rw [extendedJointMeasure, Measure.map_apply (by fun_prop) (hA'.prod (hA.prod hT)), hpre,
    Measure.compProd_apply_prod hT (hA'.prod hA)]
  exact lintegral_congr fun θ ↦ by rw [Kernel.prod_apply_prod, mul_comm]

/-- Real-valued rectangle evaluation for `extendedJointMeasure`. -/
theorem extendedJointMeasure_real_prod (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R]
    {A' : Set (I → Ω₁ × Ω₂)} {A : Set (Ω₁ × Ω₂)} {T : Set Θ}
    (hA' : MeasurableSet A') (hA : MeasurableSet A) (hT : MeasurableSet T) :
    (extendedJointMeasure I Q R).real (A' ×ˢ A ×ˢ T) =
      ∫ θ in T, (R θ).real A * (iidSampleKernel I R θ).real A' ∂Q := by
  simp_rw [measureReal_def, extendedJointMeasure_prod I Q R hA' hA hT]
  have hmeas : Measurable fun θ ↦ R θ A * iidSampleKernel I R θ A' :=
    (R.measurable_coe hA).mul ((iidSampleKernel I R).measurable_coe hA')
  have hlt : ∀ᵐ θ ∂(Q.restrict T), R θ A * iidSampleKernel I R θ A' < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  rw [← integral_toReal hmeas.aemeasurable hlt]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_mul)

/-- Uniqueness of `extendedJointMeasure` from its values on measurable rectangles. -/
theorem eq_extendedJointMeasure_of_forall_prod₃ (I : Type*) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    (ν : Measure ((I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ)) [IsFiniteMeasure ν]
    (hν : ∀ {A' : Set (I → Ω₁ × Ω₂)} {A : Set (Ω₁ × Ω₂)} {T : Set Θ},
      MeasurableSet A' → MeasurableSet A → MeasurableSet T →
        ν (A' ×ˢ A ×ˢ T) = ∫⁻ θ in T, R θ A * iidSampleKernel I R θ A' ∂Q) :
    ν = extendedJointMeasure I Q R :=
  Measure.ext_prod₃ fun hA' hA hT ↦
    (hν hA' hA hT).trans (extendedJointMeasure_prod I Q R hA' hA hT).symm

/-- Iterated Lebesgue Fubini integration under `extendedJointMeasure`. -/
theorem lintegral_extendedJointMeasure (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R]
    {f : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(extendedJointMeasure I Q R) =
      ∫⁻ θ, ∫⁻ x', ∫⁻ x, f (x', x, θ) ∂(R θ) ∂(iidSampleKernel I R θ) ∂Q := by
  rw [extendedJointMeasure, lintegral_map hf (by fun_prop),
    Measure.lintegral_compProd (f := fun a : Θ × ((I → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) ↦
      f (a.2.1, a.2.2, a.1)) (hf.comp (by fun_prop))]
  exact lintegral_congr fun θ ↦ Kernel.lintegral_prod (iidSampleKernel I R) R θ (by fun_prop)

/-- Iterated Bochner Fubini integration under `extendedJointMeasure`. -/
theorem integral_extendedJointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R]
    {f : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → E}
    (hf : Integrable f (extendedJointMeasure I Q R)) :
    ∫ p, f p ∂(extendedJointMeasure I Q R) =
      ∫ θ, ∫ x', ∫ x, f (x', x, θ) ∂(R θ) ∂(iidSampleKernel I R θ) ∂Q := by
  let reord : Θ × ((I → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) → (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ :=
    fun p ↦ (p.2.1, p.2.2, p.1)
  have hreord : Measurable reord := by fun_prop
  have hf_comp : Integrable (fun x ↦ f (reord x)) (Q ⊗ₘ (iidSampleKernel I R ×ₖ R)) :=
    (integrable_map_measure hf.aestronglyMeasurable hreord.aemeasurable).mp hf
  rw [extendedJointMeasure, integral_map hreord.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hf_comp]
  have hae_int : ∀ᵐ θ ∂Q, Integrable (fun z : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ f (z.1, z.2, θ))
      ((iidSampleKernel I R ×ₖ R) θ) :=
    ((Measure.integrable_compProd_iff hf_comp.aestronglyMeasurable).mp hf_comp).1
  refine integral_congr_ae ?_
  filter_upwards [hae_int] with θ hθ
  rw [Kernel.prod_apply] at hθ ⊢; exact integral_prod _ hθ

/-! ### Marginal and regular conditional distribution identities for $\Pi_I$ -/

/-- Pushing `extendedJointMeasure ℕ Q R` forward along `(projSamplePrefix n, projTest, projParam)`
recovers the finite-sample extended joint measure `extendedJointMeasure (Fin n) Q R`. -/
theorem map_prefix_test_param_extendedJointMeasure (n : ℕ) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure ℕ Q R).map (fun p ↦ (projSamplePrefix n p, projTest p, projParam p)) =
      extendedJointMeasure (Fin n) Q R := by
  refine eq_extendedJointMeasure_of_forall_prod₃ (Fin n) Q R _ fun {A'} {A} {T} hA' hA hT ↦ ?_
  have hpre_pref : Measurable fun (x' : ℕ → Ω₁ × Ω₂) (i : Fin n) ↦ x' i :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  rw [Measure.map_apply (by fun_prop) (hA'.prod (hA.prod hT))]
  have hset : (fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (projSamplePrefix n p, projTest p, projParam p)) ⁻¹' (A' ×ˢ A ×ˢ T) =
      ((fun (x' : ℕ → Ω₁ × Ω₂) (i : Fin n) ↦ x' i) ⁻¹' A') ×ˢ A ×ˢ T := rfl
  rw [hset, extendedJointMeasure_prod ℕ Q R (hpre_pref hA') hA hT]
  refine lintegral_congr fun θ ↦ ?_
  rw [← Measure.map_apply hpre_pref hA', ← Kernel.map_apply _ hpre_pref,
    map_prefix_iidSampleKernel]

/-- Pushing `extendedJointMeasure ℕ Q R` forward along `(projSamplePrefix n, projTestFst)` agrees
with pushing `extendedJointMeasure (Fin n) Q R` forward along
`(projSampleFinPrefix n, projTestFst)`. -/
theorem map_prefix_testFst_extendedJointMeasure (n : ℕ) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure ℕ Q R).map (fun p ↦ (projSamplePrefix n p, projTestFst p)) =
      (extendedJointMeasure (Fin n) Q R).map
        (fun p ↦ (projSampleFinPrefix n p, projTestFst p)) := by
  rw [← map_prefix_test_param_extendedJointMeasure n Q R,
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Parameter marginal of `extendedJointMeasure` recovers $Q$. -/
@[simp, grind =] theorem map_projParam_extendedJointMeasure (I : Type*) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R] :
    (extendedJointMeasure I Q R).map projParam = Q := by
  rw [extendedJointMeasure, Measure.map_map measurable_projParam (by fun_prop)]
  exact Measure.fst_compProd Q (iidSampleKernel I R ×ₖ R)

/-- Sample-parameter marginal of `extendedJointMeasure` recovers `jointSampleMeasure I Q R`. -/
@[grind =] theorem map_projSample_projParam_extendedJointMeasure (I : Type*) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure I Q R).map (fun p ↦ (projSample p, projParam p)) =
      jointSampleMeasure I Q R := by
  refine Measure.ext_prod fun {A'} {T} hA' hT ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hA'.prod hT)]
  have hpre : (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projParam p)) ⁻¹'
      (A' ×ˢ T) = A' ×ˢ Set.univ ×ˢ T := by ext p; simp
  rw [hpre, extendedJointMeasure_prod I Q R hA' MeasurableSet.univ hT,
    jointSampleMeasure_prod I Q R hA' hT]
  exact lintegral_congr fun _ ↦ by rw [measure_univ, one_mul]

/-- Sample marginal of `extendedJointMeasure` recovers `samplePriorPredictive I Q R`. -/
@[simp, grind =] theorem map_projSample_extendedJointMeasure (I : Type*) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure I Q R).map projSample = samplePriorPredictive I Q R := by
  have hcomp : (projSample : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → I → Ω₁ × Ω₂) =
      Prod.fst ∘ fun p ↦ (projSample p, projParam p) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (by fun_prop),
    map_projSample_projParam_extendedJointMeasure, jointSampleMeasure, map_fst_jointSampleParam,
    samplePriorPredictive]

/-- Test-parameter marginal of `extendedJointMeasure` recovers `jointSampleParam Q R`. -/
@[grind =] theorem map_projTest_projParam_extendedJointMeasure (I : Type*) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure I Q R).map (fun p ↦ (projTest p, projParam p)) =
      jointSampleParam Q R := by
  refine Measure.ext_prod fun {A} {T} hA hT ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hA.prod hT)]
  have hpre : (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projTest p, projParam p)) ⁻¹'
      (A ×ˢ T) = Set.univ ×ˢ A ×ˢ T := by ext p; simp
  rw [hpre, extendedJointMeasure_prod I Q R MeasurableSet.univ hA hT,
    jointSampleParam_prod Q R hA hT]
  exact lintegral_congr fun _ ↦ by rw [measure_univ, mul_one]

/-- Bridge identifying `jointSampleMeasure (Fin 1) Q R` under evaluation at `0 : Fin 1` with
`jointSampleParam Q R`. -/
theorem map_eval_zero_jointSampleMeasure_fin_one (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (jointSampleMeasure (Fin 1) Q R).map (Prod.map (fun x' : Fin 1 → Ω₁ × Ω₂ ↦ x' 0) id) =
      jointSampleParam Q R := by
  refine Measure.ext_prod fun {A} {T} hA hT ↦ ?_
  rw [Measure.map_apply ((measurable_pi_apply 0).prodMap measurable_id) (hA.prod hT)]
  have hpre : Prod.map (fun x' : Fin 1 → Ω₁ × Ω₂ ↦ x' 0) (id : Θ → Θ) ⁻¹' (A ×ˢ T) =
      ((fun x' : Fin 1 → Ω₁ × Ω₂ ↦ x' 0) ⁻¹' A) ×ˢ T := rfl
  rw [hpre, jointSampleMeasure_prod (Fin 1) Q R ((measurable_pi_apply 0) hA) hT,
    jointSampleParam_prod Q R hA hT]
  refine lintegral_congr fun _ ↦ ?_
  rw [← Measure.map_apply (measurable_pi_apply 0) hA,
    ← Kernel.map_apply _ (measurable_pi_apply 0), map_eval_zero_iidSampleKernel_fin_one]

/-- Test marginal of `extendedJointMeasure` recovers `priorPredictive Q R`. -/
@[simp, grind =] theorem map_projTest_extendedJointMeasure (I : Type*) (Q : Measure Θ)
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure I Q R).map projTest = priorPredictive Q R := by
  have hcomp : (projTest : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) =
      Prod.fst ∘ fun p ↦ (projTest p, projParam p) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (by fun_prop),
    map_projTest_projParam_extendedJointMeasure, map_fst_jointSampleParam]

/-- Bridge identifying `samplePriorPredictive (Fin 1) Q R` under evaluation at `0` with
`priorPredictive Q R`. -/
theorem map_eval_zero_samplePriorPredictive_fin_one (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] :
    (samplePriorPredictive (Fin 1) Q R).map (fun x' : Fin 1 → Ω₁ × Ω₂ ↦ x' 0) =
      priorPredictive Q R := by
  rw [samplePriorPredictive, priorPredictive, Measure.map_comp _ _ (measurable_pi_apply 0),
    map_eval_zero_iidSampleKernel_fin_one, priorPredictive]

/-- Marginal integration identity on $(\Omega_1 \times \Omega_2) \times \Theta$ under
`extendedJointMeasure`, via both prior-sampling and posterior disintegrations. -/
theorem integral_test_param_extendedJointMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StandardBorelSpace Θ] [Nonempty Θ]
    (I : Type*) (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] {h : (Ω₁ × Ω₂) × Θ → E}
    (hh : Integrable h (jointSampleParam Q R)) :
    ∫ p, h (projTest p, projParam p) ∂(extendedJointMeasure I Q R) =
        ∫ θ, ∫ x, h (x, θ) ∂(R θ) ∂Q ∧
      ∫ p, h (projTest p, projParam p) ∂(extendedJointMeasure I Q R) =
        ∫ x, ∫ θ, h (x, θ) ∂((R†Q) x) ∂(priorPredictive Q R) := by
  have hm : Measurable fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projTest p, projParam p) := by
    fun_prop
  have hh_map : Integrable h ((extendedJointMeasure I Q R).map
      (fun p ↦ (projTest p, projParam p))) := by rwa [map_projTest_projParam_extendedJointMeasure]
  have heq : ∫ p, h (projTest p, projParam p) ∂(extendedJointMeasure I Q R) =
      ∫ z, h z ∂(jointSampleParam Q R) := by
    rw [← integral_map hm.aemeasurable hh_map.aestronglyMeasurable,
      map_projTest_projParam_extendedJointMeasure]
  exact ⟨heq.trans (integral_jointSampleParam Q R hh),
    heq.trans (integral_jointSampleParam_posterior Q R hh)⟩

/-- Regular conditional distribution of `projSample` given `projParam` under
`extendedJointMeasure I Q R` agrees $Q$-almost everywhere with `iidSampleKernel I R`. -/
theorem condDistrib_projSample_projParam_extendedJointMeasure (I : Type*)
    [StandardBorelSpace (I → Ω₁ × Ω₂)] [Nonempty (I → Ω₁ × Ω₂)]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projSample projParam (extendedJointMeasure I Q R) =ᵐ[Q] iidSampleKernel I R := by
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := extendedJointMeasure I Q R)
    measurable_projParam.aemeasurable measurable_projSample.aemeasurable (κ := iidSampleKernel I R)
    (by
      have hswap : (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projParam p, projSample p)) =
          Prod.swap ∘ fun p ↦ (projSample p, projParam p) := rfl
      rw [hswap, ← Measure.map_map measurable_swap (by fun_prop),
        map_projSample_projParam_extendedJointMeasure, jointSampleMeasure, jointSampleParam,
        Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
        map_projParam_extendedJointMeasure])
  rwa [map_projParam_extendedJointMeasure] at hcd

/-- Regular conditional distribution of `projTest` given `projParam` under
`extendedJointMeasure I Q R` agrees $Q$-almost everywhere with $R$. -/
theorem condDistrib_projTest_projParam_extendedJointMeasure (I : Type*)
    [StandardBorelSpace (Ω₁ × Ω₂)] [Nonempty (Ω₁ × Ω₂)]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projTest projParam (extendedJointMeasure I Q R) =ᵐ[Q] R := by
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := extendedJointMeasure I Q R)
    measurable_projParam.aemeasurable measurable_projTest.aemeasurable (κ := R)
    (by
      have hswap : (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projParam p, projTest p)) =
          Prod.swap ∘ fun p ↦ (projTest p, projParam p) := rfl
      rw [hswap, ← Measure.map_map measurable_swap (by fun_prop),
        map_projTest_projParam_extendedJointMeasure, jointSampleParam,
        Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
        map_projParam_extendedJointMeasure])
  rwa [map_projParam_extendedJointMeasure] at hcd

/-- Regular conditional distribution of `projParam` given `projSample` under
`extendedJointMeasure I Q R` agrees `(samplePriorPredictive I Q R)`-a.e. with
`samplePosterior I Q R`. -/
theorem condDistrib_projParam_projSample_extendedJointMeasure (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projParam projSample (extendedJointMeasure I Q R) =ᵐ[samplePriorPredictive I Q R]
      samplePosterior I Q R := by
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := extendedJointMeasure I Q R)
    measurable_projSample.aemeasurable measurable_projParam.aemeasurable
    (κ := samplePosterior I Q R)
    (by rw [map_projSample_projParam_extendedJointMeasure, map_projSample_extendedJointMeasure,
      jointSampleMeasure_eq_compProd_samplePosterior])
  rwa [map_projSample_extendedJointMeasure] at hcd

/-- Regular conditional distribution of `projParam` given `projTest` under
`extendedJointMeasure I Q R` agrees `(priorPredictive Q R)`-a.e. with `R†Q`. -/
theorem condDistrib_projParam_projTest_extendedJointMeasure (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projParam projTest (extendedJointMeasure I Q R) =ᵐ[priorPredictive Q R] R†Q := by
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := extendedJointMeasure I Q R)
    measurable_projTest.aemeasurable measurable_projParam.aemeasurable (κ := R†Q)
    (by rw [map_projTest_projParam_extendedJointMeasure, map_projTest_extendedJointMeasure,
      jointSampleParam_eq_compProd_posterior])
  rwa [map_projTest_extendedJointMeasure] at hcd

/-- Joint law of `(projSample, projTest)` under `extendedJointMeasure I Q R` disintegrates into
`samplePriorPredictive I Q R` and `samplePosteriorPredictive I Q R`. -/
theorem map_projSample_projTest_extendedJointMeasure (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure I Q R).map (fun p ↦ (projSample p, projTest p)) =
      samplePriorPredictive I Q R ⊗ₘ samplePosteriorPredictive I Q R := by
  refine Measure.ext_prod fun {A'} {A} hA' hA ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hA'.prod hA), Measure.compProd_apply_prod hA' hA]
  have hpre : (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTest p)) ⁻¹'
      (A' ×ˢ A) = A' ×ˢ A ×ˢ Set.univ := by ext p; simp
  rw [hpre, extendedJointMeasure_prod I Q R hA' hA MeasurableSet.univ, Measure.restrict_univ]
  calc
    ∫⁻ θ, R θ A * iidSampleKernel I R θ A' ∂Q
      = ∫⁻ θ, ∫⁻ x', (A' ×ˢ (Set.univ : Set Θ)).indicator (fun p ↦ R p.2 A) (x', θ)
          ∂(iidSampleKernel I R θ) ∂Q := by
        refine lintegral_congr fun θ ↦ ?_
        have hind : (fun x' : I → Ω₁ × Ω₂ ↦
              (A' ×ˢ (Set.univ : Set Θ)).indicator (fun p ↦ R p.2 A) (x', θ)) =
            A'.indicator (fun _ ↦ R θ A) := by
          ext x'; by_cases hx' : x' ∈ A' <;> simp [hx']
        rw [hind, lintegral_indicator hA', MeasureTheory.setLIntegral_const]
    _ = ∫⁻ p, (A' ×ˢ (Set.univ : Set Θ)).indicator (fun q ↦ R q.2 A) p
          ∂(jointSampleMeasure I Q R) :=
        (lintegral_jointSampleParam Q (iidSampleKernel I R)
          (((R.measurable_coe hA).comp measurable_snd).indicator
            (hA'.prod MeasurableSet.univ))).symm
    _ = ∫⁻ p in A' ×ˢ (Set.univ : Set Θ), R p.2 A
          ∂(samplePriorPredictive I Q R ⊗ₘ samplePosterior I Q R) := by
        rw [← jointSampleMeasure_eq_compProd_samplePosterior,
          lintegral_indicator (hA'.prod MeasurableSet.univ)]
    _ = ∫⁻ x' in A', samplePosteriorPredictive I Q R x' A ∂(samplePriorPredictive I Q R) := by
        rw [Measure.setLIntegral_compProd (f := fun p : (I → Ω₁ × Ω₂) × Θ ↦ R p.2 A)
          ((R.measurable_coe hA).comp measurable_snd) hA' MeasurableSet.univ]
        refine setLIntegral_congr_fun hA' fun x' _ ↦ ?_
        rw [Measure.restrict_univ, samplePosteriorPredictive_apply' I Q R x' hA]

/-- Regular conditional distribution of `projTest` given `projSample` under
`extendedJointMeasure I Q R` agrees `(samplePriorPredictive I Q R)`-a.e. with
`samplePosteriorPredictive I Q R`. -/
theorem condDistrib_projTest_projSample_extendedJointMeasure (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    [StandardBorelSpace (Ω₁ × Ω₂)] [Nonempty (Ω₁ × Ω₂)]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projTest projSample (extendedJointMeasure I Q R) =ᵐ[samplePriorPredictive I Q R]
      samplePosteriorPredictive I Q R := by
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := extendedJointMeasure I Q R)
    measurable_projSample.aemeasurable measurable_projTest.aemeasurable
    (κ := samplePosteriorPredictive I Q R)
    (by rw [map_projSample_projTest_extendedJointMeasure, map_projSample_extendedJointMeasure])
  rwa [map_projSample_extendedJointMeasure] at hcd

/-- Joint law of `(projSample, projTestFst)` under `extendedJointMeasure I Q R` via the first
marginal of `samplePosteriorPredictive I Q R`. -/
theorem map_projSample_projTestFst_extendedJointMeasure (I : Type*)
    [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (extendedJointMeasure I Q R).map (fun p ↦ (projSample p, projTestFst p)) =
      samplePriorPredictive I Q R ⊗ₘ (samplePosteriorPredictive I Q R).fst := by
  have hcomp : (fun p : (I → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projSample p, projTestFst p)) =
      Prod.map id Prod.fst ∘ fun p ↦ (projSample p, projTest p) := rfl
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap measurable_fst) (by fun_prop),
    map_projSample_projTest_extendedJointMeasure, Kernel.fst_eq,
    Measure.compProd_map measurable_fst]

end ExtendedJointSpace

end Papers.arxiv_2206_12379

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.Probability.Kernel.Posterior

/-!
# Appendix: Markov Kernels, Bayesian Experiments, and Posterior Predictive Optimality

Formalization of Section 5 (Appendix) of Agustin G. Nogales, *Consistency of the Bayes Estimator
of a Regression Curve* (`arXiv:2207.09573`), built on Mathlib's `MeasureTheory.Measure` and
`ProbabilityTheory.Kernel` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_09573.kernelImage`, `Papers.arxiv_2207_09573.kernelComp`,
  `Papers.arxiv_2207_09573.rvKernel`, `Papers.arxiv_2207_09573.kernelImage_rvKernel`,
  `Papers.arxiv_2207_09573.rvKernel_comp_kernel`,
  `Papers.arxiv_2207_09573.condDistrib_compProd_eq`,
  `Papers.arxiv_2207_09573.condDistrib_ae_eq_of_compProd`: image of a measure under a Markov
  kernel, composition of kernels, deterministic kernels induced by random variables, and
  disintegration via regular conditional distributions.
* `Papers.arxiv_2207_09573.bayesJoint`, `Papers.arxiv_2207_09573.priorPredictive`,
  `Papers.arxiv_2207_09573.posteriorKernel`, `Papers.arxiv_2207_09573.posteriorPredictive`,
  `Papers.arxiv_2207_09573.bayesJoint_eq_compProd_posterior`,
  `Papers.arxiv_2207_09573.integral_posteriorPredictive`,
  `Papers.arxiv_2207_09573.lintegral_posteriorPredictive`: Bayesian statistical experiment,
  prior predictive distribution, posterior kernel, posterior predictive kernel, and iterated
  integration against the posterior predictive distribution.
* `Papers.arxiv_2207_09573.posterior_withDensity_eq`,
  `Papers.arxiv_2207_09573.posteriorPredictive_withDensity_eq`: Bayes' theorem for densities of
  the posterior and posterior predictive distributions with respect to dominating measures.
* `Papers.arxiv_2207_09573.posteriorPredictiveMean`,
  `Papers.arxiv_2207_09573.posteriorPredictiveMean_ae_eq_condExp`,
  `Papers.arxiv_2207_09573.lintegral_sq_sub_posteriorPredictiveMean_le`,
  `Papers.arxiv_2207_09573.integral_sq_sub_posteriorPredictiveMean_le`,
  `Papers.arxiv_2207_09573.integral_sq_sub_posteriorPredictive_event_le`: posterior predictive
  mean and squared-error Bayes optimality for real statistics and fixed measurable events.

## Source correspondence

From `main.tex`, Section 5 (`\section{Appendix.}`, lines 408–479):

* Definition 1(1)–(3) (lines 412–427): `kernelImage`, `kernelComp`, and their probability/Markov
  instances.
* Remarks 1(1)–(4) (lines 429–443): `rvKernel`, `kernelImage_rvKernel`, `rvKernel_comp_kernel`,
  `compProd_unique`, `condDistrib_compProd_eq`, and `condDistrib_ae_eq_of_compProd`.
* Bayesian experiment, posterior, and posterior predictive distributions (lines 445–471):
  `bayesJoint`, `priorPredictive`, `posteriorKernel`, `posteriorPredictive`,
  `bayesJoint_eq_compProd_posterior`, `integral_posteriorPredictive`, `posterior_withDensity_eq`,
  and `posteriorPredictive_withDensity_eq`.
* Posterior predictive optimality (lines 473–478): `posteriorPredictiveMean`,
  `posteriorPredictiveMean_ae_eq_condExp`, `lintegral_sq_sub_posteriorPredictiveMean_le`,
  `integral_sq_sub_posteriorPredictiveMean_le`, and
  `integral_sq_sub_posteriorPredictive_event_le`.

## Formalization notes

* In Section 5 (lines 474–475), the supremum-over-events squared total-variation risk inequality
  $\int \sup_{A} |(P_\omega^*)^P(A) - P_\theta(A)|^2\,d\Pi \le \int \sup_{A} |M(\omega, A) -
  P_\theta(A)|^2\,d\Pi$ need not hold when $|\Theta| \ge 3$ with asymmetric prior weights, since
  the $\ell_1$-centroid of three or more probability distributions can differ from the minimizer
  of expected squared $\ell_1$-distance. For every fixed measurable event $A$, however,
  $(P_\omega^*)^P(A)$ is the posterior mean of $\theta \mapsto P_\theta(A)$ and minimizes expected
  squared error among all Markov kernels, as formalized in
  `integral_sq_sub_posteriorPredictive_event_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

/-! ### Markov Kernels, Images, Compositions, and Conditional Distributions -/

section MarkovKernels

variable {Ω Ω₁ Ω₂ Ω₃ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]

/-- The image (pushforward) measure of a measure `P` under a kernel `M`, defined as `M ∘ₘ P`. -/
noncomputable def kernelImage (P : Measure Ω) (M : Kernel Ω Ω₁) : Measure Ω₁ :=
  M ∘ₘ P

/-- Unfolding equation for `kernelImage`. -/
theorem kernelImage_def (P : Measure Ω) (M : Kernel Ω Ω₁) :
    kernelImage P M = M ∘ₘ P := rfl

/-- Evaluation of `kernelImage P M` on a measurable set `A`. -/
@[simp, grind =]
theorem kernelImage_apply (P : Measure Ω) (M : Kernel Ω Ω₁) {A : Set Ω₁} (hA : MeasurableSet A) :
    kernelImage P M A = ∫⁻ ω, M ω A ∂P :=
  Measure.bind_apply hA M.aemeasurable

instance instSFiniteKernelImage (P : Measure Ω) (M : Kernel Ω Ω₁) [SFinite P] [IsSFiniteKernel M] :
    SFinite (kernelImage P M) := by
  rw [kernelImage_def]
  infer_instance

instance instIsFiniteMeasureKernelImage (P : Measure Ω) (M : Kernel Ω Ω₁)
    [IsFiniteMeasure P] [IsFiniteKernel M] :
    IsFiniteMeasure (kernelImage P M) := by
  rw [kernelImage_def]
  infer_instance

instance instIsProbabilityMeasureKernelImage (P : Measure Ω) (M : Kernel Ω Ω₁)
    [IsProbabilityMeasure P] [IsMarkovKernel M] :
    IsProbabilityMeasure (kernelImage P M) := by
  rw [kernelImage_def]
  infer_instance

/-- The composition of two kernels `M₂ : Kernel Ω₂ Ω₃` and `M₁ : Kernel Ω₁ Ω₂`, defined as
`M₂ ∘ₖ M₁`. -/
noncomputable def kernelComp (M₂ : Kernel Ω₂ Ω₃) (M₁ : Kernel Ω₁ Ω₂) : Kernel Ω₁ Ω₃ :=
  M₂ ∘ₖ M₁

/-- Unfolding equation for `kernelComp`. -/
theorem kernelComp_def (M₂ : Kernel Ω₂ Ω₃) (M₁ : Kernel Ω₁ Ω₂) :
    kernelComp M₂ M₁ = M₂ ∘ₖ M₁ := rfl

/-- Action of `kernelComp M₂ M₁` on a point `ω₁ : Ω₁`. -/
theorem kernelComp_apply (M₂ : Kernel Ω₂ Ω₃) (M₁ : Kernel Ω₁ Ω₂) (ω₁ : Ω₁) :
    kernelComp M₂ M₁ ω₁ = M₂ ∘ₘ M₁ ω₁ :=
  Kernel.comp_apply M₂ M₁ ω₁

/-- Evaluation of `kernelComp M₂ M₁` on a measurable set `A`. -/
@[simp, grind =]
theorem kernelComp_apply' (M₂ : Kernel Ω₂ Ω₃) (M₁ : Kernel Ω₁ Ω₂) (ω₁ : Ω₁)
    {A : Set Ω₃} (hA : MeasurableSet A) :
    kernelComp M₂ M₁ ω₁ A = ∫⁻ ω₂, M₂ ω₂ A ∂(M₁ ω₁) :=
  Kernel.comp_apply' M₂ M₁ ω₁ hA

instance instIsSFiniteKernelComp (M₂ : Kernel Ω₂ Ω₃) (M₁ : Kernel Ω₁ Ω₂)
    [IsSFiniteKernel M₂] [IsSFiniteKernel M₁] :
    IsSFiniteKernel (kernelComp M₂ M₁) := by
  rw [kernelComp_def]
  infer_instance

instance instIsFiniteKernelComp (M₂ : Kernel Ω₂ Ω₃) (M₁ : Kernel Ω₁ Ω₂)
    [IsFiniteKernel M₂] [IsFiniteKernel M₁] :
    IsFiniteKernel (kernelComp M₂ M₁) := by
  rw [kernelComp_def]
  infer_instance

instance instIsMarkovKernelComp (M₂ : Kernel Ω₂ Ω₃) (M₁ : Kernel Ω₁ Ω₂)
    [IsMarkovKernel M₂] [IsMarkovKernel M₁] :
    IsMarkovKernel (kernelComp M₂ M₁) := by
  rw [kernelComp_def]
  infer_instance

/-- The deterministic Markov kernel associated with a measurable map `T : Ω → Ω₁`, sending
`ω` to the Dirac measure at `T ω`. -/
noncomputable def rvKernel {T : Ω → Ω₁} (hT : Measurable T) : Kernel Ω Ω₁ :=
  Kernel.deterministic T hT

/-- Unfolding equation for `rvKernel`. -/
theorem rvKernel_def {T : Ω → Ω₁} (hT : Measurable T) :
    rvKernel hT = Kernel.deterministic T hT := rfl

/-- Evaluation of `rvKernel hT` at a point `ω : Ω`. -/
@[simp, grind =]
theorem rvKernel_apply {T : Ω → Ω₁} (hT : Measurable T) (ω : Ω) :
    rvKernel hT ω = Measure.dirac (T ω) :=
  Kernel.deterministic_apply hT ω

/-- Evaluation of `rvKernel hT` on a measurable set `A`. -/
theorem rvKernel_apply' {T : Ω → Ω₁} (hT : Measurable T) (ω : Ω)
    {A : Set Ω₁} (hA : MeasurableSet A) :
    rvKernel hT ω A = A.indicator 1 (T ω) :=
  Kernel.deterministic_apply' hT ω hA

instance instIsMarkovKernelRvKernel {T : Ω → Ω₁} (hT : Measurable T) :
    IsMarkovKernel (rvKernel hT) := by
  rw [rvKernel_def]
  infer_instance

/-- The image of a measure `P` under the deterministic kernel `rvKernel hT` equals the
pushforward measure `P.map T`. -/
theorem kernelImage_rvKernel (P : Measure Ω) {T : Ω → Ω₁} (hT : Measurable T) :
    kernelImage P (rvKernel hT) = P.map T :=
  Measure.deterministic_comp_eq_map hT

/-- Composing a kernel `M₁` on the left with `rvKernel hX₂` equals the mapped kernel `M₁.map X₂`. -/
theorem rvKernel_comp_kernel (M₁ : Kernel Ω₁ Ω₂) {X₂ : Ω₂ → Ω₃} (hX₂ : Measurable X₂) :
    kernelComp (rvKernel hX₂) M₁ = M₁.map X₂ :=
  Kernel.deterministic_comp_eq_map hX₂ M₁

/-- Pointwise evaluation of `kernelComp (rvKernel hX₂) M₁` equals pushing forward `M₁ ω₁` along
`X₂`. -/
theorem rvKernel_comp_kernel_apply (M₁ : Kernel Ω₁ Ω₂) {X₂ : Ω₂ → Ω₃} (hX₂ : Measurable X₂)
    (ω₁ : Ω₁) :
    kernelComp (rvKernel hX₂) M₁ ω₁ = (M₁ ω₁).map X₂ := by
  rw [rvKernel_comp_kernel, Kernel.map_apply _ hX₂]

/-- Uniqueness of the composition-product of a finite measure and a finite kernel on measurable
rectangles. -/
theorem compProd_unique (P₁ : Measure Ω₁) [IsFiniteMeasure P₁]
    (M₁ M₂ : Kernel Ω₁ Ω₂) [IsFiniteKernel M₁]
    (h : ∀ {A₁ : Set Ω₁} {A₂ : Set Ω₂}, MeasurableSet A₁ → MeasurableSet A₂ →
      (P₁ ⊗ₘ M₁) (A₁ ×ˢ A₂) = (P₁ ⊗ₘ M₂) (A₁ ×ˢ A₂)) :
    P₁ ⊗ₘ M₁ = P₁ ⊗ₘ M₂ :=
  Measure.ext_prod h

/-- Disintegration of the joint distribution of `(X₁, X₂)` into the marginal of `X₁` and the
regular conditional distribution `condDistrib X₂ X₁ P`. -/
theorem condDistrib_compProd_eq [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (P : Measure Ω) [IsFiniteMeasure P]
    {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    P.map (fun ω ↦ (X₁ ω, X₂ ω)) = (P.map X₁) ⊗ₘ condDistrib X₂ X₁ P :=
  (compProd_map_condDistrib hX₁.aemeasurable hX₂.aemeasurable).symm

/-- Almost-everywhere uniqueness of the regular conditional distribution `condDistrib X₂ X₁ P`
with respect to the marginal distribution `P.map X₁`. -/
theorem condDistrib_ae_eq_of_compProd [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (P : Measure Ω) [IsFiniteMeasure P]
    {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {κ : Kernel Ω₁ Ω₂} [IsFiniteKernel κ]
    (hκ : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = (P.map X₁) ⊗ₘ κ) :
    condDistrib X₂ X₁ P =ᵐ[P.map X₁] κ :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX₁ hX₂ hκ

end MarkovKernels

/-! ### Bayesian Statistical Experiment, Posterior, and Posterior Predictive Distributions -/

section BayesianExperiment

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- Joint distribution `(Q ⊗ₘ P).map Prod.swap` on `Ω × Θ` of observation and parameter in a
Bayesian statistical experiment with prior `Q` and sampling kernel `P`. -/
noncomputable def bayesJoint (Q : Measure Θ) (P : Kernel Θ Ω) : Measure (Ω × Θ) :=
  (Q ⊗ₘ P).map Prod.swap

/-- Unfolding equation for `bayesJoint`. -/
theorem bayesJoint_def (Q : Measure Θ) (P : Kernel Θ Ω) :
    bayesJoint Q P = (Q ⊗ₘ P).map Prod.swap := rfl

instance instSFiniteBayesJoint (Q : Measure Θ) (P : Kernel Θ Ω) :
    SFinite (bayesJoint Q P) := by
  rw [bayesJoint_def]
  infer_instance

instance instIsFiniteMeasureBayesJoint (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsFiniteKernel P] :
    IsFiniteMeasure (bayesJoint Q P) := by
  rw [bayesJoint_def]
  infer_instance

instance instIsProbabilityMeasureBayesJoint (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    IsProbabilityMeasure (bayesJoint Q P) := by
  rw [bayesJoint_def]
  infer_instance

/-- Evaluation of `bayesJoint Q P` on a measurable rectangle `A ×ˢ T`. -/
theorem bayesJoint_apply_prod (Q : Measure Θ) (P : Kernel Θ Ω) [SFinite Q] [IsSFiniteKernel P]
    {A : Set Ω} {T : Set Θ} (hA : MeasurableSet A) (hT : MeasurableSet T) :
    bayesJoint Q P (A ×ˢ T) = ∫⁻ θ in T, P θ A ∂Q := by
  rw [bayesJoint_def, Measure.map_apply measurable_swap (hA.prod hT), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hT hA]

/-- The prior predictive (marginal) distribution `P ∘ₘ Q` on `Ω` induced by prior `Q` and
sampling kernel `P`. -/
noncomputable def priorPredictive (Q : Measure Θ) (P : Kernel Θ Ω) : Measure Ω :=
  P ∘ₘ Q

/-- Unfolding equation for `priorPredictive`. -/
theorem priorPredictive_def (Q : Measure Θ) (P : Kernel Θ Ω) :
    priorPredictive Q P = P ∘ₘ Q := rfl

/-- Evaluation of `priorPredictive Q P` on a measurable set `A`. -/
@[simp, grind =]
theorem priorPredictive_apply (Q : Measure Θ) (P : Kernel Θ Ω)
    {A : Set Ω} (hA : MeasurableSet A) :
    priorPredictive Q P A = ∫⁻ θ, P θ A ∂Q :=
  Measure.bind_apply hA P.aemeasurable

instance instSFinitePriorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [SFinite Q] [IsSFiniteKernel P] :
    SFinite (priorPredictive Q P) := by
  rw [priorPredictive_def]
  infer_instance

instance instIsFiniteMeasurePriorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsFiniteKernel P] :
    IsFiniteMeasure (priorPredictive Q P) := by
  rw [priorPredictive_def]
  infer_instance

instance instIsProbabilityMeasurePriorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsProbabilityMeasure Q] [IsMarkovKernel P] :
    IsProbabilityMeasure (priorPredictive Q P) := by
  rw [priorPredictive_def]
  infer_instance

/-- The first marginal of `bayesJoint Q P` is `priorPredictive Q P`. -/
@[simp]
theorem bayesJoint_fst (Q : Measure Θ) (P : Kernel Θ Ω) [SFinite Q] [IsSFiniteKernel P] :
    (bayesJoint Q P).fst = priorPredictive Q P := by
  rw [bayesJoint_def, Measure.fst_map_swap, Measure.snd_compProd, priorPredictive_def]

/-- Pushforward of `bayesJoint Q P` along `Prod.fst` equals `priorPredictive Q P`. -/
@[simp]
theorem map_fst_bayesJoint (Q : Measure Θ) (P : Kernel Θ Ω) [SFinite Q] [IsSFiniteKernel P] :
    (bayesJoint Q P).map Prod.fst = priorPredictive Q P :=
  bayesJoint_fst Q P

/-- The second marginal of `bayesJoint Q P` is the prior `Q`. -/
@[simp]
theorem bayesJoint_snd (Q : Measure Θ) (P : Kernel Θ Ω) [SFinite Q] [IsMarkovKernel P] :
    (bayesJoint Q P).snd = Q := by
  rw [bayesJoint_def, Measure.snd_map_swap, Measure.fst_compProd]

/-- Pushforward of `bayesJoint Q P` along `Prod.snd` equals `Q`. -/
@[simp]
theorem map_snd_bayesJoint (Q : Measure Θ) (P : Kernel Θ Ω) [SFinite Q] [IsMarkovKernel P] :
    (bayesJoint Q P).map Prod.snd = Q :=
  bayesJoint_snd Q P

/-- The posterior distribution kernel `P†Q : Kernel Ω Θ` given observation `ω : Ω` in a
Bayesian statistical experiment with prior `Q` and Markov kernel `P`. -/
noncomputable def posteriorKernel (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    Kernel Ω Θ :=
  P†Q

/-- Unfolding equation for `posteriorKernel`. -/
theorem posteriorKernel_def (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    posteriorKernel Q P = P†Q := rfl

instance instIsMarkovKernelPosteriorKernel (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    IsMarkovKernel (posteriorKernel Q P) := by
  rw [posteriorKernel_def]
  infer_instance

/-- Composing the posterior kernel with the prior predictive distribution recovers the prior `Q`. -/
@[simp]
theorem posteriorKernel_comp_priorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    (posteriorKernel Q P) ∘ₘ (priorPredictive Q P) = Q :=
  posterior_comp_self

/-- The posterior predictive distribution kernel `P ∘ₖ (P†Q) : Kernel Ω Ω` given observation
`ω : Ω`. -/
noncomputable def posteriorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    Kernel Ω Ω :=
  P ∘ₖ (P†Q)

/-- Unfolding equation for `posteriorPredictive`. -/
theorem posteriorPredictive_def (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    posteriorPredictive Q P = P ∘ₖ (P†Q) := rfl

/-- Evaluation of `posteriorPredictive Q P ω` on a measurable set `A`. -/
@[simp, grind =]
theorem posteriorPredictive_apply (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (ω : Ω) {A : Set Ω} (hA : MeasurableSet A) :
    posteriorPredictive Q P ω A = ∫⁻ θ, P θ A ∂(posteriorKernel Q P ω) :=
  Kernel.comp_apply' P (P†Q) ω hA

instance instIsMarkovKernelPosteriorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    IsMarkovKernel (posteriorPredictive Q P) := by
  rw [posteriorPredictive_def]
  infer_instance

/-- The prior predictive distribution is invariant under the posterior predictive kernel. -/
@[simp]
theorem posteriorPredictive_comp_priorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    (posteriorPredictive Q P) ∘ₘ (priorPredictive Q P) = priorPredictive Q P := by
  rw [posteriorPredictive_def, priorPredictive_def, ← Measure.comp_assoc, posterior_comp_self]

/-- Disintegration of `bayesJoint Q P` into `priorPredictive Q P` and `posteriorKernel Q P`. -/
theorem bayesJoint_eq_compProd_posterior (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P] :
    (priorPredictive Q P) ⊗ₘ (posteriorKernel Q P) = bayesJoint Q P :=
  compProd_posterior_eq_map_swap

/-- Almost-everywhere uniqueness of the posterior kernel from the disintegration identity. -/
theorem ae_eq_posteriorKernel_of_compProd_eq (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {η : Kernel Ω Θ} [IsFiniteKernel η]
    (h : (priorPredictive Q P) ⊗ₘ η = bayesJoint Q P) :
    η =ᵐ[priorPredictive Q P] posteriorKernel Q P :=
  ae_eq_posterior_of_compProd_eq h

/-- Lebesgue integration against `posteriorPredictive Q P ω` as an iterated integral via
`posteriorKernel Q P ω` and `P`. -/
theorem lintegral_posteriorPredictive (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (ω : Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω', f ω' ∂(posteriorPredictive Q P ω) =
      ∫⁻ θ, ∫⁻ ω', f ω' ∂(P θ) ∂(posteriorKernel Q P ω) :=
  Kernel.lintegral_comp P (P†Q) ω hf

/-- Bochner integration against `posteriorPredictive Q P ω` as an iterated integral via
`posteriorKernel Q P ω` and `P`. -/
theorem integral_posteriorPredictive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (ω : Ω) {f : Ω → E} (hf : Integrable f (posteriorPredictive Q P ω)) :
    ∫ ω', f ω' ∂(posteriorPredictive Q P ω) =
      ∫ θ, ∫ ω', f ω' ∂(P θ) ∂(posteriorKernel Q P ω) :=
  Kernel.integral_comp hf

/-! ### Bayes' Theorem for Densities -/

private lemma priorPredictive_eq_withDensity (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q]
    (μ : Measure Ω) [SigmaFinite μ] (p : Θ → Ω → ℝ≥0∞)
    (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, P θ = μ.withDensity (p θ)) :
    priorPredictive Q P = μ.withDensity (fun ω ↦ ∫⁻ θ, p θ ω ∂Q) := by
  ext A hA
  rw [priorPredictive_apply Q P hA, withDensity_apply _ hA]
  simp_rw [hP, withDensity_apply _ hA]
  exact lintegral_lintegral_swap hp.aemeasurable

private lemma ae_normalizer_lt_top (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsMarkovKernel P]
    (μ : Measure Ω) [SigmaFinite μ] (p : Θ → Ω → ℝ≥0∞)
    (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, P θ = μ.withDensity (p θ)) :
    ∀ᵐ ω ∂μ, (∫⁻ θ, p θ ω ∂Q) < ⊤ := by
  refine ae_lt_top hp.lintegral_prod_left ?_
  have h_univ : ∫⁻ ω, ∫⁻ θ, p θ ω ∂Q ∂μ = priorPredictive Q P Set.univ := by
    rw [priorPredictive_eq_withDensity Q P μ p hp hP, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  rw [h_univ]
  exact measure_ne_top (priorPredictive Q P) Set.univ

private lemma ennreal_mul_inv_mul_le (z c : ℝ≥0∞) (hz : z ≠ ∞) (hcz : c ≤ z) :
    z * (z⁻¹ * c) = c := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hc0 : c = 0 := nonpos_iff_eq_zero.mp hcz
    simp [hc0]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel hz0 hz, one_mul]

/-- Bayes' theorem for the posterior density: when `P θ = μ.withDensity (p θ)` for a jointly
measurable density `p : Θ → Ω → ℝ≥0∞` and a $\sigma$-finite measure `μ`, for
`(priorPredictive Q P)`-almost every `ω`, the posterior `posteriorKernel Q P ω` has `Q`-density
`θ ↦ (∫⁻ θ', p θ' ω ∂Q)⁻¹ * p θ ω`. -/
theorem posterior_withDensity_eq (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (μ : Measure Ω) [SigmaFinite μ] (p : Θ → Ω → ℝ≥0∞)
    (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, P θ = μ.withDensity (p θ)) :
    ∀ᵐ ω ∂(priorPredictive Q P),
      posteriorKernel Q P ω =
        Q.withDensity (fun θ ↦ (∫⁻ θ', p θ' ω ∂Q)⁻¹ * p θ ω) := by
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ θ, p θ ω ∂Q
  have hZ : Measurable Z := hp.lintegral_prod_left
  let q : Ω → Θ → ℝ≥0∞ := fun ω θ ↦ (Z ω)⁻¹ * p θ ω
  have hq : Measurable (Function.uncurry q) :=
    ((measurable_inv.comp hZ).comp measurable_fst).mul (hp.comp measurable_swap)
  let η : Kernel Ω Θ := Kernel.withDensity (Kernel.const Ω Q) q
  have hη_fin : IsFiniteKernel η := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun ω ↦ ?_⟩⟩
    rw [Kernel.withDensity_apply' _ hq ω Set.univ, Measure.restrict_univ, Kernel.const_apply]
    simp_rw [q]
    rw [lintegral_const_mul _ hp.of_uncurry_right]
    exact ENNReal.inv_mul_le_one (Z ω)
  have h_comp : (priorPredictive Q P) ⊗ₘ η = bayesJoint Q P := by
    refine Measure.ext_prod fun {A} {T} hA hT ↦ ?_
    rw [Measure.compProd_apply_prod hA hT, bayesJoint_apply_prod Q P hA hT]
    rw [priorPredictive_eq_withDensity Q P μ p hp hP]
    have hη_meas : Measurable (fun ω ↦ η ω T) := η.measurable_coe hT
    rw [← lintegral_indicator hA,
      lintegral_withDensity_eq_lintegral_mul _ hZ (hη_meas.indicator hA)]
    have h_ind :
        (fun ω ↦ (Z * A.indicator (fun ω ↦ η ω T)) ω) =
          A.indicator (fun ω ↦ Z ω * η ω T) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [h_ind, lintegral_indicator hA]
    have h_ae : ∀ᵐ ω ∂(μ.restrict A), Z ω * η ω T = ∫⁻ θ in T, p θ ω ∂Q := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_normalizer_lt_top Q P μ p hp hP] with ω hω_lt
      rw [Kernel.withDensity_apply' _ hq ω T, Kernel.const_apply]
      simp_rw [q]
      rw [lintegral_const_mul _ hp.of_uncurry_right]
      exact ennreal_mul_inv_mul_le (Z ω) _ hω_lt.ne (setLIntegral_le_lintegral T _)
    rw [lintegral_congr_ae h_ae]
    simp_rw [hP, withDensity_apply _ hA]
    exact lintegral_lintegral_swap (hp.comp measurable_swap).aemeasurable
  have h_post : η =ᵐ[priorPredictive Q P] posteriorKernel Q P :=
    ae_eq_posteriorKernel_of_compProd_eq Q P h_comp
  filter_upwards [h_post] with ω hω
  rw [← hω, Kernel.withDensity_apply _ hq, Kernel.const_apply]

/-- Bayes' theorem for the posterior predictive density: under the hypotheses of
`posterior_withDensity_eq`, for `(priorPredictive Q P)`-almost every `ω`, the posterior predictive
measure `posteriorPredictive Q P ω` has `μ`-density
`ω' ↦ ∫⁻ θ, p θ ω' * ((∫⁻ θ', p θ' ω ∂Q)⁻¹ * p θ ω) ∂Q`. -/
theorem posteriorPredictive_withDensity_eq (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (μ : Measure Ω) [SigmaFinite μ] (p : Θ → Ω → ℝ≥0∞)
    (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, P θ = μ.withDensity (p θ)) :
    ∀ᵐ ω ∂(priorPredictive Q P),
      posteriorPredictive Q P ω =
        μ.withDensity (fun ω' ↦ ∫⁻ θ, p θ ω' * ((∫⁻ θ', p θ' ω ∂Q)⁻¹ * p θ ω) ∂Q) := by
  filter_upwards [posterior_withDensity_eq Q P μ p hp hP] with ω hω
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ θ, p θ ω ∂Q
  let q : Θ → ℝ≥0∞ := fun θ ↦ (Z ω)⁻¹ * p θ ω
  have hq : Measurable q := measurable_const.mul hp.of_uncurry_right
  ext A hA
  rw [posteriorPredictive_apply Q P ω hA, hω]
  simp_rw [hP, withDensity_apply _ hA]
  change (∫⁻ θ, ∫⁻ a in A, p θ a ∂μ ∂Q.withDensity q) =
    ∫⁻ ω' in A, ∫⁻ θ, p θ ω' * q θ ∂Q ∂μ
  have h_inner_meas : Measurable (fun θ ↦ ∫⁻ a in A, p θ a ∂μ) :=
    hp.lintegral_prod_right (ν := μ.restrict A)
  rw [lintegral_withDensity_eq_lintegral_mul _ hq h_inner_meas]
  have h_eq :
      (fun θ ↦ (q * fun θ ↦ ∫⁻ ω' in A, p θ ω' ∂μ) θ) =
        fun θ ↦ ∫⁻ ω' in A, p θ ω' * q θ ∂μ := by
    ext θ
    rw [Pi.mul_apply, mul_comm, ← lintegral_mul_const _ hp.of_uncurry_left]
  rw [h_eq, lintegral_lintegral_swap]
  exact (hp.mul (hq.comp measurable_fst)).aemeasurable

end BayesianExperiment

/-! ### Posterior Predictive Mean and Squared-Error Bayes Optimality -/

section BayesOptimality

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- The posterior predictive mean `∫ ω', X ω' ∂(posteriorPredictive Q P ω)` of a real-valued
statistic `X : Ω → ℝ` given observation `ω : Ω`. -/
noncomputable def posteriorPredictiveMean (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (X : Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ ω', X ω' ∂(posteriorPredictive Q P ω)

/-- Unfolding equation for `posteriorPredictiveMean`. -/
theorem posteriorPredictiveMean_def (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (X : Ω → ℝ) :
    posteriorPredictiveMean Q P X = fun ω ↦ ∫ ω', X ω' ∂(posteriorPredictive Q P ω) := rfl

/-- Evaluation of `posteriorPredictiveMean` at a point `ω : Ω`. -/
@[simp, grind =]
theorem posteriorPredictiveMean_apply (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    (X : Ω → ℝ) (ω : Ω) :
    posteriorPredictiveMean Q P X ω = ∫ ω', X ω' ∂(posteriorPredictive Q P ω) := rfl

private lemma aestronglyMeasurable_fst_of_compProd (μ : Measure Ω) [SFinite μ] (κ : Kernel Ω Θ)
    [IsMarkovKernel κ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable (fun z : Ω × Θ ↦ X z.1) (μ ⊗ₘ κ)) :
    AEStronglyMeasurable X μ := by
  let g : Ω × Θ → ℝ := hX.mk (fun z : Ω × Θ ↦ X z.1)
  have hg : StronglyMeasurable g := hX.stronglyMeasurable_mk
  have hae : ∀ᵐ ω ∂μ, ∀ᵐ θ ∂(κ ω), X ω = g (ω, θ) := Measure.ae_ae_of_ae_compProd hX.ae_eq_mk
  let gTrunc : ℕ → Ω × Θ → ℝ := fun n z ↦ max (-(n : ℝ)) (min (n : ℝ) (g z))
  have hgTrunc : ∀ n, StronglyMeasurable (gTrunc n) := fun n ↦
    ((continuous_const.max (continuous_const.min continuous_id)).measurable.comp
      hg.measurable).stronglyMeasurable
  let h : ℕ → Ω → ℝ := fun n ω ↦ ∫ θ, gTrunc n (ω, θ) ∂(κ ω)
  have hh : ∀ n, StronglyMeasurable (h n) := fun n ↦ (hgTrunc n).integral_kernel_prod_right
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hh n).aestronglyMeasurable) ?_
  filter_upwards [hae] with ω hω
  have h_eq : ∀ n, h n ω = max (-(n : ℝ)) (min (n : ℝ) (X ω)) := by
    intro n
    have h_ae_n : (fun θ ↦ gTrunc n (ω, θ)) =ᵐ[κ ω]
        fun _ ↦ max (-(n : ℝ)) (min (n : ℝ) (X ω)) := by
      filter_upwards [hω] with θ hθ
      simp [gTrunc, hθ]
    have h_int_def : h n ω = ∫ θ, gTrunc n (ω, θ) ∂(κ ω) := rfl
    rw [h_int_def, integral_congr_ae h_ae_n, integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_mul]
  simp_rw [h_eq]
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈|X ω|⌉₊) fun n hn ↦ ?_
  have habs : |X ω| ≤ (n : ℝ) := Nat.le_of_ceil_le hn
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  rw [min_eq_right hhigh, max_eq_right hlow]

private lemma integrable_priorPredictive_of_bayesJoint (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {X : Ω → ℝ} (hX : Integrable (fun z : Ω × Θ ↦ X z.1) (bayesJoint Q P)) :
    Integrable X (priorPredictive Q P) := by
  have hX' : Integrable (fun z : Ω × Θ ↦ X z.1)
      ((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
    rwa [bayesJoint_eq_compProd_posterior]
  have hasm : AEStronglyMeasurable X (priorPredictive Q P) :=
    aestronglyMeasurable_fst_of_compProd (priorPredictive Q P) (posteriorKernel Q P)
      hX'.aestronglyMeasurable
  rw [← map_fst_bayesJoint Q P] at hasm ⊢
  exact (integrable_map_measure hasm measurable_fst.aemeasurable).mpr hX

/-- When `z ↦ X z.1` is `bayesJoint Q P`-integrable, the posterior predictive mean
`posteriorPredictiveMean Q P X` agrees `(priorPredictive Q P)`-almost everywhere with the posterior
expectation `ω ↦ ∫ θ, (∫ ω', X ω' ∂(P θ)) ∂(posteriorKernel Q P ω)`. -/
theorem posteriorPredictiveMean_ae_eq_condExp (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {X : Ω → ℝ} (hX : Integrable (fun z : Ω × Θ ↦ X z.1) (bayesJoint Q P)) :
    posteriorPredictiveMean Q P X =ᵐ[priorPredictive Q P]
      fun ω ↦ ∫ θ, (∫ ω', X ω' ∂(P θ)) ∂(posteriorKernel Q P ω) := by
  have h_prior : Integrable X ((posteriorPredictive Q P) ∘ₘ (priorPredictive Q P)) := by
    rw [posteriorPredictive_comp_priorPredictive]
    exact integrable_priorPredictive_of_bayesJoint Q P hX
  filter_upwards [Measure.ae_integrable_of_integrable_comp h_prior] with ω hω
  exact integral_posteriorPredictive Q P ω hω

private lemma pointwise_integral_sq_sub_integral_le {ν : Measure Θ} [IsProbabilityMeasure ν]
    {f : Θ → ℝ} (hf : Integrable f ν) {c : ℝ} (hc : Integrable (fun θ ↦ (c - f θ) ^ 2) ν) :
    Integrable (fun θ ↦ ((∫ θ', f θ' ∂ν) - f θ) ^ 2) ν ∧
      ∫ θ, ((∫ θ', f θ' ∂ν) - f θ) ^ 2 ∂ν ≤ ∫ θ, (c - f θ) ^ 2 ∂ν := by
  set m : ℝ := ∫ θ', f θ' ∂ν
  have hm_int : Integrable (fun θ ↦ (m - f θ) ^ 2) ν := by
    have h_eq : (fun θ ↦ (m - f θ) ^ 2) =
        fun θ ↦ (c - f θ) ^ 2 - (c - m) ^ 2 - 2 * (c - m) * (m - f θ) := by
      ext θ
      ring
    rw [h_eq]
    exact ((hc.sub (integrable_const _)).sub
      (((integrable_const m).sub hf).const_mul (2 * (c - m))))
  refine ⟨hm_int, ?_⟩
  have h_diff_eq : (fun θ ↦ (c - f θ) ^ 2 - (m - f θ) ^ 2) =
      fun θ ↦ (c - m) ^ 2 + (2 * (c - m)) * (m - f θ) := by
    ext θ
    ring
  have h_zero : ∫ θ, m - f θ ∂ν = 0 := by
    rw [integral_sub (integrable_const m) hf, integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have h_lin : Integrable (fun θ ↦ (2 * (c - m)) * (m - f θ)) ν :=
    ((integrable_const m).sub hf).const_mul (2 * (c - m))
  have h_nonneg : 0 ≤ ∫ θ, (c - f θ) ^ 2 ∂ν - ∫ θ, (m - f θ) ^ 2 ∂ν := by
    rw [← integral_sub hc hm_int, h_diff_eq,
      integral_add (integrable_const _) h_lin,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, h_zero, mul_zero, add_zero]
    exact sq_nonneg (c - m)
  linarith

private lemma pointwise_lintegral_sq_sub_integral_le {ν : Measure Θ} [IsProbabilityMeasure ν]
    {f : Θ → ℝ} (hf : Integrable f ν) (c : ℝ) :
    ∫⁻ θ, ENNReal.ofReal (((∫ θ', f θ' ∂ν) - f θ) ^ 2) ∂ν ≤
      ∫⁻ θ, ENNReal.ofReal ((c - f θ) ^ 2) ∂ν := by
  by_cases htop : ∫⁻ θ, ENNReal.ofReal ((c - f θ) ^ 2) ∂ν = ∞
  · rw [htop]
    exact le_top
  · have hc_int : Integrable (fun θ ↦ (c - f θ) ^ 2) ν := by
      refine ⟨((aestronglyMeasurable_const.sub hf.aestronglyMeasurable).pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have h_eq : (fun θ ↦ ‖(c - f θ) ^ 2‖ₑ) = fun θ ↦ ENNReal.ofReal ((c - f θ) ^ 2) := by
        ext θ
        exact Real.eNorm_of_nonneg (sq_nonneg _)
      rw [h_eq]
      exact lt_top_iff_ne_top.mpr htop
    obtain ⟨hm_int, h_le⟩ := pointwise_integral_sq_sub_integral_le hf hc_int
    rw [← ofReal_integral_eq_lintegral_ofReal hm_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hc_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h_le

private lemma integrable_posteriorMean_of_bayesJoint (Q : Measure Θ) (P : Kernel Θ Ω)
    [IsFiniteMeasure Q] [IsMarkovKernel P]
    {X : Ω → ℝ} (hX : Integrable (fun z : Ω × Θ ↦ X z.1) (bayesJoint Q P)) :
    Integrable (fun θ ↦ ∫ ω', X ω' ∂(P θ)) Q := by
  have hX_QP : Integrable (fun p : Θ × Ω ↦ X p.2) (Q ⊗ₘ P) := by
    rw [bayesJoint_def] at hX
    exact (integrable_map_measure hX.aestronglyMeasurable measurable_swap.aemeasurable).mp hX
  exact hX_QP.integral_compProd

/-- Extended-real squared-error Bayes optimality of `posteriorPredictiveMean Q P X`: among all
measurable estimators `d : Ω → ℝ` (with no integrability assumption on `d`), the posterior
predictive mean minimizes expected squared error in estimating `θ ↦ ∫ ω', X ω' ∂(P θ)` under
`bayesJoint Q P`. -/
theorem lintegral_sq_sub_posteriorPredictiveMean_le (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {X : Ω → ℝ} (hX : Integrable (fun z : Ω × Θ ↦ X z.1) (bayesJoint Q P))
    {d : Ω → ℝ} (hd : Measurable d) :
    ∫⁻ z : Ω × Θ,
        ENNReal.ofReal ((posteriorPredictiveMean Q P X z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2)
        ∂(bayesJoint Q P) ≤
      ∫⁻ z : Ω × Θ, ENNReal.ofReal ((d z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2) ∂(bayesJoint Q P) := by
  let f : Θ → ℝ := fun θ ↦ ∫ ω', X ω' ∂(P θ)
  let m : Ω → ℝ := posteriorPredictiveMean Q P X
  have hf_int : Integrable f Q := integrable_posteriorMean_of_bayesJoint Q P hX
  let f₀ : Θ → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀ : StronglyMeasurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_eq : f =ᵐ[Q] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  let m₀ : Ω → ℝ := fun ω ↦ ∫ θ, f₀ θ ∂(posteriorKernel Q P ω)
  have hm₀ : StronglyMeasurable m₀ := hf₀.integral_kernel
  have hf_ae_post : ∀ᵐ ω ∂(priorPredictive Q P), f =ᵐ[posteriorKernel Q P ω] f₀ := by
    refine Measure.ae_ae_of_ae_comp ?_
    rwa [posteriorKernel_comp_priorPredictive]
  have hm_eq : m =ᵐ[priorPredictive Q P] m₀ := by
    filter_upwards [posteriorPredictiveMean_ae_eq_condExp Q P hX, hf_ae_post] with ω hω₁ hω₂
    exact hω₁.trans (integral_congr_ae hω₂)
  have h_qmp_snd : QuasiMeasurePreserving Prod.snd (bayesJoint Q P) Q :=
    ⟨measurable_snd.aemeasurable, by rw [map_snd_bayesJoint]⟩
  have h_qmp_fst : QuasiMeasurePreserving Prod.fst (bayesJoint Q P) (priorPredictive Q P) :=
    ⟨measurable_fst.aemeasurable, by rw [map_fst_bayesJoint]⟩
  have hf_joint : (fun z : Ω × Θ ↦ f z.2) =ᵐ[bayesJoint Q P] fun z ↦ f₀ z.2 :=
    h_qmp_snd.ae_eq_comp hf_eq
  have hm_joint : (fun z : Ω × Θ ↦ m z.1) =ᵐ[bayesJoint Q P] fun z ↦ m₀ z.1 :=
    h_qmp_fst.ae_eq_comp hm_eq
  have h_lhs_eq :
      ∫⁻ z : Ω × Θ, ENNReal.ofReal ((m z.1 - f z.2) ^ 2) ∂(bayesJoint Q P) =
        ∫⁻ z : Ω × Θ, ENNReal.ofReal ((m₀ z.1 - f₀ z.2) ^ 2)
          ∂((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
    rw [bayesJoint_eq_compProd_posterior]
    refine lintegral_congr_ae ?_
    filter_upwards [hm_joint, hf_joint] with z hz₁ hz₂
    rw [hz₁, hz₂]
  have h_rhs_eq :
      ∫⁻ z : Ω × Θ, ENNReal.ofReal ((d z.1 - f z.2) ^ 2) ∂(bayesJoint Q P) =
        ∫⁻ z : Ω × Θ, ENNReal.ofReal ((d z.1 - f₀ z.2) ^ 2)
          ∂((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
    rw [bayesJoint_eq_compProd_posterior]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_joint] with z hz
    rw [hz]
  rw [h_lhs_eq, h_rhs_eq,
    Measure.lintegral_compProd (by fun_prop), Measure.lintegral_compProd (by fun_prop)]
  have hf₀_Q : Integrable f₀ Q := hf_int.congr hf_eq
  have hf₀_joint : Integrable (fun z : Ω × Θ ↦ f₀ z.2) (bayesJoint Q P) := by
    have hasm_snd : AEStronglyMeasurable f₀ ((bayesJoint Q P).map Prod.snd) := by
      rw [map_snd_bayesJoint]
      exact hf₀.aestronglyMeasurable
    have hint_snd : Integrable f₀ ((bayesJoint Q P).map Prod.snd) := by
      rw [map_snd_bayesJoint]
      exact hf₀_Q
    exact (integrable_map_measure hasm_snd measurable_snd.aemeasurable).mp hint_snd
  have hf₀_comp : Integrable (fun z : Ω × Θ ↦ f₀ z.2)
      ((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
    rwa [bayesJoint_eq_compProd_posterior]
  refine lintegral_mono_ae ?_
  filter_upwards [hf₀_comp.ae_of_compProd] with ω hω
  exact pointwise_lintegral_sq_sub_integral_le hω (d ω)

/-- Bochner squared-error Bayes optimality of `posteriorPredictiveMean Q P X`: when
`z ↦ (d z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2` is `bayesJoint Q P`-integrable, the posterior predictive
mean achieves at most the Bayes risk of `d`. -/
theorem integral_sq_sub_posteriorPredictiveMean_le (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {X : Ω → ℝ} (hX : Integrable (fun z : Ω × Θ ↦ X z.1) (bayesJoint Q P))
    {d : Ω → ℝ}
    (hd : Integrable (fun z : Ω × Θ ↦ (d z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2) (bayesJoint Q P)) :
    ∫ z : Ω × Θ, (posteriorPredictiveMean Q P X z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2
        ∂(bayesJoint Q P) ≤
      ∫ z : Ω × Θ, (d z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2 ∂(bayesJoint Q P) := by
  let f : Θ → ℝ := fun θ ↦ ∫ ω', X ω' ∂(P θ)
  let m : Ω → ℝ := posteriorPredictiveMean Q P X
  have hf_int : Integrable f Q := integrable_posteriorMean_of_bayesJoint Q P hX
  let f₀ : Θ → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀ : StronglyMeasurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_eq : f =ᵐ[Q] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  let m₀ : Ω → ℝ := fun ω ↦ ∫ θ, f₀ θ ∂(posteriorKernel Q P ω)
  have hm₀ : StronglyMeasurable m₀ := hf₀.integral_kernel
  have hf_ae_post : ∀ᵐ ω ∂(priorPredictive Q P), f =ᵐ[posteriorKernel Q P ω] f₀ := by
    refine Measure.ae_ae_of_ae_comp ?_
    rwa [posteriorKernel_comp_priorPredictive]
  have hm_eq : m =ᵐ[priorPredictive Q P] m₀ := by
    filter_upwards [posteriorPredictiveMean_ae_eq_condExp Q P hX, hf_ae_post] with ω hω₁ hω₂
    exact hω₁.trans (integral_congr_ae hω₂)
  have h_qmp_snd : QuasiMeasurePreserving Prod.snd (bayesJoint Q P) Q :=
    ⟨measurable_snd.aemeasurable, by rw [map_snd_bayesJoint]⟩
  have h_qmp_fst : QuasiMeasurePreserving Prod.fst (bayesJoint Q P) (priorPredictive Q P) :=
    ⟨measurable_fst.aemeasurable, by rw [map_fst_bayesJoint]⟩
  have hf_joint : (fun z : Ω × Θ ↦ f z.2) =ᵐ[bayesJoint Q P] fun z ↦ f₀ z.2 :=
    h_qmp_snd.ae_eq_comp hf_eq
  have hm_joint : (fun z : Ω × Θ ↦ m z.1) =ᵐ[bayesJoint Q P] fun z ↦ m₀ z.1 :=
    h_qmp_fst.ae_eq_comp hm_eq
  have hf_joint_int : Integrable (fun z : Ω × Θ ↦ f z.2) (bayesJoint Q P) := by
    have hasm_snd : AEStronglyMeasurable f ((bayesJoint Q P).map Prod.snd) := by
      rw [map_snd_bayesJoint]
      exact hf_int.aestronglyMeasurable
    have hint_snd : Integrable f ((bayesJoint Q P).map Prod.snd) := by
      rw [map_snd_bayesJoint]
      exact hf_int
    exact (integrable_map_measure hasm_snd measurable_snd.aemeasurable).mp hint_snd
  have hf_comp : Integrable (fun z : Ω × Θ ↦ f z.2)
      ((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
    rwa [bayesJoint_eq_compProd_posterior]
  have hd_comp : Integrable (fun z : Ω × Θ ↦ (d z.1 - f z.2) ^ 2)
      ((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
    rwa [bayesJoint_eq_compProd_posterior]
  have h_ae_opt : ∀ᵐ ω ∂(priorPredictive Q P),
      Integrable (fun θ ↦ (m ω - f θ) ^ 2) (posteriorKernel Q P ω) ∧
        ∫ θ, (m ω - f θ) ^ 2 ∂(posteriorKernel Q P ω) ≤
          ∫ θ, (d ω - f θ) ^ 2 ∂(posteriorKernel Q P ω) := by
    filter_upwards [hf_comp.ae_of_compProd, hd_comp.ae_of_compProd,
      posteriorPredictiveMean_ae_eq_condExp Q P hX] with ω hωf hωd hωm
    simp_rw [Kernel.prodMkLeft_apply] at hωf hωd
    have h_pt := pointwise_integral_sq_sub_integral_le hωf hωd
    have h_m_eq : ∫ θ', f θ' ∂(posteriorKernel Q P ω) = m ω := hωm.symm
    rwa [h_m_eq] at h_pt
  have hm_joint_int : Integrable (fun z : Ω × Θ ↦ (m z.1 - f z.2) ^ 2) (bayesJoint Q P) := by
    have hasm : AEStronglyMeasurable (fun z : Ω × Θ ↦ (m z.1 - f z.2) ^ 2) (bayesJoint Q P) := by
      refine ⟨fun z ↦ (m₀ z.1 - f₀ z.2) ^ 2, by fun_prop, ?_⟩
      filter_upwards [hm_joint, hf_joint] with z hz₁ hz₂
      rw [hz₁, hz₂]
    refine ⟨hasm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_enorm_eq :
        ∫⁻ z : Ω × Θ, ‖(m z.1 - f z.2) ^ 2‖ₑ ∂(bayesJoint Q P) =
          ∫⁻ z : Ω × Θ, ENNReal.ofReal ((m₀ z.1 - f₀ z.2) ^ 2)
            ∂((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
      rw [bayesJoint_eq_compProd_posterior]
      refine lintegral_congr_ae ?_
      filter_upwards [hm_joint, hf_joint] with z hz₁ hz₂
      rw [Real.eNorm_of_nonneg (sq_nonneg _), hz₁, hz₂]
    rw [h_enorm_eq, Measure.lintegral_compProd (by fun_prop)]
    have h_le_d :
        ∫⁻ ω, ∫⁻ θ, ENNReal.ofReal ((m₀ ω - f₀ θ) ^ 2) ∂(posteriorKernel Q P ω)
            ∂(priorPredictive Q P) ≤
          ∫⁻ ω, ENNReal.ofReal (∫ θ, (d ω - f θ) ^ 2 ∂(posteriorKernel Q P ω))
            ∂(priorPredictive Q P) := by
      refine lintegral_mono_ae ?_
      filter_upwards [h_ae_opt, hm_eq, hf_ae_post] with ω ⟨hωm_int, hω_le⟩ hωm₀ hωf₀
      have h_inner :
          (fun θ ↦ ENNReal.ofReal ((m₀ ω - f₀ θ) ^ 2)) =ᵐ[posteriorKernel Q P ω]
            fun θ ↦ ENNReal.ofReal ((m ω - f θ) ^ 2) := by
        filter_upwards [hωf₀] with θ hθ
        rw [hωm₀, hθ]
      rw [lintegral_congr_ae h_inner,
        ← ofReal_integral_eq_lintegral_ofReal hωm_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hω_le
    refine h_le_d.trans_lt ?_
    have hd_iter :
        Integrable (fun ω ↦ ∫ θ, (d ω - f θ) ^ 2 ∂(posteriorKernel Q P ω))
          (priorPredictive Q P) :=
      hd_comp.integral_compProd
    rw [← ofReal_integral_eq_lintegral_ofReal hd_iter
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hm_comp : Integrable (fun z : Ω × Θ ↦ (m z.1 - f z.2) ^ 2)
      ((priorPredictive Q P) ⊗ₘ (posteriorKernel Q P)) := by
    rwa [bayesJoint_eq_compProd_posterior]
  rw [← bayesJoint_eq_compProd_posterior,
    Measure.integral_compProd hm_comp, Measure.integral_compProd hd_comp]
  refine integral_mono_ae hm_comp.integral_compProd hd_comp.integral_compProd ?_
  filter_upwards [h_ae_opt] with ω hω
  exact hω.2

/-- Fixed-event squared-error Bayes optimality of the posterior predictive distribution: for every
measurable event `A : Set Ω` and every Markov kernel `M : Kernel Ω Ω`, the posterior predictive
probability `(posteriorPredictive Q P z.1).real A` minimizes expected squared error in estimating
`z.2 ↦ (P z.2).real A` under `bayesJoint Q P`. -/
theorem integral_sq_sub_posteriorPredictive_event_le (Q : Measure Θ) (P : Kernel Θ Ω)
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel P]
    {A : Set Ω} (hA : MeasurableSet A) (M : Kernel Ω Ω) [IsMarkovKernel M] :
    ∫ z : Ω × Θ, ((posteriorPredictive Q P z.1).real A - (P z.2).real A) ^ 2
        ∂(bayesJoint Q P) ≤
      ∫ z : Ω × Θ, ((M z.1).real A - (P z.2).real A) ^ 2 ∂(bayesJoint Q P) := by
  let X : Ω → ℝ := A.indicator 1
  have hX_meas : Measurable X := measurable_const.indicator hA
  have hX_int : Integrable (fun z : Ω × Θ ↦ X z.1) (bayesJoint Q P) := by
    refine Integrable.of_bound (hX_meas.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_indicator_eq_indicator_norm]
    simp only [Pi.one_apply, norm_one]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z.1
  let d : Ω → ℝ := fun ω ↦ (M ω).real A
  have hd_meas : Measurable d := (M.measurable_coe hA).ennreal_toReal
  have hP_meas : Measurable (fun θ ↦ ∫ ω', X ω' ∂(P θ)) := by
    have h_eq : (fun θ ↦ ∫ ω', X ω' ∂(P θ)) = fun θ ↦ (P θ).real A := by
      ext θ
      exact integral_indicator_one hA
    rw [h_eq]
    exact (P.measurable_coe hA).ennreal_toReal
  have hd_int :
      Integrable (fun z : Ω × Θ ↦ (d z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2) (bayesJoint Q P) := by
    have h_sq_meas :
        Measurable (fun z : Ω × Θ ↦ (d z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2) :=
      ((hd_meas.comp measurable_fst).sub (hP_meas.comp measurable_snd)).pow_const 2
    refine Integrable.of_bound h_sq_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    have h_inner : ∫ ω', X ω' ∂(P z.2) = (P z.2).real A := integral_indicator_one hA
    rw [h_inner, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ d z.1 := measureReal_nonneg
    have h2 : d z.1 ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ (P z.2).real A := measureReal_nonneg
    have h4 : (P z.2).real A ≤ 1 := measureReal_le_one
    nlinarith
  have h_opt := integral_sq_sub_posteriorPredictiveMean_le Q P hX_int hd_int
  have h_lhs :
      (fun z : Ω × Θ ↦ (posteriorPredictiveMean Q P X z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2) =
        fun z : Ω × Θ ↦ ((posteriorPredictive Q P z.1).real A - (P z.2).real A) ^ 2 := by
    ext z
    rw [posteriorPredictiveMean_apply, integral_indicator_one hA, integral_indicator_one hA]
  have h_rhs :
      (fun z : Ω × Θ ↦ (d z.1 - ∫ ω', X ω' ∂(P z.2)) ^ 2) =
        fun z : Ω × Θ ↦ ((M z.1).real A - (P z.2).real A) ^ 2 := by
    ext z
    rw [integral_indicator_one hA]
  rwa [h_lhs, h_rhs] at h_opt

end BayesOptimality

end Papers.arxiv_2207_09573

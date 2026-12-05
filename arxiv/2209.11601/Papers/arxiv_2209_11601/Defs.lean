module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiu Hart, Yosef Rinott, "Posterior
   Probabilities: Dominance and Optimism", arXiv:2209.11601 (v1),
   https://arxiv.org/abs/2209.11601, DOI: https://doi.org/10.1016/j.econlet.2020.109352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Probability.Coupling.StrictStochasticOrder
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Posterior

/-!
# Bayesian Signaling Structures, Posterior Probabilities, and Likelihood-Ratio Dominance

Core definitions and foundational API for Sergiu Hart and Yosef Rinott,
*"Posterior Probabilities: Dominance and Optimism"*, `arXiv:2209.11601v1`
(*Economics Letters* 194, September 2020, Article 109352).

## Main declarations

* `Papers.arxiv_2209_11601.posteriorProb`: Bayes posterior probability $Q_\Gamma(s)$ of an event
  $\Gamma \subseteq \Theta$ given signal $s \in S$ under prior $\pi$ and Markov kernel $\sigma$.
* `Papers.arxiv_2209_11601.posteriorLaw`: pushforward law $(Q_\Gamma, \mu)$ on $\mathbb{R}$
  induced by a signal measure $\mu$.
* `Papers.arxiv_2209_11601.IsUninformativeAbout`: predicate expressing that $(S, \sigma)$ is
  completely uninformative about $\Gamma$ under $\pi$.
* `Papers.arxiv_2209_11601.LawLRDominated`, `Papers.arxiv_2209_11601.LawStrictLRDominated`:
  weak and strict likelihood-ratio orders on discrete probability laws via
  `ProbabilityTheory.IsLikelihoodRatioDominated`, with transitivity, antisymmetry, implication to
  `ProbabilityTheory.IsStochasticallyDominated`, conditional-expectation characterization, and
  binary-support equivalence.
* `Papers.arxiv_2209_11601.HasMLRP`: monotone likelihood ratio property for signaling kernels.
* `Papers.arxiv_2209_11601.IsGammaOptimistic`,
  `Papers.arxiv_2209_11601.IsGammaStrengthening`,
  `Papers.arxiv_2209_11601.IsGammaPessimistic`,
  `Papers.arxiv_2209_11601.IsMonotonicOptimistic`,
  `Papers.arxiv_2209_11601.IsMonotonicStrengthening`: optimism, pessimism, and strengthening
  notions from Section 2 and Subsection 2.1.
* `Papers.arxiv_2209_11601.pmfVec`: real probability vector representation `θ ↦ π.real {θ}`
  supporting convex-hull formulations.

## Source correspondence

* `2.tex`: Section 1 (lines 118–187), Section 2 (lines 303–339),
  Subsection 2.1 (lines 376–408).
* `3.tex`: Remark on binary random variables (lines 73–77),
  Remark (b) on $\Gamma$-pessimism (lines 180–189), cross-multiplication convention (lines
  240–241).

## Formalization Notes

None in this foundational definitions module.
-/

public section

namespace Papers.arxiv_2209_11601

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

/-! ### Finite discrete measure helpers -/

section DiscreteHelpers

private lemma measureReal_eq_sum_singletons {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) :
    μ.real A = ∑ a : α, A.indicator (fun a ↦ μ.real {a}) a := by
  classical
  have hA : A = ⋃ a ∈ Finset.univ.filter (· ∈ A), ({a} : Set α) := by
    ext x; simp
  have hdisj :
      (Finset.univ.filter (· ∈ A) : Set α).PairwiseDisjoint (fun a ↦ ({a} : Set α)) :=
    fun x _ y _ hxy ↦ disjoint_singleton.2 hxy
  have hm : μ A = ∑ a ∈ Finset.univ.filter (· ∈ A), μ {a} := by
    conv_lhs => rw [hA]
    exact measure_biUnion_finset hdisj fun a _ ↦ measurableSet_singleton a
  rw [measureReal_def, hm, ENNReal.toReal_sum fun a _ ↦ measure_ne_top μ {a}, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A <;> simp [ha, measureReal_def]

private lemma measureReal_univ_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    μ.real univ = ∑ a : α, μ.real {a} := by
  rw [measureReal_eq_sum_singletons]
  simp

private lemma comp_apply_singleton_real {Θ S : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ] (s : S) :
    (σ ∘ₘ π).real {s} = ∑ θ : Θ, π.real {θ} * (σ θ).real {s} := by
  have hsum : (σ ∘ₘ π) {s} = ∑ θ : Θ, π {θ} * σ θ {s} := by
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton s),
      tsum_fintype]
    simp [smul_eq_mul]
  rw [measureReal_def, hsum, ENNReal.toReal_sum fun θ _ ↦
    ENNReal.mul_ne_top (measure_ne_top π _) (measure_ne_top (σ θ) _)]
  exact Finset.sum_congr rfl fun θ _ ↦ ENNReal.toReal_mul

private lemma cond_apply_singleton_real {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α)
    (A : Set α) (z : α) :
    (μ[|A]).real {z} = A.indicator (fun w ↦ μ.real {w} / μ.real A) z := by
  classical
  rw [measureReal_def, cond_apply' (measurableSet_singleton z), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  by_cases hz : z ∈ A
  · have hinter : A ∩ {z} = {z} := inter_eq_right.2 (singleton_subset_iff.2 hz)
    simp [hz, measureReal_def, div_eq_inv_mul]
  · have hinter : A ∩ {z} = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      intro hw hweq
      exact hz (hweq ▸ hw)
    simp [hz, hinter]

private lemma comp_cond_apply_singleton_real {Θ S : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) (s : S) :
    π.real Γ * (σ ∘ₘ π[|Γ]).real {s} =
      ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {s}) θ := by
  classical
  by_cases hΓ : π Γ = 0
  · have hreal : π.real Γ = 0 := by simp [measureReal_def, hΓ]
    rw [hreal, zero_mul]
    symm
    refine Finset.sum_eq_zero fun θ _ ↦ ?_
    by_cases hmem : θ ∈ Γ
    · have hθ : π {θ} = 0 := measure_mono_null (singleton_subset_iff.2 hmem) hΓ
      simp [hmem, measureReal_def, hθ]
    · simp [hmem]
  · rw [comp_apply_singleton_real]
    have hΓpos : π.real Γ ≠ 0 := by
      rw [measureReal_def]
      exact ENNReal.toReal_ne_zero.2 ⟨hΓ, measure_ne_top π Γ⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [cond_apply_singleton_real]
    by_cases hmem : θ ∈ Γ
    · simp only [hmem, indicator_of_mem]
      calc
        π.real Γ * (π.real {θ} / π.real Γ * (σ θ).real {s}) =
            (π.real Γ * (π.real {θ} / π.real Γ)) * (σ θ).real {s} := by ring
        _ = π.real {θ} * (σ θ).real {s} := by rw [mul_div_cancel₀ _ hΓpos]
    · simp [hmem]

private lemma measure_eq_sum_of_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α)
    {T : Finset α} (hT : μ (T : Set α)ᶜ = 0) {A : Set α} :
    μ A = ∑ x ∈ T, A.indicator (fun x ↦ μ {x}) x := by
  classical
  have hsub : μ A = μ (A ∩ (T : Set α)) := (measure_inter_conull hT).symm
  have hdec : A ∩ (T : Set α) = ⋃ x ∈ T.filter (· ∈ A), ({x} : Set α) := by
    ext y; simp [and_comm]
  have hdisj : (T.filter (· ∈ A) : Set α).PairwiseDisjoint (fun x ↦ ({x} : Set α)) :=
    fun x _ y _ hxy ↦ disjoint_singleton.2 hxy
  rw [hsub, hdec, measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton x,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]

private lemma measureReal_eq_sum_of_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    {T : Finset α} (hT : μ (T : Set α)ᶜ = 0) {A : Set α} :
    μ.real A = ∑ x ∈ T, A.indicator (fun x ↦ μ.real {x}) x := by
  classical
  rw [measureReal_def, measure_eq_sum_of_support μ hT, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx, measureReal_def]
  · intro x _
    by_cases hx : x ∈ A <;> simp [hx, measure_ne_top μ {x}]

private lemma measurable_finset_indicator_real {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (T : Finset α) (w : α → ℝ) :
    Measurable ((T : Set α).indicator w) := by
  classical
  have hsum : (T : Set α).indicator w =
      fun x ↦ ∑ a ∈ T, ({a} : Set α).indicator (fun _ ↦ w a) x := by
    ext x
    by_cases hx : x ∈ T
    · simp [hx, indicator_apply]
    · simp [hx, indicator_apply]
  rw [hsum]
  exact Finset.measurable_sum T fun a _ ↦ measurable_const.indicator (measurableSet_singleton a)

private lemma eq_count_withDensity_of_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    {T : Finset α} (hT : μ (T : Set α)ᶜ = 0) :
    μ = Measure.count.withDensity
      (fun x ↦ ENNReal.ofReal ((T : Set α).indicator (fun x ↦ μ.real {x}) x)) := by
  classical
  let f : α → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((T : Set α).indicator (fun x ↦ μ.real {x}) x)
  have hf_meas : Measurable f :=
    (measurable_finset_indicator_real T fun x ↦ μ.real {x}).ennreal_ofReal
  ext A hA
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_count]
  have htsum : (∑' a : α, A.indicator f a) = ∑ a ∈ T, A.indicator f a := by
    refine tsum_eq_sum fun a ha ↦ ?_
    by_cases haA : a ∈ A
    · simp [f, haA, ha]
    · simp [haA]
  rw [htsum, measure_eq_sum_of_support μ hT]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases hxA : x ∈ A
  · simp [f, hx, hxA, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {x})]
  · simp [hxA]

private lemma integrable_of_support {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : Finset α} (hT : μ (T : Set α)ᶜ = 0)
    {φ : α → ℝ} (hφ : Measurable φ) : Integrable φ μ := by
  let M : ℝ := ∑ x ∈ T, ‖φ x‖
  refine Integrable.of_bound hφ.aestronglyMeasurable M ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hT
  simp only [mem_ofPred_eq, mem_compl_iff, Finset.mem_coe] at hx ⊢
  intro hxT
  exact hx (Finset.single_le_sum (fun y _ ↦ norm_nonneg (φ y)) hxT)

end DiscreteHelpers

/-! ### Posterior probability and signaling law definitions -/

section PosteriorDefs

/-- Alice's posterior probability $Q_\Gamma(s) = \mathbb{P}(\Gamma \mid s)$ of a target event
$\Gamma \subseteq \Theta$ upon observing signal $s \in S$, defined as the joint mass
$(\pi \otimesₘ \sigma)(\Gamma \times \{s\})$ divided by the signal marginal mass
$(\sigma \circₘ \pi)\{s\}$ (totalized to $0$ when $(\sigma \circₘ \pi)\{s\} = 0$). -/
noncomputable def posteriorProb {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (s : S) : ℝ :=
  (π ⊗ₘ σ).real (Γ ×ˢ {s}) / (σ ∘ₘ π).real {s}

/-- Definitional unfolding of `posteriorProb`. -/
lemma posteriorProb_def {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (s : S) :
    posteriorProb π σ Γ s = (π ⊗ₘ σ).real (Γ ×ˢ {s}) / (σ ∘ₘ π).real {s} := by rfl

/-- The distribution $(Q_\Gamma, \mu)$ of Alice's posterior probability $Q_\Gamma$ when signals
follow a measure $\mu$ on $S$. -/
noncomputable def posteriorLaw {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) : Measure ℝ :=
  μ.map (posteriorProb π σ Γ)

/-- Definitional unfolding of `posteriorLaw`. -/
lemma posteriorLaw_def {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) :
    posteriorLaw π σ Γ μ = μ.map (posteriorProb π σ Γ) := by rfl

/-- On finite discrete spaces, `(π ⊗ₘ σ).real (Γ ×ˢ {s})` equals the restricted state sum
$\sum_{\theta \in \Gamma} \pi(\theta) \sigma(s \mid \theta)$. -/
theorem compProd_real_prod_singleton {Θ S : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) (s : S) :
    (π ⊗ₘ σ).real (Γ ×ˢ {s}) =
      ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {s}) θ := by
  classical
  have hΓ : MeasurableSet Γ := Γ.toFinite.measurableSet
  have hs : MeasurableSet ({s} : Set S) := measurableSet_singleton s
  have hval : (π ⊗ₘ σ) (Γ ×ˢ {s}) =
      ∑ θ : Θ, Γ.indicator (fun θ ↦ π {θ} * σ θ {s}) θ := by
    rw [Measure.compProd_apply_prod hΓ hs, ← lintegral_indicator hΓ, lintegral_fintype]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθ : θ ∈ Γ
    · simp [hθ, mul_comm]
    · simp [hθ]
  rw [measureReal_def, hval, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθ : θ ∈ Γ <;> simp [hθ, ENNReal.toReal_mul, ← measureReal_def]
  · intro θ _
    by_cases hθ : θ ∈ Γ
    · simp [hθ, ENNReal.mul_ne_top (measure_ne_top π _) (measure_ne_top (σ θ) _)]
    · simp [hθ]

/-- Explicit sum-ratio formula for `posteriorProb` on finite discrete state and signal spaces. -/
theorem posteriorProb_eq_sum {Θ S : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) (s : S) :
    posteriorProb π σ Γ s =
      (∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {s}) θ) /
        (σ ∘ₘ π).real {s} := by
  rw [posteriorProb_def, compProd_real_prod_singleton]

/-- Bayes' formula for `posteriorProb`:
$Q_\Gamma(s) = \pi(\Gamma) \cdot \mathbb{P}^\Gamma(s) / \mathbb{P}(s)$. -/
theorem posteriorProb_eq_bayes {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) (s : S) :
    posteriorProb π σ Γ s = π.real Γ * (σ ∘ₘ π[|Γ]).real {s} / (σ ∘ₘ π).real {s} := by
  let _ := Fintype.ofFinite Θ
  rw [posteriorProb_eq_sum, comp_cond_apply_singleton_real]

/-- Unconditional cross-multiplication form of Bayes' formula:
$Q_\Gamma(s) \cdot \mathbb{P}(s) = \pi(\Gamma) \cdot \mathbb{P}^\Gamma(s)$ for every $s \in S$,
including signals with $\mathbb{P}(s) = 0$. -/
theorem posteriorProb_mul_signal_eq {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) (s : S) :
    posteriorProb π σ Γ s * (σ ∘ₘ π).real {s} = π.real Γ * (σ ∘ₘ π[|Γ]).real {s} := by
  classical
  let _ := Fintype.ofFinite Θ
  rw [posteriorProb_eq_bayes]
  by_cases hs : (σ ∘ₘ π).real {s} = 0
  · rw [hs, mul_zero, comp_cond_apply_singleton_real]
    rw [comp_apply_singleton_real] at hs
    have hnn : ∀ θ : Θ, 0 ≤ π.real {θ} * (σ θ).real {s} :=
      fun θ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ ↦ hnn θ).1 hs
    symm
    refine Finset.sum_eq_zero fun θ hθ ↦ ?_
    by_cases hmem : θ ∈ Γ <;> simp [hmem, hzero θ hθ]
  · exact div_mul_cancel₀ _ hs

/-- The posterior probability `posteriorProb π σ Γ s` is always nonnegative. -/
theorem posteriorProb_nonneg {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (s : S) :
    0 ≤ posteriorProb π σ Γ s :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- The posterior probability `posteriorProb π σ Γ s` is always at most $1$. -/
theorem posteriorProb_le_one {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) (s : S) :
    posteriorProb π σ Γ s ≤ 1 := by
  rw [posteriorProb_def]
  by_cases hs : (σ ∘ₘ π).real {s} = 0
  · simp [hs]
  · rw [div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hs))]
    have hs_meas : MeasurableSet ({s} : Set S) := measurableSet_singleton s
    have hsub : (univ ×ˢ ({s} : Set S) : Set (Θ × S)) = Prod.snd ⁻¹' {s} := by ext p; simp
    have hle : (π ⊗ₘ σ) (Γ ×ˢ {s}) ≤ (σ ∘ₘ π) {s} := by
      calc
        (π ⊗ₘ σ) (Γ ×ˢ {s}) ≤ (π ⊗ₘ σ) (univ ×ˢ {s}) :=
          measure_mono (prod_mono_left (subset_univ Γ))
        _ = (π ⊗ₘ σ) (Prod.snd ⁻¹' {s}) := by rw [hsub]
        _ = (π ⊗ₘ σ).snd {s} := (Measure.snd_apply hs_meas).symm
        _ = (σ ∘ₘ π) {s} := by rw [Measure.snd_compProd]
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- For every signal $s$, `posteriorProb π σ Γ s ∈ [0, 1]`. -/
theorem posteriorProb_mem_Icc {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) (s : S) :
    posteriorProb π σ Γ s ∈ Icc (0 : ℝ) 1 :=
  ⟨posteriorProb_nonneg π σ Γ s, posteriorProb_le_one π σ Γ s⟩

/-- Complement identity for posterior probabilities on positive-probability signals:
$Q_{\Gamma^c}(s) = 1 - Q_\Gamma(s)$. -/
theorem posteriorProb_compl {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) {s : S} (hs : (σ ∘ₘ π) {s} ≠ 0) :
    posteriorProb π σ Γᶜ s = 1 - posteriorProb π σ Γ s := by
  classical
  let _ := Fintype.ofFinite Θ
  have hs_real : (σ ∘ₘ π).real {s} ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hs, measure_ne_top _ _⟩
  rw [posteriorProb_eq_sum, posteriorProb_eq_sum, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq hs_real, ← Finset.sum_add_distrib, comp_apply_singleton_real]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθ : θ ∈ Γ <;> simp [hθ]

/-- On finite spaces, `posteriorProb` agrees with Mathlib's Markov posterior kernel `σ†π`
evaluated at `Γ` on every positive-probability signal. -/
theorem posteriorProb_eq_posterior_of_ne_zero {Θ S : Type*} [Finite Θ] [Nonempty Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [StandardBorelSpace Θ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) {s : S} (hs : (σ ∘ₘ π) {s} ≠ 0) :
    posteriorProb π σ Γ s = ((σ†π) s).real Γ := by
  have hΓ : MeasurableSet Γ := Γ.toFinite.measurableSet
  have hs_meas : MeasurableSet ({s} : Set S) := measurableSet_singleton s
  have hdis := compProd_posterior_eq_map_swap (κ := σ) (μ := π)
  have hev := congrArg (fun m : Measure (S × Θ) ↦ m ({s} ×ˢ Γ)) hdis
  rw [Measure.compProd_apply_prod hs_meas hΓ, Measure.map_apply measurable_swap (hs_meas.prod hΓ),
    Set.preimage_swap_prod] at hev
  have hleft : (∫⁻ x in {s}, (σ†π) x Γ ∂(σ ∘ₘ π)) = (σ ∘ₘ π) {s} * (σ†π) s Γ := by
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [hleft] at hev
  have hreal := congrArg ENNReal.toReal hev
  rw [ENNReal.toReal_mul] at hreal
  have hs_real : (σ ∘ₘ π).real {s} ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hs, measure_ne_top _ _⟩
  rw [posteriorProb_def, measureReal_def, measureReal_def, measureReal_def, ← hreal]
  exact mul_div_cancel_left₀ _ hs_real

/-- On finite spaces, `posteriorProb` agrees with Mathlib's posterior kernel `(σ†π) · Γ`
almost everywhere under the signal marginal `σ ∘ₘ π`. -/
theorem posteriorProb_ae_eq_posterior {Θ S : Type*} [Finite Θ] [Nonempty Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [StandardBorelSpace Θ]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) :
    posteriorProb π σ Γ =ᵐ[σ ∘ₘ π] fun s ↦ ((σ†π) s).real Γ := by
  rw [Filter.EventuallyEq, ae_iff]
  let _ := Fintype.ofFinite S
  have hset : {s : S | ¬ posteriorProb π σ Γ s = ((σ†π) s).real Γ} =
      ⋃ s ∈ {s : S | posteriorProb π σ Γ s ≠ ((σ†π) s).real Γ}, ({s} : Set S) := by
    ext s; simp
  rw [hset]
  exact (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun s hs ↦
    by_contra fun h0 ↦ hs (posteriorProb_eq_posterior_of_ne_zero π σ Γ h0)

/-- `posteriorLaw` of a probability measure is a probability measure. -/
instance isProbabilityMeasure_posteriorLaw {Θ S : Type*}
    [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (posteriorLaw π σ Γ μ) := by
  rw [posteriorLaw_def]
  infer_instance

/-- Finite-measure support of `posteriorLaw` on `ℝ` when `S` is finite. -/
theorem posteriorLaw_support_image {Θ S : Type*} [Fintype S]
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) :
    posteriorLaw π σ Γ μ (Finset.image (posteriorProb π σ Γ) Finset.univ : Set ℝ)ᶜ = 0 := by
  rw [posteriorLaw_def, Measure.map_apply (measurable_of_finite _)
    (Finset.finite_toSet _).measurableSet.compl]
  have hpre : posteriorProb π σ Γ ⁻¹'
      (Finset.image (posteriorProb π σ Γ) Finset.univ : Set ℝ)ᶜ = ∅ := by
    ext s
    simp
  rw [hpre, measure_empty]

/-- Real probability mass of `posteriorLaw π σ Γ μ` at a value `q : ℝ`. -/
theorem posteriorLaw_apply_singleton {Θ S : Type*} [Fintype S]
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) [IsFiniteMeasure μ] (q : ℝ) :
    (posteriorLaw π σ Γ μ).real {q} =
      ∑ s : S, ({s : S | posteriorProb π σ Γ s = q}).indicator (fun s ↦ μ.real {s}) s := by
  rw [posteriorLaw_def, measureReal_def,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton q)]
  have hpre : posteriorProb π σ Γ ⁻¹' ({q} : Set ℝ) =
      {s : S | posteriorProb π σ Γ s = q} := by ext s; simp
  rw [hpre, ← measureReal_def, measureReal_eq_sum_singletons μ]

/-- Expectation of any measurable observable `φ : ℝ → ℝ` under `posteriorLaw π σ Γ μ` equals the
signal-space integral of `φ ∘ Q_Γ`. -/
theorem integral_posteriorLaw {Θ S : Type*} [Finite S]
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ q, φ q ∂(posteriorLaw π σ Γ μ) = ∫ s, φ (posteriorProb π σ Γ s) ∂μ := by
  rw [posteriorLaw_def, integral_map (measurable_of_finite _).aemeasurable hφ.aestronglyMeasurable]

/-- Expectation under `posteriorLaw π σ Γ μ` written as a finite sum over `S`. -/
theorem integral_posteriorLaw_eq_sum {Θ S : Type*} [Fintype S]
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ q, φ q ∂(posteriorLaw π σ Γ μ) = ∑ s : S, μ.real {s} * φ (posteriorProb π σ Γ s) := by
  rw [integral_posteriorLaw π σ Γ μ hφ, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- A signaling structure `(S, σ)` is **completely uninformative about `Γ`** under prior `π` if
every positive-probability signal leaves the posterior equal to the prior: `Q_Γ(s) = π(Γ)`. -/
def IsUninformativeAbout {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) : Prop :=
  ∀ s : S, (σ ∘ₘ π) {s} ≠ 0 → posteriorProb π σ Γ s = π.real Γ

/-- Definitional unfolding of `IsUninformativeAbout`. -/
lemma isUninformativeAbout_def {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) :
    IsUninformativeAbout π σ Γ =
      (∀ s : S, (σ ∘ₘ π) {s} ≠ 0 → posteriorProb π σ Γ s = π.real Γ) := by rfl

/-- Characterization of `IsUninformativeAbout`. -/
@[simp, grind =]
lemma isUninformativeAbout_iff {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    {π : Measure Θ} {σ : Kernel Θ S} {Γ : Set Θ} :
    IsUninformativeAbout π σ Γ ↔
      ∀ s : S, (σ ∘ₘ π) {s} ≠ 0 → posteriorProb π σ Γ s = π.real Γ := by rfl

/-- `(S, σ)` is uninformative about `Γ` if and only if Alice's posterior distribution
`posteriorLaw π σ Γ (σ ∘ₘ π)` collapses to the Dirac measure at `π.real Γ`. -/
theorem isUninformativeAbout_iff_posteriorLaw_eq_dirac {Θ S : Type*} [Finite S]
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (Γ : Set Θ) :
    IsUninformativeAbout π σ Γ ↔
      posteriorLaw π σ Γ (σ ∘ₘ π) = Measure.dirac (π.real Γ) := by
  rw [isUninformativeAbout_iff, posteriorLaw_def]
  constructor
  · intro h
    have hae : posteriorProb π σ Γ =ᵐ[σ ∘ₘ π] fun _ ↦ π.real Γ := by
      rw [Filter.EventuallyEq, ae_iff]
      have hset : {s : S | ¬ posteriorProb π σ Γ s = π.real Γ} =
          ⋃ s ∈ {s : S | posteriorProb π σ Γ s ≠ π.real Γ}, ({s} : Set S) := by
        ext s; simp
      rw [hset]
      exact (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun s hs ↦
        by_contra fun h0 ↦ hs (h s h0)
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  · intro h s hs
    have hev := congrArg (fun m : Measure ℝ ↦ m {π.real Γ}) h
    rw [Measure.dirac_apply_of_mem (mem_singleton _),
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)] at hev
    have hcomp : (σ ∘ₘ π) (posteriorProb π σ Γ ⁻¹' {π.real Γ})ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff ((measurable_of_finite _) (measurableSet_singleton _))]
      exact hev
    by_contra hne
    exact hs (measure_mono_null (singleton_subset_iff.2 hne) hcomp)

end PosteriorDefs

/-! ### Discrete Likelihood-Ratio Dominance Order -/

section LikelihoodRatioOrder

/-- Discrete likelihood-ratio dominance $ν \ge_{\mathrm{lr}} μ$ on a preordered measurable space,
defined without division via `ProbabilityTheory.IsLikelihoodRatioDominated` on the singleton
masses $x \mapsto μ^{\mathrm{r}}\{x\}$ and $x \mapsto ν^{\mathrm{r}}\{x\}$. -/
def LawLRDominated {α : Type*} [MeasurableSpace α] [Preorder α] (μ ν : Measure α) : Prop :=
  IsLikelihoodRatioDominated (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x})

/-- Strict likelihood-ratio dominance $ν >_{\mathrm{lr}} μ$: `LawLRDominated μ ν` and `μ ≠ ν`. -/
def LawStrictLRDominated {α : Type*} [MeasurableSpace α] [Preorder α] (μ ν : Measure α) : Prop :=
  LawLRDominated μ ν ∧ μ ≠ ν

/-- Definitional unfolding of `LawLRDominated`. -/
lemma lawLRDominated_def {α : Type*} [MeasurableSpace α] [Preorder α] (μ ν : Measure α) :
    LawLRDominated μ ν =
      IsLikelihoodRatioDominated (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by rfl

/-- Characterization of `LawLRDominated`. -/
@[simp, grind =]
lemma lawLRDominated_iff {α : Type*} [MeasurableSpace α] [Preorder α] {μ ν : Measure α} :
    LawLRDominated μ ν ↔
      IsLikelihoodRatioDominated (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by rfl

/-- Cross-multiplication characterization of `LawLRDominated`:
$\mu(\{y\}) \nu(\{x\}) \le \mu(\{x\}) \nu(\{y\})$ for all $x \le y$. -/
theorem lawLRDominated_iff_mul_le_mul {α : Type*} [MeasurableSpace α] [Preorder α]
    {μ ν : Measure α} :
    LawLRDominated μ ν ↔
      ∀ ⦃x y : α⦄, x ≤ y → μ.real {y} * ν.real {x} ≤ μ.real {x} * ν.real {y} := by
  rw [lawLRDominated_iff, isLikelihoodRatioDominated_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨fun _ ↦ measureReal_nonneg, fun _ ↦ measureReal_nonneg, h⟩⟩

/-- Definitional unfolding of `LawStrictLRDominated`. -/
lemma lawStrictLRDominated_def {α : Type*} [MeasurableSpace α] [Preorder α] (μ ν : Measure α) :
    LawStrictLRDominated μ ν = (LawLRDominated μ ν ∧ μ ≠ ν) := by rfl

/-- Characterization of `LawStrictLRDominated`. -/
@[simp, grind =]
lemma lawStrictLRDominated_iff {α : Type*} [MeasurableSpace α] [Preorder α] {μ ν : Measure α} :
    LawStrictLRDominated μ ν ↔ LawLRDominated μ ν ∧ μ ≠ ν := by rfl

/-- `LawLRDominated` is reflexive. -/
protected theorem LawLRDominated.refl {α : Type*} [MeasurableSpace α] [Preorder α]
    (μ : Measure α) : LawLRDominated μ μ :=
  IsLikelihoodRatioDominated.refl fun _ ↦ measureReal_nonneg

/-- Cross-multiplication inequality from `LawLRDominated`. -/
theorem LawLRDominated.mul_le_mul {α : Type*} [MeasurableSpace α] [Preorder α]
    {μ ν : Measure α} (h : LawLRDominated μ ν) {x y : α} (hxy : x ≤ y) :
    μ.real {y} * ν.real {x} ≤ μ.real {x} * ν.real {y} :=
  lawLRDominated_iff_mul_le_mul.1 h hxy

/-- `LawLRDominated` is transitive across any measure `ν` having a positive atom. -/
theorem LawLRDominated.trans_of_exists_pos {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μ ν ρ : Measure α} (hν_pos : ∃ z : α, 0 < ν.real {z})
    (hμν : LawLRDominated μ ν) (hνρ : LawLRDominated ν ρ) :
    LawLRDominated μ ρ := by
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_cases hx0 : ν.real {x} = 0
    · obtain ⟨z, hz⟩ := hν_pos
      rcases lt_or_ge x z with hxz | hzx
      · have h1 := hνρ.mul_le_mul hxz.le
        rw [hx0, zero_mul] at h1
        have hρx : ρ.real {x} = 0 :=
          le_antisymm (le_of_not_gt fun hpos ↦ (mul_pos hz hpos).not_ge h1) measureReal_nonneg
        rw [hρx, mul_zero]
        exact mul_nonneg measureReal_nonneg measureReal_nonneg
      · have hzy : z < y := hzx.trans_lt hlt
        by_cases hy0 : ν.real {y} = 0
        · have h1 := hμν.mul_le_mul hzy.le
          rw [hy0, mul_zero] at h1
          have hμy : μ.real {y} = 0 :=
            le_antisymm (le_of_not_gt fun hpos ↦ (mul_pos hpos hz).not_ge h1) measureReal_nonneg
          rw [hμy, zero_mul]
          exact mul_nonneg measureReal_nonneg measureReal_nonneg
        · have hypos : 0 < ν.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0)
          have h1 := hνρ.mul_le_mul hlt.le
          rw [hx0, zero_mul] at h1
          have hρx : ρ.real {x} = 0 :=
            le_antisymm (le_of_not_gt fun hpos ↦ (mul_pos hypos hpos).not_ge h1) measureReal_nonneg
          rw [hρx, mul_zero]
          exact mul_nonneg measureReal_nonneg measureReal_nonneg
    · have hxpos : 0 < ν.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx0)
      by_cases hy0 : ν.real {y} = 0
      · have h1 := hμν.mul_le_mul hlt.le
        rw [hy0, mul_zero] at h1
        have hμy : μ.real {y} = 0 :=
          le_antisymm (le_of_not_gt fun hpos ↦ (mul_pos hpos hxpos).not_ge h1) measureReal_nonneg
        rw [hμy, zero_mul]
        exact mul_nonneg measureReal_nonneg measureReal_nonneg
      · have hypos : 0 < ν.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0)
        have h1 := mul_le_mul_of_nonneg_right (hμν.mul_le_mul hlt.le)
          (measureReal_nonneg (μ := ρ) (s := {x}))
        have h2 := mul_le_mul_of_nonneg_left (hνρ.mul_le_mul hlt.le)
          (measureReal_nonneg (μ := μ) (s := {x}))
        have hmul : (μ.real {y} * ρ.real {x}) * (ν.real {x} * ν.real {y}) ≤
            (μ.real {x} * ρ.real {y}) * (ν.real {x} * ν.real {y}) := by nlinarith
        exact le_of_mul_le_mul_right hmul (mul_pos hxpos hypos)

/-- Transitivity of `LawLRDominated` for probability measures on a finite linearly ordered space. -/
theorem LawLRDominated.trans {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [LinearOrder α]
    {μ ν ρ : Measure α} [IsProbabilityMeasure ν]
    (hμν : LawLRDominated μ ν) (hνρ : LawLRDominated ν ρ) :
    LawLRDominated μ ρ := by
  let _ := Fintype.ofFinite α
  have hsum : ∑ x : α, ν.real {x} = 1 := by
    rw [← measureReal_univ_eq_sum, probReal_univ]
  have hpos : ∃ z : α, 0 < ν.real {z} := by
    by_contra! hle
    have h0 : ∑ x : α, ν.real {x} = 0 :=
      Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) measureReal_nonneg
    linarith
  exact hμν.trans_of_exists_pos hpos hνρ

/-- On a linearly ordered measurable space with measurable singletons, likelihood-ratio dominance
between probability measures supported on a finite set implies first-order stochastic dominance
(`ProbabilityTheory.IsStochasticallyDominated`). -/
theorem LawLRDominated.isStochasticallyDominated_of_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [LinearOrder α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Finset α} (hμT : μ (T : Set α)ᶜ = 0) (hνT : ν (T : Set α)ᶜ = 0)
    (h : LawLRDominated μ ν) :
    IsStochasticallyDominated μ ν := by
  classical
  let f : α → ℝ := (T : Set α).indicator fun x ↦ μ.real {x}
  let g : α → ℝ := (T : Set α).indicator fun x ↦ ν.real {x}
  have hf_meas : Measurable f := measurable_finset_indicator_real T fun x ↦ μ.real {x}
  have hg_meas : Measurable g := measurable_finset_indicator_real T fun x ↦ ν.real {x}
  have hμ_eq : μ = Measure.count.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
    eq_count_withDensity_of_support μ hμT
  have hν_eq : ν = Measure.count.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    eq_count_withDensity_of_support ν hνT
  have hlr : IsLikelihoodRatioDominated f g := by
    refine isLikelihoodRatioDominated_iff.2 ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases hx : x ∈ T <;> simp [f, hx, measureReal_nonneg]
    · by_cases hx : x ∈ T <;> simp [g, hx, measureReal_nonneg]
    · by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · simpa [f, g, hx, hy] using h.mul_le_mul hxy
      · simp [f, g, hx, hy]
      · simp [f, g, hx, hy]
      · simp [f, g, hx, hy]
  have _ : IsFiniteMeasure (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    rw [← hμ_eq]; infer_instance
  have hmass :
      (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)) univ =
        (Measure.count.withDensity fun x ↦ ENNReal.ofReal (g x)) univ := by
    rw [← hμ_eq, ← hν_eq, measure_univ, measure_univ]
  rw [hμ_eq, hν_eq]
  exact hlr.isStochasticallyDominated_withDensity hf_meas hg_meas hmass

/-- On a finite linearly ordered discrete space, `LawLRDominated μ ν` implies
`ProbabilityTheory.IsStochasticallyDominated μ ν`. -/
theorem LawLRDominated.isStochasticallyDominated {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [LinearOrder α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : LawLRDominated μ ν) :
    IsStochasticallyDominated μ ν := by
  let _ := Fintype.ofFinite α
  exact h.isStochasticallyDominated_of_support (T := Finset.univ) (by simp) (by simp)

/-- Antisymmetry of `LawLRDominated` for probability measures on a finite linearly ordered space. -/
theorem LawLRDominated.antisymm {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [LinearOrder α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : LawLRDominated μ ν) (h₂ : LawLRDominated ν μ) : μ = ν :=
  (h₁.isStochasticallyDominated).antisymm h₂.isStochasticallyDominated

/-- Antisymmetry of `LawLRDominated` for Borel probability measures on `ℝ` supported on a finite
set. -/
theorem LawLRDominated.antisymm_real {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : Finset ℝ} (hμT : μ (T : Set ℝ)ᶜ = 0)
    (hνT : ν (T : Set ℝ)ᶜ = 0) (h₁ : LawLRDominated μ ν) (h₂ : LawLRDominated ν μ) :
    μ = ν := by
  have hst₁ := h₁.isStochasticallyDominated_of_support hμT hνT
  have hst₂ := h₂.isStochasticallyDominated_of_support hνT hμT
  refine Measure.eq_of_cdf μ ν (StieltjesFunction.ext fun x ↦ le_antisymm ?_ ?_)
  · exact (isStochasticallyDominated_iff_cdf_le ν μ).1 hst₂ x
  · exact (isStochasticallyDominated_iff_cdf_le μ ν).1 hst₁ x

/-- Conditioning on a set `A` with positive mass under both `μ` and `ν` preserves
`LawLRDominated`. -/
theorem LawLRDominated.cond {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Preorder α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : LawLRDominated μ ν) {A : Set α} (hμA : μ A ≠ 0) (hνA : ν A ≠ 0) :
    LawLRDominated (μ[|A]) (ν[|A]) := by
  classical
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  have hμpos : 0 < μ.real A := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have hνpos : 0 < ν.real A := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hνA (measure_ne_top ν A)
  rw [cond_apply_singleton_real μ A y, cond_apply_singleton_real ν A x,
    cond_apply_singleton_real μ A x, cond_apply_singleton_real ν A y]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp only [hx, hy, indicator_of_mem]
    have hmul := h.mul_le_mul hxy
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right hmul (mul_pos hμpos hνpos).le
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

/-- Conditional expectation characterization, forward direction: if `LawLRDominated μ ν` for
finitely supported probability measures on `ℝ`, then for every measurable set `A : Set ℝ` with
`μ A ≠ 0` and `ν A ≠ 0` and every monotone function `φ : ℝ → ℝ`,
`∫ x, φ x ∂(μ[|A]) ≤ ∫ x, φ x ∂(ν[|A])`. -/
theorem LawLRDominated.integral_cond_le_of_support {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : Finset ℝ}
    (hμT : μ (T : Set ℝ)ᶜ = 0) (hνT : ν (T : Set ℝ)ᶜ = 0)
    (h : LawLRDominated μ ν) {A : Set ℝ} (hμA : μ A ≠ 0) (hνA : ν A ≠ 0)
    {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∫ x, φ x ∂(μ[|A]) ≤ ∫ x, φ x ∂(ν[|A]) := by
  have _ : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hμA
  have _ : IsProbabilityMeasure (ν[|A]) := cond_isProbabilityMeasure hνA
  have hμA_supp : (μ[|A]) (T : Set ℝ)ᶜ = 0 := cond_absolutelyContinuous hμT
  have hνA_supp : (ν[|A]) (T : Set ℝ)ᶜ = 0 := cond_absolutelyContinuous hνT
  have hst := (h.cond hμA hνA).isStochasticallyDominated_of_support hμA_supp hνA_supp
  exact hst.integral_le_of_monotone hφ hφ.measurable (integrable_of_support hμA_supp hφ.measurable)
    (integrable_of_support hνA_supp hφ.measurable)

/-- Conditional expectation characterization, full equivalence on finite support:
`LawLRDominated μ ν` holds if and only if `∫ φ ∂μ[|A] ≤ ∫ φ ∂ν[|A]` for every monotone
`φ : ℝ → ℝ` and every measurable `A : Set ℝ` with `μ A ≠ 0` and `ν A ≠ 0`. -/
theorem lawLRDominated_iff_forall_integral_cond_le_of_support {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : Finset ℝ}
    (hμT : μ (T : Set ℝ)ᶜ = 0) (hνT : ν (T : Set ℝ)ᶜ = 0) :
    LawLRDominated μ ν ↔
      ∀ ⦃A : Set ℝ⦄, MeasurableSet A → μ A ≠ 0 → ν A ≠ 0 →
        ∀ ⦃φ : ℝ → ℝ⦄, Monotone φ → ∫ x, φ x ∂(μ[|A]) ≤ ∫ x, φ x ∂(ν[|A]) := by
  refine ⟨fun h _ _ hμA hνA _ hφ ↦ h.integral_cond_le_of_support hμT hνT hμA hνA hφ, fun h ↦ ?_⟩
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_cases hμy : μ {y} = 0
    · have hμyr : μ.real {y} = 0 := by simp [measureReal_def, hμy]
      rw [hμyr, zero_mul]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
    · by_cases hνx : ν {x} = 0
      · have hνxr : ν.real {x} = 0 := by simp [measureReal_def, hνx]
        rw [hνxr, mul_zero]
        exact mul_nonneg measureReal_nonneg measureReal_nonneg
      · let A : Set ℝ := {x, y}
        have hA_meas : MeasurableSet A :=
          (measurableSet_singleton x).union (measurableSet_singleton y)
        have hμA : μ A ≠ 0 := fun h0 ↦ hμy (measure_mono_null (by simp [A]) h0)
        have hνA : ν A ≠ 0 := fun h0 ↦ hνx (measure_mono_null (by simp [A]) h0)
        let φ : ℝ → ℝ := (Ici y).indicator 1
        have hφ_mono : Monotone φ := fun a b hab ↦ by
          by_cases ha : y ≤ a
          · simp [φ, ha, ha.trans hab]
          · by_cases hb : y ≤ b <;> simp [φ, ha, hb]
        have hint := h hA_meas hμA hνA hφ_mono
        have heval : ∀ (m : Measure ℝ) [IsFiniteMeasure m], m A ≠ 0 →
            ∫ z, φ z ∂(m[|A]) = m.real {y} / m.real A := fun m _ hmA ↦ by
          have hinter : A ∩ Ici y = {y} := by
            ext z
            simp only [A, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ici]
            constructor
            · rintro ⟨rfl | rfl, hzy⟩
              · exact absurd hzy hlt.not_ge
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, le_rfl⟩
          rw [show φ = (Ici y).indicator (1 : ℝ → ℝ) from rfl,
            integral_indicator_one measurableSet_Ici, measureReal_def,
            cond_apply hA_meas, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← measureReal_def, ← measureReal_def, div_eq_inv_mul]
        rw [heval μ hμA, heval ν hνA] at hint
        have hA_add : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
            m.real A = m.real {x} + m.real {y} := fun m _ ↦ by
          have hdisj : Disjoint ({x} : Set ℝ) {y} := disjoint_singleton.2 hlt.ne
          have hset : A = {x} ∪ {y} := by ext z; simp [A]; tauto
          rw [measureReal_def, hset, measure_union hdisj (measurableSet_singleton y),
            ENNReal.toReal_add (measure_ne_top m _) (measure_ne_top m _),
            ← measureReal_def, ← measureReal_def]
        have hμA_pos : 0 < μ.real A := by
          rw [measureReal_def]; exact ENNReal.toReal_pos hμA (measure_ne_top μ A)
        have hνA_pos : 0 < ν.real A := by
          rw [measureReal_def]; exact ENNReal.toReal_pos hνA (measure_ne_top ν A)
        have hcross := (div_le_div_iff₀ hμA_pos hνA_pos).1 hint
        rw [hA_add μ, hA_add ν] at hcross
        linarith

/-- For probability measures `μ` and `ν` on `ℝ` supported on two points `v₁ < v₂`,
likelihood-ratio dominance, higher mass on `v₂`, and first-order stochastic dominance are all
equivalent. -/
theorem lawLRDominated_binary_tfae {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {v₁ v₂ : ℝ} (hv : v₁ < v₂)
    (hμ : μ ({v₁, v₂} : Set ℝ)ᶜ = 0) (hν : ν ({v₁, v₂} : Set ℝ)ᶜ = 0) :
    [LawLRDominated μ ν,
      μ.real {v₂} ≤ ν.real {v₂},
      IsStochasticallyDominated μ ν].TFAE := by
  let T : Finset ℝ := {v₁, v₂}
  have hμT : μ (T : Set ℝ)ᶜ = 0 := by simpa [T] using hμ
  have hνT : ν (T : Set ℝ)ᶜ = 0 := by simpa [T] using hν
  have hsum : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (T : Set ℝ)ᶜ = 0 →
      m.real {v₁} + m.real {v₂} = 1 := fun m _ hmT ↦ by
    have h1 : m.real univ = 1 := probReal_univ
    rw [measureReal_eq_sum_of_support m hmT] at h1
    simp only [T] at h1
    rw [Finset.sum_pair hv.ne] at h1
    simpa using h1
  have hμ_sum := hsum μ hμT
  have hν_sum := hsum ν hνT
  tfae_have 1 → 3 := fun h ↦ h.isStochasticallyDominated_of_support hμT hνT
  tfae_have 3 → 2 := fun h ↦ by
    have hle := h.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici v₂)
    have hinter : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (T : Set ℝ)ᶜ = 0 →
        m.real (Ici v₂) = m.real {v₂} := fun m _ hmT ↦ by
      rw [measureReal_eq_sum_of_support m hmT, Finset.sum_pair hv.ne]
      simp [hv.not_ge]
    rw [← hinter μ hμT, ← hinter ν hνT, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top ν _) hle
  tfae_have 2 → 1 := fun hle ↦ by
    rw [lawLRDominated_iff_mul_le_mul]
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hzero : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (T : Set ℝ)ᶜ = 0 →
          ∀ z : ℝ, z ≠ v₁ → z ≠ v₂ → m.real {z} = 0 := fun m _ hmT z hz₁ hz₂ ↦ by
        have hle0 : m {z} ≤ m (T : Set ℝ)ᶜ :=
          measure_mono (singleton_subset_iff.2 (by simp [T, hz₁, hz₂]))
        rw [hmT] at hle0
        simp [measureReal_def, le_antisymm hle0 zero_le]
      by_cases hx₁ : x = v₁
      · by_cases hy₂ : y = v₂
        · have h1 : μ.real {v₁} = 1 - μ.real {v₂} := by linarith
          have h2 : ν.real {v₁} = 1 - ν.real {v₂} := by linarith
          have h3 : 0 ≤ μ.real {v₂} := measureReal_nonneg
          have h4 : 0 ≤ ν.real {v₂} := measureReal_nonneg
          rw [hx₁, hy₂, h1, h2]
          nlinarith
        · have hy₁ : y ≠ v₁ := hx₁ ▸ hlt.ne'
          rw [hzero ν hνT y hy₁ hy₂, hzero μ hμT y hy₁ hy₂, zero_mul, mul_zero]
      · by_cases hx₂ : x = v₂
        · have hy₁ : y ≠ v₁ := (hv.trans (hx₂ ▸ hlt)).ne'
          have hy₂ : y ≠ v₂ := hx₂ ▸ hlt.ne'
          rw [hzero ν hνT y hy₁ hy₂, hzero μ hμT y hy₁ hy₂, zero_mul, mul_zero]
        · rw [hzero ν hνT x hx₁ hx₂, hzero μ hμT x hx₁ hx₂, mul_zero, zero_mul]
  tfae_finish

end LikelihoodRatioOrder

/-! ### MLRP, Optimism, Pessimism, and Strengthening Definitions -/

section OptimismDefs

/-- A signaling structure `(S, σ)` has the **monotone likelihood ratio property (MLRP)** on
ordered spaces `Θ` and `S` if `θ₁ ≤ θ₂` implies `σ θ₂ ≥_lr σ θ₁`. -/
def HasMLRP {Θ S : Type*} [MeasurableSpace Θ] [Preorder Θ] [MeasurableSpace S] [Preorder S]
    (σ : Kernel Θ S) : Prop :=
  ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ → LawLRDominated (σ θ₁) (σ θ₂)

/-- Definitional unfolding of `HasMLRP`. -/
lemma hasMLRP_def {Θ S : Type*} [MeasurableSpace Θ] [Preorder Θ] [MeasurableSpace S] [Preorder S]
    (σ : Kernel Θ S) :
    HasMLRP σ = (∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ → LawLRDominated (σ θ₁) (σ θ₂)) := by rfl

/-- Characterization of `HasMLRP`. -/
@[simp, grind =]
lemma hasMLRP_iff {Θ S : Type*} [MeasurableSpace Θ] [Preorder Θ] [MeasurableSpace S] [Preorder S]
    {σ : Kernel Θ S} :
    HasMLRP σ ↔ ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ → LawLRDominated (σ θ₁) (σ θ₂) := by rfl

/-- Carroll's prior `π'` is a **$\Gamma$-strengthening** of Alice's prior `π` if
$\pi' = a \pi^\Gamma + (1 - a) \pi$ for some $a \in [0, 1]$. -/
def IsGammaStrengthening {Θ : Type*} [MeasurableSpace Θ] (π π' : Measure Θ) (Γ : Set Θ) : Prop :=
  ∃ a ∈ Icc (0 : ℝ) 1, π' = ENNReal.ofReal a • π[|Γ] + ENNReal.ofReal (1 - a) • π

/-- Definitional unfolding of `IsGammaStrengthening`. -/
lemma isGammaStrengthening_def {Θ : Type*} [MeasurableSpace Θ]
    (π π' : Measure Θ) (Γ : Set Θ) :
    IsGammaStrengthening π π' Γ =
      (∃ a ∈ Icc (0 : ℝ) 1, π' = ENNReal.ofReal a • π[|Γ] + ENNReal.ofReal (1 - a) • π) := by rfl

/-- Characterization of `IsGammaStrengthening`. -/
@[simp, grind =]
lemma isGammaStrengthening_iff {Θ : Type*} [MeasurableSpace Θ]
    {π π' : Measure Θ} {Γ : Set Θ} :
    IsGammaStrengthening π π' Γ ↔
      ∃ a ∈ Icc (0 : ℝ) 1, π' = ENNReal.ofReal a • π[|Γ] + ENNReal.ofReal (1 - a) • π := by rfl

/-- Pointwise real probability mass characterization of `IsGammaStrengthening` on finite discrete
state spaces. -/
theorem isGammaStrengthening_iff_real {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsFiniteMeasure π] [IsFiniteMeasure π']
    (Γ : Set Θ) :
    IsGammaStrengthening π π' Γ ↔
      ∃ a ∈ Icc (0 : ℝ) 1, ∀ θ : Θ, π'.real {θ} = a * (π[|Γ]).real {θ} + (1 - a) * π.real {θ} := by
  rw [isGammaStrengthening_iff]
  refine exists_congr fun a ↦ and_congr_right fun ha ↦ ?_
  constructor
  · rintro rfl θ
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.1,
      ENNReal.toReal_ofReal (sub_nonneg.2 ha.2), ← measureReal_def, ← measureReal_def]
  · intro h
    ext A hA
    have heq : ∀ θ : Θ, π' {θ} = (ENNReal.ofReal a • π[|Γ] + ENNReal.ofReal (1 - a) • π) {θ} := by
      intro θ
      have hθ := h θ
      rw [← ENNReal.ofReal_toReal (measure_ne_top π' {θ}), ← measureReal_def, hθ,
        ENNReal.ofReal_add (mul_nonneg ha.1 measureReal_nonneg)
          (mul_nonneg (sub_nonneg.2 ha.2) measureReal_nonneg),
        ENNReal.ofReal_mul ha.1, ENNReal.ofReal_mul (sub_nonneg.2 ha.2),
        measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp [smul_eq_mul]
    have _ : IsFiniteMeasure (ENNReal.ofReal a • π[|Γ] + ENNReal.ofReal (1 - a) • π) := by
      refine ⟨?_⟩
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    let _ := Fintype.ofFinite Θ
    rw [measure_eq_sum_of_support π' (T := Finset.univ) (by simp),
      measure_eq_sum_of_support (ENNReal.ofReal a • π[|Γ] + ENNReal.ofReal (1 - a) • π)
        (T := Finset.univ) (by simp)]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθ : θ ∈ A <;> simp [hθ, heq θ]

/-- Every prior is a `Γ`-strengthening of itself (via `a = 0`). -/
theorem isGammaStrengthening_self {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) (Γ : Set Θ) : IsGammaStrengthening π π Γ :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- The conditioned prior `π[|Γ]` is a `Γ`-strengthening of `π` (via `a = 1`). -/
theorem isGammaStrengthening_cond {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) (Γ : Set Θ) : IsGammaStrengthening π (π[|Γ]) Γ :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- Any `Γ`-strengthening of a probability measure when `π Γ ≠ 0` is a probability measure. -/
theorem IsGammaStrengthening.isProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    {π π' : Measure Θ} [IsProbabilityMeasure π] {Γ : Set Θ} (hΓ : π Γ ≠ 0)
    (h : IsGammaStrengthening π π' Γ) : IsProbabilityMeasure π' := by
  obtain ⟨a, ha, rfl⟩ := h
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add ha.1 (sub_nonneg.2 ha.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Carroll (with prior `π'`) is **$\Gamma$-optimistic** relative to Alice (with prior `π`) if
$(Q_\Gamma, \mathbb{P}') \ge_{\mathrm{lr}} (Q_\Gamma, \mathbb{P})$ for every finite
signaling structure `(S, σ)` on `Θ`. -/
def IsGammaOptimistic {Θ : Type*} [MeasurableSpace Θ]
    (π π' : Measure Θ) (Γ : Set Θ) : Prop :=
  ∀ {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Kernel Θ S), IsMarkovKernel σ →
      LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π'))

/-- Definitional unfolding of `IsGammaOptimistic`. -/
lemma isGammaOptimistic_def {Θ : Type*} [MeasurableSpace Θ]
    (π π' : Measure Θ) (Γ : Set Θ) :
    IsGammaOptimistic π π' Γ =
      (∀ {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ →
          LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π'))) := by rfl

/-- Characterization of `IsGammaOptimistic`. -/
@[simp, grind =]
lemma isGammaOptimistic_iff {Θ : Type*} [MeasurableSpace Θ]
    {π π' : Measure Θ} {Γ : Set Θ} :
    IsGammaOptimistic π π' Γ ↔
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ →
          LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π')) := by rfl

/-- Carroll (with prior `π'`) is **$\Gamma$-pessimistic** relative to Alice if
$(Q_\Gamma, \mathbb{P}) \ge_{\mathrm{lr}} (Q_\Gamma, \mathbb{P}')$ for every finite
signaling structure `(S, σ)` on `Θ`. -/
def IsGammaPessimistic {Θ : Type*} [MeasurableSpace Θ]
    (π π' : Measure Θ) (Γ : Set Θ) : Prop :=
  ∀ {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Kernel Θ S), IsMarkovKernel σ →
      LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π')) (posteriorLaw π σ Γ (σ ∘ₘ π))

/-- Definitional unfolding of `IsGammaPessimistic`. -/
lemma isGammaPessimistic_def {Θ : Type*} [MeasurableSpace Θ]
    (π π' : Measure Θ) (Γ : Set Θ) :
    IsGammaPessimistic π π' Γ =
      (∀ {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ →
          LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π')) (posteriorLaw π σ Γ (σ ∘ₘ π))) := by rfl

/-- Characterization of `IsGammaPessimistic`. -/
@[simp, grind =]
lemma isGammaPessimistic_iff {Θ : Type*} [MeasurableSpace Θ]
    {π π' : Measure Θ} {Γ : Set Θ} :
    IsGammaPessimistic π π' Γ ↔
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ →
          LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π')) (posteriorLaw π σ Γ (σ ∘ₘ π)) := by rfl

/-- Carroll is **monotonic-optimistic** relative to `π` if
$(Q_\Gamma, \mathbb{P}') \ge_{\mathrm{lr}} (Q_\Gamma, \mathbb{P})$ for every upper set
$\Gamma \subseteq \Theta$ and every finite MLRP signaling structure `(S, σ)`. -/
def IsMonotonicOptimistic {Θ : Type*} [MeasurableSpace Θ] [Preorder Θ]
    (π π' : Measure Θ) : Prop :=
  ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
    (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ →
      ∀ Γ : Set Θ, IsUpperSet Γ →
        LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π'))

/-- Definitional unfolding of `IsMonotonicOptimistic`. -/
lemma isMonotonicOptimistic_def {Θ : Type*} [MeasurableSpace Θ] [Preorder Θ]
    (π π' : Measure Θ) :
    IsMonotonicOptimistic π π' =
      (∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ →
          ∀ Γ : Set Θ, IsUpperSet Γ →
            LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π'))) := by rfl

/-- Characterization of `IsMonotonicOptimistic`. -/
@[simp, grind =]
lemma isMonotonicOptimistic_iff {Θ : Type*} [MeasurableSpace Θ] [Preorder Θ]
    {π π' : Measure Θ} :
    IsMonotonicOptimistic π π' ↔
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ →
          ∀ Γ : Set Θ, IsUpperSet Γ →
            LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π')) := by rfl

/-- `π'` is a **monotonic strengthening** of `π` if `π'` is obtained from `π` by a finite sequence
of upper-set $\Gamma_i$-strengthenings (each with $\pi_{i-1}(\Gamma_i) > 0$). -/
inductive IsMonotonicStrengthening {Θ : Type*} [MeasurableSpace Θ] [Preorder Θ] :
    Measure Θ → Measure Θ → Prop
  | refl (π : Measure Θ) : IsMonotonicStrengthening π π
  | step {π₁ π₂ π₃ : Measure Θ} {Γ : Set Θ} :
      IsMonotonicStrengthening π₁ π₂ → IsUpperSet Γ → π₂ Γ ≠ 0 →
      IsGammaStrengthening π₂ π₃ Γ → IsMonotonicStrengthening π₁ π₃

/-- Single upper-set strengthening gives a monotonic strengthening. -/
theorem IsGammaStrengthening.to_isMonotonicStrengthening {Θ : Type*} [MeasurableSpace Θ]
    [Preorder Θ] {π₁ π₂ : Measure Θ} {Γ : Set Θ} (hΓ_up : IsUpperSet Γ) (hΓ_nz : π₁ Γ ≠ 0)
    (h : IsGammaStrengthening π₁ π₂ Γ) : IsMonotonicStrengthening π₁ π₂ :=
  IsMonotonicStrengthening.step (IsMonotonicStrengthening.refl π₁) hΓ_up hΓ_nz h

/-- `IsMonotonicStrengthening` is transitive. -/
theorem IsMonotonicStrengthening.trans {Θ : Type*} [MeasurableSpace Θ] [Preorder Θ]
    {π₁ π₂ π₃ : Measure Θ} (h₁₂ : IsMonotonicStrengthening π₁ π₂)
    (h₂₃ : IsMonotonicStrengthening π₂ π₃) : IsMonotonicStrengthening π₁ π₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step _ hΓ hnz hstep ih => exact IsMonotonicStrengthening.step ih hΓ hnz hstep

/-- Every intermediate distribution reached by `IsMonotonicStrengthening` from a probability
measure is a probability measure. -/
theorem IsMonotonicStrengthening.isProbabilityMeasure_right {Θ : Type*} [MeasurableSpace Θ]
    [Preorder Θ] {π π' : Measure Θ} [IsProbabilityMeasure π]
    (h : IsMonotonicStrengthening π π') : IsProbabilityMeasure π' := by
  induction h with
  | refl => infer_instance
  | step _ _ hnz hstep ih =>
    have _ : IsProbabilityMeasure _ := ih
    exact hstep.isProbabilityMeasure hnz

/-- Real probability mass vector `θ ↦ π.real {θ}` on `Θ`. -/
noncomputable def pmfVec {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) : Θ → ℝ :=
  fun θ ↦ π.real {θ}

/-- Definitional unfolding of `pmfVec`. -/
lemma pmfVec_def {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) :
    pmfVec π = fun θ ↦ π.real {θ} := by rfl

/-- Pointwise evaluation of `pmfVec`. -/
@[simp, grind =]
lemma pmfVec_apply {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) (θ : Θ) :
    pmfVec π θ = π.real {θ} := by rfl

/-- Injectivity of `pmfVec` on finite discrete finite measures. -/
theorem pmfVec_injective {Θ : Type*} [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {μ ν : Measure Θ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : pmfVec μ = pmfVec ν) :
    μ = ν := by
  let _ := Fintype.ofFinite Θ
  ext A hA
  rw [measure_eq_sum_of_support μ (T := Finset.univ) (by simp),
    measure_eq_sum_of_support ν (T := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθ : θ ∈ A
  · have hθr : μ.real {θ} = ν.real {θ} := congrFun h θ
    simp only [hθ, indicator_of_mem]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {θ}),
      ← ENNReal.ofReal_toReal (measure_ne_top ν {θ}), ← measureReal_def, ← measureReal_def, hθr]
  · simp [hθ]

end OptimismDefs

end Papers.arxiv_2209_11601

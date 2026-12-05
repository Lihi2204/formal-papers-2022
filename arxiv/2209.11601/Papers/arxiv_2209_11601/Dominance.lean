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

public import Papers.arxiv_2209_11601.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dominance of Posterior Probabilities

Formalization of Section 1 of Sergiu Hart and Yosef Rinott,
*"Posterior Probabilities: Dominance and Optimism"*, `arXiv:2209.11601v1`
(*Economics Letters* 194, September 2020, Article 109352), together with Section 1 of the
Supplementary Material, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_11601.integral_posteriorLaw_signal_eq_prior`: Alice's ex-ante expectation
  of $Q_\Gamma$ equals the prior probability $\pi(\Gamma)$.
* `Papers.arxiv_2209_11601.mul_posteriorLaw_cond_apply_singleton`,
  `Papers.arxiv_2209_11601.posteriorLaw_cond_apply_singleton`: Bayes atom identity
  $\mathbb{P}^\Gamma(Q_\Gamma = q) = (q / \pi(\Gamma)) \cdot \mathbb{P}(Q_\Gamma = q)$.
* `Papers.arxiv_2209_11601.prop1_posteriorLaw_lrDominated`,
  `Papers.arxiv_2209_11601.posteriorLaw_cond_eq_of_isUninformativeAbout`,
  `Papers.arxiv_2209_11601.posteriorLaw_cond_eq_iff_isUninformativeAbout`,
  `Papers.arxiv_2209_11601.prop1_posteriorLaw_strictLRDominated`,
  `Papers.arxiv_2209_11601.prop1_posteriorLaw_strictLRDominated_iff`,
  `Papers.arxiv_2209_11601.prop1_posteriorLaw_strict_mul_lt_mul`: weak and strict
  likelihood-ratio dominance of $(Q_\Gamma, \mathbb{P}^\Gamma)$ over $(Q_\Gamma, \mathbb{P})$.
* `Papers.arxiv_2209_11601.prop1_posteriorLaw_stochasticallyDominated`,
  `Papers.arxiv_2209_11601.prop1_integral_le_of_monotone`,
  `Papers.arxiv_2209_11601.prop1_integral_lt_of_strictMono`,
  `Papers.arxiv_2209_11601.prop1_integral_cond_le_of_monotone`: first-order stochastic
  dominance, monotone asset-pricing comparisons, and conditional expectation dominance given
  $Q_\Gamma \in A$.
* `Papers.arxiv_2209_11601.mul_integral_posteriorLaw_cond_eq_integral_sq`,
  `Papers.arxiv_2209_11601.mul_sub_integral_posteriorLaw_cond_eq_variance`,
  `Papers.arxiv_2209_11601.cor2_submartingale`,
  `Papers.arxiv_2209_11601.cor2_submartingale_strict`,
  `Papers.arxiv_2209_11601.cor2_submartingale_strict_iff`: second-moment/variance identities and
  the submartingale inequality $\mathbb{E}^\Gamma[Q_\Gamma] \ge \pi(\Gamma)$.
* `Papers.arxiv_2209_11601.comp_cond_singleton_eq`,
  `Papers.arxiv_2209_11601.prop1_posteriorLaw_singleton_lrDominated`,
  `Papers.arxiv_2209_11601.cor2_submartingale_singleton`: singleton specialization
  $\Gamma = \{\theta_0\}$ in Bayesian parameter estimation.
* `Papers.arxiv_2209_11601.sec1ExamplePrior`, `Papers.arxiv_2209_11601.sec1ExampleGamma`,
  `Papers.arxiv_2209_11601.sec1ExampleKernel`, and `sec1Example_*` theorems: three-state
  binary-signal example verifying all table entries, strict dominance for $\Gamma = \{1, 2\}$, and
  strict reversal when Carroll knows $\{2\}$.

## Source correspondence

* `2.tex`: prior expectation (lines 151–152), Footnote 5 (lines
  143–146), Proposition 1 (, lines 172–199), FSD & asset-pricing conditional
  expectations (lines 177–187, 223–246), strict dominance (lines 203–206), Corollary 2
  (, lines 212–221), singleton estimation (lines 263–270), and Section 1
  Example (lines 272–301).
* `3.tex`: Section 1 Example and reversal proof (lines 81–110).

## Formalization Notes

None in Section 1; conditioning in `prop1_integral_cond_le_of_monotone` carries the standard
positivity guard `posteriorLaw π σ Γ (σ ∘ₘ π[|Γ]) A ≠ 0` so that the conditioning event
$Q_\Gamma \in A$ has positive probability under $\mathbb{P}^\Gamma$ (and under $\mathbb{P}$).
-/

public section

namespace Papers.arxiv_2209_11601

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

/-! ### Finite-measure instance and private helpers -/

section PrivateHelpers

/-- `posteriorLaw` of a finite measure is a finite measure. -/
instance isFiniteMeasure_posteriorLaw {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) [IsFiniteMeasure μ] :
    IsFiniteMeasure (posteriorLaw π σ Γ μ) := by
  rw [posteriorLaw_def]; infer_instance

private lemma sum_probReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  classical
  have huniv : (univ : Set α) = ⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α) := by ext x; simp
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint (fun a : α ↦ ({a} : Set α)) :=
    fun _ _ _ _ hxy ↦ disjoint_singleton.2 hxy
  have hm : μ univ = ∑ a : α, μ {a} := by
    conv_lhs => rw [huniv]
    exact measure_biUnion_finset hdisj fun a _ ↦ measurableSet_singleton a
  rw [← probReal_univ (μ := μ), measureReal_def, hm,
    ENNReal.toReal_sum fun a _ ↦ measure_ne_top μ {a}]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma integrable_posteriorLaw_of_measurable {Θ S : Type*} [Finite S]
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ) (μ : Measure S) [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable φ (posteriorLaw π σ Γ μ) := by
  let _ := Fintype.ofFinite S
  let T : Finset ℝ := Finset.image (posteriorProb π σ Γ) Finset.univ
  refine Integrable.of_bound hφ.aestronglyMeasurable (∑ x ∈ T, ‖φ x‖) ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (posteriorLaw_support_image π σ Γ μ)
  simp only [mem_ofPred_eq, mem_compl_iff, Finset.mem_coe] at hx ⊢
  exact fun hxT ↦ hx (Finset.single_le_sum (fun y _ ↦ norm_nonneg (φ y)) hxT)

private lemma comp_apply_singleton_real_fintype {Θ S : Type*} [Fintype Θ] [MeasurableSpace Θ]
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

end PrivateHelpers

/-! ### Ex-ante posterior expectation and Bayes atom identity -/

section DominanceGeneral

/-- Law of iterated expectations for the posterior probability: Alice's ex-ante expectation of
$Q_\Gamma$ under the signal marginal $\sigma \circ_m \pi$ equals $\pi(\Gamma)$. -/
theorem integral_posteriorLaw_signal_eq_prior {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ] (Γ : Set Θ) :
    ∫ q, q ∂(posteriorLaw π σ Γ (σ ∘ₘ π)) = π.real Γ := by
  let _ := Fintype.ofFinite S
  rw [integral_posteriorLaw_eq_sum π σ Γ (σ ∘ₘ π) (φ := fun q ↦ q) measurable_id']
  have hterm : ∀ s : S,
      (σ ∘ₘ π).real {s} * posteriorProb π σ Γ s = π.real Γ * (σ ∘ₘ π[|Γ]).real {s} := fun s ↦ by
    rw [mul_comm, posteriorProb_mul_signal_eq]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hΓ : π Γ = 0
  · simp [measureReal_def, hΓ]
  · have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
    rw [sum_probReal_singleton_eq_one (σ ∘ₘ π[|Γ]), mul_one]

/-- Cross-multiplied Bayes identity on atoms of `posteriorLaw`: for every $q \in \mathbb{R}$,
$\pi(\Gamma) \cdot \mathbb{P}^\Gamma(Q_\Gamma = q) = q \cdot \mathbb{P}(Q_\Gamma = q)$. -/
theorem mul_posteriorLaw_cond_apply_singleton {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) (q : ℝ) :
    π.real Γ * (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])).real {q} =
      q * (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q} := by
  classical
  let _ := Fintype.ofFinite S
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  rw [posteriorLaw_apply_singleton π σ Γ (σ ∘ₘ π[|Γ]) q,
    posteriorLaw_apply_singleton π σ Γ (σ ∘ₘ π) q, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hsq : posteriorProb π σ Γ s = q
  · simp only [mem_ofPred_eq, hsq, indicator_of_mem]
    rw [← hsq, ← posteriorProb_mul_signal_eq]
  · simp [hsq]

/-- Ratio form of the Bayes identity on atoms of `posteriorLaw`: when $\pi(\Gamma) \neq 0$,
$\mathbb{P}^\Gamma(Q_\Gamma = q) = (q / \pi(\Gamma)) \cdot \mathbb{P}(Q_\Gamma = q)$ for every
$q \in \mathbb{R}$. -/
theorem posteriorLaw_cond_apply_singleton {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) (q : ℝ) :
    (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])).real {q} =
      (q / π.real Γ) * (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q} := by
  have hΓ_ne : π.real Γ ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨hΓ, measure_ne_top π Γ⟩
  rw [div_mul_eq_mul_div, eq_div_iff hΓ_ne, mul_comm]
  exact mul_posteriorLaw_cond_apply_singleton π σ hΓ q

/-! ### Likelihood-ratio dominance and strictness -/

/-- Carroll's posterior probability distribution $(Q_\Gamma, \mathbb{P}^\Gamma)$ dominates Alice's
posterior probability distribution $(Q_\Gamma, \mathbb{P})$ in the likelihood ratio order whenever
$\pi(\Gamma) \neq 0$. -/
theorem prop1_posteriorLaw_lrDominated {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) :
    LawLRDominated
      (posteriorLaw π σ Γ (σ ∘ₘ π))
      (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) := by
  rw [lawLRDominated_iff_mul_le_mul]
  intro q₁ q₂ hq
  have hΓ_pos : 0 < π.real Γ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΓ (measure_ne_top π Γ)
  rw [posteriorLaw_cond_apply_singleton π σ hΓ q₁, posteriorLaw_cond_apply_singleton π σ hΓ q₂]
  set m₁ := (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₁}
  set m₂ := (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₂}
  have hcoeff : 0 ≤ m₁ * m₂ / π.real Γ :=
    div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) hΓ_pos.le
  calc
    m₂ * (q₁ / π.real Γ * m₁) = (m₁ * m₂ / π.real Γ) * q₁ := by ring
    _ ≤ (m₁ * m₂ / π.real Γ) * q₂ := mul_le_mul_of_nonneg_left hq hcoeff
    _ = m₁ * (q₂ / π.real Γ * m₂) := by ring

/-- On distinct positive-probability posterior values $q_1 < q_2$, the likelihood ratio between
Carroll's and Alice's posterior distributions increases strictly:
$\mathbb{P}(Q_\Gamma = q_2)\,\mathbb{P}^\Gamma(Q_\Gamma = q_1) <
\mathbb{P}(Q_\Gamma = q_1)\,\mathbb{P}^\Gamma(Q_\Gamma = q_2)$. -/
theorem prop1_posteriorLaw_strict_mul_lt_mul {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) {q₁ q₂ : ℝ} (hq : q₁ < q₂)
    (hq₁ : posteriorLaw π σ Γ (σ ∘ₘ π) {q₁} ≠ 0)
    (hq₂ : posteriorLaw π σ Γ (σ ∘ₘ π) {q₂} ≠ 0) :
    (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₂} *
        (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])).real {q₁} <
      (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₁} *
        (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])).real {q₂} := by
  have hΓ_pos : 0 < π.real Γ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΓ (measure_ne_top π Γ)
  have hm₁ : 0 < (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₁} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hq₁ (measure_ne_top _ _)
  have hm₂ : 0 < (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₂} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hq₂ (measure_ne_top _ _)
  rw [posteriorLaw_cond_apply_singleton π σ hΓ q₁, posteriorLaw_cond_apply_singleton π σ hΓ q₂]
  set m₁ := (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₁}
  set m₂ := (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q₂}
  have hcoeff : 0 < m₁ * m₂ / π.real Γ := div_pos (mul_pos hm₁ hm₂) hΓ_pos
  calc
    m₂ * (q₁ / π.real Γ * m₁) = (m₁ * m₂ / π.real Γ) * q₁ := by ring
    _ < (m₁ * m₂ / π.real Γ) * q₂ := mul_lt_mul_of_pos_left hq hcoeff
    _ = m₁ * (q₂ / π.real Γ * m₂) := by ring

/-- When $(S, \sigma)$ is completely uninformative about $\Gamma$ and $\pi(\Gamma) \neq 0$,
Carroll's and Alice's posterior distributions coincide (both equal $\delta_{\pi(\Gamma)}$). -/
theorem posteriorLaw_cond_eq_of_isUninformativeAbout {Θ S : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure Θ) [IsProbabilityMeasure π]
    (σ : Kernel Θ S) [IsMarkovKernel σ] {Γ : Set Θ} (hΓ : π Γ ≠ 0)
    (h : IsUninformativeAbout π σ Γ) :
    posteriorLaw π σ Γ (σ ∘ₘ π[|Γ]) = posteriorLaw π σ Γ (σ ∘ₘ π) := by
  rw [(isUninformativeAbout_iff_posteriorLaw_eq_dirac π σ Γ).1 h]
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  have hΓ_ne : π.real Γ ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨hΓ, measure_ne_top π Γ⟩
  rw [posteriorLaw_def]
  have hae : posteriorProb π σ Γ =ᵐ[σ ∘ₘ π[|Γ]] fun _ ↦ π.real Γ := by
    rw [Filter.EventuallyEq, ae_iff]
    have hset : {s : S | ¬ posteriorProb π σ Γ s = π.real Γ} =
        ⋃ s ∈ {s : S | posteriorProb π σ Γ s ≠ π.real Γ}, ({s} : Set S) := by ext s; simp
    rw [hset]
    refine (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun s hs ↦ ?_
    by_contra hcond_nz
    refine hs ((isUninformativeAbout_iff.1 h) s fun hsig0 ↦ ?_)
    have hmul := posteriorProb_mul_signal_eq π σ Γ s
    have hsr : (σ ∘ₘ π).real {s} = 0 := by simp [measureReal_def, hsig0]
    rw [hsr, mul_zero] at hmul
    have hcr : (σ ∘ₘ π[|Γ]).real {s} = 0 := (mul_eq_zero.1 hmul.symm).resolve_left hΓ_ne
    rw [measureReal_def] at hcr
    exact hcond_nz ((ENNReal.toReal_eq_zero_iff _).1 hcr |>.resolve_right (measure_ne_top _ _))
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- Under $\pi(\Gamma) \neq 0$, Carroll's posterior distribution equals Alice's if and only if
$(S, \sigma)$ is completely uninformative about $\Gamma$. -/
theorem posteriorLaw_cond_eq_iff_isUninformativeAbout {Θ S : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure Θ) [IsProbabilityMeasure π]
    (σ : Kernel Θ S) [IsMarkovKernel σ] {Γ : Set Θ} (hΓ : π Γ ≠ 0) :
    posteriorLaw π σ Γ (σ ∘ₘ π[|Γ]) = posteriorLaw π σ Γ (σ ∘ₘ π) ↔
      IsUninformativeAbout π σ Γ := by
  refine ⟨fun heq ↦ ?_, posteriorLaw_cond_eq_of_isUninformativeAbout π σ hΓ⟩
  rw [isUninformativeAbout_iff]
  intro s hs
  classical
  let _ := Fintype.ofFinite S
  let q := posteriorProb π σ Γ s
  have hs_pos : 0 < (σ ∘ₘ π).real {s} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hs (measure_ne_top _ _)
  have hq_pos : 0 < (posteriorLaw π σ Γ (σ ∘ₘ π)).real {q} := by
    rw [posteriorLaw_apply_singleton π σ Γ (σ ∘ₘ π) q]
    have hle := Finset.single_le_sum
      (f := fun s' : S ↦ ({s' : S | posteriorProb π σ Γ s' = q}).indicator
        (fun s' ↦ (σ ∘ₘ π).real {s'}) s')
      (fun s' _ ↦ indicator_nonneg (fun _ _ ↦ measureReal_nonneg) s') (Finset.mem_univ s)
    rw [indicator_of_mem (rfl : s ∈ {s' : S | posteriorProb π σ Γ s' = q})] at hle
    exact lt_of_lt_of_le hs_pos hle
  have hmul := mul_posteriorLaw_cond_apply_singleton π σ hΓ q
  rw [heq] at hmul
  exact (mul_right_cancel₀ hq_pos.ne' hmul).symm

/-- Strict likelihood-ratio dominance of posterior laws: when $\pi(\Gamma) \neq 0$ and
$(S, \sigma)$ is not completely uninformative about $\Gamma$, Carroll's posterior distribution
strictly dominates Alice's in the likelihood ratio order. -/
theorem prop1_posteriorLaw_strictLRDominated {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) (h_inf : ¬ IsUninformativeAbout π σ Γ) :
    LawStrictLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) := by
  rw [lawStrictLRDominated_iff]
  exact ⟨prop1_posteriorLaw_lrDominated π σ hΓ,
    fun heq ↦ h_inf ((posteriorLaw_cond_eq_iff_isUninformativeAbout π σ hΓ).1 heq.symm)⟩

/-- Exact equivalence for strict likelihood-ratio dominance: under $\pi(\Gamma) \neq 0$,
$(Q_\Gamma, \mathbb{P}^\Gamma) >_{\mathrm{lr}} (Q_\Gamma, \mathbb{P})$ holds if and only if
$(S, \sigma)$ is not completely uninformative about $\Gamma$. -/
theorem prop1_posteriorLaw_strictLRDominated_iff {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) :
    LawStrictLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) ↔
      ¬ IsUninformativeAbout π σ Γ := by
  refine ⟨fun h huninf ↦ ?_, prop1_posteriorLaw_strictLRDominated π σ hΓ⟩
  rw [lawStrictLRDominated_iff] at h
  exact h.2 (posteriorLaw_cond_eq_of_isUninformativeAbout π σ hΓ huninf).symm

/-! ### First-order stochastic dominance, asset pricing, and conditional expectations -/

/-- First-order stochastic dominance corollary: when $\pi(\Gamma) \neq 0$, Carroll's posterior
distribution $(Q_\Gamma, \mathbb{P}^\Gamma)$ first-order stochastically dominates Alice's
$(Q_\Gamma, \mathbb{P})$. -/
theorem prop1_posteriorLaw_stochasticallyDominated {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) :
    IsStochasticallyDominated
      (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) := by
  let _ := Fintype.ofFinite S
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  exact (prop1_posteriorLaw_lrDominated π σ hΓ).isStochasticallyDominated_of_support
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π))
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π[|Γ]))

/-- Monotone expectation (asset-pricing) comparison: for every monotone price function
$\varphi : \mathbb{R} \to \mathbb{R}$, Carroll's ex-ante expected price
$\mathbb{E}^\Gamma[\varphi(Q_\Gamma)]$ is at least Alice's market expectation
$\mathbb{E}[\varphi(Q_\Gamma)]$. -/
theorem prop1_integral_le_of_monotone {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∫ q, φ q ∂(posteriorLaw π σ Γ (σ ∘ₘ π)) ≤
      ∫ q, φ q ∂(posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) := by
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  exact (prop1_posteriorLaw_stochasticallyDominated π σ hΓ).integral_le_of_monotone
    hφ hφ.measurable
    (integrable_posteriorLaw_of_measurable π σ Γ (σ ∘ₘ π) hφ.measurable)
    (integrable_posteriorLaw_of_measurable π σ Γ (σ ∘ₘ π[|Γ]) hφ.measurable)

/-- Strict monotone expectation comparison: when $\pi(\Gamma) \neq 0$, $(S, \sigma)$ is not
completely uninformative about $\Gamma$, and $\varphi : \mathbb{R} \to \mathbb{R}$ is strictly
increasing, $\mathbb{E}[\varphi(Q_\Gamma)] < \mathbb{E}^\Gamma[\varphi(Q_\Gamma)]$. -/
theorem prop1_integral_lt_of_strictMono {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) (h_inf : ¬ IsUninformativeAbout π σ Γ)
    {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    ∫ q, φ q ∂(posteriorLaw π σ Γ (σ ∘ₘ π)) <
      ∫ q, φ q ∂(posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) := by
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  have hstrict :=
    (lawStrictLRDominated_iff.1 (prop1_posteriorLaw_strictLRDominated π σ hΓ h_inf)).2
  exact (prop1_posteriorLaw_stochasticallyDominated π σ hΓ).integral_lt_of_strictMono
    hstrict hφ
    (integrable_posteriorLaw_of_measurable π σ Γ (σ ∘ₘ π) hφ.monotone.measurable)
    (integrable_posteriorLaw_of_measurable π σ Γ (σ ∘ₘ π[|Γ]) hφ.monotone.measurable)

/-- Every event $A \subseteq \mathbb{R}$ having positive probability under Carroll's posterior law
$(Q_\Gamma, \mathbb{P}^\Gamma)$ also has positive probability under Alice's posterior law
$(Q_\Gamma, \mathbb{P})$. -/
theorem posteriorLaw_signal_ne_zero_of_cond_ne_zero {Θ S : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure Θ) [IsFiniteMeasure π]
    (σ : Kernel Θ S) [IsMarkovKernel σ] {Γ : Set Θ} (hΓ : π Γ ≠ 0)
    {A : Set ℝ} (hA : posteriorLaw π σ Γ (σ ∘ₘ π[|Γ]) A ≠ 0) :
    posteriorLaw π σ Γ (σ ∘ₘ π) A ≠ 0 := by
  classical
  let _ := Fintype.ofFinite S
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  intro hμ0
  apply hA
  let T : Finset ℝ := Finset.image (posteriorProb π σ Γ) Finset.univ
  have hsub : A ⊆ (⋃ q ∈ T.filter (· ∈ A), ({q} : Set ℝ)) ∪ (T : Set ℝ)ᶜ := fun x hxA ↦ by
    by_cases hxT : x ∈ T
    · exact Or.inl (mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hxT, hxA⟩, mem_singleton x⟩)
    · exact Or.inr hxT
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
  rw [posteriorLaw_support_image π σ Γ (σ ∘ₘ π[|Γ]), add_zero]
  refine (measure_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_eq_zero fun q hq ↦ ?_))
  have hμq0 : posteriorLaw π σ Γ (σ ∘ₘ π) {q} = 0 :=
    measure_mono_null (singleton_subset_iff.2 (Finset.mem_filter.1 hq).2) hμ0
  have hνqr : (posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])).real {q} = 0 := by
    rw [posteriorLaw_cond_apply_singleton π σ hΓ q]
    simp [measureReal_def, hμq0]
  rw [measureReal_def] at hνqr
  exact (ENNReal.toReal_eq_zero_iff _).1 hνqr |>.resolve_right (measure_ne_top _ _)

/-- Conditional expectation dominance given $Q_\Gamma \in A$: for every monotone function
$\varphi : \mathbb{R} \to \mathbb{R}$ and every set $A \subseteq \mathbb{R}$ with positive
probability under Carroll's posterior law $(Q_\Gamma, \mathbb{P}^\Gamma)$,
$\mathbb{E}[\varphi(Q_\Gamma) \mid Q_\Gamma \in A] \le
\mathbb{E}^\Gamma[\varphi(Q_\Gamma) \mid Q_\Gamma \in A]$. -/
theorem prop1_integral_cond_le_of_monotone {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) {A : Set ℝ}
    (hA : posteriorLaw π σ Γ (σ ∘ₘ π[|Γ]) A ≠ 0)
    {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∫ q, φ q ∂((posteriorLaw π σ Γ (σ ∘ₘ π))[|A]) ≤
      ∫ q, φ q ∂((posteriorLaw π σ Γ (σ ∘ₘ π[|Γ]))[|A]) := by
  let _ := Fintype.ofFinite S
  have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
  exact (prop1_posteriorLaw_lrDominated π σ hΓ).integral_cond_le_of_support
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π))
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π[|Γ]))
    (posteriorLaw_signal_ne_zero_of_cond_ne_zero π σ hΓ hA) hA hφ

/-! ### Submartingale inequality and second-moment / variance identities -/

/-- Second-moment identity relating Carroll's conditional posterior expectation to Alice's mean
squared posterior:
$\pi(\Gamma) \cdot \mathbb{E}^\Gamma[Q_\Gamma] = \mathbb{E}[Q_\Gamma^2]$. -/
theorem mul_integral_posteriorLaw_cond_eq_integral_sq {Θ S : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure Θ) [IsFiniteMeasure π]
    (σ : Kernel Θ S) [IsMarkovKernel σ] (Γ : Set Θ) :
    π.real Γ * ∫ q, q ∂(posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) =
      ∫ q, q ^ 2 ∂(posteriorLaw π σ Γ (σ ∘ₘ π)) := by
  let _ := Fintype.ofFinite S
  rw [integral_posteriorLaw_eq_sum π σ Γ (σ ∘ₘ π) (φ := fun q ↦ q ^ 2)
    (measurable_id'.pow_const 2)]
  by_cases hΓ : π Γ = 0
  · have hΓr : π.real Γ = 0 := by simp [measureReal_def, hΓ]
    rw [hΓr, zero_mul]
    exact (Finset.sum_eq_zero fun s _ ↦ by rw [posteriorProb_eq_bayes, hΓr]; ring).symm
  · have _ : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure hΓ
    rw [integral_posteriorLaw_eq_sum π σ Γ (σ ∘ₘ π[|Γ]) (φ := fun q ↦ q) measurable_id',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hbayes := posteriorProb_mul_signal_eq π σ Γ s
    calc
      π.real Γ * ((σ ∘ₘ π[|Γ]).real {s} * posteriorProb π σ Γ s) =
          (π.real Γ * (σ ∘ₘ π[|Γ]).real {s}) * posteriorProb π σ Γ s := by ring
      _ = (posteriorProb π σ Γ s * (σ ∘ₘ π).real {s}) * posteriorProb π σ Γ s := by rw [← hbayes]
      _ = (σ ∘ₘ π).real {s} * posteriorProb π σ Γ s ^ 2 := by ring

/-- Centered variance identity:
$\pi(\Gamma) \cdot (\mathbb{E}^\Gamma[Q_\Gamma] - \pi(\Gamma)) =
\mathbb{E}[(Q_\Gamma - \pi(\Gamma))^2]$. -/
theorem mul_sub_integral_posteriorLaw_cond_eq_variance {Θ S : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : Measure Θ) [IsProbabilityMeasure π]
    (σ : Kernel Θ S) [IsMarkovKernel σ] (Γ : Set Θ) :
    π.real Γ * (∫ q, q ∂(posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) - π.real Γ) =
      ∫ q, (q - π.real Γ) ^ 2 ∂(posteriorLaw π σ Γ (σ ∘ₘ π)) := by
  let _ := Fintype.ofFinite S
  rw [mul_sub, mul_integral_posteriorLaw_cond_eq_integral_sq π σ Γ,
    integral_posteriorLaw_eq_sum π σ Γ (σ ∘ₘ π) (φ := fun q ↦ q ^ 2)
      (measurable_id'.pow_const 2),
    integral_posteriorLaw_eq_sum π σ Γ (σ ∘ₘ π) (φ := fun q ↦ (q - π.real Γ) ^ 2)
      ((measurable_id'.sub measurable_const).pow_const 2)]
  have h1 := integral_posteriorLaw_signal_eq_prior π σ Γ
  rw [integral_posteriorLaw_eq_sum π σ Γ (σ ∘ₘ π) (φ := fun q ↦ q) measurable_id'] at h1
  have hprob := sum_probReal_singleton_eq_one (σ ∘ₘ π)
  have hexpand :
      ∑ s : S, (σ ∘ₘ π).real {s} * (posteriorProb π σ Γ s - π.real Γ) ^ 2 =
        (∑ s : S, (σ ∘ₘ π).real {s} * posteriorProb π σ Γ s ^ 2) -
          2 * π.real Γ * (∑ s : S, (σ ∘ₘ π).real {s} * posteriorProb π σ Γ s) +
          π.real Γ ^ 2 * (∑ s : S, (σ ∘ₘ π).real {s}) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, h1, hprob]; ring

/-- Submartingale inequality for the posterior probability relative to $\mathbb{P}^\Gamma$:
when $\pi(\Gamma) \neq 0$, Carroll's conditional expectation $\mathbb{E}^\Gamma[Q_\Gamma]$ is at
least the prior probability $\pi(\Gamma)$. -/
theorem cor2_submartingale {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) :
    π.real Γ ≤ ∫ q, q ∂(posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) := by
  rw [← integral_posteriorLaw_signal_eq_prior π σ Γ]
  exact prop1_integral_le_of_monotone π σ hΓ monotone_id

/-- Strict submartingale inequality: when $\pi(\Gamma) \neq 0$ and $(S, \sigma)$ is not completely
uninformative about $\Gamma$, $\pi(\Gamma) < \mathbb{E}^\Gamma[Q_\Gamma]$. -/
theorem cor2_submartingale_strict {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) (h_inf : ¬ IsUninformativeAbout π σ Γ) :
    π.real Γ < ∫ q, q ∂(posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) := by
  rw [← integral_posteriorLaw_signal_eq_prior π σ Γ]
  exact prop1_integral_lt_of_strictMono π σ hΓ h_inf strictMono_id

/-- Exact equivalence for the strict submartingale inequality: under $\pi(\Gamma) \neq 0$,
$\pi(\Gamma) < \mathbb{E}^\Gamma[Q_\Gamma]$ holds if and only if $(S, \sigma)$ is not completely
uninformative about $\Gamma$. -/
theorem cor2_submartingale_strict_iff {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {Γ : Set Θ} (hΓ : π Γ ≠ 0) :
    π.real Γ < ∫ q, q ∂(posteriorLaw π σ Γ (σ ∘ₘ π[|Γ])) ↔ ¬ IsUninformativeAbout π σ Γ := by
  refine ⟨fun hlt huninf ↦ ?_, cor2_submartingale_strict π σ hΓ⟩
  rw [posteriorLaw_cond_eq_of_isUninformativeAbout π σ hΓ huninf,
    integral_posteriorLaw_signal_eq_prior] at hlt
  exact lt_irrefl _ hlt

/-! ### Singleton-state Bayesian parameter-estimation specialization -/

/-- Conditioning on a positive-prior singleton state $\Gamma = \{\theta_0\}$ reduces the
conditional signal marginal $\sigma \circ_m \pi[|\{\theta_0\}]$ to the state signal distribution
$\sigma(\theta_0)$. -/
theorem comp_cond_singleton_eq {Θ S : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S)
    {θ₀ : Θ} (hθ₀ : π {θ₀} ≠ 0) :
    σ ∘ₘ π[|({θ₀} : Set Θ)] = σ θ₀ := by
  have hcond : π[|({θ₀} : Set Θ)] = Measure.dirac θ₀ := by
    ext A hA
    rw [cond_apply (measurableSet_singleton θ₀), Measure.dirac_apply' θ₀ hA]
    by_cases hmem : θ₀ ∈ A
    · rw [inter_eq_left.2 (singleton_subset_iff.2 hmem)]
      simp [hmem, ENNReal.inv_mul_cancel hθ₀ (measure_ne_top π {θ₀})]
    · have hinter : ({θ₀} : Set Θ) ∩ A = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hmem
      rw [hinter]; simp [hmem]
  rw [hcond]
  ext B hB
  rw [Measure.bind_apply hB σ.aemeasurable, lintegral_dirac]

/-- Bayesian parameter-estimation dominance: data generated under $\theta_0$ shifts the posterior
probability of $\{\theta_0\}$ upward in the likelihood ratio order. -/
theorem prop1_posteriorLaw_singleton_lrDominated {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {θ₀ : Θ} (hθ₀ : π {θ₀} ≠ 0) :
    LawLRDominated (posteriorLaw π σ {θ₀} (σ ∘ₘ π)) (posteriorLaw π σ {θ₀} (σ θ₀)) := by
  rw [← comp_cond_singleton_eq π σ hθ₀]
  exact prop1_posteriorLaw_lrDominated π σ hθ₀

/-- Bayesian parameter-estimation expectation inequality:
$\pi(\{\theta_0\}) \le \mathbb{E}^{\theta_0}[Q_{\{\theta_0\}}]$. -/
theorem cor2_submartingale_singleton {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsProbabilityMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    {θ₀ : Θ} (hθ₀ : π {θ₀} ≠ 0) :
    π.real {θ₀} ≤ ∫ q, q ∂(posteriorLaw π σ {θ₀} (σ θ₀)) := by
  rw [← comp_cond_singleton_eq π σ hθ₀]
  exact cor2_submartingale π σ hθ₀

end DominanceGeneral

/-! ### Three-state binary-signal example and dominance reversal -/

section Sec1Example

/-- Uniform prior $\pi$ on the three-state space `Fin 3` ($\{0, 1, 2\}$ representing
$\{\alpha, \beta, \gamma\}$), assigning mass $1/3$ to each state. -/
noncomputable def sec1ExamplePrior : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac 2

/-- Definitional unfolding of `sec1ExamplePrior`. -/
lemma sec1ExamplePrior_def :
    sec1ExamplePrior =
      (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 2 := by rfl

/-- The target event $\Gamma = \{1, 2\} \subseteq \mathrm{Fin}\,3$ representing
$\{\beta, \gamma\}$. -/
def sec1ExampleGamma : Set (Fin 3) := {1, 2}

/-- Definitional unfolding of `sec1ExampleGamma`. -/
lemma sec1ExampleGamma_def : sec1ExampleGamma = ({1, 2} : Set (Fin 3)) := by rfl

/-- Membership characterization for `sec1ExampleGamma`. -/
@[simp, grind =]
lemma mem_sec1ExampleGamma_iff {θ : Fin 3} :
    θ ∈ sec1ExampleGamma ↔ θ = 1 ∨ θ = 2 := by
  simp [sec1ExampleGamma_def]

/-- Binary signaling structure $\sigma : \mathrm{Kernel}\,(\mathrm{Fin}\,3)\,(\mathrm{Fin}\,2)$
with $\sigma(1 \mid 0) = 3/8$, $\sigma(1 \mid 1) = 3/4$, and $\sigma(1 \mid 2) = 1/2$. -/
noncomputable def sec1ExampleKernel : Kernel (Fin 3) (Fin 2) where
  toFun
    | 0 => (5 / 8 : ℝ≥0∞) • Measure.dirac 0 + (3 / 8 : ℝ≥0∞) • Measure.dirac 1
    | 1 => (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1
    | 2 => (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  measurable' := measurable_of_finite _

/-- Pointwise evaluation of `sec1ExampleKernel` at state $0$. -/
@[simp]
lemma sec1ExampleKernel_apply_zero :
    sec1ExampleKernel 0 =
      (5 / 8 : ℝ≥0∞) • Measure.dirac 0 + (3 / 8 : ℝ≥0∞) • Measure.dirac 1 := by rfl

/-- Pointwise evaluation of `sec1ExampleKernel` at state $1$. -/
@[simp]
lemma sec1ExampleKernel_apply_one :
    sec1ExampleKernel 1 =
      (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1 := by rfl

/-- Pointwise evaluation of `sec1ExampleKernel` at state $2$. -/
@[simp]
lemma sec1ExampleKernel_apply_two :
    sec1ExampleKernel 2 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by rfl

private lemma isProb_fin2_pair {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • Measure.dirac (0 : Fin 2) + b • Measure.dirac 1) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  exact hab

/-- `sec1ExamplePrior` is a probability measure on `Fin 3`. -/
instance isProbabilityMeasure_sec1ExamplePrior : IsProbabilityMeasure sec1ExamplePrior := by
  refine ⟨?_⟩
  rw [sec1ExamplePrior_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- `sec1ExampleKernel` is a Markov kernel from `Fin 3` to `Fin 2`. -/
instance isMarkovKernel_sec1ExampleKernel : IsMarkovKernel sec1ExampleKernel := by
  refine ⟨fun θ ↦ ?_⟩
  fin_cases θ <;> dsimp
  · rw [sec1ExampleKernel_apply_zero]
    exact isProb_fin2_pair (by
      rw [ENNReal.div_add_div_same]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num))
  · rw [sec1ExampleKernel_apply_one]
    exact isProb_fin2_pair (by
      rw [ENNReal.div_add_div_same]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num))
  · rw [sec1ExampleKernel_apply_two]
    exact isProb_fin2_pair (by
      rw [ENNReal.div_add_div_same]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num))

/-- Each state in `Fin 3` has prior probability $1/3$ under `sec1ExamplePrior`. -/
theorem sec1ExamplePrior_real_singleton (θ : Fin 3) :
    sec1ExamplePrior.real {θ} = 1 / 3 := by
  have hm : sec1ExamplePrior {θ} = 1 / 3 := by
    rw [sec1ExamplePrior_def]
    fin_cases θ <;> simp [add_apply, smul_apply]
  rw [measureReal_def, hm, ENNReal.toReal_div]; norm_num

/-- The prior probability of $\Gamma = \{1, 2\}$ under `sec1ExamplePrior` equals $2/3$. -/
theorem sec1ExamplePrior_real_gamma :
    sec1ExamplePrior.real sec1ExampleGamma = 2 / 3 := by
  have hm : sec1ExamplePrior sec1ExampleGamma = 1 / 3 + 1 / 3 := by
    rw [sec1ExamplePrior_def, sec1ExampleGamma_def, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    simp
  rw [measureReal_def, hm, ENNReal.div_add_div_same, ENNReal.toReal_div]; norm_num

/-- `sec1ExamplePrior` assigns non-zero measure to `sec1ExampleGamma`. -/
theorem sec1ExamplePrior_gamma_ne_zero :
    sec1ExamplePrior sec1ExampleGamma ≠ 0 := by
  intro h0
  have hr := sec1ExamplePrior_real_gamma
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hr; norm_num at hr

/-- `sec1ExamplePrior` assigns non-zero measure to the singleton state $\{2\}$ ($\{\gamma\}$). -/
theorem sec1ExamplePrior_singleton_two_ne_zero :
    sec1ExamplePrior ({2} : Set (Fin 3)) ≠ 0 := by
  intro h0
  have hr := sec1ExamplePrior_real_singleton 2
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hr; norm_num at hr

private lemma eval_fin2_real (a b : ℝ≥0∞) :
    (a • Measure.dirac (0 : Fin 2) + b • Measure.dirac 1).real {0} = a.toReal ∧
    (a • Measure.dirac (0 : Fin 2) + b • Measure.dirac 1).real {1} = b.toReal := by
  constructor <;> simp [measureReal_def, add_apply, smul_apply]

private lemma sec1ExampleKernel_real_vals :
    (sec1ExampleKernel 0).real {0} = 5 / 8 ∧
    (sec1ExampleKernel 0).real {1} = 3 / 8 ∧
    (sec1ExampleKernel 1).real {0} = 1 / 4 ∧
    (sec1ExampleKernel 1).real {1} = 3 / 4 ∧
    (sec1ExampleKernel 2).real {0} = 1 / 2 ∧
    (sec1ExampleKernel 2).real {1} = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sec1ExampleKernel_apply_zero, (eval_fin2_real _ _).1, ENNReal.toReal_div]; norm_num
  · rw [sec1ExampleKernel_apply_zero, (eval_fin2_real _ _).2, ENNReal.toReal_div]; norm_num
  · rw [sec1ExampleKernel_apply_one, (eval_fin2_real _ _).1, ENNReal.toReal_div]; norm_num
  · rw [sec1ExampleKernel_apply_one, (eval_fin2_real _ _).2, ENNReal.toReal_div]; norm_num
  · rw [sec1ExampleKernel_apply_two, (eval_fin2_real _ _).1, ENNReal.toReal_div]; norm_num
  · rw [sec1ExampleKernel_apply_two, (eval_fin2_real _ _).2, ENNReal.toReal_div]; norm_num

private lemma sec1ExampleGamma_mem_flags :
    (0 : Fin 3) ∉ sec1ExampleGamma ∧
    (1 : Fin 3) ∈ sec1ExampleGamma ∧
    (2 : Fin 3) ∈ sec1ExampleGamma := by
  simp [mem_sec1ExampleGamma_iff]

/-- Unconditional probability of signal $1$ equals $13/24$: $\mathbb{P}(1) = 13/24$. -/
theorem sec1Example_signal_prob_one :
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior).real {1} = 13 / 24 := by
  obtain ⟨_, h01, _, h11, _, h21⟩ := sec1ExampleKernel_real_vals
  rw [comp_apply_singleton_real_fintype, Fin.sum_univ_three, sec1ExamplePrior_real_singleton 0,
    sec1ExamplePrior_real_singleton 1, sec1ExamplePrior_real_singleton 2, h01, h11, h21]
  norm_num

/-- Unconditional probability of signal $0$ equals $11/24$: $\mathbb{P}(0) = 11/24$. -/
theorem sec1Example_signal_prob_zero :
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior).real {0} = 11 / 24 := by
  obtain ⟨h00, _, h10, _, h20, _⟩ := sec1ExampleKernel_real_vals
  rw [comp_apply_singleton_real_fintype, Fin.sum_univ_three, sec1ExamplePrior_real_singleton 0,
    sec1ExamplePrior_real_singleton 1, sec1ExamplePrior_real_singleton 2, h00, h10, h20]
  norm_num

/-- Posterior probability of $\Gamma$ after signal $1$ equals $10/13$: $Q_\Gamma(1) = 10/13$. -/
theorem sec1Example_posteriorProb_one :
    posteriorProb sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma 1 = 10 / 13 := by
  obtain ⟨_, _, _, h11, _, h21⟩ := sec1ExampleKernel_real_vals
  obtain ⟨h0, h1, h2⟩ := sec1ExampleGamma_mem_flags
  rw [posteriorProb_eq_sum, sec1Example_signal_prob_one, Fin.sum_univ_three,
    indicator_of_notMem h0, indicator_of_mem h1, indicator_of_mem h2,
    sec1ExamplePrior_real_singleton 1, sec1ExamplePrior_real_singleton 2, h11, h21]
  norm_num

/-- Posterior probability of $\Gamma$ after signal $0$ equals $6/11$: $Q_\Gamma(0) = 6/11$. -/
theorem sec1Example_posteriorProb_zero :
    posteriorProb sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma 0 = 6 / 11 := by
  obtain ⟨_, _, h10, _, h20, _⟩ := sec1ExampleKernel_real_vals
  obtain ⟨h0, h1, h2⟩ := sec1ExampleGamma_mem_flags
  rw [posteriorProb_eq_sum, sec1Example_signal_prob_zero, Fin.sum_univ_three,
    indicator_of_notMem h0, indicator_of_mem h1, indicator_of_mem h2,
    sec1ExamplePrior_real_singleton 1, sec1ExamplePrior_real_singleton 2, h10, h20]
  norm_num

/-- Conditional-on-$\Gamma$ probability of signal $1$: $\mathbb{P}^\Gamma(1) = 5/8$. -/
theorem sec1Example_cond_gamma_signal_prob_one :
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|sec1ExampleGamma]).real {1} = 5 / 8 := by
  have hmul := posteriorProb_mul_signal_eq sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma 1
  rw [sec1Example_posteriorProb_one, sec1Example_signal_prob_one,
    sec1ExamplePrior_real_gamma] at hmul
  linarith

/-- Conditional-on-$\Gamma$ probability of signal $0$: $\mathbb{P}^\Gamma(0) = 3/8$. -/
theorem sec1Example_cond_gamma_signal_prob_zero :
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|sec1ExampleGamma]).real {0} = 3 / 8 := by
  have hmul := posteriorProb_mul_signal_eq sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma 0
  rw [sec1Example_posteriorProb_zero, sec1Example_signal_prob_zero,
    sec1ExamplePrior_real_gamma] at hmul
  linarith

/-- Conditional-on-$\{\gamma\}$ ($\{2\}$) probability of signal $1$ equals $1/2$:
$\mathbb{P}^\gamma(1) = 1/2$. -/
theorem sec1Example_cond_singleton_two_signal_prob_one :
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|({2} : Set (Fin 3))]).real {1} = 1 / 2 := by
  rw [comp_cond_singleton_eq sec1ExamplePrior sec1ExampleKernel
    sec1ExamplePrior_singleton_two_ne_zero]
  exact sec1ExampleKernel_real_vals.2.2.2.2.2

/-- Conditional-on-$\{\gamma\}$ ($\{2\}$) probability of signal $0$ equals $1/2$:
$\mathbb{P}^\gamma(0) = 1/2$. -/
theorem sec1Example_cond_singleton_two_signal_prob_zero :
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|({2} : Set (Fin 3))]).real {0} = 1 / 2 := by
  rw [comp_cond_singleton_eq sec1ExamplePrior sec1ExampleKernel
    sec1ExamplePrior_singleton_two_ne_zero]
  exact sec1ExampleKernel_real_vals.2.2.2.2.1

/-- Complete verification of all six entries in the three-state example table:
$\mathbb{P}(1) = 13/24$, $\mathbb{P}(0) = 11/24$, $\mathbb{P}^\Gamma(1) = 5/8$,
$\mathbb{P}^\Gamma(0) = 3/8$, $Q_\Gamma(1) = 10/13$, and $Q_\Gamma(0) = 6/11$. -/
theorem sec1Example_table :
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior).real {1} = 13 / 24 ∧
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior).real {0} = 11 / 24 ∧
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|sec1ExampleGamma]).real {1} = 5 / 8 ∧
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|sec1ExampleGamma]).real {0} = 3 / 8 ∧
    posteriorProb sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma 1 = 10 / 13 ∧
    posteriorProb sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma 0 = 6 / 11 :=
  ⟨sec1Example_signal_prob_one, sec1Example_signal_prob_zero,
    sec1Example_cond_gamma_signal_prob_one, sec1Example_cond_gamma_signal_prob_zero,
    sec1Example_posteriorProb_one, sec1Example_posteriorProb_zero⟩

/-- When Carroll knows $\Gamma = \{1, 2\}$, his belief $(Q_\Gamma, \mathbb{P}^\Gamma)$ strictly
dominates Alice's $(Q_\Gamma, \mathbb{P})$ in the likelihood ratio order:
$(Q_\Gamma, \mathbb{P}^\Gamma) >_{\mathrm{lr}} (Q_\Gamma, \mathbb{P})$. -/
theorem sec1Example_strictLRDominated_gamma :
    LawStrictLRDominated
      (posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior))
      (posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|sec1ExampleGamma])) := by
  refine prop1_posteriorLaw_strictLRDominated sec1ExamplePrior sec1ExampleKernel
    sec1ExamplePrior_gamma_ne_zero fun huninf ↦ ?_
  have hs1 : (sec1ExampleKernel ∘ₘ sec1ExamplePrior) {1} ≠ 0 := fun h0 ↦ by
    have hr := sec1Example_signal_prob_one
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hr; norm_num at hr
  have heq := (isUninformativeAbout_iff.1 huninf) 1 hs1
  rw [sec1Example_posteriorProb_one, sec1ExamplePrior_real_gamma] at heq; norm_num at heq

private lemma sec1Example_posteriorLaw_support (μ : Measure (Fin 2)) :
    posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma μ
      ({6 / 11, 10 / 13} : Set ℝ)ᶜ = 0 := by
  have himg :
      (Finset.image
        (posteriorProb sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma) Finset.univ : Set ℝ) =
        ({6 / 11, 10 / 13} : Set ℝ) := by
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range, Fin.exists_fin_two,
      sec1Example_posteriorProb_zero, sec1Example_posteriorProb_one, mem_insert_iff,
      mem_singleton_iff, eq_comm]
  rw [← himg]
  exact posteriorLaw_support_image sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma μ

private lemma sec1Example_posteriorLaw_apply_high (μ : Measure (Fin 2)) [IsFiniteMeasure μ] :
    (posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma μ).real {10 / 13} =
      μ.real {1} := by
  rw [posteriorLaw_apply_singleton, Fin.sum_univ_two]
  have h0 : (0 : Fin 2) ∉
      {s : Fin 2 | posteriorProb sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma s =
        10 / 13} := by simp [sec1Example_posteriorProb_zero]; norm_num
  have h1 : (1 : Fin 2) ∈
      {s : Fin 2 | posteriorProb sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma s =
        10 / 13} := by simp [sec1Example_posteriorProb_one]
  rw [indicator_of_notMem h0, indicator_of_mem h1, zero_add]

/-- Reversal of strict likelihood-ratio dominance when Carroll knows strictly more than $\Gamma$:
if Carroll knows that the state is $\gamma$ ($\{2\} \subsetneq \{1, 2\} = \Gamma$), then his
belief $(Q_\Gamma, \mathbb{P}^\gamma)$ is strictly dominated by Alice's $(Q_\Gamma, \mathbb{P})$:
$(Q_\Gamma, \mathbb{P}^\gamma) <_{\mathrm{lr}} (Q_\Gamma, \mathbb{P})$. -/
theorem sec1Example_strictLRDominated_reversal_singleton :
    LawStrictLRDominated
      (posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|({2} : Set (Fin 3))]))
      (posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior)) := by
  have _ : IsProbabilityMeasure (sec1ExamplePrior[|({2} : Set (Fin 3))]) :=
    cond_isProbabilityMeasure sec1ExamplePrior_singleton_two_ne_zero
  set μγ := posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|({2} : Set (Fin 3))])
  set μ := posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
    (sec1ExampleKernel ∘ₘ sec1ExamplePrior)
  have hμγ_high : μγ.real {10 / 13} = 1 / 2 := by
    rw [sec1Example_posteriorLaw_apply_high, sec1Example_cond_singleton_two_signal_prob_one]
  have hμ_high : μ.real {10 / 13} = 13 / 24 := by
    rw [sec1Example_posteriorLaw_apply_high, sec1Example_signal_prob_one]
  have htfae := (lawLRDominated_binary_tfae (μ := μγ) (ν := μ)
    (by norm_num : (6 / 11 : ℝ) < 10 / 13)
    (sec1Example_posteriorLaw_support _) (sec1Example_posteriorLaw_support _)).out 2 1
  rw [lawStrictLRDominated_iff]
  refine ⟨htfae.1 (by rw [hμγ_high, hμ_high]; norm_num), fun heq ↦ ?_⟩
  have hcongr := congrArg (fun m : Measure ℝ ↦ m.real {10 / 13}) heq
  rw [hμγ_high, hμ_high] at hcongr; norm_num at hcongr

/-- Asset-pricing reversal in the three-state example: for every strictly increasing function
$\varphi : \mathbb{R} \to \mathbb{R}$, Carroll values the asset strictly below the market when he
knows $\{\gamma\}$ ($\{2\}$), and strictly above the market when he knows $\Gamma = \{1, 2\}$:
$\mathbb{E}^\gamma[\varphi(Q_\Gamma)] < \mathbb{E}[\varphi(Q_\Gamma)] <
\mathbb{E}^\Gamma[\varphi(Q_\Gamma)]$. -/
theorem sec1Example_integral_reversal_of_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    ∫ q, φ q ∂(posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|({2} : Set (Fin 3))])) <
      ∫ q, φ q ∂(posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior)) ∧
    ∫ q, φ q ∂(posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior)) <
      ∫ q, φ q ∂(posteriorLaw sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma
        (sec1ExampleKernel ∘ₘ sec1ExamplePrior[|sec1ExampleGamma])) := by
  have _ : IsProbabilityMeasure (sec1ExamplePrior[|({2} : Set (Fin 3))]) :=
    cond_isProbabilityMeasure sec1ExamplePrior_singleton_two_ne_zero
  have hrev := lawStrictLRDominated_iff.1 sec1Example_strictLRDominated_reversal_singleton
  have hfsd := hrev.1.isStochasticallyDominated_of_support
    (posteriorLaw_support_image sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma _)
    (posteriorLaw_support_image sec1ExamplePrior sec1ExampleKernel sec1ExampleGamma _)
  refine ⟨hfsd.integral_lt_of_strictMono hrev.2 hφ
    (integrable_posteriorLaw_of_measurable _ _ _ _ hφ.monotone.measurable)
    (integrable_posteriorLaw_of_measurable _ _ _ _ hφ.monotone.measurable), ?_⟩
  exact prop1_integral_lt_of_strictMono sec1ExamplePrior sec1ExampleKernel
    sec1ExamplePrior_gamma_ne_zero
    ((prop1_posteriorLaw_strictLRDominated_iff sec1ExamplePrior sec1ExampleKernel
      sec1ExamplePrior_gamma_ne_zero).1 sec1Example_strictLRDominated_gamma) hφ

end Sec1Example

end Papers.arxiv_2209_11601

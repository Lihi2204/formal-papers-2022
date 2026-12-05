module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Analytic Mutual Information in
   Bayesian Neural Networks", arXiv:2201.09815 (v1), https://arxiv.org/abs/2201.09815. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.MeasureTheory.MeasurableSpace.StdSimplex
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Information-Theoretic Formulation of Bayesian Neural Networks

This module formalizes Section 2 of Jae Oh Woo,
*Analytic Mutual Information in Bayesian Neural Networks* (`arXiv:2201.09815v1`).

A Bayesian neural network on an input `x` with random model parameters `ω ~ P` produces an
encoded probability vector `Φ(x, ω) = (P_1(x, ω), ..., P_C(x, ω))` in the standard simplex
`StdSimplex ℝ≥0 ι` (`ι = Fin C`), followed by a categorical (multinoulli) class output
`Y(x, ω) ~ Categorical(Φ(x, ω))`.

## Main definitions

* `Papers.arxiv_2201_09815.categoricalChannelMeasure`: the joint measure on `X × ι` obtained by
  passing `μ : Measure X` through the categorical Markov kernel `x ↦ categoricalMeasure (K x)`.
* `Papers.arxiv_2201_09815.meanSimplex`: the expected probability vector `𝔼_μ[K(x)]` in
  `StdSimplex ℝ≥0 ι`.
* `Papers.arxiv_2201_09815.IsBayesianChannel`: the Markov-chain channel specification asserting
  that `P.map (fun ω ↦ (ω, Y ω)) = categoricalChannelMeasure P Φ`.
* `Papers.arxiv_2201_09815.simplexCategoricalEntropy`: Shannon entropy of a simplex probability
  vector `-∑ i, p_i log p_i`.
* `Papers.arxiv_2201_09815.outputShannonEntropy`: marginal Shannon entropy `H(Y(x, ω))`.
* `Papers.arxiv_2201_09815.aleatoricUncertainty`: expected conditional output entropy
  `𝔼_ω[H(Y(x, ω) | ω)]`.
* `Papers.arxiv_2201_09815.baldEpistemicUncertainty`: BALD mutual information
  `I(ω; Y(x, ω))`.

## Main results

* `Papers.arxiv_2201_09815.mutualInfo_categoricalChannelMeasure`: exact evaluation of
  `InformationTheory.mutualInfo (categoricalChannelMeasure μ K)` as marginal output entropy minus
  expected conditional categorical entropy.
* `Papers.arxiv_2201_09815.mutualInfoRV_param_eq_encoder`: Markov-chain equivalence
  `I(ω; Y(x, ω)) = I(Φ(x, ω); Y(x, ω))` (Equations (1)–(4)).
* `Papers.arxiv_2201_09815.bald_eq_outputEntropy_sub_aleatoric`: epistemic-aleatoric
  decomposition `BALD[x] = H(Y(x, ω)) - 𝔼_ω[H(Y(x, ω) | ω)]`.

## Source correspondence

* Section 2, Figure 1, and Equations (1)–(4)
  (–) of `main.tex`
  (`arXiv:2201.09815v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Convexity Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09815

section SimplexHelpers

private lemma measurable_simplex_weight_real {ι : Type*} (i : ι) :
    Measurable fun p : StdSimplex ℝ≥0 ι ↦ (p.weights i : ℝ) :=
  measurable_subtype_coe.comp
    ((measurable_pi_apply i).comp Convexity.StdSimplex.measurable_toFun_comp_weights)

private lemma measurable_simplex_weight_ennreal {ι : Type*} (i : ι) :
    Measurable fun p : StdSimplex ℝ≥0 ι ↦ (p.weights i : ℝ≥0∞) := by
  have heq : (fun p : StdSimplex ℝ≥0 ι ↦ (p.weights i : ℝ≥0∞)) =
      fun p : StdSimplex ℝ≥0 ι ↦ ENNReal.ofReal ((p.weights i : ℝ)) :=
    funext fun p ↦ (ENNReal.ofReal_coe_nnreal).symm
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (measurable_simplex_weight_real i)

private lemma simplex_sum_weights_real {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) :
    ∑ i : ι, (p.weights i : ℝ) = 1 := by
  have h1 : ∑ i : ι, p.weights i = 1 := by
    have h0 := p.total
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h0
  exact_mod_cast h1

private lemma simplex_sum_weights_ennreal {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) :
    ∑ i : ι, (p.weights i : ℝ≥0∞) = 1 := by
  have h1 : ∑ i : ι, p.weights i = 1 := by
    have h0 := p.total
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h0
  exact_mod_cast h1

private lemma simplex_weight_le_one {ι : Type*} [Finite ι] (p : StdSimplex ℝ≥0 ι) (i : ι) :
    (p.weights i : ℝ) ≤ 1 := by
  let _ := Fintype.ofFinite ι
  have hsum : ∑ j : ι, (p.weights j : ℝ) = 1 := simplex_sum_weights_real p
  have hle : (p.weights i : ℝ) ≤ ∑ j : ι, (p.weights j : ℝ) :=
    Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i)
  linarith

end SimplexHelpers

section SimplexEntropy

variable {ι : Type*} [Fintype ι]

/-- Shannon entropy `-∑ i, p_i * log p_i` of a categorical distribution parameterized by
`p : StdSimplex ℝ≥0 ι`. -/
def simplexCategoricalEntropy (p : StdSimplex ℝ≥0 ι) : ℝ :=
  -∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ)

/-- Definitional unfolding of `simplexCategoricalEntropy`. -/
theorem simplexCategoricalEntropy_def (p : StdSimplex ℝ≥0 ι) :
    simplexCategoricalEntropy p =
      -∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ) := by
  unfold simplexCategoricalEntropy; rfl

/-- `simplexCategoricalEntropy p` agrees with `InformationTheory.shannonEntropyReal` of
`TauCeti.Probability.categoricalMeasure p`. -/
theorem shannonEntropyReal_categoricalMeasure [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) :
    InformationTheory.shannonEntropyReal (TauCeti.Probability.categoricalMeasure p) =
      simplexCategoricalEntropy p := by
  rw [InformationTheory.shannonEntropyReal_def, simplexCategoricalEntropy_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.categoricalMeasure_real_singleton, Real.negMulLog]
  ring

/-- `simplexCategoricalEntropy` is nonnegative. -/
theorem simplexCategoricalEntropy_nonneg [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) :
    0 ≤ simplexCategoricalEntropy p := by
  rw [← shannonEntropyReal_categoricalMeasure]
  exact InformationTheory.shannonEntropyReal_nonneg _

/-- `simplexCategoricalEntropy` is bounded above by `Real.log (Fintype.card ι)`. -/
theorem simplexCategoricalEntropy_le_log_card [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ≥0 ι) :
    simplexCategoricalEntropy p ≤ Real.log (Fintype.card ι) := by
  rw [← shannonEntropyReal_categoricalMeasure]
  exact InformationTheory.shannonEntropyReal_le_log_card _

/-- On any probability space `μ : Measure X`, `x ↦ simplexCategoricalEntropy (K x)` is integrable
whenever `K` is measurable. -/
theorem integrable_simplexCategoricalEntropy {X : Type*} [MeasurableSpace X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    Integrable (fun x ↦ simplexCategoricalEntropy (K x)) μ := by
  have hm : Measurable fun x ↦ simplexCategoricalEntropy (K x) := by
    unfold simplexCategoricalEntropy
    have hcoord : ∀ i : ι, Measurable fun p : StdSimplex ℝ≥0 ι ↦ (p.weights i : ℝ) :=
      measurable_simplex_weight_real
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.log (Fintype.card ι))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (simplexCategoricalEntropy_nonneg (K x))]
  exact simplexCategoricalEntropy_le_log_card (K x)

end SimplexEntropy

section CategoricalChannel

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (m : α → Measure β) (t : Set β) :
    (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

private lemma lintegral_finset_sum_measure {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (m : α → Measure β) (f : β → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, m i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, lintegral_add_measure, ih, Finset.sum_insert hi]

private lemma lintegral_finset_sum_fun {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (f : α → β → ℝ≥0∞) (μ : Measure β) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_finset_sum_fun {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (f : α → β → ℝ) (μ : Measure β) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint law on `X × ι` generated by a prior `μ : Measure X` and a simplex-valued Markov kernel
`K : X → StdSimplex ℝ≥0 ι` via `x ↦ categoricalMeasure (K x)`. -/
def categoricalChannelMeasure (μ : Measure X) (K : X → StdSimplex ℝ≥0 ι) : Measure (X × ι) :=
  μ.bind fun x ↦ (Measure.dirac x).prod (TauCeti.Probability.categoricalMeasure (K x))

omit [MeasurableSingletonClass ι] in
/-- Definitional unfolding of `categoricalChannelMeasure`. -/
theorem categoricalChannelMeasure_def (μ : Measure X) (K : X → StdSimplex ℝ≥0 ι) :
    categoricalChannelMeasure μ K =
      μ.bind fun x ↦ (Measure.dirac x).prod (TauCeti.Probability.categoricalMeasure (K x)) := by
  unfold categoricalChannelMeasure; rfl

omit [MeasurableSingletonClass ι] in
private lemma dirac_prod_categoricalMeasure_apply (x : X) (p : StdSimplex ℝ≥0 ι)
    {s : Set (X × ι)} (hs : MeasurableSet s) :
    (Measure.dirac x).prod (TauCeti.Probability.categoricalMeasure p) s =
      ∑ i : ι, (p.weights i : ℝ≥0∞) * s.indicator 1 (x, i) := by
  rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    TauCeti.Probability.categoricalMeasure_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' i (measurable_prodMk_left hs), smul_eq_mul]
  by_cases hxi : (x, i) ∈ s <;> simp [hxi]

omit [MeasurableSingletonClass ι] in
private lemma measurable_dirac_prod_categorical {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    Measurable fun x : X ↦
      (Measure.dirac x).prod (TauCeti.Probability.categoricalMeasure (K x)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun x : X ↦ (Measure.dirac x).prod (TauCeti.Probability.categoricalMeasure (K x)) s) =
      fun x : X ↦ ∑ i : ι, ((K x).weights i : ℝ≥0∞) * s.indicator 1 (x, i) :=
    funext fun x ↦ dirac_prod_categoricalMeasure_apply x (K x) hs
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact ((measurable_simplex_weight_ennreal i).comp hK).mul
    ((measurable_indicator_const_iff 1).mpr
      (hs.preimage (measurable_id.prodMk measurable_const)))

omit [MeasurableSingletonClass ι] in
/-- Evaluation of `categoricalChannelMeasure μ K` on any measurable set `s : Set (X × ι)`. -/
theorem categoricalChannelMeasure_apply (μ : Measure X) {K : X → StdSimplex ℝ≥0 ι}
    (hK : Measurable K) {s : Set (X × ι)} (hs : MeasurableSet s) :
    categoricalChannelMeasure μ K s =
      ∑ i : ι, ∫⁻ x, ((K x).weights i : ℝ≥0∞) * s.indicator 1 (x, i) ∂μ := by
  rw [categoricalChannelMeasure_def,
    Measure.bind_apply hs (measurable_dirac_prod_categorical hK).aemeasurable]
  simp_rw [dirac_prod_categoricalMeasure_apply _ _ hs]
  refine lintegral_finset_sum_fun Finset.univ _ μ fun i _ ↦ ?_
  exact ((measurable_simplex_weight_ennreal i).comp hK).mul
    ((measurable_indicator_const_iff 1).mpr
      (hs.preimage (measurable_id.prodMk measurable_const)))

omit [MeasurableSingletonClass ι] in
/-- First marginal of `categoricalChannelMeasure μ K` is `μ`. -/
@[simp]
theorem fst_categoricalChannelMeasure (μ : Measure X) {K : X → StdSimplex ℝ≥0 ι}
    (hK : Measurable K) :
    (categoricalChannelMeasure μ K).fst = μ := by
  ext A hA
  rw [Measure.fst_apply hA, categoricalChannelMeasure_apply μ hK (measurable_fst hA)]
  have hsum :
      (∑ i : ι, ∫⁻ x, ((K x).weights i : ℝ≥0∞) * (Prod.fst ⁻¹' A).indicator 1 (x, i) ∂μ) =
      ∫⁻ x, (∑ i : ι, ((K x).weights i : ℝ≥0∞)) * A.indicator 1 x ∂μ := by
    rw [← lintegral_finset_sum_fun Finset.univ
      (fun i x ↦ ((K x).weights i : ℝ≥0∞) * (Prod.fst ⁻¹' A).indicator 1 (x, i)) μ
      fun i _ ↦ ((measurable_simplex_weight_ennreal i).comp hK).mul
        ((measurable_indicator_const_iff 1).mpr hA)]
    refine lintegral_congr fun x ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hsum]
  simp_rw [simplex_sum_weights_ennreal, one_mul]
  exact lintegral_indicator_one hA

omit [MeasurableSingletonClass ι] in
/-- `categoricalChannelMeasure μ K` is a probability measure whenever `μ` is. -/
theorem isProbabilityMeasure_categoricalChannelMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    IsProbabilityMeasure (categoricalChannelMeasure μ K) where
  measure_univ := by
    have h := fst_categoricalChannelMeasure μ hK
    rw [← Measure.fst_univ, h, measure_univ]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Integrability of each coordinate weight `x ↦ (K x).weights i` on a probability space. -/
theorem integrable_simplex_weight [Finite ι] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) (i : ι) :
    Integrable (fun x : X ↦ ((K x).weights i : ℝ)) μ := by
  have hm : Measurable fun x : X ↦ ((K x).weights i : ℝ) :=
    (measurable_simplex_weight_real i).comp hK
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact simplex_weight_le_one (K x) i

private lemma integral_finset_sum_prob {α : Type*} (s : Finset α) (f : α → X → ℝ)
    (μ : Measure X) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s _ μ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Expected simplex probability vector `𝔼_μ[K(x)]` in `StdSimplex ℝ≥0 ι`. -/
def meanSimplex (μ : Measure X) [IsProbabilityMeasure μ] (K : X → StdSimplex ℝ≥0 ι)
    (hK : Measurable K) : StdSimplex ℝ≥0 ι where
  weights := Finsupp.onFinset Finset.univ
    (fun i : ι ↦ (⟨∫ x, ((K x).weights i : ℝ) ∂μ,
      integral_nonneg fun _ ↦ NNReal.coe_nonneg _⟩ : ℝ≥0))
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    ext
    push_cast
    change (∑ i : ι, ∫ x, ((K x).weights i : ℝ) ∂μ) = 1
    rw [← integral_finset_sum_prob Finset.univ _ μ fun i _ ↦ integrable_simplex_weight μ hK i]
    simp_rw [simplex_sum_weights_real]
    simp

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Coordinate evaluation of `meanSimplex μ K hK`. -/
@[simp]
theorem meanSimplex_weights_apply (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → StdSimplex ℝ≥0 ι) (hK : Measurable K) (i : ι) :
    ((meanSimplex μ K hK).weights i : ℝ) = ∫ x, ((K x).weights i : ℝ) ∂μ := by
  unfold meanSimplex; rfl

omit [MeasurableSingletonClass ι] in
/-- Second marginal of `categoricalChannelMeasure μ K` is
`categoricalMeasure (meanSimplex μ K hK)`. -/
@[simp]
theorem snd_categoricalChannelMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    (categoricalChannelMeasure μ K).snd =
      TauCeti.Probability.categoricalMeasure (meanSimplex μ K hK) := by
  ext s hs
  rw [Measure.snd_apply hs, categoricalChannelMeasure_apply μ hK (measurable_snd hs),
    TauCeti.Probability.categoricalMeasure_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hi : i ∈ s
  · simp only [Set.mem_preimage, hi, Set.indicator_of_mem, Pi.one_apply, mul_one]
    have hlint := ofReal_integral_eq_lintegral_ofReal (integrable_simplex_weight μ hK i)
      (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
    rw [← ENNReal.ofReal_coe_nnreal, meanSimplex_weights_apply, hlint]
    refine lintegral_congr fun x ↦ ?_
    simp
  · simp [hi]

omit [MeasurableSingletonClass ι] in
/-- Pushforward of `categoricalChannelMeasure μ K` along `(f, id)` equals
`categoricalChannelMeasure (μ.map f) K'` whenever `K = K' ∘ f`. -/
theorem map_prodMap_id_categoricalChannelMeasure {Y : Type*} [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {K' : Y → StdSimplex ℝ≥0 ι}
    (hK' : Measurable K') :
    (categoricalChannelMeasure μ (K' ∘ f)).map (Prod.map f id) =
      categoricalChannelMeasure (μ.map f) K' := by
  ext s hs
  have hcomp : Measurable (K' ∘ f) := hK'.comp hf
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    categoricalChannelMeasure_apply μ hcomp ((hf.prodMap measurable_id) hs),
    categoricalChannelMeasure_apply (μ.map f) hK' hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : Measurable fun y : Y ↦ ((K' y).weights i : ℝ≥0∞) * s.indicator 1 (y, i) :=
    ((measurable_simplex_weight_ennreal i).comp hK').mul
      ((measurable_indicator_const_iff 1).mpr
        (hs.preimage (measurable_id.prodMk measurable_const)))
  rw [lintegral_map hm hf]
  rfl

private noncomputable def channelRN (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → StdSimplex ℝ≥0 ι) (hK : Measurable K) (z : X × ι) : ℝ :=
  if ((meanSimplex μ K hK).weights z.2 : ℝ) = 0 then 0
  else ((K z.1).weights z.2 : ℝ) / ((meanSimplex μ K hK).weights z.2 : ℝ)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma channelRN_nonneg (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → StdSimplex ℝ≥0 ι) (hK : Measurable K) (z : X × ι) :
    0 ≤ channelRN μ K hK z := by
  unfold channelRN
  split_ifs
  · exact le_rfl
  · exact div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private lemma measurable_channelRN (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → StdSimplex ℝ≥0 ι) (hK : Measurable K) :
    Measurable (channelRN μ K hK) := by
  classical
  have h1 : Measurable fun z : X × ι ↦ ((K z.1).weights z.2 : ℝ) := by
    have heq : (fun z : X × ι ↦ ((K z.1).weights z.2 : ℝ)) =
        fun z : X × ι ↦ ∑ i : ι, if z.2 = i then ((K z.1).weights i : ℝ) else 0 := by
      ext ⟨x, i⟩
      simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite (measurable_snd (measurableSet_singleton i))
      (((measurable_simplex_weight_real i).comp hK).comp measurable_fst)
      measurable_const
  have h2 : Measurable fun z : X × ι ↦ ((meanSimplex μ K hK).weights z.2 : ℝ) :=
    (measurable_of_countable fun i : ι ↦ ((meanSimplex μ K hK).weights i : ℝ)).comp measurable_snd
  unfold channelRN
  exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage h2) measurable_const (h1.div h2)

private lemma channel_eq_withDensity_prod_marginals (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    categoricalChannelMeasure μ K =
      ((categoricalChannelMeasure μ K).fst.prod (categoricalChannelMeasure μ K).snd).withDensity
        (fun z ↦ ENNReal.ofReal (channelRN μ K hK z)) := by
  let q := meanSimplex μ K hK
  have hfst := fst_categoricalChannelMeasure μ hK
  have hsnd := snd_categoricalChannelMeasure μ hK
  have hmeas_rn : Measurable fun z : X × ι ↦ ENNReal.ofReal (channelRN μ K hK z) :=
    ENNReal.measurable_ofReal.comp (measurable_channelRN μ K hK)
  ext s hs
  rw [withDensity_apply _ hs, hfst, hsnd, ← lintegral_indicator hs,
    lintegral_prod _ (hmeas_rn.indicator hs).aemeasurable]
  rw [categoricalChannelMeasure_apply μ hK hs]
  have hinner : ∀ x : X,
      (∫⁻ i : ι, s.indicator (fun z ↦ ENNReal.ofReal (channelRN μ K hK z)) (x, i)
        ∂TauCeti.Probability.categoricalMeasure q) =
      ∑ i : ι, (q.weights i : ℝ≥0∞) *
        (ENNReal.ofReal (channelRN μ K hK (x, i)) * s.indicator 1 (x, i)) := by
    intro x
    rw [TauCeti.Probability.categoricalMeasure_def,
      lintegral_finset_sum_measure Finset.univ _
        (fun j ↦ s.indicator (fun z ↦ ENNReal.ofReal (channelRN μ K hK z)) (x, j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm_slice :
        Measurable fun a : ι ↦ s.indicator (fun z ↦ ENNReal.ofReal (channelRN μ K hK z)) (x, a) :=
      (hmeas_rn.indicator hs).comp measurable_prodMk_left
    rw [lintegral_smul_measure, lintegral_dirac' i hm_slice]
    by_cases hxi : (x, i) ∈ s
    · simp only [Set.indicator_of_mem hxi, Pi.one_apply, smul_eq_mul, mul_one]
    · simp only [Set.indicator_of_notMem hxi, smul_eq_mul, mul_zero]
  rw [lintegral_congr hinner]
  rw [lintegral_finset_sum_fun Finset.univ
    (fun i x ↦ (q.weights i : ℝ≥0∞) *
      (ENNReal.ofReal (channelRN μ K hK (x, i)) * s.indicator 1 (x, i))) μ fun i _ ↦
    measurable_const.mul ((hmeas_rn.comp (measurable_id.prodMk measurable_const)).mul
      ((measurable_indicator_const_iff 1).mpr
        (hs.preimage (measurable_id.prodMk measurable_const))))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hqi : (q.weights i : ℝ) = 0
  · have hqi0 : (q.weights i : ℝ≥0∞) = 0 := by exact_mod_cast hqi
    simp only [hqi0, zero_mul, lintegral_zero]
    have hzero_int : ∫⁻ x, ((K x).weights i : ℝ≥0∞) ∂μ = 0 := by
      have hlint := ofReal_integral_eq_lintegral_ofReal (integrable_simplex_weight μ hK i)
        (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      have hq_int : ∫ x, ((K x).weights i : ℝ) ∂μ = 0 := hqi
      rw [hq_int, ENNReal.ofReal_zero] at hlint
      simpa using hlint.symm
    refine le_antisymm ?_ zero_le
    calc ∫⁻ x, ((K x).weights i : ℝ≥0∞) * s.indicator 1 (x, i) ∂μ
        ≤ ∫⁻ x, ((K x).weights i : ℝ≥0∞) * 1 ∂μ := by
          refine lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hxi : (x, i) ∈ s <;> simp [hxi]
      _ = 0 := by simpa using hzero_int
  · refine lintegral_congr fun x ↦ ?_
    have hrn : (q.weights i : ℝ≥0∞) * ENNReal.ofReal (channelRN μ K hK (x, i)) =
        ((K x).weights i : ℝ≥0∞) := by
      dsimp [channelRN]
      rw [ite_eq_right hqi, ENNReal.ofReal_div_of_pos (lt_of_le_of_ne (NNReal.coe_nonneg _)
        (Ne.symm hqi)), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
        ENNReal.mul_div_cancel (by exact_mod_cast hqi) ENNReal.coe_ne_top]
    rw [← mul_assoc, hrn]

private lemma integrable_klFun_channelRN (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    Integrable (fun z : X × ι ↦ InformationTheory.klFun (channelRN μ K hK z))
      ((categoricalChannelMeasure μ K).fst.prod (categoricalChannelMeasure μ K).snd) := by
  have : IsProbabilityMeasure (categoricalChannelMeasure μ K) :=
    isProbabilityMeasure_categoricalChannelMeasure μ hK
  let q := meanSimplex μ K hK
  have hm : Measurable fun z : X × ι ↦ InformationTheory.klFun (channelRN μ K hK z) :=
    InformationTheory.measurable_klFun.comp (measurable_channelRN μ K hK)
  let M : ℝ := 1 + ∑ i : ι,
    if ((q.weights i : ℝ) = 0) then 0
    else ((q.weights i : ℝ)⁻¹) * Real.log ((q.weights i : ℝ)⁻¹)
  have hM_nonneg : ∀ j : ι,
      0 ≤ if ((q.weights j : ℝ) = 0) then 0
        else ((q.weights j : ℝ)⁻¹) * Real.log ((q.weights j : ℝ)⁻¹) := fun j ↦ by
    split_ifs with hqj
    · exact le_rfl
    · have hpos : 0 < (q.weights j : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hqj)
      have hle1 : (q.weights j : ℝ) ≤ 1 := simplex_weight_le_one q j
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (Real.log_nonneg ((one_le_inv₀ hpos).mpr hle1))
  refine Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun ⟨x, i⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (InformationTheory.klFun_nonneg (channelRN_nonneg μ K hK _))]
  dsimp [channelRN, q, InformationTheory.klFun]
  split_ifs with hqi
  · simp only [zero_mul, sub_zero]
    have hsum_nn : 0 ≤ ∑ j : ι, if (q.weights j : ℝ) = 0 then 0
        else ((q.weights j : ℝ)⁻¹) * Real.log ((q.weights j : ℝ)⁻¹) :=
      Finset.sum_nonneg fun j _ ↦ hM_nonneg j
    linarith
  · have hpos : 0 < (q.weights i : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hqi)
    have hle1 : (q.weights i : ℝ) ≤ 1 := simplex_weight_le_one q i
    have h1_inv : 1 ≤ (q.weights i : ℝ)⁻¹ := (one_le_inv₀ hpos).mpr hle1
    have hlog_inv_nn : 0 ≤ Real.log ((q.weights i : ℝ)⁻¹) := Real.log_nonneg h1_inv
    have hkx0 : 0 ≤ ((K x).weights i : ℝ) := NNReal.coe_nonneg _
    have hkx1 : ((K x).weights i : ℝ) ≤ 1 := simplex_weight_le_one (K x) i
    set t : ℝ := ((K x).weights i : ℝ) / (q.weights i : ℝ)
    have ht0 : 0 ≤ t := div_nonneg hkx0 hpos.le
    have ht_le : t ≤ (q.weights i : ℝ)⁻¹ := by
      dsimp [t]
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) hkx1
    have htlog_le : t * Real.log t ≤ ((q.weights i : ℝ)⁻¹) * Real.log ((q.weights i : ℝ)⁻¹) := by
      by_cases hkx_eq : ((K x).weights i : ℝ) = 0
      · simp only [t, hkx_eq, zero_div, Real.log_zero, mul_zero]
        exact mul_nonneg (inv_nonneg.mpr hpos.le) hlog_inv_nn
      · have ht_pos : 0 < t := div_pos (lt_of_le_of_ne hkx0 (Ne.symm hkx_eq)) hpos
        have hlog_mono : Real.log t ≤ Real.log ((q.weights i : ℝ)⁻¹) :=
          Real.log_le_log ht_pos ht_le
        by_cases hlog_sign : 0 ≤ Real.log t
        · exact mul_le_mul ht_le hlog_mono hlog_sign (inv_nonneg.mpr hpos.le)
        · push Not at hlog_sign
          exact (mul_nonpos_of_nonneg_of_nonpos ht0 hlog_sign.le).trans
            (mul_nonneg (inv_nonneg.mpr hpos.le) hlog_inv_nn)
    have hterm_le :
        (if ((q.weights i : ℝ) = 0) then 0
          else ((q.weights i : ℝ)⁻¹) * Real.log ((q.weights i : ℝ)⁻¹)) ≤
        ∑ j : ι, if ((q.weights j : ℝ) = 0) then 0
          else ((q.weights j : ℝ)⁻¹) * Real.log ((q.weights j : ℝ)⁻¹) :=
      Finset.single_le_sum (fun j _ ↦ hM_nonneg j) (Finset.mem_univ i)
    rw [ite_eq_right hqi] at hterm_le
    linarith

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma integrable_weight_mul_log_weight [Finite ι] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) (i : ι) :
    Integrable (fun x : X ↦ ((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ)) μ := by
  have hm :
      Measurable fun x : X ↦ ((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ) := by
    have hc : Measurable fun x : X ↦ ((K x).weights i : ℝ) :=
      (measurable_simplex_weight_real i).comp hK
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  have hw0 : 0 ≤ ((K x).weights i : ℝ) := NNReal.coe_nonneg _
  have hw1 : ((K x).weights i : ℝ) ≤ 1 := simplex_weight_le_one (K x) i
  rw [Real.norm_eq_abs,
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw0 (Real.log_nonpos hw0 hw1))]
  by_cases hzero : ((K x).weights i : ℝ) = 0
  · simp [hzero]
  · have hw_pos : 0 < ((K x).weights i : ℝ) := lt_of_le_of_ne hw0 (Ne.symm hzero)
    have hlog_inv : Real.log (((K x).weights i : ℝ)⁻¹) ≤ ((K x).weights i : ℝ)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hw_pos)
    rw [Real.log_inv] at hlog_inv
    have hmul : -(((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ)) ≤
        ((K x).weights i : ℝ) * (((K x).weights i : ℝ)⁻¹ - 1) := by
      have := mul_le_mul_of_nonneg_left hlog_inv hw0
      linarith
    have hcancel : ((K x).weights i : ℝ) * (((K x).weights i : ℝ)⁻¹ - 1) =
        1 - ((K x).weights i : ℝ) := by
      field_simp
    linarith

private lemma integral_klFun_channelRN_eq_entropy_diff (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    (∫ z, InformationTheory.klFun (channelRN μ K hK z)
      ∂((categoricalChannelMeasure μ K).fst.prod (categoricalChannelMeasure μ K).snd)) =
      simplexCategoricalEntropy (meanSimplex μ K hK) -
        ∫ x, simplexCategoricalEntropy (K x) ∂μ := by
  let ρ := categoricalChannelMeasure μ K
  let prodMarg := ρ.fst.prod ρ.snd
  let q := meanSimplex μ K hK
  have hprod : prodMarg = μ.prod (TauCeti.Probability.categoricalMeasure q) := by
    dsimp [prodMarg, ρ, q]
    rw [fst_categoricalChannelMeasure μ hK, snd_categoricalChannelMeasure μ hK]
  have hint_prod : Integrable (fun z ↦ InformationTheory.klFun (channelRN μ K hK z))
      (μ.prod (TauCeti.Probability.categoricalMeasure q)) :=
    hprod ▸ integrable_klFun_channelRN μ hK
  have hterm_int : ∀ i : ι,
      Integrable (fun x : X ↦
        (q.weights i : ℝ) • InformationTheory.klFun (channelRN μ K hK (x, i))) μ := by
    intro i
    by_cases hqi : (q.weights i : ℝ) = 0
    · simp [hqi]
    · have hintegrand :
          (fun x : X ↦ (q.weights i : ℝ) • InformationTheory.klFun (channelRN μ K hK (x, i))) =
          fun x : X ↦
            (((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ) -
              ((K x).weights i : ℝ) * Real.log (q.weights i : ℝ)) +
            ((q.weights i : ℝ) - ((K x).weights i : ℝ)) := by
        ext x
        unfold channelRN InformationTheory.klFun
        simp only [smul_eq_mul]
        split_ifs with hqi'
        · exact absurd hqi' hqi
        · by_cases hkx : ((K x).weights i : ℝ) = 0
          · simp [hkx]
          · rw [Real.log_div hkx hqi']
            field_simp
            ring
      rw [hintegrand]
      exact ((integrable_weight_mul_log_weight μ hK i).sub
        ((integrable_simplex_weight μ hK i).mul_const _)).add
        ((integrable_const _).sub (integrable_simplex_weight μ hK i))
  change ∫ z, InformationTheory.klFun (channelRN μ K hK z) ∂prodMarg = _
  rw [hprod, integral_prod _ hint_prod]
  simp_rw [TauCeti.Probability.integral_categoricalMeasure]
  rw [integral_finset_sum_prob Finset.univ _ μ fun i _ ↦ hterm_int i]
  have hterm : ∀ i : ι,
      (∫ x, (q.weights i : ℝ) • InformationTheory.klFun (channelRN μ K hK (x, i)) ∂μ) =
      (-(q.weights i : ℝ) * Real.log (q.weights i : ℝ)) -
        ∫ x, -(((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ)) ∂μ := by
    intro i
    by_cases hqi : (q.weights i : ℝ) = 0
    · have hzero : ∀ᵐ x ∂μ, ((K x).weights i : ℝ) = 0 := by
        have hint0 : ∫ x, ((K x).weights i : ℝ) ∂μ = 0 := hqi
        exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ NNReal.coe_nonneg _)
          (integrable_simplex_weight μ hK i)).mp hint0
      have hae_rhs : (fun x : X ↦ -(((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ))) =ᵐ[μ]
          fun _ ↦ (0 : ℝ) := hzero.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hae_rhs]
      simp [hqi]
    · have hintegrand :
          (fun x : X ↦ (q.weights i : ℝ) • InformationTheory.klFun (channelRN μ K hK (x, i))) =
          fun x : X ↦
            (((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ) -
              ((K x).weights i : ℝ) * Real.log (q.weights i : ℝ)) +
            ((q.weights i : ℝ) - ((K x).weights i : ℝ)) := by
        ext x
        unfold channelRN InformationTheory.klFun
        simp only [smul_eq_mul]
        split_ifs with hqi'
        · exact absurd hqi' hqi
        · by_cases hkx : ((K x).weights i : ℝ) = 0
          · simp [hkx]
          · rw [Real.log_div hkx hqi']
            field_simp
            ring
      have hi1 :
          Integrable (fun x : X ↦ ((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ)) μ :=
        integrable_weight_mul_log_weight μ hK i
      have hi2 : Integrable (fun x : X ↦ ((K x).weights i : ℝ) * Real.log (q.weights i : ℝ)) μ :=
        (integrable_simplex_weight μ hK i).mul_const _
      have hi3 : Integrable (fun x : X ↦ (q.weights i : ℝ) - ((K x).weights i : ℝ)) μ :=
        (integrable_const _).sub (integrable_simplex_weight μ hK i)
      rw [hintegrand,
        integral_add (f := fun x ↦ ((K x).weights i : ℝ) * Real.log ((K x).weights i : ℝ) -
          ((K x).weights i : ℝ) * Real.log (q.weights i : ℝ))
          (g := fun x ↦ (q.weights i : ℝ) - ((K x).weights i : ℝ)) (hi1.sub hi2) hi3,
        integral_sub hi1 hi2,
        integral_sub (integrable_const _) (integrable_simplex_weight μ hK i),
        integral_mul_const, integral_const, probReal_univ, one_smul, integral_neg]
      have hmean : (∫ x, ((K x).weights i : ℝ) ∂μ) = (q.weights i : ℝ) :=
        (meanSimplex_weights_apply μ K hK i).symm
      rw [hmean]
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, simplexCategoricalEntropy_def]
  simp_rw [simplexCategoricalEntropy_def, integral_neg]
  rw [integral_finset_sum_prob Finset.univ _ μ fun i _ ↦ integrable_weight_mul_log_weight μ hK i]
  dsimp only [q]
  simp only [Finset.sum_neg_distrib, sub_neg_eq_add, neg_mul]

/-- Nonnegativity of `H(Y) - 𝔼_X[H(Y | X)]` for any categorical channel. -/
theorem expectation_simplexCategoricalEntropy_le_meanSimplex (μ : Measure X)
    [IsProbabilityMeasure μ] {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    (∫ x, simplexCategoricalEntropy (K x) ∂μ) ≤
      simplexCategoricalEntropy (meanSimplex μ K hK) := by
  have hnonneg :
      0 ≤ ∫ z, InformationTheory.klFun (channelRN μ K hK z)
        ∂((categoricalChannelMeasure μ K).fst.prod (categoricalChannelMeasure μ K).snd) :=
    integral_nonneg fun z ↦ InformationTheory.klFun_nonneg (channelRN_nonneg μ K hK z)
  rw [integral_klFun_channelRN_eq_entropy_diff] at hnonneg
  linarith

/-- **Mutual information of a categorical channel**:
`I(X; Y) = H(Y) - 𝔼_X[H(Y | X)]` in `ℝ≥0∞`. -/
theorem mutualInfo_categoricalChannelMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → StdSimplex ℝ≥0 ι} (hK : Measurable K) :
    InformationTheory.mutualInfo (categoricalChannelMeasure μ K) =
      ENNReal.ofReal
        (simplexCategoricalEntropy (meanSimplex μ K hK) -
          ∫ x, simplexCategoricalEntropy (K x) ∂μ) := by
  have : IsProbabilityMeasure (categoricalChannelMeasure μ K) :=
    isProbabilityMeasure_categoricalChannelMeasure μ hK
  let ρ := categoricalChannelMeasure μ K
  let prodMarg := ρ.fst.prod ρ.snd
  have hwd : ρ = prodMarg.withDensity (fun z ↦ ENNReal.ofReal (channelRN μ K hK z)) :=
    channel_eq_withDensity_prod_marginals μ hK
  have hac : ρ ≪ prodMarg := hwd ▸ withDensity_absolutelyContinuous prodMarg _
  have hrn : (fun z ↦ (ρ.rnDeriv prodMarg z).toReal) =ᵐ[prodMarg] channelRN μ K hK := by
    have h1 := Measure.rnDeriv_withDensity prodMarg
      (f := fun z ↦ ENNReal.ofReal (channelRN μ K hK z))
      (ENNReal.measurable_ofReal.comp (measurable_channelRN μ K hK))
    filter_upwards [h1] with z hz
    have hz' : (ρ.rnDeriv prodMarg) z = ENNReal.ofReal (channelRN μ K hK z) := by
      simpa [ρ, hwd] using hz
    rw [hz', ENNReal.toReal_ofReal (channelRN_nonneg μ K hK z)]
  have hkl_int_rn : Integrable (fun z ↦ InformationTheory.klFun (ρ.rnDeriv prodMarg z).toReal)
      prodMarg :=
    (integrable_klFun_channelRN μ hK).congr (hrn.mono fun z hz ↦ by simp [hz])
  have hllr_int : Integrable (MeasureTheory.llr ρ prodMarg) ρ :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hac).mp hkl_int_rn
  rw [InformationTheory.mutualInfo_def, InformationTheory.klDiv_eq_integral_klFun,
    ite_eq_left ⟨hac, hllr_int⟩]
  congr 1
  rw [integral_congr_ae (hrn.mono fun z hz ↦ congrArg InformationTheory.klFun hz),
    integral_klFun_channelRN_eq_entropy_diff μ hK]

end CategoricalChannel

section BayesianNetworkFormulation

variable {Ω' Ω ι : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

omit [Fintype ι] [MeasurableSingletonClass ι] in
/-- **Bayesian neural network channel**:
On an underlying probability space `(Ω', P)` carrying a parameter random variable `W : Ω' → Ω`,
an encoder `Φ : Ω → StdSimplex ℝ≥0 ι` producing predictive class probabilities
`Φ(x, ω) = (P_1(x, ω), ..., P_C(x, ω))`, and a decoder output `Y : Ω' → ι`, the joint law of
`(W, Y)` is generated by drawing `Y ~ Categorical(Φ(W))`. -/
def IsBayesianChannel (W : Ω' → Ω) (Φ : Ω → StdSimplex ℝ≥0 ι) (Y : Ω' → ι) (P : Measure Ω') :
    Prop :=
  P.map (fun ω' ↦ (W ω', Y ω')) = categoricalChannelMeasure (P.map W) Φ

omit [MeasurableSingletonClass ι] in
/-- Definitional unfolding of `IsBayesianChannel`. -/
theorem isBayesianChannel_def (W : Ω' → Ω) (Φ : Ω → StdSimplex ℝ≥0 ι) (Y : Ω' → ι)
    (P : Measure Ω') :
    IsBayesianChannel W Φ Y P ↔
      P.map (fun ω' ↦ (W ω', Y ω')) = categoricalChannelMeasure (P.map W) Φ := by
  unfold IsBayesianChannel; rfl

omit [MeasurableSpace Ω'] in
/-- Marginal output Shannon entropy `H(Y(x, ω))` of the Bayesian neural network under parameter
law `μ : Measure Ω`. -/
def outputShannonEntropy (Φ : Ω → StdSimplex ℝ≥0 ι) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hΦ : Measurable Φ) : ℝ :=
  simplexCategoricalEntropy (meanSimplex μ Φ hΦ)

omit [MeasurableSpace Ω'] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Definitional unfolding of `outputShannonEntropy`. -/
theorem outputShannonEntropy_def (Φ : Ω → StdSimplex ℝ≥0 ι) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hΦ : Measurable Φ) :
    outputShannonEntropy Φ μ hΦ =
      -∑ i : ι, (∫ ω, ((Φ ω).weights i : ℝ) ∂μ) *
        Real.log (∫ ω, ((Φ ω).weights i : ℝ) ∂μ) := by
  unfold outputShannonEntropy simplexCategoricalEntropy
  rfl

omit [MeasurableSpace Ω'] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Aleatoric uncertainty `𝔼_ω[H(Y(x, ω) | ω)]`: expected Shannon entropy of the conditional
categorical distribution given `ω ~ μ`. -/
def aleatoricUncertainty (Φ : Ω → StdSimplex ℝ≥0 ι) (μ : Measure Ω) : ℝ :=
  ∫ ω, simplexCategoricalEntropy (Φ ω) ∂μ

omit [MeasurableSpace Ω'] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Definitional unfolding of `aleatoricUncertainty`. -/
theorem aleatoricUncertainty_def (Φ : Ω → StdSimplex ℝ≥0 ι) (μ : Measure Ω) :
    aleatoricUncertainty Φ μ = ∫ ω, simplexCategoricalEntropy (Φ ω) ∂μ := by
  unfold aleatoricUncertainty; rfl

omit [MeasurableSpace Ω'] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Aleatoric uncertainty depends only on the encoded distribution `μ.map Φ`:
`𝔼_ω[H(Y(x, ω) | ω)] = 𝔼_Φ[H(Y(x, ω) | Φ(x, ω))]` (Equation (2)–(3)). -/
theorem aleatoricUncertainty_eq_expectation_encoder (Φ : Ω → StdSimplex ℝ≥0 ι) (μ : Measure Ω)
    (hΦ : Measurable Φ) :
    aleatoricUncertainty Φ μ = ∫ p, simplexCategoricalEntropy p ∂(μ.map Φ) := by
  have hm : Measurable (simplexCategoricalEntropy (ι := ι)) := by
    unfold simplexCategoricalEntropy
    have hcoord : ∀ i : ι, Measurable fun p : StdSimplex ℝ≥0 ι ↦ (p.weights i : ℝ) :=
      measurable_simplex_weight_real
    fun_prop
  rw [aleatoricUncertainty_def, integral_map hΦ.aemeasurable hm.aestronglyMeasurable]

omit [Fintype ι] [MeasurableSingletonClass ι] in
/-- Epistemic uncertainty (`BALD[x]`): mutual information `I(W; Y)` between model parameters `W`
and predictive output `Y` (Equation (1), ). -/
def baldEpistemicUncertainty (W : Ω' → Ω) (Y : Ω' → ι) (P : Measure Ω') : ℝ :=
  (InformationTheory.mutualInfoRV W Y P).toReal

omit [Fintype ι] [MeasurableSingletonClass ι] in
/-- Definitional unfolding of `baldEpistemicUncertainty`. -/
theorem baldEpistemicUncertainty_def (W : Ω' → Ω) (Y : Ω' → ι) (P : Measure Ω') :
    baldEpistemicUncertainty W Y P = (InformationTheory.mutualInfoRV W Y P).toReal := by
  unfold baldEpistemicUncertainty; rfl

omit [MeasurableSingletonClass ι] in
/-- Under `IsBayesianChannel W Φ Y P`, the joint law of `(Φ(W), Y)` equals
`categoricalChannelMeasure ((P.map W).map Φ) id`. -/
theorem joint_encoder_output_eq_categoricalChannelMeasure {W : Ω' → Ω}
    {Φ : Ω → StdSimplex ℝ≥0 ι} {Y : Ω' → ι} {P : Measure Ω'}
    (hchan : IsBayesianChannel W Φ Y P) (hW : Measurable W) (hΦ : Measurable Φ)
    (hY : Measurable Y) :
    P.map (fun ω' ↦ (Φ (W ω'), Y ω')) = categoricalChannelMeasure ((P.map W).map Φ) id := by
  have h1 : (P.map (fun ω' ↦ (W ω', Y ω'))).map (Prod.map Φ id) =
      P.map (fun ω' ↦ (Φ (W ω'), Y ω')) :=
    Measure.map_map (hΦ.prodMap measurable_id) (hW.prodMk hY)
  rw [← h1, hchan]
  change (categoricalChannelMeasure (P.map W) (id ∘ Φ)).map (Prod.map Φ id) = _
  exact map_prodMap_id_categoricalChannelMeasure (P.map W) hΦ measurable_id

/-- Marginal Shannon entropy `InformationTheory.shannonEntropyRVReal Y P` equals
`outputShannonEntropy Φ (P.map W) hΦ` (Equation (12), ). -/
theorem shannonEntropyRVReal_output_eq {W : Ω' → Ω} {Φ : Ω → StdSimplex ℝ≥0 ι} {Y : Ω' → ι}
    {P : Measure Ω'} [IsProbabilityMeasure P] (hchan : IsBayesianChannel W Φ Y P)
    (hW : Measurable W) (hΦ : Measurable Φ) (hY : Measurable Y) :
    InformationTheory.shannonEntropyRVReal Y P = outputShannonEntropy Φ (P.map W) hΦ := by
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsnd : P.map Y = (P.map (fun ω' ↦ (W ω', Y ω'))).snd := by
    rw [Measure.snd_map_prodMk₀ hW.aemeasurable hY.aemeasurable]
  rw [InformationTheory.shannonEntropyRVReal_def, hsnd, hchan,
    snd_categoricalChannelMeasure (P.map W) hΦ, shannonEntropyReal_categoricalMeasure,
    outputShannonEntropy]

/-- **Markov-chain mutual information equivalence (Equations (1)–(4))**:
`I(W; Y) = I(Φ(W); Y)` in `ℝ≥0∞`. -/
theorem mutualInfoRV_param_eq_encoder {W : Ω' → Ω} {Φ : Ω → StdSimplex ℝ≥0 ι} {Y : Ω' → ι}
    {P : Measure Ω'} [IsProbabilityMeasure P] (hchan : IsBayesianChannel W Φ Y P)
    (hW : Measurable W) (hΦ : Measurable Φ) (hY : Measurable Y) :
    InformationTheory.mutualInfoRV W Y P = InformationTheory.mutualInfoRV (Φ ∘ W) Y P := by
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def, hchan,
    show (fun ω' ↦ ((Φ ∘ W) ω', Y ω')) = fun ω' ↦ (Φ (W ω'), Y ω') from rfl,
    joint_encoder_output_eq_categoricalChannelMeasure hchan hW hΦ hY,
    mutualInfo_categoricalChannelMeasure (P.map W) hΦ,
    mutualInfo_categoricalChannelMeasure ((P.map W).map Φ) measurable_id]
  congr 1
  have hmean : meanSimplex ((P.map W).map Φ) id measurable_id = meanSimplex (P.map W) Φ hΦ := by
    ext i
    simp only [meanSimplex_weights_apply, id_eq]
    have hcoord : Measurable fun p : StdSimplex ℝ≥0 ι ↦ (p.weights i : ℝ) :=
      measurable_simplex_weight_real i
    rw [integral_map hΦ.aemeasurable hcoord.aestronglyMeasurable]
  rw [hmean, ← aleatoricUncertainty_def,
    aleatoricUncertainty_eq_expectation_encoder Φ (P.map W) hΦ]
  rfl

/-- **Epistemic–aleatoric mutual information decomposition (Equations (2)–(3) & (9))**:
`BALD[x] = I(W; Y) = H(Y) - 𝔼_ω[H(Y | ω)]`. -/
theorem bald_eq_outputEntropy_sub_aleatoric {W : Ω' → Ω} {Φ : Ω → StdSimplex ℝ≥0 ι} {Y : Ω' → ι}
    {P : Measure Ω'} [IsProbabilityMeasure P] (hchan : IsBayesianChannel W Φ Y P)
    (hW : Measurable W) (hΦ : Measurable Φ) (hY : Measurable Y) :
    baldEpistemicUncertainty W Y P =
      outputShannonEntropy Φ (P.map W) hΦ - aleatoricUncertainty Φ (P.map W) := by
  have _ := hY
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hnonneg : 0 ≤ outputShannonEntropy Φ (P.map W) hΦ - aleatoricUncertainty Φ (P.map W) :=
    sub_nonneg.mpr (expectation_simplexCategoricalEntropy_le_meanSimplex (P.map W) hΦ)
  dsimp only [outputShannonEntropy, aleatoricUncertainty] at hnonneg
  rw [baldEpistemicUncertainty_def, InformationTheory.mutualInfoRV_def, hchan,
    mutualInfo_categoricalChannelMeasure (P.map W) hΦ, ENNReal.toReal_ofReal hnonneg]
  rfl

end BayesianNetworkFormulation

end Papers.arxiv_2201_09815

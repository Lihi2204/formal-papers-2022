module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Chernoff Bounds for Independent Sums, Product PMFs, and Permutation Slices

This module formalizes the multiplicative Chernoff inequalities used in the lower bound for
coprime permutations (Sah–Sawhney, *Enumerating coprime permutations*, arXiv:2203.06268):

- **Exact paper form of the Chernoff bound**: Upper-tail bounds with exponent
  `-\delta^2 \mathbb{E}[X] / (2 + \delta)` for sums of mutually independent `[0, 1]`-valued random
  variables and for hypergeometric distributions (together with `HasLaw` and threshold
  `-(ϑ - μ)^2 / (ϑ + μ)` forms), plus the quadratic lower-tail bound
  `\exp(-\delta^2 \mathbb{E}[X] / 2)` for independent `[0, 1]` sums.
- **Finite-product independent-choice Chernoff bounds**: Label-count concentration for i.i.d.
  draws `f : ι → L` from a `PMF L` under `Measure.pi (fun _ ↦ q.toMeasure)`, together with exact
  finite product-sum weight identities and simultaneous union-bound witness extraction supporting
  the randomized assignment construction.
- **Uniform permutation subset-slice hypergeometric counting bounds**: Exact fiber cardinality for
  the preimage of a fixed subset `t ⊆ s` under a random permutation `σ : Equiv.Perm s`, exact
  identification of slice-intersection counts `permSliceInterCard s t M σ` with
  `TauCeti.Probability.hypergeometricMeasure s.card M.card t.card`, and resulting exponential tail
  counts in both threshold and `(1 + δ) * μ` forms.

## Main declarations

- `Papers.arxiv_2203_06268.chernoff_sum_ge_le`, `Papers.arxiv_2203_06268.chernoff_sum_le_le`:
upper- and lower-tail
  multiplicative Chernoff bounds for mutually independent `[0, 1]` random variables.
- `Papers.arxiv_2203_06268.chernoff_hypergeometric_ge_le`,
  `Papers.arxiv_2203_06268.chernoff_hasLaw_hypergeometric_ge_le`,
  `Papers.arxiv_2203_06268.chernoff_hypergeometric_ge_threshold_le`,
  `Papers.arxiv_2203_06268.chernoff_hasLaw_hypergeometric_ge_threshold_le`: upper-tail
  hypergeometric Chernoff
  bounds.
- `Papers.arxiv_2203_06268.countLabel`, `Papers.arxiv_2203_06268.chernoff_pi_pmf_count_ge_le`,
  `Papers.arxiv_2203_06268.chernoff_pi_pmf_count_le_le`,
  `Papers.arxiv_2203_06268.pi_pmf_ae_mem_support`,
  `Papers.arxiv_2203_06268.exists_mem_support_forall_not_mem_of_pi_pmf`,
  `Papers.arxiv_2203_06268.pi_pmf_real_finset`,
  `Papers.arxiv_2203_06268.sum_prod_pmf_eq_one`,
  `Papers.arxiv_2203_06268.sum_prod_pmf_countLabel_ge_le`,
  `Papers.arxiv_2203_06268.sum_prod_pmf_countLabel_le_le`,
  `Papers.arxiv_2203_06268.exists_assignment_of_chernoff_sum_lt_one`: finite-product PMF
  concentration and
  deterministic witness extraction.
- `Papers.arxiv_2203_06268.permSliceInterCard`, `Papers.arxiv_2203_06268.card_perm_preimage_eq`,
  `Papers.arxiv_2203_06268.card_filter_permSliceInterCard_eq_mul_hypergeometric`,
  `Papers.arxiv_2203_06268.card_permSliceInterCard_ge_le`,
  `Papers.arxiv_2203_06268.card_permSliceInterCard_ge_one_add_le`: uniform permutation slice
  hypergeometric
  counting bounds.

## Source correspondence

- `main.tex` (arXiv:2203.06268), Lemma :
  `Papers.arxiv_2203_06268.chernoff_sum_ge_le`,
  `Papers.arxiv_2203_06268.chernoff_hypergeometric_ge_le`,
  `Papers.arxiv_2203_06268.chernoff_hasLaw_hypergeometric_ge_le`,
  `Papers.arxiv_2203_06268.chernoff_hypergeometric_ge_threshold_le`.
- `main.tex` (arXiv:2203.06268), Lemma
  (concentration helper): `Papers.arxiv_2203_06268.chernoff_sum_le_le`,
  `Papers.arxiv_2203_06268.chernoff_pi_pmf_count_ge_le`,
  `Papers.arxiv_2203_06268.chernoff_pi_pmf_count_le_le`,
  `Papers.arxiv_2203_06268.exists_assignment_of_chernoff_sum_lt_one`.
- `main.tex` (arXiv:2203.06268), Section
  (permutation slice concentration helper): `Papers.arxiv_2203_06268.card_perm_preimage_eq`,
  `Papers.arxiv_2203_06268.card_permSliceInterCard_ge_le`,
  `Papers.arxiv_2203_06268.card_permSliceInterCard_ge_one_add_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Pointwise

public section

/-! ### Exact paper form of the Chernoff bound -/

section ChernoffCore

/-- **Upper-tail multiplicative Chernoff bound for independent `[0, 1]` sums**: for mutually
independent a.e. measurable random variables `(X i)_{i ∈ s}` taking values in `[0, 1]` a.e., and
any `δ ≥ 0`,
`μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
  exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / (2 + δ))`. -/
theorem chernoff_sum_ge_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / (2 + δ)) := by
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ).trans ?_
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hdiv : m * δ ^ 2 / (2 + δ) ≤ m * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(m * δ ^ 2 / (2 + δ)) = -δ ^ 2 * m / (2 + δ) := by ring
  linarith

/-- **Lower-tail multiplicative Chernoff bound for independent `[0, 1]` sums**: for mutually
independent a.e. measurable random variables `(X i)_{i ∈ s}` taking values in `[0, 1]` a.e., and
any `δ ≥ 0` (in particular `0 ≤ δ ≤ 1`),
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
  exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 2)`. -/
theorem chernoff_sum_le_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 2) := by
  refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ).trans_eq ?_
  congr 1
  ring

/-- **Upper-tail hypergeometric Chernoff bound**: for `K ≤ N`, `n ≤ N`, and `δ ≥ 0`, with mean
`μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (1 + δ) * μ ≤ (k : ℝ)} ≤
  exp (-δ ^ 2 * μ / (2 + δ))`. -/
theorem chernoff_hypergeometric_ge_le {N K n : ℕ} {δ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real
        {k : ℕ | (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ)} ≤
      Real.exp (-δ ^ 2 * ((K : ℝ) * n / N) / (2 + δ)) := by
  refine (TauCeti.Probability.hypergeometricMeasure_real_ge_one_add_mul_le_exp hK hn hδ).trans_eq ?_
  congr 1
  ring

/-- **Upper-tail hypergeometric Chernoff bound for random variables via `HasLaw`**: if `X` has law
`hypergeometricMeasure N K n` under `P` with `K ≤ N` and `n ≤ N`, then for any `δ ≥ 0`,
`P.real {ω | (1 + δ) * ((K : ℝ) * n / N) ≤ (X ω : ℝ)} ≤
  exp (-δ ^ 2 * ((K : ℝ) * n / N) / (2 + δ))`. -/
theorem chernoff_hasLaw_hypergeometric_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {N K n : ℕ} {δ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.hypergeometricMeasure N K n) P)
    (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((K : ℝ) * n / N) ≤ (X ω : ℝ)} ≤
      Real.exp (-δ ^ 2 * ((K : ℝ) * n / N) / (2 + δ)) := by
  refine (hX.measureReal_ge_one_add_mul_le_exp_of_hypergeometricMeasure hK hn hδ).trans_eq ?_
  congr 1
  ring

/-- **Threshold form of the hypergeometric Chernoff upper-tail bound**: for `K ≤ N`, `n ≤ N`, and
`(K : ℝ) * n / N ≤ ϑ`,
`(hypergeometricMeasure N K n).real {k | ϑ ≤ (k : ℝ)} ≤
  exp (-(ϑ - (K : ℝ) * n / N) ^ 2 / (ϑ + (K : ℝ) * n / N))`. -/
theorem chernoff_hypergeometric_ge_threshold_le {N K n : ℕ} {ϑ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hϑ : (K : ℝ) * n / N ≤ ϑ) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
      Real.exp (-(ϑ - (K : ℝ) * n / N) ^ 2 / (ϑ + (K : ℝ) * n / N)) :=
  TauCeti.Probability.hypergeometricMeasure_real_ge_le_exp hK hn hϑ

/-- **Threshold form of the hypergeometric Chernoff upper-tail bound via `HasLaw`**: if `X` has
law `hypergeometricMeasure N K n` under `P` with `K ≤ N`, `n ≤ N`, and `(K : ℝ) * n / N ≤ ϑ`,
then `P.real {ω | ϑ ≤ (X ω : ℝ)} ≤ exp (-(ϑ - (K : ℝ) * n / N) ^ 2 / (ϑ + (K : ℝ) * n / N))`. -/
theorem chernoff_hasLaw_hypergeometric_ge_threshold_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {N K n : ℕ} {ϑ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.hypergeometricMeasure N K n) P)
    (hK : K ≤ N) (hn : n ≤ N) (hϑ : (K : ℝ) * n / N ≤ ϑ) :
    P.real {ω | ϑ ≤ (X ω : ℝ)} ≤
      Real.exp (-(ϑ - (K : ℝ) * n / N) ^ 2 / (ϑ + (K : ℝ) * n / N)) :=
  hX.measureReal_ge_le_exp_of_hypergeometricMeasure hK hn hϑ

end ChernoffCore

/-! ### Finite-product independent-choice Chernoff bounds -/

section ProductPMF

/-- The number of coordinates `i : ι` assigned label `T : L` by `f : ι → L`. -/
def countLabel {ι L : Type*} [Fintype ι] [DecidableEq L] (T : L) (f : ι → L) : ℕ :=
  (Finset.univ.filter (fun i : ι ↦ f i = T)).card

/-- Unfolding equation for `countLabel`. -/
theorem countLabel_def {ι L : Type*} [Fintype ι] [DecidableEq L] (T : L) (f : ι → L) :
    countLabel T f = (Finset.univ.filter (fun i : ι ↦ f i = T)).card := by
  rfl

/-- Real-cast expansion of `countLabel` as a sum of `{0, 1}` coordinate indicators. -/
theorem countLabel_natCast_eq_sum {ι L : Type*} [Fintype ι] [DecidableEq L] (T : L) (f : ι → L) :
    (countLabel T f : ℝ) = ∑ i : ι, if f i = T then (1 : ℝ) else 0 := by
  rw [countLabel_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Every label count is at most `Fintype.card ι`. -/
theorem countLabel_le_card {ι L : Type*} [Fintype ι] [DecidableEq L] (T : L) (f : ι → L) :
    countLabel T f ≤ Fintype.card ι := by
  rw [countLabel_def]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- If no coordinate takes value `T`, then `countLabel T f = 0`. -/
theorem countLabel_eq_zero_of_forall_ne {ι L : Type*} [Fintype ι] [DecidableEq L]
    {T : L} {f : ι → L} (h : ∀ i : ι, f i ≠ T) : countLabel T f = 0 := by
  rw [countLabel_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ ↦ h i

/-- Summing `countLabel T f` over any finite set of labels `s : Finset L` is at most
`Fintype.card ι`. -/
theorem sum_countLabel_le {ι L : Type*} [Fintype ι] [DecidableEq L] (s : Finset L) (f : ι → L) :
    ∑ T ∈ s, countLabel T f ≤ Fintype.card ι := by
  have hsum : ∑ T ∈ s, countLabel T f = (Finset.univ.filter (fun i : ι ↦ f i ∈ s)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (s := Finset.univ.filter fun i : ι ↦ f i ∈ s) (t := s)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [countLabel_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ hT, h⟩, fun h ↦ h.2⟩
  rw [hsum]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Summing `countLabel T f` over all labels `T : L` recovers `Fintype.card ι`. -/
@[simp]
theorem sum_countLabel_univ {ι L : Type*} [Fintype ι] [Fintype L] [DecidableEq L] (f : ι → L) :
    ∑ T : L, countLabel T f = Fintype.card ι := by
  simp only [countLabel_def]
  rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset L)) (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ]

private lemma iIndepFun_indicator_pi_pmf {ι L : Type*} [Fintype ι] [DecidableEq L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (q : PMF L) (T : L) :
    ProbabilityTheory.iIndepFun
      (fun (i : ι) (f : ι → L) ↦ if f i = T then (1 : ℝ) else 0)
      (Measure.pi fun _ : ι ↦ q.toMeasure) := by
  have hcoord : ProbabilityTheory.iIndepFun (fun (i : ι) (f : ι → L) ↦ f i)
      (Measure.pi fun _ : ι ↦ q.toMeasure) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hg : Measurable (fun x : L ↦ if x = T then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton T) measurable_const measurable_const
  simpa [Function.comp_def] using hcoord.comp (fun _ ↦ fun x : L ↦ if x = T then (1 : ℝ) else 0)
    (fun _ ↦ hg)

private lemma aemeasurable_indicator_pi_pmf {ι L : Type*} [Fintype ι] [DecidableEq L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (q : PMF L) (T : L) (i : ι) :
    AEMeasurable (fun f : ι → L ↦ if f i = T then (1 : ℝ) else 0)
      (Measure.pi fun _ : ι ↦ q.toMeasure) := by
  have hg : Measurable (fun x : L ↦ if x = T then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton T) measurable_const measurable_const
  exact (hg.comp (measurable_pi_apply i)).aemeasurable

private lemma ae_mem_Icc_indicator_pi_pmf {ι L : Type*} [Fintype ι] [DecidableEq L]
    [MeasurableSpace L] (q : PMF L) (T : L) (i : ι) :
    ∀ᵐ f ∂(Measure.pi fun _ : ι ↦ q.toMeasure),
      (if f i = T then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall fun f ↦ by split_ifs <;> norm_num

private lemma sum_integral_indicator_pi_pmf {ι L : Type*} [Fintype ι] [DecidableEq L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (q : PMF L) (T : L) :
    (∑ i : ι, ∫ f, (if f i = T then (1 : ℝ) else 0) ∂(Measure.pi fun _ : ι ↦ q.toMeasure)) =
      (Fintype.card ι : ℝ) * (q T).toReal := by
  have hcoord : ∀ i : ι,
      ∫ f, (if f i = T then (1 : ℝ) else 0) ∂(Measure.pi fun _ : ι ↦ q.toMeasure) =
        (q T).toReal := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : ι ↦ q.toMeasure) i
    have hg : Measurable (fun x : L ↦ if x = T then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_singleton T) measurable_const measurable_const
    have hind : (fun x : L ↦ if x = T then (1 : ℝ) else 0) =
        Set.indicator ({T} : Set L) (fun _ ↦ (1 : ℝ)) := by
      ext x
      simp [Set.indicator]
    have hint_map := integral_map (μ := Measure.pi fun _ : ι ↦ q.toMeasure)
      (φ := Function.eval i) (f := fun x : L ↦ if x = T then (1 : ℝ) else 0)
      (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable
    rw [hmp.map_eq] at hint_map
    calc
      ∫ f, (if f i = T then (1 : ℝ) else 0) ∂(Measure.pi fun _ : ι ↦ q.toMeasure)
          = ∫ x, (if x = T then (1 : ℝ) else 0) ∂q.toMeasure := hint_map.symm
      _ = ∫ x, Set.indicator ({T} : Set L) (fun _ ↦ (1 : ℝ)) x ∂q.toMeasure := by rw [hind]
      _ = q.toMeasure.real {T} := integral_indicator_one (measurableSet_singleton T)
      _ = (q T).toReal := by
            rw [measureReal_def, q.toMeasure_apply_singleton T (measurableSet_singleton T)]
  simp [hcoord]

/-- **Upper-tail Chernoff bound for label counts under a product PMF**: for i.i.d. draws from
`q : PMF L` indexed by `ι` and any `δ ≥ 0`,
`(Measure.pi fun _ : ι ↦ q.toMeasure).real {f | (1 + δ) * (|ι| * (q T).toReal) ≤ countLabel T f} ≤
  exp (-δ ^ 2 * (|ι| * (q T).toReal) / (2 + δ))`. -/
theorem chernoff_pi_pmf_count_ge_le {ι L : Type*} [Fintype ι] [DecidableEq L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (q : PMF L) (T : L) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : ι ↦ q.toMeasure).real
        {f : ι → L | (1 + δ) * ((Fintype.card ι : ℝ) * (q T).toReal) ≤ (countLabel T f : ℝ)} ≤
      Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (q T).toReal) / (2 + δ)) := by
  have h := chernoff_sum_ge_le (iIndepFun_indicator_pi_pmf (ι := ι) q T)
    (s := (Finset.univ : Finset ι))
    (fun i _ ↦ aemeasurable_indicator_pi_pmf q T i)
    (fun i _ ↦ ae_mem_Icc_indicator_pi_pmf q T i) hδ
  rw [sum_integral_indicator_pi_pmf q T] at h
  convert h using 3
  ext f
  simp [countLabel_natCast_eq_sum]

/-- **Lower-tail Chernoff bound for label counts under a product PMF**: for i.i.d. draws from
`q : PMF L` indexed by `ι` and any `δ ≥ 0` (in particular `0 ≤ δ ≤ 1`),
`(Measure.pi fun _ : ι ↦ q.toMeasure).real {f | countLabel T f ≤ (1 - δ) * (|ι| * (q T).toReal)} ≤
  exp (-δ ^ 2 * (|ι| * (q T).toReal) / 2)`. -/
theorem chernoff_pi_pmf_count_le_le {ι L : Type*} [Fintype ι] [DecidableEq L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (q : PMF L) (T : L) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : ι ↦ q.toMeasure).real
        {f : ι → L | (countLabel T f : ℝ) ≤ (1 - δ) * ((Fintype.card ι : ℝ) * (q T).toReal)} ≤
      Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (q T).toReal) / 2) := by
  have h := chernoff_sum_le_le (iIndepFun_indicator_pi_pmf (ι := ι) q T)
    (s := (Finset.univ : Finset ι))
    (fun i _ ↦ aemeasurable_indicator_pi_pmf q T i)
    (fun i _ ↦ ae_mem_Icc_indicator_pi_pmf q T i) hδ
  rw [sum_integral_indicator_pi_pmf q T] at h
  convert h using 3
  ext f
  simp [countLabel_natCast_eq_sum]

/-- Almost every draw `f : ι → L` from `Measure.pi (fun _ : ι ↦ q.toMeasure)` takes every
coordinate in `q.support`. -/
theorem pi_pmf_ae_mem_support {ι L : Type*} [Fintype ι]
    [MeasurableSpace L] [MeasurableSingletonClass L] (q : PMF L) :
    ∀ᵐ f ∂(Measure.pi fun _ : ι ↦ q.toMeasure), ∀ i : ι, f i ∈ q.support := by
  rw [ae_all_iff]
  intro i
  have hsupp_meas : MeasurableSet q.support := q.support_countable.measurableSet
  have hzero : q.toMeasure q.supportᶜ = 0 := by
    rw [measure_compl hsupp_meas (measure_ne_top _ _), measure_univ,
      (q.toMeasure_apply_eq_one_iff hsupp_meas).mpr subset_rfl, tsub_self]
  have hmp := measurePreserving_eval (fun _ : ι ↦ q.toMeasure) i
  rw [ae_iff]
  have hpre : {f : ι → L | ¬ f i ∈ q.support} = (fun f : ι → L ↦ f i) ⁻¹' q.supportᶜ := rfl
  rw [hpre, hmp.measure_preimage hsupp_meas.compl.nullMeasurableSet, hzero]

/-- **Union-bound witness extraction for product PMF measures**: if finitely many bad events
`bad k ⊆ ι → L` (`k ∈ s`) have total probability strictly less than `1` under
`Measure.pi (fun _ : ι ↦ q.toMeasure)`, then there exists a deterministic assignment `f : ι → L`
taking all values in `q.support` and avoiding every `bad k`. -/
theorem exists_mem_support_forall_not_mem_of_pi_pmf {ι L κ : Type*} [Fintype ι]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (q : PMF L) (s : Finset κ) (bad : κ → Set (ι → L))
    (hsum : ∑ k ∈ s, (Measure.pi fun _ : ι ↦ q.toMeasure).real (bad k) < 1) :
    ∃ f : ι → L, (∀ i : ι, f i ∈ q.support) ∧ ∀ k ∈ s, f ∉ bad k := by
  set μ : Measure (ι → L) := Measure.pi fun _ : ι ↦ q.toMeasure
  by_contra hnone
  push Not at hnone
  have hcov : (Set.univ : Set (ι → L)) ⊆
      {f : ι → L | ¬ ∀ i : ι, f i ∈ q.support} ∪ ⋃ k ∈ s, bad k := by
    intro f _
    by_cases hf : ∀ i : ι, f i ∈ q.support
    · obtain ⟨k, hk, hfk⟩ := hnone f hf
      exact Or.inr (Set.mem_biUnion hk hfk)
    · exact Or.inl hf
  have hsupp_zero : μ.real {f : ι → L | ¬ ∀ i : ι, f i ∈ q.support} = 0 := by
    rw [measureReal_def, ae_iff.mp (pi_pmf_ae_mem_support q), ENNReal.toReal_zero]
  have hle : (1 : ℝ) ≤ ∑ k ∈ s, μ.real (bad k) := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real ({f : ι → L | ¬ ∀ i : ι, f i ∈ q.support} ∪ ⋃ k ∈ s, bad k) :=
            measureReal_mono hcov
      _ ≤ μ.real {f : ι → L | ¬ ∀ i : ι, f i ∈ q.support} + μ.real (⋃ k ∈ s, bad k) :=
            measureReal_union_le _ _
      _ = μ.real (⋃ k ∈ s, bad k) := by rw [hsupp_zero, zero_add]
      _ ≤ ∑ k ∈ s, μ.real (bad k) := measureReal_biUnion_finset_le s bad
  linarith

/-- **Exact finite-set mass formula for product PMF measures**: for any finite set
`A : Finset (ι → L)`, `(Measure.pi fun _ : ι ↦ q.toMeasure).real A =
  ∑ f ∈ A, ∏ i : ι, (q (f i)).toReal`. -/
theorem pi_pmf_real_finset {ι L : Type*} [Fintype ι]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (q : PMF L) (A : Finset (ι → L)) :
    (Measure.pi fun _ : ι ↦ q.toMeasure).real (A : Set (ι → L)) =
      ∑ f ∈ A, ∏ i : ι, (q (f i)).toReal := by
  have hsing : ∀ f : ι → L, MeasurableSet ({f} : Set (ι → L)) := fun f ↦ by
    have heq : ({f} : Set (ι → L)) = Set.univ.pi fun i : ι ↦ ({f i} : Set L) := by
      ext g
      simp [funext_iff]
    rw [heq]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (f i)
  have hA : (A : Set (ι → L)) = ⋃ f ∈ A, ({f} : Set (ι → L)) := by
    ext f
    simp
  have hdisj : (A : Set (ι → L)).PairwiseDisjoint (fun f : ι → L ↦ ({f} : Set (ι → L))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hA, measureReal_biUnion_finset hdisj (fun f _ ↦ hsing f)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have heq : ({f} : Set (ι → L)) = Set.univ.pi fun i : ι ↦ ({f i} : Set L) := by
    ext g
    simp [funext_iff]
  rw [measureReal_def, heq, Measure.pi_pi]
  simp_rw [q.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  exact ENNReal.toReal_prod _ _

/-- **Normalization of finite-product PMF weights**:
`∑ f : ι → L, ∏ i : ι, (q (f i)).toReal = 1`. -/
theorem sum_prod_pmf_eq_one {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] (q : PMF L) :
    ∑ f : ι → L, ∏ i : ι, (q (f i)).toReal = 1 := by
  let _ : MeasurableSpace L := ⊤
  have h := pi_pmf_real_finset (ι := ι) q (Finset.univ : Finset (ι → L))
  rw [Finset.coe_univ, probReal_univ] at h
  exact h.symm

/-- **Exact finite-product PMF sum form of the upper-tail Chernoff bound** (requiring no
`MeasurableSpace` instance on `L`). -/
theorem sum_prod_pmf_countLabel_ge_le {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype L] [DecidableEq L] (q : PMF L) (T : L) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ f ∈ Finset.univ.filter (fun f : ι → L ↦
        (1 + δ) * ((Fintype.card ι : ℝ) * (q T).toReal) ≤ (countLabel T f : ℝ)),
        ∏ i : ι, (q (f i)).toReal ≤
      Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (q T).toReal) / (2 + δ)) := by
  let _ : MeasurableSpace L := ⊤
  set A : Finset (ι → L) := Finset.univ.filter fun f : ι → L ↦
    (1 + δ) * ((Fintype.card ι : ℝ) * (q T).toReal) ≤ (countLabel T f : ℝ)
  rw [← pi_pmf_real_finset q A]
  have hcoe : (A : Set (ι → L)) =
      {f : ι → L | (1 + δ) * ((Fintype.card ι : ℝ) * (q T).toReal) ≤ (countLabel T f : ℝ)} := by
    ext f
    simp [A]
  rw [hcoe]
  exact chernoff_pi_pmf_count_ge_le q T hδ

/-- **Exact finite-product PMF sum form of the lower-tail Chernoff bound** (requiring no
`MeasurableSpace` instance on `L`, valid for all `δ ≥ 0`). -/
theorem sum_prod_pmf_countLabel_le_le {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype L] [DecidableEq L] (q : PMF L) (T : L) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ f ∈ Finset.univ.filter (fun f : ι → L ↦
        (countLabel T f : ℝ) ≤ (1 - δ) * ((Fintype.card ι : ℝ) * (q T).toReal)),
        ∏ i : ι, (q (f i)).toReal ≤
      Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (q T).toReal) / 2) := by
  let _ : MeasurableSpace L := ⊤
  set A : Finset (ι → L) := Finset.univ.filter fun f : ι → L ↦
    (countLabel T f : ℝ) ≤ (1 - δ) * ((Fintype.card ι : ℝ) * (q T).toReal)
  rw [← pi_pmf_real_finset q A]
  have hcoe : (A : Set (ι → L)) =
      {f : ι → L | (countLabel T f : ℝ) ≤ (1 - δ) * ((Fintype.card ι : ℝ) * (q T).toReal)} := by
    ext f
    simp [A]
  rw [hcoe]
  exact chernoff_pi_pmf_count_le_le q T hδ

/-- **Simultaneous two-sided Chernoff witness for finite label assignments**: if the sum of upper-
and lower-tail Chernoff bounds over `T ∈ s` is strictly less than `1`, there exists a deterministic
map `f : ι → L` valued in `q.support` whose label counts `countLabel T f` satisfy
`(1 - δ) * (|ι| * (q T).toReal) < countLabel T f < (1 + δ) * (|ι| * (q T).toReal)` for all
`T ∈ s`. -/
theorem exists_assignment_of_chernoff_sum_lt_one {ι L : Type*} [Fintype ι] [DecidableEq L]
    (q : PMF L) (s : Finset L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsum : ∑ T ∈ s,
      (Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (q T).toReal) / (2 + δ)) +
        Real.exp (-δ ^ 2 * ((Fintype.card ι : ℝ) * (q T).toReal) / 2)) < 1) :
    ∃ f : ι → L, (∀ i : ι, f i ∈ q.support) ∧
      ∀ T ∈ s,
        (1 - δ) * ((Fintype.card ι : ℝ) * (q T).toReal) < (countLabel T f : ℝ) ∧
        (countLabel T f : ℝ) < (1 + δ) * ((Fintype.card ι : ℝ) * (q T).toReal) := by
  let _ : MeasurableSpace L := ⊤
  let bad : L → Set (ι → L) := fun T ↦
    {f : ι → L | (1 + δ) * ((Fintype.card ι : ℝ) * (q T).toReal) ≤ (countLabel T f : ℝ)} ∪
      {f : ι → L | (countLabel T f : ℝ) ≤ (1 - δ) * ((Fintype.card ι : ℝ) * (q T).toReal)}
  have hbad_sum : ∑ T ∈ s, (Measure.pi fun _ : ι ↦ q.toMeasure).real (bad T) < 1 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun T _ ↦ ?_) hsum
    exact (measureReal_union_le _ _).trans
      (add_le_add (chernoff_pi_pmf_count_ge_le q T hδ) (chernoff_pi_pmf_count_le_le q T hδ))
  obtain ⟨f, hsupp, hgood⟩ := exists_mem_support_forall_not_mem_of_pi_pmf q s bad hbad_sum
  refine ⟨f, hsupp, fun T hT ↦ ?_⟩
  have hnot := hgood T hT
  simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  exact ⟨hnot.2, hnot.1⟩

end ProductPMF

/-! ### Uniform permutation subset-slice hypergeometric counting bounds -/

section PermutationSlice

/-- For a permutation `σ : Equiv.Perm s`, the number of elements `x ∈ s` lying in the marked set
`M` whose image `σ x` lies in the target slice `t`. -/
def permSliceInterCard {α : Type*} [DecidableEq α] (s t M : Finset α)
    (σ : Equiv.Perm s) : ℕ :=
  (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t ∧ (x : α) ∈ M)).card

/-- Unfolding equation for `permSliceInterCard`. -/
theorem permSliceInterCard_def {α : Type*} [DecidableEq α] (s t M : Finset α)
    (σ : Equiv.Perm s) :
    permSliceInterCard s t M σ =
      (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t ∧ (x : α) ∈ M)).card := by
  rfl

/-- `permSliceInterCard s t M σ` is the cardinality of the intersection of `M` with the preimage
slice `{x ∈ s | σ x ∈ t}`. -/
theorem permSliceInterCard_eq_card_inter {α : Type*} [DecidableEq α] (s t M : Finset α)
    (σ : Equiv.Perm s) :
    permSliceInterCard s t M σ =
      (((Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t)).map
        (Function.Embedding.subtype _)) ∩ M).card := by
  rw [permSliceInterCard_def]
  have heq : ((Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t)).map
      (Function.Embedding.subtype _)) ∩ M =
      (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t ∧ (x : α) ∈ M)).map
        (Function.Embedding.subtype _) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ha⟩
      exact ⟨x, ⟨hx, ha⟩, rfl⟩
    · rintro ⟨x, ⟨hx, ha⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ha⟩
  rw [heq, Finset.card_map]

/-- An empty target slice gives zero slice-intersection count. -/
@[simp]
theorem permSliceInterCard_empty_target {α : Type*} [DecidableEq α] (s M : Finset α)
    (σ : Equiv.Perm s) : permSliceInterCard s ∅ M σ = 0 := by
  simp [permSliceInterCard_def]

/-- An empty marked set gives zero slice-intersection count. -/
@[simp]
theorem permSliceInterCard_empty_marked {α : Type*} [DecidableEq α] (s t : Finset α)
    (σ : Equiv.Perm s) : permSliceInterCard s t ∅ σ = 0 := by
  simp [permSliceInterCard_def]

/-- `permSliceInterCard s t M σ` is at most `t.card`. -/
theorem permSliceInterCard_le_target_card {α : Type*} [DecidableEq α] (s t M : Finset α)
    (σ : Equiv.Perm s) : permSliceInterCard s t M σ ≤ t.card := by
  rw [permSliceInterCard_def]
  refine Finset.card_le_card_of_injOn (fun x : s ↦ (σ x : α)) ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.1
  · intro x _ y _ hxy
    exact σ.injective (Subtype.ext hxy)

/-- `permSliceInterCard s t M σ` is at most `M.card`. -/
theorem permSliceInterCard_le_marked_card {α : Type*} [DecidableEq α] (s t M : Finset α)
    (σ : Equiv.Perm s) : permSliceInterCard s t M σ ≤ M.card := by
  rw [permSliceInterCard_eq_card_inter]
  exact Finset.card_le_card Finset.inter_subset_right

private lemma preimage_mem_powersetCard {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t ⊆ s) (σ : Equiv.Perm s) :
    (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t)).map (Function.Embedding.subtype _) ∈
      s.powersetCard t.card := by
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact x.2
  · rw [Finset.card_map]
    have hbij : (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t)).card = t.card := by
      refine Finset.card_nbij (fun x : s ↦ (σ x : α)) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ hxy
        exact σ.injective (Subtype.ext hxy)
      · intro a ha
        have ha' : a ∈ t := Finset.mem_coe.mp ha
        refine ⟨σ⁻¹ ⟨a, ht ha'⟩, Finset.mem_coe.mpr ?_, by simp⟩
        simp [Finset.mem_filter, ha']
    exact hbij

/-- **Exact fiber cardinality for permutation preimages of a fixed subset**: if `t ⊆ s` and
`u ∈ s.powersetCard t.card`, then exactly `t.card ! * (s.card - t.card) !` permutations
`σ : Equiv.Perm s` satisfy `{x ∈ s | σ x ∈ t} = u`. -/
theorem card_perm_preimage_eq {α : Type*} [DecidableEq α] {s t u : Finset α}
    (ht : t ⊆ s) (hu : u ∈ s.powersetCard t.card) :
    (Finset.univ.filter (fun σ : Equiv.Perm s ↦
      (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t)).map
        (Function.Embedding.subtype _) = u)).card =
      t.card.factorial * (s.card - t.card).factorial := by
  let preimg : Equiv.Perm s → Finset α := fun σ ↦
    (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t)).map (Function.Embedding.subtype _)
  let fiber : Finset α → Finset (Equiv.Perm s) := fun v ↦
    Finset.univ.filter fun σ : Equiv.Perm s ↦ preimg σ = v
  change (fiber u).card = t.card.factorial * (s.card - t.card).factorial
  have hmem : ∀ σ : Equiv.Perm s, preimg σ ∈ s.powersetCard t.card :=
    fun σ ↦ preimage_mem_powersetCard ht σ
  have hfiber_eq : ∀ v ∈ s.powersetCard t.card, (fiber v).card = (fiber t).card := fun v hv ↦ by
    have hv_sub : v ⊆ s := (Finset.mem_powersetCard.mp hv).1
    have hv_card : v.card = t.card := (Finset.mem_powersetCard.mp hv).2
    let t' : Finset s := Finset.univ.filter fun x : s ↦ (x : α) ∈ t
    let v' : Finset s := Finset.univ.filter fun x : s ↦ (x : α) ∈ v
    have ht'_card : t'.card = t.card := by
      have hmap : t'.map (Function.Embedding.subtype _) = t := by
        ext a
        simp only [t', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype]
        exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ⟨⟨a, ht ha⟩, ha, rfl⟩⟩
      rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
    have hv'_card : v'.card = t.card := by
      have hmap : v'.map (Function.Embedding.subtype _) = v := by
        ext a
        simp only [v', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype]
        exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ⟨⟨a, hv_sub ha⟩, ha, rfl⟩⟩
      rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hv_card]
    let _ : MulAction.IsPretransitive (Equiv.Perm s) (Set.powersetCard s t.card) :=
      Set.powersetCard.isPretransitive
    obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (Equiv.Perm s)
      (⟨t', ht'_card⟩ : Set.powersetCard s t.card)
      (⟨v', hv'_card⟩ : Set.powersetCard s t.card)
    have hτ_mem : ∀ x : s, (τ x : α) ∈ v ↔ (x : α) ∈ t := fun x ↦ by
      have hsmul : τ • t' = v' := by
        have hval := congrArg Subtype.val hτ
        simpa [Set.powersetCard.coe_smul] using hval
      have hiff : τ x ∈ v' ↔ x ∈ t' := by
        rw [← hsmul, ← Equiv.Perm.smul_def, Finset.smul_mem_smul_finset_iff]
      simpa [t', v'] using hiff
    have hpre_iff : ∀ (σ : Equiv.Perm s) (w : Finset α), w ⊆ s →
        (preimg σ = w ↔ ∀ x : s, (σ x : α) ∈ t ↔ (x : α) ∈ w) := fun σ w hw ↦ by
      constructor
      · intro hσ x
        have hmem_pre : (x : α) ∈ preimg σ ↔ (σ x : α) ∈ t := by
          simp only [preimg, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← Subtype.ext hyx], fun hx ↦ ⟨x, hx, rfl⟩⟩
        rw [← hσ]
        exact hmem_pre.symm
      · intro hiff
        ext a
        simp only [preimg, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hiff x).mp hx
        · intro ha
          exact ⟨⟨a, hw ha⟩, (hiff ⟨a, hw ha⟩).mpr ha, rfl⟩
    refine Finset.card_nbij (fun σ : Equiv.Perm s ↦ σ * τ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, (hpre_iff (σ * τ) t ht).mpr fun x ↦ ?_⟩
      rw [Equiv.Perm.mul_apply, (hpre_iff σ v hv_sub).mp hσ.2 (τ x), hτ_mem x]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ
      refine ⟨σ * τ⁻¹, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), by simp⟩
      refine (hpre_iff (σ * τ⁻¹) v hv_sub).mpr fun x ↦ ?_
      rw [Equiv.Perm.mul_apply, (hpre_iff σ t ht).mp hσ.2 (τ⁻¹ x), ← hτ_mem (τ⁻¹ x)]
      simp
  have htot : s.card.factorial = s.card.choose t.card * (fiber t).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := preimg) (s := (Finset.univ : Finset (Equiv.Perm s)))
      (t := s.powersetCard t.card) (fun σ _ ↦ hmem σ)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe] at hsum
    calc
      s.card.factorial = ∑ v ∈ s.powersetCard t.card, (fiber v).card := hsum
      _ = ∑ _v ∈ s.powersetCard t.card, (fiber t).card := Finset.sum_congr rfl hfiber_eq
      _ = s.card.choose t.card * (fiber t).card := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hfac : s.card.choose t.card * (t.card.factorial * (s.card - t.card).factorial) =
      s.card.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (Finset.card_le_card ht)
  have hchoose_pos : 0 < s.card.choose t.card := Nat.choose_pos (Finset.card_le_card ht)
  have hft : (fiber t).card = t.card.factorial * (s.card - t.card).factorial :=
    Nat.eq_of_mul_eq_mul_left hchoose_pos (htot.symm.trans hfac.symm)
  exact (hfiber_eq u hu).trans hft

/-- **Exact hypergeometric probability identity for permutation slice intersections**: for `M ⊆ s`,
`t ⊆ s`, and any decidable predicate `P : ℕ → Prop`, the count of permutations `σ : Equiv.Perm s`
satisfying `P (permSliceInterCard s t M σ)` equals `s.card !` times the
`hypergeometricMeasure s.card M.card t.card`-probability of `{k | P k}`. -/
theorem card_filter_permSliceInterCard_eq_mul_hypergeometric {α : Type*} [DecidableEq α]
    {s t M : Finset α} (hM : M ⊆ s) (ht : t ⊆ s) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun σ : Equiv.Perm s ↦
        P (permSliceInterCard s t M σ))).card : ℝ) =
      (s.card.factorial : ℝ) *
        (TauCeti.Probability.hypergeometricMeasure s.card M.card t.card).real {k : ℕ | P k} := by
  let _ : MeasurableSpace (Finset α) := ⊤
  let preimg : Equiv.Perm s → Finset α := fun σ ↦
    (Finset.univ.filter (fun x : s ↦ (σ x : α) ∈ t)).map (Function.Embedding.subtype _)
  have hcount_nat :
      (Finset.univ.filter (fun σ : Equiv.Perm s ↦ P (permSliceInterCard s t M σ))).card =
        ((s.powersetCard t.card).filter (fun u ↦ P (u ∩ M).card)).card *
          (t.card.factorial * (s.card - t.card).factorial) := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := preimg)
      (s := Finset.univ.filter (fun σ : Equiv.Perm s ↦ P (permSliceInterCard s t M σ)))
      (t := (s.powersetCard t.card).filter (fun u ↦ P (u ∩ M).card))
      (fun σ hσ ↦ by
        refine Finset.mem_filter.mpr ⟨preimage_mem_powersetCard ht σ, ?_⟩
        rw [← permSliceInterCard_eq_card_inter]
        exact (Finset.mem_filter.mp hσ).2)
    rw [hfib]
    have hterm : ∀ u ∈ (s.powersetCard t.card).filter (fun u ↦ P (u ∩ M).card),
        ((Finset.univ.filter (fun σ : Equiv.Perm s ↦ P (permSliceInterCard s t M σ))).filter
          (fun σ ↦ preimg σ = u)).card = t.card.factorial * (s.card - t.card).factorial := by
      intro u hu
      obtain ⟨hu_pow, hu_P⟩ := Finset.mem_filter.mp hu
      have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm s ↦
            P (permSliceInterCard s t M σ))).filter (fun σ ↦ preimg σ = u) =
          Finset.univ.filter (fun σ : Equiv.Perm s ↦ preimg σ = u) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hσ
        rw [permSliceInterCard_eq_card_inter]
        change P (preimg σ ∩ M).card
        rwa [hσ]
      rw [hfilt]
      exact card_perm_preimage_eq ht hu_pow
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hhg :
      (TauCeti.Probability.hypergeometricMeasure s.card M.card t.card).real {k : ℕ | P k} =
        (((s.powersetCard t.card).filter (fun u ↦ P (u ∩ M).card)).card : ℝ) /
          (s.card.choose t.card : ℝ) := by
    have hmap := Finset.map_card_inter_uniformOn_powersetCard s M t.card
    rw [Finset.inter_eq_right.mpr hM] at hmap
    rw [← hmap, Finset.measureReal_map_uniformOn_finset_apply (s.powersetCard t.card)
      (fun u ↦ (u ∩ M).card) MeasurableSet.of_discrete, Finset.card_powersetCard]
    congr 3
    ext u
    simp
  have hfac_real : (s.card.factorial : ℝ) =
      (s.card.choose t.card : ℝ) * ((t.card.factorial * (s.card - t.card).factorial : ℕ) : ℝ) := by
    have hnat : s.card.choose t.card * (t.card.factorial * (s.card - t.card).factorial) =
        s.card.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (Finset.card_le_card ht)
    exact_mod_cast hnat.symm
  have hchoose_ne : (s.card.choose t.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (Finset.card_le_card ht))).ne'
  rw [hhg, hfac_real, hcount_nat]
  push_cast
  field_simp [hchoose_ne]

/-- **Threshold-form hypergeometric Chernoff counting bound for permutation slices**: for
`M ⊆ s`, `t ⊆ s`, and `(M.card : ℝ) * t.card / s.card ≤ ϑ`,
`((Finset.univ.filter fun σ : Equiv.Perm s ↦ ϑ ≤ permSliceInterCard s t M σ).card : ℝ) ≤
  (s.card ! : ℝ) * exp (-(ϑ - μ) ^ 2 / (ϑ + μ))` where `μ = (M.card : ℝ) * t.card / s.card`. -/
theorem card_permSliceInterCard_ge_le {α : Type*} [DecidableEq α]
    {s t M : Finset α} {ϑ : ℝ} (hM : M ⊆ s) (ht : t ⊆ s)
    (hϑ : (M.card : ℝ) * t.card / s.card ≤ ϑ) :
    ((Finset.univ.filter (fun σ : Equiv.Perm s ↦
        ϑ ≤ (permSliceInterCard s t M σ : ℝ))).card : ℝ) ≤
      (s.card.factorial : ℝ) *
        Real.exp (-(ϑ - (M.card : ℝ) * t.card / s.card) ^ 2 /
          (ϑ + (M.card : ℝ) * t.card / s.card)) := by
  rw [card_filter_permSliceInterCard_eq_mul_hypergeometric hM ht (fun k : ℕ ↦ ϑ ≤ (k : ℝ))]
  gcongr
  exact chernoff_hypergeometric_ge_threshold_le
    (Finset.card_le_card hM) (Finset.card_le_card ht) hϑ

/-- **Multiplicative `(1 + δ) * μ` hypergeometric Chernoff counting bound for permutation slices**:
for `M ⊆ s`, `t ⊆ s`, and `0 ≤ δ`,
`((Finset.univ.filter fun σ : Equiv.Perm s ↦ (1 + δ) * μ ≤ permSliceInterCard s t M σ).card : ℝ) ≤
  (s.card ! : ℝ) * exp (-δ ^ 2 * μ / (2 + δ))` where `μ = (M.card : ℝ) * t.card / s.card`. -/
theorem card_permSliceInterCard_ge_one_add_le {α : Type*} [DecidableEq α]
    {s t M : Finset α} {δ : ℝ} (hM : M ⊆ s) (ht : t ⊆ s) (hδ : 0 ≤ δ) :
    ((Finset.univ.filter (fun σ : Equiv.Perm s ↦
        (1 + δ) * ((M.card : ℝ) * t.card / s.card) ≤
          (permSliceInterCard s t M σ : ℝ))).card : ℝ) ≤
      (s.card.factorial : ℝ) *
        Real.exp (-δ ^ 2 * ((M.card : ℝ) * t.card / s.card) / (2 + δ)) := by
  rw [card_filter_permSliceInterCard_eq_mul_hypergeometric hM ht
    (fun k : ℕ ↦ (1 + δ) * ((M.card : ℝ) * t.card / s.card) ≤ (k : ℝ))]
  gcongr
  exact chernoff_hypergeometric_ge_le (Finset.card_le_card hM) (Finset.card_le_card ht) hδ

end PermutationSlice

end

end Papers.arxiv_2203_06268

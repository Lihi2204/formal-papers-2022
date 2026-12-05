module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudarshan Adiga, Ravi Tandon, "Unsupervised
   Change Detection using DRE-CUSUM", arXiv:2201.11678 (v1), https://arxiv.org/abs/2201.11678.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11678.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Gaussian

/-!
# Expected Log-Ratio Drift and Piecewise-Linear Expectation of DR-CUSUM

This module proves the expected log-likelihood ratio drift of the conventional CUSUM and
unsupervised DR-CUSUM statistics across a single change point, the almost-everywhere affine
equivalence between `mlLogLikelihoodSum` and `drCusumPreStat` at $T_{\mathrm{split}} = T^*$, the
mixture Radon-Nikodym integral identities, weak and strict sign changes of expected DR-CUSUM
increments before and after $T^*$ for arbitrary split indices, piecewise-linear closed forms and
unique-maximizer theorems for expected cumulative sums, a Bernoulli product-measure counterexample
to the literal inclusive-sum maximizer formula, and a continuous Gaussian change-point benchmark.

## Main declarations

* `integral_llr_oracle_of_lt`, `integral_llr_oracle_of_ge`,
  `ae_mlLogLikelihoodSum_eq_add_drCusumPreStat`: oracle CUSUM drifts and ML equivalence.
* `integral_llr_left_mixture`, `integral_llr_right_mixture`: mixture Radon-Nikodym identities.
* `integral_llr_split_le_of_lt`, `integral_llr_split_le_of_ge`, `integral_llr_split_ge_of_lt`,
  `integral_llr_split_ge_of_ge`, `integrable_llr_split_obs`: expected split log-ratios.
* `minExpectedDrift_nonneg`, `minExpectedDrift_pos`, `minExpectedDrift_le_integral_llr_split_of_lt`,
  `integral_llr_split_le_neg_minExpectedDrift_of_ge`: `minExpectedDrift` positivity and bounds.
* `integral_llr_split_nonneg_of_lt`, `integral_llr_split_nonpos_of_ge`,
  `integral_llr_split_pos_of_lt`, `integral_llr_split_neg_of_ge`: weak and strict slope signs.
* `integral_drCusumStat_of_le`, `integral_drCusumStat_of_ge`, `integral_drCusumPreStat_of_le`,
  `integral_drCusumPreStat_of_ge`, `expected_drCusumStat_lt_at_pred_changePoint`,
  `expected_drCusumPreStat_lt_at_changePoint`: piecewise-linear expectations and maximizers.
* `hasSingleChangePoint_pi`, `exists_counterexample_drCusumStat_argmax_eq_Tstar`,
  `exists_gaussian_changePoint_slope_change`: product-space model, counterexample, and benchmark.

## Source correspondence

* Source: `arXiv:2201.11678v1` (`main.tex`).
* Oracle CUSUM & ML equivalence: `main.tex:79-86`, `eq: max-likelihood` (`146-149`), `181`.
* Mixture identities & expected split drifts: `thm: Theorem-1` (`200-220`), `sec:Theorem-1-Proof`
  (`630-697`).
* Weak/strict slope signs: `eq: main-result` (`101-106`), `eq: inference-theorem` (`700-706`).
* Expected maximizer & Gaussian benchmark: `cor: Corollary-1` (`222-228`),
  `fig: dr-oracle-cusum-mean-change-b` (`170-182`).
-/

public section

namespace Papers.arxiv_2201_11678

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section MeasurePushforwardHelpers

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma integrable_comp_of_map_eq {μ : Measure Ω} {P : Measure α} {f : Ω → α}
    (hf : Measurable f) (hmap : Measure.map f μ = P) {g : α → ℝ} (hg : Measurable g) :
    Integrable (fun ω ↦ g (f ω)) μ ↔ Integrable g P := by
  rw [← hmap]; exact (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).symm

private lemma integral_comp_of_map_eq {μ : Measure Ω} {P : Measure α} {f : Ω → α}
    (hf : Measurable f) (hmap : Measure.map f μ = P) {g : α → ℝ} (hg : Measurable g) :
    ∫ ω, g (f ω) ∂μ = ∫ x, g x ∂P := by
  rw [← hmap, integral_map hf.aemeasurable hg.aestronglyMeasurable]

private lemma ae_comp_of_map_eq {μ : Measure Ω} {P : Measure α} {f : Ω → α}
    (hf : Measurable f) (hmap : Measure.map f μ = P) {g₁ g₂ : α → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hae : g₁ =ᵐ[P] g₂) :
    (fun ω ↦ g₁ (f ω)) =ᵐ[μ] fun ω ↦ g₂ (f ω) := by
  have hs : MeasurableSet {x : α | g₁ x ≠ g₂ x} := (measurableSet_eq_fun hg₁ hg₂).compl
  rw [Filter.EventuallyEq, ae_iff]; change μ (f ⁻¹' {x : α | g₁ x ≠ g₂ x}) = 0
  rw [← Measure.map_apply hf hs, hmap]; exact ae_iff.mp hae

private lemma integral_llr_swap {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q] (h : P ≪ Q) :
    ∫ x, llr Q P x ∂P = -∫ x, llr P Q x ∂P := by
  rw [← integral_congr_ae (neg_llr h)]; exact integral_neg (llr P Q)

private lemma integrable_llr_swap {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q]
    (h : P ≪ Q) (hint : Integrable (llr P Q) P) : Integrable (llr Q P) P :=
  (integrable_congr (neg_llr h)).mp hint.neg

private lemma sum_Icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c + 1) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc a c, f i = (∑ i ∈ Finset.Ico a b, f i) + ∑ i ∈ Finset.Icc b c, f i := by
  have hu : Finset.Icc a c = Finset.Ico a b ∪ Finset.Icc b c := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := Finset.mem_Ico.mp h1; have := Finset.mem_Icc.mp h2; omega)]

private lemma sum_Ico_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico a c, f i = (∑ i ∈ Finset.Ico a b, f i) + ∑ i ∈ Finset.Ico b c, f i := by
  have hu : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)]

end MeasurePushforwardHelpers

section OracleCusum

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {X : ℕ → Ω → α} {P₁ P₂ : Measure α} {n Tstar : ℕ} {μ : Measure Ω}

/-- Pre-change expected oracle log-likelihood ratio: $-D_{\mathrm{KL}}(P_1 \Vert P_2)$ for
$t \in \{1, \dots, T^* - 1\}$. -/
theorem integral_llr_oracle_of_lt (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hTn : Tstar ≤ n)
    (h₁₂ : klDiv P₁ P₂ ≠ ∞) {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    ∫ ω, llr P₂ P₁ (X t ω) ∂μ = -(klDiv P₁ P₂).toReal := by
  have ht' := Finset.mem_Ico.mp ht
  have := hX.isProbabilityMeasure_left (by omega) (by omega)
  have := hX.isProbabilityMeasure_right (by omega) hTn
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp h₁₂
  rw [integral_comp_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨ht'.1, by omega⟩))
    (hX.map_eq_left t ht) (measurable_llr P₂ P₁), integral_llr_swap hac,
    toReal_klDiv_of_measure_eq hac (by simp)]

/-- Post-change expected oracle log-likelihood ratio: $D_{\mathrm{KL}}(P_2 \Vert P_1)$ for
$t \in \{T^*, \dots, n\}$. -/
theorem integral_llr_oracle_of_ge (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hT1 : 1 < Tstar)
    (h₂₁ : klDiv P₂ P₁ ≠ ∞) {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∫ ω, llr P₂ P₁ (X t ω) ∂μ = (klDiv P₂ P₁).toReal := by
  have ht' := Finset.mem_Icc.mp ht
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le (by omega)
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp h₂₁
  rw [integral_comp_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩))
    (hX.map_eq_right t ht) (measurable_llr P₂ P₁), toReal_klDiv_of_measure_eq hac (by simp)]

/-- At $T_{\mathrm{split}} = T^*$, `mlLogLikelihoodSum` differs from `drCusumPreStat` by the
$t$-independent sum over $\{1, \dots, n\}$ for all $t \in \{1, \dots, n + 1\}$ a.e. under $\mu$. -/
theorem ae_mlLogLikelihoodSum_eq_add_drCusumPreStat (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Icc 1 (n + 1),
      mlLogLikelihoodSum P₁ P₂ X n t ω =
        (∑ i ∈ Finset.Icc 1 n, llr P₂ P₁ (X i ω)) + drCusumPreStat P₁ P₂ X n Tstar Tstar t ω := by
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  have h_obs : ∀ i ∈ Finset.Icc 1 n, ∀ᵐ ω ∂μ, -llr P₂ P₁ (X i ω) = llr P₁ P₂ (X i ω) := by
    intro i hi; have hi' := Finset.mem_Icc.mp hi
    by_cases hlt : i < Tstar
    · have hae₁ : (-llr P₂ P₁) =ᵐ[P₁] llr P₁ P₂ := by
        filter_upwards [neg_llr h₁₂] with x hx; simp only [Pi.neg_apply] at hx ⊢; linarith
      exact ae_comp_of_map_eq (hX.measurable_obs i hi)
        (hX.map_eq_left i (Finset.mem_Ico.mpr ⟨hi'.1, hlt⟩))
        (measurable_llr P₂ P₁).neg (measurable_llr P₁ P₂) hae₁
    · exact ae_comp_of_map_eq (hX.measurable_obs i hi)
        (hX.map_eq_right i (Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩))
        (measurable_llr P₂ P₁).neg (measurable_llr P₁ P₂) (neg_llr h₂₁)
  filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr h_obs] with ω hω t ht
  have ht' := Finset.mem_Icc.mp ht
  rw [mlLogLikelihoodSum_apply, drCusumPreStat_def, leftSplitMeasure_self,
    rightSplitMeasure_self P₁ P₂ hTn, sum_Icc_split ht'.1 ht'.2]
  have h_neg : ∑ i ∈ Finset.Ico 1 t, llr P₁ P₂ (X i ω) =
      -(∑ i ∈ Finset.Ico 1 t, llr P₂ P₁ (X i ω)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (hω i (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1,
      by have := Finset.mem_Ico.mp hi; omega⟩)).symm
  linarith

end OracleCusum

section MixtureLogRatioIdentities

variable {α : Type*} [MeasurableSpace α]

private lemma integrable_and_integral_parametricMixture {P₁ P₂ : Measure α} {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {g : α → ℝ}
    (hg : Integrable g (parametricMixture P₁ P₂ lam)) :
    Integrable g (Real.toNNReal lam • P₁) ∧ Integrable g (Real.toNNReal (1 - lam) • P₂) ∧
      ∫ x, g x ∂(parametricMixture P₁ P₂ lam) =
        lam * (∫ x, g x ∂P₁) + (1 - lam) * (∫ x, g x ∂P₂) := by
  rw [parametricMixture_eq_nnreal_smul] at hg ⊢
  obtain ⟨h₁, h₂⟩ := integrable_add_measure.mp hg; refine ⟨h₁, h₂, ?_⟩
  rw [integral_add_measure h₁ h₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal lam h0,
    Real.coe_toNNReal (1 - lam) (sub_nonneg.mpr h1), smul_eq_mul, smul_eq_mul]

private lemma integrable_llr_left_mixture {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₂₁ : klDiv P₂ P₁ ≠ ∞) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Integrable (llr P₁ (parametricMixture P₁ P₂ (1 - γ))) P₂ := by
  have hlam0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1; have hlam1 : 1 - γ ≤ 1 := by linarith
  have := isProbabilityMeasure_parametricMixture P₁ P₂ hlam0 hlam1
  have hM_int := (klDiv_ne_top_iff.mp (klDiv_parametricMixture_left_first_ne_top h₂₁ hlam0 hlam1)).2
  have hP₂_smul : Integrable (llr (parametricMixture P₁ P₂ (1 - γ)) P₁) (Real.toNNReal γ • P₂) := by
    have h := (integrable_and_integral_parametricMixture hlam0 hlam1 hM_int).2.1
    rwa [sub_sub_cancel] at h
  have hc₂ : Real.toNNReal γ ≠ 0 := by simp [hγ0]
  have hP₂_rev : Integrable (llr (parametricMixture P₁ P₂ (1 - γ)) P₁) P₂ := by
    have h := hP₂_smul.smul_measure_nnreal (c := (Real.toNNReal γ)⁻¹); rwa [inv_smul_smul₀ hc₂] at h
  have hac₂₁ : P₂ ≪ P₁ := (klDiv_ne_top_iff.mp h₂₁).1
  rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt
  · simp only [sub_self, parametricMixture_zero] at hP₂_rev ⊢
    exact integrable_llr_swap hac₂₁ hP₂_rev
  · have hP₁_M := absolutelyContinuous_parametricMixture_left (P₁ := P₁) (P₂ := P₂)
      (sub_pos.mpr hγ_lt)
    have hae : llr P₁ (parametricMixture P₁ P₂ (1 - γ)) =ᵐ[P₂]
        fun x ↦ -llr (parametricMixture P₁ P₂ (1 - γ)) P₁ x := by
      filter_upwards [hac₂₁.ae_le (neg_llr hP₁_M)] with x hx; simp only [Pi.neg_apply] at hx
      linarith
    exact (integrable_congr hae).mpr hP₂_rev.neg

/-- For $\gamma \in (0, 1]$ and probability measures $P_1, P_2$ with
$D_{\mathrm{KL}}(P_2 \Vert P_1) < \infty$, the expectation of $\log(dP_1 / dP(1 - \gamma))$ under
$P_2$ equals $-f_1(\gamma, 1 - \gamma)$. -/
theorem integral_llr_left_mixture {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₂₁ : klDiv P₂ P₁ ≠ ∞) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∫ x, llr P₁ (parametricMixture P₁ P₂ (1 - γ)) x ∂P₂ = -weightedKLDiv₁ P₁ P₂ γ (1 - γ) := by
  have hac₂₁ : P₂ ≪ P₁ := (klDiv_ne_top_iff.mp h₂₁).1
  rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt
  · simp only [sub_self, parametricMixture_zero, weightedKLDiv₁_one_zero]
    rw [integral_llr_swap hac₂₁, toReal_klDiv_of_measure_eq hac₂₁ (by simp)]
  · let M := parametricMixture P₁ P₂ (1 - γ)
    have hlam0 : 0 < 1 - γ := sub_pos.mpr hγ_lt; have hlam1 : 1 - γ ≤ 1 := by linarith
    have := isProbabilityMeasure_parametricMixture P₁ P₂ hlam0.le hlam1
    obtain ⟨hM_P₁, hM_int⟩ := klDiv_ne_top_iff.mp
      (klDiv_parametricMixture_left_first_ne_top h₂₁ hlam0.le hlam1)
    have hP₁_M : P₁ ≪ M := absolutelyContinuous_parametricMixture_left hlam0
    have h_decomp := (integrable_and_integral_parametricMixture hlam0.le hlam1 hM_int).2.2
    rw [sub_sub_cancel] at h_decomp
    have h_P₂_neg : ∫ x, llr M P₁ x ∂P₂ = -∫ x, llr P₁ M x ∂P₂ := by
      rw [← integral_congr_ae (hac₂₁.ae_le (neg_llr hP₁_M))]; exact integral_neg (llr P₁ M)
    change ∫ x, llr M P₁ x ∂M =
      (1 - γ) * (∫ x, llr M P₁ x ∂P₁) + γ * (∫ x, llr M P₁ x ∂P₂) at h_decomp
    rw [← toReal_klDiv_of_measure_eq hM_P₁ (by simp), integral_llr_swap hP₁_M,
      ← toReal_klDiv_of_measure_eq hP₁_M (by simp), h_P₂_neg] at h_decomp
    rw [weightedKLDiv₁_def]
    change ∫ x, llr P₁ M x ∂P₂ =
      -((1 / γ) * (klDiv M P₁).toReal + ((1 - γ) / γ) * (klDiv P₁ M).toReal)
    have := hγ0.ne'; field_simp; linarith

private lemma integrable_llr_right_mixture {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁₂ : klDiv P₁ P₂ ≠ ∞) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Integrable (llr (parametricMixture P₁ P₂ γ) P₂) P₁ := by
  have := isProbabilityMeasure_parametricMixture P₁ P₂ hγ0.le hγ1
  have hM_int := (klDiv_ne_top_iff.mp
    (klDiv_parametricMixture_left_second_ne_top h₁₂ hγ0.le hγ1)).2
  have hP₁_smul := (integrable_and_integral_parametricMixture hγ0.le hγ1 hM_int).1
  have hc₁ : Real.toNNReal γ ≠ 0 := by simp [hγ0]
  have h := hP₁_smul.smul_measure_nnreal (c := (Real.toNNReal γ)⁻¹); rwa [inv_smul_smul₀ hc₁] at h

/-- For $\gamma \in (0, 1]$ and probability measures $P_1, P_2$ with
$D_{\mathrm{KL}}(P_1 \Vert P_2) < \infty$, the expectation of $\log(dP(\gamma) / dP_2)$ under
$P_1$ equals $f_2(\gamma, \gamma)$. -/
theorem integral_llr_right_mixture {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁₂ : klDiv P₁ P₂ ≠ ∞) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∫ x, llr (parametricMixture P₁ P₂ γ) P₂ x ∂P₁ = weightedKLDiv₂ P₁ P₂ γ γ := by
  rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt
  · simp only [parametricMixture_one, weightedKLDiv₂_one_one]
    exact (toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp h₁₂).1 (by simp)).symm
  · let M := parametricMixture P₁ P₂ γ
    have := isProbabilityMeasure_parametricMixture P₁ P₂ hγ0.le hγ1
    obtain ⟨hM_P₂, hM_int⟩ := klDiv_ne_top_iff.mp
      (klDiv_parametricMixture_left_second_ne_top h₁₂ hγ0.le hγ1)
    have hP₂_M : P₂ ≪ M := absolutelyContinuous_parametricMixture_right hγ_lt
    have h_decomp := (integrable_and_integral_parametricMixture hγ0.le hγ1 hM_int).2.2
    change ∫ x, llr M P₂ x ∂M =
      γ * (∫ x, llr M P₂ x ∂P₁) + (1 - γ) * (∫ x, llr M P₂ x ∂P₂) at h_decomp
    rw [← toReal_klDiv_of_measure_eq hM_P₂ (by simp), integral_llr_swap hP₂_M,
      ← toReal_klDiv_of_measure_eq hP₂_M (by simp)] at h_decomp
    rw [weightedKLDiv₂_def]
    change ∫ x, llr M P₂ x ∂P₁ =
      (1 / γ) * (klDiv M P₂).toReal + ((1 - γ) / γ) * (klDiv P₂ M).toReal
    have := hγ0.ne'; field_simp; linarith

end MixtureLogRatioIdentities

section ExpectedSplitDrift

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {X : ℕ → Ω → α} {P₁ P₂ : Measure α} {n Tstar : ℕ} {μ : Measure Ω}

private lemma toReal_klDiv_parametricMixture_right_first_pos
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (h₁₂ : klDiv P₁ P₂ ≠ ∞) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 < (klDiv P₁ (parametricMixture P₁ P₂ lam)).toReal := by
  have := isProbabilityMeasure_parametricMixture P₁ P₂ h0 h1.le
  exact ENNReal.toReal_pos
    ((klDiv_eq_zero_iff).not.mpr (parametricMixture_ne_left hne h0 h1).symm)
    (klDiv_parametricMixture_right_first_ne_top h₁₂ h0 h1.le)

private lemma toReal_klDiv_parametricMixture_right_second_pos
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (h₂₁ : klDiv P₂ P₁ ≠ ∞) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    0 < (klDiv P₂ (parametricMixture P₁ P₂ lam)).toReal := by
  have := isProbabilityMeasure_parametricMixture P₁ P₂ h0.le h1
  exact ENNReal.toReal_pos
    ((klDiv_eq_zero_iff).not.mpr (parametricMixture_ne_right hne h0 h1).symm)
    (klDiv_parametricMixture_right_second_ne_top h₂₁ h0.le h1)

/-- Expected split log-likelihood ratio $D_{\mathrm{KL}}(P_1 \Vert P(1 - \alpha_1))$ when
$T_{\mathrm{split}} \le T^*$ and $t \in \{1, \dots, T^* - 1\}$. -/
theorem integral_llr_split_le_of_lt {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (hle : Tsplit ≤ Tstar)
    {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ =
      (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal := by
  have ht' := Finset.mem_Ico.mp ht
  have := hX.isProbabilityMeasure_left (by omega) (by omega)
  have := hX.isProbabilityMeasure_right (by omega) hTn.le
  have ha0 := splitAlpha₁_pos hle hTn; have ha1 := splitAlpha₁_le_one hle hTn
  have := isProbabilityMeasure_parametricMixture P₁ P₂ (sub_nonneg.mpr ha1) (by linarith)
  have hkl := klDiv_parametricMixture_right_first_ne_top h₁₂ (sub_nonneg.mpr ha1) (by linarith)
  rw [leftSplitMeasure_of_le P₁ P₂ hle, rightSplitMeasure_of_le P₁ P₂ n hle,
    integral_comp_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨ht'.1, by omega⟩))
      (hX.map_eq_left t ht) (measurable_llr _ _),
    toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hkl).1 (by simp)]

/-- Expected split log-likelihood ratio $-f_1(\alpha_1, 1 - \alpha_1)$ when
$T_{\mathrm{split}} \le T^*$ and $t \in \{T^*, \dots, n\}$. -/
theorem integral_llr_split_le_of_ge {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₂₁ : klDiv P₂ P₁ ≠ ∞) (hle : Tsplit ≤ Tstar)
    {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ =
      -weightedKLDiv₁ P₁ P₂ (splitAlpha₁ n Tstar Tsplit) (1 - splitAlpha₁ n Tstar Tsplit) := by
  have ht' := Finset.mem_Icc.mp ht
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  rw [leftSplitMeasure_of_le P₁ P₂ hle, rightSplitMeasure_of_le P₁ P₂ n hle,
    integral_comp_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩))
      (hX.map_eq_right t ht) (measurable_llr _ _)]
  exact integral_llr_left_mixture h₂₁ (splitAlpha₁_pos hle hTn) (splitAlpha₁_le_one hle hTn)

/-- Expected split log-likelihood ratio $f_2(\alpha_2, \alpha_2)$ when $T^* \le T_{\mathrm{split}}$
and $t \in \{1, \dots, T^* - 1\}$. -/
theorem integral_llr_split_ge_of_lt {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (hge : Tstar ≤ Tsplit)
    {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ =
      weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit) := by
  have ht' := Finset.mem_Ico.mp ht
  have := hX.isProbabilityMeasure_left (by omega) (by omega)
  have := hX.isProbabilityMeasure_right (by omega) hTn.le
  rw [leftSplitMeasure_of_ge P₁ P₂ (by omega) hge, rightSplitMeasure_of_ge P₁ P₂ hTn hge,
    integral_comp_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨ht'.1, by omega⟩))
      (hX.map_eq_left t ht) (measurable_llr _ _)]
  exact integral_llr_right_mixture h₁₂ (splitAlpha₂_pos (by omega) hge) (splitAlpha₂_le_one hge)

/-- Expected split log-likelihood ratio $-D_{\mathrm{KL}}(P_2 \Vert P(\alpha_2))$ when
$T^* \le T_{\mathrm{split}}$ and $t \in \{T^*, \dots, n\}$. -/
theorem integral_llr_split_ge_of_ge {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₂₁ : klDiv P₂ P₁ ≠ ∞) (hge : Tstar ≤ Tsplit)
    {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ =
      -(klDiv P₂ (parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit))).toReal := by
  have ht' := Finset.mem_Icc.mp ht
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  have ha0 := splitAlpha₂_pos (by omega) hge; have ha1 := splitAlpha₂_le_one hge
  have := isProbabilityMeasure_parametricMixture P₁ P₂ ha0.le ha1
  have hac := (klDiv_ne_top_iff.mp (klDiv_parametricMixture_right_second_ne_top h₂₁ ha0.le ha1)).1
  rw [leftSplitMeasure_of_ge P₁ P₂ (by omega) hge, rightSplitMeasure_of_ge P₁ P₂ hTn hge,
    integral_comp_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩))
      (hX.map_eq_right t ht) (measurable_llr _ _),
    integral_llr_swap hac, toReal_klDiv_of_measure_eq hac (by simp)]

/-- Observation-level integrability of $\log(dP_{\mathrm{left}} / dP_{\mathrm{right}})(X_t)$ under
$\mu$ for all $T_{\mathrm{split}} \in \mathbb{N}$ and $t \in \{1, \dots, n\}$. -/
theorem integrable_llr_split_obs (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hT1 : 1 < Tstar)
    (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞) (Tsplit : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 n) :
    Integrable (fun ω ↦ llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω)) μ := by
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  have ht' := Finset.mem_Icc.mp ht
  by_cases hlt : t < Tstar
  · rw [integrable_comp_of_map_eq (hX.measurable_obs t ht)
      (hX.map_eq_left t (Finset.mem_Ico.mpr ⟨ht'.1, hlt⟩)) (measurable_llr _ _)]
    rcases le_total Tsplit Tstar with hle | hge
    · rw [leftSplitMeasure_of_le P₁ P₂ hle, rightSplitMeasure_of_le P₁ P₂ n hle]
      have ha0 := splitAlpha₁_pos hle hTn; have ha1 := splitAlpha₁_le_one hle hTn
      exact (klDiv_ne_top_iff.mp
        (klDiv_parametricMixture_right_first_ne_top h₁₂ (sub_nonneg.mpr ha1) (by linarith))).2
    · rw [leftSplitMeasure_of_ge P₁ P₂ (by omega) hge, rightSplitMeasure_of_ge P₁ P₂ hTn hge]
      exact integrable_llr_right_mixture h₁₂ (splitAlpha₂_pos (by omega) hge)
        (splitAlpha₂_le_one hge)
  · rw [integrable_comp_of_map_eq (hX.measurable_obs t ht)
      (hX.map_eq_right t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩)) (measurable_llr _ _)]
    rcases le_total Tsplit Tstar with hle | hge
    · rw [leftSplitMeasure_of_le P₁ P₂ hle, rightSplitMeasure_of_le P₁ P₂ n hle]
      exact integrable_llr_left_mixture h₂₁ (splitAlpha₁_pos hle hTn) (splitAlpha₁_le_one hle hTn)
    · rw [leftSplitMeasure_of_ge P₁ P₂ (by omega) hge, rightSplitMeasure_of_ge P₁ P₂ hTn hge]
      have ha0 := splitAlpha₂_pos (by omega) hge; have ha1 := splitAlpha₂_le_one hge
      have := isProbabilityMeasure_parametricMixture P₁ P₂ ha0.le ha1
      obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp
        (klDiv_parametricMixture_right_second_ne_top h₂₁ ha0.le ha1)
      exact integrable_llr_swap hac hint

/-- The minimum expected drift $C$ is nonnegative whenever $1 \le T^* < n$. -/
theorem minExpectedDrift_nonneg (P₁ P₂ : Measure α) {n Tstar : ℕ}
    (hpos : 1 ≤ Tstar) (hlt : Tstar < n) (Tsplit : ℕ) :
    0 ≤ minExpectedDrift P₁ P₂ n Tstar Tsplit := by
  rcases le_total Tsplit Tstar with hle | hge
  · rw [minExpectedDrift_of_le P₁ P₂ n hle]
    exact le_min ENNReal.toReal_nonneg
      (weightedKLDiv₁_nonneg P₁ P₂ (splitAlpha₁_pos hle hlt) (splitAlpha₁_le_one hle hlt) _)
  · rw [minExpectedDrift_of_ge P₁ P₂ hpos hlt hge]
    exact le_min
      (weightedKLDiv₂_nonneg P₁ P₂ (splitAlpha₂_pos hpos hge) (splitAlpha₂_le_one hge) _)
      ENNReal.toReal_nonneg

/-- Strict positivity of `minExpectedDrift` when $P_1 \ne P_2$, $D_{\mathrm{KL}}(P_1 \Vert P_2) <
\infty$, $D_{\mathrm{KL}}(P_2 \Vert P_1) < \infty$, and $1 \le T^* < n$. -/
theorem minExpectedDrift_pos [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞)
    (hpos : 1 ≤ Tstar) (hlt : Tstar < n) (Tsplit : ℕ) :
    0 < minExpectedDrift P₁ P₂ n Tstar Tsplit := by
  rcases le_total Tsplit Tstar with hle | hge
  · rw [minExpectedDrift_of_le P₁ P₂ n hle, lt_min_iff]
    have ha0 := splitAlpha₁_pos hle hlt; have ha1 := splitAlpha₁_le_one hle hlt
    exact ⟨toReal_klDiv_parametricMixture_right_first_pos hne h₁₂ (sub_nonneg.mpr ha1)
      (by linarith), weightedKLDiv₁_pos hne h₂₁ ha0 ha1 (sub_nonneg.mpr ha1) (by linarith)⟩
  · rw [minExpectedDrift_of_ge P₁ P₂ hpos hlt hge, lt_min_iff]
    have ha0 := splitAlpha₂_pos hpos hge; have ha1 := splitAlpha₂_le_one hge
    exact ⟨weightedKLDiv₂_pos hne h₁₂ ha0 ha1 ha0 ha1,
      toReal_klDiv_parametricMixture_right_second_pos hne h₂₁ ha0 ha1⟩

/-- Before $T^*$, every expected split log-likelihood ratio is at least `minExpectedDrift`. -/
theorem minExpectedDrift_le_integral_llr_split_of_lt (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (Tsplit : ℕ) {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    minExpectedDrift P₁ P₂ n Tstar Tsplit ≤ ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ := by
  have ht' := Finset.mem_Ico.mp ht
  rcases le_total Tsplit Tstar with hle | hge
  · rw [minExpectedDrift_of_le P₁ P₂ n hle, integral_llr_split_le_of_lt hX hTn h₁₂ hle ht]
    exact min_le_left _ _
  · rw [minExpectedDrift_of_ge P₁ P₂ (by omega) hTn hge,
      integral_llr_split_ge_of_lt hX hTn h₁₂ hge ht]
    exact min_le_left _ _

/-- From $T^*$ onward, every expected split log-likelihood ratio is at most `-minExpectedDrift`. -/
theorem integral_llr_split_le_neg_minExpectedDrift_of_ge
    (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hT1 : 1 < Tstar) (hTn : Tstar < n)
    (h₂₁ : klDiv P₂ P₁ ≠ ∞) (Tsplit : ℕ) {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ ≤
      -minExpectedDrift P₁ P₂ n Tstar Tsplit := by
  rcases le_total Tsplit Tstar with hle | hge
  · rw [minExpectedDrift_of_le P₁ P₂ n hle, integral_llr_split_le_of_ge hX hT1 hTn h₂₁ hle ht]
    exact neg_le_neg (min_le_right _ _)
  · rw [minExpectedDrift_of_ge P₁ P₂ (by omega) hTn hge,
      integral_llr_split_ge_of_ge hX hT1 hTn h₂₁ hge ht]
    exact neg_le_neg (min_le_right _ _)

/-- Nonnegativity of expected DR-CUSUM increments for $t \in \{1, \dots, T^* - 1\}$. -/
theorem integral_llr_split_nonneg_of_lt (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (Tsplit : ℕ) {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    0 ≤ ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ := by
  have ht' := Finset.mem_Ico.mp ht
  exact (minExpectedDrift_nonneg P₁ P₂ (by omega) hTn Tsplit).trans
    (minExpectedDrift_le_integral_llr_split_of_lt hX hTn h₁₂ Tsplit ht)

/-- Nonpositivity of expected DR-CUSUM increments for $t \in \{T^*, \dots, n\}$. -/
theorem integral_llr_split_nonpos_of_ge (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₂₁ : klDiv P₂ P₁ ≠ ∞) (Tsplit : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ ≤ 0 := by
  refine (integral_llr_split_le_neg_minExpectedDrift_of_ge hX hT1 hTn h₂₁ Tsplit ht).trans ?_
  linarith [minExpectedDrift_nonneg P₁ P₂ (by omega) hTn Tsplit]

/-- Strict positivity of expected DR-CUSUM increments for $t \in \{1, \dots, T^* - 1\}$ when
$P_1 \ne P_2$. -/
theorem integral_llr_split_pos_of_lt (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hTn : Tstar < n) (hne : P₁ ≠ P₂) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (Tsplit : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    0 < ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ := by
  have ht' := Finset.mem_Ico.mp ht
  have := hX.isProbabilityMeasure_left (by omega) (by omega)
  have := hX.isProbabilityMeasure_right (by omega) hTn.le
  rcases le_total Tsplit Tstar with hle | hge
  · rw [integral_llr_split_le_of_lt hX hTn h₁₂ hle ht]
    have ha0 := splitAlpha₁_pos hle hTn; have ha1 := splitAlpha₁_le_one hle hTn
    exact toReal_klDiv_parametricMixture_right_first_pos hne h₁₂ (sub_nonneg.mpr ha1) (by linarith)
  · rw [integral_llr_split_ge_of_lt hX hTn h₁₂ hge ht]
    have ha0 := splitAlpha₂_pos (by omega) hge; have ha1 := splitAlpha₂_le_one hge
    exact weightedKLDiv₂_pos hne h₁₂ ha0 ha1 ha0 ha1

/-- Strict negativity of expected DR-CUSUM increments for $t \in \{T^*, \dots, n\}$ when
$P_1 \ne P_2$. -/
theorem integral_llr_split_neg_of_ge (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (hne : P₁ ≠ P₂) (h₂₁ : klDiv P₂ P₁ ≠ ∞) (Tsplit : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ < 0 := by
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  rcases le_total Tsplit Tstar with hle | hge
  · rw [integral_llr_split_le_of_ge hX hT1 hTn h₂₁ hle ht, neg_lt_zero]
    have ha0 := splitAlpha₁_pos hle hTn; have ha1 := splitAlpha₁_le_one hle hTn
    exact weightedKLDiv₁_pos hne h₂₁ ha0 ha1 (sub_nonneg.mpr ha1) (by linarith)
  · rw [integral_llr_split_ge_of_ge hX hT1 hTn h₂₁ hge ht, neg_lt_zero]
    exact toReal_klDiv_parametricMixture_right_second_pos hne h₂₁
      (splitAlpha₂_pos (by omega) hge) (splitAlpha₂_le_one hge)

end ExpectedSplitDrift

section PiecewiseLinearExpectation

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {X : ℕ → Ω → α} {P₁ P₂ : Measure α} {n Tstar : ℕ} {μ : Measure Ω}

private lemma sum_Icc_piecewise {g : ℕ → ℝ} {a b : ℝ} (hT1 : 1 < Tstar) {t : ℕ} (ht : t ≤ n)
    (hpre : ∀ j ∈ Finset.Ico 1 Tstar, g j = a) (hpost : ∀ j ∈ Finset.Icc Tstar n, g j = -b) :
    ∑ j ∈ Finset.Icc 1 t, g j = if t < Tstar then (t : ℝ) * a
      else ((Tstar : ℝ) - 1) * a - ((t : ℝ) - (Tstar : ℝ) + 1) * b := by
  by_cases hlt : t < Tstar
  · rw [ite_eq_left hlt, Finset.sum_congr rfl fun j hj ↦ hpre j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Icc.mp hj).1, by have := Finset.mem_Icc.mp hj; omega⟩),
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  · rw [ite_eq_right hlt, sum_Icc_split (b := Tstar) (by omega) (by omega),
      Finset.sum_congr rfl hpre,
      Finset.sum_congr rfl fun j hj ↦ hpost j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans ht⟩),
      Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ Tstar), Nat.cast_sub (by omega : Tstar ≤ t + 1),
      Nat.cast_add, Nat.cast_one]; ring

private lemma preStat_piecewise_of_stat {Tsplit : ℕ} {a b : ℝ} {t : ℕ} (ht1 : 1 ≤ t)
    (hstat : ∀ k ≤ n, ∫ ω, drCusumStat P₁ P₂ X n Tstar Tsplit k ω ∂μ =
      if k < Tstar then (k : ℝ) * a else ((Tstar : ℝ) - 1) * a - ((k : ℝ) - (Tstar : ℝ) + 1) * b)
    (htn : t ≤ n + 1) :
    ∫ ω, drCusumPreStat P₁ P₂ X n Tstar Tsplit t ω ∂μ = if t ≤ Tstar then ((t : ℝ) - 1) * a
      else ((Tstar : ℝ) - 1) * a - ((t : ℝ) - (Tstar : ℝ)) * b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr ht1
  simp_rw [drCusumPreStat_succ_eq_drCusumStat, hstat k (by omega)]
  by_cases hk : k < Tstar
  · rw [ite_eq_left hk, ite_eq_left (by omega : k + 1 ≤ Tstar), Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]
  · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ k + 1 ≤ Tstar), Nat.cast_add, Nat.cast_one]
    ring

/-- Piecewise-linear closed form for $\mathbb{E}[S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)]$ when
$T_{\mathrm{split}} \le T^*$ and $t \le n$. -/
theorem integral_drCusumStat_of_le {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞)
    (hle : Tsplit ≤ Tstar) {t : ℕ} (ht : t ≤ n) :
    ∫ ω, drCusumStat P₁ P₂ X n Tstar Tsplit t ω ∂μ =
      if t < Tstar then
        (t : ℝ) * (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal
      else ((Tstar : ℝ) - 1) *
          (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal -
        ((t : ℝ) - (Tstar : ℝ) + 1) *
          weightedKLDiv₁ P₁ P₂ (splitAlpha₁ n Tstar Tsplit) (1 - splitAlpha₁ n Tstar Tsplit) := by
  simp_rw [drCusumStat_def]
  rw [integral_finsetSum _ fun j hj ↦ integrable_llr_split_obs hX hT1 hTn h₁₂ h₂₁ Tsplit
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans ht⟩)]
  exact sum_Icc_piecewise hT1 ht (fun j hj ↦ integral_llr_split_le_of_lt hX hTn h₁₂ hle hj)
    (fun j hj ↦ integral_llr_split_le_of_ge hX hT1 hTn h₂₁ hle hj)

/-- Piecewise-linear closed form for $\mathbb{E}[S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)]$ when
$T^* \le T_{\mathrm{split}}$ and $t \le n$. -/
theorem integral_drCusumStat_of_ge {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞)
    (hge : Tstar ≤ Tsplit) {t : ℕ} (ht : t ≤ n) :
    ∫ ω, drCusumStat P₁ P₂ X n Tstar Tsplit t ω ∂μ =
      if t < Tstar then
        (t : ℝ) * weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit)
      else ((Tstar : ℝ) - 1) *
          weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit) -
        ((t : ℝ) - (Tstar : ℝ) + 1) *
          (klDiv P₂ (parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit))).toReal := by
  simp_rw [drCusumStat_def]
  rw [integral_finsetSum _ fun j hj ↦ integrable_llr_split_obs hX hT1 hTn h₁₂ h₂₁ Tsplit
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans ht⟩)]
  exact sum_Icc_piecewise hT1 ht (fun j hj ↦ integral_llr_split_ge_of_lt hX hTn h₁₂ hge hj)
    (fun j hj ↦ integral_llr_split_ge_of_ge hX hT1 hTn h₂₁ hge hj)

/-- Piecewise-linear closed form for $\mathbb{E}[\mathrm{drCusumPreStat}(t)]$ when
$T_{\mathrm{split}} \le T^*$ and $1 \le t \le n + 1$. -/
theorem integral_drCusumPreStat_of_le {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞)
    (hle : Tsplit ≤ Tstar) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n + 1) :
    ∫ ω, drCusumPreStat P₁ P₂ X n Tstar Tsplit t ω ∂μ =
      if t ≤ Tstar then ((t : ℝ) - 1) *
          (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal
      else ((Tstar : ℝ) - 1) *
          (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal -
        ((t : ℝ) - (Tstar : ℝ)) *
          weightedKLDiv₁ P₁ P₂ (splitAlpha₁ n Tstar Tsplit) (1 - splitAlpha₁ n Tstar Tsplit) :=
  preStat_piecewise_of_stat ht1 (fun _ hk ↦ integral_drCusumStat_of_le hX hT1 hTn h₁₂ h₂₁ hle hk)
    htn

/-- Piecewise-linear closed form for $\mathbb{E}[\mathrm{drCusumPreStat}(t)]$ when
$T^* \le T_{\mathrm{split}}$ and $1 \le t \le n + 1$. -/
theorem integral_drCusumPreStat_of_ge {Tsplit : ℕ} (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞)
    (hge : Tstar ≤ Tsplit) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n + 1) :
    ∫ ω, drCusumPreStat P₁ P₂ X n Tstar Tsplit t ω ∂μ =
      if t ≤ Tstar then
        ((t : ℝ) - 1) * weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit)
      else ((Tstar : ℝ) - 1) *
          weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit) -
        ((t : ℝ) - (Tstar : ℝ)) *
          (klDiv P₂ (parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit))).toReal :=
  preStat_piecewise_of_stat ht1 (fun _ hk ↦ integral_drCusumStat_of_ge hX hT1 hTn h₁₂ h₂₁ hge hk)
    htn

/-- When $P_1 \ne P_2$ and $1 < T^* < n$, $\mathbb{E}[\mathrm{drCusumPreStat}(t)]$ over
$t \in \{1, \dots, n + 1\}$ is strictly maximized at $T^*$ for every $T_{\mathrm{split}}$. -/
theorem expected_drCusumPreStat_lt_at_changePoint (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (hne : P₁ ≠ P₂)
    (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞) (Tsplit : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (n + 1)) (ht_ne : t ≠ Tstar) :
    ∫ ω, drCusumPreStat P₁ P₂ X n Tstar Tsplit t ω ∂μ <
      ∫ ω, drCusumPreStat P₁ P₂ X n Tstar Tsplit Tstar ω ∂μ := by
  have ht' := Finset.mem_Icc.mp ht
  have hsum : ∀ m ≤ n + 1, ∫ ω, drCusumPreStat P₁ P₂ X n Tstar Tsplit m ω ∂μ =
      ∑ j ∈ Finset.Ico 1 m, ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) ∂μ := fun m hm ↦ by
    simp_rw [drCusumPreStat_def]; refine integral_finsetSum _ fun j hj ↦ ?_
    have hj' := Finset.mem_Ico.mp hj
    exact integrable_llr_split_obs hX hT1 hTn h₁₂ h₂₁ Tsplit (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
  rw [hsum t ht'.2, hsum Tstar (by omega)]
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · rw [sum_Ico_split ht'.1 hlt.le]
    have h_pos : 0 < ∑ j ∈ Finset.Ico t Tstar, ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) ∂μ :=
      Finset.sum_pos (fun j hj ↦ integral_llr_split_pos_of_lt hX hTn hne h₁₂ Tsplit
        (Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega, (Finset.mem_Ico.mp hj).2⟩))
        ⟨t, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
    linarith
  · rw [sum_Ico_split (by omega) hgt.le]
    have h_pos : 0 < ∑ j ∈ Finset.Ico Tstar t,
        -(∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
            (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) ∂μ) :=
      Finset.sum_pos (fun j hj ↦ neg_pos.mpr (integral_llr_split_neg_of_ge hX hT1 hTn hne h₂₁ Tsplit
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := Finset.mem_Ico.mp hj; omega⟩)))
        ⟨Tstar, Finset.mem_Ico.mpr ⟨le_rfl, hgt⟩⟩
    rw [Finset.sum_neg_distrib] at h_pos; linarith

/-- When $P_1 \ne P_2$ and $1 < T^* < n$, $\mathbb{E}[S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)]$
over $t \in \{1, \dots, n\}$ is strictly maximized at $T^* - 1$ for every $T_{\mathrm{split}}$. -/
theorem expected_drCusumStat_lt_at_pred_changePoint (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (hne : P₁ ≠ P₂)
    (h₁₂ : klDiv P₁ P₂ ≠ ∞) (h₂₁ : klDiv P₂ P₁ ≠ ∞) (Tsplit : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 n) (ht_ne : t ≠ Tstar - 1) :
    ∫ ω, drCusumStat P₁ P₂ X n Tstar Tsplit t ω ∂μ <
      ∫ ω, drCusumStat P₁ P₂ X n Tstar Tsplit (Tstar - 1) ω ∂μ := by
  have ht' := Finset.mem_Icc.mp ht; have hT_succ : Tstar - 1 + 1 = Tstar := by omega
  simp_rw [← drCusumPreStat_succ_eq_drCusumStat, hT_succ]
  exact expected_drCusumPreStat_lt_at_changePoint hX hT1 hTn hne h₁₂ h₂₁ Tsplit
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)

end PiecewiseLinearExpectation

section ProductChangePointModels

/-- Canonical product-measure single-change-point process on `Finset.Icc 1 n → α` for any
probability measures $P_1, P_2$ and $1 \le T^* \le n$. -/
theorem hasSingleChangePoint_pi {α : Type*} [MeasurableSpace α]
    (P₁ P₂ : Measure α) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (x₀ : α) {n Tstar : ℕ} (hT1 : 1 ≤ Tstar) (hTn : Tstar ≤ n) :
    HasSingleChangePoint
      (fun t (ω : Finset.Icc 1 n → α) ↦ if ht : t ∈ Finset.Icc 1 n then ω ⟨t, ht⟩ else x₀)
      P₁ P₂ n Tstar (Measure.pi fun i : Finset.Icc 1 n ↦ if i.1 < Tstar then P₁ else P₂) := by
  let ν : Finset.Icc 1 n → Measure α := fun i ↦ if i.1 < Tstar then P₁ else P₂
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by dsimp [ν]; split_ifs <;> infer_instance
  have hdite : ∀ {t : ℕ} (ht : t ∈ Finset.Icc 1 n),
      (fun ω : Finset.Icc 1 n → α ↦ if h : t ∈ Finset.Icc 1 n then ω ⟨t, h⟩ else x₀) =
        fun ω ↦ ω ⟨t, ht⟩ := fun ht ↦ funext fun _ ↦ dite_eq_left ht
  refine ⟨inferInstance, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hdite ht]; exact measurable_pi_apply (⟨t, ht⟩ : Finset.Icc 1 n)
  · have h_fun : (fun (i : Finset.Icc 1 n) (ω : Finset.Icc 1 n → α) ↦
        if ht : i.1 ∈ Finset.Icc 1 n then ω ⟨i.1, ht⟩ else x₀) =
        fun (i : Finset.Icc 1 n) (ω : Finset.Icc 1 n → α) ↦ id (ω i) :=
      funext fun i ↦ funext fun _ ↦ dite_eq_left i.2
    rw [h_fun]; exact iIndepFun_pi (μ := ν) fun _ ↦ measurable_id.aemeasurable
  · have ht' := Finset.mem_Ico.mp ht
    have ht_Icc : t ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨ht'.1, by omega⟩
    rw [hdite ht_Icc, (measurePreserving_eval ν ⟨t, ht_Icc⟩).map_eq]; exact ite_eq_left ht'.2
  · have ht' := Finset.mem_Icc.mp ht
    have ht_Icc : t ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩
    rw [hdite ht_Icc, (measurePreserving_eval ν ⟨t, ht_Icc⟩).map_eq]
    exact ite_eq_right (by omega : ¬ t < Tstar)

/-- Bernoulli product-measure counterexample on `Bool` ($P_1 = \mathrm{Ber}(1/4)$,
$P_2 = \mathrm{Ber}(3/4)$, $n = 4$, $T^* = 3$, $T_{\mathrm{split}} = 2$) satisfying all
single-change-point, mutual absolute continuity, and finite-KL hypotheses while strictly violating
$\mathbb{E}[S_{\mathrm{DR}}^2(2)] \le \mathbb{E}[S_{\mathrm{DR}}^2(3)]$. -/
theorem exists_counterexample_drCusumStat_argmax_eq_Tstar :
    let P₁ : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num⟩
    let P₂ : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → Bool),
      HasSingleChangePoint X P₁ P₂ 4 3 μ ∧
      P₁ ≠ P₂ ∧ P₁ ≪ P₂ ∧ P₂ ≪ P₁ ∧ klDiv P₁ P₂ ≠ ∞ ∧ klDiv P₂ P₁ ≠ ∞ ∧
      ∫ ω, drCusumStat P₁ P₂ X 4 3 2 3 ω ∂μ < ∫ ω, drCusumStat P₁ P₂ X 4 3 2 2 ω ∂μ ∧
      ¬ ∀ t ∈ Finset.Icc 1 4,
          ∫ ω, drCusumStat P₁ P₂ X 4 3 2 t ω ∂μ ≤ ∫ ω, drCusumStat P₁ P₂ X 4 3 2 3 ω ∂μ := by
  intro P₁ P₂
  have hne : P₁ ≠ P₂ := fun heq ↦ by
    have hval := congrArg (fun m : Measure Bool ↦ m.real {true}) heq
    have h₁ : P₁.real {true} = (1 / 4 : ℝ) := by simp [P₁]
    have h₂ : P₂.real {true} = (3 / 4 : ℝ) := by simp [P₂]
    rw [h₁, h₂] at hval; norm_num at hval
  have hfin₁₂ : klDiv P₁ P₂ ≠ ∞ := by
    rw [← binaryKL_def]
    exact binaryKL_ne_top_of_pos_of_lt_one ⟨1 / 4, by norm_num⟩ (by norm_num) (by norm_num)
  have hfin₂₁ : klDiv P₂ P₁ ≠ ∞ := by
    rw [← binaryKL_def]
    exact binaryKL_ne_top_of_pos_of_lt_one ⟨3 / 4, by norm_num⟩ (by norm_num) (by norm_num)
  have hcp := hasSingleChangePoint_pi P₁ P₂ false (n := 4) (Tstar := 3) (by omega) (by omega)
  refine ⟨Finset.Icc 1 4 → Bool, inferInstance,
    Measure.pi fun i : Finset.Icc 1 4 ↦ if i.1 < 3 then P₁ else P₂,
    fun t ω ↦ if ht : t ∈ Finset.Icc 1 4 then ω ⟨t, ht⟩ else false,
    hcp, hne, (klDiv_ne_top_iff.mp hfin₁₂).1, (klDiv_ne_top_iff.mp hfin₂₁).1, hfin₁₂, hfin₂₁, ?_⟩
  have hlt := expected_drCusumStat_lt_at_pred_changePoint hcp (by omega) (by omega) hne
    hfin₁₂ hfin₂₁ 2 (t := 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
  exact ⟨hlt, fun hmax ↦ not_lt_of_ge (hmax 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hlt⟩

/-- Continuous-state Gaussian mean-shift single-change-point process ($P_1 = \mathcal{N}(0, 1)$,
$P_2 = \mathcal{N}(1, 1)$, $n = 4$, $T^* = 3$) exhibiting strictly positive expected DR-CUSUM slope
before $T^*$, strictly negative expected slope from $T^*$ onward, and strict maximization of
`drCusumPreStat` at $T^*$ for every split index $T_{\mathrm{split}} \in \mathbb{N}$. -/
theorem exists_gaussian_changePoint_slope_change :
    let P₁ : Measure ℝ := gaussianReal 0 1
    let P₂ : Measure ℝ := gaussianReal 1 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → ℝ),
      HasSingleChangePoint X P₁ P₂ 4 3 μ ∧
      P₁ ≠ P₂ ∧ P₁ ≪ P₂ ∧ P₂ ≪ P₁ ∧ klDiv P₁ P₂ ≠ ∞ ∧ klDiv P₂ P₁ ≠ ∞ ∧
      ∀ Tsplit : ℕ,
        (∀ t ∈ Finset.Ico 1 3,
          0 < ∫ ω, llr (leftSplitMeasure P₁ P₂ 3 Tsplit)
            (rightSplitMeasure P₁ P₂ 4 3 Tsplit) (X t ω) ∂μ) ∧
        (∀ t ∈ Finset.Icc 3 4,
          ∫ ω, llr (leftSplitMeasure P₁ P₂ 3 Tsplit)
            (rightSplitMeasure P₁ P₂ 4 3 Tsplit) (X t ω) ∂μ < 0) ∧
        (∀ t ∈ Finset.Icc 1 5, t ≠ 3 →
          ∫ ω, drCusumPreStat P₁ P₂ X 4 3 Tsplit t ω ∂μ <
            ∫ ω, drCusumPreStat P₁ P₂ X 4 3 Tsplit 3 ω ∂μ) := by
  intro P₁ P₂
  have hfin₁₂ : klDiv P₁ P₂ ≠ ∞ := klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  have hfin₂₁ : klDiv P₂ P₁ ≠ ∞ := klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  have hne : P₁ ≠ P₂ := fun heq ↦ by
    have hkl : (klDiv P₁ P₂).toReal = (1 / 2 : ℝ) := by
      have h := toReal_klDiv_gaussianReal_same_var 0 1 (v := 1) one_ne_zero
      norm_num at h; exact h
    rw [heq, klDiv_self, ENNReal.toReal_zero] at hkl; norm_num at hkl
  have hcp := hasSingleChangePoint_pi P₁ P₂ (0 : ℝ) (n := 4) (Tstar := 3) (by omega) (by omega)
  refine ⟨Finset.Icc 1 4 → ℝ, inferInstance,
    Measure.pi fun i : Finset.Icc 1 4 ↦ if i.1 < 3 then P₁ else P₂,
    fun t ω ↦ if ht : t ∈ Finset.Icc 1 4 then ω ⟨t, ht⟩ else 0,
    hcp, hne, (klDiv_ne_top_iff.mp hfin₁₂).1, (klDiv_ne_top_iff.mp hfin₂₁).1,
    hfin₁₂, hfin₂₁, fun Tsplit ↦ ⟨?_, ?_, ?_⟩⟩
  · exact fun _ ht ↦ integral_llr_split_pos_of_lt hcp (by omega) hne hfin₁₂ Tsplit ht
  · exact fun _ ht ↦ integral_llr_split_neg_of_ge hcp (by omega) (by omega) hne hfin₂₁ Tsplit ht
  · exact fun _ ht hne_t ↦ expected_drCusumPreStat_lt_at_changePoint hcp (by omega) (by omega) hne
      hfin₁₂ hfin₂₁ Tsplit ht hne_t

end ProductChangePointModels

end Papers.arxiv_2201_11678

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

public import Papers.arxiv_2201_11678.ExpectedSlope
public import Papers.arxiv_2201_11678.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Finite-Sample $(\alpha, \beta)$-Accuracy Guarantees for Unsupervised DR-CUSUM

Finite-sample $(\alpha, \beta)$-accuracy guarantees for $\hat{T}_{\mathrm{DR-CUSUM}}$: bounded-LLR
drift bounds $0 < C \le A$, error-region decomposition $\mathcal{R} = \mathcal{R}^- \cup
\mathcal{R}^+$ and telescoping, exact `accuracyRadius` and Ottaviani-peeling accuracy theorems,
strict antitone dependence on $C$, and an intended-domain Bernoulli witness ($T_{\mathrm{split}}
\ne T^*$, $0 < \alpha < \min(T^*, n - T^*)$).

## Main declarations

* `minExpectedDrift_pos_of_ae_abs_llr_le`, `minExpectedDrift_le_of_ae_abs_llr_le`,
  `ae_abs_llr_split_obs_le_of_lt`, `ae_abs_llr_split_obs_le_of_ge`,
  `minExpectedDrift_le_integral_llr_split_of_lt_of_ae_abs_le`,
  `integral_llr_split_le_neg_minExpectedDrift_of_ge_of_ae_abs_le`.
* `errorRegion`, `leftErrorRegion`, `rightErrorRegion`, `errorRegion_eq_union`,
  `drCusumStat_sub_of_le`, `drCusumStat_sub_of_ge`, `drCusumStat_sub_pred_of_le`,
  `drCusumStat_sub_pred_of_ge`, `error_event_subset_left_union_right_of_isDRCusumMaximizer`.
* `isAlphaBetaAccurate_of_isDRCusumMaximizer`, `drCusumEstimator_isAlphaBetaAccurate`,
  `drCusumEstimator_isAlphaBetaAccurate_ottaviani_peeling`, `accuracyRadius_pos`,
  `accuracyRadius_strictAntiOn_drift`, `exists_intended_domain_drCusum_accuracy`.

## Source correspondence

* `arXiv:2201.11678v1` (`main.tex`: lines 256-288, 722-863;
  Definition 2, `thm: Theorem-2`, Remark 1, and `sec:Theorem-2-Proof`).
-/

public section
namespace Papers.arxiv_2201_11678
open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section BoundedLLRDrift
variable {α : Type*} [MeasurableSpace α]

private lemma integrable_of_ae_abs_le {P : Measure α} [IsFiniteMeasure P] {g : α → ℝ}
    (hg : Measurable g) {A : ℝ} (hbdd : ∀ᵐ x ∂P, |g x| ≤ A) : Integrable g P :=
  (integrable_const A).mono' hg.aestronglyMeasurable
    (by filter_upwards [hbdd] with x hx; rwa [Real.norm_eq_abs])

private lemma integral_le_of_ae_abs_le {P : Measure α} [IsProbabilityMeasure P] {g : α → ℝ}
    (hg : Measurable g) {A : ℝ} (hbdd : ∀ᵐ x ∂P, |g x| ≤ A) : ∫ x, g x ∂P ≤ A :=
  (le_abs_self _).trans <| abs_integral_le_integral_abs.trans <|
    (integral_mono_ae (integrable_of_ae_abs_le hg hbdd).abs (integrable_const A) hbdd).trans
      (by simp)

private lemma ae_abs_llr_swap_le {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q] (hac : P ≪ Q)
    {A : ℝ} (hbdd : ∀ᵐ x ∂P, |llr Q P x| ≤ A) : ∀ᵐ x ∂P, |llr P Q x| ≤ A := by
  filter_upwards [neg_llr hac, hbdd] with x hneg hx; simp only [Pi.neg_apply] at hneg
  rwa [← abs_neg, hneg]

private lemma parametricMixture_comm (P₁ P₂ : Measure α) (lam : ℝ) :
    parametricMixture P₂ P₁ (1 - lam) = parametricMixture P₁ P₂ lam := by
  rw [parametricMixture_def, parametricMixture_def, sub_sub_cancel, add_comm]

private lemma weightedKLDiv₂_eq_swap (P₁ P₂ : Measure α) (γ : ℝ) :
    weightedKLDiv₂ P₁ P₂ γ γ = weightedKLDiv₁ P₂ P₁ γ (1 - γ) := by
  rw [weightedKLDiv₂_def, weightedKLDiv₁_def, parametricMixture_comm]

private lemma weightedKLDiv₁_and_integral_of_ae_abs_le {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁)
    {γ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr P₁ (parametricMixture P₁ P₂ (1 - γ)) x| ≤ A) :
    klDiv (parametricMixture P₁ P₂ (1 - γ)) P₁ ≠ ∞ ∧
      klDiv P₁ (parametricMixture P₁ P₂ (1 - γ)) ≠ ∞ ∧
      ∫ x, llr P₁ (parametricMixture P₁ P₂ (1 - γ)) x ∂P₂ = -weightedKLDiv₁ P₁ P₂ γ (1 - γ) := by
  let M := parametricMixture P₁ P₂ (1 - γ)
  have hlam0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1; have hlam1 : 1 - γ ≤ 1 := by linarith
  have : IsProbabilityMeasure M := isProbabilityMeasure_parametricMixture P₁ P₂ hlam0 hlam1
  obtain ⟨⟨hM_P₁, hP₁_M⟩, -⟩ := absolutelyContinuous_parametricMixture_iff h₁₂ h₂₁ hlam0 hlam1
  have hg := integrable_of_ae_abs_le (measurable_llr M P₁)
    (ae_abs_llr_swap_le hM_P₁ (hM_P₁.ae_le hbdd₁))
  refine ⟨klDiv_ne_top hM_P₁ hg,
    klDiv_ne_top hP₁_M (integrable_of_ae_abs_le (measurable_llr P₁ M) hbdd₁), ?_⟩
  have hg' : Integrable (llr M P₁) (Real.toNNReal (1 - γ) • P₁ + Real.toNNReal γ • P₂) := by
    simpa only [M, parametricMixture_eq_nnreal_smul, sub_sub_cancel] using hg
  obtain ⟨h₁, h₂⟩ := integrable_add_measure.mp hg'
  have h_decomp : ∫ x, llr M P₁ x ∂M =
      (1 - γ) * (∫ x, llr M P₁ x ∂P₁) + γ * (∫ x, llr M P₁ x ∂P₂) := by
    change ∫ x, llr M P₁ x ∂(parametricMixture P₁ P₂ (1 - γ)) = _
    rw [parametricMixture_eq_nnreal_smul, sub_sub_cancel, integral_add_measure h₁ h₂]
    simp [NNReal.smul_def, Real.coe_toNNReal _ hlam0, Real.coe_toNNReal _ hγ0.le]
  have h_P₁ := (integral_congr_ae (neg_llr hP₁_M)).symm.trans (integral_neg (llr P₁ M))
  have h_P₂ := (integral_congr_ae (h₂₁.ae_le (neg_llr hP₁_M))).symm.trans (integral_neg (llr P₁ M))
  rw [← toReal_klDiv_of_measure_eq hM_P₁ (by simp), h_P₁,
    ← toReal_klDiv_of_measure_eq hP₁_M (by simp), h_P₂] at h_decomp
  rw [weightedKLDiv₁_def]; change ∫ x, llr P₁ M x ∂P₂ =
    -((1 / γ) * (klDiv M P₁).toReal + ((1 - γ) / γ) * (klDiv P₁ M).toReal)
  have := hγ0.ne'; field_simp; linarith

private lemma klDiv_and_weightedKLDiv₁_pos_of_ae_abs_le {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂) (h₁₂ : P₁ ≪ P₂)
    (h₂₁ : P₂ ≪ P₁) {γ A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr P₁ (parametricMixture P₁ P₂ (1 - γ)) x| ≤ A) :
    0 < (klDiv P₁ (parametricMixture P₁ P₂ (1 - γ))).toReal ∧
      0 < weightedKLDiv₁ P₁ P₂ γ (1 - γ) := by
  let M := parametricMixture P₁ P₂ (1 - γ)
  have : IsProbabilityMeasure M :=
    isProbabilityMeasure_parametricMixture P₁ P₂ (sub_nonneg.mpr hγ1) (by linarith)
  obtain ⟨hkl_M, hkl_P, -⟩ := weightedKLDiv₁_and_integral_of_ae_abs_le h₁₂ h₂₁ hγ0 hγ1 hbdd₁
  have hM_ne : M ≠ P₁ := parametricMixture_ne_left hne (sub_nonneg.mpr hγ1) (by linarith)
  refine ⟨ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hM_ne.symm) hkl_P, ?_⟩
  rw [weightedKLDiv₁_def]; exact add_pos_of_pos_of_nonneg
    (mul_pos (one_div_pos.mpr hγ0) (ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hM_ne) hkl_M))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) hγ0.le) ENNReal.toReal_nonneg)

private lemma minExpectedDrift_le_integral_left {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁)
    {n Tstar : ℕ} (hT1 : 1 ≤ Tstar) (hTn : Tstar < n) (Tsplit : ℕ) {A : ℝ}
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) :
    minExpectedDrift P₁ P₂ n Tstar Tsplit ≤ ∫ x, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x ∂P₁ := by
  rcases le_total Tsplit Tstar with hle | hge
  · rw [minExpectedDrift_of_le P₁ P₂ n hle, leftSplitMeasure_of_le P₁ P₂ hle,
      rightSplitMeasure_of_le P₁ P₂ n hle]
    have ha0 := splitAlpha₁_pos hle hTn; have ha1 := splitAlpha₁_le_one hle hTn
    have := isProbabilityMeasure_parametricMixture P₁ P₂ (sub_nonneg.mpr ha1) (by linarith)
    rw [← toReal_klDiv_of_measure_eq ((absolutelyContinuous_parametricMixture_iff h₁₂ h₂₁
      (sub_nonneg.mpr ha1) (by linarith)).1.2) (by simp)]; exact min_le_left _ _
  · rw [minExpectedDrift_of_ge P₁ P₂ hT1 hTn hge, leftSplitMeasure_of_ge P₁ P₂ hT1 hge,
      rightSplitMeasure_of_ge P₁ P₂ hTn hge]
    rw [leftSplitMeasure_of_ge P₁ P₂ hT1 hge, rightSplitMeasure_of_ge P₁ P₂ hTn hge,
      ← parametricMixture_comm P₁ P₂] at hbdd₂
    have ha0 := splitAlpha₂_pos hT1 hge; have ha1 := splitAlpha₂_le_one hge
    let M := parametricMixture P₂ P₁ (1 - splitAlpha₂ Tstar Tsplit)
    have : IsProbabilityMeasure M :=
      isProbabilityMeasure_parametricMixture P₂ P₁ (sub_nonneg.mpr ha1) (by linarith)
    have hP₂_M := (absolutelyContinuous_parametricMixture_iff h₂₁ h₁₂
      (sub_nonneg.mpr ha1) (by linarith)).1.2
    have hint := (weightedKLDiv₁_and_integral_of_ae_abs_le h₂₁ h₁₂ ha0 ha1
      (ae_abs_llr_swap_le hP₂_M hbdd₂)).2.2
    have hneg := (integral_congr_ae (h₁₂.ae_le (neg_llr hP₂_M))).symm.trans
      (integral_neg (llr P₂ M))
    rw [← parametricMixture_comm P₁ P₂, weightedKLDiv₂_eq_swap]
    exact (min_le_left _ _).trans_eq (by linarith [hint, hneg])

/-- Strict positivity $0 < C$ of `minExpectedDrift` for distinct mutually absolutely continuous
probability measures $P_1 \ne P_2$ when $1 \le T^* < n$ and $|\log(dP_{\mathrm{left}} /
dP_{\mathrm{right}})| \le A$ a.e. under $P_1, P_2$, without assuming finite $D_{\mathrm{KL}}(P_i
\Vert P_j)$. -/
theorem minExpectedDrift_pos_of_ae_abs_llr_le {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂) (h₁₂ : P₁ ≪ P₂)
    (h₂₁ : P₂ ≪ P₁) {n Tstar : ℕ} (hT1 : 1 ≤ Tstar) (hTn : Tstar < n) (Tsplit : ℕ) {A : ℝ}
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) :
    0 < minExpectedDrift P₁ P₂ n Tstar Tsplit := by
  rcases le_total Tsplit Tstar with hle | hge
  · rw [minExpectedDrift_of_le P₁ P₂ n hle, lt_min_iff]
    rw [leftSplitMeasure_of_le P₁ P₂ hle, rightSplitMeasure_of_le P₁ P₂ n hle] at hbdd₁
    exact klDiv_and_weightedKLDiv₁_pos_of_ae_abs_le hne h₁₂ h₂₁
      (splitAlpha₁_pos hle hTn) (splitAlpha₁_le_one hle hTn) hbdd₁
  · rw [minExpectedDrift_of_ge P₁ P₂ hT1 hTn hge, weightedKLDiv₂_eq_swap,
      ← parametricMixture_comm P₁ P₂, lt_min_iff]
    rw [leftSplitMeasure_of_ge P₁ P₂ hT1 hge, rightSplitMeasure_of_ge P₁ P₂ hTn hge,
      ← parametricMixture_comm P₁ P₂] at hbdd₂
    have ha0 := splitAlpha₂_pos hT1 hge; have ha1 := splitAlpha₂_le_one hge
    have : IsProbabilityMeasure (parametricMixture P₂ P₁ (1 - splitAlpha₂ Tstar Tsplit)) :=
      isProbabilityMeasure_parametricMixture P₂ P₁ (sub_nonneg.mpr ha1) (by linarith)
    have hP₂_M := (absolutelyContinuous_parametricMixture_iff h₂₁ h₁₂
      (sub_nonneg.mpr ha1) (by linarith)).1.2
    exact (klDiv_and_weightedKLDiv₁_pos_of_ae_abs_le hne.symm h₂₁ h₁₂ ha0 ha1
      (ae_abs_llr_swap_le hP₂_M hbdd₂)).symm

/-- Upper bound $C \le A$ on `minExpectedDrift` under mutual absolute continuity and
$|\log(dP_{\mathrm{left}} / dP_{\mathrm{right}})| \le A$ a.e. under $P_1$ and $P_2$. -/
theorem minExpectedDrift_le_of_ae_abs_llr_le {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁)
    {n Tstar : ℕ} (hT1 : 1 ≤ Tstar) (hTn : Tstar < n) (Tsplit : ℕ) {A : ℝ}
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) :
    minExpectedDrift P₁ P₂ n Tstar Tsplit ≤ A :=
  (minExpectedDrift_le_integral_left h₁₂ h₂₁ hT1 hTn Tsplit hbdd₂).trans
    (integral_le_of_ae_abs_le (measurable_llr _ _) hbdd₁)
end BoundedLLRDrift

section ObservationBoundedDrift
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {X : ℕ → Ω → α} {P₁ P₂ : Measure α} {n Tstar : ℕ} {μ : Measure Ω}

private lemma ae_obs_of_map_eq {P : Measure α} {f : Ω → α} (hf : Measurable f)
    (hmap : Measure.map f μ = P) {g : α → ℝ} (hg : Measurable g) {A : ℝ}
    (hbdd : ∀ᵐ x ∂P, |g x| ≤ A) : ∀ᵐ ω ∂μ, |g (f ω)| ≤ A := by
  have hs : MeasurableSet {x : α | ¬ |g x| ≤ A} :=
    (measurableSet_le (continuous_abs.measurable.comp hg) measurable_const).compl
  rw [ae_iff]; change μ (f ⁻¹' {x : α | ¬ |g x| ≤ A}) = 0
  rw [← Measure.map_apply hf hs, hmap]; exact ae_iff.mp hbdd

/-- Almost-sure bound $|\log(dP_{\mathrm{left}} / dP_{\mathrm{right}})(X_t)| \le A$ under $\mu$ for
pre-change $t \in \{1, \dots, T^* - 1\}$. -/
theorem ae_abs_llr_split_obs_le_of_lt (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hTn : Tstar ≤ n) (Tsplit : ℕ) {A : ℝ}
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    ∀ᵐ ω ∂μ, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω)| ≤ A :=
  ae_obs_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp ht).1,
    by have := Finset.mem_Ico.mp ht; omega⟩)) (hX.map_eq_left t ht) (measurable_llr _ _) hbdd₁

/-- Almost-sure bound $|\log(dP_{\mathrm{left}} / dP_{\mathrm{right}})(X_t)| \le A$ under $\mu$ for
post-change $t \in \{T^*, \dots, n\}$. -/
theorem ae_abs_llr_split_obs_le_of_ge (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 ≤ Tstar) (Tsplit : ℕ) {A : ℝ}
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∀ᵐ ω ∂μ, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω)| ≤ A :=
  ae_obs_of_map_eq (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp ht; omega,
    (Finset.mem_Icc.mp ht).2⟩)) (hX.map_eq_right t ht) (measurable_llr _ _) hbdd₂

/-- Pre-change expected split log-ratio lower bound $\mathbb{E}[\log(dP_{\mathrm{left}} /
dP_{\mathrm{right}})(X_t)] \ge C$ for $t \in \{1, \dots, T^* - 1\}$. -/
theorem minExpectedDrift_le_integral_llr_split_of_lt_of_ae_abs_le
    (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hTn : Tstar < n) (h₁₂ : P₁ ≪ P₂)
    (h₂₁ : P₂ ≪ P₁) (Tsplit : ℕ) {A : ℝ}
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) {t : ℕ} (ht : t ∈ Finset.Ico 1 Tstar) :
    minExpectedDrift P₁ P₂ n Tstar Tsplit ≤ ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ := by
  have ht' := Finset.mem_Ico.mp ht
  have := hX.isProbabilityMeasure_left (by omega) (by omega)
  have := hX.isProbabilityMeasure_right (by omega) hTn.le
  rw [← integral_map (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨ht'.1, by omega⟩)).aemeasurable
    (measurable_llr _ _).aestronglyMeasurable, hX.map_eq_left t ht]
  exact minExpectedDrift_le_integral_left h₁₂ h₂₁ (by omega) hTn Tsplit hbdd₂

/-- Post-change expected split log-ratio upper bound $\mathbb{E}[\log(dP_{\mathrm{left}} /
dP_{\mathrm{right}})(X_t)] \le -C$ for $t \in \{T^*, \dots, n\}$. -/
theorem integral_llr_split_le_neg_minExpectedDrift_of_ge_of_ae_abs_le
    (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hT1 : 1 < Tstar) (hTn : Tstar < n)
    (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁) (Tsplit : ℕ) {A : ℝ}
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) {t : ℕ} (ht : t ∈ Finset.Icc Tstar n) :
    ∫ ω, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X t ω) ∂μ ≤
      -minExpectedDrift P₁ P₂ n Tstar Tsplit := by
  have ht' := Finset.mem_Icc.mp ht
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  rw [← integral_map (hX.measurable_obs t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩)).aemeasurable
    (measurable_llr _ _).aestronglyMeasurable, hX.map_eq_right t ht]
  rcases le_total Tsplit Tstar with hle | hge
  · rw [minExpectedDrift_of_le P₁ P₂ n hle, leftSplitMeasure_of_le P₁ P₂ hle,
      rightSplitMeasure_of_le P₁ P₂ n hle]
    rw [leftSplitMeasure_of_le P₁ P₂ hle, rightSplitMeasure_of_le P₁ P₂ n hle] at hbdd₁
    rw [(weightedKLDiv₁_and_integral_of_ae_abs_le h₁₂ h₂₁ (splitAlpha₁_pos hle hTn)
      (splitAlpha₁_le_one hle hTn) hbdd₁).2.2]; exact neg_le_neg (min_le_right _ _)
  · rw [minExpectedDrift_of_ge P₁ P₂ hT1.le hTn hge, leftSplitMeasure_of_ge P₁ P₂ hT1.le hge,
      rightSplitMeasure_of_ge P₁ P₂ hTn hge]
    have ha0 := splitAlpha₂_pos hT1.le hge; have ha1 := splitAlpha₂_le_one hge
    let M := parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit)
    have : IsProbabilityMeasure M := isProbabilityMeasure_parametricMixture P₁ P₂ ha0.le ha1
    have hP₂_M := (absolutelyContinuous_parametricMixture_iff h₁₂ h₂₁ ha0.le ha1).2.2
    have h_neg := (integral_congr_ae (neg_llr hP₂_M)).symm.trans (integral_neg (llr P₂ M))
    rw [h_neg, ← toReal_klDiv_of_measure_eq hP₂_M (by simp)]; exact neg_le_neg (min_le_right _ _)
end ObservationBoundedDrift

section ErrorRegionsAndTelescoping

/-- Two-sided error region $\mathcal{R} = \{t \in \{1, \dots, n\} \mid |t - T^*| \ge \alpha\}$. -/
noncomputable def errorRegion (n Tstar : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun t : ℕ ↦ α ≤ |(t : ℝ) - (Tstar : ℝ)|)

/-- Left error index set $\mathcal{R}^- = \{t \in \{1, \dots, n\} \mid t \le T^* - \alpha\}$. -/
noncomputable def leftErrorRegion (n Tstar : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun t : ℕ ↦ (t : ℝ) ≤ (Tstar : ℝ) - α)

/-- Right error index set $\mathcal{R}^+ = \{t \in \{1, \dots, n\} \mid T^* + \alpha \le t\}$. -/
noncomputable def rightErrorRegion (n Tstar : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun t : ℕ ↦ (Tstar : ℝ) + α ≤ (t : ℝ))

/-- Membership characterization of `errorRegion`. -/
@[simp, grind =] theorem mem_errorRegion {n Tstar : ℕ} {α : ℝ} {t : ℕ} :
    t ∈ errorRegion n Tstar α ↔ t ∈ Finset.Icc 1 n ∧ α ≤ |(t : ℝ) - (Tstar : ℝ)| := by
  simp [errorRegion]

/-- Membership characterization of `leftErrorRegion`. -/
@[simp, grind =] theorem mem_leftErrorRegion {n Tstar : ℕ} {α : ℝ} {t : ℕ} :
    t ∈ leftErrorRegion n Tstar α ↔ t ∈ Finset.Icc 1 n ∧ (t : ℝ) ≤ (Tstar : ℝ) - α := by
  simp [leftErrorRegion]

/-- Membership characterization of `rightErrorRegion`. -/
@[simp, grind =] theorem mem_rightErrorRegion {n Tstar : ℕ} {α : ℝ} {t : ℕ} :
    t ∈ rightErrorRegion n Tstar α ↔ t ∈ Finset.Icc 1 n ∧ (Tstar : ℝ) + α ≤ (t : ℝ) := by
  simp [rightErrorRegion]

/-- Decomposition $\mathcal{R} = \mathcal{R}^- \cup \mathcal{R}^+$ into left and right error
regions for all $n, T^* \in \mathbb{N}$ and $\alpha \in \mathbb{R}$. -/
theorem errorRegion_eq_union (n Tstar : ℕ) (α : ℝ) :
    errorRegion n Tstar α = leftErrorRegion n Tstar α ∪ rightErrorRegion n Tstar α := by
  ext t; simp only [mem_errorRegion, Finset.mem_union, mem_leftErrorRegion, mem_rightErrorRegion,
    le_abs]
  exact ⟨fun ⟨ht, h⟩ ↦ h.elim (fun hp ↦ Or.inr ⟨ht, by linarith⟩) fun hn ↦ Or.inl ⟨ht, by linarith⟩,
    fun h ↦ h.elim (fun ⟨ht, hl⟩ ↦ ⟨ht, Or.inr (by linarith)⟩)
      fun ⟨ht, hr⟩ ↦ ⟨ht, Or.inl (by linarith)⟩⟩

variable {Ω α : Type*} [MeasurableSpace α]

private lemma sum_Icc_one_split {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 b, f j = (∑ j ∈ Finset.Icc 1 a, f j) + ∑ j ∈ Finset.Ioc a b, f j := by
  rw [show Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega]
  exact Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Ioc.mp h2; omega)

/-- For $t \le s$, $S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t) -
S_{\mathrm{DR}}^{T_{\mathrm{split}}}(s) = -\sum_{j = t + 1}^{s}
\log(dP_{\mathrm{left}} / dP_{\mathrm{right}})(X_j)$. -/
theorem drCusumStat_sub_of_le (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ)
    {t s : ℕ} (hts : t ≤ s) (ω : Ω) :
    drCusumStat P₁ P₂ X n Tstar Tsplit t ω - drCusumStat P₁ P₂ X n Tstar Tsplit s ω =
      -∑ j ∈ Finset.Ioc t s, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) := by
  rw [drCusumStat_def, drCusumStat_def, sum_Icc_one_split hts]; ring

/-- For $s \le t$, $S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t) -
S_{\mathrm{DR}}^{T_{\mathrm{split}}}(s) = \sum_{j = s + 1}^{t}
\log(dP_{\mathrm{left}} / dP_{\mathrm{right}})(X_j)$. -/
theorem drCusumStat_sub_of_ge (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ)
    {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    drCusumStat P₁ P₂ X n Tstar Tsplit t ω - drCusumStat P₁ P₂ X n Tstar Tsplit s ω =
      ∑ j ∈ Finset.Ioc s t, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) := by
  rw [drCusumStat_def, drCusumStat_def, sum_Icc_one_split hst]; ring

/-- Left-excursion telescoping relative to $T^* - 1$ for $t \le T^* - 1$. -/
theorem drCusumStat_sub_pred_of_le (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ)
    {t : ℕ} (ht : t ≤ Tstar - 1) (ω : Ω) :
    drCusumStat P₁ P₂ X n Tstar Tsplit t ω - drCusumStat P₁ P₂ X n Tstar Tsplit (Tstar - 1) ω =
      -∑ j ∈ Finset.Ioc t (Tstar - 1), llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) :=
  drCusumStat_sub_of_le P₁ P₂ X n Tstar Tsplit ht ω

/-- Right-excursion telescoping relative to $T^* - 1$ when $1 \le T^*$ and $T^* - 1 \le t$. -/
theorem drCusumStat_sub_pred_of_ge (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n : ℕ) {Tstar : ℕ}
    (hT1 : 1 ≤ Tstar) (Tsplit : ℕ) {t : ℕ} (ht : Tstar - 1 ≤ t) (ω : Ω) :
    drCusumStat P₁ P₂ X n Tstar Tsplit t ω - drCusumStat P₁ P₂ X n Tstar Tsplit (Tstar - 1) ω =
      ∑ j ∈ Finset.Icc Tstar t, llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) := by
  rw [drCusumStat_sub_of_ge P₁ P₂ X n Tstar Tsplit ht ω]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

/-- If $\hat{T}$ maximizes $S_{\mathrm{DR}}^{T_{\mathrm{split}}}$ over $\{1, \dots, n\}$ and
$1 < T^* \le n$, then every $\omega$ with $|\hat{T}(\omega) - T^*| \ge \alpha$ satisfies
$S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t) - S_{\mathrm{DR}}^{T_{\mathrm{split}}}(T^* - 1) \ge 0$ at
some $t \in \mathcal{R}^-$ or $t \in \mathcal{R}^+$. -/
theorem error_event_subset_left_union_right_of_isDRCusumMaximizer {P₁ P₂ : Measure α}
    {X : ℕ → Ω → α} {n Tstar Tsplit : ℕ} {That : Ω → ℕ}
    (hmax : IsDRCusumMaximizer P₁ P₂ X n Tstar Tsplit That) (hT1 : 1 < Tstar) (hTn : Tstar ≤ n)
    (α : ℝ) :
    {ω : Ω | α ≤ |(That ω : ℝ) - (Tstar : ℝ)|} ⊆
      {ω : Ω | ∃ t ∈ leftErrorRegion n Tstar α,
        0 ≤ drCusumStat P₁ P₂ X n Tstar Tsplit t ω -
          drCusumStat P₁ P₂ X n Tstar Tsplit (Tstar - 1) ω} ∪
      {ω : Ω | ∃ t ∈ rightErrorRegion n Tstar α,
        0 ≤ drCusumStat P₁ P₂ X n Tstar Tsplit t ω -
          drCusumStat P₁ P₂ X n Tstar Tsplit (Tstar - 1) ω} := by
  intro ω hω
  obtain ⟨hmem_Icc, hle_max⟩ := (isDRCusumMaximizer_iff P₁ P₂ X n Tstar Tsplit That).mp hmax ω
  have hmem_err := (errorRegion_eq_union n Tstar α) ▸ mem_errorRegion.mpr ⟨hmem_Icc, hω⟩
  have hdiff := sub_nonneg.mpr (hle_max (Tstar - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  exact (Finset.mem_union.mp hmem_err).elim (fun hl ↦ Or.inl ⟨That ω, hl, hdiff⟩)
    fun hr ↦ Or.inr ⟨That ω, hr, hdiff⟩
end ErrorRegionsAndTelescoping

section AccuracyGuarantees
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {X : ℕ → Ω → α} {P₁ P₂ : Measure α} {n Tstar : ℕ} {μ : Measure Ω}

private lemma probReal_compl_eq {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {s : Set E} (hs : MeasurableSet s) : ν.real sᶜ = 1 - ν.real s := by
  rw [measureReal_def, measure_compl hs (measure_ne_top ν s),
    ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ s)) (measure_ne_top ν Set.univ),
    measure_univ, ENNReal.toReal_one, measureReal_def]

private lemma two_lt_log_div_three_mul {c β : ℝ} (hc : 32 ≤ c) (hβ0 : 0 < β) (hβ1 : β < 1) :
    2 < Real.log (c / (3 * β)) := by
  have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hdiv : c / 3 < c / (3 * β) :=
    div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1])

private lemma isAlphaBetaAccurate_of_range_tail_bound (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁) (Tsplit : ℕ)
    {A r bL bR β : ℝ} (hr1 : 1 ≤ r)
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    {That : Ω → ℕ} (hmax : IsDRCusumMaximizer P₁ P₂ X n Tstar Tsplit That) (hsum : bL + bR ≤ β)
    (hB : ∀ {m : ℕ} {Z : ℕ → Ω → ℝ} {s b : ℝ}, ((s = r - 1 ∧ b = bL) ∨ (s = r ∧ b = bR)) →
      iIndepFun (fun i : Fin m ↦ Z i.1) μ → (∀ i < m, AEMeasurable (Z i) μ) →
      (∀ i < m, ∀ᵐ ω ∂μ, |Z i ω| ≤ A) →
      (∀ i < m, ∫ ω, Z i ω ∂μ ≤ -minExpectedDrift P₁ P₂ n Tstar Tsplit) →
      μ.real {ω : Ω | ∃ k ≤ m, s ≤ (k : ℝ) ∧ 0 ≤ ∑ i ∈ Finset.range k, Z i ω} ≤ b) :
    IsAlphaBetaAccurate μ That Tstar r β := by
  have := hX.isProbabilityMeasure
  let D t ω :=
    drCusumStat P₁ P₂ X n Tstar Tsplit t ω - drCusumStat P₁ P₂ X n Tstar Tsplit (Tstar - 1) ω
  let EL : Set Ω := {ω | ∃ t ∈ leftErrorRegion n Tstar r, 0 ≤ D t ω}
  let ER : Set Ω := {ω | ∃ t ∈ rightErrorRegion n Tstar r, 0 ≤ D t ω}
  let ZL i ω := -llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
    (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X (Tstar - 1 - i) ω)
  have hembL : Function.Injective (fun i : Fin (Tstar - 1) ↦
      (⟨Tstar - 1 - i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : Finset.Icc 1 n)) :=
    fun _ _ h ↦ Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega)
  have hsubL : EL ⊆ {ω | ∃ k ≤ Tstar - 1, r - 1 ≤ (k : ℝ) ∧ 0 ≤ ∑ i ∈ Finset.range k, ZL i ω} := by
    rintro ω ⟨t, ht_mem, hnonneg⟩; obtain ⟨_, ht_le⟩ := mem_leftErrorRegion.mp ht_mem
    have ht_pred : t ≤ Tstar - 1 := by
      exact_mod_cast (show (t : ℝ) ≤ ((Tstar - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hT1.le, Nat.cast_one]; linarith)
    refine ⟨Tstar - 1 - t, Nat.sub_le _ _,
      by rw [Nat.cast_sub ht_pred, Nat.cast_sub hT1.le, Nat.cast_one]; linarith, ?_⟩
    dsimp only [D] at hnonneg
    rw [drCusumStat_sub_pred_of_le P₁ P₂ X n Tstar Tsplit ht_pred ω,
      ← Finset.sum_neg_distrib] at hnonneg
    exact hnonneg.trans_eq <| Finset.sum_nbij (Tstar - 1 - ·)
      (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hj; omega))
      (fun _ h₁ _ h₂ h ↦ by
        dsimp only at h; have := Finset.mem_Ioc.mp h₁; have := Finset.mem_Ioc.mp h₂; omega)
      (fun i hi ↦ ⟨Tstar - 1 - i, Finset.mem_Ioc.mpr ⟨by have := Finset.mem_range.mp hi; omega,
        Nat.sub_le _ _⟩, by dsimp only; have := Finset.mem_range.mp hi; omega⟩)
      (fun j hj ↦ by dsimp only [ZL]; rw [show Tstar - 1 - (Tstar - 1 - j) = j by
        have := Finset.mem_Ioc.mp hj; omega])
  have hL : μ.real EL ≤ bL := (measureReal_mono hsubL (measure_ne_top μ _)).trans <|
    hB (Or.inl ⟨rfl, rfl⟩) ((hX.indep_obs.precomp hembL).comp _ (fun _ ↦ (measurable_llr _ _).neg))
      (fun _ hi ↦ ((measurable_llr _ _).neg.comp
        (hX.measurable_obs _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).aemeasurable)
      (fun i hi ↦ by
        filter_upwards [ae_abs_llr_split_obs_le_of_lt hX hTn.le Tsplit hbdd₁
          (t := Tstar - 1 - i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)] with ω hω
        simpa only [ZL, abs_neg] using hω)
      (fun _ hi ↦ by
        dsimp only [ZL]; rw [integral_neg, neg_le_neg_iff]
        exact minExpectedDrift_le_integral_llr_split_of_lt_of_ae_abs_le hX hTn h₁₂ h₂₁ Tsplit
          hbdd₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  let ZR i ω := llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
    (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X (Tstar + i) ω)
  have hembR : Function.Injective (fun i : Fin (n - Tstar + 1) ↦
      (⟨Tstar + i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : Finset.Icc 1 n)) :=
    fun _ _ h ↦ Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega)
  have hsubR : ER ⊆ {ω | ∃ k ≤ n - Tstar + 1, r ≤ (k : ℝ) ∧ 0 ≤ ∑ i ∈ Finset.range k, ZR i ω} := by
    rintro ω ⟨t, ht_mem, hnonneg⟩; obtain ⟨ht_Icc, ht_ge⟩ := mem_rightErrorRegion.mp ht_mem
    have htn := (Finset.mem_Icc.mp ht_Icc).2
    have ht_Tstar : Tstar ≤ t := by exact_mod_cast (by linarith : (Tstar : ℝ) ≤ (t : ℝ))
    refine ⟨t - Tstar + 1, by omega,
      by rw [Nat.cast_add, Nat.cast_sub ht_Tstar, Nat.cast_one]; linarith, ?_⟩
    dsimp only [D] at hnonneg
    rw [drCusumStat_sub_pred_of_ge P₁ P₂ X n hT1.le Tsplit (by omega) ω] at hnonneg
    exact hnonneg.trans_eq <| Finset.sum_nbij (· - Tstar)
      (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ h₁ _ h₂ h ↦ by
        dsimp only at h; have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun i hi ↦ ⟨Tstar + i, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
        by have := Finset.mem_range.mp hi; omega⟩, Nat.add_sub_cancel_left _ _⟩)
      (fun j hj ↦ by dsimp only [ZR]; rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hj).1])
  have hR : μ.real ER ≤ bR := (measureReal_mono hsubR (measure_ne_top μ _)).trans <|
    hB (Or.inr ⟨rfl, rfl⟩) ((hX.indep_obs.precomp hembR).comp _ (fun _ ↦ measurable_llr _ _))
      (fun _ hi ↦ ((measurable_llr _ _).comp
        (hX.measurable_obs _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).aemeasurable)
      (fun _ hi ↦ ae_abs_llr_split_obs_le_of_ge hX hT1.le Tsplit hbdd₂
        (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩))
      (fun _ hi ↦ integral_llr_split_le_neg_minExpectedDrift_of_ge_of_ae_abs_le hX hT1 hTn h₁₂ h₂₁
        Tsplit hbdd₁ (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩))
  have hbi : ∀ S : Finset ℕ, (∀ t ∈ S, t ≤ n) → MeasurableSet {ω : Ω | ∃ t ∈ S, 0 ≤ D t ω} :=
    fun S hS ↦ by
      rw [show {ω : Ω | ∃ t ∈ S, 0 ≤ D t ω} = ⋃ t ∈ S, {ω : Ω | 0 ≤ D t ω} by ext ω; simp]
      exact Finset.measurableSet_biUnion _ fun t ht ↦ measurableSet_le measurable_const
        ((measurable_drCusumStat P₁ P₂ hX.measurable_obs Tstar Tsplit (hS t ht)).sub
          (measurable_drCusumStat P₁ P₂ hX.measurable_obs Tstar Tsplit (by omega)))
  have hE_meas : MeasurableSet (EL ∪ ER) := MeasurableSet.union
    (hbi (leftErrorRegion n Tstar r) fun _ ht ↦
      (Finset.mem_Icc.mp (mem_leftErrorRegion.mp ht).1).2)
    (hbi (rightErrorRegion n Tstar r) fun _ ht ↦
      (Finset.mem_Icc.mp (mem_rightErrorRegion.mp ht).1).2)
  have hle_union := (measureReal_union_le EL ER).trans (by linarith [hL, hR, hsum] : _ ≤ β)
  have hsub_bad := error_event_subset_left_union_right_of_isDRCusumMaximizer hmax hT1 hTn.le r
  rw [isAlphaBetaAccurate_iff]; refine (by linarith [hle_union] : 1 - β ≤ _).trans <|
    (probReal_compl_eq μ hE_meas).symm.trans_le (measureReal_mono (fun ω hωE ↦ ?_)
      (measure_ne_top μ _))
  by_contra hnot; simp only [Set.mem_ofPred_eq, not_lt] at hnot; exact hωE (hsub_bad hnot)

/-- Every maximizer $\hat{T}$ of $S_{\mathrm{DR}}^{T_{\mathrm{split}}}$ over $\{1, \dots, n\}$ is
$(\alpha, \beta)$-accurate for $T^*$ at radius $\alpha = (2 A^2 / C^2) \log(32 / (3 \beta))$ when
$1 < T^* < n$, $P_1 \ne P_2$ are mutually absolutely continuous,
$|\log(dP_{\mathrm{left}} / dP_{\mathrm{right}})| \le A$ a.e. under $P_1, P_2$, and
$0 < \beta < 1$. -/
theorem isAlphaBetaAccurate_of_isDRCusumMaximizer (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (hne : P₁ ≠ P₂) (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁)
    (Tsplit : ℕ) {A : ℝ}
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    {That : Ω → ℕ} (hmax : IsDRCusumMaximizer P₁ P₂ X n Tstar Tsplit That)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsAlphaBetaAccurate μ That Tstar
      (accuracyRadius A (minExpectedDrift P₁ P₂ n Tstar Tsplit) β) β := by
  have := hX.isProbabilityMeasure
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  let C := minExpectedDrift P₁ P₂ n Tstar Tsplit; let r := accuracyRadius A C β
  have hC_pos : 0 < C := minExpectedDrift_pos_of_ae_abs_llr_le hne h₁₂ h₂₁ hT1.le hTn Tsplit
    hbdd₁ hbdd₂
  have hC_le_A : C ≤ A := minExpectedDrift_le_of_ae_abs_llr_le h₁₂ h₂₁ hT1.le hTn Tsplit
    hbdd₁ hbdd₂
  have hA_pos : 0 < A := hC_pos.trans_le hC_le_A
  have hC_sq_le := pow_le_pow_left₀ hC_pos.le hC_le_A 2
  have hratio_ge : 2 ≤ 2 * A ^ 2 / C ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hC_pos)]; linarith
  have hr_gt : 4 < r := by
    dsimp only [r]; rw [accuracyRadius_def]
    nlinarith [two_lt_log_div_three_mul (le_rfl : (32 : ℝ) ≤ 32) hβ0 hβ1]
  have hexp_r : Real.exp (-r * C ^ 2 / (2 * A ^ 2)) = 3 * β / 32 := by
    have hsimp : -r * C ^ 2 / (2 * A ^ 2) = -Real.log (32 / (3 * β)) := by
      dsimp only [r]; rw [accuracyRadius_def]; have := hA_pos.ne'; have := hC_pos.ne'; field_simp
    rw [hsimp, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hexp_shift : Real.exp (-(r - 1) * C ^ 2 / (2 * A ^ 2)) ≤ 3 * (3 * β / 32) := by
    rw [show -(r - 1) * C ^ 2 / (2 * A ^ 2) =
        C ^ 2 / (2 * A ^ 2) + (-r * C ^ 2 / (2 * A ^ 2)) by ring, Real.exp_add, hexp_r]
    have hle1 : C ^ 2 / (2 * A ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hC_sq_le, sq_nonneg A]
    exact mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr hle1).trans Real.exp_one_lt_three.le) (by positivity)
  refine isAlphaBetaAccurate_of_range_tail_bound hX hT1 hTn h₁₂ h₂₁ Tsplit (by linarith)
    hbdd₁ hbdd₂ hmax (bL := 3 * (3 * β / 32)) (bR := 3 * β / 32) (by linarith) ?_
  rintro m Z s b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hind hmeas hbdd hdrift
  · exact (measureReal_exists_sum_range_nonneg_le_exp_of_le hind hmeas hA_pos hC_pos (r - 1)
      hbdd hdrift).trans hexp_shift
  · exact (measureReal_exists_sum_range_nonneg_le_exp_of_le hind hmeas hA_pos hC_pos r
      hbdd hdrift).trans_eq hexp_r

/-- The canonical unsupervised DR-CUSUM estimator `drCusumEstimator` is $(\alpha, \beta)$-accurate
for $T^*$ at the exact radius $\alpha = (2 A^2 / C^2) \log(32 / (3 \beta))$ for every
$\beta \in (0, 1)$ and $T_{\mathrm{split}} \in \mathbb{N}$. -/
theorem drCusumEstimator_isAlphaBetaAccurate (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ)
    (hT1 : 1 < Tstar) (hTn : Tstar < n) (hne : P₁ ≠ P₂) (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁)
    (Tsplit : ℕ) {A : ℝ}
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsAlphaBetaAccurate μ (drCusumEstimator P₁ P₂ X n Tstar Tsplit) Tstar
      (accuracyRadius A (minExpectedDrift P₁ P₂ n Tstar Tsplit) β) β :=
  isAlphaBetaAccurate_of_isDRCusumMaximizer hX hT1 hTn hne h₁₂ h₂₁ Tsplit hbdd₁ hbdd₂
    (drCusumEstimator_isDRCusumMaximizer P₁ P₂ X (by omega) Tstar Tsplit) hβ0 hβ1

/-- Ottaviani-Hoeffding dyadic-peeling $(\alpha, \beta)$-accuracy guarantee for `drCusumEstimator`
proved via `dyadic_peeling_tail_bound_abs` at radius $(16 A^2 / C^2) \log(64 / (3 \beta))$. -/
theorem drCusumEstimator_isAlphaBetaAccurate_ottaviani_peeling
    (hX : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hT1 : 1 < Tstar) (hTn : Tstar < n)
    (hne : P₁ ≠ P₂) (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁) (Tsplit : ℕ) {A : ℝ}
    (hbdd₁ : ∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    (hbdd₂ : ∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsAlphaBetaAccurate μ (drCusumEstimator P₁ P₂ X n Tstar Tsplit) Tstar
      ((16 * A ^ 2 / (minExpectedDrift P₁ P₂ n Tstar Tsplit) ^ 2) *
        Real.log (64 / (3 * β))) β := by
  have := hX.isProbabilityMeasure
  have := hX.isProbabilityMeasure_left hT1 (by omega)
  have := hX.isProbabilityMeasure_right hT1.le hTn.le
  let C := minExpectedDrift P₁ P₂ n Tstar Tsplit
  let r := (16 * A ^ 2 / C ^ 2) * Real.log (64 / (3 * β))
  have hC_pos : 0 < C := minExpectedDrift_pos_of_ae_abs_llr_le hne h₁₂ h₂₁ hT1.le hTn Tsplit
    hbdd₁ hbdd₂
  have hC_le_A : C ≤ A := minExpectedDrift_le_of_ae_abs_llr_le h₁₂ h₂₁ hT1.le hTn Tsplit
    hbdd₁ hbdd₂
  have hA_pos : 0 < A := hC_pos.trans_le hC_le_A
  have hC_sq_le := pow_le_pow_left₀ hC_pos.le hC_le_A 2
  have hratio_ge : 16 ≤ 16 * A ^ 2 / C ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hC_pos)]; linarith
  have hr_gt : 32 < r := by
    dsimp only [r]; nlinarith [two_lt_log_div_three_mul (by norm_num : (32 : ℝ) ≤ 64) hβ0 hβ1]
  have hexp_r : Real.exp (-r * C ^ 2 / (16 * A ^ 2)) = 3 * β / 64 := by
    have hsimp : -r * C ^ 2 / (16 * A ^ 2) = -Real.log (64 / (3 * β)) := by
      dsimp only [r]; have := hA_pos.ne'; have := hC_pos.ne'; field_simp
    rw [hsimp, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hexp_shift : Real.exp (-(r - 1) * C ^ 2 / (16 * A ^ 2)) ≤ 3 * β / 32 := by
    have hle_half : C ^ 2 / (16 * A ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hC_sq_le, sq_nonneg A]
    have hexp_le := Real.exp_le_exp.mpr hle_half
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hexp2_le : Real.exp (C ^ 2 / (16 * A ^ 2)) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_three]
    rw [show -(r - 1) * C ^ 2 / (16 * A ^ 2) =
        C ^ 2 / (16 * A ^ 2) + (-r * C ^ 2 / (16 * A ^ 2)) by ring, Real.exp_add, hexp_r]
    exact (mul_le_mul_of_nonneg_right hexp2_le (by positivity)).trans_eq (by ring)
  refine isAlphaBetaAccurate_of_range_tail_bound hX hT1 hTn h₁₂ h₂₁ Tsplit (by linarith)
    hbdd₁ hbdd₂ (drCusumEstimator_isDRCusumMaximizer P₁ P₂ X (by omega) Tstar Tsplit)
    (bL := β / 2) (bR := β / 4) (by linarith) ?_
  rintro m Z s b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hind hmeas hbdd hdrift
  · exact (dyadic_peeling_tail_bound_abs hind hmeas hA_pos hC_pos (by linarith) hbdd hdrift
      (hexp_shift.trans (by linarith))).trans (by linarith [hexp_shift])
  · exact (dyadic_peeling_tail_bound_abs hind hmeas hA_pos hC_pos (by linarith) hbdd hdrift
      (by linarith [hexp_r])).trans (by linarith [hexp_r])
end AccuracyGuarantees

section AccuracyRadiusMonotonicity

/-- For $A > 0$, $C > 0$, and $\beta \in (0, 1)$, `accuracyRadius A C β` is strictly positive. -/
theorem accuracyRadius_pos {A C β : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < accuracyRadius A C β := by
  rw [accuracyRadius_def]
  exact mul_pos (div_pos (mul_pos zero_lt_two (sq_pos_of_pos hA)) (sq_pos_of_pos hC))
    (Real.log_pos (by rw [one_lt_div (by positivity)]; linarith))

/-- For fixed $A > 0$ and $\beta \in (0, 1)$, `accuracyRadius A C β` is strictly antitone on
$(0, \infty)$: larger divergence drift $C$ yields strictly smaller error radius $\alpha$. -/
theorem accuracyRadius_strictAntiOn_drift {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (fun C ↦ accuracyRadius A C β) (Set.Ioi 0) := by
  intro C₁ hC₁ C₂ _ hlt
  rw [Set.mem_Ioi] at hC₁; dsimp only; rw [accuracyRadius_def, accuracyRadius_def]
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_left (mul_pos zero_lt_two (sq_pos_of_pos hA)) (sq_pos_of_pos hC₁)
      (pow_lt_pow_left₀ hlt hC₁.le (by norm_num)))
    (Real.log_pos (by rw [one_lt_div (by positivity)]; linarith))
end AccuracyRadiusMonotonicity

section IntendedDomainNonVacuity

/-- Concrete non-degenerate Bernoulli product-space change-point model ($P_1 = \mathrm{Ber}(1/4)$,
$P_2 = \mathrm{Ber}(3/4)$, $n = 1500$, $T^* = 1000$, $T_{\mathrm{split}} = 500 \ne T^*$,
$A = \log 2$, $\beta = 1 / 2$) simultaneously satisfying every hypothesis of
`drCusumEstimator_isAlphaBetaAccurate` and achieving $0 < \alpha < \min(T^*, n - T^*)$ so that
$(T^* - \alpha, T^* + \alpha)$ is a strictly proper sub-interval of $[1, n]$. -/
theorem exists_intended_domain_drCusum_accuracy :
    let P₁ : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num⟩
    let P₂ : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num⟩
    let n : ℕ := 1500; let Tstar : ℕ := 1000; let Tsplit : ℕ := 500
    let A : ℝ := Real.log 2; let β : ℝ := 1 / 2
    let r : ℝ := accuracyRadius A (minExpectedDrift P₁ P₂ n Tstar Tsplit) β
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → Bool),
      HasSingleChangePoint X P₁ P₂ n Tstar μ ∧
      1 < Tstar ∧ Tstar < n ∧ Tsplit ≠ Tstar ∧ P₁ ≠ P₂ ∧ P₁ ≪ P₂ ∧ P₂ ≪ P₁ ∧
      (∀ᵐ x ∂P₁, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) ∧
      (∀ᵐ x ∂P₂, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
        (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A) ∧
      0 < β ∧ β < 1 ∧ IsAlphaBetaAccurate μ (drCusumEstimator P₁ P₂ X n Tstar Tsplit) Tstar r β ∧
      0 < r ∧ r < min (Tstar : ℝ) ((n : ℝ) - (Tstar : ℝ)) := by
  intro P₁ P₂ n Tstar Tsplit A β r
  have : IsProbabilityMeasure P₁ := by dsimp only [P₁]; infer_instance
  have : IsProbabilityMeasure P₂ := by dsimp only [P₂]; infer_instance
  have hP₁_t : P₁.real {true} = 1 / 4 := by dsimp only [P₁]; simp
  have hP₂_t : P₂.real {true} = 3 / 4 := by dsimp only [P₂]; simp
  have hfc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  have hP₁_f : P₁.real {false} = 3 / 4 := by
    rw [hfc, probReal_compl_eq P₁ (measurableSet_singleton true), hP₁_t]; norm_num
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have hv := congrArg (fun m : Measure Bool ↦ m.real {true}) h; linarith [hP₁_t, hP₂_t]
  have hfin₁₂ : klDiv P₁ P₂ ≠ ∞ := binaryKL_def _ _ ▸
    binaryKL_ne_top_of_pos_of_lt_one ⟨1 / 4, by norm_num⟩ (by norm_num) (by norm_num)
  have hfin₂₁ : klDiv P₂ P₁ ≠ ∞ := binaryKL_def _ _ ▸
    binaryKL_ne_top_of_pos_of_lt_one ⟨3 / 4, by norm_num⟩ (by norm_num) (by norm_num)
  have hac₁₂ := (klDiv_ne_top_iff.mp hfin₁₂).1; have hac₂₁ := (klDiv_ne_top_iff.mp hfin₂₁).1
  have hα₁ : splitAlpha₁ n Tstar Tsplit = 1 / 2 := by
    rw [splitAlpha₁_def]; dsimp only [n, Tstar, Tsplit]; norm_num
  have hone_sub : 1 - splitAlpha₁ n Tstar Tsplit = 1 / 2 := by rw [hα₁]; norm_num
  let M : Measure Bool := parametricMixture P₁ P₂ (1 / 2)
  have : IsProbabilityMeasure M :=
    isProbabilityMeasure_parametricMixture P₁ P₂ (by norm_num) (by norm_num)
  have hM_t : M.real {true} = 1 / 2 := by
    simp only [M, measureReal_def, parametricMixture_def, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₂ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    change (1 / 2 : ℝ) * P₁.real {true} + (1 - 1 / 2) * P₂.real {true} = 1 / 2
    rw [hP₁_t, hP₂_t]; norm_num
  have hM_f : M.real {false} = 1 / 2 := by
    rw [hfc, probReal_compl_eq M (measurableSet_singleton true), hM_t]; norm_num
  have hM_ne : ∀ x : Bool, M {x} ≠ 0 := fun x h0 ↦ by
    have hx : M.real {x} = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    cases x <;> linarith [hM_f, hM_t]
  have hllr_all : ∀ x : Bool, |llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x| ≤ A := fun x ↦ by
    rw [leftSplitMeasure_of_le P₁ P₂ (by omega), rightSplitMeasure_of_le P₁ P₂ n (by omega),
      hone_sub]; change |llr P₁ M x| ≤ Real.log 2
    rw [Measure.llr_eq_log_real_div_real_singleton P₁ M x (hM_ne x) (measure_ne_top M {x})]
    cases x
    · rw [hP₁_f, hM_f, show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num,
        abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · rw [hP₁_t, hM_t, show (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ by norm_num, Real.log_inv, abs_neg,
        abs_of_nonneg (Real.log_nonneg (by norm_num))]
  have hbdd₁ := (Filter.Eventually.of_forall hllr_all : ∀ᵐ x ∂P₁, _)
  have hbdd₂ := (Filter.Eventually.of_forall hllr_all : ∀ᵐ x ∂P₂, _)
  have hpinsker : ∀ (μ₁ μ₂ : Measure Bool) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      klDiv μ₁ μ₂ ≠ ∞ → 2 * (μ₁.real {true} - μ₂.real {true}) ^ 2 ≤ (klDiv μ₁ μ₂).toReal :=
    fun μ₁ μ₂ _ _ hfin ↦ by
      have h := ENNReal.toReal_mono hfin ((ofReal_two_mul_sq_sub_le_binaryKL _ _).trans
        (binaryKL_measureReal_le_klDiv μ₁ μ₂ (measurableSet_singleton true)))
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hp₁ := hpinsker P₁ M
    (klDiv_parametricMixture_right_first_ne_top hfin₁₂ (by norm_num) (by norm_num))
  have hp₂ := hpinsker M P₁
    (klDiv_parametricMixture_left_first_ne_top hfin₂₁ (by norm_num) (by norm_num))
  rw [hP₁_t, hM_t] at hp₁ hp₂
  have hC_ge : (1 / 8 : ℝ) ≤ minExpectedDrift P₁ P₂ n Tstar Tsplit := by
    rw [minExpectedDrift_of_le P₁ P₂ n (by omega), hone_sub, hα₁]; refine le_min (by linarith) ?_
    rw [weightedKLDiv₁_def]; change (1 / 8 : ℝ) ≤ (1 / (1 / 2)) * (klDiv M P₁).toReal +
      ((1 - 1 / 2) / (1 / 2)) * (klDiv P₁ M).toReal; linarith
  have hr_lt : r < 256 := by
    dsimp only [r, A, β]; rw [accuracyRadius_def]
    have hA_sq : 2 * (Real.log 2) ^ 2 < 1 := by
      nlinarith [Real.log_two_lt_d9, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hC_sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hC_ge 2
    have hdiv_lt : 2 * (Real.log 2) ^ 2 / (minExpectedDrift P₁ P₂ n Tstar Tsplit) ^ 2 < 64 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hlog64 : Real.log (32 / (3 * (1 / 2))) < 4 := by
      rw [show (32 / (3 * (1 / 2)) : ℝ) = 64 / 3 by norm_num, ← Real.log_exp 4]
      refine Real.log_lt_log (by positivity) ?_
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      linarith [pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1)
        (by norm_num) (by norm_num : 4 ≠ 0), show (64 / 3 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 32 / (3 * (1 / 2))),
      div_nonneg (by positivity : (0 : ℝ) ≤ 2 * (Real.log 2) ^ 2)
        (sq_nonneg (minExpectedDrift P₁ P₂ n Tstar Tsplit))]
  have hcp := hasSingleChangePoint_pi P₁ P₂ false (n := n) (Tstar := Tstar) (by omega) (by omega)
  have hmin : min (Tstar : ℝ) ((n : ℝ) - (Tstar : ℝ)) = 500 := by dsimp only [n, Tstar]; norm_num
  exact ⟨Finset.Icc 1 n → Bool, inferInstance,
    Measure.pi fun i : Finset.Icc 1 n ↦ if i.1 < Tstar then P₁ else P₂,
    fun t ω ↦ if ht : t ∈ Finset.Icc 1 n then ω ⟨t, ht⟩ else false,
    hcp, by omega, by omega, by omega, hne, hac₁₂, hac₂₁, hbdd₁, hbdd₂, by norm_num, by norm_num,
    drCusumEstimator_isAlphaBetaAccurate hcp (by omega) (by omega) hne hac₁₂ hac₂₁ Tsplit
      hbdd₁ hbdd₂ (by norm_num) (by norm_num),
    accuracyRadius_pos (Real.log_pos (by norm_num)) (by linarith) (by norm_num) (by norm_num),
    by linarith⟩
end IntendedDomainNonVacuity
end Papers.arxiv_2201_11678

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Prajakta Bedekar, Nora
   Pisanic, Yukari C. Manabe, David L. Thomas, Christopher D. Heaney, Anthony J. Kearsley,
   "Optimal Decision Theory for Diagnostic Testing: Minimizing Indeterminate Classes with
   Applications to Saliva-Based SARS-CoV-2 Antibody Assays", arXiv:2202.00494 (v1),
   https://arxiv.org/abs/2202.00494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00494.Defs

/-!
# Unconstrained Binary Classification Optimality and Accuracy Identities

Formalizes the foundational identities linking error rates, conditional average accuracy,
local accuracy, and the optimality of $(D_P^\star, D_N^\star)$ for binary classification without
hold-outs.

## Main declarations

- `tieLocus_weighted_measure_eq`: on $\mathcal{Z}_{1/2}$, $p\mu_P(\mathcal{Z}_{1/2}) =
  (1-p)\mu_N(\mathcal{Z}_{1/2})$.
- `condErrorRate_eq_totalErrorRate_of_no_holdout`, `avgAccuracy_eq_div`,
  `meetsAccuracyTarget_iff_avgAccuracy_eq`: identities connecting $\mathcal{E}$, $\mathcal{E}_r$,
  $\mathcal{L}$, and the target constraint.
- `ae_half_le_optLocalAccuracy`, `localAccuracy_le_optLocalAccuracy`,
  `localAccuracy_optBinary_eq`, `optLocalAccuracy_eq_half_of_mem_tieLocus`,
  `optLocalAccuracy_eq_half_iff`: pointwise and $\mu_Q$-a.e. bounds on local accuracy.
- `integral_localAccuracy_mul_mixtureDensity`, `integral_optLocalAccuracy_mul_mixtureDensity_le`:
  representation of correct-classification probability via local accuracy.
- `optBinary_minimizes_totalErrorRate`, `optBinary_maximizes_avgAccuracy`,
  `optBinary_avgAccuracy_eq_integral`, `optBinary_avgAccuracy_ge_half`,
  `optBinary_avgAccuracy_eq_of_isBinaryTieSplit`, `optBinary_totalErrorRate_eq_of_isBinaryTieSplit`:
  optimality of $(D_P^\star, D_N^\star)$, tie-split invariance, and the $1/2$ lower bound.

## Source correspondence

Formalizes Section 1 (footnote at line 111), Section 3 (, footnotes at lines
178 and 185, Eqs. `\eqref{eq:notnormederror}`–`\eqref{eq:constraint}` and line 207), and Appendix A
(`Lemma 1` line 504: $Z(\mathbf{r}, D_P, D_N) \le Z^\star(\mathbf{r})$) of
`antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`).

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2202_00494

section PointwiseBounds

variable {Ω : Type*}

private lemma localAccuracy_le_optLocalAccuracy_at {P N : Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (DP DN : Set Ω) {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) :
    localAccuracy P N p DP DN r ≤ optLocalAccuracy P N p r := by
  have hQ : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  rw [optLocalAccuracy_apply]
  by_cases hrP : r ∈ DP
  · rw [localAccuracy_apply_pos hrP]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hQ
  · by_cases hrN : r ∈ DN
    · rw [localAccuracy_apply_neg hrP hrN]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hQ
    · rw [localAccuracy_apply_else hrP hrN]
      exact div_nonneg (le_max_of_le_left (mul_nonneg hp0 hPr)) hQ

/-- Appendix A (line 504): $Z(\mathbf{r}, D_P, D_N) \le Z^\star(\mathbf{r})$ pointwise. -/
theorem localAccuracy_le_optLocalAccuracy {P N : Ω → ℝ}
    (hP : ∀ r, 0 ≤ P r) (hN : ∀ r, 0 ≤ N r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (DP DN : Set Ω) (r : Ω) :
    localAccuracy P N p DP DN r ≤ optLocalAccuracy P N p r :=
  localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN (hP r) (hN r)

lemma localAccuracy_optBinary_eq [MeasurableSpace Ω] {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) (r : Ω) :
    localAccuracy P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) r =
      optLocalAccuracy P N p r := by
  rcases isBinaryTieSplit_iff.mp hsplit with ⟨_, _, hdisj, hunion⟩
  rw [optLocalAccuracy_apply]
  rcases lt_trichotomy (p * P r) ((1 - p) * N r) with hlt | heq | hgt
  · have hrP : r ∉ optBinaryPos P N p Zp := by
      rw [mem_optBinaryPos_iff]; rintro (h | h)
      · exact lt_asymm h hlt
      · exact hlt.ne (mem_tieLocus_iff.mp (hunion ▸ Or.inl h))
    have hrN : r ∈ optBinaryNeg P N p Zn := mem_optBinaryNeg_iff.mpr (Or.inl hlt)
    rw [localAccuracy_apply_neg hrP hrN, max_eq_right hlt.le]
  · rw [max_eq_left heq.symm.le]
    have hr : r ∈ Zp ∪ Zn := hunion.symm ▸ mem_tieLocus_iff.mpr heq
    rcases hr with hrp | hrn
    · rw [localAccuracy_apply_pos (mem_optBinaryPos_iff.mpr (Or.inr hrp))]
    · have hrP : r ∉ optBinaryPos P N p Zp := by
        rw [mem_optBinaryPos_iff]; rintro (h | h)
        · exact h.ne' heq
        · exact hdisj.le_bot ⟨h, hrn⟩
      rw [localAccuracy_apply_neg hrP (mem_optBinaryNeg_iff.mpr (Or.inr hrn)), heq]
  · rw [localAccuracy_apply_pos (mem_optBinaryPos_iff.mpr (Or.inl hgt)), max_eq_left hgt.le]

theorem optLocalAccuracy_mul_mixtureDensity {P N : Ω → ℝ}
    (hP : ∀ r, 0 ≤ P r) (hN : ∀ r, 0 ≤ N r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Ω) :
    optLocalAccuracy P N p r * mixtureDensity P N p r = max (p * P r) ((1 - p) * N r) := by
  rw [optLocalAccuracy_apply]
  rcases eq_or_lt_of_le (mixtureDensity_nonneg hP hN hp0 hp1 r) with h0 | hpos
  · have ha : 0 ≤ p * P r := mul_nonneg hp0 (hP r)
    have hb : 0 ≤ (1 - p) * N r := mul_nonneg (sub_nonneg.mpr hp1) (hN r)
    have hQ := mixtureDensity_apply P N p r
    have ha0 : p * P r = 0 := by linarith
    have hb0 : (1 - p) * N r = 0 := by linarith
    rw [← h0, ha0, hb0, mul_zero, max_self]
  · exact div_mul_cancel₀ _ hpos.ne'

private lemma localAccuracy_mul_mixtureDensity_pos {P N : Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN : Set Ω} {r : Ω}
    (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) (hr : r ∈ DP) :
    localAccuracy P N p DP DN r * mixtureDensity P N p r = p * P r := by
  rw [localAccuracy_apply_pos hr]
  have hQ_nn : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  rcases eq_or_lt_of_le hQ_nn with h0 | hpos
  · have ha : 0 ≤ p * P r := mul_nonneg hp0 hPr
    have hb : 0 ≤ (1 - p) * N r := mul_nonneg (sub_nonneg.mpr hp1) hNr
    have hQ := mixtureDensity_apply P N p r
    have ha0 : p * P r = 0 := by linarith
    rw [← h0, mul_zero, ha0]
  · exact div_mul_cancel₀ _ hpos.ne'

private lemma localAccuracy_mul_mixtureDensity_neg {P N : Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN : Set Ω} {r : Ω}
    (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) (hrP : r ∉ DP) (hrN : r ∈ DN) :
    localAccuracy P N p DP DN r * mixtureDensity P N p r = (1 - p) * N r := by
  rw [localAccuracy_apply_neg hrP hrN]
  have hQ_nn : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  rcases eq_or_lt_of_le hQ_nn with h0 | hpos
  · have ha : 0 ≤ p * P r := mul_nonneg hp0 hPr
    have hb : 0 ≤ (1 - p) * N r := mul_nonneg (sub_nonneg.mpr hp1) hNr
    have hQ := mixtureDensity_apply P N p r
    have hb0 : (1 - p) * N r = 0 := by linarith
    rw [← h0, mul_zero, hb0]
  · exact div_mul_cancel₀ _ hpos.ne'

private lemma localAccuracy_nonneg_at {P N : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (DP DN : Set Ω) {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) :
    0 ≤ localAccuracy P N p DP DN r := by
  have hQ : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  by_cases hrP : r ∈ DP
  · rw [localAccuracy_apply_pos hrP]
    exact div_nonneg (mul_nonneg hp0 hPr) hQ
  · by_cases hrN : r ∈ DN
    · rw [localAccuracy_apply_neg hrP hrN]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hNr) hQ
    · rw [localAccuracy_apply_else hrP hrN]

/-- Section 1 (line 111): on the tie locus $\mathcal{Z}_{1/2}$ with $Q(\mathbf{r}) > 0$,
optimal local accuracy equals $1/2$. -/
theorem optLocalAccuracy_eq_half_of_mem_tieLocus {P N : Ω → ℝ} {p : ℝ} {r : Ω}
    (hr : r ∈ tieLocus P N p) (hQ : 0 < mixtureDensity P N p r) :
    optLocalAccuracy P N p r = 1 / 2 := by
  rw [optLocalAccuracy_apply, mem_tieLocus_iff.mp hr, max_self,
    show mixtureDensity P N p r = 2 * ((1 - p) * N r) by
      rw [mixtureDensity_apply, mem_tieLocus_iff.mp hr]; ring]
  have hpos : (1 - p) * N r ≠ 0 := by
    intro h0
    rw [mixtureDensity_apply, mem_tieLocus_iff.mp hr, h0, add_zero] at hQ
    exact lt_irrefl 0 hQ
  rw [mul_comm 2, ← div_div, div_self hpos]

/-- Section 1 (line 111): whenever $Q(\mathbf{r}) > 0$, $Z^\star(\mathbf{r}) = 1/2$ holds if and
only if $\mathbf{r} \in \mathcal{Z}_{1/2}$. -/
theorem optLocalAccuracy_eq_half_iff {P N : Ω → ℝ} {p : ℝ} {r : Ω}
    (hQ : 0 < mixtureDensity P N p r) :
    optLocalAccuracy P N p r = 1 / 2 ↔ r ∈ tieLocus P N p := by
  refine ⟨fun h ↦ ?_, fun hr ↦ optLocalAccuracy_eq_half_of_mem_tieLocus hr hQ⟩
  rw [optLocalAccuracy_apply, div_eq_iff hQ.ne', mixtureDensity_apply] at h
  rw [mem_tieLocus_iff]
  have h1 : p * P r ≤ max (p * P r) ((1 - p) * N r) := le_max_left _ _
  have h2 : (1 - p) * N r ≤ max (p * P r) ((1 - p) * N r) := le_max_right _ _
  linarith

end PointwiseBounds

section BinaryIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Footnote on $\mathcal{Z}_{1/2}$: $p \mu_P(\mathcal{Z}_{1/2}) = (1-p) \mu_N(\mathcal{Z}_{1/2})$.
-/
theorem tieLocus_weighted_measure_eq {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) (p : ℝ) :
    p * (posMeasure μ P).real (tieLocus P N p) =
      (1 - p) * (negMeasure μ N).real (tieLocus P N p) := by
  have hs := measurableSet_tieLocus hPm hNm p
  rw [posMeasure_real_eq_setIntegral hP hs, negMeasure_real_eq_setIntegral hN hs,
    ← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun hs fun r hr ↦ mem_tieLocus_iff.mp hr

/-- Optimal binary classification domains form a valid zero-holdout ternary scheme. -/
theorem isClassificationDomains_optBinary {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) :
    IsClassificationDomains μ P N (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) ∅ := by
  rcases isBinaryTieSplit_iff.mp hsplit with ⟨hZp, hZn, _, _⟩
  have := isProbabilityMeasure_posMeasure hP
  have := isProbabilityMeasure_negMeasure hN
  have huniv : optBinaryPos P N p Zp ∪ optBinaryNeg P N p Zn = univ :=
    optBinary_union_eq_univ hsplit
  have hdisj : optBinaryPos P N p Zp ∩ optBinaryNeg P N p Zn = ∅ :=
    (disjoint_optBinary hsplit).inter_eq
  simp [isClassificationDomains_iff, measurableSet_optBinaryPos hPm hNm p hZp,
    measurableSet_optBinaryNeg hPm hNm p hZn, huniv, hdisj]

/-- Footnote at line 178: when there is no hold-out domain ($\mu_P(\mathcal{D}) =
\mu_N(\mathcal{D}) = 1$), $\mathcal{E}_r[\mathcal{D}_P, \mathcal{D}_N] =
\mathcal{E}[\mathcal{D}_P, \mathcal{D}_N]$. -/
theorem condErrorRate_eq_totalErrorRate_of_no_holdout {μ : Measure Ω} {P N : Ω → ℝ}
    (p : ℝ) {DP DN : Set Ω} (hdom : IsClassificationDomains μ P N DP DN ∅) :
    condErrorRate μ P N p DP DN = totalErrorRate μ P N p DP DN := by
  rcases isClassificationDomains_iff.mp hdom with ⟨_, _, _, hP1, hN1, _⟩
  rw [union_empty] at hP1 hN1
  have hPu : (posMeasure μ P).real (DP ∪ DN) = 1 := by rw [measureReal_def, hP1, ENNReal.toReal_one]
  have hNu : (negMeasure μ N).real (DP ∪ DN) = 1 := by rw [measureReal_def, hN1, ENNReal.toReal_one]
  rw [condErrorRate_def, hPu, hNu]
  have h1 : p * 1 + (1 - p) * 1 = 1 := by ring
  rw [h1, div_one]

private lemma setIntegral_mixture_split {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0) :
    (∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) =
      (p * ∫ r in DP, P r ∂μ) + (1 - p) * ∫ r in DN, N r ∂μ +
        totalErrorRate μ P N p DP DN := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have h_inter_int : (∫ r in DP ∩ DN, mixtureDensity P N p r ∂μ) = 0 := by
    rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hDP.inter hDN),
      measureReal_def, h_inter, ENNReal.toReal_zero]
  have h_DN_split : (∫ r in DN, mixtureDensity P N p r ∂μ) =
      (∫ r in DN ∩ DP, mixtureDensity P N p r ∂μ) +
        ∫ r in DN \ DP, mixtureDensity P N p r ∂μ := by
    have h_disj : Disjoint (DN ∩ DP) (DN \ DP) :=
      disjoint_sdiff_self_right.mono_left inter_subset_right
    have hu := setIntegral_union h_disj (hDN.diff hDP)
      hQ.integrable.integrableOn hQ.integrable.integrableOn
    rwa [inter_union_sdiff] at hu
  have h_union_split : (∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) =
      (∫ r in DP, mixtureDensity P N p r ∂μ) + ∫ r in DN \ DP, mixtureDensity P N p r ∂μ := by
    have h_disj : Disjoint DP (DN \ DP) := disjoint_sdiff_self_right
    have hu := setIntegral_union h_disj (hDN.diff hDP)
      hQ.integrable.integrableOn hQ.integrable.integrableOn
    rwa [union_sdiff_self] at hu
  rw [inter_comm DN DP, h_inter_int, zero_add] at h_DN_split
  have h_split : (∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) =
      (∫ r in DP, mixtureDensity P N p r ∂μ) + (∫ r in DN, mixtureDensity P N p r ∂μ) := by
    linarith
  have h_DP : (∫ r in DP, mixtureDensity P N p r ∂μ) =
      p * (∫ r in DP, P r ∂μ) + ∫ r in DP, (1 - p) * N r ∂μ := by
    rw [mixtureDensity_def,
      integral_add (hP.integrable.integrableOn.const_mul p)
        (hN.integrable.integrableOn.const_mul (1 - p)),
      integral_const_mul]
  have h_DN : (∫ r in DN, mixtureDensity P N p r ∂μ) =
      (∫ r in DN, p * P r ∂μ) + (1 - p) * ∫ r in DN, N r ∂μ := by
    rw [mixtureDensity_def,
      integral_add (hP.integrable.integrableOn.const_mul p)
        (hN.integrable.integrableOn.const_mul (1 - p)),
      integral_const_mul, integral_const_mul]
  rw [h_split, h_DP, h_DN, totalErrorRate_def]
  ring

/-- Conditional average accuracy $\mathcal{L}[\mathcal{D}_P,\mathcal{D}_N]$ expressed as
accuracy mass divided by $\mu_Q(\mathcal{D}_P \cup \mathcal{D}_N)$. -/
theorem avgAccuracy_eq_div {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (h_pos : 0 < ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) :
    avgAccuracy μ P N p DP DN =
      (p * (∫ r in DP, P r ∂μ) + (1 - p) * (∫ r in DN, N r ∂μ)) /
        ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := by
  have h_denom :
      p * (posMeasure μ P).real (DP ∪ DN) + (1 - p) * (negMeasure μ N).real (DP ∪ DN) =
        ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := by
    rw [← mixtureMeasure_real_eq_add_smul hP hN hp0 hp1 (hDP.union hDN),
      mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hDP.union hDN)]
  rw [avgAccuracy_def, condErrorRate_def, h_denom, one_sub_div h_pos.ne',
    setIntegral_mixture_split hP hN hp0 hp1 hDP hDN h_inter]
  ring_nf

/-- Equivalence between the integral constraint `\eqref{eq:constraint}` and
$\mathcal{L}[\mathcal{D}_P,\mathcal{D}_N] = X$ whenever $\mu_Q(\mathcal{D}_P \cup \mathcal{D}_N)
> 0$. -/
theorem meetsAccuracyTarget_iff_avgAccuracy_eq {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (h_pos : 0 < ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) :
    MeetsAccuracyTarget μ P N p X DP DN ↔ avgAccuracy μ P N p DP DN = X := by
  rw [meetsAccuracyTarget_iff, avgAccuracy_eq_div hP hN hp0 hp1 hDP hDN h_inter h_pos,
    div_eq_iff h_pos.ne']

end BinaryIdentities

section Optimality

variable {Ω : Type*} [MeasurableSpace Ω]

theorem ae_half_le_optLocalAccuracy {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : AEMeasurable P μ) (hN : AEMeasurable N μ)
    (hP_nn : ∀ᵐ r ∂μ, 0 ≤ P r) (hN_nn : ∀ᵐ r ∂μ, 0 ≤ N r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ r ∂mixtureMeasure μ P N p, 1 / 2 ≤ optLocalAccuracy P N p r := by
  have hQ_ae := aemeasurable_mixtureDensity hP hN p
  have hQ_nn := mixtureDensity_ae_nonneg hP_nn hN_nn hp0 hp1
  let Q' : Ω → ℝ := fun r ↦ max 0 (hQ_ae.mk (mixtureDensity P N p) r)
  have hQ'_m : Measurable Q' := measurable_const.max hQ_ae.measurable_mk
  have hQ'_nn : ∀ r, 0 ≤ Q' r := fun _ ↦ le_max_left _ _
  have hQ_eq : mixtureDensity P N p =ᵐ[μ] Q' := by
    filter_upwards [hQ_ae.ae_eq_mk, hQ_nn] with r hr hnn
    dsimp only [Q']
    rw [← hr, max_eq_right hnn]
  have hmix_eq : mixtureMeasure μ P N p = μ.withDensity (fun r ↦ ENNReal.ofReal (Q' r)) := by
    rw [mixtureMeasure_def]
    exact withDensity_congr_ae (hQ_eq.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have h_zero : (μ.withDensity fun r ↦ ENNReal.ofReal (Q' r)) {r | Q' r ≤ 0} = 0 := by
    rw [withDensity_apply _ (measurableSet_le hQ'_m measurable_const)]
    have h_eq0 : EqOn (fun r ↦ ENNReal.ofReal (Q' r)) 0 {r | Q' r ≤ 0} := fun r hr ↦ by
      have h0 : Q' r = 0 := le_antisymm hr (hQ'_nn r)
      simp only [h0, ENNReal.ofReal_zero, Pi.zero_apply]
    rw [setLIntegral_congr_fun (measurableSet_le hQ'_m measurable_const) h_eq0]
    simp
  have h_ae_pos' : ∀ᵐ r ∂mixtureMeasure μ P N p, 0 < Q' r := by
    rw [hmix_eq, ae_iff]
    simpa [not_lt] using h_zero
  have h_ae_eq : mixtureDensity P N p =ᵐ[mixtureMeasure μ P N p] Q' := by
    rw [mixtureMeasure_def]
    exact (withDensity_absolutelyContinuous _ _) hQ_eq
  filter_upwards [h_ae_pos', h_ae_eq] with r hr hreq
  exact optLocalAccuracy_ge_half (hreq ▸ hr)

theorem integral_localAccuracy_mul_mixtureDensity {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0) :
    (∫ r in DP ∪ DN, localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ) =
      p * (∫ r in DP, P r ∂μ) + (1 - p) * ∫ r in DN, N r ∂μ := by
  have hint : Integrable (fun r ↦ localAccuracy P N p DP DN r * mixtureDensity P N p r) μ := by
    refine integrableOn_univ.mp (setIntegral_mul_mixtureDensity hP hN hp0 hp1
      (aemeasurable_localAccuracy hP.aemeasurable hN.aemeasurable p hDP hDN) ⟨1, ?_⟩ univ)
    filter_upwards [hP.ae_nonneg, hN.ae_nonneg,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r hrP hrN h1
    exact abs_le.mpr
      ⟨by linarith [localAccuracy_nonneg_at hp0 hp1 DP DN hrP hrN],
       (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN).trans h1⟩
  have h_eq_DP : (∫ r in DP, localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ) =
      p * ∫ r in DP, P r ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hDP, ae_restrict_of_ae hP.ae_nonneg,
      ae_restrict_of_ae hN.ae_nonneg] with r hr hrP hrN
    exact localAccuracy_mul_mixtureDensity_pos hp0 hp1 hrP hrN hr
  have h_eq_DN : (∫ r in DN \ DP, localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ) =
      (1 - p) * ∫ r in DN \ DP, N r ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hDN.diff hDP), ae_restrict_of_ae hP.ae_nonneg,
      ae_restrict_of_ae hN.ae_nonneg] with r hr hrP hrN
    exact localAccuracy_mul_mixtureDensity_neg hp0 hp1 hrP hrN hr.2 hr.1
  have h_DN_zero : (∫ r in DN ∩ DP, (1 - p) * N r ∂μ) = 0 := by
    have h_mix0 : (∫ r in DP ∩ DN, mixtureDensity P N p r ∂μ) = 0 := by
      rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hDP.inter hDN),
        measureReal_def, h_inter, ENNReal.toReal_zero]
    have h_le : (∫ r in DN ∩ DP, (1 - p) * N r ∂μ) ≤
        ∫ r in DN ∩ DP, mixtureDensity P N p r ∂μ := by
      refine integral_mono_ae (hN.integrable.integrableOn.const_mul _)
        (isProbDensity_mixtureDensity hP hN hp0 hp1).integrable.integrableOn ?_
      filter_upwards [ae_restrict_of_ae hP.ae_nonneg] with r hrP
      rw [mixtureDensity_apply]
      exact le_add_of_nonneg_left (mul_nonneg hp0 hrP)
    have h_nn : 0 ≤ ∫ r in DN ∩ DP, (1 - p) * N r ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae hN.ae_nonneg] with r hrN
      exact mul_nonneg (sub_nonneg.mpr hp1) hrN
    rw [inter_comm DN DP] at h_le h_nn ⊢
    linarith
  have h_DN_split : (1 - p) * (∫ r in DN, N r ∂μ) =
      ∫ r in DN \ DP, localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ := by
    rw [h_eq_DN, ← integral_const_mul, ← integral_const_mul]
    have h_disj : Disjoint (DN ∩ DP) (DN \ DP) :=
      disjoint_sdiff_self_right.mono_left inter_subset_right
    have hsplit := setIntegral_union h_disj (hDN.diff hDP)
      (hN.integrable.integrableOn.const_mul (1 - p))
      (hN.integrable.integrableOn.const_mul (1 - p))
    rw [inter_union_sdiff] at hsplit
    linarith
  have h_DP_union : (∫ r in DP ∪ DN,
      localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ) =
      (∫ r in DP, localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ) +
        ∫ r in DN \ DP, localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ := by
    have h_disj : Disjoint DP (DN \ DP) := disjoint_sdiff_self_right
    have hu := setIntegral_union h_disj (hDN.diff hDP) hint.integrableOn hint.integrableOn
    rwa [union_sdiff_self] at hu
  linarith

theorem integral_optLocalAccuracy_mul_mixtureDensity_le {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0) :
    p * (∫ r in DP, P r ∂μ) + (1 - p) * (∫ r in DN, N r ∂μ) ≤
      ∫ r in DP ∪ DN, optLocalAccuracy P N p r * mixtureDensity P N p r ∂μ := by
  rw [← integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1 hDP hDN h_inter]
  refine integral_mono_ae ?_ ?_ ?_
  · refine setIntegral_mul_mixtureDensity hP hN hp0 hp1
      (aemeasurable_localAccuracy hP.aemeasurable hN.aemeasurable p hDP hDN) ⟨1, ?_⟩ _
    filter_upwards [hP.ae_nonneg, hN.ae_nonneg,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r hrP hrN h1
    exact abs_le.mpr
      ⟨by linarith [localAccuracy_nonneg_at hp0 hp1 DP DN hrP hrN],
       (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN).trans h1⟩
  · refine setIntegral_mul_mixtureDensity hP hN hp0 hp1
      (aemeasurable_optLocalAccuracy hP.aemeasurable hN.aemeasurable p) ⟨1, ?_⟩ _
    filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
    exact abs_le.mpr ⟨by linarith, h1⟩
  · filter_upwards [ae_restrict_of_ae hP.ae_nonneg, ae_restrict_of_ae hN.ae_nonneg,
      ae_restrict_of_ae (mixtureDensity_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1)]
      with r hrP hrN hrQ
    exact mul_le_mul_of_nonneg_right
      (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN) hrQ

/-- Unconstrained binary optimality (Patrone–Kearsley 2021): `(optBinaryPos, optBinaryNeg)`
minimizes `totalErrorRate` over all zero-holdout classification partitions. -/
theorem optBinary_minimizes_totalErrorRate {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn DP DN : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn)
    (hdom : IsClassificationDomains μ P N DP DN ∅) :
    totalErrorRate μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) ≤
      totalErrorRate μ P N p DP DN := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hopt := isClassificationDomains_optBinary hP hN hPm hNm hsplit
  have h_inter_opt := hopt.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable
    hP.ae_nonneg hN.ae_nonneg hp0 hp1
  have h_inter_dom := hdom.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable
    hP.ae_nonneg hN.ae_nonneg hp0 hp1
  have h_split_dom := setIntegral_mixture_split hP hN hp0 hp1
    hdom.measurable_pos hdom.measurable_neg h_inter_dom
  have h_split_opt := setIntegral_mixture_split hP hN hp0 hp1
    hopt.measurable_pos hopt.measurable_neg h_inter_opt
  have h_uni_dom : (∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) = 1 := by
    rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hdom.measurable_pos.union
      hdom.measurable_neg)]
    have h1 : DP ∪ DN = DP ∪ DN ∪ ∅ := (union_empty _).symm
    rw [h1, measureReal_def, hdom.mixtureMeasure_union_eq_one hP hN hp0 hp1, ENNReal.toReal_one]
  have h_uni_opt : (∫ r in optBinaryPos P N p Zp ∪ optBinaryNeg P N p Zn,
      mixtureDensity P N p r ∂μ) = 1 := by
    rw [optBinary_union_eq_univ hsplit, setIntegral_univ]
    exact hQ.integral_eq_one
  have h_acc_opt :
      p * (∫ r in optBinaryPos P N p Zp, P r ∂μ) +
        (1 - p) * (∫ r in optBinaryNeg P N p Zn, N r ∂μ) =
        ∫ r, optLocalAccuracy P N p r * mixtureDensity P N p r ∂μ := by
    rw [← integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1
        hopt.measurable_pos hopt.measurable_neg h_inter_opt,
      optBinary_union_eq_univ hsplit, setIntegral_univ]
    refine integral_congr_ae (ae_of_all μ fun r ↦ ?_)
    dsimp only
    rw [localAccuracy_optBinary_eq hsplit]
  have h_acc_dom := integral_optLocalAccuracy_mul_mixtureDensity_le hP hN hp0 hp1
    hdom.measurable_pos hdom.measurable_neg h_inter_dom
  have h_int_mono : (∫ r in DP ∪ DN, optLocalAccuracy P N p r * mixtureDensity P N p r ∂μ) ≤
      ∫ r, optLocalAccuracy P N p r * mixtureDensity P N p r ∂μ := by
    refine setIntegral_le_integral ?_ ?_
    · refine integrableOn_univ.mp (setIntegral_mul_mixtureDensity hP hN hp0 hp1
        (measurable_optLocalAccuracy hPm hNm p).aemeasurable ⟨1, ?_⟩ univ)
      filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
        optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
      exact abs_le.mpr ⟨by linarith, h1⟩
    · filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
        hQ.ae_nonneg] with r h0 hQr
      exact mul_nonneg h0 hQr
  linarith

/-- Optimal binary classification domains achieve average accuracy equal to the global expectation
of $Z^\star(\mathbf{r})$. -/
theorem optBinary_avgAccuracy_eq_integral {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) :
    avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) =
      ∫ r, optLocalAccuracy P N p r * mixtureDensity P N p r ∂μ := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hopt := isClassificationDomains_optBinary hP hN hPm hNm hsplit
  have h_inter_opt := hopt.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable
    hP.ae_nonneg hN.ae_nonneg hp0 hp1
  have h_uni : (∫ r in optBinaryPos P N p Zp ∪ optBinaryNeg P N p Zn,
      mixtureDensity P N p r ∂μ) = 1 := by
    rw [optBinary_union_eq_univ hsplit, setIntegral_univ]
    exact hQ.integral_eq_one
  rw [avgAccuracy_eq_div hP hN hp0 hp1 hopt.measurable_pos hopt.measurable_neg h_inter_opt
      (h_uni ▸ zero_lt_one),
    h_uni, div_one,
    ← integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1
      hopt.measurable_pos hopt.measurable_neg h_inter_opt,
    optBinary_union_eq_univ hsplit, setIntegral_univ]
  refine integral_congr_ae (ae_of_all μ fun r ↦ ?_)
  dsimp only
  rw [localAccuracy_optBinary_eq hsplit]

/-- Footnote at line 111: the optimal unconstrained binary classifier always achieves average
accuracy $\mathcal{L}[D_P^\star, D_N^\star] \ge 1/2$. -/
theorem optBinary_avgAccuracy_ge_half {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) :
    1 / 2 ≤ avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) := by
  rw [optBinary_avgAccuracy_eq_integral hP hN hPm hNm hp0 hp1 hsplit]
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have h_lhs : (1 / 2 : ℝ) = ∫ r, (1 / 2 : ℝ) * mixtureDensity P N p r ∂μ := by
    rw [integral_const_mul, hQ.integral_eq_one, mul_one]
  rw [h_lhs]
  refine integral_mono_ae (hQ.integrable.const_mul _) ?_ ?_
  · refine integrableOn_univ.mp (setIntegral_mul_mixtureDensity hP hN hp0 hp1
      (measurable_optLocalAccuracy hPm hNm p).aemeasurable ⟨1, ?_⟩ univ)
    filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have h_ae : ∀ᵐ r ∂μ, ENNReal.ofReal (mixtureDensity P N p r) ≠ 0 →
        1 / 2 ≤ optLocalAccuracy P N p r := by
      have h_mix_ae := ae_half_le_optLocalAccuracy (μ := μ) hP.aemeasurable hN.aemeasurable
        hP.ae_nonneg hN.ae_nonneg hp0 hp1
      rw [mixtureMeasure_def] at h_mix_ae
      exact (ae_withDensity_iff
        (measurable_mixtureDensity hPm hNm p).ennreal_ofReal).mp h_mix_ae
    filter_upwards [h_ae, hQ.ae_nonneg] with r hr hQr
    rcases eq_or_lt_of_le hQr with h0 | hpos
    · rw [← h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hr (by simpa [ENNReal.ofReal_eq_zero] using hpos.not_ge))
        hpos.le

theorem optBinary_maximizes_avgAccuracy {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn DP DN : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn)
    (hdom : IsClassificationDomains μ P N DP DN ∅) :
    avgAccuracy μ P N p DP DN ≤
      avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) := by
  have h1 := condErrorRate_eq_totalErrorRate_of_no_holdout p hdom
  have h2 := condErrorRate_eq_totalErrorRate_of_no_holdout p
    (isClassificationDomains_optBinary hP hN hPm hNm hsplit)
  have hle := optBinary_minimizes_totalErrorRate hP hN hPm hNm hp0 hp1 hsplit hdom
  rw [avgAccuracy_def, avgAccuracy_def, h1, h2]
  linarith

/-- Section 3 (line 192): changing the partition $(Z_p, Z_n)$ of $\mathcal{Z}_{1/2}$ leaves
optimal binary average accuracy invariant. -/
theorem optBinary_avgAccuracy_eq_of_isBinaryTieSplit {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp₁ Zn₁ Zp₂ Zn₂ : Set Ω}
    (hsplit₁ : IsBinaryTieSplit P N p Zp₁ Zn₁) (hsplit₂ : IsBinaryTieSplit P N p Zp₂ Zn₂) :
    avgAccuracy μ P N p (optBinaryPos P N p Zp₁) (optBinaryNeg P N p Zn₁) =
      avgAccuracy μ P N p (optBinaryPos P N p Zp₂) (optBinaryNeg P N p Zn₂) := by
  rw [optBinary_avgAccuracy_eq_integral hP hN hPm hNm hp0 hp1 hsplit₁,
    optBinary_avgAccuracy_eq_integral hP hN hPm hNm hp0 hp1 hsplit₂]

/-- Section 3 (line 192): changing the partition $(Z_p, Z_n)$ of $\mathcal{Z}_{1/2}$ leaves
optimal binary total error rate invariant. -/
theorem optBinary_totalErrorRate_eq_of_isBinaryTieSplit {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp₁ Zn₁ Zp₂ Zn₂ : Set Ω}
    (hsplit₁ : IsBinaryTieSplit P N p Zp₁ Zn₁) (hsplit₂ : IsBinaryTieSplit P N p Zp₂ Zn₂) :
    totalErrorRate μ P N p (optBinaryPos P N p Zp₁) (optBinaryNeg P N p Zn₁) =
      totalErrorRate μ P N p (optBinaryPos P N p Zp₂) (optBinaryNeg P N p Zn₂) := by
  have h1 := condErrorRate_eq_totalErrorRate_of_no_holdout p
    (isClassificationDomains_optBinary hP hN hPm hNm hsplit₁)
  have h2 := condErrorRate_eq_totalErrorRate_of_no_holdout p
    (isClassificationDomains_optBinary hP hN hPm hNm hsplit₂)
  have heq := optBinary_avgAccuracy_eq_of_isBinaryTieSplit hP hN hPm hNm hp0 hp1 hsplit₁ hsplit₂
  rw [avgAccuracy_def, avgAccuracy_def, h1, h2] at heq
  linarith

end Optimality

end Papers.arxiv_2202_00494

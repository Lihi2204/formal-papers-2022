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
public import Papers.arxiv_2202_00494.BinaryOptimality

/-!
# Domain-Restricted Prevalence, Sensitivity, Specificity, and Two-Waterline Trimming

Formalizes Section 6 (, Eqs. `\eqref{eq:sensitivity}`–`\eqref{eq:ineq3}`
and Sections 6.1–6.3) of `antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`).

## Main declarations

- `restrictedSensitivity`, `restrictedSpecificity`, `restrictedPrevalence`: domain-restricted
  sensitivity $S_e$, specificity $S_p$, and restricted prevalence $p_\D$.
- `noHoldout_sensitivity_specificity_eq`, `restrictedPrevalence_add_compl_eq_one`,
  `restrictedPrevalence_mem_Icc`, `restrictedPrevalence_weighted_avgAccuracy`,
  `restrictedPrevalence_weighted_eq_target`, `restrictedPrevalence_eq_iff`: prevalence-weighted
  identities and the $p_\D = p$ invariance criterion.
- `optBinary_sensitivity_mono_prevalence`, `optBinary_specificity_antimono_prevalence`:
  monotonicity of optimal binary sensitivity and antimonotonicity of specificity in prevalence $p$.
- `trim_pos_increases_specificity`, `trim_neg_increases_sensitivity`,
  `trim_below_target_preserves_accuracy`, `trim_below_target_preserves_avgAccuracy`:
  monotonicity and target-accuracy preservation for two-waterline trimming.
- `avgAccuracy_zero_eq_restrictedSpecificity`, `avgAccuracy_one_eq_restrictedSensitivity`,
  `tendsto_avgAccuracy_zero`, `tendsto_avgAccuracy_one`: $p \to 0$ and $p \to 1$ limits linking
  average accuracy to specificity and sensitivity.

## Source correspondence

Section 1 (line 101), Section 6.1 (, Eqs.
`\eqref{eq:sensitivity}`–(390)), Section 6.2 (, line 400 and Eqs.
`\eqref{eq:ineq1}`–`\eqref{eq:ineq3}`), and Section 6.3 (line 432) of
`antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`).

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2202_00494

section PrevalenceAndTrimming

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Domain-restricted sensitivity $S_e$ of Eq. `\eqref{eq:sensitivity}`. -/
noncomputable def restrictedSensitivity (μ : Measure Ω) (P : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  (posMeasure μ P).real DP / (posMeasure μ P).real (DP ∪ DN)

lemma restrictedSensitivity_def (μ : Measure Ω) (P : Ω → ℝ) (DP DN : Set Ω) :
    restrictedSensitivity μ P DP DN =
      (posMeasure μ P).real DP / (posMeasure μ P).real (DP ∪ DN) := (rfl)

/-- Domain-restricted specificity $S_p$ of Eq. `\eqref{eq:specificity}`. -/
noncomputable def restrictedSpecificity (μ : Measure Ω) (N : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  (negMeasure μ N).real DN / (negMeasure μ N).real (DP ∪ DN)

lemma restrictedSpecificity_def (μ : Measure Ω) (N : Ω → ℝ) (DP DN : Set Ω) :
    restrictedSpecificity μ N DP DN =
      (negMeasure μ N).real DN / (negMeasure μ N).real (DP ∪ DN) := (rfl)

/-- Domain-restricted prevalence $p_\D$ of Eq. `\eqref{eq:noconundrum}`. -/
noncomputable def restrictedPrevalence (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ)
    (DP DN : Set Ω) : ℝ :=
  p * (posMeasure μ P).real (DP ∪ DN) / (mixtureMeasure μ P N p).real (DP ∪ DN)

lemma restrictedPrevalence_def (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) :
    restrictedPrevalence μ P N p DP DN =
      p * (posMeasure μ P).real (DP ∪ DN) / (mixtureMeasure μ P N p).real (DP ∪ DN) := (rfl)

/-- Zero hold-out identity Eq. `\eqref{eq:noholdacc}`: $p S_e + (1 - p) S_p = X$. -/
theorem noHoldout_sensitivity_specificity_eq {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hdom : IsClassificationDomains μ P N DP DN ∅)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN) :
    p * restrictedSensitivity μ P DP DN + (1 - p) * restrictedSpecificity μ N DP DN = X := by
  rcases isClassificationDomains_iff.mp hdom with ⟨hDP, hDN, _, hP1, hN1, _⟩
  rw [union_empty] at hP1 hN1
  have hPu : (posMeasure μ P).real (DP ∪ DN) = 1 := by rw [measureReal_def, hP1, ENNReal.toReal_one]
  have hNu : (negMeasure μ N).real (DP ∪ DN) = 1 := by rw [measureReal_def, hN1, ENNReal.toReal_one]
  have h1 := hdom.mixtureMeasure_union_eq_one hP hN hp0 hp1; rw [union_empty] at h1
  have hQu : (∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) = 1 := by
    rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hDP.union hDN), measureReal_def,
      h1, ENNReal.toReal_one]
  rw [restrictedSensitivity_def, restrictedSpecificity_def, hPu, hNu, div_one, div_one,
    posMeasure_real_eq_setIntegral hP hDP, negMeasure_real_eq_setIntegral hN hDN]
  have ht := meetsAccuracyTarget_iff.mp htarget; rw [hQu, mul_one] at ht; exact ht

/-- Restricted prevalence partition of unity Eq. `\eqref{eq:restrictedprev}`. -/
theorem restrictedPrevalence_add_compl_eq_one {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (hQ_pos : 0 < (mixtureMeasure μ P N p).real (DP ∪ DN)) :
    restrictedPrevalence μ P N p DP DN + (1 - p) * (negMeasure μ N).real (DP ∪ DN) /
      (mixtureMeasure μ P N p).real (DP ∪ DN) = 1 := by
  rw [restrictedPrevalence_def, ← add_div,
    ← mixtureMeasure_real_eq_add_smul hP hN hp0 hp1 (hDP.union hDN), div_self hQ_pos.ne']

/-- Restricted prevalence lies in $[0, 1]$. -/
theorem restrictedPrevalence_mem_Icc {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) :
    restrictedPrevalence μ P N p DP DN ∈ Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [restrictedPrevalence_def]
    exact div_nonneg (mul_nonneg hp0 measureReal_nonneg) measureReal_nonneg
  · by_cases h0 : (mixtureMeasure μ P N p).real (DP ∪ DN) = 0
    · rw [restrictedPrevalence_def, h0, div_zero]; exact zero_le_one
    · have hQ_pos := measureReal_nonneg.lt_of_ne' h0
      have h_eq := restrictedPrevalence_add_compl_eq_one hP hN hp0 hp1 hDP hDN hQ_pos
      have h_nn : 0 ≤ (1 - p) * (negMeasure μ N).real (DP ∪ DN) /
          (mixtureMeasure μ P N p).real (DP ∪ DN) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) measureReal_nonneg) hQ_pos.le
      linarith

/-- Restricted prevalence-weighted average accuracy Eq. `\eqref{eq:noconundrum}`:
$p_\D S_e + (1 - p_\D) S_p = \mathcal{L}[\D_P, \D_N]$. -/
theorem restrictedPrevalence_weighted_avgAccuracy {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (hP_pos : 0 < (posMeasure μ P).real (DP ∪ DN)) (hN_pos : 0 < (negMeasure μ N).real (DP ∪ DN))
    (hQ_pos : 0 < (mixtureMeasure μ P N p).real (DP ∪ DN)) :
    restrictedPrevalence μ P N p DP DN * restrictedSensitivity μ P DP DN +
        (1 - restrictedPrevalence μ P N p DP DN) * restrictedSpecificity μ N DP DN =
      avgAccuracy μ P N p DP DN := by
  have h_one := restrictedPrevalence_add_compl_eq_one hP hN hp0 hp1 hDP hDN hQ_pos
  have h_sub : 1 - restrictedPrevalence μ P N p DP DN =
      (1 - p) * (negMeasure μ N).real (DP ∪ DN) / (mixtureMeasure μ P N p).real (DP ∪ DN) := by
    linarith
  have hQ_int : 0 < ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := by
    rwa [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hDP.union hDN)]
  rw [h_sub, restrictedPrevalence_def, restrictedSensitivity_def, restrictedSpecificity_def,
    avgAccuracy_eq_div hP hN hp0 hp1 hDP hDN h_inter hQ_int,
    ← posMeasure_real_eq_setIntegral hP hDP, ← negMeasure_real_eq_setIntegral hN hDN,
    ← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hDP.union hDN)]
  field_simp

/-- Corollary of Eq. `\eqref{eq:noconundrum}` under the target accuracy constraint. -/
theorem restrictedPrevalence_weighted_eq_target {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (hP_pos : 0 < (posMeasure μ P).real (DP ∪ DN)) (hN_pos : 0 < (negMeasure μ N).real (DP ∪ DN))
    (hQ_pos : 0 < (mixtureMeasure μ P N p).real (DP ∪ DN))
    (htarget : MeetsAccuracyTarget μ P N p X DP DN) :
    restrictedPrevalence μ P N p DP DN * restrictedSensitivity μ P DP DN +
      (1 - restrictedPrevalence μ P N p DP DN) * restrictedSpecificity μ N DP DN = X := by
  have hQ_int : 0 < ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := by
    rwa [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (hDP.union hDN)]
  rw [restrictedPrevalence_weighted_avgAccuracy hP hN hp0 hp1 hDP hDN h_inter hP_pos hN_pos
      hQ_pos,
    ← (meetsAccuracyTarget_iff_avgAccuracy_eq hP hN hp0 hp1 hDP hDN h_inter hQ_int).mp htarget]

/-- Characterization Eqs. (384)–(390): $p_\D = p \iff \mu_P(\D) = \mu_Q(\D) \iff
\mu_P(\D) = \mu_N(\D)$. -/
theorem restrictedPrevalence_eq_iff {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (hQ_pos : 0 < (mixtureMeasure μ P N p).real (DP ∪ DN)) :
    (restrictedPrevalence μ P N p DP DN = p ↔
        (posMeasure μ P).real (DP ∪ DN) = (mixtureMeasure μ P N p).real (DP ∪ DN)) ∧
      ((posMeasure μ P).real (DP ∪ DN) = (mixtureMeasure μ P N p).real (DP ∪ DN) ↔
        (posMeasure μ P).real (DP ∪ DN) = (negMeasure μ N).real (DP ∪ DN)) := by
  have h_mix := mixtureMeasure_real_eq_add_smul hP hN hp0.le hp1.le (hDP.union hDN)
  constructor
  · rw [restrictedPrevalence_def, div_eq_iff hQ_pos.ne']
    exact ⟨fun h ↦ mul_left_cancel₀ hp0.ne' h, fun h ↦ by rw [h]⟩
  · rw [h_mix]; have h1p : 0 < 1 - p := sub_pos.mpr hp1
    exact ⟨fun h ↦ mul_left_cancel₀ h1p.ne' (by linarith), fun h ↦ by rw [h]; ring⟩

private lemma setIntegral_le_of_sdiff_eq_zero {μ : Measure Ω} {f : Ω → ℝ}
    (hf_nn : ∀ᵐ r ∂μ, 0 ≤ f r) (hf_int : Integrable f μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h_null : ∀ᵐ r ∂μ, r ∈ A \ B → f r = 0) : (∫ r in A, f r ∂μ) ≤ ∫ r in B, f r ∂μ := by
  have h_add := setIntegral_union (s := A ∩ B) (t := A \ B)
    (disjoint_sdiff_self_right.mono_left inter_subset_right) (hA.diff hB)
    hf_int.integrableOn hf_int.integrableOn
  rw [inter_union_sdiff] at h_add
  have h0 : (∫ r in A \ B, f r ∂μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (hA.diff hB), ae_restrict_of_ae h_null] with r hr hnr
    exact hnr hr
  have hm : (∫ r in A ∩ B, f r ∂μ) ≤ ∫ r in B, f r ∂μ :=
    setIntegral_mono_set hf_int.integrableOn (ae_restrict_of_ae hf_nn)
      inter_subset_right.eventuallySubset
  linarith

/-- Section 6.2 (line 400): optimal binary positive mass increases monotonically with
$p_1 < p_2$. -/
theorem optBinary_sensitivity_mono_prevalence {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hPm : Measurable P) (hNm : Measurable N)
    {p₁ p₂ : ℝ} (hp12 : p₁ < p₂) (hp21 : p₂ ≤ 1) {Zp₁ Zn₁ Zp₂ Zn₂ : Set Ω}
    (hsplit₁ : IsBinaryTieSplit P N p₁ Zp₁ Zn₁)
    (hsplit₂ : IsBinaryTieSplit P N p₂ Zp₂ Zn₂) :
    (posMeasure μ P).real (optBinaryPos P N p₁ Zp₁) ≤
      (posMeasure μ P).real (optBinaryPos P N p₂ Zp₂) := by
  rcases isBinaryTieSplit_iff.mp hsplit₁ with ⟨hZp1, _, _, hu1⟩
  rcases isBinaryTieSplit_iff.mp hsplit₂ with ⟨hZp2, _, _, _⟩
  have hA := measurableSet_optBinaryPos hPm hNm p₁ hZp1
  have hB := measurableSet_optBinaryPos hPm hNm p₂ hZp2
  rw [posMeasure_real_eq_setIntegral hP hA, posMeasure_real_eq_setIntegral hP hB]
  refine setIntegral_le_of_sdiff_eq_zero hP.ae_nonneg hP.integrable hA hB ?_
  filter_upwards [hP.ae_nonneg] with r hrP ⟨hrA, hrB⟩
  have hle : (1 - p₁) * N r ≤ p₁ * P r := (mem_optBinaryPos_iff.mp hrA).elim le_of_lt
    fun hrZp ↦ (mem_tieLocus_iff.mp (hu1 ▸ Or.inl hrZp)).ge
  by_contra hne
  have h1 : (1 - p₁) * ((1 - p₂) * N r) ≤ (1 - p₂) * (p₁ * P r) :=
    calc (1 - p₁) * ((1 - p₂) * N r) = (1 - p₂) * ((1 - p₁) * N r) := by ring
      _ ≤ (1 - p₂) * (p₁ * P r) := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hp21)
  have h2 : (1 - p₂) * (p₁ * P r) < (1 - p₁) * (p₂ * P r) := by
    have hd := mul_pos (sub_pos.mpr hp12) (hrP.lt_of_ne' hne); linarith
  exact hrB (mem_optBinaryPos_iff.mpr (Or.inl
    (lt_of_mul_lt_mul_left (h1.trans_lt h2) (sub_nonneg.mpr (hp12.le.trans hp21)))))

/-- Non-strict prevalence monotonicity of optimal binary positive mass when $Z_{p,1} \subseteq
Z_{p,2}$. -/
theorem optBinary_sensitivity_mono_prevalence_of_subset {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hPm : Measurable P) (hNm : Measurable N)
    {p₁ p₂ : ℝ} (hp12 : p₁ ≤ p₂) (hp21 : p₂ ≤ 1) {Zp₁ Zn₁ Zp₂ Zn₂ : Set Ω}
    (hsplit₁ : IsBinaryTieSplit P N p₁ Zp₁ Zn₁)
    (hsplit₂ : IsBinaryTieSplit P N p₂ Zp₂ Zn₂) (hZp : Zp₁ ⊆ Zp₂) :
    (posMeasure μ P).real (optBinaryPos P N p₁ Zp₁) ≤
      (posMeasure μ P).real (optBinaryPos P N p₂ Zp₂) := by
  rcases eq_or_lt_of_le hp12 with rfl | hlt
  · have := isProbabilityMeasure_posMeasure hP
    refine measureReal_mono (fun r hr ↦ ?_) (measure_ne_top _ _)
    exact (mem_optBinaryPos_iff.mp hr).elim (fun h ↦ mem_optBinaryPos_iff.mpr (Or.inl h))
      fun h ↦ mem_optBinaryPos_iff.mpr (Or.inr (hZp h))
  · exact optBinary_sensitivity_mono_prevalence hP hPm hNm hlt hp21 hsplit₁ hsplit₂

/-- Section 6.2 (line 400): optimal binary negative mass decreases monotonically with
$p_1 < p_2$. -/
theorem optBinary_specificity_antimono_prevalence {μ : Measure Ω} {P N : Ω → ℝ}
    (hN : IsProbDensity μ N) (hPm : Measurable P) (hNm : Measurable N)
    {p₁ p₂ : ℝ} (hp10 : 0 ≤ p₁) (hp12 : p₁ < p₂) {Zp₁ Zn₁ Zp₂ Zn₂ : Set Ω}
    (hsplit₁ : IsBinaryTieSplit P N p₁ Zp₁ Zn₁)
    (hsplit₂ : IsBinaryTieSplit P N p₂ Zp₂ Zn₂) :
    (negMeasure μ N).real (optBinaryNeg P N p₂ Zn₂) ≤
      (negMeasure μ N).real (optBinaryNeg P N p₁ Zn₁) := by
  rcases isBinaryTieSplit_iff.mp hsplit₁ with ⟨_, hZn1, _, _⟩
  rcases isBinaryTieSplit_iff.mp hsplit₂ with ⟨_, hZn2, _, hu2⟩
  have hA := measurableSet_optBinaryNeg hPm hNm p₂ hZn2
  have hB := measurableSet_optBinaryNeg hPm hNm p₁ hZn1
  rw [negMeasure_real_eq_setIntegral hN hA, negMeasure_real_eq_setIntegral hN hB]
  refine setIntegral_le_of_sdiff_eq_zero hN.ae_nonneg hN.integrable hA hB ?_
  filter_upwards [hN.ae_nonneg] with r hrN ⟨hrA, hrB⟩
  have hle : p₂ * P r ≤ (1 - p₂) * N r := (mem_optBinaryNeg_iff.mp hrA).elim le_of_lt
    fun hrZn ↦ (mem_tieLocus_iff.mp (hu2 ▸ Or.inr hrZn)).le
  by_contra hne
  have h1 : p₂ * (p₁ * P r) ≤ p₁ * ((1 - p₂) * N r) :=
    calc p₂ * (p₁ * P r) = p₁ * (p₂ * P r) := by ring
      _ ≤ p₁ * ((1 - p₂) * N r) := mul_le_mul_of_nonneg_left hle hp10
  have h2 : p₁ * ((1 - p₂) * N r) < p₂ * ((1 - p₁) * N r) := by
    have hd := mul_pos (sub_pos.mpr hp12) (hrN.lt_of_ne' hne); linarith
  exact hrB (mem_optBinaryNeg_iff.mpr (Or.inl
    (lt_of_mul_lt_mul_left (h1.trans_lt h2) (hp10.trans hp12.le))))

/-- Non-strict prevalence antimonotonicity of optimal binary negative mass when $Z_{n,2} \subseteq
Z_{n,1}$. -/
theorem optBinary_specificity_antimono_prevalence_of_subset {μ : Measure Ω} {P N : Ω → ℝ}
    (hN : IsProbDensity μ N) (hPm : Measurable P) (hNm : Measurable N)
    {p₁ p₂ : ℝ} (hp10 : 0 ≤ p₁) (hp12 : p₁ ≤ p₂) {Zp₁ Zn₁ Zp₂ Zn₂ : Set Ω}
    (hsplit₁ : IsBinaryTieSplit P N p₁ Zp₁ Zn₁)
    (hsplit₂ : IsBinaryTieSplit P N p₂ Zp₂ Zn₂) (hZn : Zn₂ ⊆ Zn₁) :
    (negMeasure μ N).real (optBinaryNeg P N p₂ Zn₂) ≤
      (negMeasure μ N).real (optBinaryNeg P N p₁ Zn₁) := by
  rcases eq_or_lt_of_le hp12 with rfl | hlt
  · have := isProbabilityMeasure_negMeasure hN
    refine measureReal_mono (fun r hr ↦ ?_) (measure_ne_top _ _)
    exact (mem_optBinaryNeg_iff.mp hr).elim (fun h ↦ mem_optBinaryNeg_iff.mpr (Or.inl h))
      fun h ↦ mem_optBinaryNeg_iff.mpr (Or.inr (hZn h))
  · exact optBinary_specificity_antimono_prevalence hN hPm hNm hp10 hlt hsplit₁ hsplit₂

/-- Section 6.2 (Eq. `\eqref{eq:ineq3}`): trimming $\D_P$ increases restricted specificity. -/
theorem trim_pos_increases_specificity {μ : Measure Ω} {N : Ω → ℝ} (hN : IsProbDensity μ N)
    {DP DP' DN : Set Ω} (hsub : DP' ⊆ DP) (hpos : 0 < (negMeasure μ N).real (DP' ∪ DN)) :
    restrictedSpecificity μ N DP DN ≤ restrictedSpecificity μ N DP' DN := by
  have := isProbabilityMeasure_negMeasure hN
  rw [restrictedSpecificity_def, restrictedSpecificity_def]
  exact div_le_div_of_nonneg_left measureReal_nonneg hpos
    (measureReal_mono (union_subset_union_left DN hsub) (measure_ne_top _ _))

/-- Section 6.2 (Eq. `\eqref{eq:ineq2}`): trimming $\D_N$ increases restricted sensitivity. -/
theorem trim_neg_increases_sensitivity {μ : Measure Ω} {P : Ω → ℝ} (hP : IsProbDensity μ P)
    {DP DN DN' : Set Ω} (hsub : DN' ⊆ DN) (hpos : 0 < (posMeasure μ P).real (DP ∪ DN')) :
    restrictedSensitivity μ P DP DN ≤ restrictedSensitivity μ P DP DN' := by
  have := isProbabilityMeasure_posMeasure hP
  rw [restrictedSensitivity_def, restrictedSensitivity_def]
  exact div_le_div_of_nonneg_left measureReal_nonneg hpos
    (measureReal_mono (union_subset_union_right DP hsub) (measure_ne_top _ _))

private lemma ae_mixtureDensity_zero_on_null {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) (h0 : mixtureMeasure μ P N p S = 0) :
    ∀ᵐ r ∂μ, r ∈ S → mixtureDensity P N p r = 0 := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  exact (ae_restrict_iff' hS).mp ((integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_ae hQ.ae_nonneg) hQ.integrable.integrableOn).mp
      (by rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hS, measureReal_def, h0,
        ENNReal.toReal_zero]))

omit [MeasurableSpace Ω] in
private lemma localAccuracy_le_optLocalAccuracy_at {P N : Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (DP DN : Set Ω) {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) :
    localAccuracy P N p DP DN r ≤ optLocalAccuracy P N p r := by
  have hQ : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  rw [optLocalAccuracy_apply]
  by_cases hrP : r ∈ DP
  · rw [localAccuracy_apply_pos hrP]; exact div_le_div_of_nonneg_right (le_max_left _ _) hQ
  · by_cases hrN : r ∈ DN
    · rw [localAccuracy_apply_neg hrP hrN]; exact div_le_div_of_nonneg_right (le_max_right _ _) hQ
    · rw [localAccuracy_apply_else hrP hrN]
      exact div_nonneg (le_max_of_le_left (mul_nonneg hp0 hPr)) hQ

private lemma integrable_localAccuracy_sub {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) (X : ℝ) :
    Integrable (fun r ↦ (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r) μ := by
  refine integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
    ((aemeasurable_localAccuracy hP.aemeasurable hN.aemeasurable p hDP hDN).sub
      aemeasurable_const) ⟨1 + |X|, ?_⟩ univ
  filter_upwards [hP.ae_nonneg, hN.ae_nonneg,
    mixtureDensity_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
    optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r hrP hrN hQ h1
  have hnn : 0 ≤ localAccuracy P N p DP DN r := by
    by_cases hrP' : r ∈ DP
    · rw [localAccuracy_apply_pos hrP']; exact div_nonneg (mul_nonneg hp0 hrP) hQ
    · by_cases hrN' : r ∈ DN
      · rw [localAccuracy_apply_neg hrP' hrN']
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hrN) hQ
      · rw [localAccuracy_apply_else hrP' hrN']
  have hle := (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN).trans h1
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn]; linarith)

private lemma setIntegral_localAccuracy_sub_eq {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0) (X : ℝ) :
    (∫ r in DP ∪ DN, (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) =
      p * (∫ r in DP, P r ∂μ) + (1 - p) * (∫ r in DN, N r ∂μ) -
        X * ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have h1 := integrable_localAccuracy_sub hP hN hp0 hp1 hDP hDN 0; simp only [sub_zero] at h1
  rw [← integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1 hDP hDN h_inter,
    ← integral_const_mul, ← integral_sub h1.integrableOn (hQ.integrable.const_mul X).integrableOn]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)

/-- Section 6.2 (Eq. `\eqref{eq:ineq1}`): two-waterline trimming below target accuracy
($Z_p \le X$, $Z_n \le X$) preserves target accuracy. -/
theorem trim_below_target_preserves_accuracy {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X zp zn : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hzp : zp ≤ X) (hzn : zn ≤ X) {DP DN : Set Ω} (hDP : MeasurableSet DP)
    (hDN : MeasurableSet DN) (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN) :
    let DP' := DP \ {r | optLocalAccuracy P N p r < zp}
    let DN' := DN \ {r | optLocalAccuracy P N p r < zn}
    X * (∫ r in DP' ∪ DN', mixtureDensity P N p r ∂μ) ≤
      p * (∫ r in DP', P r ∂μ) + (1 - p) * ∫ r in DN', N r ∂μ := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hZ := measurable_optLocalAccuracy hPm hNm p
  let DP' := DP \ {r | optLocalAccuracy P N p r < zp}
  let DN' := DN \ {r | optLocalAccuracy P N p r < zn}
  have hDP' : MeasurableSet DP' := hDP.diff (measurableSet_lt hZ measurable_const)
  have hDN' : MeasurableSet DN' := hDN.diff (measurableSet_lt hZ measurable_const)
  have h_inter' : mixtureMeasure μ P N p (DP' ∩ DN') = 0 :=
    measure_mono_null (inter_subset_inter sdiff_subset sdiff_subset) h_inter
  have hint := integrable_localAccuracy_sub hP hN hp0 hp1 hDP hDN X
  have hae_Q0 := ae_restrict_of_ae (μ := μ) (s := DP' ∪ DN')
    (ae_mixtureDensity_zero_on_null hP hN hp0 hp1 (hDP.inter hDN) h_inter)
  have h_agree : (∫ r in DP' ∪ DN', (localAccuracy P N p DP' DN' r - X) *
      mixtureDensity P N p r ∂μ) =
      ∫ r in DP' ∪ DN', (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hDP'.union hDN'), hae_Q0] with r hm hn
    by_cases hi : r ∈ DP ∩ DN
    · rw [hn hi, mul_zero, mul_zero]
    · by_cases hp : r ∈ DP'
      · rw [localAccuracy_apply_pos hp, localAccuracy_apply_pos hp.1]
      · have hn' := hm.resolve_left hp
        rw [localAccuracy_apply_neg hp hn', localAccuracy_apply_neg (fun h ↦ hi ⟨h, hn'.1⟩) hn'.1]
  have h_split := setIntegral_union disjoint_sdiff_self_right
    ((hDP.union hDN).diff (hDP'.union hDN')) hint.integrableOn hint.integrableOn
  rw [union_sdiff_cancel (union_subset_union sdiff_subset sdiff_subset)] at h_split
  have h_np : (∫ r in (DP ∪ DN) \ (DP' ∪ DN'),
      (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem ((hDP.union hDN).diff (hDP'.union hDN')),
      ae_restrict_of_ae hP.ae_nonneg, ae_restrict_of_ae hN.ae_nonneg,
      ae_restrict_of_ae hQ.ae_nonneg] with r hr hrP hrN hrQ
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) hrQ
    have hle := localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN
    rcases hr.1 with h1 | h2
    · exact hle.trans ((not_le.mp fun hge ↦ hr.2 (Or.inl ⟨h1, not_lt.mpr hge⟩)).le.trans hzp)
    · exact hle.trans ((not_le.mp fun hge ↦ hr.2 (Or.inr ⟨h2, not_lt.mpr hge⟩)).le.trans hzn)
  have h0 : (∫ r in DP ∪ DN,
      (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) = 0 := by
    rw [setIntegral_localAccuracy_sub_eq hP hN hp0 hp1 hDP hDN h_inter X,
      meetsAccuracyTarget_iff.mp htarget, sub_self]
  linarith [setIntegral_localAccuracy_sub_eq hP hN hp0 hp1 hDP' hDN' h_inter' X]

/-- Under positive trimmed mass, two-waterline trimming below target accuracy yields
$X \le \mathcal{L}[\D_P', \D_N']$. -/
theorem trim_below_target_preserves_avgAccuracy {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X zp zn : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hzp : zp ≤ X) (hzn : zn ≤ X) {DP DN : Set Ω} (hDP : MeasurableSet DP)
    (hDN : MeasurableSet DN) (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN)
    (hpos : 0 < ∫ r in (DP \ {r | optLocalAccuracy P N p r < zp}) ∪
      (DN \ {r | optLocalAccuracy P N p r < zn}), mixtureDensity P N p r ∂μ) :
    X ≤ avgAccuracy μ P N p (DP \ {r | optLocalAccuracy P N p r < zp})
      (DN \ {r | optLocalAccuracy P N p r < zn}) := by
  have hZ := measurable_optLocalAccuracy hPm hNm p
  have h_inter' : mixtureMeasure μ P N p ((DP \ {r | optLocalAccuracy P N p r < zp}) ∩
      (DN \ {r | optLocalAccuracy P N p r < zn})) = 0 :=
    measure_mono_null (inter_subset_inter sdiff_subset sdiff_subset) h_inter
  rw [avgAccuracy_eq_div hP hN hp0 hp1 (hDP.diff (measurableSet_lt hZ measurable_const))
    (hDN.diff (measurableSet_lt hZ measurable_const)) h_inter' hpos, le_div_iff₀ hpos]
  exact trim_below_target_preserves_accuracy hP hN hPm hNm hp0 hp1 hzp hzn hDP hDN h_inter htarget

private lemma negMeasure_real_sdiff_eq {μ : Measure Ω} {N : Ω → ℝ} (hN : IsProbDensity μ N)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : negMeasure μ N (DP ∩ DN) = 0) :
    (negMeasure μ N).real (DP ∪ DN) - ∫ r in DP, N r ∂μ = (negMeasure μ N).real DN := by
  have hN_int : (∫ r in DP ∩ DN, N r ∂μ) = 0 := by
    rw [← negMeasure_real_eq_setIntegral hN (hDP.inter hDN), measureReal_def, h_inter,
      ENNReal.toReal_zero]
  have h1 : (∫ r in DP ∪ DN, N r ∂μ) = (∫ r in DP, N r ∂μ) + ∫ r in DN \ DP, N r ∂μ := by
    simpa [union_sdiff_self] using setIntegral_union (s := DP) (t := DN \ DP)
      disjoint_sdiff_self_right (hDN.diff hDP)
      hN.integrable.integrableOn hN.integrable.integrableOn
  have h2 : (∫ r in DN, N r ∂μ) = (∫ r in DN ∩ DP, N r ∂μ) + ∫ r in DN \ DP, N r ∂μ := by
    simpa [inter_union_sdiff] using setIntegral_union (s := DN ∩ DP) (t := DN \ DP)
      (disjoint_sdiff_self_right.mono_left inter_subset_right) (hDN.diff hDP)
      hN.integrable.integrableOn hN.integrable.integrableOn
  rw [inter_comm DN DP, hN_int, zero_add] at h2
  rw [negMeasure_real_eq_setIntegral hN (hDP.union hDN), negMeasure_real_eq_setIntegral hN hDN]
  linarith

private lemma posMeasure_real_sdiff_eq {μ : Measure Ω} {P : Ω → ℝ} (hP : IsProbDensity μ P)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : posMeasure μ P (DP ∩ DN) = 0) :
    (posMeasure μ P).real (DP ∪ DN) - ∫ r in DN, P r ∂μ = (posMeasure μ P).real DP := by
  have hP_int : (∫ r in DP ∩ DN, P r ∂μ) = 0 := by
    rw [← posMeasure_real_eq_setIntegral hP (hDP.inter hDN), measureReal_def, h_inter,
      ENNReal.toReal_zero]
  have h1 : (∫ r in DP ∪ DN, P r ∂μ) = (∫ r in DN, P r ∂μ) + ∫ r in DP \ DN, P r ∂μ := by
    simpa [union_comm DN DP, union_sdiff_self] using setIntegral_union (s := DN) (t := DP \ DN)
      disjoint_sdiff_self_right (hDP.diff hDN)
      hP.integrable.integrableOn hP.integrable.integrableOn
  have h2 : (∫ r in DP, P r ∂μ) = (∫ r in DP ∩ DN, P r ∂μ) + ∫ r in DP \ DN, P r ∂μ := by
    simpa [inter_union_sdiff] using setIntegral_union (s := DP ∩ DN) (t := DP \ DN)
      (disjoint_sdiff_self_right.mono_left inter_subset_right) (hDP.diff hDN)
      hP.integrable.integrableOn hP.integrable.integrableOn
  rw [hP_int, zero_add] at h2
  rw [posMeasure_real_eq_setIntegral hP (hDP.union hDN), posMeasure_real_eq_setIntegral hP hDP]
  linarith

/-- Section 6.3 (line 432): at zero prevalence ($p = 0$), average accuracy reduces to restricted
specificity $S_p$. -/
theorem avgAccuracy_zero_eq_restrictedSpecificity {μ : Measure Ω} {P N : Ω → ℝ}
    (hN : IsProbDensity μ N) {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : negMeasure μ N (DP ∩ DN) = 0) (hN_pos : 0 < (negMeasure μ N).real (DP ∪ DN)) :
    avgAccuracy μ P N 0 DP DN = restrictedSpecificity μ N DP DN := by
  rw [avgAccuracy_def, condErrorRate_def, totalErrorRate_def]
  simp only [sub_zero, one_mul, zero_mul, integral_zero, add_zero, zero_add]
  rw [one_sub_div hN_pos.ne', negMeasure_real_sdiff_eq hN hDP hDN h_inter,
    restrictedSpecificity_def]

/-- Section 6.3 (line 432): at full prevalence ($p = 1$), average accuracy reduces to restricted
sensitivity $S_e$. -/
theorem avgAccuracy_one_eq_restrictedSensitivity {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : posMeasure μ P (DP ∩ DN) = 0) (hP_pos : 0 < (posMeasure μ P).real (DP ∪ DN)) :
    avgAccuracy μ P N 1 DP DN = restrictedSensitivity μ P DP DN := by
  rw [avgAccuracy_def, condErrorRate_def, totalErrorRate_def]
  simp only [sub_self, zero_mul, integral_zero, zero_add, one_mul, add_zero]
  rw [one_sub_div hP_pos.ne', posMeasure_real_sdiff_eq hP hDP hDN h_inter,
    restrictedSensitivity_def]

/-- Section 6.3 (line 432): as prevalence $p \to 0$, average accuracy converges to restricted
specificity $S_p$. -/
theorem tendsto_avgAccuracy_zero {μ : Measure Ω} {P N : Ω → ℝ}
    (hN : IsProbDensity μ N) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : negMeasure μ N (DP ∩ DN) = 0) (hN_pos : 0 < (negMeasure μ N).real (DP ∪ DN)) :
    Tendsto (fun p ↦ avgAccuracy μ P N p DP DN) (𝓝 0) (𝓝 (restrictedSpecificity μ N DP DN)) := by
  have h0 := avgAccuracy_zero_eq_restrictedSpecificity (P := P) hN hDP hDN h_inter hN_pos
  have heq : (fun p : ℝ ↦ avgAccuracy μ P N p DP DN) = fun p ↦
      1 - ((1 - p) * (∫ r in DP, N r ∂μ) + p * (∫ r in DN, P r ∂μ)) /
        (p * (posMeasure μ P).real (DP ∪ DN) + (1 - p) * (negMeasure μ N).real (DP ∪ DN)) := by
    ext p; rw [avgAccuracy_def, condErrorRate_def, totalErrorRate_def,
      integral_const_mul, integral_const_mul]
  have hcont : ContinuousAt (fun p : ℝ ↦
      1 - ((1 - p) * (∫ r in DP, N r ∂μ) + p * (∫ r in DN, P r ∂μ)) /
        (p * (posMeasure μ P).real (DP ∪ DN) +
          (1 - p) * (negMeasure μ N).real (DP ∪ DN))) 0 := by
    fun_prop (disch := simp [hN_pos.ne'])
  rw [← h0, congrFun heq 0]; exact heq ▸ hcont.tendsto

/-- Section 6.3 (line 432): as prevalence $p \to 1$, average accuracy converges to restricted
sensitivity $S_e$. -/
theorem tendsto_avgAccuracy_one {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : posMeasure μ P (DP ∩ DN) = 0) (hP_pos : 0 < (posMeasure μ P).real (DP ∪ DN)) :
    Tendsto (fun p ↦ avgAccuracy μ P N p DP DN) (𝓝 1) (𝓝 (restrictedSensitivity μ P DP DN)) := by
  have h1 := avgAccuracy_one_eq_restrictedSensitivity (N := N) hP hDP hDN h_inter hP_pos
  have heq : (fun p : ℝ ↦ avgAccuracy μ P N p DP DN) = fun p ↦
      1 - ((1 - p) * (∫ r in DP, N r ∂μ) + p * (∫ r in DN, P r ∂μ)) /
        (p * (posMeasure μ P).real (DP ∪ DN) + (1 - p) * (negMeasure μ N).real (DP ∪ DN)) := by
    ext p; rw [avgAccuracy_def, condErrorRate_def, totalErrorRate_def,
      integral_const_mul, integral_const_mul]
  have hcont : ContinuousAt (fun p : ℝ ↦
      1 - ((1 - p) * (∫ r in DP, N r ∂μ) + p * (∫ r in DN, P r ∂μ)) /
        (p * (posMeasure μ P).real (DP ∪ DN) +
          (1 - p) * (negMeasure μ N).real (DP ∪ DN))) 1 := by
    fun_prop (disch := simp [hP_pos.ne'])
  rw [← h1, congrFun heq 1]; exact heq ▸ hcont.tendsto

end PrevalenceAndTrimming

end Papers.arxiv_2202_00494

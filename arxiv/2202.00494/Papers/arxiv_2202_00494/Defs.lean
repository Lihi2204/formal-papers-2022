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

public import PaperLib.InformationTheory.Renyi.Salicru
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Diagnostic Classification Domains, Local Accuracy, and Bathtub Definitions

Core measure-theoretic definitions and foundational identities for prevalence-weighted binary and
ternary diagnostic classification with an indeterminate (hold-out) class, built on
`InformationTheory.IsProbDensity`.

## Main declarations

- `posMeasure`, `negMeasure`, `mixtureDensity`, `mixtureMeasure`: positive, negative, and
  prevalence-weighted mixture distributions.
- `IsClassificationDomains`, `totalErrorRate`, `condErrorRate`, `avgAccuracy`,
  `MeetsAccuracyTarget`, `holdoutMass`: valid ternary classification partitions, conditional error
  rate, average accuracy, target-accuracy constraint, and indeterminate mass objective.
- `tieLocus`, `IsBinaryTieSplit`, `optBinaryPos`, `optBinaryNeg`, `localAccuracy`,
  `optLocalAccuracy`: equal-odds locus, optimal binary domains, and local accuracy.
- `bathtubHoldout`, `bathtubPos`, `bathtubNeg`, `thresholdLevelSet`, `thresholdNumerator`,
  `thresholdBalance`: bathtub hold-out constructions and threshold balance functionals.

## Source correspondence

Formalizes Section 3 (, Eqs. `\eqref{eq:mup}`–`\eqref{eq:zdef}`) and
Appendix A (, Eqs. (466)–(474)) of `antibody_holdout_4_01.tex`
(`arXiv:2202.00494v1`).

## Formalization notes

None in the core definitions; see `README.md#formalization-notes` for proof-text discrepancies
analyzed in `Errata`.
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2202_00494

section ProbabilityDensities

variable {Ω : Type*}

/-- Positive-class probability measure $\mu_P(S) = \int_S P(\mathbf{r})\,d\mu(\mathbf{r})$. -/
noncomputable def posMeasure [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun r ↦ ENNReal.ofReal (P r))

lemma posMeasure_def [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → ℝ) :
    posMeasure μ P = μ.withDensity (fun r ↦ ENNReal.ofReal (P r)) := (rfl)

/-- Negative-class probability measure $\mu_N(S) = \int_S N(\mathbf{r})\,d\mu(\mathbf{r})$. -/
noncomputable def negMeasure [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun r ↦ ENNReal.ofReal (N r))

lemma negMeasure_def [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℝ) :
    negMeasure μ N = μ.withDensity (fun r ↦ ENNReal.ofReal (N r)) := (rfl)

/-- Prevalence-weighted test mixture density
$Q(\mathbf{r}) = p P(\mathbf{r}) + (1-p) N(\mathbf{r})$. -/
def mixtureDensity (P N : Ω → ℝ) (p : ℝ) (r : Ω) : ℝ :=
  p * P r + (1 - p) * N r

lemma mixtureDensity_def (P N : Ω → ℝ) (p : ℝ) :
    mixtureDensity P N p = fun r ↦ p * P r + (1 - p) * N r := (rfl)

@[simp]
lemma mixtureDensity_apply (P N : Ω → ℝ) (p : ℝ) (r : Ω) :
    mixtureDensity P N p r = p * P r + (1 - p) * N r := (rfl)

/-- Prevalence-weighted test mixture measure $\mu_Q = Q \cdot \mu$. -/
noncomputable def mixtureMeasure [MeasurableSpace Ω] (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) :
    Measure Ω :=
  μ.withDensity (fun r ↦ ENNReal.ofReal (mixtureDensity P N p r))

lemma mixtureMeasure_def [MeasurableSpace Ω] (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) :
    mixtureMeasure μ P N p =
      μ.withDensity (fun r ↦ ENNReal.ofReal (mixtureDensity P N p r)) := (rfl)

lemma measurable_mixtureDensity [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) :
    Measurable (mixtureDensity P N p) := by
  rw [mixtureDensity_def]
  exact (hP.const_mul p).add (hN.const_mul (1 - p))

lemma aemeasurable_mixtureDensity [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : AEMeasurable P μ) (hN : AEMeasurable N μ) (p : ℝ) :
    AEMeasurable (mixtureDensity P N p) μ := by
  rw [mixtureDensity_def]
  exact (hP.const_mul p).add (hN.const_mul (1 - p))

lemma mixtureDensity_nonneg {P N : Ω → ℝ} (hP : ∀ r, 0 ≤ P r) (hN : ∀ r, 0 ≤ N r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Ω) :
    0 ≤ mixtureDensity P N p r := by
  rw [mixtureDensity_apply]
  exact add_nonneg (mul_nonneg hp0 (hP r)) (mul_nonneg (sub_nonneg.mpr hp1) (hN r))

lemma mixtureDensity_ae_nonneg [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : ∀ᵐ r ∂μ, 0 ≤ P r) (hN : ∀ᵐ r ∂μ, 0 ≤ N r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ r ∂μ, 0 ≤ mixtureDensity P N p r := by
  filter_upwards [hP, hN] with r hrP hrN
  rw [mixtureDensity_apply]
  exact add_nonneg (mul_nonneg hp0 hrP) (mul_nonneg (sub_nonneg.mpr hp1) hrN)

lemma integrable_mixtureDensity [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : Integrable P μ) (hN : Integrable N μ) (p : ℝ) :
    Integrable (mixtureDensity P N p) μ := by
  rw [mixtureDensity_def]
  exact (hP.const_mul p).add (hN.const_mul (1 - p))

lemma isProbDensity_mixtureDensity [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDensity μ (mixtureDensity P N p) := by
  refine isProbDensity_iff.mpr ⟨aemeasurable_mixtureDensity hP.aemeasurable hN.aemeasurable p,
    mixtureDensity_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
    integrable_mixtureDensity hP.integrable hN.integrable p, ?_⟩
  rw [mixtureDensity_def,
    integral_add (hP.integrable.const_mul p) (hN.integrable.const_mul (1 - p)),
    integral_const_mul, integral_const_mul, hP.integral_eq_one, hN.integral_eq_one]
  ring

lemma isProbabilityMeasure_posMeasure [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℝ}
    (hP : IsProbDensity μ P) : IsProbabilityMeasure (posMeasure μ P) := by
  rw [posMeasure_def]
  exact hP.isProbabilityMeasure_withDensity

lemma isProbabilityMeasure_negMeasure [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℝ}
    (hN : IsProbDensity μ N) : IsProbabilityMeasure (negMeasure μ N) := by
  rw [negMeasure_def]
  exact hN.isProbabilityMeasure_withDensity

lemma isProbabilityMeasure_mixtureMeasure [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (mixtureMeasure μ P N p) := by
  rw [mixtureMeasure_def]
  exact (isProbDensity_mixtureDensity hP hN hp0 hp1).isProbabilityMeasure_withDensity

private lemma withDensity_ofReal_real_eq_setIntegral [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf_nn : ∀ᵐ r ∂μ, 0 ≤ f r) (hf_int : Integrable f μ) {s : Set Ω}
    (hs : MeasurableSet s) :
    (μ.withDensity fun r ↦ ENNReal.ofReal (f r)).real s = ∫ r in s, f r ∂μ := by
  rw [measureReal_def, withDensity_apply _ hs]
  have hf_res : ∀ᵐ r ∂(μ.restrict s), 0 ≤ f r := ae_restrict_of_ae hf_nn
  have h_eq : (∫⁻ r in s, ENNReal.ofReal (f r) ∂μ) = ENNReal.ofReal (∫ r in s, f r ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn hf_res).symm
  rw [h_eq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_res)]

lemma posMeasure_real_eq_setIntegral [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℝ}
    (hP : IsProbDensity μ P) {s : Set Ω} (hs : MeasurableSet s) :
    (posMeasure μ P).real s = ∫ r in s, P r ∂μ := by
  rw [posMeasure_def]
  exact withDensity_ofReal_real_eq_setIntegral hP.ae_nonneg hP.integrable hs

lemma negMeasure_real_eq_setIntegral [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℝ}
    (hN : IsProbDensity μ N) {s : Set Ω} (hs : MeasurableSet s) :
    (negMeasure μ N).real s = ∫ r in s, N r ∂μ := by
  rw [negMeasure_def]
  exact withDensity_ofReal_real_eq_setIntegral hN.ae_nonneg hN.integrable hs

lemma mixtureMeasure_real_eq_setIntegral [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) :
    (mixtureMeasure μ P N p).real s = ∫ r in s, mixtureDensity P N p r ∂μ := by
  rw [mixtureMeasure_def]
  exact withDensity_ofReal_real_eq_setIntegral
    (mixtureDensity_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1)
    (integrable_mixtureDensity hP.integrable hN.integrable p) hs

lemma mixtureMeasure_eq_add_smul [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : AEMeasurable P μ) (hN : AEMeasurable N μ)
    (hP_nn : ∀ᵐ r ∂μ, 0 ≤ P r) (hN_nn : ∀ᵐ r ∂μ, 0 ≤ N r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mixtureMeasure μ P N p =
      ENNReal.ofReal p • posMeasure μ P + ENNReal.ofReal (1 - p) • negMeasure μ N := by
  let P' : Ω → ℝ := fun r ↦ max 0 (hP.mk P r)
  let N' : Ω → ℝ := fun r ↦ max 0 (hN.mk N r)
  have hP'_m : Measurable P' := measurable_const.max hP.measurable_mk
  have hN'_m : Measurable N' := measurable_const.max hN.measurable_mk
  have hP'_nn : ∀ r, 0 ≤ P' r := fun _ ↦ le_max_left _ _
  have hN'_nn : ∀ r, 0 ≤ N' r := fun _ ↦ le_max_left _ _
  have hP_ae : P =ᵐ[μ] P' := by
    filter_upwards [hP.ae_eq_mk, hP_nn] with r hr hnn
    dsimp only [P']
    rw [← hr, max_eq_right hnn]
  have hN_ae : N =ᵐ[μ] N' := by
    filter_upwards [hN.ae_eq_mk, hN_nn] with r hr hnn
    dsimp only [N']
    rw [← hr, max_eq_right hnn]
  have hQ_ae : mixtureDensity P N p =ᵐ[μ] mixtureDensity P' N' p := by
    filter_upwards [hP_ae, hN_ae] with r hrP hrN
    simp only [mixtureDensity_apply, hrP, hrN]
  have hpos_eq : posMeasure μ P = posMeasure μ P' :=
    withDensity_congr_ae (hP_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hneg_eq : negMeasure μ N = negMeasure μ N' :=
    withDensity_congr_ae (hN_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hmix_eq : mixtureMeasure μ P N p = mixtureMeasure μ P' N' p :=
    withDensity_congr_ae (hQ_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hp_meas : Measurable (fun r ↦ ENNReal.ofReal (P' r)) := hP'_m.ennreal_ofReal
  have hn_meas : Measurable (fun r ↦ ENNReal.ofReal (N' r)) := hN'_m.ennreal_ofReal
  have h_fun : (fun r ↦ ENNReal.ofReal (mixtureDensity P' N' p r)) =
      (fun r ↦ ENNReal.ofReal p * ENNReal.ofReal (P' r)) +
        (fun r ↦ ENNReal.ofReal (1 - p) * ENNReal.ofReal (N' r)) := by
    ext r
    rw [Pi.add_apply, mixtureDensity_apply,
      ENNReal.ofReal_add (mul_nonneg hp0 (hP'_nn r)) (mul_nonneg (sub_nonneg.mpr hp1) (hN'_nn r)),
      ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
  rw [hmix_eq, hpos_eq, hneg_eq, mixtureMeasure_def, h_fun,
    withDensity_add_left (hp_meas.const_mul _),
    show (fun r ↦ ENNReal.ofReal p * ENNReal.ofReal (P' r)) =
      ENNReal.ofReal p • fun r ↦ ENNReal.ofReal (P' r) from rfl,
    show (fun r ↦ ENNReal.ofReal (1 - p) * ENNReal.ofReal (N' r)) =
      ENNReal.ofReal (1 - p) • fun r ↦ ENNReal.ofReal (N' r) from rfl,
    withDensity_smul _ hp_meas, withDensity_smul _ hn_meas, posMeasure_def, negMeasure_def]

lemma mixtureMeasure_real_eq_add_smul [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) :
    (mixtureMeasure μ P N p).real s =
      p * (posMeasure μ P).real s + (1 - p) * (negMeasure μ N).real s := by
  rw [mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hs,
    posMeasure_real_eq_setIntegral hP hs, negMeasure_real_eq_setIntegral hN hs]
  rw [mixtureDensity_def,
    integral_add (hP.integrable.integrableOn.const_mul p)
      (hN.integrable.integrableOn.const_mul (1 - p)),
    integral_const_mul, integral_const_mul]

lemma mixtureMeasure_apply_eq_zero_iff [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : AEMeasurable P μ) (hN : AEMeasurable N μ)
    (hP_nn : ∀ᵐ r ∂μ, 0 ≤ P r) (hN_nn : ∀ᵐ r ∂μ, 0 ≤ N r)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s : Set Ω) :
    mixtureMeasure μ P N p s = 0 ↔ posMeasure μ P s = 0 ∧ negMeasure μ N s = 0 := by
  rw [mixtureMeasure_eq_add_smul hP hN hP_nn hN_nn hp0.le hp1.le]
  simp [ENNReal.ofReal_eq_zero, hp0.not_ge, (sub_pos.mpr hp1).not_ge]

lemma setIntegral_mul_mixtureDensity [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : Ω → ℝ} (hg_meas : AEMeasurable g μ) (hg_bdd : ∃ C, ∀ᵐ r ∂μ, |g r| ≤ C) (s : Set Ω) :
    IntegrableOn (fun r ↦ g r * mixtureDensity P N p r) s μ := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  refine Integrable.integrableOn (Integrable.mono' (hQ.integrable.const_mul C)
    (hg_meas.mul hQ.aemeasurable).aestronglyMeasurable ?_)
  filter_upwards [hC, hQ.ae_nonneg] with r hCr hQr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hQr]
  exact mul_le_mul_of_nonneg_right hCr hQr

end ProbabilityDensities

section ClassificationAndError

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A ternary classification scheme $(\mathcal{D}_P, \mathcal{D}_N, \mathcal{D}_h)$ satisfying
normalization $\mu_P(\mathcal{D}_P \cup \mathcal{D}_N \cup \mathcal{D}_h) =
\mu_N(\mathcal{D}_P \cup \mathcal{D}_N \cup \mathcal{D}_h) = 1$ and pairwise $\mu_P,\mu_N$-null
overlap (`\eqref{eq:normalization}`–`\eqref{eq:disjoint}`). -/
def IsClassificationDomains (μ : Measure Ω) (P N : Ω → ℝ) (DP DN Dh : Set Ω) : Prop :=
  MeasurableSet DP ∧ MeasurableSet DN ∧ MeasurableSet Dh ∧
  posMeasure μ P (DP ∪ DN ∪ Dh) = 1 ∧
  negMeasure μ N (DP ∪ DN ∪ Dh) = 1 ∧
  posMeasure μ P (DP ∩ DN) = 0 ∧
  posMeasure μ P (DP ∩ Dh) = 0 ∧
  posMeasure μ P (DN ∩ Dh) = 0 ∧
  negMeasure μ N (DP ∩ DN) = 0 ∧
  negMeasure μ N (DP ∩ Dh) = 0 ∧
  negMeasure μ N (DN ∩ Dh) = 0

lemma isClassificationDomains_def (μ : Measure Ω) (P N : Ω → ℝ) (DP DN Dh : Set Ω) :
    IsClassificationDomains μ P N DP DN Dh =
      (MeasurableSet DP ∧ MeasurableSet DN ∧ MeasurableSet Dh ∧
        posMeasure μ P (DP ∪ DN ∪ Dh) = 1 ∧
        negMeasure μ N (DP ∪ DN ∪ Dh) = 1 ∧
        posMeasure μ P (DP ∩ DN) = 0 ∧
        posMeasure μ P (DP ∩ Dh) = 0 ∧
        posMeasure μ P (DN ∩ Dh) = 0 ∧
        negMeasure μ N (DP ∩ DN) = 0 ∧
        negMeasure μ N (DP ∩ Dh) = 0 ∧
        negMeasure μ N (DN ∩ Dh) = 0) := (rfl)

@[simp]
lemma isClassificationDomains_iff {μ : Measure Ω} {P N : Ω → ℝ} {DP DN Dh : Set Ω} :
    IsClassificationDomains μ P N DP DN Dh ↔
      MeasurableSet DP ∧ MeasurableSet DN ∧ MeasurableSet Dh ∧
      posMeasure μ P (DP ∪ DN ∪ Dh) = 1 ∧
      negMeasure μ N (DP ∪ DN ∪ Dh) = 1 ∧
      posMeasure μ P (DP ∩ DN) = 0 ∧
      posMeasure μ P (DP ∩ Dh) = 0 ∧
      posMeasure μ P (DN ∩ Dh) = 0 ∧
      negMeasure μ N (DP ∩ DN) = 0 ∧
      negMeasure μ N (DP ∩ Dh) = 0 ∧
      negMeasure μ N (DN ∩ Dh) = 0 := (Iff.rfl)

lemma IsClassificationDomains.measurable_pos {μ : Measure Ω} {P N : Ω → ℝ} {DP DN Dh : Set Ω}
    (h : IsClassificationDomains μ P N DP DN Dh) : MeasurableSet DP := h.1

lemma IsClassificationDomains.measurable_neg {μ : Measure Ω} {P N : Ω → ℝ} {DP DN Dh : Set Ω}
    (h : IsClassificationDomains μ P N DP DN Dh) : MeasurableSet DN := h.2.1

lemma IsClassificationDomains.measurable_holdout {μ : Measure Ω} {P N : Ω → ℝ} {DP DN Dh : Set Ω}
    (h : IsClassificationDomains μ P N DP DN Dh) : MeasurableSet Dh := h.2.2.1

lemma IsClassificationDomains.mixtureMeasure_inter_pos_neg {μ : Measure Ω} {P N : Ω → ℝ}
    {DP DN Dh : Set Ω} (hP : AEMeasurable P μ) (hN : AEMeasurable N μ)
    (hP_nn : ∀ᵐ r ∂μ, 0 ≤ P r) (hN_nn : ∀ᵐ r ∂μ, 0 ≤ N r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : IsClassificationDomains μ P N DP DN Dh) :
    mixtureMeasure μ P N p (DP ∩ DN) = 0 := by
  rw [mixtureMeasure_eq_add_smul hP hN hP_nn hN_nn hp0 hp1]
  simp [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1]

lemma IsClassificationDomains.mixtureMeasure_union_eq_one {μ : Measure Ω} {P N : Ω → ℝ}
    {DP DN Dh : Set Ω} (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : IsClassificationDomains μ P N DP DN Dh) :
    mixtureMeasure μ P N p (DP ∪ DN ∪ Dh) = 1 := by
  rw [mixtureMeasure_eq_add_smul hP.aemeasurable hN.aemeasurable hP.ae_nonneg hN.ae_nonneg hp0 hp1]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    h.2.2.2.1, h.2.2.2.2.1, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

lemma IsClassificationDomains.mixtureMeasure_classified_add_holdout {μ : Measure Ω} {P N : Ω → ℝ}
    {DP DN Dh : Set Ω} (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : IsClassificationDomains μ P N DP DN Dh) :
    (mixtureMeasure μ P N p).real (DP ∪ DN) + (mixtureMeasure μ P N p).real Dh = 1 := by
  have := isProbabilityMeasure_mixtureMeasure hP hN hp0 hp1
  have hP0 : posMeasure μ P ((DP ∪ DN) ∩ Dh) = 0 := by
    rw [Set.union_inter_distrib_right]
    exact measure_union_null h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
  have hN0 : negMeasure μ N ((DP ∪ DN) ∩ Dh) = 0 := by
    rw [Set.union_inter_distrib_right]
    exact measure_union_null h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2
  have h_inter : mixtureMeasure μ P N p ((DP ∪ DN) ∩ Dh) = 0 := by
    rw [mixtureMeasure_eq_add_smul hP.aemeasurable hN.aemeasurable hP.ae_nonneg hN.ae_nonneg
      hp0 hp1]
    simp [hP0, hN0]
  have h_union := measureReal_union_add_inter (μ := mixtureMeasure μ P N p)
    (s := DP ∪ DN) h.measurable_holdout
  rw [measureReal_def, measureReal_def, h_inter, ENNReal.toReal_zero, add_zero,
    h.mixtureMeasure_union_eq_one hP hN hp0 hp1, ENNReal.toReal_one] at h_union
  exact h_union.symm

/-- Total unconditional error rate $\mathcal{E}[\mathcal{D}_P,\mathcal{D}_N] =
\int_{\mathcal{D}_P} (1-p)N + \int_{\mathcal{D}_N} pP$ (`\eqref{eq:notnormederror}`). -/
noncomputable def totalErrorRate (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ)
    (DP DN : Set Ω) : ℝ :=
  (∫ r in DP, (1 - p) * N r ∂μ) + ∫ r in DN, p * P r ∂μ

lemma totalErrorRate_def (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) :
    totalErrorRate μ P N p DP DN =
      (∫ r in DP, (1 - p) * N r ∂μ) + ∫ r in DN, p * P r ∂μ := (rfl)

/-- Conditional (restricted) error rate $\mathcal{E}_r[\mathcal{D}_P,\mathcal{D}_N] =
\mathcal{E}[\mathcal{D}_P,\mathcal{D}_N] / (p\mu_P(\mathcal{D}) + (1-p)\mu_N(\mathcal{D}))$
for $\mathcal{D} = \mathcal{D}_P \cup \mathcal{D}_N$ (`\eqref{eq:normalized}`). -/
noncomputable def condErrorRate (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) : ℝ :=
  totalErrorRate μ P N p DP DN /
    (p * (posMeasure μ P).real (DP ∪ DN) + (1 - p) * (negMeasure μ N).real (DP ∪ DN))

lemma condErrorRate_def (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) :
    condErrorRate μ P N p DP DN =
      totalErrorRate μ P N p DP DN /
        (p * (posMeasure μ P).real (DP ∪ DN) + (1 - p) * (negMeasure μ N).real (DP ∪ DN)) :=
  (rfl)

/-- Average accuracy restricted to classified samples, $\mathcal{L}[\mathcal{D}_P,\mathcal{D}_N]
= 1 - \mathcal{E}_r[\mathcal{D}_P,\mathcal{D}_N]$. -/
noncomputable def avgAccuracy (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) : ℝ :=
  1 - condErrorRate μ P N p DP DN

lemma avgAccuracy_def (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) :
    avgAccuracy μ P N p DP DN = 1 - condErrorRate μ P N p DP DN := (rfl)

/-- Target average accuracy constraint (`\eqref{eq:constraint}`):
$p \int_{\mathcal{D}_P} P + (1-p) \int_{\mathcal{D}_N} N =
X \int_{\mathcal{D}_P \cup \mathcal{D}_N} Q$. -/
def MeetsAccuracyTarget (μ : Measure Ω) (P N : Ω → ℝ) (p X : ℝ) (DP DN : Set Ω) : Prop :=
  p * (∫ r in DP, P r ∂μ) + (1 - p) * (∫ r in DN, N r ∂μ) =
    X * ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ

lemma meetsAccuracyTarget_def (μ : Measure Ω) (P N : Ω → ℝ) (p X : ℝ) (DP DN : Set Ω) :
    MeetsAccuracyTarget μ P N p X DP DN =
      (p * (∫ r in DP, P r ∂μ) + (1 - p) * (∫ r in DN, N r ∂μ) =
        X * ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ) := (rfl)

@[simp]
lemma meetsAccuracyTarget_iff {μ : Measure Ω} {P N : Ω → ℝ} {p X : ℝ} {DP DN : Set Ω} :
    MeetsAccuracyTarget μ P N p X DP DN ↔
      p * (∫ r in DP, P r ∂μ) + (1 - p) * (∫ r in DN, N r ∂μ) =
        X * ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := (Iff.rfl)

/-- Hold-out probability mass objective $\mathcal{H}[\mathcal{D}_h] = \int_{\mathcal{D}_h} Q$
(`\eqref{eq:objective}`). -/
noncomputable def holdoutMass (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (Dh : Set Ω) : ℝ :=
  ∫ r in Dh, mixtureDensity P N p r ∂μ

lemma holdoutMass_def (μ : Measure Ω) (P N : Ω → ℝ) (p : ℝ) (Dh : Set Ω) :
    holdoutMass μ P N p Dh = ∫ r in Dh, mixtureDensity P N p r ∂μ := (rfl)

lemma holdoutMass_nonneg {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : ∀ r, 0 ≤ P r) (hN : ∀ r, 0 ≤ N r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Dh : Set Ω} (hDh : MeasurableSet Dh) :
    0 ≤ holdoutMass μ P N p Dh :=
  setIntegral_nonneg hDh fun r _ ↦ mixtureDensity_nonneg hP hN hp0 hp1 r

lemma holdoutMass_eq_one_sub {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN Dh : Set Ω} (h : IsClassificationDomains μ P N DP DN Dh) :
    holdoutMass μ P N p Dh = 1 - ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := by
  rw [holdoutMass_def, ← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 h.measurable_holdout,
    ← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 (h.measurable_pos.union h.measurable_neg)]
  linarith [h.mixtureMeasure_classified_add_holdout hP hN hp0 hp1]

end ClassificationAndError

section BinaryAndBathtub

variable {Ω : Type*}

/-- Equal-odds locus $\mathcal{Z}_{1/2} = \{\mathbf{r} : p P(\mathbf{r}) = (1-p) N(\mathbf{r})\}$.
-/
def tieLocus (P N : Ω → ℝ) (p : ℝ) : Set Ω :=
  {r | p * P r = (1 - p) * N r}

lemma tieLocus_def (P N : Ω → ℝ) (p : ℝ) :
    tieLocus P N p = {r | p * P r = (1 - p) * N r} := (rfl)

@[simp]
lemma mem_tieLocus_iff {P N : Ω → ℝ} {p : ℝ} {r : Ω} :
    r ∈ tieLocus P N p ↔ p * P r = (1 - p) * N r := (Iff.rfl)

lemma measurableSet_tieLocus [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) :
    MeasurableSet (tieLocus P N p) := by
  rw [tieLocus_def]
  exact measurableSet_eq_fun (hP.const_mul p) (hN.const_mul (1 - p))

/-- A measurable partition $(Z_p, Z_n)$ of the tie locus $\mathcal{Z}_{1/2}$. -/
def IsBinaryTieSplit [MeasurableSpace Ω] (P N : Ω → ℝ) (p : ℝ) (Zp Zn : Set Ω) : Prop :=
  MeasurableSet Zp ∧ MeasurableSet Zn ∧ Disjoint Zp Zn ∧ Zp ∪ Zn = tieLocus P N p

lemma isBinaryTieSplit_def [MeasurableSpace Ω] (P N : Ω → ℝ) (p : ℝ) (Zp Zn : Set Ω) :
    IsBinaryTieSplit P N p Zp Zn =
      (MeasurableSet Zp ∧ MeasurableSet Zn ∧ Disjoint Zp Zn ∧ Zp ∪ Zn = tieLocus P N p) := (rfl)

@[simp]
lemma isBinaryTieSplit_iff [MeasurableSpace Ω] {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω} :
    IsBinaryTieSplit P N p Zp Zn ↔
      MeasurableSet Zp ∧ MeasurableSet Zn ∧ Disjoint Zp Zn ∧ Zp ∪ Zn = tieLocus P N p := (Iff.rfl)

lemma isBinaryTieSplit_tieLocus_empty [MeasurableSpace Ω] (P N : Ω → ℝ) (p : ℝ)
    (hP : Measurable P) (hN : Measurable N) :
    IsBinaryTieSplit P N p (tieLocus P N p) ∅ :=
  ⟨measurableSet_tieLocus hP hN p, MeasurableSet.empty, disjoint_empty _, union_empty _⟩

/-- Optimal unconstrained positive classification domain
$D_P^\star = \{\mathbf{r} : p P(\mathbf{r}) > (1-p) N(\mathbf{r})\} \cup Z_p$
(`\eqref{eq:newposopt}`). -/
def optBinaryPos (P N : Ω → ℝ) (p : ℝ) (Zp : Set Ω) : Set Ω :=
  {r | (1 - p) * N r < p * P r} ∪ Zp

lemma optBinaryPos_def (P N : Ω → ℝ) (p : ℝ) (Zp : Set Ω) :
    optBinaryPos P N p Zp = {r | (1 - p) * N r < p * P r} ∪ Zp := (rfl)

@[simp]
lemma mem_optBinaryPos_iff {P N : Ω → ℝ} {p : ℝ} {Zp : Set Ω} {r : Ω} :
    r ∈ optBinaryPos P N p Zp ↔ (1 - p) * N r < p * P r ∨ r ∈ Zp := (Iff.rfl)

/-- Optimal unconstrained negative classification domain
$D_N^\star = \{\mathbf{r} : (1-p) N(\mathbf{r}) > p P(\mathbf{r})\} \cup Z_n$
(`\eqref{eq:newnegopt}`). -/
def optBinaryNeg (P N : Ω → ℝ) (p : ℝ) (Zn : Set Ω) : Set Ω :=
  {r | p * P r < (1 - p) * N r} ∪ Zn

lemma optBinaryNeg_def (P N : Ω → ℝ) (p : ℝ) (Zn : Set Ω) :
    optBinaryNeg P N p Zn = {r | p * P r < (1 - p) * N r} ∪ Zn := (rfl)

@[simp]
lemma mem_optBinaryNeg_iff {P N : Ω → ℝ} {p : ℝ} {Zn : Set Ω} {r : Ω} :
    r ∈ optBinaryNeg P N p Zn ↔ p * P r < (1 - p) * N r ∨ r ∈ Zn := (Iff.rfl)

lemma measurableSet_optBinaryPos [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) {Zp : Set Ω} (hZp : MeasurableSet Zp) :
    MeasurableSet (optBinaryPos P N p Zp) := by
  rw [optBinaryPos_def]
  exact (measurableSet_lt (hN.const_mul (1 - p)) (hP.const_mul p)).union hZp

lemma measurableSet_optBinaryNeg [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) {Zn : Set Ω} (hZn : MeasurableSet Zn) :
    MeasurableSet (optBinaryNeg P N p Zn) := by
  rw [optBinaryNeg_def]
  exact (measurableSet_lt (hP.const_mul p) (hN.const_mul (1 - p))).union hZn

lemma disjoint_optBinary [MeasurableSpace Ω] {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) :
    Disjoint (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) := by
  rw [disjoint_left]
  intro r hrP hrN
  have h_tieP : ∀ x ∈ Zp, p * P x = (1 - p) * N x := fun x hx ↦
    (mem_tieLocus_iff.mp (hsplit.2.2.2 ▸ Or.inl hx))
  have h_tieN : ∀ x ∈ Zn, p * P x = (1 - p) * N x := fun x hx ↦
    (mem_tieLocus_iff.mp (hsplit.2.2.2 ▸ Or.inr hx))
  rw [mem_optBinaryPos_iff] at hrP
  rw [mem_optBinaryNeg_iff] at hrN
  rcases hrP with hgt | hZp <;> rcases hrN with hlt | hZn
  · exact (lt_asymm hgt hlt).elim
  · exact (ne_of_gt hgt) (h_tieN r hZn)
  · exact (ne_of_lt hlt) (h_tieP r hZp)
  · exact hsplit.2.2.1.le_bot ⟨hZp, hZn⟩

lemma optBinary_union_eq_univ [MeasurableSpace Ω] {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) :
    optBinaryPos P N p Zp ∪ optBinaryNeg P N p Zn = univ := by
  ext r
  simp only [mem_union, mem_optBinaryPos_iff, mem_optBinaryNeg_iff, mem_univ, iff_true]
  rcases lt_trichotomy (p * P r) ((1 - p) * N r) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · have hr : r ∈ Zp ∪ Zn := hsplit.2.2.2.symm ▸ mem_tieLocus_iff.mpr heq
    rcases hr with hrp | hrn
    · exact Or.inl (Or.inr hrp)
    · exact Or.inr (Or.inr hrn)
  · exact Or.inl (Or.inl hgt)

/-- Local accuracy $Z(\mathbf{r}, D_P, D_N)$ (`\eqref{eq:boundary}` display on line 207):
equals $p P(\mathbf{r})/Q(\mathbf{r})$ on $D_P$, $(1-p) N(\mathbf{r})/Q(\mathbf{r})$ on
$D_N \setminus D_P$, and $0$ off $D_P \cup D_N$. -/
noncomputable def localAccuracy (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) (r : Ω) : ℝ :=
  DP.indicator (fun x ↦ p * P x / mixtureDensity P N p x) r +
    (DN \ DP).indicator (fun x ↦ (1 - p) * N x / mixtureDensity P N p x) r

lemma localAccuracy_def (P N : Ω → ℝ) (p : ℝ) (DP DN : Set Ω) :
    localAccuracy P N p DP DN = fun r ↦
      DP.indicator (fun x ↦ p * P x / mixtureDensity P N p x) r +
        (DN \ DP).indicator (fun x ↦ (1 - p) * N x / mixtureDensity P N p x) r := (rfl)

lemma localAccuracy_apply_pos {P N : Ω → ℝ} {p : ℝ} {DP DN : Set Ω} {r : Ω} (hr : r ∈ DP) :
    localAccuracy P N p DP DN r = p * P r / mixtureDensity P N p r := by
  rw [localAccuracy_def]
  simp [hr]

lemma localAccuracy_apply_neg {P N : Ω → ℝ} {p : ℝ} {DP DN : Set Ω} {r : Ω}
    (hrP : r ∉ DP) (hrN : r ∈ DN) :
    localAccuracy P N p DP DN r = (1 - p) * N r / mixtureDensity P N p r := by
  rw [localAccuracy_def]
  simp [hrP, hrN]

lemma localAccuracy_apply_else {P N : Ω → ℝ} {p : ℝ} {DP DN : Set Ω} {r : Ω}
    (hrP : r ∉ DP) (hrN : r ∉ DN) :
    localAccuracy P N p DP DN r = 0 := by
  rw [localAccuracy_def]
  simp [hrP, hrN]

lemma measurable_localAccuracy [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) :
    Measurable (localAccuracy P N p DP DN) := by
  have hQ := measurable_mixtureDensity hP hN p
  rw [localAccuracy_def]
  exact (((hP.const_mul p).div hQ).indicator hDP).add
    (((hN.const_mul (1 - p)).div hQ).indicator (hDN.diff hDP))

lemma aemeasurable_localAccuracy [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : AEMeasurable P μ) (hN : AEMeasurable N μ) (p : ℝ) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) :
    AEMeasurable (localAccuracy P N p DP DN) μ := by
  have hQ := aemeasurable_mixtureDensity hP hN p
  rw [localAccuracy_def]
  exact (((hP.const_mul p).div hQ).indicator hDP).add
    (((hN.const_mul (1 - p)).div hQ).indicator (hDN.diff hDP))

/-- Optimal binary local accuracy
$Z^\star(\mathbf{r}) = \max(p P(\mathbf{r}), (1-p) N(\mathbf{r})) / Q(\mathbf{r})$. -/
noncomputable def optLocalAccuracy (P N : Ω → ℝ) (p : ℝ) (r : Ω) : ℝ :=
  max (p * P r) ((1 - p) * N r) / mixtureDensity P N p r

lemma optLocalAccuracy_def (P N : Ω → ℝ) (p : ℝ) :
    optLocalAccuracy P N p = fun r ↦
      max (p * P r) ((1 - p) * N r) / mixtureDensity P N p r := (rfl)

@[simp]
lemma optLocalAccuracy_apply (P N : Ω → ℝ) (p : ℝ) (r : Ω) :
    optLocalAccuracy P N p r = max (p * P r) ((1 - p) * N r) / mixtureDensity P N p r := (rfl)

lemma measurable_optLocalAccuracy [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) :
    Measurable (optLocalAccuracy P N p) := by
  rw [optLocalAccuracy_def]
  exact ((hP.const_mul p).max (hN.const_mul (1 - p))).div (measurable_mixtureDensity hP hN p)

lemma aemeasurable_optLocalAccuracy [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : AEMeasurable P μ) (hN : AEMeasurable N μ) (p : ℝ) :
    AEMeasurable (optLocalAccuracy P N p) μ := by
  rw [optLocalAccuracy_def]
  exact ((hP.const_mul p).max (hN.const_mul (1 - p))).div (aemeasurable_mixtureDensity hP hN p)

lemma optLocalAccuracy_nonneg {P N : Ω → ℝ} (hP : ∀ r, 0 ≤ P r) (hN : ∀ r, 0 ≤ N r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Ω) :
    0 ≤ optLocalAccuracy P N p r := by
  rw [optLocalAccuracy_apply]
  exact div_nonneg (le_max_of_le_left (mul_nonneg hp0 (hP r)))
    (mixtureDensity_nonneg hP hN hp0 hp1 r)

lemma optLocalAccuracy_ae_nonneg [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : ∀ᵐ r ∂μ, 0 ≤ P r) (hN : ∀ᵐ r ∂μ, 0 ≤ N r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ r ∂μ, 0 ≤ optLocalAccuracy P N p r := by
  filter_upwards [hP, hN, mixtureDensity_ae_nonneg hP hN hp0 hp1] with r hrP hrN hrQ
  rw [optLocalAccuracy_apply]
  exact div_nonneg (le_max_of_le_left (mul_nonneg hp0 hrP)) hrQ

lemma optLocalAccuracy_le_one {P N : Ω → ℝ} (hP : ∀ r, 0 ≤ P r) (hN : ∀ r, 0 ≤ N r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Ω) :
    optLocalAccuracy P N p r ≤ 1 := by
  rw [optLocalAccuracy_apply]
  have ha : 0 ≤ p * P r := mul_nonneg hp0 (hP r)
  have hb : 0 ≤ (1 - p) * N r := mul_nonneg (sub_nonneg.mpr hp1) (hN r)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · rw [mixtureDensity_apply, ← h0, div_zero]
    exact zero_le_one
  · rw [mixtureDensity_apply, div_le_one hpos]
    exact max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)

lemma optLocalAccuracy_ae_le_one [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : ∀ᵐ r ∂μ, 0 ≤ P r) (hN : ∀ᵐ r ∂μ, 0 ≤ N r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ r ∂μ, optLocalAccuracy P N p r ≤ 1 := by
  filter_upwards [hP, hN] with r hrP hrN
  rw [optLocalAccuracy_apply]
  have ha : 0 ≤ p * P r := mul_nonneg hp0 hrP
  have hb : 0 ≤ (1 - p) * N r := mul_nonneg (sub_nonneg.mpr hp1) hrN
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · rw [mixtureDensity_apply, ← h0, div_zero]
    exact zero_le_one
  · rw [mixtureDensity_apply, div_le_one hpos]
    exact max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)

lemma optLocalAccuracy_ge_half {P N : Ω → ℝ} {p : ℝ} {r : Ω}
    (hQ : 0 < mixtureDensity P N p r) :
    1 / 2 ≤ optLocalAccuracy P N p r := by
  rw [optLocalAccuracy_apply, le_div_iff₀ hQ]
  have hmax : mixtureDensity P N p r ≤ 2 * max (p * P r) ((1 - p) * N r) := by
    rw [mixtureDensity_apply]
    linarith [le_max_left (p * P r) ((1 - p) * N r), le_max_right (p * P r) ((1 - p) * N r)]
  linarith

/-- Bathtub indeterminate (hold-out) domain
$\mathcal{D}_h^\star = \{\mathbf{r} : Z^\star(\mathbf{r}) < Z_0\} \cup \mathcal{C}$
(`\eqref{eq:optindeterminate}`). -/
def bathtubHoldout (P N : Ω → ℝ) (p z0 : ℝ) (C : Set Ω) : Set Ω :=
  {r | optLocalAccuracy P N p r < z0} ∪ C

lemma bathtubHoldout_def (P N : Ω → ℝ) (p z0 : ℝ) (C : Set Ω) :
    bathtubHoldout P N p z0 C = {r | optLocalAccuracy P N p r < z0} ∪ C := (rfl)

@[simp]
lemma mem_bathtubHoldout_iff {P N : Ω → ℝ} {p z0 : ℝ} {C : Set Ω} {r : Ω} :
    r ∈ bathtubHoldout P N p z0 C ↔ optLocalAccuracy P N p r < z0 ∨ r ∈ C := (Iff.rfl)

/-- Bathtub positive domain $\mathcal{D}_P^\star = D_P^\star \setminus \mathcal{D}_h^\star$
(`\eqref{eq:optpos}`). -/
def bathtubPos (P N : Ω → ℝ) (p : ℝ) (Zp : Set Ω) (z0 : ℝ) (C : Set Ω) : Set Ω :=
  optBinaryPos P N p Zp \ bathtubHoldout P N p z0 C

lemma bathtubPos_def (P N : Ω → ℝ) (p : ℝ) (Zp : Set Ω) (z0 : ℝ) (C : Set Ω) :
    bathtubPos P N p Zp z0 C = optBinaryPos P N p Zp \ bathtubHoldout P N p z0 C := (rfl)

@[simp]
lemma mem_bathtubPos_iff {P N : Ω → ℝ} {p : ℝ} {Zp : Set Ω} {z0 : ℝ} {C : Set Ω} {r : Ω} :
    r ∈ bathtubPos P N p Zp z0 C ↔
      r ∈ optBinaryPos P N p Zp ∧ r ∉ bathtubHoldout P N p z0 C := (Iff.rfl)

/-- Bathtub negative domain $\mathcal{D}_N^\star = D_N^\star \setminus \mathcal{D}_h^\star$
(`\eqref{eq:optneg}`). -/
def bathtubNeg (P N : Ω → ℝ) (p : ℝ) (Zn : Set Ω) (z0 : ℝ) (C : Set Ω) : Set Ω :=
  optBinaryNeg P N p Zn \ bathtubHoldout P N p z0 C

lemma bathtubNeg_def (P N : Ω → ℝ) (p : ℝ) (Zn : Set Ω) (z0 : ℝ) (C : Set Ω) :
    bathtubNeg P N p Zn z0 C = optBinaryNeg P N p Zn \ bathtubHoldout P N p z0 C := (rfl)

@[simp]
lemma mem_bathtubNeg_iff {P N : Ω → ℝ} {p : ℝ} {Zn : Set Ω} {z0 : ℝ} {C : Set Ω} {r : Ω} :
    r ∈ bathtubNeg P N p Zn z0 C ↔
      r ∈ optBinaryNeg P N p Zn ∧ r ∉ bathtubHoldout P N p z0 C := (Iff.rfl)

/-- Level set $\mathcal{S} = \{\mathbf{r} : Z^\star(\mathbf{r}) = Z_0\}$ at the bathtub
threshold. -/
def thresholdLevelSet (P N : Ω → ℝ) (p z0 : ℝ) : Set Ω :=
  {r | optLocalAccuracy P N p r = z0}

lemma thresholdLevelSet_def (P N : Ω → ℝ) (p z0 : ℝ) :
    thresholdLevelSet P N p z0 = {r | optLocalAccuracy P N p r = z0} := (rfl)

@[simp]
lemma mem_thresholdLevelSet_iff {P N : Ω → ℝ} {p z0 : ℝ} {r : Ω} :
    r ∈ thresholdLevelSet P N p z0 ↔ optLocalAccuracy P N p r = z0 := (Iff.rfl)

lemma measurableSet_thresholdLevelSet [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p z0 : ℝ) :
    MeasurableSet (thresholdLevelSet P N p z0) := by
  rw [thresholdLevelSet_def]
  exact measurableSet_eq_fun (measurable_optLocalAccuracy hP hN p) measurable_const

lemma measurableSet_bathtubHoldout [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p z0 : ℝ) {C : Set Ω} (hC : MeasurableSet C) :
    MeasurableSet (bathtubHoldout P N p z0 C) := by
  rw [bathtubHoldout_def]
  exact (measurableSet_lt (measurable_optLocalAccuracy hP hN p) measurable_const).union hC

lemma measurableSet_bathtubPos [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) {Zp : Set Ω} (hZp : MeasurableSet Zp)
    (z0 : ℝ) {C : Set Ω} (hC : MeasurableSet C) :
    MeasurableSet (bathtubPos P N p Zp z0 C) := by
  rw [bathtubPos_def]
  exact (measurableSet_optBinaryPos hP hN p hZp).diff (measurableSet_bathtubHoldout hP hN p z0 hC)

lemma measurableSet_bathtubNeg [MeasurableSpace Ω] {P N : Ω → ℝ}
    (hP : Measurable P) (hN : Measurable N) (p : ℝ) {Zn : Set Ω} (hZn : MeasurableSet Zn)
    (z0 : ℝ) {C : Set Ω} (hC : MeasurableSet C) :
    MeasurableSet (bathtubNeg P N p Zn z0 C) := by
  rw [bathtubNeg_def]
  exact (measurableSet_optBinaryNeg hP hN p hZn).diff (measurableSet_bathtubHoldout hP hN p z0 hC)

lemma bathtub_classified_union_eq [MeasurableSpace Ω] {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (z0 : ℝ) (C : Set Ω) (hsplit : IsBinaryTieSplit P N p Zp Zn) :
    bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C = (bathtubHoldout P N p z0 C)ᶜ := by
  rw [bathtubPos_def, bathtubNeg_def, ← union_sdiff_distrib, optBinary_union_eq_univ hsplit]
  ext r; simp

lemma isClassificationDomains_bathtub [MeasurableSpace Ω] {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) (z0 : ℝ) {C : Set Ω} (hC : MeasurableSet C) :
    IsClassificationDomains μ P N (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C)
      (bathtubHoldout P N p z0 C) := by
  have := isProbabilityMeasure_posMeasure hP
  have := isProbabilityMeasure_negMeasure hN
  have hDP := measurableSet_bathtubPos hPm hNm p hsplit.1 z0 hC
  have hDN := measurableSet_bathtubNeg hPm hNm p hsplit.2.1 z0 hC
  have hDh := measurableSet_bathtubHoldout hPm hNm p z0 hC
  have huniv : bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C ∪
      bathtubHoldout P N p z0 C = univ := by
    rw [bathtub_classified_union_eq z0 C hsplit, compl_union_self]
  have hdisj_PN : bathtubPos P N p Zp z0 C ∩ bathtubNeg P N p Zn z0 C = ∅ :=
    ((disjoint_optBinary hsplit).mono sdiff_subset sdiff_subset).inter_eq
  have hdisj_Ph : bathtubPos P N p Zp z0 C ∩ bathtubHoldout P N p z0 C = ∅ := by
    ext r; simp
  have hdisj_Nh : bathtubNeg P N p Zn z0 C ∩ bathtubHoldout P N p z0 C = ∅ := by
    ext r; simp
  simp [isClassificationDomains_iff, hDP, hDN, hDh, huniv, hdisj_PN, hdisj_Ph, hdisj_Nh]

/-- Numerator functional $F(\zeta) = \int_{\{\mathbf{r} : Z^\star(\mathbf{r}) \ge \zeta\}}
[Z^\star(\mathbf{r}) - X] Q(\mathbf{r})\,d\mu$ of the threshold equation (`\eqref{eq:zdef}`). -/
noncomputable def thresholdNumerator [MeasurableSpace Ω] (μ : Measure Ω) (P N : Ω → ℝ)
    (p X zeta : ℝ) : ℝ :=
  ∫ r in {r | zeta ≤ optLocalAccuracy P N p r},
    (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ

lemma thresholdNumerator_def [MeasurableSpace Ω] (μ : Measure Ω) (P N : Ω → ℝ) (p X zeta : ℝ) :
    thresholdNumerator μ P N p X zeta =
      ∫ r in {r | zeta ≤ optLocalAccuracy P N p r},
        (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := (rfl)

/-- Normalized threshold balance $I(\zeta)$ of Appendix A (`\eqref{eq:proof}`, Eq. (474)):
$I(\zeta) = \left[\int_{\mathcal{D}(\zeta)} Q\right]^{-1}
\left[\int_{\mathcal{D}(\zeta)} (Z^\star - X) Q\right]$. -/
noncomputable def thresholdBalance [MeasurableSpace Ω] (μ : Measure Ω) (P N : Ω → ℝ)
    (p X zeta : ℝ) : ℝ :=
  thresholdNumerator μ P N p X zeta /
    ∫ r in {r | zeta ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ

lemma thresholdBalance_def [MeasurableSpace Ω] (μ : Measure Ω) (P N : Ω → ℝ) (p X zeta : ℝ) :
    thresholdBalance μ P N p X zeta =
      thresholdNumerator μ P N p X zeta /
        ∫ r in {r | zeta ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ := (rfl)

end BinaryAndBathtub

end Papers.arxiv_2202_00494

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy and Francis J. Doyle III,
"Personalized Dose Guidance using Safe Bayesian Optimization", arXiv:2210.16944 (v1),
https://arxiv.org/abs/2210.16944. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Clinical Glycemic Control Metrics, Diurnal Invariance, and Postprandial Bolus Profiles

Formalization of the consensus glycemic thresholds, continuous glucose monitor (CGM) percentage
metrics, 24-hour diurnal pattern shift invariance, postprandial CGM reward and hypoglycemia safety
constraint, and an affine-nadir postprandial bolus insulin response model from Section 3 and
Appendix C of Dinesh Krishnamoorthy and Francis J. Doyle III, *Personalized Dose Guidance using Safe
Bayesian Optimization* (`arXiv:2210.16944v1`).

## Main declarations

- **Thresholds and zone predicates**: `Papers.arxiv_2210_16944.severeHypoThreshold` (`54`),
  `Papers.arxiv_2210_16944.hypoThreshold` (`70`), `Papers.arxiv_2210_16944.hyperThreshold`
  (`180`),
  `Papers.arxiv_2210_16944.IsSevereHypoglycemia`, `Papers.arxiv_2210_16944.IsMildHypoglycemia`,
  `Papers.arxiv_2210_16944.IsHypoglycemia`, `Papers.arxiv_2210_16944.IsInTargetRange`,
  `Papers.arxiv_2210_16944.IsHyperglycemia`, and trichotomy
  `Papers.arxiv_2210_16944.isHypoglycemia_or_isInTargetRange_or_isHyperglycemia`.
- **CGM percentage metrics and diurnal invariance**: `Papers.arxiv_2210_16944.timeInRangePct`,
  `Papers.arxiv_2210_16944.timeBelowRangePct`, `Papers.arxiv_2210_16944.timeAboveRangePct`,
  `Papers.arxiv_2210_16944.severeHypoPct`, `Papers.arxiv_2210_16944.mildHypoPct`, `[0, 100]`
  bounds,
  `Papers.arxiv_2210_16944.severeHypoPct_add_mildHypoPct_le_timeBelowRangePct`, exact partition
  `Papers.arxiv_2210_16944.timeBelowRangePct_add_timeInRangePct_add_timeAboveRangePct`,
  `Papers.arxiv_2210_16944.IsDiurnalPattern`, and 24-hour shift invariance (`*_diurnal_shift`).
- **Postprandial reward and hypoglycemia safety constraint**:
  `Papers.arxiv_2210_16944.postprandialMinBG`,
  `Papers.arxiv_2210_16944.postprandialPeakBG`,
  `Papers.arxiv_2210_16944.hypoglycemiaSafetyMargin`,
  `Papers.arxiv_2210_16944.negPostprandialPeakReward`, attainment,
  `Papers.arxiv_2210_16944.nonneg_hypoglycemiaSafetyMargin_iff`,
  `Papers.arxiv_2210_16944.pos_hypoglycemiaSafetyMargin_iff`,
  `Papers.arxiv_2210_16944.negPostprandialPeakReward_le_iff`, and time-in-range consequences.
- **Concrete postprandial bolus response model**:
  `Papers.arxiv_2210_16944.bolusPostprandialProfile`,
  `Papers.arxiv_2210_16944.bolusNadirMargin`, exact peak/nadir forms, zero-bolus safety,
  safe/overdose
  dichotomy, and benchmark witness `Papers.arxiv_2210_16944.exists_clinical_bolus_regime_witness`.

## Source correspondence

- `pmlr-sample.tex` (Section 3, lines 212–238; Fig. 1, line 236)
  and `appendix.tex` (Appendix C, lines 15–25):
  - Thresholds & zones (`pmlr-sample.tex` L220, L224; `appendix.tex` L19–21):
    `Papers.arxiv_2210_16944.severeHypoThreshold`, `Papers.arxiv_2210_16944.hypoThreshold`,
    `Papers.arxiv_2210_16944.hyperThreshold`, `Papers.arxiv_2210_16944.IsSevereHypoglycemia`,
    `Papers.arxiv_2210_16944.IsMildHypoglycemia`, `Papers.arxiv_2210_16944.IsHypoglycemia`,
    `Papers.arxiv_2210_16944.IsInTargetRange`, `Papers.arxiv_2210_16944.IsHyperglycemia`.
  - CGM percentages (`pmlr-sample.tex` L155, L222–224, L236):
    `Papers.arxiv_2210_16944.timeInRangePct`,
    `Papers.arxiv_2210_16944.timeBelowRangePct`, `Papers.arxiv_2210_16944.timeAboveRangePct`,
    `Papers.arxiv_2210_16944.severeHypoPct`, `Papers.arxiv_2210_16944.mildHypoPct`,
    `Papers.arxiv_2210_16944.timeBelowRangePct_add_timeInRangePct_add_timeAboveRangePct`.
  - Diurnal patterns (`pmlr-sample.tex` L231; `appendix.tex` L22):
    `Papers.arxiv_2210_16944.IsDiurnalPattern`,
    `Papers.arxiv_2210_16944.timeInRangePct_diurnal_shift`,
    `Papers.arxiv_2210_16944.timeBelowRangePct_diurnal_shift`,
    `Papers.arxiv_2210_16944.timeAboveRangePct_diurnal_shift`.
  - Postprandial reward & constraint (`pmlr-sample.tex` L220, Fig. 1a; Eq. (1), L161):
    `Papers.arxiv_2210_16944.postprandialMinBG`, `Papers.arxiv_2210_16944.postprandialPeakBG`,
    `Papers.arxiv_2210_16944.hypoglycemiaSafetyMargin`,
    `Papers.arxiv_2210_16944.negPostprandialPeakReward`,
    `Papers.arxiv_2210_16944.bolusPostprandialProfile`,
    `Papers.arxiv_2210_16944.bolusNadirMargin`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2210_16944

/-! ### 1. Consensus Glycemic Thresholds and Zone Predicates -/

section GlycemicZones

/-- Clinical threshold (54 mg/dL) below which blood glucose indicates severe hypoglycemia. -/
def severeHypoThreshold : ℝ := 54

/-- Definitional unfolding of `Papers.arxiv_2210_16944.severeHypoThreshold`. -/
theorem severeHypoThreshold_def : severeHypoThreshold = 54 := rfl

/-- The severe hypoglycemia threshold `54` mg/dL is strictly positive. -/
theorem severeHypoThreshold_pos : 0 < severeHypoThreshold := by norm_num [severeHypoThreshold_def]

/-- Clinical threshold (70 mg/dL) below which blood glucose indicates hypoglycemia. -/
def hypoThreshold : ℝ := 70

/-- Definitional unfolding of `Papers.arxiv_2210_16944.hypoThreshold`. -/
theorem hypoThreshold_def : hypoThreshold = 70 := rfl

/-- The hypoglycemia threshold `70` mg/dL is strictly positive. -/
theorem hypoThreshold_pos : 0 < hypoThreshold := by norm_num [hypoThreshold_def]

/-- The severe hypoglycemia threshold (`54`) lies strictly below `70` mg/dL. -/
theorem severeHypoThreshold_lt_hypoThreshold : severeHypoThreshold < hypoThreshold := by
  norm_num [severeHypoThreshold_def, hypoThreshold_def]

/-- Clinical threshold (180 mg/dL) above which blood glucose indicates hyperglycemia. -/
def hyperThreshold : ℝ := 180

/-- Definitional unfolding of `Papers.arxiv_2210_16944.hyperThreshold`. -/
theorem hyperThreshold_def : hyperThreshold = 180 := rfl

/-- The hyperglycemia threshold `180` mg/dL is strictly positive. -/
theorem hyperThreshold_pos : 0 < hyperThreshold := by norm_num [hyperThreshold_def]

/-- The hypoglycemia threshold (`70`) lies strictly below `180` mg/dL. -/
theorem hypoThreshold_lt_hyperThreshold : hypoThreshold < hyperThreshold := by
  norm_num [hypoThreshold_def, hyperThreshold_def]

/-- Severe hypoglycemia predicate: blood glucose strictly below `54` mg/dL. -/
def IsSevereHypoglycemia (bg : ℝ) : Prop := bg < severeHypoThreshold

/-- Definitional unfolding of `Papers.arxiv_2210_16944.IsSevereHypoglycemia`. -/
theorem isSevereHypoglycemia_def (bg : ℝ) :
    IsSevereHypoglycemia bg = (bg < severeHypoThreshold) := rfl

@[simp, grind =] theorem isSevereHypoglycemia_iff (bg : ℝ) :
    IsSevereHypoglycemia bg ↔ bg < severeHypoThreshold := Iff.rfl

/-- Mild-to-moderate hypoglycemia predicate: blood glucose strictly between `54` and `70` mg/dL. -/
def IsMildHypoglycemia (bg : ℝ) : Prop := severeHypoThreshold < bg ∧ bg < hypoThreshold

/-- Definitional unfolding of `Papers.arxiv_2210_16944.IsMildHypoglycemia`. -/
theorem isMildHypoglycemia_def (bg : ℝ) :
    IsMildHypoglycemia bg = (severeHypoThreshold < bg ∧ bg < hypoThreshold) := rfl

@[simp, grind =] theorem isMildHypoglycemia_iff (bg : ℝ) :
    IsMildHypoglycemia bg ↔ severeHypoThreshold < bg ∧ bg < hypoThreshold := Iff.rfl

/-- Hypoglycemia predicate: blood glucose strictly below `70` mg/dL. -/
def IsHypoglycemia (bg : ℝ) : Prop := bg < hypoThreshold

/-- Definitional unfolding of `Papers.arxiv_2210_16944.IsHypoglycemia`. -/
theorem isHypoglycemia_def (bg : ℝ) : IsHypoglycemia bg = (bg < hypoThreshold) := rfl

@[simp, grind =] theorem isHypoglycemia_iff (bg : ℝ) :
    IsHypoglycemia bg ↔ bg < hypoThreshold := Iff.rfl

/-- Target glycemic range predicate: blood glucose in `[70, 180]` mg/dL. -/
def IsInTargetRange (bg : ℝ) : Prop := hypoThreshold ≤ bg ∧ bg ≤ hyperThreshold

/-- Definitional unfolding of `Papers.arxiv_2210_16944.IsInTargetRange`. -/
theorem isInTargetRange_def (bg : ℝ) :
    IsInTargetRange bg = (hypoThreshold ≤ bg ∧ bg ≤ hyperThreshold) := rfl

@[simp, grind =] theorem isInTargetRange_iff (bg : ℝ) :
    IsInTargetRange bg ↔ hypoThreshold ≤ bg ∧ bg ≤ hyperThreshold := Iff.rfl

/-- Hyperglycemia predicate: blood glucose strictly above `180` mg/dL. -/
def IsHyperglycemia (bg : ℝ) : Prop := hyperThreshold < bg

/-- Definitional unfolding of `Papers.arxiv_2210_16944.IsHyperglycemia`. -/
theorem isHyperglycemia_def (bg : ℝ) : IsHyperglycemia bg = (hyperThreshold < bg) := rfl

@[simp, grind =] theorem isHyperglycemia_iff (bg : ℝ) :
    IsHyperglycemia bg ↔ hyperThreshold < bg := Iff.rfl

/-- Every severe hypoglycemia concentration is hypoglycemic (`< 70` mg/dL). -/
theorem IsSevereHypoglycemia.isHypoglycemia {bg : ℝ} (h : IsSevereHypoglycemia bg) :
    IsHypoglycemia bg := lt_trans h severeHypoThreshold_lt_hypoThreshold

/-- Every mild hypoglycemia concentration is hypoglycemic (`< 70` mg/dL). -/
theorem IsMildHypoglycemia.isHypoglycemia {bg : ℝ} (h : IsMildHypoglycemia bg) :
    IsHypoglycemia bg := h.2

/-- Mild hypoglycemia and severe hypoglycemia are mutually exclusive. -/
theorem IsMildHypoglycemia.not_isSevereHypoglycemia {bg : ℝ} (h : IsMildHypoglycemia bg) :
    ¬ IsSevereHypoglycemia bg := not_lt.mpr h.1.le

/-- Severe hypoglycemia and mild hypoglycemia are mutually exclusive. -/
theorem IsSevereHypoglycemia.not_isMildHypoglycemia {bg : ℝ} (h : IsSevereHypoglycemia bg) :
    ¬ IsMildHypoglycemia bg := fun hm ↦ hm.not_isSevereHypoglycemia h

/-- Hypoglycemia excludes membership in the target range `[70, 180]`. -/
theorem IsHypoglycemia.not_isInTargetRange {bg : ℝ} (h : IsHypoglycemia bg) :
    ¬ IsInTargetRange bg := fun ht ↦ not_le.mpr h ht.1

/-- Hypoglycemia excludes hyperglycemia (`> 180` mg/dL). -/
theorem IsHypoglycemia.not_isHyperglycemia {bg : ℝ} (h : IsHypoglycemia bg) :
    ¬ IsHyperglycemia bg := fun hg ↦ not_lt.mpr (lt_trans h hypoThreshold_lt_hyperThreshold).le hg

/-- Target-range blood glucose excludes hypoglycemia (`< 70` mg/dL). -/
theorem IsInTargetRange.not_isHypoglycemia {bg : ℝ} (h : IsInTargetRange bg) :
    ¬ IsHypoglycemia bg := fun hy ↦ hy.not_isInTargetRange h

/-- Target-range blood glucose excludes hyperglycemia (`> 180` mg/dL). -/
theorem IsInTargetRange.not_isHyperglycemia {bg : ℝ} (h : IsInTargetRange bg) :
    ¬ IsHyperglycemia bg := fun hg ↦ not_le.mpr hg h.2

/-- Hyperglycemia excludes hypoglycemia (`< 70` mg/dL). -/
theorem IsHyperglycemia.not_isHypoglycemia {bg : ℝ} (h : IsHyperglycemia bg) :
    ¬ IsHypoglycemia bg := fun hy ↦ hy.not_isHyperglycemia h

/-- Hyperglycemia excludes membership in the target range `[70, 180]`. -/
theorem IsHyperglycemia.not_isInTargetRange {bg : ℝ} (h : IsHyperglycemia bg) :
    ¬ IsInTargetRange bg := fun ht ↦ ht.not_isHyperglycemia h

/-- Every real blood glucose concentration lies in exactly one of the three zones:
hypoglycemia (`< 70`), target range (`[70, 180]`), or hyperglycemia (`> 180`). -/
theorem isHypoglycemia_or_isInTargetRange_or_isHyperglycemia (bg : ℝ) :
    IsHypoglycemia bg ∨ IsInTargetRange bg ∨ IsHyperglycemia bg := by
  rcases lt_or_ge bg hypoThreshold with hlt | hge
  · exact Or.inl hlt
  · rcases le_or_gt bg hyperThreshold with hle | hgt
    · exact Or.inr (Or.inl ⟨hge, hle⟩)
    · exact Or.inr (Or.inr hgt)

end GlycemicZones

/-! ### 2. Continuous-Time CGM Percentage Metrics and Diurnal Invariance -/

section CgmPercentages

/-- Percentage of time spent in the target glycemic range `[70, 180]` mg/dL over `[t₀, t₁]`. -/
noncomputable def timeInRangePct (y : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  100 * volume.real {t ∈ Icc t₀ t₁ | IsInTargetRange (y t)} / (t₁ - t₀)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.timeInRangePct`. -/
theorem timeInRangePct_def (y : ℝ → ℝ) (t₀ t₁ : ℝ) : timeInRangePct y t₀ t₁ =
    100 * volume.real {t ∈ Icc t₀ t₁ | IsInTargetRange (y t)} / (t₁ - t₀) := rfl

/-- Percentage of time spent below range (hypoglycemia `< 70` mg/dL) over `[t₀, t₁]`. -/
noncomputable def timeBelowRangePct (y : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  100 * volume.real {t ∈ Icc t₀ t₁ | IsHypoglycemia (y t)} / (t₁ - t₀)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.timeBelowRangePct`. -/
theorem timeBelowRangePct_def (y : ℝ → ℝ) (t₀ t₁ : ℝ) : timeBelowRangePct y t₀ t₁ =
    100 * volume.real {t ∈ Icc t₀ t₁ | IsHypoglycemia (y t)} / (t₁ - t₀) := rfl

/-- Percentage of time spent above range (hyperglycemia `> 180` mg/dL) over `[t₀, t₁]`. -/
noncomputable def timeAboveRangePct (y : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  100 * volume.real {t ∈ Icc t₀ t₁ | IsHyperglycemia (y t)} / (t₁ - t₀)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.timeAboveRangePct`. -/
theorem timeAboveRangePct_def (y : ℝ → ℝ) (t₀ t₁ : ℝ) : timeAboveRangePct y t₀ t₁ =
    100 * volume.real {t ∈ Icc t₀ t₁ | IsHyperglycemia (y t)} / (t₁ - t₀) := rfl

/-- Percentage of time spent in severe hypoglycemia (`< 54` mg/dL) over `[t₀, t₁]`. -/
noncomputable def severeHypoPct (y : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  100 * volume.real {t ∈ Icc t₀ t₁ | IsSevereHypoglycemia (y t)} / (t₁ - t₀)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.severeHypoPct`. -/
theorem severeHypoPct_def (y : ℝ → ℝ) (t₀ t₁ : ℝ) : severeHypoPct y t₀ t₁ =
    100 * volume.real {t ∈ Icc t₀ t₁ | IsSevereHypoglycemia (y t)} / (t₁ - t₀) := rfl

/-- Percentage of time spent in mild hypoglycemia (`54 < BG < 70` mg/dL) over `[t₀, t₁]`. -/
noncomputable def mildHypoPct (y : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  100 * volume.real {t ∈ Icc t₀ t₁ | IsMildHypoglycemia (y t)} / (t₁ - t₀)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.mildHypoPct`. -/
theorem mildHypoPct_def (y : ℝ → ℝ) (t₀ t₁ : ℝ) : mildHypoPct y t₀ t₁ =
    100 * volume.real {t ∈ Icc t₀ t₁ | IsMildHypoglycemia (y t)} / (t₁ - t₀) := rfl

private lemma pct_nonneg (P : ℝ → Prop) (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    0 ≤ 100 * volume.real {t ∈ Icc t₀ t₁ | P (y t)} / (t₁ - t₀) :=
  div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (sub_pos.mpr hlt).le

private lemma pct_le_hundred (P : ℝ → Prop) (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    100 * volume.real {t ∈ Icc t₀ t₁ | P (y t)} / (t₁ - t₀) ≤ 100 := by
  have hle : volume.real {t ∈ Icc t₀ t₁ | P (y t)} ≤ volume.real (Icc t₀ t₁) :=
    measureReal_mono (fun _ ht ↦ ht.1) (by simp [Real.volume_Icc])
  rw [Real.volume_real_Icc_of_le hlt.le] at hle
  rw [div_le_iff₀ (sub_pos.mpr hlt)]
  nlinarith

/-- Nonnegativity of `Papers.arxiv_2210_16944.timeInRangePct` on `[t₀, t₁]` (`t₀ < t₁`). -/
theorem timeInRangePct_nonneg (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    0 ≤ timeInRangePct y t₀ t₁ := pct_nonneg IsInTargetRange y hlt

/-- Upper bound `timeInRangePct y t₀ t₁ ≤ 100` on a nonempty interval `[t₀, t₁]`. -/
theorem timeInRangePct_le_hundred (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    timeInRangePct y t₀ t₁ ≤ 100 := pct_le_hundred IsInTargetRange y hlt

/-- Nonnegativity of `Papers.arxiv_2210_16944.timeBelowRangePct` on a nonempty interval `[t₀,
t₁]`. -/
theorem timeBelowRangePct_nonneg (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    0 ≤ timeBelowRangePct y t₀ t₁ := pct_nonneg IsHypoglycemia y hlt

/-- Upper bound `timeBelowRangePct y t₀ t₁ ≤ 100` on a nonempty interval `[t₀, t₁]`. -/
theorem timeBelowRangePct_le_hundred (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    timeBelowRangePct y t₀ t₁ ≤ 100 := pct_le_hundred IsHypoglycemia y hlt

/-- Nonnegativity of `Papers.arxiv_2210_16944.timeAboveRangePct` on a nonempty interval `[t₀,
t₁]`. -/
theorem timeAboveRangePct_nonneg (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    0 ≤ timeAboveRangePct y t₀ t₁ := pct_nonneg IsHyperglycemia y hlt

/-- Upper bound `timeAboveRangePct y t₀ t₁ ≤ 100` on a nonempty interval `[t₀, t₁]`. -/
theorem timeAboveRangePct_le_hundred (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    timeAboveRangePct y t₀ t₁ ≤ 100 := pct_le_hundred IsHyperglycemia y hlt

/-- Nonnegativity of `Papers.arxiv_2210_16944.severeHypoPct` on a nonempty interval `[t₀, t₁]`. -/
theorem severeHypoPct_nonneg (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    0 ≤ severeHypoPct y t₀ t₁ := pct_nonneg IsSevereHypoglycemia y hlt

/-- Upper bound `severeHypoPct y t₀ t₁ ≤ 100` on a nonempty interval `[t₀, t₁]`. -/
theorem severeHypoPct_le_hundred (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    severeHypoPct y t₀ t₁ ≤ 100 := pct_le_hundred IsSevereHypoglycemia y hlt

/-- Nonnegativity of `Papers.arxiv_2210_16944.mildHypoPct` on a nonempty interval `[t₀, t₁]`. -/
theorem mildHypoPct_nonneg (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    0 ≤ mildHypoPct y t₀ t₁ := pct_nonneg IsMildHypoglycemia y hlt

/-- Upper bound `mildHypoPct y t₀ t₁ ≤ 100` on a nonempty interval `[t₀, t₁]`. -/
theorem mildHypoPct_le_hundred (y : ℝ → ℝ) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    mildHypoPct y t₀ t₁ ≤ 100 := pct_le_hundred IsMildHypoglycemia y hlt

private lemma volume_Icc_sub_ne_top {S : Set ℝ} {t₀ t₁ : ℝ} (hS : S ⊆ Icc t₀ t₁) :
    volume S ≠ ⊤ := ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hS)

/-- The sum of severe and mild hypoglycemia percentages cannot exceed the total hypoglycemia
percentage (`timeBelowRangePct`). -/
theorem severeHypoPct_add_mildHypoPct_le_timeBelowRangePct {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hlt : t₀ < t₁) (hy : Measurable y) :
    severeHypoPct y t₀ t₁ + mildHypoPct y t₀ t₁ ≤ timeBelowRangePct y t₀ t₁ := by
  let A : Set ℝ := {t ∈ Icc t₀ t₁ | IsSevereHypoglycemia (y t)}
  let B : Set ℝ := {t ∈ Icc t₀ t₁ | IsMildHypoglycemia (y t)}
  let C : Set ℝ := {t ∈ Icc t₀ t₁ | IsHypoglycemia (y t)}
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hA hB ↦ hB.2.not_isSevereHypoglycemia hA.2
  have hBm : MeasurableSet B :=
    measurableSet_Icc.inter (hy (measurableSet_Ioi.inter measurableSet_Iio))
  have hsub : A ∪ B ⊆ C := fun _ h ↦
    h.elim (fun hA ↦ ⟨hA.1, hA.2.isHypoglycemia⟩) (fun hB ↦ ⟨hB.1, hB.2.isHypoglycemia⟩)
  have hvol : volume.real A + volume.real B ≤ volume.real C := by
    rw [← measureReal_union hdisj hBm (volume_Icc_sub_ne_top fun _ ht ↦ ht.1)
      (volume_Icc_sub_ne_top fun _ ht ↦ ht.1)]
    exact measureReal_mono hsub (volume_Icc_sub_ne_top fun _ ht ↦ ht.1)
  rw [severeHypoPct_def, mildHypoPct_def, timeBelowRangePct_def, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (by norm_num))
    (sub_pos.mpr hlt).le

/-- Exact glycemic zone partition identity: for any measurable trajectory `y` on `[t₀, t₁]`
(`t₀ < t₁`), time below range, time in target range, and time above range sum to `100%`. -/
theorem timeBelowRangePct_add_timeInRangePct_add_timeAboveRangePct {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hlt : t₀ < t₁) (hy : Measurable y) :
    timeBelowRangePct y t₀ t₁ + timeInRangePct y t₀ t₁ + timeAboveRangePct y t₀ t₁ = 100 := by
  let A : Set ℝ := {t ∈ Icc t₀ t₁ | IsHypoglycemia (y t)}
  let B : Set ℝ := {t ∈ Icc t₀ t₁ | IsInTargetRange (y t)}
  let C : Set ℝ := {t ∈ Icc t₀ t₁ | IsHyperglycemia (y t)}
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hA.2.not_isInTargetRange hB.2
  have hABC : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun _ hAB hC ↦
    hAB.elim (fun hA ↦ hA.2.not_isHyperglycemia hC.2) (fun hB ↦ hB.2.not_isHyperglycemia hC.2)
  have hBm : MeasurableSet B :=
    measurableSet_Icc.inter (hy (measurableSet_Ici.inter measurableSet_Iic))
  have hCm : MeasurableSet C := measurableSet_Icc.inter (hy measurableSet_Ioi)
  have hunion : A ∪ B ∪ C = Icc t₀ t₁ := by
    ext t
    refine ⟨fun h ↦ h.elim (fun hAB ↦ hAB.elim (·.1) (·.1)) (·.1), fun ht ↦ ?_⟩
    rcases isHypoglycemia_or_isInTargetRange_or_isHyperglycemia (y t) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨ht, h1⟩)
    · exact Or.inl (Or.inr ⟨ht, h2⟩)
    · exact Or.inr ⟨ht, h3⟩
  have hvol : volume.real A + volume.real B + volume.real C = t₁ - t₀ := by
    rw [← measureReal_union hAB hBm (volume_Icc_sub_ne_top fun _ ht ↦ ht.1)
        (volume_Icc_sub_ne_top fun _ ht ↦ ht.1),
      ← measureReal_union hABC hCm (volume_Icc_sub_ne_top (union_subset (fun _ ht ↦ ht.1)
        (fun _ ht ↦ ht.1))) (volume_Icc_sub_ne_top fun _ ht ↦ ht.1),
      hunion, Real.volume_real_Icc_of_le hlt.le]
  rw [timeBelowRangePct_def, timeInRangePct_def, timeAboveRangePct_def]
  calc 100 * volume.real A / (t₁ - t₀) + 100 * volume.real B / (t₁ - t₀) +
        100 * volume.real C / (t₁ - t₀)
      = 100 * (volume.real A + volume.real B + volume.real C) / (t₁ - t₀) := by ring
    _ = 100 * (t₁ - t₀) / (t₁ - t₀) := by rw [hvol]
    _ = 100 := mul_div_cancel_right₀ 100 (sub_pos.mpr hlt).ne'

private lemma pct_eq_zero_of_forall_not {P : ℝ → Prop} {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, ¬ P (y t)) :
    100 * volume.real {t ∈ Icc t₀ t₁ | P (y t)} / (t₁ - t₀) = 0 := by
  have hempty : {t ∈ Icc t₀ t₁ | P (y t)} = ∅ := by
    ext t
    simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
    exact h t
  rw [hempty]
  simp

/-- If `y` experiences no hypoglycemia on `[t₀, t₁]`, then `timeBelowRangePct` is `0`. -/
theorem timeBelowRangePct_eq_zero_of_forall_not_isHypoglycemia {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, ¬ IsHypoglycemia (y t)) : timeBelowRangePct y t₀ t₁ = 0 :=
  pct_eq_zero_of_forall_not h

/-- If `y` experiences no hypoglycemia on `[t₀, t₁]`, then `severeHypoPct` is `0`. -/
theorem severeHypoPct_eq_zero_of_forall_not_isHypoglycemia {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, ¬ IsHypoglycemia (y t)) : severeHypoPct y t₀ t₁ = 0 :=
  pct_eq_zero_of_forall_not fun t ht hsev ↦ h t ht hsev.isHypoglycemia

/-- If `y` experiences no hypoglycemia on `[t₀, t₁]`, then `mildHypoPct` is `0`. -/
theorem mildHypoPct_eq_zero_of_forall_not_isHypoglycemia {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, ¬ IsHypoglycemia (y t)) : mildHypoPct y t₀ t₁ = 0 :=
  pct_eq_zero_of_forall_not fun t ht hmild ↦ h t ht hmild.isHypoglycemia

/-- If `y` experiences no severe hypoglycemia on `[t₀, t₁]`, then `severeHypoPct` is `0`. -/
theorem severeHypoPct_eq_zero_of_forall_not_isSevereHypoglycemia {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, ¬ IsSevereHypoglycemia (y t)) : severeHypoPct y t₀ t₁ = 0 :=
  pct_eq_zero_of_forall_not h

/-- If `y` stays in target range `[70, 180]` on `[t₀, t₁]` (`t₀ < t₁`), `timeInRangePct = 100`. -/
theorem timeInRangePct_eq_hundred_of_forall_isInTargetRange {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hlt : t₀ < t₁) (h : ∀ t ∈ Icc t₀ t₁, IsInTargetRange (y t)) :
    timeInRangePct y t₀ t₁ = 100 := by
  have hfull : {t ∈ Icc t₀ t₁ | IsInTargetRange (y t)} = Icc t₀ t₁ := by
    ext t
    exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, h t ht⟩⟩
  rw [timeInRangePct_def, hfull, Real.volume_real_Icc_of_le hlt.le]
  exact mul_div_cancel_right₀ 100 (sub_pos.mpr hlt).ne'

/-- If `y` stays entirely within the target range on `[t₀, t₁]`, then `timeBelowRangePct` is `0`. -/
theorem timeBelowRangePct_eq_zero_of_forall_isInTargetRange {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, IsInTargetRange (y t)) : timeBelowRangePct y t₀ t₁ = 0 :=
  pct_eq_zero_of_forall_not fun t ht ↦ (h t ht).not_isHypoglycemia

/-- If `y` stays entirely within the target range on `[t₀, t₁]`, then `timeAboveRangePct` is `0`. -/
theorem timeAboveRangePct_eq_zero_of_forall_isInTargetRange {y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, IsInTargetRange (y t)) : timeAboveRangePct y t₀ t₁ = 0 :=
  pct_eq_zero_of_forall_not fun t ht ↦ (h t ht).not_isHyperglycemia

/-- Diurnal pattern predicate: a signal `f : ℝ → α` is periodic with a 24-hour period. -/
def IsDiurnalPattern {α : Type*} (f : ℝ → α) : Prop := Function.Periodic f 24

/-- Definitional unfolding of `Papers.arxiv_2210_16944.IsDiurnalPattern`. -/
theorem isDiurnalPattern_def {α : Type*} (f : ℝ → α) :
    IsDiurnalPattern f = Function.Periodic f 24 := rfl

@[simp, grind =] theorem isDiurnalPattern_iff {α : Type*} (f : ℝ → α) :
    IsDiurnalPattern f ↔ Function.Periodic f 24 := Iff.rfl

private lemma volumeReal_Icc_eq_intervalIntegral_indicator {S : Set ℝ} (hS : MeasurableSet S)
    {a b : ℝ} (hab : a ≤ b) :
    volume.real {t ∈ Icc a b | t ∈ S} = ∫ t in a..b, S.indicator (fun _ ↦ (1 : ℝ)) t := by
  have hae : (Icc a b ∩ S : Set ℝ) =ᵐ[volume] (Ioc a b ∩ S : Set ℝ) := by
    have hdiff : (Icc a b ∩ S : Set ℝ) \ (Ioc a b ∩ S : Set ℝ) ⊆ ({a} : Set ℝ) := by
      intro t ⟨⟨⟨hat, htb⟩, htS⟩, htnot⟩
      by_contra hne
      exact htnot ⟨⟨lt_of_le_of_ne hat (Ne.symm hne), htb⟩, htS⟩
    have hsub : (Ioc a b ∩ S : Set ℝ) ⊆ (Icc a b ∩ S : Set ℝ) :=
      inter_subset_inter_left S Ioc_subset_Icc_self
    refine ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp), ?_⟩
    rw [sdiff_eq_empty.mpr hsub, measure_empty]
  have hsep : {t ∈ Icc a b | t ∈ S} = Icc a b ∩ S := rfl
  rw [hsep, measureReal_congr hae, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  have hind : (Ioc a b).indicator (S.indicator (fun _ ↦ (1 : ℝ))) =
      (Ioc a b ∩ S).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases ht1 : t ∈ Ioc a b
    · by_cases ht2 : t ∈ S
      · simp [ht1, ht2]
      · simp [ht1, ht2]
    · simp [ht1]
  rw [hind, integral_indicator_const (1 : ℝ) (measurableSet_Ioc.inter hS), smul_eq_mul, mul_one]

private lemma pct_diurnal_shift {P : ℝ → Prop} {y : ℝ → ℝ} (hy_per : IsDiurnalPattern y)
    (hS : MeasurableSet (y ⁻¹' {v : ℝ | P v})) (t₀ s : ℝ) :
    100 * volume.real {t ∈ Icc (t₀ + s) (t₀ + s + 24) | P (y t)} / ((t₀ + s + 24) - (t₀ + s)) =
      100 * volume.real {t ∈ Icc t₀ (t₀ + 24) | P (y t)} / ((t₀ + 24) - t₀) := by
  set S : Set ℝ := y ⁻¹' {v : ℝ | P v}
  have hper_ind : Function.Periodic (S.indicator (fun _ ↦ (1 : ℝ))) 24 := by
    intro t
    have hmem : t + 24 ∈ S ↔ t ∈ S := by simp only [S, mem_preimage, mem_ofPred_eq, hy_per t]
    by_cases ht : t ∈ S
    · simp [ht, hmem.mpr ht]
    · have ht' : t + 24 ∉ S := fun h ↦ ht (hmem.mp h)
      simp [ht, ht']
  have hv1 := volumeReal_Icc_eq_intervalIntegral_indicator hS (by linarith : t₀ + s ≤ t₀ + s + 24)
  have hv2 := volumeReal_Icc_eq_intervalIntegral_indicator hS (by linarith : t₀ ≤ t₀ + 24)
  change 100 * volume.real {t ∈ Icc (t₀ + s) (t₀ + s + 24) | t ∈ S} / _ =
    100 * volume.real {t ∈ Icc t₀ (t₀ + 24) | t ∈ S} / _
  rw [hv1, hv2, hper_ind.intervalIntegral_add_eq (t₀ + s) t₀]
  ring_nf

/-- Any 24-hour window shift preserves `timeInRangePct` for a measurable diurnal trajectory. -/
theorem timeInRangePct_diurnal_shift {y : ℝ → ℝ} (hy_per : IsDiurnalPattern y)
    (hy_meas : Measurable y) (t₀ s : ℝ) :
    timeInRangePct y (t₀ + s) (t₀ + s + 24) = timeInRangePct y t₀ (t₀ + 24) :=
  pct_diurnal_shift hy_per (hy_meas (measurableSet_Ici.inter measurableSet_Iic)) t₀ s

/-- Any 24-hour window shift preserves `timeBelowRangePct` for a measurable diurnal trajectory. -/
theorem timeBelowRangePct_diurnal_shift {y : ℝ → ℝ} (hy_per : IsDiurnalPattern y)
    (hy_meas : Measurable y) (t₀ s : ℝ) :
    timeBelowRangePct y (t₀ + s) (t₀ + s + 24) = timeBelowRangePct y t₀ (t₀ + 24) :=
  pct_diurnal_shift hy_per (hy_meas measurableSet_Iio) t₀ s

/-- Any 24-hour window shift preserves `timeAboveRangePct` for a measurable diurnal trajectory. -/
theorem timeAboveRangePct_diurnal_shift {y : ℝ → ℝ} (hy_per : IsDiurnalPattern y)
    (hy_meas : Measurable y) (t₀ s : ℝ) :
    timeAboveRangePct y (t₀ + s) (t₀ + s + 24) = timeAboveRangePct y t₀ (t₀ + 24) :=
  pct_diurnal_shift hy_per (hy_meas measurableSet_Ioi) t₀ s

/-- Any 24-hour window shift preserves `severeHypoPct` for a measurable diurnal trajectory. -/
theorem severeHypoPct_diurnal_shift {y : ℝ → ℝ} (hy_per : IsDiurnalPattern y)
    (hy_meas : Measurable y) (t₀ s : ℝ) :
    severeHypoPct y (t₀ + s) (t₀ + s + 24) = severeHypoPct y t₀ (t₀ + 24) :=
  pct_diurnal_shift hy_per (hy_meas measurableSet_Iio) t₀ s

/-- Any 24-hour window shift preserves `mildHypoPct` for a measurable diurnal trajectory. -/
theorem mildHypoPct_diurnal_shift {y : ℝ → ℝ} (hy_per : IsDiurnalPattern y)
    (hy_meas : Measurable y) (t₀ s : ℝ) :
    mildHypoPct y (t₀ + s) (t₀ + s + 24) = mildHypoPct y t₀ (t₀ + 24) :=
  pct_diurnal_shift hy_per (hy_meas (measurableSet_Ioi.inter measurableSet_Iio)) t₀ s

end CgmPercentages

/-! ### 3. Postprandial CGM Reward and Hypoglycemia Safety Constraint -/

section PostprandialMetrics

variable {X : Type*} {n_d : ℕ}

/-- Minimum observed postprandial blood glucose concentration over `[t_m, t_f]`. -/
noncomputable def postprandialMinBG (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) : ℝ :=
  sInf (bg z.1 z.2 '' Icc t_m t_f)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.postprandialMinBG`. -/
theorem postprandialMinBG_def (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) :
    postprandialMinBG bg t_m t_f z = sInf (bg z.1 z.2 '' Icc t_m t_f) := rfl

/-- Peak (maximum) observed postprandial blood glucose concentration over `[t_m, t_f]`. -/
noncomputable def postprandialPeakBG (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) : ℝ :=
  sSup (bg z.1 z.2 '' Icc t_m t_f)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.postprandialPeakBG`. -/
theorem postprandialPeakBG_def (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) :
    postprandialPeakBG bg t_m t_f z = sSup (bg z.1 z.2 '' Icc t_m t_f) := rfl

/-- Postprandial hypoglycemia safety constraint `f₁(x, d) = min BG - 70` on `[t_m, t_f]`. -/
noncomputable def hypoglycemiaSafetyMargin (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) : ℝ :=
  postprandialMinBG bg t_m t_f z - hypoThreshold

/-- Definitional unfolding of `Papers.arxiv_2210_16944.hypoglycemiaSafetyMargin`. -/
theorem hypoglycemiaSafetyMargin_def (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) :
    hypoglycemiaSafetyMargin bg t_m t_f z = postprandialMinBG bg t_m t_f z - hypoThreshold := rfl

/-- Negated postprandial peak glucose reward `f₀(x, d) = -peak BG` on `[t_m, t_f]`. -/
noncomputable def negPostprandialPeakReward (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) : ℝ :=
  -postprandialPeakBG bg t_m t_f z

/-- Definitional unfolding of `Papers.arxiv_2210_16944.negPostprandialPeakReward`. -/
theorem negPostprandialPeakReward_def (bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ)
    (t_m t_f : ℝ) (z : X × EuclideanSpace ℝ (Fin n_d)) :
    negPostprandialPeakReward bg t_m t_f z = -postprandialPeakBG bg t_m t_f z := rfl

/-- A continuous postprandial trajectory attains `postprandialMinBG` on `[t_m, t_f]`. -/
theorem exists_eq_postprandialMinBG {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (htm : t_m ≤ t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) :
    ∃ t ∈ Icc t_m t_f, bg x d t = postprandialMinBG bg t_m t_f (x, d) := by
  obtain ⟨t, ht, heq, _⟩ := isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr htm) hcont
  exact ⟨t, ht, heq.symm⟩

/-- Pointwise lower bound `postprandialMinBG ≤ bg x d t` on `[t_m, t_f]`. -/
theorem postprandialMinBG_le_of_mem {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)}
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) {t : ℝ} (ht : t ∈ Icc t_m t_f) :
    postprandialMinBG bg t_m t_f (x, d) ≤ bg x d t := hcont.sInf_image_Icc_le ht

/-- Universal characterization of lower bounds on `postprandialMinBG`. -/
theorem le_postprandialMinBG_iff {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (htm : t_m ≤ t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) {c : ℝ} :
    c ≤ postprandialMinBG bg t_m t_f (x, d) ↔ ∀ t ∈ Icc t_m t_f, c ≤ bg x d t :=
  ⟨fun h t ht ↦ h.trans (postprandialMinBG_le_of_mem hcont ht), fun h ↦ by
    obtain ⟨t, ht, heq⟩ := exists_eq_postprandialMinBG htm hcont
    exact heq ▸ h t ht⟩

/-- A continuous postprandial trajectory attains `postprandialPeakBG` on `[t_m, t_f]`. -/
theorem exists_eq_postprandialPeakBG {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (htm : t_m ≤ t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) :
    ∃ t ∈ Icc t_m t_f, bg x d t = postprandialPeakBG bg t_m t_f (x, d) := by
  obtain ⟨t, ht, heq, _⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr htm) hcont
  exact ⟨t, ht, heq.symm⟩

/-- Pointwise upper bound `bg x d t ≤ postprandialPeakBG` on `[t_m, t_f]`. -/
theorem le_postprandialPeakBG_of_mem {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)}
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) {t : ℝ} (ht : t ∈ Icc t_m t_f) :
    bg x d t ≤ postprandialPeakBG bg t_m t_f (x, d) := hcont.le_sSup_image_Icc ht

/-- Universal characterization of upper bounds on `postprandialPeakBG`. -/
theorem postprandialPeakBG_le_iff {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (htm : t_m ≤ t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) {c : ℝ} :
    postprandialPeakBG bg t_m t_f (x, d) ≤ c ↔ ∀ t ∈ Icc t_m t_f, bg x d t ≤ c :=
  ⟨fun h t ht ↦ (le_postprandialPeakBG_of_mem hcont ht).trans h, fun h ↦ by
    obtain ⟨t, ht, heq⟩ := exists_eq_postprandialPeakBG htm hcont
    exact heq ▸ h t ht⟩

/-- On a nonempty compact interval `[t_m, t_f]`, `postprandialMinBG ≤ postprandialPeakBG`. -/
theorem postprandialMinBG_le_postprandialPeakBG {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (htm : t_m ≤ t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) :
    postprandialMinBG bg t_m t_f (x, d) ≤ postprandialPeakBG bg t_m t_f (x, d) :=
  (postprandialMinBG_le_of_mem hcont (left_mem_Icc.mpr htm)).trans
    (le_postprandialPeakBG_of_mem hcont (left_mem_Icc.mpr htm))

/-- Nonnegativity of `hypoglycemiaSafetyMargin` characterizes absence of hypoglycemia on
`[t_m, t_f]`. -/
theorem nonneg_hypoglycemiaSafetyMargin_iff {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (htm : t_m ≤ t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) :
    0 ≤ hypoglycemiaSafetyMargin bg t_m t_f (x, d) ↔
      ∀ t ∈ Icc t_m t_f, ¬ IsHypoglycemia (bg x d t) := by
  rw [hypoglycemiaSafetyMargin_def, sub_nonneg, le_postprandialMinBG_iff htm hcont]
  simp [IsHypoglycemia, not_lt]

/-- Strict positivity of `hypoglycemiaSafetyMargin` characterizes `hypoThreshold < bg x d t`. -/
theorem pos_hypoglycemiaSafetyMargin_iff {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (htm : t_m ≤ t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f)) :
    0 < hypoglycemiaSafetyMargin bg t_m t_f (x, d) ↔
      ∀ t ∈ Icc t_m t_f, hypoThreshold < bg x d t := by
  rw [hypoglycemiaSafetyMargin_def, sub_pos]
  refine ⟨fun h t ht ↦ lt_of_lt_of_le h (postprandialMinBG_le_of_mem hcont ht), fun h ↦ ?_⟩
  obtain ⟨t, ht, heq⟩ := exists_eq_postprandialMinBG htm hcont
  exact heq ▸ h t ht

/-- Order reversal between `negPostprandialPeakReward` and `postprandialPeakBG`. -/
theorem negPostprandialPeakReward_le_iff {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ}
    {t_m t_f : ℝ} {x₁ x₂ : X} {d : EuclideanSpace ℝ (Fin n_d)} :
    negPostprandialPeakReward bg t_m t_f (x₁, d) ≤ negPostprandialPeakReward bg t_m t_f (x₂, d) ↔
      postprandialPeakBG bg t_m t_f (x₂, d) ≤ postprandialPeakBG bg t_m t_f (x₁, d) := by
  rw [negPostprandialPeakReward_def, negPostprandialPeakReward_def, neg_le_neg_iff]

/-- A nonnegative hypoglycemia safety margin ensures zero `timeBelowRangePct` over `[t_m, t_f]`. -/
theorem timeBelowRangePct_eq_zero_of_nonneg_hypoglycemiaSafetyMargin
    {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ} {t_m t_f : ℝ}
    {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (hlt : t_m < t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f))
    (hsafe : 0 ≤ hypoglycemiaSafetyMargin bg t_m t_f (x, d)) :
    timeBelowRangePct (bg x d) t_m t_f = 0 :=
  timeBelowRangePct_eq_zero_of_forall_not_isHypoglycemia
    ((nonneg_hypoglycemiaSafetyMargin_iff hlt.le hcont).mp hsafe)

/-- A nonnegative hypoglycemia safety margin ensures zero `severeHypoPct` over `[t_m, t_f]`. -/
theorem severeHypoPct_eq_zero_of_nonneg_hypoglycemiaSafetyMargin
    {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ} {t_m t_f : ℝ}
    {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (hlt : t_m < t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f))
    (hsafe : 0 ≤ hypoglycemiaSafetyMargin bg t_m t_f (x, d)) :
    severeHypoPct (bg x d) t_m t_f = 0 :=
  severeHypoPct_eq_zero_of_forall_not_isHypoglycemia
    ((nonneg_hypoglycemiaSafetyMargin_iff hlt.le hcont).mp hsafe)

/-- If peak glucose is at most `hyperThreshold` on `[t_m, t_f]`, `timeAboveRangePct = 0`. -/
theorem timeAboveRangePct_eq_zero_of_postprandialPeakBG_le
    {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ} {t_m t_f : ℝ}
    {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (hlt : t_m < t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f))
    (hpeak : postprandialPeakBG bg t_m t_f (x, d) ≤ hyperThreshold) :
    timeAboveRangePct (bg x d) t_m t_f = 0 :=
  pct_eq_zero_of_forall_not fun t ht ↦
    not_lt.mpr ((postprandialPeakBG_le_iff hlt.le hcont).mp hpeak t ht)

/-- Nonnegative hypoglycemia safety margin and `peak BG ≤ 180` imply `100%` time-in-range. -/
theorem timeInRangePct_eq_hundred_of_safe_of_peak_le
    {bg : X → EuclideanSpace ℝ (Fin n_d) → ℝ → ℝ} {t_m t_f : ℝ}
    {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (hlt : t_m < t_f)
    (hcont : ContinuousOn (bg x d) (Icc t_m t_f))
    (hsafe : 0 ≤ hypoglycemiaSafetyMargin bg t_m t_f (x, d))
    (hpeak : postprandialPeakBG bg t_m t_f (x, d) ≤ hyperThreshold) :
    timeInRangePct (bg x d) t_m t_f = 100 :=
  timeInRangePct_eq_hundred_of_forall_isInTargetRange hlt fun t ht ↦
    ⟨not_lt.mp ((nonneg_hypoglycemiaSafetyMargin_iff hlt.le hcont).mp hsafe t ht),
      (postprandialPeakBG_le_iff hlt.le hcont).mp hpeak t ht⟩

end PostprandialMetrics

/-! ### 4. Concrete Postprandial Bolus Insulin Response Model -/
section BolusResponseModel

/-- Concrete postprandial blood glucose trajectory under bolus insulin dose `x`, meal size
context `d : EuclideanSpace ℝ (Fin 1)`, baseline `bgBase`, meal gain `mealGain`,
insulin sensitivity `insSens`, and unit insulin action profile `insPulse : ℝ → ℝ`. -/
def bolusPostprandialProfile (bgBase mealGain insSens : ℝ) (insPulse : ℝ → ℝ)
    (x : ℝ) (d : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  bgBase + mealGain * d 0 - insSens * x * insPulse t

/-- Definitional unfolding of `Papers.arxiv_2210_16944.bolusPostprandialProfile`. -/
theorem bolusPostprandialProfile_def (bgBase mealGain insSens : ℝ) (insPulse : ℝ → ℝ)
    (x : ℝ) (d : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    bolusPostprandialProfile bgBase mealGain insSens insPulse x d t =
      bgBase + mealGain * d 0 - insSens * x * insPulse t := rfl

@[simp, grind =] theorem bolusPostprandialProfile_zero_dose (bgBase mealGain insSens : ℝ)
    (insPulse : ℝ → ℝ) (d : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    bolusPostprandialProfile bgBase mealGain insSens insPulse 0 d t =
      bgBase + mealGain * d 0 := by simp [bolusPostprandialProfile_def]

@[simp, grind =] theorem bolusPostprandialProfile_of_pulse_eq_zero (bgBase mealGain insSens : ℝ)
    (insPulse : ℝ → ℝ) (x : ℝ) (d : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : insPulse t = 0) :
    bolusPostprandialProfile bgBase mealGain insSens insPulse x d t =
      bgBase + mealGain * d 0 := by simp [bolusPostprandialProfile_def, ht]

@[simp, grind =] theorem bolusPostprandialProfile_of_pulse_eq_one (bgBase mealGain insSens : ℝ)
    (insPulse : ℝ → ℝ) (x : ℝ) (d : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : insPulse t = 1) :
    bolusPostprandialProfile bgBase mealGain insSens insPulse x d t =
      bgBase + mealGain * d 0 - insSens * x := by simp [bolusPostprandialProfile_def, ht]

/-- Closed-form affine nadir hypoglycemia safety margin
`(bgBase - hypoThreshold) + mealGain * d 0 - insSens * x` for the bolus response model. -/
def bolusNadirMargin (bgBase mealGain insSens : ℝ) (x : ℝ)
    (d : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (bgBase - hypoThreshold) + mealGain * d 0 - insSens * x

/-- Definitional unfolding of `Papers.arxiv_2210_16944.bolusNadirMargin`. -/
theorem bolusNadirMargin_def (bgBase mealGain insSens : ℝ) (x : ℝ)
    (d : EuclideanSpace ℝ (Fin 1)) : bolusNadirMargin bgBase mealGain insSens x d =
    (bgBase - hypoThreshold) + mealGain * d 0 - insSens * x := rfl

/-- Exact affinity of `Papers.arxiv_2210_16944.bolusNadirMargin` in `(x, d)` under affine
combinations. -/
theorem bolusNadirMargin_affine_comb (bgBase mealGain insSens : ℝ)
    {a b : ℝ} (hab : a + b = 1) (x₁ x₂ : ℝ) (d₁ d₂ : EuclideanSpace ℝ (Fin 1)) :
    bolusNadirMargin bgBase mealGain insSens (a * x₁ + b * x₂) (a • d₁ + b • d₂) =
      a * bolusNadirMargin bgBase mealGain insSens x₁ d₁ +
        b * bolusNadirMargin bgBase mealGain insSens x₂ d₂ := by
  simp only [bolusNadirMargin_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc (bgBase - hypoThreshold) + mealGain * (a * d₁ 0 + b * d₂ 0) - insSens * (a * x₁ + b * x₂)
      = (a + b) * (bgBase - hypoThreshold) + mealGain * (a * d₁ 0 + b * d₂ 0) -
          insSens * (a * x₁ + b * x₂) := by rw [hab, one_mul]
    _ = _ := by ring

/-- Threshold characterization for nonnegativity of `Papers.arxiv_2210_16944.bolusNadirMargin`. -/
theorem nonneg_bolusNadirMargin_iff {bgBase mealGain insSens : ℝ} (hins : 0 < insSens)
    (x : ℝ) (d : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ bolusNadirMargin bgBase mealGain insSens x d ↔
      x ≤ (bgBase - hypoThreshold + mealGain * d 0) / insSens := by
  rw [bolusNadirMargin_def, sub_nonneg, le_div_iff₀ hins, mul_comm x insSens]

/-- Threshold characterization for strict negativity of
`Papers.arxiv_2210_16944.bolusNadirMargin`. -/
theorem bolusNadirMargin_lt_zero_iff {bgBase mealGain insSens : ℝ} (hins : 0 < insSens)
    (x : ℝ) (d : EuclideanSpace ℝ (Fin 1)) :
    bolusNadirMargin bgBase mealGain insSens x d < 0 ↔
      (bgBase - hypoThreshold + mealGain * d 0) / insSens < x := by
  rw [bolusNadirMargin_def, sub_lt_zero, div_lt_iff₀ hins, mul_comm x insSens]

/-- Continuity of `bolusPostprandialProfile` on `[t_m, t_f]` when `insPulse` is continuous. -/
theorem continuousOn_bolusPostprandialProfile {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {t_m t_f : ℝ} (hcont : ContinuousOn insPulse (Icc t_m t_f))
    (x : ℝ) (d : EuclideanSpace ℝ (Fin 1)) :
    ContinuousOn (bolusPostprandialProfile bgBase mealGain insSens insPulse x d) (Icc t_m t_f) := by
  unfold bolusPostprandialProfile
  exact continuousOn_const.sub (continuousOn_const.mul hcont)

/-- Exact closed-form postprandial minimum blood glucose for `bolusPostprandialProfile`. -/
theorem postprandialMinBG_bolusPostprandialProfile {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {t_m t_f x : ℝ} {d : EuclideanSpace ℝ (Fin 1)}
    (hins : 0 ≤ insSens) (hx : 0 ≤ x)
    (hpulse_le : ∀ t ∈ Icc t_m t_f, insPulse t ≤ 1)
    (hpulse_peak : ∃ t_pk ∈ Icc t_m t_f, insPulse t_pk = 1) :
    postprandialMinBG (bolusPostprandialProfile bgBase mealGain insSens insPulse)
        t_m t_f (x, d) =
      bgBase + mealGain * d 0 - insSens * x := by
  obtain ⟨t_pk, htpk_mem, htpk_eq⟩ := hpulse_peak
  refine IsLeast.csInf_eq ⟨⟨t_pk, htpk_mem, by simp [htpk_eq]⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [bolusPostprandialProfile_def]
  have hmul : insSens * x * insPulse t ≤ insSens * x * 1 :=
    mul_le_mul_of_nonneg_left (hpulse_le t ht) (mul_nonneg hins hx)
  linarith

/-- Exact closed-form postprandial peak blood glucose for `bolusPostprandialProfile`. -/
theorem postprandialPeakBG_bolusPostprandialProfile {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {t_m t_f x : ℝ} {d : EuclideanSpace ℝ (Fin 1)}
    (htm : t_m ≤ t_f) (hins : 0 ≤ insSens) (hx : 0 ≤ x)
    (hpulse_nonneg : ∀ t ∈ Icc t_m t_f, 0 ≤ insPulse t) (hpulse0 : insPulse t_m = 0) :
    postprandialPeakBG (bolusPostprandialProfile bgBase mealGain insSens insPulse)
        t_m t_f (x, d) =
      bgBase + mealGain * d 0 := by
  refine IsGreatest.csSup_eq ⟨⟨t_m, left_mem_Icc.mpr htm, by simp [hpulse0]⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [bolusPostprandialProfile_def]
  have hnonneg : 0 ≤ insSens * x * insPulse t :=
    mul_nonneg (mul_nonneg hins hx) (hpulse_nonneg t ht)
  linarith

/-- Exact affine closed form for `hypoglycemiaSafetyMargin` of `bolusPostprandialProfile`. -/
theorem hypoglycemiaSafetyMargin_bolusPostprandialProfile {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {t_m t_f x : ℝ} {d : EuclideanSpace ℝ (Fin 1)}
    (hins : 0 ≤ insSens) (hx : 0 ≤ x)
    (hpulse_le : ∀ t ∈ Icc t_m t_f, insPulse t ≤ 1)
    (hpulse_peak : ∃ t_pk ∈ Icc t_m t_f, insPulse t_pk = 1) :
    hypoglycemiaSafetyMargin (bolusPostprandialProfile bgBase mealGain insSens insPulse)
        t_m t_f (x, d) =
      bolusNadirMargin bgBase mealGain insSens x d := by
  rw [hypoglycemiaSafetyMargin_def,
    postprandialMinBG_bolusPostprandialProfile hins hx hpulse_le hpulse_peak, bolusNadirMargin_def]
  ring

/-- Exact closed form for `negPostprandialPeakReward` of `bolusPostprandialProfile`. -/
theorem negPostprandialPeakReward_bolusPostprandialProfile {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {t_m t_f x : ℝ} {d : EuclideanSpace ℝ (Fin 1)}
    (htm : t_m ≤ t_f) (hins : 0 ≤ insSens) (hx : 0 ≤ x)
    (hpulse_nonneg : ∀ t ∈ Icc t_m t_f, 0 ≤ insPulse t) (hpulse0 : insPulse t_m = 0) :
    negPostprandialPeakReward (bolusPostprandialProfile bgBase mealGain insSens insPulse)
        t_m t_f (x, d) =
      -(bgBase + mealGain * d 0) := by
  rw [negPostprandialPeakReward_def,
    postprandialPeakBG_bolusPostprandialProfile htm hins hx hpulse_nonneg hpulse0]

/-- Zero bolus dose (`x = 0`) never causes hypoglycemia when `hypoThreshold ≤ bgBase`,
`0 ≤ mealGain`, and `0 ≤ d 0`. -/
theorem not_isHypoglycemia_bolusPostprandialProfile_zero {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {d : EuclideanSpace ℝ (Fin 1)} (hbg : hypoThreshold ≤ bgBase)
    (hgain : 0 ≤ mealGain) (hd : 0 ≤ d 0) (t : ℝ) :
    ¬ IsHypoglycemia (bolusPostprandialProfile bgBase mealGain insSens insPulse 0 d t) := by
  rw [bolusPostprandialProfile_zero_dose, isHypoglycemia_iff, not_lt]
  nlinarith

/-- Zero bolus dose (`x = 0`) has nonnegative hypoglycemia safety margin whenever
`t_m ≤ t_f`, `hypoThreshold ≤ bgBase`, `0 ≤ mealGain`, and `0 ≤ d 0`. -/
theorem nonneg_hypoglycemiaSafetyMargin_bolusPostprandialProfile_zero
    {bgBase mealGain insSens : ℝ} {insPulse : ℝ → ℝ} {t_m t_f : ℝ}
    {d : EuclideanSpace ℝ (Fin 1)} (htm : t_m ≤ t_f) (hbg : hypoThreshold ≤ bgBase)
    (hgain : 0 ≤ mealGain) (hd : 0 ≤ d 0) :
    0 ≤ hypoglycemiaSafetyMargin (bolusPostprandialProfile bgBase mealGain insSens insPulse)
      t_m t_f (0, d) := by
  have hconst : ContinuousOn (bolusPostprandialProfile bgBase mealGain insSens insPulse 0 d)
      (Icc t_m t_f) := by
    rw [show bolusPostprandialProfile bgBase mealGain insSens insPulse 0 d =
        fun _ ↦ bgBase + mealGain * d 0 from
      funext fun t ↦ bolusPostprandialProfile_zero_dose bgBase mealGain insSens insPulse d t]
    exact continuousOn_const
  exact (nonneg_hypoglycemiaSafetyMargin_iff htm hconst).mpr fun t _ ↦
    not_isHypoglycemia_bolusPostprandialProfile_zero hbg hgain hd t

/-- Zero bolus dose (`x = 0`) achieves `100%` time-in-range when `hypoThreshold ≤ bgBase`,
`0 ≤ mealGain`, `0 ≤ d 0`, and `bgBase + mealGain * d 0 ≤ hyperThreshold`. -/
theorem timeInRangePct_bolusPostprandialProfile_zero {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {t_m t_f : ℝ} {d : EuclideanSpace ℝ (Fin 1)}
    (hlt : t_m < t_f) (hbg : hypoThreshold ≤ bgBase) (hgain : 0 ≤ mealGain) (hd : 0 ≤ d 0)
    (hpeak : bgBase + mealGain * d 0 ≤ hyperThreshold) :
    timeInRangePct (bolusPostprandialProfile bgBase mealGain insSens insPulse 0 d) t_m t_f = 100 :=
  timeInRangePct_eq_hundred_of_forall_isInTargetRange hlt fun t _ ↦
    ⟨not_lt.mp (not_isHypoglycemia_bolusPostprandialProfile_zero hbg hgain hd t), by
      rw [bolusPostprandialProfile_zero_dose]
      exact hpeak⟩

/-- Monotonicity (antitonicity in dose `x ≥ 0`) of `hypoglycemiaSafetyMargin` for
`bolusPostprandialProfile`. -/
theorem hypoglycemiaSafetyMargin_bolusPostprandialProfile_antitone {bgBase mealGain insSens : ℝ}
    {insPulse : ℝ → ℝ} {t_m t_f x₁ x₂ : ℝ} {d : EuclideanSpace ℝ (Fin 1)}
    (hins : 0 ≤ insSens) (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (hpulse_le : ∀ t ∈ Icc t_m t_f, insPulse t ≤ 1)
    (hpulse_peak : ∃ t_pk ∈ Icc t_m t_f, insPulse t_pk = 1) :
    hypoglycemiaSafetyMargin (bolusPostprandialProfile bgBase mealGain insSens insPulse)
        t_m t_f (x₂, d) ≤
      hypoglycemiaSafetyMargin (bolusPostprandialProfile bgBase mealGain insSens insPulse)
        t_m t_f (x₁, d) := by
  rw [hypoglycemiaSafetyMargin_bolusPostprandialProfile hins (hx₁.trans hx₁₂) hpulse_le
      hpulse_peak,
    hypoglycemiaSafetyMargin_bolusPostprandialProfile hins hx₁ hpulse_le hpulse_peak,
    bolusNadirMargin_def, bolusNadirMargin_def]
  nlinarith

/-- Exact safe-dose threshold characterization for `bolusPostprandialProfile` on `x ≥ 0`. -/
theorem nonneg_hypoglycemiaSafetyMargin_bolusPostprandialProfile_iff
    {bgBase mealGain insSens : ℝ} {insPulse : ℝ → ℝ} {t_m t_f x : ℝ}
    {d : EuclideanSpace ℝ (Fin 1)} (hins : 0 < insSens) (hx : 0 ≤ x)
    (hpulse_le : ∀ t ∈ Icc t_m t_f, insPulse t ≤ 1)
    (hpulse_peak : ∃ t_pk ∈ Icc t_m t_f, insPulse t_pk = 1) :
    0 ≤ hypoglycemiaSafetyMargin (bolusPostprandialProfile bgBase mealGain insSens insPulse)
        t_m t_f (x, d) ↔
      x ≤ (bgBase - hypoThreshold + mealGain * d 0) / insSens := by
  rw [hypoglycemiaSafetyMargin_bolusPostprandialProfile hins.le hx hpulse_le hpulse_peak,
    nonneg_bolusNadirMargin_iff hins]

/-- Any bolus dose strictly exceeding `(bgBase - hypoThreshold + mealGain * d 0) / insSens`
causes hypoglycemia at the peak insulin-action time. -/
theorem exists_isHypoglycemia_bolusPostprandialProfile_of_gt
    {bgBase mealGain insSens : ℝ} {insPulse : ℝ → ℝ} {t_m t_f x : ℝ}
    {d : EuclideanSpace ℝ (Fin 1)} (hins : 0 < insSens)
    (hpulse_peak : ∃ t_pk ∈ Icc t_m t_f, insPulse t_pk = 1)
    (hx_gt : (bgBase - hypoThreshold + mealGain * d 0) / insSens < x) :
    ∃ t ∈ Icc t_m t_f,
      IsHypoglycemia (bolusPostprandialProfile bgBase mealGain insSens insPulse x d t) := by
  obtain ⟨t_pk, htpk_mem, htpk_eq⟩ := hpulse_peak
  refine ⟨t_pk, htpk_mem, ?_⟩
  rw [bolusPostprandialProfile_of_pulse_eq_one _ _ _ _ _ _ htpk_eq, isHypoglycemia_iff]
  have hneg := (bolusNadirMargin_lt_zero_iff hins x d).mpr hx_gt
  rw [bolusNadirMargin_def] at hneg
  linarith

private lemma measureReal_Icc_inter_gt_zero_of_continuousOn_lt {f : ℝ → ℝ} {a b t c : ℝ}
    (hlt : a < b) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) (hft : f t < c) :
    0 < volume.real {s ∈ Icc a b | f s < c} := by
  rcases Metric.mem_nhdsWithin_iff.mp ((hf t ht).eventually (isOpen_Iio.mem_nhds hft)) with
    ⟨δ, hδpos, hball⟩
  have hSfin : volume {s ∈ Icc a b | f s < c} ≠ ⊤ := volume_Icc_sub_ne_top fun _ hs ↦ hs.1
  have hpos_of (u v : ℝ) (huv : u < v) (hIcc : Icc u v ⊆ Icc a b)
      (hdist : ∀ s ∈ Icc u v, |s - t| < δ) : 0 < volume.real {s ∈ Icc a b | f s < c} := by
    have hsub : Icc u v ⊆ {s ∈ Icc a b | f s < c} := fun s hs ↦
      ⟨hIcc hs, hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hdist s hs, hIcc hs⟩⟩
    have hle := measureReal_mono hsub hSfin
    rw [Real.volume_real_Icc_of_le huv.le] at hle
    linarith
  rcases eq_or_lt_of_le ht.1 with hta | hat
  · let r : ℝ := min (δ / 2) ((b - a) / 2)
    have hrpos : 0 < r := lt_min (by positivity) (by linarith)
    exact hpos_of a (a + r) (by linarith)
      (fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith [min_le_right (δ / 2) ((b - a) / 2)])⟩)
      fun s hs ↦ abs_lt.mpr
        ⟨by linarith [hs.1, hta], by linarith [hs.2, hta, min_le_left (δ / 2) ((b - a) / 2)]⟩
  · let r : ℝ := min (δ / 2) (t - a)
    have hrpos : 0 < r := lt_min (by positivity) (sub_pos.mpr hat)
    exact hpos_of (t - r) t (by linarith)
      (fun s hs ↦ ⟨le_trans (by linarith [min_le_right (δ / 2) (t - a)]) hs.1, hs.2.trans ht.2⟩)
      fun s hs ↦ abs_lt.mpr ⟨by linarith [hs.1, min_le_left (δ / 2) (t - a)], by linarith [hs.2]⟩

/-- Overdosing strictly past `(bgBase - hypoThreshold + mealGain * d 0) / insSens` yields
strictly positive `timeBelowRangePct` when `insPulse` is continuous on `[t_m, t_f]`
(`t_m < t_f`). -/
theorem timeBelowRangePct_pos_bolusPostprandialProfile_of_gt
    {bgBase mealGain insSens : ℝ} {insPulse : ℝ → ℝ} {t_m t_f x : ℝ}
    {d : EuclideanSpace ℝ (Fin 1)} (hlt : t_m < t_f) (hins : 0 < insSens)
    (hcont : ContinuousOn insPulse (Icc t_m t_f))
    (hpulse_peak : ∃ t_pk ∈ Icc t_m t_f, insPulse t_pk = 1)
    (hx_gt : (bgBase - hypoThreshold + mealGain * d 0) / insSens < x) :
    0 < timeBelowRangePct
      (bolusPostprandialProfile bgBase mealGain insSens insPulse x d) t_m t_f := by
  obtain ⟨t_pk, htpk_mem, htpk_hypo⟩ :=
    exists_isHypoglycemia_bolusPostprandialProfile_of_gt hins hpulse_peak hx_gt
  have hvol := measureReal_Icc_inter_gt_zero_of_continuousOn_lt hlt
    (continuousOn_bolusPostprandialProfile hcont x d) htpk_mem ((isHypoglycemia_iff _).mp htpk_hypo)
  rw [timeBelowRangePct_def]
  exact div_pos (mul_pos (by norm_num) hvol) (sub_pos.mpr hlt)

/-- Sufficient conditions for `bolusPostprandialProfile` to achieve `100%` time-in-range. -/
theorem timeInRangePct_bolusPostprandialProfile_eq_hundred
    {bgBase mealGain insSens : ℝ} {insPulse : ℝ → ℝ} {t_m t_f x : ℝ}
    {d : EuclideanSpace ℝ (Fin 1)} (hlt : t_m < t_f) (hins : 0 ≤ insSens) (hx : 0 ≤ x)
    (hcont : ContinuousOn insPulse (Icc t_m t_f))
    (hpulse : ∀ t ∈ Icc t_m t_f, 0 ≤ insPulse t ∧ insPulse t ≤ 1)
    (hpulse0 : insPulse t_m = 0) (hpulse_peak : ∃ t_pk ∈ Icc t_m t_f, insPulse t_pk = 1)
    (hsafe : 0 ≤ bolusNadirMargin bgBase mealGain insSens x d)
    (hpeak : bgBase + mealGain * d 0 ≤ hyperThreshold) :
    timeInRangePct
      (bolusPostprandialProfile bgBase mealGain insSens insPulse x d) t_m t_f = 100 := by
  have hmargin : 0 ≤ hypoglycemiaSafetyMargin
      (bolusPostprandialProfile bgBase mealGain insSens insPulse) t_m t_f (x, d) := by
    rw [hypoglycemiaSafetyMargin_bolusPostprandialProfile hins hx (fun t ht ↦ (hpulse t ht).2)
      hpulse_peak]
    exact hsafe
  have hpeakBG : postprandialPeakBG (bolusPostprandialProfile bgBase mealGain insSens insPulse)
      t_m t_f (x, d) ≤ hyperThreshold := by
    rw [postprandialPeakBG_bolusPostprandialProfile hlt.le hins hx (fun t ht ↦ (hpulse t ht).1)
      hpulse0]
    exact hpeak
  exact timeInRangePct_eq_hundred_of_safe_of_peak_le hlt
    (continuousOn_bolusPostprandialProfile hcont x d) hmargin hpeakBG

end BolusResponseModel

/-! ### 5. Clinical Non-Vacuity and Positive/Negative Benchmark Witnesses -/
section ClinicalWitnesses

/-- Normalized continuous triangular insulin-action pulse over `[0, 4]` peaking at `t = 2`. -/
noncomputable def postprandialTentPulse (t : ℝ) : ℝ := max 0 (1 - |t - 2| / 2)

/-- Definitional unfolding of `Papers.arxiv_2210_16944.postprandialTentPulse`. -/
theorem postprandialTentPulse_def (t : ℝ) : postprandialTentPulse t = max 0 (1 - |t - 2| / 2) := rfl

private lemma continuous_postprandialTentPulse : Continuous postprandialTentPulse := by
  unfold postprandialTentPulse
  fun_prop

private lemma postprandialTentPulse_bounds (t : ℝ) :
    0 ≤ postprandialTentPulse t ∧ postprandialTentPulse t ≤ 1 := by
  rw [postprandialTentPulse_def]
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg (t - 2)])⟩

private lemma postprandialTentPulse_zero : postprandialTentPulse 0 = 0 := by
  norm_num [postprandialTentPulse_def]
private lemma postprandialTentPulse_two : postprandialTentPulse 2 = 1 := by
  norm_num [postprandialTentPulse_def]

/-- Clinical non-vacuity and threshold-sharpness witness on `bolusPostprandialProfile`:
with baseline `110` mg/dL, meal gain `1`, sensitivity `10` mg/dL per unit, and a `50` g CHO meal,
`5` units achieves `100%` time-in-range, `10` units produces mild hypoglycemia (`60` mg/dL) with
positive `timeBelowRangePct`, and `11` units produces severe hypoglycemia (`50` mg/dL). -/
theorem exists_clinical_bolus_regime_witness :
    ∃ d : EuclideanSpace ℝ (Fin 1),
      timeInRangePct (bolusPostprandialProfile 110 1 10 postprandialTentPulse 5 d) 0 4 = 100 ∧
      timeBelowRangePct (bolusPostprandialProfile 110 1 10 postprandialTentPulse 5 d) 0 4 = 0 ∧
      IsMildHypoglycemia (bolusPostprandialProfile 110 1 10 postprandialTentPulse 10 d 2) ∧
      0 < timeBelowRangePct (bolusPostprandialProfile 110 1 10 postprandialTentPulse 10 d) 0 4 ∧
      IsSevereHypoglycemia (bolusPostprandialProfile 110 1 10 postprandialTentPulse 11 d 2) := by
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (50 : ℝ))
  have hd0 : d 0 = 50 := rfl
  have hpk : ∃ t_pk ∈ Icc (0 : ℝ) 4, postprandialTentPulse t_pk = 1 :=
    ⟨2, by norm_num, postprandialTentPulse_two⟩
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · refine timeInRangePct_bolusPostprandialProfile_eq_hundred (by norm_num) (by norm_num)
      (by norm_num) continuous_postprandialTentPulse.continuousOn
      (fun t _ ↦ postprandialTentPulse_bounds t) postprandialTentPulse_zero hpk ?_ ?_
    · norm_num [bolusNadirMargin_def, hypoThreshold_def, hyperThreshold_def, hd0]
    · norm_num [bolusNadirMargin_def, hypoThreshold_def, hyperThreshold_def, hd0]
  · refine timeBelowRangePct_eq_zero_of_nonneg_hypoglycemiaSafetyMargin (by norm_num)
      (continuousOn_bolusPostprandialProfile continuous_postprandialTentPulse.continuousOn 5 d) ?_
    rw [hypoglycemiaSafetyMargin_bolusPostprandialProfile (by norm_num) (by norm_num)
      (fun t _ ↦ (postprandialTentPulse_bounds t).2) hpk]
    norm_num [bolusNadirMargin_def, hypoThreshold_def, hd0]
  · rw [bolusPostprandialProfile_of_pulse_eq_one _ _ _ _ _ _ postprandialTentPulse_two,
      isMildHypoglycemia_iff]
    norm_num [severeHypoThreshold_def, hypoThreshold_def, hd0]
  · refine timeBelowRangePct_pos_bolusPostprandialProfile_of_gt (by norm_num) (by norm_num)
      continuous_postprandialTentPulse.continuousOn hpk ?_
    norm_num [hypoThreshold_def, hd0]
  · rw [bolusPostprandialProfile_of_pulse_eq_one _ _ _ _ _ _ postprandialTentPulse_two,
      isSevereHypoglycemia_iff]
    norm_num [severeHypoThreshold_def, hd0]

end ClinicalWitnesses
end Papers.arxiv_2210_16944

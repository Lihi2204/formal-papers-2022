module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Zhiquan Bai, Hongjiang Lei,
   Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis, "A New Rate Splitting Strategy for Uplink
   CR-NOMA Systems", arXiv:2204.06157 (v1), https://arxiv.org/abs/2204.06157. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2204_06157.SystemModel

import Mathlib.Tactic.Linarith

/-!
# Outage Events and Benchmark Rates for Uplink CR-NOMA

This module defines the secondary-user outage events for the proposed RS scheme across
Cases I–III, the Case II conditioning event, and the QoS-SIC and NH-SIC benchmark rates
and outage events from Sections III and IV of Liu et al., `arXiv:2204.06157v1`.

## Main declarations

* `Papers.arxiv_2204_06157.outageEventI`, `Papers.arxiv_2204_06157.outageEventII`,
  `Papers.arxiv_2204_06157.outageEventIII`, `Papers.arxiv_2204_06157.outageEventRS`,
  `Papers.arxiv_2204_06157.caseIIConditionEvent`.
* `Papers.arxiv_2204_06157.rateIIQoSSIC`, `Papers.arxiv_2204_06157.rateIINHSIC`,
  `Papers.arxiv_2204_06157.outageEventIIQoSSIC`,
  `Papers.arxiv_2204_06157.outageEventIINHSIC`,
  `Papers.arxiv_2204_06157.outageEventQoSSIC`,
  `Papers.arxiv_2204_06157.outageEventNHSIC`.
* `Papers.arxiv_2204_06157.outageEventRS_eq_union`, pairwise disjointness lemmas, and
  measurability lemmas (`measurableSet_outageEvent*`).

## Source correspondence

* `RS_CR_NOMA-arxiv.tex`, `arXiv:2204.06157v1`:
  * Section III (`RS_CR_NOMA-arxiv.tex:228-243`): Case I–III outage events and partition.
  * Section IV (`RS_CR_NOMA-arxiv.tex:294-301,321`): QoS-SIC and NH-SIC benchmark rates and
    Case II conditioning event.

## Formalization Notes

* None in the event definitions. Closed-form expressions and verified errata appear in
  `OutageExpressions.lean` and `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2204_06157

/-! ### Outage Events and Benchmark Schemes (Sections III & IV) -/

/-- Case I outage event: `τ > 0`, `P₁ g₁ ≤ τ`, and `R^(I) < Rhat₁`. -/
def outageEventI {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
    P₁ * g₁ ω ≤ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
    rateCaseI P₁ (g₁ ω) < Rhat₁}

/-- Case II outage event: `τ > 0`, `P₁ g₁ > τ`, and `R^(II) < Rhat₁`. -/
def outageEventII {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
    interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω ∧
    rateCaseII P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω) < Rhat₁}

/-- Case III outage event: `τ = 0` and `R^(III) < Rhat₁`. -/
def outageEventIII {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  {ω | interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) = 0 ∧
    rateCaseIII P₀ P₁ (g₀ ω) (g₁ ω) < Rhat₁}

/-- Total secondary user outage event under the proposed RS strategy:
`rsAchievableRate1 < Rhat₁`. -/
def outageEventRS {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  {ω | rsAchievableRate1 P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω) < Rhat₁}

/-- Event that the system operates in Case II (`τ > 0` and `P₁ g₁ > τ`). -/
def caseIIConditionEvent {Ω : Type*} (P₀ P₁ Rhat₀ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
    interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω}

/-- Achievable rate `R̃^(II)` of the QoS-SIC benchmark in Case II (Section IV, line 299). -/
def rateIIQoSSIC (P₀ P₁ g₀ g₁ : ℝ) : ℝ :=
  Real.logb 2 (1 + P₁ * g₁ / (P₀ * g₀ + 1))

/-- Achievable rate `R̄^(II)` of the NH-SIC benchmark in Case II (Section IV, line 299). -/
def rateIINHSIC (P₀ P₁ ε₀ g₀ g₁ : ℝ) : ℝ :=
  max (rateIIQoSSIC P₀ P₁ g₀ g₁) (Real.logb 2 (1 + interferenceThreshold P₀ ε₀ g₀))

theorem rateIIQoSSIC_def (P₀ P₁ g₀ g₁ : ℝ) :
    rateIIQoSSIC P₀ P₁ g₀ g₁ = Real.logb 2 (1 + P₁ * g₁ / (P₀ * g₀ + 1)) := by rfl

theorem rateIINHSIC_def (P₀ P₁ ε₀ g₀ g₁ : ℝ) :
    rateIINHSIC P₀ P₁ ε₀ g₀ g₁ =
      max (rateIIQoSSIC P₀ P₁ g₀ g₁) (Real.logb 2 (1 + interferenceThreshold P₀ ε₀ g₀)) := by rfl

/-- Case II outage event for QoS-SIC. -/
def outageEventIIQoSSIC {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
    interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω ∧
    rateIIQoSSIC P₀ P₁ (g₀ ω) (g₁ ω) < Rhat₁}

/-- Case II outage event for NH-SIC. -/
def outageEventIINHSIC {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
    interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω ∧
    rateIINHSIC P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω) < Rhat₁}

/-- Total secondary user outage event for QoS-SIC (Cases I, II, III). -/
def outageEventQoSSIC {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
    outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
    outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁

/-- Total secondary user outage event for NH-SIC (Cases I, II, III). -/
def outageEventNHSIC {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) : Set Ω :=
  outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
    outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
    outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁

theorem outageEventI_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
        P₁ * g₁ ω ≤ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
        rateCaseI P₁ (g₁ ω) < Rhat₁} := by rfl

theorem outageEventII_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
        interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω ∧
        rateCaseII P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω) < Rhat₁} := by rfl

theorem outageEventIII_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) = 0 ∧
        rateCaseIII P₀ P₁ (g₀ ω) (g₁ ω) < Rhat₁} := by rfl

theorem outageEventRS_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventRS P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | rsAchievableRate1 P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω) < Rhat₁} := by rfl

theorem caseIIConditionEvent_def {Ω : Type*} (P₀ P₁ Rhat₀ : ℝ) (g₀ g₁ : Ω → ℝ) :
    caseIIConditionEvent P₀ P₁ Rhat₀ g₀ g₁ =
      {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
        interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω} := by rfl

theorem outageEventIIQoSSIC_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
        interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω ∧
        rateIIQoSSIC P₀ P₁ (g₀ ω) (g₁ ω) < Rhat₁} := by rfl

theorem outageEventIINHSIC_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
        interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω ∧
        rateIINHSIC P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω) < Rhat₁} := by rfl

theorem outageEventQoSSIC_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
        outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
        outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ := by rfl

theorem outageEventNHSIC_def {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventNHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
        outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
        outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ := by rfl

/-- Partition of `outageEventRS` into the disjoint union of Cases I, II, and III outage events. -/
theorem outageEventRS_eq_union {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    outageEventRS P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
        outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪
        outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ := by
  ext ω
  simp only [outageEventRS_def, outageEventI_def, outageEventII_def, outageEventIII_def,
    mem_union, mem_ofPred_eq]
  set ε₀ := targetSnr Rhat₀
  set τ := interferenceThreshold P₀ ε₀ (g₀ ω)
  have hτ_nn : 0 ≤ τ := interferenceThreshold_nonneg _ _ _
  constructor
  · intro h
    by_cases hτ : 0 < τ
    · by_cases hle : P₁ * g₁ ω ≤ τ
      · left; left
        refine ⟨hτ, hle, ?_⟩
        rwa [← rsAchievableRate1_eq_caseI hτ hle]
      · left; right
        have hgt : τ < P₁ * g₁ ω := not_le.mp hle
        refine ⟨hτ, hgt, ?_⟩
        rwa [← rsAchievableRate1_eq_caseII hτ hgt]
    · right
      have hτ0 : τ = 0 := le_antisymm (not_lt.mp hτ) hτ_nn
      refine ⟨hτ0, ?_⟩
      rwa [← rsAchievableRate1_eq_caseIII hτ0]
  · rintro ((⟨hτ, hle, hr⟩ | ⟨hτ, hgt, hr⟩) | ⟨hτ0, hr⟩)
    · rwa [rsAchievableRate1_eq_caseI hτ hle]
    · rwa [rsAchievableRate1_eq_caseII hτ hgt]
    · rwa [rsAchievableRate1_eq_caseIII hτ0]

/-- Pairwise disjointness of the three case outage events. -/
theorem outageEventI_disjoint_II {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    Disjoint (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [Set.disjoint_left, outageEventI_def, outageEventII_def]
  intro ω h1 h2
  exact (not_lt.mpr h1.2.1) h2.2.1

theorem outageEventI_disjoint_III {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    Disjoint (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [Set.disjoint_left, outageEventI_def, outageEventIII_def]
  intro ω h1 h3
  exact (ne_of_gt h1.1) h3.1

theorem outageEventII_disjoint_III {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    Disjoint (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [Set.disjoint_left, outageEventII_def, outageEventIII_def]
  intro ω h2 h3
  exact (ne_of_gt h2.1) h3.1

/-- Disjointness of Case II QoS-SIC/NH-SIC outage events from Cases I and III. -/
theorem outageEventI_disjoint_IIQoSSIC {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    Disjoint (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [Set.disjoint_left, outageEventI_def, outageEventIIQoSSIC_def]
  intro ω h1 h2
  exact (not_lt.mpr h1.2.1) h2.2.1

theorem outageEventIIQoSSIC_disjoint_III {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    Disjoint (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [Set.disjoint_left, outageEventIIQoSSIC_def, outageEventIII_def]
  intro ω h2 h3
  exact (ne_of_gt h2.1) h3.1

theorem outageEventI_disjoint_IINHSIC {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    Disjoint (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [Set.disjoint_left, outageEventI_def, outageEventIINHSIC_def]
  intro ω h1 h2
  exact (not_lt.mpr h1.2.1) h2.2.1

theorem outageEventIINHSIC_disjoint_III {Ω : Type*} (P₀ P₁ Rhat₀ Rhat₁ : ℝ) (g₀ g₁ : Ω → ℝ) :
    Disjoint (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [Set.disjoint_left, outageEventIINHSIC_def, outageEventIII_def]
  intro ω h2 h3
  exact (ne_of_gt h2.1) h3.1

/-! ### Measurability of Outage Events -/

@[fun_prop]
theorem measurable_rateCaseI (P₁ : ℝ) : Measurable (rateCaseI P₁) := by
  change Measurable fun g₁ : ℝ ↦ rateCaseI P₁ g₁
  simp_rw [rateCaseI_def]
  exact (Real.measurable_log.div_const _).comp
    (measurable_const.add (measurable_const.mul measurable_id))

private lemma measurable_rateCaseIII {Ω : Type*} [MeasurableSpace Ω] {P₀ P₁ : ℝ}
    {g₀ g₁ : Ω → ℝ} (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    Measurable fun ω ↦ rateCaseIII P₀ P₁ (g₀ ω) (g₁ ω) := by
  simp_rw [rateCaseIII_def]
  exact (Real.measurable_log.div_const _).comp
    (measurable_const.add
      ((measurable_const.mul hg₁).div ((measurable_const.mul hg₀).add_const 1)))

private lemma measurableSet_caseII_inter {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ r : Ω → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) (hr : Measurable r) :
    MeasurableSet
      {ω | 0 < interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) ∧
        interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) < P₁ * g₁ ω ∧
        r ω < Rhat₁} := by
  simp only [Set.ofPred_and]
  have hτ : Measurable fun ω ↦ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) :=
    (measurable_interferenceThreshold P₀ (targetSnr Rhat₀)).comp hg₀
  exact (measurableSet_lt measurable_const hτ).inter
    ((measurableSet_lt hτ (measurable_const.mul hg₁)).inter
      (measurableSet_lt hr measurable_const))

theorem measurableSet_outageEventI {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    MeasurableSet (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [outageEventI_def]
  simp only [Set.ofPred_and]
  have hτ : Measurable fun ω ↦ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) :=
    (measurable_interferenceThreshold P₀ (targetSnr Rhat₀)).comp hg₀
  exact (measurableSet_lt measurable_const hτ).inter
    ((measurableSet_le (measurable_const.mul hg₁) hτ).inter
      (measurableSet_lt ((measurable_rateCaseI P₁).comp hg₁) measurable_const))

theorem measurableSet_outageEventII {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    MeasurableSet (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [outageEventII_def]
  refine measurableSet_caseII_inter hg₀ hg₁ ?_
  simp_rw [rateCaseII_def]
  have hτ : Measurable fun ω ↦ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) :=
    (measurable_interferenceThreshold P₀ (targetSnr Rhat₀)).comp hg₀
  have hnum : Measurable fun ω ↦ P₁ * g₁ ω -
      interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) :=
    (measurable_const.mul hg₁).sub hτ
  have hden : Measurable fun ω ↦ P₀ * g₀ ω +
      interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) + 1 :=
    ((measurable_const.mul hg₀).add hτ).add_const 1
  have hlog1 : Measurable fun ω ↦ Real.logb 2
      (1 + (P₁ * g₁ ω - interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω)) /
        (P₀ * g₀ ω + interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) + 1)) :=
    (Real.measurable_log.div_const _).comp (measurable_const.add (hnum.div hden))
  have hlog2 : Measurable fun ω ↦
      Real.logb 2 (1 + interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω)) :=
    (Real.measurable_log.div_const _).comp (measurable_const.add hτ)
  exact hlog1.add hlog2

theorem measurableSet_outageEventIII {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    MeasurableSet (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [outageEventIII_def]
  simp only [Set.ofPred_and]
  have hτ : Measurable fun ω ↦ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) :=
    (measurable_interferenceThreshold P₀ (targetSnr Rhat₀)).comp hg₀
  exact ((measurableSet_singleton (0 : ℝ)).preimage hτ).inter
    (measurableSet_lt (measurable_rateCaseIII hg₀ hg₁) measurable_const)

theorem measurableSet_outageEventIIQoSSIC {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    MeasurableSet (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [outageEventIIQoSSIC_def]
  refine measurableSet_caseII_inter hg₀ hg₁ ?_
  simpa [rateIIQoSSIC_def, rateCaseIII_def] using
    measurable_rateCaseIII (P₀ := P₀) (P₁ := P₁) hg₀ hg₁

theorem measurableSet_outageEventIINHSIC {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    MeasurableSet (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  rw [outageEventIINHSIC_def]
  refine measurableSet_caseII_inter hg₀ hg₁ ?_
  simp_rw [rateIINHSIC_def]
  have hτ : Measurable fun ω ↦ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) :=
    (measurable_interferenceThreshold P₀ (targetSnr Rhat₀)).comp hg₀
  have hr_q : Measurable fun ω ↦ rateIIQoSSIC P₀ P₁ (g₀ ω) (g₁ ω) := by
    simpa [rateIIQoSSIC_def, rateCaseIII_def] using
      measurable_rateCaseIII (P₀ := P₀) (P₁ := P₁) hg₀ hg₁
  exact hr_q.max ((Real.measurable_log.div_const _).comp (measurable_const.add hτ))

theorem measurableSet_caseIIConditionEvent {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ Rhat₀ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    MeasurableSet (caseIIConditionEvent P₀ P₁ Rhat₀ g₀ g₁) := by
  rw [caseIIConditionEvent_def]
  simp only [Set.ofPred_and]
  have hτ : Measurable fun ω ↦ interferenceThreshold P₀ (targetSnr Rhat₀) (g₀ ω) :=
    (measurable_interferenceThreshold P₀ (targetSnr Rhat₀)).comp hg₀
  exact (measurableSet_lt measurable_const hτ).inter
    (measurableSet_lt hτ (measurable_const.mul hg₁))

end Papers.arxiv_2204_06157

end

end

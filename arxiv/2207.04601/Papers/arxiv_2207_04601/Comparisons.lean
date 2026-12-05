module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Some Discussions on PHY Security in DF Relay", arXiv:2207.04601 (v1),
   https://arxiv.org/abs/2207.04601. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Notation
public import Papers.arxiv_2207_04601.ExactSOP
public import Papers.arxiv_2207_04601.HighSNR
public import Papers.arxiv_2207_04601.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytical Cross-Case Comparisons and Numerical Parameter Witnesses

This module formalizes Section III.D (`\label{Remark6}`–`\label{Remark9}`) and verifies the
theoretical analytical orderings for the numerical parameter configurations in Section IV (`sec5`,
Figures 2–4, `\label{Figure1}`–`\label{Figure3}`) of Chongjun Ouyang, Hao Xu, Xujie Zang, and
Hongwen Yang, *Some Discussions on PHY Security in DF Relay* (`arXiv:2207.04601v1`).

## Main declarations

* `sop_lt_sopIII_I`, `sop_lt_sopIII_II`, `sop_order_of_gt`, `sop_order_of_le`: sharp
  analytical orderings among `sopI`, `sopII`, and `sopIII` (with explicit counterexamples
  `remark6_counterexample_gt` and `remark6_counterexample_le` witnessing that Case I and Case II
  are reversed in the prose of `\label{Remark6}`).
* `asympSlope_order_of_gt`, `asympSlope_order_of_lt`, `asympSlope_order_of_le`: analytical
  orderings among `asympSlope1`, `asympSlope2`, and `asympSlope3` (`\label{Remark7}`), plus
  `remark7_counterexample_eq_one` witnessing equality `asympSlope2 = asympSlope1` at `α = 1`.
* `sopLimit_order_of_gt`, `sopLimit_order_of_le`: analytical orderings among the Scenario 2 SOP
  ceilings `sopLimit1`, `sopLimit2`, and `sopLimit3` (`\label{Remark8}`).
* `asympSlopeLim_order_of_gt`, `asympSlopeLim_order_of_le`: analytical orderings among the
  Scenario 2 asymptotic slopes `asympSlopeLim1`, `asympSlopeLim2`, and `asympSlopeLim3`
  (`\label{Remark9}`).
* `sec5_scenario1_witness`, `sec5_scenario2_limit_witness`, `sec5_scenario2_roc_witness`:
  canonical Rayleigh probability-space instantiations at the Section IV parameters (`α = 1/2`,
  `β = 1`, `R = 1/2` / `R = 2`).

## Source correspondence

`conference_101719.tex` (`arXiv:2207.04601v1`):
* `\label{Remark6}` (Section III.D): `sop_lt_sopIII_I`, `sop_lt_sopIII_II`, `sop_order_of_gt`,
  `sop_order_of_le`, `remark6_counterexample_gt`, `remark6_counterexample_le`.
* `\label{Remark7}` (Section III.D): `asympSlope_order_of_gt`, `asympSlope_order_of_lt`,
  `asympSlope_order_of_le`, `remark7_counterexample_eq_one`.
* `\label{Remark8}` (Section III.D): `sopLimit_order_of_gt`, `sopLimit_order_of_le`.
* `\label{Remark9}` (Section III.D): `asympSlopeLim_order_of_gt`, `asympSlopeLim_order_of_le`.
* `\label{sec5}` (Figures 2–4, `\label{Figure1}`–`\label{Figure3}`): `sec5_scenario1_witness`,
  `sec5_scenario2_limit_witness`, `sec5_scenario2_roc_witness`.
-/

public section

namespace Papers.arxiv_2207_04601

open MeasureTheory ProbabilityTheory Real

private lemma two_rpow_sub_one_pos'' {R : ℝ} (hR : 0 < R) : 0 < (2 : ℝ) ^ R - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ R := by
    simpa using Real.one_lt_rpow one_lt_two hR
  linarith

/-! ### Exact SOP Ordering -/

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P`, `0 < γD`, `0 < γR`, `0 < γE`, and
`0 < R`, Case III always has strictly higher SOP than Case I. -/
theorem sop_lt_sopIII_I {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {γD γR γE R : ℝ} (hD : 0 < γD) (hR : 0 < γR) (hE : 0 < γE) (hRate : 0 < R) :
    sopI P h γD γR γE R < sopIII P h γD γR γE R := by
  rw [sopI_eq hh hD hR hE.le hRate, sopIII_eq hh hD hR hE.le hRate, sop1Expr_def, sop3Expr_def]
  have hexp : 0 < Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) := Real.exp_pos _
  have hcomm : -(2 ^ R - 1) / γR - (2 ^ R - 1) / γD =
      -(2 ^ R - 1) / γD - (2 ^ R - 1) / γR := by ring
  rw [hcomm]
  have h1 : 0 < 1 + (2 ^ R / γD) * γE := by positivity
  have h2 : 1 < 1 + (2 ^ R / γR) * γE := by
    have ht : 0 < (2 ^ R / γR) * γE := by positivity
    linarith
  have hden : 1 + (2 ^ R / γD) * γE < (1 + (2 ^ R / γD) * γE) * (1 + (2 ^ R / γR) * γE) := by
    nlinarith
  have hdiv : Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) /
        ((1 + (2 ^ R / γD) * γE) * (1 + (2 ^ R / γR) * γE)) <
      Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γD) * γE) :=
    div_lt_div_of_pos_left hexp h1 hden
  linarith

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P`, `0 < γD`, `0 < γR`, `0 < γE`, and
`0 < R`, Case III always has strictly higher SOP than Case II. -/
theorem sop_lt_sopIII_II {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {γD γR γE R : ℝ} (hD : 0 < γD) (hR : 0 < γR) (hE : 0 < γE) (hRate : 0 < R) :
    sopII P h γD γR γE R < sopIII P h γD γR γE R := by
  rw [sopII_eq hh hD hR hE.le hRate, sopIII_eq hh hD hR hE.le hRate, sop2Expr_def, sop3Expr_def]
  have hexp : 0 < Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) := Real.exp_pos _
  have h2 : 0 < 1 + (2 ^ R / γR) * γE := by positivity
  have h1 : 1 < 1 + (2 ^ R / γD) * γE := by
    have ht : 0 < (2 ^ R / γD) * γE := by positivity
    linarith
  have hden : 1 + (2 ^ R / γR) * γE < (1 + (2 ^ R / γD) * γE) * (1 + (2 ^ R / γR) * γE) := by
    nlinarith
  have hdiv : Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) /
        ((1 + (2 ^ R / γD) * γE) * (1 + (2 ^ R / γR) * γE)) <
      Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γR) * γE) :=
    div_lt_div_of_pos_left hexp h2 hden
  linarith

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P`, `0 < γD`, `0 < γR`, `0 < γE`, `0 < R`,
and `γR < γD`, the exact SOPs satisfy `sopI < sopII < sopIII`. -/
theorem sop_order_of_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {γD γR γE R : ℝ} (hD : 0 < γD) (hR : 0 < γR) (hE : 0 < γE) (hRate : 0 < R)
    (hgt : γR < γD) :
    sopI P h γD γR γE R < sopII P h γD γR γE R ∧
      sopII P h γD γR γE R < sopIII P h γD γR γE R := by
  refine ⟨?_, sop_lt_sopIII_II hh hD hR hE hRate⟩
  rw [sopI_eq hh hD hR hE.le hRate, sopII_eq hh hD hR hE.le hRate, sop1Expr_def, sop2Expr_def]
  have hexp : 0 < Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) := Real.exp_pos _
  have hcomm : -(2 ^ R - 1) / γR - (2 ^ R - 1) / γD =
      -(2 ^ R - 1) / γD - (2 ^ R - 1) / γR := by ring
  rw [hcomm]
  have h1 : 0 < 1 + (2 ^ R / γD) * γE := by positivity
  have h2R_pos : 0 < (2 : ℝ) ^ R := by positivity
  have hdiv_lt : 2 ^ R / γD < 2 ^ R / γR := div_lt_div_of_pos_left h2R_pos hR hgt
  have hden : 1 + (2 ^ R / γD) * γE < 1 + (2 ^ R / γR) * γE := by
    have := mul_lt_mul_of_pos_right hdiv_lt hE
    linarith
  have hfrac : Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γR) * γE) <
      Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γD) * γE) :=
    div_lt_div_of_pos_left hexp h1 hden
  linarith

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P`, `0 < γD`, `0 < γR`, `0 < γE`, `0 < R`,
and `γD ≤ γR`, the exact SOPs satisfy `sopII ≤ sopI < sopIII`. -/
theorem sop_order_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {γD γR γE R : ℝ} (hD : 0 < γD) (hR : 0 < γR) (hE : 0 < γE) (hRate : 0 < R)
    (hle : γD ≤ γR) :
    sopII P h γD γR γE R ≤ sopI P h γD γR γE R ∧
      sopI P h γD γR γE R < sopIII P h γD γR γE R := by
  refine ⟨?_, sop_lt_sopIII_I hh hD hR hE hRate⟩
  rw [sopI_eq hh hD hR hE.le hRate, sopII_eq hh hD hR hE.le hRate, sop1Expr_def, sop2Expr_def]
  have hexp : 0 < Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) := Real.exp_pos _
  have hcomm : -(2 ^ R - 1) / γR - (2 ^ R - 1) / γD =
      -(2 ^ R - 1) / γD - (2 ^ R - 1) / γR := by ring
  rw [hcomm]
  have h2 : 0 < 1 + (2 ^ R / γR) * γE := by positivity
  have h2R_pos : 0 < (2 : ℝ) ^ R := by positivity
  have hdiv_le : 2 ^ R / γR ≤ 2 ^ R / γD := div_le_div_of_nonneg_left h2R_pos.le hD hle
  have hden : 1 + (2 ^ R / γR) * γE ≤ 1 + (2 ^ R / γD) * γE := by
    have := mul_le_mul_of_nonneg_right hdiv_le hE.le
    linarith
  have hfrac : Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γD) * γE) ≤
      Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γR) * γE) :=
    div_le_div_of_nonneg_left hexp.le h2 hden
  linarith

/-- On the canonical Rayleigh probability space `properComplexGaussianMeasure 0 1` with `γD = 2`,
`γR = 1`, `γE = 1`, and `R = 1` (`γR < γD`), `sopI P id 2 1 1 1 < sopII P id 2 1 1 1`. -/
theorem remark6_counterexample_gt :
    let P : Measure (DFLink → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 1
    sopI P id 2 1 1 1 < sopII P id 2 1 1 1 := by
  intro P
  have hh : HasLaw (id : (DFLink → ℂ) → DFLink → ℂ)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) P :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact (sop_order_of_gt hh (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1

/-- On the canonical Rayleigh probability space `properComplexGaussianMeasure 0 1` with `γD = 1`,
`γR = 2`, `γE = 1`, and `R = 1` (`γD ≤ γR`), `sopII P id 1 2 1 1 < sopI P id 1 2 1 1`. -/
theorem remark6_counterexample_le :
    let P : Measure (DFLink → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 1
    sopII P id 1 2 1 1 < sopI P id 1 2 1 1 := by
  intro P
  have hh : HasLaw (id : (DFLink → ℂ) → DFLink → ℂ)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) P :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hswap1 : sopII P id 1 2 1 1 = sopI P id 2 1 1 1 := by
    rw [sopII_eq hh (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      sopI_eq hh (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact sop2Expr_eq_sop1Expr_swap _ _ _ _
  have hswap2 : sopI P id 1 2 1 1 = sopII P id 2 1 1 1 := by
    rw [sopI_eq hh (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      sopII_eq hh (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact (sop2Expr_eq_sop1Expr_swap _ _ _ _).symm
  rw [hswap1, hswap2]
  exact remark6_counterexample_gt

/-! ### Scenario 1 Asymptotic Slope Ordering -/

/-- Under `1 < α` and `0 < γE`, the Scenario 1 high-SNR slopes satisfy
`asympSlope2 α γE R < asympSlope1 α γE R < asympSlope3 α γE R` for every `R`. -/
theorem asympSlope_order_of_gt {α γE R : ℝ} (hα : 1 < α) (hE : 0 < γE) :
    asympSlope2 α γE R < asympSlope1 α γE R ∧ asympSlope1 α γE R < asympSlope3 α γE R := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have h2R : 0 < (2 : ℝ) ^ R := by positivity
  have h2RE : 0 < (2 : ℝ) ^ R * γE := mul_pos h2R hE
  rw [asympSlope1_def, asympSlope2_def, asympSlope3_def]
  constructor
  · have hdiv : 2 ^ R * γE / α < 2 ^ R * γE := by
      rw [div_lt_iff₀ hα_pos]
      exact lt_mul_of_one_lt_right h2RE hα
    linarith
  · have hdiv : 0 < 2 ^ R * γE / α := div_pos h2RE hα_pos
    have hmul : 2 ^ R * γE * (1 + 1 / α) = 2 ^ R * γE + 2 ^ R * γE / α := by ring
    linarith

/-- Under `0 < α < 1` and `0 < γE`, the Scenario 1 high-SNR slopes satisfy
`asympSlope1 α γE R < asympSlope2 α γE R < asympSlope3 α γE R` for every `R`. -/
theorem asympSlope_order_of_lt {α γE R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hE : 0 < γE) :
    asympSlope1 α γE R < asympSlope2 α γE R ∧ asympSlope2 α γE R < asympSlope3 α γE R := by
  have h2R : 0 < (2 : ℝ) ^ R := by positivity
  have h2RE : 0 < (2 : ℝ) ^ R * γE := mul_pos h2R hE
  rw [asympSlope1_def, asympSlope2_def, asympSlope3_def]
  constructor
  · have hdiv : 2 ^ R * γE < 2 ^ R * γE / α := by
      rw [lt_div_iff₀ hα0]
      exact mul_lt_of_lt_one_right h2RE hα1
    linarith
  · have hmul : 2 ^ R * γE * (1 + 1 / α) = 2 ^ R * γE + 2 ^ R * γE / α := by ring
    linarith

/-- Under `0 < α ≤ 1` and `0 < γE`, the Scenario 1 high-SNR slopes satisfy
`asympSlope1 α γE R ≤ asympSlope2 α γE R < asympSlope3 α γE R` for every `R`. -/
theorem asympSlope_order_of_le {α γE R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : 0 < γE) :
    asympSlope1 α γE R ≤ asympSlope2 α γE R ∧ asympSlope2 α γE R < asympSlope3 α γE R := by
  have h2R : 0 < (2 : ℝ) ^ R := by positivity
  have h2RE : 0 < (2 : ℝ) ^ R * γE := mul_pos h2R hE
  rw [asympSlope1_def, asympSlope2_def, asympSlope3_def]
  constructor
  · have hdiv : 2 ^ R * γE ≤ 2 ^ R * γE / α := by
      rw [le_div_iff₀ hα0]
      exact mul_le_of_le_one_right h2RE.le hα1
    linarith
  · have hmul : 2 ^ R * γE * (1 + 1 / α) = 2 ^ R * γE + 2 ^ R * γE / α := by ring
    linarith

/-- Boundary witness at `α = 1`, `γE = 1`, `R = 1`: `asympSlope2 1 1 1 = asympSlope1 1 1 1`,
refuting the universally quantified strict inequality `asympSlope1 α γE R < asympSlope2 α γE R`
over `0 < α ≤ 1`. -/
theorem remark7_counterexample_eq_one :
    asympSlope2 1 1 1 = asympSlope1 1 1 1 ∧
      ¬ (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ γE : ℝ, 0 < γE → ∀ R : ℝ, 0 < R →
        asympSlope1 α γE R < asympSlope2 α γE R) := by
  have heq : asympSlope2 1 1 1 = asympSlope1 1 1 1 := by
    rw [asympSlope2_def, asympSlope1_def]
    ring
  refine ⟨heq, fun hall ↦ ?_⟩
  have hlt := hall 1 zero_lt_one le_rfl 1 zero_lt_one 1 zero_lt_one
  linarith

/-! ### Scenario 2 Limit and Slope Orderings -/

/-- Under `0 < α`, `0 < β`, Case III's Scenario 2 ceiling strictly exceeds Case I's and Case II's.
-/
private lemma sopLimit_lt_sopLimit3 {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    sopLimit1 α β R < sopLimit3 α β R ∧ sopLimit2 β R < sopLimit3 α β R := by
  rw [sopLimit1_def, sopLimit2_def, sopLimit3_def]
  have hden1 : 0 < 1 + (α / β) * 2 ^ R := by positivity
  have hden2 : 0 < 1 + (1 / β) * 2 ^ R := by positivity
  have hgt1 : 1 < 1 + (α / β) * 2 ^ R := by
    have : 0 < (α / β) * (2 : ℝ) ^ R := by positivity
    linarith
  have hgt2 : 1 < 1 + (1 / β) * 2 ^ R := by
    have : 0 < (1 / β) * (2 : ℝ) ^ R := by positivity
    linarith
  have hprod_eq : (β / (β + α * 2 ^ R)) * (β / (β + 2 ^ R)) =
      1 / ((1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R)) := by
    field_simp [hβ.ne']
  rw [hprod_eq]
  constructor
  · have hmul : 1 + (α / β) * 2 ^ R < (1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R) := by
      nlinarith
    have := div_lt_div_of_pos_left zero_lt_one hden1 hmul
    linarith
  · have hmul : 1 + (1 / β) * 2 ^ R < (1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R) := by
      nlinarith
    have := div_lt_div_of_pos_left zero_lt_one hden2 hmul
    linarith

/-- Under `1 < α` and `0 < β`, the Scenario 2 SOP ceilings satisfy
`sopLimit2 β R < sopLimit1 α β R < sopLimit3 α β R` for every `R`. -/
theorem sopLimit_order_of_gt {α β R : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    sopLimit2 β R < sopLimit1 α β R ∧ sopLimit1 α β R < sopLimit3 α β R := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  refine ⟨?_, (sopLimit_lt_sopLimit3 hα_pos hβ).1⟩
  rw [sopLimit1_def, sopLimit2_def]
  have h2R : 0 < (2 : ℝ) ^ R := by positivity
  have hden2 : 0 < 1 + (1 / β) * 2 ^ R := by positivity
  have hden_lt : 1 + (1 / β) * 2 ^ R < 1 + (α / β) * 2 ^ R := by
    have h1 : 1 / β < α / β := div_lt_div_of_pos_right hα hβ
    nlinarith
  have := div_lt_div_of_pos_left zero_lt_one hden2 hden_lt
  linarith

/-- Under `0 < α ≤ 1` and `0 < β`, the Scenario 2 SOP ceilings satisfy
`sopLimit1 α β R ≤ sopLimit2 β R < sopLimit3 α β R` for every `R`. -/
theorem sopLimit_order_of_le {α β R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) :
    sopLimit1 α β R ≤ sopLimit2 β R ∧ sopLimit2 β R < sopLimit3 α β R := by
  refine ⟨?_, (sopLimit_lt_sopLimit3 hα0 hβ).2⟩
  rw [sopLimit1_def, sopLimit2_def]
  have h2R : 0 < (2 : ℝ) ^ R := by positivity
  have hden1 : 0 < 1 + (α / β) * 2 ^ R := by positivity
  have hden_le : 1 + (α / β) * 2 ^ R ≤ 1 + (1 / β) * 2 ^ R := by
    have h1 : α / β ≤ 1 / β := div_le_div_of_nonneg_right hα1 hβ.le
    nlinarith
  have := div_le_div_of_nonneg_left zero_le_one hden1 hden_le
  linarith

/-- Under `1 < α`, `0 < β`, and `0 < R`, the Scenario 2 asymptotic slopes satisfy
`asympSlopeLim3 α β R < asympSlopeLim1 α β R < asympSlopeLim2 α β R`. -/
theorem asympSlopeLim_order_of_gt {α β R : ℝ} (hα : 1 < α) (hβ : 0 < β) (hR : 0 < R) :
    asympSlopeLim3 α β R < asympSlopeLim1 α β R ∧
      asympSlopeLim1 α β R < asympSlopeLim2 α β R := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have h2R_sub := two_rpow_sub_one_pos'' hR
  have hnum : 0 < (2 ^ R - 1) * (1 + 1 / α) := by positivity
  have h2R : 0 < (2 : ℝ) ^ R := by positivity
  have hden1 : 0 < 1 + (α / β) * 2 ^ R := by positivity
  have hden2 : 0 < 1 + (1 / β) * 2 ^ R := by positivity
  have hgt2 : 1 < 1 + (1 / β) * 2 ^ R := by
    have : 0 < (1 / β) * (2 : ℝ) ^ R := by positivity
    linarith
  rw [asympSlopeLim1_def, asympSlopeLim2_def, asympSlopeLim3_def]
  constructor
  · have hmul : 1 + (α / β) * 2 ^ R < (1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R) := by
      nlinarith
    exact div_lt_div_of_pos_left hnum hden1 hmul
  · have h1 : 1 / β < α / β := div_lt_div_of_pos_right hα hβ
    have hden_lt : 1 + (1 / β) * 2 ^ R < 1 + (α / β) * 2 ^ R := by nlinarith
    exact div_lt_div_of_pos_left hnum hden2 hden_lt

/-- Under `0 < α ≤ 1`, `0 < β`, and `0 < R`, the Scenario 2 asymptotic slopes satisfy
`asympSlopeLim3 α β R < asympSlopeLim2 α β R ≤ asympSlopeLim1 α β R`. -/
theorem asympSlopeLim_order_of_le {α β R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hR : 0 < R) :
    asympSlopeLim3 α β R < asympSlopeLim2 α β R ∧
      asympSlopeLim2 α β R ≤ asympSlopeLim1 α β R := by
  have h2R_sub := two_rpow_sub_one_pos'' hR
  have hnum : 0 < (2 ^ R - 1) * (1 + 1 / α) := by positivity
  have h2R : 0 < (2 : ℝ) ^ R := by positivity
  have hden1 : 0 < 1 + (α / β) * 2 ^ R := by positivity
  have hden2 : 0 < 1 + (1 / β) * 2 ^ R := by positivity
  have hgt1 : 1 < 1 + (α / β) * 2 ^ R := by
    have : 0 < (α / β) * (2 : ℝ) ^ R := by positivity
    linarith
  rw [asympSlopeLim1_def, asympSlopeLim2_def, asympSlopeLim3_def]
  constructor
  · have hmul : 1 + (1 / β) * 2 ^ R < (1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R) := by
      nlinarith
    exact div_lt_div_of_pos_left hnum hden2 hmul
  · have h1 : α / β ≤ 1 / β := div_le_div_of_nonneg_right hα1 hβ.le
    have hden_le : 1 + (α / β) * 2 ^ R ≤ 1 + (1 / β) * 2 ^ R := by nlinarith
    exact div_le_div_of_nonneg_left hnum.le hden1 hden_le

/-! ### Numerical Parameter Witnesses -/

/-- Scenario 1 parameter witness (`γR = (1 / 2) * γD`, `R = 1 / 2`): on the canonical Rayleigh
space `properComplexGaussianMeasure 0 1`, for every `0 < γD` and `0 < γE`,
`sopI < sopII < sopIII` and `asympSlope1 < asympSlope2 < asympSlope3`. -/
theorem sec5_scenario1_witness {γD γE : ℝ} (hD : 0 < γD) (hE : 0 < γE) :
    let P : Measure (DFLink → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 1
    sopI P id γD ((1 / 2) * γD) γE (1 / 2) < sopII P id γD ((1 / 2) * γD) γE (1 / 2) ∧
      sopII P id γD ((1 / 2) * γD) γE (1 / 2) < sopIII P id γD ((1 / 2) * γD) γE (1 / 2) ∧
      asympSlope1 (1 / 2) γE (1 / 2) < asympSlope2 (1 / 2) γE (1 / 2) ∧
      asympSlope2 (1 / 2) γE (1 / 2) < asympSlope3 (1 / 2) γE (1 / 2) := by
  intro P
  have hh : HasLaw (id : (DFLink → ℂ) → DFLink → ℂ)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) P :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hsop := sop_order_of_gt hh (γD := γD) (γR := (1 / 2) * γD) (γE := γE) (R := 1 / 2)
    hD (by positivity) hE (by norm_num) (by linarith)
  have hslope := asympSlope_order_of_lt (α := 1 / 2) (R := 1 / 2) (by norm_num) (by norm_num) hE
  exact ⟨hsop.1, hsop.2, hslope.1, hslope.2⟩

/-- Scenario 2 ceiling witness at `α = 1 / 2`, `β = 1`, `R = 1 / 2`:
`sopLimit1 (1 / 2) 1 (1 / 2) < sopLimit2 1 (1 / 2) < sopLimit3 (1 / 2) 1 (1 / 2)`. -/
theorem sec5_scenario2_limit_witness :
    sopLimit1 (1 / 2) 1 (1 / 2) < sopLimit2 1 (1 / 2) ∧
      sopLimit2 1 (1 / 2) < sopLimit3 (1 / 2) 1 (1 / 2) := by
  have h := (sopLimit_lt_sopLimit3 (α := 1 / 2) (β := 1) (R := 1 / 2) (by norm_num) one_pos).2
  refine ⟨?_, h⟩
  rw [sopLimit1_def, sopLimit2_def]
  have h2R : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hden1 : 0 < 1 + ((1 / 2 : ℝ) / 1) * 2 ^ (1 / 2 : ℝ) := by positivity
  have hlt : 1 + ((1 / 2 : ℝ) / 1) * 2 ^ (1 / 2 : ℝ) < 1 + (1 / 1) * 2 ^ (1 / 2 : ℝ) := by
    nlinarith
  have hdiv := div_lt_div_of_pos_left zero_lt_one hden1 hlt
  linarith

/-- Scenario 2 asymptotic slope witness at `α = 1 / 2`, `β = 1`, `R = 2`:
`asympSlopeLim3 (1 / 2) 1 2 < asympSlopeLim2 (1 / 2) 1 2 < asympSlopeLim1 (1 / 2) 1 2`. -/
theorem sec5_scenario2_roc_witness :
    asympSlopeLim3 (1 / 2) 1 2 < asympSlopeLim2 (1 / 2) 1 2 ∧
      asympSlopeLim2 (1 / 2) 1 2 < asympSlopeLim1 (1 / 2) 1 2 := by
  have h := (asympSlopeLim_order_of_le (α := 1 / 2) (β := 1) (R := 2)
    (by norm_num) (by norm_num) one_pos (by norm_num)).1
  refine ⟨h, ?_⟩
  rw [asympSlopeLim1_def, asympSlopeLim2_def]
  norm_num

end Papers.arxiv_2207_04601

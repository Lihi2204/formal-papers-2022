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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Notation
public import Papers.arxiv_2207_04601.ExactSOP
public import Papers.arxiv_2207_04601.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# High-SNR Asymptotic SOP and Secrecy Diversity Order

This module formalizes the high-SNR asymptotic expansions and secrecy diversity order (SDO)
theorems and remarks in Section III of Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang,
*Some Discussions on PHY Security in DF Relay* (`arXiv:2207.04601v1`):
* Scenario 1 (`γE` fixed, `γR = α * γD`, `γD → ∞`):
  `\label{Theorem_Case1_2}`, Remark 1, `\label{Theorem_Case2_2}`, `\label{Theorem_Case3_2}`.
* Scenario 2 (`γR = α * γD`, `γE = (α / β) * γD`, `γD → ∞`):
  `\label{Theorem_Case1_3}`, Remarks 2–5, `\label{Theorem_Case2_3}`, `\label{Theorem_Case3_3}`.

## Main declarations

* `Papers.«arxiv-2207.04601».asympSlope1`, `asympSlope2`, `asympSlope3`: first-order high-SNR
  SOP slopes $\mathcal{M}_1, \mathcal{M}_2, \mathcal{M}_3$ under Scenario 1.
* `Papers.«arxiv-2207.04601».sopLimit1`, `sopLimit2`, `sopLimit3`: high-SNR SOP ceilings
  $\mathcal{P}_1^{\lim}, \mathcal{P}_2^{\lim}, \mathcal{P}_3^{\lim}$ under Scenario 2.
* `Papers.«arxiv-2207.04601».asympSlopeLim1`, `asympSlopeLim2`, `asympSlopeLim3`: first-order
  slopes $\hat{\mathcal{M}}_1, \hat{\mathcal{M}}_2, \hat{\mathcal{M}}_3$ for
  $\mathcal{P}_i - \mathcal{P}_i^{\lim}$ under Scenario 2.
* `sopI_scenario1_isBigO_error`, `sopII_scenario1_isBigO_error`,
  `sopIII_scenario1_isBigO_error`, `sopI_scenario1_isEquivalent`,
  `sopII_scenario1_isEquivalent`, `sopIII_scenario1_isEquivalent`,
  `sopI_scenario1_tendsto_zero`, `sopII_scenario1_tendsto_zero`,
  `sopIII_scenario1_tendsto_zero`, `sopI_scenario1_sdo`, `sopII_scenario1_sdo`,
  `sopIII_scenario1_sdo`: Scenario 1 $O(\bar{\gamma}_D^{-2})$ error bounds, asymptotic
  equivalences $\mathcal{P}_i \sim \mathcal{M}_i \bar{\gamma}_D^{-1}$, zero limits, and SDO $= 1$.
* `sopI_scenario2_isBigO_error`, `sopII_scenario2_isBigO_error`,
  `sopIII_scenario2_isBigO_error`, `sopI_scenario2_sub_isEquivalent`,
  `sopII_scenario2_sub_isEquivalent`, `sopIII_scenario2_sub_isEquivalent`,
  `sopI_scenario2_tendsto`, `sopII_scenario2_tendsto`, `sopIII_scenario2_tendsto`,
  `sopI_scenario2_sdo`, `sopII_scenario2_sdo`, `sopIII_scenario2_sdo`: Scenario 2
  $O(\bar{\gamma}_D^{-2})$ error bounds, asymptotic equivalences
  $\mathcal{P}_i - \mathcal{P}_i^{\lim} \sim \hat{\mathcal{M}}_i \bar{\gamma}_D^{-1}$,
  positive limits $\mathcal{P}_i^{\lim} > 0$, and SDO $= 1$.

## Source correspondence

`conference_101719.tex` (`arXiv:2207.04601v1`):
* `\label{Theorem_Case1_2}`, Remarks 1 and 3: `asympSlope1`, `sopI_scenario1_*`.
* `\label{Theorem_Case1_3}`, Remarks 2 and 3: `sopLimit1`, `asympSlopeLim1`, `sopI_scenario2_*`.
* `\label{Theorem_Case2_2}`, `\label{Theorem_Case2_3}`, Remark 4: `asympSlope2`, `sopLimit2`,
  `asympSlopeLim2`, `sopII_scenario1_*`, `sopII_scenario2_*`.
* `\label{Theorem_Case3_2}`, `\label{Theorem_Case3_3}`, Remark 5: `asympSlope3`, `sopLimit3`,
  `asympSlopeLim3`, `sopIII_scenario1_*`, `sopIII_scenario2_*`.
-/

public section

namespace Papers.arxiv_2207_04601

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

/-! ### Asymptotic Coefficient Definitions -/

/-- Scenario 1 high-SNR SOP slope `M_1 = (2^R - 1)(1 + 1/α) + 2^R * γE`. -/
noncomputable def asympSlope1 (α γE R : ℝ) : ℝ :=
  (2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE

/-- Definitional unfolding of `asympSlope1`. -/
theorem asympSlope1_def (α γE R : ℝ) :
    asympSlope1 α γE R = (2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE := by
  rfl

/-- Scenario 1 high-SNR SOP slope `M_2 = (2^R - 1)(1 + 1/α) + 2^R * γE / α`. -/
noncomputable def asympSlope2 (α γE R : ℝ) : ℝ :=
  (2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE / α

/-- Definitional unfolding of `asympSlope2`. -/
theorem asympSlope2_def (α γE R : ℝ) :
    asympSlope2 α γE R = (2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE / α := by
  rfl

/-- Scenario 1 high-SNR SOP slope `M_3 = (2^R - 1)(1 + 1/α) + 2^R * γE * (1 + 1/α)`. -/
noncomputable def asympSlope3 (α γE R : ℝ) : ℝ :=
  (2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE * (1 + 1 / α)

/-- Definitional unfolding of `asympSlope3`. -/
theorem asympSlope3_def (α γE R : ℝ) :
    asympSlope3 α γE R = (2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE * (1 + 1 / α) := by
  rfl

/-- Scenario 2 high-SNR SOP ceiling `P_1^{lim} = 1 - 1 / (1 + (α / β) * 2^R)`. -/
noncomputable def sopLimit1 (α β R : ℝ) : ℝ :=
  1 - 1 / (1 + (α / β) * 2 ^ R)

/-- Definitional unfolding of `sopLimit1`. -/
theorem sopLimit1_def (α β R : ℝ) :
    sopLimit1 α β R = 1 - 1 / (1 + (α / β) * 2 ^ R) := by
  rfl

/-- Scenario 2 high-SNR SOP ceiling `P_2^{lim} = 1 - 1 / (1 + (1 / β) * 2^R)`. -/
noncomputable def sopLimit2 (β R : ℝ) : ℝ :=
  1 - 1 / (1 + (1 / β) * 2 ^ R)

/-- Definitional unfolding of `sopLimit2`. -/
theorem sopLimit2_def (β R : ℝ) :
    sopLimit2 β R = 1 - 1 / (1 + (1 / β) * 2 ^ R) := by
  rfl

/-- Scenario 2 high-SNR SOP ceiling
`P_3^{lim} = 1 - (β / (β + α * 2^R)) * (β / (β + 2^R))`. -/
noncomputable def sopLimit3 (α β R : ℝ) : ℝ :=
  1 - (β / (β + α * 2 ^ R)) * (β / (β + 2 ^ R))

/-- Definitional unfolding of `sopLimit3`. -/
theorem sopLimit3_def (α β R : ℝ) :
    sopLimit3 α β R = 1 - (β / (β + α * 2 ^ R)) * (β / (β + 2 ^ R)) := by
  rfl

/-- Scenario 2 asymptotic coefficient `M̂_1 = (2^R - 1)(1 + 1/α) / (1 + (α / β) * 2^R)`. -/
noncomputable def asympSlopeLim1 (α β R : ℝ) : ℝ :=
  ((2 ^ R - 1) * (1 + 1 / α)) / (1 + (α / β) * 2 ^ R)

/-- Definitional unfolding of `asympSlopeLim1`. -/
theorem asympSlopeLim1_def (α β R : ℝ) :
    asympSlopeLim1 α β R = ((2 ^ R - 1) * (1 + 1 / α)) / (1 + (α / β) * 2 ^ R) := by
  rfl

/-- Scenario 2 asymptotic coefficient `M̂_2 = (2^R - 1)(1 + 1/α) / (1 + (1 / β) * 2^R)`. -/
noncomputable def asympSlopeLim2 (α β R : ℝ) : ℝ :=
  ((2 ^ R - 1) * (1 + 1 / α)) / (1 + (1 / β) * 2 ^ R)

/-- Definitional unfolding of `asympSlopeLim2`. -/
theorem asympSlopeLim2_def (α β R : ℝ) :
    asympSlopeLim2 α β R = ((2 ^ R - 1) * (1 + 1 / α)) / (1 + (1 / β) * 2 ^ R) := by
  rfl

/-- Scenario 2 asymptotic coefficient
`M̂_3 = (2^R - 1)(1 + 1/α) / ((1 + (α / β) * 2^R) * (1 + (1 / β) * 2^R))`. -/
noncomputable def asympSlopeLim3 (α β R : ℝ) : ℝ :=
  ((2 ^ R - 1) * (1 + 1 / α)) / ((1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R))

/-- Definitional unfolding of `asympSlopeLim3`. -/
theorem asympSlopeLim3_def (α β R : ℝ) :
    asympSlopeLim3 α β R =
      ((2 ^ R - 1) * (1 + 1 / α)) / ((1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R)) := by
  rfl

private lemma two_rpow_sub_one_pos' {R : ℝ} (hR : 0 < R) : 0 < (2 : ℝ) ^ R - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ R := by
    simpa using Real.one_lt_rpow one_lt_two hR
  linarith

/-- Positivity of `asympSlope1` for `0 < α`, `0 ≤ γE`, `0 < R`. -/
theorem asympSlope1_pos {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    0 < asympSlope1 α γE R := by
  have h2R := two_rpow_sub_one_pos' hR
  rw [asympSlope1_def]
  positivity

/-- Positivity of `asympSlope2` for `0 < α`, `0 ≤ γE`, `0 < R`. -/
theorem asympSlope2_pos {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    0 < asympSlope2 α γE R := by
  have h2R := two_rpow_sub_one_pos' hR
  rw [asympSlope2_def]
  positivity

/-- Positivity of `asympSlope3` for `0 < α`, `0 ≤ γE`, `0 < R`. -/
theorem asympSlope3_pos {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    0 < asympSlope3 α γE R := by
  have h2R := two_rpow_sub_one_pos' hR
  rw [asympSlope3_def]
  positivity

/-- Positivity of `sopLimit1 α β R` for `0 < α`, `0 < β`. -/
theorem sopLimit1_pos {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < sopLimit1 α β R := by
  rw [sopLimit1_def, sub_pos, div_lt_one (by positivity)]
  have hterm : 0 < (α / β) * (2 : ℝ) ^ R := by positivity
  linarith

/-- `0 < sopLimit2 β R` for `0 < β`. -/
theorem sopLimit2_pos {β R : ℝ} (hβ : 0 < β) :
    0 < sopLimit2 β R := by
  rw [sopLimit2_def, sub_pos, div_lt_one (by positivity)]
  have hterm : 0 < (1 / β) * (2 : ℝ) ^ R := by positivity
  linarith

/-- `0 < sopLimit3 α β R` for `0 < α`, `0 < β`. -/
theorem sopLimit3_pos {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < sopLimit3 α β R := by
  rw [sopLimit3_def, sub_pos]
  have h1 : β / (β + α * (2 : ℝ) ^ R) < 1 := (div_lt_one (by positivity)).2 (by
    have ht : 0 < α * (2 : ℝ) ^ R := by positivity
    linarith)
  have h2 : β / (β + (2 : ℝ) ^ R) < 1 := (div_lt_one (by positivity)).2 (by
    have ht : 0 < (2 : ℝ) ^ R := by positivity
    linarith)
  nlinarith [div_nonneg hβ.le (by positivity : 0 ≤ β + (2 : ℝ) ^ R)]

/-- Positivity of `asympSlopeLim1` for `0 < α`, `0 < β`, `0 < R`. -/
theorem asympSlopeLim1_pos {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    0 < asympSlopeLim1 α β R := by
  have h2R := two_rpow_sub_one_pos' hR
  rw [asympSlopeLim1_def]
  positivity

/-- Positivity of `asympSlopeLim2` for `0 < α`, `0 < β`, `0 < R`. -/
theorem asympSlopeLim2_pos {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    0 < asympSlopeLim2 α β R := by
  have h2R := two_rpow_sub_one_pos' hR
  rw [asympSlopeLim2_def]
  positivity

/-- Positivity of `asympSlopeLim3` for `0 < α`, `0 < β`, `0 < R`. -/
theorem asympSlopeLim3_pos {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    0 < asympSlopeLim3 α β R := by
  have h2R := two_rpow_sub_one_pos' hR
  rw [asympSlopeLim3_def]
  positivity

/-! ### Reusable Second-Order Taylor Remainder Bounds -/

private lemma exp_neg_sub_linear_isBigO (c : ℝ) :
    (fun γ : ℝ ↦ Real.exp (-c * γ⁻¹) - (1 - c * γ⁻¹)) =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹) := by
  have h0 : (fun t : ℝ ↦ Real.exp t - (1 + t)) =O[𝓝 0] (fun t ↦ t ^ 2) := by
    have hbig := Real.exp_sub_sum_range_isBigO_pow 2
    refine hbig.congr_left fun t ↦ ?_
    simp [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial]
  have htend : Tendsto (fun γ : ℝ ↦ -c * γ⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := -c)).mul tendsto_inv_atTop_zero
  have hcomp := h0.comp_tendsto htend
  refine (hcomp.trans (IsBigO.of_bound (c ^ 2) ?_)).congr_left fun γ ↦ ?_
  · refine eventually_atTop.2 ⟨1, fun γ _ ↦ ?_⟩
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_mul, abs_neg, mul_pow,
      inv_pow, sq_abs]
    rw [abs_of_nonneg (inv_nonneg.2 (sq_nonneg γ))]
  · simp only [Function.comp_apply]
    ring

private lemma one_sub_exp_neg_div_prod_isBigO (c d₁ d₂ : ℝ) (hc : 0 < c) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) :
    (fun γ : ℝ ↦ (1 - Real.exp (-c * γ⁻¹) / ((1 + d₁ * γ⁻¹) * (1 + d₂ * γ⁻¹))) -
        (c + d₁ + d₂) * γ⁻¹) =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹) := by
  let errExp : ℝ → ℝ := fun γ ↦ Real.exp (-c * γ⁻¹) - (1 - c * γ⁻¹)
  let errDen : ℝ → ℝ := fun γ ↦
    1 / ((1 + d₁ * γ⁻¹) * (1 + d₂ * γ⁻¹)) - (1 - (d₁ + d₂) * γ⁻¹)
  have herrExp : errExp =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹) := exp_neg_sub_linear_isBigO c
  have herrDen : errDen =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹) := by
    refine IsBigO.of_bound (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2 + d₁ * d₂ * (d₁ + d₂)) ?_
    refine eventually_atTop.2 ⟨max 1 (d₁ * d₂), fun γ hγ ↦ ?_⟩
    have hγ1 : 1 ≤ γ := le_trans (le_max_left _ _) hγ
    have hγpos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
    have hden : 1 ≤ (1 + d₁ * γ⁻¹) * (1 + d₂ * γ⁻¹) := by
      have ha : 0 ≤ d₁ * γ⁻¹ := mul_nonneg hd₁ (inv_nonneg.2 hγpos.le)
      have hb : 0 ≤ d₂ * γ⁻¹ := mul_nonneg hd₂ (inv_nonneg.2 hγpos.le)
      nlinarith
    have hid : errDen γ =
        ((d₁ + d₂) ^ 2 * γ⁻¹ ^ 2 + d₁ * d₂ * γ⁻¹ ^ 2 * ((d₁ + d₂) * γ⁻¹ - 1)) /
          ((1 + d₁ * γ⁻¹) * (1 + d₂ * γ⁻¹)) := by
      dsimp only [errDen]
      have hden_pos : (1 + d₁ * γ⁻¹) * (1 + d₂ * γ⁻¹) ≠ 0 := by positivity
      field_simp [hden_pos]
      ring
    rw [Real.norm_eq_abs, hid, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sq_nonneg γ))]
    have hnum_abs : |((d₁ + d₂) ^ 2 * γ⁻¹ ^ 2 +
          d₁ * d₂ * γ⁻¹ ^ 2 * ((d₁ + d₂) * γ⁻¹ - 1))| ≤
        (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2 + d₁ * d₂ * (d₁ + d₂)) * (γ ^ 2)⁻¹ := by
      have h1 : (d₁ + d₂) ^ 2 * γ⁻¹ ^ 2 + d₁ * d₂ * γ⁻¹ ^ 2 * ((d₁ + d₂) * γ⁻¹ - 1) =
          (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2 + d₁ * d₂ * (d₁ + d₂) * γ⁻¹) * (γ ^ 2)⁻¹ := by
        rw [inv_pow]
        ring
      rw [h1, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg γ))]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (sq_nonneg γ))
      have hpos_coef : 0 ≤ d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2 + d₁ * d₂ * (d₁ + d₂) * γ⁻¹ := by positivity
      rw [abs_of_nonneg hpos_coef]
      have hinv1 : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
      nlinarith [mul_nonneg (mul_nonneg hd₁ hd₂) (add_nonneg hd₁ hd₂)]
    calc
      |((d₁ + d₂) ^ 2 * γ⁻¹ ^ 2 + d₁ * d₂ * γ⁻¹ ^ 2 * ((d₁ + d₂) * γ⁻¹ - 1)) /
          ((1 + d₁ * γ⁻¹) * (1 + d₂ * γ⁻¹))|
        = |((d₁ + d₂) ^ 2 * γ⁻¹ ^ 2 + d₁ * d₂ * γ⁻¹ ^ 2 * ((d₁ + d₂) * γ⁻¹ - 1))| /
            |((1 + d₁ * γ⁻¹) * (1 + d₂ * γ⁻¹))| := abs_div _ _
      _ ≤ |((d₁ + d₂) ^ 2 * γ⁻¹ ^ 2 + d₁ * d₂ * γ⁻¹ ^ 2 * ((d₁ + d₂) * γ⁻¹ - 1))| / 1 := by
          gcongr
          rwa [abs_of_nonneg (zero_le_one.trans hden)]
      _ = |((d₁ + d₂) ^ 2 * γ⁻¹ ^ 2 + d₁ * d₂ * γ⁻¹ ^ 2 * ((d₁ + d₂) * γ⁻¹ - 1))| := div_one _
      _ ≤ _ := hnum_abs
  have hinvSq : (fun γ : ℝ ↦ (-c * (d₁ + d₂)) * (γ ^ 2)⁻¹) =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹) :=
    (isBigO_refl _ _).const_mul_left _
  have hcross1 : (fun γ : ℝ ↦ errExp γ * (1 - (d₁ + d₂) * γ⁻¹)) =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹) := by
    have hbd : (fun γ : ℝ ↦ 1 - (d₁ + d₂) * γ⁻¹) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := d₁ + d₂)).mul tendsto_inv_atTop_zero)).isBigO_one ℝ
    simpa using herrExp.mul hbd
  have hcross2 : (fun γ : ℝ ↦ Real.exp (-c * γ⁻¹) * errDen γ) =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹) := by
    have hbd : (fun γ : ℝ ↦ Real.exp (-c * γ⁻¹)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun γ hγ ↦ ?_⟩)
      have hle : -c * γ⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le)
        (inv_nonneg.2 (zero_le_one.trans hγ))
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using Real.exp_le_one_iff.2 hle
    simpa using hbd.mul herrDen
  have htot := ((hinvSq.sub hcross1).sub hcross2)
  refine htot.congr_left fun γ ↦ ?_
  dsimp only [errExp, errDen]
  rw [← inv_pow]
  ring

private lemma isEquivalent_slope_of_isBigO_invSq {f : ℝ → ℝ} {M : ℝ} (hM : M ≠ 0)
    (herr : (fun γ ↦ f γ - M * γ⁻¹) =O[atTop] (fun γ ↦ (γ ^ 2)⁻¹)) :
    f ~[atTop] (fun γ ↦ M * γ⁻¹) := by
  refine IsLittleO.isEquivalent ?_
  have hinv : (fun γ : ℝ ↦ (γ ^ 2)⁻¹) =o[atTop] (fun γ ↦ M * γ⁻¹) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hfn : ∀ᶠ γ : ℝ in atTop, ((γ ^ 2)⁻¹ / (M * γ⁻¹)) = M⁻¹ * γ⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
        field_simp [hγ.ne', hM]
      rw [tendsto_congr' hfn]
      simpa using (tendsto_const_nhds (x := M⁻¹)).mul tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ hzero
      exfalso
      exact (mul_ne_zero hM (inv_ne_zero hγ.ne')) hzero
  exact herr.trans_isLittleO hinv

private lemma tendsto_sdo_one_of_isEquivalent {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (heq : f ~[atTop] (fun γ ↦ M * γ⁻¹)) :
    Tendsto (fun γ ↦ -(Real.log (f γ) / Real.log γ)) atTop (𝓝 1) := by
  obtain ⟨φ, hφ, hmul⟩ := heq.exists_eq_mul
  have hcongr : (fun γ ↦ -(Real.log (f γ) / Real.log γ)) =ᶠ[atTop]
      fun γ ↦ -(Real.log (φ γ) + Real.log M - Real.log γ) / Real.log γ := by
    filter_upwards [hmul, hφ.eventually_const_lt zero_lt_one, eventually_gt_atTop (1 : ℝ)] with
      γ hγ hφpos hγ1
    rw [hγ, Pi.mul_apply, Real.log_mul hφpos.ne' (mul_ne_zero hM.ne' (inv_ne_zero (by linarith))),
      Real.log_mul hM.ne' (inv_ne_zero (by linarith)), Real.log_inv]
    ring
  rw [tendsto_congr' hcongr]
  have hlim_fun : (fun γ : ℝ ↦ -(Real.log (φ γ) + Real.log M - Real.log γ) / Real.log γ) =ᶠ[atTop]
      fun γ ↦ 1 - (Real.log (φ γ) + Real.log M) / Real.log γ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
    have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos hγ1).ne'
    field_simp [hlog_ne]
    ring
  rw [tendsto_congr' hlim_fun]
  have hnum : Tendsto (fun γ ↦ Real.log (φ γ) + Real.log M) atTop (𝓝 (Real.log 1 + Real.log M)) :=
    (hφ.log one_ne_zero).add tendsto_const_nhds
  simpa using (tendsto_const_nhds.sub (hnum.div_atTop Real.tendsto_log_atTop))

/-! ### Scenario 1 High-SNR Asymptotics -/

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, the
Scenario 1 first-order SOP approximation error for Case I satisfies
`sopI - asympSlope1 * γD⁻¹ =O[atTop] (γD ^ 2)⁻¹`. -/
theorem sopI_scenario1_isBigO_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopI P h γD (α * γD) γE R - asympSlope1 α γE R * γD⁻¹) =O[atTop]
      (fun γD : ℝ ↦ (γD ^ 2)⁻¹) := by
  have h2R := two_rpow_sub_one_pos' hR
  have hc : 0 < (2 ^ R - 1) * (1 + 1 / α) := by positivity
  have hd₁ : 0 ≤ 2 ^ R * γE := by positivity
  have hbig := one_sub_exp_neg_div_prod_isBigO ((2 ^ R - 1) * (1 + 1 / α)) (2 ^ R * γE) 0
    hc hd₁ le_rfl
  have hcongr : (fun γD : ℝ ↦
        (1 - Real.exp (-((2 ^ R - 1) * (1 + 1 / α)) * γD⁻¹) /
          ((1 + 2 ^ R * γE * γD⁻¹) * (1 + 0 * γD⁻¹))) -
          ((2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE + 0) * γD⁻¹) =ᶠ[atTop]
      fun γD : ℝ ↦ sopI P h γD (α * γD) γE R - asympSlope1 α γE R * γD⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γD hγD
    rw [sopI_eq hh hγD (mul_pos hα hγD) hE hR, sop1Expr_def, asympSlope1_def]
    simp only [zero_mul, add_zero, mul_one]
    congr 2
    · congr 2
      · field_simp [hα.ne', hγD.ne']
        ring
      · ring
  exact hbig.congr' hcongr EventuallyEq.rfl

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case I
SOP under Scenario 1 satisfies `sopI ~[atTop] (asympSlope1 * γD⁻¹)`. -/
theorem sopI_scenario1_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopI P h γD (α * γD) γE R) ~[atTop] (fun γD : ℝ ↦ asympSlope1 α γE R * γD⁻¹) :=
  isEquivalent_slope_of_isBigO_invSq (asympSlope1_pos hα hE hR).ne'
    (sopI_scenario1_isBigO_error hh hα hE hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case I
SOP under Scenario 1 converges to `0` as `γD → ∞`. -/
theorem sopI_scenario1_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ sopI P h γD (α * γD) γE R) atTop (𝓝 0) :=
  (sopI_scenario1_isEquivalent hh hα hE hR).tendsto_nhds_iff.2 <| by
    simpa using (tendsto_const_nhds (x := asympSlope1 α γE R)).mul tendsto_inv_atTop_zero

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case I
secrecy diversity order under Scenario 1 equals `1`. -/
theorem sopI_scenario1_sdo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ -(Real.log (sopI P h γD (α * γD) γE R) / Real.log γD)) atTop (𝓝 1) :=
  tendsto_sdo_one_of_isEquivalent (asympSlope1_pos hα hE hR)
    (sopI_scenario1_isEquivalent hh hα hE hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, the
Scenario 1 first-order SOP approximation error for Case II satisfies
`sopII - asympSlope2 * γD⁻¹ =O[atTop] (γD ^ 2)⁻¹`. -/
theorem sopII_scenario1_isBigO_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopII P h γD (α * γD) γE R - asympSlope2 α γE R * γD⁻¹) =O[atTop]
      (fun γD : ℝ ↦ (γD ^ 2)⁻¹) := by
  have h2R := two_rpow_sub_one_pos' hR
  have hc : 0 < (2 ^ R - 1) * (1 + 1 / α) := by positivity
  have hd₁ : 0 ≤ 2 ^ R * γE / α := by positivity
  have hbig := one_sub_exp_neg_div_prod_isBigO ((2 ^ R - 1) * (1 + 1 / α)) (2 ^ R * γE / α) 0
    hc hd₁ le_rfl
  have hcongr : (fun γD : ℝ ↦
        (1 - Real.exp (-((2 ^ R - 1) * (1 + 1 / α)) * γD⁻¹) /
          ((1 + (2 ^ R * γE / α) * γD⁻¹) * (1 + 0 * γD⁻¹))) -
          ((2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE / α + 0) * γD⁻¹) =ᶠ[atTop]
      fun γD : ℝ ↦ sopII P h γD (α * γD) γE R - asympSlope2 α γE R * γD⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γD hγD
    rw [sopII_eq hh hγD (mul_pos hα hγD) hE hR, sop2Expr_def, asympSlope2_def]
    simp only [zero_mul, add_zero, mul_one]
    congr 2
    · congr 2
      · field_simp [hα.ne', hγD.ne']
        ring
      · field_simp [hα.ne', hγD.ne']
  exact hbig.congr' hcongr EventuallyEq.rfl

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case II
SOP under Scenario 1 satisfies `sopII ~[atTop] (asympSlope2 * γD⁻¹)`. -/
theorem sopII_scenario1_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopII P h γD (α * γD) γE R) ~[atTop] (fun γD : ℝ ↦ asympSlope2 α γE R * γD⁻¹) :=
  isEquivalent_slope_of_isBigO_invSq (asympSlope2_pos hα hE hR).ne'
    (sopII_scenario1_isBigO_error hh hα hE hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case II
SOP under Scenario 1 converges to `0` as `γD → ∞`. -/
theorem sopII_scenario1_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ sopII P h γD (α * γD) γE R) atTop (𝓝 0) :=
  (sopII_scenario1_isEquivalent hh hα hE hR).tendsto_nhds_iff.2 <| by
    simpa using (tendsto_const_nhds (x := asympSlope2 α γE R)).mul tendsto_inv_atTop_zero

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case II
secrecy diversity order under Scenario 1 equals `1`. -/
theorem sopII_scenario1_sdo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ -(Real.log (sopII P h γD (α * γD) γE R) / Real.log γD)) atTop (𝓝 1) :=
  tendsto_sdo_one_of_isEquivalent (asympSlope2_pos hα hE hR)
    (sopII_scenario1_isEquivalent hh hα hE hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, the
Scenario 1 first-order SOP approximation error for Case III satisfies
`sopIII - asympSlope3 * γD⁻¹ =O[atTop] (γD ^ 2)⁻¹`. -/
theorem sopIII_scenario1_isBigO_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopIII P h γD (α * γD) γE R - asympSlope3 α γE R * γD⁻¹) =O[atTop]
      (fun γD : ℝ ↦ (γD ^ 2)⁻¹) := by
  have h2R := two_rpow_sub_one_pos' hR
  have hc : 0 < (2 ^ R - 1) * (1 + 1 / α) := by positivity
  have hd₁ : 0 ≤ 2 ^ R * γE := by positivity
  have hd₂ : 0 ≤ 2 ^ R * γE / α := by positivity
  have hbig := one_sub_exp_neg_div_prod_isBigO ((2 ^ R - 1) * (1 + 1 / α))
    (2 ^ R * γE) (2 ^ R * γE / α) hc hd₁ hd₂
  have hcongr : (fun γD : ℝ ↦
        (1 - Real.exp (-((2 ^ R - 1) * (1 + 1 / α)) * γD⁻¹) /
          ((1 + 2 ^ R * γE * γD⁻¹) * (1 + (2 ^ R * γE / α) * γD⁻¹))) -
          ((2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE + 2 ^ R * γE / α) * γD⁻¹) =ᶠ[atTop]
      fun γD : ℝ ↦ sopIII P h γD (α * γD) γE R - asympSlope3 α γE R * γD⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γD hγD
    rw [sopIII_eq hh hγD (mul_pos hα hγD) hE hR, sop3Expr_def, asympSlope3_def]
    have hnum :
        -((2 ^ R - 1) * (1 + 1 / α)) * γD⁻¹ = -(2 ^ R - 1) / γD - (2 ^ R - 1) / (α * γD) := by
      field_simp [hα.ne', hγD.ne']
      ring
    have hden1 : 1 + 2 ^ R * γE * γD⁻¹ = 1 + 2 ^ R / γD * γE := by ring
    have hden2 : 1 + 2 ^ R * γE / α * γD⁻¹ = 1 + 2 ^ R / (α * γD) * γE := by
      field_simp [hα.ne', hγD.ne']
    have hslope : ((2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE + 2 ^ R * γE / α) * γD⁻¹ =
        ((2 ^ R - 1) * (1 + 1 / α) + 2 ^ R * γE * (1 + 1 / α)) * γD⁻¹ := by ring
    rw [hnum, hden1, hden2, hslope]
  exact hbig.congr' hcongr EventuallyEq.rfl

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case III
SOP under Scenario 1 satisfies `sopIII ~[atTop] (asympSlope3 * γD⁻¹)`. -/
theorem sopIII_scenario1_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopIII P h γD (α * γD) γE R) ~[atTop] (fun γD : ℝ ↦ asympSlope3 α γE R * γD⁻¹) :=
  isEquivalent_slope_of_isBigO_invSq (asympSlope3_pos hα hE hR).ne'
    (sopIII_scenario1_isBigO_error hh hα hE hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case III
SOP under Scenario 1 converges to `0` as `γD → ∞`. -/
theorem sopIII_scenario1_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ sopIII P h γD (α * γD) γE R) atTop (𝓝 0) :=
  (sopIII_scenario1_isEquivalent hh hα hE hR).tendsto_nhds_iff.2 <| by
    simpa using (tendsto_const_nhds (x := asympSlope3 α γE R)).mul tendsto_inv_atTop_zero

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 ≤ γE`, `0 < R`, Case III
secrecy diversity order under Scenario 1 equals `1`. -/
theorem sopIII_scenario1_sdo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α γE R : ℝ} (hα : 0 < α) (hE : 0 ≤ γE) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ -(Real.log (sopIII P h γD (α * γD) γE R) / Real.log γD)) atTop (𝓝 1) :=
  tendsto_sdo_one_of_isEquivalent (asympSlope3_pos hα hE hR)
    (sopIII_scenario1_isEquivalent hh hα hE hR)

/-! ### Scenario 2 High-SNR Asymptotics -/

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, the
Scenario 2 first-order SOP approximation error for Case I satisfies
`(sopI - sopLimit1) - asympSlopeLim1 * γD⁻¹ =O[atTop] (γD ^ 2)⁻¹`. -/
theorem sopI_scenario2_isBigO_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    (fun γD : ℝ ↦
        (sopI P h γD (α * γD) ((α / β) * γD) R - sopLimit1 α β R) -
          asympSlopeLim1 α β R * γD⁻¹) =O[atTop] (fun γD : ℝ ↦ (γD ^ 2)⁻¹) := by
  have hbig := (exp_neg_sub_linear_isBigO ((2 ^ R - 1) * (1 + 1 / α))).const_mul_left
    (-(1 / (1 + (α / β) * 2 ^ R)))
  refine hbig.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γD hγD
  rw [sopI_eq hh hγD (mul_pos hα hγD) (mul_pos (div_pos hα hβ) hγD).le hR, sop1Expr_def,
    sopLimit1_def, asympSlopeLim1_def]
  have hden_eq : 1 + (2 ^ R / γD) * ((α / β) * γD) = 1 + (α / β) * 2 ^ R := by
    field_simp [hγD.ne']
  have hexp_eq : -(2 ^ R - 1) / (α * γD) - (2 ^ R - 1) / γD =
      -((2 ^ R - 1) * (1 + 1 / α)) * γD⁻¹ := by
    field_simp [hα.ne', hγD.ne']
    ring
  rw [hden_eq, hexp_eq]
  ring

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case I
SOP under Scenario 2 satisfies `(sopI - sopLimit1) ~[atTop] (asympSlopeLim1 * γD⁻¹)`. -/
theorem sopI_scenario2_sub_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopI P h γD (α * γD) ((α / β) * γD) R - sopLimit1 α β R) ~[atTop]
      (fun γD : ℝ ↦ asympSlopeLim1 α β R * γD⁻¹) :=
  isEquivalent_slope_of_isBigO_invSq (asympSlopeLim1_pos hα hβ hR).ne'
    (sopI_scenario2_isBigO_error hh hα hβ hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case I
SOP under Scenario 2 converges to `sopLimit1 α β R` as `γD → ∞`. -/
theorem sopI_scenario2_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ sopI P h γD (α * γD) ((α / β) * γD) R) atTop (𝓝 (sopLimit1 α β R)) := by
  have hsub : Tendsto (fun γD : ℝ ↦ sopI P h γD (α * γD) ((α / β) * γD) R - sopLimit1 α β R)
      atTop (𝓝 0) :=
    (sopI_scenario2_sub_isEquivalent hh hα hβ hR).tendsto_nhds_iff.2 <| by
      simpa using (tendsto_const_nhds (x := asympSlopeLim1 α β R)).mul tendsto_inv_atTop_zero
  simpa using hsub.add_const (sopLimit1 α β R)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case I
secrecy diversity order for `sopI - sopLimit1` under Scenario 2 equals `1`. -/
theorem sopI_scenario2_sdo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦
        -(Real.log (sopI P h γD (α * γD) ((α / β) * γD) R - sopLimit1 α β R) / Real.log γD))
      atTop (𝓝 1) :=
  tendsto_sdo_one_of_isEquivalent (asympSlopeLim1_pos hα hβ hR)
    (sopI_scenario2_sub_isEquivalent hh hα hβ hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, the
Scenario 2 first-order SOP approximation error for Case II satisfies
`(sopII - sopLimit2) - asympSlopeLim2 * γD⁻¹ =O[atTop] (γD ^ 2)⁻¹`. -/
theorem sopII_scenario2_isBigO_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    (fun γD : ℝ ↦
        (sopII P h γD (α * γD) ((α / β) * γD) R - sopLimit2 β R) -
          asympSlopeLim2 α β R * γD⁻¹) =O[atTop] (fun γD : ℝ ↦ (γD ^ 2)⁻¹) := by
  have hbig := (exp_neg_sub_linear_isBigO ((2 ^ R - 1) * (1 + 1 / α))).const_mul_left
    (-(1 / (1 + (1 / β) * 2 ^ R)))
  refine hbig.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γD hγD
  rw [sopII_eq hh hγD (mul_pos hα hγD) (mul_pos (div_pos hα hβ) hγD).le hR, sop2Expr_def,
    sopLimit2_def, asympSlopeLim2_def]
  have hden_eq : 1 + (2 ^ R / (α * γD)) * ((α / β) * γD) = 1 + (1 / β) * 2 ^ R := by
    field_simp [hα.ne', hγD.ne']
  have hexp_eq : -(2 ^ R - 1) / γD - (2 ^ R - 1) / (α * γD) =
      -((2 ^ R - 1) * (1 + 1 / α)) * γD⁻¹ := by
    field_simp [hα.ne', hγD.ne']
    ring
  rw [hden_eq, hexp_eq]
  ring

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case II
SOP under Scenario 2 satisfies `(sopII - sopLimit2) ~[atTop] (asympSlopeLim2 * γD⁻¹)`. -/
theorem sopII_scenario2_sub_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopII P h γD (α * γD) ((α / β) * γD) R - sopLimit2 β R) ~[atTop]
      (fun γD : ℝ ↦ asympSlopeLim2 α β R * γD⁻¹) :=
  isEquivalent_slope_of_isBigO_invSq (asympSlopeLim2_pos hα hβ hR).ne'
    (sopII_scenario2_isBigO_error hh hα hβ hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case II
SOP under Scenario 2 converges to `sopLimit2 β R` as `γD → ∞`. -/
theorem sopII_scenario2_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ sopII P h γD (α * γD) ((α / β) * γD) R) atTop (𝓝 (sopLimit2 β R)) := by
  have hsub : Tendsto (fun γD : ℝ ↦ sopII P h γD (α * γD) ((α / β) * γD) R - sopLimit2 β R)
      atTop (𝓝 0) :=
    (sopII_scenario2_sub_isEquivalent hh hα hβ hR).tendsto_nhds_iff.2 <| by
      simpa using (tendsto_const_nhds (x := asympSlopeLim2 α β R)).mul tendsto_inv_atTop_zero
  simpa using hsub.add_const (sopLimit2 β R)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case II
secrecy diversity order for `sopII - sopLimit2` under Scenario 2 equals `1`. -/
theorem sopII_scenario2_sdo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦
        -(Real.log (sopII P h γD (α * γD) ((α / β) * γD) R - sopLimit2 β R) / Real.log γD))
      atTop (𝓝 1) :=
  tendsto_sdo_one_of_isEquivalent (asympSlopeLim2_pos hα hβ hR)
    (sopII_scenario2_sub_isEquivalent hh hα hβ hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, the
Scenario 2 first-order SOP approximation error for Case III satisfies
`(sopIII - sopLimit3) - asympSlopeLim3 * γD⁻¹ =O[atTop] (γD ^ 2)⁻¹`. -/
theorem sopIII_scenario2_isBigO_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    (fun γD : ℝ ↦
        (sopIII P h γD (α * γD) ((α / β) * γD) R - sopLimit3 α β R) -
          asympSlopeLim3 α β R * γD⁻¹) =O[atTop] (fun γD : ℝ ↦ (γD ^ 2)⁻¹) := by
  have hlim_eq : sopLimit3 α β R =
      1 - 1 / ((1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R)) := by
    rw [sopLimit3_def]
    congr 1
    field_simp [hβ.ne']
  have hbig := (exp_neg_sub_linear_isBigO ((2 ^ R - 1) * (1 + 1 / α))).const_mul_left
    (-(1 / ((1 + (α / β) * 2 ^ R) * (1 + (1 / β) * 2 ^ R))))
  refine hbig.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γD hγD
  rw [sopIII_eq hh hγD (mul_pos hα hγD) (mul_pos (div_pos hα hβ) hγD).le hR, sop3Expr_def,
    hlim_eq, asympSlopeLim3_def]
  have hden1 : 1 + (2 ^ R / γD) * ((α / β) * γD) = 1 + (α / β) * 2 ^ R := by
    field_simp [hγD.ne']
  have hden2 : 1 + (2 ^ R / (α * γD)) * ((α / β) * γD) = 1 + (1 / β) * 2 ^ R := by
    field_simp [hα.ne', hγD.ne']
  have hexp_eq : -(2 ^ R - 1) / γD - (2 ^ R - 1) / (α * γD) =
      -((2 ^ R - 1) * (1 + 1 / α)) * γD⁻¹ := by
    field_simp [hα.ne', hγD.ne']
    ring
  rw [hden1, hden2, hexp_eq]
  ring

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case III
SOP under Scenario 2 satisfies `(sopIII - sopLimit3) ~[atTop] (asympSlopeLim3 * γD⁻¹)`. -/
theorem sopIII_scenario2_sub_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    (fun γD : ℝ ↦ sopIII P h γD (α * γD) ((α / β) * γD) R - sopLimit3 α β R) ~[atTop]
      (fun γD : ℝ ↦ asympSlopeLim3 α β R * γD⁻¹) :=
  isEquivalent_slope_of_isBigO_invSq (asympSlopeLim3_pos hα hβ hR).ne'
    (sopIII_scenario2_isBigO_error hh hα hβ hR)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case III
SOP under Scenario 2 converges to `sopLimit3 α β R` as `γD → ∞`. -/
theorem sopIII_scenario2_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦ sopIII P h γD (α * γD) ((α / β) * γD) R) atTop
      (𝓝 (sopLimit3 α β R)) := by
  have hsub : Tendsto (fun γD : ℝ ↦ sopIII P h γD (α * γD) ((α / β) * γD) R - sopLimit3 α β R)
      atTop (𝓝 0) :=
    (sopIII_scenario2_sub_isEquivalent hh hα hβ hR).tendsto_nhds_iff.2 <| by
      simpa using (tendsto_const_nhds (x := asympSlopeLim3 α β R)).mul tendsto_inv_atTop_zero
  simpa using hsub.add_const (sopLimit3 α β R)

/-- Under `HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < α`, `0 < β`, `0 < R`, Case III
secrecy diversity order for `sopIII - sopLimit3` under Scenario 2 equals `1`. -/
theorem sopIII_scenario2_sdo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    Tendsto (fun γD : ℝ ↦
        -(Real.log (sopIII P h γD (α * γD) ((α / β) * γD) R - sopLimit3 α β R) / Real.log γD))
      atTop (𝓝 1) :=
  tendsto_sdo_one_of_isEquivalent (asympSlopeLim3_pos hα hβ hR)
    (sopIII_scenario2_sub_isEquivalent hh hα hβ hR)

end Papers.arxiv_2207_04601

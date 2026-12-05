module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Betsakos, Alexander Yu. Solynin,
   "Temperature on rods with Robin boundary conditions", arXiv:2211.15991,
   https://arxiv.org/abs/2211.15991. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# The One-Dimensional Robin Problem, Green's Function, and Heat Sources

Formalizes the foundational one-dimensional Robin boundary value problem, its explicit Green's
function kernel, solution operator, uniqueness and concavity properties, temperature oscillation,
and admissible heat-source classes for Dimitrios Betsakos and Alexander Yu. Solynin,
*Temperature on rods with Robin boundary conditions* (`arXiv:2211.15991`).

## Main declarations

* **Robin parameter (`robinParam`)**:
  `Papers.arxiv_2211_15991.robinParam`, `Papers.arxiv_2211_15991.robinParam_def`,
  `Papers.arxiv_2211_15991.robinParam_pos`, `Papers.arxiv_2211_15991.robinParam_lt_inv_pi`,
  `Papers.arxiv_2211_15991.pi_mul_robinParam_lt_one`,
  `Papers.arxiv_2211_15991.one_sub_pi_mul_robinParam`, `Papers.arxiv_2211_15991.inv_robinParam`,
  `Papers.arxiv_2211_15991.robinParam_strictMono`,
  `Papers.arxiv_2211_15991.continuousOn_robinParam`.
* **Green's function kernel (`robinGreen`)**:
  `Papers.arxiv_2211_15991.robinGreen`, `Papers.arxiv_2211_15991.robinGreen_def`,
  `Papers.arxiv_2211_15991.robinGreen_symm`, `Papers.arxiv_2211_15991.robinGreen_neg_neg`,
  `Papers.arxiv_2211_15991.two_mul_robinParam_mul_robinGreen_eq_of_le`,
  `Papers.arxiv_2211_15991.two_mul_robinParam_mul_robinGreen_eq_of_ge`,
  `Papers.arxiv_2211_15991.robinGreen_pos`,
  `Papers.arxiv_2211_15991.robinGreen_pos_lower_bound`,
  `Papers.arxiv_2211_15991.continuous_robinGreen`,
  `Papers.arxiv_2211_15991.strictMonoOn_robinGreen_left`,
  `Papers.arxiv_2211_15991.strictAntiOn_robinGreen_right`,
  `Papers.arxiv_2211_15991.strictMonoOn_robinGreen_sub_left`,
  `Papers.arxiv_2211_15991.strictAntiOn_robinGreen_sub_right`.
* **Solution operator (`robinSol`)**:
  `Papers.arxiv_2211_15991.robinSol`, `Papers.arxiv_2211_15991.robinSol_def`,
  `Papers.arxiv_2211_15991.robinSol_eq_setIntegral_Ioc`,
  `Papers.arxiv_2211_15991.robinSol_eq_setIntegral_Icc`,
  `Papers.arxiv_2211_15991.intervalIntegrable_robinGreen_mul`,
  `Papers.arxiv_2211_15991.robinSol_add`, `Papers.arxiv_2211_15991.robinSol_sub`,
  `Papers.arxiv_2211_15991.robinSol_smul`,
  `Papers.arxiv_2211_15991.robinSol_const_mul_add_const_mul`,
  `Papers.arxiv_2211_15991.robinSol_congr_ae`, `Papers.arxiv_2211_15991.robinSol_comp_neg`,
  `Papers.arxiv_2211_15991.robinSol_eq_antideriv`,
  `Papers.arxiv_2211_15991.continuousOn_robinSol`,
  `Papers.arxiv_2211_15991.hasDerivAt_robinSol`,
  `Papers.arxiv_2211_15991.hasDerivWithinAt_robinSol`,
  `Papers.arxiv_2211_15991.robinSol_indicator_Icc`,
  `Papers.arxiv_2211_15991.robinSol_indicator_heatInterval`,
  `Papers.arxiv_2211_15991.robinSol_one`.
* **Boundary value problem & well-posedness (`IsRobinSol`)**:
  `Papers.arxiv_2211_15991.IsRobinSol`, `Papers.arxiv_2211_15991.isRobinSol_def`,
  `Papers.arxiv_2211_15991.isRobinSol_iff`, `Papers.arxiv_2211_15991.IsRobinSol.contDiffOn`,
  `Papers.arxiv_2211_15991.IsRobinSol.absCont`, `Papers.arxiv_2211_15991.IsRobinSol.ae_eq`,
  `Papers.arxiv_2211_15991.IsRobinSol.left_bc`, `Papers.arxiv_2211_15991.IsRobinSol.right_bc`,
  `Papers.arxiv_2211_15991.isRobinSol_robinSol`,
  `Papers.arxiv_2211_15991.eqOn_robinSol_of_isRobinSol`.
* **Concavity, extrema & positivity**:
  `Papers.arxiv_2211_15991.concaveOn_robinSol`,
  `Papers.arxiv_2211_15991.robinSol_pos_of_nonneg`,
  `Papers.arxiv_2211_15991.exists_isMaxOn_robinSol`,
  `Papers.arxiv_2211_15991.exists_isMinOn_robinSol`,
  `Papers.arxiv_2211_15991.min_endpoint_le_robinSol`.
* **Oscillation, heating intervals & heat-source class**:
  `Papers.arxiv_2211_15991.rodOsc`, `Papers.arxiv_2211_15991.heatInterval`,
  `Papers.arxiv_2211_15991.IsHeatSource`, and their APIs.

## Source correspondence

Covers `BetsakosSolynin2022-11-20.tex` Section 1
(`lines 176–297` and `356–449`) and equations `(1.1)`–`(1.4)` and `(2.1)`–`(2.2)`:
- Equations `(0.1)`–`(0.2)` & conditions `1`–`3` (`lines 218–225`):
  `Papers.arxiv_2211_15991.IsRobinSol`.
- Temperature oscillation `osc(u)` (`line 201`): `Papers.arxiv_2211_15991.rodOsc`.
- Equation `(1.1)` (`lines 229–231`): `Papers.arxiv_2211_15991.robinSol`,
  `Papers.arxiv_2211_15991.isRobinSol_robinSol`,
  `Papers.arxiv_2211_15991.eqOn_robinSol_of_isRobinSol`.
- Equation `(1.2)` (`lines 234–237`): `Papers.arxiv_2211_15991.robinGreen`,
  `Papers.arxiv_2211_15991.robinGreen_pos`.
- Equation `(1.3)` (`lines 239–241`): `Papers.arxiv_2211_15991.robinParam`.
- Equation `(1.4)` (`lines 246–252`): `Papers.arxiv_2211_15991.robinSol_add`,
  `Papers.arxiv_2211_15991.robinSol_const_mul_add_const_mul`.
- Concavity, extrema, positivity (`lines 254–262`): `Papers.arxiv_2211_15991.concaveOn_robinSol`,
  `Papers.arxiv_2211_15991.min_endpoint_le_robinSol`,
  `Papers.arxiv_2211_15991.robinSol_pos_of_nonneg`.
- Admissible heat sources `\mathcal{F}(m, M, s)` and `I(a, l)` (`lines 268–281`, `360–361`):
  `Papers.arxiv_2211_15991.IsHeatSource`, `Papers.arxiv_2211_15991.heatInterval`,
  `Papers.arxiv_2211_15991.robinSol_comp_neg`.
- Equations `(2.1)`–`(2.2)` (`lines 459–475`): `Papers.arxiv_2211_15991.robinSol_indicator_Icc`,
  `Papers.arxiv_2211_15991.robinSol_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set MeasureTheory
open scoped Pointwise

/-! ### Robin parameter -/

/-- The auxiliary Robin constant `c_α = α / (1 + α * π)`. -/
noncomputable def robinParam (α : ℝ) : ℝ :=
  α / (1 + α * Real.pi)

/-- Definitional unfolding of `robinParam`. -/
theorem robinParam_def (α : ℝ) : robinParam α = α / (1 + α * Real.pi) := rfl

/-- Positivity of `robinParam α` for `0 < α`. -/
theorem robinParam_pos {α : ℝ} (hα : 0 < α) : 0 < robinParam α := by
  rw [robinParam_def]
  exact div_pos hα (by positivity)

/-- Nonzero property of `robinParam α` for `0 < α`. -/
theorem robinParam_ne_zero {α : ℝ} (hα : 0 < α) : robinParam α ≠ 0 :=
  (robinParam_pos hα).ne'

/-- The upper bound `π * robinParam α < 1` for `0 < α`. -/
theorem pi_mul_robinParam_lt_one {α : ℝ} (hα : 0 < α) : Real.pi * robinParam α < 1 := by
  rw [robinParam_def, mul_div_assoc', div_lt_one (by positivity)]
  linarith

/-- The upper bound `robinParam α < π⁻¹` for `0 < α`. -/
theorem robinParam_lt_inv_pi {α : ℝ} (hα : 0 < α) : robinParam α < Real.pi⁻¹ := by
  rw [← one_div, lt_div_iff₀ Real.pi_pos, mul_comm]
  exact pi_mul_robinParam_lt_one hα

/-- Exact value of `1 - π * robinParam α` for `0 < α`. -/
theorem one_sub_pi_mul_robinParam {α : ℝ} (hα : 0 < α) :
    1 - Real.pi * robinParam α = (1 + α * Real.pi)⁻¹ := by
  have hden : 1 + α * Real.pi ≠ 0 := by positivity
  rw [robinParam_def]
  field_simp [hden]
  ring

/-- Positivity of `1 - π * robinParam α` for `0 < α`. -/
theorem one_sub_pi_mul_robinParam_pos {α : ℝ} (hα : 0 < α) :
    0 < 1 - Real.pi * robinParam α :=
  sub_pos.mpr (pi_mul_robinParam_lt_one hα)

/-- Exact formula `(robinParam α)⁻¹ = π + α⁻¹` for `0 < α`. -/
theorem inv_robinParam {α : ℝ} (hα : 0 < α) : (robinParam α)⁻¹ = Real.pi + α⁻¹ := by
  have hden : 1 + α * Real.pi ≠ 0 := by positivity
  rw [robinParam_def, inv_div]
  field_simp [hα.ne', hden]
  ring

/-- Strict monotonicity of `robinParam` on `(0, ∞)`. -/
theorem robinParam_strictMono : StrictMonoOn robinParam (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < 1 + a * Real.pi := by positivity [ha.le]
  have hb0 : 0 < 1 + b * Real.pi := by positivity [hb.le]
  rw [robinParam_def, robinParam_def, div_lt_div_iff₀ ha0 hb0]
  nlinarith

/-- Continuity of `robinParam` on `(0, ∞)`. -/
theorem continuousOn_robinParam : ContinuousOn robinParam (Set.Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  refine (continuousAt_id.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    ?_).continuousWithinAt
  exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx0.le Real.pi_pos.le))

/-! ### Green's function kernel -/

/-- Green's function `G(x, y)` for the one-dimensional Robin problem on `[-π, π]`. -/
noncomputable def robinGreen (α x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * robinParam α * x * y - (1 / 2 : ℝ) * |x - y| + 1 / (2 * robinParam α)

/-- Definitional unfolding of `robinGreen`. -/
theorem robinGreen_def (α x y : ℝ) :
    robinGreen α x y =
      -(1 / 2 : ℝ) * robinParam α * x * y - (1 / 2 : ℝ) * |x - y| + 1 / (2 * robinParam α) := rfl

/-- Symmetry of the Robin Green's function in its spatial arguments. -/
theorem robinGreen_symm (α x y : ℝ) : robinGreen α x y = robinGreen α y x := by
  simp only [robinGreen_def, abs_sub_comm]
  ring

/-- Parity invariance `G(-x, -y) = G(x, y)`. -/
theorem robinGreen_neg_neg (α x y : ℝ) : robinGreen α (-x) (-y) = robinGreen α x y := by
  simp only [robinGreen_def, show -x - -y = -(x - y) by ring, abs_neg]
  ring

/-- Exact factorization of `2 * c_α * G(x, y)` when `x ≤ y` and `0 < α`. -/
theorem two_mul_robinParam_mul_robinGreen_eq_of_le {α x y : ℝ} (hα : 0 < α) (hxy : x ≤ y) :
    2 * robinParam α * robinGreen α x y = (1 - robinParam α * y) * (1 + robinParam α * x) := by
  have hc : robinParam α ≠ 0 := robinParam_ne_zero hα
  rw [robinGreen_def, show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]]
  field_simp [hc]
  ring

/-- Exact factorization of `2 * c_α * G(x, y)` when `y ≤ x` and `0 < α`. -/
theorem two_mul_robinParam_mul_robinGreen_eq_of_ge {α x y : ℝ} (hα : 0 < α) (hyx : y ≤ x) :
    2 * robinParam α * robinGreen α x y = (1 - robinParam α * x) * (1 + robinParam α * y) := by
  rw [robinGreen_symm]
  exact two_mul_robinParam_mul_robinGreen_eq_of_le hα hyx

private lemma one_sub_robinParam_mul_pos {α z : ℝ} (hα : 0 < α) (hz : z ≤ Real.pi) :
    0 < 1 - robinParam α * z := by
  have hc : 0 < robinParam α := robinParam_pos hα
  linarith [one_sub_pi_mul_robinParam_pos hα, mul_le_mul_of_nonneg_left hz hc.le]

private lemma one_add_robinParam_mul_pos {α z : ℝ} (hα : 0 < α) (hz : -Real.pi ≤ z) :
    0 < 1 + robinParam α * z := by
  have hc : 0 < robinParam α := robinParam_pos hα
  linarith [one_sub_pi_mul_robinParam_pos hα, mul_le_mul_of_nonneg_left hz hc.le]

/-- Explicit positive lower bound on `robinGreen α x y` for `x, y ∈ [-π, π]` and `0 < α`. -/
theorem inv_two_mul_alpha_le_robinGreen {α x y : ℝ} (hα : 0 < α)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    (1 - Real.pi * robinParam α) ^ 2 / (2 * robinParam α) ≤ robinGreen α x y := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpi : 0 ≤ 1 - Real.pi * robinParam α := (one_sub_pi_mul_robinParam_pos hα).le
  rw [div_le_iff₀ (by positivity)]
  rcases le_total x y with hxy | hyx
  · rw [mul_comm (robinGreen α x y), two_mul_robinParam_mul_robinGreen_eq_of_le hα hxy]
    have h1 : 1 - Real.pi * robinParam α ≤ 1 - robinParam α * y := by
      linarith [mul_le_mul_of_nonneg_left hy.2 hc.le]
    have h2 : 1 - Real.pi * robinParam α ≤ 1 + robinParam α * x := by
      linarith [mul_le_mul_of_nonneg_left hx.1 hc.le]
    nlinarith
  · rw [mul_comm (robinGreen α x y), two_mul_robinParam_mul_robinGreen_eq_of_ge hα hyx]
    have h1 : 1 - Real.pi * robinParam α ≤ 1 - robinParam α * x := by
      linarith [mul_le_mul_of_nonneg_left hx.2 hc.le]
    have h2 : 1 - Real.pi * robinParam α ≤ 1 + robinParam α * y := by
      linarith [mul_le_mul_of_nonneg_left hy.1 hc.le]
    nlinarith

/-- Uniform positive lower bound on `robinGreen` over `[-π, π] × [-π, π]` for `0 < α`. -/
theorem robinGreen_pos_lower_bound {α : ℝ} (hα : 0 < α) :
    ∃ c > 0, ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
      c ≤ robinGreen α x y := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpi : 0 < 1 - Real.pi * robinParam α := one_sub_pi_mul_robinParam_pos hα
  exact ⟨(1 - Real.pi * robinParam α) ^ 2 / (2 * robinParam α), by positivity,
    fun x hx y hy ↦ inv_two_mul_alpha_le_robinGreen hα hx hy⟩

/-- Strict positivity of `robinGreen α x y` on `[-π, π] × [-π, π]` for `0 < α`. -/
theorem robinGreen_pos {α x y : ℝ} (hα : 0 < α)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    0 < robinGreen α x y := by
  obtain ⟨c, hc, hlb⟩ := robinGreen_pos_lower_bound hα
  exact lt_of_lt_of_le hc (hlb x hx y hy)

/-- Joint continuity of `robinGreen α` in `(x, y) : ℝ × ℝ`. -/
theorem continuous_robinGreen (α : ℝ) : Continuous (fun p : ℝ × ℝ ↦ robinGreen α p.1 p.2) := by
  simp only [robinGreen_def]
  fun_prop

/-- Boundedness above of `robinGreen α` on `[-π, π] × [-π, π]`. -/
theorem bddAbove_robinGreen_Icc (α : ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦ robinGreen α p.1 p.2) ''
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) :=
  (isCompact_Icc.prod isCompact_Icc).bddAbove_image (continuous_robinGreen α).continuousOn

/-- Uniform bound on `|robinGreen α x y|` over `[-π, π] × [-π, π]`. -/
theorem exists_abs_robinGreen_le (α : ℝ) :
    ∃ C > 0, ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
      |robinGreen α x y| ≤ C := by
  let S : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  have hS_ne : S.Nonempty := ⟨(0, 0), by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hS_ne
    (continuous_robinGreen α).abs.continuousOn
  refine ⟨|robinGreen α p₀.1 p₀.2| + 1, by positivity, fun x hx y hy ↦ ?_⟩
  have hmem : (x, y) ∈ S := ⟨hx, hy⟩
  exact (hp₀ hmem).trans (le_add_of_nonneg_right zero_le_one)

/-- For fixed `x₀ ∈ [-π, π]`, `y ↦ G(x₀, y)` is strictly increasing on `[-π, x₀]`. -/
theorem strictMonoOn_robinGreen_left {α x₀ : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    StrictMonoOn (fun y ↦ robinGreen α x₀ y) (Set.Icc (-Real.pi) x₀) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have hc : 0 < robinParam α := robinParam_pos hα
  have h1 : 0 < 1 - robinParam α * x₀ := one_sub_robinParam_mul_pos hα hx₀.2
  rw [← mul_lt_mul_iff_right₀ (show 0 < 2 * robinParam α by positivity),
    two_mul_robinParam_mul_robinGreen_eq_of_ge hα hy₁.2,
    two_mul_robinParam_mul_robinGreen_eq_of_ge hα hy₂.2]
  exact mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hy₁₂ hc]) h1

/-- For fixed `x₀ ∈ [-π, π]`, `y ↦ G(x₀, y)` is strictly decreasing on `[x₀, π]`. -/
theorem strictAntiOn_robinGreen_right {α x₀ : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    StrictAntiOn (fun y ↦ robinGreen α x₀ y) (Set.Icc x₀ Real.pi) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have hc : 0 < robinParam α := robinParam_pos hα
  have h1 : 0 < 1 + robinParam α * x₀ := one_add_robinParam_mul_pos hα hx₀.1
  rw [← mul_lt_mul_iff_right₀ (show 0 < 2 * robinParam α by positivity),
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hy₁.1,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hy₂.1]
  exact mul_lt_mul_of_pos_right (by linarith [mul_lt_mul_of_pos_left hy₁₂ hc]) h1

/-- For `x₀ ∈ (-π, π]`, `y ↦ G(x₀, y) - G(-π, y)` is strictly increasing on `[-π, x₀]`. -/
theorem strictMonoOn_robinGreen_sub_left {α x₀ : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    StrictMonoOn (fun y ↦ robinGreen α x₀ y - robinGreen α (-Real.pi) y)
      (Set.Icc (-Real.pi) x₀) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have hc : 0 < robinParam α := robinParam_pos hα
  have h1 : 0 < 1 - robinParam α * x₀ := one_sub_robinParam_mul_pos hα hx₀.2
  have h2 : 0 < 1 - Real.pi * robinParam α := one_sub_pi_mul_robinParam_pos hα
  rw [← mul_lt_mul_iff_right₀ (show 0 < 2 * robinParam α by positivity), mul_sub, mul_sub,
    two_mul_robinParam_mul_robinGreen_eq_of_ge hα hy₁.2,
    two_mul_robinParam_mul_robinGreen_eq_of_ge hα hy₂.2,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hy₁.1,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hy₂.1]
  nlinarith [mul_pos (mul_pos hc (add_pos h1 h2)) (sub_pos.mpr hy₁₂)]

/-- For `x₀ ∈ (-π, π]`, `y ↦ G(x₀, y) - G(-π, y)` is strictly decreasing on `[x₀, π]`. -/
theorem strictAntiOn_robinGreen_sub_right {α x₀ : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    StrictAntiOn (fun y ↦ robinGreen α x₀ y - robinGreen α (-Real.pi) y)
      (Set.Icc x₀ Real.pi) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpi_x₀ : -Real.pi ≤ y₁ := hx₀.1.le.trans hy₁.1
  have hpi_y₂ : -Real.pi ≤ y₂ := hpi_x₀.trans hy₁₂.le
  rw [← mul_lt_mul_iff_right₀ (show 0 < 2 * robinParam α by positivity), mul_sub, mul_sub,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hy₁.1,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hy₂.1,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hpi_x₀,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα hpi_y₂]
  have hpos : 0 < x₀ + Real.pi := by linarith [hx₀.1]
  nlinarith [mul_pos (mul_pos (sq_pos_of_pos hc) hpos) (sub_pos.mpr hy₁₂)]

/-! ### Solution operator -/

/-- The Robin integral operator `u_f(x) = ∫_{-π}^π G(x, y) f(y) dy`. -/
noncomputable def robinSol (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-Real.pi)..Real.pi, robinGreen α x y * f y

/-- Definitional unfolding of `robinSol`. -/
theorem robinSol_def (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSol α f x = ∫ y in (-Real.pi)..Real.pi, robinGreen α x y * f y := rfl

/-- Set-integral representation of `robinSol` over `(-π, π]`. -/
theorem robinSol_eq_setIntegral_Ioc (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSol α f x = ∫ y in Set.Ioc (-Real.pi) Real.pi, robinGreen α x y * f y :=
  intervalIntegral.integral_of_le (by linarith [Real.pi_pos])

/-- Set-integral representation of `robinSol` over `[-π, π]`. -/
theorem robinSol_eq_setIntegral_Icc (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSol α f x = ∫ y in Set.Icc (-Real.pi) Real.pi, robinGreen α x y * f y := by
  rw [robinSol_eq_setIntegral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Integrability of `y ↦ G(x, y) * f(y)` on `[-π, π]`. -/
theorem intervalIntegrable_robinGreen_mul (α : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) (x : ℝ) :
    IntervalIntegrable (fun y ↦ robinGreen α x y * f y) volume (-Real.pi) Real.pi :=
  hf.continuousOn_mul ((continuous_robinGreen α).comp (continuous_const.prodMk continuous_id)
    |>.continuousOn)

/-- Additivity of `robinSol` in the heat source `f`. -/
theorem robinSol_add (α : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) (x : ℝ) :
    robinSol α (f + g) x = robinSol α f x + robinSol α g x := by
  simp only [robinSol_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_robinGreen_mul α hf x)
    (intervalIntegrable_robinGreen_mul α hg x)

/-- Subtractivity of `robinSol` in the heat source `f`. -/
theorem robinSol_sub (α : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) (x : ℝ) :
    robinSol α (f - g) x = robinSol α f x - robinSol α g x := by
  simp only [robinSol_def, Pi.sub_apply, mul_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_robinGreen_mul α hf x)
    (intervalIntegrable_robinGreen_mul α hg x)

/-- Scalar homogeneity of `robinSol` in the heat source `f`. -/
theorem robinSol_smul (α c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSol α (c • f) x = c * robinSol α f x := by
  simp only [robinSol_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun y ↦ robinGreen α x y * (c * f y)) = fun y ↦ c * (robinGreen α x y * f y) from
    funext fun y ↦ by ring]
  exact intervalIntegral.integral_const_mul c _

/-- Linearity of `robinSol` for linear combinations `m₁ * f₁ + m₂ * f₂`. -/
theorem robinSol_const_mul_add_const_mul (α m₁ m₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntervalIntegrable f₁ volume (-Real.pi) Real.pi)
    (hf₂ : IntervalIntegrable f₂ volume (-Real.pi) Real.pi) (x : ℝ) :
    robinSol α (fun y ↦ m₁ * f₁ y + m₂ * f₂ y) x =
      m₁ * robinSol α f₁ x + m₂ * robinSol α f₂ x := by
  have h1 : (fun y ↦ m₁ * f₁ y + m₂ * f₂ y) = (fun y ↦ m₁ * f₁ y) + (fun y ↦ m₂ * f₂ y) := rfl
  have hsmul1 : (fun y ↦ m₁ * f₁ y) = m₁ • f₁ := rfl
  have hsmul2 : (fun y ↦ m₂ * f₂ y) = m₂ • f₂ := rfl
  rw [h1, robinSol_add α (hf₁.const_mul m₁) (hf₂.const_mul m₂) x,
    hsmul1, hsmul2, robinSol_smul, robinSol_smul]

/-- Congruence of `robinSol` under a.e. equality on `[-π, π]`. -/
theorem robinSol_congr_ae (α : ℝ) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g) (x : ℝ) :
    robinSol α f x = robinSol α g x := by
  rw [robinSol_eq_setIntegral_Icc, robinSol_eq_setIntegral_Icc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  rw [hy]

/-- Reflection symmetry `u_{f(-·)}(x) = u_f(-x)`. -/
theorem robinSol_comp_neg (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSol α (fun y ↦ f (-y)) x = robinSol α f (-x) := by
  simp only [robinSol_def]
  have h1 : (fun y ↦ robinGreen α x y * f (-y)) =
      fun y ↦ robinGreen α (-x) (-y) * f (-y) := by
    ext y; rw [robinGreen_neg_neg]
  rw [h1]
  simpa [neg_neg] using
    (intervalIntegral.integral_comp_neg (fun y ↦ robinGreen α (-x) y * f y)
      (a := -Real.pi) (b := Real.pi))

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    ContinuousOn (fun t ↦ ∫ y in (-Real.pi)..t, f y) (Set.Icc (-Real.pi) Real.pi) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simpa [uIcc_of_le hpi] using
    intervalIntegral.continuousOn_primitive_interval' hf (by simp [hpi])

private lemma intervalIntegrable_primitive_Icc {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    IntervalIntegrable (fun t ↦ ∫ y in (-Real.pi)..t, f y) volume (-Real.pi) Real.pi :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
    (continuousOn_primitive_Icc hf).integrableOn_Icc

private lemma intervalIntegral_mul_id_eq_sub {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    x * (∫ y in (-Real.pi)..x, f y) - (∫ y in (-Real.pi)..x, y * f y) =
      ∫ t in (-Real.pi)..x, ∫ y in (-Real.pi)..t, f y := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (-Real.pi)..t, f y
  let M : ℝ → ℝ := fun t ↦ ∫ y in (-Real.pi)..t, y * f y
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi_mem : -Real.pi ∈ uIcc (-Real.pi) Real.pi := by simp [hpi]
  have hM : IntervalIntegrable (fun y ↦ y * f y) volume (-Real.pi) Real.pi :=
    hf.continuousOn_mul continuousOn_id
  have hF_ac := hf.absolutelyContinuousOnInterval_intervalIntegral hpi_mem
  have hM_ac := hM.absolutelyContinuousOnInterval_intervalIntegral hpi_mem
  have hF_int := intervalIntegrable_primitive_Icc hf
  have hIF_ac := hF_int.absolutelyContinuousOnInterval_intervalIntegral hpi_mem
  have hid_lip : LipschitzOnWith 1 id (uIcc (-Real.pi) Real.pi) :=
    LipschitzWith.id.lipschitzOnWith
  have hid_ac : AbsolutelyContinuousOnInterval id (-Real.pi) Real.pi :=
    LipschitzOnWith.absolutelyContinuousOnInterval hid_lip
  let g : ℝ → ℝ := fun t ↦ t * F t - M t - ∫ s in (-Real.pi)..t, F s
  have hg_ac : AbsolutelyContinuousOnInterval g (-Real.pi) Real.pi :=
    ((hid_ac.fun_mul hF_ac).sub hM_ac).sub hIF_ac
  have hg_zero : ∀ᵐ t, t ∈ uIcc (-Real.pi) Real.pi → HasDerivAt g 0 t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf,
      IntervalIntegrable.ae_hasDerivAt_integral hM,
      IntervalIntegrable.ae_hasDerivAt_integral hF_int] with t hFt hMt hIFt ht
    have hd := (((hasDerivAt_id t).fun_mul (hFt ht (-Real.pi) hpi_mem)).fun_sub
      (hMt ht (-Real.pi) hpi_mem)).fun_sub (hIFt ht (-Real.pi) hpi_mem)
    simpa [g, show 1 * F t + t * f t - t * f t - F t = 0 by ring] using hd
  obtain ⟨C, hC⟩ := hg_ac.const_of_ae_hasDerivAt_zero hg_zero
  have h0 : g (-Real.pi) = 0 := by simp [g, F, M]
  have hgx := hC x (by simpa [uIcc_of_le hpi] using hx)
  have hgpi := hC (-Real.pi) hpi_mem
  dsimp only [g, F, M] at h0 hgx hgpi
  linarith

/-- Exact antiderivative formula for `robinSol α f x` on `[-π, π]`. -/
theorem robinSol_eq_antideriv {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    robinSol α f x =
      (1 / 2 : ℝ) * ((robinParam α)⁻¹ * (∫ y in (-Real.pi)..Real.pi, f y) -
        ∫ y in (-Real.pi)..Real.pi, y * f y) +
      (1 / 2 : ℝ) * ((∫ y in (-Real.pi)..Real.pi, f y) -
        robinParam α * ∫ y in (-Real.pi)..Real.pi, y * f y) * x -
      ∫ t in (-Real.pi)..x, ∫ y in (-Real.pi)..t, f y := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (-Real.pi)..t, f y
  let M : ℝ → ℝ := fun t ↦ ∫ y in (-Real.pi)..t, y * f y
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hxu : x ∈ uIcc (-Real.pi) Real.pi := by rwa [uIcc_of_le hpi]
  have hM : IntervalIntegrable (fun y ↦ y * f y) volume (-Real.pi) Real.pi :=
    hf.continuousOn_mul continuousOn_id
  have hc : robinParam α ≠ 0 := robinParam_ne_zero hα
  have habs_i : IntervalIntegrable (fun y ↦ |x - y| * f y) volume (-Real.pi) Real.pi :=
    hf.continuousOn_mul (continuous_const.sub continuous_id).abs.continuousOn
  have hsplit_fun : (fun y ↦ robinGreen α x y * f y) =
      fun y ↦ (-(1 / 2 : ℝ) * robinParam α * x * (y * f y) +
        (-(1 / 2 : ℝ) * (|x - y| * f y))) + (1 / (2 * robinParam α)) * f y := by
    ext y; simp only [robinGreen_def]; ring
  rw [robinSol_def, hsplit_fun,
    intervalIntegral.integral_add ((hM.const_mul _).add (habs_i.const_mul _)) (hf.const_mul _),
    intervalIntegral.integral_add (hM.const_mul _) (habs_i.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hL : ∫ y in (-Real.pi)..x, |x - y| * f y = ∫ t in (-Real.pi)..x, F t := by
    have hcongr : ∫ y in (-Real.pi)..x, |x - y| * f y =
        ∫ y in (-Real.pi)..x, (x * f y - y * f y) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le hx.1] at hy
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      ring
    rw [hcongr, intervalIntegral.integral_sub
      ((hf.mono_set (uIcc_subset_uIcc_left hxu)).const_mul x)
      (hM.mono_set (uIcc_subset_uIcc_left hxu)), intervalIntegral.integral_const_mul]
    exact intervalIntegral_mul_id_eq_sub hf hx
  have hR : ∫ y in x..Real.pi, |x - y| * f y =
      M Real.pi - x * F Real.pi + ∫ t in (-Real.pi)..x, F t := by
    have hcongr : ∫ y in x..Real.pi, |x - y| * f y =
        ∫ y in x..Real.pi, (y * f y - x * f y) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le hx.2] at hy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
      ring
    have hMsub : ∫ y in x..Real.pi, y * f y = M Real.pi - M x :=
      (intervalIntegral.integral_interval_sub_left hM
        (hM.mono_set (uIcc_subset_uIcc_left hxu))).symm
    have hFsub : ∫ y in x..Real.pi, f y = F Real.pi - F x :=
      (intervalIntegral.integral_interval_sub_left hf
        (hf.mono_set (uIcc_subset_uIcc_left hxu))).symm
    rw [hcongr, intervalIntegral.integral_sub (hM.mono_set (uIcc_subset_uIcc_right hxu))
      ((hf.mono_set (uIcc_subset_uIcc_right hxu)).const_mul x),
      intervalIntegral.integral_const_mul, hMsub, hFsub]
    have hint := intervalIntegral_mul_id_eq_sub hf hx
    linarith
  have habs_int : ∫ y in (-Real.pi)..Real.pi, |x - y| * f y =
      M Real.pi - x * F Real.pi + 2 * ∫ t in (-Real.pi)..x, F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (habs_i.mono_set (uIcc_subset_uIcc_left hxu)) (habs_i.mono_set (uIcc_subset_uIcc_right hxu)),
      hL, hR]
    ring
  rw [habs_int]
  change -(1 / 2 : ℝ) * robinParam α * x * M Real.pi + -(1 / 2 : ℝ) *
      (M Real.pi - x * F Real.pi + 2 * ∫ t in (-Real.pi)..x, F t) +
      1 / (2 * robinParam α) * F Real.pi = _
  field_simp [hc]
  ring

/-- Continuity of `robinSol α f` on `[-π, π]`. -/
theorem continuousOn_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    ContinuousOn (robinSol α f) (Set.Icc (-Real.pi) Real.pi) := by
  have hIF_cont := continuousOn_primitive_Icc (intervalIntegrable_primitive_Icc hf)
  have hcont_rhs : ContinuousOn (fun x ↦
      (1 / 2 : ℝ) * ((robinParam α)⁻¹ * (∫ y in (-Real.pi)..Real.pi, f y) -
        ∫ y in (-Real.pi)..Real.pi, y * f y) +
      (1 / 2 : ℝ) * ((∫ y in (-Real.pi)..Real.pi, f y) -
        robinParam α * ∫ y in (-Real.pi)..Real.pi, y * f y) * x -
      ∫ t in (-Real.pi)..x, ∫ y in (-Real.pi)..t, f y) (Set.Icc (-Real.pi) Real.pi) :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub hIF_cont)
  exact hcont_rhs.congr (fun x hx ↦ robinSol_eq_antideriv hα hf hx)

/-- Interior differentiability of `robinSol α f` on `(-π, π)`. -/
theorem hasDerivAt_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (robinSol α f)
      ((1 / 2 : ℝ) * ((∫ y in (-Real.pi)..Real.pi, f y) -
        robinParam α * ∫ y in (-Real.pi)..Real.pi, y * f y) -
        ∫ y in (-Real.pi)..x, f y) x := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (-Real.pi)..t, f y
  let C₀ : ℝ := (1 / 2 : ℝ) * ((∫ y in (-Real.pi)..Real.pi, f y) -
    robinParam α * ∫ y in (-Real.pi)..Real.pi, y * f y)
  let D₀ : ℝ := (1 / 2 : ℝ) * ((robinParam α)⁻¹ * (∫ y in (-Real.pi)..Real.pi, f y) -
    ∫ y in (-Real.pi)..Real.pi, y * f y)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_cont := continuousOn_primitive_Icc hf
  have hF_int := intervalIntegrable_primitive_Icc hf
  have hF_int_x := hF_int.mono_set (uIcc_subset_uIcc_left
    (by simpa [uIcc_of_le hpi] using Ioo_subset_Icc_self hx))
  have hnhds : Set.Icc (-Real.pi) Real.pi ∈ nhds x := Icc_mem_nhds hx.1 hx.2
  have hmeas : StronglyMeasurableAtFilter F (nhds x) volume :=
    (hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hIF_deriv := intervalIntegral.integral_hasDerivAt_right hF_int_x hmeas
    (hF_cont.continuousAt hnhds)
  have hrhs : HasDerivAt (fun t ↦ D₀ + C₀ * t - ∫ s in (-Real.pi)..t, F s) (C₀ - F x) x := by
    have hd := ((hasDerivAt_const x D₀).fun_add ((hasDerivAt_id x).const_mul C₀)).fun_sub hIF_deriv
    simpa [show 0 + C₀ * 1 - F x = C₀ - F x by ring] using hd
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  exact robinSol_eq_antideriv hα hf hy

/-- Differentiability within `[-π, π]` of `robinSol α f`, including both endpoints. -/
theorem hasDerivWithinAt_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    HasDerivWithinAt (robinSol α f)
      ((1 / 2 : ℝ) * ((∫ y in (-Real.pi)..Real.pi, f y) -
        robinParam α * ∫ y in (-Real.pi)..Real.pi, y * f y) -
        ∫ y in (-Real.pi)..x, f y) (Set.Icc (-Real.pi) Real.pi) x :=
  TauCeti.hasDerivWithinAt_Icc_of_continuousOn (continuousOn_robinSol hα hf)
    (continuousOn_const.sub (continuousOn_primitive_Icc hf))
    (fun _ hy ↦ hasDerivAt_robinSol hα hf hy) hx

private lemma integral_robinGreen_of_le {α x u v : ℝ} (hα : 0 < α) (huv : u ≤ v) (hxu : x ≤ u) :
    ∫ y in u..v, robinGreen α x y =
      ((1 + robinParam α * x) / (2 * robinParam α)) *
        ((v - u) - (robinParam α / 2) * (v ^ 2 - u ^ 2)) := by
  let A : ℝ := (1 + robinParam α * x) / (2 * robinParam α)
  let c : ℝ := robinParam α
  have hc : c ≠ 0 := robinParam_ne_zero hα
  have hcongr : ∫ y in u..v, robinGreen α x y = ∫ y in u..v, A * (1 - c * y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [uIoc_of_le huv] at hy
    have hfac := two_mul_robinParam_mul_robinGreen_eq_of_le hα (hxu.trans hy.1.le)
    apply mul_left_cancel₀ (show 2 * robinParam α ≠ 0 by positivity)
    rw [hfac]
    dsimp only [A, c]
    field_simp [robinParam_ne_zero hα]
  have hderiv : ∀ y ∈ uIcc u v, HasDerivAt (fun t ↦ A * (t - (c / 2) * (t * t)))
      (A * (1 - c * y)) y := by
    intro y _
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (1 * y + y * 1) y :=
      (hasDerivAt_id y).mul (hasDerivAt_id y)
    have hd := ((hasDerivAt_id y).fun_sub (hsq.const_mul (c / 2))).const_mul A
    rwa [show A * (1 - c / 2 * (1 * y + y * 1)) = A * (1 - c * y) by ring] at hd
  have hint : IntervalIntegrable (fun y ↦ A * (1 - c * y)) volume u v :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))
      |>.intervalIntegrable u v
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_robinGreen_of_ge {α x u v : ℝ} (hα : 0 < α) (huv : u ≤ v) (hvx : v ≤ x) :
    ∫ y in u..v, robinGreen α x y =
      ((1 - robinParam α * x) / (2 * robinParam α)) *
        ((v - u) + (robinParam α / 2) * (v ^ 2 - u ^ 2)) := by
  let A : ℝ := (1 - robinParam α * x) / (2 * robinParam α)
  let c : ℝ := robinParam α
  have hc : c ≠ 0 := robinParam_ne_zero hα
  have hcongr : ∫ y in u..v, robinGreen α x y = ∫ y in u..v, A * (1 + c * y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [uIoc_of_le huv] at hy
    have hfac := two_mul_robinParam_mul_robinGreen_eq_of_ge hα (hy.2.trans hvx)
    apply mul_left_cancel₀ (show 2 * robinParam α ≠ 0 by positivity)
    rw [hfac]
    dsimp only [A, c]
    field_simp [robinParam_ne_zero hα]
  have hderiv : ∀ y ∈ uIcc u v, HasDerivAt (fun t ↦ A * (t + (c / 2) * (t * t)))
      (A * (1 + c * y)) y := by
    intro y _
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (1 * y + y * 1) y :=
      (hasDerivAt_id y).mul (hasDerivAt_id y)
    have hd := ((hasDerivAt_id y).fun_add (hsq.const_mul (c / 2))).const_mul A
    rwa [show A * (1 + c / 2 * (1 * y + y * 1)) = A * (1 + c * y) by ring] at hd
  have hint : IntervalIntegrable (fun y ↦ A * (1 + c * y)) volume u v :=
    (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))
      |>.intervalIntegrable u v
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma robinSol_indicator_Icc_eq_intervalIntegral {α c d x : ℝ}
    (hc : -Real.pi ≤ c) (hcd : c ≤ d) (hd : d ≤ Real.pi) :
    robinSol α ((Set.Icc c d).indicator 1) x = ∫ y in c..d, robinGreen α x y := by
  rw [robinSol_eq_setIntegral_Icc]
  have hsub : Set.Icc c d ⊆ Set.Icc (-Real.pi) Real.pi := Set.Icc_subset_Icc hc hd
  have hfun : (fun y ↦ robinGreen α x y * (Set.Icc c d).indicator 1 y) =
      (Set.Icc c d).indicator (fun y ↦ robinGreen α x y) := by
    ext y; by_cases hy : y ∈ Set.Icc c d <;> simp [hy]
  rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]

/-- Closed-form evaluation of `robinSol` for `χ_{[c, d]}` when `x ≤ c`. -/
theorem robinSol_indicator_Icc_of_le {α c d x : ℝ} (hα : 0 < α)
    (hc : -Real.pi ≤ c) (hcd : c ≤ d) (hd : d ≤ Real.pi) (hxc : x ≤ c) :
    robinSol α ((Set.Icc c d).indicator 1) x =
      ((d - c) / 2) * ((1 - ((c + d) / 2) * robinParam α) * x +
        ((robinParam α)⁻¹ - (c + d) / 2)) := by
  have hne : robinParam α ≠ 0 := robinParam_ne_zero hα
  rw [robinSol_indicator_Icc_eq_intervalIntegral hc hcd hd, integral_robinGreen_of_le hα hcd hxc]
  field_simp [hne]; ring

/-- Closed-form evaluation of `robinSol` for `χ_{[c, d]}` when `c ≤ x ≤ d`. -/
theorem robinSol_indicator_Icc_of_mem {α c d x : ℝ} (hα : 0 < α)
    (hc : -Real.pi ≤ c) (hd : d ≤ Real.pi) (hcx : c ≤ x) (hxd : x ≤ d) :
    robinSol α ((Set.Icc c d).indicator 1) x =
      -(1 / 2 : ℝ) * x ^ 2 + ((c + d) / 2) * (1 - ((d - c) / 2) * robinParam α) * x +
        ((d - c) / 2) / robinParam α - (((c + d) / 2) ^ 2 + ((d - c) / 2) ^ 2) / 2 := by
  have hne : robinParam α ≠ 0 := robinParam_ne_zero hα
  have hcont : Continuous (fun y ↦ robinGreen α x y) :=
    (continuous_robinGreen α).comp (continuous_const.prodMk continuous_id)
  rw [robinSol_indicator_Icc_eq_intervalIntegral hc (hcx.trans hxd) hd,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable c x) (hcont.intervalIntegrable x d),
    integral_robinGreen_of_ge hα hcx le_rfl, integral_robinGreen_of_le hα hxd le_rfl]
  field_simp [hne]; ring

/-- Closed-form evaluation of `robinSol` for `χ_{[c, d]}` when `d ≤ x`. -/
theorem robinSol_indicator_Icc_of_ge {α c d x : ℝ} (hα : 0 < α)
    (hc : -Real.pi ≤ c) (hcd : c ≤ d) (hd : d ≤ Real.pi) (hdx : d ≤ x) :
    robinSol α ((Set.Icc c d).indicator 1) x =
      ((d - c) / 2) * (-(1 + ((c + d) / 2) * robinParam α) * x +
        ((robinParam α)⁻¹ + (c + d) / 2)) := by
  have hne : robinParam α ≠ 0 := robinParam_ne_zero hα
  rw [robinSol_indicator_Icc_eq_intervalIntegral hc hcd hd, integral_robinGreen_of_ge hα hcd hdx]
  field_simp [hne]; ring

/-- Closed-form piecewise quadratic evaluation of `robinSol` for `χ_{[c, d]}`. -/
theorem robinSol_indicator_Icc {α c d x : ℝ} (hα : 0 < α)
    (hc : -Real.pi ≤ c) (hcd : c ≤ d) (hd : d ≤ Real.pi) :
    robinSol α ((Set.Icc c d).indicator 1) x =
      if x ≤ c then
        ((d - c) / 2) * ((1 - ((c + d) / 2) * robinParam α) * x +
          ((robinParam α)⁻¹ - (c + d) / 2))
      else if x ≤ d then
        -(1 / 2 : ℝ) * x ^ 2 + ((c + d) / 2) * (1 - ((d - c) / 2) * robinParam α) * x +
          ((d - c) / 2) / robinParam α - (((c + d) / 2) ^ 2 + ((d - c) / 2) ^ 2) / 2
      else
        ((d - c) / 2) * (-(1 + ((c + d) / 2) * robinParam α) * x +
          ((robinParam α)⁻¹ + (c + d) / 2)) := by
  split_ifs with h1 h2
  · exact robinSol_indicator_Icc_of_le hα hc hcd hd h1
  · exact robinSol_indicator_Icc_of_mem hα hc hd (le_of_not_ge h1) h2
  · exact robinSol_indicator_Icc_of_ge hα hc hcd hd (le_of_not_ge h2)

/-- Exact evaluation `robinSol α (fun _ ↦ 1) x = -x^2 / 2 + π / α + π^2 / 2` on `[-π, π]`. -/
theorem robinSol_one {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    robinSol α (fun _ ↦ 1) x = -(1 / 2 : ℝ) * x ^ 2 + Real.pi / α + Real.pi ^ 2 / 2 := by
  have heq : robinSol α (fun _ ↦ 1) x =
      robinSol α ((Set.Icc (-Real.pi) Real.pi).indicator 1) x := by
    refine robinSol_congr_ae α ?_ x
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp [hy]
  rw [heq, robinSol_indicator_Icc_of_mem hα le_rfl le_rfl hx.1 hx.2,
    show (-Real.pi + Real.pi) / 2 = 0 by ring,
    show (Real.pi - -Real.pi) / 2 = Real.pi by ring,
    div_eq_mul_inv Real.pi (robinParam α), inv_robinParam hα]
  ring

/-! ### Boundary value problem and well-posedness -/

/-- Predicate characterizing classical `C¹` solutions with absolutely continuous derivative to
`-u'' = f` a.e. on `(-π, π)` and Robin boundary conditions `-u'(-π) + α u(-π) = u'(π) + α u(π) = 0`.
-/
def IsRobinSol (α : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Set.Icc (-Real.pi) Real.pi) ∧
  AbsolutelyContinuousOnInterval (derivWithin u (Set.Icc (-Real.pi) Real.pi))
    (-Real.pi) Real.pi ∧
  (∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), -deriv (deriv u) x = f x) ∧
  -derivWithin u (Set.Icc (-Real.pi) Real.pi) (-Real.pi) + α * u (-Real.pi) = 0 ∧
  derivWithin u (Set.Icc (-Real.pi) Real.pi) Real.pi + α * u Real.pi = 0

/-- Definitional unfolding of `IsRobinSol`. -/
theorem isRobinSol_def (α : ℝ) (f u : ℝ → ℝ) :
    IsRobinSol α f u =
      (ContDiffOn ℝ 1 u (Set.Icc (-Real.pi) Real.pi) ∧
      AbsolutelyContinuousOnInterval (derivWithin u (Set.Icc (-Real.pi) Real.pi))
        (-Real.pi) Real.pi ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), -deriv (deriv u) x = f x) ∧
      -derivWithin u (Set.Icc (-Real.pi) Real.pi) (-Real.pi) + α * u (-Real.pi) = 0 ∧
      derivWithin u (Set.Icc (-Real.pi) Real.pi) Real.pi + α * u Real.pi = 0) := rfl

@[simp]
theorem isRobinSol_iff (α : ℝ) (f u : ℝ → ℝ) :
    IsRobinSol α f u ↔
      ContDiffOn ℝ 1 u (Set.Icc (-Real.pi) Real.pi) ∧
      AbsolutelyContinuousOnInterval (derivWithin u (Set.Icc (-Real.pi) Real.pi))
        (-Real.pi) Real.pi ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), -deriv (deriv u) x = f x) ∧
      -derivWithin u (Set.Icc (-Real.pi) Real.pi) (-Real.pi) + α * u (-Real.pi) = 0 ∧
      derivWithin u (Set.Icc (-Real.pi) Real.pi) Real.pi + α * u Real.pi = 0 := Iff.rfl

/-- `C¹` regularity on `[-π, π]` for a Robin solution. -/
theorem IsRobinSol.contDiffOn {α : ℝ} {f u : ℝ → ℝ} (hu : IsRobinSol α f u) :
    ContDiffOn ℝ 1 u (Set.Icc (-Real.pi) Real.pi) := hu.1

/-- Absolute continuity on `[-π, π]` of the derivative of a Robin solution. -/
theorem IsRobinSol.absCont {α : ℝ} {f u : ℝ → ℝ} (hu : IsRobinSol α f u) :
    AbsolutelyContinuousOnInterval (derivWithin u (Set.Icc (-Real.pi) Real.pi))
      (-Real.pi) Real.pi := hu.2.1

/-- Almost-everywhere Poisson equation `-u'' = f` on `(-π, π)` for a Robin solution. -/
theorem IsRobinSol.ae_eq {α : ℝ} {f u : ℝ → ℝ} (hu : IsRobinSol α f u) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi), -deriv (deriv u) x = f x := hu.2.2.1

/-- Left Robin boundary condition `-u'(-π) + α u(-π) = 0`. -/
theorem IsRobinSol.left_bc {α : ℝ} {f u : ℝ → ℝ} (hu : IsRobinSol α f u) :
    -derivWithin u (Set.Icc (-Real.pi) Real.pi) (-Real.pi) + α * u (-Real.pi) = 0 := hu.2.2.2.1

/-- Right Robin boundary condition `u'(π) + α u(π) = 0`. -/
theorem IsRobinSol.right_bc {α : ℝ} {f u : ℝ → ℝ} (hu : IsRobinSol α f u) :
    derivWithin u (Set.Icc (-Real.pi) Real.pi) Real.pi + α * u Real.pi = 0 := hu.2.2.2.2

/-- Existence of a solution: for `0 < α` and `f ∈ L¹[-π, π]`, `robinSol α f` solves the Robin
problem. -/
theorem isRobinSol_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    IsRobinSol α f (robinSol α f) := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (-Real.pi)..t, f y
  let M : ℝ → ℝ := fun t ↦ ∫ y in (-Real.pi)..t, y * f y
  let C₀ : ℝ := (1 / 2 : ℝ) * (F Real.pi - robinParam α * M Real.pi)
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hpi_mem : -Real.pi ∈ uIcc (-Real.pi) Real.pi := by simp [hpi.le]
  have hF_cont := continuousOn_primitive_Icc hf
  have hF_ac := hf.absolutelyContinuousOnInterval_intervalIntegral hpi_mem
  have hC₀_lip : LipschitzOnWith 0 (fun _ : ℝ ↦ C₀) (uIcc (-Real.pi) Real.pi) :=
    (LipschitzWith.const C₀).lipschitzOnWith
  have hC₀_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C₀) (-Real.pi) Real.pi :=
    LipschitzOnWith.absolutelyContinuousOnInterval hC₀_lip
  have hderivWithin_eq : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      derivWithin (robinSol α f) (Set.Icc (-Real.pi) Real.pi) x = C₀ - F x :=
    fun x hx ↦ (hasDerivWithinAt_robinSol hα hf hx).derivWithin (uniqueDiffOn_Icc hpi x hx)
  have hden : 1 + α * Real.pi ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let J : ℕ → ℝ → ℝ := fun j ↦ match j with | 0 => robinSol α f | 1 => fun x ↦ C₀ - F x | _ => 0
    refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1) (J := J) (eqOn_refl _ _) ?_ ?_
    · intro j hj
      match j with
      | 0 => exact continuousOn_robinSol hα hf
      | 1 => exact continuousOn_const.sub hF_cont
      | j + 2 => omega
    · intro j hj x hx
      match j with
      | 0 => exact hasDerivAt_robinSol hα hf hx
      | j + 1 => omega
  · refine (hC₀_ac.sub hF_ac).congr fun x hx ↦ ?_
    rw [uIcc_of_le hpi.le] at hx
    exact (hderivWithin_eq x hx).symm
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf] with x hFx hx
    have hx_mem : x ∈ uIcc (-Real.pi) Real.pi := by
      simpa [uIcc_of_le hpi.le] using Ioo_subset_Icc_self hx
    have dCF := (hasDerivAt_const x C₀).sub (hFx hx_mem (-Real.pi) hpi_mem)
    have hev : deriv (robinSol α f) =ᶠ[nhds x] fun t ↦ C₀ - F t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (hasDerivAt_robinSol hα hf ht).deriv
    rw [(dCF.congr_of_eventuallyEq hev).deriv]
    ring
  · have hleft_mem : -Real.pi ∈ Set.Icc (-Real.pi) Real.pi := by simp [hpi.le]
    rw [hderivWithin_eq (-Real.pi) hleft_mem, robinSol_eq_antideriv hα hf hleft_mem]
    have hF0 : F (-Real.pi) = 0 := by simp [F]
    dsimp only [C₀]
    rw [hF0, intervalIntegral.integral_same]
    change -(1 / 2 * (F Real.pi - robinParam α * M Real.pi) - 0) +
      α * (1 / 2 * ((robinParam α)⁻¹ * F Real.pi - M Real.pi) +
      1 / 2 * (F Real.pi - robinParam α * M Real.pi) * (-Real.pi) - 0) = 0
    rw [inv_robinParam hα, robinParam_def]
    field_simp [hα.ne', hden]; ring
  · have hright_mem : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := by simp [hpi.le]
    rw [hderivWithin_eq Real.pi hright_mem, robinSol_eq_antideriv hα hf hright_mem,
      ← intervalIntegral_mul_id_eq_sub hf hright_mem]
    dsimp only [C₀]
    change 1 / 2 * (F Real.pi - robinParam α * M Real.pi) - F Real.pi +
      α * (1 / 2 * ((robinParam α)⁻¹ * F Real.pi - M Real.pi) +
      1 / 2 * (F Real.pi - robinParam α * M Real.pi) * Real.pi -
      (Real.pi * F Real.pi - M Real.pi)) = 0
    rw [inv_robinParam hα, robinParam_def]
    field_simp [hα.ne', hden]; ring

/-- Uniqueness of solutions: any solution to the Robin problem equals `robinSol α f` on `[-π, π]`.
-/
theorem eqOn_robinSol_of_isRobinSol {α : ℝ} {f u : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) (hu : IsRobinSol α f u) :
    Set.EqOn u (robinSol α f) (Set.Icc (-Real.pi) Real.pi) := by
  let u₀ := robinSol α f
  have hu₀ : IsRobinSol α f u₀ := isRobinSol_robinSol hα hf
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let w : ℝ → ℝ := fun x ↦ u x - u₀ x
  let w' : ℝ → ℝ := fun x ↦
    derivWithin u (Set.Icc (-Real.pi) Real.pi) x - derivWithin u₀ (Set.Icc (-Real.pi) Real.pi) x
  have hw'_ac : AbsolutelyContinuousOnInterval w' (-Real.pi) Real.pi := hu.absCont.sub hu₀.absCont
  have hw'_zero : ∀ᵐ x, x ∈ uIcc (-Real.pi) Real.pi → HasDerivAt w' 0 x := by
    have h1 : ∀ᵐ x, x ≠ -Real.pi := by simp [ae_iff, measure_singleton]
    have h2 : ∀ᵐ x, x ≠ Real.pi := by simp [ae_iff, measure_singleton]
    have h_ae := (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp (hu.ae_eq.and hu₀.ae_eq)
    filter_upwards [h1, h2, hu.absCont.ae_differentiableAt, hu₀.absCont.ae_differentiableAt,
      h_ae] with x hx1 hx2 hdx hdx₀ heqx hx_mem
    rw [uIcc_of_le hpi.le] at hx_mem
    have hx : x ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨lt_of_le_of_ne hx_mem.1 hx1.symm, lt_of_le_of_ne hx_mem.2 hx2⟩
    have hx_u : x ∈ uIcc (-Real.pi) Real.pi := by
      simpa [uIcc_of_le hpi.le] using Ioo_subset_Icc_self hx
    have hIoo : Set.Ioo (-Real.pi) Real.pi ∈ nhds x := isOpen_Ioo.mem_nhds hx
    have d_ev : ∀ v : ℝ → ℝ, derivWithin v (Set.Icc (-Real.pi) Real.pi) =ᶠ[nhds x] deriv v :=
      fun v ↦ Filter.eventually_of_mem hIoo
        fun t ht ↦ derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    have d1 : HasDerivAt (derivWithin u (Set.Icc (-Real.pi) Real.pi)) (deriv (deriv u) x) x := by
      rw [← (d_ev u).deriv_eq]; exact (hdx hx_u).hasDerivAt
    have d0 : HasDerivAt (derivWithin u₀ (Set.Icc (-Real.pi) Real.pi)) (deriv (deriv u₀) x) x := by
      rw [← (d_ev u₀).deriv_eq]; exact (hdx₀ hx_u).hasDerivAt
    obtain ⟨hux, hu₀x⟩ := heqx hx
    convert d1.sub d0 using 1
    linarith
  obtain ⟨C, hC⟩ := hw'_ac.const_of_ae_hasDerivAt_zero hw'_zero
  have hC_Icc : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, w' x = C := fun x hx ↦
    hC x (by simpa [uIcc_of_le hpi.le] using hx)
  have hw_deriv : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      HasDerivWithinAt w C (Set.Icc (-Real.pi) Real.pi) x := fun x hx ↦ by
    rw [← hC_Icc x hx]
    exact (hu.contDiffOn.differentiableOn one_ne_zero x hx).hasDerivWithinAt.sub
      (hu₀.contDiffOn.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hconst_sub : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      w x - C * x = w (-Real.pi) - C * (-Real.pi) := by
    intro x hx
    have hg : ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
        HasDerivWithinAt (fun t ↦ w t - C * t) 0 (Set.Icc (-Real.pi) Real.pi) y := by
      intro y hy
      have hd := (hw_deriv y hy).fun_sub ((hasDerivWithinAt_id y _).const_mul C)
      simpa [show C - C * 1 = 0 by ring] using hd
    have hL_mem : -Real.pi ∈ Set.Icc (-Real.pi) Real.pi := by simp [hpi.le]
    have hbound := (convex_Icc (-Real.pi) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hg (fun y _ ↦ by simp) hL_mem hx
    simpa [sub_eq_zero] using hbound
  have hw_left : -C + α * w (-Real.pi) = 0 := by
    rw [← hC_Icc (-Real.pi) (by simp [hpi.le])]
    have h1 := hu.left_bc; have h2 := hu₀.left_bc; dsimp only [w, w']; linarith
  have hw_right : C + α * w Real.pi = 0 := by
    rw [← hC_Icc Real.pi (by simp [hpi.le])]
    have h1 := hu.right_bc; have h2 := hu₀.right_bc; dsimp only [w, w']; linarith
  have hw_diff := hconst_sub Real.pi (by simp [hpi.le])
  have hC_zero : C = 0 := by
    have heq_mul : (2 * (1 + α * Real.pi)) * C = 0 := by nlinarith
    exact (mul_eq_zero.mp heq_mul).resolve_left (by positivity [Real.pi_pos])
  have hw_pi0 : w (-Real.pi) = 0 :=
    (mul_eq_zero.mp (by linarith : α * w (-Real.pi) = 0)).resolve_left hα.ne'
  intro x hx
  have hwx := hconst_sub x hx
  rw [hC_zero, hw_pi0] at hwx
  exact sub_eq_zero.mp (by linarith : w x = 0)

/-! ### Concavity, extrema, and positivity -/

/-- Concavity of `robinSol α f` on `[-π, π]` when `f ≥ 0` a.e. on `[-π, π]`. -/
theorem concaveOn_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ f x) :
    ConcaveOn ℝ (Set.Icc (-Real.pi) Real.pi) (robinSol α f) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc (-Real.pi) Real.pi)
    (continuousOn_robinSol hα hf) ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (hasDerivAt_robinSol hα hf hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_robinSol hα hf hx).deriv, (hasDerivAt_robinSol hα hf hy).deriv]
    have hf_sub : 0 ≤ᵐ[volume.restrict (Set.Icc x y)] f :=
      ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc hx.1.le hy.2.le) hf_nonneg
    have hint_xy : 0 ≤ ∫ t in x..y, f t :=
      intervalIntegral.integral_nonneg_of_ae_restrict hxy hf_sub
    have hfx := hf.mono_set (uIcc_subset_uIcc_left
      (by simpa [uIcc_of_le hpi] using Ioo_subset_Icc_self hx))
    have hxy_i : IntervalIntegrable f volume x y := by
      refine hf.mono_set ?_
      rw [uIcc_of_le hxy, uIcc_of_le hpi]
      exact Set.Icc_subset_Icc hx.1.le hy.2.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals hfx hxy_i
    linarith

/-- Strict positivity of `robinSol α f` on `[-π, π]` when `f ≥ 0` a.e. and `∫ f > 0`. -/
theorem robinSol_pos_of_nonneg {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ f x)
    (hf_pos : 0 < ∫ y in (-Real.pi)..Real.pi, f y) :
    ∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 < robinSol α f x := by
  obtain ⟨c, hc, hlb⟩ := robinGreen_pos_lower_bound hα
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  intro x hx
  rw [robinSol_eq_setIntegral_Icc]
  have hf_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp hf
  have hG_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp
    (intervalIntegrable_robinGreen_mul α hf x)
  have hle : c * ∫ y in Set.Icc (-Real.pi) Real.pi, f y ≤
      ∫ y in Set.Icc (-Real.pi) Real.pi, robinGreen α x y * f y := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_ae (hf_int.const_mul c) hG_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_nonneg] with y hy hfy
    exact mul_le_mul_of_nonneg_right (hlb x hx y hy) hfy
  have hpos_Icc : 0 < ∫ y in Set.Icc (-Real.pi) Real.pi, f y := by
    rwa [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
  exact lt_of_lt_of_le (mul_pos hc hpos_Icc) hle

/-- Existence of a maximizer of `robinSol α f` on `[-π, π]`. -/
theorem exists_isMaxOn_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    ∃ x ∈ Set.Icc (-Real.pi) Real.pi, IsMaxOn (robinSol α f) (Set.Icc (-Real.pi) Real.pi) x :=
  isCompact_Icc.exists_isMaxOn ⟨0, by simp [Real.pi_pos.le]⟩ (continuousOn_robinSol hα hf)

/-- Existence of a minimizer of `robinSol α f` on `[-π, π]`. -/
theorem exists_isMinOn_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    ∃ x ∈ Set.Icc (-Real.pi) Real.pi, IsMinOn (robinSol α f) (Set.Icc (-Real.pi) Real.pi) x :=
  isCompact_Icc.exists_isMinOn ⟨0, by simp [Real.pi_pos.le]⟩ (continuousOn_robinSol hα hf)

/-- A concave Robin solution attains its minimum on `[-π, π]` at one of the endpoints `±π`. -/
theorem min_endpoint_le_robinSol {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ f x)
    {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    min (robinSol α f (-Real.pi)) (robinSol α f Real.pi) ≤ robinSol α f x := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hconv := (concaveOn_robinSol hα hf hf_nonneg).convex_ge
    (min (robinSol α f (-Real.pi)) (robinSol α f Real.pi))
  have hL : -Real.pi ∈ {y ∈ Set.Icc (-Real.pi) Real.pi |
      min (robinSol α f (-Real.pi)) (robinSol α f Real.pi) ≤ robinSol α f y} :=
    ⟨⟨le_rfl, hpi⟩, min_le_left _ _⟩
  have hR : Real.pi ∈ {y ∈ Set.Icc (-Real.pi) Real.pi |
      min (robinSol α f (-Real.pi)) (robinSol α f Real.pi) ≤ robinSol α f y} :=
    ⟨⟨hpi, le_rfl⟩, min_le_right _ _⟩
  rw [← segment_eq_Icc hpi] at hx
  exact (hconv.segment_subset hL hR hx).2

/-! ### Oscillation, heating intervals, and heat-source classes -/

/-- The temperature oscillation `osc(u) = sup_{[-π, π]} u - inf_{[-π, π]} u`. -/
noncomputable def rodOsc (u : ℝ → ℝ) : ℝ :=
  sSup (u '' Set.Icc (-Real.pi) Real.pi) - sInf (u '' Set.Icc (-Real.pi) Real.pi)

/-- Definitional unfolding of `rodOsc`. -/
theorem rodOsc_def (u : ℝ → ℝ) :
    rodOsc u = sSup (u '' Set.Icc (-Real.pi) Real.pi) - sInf (u '' Set.Icc (-Real.pi) Real.pi) :=
  rfl

/-- Oscillation equals `u x₁ - u x₀` when `u` attains its maximum at `x₁` and minimum at `x₀`. -/
theorem rodOsc_eq_sub {u : ℝ → ℝ} {x₁ x₀ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (-Real.pi) Real.pi) (hmax : IsMaxOn u (Set.Icc (-Real.pi) Real.pi) x₁)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) (hmin : IsMinOn u (Set.Icc (-Real.pi) Real.pi) x₀) :
    rodOsc u = u x₁ - u x₀ := by
  have hsup : IsGreatest (u '' Set.Icc (-Real.pi) Real.pi) (u x₁) :=
    ⟨⟨x₁, hx₁, rfl⟩, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hmax hx⟩
  have hinf : IsLeast (u '' Set.Icc (-Real.pi) Real.pi) (u x₀) :=
    ⟨⟨x₀, hx₀, rfl⟩, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hmin hx⟩
  rw [rodOsc_def, hsup.csSup_eq, hinf.csInf_eq]

/-- Any two-point difference `u x - u y` on `[-π, π]` is bounded by `rodOsc u`. -/
theorem sub_le_rodOsc {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-Real.pi) Real.pi))
    {x y : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    u x - u y ≤ rodOsc u :=
  sub_le_sub (le_csSup (isCompact_Icc.bddAbove_image hu) ⟨x, hx, rfl⟩)
    (csInf_le (isCompact_Icc.bddBelow_image hu) ⟨y, hy, rfl⟩)

/-- Nonnegativity of `rodOsc u` for continuous functions on `[-π, π]`. -/
theorem rodOsc_nonneg {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-Real.pi) Real.pi)) :
    0 ≤ rodOsc u := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := by simp [Real.pi_pos.le]
  simpa using sub_le_rodOsc hu h0 h0

/-- Characterization of `rodOsc u ≤ C` by pairwise differences on `[-π, π]`. -/
theorem rodOsc_le_iff {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-Real.pi) Real.pi)) {C : ℝ} :
    rodOsc u ≤ C ↔
      ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ∀ y ∈ Set.Icc (-Real.pi) Real.pi, u x - u y ≤ C := by
  constructor
  · exact fun h x hx y hy ↦ (sub_le_rodOsc hu hx hy).trans h
  · intro h
    have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by simp [Real.pi_pos.le]⟩
    obtain ⟨x₁, hx₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hu
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hu
    rw [rodOsc_eq_sub hx₁ hmax hx₀ hmin]
    exact h x₁ hx₁ x₀ hx₀

/-- Reflection invariance of `rodOsc`. -/
theorem rodOsc_comp_neg (u : ℝ → ℝ) : rodOsc (fun x ↦ u (-x)) = rodOsc u := by
  have himg : (fun x ↦ u (-x)) '' Set.Icc (-Real.pi) Real.pi = u '' Set.Icc (-Real.pi) Real.pi := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp⟩
  simp only [rodOsc_def, himg]

/-- Translation invariance of `rodOsc` under additive constants. -/
theorem rodOsc_add_const {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-Real.pi) Real.pi)) (c : ℝ) :
    rodOsc (fun x ↦ u x + c) = rodOsc u := by
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by simp [Real.pi_pos.le]⟩
  obtain ⟨x₁, hx₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hu
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hu
  have hmax' : IsMaxOn (fun x ↦ u x + c) (Set.Icc (-Real.pi) Real.pi) x₁ := fun x hx ↦ by
    have hle : u x ≤ u x₁ := hmax hx
    change u x + c ≤ u x₁ + c; linarith
  have hmin' : IsMinOn (fun x ↦ u x + c) (Set.Icc (-Real.pi) Real.pi) x₀ := fun x hx ↦ by
    have hle : u x₀ ≤ u x := hmin hx
    change u x₀ + c ≤ u x + c; linarith
  rw [rodOsc_eq_sub hx₁ hmax' hx₀ hmin', rodOsc_eq_sub hx₁ hmax hx₀ hmin]
  ring

/-- Scaling of `rodOsc` under scalar multiplication. -/
theorem rodOsc_const_mul (c : ℝ) (u : ℝ → ℝ) :
    rodOsc (fun x ↦ c * u x) = |c| * rodOsc u := by
  have himg : (fun x ↦ c * u x) '' Set.Icc (-Real.pi) Real.pi =
      c • (u '' Set.Icc (-Real.pi) Real.pi) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨u x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [rodOsc_def, rodOsc_def, himg]
  rcases le_total 0 c with hc | hc
  · rw [Real.sSup_smul_of_nonneg hc, Real.sInf_smul_of_nonneg hc, abs_of_nonneg hc]
    simp [smul_eq_mul]; ring
  · rw [Real.sSup_smul_of_nonpos hc, Real.sInf_smul_of_nonpos hc, abs_of_nonpos hc]
    simp [smul_eq_mul]; ring

/-- Stability of `rodOsc` under uniform bounds on `[-π, π]`. -/
theorem abs_rodOsc_sub_le {u v : ℝ → ℝ} {C : ℝ}
    (hu : ContinuousOn u (Set.Icc (-Real.pi) Real.pi))
    (hv : ContinuousOn v (Set.Icc (-Real.pi) Real.pi))
    (huv : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |u x - v x| ≤ C) :
    |rodOsc u - rodOsc v| ≤ 2 * C := by
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by simp [Real.pi_pos.le]⟩
  have hhalf : ∀ a b : ℝ → ℝ, ContinuousOn a (Set.Icc (-Real.pi) Real.pi) →
      ContinuousOn b (Set.Icc (-Real.pi) Real.pi) →
      (∀ x ∈ Set.Icc (-Real.pi) Real.pi, |a x - b x| ≤ C) →
      rodOsc a - rodOsc b ≤ 2 * C := by
    intro a b ha hb hab
    obtain ⟨x₁, hx₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne ha
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne ha
    rw [rodOsc_eq_sub hx₁ hmax hx₀ hmin]
    have h1 : a x₁ - b x₁ ≤ C := by linarith [abs_sub_le_iff.mp (hab x₁ hx₁)]
    have h2 : b x₀ - a x₀ ≤ C := by linarith [abs_sub_le_iff.mp (hab x₀ hx₀)]
    linarith [sub_le_rodOsc hb hx₁ hx₀]
  refine abs_le.mpr ⟨?_, hhalf u v hu hv huv⟩
  have hvu : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |v x - u x| ≤ C := by
    intro x hx; rw [abs_sub_comm]; exact huv x hx
  linarith [hhalf v u hv hu hvu]

/-- Closed heating interval `I(a, l) = [a - l, a + l]`. -/
def heatInterval (a l : ℝ) : Set ℝ :=
  Set.Icc (a - l) (a + l)

/-- Definitional unfolding of `heatInterval`. -/
theorem heatInterval_def (a l : ℝ) : heatInterval a l = Set.Icc (a - l) (a + l) := rfl

@[simp]
theorem mem_heatInterval {a l x : ℝ} : x ∈ heatInterval a l ↔ a - l ≤ x ∧ x ≤ a + l :=
  Iff.rfl

/-- Membership of `-x` in `heatInterval a l` equals membership of `x` in `heatInterval (-a) l`. -/
theorem neg_mem_heatInterval {a l x : ℝ} : -x ∈ heatInterval a l ↔ x ∈ heatInterval (-a) l := by
  simp only [mem_heatInterval]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Containment of `heatInterval a l` in `[-π, π]` when `-π ≤ a - l` and `a + l ≤ π`. -/
theorem heatInterval_subset_Icc {a l : ℝ} (hla : -Real.pi ≤ a - l) (hua : a + l ≤ Real.pi) :
    heatInterval a l ⊆ Set.Icc (-Real.pi) Real.pi :=
  Set.Icc_subset_Icc hla hua

/-- Real Lebesgue measure of `heatInterval a l` for `0 ≤ l`. -/
theorem volume_real_heatInterval {a l : ℝ} (hl : 0 ≤ l) :
    volume.real (heatInterval a l) = 2 * l := by
  rw [heatInterval_def, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

/-- Reflection of `heatInterval a l` around `0`. -/
theorem heatInterval_neg (a l : ℝ) : Neg.neg ⁻¹' heatInterval a l = heatInterval (-a) l := by
  ext x; exact neg_mem_heatInterval

/-- Closed-form evaluation of `robinSol` for `χ_{I(a, l)}` when `x ≤ a - l`. -/
theorem robinSol_indicator_heatInterval_of_le {α a l x : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (hla : -Real.pi ≤ a - l) (hua : a + l ≤ Real.pi) (hx : x ≤ a - l) :
    robinSol α ((heatInterval a l).indicator 1) x =
      l * ((1 - a * robinParam α) * x + ((robinParam α)⁻¹ - a)) := by
  have hle : a - l ≤ a + l := by linarith
  rw [heatInterval_def, robinSol_indicator_Icc_of_le hα hla hle hua hx]
  ring_nf

/-- Closed-form evaluation of `robinSol` for `χ_{I(a, l)}` when `a - l ≤ x ≤ a + l`. -/
theorem robinSol_indicator_heatInterval_of_mem {α a l x : ℝ} (hα : 0 < α)
    (hla : -Real.pi ≤ a - l) (hua : a + l ≤ Real.pi) (hx1 : a - l ≤ x) (hx2 : x ≤ a + l) :
    robinSol α ((heatInterval a l).indicator 1) x =
      -(1 / 2 : ℝ) * x ^ 2 + a * (1 - l * robinParam α) * x + l / robinParam α -
        (a ^ 2 + l ^ 2) / 2 := by
  rw [heatInterval_def, robinSol_indicator_Icc_of_mem hα hla hua hx1 hx2]
  ring_nf

/-- Closed-form evaluation of `robinSol` for `χ_{I(a, l)}` when `a + l ≤ x`. -/
theorem robinSol_indicator_heatInterval_of_ge {α a l x : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (hla : -Real.pi ≤ a - l) (hua : a + l ≤ Real.pi) (hx : a + l ≤ x) :
    robinSol α ((heatInterval a l).indicator 1) x =
      l * (-(1 + a * robinParam α) * x + ((robinParam α)⁻¹ + a)) := by
  have hle : a - l ≤ a + l := by linarith
  rw [heatInterval_def, robinSol_indicator_Icc_of_ge hα hla hle hua hx]
  ring_nf

/-- Closed-form piecewise quadratic evaluation of `robinSol` for `χ_{I(a, l)}`. -/
theorem robinSol_indicator_heatInterval {α a l x : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (hla : -Real.pi ≤ a - l) (hua : a + l ≤ Real.pi) :
    robinSol α ((heatInterval a l).indicator 1) x =
      if x ≤ a - l then
        l * ((1 - a * robinParam α) * x + ((robinParam α)⁻¹ - a))
      else if x ≤ a + l then
        -(1 / 2 : ℝ) * x ^ 2 + a * (1 - l * robinParam α) * x + l / robinParam α -
          (a ^ 2 + l ^ 2) / 2
      else
        l * (-(1 + a * robinParam α) * x + ((robinParam α)⁻¹ + a)) := by
  split_ifs with h1 h2
  · exact robinSol_indicator_heatInterval_of_le hα hl hla hua h1
  · exact robinSol_indicator_heatInterval_of_mem hα hla hua (le_of_not_ge h1) h2
  · exact robinSol_indicator_heatInterval_of_ge hα hl hla hua (le_of_not_ge h2)

/-- Admissible heat-source class `ℱ(m, M, s)`: integrable on `[-π, π]`, bounded a.e. between `m`
and `M`, with `L¹` norm `2πs`. -/
def IsHeatSource (m M s : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume (-Real.pi) Real.pi ∧
  (∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), m ≤ f x ∧ f x ≤ M) ∧
  ∫ x in Set.Icc (-Real.pi) Real.pi, |f x| = 2 * Real.pi * s

/-- Definitional unfolding of `IsHeatSource`. -/
theorem isHeatSource_def (m M s : ℝ) (f : ℝ → ℝ) :
    IsHeatSource m M s f =
      (IntervalIntegrable f volume (-Real.pi) Real.pi ∧
      (∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), m ≤ f x ∧ f x ≤ M) ∧
      ∫ x in Set.Icc (-Real.pi) Real.pi, |f x| = 2 * Real.pi * s) := rfl

@[simp]
theorem isHeatSource_iff (m M s : ℝ) (f : ℝ → ℝ) :
    IsHeatSource m M s f ↔
      IntervalIntegrable f volume (-Real.pi) Real.pi ∧
      (∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), m ≤ f x ∧ f x ≤ M) ∧
      ∫ x in Set.Icc (-Real.pi) Real.pi, |f x| = 2 * Real.pi * s := Iff.rfl

/-- Interval integrability of an admissible heat source. -/
theorem IsHeatSource.intervalIntegrable {m M s : ℝ} {f : ℝ → ℝ} (hf : IsHeatSource m M s f) :
    IntervalIntegrable f volume (-Real.pi) Real.pi := hf.1

/-- Almost-everywhere bounds `m ≤ f ≤ M` on `[-π, π]` for an admissible heat source. -/
theorem IsHeatSource.ae_bounds {m M s : ℝ} {f : ℝ → ℝ} (hf : IsHeatSource m M s f) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), m ≤ f x ∧ f x ≤ M := hf.2.1

/-- Almost-everywhere nonnegativity of an admissible heat source when `0 ≤ m`. -/
theorem IsHeatSource.ae_nonneg {m M s : ℝ} {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) (hm : 0 ≤ m) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ f x :=
  hf.ae_bounds.mono fun _ h ↦ hm.trans h.1

/-- Exact `L¹` norm of an admissible heat source on `[-π, π]`. -/
theorem IsHeatSource.integral_abs_eq {m M s : ℝ} {f : ℝ → ℝ} (hf : IsHeatSource m M s f) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, |f x| = 2 * Real.pi * s := hf.2.2

/-- Exact integral of a nonnegative admissible heat source (`0 ≤ m`) on `[-π, π]`. -/
theorem IsHeatSource.integral_eq {m M s : ℝ} {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) (hm : 0 ≤ m) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, f x = 2 * Real.pi * s := by
  rw [← hf.integral_abs_eq]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf.ae_nonneg hm] with x hx
  exact (abs_of_nonneg hx).symm

/-- Exact interval integral on `(-π)..π` of a nonnegative admissible heat source (`0 ≤ m`). -/
theorem IsHeatSource.intervalIntegral_eq {m M s : ℝ} {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) (hm : 0 ≤ m) :
    ∫ x in (-Real.pi)..Real.pi, f x = 2 * Real.pi * s := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hf.integral_eq hm

/-- Constructing `IsHeatSource` from a.e. measurability, a.e. bounds, and `L¹` integral. -/
theorem isHeatSource_of_ae_bounds {m M s : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (hf_bounds : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), m ≤ f x ∧ f x ≤ M)
    (hf_int : ∫ x in Set.Icc (-Real.pi) Real.pi, |f x| = 2 * Real.pi * s) :
    IsHeatSource m M s f := by
  refine ⟨?_, hf_bounds, hf_int⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])]
  refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Icc]) hf_meas (max |m| |M|) ?_
  filter_upwards [hf_bounds] with x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
    by linarith [le_abs_self M, le_max_right |m| |M|]⟩

/-- Constructing `IsHeatSource` from `0 ≤ m`, a.e. measurability, a.e. bounds, and `∫ f = 2πs`. -/
theorem isHeatSource_of_ae_bounds_of_nonneg {m M s : ℝ} {f : ℝ → ℝ} (hm : 0 ≤ m)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (hf_bounds : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), m ≤ f x ∧ f x ≤ M)
    (hf_int : ∫ x in Set.Icc (-Real.pi) Real.pi, f x = 2 * Real.pi * s) :
    IsHeatSource m M s f := by
  refine isHeatSource_of_ae_bounds hf_meas hf_bounds ?_
  rw [← hf_int]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf_bounds] with x hx
  exact abs_of_nonneg (hm.trans hx.1)

/-- Invariance of `IsHeatSource m M s` under spatial reflection `x ↦ -x`. -/
theorem IsHeatSource.comp_neg {m M s : ℝ} {f : ℝ → ℝ} (hf : IsHeatSource m M s f) :
    IsHeatSource m M s (fun x ↦ f (-x)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (IntervalIntegrable.iff_comp_neg).mpr
      (by simpa [neg_neg] using hf.intervalIntegrable.symm)
  · have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
    have hae : ∀ᵐ x, x ∈ Set.Icc (-Real.pi) Real.pi → m ≤ f x ∧ f x ≤ M :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hf.ae_bounds
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx hmem
    exact hx ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi,
      intervalIntegral.integral_comp_neg (fun x ↦ |f x|) (a := -Real.pi) (b := Real.pi),
      neg_neg, intervalIntegral.integral_of_le hpi, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact hf.integral_abs_eq

/-- Complement symmetry: if `0 ≤ m` and `f ∈ ℱ(m, M, s)`, then `m + M - f ∈ ℱ(m, M, m + M - s)`.
-/
theorem IsHeatSource.complement {m M s : ℝ} {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) (hm : 0 ≤ m) :
    IsHeatSource m M (m + M - s) (fun x ↦ m + M - f x) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : IntervalIntegrable (fun x ↦ m + M - f x) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const.sub hf.intervalIntegrable
  have hbounds : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      m ≤ m + M - f x ∧ m + M - f x ≤ M :=
    hf.ae_bounds.mono fun _ _ ↦ ⟨by linarith, by linarith⟩
  refine ⟨hint, hbounds, ?_⟩
  have heq : ∫ x in Set.Icc (-Real.pi) Real.pi, |m + M - f x| =
      ∫ x in Set.Icc (-Real.pi) Real.pi, (m + M - f x) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hbounds] with x hx
    exact abs_of_nonneg (hm.trans hx.1)
  have hf_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp hf.intervalIntegrable
  have hc_int : IntegrableOn (fun _ : ℝ ↦ m + M) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := by simp [Real.volume_Icc])
  rw [heq, MeasureTheory.integral_sub hc_int hf_int, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul, hf.integral_eq hm]
  ring

/-- Membership of the extremal step profile `m + (M - m) * χ_{I(a, l)}` in `ℱ(m, M, s)`. -/
theorem isHeatSource_const_add_mul_indicator_heatInterval {m M s a l : ℝ}
    (hm : 0 ≤ m) (hmM : m ≤ M) (hl : 0 ≤ l)
    (hla : -Real.pi ≤ a - l) (hua : a + l ≤ Real.pi)
    (hs : (M - m) * l = Real.pi * (s - m)) :
    IsHeatSource m M s (fun x ↦ m + (M - m) * (heatInterval a l).indicator 1 x) := by
  have hmeas : Measurable (fun x ↦ m + (M - m) * (heatInterval a l).indicator 1 x) :=
    measurable_const.add (measurable_const.mul (measurable_const.indicator measurableSet_Icc))
  refine isHeatSource_of_ae_bounds_of_nonneg hm hmeas.aestronglyMeasurable ?_ ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ heatInterval a l
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact ⟨by linarith, by linarith⟩
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      exact ⟨le_rfl, hmM⟩
  · have hIcc_vol : volume.real (Set.Icc (-Real.pi) Real.pi) = 2 * Real.pi := by
      rw [Real.volume_real_Icc, max_eq_left (by linarith [Real.pi_pos])]; ring
    have hind_int : IntegrableOn (fun x ↦ (M - m) * (heatInterval a l).indicator 1 x)
        (Set.Icc (-Real.pi) Real.pi) volume := by
      refine Integrable.const_mul ?_ (M - m)
      change IntegrableOn ((heatInterval a l).indicator 1) (Set.Icc (-Real.pi) Real.pi) volume
      rw [heatInterval_def,
        MeasureTheory.integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet,
        ← heatInterval_def]
      exact (integrableOn_const (hs := by simp)).mono_set
        (Set.inter_subset_left.trans (heatInterval_subset_Icc hla hua))
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ m) (Set.Icc (-Real.pi) Real.pi) volume :=
      integrableOn_const (hs := by simp)
    rw [MeasureTheory.integral_add hconst_int hind_int, MeasureTheory.setIntegral_const,
      smul_eq_mul, hIcc_vol, MeasureTheory.integral_const_mul, heatInterval_def,
      MeasureTheory.setIntegral_indicator measurableSet_Icc, ← heatInterval_def,
      Set.inter_eq_right.mpr (heatInterval_subset_Icc hla hua)]
    simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      volume_real_heatInterval hl]
    linarith

/-- Congruence of `IsHeatSource` under a.e. equality on `[-π, π]`. -/
theorem isHeatSource_of_ae_eq {m M s : ℝ} {f g : ℝ → ℝ} (hf : IsHeatSource m M s f)
    (hfg : f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g) :
    IsHeatSource m M s g := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpi]
    have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp hf.intervalIntegrable
    exact hfi.congr_fun_ae hfg
  · filter_upwards [hf.ae_bounds, hfg] with x hfx heq; rwa [← heq]
  · rw [← hf.integral_abs_eq]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hfg] with x heq; rw [heq]

end Papers.arxiv_2211_15991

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

public import Papers.arxiv_2211_15991.RobinProblem

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heating a Fixed Spot by a Single Interval

Formalizes the single-interval spot temperature analysis for the one-dimensional Robin problem
on `[-π, π]` from Section 2 of Dimitrios Betsakos and Alexander Yu. Solynin,
*Temperature on rods with Robin boundary conditions* (`arXiv:2211.15991`).

## Main declarations

* **Unit-heated rod temperature (`unitRodTemp`)**:
  `Papers.arxiv_2211_15991.unitRodTemp`, `Papers.arxiv_2211_15991.unitRodTemp_def`,
  `Papers.arxiv_2211_15991.unitRodTemp_eq_robinSol_one`,
  `Papers.arxiv_2211_15991.unitRodTemp_pos`, `Papers.arxiv_2211_15991.unitRodTemp_neg_eq`,
  `Papers.arxiv_2211_15991.unitRodTemp_pi`, `Papers.arxiv_2211_15991.unitRodTemp_neg_pi`,
  `Papers.arxiv_2211_15991.unitRodTemp_sub_pi`,
  `Papers.arxiv_2211_15991.unitRodTemp_sub_neg_pi`.
* **Spot temperature as a function of interval center (`spotTempFn`)**:
  `Papers.arxiv_2211_15991.spotTempFn`, `Papers.arxiv_2211_15991.spotTempFn_def`,
  `Papers.arxiv_2211_15991.spotTempFn_of_add_le`,
  `Papers.arxiv_2211_15991.spotTempFn_of_mem_heatInterval`,
  `Papers.arxiv_2211_15991.spotTempFn_of_le_sub`,
  `Papers.arxiv_2211_15991.spotTempFn_eq_piecewise`,
  `Papers.arxiv_2211_15991.spotTempFn_case1`, `Papers.arxiv_2211_15991.spotTempFn_case2`,
  `Papers.arxiv_2211_15991.spotTempFn_case3`,
  `Papers.arxiv_2211_15991.continuousOn_spotTempFn`,
  `Papers.arxiv_2211_15991.concaveOn_spotTempFn`,
  `Papers.arxiv_2211_15991.spotTempFn_pos`.
* **Minimum spot temperature (`minSpotTemp`)**:
  `Papers.arxiv_2211_15991.minSpotTemp`, `Papers.arxiv_2211_15991.minSpotTemp_def`,
  `Papers.arxiv_2211_15991.spotTempFn_left_eq_minSpotTemp`.
* **Optimal center, maximum temperature, and critical parameter**:
  `Papers.arxiv_2211_15991.maxSpotCenter`, `Papers.arxiv_2211_15991.maxSpotCenter_def`,
  `Papers.arxiv_2211_15991.maxSpotCenter_nonneg`,
  `Papers.arxiv_2211_15991.maxSpotCenter_le_x₀`,
  `Papers.arxiv_2211_15991.maxSpotCenter_mem_Icc`,
  `Papers.arxiv_2211_15991.maxSpotCenter_eq_ite`, `Papers.arxiv_2211_15991.maxSpotTemp`,
  `Papers.arxiv_2211_15991.maxSpotTemp_def`,
  `Papers.arxiv_2211_15991.spotTempFn_maxSpotCenter_eq_maxSpotTemp`,
  `Papers.arxiv_2211_15991.maxSpotTemp_alt_of_le`,
  `Papers.arxiv_2211_15991.maxSpotAlphaCrit`,
  `Papers.arxiv_2211_15991.maxSpotAlphaCrit_def`,
  `Papers.arxiv_2211_15991.maxSpotAlphaCrit_nonneg`,
  `Papers.arxiv_2211_15991.maxSpotAlphaCrit_lt_iff`,
  `Papers.arxiv_2211_15991.le_maxSpotAlphaCrit_iff`.
* **Single-interval extremality and monotonicity properties**:
  `Papers.arxiv_2211_15991.lemma1_part1_gt`, `Papers.arxiv_2211_15991.lemma1_part1_le`,
  `Papers.arxiv_2211_15991.lemma1_at_pi`,
  `Papers.arxiv_2211_15991.lemma1_isMinOn_isMaxOn`,
  `Papers.arxiv_2211_15991.lemma1_part2_gt`, `Papers.arxiv_2211_15991.lemma1_part2_le`,
  `Papers.arxiv_2211_15991.lemma1_part3`.
* **Bathtub threshold helpers for the Green's function**:
  `Papers.arxiv_2211_15991.maxSpotCenter_sub_lt_x₀`,
  `Papers.arxiv_2211_15991.x₀_le_maxSpotCenter_add`,
  `Papers.arxiv_2211_15991.x₀_lt_maxSpotCenter_add_of_lt`,
  `Papers.arxiv_2211_15991.robinGreen_maxSpotCenter_sub_eq`,
  `Papers.arxiv_2211_15991.robinGreen_maxSpotCenter_pi_ge`.

## Source correspondence

Covers `BetsakosSolynin2022-11-20.tex` Section 2
(`lines 451–630`) and equations `(2.1)`–`(2.5)`:
- Equation `(2.2)` (`lines 471–475`): `Papers.arxiv_2211_15991.unitRodTemp`,
  `Papers.arxiv_2211_15991.unitRodTemp_eq_robinSol_one`.
- Piecewise formulas for `F(a)` (`lines 484–510`): `Papers.arxiv_2211_15991.spotTempFn`,
  `Papers.arxiv_2211_15991.spotTempFn_case1`, `Papers.arxiv_2211_15991.spotTempFn_case2`,
  `Papers.arxiv_2211_15991.spotTempFn_case3`,
  `Papers.arxiv_2211_15991.concaveOn_spotTempFn`,
  `Papers.arxiv_2211_15991.spotTempFn_pos`.
- Minimum `\mu_\alpha(x_0, l)` (`lines 518–524`): `Papers.arxiv_2211_15991.minSpotTemp`,
  `Papers.arxiv_2211_15991.spotTempFn_left_eq_minSpotTemp`.
- Optimal center `a_m` (`(2.3)`, `lines 542–549`): `Papers.arxiv_2211_15991.maxSpotCenter`,
  `Papers.arxiv_2211_15991.maxSpotCenter_eq_ite`.
- Maximum `\nu_\alpha(x_0, l)` (`(2.4)`, `lines 555–565`, repaired):
  `Papers.arxiv_2211_15991.maxSpotTemp`,
  `Papers.arxiv_2211_15991.spotTempFn_maxSpotCenter_eq_maxSpotTemp`,
  `Papers.arxiv_2211_15991.maxSpotTemp_alt_of_le`.
- Critical parameter `\alpha_m` (`(2.5)`, `lines 578–585`, repaired):
  `Papers.arxiv_2211_15991.maxSpotAlphaCrit`,
  `Papers.arxiv_2211_15991.maxSpotAlphaCrit_lt_iff`.
- Lemma 1 (`lines 600–629`): `Papers.arxiv_2211_15991.lemma1_part1_gt`,
  `Papers.arxiv_2211_15991.lemma1_part1_le`, `Papers.arxiv_2211_15991.lemma1_at_pi`,
  `Papers.arxiv_2211_15991.lemma1_isMinOn_isMaxOn`,
  `Papers.arxiv_2211_15991.lemma1_part2_gt`,
  `Papers.arxiv_2211_15991.lemma1_part2_le`, `Papers.arxiv_2211_15991.lemma1_part3`.

## Formalization Notes

1. Equation `(2.4)` (`line 562` of `BetsakosSolynin2022-11-20.tex`) prints `+\frac{1}{2}(\pi-x_0)^2`
   in the second branch; the algebraically correct sign matching `F(\pi - l)` is
   `-\frac{1}{2}(\pi-x_0)^2`.
2. Equation `(2.5)` (`line 581` of `BetsakosSolynin2022-11-20.tex`) prints `x_0 < \pi - l` as the
   condition for the nontrivial branch `\frac{x_0+l-\pi}{(\pi-l)(\pi-x_0)}`; since `\alpha_m \ge 0`
   and the quotient is positive for `x_0 < \pi` and `l < \pi` precisely when `\pi - l < x_0`, the
   corrected condition is `\pi - l < x_0`.
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set MeasureTheory Filter
open scoped Topology

/-! ### Unit-heated rod temperature -/

/-- The Robin temperature `\eta_\alpha(x) = -x^2 / 2 + \pi / \alpha + \pi^2 / 2` for constant
unit heating on `[-\pi, \pi]`. -/
noncomputable def unitRodTemp (α x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * x ^ 2 + Real.pi / α + Real.pi ^ 2 / 2

/-- Definitional unfolding of `unitRodTemp`. -/
theorem unitRodTemp_def (α x : ℝ) :
    unitRodTemp α x = -(1 / 2 : ℝ) * x ^ 2 + Real.pi / α + Real.pi ^ 2 / 2 := rfl

/-- On `[-\pi, \pi]` with `0 < \alpha`, `unitRodTemp \alpha x` equals
`robinSol \alpha (fun _ ↦ 1) x`. -/
theorem unitRodTemp_eq_robinSol_one {α x : ℝ} (hα : 0 < α)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    unitRodTemp α x = robinSol α (fun _ ↦ 1) x := by
  rw [unitRodTemp_def, robinSol_one hα hx]

/-- Strict positivity of `unitRodTemp \alpha x` for `0 < \alpha` and `x ∈ [-\pi, \pi]`. -/
theorem unitRodTemp_pos {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    0 < unitRodTemp α x := by
  rw [unitRodTemp_def]
  have hsq : x ^ 2 ≤ Real.pi ^ 2 := sq_le_sq' hx.1 hx.2
  have hdiv : 0 < Real.pi / α := div_pos Real.pi_pos hα
  linarith

@[simp]
theorem unitRodTemp_neg_eq (α x : ℝ) : unitRodTemp α (-x) = unitRodTemp α x := by
  simp only [unitRodTemp_def]; ring

@[simp]
theorem unitRodTemp_pi (α : ℝ) : unitRodTemp α Real.pi = Real.pi / α := by
  simp only [unitRodTemp_def]; ring

/-- Evaluation of `unitRodTemp` at the left endpoint `-\pi`. -/
theorem unitRodTemp_neg_pi (α : ℝ) : unitRodTemp α (-Real.pi) = Real.pi / α := by
  rw [unitRodTemp_neg_eq, unitRodTemp_pi]

/-- Difference `unitRodTemp \alpha x - unitRodTemp \alpha \pi = (\pi^2 - x^2) / 2`. -/
theorem unitRodTemp_sub_pi (α x : ℝ) :
    unitRodTemp α x - unitRodTemp α Real.pi = (Real.pi ^ 2 - x ^ 2) / 2 := by
  simp only [unitRodTemp_def]; ring

/-- Difference `unitRodTemp \alpha x - unitRodTemp \alpha (-\pi) = (\pi^2 - x^2) / 2`. -/
theorem unitRodTemp_sub_neg_pi (α x : ℝ) :
    unitRodTemp α x - unitRodTemp α (-Real.pi) = (Real.pi ^ 2 - x ^ 2) / 2 := by
  rw [unitRodTemp_neg_pi, ← unitRodTemp_pi, unitRodTemp_sub_pi]

/-! ### Spot temperature as a function of interval center -/

/-- Spot temperature `F(a) = u_{\chi_{I(a,l)}}(x_0, \alpha)` at `x_0` for a heating interval of
half-length `l` centered at `a`. -/
noncomputable def spotTempFn (α x₀ l a : ℝ) : ℝ :=
  robinSol α ((heatInterval a l).indicator 1) x₀

/-- Definitional unfolding of `spotTempFn`. -/
theorem spotTempFn_def (α x₀ l a : ℝ) :
    spotTempFn α x₀ l a = robinSol α ((heatInterval a l).indicator 1) x₀ := rfl

private lemma spotTempFn_eq_intervalIntegral {α x₀ l a : ℝ} (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    spotTempFn α x₀ l a = ∫ y in (a - l)..(a + l), robinGreen α x₀ y := by
  have hla : -Real.pi ≤ a - l := by linarith [ha.1]
  have hua : a + l ≤ Real.pi := by linarith [ha.2]
  have hle : a - l ≤ a + l := by linarith
  have hsub : Set.Icc (a - l) (a + l) ⊆ Set.Icc (-Real.pi) Real.pi :=
    Set.Icc_subset_Icc hla hua
  have hfun : (fun y ↦ robinGreen α x₀ y * (heatInterval a l).indicator 1 y) =
      (Set.Icc (a - l) (a + l)).indicator (fun y ↦ robinGreen α x₀ y) := by
    ext y
    rw [heatInterval_def]
    by_cases hy : y ∈ Set.Icc (a - l) (a + l) <;> simp [hy]
  rw [spotTempFn_def, robinSol_eq_setIntegral_Icc, hfun,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]

private lemma robinGreen_diff_eq_of_mem {α x₀ l a : ℝ} (h1 : a - l ≤ x₀) (h2 : x₀ ≤ a + l) :
    robinGreen α x₀ (a + l) - robinGreen α x₀ (a - l) =
      x₀ * (1 - l * robinParam α) - a := by
  rw [robinGreen_def, robinGreen_def]
  have habs1 : |x₀ - (a + l)| = a + l - x₀ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
  have habs2 : |x₀ - (a - l)| = x₀ - (a - l) := abs_of_nonneg (sub_nonneg.mpr h1)
  rw [habs1, habs2]
  ring

private lemma abs_sub_add_sub_abs_sub_sub_mono (x₀ l : ℝ) (hl : 0 ≤ l) :
    Monotone (fun a : ℝ ↦ |x₀ - (a + l)| - |x₀ - (a - l)|) := by
  have hval : ∀ t : ℝ, |t + l| - |t - l| =
      if t ≤ -l then -2 * l else if t ≤ l then 2 * t else 2 * l := by
    intro t
    split_ifs with h1 h2
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  intro a b hab
  dsimp only
  have hrew : ∀ u : ℝ, |x₀ - (u + l)| - |x₀ - (u - l)| = |(u - x₀) + l| - |(u - x₀) - l| := by
    intro u
    rw [show x₀ - (u + l) = -((u - x₀) + l) by ring,
      show x₀ - (u - l) = -((u - x₀) - l) by ring, abs_neg, abs_neg]
  rw [hrew a, hrew b, hval (a - x₀), hval (b - x₀)]
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 <;> linarith

private lemma one_sub_mul_robinParam_pos {α l : ℝ} (hα : 0 < α) (hl : l < Real.pi) :
    0 < 1 - l * robinParam α := by
  have hc : 0 < robinParam α := robinParam_pos hα
  linarith [one_sub_pi_mul_robinParam_pos hα, mul_lt_mul_of_pos_right hl hc]

/-- Spot temperature when `a + l ≤ x₀`. -/
theorem spotTempFn_of_add_le {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) (hax : a + l ≤ x₀) :
    spotTempFn α x₀ l a =
      l * (1 - x₀ * robinParam α) * a + l * ((robinParam α)⁻¹ - x₀) := by
  rw [spotTempFn_def,
    robinSol_indicator_heatInterval_of_ge hα hl (by linarith [ha.1]) (by linarith [ha.2]) hax]
  ring

/-- Spot temperature when `x₀ ∈ heatInterval a l`. -/
theorem spotTempFn_of_mem_heatInterval {α x₀ l a : ℝ} (hα : 0 < α)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) (hx : x₀ ∈ heatInterval a l) :
    spotTempFn α x₀ l a =
      -(1 / 2 : ℝ) * a ^ 2 + x₀ * (1 - l * robinParam α) * a - (1 / 2 : ℝ) * x₀ ^ 2 +
        l / robinParam α - l ^ 2 / 2 := by
  rw [mem_heatInterval] at hx
  rw [spotTempFn_def, robinSol_indicator_heatInterval_of_mem hα (by linarith [ha.1])
    (by linarith [ha.2]) hx.1 hx.2]
  ring

/-- Spot temperature when `x₀ ≤ a - l`. -/
theorem spotTempFn_of_le_sub {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) (hxa : x₀ ≤ a - l) :
    spotTempFn α x₀ l a =
      -l * (1 + x₀ * robinParam α) * a + l * ((robinParam α)⁻¹ + x₀) := by
  rw [spotTempFn_def,
    robinSol_indicator_heatInterval_of_le hα hl (by linarith [ha.1]) (by linarith [ha.2]) hxa]
  ring

/-- General three-branch piecewise formula for `spotTempFn` on `[-\pi + l, \pi - l]`. -/
theorem spotTempFn_eq_piecewise {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    spotTempFn α x₀ l a =
      if a ≤ x₀ - l then
        l * (1 - x₀ * robinParam α) * a + l * ((robinParam α)⁻¹ - x₀)
      else if a ≤ x₀ + l then
        -(1 / 2 : ℝ) * a ^ 2 + x₀ * (1 - l * robinParam α) * a - (1 / 2 : ℝ) * x₀ ^ 2 +
          l / robinParam α - l ^ 2 / 2
      else
        -l * (1 + x₀ * robinParam α) * a + l * ((robinParam α)⁻¹ + x₀) := by
  split_ifs with h1 h2
  · exact spotTempFn_of_add_le hα hl ha (by linarith)
  · exact spotTempFn_of_mem_heatInterval hα ha ⟨by linarith, by linarith⟩
  · exact spotTempFn_of_le_sub hα hl ha (by linarith)

/-- Case 1 piecewise formula for `spotTempFn` when `0 ≤ x₀ ≤ -π + 2 * l`. -/
theorem spotTempFn_case1 {α x₀ l a : ℝ} (hα : 0 < α)
    (hx₀1 : 0 ≤ x₀) (hx₀2 : x₀ ≤ -Real.pi + 2 * l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    spotTempFn α x₀ l a =
      -(1 / 2 : ℝ) * a ^ 2 + x₀ * (1 - l * robinParam α) * a - (1 / 2 : ℝ) * x₀ ^ 2 +
        l / robinParam α - l ^ 2 / 2 := by
  have hmem : x₀ ∈ heatInterval a l := by
    rw [mem_heatInterval]
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  exact spotTempFn_of_mem_heatInterval hα ha hmem

/-- Case 2 piecewise formula for `spotTempFn` when `-π + 2 * l < x₀ < π - 2 * l`. -/
theorem spotTempFn_case2 {α x₀ l : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (hx₀1 : -Real.pi + 2 * l < x₀) (hx₀2 : x₀ < Real.pi - 2 * l) :
    (-Real.pi + l < x₀ - l ∧ x₀ + l < Real.pi - l) ∧
    ∀ a ∈ Set.Icc (-Real.pi + l) (Real.pi - l),
      spotTempFn α x₀ l a =
        if a ≤ x₀ - l then
          l * (1 - x₀ * robinParam α) * a + l * ((robinParam α)⁻¹ - x₀)
        else if a ≤ x₀ + l then
          -(1 / 2 : ℝ) * a ^ 2 + x₀ * (1 - l * robinParam α) * a - (1 / 2 : ℝ) * x₀ ^ 2 +
            l / robinParam α - l ^ 2 / 2
        else
          -l * (1 + x₀ * robinParam α) * a + l * ((robinParam α)⁻¹ + x₀) :=
  ⟨⟨by linarith, by linarith⟩, fun _ ha ↦ spotTempFn_eq_piecewise hα hl ha⟩

/-- Case 3 piecewise formula for `spotTempFn` when `max (-π + 2 * l) (π - 2 * l) ≤ x₀ ≤ π`. -/
theorem spotTempFn_case3 {α x₀ l : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (hx₀1 : max (-Real.pi + 2 * l) (Real.pi - 2 * l) ≤ x₀) (hx₀2 : x₀ ≤ Real.pi) :
    (-Real.pi + l ≤ x₀ - l ∧ x₀ - l ≤ Real.pi - l) ∧
    ∀ a ∈ Set.Icc (-Real.pi + l) (Real.pi - l),
      spotTempFn α x₀ l a =
        if a ≤ x₀ - l then
          l * (1 - x₀ * robinParam α) * a + l * ((robinParam α)⁻¹ - x₀)
        else
          -(1 / 2 : ℝ) * a ^ 2 + x₀ * (1 - l * robinParam α) * a - (1 / 2 : ℝ) * x₀ ^ 2 +
            l / robinParam α - l ^ 2 / 2 := by
  have hpi2 : Real.pi - 2 * l ≤ x₀ := (le_max_right _ _).trans hx₀1
  have hmpi2 : -Real.pi + 2 * l ≤ x₀ := (le_max_left _ _).trans hx₀1
  refine ⟨⟨by linarith, by linarith⟩, fun a ha ↦ ?_⟩
  split_ifs with h1
  · exact spotTempFn_of_add_le hα hl ha (by linarith)
  · exact spotTempFn_of_mem_heatInterval hα ha ⟨by linarith [ha.2], by linarith⟩

private lemma hasDerivAt_intervalIntegral_robinGreen (α x₀ l a : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in (t - l)..(t + l), robinGreen α x₀ y)
      (robinGreen α x₀ (a + l) - robinGreen α x₀ (a - l)) a := by
  let g : ℝ → ℝ := fun y ↦ robinGreen α x₀ y
  have hg : Continuous g := (continuous_robinGreen α).comp (continuous_const.prodMk continuous_id)
  have heq : (fun t ↦ ∫ y in (t - l)..(t + l), g y) =
      fun t ↦ (∫ y in (0 : ℝ)..(t + l), g y) - (∫ y in (0 : ℝ)..(t - l), g y) := by
    ext t
    exact (intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable 0 (t + l)) (hg.intervalIntegrable 0 (t - l))).symm
  have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..s, g y) (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hd1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..(t + l), g y) (g (a + l)) a := by
    have hcomp := (hd (a + l)).comp a ((hasDerivAt_id a).add_const l)
    simpa only [Function.comp_def, id, mul_one] using hcomp
  have hd2 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..(t - l), g y) (g (a - l)) a := by
    have hcomp := (hd (a - l)).comp a ((hasDerivAt_id a).sub_const l)
    simpa only [Function.comp_def, id, mul_one] using hcomp
  rw [heq]
  exact hd1.sub hd2

/-- Continuity of `spotTempFn \alpha x_0 l` on `[-\pi + l, \pi - l]` for `0 \le l`. -/
theorem continuousOn_spotTempFn {α x₀ l : ℝ} (hl : 0 ≤ l) :
    ContinuousOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)) := by
  let F₀ : ℝ → ℝ := fun t ↦ ∫ y in (t - l)..(t + l), robinGreen α x₀ y
  have hcont : Continuous F₀ := continuous_iff_continuousAt.mpr
    fun a ↦ (hasDerivAt_intervalIntegral_robinGreen α x₀ l a).continuousAt
  exact hcont.continuousOn.congr (fun a ha ↦ spotTempFn_eq_intervalIntegral hl ha)

/-- Concavity of `spotTempFn \alpha x_0 l` on `[-\pi + l, \pi - l]` for `0 \le l`. -/
theorem concaveOn_spotTempFn {α x₀ l : ℝ} (hl : 0 ≤ l) :
    ConcaveOn ℝ (Set.Icc (-Real.pi + l) (Real.pi - l)) (spotTempFn α x₀ l) := by
  let F₀ : ℝ → ℝ := fun t ↦ ∫ y in (t - l)..(t + l), robinGreen α x₀ y
  have hF₀ : ∀ a, HasDerivAt F₀ (robinGreen α x₀ (a + l) - robinGreen α x₀ (a - l)) a :=
    hasDerivAt_intervalIntegral_robinGreen α x₀ l
  have hcont : ContinuousOn F₀ Set.univ :=
    (continuous_iff_continuousAt.mpr fun a ↦ (hF₀ a).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ F₀ (interior Set.univ) := fun a _ ↦
    (hF₀ a).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv F₀) (interior Set.univ) := by
    intro a _ b _ hab
    rw [(hF₀ a).deriv, (hF₀ b).deriv]
    have hmono := abs_sub_add_sub_abs_sub_sub_mono x₀ l hl hab
    dsimp only at hmono
    simp only [robinGreen_def]
    linarith
  have hconc : ConcaveOn ℝ Set.univ F₀ :=
    AntitoneOn.concaveOn_of_deriv convex_univ hcont hdiff hanti
  exact (hconc.subset (Set.subset_univ _) (convex_Icc _ _)).congr
    (fun a ha ↦ (spotTempFn_eq_intervalIntegral hl ha).symm)

/-- Strict positivity of `spotTempFn \alpha x_0 l a` for `0 < \alpha`, `0 < l`,
`x_0 ∈ [-\pi, \pi]`, and `a ∈ [-\pi + l, \pi - l]`. -/
theorem spotTempFn_pos {α x₀ l a : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi)
    (hl : 0 < l) (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    0 < spotTempFn α x₀ l a := by
  obtain ⟨c, hc, hlb⟩ := robinGreen_pos_lower_bound hα
  rw [spotTempFn_eq_intervalIntegral hl.le ha]
  have hg : Continuous (fun y ↦ robinGreen α x₀ y) :=
    (continuous_robinGreen α).comp (continuous_const.prodMk continuous_id)
  have hle : ∫ _ in (a - l)..(a + l), c ≤ ∫ y in (a - l)..(a + l), robinGreen α x₀ y :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hg.intervalIntegrable _ _) fun y hy ↦
        hlb x₀ hx₀ y ⟨by linarith [ha.1, hy.1], by linarith [ha.2, hy.2]⟩
  have hconst : ∫ _ in (a - l)..(a + l), c = 2 * l * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpos : 0 < 2 * l * c := by positivity
  linarith

/-! ### Minimum spot temperature -/

/-- Minimum spot temperature `\mu_\alpha(x_0, l)` over `a ∈ [-\pi + l, \pi - l]` for
`x_0 ∈ [0, \pi]`. -/
noncomputable def minSpotTemp (α x₀ l : ℝ) : ℝ :=
  if -Real.pi + 2 * l < x₀ then
    l * (((Real.pi - l) * robinParam α - 1) * x₀ + (robinParam α)⁻¹ + l - Real.pi)
  else
    -(1 / 2 : ℝ) * x₀ ^ 2 - (Real.pi - l) * (1 - l * robinParam α) * x₀ - l ^ 2 +
      l * ((robinParam α)⁻¹ + Real.pi) - Real.pi ^ 2 / 2

/-- Definitional unfolding of `minSpotTemp`. -/
theorem minSpotTemp_def (α x₀ l : ℝ) :
    minSpotTemp α x₀ l =
      if -Real.pi + 2 * l < x₀ then
        l * (((Real.pi - l) * robinParam α - 1) * x₀ + (robinParam α)⁻¹ + l - Real.pi)
      else
        -(1 / 2 : ℝ) * x₀ ^ 2 - (Real.pi - l) * (1 - l * robinParam α) * x₀ - l ^ 2 +
          l * ((robinParam α)⁻¹ + Real.pi) - Real.pi ^ 2 / 2 := rfl

/-- Evaluation of `spotTempFn` at the left endpoint `a = -\pi + l` equals `minSpotTemp`. -/
theorem spotTempFn_left_eq_minSpotTemp {α x₀ l : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi) :
    spotTempFn α x₀ l (-Real.pi + l) = minSpotTemp α x₀ l := by
  have ha : -Real.pi + l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := ⟨le_rfl, by linarith [hl.2]⟩
  rw [minSpotTemp_def]
  split_ifs with hlt
  · rw [spotTempFn_of_add_le hα hl.1.le ha (by linarith)]; ring
  · have hmem : x₀ ∈ heatInterval (-Real.pi + l) l := by
      rw [mem_heatInterval]
      exact ⟨by linarith [Real.pi_pos, hx₀.1], by linarith [not_lt.mp hlt]⟩
    rw [spotTempFn_of_mem_heatInterval hα ha hmem]; ring

private lemma spotTempFn_left_le_right {α x₀ l : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi) :
    spotTempFn α x₀ l (-Real.pi + l) ≤ spotTempFn α x₀ l (Real.pi - l) := by
  have haL : -Real.pi + l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := ⟨le_rfl, by linarith [hl.2]⟩
  have haR : Real.pi - l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := ⟨by linarith [hl.2], le_rfl⟩
  rw [spotTempFn_eq_intervalIntegral hl.1.le haL, spotTempFn_eq_intervalIntegral hl.1.le haR,
    show -Real.pi + l - l = -Real.pi by ring, show -Real.pi + l + l = -(Real.pi - 2 * l) by ring,
    show Real.pi - l - l = Real.pi - 2 * l by ring, show Real.pi - l + l = Real.pi by ring]
  let h : ℝ → ℝ := fun y ↦ robinGreen α x₀ y - robinGreen α x₀ (-y)
  have hneg_int : ∫ y in (-Real.pi)..(-(Real.pi - 2 * l)), robinGreen α x₀ y =
      ∫ y in (Real.pi - 2 * l)..Real.pi, robinGreen α x₀ (-y) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun y ↦ robinGreen α x₀ (-y))
      (a := -Real.pi) (b := -(Real.pi - 2 * l))
    simpa only [neg_neg] using hcomp
  have hg_cont : Continuous (fun y ↦ robinGreen α x₀ y) :=
    (continuous_robinGreen α).comp (continuous_const.prodMk continuous_id)
  have hg_neg_cont : Continuous (fun y ↦ robinGreen α x₀ (-y)) :=
    (continuous_robinGreen α).comp (continuous_const.prodMk continuous_neg)
  have hh_cont : Continuous h := hg_cont.sub hg_neg_cont
  have hsub_eq : (∫ y in (Real.pi - 2 * l)..Real.pi, robinGreen α x₀ y) -
      ∫ y in (-Real.pi)..(-(Real.pi - 2 * l)), robinGreen α x₀ y =
      ∫ y in (Real.pi - 2 * l)..Real.pi, h y := by
    rw [hneg_int, ← intervalIntegral.integral_sub
      (hg_cont.intervalIntegrable _ _) (hg_neg_cont.intervalIntegrable _ _)]
  rw [← sub_nonneg, hsub_eq]
  have hh_nonneg : ∀ y ∈ Set.Icc 0 Real.pi, 0 ≤ h y := by
    intro y hy
    dsimp only [h]
    rw [robinGreen_def, robinGreen_def]
    have hpi_c : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
    have hc : 0 < robinParam α := robinParam_pos hα
    rcases le_total x₀ y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy),
        abs_of_nonneg (by linarith [hx₀.1, hy.1])]
      have h1 : 0 ≤ 1 - robinParam α * y := by
        linarith [mul_le_mul_of_nonneg_left hy.2 hc.le]
      nlinarith [mul_nonneg hx₀.1 h1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (by linarith [hx₀.1, hy.1])]
      have h1 : 0 ≤ 1 - robinParam α * x₀ := by
        linarith [mul_le_mul_of_nonneg_left hx₀.2 hc.le]
      nlinarith [mul_nonneg hy.1 h1]
  rcases le_or_gt 0 (Real.pi - 2 * l) with h0 | h0
  · refine intervalIntegral.integral_nonneg (by linarith [hl.1]) fun y hy ↦ ?_
    exact hh_nonneg y ⟨h0.trans hy.1, hy.2⟩
  · have hsplit : ∫ y in (Real.pi - 2 * l)..Real.pi, h y =
        (∫ y in (Real.pi - 2 * l)..(-(Real.pi - 2 * l)), h y) +
        ∫ y in (-(Real.pi - 2 * l))..Real.pi, h y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)).symm
    have hodd : ∫ y in (Real.pi - 2 * l)..(-(Real.pi - 2 * l)), h y = 0 := by
      have hneg_h : ∀ y, h (-y) = -h y := fun y ↦ by dsimp only [h]; rw [neg_neg]; ring
      have hcomp := intervalIntegral.integral_comp_neg h
        (a := Real.pi - 2 * l) (b := -(Real.pi - 2 * l))
      simp only [neg_neg, hneg_h, intervalIntegral.integral_neg] at hcomp
      linarith
    have hpos : 0 ≤ ∫ y in (-(Real.pi - 2 * l))..Real.pi, h y := by
      refine intervalIntegral.integral_nonneg (by linarith [hl.1, hl.2]) fun y hy ↦ ?_
      exact hh_nonneg y ⟨by linarith [hy.1], hy.2⟩
    linarith

/-! ### Optimal center, maximum spot temperature, and critical parameter -/

/-- Optimal interval center `a_m(x_0, l, \alpha) = \min(x_0 (1 - l c_\alpha), \pi - l)` maximizing
`spotTempFn \alpha x_0 l` on `[-\pi + l, \pi - l]`. -/
noncomputable def maxSpotCenter (α x₀ l : ℝ) : ℝ :=
  min (x₀ * (1 - l * robinParam α)) (Real.pi - l)

/-- Definitional unfolding of `maxSpotCenter`. -/
theorem maxSpotCenter_def (α x₀ l : ℝ) :
    maxSpotCenter α x₀ l = min (x₀ * (1 - l * robinParam α)) (Real.pi - l) := rfl

/-- Nonnegativity of `maxSpotCenter \alpha x_0 l` for `0 < \alpha`, `0 \le x_0`, `l ∈ (0, \pi)`. -/
theorem maxSpotCenter_nonneg {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : 0 ≤ x₀) (hl : l ∈ Set.Ioo 0 Real.pi) :
    0 ≤ maxSpotCenter α x₀ l := by
  have h1 : 0 < 1 - l * robinParam α := one_sub_mul_robinParam_pos hα hl.2
  rw [maxSpotCenter_def]
  exact le_min (mul_nonneg hx₀ h1.le) (by linarith [hl.2])

/-- Upper bound `maxSpotCenter \alpha x_0 l \le x_0` for `0 < \alpha`, `0 \le x_0`, `0 \le l`. -/
theorem maxSpotCenter_le_x₀ {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : 0 ≤ x₀) (hl : 0 ≤ l) :
    maxSpotCenter α x₀ l ≤ x₀ := by
  have h0 : 0 ≤ l * robinParam α := mul_nonneg hl (robinParam_pos hα).le
  rw [maxSpotCenter_def]
  exact (min_le_left _ _).trans (by nlinarith)

/-- Membership of `maxSpotCenter \alpha x_0 l` in `[-\pi + l, \pi - l]`. -/
theorem maxSpotCenter_mem_Icc {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc 0 Real.pi)
    (hl : l ∈ Set.Ioo 0 Real.pi) :
    maxSpotCenter α x₀ l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := by
  have h0 : 0 ≤ maxSpotCenter α x₀ l := maxSpotCenter_nonneg hα hx₀.1 hl
  refine ⟨by linarith [hl.2], ?_⟩
  rw [maxSpotCenter_def]
  exact min_le_right _ _

/-- Containment `x_0 ∈ heatInterval (maxSpotCenter \alpha x_0 l) l`. -/
theorem x₀_mem_heatInterval_maxSpotCenter {α x₀ l : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi) :
    x₀ ∈ heatInterval (maxSpotCenter α x₀ l) l := by
  rw [mem_heatInterval]
  have hle : maxSpotCenter α x₀ l ≤ x₀ := maxSpotCenter_le_x₀ hα hx₀.1 hl.1.le
  have hpi_c : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have hc : 0 < robinParam α := robinParam_pos hα
  have hxc : x₀ * robinParam α < 1 := by
    linarith [mul_le_mul_of_nonneg_right hx₀.2 hc.le]
  refine ⟨by linarith [hl.1], ?_⟩
  rw [maxSpotCenter_def, min_add, le_min_iff]
  constructor
  · nlinarith [hl.1]
  · linarith [hx₀.2]

/-- Piecewise form of `maxSpotCenter` matching `x_0 < (\pi - l) / (1 - l c_\alpha)`. -/
theorem maxSpotCenter_eq_ite {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi) :
    maxSpotCenter α x₀ l =
      if x₀ < (Real.pi - l) / (1 - l * robinParam α) then
        x₀ * (1 - l * robinParam α)
      else
        Real.pi - l := by
  have h1 : 0 < 1 - l * robinParam α := one_sub_mul_robinParam_pos hα hl.2
  rw [maxSpotCenter_def]
  split_ifs with h
  · exact min_eq_left ((lt_div_iff₀ h1).mp h).le
  · exact min_eq_right ((lt_div_iff₀ h1).not.mp h |> not_lt.mp)

/-- Maximum spot temperature `\nu_\alpha(x_0, l)` over `a ∈ [-\pi + l, \pi - l]` (repaired sign on
`(\pi - x_0)^2 / 2` in the second branch). -/
noncomputable def maxSpotTemp (α x₀ l : ℝ) : ℝ :=
  if x₀ * (1 - l * robinParam α) < Real.pi - l then
    (l / robinParam α) * (1 - l * robinParam α / 2) * (1 - x₀ ^ 2 * robinParam α ^ 2)
  else
    -(1 / 2 : ℝ) * (Real.pi - x₀) ^ 2 +
      l * (1 - robinParam α * x₀) * (2 * Real.pi - l + α⁻¹)

/-- Definitional unfolding of `maxSpotTemp`. -/
theorem maxSpotTemp_def (α x₀ l : ℝ) :
    maxSpotTemp α x₀ l =
      if x₀ * (1 - l * robinParam α) < Real.pi - l then
        (l / robinParam α) * (1 - l * robinParam α / 2) * (1 - x₀ ^ 2 * robinParam α ^ 2)
      else
        -(1 / 2 : ℝ) * (Real.pi - x₀) ^ 2 +
          l * (1 - robinParam α * x₀) * (2 * Real.pi - l + α⁻¹) := rfl

/-- Evaluation of `spotTempFn` at `maxSpotCenter \alpha x_0 l` equals `maxSpotTemp`. -/
theorem spotTempFn_maxSpotCenter_eq_maxSpotTemp {α x₀ l : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi) :
    spotTempFn α x₀ l (maxSpotCenter α x₀ l) = maxSpotTemp α x₀ l := by
  have hc : robinParam α ≠ 0 := robinParam_ne_zero hα
  have hinv : α⁻¹ = (robinParam α)⁻¹ - Real.pi := by linarith [inv_robinParam hα]
  have ham : maxSpotCenter α x₀ l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) :=
    maxSpotCenter_mem_Icc hα hx₀ hl
  have hmem : x₀ ∈ heatInterval (maxSpotCenter α x₀ l) l :=
    x₀_mem_heatInterval_maxSpotCenter hα hx₀ hl
  rw [spotTempFn_of_mem_heatInterval hα ham hmem, maxSpotTemp_def, maxSpotCenter_def]
  split_ifs with h
  · rw [min_eq_left h.le]
    field_simp [hc]
    ring
  · rw [min_eq_right (not_lt.mp h), hinv]
    field_simp [hc]
    ring

/-- Alternative algebraic form of the second branch of `maxSpotTemp`. -/
theorem maxSpotTemp_alt_of_le {α x₀ l : ℝ} (hα : 0 < α)
    (hle : Real.pi - l ≤ x₀ * (1 - l * robinParam α)) :
    maxSpotTemp α x₀ l =
      -(1 / 2 : ℝ) * x₀ ^ 2 + (Real.pi - l) * (1 - l * robinParam α) * x₀ - l ^ 2 +
        l * ((robinParam α)⁻¹ + Real.pi) - Real.pi ^ 2 / 2 := by
  have hc : robinParam α ≠ 0 := robinParam_ne_zero hα
  have hinv : α⁻¹ = (robinParam α)⁻¹ - Real.pi := by linarith [inv_robinParam hα]
  rw [maxSpotTemp_def]
  split_ifs with h
  · exact absurd h (not_lt.mpr hle)
  · rw [hinv]
    field_simp [hc]
    ring

/-- Critical Robin threshold `\alpha_m(x_0, l)` separating boundary and interior maximizers
(repaired condition `\pi - l < x_0`). -/
noncomputable def maxSpotAlphaCrit (x₀ l : ℝ) : ℝ :=
  if Real.pi - l < x₀ then (x₀ + l - Real.pi) / ((Real.pi - l) * (Real.pi - x₀)) else 0

/-- Definitional unfolding of `maxSpotAlphaCrit`. -/
theorem maxSpotAlphaCrit_def (x₀ l : ℝ) :
    maxSpotAlphaCrit x₀ l =
      if Real.pi - l < x₀ then (x₀ + l - Real.pi) / ((Real.pi - l) * (Real.pi - x₀)) else 0 := rfl

/-- Nonnegativity of `maxSpotAlphaCrit x_0 l` for `l < \pi` and `x_0 < \pi`. -/
theorem maxSpotAlphaCrit_nonneg {x₀ l : ℝ} (hl : l < Real.pi) (hx₀ : x₀ < Real.pi) :
    0 ≤ maxSpotAlphaCrit x₀ l := by
  rw [maxSpotAlphaCrit_def]
  split_ifs with h
  · exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  · exact le_rfl

/-- Characterization of `maxSpotAlphaCrit x_0 l < \alpha` for `0 < \alpha`, `l ∈ (0, \pi)`, and
`x_0 ∈ [0, \pi)`. -/
theorem maxSpotAlphaCrit_lt_iff {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico 0 Real.pi) :
    maxSpotAlphaCrit x₀ l < α ↔ x₀ * (1 - l * robinParam α) < Real.pi - l := by
  have hden : 0 < 1 + α * Real.pi := by positivity
  have hpil : 0 < Real.pi - l := sub_pos.mpr hl.2
  have hpix : 0 < Real.pi - x₀ := sub_pos.mpr hx₀.2
  have hrhs : x₀ * (1 - l * robinParam α) < Real.pi - l ↔
      x₀ + l - Real.pi < α * ((Real.pi - l) * (Real.pi - x₀)) := by
    rw [robinParam_def]
    have hmul : x₀ * (1 - l * (α / (1 + α * Real.pi))) < Real.pi - l ↔
        x₀ * (1 + α * (Real.pi - l)) < (Real.pi - l) * (1 + α * Real.pi) := by
      rw [← mul_lt_mul_iff_left₀ hden]
      have hL : x₀ * (1 - l * (α / (1 + α * Real.pi))) * (1 + α * Real.pi) =
          x₀ * (1 + α * (Real.pi - l)) := by
        field_simp [hden.ne']
        ring
      rw [hL]
    rw [hmul]
    constructor <;> intro h <;> linarith
  rw [hrhs, maxSpotAlphaCrit_def]
  split_ifs with h
  · exact div_lt_iff₀ (mul_pos hpil hpix)
  · constructor
    · intro _; exact lt_of_le_of_lt (by linarith [not_lt.mp h])
        (mul_pos hα (mul_pos hpil hpix))
    · intro _; exact hα

/-- Characterization of `\alpha \le maxSpotAlphaCrit x_0 l` for `0 < \alpha`, `l ∈ (0, \pi)`,
and `x_0 ∈ [0, \pi)`. -/
theorem le_maxSpotAlphaCrit_iff {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico 0 Real.pi) :
    α ≤ maxSpotAlphaCrit x₀ l ↔ Real.pi - l ≤ x₀ * (1 - l * robinParam α) := by
  rw [← not_lt, ← not_lt, not_iff_not]
  exact maxSpotAlphaCrit_lt_iff hα hl hx₀

/-! ### Monotonicity, extrema, parameter dependence, and nestedness -/

private lemma strictMonoOn_spotTempFn_of_le {α x₀ l b : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hb : b ≤ Real.pi - l) (hb_crit : b ≤ x₀ * (1 - l * robinParam α)) :
    StrictMonoOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) b) := by
  let F₀ : ℝ → ℝ := fun t ↦ ∫ y in (t - l)..(t + l), robinGreen α x₀ y
  have hF₀ : ∀ a, HasDerivAt F₀ (robinGreen α x₀ (a + l) - robinGreen α x₀ (a - l)) a :=
    hasDerivAt_intervalIntegral_robinGreen α x₀ l
  have hcont : ContinuousOn F₀ (Set.Icc (-Real.pi + l) b) :=
    (continuous_iff_continuousAt.mpr fun a ↦ (hF₀ a).continuousAt).continuousOn
  have hmono : StrictMonoOn F₀ (Set.Icc (-Real.pi + l) b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
      (fun a _ ↦ (hF₀ a).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro a ha
    have hab : a < x₀ * (1 - l * robinParam α) := lt_of_lt_of_le ha.2 hb_crit
    have hc : 0 < robinParam α := robinParam_pos hα
    have h1 : 0 < 1 - l * robinParam α := one_sub_mul_robinParam_pos hα hl.2
    have hax : a ≤ x₀ := by
      have h0 : 0 ≤ l * robinParam α := mul_nonneg hl.1.le hc.le
      have hle : x₀ * (1 - l * robinParam α) ≤ x₀ := by nlinarith [hx₀.1]
      linarith
    rcases le_or_gt (a + l) x₀ with hal | hal
    · have hleft := strictMonoOn_robinGreen_left hα ⟨by linarith [Real.pi_pos, hx₀.1], hx₀.2⟩
      have hmem1 : a - l ∈ Set.Icc (-Real.pi) x₀ := ⟨by linarith [ha.1], by linarith [hl.1]⟩
      have hmem2 : a + l ∈ Set.Icc (-Real.pi) x₀ := ⟨by linarith [ha.1, hl.1], hal⟩
      exact sub_pos.mpr (hleft hmem1 hmem2 (by linarith [hl.1]))
    · rw [robinGreen_diff_eq_of_mem (by linarith [hl.1]) hal.le]
      linarith
  have heq : Set.EqOn F₀ (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) b) := fun a ha ↦
    (spotTempFn_eq_intervalIntegral hl.1.le ⟨ha.1, ha.2.trans hb⟩).symm
  exact hmono.congr heq

private lemma strictAntiOn_spotTempFn_of_ge {α x₀ l b : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hb : -Real.pi + l ≤ b) (hb_crit : x₀ * (1 - l * robinParam α) ≤ b) :
    StrictAntiOn (spotTempFn α x₀ l) (Set.Icc b (Real.pi - l)) := by
  let F₀ : ℝ → ℝ := fun t ↦ ∫ y in (t - l)..(t + l), robinGreen α x₀ y
  have hF₀ : ∀ a, HasDerivAt F₀ (robinGreen α x₀ (a + l) - robinGreen α x₀ (a - l)) a :=
    hasDerivAt_intervalIntegral_robinGreen α x₀ l
  have hcont : ContinuousOn F₀ (Set.Icc b (Real.pi - l)) :=
    (continuous_iff_continuousAt.mpr fun a ↦ (hF₀ a).continuousAt).continuousOn
  have hanti : StrictAntiOn F₀ (Set.Icc b (Real.pi - l)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont
      (fun a _ ↦ (hF₀ a).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro a ha
    have hab : x₀ * (1 - l * robinParam α) < a := lt_of_le_of_lt hb_crit ha.1
    have hc : 0 < robinParam α := robinParam_pos hα
    have hpi_c : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
    rcases le_or_gt x₀ (a - l) with hxa | hxa
    · have hright := strictAntiOn_robinGreen_right hα ⟨by linarith [Real.pi_pos, hx₀.1], hx₀.2⟩
      have hmem1 : a - l ∈ Set.Icc x₀ Real.pi := ⟨hxa, by linarith [ha.2, hl.1]⟩
      have hmem2 : a + l ∈ Set.Icc x₀ Real.pi := ⟨by linarith [hl.1], by linarith [ha.2]⟩
      exact sub_neg.mpr (hright hmem1 hmem2 (by linarith [hl.1]))
    · have hxc : x₀ * robinParam α < 1 := by
        linarith [mul_le_mul_of_nonneg_right hx₀.2 hc.le]
      have hal : x₀ ≤ a + l := by nlinarith [hl.1]
      rw [robinGreen_diff_eq_of_mem hxa.le hal]
      linarith
  have heq : Set.EqOn F₀ (spotTempFn α x₀ l) (Set.Icc b (Real.pi - l)) := fun a ha ↦
    (spotTempFn_eq_intervalIntegral hl.1.le ⟨hb.trans ha.1, ha.2⟩).symm
  exact hanti.congr heq

/-- When `\alpha > \alpha_m`, `spotTempFn \alpha x_0 l` is strictly increasing on
`[-\pi + l, a_m]` and strictly decreasing on `[a_m, \pi - l]`. -/
theorem lemma1_part1_gt {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico 0 Real.pi) (hcrit : maxSpotAlphaCrit x₀ l < α) :
    StrictMonoOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (maxSpotCenter α x₀ l)) ∧
    StrictAntiOn (spotTempFn α x₀ l) (Set.Icc (maxSpotCenter α x₀ l) (Real.pi - l)) := by
  have hlt : x₀ * (1 - l * robinParam α) < Real.pi - l :=
    (maxSpotAlphaCrit_lt_iff hα hl hx₀).mp hcrit
  have ham : maxSpotCenter α x₀ l = x₀ * (1 - l * robinParam α) := by
    rw [maxSpotCenter_def, min_eq_left hlt.le]
  have hx₀' : x₀ ∈ Set.Icc 0 Real.pi := ⟨hx₀.1, hx₀.2.le⟩
  have hm := maxSpotCenter_mem_Icc hα hx₀' hl
  rw [ham]
  exact ⟨strictMonoOn_spotTempFn_of_le hα hx₀' hl hlt.le le_rfl,
    strictAntiOn_spotTempFn_of_ge hα hx₀' hl (by rw [← ham]; exact hm.1) le_rfl⟩

/-- When `0 < \alpha \le \alpha_m` and `x_0 ∈ [0, \pi)`, `spotTempFn \alpha x_0 l` is strictly
increasing on `[-\pi + l, \pi - l]` and `maxSpotCenter \alpha x_0 l = \pi - l`. -/
theorem lemma1_part1_le {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico 0 Real.pi) (hcrit : α ≤ maxSpotAlphaCrit x₀ l) :
    StrictMonoOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)) ∧
    maxSpotCenter α x₀ l = Real.pi - l := by
  have hle : Real.pi - l ≤ x₀ * (1 - l * robinParam α) :=
    (le_maxSpotAlphaCrit_iff hα hl hx₀).mp hcrit
  have hx₀' : x₀ ∈ Set.Icc 0 Real.pi := ⟨hx₀.1, hx₀.2.le⟩
  refine ⟨strictMonoOn_spotTempFn_of_le hα hx₀' hl le_rfl hle, ?_⟩
  rw [maxSpotCenter_def, min_eq_right hle]

/-- At the right endpoint `x_0 = \pi`, `spotTempFn \alpha \pi l` is strictly increasing on
`[-\pi + l, \pi - l]` for all `\alpha > 0` and `maxSpotCenter \alpha \pi l = \pi - l`. -/
theorem lemma1_at_pi {α l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi) :
    StrictMonoOn (spotTempFn α Real.pi l) (Set.Icc (-Real.pi + l) (Real.pi - l)) ∧
    maxSpotCenter α Real.pi l = Real.pi - l := by
  have hpi_c : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have hle : Real.pi - l ≤ Real.pi * (1 - l * robinParam α) := by
    nlinarith [hl.1]
  have hpi_mem : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  refine ⟨strictMonoOn_spotTempFn_of_le hα hpi_mem hl le_rfl hle, ?_⟩
  rw [maxSpotCenter_def, min_eq_right hle]

/-- Global minimum at `-\pi + l` (value `minSpotTemp`), global maximum at `maxSpotCenter` (value
`maxSpotTemp`), and uniqueness of the maximizer on `[-\pi + l, \pi - l]` for all `x_0 ∈ [0, \pi]`,
`l ∈ (0, \pi)`, `\alpha > 0`. -/
theorem lemma1_isMinOn_isMaxOn {α x₀ l : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi) :
    IsMinOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)) (-Real.pi + l) ∧
    spotTempFn α x₀ l (-Real.pi + l) = minSpotTemp α x₀ l ∧
    IsMaxOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l))
      (maxSpotCenter α x₀ l) ∧
    spotTempFn α x₀ l (maxSpotCenter α x₀ l) = maxSpotTemp α x₀ l ∧
    ∀ a ∈ Set.Icc (-Real.pi + l) (Real.pi - l),
      spotTempFn α x₀ l a = maxSpotTemp α x₀ l → a = maxSpotCenter α x₀ l := by
  have hmin_eq : spotTempFn α x₀ l (-Real.pi + l) = minSpotTemp α x₀ l :=
    spotTempFn_left_eq_minSpotTemp hα hx₀ hl
  have hmax_eq : spotTempFn α x₀ l (maxSpotCenter α x₀ l) = maxSpotTemp α x₀ l :=
    spotTempFn_maxSpotCenter_eq_maxSpotTemp hα hx₀ hl
  have hmono_all :
      ∀ (_ : StrictMonoOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)))
        (_ : maxSpotCenter α x₀ l = Real.pi - l),
      IsMinOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)) (-Real.pi + l) ∧
      IsMaxOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l))
        (maxSpotCenter α x₀ l) ∧
      ∀ a ∈ Set.Icc (-Real.pi + l) (Real.pi - l),
        spotTempFn α x₀ l a = maxSpotTemp α x₀ l → a = maxSpotCenter α x₀ l := by
    intro hmono ham
    have hL : -Real.pi + l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := ⟨le_rfl, by linarith [hl.2]⟩
    have hR : Real.pi - l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := ⟨by linarith [hl.2], le_rfl⟩
    refine ⟨fun a ha ↦ hmono.monotoneOn hL ha ha.1, ?_, ?_⟩
    · rw [ham]
      exact fun a ha ↦ hmono.monotoneOn ha hR ha.2
    · intro a ha heq
      rw [ham]
      rw [ham] at hmax_eq
      by_contra hne
      have hlt : a < Real.pi - l := lt_of_le_of_ne ha.2 hne
      linarith [hmono ha hR hlt]
  rcases eq_or_lt_of_le hx₀.2 with rfl | hx_lt
  · obtain ⟨hmono, ham⟩ := lemma1_at_pi hα hl
    obtain ⟨h1, h2, h3⟩ := hmono_all hmono ham
    exact ⟨h1, hmin_eq, h2, hmax_eq, h3⟩
  · have hx_ico : x₀ ∈ Set.Ico 0 Real.pi := ⟨hx₀.1, hx_lt⟩
    rcases lt_or_ge (maxSpotAlphaCrit x₀ l) α with hgt | hle
    · obtain ⟨hmono, hanti⟩ := lemma1_part1_gt hα hl hx_ico hgt
      have ham_mem : maxSpotCenter α x₀ l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) :=
        maxSpotCenter_mem_Icc hα hx₀ hl
      have hLR : spotTempFn α x₀ l (-Real.pi + l) ≤ spotTempFn α x₀ l (Real.pi - l) :=
        spotTempFn_left_le_right hα hx₀ hl
      have hmin : IsMinOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l))
          (-Real.pi + l) := by
        intro a ha
        rcases le_total a (maxSpotCenter α x₀ l) with h1 | h2
        · exact hmono.monotoneOn ⟨le_rfl, ham_mem.1⟩ ⟨ha.1, h1⟩ ha.1
        · exact hLR.trans (hanti.antitoneOn ⟨h2, ha.2⟩ ⟨ham_mem.2, le_rfl⟩ ha.2)
      have hmax : IsMaxOn (spotTempFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l))
          (maxSpotCenter α x₀ l) := by
        intro a ha
        rcases le_total a (maxSpotCenter α x₀ l) with h1 | h2
        · exact hmono.monotoneOn ⟨ha.1, h1⟩ ⟨ham_mem.1, le_rfl⟩ h1
        · exact hanti.antitoneOn ⟨le_rfl, ham_mem.2⟩ ⟨h2, ha.2⟩ h2
      have huniq : ∀ a ∈ Set.Icc (-Real.pi + l) (Real.pi - l),
          spotTempFn α x₀ l a = maxSpotTemp α x₀ l → a = maxSpotCenter α x₀ l := by
        intro a ha heq
        rcases lt_trichotomy a (maxSpotCenter α x₀ l) with h1 | h2 | h3
        · linarith [hmono ⟨ha.1, h1.le⟩ ⟨ham_mem.1, le_rfl⟩ h1, hmax_eq]
        · exact h2
        · linarith [hanti ⟨le_rfl, ham_mem.2⟩ ⟨h3.le, ha.2⟩ h3, hmax_eq]
      exact ⟨hmin, hmin_eq, hmax, hmax_eq, huniq⟩
    · obtain ⟨hmono, ham⟩ := lemma1_part1_le hα hl hx_ico hle
      obtain ⟨h1, h2, h3⟩ := hmono_all hmono ham
      exact ⟨h1, hmin_eq, h2, hmax_eq, h3⟩

private lemma tendsto_robinParam_atTop :
    Filter.Tendsto robinParam Filter.atTop (nhds (Real.pi⁻¹)) := by
  have hev : ∀ᶠ α in Filter.atTop, robinParam α = (α⁻¹ + Real.pi)⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop 0] with α hα
    rw [robinParam_def]; field_simp [hα.ne']
  have h1 : Filter.Tendsto (fun α : ℝ ↦ α⁻¹ + Real.pi) Filter.atTop (nhds (0 + Real.pi)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  rw [zero_add] at h1
  exact (h1.inv₀ Real.pi_ne_zero).congr' (hev.mono fun _ h ↦ h.symm)

private lemma strictAntiOn_mul_one_sub_mul_robinParam {x₀ l : ℝ} (hx₀ : 0 < x₀) (hl : 0 < l) :
    StrictAntiOn (fun α ↦ x₀ * (1 - l * robinParam α)) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ h12
  have hmul : l * robinParam α₁ < l * robinParam α₂ :=
    mul_lt_mul_of_pos_left (robinParam_strictMono hα₁ hα₂ h12) hl
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hmul 1) hx₀

private lemma mul_one_sub_robinParam_at_crit {x₀ l : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀1 : Real.pi - l < x₀) (hx₀2 : x₀ < Real.pi) :
    x₀ * (1 - l * robinParam (maxSpotAlphaCrit x₀ l)) = Real.pi - l := by
  have hpil : 0 < Real.pi - l := sub_pos.mpr hl.2
  have hpix : 0 < Real.pi - x₀ := sub_pos.mpr hx₀2
  have hx₀_pos : 0 < x₀ := by linarith [hl.2]
  have hden1 : (Real.pi - l) * (Real.pi - x₀) ≠ 0 := (mul_pos hpil hpix).ne'
  have hcrit_eq : maxSpotAlphaCrit x₀ l =
      (x₀ + l - Real.pi) / ((Real.pi - l) * (Real.pi - x₀)) := by
    rw [maxSpotAlphaCrit_def]; split_ifs; rfl
  have hlx : l * x₀ ≠ 0 := (mul_pos hl.1 hx₀_pos).ne'
  have hparam : robinParam (maxSpotAlphaCrit x₀ l) = (x₀ + l - Real.pi) / (l * x₀) := by
    rw [robinParam_def, hcrit_eq]
    have h0 : 0 ≤ (x₀ + l - Real.pi) / ((Real.pi - l) * (Real.pi - x₀)) :=
      div_nonneg (by linarith) (mul_pos hpil hpix).le
    have hden2 : 1 + (x₀ + l - Real.pi) / ((Real.pi - l) * (Real.pi - x₀)) * Real.pi ≠ 0 := by
      positivity
    rw [div_eq_div_iff hden2 hlx]; field_simp [hden1]; ring
  rw [hparam]; field_simp [hl.1.ne', hx₀_pos.ne']; ring

private lemma tendsto_mul_one_sub_mul_robinParam_atTop (x₀ l : ℝ) :
    Filter.Tendsto (fun α ↦ x₀ * (1 - l * robinParam α)) Filter.atTop
      (nhds (((Real.pi - l) / Real.pi) * x₀)) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_robinParam_atTop.const_mul l)
  have h2 := h1.const_mul x₀
  convert h2 using 2
  field_simp [Real.pi_ne_zero]

/-- Dependence of `maxSpotCenter \alpha x_0 l` on `\alpha` when `\pi - l < x_0 < \pi`: constant at
`\pi - l` on `(0, \alpha_m]`, strictly decreasing on `[\alpha_m, \infty)`, with limit
`((\pi - l) / \pi) x_0` as `\alpha \to \infty`. -/
theorem lemma1_part2_gt {x₀ l : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀1 : Real.pi - l < x₀) (hx₀2 : x₀ < Real.pi) :
    Set.EqOn (fun α ↦ maxSpotCenter α x₀ l) (fun _ ↦ Real.pi - l)
      (Set.Ioc 0 (maxSpotAlphaCrit x₀ l)) ∧
    StrictAntiOn (fun α ↦ maxSpotCenter α x₀ l) (Set.Ici (maxSpotAlphaCrit x₀ l)) ∧
    Filter.Tendsto (fun α ↦ maxSpotCenter α x₀ l) Filter.atTop
      (nhds (((Real.pi - l) / Real.pi) * x₀)) := by
  have hx₀_pos : 0 < x₀ := by linarith [hl.2]
  have hx₀_ico : x₀ ∈ Set.Ico 0 Real.pi := ⟨hx₀_pos.le, hx₀2⟩
  have hcrit_pos : 0 < maxSpotAlphaCrit x₀ l := by
    rw [maxSpotAlphaCrit_def]; split_ifs
    exact div_pos (by linarith) (mul_pos (by linarith [hl.2]) (by linarith))
  have heq_Ioc : Set.EqOn (fun α ↦ maxSpotCenter α x₀ l) (fun _ ↦ Real.pi - l)
      (Set.Ioc 0 (maxSpotAlphaCrit x₀ l)) := fun α hα ↦
    (lemma1_part1_le hα.1 hl hx₀_ico hα.2).2
  have heq_Ici : Set.EqOn (fun α ↦ maxSpotCenter α x₀ l)
      (fun α ↦ x₀ * (1 - l * robinParam α)) (Set.Ici (maxSpotAlphaCrit x₀ l)) := by
    intro α hα; dsimp only
    rcases eq_or_lt_of_le hα with rfl | hlt
    · rw [maxSpotCenter_def, min_eq_left (mul_one_sub_robinParam_at_crit hl hx₀1 hx₀2).le]
    · have hlt_a := (maxSpotAlphaCrit_lt_iff (hcrit_pos.trans hlt) hl hx₀_ico).mp hlt
      rw [maxSpotCenter_def, min_eq_left hlt_a.le]
  refine ⟨heq_Ioc, ?_, ?_⟩
  · intro α₁ h₁ α₂ h₂ h₁₂
    rw [heq_Ici h₁, heq_Ici h₂]
    exact strictAntiOn_mul_one_sub_mul_robinParam hx₀_pos hl.1
      (lt_of_lt_of_le hcrit_pos h₁) (lt_of_lt_of_le hcrit_pos h₂) h₁₂
  · refine (tendsto_mul_one_sub_mul_robinParam_atTop x₀ l).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (maxSpotAlphaCrit x₀ l)] with α hα
    exact (heq_Ici hα).symm

/-- Dependence of `maxSpotCenter \alpha x_0 l` on `\alpha` when `0 < x_0 \le \pi - l`:
`\alpha_m = 0`, `maxSpotCenter` is strictly decreasing on `(0, \infty)`, converges to `x_0` as
`\alpha \to 0^+`, and converges to `((\pi - l) / \pi) x_0` as `\alpha \to \infty`. -/
theorem lemma1_part2_le {x₀ l : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀1 : 0 < x₀) (hx₀2 : x₀ ≤ Real.pi - l) :
    maxSpotAlphaCrit x₀ l = 0 ∧
    StrictAntiOn (fun α ↦ maxSpotCenter α x₀ l) (Set.Ioi 0) ∧
    Filter.Tendsto (fun α ↦ maxSpotCenter α x₀ l) (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) ∧
    Filter.Tendsto (fun α ↦ maxSpotCenter α x₀ l) Filter.atTop
      (nhds (((Real.pi - l) / Real.pi) * x₀)) := by
  have hcrit : maxSpotAlphaCrit x₀ l = 0 := by
    rw [maxSpotAlphaCrit_def]; split_ifs with h
    · exact absurd h (not_lt.mpr hx₀2)
    · rfl
  have hx₀_ico : x₀ ∈ Set.Ico 0 Real.pi := ⟨hx₀1.le, by linarith [hl.1]⟩
  have heq : Set.EqOn (fun α ↦ maxSpotCenter α x₀ l)
      (fun α ↦ x₀ * (1 - l * robinParam α)) (Set.Ioi 0) := by
    intro α hα; dsimp only
    have hlt := (maxSpotAlphaCrit_lt_iff hα hl hx₀_ico).mp (by rwa [hcrit])
    rw [maxSpotCenter_def, min_eq_left hlt.le]
  refine ⟨hcrit, (strictAntiOn_mul_one_sub_mul_robinParam hx₀1 hl.1).congr heq.symm, ?_, ?_⟩
  · have hcont : ContinuousAt robinParam 0 := by
      change ContinuousAt (fun α ↦ α / (1 + α * Real.pi)) 0
      exact continuousAt_id.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by norm_num)
    have h0 : robinParam 0 = 0 := by rw [robinParam_def]; norm_num
    have hlim0 : Filter.Tendsto (fun α ↦ x₀ * (1 - l * robinParam α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x₀) := by
      have h0_le := hcont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [h0] using ((h0_le.const_mul l).const_sub (1 : ℝ)).const_mul x₀
    exact hlim0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun α hα ↦ (heq hα).symm)
  · refine (tendsto_mul_one_sub_mul_robinParam_atTop x₀ l).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with α hα
    exact (heq hα).symm

/-- Containment and nestedness of optimal heating intervals `I(a_m(l), l)` in `l`. -/
theorem lemma1_part3 {α x₀ l₁ l₂ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc 0 Real.pi)
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) (hl₂ : l₂ < Real.pi) :
    x₀ ∈ heatInterval (maxSpotCenter α x₀ l₁) l₁ ∧
    heatInterval (maxSpotCenter α x₀ l₁) l₁ ⊆ heatInterval (maxSpotCenter α x₀ l₂) l₂ := by
  have hl₁_mem : l₁ ∈ Set.Ioo 0 Real.pi := ⟨hl₁, hl₁₂.trans hl₂⟩
  refine ⟨x₀_mem_heatInterval_maxSpotCenter hα hx₀ hl₁_mem, ?_⟩
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpi_c : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have h1xc : 0 ≤ 1 - x₀ * robinParam α := by
    linarith [mul_le_mul_of_nonneg_right hx₀.2 hc.le]
  have h1pxc : 0 < 1 + x₀ * robinParam α := by nlinarith [hx₀.1]
  intro y hy
  rw [mem_heatInterval] at hy ⊢
  have hL : maxSpotCenter α x₀ l₂ - l₂ ≤ maxSpotCenter α x₀ l₁ - l₁ := by
    rw [maxSpotCenter_def, maxSpotCenter_def]
    rcases le_total (x₀ * (1 - l₁ * robinParam α)) (Real.pi - l₁) with h | h
    · rw [min_eq_left h]
      have hle : x₀ * (1 - l₂ * robinParam α) - l₂ ≤ x₀ * (1 - l₁ * robinParam α) - l₁ := by
        nlinarith [hl₁₂, h1pxc]
      linarith [min_le_left (x₀ * (1 - l₂ * robinParam α)) (Real.pi - l₂)]
    · rw [min_eq_right h]
      linarith [min_le_right (x₀ * (1 - l₂ * robinParam α)) (Real.pi - l₂)]
  have hR : maxSpotCenter α x₀ l₁ + l₁ ≤ maxSpotCenter α x₀ l₂ + l₂ := by
    rw [maxSpotCenter_def, maxSpotCenter_def]
    rcases le_total (x₀ * (1 - l₂ * robinParam α)) (Real.pi - l₂) with h | h
    · rw [min_eq_left h]
      have hle : x₀ * (1 - l₁ * robinParam α) + l₁ ≤ x₀ * (1 - l₂ * robinParam α) + l₂ := by
        nlinarith [hl₁₂, h1xc]
      linarith [min_le_left (x₀ * (1 - l₁ * robinParam α)) (Real.pi - l₁)]
    · rw [min_eq_right h]
      linarith [min_le_right (x₀ * (1 - l₁ * robinParam α)) (Real.pi - l₁)]
  exact ⟨hL.trans hy.1, hy.2.trans hR⟩

/-! ### Bathtub threshold helpers for the Green's function -/

/-- Strict inequality `maxSpotCenter \alpha x_0 l - l < x_0` for `0 < \alpha`,
`x_0 ∈ [0, \pi]`, `l ∈ (0, \pi)`. -/
theorem maxSpotCenter_sub_lt_x₀ {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc 0 Real.pi)
    (hl : l ∈ Set.Ioo 0 Real.pi) :
    maxSpotCenter α x₀ l - l < x₀ := by
  linarith [maxSpotCenter_le_x₀ hα hx₀.1 hl.1.le, hl.1]

/-- Inequality `x_0 \le maxSpotCenter \alpha x_0 l + l` for `0 < \alpha`, `x_0 ∈ [0, \pi]`,
`l ∈ (0, \pi)`. -/
theorem x₀_le_maxSpotCenter_add {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc 0 Real.pi)
    (hl : l ∈ Set.Ioo 0 Real.pi) :
    x₀ ≤ maxSpotCenter α x₀ l + l :=
  (x₀_mem_heatInterval_maxSpotCenter hα hx₀ hl).2

/-- Strict inequality `x_0 < maxSpotCenter \alpha x_0 l + l` when
`x_0 (1 - l c_\alpha) < \pi - l`. -/
theorem x₀_lt_maxSpotCenter_add_of_lt {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc 0 Real.pi)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hlt : x₀ * (1 - l * robinParam α) < Real.pi - l) :
    x₀ < maxSpotCenter α x₀ l + l := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpi_c : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have hxc : x₀ * robinParam α < 1 := by linarith [mul_le_mul_of_nonneg_right hx₀.2 hc.le]
  rw [maxSpotCenter_def, min_eq_left hlt.le]
  nlinarith [hl.1]

/-- Equal Green's function level at the endpoints of the interior optimal interval:
when `x_0 (1 - l c_\alpha) < \pi - l`, `G(x_0, a_m - l) = G(x_0, a_m + l)`. -/
theorem robinGreen_maxSpotCenter_sub_eq {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc 0 Real.pi)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hlt : x₀ * (1 - l * robinParam α) < Real.pi - l) :
    robinGreen α x₀ (maxSpotCenter α x₀ l - l) =
      robinGreen α x₀ (maxSpotCenter α x₀ l + l) := by
  have hmem := x₀_mem_heatInterval_maxSpotCenter hα hx₀ hl
  rw [mem_heatInterval] at hmem
  have hdiff := robinGreen_diff_eq_of_mem (α := α) hmem.1 hmem.2
  rw [maxSpotCenter_def, min_eq_left hlt.le] at hdiff ⊢
  linarith

/-- Boundary Green's function threshold comparison: when `\pi - l \le x_0 (1 - l c_\alpha)`,
`G(x_0, \pi - 2l) \le G(x_0, \pi)`. -/
theorem robinGreen_maxSpotCenter_pi_ge {α x₀ l : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Set.Icc 0 Real.pi)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hle : Real.pi - l ≤ x₀ * (1 - l * robinParam α)) :
    robinGreen α x₀ (Real.pi - 2 * l) ≤ robinGreen α x₀ Real.pi := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpi_l : Real.pi - l ≤ x₀ := by
    have h0 : 0 ≤ l * robinParam α := mul_nonneg hl.1.le hc.le
    have hmul : x₀ * (1 - l * robinParam α) ≤ x₀ := by nlinarith [hx₀.1]
    exact hle.trans hmul
  have h1 : Real.pi - l - l ≤ x₀ := by linarith [hl.1]
  have h2 : x₀ ≤ Real.pi - l + l := by linarith [hx₀.2]
  have hdiff := robinGreen_diff_eq_of_mem (α := α) h1 h2
  rw [show Real.pi - l - l = Real.pi - 2 * l by ring,
    show Real.pi - l + l = Real.pi by ring] at hdiff
  linarith

end Papers.arxiv_2211_15991

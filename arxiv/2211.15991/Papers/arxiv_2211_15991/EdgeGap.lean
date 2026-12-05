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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Edge Temperature Gap for a Single Heating Interval

Formalizes Section 3 (`lines 635–795`) of Dimitrios Betsakos and Alexander Yu. Solynin,
*Temperature on rods with Robin boundary conditions* (`arXiv:2211.15991`):
the temperature gap `E(a) = u_{χ_{I(a, l)}}(x₀) - u_{χ_{I(a, l)}}(-π)` between a fixed spot
`x₀ ∈ [-π, π]` and the left endpoint `-π`, its piecewise quadratic-linear explicit formulas,
differentiability, critical Robin parameter `α_e`, unique maximizing center `a_e`, maximal gap
`τ_α`, strict monotonicity/unimodality, and the Green's function bathtub threshold identities.

## Main declarations

* **Edge gap function (`edgeGapFn`)**:
  `Papers.arxiv_2211_15991.edgeGapFn`, `Papers.arxiv_2211_15991.edgeGapFn_def`,
  `Papers.arxiv_2211_15991.edgeGapFn_neg_pi`, `Papers.arxiv_2211_15991.edgeGapFn_of_le`,
  `Papers.arxiv_2211_15991.edgeGapFn_of_mem`, `Papers.arxiv_2211_15991.edgeGapFn_of_ge`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq`,
  `Papers.arxiv_2211_15991.edgeGap_knots_strictMono`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq_of_le_min`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq_of_max_le`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq_of_mem_Icc`,
  `Papers.arxiv_2211_15991.continuousOn_edgeGapFn`,
  `Papers.arxiv_2211_15991.edgeGapFn_hasDerivWithinAt`,
  `Papers.arxiv_2211_15991.edgeGapFn_hasDerivAt_of_mem_Ioo`,
  `Papers.arxiv_2211_15991.edgeGapFn_hasDerivWithinAt_right`.
* **Critical Robin parameter (`edgeGapAlphaCrit`)**:
  `Papers.arxiv_2211_15991.edgeGapAlphaCrit`,
  `Papers.arxiv_2211_15991.edgeGapAlphaCrit_def`,
  `Papers.arxiv_2211_15991.edgeGapAlphaCrit_nonneg`,
  `Papers.arxiv_2211_15991.edgeGapAlphaCrit_eq_zero_of_le`,
  `Papers.arxiv_2211_15991.edgeGapAlphaCrit_lt_iff`,
  `Papers.arxiv_2211_15991.edgeGapAlphaCrit_le_iff`.
* **Optimal interval center (`edgeGapCenter`)**:
  `Papers.arxiv_2211_15991.edgeGapCenter`, `Papers.arxiv_2211_15991.edgeGapCenter_def`,
  `Papers.arxiv_2211_15991.edgeGapCenter_lt_pi_sub_iff`,
  `Papers.arxiv_2211_15991.edgeGapCenter_eq_pi_sub_iff`,
  `Papers.arxiv_2211_15991.edgeGapCenter_eq_case_split`,
  `Papers.arxiv_2211_15991.edgeGapCenter_pi`, `Papers.arxiv_2211_15991.edgeGapCenter_neg_pi`,
  `Papers.arxiv_2211_15991.edgeGapCenter_mem_Icc`,
  `Papers.arxiv_2211_15991.neg_pi_add_lt_edgeGapCenter`.
* **Maximal edge gap (`maxEdgeGap`)**:
  `Papers.arxiv_2211_15991.maxEdgeGap`, `Papers.arxiv_2211_15991.maxEdgeGap_def`,
  `Papers.arxiv_2211_15991.maxEdgeGap_neg_pi`, `Papers.arxiv_2211_15991.maxEdgeGap_pi`,
  `Papers.arxiv_2211_15991.maxEdgeGap_eq_case_split`,
  `Papers.arxiv_2211_15991.edgeGapFn_edgeGapCenter_eq_maxEdgeGap`.
* **Monotonicity & global maximum**:
  `Papers.arxiv_2211_15991.strictMonoOn_edgeGapFn_left`,
  `Papers.arxiv_2211_15991.strictAntiOn_edgeGapFn_right`,
  `Papers.arxiv_2211_15991.strictMonoOn_edgeGapFn_of_le`,
  `Papers.arxiv_2211_15991.edgeGapFn_le_maxEdgeGap`,
  `Papers.arxiv_2211_15991.edgeGapFn_lt_maxEdgeGap_of_ne`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq_maxEdgeGap_iff`,
  `Papers.arxiv_2211_15991.isMaxOn_edgeGapFn`.
* **Bathtub threshold identities**:
  `Papers.arxiv_2211_15991.edgeGapCenter_sub_lt`,
  `Papers.arxiv_2211_15991.le_edgeGapCenter_add`,
  `Papers.arxiv_2211_15991.lt_edgeGapCenter_add_of_lt_pi`,
  `Papers.arxiv_2211_15991.lt_edgeGapCenter_add_of_center_lt`,
  `Papers.arxiv_2211_15991.robinGreen_sub_edgeGapCenter_eq`,
  `Papers.arxiv_2211_15991.robinGreen_sub_edgeGapCenter_pi_ge`.

## Source correspondence

Covers `BetsakosSolynin2022-11-20.tex` Section 3
(`lines 635–795`):
- Equation `(3.1)` (`lines 643–645`): `Papers.arxiv_2211_15991.edgeGapFn`.
- Piecewise Cases 1–4 (`lines 649–690`): `Papers.arxiv_2211_15991.edgeGapFn_eq_of_le_min`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq` (covering Case 2),
  `Papers.arxiv_2211_15991.edgeGapFn_eq_of_max_le`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq_of_mem_Icc`.
- Equation `(3.2)` (`lines 716–718`):
  `Papers.arxiv_2211_15991.edgeGapFn_hasDerivWithinAt_right`.
- Equation `(3.3)` (`lines 723–728`): `Papers.arxiv_2211_15991.edgeGapAlphaCrit`.
- Equation `(3.4)` (`lines 749–754`): `Papers.arxiv_2211_15991.edgeGapCenter`,
  `Papers.arxiv_2211_15991.edgeGapCenter_eq_case_split`.
- Equation `(3.5)` (`lines 758–767`): `Papers.arxiv_2211_15991.maxEdgeGap`,
  `Papers.arxiv_2211_15991.maxEdgeGap_eq_case_split`.
- Lemma 2 (`lines 775–794`): `Papers.arxiv_2211_15991.strictMonoOn_edgeGapFn_left`,
  `Papers.arxiv_2211_15991.strictAntiOn_edgeGapFn_right`,
  `Papers.arxiv_2211_15991.strictMonoOn_edgeGapFn_of_le`,
  `Papers.arxiv_2211_15991.edgeGapFn_eq_maxEdgeGap_iff`.

## Formalization Notes

1. In `(3.3)`–`(3.5)` and Lemma 2 (`lines 723–794`), setting `x₀ = π` causes `π - x₀ = 0` in the
   denominator of `α_e` in `(3.3)`, whereas `a_e = min (x₀ + l - l * c_α * (π + x₀)) (π - l)`
   evaluates cleanly to `π - l` at `x₀ = π`; furthermore, at `x₀ = -π` one has `E(a) ≡ 0`, so
   strict monotonicity and uniqueness of the maximizer require `x₀ ∈ (-π, π]`.
2. In `(3.5)` (`line 760`), the constant term `-(1/2) * x₀² + π²/2` is missing `+ 2 * π * l - l²`
   and has the wrong sign on `π²/2`; the repaired formula is
   `-(1/2) * x₀² - (1/2) * π² + 2 * π * l - l² + (x₀(1 - l c_α) + l(1 - π c_α)) * (π - l)`.
   In `line 762`, `α₀` is a typo for `α_e`.
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set

/-! ### Edge gap function and piecewise evaluations -/

/-- The temperature gap `E(a) = u_{χ_{I(a, l)}}(x₀) - u_{χ_{I(a, l)}}(-π)` between `x₀` and the
left rod endpoint `-π`. -/
noncomputable def edgeGapFn (α x₀ l a : ℝ) : ℝ :=
  robinSol α ((heatInterval a l).indicator 1) x₀ -
    robinSol α ((heatInterval a l).indicator 1) (-Real.pi)

/-- Definitional unfolding of `edgeGapFn`. -/
theorem edgeGapFn_def (α x₀ l a : ℝ) :
    edgeGapFn α x₀ l a =
      robinSol α ((heatInterval a l).indicator 1) x₀ -
        robinSol α ((heatInterval a l).indicator 1) (-Real.pi) := rfl

@[simp]
theorem edgeGapFn_neg_pi (α l a : ℝ) : edgeGapFn α (-Real.pi) l a = 0 :=
  sub_self _

/-- Explicit linear formula for `edgeGapFn α x₀ l a` when `a ≤ x₀ - l`. -/
theorem edgeGapFn_of_le {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) (hax : a ≤ x₀ - l) :
    edgeGapFn α x₀ l a =
      l * (2 - (Real.pi + x₀) * robinParam α) * a + l * (Real.pi - x₀) := by
  have hla : -Real.pi ≤ a - l := by linarith [ha.1]
  have hua : a + l ≤ Real.pi := by linarith [ha.2]
  have hge : a + l ≤ x₀ := by linarith
  rw [edgeGapFn_def, robinSol_indicator_heatInterval_of_ge hα hl hla hua hge,
    robinSol_indicator_heatInterval_of_le hα hl hla hua hla]
  ring

/-- Explicit quadratic formula for `edgeGapFn α x₀ l a` when `x₀ - l ≤ a ≤ x₀ + l`. -/
theorem edgeGapFn_of_mem {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) (hax1 : x₀ - l ≤ a) (hax2 : a ≤ x₀ + l) :
    edgeGapFn α x₀ l a =
      -(1 / 2 : ℝ) * a ^ 2 +
        (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * a -
        (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2 := by
  have hla : -Real.pi ≤ a - l := by linarith [ha.1]
  have hua : a + l ≤ Real.pi := by linarith [ha.2]
  rw [edgeGapFn_def, robinSol_indicator_heatInterval_of_mem hα hla hua (by linarith) (by linarith),
    robinSol_indicator_heatInterval_of_le hα hl hla hua hla]
  ring

/-- Explicit linear formula for `edgeGapFn α x₀ l a` when `x₀ + l ≤ a`. -/
theorem edgeGapFn_of_ge {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) (hax : x₀ + l ≤ a) :
    edgeGapFn α x₀ l a =
      -l * robinParam α * (Real.pi + x₀) * a + l * (Real.pi + x₀) := by
  have hla : -Real.pi ≤ a - l := by linarith [ha.1]
  have hua : a + l ≤ Real.pi := by linarith [ha.2]
  have hle : x₀ ≤ a - l := by linarith
  rw [edgeGapFn_def, robinSol_indicator_heatInterval_of_le hα hl hla hua hle,
    robinSol_indicator_heatInterval_of_le hα hl hla hua hla]
  ring

/-- Universal three-piece formula for `edgeGapFn α x₀ l a` on `[-π + l, π - l]`. -/
theorem edgeGapFn_eq {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    edgeGapFn α x₀ l a =
      if a ≤ x₀ - l then
        l * (2 - (Real.pi + x₀) * robinParam α) * a + l * (Real.pi - x₀)
      else if a ≤ x₀ + l then
        -(1 / 2 : ℝ) * a ^ 2 +
          (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * a -
          (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2
      else
        -l * robinParam α * (Real.pi + x₀) * a + l * (Real.pi + x₀) := by
  split_ifs with h1 h2
  · exact edgeGapFn_of_le hα hl ha h1
  · exact edgeGapFn_of_mem hα hl ha (le_of_not_ge h1) h2
  · exact edgeGapFn_of_ge hα hl ha (le_of_not_ge h2)

/-- Strict ordering of the partition knots `-π + l < x₀ - l < x₀ + l < π - l` when
`-π + 2l < x₀ < π - 2l` and `0 < l`. -/
theorem edgeGap_knots_strictMono {x₀ l : ℝ} (hl : 0 < l)
    (hx₀ : x₀ ∈ Set.Ioo (-Real.pi + 2 * l) (Real.pi - 2 * l)) :
    -Real.pi + l < x₀ - l ∧ x₀ - l < x₀ + l ∧ x₀ + l < Real.pi - l :=
  ⟨by linarith [hx₀.1], by linarith, by linarith [hx₀.2]⟩

/-- Two-piece formula for `edgeGapFn α x₀ l a` when `-π ≤ x₀ ≤ min (-π + 2l) (π - 2l)`. -/
theorem edgeGapFn_eq_of_le_min {α x₀ l a : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) (min (-Real.pi + 2 * l) (Real.pi - 2 * l)))
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    edgeGapFn α x₀ l a =
      if a ≤ x₀ + l then
        -(1 / 2 : ℝ) * a ^ 2 +
          (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * a -
          (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2
      else
        -l * robinParam α * (Real.pi + x₀) * a + l * (Real.pi + x₀) := by
  have hle : x₀ - l ≤ a := by linarith [hx₀.2.trans (min_le_left _ _), ha.1]
  split_ifs with h2
  · exact edgeGapFn_of_mem hα hl.1.le ha hle h2
  · exact edgeGapFn_of_ge hα hl.1.le ha (le_of_not_ge h2)

/-- Two-piece formula for `edgeGapFn α x₀ l a` when `max (-π + 2l) (π - 2l) ≤ x₀ ≤ π`. -/
theorem edgeGapFn_eq_of_max_le {α x₀ l a : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Icc (max (-Real.pi + 2 * l) (Real.pi - 2 * l)) Real.pi)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    edgeGapFn α x₀ l a =
      if a ≤ x₀ - l then
        l * (2 - (Real.pi + x₀) * robinParam α) * a + l * (Real.pi - x₀)
      else
        -(1 / 2 : ℝ) * a ^ 2 +
          (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * a -
          (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2 := by
  have hle : a ≤ x₀ + l := by linarith [(le_max_right _ _).trans hx₀.1, ha.2]
  split_ifs with h1
  · exact edgeGapFn_of_le hα hl.1.le ha h1
  · exact edgeGapFn_of_mem hα hl.1.le ha (le_of_not_ge h1) hle

/-- Single quadratic formula for `edgeGapFn α x₀ l a` when `π - 2l ≤ x₀ ≤ -π + 2l`. -/
theorem edgeGapFn_eq_of_mem_Icc {α x₀ l a : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Icc (Real.pi - 2 * l) (-Real.pi + 2 * l))
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    edgeGapFn α x₀ l a =
      -(1 / 2 : ℝ) * a ^ 2 +
        (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * a -
        (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2 :=
  edgeGapFn_of_mem hα hl.1.le ha (by linarith [hx₀.2, ha.1]) (by linarith [hx₀.1, ha.2])

private noncomputable def edgeGapModel (α x₀ l a : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * a ^ 2 +
    (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * a -
    (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2 +
    (1 / 2 : ℝ) * (max 0 ((x₀ - l) - a)) ^ 2 +
    (1 / 2 : ℝ) * (max 0 (a - (x₀ + l))) ^ 2

private noncomputable def edgeGapDerivModel (α x₀ l a : ℝ) : ℝ :=
  -a + (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) -
    max 0 ((x₀ - l) - a) + max 0 (a - (x₀ + l))

private lemma edgeGapFn_eqOn_model {α x₀ l : ℝ} (hα : 0 < α) (hl : 0 ≤ l) :
    Set.EqOn (edgeGapFn α x₀ l) (edgeGapModel α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)) := by
  intro a ha
  rw [edgeGapFn_eq hα hl ha, edgeGapModel]
  split_ifs with h1 h2
  · have h2' : a - (x₀ + l) ≤ 0 := by linarith
    rw [max_eq_right (sub_nonneg.mpr h1), max_eq_left h2']
    ring
  · have h1' : (x₀ - l) - a ≤ 0 := by linarith
    have h2' : a - (x₀ + l) ≤ 0 := by linarith
    rw [max_eq_left h1', max_eq_left h2']
    ring
  · have h1' : (x₀ - l) - a ≤ 0 := by linarith
    have h2' : 0 ≤ a - (x₀ + l) := by linarith
    rw [max_eq_left h1', max_eq_right h2']
    ring

private lemma hasDerivAt_hinge_sq (c a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 (t - c)) ^ 2) (2 * max 0 (a - c)) a := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · have hev : (fun t : ℝ ↦ (max 0 (t - c)) ^ 2) =ᶠ[nhds a] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hac] with t ht
      rw [max_eq_left (sub_nonpos.mpr ht.le), sq, mul_zero]
    rw [max_eq_left (sub_nonpos.mpr hac.le), mul_zero]
    exact (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hnorm : Filter.Tendsto (fun t : ℝ ↦ |t - a|) (nhdsWithin a ({a}ᶜ : Set ℝ)) (nhds 0) := by
      have hc : ContinuousWithinAt (fun t : ℝ ↦ |t - a|) ({a}ᶜ : Set ℝ) a :=
        ((continuous_id.sub continuous_const).abs).continuousWithinAt
      simpa [sub_self, abs_zero] using hc.tendsto
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t - a ≠ 0 := sub_ne_zero.mpr ht
    rw [slope_def_field, sub_self, max_self, zero_pow two_ne_zero, sub_zero, Real.norm_eq_abs,
      abs_div]
    have hle : |max 0 (t - a) ^ 2| ≤ |t - a| ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h0 : 0 ≤ max 0 (t - a) := le_max_left _ _
      have h1 : max 0 (t - a) ≤ |t - a| := max_le (abs_nonneg _) (le_abs_self _)
      nlinarith
    have hpos : 0 < |t - a| := abs_pos.mpr hne
    calc
      |max 0 (t - a) ^ 2| / |t - a| ≤ |t - a| ^ 2 / |t - a| :=
        div_le_div_of_nonneg_right hle hpos.le
      _ = |t - a| := by field_simp [hpos.ne']
  · have hev : (fun t : ℝ ↦ (max 0 (t - c)) ^ 2) =ᶠ[nhds a] fun t ↦ (t - c) ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hca] with t ht
      rw [max_eq_right (sub_nonneg.mpr ht.le)]
    rw [max_eq_right (sub_nonneg.mpr hca.le)]
    have hmul : HasDerivAt (fun t : ℝ ↦ (t - c) * (t - c)) (1 * (a - c) + (a - c) * 1) a :=
      ((hasDerivAt_id a).sub_const c).mul ((hasDerivAt_id a).sub_const c)
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (a - c)) a := by
      convert hmul using 1
      · ext t; ring
      · ring
    exact hsq.congr_of_eventuallyEq hev

private lemma hasDerivAt_edgeGapModel (α x₀ l a : ℝ) :
    HasDerivAt (edgeGapModel α x₀ l) (edgeGapDerivModel α x₀ l a) a := by
  let B : ℝ := x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)
  let C : ℝ := -(1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2
  have hsq : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (t * t)) (-(1 / 2 : ℝ) * (1 * a + a * 1)) a :=
    ((hasDerivAt_id a).mul (hasDerivAt_id a)).const_mul (-(1 / 2 : ℝ))
  have hlin : HasDerivAt (fun t : ℝ ↦ B * t) (B * 1) a :=
    (hasDerivAt_id a).const_mul B
  have hpoly : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2 + B * t + C) (-a + B) a := by
    convert (hsq.add hlin).add_const C using 1
    · ext t; simp only [Pi.add_apply]; ring
    · ring
  have hneg_comp : HasDerivAt (fun t : ℝ ↦ (max 0 ((-t) - (-(x₀ - l)))) ^ 2)
      ((2 * max 0 ((-a) - (-(x₀ - l)))) * (-1)) a :=
    (hasDerivAt_hinge_sq (-(x₀ - l)) (-a)).comp a (hasDerivAt_neg a)
  have hleft : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 ((x₀ - l) - t)) ^ 2)
      (-max 0 ((x₀ - l) - a)) a := by
    convert hneg_comp.const_mul (1 / 2 : ℝ) using 1
    · ext t; ring_nf
    · rw [show (-a) - (-(x₀ - l)) = (x₀ - l) - a by ring]; ring
  have hright : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (t - (x₀ + l))) ^ 2)
      (max 0 (a - (x₀ + l))) a := by
    convert (hasDerivAt_hinge_sq (x₀ + l) a).const_mul (1 / 2 : ℝ) using 1
    ring
  convert (hpoly.add hleft).add hright using 1
  · ext t; simp only [Pi.add_apply, edgeGapModel, B, C]; ring
  · simp only [edgeGapDerivModel, B]; ring

/-- Continuity of `edgeGapFn α x₀ l` on `[-π + l, π - l]`. -/
theorem continuousOn_edgeGapFn {α x₀ l : ℝ} (hα : 0 < α) (hl : 0 ≤ l) :
    ContinuousOn (edgeGapFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)) := by
  have hcont : Continuous (fun a ↦ -(1 / 2 : ℝ) * a ^ 2 +
      (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * a -
      (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2 +
      (1 / 2 : ℝ) * (max 0 ((x₀ - l) - a)) ^ 2 +
      (1 / 2 : ℝ) * (max 0 (a - (x₀ + l))) ^ 2) := by
    fun_prop
  exact hcont.continuousOn.congr (edgeGapFn_eqOn_model hα hl)

/-- Differentiability within `[-π + l, π - l]` of `edgeGapFn α x₀ l` at every point
`a ∈ [-π + l, π - l]`. -/
theorem edgeGapFn_hasDerivWithinAt {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    HasDerivWithinAt (edgeGapFn α x₀ l)
      (-a + (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) -
        max 0 ((x₀ - l) - a) + max 0 (a - (x₀ + l)))
      (Set.Icc (-Real.pi + l) (Real.pi - l)) a :=
  (hasDerivAt_edgeGapModel α x₀ l a).hasDerivWithinAt.congr
    (edgeGapFn_eqOn_model hα hl) (edgeGapFn_eqOn_model hα hl ha)

/-- Interior differentiability of `edgeGapFn α x₀ l` on `(-π + l, π - l)`. -/
theorem edgeGapFn_hasDerivAt_of_mem_Ioo {α x₀ l a : ℝ} (hα : 0 < α) (hl : 0 ≤ l)
    (ha : a ∈ Set.Ioo (-Real.pi + l) (Real.pi - l)) :
    HasDerivAt (edgeGapFn α x₀ l)
      (-a + (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) -
        max 0 ((x₀ - l) - a) + max 0 (a - (x₀ + l))) a :=
  (hasDerivAt_edgeGapModel α x₀ l a).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ha.1 ha.2) fun _ ht ↦
      edgeGapFn_eqOn_model hα hl ht)

/-- Right-endpoint derivative of `edgeGapFn α x₀ l` within `[-π + l, π - l]` at `a = π - l` when
`π - 2l ≤ x₀ ≤ π`. -/
theorem edgeGapFn_hasDerivWithinAt_right {α x₀ l : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hx₀ : x₀ ∈ Set.Icc (Real.pi - 2 * l) Real.pi) :
    HasDerivWithinAt (edgeGapFn α x₀ l)
      (-Real.pi + 2 * l + x₀ - l * (Real.pi + x₀) * robinParam α)
      (Set.Icc (-Real.pi + l) (Real.pi - l)) (Real.pi - l) := by
  have ha : Real.pi - l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := ⟨by linarith [hl.2], le_rfl⟩
  have h1 : (x₀ - l) - (Real.pi - l) ≤ 0 := by linarith [hx₀.2]
  have h2 : (Real.pi - l) - (x₀ + l) ≤ 0 := by linarith [hx₀.1]
  have hd := edgeGapFn_hasDerivWithinAt (x₀ := x₀) hα hl.1.le ha
  rw [max_eq_left h1, max_eq_left h2] at hd
  convert hd using 1
  ring

/-! ### Critical Robin parameter -/

/-- Critical Robin parameter `α_e = (-π + 2l + x₀) / ((π - l)(π - x₀))` for `x₀ > π - 2l`,
extended by `0` for `x₀ ≤ π - 2l`. -/
noncomputable def edgeGapAlphaCrit (x₀ l : ℝ) : ℝ :=
  if Real.pi - 2 * l < x₀ then (-Real.pi + 2 * l + x₀) / ((Real.pi - l) * (Real.pi - x₀)) else 0

/-- Definitional unfolding of `edgeGapAlphaCrit`. -/
theorem edgeGapAlphaCrit_def (x₀ l : ℝ) :
    edgeGapAlphaCrit x₀ l =
      if Real.pi - 2 * l < x₀ then
        (-Real.pi + 2 * l + x₀) / ((Real.pi - l) * (Real.pi - x₀))
      else 0 := rfl

/-- Nonnegativity of `edgeGapAlphaCrit x₀ l` when `l < π` and `x₀ < π`. -/
theorem edgeGapAlphaCrit_nonneg {x₀ l : ℝ} (hl : l < Real.pi) (hx₀ : x₀ < Real.pi) :
    0 ≤ edgeGapAlphaCrit x₀ l := by
  rw [edgeGapAlphaCrit_def]
  split_ifs with h
  · have hnum : 0 < -Real.pi + 2 * l + x₀ := by linarith
    have hden : 0 < (Real.pi - l) * (Real.pi - x₀) :=
      mul_pos (sub_pos.mpr hl) (sub_pos.mpr hx₀)
    exact (div_pos hnum hden).le
  · exact le_rfl

/-- Vanishing of `edgeGapAlphaCrit x₀ l` when `x₀ ≤ π - 2l`. -/
theorem edgeGapAlphaCrit_eq_zero_of_le {x₀ l : ℝ} (h : x₀ ≤ Real.pi - 2 * l) :
    edgeGapAlphaCrit x₀ l = 0 := by
  rw [edgeGapAlphaCrit_def]
  split_ifs with hgt
  · exfalso; exact (not_lt.mpr h) hgt
  · rfl

/-- Characterization of `edgeGapAlphaCrit x₀ l < α` for `0 < α`, `l ∈ (0, π)`, and
`x₀ ∈ [-π, π)`. -/
theorem edgeGapAlphaCrit_lt_iff {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico (-Real.pi) Real.pi) :
    edgeGapAlphaCrit x₀ l < α ↔
      x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l := by
  have hden1 : 0 < 1 + α * Real.pi := by positivity
  have hden2 : 0 < (Real.pi - l) * (Real.pi - x₀) :=
    mul_pos (sub_pos.mpr hl.2) (sub_pos.mpr hx₀.2)
  have hkey :
      x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l ↔
        (-Real.pi + 2 * l + x₀) / ((Real.pi - l) * (Real.pi - x₀)) < α := by
    rw [robinParam_def, show x₀ + l - l * (α / (1 + α * Real.pi)) * (Real.pi + x₀) < Real.pi - l ↔
        -Real.pi + 2 * l + x₀ < l * (Real.pi + x₀) * α / (1 + α * Real.pi) by
      constructor <;> intro h <;> linarith [show l * (α / (1 + α * Real.pi)) * (Real.pi + x₀) =
        l * (Real.pi + x₀) * α / (1 + α * Real.pi) by ring],
      lt_div_iff₀ hden1, div_lt_iff₀ hden2]
    have hid : (-Real.pi + 2 * l + x₀) * (1 + α * Real.pi) - l * (Real.pi + x₀) * α =
        (-Real.pi + 2 * l + x₀) - α * ((Real.pi - l) * (Real.pi - x₀)) := by ring
    constructor <;> intro h <;> linarith
  rw [hkey, edgeGapAlphaCrit_def]
  split_ifs with hlt
  · rfl
  · have hle : -Real.pi + 2 * l + x₀ ≤ 0 := by linarith
    have hpos : 0 < α := hα
    have hdiv : (-Real.pi + 2 * l + x₀) / ((Real.pi - l) * (Real.pi - x₀)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hden2.le
    exact iff_of_true hpos (hdiv.trans_lt hpos)

/-- Characterization of `α ≤ edgeGapAlphaCrit x₀ l` for `0 < α`, `l ∈ (0, π)`, and
`x₀ ∈ [-π, π)`. -/
theorem edgeGapAlphaCrit_le_iff {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico (-Real.pi) Real.pi) :
    α ≤ edgeGapAlphaCrit x₀ l ↔
      Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) := by
  simpa only [not_lt] using (edgeGapAlphaCrit_lt_iff hα hl hx₀).not

/-! ### Optimal interval center -/

/-- Optimal heating interval center `a_e = min (x₀ + l - l c_α (π + x₀)) (π - l)`. -/
noncomputable def edgeGapCenter (α x₀ l : ℝ) : ℝ :=
  min (x₀ + l - l * robinParam α * (Real.pi + x₀)) (Real.pi - l)

/-- Definitional unfolding of `edgeGapCenter`. -/
theorem edgeGapCenter_def (α x₀ l : ℝ) :
    edgeGapCenter α x₀ l =
      min (x₀ + l - l * robinParam α * (Real.pi + x₀)) (Real.pi - l) := rfl

/-- Characterization of `edgeGapCenter α x₀ l < π - l`. -/
theorem edgeGapCenter_lt_pi_sub_iff (α x₀ l : ℝ) :
    edgeGapCenter α x₀ l < Real.pi - l ↔
      x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l := by
  simp [edgeGapCenter_def]

/-- Characterization of `edgeGapCenter α x₀ l = π - l`. -/
theorem edgeGapCenter_eq_pi_sub_iff (α x₀ l : ℝ) :
    edgeGapCenter α x₀ l = Real.pi - l ↔
      Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) := by
  simp [edgeGapCenter_def]

private lemma pi_sub_le_cand_iff {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico (-Real.pi) Real.pi) :
    Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) ↔
      Real.pi - 2 * l < x₀ ∧ α ≤ edgeGapAlphaCrit x₀ l := by
  constructor
  · intro hle
    have hαe : α ≤ edgeGapAlphaCrit x₀ l := (edgeGapAlphaCrit_le_iff hα hl hx₀).mpr hle
    have hgt : Real.pi - 2 * l < x₀ := by
      by_contra hnot
      have hzero := edgeGapAlphaCrit_eq_zero_of_le (not_lt.mp hnot)
      linarith
    exact ⟨hgt, hαe⟩
  · intro hcond
    exact (edgeGapAlphaCrit_le_iff hα hl hx₀).mp hcond.2

/-- Equivalence between `edgeGapCenter` and the explicit case split in terms of `α_e` on
`x₀ ∈ [-π, π)`. -/
theorem edgeGapCenter_eq_case_split {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico (-Real.pi) Real.pi) :
    edgeGapCenter α x₀ l =
      if Real.pi - 2 * l < x₀ ∧ α ≤ edgeGapAlphaCrit x₀ l then Real.pi - l
      else x₀ + l - l * robinParam α * (Real.pi + x₀) := by
  have hiff := pi_sub_le_cand_iff hα hl hx₀
  by_cases hcond : Real.pi - 2 * l < x₀ ∧ α ≤ edgeGapAlphaCrit x₀ l
  · rw [(edgeGapCenter_eq_pi_sub_iff α x₀ l).mpr (hiff.mpr hcond)]
    split_ifs
    rfl
  · rw [edgeGapCenter_def, min_eq_left]
    · split_ifs
      rfl
    · by_contra hlt
      exact hcond (hiff.mp (by linarith))

/-- Value of `edgeGapCenter` at the right endpoint `x₀ = π`. -/
theorem edgeGapCenter_pi {α l : ℝ} (hα : 0 < α) (hl : 0 ≤ l) :
    edgeGapCenter α Real.pi l = Real.pi - l := by
  rw [edgeGapCenter_eq_pi_sub_iff]
  have hpi : 0 < 1 - Real.pi * robinParam α := one_sub_pi_mul_robinParam_pos hα
  have hnonneg : 0 ≤ 2 * l * (1 - Real.pi * robinParam α) := by positivity
  linarith [show Real.pi + l - l * robinParam α * (Real.pi + Real.pi) - (Real.pi - l) =
    2 * l * (1 - Real.pi * robinParam α) by ring]

/-- Value of `edgeGapCenter` at the left endpoint `x₀ = -π` for `l ≤ π`. -/
theorem edgeGapCenter_neg_pi (α : ℝ) {l : ℝ} (hl : l ≤ Real.pi) :
    edgeGapCenter α (-Real.pi) l = -Real.pi + l := by
  rw [edgeGapCenter_def]
  have heq : -Real.pi + l - l * robinParam α * (Real.pi + -Real.pi) = -Real.pi + l := by ring
  rw [heq, min_eq_left (by linarith)]

private lemma neg_pi_add_le_edgeGapCenter_cand {α x₀ l : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hx₀ : -Real.pi ≤ x₀) :
    -Real.pi + l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hlc : l * robinParam α < 1 := by
    nlinarith [hl.2, pi_mul_robinParam_lt_one hα]
  have hprod : 0 ≤ (Real.pi + x₀) * (1 - l * robinParam α) := by
    exact mul_nonneg (by linarith) (by linarith)
  linarith [show x₀ + l - l * robinParam α * (Real.pi + x₀) - (-Real.pi + l) =
    (Real.pi + x₀) * (1 - l * robinParam α) by ring]

/-- Admissibility `edgeGapCenter α x₀ l ∈ [-π + l, π - l]` for `x₀ ∈ [-π, π]`, `l ∈ (0, π)`,
and `0 < α`. -/
theorem edgeGapCenter_mem_Icc {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    edgeGapCenter α x₀ l ∈ Set.Icc (-Real.pi + l) (Real.pi - l) := by
  rw [edgeGapCenter_def]
  refine ⟨le_min (neg_pi_add_le_edgeGapCenter_cand hα hl hx₀.1) (by linarith [hl.2]),
    min_le_right _ _⟩

/-- Strict lower bound `-π + l < edgeGapCenter α x₀ l` whenever `x₀ ∈ (-π, π]`, `l ∈ (0, π)`,
and `0 < α`. -/
theorem neg_pi_add_lt_edgeGapCenter {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    -Real.pi + l < edgeGapCenter α x₀ l := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hlc : l * robinParam α < 1 := by
    nlinarith [hl.2, pi_mul_robinParam_lt_one hα]
  have hpos : 0 < (Real.pi + x₀) * (1 - l * robinParam α) :=
    mul_pos (by linarith [hx₀.1]) (by linarith)
  have h1 : -Real.pi + l < x₀ + l - l * robinParam α * (Real.pi + x₀) := by
    linarith [show x₀ + l - l * robinParam α * (Real.pi + x₀) - (-Real.pi + l) =
      (Real.pi + x₀) * (1 - l * robinParam α) by ring]
  rw [edgeGapCenter_def]
  exact lt_min h1 (by linarith [hl.2])

/-! ### Maximal edge gap -/

/-- Repaired maximal edge temperature gap `τ_α(x₀, l)`. -/
noncomputable def maxEdgeGap (α x₀ l : ℝ) : ℝ :=
  if Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) then
    -(1 / 2 : ℝ) * x₀ ^ 2 - (1 / 2 : ℝ) * Real.pi ^ 2 + 2 * Real.pi * l - l ^ 2 +
      (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * (Real.pi - l)
  else
    (1 / 2 : ℝ) * (x₀ + l - l * robinParam α * (Real.pi + x₀)) ^ 2 -
      (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2

/-- Definitional unfolding of `maxEdgeGap`. -/
theorem maxEdgeGap_def (α x₀ l : ℝ) :
    maxEdgeGap α x₀ l =
      if Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) then
        -(1 / 2 : ℝ) * x₀ ^ 2 - (1 / 2 : ℝ) * Real.pi ^ 2 + 2 * Real.pi * l - l ^ 2 +
          (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * (Real.pi - l)
      else
        (1 / 2 : ℝ) * (x₀ + l - l * robinParam α * (Real.pi + x₀)) ^ 2 -
          (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2 := rfl

/-- Vanishing of `maxEdgeGap` at the left endpoint `x₀ = -π` for `l ≤ π`. -/
theorem maxEdgeGap_neg_pi (α : ℝ) {l : ℝ} (hl : l ≤ Real.pi) :
    maxEdgeGap α (-Real.pi) l = 0 := by
  rw [maxEdgeGap_def]
  have heq : -Real.pi + l - l * robinParam α * (Real.pi + -Real.pi) = -Real.pi + l := by ring
  rw [heq]
  split_ifs with h
  · have hpi : l = Real.pi := by linarith
    subst hpi
    ring
  · ring

/-- Explicit formula for `maxEdgeGap` at the right endpoint `x₀ = π`. -/
theorem maxEdgeGap_pi {α l : ℝ} (hα : 0 < α) (hl : 0 ≤ l) :
    maxEdgeGap α Real.pi l = 2 * l * (Real.pi - l) * (1 - Real.pi * robinParam α) := by
  have hpi : 0 < 1 - Real.pi * robinParam α := one_sub_pi_mul_robinParam_pos hα
  have hle : Real.pi - l ≤ Real.pi + l - l * robinParam α * (Real.pi + Real.pi) := by
    have hnonneg : 0 ≤ 2 * l * (1 - Real.pi * robinParam α) := by positivity
    linarith [show Real.pi + l - l * robinParam α * (Real.pi + Real.pi) - (Real.pi - l) =
      2 * l * (1 - Real.pi * robinParam α) by ring]
  rw [maxEdgeGap_def]
  split_ifs
  ring

/-- Equivalence between `maxEdgeGap` and the repaired case split in terms of `α_e` on
`x₀ ∈ [-π, π)`. -/
theorem maxEdgeGap_eq_case_split {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ico (-Real.pi) Real.pi) :
    maxEdgeGap α x₀ l =
      if Real.pi - 2 * l < x₀ ∧ α ≤ edgeGapAlphaCrit x₀ l then
        -(1 / 2 : ℝ) * x₀ ^ 2 - (1 / 2 : ℝ) * Real.pi ^ 2 + 2 * Real.pi * l - l ^ 2 +
          (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) * (Real.pi - l)
      else
        (1 / 2 : ℝ) * (x₀ + l - l * robinParam α * (Real.pi + x₀)) ^ 2 -
          (1 / 2 : ℝ) * x₀ ^ 2 + Real.pi * l - l ^ 2 / 2 := by
  simp only [maxEdgeGap_def, pi_sub_le_cand_iff hα hl hx₀]

/-- Evaluation of `edgeGapFn` at `edgeGapCenter` equals `maxEdgeGap` on `x₀ ∈ [-π, π]`. -/
theorem edgeGapFn_edgeGapCenter_eq_maxEdgeGap {α x₀ l : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    edgeGapFn α x₀ l (edgeGapCenter α x₀ l) = maxEdgeGap α x₀ l := by
  let a₀ : ℝ := x₀ + l - l * robinParam α * (Real.pi + x₀)
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpc : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have hmem := edgeGapCenter_mem_Icc hα hl hx₀
  have ha₀_lb : x₀ - l < a₀ := by
    have hprod : 0 < l * (2 - (Real.pi + x₀) * robinParam α) := by
      refine mul_pos hl.1 ?_
      have hle : (Real.pi + x₀) * robinParam α ≤ 2 * Real.pi * robinParam α :=
        mul_le_mul_of_nonneg_right (by linarith [hx₀.2]) hc.le
      linarith
    linarith [show a₀ - (x₀ - l) = l * (2 - (Real.pi + x₀) * robinParam α) by dsimp [a₀]; ring]
  have ha₀_ub : a₀ ≤ x₀ + l := by
    have hnonneg : 0 ≤ l * robinParam α * (Real.pi + x₀) :=
      mul_nonneg (mul_nonneg hl.1.le hc.le) (by linarith [hx₀.1])
    dsimp [a₀]; linarith
  rw [maxEdgeGap_def]
  change edgeGapFn α x₀ l (edgeGapCenter α x₀ l) =
    if Real.pi - l ≤ a₀ then _ else _
  split_ifs with hle
  · have hcen : edgeGapCenter α x₀ l = Real.pi - l := (edgeGapCenter_eq_pi_sub_iff _ _ _).mpr hle
    have hx1 : x₀ - l ≤ Real.pi - l := by linarith [hx₀.2]
    have hx2 : Real.pi - l ≤ x₀ + l := hle.trans ha₀_ub
    rw [hcen] at hmem ⊢
    rw [edgeGapFn_of_mem hα hl.1.le hmem hx1 hx2]
    ring
  · have hcen : edgeGapCenter α x₀ l = a₀ := min_eq_left (le_of_not_ge hle)
    rw [hcen] at hmem ⊢
    rw [edgeGapFn_of_mem hα hl.1.le hmem ha₀_lb.le ha₀_ub]
    dsimp [a₀]; ring

/-! ### Monotonicity and global maximization -/

private lemma edgeGapDerivModel_pos_of_lt {α x₀ l a : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (ha : a < x₀ + l - l * robinParam α * (Real.pi + x₀)) :
    0 < edgeGapDerivModel α x₀ l a := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpc : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have hax_ub : a < x₀ + l := by
    have hpos : 0 < l * robinParam α * (Real.pi + x₀) :=
      mul_pos (mul_pos hl.1 hc) (by linarith [hx₀.1])
    linarith
  rw [edgeGapDerivModel, max_eq_left (sub_nonpos.mpr hax_ub.le), add_zero]
  by_cases hleft : a ≤ x₀ - l
  · rw [max_eq_right (sub_nonneg.mpr hleft)]
    have hprod : 0 < l * (2 - (Real.pi + x₀) * robinParam α) := by
      refine mul_pos hl.1 ?_
      have hle : (Real.pi + x₀) * robinParam α ≤ 2 * Real.pi * robinParam α :=
        mul_le_mul_of_nonneg_right (by linarith [hx₀.2]) hc.le
      linarith
    linarith [show -a + (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) -
      ((x₀ - l) - a) = l * (2 - (Real.pi + x₀) * robinParam α) by ring]
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hleft)), sub_zero]
    linarith [show -a + (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) =
      (x₀ + l - l * robinParam α * (Real.pi + x₀)) - a by ring]

private lemma edgeGapDerivModel_neg_of_gt {α x₀ l a : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (ha : x₀ + l - l * robinParam α * (Real.pi + x₀) < a) :
    edgeGapDerivModel α x₀ l a < 0 := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpc : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have ha₀_lb : x₀ - l < x₀ + l - l * robinParam α * (Real.pi + x₀) := by
    have hprod : 0 < l * (2 - (Real.pi + x₀) * robinParam α) := by
      refine mul_pos hl.1 ?_
      have hle : (Real.pi + x₀) * robinParam α ≤ 2 * Real.pi * robinParam α :=
        mul_le_mul_of_nonneg_right (by linarith [hx₀.2]) hc.le
      linarith
    linarith [show (x₀ + l - l * robinParam α * (Real.pi + x₀)) - (x₀ - l) =
      l * (2 - (Real.pi + x₀) * robinParam α) by ring]
  have hleft : (x₀ - l) - a ≤ 0 := by linarith
  rw [edgeGapDerivModel, max_eq_left hleft, sub_zero]
  by_cases hright : a ≤ x₀ + l
  · rw [max_eq_left (sub_nonpos.mpr hright), add_zero]
    linarith [show -a + (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) =
      (x₀ + l - l * robinParam α * (Real.pi + x₀)) - a by ring]
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hright))]
    have hpos : 0 < l * robinParam α * (Real.pi + x₀) :=
      mul_pos (mul_pos hl.1 hc) (by linarith [hx₀.1])
    linarith [show -a + (x₀ * (1 - l * robinParam α) + l * (1 - Real.pi * robinParam α)) +
      (a - (x₀ + l)) = -(l * robinParam α * (Real.pi + x₀)) by ring]

/-- Strict monotonicity of `edgeGapFn α x₀ l` on `[-π + l, a_e]` for `x₀ ∈ (-π, π]`,
`l ∈ (0, π)`, and `0 < α`. -/
theorem strictMonoOn_edgeGapFn_left {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    StrictMonoOn (edgeGapFn α x₀ l) (Set.Icc (-Real.pi + l) (edgeGapCenter α x₀ l)) := by
  have hsub : Set.Icc (-Real.pi + l) (edgeGapCenter α x₀ l) ⊆
      Set.Icc (-Real.pi + l) (Real.pi - l) :=
    Set.Icc_subset_Icc_right (by rw [edgeGapCenter_def]; exact min_le_right _ _)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    ((continuousOn_edgeGapFn hα hl.1.le).mono hsub) (f' := edgeGapDerivModel α x₀ l) ?_ ?_
  · intro a ha
    rw [interior_Icc] at ha
    have ha_Ioo : a ∈ Set.Ioo (-Real.pi + l) (Real.pi - l) :=
      ⟨ha.1, ha.2.trans_le (by rw [edgeGapCenter_def]; exact min_le_right _ _)⟩
    exact (edgeGapFn_hasDerivAt_of_mem_Ioo hα hl.1.le ha_Ioo).hasDerivWithinAt
  · intro a ha
    rw [interior_Icc] at ha
    have hlt : a < x₀ + l - l * robinParam α * (Real.pi + x₀) :=
      ha.2.trans_le (by rw [edgeGapCenter_def]; exact min_le_left _ _)
    exact edgeGapDerivModel_pos_of_lt hα hl hx₀ hlt

/-- Strict antitonicity of `edgeGapFn α x₀ l` on `[a_e, π - l]` when `x₀ ∈ (-π, π]`,
`l ∈ (0, π)`, `0 < α`, and `x₀ + l - l * c_α * (π + x₀) < π - l`. -/
theorem strictAntiOn_edgeGapFn_right {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hlt : x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l) :
    StrictAntiOn (edgeGapFn α x₀ l) (Set.Icc (edgeGapCenter α x₀ l) (Real.pi - l)) := by
  have hcen : edgeGapCenter α x₀ l = x₀ + l - l * robinParam α * (Real.pi + x₀) := by
    rw [edgeGapCenter_def, min_eq_left hlt.le]
  have hgt_neg : -Real.pi + l < edgeGapCenter α x₀ l := neg_pi_add_lt_edgeGapCenter hα hl hx₀
  have hsub : Set.Icc (edgeGapCenter α x₀ l) (Real.pi - l) ⊆
      Set.Icc (-Real.pi + l) (Real.pi - l) :=
    Set.Icc_subset_Icc_left hgt_neg.le
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    ((continuousOn_edgeGapFn hα hl.1.le).mono hsub) (f' := edgeGapDerivModel α x₀ l) ?_ ?_
  · intro a ha
    rw [interior_Icc] at ha
    have ha_Ioo : a ∈ Set.Ioo (-Real.pi + l) (Real.pi - l) := ⟨hgt_neg.trans ha.1, ha.2⟩
    exact (edgeGapFn_hasDerivAt_of_mem_Ioo hα hl.1.le ha_Ioo).hasDerivWithinAt
  · intro a ha
    rw [interior_Icc] at ha
    exact edgeGapDerivModel_neg_of_gt hα hl hx₀ (hcen ▸ ha.1)

/-- Strict monotonicity of `edgeGapFn α x₀ l` on all of `[-π + l, π - l]` when `x₀ ∈ (-π, π]`,
`l ∈ (0, π)`, `0 < α`, and `π - l ≤ x₀ + l - l * c_α * (π + x₀)`. -/
theorem strictMonoOn_edgeGapFn_of_le {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hle : Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀)) :
    StrictMonoOn (edgeGapFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l)) := by
  rw [← (edgeGapCenter_eq_pi_sub_iff α x₀ l).mpr hle]
  exact strictMonoOn_edgeGapFn_left hα hl hx₀

/-- Global upper bound `edgeGapFn α x₀ l a ≤ maxEdgeGap α x₀ l` for `x₀ ∈ [-π, π]`,
`l ∈ (0, π)`, `0 < α`, and `a ∈ [-π + l, π - l]`. -/
theorem edgeGapFn_le_maxEdgeGap {α x₀ l a : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    edgeGapFn α x₀ l a ≤ maxEdgeGap α x₀ l := by
  rcases eq_or_lt_of_le hx₀.1 with rfl | hgt
  · rw [edgeGapFn_neg_pi, maxEdgeGap_neg_pi α hl.2.le]
  · have hx₀_Ioc : x₀ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hgt, hx₀.2⟩
    have hcen_mem := edgeGapCenter_mem_Icc hα hl hx₀
    rw [← edgeGapFn_edgeGapCenter_eq_maxEdgeGap hα hl hx₀]
    by_cases hlt : x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l
    · rcases le_total a (edgeGapCenter α x₀ l) with h | h
      · exact (strictMonoOn_edgeGapFn_left hα hl hx₀_Ioc).monotoneOn
          ⟨ha.1, h⟩ ⟨hcen_mem.1, le_rfl⟩ h
      · exact (strictAntiOn_edgeGapFn_right hα hl hx₀_Ioc hlt).antitoneOn
          ⟨le_rfl, hcen_mem.2⟩ ⟨h, ha.2⟩ h
    · have hle : Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) := le_of_not_gt hlt
      have hcen : edgeGapCenter α x₀ l = Real.pi - l :=
        (edgeGapCenter_eq_pi_sub_iff α x₀ l).mpr hle
      rw [hcen]
      exact (strictMonoOn_edgeGapFn_of_le hα hl hx₀_Ioc hle).monotoneOn ha
        ⟨by linarith [hl.2], le_rfl⟩ ha.2

/-- Strict inequality `edgeGapFn α x₀ l a < maxEdgeGap α x₀ l` whenever `a ≠ edgeGapCenter α x₀ l`,
for `x₀ ∈ (-π, π]`, `l ∈ (0, π)`, `0 < α`, and `a ∈ [-π + l, π - l]`. -/
theorem edgeGapFn_lt_maxEdgeGap_of_ne {α x₀ l a : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) (hne : a ≠ edgeGapCenter α x₀ l) :
    edgeGapFn α x₀ l a < maxEdgeGap α x₀ l := by
  have hx₀_Icc : x₀ ∈ Set.Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self hx₀
  have hcen_mem := edgeGapCenter_mem_Icc hα hl hx₀_Icc
  rw [← edgeGapFn_edgeGapCenter_eq_maxEdgeGap hα hl hx₀_Icc]
  by_cases hlt : x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l
  · rcases lt_or_gt_of_ne hne with h | h
    · exact strictMonoOn_edgeGapFn_left hα hl hx₀ ⟨ha.1, h.le⟩ ⟨hcen_mem.1, le_rfl⟩ h
    · exact strictAntiOn_edgeGapFn_right hα hl hx₀ hlt ⟨le_rfl, hcen_mem.2⟩ ⟨h.le, ha.2⟩ h
  · have hle : Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) := le_of_not_gt hlt
    have hcen : edgeGapCenter α x₀ l = Real.pi - l :=
      (edgeGapCenter_eq_pi_sub_iff α x₀ l).mpr hle
    have hlt_pi : a < Real.pi - l := lt_of_le_of_ne ha.2 (hcen ▸ hne)
    rw [hcen]
    exact strictMonoOn_edgeGapFn_of_le hα hl hx₀ hle ha ⟨by linarith [hl.2], le_rfl⟩ hlt_pi

/-- Unique maximizer characterization `edgeGapFn α x₀ l a = maxEdgeGap α x₀ l ↔ a = a_e` for
`x₀ ∈ (-π, π]`, `l ∈ (0, π)`, `0 < α`, and `a ∈ [-π + l, π - l]`. -/
theorem edgeGapFn_eq_maxEdgeGap_iff {α x₀ l a : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    edgeGapFn α x₀ l a = maxEdgeGap α x₀ l ↔ a = edgeGapCenter α x₀ l := by
  constructor
  · intro heq
    by_contra hne
    exact (edgeGapFn_lt_maxEdgeGap_of_ne hα hl hx₀ ha hne).ne heq
  · rintro rfl
    exact edgeGapFn_edgeGapCenter_eq_maxEdgeGap hα hl (Ioc_subset_Icc_self hx₀)

/-- `edgeGapCenter α x₀ l` maximizes `edgeGapFn α x₀ l` over `[-π + l, π - l]`. -/
theorem isMaxOn_edgeGapFn {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    IsMaxOn (edgeGapFn α x₀ l) (Set.Icc (-Real.pi + l) (Real.pi - l))
      (edgeGapCenter α x₀ l) := by
  intro a ha
  rw [edgeGapFn_edgeGapCenter_eq_maxEdgeGap hα hl hx₀]
  exact edgeGapFn_le_maxEdgeGap hα hl hx₀ ha

/-! ### Bathtub threshold identities for Green's function differences -/

/-- Strict containment bound `edgeGapCenter α x₀ l - l < x₀` for `x₀ ∈ (-π, π]`, `l ∈ (0, π)`,
and `0 < α`. -/
theorem edgeGapCenter_sub_lt {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    edgeGapCenter α x₀ l - l < x₀ := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpos : 0 < l * robinParam α * (Real.pi + x₀) :=
    mul_pos (mul_pos hl.1 hc) (by linarith [hx₀.1])
  have hle : edgeGapCenter α x₀ l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) := by
    rw [edgeGapCenter_def]
    exact min_le_left _ _
  linarith

/-- Non-strict containment bound `x₀ ≤ edgeGapCenter α x₀ l + l` for `x₀ ∈ (-π, π]`,
`l ∈ (0, π)`, and `0 < α`. -/
theorem le_edgeGapCenter_add {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    x₀ ≤ edgeGapCenter α x₀ l + l := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpc : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have hprod : 0 < l * (2 - (Real.pi + x₀) * robinParam α) := by
    refine mul_pos hl.1 ?_
    have hle : (Real.pi + x₀) * robinParam α ≤ 2 * Real.pi * robinParam α :=
      mul_le_mul_of_nonneg_right (by linarith [hx₀.2]) hc.le
    linarith
  have hlt1 : x₀ < x₀ + l - l * robinParam α * (Real.pi + x₀) + l := by
    linarith [show x₀ + l - l * robinParam α * (Real.pi + x₀) + l - x₀ =
      l * (2 - (Real.pi + x₀) * robinParam α) by ring]
  rw [edgeGapCenter_def]
  have hmin : x₀ - l ≤ min (x₀ + l - l * robinParam α * (Real.pi + x₀)) (Real.pi - l) :=
    le_min (by linarith) (by linarith [hx₀.2])
  linarith

/-- Strict containment bound `x₀ < edgeGapCenter α x₀ l + l` when `x₀ < π`. -/
theorem lt_edgeGapCenter_add_of_lt_pi {α x₀ l : ℝ} (hα : 0 < α) (hl : 0 < l)
    (hlt : x₀ < Real.pi) :
    x₀ < edgeGapCenter α x₀ l + l := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpc : Real.pi * robinParam α < 1 := pi_mul_robinParam_lt_one hα
  have hprod : 0 < l * (2 - (Real.pi + x₀) * robinParam α) := by
    refine mul_pos hl ?_
    have hle : (Real.pi + x₀) * robinParam α ≤ 2 * Real.pi * robinParam α :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith
  have hlt1 : x₀ < x₀ + l - l * robinParam α * (Real.pi + x₀) + l := by
    linarith [show x₀ + l - l * robinParam α * (Real.pi + x₀) + l - x₀ =
      l * (2 - (Real.pi + x₀) * robinParam α) by ring]
  rw [edgeGapCenter_def]
  have hmin : x₀ - l < min (x₀ + l - l * robinParam α * (Real.pi + x₀)) (Real.pi - l) :=
    lt_min (by linarith) (by linarith)
  linarith

/-- Strict containment bound `x₀ < edgeGapCenter α x₀ l + l` when `edgeGapCenter α x₀ l < π - l`.
-/
theorem lt_edgeGapCenter_add_of_center_lt {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) (hlt : edgeGapCenter α x₀ l < Real.pi - l) :
    x₀ < edgeGapCenter α x₀ l + l := by
  have hle : x₀ ≤ edgeGapCenter α x₀ l + l := le_edgeGapCenter_add hα hl hx₀
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hlt1 := lt_edgeGapCenter_add_of_lt_pi hα hl.1 (by linarith [hlt, heq])
  linarith

private lemma robinGreen_sub_diff_of_mem {α x₀ l a : ℝ} (hα : 0 < α)
    (h1 : -Real.pi ≤ a - l) (h2 : a - l ≤ x₀) (h3 : x₀ ≤ a + l) :
    (robinGreen α x₀ (a + l) - robinGreen α (-Real.pi) (a + l)) -
      (robinGreen α x₀ (a - l) - robinGreen α (-Real.pi) (a - l)) =
      (x₀ + l - l * robinParam α * (Real.pi + x₀)) - a := by
  have hc : robinParam α ≠ 0 := robinParam_ne_zero hα
  have h4 : -Real.pi ≤ a + l := h1.trans (h2.trans h3)
  apply mul_left_cancel₀ (show 2 * robinParam α ≠ 0 by positivity)
  rw [mul_sub, mul_sub, mul_sub,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα h3,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα h4,
    two_mul_robinParam_mul_robinGreen_eq_of_ge hα h2,
    two_mul_robinParam_mul_robinGreen_eq_of_le hα h1]
  ring

/-- Equality of the Robin Green's function difference at the endpoints `a_e - l` and `a_e + l`
when `x₀ + l - l * c_α * (π + x₀) < π - l`. -/
theorem robinGreen_sub_edgeGapCenter_eq {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hlt : x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l) :
    robinGreen α x₀ (edgeGapCenter α x₀ l - l) -
        robinGreen α (-Real.pi) (edgeGapCenter α x₀ l - l) =
      robinGreen α x₀ (edgeGapCenter α x₀ l + l) -
        robinGreen α (-Real.pi) (edgeGapCenter α x₀ l + l) := by
  have hmem := edgeGapCenter_mem_Icc hα hl (Ioc_subset_Icc_self hx₀)
  have hsub := edgeGapCenter_sub_lt hα hl hx₀
  have hadd := le_edgeGapCenter_add hα hl hx₀
  have hdiff := robinGreen_sub_diff_of_mem (x₀ := x₀) (a := edgeGapCenter α x₀ l) (l := l) hα
    (by linarith [hmem.1]) hsub.le hadd
  have hcen : edgeGapCenter α x₀ l = x₀ + l - l * robinParam α * (Real.pi + x₀) := by
    rw [edgeGapCenter_def, min_eq_left hlt.le]
  linarith [hcen]

/-- Monotonicity inequality between the Robin Green's function difference at `π - 2l` and at `π`
when `π - l ≤ x₀ + l - l * c_α * (π + x₀)`. -/
theorem robinGreen_sub_edgeGapCenter_pi_ge {α x₀ l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hle : Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀)) :
    robinGreen α x₀ (Real.pi - 2 * l) - robinGreen α (-Real.pi) (Real.pi - 2 * l) ≤
      robinGreen α x₀ Real.pi - robinGreen α (-Real.pi) Real.pi := by
  have hc : 0 < robinParam α := robinParam_pos hα
  have hpos : 0 < l * robinParam α * (Real.pi + x₀) :=
    mul_pos (mul_pos hl.1 hc) (by linarith [hx₀.1])
  have hlt_x : Real.pi - l < x₀ + l := by linarith
  have hdiff := robinGreen_sub_diff_of_mem (x₀ := x₀) (a := Real.pi - l) (l := l) hα
    (by linarith [hl.2]) (by linarith) (by linarith [hx₀.2])
  have h1 : Real.pi - l - l = Real.pi - 2 * l := by ring
  have h2 : Real.pi - l + l = Real.pi := by ring
  rw [h1, h2] at hdiff
  linarith

end Papers.arxiv_2211_15991

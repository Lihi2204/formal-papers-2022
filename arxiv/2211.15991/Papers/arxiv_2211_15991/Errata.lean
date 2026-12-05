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

public import Papers.arxiv_2211_15991.Approximation
public import Papers.arxiv_2211_15991.EdgeGap
public import Papers.arxiv_2211_15991.MaxOscInterval
public import Papers.arxiv_2211_15991.SingleInterval

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formalization Notes and Counterexamples for Betsakos–Solynin (`arxiv-2211.15991`)

Formalizes concrete counterexamples, universal gap bounds, and structural disproofs for the five
verified source discrepancies in Dimitrios Betsakos and Alexander Yu. Solynin, *Temperature on
rods with
Robin boundary conditions* (`BetsakosSolynin2022-11-20.tex`), while
verifying that all remaining source hypotheses stay satisfied in every counterexample:

1. **Erratum 1 (`(2.4)`, `line 562`)**: The second branch prints `+(1/2)(π - x₀)²` instead of
   `-(1/2)(π - x₀)²`, causing a strict overestimate `(π - x₀)² > 0` whenever `x₀ ∈ [0, π)`.
2. **Erratum 2 (`(2.5)`, `line 581`, and Lemma 1(2), `lines 617–620`)**: Equation `(2.5)` reverses
   the condition to `x₀ < π - l`, making `(2.5)` negative when `0 < x₀ < π - l`, zero when
   `π - l < x₀ < π` (even while `a_m` stays at `π - l`), and singular (`l / 0` with `l > 0`) at
   `x₀ = π`; additionally Lemma 1(2) fails for `0 < x₀ < π - l` since `a_m → x₀ < π - l` as
   `α → 0⁺`.
3. **Erratum 3 (`(3.5)` `line 760`, `(3.3)` `line 724`, and uniqueness in `(1.7)`
   `lines 420–422`)**:
   The first branch of `(3.5)` drops `2πl - l²` and flips the sign of `π²/2` (differing by
   `-(π - l)²`); `(3.3)` divides by `π - x₀ = 0` at `x₀ = π`; and at `x₀ = -π` equality holds in
   `(1.7)` for every `f ∈ ℱ(m, M, s)`, including the constant function `f ≡ 1/2`.
4. **Erratum 4 (`(4.9)` `lines 893–898`, `(4.3)`–`(4.5)` `lines 826–845`, Problem 1 `line 332`,
   `(4.10)` `line 930`)**: Equation `(4.9)` omits `α ≤ α_g` in its first branch; `(4.3)`–`(4.5)`
   fail when `l(1 + δ) < a(δ + l c_α)` (`u_J` peaks to the left of `I(a, l)` with strictly larger
   oscillation); `line 332` prints `π c_α / 2` instead of `π c_α` in the denominator of `a_g`; and
   `(4.10)` writes `a ∈ [0, π]` instead of `a ∈ [0, π - l]`.
5. **Erratum 5 (Section 5 step-approximation lemma, `lines 1031–1069`)**: No sequence of
   step functions on uniform partitions `I_{n,k}` with `0 ≤ c_{n,k} ≤ 1` can be simultaneously a.e.
   increasing (`f_n ≤ f_{n+1}`) and a.e. convergent to the indicator of a fat-Cantor-type closed
   subset `E = [-π, π] \ U` where `U` is a dense open union of intervals of total measure `≤ π/4`.

## Main declarations

* **Erratum 1**: `Papers.arxiv_2211_15991.erratum_eq2_4_universal`,
  `Papers.arxiv_2211_15991.erratum_eq2_4_disproof`.
* **Erratum 2**: `Papers.arxiv_2211_15991.erratum_eq2_5_negative_and_boundary`,
  `Papers.arxiv_2211_15991.erratum_eq2_5_at_pi`,
  `Papers.arxiv_2211_15991.erratum_lemma1_part2_limit`.
* **Erratum 3**: `Papers.arxiv_2211_15991.erratum_eq3_5_disproof`,
  `Papers.arxiv_2211_15991.erratum_eq3_3_at_pi`,
  `Papers.arxiv_2211_15991.erratum_theorem3_uniqueness_neg_pi`.
* **Erratum 4**: `Papers.arxiv_2211_15991.erratum_eq4_9_disproof`,
  `Papers.arxiv_2211_15991.erratum_eq4_3_to_4_5_disproof`,
  `Papers.arxiv_2211_15991.erratum_problem1_center_disproof`,
  `Papers.arxiv_2211_15991.erratum_eq4_10_domain_disproof`.
* **Erratum 5**: `Papers.arxiv_2211_15991.erratumDenseOpen`,
  `Papers.arxiv_2211_15991.erratumDenseOpen_def`,
  `Papers.arxiv_2211_15991.isOpen_erratumDenseOpen`,
  `Papers.arxiv_2211_15991.dense_erratumDenseOpen`,
  `Papers.arxiv_2211_15991.volume_erratumDenseOpen_le`,
  `Papers.arxiv_2211_15991.erratumTargetSet`,
  `Papers.arxiv_2211_15991.erratumTargetSet_def`,
  `Papers.arxiv_2211_15991.erratumTargetFn`,
  `Papers.arxiv_2211_15991.erratumTargetFn_def`,
  `Papers.arxiv_2211_15991.erratumTargetAvg`,
  `Papers.arxiv_2211_15991.erratumTargetAvg_def`,
  `Papers.arxiv_2211_15991.erratumTargetAvg_mem_Ioo`,
  `Papers.arxiv_2211_15991.isHeatSource_erratumTargetFn`,
  `Papers.arxiv_2211_15991.erratum_lemma5_monotone_step_disproof`,
  `Papers.arxiv_2211_15991.erratum_lemma5_exists_monotone_step_disproof`.

## Source correspondence

Disproves the erroneous literal statements in
`BetsakosSolynin2022-11-20.tex` at `lines 332`, `420–422`, `562`,
`581–620`, `724`, `760–762`, `826–845`, `893–898`, `930`, and `1031–1069`, using the repaired APIs
in `SingleInterval.lean`, `EdgeGap.lean`, `MaxOscInterval.lean`, and `Approximation.lean`.

## Formalization Notes

This module is the dedicated formal witness suite for all five source discrepancies listed
above. Note
on `erratum_problem1_center_disproof`: at `α = 2`, the source's `line 332` formula equals
`(1 + 2π) / (2 + 2π) < π / 2` while still strictly exceeding the true center
`maxOscCenter 2 (π / 2) 0 = (1 + 2π) / (4 + 6π)`; at `α = 1 ≥ 2 / (√3 π)`, the source's formula
equals `(2 + 2π) / (2 + π) > π / 2`, leaving the admissible center domain `[0, π / 2]` altogether.
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set MeasureTheory Filter
open scoped Topology

/-! ### Erratum 1: Equation (2.4) second-branch sign error -/

/-- Whenever `0 < α`, `x₀ ∈ [0, π)`, `l ∈ (0, π)`, and `π - l ≤ x₀ (1 - l c_α)`, the literal
second branch of `(2.4)` with `+(1/2)(π - x₀)²` strictly exceeds both
`spotTempFn α x₀ l (maxSpotCenter α x₀ l)` and `maxSpotTemp α x₀ l`. -/
theorem erratum_eq2_4_universal {α x₀ l : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Ico 0 Real.pi) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hle : Real.pi - l ≤ x₀ * (1 - l * robinParam α)) :
    spotTempFn α x₀ l (maxSpotCenter α x₀ l) <
      (1 / 2 : ℝ) * (Real.pi - x₀) ^ 2 +
        l * (1 - robinParam α * x₀) * (2 * Real.pi - l + α⁻¹) ∧
    maxSpotTemp α x₀ l <
      (1 / 2 : ℝ) * (Real.pi - x₀) ^ 2 +
        l * (1 - robinParam α * x₀) * (2 * Real.pi - l + α⁻¹) := by
  have hx₀_icc : x₀ ∈ Set.Icc 0 Real.pi := ⟨hx₀.1, hx₀.2.le⟩
  have hmax : maxSpotTemp α x₀ l =
      -(1 / 2 : ℝ) * (Real.pi - x₀) ^ 2 +
        l * (1 - robinParam α * x₀) * (2 * Real.pi - l + α⁻¹) := by
    rw [maxSpotTemp_def, ite_eq_right_iff]
    intro hlt
    exact absurd hlt (not_lt.mpr hle)
  have hsq : 0 < (Real.pi - x₀) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx₀.2)
  have hlt : maxSpotTemp α x₀ l <
      (1 / 2 : ℝ) * (Real.pi - x₀) ^ 2 +
        l * (1 - robinParam α * x₀) * (2 * Real.pi - l + α⁻¹) := by
    rw [hmax]
    linarith
  rw [spotTempFn_maxSpotCenter_eq_maxSpotTemp hα hx₀_icc hl]
  exact ⟨hlt, hlt⟩

/-- Concrete witness for the sign error in `(2.4)` at `α = 1 / 4`, `x₀ = 3 * π / 4`, and
`l = π / 2`, keeping all remaining hypotheses satisfied. -/
theorem erratum_eq2_4_disproof :
    (0 : ℝ) < 1 / 4 ∧
    (3 * Real.pi / 4 : ℝ) ∈ Set.Ico 0 Real.pi ∧
    (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi ∧
    Real.pi - Real.pi / 2 ≤ (3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 4)) ∧
    1 / 4 ≤ maxSpotAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) ∧
    spotTempFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2)
        (maxSpotCenter (1 / 4) (3 * Real.pi / 4) (Real.pi / 2)) <
      (1 / 2 : ℝ) * (Real.pi - 3 * Real.pi / 4) ^ 2 +
        (Real.pi / 2) * (1 - robinParam (1 / 4) * (3 * Real.pi / 4)) *
          (2 * Real.pi - Real.pi / 2 + (1 / 4 : ℝ)⁻¹) ∧
    maxSpotTemp (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) <
      (1 / 2 : ℝ) * (Real.pi - 3 * Real.pi / 4) ^ 2 +
        (Real.pi / 2) * (1 - robinParam (1 / 4) * (3 * Real.pi / 4)) *
          (2 * Real.pi - Real.pi / 2 + (1 / 4 : ℝ)⁻¹) := by
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hx₀ : (3 * Real.pi / 4 : ℝ) ∈ Set.Ico 0 Real.pi :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hl : (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hden : 0 < 1 + (1 / 4 : ℝ) * Real.pi := by positivity [Real.pi_pos]
  have hle : Real.pi - Real.pi / 2 ≤
      (3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 4)) := by
    rw [robinParam_def]
    have hdiff : (3 * Real.pi / 4) * (1 - (Real.pi / 2) * ((1 / 4) / (1 + (1 / 4) * Real.pi))) -
        (Real.pi - Real.pi / 2) =
        Real.pi * (8 - Real.pi) / (8 * (4 + Real.pi)) := by
      field_simp [hden.ne']
      ring
    have hpos : 0 < Real.pi * (8 - Real.pi) / (8 * (4 + Real.pi)) :=
      div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity [Real.pi_pos])
    linarith
  have hcrit : 1 / 4 ≤ maxSpotAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) :=
    (le_maxSpotAlphaCrit_iff hα hl hx₀).mpr hle
  obtain ⟨h1, h2⟩ := erratum_eq2_4_universal hα hx₀ hl hle
  exact ⟨hα, hx₀, hl, hle, hcrit, h1, h2⟩

/-! ### Erratum 2: Equation (2.5) condition reversal, singularity at `π`, and small-`α` limit -/

/-- Witness showing both failures of the reversed condition in `(2.5)`:
at `x₀ = π / 4`, `l = π / 2`, `x₀ < π - l` holds yet the literal `(2.5)` formula is negative;
at `x₀ = 3π / 4`, `l = π / 2`, `α = 1 / 10`, `¬ (x₀ < π - l)` holds (so literal `(2.5)` gives
`0 < α`), yet `x₀ (1 - l c_α) > π - l` and `maxSpotCenter α x₀ l = π - l`. -/
theorem erratum_eq2_5_negative_and_boundary :
    (Real.pi / 4 ∈ Set.Ico 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
      Real.pi / 4 < Real.pi - Real.pi / 2 ∧
      (Real.pi / 4 + Real.pi / 2 - Real.pi) /
        ((Real.pi - Real.pi / 2) * (Real.pi - Real.pi / 4)) < 0 ∧
      maxSpotAlphaCrit (Real.pi / 4) (Real.pi / 2) = 0) ∧
    ((0 : ℝ) < 1 / 10 ∧ 3 * Real.pi / 4 ∈ Set.Ico 0 Real.pi ∧
      Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
      ¬ (3 * Real.pi / 4 < Real.pi - Real.pi / 2) ∧
      Real.pi - Real.pi / 2 < (3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 10)) ∧
      maxSpotCenter (1 / 10) (3 * Real.pi / 4) (Real.pi / 2) = Real.pi - Real.pi / 2 ∧
      1 / 10 ≤ maxSpotAlphaCrit (3 * Real.pi / 4) (Real.pi / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hl : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  have hx1 : Real.pi / 4 ∈ Set.Ico 0 Real.pi := ⟨by positivity, by linarith⟩
  have hx2 : 3 * Real.pi / 4 ∈ Set.Ico 0 Real.pi := ⟨by positivity, by linarith⟩
  have hα : (0 : ℝ) < 1 / 10 := by norm_num
  have hlt10 : Real.pi - Real.pi / 2 <
      (3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 10)) := by
    have hden : 0 < 1 + (1 / 10 : ℝ) * Real.pi := by positivity
    rw [robinParam_def]
    have hdiff : (3 * Real.pi / 4) * (1 - (Real.pi / 2) * ((1 / 10) / (1 + (1 / 10) * Real.pi))) -
        (Real.pi - Real.pi / 2) =
        Real.pi * (20 - Real.pi) / (8 * (10 + Real.pi)) := by
      field_simp [hden.ne']
      ring
    have hpos : 0 < Real.pi * (20 - Real.pi) / (8 * (10 + Real.pi)) :=
      div_pos (mul_pos hpi (by linarith)) (by linarith)
    linarith
  refine ⟨⟨hx1, hl, by linarith, ?_, ?_⟩, ⟨hα, hx2, hl, by linarith, hlt10, ?_, ?_⟩⟩
  · have hnum : Real.pi / 4 + Real.pi / 2 - Real.pi < 0 := by linarith
    have hden : 0 < (Real.pi - Real.pi / 2) * (Real.pi - Real.pi / 4) :=
      mul_pos (by linarith) (by linarith)
    exact div_neg_of_neg_of_pos hnum hden
  · rw [maxSpotAlphaCrit_def, ite_eq_right_iff]
    intro hlt
    linarith
  · rw [maxSpotCenter_def, min_eq_right hlt10.le]
  · exact (le_maxSpotAlphaCrit_iff hα hl hx2).mpr hlt10.le

/-- At `x₀ = π`, the denominator `(π - l)(π - x₀)` of `(2.5)` vanishes, whereas
`maxSpotCenter α π l = π - l` for every `α > 0`. -/
theorem erratum_eq2_5_at_pi :
    Real.pi ∈ Set.Icc 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
      Real.pi - Real.pi / 2 < Real.pi ∧
      (Real.pi - Real.pi / 2) * (Real.pi - Real.pi) = 0 ∧
      ∀ α > 0, maxSpotCenter α Real.pi (Real.pi / 2) = Real.pi - Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hl : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  refine ⟨⟨hpi.le, le_rfl⟩, hl, by linarith, by ring, fun α hα ↦ ?_⟩
  exact (lemma1_at_pi hα hl).2

/-- At `x₀ = π / 4`, `l = π / 2`, we have `0 < x₀ < π - l` and `α_m = 0`, yet
`maxSpotCenter α x₀ l → x₀` as `α → 0⁺` rather than `π - l`. -/
theorem erratum_lemma1_part2_limit :
    (0 : ℝ) < Real.pi / 4 ∧ Real.pi / 4 < Real.pi - Real.pi / 2 ∧
    Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
    maxSpotAlphaCrit (Real.pi / 4) (Real.pi / 2) = 0 ∧
    Filter.Tendsto (fun α ↦ maxSpotCenter α (Real.pi / 4) (Real.pi / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.pi / 4)) ∧
    ¬ Filter.Tendsto (fun α ↦ maxSpotCenter α (Real.pi / 4) (Real.pi / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.pi - Real.pi / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hl : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  have hx1 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hx2 : Real.pi / 4 ≤ Real.pi - Real.pi / 2 := by linarith
  obtain ⟨hcrit, _, htend, _⟩ := lemma1_part2_le hl hx1 hx2
  refine ⟨hx1, by linarith, hl, hcrit, htend, fun hbad ↦ ?_⟩
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioi])
  have heq : Real.pi / 4 = Real.pi - Real.pi / 2 := tendsto_nhds_unique htend hbad
  linarith

/-! ### Erratum 3: Equation (3.5) first branch, (3.3) at `π`, and uniqueness at `-π` -/

/-- Witness at `α = 1 / 4`, `x₀ = 3π / 4`, `l = π / 2`: both `π - 2l < x₀` and `α ≤ α_e` hold, yet
the source's first branch of `(3.5)` differs from `maxEdgeGap α x₀ l` (and `edgeGapFn` at
`edgeGapCenter`) by `π² / 4 > 0`. -/
theorem erratum_eq3_5_disproof :
    (0 : ℝ) < 1 / 4 ∧ (3 * Real.pi / 4 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi ∧
    (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi ∧
    Real.pi - 2 * (Real.pi / 2) < 3 * Real.pi / 4 ∧
    1 / 4 ≤ edgeGapAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) ∧
    edgeGapFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2)
        (edgeGapCenter (1 / 4) (3 * Real.pi / 4) (Real.pi / 2)) =
      maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) ∧
    maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) -
        (-(1 / 2 : ℝ) * (3 * Real.pi / 4) ^ 2 + Real.pi ^ 2 / 2 +
          ((3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 4)) +
            (Real.pi / 2) * (1 - Real.pi * robinParam (1 / 4))) * (Real.pi - Real.pi / 2)) =
      -Real.pi ^ 2 / 4 ∧
    -Real.pi ^ 2 / 4 < 0 ∧
    maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) ≠
      -(1 / 2 : ℝ) * (3 * Real.pi / 4) ^ 2 + Real.pi ^ 2 / 2 +
        ((3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 4)) +
          (Real.pi / 2) * (1 - Real.pi * robinParam (1 / 4))) * (Real.pi - Real.pi / 2) := by
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hx₀ : (3 * Real.pi / 4 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi :=
    ⟨by linarith, by linarith⟩
  have hl : (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  have hgt : Real.pi - 2 * (Real.pi / 2) < 3 * Real.pi / 4 := by linarith
  have hcrit : 1 / 4 ≤ edgeGapAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) := by
    rw [edgeGapAlphaCrit_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot]
    have hval : (-Real.pi + 2 * (Real.pi / 2) + 3 * Real.pi / 4) /
        ((Real.pi - Real.pi / 2) * (Real.pi - 3 * Real.pi / 4)) = 6 / Real.pi := by
      field_simp [hpi.ne']
      ring
    rw [hval, le_div_iff₀ hpi]
    linarith
  have hmeq := maxEdgeGap_eq_case_split hα hl hx₀
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hgt, hcrit⟩ hnot] at hmeq
  have hdiff : maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) -
      (-(1 / 2 : ℝ) * (3 * Real.pi / 4) ^ 2 + Real.pi ^ 2 / 2 +
        ((3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 4)) +
          (Real.pi / 2) * (1 - Real.pi * robinParam (1 / 4))) * (Real.pi - Real.pi / 2)) =
      -Real.pi ^ 2 / 4 := by
    rw [hmeq]
    ring
  have hneg : -Real.pi ^ 2 / 4 < 0 := by nlinarith [sq_pos_of_pos hpi]
  have hne : maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) ≠
      -(1 / 2 : ℝ) * (3 * Real.pi / 4) ^ 2 + Real.pi ^ 2 / 2 +
        ((3 * Real.pi / 4) * (1 - (Real.pi / 2) * robinParam (1 / 4)) +
          (Real.pi / 2) * (1 - Real.pi * robinParam (1 / 4))) * (Real.pi - Real.pi / 2) := by
    intro heq
    rw [heq, sub_self] at hdiff
    linarith
  have hfn_eq := edgeGapFn_edgeGapCenter_eq_maxEdgeGap hα hl ⟨hx₀.1, hx₀.2.le⟩
  exact ⟨hα, hx₀, hl, hgt, hcrit, hfn_eq, hdiff, hneg, hne⟩

/-- At `x₀ = π`, the denominator `(π - l)(π - x₀)` of `(3.3)` vanishes, whereas
`edgeGapCenter α π l = π - l` for every `α > 0`. -/
theorem erratum_eq3_3_at_pi :
    Real.pi ∈ Set.Icc (-Real.pi) Real.pi ∧ Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
      Real.pi - 2 * (Real.pi / 2) < Real.pi ∧
      (Real.pi - Real.pi / 2) * (Real.pi - Real.pi) = 0 ∧
      ∀ α > 0, edgeGapCenter α Real.pi (Real.pi / 2) = Real.pi - Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hl : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  refine ⟨⟨by linarith, le_rfl⟩, hl, by linarith, by ring, fun α hα ↦ ?_⟩
  exact edgeGapCenter_pi hα hl.1.le

/-- Failure of uniqueness in `(1.7)` at the left endpoint `x₀ = -π`: for `α = 1`, `m = 0`,
`M = 1`, `s = 1 / 2`, the constant function `f ≡ 1 / 2` lies in `ℱ(0, 1, 1 / 2)` and attains
equality in `(1.7)`, yet is nowhere equal to the `{0, 1}`-valued extremal indicator profile. -/
theorem erratum_theorem3_uniqueness_neg_pi :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (-Real.pi : ℝ) ∈ Set.Icc (-Real.pi) Real.pi ∧
    IsHeatSource 0 1 (1 / 2) (fun _ : ℝ ↦ (1 / 2 : ℝ)) ∧
    robinSol 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) (-Real.pi) -
        robinSol 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) (-Real.pi) =
      0 * (unitRodTemp 1 (-Real.pi) - unitRodTemp 1 (-Real.pi)) +
        (1 - 0) * maxEdgeGap 1 (-Real.pi) (Real.pi * (1 / 2 - 0) / (1 - 0)) ∧
    ¬ ((fun _ : ℝ ↦ (1 / 2 : ℝ)) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      (fun y ↦ 0 + (1 - 0) *
        (heatInterval (edgeGapCenter 1 (-Real.pi) (Real.pi * (1 / 2 - 0) / (1 - 0)))
          (Real.pi * (1 / 2 - 0) / (1 - 0))).indicator 1 y)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf : IsHeatSource 0 1 (1 / 2) (fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
    refine isHeatSource_of_ae_bounds_of_nonneg le_rfl
      measurable_const.aestronglyMeasurable ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩
    · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
        max_eq_left (by linarith)]
      ring
  have heq : robinSol 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) (-Real.pi) -
      robinSol 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) (-Real.pi) =
      0 * (unitRodTemp 1 (-Real.pi) - unitRodTemp 1 (-Real.pi)) +
        (1 - 0) * maxEdgeGap 1 (-Real.pi) (Real.pi * (1 / 2 - 0) / (1 - 0)) := by
    have hl_le : Real.pi * (1 / 2 - 0) / (1 - 0) ≤ Real.pi := by linarith
    rw [maxEdgeGap_neg_pi 1 hl_le]
    simp
  refine ⟨zero_lt_one, le_rfl, by norm_num, by norm_num, ⟨le_rfl, by linarith⟩, hf, heq, ?_⟩
  intro hae
  have hne : ∀ y : ℝ, (1 / 2 : ℝ) ≠ 0 + (1 - 0) *
      (heatInterval (edgeGapCenter 1 (-Real.pi) (Real.pi * (1 / 2 - 0) / (1 - 0)))
        (Real.pi * (1 / 2 - 0) / (1 - 0))).indicator 1 y := by
    intro y
    by_cases hy : y ∈ heatInterval (edgeGapCenter 1 (-Real.pi) (Real.pi * (1 / 2 - 0) / (1 - 0)))
        (Real.pi * (1 / 2 - 0) / (1 - 0))
    · rw [Set.indicator_of_mem hy]
      norm_num
    · rw [Set.indicator_of_notMem hy]
      norm_num
  have hfalse : ∀ᵐ y ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), False :=
    hae.mono fun y hy ↦ hne y hy
  have hvol : volume.restrict (Set.Icc (-Real.pi) Real.pi) Set.univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc] at hvol
  simp [ENNReal.ofReal_eq_zero] at hvol
  linarith

/-! ### Erratum 4: Section 4 (`(4.9)`, `(4.3)`–`(4.5)`, Problem 1 `line 332`, and `(4.10)`) -/

/-- Counterexample to the literal first branch of `(4.9)`: at `α = 2`, `l = π / 2`, `δ = 0`, the
condition `δ (π - l) < (1 + δ) l` holds, yet `maxOscAlphaCrit l δ < 2`,
`maxOscCenter α l δ ≠ π - l`, and `rodOsc (bgSol α δ (π - l) l) < maxOscTheta α l δ`. -/
theorem erratum_eq4_9_disproof :
    (0 : ℝ) < 2 ∧ (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi ∧ (0 : ℝ) ≤ 0 ∧
    (0 : ℝ) * (Real.pi - Real.pi / 2) < (1 + 0) * (Real.pi / 2) ∧
    maxOscAlphaCrit (Real.pi / 2) 0 < 2 ∧
    maxOscCenter 2 (Real.pi / 2) 0 ≠ Real.pi - Real.pi / 2 ∧
    rodOsc (bgSol 2 0 (Real.pi - Real.pi / 2) (Real.pi / 2)) <
      maxOscTheta 2 (Real.pi / 2) 0 := by
  have hα : (0 : ℝ) < 2 := by norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hl : (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  have hcond : (0 : ℝ) * (Real.pi - Real.pi / 2) < (1 + 0) * (Real.pi / 2) := by linarith
  have hcand_lt : maxOscCandCenter 2 (Real.pi / 2) 0 < Real.pi - Real.pi / 2 := by
    rw [maxOscCandCenter_def, robinParam_def]
    have h1α : 0 < 1 + 2 * Real.pi := by positivity
    have hD : 0 < (1 + 2 * Real.pi) *
        (0 + 2 * (Real.pi / 2) * (2 / (1 + 2 * Real.pi)) -
          (Real.pi / 2) ^ 2 * (2 / (1 + 2 * Real.pi)) ^ 2) := by
      have heq : (1 + 2 * Real.pi) *
          (0 + 2 * (Real.pi / 2) * (2 / (1 + 2 * Real.pi)) -
            (Real.pi / 2) ^ 2 * (2 / (1 + 2 * Real.pi)) ^ 2) =
          Real.pi * (2 + 3 * Real.pi) / (1 + 2 * Real.pi) := by
        field_simp [h1α.ne']
        ring
      rw [heq]
      positivity
    rw [div_lt_iff₀ hD]
    have hdiff : (Real.pi - Real.pi / 2) * ((1 + 2 * Real.pi) *
        (0 + 2 * (Real.pi / 2) * (2 / (1 + 2 * Real.pi)) -
          (Real.pi / 2) ^ 2 * (2 / (1 + 2 * Real.pi)) ^ 2)) - (1 + 0) * (Real.pi / 2) =
        Real.pi * (3 * Real.pi ^ 2 - 1) / (2 * (1 + 2 * Real.pi)) := by
      field_simp [h1α.ne']
      ring
    have hpos : 0 < Real.pi * (3 * Real.pi ^ 2 - 1) / (2 * (1 + 2 * Real.pi)) := by
      refine div_pos (mul_pos hpi ?_) (by positivity)
      nlinarith
    linarith
  have hcrit_lt : maxOscAlphaCrit (Real.pi / 2) 0 < 2 := by
    rw [maxOscAlphaCrit_of_lt hcond]
    exact (maxOscCandCenter_lt_sub_iff hα hl le_rfl).mp hcand_lt
  have hcen_ne : maxOscCenter 2 (Real.pi / 2) 0 ≠ Real.pi - Real.pi / 2 := by
    rw [maxOscCenter_of_crit_lt hα hl le_rfl hcrit_lt]
    exact hcand_lt.ne
  have ha_mem : Real.pi - Real.pi / 2 ∈ Set.Icc 0 (Real.pi - Real.pi / 2) :=
    ⟨by linarith, le_rfl⟩
  have hle : rodOsc (bgSol 2 0 (Real.pi - Real.pi / 2) (Real.pi / 2)) ≤
      maxOscTheta 2 (Real.pi / 2) 0 :=
    rodOsc_bgSol_le_maxOscTheta hα le_rfl hl (Real.pi - Real.pi / 2) ha_mem
  have hne : rodOsc (bgSol 2 0 (Real.pi - Real.pi / 2) (Real.pi / 2)) ≠
      maxOscTheta 2 (Real.pi / 2) 0 := by
    rw [ne_eq, rodOsc_bgSol_eq_maxOscTheta_iff hα le_rfl hl ha_mem]
    exact fun h ↦ hcen_ne h.symm
  exact ⟨hα, hl, le_rfl, hcond, hcrit_lt, hcen_ne, lt_of_le_of_ne hle hne⟩

/-- Counterexample to `(4.3)`–`(4.5)` in the left-peak regime `l(1 + δ) < a(δ + l c_α)`:
at `α = 1`, `δ = 2`, `l = 1 / 2`, `a = π - 1 / 2`, `u_J` does not maximize at
`x₀ = a(1 - l c_α)/(1 + δ)` and `maxOscH α a l δ < rodOsc (bgSol α δ a l)`. -/
theorem erratum_eq4_3_to_4_5_disproof :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 2 ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 Real.pi ∧
    (Real.pi - 1 / 2 : ℝ) ∈ Set.Icc 0 (Real.pi - 1 / 2) ∧
    ¬ IsMaxOn (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) (Set.Icc (-Real.pi) Real.pi)
      ((Real.pi - 1 / 2) * (1 - (1 / 2) * robinParam 1) / (1 + 2)) ∧
    maxOscH 1 (Real.pi - 1 / 2) (1 / 2) 2 <
      rodOsc (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) := by
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hδ : (0 : ℝ) ≤ 2 := by norm_num
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hl : (1 / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by norm_num, by linarith⟩
  have ha : (Real.pi - 1 / 2 : ℝ) ∈ Set.Icc 0 (Real.pi - 1 / 2) := ⟨by linarith, le_rfl⟩
  have hc_pos : 0 < robinParam 1 := robinParam_pos hα
  have hpic : Real.pi * robinParam 1 < 1 := pi_mul_robinParam_lt_one hα
  have hc_lt : robinParam 1 < 1 / 4 := by
    rw [robinParam_def, div_lt_iff₀ (by positivity [Real.pi_pos])]
    linarith
  have hcrit : (1 / 2 : ℝ) * (1 + 2) <
      (Real.pi - 1 / 2) * (2 + (1 / 2) * robinParam 1) := by
    nlinarith
  have hosc := maxOscH_lt_rodOsc_bgSol hα hδ hl ha hcrit
  refine ⟨hα, hδ, hl, ha, ?_, hosc⟩
  intro hmax
  let x₀ : ℝ := (Real.pi - 1 / 2) * (1 - (1 / 2) * robinParam 1) / (1 + 2)
  let xL : ℝ := (1 / 2) * (1 - (Real.pi - 1 / 2) * robinParam 1) / 2
  have hx₀_bounds : -Real.pi ≤ x₀ ∧ x₀ ≤ (Real.pi - 1 / 2) - 1 / 2 := by
    dsimp only [x₀]
    constructor
    · have h0 : 0 ≤ (Real.pi - 1 / 2) * (1 - (1 / 2) * robinParam 1) / (1 + 2) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 2)]
      nlinarith
  have hxL_mem : xL ∈ Set.Icc (-Real.pi) Real.pi := by
    dsimp only [xL]
    have h1 : 0 < 1 - (Real.pi - 1 / 2) * robinParam 1 := by nlinarith
    have h2 : 1 - (Real.pi - 1 / 2) * robinParam 1 < 1 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have hxL_le : xL ≤ (Real.pi - 1 / 2) - 1 / 2 := by
    dsimp only [xL]
    have h1 : 1 - (Real.pi - 1 / 2) * robinParam 1 < 1 := by nlinarith
    linarith
  have hxL_lt_x₀ : xL < x₀ := by
    dsimp only [xL, x₀]
    have h1 : (1 / 2 : ℝ) * (1 - (Real.pi - 1 / 2) * robinParam 1) / 2 < 1 / 4 := by
      nlinarith
    have h2 : (1 / 2 : ℝ) < (Real.pi - 1 / 2) * (1 - (1 / 2) * robinParam 1) / (1 + 2) := by
      nlinarith
    linarith
  have hx₀_icc : x₀ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨hx₀_bounds.1, hx₀_bounds.2.trans (by linarith)⟩
  have hval_x₀ : bgSol 1 2 (Real.pi - 1 / 2) (1 / 2) x₀ =
      2 * (-(1 / 2 : ℝ) * x₀ ^ 2 + Real.pi / 1 + Real.pi ^ 2 / 2) +
        (1 / 2 : ℝ) * ((1 - (Real.pi - 1 / 2) * robinParam 1) * x₀ +
          ((robinParam 1)⁻¹ - (Real.pi - 1 / 2))) := by
    rw [bgSol_eq 2 (Real.pi - 1 / 2) (1 / 2) hα hx₀_icc,
      robinSol_indicator_heatInterval_of_le hα hl.1.le (by linarith) (by linarith) hx₀_bounds.2]
  have hval_xL : bgSol 1 2 (Real.pi - 1 / 2) (1 / 2) xL =
      2 * (-(1 / 2 : ℝ) * xL ^ 2 + Real.pi / 1 + Real.pi ^ 2 / 2) +
        (1 / 2 : ℝ) * ((1 - (Real.pi - 1 / 2) * robinParam 1) * xL +
          ((robinParam 1)⁻¹ - (Real.pi - 1 / 2))) := by
    rw [bgSol_eq 2 (Real.pi - 1 / 2) (1 / 2) hα hxL_mem,
      robinSol_indicator_heatInterval_of_le hα hl.1.le (by linarith) (by linarith) hxL_le]
  have hdiff : bgSol 1 2 (Real.pi - 1 / 2) (1 / 2) xL -
      bgSol 1 2 (Real.pi - 1 / 2) (1 / 2) x₀ = (x₀ - xL) ^ 2 := by
    rw [hval_xL, hval_x₀]
    have hcoeff : 2 * xL = (1 / 2 : ℝ) * (1 - (Real.pi - 1 / 2) * robinParam 1) := by
      dsimp only [xL]; ring
    calc
      2 * (-(1 / 2 : ℝ) * xL ^ 2 + Real.pi / 1 + Real.pi ^ 2 / 2) +
            (1 / 2 : ℝ) * ((1 - (Real.pi - 1 / 2) * robinParam 1) * xL +
              ((robinParam 1)⁻¹ - (Real.pi - 1 / 2))) -
          (2 * (-(1 / 2 : ℝ) * x₀ ^ 2 + Real.pi / 1 + Real.pi ^ 2 / 2) +
            (1 / 2 : ℝ) * ((1 - (Real.pi - 1 / 2) * robinParam 1) * x₀ +
              ((robinParam 1)⁻¹ - (Real.pi - 1 / 2))))
        = (x₀ - xL) ^ 2 + (x₀ - xL) * (2 * xL -
            (1 / 2 : ℝ) * (1 - (Real.pi - 1 / 2) * robinParam 1)) := by ring
      _ = (x₀ - xL) ^ 2 := by rw [hcoeff]; ring
  have hle_max : bgSol 1 2 (Real.pi - 1 / 2) (1 / 2) xL ≤
      bgSol 1 2 (Real.pi - 1 / 2) (1 / 2) x₀ := hmax hxL_mem
  have hpos_sq : 0 < (x₀ - xL) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxL_lt_x₀)
  linarith

/-- Disproof of the Problem 1 formula (`line 332`) for `a_g`: the missing factor of `2` in
`π c_α / 2` strictly inflates the center at `α = 2` (though still `< π / 2`), and at
`α = 1 ≥ 2 / (√3 π)` drives the source formula strictly past `π / 2`. -/
theorem erratum_problem1_center_disproof :
    (maxOscAlphaCrit (Real.pi / 2) 0 ≤ 2 ∧
      maxOscCenter 2 (Real.pi / 2) 0 <
        (Real.pi / 2) / ((1 + 2 * Real.pi) *
          (Real.pi * robinParam 2 / 2 - Real.pi ^ 2 * robinParam 2 ^ 2 / 4)) ∧
      maxOscCenter 2 (Real.pi / 2) 0 ≠
        (Real.pi / 2) / ((1 + 2 * Real.pi) *
          (Real.pi * robinParam 2 / 2 - Real.pi ^ 2 * robinParam 2 ^ 2 / 4))) ∧
    (2 / (Real.sqrt 3 * Real.pi) ≤ 1 ∧
      maxOscAlphaCrit (Real.pi / 2) 0 ≤ 1 ∧
      Real.pi / 2 <
        (Real.pi / 2) / ((1 + 1 * Real.pi) *
          (Real.pi * robinParam 1 / 2 - Real.pi ^ 2 * robinParam 1 ^ 2 / 4)) ∧
      maxOscCenter 1 (Real.pi / 2) 0 ≠
        (Real.pi / 2) / ((1 + 1 * Real.pi) *
          (Real.pi * robinParam 1 / 2 - Real.pi ^ 2 * robinParam 1 ^ 2 / 4))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hl : (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  have hcrit1 : maxOscAlphaCrit (Real.pi / 2) 0 < 1 := by
    have hcand : maxOscCandCenter 1 (Real.pi / 2) 0 < Real.pi - Real.pi / 2 := by
      rw [maxOscCandCenter_def, robinParam_def]
      have h1α : 0 < 1 + 1 * Real.pi := by positivity
      have heq : (1 + 1 * Real.pi) *
          (0 + 2 * (Real.pi / 2) * (1 / (1 + 1 * Real.pi)) -
            (Real.pi / 2) ^ 2 * (1 / (1 + 1 * Real.pi)) ^ 2) =
          Real.pi * (4 + 3 * Real.pi) / (4 * (1 + Real.pi)) := by
        field_simp [h1α.ne']
        ring
      have hD : 0 < (1 + 1 * Real.pi) *
          (0 + 2 * (Real.pi / 2) * (1 / (1 + 1 * Real.pi)) -
            (Real.pi / 2) ^ 2 * (1 / (1 + 1 * Real.pi)) ^ 2) := by
        rw [heq]; positivity
      rw [div_lt_iff₀ hD, heq]
      have hdiff : (Real.pi - Real.pi / 2) * (Real.pi * (4 + 3 * Real.pi) / (4 * (1 + Real.pi))) -
          (1 + 0) * (Real.pi / 2) =
          Real.pi * (3 * Real.pi ^ 2 - 4) / (8 * (1 + Real.pi)) := by
        field_simp [h1α.ne']
        ring
      have hpos : 0 < Real.pi * (3 * Real.pi ^ 2 - 4) / (8 * (1 + Real.pi)) := by
        refine div_pos (mul_pos hpi ?_) (by positivity)
        nlinarith
      linarith
    rw [maxOscAlphaCrit_of_lt (by linarith)]
    exact (maxOscCandCenter_lt_sub_iff zero_lt_one hl le_rfl).mp hcand
  have hcrit2 : maxOscAlphaCrit (Real.pi / 2) 0 < 2 := hcrit1.trans one_lt_two
  have hc2_pos : 0 < robinParam 2 := robinParam_pos zero_lt_two
  have hpc2_lt : Real.pi * robinParam 2 < 1 := pi_mul_robinParam_lt_one zero_lt_two
  have hden2_src_pos : 0 < (1 + 2 * Real.pi) *
      (Real.pi * robinParam 2 / 2 - Real.pi ^ 2 * robinParam 2 ^ 2 / 4) := by
    refine mul_pos (by positivity) ?_
    nlinarith [mul_pos hpi hc2_pos]
  have hden2_lt : (1 + 2 * Real.pi) *
      (Real.pi * robinParam 2 / 2 - Real.pi ^ 2 * robinParam 2 ^ 2 / 4) <
      (1 + 2 * Real.pi) *
        (0 + 2 * (Real.pi / 2) * robinParam 2 - (Real.pi / 2) ^ 2 * robinParam 2 ^ 2) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hpc_pos : 0 < Real.pi * robinParam 2 := mul_pos hpi hc2_pos
    linarith
  have hlt2 : maxOscCenter 2 (Real.pi / 2) 0 <
      (Real.pi / 2) / ((1 + 2 * Real.pi) *
        (Real.pi * robinParam 2 / 2 - Real.pi ^ 2 * robinParam 2 ^ 2 / 4)) := by
    rw [maxOscCenter_of_crit_lt zero_lt_two hl le_rfl hcrit2, maxOscCandCenter_def,
      show (1 + (0 : ℝ)) * (Real.pi / 2) = Real.pi / 2 by ring]
    exact div_lt_div_of_pos_left (by positivity) hden2_src_pos hden2_lt
  have hsqrt3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have halpha0_le : 2 / (Real.sqrt 3 * Real.pi) ≤ 1 := by
    rw [div_le_one (mul_pos (by positivity) hpi)]
    nlinarith
  have hden1_eq : (1 + 1 * Real.pi) *
      (Real.pi * robinParam 1 / 2 - Real.pi ^ 2 * robinParam 1 ^ 2 / 4) =
      Real.pi * (2 + Real.pi) / (4 * (1 + Real.pi)) := by
    have h1 : 1 + 1 * Real.pi ≠ 0 := by positivity
    rw [robinParam_def]
    field_simp [h1]
    ring
  have hden1_pos : 0 < Real.pi * (2 + Real.pi) / (4 * (1 + Real.pi)) := by positivity
  have hgt1 : Real.pi / 2 <
      (Real.pi / 2) / ((1 + 1 * Real.pi) *
        (Real.pi * robinParam 1 / 2 - Real.pi ^ 2 * robinParam 1 ^ 2 / 4)) := by
    rw [hden1_eq, lt_div_iff₀ hden1_pos]
    have hdiff : Real.pi / 2 - Real.pi / 2 * (Real.pi * (2 + Real.pi) / (4 * (1 + Real.pi))) =
        Real.pi * (4 + 2 * Real.pi - Real.pi ^ 2) / (8 * (1 + Real.pi)) := by
      have h1 : 1 + Real.pi ≠ 0 := by positivity
      field_simp [h1]
      ring
    have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
    have hpoly : 0 < 4 + 2 * Real.pi - Real.pi ^ 2 := by nlinarith
    have hpos : 0 < Real.pi * (4 + 2 * Real.pi - Real.pi ^ 2) / (8 * (1 + Real.pi)) := by
      positivity
    linarith
  have hne1 : maxOscCenter 1 (Real.pi / 2) 0 ≠
      (Real.pi / 2) / ((1 + 1 * Real.pi) *
        (Real.pi * robinParam 1 / 2 - Real.pi ^ 2 * robinParam 1 ^ 2 / 4)) := by
    have hle1 : maxOscCenter 1 (Real.pi / 2) 0 ≤ Real.pi - Real.pi / 2 :=
      (maxOscCenter_mem zero_lt_one hl le_rfl).2
    linarith
  exact ⟨⟨hcrit2.le, hlt2, hlt2.ne⟩, ⟨halpha0_le, hcrit1.le, hgt1, hne1⟩⟩

/-- Disproof of the `a ∈ [0, π]` domain typo in `(4.10)` (`line 930`): for `l = π / 2`, the
point `a = π ∈ [0, π]` violates `a ≤ π - l`, and `I(π, π/2) ⊈ [-π, π]`. -/
theorem erratum_eq4_10_domain_disproof :
    Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
    Real.pi ∈ Set.Icc 0 Real.pi ∧
    Real.pi ∉ Set.Icc 0 (Real.pi - Real.pi / 2) ∧
    ¬ (heatInterval Real.pi (Real.pi / 2) ⊆ Set.Icc (-Real.pi) Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨by positivity, by linarith⟩, ⟨hpi.le, le_rfl⟩, ?_, ?_⟩
  · simp only [Set.mem_Icc, not_and, not_le]
    intro _
    linarith
  · intro hsub
    have hmem : 3 * Real.pi / 2 ∈ heatInterval Real.pi (Real.pi / 2) := by
      rw [mem_heatInterval]
      exact ⟨by linarith, by linarith⟩
    have hmem_icc := hsub hmem
    linarith [hmem_icc.2]

/-! ### Erratum 5: Section 5 monotone step-function approximation disproof -/

/-- Open dense union `U` of intervals around `TopologicalSpace.denseSeq ℝ` with radii
`(π / 8) * (1 / 2) ^ (n + 1)`, having total Lebesgue measure at most `π / 4`. -/
noncomputable def erratumDenseOpen : Set ℝ :=
  ⋃ n : ℕ, Set.Ioo
    (TopologicalSpace.denseSeq ℝ n - (Real.pi / 8) * (1 / 2 : ℝ) ^ (n + 1))
    (TopologicalSpace.denseSeq ℝ n + (Real.pi / 8) * (1 / 2 : ℝ) ^ (n + 1))

/-- Definitional unfolding of `erratumDenseOpen`. -/
theorem erratumDenseOpen_def :
    erratumDenseOpen =
      ⋃ n : ℕ, Set.Ioo
        (TopologicalSpace.denseSeq ℝ n - (Real.pi / 8) * (1 / 2 : ℝ) ^ (n + 1))
        (TopologicalSpace.denseSeq ℝ n + (Real.pi / 8) * (1 / 2 : ℝ) ^ (n + 1)) := rfl

/-- Fat-Cantor-type closed subset `E = [-π, π] \ U` with empty interior and measure `≥ 7π / 4`. -/
noncomputable def erratumTargetSet : Set ℝ :=
  Set.Icc (-Real.pi) Real.pi \ erratumDenseOpen

/-- Definitional unfolding of `erratumTargetSet`. -/
theorem erratumTargetSet_def :
    erratumTargetSet = Set.Icc (-Real.pi) Real.pi \ erratumDenseOpen := rfl

/-- Target heat source `f_target = χ_E` for the Section 5 monotone step-approximation disproof. -/
noncomputable def erratumTargetFn : ℝ → ℝ :=
  erratumTargetSet.indicator 1

/-- Definitional unfolding of `erratumTargetFn`. -/
theorem erratumTargetFn_def : erratumTargetFn = erratumTargetSet.indicator 1 := rfl

/-- Average heat `s = volume.real erratumTargetSet / (2 * π)` of `erratumTargetFn`. -/
noncomputable def erratumTargetAvg : ℝ :=
  volume.real erratumTargetSet / (2 * Real.pi)

/-- Definitional unfolding of `erratumTargetAvg`. -/
theorem erratumTargetAvg_def :
    erratumTargetAvg = volume.real erratumTargetSet / (2 * Real.pi) := rfl

/-- `erratumDenseOpen` is an open subset of `ℝ`. -/
theorem isOpen_erratumDenseOpen : IsOpen erratumDenseOpen := by
  rw [erratumDenseOpen_def]
  exact isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- `erratumDenseOpen` is dense in `ℝ`. -/
theorem dense_erratumDenseOpen : Dense erratumDenseOpen := by
  refine (TopologicalSpace.denseRange_denseSeq ℝ).mono ?_
  rintro x ⟨n, rfl⟩
  rw [erratumDenseOpen_def, Set.mem_iUnion]
  have hr : 0 < (Real.pi / 8) * (1 / 2 : ℝ) ^ (n + 1) := by positivity [Real.pi_pos]
  exact ⟨n, ⟨by linarith, by linarith⟩⟩

/-- Upper measure bound `volume erratumDenseOpen ≤ ENNReal.ofReal (π / 4)`. -/
theorem volume_erratumDenseOpen_le :
    volume erratumDenseOpen ≤ ENNReal.ofReal (Real.pi / 4) := by
  let q : ℕ → ℝ := TopologicalSpace.denseSeq ℝ
  let r : ℕ → ℝ := fun n ↦ (Real.pi / 8) * (1 / 2 : ℝ) ^ (n + 1)
  have hsum_real : HasSum (fun n : ℕ ↦ 2 * r n) (Real.pi / 4) := by
    have heq : (fun n : ℕ ↦ 2 * r n) = fun n ↦ (Real.pi / 4) / 2 / 2 ^ n := by
      ext n
      dsimp only [r]
      simp only [pow_succ, one_div, inv_pow]
      ring
    rw [heq]
    exact hasSum_geometric_two' (Real.pi / 4)
  have hnn : ∀ n : ℕ, 0 ≤ 2 * r n := fun n ↦ by dsimp only [r]; positivity [Real.pi_pos]
  calc
    volume erratumDenseOpen
      ≤ ∑' n : ℕ, volume (Set.Ioo (q n - r n) (q n + r n)) := by
          rw [erratumDenseOpen_def]
          exact measure_iUnion_le _
    _ = ∑' n : ℕ, ENNReal.ofReal (2 * r n) := by
          refine tsum_congr fun n ↦ ?_
          rw [Real.volume_Ioo]
          ring_nf
    _ = ENNReal.ofReal (∑' n : ℕ, 2 * r n) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn hsum_real.summable).symm
    _ = ENNReal.ofReal (Real.pi / 4) := by rw [hsum_real.tsum_eq]

private lemma measurableSet_erratumTargetSet : MeasurableSet erratumTargetSet := by
  rw [erratumTargetSet_def]
  exact measurableSet_Icc.diff isOpen_erratumDenseOpen.measurableSet

private lemma volume_real_erratumTargetSet_bounds :
    7 * Real.pi / 4 ≤ volume.real erratumTargetSet ∧
    volume.real erratumTargetSet < 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hIcc_vol : volume (Set.Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Icc]; ring_nf
  have hIcc_ne_top : volume (Set.Icc (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [hIcc_vol]; exact ENNReal.ofReal_ne_top
  have hmeas_U : MeasurableSet erratumDenseOpen := isOpen_erratumDenseOpen.measurableSet
  have hdiff : volume erratumTargetSet =
      volume (Set.Icc (-Real.pi) Real.pi) -
        volume (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen) := by
    rw [erratumTargetSet_def, ← Set.sdiff_inter_self_eq_sdiff,
      Set.inter_comm erratumDenseOpen (Set.Icc (-Real.pi) Real.pi),
      measure_sdiff Set.inter_subset_left (measurableSet_Icc.inter hmeas_U).nullMeasurableSet]
    exact ne_top_of_le_ne_top hIcc_ne_top (measure_mono Set.inter_subset_left)
  have hinter_le : volume (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen) ≤
      ENNReal.ofReal (Real.pi / 4) :=
    (measure_mono Set.inter_subset_right).trans volume_erratumDenseOpen_le
  have hinter_ne_top : volume (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinter_le
  have hopen_pos : 0 < volume (Set.Ioo (-Real.pi) Real.pi ∩ erratumDenseOpen) := by
    have hne : (Set.Ioo (-Real.pi) Real.pi ∩ erratumDenseOpen).Nonempty :=
      dense_erratumDenseOpen.inter_open_nonempty (Set.Ioo (-Real.pi) Real.pi)
        isOpen_Ioo ⟨0, by linarith, hpi⟩
    exact (isOpen_Ioo.inter isOpen_erratumDenseOpen).measure_pos volume hne
  have hinter_pos : 0 < volume (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen) :=
    hopen_pos.trans_le (measure_mono (Set.inter_subset_inter_left _ Ioo_subset_Icc_self))
  have hinter_real_pos : 0 < volume.real (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen) :=
    ENNReal.toReal_pos hinter_pos.ne' hinter_ne_top
  have hinter_real_le :
      volume.real (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen) ≤ Real.pi / 4 := by
    calc
      volume.real (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen)
        ≤ (ENNReal.ofReal (Real.pi / 4)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hinter_le
      _ = Real.pi / 4 := ENNReal.toReal_ofReal (by positivity)
  have hreal_diff : volume.real erratumTargetSet =
      2 * Real.pi - volume.real (Set.Icc (-Real.pi) Real.pi ∩ erratumDenseOpen) := by
    rw [Measure.real, hdiff,
      ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) hIcc_ne_top,
      hIcc_vol, ENNReal.toReal_ofReal (by positivity)]
    rfl
  exact ⟨by linarith, by linarith⟩

/-- The average heat `erratumTargetAvg` lies strictly in `(0, 1)`. -/
theorem erratumTargetAvg_mem_Ioo :
    0 < erratumTargetAvg ∧ erratumTargetAvg < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hlo, hhi⟩ := volume_real_erratumTargetSet_bounds
  rw [erratumTargetAvg_def]
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr hhi⟩

/-- `erratumTargetFn` belongs to the admissible heat-source class `ℱ(0, 1, erratumTargetAvg)`. -/
theorem isHeatSource_erratumTargetFn :
    IsHeatSource 0 1 erratumTargetAvg erratumTargetFn := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmeas : Measurable erratumTargetFn := by
    rw [erratumTargetFn_def]
    exact measurable_const.indicator measurableSet_erratumTargetSet
  refine isHeatSource_of_ae_bounds_of_nonneg le_rfl hmeas.aestronglyMeasurable ?_ ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [erratumTargetFn_def]
    by_cases hx : x ∈ erratumTargetSet <;> simp [hx]
  · have hsub : erratumTargetSet ⊆ Set.Icc (-Real.pi) Real.pi := by
      rw [erratumTargetSet_def]; exact Set.sdiff_subset
    rw [erratumTargetFn_def, MeasureTheory.setIntegral_indicator measurableSet_erratumTargetSet,
      Set.inter_eq_right.mpr hsub]
    simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      erratumTargetAvg_def]
    field_simp [hpi.ne']

private lemma sum_indicator_equalPartInterval_eq_on_Ioo
    {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) (k : Fin n) {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi + 2 * Real.pi * (k : ℝ) / n)
      (-Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n)) :
    (∑ j : Fin n, (equalPartInterval n j).indicator (fun _ ↦ c j) x) = c k := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Finset.sum_eq_single k]
  · have hmem : x ∈ equalPartInterval n k := by
      rw [equalPartInterval_def]
      exact Ioo_subset_Icc_self hx
    simp [hmem]
  · intro j _ hjk
    rw [Set.indicator_of_notMem]
    rw [equalPartInterval_def, Set.mem_Icc, not_and_or]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · right
      have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      have hpt : -Real.pi + 2 * Real.pi * ((j : ℝ) + 1) / n ≤
          -Real.pi + 2 * Real.pi * (k : ℝ) / n := by gcongr
      linarith [hx.1]
    · left
      have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      have hpt : -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n ≤
          -Real.pi + 2 * Real.pi * (j : ℝ) / n := by gcongr
      linarith [hx.2]
  · intro hk_mem
    exact False.elim (hk_mem (Finset.mem_univ k))

/-- Disproof of the literal Section 5 step-function claim (`lines 1031–1069`): for the explicit
measurable `0`/`1`-valued source `erratumTargetFn ∈ ℱ(0, 1, erratumTargetAvg)` with
`0 < erratumTargetAvg < 1`, no sequence of step functions on equal partitions `I_{n,k}` with
`0 ≤ c_{n,k} ≤ 1` can be simultaneously a.e. nondecreasing (`f_n ≤ f_{n+1}`) and a.e. convergent to
`erratumTargetFn` on `[-π, π]`. -/
theorem erratum_lemma5_monotone_step_disproof :
    Measurable erratumTargetFn ∧
    0 < erratumTargetAvg ∧ erratumTargetAvg < 1 ∧
    IsHeatSource 0 1 erratumTargetAvg erratumTargetFn ∧
    ¬ ∃ c : ∀ n : ℕ, Fin n → ℝ,
      (∀ n ≥ 1, ∀ k : Fin n, 0 ≤ c n k ∧ c n k ≤ 1) ∧
      (∀ n ≥ 1, ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        (∑ k : Fin n, (equalPartInterval n k).indicator (fun _ ↦ c n k) x) ≤
          ∑ k : Fin (n + 1), (equalPartInterval (n + 1) k).indicator (fun _ ↦ c (n + 1) k) x) ∧
      (∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        Filter.Tendsto
          (fun n ↦ ∑ k : Fin n, (equalPartInterval n k).indicator (fun _ ↦ c n k) x)
          Filter.atTop (𝓝 (erratumTargetFn x))) := by
  have hmeas : Measurable erratumTargetFn := by
    rw [erratumTargetFn_def]
    exact measurable_const.indicator measurableSet_erratumTargetSet
  obtain ⟨hs_pos, hs_lt⟩ := erratumTargetAvg_mem_Ioo
  have hsrc : IsHeatSource 0 1 erratumTargetAvg erratumTargetFn := isHeatSource_erratumTargetFn
  refine ⟨hmeas, hs_pos, hs_lt, hsrc, ?_⟩
  rintro ⟨c, hc_bounds, hmono, htend⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  let fn : ℕ → ℝ → ℝ := fun n x ↦
    ∑ k : Fin n, (equalPartInterval n k).indicator (fun _ ↦ c n k) x
  have hle_all : ∀ n ≥ 1, ∀ m ≥ n, ∀ᵐ x ∂μ, fn n x ≤ fn m x := by
    intro n hn m hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    induction d with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    | succ d ih =>
      have hstep := hmono (n + d) (by omega)
      filter_upwards [ih, hstep] with x h1 h2
      exact h1.trans h2
  have hle_target : ∀ n ≥ 1, ∀ᵐ x ∂μ, fn n x ≤ erratumTargetFn x := by
    intro n hn
    have hforall : ∀ᵐ x ∂μ, ∀ m ≥ n, fn n x ≤ fn m x :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hnm ↦ hle_all n hn m hnm
    filter_upwards [hforall, htend] with x hx_mono hx_tend
    exact ge_of_tendsto hx_tend (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hx_mono m hm⟩)
  have hc_zero : ∀ n ≥ 1, ∀ k : Fin n, c n k = 0 := by
    intro n hn k
    let a : ℝ := -Real.pi + 2 * Real.pi * (k : ℝ) / n
    let b : ℝ := -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpi : 0 < Real.pi := Real.pi_pos
    have hab : a < b := by
      dsimp only [a, b]
      have hdiff : -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n -
          (-Real.pi + 2 * Real.pi * (k : ℝ) / n) = 2 * Real.pi / n := by
        field_simp [hnr.ne']; ring
      linarith [show 0 < 2 * Real.pi / n by positivity]
    let S : Set ℝ := Set.Ioo a b ∩ erratumDenseOpen
    have hS_open : IsOpen S := isOpen_Ioo.inter isOpen_erratumDenseOpen
    have hS_ne : S.Nonempty :=
      dense_erratumDenseOpen.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo
        ⟨(a + b) / 2, by linarith, by linarith⟩
    have hS_pos : 0 < volume S := hS_open.measure_pos volume hS_ne
    have hS_sub : S ⊆ Set.Icc (-Real.pi) Real.pi := by
      refine Set.inter_subset_left.trans (Ioo_subset_Icc_self.trans ?_)
      simpa [equalPartInterval_def, a, b] using equalPartInterval_subset_Icc n k
    have hμS_pos : 0 < μ S := by
      dsimp only [μ]
      rwa [Measure.restrict_apply hS_open.measurableSet, Set.inter_eq_left.mpr hS_sub]
    have hex_pt : ∃ x ∈ S, fn n x ≤ erratumTargetFn x := by
      by_contra hnot
      push Not at hnot
      have hsub_null : S ⊆ {x | ¬ (fn n x ≤ erratumTargetFn x)} :=
        fun x hx ↦ not_le_of_gt (hnot x hx)
      have hnull : μ {x | ¬ (fn n x ≤ erratumTargetFn x)} = 0 := ae_iff.mp (hle_target n hn)
      have hle0 : μ S ≤ 0 := hnull ▸ measure_mono hsub_null
      exact (not_le_of_gt hμS_pos) hle0
    obtain ⟨x, hxS, hfx⟩ := hex_pt
    have hfn_eq : fn n x = c n k := sum_indicator_equalPartInterval_eq_on_Ioo hn (c n) k hxS.1
    have hft_eq : erratumTargetFn x = 0 := by
      rw [erratumTargetFn_def, Set.indicator_of_notMem]
      rw [erratumTargetSet_def, Set.mem_sdiff, not_and_or]
      exact Or.inr (not_not.mpr hxS.2)
    have hle0 : c n k ≤ 0 := by linarith
    exact le_antisymm hle0 (hc_bounds n hn k).1
  have hfn_zero : ∀ n ≥ 1, ∀ x, fn n x = 0 := by
    intro n hn x
    dsimp only [fn]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hc_zero n hn k]
  have htarget_ae_zero : ∀ᵐ x ∂μ, erratumTargetFn x = 0 := by
    filter_upwards [htend] with x hx
    have hzero_tend : Filter.Tendsto (fun n ↦ fn n x) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hfn_zero n hn x).symm⟩)
    exact tendsto_nhds_unique hx hzero_tend
  have hint_zero : ∫ x in Set.Icc (-Real.pi) Real.pi, erratumTargetFn x = 0 := by
    rw [MeasureTheory.integral_congr_ae htarget_ae_zero, MeasureTheory.integral_zero]
  have hint_pos : ∫ x in Set.Icc (-Real.pi) Real.pi, erratumTargetFn x =
      2 * Real.pi * erratumTargetAvg := hsrc.integral_eq le_rfl
  have hpos : 0 < 2 * Real.pi * erratumTargetAvg := by positivity [Real.pi_pos]
  linarith

/-- Existential form of the Section 5 monotone step-function disproof (`lines 1031–1069`). -/
theorem erratum_lemma5_exists_monotone_step_disproof :
    ∃ (f : ℝ → ℝ) (s : ℝ),
      Measurable f ∧ 0 < s ∧ s < 1 ∧ IsHeatSource 0 1 s f ∧
      ¬ ∃ c : ∀ n : ℕ, Fin n → ℝ,
        (∀ n ≥ 1, ∀ k : Fin n, 0 ≤ c n k ∧ c n k ≤ 1) ∧
        (∀ n ≥ 1, ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
          (∑ k : Fin n, (equalPartInterval n k).indicator (fun _ ↦ c n k) x) ≤
            ∑ k : Fin (n + 1), (equalPartInterval (n + 1) k).indicator (fun _ ↦ c (n + 1) k) x) ∧
        (∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
          Filter.Tendsto
            (fun n ↦ ∑ k : Fin n, (equalPartInterval n k).indicator (fun _ ↦ c n k) x)
            Filter.atTop (𝓝 (f x))) :=
  ⟨erratumTargetFn, erratumTargetAvg, erratum_lemma5_monotone_step_disproof⟩

end Papers.arxiv_2211_15991

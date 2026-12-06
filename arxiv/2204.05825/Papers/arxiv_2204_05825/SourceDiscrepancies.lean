module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yue, Sotiris A. Tegos, Panagiotis D.
   Diamantoulakis, Zheng Ma, George K. Karagiannidis, "On the Ergodic Rate of Cognitive Radio
   Inspired Uplink Multiple Access", arXiv:2204.05825 (v1), https://arxiv.org/abs/2204.05825.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05825.RSMAAnalysis
public import Papers.arxiv_2204_05825.SICAnalysis

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cumulative Distribution Derivations and Source Formula Comparisons

Formalizes the sum-of-SNRs (`z = γS + γP`) cumulative distribution and density derivation for the
second CR-RSMA integral (`eq. (17)`, ) together with concrete parameter
comparisons between the exact analytical expressions and the verbatim printed expressions in
Yue, Tegos, Diamantoulakis, Ma, and Karagiannidis (`arXiv:2204.05825v1`):

* Cumulative distribution `rsmaJ2CDF` matching the parenthesized sum of double integrals in
  `eq. (17)`, its exact identification with the truncated probability
  `Pr{θP ≤ γP < θP (1 + γS), γS + γP ≤ z}`, its derivative density `rsmaJ2PDF`, the exact
  one-dimensional `z`-integral identity for `crRsmaJ2`, and non-integrability over `(θP, ∞)` when
  `rsmaJ2CDF` is integrated directly without differentiating in `z`.
* Exact vs. printed comparisons under standing positive parameters (`0 < B`, `0 < θP`, `0 < rS`,
  `0 < rP`) for:
  - `phiZPaper` vs. `phiZExact` (`eq. (12)`, ), including derivative
    non-agreement with `rsmaJ1CDF` and concrete parameter values where `phiZPaper < 0`;
  - `crRsmaJ3Paper` vs. `crRsmaJ3` (`eq. (19)`, );
  - `cItemPaper` vs. `cItemExact` (`eq. (13)`, ) in both equal-rate and
    distinct-rate regimes;
  - `crRsmaJ2Paper` vs. `crRsmaJ2` (`eq. (18)`, ) in both equal-rate and
    distinct-rate regimes;
  - `crRsmaPaperApprox` vs. `ergodicRateRSMA` (`eq. (11)`, );
  - `xiPaper` vs. `xiExact` (`eq. (22)`, ) and `crSicPaperApprox` vs.
    `ergodicRateSIC` (`eq. (21)`, );
  - Instantaneous rate equality at both endpoints of `[θP, θP * (1 + γS)]` in connection with
    Proposition 1.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_05825.rsmaJ2CDF`, `Papers.arxiv_2204_05825.rsmaJ2CDF_eq_prob`,
  `Papers.arxiv_2204_05825.rsmaJ2PDF`, `Papers.arxiv_2204_05825.rsmaJ2PDF_eq`,
  `Papers.arxiv_2204_05825.hasDerivAt_rsmaJ2CDF`,
  `Papers.arxiv_2204_05825.hasDerivAt_rsmaJ2Prob`,
  `Papers.arxiv_2204_05825.crRsmaJ2_eq_integral_rsmaJ2PDF`,
  `Papers.arxiv_2204_05825.not_integrableOn_crRsmaJ2_printed`.
* `Papers.arxiv_2204_05825.phiZPaper_ne_phiZExact`,
  `Papers.arxiv_2204_05825.not_hasDerivAt_rsmaJ1CDF_phiZPaper`,
  `Papers.arxiv_2204_05825.phiZPaper_neg_witness`,
  `Papers.arxiv_2204_05825.phiZPaper_neg_pos_z_witness`.
* `Papers.arxiv_2204_05825.crRsmaJ3Paper_lt_crRsmaJ3`,
  `Papers.arxiv_2204_05825.cItemPaper_lt_cItemExact_of_eq`,
  `Papers.arxiv_2204_05825.cItemPaper_gt_cItemExact_of_ne`,
  `Papers.arxiv_2204_05825.cItemPaper_ne_cItemExact`,
  `Papers.arxiv_2204_05825.crRsmaJ2Paper_lt_crRsmaJ2_of_eq`,
  `Papers.arxiv_2204_05825.crRsmaJ2Paper_ne_crRsmaJ2_ne_witness`,
  `Papers.arxiv_2204_05825.not_tendsto_crRsmaPaperApprox_of_eq`,
  `Papers.arxiv_2204_05825.not_tendsto_crRsmaPaperApprox_witness`.
* `Papers.arxiv_2204_05825.crSicJ2PaperQuad`, `Papers.arxiv_2204_05825.crSicPaperApprox`,
  `Papers.arxiv_2204_05825.xiPaper_ne_xiExact_witness`,
  `Papers.arxiv_2204_05825.not_tendsto_crSicJ2PaperQuad`,
  `Papers.arxiv_2204_05825.not_tendsto_crSicPaperApprox_of_eq`,
  `Papers.arxiv_2204_05825.not_tendsto_crSicPaperApprox_witness`.
* `Papers.arxiv_2204_05825.prop1_left_endpoint_eq`,
  `Papers.arxiv_2204_05825.prop1_right_endpoint_eq`.

## Source correspondence

* `ergodic.tex` (`arXiv:2204.05825v1`):
  - `eq. (11)`: `not_tendsto_crRsmaPaperApprox_of_eq`,
    `not_tendsto_crRsmaPaperApprox_witness`.
  - `eq. (12)`: `phiZPaper_ne_phiZExact`,
    `not_hasDerivAt_rsmaJ1CDF_phiZPaper`, `phiZPaper_neg_witness`,
    `phiZPaper_neg_pos_z_witness`.
  - `eq. (13)`: `cItemPaper_lt_cItemExact_of_eq`,
    `cItemPaper_gt_cItemExact_of_ne`, `cItemPaper_ne_cItemExact`.
  - `eq. (17)`: `rsmaJ2CDF`, `rsmaJ2CDF_eq_prob`, `rsmaJ2PDF`,
    `rsmaJ2PDF_eq`, `hasDerivAt_rsmaJ2CDF`, `hasDerivAt_rsmaJ2Prob`,
    `crRsmaJ2_eq_integral_rsmaJ2PDF`, `not_integrableOn_crRsmaJ2_printed`.
  - `eq. (18)`: `crRsmaJ2Paper_lt_crRsmaJ2_of_eq`,
    `crRsmaJ2Paper_lt_crRsmaJ2_ne_witness`, `crRsmaJ2Paper_ne_crRsmaJ2_ne_witness`.
  - `eq. (19)`: `crRsmaJ3Paper_lt_crRsmaJ3`,
    `crRsmaJ3Paper_ne_crRsmaJ3_witness`.
  - `eq. (21)`–`(22)`: `crSicJ2PaperQuad`,
    `crSicPaperApprox`, `xiPaper_ne_xiExact_witness`, `not_tendsto_crSicJ2PaperQuad`,
    `not_tendsto_crSicPaperApprox_of_eq`, `not_tendsto_crSicPaperApprox_witness`.
  - Proposition 1: `prop1_left_endpoint_eq`, `prop1_right_endpoint_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05825

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

section RSMASumOfSnrsDerivation

private lemma hasDerivAt_exp_neg_mul' (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(c * t))) (-c * Real.exp (-(c * x))) x := by
  simp_rw [← neg_mul]
  exact (((hasDerivAt_id' x).const_mul (-c)).exp).congr_deriv (by ring)

private lemma integral_jointSnrDensity_snd (rS rP θP x u : ℝ) :
    ∫ y in θP..u, jointSnrDensity rS rP x y =
      rS * Real.exp (-(rS * x)) * (Real.exp (-(rP * θP)) - Real.exp (-(rP * u))) := by
  have hcont : Continuous (fun y : ℝ ↦ jointSnrDensity rS rP x y) := by
    simp_rw [jointSnrDensity_def]; fun_prop
  have hftc : ∫ y in θP..u, jointSnrDensity rS rP x y =
      (-rS * Real.exp (-(rS * x)) * Real.exp (-(rP * u))) -
        (-rS * Real.exp (-(rS * x)) * Real.exp (-(rP * θP))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ -rS * Real.exp (-(rS * x)) * Real.exp (-(rP * y)))
      (fun y _ ↦ ?_) (hcont.intervalIntegrable θP u)
    refine ((hasDerivAt_exp_neg_mul' rP y).const_mul
      (-rS * Real.exp (-(rS * x)))).congr_deriv ?_
    rw [jointSnrDensity_def]
    ring
  rw [hftc]
  ring

private lemma hasDerivAt_intervalIntegral_comp {g φ : ℝ → ℝ} {φ' z : ℝ}
    (hg : Continuous g) (hφ : HasDerivAt φ φ' z) :
    HasDerivAt (fun w : ℝ ↦ ∫ x in (0 : ℝ)..(φ w), g x) (g (φ z) * φ') z :=
  (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (φ z))
    (hg.stronglyMeasurableAtFilter volume (𝓝 (φ z))) hg.continuousAt).comp z hφ

/-- Parenthesized two-part double integral in the sum-of-SNRs variable `z = γS + γP` on the
intermediate CR-RSMA regime, representing the cumulative probability on `{γS + γP ≤ z}`. -/
@[nolint defsWithUnderscore]
def rsmaJ2CDF (θP rS rP z : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..((z - θP) / (1 + θP)),
      ∫ y in θP..(θP * (x + 1)), jointSnrDensity rS rP x y) +
    (∫ x in ((z - θP) / (1 + θP))..(z - θP),
      ∫ y in θP..(z - x), jointSnrDensity rS rP x y)

/-- Definitional unfolding lemma for `rsmaJ2CDF`. -/
lemma rsmaJ2CDF_def (θP rS rP z : ℝ) :
    rsmaJ2CDF θP rS rP z =
      (∫ x in (0 : ℝ)..((z - θP) / (1 + θP)),
          ∫ y in θP..(θP * (x + 1)), jointSnrDensity rS rP x y) +
        (∫ x in ((z - θP) / (1 + θP))..(z - θP),
          ∫ y in θP..(z - x), jointSnrDensity rS rP x y) :=
  rsmaJ2CDF.eq_1 θP rS rP z

/-- Identification of `rsmaJ2CDF` with the cumulative probability
`Pr{θP ≤ γP < θP * (1 + γS), γS + γP ≤ z}` for `0 < θP`, `0 < rS`, `0 < rP`, and `θP ≤ z`. -/
theorem rsmaJ2CDF_eq_prob {θP rS rP z : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hz : θP ≤ z) :
    rsmaJ2CDF θP rS rP z =
      (jointSnrMeasure rS rP
        {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 + p.2 ≤ z}).toReal := by
  have _ : IsProbabilityMeasure (jointSnrMeasure rS rP) :=
    isProbabilityMeasure_jointSnrMeasure hrS hrP
  let E : Set (ℝ × ℝ) := {p | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 + p.2 ≤ z}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd
          (measurable_const.mul (measurable_const.add measurable_fst))).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  set a : ℝ := (z - θP) / (1 + θP)
  set b : ℝ := z - θP
  have h1θ : 0 < 1 + θP := by linarith
  have hb0 : 0 ≤ b := sub_nonneg.mpr hz
  have ha0 : 0 ≤ a := div_nonneg hb0 h1θ.le
  have hab : a ≤ b := div_le_self hb0 (by linarith)
  symm
  rw [← mul_one (jointSnrMeasure rS rP E).toReal, ← smul_eq_mul, ← Measure.real_def,
    ← setIntegral_const, ← integral_indicator hE]
  rw [integral_jointSnrMeasure_eq_Ioi hrS hrP
    (f := fun x y ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, y))
    ((integrable_const (1 : ℝ)).indicator hE), ← integral_indicator measurableSet_Ioi]
  let g1 : ℝ → ℝ := fun x ↦ ∫ y in θP..(θP * (x + 1)), jointSnrDensity rS rP x y
  let g2 : ℝ → ℝ := fun x ↦ ∫ y in θP..(z - x), jointSnrDensity rS rP x y
  have houter : (Set.Ioi (0 : ℝ)).indicator
        (fun x ↦ ∫ y in Set.Ioi (0 : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ)) (x, y) * jointSnrDensity rS rP x y) =
      (Set.Ioc 0 a).indicator g1 + (Set.Ioc a b).indicator g2 := by
    ext x
    simp only [Pi.add_apply]
    by_cases hx0 : 0 < x
    · rw [Set.indicator_of_mem hx0]
      by_cases hxa : x ≤ a
      · have hmem1 : x ∈ Set.Ioc 0 a := ⟨hx0, hxa⟩
        have hnmem2 : x ∉ Set.Ioc a b := fun h ↦ h.1.not_ge hxa
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnmem2, add_zero]
        have hmul_le : (1 + θP) * x ≤ z - θP := (le_div_iff₀' h1θ).mp hxa
        have hcap : θP * (1 + x) ≤ z - x := by linarith
        have hslice : ∫ y in Set.Ioi (0 : ℝ),
              E.indicator (fun _ ↦ (1 : ℝ)) (x, y) * jointSnrDensity rS rP x y =
            ∫ y in Set.Ico θP (θP * (1 + x)), jointSnrDensity rS rP x y := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ico]
          congr 1; ext y
          by_cases hyθ : θP ≤ y
          · have hy0 : 0 < y := hθP.trans_le hyθ
            by_cases hyhi : y < θP * (1 + x)
            · have hmE : (x, y) ∈ E := ⟨hyθ, hyhi, by linarith⟩
              have hmI : y ∈ Set.Ico θP (θP * (1 + x)) := ⟨hyθ, hyhi⟩
              rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hmE, Set.indicator_of_mem hmI,
                one_mul]
            · have hnmE : (x, y) ∉ E := fun h ↦ hyhi h.2.1
              have hnmI : y ∉ Set.Ico θP (θP * (1 + x)) := fun h ↦ hyhi h.2
              rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hnmE,
                Set.indicator_of_notMem hnmI, zero_mul]
          · have hnmI : y ∉ Set.Ico θP (θP * (1 + x)) := fun h ↦ hyθ h.1
            rw [Set.indicator_of_notMem hnmI]
            by_cases hy0 : 0 < y
            · have hnmE : (x, y) ∉ E := fun h ↦ hyθ h.1
              rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hnmE, zero_mul]
            · rw [Set.indicator_of_notMem hy0]
        rw [hslice, MeasureTheory.integral_Ico_eq_integral_Ioc,
          show 1 + x = x + 1 by ring,
          ← intervalIntegral.integral_of_le (by nlinarith : θP ≤ θP * (x + 1))]
      · have hax : a < x := not_le.mp hxa
        have hnmem1 : x ∉ Set.Ioc 0 a := fun h ↦ hxa h.2
        rw [Set.indicator_of_notMem hnmem1, zero_add]
        by_cases hxb : x ≤ b
        · have hmem2 : x ∈ Set.Ioc a b := ⟨hax, hxb⟩
          rw [Set.indicator_of_mem hmem2]
          have hmul_gt : z - θP < (1 + θP) * x := (div_lt_iff₀' h1θ).mp hax
          have hcap : z - x < θP * (1 + x) := by linarith
          have hzx : θP ≤ z - x := by dsimp only [b] at hxb; linarith
          have hslice : ∫ y in Set.Ioi (0 : ℝ),
                E.indicator (fun _ ↦ (1 : ℝ)) (x, y) * jointSnrDensity rS rP x y =
              ∫ y in Set.Icc θP (z - x), jointSnrDensity rS rP x y := by
            rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
            congr 1; ext y
            by_cases hyθ : θP ≤ y
            · have hy0 : 0 < y := hθP.trans_le hyθ
              by_cases hyhi : y ≤ z - x
              · have hmE : (x, y) ∈ E := ⟨hyθ, by linarith, by linarith⟩
                have hmI : y ∈ Set.Icc θP (z - x) := ⟨hyθ, hyhi⟩
                rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hmE, Set.indicator_of_mem hmI,
                  one_mul]
              · have hnmE : (x, y) ∉ E := fun h ↦ hyhi (by linarith [h.2.2])
                have hnmI : y ∉ Set.Icc θP (z - x) := fun h ↦ hyhi h.2
                rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hnmE,
                  Set.indicator_of_notMem hnmI, zero_mul]
            · have hnmI : y ∉ Set.Icc θP (z - x) := fun h ↦ hyθ h.1
              rw [Set.indicator_of_notMem hnmI]
              by_cases hy0 : 0 < y
              · have hnmE : (x, y) ∉ E := fun h ↦ hyθ h.1
                rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hnmE, zero_mul]
              · rw [Set.indicator_of_notMem hy0]
          rw [hslice, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hzx]
        · have hnmem2 : x ∉ Set.Ioc a b := fun h ↦ hxb h.2
          rw [Set.indicator_of_notMem hnmem2]
          have hbx : z - θP < x := not_le.mp hxb
          trans ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ)
          · refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
            have hnmE : (x, y) ∉ E := fun h ↦ by linarith [h.1, h.2.2]
            rw [Set.indicator_of_notMem hnmE, zero_mul]
          · simp
    · have hnmem1 : x ∉ Set.Ioc 0 a := fun h ↦ hx0 h.1
      have hnmem2 : x ∉ Set.Ioc a b := fun h ↦ hx0 (ha0.trans_lt h.1)
      rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hnmem1,
        Set.indicator_of_notMem hnmem2, add_zero]
  have hg1_cont : Continuous g1 := by
    have hrew : g1 = fun x ↦
        rS * Real.exp (-(rS * x)) *
          (Real.exp (-(rP * θP)) - Real.exp (-(rP * (θP * (x + 1))))) := by
      ext x; exact integral_jointSnrDensity_snd rS rP θP x (θP * (x + 1))
    rw [hrew]; fun_prop
  have hg2_cont : Continuous g2 := by
    have hrew : g2 = fun x ↦
        rS * Real.exp (-(rS * x)) *
          (Real.exp (-(rP * θP)) - Real.exp (-(rP * (z - x)))) := by
      ext x; exact integral_jointSnrDensity_snd rS rP θP x (z - x)
    rw [hrew]; fun_prop
  have hint1 : Integrable ((Set.Ioc 0 a).indicator g1) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (hg1_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hint2 : Integrable ((Set.Ioc a b).indicator g2) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (hg2_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [houter]
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha0,
    ← intervalIntegral.integral_of_le hab, rsmaJ2CDF_def]

/-- Marginal density in `z = γS + γP` on the intermediate CR-RSMA regime, obtained by
differentiating `rsmaJ2CDF` with respect to `z`. -/
@[nolint defsWithUnderscore]
def rsmaJ2PDF (θP rS rP z : ℝ) : ℝ :=
  ∫ x in ((z - θP) / (1 + θP))..(z - θP), jointSnrDensity rS rP x (z - x)

/-- Definitional unfolding lemma for `rsmaJ2PDF`. -/
lemma rsmaJ2PDF_def (θP rS rP z : ℝ) :
    rsmaJ2PDF θP rS rP z =
      ∫ x in ((z - θP) / (1 + θP))..(z - θP), jointSnrDensity rS rP x (z - x) :=
  rsmaJ2PDF.eq_1 θP rS rP z

/-- Explicit elementary closed form of `rsmaJ2PDF` in both equal-rate (`rS = rP`) and
distinct-rate (`rS ≠ rP`) regimes. -/
theorem rsmaJ2PDF_eq (θP rS rP z : ℝ) (h1θ : 1 + θP ≠ 0) :
    rsmaJ2PDF θP rS rP z =
      if rS = rP then
        rP ^ 2 * θP * (z - θP) / (1 + θP) * Real.exp (-(rP * z))
      else
        (rS * rP / (rP - rS)) *
          (Real.exp (-(rS * z + (rP - rS) * θP)) -
            Real.exp (-(((rS + rP * θP) * z + (rP - rS) * θP) / (1 + θP)))) := by
  rw [rsmaJ2PDF_def]
  set a : ℝ := (z - θP) / (1 + θP)
  set b : ℝ := z - θP
  split_ifs with heq
  · subst heq
    have hcongr : (fun x : ℝ ↦ jointSnrDensity rS rS x (z - x)) =
        fun _ : ℝ ↦ rS ^ 2 * Real.exp (-(rS * z)) := by
      ext x
      rw [jointSnrDensity_def, mul_assoc (rS * rS), ← Real.exp_add]
      ring_nf
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [a, b]
    field_simp [h1θ]
    ring
  · have hsub : rP - rS ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    let F : ℝ → ℝ := fun x ↦
      (rS * rP / (rP - rS)) * Real.exp (-(rP * z) + (rP - rS) * x)
    have hftc : ∫ x in a..b, jointSnrDensity rS rP x (z - x) = F b - F a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ ?_)
        (Continuous.intervalIntegrable (by simp_rw [jointSnrDensity_def]; fun_prop) a b)
      have hlin : HasDerivAt (fun t : ℝ ↦ -(rP * z) + (rP - rS) * t) (rP - rS) x := by
        simpa using ((hasDerivAt_id' x).const_mul (rP - rS)).const_add (-(rP * z))
      refine ((hlin.exp).const_mul (rS * rP / (rP - rS))).congr_deriv ?_
      rw [jointSnrDensity_def, mul_assoc (rS * rP), ← Real.exp_add]
      have hexp : Real.exp (-(rP * z) + (rP - rS) * x) =
          Real.exp (-(rS * x) + -(rP * (z - x))) := by congr 1; ring
      rw [hexp]
      field_simp [hsub]
    rw [hftc]
    dsimp only [F, a, b]
    have hexp_b : -(rP * z) + (rP - rS) * (z - θP) = -(rS * z + (rP - rS) * θP) := by ring
    have hexp_a : -(rP * z) + (rP - rS) * ((z - θP) / (1 + θP)) =
        -(((rS + rP * θP) * z + (rP - rS) * θP) / (1 + θP)) := by
      field_simp [h1θ]; ring
    rw [hexp_b, hexp_a]
    ring

/-- Differentiation identity `d/dz (rsmaJ2CDF θP rS rP z) = rsmaJ2PDF θP rS rP z` for `0 < θP`. -/
theorem hasDerivAt_rsmaJ2CDF {θP rS rP z : ℝ} (hθP : 0 < θP) :
    HasDerivAt (rsmaJ2CDF θP rS rP) (rsmaJ2PDF θP rS rP z) z := by
  have h1θ : 1 + θP ≠ 0 := (by linarith : 0 < 1 + θP).ne'
  let H1 : ℝ → ℝ := fun x ↦
    rS * Real.exp (-(rS * x)) *
      (Real.exp (-(rP * θP)) - Real.exp (-(rP * (θP * (x + 1)))))
  let gA : ℝ → ℝ := fun x ↦ rS * Real.exp (-(rS * x))
  let gB : ℝ → ℝ := fun x ↦ rS * Real.exp ((rP - rS) * x)
  have hH1_cont : Continuous H1 := by dsimp only [H1]; fun_prop
  have hgA_cont : Continuous gA := by dsimp only [gA]; fun_prop
  have hgB_cont : Continuous gB := by dsimp only [gB]; fun_prop
  let G : ℝ → ℝ := fun w ↦
    (∫ x in (0 : ℝ)..((w - θP) / (1 + θP)), H1 x) +
      Real.exp (-(rP * θP)) *
        ((∫ x in (0 : ℝ)..(w - θP), gA x) -
          ∫ x in (0 : ℝ)..((w - θP) / (1 + θP)), gA x) -
      Real.exp (-(rP * w)) *
        ((∫ x in (0 : ℝ)..(w - θP), gB x) -
          ∫ x in (0 : ℝ)..((w - θP) / (1 + θP)), gB x)
  have hCDF_eq : rsmaJ2CDF θP rS rP = G := by
    ext w
    rw [rsmaJ2CDF_def]
    set aw : ℝ := (w - θP) / (1 + θP)
    set bw : ℝ := w - θP
    have hi1 : ∫ x in (0 : ℝ)..aw, (∫ y in θP..(θP * (x + 1)), jointSnrDensity rS rP x y) =
        ∫ x in (0 : ℝ)..aw, H1 x :=
      intervalIntegral.integral_congr fun x _ ↦
        integral_jointSnrDensity_snd rS rP θP x (θP * (x + 1))
    have hi2_inner : ∀ x : ℝ, ∫ y in θP..(w - x), jointSnrDensity rS rP x y =
        Real.exp (-(rP * θP)) * gA x - Real.exp (-(rP * w)) * gB x := fun x ↦ by
      rw [integral_jointSnrDensity_snd rS rP θP x (w - x)]
      dsimp only [gA, gB]
      have hexp : Real.exp (-(rS * x)) * Real.exp (-(rP * (w - x))) =
          Real.exp (-(rP * w)) * Real.exp ((rP - rS) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination -rS * hexp
    have hi2 : ∫ x in aw..bw, (∫ y in θP..(w - x), jointSnrDensity rS rP x y) =
        Real.exp (-(rP * θP)) * ((∫ x in (0 : ℝ)..bw, gA x) - ∫ x in (0 : ℝ)..aw, gA x) -
          Real.exp (-(rP * w)) * ((∫ x in (0 : ℝ)..bw, gB x) - ∫ x in (0 : ℝ)..aw, gB x) := by
      have hcongr : ∫ x in aw..bw, (∫ y in θP..(w - x), jointSnrDensity rS rP x y) =
          ∫ x in aw..bw, (Real.exp (-(rP * θP)) * gA x - Real.exp (-(rP * w)) * gB x) :=
        intervalIntegral.integral_congr fun x _ ↦ hi2_inner x
      rw [hcongr, intervalIntegral.integral_sub
        ((hgA_cont.intervalIntegrable aw bw).const_mul _)
        ((hgB_cont.intervalIntegrable aw bw).const_mul _),
        intervalIntegral.integral_const_mul (Real.exp (-(rP * θP))) gA,
        intervalIntegral.integral_const_mul (Real.exp (-(rP * w))) gB,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hgA_cont.intervalIntegrable 0 aw) (hgA_cont.intervalIntegrable aw bw),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hgB_cont.intervalIntegrable 0 aw) (hgB_cont.intervalIntegrable aw bw)]
      ring
    rw [hi1, hi2]
    dsimp only [G, aw, bw]
    ring
  rw [hCDF_eq]
  have hda : HasDerivAt (fun w : ℝ ↦ (w - θP) / (1 + θP)) (1 / (1 + θP)) z := by
    simpa [one_div] using ((hasDerivAt_id' z).sub_const θP).div_const (1 + θP)
  have hdb : HasDerivAt (fun w : ℝ ↦ w - θP) 1 z :=
    (hasDerivAt_id' z).sub_const θP
  have hd_H1 := hasDerivAt_intervalIntegral_comp hH1_cont hda
  have hd_gA_b := hasDerivAt_intervalIntegral_comp hgA_cont hdb
  have hd_gA_a := hasDerivAt_intervalIntegral_comp hgA_cont hda
  have hd_gB_b := hasDerivAt_intervalIntegral_comp hgB_cont hdb
  have hd_gB_a := hasDerivAt_intervalIntegral_comp hgB_cont hda
  have hd_exp : HasDerivAt (fun w : ℝ ↦ Real.exp (-(rP * w)))
      (-rP * Real.exp (-(rP * z))) z :=
    hasDerivAt_exp_neg_mul' rP z
  have hd_all :=
    (hd_H1.fun_add ((hd_gA_b.fun_sub hd_gA_a).const_mul (Real.exp (-(rP * θP))))).fun_sub
      (hd_exp.fun_mul (hd_gB_b.fun_sub hd_gB_a))
  refine hd_all.congr_deriv ?_
  set a : ℝ := (z - θP) / (1 + θP)
  set b : ℝ := z - θP
  have hJB : (∫ x in (0 : ℝ)..b, gB x) - (∫ x in (0 : ℝ)..a, gB x) = ∫ x in a..b, gB x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgB_cont.intervalIntegrable 0 a) (hgB_cont.intervalIntegrable a b)]
    ring
  have hPDF : rsmaJ2PDF θP rS rP z = rP * Real.exp (-(rP * z)) * ∫ x in a..b, gB x := by
    rw [rsmaJ2PDF_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [gB]
    rw [jointSnrDensity_def]
    have hexp : Real.exp (-(rS * x)) * Real.exp (-(rP * (z - x))) =
        Real.exp (-(rP * z)) * Real.exp ((rP - rS) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination rS * rP * hexp
  have ha_id : θP * (a + 1) = z - a := by
    dsimp only [a]; field_simp [h1θ]; ring
  have hexp_a : Real.exp (-(rP * z)) * Real.exp ((rP - rS) * a) =
      Real.exp (-(rS * a)) * Real.exp (-(rP * (z - a))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_b : Real.exp (-(rP * z)) * Real.exp ((rP - rS) * b) =
      Real.exp (-(rS * b)) * Real.exp (-(rP * θP)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [b]; ring
  rw [hJB, hPDF]
  dsimp only [H1, gA, gB]
  rw [ha_id]
  linear_combination
    (rS / (1 + θP)) * hexp_a - rS * hexp_b

/-- Differentiation of the cumulative probability
`w ↦ Pr{θP ≤ γP < θP * (1 + γS), γS + γP ≤ w}` on `(θP, ∞)` yields `rsmaJ2PDF θP rS rP z`. -/
theorem hasDerivAt_rsmaJ2Prob {θP rS rP z : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hz : θP < z) :
    HasDerivAt
      (fun w : ℝ ↦
        (jointSnrMeasure rS rP
          {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 + p.2 ≤ w}).toReal)
      (rsmaJ2PDF θP rS rP z) z := by
  refine (hasDerivAt_rsmaJ2CDF hθP).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with w (hw : θP < w)
  exact (rsmaJ2CDF_eq_prob hθP hrS hrP hw.le).symm

/-- Exact one-dimensional `z`-integral representation of `crRsmaJ2` against `rsmaJ2PDF` on
`(θP, ∞)` for `0 < B`, `0 < θP`, `0 < rS`, and `0 < rP`. -/
theorem crRsmaJ2_eq_integral_rsmaJ2PDF {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ2 B θP rS rP =
      ∫ z in Set.Ioi θP, B * Real.logb 2 ((1 + z) / (1 + θP)) * rsmaJ2PDF θP rS rP z := by
  let S2 : Set (ℝ × ℝ) := {p | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)}
  have hS2 : MeasurableSet S2 :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd
        (measurable_const.mul (measurable_const.add measurable_fst)))
  let f2 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP))
  have hint2 : Integrable (S2.indicator f2) (jointSnrMeasure rS rP) := by
    refine ((integrable_suRateRSMA_jointSnrMeasure hB hθP hrS hrP).indicator hS2).congr ?_
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    by_cases hpS : p ∈ S2
    · rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpS,
        suRateRSMA_eq_piecewise hθP hp.1.le hp.2.le]
      simp only [not_lt.mpr hpS.1, hpS.2, ↓reduceIte, f2]
    · rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpS]
  rw [crRsmaJ2_def, ← integral_indicator hS2,
    integral_jointSnrMeasure_eq_Ioi hrS hrP
      (f := fun x y ↦ S2.indicator f2 (x, y)) hint2]
  let T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ θP + p.1 ≤ p.2 ∧ p.2 < θP * (1 + p.1) + p.1}
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le (measurable_const.add measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_const.mul (measurable_const.add measurable_fst)).add measurable_fst)))
  let K : ℝ → ℝ → ℝ := fun x z ↦
    T.indicator
      (fun p ↦ B * Real.logb 2 ((1 + p.2) / (1 + θP)) *
        jointSnrDensity rS rP p.1 (p.2 - p.1)) (x, z)
  have hshift_x : ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        S2.indicator f2 (x, y) * jointSnrDensity rS rP x y =
      ∫ x in Set.Ioi (0 : ℝ), ∫ z in Set.Ioi θP, K x z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_sub_right_eq_self
        (fun y ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun u ↦ S2.indicator f2 (x, u) * jointSnrDensity rS rP x u) y) x]
    congr 1; ext z
    by_cases hzθ : θP < z
    · rw [Set.indicator_of_mem (s := Set.Ioi θP) hzθ]
      by_cases hlo : θP + x ≤ z
      · have hzx_pos : z - x ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr (by linarith)
        rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hzx_pos]
        by_cases hhi : z < θP * (1 + x) + x
        · have hmS : (x, z - x) ∈ S2 := ⟨by linarith, by linarith⟩
          have hmT : (x, z) ∈ T := ⟨hx, hlo, hhi⟩
          dsimp only [K, f2]
          rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmT,
            show 1 + x + (z - x) = 1 + z by ring]
        · have hnmS : (x, z - x) ∉ S2 := fun h ↦ hhi (by linarith [h.2])
          have hnmT : (x, z) ∉ T := fun h ↦ hhi h.2.2
          dsimp only [K]
          rw [Set.indicator_of_notMem hnmS, zero_mul, Set.indicator_of_notMem hnmT]
      · have hnmT : (x, z) ∉ T := fun h ↦ hlo h.2.1
        dsimp only [K]
        rw [Set.indicator_of_notMem hnmT]
        by_cases hzx_pos : 0 < z - x
        · have hnmS : (x, z - x) ∉ S2 := fun h ↦ hlo (by linarith [h.1])
          rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hzx_pos,
            Set.indicator_of_notMem hnmS, zero_mul]
        · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hzx_pos]
    · rw [Set.indicator_of_notMem (s := Set.Ioi θP) hzθ]
      by_cases hzx_pos : 0 < z - x
      · have hnmS : (x, z - x) ∉ S2 := fun h ↦ hzθ (by linarith [h.1])
        rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hzx_pos,
          Set.indicator_of_notMem hnmS, zero_mul]
      · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hzx_pos]
  rw [hshift_x]
  let μX : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let μZ : Measure ℝ := volume.restrict (Set.Ioi θP)
  set δ : ℝ := min (rS / 2) rP
  have hδ : 0 < δ := lt_min (half_pos hrS) hrP
  have hint_prod : Integrable (Function.uncurry K) (μX.prod μZ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let C : ℝ := (B / Real.log 2) * rS * rP
    have hintX : Integrable (fun x : ℝ ↦ C * (x * Real.exp (-((rS / 2) * x)))) μX := by
      have hr4 : 0 < rS / 4 := by linarith
      have hexp4 : Integrable (fun x : ℝ ↦ C * ((4 / rS) * Real.exp (-((rS / 4) * x)))) μX :=
        (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr4) 0).congr_fun
          (fun x _ ↦ by simp only [neg_mul]) measurableSet_Ioi).const_mul (4 / rS)).const_mul C
      refine hexp4.mono'
        (by fun_prop : Measurable (fun x : ℝ ↦
          C * (x * Real.exp (-((rS / 2) * x))))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg hx.le (Real.exp_nonneg _)))]
      refine mul_le_mul_of_nonneg_left ?_ hC
      have h1 : ((rS / 4) * x + 1) * Real.exp (-((rS / 4) * x)) ≤ 1 := by
        calc ((rS / 4) * x + 1) * Real.exp (-((rS / 4) * x))
            ≤ Real.exp ((rS / 4) * x) * Real.exp (-((rS / 4) * x)) :=
              mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : x * Real.exp (-((rS / 4) * x)) ≤ 4 / rS := by
        have h1' : (rS / 4) * (x * Real.exp (-((rS / 4) * x))) ≤ 1 := by
          linarith [Real.exp_nonneg (-((rS / 4) * x))]
        calc x * Real.exp (-((rS / 4) * x))
            = (4 / rS) * ((rS / 4) * (x * Real.exp (-((rS / 4) * x)))) := by
              field_simp [hrS.ne']
          _ ≤ (4 / rS) * 1 := mul_le_mul_of_nonneg_left h1' (by positivity)
          _ = 4 / rS := mul_one _
      calc x * Real.exp (-((rS / 2) * x))
          = (x * Real.exp (-((rS / 4) * x))) * Real.exp (-((rS / 4) * x)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (4 / rS) * Real.exp (-((rS / 4) * x)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    have hintZ : Integrable (fun z : ℝ ↦ Real.exp (-(δ * z))) μZ :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) θP).congr_fun
        (fun z _ ↦ by simp only [neg_mul]) measurableSet_Ioi
    have hmeasK : Measurable (Function.uncurry K) := by
      have hbase : Measurable (fun p : ℝ × ℝ ↦
          B * (Real.log ((1 + p.2) / (1 + θP)) / Real.log 2) *
            (rS * rP * Real.exp (-(rS * p.1)) * Real.exp (-(rP * (p.2 - p.1))))) := by
        fun_prop
      have hK_eq : Function.uncurry K = T.indicator (fun p : ℝ × ℝ ↦
          B * (Real.log ((1 + p.2) / (1 + θP)) / Real.log 2) *
            (rS * rP * Real.exp (-(rS * p.1)) * Real.exp (-(rP * (p.2 - p.1))))) := by
        ext ⟨x, z⟩
        by_cases hm : (x, z) ∈ T
        · simp [Function.uncurry_apply_pair, K, hm, Real.logb, jointSnrDensity_def]
        · simp [Function.uncurry_apply_pair, K, hm]
      rw [hK_eq]
      exact hbase.indicator hT
    have haeXZ : ∀ᵐ p : ℝ × ℝ ∂(μX.prod μZ), 0 < p.1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact ae_of_all _ fun _ ↦ hx
    refine (hintX.mul_prod hintZ).mono' hmeasK.aestronglyMeasurable ?_
    filter_upwards [haeXZ] with ⟨x, z⟩ (hx_pos : 0 < x)
    dsimp only [Function.uncurry_apply_pair, K]
    by_cases hm : (x, z) ∈ T
    · rw [Set.indicator_of_mem hm]
      have hlo : θP + x ≤ z := hm.2.1
      have hhi : z < θP * (1 + x) + x := hm.2.2
      have h1θ : 0 < 1 + θP := by linarith
      have harg_ge : 1 ≤ (1 + z) / (1 + θP) := (one_le_div h1θ).mpr (by linarith)
      have harg_le : (1 + z) / (1 + θP) ≤ 1 + x := (div_le_iff₀ h1θ).mpr (by linarith)
      have hrate_nn : 0 ≤ B * Real.logb 2 ((1 + z) / (1 + θP)) :=
        mul_nonneg hB.le (Real.logb_nonneg (by norm_num) harg_ge)
      have hrate_le : B * Real.logb 2 ((1 + z) / (1 + θP)) ≤ (B / Real.log 2) * x :=
        (mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_le) hB.le).trans
          (mul_logb_one_add_le hB.le hx_pos.le)
      have hnonneg : 0 ≤ B * Real.logb 2 ((1 + z) / (1 + θP)) *
          jointSnrDensity rS rP x (z - x) :=
        mul_nonneg hrate_nn (jointSnrDensity_nonneg hrS hrP x (z - x))
      rw [Real.norm_of_nonneg hnonneg]
      have hδ1 : δ ≤ rS / 2 := min_le_left _ _
      have hδ2 : δ ≤ rP := min_le_right _ _
      have hexp_ineq : -(rS * x) + -(rP * (z - x)) ≤ -((rS / 2) * x) + -(δ * z) := by
        have h1 : δ * x ≤ (rS / 2) * x := mul_le_mul_of_nonneg_right hδ1 hx_pos.le
        have h2 : δ * (z - x) ≤ rP * (z - x) :=
          mul_le_mul_of_nonneg_right hδ2 (by linarith)
        linarith
      have hdens_le : jointSnrDensity rS rP x (z - x) ≤
          rS * rP * Real.exp (-((rS / 2) * x)) * Real.exp (-(δ * z)) := by
        rw [jointSnrDensity_def, mul_assoc (rS * rP), ← Real.exp_add,
          mul_assoc (rS * rP), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ineq) (by positivity)
      calc B * Real.logb 2 ((1 + z) / (1 + θP)) * jointSnrDensity rS rP x (z - x)
          ≤ ((B / Real.log 2) * x) *
              (rS * rP * Real.exp (-((rS / 2) * x)) * Real.exp (-(δ * z))) :=
            mul_le_mul hrate_le hdens_le (jointSnrDensity_nonneg hrS hrP _ _)
              (mul_nonneg (div_nonneg hB.le hlog2.le) hx_pos.le)
        _ = C * (x * Real.exp (-((rS / 2) * x))) * Real.exp (-(δ * z)) := by
            dsimp only [C]; ring
    · rw [Set.indicator_of_notMem hm, norm_zero]
      exact mul_nonneg
        (mul_nonneg (by dsimp only [C]; positivity)
          (mul_nonneg hx_pos.le (Real.exp_nonneg _)))
        (Real.exp_nonneg _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : θP < z) ↦ ?_
  have h1θ : 0 < 1 + θP := by linarith
  set a : ℝ := (z - θP) / (1 + θP)
  set b : ℝ := z - θP
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hz) h1θ
  have hab : a ≤ b := div_le_self (sub_nonneg.mpr hz.le) (by linarith)
  have hslice : ∫ x in Set.Ioi (0 : ℝ), K x z =
      ∫ x in Set.Ioc a b,
        B * Real.logb 2 ((1 + z) / (1 + θP)) * jointSnrDensity rS rP x (z - x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext x
    dsimp only [K]
    by_cases hxa : a < x
    · have hx0 : 0 < x := ha_pos.trans hxa
      have hmul_gt : z - θP < (1 + θP) * x := (div_lt_iff₀' h1θ).mp hxa
      by_cases hxb : x ≤ b
      · have hmT : (x, z) ∈ T := ⟨hx0, by dsimp only [b] at hxb; linarith, by linarith⟩
        have hmI : x ∈ Set.Ioc a b := ⟨hxa, hxb⟩
        rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hmT, Set.indicator_of_mem hmI]
      · have hnmT : (x, z) ∉ T := fun h ↦ hxb (by dsimp only [b]; linarith [h.2.1])
        have hnmI : x ∉ Set.Ioc a b := fun h ↦ hxb h.2
        rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hnmT,
          Set.indicator_of_notMem hnmI]
    · have hnmI : x ∉ Set.Ioc a b := fun h ↦ hxa h.1
      rw [Set.indicator_of_notMem hnmI]
      by_cases hx0 : 0 < x
      · have hmul_le : (1 + θP) * x ≤ z - θP := (le_div_iff₀' h1θ).mp (not_lt.mp hxa)
        have hnmT : (x, z) ∉ T := fun h ↦ by linarith [h.2.2]
        rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hnmT]
      · rw [Set.indicator_of_notMem hx0]
  rw [hslice, integral_const_mul, ← intervalIntegral.integral_of_le hab, rsmaJ2PDF_def]

/-- Without differentiating with respect to `z`, the integrand multiplying `rsmaJ2CDF` fails to be
integrable on `(θP, ∞)` for any positive parameters `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`. -/
theorem not_integrableOn_crRsmaJ2_printed {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ¬ IntegrableOn
      (fun z : ℝ ↦ B * Real.logb 2 ((1 + z) / (1 + θP)) * rsmaJ2CDF θP rS rP z)
      (Set.Ioi θP) := by
  intro hint
  set z0 : ℝ := 2 * θP + 1
  have hz0_gt : θP < z0 := by dsimp only [z0]; linarith
  have hint_sub : IntegrableOn
      (fun z : ℝ ↦ B * Real.logb 2 ((1 + z) / (1 + θP)) * rsmaJ2CDF θP rS rP z)
      (Set.Ioi z0) :=
    hint.mono_set (Set.Ioi_subset_Ioi hz0_gt.le)
  have hsub_exp_pos :
      0 < Real.exp (-(rP * θP)) - Real.exp (-(rP * (θP * (3 / 2)))) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [mul_pos hrP hθP]))
  set d0 : ℝ := rS * Real.exp (-rS) *
    (Real.exp (-(rP * θP)) - Real.exp (-(rP * (θP * (3 / 2)))))
  have hd0_pos : 0 < d0 := mul_pos (mul_pos hrS (Real.exp_pos _)) hsub_exp_pos
  let H1 : ℝ → ℝ := fun x ↦
    rS * Real.exp (-(rS * x)) *
      (Real.exp (-(rP * θP)) - Real.exp (-(rP * (θP * (x + 1)))))
  have hH1_cont : Continuous H1 := by dsimp only [H1]; fun_prop
  have hH1_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ H1 x := fun x hx ↦ by
    dsimp only [H1]
    refine mul_nonneg (mul_nonneg hrS.le (Real.exp_nonneg _)) (sub_nonneg.mpr ?_)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hrP hθP])
  have hc_le : ∀ z ∈ Set.Ioi z0,
      B * (d0 / 2) ≤ B * Real.logb 2 ((1 + z) / (1 + θP)) * rsmaJ2CDF θP rS rP z := by
    intro z (hz : z0 < z)
    have h1θ : 0 < 1 + θP := by linarith
    have hcdf_ge : d0 / 2 ≤ rsmaJ2CDF θP rS rP z := by
      rw [rsmaJ2CDF_def]
      set a : ℝ := (z - θP) / (1 + θP)
      set b : ℝ := z - θP
      have ha1 : 1 ≤ a := (one_le_div h1θ).mpr (by dsimp only [z0] at hz; linarith)
      have hab : a ≤ b := div_le_self (by dsimp only [z0] at hz; linarith) (by linarith)
      have hi2_nn : 0 ≤ ∫ x in a..b, ∫ y in θP..(z - x), jointSnrDensity rS rP x y := by
        refine intervalIntegral.integral_nonneg hab fun x hx ↦ ?_
        rw [integral_jointSnrDensity_snd rS rP θP x (z - x)]
        have hzx : θP ≤ z - x := by dsimp only [b] at hx; linarith [hx.2]
        exact mul_nonneg (mul_nonneg hrS.le (Real.exp_nonneg _))
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
      have hi1_eq : ∫ x in (0 : ℝ)..a, (∫ y in θP..(θP * (x + 1)), jointSnrDensity rS rP x y) =
          (∫ x in (0 : ℝ)..(1 / 2), H1 x) + (∫ x in (1 / 2 : ℝ)..1, H1 x) +
            (∫ x in (1 : ℝ)..a, H1 x) := by
        have hc : ∫ x in (0 : ℝ)..a, (∫ y in θP..(θP * (x + 1)), jointSnrDensity rS rP x y) =
            ∫ x in (0 : ℝ)..a, H1 x :=
          intervalIntegral.integral_congr fun x _ ↦
            integral_jointSnrDensity_snd rS rP θP x (θP * (x + 1))
        rw [hc,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hH1_cont.intervalIntegrable 0 1) (hH1_cont.intervalIntegrable 1 a),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hH1_cont.intervalIntegrable 0 (1 / 2)) (hH1_cont.intervalIntegrable (1 / 2) 1)]
      have hpart1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), H1 x :=
        intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ hH1_nn x hx.1
      have hpart3 : 0 ≤ ∫ x in (1 : ℝ)..a, H1 x :=
        intervalIntegral.integral_nonneg ha1 fun x hx ↦ hH1_nn x (by linarith [hx.1])
      have hpart2 : d0 / 2 ≤ ∫ x in (1 / 2 : ℝ)..1, H1 x := by
        have hmono := intervalIntegral.integral_mono_on (a := (1 / 2 : ℝ)) (b := 1)
          (by norm_num) (intervalIntegrable_const (μ := volume) (c := d0))
          (hH1_cont.intervalIntegrable (1 / 2) 1) fun x hx ↦ by
            dsimp only [d0, H1]
            have hexp1 : Real.exp (-rS) ≤ Real.exp (-(rS * x)) :=
              Real.exp_le_exp.mpr (by nlinarith [hx.2])
            have hexp2 : Real.exp (-(rP * (θP * (x + 1)))) ≤
                Real.exp (-(rP * (θP * (3 / 2)))) :=
              Real.exp_le_exp.mpr (by nlinarith [hx.1, mul_pos hrP hθP])
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hrS.le)
              (by linarith) hsub_exp_pos.le (by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith
      linarith
    have hlog_ge : 1 ≤ Real.logb 2 ((1 + z) / (1 + θP)) := by
      have hdiv2 : 2 ≤ (1 + z) / (1 + θP) :=
        (le_div_iff₀ h1θ).mpr (by dsimp only [z0] at hz; linarith)
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((1 + z) / (1 + θP)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hdiv2
    calc B * (d0 / 2)
        = (B * 1) * (d0 / 2) := by ring
      _ ≤ (B * Real.logb 2 ((1 + z) / (1 + θP))) * rsmaJ2CDF θP rS rP z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_ge hB.le) hcdf_ge (by positivity)
            (mul_nonneg hB.le (zero_le_one.trans hlog_ge))
  have hint_const : IntegrableOn (fun _ : ℝ ↦ B * (d0 / 2)) (Set.Ioi z0) := by
    refine hint_sub.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hle := hc_le z hz
    have hpos : 0 < B * (d0 / 2) := mul_pos hB (half_pos hd0_pos)
    rw [Real.norm_of_nonneg hpos.le]
    exact hle
  rw [IntegrableOn, integrable_const_iff, isFiniteMeasure_restrict] at hint_const
  rcases hint_const with hzero | hne_top
  · exact (mul_pos hB (half_pos hd0_pos)).ne' hzero
  · exact hne_top Real.volume_Ioi

end RSMASumOfSnrsDerivation

section SourceDiscrepancyWitnesses

/-- Whenever `0 < rS`, `0 < rP`, `0 ≤ z`, `rS ≠ rP`, and `(1 + θP) * z ≠ θP`, the printed density
expression `phiZPaper θP rS rP z` differs from the exact derivative `phiZExact θP rS rP z`. -/
theorem phiZPaper_ne_phiZExact {θP rS rP z : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) (hz0 : 0 ≤ z)
    (hne : rS ≠ rP) (hz : (1 + θP) * z ≠ θP) :
    phiZPaper θP rS rP z ≠ phiZExact θP rS rP z := by
  intro heq
  have hden : 0 < rP + rS * z := by positivity
  have hdiff : phiZPaper θP rS rP z - phiZExact θP rS rP z =
      -(rP * rS / (rP + rS * z) ^ 2) *
        (Real.exp (-(rS * θP + rP * (1 + θP) * z)) -
          Real.exp (-(rP * θP + rS * (1 + θP) * z))) := by
    rw [phiZPaper_def, phiZExact_def]
    have h1 : Real.exp (-(rS * θP)) * Real.exp (-(rP * (1 + θP) * z)) =
        Real.exp (-(rS * θP + rP * (1 + θP) * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) =
        Real.exp (-(rP * θP + rS * (1 + θP) * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination
      -(rP * rS / (rP + rS * z) ^ 2) * h1 + (rP * rS / (rP + rS * z) ^ 2) * h2
  rw [heq, sub_self] at hdiff
  have hpref_ne : -(rP * rS / (rP + rS * z) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_pos hrP hrS).ne' (pow_ne_zero 2 hden.ne'))
  have hexp_eq : Real.exp (-(rS * θP + rP * (1 + θP) * z)) =
      Real.exp (-(rP * θP + rS * (1 + θP) * z)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left hpref_ne)
  have harg_eq := Real.exp_injective hexp_eq
  have hfac : (rS - rP) * (θP - (1 + θP) * z) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hr | hθ
  · exact hne (sub_eq_zero.mp hr)
  · exact hz (sub_eq_zero.mp hθ).symm

/-- At `(θP, rS, rP, z) = (1, 1, 2, 1)`, `rsmaJ1CDF 1 1 2` does not have derivative
`phiZPaper 1 1 2 1`. -/
theorem not_hasDerivAt_rsmaJ1CDF_phiZPaper :
    ¬ HasDerivAt (rsmaJ1CDF 1 1 2) (phiZPaper 1 1 2 1) 1 := by
  intro h
  have hexact := hasDerivAt_rsmaJ1CDF (θP := 1) (rS := 1) (rP := 2) (z := 1)
    one_pos one_pos two_pos one_pos
  exact phiZPaper_ne_phiZExact one_pos two_pos zero_le_one (by norm_num) (by norm_num)
    (h.unique hexact)

/-- Concrete positive-parameter witness `(θP, rS, rP, z) = (2, 1 / 20, 1 / 10, 0)` where
`phiZPaper` takes a strictly negative value. -/
theorem phiZPaper_neg_witness :
    phiZPaper 2 (1 / 20) (1 / 10) 0 < 0 := by
  rw [phiZPaper_def]
  norm_num
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  have h2 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
    linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
  linarith

/-- Concrete strictly positive witness `(θP, rS, rP, z) = (2, 1 / 20, 1 / 10, 1 / 100)` on
`(0, ∞)` where `phiZPaper` takes a strictly negative value. -/
theorem phiZPaper_neg_pos_z_witness :
    phiZPaper 2 (1 / 20) (1 / 10) (1 / 100) < 0 := by
  rw [phiZPaper_def]
  norm_num
  simp only [mul_assoc]
  rw [← Real.exp_add, ← Real.exp_add]
  norm_num
  have h0 : Real.exp (-1 / 2000) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  have h1 : (897 / 1000 : ℝ) ≤ Real.exp (-103 / 1000) := by
    linarith [Real.add_one_le_exp (-103 / 1000 : ℝ)]
  have h2 : (1597 / 2000 : ℝ) ≤ Real.exp (-403 / 2000) := by
    linarith [Real.add_one_le_exp (-403 / 2000 : ℝ)]
  linarith

/-- For all positive parameters `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`, the printed third-term
expression `crRsmaJ3Paper` is strictly smaller than the exact integral `crRsmaJ3`. -/
theorem crRsmaJ3Paper_lt_crRsmaJ3 {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ3Paper B θP rS rP < crRsmaJ3 B θP rS rP := by
  rw [crRsmaJ3_eq_exact hB hθP hrS hrP, crRsmaJ3Paper_def, crRsmaJ3Exact_def,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rS + rP * θP)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS)) := by positivity
  have hE : 0 < Real.expIntegralE1 (rS + rP * θP) := Real.expIntegralE1_pos (by positivity)
  have hexp : Real.exp (-(rP * θP) + rS) < Real.exp (rP * θP + rS) :=
    Real.exp_lt_exp.mpr (by nlinarith [mul_pos hrP hθP])
  have hrew : -B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS)) *
        Real.exp (-(rP * θP) + rS) * -Real.expIntegralE1 (rS + rP * θP) =
      (B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
        Real.exp (-(rP * θP) + rS) * Real.expIntegralE1 (rS + rP * θP) := by ring
  rw [hrew]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp hK) hE

/-- Concrete unit-parameter witness `crRsmaJ3Paper 1 1 1 1 ≠ crRsmaJ3 1 1 1 1`. -/
theorem crRsmaJ3Paper_ne_crRsmaJ3_witness :
    crRsmaJ3Paper 1 1 1 1 ≠ crRsmaJ3 1 1 1 1 :=
  (crRsmaJ3Paper_lt_crRsmaJ3 one_pos one_pos one_pos one_pos).ne

/-- In the equal-rate regime `rS = rP`, `cItemPaper B θP rP rP` is strictly smaller than
`cItemExact B θP rP rP` for all `0 < θP` and `0 < rP`. -/
theorem cItemPaper_lt_cItemExact_of_eq {B θP rP : ℝ} (hθP : 0 < θP) (hrP : 0 < rP) :
    cItemPaper B θP rP rP < cItemExact B θP rP rP := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1θ : 0 < 1 + θP := by linarith
  have harg : 0 < rP * (θP + 1) := by positivity
  rw [cItemPaper_of_eq, cItemExact_of_eq,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 harg]
  have hcancel : B * rP * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP) * rP) =
      B * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP)) := by
    field_simp [hlog2.ne', h1θ.ne', hrP.ne']
  rw [hcancel]
  have hextra : 0 < (rP * θP * (rP * θP + 1) / (Real.log 2 * (1 + θP) * rP)) *
      Real.exp rP * Real.expIntegralE1 (rP * (θP + 1)) :=
    mul_pos (mul_pos (by positivity) (Real.exp_pos rP)) (Real.expIntegralE1_pos harg)
  linarith

/-- In the distinct-rate regime `rS ≠ rP`, `cItemPaper B θP rS rP` is strictly larger than
`cItemExact B θP rS rP` for all `0 < B`, `0 < θP`, `0 < rS`, and `0 < rP`. -/
theorem cItemPaper_gt_cItemExact_of_ne {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) (hne : rS ≠ rP) :
    cItemExact B θP rS rP < cItemPaper B θP rS rP := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 0 < rS + rS * θP := by positivity
  rw [cItemExact_eq_cauchyExpIntegral hθP hrS hrP]
  simp only [hne, ↓reduceIte]
  rw [cItemPaper_of_ne hne, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 harg]
  have hdiff : (B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
        (Real.cauchyExpIntegral (-(rS + rP * θP)) -
          Real.exp (θP * (rP - rS)) * -Real.expIntegralE1 (rS + rS * θP)) -
      (B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
        (Real.cauchyExpIntegral (-(rS + rP * θP)) -
          Real.exp (θP * (rS - rP)) * -Real.expIntegralE1 (rS + rS * θP)) =
      (B * rS * Real.exp rS / Real.log 2) * Real.expIntegralE1 (rS + rS * θP) *
        ((Real.exp (θP * (rP - rS)) - Real.exp (θP * (rS - rP))) / (rP - rS)) := by
    have hsub : rP - rS ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hsub, hlog2.ne']
    ring
  have hquot_pos : 0 < (Real.exp (θP * (rP - rS)) - Real.exp (θP * (rS - rP))) / (rP - rS) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : 0 < rP - rS := sub_pos.mpr hlt
      exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hd
    · have hd : rP - rS < 0 := sub_neg.mpr hgt
      exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))) hd
  have hpos : 0 < (B * rS * Real.exp rS / Real.log 2) * Real.expIntegralE1 (rS + rS * θP) *
      ((Real.exp (θP * (rP - rS)) - Real.exp (θP * (rS - rP))) / (rP - rS)) :=
    mul_pos (mul_pos (by positivity) (Real.expIntegralE1_pos harg)) hquot_pos
  linarith

/-- For all positive parameters `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`, `cItemPaper B θP rS rP`
differs from `cItemExact B θP rS rP`. -/
theorem cItemPaper_ne_cItemExact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    cItemPaper B θP rS rP ≠ cItemExact B θP rS rP := by
  rcases eq_or_ne rS rP with rfl | hne
  · exact (cItemPaper_lt_cItemExact_of_eq hθP hrS).ne
  · exact (cItemPaper_gt_cItemExact_of_ne hB hθP hrS hrP hne).ne'

/-- In the equal-rate regime `rS = rP`, `crRsmaJ2Paper B θP rP rP` is strictly smaller than
the exact integral `crRsmaJ2 B θP rP rP` for all `0 < B`, `0 < θP`, `0 < rP`. -/
theorem crRsmaJ2Paper_lt_crRsmaJ2_of_eq {B θP rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrP : 0 < rP) :
    crRsmaJ2Paper B θP rP rP < crRsmaJ2 B θP rP rP := by
  rw [crRsmaJ2_eq_exact hB hθP hrP hrP, crRsmaJ2Exact_eq_cauchyExpIntegral hθP hrP hrP,
    crRsmaJ2Paper_def,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rP + rP * θP)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_lt := cItemPaper_lt_cItemExact_of_eq (B := B) hθP hrP
  have hexp_lt : Real.exp (-(rP * θP)) < Real.exp (rP * θP) :=
    Real.exp_lt_exp.mpr (by nlinarith [mul_pos hrP hθP])
  have hE1 : 0 < Real.expIntegralE1 (rP + rP * θP) := Real.expIntegralE1_pos (by positivity)
  have hterm1 : (B * rP * Real.exp (rP * θP) / (Real.log 2 * (rP * θP + rP))) *
        Real.exp (rP * θP + rP) * -Real.expIntegralE1 (rP + rP * θP) <
      (B * rP * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rP))) *
        Real.exp (rP * θP + rP) * -Real.expIntegralE1 (rP + rP * θP) := by
    have hdiff_pos : 0 < (B * rP * (Real.exp (rP * θP) - Real.exp (-(rP * θP))) /
          (Real.log 2 * (rP * θP + rP))) *
        Real.exp (rP * θP + rP) * Real.expIntegralE1 (rP + rP * θP) :=
      mul_pos (mul_pos (div_pos (mul_pos (mul_pos hB hrP) (sub_pos.mpr hexp_lt))
        (by positivity)) (Real.exp_pos _)) hE1
    linarith [show (B * rP * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rP))) *
          Real.exp (rP * θP + rP) * -Real.expIntegralE1 (rP + rP * θP) -
        (B * rP * Real.exp (rP * θP) / (Real.log 2 * (rP * θP + rP))) *
          Real.exp (rP * θP + rP) * -Real.expIntegralE1 (rP + rP * θP) =
        (B * rP * (Real.exp (rP * θP) - Real.exp (-(rP * θP))) /
          (Real.log 2 * (rP * θP + rP))) *
          Real.exp (rP * θP + rP) * Real.expIntegralE1 (rP + rP * θP) by ring]
  linarith

private lemma exp_neg_div_add_one_le_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (x + 1) ≤ Real.expIntegralE1 x := by
  let f : ℝ → ℝ := fun t ↦ -1 * Real.exp (-t) / (t + 1)
  let f' : ℝ → ℝ := fun t ↦ Real.exp (-t) * (t + 2) / (t + 1) ^ 2
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt f (f' t) t := by
    intro t (ht : x ≤ t)
    have ht1 : t + 1 ≠ 0 := (by linarith : 0 < t + 1).ne'
    have hd_num : HasDerivAt (fun u : ℝ ↦ -1 * Real.exp (-u)) (Real.exp (-t)) t :=
      (((hasDerivAt_neg' t).exp).const_mul (-1)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun u : ℝ ↦ u + 1) 1 t := (hasDerivAt_id' t).add_const 1
    refine (hd_num.div hd_den ht1).congr_deriv ?_
    dsimp only [f']
    field_simp [ht1]
    ring
  have hnn : ∀ t ∈ Set.Ioi x, 0 ≤ f' t := fun t (ht : x < t) ↦ by
    dsimp only [f']
    have ht_pos : 0 < t := hx.trans ht
    positivity
  have hlim : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [f]
    rw [neg_one_mul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by linarith : 0 < t + 1)]
    exact div_le_self (Real.exp_nonneg _) (by linarith)
  have hint : IntegrableOn f' (Set.Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have hval : ∫ t in Set.Ioi x, f' t = Real.exp (-x) / (x + 1) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
    dsimp only [f]
    ring
  rw [← hval, Real.expIntegralE1_apply]
  refine setIntegral_mono_on hint (Real.integrableOn_exp_neg_div_Ioi hx)
    measurableSet_Ioi fun t (ht : x < t) ↦ ?_
  dsimp only [f']
  have ht_pos : 0 < t := hx.trans ht
  have ht1_pos : 0 < (t + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ ht1_pos ht_pos]
  nlinarith [Real.exp_pos (-t)]

/-- Concrete distinct-rate witness `(B, θP, rS, rP) = (1, 2, 1, 2)` where `crRsmaJ2Paper` is
strictly smaller than `crRsmaJ2`. -/
theorem crRsmaJ2Paper_lt_crRsmaJ2_ne_witness :
    crRsmaJ2Paper 1 2 1 2 < crRsmaJ2 1 2 1 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne12 : (1 : ℝ) ≠ 2 := by norm_num
  rw [crRsmaJ2_eq_exact one_pos two_pos one_pos two_pos,
    crRsmaJ2Exact_eq_cauchyExpIntegral two_pos one_pos two_pos,
    crRsmaJ2Paper_def, cItemPaper_of_ne hne12,
    cItemExact_eq_cauchyExpIntegral two_pos one_pos two_pos]
  simp only [hne12, ↓reduceIte]
  have h5 : Real.cauchyExpIntegral (-(1 + 2 * 2 : ℝ)) = -Real.expIntegralE1 5 := by
    rw [show -(1 + 2 * 2 : ℝ) = -(5 : ℝ) by norm_num]
    exact Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by norm_num)
  have h3 : Real.cauchyExpIntegral (-(1 * (2 + 1) : ℝ)) = -Real.expIntegralE1 3 := by
    rw [show -(1 * (2 + 1) : ℝ) = -(3 : ℝ) by norm_num]
    exact Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by norm_num)
  have h3' : Real.cauchyExpIntegral (-(1 + 1 * 2 : ℝ)) = -Real.expIntegralE1 3 := by
    rw [show -(1 + 1 * 2 : ℝ) = -(3 : ℝ) by norm_num]
    exact Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by norm_num)
  rw [h5, h3, h3']
  have halg : ∀ E3 E5 : ℝ,
      ((1 * 1 * Real.exp (2 * 2) / (Real.log 2 * (2 * 2 + 1))) *
          Real.exp (2 * 2 + 1) * -E5 -
        1 * Real.exp (2 * (1 - 2) + 1) * -E3 / Real.log 2 +
        (1 * 1 * Real.exp 1 / ((2 - 1) * Real.log 2)) *
          (-E5 - Real.exp (2 * (2 - 1)) * -E3)) -
      ((1 * 1 * Real.exp (-(2 * 2)) / (Real.log 2 * (2 * 2 + 1))) *
          Real.exp (2 * 2 + 1) * -E5 -
        1 * Real.exp (2 * (1 - 2) + 1) * -E3 / Real.log 2 +
        (1 * 1 * Real.exp 1 / ((2 - 1) * Real.log 2)) *
          (-E5 - Real.exp (2 * (1 - 2)) * -E3)) =
      (1 / Real.log 2) *
        ((Real.exp 3 - Real.exp (-1)) * E3 -
          ((Real.exp 9 - Real.exp 1) / 5) * E5) := by
    intro E3 E5
    norm_num
    have he9 : Real.exp 4 * Real.exp 5 = Real.exp 9 := by
      rw [← Real.exp_add]; congr 1; norm_num
    have he1 : Real.exp (-4) * Real.exp 5 = Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; norm_num
    have he3 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hem1 : Real.exp 1 * Real.exp (-2) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; norm_num
    field_simp [hlog2.ne']
    linear_combination
      -E5 * he9 + E5 * he1 + 5 * E3 * he3 - 5 * E3 * hem1
  have hdiff := halg (Real.expIntegralE1 3) (Real.expIntegralE1 5)
  have hub3 : (Real.exp 3 - Real.exp (-1)) * Real.expIntegralE1 3 ≤ 1 / 3 := by
    have he1_le := Real.expIntegralE1_le_exp_neg_div (by norm_num : (0 : ℝ) < 3)
    have hlt_e3 : Real.exp 3 - Real.exp (-1) ≤ Real.exp 3 := by linarith [Real.exp_pos (-1)]
    calc (Real.exp 3 - Real.exp (-1)) * Real.expIntegralE1 3
        ≤ Real.exp 3 * (Real.exp (-3) / 3) :=
          mul_le_mul hlt_e3 he1_le (Real.expIntegralE1_pos (by norm_num)).le (Real.exp_nonneg _)
      _ = (Real.exp 3 * Real.exp (-3)) / 3 := by ring
      _ = 1 / 3 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlb5 : 1 / 2 ≤ ((Real.exp 9 - Real.exp 1) / 5) * Real.expIntegralE1 5 := by
    have he9_pos : 0 < (Real.exp 9 - Real.exp 1) / 5 :=
      div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by norm_num)
    have he5_ge : Real.exp (-5) / 6 ≤ Real.expIntegralE1 5 := by
      rw [show (6 : ℝ) = 5 + 1 by norm_num]
      exact exp_neg_div_add_one_le_expIntegralE1 (by norm_num : (0 : ℝ) < 5)
    have hmul_ge : ((Real.exp 9 - Real.exp 1) / 5) * (Real.exp (-5) / 6) ≤
        ((Real.exp 9 - Real.exp 1) / 5) * Real.expIntegralE1 5 :=
      mul_le_mul_of_nonneg_left he5_ge he9_pos.le
    have hprod : ((Real.exp 9 - Real.exp 1) / 5) * (Real.exp (-5) / 6) =
        (Real.exp 4 - Real.exp (-4)) / 30 := by
      have ha : Real.exp 9 * Real.exp (-5) = Real.exp 4 := by
        rw [← Real.exp_add]; congr 1; norm_num
      have hb : Real.exp 1 * Real.exp (-5) = Real.exp (-4) := by
        rw [← Real.exp_add]; congr 1; norm_num
      linear_combination ha / 30 - hb / 30
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      exact hpow
    have hem4 : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hneg : (1 / Real.log 2) *
      ((Real.exp 3 - Real.exp (-1)) * Real.expIntegralE1 3 -
        ((Real.exp 9 - Real.exp 1) / 5) * Real.expIntegralE1 5) < 0 :=
    mul_neg_of_pos_of_neg (one_div_pos.mpr hlog2) (by linarith)
  linarith

/-- Concrete distinct-rate witness `(B, θP, rS, rP) = (1, 2, 1, 2)` where `crRsmaJ2Paper`
differs from `crRsmaJ2`. -/
theorem crRsmaJ2Paper_ne_crRsmaJ2_ne_witness :
    crRsmaJ2Paper 1 2 1 2 ≠ crRsmaJ2 1 2 1 2 :=
  crRsmaJ2Paper_lt_crRsmaJ2_ne_witness.ne

/-- In the equal-rate regime `rS = rP` with `0 < B`, `0 < θP`, and `0 < rP`, the printed
approximation `crRsmaPaperApprox (n + 1) B θP rP rP` does not converge to
`ergodicRateRSMA B θP rP rP` as `n → ∞`. -/
theorem not_tendsto_crRsmaPaperApprox_of_eq {B θP rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrP : 0 < rP) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ crRsmaPaperApprox (n + 1) B θP rP rP)
      Filter.atTop (𝓝 (ergodicRateRSMA B θP rP rP)) := by
  intro ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set err1 : ℝ := (B * rP * (Real.exp (rP * θP) - Real.exp (-(rP * θP))) /
      (Real.log 2 * (rP * θP + rP))) *
    Real.exp (rP * θP + rP) * Real.cauchyExpIntegral (-(rP + rP * θP))
  set Δ : ℝ := err1 + (cItemPaper B θP rP rP - cItemExact B θP rP rP)
  have hshift : ∀ n : ℕ,
      crRsmaPaperApprox n B θP rP rP = crRsmaApprox n B θP rP rP + Δ := by
    intro n
    rw [crRsmaPaperApprox_def, crRsmaApprox_eq_cItemExact, crRsmaJ1Quad_eq_sum]
    have hsum : (∑ i : Fin n,
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
            B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
            phiZPaper θP rP rP (Quadrature.gaussLaguerreNode 0 n i)) =
        ∑ i : Fin n,
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
            B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
            phiZExact θP rP rP (Quadrature.gaussLaguerreNode 0 n i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [phiZPaper_eq_phiZExact_of_eq]
    rw [hsum, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rP * (θP + 1))]
    dsimp only [Δ, err1]
    ring
  have herr1_neg : err1 < 0 := by
    dsimp only [err1]
    rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rP + rP * θP)]
    have hexp_lt : Real.exp (-(rP * θP)) < Real.exp (rP * θP) :=
      Real.exp_lt_exp.mpr (by nlinarith [mul_pos hrP hθP])
    have hpos : 0 < (B * rP * (Real.exp (rP * θP) - Real.exp (-(rP * θP))) /
          (Real.log 2 * (rP * θP + rP))) *
        Real.exp (rP * θP + rP) * Real.expIntegralE1 (rP + rP * θP) :=
      mul_pos (mul_pos (div_pos (mul_pos (mul_pos hB hrP) (sub_pos.mpr hexp_lt))
        (by positivity)) (Real.exp_pos _)) (Real.expIntegralE1_pos (by positivity))
    linarith
  have hΔ_neg : Δ < 0 := by
    dsimp only [Δ]
    linarith [cItemPaper_lt_cItemExact_of_eq (B := B) hθP hrP]
  have ht_exact : Filter.Tendsto (fun n : ℕ ↦ crRsmaPaperApprox (n + 1) B θP rP rP)
      Filter.atTop (𝓝 (ergodicRateRSMA B θP rP rP + Δ)) :=
    ((tendsto_crRsmaApprox hB hθP hrP hrP).add_const Δ).congr fun n ↦
      (hshift (n + 1)).symm
  have heq := tendsto_nhds_unique ht ht_exact
  linarith

/-- Concrete unit-parameter witness `(B, θP, rS, rP) = (1, 1, 1, 1)` where
`crRsmaPaperApprox (n + 1) 1 1 1 1` does not converge to `ergodicRateRSMA 1 1 1 1`. -/
theorem not_tendsto_crRsmaPaperApprox_witness :
    ¬ Filter.Tendsto (fun n : ℕ ↦ crRsmaPaperApprox (n + 1) 1 1 1 1)
      Filter.atTop (𝓝 (ergodicRateRSMA 1 1 1 1)) :=
  not_tendsto_crRsmaPaperApprox_of_eq one_pos one_pos one_pos

/-- Unscaled `n`-point Gauss–Laguerre quadrature sum `∑ i, ℬ_i * xiPaper θP rS rP μ_i` using the
verbatim printed inner expression `xiPaper` (without the bandwidth factor `B`). -/
@[nolint defsWithUnderscore]
def crSicJ2PaperQuad (n : ℕ) (θP rS rP : ℝ) : ℝ :=
  Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n (xiPaper θP rS rP)

/-- Definitional unfolding lemma for `crSicJ2PaperQuad`. -/
lemma crSicJ2PaperQuad_def (n : ℕ) (θP rS rP : ℝ) :
    crSicJ2PaperQuad n θP rS rP =
      Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n (xiPaper θP rS rP) :=
  crSicJ2PaperQuad.eq_1 n θP rS rP

/-- Verbatim printed four-term Gauss–Laguerre expression for the CR-SIC ergodic rate, combining
`phiZPaper`, `crSicJ2PaperQuad`, `crSicJ3Quad`, and the closed-form fourth term. -/
@[nolint defsWithUnderscore]
def crSicPaperApprox (n m : ℕ) (B θP rS rP : ℝ) : ℝ :=
  (∑ i : Fin n,
      Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
        B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
        phiZPaper θP rS rP (Quadrature.gaussLaguerreNode 0 n i)) +
    crSicJ2PaperQuad n θP rS rP +
    crSicJ3Quad n m B θP rS rP -
    (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
      Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP))

/-- Definitional unfolding lemma for `crSicPaperApprox`. -/
lemma crSicPaperApprox_def (n m : ℕ) (B θP rS rP : ℝ) :
    crSicPaperApprox n m B θP rS rP =
      (∑ i : Fin n,
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
            B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
            phiZPaper θP rS rP (Quadrature.gaussLaguerreNode 0 n i)) +
        crSicJ2PaperQuad n θP rS rP +
        crSicJ3Quad n m B θP rS rP -
        (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
          Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP)) :=
  crSicPaperApprox.eq_1 n m B θP rS rP

/-- Concrete positive-parameter witness `(B, θP, rS, rP, x) = (2, 1, 2, 1, 1)` where
`xiPaper 1 2 1 1 ≠ xiExact 2 1 2 1 1`. -/
theorem xiPaper_ne_xiExact_witness :
    xiPaper 1 2 1 1 ≠ xiExact 2 1 2 1 1 :=
  xiPaper_ne_xiExact_of_ne_one two_pos (by norm_num) one_pos two_pos one_pos one_pos

private lemma mul_crSicJ2PaperQuad_eq (n : ℕ) (B : ℝ) {θP : ℝ} (hθP : 0 < θP) (rS : ℝ)
    {rP : ℝ} (hrP : 0 < rP) :
    B * crSicJ2PaperQuad n θP rS rP = crSicJ2Quad n B θP rS rP := by
  rw [crSicJ2PaperQuad_def, crSicJ2Quad_def, Quadrature.gaussLaguerreExpQuad_def,
    Quadrature.gaussLaguerreExpQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx0 : 0 ≤ Quadrature.gaussLaguerreNode 0 n i :=
    (Quadrature.gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) n i).le
  rw [← mul_xiPaper_eq_xiExact B hθP rS hrP hx0]
  ring

private lemma crSicJ2_pos {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    0 < crSicJ2 B θP rS rP := by
  rw [crSicJ2_eq_integral_xiExact hB hθP hrS hrP]
  set M : ℝ := (B * rS / Real.log 2) * (2 / (rP * θP))
  have hint : IntegrableOn (xiExact B θP rS rP) (Set.Ioi 0) := by
    have hexp_int : IntegrableOn (fun x : ℝ ↦ M * Real.exp (-(rS * x))) (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrS) 0).congr_fun
        (fun x _ ↦ by rw [neg_mul]) measurableSet_Ioi).const_mul M
    refine hexp_int.mono'
      (((continuousOn_xiExact B hθP rS hrP).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hnn := xiExact_nonneg hB hθP hrS hrP hx.le
    rw [Real.norm_of_nonneg hnn]
    have hbd := exp_mul_xiExact_le hB hθP hrS hrP hx.le
    rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hnn)] at hbd
    calc xiExact B θP rS rP x
        = (Real.exp (rS * x) * xiExact B θP rS rP x) * Real.exp (-(rS * x)) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ M * Real.exp (-(rS * x)) := mul_le_mul_of_nonneg_right hbd (Real.exp_nonneg _)
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] xiExact B θP rS rP := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact xiExact_nonneg hB hθP hrS hrP hx.le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae_nn hint]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (xiExact B θP rS rP) ∩ Set.Ioi 0 :=
    fun x (hx : 0 < x) ↦ ⟨(xiExact_pos hB hθP hrS hrP hx).ne', hx⟩
  have hvol : volume (Set.Ioi (0 : ℝ)) ≤
      volume (Function.support (xiExact B θP rS rP) ∩ Set.Ioi 0) :=
    measure_mono hsub
  rw [Real.volume_Ioi] at hvol
  exact lt_of_lt_of_le ENNReal.zero_lt_top hvol

/-- Whenever `0 < B`, `B ≠ 1`, `0 < θP`, `0 < rS`, and `0 < rP`, the unscaled printed quadrature
sum `crSicJ2PaperQuad n θP rS rP` does not converge to `crSicJ2 B θP rS rP` as `n → ∞`. -/
theorem not_tendsto_crSicJ2PaperQuad {B θP rS rP : ℝ} (hB : 0 < B) (hB1 : B ≠ 1)
    (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ crSicJ2PaperQuad n θP rS rP)
      Filter.atTop (𝓝 (crSicJ2 B θP rS rP)) := by
  intro ht
  have ht_div : Filter.Tendsto (fun n : ℕ ↦ crSicJ2PaperQuad n θP rS rP)
      Filter.atTop (𝓝 (crSicJ2 B θP rS rP / B)) := by
    have hmul := (tendsto_crSicJ2Quad hB hθP hrS hrP).div_const B
    refine hmul.congr fun n ↦ ?_
    rw [← mul_crSicJ2PaperQuad_eq n B hθP rS hrP, mul_div_cancel_left₀ _ hB.ne']
  have heq := tendsto_nhds_unique ht ht_div
  have hpos := crSicJ2_pos hB hθP hrS hrP
  have hmul_eq : B * crSicJ2 B θP rS rP = crSicJ2 B θP rS rP := by
    have h := congrArg (B * ·) heq
    rwa [mul_div_cancel₀ _ hB.ne'] at h
  have hzero : (B - 1) * crSicJ2 B θP rS rP = 0 := by linarith
  exact (sub_ne_zero.mpr hB1) ((mul_eq_zero.mp hzero).resolve_right hpos.ne')

/-- In the equal-rate regime `rS = rP` with `0 < B`, `B ≠ 1`, `0 < θP`, and `0 < rP`, the
printed four-term CR-SIC approximation `crSicPaperApprox n m B θP rP rP` does not converge to
`ergodicRateSIC B θP rP rP` along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem not_tendsto_crSicPaperApprox_of_eq {B θP rP : ℝ} (hB : 0 < B) (hB1 : B ≠ 1)
    (hθP : 0 < θP) (hrP : 0 < rP) :
    ¬ Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicPaperApprox p.1 p.2 B θP rP rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (ergodicRateSIC B θP rP rP)) := by
  intro ht
  have ht1 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crRsmaJ1Quad p.1 B θP rP rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ1 B θP rP rP)) := by
    rw [crSicJ1_eq_crRsmaJ1]
    have hseq : Filter.Tendsto (fun n : ℕ ↦ crRsmaJ1Quad n B θP rP rP)
        Filter.atTop (𝓝 (crRsmaJ1 B θP rP rP)) :=
      (Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ crRsmaJ1Quad n B θP rP rP) 1).mp
        (tendsto_crRsmaJ1Quad hB hθP hrP hrP)
    exact hseq.comp tendsto_fst
  have ht2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ2PaperQuad p.1 θP rP rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ2 B θP rP rP / B)) := by
    have hdiv : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ2Quad p.1 B θP rP rP / B)
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ2 B θP rP rP / B)) :=
      ((tendsto_crSicJ2Quad hB hθP hrP hrP).div_const B).comp tendsto_fst
    refine hdiv.congr fun p ↦ ?_
    rw [← mul_crSicJ2PaperQuad_eq p.1 B hθP rP hrP, mul_div_cancel_left₀ _ hB.ne']
  have ht3 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ3Quad p.1 p.2 B θP rP rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ3 B θP rP rP)) :=
    tendsto_crSicJ3Quad hB hθP hrP hrP
  set c4 : ℝ := (B / Real.log 2) * (rP * Real.exp (-(rP * θP)) / (rP + rP * θP)) *
    Real.exp (rP + rP * θP) * Real.cauchyExpIntegral (-(rP + rP * θP))
  have ht_actual : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicPaperApprox p.1 p.2 B θP rP rP)
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (crSicJ1 B θP rP rP + crSicJ2 B θP rP rP / B + crSicJ3 B θP rP rP - c4)) := by
    refine (((ht1.add ht2).add ht3).sub (tendsto_const_nhds (x := c4))).congr fun p ↦ ?_
    rw [crSicPaperApprox_def, crRsmaJ1Quad_eq_sum]
    have hsum : (∑ i : Fin p.1,
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) p.1 i *
            B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 p.1 i) *
            phiZExact θP rP rP (Quadrature.gaussLaguerreNode 0 p.1 i)) =
        ∑ i : Fin p.1,
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) p.1 i *
            B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 p.1 i) *
            phiZPaper θP rP rP (Quadrature.gaussLaguerreNode 0 p.1 i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [phiZPaper_eq_phiZExact_of_eq]
    rw [hsum]
  have heq := tendsto_nhds_unique ht ht_actual
  have hdecomp := ergodicRateSIC_eq_add hB hθP hrP hrP
  have hc4_eq : crSicJ4 B θP rP rP = -c4 := by
    rw [crSicJ4_eq_cauchyExpIntegral hB hθP hrP hrP]
    dsimp only [c4]
    ring
  have hj2_pos : 0 < crSicJ2 B θP rP rP := crSicJ2_pos hB hθP hrP hrP
  have hdiv_eq : crSicJ2 B θP rP rP = crSicJ2 B θP rP rP / B := by linarith
  have hmul_eq : B * crSicJ2 B θP rP rP = crSicJ2 B θP rP rP := by
    have h := congrArg (B * ·) hdiv_eq
    rwa [mul_div_cancel₀ _ hB.ne'] at h
  have hzero : (B - 1) * crSicJ2 B θP rP rP = 0 := by linarith
  exact (sub_ne_zero.mpr hB1) ((mul_eq_zero.mp hzero).resolve_right hj2_pos.ne')

/-- At `(B, θP, rS, rP) = (2, 1, 2, 2)`, the printed four-term CR-SIC approximation
`crSicPaperApprox n m 2 1 2 2` does not converge to `ergodicRateSIC 2 1 2 2` along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem not_tendsto_crSicPaperApprox_witness :
    ¬ Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicPaperApprox p.1 p.2 2 1 2 2)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (ergodicRateSIC 2 1 2 2)) :=
  not_tendsto_crSicPaperApprox_of_eq two_pos (by norm_num) one_pos two_pos

/-- At `(B, θP, γS, γP) = (1, 1, 1, 1)` (left endpoint `γP = θP`), the CR-SIC power allocation
factor satisfies `sicPowerFactor 1 1 1 < 1` while CR-RSMA and CR-SIC achieve equal instantaneous
SU rate. -/
theorem prop1_left_endpoint_eq :
    sicPowerFactor 1 1 1 < 1 ∧ suRateRSMA 1 1 1 1 = suRateSIC 1 1 1 1 :=
  ⟨(sicPowerFactor_lt_one_iff one_pos one_pos).mpr (by norm_num),
    suRateRSMA_eq_suRateSIC_of_not_mem_Ioo one_pos one_pos zero_le_one zero_le_one (by norm_num)⟩

/-- At `(B, θP, γS, γP) = (1, 1, 1, 2)` (right endpoint `γP = θP * (1 + γS)`), `γP` belongs to
the closed interval `[θP, θP * (1 + γS)]` while CR-RSMA and CR-SIC achieve equal instantaneous
SU rate. -/
theorem prop1_right_endpoint_eq :
    (2 : ℝ) ∈ Set.Icc (1 : ℝ) (1 * (1 + 1)) ∧ suRateRSMA 1 1 1 2 = suRateSIC 1 1 1 2 :=
  ⟨by norm_num,
    suRateRSMA_eq_suRateSIC_of_not_mem_Ioo one_pos one_pos zero_le_one (by norm_num)
      (by norm_num)⟩

end SourceDiscrepancyWitnesses

end Papers.arxiv_2204_05825

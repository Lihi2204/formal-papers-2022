module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fissler, Hajo Holzmann,
   "Measurability of functionals and of ideal point forecasts", arXiv:2203.08635 (v1),
   https://arxiv.org/abs/2203.08635, DOI: https://doi.org/10.1214/22-EJS2062. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import Papers.arxiv_2203_08635.MomentsAndQuantiles

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted Quantile Averages, Composed Thresholds, CoVaR/CoES, and Weak Continuity

This module formalizes the remaining examples, technical lemma, and continuity remark in
Section 3 of Tobias Fissler and Hajo Holzmann, *Measurability of functionals and of ideal point
forecasts* (`arXiv:2203.08635v1`, `main.tex`, lines 515–591):

- **Weighted averages of quantiles (`\label{ex:average quantiles}`, lines 515–524)**:
  regulated nonnegative weight functions `IsRegulatedWeight w`, the weighted quantile functional
  `weightedQuantileFunctional w` (bridged to `ProbabilityTheory.spectralRiskMeasure`), Riemann-sum
  approximation proof of trace-Giry measurability `measurable_weightedQuantileFunctional`, and
  specializations to upper Expected Shortfall (`upperExpectedShortfallFunctional`), lower Expected
  Shortfall (`lowerExpectedShortfallFunctional`), and Range Value at Risk (`rangeVaRFunctional`).
- **Composed threshold evaluations (`\label{lem:technical}`, lines 527–555)**:
  trace-Giry measurability of `F ↦ evalProba (Set.Ioi (T F)) F.1`,
  `F ↦ evalProba (Set.Iio (T F)) F.1`, and `F ↦ evalProba {T F} F.1` for measurable
  `T : ↥S → ℝ`.
- **Conditional Value at Risk and Expected Shortfall (`\label{ex:CoVaR}`, lines 559–577)**:
  marginal projections, the Fissler–Hoga discontinuity-corrected conditioning map
  `covarCondDist β : ProbabilityMeasure (ℝ × ℝ) → ProbabilityMeasure ℝ`, its trace-Giry
  measurability `measurable_covarCondDist`, and measurability of `coVaRFunctional` and
  `coESFunctional`.
- **Continuity remark (lines 579–591)**:
  trace-Giry measurability of weakly continuous functionals (`measurable_of_continuous_weakBorel`)
  and characterization of weak continuity of interior quantiles (`quantile_weakContinuousAt_iff`).

## Main declarations

- `Papers.«arxiv-2203.08635».IsRegulatedWeight`,
  `Papers.«arxiv-2203.08635».weightedQuantileProbaSet`,
  `Papers.«arxiv-2203.08635».weightedQuantileFunctional`,
  `Papers.«arxiv-2203.08635».weightedQuantileFunctional_eq_spectralRiskMeasure`,
  `Papers.«arxiv-2203.08635».integrableProbaSet_subset_weightedQuantileProbaSet`,
  `Papers.«arxiv-2203.08635».measurable_weightedQuantileFunctional`,
  `Papers.«arxiv-2203.08635».upperExpectedShortfallFunctional`,
  `Papers.«arxiv-2203.08635».measurable_upperExpectedShortfallFunctional`,
  `Papers.«arxiv-2203.08635».lowerExpectedShortfallFunctional`,
  `Papers.«arxiv-2203.08635».measurable_lowerExpectedShortfallFunctional`,
  `Papers.«arxiv-2203.08635».rangeVaRFunctional`,
  `Papers.«arxiv-2203.08635».measurable_rangeVaRFunctional`
- `Papers.«arxiv-2203.08635».measurable_evalProba_Ioi_of_measurable`,
  `Papers.«arxiv-2203.08635».measurable_evalProba_Iio_of_measurable`,
  `Papers.«arxiv-2203.08635».measurable_evalProba_singleton_of_measurable`
- `Papers.«arxiv-2203.08635».fstMarginalProba`,
  `Papers.«arxiv-2203.08635».measurable_fstMarginalProba`,
  `Papers.«arxiv-2203.08635».covarCondDist`,
  `Papers.«arxiv-2203.08635».evalProba_covarCondDist`,
  `Papers.«arxiv-2203.08635».measurable_covarCondDist`,
  `Papers.«arxiv-2203.08635».coVaRFunctional`,
  `Papers.«arxiv-2203.08635».measurable_coVaRFunctional`,
  `Papers.«arxiv-2203.08635».coESFunctional`,
  `Papers.«arxiv-2203.08635».measurable_coESFunctional`
- `Papers.«arxiv-2203.08635».measurable_of_continuous_weakBorel`,
  `Papers.«arxiv-2203.08635».quantile_weakContinuousAt_iff`

## Source correspondence

Source file: `main.tex` (`arXiv:2203.08635v1`, Section 3,
lines 515–591):
- `\label{ex:average quantiles}` (lines 515–524): `IsRegulatedWeight`, `weightedQuantileProbaSet`,
  `weightedQuantileFunctional`, `measurable_weightedQuantileFunctional`,
  `upperExpectedShortfallFunctional`, `lowerExpectedShortfallFunctional`, `rangeVaRFunctional`.
- `\label{lem:technical}` (lines 527–555): `measurable_evalProba_Ioi_of_measurable`,
  `measurable_evalProba_Iio_of_measurable`, `measurable_evalProba_singleton_of_measurable`.
- `\label{ex:CoVaR}` (lines 559–577): `fstMarginalProba`, `covarCondDist`,
  `evalProba_covarCondDist`, `measurable_covarCondDist`, `coVaRFunctional`, `coESFunctional`.
- Continuity remark (lines 579–591): `measurable_of_continuous_weakBorel`,
  `quantile_weakContinuousAt_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

/-! ### Section 1: Weighted averages of quantiles (`\label{ex:average quantiles}`) -/

section WeightedQuantiles

/-- A nonnegative measurable weight function `w : ℝ → ℝ` on `[0, 1]` whose left-sided and
right-sided limits exist at every point of `[0, 1]` (line 516). -/
def IsRegulatedWeight (w : ℝ → ℝ) : Prop :=
  (∀ γ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w γ) ∧
    Measurable w ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ l : ℝ, Tendsto w (𝓝[<] x) (𝓝 l)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℝ, Tendsto w (𝓝[>] x) (𝓝 r))

/-- Definitional unfolding of `IsRegulatedWeight`. -/
theorem isRegulatedWeight_def (w : ℝ → ℝ) :
    IsRegulatedWeight w =
      ((∀ γ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w γ) ∧
        Measurable w ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ l : ℝ, Tendsto w (𝓝[<] x) (𝓝 l)) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℝ, Tendsto w (𝓝[>] x) (𝓝 r))) :=
  rfl

/-- Characterization of `IsRegulatedWeight`. -/
@[simp, grind =]
theorem isRegulatedWeight_iff {w : ℝ → ℝ} :
    IsRegulatedWeight w ↔
      (∀ γ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w γ) ∧
        Measurable w ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ l : ℝ, Tendsto w (𝓝[<] x) (𝓝 l)) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℝ, Tendsto w (𝓝[>] x) (𝓝 r)) :=
  Iff.rfl

private lemma isRegulatedWeight_bddAbove {w : ℝ → ℝ} (hw : IsRegulatedWeight w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1, w γ ≤ M := by
  have hloc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 x, ∃ C : ℝ, ∀ y ∈ U, |w y| ≤ C := by
    intro x hx
    obtain ⟨l, hl⟩ := hw.2.2.1 x hx
    obtain ⟨r, hr⟩ := hw.2.2.2 x hx
    obtain ⟨δ₁, hδ₁, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl 1 zero_lt_one
    obtain ⟨δ₂, hδ₂, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr 1 zero_lt_one
    refine ⟨Metric.ball x (min δ₁ δ₂), Metric.ball_mem_nhds x (lt_min hδ₁ hδ₂),
      max (|w x|) (max (|l| + 1) (|r| + 1)), fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hd : dist y x < δ₁ := by
        rw [Real.dist_eq]
        exact hy.trans_le (min_le_left _ _)
      have h1 : |w y - l| < 1 := by
        simpa only [Real.dist_eq] using hL hlt hd
      have h2 : |w y| ≤ |l| + 1 := by
        have := abs_sub_abs_le_abs_sub (w y) l
        linarith
      exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact le_max_left _ _
    · have hd : dist y x < δ₂ := by
        rw [Real.dist_eq]
        exact hy.trans_le (min_le_right _ _)
      have h1 : |w y - r| < 1 := by
        simpa only [Real.dist_eq] using hR hgt hd
      have h2 : |w y| ≤ |r| + 1 := by
        have := abs_sub_abs_le_abs_sub (w y) r
        linarith
      exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
  let U : ℝ → Set ℝ := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then (hloc x hx).choose else Set.univ
  have hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x ∈ 𝓝 x := fun x hx ↦ by
    dsimp [U]; split_ifs; exact (hloc x hx).choose_spec.1
  let C : ℝ → ℝ := fun x ↦
    if hx : x ∈ Set.Icc (0 : ℝ) 1 then (hloc x hx).choose_spec.2.choose else 0
  have hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U x, |w y| ≤ C x := fun x hx y hy ↦ by
    dsimp [U, C] at hy ⊢
    split_ifs at hy ⊢
    exact (hloc x hx).choose_spec.2.choose_spec y hy
  obtain ⟨s, hs_sub, hs⟩ := isCompact_Icc.elim_nhds_subcover U hU
  refine ⟨∑ x ∈ s, max 0 (C x), Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, fun γ hγ ↦ ?_⟩
  obtain ⟨x, hx_s, hγU⟩ := Set.mem_iUnion₂.mp (hs hγ)
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := hs_sub x hx_s
  have h1 : w γ ≤ C x := (le_abs_self (w γ)).trans (hC x hx_Icc γ hγU)
  have h2 : C x ≤ max 0 (C x) := le_max_right _ _
  have h3 : max 0 (C x) ≤ ∑ y ∈ s, max 0 (C y) :=
    Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) hx_s
  exact h1.trans (h2.trans h3)

private lemma countable_not_continuousAt_of_regulated {w : ℝ → ℝ} (hw : IsRegulatedWeight w) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousAt w x}.Countable := by
  classical
  choose l hl using fun x : ↥(Set.Icc (0 : ℝ) 1) ↦ hw.2.2.1 x.1 x.2
  choose r hr using fun x : ↥(Set.Icc (0 : ℝ) 1) ↦ hw.2.2.2 x.1 x.2
  let EL : ℕ → Set ↥(Set.Ioo (0 : ℝ) 1) := fun k ↦
    {x | 1 / ((k : ℝ) + 1) < |l ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩ - w x.1|}
  let ER : ℕ → Set ↥(Set.Ioo (0 : ℝ) 1) := fun k ↦
    {x | 1 / ((k : ℝ) + 1) < |r ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩ - w x.1|}
  have hEL_count : ∀ k : ℕ, (EL k).Countable := by
    intro k
    set ε : ℝ := 1 / (3 * ((k : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hδ : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ δ > 0,
        ∀ y ∈ Set.Ioo (x.1 - δ) x.1, |w y - l ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩| < ε := by
      intro x
      obtain ⟨δ, hδ0, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hl ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩) ε hε
      refine ⟨δ, hδ0, fun y hy ↦ ?_⟩
      have hd : dist y x.1 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2), neg_sub]
        linarith [hy.1]
      simpa only [Real.dist_eq] using hball hy.2 hd
    choose δ hδ0 hδ_prop using hδ
    have hq : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo (x.1 - δ x) x.1 := fun x ↦
      exists_rat_btwn (sub_lt_self x.1 (hδ0 x))
    choose q hq_prop using hq
    refine Set.countable_coe_iff.mp
      (Function.Injective.countable (f := fun x : ↥(EL k) ↦ q x.1) fun x z hqxz ↦ ?_)
    by_contra hne
    have hxz_ne : x.1.1 ≠ z.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    suffices h_no : ∀ u ∈ EL k, ∀ v ∈ EL k, u.1 < v.1 → q u ≠ q v by
      rcases lt_or_gt_of_ne hxz_ne with hlt | hgt
      · exact h_no x.1 x.2 z.1 z.2 hlt hqxz
      · exact h_no z.1 z.2 x.1 x.2 hgt hqxz.symm
    intro u hu v hv huv hquv
    have hqu : (q u : ℝ) ∈ Set.Ioo (u.1 - δ u) u.1 := hq_prop u
    have hqv : (q v : ℝ) ∈ Set.Ioo (v.1 - δ v) v.1 := hq_prop v
    have hqv_eq : (q v : ℝ) = (q u : ℝ) := by exact_mod_cast hquv.symm
    have hu_in : u.1 ∈ Set.Ioo (v.1 - δ v) v.1 := ⟨by linarith [hqv.1, hqv_eq, hqu.2], huv⟩
    have h1 : |w u.1 - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| < ε := hδ_prop v u.1 hu_in
    let a := max (v.1 - δ v) (u.1 - δ u)
    have ha_lt : a < u.1 := max_lt hu_in.1 (sub_lt_self u.1 (hδ0 u))
    obtain ⟨y, hya, hyu⟩ := exists_between ha_lt
    have hy_v : y ∈ Set.Ioo (v.1 - δ v) v.1 :=
      ⟨(le_max_left _ _).trans_lt hya, hyu.trans huv⟩
    have hy_u : y ∈ Set.Ioo (u.1 - δ u) u.1 := ⟨(le_max_right _ _).trans_lt hya, hyu⟩
    have h2 : |w y - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| < ε := hδ_prop v y hy_v
    have h3 : |w y - l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| < ε := hδ_prop u y hy_u
    have htri : |l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩ - w u.1| ≤
        |w y - l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| +
        |w y - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| +
        |w u.1 - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| := by
      have : l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩ - w u.1 =
          -(w y - l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩) +
          (w y - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩) -
          (w u.1 - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩) := by ring
      rw [this]
      calc |-(w y - l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩) +
            (w y - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩) -
            (w u.1 - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩)|
        _ ≤ |-(w y - l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩) +
              (w y - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩)| +
            |w u.1 - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| := abs_sub _ _
        _ ≤ |-(w y - l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩)| +
            |w y - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| +
            |w u.1 - l ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hu_lt : 1 / ((k : ℝ) + 1) < |l ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩ - w u.1| := hu
    have hsum : ε + ε + ε = 1 / ((k : ℝ) + 1) := by dsimp [ε]; field_simp; norm_num
    linarith
  have hER_count : ∀ k : ℕ, (ER k).Countable := by
    intro k
    set ε : ℝ := 1 / (3 * ((k : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hδ : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ δ > 0,
        ∀ y ∈ Set.Ioo x.1 (x.1 + δ), |w y - r ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩| < ε := by
      intro x
      obtain ⟨δ, hδ0, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hr ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩) ε hε
      refine ⟨δ, hδ0, fun y hy ↦ ?_⟩
      have hd : dist y x.1 < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2]
      simpa only [Real.dist_eq] using hball hy.1 hd
    choose δ hδ0 hδ_prop using hδ
    have hq : ∀ x : ↥(Set.Ioo (0 : ℝ) 1), ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo x.1 (x.1 + δ x) := fun x ↦
      exists_rat_btwn (lt_add_of_pos_right x.1 (hδ0 x))
    choose q hq_prop using hq
    refine Set.countable_coe_iff.mp
      (Function.Injective.countable (f := fun x : ↥(ER k) ↦ q x.1) fun x z hqxz ↦ ?_)
    by_contra hne
    have hxz_ne : x.1.1 ≠ z.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    suffices h_no : ∀ u ∈ ER k, ∀ v ∈ ER k, u.1 < v.1 → q u ≠ q v by
      rcases lt_or_gt_of_ne hxz_ne with hlt | hgt
      · exact h_no x.1 x.2 z.1 z.2 hlt hqxz
      · exact h_no z.1 z.2 x.1 x.2 hgt hqxz.symm
    intro u hu v hv huv hquv
    have hqu : (q u : ℝ) ∈ Set.Ioo u.1 (u.1 + δ u) := hq_prop u
    have hqv : (q v : ℝ) ∈ Set.Ioo v.1 (v.1 + δ v) := hq_prop v
    have hqu_eq : (q u : ℝ) = (q v : ℝ) := by exact_mod_cast hquv
    have hv_in : v.1 ∈ Set.Ioo u.1 (u.1 + δ u) := ⟨huv, by linarith [hqv.1, hqu_eq, hqu.2]⟩
    have h1 : |w v.1 - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| < ε := hδ_prop u v.1 hv_in
    let b := min (u.1 + δ u) (v.1 + δ v)
    have hv_lt : v.1 < b := lt_min hv_in.2 (lt_add_of_pos_right v.1 (hδ0 v))
    obtain ⟨y, hvy, hyb⟩ := exists_between hv_lt
    have hy_u : y ∈ Set.Ioo u.1 (u.1 + δ u) :=
      ⟨huv.trans hvy, hyb.trans_le (min_le_left _ _)⟩
    have hy_v : y ∈ Set.Ioo v.1 (v.1 + δ v) := ⟨hvy, hyb.trans_le (min_le_right _ _)⟩
    have h2 : |w y - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| < ε := hδ_prop u y hy_u
    have h3 : |w y - r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| < ε := hδ_prop v y hy_v
    have htri : |r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩ - w v.1| ≤
        |w y - r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩| +
        |w y - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| +
        |w v.1 - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| := by
      have : r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩ - w v.1 =
          -(w y - r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩) +
          (w y - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩) -
          (w v.1 - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩) := by ring
      rw [this]
      calc |-(w y - r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩) +
            (w y - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩) -
            (w v.1 - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩)|
        _ ≤ |-(w y - r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩) +
              (w y - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩)| +
            |w v.1 - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| := abs_sub _ _
        _ ≤ |-(w y - r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩)| +
            |w y - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| +
            |w v.1 - r ⟨u.1, Set.Ioo_subset_Icc_self u.2⟩| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hv_lt' : 1 / ((k : ℝ) + 1) < |r ⟨v.1, Set.Ioo_subset_Icc_self v.2⟩ - w v.1| := hv
    have hsum : ε + ε + ε = 1 / ((k : ℝ) + 1) := by dsimp [ε]; field_simp; norm_num
    linarith
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousAt w x} ⊆
      Subtype.val '' ((⋃ k : ℕ, EL k) ∪ (⋃ k : ℕ, ER k)) := by
    rintro x ⟨hx, hnc⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    have hnot : ¬ (Tendsto w (𝓝[<] x) (𝓝 (w x)) ∧ Tendsto w (𝓝[>] x) (𝓝 (w x))) := by
      intro ⟨hlx, hrx⟩
      apply hnc
      rw [continuousAt_iff_continuous_left_right]
      exact ⟨(continuousWithinAt_Iio_iff_Iic).mp hlx, (continuousWithinAt_Ioi_iff_Ici).mp hrx⟩
    rw [not_and_or] at hnot
    rcases hnot with hnl | hnr
    · have hne : l ⟨x, Set.Ioo_subset_Icc_self hx⟩ ≠ w x := fun heq ↦
        hnl (heq ▸ hl ⟨x, Set.Ioo_subset_Icc_self hx⟩)
      have hpos : 0 < |l ⟨x, Set.Ioo_subset_Icc_self hx⟩ - w x| := abs_sub_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine Or.inl (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      simpa only [EL, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using hk
    · have hne : r ⟨x, Set.Ioo_subset_Icc_self hx⟩ ≠ w x := fun heq ↦
        hnr (heq ▸ hr ⟨x, Set.Ioo_subset_Icc_self hx⟩)
      have hpos : 0 < |r ⟨x, Set.Ioo_subset_Icc_self hx⟩ - w x| := abs_sub_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      simpa only [ER, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using hk
  exact (((Set.countable_iUnion hEL_count).union (Set.countable_iUnion hER_count)).image
    Subtype.val).mono hsub

private lemma isRegulatedWeight_ae_continuousAt {w : ℝ → ℝ} (hw : IsRegulatedWeight w) :
    ∀ᵐ γ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ContinuousAt w γ := by
  have hc := countable_not_continuousAt_of_regulated hw
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hc.ae_notMem volume] with γ hγ hγ0
  by_contra hnc
  exact hγ ⟨hγ0, hnc⟩

/-- The domain $\mathcal{P}_w$ of probability measures on $\mathbb{R}$ for which
$\gamma \mapsto q_\gamma^-(P) w(\gamma)$ is Lebesgue integrable on $(0, 1)$. -/
def weightedQuantileProbaSet (w : ℝ → ℝ) : Set (ProbabilityMeasure ℝ) :=
  {P : ProbabilityMeasure ℝ |
    IntegrableOn (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1)}

/-- Definitional unfolding of `weightedQuantileProbaSet`. -/
theorem weightedQuantileProbaSet_def (w : ℝ → ℝ) :
    weightedQuantileProbaSet w =
      {P : ProbabilityMeasure ℝ |
        IntegrableOn (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1)} :=
  rfl

/-- Membership characterization for `weightedQuantileProbaSet`. -/
@[simp, grind =]
theorem mem_weightedQuantileProbaSet_iff {w : ℝ → ℝ} {P : ProbabilityMeasure ℝ} :
    P ∈ weightedQuantileProbaSet w ↔
      IntegrableOn (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1) :=
  Iff.rfl

/-- Every probability law with finite first moment belongs to `weightedQuantileProbaSet w`
whenever `w` is a regulated weight function on `[0, 1]`. -/
theorem integrableProbaSet_subset_weightedQuantileProbaSet {w : ℝ → ℝ}
    (hw : IsRegulatedWeight w) :
    integrableProbaSet ℝ ⊆ weightedQuantileProbaSet w := by
  intro P hP
  rw [mem_weightedQuantileProbaSet_iff]
  obtain ⟨M, hM0, hM⟩ := isRegulatedWeight_bddAbove hw
  have hq : IntegrableOn (P : Measure ℝ).quantile (Set.Ioo (0 : ℝ) 1) :=
    ((P : Measure ℝ).integrableOn_quantile_iff).mpr hP
  refine (hq.bdd_mul (c := M) hw.2.1.aestronglyMeasurable ?_).congr
    (Eventually.of_forall fun γ ↦ mul_comm _ _)
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun γ hγ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 γ (Set.Ioo_subset_Icc_self hγ))]
  exact hM γ (Set.Ioo_subset_Icc_self hγ)

/-- Weighted average of quantiles functional $T_w(F) = \int_0^1 q_\gamma^-(F) w(\gamma)\,d\gamma$
(`Example \ref{ex:average quantiles}`, line 519). -/
noncomputable def weightedQuantileFunctional (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ γ in Set.Ioo (0 : ℝ) 1, (P : Measure ℝ).quantile γ * w γ

/-- Definitional unfolding of `weightedQuantileFunctional`. -/
theorem weightedQuantileFunctional_def (w : ℝ → ℝ) :
    weightedQuantileFunctional w =
      fun P : ProbabilityMeasure ℝ ↦ ∫ γ in Set.Ioo (0 : ℝ) 1, (P : Measure ℝ).quantile γ * w γ :=
  rfl

/-- Evaluation formula for `weightedQuantileFunctional`. -/
@[simp, grind =]
theorem weightedQuantileFunctional_apply (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) :
    weightedQuantileFunctional w P =
      ∫ γ in Set.Ioo (0 : ℝ) 1, (P : Measure ℝ).quantile γ * w γ :=
  rfl

/-- `weightedQuantileFunctional` coincides with `ProbabilityTheory.spectralRiskMeasure` up to
commuting the factors `w γ` and `(P : Measure ℝ).quantile γ`. -/
theorem weightedQuantileFunctional_eq_spectralRiskMeasure (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) :
    weightedQuantileFunctional w P = spectralRiskMeasure w (P : Measure ℝ) := by
  rw [weightedQuantileFunctional_apply, spectralRiskMeasure_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ mul_comm _ _

private lemma measurable_setIntegral_Ioo_quantile_mul {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    (S : Set (ProbabilityMeasure ℝ)) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Measurable (fun P : ↥S ↦
      ∫ γ in Set.Ioo a b, (P.1 : Measure ℝ).quantile γ * w γ) := by
  obtain ⟨M, hM0, hM⟩ := isRegulatedWeight_bddAbove hw
  let N : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  let I : ℕ → ℕ → Set ℝ := fun n k ↦
    Set.Ioo a b ∩ Set.Ioc ((k : ℝ) / N n) (((k : ℝ) + 1) / N n)
  let R : ℕ → ↥S → ℝ := fun n P ↦
    ∑ k ∈ Finset.Icc 1 (n + 1),
      (volume.real (I n k)) *
        (valueAtRiskFunctional ((k : ℝ) / N n) P.1 * w ((k : ℝ) / N n))
  have hR_meas : ∀ n : ℕ, Measurable (R n) := by
    intro n
    refine Finset.measurable_sum (Finset.Icc 1 (n + 1)) fun k _ ↦ ?_
    exact measurable_const.mul
      ((measurable_valueAtRiskFunctional_subtype S ((k : ℝ) / N n)).mul measurable_const)
  refine measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr fun P ↦ ?_)
  let g : ℕ → ℝ → ℝ := fun n γ ↦
    ∑ k ∈ Finset.Icc 1 (n + 1),
      Set.indicator (I n k) (fun _ ↦
        (P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n)) γ
  have hR_eq : ∀ n : ℕ, R n P = ∫ γ in Set.Ioo a b, g n γ := by
    intro n
    have hI_meas : ∀ k, MeasurableSet (I n k) := fun _ ↦ measurableSet_Ioo.inter measurableSet_Ioc
    have hint_k : ∀ k : ℕ, IntegrableOn
        (Set.indicator (I n k) (fun _ : ℝ ↦
          (P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n)))
        (Set.Ioo a b) := fun k ↦
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator (hI_meas k)
    have hsum_int : ∀ s : Finset ℕ,
        IntegrableOn (fun γ ↦ ∑ k ∈ s,
          Set.indicator (I n k) (fun _ ↦
            (P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n)) γ)
          (Set.Ioo a b) ∧
        (∫ γ in Set.Ioo a b, ∑ k ∈ s,
          Set.indicator (I n k) (fun _ ↦
            (P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n)) γ) =
        ∑ k ∈ s, ∫ γ in Set.Ioo a b,
          Set.indicator (I n k) (fun _ ↦
            (P.1 : Measure ℝ).quantile ((k : ℝ) / N n) * w ((k : ℝ) / N n)) γ := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨integrableOn_zero, by simp⟩
      | @insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ⟨(hint_k k).add ih.1,
          (integral_add (hint_k k) ih.1).trans (by rw [ih.2])⟩
    dsimp only [R, g]
    rw [(hsum_int _).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_indicator (hI_meas k),
      Set.inter_eq_right.mpr Set.inter_subset_left, setIntegral_const, smul_eq_mul,
      valueAtRiskFunctional_eq_quantile]
  simp_rw [hR_eq]
  let c : ℝ := min (a / 2) (1 / ((Nat.ceil (2 / a) : ℝ) + 2))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_lt1 : c < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let B : ℝ := max (|(P.1 : Measure ℝ).quantile c|)
      (|(P.1 : Measure ℝ).quantile ((b + 1) / 2)|) * M
  have hB_int : IntegrableOn (fun _ : ℝ ↦ B) (Set.Ioo a b) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun n ↦ (Finset.measurable_sum (Finset.Icc 1 (n + 1)) fun k _ ↦
      measurable_const.indicator (measurableSet_Ioo.inter measurableSet_Ioc)).aestronglyMeasurable)
    hB_int (fun n ↦ ?_) ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun γ hγ ↦ ?_
    dsimp only [g]
    by_cases hex : ∃ k ∈ Finset.Icc 1 (n + 1), γ ∈ I n k
    · obtain ⟨k₀, hk₀_mem, hγ_k₀⟩ := hex
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hγ_k₀, Real.norm_eq_abs, abs_mul]
        have hk₀_range := Finset.mem_Icc.mp hk₀_mem
        have hN_pos : 0 < N n := by dsimp [N]; positivity
        have hkN_pos : 0 < (k₀ : ℝ) / N n := by
          have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_range.1
          positivity
        have hkN_lt1 : (k₀ : ℝ) / N n < 1 := by
          rw [div_lt_one hN_pos]
          have : (k₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk₀_range.2
          dsimp [N]
          linarith
        have hle_γ : (k₀ : ℝ) / N n ≤ γ := hγ_k₀.2.1.le
        have hc_le_kN : c ≤ (k₀ : ℝ) / N n := by
          rcases le_or_gt n (Nat.ceil (2 / a)) with hle_n | hgt_n
          · have hN_le : N n ≤ (Nat.ceil (2 / a) : ℝ) + 2 := by
              dsimp [N]; gcongr
            have hinv : 1 / ((Nat.ceil (2 / a) : ℝ) + 2) ≤ 1 / N n :=
              one_div_le_one_div_of_le hN_pos hN_le
            have h1k : 1 / N n ≤ (k₀ : ℝ) / N n := by
              have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_range.1
              exact div_le_div_of_nonneg_right this hN_pos.le
            exact (min_le_right _ _).trans (hinv.trans h1k)
          · have hceil_lt : (Nat.ceil (2 / a) : ℝ) < n := by exact_mod_cast hgt_n
            have h2a_lt : 2 / a < N n := by
              have hle := Nat.le_ceil (2 / a)
              dsimp [N]
              linarith
            have hN_inv : 1 / N n < a / 2 := by
              rw [div_lt_iff₀ hN_pos]
              have h2a : 2 < N n * a := (div_lt_iff₀ ha0).mp h2a_lt
              linarith
            have ha_lt_k1 : a < ((k₀ : ℝ) + 1) / N n := hγ.1.trans_le hγ_k₀.2.2
            have ha_sub : a - 1 / N n < (k₀ : ℝ) / N n := by
              have : ((k₀ : ℝ) + 1) / N n = (k₀ : ℝ) / N n + 1 / N n := add_div _ _ _
              linarith
            exact (min_le_left _ _).trans (by linarith)
        have hq_lo : (P.1 : Measure ℝ).quantile c ≤
            (P.1 : Measure ℝ).quantile ((k₀ : ℝ) / N n) :=
          (P.1 : Measure ℝ).monotoneOn_quantile ⟨hc_pos, hc_lt1⟩
            ⟨hkN_pos, hkN_lt1⟩ hc_le_kN
        have hq_hi : (P.1 : Measure ℝ).quantile ((k₀ : ℝ) / N n) ≤
            (P.1 : Measure ℝ).quantile ((b + 1) / 2) :=
          (P.1 : Measure ℝ).monotoneOn_quantile ⟨hkN_pos, hkN_lt1⟩
            ⟨by linarith, by linarith⟩ (hle_γ.trans (by linarith [hγ.2]))
        have hq_abs : |(P.1 : Measure ℝ).quantile ((k₀ : ℝ) / N n)| ≤
            max (|(P.1 : Measure ℝ).quantile c|)
              (|(P.1 : Measure ℝ).quantile ((b + 1) / 2)|) := by
          rw [abs_le]
          constructor
          · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hq_lo)
          · exact hq_hi.trans ((le_abs_self _).trans (le_max_right _ _))
        have hw_abs : |w ((k₀ : ℝ) / N n)| ≤ M := by
          rw [abs_of_nonneg (hw.1 _ ⟨hkN_pos.le, hkN_lt1.le⟩)]
          exact hM _ ⟨hkN_pos.le, hkN_lt1.le⟩
        exact mul_le_mul hq_abs hw_abs (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
      · intro k hk hne
        refine Set.indicator_of_notMem (fun hγk ↦ hne ?_) _
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk1 : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hN : 0 < N n := by dsimp [N]; positivity
          have := div_le_div_of_nonneg_right hk1 hN.le
          linarith [hγk.2.2, hγ_k₀.2.1]
        · have hk1 : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hgt
          have hN : 0 < N n := by dsimp [N]; positivity
          have := div_le_div_of_nonneg_right hk1 hN.le
          linarith [hγ_k₀.2.2, hγk.2.1]
      · intro hnot; exact absurd hk₀_mem hnot
    · push Not at hex
      have hzero : g n γ = 0 := Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _
      dsimp only [g] at hzero
      rw [hzero, norm_zero]
      exact mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hM0
  · have hwc : ∀ᵐ γ ∂(volume.restrict (Set.Ioo a b)), ContinuousAt w γ :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo ha0.le hb1.le)
        (isRegulatedWeight_ae_continuousAt hw)
    rw [ae_restrict_iff' measurableSet_Ioo] at hwc ⊢
    filter_upwards [hwc] with γ hwc_γ hγ
    have hγ_Ioo : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans hγ.1, hγ.2.trans hb1⟩
    have hq_cont : ContinuousWithinAt (P.1 : Measure ℝ).quantile (Set.Iio γ) γ := by
      have hlt_iff : ∀ {t : ℝ}, 0 < t → t < 1 → ∀ x : ℝ,
          x < (P.1 : Measure ℝ).quantile t ↔ (P.1 : Measure ℝ).real (Set.Iic x) < t := by
        intro t ht0 ht1 x
        refine Iff.trans EReal.coe_lt_coe_iff.symm ?_
        rw [← erealLowerQuantile_eq_quantile (P.1 : Measure ℝ) ht0 ht1]
        exact coe_lt_erealLowerQuantile_iff_measureReal (P.1 : Measure ℝ) ht0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set q : ℝ := (P.1 : Measure ℝ).quantile γ
      have hlt_cdf : (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2)) < γ :=
        (hlt_iff hγ_Ioo.1 hγ_Ioo.2 (q - ε / 2)).mp (sub_lt_self q (half_pos hε))
      refine ⟨min (γ / 2) (γ - (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2))),
        lt_min (half_pos hγ_Ioo.1) (sub_pos.mpr hlt_cdf), ?_⟩
      intro t ht hdist
      rw [Real.dist_eq, abs_lt] at hdist
      have ht_lt : t < γ := ht
      have ht0 : 0 < t := by
        linarith [min_le_left (γ / 2) (γ - (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2))),
          hγ_Ioo.1]
      have ht1 : t < 1 := ht_lt.trans hγ_Ioo.2
      have hcdf_lt : (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2)) < t := by
        linarith [min_le_right (γ / 2) (γ - (P.1 : Measure ℝ).real (Set.Iic (q - ε / 2)))]
      have hqt_gt : q - ε / 2 < (P.1 : Measure ℝ).quantile t :=
        (hlt_iff ht0 ht1 (q - ε / 2)).mpr hcdf_lt
      have hqt_le : (P.1 : Measure ℝ).quantile t ≤ q :=
        (P.1 : Measure ℝ).monotoneOn_quantile ⟨ht0, ht1⟩ hγ_Ioo ht_lt.le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hqt_le), neg_sub]
      linarith
    let kn : ℕ → ℕ := fun n ↦ Nat.ceil (N n * γ) - 1
    have hkn_lt : ∀ n : ℕ, (kn n : ℝ) / N n < γ := by
      intro n
      have hN_pos : 0 < N n := by dsimp [N]; positivity
      have hNy_pos : 0 < N n * γ := mul_pos hN_pos hγ_Ioo.1
      have hceil_pos : 1 ≤ Nat.ceil (N n * γ) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hNy_pos).ne'
      rw [div_lt_iff₀ hN_pos, mul_comm]
      have hcast : (kn n : ℝ) = (Nat.ceil (N n * γ) : ℝ) - 1 := by
        dsimp [kn]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have hceil_lt := Nat.ceil_lt_add_one hNy_pos.le
      linarith
    have hkn_tend : Tendsto (fun n : ℕ ↦ (kn n : ℝ) / N n) atTop (𝓝[<] γ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hkn_lt⟩
      have hN_pos : ∀ n : ℕ, 0 < N n := fun n ↦ by dsimp [N]; positivity
      have h_lo : ∀ n : ℕ, γ - 1 / N n ≤ (kn n : ℝ) / N n := fun n ↦ by
        have hNy_pos : 0 < N n * γ := mul_pos (hN_pos n) hγ_Ioo.1
        have hceil_pos : 1 ≤ Nat.ceil (N n * γ) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hNy_pos).ne'
        have hcast : (kn n : ℝ) = (Nat.ceil (N n * γ) : ℝ) - 1 := by
          dsimp [kn]
          rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        have h1 : N n * γ - 1 ≤ (kn n : ℝ) := by linarith [Nat.le_ceil (N n * γ)]
        rw [le_div_iff₀ (hN_pos n)]
        have : (γ - 1 / N n) * N n = N n * γ - 1 := by
          field_simp [(hN_pos n).ne']
        linarith
      have h_hi : ∀ n : ℕ, (kn n : ℝ) / N n ≤ γ := fun n ↦ (hkn_lt n).le
      have hN_tend : Tendsto (fun n : ℕ ↦ γ - 1 / N n) atTop (𝓝 γ) := by
        have ht : Tendsto (fun n : ℕ ↦ 1 / N n) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine this.congr fun n ↦ ?_
          dsimp [N]
          push_cast
          ring
        simpa only [sub_zero] using tendsto_const_nhds.sub ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hN_tend tendsto_const_nhds h_lo h_hi
    have hlim_prod : Tendsto
        (fun n : ℕ ↦ (P.1 : Measure ℝ).quantile ((kn n : ℝ) / N n) * w ((kn n : ℝ) / N n))
        atTop (𝓝 ((P.1 : Measure ℝ).quantile γ * w γ)) :=
      (hq_cont.tendsto.comp hkn_tend).mul
        ((hwc_γ hγ).continuousWithinAt.tendsto.comp hkn_tend)
    refine hlim_prod.congr' ?_
    have hev1 : ∀ᶠ n : ℕ in atTop, 1 < N n * γ := by
      have ht : Tendsto (fun n : ℕ ↦ N n * γ) atTop atTop :=
        Tendsto.atTop_mul_const hγ_Ioo.1
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ht.eventually_gt_atTop 1
    have hev2 : ∀ᶠ n : ℕ in atTop, N n * γ ≤ (n : ℝ) + 2 := by
      refine Eventually.of_forall fun n ↦ ?_
      have hN_pos : 0 < N n := by dsimp [N]; positivity
      dsimp [N]
      nlinarith [hγ_Ioo.2]
    filter_upwards [hev1, hev2] with n h1 h2
    have hceil_ge2 : 2 ≤ Nat.ceil (N n * γ) := by
      rw [Nat.succ_le_iff]
      exact Nat.lt_ceil.mpr (by exact_mod_cast h1)
    have hkn_ge1 : 1 ≤ kn n := Nat.le_sub_of_add_le hceil_ge2
    have hkn_le : kn n ≤ n + 1 := by
      have hle : Nat.ceil (N n * γ) ≤ n + 2 := Nat.ceil_le.mpr (by exact_mod_cast h2)
      dsimp [kn]
      omega
    have hkn_mem : kn n ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hkn_ge1, hkn_le⟩
    have hN_pos : 0 < N n := by dsimp [N]; positivity
    have hγ_in : γ ∈ I n (kn n) := by
      refine ⟨hγ, hkn_lt n, ?_⟩
      rw [le_div_iff₀ hN_pos, mul_comm]
      have hceil_pos : 1 ≤ Nat.ceil (N n * γ) := by omega
      have hcast : (kn n : ℝ) = (Nat.ceil (N n * γ) : ℝ) - 1 := by
        dsimp [kn]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith [Nat.le_ceil (N n * γ)]
    dsimp only [g]
    rw [Finset.sum_eq_single (kn n)]
    · rw [Set.indicator_of_mem hγ_in]
    · intro k _ hne
      refine Set.indicator_of_notMem (fun hγk ↦ hne ?_) _
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk1 : (k : ℝ) + 1 ≤ kn n := by exact_mod_cast Nat.succ_le_of_lt hlt
        have := div_le_div_of_nonneg_right hk1 hN_pos.le
        linarith [hγk.2.2, hγ_in.2.1]
      · have hk1 : (kn n : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hgt
        have := div_le_div_of_nonneg_right hk1 hN_pos.le
        linarith [hγ_in.2.2, hγk.2.1]
    · intro hnot; exact absurd hkn_mem hnot

/-- **Measurability of weighted averages of quantiles (`Example \ref{ex:average quantiles}`,
line 521).** For any regulated nonnegative weight function `w` on `[0, 1]` and any subfamily
`S ⊆ weightedQuantileProbaSet w`, `P ↦ weightedQuantileFunctional w P.1` is trace-Giry
measurable. -/
@[fun_prop]
theorem measurable_weightedQuantileFunctional {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ weightedQuantileProbaSet w) :
    Measurable (fun P : ↥S ↦ weightedQuantileFunctional w P.1) := by
  let a : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  let b : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 3)
  have ha0 : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp [a]; positivity
  have hab : ∀ m : ℕ, a m < b m := fun m ↦ by
    dsimp [a, b]
    have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hm
    linarith
  have hb1 : ∀ m : ℕ, b m < 1 := fun m ↦ by
    dsimp [b]
    linarith [ha0 m]
  have htrunc : ∀ m : ℕ,
      Measurable (fun P : ↥S ↦ ∫ γ in Set.Ioo (a m) (b m), (P.1 : Measure ℝ).quantile γ * w γ) :=
    fun m ↦ measurable_setIntegral_Ioo_quantile_mul hw S (ha0 m) (hab m) (hb1 m)
  refine measurable_of_tendsto_metrizable htrunc (tendsto_pi_nhds.mpr fun P ↦ ?_)
  have hint : IntegrableOn (fun γ ↦ (P.1 : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1) :=
    hS P.2
  have h_eq : ∀ m : ℕ,
      (∫ γ in Set.Ioo (a m) (b m), (P.1 : Measure ℝ).quantile γ * w γ) =
        ∫ γ in Set.Ioo (0 : ℝ) 1,
          Set.indicator (Set.Ioo (a m) (b m))
            (fun u ↦ (P.1 : Measure ℝ).quantile u * w u) γ := by
    intro m
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (ha0 m).le (hb1 m).le)]
  simp_rw [h_eq, weightedQuantileFunctional_apply]
  refine tendsto_integral_of_dominated_convergence
    (fun γ ↦ ‖(P.1 : Measure ℝ).quantile γ * w γ‖)
    (fun m ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo)
    hint.norm
    (fun m ↦ Eventually.of_forall fun γ ↦ ?_) ?_
  · by_cases hγm : γ ∈ Set.Ioo (a m) (b m)
    · simp [Set.indicator_of_mem hγm]
    · rw [Set.indicator_of_notMem hγm, norm_zero]
      exact norm_nonneg _
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun γ hγ ↦ ?_
    have ha_tend : Tendsto a atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      refine ht.congr fun m ↦ ?_
      dsimp [a]; push_cast; ring
    have hb_tend : Tendsto b atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ha_tend
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha_tend.eventually (gt_mem_nhds hγ.1), hb_tend.eventually (lt_mem_nhds hγ.2)]
      with m hma hmb
    exact (Set.indicator_of_mem (s := Set.Ioo (a m) (b m)) ⟨hma, hmb⟩
      (fun u ↦ (P.1 : Measure ℝ).quantile u * w u)).symm

/-- Upper Expected Shortfall functional at level `α` on `ProbabilityMeasure ℝ`
(`Example \ref{ex:average quantiles}`, line 523). -/
noncomputable def upperExpectedShortfallFunctional (α : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  expectedShortfall (P : Measure ℝ) α

/-- Definitional unfolding of `upperExpectedShortfallFunctional`. -/
theorem upperExpectedShortfallFunctional_def (α : ℝ) :
    upperExpectedShortfallFunctional α =
      fun P : ProbabilityMeasure ℝ ↦ expectedShortfall (P : Measure ℝ) α :=
  rfl

/-- Evaluation formula for `upperExpectedShortfallFunctional`. -/
@[simp, grind =]
theorem upperExpectedShortfallFunctional_apply (α : ℝ) (P : ProbabilityMeasure ℝ) :
    upperExpectedShortfallFunctional α P = expectedShortfall (P : Measure ℝ) α :=
  rfl

/-- For `α ∈ (0, 1)`, `upperExpectedShortfallFunctional α P` equals
`weightedQuantileFunctional (cvarSpectrum α) P`. -/
theorem upperExpectedShortfallFunctional_eq_weightedQuantileFunctional {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (P : ProbabilityMeasure ℝ) :
    upperExpectedShortfallFunctional α P = weightedQuantileFunctional (cvarSpectrum α) P := by
  rw [upperExpectedShortfallFunctional_apply, weightedQuantileFunctional_eq_spectralRiskMeasure,
    spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall ⟨h0.le, h1⟩]

private lemma isRegulatedWeight_cvarSpectrum {α : ℝ} (h1 : α < 1) :
    IsRegulatedWeight (cvarSpectrum α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr h1
  refine ⟨fun γ _ ↦ ?_, ?_, fun x hx_Icc ↦ ?_, fun x hx_Icc ↦ ?_⟩
  · rw [cvarSpectrum_apply]
    split_ifs
    · positivity
    · exact le_rfl
  · have heq : cvarSpectrum α =
        Set.piecewise (Set.Icc α 1) (fun _ ↦ (1 - α)⁻¹) (fun _ ↦ 0) := by
      ext t
      rw [cvarSpectrum_apply, Set.piecewise]
      rfl
    rw [heq]
    exact measurable_const.piecewise measurableSet_Icc measurable_const
  · rcases le_or_gt x α with hxa | hax
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [cvarSpectrum_apply]
      split_ifs with h
      · exfalso; linarith [h.1, Set.mem_Iio.mp ht]
      · rfl
    · refine ⟨(1 - α)⁻¹, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hax))
        self_mem_nhdsWithin] with t ht
      rw [cvarSpectrum_apply]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨(Set.mem_Ioi.mp ht.1).le, (Set.mem_Iio.mp ht.2).le.trans hx_Icc.2⟩
  · rcases lt_or_ge x α with hxa | hax
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxa)] with t ht
      rw [cvarSpectrum_apply]
      split_ifs with h
      · exfalso; linarith [h.1, Set.mem_Iio.mp ht]
      · rfl
    · rcases eq_or_lt_of_le hx_Icc.2 with rfl | hx1
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [cvarSpectrum_apply]
        split_ifs with h
        · exfalso; linarith [h.2, Set.mem_Ioi.mp ht]
        · rfl
      · refine ⟨(1 - α)⁻¹, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx1))
          self_mem_nhdsWithin] with t ht
        rw [cvarSpectrum_apply]
        split_ifs with h
        · rfl
        · exfalso; exact h ⟨hax.trans (Set.mem_Ioi.mp ht.2).le, (Set.mem_Iio.mp ht.1).le⟩

/-- Trace-Giry measurability of `upperExpectedShortfallFunctional α` on any subfamily of
`integrableProbaSet ℝ` for `α ∈ (0, 1)` (`Example \ref{ex:average quantiles}`, line 523). -/
@[fun_prop]
theorem measurable_upperExpectedShortfallFunctional {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S ↦ upperExpectedShortfallFunctional α P.1) := by
  have heq : (fun P : ↥S ↦ upperExpectedShortfallFunctional α P.1) =
      fun P : ↥S ↦ weightedQuantileFunctional (cvarSpectrum α) P.1 :=
    funext fun P ↦ upperExpectedShortfallFunctional_eq_weightedQuantileFunctional h0 h1 P.1
  rw [heq]
  exact measurable_weightedQuantileFunctional (isRegulatedWeight_cvarSpectrum h1)
    (hS.trans (integrableProbaSet_subset_weightedQuantileProbaSet
      (isRegulatedWeight_cvarSpectrum h1)))

/-- Lower Expected Shortfall functional at level `α` with weight `w = 𝟙_{[0, α]} / α`
(`Example \ref{ex:average quantiles}`, line 523). -/
noncomputable def lowerExpectedShortfallFunctional (α : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  weightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) P

/-- Definitional unfolding of `lowerExpectedShortfallFunctional`. -/
theorem lowerExpectedShortfallFunctional_def (α : ℝ) :
    lowerExpectedShortfallFunctional α =
      weightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) :=
  rfl

/-- Evaluation formula for `lowerExpectedShortfallFunctional`. -/
@[simp, grind =]
theorem lowerExpectedShortfallFunctional_apply (α : ℝ) (P : ProbabilityMeasure ℝ) :
    lowerExpectedShortfallFunctional α P =
      weightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) P :=
  rfl

private lemma isRegulatedWeight_indicator_Icc {a b c : ℝ} (hc : 0 ≤ c) :
    IsRegulatedWeight (Set.indicator (Set.Icc a b) (fun _ ↦ c)) := by
  refine ⟨fun γ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc) γ,
    measurable_const.indicator measurableSet_Icc, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · by_cases hx : x ∈ Set.Ioc a b
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx.1))
        self_mem_nhdsWithin] with t ht
      have hmem : t ∈ Set.Icc a b :=
        ⟨(Set.mem_Ioi.mp ht.1).le, (Set.mem_Iio.mp ht.2).le.trans hx.2⟩
      simp [Set.indicator_of_mem hmem]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hxa | hbx
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.1, Set.mem_Iio.mp ht]
        simp [Set.indicator_of_notMem hnmem]
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hbx)] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.2, Set.mem_Ioi.mp ht]
        simp [Set.indicator_of_notMem hnmem]
  · by_cases hx : x ∈ Set.Ico a b
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx.2))
        self_mem_nhdsWithin] with t ht
      have hmem : t ∈ Set.Icc a b :=
        ⟨hx.1.trans (Set.mem_Ioi.mp ht.2).le, (Set.mem_Iio.mp ht.1).le⟩
      simp [Set.indicator_of_mem hmem]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hxa | hbx
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxa)] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.1, Set.mem_Iio.mp ht]
        simp [Set.indicator_of_notMem hnmem]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.2, Set.mem_Ioi.mp ht]
        simp [Set.indicator_of_notMem hnmem]

/-- Trace-Giry measurability of `lowerExpectedShortfallFunctional α` on any subfamily of
`integrableProbaSet ℝ` for `α ∈ (0, 1)` (`Example \ref{ex:average quantiles}`, line 523). -/
@[fun_prop]
theorem measurable_lowerExpectedShortfallFunctional {α : ℝ} (h0 : 0 < α)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S ↦ lowerExpectedShortfallFunctional α P.1) :=
  measurable_weightedQuantileFunctional (isRegulatedWeight_indicator_Icc (inv_nonneg.mpr h0.le))
    (hS.trans (integrableProbaSet_subset_weightedQuantileProbaSet
      (isRegulatedWeight_indicator_Icc (inv_nonneg.mpr h0.le))))

/-- Range Value at Risk functional at levels `0 < α < β < 1` with weight
`w = 𝟙_{[α, β]} / (β - α)` (`Example \ref{ex:average quantiles}`, line 523). -/
noncomputable def rangeVaRFunctional (α β : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  weightedQuantileFunctional (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) P

/-- Definitional unfolding of `rangeVaRFunctional`. -/
theorem rangeVaRFunctional_def (α β : ℝ) :
    rangeVaRFunctional α β =
      weightedQuantileFunctional (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) :=
  rfl

/-- Evaluation formula for `rangeVaRFunctional`. -/
@[simp, grind =]
theorem rangeVaRFunctional_apply (α β : ℝ) (P : ProbabilityMeasure ℝ) :
    rangeVaRFunctional α β P =
      weightedQuantileFunctional (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) P :=
  rfl

/-- Trace-Giry measurability of `rangeVaRFunctional α β` on any subfamily of
`ProbabilityMeasure ℝ` for `0 < α < β < 1` (`Example \ref{ex:average quantiles}`, line 523). -/
@[fun_prop]
theorem measurable_rangeVaRFunctional {α β : ℝ} (h0 : 0 < α) (hab : α < β) (h1 : β < 1)
    (S : Set (ProbabilityMeasure ℝ)) :
    Measurable (fun P : ↥S ↦ rangeVaRFunctional α β P.1) := by
  have hw : IsRegulatedWeight (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) :=
    isRegulatedWeight_indicator_Icc (inv_nonneg.mpr (sub_pos.mpr hab).le)
  refine measurable_weightedQuantileFunctional hw fun P _ ↦ ?_
  rw [mem_weightedQuantileProbaSet_iff]
  let C : ℝ := max (|(P : Measure ℝ).quantile α|) (|(P : Measure ℝ).quantile β|) * (β - α)⁻¹
  refine IntegrableOn.mono_set ?_ Subset.rfl
  have h_eq : Set.EqOn
      (fun γ ↦ (P : Measure ℝ).quantile γ *
        Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹) γ)
      (Set.indicator (Set.Icc α β) (fun γ ↦ (P : Measure ℝ).quantile γ * (β - α)⁻¹))
      (Set.Ioo (0 : ℝ) 1) := fun γ _ ↦ by
    by_cases hγ : γ ∈ Set.Icc α β
    · simp [Set.indicator_of_mem hγ]
    · simp [Set.indicator_of_notMem hγ]
  rw [integrableOn_congr_fun h_eq measurableSet_Ioo]
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (inv_nonneg.mpr (sub_pos.mpr hab).le)
  refine IntegrableOn.of_bound (measure_Ioo_lt_top (μ := volume))
    ((((P : Measure ℝ).measurable_quantile.mul measurable_const).indicator
      measurableSet_Icc).aestronglyMeasurable) C ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun γ _ ↦ ?_
  by_cases hγ : γ ∈ Set.Icc α β
  · rw [Set.indicator_of_mem hγ, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le)]
    have hq_lo : (P : Measure ℝ).quantile α ≤ (P : Measure ℝ).quantile γ :=
      (P : Measure ℝ).monotoneOn_quantile ⟨h0, hab.trans h1⟩
        ⟨h0.trans_le hγ.1, hγ.2.trans_lt h1⟩ hγ.1
    have hq_hi : (P : Measure ℝ).quantile γ ≤ (P : Measure ℝ).quantile β :=
      (P : Measure ℝ).monotoneOn_quantile ⟨h0.trans_le hγ.1, hγ.2.trans_lt h1⟩
        ⟨h0.trans hab, h1⟩ hγ.2
    have hq_abs : |(P : Measure ℝ).quantile γ| ≤
        max (|(P : Measure ℝ).quantile α|) (|(P : Measure ℝ).quantile β|) := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hq_lo),
        hq_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact mul_le_mul_of_nonneg_right hq_abs (inv_nonneg.mpr (sub_pos.mpr hab).le)
  · rw [Set.indicator_of_notMem hγ, norm_zero]
    exact hC_nonneg

end WeightedQuantiles

/-! ### Section 2: Composed threshold evaluations (`\label{lem:technical}`) -/

section ComposedThresholds

/-- **First claim of `Lemma \label{lem:technical}` (eq. `\eqref{eq:composed}`, line 530).**
For any trace-Giry measurable functional `T : ↥S → ℝ`, `F ↦ evalProba (Set.Ioi (T F)) F.1` is
trace-Giry measurable on `↥S`. -/
@[fun_prop]
theorem measurable_evalProba_Ioi_of_measurable {S : Set (ProbabilityMeasure ℝ)} {T : ↥S → ℝ}
    (hT : Measurable T) :
    Measurable (fun F : ↥S ↦ evalProba (Set.Ioi (T F)) F.1) := by
  simpa only [evalProba_apply] using measurable_measureReal_Ioi_subtype hT

/-- **Second claim of `Lemma \label{lem:technical}` (eq. `\eqref{eq:composed}`, line 531).**
For any trace-Giry measurable functional `T : ↥S → ℝ`, `F ↦ evalProba (Set.Iio (T F)) F.1` is
trace-Giry measurable on `↥S`. -/
@[fun_prop]
theorem measurable_evalProba_Iio_of_measurable {S : Set (ProbabilityMeasure ℝ)} {T : ↥S → ℝ}
    (hT : Measurable T) :
    Measurable (fun F : ↥S ↦ evalProba (Set.Iio (T F)) F.1) := by
  simpa only [evalProba_apply] using measurable_measureReal_Iio_subtype hT

/-- **Third claim of `Lemma \label{lem:technical}` (eq. `\eqref{eq:composed}`, line 532).**
For any trace-Giry measurable functional `T : ↥S → ℝ`, `F ↦ evalProba {T F} F.1` is
trace-Giry measurable on `↥S`. -/
@[fun_prop]
theorem measurable_evalProba_singleton_of_measurable {S : Set (ProbabilityMeasure ℝ)} {T : ↥S → ℝ}
    (hT : Measurable T) :
    Measurable (fun F : ↥S ↦ evalProba {T F} F.1) := by
  simpa only [evalProba_apply] using measurable_measureReal_singleton_subtype hT

end ComposedThresholds

/-! ### Section 3: Conditional Value at Risk and Expected Shortfall (`\label{ex:CoVaR}`) -/

section CoVaRAndCoES

/-- First marginal distribution $\mathrm{P}_X$ of a bivariate probability law
$\mathrm{P}_{X,Y} \in \mathcal{P}(\mathbb{R}^2)$. -/
noncomputable def fstMarginalProba (P : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure ℝ :=
  P.map Prod.fst

/-- Definitional unfolding of `fstMarginalProba`. -/
theorem fstMarginalProba_def :
    fstMarginalProba = fun P : ProbabilityMeasure (ℝ × ℝ) ↦ P.map Prod.fst :=
  rfl

/-- Evaluation of `fstMarginalProba P` on a measurable set `B : Set ℝ`. -/
theorem evalProba_fstMarginalProba {B : Set ℝ} (hB : MeasurableSet B)
    (P : ProbabilityMeasure (ℝ × ℝ)) :
    evalProba B (fstMarginalProba P) = evalProba (B ×ˢ Set.univ) P := by
  rw [fstMarginalProba_def, evalProba_apply, evalProba_apply,
    ProbabilityMeasure.toMeasure_map P,
    Measure.real_def, Measure.map_apply measurable_fst hB, ← Measure.real_def]
  congr 1
  ext ⟨x, y⟩
  simp

/-- `fstMarginalProba` is Giry-measurable from `ProbabilityMeasure (ℝ × ℝ)` to
`ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem measurable_fstMarginalProba : Measurable fstMarginalProba := by
  rw [measurable_probabilityMeasure_iff_forall_evalProba]
  intro B hB
  have heq : (fun P : ProbabilityMeasure (ℝ × ℝ) ↦ evalProba B (fstMarginalProba P)) =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦ evalProba (B ×ˢ Set.univ) P :=
    funext (evalProba_fstMarginalProba hB)
  rw [heq]
  exact measurable_evalProba (hB.prod MeasurableSet.univ)

/-- Unnormalized/normalized upper-tail conditional measure used to define `covarCondDist`. -/
noncomputable def covarCondMeasure (β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    Measure ℝ :=
  let v := valueAtRiskFunctional β (fstMarginalProba P)
  let pX_gt := evalProba (Set.Ioi v) (fstMarginalProba P)
  let pX_eq := evalProba {v} (fstMarginalProba P)
  let w₁ : ℝ := (1 - β)⁻¹
  let w₂ : ℝ := (1 - β - pX_gt) / ((1 - β) * pX_eq)
  ENNReal.ofReal w₁ • (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd) +
    ENNReal.ofReal w₂ • (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd)

/-- `covarCondMeasure β P` is a probability measure whenever `0 < β < 1`. -/
lemma isProbabilityMeasure_covarCondMeasure {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (P : ProbabilityMeasure (ℝ × ℝ)) :
    IsProbabilityMeasure (covarCondMeasure β P) := by
  refine ⟨?_⟩
  let PX := fstMarginalProba P
  let v := valueAtRiskFunctional β PX
  have h1β : 0 < 1 - β := sub_pos.mpr h1
  have hcdf_ge : β ≤ (PX : Measure ℝ).real (Set.Iic v) := by
    have hq := (Measure.quantile_le_iff (PX : Measure ℝ) h0 h1).mp
      (valueAtRiskFunctional_eq_quantile β PX).symm.le
    rwa [cdf_eq_real] at hq
  have hcdf_lt : (PX : Measure ℝ).real (Set.Iio v) ≤ β := by
    let xn : ℕ → ℝ := fun n ↦ v - 1 / ((n : ℝ) + 1)
    have hmono : Monotone (fun n : ℕ ↦ Set.Iic (xn n)) := by
      intro m n hmn
      refine Set.Iic_subset_Iic.mpr ?_
      dsimp [xn]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    have hunion : (⋃ n : ℕ, Set.Iic (xn n)) = Set.Iio v := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
      constructor
      · rintro ⟨n, hxn⟩
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [xn] at hxn
        linarith
      · intro hxv
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (v - x))
        refine ⟨n, ?_⟩
        dsimp [xn]
        have h1 : 1 / ((n : ℝ) + 1) ≤ v - x := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (n : ℝ) * (v - x) := (div_lt_iff₀ (sub_pos.mpr hxv)).mp hn
          nlinarith [sub_pos.mpr hxv]
        linarith
    have ht_enn : Tendsto (fun n : ℕ ↦ (PX : Measure ℝ) (Set.Iic (xn n)))
        atTop (𝓝 ((PX : Measure ℝ) (Set.Iio v))) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    have ht : Tendsto (fun n : ℕ ↦ (PX : Measure ℝ).real (Set.Iic (xn n)))
        atTop (𝓝 ((PX : Measure ℝ).real (Set.Iio v))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht_enn
    refine le_of_tendsto' ht fun n ↦ ?_
    have hx_lt : xn n < (PX : Measure ℝ).quantile β := by
      rw [← valueAtRiskFunctional_eq_quantile]
      change v - 1 / ((n : ℝ) + 1) < v
      exact sub_lt_self v (by positivity)
    have hlt := (Measure.lt_quantile_iff (PX : Measure ℝ) h0 h1).mp hx_lt
    rw [cdf_eq_real] at hlt
    exact hlt.le
  have hIoi_eq : evalProba (Set.Ioi v) PX = 1 - (PX : Measure ℝ).real (Set.Iic v) := by
    rw [evalProba_apply, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hIic_split : (PX : Measure ℝ).real (Set.Iic v) =
      (PX : Measure ℝ).real (Set.Iio v) + evalProba {v} PX := by
    rw [evalProba_apply, ← measureReal_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_singleton_iff.mp h2 ▸ h1).ne rfl)
      (measurableSet_singleton v), Set.Iio_union_right]
  have hnum_nonneg : 0 ≤ 1 - β - evalProba (Set.Ioi v) PX := by linarith
  have hnum_le : 1 - β - evalProba (Set.Ioi v) PX ≤ evalProba {v} PX := by linarith
  have hm1 : (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd) Set.univ =
      ENNReal.ofReal (evalProba (Set.Ioi v) PX) := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      evalProba_fstMarginalProba measurableSet_Ioi P, evalProba_apply,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hm2 : (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd) Set.univ =
      ENNReal.ofReal (evalProba {v} PX) := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      evalProba_fstMarginalProba (measurableSet_singleton v) P, evalProba_apply,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change (covarCondMeasure β P) Set.univ = 1
  rw [covarCondMeasure]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (1 - β)⁻¹ *
      (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd) Set.univ +
    ENNReal.ofReal ((1 - β - evalProba (Set.Ioi v) PX) / ((1 - β) * evalProba {v} PX)) *
      (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd) Set.univ = 1
  rw [hm1, hm2, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1β.le),
    ← ENNReal.ofReal_mul (div_nonneg hnum_nonneg
      (mul_nonneg h1β.le (evalProba_nonneg {v} PX))),
    ← ENNReal.ofReal_add
      (mul_nonneg (inv_nonneg.mpr h1β.le) (evalProba_nonneg (Set.Ioi v) PX))
      (mul_nonneg (div_nonneg hnum_nonneg (mul_nonneg h1β.le (evalProba_nonneg {v} PX)))
        (evalProba_nonneg {v} PX))]
  suffices hsum : (1 - β)⁻¹ * evalProba (Set.Ioi v) PX +
      (1 - β - evalProba (Set.Ioi v) PX) / ((1 - β) * evalProba {v} PX) * evalProba {v} PX = 1 by
    rw [hsum, ENNReal.ofReal_one]
  rcases eq_or_ne (evalProba {v} PX) 0 with heq0 | hne0
  · have hnum0 : 1 - β - evalProba (Set.Ioi v) PX = 0 := le_antisymm (heq0 ▸ hnum_le) hnum_nonneg
    rw [heq0, mul_zero, add_zero]
    have : evalProba (Set.Ioi v) PX = 1 - β := by linarith
    rw [this, inv_mul_cancel₀ h1β.ne']
  · field_simp [h1β.ne', hne0]
    ring

/-- The discontinuity-corrected CoVaR/CoES conditional distribution map
$\eta : \mathcal{P}(\mathbb{R}^2) \to \mathcal{P}(\mathbb{R})$ (`Example \ref{ex:CoVaR}`,
lines 568–574, following Fissler & Hoga 2021, Remark C.1). For $\beta \in (0, 1)$, it returns the
exact upper-tail conditional distribution given $X \succcurlyeq \mathrm{VaR}_\beta(X)$ with
$0/0 = 0$; outside $(0, 1)$ it defaults to $\delta_0$. -/
noncomputable def covarCondDist (β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    ProbabilityMeasure ℝ :=
  if h : 0 < β ∧ β < 1 then
    ⟨covarCondMeasure β P, isProbabilityMeasure_covarCondMeasure h.1 h.2 P⟩
  else
    ⟨Measure.dirac 0, inferInstance⟩

/-- Evaluation formula for `covarCondDist β P` on any Borel set `B : Set ℝ` for `β ∈ (0, 1)`
(`Example \ref{ex:CoVaR}`, lines 568–573). -/
theorem evalProba_covarCondDist {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (P : ProbabilityMeasure (ℝ × ℝ)) {B : Set ℝ} (hB : MeasurableSet B) :
    evalProba B (covarCondDist β P) =
      (1 - β)⁻¹ *
        (evalProba (Set.Ioi (valueAtRiskFunctional β (fstMarginalProba P)) ×ˢ B) P +
          (1 - β - evalProba (Set.Ioi (valueAtRiskFunctional β (fstMarginalProba P)))
            (fstMarginalProba P)) *
          evalProba ({valueAtRiskFunctional β (fstMarginalProba P)} ×ˢ B) P /
          evalProba {valueAtRiskFunctional β (fstMarginalProba P)} (fstMarginalProba P)) := by
  have hβ : 0 < β ∧ β < 1 := ⟨h0, h1⟩
  have h1β : 0 < 1 - β := sub_pos.mpr h1
  let PX := fstMarginalProba P
  let v := valueAtRiskFunctional β PX
  have hcdf_ge : β ≤ (PX : Measure ℝ).real (Set.Iic v) := by
    have hq := (Measure.quantile_le_iff (PX : Measure ℝ) h0 h1).mp
      (valueAtRiskFunctional_eq_quantile β PX).symm.le
    rwa [cdf_eq_real] at hq
  have hIoi_eq : evalProba (Set.Ioi v) PX = 1 - (PX : Measure ℝ).real (Set.Iic v) := by
    rw [evalProba_apply, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hnum_nonneg : 0 ≤ 1 - β - evalProba (Set.Ioi v) PX := by linarith
  have hcoe : (covarCondDist β P : Measure ℝ) = covarCondMeasure β P := by
    rw [covarCondDist]
    exact congrArg (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ))
      (dite_eq_left (α := ProbabilityMeasure ℝ) hβ)
  rw [evalProba_apply, hcoe]
  rw [covarCondMeasure]
  have hm1 : (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd).real B =
      evalProba (Set.Ioi v ×ˢ B) P := by
    rw [Measure.real_def, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hB.preimage measurable_snd), ← Measure.real_def, evalProba_apply]
    congr 1
    ext ⟨x, y⟩
    simp [and_comm]
  have hm2 : (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd).real B =
      evalProba ({v} ×ˢ B) P := by
    rw [Measure.real_def, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hB.preimage measurable_snd), ← Measure.real_def, evalProba_apply]
    congr 1
    ext ⟨x, y⟩
    simp [and_comm]
  have hfin1 : (ENNReal.ofReal (1 - β)⁻¹ •
      (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd)) B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin2 : (ENNReal.ofReal ((1 - β - evalProba (Set.Ioi v) PX) /
      ((1 - β) * evalProba {v} PX)) •
      (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd)) B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real_def, FunLike.coe_add, Pi.add_apply, ENNReal.toReal_add hfin1 hfin2,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr h1β.le), ← Measure.real_def, hm1,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hnum_nonneg
      (mul_nonneg h1β.le (evalProba_nonneg {v} PX))),
    ← Measure.real_def, hm2, div_eq_mul_inv, mul_inv]
  ring

private noncomputable def sliceProbaMeasure (B : Set ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    Measure ℝ :=
  if 0 < evalProba (Set.univ ×ˢ B) P then
    ENNReal.ofReal (evalProba (Set.univ ×ˢ B) P)⁻¹ •
      (((P : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ B)).map Prod.fst)
  else
    Measure.dirac 0

private lemma isProbabilityMeasure_sliceProbaMeasure (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) :
    IsProbabilityMeasure (sliceProbaMeasure B P) := by
  refine ⟨?_⟩
  dsimp only [sliceProbaMeasure]
  split_ifs with hpos
  · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
      ← evalProba_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · exact measure_univ

private noncomputable def sliceProba (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure ℝ :=
  ⟨sliceProbaMeasure B P, isProbabilityMeasure_sliceProbaMeasure B P⟩

private lemma evalProba_sliceProba (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) {C : Set ℝ} (hC : MeasurableSet C) :
    evalProba C (sliceProba B P) =
      if 0 < evalProba (Set.univ ×ˢ B) P then
        evalProba (C ×ˢ B) P / evalProba (Set.univ ×ˢ B) P
      else
        (Measure.dirac (0 : ℝ)).real C := by
  rw [evalProba_apply]
  change (sliceProbaMeasure B P).real C = _
  dsimp only [sliceProbaMeasure]
  split_ifs with hpos
  · rw [Measure.real_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
      Measure.map_apply measurable_fst hC,
      Measure.restrict_apply (hC.preimage measurable_fst),
      ← Measure.real_def, evalProba_apply, div_eq_inv_mul]
    congr 2
    ext ⟨x, y⟩
    simp
  · rfl

private lemma measurable_sliceProba {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (sliceProba B) := by
  rw [measurable_probabilityMeasure_iff_forall_evalProba]
  intro C hC
  have heq : (fun P : ProbabilityMeasure (ℝ × ℝ) ↦ evalProba C (sliceProba B P)) =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦
        if 0 < evalProba (Set.univ ×ˢ B) P then
          evalProba (C ×ˢ B) P / evalProba (Set.univ ×ˢ B) P
        else
          (Measure.dirac (0 : ℝ)).real C :=
    funext fun P ↦ evalProba_sliceProba B P hC
  rw [heq]
  exact ((measurable_evalProba (hC.prod hB)).div
    (measurable_evalProba (MeasurableSet.univ.prod hB))).piecewise
    (measurableSet_lt measurable_const (measurable_evalProba (MeasurableSet.univ.prod hB)))
    measurable_const

private lemma evalProba_prod_eq_mul_sliceProba (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) {C : Set ℝ} (hC : MeasurableSet C) :
    evalProba (C ×ˢ B) P = evalProba (Set.univ ×ˢ B) P * evalProba C (sliceProba B P) := by
  rw [evalProba_sliceProba B P hC]
  split_ifs with hpos
  · exact (mul_div_cancel₀ _ hpos.ne').symm
  · push Not at hpos
    have h0 : evalProba (Set.univ ×ˢ B) P = 0 :=
      le_antisymm hpos (evalProba_nonneg (Set.univ ×ˢ B) P)
    have hle : evalProba (C ×ˢ B) P ≤ evalProba (Set.univ ×ˢ B) P := by
      rw [evalProba_apply, evalProba_apply]
      exact measureReal_mono (Set.prod_mono (Set.subset_univ C) Subset.rfl)
    rw [h0, zero_mul]
    exact le_antisymm (h0 ▸ hle) (evalProba_nonneg (C ×ˢ B) P)

private lemma measurable_evalProba_prod_threshold_Ioi {S : Set (ProbabilityMeasure (ℝ × ℝ))}
    {T : ↥S → ℝ} (hT : Measurable T) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun P : ↥S ↦ evalProba (Set.Ioi (T P) ×ˢ B) P.1) := by
  have heq : (fun P : ↥S ↦ evalProba (Set.Ioi (T P) ×ˢ B) P.1) =
      fun P : ↥S ↦
        evalProba (Set.univ ×ˢ B) P.1 *
          ((sliceProba B P.1 : Measure ℝ).real (Set.Ioi (T P))) := by
    ext P
    rw [evalProba_prod_eq_mul_sliceProba B P.1 measurableSet_Ioi, evalProba_apply (Set.Ioi (T P))]
  rw [heq]
  exact (measurable_evalProba_subtype (MeasurableSet.univ.prod hB)).mul
    (measurable_measureReal_Ioi_of_measurable
      ((measurable_sliceProba hB).comp measurable_subtype_coe) hT)

private lemma measurable_evalProba_prod_threshold_singleton
    {S : Set (ProbabilityMeasure (ℝ × ℝ))}
    {T : ↥S → ℝ} (hT : Measurable T) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun P : ↥S ↦ evalProba ({T P} ×ˢ B) P.1) := by
  have heq : (fun P : ↥S ↦ evalProba ({T P} ×ˢ B) P.1) =
      fun P : ↥S ↦
        evalProba (Set.univ ×ˢ B) P.1 *
          ((sliceProba B P.1 : Measure ℝ).real {T P}) := by
    ext P
    rw [evalProba_prod_eq_mul_sliceProba B P.1 (measurableSet_singleton _), evalProba_apply {T P}]
  rw [heq]
  exact (measurable_evalProba_subtype (MeasurableSet.univ.prod hB)).mul
    (measurable_measureReal_singleton_of_measurable
      ((measurable_sliceProba hB).comp measurable_subtype_coe) hT)

/-- **Measurability of the CoVaR/CoES conditioning map (`Example \ref{ex:CoVaR}`, line 575).**
For any $\beta \in (0, 1)$ and any subfamilies `S₂ : Set (ProbabilityMeasure (ℝ × ℝ))` and
`S₁ : Set (ProbabilityMeasure ℝ)` with `∀ P ∈ S₂, covarCondDist β P ∈ S₁`, the induced map
`P ↦ ⟨covarCondDist β P.1, hmem P.1 P.2⟩` is measurable for the trace Giry $\sigma$-algebras. -/
theorem measurable_covarCondDist {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {S₂ : Set (ProbabilityMeasure (ℝ × ℝ))} {S₁ : Set (ProbabilityMeasure ℝ)}
    (hmem : ∀ P ∈ S₂, covarCondDist β P ∈ S₁) :
    Measurable (fun P : ↥S₂ ↦ (⟨covarCondDist β P.1, hmem P.1 P.2⟩ : ↥S₁)) := by
  rw [measurable_subtype_probabilityMeasure_iff_forall_evalProba]
  intro B hB
  let v : ↥S₂ → ℝ := fun P ↦ valueAtRiskFunctional β (fstMarginalProba P.1)
  have hv : Measurable v :=
    (measurable_valueAtRiskFunctional β).comp
      (measurable_fstMarginalProba.comp measurable_subtype_coe)
  have hPX_meas : Measurable (fun P : ↥S₂ ↦ fstMarginalProba P.1) :=
    measurable_fstMarginalProba.comp measurable_subtype_coe
  have hpX_gt : Measurable (fun P : ↥S₂ ↦ evalProba (Set.Ioi (v P)) (fstMarginalProba P.1)) := by
    simpa only [evalProba_apply] using measurable_measureReal_Ioi_of_measurable hPX_meas hv
  have hpX_eq : Measurable (fun P : ↥S₂ ↦ evalProba {v P} (fstMarginalProba P.1)) := by
    simpa only [evalProba_apply] using measurable_measureReal_singleton_of_measurable hPX_meas hv
  have heq : (fun P : ↥S₂ ↦ evalProba B (covarCondDist β P.1)) =
      fun P : ↥S₂ ↦
        (1 - β)⁻¹ *
          (evalProba (Set.Ioi (v P) ×ˢ B) P.1 +
            (1 - β - evalProba (Set.Ioi (v P)) (fstMarginalProba P.1)) *
            evalProba ({v P} ×ˢ B) P.1 /
            evalProba {v P} (fstMarginalProba P.1)) :=
    funext fun P ↦ evalProba_covarCondDist h0 h1 P.1 hB
  rw [heq]
  refine measurable_const.mul
    ((measurable_evalProba_prod_threshold_Ioi hv hB).add
      (((measurable_const.sub hpX_gt).mul
        (measurable_evalProba_prod_threshold_singleton hv hB)).div hpX_eq))

/-- Conditional Value at Risk $\mathrm{CoVaR}_{\alpha, \beta}(\mathrm{P}_{X,Y}) =
\mathrm{VaR}_\alpha(\eta(\mathrm{P}_{X,Y}))$ (`Example \ref{ex:CoVaR}`, line 562). -/
noncomputable def coVaRFunctional (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  valueAtRiskFunctional α (covarCondDist β P)

/-- Definitional unfolding of `coVaRFunctional`. -/
theorem coVaRFunctional_def (α β : ℝ) :
    coVaRFunctional α β =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦ valueAtRiskFunctional α (covarCondDist β P) :=
  rfl

/-- Evaluation formula for `coVaRFunctional`. -/
@[simp, grind =]
theorem coVaRFunctional_apply (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    coVaRFunctional α β P = valueAtRiskFunctional α (covarCondDist β P) :=
  rfl

/-- Trace-Giry measurability of `coVaRFunctional α β` on any subfamily `S₂` for `β ∈ (0, 1)`
(`Example \ref{ex:CoVaR}`, line 563). -/
@[fun_prop]
theorem measurable_coVaRFunctional (α : ℝ) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (S₂ : Set (ProbabilityMeasure (ℝ × ℝ))) :
    Measurable (fun P : ↥S₂ ↦ coVaRFunctional α β P.1) :=
  (measurable_valueAtRiskFunctional_subtype Set.univ α).comp
    (measurable_covarCondDist h0 h1 fun _ _ ↦ Set.mem_univ _)

/-- Conditional Expected Shortfall $\mathrm{CoES}_{\alpha, \beta}(\mathrm{P}_{X,Y}) =
\mathrm{ES}_\alpha(\eta(\mathrm{P}_{X,Y}))$ (`Example \ref{ex:CoVaR}`, line 562). -/
noncomputable def coESFunctional (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  upperExpectedShortfallFunctional α (covarCondDist β P)

/-- Definitional unfolding of `coESFunctional`. -/
theorem coESFunctional_def (α β : ℝ) :
    coESFunctional α β =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦ upperExpectedShortfallFunctional α (covarCondDist β P) :=
  rfl

/-- Evaluation formula for `coESFunctional`. -/
@[simp, grind =]
theorem coESFunctional_apply (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    coESFunctional α β P = upperExpectedShortfallFunctional α (covarCondDist β P) :=
  rfl

/-- Trace-Giry measurability of `coESFunctional α β` on any subfamily `S₂` with
`covarCondDist β '' S₂ ⊆ integrableProbaSet ℝ` for `α, β ∈ (0, 1)`
(`Example \ref{ex:CoVaR}`, line 563). -/
@[fun_prop]
theorem measurable_coESFunctional {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {S₂ : Set (ProbabilityMeasure (ℝ × ℝ))}
    (hmem : ∀ P ∈ S₂, covarCondDist β P ∈ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S₂ ↦ coESFunctional α β P.1) :=
  (measurable_upperExpectedShortfallFunctional hα0 hα1 Subset.rfl).comp
    (measurable_covarCondDist hβ0 hβ1 hmem)

end CoVaRAndCoES

/-! ### Section 4: Continuity of statistical functionals (lines 579–591) -/

section ContinuityRemark

/-- **Weak continuity implies trace-Giry measurability (lines 580–582).** On any Borel subset
`O ⊆ EuclideanSpace ℝ (Fin d)` and any subfamily `S : Set (ProbabilityMeasure ↥O)`, a functional
`T : ↥S → ℝ` that is continuous with respect to the topology of weak convergence is measurable
for the trace Giry $\sigma$-algebra on `↥S`. -/
theorem measurable_of_continuous_weakBorel {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : MeasurableSet O) (S : Set (ProbabilityMeasure ↥O)) {T : ↥S → ℝ}
    (hT : Continuous T) :
    Measurable T := by
  have : BorelSpace ↥S := traceGiry_eq_weakBorel_euclidean hO S
  exact hT.measurable

/-- **Weak continuity characterization for interior quantiles (line 583, van der Vaart
Lemma 21.2).** For any `P₀ : ProbabilityMeasure ℝ` and `α ∈ (0, 1)`, `valueAtRiskFunctional α`
is weakly continuous at `P₀` if and only if `(P₀ : Measure ℝ).quantile α =
(P₀ : Measure ℝ).upperQuantile α`. -/
theorem quantile_weakContinuousAt_iff (P₀ : ProbabilityMeasure ℝ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    ContinuousAt (valueAtRiskFunctional α) P₀ ↔
      (P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α := by
  have heq : valueAtRiskFunctional α = fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α :=
    funext (valueAtRiskFunctional_eq_quantile α)
  rw [heq]
  exact P₀.continuousAt_quantile_iff_eq_upperQuantile h0 h1

end ContinuityRemark

end Papers.arxiv_2203_08635

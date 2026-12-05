module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "A unified study
   for estimation of order restricted location/scale parameters under the generalized Pitman
   nearness criterion", arXiv:2209.10803, https://arxiv.org/abs/2209.10803. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2209_10803.Defs

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Probability.Density

/-!
# Location Parameter Model: Lemma 3.1, PNLEE Optimality, and Disintegration

Section 3 preliminaries and Section 3.1/3.2 disintegration from Garg and Misra (`arXiv:2209.10803`):
Lemma 3.1, unrestricted PNLEE optimality, the bivariate location density family, conditional laws
and medians given `D = X₂ - X₁`, and GPN integral formulas.

## Main declarations

* `locCondGPN`, `half_le_genPitmanNearness_location_const`,
  `half_lt_genPitmanNearness_location_const`, `pnlee_isGenPitmanNearest_const`,
  `pnlee_isGenPitmanNearest_map_add`.
* `IsBivariateDensity`, `bivariateLocationMeasure`, `locDiffPDF`, `locCondPDF1`, `locCondPDF2`,
  `locCondMeasure1`, `locCondMeasure2`, `locCondMedian1`, `locCondMedian2`.
* `integral_bivariateLocation_fst_diff`, `integral_bivariateLocation_snd_diff`,
  `genPitmanNearness_location_first_eq_integral`, `genPitmanNearness_location_second_eq_integral`.

## Source correspondence & errata

* `Paper4.tex` (`arXiv:2209.10803`, Section 3):
  Lemma 3.1 (L151–162), Unrestricted PNLEE (L164–165), Location model & disintegration
  (L131–146, L173–181, L534–544).
* Erratum (`README.md#formalization-notes`): strict `GPN > 1/2` at `c₂ = m_Y` in Lemma 3.1
  additionally requires `ContinuousAt W 0` and `HasStrictMedianNeighborhood`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2209_10803

section Lemma31AndPNLEE

/-- Conditional generalized Pitman nearness of `c₁` relative to `c₂` under `μ` and loss `W`. -/
def locCondGPN (μ : Measure ℝ) (W : ℝ → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  μ.real {s | W (s - c₁) < W (s - c₂)} + (1 / 2 : ℝ) * μ.real {s | W (s - c₁) = W (s - c₂)}

/-- Unfolding lemma for `locCondGPN`. -/
theorem locCondGPN_def (μ : Measure ℝ) (W : ℝ → ℝ) (c₁ c₂ : ℝ) :
    locCondGPN μ W c₁ c₂ = μ.real {s | W (s - c₁) < W (s - c₂)} +
      (1 / 2 : ℝ) * μ.real {s | W (s - c₁) = W (s - c₂)} := by rfl

/-- `locCondGPN` is nonnegative. -/
theorem locCondGPN_nonneg (μ : Measure ℝ) (W : ℝ → ℝ) (c₁ c₂ : ℝ) :
    0 ≤ locCondGPN μ W c₁ c₂ := by rw [locCondGPN_def]; positivity

/-- Comparing a threshold to itself gives conditional GPN `1 / 2` on a probability space. -/
@[simp] theorem locCondGPN_self (μ : Measure ℝ) [IsProbabilityMeasure μ] (W : ℝ → ℝ) (c : ℝ) :
    locCondGPN μ W c c = 1 / 2 := by simp [locCondGPN_def]

/-- Symmetry identity for `locCondGPN` on a probability space with measurable loss. -/
theorem locCondGPN_add_symm (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {W : ℝ → ℝ} (hW : Measurable W) (c₁ c₂ : ℝ) :
    locCondGPN μ W c₁ c₂ + locCondGPN μ W c₂ c₁ = 1 := by
  simpa [locCondGPN_def, genPitmanNearness_def] using
    genPitmanNearness_add_symm (fun _ : Unit ↦ μ) (fun _ ↦ W) (· - c₁) (· - c₂) ()
      (hW.comp (measurable_sub_const c₁)) (hW.comp (measurable_sub_const c₂))

/-- `locCondGPN` is at most `1` on a probability space with measurable loss. -/
theorem locCondGPN_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {W : ℝ → ℝ} (hW : Measurable W) (c₁ c₂ : ℝ) : locCondGPN μ W c₁ c₂ ≤ 1 := by
  linarith [locCondGPN_add_symm μ hW c₁ c₂, locCondGPN_nonneg μ W c₂ c₁]

private lemma exists_measurable_subset_lt_location (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁)) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ {y | W (y - c₂) < W (y - c₁)} ∧ (1 / 2 : ℝ) ≤ μ.real S := by
  set m := μ.quantile (1 / 2)
  have hcdf : cdf μ m = 1 / 2 := Measure.cdf_quantile_of_noAtoms μ (by norm_num) (by norm_num)
  rcases hc with ⟨hc12, hcm⟩ | ⟨hmc, hc21⟩
  · refine ⟨Ioi m, measurableSet_Ioi, fun y hy ↦ hW.strictMonoOn_Ici (a := y - c₂) (b := y - c₁)
      (show 0 ≤ _ by linarith [mem_Ioi.1 hy]) (show 0 ≤ _ by linarith [mem_Ioi.1 hy])
      (by linarith), ?_⟩
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]; norm_num
  · refine ⟨Iic m, measurableSet_Iic, fun y hy ↦ hW.strictAntiOn_Iic (a := y - c₁) (b := y - c₂)
      (show _ ≤ 0 by linarith [mem_Iic.1 hy]) (show _ ≤ 0 by linarith [mem_Iic.1 hy])
      (by linarith), ?_⟩
    rw [← cdf_eq_real, hcdf]

private lemma lt_W_sub_of_continuousAt {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
    (hW0 : ContinuousAt W 0) {d : ℝ} (hd : d ≠ 0) :
    ∃ δ > 0, δ ≤ |d| / 2 ∧ ∀ x, |x| < δ → W x < W (d / 2) := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.continuousAt_iff.1 hW0 (W (d / 2)) (hW.pos_of_ne_zero (div_ne_zero hd two_ne_zero))
  refine ⟨min δ (|d| / 2), lt_min hδ (half_pos (abs_pos.2 hd)), min_le_right _ _, fun x hx ↦ ?_⟩
  have hlt := h (by simpa [Real.dist_eq] using hx.trans_le (min_le_left _ _))
  rw [Real.dist_eq, hW.zero_eq, sub_zero] at hlt; exact (le_abs_self (W x)).trans_lt hlt

private lemma half_lt_real_union_of_pos {μ : Measure ℝ} [IsFiniteMeasure μ] {A B : Set ℝ}
    (hA : μ.real A = 1 / 2) (hBm : MeasurableSet B) (hdisj : Disjoint A B) (hB : 0 < μ B) :
    (1 / 2 : ℝ) < μ.real (A ∪ B) := by
  rw [measureReal_union hdisj hBm, hA]
  linarith [show 0 < μ.real B from ENNReal.toReal_pos hB.ne' (measure_ne_top μ B)]

private lemma exists_measurable_subset_lt_location_strict (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
    (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2))) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁))
    (hcont : ContinuousAt W 0 ∨ c₂ ≠ μ.quantile (1 / 2)) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ {y | W (y - c₂) < W (y - c₁)} ∧
      (1 / 2 : ℝ) < μ.real S := by
  set m := μ.quantile (1 / 2)
  have hcdf : cdf μ m = 1 / 2 := Measure.cdf_quantile_of_noAtoms μ (by norm_num) (by norm_num)
  have hmed' := hasStrictMedianNeighborhood_iff.1 hmed
  rcases hc with ⟨hc12, hcm⟩ | ⟨hmc, hc21⟩
  · have hsub : Ioi m ⊆ {y | W (y - c₂) < W (y - c₁)} := fun y hy ↦ hW.strictMonoOn_Ici
      (a := y - c₂) (b := y - c₁) (show 0 ≤ _ by linarith [mem_Ioi.1 hy])
      (show 0 ≤ _ by linarith [mem_Ioi.1 hy]) (by linarith)
    obtain ⟨δ, hδ, hIoo⟩ : ∃ δ > 0, Ioo (m - δ) m ⊆ {y | W (y - c₂) < W (y - c₁)} := by
      rcases lt_or_eq_of_le hcm with hlt | rfl
      · exact ⟨m - c₂, sub_pos.2 hlt, fun y hy ↦ hW.strictMonoOn_Ici (a := y - c₂) (b := y - c₁)
          (show 0 ≤ _ by linarith [hy.1]) (show 0 ≤ _ by linarith [hy.1]) (by linarith)⟩
      · obtain ⟨δ, hδ, hδle, hWlt⟩ := lt_W_sub_of_continuousAt hW
          (hcont.resolve_right (not_not.2 rfl)) (sub_pos.2 hc12).ne'
        rw [abs_of_pos (sub_pos.2 hc12)] at hδle
        refine ⟨δ, hδ, fun y hy ↦ (hWlt (y - m) ?_).trans (hW.strictMonoOn_Ici
          (a := (m - c₁) / 2) (b := y - c₁) (show 0 ≤ _ by linarith)
          (show 0 ≤ _ by linarith [hy.1]) (by linarith [hy.1, hδle]))⟩
        rw [abs_of_neg (sub_neg.2 hy.2)]; linarith [hy.1]
    exact ⟨Ioi m ∪ Ioo (m - δ) m, measurableSet_Ioi.union measurableSet_Ioo,
      Set.union_subset hsub hIoo, half_lt_real_union_of_pos
        (by rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]; norm_num) measurableSet_Ioo
        (Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h2.2.le h1) (hmed' δ hδ).1⟩
  · have hsub : Iic m ⊆ {y | W (y - c₂) < W (y - c₁)} := fun y hy ↦ hW.strictAntiOn_Iic
      (a := y - c₁) (b := y - c₂) (show _ ≤ 0 by linarith [mem_Iic.1 hy])
      (show _ ≤ 0 by linarith [mem_Iic.1 hy]) (by linarith)
    obtain ⟨δ, hδ, hIoo⟩ : ∃ δ > 0, Ioo m (m + δ) ⊆ {y | W (y - c₂) < W (y - c₁)} := by
      rcases lt_or_eq_of_le hmc with hlt | rfl
      · exact ⟨c₂ - m, sub_pos.2 hlt, fun y hy ↦ hW.strictAntiOn_Iic (a := y - c₁) (b := y - c₂)
          (show _ ≤ 0 by linarith [hy.2]) (show _ ≤ 0 by linarith [hy.2]) (by linarith)⟩
      · obtain ⟨δ, hδ, hδle, hWlt⟩ := lt_W_sub_of_continuousAt hW
          (hcont.resolve_right (not_not.2 rfl)) (sub_neg.2 hc21).ne
        rw [abs_of_neg (sub_neg.2 hc21), neg_sub] at hδle
        refine ⟨δ, hδ, fun y hy ↦ (hWlt (y - m) ?_).trans (hW.strictAntiOn_Iic
          (a := y - c₁) (b := (m - c₁) / 2) (show _ ≤ 0 by linarith [hy.2])
          (show _ ≤ 0 by linarith) (by linarith [hy.2, hδle]))⟩
        rw [abs_of_pos (sub_pos.2 hy.1)]; linarith [hy.2]
    exact ⟨Iic m ∪ Ioo m (m + δ), measurableSet_Iic.union measurableSet_Ioo,
      Set.union_subset hsub hIoo, half_lt_real_union_of_pos (by rw [← cdf_eq_real, hcdf])
        measurableSet_Ioo (Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge (mem_Iic.1 h1) h2.1)
        (hmed' δ hδ).2⟩

private lemma half_gpn_of_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ : Measure ℝ} (hY : HasLaw Y μ P)
    {W : ℝ → ℝ} {c₁ c₂ : ℝ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hsub : S ⊆ {y | W (y - c₂) < W (y - c₁)}) :
    μ.real S ≤ P.real {ω | W (Y ω - c₂) < W (Y ω - c₁)} +
      (1 / 2 : ℝ) * P.real {ω | W (Y ω - c₂) = W (Y ω - c₁)} := by
  have hpull : μ.real S = P.real (Y ⁻¹' S) := by
    rw [← hY.map_eq, map_measureReal_apply_of_aemeasurable hY.aemeasurable hSm]
  exact le_add_of_le_of_nonneg (hpull.le.trans (measureReal_mono fun _ hω ↦ hsub hω))
    (mul_nonneg (by norm_num) measureReal_nonneg)

/-- Random-variable (`HasLaw`) counterpart of the non-strict bound in Lemma 3.1. -/
theorem half_le_genPitmanNearness_location_const_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hY : HasLaw Y μ P)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁)) :
    (1 / 2 : ℝ) ≤ P.real {ω | W (Y ω - c₂) < W (Y ω - c₁)} +
      (1 / 2 : ℝ) * P.real {ω | W (Y ω - c₂) = W (Y ω - c₁)} := by
  obtain ⟨_, hSm, hsub, hle⟩ := exists_measurable_subset_lt_location μ hW hc
  exact hle.trans (half_gpn_of_subset hY hSm hsub)

/-- **Lemma 3.1 (non-strict bound)**: for atomless `μ` with median `m = μ.quantile (1 / 2)` and
general location loss `W`, `c₁ < c₂ ≤ m` or `m ≤ c₂ < c₁` implies `GPN ≥ 1 / 2`. -/
theorem half_le_genPitmanNearness_location_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁)) :
    (1 / 2 : ℝ) ≤ μ.real {y | W (y - c₂) < W (y - c₁)} +
      (1 / 2 : ℝ) * μ.real {y | W (y - c₂) = W (y - c₁)} :=
  half_le_genPitmanNearness_location_const_rv ⟨aemeasurable_id, Measure.map_id⟩ hW hc

/-- Random-variable (`HasLaw`) counterpart of the strict bound in Lemma 3.1. -/
theorem half_lt_genPitmanNearness_location_const_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hY : HasLaw Y μ P)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
    (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2))) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁))
    (hcont : ContinuousAt W 0 ∨ c₂ ≠ μ.quantile (1 / 2)) :
    (1 / 2 : ℝ) < P.real {ω | W (Y ω - c₂) < W (Y ω - c₁)} +
      (1 / 2 : ℝ) * P.real {ω | W (Y ω - c₂) = W (Y ω - c₁)} := by
  obtain ⟨_, hSm, hsub, hlt⟩ := exists_measurable_subset_lt_location_strict μ hW hmed hc hcont
  exact hlt.trans_le (half_gpn_of_subset hY hSm hsub)

/-- **Lemma 3.1 (sharp strict bound)**: under `HasStrictMedianNeighborhood μ (μ.quantile (1 / 2))`,
strict inequality `1 / 2 < GPN` holds whenever `c₂ ≠ μ.quantile (1 / 2)` or `ContinuousAt W 0`. -/
theorem half_lt_genPitmanNearness_location_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
    (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2))) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁))
    (hcont : ContinuousAt W 0 ∨ c₂ ≠ μ.quantile (1 / 2)) :
    (1 / 2 : ℝ) < μ.real {y | W (y - c₂) < W (y - c₁)} +
      (1 / 2 : ℝ) * μ.real {y | W (y - c₂) = W (y - c₁)} :=
  half_lt_genPitmanNearness_location_const_rv ⟨aemeasurable_id, Measure.map_id⟩ hW hmed hc hcont

/-- Lemma 3.1 (non-strict bound) phrased in terms of `locCondGPN`. -/
theorem half_le_locCondGPN (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁)) :
    (1 / 2 : ℝ) ≤ locCondGPN μ W c₂ c₁ :=
  (locCondGPN_def μ W c₂ c₁).symm ▸ half_le_genPitmanNearness_location_const μ hW hc

/-- Lemma 3.1 (strict bound) phrased in terms of `locCondGPN`. -/
theorem half_lt_locCondGPN (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
    (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2))) {c₁ c₂ : ℝ}
    (hc : (c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁))
    (hcont : ContinuousAt W 0 ∨ c₂ ≠ μ.quantile (1 / 2)) :
    (1 / 2 : ℝ) < locCondGPN μ W c₂ c₁ :=
  (locCondGPN_def μ W c₂ c₁).symm ▸ half_lt_genPitmanNearness_location_const μ hW hmed hc hcont

/-- **Unrestricted PNLEE optimality**: if `X - τ θ` has fixed atomless law `μ` under `P θ` with
`HasStrictMedianNeighborhood μ (μ.quantile (1 / 2))` and general location loss `W` continuous at
`0`, then `X - μ.quantile (1 / 2)` is generalized Pitman nearest in `{ω ↦ X ω - c | c : ℝ}`. -/
theorem pnlee_isGenPitmanNearest_const {Ω Θ : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {τ : Θ → ℝ} {X : Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hZ : ∀ θ, HasLaw (fun ω ↦ X ω - τ θ) μ (P θ))
    (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2)))
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hW_cont : ContinuousAt W 0) (S : Set Θ) :
    IsGenPitmanNearest P (fun θ a ↦ W (a - τ θ)) S {fun ω ↦ X ω - c | c : ℝ}
      (fun ω ↦ X ω - μ.quantile (1 / 2)) := by
  set m := μ.quantile (1 / 2)
  rw [isGenPitmanNearest_iff]; refine ⟨⟨m, rfl⟩, ?_⟩; rintro _ ⟨c, rfl⟩
  rcases eq_or_ne c m with rfl | hcm
  · exact ⟨fun _ _ ↦ (genPitmanNearness_self _ _ _ _).ge, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  · have hgt : ∀ θ, (1 / 2 : ℝ) < genPitmanNearness P (fun θ a ↦ W (a - τ θ))
        (fun ω ↦ X ω - m) (fun ω ↦ X ω - c) θ := fun θ ↦ by
      rw [genPitmanNearness_def]; simpa only [sub_right_comm] using
        half_lt_genPitmanNearness_location_const_rv (hZ θ) hW hmed
          ((lt_or_gt_of_ne hcm).imp (fun h ↦ ⟨h, le_rfl⟩) (fun h ↦ ⟨le_rfl, h⟩))
          (Or.inl hW_cont)
    exact ⟨fun θ _ ↦ (hgt θ).le, fun ⟨θ, hθ, _⟩ ↦ ⟨θ, hθ, hgt θ⟩⟩

/-- **Unrestricted PNLEE optimality (1D shift family)**: for atomless `μ` on `ℝ` with
`HasStrictMedianNeighborhood μ (μ.quantile (1 / 2))` and `W` continuous at `0`, `y ↦ y -`
`μ.quantile (1 / 2)` is Pitman nearest in `{y ↦ y - c | c : ℝ}` for `θ ↦ μ.map (· + θ)`. -/
theorem pnlee_isGenPitmanNearest_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2)))
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hW_cont : ContinuousAt W 0) :
    IsGenPitmanNearest (fun θ : ℝ ↦ μ.map (· + θ)) (fun θ a ↦ W (a - θ)) Set.univ
      {fun y : ℝ ↦ y - c | c : ℝ} (fun y : ℝ ↦ y - μ.quantile (1 / 2)) := by
  have : ∀ θ : ℝ, IsProbabilityMeasure (μ.map (· + θ)) := fun θ ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_id.add_const θ).aemeasurable).2 inferInstance
  refine pnlee_isGenPitmanNearest_const (P := fun θ : ℝ ↦ μ.map (· + θ)) (τ := id) (X := id)
    (fun θ ↦ ⟨(measurable_id.sub_const θ).aemeasurable, ?_⟩) hmed hW hW_cont Set.univ
  simp only [id_eq]
  rw [Measure.map_map (measurable_sub_const θ) (measurable_add_const θ),
    show (fun x : ℝ ↦ x - θ) ∘ (· + θ) = id by ext x; simp, Measure.map_id]

end Lemma31AndPNLEE

section BivariateLocationMeasure

/-- A bivariate Lebesgue probability density on `ℝ × ℝ`: nonnegative, measurable, integral `1`. -/
def IsBivariateDensity (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, 0 ≤ f p) ∧ Measurable f ∧ ∫ p : ℝ × ℝ, f p = 1

/-- Characterization of `IsBivariateDensity`. -/
@[simp] theorem isBivariateDensity_iff {f : ℝ × ℝ → ℝ} :
    IsBivariateDensity f ↔ (∀ p, 0 ≤ f p) ∧ Measurable f ∧ ∫ p : ℝ × ℝ, f p = 1 := Iff.rfl

/-- A bivariate density is everywhere nonnegative. -/
theorem IsBivariateDensity.nonneg {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (p : ℝ × ℝ) :
    0 ≤ f p := hf.1 p

/-- A bivariate density is measurable. -/
theorem IsBivariateDensity.measurable {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) : Measurable f :=
  hf.2.1

/-- A bivariate density integrates to `1`. -/
theorem IsBivariateDensity.integral_eq_one {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) :
    ∫ p : ℝ × ℝ, f p = 1 := hf.2.2

/-- A bivariate density is integrable with respect to Lebesgue measure on `ℝ × ℝ`. -/
theorem IsBivariateDensity.integrable {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) :
    Integrable f (volume : Measure (ℝ × ℝ)) := by
  by_contra hnot; linarith [integral_undef hnot, hf.integral_eq_one]

/-- Bivariate location measure with baseline density `f` and location `θ = (θ₁, θ₂)`. -/
def bivariateLocationMeasure (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (f (p.1 - θ.1, p.2 - θ.2))

/-- Unfolding lemma for `bivariateLocationMeasure`. -/
theorem bivariateLocationMeasure_def (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    bivariateLocationMeasure f θ = (volume : Measure (ℝ × ℝ)).withDensity
      fun p ↦ ENNReal.ofReal (f (p.1 - θ.1, p.2 - θ.2)) := by rfl

private def shiftMeasEquiv (θ : ℝ × ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 + θ.1, p.2 + θ.2)
  invFun p := (p.1 - θ.1, p.2 - θ.2)
  left_inv _ := by simp
  right_inv _ := by simp
  measurable_toFun := (measurable_fst.add_const θ.1).prodMk (measurable_snd.add_const θ.2)
  measurable_invFun := (measurable_fst.sub_const θ.1).prodMk (measurable_snd.sub_const θ.2)

private lemma measurePreserving_shift (θ : ℝ × ℝ) :
    MeasurePreserving (shiftMeasEquiv θ) (volume : Measure (ℝ × ℝ))
      (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume θ.1).prod (measurePreserving_add_right volume θ.2)

/-- The shifted density `(x₁, x₂) ↦ f (x₁ - θ₁, x₂ - θ₂)` is integrable on `ℝ × ℝ`. -/
theorem integrable_bivariateLocation_shift {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 - θ.1, p.2 - θ.2)) (volume : Measure (ℝ × ℝ)) := by
  have hmp := (measurePreserving_shift θ).symm (shiftMeasEquiv θ)
  exact (hmp.integrable_comp_emb (shiftMeasEquiv θ).symm.measurableEmbedding).2 hf.integrable

/-- `bivariateLocationMeasure f θ` is a probability measure whenever `f` is a bivariate density. -/
theorem isProbabilityMeasure_bivariateLocationMeasure {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) : IsProbabilityMeasure (bivariateLocationMeasure f θ) := by
  refine ⟨?_⟩
  have heq : ∫ p : ℝ × ℝ, f (p.1 - θ.1, p.2 - θ.2) = ∫ p : ℝ × ℝ, f p :=
    ((measurePreserving_shift θ).symm (shiftMeasEquiv θ)).integral_comp' f
  rw [bivariateLocationMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_bivariateLocation_shift hf θ)
      (ae_of_all _ fun p ↦ hf.nonneg _), heq, hf.integral_eq_one, ENNReal.ofReal_one]

/-- Integration against `bivariateLocationMeasure f θ` weights Lebesgue measure by `f(p - θ)`. -/
theorem integral_bivariateLocation_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ p, g p ∂(bivariateLocationMeasure f θ) = ∫ p : ℝ × ℝ, g p * f (p.1 - θ.1, p.2 - θ.2) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ f (p.1 - θ.1, p.2 - θ.2)) :=
    hf.measurable.comp ((measurable_fst.sub_const θ.1).prodMk (measurable_snd.sub_const θ.2))
  rw [bivariateLocationMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    hm.aemeasurable (ae_of_all _ fun p ↦ hf.nonneg _)]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Real probability of a measurable set under `bivariateLocationMeasure f θ`. -/
theorem bivariateLocationMeasure_real_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (bivariateLocationMeasure f θ).real s = ∫ p in s, f (p.1 - θ.1, p.2 - θ.2) := by
  rw [bivariateLocationMeasure_def]
  exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ fun p ↦ hf.nonneg _)
    hs (integrable_bivariateLocation_shift hf θ).integrableOn.aestronglyMeasurable.aemeasurable

/-- Marginal Lebesgue p.d.f. `f_D(t | λ) = ∫ y, f (y, y + t - λ)` of `D = X₂ - X₁`. -/
def locDiffPDF (f : ℝ × ℝ → ℝ) (lam t : ℝ) : ℝ := ∫ y : ℝ, f (y, y + t - lam)

/-- Unfolding lemma for `locDiffPDF`. -/
theorem locDiffPDF_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    locDiffPDF f lam t = ∫ y : ℝ, f (y, y + t - lam) := by rfl

/-- Alternative expression for `locDiffPDF` via the substitution `y = s - t + λ`. -/
theorem locDiffPDF_eq_integral_sub (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    locDiffPDF f lam t = ∫ s : ℝ, f (s - t + lam, s) := by
  rw [locDiffPDF_def, ← integral_sub_right_eq_self (fun y ↦ f (y, y + t - lam)) (t - lam)]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by ring_nf)

/-- `locDiffPDF` is everywhere nonnegative for a bivariate density. -/
theorem locDiffPDF_nonneg {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam t : ℝ) :
    0 ≤ locDiffPDF f lam t := integral_nonneg fun y ↦ hf.nonneg (y, y + t - lam)

private def locEquiv1 (θ : ℝ × ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 + θ.1, p.1 + p.2 + θ.1)
  invFun p := (p.1 - θ.1, p.2 - p.1)
  left_inv _ := by ext <;> ring
  right_inv _ := by ext <;> ring
  measurable_toFun :=
    (measurable_fst.add_const θ.1).prodMk ((measurable_fst.add measurable_snd).add_const θ.1)
  measurable_invFun := (measurable_fst.sub_const θ.1).prodMk (measurable_snd.sub measurable_fst)

private def locEquiv2 (θ : ℝ × ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2 + θ.2, p.1 + θ.2)
  invFun p := (p.2 - θ.2, p.2 - p.1)
  left_inv _ := by ext <;> ring
  right_inv _ := by ext <;> ring
  measurable_toFun :=
    ((measurable_fst.sub measurable_snd).add_const θ.2).prodMk (measurable_fst.add_const θ.2)
  measurable_invFun := (measurable_snd.sub_const θ.2).prodMk (measurable_snd.sub measurable_fst)

private lemma measurePreserving_prod_fiber {g : ℝ × ℝ → ℝ × ℝ} (hg : Measurable g)
    (hfst : ∀ p, (g p).1 = p.1)
    (hmp : ∀ x, MeasurePreserving (fun y ↦ (g (x, y)).2) volume volume) :
    MeasurePreserving g ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  refine ⟨hg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  rw [show Prod.mk x ⁻¹' (g ⁻¹' s) = (fun y ↦ (g (x, y)).2) ⁻¹' (Prod.mk x ⁻¹' s) by
    ext y; simp only [Set.mem_preimage]
    rw [show g (x, y) = (x, (g (x, y)).2) from Prod.ext (hfst (x, y)) rfl]]
  exact (hmp x).measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet

private lemma measurePreserving_locEquiv1 (θ : ℝ × ℝ) :
    MeasurePreserving (locEquiv1 θ) (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  have h1 := measurePreserving_prod_fiber
    (measurable_fst.prodMk (measurable_fst.add measurable_snd)) (fun _ ↦ rfl)
    (fun x ↦ measurePreserving_add_left volume x)
  have hsh := measurePreserving_shift (θ.1, θ.1)
  rw [Measure.volume_eq_prod] at hsh ⊢; exact hsh.comp h1

private lemma measurePreserving_locEquiv2 (θ : ℝ × ℝ) :
    MeasurePreserving (locEquiv2 θ) (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  have h1 := measurePreserving_prod_fiber
    (measurable_fst.prodMk (measurable_fst.sub measurable_snd)) (fun _ ↦ rfl)
    (fun x ↦ Measure.measurePreserving_sub_left volume x)
  have hsh := measurePreserving_shift (θ.2, θ.2)
  rw [Measure.volume_eq_prod] at hsh ⊢
  exact hsh.comp ((⟨measurable_swap, Measure.prod_swap⟩ :
    MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) _ _).comp h1)

/-- `locDiffPDF f lam` is measurable. -/
theorem measurable_locDiffPDF {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam : ℝ) :
    Measurable (locDiffPDF f lam) := by
  have hm : StronglyMeasurable (Function.uncurry fun t y : ℝ ↦ f (y, y + t - lam)) :=
    (hf.measurable.comp (measurable_snd.prodMk
      ((measurable_snd.add measurable_fst).sub_const lam))).stronglyMeasurable
  exact hm.integral_prod_right.measurable

private lemma integral_bivariate_shear_aux {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) {e : ℝ × ℝ ≃ᵐ ℝ × ℝ} (hmp : MeasurePreserving e volume volume)
    {coord : ℝ × ℝ → ℝ} (hcoord : Measurable coord) {fshear : ℝ × ℝ → ℝ}
    (hfs : ∀ p, f ((e p).1 - θ.1, (e p).2 - θ.2) = fshear p)
    (hce : ∀ p, coord (e p) = p.1) (hde : ∀ p, (e p).2 - (e p).1 = p.2)
    {k : ℝ → ℝ → ℝ} (hk_meas : Measurable (Function.uncurry k)) {M : ℝ}
    (hk_nn : ∀ s t, 0 ≤ k s t) (hk_le : ∀ s t, k s t ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦ k p.1 p.2 * fshear p) ((volume : Measure ℝ).prod volume) ∧
      ∫ p, k (coord p) (p.2 - p.1) ∂(bivariateLocationMeasure f θ) =
        ∫ t, ∫ s, k s t * fshear (s, t) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ k (coord p) (p.2 - p.1)) :=
    hk_meas.comp (hcoord.prodMk (measurable_snd.sub measurable_fst))
  have hint_p := (integrable_bivariateLocation_shift hf θ).bdd_mul (c := M) hm.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg (hk_nn _ _)]; exact hk_le _ _)
  have hint_shear : Integrable (fun p : ℝ × ℝ ↦ k p.1 p.2 * fshear p)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).2 hint_p).congr
      (ae_of_all _ fun p ↦ by simp only [Function.comp_apply, hce p, hde p, hfs p])
  refine ⟨hint_shear, ?_⟩
  rw [integral_bivariateLocation_eq hf θ, ← hmp.integral_comp'
    (fun p : ℝ × ℝ ↦ k (coord p) (p.2 - p.1) * f (p.1 - θ.1, p.2 - θ.2)),
    show (fun p : ℝ × ℝ ↦ k (coord (e p)) ((e p).2 - (e p).1) *
      f ((e p).1 - θ.1, (e p).2 - θ.2)) = fun p ↦ k p.1 p.2 * fshear p by
        ext p; rw [hce p, hde p, hfs p],
    Measure.volume_eq_prod, integral_prod_symm _ hint_shear]

private lemma integral_bivariate_shear1_aux {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) {k : ℝ → ℝ → ℝ} (hk_meas : Measurable (Function.uncurry k)) {M : ℝ}
    (hk_nn : ∀ s t, 0 ≤ k s t) (hk_le : ∀ s t, k s t ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦ k p.1 p.2 * f (p.1, p.1 + p.2 - (θ.2 - θ.1)))
        ((volume : Measure ℝ).prod volume) ∧
      ∫ p, k (p.1 - θ.1) (p.2 - p.1) ∂(bivariateLocationMeasure f θ) =
        ∫ t, ∫ s, k s t * f (s, s + t - (θ.2 - θ.1)) :=
  integral_bivariate_shear_aux hf θ (measurePreserving_locEquiv1 θ) (measurable_fst.sub_const θ.1)
    (fun p ↦ by dsimp [locEquiv1]; ring_nf) (fun p ↦ by dsimp [locEquiv1]; ring)
    (fun p ↦ by dsimp [locEquiv1]; ring) hk_meas hk_nn hk_le

private lemma integral_bivariate_shear2_aux {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) {k : ℝ → ℝ → ℝ} (hk_meas : Measurable (Function.uncurry k)) {M : ℝ}
    (hk_nn : ∀ s t, 0 ≤ k s t) (hk_le : ∀ s t, k s t ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦ k p.1 p.2 * f (p.1 - p.2 + (θ.2 - θ.1), p.1))
        ((volume : Measure ℝ).prod volume) ∧
      ∫ p, k (p.2 - θ.2) (p.2 - p.1) ∂(bivariateLocationMeasure f θ) =
        ∫ t, ∫ s, k s t * f (s - t + (θ.2 - θ.1), s) :=
  integral_bivariate_shear_aux hf θ (measurePreserving_locEquiv2 θ) (measurable_snd.sub_const θ.2)
    (fun p ↦ by dsimp [locEquiv2]; ring_nf) (fun p ↦ by dsimp [locEquiv2]; ring)
    (fun p ↦ by dsimp [locEquiv2]; ring) hk_meas hk_nn hk_le

private lemma integrable_f_shear1 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1, p.1 + p.2 - lam)) ((volume : Measure ℝ).prod volume) := by
  simpa only [one_mul, sub_zero] using (integral_bivariate_shear1_aux hf (0, lam)
    (k := fun _ _ ↦ (1 : ℝ)) measurable_const (M := 1) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ le_rfl)).1

private lemma integrable_f_shear2 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 - p.2 + lam, p.1)) ((volume : Measure ℝ).prod volume) := by
  simpa only [one_mul, sub_zero] using (integral_bivariate_shear2_aux hf (0, lam)
    (k := fun _ _ ↦ (1 : ℝ)) measurable_const (M := 1) (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ le_rfl)).1

/-- `locDiffPDF f lam` is integrable on `ℝ`. -/
theorem integrable_locDiffPDF {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam : ℝ) :
    Integrable (locDiffPDF f lam) volume := (integrable_f_shear1 hf lam).integral_prod_right

/-- `locDiffPDF f lam` integrates to `1` over `ℝ`. -/
theorem integral_locDiffPDF_eq_one {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam : ℝ) :
    ∫ t : ℝ, locDiffPDF f lam t = 1 := by
  have := isProbabilityMeasure_bivariateLocationMeasure hf (0, lam)
  have h := (integral_bivariate_shear1_aux hf (0, lam) (k := fun _ _ ↦ (1 : ℝ)) measurable_const
    (M := 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)).2
  simpa [locDiffPDF_def] using h.symm

/-- Marginal probability of `D = X₂ - X₁ ∈ A` under `bivariateLocationMeasure f θ`. -/
theorem bivariateLocation_diff_measureReal_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (bivariateLocationMeasure f θ).real {p | p.2 - p.1 ∈ A} =
      ∫ t in A, locDiffPDF f (θ.2 - θ.1) t := by
  have h := (integral_bivariate_shear1_aux hf θ (k := fun _ t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t)
    ((measurable_const.indicator hA).comp measurable_snd) (M := 1)
    (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun _ _ ↦ indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)).2
  rw [← integral_indicator_one (show MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∈ A} from
        hA.preimage (measurable_snd.sub measurable_fst)),
    show (1 : ℝ × ℝ → ℝ) = fun _ ↦ 1 from rfl,
    show {p : ℝ × ℝ | p.2 - p.1 ∈ A}.indicator (fun _ ↦ (1 : ℝ)) =
      fun p ↦ A.indicator (fun _ ↦ 1) (p.2 - p.1) from rfl, h, ← integral_indicator hA]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp; rw [integral_const_mul, ← locDiffPDF_def]; by_cases ht : t ∈ A <;> simp [ht])

/-- Conditional p.d.f. of `Z₁ = X₁ - θ₁` given `D = t`: `f(s, s + t - λ) / f_D(t | λ)`. -/
def locCondPDF1 (f : ℝ × ℝ → ℝ) (lam t s : ℝ) : ℝ := f (s, s + t - lam) / locDiffPDF f lam t

/-- Unfolding lemma for `locCondPDF1`. -/
theorem locCondPDF1_def (f : ℝ × ℝ → ℝ) (lam t s : ℝ) :
    locCondPDF1 f lam t s = f (s, s + t - lam) / locDiffPDF f lam t := by rfl

/-- Conditional p.d.f. of `Z₂ = X₂ - θ₂` given `D = t`: `f(s - t + λ, s) / f_D(t | λ)`. -/
def locCondPDF2 (f : ℝ × ℝ → ℝ) (lam t s : ℝ) : ℝ := f (s - t + lam, s) / locDiffPDF f lam t

/-- Unfolding lemma for `locCondPDF2`. -/
theorem locCondPDF2_def (f : ℝ × ℝ → ℝ) (lam t s : ℝ) :
    locCondPDF2 f lam t s = f (s - t + lam, s) / locDiffPDF f lam t := by rfl

/-- `locCondPDF1` is nonnegative for a bivariate density. -/
theorem locCondPDF1_nonneg {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam t s : ℝ) :
    0 ≤ locCondPDF1 f lam t s := div_nonneg (hf.nonneg _) (locDiffPDF_nonneg hf lam t)

/-- `locCondPDF2` is nonnegative for a bivariate density. -/
theorem locCondPDF2_nonneg {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam t s : ℝ) :
    0 ≤ locCondPDF2 f lam t s := div_nonneg (hf.nonneg _) (locDiffPDF_nonneg hf lam t)

/-- `locCondPDF1 f lam t` is measurable in `s`. -/
theorem measurable_locCondPDF1 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam t : ℝ) :
    Measurable (locCondPDF1 f lam t) :=
  Measurable.div_const
    (hf.measurable.comp (measurable_id.prodMk ((measurable_id.add_const t).sub_const lam))) _

/-- `locCondPDF2 f lam t` is measurable in `s`. -/
theorem measurable_locCondPDF2 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (lam t : ℝ) :
    Measurable (locCondPDF2 f lam t) :=
  Measurable.div_const
    (hf.measurable.comp (((measurable_id.sub_const t).add_const lam).prodMk measurable_id)) _

/-- Conditional law of `Z₁ = X₁ - θ₁` given `D = t` under `λ = θ₂ - θ₁`. -/
def locCondMeasure1 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : Measure ℝ :=
  volume.withDensity fun s ↦ ENNReal.ofReal (locCondPDF1 f lam t s)

/-- Unfolding lemma for `locCondMeasure1`. -/
theorem locCondMeasure1_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    locCondMeasure1 f lam t =
      volume.withDensity fun s ↦ ENNReal.ofReal (locCondPDF1 f lam t s) := by rfl

/-- Conditional law of `Z₂ = X₂ - θ₂` given `D = t` under `λ = θ₂ - θ₁`. -/
def locCondMeasure2 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : Measure ℝ :=
  volume.withDensity fun s ↦ ENNReal.ofReal (locCondPDF2 f lam t s)

/-- Unfolding lemma for `locCondMeasure2`. -/
theorem locCondMeasure2_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    locCondMeasure2 f lam t =
      volume.withDensity fun s ↦ ENNReal.ofReal (locCondPDF2 f lam t s) := by rfl

/-- `locCondMeasure1` has no atoms (singletons have measure zero). -/
instance instNullSingletonClassLocCondMeasure1 (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    NullSingletonClass (locCondMeasure1 f lam t) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- `locCondMeasure2` has no atoms (singletons have measure zero). -/
instance instNullSingletonClassLocCondMeasure2 (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    NullSingletonClass (locCondMeasure2 f lam t) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- Positivity of `locDiffPDF f lam t` implies integrability of the `Z₁`-slice density. -/
theorem integrable_locCond1_of_locDiffPDF_pos {f : ℝ × ℝ → ℝ} {lam t : ℝ}
    (hpos : 0 < locDiffPDF f lam t) : Integrable (fun s : ℝ ↦ f (s, s + t - lam)) volume := by
  by_contra hnot; have h0 : locDiffPDF f lam t = 0 := integral_undef hnot; linarith

/-- Positivity of `locDiffPDF f lam t` implies integrability of the `Z₂`-slice density. -/
theorem integrable_locCond2_of_locDiffPDF_pos {f : ℝ × ℝ → ℝ} {lam t : ℝ}
    (hpos : 0 < locDiffPDF f lam t) : Integrable (fun s : ℝ ↦ f (s - t + lam, s)) volume := by
  by_contra hnot; rw [locDiffPDF_eq_integral_sub] at hpos; linarith [integral_undef hnot]

private lemma isProbabilityMeasure_withDensity_div {num : ℝ → ℝ} {den : ℝ}
    (hnn : ∀ s, 0 ≤ num s) (hint : Integrable num volume) (hden : ∫ s, num s = den)
    (hpos : 0 < den) :
    IsProbabilityMeasure (volume.withDensity fun s ↦ ENNReal.ofReal (num s / den)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const den)
      (ae_of_all _ fun s ↦ div_nonneg (hnn s) hpos.le),
    integral_div, hden, div_self hpos.ne', ENNReal.ofReal_one]⟩

private def CondMedianProps (μ : Measure ℝ) (num : ℝ → ℝ) (den : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ cdf μ (μ.quantile (1 / 2)) = 1 / 2 ∧
    (∫ s in Iic (μ.quantile (1 / 2)), num s / den = 1 / 2) ∧
    (∫ s in Iic (μ.quantile (1 / 2)), num s = (1 / 2 : ℝ) * den)

private lemma withDensity_div_median_props {μ : Measure ℝ} {num : ℝ → ℝ} {den : ℝ}
    (hμ : μ = volume.withDensity fun s ↦ ENNReal.ofReal (num s / den))
    (hnn : ∀ s, 0 ≤ num s) (hint : Integrable num volume) (hden : ∫ s, num s = den)
    (hpos : 0 < den) : CondMedianProps μ num den := by
  subst hμ; set ν := volume.withDensity fun s ↦ ENNReal.ofReal (num s / den)
  have hprob := isProbabilityMeasure_withDensity_div hnn hint hden hpos
  have : NullSingletonClass ν :=
    ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  have hcdf : cdf ν (ν.quantile (1 / 2)) = 1 / 2 :=
    Measure.cdf_quantile_of_noAtoms ν (by norm_num) (by norm_num)
  have hint1 : ∫ s in Iic (ν.quantile (1 / 2)), num s / den = 1 / 2 := by
    have hm := TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun s ↦ div_nonneg (hnn s) hpos.le) measurableSet_Iic
      (hint.div_const den).integrableOn.aestronglyMeasurable.aemeasurable
      (s := Iic (ν.quantile (1 / 2)))
    rwa [← cdf_eq_real, hcdf, eq_comm] at hm
  refine ⟨hprob, hcdf, hint1, ?_⟩
  have h := congrArg (· * den) hint1
  rw [← integral_mul_const] at h; simpa only [div_mul_cancel₀ _ hpos.ne'] using h

private lemma locCond1_props {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) {lam t : ℝ}
    (hpos : 0 < locDiffPDF f lam t) :
    CondMedianProps (locCondMeasure1 f lam t) (fun s ↦ f (s, s + t - lam))
      (locDiffPDF f lam t) :=
  withDensity_div_median_props (locCondMeasure1_def f lam t) (fun _ ↦ hf.nonneg _)
    (integrable_locCond1_of_locDiffPDF_pos hpos) (locDiffPDF_def f lam t).symm hpos

private lemma locCond2_props {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) {lam t : ℝ}
    (hpos : 0 < locDiffPDF f lam t) :
    CondMedianProps (locCondMeasure2 f lam t) (fun s ↦ f (s - t + lam, s))
      (locDiffPDF f lam t) :=
  withDensity_div_median_props (locCondMeasure2_def f lam t) (fun _ ↦ hf.nonneg _)
    (integrable_locCond2_of_locDiffPDF_pos hpos) (locDiffPDF_eq_integral_sub f lam t).symm hpos

/-- `locCondMeasure1 f lam t` is a probability measure wherever `0 < locDiffPDF f lam t`. -/
theorem isProbabilityMeasure_locCondMeasure1 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    IsProbabilityMeasure (locCondMeasure1 f lam t) := (locCond1_props hf hpos).1

/-- `locCondMeasure2 f lam t` is a probability measure wherever `0 < locDiffPDF f lam t`. -/
theorem isProbabilityMeasure_locCondMeasure2 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    IsProbabilityMeasure (locCondMeasure2 f lam t) := (locCond2_props hf hpos).1

/-- Conditional median `m_λ^{(1)}(t)` of `Z₁ = X₁ - θ₁` given `D = t`. -/
def locCondMedian1 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : ℝ := (locCondMeasure1 f lam t).quantile (1 / 2)

/-- Unfolding lemma for `locCondMedian1`. -/
theorem locCondMedian1_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    locCondMedian1 f lam t = (locCondMeasure1 f lam t).quantile (1 / 2) := by rfl

/-- Conditional median `m_λ^{(2)}(t)` of `Z₂ = X₂ - θ₂` given `D = t`. -/
def locCondMedian2 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : ℝ := (locCondMeasure2 f lam t).quantile (1 / 2)

/-- Unfolding lemma for `locCondMedian2`. -/
theorem locCondMedian2_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    locCondMedian2 f lam t = (locCondMeasure2 f lam t).quantile (1 / 2) := by rfl

/-- The conditional CDF of `Z₁` given `D = t` equals `1 / 2` at `locCondMedian1 f lam t`. -/
theorem cdf_locCondMedian1_eq_half {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    cdf (locCondMeasure1 f lam t) (locCondMedian1 f lam t) = 1 / 2 := (locCond1_props hf hpos).2.1

/-- The conditional CDF of `Z₂` given `D = t` equals `1 / 2` at `locCondMedian2 f lam t`. -/
theorem cdf_locCondMedian2_eq_half {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    cdf (locCondMeasure2 f lam t) (locCondMedian2 f lam t) = 1 / 2 := (locCond2_props hf hpos).2.1

/-- Integral of `locCondPDF1 f lam t` up to `locCondMedian1 f lam t` is `1 / 2`. -/
theorem integral_Iic_locCondPDF1_median {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    ∫ s in Iic (locCondMedian1 f lam t), locCondPDF1 f lam t s = 1 / 2 :=
  (locCond1_props hf hpos).2.2.1

/-- Integral of `locCondPDF2 f lam t` up to `locCondMedian2 f lam t` is `1 / 2`. -/
theorem integral_Iic_locCondPDF2_median {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    ∫ s in Iic (locCondMedian2 f lam t), locCondPDF2 f lam t s = 1 / 2 :=
  (locCond2_props hf hpos).2.2.1

/-- Unnormalized half-mass identity for `locCondMedian1`:
`∫ s ≤ m_λ^{(1)}(t), f(s, s + t - λ) ds = (1 / 2) * f_D(t | λ)`. -/
theorem integral_Iic_locCond1_median_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    ∫ s in Iic (locCondMedian1 f lam t), f (s, s + t - lam) = (1 / 2 : ℝ) * locDiffPDF f lam t :=
  (locCond1_props hf hpos).2.2.2

/-- Unnormalized half-mass identity for `locCondMedian2`:
`∫ s ≤ m_λ^{(2)}(t), f(s - t + λ, s) ds = (1 / 2) * f_D(t | λ)`. -/
theorem integral_Iic_locCond2_median_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {lam t : ℝ} (hpos : 0 < locDiffPDF f lam t) :
    ∫ s in Iic (locCondMedian2 f lam t), f (s - t + lam, s) = (1 / 2 : ℝ) * locDiffPDF f lam t :=
  (locCond2_props hf hpos).2.2.2

end BivariateLocationMeasure

section DisintegrationAndGPN

private lemma disintegrate_div_congr_ae {k : ℝ → ℝ → ℝ} {num : ℝ → ℝ → ℝ} {den : ℝ → ℝ}
    (hnum_nn : ∀ t s, 0 ≤ num t s) (hnum_int : ∀ᵐ t ∂volume, Integrable (num t) volume)
    (hnum_sum : ∀ t, ∫ s, num t s = den t) :
    ∫ t, ∫ s, k s t * num t s = ∫ t, (∫ s, k s t * (num t s / den t)) * den t := by
  refine integral_congr_ae ?_; filter_upwards [hnum_int] with t ht_int
  by_cases hden : den t = 0
  · have hprod0 : (fun s ↦ k s t * num t s) =ᵐ[volume] 0 :=
      ((integral_eq_zero_iff_of_nonneg (hnum_nn t) ht_int).1 (by rw [hnum_sum t, hden])).mono
        fun s hs ↦ by simp only [Pi.zero_apply] at hs ⊢; simp [hs]
    rw [hden, mul_zero, integral_congr_ae hprod0]; simp
  · rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only; rw [mul_assoc, div_mul_cancel₀ _ hden])

/-- **Section 3.1 disintegration (`(Z₁, D)` coordinates)**: for bounded nonnegative measurable
`h(s, t)`, `∫ p, h(p.1 - θ.1, p.2 - p.1) = ∫ t, (∫ s, h s t * locCondPDF1 ...) * locDiffPDF ...`. -/
theorem integral_bivariateLocation_fst_diff {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) {h : ℝ → ℝ → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {M : ℝ} (hh_nn : ∀ s t, 0 ≤ h s t) (hh_le : ∀ s t, h s t ≤ M) :
    ∫ p, h (p.1 - θ.1) (p.2 - p.1) ∂(bivariateLocationMeasure f θ) =
      ∫ t, (∫ s, h s t * locCondPDF1 f (θ.2 - θ.1) t s) * locDiffPDF f (θ.2 - θ.1) t := by
  rw [(integral_bivariate_shear1_aux hf θ hh_meas hh_nn hh_le).2]
  exact disintegrate_div_congr_ae (fun _ _ ↦ hf.nonneg _)
    (integrable_f_shear1 hf (θ.2 - θ.1)).prod_left_ae (fun t ↦ (locDiffPDF_def f _ t).symm)

/-- **Section 3.2 disintegration (`(Z₂, D)` coordinates)**: for bounded nonnegative measurable
`h(s, t)`, `∫ p, h(p.2 - θ.2, p.2 - p.1) = ∫ t, (∫ s, h s t * locCondPDF2 ...) * locDiffPDF ...`. -/
theorem integral_bivariateLocation_snd_diff {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (θ : ℝ × ℝ) {h : ℝ → ℝ → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {M : ℝ} (hh_nn : ∀ s t, 0 ≤ h s t) (hh_le : ∀ s t, h s t ≤ M) :
    ∫ p, h (p.2 - θ.2) (p.2 - p.1) ∂(bivariateLocationMeasure f θ) =
      ∫ t, (∫ s, h s t * locCondPDF2 f (θ.2 - θ.1) t s) * locDiffPDF f (θ.2 - θ.1) t := by
  rw [(integral_bivariate_shear2_aux hf θ hh_meas hh_nn hh_le).2]
  exact disintegrate_div_congr_ae (fun _ _ ↦ hf.nonneg _)
    (integrable_f_shear2 hf (θ.2 - θ.1)).prod_left_ae
    (fun t ↦ (locDiffPDF_eq_integral_sub f _ t).symm)

private def gpnKern (W ξ ψ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ({p : ℝ × ℝ | W (p.1 - ξ p.2) < W (p.1 - ψ p.2)}).indicator (fun _ ↦ (1 : ℝ)) (s, t) +
    (1 / 2 : ℝ) *
      ({p : ℝ × ℝ | W (p.1 - ξ p.2) = W (p.1 - ψ p.2)}).indicator (fun _ ↦ (1 : ℝ)) (s, t)

private lemma measurable_gpnKern {W ξ ψ : ℝ → ℝ}
    (hW : Measurable W) (hξ : Measurable ξ) (hψ : Measurable ψ) :
    Measurable (Function.uncurry (gpnKern W ξ ψ)) := by
  have h1 := hW.comp (measurable_fst.sub (hξ.comp measurable_snd))
  have h2 := hW.comp (measurable_fst.sub (hψ.comp measurable_snd))
  exact (measurable_const.indicator (measurableSet_lt h1 h2)).add
    ((measurable_const.indicator (measurableSet_eq_fun h1 h2)).const_mul (1 / 2))

private lemma gpnKern_nonneg_le_one (W ξ ψ : ℝ → ℝ) (s t : ℝ) :
    0 ≤ gpnKern W ξ ψ s t ∧ gpnKern W ξ ψ s t ≤ 1 := by
  dsimp [gpnKern]; simp only [indicator_apply, mem_ofPred_eq]; split_ifs with hlt heq
  · exact absurd heq (ne_of_lt hlt)
  all_goals exact ⟨by norm_num, by norm_num⟩

private lemma gpn_eq_integral_gpnKern {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {W ξ ψ : ℝ → ℝ} {c d : α → ℝ}
    (h1m : Measurable (fun x ↦ W (c x - ξ (d x))))
    (h2m : Measurable (fun x ↦ W (c x - ψ (d x)))) :
    μ.real {x | W (c x - ξ (d x)) < W (c x - ψ (d x))} +
        (1 / 2 : ℝ) * μ.real {x | W (c x - ξ (d x)) = W (c x - ψ (d x))} =
      ∫ x, gpnKern W ξ ψ (c x) (d x) ∂μ := by
  have h1 := measurableSet_lt h1m h2m; have h2 := measurableSet_eq_fun h1m h2m
  rw [← integral_indicator_one h1, ← integral_indicator_one h2, ← integral_const_mul,
    ← integral_add]
  · exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp [gpnKern]; simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply])
  · exact (integrable_const (μ := μ) (1 : ℝ)).indicator h1
  · exact ((integrable_const (μ := μ) (1 : ℝ)).indicator h2).const_mul (1 / 2)

private lemma locCondGPN_div_mul_eq_integral {num : ℝ → ℝ} {den : ℝ}
    (hnum_meas : Measurable num) (hnum_nn : ∀ s, 0 ≤ num s)
    (hnum_int : Integrable num volume) (hden : ∫ s, num s = den)
    {W ξ ψ : ℝ → ℝ} (hW : Measurable W) (t : ℝ) :
    locCondGPN (volume.withDensity fun s ↦ ENNReal.ofReal (num s / den)) W (ξ t) (ψ t) * den =
      ∫ s, gpnKern W ξ ψ s t * num s := by
  by_cases h0 : den = 0
  · have hprod0 : (fun s ↦ gpnKern W ξ ψ s t * num s) =ᵐ[volume] 0 :=
      ((integral_eq_zero_iff_of_nonneg hnum_nn hnum_int).1 (hden.trans h0)).mono
        fun s hs ↦ by simp only [Pi.zero_apply] at hs ⊢; simp [hs]
    rw [h0, mul_zero, integral_congr_ae hprod0]; simp
  · have hp : 0 < den := lt_of_le_of_ne (hden ▸ integral_nonneg hnum_nn) (Ne.symm h0)
    have := isProbabilityMeasure_withDensity_div hnum_nn hnum_int hden hp
    have hgpn := gpn_eq_integral_gpnKern (volume.withDensity fun s ↦ ENNReal.ofReal (num s / den))
      (c := fun s ↦ s) (d := fun _ ↦ t) (W := W) (ξ := ξ) (ψ := ψ)
      (hW.comp (measurable_id.sub_const (ξ t))) (hW.comp (measurable_id.sub_const (ψ t)))
    rw [← locCondGPN_def, TauCeti.Probability.integral_withDensity_ofReal
      (hnum_meas.div_const den).aemeasurable
      (ae_of_all _ fun s ↦ div_nonneg (hnum_nn s) hp.le)] at hgpn; rw [hgpn, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only; rw [smul_eq_mul, mul_comm (num s / den), mul_assoc, div_mul_cancel₀ _ h0])

private def GPNDisint (f : ℝ × ℝ → ℝ) (condM : ℝ → Measure ℝ) (W ξ ψ : ℝ → ℝ)
    (cθ coord : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : Prop :=
  Integrable (fun t ↦ locCondGPN (condM t) W (ξ t) (ψ t) * locDiffPDF f (θ.2 - θ.1) t) volume ∧
    genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - cθ θ))
        (fun p ↦ coord p - ξ (p.2 - p.1)) (fun p ↦ coord p - ψ (p.2 - p.1)) θ =
      ∫ t, locCondGPN (condM t) W (ξ t) (ψ t) * locDiffPDF f (θ.2 - θ.1) t

private lemma gpn_shear_aux {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (θ : ℝ × ℝ)
    {W ξ ψ : ℝ → ℝ} (hW : Measurable W) (hξ : Measurable ξ) (hψ : Measurable ψ)
    {coord : ℝ × ℝ → ℝ} (hcoord : Measurable coord) (cθ : ℝ × ℝ → ℝ)
    {num : ℝ → ℝ → ℝ} {condM : ℝ → Measure ℝ}
    (hcm : ∀ t, condM t =
      volume.withDensity fun s ↦ ENNReal.ofReal (num t s / locDiffPDF f (θ.2 - θ.1) t))
    (hnum_meas : ∀ t, Measurable (num t)) (hnum_nn : ∀ t s, 0 ≤ num t s)
    (hnum_sum : ∀ t, ∫ s, num t s = locDiffPDF f (θ.2 - θ.1) t)
    (hnum_int_ae : ∀ᵐ t ∂volume, Integrable (num t) volume)
    (hsh : Integrable (fun p : ℝ × ℝ ↦ gpnKern W ξ ψ p.1 p.2 * num p.2 p.1)
        ((volume : Measure ℝ).prod volume) ∧
      ∫ p, gpnKern W ξ ψ (coord p - cθ θ) (p.2 - p.1) ∂(bivariateLocationMeasure f θ) =
        ∫ t, ∫ s, gpnKern W ξ ψ s t * num t s) : GPNDisint f condM W ξ ψ cθ coord θ := by
  have := isProbabilityMeasure_bivariateLocationMeasure hf θ
  have hcongr : (fun t ↦ ∫ s, gpnKern W ξ ψ s t * num t s) =ᵐ[volume]
      fun t ↦ locCondGPN (condM t) W (ξ t) (ψ t) * locDiffPDF f (θ.2 - θ.1) t := by
    filter_upwards [hnum_int_ae] with t ht_int
    rw [hcm t, locCondGPN_div_mul_eq_integral (hnum_meas t) (hnum_nn t) ht_int (hnum_sum t) hW t]
  refine ⟨hsh.1.integral_prod_right.congr hcongr, ?_⟩
  rw [genPitmanNearness_def]; simp only [sub_right_comm]
  rw [gpn_eq_integral_gpnKern (bivariateLocationMeasure f θ) (c := fun p ↦ coord p - cθ θ)
      (d := fun p ↦ p.2 - p.1)
      (hW.comp ((hcoord.sub_const _).sub (hξ.comp (measurable_snd.sub measurable_fst))))
      (hW.comp ((hcoord.sub_const _).sub (hψ.comp (measurable_snd.sub measurable_fst)))),
    hsh.2, integral_congr_ae hcongr]

private lemma gpn_shear1_aux {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (θ : ℝ × ℝ)
    {W ξ ψ : ℝ → ℝ} (hW : Measurable W) (hξ : Measurable ξ) (hψ : Measurable ψ) :
    GPNDisint f (locCondMeasure1 f (θ.2 - θ.1)) W ξ ψ Prod.fst Prod.fst θ :=
  gpn_shear_aux hf θ hW hξ hψ measurable_fst Prod.fst (fun t ↦ locCondMeasure1_def f _ t)
    (fun t ↦ hf.measurable.comp (measurable_id.prodMk ((measurable_id.add_const t).sub_const _)))
    (fun _ _ ↦ hf.nonneg _) (fun t ↦ (locDiffPDF_def f _ t).symm)
    (integrable_f_shear1 hf (θ.2 - θ.1)).prod_left_ae
    (integral_bivariate_shear1_aux hf θ (measurable_gpnKern hW hξ hψ) (M := 1)
      (fun s t ↦ (gpnKern_nonneg_le_one W ξ ψ s t).1)
      (fun s t ↦ (gpnKern_nonneg_le_one W ξ ψ s t).2))

private lemma gpn_shear2_aux {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) (θ : ℝ × ℝ)
    {W ξ ψ : ℝ → ℝ} (hW : Measurable W) (hξ : Measurable ξ) (hψ : Measurable ψ) :
    GPNDisint f (locCondMeasure2 f (θ.2 - θ.1)) W ξ ψ Prod.snd Prod.snd θ :=
  gpn_shear_aux hf θ hW hξ hψ measurable_snd Prod.snd (fun t ↦ locCondMeasure2_def f _ t)
    (fun t ↦ hf.measurable.comp (((measurable_id.sub_const t).add_const _).prodMk measurable_id))
    (fun _ _ ↦ hf.nonneg _) (fun t ↦ (locDiffPDF_eq_integral_sub f _ t).symm)
    (integrable_f_shear2 hf (θ.2 - θ.1)).prod_left_ae
    (integral_bivariate_shear2_aux hf θ (measurable_gpnKern hW hξ hψ) (M := 1)
      (fun s t ↦ (gpnKern_nonneg_le_one W ξ ψ s t).1)
      (fun s t ↦ (gpnKern_nonneg_le_one W ξ ψ s t).2))

/-- **Section 3.1 GPN integral formula**: for location equivariant estimators `X₁ - ξ(D)` and
`X₁ - ψ(D)` of `θ₁`, their GPN equals `∫ t, locCondGPN (locCondMeasure1 ...) * locDiffPDF ...`. -/
theorem genPitmanNearness_location_first_eq_integral {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {W : ℝ → ℝ} (hW : Measurable W) {ξ ψ : ℝ → ℝ} (hξ : Measurable ξ) (hψ : Measurable ψ)
    (θ : ℝ × ℝ) :
    genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
        (fun p ↦ p.1 - ξ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) θ =
      ∫ t, locCondGPN (locCondMeasure1 f (θ.2 - θ.1) t) W (ξ t) (ψ t) *
        locDiffPDF f (θ.2 - θ.1) t := (gpn_shear1_aux hf θ hW hξ hψ).2

/-- **Section 3.2 GPN integral formula**: for location equivariant estimators `X₂ - ξ(D)` and
`X₂ - ψ(D)` of `θ₂`, their GPN equals `∫ t, locCondGPN (locCondMeasure2 ...) * locDiffPDF ...`. -/
theorem genPitmanNearness_location_second_eq_integral {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {W : ℝ → ℝ} (hW : Measurable W) {ξ ψ : ℝ → ℝ} (hξ : Measurable ξ) (hψ : Measurable ψ)
    (θ : ℝ × ℝ) :
    genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
        (fun p ↦ p.2 - ξ (p.2 - p.1)) (fun p ↦ p.2 - ψ (p.2 - p.1)) θ =
      ∫ t, locCondGPN (locCondMeasure2 f (θ.2 - θ.1) t) W (ξ t) (ψ t) *
        locDiffPDF f (θ.2 - θ.1) t := (gpn_shear2_aux hf θ hW hξ hψ).2

/-- Integrability of `locCondGPN (locCondMeasure1 ...) W (ξ ·) (ψ ·) * locDiffPDF f lam ·`. -/
theorem integrable_locCondGPN_mul_locDiffPDF1 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {W : ℝ → ℝ} (hW : Measurable W) {ξ ψ : ℝ → ℝ} (hξ : Measurable ξ) (hψ : Measurable ψ)
    (lam : ℝ) :
    Integrable (fun t ↦ locCondGPN (locCondMeasure1 f lam t) W (ξ t) (ψ t) *
      locDiffPDF f lam t) volume := by
  simpa [sub_zero] using (gpn_shear1_aux hf (0, lam) hW hξ hψ).1

/-- Integrability of `locCondGPN (locCondMeasure2 ...) W (ξ ·) (ψ ·) * locDiffPDF f lam ·`. -/
theorem integrable_locCondGPN_mul_locDiffPDF2 {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {W : ℝ → ℝ} (hW : Measurable W) {ξ ψ : ℝ → ℝ} (hξ : Measurable ξ) (hψ : Measurable ψ)
    (lam : ℝ) :
    Integrable (fun t ↦ locCondGPN (locCondMeasure2 f lam t) W (ξ t) (ψ t) *
      locDiffPDF f lam t) volume := by
  simpa [sub_zero] using (gpn_shear2_aux hf (0, lam) hW hξ hψ).1

end DisintegrationAndGPN

end Papers.arxiv_2209_10803

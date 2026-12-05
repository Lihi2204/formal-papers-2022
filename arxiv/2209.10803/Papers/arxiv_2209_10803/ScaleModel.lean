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

public import Papers.arxiv_2209_10803.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Scale Model, Lemma 4.1, Unrestricted PNSEE, and Disintegration

Formalization of Section 4 preliminaries and Section 4.1/4.2 conditional disintegration from
`Paper4.tex` (`arXiv:2209.10803`, Section 4): Lemma 4.1,
unrestricted PNSEE optimality, the bivariate scale density model (`IsBivariatePosDensity`,
`bivariateScaleMeasure`, `scaleDiffPDF`, `scaleCondPDF1`, `scaleCondPDF2`, `scaleCondMeasure1`,
`scaleCondMeasure2`, `scaleCondMedian1`, `scaleCondMedian2`), and GPN disintegration formulas.

See `README.md#formalization-notes` for the continuity and strict median neighborhood
conditions required for the strict inequality in Lemma 4.1 when `c₂ = m_Y`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2209_10803

section Lemma4_1

/-- A positive probability measure (`μ (Iic 0) = 0`) has strictly positive median
`μ.quantile (1 / 2)`. -/
theorem quantile_half_pos_of_measure_Iic_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_pos : μ (Iic 0) = 0) : 0 < μ.quantile (1 / 2) := by
  rw [Measure.lt_quantile_iff μ (by norm_num) (by norm_num), cdf_eq_real, measureReal_def,
    hμ_pos, ENNReal.toReal_zero]; norm_num

private lemma measureReal_Ioc_zero_quantile_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ_pos : μ (Iic 0) = 0) :
    μ.real (Ioc 0 (μ.quantile (1 / 2))) = 1 / 2 := by
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 (μ.quantile (1 / 2))) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1 h2.1
  have hsum := measureReal_union (μ := μ) hdisj measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic (quantile_half_pos_of_measure_Iic_zero hμ_pos).le, ← cdf_eq_real,
    Measure.cdf_quantile_of_noAtoms μ (by norm_num) (by norm_num)] at hsum
  linarith [show μ.real (Iic 0) = 0 by simp [measureReal_def, hμ_pos]]

private lemma measureReal_Ioi_quantile_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : μ.real (Ioi (μ.quantile (1 / 2))) = 1 / 2 := by
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
    Measure.cdf_quantile_of_noAtoms μ (by norm_num) (by norm_num)]; norm_num

private lemma subset_scale_lt_of_Ioi {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {m c₁ c₂ : ℝ}
    (hm : 0 < m) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂m : c₂ ≤ m) :
    Ioi m ⊆ {y | W (y / c₂) < W (y / c₁)} := fun _ hy ↦
  let h1 := (one_le_div (lt_trans hc₁ hc₁₂)).2 (le_trans hc₂m hy.le)
  let hlt := div_lt_div_of_pos_left (lt_trans hm hy) hc₁ hc₁₂
  hW.strictMonoOn_Ici h1 (le_trans h1 hlt.le) hlt

private lemma subset_scale_lt_of_Ioc {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {m c₁ c₂ : ℝ}
    (hm : 0 < m) (hmc₂ : m ≤ c₂) (hc₂₁ : c₂ < c₁) :
    Ioc 0 m ⊆ {y | W (y / c₂) < W (y / c₁)} := fun _ hy ↦
  let hc₂ := lt_of_lt_of_le hm hmc₂; let hlt := div_lt_div_of_pos_left hy.1 hc₂ hc₂₁
  let h1 := (div_le_one hc₂).2 (le_trans hy.2 hmc₂)
  hW.strictAntiOn_Ioc ⟨div_pos hy.1 (lt_trans hc₂ hc₂₁), (hlt.trans_le h1).le⟩
    ⟨div_pos hy.1 hc₂, h1⟩ hlt

/-- **Lemma 4.1 (non-strict form)**: for a positive atomless probability measure `μ` with median
`m = μ.quantile (1 / 2)`, general scale loss `W`, and `0 < c₁ < c₂ ≤ m` or `m ≤ c₂ < c₁`,
`GPN` of `y / c₂` relative to `y / c₁` is at least `1 / 2`. -/
theorem half_le_genPitmanNearness_scale_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ_pos : μ (Iic 0) = 0) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    {c₁ c₂ : ℝ} (hc : (0 < c₁ ∧ c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨
      (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁)) :
    (1 / 2 : ℝ) ≤ μ.real {y | W (y / c₂) < W (y / c₁)} +
      (1 / 2 : ℝ) * μ.real {y | W (y / c₂) = W (y / c₁)} := by
  have hm := quantile_half_pos_of_measure_Iic_zero hμ_pos
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) measureReal_nonneg)
  rcases hc with ⟨hc₁, hc₁₂, hc₂m⟩ | ⟨hmc₂, hc₂₁⟩
  · exact (measureReal_Ioi_quantile_half (μ := μ)).symm.trans_le
      (measureReal_mono (subset_scale_lt_of_Ioi hW hm hc₁ hc₁₂ hc₂m))
  · exact (measureReal_Ioc_zero_quantile_half hμ_pos).symm.trans_le
      (measureReal_mono (subset_scale_lt_of_Ioc hW hm hmc₂ hc₂₁))

private lemma measureReal_lt_of_disjoint_sub {μ : Measure ℝ} [IsFiniteMeasure μ] {A B S : Set ℝ}
    (hB : MeasurableSet B) (hA : 0 < μ A) (hB_half : μ.real B = 1 / 2)
    (hdisj : Disjoint A B) (hsub : A ∪ B ⊆ S) : (1 / 2 : ℝ) < μ.real S := by
  have hAr : 0 < μ.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top μ A)
  linarith [measureReal_union (μ := μ) hdisj hB, measureReal_mono (μ := μ) hsub]

private lemma lt_W_of_continuousAt_Ioo {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    (hW1 : ContinuousAt W 1) {m b : ℝ} (c : ℝ) (hm : 0 < m) (hb0 : 0 < b) (hb1 : b ≠ 1)
    (hc : 0 < c) : ∃ δ > 0, δ ≤ c ∧ ∀ y, 0 < y → |y - m| < δ → W (y / m) < W b := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hW1 (W b) (hW.pos_of_ne_one hb0 hb1)
  refine ⟨min (δ * m) c, lt_min (mul_pos hδ hm) hc, min_le_right _ _, fun y hy hym ↦ ?_⟩
  have hlt := h (by
    rw [Real.dist_eq, show y / m - 1 = (y - m) / m by field_simp [hm.ne'], abs_div,
      abs_of_pos hm, div_lt_iff₀ hm]
    exact hym.trans_le (min_le_left _ _))
  rwa [Real.dist_eq, hW.one_eq, sub_zero, abs_of_nonneg (hW.nonnegOn (div_pos hy hm))] at hlt

/-- **Lemma 4.1 (strict form)**: under strict median neighborhood positivity at
`m = μ.quantile (1 / 2)` and either `ContinuousAt W 1` or `c₂ ≠ m`, strict inequality
`1 / 2 < GPN` holds for `0 < c₁ < c₂ ≤ m` or `m ≤ c₂ < c₁`. -/
theorem half_lt_genPitmanNearness_scale_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ_pos : μ (Iic 0) = 0)
    (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2)))
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {c₁ c₂ : ℝ}
    (hc : (0 < c₁ ∧ c₁ < c₂ ∧ c₂ ≤ μ.quantile (1 / 2)) ∨
      (μ.quantile (1 / 2) ≤ c₂ ∧ c₂ < c₁))
    (hcont : ContinuousAt W 1 ∨ c₂ ≠ μ.quantile (1 / 2)) :
    (1 / 2 : ℝ) < μ.real {y | W (y / c₂) < W (y / c₁)} +
      (1 / 2 : ℝ) * μ.real {y | W (y / c₂) = W (y / c₁)} := by
  rw [hasStrictMedianNeighborhood_iff] at hmed
  let m := μ.quantile (1 / 2); have hm := quantile_half_pos_of_measure_Iic_zero hμ_pos
  refine lt_add_of_lt_of_nonneg ?_ (mul_nonneg (by norm_num) measureReal_nonneg)
  rcases hc with ⟨hc₁, hc₁₂, hc₂m⟩ | ⟨hmc₂, hc₂₁⟩
  · have hc₂ := lt_trans hc₁ hc₁₂
    obtain ⟨δ, hδ, hIoo⟩ : ∃ δ > 0, Ioo (m - δ) m ⊆ {y | W (y / c₂) < W (y / c₁)} := by
      rcases lt_or_eq_of_le hc₂m with hcm | rfl
      · exact ⟨m - c₂, sub_pos.2 hcm, fun y hy ↦
          let h1 := (one_lt_div hc₂).2 (by linarith [hy.1])
          let hlt := div_lt_div_of_pos_left (by linarith [hy.1, hc₂] : 0 < y) hc₁ hc₁₂
          hW.strictMonoOn_Ioi h1 (h1.trans hlt) hlt⟩
      · have ha1 : 1 < ((c₁ + m) / 2) / c₁ := (one_lt_div hc₁).2 (by linarith)
        obtain ⟨δ, hδ, _, hδlt⟩ := lt_W_of_continuousAt_Ioo hW
          (hcont.resolve_right (not_not.2 rfl)) ((m - c₁) / 2) hm (by positivity) ha1.ne'
          (by linarith)
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hy' : (c₁ + m) / 2 < y := by linarith [hy.1]
        have hya := div_lt_div_of_pos_right hy' hc₁
        exact (hδlt y (by linarith) (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).trans
          (hW.strictMonoOn_Ioi ha1 (ha1.trans hya) hya)
    exact measureReal_lt_of_disjoint_sub measurableSet_Ioi (hmed δ hδ).1
      measureReal_Ioi_quantile_half (Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2.le h2)
      (union_subset hIoo (subset_scale_lt_of_Ioi hW hm hc₁ hc₁₂ hc₂m))
  · have hc₂ := lt_of_lt_of_le hm hmc₂; have hc₁ := lt_trans hc₂ hc₂₁
    obtain ⟨δ, hδ, hIoo⟩ : ∃ δ > 0, Ioo m (m + δ) ⊆ {y | W (y / c₂) < W (y / c₁)} := by
      rcases lt_or_eq_of_le hmc₂ with hmc | rfl
      · exact ⟨c₂ - m, sub_pos.2 hmc, fun _ hy ↦
          let hy0 := lt_trans hm hy.1; let hlt := div_lt_div_of_pos_left hy0 hc₂ hc₂₁
          let h2 := (div_lt_one hc₂).2 (by linarith [hy.2])
          hW.strictAntiOn_Ioo ⟨div_pos hy0 hc₁, hlt.trans h2⟩ ⟨div_pos hy0 hc₂, h2⟩ hlt⟩
      · have hb1 : ((m + c₁) / 2) / c₁ < 1 := (div_lt_one hc₁).2 (by linarith)
        obtain ⟨δ, hδ, _, hδlt⟩ := lt_W_of_continuousAt_Ioo hW
          (hcont.resolve_right (not_not.2 rfl)) ((c₁ - m) / 2) hm (by positivity) hb1.ne
          (by linarith)
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hyb := div_lt_div_of_pos_right (by linarith [hy.2] : y < (m + c₁) / 2) hc₁
        exact (hδlt y (lt_trans hm hy.1) (abs_lt.2 ⟨by linarith [hy.1],
          by linarith [hy.2]⟩)).trans (hW.strictAntiOn_Ioo ⟨div_pos (lt_trans hm hy.1) hc₁,
          hyb.trans hb1⟩ ⟨div_pos (by linarith) hc₁, hb1⟩ hyb)
    exact measureReal_lt_of_disjoint_sub measurableSet_Ioc (hmed δ hδ).2
      (measureReal_Ioc_zero_quantile_half hμ_pos)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2.2 h1.1)
      (union_subset hIoo (subset_scale_lt_of_Ioc hW hm hmc₂ hc₂₁))

/-- **Unrestricted PNSEE optimality**: for the 1-parameter scale family `θ ↦ μ.map (θ * ·)` on
`(0, ∞)` with general scale loss `W (a / θ)` continuous at `1` and strict median neighborhood
at `m = μ.quantile (1 / 2)`, `y ↦ m⁻¹ * y` is `IsGenPitmanNearest` among `{c * · | c > 0}`. -/
theorem pnsee_isGenPitmanNearest_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ_pos : μ (Iic 0) = 0)
    (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2)))
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hW_cont : ContinuousAt W 1) :
    IsGenPitmanNearest (fun θ : ℝ ↦ μ.map (fun z ↦ θ * z)) (fun θ a ↦ W (a / θ))
      (Ioi (0 : ℝ)) {fun y : ℝ ↦ c * y | c > 0} (fun y ↦ (μ.quantile (1 / 2))⁻¹ * y) := by
  let m := μ.quantile (1 / 2); have hm := quantile_half_pos_of_measure_Iic_zero hμ_pos
  rw [isGenPitmanNearest_iff]; refine ⟨⟨m⁻¹, inv_pos.2 hm, rfl⟩, ?_⟩; rintro _ ⟨c, hc_pos, rfl⟩
  by_cases hcm : c = m⁻¹
  · subst hcm; have (θ : ℝ) : IsProbabilityMeasure (μ.map (fun z ↦ θ * z)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_const_mul θ).aemeasurable).2 inferInstance
    exact ⟨fun _ _ ↦ by rw [genPitmanNearness_self], fun ⟨_, _, hne⟩ ↦ by simp [m] at hne⟩
  · have hstrict : ∀ θ ∈ Ioi (0 : ℝ), (1 / 2 : ℝ) < genPitmanNearness
        (fun θ ↦ μ.map (fun z ↦ θ * z)) (fun θ a ↦ W (a / θ)) (fun y ↦ m⁻¹ * y)
        (fun y ↦ c * y) θ := fun θ hθ ↦ by
      let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ θ hθ.ne').toMeasurableEquiv
      have hpre (r : ℝ → ℝ → Prop) : e ⁻¹' {x | r (W ((m⁻¹ * x) / θ)) (W ((c * x) / θ))} =
          {z | r (W (z / m)) (W (z / c⁻¹))} := by
        ext z; simp only [mem_preimage, mem_ofPred_eq]
        rw [show m⁻¹ * e z / θ = z / m by change m⁻¹ * (θ * z) / θ = z / m; field_simp [hθ.ne'],
          show c * e z / θ = z / c⁻¹ by
            change c * (θ * z) / θ = z / c⁻¹; field_simp [hθ.ne', hc_pos.ne']]
      rw [genPitmanNearness_def, show μ.map (fun z ↦ θ * z) = μ.map e from rfl, measureReal_def,
        measureReal_def, e.map_apply, e.map_apply, hpre, hpre, ← measureReal_def,
        ← measureReal_def]
      exact half_lt_genPitmanNearness_scale_const hμ_pos hmed hW
        ((lt_or_gt_of_ne (fun (h : c⁻¹ = m) ↦ hcm (by rw [← h, inv_inv]))).imp
          (fun h ↦ ⟨inv_pos.2 hc_pos, h, le_rfl⟩) (fun h ↦ ⟨le_rfl, h⟩)) (Or.inl hW_cont)
    exact ⟨fun θ hθ ↦ (hstrict θ hθ).le,
      fun _ ↦ ⟨1, mem_Ioi.2 zero_lt_one, hstrict 1 zero_lt_one⟩⟩

end Lemma4_1

section BivariateScaleModel

/-- A nonnegative Borel measurable density `f : ℝ × ℝ → ℝ` supported on `(0, ∞) × (0, ∞)` with
total integral `1`. -/
def IsBivariatePosDensity (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, 0 ≤ f p) ∧ (∀ p, p ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) → f p = 0) ∧
    Measurable f ∧ ∫ p : ℝ × ℝ, f p = 1
/-- Characterization of `IsBivariatePosDensity`. -/
@[simp] theorem isBivariatePosDensity_iff {f : ℝ × ℝ → ℝ} : IsBivariatePosDensity f ↔
    (∀ p, 0 ≤ f p) ∧ (∀ p, p ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) → f p = 0) ∧
      Measurable f ∧ ∫ p : ℝ × ℝ, f p = 1 := by rfl
/-- Nonnegativity of a bivariate positive density. -/
theorem IsBivariatePosDensity.nonneg {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (p : ℝ × ℝ) :
    0 ≤ f p := hf.1 p
/-- Vanishing outside `(0, ∞) × (0, ∞)` for a bivariate positive density. -/
theorem IsBivariatePosDensity.eq_zero_of_notMem {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    (p : ℝ × ℝ) (hp : p ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) : f p = 0 := hf.2.1 p hp
/-- Borel measurability of a bivariate positive density. -/
theorem IsBivariatePosDensity.measurable {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) :
    Measurable f := hf.2.2.1
/-- Unit integral of a bivariate positive density. -/
theorem IsBivariatePosDensity.integral_eq_one {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) :
    ∫ p : ℝ × ℝ, f p = 1 := hf.2.2.2
/-- A bivariate positive density is Lebesgue integrable on `ℝ × ℝ`. -/
theorem IsBivariatePosDensity.integrable {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) :
    Integrable f := by by_contra hnot; linarith [integral_undef hnot, hf.integral_eq_one]

/-- The bivariate scale family measure `P_θ` with density `(θ₁ * θ₂)⁻¹ * f(x₁ / θ₁, x₂ / θ₂)`
for `0 < θ₁, 0 < θ₂` and zero otherwise. -/
def bivariateScaleMeasure (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity fun p ↦
    ENNReal.ofReal (if 0 < θ.1 ∧ 0 < θ.2 then (θ.1 * θ.2)⁻¹ * f (p.1 / θ.1, p.2 / θ.2) else 0)
/-- Unfolding lemma for `bivariateScaleMeasure`. -/
theorem bivariateScaleMeasure_def (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : bivariateScaleMeasure f θ =
    (volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (if 0 < θ.1 ∧ 0 < θ.2 then
      (θ.1 * θ.2)⁻¹ * f (p.1 / θ.1, p.2 / θ.2) else 0) := by rfl

private lemma measurable_scaleProd (a b : ℝ) : Measurable (fun q : ℝ × ℝ ↦ (a * q.1, b * q.2)) :=
  ((measurable_const_mul a).comp measurable_fst).prodMk
    ((measurable_const_mul b).comp measurable_snd)

/-- Rescaling representation: for `0 < θ₁, θ₂`, `bivariateScaleMeasure f θ` is the pushforward of
`volume.withDensity (ENNReal.ofReal ∘ f)` along `(z₁, z₂) ↦ (θ₁ * z₁, θ₂ * z₂)`. -/
theorem bivariateScaleMeasure_eq_map {f : ℝ × ℝ → ℝ} {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    bivariateScaleMeasure f θ = (volume.withDensity fun q ↦ ENNReal.ofReal (f q)).map
      (fun q : ℝ × ℝ ↦ (θ.1 * q.1, θ.2 * q.2)) := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun q ↦ (θ.1 * q.1, θ.2 * q.2), invFun := fun p ↦ (p.1 / θ.1, p.2 / θ.2)
      left_inv := fun _ ↦ Prod.ext (mul_div_cancel_left₀ _ hθ.1.ne')
        (mul_div_cancel_left₀ _ hθ.2.ne')
      right_inv := fun _ ↦ Prod.ext (mul_div_cancel₀ _ hθ.1.ne') (mul_div_cancel₀ _ hθ.2.ne')
      measurable_toFun := measurable_scaleProd θ.1 θ.2
      measurable_invFun := (measurable_fst.div_const θ.1).prodMk (measurable_snd.div_const θ.2) }
  have hmap : (volume : Measure (ℝ × ℝ)).map e = ENNReal.ofReal (θ.1 * θ.2)⁻¹ • volume := by
    rw [Measure.volume_eq_prod, show (e : ℝ × ℝ → ℝ × ℝ) = Prod.map (θ.1 * ·) (θ.2 * ·) from rfl,
      ← Measure.map_prod_map volume volume (measurable_const_mul _) (measurable_const_mul _),
      Real.map_volume_mul_left hθ.1.ne', Real.map_volume_mul_left hθ.2.ne',
      abs_of_pos (inv_pos.2 hθ.1), abs_of_pos (inv_pos.2 hθ.2), Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hθ.1.le),
      ← mul_inv, ← Measure.volume_eq_prod]
  rw [show (fun q : ℝ × ℝ ↦ (θ.1 * q.1, θ.2 * q.2)) = e from rfl, e.map_withDensity, hmap,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    bivariateScaleMeasure_def]
  congr 1; ext p; simp only [Pi.smul_apply, smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hθ h,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos hθ.1 hθ.2).le)]; rfl

/-- When `f` is a bivariate positive density and `0 < θ.1, 0 < θ.2`, `bivariateScaleMeasure f θ`
is a probability measure. -/
theorem isProbabilityMeasure_bivariateScaleMeasure {f : ℝ × ℝ → ℝ}
    (hf : IsBivariatePosDensity f) {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    IsProbabilityMeasure (bivariateScaleMeasure f θ) := by
  have hbase : IsProbabilityMeasure
      ((volume : Measure (ℝ × ℝ)).withDensity fun q ↦ ENNReal.ofReal (f q)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
      hf.integral_eq_one, ENNReal.ofReal_one]⟩
  rw [bivariateScaleMeasure_eq_map hθ]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_scaleProd θ.1 θ.2).aemeasurable).2 hbase

/-- Almost surely under `bivariateScaleMeasure f θ`, both coordinates are strictly positive. -/
theorem ae_mem_pos_quadrant_bivariateScaleMeasure {f : ℝ × ℝ → ℝ}
    (hf : IsBivariatePosDensity f) {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    ∀ᵐ p ∂(bivariateScaleMeasure f θ), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  have hQ : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hm := measurable_scaleProd θ.1 θ.2
  rw [ae_iff, show {p : ℝ × ℝ | p ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)} = (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ
      from rfl, bivariateScaleMeasure_eq_map hθ, Measure.map_apply hm hQ.compl,
    withDensity_apply _ (hm hQ.compl),
    setLIntegral_eq_zero_iff (hm hQ.compl) hf.measurable.ennreal_ofReal]
  exact ae_of_all _ fun q hq ↦ by
    simp [hf.eq_zero_of_notMem q fun hm' ↦ hq ⟨mul_pos hθ.1 hm'.1, mul_pos hθ.2 hm'.2⟩]

/-- Marginal density `f_D(t | λ)` of `D = X₂ / X₁` for parameter ratio `λ = θ₂ / θ₁ > 0`. -/
def scaleDiffPDF (f : ℝ × ℝ → ℝ) (lam t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam then ∫ y in Ioi (0 : ℝ), (y / lam) * f (y, y * t / lam) else 0
/-- Unfolding lemma for `scaleDiffPDF`. -/
theorem scaleDiffPDF_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) : scaleDiffPDF f lam t =
    if 0 < t ∧ 0 < lam then ∫ y in Ioi (0 : ℝ), (y / lam) * f (y, y * t / lam) else 0 := by rfl
/-- `scaleDiffPDF` evaluated on positive arguments `0 < t` and `0 < lam`. -/
theorem scaleDiffPDF_of_pos {f : ℝ × ℝ → ℝ} {lam t : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    scaleDiffPDF f lam t = ∫ y in Ioi (0 : ℝ), (y / lam) * f (y, y * t / lam) := by
  rw [scaleDiffPDF_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hlam⟩ h]
/-- `scaleDiffPDF` vanishes outside `0 < t ∧ 0 < lam`. -/
@[simp] theorem scaleDiffPDF_eq_zero_of_not_pos {f : ℝ × ℝ → ℝ} {lam t : ℝ}
    (h : ¬(0 < t ∧ 0 < lam)) : scaleDiffPDF f lam t = 0 := by
  rw [scaleDiffPDF_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
/-- `scaleDiffPDF` is nonnegative whenever `f` is nonnegative. -/
theorem scaleDiffPDF_nonneg {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (lam t : ℝ) :
    0 ≤ scaleDiffPDF f lam t := by
  rw [scaleDiffPDF_def]; split_ifs with h
  exacts [setIntegral_nonneg measurableSet_Ioi fun _ hy ↦
    mul_nonneg (div_nonneg hy.le h.2.le) (hf_nn _), le_rfl]

/-- `scaleDiffPDF f lam` is Borel measurable whenever `f` is measurable. -/
theorem measurable_scaleDiffPDF {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (lam : ℝ) :
    Measurable (scaleDiffPDF f lam) := by
  by_cases hlam : 0 < lam
  · have hsm : StronglyMeasurable fun p : ℝ × ℝ ↦ (p.1 / lam) * f (p.1, p.1 * p.2 / lam) :=
      ((measurable_fst.div_const lam).mul (hf_meas.comp (measurable_fst.prodMk
        ((measurable_fst.mul measurable_snd).div_const lam)))).stronglyMeasurable
    rw [show scaleDiffPDF f lam = fun t ↦ if t ∈ Ioi (0 : ℝ) then
        ∫ y in Ioi (0 : ℝ), (y / lam) * f (y, y * t / lam) else 0 by
      ext t; by_cases ht : 0 < t <;> simp [ht, hlam, scaleDiffPDF_of_pos]]
    exact Measurable.ite measurableSet_Ioi
      (hsm.integral_prod_left' (μ := volume.restrict (Ioi (0 : ℝ)))).measurable measurable_const
  · rw [show scaleDiffPDF f lam = fun _ ↦ 0 by ext t; simp [hlam]]; exact measurable_const

private lemma monotoneOn_mul_div_Ioi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    MonotoneOn (fun x : ℝ ↦ a * x / b) (Ioi 0) :=
  fun _ _ _ _ h ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h ha) hb
private lemma image_mul_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun t : ℝ ↦ a * t / b) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext z; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, _, h⟩ ↦ h ▸ by positivity, fun _ ↦ ⟨b * z / a, by positivity, by field_simp⟩⟩
private lemma hasDerivWithinAt_mul_div_Ioi (a b t : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ a * x / b) (a / b) (Ioi 0) t := by
  rw [show (fun x : ℝ ↦ a * x / b) = fun x : ℝ ↦ (a / b) * x from funext fun _ ↦ by ring]
  simpa using ((hasDerivAt_id t).const_mul (a / b)).hasDerivWithinAt
private lemma integral_mul_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ z in Ioi (0 : ℝ), g z = ∫ t in Ioi (0 : ℝ), (a / b) * g (a * t / b) := by
  simpa only [image_mul_div_Ioi ha hb, smul_eq_mul] using
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_mul_div_Ioi a b t) (monotoneOn_mul_div_Ioi ha.le hb.le) g
private lemma image_div_Ioi {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ c / t) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext z; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, _, h⟩ ↦ h ▸ by positivity,
    fun hz ↦ ⟨c / z, by positivity, by field_simp [hz.ne']⟩⟩
private lemma hasDerivWithinAt_div_Ioi (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivWithinAt (fun x : ℝ ↦ c / x) (-(c / t ^ 2)) (Ioi 0) t := by
  have hd := (hasDerivAt_inv ht).const_mul c
  rw [show (fun x : ℝ ↦ c * x⁻¹) = fun x : ℝ ↦ c / x from funext fun _ ↦ (div_eq_mul_inv _ _).symm,
    show c * -(t ^ 2)⁻¹ = -(c / t ^ 2) by ring] at hd; exact hd.hasDerivWithinAt
private lemma snd_change_integrand_eq (f : ℝ × ℝ → ℝ) {lam t y : ℝ} (hlam : lam ≠ 0) (ht : t ≠ 0) :
    (t / lam) * ((lam * (t * y / lam) / t ^ 2) * f (lam * (t * y / lam) / t, t * y / lam)) =
      (y / lam) * f (y, y * t / lam) := by
  rw [show t * y / lam = y * t / lam by ring, show lam * (y * t / lam) / t = y by field_simp,
    ← mul_assoc, show (t / lam) * (lam * (y * t / lam) / t ^ 2) = y / lam by field_simp]

/-- Change-of-variables equivalence between the `s`-integral for `scaleCondPDF2` and
`scaleDiffPDF f lam t`. -/
theorem integral_snd_change_eq_scaleDiffPDF (f : ℝ × ℝ → ℝ) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) : ∫ s in Ioi (0 : ℝ), (lam * s / t ^ 2) * f (lam * s / t, s) =
      scaleDiffPDF f lam t := by
  rw [integral_mul_div_Ioi ht hlam, scaleDiffPDF_of_pos ht hlam]
  exact setIntegral_congr_fun measurableSet_Ioi
    fun _ _ ↦ snd_change_integrand_eq f hlam.ne' ht.ne'

private lemma measurable_ite_pos_and {g : ℝ → ℝ} (hg : Measurable g) (t lam : ℝ) :
    Measurable fun s : ℝ ↦ if 0 < s ∧ 0 < t ∧ 0 < lam then g s else 0 := by
  by_cases h : 0 < t ∧ 0 < lam
  · simpa only [h, and_true, mem_Ioi] using Measurable.ite measurableSet_Ioi hg measurable_const
  · simp [h, measurable_const]

/-- Conditional p.d.f. `f_λ(s | t)` of `Z₁ = X₁ / θ₁` given `D = X₂ / X₁ = t`. -/
def scaleCondPDF1 (f : ℝ × ℝ → ℝ) (lam t s : ℝ) : ℝ :=
  if 0 < s ∧ 0 < t ∧ 0 < lam then ((s / lam) * f (s, s * t / lam)) / scaleDiffPDF f lam t else 0
/-- Unfolding lemma for `scaleCondPDF1`. -/
theorem scaleCondPDF1_def (f : ℝ × ℝ → ℝ) (lam t s : ℝ) : scaleCondPDF1 f lam t s =
    if 0 < s ∧ 0 < t ∧ 0 < lam then ((s / lam) * f (s, s * t / lam)) / scaleDiffPDF f lam t
    else 0 := by rfl
/-- `scaleCondPDF1` evaluated on positive arguments. -/
theorem scaleCondPDF1_of_pos {f : ℝ × ℝ → ℝ} {lam t s : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hlam : 0 < lam) : scaleCondPDF1 f lam t s =
      ((s / lam) * f (s, s * t / lam)) / scaleDiffPDF f lam t := by
  rw [scaleCondPDF1_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs, ht, hlam⟩ h]
/-- `scaleCondPDF1` is nonnegative whenever `f` is nonnegative. -/
theorem scaleCondPDF1_nonneg {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (lam t s : ℝ) :
    0 ≤ scaleCondPDF1 f lam t s := by
  rw [scaleCondPDF1_def]; split_ifs with h
  exacts [div_nonneg (mul_nonneg (div_nonneg h.1.le h.2.2.le) (hf_nn _))
    (scaleDiffPDF_nonneg hf_nn lam t), le_rfl]
/-- `scaleCondPDF1 f lam t` is measurable in `s` whenever `f` is measurable. -/
theorem measurable_scaleCondPDF1 {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (lam t : ℝ) :
    Measurable (scaleCondPDF1 f lam t) :=
  measurable_ite_pos_and (((measurable_id.div_const lam).mul (hf_meas.comp
    (measurable_id.prodMk ((measurable_id.mul_const t).div_const lam)))).div_const _) t lam

/-- Conditional p.d.f. `f_λ(s | t)` of `Z₂ = X₂ / θ₂` given `D = X₂ / X₁ = t`. -/
def scaleCondPDF2 (f : ℝ × ℝ → ℝ) (lam t s : ℝ) : ℝ :=
  if 0 < s ∧ 0 < t ∧ 0 < lam then ((lam * s / t ^ 2) * f (lam * s / t, s)) / scaleDiffPDF f lam t
  else 0
/-- Unfolding lemma for `scaleCondPDF2`. -/
theorem scaleCondPDF2_def (f : ℝ × ℝ → ℝ) (lam t s : ℝ) : scaleCondPDF2 f lam t s =
    if 0 < s ∧ 0 < t ∧ 0 < lam then
      ((lam * s / t ^ 2) * f (lam * s / t, s)) / scaleDiffPDF f lam t else 0 := by rfl
/-- `scaleCondPDF2` evaluated on positive arguments. -/
theorem scaleCondPDF2_of_pos {f : ℝ × ℝ → ℝ} {lam t s : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hlam : 0 < lam) : scaleCondPDF2 f lam t s =
      ((lam * s / t ^ 2) * f (lam * s / t, s)) / scaleDiffPDF f lam t := by
  rw [scaleCondPDF2_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs, ht, hlam⟩ h]
/-- `scaleCondPDF2` is nonnegative whenever `f` is nonnegative. -/
theorem scaleCondPDF2_nonneg {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (lam t s : ℝ) :
    0 ≤ scaleCondPDF2 f lam t s := by
  rw [scaleCondPDF2_def]; split_ifs with h
  exacts [div_nonneg (mul_nonneg (div_nonneg (mul_nonneg h.2.2.le h.1.le) (sq_nonneg _))
    (hf_nn _)) (scaleDiffPDF_nonneg hf_nn lam t), le_rfl]
/-- `scaleCondPDF2 f lam t` is measurable in `s` whenever `f` is measurable. -/
theorem measurable_scaleCondPDF2 {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (lam t : ℝ) :
    Measurable (scaleCondPDF2 f lam t) :=
  measurable_ite_pos_and ((((measurable_const_mul lam).div_const (t ^ 2)).mul (hf_meas.comp
    (((measurable_const_mul lam).div_const t).prodMk measurable_id))).div_const _) t lam

/-- Conditional probability measure of `Z₁ = X₁ / θ₁` given `D = t`. -/
def scaleCondMeasure1 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : Measure ℝ :=
  volume.withDensity fun s ↦ ENNReal.ofReal (scaleCondPDF1 f lam t s)
/-- Unfolding lemma for `scaleCondMeasure1`. -/
theorem scaleCondMeasure1_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) : scaleCondMeasure1 f lam t =
    volume.withDensity fun s ↦ ENNReal.ofReal (scaleCondPDF1 f lam t s) := by rfl
/-- Conditional probability measure of `Z₂ = X₂ / θ₂` given `D = t`. -/
def scaleCondMeasure2 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : Measure ℝ :=
  volume.withDensity fun s ↦ ENNReal.ofReal (scaleCondPDF2 f lam t s)
/-- Unfolding lemma for `scaleCondMeasure2`. -/
theorem scaleCondMeasure2_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) : scaleCondMeasure2 f lam t =
    volume.withDensity fun s ↦ ENNReal.ofReal (scaleCondPDF2 f lam t s) := by rfl
/-- `scaleCondMeasure1 f lam t` has no atoms. -/
instance instNullSingletonClassScaleCondMeasure1 (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    NullSingletonClass (scaleCondMeasure1 f lam t) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
/-- `scaleCondMeasure2 f lam t` has no atoms. -/
instance instNullSingletonClassScaleCondMeasure2 (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    NullSingletonClass (scaleCondMeasure2 f lam t) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

private lemma withDensity_Iic_zero_of_eq_zero {pdf : ℝ → ℝ} (hzero : ∀ s ≤ 0, pdf s = 0) :
    (volume.withDensity fun s ↦ ENNReal.ofReal (pdf s)) (Iic 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic
    (g := fun _ ↦ 0) fun s hs ↦ by simp [hzero s (mem_Iic.1 hs)], lintegral_zero]
/-- `scaleCondMeasure1` assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem scaleCondMeasure1_Iic_zero (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    scaleCondMeasure1 f lam t (Iic 0) = 0 := scaleCondMeasure1_def f lam t ▸
  withDensity_Iic_zero_of_eq_zero fun s hs ↦ by simp [scaleCondPDF1_def, not_lt.2 hs]
/-- `scaleCondMeasure2` assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem scaleCondMeasure2_Iic_zero (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    scaleCondMeasure2 f lam t (Iic 0) = 0 := scaleCondMeasure2_def f lam t ▸
  withDensity_Iic_zero_of_eq_zero fun s hs ↦ by simp [scaleCondPDF2_def, not_lt.2 hs]

private lemma pos_args_of_scaleDiffPDF_pos {f : ℝ × ℝ → ℝ} {lam t : ℝ}
    (ht : 0 < scaleDiffPDF f lam t) : (0 < t ∧ 0 < lam) ∧
      IntegrableOn (fun y ↦ (y / lam) * f (y, y * t / lam)) (Ioi (0 : ℝ)) := by
  have hpos : 0 < t ∧ 0 < lam := by
    by_contra hnot; linarith [scaleDiffPDF_eq_zero_of_not_pos (f := f) hnot]
  refine ⟨hpos, ?_⟩; by_contra hnot
  linarith [show scaleDiffPDF f lam t = 0 by
    rw [scaleDiffPDF_of_pos hpos.1 hpos.2]; exact integral_undef hnot]

private lemma isProbabilityMeasure_cond_of_num {pdf num : ℝ → ℝ} {den : ℝ} (hden : 0 < den)
    (hpdf_nn : ∀ s, 0 ≤ pdf s) (heq : pdf = (Ioi (0 : ℝ)).indicator (fun s ↦ num s / den))
    (hnum_int : IntegrableOn num (Ioi (0 : ℝ))) (hnum_eq : ∫ s in Ioi (0 : ℝ), num s = den) :
    IsProbabilityMeasure (volume.withDensity fun s ↦ ENNReal.ofReal (pdf s)) := ⟨by
  have hint : Integrable pdf := by
    rw [heq, integrable_indicator_iff measurableSet_Ioi]; exact hnum_int.div_const den
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpdf_nn), heq,
    integral_indicator measurableSet_Ioi, integral_div, hnum_eq, div_self hden.ne',
    ENNReal.ofReal_one]⟩

/-- Whenever `0 < scaleDiffPDF f lam t`, `scaleCondMeasure1 f lam t` is a probability measure. -/
theorem isProbabilityMeasure_scaleCondMeasure1 {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p)
    {lam t : ℝ} (ht : 0 < scaleDiffPDF f lam t) :
    IsProbabilityMeasure (scaleCondMeasure1 f lam t) := by
  obtain ⟨⟨ht0, hlam0⟩, hint⟩ := pos_args_of_scaleDiffPDF_pos ht; rw [scaleCondMeasure1_def]
  exact isProbabilityMeasure_cond_of_num ht (scaleCondPDF1_nonneg hf_nn lam t)
    (by ext s; by_cases hs : 0 < s <;> simp [scaleCondPDF1_def, hs, ht0, hlam0])
    hint (scaleDiffPDF_of_pos ht0 hlam0).symm

/-- Whenever `0 < scaleDiffPDF f lam t`, `scaleCondMeasure2 f lam t` is a probability measure. -/
theorem isProbabilityMeasure_scaleCondMeasure2 {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p)
    {lam t : ℝ} (ht : 0 < scaleDiffPDF f lam t) :
    IsProbabilityMeasure (scaleCondMeasure2 f lam t) := by
  obtain ⟨⟨ht0, hlam0⟩, hint⟩ := pos_args_of_scaleDiffPDF_pos ht
  have hint2 : IntegrableOn (fun s ↦ (lam * s / t ^ 2) * f (lam * s / t, s)) (Ioi (0 : ℝ)) := by
    rw [← image_mul_div_Ioi ht0 hlam0]
    exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun y _ ↦ hasDerivWithinAt_mul_div_Ioi t lam y) (monotoneOn_mul_div_Ioi ht0.le hlam0.le)
      _).2 ((integrableOn_congr_fun (fun y _ ↦ by
        rw [smul_eq_mul]; exact snd_change_integrand_eq f hlam0.ne' ht0.ne') measurableSet_Ioi).2
      hint)
  rw [scaleCondMeasure2_def]
  exact isProbabilityMeasure_cond_of_num ht (scaleCondPDF2_nonneg hf_nn lam t)
    (by ext s; by_cases hs : 0 < s <;> simp [scaleCondPDF2_def, hs, ht0, hlam0])
    hint2 (integral_snd_change_eq_scaleDiffPDF f hlam0 ht0)

/-- Conditional median `m_λ^{(1)}(t)` of `Z₁ = X₁ / θ₁` given `D = t`. -/
def scaleCondMedian1 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : ℝ :=
  (scaleCondMeasure1 f lam t).quantile (1 / 2)
/-- Unfolding lemma for `scaleCondMedian1`. -/
theorem scaleCondMedian1_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    scaleCondMedian1 f lam t = (scaleCondMeasure1 f lam t).quantile (1 / 2) := by rfl
/-- Conditional median `m_λ^{(2)}(t)` of `Z₂ = X₂ / θ₂` given `D = t`. -/
def scaleCondMedian2 (f : ℝ × ℝ → ℝ) (lam t : ℝ) : ℝ :=
  (scaleCondMeasure2 f lam t).quantile (1 / 2)
/-- Unfolding lemma for `scaleCondMedian2`. -/
theorem scaleCondMedian2_def (f : ℝ × ℝ → ℝ) (lam t : ℝ) :
    scaleCondMedian2 f lam t = (scaleCondMeasure2 f lam t).quantile (1 / 2) := by rfl

/-- Whenever `0 < scaleDiffPDF f lam t`, `scaleCondMedian1 f lam t` is strictly positive. -/
theorem scaleCondMedian1_pos {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) {lam t : ℝ}
    (ht : 0 < scaleDiffPDF f lam t) : 0 < scaleCondMedian1 f lam t := by
  have := isProbabilityMeasure_scaleCondMeasure1 hf_nn ht; rw [scaleCondMedian1_def]
  exact quantile_half_pos_of_measure_Iic_zero (scaleCondMeasure1_Iic_zero f lam t)
/-- Whenever `0 < scaleDiffPDF f lam t`, `scaleCondMedian2 f lam t` is strictly positive. -/
theorem scaleCondMedian2_pos {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) {lam t : ℝ}
    (ht : 0 < scaleDiffPDF f lam t) : 0 < scaleCondMedian2 f lam t := by
  have := isProbabilityMeasure_scaleCondMeasure2 hf_nn ht; rw [scaleCondMedian2_def]
  exact quantile_half_pos_of_measure_Iic_zero (scaleCondMeasure2_Iic_zero f lam t)
/-- The conditional CDF of `Z₁` given `D = t` equals `1 / 2` at `scaleCondMedian1 f lam t`. -/
theorem cdf_scaleCondMedian1_eq_half {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) {lam t : ℝ}
    (ht : 0 < scaleDiffPDF f lam t) :
    cdf (scaleCondMeasure1 f lam t) (scaleCondMedian1 f lam t) = 1 / 2 := by
  have := isProbabilityMeasure_scaleCondMeasure1 hf_nn ht; rw [scaleCondMedian1_def]
  exact Measure.cdf_quantile_of_noAtoms _ (by norm_num) (by norm_num)
/-- The conditional CDF of `Z₂` given `D = t` equals `1 / 2` at `scaleCondMedian2 f lam t`. -/
theorem cdf_scaleCondMedian2_eq_half {f : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) {lam t : ℝ}
    (ht : 0 < scaleDiffPDF f lam t) :
    cdf (scaleCondMeasure2 f lam t) (scaleCondMedian2 f lam t) = 1 / 2 := by
  have := isProbabilityMeasure_scaleCondMeasure2 hf_nn ht; rw [scaleCondMedian2_def]
  exact Measure.cdf_quantile_of_noAtoms _ (by norm_num) (by norm_num)

end BivariateScaleModel

section DisintegrationAndGPN

private def scaleNum1 (f : ℝ × ℝ → ℝ) (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / lam) * f (p.1, p.1 * p.2 / lam)
private def scaleNum2 (f : ℝ × ℝ → ℝ) (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  (lam * p.1 / p.2 ^ 2) * f (lam * p.1 / p.2, p.1)

private lemma measurable_scaleNum1 {f : ℝ × ℝ → ℝ} (hf : Measurable f) (lam : ℝ) :
    Measurable (scaleNum1 f lam) := (measurable_fst.div_const lam).mul (hf.comp
  (measurable_fst.prodMk ((measurable_fst.mul measurable_snd).div_const lam)))
private lemma measurable_scaleNum2 {f : ℝ × ℝ → ℝ} (hf : Measurable f) (lam : ℝ) :
    Measurable (scaleNum2 f lam) :=
  (((measurable_const_mul lam).comp measurable_fst).div (measurable_snd.pow_const 2)).mul
    (hf.comp ((((measurable_const_mul lam).comp measurable_fst).div
      measurable_snd).prodMk measurable_fst))

private lemma hasFiniteIntegral_of_setLIntegral_le {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), 0 ≤ g p)
    (hle : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (g p)) ≤
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (f q)) :
    IntegrableOn g (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
    fun p hp ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn p hp)]]
  refine hle.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]; exact ENNReal.one_lt_top

private lemma integrableOn_scaleNum1 {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) {lam : ℝ}
    (hlam : 0 < lam) : IntegrableOn (scaleNum1 f lam) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  have hmeas := measurable_scaleNum1 hf.measurable lam
  refine hasFiniteIntegral_of_setLIntegral_le hf hmeas
    (fun _ hp ↦ mul_nonneg (div_nonneg hp.1.le hlam.le) (hf.nonneg _)) ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  refine le_of_eq (Eq.trans (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_)
    (setLIntegral_prod _ hf.measurable.ennreal_ofReal.aemeasurable).symm)
  have hl := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_mul_div_Ioi y lam t)
    (fun _ _ _ _ h ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hy.le) hlam.le)
    (fun z ↦ ENNReal.ofReal (f (y, z)))
  rw [image_mul_div_Ioi hy hlam] at hl; rw [hl]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [scaleNum1, ENNReal.ofReal_mul (div_nonneg hy.le hlam.le)]

private lemma integrableOn_scaleNum2 {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) {lam : ℝ}
    (hlam : 0 < lam) : IntegrableOn (scaleNum2 f lam) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  have hmeas := measurable_scaleNum2 hf.measurable lam
  refine hasFiniteIntegral_of_setLIntegral_le hf hmeas (fun _ hp ↦
    mul_nonneg (div_nonneg (mul_nonneg hlam.le hp.1.le) (sq_nonneg _)) (hf.nonneg _)) ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  refine le_of_eq (Eq.trans (setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_)
    (setLIntegral_prod_symm (fun q : ℝ × ℝ ↦ ENNReal.ofReal (f q))
      hf.measurable.ennreal_ofReal.aemeasurable).symm)
  have hl := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi
    (fun t ht ↦ hasDerivWithinAt_div_Ioi (lam * s) ht.ne')
    (fun _ ha _ _ hab ↦ div_le_div_of_nonneg_left (mul_nonneg hlam.le hs.le) ha hab)
    (fun z ↦ ENNReal.ofReal (f (z, s)))
  rw [image_div_Ioi (mul_pos hlam hs)] at hl; rw [hl]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [scaleNum2, neg_neg,
      ENNReal.ofReal_mul (div_nonneg (mul_nonneg hlam.le hs.le) (sq_nonneg t))]

/-- `scaleDiffPDF f lam` is integrable on `(0, ∞)` when `f` is a bivariate positive density and
`0 < lam`. -/
theorem integrableOn_scaleDiffPDF {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} (hlam : 0 < lam) : IntegrableOn (scaleDiffPDF f lam) (Ioi (0 : ℝ)) := by
  have hint := integrableOn_scaleNum1 hf hlam
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  exact hint.integral_prod_right.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ (scaleDiffPDF_of_pos ht hlam).symm)

/-- `scaleDiffPDF f lam` is integrable on `ℝ` when `f` is a bivariate positive density and
`0 < lam`. -/
theorem integrable_scaleDiffPDF {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} (hlam : 0 < lam) : Integrable (scaleDiffPDF f lam) := by
  rw [show scaleDiffPDF f lam = (Ioi (0 : ℝ)).indicator (scaleDiffPDF f lam) by
      ext t; by_cases ht : 0 < t <;> simp [ht], integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_scaleDiffPDF hf hlam

private lemma integral_bivariateScale_map_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ q, 0 ≤ g q) (hg_bdd : ∃ C, ∀ q, g q ≤ C) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g q * f q) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∧
      ∫ p, g (p.1 / θ.1, p.2 / θ.2) ∂(bivariateScaleMeasure f θ) =
        ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g q * f q := by
  obtain ⟨C, hC⟩ := hg_bdd
  refine ⟨(hf.integrable.integrableOn.const_mul C).mono'
    (hg_meas.mul hf.measurable).aestronglyMeasurable (ae_of_all _ fun q ↦ by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn q),
        abs_of_nonneg (hf.nonneg q)] using mul_le_mul_of_nonneg_right (hC q) (hf.nonneg q)), ?_⟩
  have hg_aem : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g (p.1 / θ.1, p.2 / θ.2))
      ((volume.withDensity fun q ↦ ENNReal.ofReal (f q)).map
        (fun q : ℝ × ℝ ↦ (θ.1 * q.1, θ.2 * q.2))) := (hg_meas.comp
    ((measurable_fst.div_const θ.1).prodMk (measurable_snd.div_const θ.2))).aestronglyMeasurable
  rw [bivariateScaleMeasure_eq_map hθ, integral_map (measurable_scaleProd θ.1 θ.2).aemeasurable
      hg_aem, TauCeti.Probability.integral_withDensity_ofReal hf.measurable.aemeasurable
      (ae_of_all _ hf.nonneg),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      fun q hq ↦ by simp [hf.eq_zero_of_notMem q hq]]
  exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun q _ ↦ by
    rw [smul_eq_mul, mul_comm (f q), mul_div_cancel_left₀ q.1 hθ.1.ne',
      mul_div_cancel_left₀ q.2 hθ.2.ne']

private lemma disintegrate_num_aux {f : ℝ × ℝ → ℝ} {lam : ℝ} {num : ℝ × ℝ → ℝ}
    {pdf h : ℝ → ℝ → ℝ} (hG_meas : Measurable num)
    (hG_int : IntegrableOn num (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    (hnum_nn : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), 0 ≤ num p)
    (hnum_den : ∀ t ∈ Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), num (s, t) = scaleDiffPDF f lam t)
    (hpdf_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ), pdf t s = num (s, t) / scaleDiffPDF f lam t)
    (hh_meas : Measurable (Function.uncurry h)) (hh_nn : ∀ s t, 0 ≤ h s t)
    (hh_bdd : ∃ C, ∀ s t, h s t ≤ C) :
    IntegrableOn (fun t ↦ (∫ s in Ioi (0 : ℝ), h s t * pdf t s) * scaleDiffPDF f lam t)
        (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), h s t * num (s, t)) =
        ∫ t in Ioi (0 : ℝ), (∫ s in Ioi (0 : ℝ), h s t * pdf t s) * scaleDiffPDF f lam t := by
  obtain ⟨C, hC⟩ := hh_bdd
  have hQ : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hF_int : IntegrableOn (fun p : ℝ × ℝ ↦ h p.1 p.2 * num p) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    (hG_int.const_mul C).mono' (hh_meas.mul hG_meas).aestronglyMeasurable
      ((ae_restrict_mem hQ).mono fun p hp ↦ by
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn _ _),
          abs_of_nonneg (hnum_nn p hp)] using mul_le_mul_of_nonneg_right (hC _ _) (hnum_nn p hp))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG_int hF_int
  have hcongr : (fun t ↦ ∫ s in Ioi (0 : ℝ), h s t * num (s, t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ (∫ s in Ioi (0 : ℝ), h s t * pdf t s) * scaleDiffPDF f lam t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hG_int.prod_left_ae] with t ht hGt
    have hpdf : (∫ s in Ioi (0 : ℝ), h s t * pdf t s) =
        ∫ s in Ioi (0 : ℝ), h s t * (num (s, t) / scaleDiffPDF f lam t) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hpdf_eq t ht s hs]
    rw [hpdf]
    by_cases hden0 : scaleDiffPDF f lam t = 0
    · have hz : (fun s ↦ h s t * num (s, t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
        ((integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
          fun s hs ↦ hnum_nn (s, t) ⟨hs, ht⟩) hGt).1 ((hnum_den t ht).trans hden0)).mono
          fun s hs ↦ by simp [hs]
      rw [hden0, mul_zero, integral_congr_ae hz]; simp
    · rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [mul_assoc, div_mul_cancel₀ _ hden0]
  exact ⟨hF_int.integral_prod_right.congr hcongr,
    by rw [integral_integral_swap hF_int]; exact integral_congr_ae hcongr⟩

/-- **First-coordinate disintegration**: for bounded nonnegative measurable `h : ℝ → ℝ → ℝ`,
`E_θ[h(X₁ / θ₁, X₂ / X₁)]` equals the conditional expectation given `D = X₂ / X₁ = t` against
`scaleCondPDF1 f (θ₂ / θ₁) t`, integrated against `scaleDiffPDF f (θ₂ / θ₁)`. -/
theorem integral_bivariateScale_fst_ratio {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) {h : ℝ → ℝ → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh_nn : ∀ s t, 0 ≤ h s t) (hh_bdd : ∃ C, ∀ s t, h s t ≤ C) :
    ∫ p, h (p.1 / θ.1) (p.2 / p.1) ∂(bivariateScaleMeasure f θ) =
      ∫ t in Ioi (0 : ℝ), (∫ s in Ioi (0 : ℝ), h s t * scaleCondPDF1 f (θ.2 / θ.1) t s) *
        scaleDiffPDF f (θ.2 / θ.1) t := by
  have hlam : 0 < θ.2 / θ.1 := div_pos hθ.2 hθ.1
  let g : ℝ × ℝ → ℝ := fun q ↦ h q.1 ((θ.2 / θ.1) * q.2 / q.1)
  obtain ⟨hf_int, hg_eq⟩ := integral_bivariateScale_map_eq (g := g) hf hθ
    (hh_meas.comp (measurable_fst.prodMk
      (((measurable_const_mul (θ.2 / θ.1)).comp measurable_snd).div measurable_fst)))
    (fun _ ↦ hh_nn _ _) (hh_bdd.imp fun C hC _ ↦ hC _ _)
  have hinner : ∀ y ∈ Ioi (0 : ℝ), (∫ z in Ioi (0 : ℝ), g (y, z) * f (y, z)) =
      ∫ t in Ioi (0 : ℝ), h y t * scaleNum1 f (θ.2 / θ.1) (y, t) := fun y hy ↦ by
    rw [integral_mul_div_Ioi hy hlam]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [g, scaleNum1, show (θ.2 / θ.1) * (y * t / (θ.2 / θ.1)) / y = t by
        field_simp [hy.ne', hθ.1.ne', hθ.2.ne']]; ring
  rw [show (fun p : ℝ × ℝ ↦ h (p.1 / θ.1) (p.2 / p.1)) = fun p ↦ g (p.1 / θ.1, p.2 / θ.2) by
      ext p; dsimp only [g]; congr 1
      by_cases h1 : p.1 = 0 <;> simp_all; field_simp [hθ.1.ne', hθ.2.ne', h1],
    hg_eq, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]),
    setIntegral_congr_fun measurableSet_Ioi hinner]
  exact (disintegrate_num_aux (measurable_scaleNum1 hf.measurable _)
    (integrableOn_scaleNum1 hf hlam)
    (fun _ hp ↦ mul_nonneg (div_nonneg hp.1.le hlam.le) (hf.nonneg _))
    (fun _ ht ↦ (scaleDiffPDF_of_pos ht hlam).symm)
    (fun _ ht _ hs ↦ scaleCondPDF1_of_pos hs ht hlam) hh_meas hh_nn hh_bdd).2

/-- **Second-coordinate disintegration**: for bounded nonnegative measurable `h : ℝ → ℝ → ℝ`,
`E_θ[h(X₂ / θ₂, X₂ / X₁)]` equals the conditional expectation given `D = X₂ / X₁ = t` against
`scaleCondPDF2 f (θ₂ / θ₁) t`, integrated against `scaleDiffPDF f (θ₂ / θ₁)`. -/
theorem integral_bivariateScale_snd_ratio {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) {h : ℝ → ℝ → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh_nn : ∀ s t, 0 ≤ h s t) (hh_bdd : ∃ C, ∀ s t, h s t ≤ C) :
    ∫ p, h (p.2 / θ.2) (p.2 / p.1) ∂(bivariateScaleMeasure f θ) =
      ∫ t in Ioi (0 : ℝ), (∫ s in Ioi (0 : ℝ), h s t * scaleCondPDF2 f (θ.2 / θ.1) t s) *
        scaleDiffPDF f (θ.2 / θ.1) t := by
  have hlam : 0 < θ.2 / θ.1 := div_pos hθ.2 hθ.1
  let g : ℝ × ℝ → ℝ := fun q ↦ h q.2 ((θ.2 / θ.1) * q.2 / q.1)
  obtain ⟨hf_int, hg_eq⟩ := integral_bivariateScale_map_eq (g := g) hf hθ
    (hh_meas.comp (measurable_snd.prodMk
      (((measurable_const_mul (θ.2 / θ.1)).comp measurable_snd).div measurable_fst)))
    (fun _ ↦ hh_nn _ _) (hh_bdd.imp fun C hC _ ↦ hC _ _)
  have hinner : ∀ s ∈ Ioi (0 : ℝ), (∫ z in Ioi (0 : ℝ), g (z, s) * f (z, s)) =
      ∫ t in Ioi (0 : ℝ), h s t * scaleNum2 f (θ.2 / θ.1) (s, t) := fun s hs ↦ by
    have hl := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
      (fun t ht ↦ hasDerivWithinAt_div_Ioi ((θ.2 / θ.1) * s) ht.ne')
      (fun _ ha _ _ hab ↦ div_le_div_of_nonneg_left (mul_nonneg hlam.le hs.le) ha hab)
      (fun z ↦ g (z, s) * f (z, s))
    rw [image_div_Ioi (mul_pos hlam hs)] at hl; rw [hl]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      dsimp only [g, scaleNum2]
      rw [smul_eq_mul, neg_neg, show (θ.2 / θ.1) * s / ((θ.2 / θ.1) * s / t) = t by
        field_simp [hθ.1.ne', hθ.2.ne', hs.ne', ht.ne']]; ring
  rw [show (fun p : ℝ × ℝ ↦ h (p.2 / θ.2) (p.2 / p.1)) = fun p ↦ g (p.1 / θ.1, p.2 / θ.2) by
      ext p; dsimp only [g]; congr 1
      by_cases h1 : p.1 = 0 <;> simp_all; field_simp [hθ.1.ne', hθ.2.ne', h1],
    hg_eq, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_int
  rw [integral_integral_swap hf_int, setIntegral_congr_fun measurableSet_Ioi hinner]
  exact (disintegrate_num_aux (measurable_scaleNum2 hf.measurable _)
    (integrableOn_scaleNum2 hf hlam)
    (fun _ hp ↦ mul_nonneg (div_nonneg (mul_nonneg hlam.le hp.1.le) (sq_nonneg _)) (hf.nonneg _))
    (fun _ ht ↦ integral_snd_change_eq_scaleDiffPDF f hlam ht)
    (fun _ ht _ hs ↦ scaleCondPDF2_of_pos hs ht hlam) hh_meas hh_nn hh_bdd).2

/-- **Marginal law of `D = X₂ / X₁`**: under `bivariateScaleMeasure f θ` with `0 < θ₁, θ₂`, the
real probability `P_θ(X₂ / X₁ ∈ A)` equals `∫ t in Ioi 0 ∩ A, scaleDiffPDF f (θ₂ / θ₁) t`. -/
theorem bivariateScale_ratio_measureReal_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) {A : Set ℝ} (hA : MeasurableSet A) :
    (bivariateScaleMeasure f θ).real {p | p.2 / p.1 ∈ A} =
      ∫ t in Ioi (0 : ℝ) ∩ A, scaleDiffPDF f (θ.2 / θ.1) t := by
  let h : ℝ → ℝ → ℝ := fun _ t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t
  have := isProbabilityMeasure_bivariateScaleMeasure hf hθ
  have h1 : ({p : ℝ × ℝ | p.2 / p.1 ∈ A}.indicator (1 : ℝ × ℝ → ℝ)) =
      fun p ↦ h (p.1 / θ.1) (p.2 / p.1) := by
    ext p; by_cases hp : p.2 / p.1 ∈ A <;> simp [h, hp]
  have hh_meas : Measurable (Function.uncurry h) :=
    (measurable_const.indicator hA).comp measurable_snd
  have hind : (∫ t in Ioi (0 : ℝ), A.indicator (scaleDiffPDF f (θ.2 / θ.1)) t) =
      ∫ t in Ioi (0 : ℝ) ∩ A, scaleDiffPDF f (θ.2 / θ.1) t := by
    rw [setIntegral_indicator hA, inter_comm]
  rw [← integral_indicator_one (show MeasurableSet {p : ℝ × ℝ | p.2 / p.1 ∈ A} from
        hA.preimage (measurable_snd.div measurable_fst)), h1,
    integral_bivariateScale_fst_ratio hf hθ hh_meas
      (fun _ t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t)
      ⟨1, fun _ t ↦ indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) t⟩, ← hind]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  by_cases htA : t ∈ A
  · by_cases hdiff : 0 < scaleDiffPDF f (θ.2 / θ.1) t
    · have hc1 : ∫ s in Ioi (0 : ℝ), scaleCondPDF1 f (θ.2 / θ.1) t s = 1 := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
            scaleCondPDF1_of_pos hs ht (div_pos hθ.2 hθ.1),
          integral_div, ← scaleDiffPDF_of_pos ht (div_pos hθ.2 hθ.1), div_self hdiff.ne']
      simp [h, htA, hc1]
    · simp [htA, le_antisymm (not_lt.1 hdiff) (scaleDiffPDF_nonneg hf.nonneg _ _)]
  · simp [h, htA]

/-- `scaleDiffPDF f lam` integrates to `1` over `(0, ∞)` when `f` is a bivariate positive density
and `0 < lam`. -/
theorem integral_scaleDiffPDF_eq_one {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} (hlam : 0 < lam) : ∫ t in Ioi (0 : ℝ), scaleDiffPDF f lam t = 1 := by
  have := isProbabilityMeasure_bivariateScaleMeasure hf (θ := (1, lam)) ⟨zero_lt_one, hlam⟩
  simpa using (bivariateScale_ratio_measureReal_eq hf (θ := (1, lam)) ⟨zero_lt_one, hlam⟩
    MeasurableSet.univ).symm

/-- Conditional generalized Pitman nearness of scalar multiplier `c₁` relative to `c₂` under
probability measure `μ` and scale loss `W`. -/
def scaleCondGPN (μ : Measure ℝ) (W : ℝ → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  μ.real {s | W (c₁ * s) < W (c₂ * s)} + (1 / 2 : ℝ) * μ.real {s | W (c₁ * s) = W (c₂ * s)}
/-- Unfolding lemma for `scaleCondGPN`. -/
theorem scaleCondGPN_def (μ : Measure ℝ) (W : ℝ → ℝ) (c₁ c₂ : ℝ) : scaleCondGPN μ W c₁ c₂ =
    μ.real {s | W (c₁ * s) < W (c₂ * s)} + (1 / 2 : ℝ) * μ.real {s | W (c₁ * s) = W (c₂ * s)} :=
  by rfl
/-- `scaleCondGPN` is nonnegative. -/
theorem scaleCondGPN_nonneg (μ : Measure ℝ) (W : ℝ → ℝ) (c₁ c₂ : ℝ) :
    0 ≤ scaleCondGPN μ W c₁ c₂ := by rw [scaleCondGPN_def]; positivity
/-- Comparing a scalar multiplier to itself gives `scaleCondGPN = 1 / 2` on a probability
measure. -/
@[simp] theorem scaleCondGPN_self (μ : Measure ℝ) [IsProbabilityMeasure μ] (W : ℝ → ℝ) (c : ℝ) :
    scaleCondGPN μ W c c = 1 / 2 := by simp [scaleCondGPN_def]

private lemma scaleCondGPN_eq_div (μ : Measure ℝ) (W : ℝ → ℝ) (c₁ c₂ : ℝ) :
    scaleCondGPN μ W c₁ c₂ = μ.real {y | W (y / c₁⁻¹) < W (y / c₂⁻¹)} +
      (1 / 2 : ℝ) * μ.real {y | W (y / c₁⁻¹) = W (y / c₂⁻¹)} := by
  simp [scaleCondGPN_def, div_inv_eq_mul, mul_comm]

/-- Bridge from Lemma 4.1 (non-strict form) to `scaleCondGPN`. -/
theorem half_le_scaleCondGPN {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ_pos : μ (Iic 0) = 0) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {c₁ c₂ : ℝ}
    (hc : (0 < c₂⁻¹ ∧ c₂⁻¹ < c₁⁻¹ ∧ c₁⁻¹ ≤ μ.quantile (1 / 2)) ∨
      (μ.quantile (1 / 2) ≤ c₁⁻¹ ∧ c₁⁻¹ < c₂⁻¹)) : (1 / 2 : ℝ) ≤ scaleCondGPN μ W c₁ c₂ := by
  rw [scaleCondGPN_eq_div]; exact half_le_genPitmanNearness_scale_const hμ_pos hW hc

/-- Bridge from Lemma 4.1 (strict form) to `scaleCondGPN`. -/
theorem half_lt_scaleCondGPN {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ_pos : μ (Iic 0) = 0) (hmed : HasStrictMedianNeighborhood μ (μ.quantile (1 / 2)))
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {c₁ c₂ : ℝ}
    (hc : (0 < c₂⁻¹ ∧ c₂⁻¹ < c₁⁻¹ ∧ c₁⁻¹ ≤ μ.quantile (1 / 2)) ∨
      (μ.quantile (1 / 2) ≤ c₁⁻¹ ∧ c₁⁻¹ < c₂⁻¹))
    (hcont : ContinuousAt W 1 ∨ c₁⁻¹ ≠ μ.quantile (1 / 2)) :
    (1 / 2 : ℝ) < scaleCondGPN μ W c₁ c₂ := by
  rw [scaleCondGPN_eq_div]; exact half_lt_genPitmanNearness_scale_const hμ_pos hmed hW hc hcont

private def scaleWpos (W : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then W x else 0

private lemma measurable_scaleWpos {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) :
    Measurable (scaleWpos W) := by
  classical
  rw [show scaleWpos W = fun x ↦ (if _ : x ∈ Ioo (0 : ℝ) 1 then W x else 0) +
      (if _ : x ∈ Ioi (1 : ℝ) then W x else 0) by
    ext x; simp only [scaleWpos, mem_Ioo, mem_Ioi]
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [not_lt.2 h.le, (lt_trans h zero_lt_one).not_gt]
    · simp
    · rcases lt_trichotomy x 1 with h' | rfl | h' <;> simp [*, hW.one_eq, lt_asymm]]
  exact ((Antitone.measurable (α := ℝ) fun (a b : Ioo (0 : ℝ) 1) hab ↦
      hW.strictAntiOn_Ioo.antitoneOn a.2 b.2 hab).dite measurable_const measurableSet_Ioo).add
    ((Monotone.measurable (α := ℝ) fun (a b : Ioi (1 : ℝ)) hab ↦
      hW.strictMonoOn_Ioi.monotoneOn a.2 b.2 hab).dite measurable_const measurableSet_Ioi)

private def scaleGpnKern (W ξ ψ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ({p : ℝ × ℝ | scaleWpos W (ξ p.2 * p.1) < scaleWpos W (ψ p.2 * p.1)}).indicator
      (fun _ ↦ (1 : ℝ)) (s, t) + (1 / 2 : ℝ) *
    ({p : ℝ × ℝ | scaleWpos W (ξ p.2 * p.1) = scaleWpos W (ψ p.2 * p.1)}).indicator
      (fun _ ↦ (1 : ℝ)) (s, t)

private lemma measurable_scaleGpnKern {W ξ ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    (hξ : Measurable ξ) (hψ : Measurable ψ) :
    Measurable (Function.uncurry (scaleGpnKern W ξ ψ)) := by
  have hWp := measurable_scaleWpos hW
  have hf1 := hWp.comp ((hξ.comp measurable_snd).mul measurable_fst)
  have hf2 := hWp.comp ((hψ.comp measurable_snd).mul measurable_fst)
  exact (measurable_const.indicator (measurableSet_lt hf1 hf2)).add
    ((measurable_const.indicator (measurableSet_eq_fun hf1 hf2)).const_mul (1 / 2))

private lemma scaleGpnKern_nonneg_le_one (W ξ ψ : ℝ → ℝ) (s t : ℝ) :
    0 ≤ scaleGpnKern W ξ ψ s t ∧ scaleGpnKern W ξ ψ s t ≤ 1 := by
  simp only [scaleGpnKern, indicator_apply, mem_ofPred_eq]; split_ifs with h1 h2
  · exact absurd h2 (ne_of_lt h1)
  all_goals constructor <;> norm_num

private lemma gpn_eq_integral_scaleGpnKern {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {W ξ ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ)
    (hψ : Measurable ψ) {c d : α → ℝ} (hc_meas : Measurable c) (hd_meas : Measurable d)
    (hpos : ∀ᵐ x ∂μ, 0 < c x ∧ 0 < d x) :
    μ.real {x | W (ξ (d x) * c x) < W (ψ (d x) * c x)} +
        (1 / 2 : ℝ) * μ.real {x | W (ξ (d x) * c x) = W (ψ (d x) * c x)} =
      ∫ x, scaleGpnKern W ξ ψ (c x) (d x) ∂μ := by
  have hWp := measurable_scaleWpos hW
  have hf1 := hWp.comp ((hξ.comp hd_meas).mul hc_meas)
  have hf2 := hWp.comp ((hψ.comp hd_meas).mul hc_meas)
  let sLt := {x | scaleWpos W (ξ (d x) * c x) < scaleWpos W (ψ (d x) * c x)}
  let sEq := {x | scaleWpos W (ξ (d x) * c x) = scaleWpos W (ψ (d x) * c x)}
  have hsLt : MeasurableSet sLt := measurableSet_lt hf1 hf2
  have hsEq : MeasurableSet sEq := measurableSet_eq_fun hf1 hf2
  have hae1 : {x | W (ξ (d x) * c x) < W (ψ (d x) * c x)} =ᵐ[μ] sLt := hpos.mono fun x ⟨hc, hd⟩ ↦ by
    dsimp [sLt, scaleWpos]; simp [mul_pos (hξ_pos _ hd) hc, mul_pos (hψ_pos _ hd) hc]
  have hae2 : {x | W (ξ (d x) * c x) = W (ψ (d x) * c x)} =ᵐ[μ] sEq := hpos.mono fun x ⟨hc, hd⟩ ↦ by
    dsimp [sEq, scaleWpos]; simp [mul_pos (hξ_pos _ hd) hc, mul_pos (hψ_pos _ hd) hc]
  rw [measureReal_congr hae1, measureReal_congr hae2, ← integral_indicator_one hsLt,
    ← integral_indicator_one hsEq, ← integral_const_mul, show (1 : α → ℝ) = fun _ ↦ 1 from rfl,
    ← integral_add ((integrable_const (1 : ℝ)).indicator hsLt)
      (((integrable_const (1 : ℝ)).indicator hsEq).const_mul (1 / 2))]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only [scaleGpnKern, sLt, sEq]; simp only [indicator_apply, mem_ofPred_eq])

private lemma scaleCondGPN_mul_diff_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} {W ξ ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hξ_pos : ∀ t > 0, 0 < ξ t)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ)
    {pdf : ℝ → ℝ → ℝ} (hpdf_meas : ∀ t, Measurable (pdf t)) (hpdf_nn : ∀ t s, 0 ≤ pdf t s)
    (hpdf_zero : ∀ t s, s ≤ 0 → pdf t s = 0)
    (hpdf_prob : ∀ t, 0 < scaleDiffPDF f lam t →
      IsProbabilityMeasure (volume.withDensity fun s ↦ ENNReal.ofReal (pdf t s)))
    {t : ℝ} (ht : 0 < t) :
    scaleCondGPN (volume.withDensity fun s ↦ ENNReal.ofReal (pdf t s)) W (ξ t) (ψ t) *
        scaleDiffPDF f lam t =
      (∫ s in Ioi (0 : ℝ), scaleGpnKern W ξ ψ s t * pdf t s) * scaleDiffPDF f lam t := by
  by_cases hdiff : 0 < scaleDiffPDF f lam t
  · have := hpdf_prob t hdiff
    let μt := volume.withDensity fun s ↦ ENNReal.ofReal (pdf t s)
    have hpos : ∀ᵐ s ∂μt, 0 < s ∧ 0 < t := Eventually.and (by
      rw [ae_iff, show {a : ℝ | ¬0 < a} = Iic 0 from by ext a; simp [not_lt]]
      exact withDensity_Iic_zero_of_eq_zero (hpdf_zero t)) (ae_of_all _ fun _ ↦ ht)
    rw [scaleCondGPN_def, gpn_eq_integral_scaleGpnKern μt hW hξ_pos hψ_pos hξ hψ
        (c := fun s ↦ s) (d := fun _ ↦ t) measurable_id measurable_const hpos,
      TauCeti.Probability.integral_withDensity_ofReal (hpdf_meas t).aemeasurable
        (ae_of_all _ (hpdf_nn t)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun s hs ↦ by
        simp [smul_eq_mul, hpdf_zero t s (not_lt.1 hs)]]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
  · simp [le_antisymm (not_lt.1 hdiff) (scaleDiffPDF_nonneg hf.nonneg _ _)]

private lemma scaleCondGPN1_mul_diff_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} {W ξ ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hξ_pos : ∀ t > 0, 0 < ξ t)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) {t : ℝ} (ht : 0 < t) :
    scaleCondGPN (scaleCondMeasure1 f lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t =
      (∫ s in Ioi (0 : ℝ), scaleGpnKern W ξ ψ s t * scaleCondPDF1 f lam t s) *
        scaleDiffPDF f lam t :=
  scaleCondMeasure1_def f lam t ▸ scaleCondGPN_mul_diff_eq hf hW hξ_pos hψ_pos hξ hψ
    (fun t ↦ measurable_scaleCondPDF1 hf.measurable _ t) (scaleCondPDF1_nonneg hf.nonneg _)
    (fun _ _ hs ↦ by simp [scaleCondPDF1_def, not_lt.2 hs])
    (fun _ ht ↦ isProbabilityMeasure_scaleCondMeasure1 hf.nonneg ht) ht

private lemma scaleCondGPN2_mul_diff_eq {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} {W ξ ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hξ_pos : ∀ t > 0, 0 < ξ t)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) {t : ℝ} (ht : 0 < t) :
    scaleCondGPN (scaleCondMeasure2 f lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t =
      (∫ s in Ioi (0 : ℝ), scaleGpnKern W ξ ψ s t * scaleCondPDF2 f lam t s) *
        scaleDiffPDF f lam t :=
  scaleCondMeasure2_def f lam t ▸ scaleCondGPN_mul_diff_eq hf hW hξ_pos hψ_pos hξ hψ
    (fun t ↦ measurable_scaleCondPDF2 hf.measurable _ t) (scaleCondPDF2_nonneg hf.nonneg _)
    (fun _ _ hs ↦ by simp [scaleCondPDF2_def, not_lt.2 hs])
    (fun _ ht ↦ isProbabilityMeasure_scaleCondMeasure2 hf.nonneg ht) ht

/-- Integrability of `scaleCondGPN (scaleCondMeasure1 f lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t`
on `(0, ∞)`. -/
theorem integrableOn_scaleCondGPN_mul_scaleDiffPDF1 {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} (hlam : 0 < lam) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {ξ ψ : ℝ → ℝ}
    (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ_meas : Measurable ξ)
    (hψ_meas : Measurable ψ) : IntegrableOn (fun t ↦ scaleCondGPN
      (scaleCondMeasure1 f lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t) (Ioi (0 : ℝ)) :=
  (disintegrate_num_aux (measurable_scaleNum1 hf.measurable _) (integrableOn_scaleNum1 hf hlam)
    (fun _ hp ↦ mul_nonneg (div_nonneg hp.1.le hlam.le) (hf.nonneg _))
    (fun _ ht ↦ (scaleDiffPDF_of_pos ht hlam).symm)
    (fun _ ht _ hs ↦ scaleCondPDF1_of_pos hs ht hlam) (measurable_scaleGpnKern hW hξ_meas hψ_meas)
    (fun s t ↦ (scaleGpnKern_nonneg_le_one W ξ ψ s t).1)
    ⟨1, fun s t ↦ (scaleGpnKern_nonneg_le_one W ξ ψ s t).2⟩).1.congr_fun
      (fun _ ht ↦ (scaleCondGPN1_mul_diff_eq hf hW hξ_pos hψ_pos hξ_meas hψ_meas ht).symm)
      measurableSet_Ioi

/-- Integrability of `scaleCondGPN (scaleCondMeasure2 f lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t`
on `(0, ∞)`. -/
theorem integrableOn_scaleCondGPN_mul_scaleDiffPDF2 {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {lam : ℝ} (hlam : 0 < lam) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {ξ ψ : ℝ → ℝ}
    (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ_meas : Measurable ξ)
    (hψ_meas : Measurable ψ) : IntegrableOn (fun t ↦ scaleCondGPN
      (scaleCondMeasure2 f lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t) (Ioi (0 : ℝ)) :=
  (disintegrate_num_aux (measurable_scaleNum2 hf.measurable _) (integrableOn_scaleNum2 hf hlam)
    (fun _ hp ↦ mul_nonneg (div_nonneg (mul_nonneg hlam.le hp.1.le) (sq_nonneg _)) (hf.nonneg _))
    (fun _ ht ↦ integral_snd_change_eq_scaleDiffPDF f hlam ht)
    (fun _ ht _ hs ↦ scaleCondPDF2_of_pos hs ht hlam) (measurable_scaleGpnKern hW hξ_meas hψ_meas)
    (fun s t ↦ (scaleGpnKern_nonneg_le_one W ξ ψ s t).1)
    ⟨1, fun s t ↦ (scaleGpnKern_nonneg_le_one W ξ ψ s t).2⟩).1.congr_fun
      (fun _ ht ↦ (scaleCondGPN2_mul_diff_eq hf hW hξ_pos hψ_pos hξ_meas hψ_meas ht).symm)
      measurableSet_Ioi

/-- **GPN integral formula for `θ₁`** (`Paper4.tex`, Section 4.1): under a bivariate scale density
`f` with `0 < θ₁, θ₂`, the generalized Pitman nearness of `δ_ξ(X) = ξ(D) X₁` relative to
`δ_ψ(X) = ψ(D) X₁` integrates `scaleCondGPN (scaleCondMeasure1 f (θ₂/θ₁) t) W (ξ t) (ψ t)`
against `scaleDiffPDF f (θ₂/θ₁) t` over `t ∈ (0, ∞)`. -/
theorem genPitmanNearness_scale_first_eq_integral {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {ξ ψ : ℝ → ℝ}
    (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ_meas : Measurable ξ)
    (hψ_meas : Measurable ψ) {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    genPitmanNearness (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1))
        (fun p ↦ ξ (p.2 / p.1) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) θ =
      ∫ t in Ioi (0 : ℝ), scaleCondGPN (scaleCondMeasure1 f (θ.2 / θ.1) t) W (ξ t) (ψ t) *
        scaleDiffPDF f (θ.2 / θ.1) t := by
  have := isProbabilityMeasure_bivariateScaleMeasure hf hθ
  have hk := scaleGpnKern_nonneg_le_one W ξ ψ
  rw [genPitmanNearness_def]; simp_rw [mul_div_assoc]
  rw [gpn_eq_integral_scaleGpnKern (bivariateScaleMeasure f θ) hW hξ_pos hψ_pos hξ_meas hψ_meas
      (c := fun p ↦ p.1 / θ.1) (d := fun p ↦ p.2 / p.1) (measurable_fst.div_const θ.1)
      (measurable_snd.div measurable_fst) ((ae_mem_pos_quadrant_bivariateScaleMeasure hf hθ).mono
        fun _ hp ↦ ⟨div_pos hp.1 hθ.1, div_pos hp.2 hp.1⟩),
    integral_bivariateScale_fst_ratio hf hθ (measurable_scaleGpnKern hW hξ_meas hψ_meas)
      (fun s t ↦ (hk s t).1) ⟨1, fun s t ↦ (hk s t).2⟩]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
    (scaleCondGPN1_mul_diff_eq hf hW hξ_pos hψ_pos hξ_meas hψ_meas ht).symm

/-- **GPN integral formula for `θ₂`** (`Paper4.tex`, Section 4.2): under a bivariate scale density
`f` with `0 < θ₁, θ₂`, the generalized Pitman nearness of `δ_ξ(X) = ξ(D) X₂` relative to
`δ_ψ(X) = ψ(D) X₂` integrates `scaleCondGPN (scaleCondMeasure2 f (θ₂/θ₁) t) W (ξ t) (ψ t)`
against `scaleDiffPDF f (θ₂/θ₁) t` over `t ∈ (0, ∞)`. -/
theorem genPitmanNearness_scale_second_eq_integral {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {ξ ψ : ℝ → ℝ}
    (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ_meas : Measurable ξ)
    (hψ_meas : Measurable ψ) {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    genPitmanNearness (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2))
        (fun p ↦ ξ (p.2 / p.1) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) θ =
      ∫ t in Ioi (0 : ℝ), scaleCondGPN (scaleCondMeasure2 f (θ.2 / θ.1) t) W (ξ t) (ψ t) *
        scaleDiffPDF f (θ.2 / θ.1) t := by
  have := isProbabilityMeasure_bivariateScaleMeasure hf hθ
  have hk := scaleGpnKern_nonneg_le_one W ξ ψ
  rw [genPitmanNearness_def]; simp_rw [mul_div_assoc]
  rw [gpn_eq_integral_scaleGpnKern (bivariateScaleMeasure f θ) hW hξ_pos hψ_pos hξ_meas hψ_meas
      (c := fun p ↦ p.2 / θ.2) (d := fun p ↦ p.2 / p.1) (measurable_snd.div_const θ.2)
      (measurable_snd.div measurable_fst) ((ae_mem_pos_quadrant_bivariateScaleMeasure hf hθ).mono
        fun _ hp ↦ ⟨div_pos hp.2 hθ.2, div_pos hp.2 hp.1⟩),
    integral_bivariateScale_snd_ratio hf hθ (measurable_scaleGpnKern hW hξ_meas hψ_meas)
      (fun s t ↦ (hk s t).1) ⟨1, fun s t ↦ (hk s t).2⟩]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
    (scaleCondGPN2_mul_diff_eq hf hW hξ_pos hψ_pos hξ_meas hψ_meas ht).symm

end DisintegrationAndGPN

end Papers.arxiv_2209_10803

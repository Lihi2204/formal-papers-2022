module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.SmallN

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.Quantization.VoronoiCVT
import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
import Papers.arxiv_2207_14152.VoronoiConditions
import TauCeti.Probability.Density

/-!
# Optimal 4-Means and 5-Means for `p = 1/2`

This module formalizes Propositions 3.4 and 3.5 of
`arXiv:2207.14152v2` for the symmetric overlap uniform mixture `overlapUniformMeasure (1 / 2)`,
proving unconditional optimality and uniqueness without assuming reflection symmetry from
Remark 3.1.

## Main declarations

- `optimalFourCodebook`, `optimalFourCodebook_def`, `optimalFourCodebook_card`,
  `optimalFourCodebook_approx`, `prop3_four_means`: Proposition 3.4,
  unconditional $4$-means optimality and uniqueness with $V_4 = (19 - 12\sqrt{2}) / 192$.
- `optimalFiveCodebook`, `optimalFiveCodebook_def`, `optimalFiveCodebook_card`,
  `optimalFiveCodebook_approx`, `prop4_five_means`: Proposition 3.5,
  unconditional $5$-means optimality and uniqueness with $V_5 = (109 - 30\sqrt{5}) / 5808$.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Proposition 3.4 (lines 507–509): `optimalFourCodebook`, `prop3_four_means`.
  - Proposition 3.5 (lines 558–560): `optimalFiveCodebook`, `prop4_five_means`.

## Formalization Notes

- Propositions 3.4 and 3.5 invoke Remark 3.1 to assume reflection symmetry about $3 / 4$; here both
  are proved unconditionally without assuming symmetry.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Cumulative Mass, First Moment, and 1D Voronoi Helpers -/

private noncomputable def cdfHalf (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t / 2 else if t ≤ 1 then t - 1 / 4 else t / 2 + 1 / 4

private noncomputable def momHalf (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t ^ 2 / 4 else if t ≤ 1 then t ^ 2 / 2 - 1 / 16 else t ^ 2 / 4 + 3 / 16

private lemma cdfHalf_le_half {t : ℝ} (h : t ≤ 1 / 2) : cdfHalf t = t / 2 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma cdfHalf_mid {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) : cdfHalf t = t - 1 / 4 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma cdfHalf_ge_one {t : ℝ} (h : 1 ≤ t) : cdfHalf t = t / 2 + 1 / 4 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma momHalf_le_half {t : ℝ} (h : t ≤ 1 / 2) : momHalf t = t ^ 2 / 4 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma momHalf_mid {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) :
    momHalf t = t ^ 2 / 2 - 1 / 16 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma momHalf_ge_one {t : ℝ} (h : 1 ≤ t) : momHalf t = t ^ 2 / 4 + 3 / 16 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma setIntegral_Iic_overlapUniformHalf_continuous {g : ℝ → ℝ} (hg : Continuous g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 3 / 2) :
    ∫ x in Iic t, g x ∂(overlapUniformMeasure (1 / 2)) =
      if t ≤ 1 / 2 then (1 / 2) * ∫ x in (0 : ℝ)..t, g x
      else if t ≤ 1 then (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), g x) + ∫ x in (1 / 2 : ℝ)..t, g x
      else (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), g x) + (∫ x in (1 / 2 : ℝ)..1, g x) +
        (1 / 2) * ∫ x in (1 : ℝ)..t, g x := by
  have hwd : ∫ x in Iic t, g x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Iic t, overlapUniformDensity (1 / 2) x * g x := by
    rw [overlapUniformMeasure_def, ← integral_indicator measurableSet_Iic,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_overlapUniformDensity (1 / 2)).aemeasurable
        (Filter.Eventually.of_forall (overlapUniformDensity_nonneg (by norm_num) (by norm_num))),
      ← integral_indicator measurableSet_Iic]
    congr 1; ext x; by_cases hx : x ∈ Iic t <;> simp [hx, smul_eq_mul]
  rw [hwd]
  have hint_all : Integrable (fun x ↦ overlapUniformDensity (1 / 2) x * g x) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 3 / 2).exists_bound_of_continuousOn
      hg.continuousOn
    refine ((integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ M) (Icc 0 (3 / 2)) volume)
      |>.integrable_indicator measurableSet_Icc).mono'
      ((measurable_overlapUniformDensity (1 / 2)).mul hg.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (0 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      have hd : |overlapUniformDensity (1 / 2) x| ≤ 1 := by
        rw [abs_of_nonneg (overlapUniformDensity_nonneg (by norm_num) (by norm_num) x),
          overlapUniformDensity_def]
        split_ifs <;> norm_num
      exact (mul_le_mul hd (by simpa [Real.norm_eq_abs] using hM x hx) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M)
    · rw [Set.indicator_of_notMem hx, overlapUniformDensity_def]
      have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
      have h2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      have h3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
      simp only [h1, h2, h3, ↓reduceIte, zero_mul, norm_zero, le_refl]
  have hIic0 : ∫ x in Iic (0 : ℝ), overlapUniformDensity (1 / 2) x * g x = 0 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxlt : x < 0 := hx
    have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.1]
    have h2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h.1]
    have h3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ by linarith [h.1]
    simp only [overlapUniformDensity_def, h1, h2, h3, ↓reduceIte, zero_mul]
  rw [← Iic_union_Ioc_eq_Iic ht0, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hint_all.integrableOn hint_all.integrableOn, hIic0, zero_add]
  have hseg1 : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 →
      ∫ x in Ioc (0 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        (1 / 2) * ∫ x in (0 : ℝ)..u, g x := by
    intro u hu0 hu12
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) (fun x ↦ (1 / 2) * g x)
        (Ioc (0 : ℝ) u) := fun x hx ↦ by
      have hx1 : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.trans hu12⟩
      simp only [overlapUniformDensity_def, hx1, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, integral_const_mul,
      ← intervalIntegral.integral_of_le hu0]
  have hseg2 : ∀ {u : ℝ}, 1 / 2 ≤ u → u ≤ 1 →
      ∫ x in Ioc (1 / 2 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        ∫ x in (1 / 2 : ℝ)..u, g x := by
    intro u hu12 hu1
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) g (Ioc (1 / 2 : ℝ) u) :=
      fun x hx ↦ by
        have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 hx.1
        have hx2 : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.trans hu1⟩
        simp only [overlapUniformDensity_def, hx1, hx2, ↓reduceIte, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le hu12]
  have hseg3 : ∀ {u : ℝ}, 1 ≤ u → u ≤ 3 / 2 →
      ∫ x in Ioc (1 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        (1 / 2) * ∫ x in (1 : ℝ)..u, g x := by
    intro u hu1 hu32
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) (fun x ↦ (1 / 2) * g x)
        (Ioc (1 : ℝ) u) := fun x hx ↦ by
      have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2, hx.1]
      have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr h.2 hx.1
      have hx3 : x ∈ Ioc (1 : ℝ) (3 / 2) := ⟨hx.1, hx.2.trans hu32⟩
      simp only [overlapUniformDensity_def, hx1, hx2, hx3, ↓reduceIte]; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioc hc, integral_const_mul,
      ← intervalIntegral.integral_of_le hu1]
  split_ifs with h1 h2
  · exact hseg1 ht0 h1
  · have ht12 : (1 / 2 : ℝ) ≤ t := (not_le.mp h1).le
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) ht12,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn,
      hseg1 (by norm_num) le_rfl, hseg2 ht12 h2]
  · have ht1 : (1 : ℝ) ≤ t := (not_le.mp h2).le
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1) ht1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn,
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn,
      hseg1 (by norm_num) le_rfl, hseg2 (by norm_num) le_rfl, hseg3 ht1 ht32]

private lemma overlapUniformHalf_real_Iic {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 3 / 2) :
    (overlapUniformMeasure (1 / 2)).real (Iic t) = cdfHalf t := by
  have h := setIntegral_Iic_overlapUniformHalf_continuous (g := fun _ : ℝ ↦ (1 : ℝ))
    continuous_const ht0 ht32
  simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
    sub_zero] at h
  rw [h]; unfold cdfHalf; split_ifs <;> ring

private lemma setIntegral_Iic_overlapUniformHalf {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 3 / 2) :
    ∫ x in Iic t, x ∂(overlapUniformMeasure (1 / 2)) = momHalf t := by
  have h := setIntegral_Iic_overlapUniformHalf_continuous (g := id) continuous_id' ht0 ht32
  have hint_id : ∀ a b : ℝ, ∫ x in a..b, (x : ℝ) = (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    have hp := integral_pow (a := a) (b := b) (n := 1)
    simp only [pow_one, Nat.cast_one] at hp
    linarith
  simp only [id_eq] at h
  simp_rw [hint_id] at h
  rw [h]; unfold momHalf; split_ifs <;> ring

private lemma overlapUniformHalf_real_Icc {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv32 : v ≤ 3 / 2) :
    (overlapUniformMeasure (1 / 2)).real (Icc u v) = cdfHalf v - cdfHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hcongr : (overlapUniformMeasure (1 / 2)).real (Icc u v) =
      (overlapUniformMeasure (1 / 2)).real (Ioc u v) :=
    measureReal_congr Ioc_ae_eq_Icc.symm
  have hadd : (overlapUniformMeasure (1 / 2)).real (Iic v) =
      (overlapUniformMeasure (1 / 2)).real (Iic u) +
        (overlapUniformMeasure (1 / 2)).real (Ioc u v) := by
    rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic huv]
  rw [overlapUniformHalf_real_Iic (hu0.trans huv) hv32,
    overlapUniformHalf_real_Iic hu0 (huv.trans hv32)] at hadd
  linarith

private lemma setIntegral_Icc_overlapUniformHalf {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv32 : v ≤ 3 / 2) :
    ∫ x in Icc u v, x ∂(overlapUniformMeasure (1 / 2)) = momHalf v - momHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hint : Integrable (fun x : ℝ ↦ x) (overlapUniformMeasure (1 / 2)) :=
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).integrable
      one_le_two
  have hcongr : ∫ x in Icc u v, x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Ioc u v, x ∂(overlapUniformMeasure (1 / 2)) :=
    setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hadd : ∫ x in Iic v, x ∂(overlapUniformMeasure (1 / 2)) =
      (∫ x in Iic u, x ∂(overlapUniformMeasure (1 / 2))) +
        ∫ x in Ioc u v, x ∂(overlapUniformMeasure (1 / 2)) := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn, Iic_union_Ioc_eq_Iic huv]
  rw [setIntegral_Iic_overlapUniformHalf (hu0.trans huv) hv32,
    setIntegral_Iic_overlapUniformHalf hu0 (huv.trans hv32)] at hadd
  linarith

private lemma overlapUniformHalf_real_Ici {u : ℝ} (hu0 : 0 ≤ u) (hu32 : u ≤ 3 / 2) :
    (overlapUniformMeasure (1 / 2)).real (Ici u) = 1 - cdfHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hcongr : (overlapUniformMeasure (1 / 2)).real (Ici u) =
      (overlapUniformMeasure (1 / 2)).real (Ioi u) :=
    measureReal_congr Ioi_ae_eq_Ici.symm
  have hadd : (overlapUniformMeasure (1 / 2)).real (Iic u) +
      (overlapUniformMeasure (1 / 2)).real (Ioi u) = 1 := by
    rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
      Measure.real, measure_univ, ENNReal.toReal_one]
  rw [overlapUniformHalf_real_Iic hu0 hu32] at hadd
  linarith

private lemma setIntegral_Ici_overlapUniformHalf {u : ℝ} (hu0 : 0 ≤ u) (hu32 : u ≤ 3 / 2) :
    ∫ x in Ici u, x ∂(overlapUniformMeasure (1 / 2)) = 3 / 4 - momHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hint : Integrable (fun x : ℝ ↦ x) (overlapUniformMeasure (1 / 2)) :=
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).integrable
      one_le_two
  have hcongr : ∫ x in Ici u, x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Ioi u, x ∂(overlapUniformMeasure (1 / 2)) :=
    setIntegral_congr_set Ioi_ae_eq_Ici.symm
  have hadd : (∫ x in Iic u, x ∂(overlapUniformMeasure (1 / 2))) +
      (∫ x in Ioi u, x ∂(overlapUniformMeasure (1 / 2))) = 3 / 4 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ,
      overlapUniformMeasure_expectation (by norm_num) (by norm_num)]
    norm_num
  rw [setIntegral_Iic_overlapUniformHalf hu0 hu32] at hadd
  linarith

private lemma isSymmetricCodebook_of_forall_reflect {α : Finset ℝ}
    (h : ∀ a ∈ α, 3 / 2 - a ∈ α) : IsSymmetricCodebook α := by
  rw [isSymmetricCodebook_iff]
  ext y
  simp only [Finset.mem_image]
  exact ⟨fun ⟨a, ha, hya⟩ ↦ hya ▸ h a ha, fun hy ↦ ⟨3 / 2 - y, h y hy, by ring⟩⟩

private lemma isOptimalQuantizer_reflect {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α) :
    IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) (α.image fun x : ℝ ↦ 3 / 2 - x) := by
  have hcard : (α.image fun x : ℝ ↦ 3 / 2 - x).card = α.card :=
    Finset.card_image_of_injective α fun _ _ h ↦ by linarith
  exact isOptimalNMeans_iff_distortionError_eq_quantizationError.mpr
    ⟨hopt.nonempty.image _, hcard ▸ hopt.card_le,
      (distortionError_reflect_overlapUniform α).trans hopt.distortionError_eq_quantizationError⟩

private lemma optimal_centroid_mul_eq {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α) {a : ℝ} (ha : a ∈ α) :
    a * (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a) =
      ∫ x in Metric.voronoiCell (α : Set ℝ) a, x ∂(overlapUniformMeasure (1 / 2)) := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hsupp := support_overlapUniformMeasure_infinite (1 / 2)
  have hcent := optimal_quantizer_centroid_of_inner hP2 hsupp hopt ha
  have hpos : 0 < overlapUniformMeasure (1 / 2) (Metric.voronoiCell (α : Set ℝ) a) := by
    rw [← voronoiRegion_eq_voronoiCell]
    exact hopt.measure_voronoiRegion_pos hP2.norm.integrable_sq
      (by rw [hsupp.encard_eq]; exact le_top) ha
  have hm_pos : 0 < (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hcent
  change a = ((overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a))⁻¹ *
    ∫ x in Metric.voronoiCell (α : Set ℝ) a, x ∂(overlapUniformMeasure (1 / 2)) at hcent
  nth_rw 1 [hcent]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]

private lemma card_eq_of_isOptimalQuantizer_half {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α) : α.card = n := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  exact hopt.card_eq_of_infinite_support
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).norm.integrable_sq
    (support_overlapUniformMeasure_infinite (1 / 2))

private lemma intervalIntegral_minSqDist_of_midpoints {α : Finset ℝ} {a u v : ℝ}
    (ha : a ∈ α) (huv : u ≤ v)
    (hmid : ∀ b ∈ α, (b < a → (a + b) / 2 ≤ u) ∧ (a < b → v ≤ (a + b) / 2)) :
    ∫ x in u..v, minSqDist α x = (v - u) ^ 3 / 12 + (v - u) * (a - (u + v) / 2) ^ 2 := by
  rw [intervalIntegral.integral_of_le huv, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : EqOn (minSqDist α) (fun x : ℝ ↦ (x - a) ^ 2) (Ioo u v) := by
    intro x hx
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le ha x
    · rw [minSqDist_of_nonempty ⟨a, ha⟩, Finset.le_min'_iff]
      intro w hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      rw [Real.norm_eq_abs, sq_abs]
      rcases lt_trichotomy b a with hlt | rfl | hgt
      · have h1 := (hmid b hb).1 hlt; nlinarith [hx.1]
      · exact le_rfl
      · have h2 := (hmid b hb).2 hgt; nlinarith [hx.2]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← intervalIntegral.integral_of_le huv,
    intervalIntegral_sub_sq_eq]

private lemma intervalIntegral_split_minSqDist (α : Finset ℝ) (a b c : ℝ) :
    ∫ x in a..c, minSqDist α x =
      (∫ x in a..b, minSqDist α x) + ∫ x in b..c, minSqDist α x :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_minSqDist α).intervalIntegrable _ _)
    ((continuous_minSqDist α).intervalIntegrable _ _)).symm

private lemma abs_sub_le_iff_le_mid {a b x : ℝ} (hab : a < b) :
    |x - a| ≤ |x - b| ↔ x ≤ (a + b) / 2 := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

private lemma abs_sub_le_iff_mid_le {a b x : ℝ} (hab : a < b) :
    |x - b| ≤ |x - a| ↔ (a + b) / 2 ≤ x := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

private lemma voronoiCell_orderEmbOfFin_zero {α : Finset ℝ} {n : ℕ} (hcard : α.card = n)
    (hn : 2 ≤ n) :
    Metric.voronoiCell (α : Set ℝ) ((α.orderEmbOfFin hcard) ⟨0, by omega⟩) =
      Iic (((α.orderEmbOfFin hcard) ⟨0, by omega⟩ +
        (α.orderEmbOfFin hcard) ⟨1, by omega⟩) / 2) := by
  let c := α.orderEmbOfFin hcard
  ext x
  simp only [Metric.mem_voronoiCell_iff, Real.dist_eq, mem_Iic]
  constructor
  · intro h
    exact (abs_sub_le_iff_le_mid (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mp
      (h (c ⟨1, by omega⟩) (Finset.orderEmbOfFin_mem α hcard ⟨1, by omega⟩))
  · intro hx b hb
    have hbr : b ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hb
    obtain ⟨i, rfl⟩ := hbr
    by_cases hi0 : i.1 = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq]
    · have h1le : c ⟨1, by omega⟩ ≤ c i := c.monotone (Fin.mk_le_mk.mpr (by omega))
      have h0lt : c ⟨0, by omega⟩ < c i := c.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact (abs_sub_le_iff_le_mid h0lt).mpr (by linarith)

private lemma voronoiCell_orderEmbOfFin_mid {α : Finset ℝ} {n j : ℕ} (hcard : α.card = n)
    (hj0 : 0 < j) (hj1 : j + 1 < n) :
    Metric.voronoiCell (α : Set ℝ) ((α.orderEmbOfFin hcard) ⟨j, by omega⟩) =
      Icc (((α.orderEmbOfFin hcard) ⟨j - 1, by omega⟩ +
          (α.orderEmbOfFin hcard) ⟨j, by omega⟩) / 2)
        (((α.orderEmbOfFin hcard) ⟨j, by omega⟩ +
          (α.orderEmbOfFin hcard) ⟨j + 1, by omega⟩) / 2) := by
  let c := α.orderEmbOfFin hcard
  ext x
  simp only [Metric.mem_voronoiCell_iff, Real.dist_eq, mem_Icc]
  constructor
  · intro h
    refine ⟨(abs_sub_le_iff_mid_le (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mp
      (h (c ⟨j - 1, by omega⟩) (Finset.orderEmbOfFin_mem α hcard ⟨j - 1, by omega⟩)),
      (abs_sub_le_iff_le_mid (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mp
        (h (c ⟨j + 1, by omega⟩) (Finset.orderEmbOfFin_mem α hcard ⟨j + 1, by omega⟩))⟩
  · rintro ⟨hx1, hx2⟩ b hb
    have hbr : b ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hb
    obtain ⟨i, rfl⟩ := hbr
    rcases lt_trichotomy i.1 j with hlt | heq | hgt
    · have hle : c i ≤ c ⟨j - 1, by omega⟩ := c.monotone (Fin.mk_le_mk.mpr (by omega))
      have hlt' : c i < c ⟨j, by omega⟩ := c.strictMono (Fin.mk_lt_mk.mpr hlt)
      exact (abs_sub_le_iff_mid_le hlt').mpr (by linarith)
    · have hieq : i = ⟨j, by omega⟩ := Fin.ext heq
      rw [hieq]
    · have hge : c ⟨j + 1, by omega⟩ ≤ c i := c.monotone (Fin.mk_le_mk.mpr (by omega))
      have hgt' : c ⟨j, by omega⟩ < c i := c.strictMono (Fin.mk_lt_mk.mpr hgt)
      exact (abs_sub_le_iff_le_mid hgt').mpr (by linarith)

private lemma voronoiCell_orderEmbOfFin_last {α : Finset ℝ} {n : ℕ} (hcard : α.card = n)
    (hn : 2 ≤ n) :
    Metric.voronoiCell (α : Set ℝ) ((α.orderEmbOfFin hcard) ⟨n - 1, by omega⟩) =
      Ici (((α.orderEmbOfFin hcard) ⟨n - 2, by omega⟩ +
        (α.orderEmbOfFin hcard) ⟨n - 1, by omega⟩) / 2) := by
  let c := α.orderEmbOfFin hcard
  ext x
  simp only [Metric.mem_voronoiCell_iff, Real.dist_eq, mem_Ici]
  constructor
  · intro h
    exact (abs_sub_le_iff_mid_le (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mp
      (h (c ⟨n - 2, by omega⟩) (Finset.orderEmbOfFin_mem α hcard ⟨n - 2, by omega⟩))
  · intro hx b hb
    have hbr : b ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hb
    obtain ⟨i, rfl⟩ := hbr
    by_cases hilast : i.1 = n - 1
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext hilast
      rw [hieq]
    · have hle : c i ≤ c ⟨n - 2, by omega⟩ := c.monotone (Fin.mk_le_mk.mpr (by omega))
      have hlt : c i < c ⟨n - 1, by omega⟩ := c.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact (abs_sub_le_iff_mid_le hlt).mpr (by linarith)

private lemma quartic_pos_of_nonneg {u v c₀ c₁ c₂ c₃ c₄ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : 0 < u + v) (hc0 : 0 < c₀) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hc3 : 0 ≤ c₃)
    (hc4 : 0 < c₄) :
    0 < c₀ * v ^ 4 + c₁ * u * v ^ 3 + c₂ * u ^ 2 * v ^ 2 + c₃ * u ^ 3 * v + c₄ * u ^ 4 := by
  have ht1 : 0 ≤ c₁ * u * v ^ 3 := by positivity
  have ht2 : 0 ≤ c₂ * u ^ 2 * v ^ 2 := by positivity
  have ht3 : 0 ≤ c₃ * u ^ 3 * v := by positivity
  rcases lt_or_ge 0 u with hu_pos | hu0
  · have ht4 : 0 < c₄ * u ^ 4 := by positivity
    have ht0 : 0 ≤ c₀ * v ^ 4 := by positivity
    linarith
  · have hv_pos : 0 < v := by linarith
    have ht0 : 0 < c₀ * v ^ 4 := by positivity
    have ht4 : 0 ≤ c₄ * u ^ 4 := by positivity
    linarith

private lemma mid_no_two_cuts {a₁ a₂ y₁ y₂ : ℝ} (hy1_ge : 1 / 2 ≤ y₁) (hy12 : y₁ < y₂)
    (hy2_lt : y₂ < 1) (hm1 : y₁ = (a₁ + a₂) / 2)
    (hC1 : a₁ * (y₁ - 1 / 4) = y₁ ^ 2 / 2 - 1 / 16)
    (hC2 : a₂ * ((y₂ - 1 / 4) - (y₁ - 1 / 4)) = (y₂ ^ 2 / 2 - 1 / 16) - (y₁ ^ 2 / 2 - 1 / 16)) :
    False := by
  have ha2 : a₂ = (y₁ + y₂) / 2 :=
    mul_right_cancel₀ (sub_ne_zero.mpr hy12.ne') (by linear_combination hC2)
  have ha1 : a₁ = (3 * y₁ - y₂) / 2 := by linarith
  rw [ha1] at hC1
  have hfac : 2 * (y₂ - 1) * (4 * y₁ - 1) = (2 * y₁ - 1) * (8 * y₁ - 3) := by
    linear_combination -16 * hC1
  have hlt0 : 2 * (y₂ - 1) * (4 * y₁ - 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hge0 : 0 ≤ (2 * y₁ - 1) * (8 * y₁ - 3) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma prefix_uniform_step {n m : ℕ} (c : Fin n ↪o ℝ) (hm : m < n)
    (hc0 : 0 < c ⟨0, by omega⟩)
    (hfirst : (h1 : 1 ≤ m) →
      c ⟨0, by omega⟩ * (((c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2) / 2) =
        ((c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2) ^ 2 / 4)
    (hmid : ∀ j : ℕ, (hj0 : 0 < j) → (hjm : j < m) →
      c ⟨j, by omega⟩ *
          (((c ⟨j, by omega⟩ + c ⟨j + 1, by omega⟩) / 2) / 2 -
            ((c ⟨j - 1, by omega⟩ + c ⟨j, by omega⟩) / 2) / 2) =
        ((c ⟨j, by omega⟩ + c ⟨j + 1, by omega⟩) / 2) ^ 2 / 4 -
          ((c ⟨j - 1, by omega⟩ + c ⟨j, by omega⟩) / 2) ^ 2 / 4) :
    ∀ j : ℕ, (hjm : j ≤ m) → c ⟨j, by omega⟩ = (2 * (j : ℝ) + 1) * c ⟨0, by omega⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hjm
      rcases j with _ | j
      · simp
      · rcases j with _ | j
        · have hf := hfirst hjm
          have h01 : c ⟨0, by omega⟩ < c ⟨1, by omega⟩ :=
            c.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hsum_pos : 0 < c ⟨0, by omega⟩ + c ⟨1, by omega⟩ := by linarith
          push_cast
          nlinarith
        · have hj1 : j + 1 < m := hjm
          have ih0 := ih j (by omega) (by omega)
          have ih1 := ih (j + 1) (by omega) (by omega)
          have hm_eq := hmid (j + 1) (by omega) hj1
          simp only [Nat.add_sub_cancel] at hm_eq
          have hlt1 : c ⟨j, by omega⟩ < c ⟨j + 1, by omega⟩ :=
            c.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hlt2 : c ⟨j + 1, by omega⟩ < c ⟨j + 2, by omega⟩ :=
            c.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hdiff : c ⟨j + 2, by omega⟩ - c ⟨j, by omega⟩ ≠ 0 := by linarith
          have hlin : c ⟨j + 2, by omega⟩ = 2 * c ⟨j + 1, by omega⟩ - c ⟨j, by omega⟩ := by
            have hmul : (c ⟨j + 2, by omega⟩ - c ⟨j, by omega⟩) *
                (c ⟨j + 2, by omega⟩ - (2 * c ⟨j + 1, by omega⟩ - c ⟨j, by omega⟩)) = 0 := by
              linear_combination -16 * hm_eq
            rcases mul_eq_zero.mp hmul with h1 | h2
            · exact absurd h1 hdiff
            · linarith
          rw [hlin, ih1, ih0]
          push_cast
          ring

private lemma hstep1_aux {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h12 : a₁ < a₂)
    (hC1 : a₁ * (((a₁ + a₂) / 2) / 2) = ((a₁ + a₂) / 2) ^ 2 / 4) : a₂ = 3 * a₁ := by
  have hsum_pos : 0 < a₁ + a₂ := by linarith only [h0, h12]
  have hmul : (a₁ + a₂) * (a₂ - 3 * a₁) = 0 := by linear_combination -16 * hC1
  rcases mul_eq_zero.mp hmul with h1 | h2
  · linarith only [h1, hsum_pos]
  · linarith only [h2]

private lemma last_ge_one_aux {a y : ℝ} (hy_lt : y < 3 / 2)
    (hC : a * (1 - (y / 2 + 1 / 4)) = 3 / 4 - (y ^ 2 / 4 + 3 / 16)) :
    a = (3 / 2 + y) / 2 := by
  have hne : 3 / 2 - y ≠ 0 := sub_ne_zero.mpr hy_lt.ne'
  have hmul : (3 / 2 - y) * (a - (3 / 2 + y) / 2) = 0 := by linear_combination 2 * hC
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact absurd h1 hne
  · linarith only [h2]

private lemma sqrt_two_bounds :
    (141421 : ℝ) / 100000 < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_five_bounds :
    (223606 : ℝ) / 100000 < Real.sqrt 5 ∧ Real.sqrt 5 < 223607 / 100000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223606 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223607 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Proposition 3.4: Unconditional Optimal 4-Means -/

/-- Exact optimal $4$-means codebook
$\left\{\frac{3 - \sqrt{2}}{8}, \frac{3(3 - \sqrt{2})}{8}, \frac{3 + 3\sqrt{2}}{8},
\frac{9 + \sqrt{2}}{8}\right\}$ for `overlapUniformMeasure (1 / 2)`. -/
@[expose] noncomputable def optimalFourCodebook : Finset ℝ :=
  {(3 - Real.sqrt 2) / 8, 3 * (3 - Real.sqrt 2) / 8, (3 + 3 * Real.sqrt 2) / 8,
    (9 + Real.sqrt 2) / 8}

/-- Definitional equation for `optimalFourCodebook`. -/
theorem optimalFourCodebook_def :
    optimalFourCodebook =
      {(3 - Real.sqrt 2) / 8, 3 * (3 - Real.sqrt 2) / 8, (3 + 3 * Real.sqrt 2) / 8,
        (9 + Real.sqrt 2) / 8} :=
  rfl

/-- `optimalFourCodebook` has cardinality $4$. -/
theorem optimalFourCodebook_card : optimalFourCodebook.card = 4 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  rw [optimalFourCodebook_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> linarith

/-- Decimal approximation bounds (`< 10⁻⁵`) matching Proposition 3.4:
$\{0.198223, 0.59467, 0.90533, 1.30178\}$ and $V_4 \approx 0.01057$. -/
theorem optimalFourCodebook_approx :
    |(3 - Real.sqrt 2) / 8 - 0.198223| < 1e-5 ∧
      |3 * (3 - Real.sqrt 2) / 8 - 0.59467| < 1e-5 ∧
      |(3 + 3 * Real.sqrt 2) / 8 - 0.90533| < 1e-5 ∧
      |(9 + Real.sqrt 2) / 8 - 1.30178| < 1e-5 ∧
      |(19 - 12 * Real.sqrt 2) / 192 - 0.01057| < 1e-5 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma isSymmetricCodebook_optimalFourCodebook :
    IsSymmetricCodebook optimalFourCodebook := by
  refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
  rw [optimalFourCodebook_def] at ha ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inl (by ring)

private lemma distortionError_optimalFourCodebook :
    distortionError (overlapUniformMeasure (1 / 2)) optimalFourCodebook =
      (19 - 12 * Real.sqrt 2) / 192 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [distortionError_overlapUniformHalf_eq_half_left _ isSymmetricCodebook_optimalFourCodebook]
  set y₁ : ℝ := (3 - Real.sqrt 2) / 4
  have hI1 : ∫ x in (0 : ℝ)..(1 / 2), minSqDist optimalFourCodebook x =
      y₁ ^ 3 / 12 + ((1 / 2 - y₁) ^ 3 / 12 +
        (1 / 2 - y₁) * (3 * (3 - Real.sqrt 2) / 8 - (y₁ + 1 / 2) / 2) ^ 2) := by
    rw [intervalIntegral_split_minSqDist optimalFourCodebook 0 y₁ (1 / 2),
      intervalIntegral_minSqDist_of_midpoints (a := (3 - Real.sqrt 2) / 8)
        (by rw [optimalFourCodebook_def]; simp) (by dsimp only [y₁]; linarith)
        (by
          intro b hb
          rw [optimalFourCodebook_def] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl <;>
            exact ⟨fun h ↦ by linarith, fun h ↦ by dsimp only [y₁]; linarith⟩),
      intervalIntegral_minSqDist_of_midpoints (a := 3 * (3 - Real.sqrt 2) / 8)
        (by rw [optimalFourCodebook_def]; simp) (by dsimp only [y₁]; linarith)
        (by
          intro b hb
          rw [optimalFourCodebook_def] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl <;>
            exact ⟨fun h ↦ by dsimp only [y₁]; linarith, fun h ↦ by linarith⟩)]
    dsimp only [y₁]
    ring
  have hI2 : ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist optimalFourCodebook x =
      (3 / 4 - 1 / 2) ^ 3 / 12 +
        (3 / 4 - 1 / 2) * (3 * (3 - Real.sqrt 2) / 8 - (1 / 2 + 3 / 4) / 2) ^ 2 := by
    exact intervalIntegral_minSqDist_of_midpoints (a := 3 * (3 - Real.sqrt 2) / 8)
      (by rw [optimalFourCodebook_def]; simp) (by norm_num)
      (by
        intro b hb
        rw [optimalFourCodebook_def] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl <;>
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
  rw [hI1, hI2]
  dsimp only [y₁]
  linear_combination (Real.sqrt 2 / 64) * hsq

private lemma eq_of_isOptimalQuantizer_four_le {α : Finset ℝ}
    (hopt : IsOptimalNMeans 4 (overlapUniformMeasure (1 / 2)) α)
    (hmid2 : ((α.orderEmbOfFin (card_eq_of_isOptimalQuantizer_half hopt)) 1 +
      (α.orderEmbOfFin (card_eq_of_isOptimalQuantizer_half hopt)) 2) / 2 ≤ 3 / 4) :
    α = optimalFourCodebook := by
  have hcard : α.card = 4 := card_eq_of_isOptimalQuantizer_half hopt
  let c := α.orderEmbOfFin hcard
  set a₁ := c 0; set a₂ := c 1; set a₃ := c 2; set a₄ := c 3
  have ha1_mem : a₁ ∈ α := Finset.orderEmbOfFin_mem α hcard 0
  have ha2_mem : a₂ ∈ α := Finset.orderEmbOfFin_mem α hcard 1
  have ha3_mem : a₃ ∈ α := Finset.orderEmbOfFin_mem α hcard 2
  have ha4_mem : a₄ ∈ α := Finset.orderEmbOfFin_mem α hcard 3
  have h12 : a₁ < a₂ := c.strictMono (by decide : (0 : Fin 4) < 1)
  have h23 : a₂ < a₃ := c.strictMono (by decide : (1 : Fin 4) < 2)
  have h34 : a₃ < a₄ := c.strictMono (by decide : (2 : Fin 4) < 3)
  have hα_eq : α = {a₁, a₂, a₃, a₄} := by
    ext x
    rw [← Finset.image_orderEmbOfFin_univ α hcard, Finset.mem_image]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
      · exact ⟨2, Finset.mem_univ _, rfl⟩
      · exact ⟨3, Finset.mem_univ _, rfl⟩
  have hIoo1 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha1_mem
  have hIoo4 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha4_mem
  set y₁ := (a₁ + a₂) / 2 with hy1_def
  set y₂ := (a₂ + a₃) / 2 with hy2_def
  set y₃ := (a₃ + a₄) / 2 with hy3_def
  have hy1_0 : 0 ≤ y₁ := by linarith [hIoo1.1]
  have hy12 : y₁ < y₂ := by linarith
  have hy23 : y₂ < y₃ := by linarith
  have hy3_32 : y₃ ≤ 3 / 2 := by linarith [hIoo4.2]
  have hy2_le : y₂ ≤ 3 / 4 := hmid2
  have hC1 : a₁ * cdfHalf y₁ = momHalf y₁ := by
    have h := optimal_centroid_mul_eq hopt ha1_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₁ = Iic y₁ :=
      voronoiCell_orderEmbOfFin_zero hcard (by omega)
    rwa [hV, overlapUniformHalf_real_Iic hy1_0 (by linarith),
      setIntegral_Iic_overlapUniformHalf hy1_0 (by linarith)] at h
  have hC2 : a₂ * (cdfHalf y₂ - cdfHalf y₁) = momHalf y₂ - momHalf y₁ := by
    have h := optimal_centroid_mul_eq hopt ha2_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₂ = Icc y₁ y₂ :=
      voronoiCell_orderEmbOfFin_mid hcard (j := 1) (by omega) (by omega)
    rwa [hV, overlapUniformHalf_real_Icc hy1_0 hy12.le (by linarith),
      setIntegral_Icc_overlapUniformHalf hy1_0 hy12.le (by linarith)] at h
  have hC3 : a₃ * (cdfHalf y₃ - cdfHalf y₂) = momHalf y₃ - momHalf y₂ := by
    have h := optimal_centroid_mul_eq hopt ha3_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₃ = Icc y₂ y₃ :=
      voronoiCell_orderEmbOfFin_mid hcard (j := 2) (by omega) (by omega)
    rwa [hV, overlapUniformHalf_real_Icc (by linarith) hy23.le hy3_32,
      setIntegral_Icc_overlapUniformHalf (by linarith) hy23.le hy3_32] at h
  have hC4 : a₄ * (1 - cdfHalf y₃) = 3 / 4 - momHalf y₃ := by
    have h := optimal_centroid_mul_eq hopt ha4_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₄ = Ici y₃ :=
      voronoiCell_orderEmbOfFin_last hcard (by omega)
    rwa [hV, overlapUniformHalf_real_Ici (by linarith) hy3_32,
      setIntegral_Ici_overlapUniformHalf (by linarith) hy3_32] at h
  by_cases hy1_hi : 1 / 2 ≤ y₁
  · rw [cdfHalf_mid hy1_hi (by linarith), momHalf_mid hy1_hi (by linarith)] at hC1 hC2
    rw [cdfHalf_mid (by linarith) (by linarith), momHalf_mid (by linarith) (by linarith)] at hC2
    exact (mid_no_two_cuts hy1_hi hy12 (by linarith) hy1_def hC1 hC2).elim
  · have hy1_lt : y₁ < 1 / 2 := not_le.mp hy1_hi
    have ha2_eq : a₂ = 3 * a₁ := by
      have h := hstep1_aux hIoo1.1 h12
        (by rwa [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le] at hC1)
      exact h
    have hy1_eq : y₁ = 2 * a₁ := by linarith only [ha2_eq, hy1_def]
    by_cases hy2_lo : y₂ ≤ 1 / 2
    · have ha3_eq : a₃ = 5 * a₁ := by
        rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le,
          cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo, ha2_eq, hy1_eq] at hC2
        have hdiff : y₂ - 2 * a₁ ≠ 0 := by linarith only [hy12, hy1_eq]
        have hy2_4 : y₂ = 4 * a₁ := mul_right_cancel₀ hdiff (by linear_combination -4 * hC2)
        linarith only [hy2_4, hy2_def, ha2_eq]
      have hy2_eq : y₂ = 4 * a₁ := by linarith only [ha2_eq, ha3_eq, hy2_def]
      by_cases hy3_lo : y₃ ≤ 1 / 2
      · have ha4_eq : a₄ = 7 * a₁ := by
          rw [cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo,
            cdfHalf_le_half hy3_lo, momHalf_le_half hy3_lo, ha3_eq, hy2_eq] at hC3
          have hdiff : y₃ - 4 * a₁ ≠ 0 := by linarith only [hy23, hy2_eq]
          have hy3_6 : y₃ = 6 * a₁ := mul_right_cancel₀ hdiff (by linear_combination -4 * hC3)
          linarith only [hy3_6, hy3_def, ha3_eq]
        have hy3_eq : y₃ = 6 * a₁ := by linarith only [ha3_eq, ha4_eq, hy3_def]
        rw [cdfHalf_le_half hy3_lo, momHalf_le_half hy3_lo, ha4_eq, hy3_eq] at hC4
        have ha1_le : a₁ ≤ 1 / 12 := by linarith only [hy3_lo, hy3_eq]
        nlinarith only [hC4, hIoo1.1, ha1_le]
      · by_cases hy3_mid : y₃ ≤ 1
        · have hy3_gt : 1 / 2 < y₃ := not_le.mp hy3_lo
          rw [cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo,
            cdfHalf_mid hy3_gt.le hy3_mid, momHalf_mid hy3_gt.le hy3_mid, ha3_eq, hy2_eq] at hC3
          have ha4_val : a₄ = 2 * y₃ - 5 * a₁ := by linarith only [hy3_def, ha3_eq]
          rw [cdfHalf_mid hy3_gt.le hy3_mid, momHalf_mid hy3_gt.le hy3_mid, ha4_val] at hC4
          let Q := 5 - 4 * y₃
          let P := -24 * y₃ ^ 2 + 40 * y₃ - 13
          have hQP : 20 * a₁ * Q = P := by dsimp only [Q, P]; linear_combination -16 * hC4
          have hE3 : 8 * y₃ ^ 2 - 80 * a₁ * y₃ + 96 * a₁ ^ 2 + 20 * a₁ - 1 = 0 := by
            linear_combination -16 * hC3
          have hzero : 25 * Q ^ 2 * (8 * y₃ ^ 2 - 1) - 100 * y₃ * Q * P +
              6 * P ^ 2 + 25 * Q * P = 0 := by
            calc
              25 * Q ^ 2 * (8 * y₃ ^ 2 - 1) - 100 * y₃ * Q * P + 6 * P ^ 2 + 25 * Q * P
                = 25 * Q ^ 2 * (8 * y₃ ^ 2 - 1) - 100 * y₃ * Q * (20 * a₁ * Q) +
                    6 * (20 * a₁ * Q) ^ 2 + 25 * Q * (20 * a₁ * Q) := by rw [hQP]
              _ = 25 * Q ^ 2 * (8 * y₃ ^ 2 - 80 * a₁ * y₃ + 96 * a₁ ^ 2 + 20 * a₁ - 1) := by ring
              _ = 0 := by rw [hE3, mul_zero]
          have hid : 25 * Q ^ 2 * (8 * y₃ ^ 2 - 1) - 100 * y₃ * Q * P +
              6 * P ^ 2 + 25 * Q * P =
              16 * (156 * (1 - y₃) ^ 4 + 620 * (y₃ - 1 / 2) * (1 - y₃) ^ 3 +
                336 * (y₃ - 1 / 2) ^ 2 * (1 - y₃) ^ 2 +
                60 * (y₃ - 1 / 2) ^ 3 * (1 - y₃) + 4 * (y₃ - 1 / 2) ^ 4) := by
            dsimp only [Q, P]; ring
          have hpos := quartic_pos_of_nonneg (u := y₃ - 1 / 2) (v := 1 - y₃)
            (c₀ := 156) (c₁ := 620) (c₂ := 336) (c₃ := 60) (c₄ := 4)
            (by linarith only [hy3_gt]) (by linarith only [hy3_mid]) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          linarith only [hzero, hid, hpos]
        · have hy3_gt1 : 1 < y₃ := not_le.mp hy3_mid
          rw [cdfHalf_ge_one hy3_gt1.le, momHalf_ge_one hy3_gt1.le] at hC4
          have ha4_eq : a₄ = (3 / 2 + y₃) / 2 :=
            last_ge_one_aux (by linarith only [hIoo4.2, h34, hy3_def]) hC4
          linarith only [ha4_eq, hy3_def, ha3_eq, hy2_eq, hy2_lo, hy3_gt1]
    · have hy2_gt : 1 / 2 < y₂ := not_le.mp hy2_lo
      rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le,
        cdfHalf_mid hy2_gt.le (by linarith only [hy2_le]),
        momHalf_mid hy2_gt.le (by linarith only [hy2_le]),
        ha2_eq, hy1_eq] at hC2
      have hE2 : 8 * y₂ ^ 2 - 48 * a₁ * y₂ + 32 * a₁ ^ 2 + 12 * a₁ - 1 = 0 := by
        linear_combination -16 * hC2
      by_cases hy3_mid : y₃ ≤ 1
      · rw [cdfHalf_mid hy2_gt.le (by linarith only [hy2_le]),
          momHalf_mid hy2_gt.le (by linarith only [hy2_le]),
          cdfHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
          momHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid] at hC3
        have ha3_mid : a₃ = (y₂ + y₃) / 2 :=
          mul_right_cancel₀ (sub_ne_zero.mpr hy23.ne') (by linear_combination hC3)
        have ha3_val : a₃ = 2 * y₂ - 3 * a₁ := by linarith only [hy2_def, ha2_eq]
        have hy3_val : y₃ = 3 * y₂ - 6 * a₁ := by linarith only [ha3_mid, ha3_val]
        have ha4_val : a₄ = 4 * y₂ - 9 * a₁ := by linarith only [hy3_def, ha3_val, hy3_val]
        rw [cdfHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
          momHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
          hy3_val, ha4_val] at hC4
        let Q := 336 * y₂ - 36
        let P := 24 * y₂ ^ 2 + 80 * y₂ - 31
        have hQP : Q * a₁ = P := by dsimp only [Q, P]; linear_combination -16 * hC4 - 18 * hE2
        have hzero : Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * P +
            32 * P ^ 2 + 12 * Q * P = 0 := by
          calc
            Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * P + 32 * P ^ 2 + 12 * Q * P
              = Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * (Q * a₁) +
                  32 * (Q * a₁) ^ 2 + 12 * Q * (Q * a₁) := by rw [← hQP]
            _ = Q ^ 2 * (8 * y₂ ^ 2 - 48 * a₁ * y₂ + 32 * a₁ ^ 2 + 12 * a₁ - 1) := by ring
            _ = 0 := by rw [hE2, mul_zero]
        have hid : Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * P +
            32 * P ^ 2 + 12 * Q * P =
            256 * (864 * (3 / 4 - y₂) ^ 4 + 5376 * (y₂ - 1 / 2) * (3 / 4 - y₂) ^ 3 +
              9248 * (y₂ - 1 / 2) ^ 2 * (3 / 4 - y₂) ^ 2 +
              3424 * (y₂ - 1 / 2) ^ 3 * (3 / 4 - y₂) + 776 * (y₂ - 1 / 2) ^ 4) := by
          dsimp only [Q, P]; ring
        have hpos := quartic_pos_of_nonneg (u := y₂ - 1 / 2) (v := 3 / 4 - y₂)
          (c₀ := 864) (c₁ := 5376) (c₂ := 9248) (c₃ := 3424) (c₄ := 776)
          (by linarith only [hy2_gt]) (by linarith only [hy2_le]) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [hzero, hid, hpos]
      · have hy3_gt1 : 1 < y₃ := not_le.mp hy3_mid
        set b₁ := 3 / 2 - a₄ with hb1_def
        have hb1_pos : 0 < b₁ := by linarith only [hIoo4.2, hb1_def]
        rw [cdfHalf_ge_one hy3_gt1.le, momHalf_ge_one hy3_gt1.le] at hC4
        have hy3_b1 : 3 / 2 - y₃ = 2 * b₁ := by
          have ha4_eq : a₄ = (3 / 2 + y₃) / 2 :=
            last_ge_one_aux (by linarith only [hIoo4.2, h34, hy3_def]) hC4
          linarith only [ha4_eq, hb1_def]
        have hb1_le : b₁ ≤ 1 / 4 := by linarith only [hy3_gt1, hy3_b1]
        have ha1_le : a₁ ≤ 1 / 4 := by linarith only [hy1_lt, hy1_eq]
        have ha3_b1 : a₃ = 3 / 2 - 3 * b₁ := by linarith only [hy3_def, hy3_b1, hb1_def]
        have hy2_ab : y₂ = 3 / 4 + (3 / 2) * (a₁ - b₁) := by
          linarith only [hy2_def, ha2_eq, ha3_b1]
        rw [cdfHalf_mid hy2_gt.le (by linarith only [hy2_le]),
          momHalf_mid hy2_gt.le (by linarith only [hy2_le]),
          cdfHalf_ge_one hy3_gt1.le, momHalf_ge_one hy3_gt1.le] at hC3
        have hEb : 8 * (3 / 2 - y₂) ^ 2 - 48 * b₁ * (3 / 2 - y₂) +
            32 * b₁ ^ 2 + 12 * b₁ - 1 = 0 := by
          have hy3_eq' : y₃ = 3 / 2 - 2 * b₁ := by linarith only [hy3_b1]
          rw [ha3_b1, hy3_eq'] at hC3
          linear_combination 16 * hC3
        rw [hy2_ab] at hE2 hEb
        have hdiff : (a₁ - b₁) * (12 - 40 * (a₁ + b₁)) = 0 := by
          linear_combination hE2 - hEb
        have hab_eq : a₁ = b₁ := by
          rcases mul_eq_zero.mp hdiff with h1 | h2
          · linarith only [h1]
          · have hb_sub : b₁ = 3 / 10 - a₁ := by linarith only [h2]
            have hd_lo : -1 / 5 ≤ a₁ - b₁ := by linarith only [hb_sub, ha1_le, hb1_le]
            have hd_hi : a₁ - b₁ ≤ 1 / 5 := by linarith only [hb_sub, ha1_le, hb1_le]
            have hd_sq : (a₁ - b₁) ^ 2 ≤ 1 / 25 := by nlinarith only [hd_lo, hd_hi]
            have hsum_eq : 31 / 25 - 20 * (a₁ - b₁) ^ 2 = 0 := by
              have hsum := congrArg₂ (· + ·) hE2 hEb
              rw [add_zero] at hsum
              rw [hb_sub] at hsum ⊢
              linear_combination hsum
            linarith only [hd_sq, hsum_eq]
        rw [← hab_eq] at hE2
        have hsq8 : (8 * a₁ - 3) ^ 2 = 2 := by linear_combination 2 * hE2
        have hsq_rt : (8 * a₁ - 3) ^ 2 = (-Real.sqrt 2) ^ 2 := by
          rw [neg_sq, Real.sq_sqrt (by norm_num), hsq8]
        have ha1_val : a₁ = (3 - Real.sqrt 2) / 8 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_rt with h1 | h2
          · linarith only [h1]
          · linarith only [h2, ha1_le, Real.sqrt_nonneg 2]
        have ha2_val : a₂ = 3 * (3 - Real.sqrt 2) / 8 := by rw [ha2_eq, ha1_val]; ring
        have ha3_val : a₃ = (3 + 3 * Real.sqrt 2) / 8 := by
          rw [ha3_b1, ← hab_eq, ha1_val]; ring
        have ha4_val : a₄ = (9 + Real.sqrt 2) / 8 := by
          have : a₄ = 3 / 2 - b₁ := by linarith only [hb1_def]
          rw [this, ← hab_eq, ha1_val]; ring
        rw [hα_eq, optimalFourCodebook_def, ha1_val, ha2_val, ha3_val, ha4_val]

private lemma eq_of_isOptimalQuantizer_four {α : Finset ℝ}
    (hopt : IsOptimalNMeans 4 (overlapUniformMeasure (1 / 2)) α) :
    α = optimalFourCodebook := by
  have hcard : α.card = 4 := card_eq_of_isOptimalQuantizer_half hopt
  let c := α.orderEmbOfFin hcard
  by_cases hmid : (c 1 + c 2) / 2 ≤ 3 / 4
  · exact eq_of_isOptimalQuantizer_four_le hopt hmid
  · let α' := α.image fun x : ℝ ↦ 3 / 2 - x
    have hopt' : IsOptimalNMeans 4 (overlapUniformMeasure (1 / 2)) α' :=
      isOptimalQuantizer_reflect hopt
    have hcard' : α'.card = 4 := card_eq_of_isOptimalQuantizer_half hopt'
    have hmono : StrictMono (fun j : Fin 4 ↦ 3 / 2 - c ⟨3 - j.1, by omega⟩) := by
      intro i j hij
      dsimp only
      have hlt : c ⟨3 - j.1, by omega⟩ < c ⟨3 - i.1, by omega⟩ :=
        c.strictMono (Fin.mk_lt_mk.mpr (by omega))
      linarith
    have hc' : α'.orderEmbOfFin hcard' = OrderEmbedding.ofStrictMono _ hmono := by
      symm
      refine Finset.orderEmbOfFin_unique' hcard' fun j ↦ ?_
      exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem α hcard ⟨3 - j.1, by omega⟩)
    have hmid' : ((α'.orderEmbOfFin (card_eq_of_isOptimalQuantizer_half hopt')) 1 +
        (α'.orderEmbOfFin (card_eq_of_isOptimalQuantizer_half hopt')) 2) / 2 ≤ 3 / 4 := by
      have hv1 : (α'.orderEmbOfFin hcard') 1 = 3 / 2 - c 2 := by rw [hc']; rfl
      have hv2 : (α'.orderEmbOfFin hcard') 2 = 3 / 2 - c 1 := by rw [hc']; rfl
      change ((α'.orderEmbOfFin hcard') 1 + (α'.orderEmbOfFin hcard') 2) / 2 ≤ 3 / 4
      rw [hv1, hv2]
      linarith
    have heq' : α' = optimalFourCodebook := eq_of_isOptimalQuantizer_four_le hopt' hmid'
    have hinvol : α'.image (fun x : ℝ ↦ 3 / 2 - x) = α := by
      dsimp only [α']
      rw [Finset.image_image]
      have hid : ((fun x : ℝ ↦ 3 / 2 - x) ∘ fun x : ℝ ↦ 3 / 2 - x) = id := by
        ext x; simp
      rw [hid, Finset.image_id]
    rw [← hinvol, heq',
      (isSymmetricCodebook_iff optimalFourCodebook).mp isSymmetricCodebook_optimalFourCodebook]

/-- **Proposition 3.4**: Unconditional optimality and uniqueness of
`optimalFourCodebook` as the optimal set of $4$-means for `overlapUniformMeasure (1 / 2)`, with
exact $4$-th quantization error $V_4 = (19 - 12\sqrt{2}) / 192$. -/
theorem prop3_four_means :
    IsOptimalNMeans 4 (overlapUniformMeasure (1 / 2)) optimalFourCodebook ∧
      quantizationError 4 (overlapUniformMeasure (1 / 2)) = (19 - 12 * Real.sqrt 2) / 192 ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 4 (overlapUniformMeasure (1 / 2)) α →
        α = optimalFourCodebook := by
  obtain ⟨α₀, hopt₀, -⟩ :=
    exists_isOptimalNMeans_overlapUniform (p := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 4)
  rw [eq_of_isOptimalQuantizer_four hopt₀] at hopt₀
  exact ⟨hopt₀,
    hopt₀.distortionError_eq_quantizationError.symm.trans distortionError_optimalFourCodebook,
    fun _ hopt ↦ eq_of_isOptimalQuantizer_four hopt⟩

/-! ### Proposition 3.5: Unconditional Optimal 5-Means -/

/-- Exact optimal $5$-means codebook
$\left\{\frac{3 + 2\sqrt{5}}{44}, \frac{3(3 + 2\sqrt{5})}{44}, \frac{3}{4},
\frac{57 - 6\sqrt{5}}{44}, \frac{63 - 2\sqrt{5}}{44}\right\}$ for
`overlapUniformMeasure (1 / 2)`. -/
@[expose] noncomputable def optimalFiveCodebook : Finset ℝ :=
  {(3 + 2 * Real.sqrt 5) / 44, 3 * (3 + 2 * Real.sqrt 5) / 44, 3 / 4,
    (57 - 6 * Real.sqrt 5) / 44, (63 - 2 * Real.sqrt 5) / 44}

/-- Definitional equation for `optimalFiveCodebook`. -/
theorem optimalFiveCodebook_def :
    optimalFiveCodebook =
      {(3 + 2 * Real.sqrt 5) / 44, 3 * (3 + 2 * Real.sqrt 5) / 44, 3 / 4,
        (57 - 6 * Real.sqrt 5) / 44, (63 - 2 * Real.sqrt 5) / 44} :=
  rfl

/-- `optimalFiveCodebook` has cardinality $5$. -/
theorem optimalFiveCodebook_card : optimalFiveCodebook.card = 5 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [optimalFiveCodebook_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> linarith

/-- Decimal approximation bounds (`< 10⁻⁵`) matching Proposition 3.5:
$\{0.169821, 0.509464, 3/4, 0.990536, 1.33018\}$ and $V_5 \approx 0.00721728$. -/
theorem optimalFiveCodebook_approx :
    |(3 + 2 * Real.sqrt 5) / 44 - 0.169821| < 1e-5 ∧
      |3 * (3 + 2 * Real.sqrt 5) / 44 - 0.509464| < 1e-5 ∧
      |(57 - 6 * Real.sqrt 5) / 44 - 0.990536| < 1e-5 ∧
      |(63 - 2 * Real.sqrt 5) / 44 - 1.33018| < 1e-5 ∧
      |(109 - 30 * Real.sqrt 5) / 5808 - 0.00721728| < 1e-5 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma isSymmetricCodebook_optimalFiveCodebook :
    IsSymmetricCodebook optimalFiveCodebook := by
  refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
  rw [optimalFiveCodebook_def] at ha ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inl (by ring)

private lemma distortionError_optimalFiveCodebook :
    distortionError (overlapUniformMeasure (1 / 2)) optimalFiveCodebook =
      (109 - 30 * Real.sqrt 5) / 5808 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [distortionError_overlapUniformHalf_eq_half_left _ isSymmetricCodebook_optimalFiveCodebook]
  set y₁ : ℝ := (3 + 2 * Real.sqrt 5) / 22
  set y₂ : ℝ := (21 + 3 * Real.sqrt 5) / 44
  have hI1 : ∫ x in (0 : ℝ)..(1 / 2), minSqDist optimalFiveCodebook x =
      y₁ ^ 3 / 12 + ((1 / 2 - y₁) ^ 3 / 12 +
        (1 / 2 - y₁) * (3 * (3 + 2 * Real.sqrt 5) / 44 - (y₁ + 1 / 2) / 2) ^ 2) := by
    rw [intervalIntegral_split_minSqDist optimalFiveCodebook 0 y₁ (1 / 2),
      intervalIntegral_minSqDist_of_midpoints (a := (3 + 2 * Real.sqrt 5) / 44)
        (by rw [optimalFiveCodebook_def]; simp) (by dsimp only [y₁]; linarith)
        (by
          intro b hb
          rw [optimalFiveCodebook_def] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨fun h ↦ by linarith, fun h ↦ by dsimp only [y₁]; linarith⟩),
      intervalIntegral_minSqDist_of_midpoints (a := 3 * (3 + 2 * Real.sqrt 5) / 44)
        (by rw [optimalFiveCodebook_def]; simp) (by dsimp only [y₁]; linarith)
        (by
          intro b hb
          rw [optimalFiveCodebook_def] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨fun h ↦ by dsimp only [y₁]; linarith, fun h ↦ by linarith⟩)]
    dsimp only [y₁]
    ring
  have hI2 : ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist optimalFiveCodebook x =
      ((y₂ - 1 / 2) ^ 3 / 12 +
        (y₂ - 1 / 2) * (3 * (3 + 2 * Real.sqrt 5) / 44 - (1 / 2 + y₂) / 2) ^ 2) +
      ((3 / 4 - y₂) ^ 3 / 12 + (3 / 4 - y₂) * (3 / 4 - (y₂ + 3 / 4) / 2) ^ 2) := by
    rw [intervalIntegral_split_minSqDist optimalFiveCodebook (1 / 2) y₂ (3 / 4),
      intervalIntegral_minSqDist_of_midpoints (a := 3 * (3 + 2 * Real.sqrt 5) / 44)
        (by rw [optimalFiveCodebook_def]; simp) (by dsimp only [y₂]; linarith)
        (by
          intro b hb
          rw [optimalFiveCodebook_def] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨fun h ↦ by linarith, fun h ↦ by dsimp only [y₂]; linarith⟩),
      intervalIntegral_minSqDist_of_midpoints (a := 3 / 4)
        (by rw [optimalFiveCodebook_def]; simp) (by dsimp only [y₂]; linarith)
        (by
          intro b hb
          rw [optimalFiveCodebook_def] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨fun h ↦ by dsimp only [y₂]; linarith, fun h ↦ by linarith⟩)]
  rw [hI1, hI2]
  dsimp only [y₁, y₂]
  linear_combination (Real.sqrt 5 / 1936) * hsq

private lemma five_means_no_two_left_one_right {a b : ℝ} (ha0 : 0 < a) (ha_hi : a ≤ 1 / 8)
    (hb_hi : b ≤ 1 / 4)
    (hE1 : 8 * (3 / 4 + (5 * a - 3 * b) / 2) ^ 2 - 80 * a * (3 / 4 + (5 * a - 3 * b) / 2) +
      96 * a ^ 2 + 20 * a - 1 = 0)
    (hE2 : 8 * (3 / 4 + (3 * b - 5 * a) / 2) ^ 2 - 48 * b * (3 / 4 + (3 * b - 5 * a) / 2) +
      32 * b ^ 2 + 12 * b - 1 = 0) :
    False := by
  let Q := 252 - 1200 * a
  let P := 70 - 380 * a - 144 * a ^ 2
  have hQP : Q * b = P := by dsimp only [Q, P]; linear_combination -11 * hE1 - 9 * hE2
  have hQ_pos : 0 < Q := by dsimp only [Q]; linarith
  have ha_ge : 1 / 16 ≤ a := by
    have hPb : P ≤ Q / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hb_hi hQ_pos.le
      linarith
    dsimp only [P, Q] at hPb
    by_contra hlt
    push Not at hlt
    nlinarith [sq_nonneg a]
  have hzero : Q ^ 2 * (7 - 20 * a - 108 * a ^ 2) + (-36 + 120 * a) * Q * P + 36 * P ^ 2 = 0 := by
    calc
      Q ^ 2 * (7 - 20 * a - 108 * a ^ 2) + (-36 + 120 * a) * Q * P + 36 * P ^ 2
        = Q ^ 2 * (7 - 20 * a - 108 * a ^ 2) + (-36 + 120 * a) * Q * (Q * b) +
            36 * (Q * b) ^ 2 := by rw [← hQP]
      _ = 2 * Q ^ 2 * (8 * (3 / 4 + (5 * a - 3 * b) / 2) ^ 2 -
            80 * a * (3 / 4 + (5 * a - 3 * b) / 2) + 96 * a ^ 2 + 20 * a - 1) := by ring
      _ = 0 := by rw [hE1, mul_zero]
  have hid : Q ^ 2 * (7 - 20 * a - 108 * a ^ 2) + (-36 + 120 * a) * Q * P + 36 * P ^ 2 =
      131072 * ((46395 / 8) * (1 / 8 - a) ^ 4 + (41301 / 2) * (a - 1 / 16) * (1 / 8 - a) ^ 3 +
        (38025 / 2) * (a - 1 / 16) ^ 2 * (1 / 8 - a) ^ 2 +
        5508 * (a - 1 / 16) ^ 3 * (1 / 8 - a) + 324 * (a - 1 / 16) ^ 4) := by
    dsimp only [Q, P]; ring
  have hpos := quartic_pos_of_nonneg (u := a - 1 / 16) (v := 1 / 8 - a)
    (c₀ := 46395 / 8) (c₁ := 41301 / 2) (c₂ := 38025 / 2) (c₃ := 5508) (c₄ := 324)
    (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma eq_of_isOptimalQuantizer_five_le {α : Finset ℝ}
    (hopt : IsOptimalNMeans 5 (overlapUniformMeasure (1 / 2)) α)
    (hmid : (α.orderEmbOfFin (card_eq_of_isOptimalQuantizer_half hopt)) 2 ≤ 3 / 4) :
    α = optimalFiveCodebook := by
  have hcard : α.card = 5 := card_eq_of_isOptimalQuantizer_half hopt
  let c := α.orderEmbOfFin hcard
  set a₁ := c 0; set a₂ := c 1; set a₃ := c 2; set a₄ := c 3; set a₅ := c 4
  have ha1_mem : a₁ ∈ α := Finset.orderEmbOfFin_mem α hcard 0
  have ha2_mem : a₂ ∈ α := Finset.orderEmbOfFin_mem α hcard 1
  have ha3_mem : a₃ ∈ α := Finset.orderEmbOfFin_mem α hcard 2
  have ha4_mem : a₄ ∈ α := Finset.orderEmbOfFin_mem α hcard 3
  have ha5_mem : a₅ ∈ α := Finset.orderEmbOfFin_mem α hcard 4
  have h12 : a₁ < a₂ := c.strictMono (by decide : (0 : Fin 5) < 1)
  have h23 : a₂ < a₃ := c.strictMono (by decide : (1 : Fin 5) < 2)
  have h34 : a₃ < a₄ := c.strictMono (by decide : (2 : Fin 5) < 3)
  have h45 : a₄ < a₅ := c.strictMono (by decide : (3 : Fin 5) < 4)
  have hα_eq : α = {a₁, a₂, a₃, a₄, a₅} := by
    ext x
    rw [← Finset.image_orderEmbOfFin_univ α hcard, Finset.mem_image]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
      · exact ⟨2, Finset.mem_univ _, rfl⟩
      · exact ⟨3, Finset.mem_univ _, rfl⟩
      · exact ⟨4, Finset.mem_univ _, rfl⟩
  have hIoo1 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha1_mem
  have hIoo5 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha5_mem
  set y₁ := (a₁ + a₂) / 2 with hy1_def
  set y₂ := (a₂ + a₃) / 2 with hy2_def
  set y₃ := (a₃ + a₄) / 2 with hy3_def
  set y₄ := (a₄ + a₅) / 2 with hy4_def
  have hy1_0 : 0 ≤ y₁ := by linarith [hIoo1.1]
  have hy12 : y₁ < y₂ := by linarith
  have hy23 : y₂ < y₃ := by linarith
  have hy34 : y₃ < y₄ := by linarith
  have hy4_32 : y₄ ≤ 3 / 2 := by linarith [hIoo5.2]
  have ha3_le : a₃ ≤ 3 / 4 := hmid
  have hy2_lt34 : y₂ < 3 / 4 := by linarith
  have hC1 : a₁ * cdfHalf y₁ = momHalf y₁ := by
    have h := optimal_centroid_mul_eq hopt ha1_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₁ = Iic y₁ :=
      voronoiCell_orderEmbOfFin_zero hcard (by omega)
    rwa [hV, overlapUniformHalf_real_Iic hy1_0 (by linarith),
      setIntegral_Iic_overlapUniformHalf hy1_0 (by linarith)] at h
  have hC2 : a₂ * (cdfHalf y₂ - cdfHalf y₁) = momHalf y₂ - momHalf y₁ := by
    have h := optimal_centroid_mul_eq hopt ha2_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₂ = Icc y₁ y₂ :=
      voronoiCell_orderEmbOfFin_mid hcard (j := 1) (by omega) (by omega)
    rwa [hV, overlapUniformHalf_real_Icc hy1_0 hy12.le (by linarith),
      setIntegral_Icc_overlapUniformHalf hy1_0 hy12.le (by linarith)] at h
  have hC3 : a₃ * (cdfHalf y₃ - cdfHalf y₂) = momHalf y₃ - momHalf y₂ := by
    have h := optimal_centroid_mul_eq hopt ha3_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₃ = Icc y₂ y₃ :=
      voronoiCell_orderEmbOfFin_mid hcard (j := 2) (by omega) (by omega)
    rwa [hV, overlapUniformHalf_real_Icc (by linarith) hy23.le (by linarith),
      setIntegral_Icc_overlapUniformHalf (by linarith) hy23.le (by linarith)] at h
  have hC4 : a₄ * (cdfHalf y₄ - cdfHalf y₃) = momHalf y₄ - momHalf y₃ := by
    have h := optimal_centroid_mul_eq hopt ha4_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₄ = Icc y₃ y₄ :=
      voronoiCell_orderEmbOfFin_mid hcard (j := 3) (by omega) (by omega)
    rwa [hV, overlapUniformHalf_real_Icc (by linarith) hy34.le hy4_32,
      setIntegral_Icc_overlapUniformHalf (by linarith) hy34.le hy4_32] at h
  have hC5 : a₅ * (1 - cdfHalf y₄) = 3 / 4 - momHalf y₄ := by
    have h := optimal_centroid_mul_eq hopt ha5_mem
    have hV : Metric.voronoiCell (α : Set ℝ) a₅ = Ici y₄ :=
      voronoiCell_orderEmbOfFin_last hcard (by omega)
    rwa [hV, overlapUniformHalf_real_Ici (by linarith) hy4_32,
      setIntegral_Ici_overlapUniformHalf (by linarith) hy4_32] at h
  by_cases hy1_hi : 1 / 2 ≤ y₁
  · rw [cdfHalf_mid hy1_hi (by linarith), momHalf_mid hy1_hi (by linarith)] at hC1 hC2
    rw [cdfHalf_mid (by linarith) (by linarith), momHalf_mid (by linarith) (by linarith)] at hC2
    exact (mid_no_two_cuts hy1_hi hy12 (by linarith) hy1_def hC1 hC2).elim
  · have hy1_lt : y₁ < 1 / 2 := not_le.mp hy1_hi
    have ha2_eq : a₂ = 3 * a₁ :=
      hstep1_aux hIoo1.1 h12 (by rwa [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le] at hC1)
    have hy1_eq : y₁ = 2 * a₁ := by linarith only [ha2_eq, hy1_def]
    by_cases hy2_lo : y₂ ≤ 1 / 2
    · have ha3_eq : a₃ = 5 * a₁ := by
        rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le,
          cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo, ha2_eq, hy1_eq] at hC2
        have hdiff : y₂ - 2 * a₁ ≠ 0 := by linarith only [hy12, hy1_eq]
        have hy2_4 : y₂ = 4 * a₁ := mul_right_cancel₀ hdiff (by linear_combination -4 * hC2)
        linarith only [hy2_4, hy2_def, ha2_eq]
      have hy2_eq : y₂ = 4 * a₁ := by linarith only [ha2_eq, ha3_eq, hy2_def]
      by_cases hy3_lo : y₃ ≤ 1 / 2
      · have ha4_eq : a₄ = 7 * a₁ := by
          rw [cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo,
            cdfHalf_le_half hy3_lo, momHalf_le_half hy3_lo, ha3_eq, hy2_eq] at hC3
          have hdiff : y₃ - 4 * a₁ ≠ 0 := by linarith only [hy23, hy2_eq]
          have hy3_6 : y₃ = 6 * a₁ := mul_right_cancel₀ hdiff (by linear_combination -4 * hC3)
          linarith only [hy3_6, hy3_def, ha3_eq]
        have hy3_eq : y₃ = 6 * a₁ := by linarith only [ha3_eq, ha4_eq, hy3_def]
        by_cases hy4_lo : y₄ ≤ 1 / 2
        · have ha5_eq : a₅ = 9 * a₁ := by
            rw [cdfHalf_le_half hy3_lo, momHalf_le_half hy3_lo,
              cdfHalf_le_half hy4_lo, momHalf_le_half hy4_lo, ha4_eq, hy3_eq] at hC4
            have hdiff : y₄ - 6 * a₁ ≠ 0 := by linarith only [hy34, hy3_eq]
            have hy4_8 : y₄ = 8 * a₁ := mul_right_cancel₀ hdiff (by linear_combination -4 * hC4)
            linarith only [hy4_8, hy4_def, ha4_eq]
          have hy4_eq : y₄ = 8 * a₁ := by linarith only [ha4_eq, ha5_eq, hy4_def]
          rw [cdfHalf_le_half hy4_lo, momHalf_le_half hy4_lo, ha5_eq, hy4_eq] at hC5
          have ha1_le : a₁ ≤ 1 / 16 := by linarith only [hy4_lo, hy4_eq]
          nlinarith only [hC5, hIoo1.1, ha1_le]
        · by_cases hy4_mid : y₄ ≤ 1
          · have hy4_gt : 1 / 2 < y₄ := not_le.mp hy4_lo
            rw [cdfHalf_le_half hy3_lo, momHalf_le_half hy3_lo,
              cdfHalf_mid hy4_gt.le hy4_mid, momHalf_mid hy4_gt.le hy4_mid,
              ha4_eq, hy3_eq] at hC4
            have ha5_val : a₅ = 2 * y₄ - 7 * a₁ := by linarith only [hy4_def, ha4_eq]
            rw [cdfHalf_mid hy4_gt.le hy4_mid, momHalf_mid hy4_gt.le hy4_mid, ha5_val] at hC5
            let Q := 5 - 4 * y₄
            let P := -24 * y₄ ^ 2 + 40 * y₄ - 13
            have hQP : 28 * a₁ * Q = P := by dsimp only [Q, P]; linear_combination -16 * hC5
            have hE4 : 8 * y₄ ^ 2 - 112 * a₁ * y₄ + 192 * a₁ ^ 2 + 28 * a₁ - 1 = 0 := by
              linear_combination -16 * hC4
            have hzero : 49 * Q ^ 2 * (8 * y₄ ^ 2 - 1) - 196 * y₄ * Q * P +
                12 * P ^ 2 + 49 * Q * P = 0 := by
              calc
                49 * Q ^ 2 * (8 * y₄ ^ 2 - 1) - 196 * y₄ * Q * P + 12 * P ^ 2 + 49 * Q * P
                  = 49 * Q ^ 2 * (8 * y₄ ^ 2 - 1) - 196 * y₄ * Q * (28 * a₁ * Q) +
                      12 * (28 * a₁ * Q) ^ 2 + 49 * Q * (28 * a₁ * Q) := by rw [hQP]
                _ = 49 * Q ^ 2 * (8 * y₄ ^ 2 - 112 * a₁ * y₄ + 192 * a₁ ^ 2 + 28 * a₁ - 1) := by
                    ring
                _ = 0 := by rw [hE4, mul_zero]
            have hid : 49 * Q ^ 2 * (8 * y₄ ^ 2 - 1) - 196 * y₄ * Q * P +
                12 * P ^ 2 + 49 * Q * P =
                16 * (306 * (1 - y₄) ^ 4 + 1220 * (y₄ - 1 / 2) * (1 - y₄) ^ 3 +
                  684 * (y₄ - 1 / 2) ^ 2 * (1 - y₄) ^ 2 +
                  132 * (y₄ - 1 / 2) ^ 3 * (1 - y₄) + 10 * (y₄ - 1 / 2) ^ 4) := by
              dsimp only [Q, P]; ring
            have hpos := quartic_pos_of_nonneg (u := y₄ - 1 / 2) (v := 1 - y₄)
              (c₀ := 306) (c₁ := 1220) (c₂ := 684) (c₃ := 132) (c₄ := 10)
              (by linarith only [hy4_gt]) (by linarith only [hy4_mid]) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            linarith only [hzero, hid, hpos]
          · have hy4_gt1 : 1 < y₄ := not_le.mp hy4_mid
            rw [cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le] at hC5
            have ha5_eq : a₅ = (3 / 2 + y₄) / 2 :=
              last_ge_one_aux (by linarith only [hIoo5.2, h45, hy4_def]) hC5
            linarith only [ha5_eq, hy4_def, ha4_eq, hy3_eq, hy3_lo, hy4_gt1]
      · by_cases hy3_mid : y₃ ≤ 1
        · have hy3_gt : 1 / 2 < y₃ := not_le.mp hy3_lo
          rw [cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo,
            cdfHalf_mid hy3_gt.le hy3_mid, momHalf_mid hy3_gt.le hy3_mid, ha3_eq, hy2_eq] at hC3
          have hE3 : 8 * y₃ ^ 2 - 80 * a₁ * y₃ + 96 * a₁ ^ 2 + 20 * a₁ - 1 = 0 := by
            linear_combination -16 * hC3
          by_cases hy4_mid : y₄ ≤ 1
          · rw [cdfHalf_mid hy3_gt.le hy3_mid, momHalf_mid hy3_gt.le hy3_mid,
              cdfHalf_mid (by linarith only [hy3_gt, hy34]) hy4_mid,
              momHalf_mid (by linarith only [hy3_gt, hy34]) hy4_mid] at hC4
            have ha4_mid : a₄ = (y₃ + y₄) / 2 :=
              mul_right_cancel₀ (sub_ne_zero.mpr hy34.ne') (by linear_combination hC4)
            have ha4_val : a₄ = 2 * y₃ - 5 * a₁ := by linarith only [hy3_def, ha3_eq]
            have hy4_val : y₄ = 3 * y₃ - 10 * a₁ := by linarith only [ha4_mid, ha4_val]
            have ha5_val : a₅ = 4 * y₃ - 15 * a₁ := by linarith only [hy4_def, ha4_val, hy4_val]
            rw [cdfHalf_mid (by linarith only [hy3_gt, hy34]) hy4_mid,
              momHalf_mid (by linarith only [hy3_gt, hy34]) hy4_mid,
              hy4_val, ha5_val] at hC5
            let Q := 1360 * y₃ - 100
            let P := 40 * y₃ ^ 2 + 240 * y₃ - 89
            have hQP : Q * a₁ = P := by dsimp only [Q, P]; linear_combination -48 * hC5 - 50 * hE3
            have hy3_le34 : y₃ ≤ 3 / 4 := by
              linarith only [hy4_val, hy4_mid, ha3_eq, hy2_eq, hy2_lo]
            have hzero : Q ^ 2 * (8 * y₃ ^ 2 - 1) - 80 * y₃ * Q * P +
                96 * P ^ 2 + 20 * Q * P = 0 := by
              calc
                Q ^ 2 * (8 * y₃ ^ 2 - 1) - 80 * y₃ * Q * P + 96 * P ^ 2 + 20 * Q * P
                  = Q ^ 2 * (8 * y₃ ^ 2 - 1) - 80 * y₃ * Q * (Q * a₁) +
                      96 * (Q * a₁) ^ 2 + 20 * Q * (Q * a₁) := by rw [← hQP]
                _ = Q ^ 2 * (8 * y₃ ^ 2 - 80 * a₁ * y₃ + 96 * a₁ ^ 2 + 20 * a₁ - 1) := by ring
                _ = 0 := by rw [hE3, mul_zero]
            have hid : Q ^ 2 * (8 * y₃ ^ 2 - 1) - 80 * y₃ * Q * P +
                96 * P ^ 2 + 20 * Q * P =
                256 * (22176 * (3 / 4 - y₃) ^ 4 + 140544 * (y₃ - 1 / 2) * (3 / 4 - y₃) ^ 3 +
                  255456 * (y₃ - 1 / 2) ^ 2 * (3 / 4 - y₃) ^ 2 +
                  117984 * (y₃ - 1 / 2) ^ 3 * (3 / 4 - y₃) + 22296 * (y₃ - 1 / 2) ^ 4) := by
              dsimp only [Q, P]; ring
            have hpos := quartic_pos_of_nonneg (u := y₃ - 1 / 2) (v := 3 / 4 - y₃)
              (c₀ := 22176) (c₁ := 140544) (c₂ := 255456) (c₃ := 117984) (c₄ := 22296)
              (by linarith only [hy3_gt]) (by linarith only [hy3_le34]) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            linarith only [hzero, hid, hpos]
          · have hy4_gt1 : 1 < y₄ := not_le.mp hy4_mid
            set b₁ := 3 / 2 - a₅ with hb1_def
            rw [cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le] at hC5
            have hy4_b1 : y₄ = 3 / 2 - 2 * b₁ := by
              have ha5_eq : a₅ = (3 / 2 + y₄) / 2 :=
                last_ge_one_aux (by linarith only [hIoo5.2, h45, hy4_def]) hC5
              linarith only [ha5_eq, hb1_def]
            have ha4_b1 : a₄ = 3 / 2 - 3 * b₁ := by linarith only [hy4_def, hy4_b1, hb1_def]
            have hy3_ab : y₃ = 3 / 4 + (5 * a₁ - 3 * b₁) / 2 := by
              linarith only [hy3_def, ha3_eq, ha4_b1]
            rw [cdfHalf_mid hy3_gt.le hy3_mid, momHalf_mid hy3_gt.le hy3_mid,
              cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le, ha4_b1, hy4_b1] at hC4
            have hEb : 8 * (3 / 4 + (3 * b₁ - 5 * a₁) / 2) ^ 2 -
                48 * b₁ * (3 / 4 + (3 * b₁ - 5 * a₁) / 2) + 32 * b₁ ^ 2 + 12 * b₁ - 1 = 0 := by
              rw [hy3_ab] at hC4; linear_combination 16 * hC4
            rw [hy3_ab] at hE3
            exact (five_means_no_two_left_one_right hIoo1.1
              (by linarith only [hy2_lo, hy2_eq]) (by linarith only [hy4_gt1, hy4_b1])
              hE3 hEb).elim
        · have hy3_gt1 : 1 < y₃ := not_le.mp hy3_mid
          set b₁ := 3 / 2 - a₅ with hb1_def
          have hy4_gt1 : 1 < y₄ := by linarith only [hy3_gt1, hy34]
          rw [cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le] at hC5
          have hy4_b1 : y₄ = 3 / 2 - 2 * b₁ := by
            have ha5_eq : a₅ = (3 / 2 + y₄) / 2 :=
              last_ge_one_aux (by linarith only [hIoo5.2, h45, hy4_def]) hC5
            linarith only [ha5_eq, hb1_def]
          have ha4_b1 : a₄ = 3 / 2 - 3 * b₁ := by linarith only [hy4_def, hy4_b1, hb1_def]
          rw [cdfHalf_ge_one hy3_gt1.le, momHalf_ge_one hy3_gt1.le,
            cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le, ha4_b1, hy4_b1] at hC4
          have hdiff4 : 3 / 2 - 2 * b₁ - y₃ ≠ 0 := by linarith only [hy34, hy4_b1]
          have hy3_b1 : y₃ = 3 / 2 - 4 * b₁ :=
            mul_right_cancel₀ hdiff4 (by linear_combination -4 * hC4)
          have ha3_b1 : a₃ = 3 / 2 - 5 * b₁ := by linarith only [hy3_def, hy3_b1, ha4_b1]
          linarith only [ha3_eq, ha3_b1, hy2_eq, hy2_lo, hy3_b1, hy3_gt1]
    · have hy2_gt : 1 / 2 < y₂ := not_le.mp hy2_lo
      rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le,
        cdfHalf_mid hy2_gt.le (by linarith only [hy2_lt34]),
        momHalf_mid hy2_gt.le (by linarith only [hy2_lt34]),
        ha2_eq, hy1_eq] at hC2
      have hE2 : 8 * y₂ ^ 2 - 48 * a₁ * y₂ + 32 * a₁ ^ 2 + 12 * a₁ - 1 = 0 := by
        linear_combination -16 * hC2
      by_cases hy3_mid : y₃ ≤ 1
      · rw [cdfHalf_mid hy2_gt.le (by linarith only [hy2_lt34]),
          momHalf_mid hy2_gt.le (by linarith only [hy2_lt34]),
          cdfHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
          momHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid] at hC3
        have ha3_mid : a₃ = (y₂ + y₃) / 2 :=
          mul_right_cancel₀ (sub_ne_zero.mpr hy23.ne') (by linear_combination hC3)
        by_cases hy4_mid : y₄ ≤ 1
        · rw [cdfHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
            momHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
            cdfHalf_mid (by linarith only [hy2_gt, hy23, hy34]) hy4_mid,
            momHalf_mid (by linarith only [hy2_gt, hy23, hy34]) hy4_mid] at hC4
          have ha4_mid : a₄ = (y₃ + y₄) / 2 :=
            mul_right_cancel₀ (sub_ne_zero.mpr hy34.ne') (by linear_combination hC4)
          have ha3_val : a₃ = 2 * y₂ - 3 * a₁ := by linarith only [hy2_def, ha2_eq]
          have hy3_val : y₃ = 3 * y₂ - 6 * a₁ := by linarith only [ha3_mid, ha3_val]
          have ha4_val : a₄ = 4 * y₂ - 9 * a₁ := by linarith only [hy3_def, ha3_val, hy3_val]
          have hy4_val : y₄ = 5 * y₂ - 12 * a₁ := by linarith only [ha4_mid, ha4_val, hy3_val]
          have ha5_val : a₅ = 6 * y₂ - 15 * a₁ := by linarith only [hy4_def, ha4_val, hy4_val]
          rw [cdfHalf_mid (by linarith only [hy2_gt, hy23, hy34]) hy4_mid,
            momHalf_mid (by linarith only [hy2_gt, hy23, hy34]) hy4_mid,
            hy4_val, ha5_val] at hC5
          let Q := 1200 * y₂ - 348
          let P := 152 * y₂ ^ 2 + 120 * y₂ - 67
          have hQP : Q * a₁ = P := by dsimp only [Q, P]; linear_combination -16 * hC5 - 54 * hE2
          have hzero : Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * P +
              32 * P ^ 2 + 12 * Q * P = 0 := by
            calc
              Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * P + 32 * P ^ 2 + 12 * Q * P
                = Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * (Q * a₁) +
                    32 * (Q * a₁) ^ 2 + 12 * Q * (Q * a₁) := by rw [← hQP]
              _ = Q ^ 2 * (8 * y₂ ^ 2 - 48 * a₁ * y₂ + 32 * a₁ ^ 2 + 12 * a₁ - 1) := by ring
              _ = 0 := by rw [hE2, mul_zero]
          have hid : Q ^ 2 * (8 * y₂ ^ 2 - 1) - 48 * y₂ * Q * P +
              32 * P ^ 2 + 12 * Q * P =
              256 * (512 * (3 / 4 - y₂) ^ 4 + 4192 * (y₂ - 1 / 2) * (3 / 4 - y₂) ^ 3 +
                9456 * (y₂ - 1 / 2) ^ 2 * (3 / 4 - y₂) ^ 2 + 2287 * (y₂ - 1 / 2) ^ 4 +
                (y₂ - 1 / 2) ^ 2 * (16 * (3 / 4 - y₂) - 59 * (y₂ - 1 / 2)) ^ 2) := by
            dsimp only [Q, P]; ring
          have hpos := quartic_pos_of_nonneg (u := y₂ - 1 / 2) (v := 3 / 4 - y₂)
            (c₀ := 512) (c₁ := 4192) (c₂ := 9456) (c₃ := 0) (c₄ := 2287)
            (by linarith only [hy2_gt]) (by linarith only [hy2_lt34]) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have hsq_nn : 0 ≤ (y₂ - 1 / 2) ^ 2 * (16 * (3 / 4 - y₂) - 59 * (y₂ - 1 / 2)) ^ 2 := by
            positivity
          linarith only [hzero, hid, hpos, hsq_nn]
        · have hy4_gt1 : 1 < y₄ := not_le.mp hy4_mid
          set b₁ := 3 / 2 - a₅ with hb1_def
          rw [cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le] at hC5
          have hy4_b1 : y₄ = 3 / 2 - 2 * b₁ := by
            have ha5_eq : a₅ = (3 / 2 + y₄) / 2 :=
              last_ge_one_aux (by linarith only [hIoo5.2, h45, hy4_def]) hC5
            linarith only [ha5_eq, hb1_def]
          have ha4_b1 : a₄ = 3 / 2 - 3 * b₁ := by linarith only [hy4_def, hy4_b1, hb1_def]
          have ha3_ab : a₃ = 3 / 4 + (3 / 2) * (a₁ - b₁) := by
            linarith only [ha3_mid, hy2_def, hy3_def, ha2_eq, ha4_b1]
          have hy2_ab : y₂ = 3 / 8 + (9 * a₁ - 3 * b₁) / 4 := by
            linarith only [hy2_def, ha2_eq, ha3_ab]
          have hy3_ab : y₃ = 3 / 2 - (3 / 8 + (9 * b₁ - 3 * a₁) / 4) := by
            linarith only [hy3_def, ha3_ab, ha4_b1]
          rw [cdfHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
            momHalf_mid (by linarith only [hy2_gt, hy23]) hy3_mid,
            cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le, ha4_b1, hy4_b1] at hC4
          have hEb : 8 * (3 / 8 + (9 * b₁ - 3 * a₁) / 4) ^ 2 -
              48 * b₁ * (3 / 8 + (9 * b₁ - 3 * a₁) / 4) + 32 * b₁ ^ 2 + 12 * b₁ - 1 = 0 := by
            rw [hy3_ab] at hC4; linear_combination 16 * hC4
          rw [hy2_ab] at hE2
          have hdiff : (a₁ - b₁) * (12 - 40 * (a₁ + b₁)) = 0 := by
            linear_combination hE2 - hEb
          have hab_eq : a₁ = b₁ := by
            rcases mul_eq_zero.mp hdiff with h1 | h2
            · linarith only [h1]
            · have hb_sub : b₁ = 3 / 10 - a₁ := by linarith only [h2]
              have hd_lo : -1 / 15 ≤ a₁ - b₁ := by linarith only [hy2_gt, hy2_ab, hb_sub]
              have hd_hi : a₁ - b₁ ≤ 1 / 15 := by linarith only [hy3_mid, hy3_ab, hb_sub]
              have hd_sq : (a₁ - b₁) ^ 2 ≤ 1 / 225 := by nlinarith only [hd_lo, hd_hi]
              have hsum_eq : 4 / 25 - 20 * (a₁ - b₁) ^ 2 = 0 := by
                have hsum := congrArg₂ (· + ·) hE2 hEb
                rw [add_zero] at hsum
                rw [hb_sub] at hsum ⊢
                linear_combination hsum
              linarith only [hd_sq, hsum_eq]
          rw [← hab_eq] at hE2
          have hsq44 : (44 * a₁ - 3) ^ 2 = 20 := by linear_combination -88 * hE2
          have hsq_rt : (44 * a₁ - 3) ^ 2 = (2 * Real.sqrt 5) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num), hsq44]; norm_num
          have ha1_gt : 1 / 12 < a₁ := by linarith only [hy2_gt, hy2_ab, hab_eq]
          have ha1_val : a₁ = (3 + 2 * Real.sqrt 5) / 44 := by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_rt with h1 | h2
            · linarith only [h1]
            · linarith only [h2, ha1_gt, Real.sqrt_nonneg 5]
          have ha2_val : a₂ = 3 * (3 + 2 * Real.sqrt 5) / 44 := by rw [ha2_eq, ha1_val]; ring
          have ha3_val : a₃ = 3 / 4 := by rw [ha3_ab, ← hab_eq]; ring
          have ha4_val : a₄ = (57 - 6 * Real.sqrt 5) / 44 := by
            rw [ha4_b1, ← hab_eq, ha1_val]; ring
          have ha5_val : a₅ = (63 - 2 * Real.sqrt 5) / 44 := by
            have : a₅ = 3 / 2 - b₁ := by linarith only [hb1_def]
            rw [this, ← hab_eq, ha1_val]; ring
          rw [hα_eq, optimalFiveCodebook_def, ha1_val, ha2_val, ha3_val, ha4_val, ha5_val]
      · have hy3_gt1 : 1 < y₃ := not_le.mp hy3_mid
        set b₁ := 3 / 2 - a₅ with hb1_def
        have hb1_pos : 0 < b₁ := by linarith only [hIoo5.2, hb1_def]
        have hy4_gt1 : 1 < y₄ := by linarith only [hy3_gt1, hy34]
        rw [cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le] at hC5
        have hy4_b1 : y₄ = 3 / 2 - 2 * b₁ := by
          have ha5_eq : a₅ = (3 / 2 + y₄) / 2 :=
            last_ge_one_aux (by linarith only [hIoo5.2, h45, hy4_def]) hC5
          linarith only [ha5_eq, hb1_def]
        have ha4_b1 : a₄ = 3 / 2 - 3 * b₁ := by linarith only [hy4_def, hy4_b1, hb1_def]
        rw [cdfHalf_ge_one hy3_gt1.le, momHalf_ge_one hy3_gt1.le,
          cdfHalf_ge_one hy4_gt1.le, momHalf_ge_one hy4_gt1.le, ha4_b1, hy4_b1] at hC4
        have hdiff4 : 3 / 2 - 2 * b₁ - y₃ ≠ 0 := by linarith only [hy34, hy4_b1]
        have hy3_b1 : y₃ = 3 / 2 - 4 * b₁ :=
          mul_right_cancel₀ hdiff4 (by linear_combination -4 * hC4)
        have ha3_b1 : a₃ = 3 / 2 - 5 * b₁ := by linarith only [hy3_def, hy3_b1, ha4_b1]
        have hy2_sub : y₂ = 3 / 4 + (3 * a₁ - 5 * b₁) / 2 := by
          linarith only [hy2_def, ha2_eq, ha3_b1]
        rw [cdfHalf_mid hy2_gt.le (by linarith only [hy2_lt34]),
          momHalf_mid hy2_gt.le (by linarith only [hy2_lt34]),
          cdfHalf_ge_one hy3_gt1.le, momHalf_ge_one hy3_gt1.le, ha3_b1, hy3_b1] at hC3
        have hE1' : 8 * (3 / 4 + (5 * b₁ - 3 * a₁) / 2) ^ 2 -
            80 * b₁ * (3 / 4 + (5 * b₁ - 3 * a₁) / 2) + 96 * b₁ ^ 2 + 20 * b₁ - 1 = 0 := by
          rw [hy2_sub] at hC3; linear_combination 16 * hC3
        have hE2' : 8 * (3 / 4 + (3 * a₁ - 5 * b₁) / 2) ^ 2 -
            48 * a₁ * (3 / 4 + (3 * a₁ - 5 * b₁) / 2) + 32 * a₁ ^ 2 + 12 * a₁ - 1 = 0 := by
          rwa [hy2_sub] at hE2
        exact (five_means_no_two_left_one_right hb1_pos
          (by linarith only [hy3_gt1, hy3_b1]) (by linarith only [hy1_lt, hy1_eq])
          hE1' hE2').elim

private lemma eq_of_isOptimalQuantizer_five {α : Finset ℝ}
    (hopt : IsOptimalNMeans 5 (overlapUniformMeasure (1 / 2)) α) :
    α = optimalFiveCodebook := by
  have hcard : α.card = 5 := card_eq_of_isOptimalQuantizer_half hopt
  let c := α.orderEmbOfFin hcard
  by_cases hmid : c 2 ≤ 3 / 4
  · exact eq_of_isOptimalQuantizer_five_le hopt hmid
  · let α' := α.image fun x : ℝ ↦ 3 / 2 - x
    have hopt' : IsOptimalNMeans 5 (overlapUniformMeasure (1 / 2)) α' :=
      isOptimalQuantizer_reflect hopt
    have hcard' : α'.card = 5 := card_eq_of_isOptimalQuantizer_half hopt'
    have hmono : StrictMono (fun j : Fin 5 ↦ 3 / 2 - c ⟨4 - j.1, by omega⟩) := by
      intro i j hij
      dsimp only
      have hlt : c ⟨4 - j.1, by omega⟩ < c ⟨4 - i.1, by omega⟩ :=
        c.strictMono (Fin.mk_lt_mk.mpr (by omega))
      linarith
    have hc' : α'.orderEmbOfFin hcard' = OrderEmbedding.ofStrictMono _ hmono := by
      symm
      refine Finset.orderEmbOfFin_unique' hcard' fun j ↦ ?_
      exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem α hcard ⟨4 - j.1, by omega⟩)
    have hmid' : (α'.orderEmbOfFin (card_eq_of_isOptimalQuantizer_half hopt')) 2 ≤ 3 / 4 := by
      have hv2 : (α'.orderEmbOfFin hcard') 2 = 3 / 2 - c 2 := by rw [hc']; rfl
      change (α'.orderEmbOfFin hcard') 2 ≤ 3 / 4
      rw [hv2]
      linarith
    have heq' : α' = optimalFiveCodebook := eq_of_isOptimalQuantizer_five_le hopt' hmid'
    have hinvol : α'.image (fun x : ℝ ↦ 3 / 2 - x) = α := by
      dsimp only [α']
      rw [Finset.image_image]
      have hid : ((fun x : ℝ ↦ 3 / 2 - x) ∘ fun x : ℝ ↦ 3 / 2 - x) = id := by
        ext x; simp
      rw [hid, Finset.image_id]
    rw [← hinvol, heq',
      (isSymmetricCodebook_iff optimalFiveCodebook).mp isSymmetricCodebook_optimalFiveCodebook]

/-- **Proposition 3.5**: Unconditional optimality and uniqueness of
`optimalFiveCodebook` as the optimal set of $5$-means for `overlapUniformMeasure (1 / 2)`, with
exact $5$-th quantization error $V_5 = (109 - 30\sqrt{5}) / 5808$. -/
theorem prop4_five_means :
    IsOptimalNMeans 5 (overlapUniformMeasure (1 / 2)) optimalFiveCodebook ∧
      quantizationError 5 (overlapUniformMeasure (1 / 2)) = (109 - 30 * Real.sqrt 5) / 5808 ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 5 (overlapUniformMeasure (1 / 2)) α →
        α = optimalFiveCodebook := by
  obtain ⟨α₀, hopt₀, -⟩ :=
    exists_isOptimalNMeans_overlapUniform (p := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 5)
  rw [eq_of_isOptimalQuantizer_five hopt₀] at hopt₀
  exact ⟨hopt₀,
    hopt₀.distortionError_eq_quantizationError.symm.trans distortionError_optimalFiveCodebook,
    fun _ hopt ↦ eq_of_isOptimalQuantizer_five hopt⟩

end Papers.arxiv_2207_14152

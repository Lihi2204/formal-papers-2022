module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, "Matern Cluster Process with Holes at the Cluster Centers", arXiv:2210.06065
   (v1), https://arxiv.org/abs/2210.06065. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_06065.Defs
public import Papers.arxiv_2210_06065.DistanceDistributions
public import Papers.arxiv_2210_06065.IntersectionVolume
public import Papers.arxiv_2210_06065.PointProcessProperties
public import Papers.arxiv_2210_06065.RadialLaw

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.EuclideanSpace

/-!
# Unconditional Contact Distance Distributions and PGFL Theorems for 3D MCP and MCP-H

Unconditional contact distance distributions, ball-count probability generating functions (PGFs),
exact MCP-H domination bounds, radial PGFL reductions, Bochner expectation PGFLs, and concrete
non-vacuity witnesses for Section IV of `arXiv:2210.06065v1` (`MCPHole_Arxiv.tex`, Eqs. (1),
(10)–(24)).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2210_06065

noncomputable section

/-! ### 1. Single-Cluster CDF and Eq. (1) Radial Density Identities -/

/-- Nonnegativity of `mcpCondCdf R v r` for `0 < R`, `0 ≤ v`, and `0 ≤ r`. -/
theorem mcpCondCdf_nonneg {R v r : ℝ} (hR : 0 < R) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    0 ≤ mcpCondCdf R v r := by
  rw [mcpCondCdf_eq_integral_mcpCondPdf hR hv hr]
  exact intervalIntegral.integral_nonneg hr fun _ _ ↦ mcpCondPdf_nonneg hR hv

/-- Nonnegativity of `mcphUpperCondCdf R r₀ v r` for `0 < r₀ < R`, `0 ≤ v`, and `0 ≤ r`. -/
theorem mcphUpperCondCdf_nonneg {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    0 ≤ mcphUpperCondCdf R r₀ v r := by
  rw [mcphUpperCondCdf_eq_integral_mcphUpperCondPdf hr₀ hR hv hr]
  exact intervalIntegral.integral_nonneg hr fun _ _ ↦ mcphUpperCondPdf_nonneg hr₀ hR hv

/-- **Eq. (1) radial pushforward density at the origin**: for `0 < R`, the norm `‖y‖` of a
uniform point distributed under `TauCeti.Probability.uniformBallMeasure 0 R` has Lebesgue density
`3 * r ^ 2 / R ^ 3` on `[0, R)`. -/
theorem map_norm_uniformBallMeasure_zero_eq_withDensity {R : ℝ} (hR : 0 < R) :
    (TauCeti.Probability.uniformBallMeasure (0 : E3) R).map (fun y : E3 ↦ ‖y‖) =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (if 0 ≤ r ∧ r < R then 3 * r ^ 2 / R ^ 3 else 0)) := by
  rw [map_norm_uniformBallMeasure_eq_withDensity hR]
  congr 1; ext r
  rw [norm_zero, mcpCondPdf_def]
  simp only [hR.le, ↓reduceIte, sub_zero, add_zero]
  split_ifs with h1 h2
  · rfl
  · linarith [h2.1, h2.2]
  · rfl

private lemma ite_of_true {P : Prop} [Decidable P] {a b : ℝ} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_of_false {P : Prop} [Decidable P] {a b : ℝ} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma measurable_mcpCondPdf (R v : ℝ) : Measurable (mcpCondPdf R v) := by
  have heq : mcpCondPdf R v = fun r : ℝ ↦
      if v ≤ R then
        if r ∈ Ico (0 : ℝ) (R - v) then 3 * r ^ 2 / R ^ 3
        else if r ∈ Ico (R - v) (R + v) then
          (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
        else 0
      else
        if r ∈ Ico (v - R) (R + v) then
          (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
        else 0 := by
    ext r; simp [mcpCondPdf_def]
  rw [heq]
  by_cases hvR : v ≤ R
  · simp only [hvR, ↓reduceIte]
    exact Measurable.ite measurableSet_Ico (by fun_prop)
      (Measurable.ite measurableSet_Ico (by fun_prop) measurable_const)
  · simp only [hvR, ↓reduceIte]
    exact Measurable.ite measurableSet_Ico (by fun_prop) measurable_const

private lemma measurable_mcphUpperCondPdf (R r₀ v : ℝ) :
    Measurable (mcphUpperCondPdf R r₀ v) := by
  let pdfBall : ℝ → ℝ := fun r ↦ 3 * r ^ 2 / (R ^ 3 - r₀ ^ 3)
  let pdfCap : ℝ → ℝ := fun r ↦ (3 * r * (R - v + r) * (R + v - r)) / (4 * v * (R ^ 3 - r₀ ^ 3))
  let pdfDiff : ℝ → ℝ :=
    fun r ↦ (3 * r ^ 2 - (3 * r / (4 * v)) * (r₀ - v + r) * (r₀ + v - r)) / (R ^ 3 - r₀ ^ 3)
  let pdfBand : ℝ → ℝ := fun r ↦ (3 / 4) * (r * (R ^ 2 - r₀ ^ 2)) / ((R ^ 3 - r₀ ^ 3) * v)
  have hmBall : Measurable pdfBall := by fun_prop
  have hmCap : Measurable pdfCap := by fun_prop
  have hmDiff : Measurable pdfDiff := by fun_prop
  have hmBand : Measurable pdfBand := by fun_prop
  have heq : mcphUpperCondPdf R r₀ v = fun r : ℝ ↦
      if v < min r₀ ((R - r₀) / 2) then
        if r ∈ Ico (r₀ - v) (r₀ + v) then pdfDiff r
        else if r ∈ Ico (v + r₀) (R - v) then pdfBall r
        else if r ∈ Ico (R - v) (R + v) then pdfCap r
        else 0
      else if v < r₀ then
        if r ∈ Ico (r₀ - v) (R - v) then pdfDiff r
        else if r ∈ Ico (R - v) (r₀ + v) then pdfBand r
        else if r ∈ Ico (r₀ + v) (R + v) then pdfCap r
        else 0
      else if v < max r₀ ((R - r₀) / 2) then
        if r ∈ Ico 0 (v - r₀) ∪ Ico (v + r₀) (R - v) then pdfBall r
        else if r ∈ Ico (v - r₀) (v + r₀) then pdfDiff r
        else if r ∈ Ico (R - v) (R + v) then pdfCap r
        else 0
      else if v < (R + r₀) / 2 then
        if r ∈ Ico 0 (v - r₀) then pdfBall r
        else if r ∈ Ico (v - r₀) (R - v) then pdfDiff r
        else if r ∈ Ico (R - v) (v + r₀) then pdfBand r
        else if r ∈ Ico (v + r₀) (R + v) then pdfCap r
        else 0
      else if v < R then
        if r ∈ Ico 0 (R - v) then pdfBall r
        else if r ∈ Ico (R - v) (v - r₀) ∪ Ico (v + r₀) (R + v) then pdfCap r
        else if r ∈ Ico (v - r₀) (v + r₀) then pdfBand r
        else 0
      else
        if r ∈ Ico (v - R) (v - r₀) ∪ Ico (v + r₀) (R + v) then pdfCap r
        else if r ∈ Ico (v - r₀) (v + r₀) then pdfBand r
        else 0 := by
    ext r; simp [mcphUpperCondPdf_def, pdfBall, pdfCap, pdfDiff, pdfBand]
  rw [heq]
  by_cases h1 : v < min r₀ ((R - r₀) / 2)
  · simp only [h1, ↓reduceIte]
    exact Measurable.ite measurableSet_Ico hmDiff
      (Measurable.ite measurableSet_Ico hmBall
        (Measurable.ite measurableSet_Ico hmCap measurable_const))
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v < r₀
    · simp only [h2, ↓reduceIte]
      exact Measurable.ite measurableSet_Ico hmDiff
        (Measurable.ite measurableSet_Ico hmBand
          (Measurable.ite measurableSet_Ico hmCap measurable_const))
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v < max r₀ ((R - r₀) / 2)
      · simp only [h3, ↓reduceIte]
        exact Measurable.ite (measurableSet_Ico.union measurableSet_Ico) hmBall
          (Measurable.ite measurableSet_Ico hmDiff
            (Measurable.ite measurableSet_Ico hmCap measurable_const))
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v < (R + r₀) / 2
        · simp only [h4, ↓reduceIte]
          exact Measurable.ite measurableSet_Ico hmBall
            (Measurable.ite measurableSet_Ico hmDiff
              (Measurable.ite measurableSet_Ico hmBand
                (Measurable.ite measurableSet_Ico hmCap measurable_const)))
        · simp only [h4, ↓reduceIte]
          by_cases h5 : v < R
          · simp only [h5, ↓reduceIte]
            exact Measurable.ite measurableSet_Ico hmBall
              (Measurable.ite (measurableSet_Ico.union measurableSet_Ico) hmCap
                (Measurable.ite measurableSet_Ico hmBand measurable_const))
          · simp only [h5, ↓reduceIte]
            exact Measurable.ite (measurableSet_Ico.union measurableSet_Ico) hmCap
              (Measurable.ite measurableSet_Ico hmBand measurable_const)

private lemma hasFiniteIntegral_of_map_eq_withDensity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {φ : α → ℝ} (hφ : AEMeasurable φ μ)
    {f : ℝ → ℝ} (hf_nn : ∀ r, 0 ≤ f r)
    (hmap : μ.map φ = volume.withDensity (fun r ↦ ENNReal.ofReal (f r))) :
    HasFiniteIntegral f volume := by
  rw [HasFiniteIntegral, lintegral_eNorm_of_nonneg hf_nn, ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, ← hmap,
    Measure.map_apply_of_aemeasurable hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  exact ENNReal.one_lt_top

private lemma toReal_withDensity_ofReal_Iic {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_nn : ∀ u, 0 ≤ f u) (hf_neg : ∀ u < 0, f u = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    ((volume.withDensity (fun u ↦ ENNReal.ofReal (f u))) (Iic r)).toReal =
      ∫ u in (0 : ℝ)..r, f u := by
  rw [withDensity_apply _ measurableSet_Iic]
  have hsplit : Iic r = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) r := by
    ext u; simp only [mem_Iic, mem_union, mem_Ioc]
    exact ⟨fun hu ↦ (le_or_gt u 0).imp id (fun h ↦ ⟨h, hu⟩),
      fun h ↦ h.elim (fun h0 ↦ h0.trans hr) (fun h1 ↦ h1.2)⟩
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd (h1.out.trans_lt h2.1) (lt_irrefl _)
  have hnull : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (f u) = 0 := by
    have hae : (fun u ↦ ENNReal.ofReal (f u)) =ᵐ[volume.restrict (Iic (0 : ℝ))] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu hne
      simp [hf_neg u (lt_of_le_of_ne hu hne)]
    rw [lintegral_congr_ae hae, lintegral_zero]
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj, hnull, zero_add,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
    ← intervalIntegral.integral_of_le hr,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hr fun u _ ↦ hf_nn u)]

private lemma mcpCondPdf_eq_zero_of_lt_zero {R v u : ℝ} (hu : u < 0) :
    mcpCondPdf R v u = 0 := by
  rw [mcpCondPdf_def]
  split_ifs with hv h1 h2 h3 <;> first | rfl | linarith

private lemma mcphUpperCondPdf_eq_zero_of_lt_zero {R r₀ v u : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) (hu : u < 0) :
    mcphUpperCondPdf R r₀ v u = 0 := by
  rw [mcphUpperCondPdf_def]; dsimp only
  by_cases h1 : v < min r₀ ((R - r₀) / 2)
  · have hlt : v < r₀ := lt_of_lt_of_le h1 (min_le_left _ _)
    have hmid : v < (R - r₀) / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
    rw [ite_of_true h1]; split_ifs <;> linarith
  · rw [ite_of_false h1]
    by_cases h2 : v < r₀
    · have hhalf : (R - r₀) / 2 ≤ v := le_of_not_gt fun hlt ↦ h1 (lt_min h2 hlt)
      rw [ite_of_true h2]; split_ifs <;> linarith
    · rw [ite_of_false h2]
      by_cases h3 : v < max r₀ ((R - r₀) / 2)
      · have hhalf : v < (R - r₀) / 2 := (lt_max_iff.mp h3).resolve_left h2
        rw [ite_of_true h3]; split_ifs with ha hb hc
        · rcases ha with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        · linarith [hb.1]
        · linarith [hc.1, hhalf]
        · rfl
      · rw [ite_of_false h3]
        by_cases h4 : v < (R + r₀) / 2
        · rw [ite_of_true h4]; split_ifs <;> linarith
        · rw [ite_of_false h4]
          by_cases h5 : v < R
          · rw [ite_of_true h5]; split_ifs with ha hb hc
            · linarith [ha.1]
            · rcases hb with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
            · linarith [hc.1]
            · rfl
          · rw [ite_of_false h5]; split_ifs with ha hb
            · rcases ha with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
            · linarith [hb.1]
            · rfl

/-- Translated single-cluster distance CDF for 3D MCP (`TauCeti.Probability.uniformBallMeasure`).
-/
theorem prob_norm_add_uniformBallMeasure_le_eq_mcpCondCdf
    {x : E3} {R : ℝ} (hR : 0 < R) (r : ℝ) :
    ((TauCeti.Probability.uniformBallMeasure (0 : E3) R) {y : E3 | ‖y + x‖ ≤ r}).toReal =
      mcpCondCdf R ‖x‖ r := by
  by_cases hr : r < 0
  · have hemp : {y : E3 | ‖y + x‖ ≤ r} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le (norm_nonneg _)
    rw [hemp, measure_empty, ENNReal.toReal_zero, mcpCondCdf_def]
    split_ifs <;> first | rfl | linarith [norm_nonneg x]
  · have hr0 : 0 ≤ r := not_lt.mp hr
    let := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (c := (0 : E3)) hR.le
    have hint : Integrable (mcpCondPdf R ‖x‖) volume :=
      ⟨(measurable_mcpCondPdf R ‖x‖).aestronglyMeasurable,
        hasFiniteIntegral_of_map_eq_withDensity
          (continuous_norm.comp (continuous_add_const x)).measurable.aemeasurable
          (fun u ↦ mcpCondPdf_nonneg hR (norm_nonneg x))
          (map_norm_add_uniformBallMeasure_eq_withDensity hR)⟩
    have hpre : {y : E3 | ‖y + x‖ ≤ r} = (fun y : E3 ↦ ‖y + x‖) ⁻¹' Iic r := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) measurableSet_Iic,
      map_norm_add_uniformBallMeasure_eq_withDensity hR,
      toReal_withDensity_ofReal_Iic hint (fun u ↦ mcpCondPdf_nonneg hR (norm_nonneg x))
        (fun u hu ↦ mcpCondPdf_eq_zero_of_lt_zero hu) hr0,
      ← mcpCondCdf_eq_integral_mcpCondPdf hR (norm_nonneg x) hr0]

/-- Translated single-cluster distance CDF for 3D MCP-H (`uniformAnnulusMeasure 0 R r₀`). -/
theorem prob_norm_add_uniformAnnulusMeasure_le_eq_mcphUpperCondCdf
    {x : E3} {R r₀ : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) (r : ℝ) :
    ((uniformAnnulusMeasure (0 : E3) R r₀) {y : E3 | ‖y + x‖ ≤ r}).toReal =
      mcphUpperCondCdf R r₀ ‖x‖ r := by
  by_cases hr : r < 0
  · have hemp : {y : E3 | ‖y + x‖ ≤ r} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le (norm_nonneg _)
    rw [hemp, measure_empty, ENNReal.toReal_zero, mcphUpperCondCdf_def]; dsimp only
    have hml : min r₀ ((R - r₀) / 2) ≤ r₀ := min_le_left _ _
    split_ifs <;> first | rfl | linarith [norm_nonneg x]
  · have hr0 : 0 ≤ r := not_lt.mp hr
    let := isProbabilityMeasure_uniformAnnulusMeasure (x := (0 : E3)) hr₀.le hR
    have hint : Integrable (mcphUpperCondPdf R r₀ ‖x‖) volume :=
      ⟨(measurable_mcphUpperCondPdf R r₀ ‖x‖).aestronglyMeasurable,
        hasFiniteIntegral_of_map_eq_withDensity
          (continuous_norm.comp (continuous_add_const x)).measurable.aemeasurable
          (fun u ↦ mcphUpperCondPdf_nonneg hr₀ hR (norm_nonneg x))
          (map_norm_add_uniformAnnulusMeasure_eq_withDensity hr₀ hR)⟩
    have hpre : {y : E3 | ‖y + x‖ ≤ r} = (fun y : E3 ↦ ‖y + x‖) ⁻¹' Iic r := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) measurableSet_Iic,
      map_norm_add_uniformAnnulusMeasure_eq_withDensity hr₀ hR,
      toReal_withDensity_ofReal_Iic hint (fun u ↦ mcphUpperCondPdf_nonneg hr₀ hR (norm_nonneg x))
        (fun u hu ↦ mcphUpperCondPdf_eq_zero_of_lt_zero hr₀ hR (norm_nonneg x) hu) hr0,
      ← mcphUpperCondCdf_eq_integral_mcphUpperCondPdf hr₀ hR (norm_nonneg x) hr0]

/-! ### 2. Shared Radial, Ball-Count, and Void-Probability Helpers -/

private lemma measurable_volumeReal_ball_inter (K : E3 → Set E3)
    (hK : MeasurableSet {p : E3 × E3 | p.2 ∈ K p.1}) (r : ℝ) :
    Measurable fun v : ℝ ↦
      if 0 ≤ v then volume.real (Metric.ball (0 : E3) r ∩ K (EuclideanSpace.single 0 v))
      else 0 := by
  let E : Set (E3 × E3) := {p : E3 × E3 | p.2 ∈ Metric.ball (0 : E3) r ∧ p.2 ∈ K p.1}
  have hE : MeasurableSet E :=
    (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter hK
  have hvol : Measurable fun z : E3 ↦ volume.real (Metric.ball (0 : E3) r ∩ K z) := by
    have heq : (fun z : E3 ↦ volume (Metric.ball (0 : E3) r ∩ K z)) =
        fun z : E3 ↦ ∫⁻ y : E3, E.indicator 1 (z, y) ∂volume := by
      ext z
      have hsec : (fun y : E3 ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y)) =
          (Metric.ball (0 : E3) r ∩ K z).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : E3) r ∩ K z
        · exact (Set.indicator_of_mem (show (z, y) ∈ E from hy) (fun _ ↦ (1 : ℝ≥0∞))).trans
            (Set.indicator_of_mem hy (fun _ ↦ (1 : ℝ≥0∞))).symm
        · exact (Set.indicator_of_notMem (show (z, y) ∉ E from hy) (fun _ ↦ (1 : ℝ≥0∞))).trans
            (Set.indicator_of_notMem hy (fun _ ↦ (1 : ℝ≥0∞))).symm
      have hm : MeasurableSet (Metric.ball (0 : E3) r ∩ K z) :=
        Metric.isOpen_ball.measurableSet.inter (hK.preimage (measurable_const.prodMk measurable_id))
      change volume (Metric.ball (0 : E3) r ∩ K z) =
        ∫⁻ y : E3, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y) ∂volume
      rw [hsec, lintegral_indicator_const hm (1 : ℝ≥0∞), one_mul]
    exact (heq ▸ (measurable_one.indicator hE).lintegral_prod_right').ennreal_toReal
  exact Measurable.ite measurableSet_Ici (hvol.comp (EuclideanSpace.measurable_single 0))
    measurable_const

private lemma norm_single_zero (v : ℝ) : ‖(EuclideanSpace.single 0 v : E3)‖ = |v| := by
  have h1 : ‖(EuclideanSpace.single 0 v : E3)‖ ^ 2 = v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [← abs_norm, ← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, h1]

private lemma measurableSet_sub_lt (a : ℝ) : MeasurableSet {v : ℝ | a < v} :=
  measurableSet_Ioi

private lemma measurableSet_lt_sub (a : ℝ) : MeasurableSet {v : ℝ | a < -v} := by
  have : {v : ℝ | a < -v} = Iio (-a) := by ext v; simp [lt_neg]
  rw [this]; exact measurableSet_Iio

private lemma measurable_mcpCondCdf_v {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    Measurable (fun v ↦ mcpCondCdf R v r) := by
  have hK : MeasurableSet {p : E3 × E3 | p.2 ∈ Metric.ball p.1 R} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have hm := (measurable_volumeReal_ball_inter (fun x ↦ Metric.ball x R) hK r).div_const
    ((4 / 3) * Real.pi * R ^ 3)
  have hnonneg : Measurable fun v : ℝ ↦ if 0 ≤ v then mcpCondCdf R v r else 0 := by
    convert hm using 1
    ext v
    by_cases hv : 0 ≤ v
    · have hn : ‖(EuclideanSpace.single 0 v : E3)‖ = v := by
        rw [norm_single_zero, abs_of_nonneg hv]
      simp only [hv, ↓reduceIte, volume_real_ball_inter_ball_div_eq_mcpCondCdf hR hr, hn]
    · simp only [hv, ↓reduceIte, zero_div]
  let f₁ : ℝ → ℝ := fun _ ↦ r ^ 3 / R ^ 3
  let f₂ : ℝ → ℝ := fun v ↦ sphereInterVol v r R / ((4 / 3) * Real.pi * R ^ 3)
  have hf₁ : Measurable f₁ := measurable_const
  have hf₂ : Measurable f₂ := by simp_rw [f₂, sphereInterVol_def]; fun_prop
  have hs1 : MeasurableSet {v : ℝ | r < R - v} := by
    convert measurableSet_lt_sub (r - R) using 1
    ext v; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hs2 : MeasurableSet {v : ℝ | r < R + v} := by
    convert measurableSet_sub_lt (r - R) using 1
    ext v; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hlt0 : Measurable fun v : ℝ ↦
      if r < R - v then f₁ v else if r < R + v then f₂ v else 1 :=
    Measurable.ite hs1 hf₁ (Measurable.ite hs2 hf₂ measurable_const)
  have heq : (fun v ↦ mcpCondCdf R v r) = fun v ↦
      if 0 ≤ v then (if 0 ≤ v then mcpCondCdf R v r else 0)
      else (if r < R - v then f₁ v else if r < R + v then f₂ v else 1) := by
    ext v
    by_cases hv : 0 ≤ v
    · simp [hv]
    · have hvlt : v < 0 := lt_of_not_ge hv
      simp only [hv, ↓reduceIte, mcpCondCdf_def, f₁, f₂, ite_of_true (hvlt.le.trans hR.le),
        ite_of_false (not_lt.mpr hr)]
  rw [heq]
  exact Measurable.ite measurableSet_Ici hnonneg hlt0

private lemma measurable_mcphUpperCondCdf_v {R r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r) :
    Measurable (fun v ↦ mcphUpperCondCdf R r₀ v r) := by
  have hK : MeasurableSet {p : E3 × E3 | p.2 ∈ Metric.ball p.1 R \ Metric.ball p.1 r₀} :=
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const).diff
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have hm := (measurable_volumeReal_ball_inter
    (fun x ↦ Metric.ball x R \ Metric.ball x r₀) hK r).div_const
    ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))
  have hnonneg : Measurable fun v : ℝ ↦ if 0 ≤ v then mcphUpperCondCdf R r₀ v r else 0 := by
    convert hm using 1
    ext v
    by_cases hv : 0 ≤ v
    · have hn : ‖(EuclideanSpace.single 0 v : E3)‖ = v := by
        rw [norm_single_zero, abs_of_nonneg hv]
      simp only [hv, ↓reduceIte, volume_real_ball_inter_annulus_div_eq_mcphUpperCondCdf hr₀ hR hr,
        hn]
    · simp only [hv, ↓reduceIte, zero_div]
  let volAnn : ℝ := (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)
  let g₁ : ℝ → ℝ := fun v ↦ ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
  let g₂ : ℝ → ℝ := fun _ ↦ (r ^ 3 - r₀ ^ 3) / (R ^ 3 - r₀ ^ 3)
  let g₃ : ℝ → ℝ := fun v ↦ (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
  let g₄ : ℝ → ℝ := fun v ↦ (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
  have hg₁ : Measurable g₁ := by simp_rw [g₁, sphereInterVol_def]; fun_prop
  have hg₂ : Measurable g₂ := measurable_const
  have hg₃ : Measurable g₃ := by simp_rw [g₃, sphereInterVol_def]; fun_prop
  have hg₄ : Measurable g₄ := by simp_rw [g₄, sphereInterVol_def]; fun_prop
  have hs_r0m : MeasurableSet {v : ℝ | r < r₀ - v} := by
    convert measurableSet_lt_sub (r - r₀) using 1
    ext v; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hs_r0p : MeasurableSet {v : ℝ | r < r₀ + v} := by
    convert measurableSet_sub_lt (r - r₀) using 1
    ext v; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hs_Rm : MeasurableSet {v : ℝ | r < R - v} := by
    convert measurableSet_lt_sub (r - R) using 1
    ext v; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hs_Rp : MeasurableSet {v : ℝ | r < R + v} := by
    convert measurableSet_sub_lt (r - R) using 1
    ext v; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hs_vr0 : MeasurableSet {v : ℝ | r < v + r₀} := by
    convert measurableSet_sub_lt (r - r₀) using 1
    ext v; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hb₁ : Measurable fun v : ℝ ↦
      if r < r₀ - v then 0 else if r < r₀ + v then g₁ v
      else if r < R - v then g₂ v else if r < R + v then g₃ v else 1 :=
    Measurable.ite hs_r0m measurable_const
      (Measurable.ite hs_r0p hg₁
        (Measurable.ite hs_Rm hg₂ (Measurable.ite hs_Rp hg₃ measurable_const)))
  have hb₂ : Measurable fun v : ℝ ↦
      if r < r₀ - v then 0 else if r < R - v then g₁ v
      else if r < r₀ + v then g₄ v else if r < R + v then g₃ v else 1 :=
    Measurable.ite hs_r0m measurable_const
      (Measurable.ite hs_Rm hg₁
        (Measurable.ite hs_r0p hg₄ (Measurable.ite hs_Rp hg₃ measurable_const)))
  have hb₃ : Measurable fun v : ℝ ↦
      if r < v + r₀ then g₁ v else if r < R - v then g₂ v else if r < R + v then g₃ v else 1 :=
    Measurable.ite hs_vr0 hg₁ (Measurable.ite hs_Rm hg₂ (Measurable.ite hs_Rp hg₃ measurable_const))
  have hlow : Measurable fun v : ℝ ↦
      if v < min r₀ ((R - r₀) / 2) then
        (if r < r₀ - v then 0 else if r < r₀ + v then g₁ v
         else if r < R - v then g₂ v else if r < R + v then g₃ v else 1)
      else if v < r₀ then
        (if r < r₀ - v then 0 else if r < R - v then g₁ v
         else if r < r₀ + v then g₄ v else if r < R + v then g₃ v else 1)
      else
        (if r < v + r₀ then g₁ v else if r < R - v then g₂ v
         else if r < R + v then g₃ v else 1) :=
    Measurable.ite measurableSet_Iio hb₁ (Measurable.ite measurableSet_Iio hb₂ hb₃)
  have heq : (fun v ↦ mcphUpperCondCdf R r₀ v r) = fun v ↦
      if 0 ≤ v then (if 0 ≤ v then mcphUpperCondCdf R r₀ v r else 0)
      else
        if v < min r₀ ((R - r₀) / 2) then
          (if r < r₀ - v then 0 else if r < r₀ + v then g₁ v
           else if r < R - v then g₂ v else if r < R + v then g₃ v else 1)
        else if v < r₀ then
          (if r < r₀ - v then 0 else if r < R - v then g₁ v
           else if r < r₀ + v then g₄ v else if r < R + v then g₃ v else 1)
        else
          (if r < v + r₀ then g₁ v else if r < R - v then g₂ v
           else if r < R + v then g₃ v else 1) := by
    ext v
    by_cases hv : 0 ≤ v
    · simp [hv]
    · have hvlt : v < 0 := lt_of_not_ge hv
      have hml : min r₀ ((R - r₀) / 2) ≤ r₀ := min_le_left _ _
      simp only [hv, ↓reduceIte, mcphUpperCondCdf_def, volAnn, g₁, g₂, g₃, g₄]
      by_cases hv1 : v < min r₀ ((R - r₀) / 2)
      · rw [ite_of_true hv1, ite_of_true hv1]
      · have hv2 : ¬ v < r₀ := fun h ↦ hv1 (lt_min h (by linarith))
        have hv3 : v < max r₀ ((R - r₀) / 2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        rw [ite_of_false hv1, ite_of_false hv1, ite_of_false hv2, ite_of_false hv2,
          ite_of_true hv3, ite_of_false (not_lt.mpr hr), ite_of_false (by linarith)]
  rw [heq]
  exact Measurable.ite measurableSet_Ici hnonneg hlow

private lemma integrable_compact_exp_cdf {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) {F : ℝ → ℝ}
    (hF_meas : Measurable F) (hF_nn : ∀ v, 0 ≤ F v) {B : ℝ} (_hB : 0 ≤ B)
    (hF_zero : ∀ v, B < v → F v = 0) :
    Integrable (fun z : E3 ↦ 1 - Real.exp (-M * c * F ‖z‖)) volume ∧
      IntegrableOn (fun v : ℝ ↦ (1 - Real.exp (-M * c * F v)) * v ^ 2) (Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun v ↦ 1 - Real.exp (-M * c * F v)
  have hg_meas : Measurable g :=
    measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul hF_meas))
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ by
    dsimp only [g]; rw [sub_nonneg, Real.exp_le_one_iff]
    have : 0 ≤ M * c * F v := mul_nonneg (mul_nonneg hM hc) (hF_nn v); linarith
  have hg_le : ∀ v, g v ≤ 1 := fun v ↦ by dsimp only [g]; linarith [Real.exp_pos (-M * c * F v)]
  have hg_zero : ∀ v, B < v → g v = 0 := fun v hv ↦ by
    dsimp only [g]
    have h0 : -M * c * F v = 0 := by rw [hF_zero v hv, mul_zero]
    rw [h0, Real.exp_zero, sub_self]
  have h1 : Integrable (fun z : E3 ↦ g ‖z‖) volume := by
    have heq : (fun z : E3 ↦ g ‖z‖) = (Metric.ball (0 : E3) (B + 1)).indicator (fun z ↦ g ‖z‖) := by
      ext z; by_cases hz : z ∈ Metric.ball (0 : E3) (B + 1)
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have hzn : B + 1 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        exact hg_zero ‖z‖ (by linarith)
    rw [heq, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
      (hg_meas.comp measurable_norm).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn ‖z‖)]; exact hg_le ‖z‖
  have h2 : IntegrableOn (fun v : ℝ ↦ g v * v ^ 2) (Ioi (0 : ℝ)) volume := by
    have heq : (Ioi (0 : ℝ)).indicator (fun v : ℝ ↦ g v * v ^ 2) =
        (Ioc (0 : ℝ) B).indicator (fun v : ℝ ↦ g v * v ^ 2) := by
      ext v; by_cases hv0 : 0 < v
      · by_cases hvB : v ≤ B <;> simp [hv0, hvB, (not_le.mp · |> hg_zero v)]
      · simp [hv0]
    rw [← integrable_indicator_iff measurableSet_Ioi, heq,
      integrable_indicator_iff measurableSet_Ioc]
    refine (integrableOn_const (C := B ^ 2)
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      (hg_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn v) (sq_nonneg v))]
    calc g v * v ^ 2 ≤ 1 * v ^ 2 := mul_le_mul_of_nonneg_right (hg_le v) (sq_nonneg v)
      _ = v ^ 2 := one_mul _
      _ ≤ B ^ 2 := pow_le_pow_left₀ hv.1.le hv.2 2
  exact ⟨h1, h2⟩

private lemma setIntegral_Ioi_split {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioi (0 : ℝ)) volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ v in Ioi a, h v = (∫ v in a..b, h v) + ∫ v in Ioi b, h v := by
  have hdisj : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd (h1.2.trans_lt h2) (lt_irrefl _)
  have hsub1 : Ioc a b ⊆ Ioi (0 : ℝ) := fun v hv ↦ lt_of_le_of_lt ha hv.1
  have hsub2 : Ioi b ⊆ Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (ha.trans hab)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_union hdisj measurableSet_Ioi
      (hh.mono_set hsub1) (hh.mono_set hsub2),
    intervalIntegral.integral_of_le hab]

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ v ∈ Ioo a b, f v = g v) :
    ∫ v in a..b, f v = ∫ v in a..b, g v := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with v hne hv
  exact h v ⟨hv.1, lt_of_le_of_ne hv.2 hne⟩

private lemma laplaceFunctional_cluster_radial_eq
    {P : Measure (PointConfig E3 × Measure E3)} {lamP M V r θ B : ℝ}
    (hlam : 0 ≤ lamP) (hM : 0 ≤ M) (hV : 0 < V) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    {K : E3 → Set E3} (_hmK : ∀ z : E3, MeasurableSet (K z))
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_nn : ∀ v, 0 ≤ F v)
    (hF_zero : ∀ v, B < v → F v = 0)
    (hvol : ∀ z : E3, volume.real (Metric.ball (0 : E3) r ∩ K z) / V = F ‖z‖)
    (hlap : P.laplaceFunctional Prod.snd (ballCountLaplaceTest r θ) =
      (ENNReal.expNeg (ENNReal.ofReal lamP * ∫⁻ z : E3,
        1 - (ENNReal.expNeg (ENNReal.ofReal (M / V) *
          ∫⁻ y in K z, 1 - (ENNReal.expNeg (ballCountLaplaceTest r θ y) : ℝ≥0∞)) : ℝ≥0∞)
        ∂volume) : ℝ≥0∞)) :
    P.laplaceFunctional Prod.snd (ballCountLaplaceTest r θ) =
      ENNReal.ofReal (Real.exp (-4 * Real.pi * lamP *
        ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-M * (1 - θ) * F v)) * v ^ 2)) := by
  have hθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hinner (z : E3) :
      1 - (ENNReal.expNeg (ENNReal.ofReal (M / V) *
        ∫⁻ y in K z, 1 - (ENNReal.expNeg (ballCountLaplaceTest r θ y) : ℝ≥0∞)) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-M * (1 - θ) * F ‖z‖)) := by
    rw [one_sub_expNeg_ballCountLaplaceTest r hθ0 hθ1,
      lintegral_indicator_const Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet, mul_comm]
    have hfin : volume (Metric.ball (0 : E3) r ∩ K z) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    have harg_nn : 0 ≤ M * (1 - θ) * F ‖z‖ := mul_nonneg (mul_nonneg hM hθ) (hF_nn ‖z‖)
    have harith : (1 - θ) * volume.real (Metric.ball (0 : E3) r ∩ K z) * (M / V) =
        M * (1 - θ) * F ‖z‖ := by
      rw [← hvol z]; field_simp [hV.ne']
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, ← ENNReal.ofReal_mul hθ,
      ← ENNReal.ofReal_mul (mul_nonneg hθ measureReal_nonneg), harith, expNeg_ofReal_eq harg_nn,
      ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one, neg_mul, neg_mul]
  rw [hlap]
  simp_rw [hinner]
  have hint := (integrable_compact_exp_cdf hM hθ hF_meas hF_nn hB hF_zero).1
  have hg_nn : ∀ z : E3, 0 ≤ 1 - Real.exp (-M * (1 - θ) * F ‖z‖) := fun z ↦ by
    rw [sub_nonneg, Real.exp_le_one_iff]; have :=
      mul_nonneg (mul_nonneg hM hθ) (hF_nn ‖z‖); linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nn),
    integral_radial_three (fun v ↦ 1 - Real.exp (-M * (1 - θ) * F v)),
    ← ENNReal.ofReal_mul hlam,
    expNeg_ofReal_eq (mul_nonneg hlam (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun v _ ↦
        mul_nonneg (by
          rw [sub_nonneg, Real.exp_le_one_iff]
          have := mul_nonneg (mul_nonneg hM hθ) (hF_nn v); linarith) (sq_nonneg v))))]
  congr 1; ring

private lemma integral_pow_ball_count_eq_of_laplaceFunctional
    {P : Measure (PointConfig E3 × Measure E3)} {Λ : PointConfig E3 → Measure E3}
    (hCox : IsCoxProcess P Prod.snd (Λ ∘ Prod.fst))
    (hlf : ∀ ω : PointConfig E3, IsLocallyFiniteMeasure (Λ ω))
    {r θ c : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 0 ≤ c)
    (hlap : P.laplaceFunctional Prod.snd (ballCountLaplaceTest r θ) = ENNReal.ofReal c) :
    ∫ p, θ ^ ⌊(p.2 (Metric.ball (0 : E3) r)).toNNReal⌋₊ ∂P = c := by
  let := hCox.isProbabilityMeasure
  have hae_nat : ∀ᵐ p ∂P, ∃ k : ℕ, p.2 (Metric.ball (0 : E3) r) = (k : ℝ≥0∞) := by
    refine hCox.ae_exists_eq_natCast Metric.isOpen_ball.measurableSet (ae_of_all _ fun p ↦ ?_)
    have : IsLocallyFiniteMeasure ((Λ ∘ Prod.fst) p) := hlf p.1
    exact Metric.isBounded_ball.measure_lt_top
  let f : PointConfig E3 × Measure E3 → ℝ :=
    fun p ↦ θ ^ ⌊(p.2 (Metric.ball (0 : E3) r)).toNNReal⌋₊
  have hf_meas : Measurable f :=
    measurable_const.pow (Nat.measurable_floor.comp
      (ENNReal.measurable_toNNReal.comp
        ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp measurable_snd)))
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ pow_nonneg hθ0 _
  have hf_int : Integrable f P :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hf_nonneg p)]; exact pow_le_one₀ hθ0 hθ1)
  have hae_eq : (fun p ↦ ENNReal.ofReal (f p)) =ᵐ[P]
      fun p ↦ (ENNReal.expNeg (∫⁻ y, ballCountLaplaceTest r θ y ∂p.2) : ℝ≥0∞) := by
    filter_upwards [hae_nat] with p ⟨k, hk⟩
    have hfloor : ⌊(p.2 (Metric.ball (0 : E3) r)).toNNReal⌋₊ = k := by rw [hk]; simp
    dsimp only [f]
    rw [hfloor, ballCountLaplaceTest_def,
      lintegral_indicator_const Metric.isOpen_ball.measurableSet, hk]
    by_cases h0 : θ = 0
    · subst h0; cases k <;> simp [ENNReal.top_mul]
    · have hpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
      have hlog : 0 ≤ -Real.log θ := neg_nonneg.mpr (Real.log_nonpos hpos.le hθ1)
      have hexp : -((-Real.log θ) * (k : ℝ)) = (k : ℝ) * Real.log θ := by ring
      simp only [h0, ↓reduceIte]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hlog,
        expNeg_ofReal_eq (mul_nonneg hlog (Nat.cast_nonneg k)), hexp,
        Real.exp_nat_mul, Real.exp_log hpos]
  have hlin : ENNReal.ofReal (∫ p, f p ∂P) = ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg),
      lintegral_congr_ae hae_eq, ← Measure.laplaceFunctional_def, hlap]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nonneg) hc).mp hlin

private lemma prob_pos_eq_one_sub_voidProb
    (P : Measure (PointConfig E3 × Measure E3)) [IsProbabilityMeasure P]
    {A : Set E3} (hA : MeasurableSet A) :
    (P {p | 0 < p.2 A}).toReal = 1 - (P.voidProb Prod.snd A).toReal := by
  have hset : {p : PointConfig E3 × Measure E3 | 0 < p.2 A} = {p | p.2 A = 0}ᶜ := by
    ext p; simp [pos_iff_ne_zero]
  have hmeas : MeasurableSet {p : PointConfig E3 × Measure E3 | p.2 A = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hA).comp measurable_snd) measurable_const
  rw [hset, prob_compl_eq_one_sub hmeas, ← Measure.voidProb_def]
  have hle : P.voidProb Prod.snd A ≤ 1 := by
    rw [Measure.voidProb_def]; exact prob_le_one
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma sum_smul_restrict_sdiff_ball_eq_zero (c : ℝ≥0∞) (K : E3 → Set E3)
    (ω : PointConfig E3) (r : ℝ) :
    (Measure.sum fun x : ω.pts ↦ c • volume.restrict (K x.1))
      (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) = 0 := by
  have hm : MeasurableSet (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  rw [Measure.sum_apply _ hm]
  refine tsum_eq_zero_iff.mpr fun x ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hm,
    measure_mono_null Set.inter_subset_left (volume_closedBall_sdiff_ball_three_eq_zero 0 r),
    mul_zero]

private lemma voidProb_closedBall_eq_ball_of_null_sphere
    {P : Measure (PointConfig E3 × Measure E3)} {Λ : PointConfig E3 → Measure E3}
    (hCox : IsCoxProcess P Prod.snd (Λ ∘ Prod.fst)) (r : ℝ)
    (hnull : ∀ ω : PointConfig E3,
      Λ ω (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) = 0) :
    P.voidProb Prod.snd (Metric.closedBall (0 : E3) r) =
      P.voidProb Prod.snd (Metric.ball (0 : E3) r) := by
  rw [hCox.voidProb_eq Metric.isClosed_closedBall.measurableSet,
    hCox.voidProb_eq Metric.isOpen_ball.measurableSet]
  refine lintegral_congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  have hunion : Metric.closedBall (0 : E3) r =
      Metric.ball (0 : E3) r ∪ (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) :=
    (Set.union_sdiff_cancel Metric.ball_subset_closedBall).symm
  have hm2 : MeasurableSet (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint (Metric.ball (0 : E3) r)
      (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  rw [hunion, measure_union hdisj hm2, hnull p.1, add_zero]

/-! ### 3. Unconditional 3D MCP Contact Distance PGF and CDF (Section IV-A) -/

private lemma mcpCondCdf_nonneg_all {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (v : ℝ) :
    0 ≤ mcpCondCdf R v r := by
  by_cases hv : 0 ≤ v
  · exact mcpCondCdf_nonneg hR hv hr
  · have hvR : v ≤ R := by linarith
    rw [mcpCondCdf_def, ite_of_true hvR, ite_of_false (by linarith)]
    by_cases hlt : r < R - v
    · rw [ite_of_true hlt]; positivity
    · rw [ite_of_false hlt, ite_of_false (by linarith)]; exact zero_le_one

private lemma mcpCondCdf_zero_of_gt {R r v : ℝ} (hr : 0 ≤ r) (hv : R + r < v) :
    mcpCondCdf R v r = 0 := by
  rw [mcpCondCdf_def, ite_of_false (by linarith), ite_of_true (by linarith)]

private lemma mcpContactPgf_eq_radial_integral (lamP : ℝ)
    {M₁ R r θ : ℝ} (hM₁ : 0 ≤ M₁) (hR : 0 < R) (hr : 0 ≤ r) (hθ1 : θ ≤ 1) :
    mcpContactPgf lamP M₁ R r θ =
      Real.exp (-4 * Real.pi * lamP *
        ∫ v in Ioi (0 : ℝ), (1 - Real.exp (-M₁ * (1 - θ) * mcpCondCdf R v r)) * v ^ 2) := by
  have hint := (integrable_compact_exp_cdf hM₁ (sub_nonneg.mpr hθ1) (measurable_mcpCondCdf_v hR hr)
    (mcpCondCdf_nonneg_all hR hr) (B := R + r) (by linarith)
    (fun _ hv ↦ mcpCondCdf_zero_of_gt hr hv)).2
  rw [mcpContactPgf_def, setIntegral_Ioi_split hint le_rfl hR.le]
  congr 2
  refine congrArg₂ (· + ·)
    (intervalIntegral_congr_Ioo hR.le fun v hv ↦ by rw [mcpInnerIntegral_eq_mcpCondCdf hR hv.1 hr])
    (setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [mcpInnerIntegral_eq_mcpCondCdf hR (hR.trans hv) hr])

/-- **Unconditional 3D MCP Ball-Count PGF Theorem (Section IV-A, Eq. (13))**: for all
$\lambda_{\mathrm{p}} \ge 0$, $M_1 \ge 0$, $R > 0$, $r \ge 0$, and $\theta \in [0, 1]$, the
Laplace functional of `mcpProcessLaw lamP M₁ R` at `ballCountLaplaceTest r θ` equals
`ENNReal.ofReal (mcpContactPgf lamP M₁ R r θ)`. -/
theorem mcp_ball_count_pgf_eq_mcpContactPgf
    {lamP M₁ R r θ : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R) (hr : 0 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mcpProcessLaw lamP M₁ R).laplaceFunctional Prod.snd (ballCountLaplaceTest r θ) =
      ENNReal.ofReal (mcpContactPgf lamP M₁ R r θ) := by
  rw [mcpContactPgf_eq_radial_integral lamP hM₁ hR hr hθ1]
  exact laplaceFunctional_cluster_radial_eq hlam hM₁ (by positivity) hθ0 hθ1 (by linarith)
    (fun _ ↦ Metric.isOpen_ball.measurableSet) (measurable_mcpCondCdf_v hR hr)
    (mcpCondCdf_nonneg_all hR hr) (fun _ hv ↦ mcpCondCdf_zero_of_gt hr hv)
    (volume_real_ball_inter_ball_div_eq_mcpCondCdf hR hr)
    (mcpProcessLaw_laplaceFunctional_eq lamP M₁ R (measurable_ballCountLaplaceTest r θ))

/-- **Unconditional 3D MCP Ball-Count PGF (Expectation of $\theta^N$)**:
$\mathbb{E}[\theta^{N(\mathbf{b}(\mathbf{o}, r))}] = G_{N,\mathrm{MCP}}(\theta)$. -/
theorem mcp_integral_pow_ball_count_eq_mcpContactPgf
    {lamP M₁ R r θ : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R) (hr : 0 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫ p, θ ^ ⌊(p.2 (Metric.ball (0 : E3) r)).toNNReal⌋₊ ∂mcpProcessLaw lamP M₁ R =
      mcpContactPgf lamP M₁ R r θ :=
  integral_pow_ball_count_eq_of_laplaceFunctional (isCoxProcess_mcpProcessLaw lamP M₁ R)
    (isLocallyFiniteMeasure_mcpDirectingMeasure M₁ R) hθ0 hθ1
    (by rw [mcpContactPgf_def]; exact (Real.exp_pos _).le)
    (mcp_ball_count_pgf_eq_mcpContactPgf hlam hM₁ hR hr hθ0 hθ1)

/-- **Unconditional 3D MCP Contact Distance Distribution Theorem (Section IV-A, Eq. (22))**:
$1 - \mathbb{P}(N(\mathbf{b}(\mathbf{o}, r)) = 0) = F_{\mathrm{CD},\mathrm{MCP}}(r)$. -/
theorem mcp_contact_distance_cdf_eq_mcpContactCdf
    {lamP M₁ R r : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R) (hr : 0 ≤ r) :
    1 - ((mcpProcessLaw lamP M₁ R).voidProb Prod.snd (Metric.ball (0 : E3) r)).toReal =
      mcpContactCdf lamP M₁ R r := by
  have hball : ballCountLaplaceTest r 0 = (Metric.ball (0 : E3) r).indicator fun _ ↦ ∞ := by
    rw [ballCountLaplaceTest_def]; simp
  have hpos : 0 ≤ mcpContactPgf lamP M₁ R r 0 := by
    rw [mcpContactPgf_def]; exact (Real.exp_pos _).le
  rw [Measure.voidProb_eq_laplaceFunctional_indicator_top measurable_snd
      Metric.isOpen_ball.measurableSet,
    ← hball, mcp_ball_count_pgf_eq_mcpContactPgf hlam hM₁ hR hr le_rfl zero_le_one,
    ENNReal.toReal_ofReal hpos, mcpContactCdf_def]

/-- **Unconditional 3D MCP Contact Distance Probability
($\mathbb{P}(N(\mathbf{b}(\mathbf{o}, r)) > 0)$)**:
$\mathbb{P}(N(\mathbf{b}(\mathbf{o}, r)) > 0) = F_{\mathrm{CD},\mathrm{MCP}}(r)$. -/
theorem mcp_contact_distance_prob_pos_eq_mcpContactCdf
    {lamP M₁ R r : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R) (hr : 0 ≤ r) :
    ((mcpProcessLaw lamP M₁ R) {p | 0 < p.2 (Metric.ball (0 : E3) r)}).toReal =
      mcpContactCdf lamP M₁ R r := by
  let := (isCoxProcess_mcpProcessLaw lamP M₁ R).isProbabilityMeasure
  rw [prob_pos_eq_one_sub_voidProb _ Metric.isOpen_ball.measurableSet,
    mcp_contact_distance_cdf_eq_mcpContactCdf hlam hM₁ hR hr]

/-- **Unconditional 3D MCP Closed-Ball Contact Distance Probability**:
$\mathbb{P}(N(\overline{\mathbf{b}}(\mathbf{o}, r)) > 0) = F_{\mathrm{CD},\mathrm{MCP}}(r)$. -/
theorem mcp_contact_distance_closedBall_prob_pos_eq_mcpContactCdf
    {lamP M₁ R r : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R) (hr : 0 ≤ r) :
    ((mcpProcessLaw lamP M₁ R) {p | 0 < p.2 (Metric.closedBall (0 : E3) r)}).toReal =
      mcpContactCdf lamP M₁ R r := by
  let := (isCoxProcess_mcpProcessLaw lamP M₁ R).isProbabilityMeasure
  rw [prob_pos_eq_one_sub_voidProb _ Metric.isClosed_closedBall.measurableSet,
    voidProb_closedBall_eq_ball_of_null_sphere (isCoxProcess_mcpProcessLaw lamP M₁ R) r fun ω ↦ by
      rw [mcpDirectingMeasure_def]; simp_rw [mcpOffspringKernel_def]
      exact sum_smul_restrict_sdiff_ball_eq_zero _ (fun x ↦ Metric.ball x R) ω r,
    mcp_contact_distance_cdf_eq_mcpContactCdf hlam hM₁ hR hr]

/-! ### 4. Unconditional 3D MCP-H Self-Hole PGF, CDF, and Exact Domination (Section IV-A) -/

private lemma mcphUpperCondCdf_nonneg_all {R r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r) (v : ℝ) :
    0 ≤ mcphUpperCondCdf R r₀ v r := by
  by_cases hv : 0 ≤ v
  · exact mcphUpperCondCdf_nonneg hr₀ hR hv hr
  · have hcube : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀.le (by decide))
    rw [mcphUpperCondCdf_def]; dsimp only
    by_cases hv1 : v < min r₀ ((R - r₀) / 2)
    · rw [ite_of_true hv1]
      by_cases hr1 : r < r₀ - v
      · rw [ite_of_true hr1]
      · rw [ite_of_false hr1, ite_of_false (by linarith)]
        by_cases hr3 : r < R - v
        · rw [ite_of_true hr3]
          have hle : r₀ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hr₀.le (by linarith) 3
          exact div_nonneg (sub_nonneg.mpr hle) hcube.le
        · rw [ite_of_false hr3, ite_of_false (by linarith)]; exact zero_le_one
    · have hv2 : ¬ v < r₀ := fun h ↦ hv1 (lt_min h (by linarith))
      have hv3 : v < max r₀ ((R - r₀) / 2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      rw [ite_of_false hv1, ite_of_false hv2, ite_of_true hv3, ite_of_false (by linarith),
        ite_of_true (by linarith)]
      positivity

private lemma mcphUpperCondCdf_zero_of_gt {R r₀ r v : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r) (hv : R + r < v) :
    mcphUpperCondCdf R r₀ v r = 0 := by
  have hv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr ((min_le_left _ _).trans (by linarith))
  have hv2 : ¬ v < r₀ := not_lt.mpr (by linarith)
  have hv3 : ¬ v < max r₀ ((R - r₀) / 2) :=
    not_lt.mpr (max_le (by linarith) (by linarith))
  have hv4 : ¬ v < (R + r₀) / 2 := not_lt.mpr (by linarith)
  have hv5 : ¬ v < R := not_lt.mpr (by linarith)
  rw [mcphUpperCondCdf_def]; dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_false hv4, ite_of_false hv5,
    ite_of_true (by linarith)]

private lemma mcphUpperContactPgf_eq_radial_integral (lamP : ℝ)
    {M₂ R r₀ r θ : ℝ} (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r)
    (hθ1 : θ ≤ 1) :
    mcphUpperContactPgf lamP M₂ R r₀ r θ =
      Real.exp (-4 * Real.pi * lamP *
        ∫ v in Ioi (0 : ℝ),
          (1 - Real.exp (-M₂ * (1 - θ) * mcphUpperCondCdf R r₀ v r)) * v ^ 2) := by
  have hint := (integrable_compact_exp_cdf hM₂ (sub_nonneg.mpr hθ1)
    (measurable_mcphUpperCondCdf_v hr₀ hR hr) (mcphUpperCondCdf_nonneg_all hr₀ hR hr)
    (B := R + r) (by linarith) (fun _ hv ↦ mcphUpperCondCdf_zero_of_gt hr₀ hR hr hv)).2
  rw [mcphUpperContactPgf_def]
  dsimp only
  have hb₁ : 0 ≤ min r₀ ((R - r₀) / 2) := le_min hr₀.le (by linarith)
  have hb₁₂ : min r₀ ((R - r₀) / 2) ≤ r₀ := min_le_left _ _
  have hb₂₃ : r₀ ≤ max r₀ ((R - r₀) / 2) := le_max_left _ _
  have hb₃₄ : max r₀ ((R - r₀) / 2) ≤ (R + r₀) / 2 := max_le (by linarith) (by linarith)
  have hb₄R : (R + r₀) / 2 ≤ R := by linarith
  rw [setIntegral_Ioi_split hint le_rfl hb₁,
    setIntegral_Ioi_split hint hb₁ hb₁₂,
    setIntegral_Ioi_split hint (hb₁.trans hb₁₂) hb₂₃,
    setIntegral_Ioi_split hint (hb₁.trans (hb₁₂.trans hb₂₃)) hb₃₄,
    setIntegral_Ioi_split hint (hb₁.trans (hb₁₂.trans (hb₂₃.trans hb₃₄))) hb₄R]
  congr 2
  rw [intervalIntegral_congr_Ioo hb₁ (fun v hv ↦ by
      rw [mcphBranchA_eq_mcphUpperCondCdf hr₀ hR hv.1 hv.2]),
    intervalIntegral_congr_Ioo hb₁₂ (fun v hv ↦ by
      rw [mcphBranchB_eq_mcphUpperCondCdf hr₀ hR hv.1.le hv.2]),
    intervalIntegral_congr_Ioo hb₂₃ (fun v hv ↦ by
      rw [mcphBranchC_eq_mcphUpperCondCdf hr₀ hR hv.1.le hv.2 hr]),
    intervalIntegral_congr_Ioo hb₃₄ (fun v hv ↦ by
      rw [mcphBranchD_eq_mcphUpperCondCdf hr₀ hR hv.1.le hv.2 hr]),
    intervalIntegral_congr_Ioo hb₄R (fun v hv ↦ by
      rw [mcphBranchE_eq_mcphUpperCondCdf hr₀ hR hv.1.le hv.2 hr]),
    setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ by
      rw [mcphBranchF_eq_mcphUpperCondCdf hr₀ hR hv.out.le])]
  ring

/-- **Unconditional 3D MCP-H Self-Hole Ball-Count PGF Theorem (Section IV-A, Eqs. (15)–(21))**:
the Laplace functional of `mcphSelfHoleProcessLaw lamP M₂ R r₀` at `ballCountLaplaceTest r θ` equals
`ENNReal.ofReal (mcphUpperContactPgf lamP M₂ R r₀ r θ)`. -/
theorem mcph_selfHole_ball_count_pgf_eq_mcphUpperContactPgf
    {lamP M₂ R r₀ r θ : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mcphSelfHoleProcessLaw lamP M₂ R r₀).laplaceFunctional Prod.snd
        (ballCountLaplaceTest r θ) =
      ENNReal.ofReal (mcphUpperContactPgf lamP M₂ R r₀ r θ) := by
  have hcube : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀.le (by decide))
  rw [mcphUpperContactPgf_eq_radial_integral lamP hM₂ hr₀ hR hr hθ1]
  exact laplaceFunctional_cluster_radial_eq hlam hM₂ (by positivity) hθ0 hθ1 (by linarith)
    (fun _ ↦ Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
    (measurable_mcphUpperCondCdf_v hr₀ hR hr) (mcphUpperCondCdf_nonneg_all hr₀ hR hr)
    (fun _ hv ↦ mcphUpperCondCdf_zero_of_gt hr₀ hR hr hv)
    (volume_real_ball_inter_annulus_div_eq_mcphUpperCondCdf hr₀ hR hr)
    (mcphSelfHoleProcessLaw_laplaceFunctional_eq lamP M₂ R r₀ (measurable_ballCountLaplaceTest r θ))

/-- **Unconditional 3D MCP-H Self-Hole Ball-Count PGF (Expectation of $\theta^N$)**:
$\mathbb{E}[\theta^{N(\mathbf{b}(\mathbf{o}, r))}] = G_{N,\mathrm{MCP-H}}(\theta)$. -/
theorem mcph_selfHole_integral_pow_ball_count_eq_mcphUpperContactPgf
    {lamP M₂ R r₀ r θ : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫ p, θ ^ ⌊(p.2 (Metric.ball (0 : E3) r)).toNNReal⌋₊ ∂mcphSelfHoleProcessLaw lamP M₂ R r₀ =
      mcphUpperContactPgf lamP M₂ R r₀ r θ :=
  integral_pow_ball_count_eq_of_laplaceFunctional (isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀)
    (isLocallyFiniteMeasure_mcphSelfHoleDirectingMeasure M₂ R r₀) hθ0 hθ1
    (by rw [mcphUpperContactPgf_def]; exact (Real.exp_pos _).le)
    (mcph_selfHole_ball_count_pgf_eq_mcphUpperContactPgf hlam hM₂ hr₀ hR hr hθ0 hθ1)

/-- **Unconditional 3D MCP-H Self-Hole Contact Distance Distribution Theorem (Section IV-A,
Eq. (22))**:
$1 - \mathbb{P}(N(\mathbf{b}(\mathbf{o}, r)) = 0) = F_{\mathrm{CD},\mathrm{MCP-H}}(r)$. -/
theorem mcph_selfHole_contact_distance_cdf_eq_mcphUpperContactCdf
    {lamP M₂ R r₀ r : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) :
    1 - ((mcphSelfHoleProcessLaw lamP M₂ R r₀).voidProb Prod.snd
        (Metric.ball (0 : E3) r)).toReal =
      mcphUpperContactCdf lamP M₂ R r₀ r := by
  have hball : ballCountLaplaceTest r 0 = (Metric.ball (0 : E3) r).indicator fun _ ↦ ∞ := by
    rw [ballCountLaplaceTest_def]; simp
  have hpos : 0 ≤ mcphUpperContactPgf lamP M₂ R r₀ r 0 := by
    rw [mcphUpperContactPgf_def]; exact (Real.exp_pos _).le
  rw [Measure.voidProb_eq_laplaceFunctional_indicator_top measurable_snd
      Metric.isOpen_ball.measurableSet,
    ← hball,
    mcph_selfHole_ball_count_pgf_eq_mcphUpperContactPgf hlam hM₂ hr₀ hR hr le_rfl zero_le_one,
    ENNReal.toReal_ofReal hpos, mcphUpperContactCdf_def]

/-- **Unconditional 3D MCP-H Self-Hole Contact Distance Probability**:
$\mathbb{P}(N(\mathbf{b}(\mathbf{o}, r)) > 0) = F_{\mathrm{CD},\mathrm{MCP-H}}(r)$. -/
theorem mcph_selfHole_contact_distance_prob_pos_eq_mcphUpperContactCdf
    {lamP M₂ R r₀ r : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) :
    ((mcphSelfHoleProcessLaw lamP M₂ R r₀) {p | 0 < p.2 (Metric.ball (0 : E3) r)}).toReal =
      mcphUpperContactCdf lamP M₂ R r₀ r := by
  let := (isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀).isProbabilityMeasure
  rw [prob_pos_eq_one_sub_voidProb _ Metric.isOpen_ball.measurableSet,
    mcph_selfHole_contact_distance_cdf_eq_mcphUpperContactCdf hlam hM₂ hr₀ hR hr]

/-- **Unconditional 3D MCP-H Self-Hole Closed-Ball Contact Distance Probability**:
$\mathbb{P}(N(\overline{\mathbf{b}}(\mathbf{o}, r)) > 0) = F_{\mathrm{CD},\mathrm{MCP-H}}(r)$. -/
theorem mcph_selfHole_contact_distance_closedBall_prob_pos_eq_mcphUpperContactCdf
    {lamP M₂ R r₀ r : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) :
    ((mcphSelfHoleProcessLaw lamP M₂ R r₀)
        {p | 0 < p.2 (Metric.closedBall (0 : E3) r)}).toReal =
      mcphUpperContactCdf lamP M₂ R r₀ r := by
  let := (isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀).isProbabilityMeasure
  rw [prob_pos_eq_one_sub_voidProb _ Metric.isClosed_closedBall.measurableSet,
    voidProb_closedBall_eq_ball_of_null_sphere
      (isCoxProcess_mcphSelfHoleProcessLaw lamP M₂ R r₀) r fun ω ↦ by
        rw [mcphSelfHoleDirectingMeasure_def]; simp_rw [mcphSelfHoleKernel_def]
        exact sum_smul_restrict_sdiff_ball_eq_zero _ (fun x ↦ Metric.ball x R \ Metric.ball x r₀)
          ω r,
    mcph_selfHole_contact_distance_cdf_eq_mcphUpperContactCdf hlam hM₂ hr₀ hR hr]

/-- **Unconditional Upper Bound on Exact Thinned 3D MCP-H Contact Distance CDF (Section IV-A)**:
the exact thinned MCP-H contact distance CDF is bounded above by `mcphUpperContactCdf`. -/
theorem mcph_exact_contact_cdf_le_mcphUpperContactCdf
    {lamP M₂ R r₀ r : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) :
    1 - ((mcphExactProcessLaw lamP M₂ R r₀).voidProb Prod.snd (Metric.ball (0 : E3) r)).toReal ≤
      mcphUpperContactCdf lamP M₂ R r₀ r := by
  let := (isCoxProcess_mcphExactProcessLaw lamP M₂ R r₀).isProbabilityMeasure
  rw [← mcph_selfHole_contact_distance_cdf_eq_mcphUpperContactCdf hlam hM₂ hr₀ hR hr]
  refine sub_le_sub_left ?_ 1
  have hfin :
      (mcphExactProcessLaw lamP M₂ R r₀).voidProb Prod.snd (Metric.ball (0 : E3) r) ≠ ⊤ := by
    rw [Measure.voidProb_def]; exact measure_ne_top _ _
  exact ENNReal.toReal_mono hfin
    (exact_mcph_voidProb_ge_mcphUpper_voidProb lamP M₂ R r₀ Metric.isOpen_ball.measurableSet)

/-- **Unconditional Upper Bound on Exact Thinned 3D MCP-H Contact Distance Probability**:
$\mathbb{P}_{\mathrm{exact}}(N(\mathbf{b}(\mathbf{o}, r)) > 0) \le
F_{\mathrm{CD},\mathrm{MCP-H}}(r)$. -/
theorem mcph_exact_contact_prob_pos_le_mcphUpperContactCdf
    {lamP M₂ R r₀ r : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) :
    ((mcphExactProcessLaw lamP M₂ R r₀) {p | 0 < p.2 (Metric.ball (0 : E3) r)}).toReal ≤
      mcphUpperContactCdf lamP M₂ R r₀ r := by
  let := (isCoxProcess_mcphExactProcessLaw lamP M₂ R r₀).isProbabilityMeasure
  rw [prob_pos_eq_one_sub_voidProb _ Metric.isOpen_ball.measurableSet]
  exact mcph_exact_contact_cdf_le_mcphUpperContactCdf hlam hM₂ hr₀ hR hr

/-- **Unconditional Upper Bound on Exact Thinned 3D MCP-H Closed-Ball Contact Probability**:
$\mathbb{P}_{\mathrm{exact}}(N(\overline{\mathbf{b}}(\mathbf{o}, r)) > 0) \le
F_{\mathrm{CD},\mathrm{MCP-H}}(r)$. -/
theorem mcph_exact_contact_closedBall_prob_pos_le_mcphUpperContactCdf
    {lamP M₂ R r₀ r : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hr : 0 ≤ r) :
    ((mcphExactProcessLaw lamP M₂ R r₀)
        {p | 0 < p.2 (Metric.closedBall (0 : E3) r)}).toReal ≤
      mcphUpperContactCdf lamP M₂ R r₀ r := by
  let := (isCoxProcess_mcphExactProcessLaw lamP M₂ R r₀).isProbabilityMeasure
  rw [prob_pos_eq_one_sub_voidProb _ Metric.isClosed_closedBall.measurableSet,
    voidProb_closedBall_eq_ball_of_null_sphere
      (isCoxProcess_mcphExactProcessLaw lamP M₂ R r₀) r fun ω ↦ by
        rw [mcphExactDirectingMeasure_def]; simp_rw [mcphExactKernel_def]
        exact sum_smul_restrict_sdiff_ball_eq_zero _
          (fun x ↦ Metric.ball x R \ ⋃ z ∈ ω.pts, Metric.ball z r₀) ω r]
  exact mcph_exact_contact_cdf_le_mcphUpperContactCdf hlam hM₂ hr₀ hR hr

/-! ### 5. Radial PGFL Reductions, Bochner Expectation PGFLs, and Non-Vacuity Witness -/

/-- **Spherical Polar Form of the 3D MCP PGFL (Section IV-B, Eq. (24))**: for a bounded
measurable radial test $v(\mathbf{y}) = v_{\mathrm{rad}}(\|\mathbf{y}\|)$ with $R > 0$,
`mcpPgflClosedForm` reduces to `mcpRadialPgflClosedForm`. -/
theorem mcpPgflClosedForm_radial
    (lamP M₁ : ℝ) {R : ℝ} (hR : 0 < R)
    {vRad : ℝ → ℝ} (hv_meas : Measurable vRad) (hv_bdd : ∃ C : ℝ, ∀ u : ℝ, |vRad u| ≤ C) :
    mcpPgflClosedForm lamP M₁ R (fun y : E3 ↦ vRad ‖y‖) =
      mcpRadialPgflClosedForm lamP M₁ R vRad := by
  rw [mcpPgflClosedForm_def, mcpRadialPgflClosedForm_def]
  have hfun : (fun z : E3 ↦ 1 - Real.exp (-M₁ * (1 - ((4 / 3) * Real.pi * R ^ 3)⁻¹ *
      ∫ y in Metric.ball z R, vRad ‖y‖))) =
      fun z : E3 ↦ 1 - Real.exp (-M₁ * (1 - ∫ u in Ioi (0 : ℝ), vRad u * mcpCondPdf R ‖z‖ u)) := by
    funext z; rw [integral_radial_ball_eq_integral_mcpCondPdf hR z hv_meas hv_bdd]
  rw [hfun, integral_radial_three
    (fun r ↦ 1 - Real.exp (-M₁ * (1 - ∫ u in Ioi (0 : ℝ), vRad u * mcpCondPdf R r u)))]
  ring_nf

/-- **Spherical Polar Form of the 3D MCP-H Self-Hole PGFL (Section IV-B, Eq. (24))**: for a
bounded measurable radial test $v(\mathbf{y}) = v_{\mathrm{rad}}(\|\mathbf{y}\|)$ with
$0 < r_0 < R$, `mcphUpperPgflClosedForm` reduces to `mcphUpperRadialPgflClosedForm`. -/
theorem mcphUpperPgflClosedForm_radial
    (lamP M₂ : ℝ) {R r₀ : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    {vRad : ℝ → ℝ} (hv_meas : Measurable vRad) (hv_bdd : ∃ C : ℝ, ∀ u : ℝ, |vRad u| ≤ C) :
    mcphUpperPgflClosedForm lamP M₂ R r₀ (fun y : E3 ↦ vRad ‖y‖) =
      mcphUpperRadialPgflClosedForm lamP M₂ R r₀ vRad := by
  rw [mcphUpperPgflClosedForm_def, mcphUpperRadialPgflClosedForm_def]
  have hfun : (fun z : E3 ↦ 1 - Real.exp (-M₂ * (1 - ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
      ∫ y in Metric.ball z R \ Metric.ball z r₀, vRad ‖y‖))) =
      fun z : E3 ↦ 1 - Real.exp
        (-M₂ * (1 - ∫ u in Ioi (0 : ℝ), vRad u * mcphUpperCondPdf R r₀ ‖z‖ u)) := by
    funext z; rw [integral_radial_annulus_eq_integral_mcphUpperCondPdf hr₀ hR z hv_meas hv_bdd]
  rw [hfun, integral_radial_three
    (fun r ↦ 1 - Real.exp
      (-M₂ * (1 - ∫ u in Ioi (0 : ℝ), vRad u * mcphUpperCondPdf R r₀ r u)))]
  ring_nf

/-- **Radial Product-Functional PGFL Theorem for 3D MCP (Section IV-B, Definition 2, Eq. (24))**. -/
theorem tprodPts_pgfl_mcpProcessLaw_radial
    {lamP M₁ R : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R)
    {vRad : ℝ → ℝ} (hv_meas : Measurable vRad) (hv_nonneg : ∀ u : ℝ, 0 ≤ vRad u)
    (hv_le : ∀ u : ℝ, vRad u ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₁ * (1 - ∫ u in Ioi (0 : ℝ), vRad u * mcpCondPdf R ‖z‖ u))) volume) :
    ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts (fun y : E3 ↦ ENNReal.ofReal (vRad ‖y‖))
        ∂mcpProcessLaw lamP M₁ R =
      ENNReal.ofReal (mcpRadialPgflClosedForm lamP M₁ R vRad) := by
  have hv_bdd : ∃ C : ℝ, ∀ u : ℝ, |vRad u| ≤ C :=
    ⟨1, fun u ↦ abs_le.mpr ⟨by linarith [hv_nonneg u], hv_le u⟩⟩
  have hint' : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₁ * (1 - ((4 / 3) * Real.pi * R ^ 3)⁻¹ *
        ∫ y in Metric.ball z R, vRad ‖y‖))) volume := by
    simp_rw [integral_radial_ball_eq_integral_mcpCondPdf hR _ hv_meas hv_bdd]; exact hint
  have hpgfl := tprodPts_pgfl_mcpProcessLaw_eq_mcpPgflClosedForm hlam hM₁ hR
    (hv_meas.comp measurable_norm) (fun y ↦ hv_nonneg ‖y‖) (fun y ↦ hv_le ‖y‖) hint'
  have hrad := mcpPgflClosedForm_radial lamP M₁ hR hv_meas hv_bdd
  have hcomp : (vRad ∘ Norm.norm : E3 → ℝ) = fun y : E3 ↦ vRad ‖y‖ := rfl
  rw [hcomp] at hpgfl
  exact hpgfl.trans (congrArg ENNReal.ofReal hrad)

/-- **Radial Product-Functional PGFL Theorem for 3D MCP-H Self-Hole Process (Section IV-B,
Definition 2, Eq. (24))**. -/
theorem tprodPts_pgfl_mcphSelfHoleProcessLaw_radial
    {lamP M₂ R r₀ : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 < r₀) (hR : r₀ < R)
    {vRad : ℝ → ℝ} (hv_meas : Measurable vRad) (hv_nonneg : ∀ u : ℝ, 0 ≤ vRad u)
    (hv_le : ∀ u : ℝ, vRad u ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₂ * (1 - ∫ u in Ioi (0 : ℝ),
        vRad u * mcphUpperCondPdf R r₀ ‖z‖ u))) volume) :
    ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts (fun y : E3 ↦ ENNReal.ofReal (vRad ‖y‖))
        ∂mcphSelfHoleProcessLaw lamP M₂ R r₀ =
      ENNReal.ofReal (mcphUpperRadialPgflClosedForm lamP M₂ R r₀ vRad) := by
  have hv_bdd : ∃ C : ℝ, ∀ u : ℝ, |vRad u| ≤ C :=
    ⟨1, fun u ↦ abs_le.mpr ⟨by linarith [hv_nonneg u], hv_le u⟩⟩
  have hint' : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₂ * (1 - ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
        ∫ y in Metric.ball z R \ Metric.ball z r₀, vRad ‖y‖))) volume := by
    simp_rw [integral_radial_annulus_eq_integral_mcphUpperCondPdf hr₀ hR _ hv_meas hv_bdd]
    exact hint
  have hpgfl := tprodPts_pgfl_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm hlam hM₂ hr₀.le hR
    (hv_meas.comp measurable_norm) (fun y ↦ hv_nonneg ‖y‖) (fun y ↦ hv_le ‖y‖) hint'
  have hrad := mcphUpperPgflClosedForm_radial lamP M₂ hr₀ hR hv_meas hv_bdd
  have hcomp : (vRad ∘ Norm.norm : E3 → ℝ) = fun y : E3 ↦ vRad ‖y‖ := rfl
  rw [hcomp] at hpgfl
  exact hpgfl.trans (congrArg ENNReal.ofReal hrad)

private lemma integral_tprodPts_eq_of_lintegral
    {P : Measure (PointConfig E3 × Measure E3)}
    (hae : ∀ᵐ p ∂P, (PointConfig.ofMeasure p.2).toMeasure = p.2)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_le : ∀ y : E3, v y ≤ 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hlin : ∫⁻ p, (PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y)) ∂P =
      ENNReal.ofReal c) :
    ∫ p, ((PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y))).toReal ∂P = c := by
  let u : E3 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (v y)
  have hu_meas : Measurable u := ENNReal.measurable_ofReal.comp hv_meas
  have hu_le : ∀ y, u y ≤ 1 := fun y ↦ ENNReal.ofReal_le_one.mpr (hv_le y)
  let f : E3 → ℝ≥0∞ := fun y ↦ (-ENNReal.log (u y)).toENNReal
  have hf_meas : Measurable f :=
    EReal.continuous_toENNReal.measurable.comp (continuous_neg.measurable.comp hu_meas.ennreal_log)
  let g : PointConfig E3 × Measure E3 → ℝ≥0∞ :=
    fun p ↦ (ENNReal.expNeg (∫⁻ y, f y ∂p.2) : ℝ≥0∞)
  have hg_meas : Measurable g := Measure.measurable_expNeg_lintegral measurable_snd hf_meas
  have hae_tp : (fun p : PointConfig E3 × Measure E3 ↦ (PointConfig.ofMeasure p.2).tprodPts u) =ᵐ[P]
      g := by
    filter_upwards [hae] with p hp
    rw [(PointConfig.ofMeasure p.2).tprodPts_eq_expNeg_lintegral_of_le_one hu_meas hu_le, hp]
  have hm_tp : AEMeasurable
      (fun p : PointConfig E3 × Measure E3 ↦ (PointConfig.ofMeasure p.2).tprodPts u) P :=
    hg_meas.aemeasurable.congr hae_tp.symm
  have hlt_top : ∀ᵐ p ∂P, (PointConfig.ofMeasure p.2).tprodPts u < ∞ := by
    filter_upwards [hae_tp] with p hp
    rw [hp]
    exact (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans_lt ENNReal.one_lt_top
  rw [integral_toReal hm_tp hlt_top, hlin, ENNReal.toReal_ofReal hc]

/-- **Bochner Expectation PGFL Theorem for 3D MCP (Section IV-B, Definition 2, Eq. (24))**. -/
theorem integral_tprodPts_mcpProcessLaw_eq_mcpPgflClosedForm
    {lamP M₁ R : ℝ} (hlam : 0 ≤ lamP) (hM₁ : 0 ≤ M₁) (hR : 0 < R)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y : E3, 0 ≤ v y)
    (hv_le : ∀ y : E3, v y ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₁ * (1 - ((4 / 3) * Real.pi * R ^ 3)⁻¹ *
        ∫ y in Metric.ball z R, v y))) volume) :
    ∫ p, ((PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y))).toReal
        ∂mcpProcessLaw lamP M₁ R =
      mcpPgflClosedForm lamP M₁ R v := by
  have hpos : 0 ≤ mcpPgflClosedForm lamP M₁ R v := by
    rw [mcpPgflClosedForm_def]; exact (Real.exp_pos _).le
  exact integral_tprodPts_eq_of_lintegral (ae_toMeasure_ofMeasure_mcpProcessLaw lamP M₁ R)
    hv_meas hv_le hpos
    (tprodPts_pgfl_mcpProcessLaw_eq_mcpPgflClosedForm hlam hM₁ hR hv_meas hv_nonneg hv_le hint)

/-- **Bochner Expectation PGFL Theorem for 3D MCP-H Self-Hole Process (Section IV-B,
Definition 2, Eq. (24))**. -/
theorem integral_tprodPts_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm
    {lamP M₂ R r₀ : ℝ} (hlam : 0 ≤ lamP) (hM₂ : 0 ≤ M₂) (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {v : E3 → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y : E3, 0 ≤ v y)
    (hv_le : ∀ y : E3, v y ≤ 1)
    (hint : Integrable (fun z : E3 ↦
      1 - Real.exp (-M₂ * (1 - ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
        ∫ y in Metric.ball z R \ Metric.ball z r₀, v y))) volume) :
    ∫ p, ((PointConfig.ofMeasure p.2).tprodPts (fun y ↦ ENNReal.ofReal (v y))).toReal
        ∂mcphSelfHoleProcessLaw lamP M₂ R r₀ =
      mcphUpperPgflClosedForm lamP M₂ R r₀ v := by
  have hpos : 0 ≤ mcphUpperPgflClosedForm lamP M₂ R r₀ v := by
    rw [mcphUpperPgflClosedForm_def]; exact (Real.exp_pos _).le
  exact integral_tprodPts_eq_of_lintegral
    (ae_toMeasure_ofMeasure_mcphSelfHoleProcessLaw lamP M₂ R r₀)
    hv_meas hv_le hpos
    (tprodPts_pgfl_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm
      hlam hM₂ hr₀ hR hv_meas hv_nonneg hv_le hint)

private lemma pos_setIntegral_Ioi_of_lower_bound {f : ℝ → ℝ} {a b c : ℝ}
    (hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume) (hf_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ f v)
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) (hlow : ∀ v ∈ Ioc a b, c ≤ f v) :
    0 < ∫ v in Ioi (0 : ℝ), f v := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun v hv ↦ lt_of_le_of_lt ha hv.1
  have hle1 := setIntegral_mono_on
    (integrableOn_const (C := c) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (hf_int.mono_set hsub) measurableSet_Ioc hlow
  have hle2 := setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)
    (ae_of_all _ hsub)
  have hpos : 0 < ∫ _ in Ioc a b, c := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hab) hc
  exact lt_of_lt_of_le hpos (hle1.trans hle2)

private lemma mcpContactPgf_pos_lt_one_witness {θ : ℝ} (hθ1 : θ < 1) :
    0 < mcpContactPgf 1 5 2 1.5 θ ∧ mcpContactPgf 1 5 2 1.5 θ < 1 := by
  have hM : (0 : ℝ) ≤ 5 := by norm_num
  have hR : (0 : ℝ) < 2 := by norm_num
  have hr : (0 : ℝ) ≤ 1.5 := by norm_num
  have hθ : 0 ≤ 1 - θ := by linarith
  rw [mcpContactPgf_eq_radial_integral 1 hM hR hr hθ1.le]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have hint := (integrable_compact_exp_cdf hM hθ (measurable_mcpCondCdf_v hR hr)
    (mcpCondCdf_nonneg_all hR hr) (B := 2 + 1.5) (by norm_num)
    (fun _ hv ↦ mcpCondCdf_zero_of_gt hr hv)).2
  have hc_pos : 0 < (1 - Real.exp (-5 * (1 - θ) * (27 / 64))) * (1 / 64) := by
    have hexp := Real.exp_lt_one_iff.mpr (by nlinarith : -5 * (1 - θ) * (27 / 64) < 0)
    nlinarith
  have hlow : ∀ v ∈ Ioc (1 / 8 : ℝ) (1 / 4),
      (1 - Real.exp (-5 * (1 - θ) * (27 / 64))) * (1 / 64) ≤
        (1 - Real.exp (-5 * (1 - θ) * mcpCondCdf 2 v 1.5)) * v ^ 2 := by
    intro v hv
    have hcdf : mcpCondCdf 2 v 1.5 = 27 / 64 := by
      rw [mcpCondCdf_def, ite_of_true (by linarith [hv.2]), ite_of_false (by norm_num),
        ite_of_true (by linarith [hv.2])]; norm_num
    rw [hcdf]
    have h1 : 0 ≤ 1 - Real.exp (-5 * (1 - θ) * (27 / 64)) := by
      rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith
    exact mul_le_mul_of_nonneg_left (by nlinarith [hv.1]) h1
  have hint_pos := pos_setIntegral_Ioi_of_lower_bound hint
    (fun v _ ↦ mul_nonneg (by
      rw [sub_nonneg, Real.exp_le_one_iff]
      have := mcpCondCdf_nonneg_all hR hr v; nlinarith) (sq_nonneg v))
    (by norm_num) (by norm_num) hc_pos hlow
  nlinarith [Real.pi_pos]

private lemma mcphUpperContactPgf_pos_lt_one_witness {θ : ℝ} (hθ1 : θ < 1) :
    0 < mcphUpperContactPgf 1 4 2 1 1.5 θ ∧ mcphUpperContactPgf 1 4 2 1 1.5 θ < 1 := by
  have hM : (0 : ℝ) ≤ 4 := by norm_num
  have hr₀ : (0 : ℝ) < 1 := by norm_num
  have hR : (1 : ℝ) < 2 := by norm_num
  have hr : (0 : ℝ) ≤ 1.5 := by norm_num
  have hθ : 0 ≤ 1 - θ := by linarith
  rw [mcphUpperContactPgf_eq_radial_integral 1 hM hr₀ hR hr hθ1.le]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have hint := (integrable_compact_exp_cdf hM hθ (measurable_mcphUpperCondCdf_v hr₀ hR hr)
    (mcphUpperCondCdf_nonneg_all hr₀ hR hr) (B := 2 + 1.5) (by norm_num)
    (fun _ hv ↦ mcphUpperCondCdf_zero_of_gt hr₀ hR hr hv)).2
  have hc_pos : 0 < 1 - Real.exp (-4 * (1 - θ) * (187 / 1120)) := by
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -4 * (1 - θ) * (187 / 1120) < 0)]
  have hlow : ∀ v ∈ Ioc (1 : ℝ) (5 / 4),
      1 - Real.exp (-4 * (1 - θ) * (187 / 1120)) ≤
        (1 - Real.exp (-4 * (1 - θ) * mcphUpperCondCdf 2 1 v 1.5)) * v ^ 2 := by
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hml : min (1 : ℝ) ((2 - 1) / 2) = 1 / 2 := by norm_num
    have hxl : max (1 : ℝ) ((2 - 1) / 2) = 1 := by norm_num
    have hcdf : mcphUpperCondCdf 2 1 v 1.5 = (-18 * v ^ 2 + 56 * v - 9 / 2) / (112 * v) := by
      rw [mcphUpperCondCdf_def]; dsimp only
      rw [hml, hxl, ite_of_false (by linarith [hv.1]), ite_of_false (by linarith [hv.1]),
        ite_of_false (by linarith [hv.1]), ite_of_true (by linarith [hv.2]),
        ite_of_false (by norm_num), ite_of_false (by linarith [hv.2]),
        ite_of_false (by linarith [hv.1]), ite_of_true (by linarith [hv.1]),
        sphereInterVol_def, sphereInterVol_def]
      field_simp [hv0, Real.pi_ne_zero]; ring
    have hcdf_ge : (187 / 1120 : ℝ) ≤ mcphUpperCondCdf 2 1 v 1.5 := by
      rw [hcdf, div_le_div_iff₀ (by norm_num) (by linarith [hv.1])]; nlinarith [hv.1, hv.2]
    have h1 : 1 - Real.exp (-4 * (1 - θ) * (187 / 1120)) ≤
        1 - Real.exp (-4 * (1 - θ) * mcphUpperCondCdf 2 1 v 1.5) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
    calc 1 - Real.exp (-4 * (1 - θ) * (187 / 1120))
        ≤ (1 - Real.exp (-4 * (1 - θ) * (187 / 1120))) * v ^ 2 :=
          le_mul_of_one_le_right hc_pos.le (by nlinarith [hv.1])
      _ ≤ (1 - Real.exp (-4 * (1 - θ) * mcphUpperCondCdf 2 1 v 1.5)) * v ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg v)
  have hint_pos := pos_setIntegral_Ioi_of_lower_bound hint
    (fun v _ ↦ mul_nonneg (by
      rw [sub_nonneg, Real.exp_le_one_iff]
      have := mcphUpperCondCdf_nonneg_all hr₀ hR hr v; nlinarith) (sq_nonneg v))
    (by norm_num) (by norm_num) hc_pos hlow
  nlinarith [Real.pi_pos]

/-- **Non-vacuity witness**: at $\lambda_{\mathrm{p}} = 1$, $M_1 = 5$, $M_2 = 4$, $R = 2$,
$r_0 = 1$, $r = 1.5$, and $\theta = 1 / 2$, all four contact distance CDFs and ball-count PGFs lie
strictly inside $(0, 1)$. -/
theorem exists_nondegenerate_contact_and_pgfl :
    0 < mcpContactCdf 1 5 2 1.5 ∧ mcpContactCdf 1 5 2 1.5 < 1 ∧
      0 < mcphUpperContactCdf 1 4 2 1 1.5 ∧ mcphUpperContactCdf 1 4 2 1 1.5 < 1 ∧
      0 < mcpContactPgf 1 5 2 1.5 (1 / 2) ∧ mcpContactPgf 1 5 2 1.5 (1 / 2) < 1 ∧
      0 < mcphUpperContactPgf 1 4 2 1 1.5 (1 / 2) ∧
      mcphUpperContactPgf 1 4 2 1 1.5 (1 / 2) < 1 := by
  have h1 := mcpContactPgf_pos_lt_one_witness (θ := 0) zero_lt_one
  have h2 := mcpContactPgf_pos_lt_one_witness (θ := 1 / 2) (by norm_num)
  have h3 := mcphUpperContactPgf_pos_lt_one_witness (θ := 0) zero_lt_one
  have h4 := mcphUpperContactPgf_pos_lt_one_witness (θ := 1 / 2) (by norm_num)
  rw [mcpContactCdf_def, mcphUpperContactCdf_def]
  exact ⟨by linarith [h1.2], by linarith [h1.1], by linarith [h3.2], by linarith [h3.1],
    h2.1, h2.2, h4.1, h4.2⟩

end

end Papers.arxiv_2210_06065

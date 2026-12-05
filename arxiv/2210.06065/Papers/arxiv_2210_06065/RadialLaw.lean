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

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2210_06065.Defs
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2210_06065.DistanceDistributions
import Papers.arxiv_2210_06065.IntersectionVolume

/-!
# Exact Radial Distance Laws, PDFs, and Expectation Formulas for 3D MCP and MCP-H

Probabilistic pushforward laws, Lebesgue densities (`Measure.withDensity`), and radial expectation
formulas for a single cluster of the three-dimensional Matérn cluster process (MCP, Theorem 1) and
the self-hole upper-bound cluster of the Matérn cluster process with holes (MCP-H, Theorem 2),
proved under standard Lean axioms:

* **Uniform cluster probability measures (`TauCeti.Probability.uniformBallMeasure`,
  `uniformAnnulusMeasure`)**: canonical uniform 3D ball measure and normalized 3D Lebesgue
  measure on the spherical shell `Metric.ball x R \ Metric.ball x r₀`.
* **Theorem 1 radial pushforward law and expectation (`map_norm_uniformBallMeasure_eq_withDensity`,
  `map_norm_add_uniformBallMeasure_eq_withDensity`,
  `integral_radial_ball_eq_integral_mcpCondPdf`)**: exact identification of the pushforward law of
  `y ↦ ‖y‖` (and `y ↦ ‖y + x‖`) with
  `volume.withDensity (fun r ↦ ENNReal.ofReal (mcpCondPdf R ‖x‖ r))`, and the radial expectation
  change-of-variables formula.
* **Theorem 2 radial pushforward law and expectation
  (`map_norm_uniformAnnulusMeasure_eq_withDensity`,
  `map_norm_add_uniformAnnulusMeasure_eq_withDensity`,
  `integral_radial_annulus_eq_integral_mcphUpperCondPdf`)**: exact identification of the
  pushforward law on the spherical shell with
  `volume.withDensity (fun r ↦ ENNReal.ofReal (mcphUpperCondPdf R r₀ ‖x‖ r))`, and the radial
  expectation change-of-variables formula.

## Source correspondence

* `MCPHole_Arxiv.tex` (`arXiv:2210.06065v1`):
  - Theorem 1 (`\label{thm:MCP}`, lines 205–232) and Appendix A (lines 428–473):
    `map_norm_uniformBallMeasure_eq_withDensity`,
    `map_norm_add_uniformBallMeasure_eq_withDensity`, `integral_radial_ball_eq_integral_mcpCondPdf`.
  - Theorem 2 (`\label{thm:MCP-H-UpperBound}`, lines 235–305) and Appendix B
    (`\label{appendix:B}`, lines 475–568): `uniformAnnulusMeasure`,
    `map_norm_uniformAnnulusMeasure_eq_withDensity`,
    `map_norm_add_uniformAnnulusMeasure_eq_withDensity`,
    `integral_radial_annulus_eq_integral_mcphUpperCondPdf`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_06065

noncomputable section

/-! ### 1. Uniform Cluster Measure on 3D Spherical Annuli -/

/-- Normalized uniform probability measure on the 3D spherical shell
`Metric.ball x R \ Metric.ball x r₀`. -/
def uniformAnnulusMeasure (x : E3) (R r₀ : ℝ) : Measure E3 :=
  (volume (Metric.ball x R \ Metric.ball x r₀))⁻¹ •
    volume.restrict (Metric.ball x R \ Metric.ball x r₀)

/-- Defining equation for `uniformAnnulusMeasure`. -/
theorem uniformAnnulusMeasure_def (x : E3) (R r₀ : ℝ) :
    uniformAnnulusMeasure x R r₀ =
      (volume (Metric.ball x R \ Metric.ball x r₀))⁻¹ •
        volume.restrict (Metric.ball x R \ Metric.ball x r₀) := by
  rw [uniformAnnulusMeasure]

/-! ### 2. Volume, Support, Measurability, and Integrability Helpers -/

private lemma volume_ball_three_ne_top (x : E3) (R : ℝ) :
    volume (Metric.ball x R) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma volume_ball_three_eq_ofReal (x : E3) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball x R) = ENNReal.ofReal ((4 / 3) * Real.pi * R ^ 3) := by
  rw [← ENNReal.ofReal_toReal (volume_ball_three_ne_top x R), ← measureReal_def,
    volume_real_ball_three x hR]

private lemma volume_annulus_three_ne_top (x : E3) (R r₀ : ℝ) :
    volume (Metric.ball x R \ Metric.ball x r₀) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_ball_three_ne_top x R) (measure_mono sdiff_subset)

private lemma volume_annulus_three_eq_ofReal (x : E3) {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R) :
    volume (Metric.ball x R \ Metric.ball x r₀) =
      ENNReal.ofReal ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) := by
  rw [← ENNReal.ofReal_toReal (volume_annulus_three_ne_top x R r₀), ← measureReal_def,
    volume_real_annulus_three x hr₀ hR]

/-- For `0 ≤ r₀ < R`, `uniformAnnulusMeasure x R r₀` is a probability measure on `E3`. -/
theorem isProbabilityMeasure_uniformAnnulusMeasure {x : E3} {R r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    IsProbabilityMeasure (uniformAnnulusMeasure x R r₀) := by
  refine ⟨?_⟩
  rw [uniformAnnulusMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hvol := volume_annulus_three_eq_ofReal x hr₀ hR.le
  have hpos : volume (Metric.ball x R \ Metric.ball x r₀) ≠ 0 := by
    rw [hvol, ne_eq, ENNReal.ofReal_eq_zero]
    have hcube : r₀ ^ 3 < R ^ 3 := pow_lt_pow_left₀ hR hr₀ (by decide)
    have : 0 < (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3) := by
      have : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr hcube
      positivity
    linarith
  exact ENNReal.inv_mul_cancel hpos (volume_annulus_three_ne_top x R r₀)

private lemma volume_closedBall_inter_eq_ball_inter (S : Set E3) (r : ℝ) :
    volume (Metric.closedBall (0 : E3) r ∩ S) = volume (Metric.ball (0 : E3) r ∩ S) := by
  apply le_antisymm
  · have hsub : Metric.closedBall (0 : E3) r ∩ S ⊆
        (Metric.ball (0 : E3) r ∩ S) ∪ (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) := by
      intro y hy
      by_cases hb : y ∈ Metric.ball (0 : E3) r
      · exact Or.inl ⟨hb, hy.2⟩
      · exact Or.inr ⟨hy.1, hb⟩
    calc
      volume (Metric.closedBall (0 : E3) r ∩ S)
        ≤ volume ((Metric.ball (0 : E3) r ∩ S) ∪
            (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r)) := measure_mono hsub
      _ ≤ volume (Metric.ball (0 : E3) r ∩ S) +
            volume (Metric.closedBall (0 : E3) r \ Metric.ball (0 : E3) r) := measure_union_le _ _
      _ = volume (Metric.ball (0 : E3) r ∩ S) := by
          rw [volume_closedBall_sdiff_ball_three_eq_zero, add_zero]
  · exact measure_mono (inter_subset_inter_left S Metric.ball_subset_closedBall)

private lemma measurableSet_Ico_pred (a b : ℝ) :
    MeasurableSet {r : ℝ | a ≤ r ∧ r < b} :=
  measurableSet_Ico

private lemma mcpCondPdf_eq_zero_of_lt_zero {R v r : ℝ} (hr : r < 0) :
    mcpCondPdf R v r = 0 := by
  rw [mcpCondPdf_def]
  split_ifs with hv h1 h2 h3
  · linarith [h1.1]
  · linarith [h2.1]
  · rfl
  · linarith [h3.1]
  · rfl

private lemma mcpCondPdf_eq_zero_of_ge {R v r : ℝ} (hv : 0 ≤ v) (hr : R + v ≤ r) :
    mcpCondPdf R v r = 0 := by
  rw [mcpCondPdf_def]
  split_ifs with hvR h1 h2 h3
  · linarith [h1.2]
  · linarith [h2.2]
  · rfl
  · linarith [h3.2]
  · rfl

private lemma mcphUpperCondPdf_eq_zero_of_lt_zero {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) (hr : r < 0) :
    mcphUpperCondPdf R r₀ v r = 0 := by
  rw [mcphUpperCondPdf_def]
  dsimp only
  by_cases h1 : v < min r₀ ((R - r₀) / 2)
  · have hm : v < r₀ := lt_of_lt_of_le h1 (min_le_left _ _)
    simp only [h1, ↓reduceIte]; split_ifs <;> linarith
  · by_cases h2 : v < r₀
    · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith
    · by_cases h3 : v < max r₀ ((R - r₀) / 2)
      · have hhalf : v < (R - r₀) / 2 := (lt_max_iff.mp h3).resolve_left h2
        simp only [h1, h2, h3, ↓reduceIte]
        split_ifs with ha hb hc
        · rcases ha with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        · linarith [hb.1]
        · linarith [hc.1, hhalf]
        · rfl
      · by_cases h4 : v < (R + r₀) / 2
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> linarith
        · by_cases h5 : v < R
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            split_ifs with ha hb hc
            · linarith [ha.1]
            · rcases hb with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
            · linarith [hc.1]
            · rfl
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            split_ifs with ha hb
            · rcases ha with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
            · linarith [hb.1]
            · rfl

private lemma mcphUpperCondPdf_eq_zero_of_ge {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) (hr : R + v ≤ r) :
    mcphUpperCondPdf R r₀ v r = 0 := by
  rw [mcphUpperCondPdf_def]
  dsimp only
  by_cases h1 : v < min r₀ ((R - r₀) / 2)
  · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
  · by_cases h2 : v < r₀
    · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith
    · by_cases h3 : v < max r₀ ((R - r₀) / 2)
      · simp only [h1, h2, h3, ↓reduceIte]
        split_ifs with ha hb hc
        · rcases ha with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        · linarith [hb.2]
        · linarith [hc.2]
        · rfl
      · by_cases h4 : v < (R + r₀) / 2
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> linarith
        · by_cases h5 : v < R
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            split_ifs with ha hb hc
            · linarith [ha.2]
            · rcases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
            · linarith [hc.2]
            · rfl
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            split_ifs with ha hb
            · rcases ha with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
            · linarith [hb.2]
            · rfl

private lemma integrableOn_ite_Icc {a b : ℝ} {P : ℝ → Prop} [DecidablePred P]
    {g h : ℝ → ℝ} (hP : MeasurableSet {r : ℝ | P r})
    (hg : IntegrableOn g (Icc a b) volume) (hh : IntegrableOn h (Icc a b) volume) :
    IntegrableOn (fun r ↦ if P r then g r else h r) (Icc a b) volume := by
  have heq : (fun r ↦ if P r then g r else h r) =
      {r : ℝ | P r}.indicator g + ({r : ℝ | P r}ᶜ).indicator h := by
    funext r
    by_cases hr : P r
    · simp [Set.indicator, hr]
    · simp [Set.indicator, hr]
  rw [heq]
  exact (hg.indicator hP).add (hh.indicator hP.compl)

private lemma integrable_of_integrableOn_Icc_of_support {f : ℝ → ℝ} {M : ℝ}
    (hf_int : IntegrableOn f (Icc 0 M) volume)
    (hf_neg : ∀ r < 0, f r = 0) (hf_hi : ∀ r, M ≤ r → f r = 0) :
    Integrable f volume := by
  have heq : f = (Icc 0 M).indicator f := by
    funext r
    by_cases hr : r ∈ Icc 0 M
    · rw [Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr]
      by_cases h0 : r < 0
      · exact hf_neg r h0
      · exact hf_hi r (lt_of_not_ge fun hle ↦ hr ⟨not_lt.mp h0, hle⟩).le
  rw [heq]
  exact hf_int.integrable_indicator measurableSet_Icc

private lemma integrable_mcpCondPdf {R v : ℝ} (hv : 0 ≤ v) :
    Integrable (mcpCondPdf R v) volume := by
  refine integrable_of_integrableOn_Icc_of_support (M := R + v) ?_
    (fun r hr ↦ mcpCondPdf_eq_zero_of_lt_zero hr) (fun r hr ↦ mcpCondPdf_eq_zero_of_ge hv hr)
  have hdef : mcpCondPdf R v = fun r ↦
      if v ≤ R then
        if 0 ≤ r ∧ r < R - v then 3 * r ^ 2 / R ^ 3
        else if R - v ≤ r ∧ r < R + v then
          (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
        else 0
      else
        if v - R ≤ r ∧ r < R + v then
          (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
        else 0 := by
    funext r; exact mcpCondPdf_def R v r
  rw [hdef]
  by_cases hvR : v ≤ R
  · simp only [hvR, ↓reduceIte]
    refine integrableOn_ite_Icc (measurableSet_Ico_pred 0 (R - v))
      ((by fun_prop : Continuous fun r : ℝ ↦ 3 * r ^ 2 / R ^ 3).integrableOn_Icc) ?_
    exact integrableOn_ite_Icc (measurableSet_Ico_pred (R - v) (R + v))
      ((by fun_prop : Continuous fun r : ℝ ↦
        (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)).integrableOn_Icc)
      integrableOn_zero
  · simp only [hvR, ↓reduceIte]
    exact integrableOn_ite_Icc (measurableSet_Ico_pred (v - R) (R + v))
      ((by fun_prop : Continuous fun r : ℝ ↦
        (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)).integrableOn_Icc)
      integrableOn_zero

private lemma integrable_mcphUpperCondPdf {R r₀ v : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) :
    Integrable (mcphUpperCondPdf R r₀ v) volume := by
  refine integrable_of_integrableOn_Icc_of_support (M := R + v) ?_
    (fun r hr ↦ mcphUpperCondPdf_eq_zero_of_lt_zero hr₀ hR hv hr)
    (fun r hr ↦ mcphUpperCondPdf_eq_zero_of_ge hr₀ hR hv hr)
  have hdef : mcphUpperCondPdf R r₀ v = fun r ↦
      let pdfBall := 3 * r ^ 2 / (R ^ 3 - r₀ ^ 3)
      let pdfCap := (3 * r * (R - v + r) * (R + v - r)) / (4 * v * (R ^ 3 - r₀ ^ 3))
      let pdfDiff :=
        (3 * r ^ 2 - (3 * r / (4 * v)) * (r₀ - v + r) * (r₀ + v - r)) / (R ^ 3 - r₀ ^ 3)
      let pdfBand := (3 / 4) * (r * (R ^ 2 - r₀ ^ 2)) / ((R ^ 3 - r₀ ^ 3) * v)
      if v < min r₀ ((R - r₀) / 2) then
        if r₀ - v ≤ r ∧ r < r₀ + v then pdfDiff
        else if v + r₀ ≤ r ∧ r < R - v then pdfBall
        else if R - v ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < r₀ then
        if r₀ - v ≤ r ∧ r < R - v then pdfDiff
        else if R - v ≤ r ∧ r < r₀ + v then pdfBand
        else if r₀ + v ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < max r₀ ((R - r₀) / 2) then
        if (0 ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R - v) then pdfBall
        else if v - r₀ ≤ r ∧ r < v + r₀ then pdfDiff
        else if R - v ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < (R + r₀) / 2 then
        if 0 ≤ r ∧ r < v - r₀ then pdfBall
        else if v - r₀ ≤ r ∧ r < R - v then pdfDiff
        else if R - v ≤ r ∧ r < v + r₀ then pdfBand
        else if v + r₀ ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < R then
        if 0 ≤ r ∧ r < R - v then pdfBall
        else if (R - v ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then pdfCap
        else if v - r₀ ≤ r ∧ r < v + r₀ then pdfBand
        else 0
      else
        if (v - R ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then pdfCap
        else if v - r₀ ≤ r ∧ r < v + r₀ then pdfBand
        else 0 := by
    funext r; exact mcphUpperCondPdf_def R r₀ v r
  have hBall : IntegrableOn (fun r : ℝ ↦ 3 * r ^ 2 / (R ^ 3 - r₀ ^ 3)) (Icc 0 (R + v)) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc
  have hCap : IntegrableOn
      (fun r : ℝ ↦ (3 * r * (R - v + r) * (R + v - r)) / (4 * v * (R ^ 3 - r₀ ^ 3)))
      (Icc 0 (R + v)) volume := (by fun_prop : Continuous _).integrableOn_Icc
  have hDiff : IntegrableOn
      (fun r : ℝ ↦
        (3 * r ^ 2 - (3 * r / (4 * v)) * (r₀ - v + r) * (r₀ + v - r)) / (R ^ 3 - r₀ ^ 3))
      (Icc 0 (R + v)) volume := (by fun_prop : Continuous _).integrableOn_Icc
  have hBand : IntegrableOn
      (fun r : ℝ ↦ (3 / 4) * (r * (R ^ 2 - r₀ ^ 2)) / ((R ^ 3 - r₀ ^ 3) * v))
      (Icc 0 (R + v)) volume := (by fun_prop : Continuous _).integrableOn_Icc
  rw [hdef]
  by_cases h1 : v < min r₀ ((R - r₀) / 2)
  · simp only [h1, ↓reduceIte]
    exact integrableOn_ite_Icc (measurableSet_Ico_pred (r₀ - v) (r₀ + v)) hDiff
      (integrableOn_ite_Icc (measurableSet_Ico_pred (v + r₀) (R - v)) hBall
        (integrableOn_ite_Icc (measurableSet_Ico_pred (R - v) (R + v)) hCap integrableOn_zero))
  · by_cases h2 : v < r₀
    · simp only [h1, h2, ↓reduceIte]
      exact integrableOn_ite_Icc (measurableSet_Ico_pred (r₀ - v) (R - v)) hDiff
        (integrableOn_ite_Icc (measurableSet_Ico_pred (R - v) (r₀ + v)) hBand
          (integrableOn_ite_Icc (measurableSet_Ico_pred (r₀ + v) (R + v)) hCap integrableOn_zero))
    · by_cases h3 : v < max r₀ ((R - r₀) / 2)
      · simp only [h1, h2, h3, ↓reduceIte]
        have hu : MeasurableSet {r : ℝ | (0 ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R - v)} :=
          (measurableSet_Ico_pred 0 (v - r₀)).union (measurableSet_Ico_pred (v + r₀) (R - v))
        exact integrableOn_ite_Icc hu hBall
          (integrableOn_ite_Icc (measurableSet_Ico_pred (v - r₀) (v + r₀)) hDiff
            (integrableOn_ite_Icc (measurableSet_Ico_pred (R - v) (R + v)) hCap integrableOn_zero))
      · by_cases h4 : v < (R + r₀) / 2
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          exact integrableOn_ite_Icc (measurableSet_Ico_pred 0 (v - r₀)) hBall
            (integrableOn_ite_Icc (measurableSet_Ico_pred (v - r₀) (R - v)) hDiff
              (integrableOn_ite_Icc (measurableSet_Ico_pred (R - v) (v + r₀)) hBand
                (integrableOn_ite_Icc (measurableSet_Ico_pred (v + r₀) (R + v)) hCap
                  integrableOn_zero)))
        · by_cases h5 : v < R
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            have hu : MeasurableSet
                {r : ℝ | (R - v ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v)} :=
              (measurableSet_Ico_pred (R - v) (v - r₀)).union
                (measurableSet_Ico_pred (v + r₀) (R + v))
            exact integrableOn_ite_Icc (measurableSet_Ico_pred 0 (R - v)) hBall
              (integrableOn_ite_Icc hu hCap
                (integrableOn_ite_Icc (measurableSet_Ico_pred (v - r₀) (v + r₀)) hBand
                  integrableOn_zero))
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            have hu : MeasurableSet
                {r : ℝ | (v - R ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v)} :=
              (measurableSet_Ico_pred (v - R) (v - r₀)).union
                (measurableSet_Ico_pred (v + r₀) (R + v))
            exact integrableOn_ite_Icc hu hCap
              (integrableOn_ite_Icc (measurableSet_Ico_pred (v - r₀) (v + r₀)) hBand
                integrableOn_zero)

/-! ### 3. Generic Pushforward, Translation, and Radial Expectation Lemmas -/

private lemma map_norm_uniformSet_eq_withDensity {K : Set E3} {f : ℝ → ℝ}
    (hK_pos : volume K ≠ 0) (hK_fin : volume K ≠ ⊤)
    (hf_nn : ∀ r, 0 ≤ f r) (hf_neg : ∀ r < 0, f r = 0) (hf_int : Integrable f volume)
    (hK_cdf : ∀ r, 0 ≤ r →
      (volume K)⁻¹ * volume (Metric.ball (0 : E3) r ∩ K) =
        ENNReal.ofReal (∫ u in (0 : ℝ)..r, f u)) :
    (((volume K)⁻¹ • volume.restrict K).map (fun y : E3 ↦ ‖y‖)) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (f r)) := by
  let μ : Measure E3 := (volume K)⁻¹ • volume.restrict K
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hK_pos hK_fin⟩
  have : IsProbabilityMeasure (μ.map (fun y : E3 ↦ ‖y‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).mpr hμ
  have : IsFiniteMeasure (volume.withDensity (fun r ↦ ENNReal.ofReal (f r))) :=
    isFiniteMeasure_withDensity_ofReal hf_int.hasFiniteIntegral
  refine Measure.ext_of_Iic _ _ fun r ↦ ?_
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic]
  have hpre : (fun y : E3 ↦ ‖y‖) ⁻¹' Iic r = Metric.closedBall (0 : E3) r := by
    ext y; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hpre]
  simp only [smul_apply, smul_eq_mul,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
  by_cases hr : r < 0
  · have hemp : Metric.closedBall (0 : E3) r = ∅ := Metric.closedBall_eq_empty.mpr hr
    rw [hemp, empty_inter, measure_empty, mul_zero]
    symm
    have hae : (fun u ↦ ENNReal.ofReal (f u)) =ᵐ[volume.restrict (Iic r)] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      simp [hf_neg u (lt_of_le_of_lt hu hr)]
    rw [lintegral_congr_ae hae, lintegral_zero]
  · have hr0 : 0 ≤ r := not_lt.mp hr
    rw [volume_closedBall_inter_eq_ball_inter K r, hK_cdf r hr0,
      intervalIntegral.integral_of_le hr0,
      ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall fun u ↦ hf_nn u)]
    have hsplit : Iic r = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) r := by
      ext u
      simp only [mem_Iic, mem_union, mem_Ioc]
      constructor
      · intro hu
        rcases le_or_gt u 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hu⟩
      · rintro (h | ⟨_, h⟩)
        · exact h.trans hr0
        · exact h
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) r) := by
      rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.out, h2.1]
    have hnull : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (f u) = 0 := by
      have hae :
          (fun u ↦ ENNReal.ofReal (f u)) =ᵐ[volume.restrict (Iic (0 : ℝ))] fun _ ↦ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu hne
        simp [hf_neg u (lt_of_le_of_ne hu hne)]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj, hnull, zero_add]

private lemma map_add_annulus {S T : Set E3} {x : E3}
    (hT_meas : MeasurableSet T) (hpre : (fun y : E3 ↦ y + x) ⁻¹' T = S) :
    (((volume S)⁻¹ • volume.restrict S).map (fun y : E3 ↦ y + x)) =
      (volume T)⁻¹ • volume.restrict T := by
  have hmp : MeasurePreserving (fun y : E3 ↦ y + x) volume volume :=
    measurePreserving_add_right volume x
  have hvol : volume S = volume T := by
    rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_add_const x) hA]
  simp only [smul_apply, smul_eq_mul,
    Measure.restrict_apply ((measurable_add_const x) hA),
    Measure.restrict_apply hA, hvol]
  congr 1
  rw [← hpre, ← Set.preimage_inter, hmp.measure_preimage (hA.inter hT_meas).nullMeasurableSet]

private lemma integral_radial_uniformSet {K : Set E3} {f : ℝ → ℝ} {volK : ℝ}
    (hvolK_pos : 0 < volK) (hvolK : volume K = ENNReal.ofReal volK)
    (hf_int : Integrable f volume) (hf_nn : ∀ r, 0 ≤ f r) (hf_neg : ∀ r < 0, f r = 0)
    (hmap : (((volume K)⁻¹ • volume.restrict K).map (fun y : E3 ↦ ‖y‖)) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (f r)))
    {vRad : ℝ → ℝ} (hv_meas : Measurable vRad) (hv_bdd : ∃ C : ℝ, ∀ u : ℝ, |vRad u| ≤ C) :
    volK⁻¹ * ∫ y in K, vRad ‖y‖ = ∫ u in Ioi (0 : ℝ), vRad u * f u := by
  rcases hv_bdd with ⟨C, hC⟩
  have hinv_toReal : ((volume K)⁻¹).toReal = volK⁻¹ := by
    rw [hvolK, ENNReal.toReal_inv, ENNReal.toReal_ofReal hvolK_pos.le]
  have hint_prod : Integrable (fun u ↦ vRad u * f u) volume := by
    refine (hf_int.const_mul C).mono' (hv_meas.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn u)]
    exact mul_le_mul_of_nonneg_right (hC u) (hf_nn u)
  have hcompl_zero : ∫ u in (Ioi (0 : ℝ))ᶜ, vRad u * f u = 0 := by
    have hae : (fun u ↦ vRad u * f u) =ᵐ[volume.restrict (Ioi (0 : ℝ))ᶜ] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi.compl,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu hne
      have hlt : u < 0 := lt_of_le_of_ne (not_lt.mp hu) hne
      simp [hf_neg u hlt]
    rw [integral_congr_ae hae, integral_zero]
  calc
    volK⁻¹ * ∫ y in K, vRad ‖y‖
      = ((volume K)⁻¹).toReal • ∫ y, vRad ‖y‖ ∂(volume.restrict K) := by
          rw [hinv_toReal, smul_eq_mul]
    _ = ∫ y, vRad ‖y‖ ∂((volume K)⁻¹ • volume.restrict K) :=
          (integral_smul_measure _ _).symm
    _ = ∫ u, vRad u ∂(((volume K)⁻¹ • volume.restrict K).map (fun y : E3 ↦ ‖y‖)) :=
          (integral_map continuous_norm.measurable.aemeasurable hv_meas.aestronglyMeasurable).symm
    _ = ∫ u, vRad u ∂(volume.withDensity (fun r ↦ ENNReal.ofReal (f r))) := by rw [hmap]
    _ = ∫ u, (ENNReal.ofReal (f u)).toReal • vRad u :=
          integral_withDensity_eq_integral_toReal_smul₀
            (ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable)
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) vRad
    _ = ∫ u, vRad u * f u := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (hf_nn u), smul_eq_mul, mul_comm]
    _ = (∫ u in Ioi (0 : ℝ), vRad u * f u) + ∫ u in (Ioi (0 : ℝ))ᶜ, vRad u * f u :=
          (integral_add_compl measurableSet_Ioi hint_prod).symm
    _ = ∫ u in Ioi (0 : ℝ), vRad u * f u := by rw [hcompl_zero, add_zero]

/-! ### 4. Theorem 1: Exact 3D MCP Radial Pushforward Law and Expectation Formula -/

private lemma uniformBallMeasure_eq_inv_smul_restrict {x : E3} {R : ℝ} (hR : 0 < R) :
    TauCeti.Probability.uniformBallMeasure x R =
      (volume (Metric.ball x R))⁻¹ • volume.restrict (Metric.ball x R) := by
  rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero hR.ne', ProbabilityTheory.cond]

/-- **Theorem 1 pushforward law**: the Euclidean norm of a uniform point in `Metric.ball x R`
under `TauCeti.Probability.uniformBallMeasure x R` has Lebesgue density `mcpCondPdf R ‖x‖`. -/
theorem map_norm_uniformBallMeasure_eq_withDensity {x : E3} {R : ℝ} (hR : 0 < R) :
    (TauCeti.Probability.uniformBallMeasure x R).map (fun y : E3 ↦ ‖y‖) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (mcpCondPdf R ‖x‖ r)) := by
  have hvol := volume_ball_three_eq_ofReal x hR.le
  have hden_pos : 0 < (4 / 3) * Real.pi * R ^ 3 := by positivity
  have hpos : volume (Metric.ball x R) ≠ 0 := by
    rw [hvol, ne_eq, ENNReal.ofReal_eq_zero]; linarith
  rw [uniformBallMeasure_eq_inv_smul_restrict hR]
  refine map_norm_uniformSet_eq_withDensity hpos (volume_ball_three_ne_top x R)
    (fun r ↦ mcpCondPdf_nonneg hR (norm_nonneg x))
    (fun r hr ↦ mcpCondPdf_eq_zero_of_lt_zero hr)
    (integrable_mcpCondPdf (norm_nonneg x)) fun r hr ↦ ?_
  have hfin_inter : volume (Metric.ball (0 : E3) r ∩ Metric.ball x R) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_three_ne_top x R) (measure_mono inter_subset_right)
  rw [← ENNReal.ofReal_toReal hfin_inter, hvol,
    ← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le),
    ← measureReal_def, inv_mul_eq_div,
    volume_real_ball_inter_ball_div_eq_mcpCondCdf hR hr x,
    mcpCondCdf_eq_integral_mcpCondPdf hR (norm_nonneg x) hr]

/-- Translation form of Theorem 1: the distance `‖y + x‖` from a parent at `x` plus a uniform
offset `y` distributed according to `TauCeti.Probability.uniformBallMeasure 0 R` has Lebesgue
density `mcpCondPdf R ‖x‖`. -/
theorem map_norm_add_uniformBallMeasure_eq_withDensity {x : E3} {R : ℝ} (hR : 0 < R) :
    (TauCeti.Probability.uniformBallMeasure (0 : E3) R).map (fun y : E3 ↦ ‖y + x‖) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (mcpCondPdf R ‖x‖ r)) := by
  have hadd : (fun y : E3 ↦ ‖y + x‖) = (fun y : E3 ↦ ‖y‖) ∘ (x + ·) := by
    ext y; simp [add_comm]
  rw [hadd, ← Measure.map_map continuous_norm.measurable (measurable_const_add x),
    ← TauCeti.Probability.uniformBallMeasure_eq_map_const_add x R]
  exact map_norm_uniformBallMeasure_eq_withDensity hR

/-- Radial expectation formula for a single 3D MCP cluster centered at `z`: integrating a bounded
measurable radial function `y ↦ vRad ‖y‖` uniformly over `Metric.ball z R` equals integrating
`vRad u * mcpCondPdf R ‖z‖ u` over `u ∈ Ioi 0`. -/
theorem integral_radial_ball_eq_integral_mcpCondPdf {R : ℝ} (hR : 0 < R) (z : E3)
    {vRad : ℝ → ℝ} (hv_meas : Measurable vRad) (hv_bdd : ∃ C : ℝ, ∀ u : ℝ, |vRad u| ≤ C) :
    ((4 / 3) * Real.pi * R ^ 3)⁻¹ * ∫ y in Metric.ball z R, vRad ‖y‖ =
      ∫ u in Ioi (0 : ℝ), vRad u * mcpCondPdf R ‖z‖ u := by
  have hmap := map_norm_uniformBallMeasure_eq_withDensity (x := z) hR
  rw [uniformBallMeasure_eq_inv_smul_restrict hR] at hmap
  exact integral_radial_uniformSet (by positivity) (volume_ball_three_eq_ofReal z hR.le)
    (integrable_mcpCondPdf (norm_nonneg z)) (fun r ↦ mcpCondPdf_nonneg hR (norm_nonneg z))
    (fun r hr ↦ mcpCondPdf_eq_zero_of_lt_zero hr) hmap hv_meas hv_bdd

/-! ### 5. Theorem 2: Exact 3D MCP-H Self-Hole Radial Pushforward Law and Expectation Formula -/

/-- **Theorem 2 pushforward law**: the Euclidean norm of a uniform point in the spherical shell
`Metric.ball x R \ Metric.ball x r₀` has Lebesgue density `mcphUpperCondPdf R r₀ ‖x‖`. -/
theorem map_norm_uniformAnnulusMeasure_eq_withDensity {x : E3} {R r₀ : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) :
    (uniformAnnulusMeasure x R r₀).map (fun y : E3 ↦ ‖y‖) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (mcphUpperCondPdf R r₀ ‖x‖ r)) := by
  have hvol := volume_annulus_three_eq_ofReal x hr₀.le hR.le
  have hcube : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀.le (by decide))
  have hden_pos : 0 < (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3) := by positivity
  have hpos : volume (Metric.ball x R \ Metric.ball x r₀) ≠ 0 := by
    rw [hvol, ne_eq, ENNReal.ofReal_eq_zero]; linarith
  rw [uniformAnnulusMeasure_def]
  refine map_norm_uniformSet_eq_withDensity hpos (volume_annulus_three_ne_top x R r₀)
    (fun r ↦ mcphUpperCondPdf_nonneg hr₀ hR (norm_nonneg x))
    (fun r hr ↦ mcphUpperCondPdf_eq_zero_of_lt_zero hr₀ hR (norm_nonneg x) hr)
    (integrable_mcphUpperCondPdf hr₀ hR (norm_nonneg x)) fun r hr ↦ ?_
  have hfin_inter :
      volume (Metric.ball (0 : E3) r ∩ (Metric.ball x R \ Metric.ball x r₀)) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_annulus_three_ne_top x R r₀) (measure_mono inter_subset_right)
  rw [← ENNReal.ofReal_toReal hfin_inter, hvol,
    ← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le),
    ← measureReal_def, inv_mul_eq_div,
    volume_real_ball_inter_annulus_div_eq_mcphUpperCondCdf hr₀ hR hr x,
    mcphUpperCondCdf_eq_integral_mcphUpperCondPdf hr₀ hR (norm_nonneg x) hr]

/-- Translation form of Theorem 2: the distance `‖y + x‖` from a parent at `x` plus a uniform
offset `y ∈ Metric.ball 0 R \ Metric.ball 0 r₀` has Lebesgue density
`mcphUpperCondPdf R r₀ ‖x‖`. -/
theorem map_norm_add_uniformAnnulusMeasure_eq_withDensity {x : E3} {R r₀ : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) :
    (uniformAnnulusMeasure (0 : E3) R r₀).map (fun y : E3 ↦ ‖y + x‖) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (mcphUpperCondPdf R r₀ ‖x‖ r)) := by
  have hcomp : (fun y : E3 ↦ ‖y + x‖) = (fun y : E3 ↦ ‖y‖) ∘ (fun y : E3 ↦ y + x) := rfl
  have hpre : (fun y : E3 ↦ y + x) ⁻¹' (Metric.ball x R \ Metric.ball x r₀) =
      Metric.ball (0 : E3) R \ Metric.ball (0 : E3) r₀ := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  have hmeas : MeasurableSet (Metric.ball x R \ Metric.ball x r₀) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  rw [hcomp, ← Measure.map_map continuous_norm.measurable (measurable_add_const x),
    uniformAnnulusMeasure_def, map_add_annulus hmeas hpre, ← uniformAnnulusMeasure_def]
  exact map_norm_uniformAnnulusMeasure_eq_withDensity hr₀ hR

/-- Radial expectation formula for a single 3D MCP-H self-hole cluster centered at `z`: integrating
a bounded measurable radial function `y ↦ vRad ‖y‖` uniformly over
`Metric.ball z R \ Metric.ball z r₀` equals integrating `vRad u * mcphUpperCondPdf R r₀ ‖z‖ u`
over `u ∈ Ioi 0`. -/
theorem integral_radial_annulus_eq_integral_mcphUpperCondPdf {R r₀ : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (z : E3)
    {vRad : ℝ → ℝ} (hv_meas : Measurable vRad) (hv_bdd : ∃ C : ℝ, ∀ u : ℝ, |vRad u| ≤ C) :
    ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
        ∫ y in Metric.ball z R \ Metric.ball z r₀, vRad ‖y‖ =
      ∫ u in Ioi (0 : ℝ), vRad u * mcphUpperCondPdf R r₀ ‖z‖ u := by
  have hcube : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀.le (by decide))
  have hmap := map_norm_uniformAnnulusMeasure_eq_withDensity (x := z) hr₀ hR
  rw [uniformAnnulusMeasure_def] at hmap
  exact integral_radial_uniformSet (by positivity)
    (volume_annulus_three_eq_ofReal z hr₀.le hR.le)
    (integrable_mcphUpperCondPdf hr₀ hR (norm_nonneg z))
    (fun r ↦ mcphUpperCondPdf_nonneg hr₀ hR (norm_nonneg z))
    (fun r hr ↦ mcphUpperCondPdf_eq_zero_of_lt_zero hr₀ hR (norm_nonneg z) hr)
    hmap hv_meas hv_bdd

end

end Papers.arxiv_2210_06065

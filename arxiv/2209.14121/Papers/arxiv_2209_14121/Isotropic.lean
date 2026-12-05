module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.TypicalTriangle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Triangle Probability in the Isotropic Case

This module formalizes Section 3 (`\label{sec:IsotropicCase}`) of Heerten, Krecklenberg, and
Thäle (`arXiv:2209.14121`), computing the proportion `p_3(G_unif) = 2 - π² / 6` of triangles
in an isotropic stationary Poisson line tessellation (Miles' 1964 theorem) via the general
triangle probability formula `triangleProb`.

## Main declarations

* `Papers.«arxiv-2209.14121».uniformDirectionalMeasure`,
  `Papers.«arxiv-2209.14121».periodicUniformMeasure`,
  `Papers.«arxiv-2209.14121».periodicDirectionalMeasure_uniform`: the uniform directional
  distribution `G_unif` on `[0, π)` with constant Lebesgue density `1 / π`, its periodic
  extension to `[-π, π)`, and identification with `periodicDirectionalMeasure`.
* `Papers.«arxiv-2209.14121».isProbabilityMeasure_uniformDirectionalMeasure`,
  `Papers.«arxiv-2209.14121».nonDegenerate_uniformDirectionalMeasure`: verification that `G_unif`
  is a non-degenerate directional probability measure.
* `Papers.«arxiv-2209.14121».directionalIntensity_uniform`,
  `Papers.«arxiv-2209.14121».jointIntersectionIntensity_uniform`: constant intersection
  intensities `λ(ϕ) = λ = 2 / π` for `G_unif`.
* `Papers.«arxiv-2209.14121».isotropicDoubleIntegral`,
  `Papers.«arxiv-2209.14121».triangleProb_uniform_eq_double_integral`: reduction of
  `triangleProb uniformDirectionalMeasure` to the double integral `\eqref{eq:IsoInt2}`.
* `Papers.«arxiv-2209.14121».isotropic_trig_identity`,
  `Papers.«arxiv-2209.14121».isotropic_inner_integral`,
  `Papers.«arxiv-2209.14121».isotropic_outer_integral_eval`: trigonometric simplification, inner
  `s`-integration, and outer integration evaluating `isotropicDoubleIntegral` to `2 - π² / 6`.
* `Papers.«arxiv-2209.14121».miles_triangleProb_uniform`: Miles' theorem
  `triangleProb uniformDirectionalMeasure = 2 - π² / 6` (`\eqref{eq:p3Uniform}`,
  `\eqref{eq:IsotropicIntegral}`).

## Source correspondence

* Section 3 (`\label{sec:IsotropicCase}`, `Triangles_Final.tex:661-719`):
  `uniformDirectionalMeasure`, `periodicUniformMeasure`, `periodicDirectionalMeasure_uniform`,
  `directionalIntensity_uniform`, `jointIntersectionIntensity_uniform`.
* `\label{eq:IsoInt2}` (`Triangles_Final.tex:709`):
  `isotropicDoubleIntegral`, `triangleProb_uniform_eq_double_integral`.
* `\label{eq:IsotropicIntegral}` (`Triangles_Final.tex:714-715`) and `\label{eq:p3Uniform}`
  (`Triangles_Final.tex:331`):
  `isotropic_trig_identity`, `isotropic_inner_integral`, `isotropic_outer_integral_eval`,
  `miles_triangleProb_uniform`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2209_14121

/-! ### Uniform directional distribution `G_unif` and intersection intensities -/

/-- The isotropic (uniform) directional distribution `G_unif` on `[0, π)` with constant Lebesgue
density `1 / π` (`Triangles_Final.tex:663`). -/
def uniformDirectionalMeasure : Measure ℝ :=
  (ENNReal.ofReal (1 / Real.pi)) • (volume.restrict (Ico 0 Real.pi))

/-- Periodic extension of `uniformDirectionalMeasure` to `[-π, π)` with constant Lebesgue density
`1 / π` (`Triangles_Final.tex:429, 682`). -/
def periodicUniformMeasure : Measure ℝ :=
  (ENNReal.ofReal (1 / Real.pi)) • (volume.restrict (Ico (-Real.pi) Real.pi))

lemma uniformDirectionalMeasure_def :
    uniformDirectionalMeasure =
      (ENNReal.ofReal (1 / Real.pi)) • (volume.restrict (Ico 0 Real.pi)) := rfl

lemma periodicUniformMeasure_def :
    periodicUniformMeasure =
      (ENNReal.ofReal (1 / Real.pi)) • (volume.restrict (Ico (-Real.pi) Real.pi)) := rfl

lemma uniformDirectionalMeasure_Ico_zero_sub {ϕ₁ : ℝ} (hϕ₁0 : 0 ≤ ϕ₁) (hϕ₁pi : ϕ₁ ≤ Real.pi) :
    (uniformDirectionalMeasure (Ico 0 (Real.pi - ϕ₁))).toReal = (Real.pi - ϕ₁) / Real.pi := by
  have hsub : Ico 0 (Real.pi - ϕ₁) ⊆ Ico 0 Real.pi := Ico_subset_Ico_right (by linarith)
  have hnonneg : 0 ≤ Real.pi - ϕ₁ := by linarith
  have hpi : 0 ≤ 1 / Real.pi := one_div_nonneg.mpr Real.pi_pos.le
  rw [uniformDirectionalMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub, Real.volume_Ico, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hpi, ENNReal.toReal_ofReal hnonneg]
  ring

/-- `uniformDirectionalMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformDirectionalMeasure :
    IsProbabilityMeasure uniformDirectionalMeasure := by
  rw [isProbabilityMeasure_iff, uniformDirectionalMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr Real.pi_pos.le),
    one_div_mul_cancel Real.pi_pos.ne', ENNReal.ofReal_one]

/-- `uniformDirectionalMeasure` is a non-degenerate directional distribution on `[0, π)`. -/
theorem nonDegenerate_uniformDirectionalMeasure :
    NonDegenerateDirectionalMeasure uniformDirectionalMeasure where
  isProbability := isProbabilityMeasure_uniformDirectionalMeasure
  support_Ico := by
    rw [uniformDirectionalMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero]
  atom_lt_one θ _ := by
    have hzero : uniformDirectionalMeasure {θ} = 0 := by
      rw [uniformDirectionalMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton θ),
        measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]
    rw [hzero]
    exact zero_lt_one

/-- The periodic extension `periodicDirectionalMeasure uniformDirectionalMeasure` equals
`periodicUniformMeasure`. -/
theorem periodicDirectionalMeasure_uniform :
    periodicDirectionalMeasure uniformDirectionalMeasure = periodicUniformMeasure := by
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  have hres :
      uniformDirectionalMeasure.restrict (Ico 0 Real.pi) = uniformDirectionalMeasure := by
    rw [uniformDirectionalMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict measurableSet_Ico, inter_self]
  have hmap :
      (volume.restrict (Ico 0 Real.pi)).map (fun θ ↦ θ - Real.pi) =
        volume.restrict (Ico (-Real.pi) 0) := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
      show (fun θ : ℝ ↦ θ - Real.pi) ⁻¹' s ∩ Ico 0 Real.pi =
          (fun θ : ℝ ↦ θ + (-Real.pi)) ⁻¹' (s ∩ Ico (-Real.pi) 0) by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_Ico, sub_eq_add_neg]
        constructor
        · rintro ⟨hθs, h0, hpi⟩
          exact ⟨hθs, by linarith, by linarith⟩
        · rintro ⟨hθs, hlo, hhi⟩
          exact ⟨hθs, by linarith, by linarith⟩,
      measure_preimage_add_right]
  have hdisj : Disjoint (Ico (-Real.pi) 0) (Ico 0 Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hunion : Ico (-Real.pi) 0 ∪ Ico 0 Real.pi = Ico (-Real.pi) Real.pi :=
    Ico_union_Ico_eq_Ico (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le
  rw [periodicDirectionalMeasure_def, hres, uniformDirectionalMeasure_def,
    Measure.map_smul _ hm.aemeasurable, hmap, ← smul_add, add_comm,
    ← Measure.restrict_union hdisj measurableSet_Ico, hunion, ← periodicUniformMeasure_def]

private lemma intervalIntegral_abs_sin_sub {ϕ : ℝ} (hϕ0 : 0 ≤ ϕ) (hϕpi : ϕ ≤ Real.pi) :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.sin (ϕ - θ)| = 2 := by
  have hint : IntervalIntegrable (fun θ ↦ |Real.sin (ϕ - θ)|) volume 0 Real.pi :=
    ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs).intervalIntegrable
      0 Real.pi
  have hmem : ϕ ∈ uIcc 0 Real.pi := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact ⟨hϕ0, hϕpi⟩
  have hint1 : IntervalIntegrable (fun θ ↦ |Real.sin (ϕ - θ)|) volume 0 ϕ :=
    hint.mono_set (uIcc_subset_uIcc_left hmem)
  have hint2 : IntervalIntegrable (fun θ ↦ |Real.sin (ϕ - θ)|) volume ϕ Real.pi :=
    hint.mono_set (uIcc_subset_uIcc_right hmem)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : (∫ θ in (0 : ℝ)..ϕ, |Real.sin (ϕ - θ)|) = 1 - Real.cos ϕ := by
    have hcongr : EqOn (fun θ ↦ |Real.sin (ϕ - θ)|) (fun θ ↦ Real.sin (ϕ - θ)) (uIcc 0 ϕ) := by
      intro θ hθ
      rw [uIcc_of_le hϕ0] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
        (by linarith [hθ.1]))
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ θ ∈ uIcc 0 ϕ, HasDerivAt (fun θ ↦ Real.cos (ϕ - θ)) (Real.sin (ϕ - θ)) θ := by
      intro θ _
      exact ((Real.hasDerivAt_cos (ϕ - θ)).comp θ ((hasDerivAt_id θ).const_sub ϕ)).congr_deriv
        (by ring)
    have hint1' : IntervalIntegrable (fun θ ↦ Real.sin (ϕ - θ)) volume 0 ϕ :=
      (Real.continuous_sin.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 ϕ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1', sub_self, sub_zero,
      Real.cos_zero]
  have h2 : (∫ θ in ϕ..Real.pi, |Real.sin (ϕ - θ)|) = 1 + Real.cos ϕ := by
    have hcongr :
        EqOn (fun θ ↦ |Real.sin (ϕ - θ)|) (fun θ ↦ Real.sin (θ - ϕ)) (uIcc ϕ Real.pi) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le hϕpi] at hθ
      have hneg : Real.sin (ϕ - θ) = -Real.sin (θ - ϕ) := by
        rw [← Real.sin_neg]
        ring_nf
      rw [hneg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hθ.2]))
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv :
        ∀ θ ∈ uIcc ϕ Real.pi, HasDerivAt (fun θ ↦ -Real.cos (θ - ϕ)) (Real.sin (θ - ϕ)) θ := by
      intro θ _
      exact (((Real.hasDerivAt_cos (θ - ϕ)).comp θ ((hasDerivAt_id θ).sub_const ϕ)).neg).congr_deriv
        (by ring)
    have hint2' : IntervalIntegrable (fun θ ↦ Real.sin (θ - ϕ)) volume ϕ Real.pi :=
      (Real.continuous_sin.comp (continuous_id.sub continuous_const)).intervalIntegrable ϕ Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2', sub_self, Real.cos_zero,
      Real.cos_pi_sub]
    ring
  rw [h1, h2]
  ring

/-- For the isotropic directional distribution `G_unif`, the intersection intensity function is
constant: `λ(ϕ) = 2 / π` for every `ϕ ∈ [0, π)` (`Triangles_Final.tex:665`). -/
theorem directionalIntensity_uniform {ϕ : ℝ} (hϕ : ϕ ∈ Ico 0 Real.pi) :
    directionalIntensity uniformDirectionalMeasure ϕ = 2 / Real.pi := by
  rw [directionalIntensity_def, uniformDirectionalMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Ico, inter_self, integral_smul_measure,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral_abs_sin_sub hϕ.1 hϕ.2.le]
  ring

/-- For the isotropic directional distribution `G_unif`, the total intersection intensity is
`λ = 2 / π` (`Triangles_Final.tex:665`). -/
theorem jointIntersectionIntensity_uniform :
    jointIntersectionIntensity uniformDirectionalMeasure = 2 / Real.pi := by
  rw [jointIntersectionIntensity_def]
  have hcongr :
      EqOn (directionalIntensity uniformDirectionalMeasure) (fun _ ↦ 2 / Real.pi)
        (Ico 0 Real.pi) :=
    fun ϕ hϕ ↦ directionalIntensity_uniform hϕ
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, smul_eq_mul,
    Measure.real_def, uniformDirectionalMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ico, inter_self, Real.volume_Ico, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp

/-! ### Double-integral representation `\eqref{eq:IsoInt2}` -/

/-- Double-integral representation `\eqref{eq:IsoInt2}` (`Triangles_Final.tex:709`) of the
isotropic triangle probability `p_3(G_unif)`. -/
def isotropicDoubleIntegral : ℝ :=
  ∫ ϕ₁ in Ioo 0 Real.pi,
    ((Real.pi - ϕ₁) / Real.pi) *
      ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) 0,
        (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
          (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂))

lemma isotropicDoubleIntegral_def :
    isotropicDoubleIntegral =
      ∫ ϕ₁ in Ioo 0 Real.pi,
        ((Real.pi - ϕ₁) / Real.pi) *
          ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) 0,
            (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
              (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂)) := rfl

private lemma sin_sub_sin_sub_sin_ne_zero {ϕ₁ ϕ₂ : ℝ}
    (hϕ₁0 : 0 < ϕ₁) (hϕ₁pi : ϕ₁ < Real.pi) (hϕ₂lo : ϕ₁ - Real.pi < ϕ₂) (hϕ₂hi : ϕ₂ < 0) :
    Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂) ≠ 0 := by
  have hsin₁ : 0 < Real.sin ϕ₁ := Real.sin_pos_of_pos_of_lt_pi hϕ₁0 hϕ₁pi
  have hsin₂ : Real.sin ϕ₂ < 0 := by
    have hpos : 0 < Real.sin (-ϕ₂) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  have hsin_sub : 0 < Real.sin (ϕ₁ - ϕ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

/-! ### Trigonometric simplification and evaluation of `\eqref{eq:IsotropicIntegral}` -/

/-- Trigonometric identity rewriting the integrand of `\eqref{eq:IsoInt2}` under the change of
variables `ϕ₂ = -s` with `0 < ϕ₁ < π` and `0 < s < π - ϕ₁` (`\eqref{eq:IsotropicIntegral}`,
`Triangles_Final.tex:714`). -/
theorem isotropic_trig_identity {ϕ₁ s : ℝ}
    (hϕ₁0 : 0 < ϕ₁) (hϕ₁pi : ϕ₁ < Real.pi) (hs0 : 0 < s) (hspi : s < Real.pi - ϕ₁) :
    (Real.sin ϕ₁ * Real.sin (-s) * Real.sin (ϕ₁ - (-s))) /
        (Real.sin (-s) - Real.sin ϕ₁ - Real.sin (ϕ₁ - (-s))) =
      Real.sin (ϕ₁ / 2) * (Real.sin (s + ϕ₁ / 2) - Real.sin (ϕ₁ / 2)) := by
  have hden : Real.sin (-s) - Real.sin ϕ₁ - Real.sin (ϕ₁ - (-s)) ≠ 0 :=
    sin_sub_sin_sub_sin_ne_zero hϕ₁0 hϕ₁pi (by linarith) (by linarith)
  rw [div_eq_iff hden]
  have hsub_eq : ϕ₁ - (-s) = ϕ₁ + s := by ring
  have hsin_eq : Real.sin ϕ₁ = 2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) := by
    have := Real.sin_two_mul (ϕ₁ / 2)
    rwa [two_mul, add_halves] at this
  have hcos_eq : Real.cos ϕ₁ = Real.cos (ϕ₁ / 2) ^ 2 - Real.sin (ϕ₁ / 2) ^ 2 := by
    have := Real.cos_two_mul' (ϕ₁ / 2)
    rwa [two_mul, add_halves] at this
  rw [hsub_eq, Real.sin_neg, Real.sin_add, Real.sin_add, hsin_eq, hcos_eq]
  have h1 : Real.cos (ϕ₁ / 2) ^ 2 = 1 - Real.sin (ϕ₁ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ϕ₁ / 2)]
  have h2 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq s]
  have hfac :
      -Real.sin s - 2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) -
          (2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * Real.cos s +
            (Real.cos (ϕ₁ / 2) ^ 2 - Real.sin (ϕ₁ / 2) ^ 2) * Real.sin s) =
        -2 * Real.cos (ϕ₁ / 2) *
          (Real.cos (ϕ₁ / 2) * Real.sin s + Real.sin (ϕ₁ / 2) * (Real.cos s + 1)) := by
    calc
      -Real.sin s - 2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) -
          (2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * Real.cos s +
            (Real.cos (ϕ₁ / 2) ^ 2 - Real.sin (ϕ₁ / 2) ^ 2) * Real.sin s)
        = -2 * (1 - Real.sin (ϕ₁ / 2) ^ 2) * Real.sin s -
            2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * (Real.cos s + 1) := by
            conv_lhs => rw [h1]
            ring
      _ = -2 * Real.cos (ϕ₁ / 2) ^ 2 * Real.sin s -
            2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * (Real.cos s + 1) := by rw [← h1]
      _ = -2 * Real.cos (ϕ₁ / 2) *
            (Real.cos (ϕ₁ / 2) * Real.sin s + Real.sin (ϕ₁ / 2) * (Real.cos s + 1)) := by ring
  rw [hfac]
  calc
    2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * -Real.sin s *
          (2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * Real.cos s +
            (Real.cos (ϕ₁ / 2) ^ 2 - Real.sin (ϕ₁ / 2) ^ 2) * Real.sin s)
      = -2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) *
          (Real.cos (ϕ₁ / 2) ^ 2 * Real.sin s ^ 2 +
            2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * Real.sin s * Real.cos s +
            Real.sin (ϕ₁ / 2) ^ 2 * ((1 - Real.sin s ^ 2) - 1)) := by ring
    _ = -2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) *
          (Real.cos (ϕ₁ / 2) ^ 2 * Real.sin s ^ 2 +
            2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) * Real.sin s * Real.cos s +
            Real.sin (ϕ₁ / 2) ^ 2 * (Real.cos s ^ 2 - 1)) := by rw [← h2]
    _ = Real.sin (ϕ₁ / 2) *
          (Real.sin s * Real.cos (ϕ₁ / 2) + Real.cos s * Real.sin (ϕ₁ / 2) - Real.sin (ϕ₁ / 2)) *
          (-2 * Real.cos (ϕ₁ / 2) *
            (Real.cos (ϕ₁ / 2) * Real.sin s + Real.sin (ϕ₁ / 2) * (Real.cos s + 1))) := by ring

/-- Evaluation of the inner `s`-integral on `(0, π - ϕ₁)` for `ϕ₁ < π` in
`\eqref{eq:IsotropicIntegral}` (`Triangles_Final.tex:715`). -/
theorem isotropic_inner_integral {ϕ₁ : ℝ} (hϕ₁pi : ϕ₁ < Real.pi) :
    (∫ s in Ioo (0 : ℝ) (Real.pi - ϕ₁),
        Real.sin (ϕ₁ / 2) * (Real.sin (s + ϕ₁ / 2) - Real.sin (ϕ₁ / 2))) =
      (1 / 2) * (2 * Real.sin ϕ₁ - (Real.pi - ϕ₁) * (1 - Real.cos ϕ₁)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv :
      ∀ s ∈ uIcc 0 (Real.pi - ϕ₁),
        HasDerivAt
          (fun s ↦ Real.sin (ϕ₁ / 2) * (-Real.cos (s + ϕ₁ / 2) - s * Real.sin (ϕ₁ / 2)))
          (Real.sin (ϕ₁ / 2) * (Real.sin (s + ϕ₁ / 2) - Real.sin (ϕ₁ / 2))) s := by
    intro s _
    have hcos : HasDerivAt (fun s ↦ -Real.cos (s + ϕ₁ / 2)) (Real.sin (s + ϕ₁ / 2)) s := by
      exact (((Real.hasDerivAt_cos (s + ϕ₁ / 2)).comp s
        ((hasDerivAt_id s).add_const _)).neg).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s ↦ s * Real.sin (ϕ₁ / 2)) (Real.sin (ϕ₁ / 2)) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.sin (ϕ₁ / 2))
    exact (hcos.sub hlin).const_mul (Real.sin (ϕ₁ / 2))
  have hint :
      IntervalIntegrable
        (fun s ↦ Real.sin (ϕ₁ / 2) * (Real.sin (s + ϕ₁ / 2) - Real.sin (ϕ₁ / 2)))
        volume 0 (Real.pi - ϕ₁) :=
    (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_id.add continuous_const)).sub
        continuous_const)).intervalIntegrable 0 (Real.pi - ϕ₁)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hang : Real.pi - ϕ₁ + ϕ₁ / 2 = Real.pi - ϕ₁ / 2 := by ring
  have hsin_eq : Real.sin ϕ₁ = 2 * Real.sin (ϕ₁ / 2) * Real.cos (ϕ₁ / 2) := by
    have := Real.sin_two_mul (ϕ₁ / 2)
    rwa [two_mul, add_halves] at this
  have hcos_eq : Real.cos ϕ₁ = Real.cos (ϕ₁ / 2) ^ 2 - Real.sin (ϕ₁ / 2) ^ 2 := by
    have := Real.cos_two_mul' (ϕ₁ / 2)
    rwa [two_mul, add_halves] at this
  rw [hang, Real.cos_pi_sub, zero_add, zero_mul, sub_zero, hsin_eq, hcos_eq]
  have h1 : Real.sin (ϕ₁ / 2) ^ 2 + Real.cos (ϕ₁ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (ϕ₁ / 2)
  linear_combination (-(Real.pi - ϕ₁) / 2) * h1

private lemma isoInner_eq {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    (∫ ψ in Ioo (δ - Real.pi) 0,
        (Real.sin δ * Real.sin ψ * Real.sin (δ - ψ)) /
          (Real.sin ψ - Real.sin δ - Real.sin (δ - ψ))) =
      (1 / 2) * (2 * Real.sin δ - (Real.pi - δ) * (1 - Real.cos δ)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun ψ ↦
      (Real.sin δ * Real.sin ψ * Real.sin (δ - ψ)) /
        (Real.sin ψ - Real.sin δ - Real.sin (δ - ψ)))
    (a := 0) (b := Real.pi - δ)
  have hb : -(Real.pi - δ) = δ - Real.pi := by ring
  rw [neg_zero, hb] at hneg
  rw [← hneg, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have htrig :
      EqOn
        (fun s ↦
          (Real.sin δ * Real.sin (-s) * Real.sin (δ - (-s))) /
            (Real.sin (-s) - Real.sin δ - Real.sin (δ - (-s))))
        (fun s ↦ Real.sin (δ / 2) * (Real.sin (s + δ / 2) - Real.sin (δ / 2)))
        (Ioo 0 (Real.pi - δ)) :=
    fun s hs ↦ isotropic_trig_identity hδ0 hδpi hs.1 hs.2
  rw [setIntegral_congr_fun measurableSet_Ioo htrig]
  exact isotropic_inner_integral hδpi

private lemma setIntegral_Ico_uniformDirectionalMeasure (f : ℝ → ℝ) :
    (∫ θ in Ico 0 Real.pi, f θ ∂uniformDirectionalMeasure) =
      (1 / Real.pi) * ∫ θ in Ioo 0 Real.pi, f θ := by
  rw [uniformDirectionalMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Ico, inter_self, integral_smul_measure,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
    integral_Ico_eq_integral_Ioo]

private lemma setIntegral_Ioo_periodicUniformMeasure {a b : ℝ}
    (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) (f : ℝ → ℝ) :
    (∫ θ in Ioo a b, f θ ∂periodicUniformMeasure) =
      (1 / Real.pi) * ∫ θ in Ioo a b, f θ := by
  have hsub : Ioo a b ⊆ Ico (-Real.pi) Real.pi :=
    fun x hx ↦ ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
  rw [periodicUniformMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
    integral_smul_measure, ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le),
    smul_eq_mul]

/-- Reduction of `TypicalTriangle.triangleProb uniformDirectionalMeasure` to the double integral
`isotropicDoubleIntegral` (`\eqref{eq:IsoInt2}`). -/
theorem triangleProb_uniform_eq_double_integral :
    triangleProb uniformDirectionalMeasure = isotropicDoubleIntegral := by
  let g : ℝ → ℝ := fun δ ↦ (1 / 2) * (2 * Real.sin δ - (Real.pi - δ) * (1 - Real.cos δ))
  have hpt :
      ∀ {ϕ₀ ϕ₁ ϕ₂ : ℝ}, ϕ₀ ∈ Ioo 0 Real.pi → ϕ₁ ∈ Ioo 0 Real.pi → ϕ₀ < ϕ₁ →
        ϕ₂ ∈ Ioo (ϕ₁ - Real.pi) ϕ₀ →
        (4 / jointIntersectionIntensity uniformDirectionalMeasure) *
            Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
              unitTriangleWeightedPerimeter uniformDirectionalMeasure ϕ₀ ϕ₁ ϕ₂ =
          Real.pi ^ 2 *
            ((Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₂ - ϕ₀) *
                Real.sin ((ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀))) /
              (Real.sin (ϕ₂ - ϕ₀) - Real.sin (ϕ₁ - ϕ₀) -
                Real.sin ((ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀)))) := by
    intro ϕ₀ ϕ₁ ϕ₂ hϕ₀ hϕ₁ hlt hϕ₂
    have h1 : directionalIntensity uniformDirectionalMeasure ϕ₁ = 2 / Real.pi :=
      directionalIntensity_uniform ⟨hϕ₁.1.le, hϕ₁.2⟩
    have h2 : directionalIntensity uniformDirectionalMeasure ϕ₂ = 2 / Real.pi := by
      by_cases hϕ₂0 : 0 ≤ ϕ₂
      · exact directionalIntensity_uniform ⟨hϕ₂0, hϕ₂.2.trans hϕ₀.2⟩
      · rw [← directionalIntensity_add_pi]
        exact directionalIntensity_uniform ⟨by linarith [hϕ₁.1, hϕ₂.1], by linarith⟩
    have h3 : directionalIntensity uniformDirectionalMeasure (edgeAngle₃ ϕ₀) = 2 / Real.pi := by
      rw [← directionalIntensity_add_pi, edgeAngle₃_def, sub_add_cancel]
      exact directionalIntensity_uniform ⟨hϕ₀.1.le, hϕ₀.2⟩
    have hsinψ_neg : Real.sin (ϕ₂ - ϕ₀) < 0 := by
      have hpos : 0 < Real.sin (-(ϕ₂ - ϕ₀)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₁.1, hϕ₂.1])
      rw [Real.sin_neg] at hpos
      linarith
    have hden :
        Real.sin (ϕ₂ - ϕ₀) - Real.sin (ϕ₁ - ϕ₀) - Real.sin ((ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀)) ≠ 0 :=
      sin_sub_sin_sub_sin_ne_zero (by linarith) (by linarith [hϕ₀.1, hϕ₁.2])
        (by linarith [hϕ₂.1]) (by linarith [hϕ₂.2])
    have hsum := sideLength_sum_eq (z₁ := 1) (ϕ₁ := ϕ₁ - ϕ₀) (ϕ₂ := ϕ₂ - ϕ₀) hsinψ_neg.ne
    rw [one_mul] at hsum
    have hsub_eq : ϕ₁ - ϕ₂ = (ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀) := by ring
    rw [unitTriangleWeightedPerimeter_def, jointIntersectionIntensity_uniform, h1, h2, h3]
    have hden_eq :
        2 / Real.pi + 2 / Real.pi * sideLength₂ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) +
            2 / Real.pi * sideLength₃ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) =
          (2 / Real.pi) *
            ((Real.sin (ϕ₂ - ϕ₀) - Real.sin (ϕ₁ - ϕ₀) -
                Real.sin ((ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀))) /
              Real.sin (ϕ₂ - ϕ₀)) := by
      calc
        2 / Real.pi + 2 / Real.pi * sideLength₂ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) +
            2 / Real.pi * sideLength₃ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀)
          = (2 / Real.pi) * (1 + sideLength₂ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) +
              sideLength₃ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀)) := by ring
        _ = (2 / Real.pi) *
              ((Real.sin (ϕ₂ - ϕ₀) - Real.sin (ϕ₁ - ϕ₀) -
                  Real.sin ((ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀))) /
                Real.sin (ϕ₂ - ϕ₀)) := by rw [hsum]
    rw [hden_eq, hsub_eq]
    have hsinψ : Real.sin (ϕ₂ - ϕ₀) ≠ 0 := hsinψ_neg.ne
    field_simp
    norm_num
  have houter_eq :
      EqOn
        (fun ϕ₀ ↦
          ∫ ϕ₁ in Ico 0 Real.pi,
            ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
              (if ϕ₀ < ϕ₁ then
                (4 / jointIntersectionIntensity uniformDirectionalMeasure) *
                  Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
                    unitTriangleWeightedPerimeter uniformDirectionalMeasure ϕ₀ ϕ₁ ϕ₂
              else 0)
            ∂periodicUniformMeasure ∂uniformDirectionalMeasure)
        (fun ϕ₀ ↦ ∫ δ in Ioo 0 Real.pi, if ϕ₀ + δ < Real.pi then g δ else 0)
        (Ioo 0 Real.pi) := by
    intro ϕ₀ hϕ₀
    dsimp only
    rw [setIntegral_Ico_uniformDirectionalMeasure]
    have hmid_eq :
        EqOn
          (fun ϕ₁ ↦
            ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
              (if ϕ₀ < ϕ₁ then
                (4 / jointIntersectionIntensity uniformDirectionalMeasure) *
                  Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
                    unitTriangleWeightedPerimeter uniformDirectionalMeasure ϕ₀ ϕ₁ ϕ₂
              else 0) ∂periodicUniformMeasure)
          (fun ϕ₁ ↦ Real.pi * if ϕ₀ < ϕ₁ then g (ϕ₁ - ϕ₀) else 0)
          (Ioo 0 Real.pi) := by
      intro ϕ₁ hϕ₁
      dsimp only
      by_cases hlt : ϕ₀ < ϕ₁
      · simp only [hlt, ↓reduceIte]
        rw [setIntegral_Ioo_periodicUniformMeasure (by linarith [hϕ₁.1]) hϕ₀.2.le]
        have hinner_eq :
            EqOn
              (fun ϕ₂ ↦
                (4 / jointIntersectionIntensity uniformDirectionalMeasure) *
                  Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
                    unitTriangleWeightedPerimeter uniformDirectionalMeasure ϕ₀ ϕ₁ ϕ₂)
              (fun ϕ₂ ↦
                Real.pi ^ 2 *
                  ((Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₂ - ϕ₀) *
                      Real.sin ((ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀))) /
                    (Real.sin (ϕ₂ - ϕ₀) - Real.sin (ϕ₁ - ϕ₀) -
                      Real.sin ((ϕ₁ - ϕ₀) - (ϕ₂ - ϕ₀)))))
              (Ioo (ϕ₁ - Real.pi) ϕ₀) :=
          fun ϕ₂ hϕ₂ ↦ hpt hϕ₀ hϕ₁ hlt hϕ₂
        rw [setIntegral_congr_fun measurableSet_Ioo hinner_eq, integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [hϕ₀.1, hϕ₁.2])]
        have htrans :=
          intervalIntegral.integral_comp_sub_right
            (fun ψ ↦
              (Real.sin (ϕ₁ - ϕ₀) * Real.sin ψ * Real.sin ((ϕ₁ - ϕ₀) - ψ)) /
                (Real.sin ψ - Real.sin (ϕ₁ - ϕ₀) - Real.sin ((ϕ₁ - ϕ₀) - ψ)))
            ϕ₀ (a := ϕ₁ - Real.pi) (b := ϕ₀)
        rw [sub_self, show ϕ₁ - Real.pi - ϕ₀ = (ϕ₁ - ϕ₀) - Real.pi by ring] at htrans
        rw [htrans, intervalIntegral.integral_of_le (by linarith [hϕ₀.1, hϕ₁.2]),
          integral_Ioc_eq_integral_Ioo,
          isoInner_eq (by linarith) (by linarith [hϕ₀.1, hϕ₁.2])]
        dsimp only [g]
        field_simp
      · simp only [hlt, ↓reduceIte, mul_zero, integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hmid_eq, integral_const_mul]
    have hmul : (1 / Real.pi) * (Real.pi *
        ∫ ϕ₁ in Ioo 0 Real.pi, if ϕ₀ < ϕ₁ then g (ϕ₁ - ϕ₀) else 0) =
        ∫ ϕ₁ in Ioo 0 Real.pi, if ϕ₀ < ϕ₁ then g (ϕ₁ - ϕ₀) else 0 := by
      field_simp
    rw [hmul, ← integral_indicator measurableSet_Ioo]
    have hind₁ :
        (Ioo 0 Real.pi).indicator (fun ϕ₁ ↦ if ϕ₀ < ϕ₁ then g (ϕ₁ - ϕ₀) else 0) =
          (Ioo ϕ₀ Real.pi).indicator (fun ϕ₁ ↦ g (ϕ₁ - ϕ₀)) := by
      ext ϕ₁
      simp only [indicator, mem_Ioo]
      split_ifs <;> simp_all; linarith
    rw [hind₁, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hϕ₀.2.le,
      intervalIntegral.integral_comp_sub_right g ϕ₀, sub_self,
      intervalIntegral.integral_of_le (by linarith [hϕ₀.2]), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    have hind₂ :
        (Ioo 0 (Real.pi - ϕ₀)).indicator g =
          (Ioo 0 Real.pi).indicator (fun δ ↦ if ϕ₀ + δ < Real.pi then g δ else 0) := by
      ext δ
      simp only [indicator, mem_Ioo]
      split_ifs <;> simp_all <;> linarith [hϕ₀.1]
    rw [hind₂, integral_indicator measurableSet_Ioo]
  rw [triangleProb_def, periodicDirectionalMeasure_uniform,
    setIntegral_Ico_uniformDirectionalMeasure,
    setIntegral_congr_fun measurableSet_Ioo houter_eq]
  let μ : Measure ℝ := volume.restrict (Ioo 0 Real.pi)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_lt_top
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hint_prod :
      Integrable (Function.uncurry fun ϕ₀ δ ↦ if ϕ₀ + δ < Real.pi then g δ else 0)
        (μ.prod μ) := by
    have hm :
        Measurable (Function.uncurry fun ϕ₀ δ ↦ if ϕ₀ + δ < Real.pi then g δ else 0) :=
      Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
        (hg_cont.comp continuous_snd).measurable measurable_const
    refine Integrable.mono' (integrable_const (1 + Real.pi)) hm.aestronglyMeasurable ?_
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) := by
      dsimp only [μ]
      rw [Measure.prod_restrict]
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs]
    split_ifs
    · have hδ0 : 0 ≤ Real.pi - p.2 := by linarith [hp.2.2]
      have hδpi : Real.pi - p.2 ≤ Real.pi := by linarith [hp.2.1]
      have hsin : |Real.sin p.2| ≤ 1 := Real.abs_sin_le_one p.2
      have hcos : |1 - Real.cos p.2| ≤ 2 := by
        have h := abs_sub (1 : ℝ) (Real.cos p.2)
        rw [abs_one] at h
        linarith [Real.abs_cos_le_one p.2]
      have hsub : |2 * Real.sin p.2 - (Real.pi - p.2) * (1 - Real.cos p.2)| ≤ 2 + 2 * Real.pi := by
        have h := abs_sub (2 * Real.sin p.2) ((Real.pi - p.2) * (1 - Real.cos p.2))
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hδ0] at h
        nlinarith
      dsimp only [g]
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith
    · rw [abs_zero]
      linarith [Real.pi_pos]
  rw [integral_integral_swap hint_prod]
  have hswap_inner :
      EqOn
        (fun δ ↦ ∫ ϕ₀ in Ioo 0 Real.pi, if ϕ₀ + δ < Real.pi then g δ else 0)
        (fun δ ↦ (Real.pi - δ) * g δ)
        (Ioo 0 Real.pi) := by
    intro δ hδ
    dsimp only
    rw [← integral_indicator measurableSet_Ioo]
    have hind₃ :
        (Ioo 0 Real.pi).indicator (fun ϕ₀ ↦ if ϕ₀ + δ < Real.pi then g δ else 0) =
          (Ioo 0 (Real.pi - δ)).indicator (fun _ ↦ g δ) := by
      ext ϕ₀
      simp only [indicator, mem_Ioo]
      split_ifs <;> simp_all <;> linarith [hδ.1]
    rw [hind₃, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by linarith [hδ.2])]
  rw [show (∫ δ, ∫ ϕ₀, (if ϕ₀ + δ < Real.pi then g δ else 0) ∂μ ∂μ) =
        ∫ δ in Ioo 0 Real.pi, ∫ ϕ₀ in Ioo 0 Real.pi, if ϕ₀ + δ < Real.pi then g δ else 0 from rfl,
    setIntegral_congr_fun measurableSet_Ioo hswap_inner, ← integral_const_mul]
  have hfinal_congr :
      EqOn
        (fun δ ↦ (1 / Real.pi) * ((Real.pi - δ) * g δ))
        (fun δ ↦
          ((Real.pi - δ) / Real.pi) *
            ∫ ψ in Ioo (δ - Real.pi) 0,
              (Real.sin δ * Real.sin ψ * Real.sin (δ - ψ)) /
                (Real.sin ψ - Real.sin δ - Real.sin (δ - ψ)))
        (Ioo 0 Real.pi) := by
    intro δ hδ
    dsimp only
    rw [isoInner_eq hδ.1 hδ.2]
    dsimp only [g]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hfinal_congr, ← isotropicDoubleIntegral_def]

/-- Evaluation of the outer integral in `\eqref{eq:IsotropicIntegral}` (`Triangles_Final.tex:715`):
`isotropicDoubleIntegral = 2 - π² / 6`. -/
theorem isotropic_outer_integral_eval :
    isotropicDoubleIntegral = 2 - Real.pi ^ 2 / 6 := by
  rw [isotropicDoubleIntegral_def]
  have hcongr :
      EqOn
        (fun ϕ₁ ↦
          ((Real.pi - ϕ₁) / Real.pi) *
            ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) 0,
              (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
                (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂)))
        (fun ϕ₁ ↦
          (1 / (2 * Real.pi)) *
            ((Real.pi - ϕ₁) * (2 * Real.sin ϕ₁ - (Real.pi - ϕ₁) * (1 - Real.cos ϕ₁))))
        (Ioo 0 Real.pi) := by
    intro ϕ₁ hϕ₁
    dsimp only
    rw [isoInner_eq hϕ₁.1 hϕ₁.2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  let H : ℝ → ℝ := fun ϕ ↦
    (1 / 3) * (Real.pi - ϕ) ^ 3 - 4 * (Real.pi - ϕ) * Real.cos ϕ +
      ((Real.pi - ϕ) ^ 2 - 4) * Real.sin ϕ
  have hderiv :
      ∀ ϕ ∈ uIcc 0 Real.pi,
        HasDerivAt H
          ((Real.pi - ϕ) * (2 * Real.sin ϕ - (Real.pi - ϕ) * (1 - Real.cos ϕ))) ϕ := by
    intro ϕ _
    have hsub : HasDerivAt (fun x ↦ Real.pi - x) (-1) ϕ := by
      simpa using (hasDerivAt_id ϕ).const_sub Real.pi
    have hp1 : HasDerivAt (fun x ↦ (1 / 3 : ℝ) * (Real.pi - x) ^ 3)
        (-((Real.pi - ϕ) ^ 2)) ϕ := by
      have hp := (hsub.pow 3).const_mul (1 / 3 : ℝ)
      exact hp.congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x ↦ 4 * (Real.pi - x) * Real.cos x)
        (-4 * Real.cos ϕ + 4 * (Real.pi - ϕ) * (-Real.sin ϕ)) ϕ := by
      have hl : HasDerivAt (fun x ↦ 4 * (Real.pi - x)) (-4) ϕ := by
        simpa using hsub.const_mul (4 : ℝ)
      exact hl.mul (Real.hasDerivAt_cos ϕ)
    have hp3 : HasDerivAt (fun x ↦ ((Real.pi - x) ^ 2 - 4) * Real.sin x)
        ((-2 * (Real.pi - ϕ)) * Real.sin ϕ + ((Real.pi - ϕ) ^ 2 - 4) * Real.cos ϕ) ϕ := by
      have hq : HasDerivAt (fun x ↦ (Real.pi - x) ^ 2 - 4) (-2 * (Real.pi - ϕ)) ϕ := by
        have hq' := (hsub.pow 2).sub_const (4 : ℝ)
        exact hq'.congr_deriv (by ring)
      exact hq.mul (Real.hasDerivAt_sin ϕ)
    exact ((hp1.sub hp2).add hp3).congr_deriv (by ring)
  have hint :
      IntervalIntegrable
        (fun ϕ ↦ (Real.pi - ϕ) * (2 * Real.sin ϕ - (Real.pi - ϕ) * (1 - Real.cos ϕ)))
        volume 0 Real.pi := by
    have hc1 : Continuous (fun ϕ : ℝ ↦ Real.pi - ϕ) := continuous_const.sub continuous_id
    have hc2 : Continuous (fun ϕ : ℝ ↦ 2 * Real.sin ϕ - (Real.pi - ϕ) * (1 - Real.cos ϕ)) :=
      (continuous_const.mul Real.continuous_sin).sub
        (hc1.mul (continuous_const.sub Real.continuous_cos))
    exact (hc1.mul hc2).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [H]
  rw [sub_self, sub_zero, Real.sin_pi, Real.sin_zero, Real.cos_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Miles' theorem (1964): the proportion of triangles in an isotropic stationary Poisson line
tessellation is `p_3(G_unif) = 2 - π² / 6` (`\eqref{eq:p3Uniform}`, `\eqref{eq:IsotropicIntegral}`,
`Triangles_Final.tex:331, 715`). -/
theorem miles_triangleProb_uniform :
    triangleProb uniformDirectionalMeasure = 2 - Real.pi ^ 2 / 6 := by
  rw [triangleProb_uniform_eq_double_integral, isotropic_outer_integral_eval]

end Papers.arxiv_2209_14121

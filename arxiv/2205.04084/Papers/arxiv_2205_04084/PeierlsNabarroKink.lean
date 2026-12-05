module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.FractionalEvolution.HalfLaplacian
public import Papers.arxiv_2205_04084.AllenCahnAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2205_04084.PoissonDtN

/-!
# Unit Peierls–Nabarro Kink and Errata Witnesses

Formalization of the unit-normalized Peierls–Nabarro kink `u(x) = 1 / 2 + π⁻¹ arctan x` and its
associated `C³` double-well potential `W` on `ℝ`, proving non-vacuity of the sharp fractional
Allen–Cahn asymptotics and strict refutations of the sign and missing-constant discrepancies in
Section 3 of Debajyoti Choudhuri,
*A quick sneak-peek at the $s$-fractional Laplacian operator* (`arXiv:2205.04084`).

## Main declarations

* `Papers.arxiv_2205_04084.unitPeierlsNabarroKink`,
  `Papers.arxiv_2205_04084.contDiff_unitPeierlsNabarroKink`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_unitPeierlsNabarroKink`:
  normalized kink `1 / 2 + π⁻¹ arctan x`, range `(0, 1)`, smoothness, tail limits, and exact
  half-Laplacian evaluation `(-Δ)^{1/2} u(x) = π⁻¹ x / (1 + x²)`.
* `Papers.arxiv_2205_04084.unitPeierlsNabarroPotential`,
  `Papers.arxiv_2205_04084.contDiff_three_unitPeierlsNabarroPotential`,
  `Papers.arxiv_2205_04084.deriv_unitPeierlsNabarroPotential_eq`,
  `Papers.arxiv_2205_04084.secondDeriv_unitPeierlsNabarroPotential_eq`:
  piecewise `C³` double-well potential matching `(1 / 2) sin²(π t) / π²` on `[0, 1]` and
  quadratic wells outside `[0, 1]`.
* `Papers.arxiv_2205_04084.fracLaplacian1D_unitPeierlsNabarroKink_add_deriv_eq_zero`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_unitPeierlsNabarroKink_one_ne_deriv`,
  `Papers.arxiv_2205_04084.allen_cahn_heaviside_asymptotic_unitPeierlsNabarroKink`,
  `Papers.arxiv_2205_04084.not_allen_cahn_unnormalized_heaviside_asymptotic`:
  exact PDE identity `(-Δ)^{1/2} u + W'(u) = 0`, non-vacuity instantiation of
  `allen_cahn_heaviside_asymptotic_symm`, and refutations of the unflipped sign and omitted
  normalization constant `c_{1, 1} = π⁻¹`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, Surprise 1 (`\label{allen-cahn-type}`, lines 150–155):
    `Papers.arxiv_2205_04084.allen_cahn_heaviside_asymptotic_unitPeierlsNabarroKink`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_unitPeierlsNabarroKink_one_ne_deriv`,
    `Papers.arxiv_2205_04084.not_allen_cahn_unnormalized_heaviside_asymptotic`.

## Formalization Notes

* Display `\eqref{allen-cahn-type}` (line 152) writes `(-Δ)^s v = W'(v)`, refuted at `x = 1` by
  `Papers.arxiv_2205_04084.fracLaplacian1D_unitPeierlsNabarroKink_one_ne_deriv` for the smooth
  kink solving `(-Δ)^{1/2} u + W'(u) = 0`
  (`fracLaplacian1D_unitPeierlsNabarroKink_add_deriv_eq_zero`).
* Theorem `\ref{asyp_res1}` (line 153) omits the factor `c_{1, 2s} = fracLaplacianConst1D s`
  (`π⁻¹` at `s = 1 / 2`), refuted on the unit Peierls–Nabarro kink by
  `Papers.arxiv_2205_04084.not_allen_cahn_unnormalized_heaviside_asymptotic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section UnitKink

/-- Unit-normalized Peierls–Nabarro kink connecting `0` at `-∞` to `1` at `+∞` with
`u(0) = 1 / 2`, given by `1 / 2 + π⁻¹ * Real.arctan x`. -/
def unitPeierlsNabarroKink (x : ℝ) : ℝ :=
  1 / 2 + Real.pi⁻¹ * Real.arctan x

/-- Definitional formula for `unitPeierlsNabarroKink`. -/
@[simp]
theorem unitPeierlsNabarroKink_def (x : ℝ) :
    unitPeierlsNabarroKink x = 1 / 2 + Real.pi⁻¹ * Real.arctan x := by rfl

/-- Value of the unit Peierls–Nabarro kink at `0`. -/
theorem unitPeierlsNabarroKink_zero : unitPeierlsNabarroKink 0 = 1 / 2 := by
  rw [unitPeierlsNabarroKink_def, Real.arctan_zero, mul_zero, add_zero]

/-- Strict positivity of `unitPeierlsNabarroKink`. -/
theorem unitPeierlsNabarroKink_pos (x : ℝ) : 0 < unitPeierlsNabarroKink x := by
  rw [unitPeierlsNabarroKink_def]
  have hlt : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
  have hmul : Real.pi⁻¹ * -(Real.pi / 2) < Real.pi⁻¹ * Real.arctan x :=
    mul_lt_mul_of_pos_left hlt (inv_pos.mpr Real.pi_pos)
  have heq : Real.pi⁻¹ * -(Real.pi / 2) = -(1 / 2 : ℝ) := by field_simp
  linarith

/-- Strict upper bound `unitPeierlsNabarroKink x < 1`. -/
theorem unitPeierlsNabarroKink_lt_one (x : ℝ) : unitPeierlsNabarroKink x < 1 := by
  rw [unitPeierlsNabarroKink_def]
  have hlt : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hmul : Real.pi⁻¹ * Real.arctan x < Real.pi⁻¹ * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left hlt (inv_pos.mpr Real.pi_pos)
  have heq : Real.pi⁻¹ * (Real.pi / 2) = 1 / 2 := by field_simp
  linarith

/-- Range inclusion `0 ≤ unitPeierlsNabarroKink x ≤ 1`. -/
theorem unitPeierlsNabarroKink_mem_Icc (x : ℝ) :
    0 ≤ unitPeierlsNabarroKink x ∧ unitPeierlsNabarroKink x ≤ 1 :=
  ⟨(unitPeierlsNabarroKink_pos x).le, (unitPeierlsNabarroKink_lt_one x).le⟩

/-- Smoothness of `unitPeierlsNabarroKink` of arbitrary order. -/
theorem contDiff_unitPeierlsNabarroKink {n : WithTop ℕ∞} :
    ContDiff ℝ n unitPeierlsNabarroKink :=
  contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)

/-- Second-order local smoothness of `unitPeierlsNabarroKink` at every point `x : ℝ`. -/
theorem contDiffAt_two_unitPeierlsNabarroKink (x : ℝ) :
    ContDiffAt ℝ 2 unitPeierlsNabarroKink x :=
  (contDiff_unitPeierlsNabarroKink (n := (2 : WithTop ℕ∞))).contDiffAt

/-- First derivative of `unitPeierlsNabarroKink`. -/
theorem deriv_unitPeierlsNabarroKink (x : ℝ) :
    deriv unitPeierlsNabarroKink x = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ :=
  (((Real.hasDerivAt_arctan' x).const_mul Real.pi⁻¹).const_add (1 / 2 : ℝ)).deriv

/-- Left-tail limit `unitPeierlsNabarroKink x → 0` as `x → -∞`. -/
theorem tendsto_unitPeierlsNabarroKink_atBot :
    Tendsto unitPeierlsNabarroKink atBot (𝓝 0) := by
  have harc : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  have hlim : Tendsto unitPeierlsNabarroKink atBot (𝓝 (1 / 2 + Real.pi⁻¹ * -(Real.pi / 2))) :=
    tendsto_const_nhds.add (harc.const_mul Real.pi⁻¹)
  have hval : (1 / 2 : ℝ) + Real.pi⁻¹ * -(Real.pi / 2) = 0 := by field_simp; ring
  rwa [hval] at hlim

/-- Right-tail limit `unitPeierlsNabarroKink x → 1` as `x → +∞`. -/
theorem tendsto_unitPeierlsNabarroKink_atTop :
    Tendsto unitPeierlsNabarroKink atTop (𝓝 1) := by
  have harc : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hlim : Tendsto unitPeierlsNabarroKink atTop (𝓝 (1 / 2 + Real.pi⁻¹ * (Real.pi / 2))) :=
    tendsto_const_nhds.add (harc.const_mul Real.pi⁻¹)
  have hval : (1 / 2 : ℝ) + Real.pi⁻¹ * (Real.pi / 2) = 1 := by field_simp; ring
  rwa [hval] at hlim

/-- Exact 1D half-Laplacian of `unitPeierlsNabarroKink`:
`fracLaplacian1D (1 / 2) unitPeierlsNabarroKink x = π⁻¹ * (x / (1 + x²))`. -/
theorem fracLaplacian1D_unitPeierlsNabarroKink (x : ℝ) :
    fracLaplacian1D (1 / 2) unitPeierlsNabarroKink x = Real.pi⁻¹ * (x / (1 + x ^ 2)) := by
  have hfun : unitPeierlsNabarroKink = fun y : ℝ ↦ Real.pi⁻¹ * Real.arctan y + (1 / 2 : ℝ) :=
    funext fun y ↦ by rw [unitPeierlsNabarroKink_def, add_comm]
  have hint_on : IntegrableOn (secondDiffKernel1D unitPeierlsNabarroKink x) (Ioi 0) := by
    rw [hfun]
    have heq : secondDiffKernel1D (fun y : ℝ ↦ Real.pi⁻¹ * Real.arctan y + (1 / 2 : ℝ)) x =
        fun t ↦ Real.pi⁻¹ * secondDiffKernel1D Real.arctan x t := by
      ext t; rw [secondDiffKernel1D_add_const, secondDiffKernel1D_smul]
    rw [heq]
    exact (integrableOn_secondDiffKernel1D_arctan x).const_mul Real.pi⁻¹
  have hint : Integrable (secondDiffKernel1D unitPeierlsNabarroKink x) :=
    (integrable_secondDiffKernel1D_iff_integrableOn_Ioi unitPeierlsNabarroKink x).mpr hint_on
  have hbridge := halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hint
  have hhalf : halfLaplacian1D unitPeierlsNabarroKink x =
      Real.pi⁻¹ * (-Real.pi * x / (1 + x ^ 2)) := by
    rw [hfun, halfLaplacian1D_add_const, halfLaplacian1D_smul, halfLaplacian1D_arctan]
  rw [hhalf] at hbridge
  apply mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero)
  rw [← hbridge]
  have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

end UnitKink

section UnitPotential

private def pw3 (f₀ f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then f₀ t else if t ≤ 1 then f₁ t else f₂ t

private lemma continuous_pw3 {f₀ f₁ f₂ : ℝ → ℝ} (hf₀ : Continuous f₀)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h0 : f₀ 0 = f₁ 0) (h1 : f₁ 1 = f₂ 1) : Continuous (pw3 f₀ f₁ f₂) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · refine hf₀.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds ht0] with s (hs : s < 0)
    simp only [pw3, hs.le, ite_true]
  · have hL : ContinuousWithinAt (pw3 f₀ f₁ f₂) (Iic 0) 0 := by
      refine hf₀.continuousAt.continuousWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) ?_
      · simp only [pw3, hs, ite_true]
      · simp only [pw3, le_rfl, ite_true]
    have hR : ContinuousWithinAt (pw3 f₀ f₁ f₂) (Ici 0) 0 := by
      refine hf₁.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with s hs
        rcases hs.1.eq_or_lt with rfl | hgt
        · simp only [pw3, le_rfl, ite_true, h0]
        · simp only [pw3, not_le.mpr hgt, ite_false, hs.2.le, ite_true]
      · simp only [pw3, le_rfl, ite_true, h0]
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · refine hf₁.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      simp only [pw3, not_le.mpr hs.1, ite_false, hs.2.le, ite_true]
    · have hL : ContinuousWithinAt (pw3 f₀ f₁ f₂) (Iic 1) 1 := by
        refine hf₁.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with s hs
          simp only [pw3, not_le.mpr hs.1, ite_false, hs.2, ite_true]
        · simp only [pw3, show ¬(1 : ℝ) ≤ 0 by norm_num, ite_false, le_rfl, ite_true]
      have hR : ContinuousWithinAt (pw3 f₀ f₁ f₂) (Ici 1) 1 := by
        refine hf₂.continuousAt.continuousWithinAt.congr (fun s (hs : 1 ≤ s) ↦ ?_) ?_
        · rcases hs.eq_or_lt with rfl | hgt
          · simp only [pw3, show ¬(1 : ℝ) ≤ 0 by norm_num, ite_false, le_rfl, ite_true, h1]
          · simp only [pw3, not_le.mpr (zero_lt_one.trans hgt), ite_false, not_le.mpr hgt]
        · simp only [pw3, show ¬(1 : ℝ) ≤ 0 by norm_num, ite_false, le_rfl, ite_true, h1]
      simpa only [Iic_union_Ici, continuousWithinAt_univ] using hL.union hR
    · refine hf₂.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds ht1] with s (hs : 1 < s)
      simp only [pw3, not_le.mpr (zero_lt_one.trans hs), ite_false, not_le.mpr hs]

private lemma hasDerivAt_pw3 {f₀ f₁ f₂ f₀' f₁' f₂' : ℝ → ℝ}
    (hf₀ : ∀ t, HasDerivAt f₀ (f₀' t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t)
    (hf₂ : ∀ t, HasDerivAt f₂ (f₂' t) t)
    (h0v : f₀ 0 = f₁ 0) (h0d : f₀' 0 = f₁' 0)
    (h1v : f₁ 1 = f₂ 1) (h1d : f₁' 1 = f₂' 1) (t : ℝ) :
    HasDerivAt (pw3 f₀ f₁ f₂) (pw3 f₀' f₁' f₂' t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [show pw3 f₀' f₁' f₂' t = f₀' t by simp only [pw3, ht0.le, ite_true]]
    refine (hf₀ t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s (hs : s < 0)
    simp only [pw3, hs.le, ite_true]
  · rw [show pw3 f₀' f₁' f₂' 0 = f₀' 0 by simp only [pw3, le_rfl, ite_true]]
    have hL : HasDerivWithinAt (pw3 f₀ f₁ f₂) (f₀' 0) (Iic 0) 0 := by
      refine (hf₀ 0).hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) ?_
      · simp only [pw3, hs, ite_true]
      · simp only [pw3, le_rfl, ite_true]
    have hR : HasDerivWithinAt (pw3 f₀ f₁ f₂) (f₀' 0) (Ici 0) 0 := by
      rw [h0d]
      refine (hf₁ 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with s hs
        rcases hs.1.eq_or_lt with rfl | hgt
        · simp only [pw3, le_rfl, ite_true, h0v]
        · simp only [pw3, not_le.mpr hgt, ite_false, hs.2.le, ite_true]
      · simp only [pw3, le_rfl, ite_true, h0v]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [show pw3 f₀' f₁' f₂' t = f₁' t by
        simp only [pw3, not_le.mpr ht0, ite_false, ht1.le, ite_true]]
      refine (hf₁ t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      simp only [pw3, not_le.mpr hs.1, ite_false, hs.2.le, ite_true]
    · rw [show pw3 f₀' f₁' f₂' 1 = f₁' 1 by
        simp only [pw3, show ¬(1 : ℝ) ≤ 0 by norm_num, ite_false, le_rfl, ite_true]]
      have hL : HasDerivWithinAt (pw3 f₀ f₁ f₂) (f₁' 1) (Iic 1) 1 := by
        refine (hf₁ 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with s hs
          simp only [pw3, not_le.mpr hs.1, ite_false, hs.2, ite_true]
        · simp only [pw3, show ¬(1 : ℝ) ≤ 0 by norm_num, ite_false, le_rfl, ite_true]
      have hR : HasDerivWithinAt (pw3 f₀ f₁ f₂) (f₁' 1) (Ici 1) 1 := by
        rw [h1d]
        refine (hf₂ 1).hasDerivWithinAt.congr (fun s (hs : 1 ≤ s) ↦ ?_) ?_
        · rcases hs.eq_or_lt with rfl | hgt
          · simp only [pw3, show ¬(1 : ℝ) ≤ 0 by norm_num, ite_false, le_rfl, ite_true, h1v]
          · simp only [pw3, not_le.mpr (zero_lt_one.trans hgt), ite_false, not_le.mpr hgt]
        · simp only [pw3, show ¬(1 : ℝ) ≤ 0 by norm_num, ite_false, le_rfl, ite_true, h1v]
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · rw [show pw3 f₀' f₁' f₂' t = f₂' t by
        simp only [pw3, not_le.mpr (zero_lt_one.trans ht1), ite_false, not_le.mpr ht1]]
      refine (hf₂ t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with s (hs : 1 < s)
      simp only [pw3, not_le.mpr (zero_lt_one.trans hs), ite_false, not_le.mpr hs]

/-- Piecewise `C³` double-well potential matching `(sin (π t))² / (2 π²)` on `[0, 1]` and
quadratic wells `(1 / 2) t²` on `(-∞, 0]` and `(1 / 2) (t - 1)²` on `[1, ∞)`. -/
def unitPeierlsNabarroPotential (t : ℝ) : ℝ :=
  if t ≤ 0 then (1 / 2 : ℝ) * t ^ 2
  else if t ≤ 1 then (Real.sin (Real.pi * t)) ^ 2 / (2 * Real.pi ^ 2)
  else (1 / 2 : ℝ) * (t - 1) ^ 2

/-- Definitional formula for `unitPeierlsNabarroPotential`. -/
theorem unitPeierlsNabarroPotential_def (t : ℝ) :
    unitPeierlsNabarroPotential t =
      if t ≤ 0 then (1 / 2 : ℝ) * t ^ 2
      else if t ≤ 1 then (Real.sin (Real.pi * t)) ^ 2 / (2 * Real.pi ^ 2)
      else (1 / 2 : ℝ) * (t - 1) ^ 2 := by rfl

private def pnW0 (t : ℝ) : ℝ := (1 / 2 : ℝ) * t ^ 2
private def pnW1 (t : ℝ) : ℝ := (Real.sin (Real.pi * t)) ^ 2 / (2 * Real.pi ^ 2)
private def pnW2 (t : ℝ) : ℝ := (1 / 2 : ℝ) * (t - 1) ^ 2

private def pnD1_0 (t : ℝ) : ℝ := t
private def pnD1_1 (t : ℝ) : ℝ := Real.sin (2 * Real.pi * t) / (2 * Real.pi)
private def pnD1_2 (t : ℝ) : ℝ := t - 1

private def pnD2_0 (_ : ℝ) : ℝ := 1
private def pnD2_1 (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t)
private def pnD2_2 (_ : ℝ) : ℝ := 1

private def pnD3_0 (_ : ℝ) : ℝ := 0
private def pnD3_1 (t : ℝ) : ℝ := -(2 * Real.pi) * Real.sin (2 * Real.pi * t)
private def pnD3_2 (_ : ℝ) : ℝ := 0

private lemma hasDerivAt_pnW0 (t : ℝ) : HasDerivAt pnW0 (pnD1_0 t) t :=
  ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp only [pnD1_0]; ring)

private lemma hasDerivAt_pnW1 (t : ℝ) : HasDerivAt pnW1 (pnD1_1 t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
      (Real.pi * Real.cos (Real.pi * t)) t :=
    ((Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv
      (by ring)
  refine ((hs.pow 2).div_const (2 * Real.pi ^ 2)).congr_deriv ?_
  dsimp only [pnD1_1]
  rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
  field_simp; ring

private lemma hasDerivAt_pnW2 (t : ℝ) : HasDerivAt pnW2 (pnD1_2 t) t :=
  ((((hasDerivAt_id' t).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
    (by dsimp only [pnD1_2]; ring)

private lemma hasDerivAt_pnD1_0 (t : ℝ) : HasDerivAt pnD1_0 (pnD2_0 t) t :=
  hasDerivAt_id t

private lemma hasDerivAt_pnD1_1 (t : ℝ) : HasDerivAt pnD1_1 (pnD2_1 t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by ring)
  exact (hs.div_const (2 * Real.pi)).congr_deriv (by dsimp only [pnD2_1]; field_simp)

private lemma hasDerivAt_pnD1_2 (t : ℝ) : HasDerivAt pnD1_2 (pnD2_2 t) t :=
  (hasDerivAt_id t).sub_const 1

private lemma hasDerivAt_pnD2_0 (t : ℝ) : HasDerivAt pnD2_0 (pnD3_0 t) t :=
  hasDerivAt_const t 1

private lemma hasDerivAt_pnD2_1 (t : ℝ) : HasDerivAt pnD2_1 (pnD3_1 t) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by ring)
  exact hc

private lemma hasDerivAt_pnD2_2 (t : ℝ) : HasDerivAt pnD2_2 (pnD3_2 t) t :=
  hasDerivAt_const t 1

private lemma hasDerivAt_unitPeierlsNabarroPotential (t : ℝ) :
    HasDerivAt unitPeierlsNabarroPotential (pw3 pnD1_0 pnD1_1 pnD1_2 t) t := by
  change HasDerivAt (pw3 pnW0 pnW1 pnW2) (pw3 pnD1_0 pnD1_1 pnD1_2 t) t
  exact hasDerivAt_pw3 hasDerivAt_pnW0 hasDerivAt_pnW1 hasDerivAt_pnW2
    (by simp [pnW0, pnW1]) (by simp [pnD1_0, pnD1_1])
    (by simp [pnW1, pnW2]) (by simp [pnD1_1, pnD1_2, Real.sin_two_pi]) t

private lemma hasDerivAt_pnD1 (t : ℝ) :
    HasDerivAt (pw3 pnD1_0 pnD1_1 pnD1_2) (pw3 pnD2_0 pnD2_1 pnD2_2 t) t :=
  hasDerivAt_pw3 hasDerivAt_pnD1_0 hasDerivAt_pnD1_1 hasDerivAt_pnD1_2
    (by simp [pnD1_0, pnD1_1]) (by simp [pnD2_0, pnD2_1])
    (by simp [pnD1_1, pnD1_2, Real.sin_two_pi]) (by simp [pnD2_1, pnD2_2, Real.cos_two_pi]) t

private lemma hasDerivAt_pnD2 (t : ℝ) :
    HasDerivAt (pw3 pnD2_0 pnD2_1 pnD2_2) (pw3 pnD3_0 pnD3_1 pnD3_2 t) t :=
  hasDerivAt_pw3 hasDerivAt_pnD2_0 hasDerivAt_pnD2_1 hasDerivAt_pnD2_2
    (by simp [pnD2_0, pnD2_1]) (by simp [pnD3_0, pnD3_1])
    (by simp [pnD2_1, pnD2_2, Real.cos_two_pi]) (by simp [pnD3_1, pnD3_2, Real.sin_two_pi]) t

/-- Global `C³` regularity of `unitPeierlsNabarroPotential`. -/
theorem contDiff_three_unitPeierlsNabarroPotential :
    ContDiff ℝ 3 unitPeierlsNabarroPotential := by
  let g1 : ℝ → ℝ := pw3 pnD1_0 pnD1_1 pnD1_2
  let g2 : ℝ → ℝ := pw3 pnD2_0 pnD2_1 pnD2_2
  let g3 : ℝ → ℝ := pw3 pnD3_0 pnD3_1 pnD3_2
  have hc3 : Continuous g3 := continuous_pw3 continuous_const
    (by change Continuous fun t : ℝ ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * t); fun_prop)
    continuous_const (by simp [pnD3_0, pnD3_1]) (by simp [pnD3_1, pnD3_2, Real.sin_two_pi])
  have h3 : ContDiff ℝ (0 : ℕ) g3 := contDiff_zero.mpr hc3
  have h2 : ContDiff ℝ (1 : ℕ) g2 := (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_pnD2 t).differentiableAt, by simp, by
      rw [show deriv g2 = g3 from funext fun t ↦ (hasDerivAt_pnD2 t).deriv]; exact h3⟩
  have h1 : ContDiff ℝ (2 : ℕ) g1 := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_pnD1 t).differentiableAt, by simp, by
      rw [show deriv g1 = g2 from funext fun t ↦ (hasDerivAt_pnD1 t).deriv]; exact h2⟩
  exact (contDiff_succ_iff_deriv (n := (2 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_unitPeierlsNabarroPotential t).differentiableAt, by simp, by
      rw [show deriv unitPeierlsNabarroPotential = g1 from
        funext fun t ↦ (hasDerivAt_unitPeierlsNabarroPotential t).deriv]
      exact h1⟩

/-- Exact piecewise formula for `deriv unitPeierlsNabarroPotential`. -/
theorem deriv_unitPeierlsNabarroPotential_eq (t : ℝ) :
    deriv unitPeierlsNabarroPotential t =
      if t ≤ 0 then t
      else if t ≤ 1 then Real.sin (2 * Real.pi * t) / (2 * Real.pi)
      else t - 1 :=
  (hasDerivAt_unitPeierlsNabarroPotential t).deriv

/-- Vanishing of `deriv unitPeierlsNabarroPotential` at the left well `0`. -/
theorem deriv_unitPeierlsNabarroPotential_zero :
    deriv unitPeierlsNabarroPotential 0 = 0 := by
  simp [deriv_unitPeierlsNabarroPotential_eq]

/-- Vanishing of `deriv unitPeierlsNabarroPotential` at the right well `1`. -/
theorem deriv_unitPeierlsNabarroPotential_one :
    deriv unitPeierlsNabarroPotential 1 = 0 := by
  rw [deriv_unitPeierlsNabarroPotential_eq]
  split_ifs with h0 h1
  · norm_num at h0
  · simp [Real.sin_two_pi]
  · norm_num

/-- Strict negativity of `deriv unitPeierlsNabarroPotential` on `(-∞, 0)`. -/
theorem deriv_unitPeierlsNabarroPotential_neg {t : ℝ} (ht : t < 0) :
    deriv unitPeierlsNabarroPotential t < 0 := by
  rw [deriv_unitPeierlsNabarroPotential_eq]
  split_ifs with h0 h1
  · exact ht
  · linarith
  · linarith

/-- Strict positivity of `deriv unitPeierlsNabarroPotential` on `(1, ∞)`. -/
theorem deriv_unitPeierlsNabarroPotential_gt_one {t : ℝ} (ht : 1 < t) :
    0 < deriv unitPeierlsNabarroPotential t := by
  rw [deriv_unitPeierlsNabarroPotential_eq]
  split_ifs with h0 h1
  · linarith
  · linarith
  · linarith

/-- Exact piecewise formula for `deriv (deriv unitPeierlsNabarroPotential)`. -/
theorem secondDeriv_unitPeierlsNabarroPotential_eq (t : ℝ) :
    deriv (deriv unitPeierlsNabarroPotential) t =
      if t ≤ 0 then 1
      else if t ≤ 1 then Real.cos (2 * Real.pi * t)
      else 1 := by
  rw [show deriv unitPeierlsNabarroPotential = pw3 pnD1_0 pnD1_1 pnD1_2 from
    funext fun s ↦ (hasDerivAt_unitPeierlsNabarroPotential s).deriv]
  exact (hasDerivAt_pnD1 t).deriv

/-- Second derivative of `unitPeierlsNabarroPotential` at `0` equals `1`. -/
theorem secondDeriv_unitPeierlsNabarroPotential_zero :
    deriv (deriv unitPeierlsNabarroPotential) 0 = 1 := by
  simp [secondDeriv_unitPeierlsNabarroPotential_eq]

/-- Second derivative of `unitPeierlsNabarroPotential` at `1` equals `1`. -/
theorem secondDeriv_unitPeierlsNabarroPotential_one :
    deriv (deriv unitPeierlsNabarroPotential) 1 = 1 := by
  rw [secondDeriv_unitPeierlsNabarroPotential_eq]
  split_ifs with h0 h1
  · norm_num at h0
  · simp [Real.cos_two_pi]
  · rfl

end UnitPotential

section ErrataWitnesses

/-- The unit Peierls–Nabarro kink satisfies `(-Δ)^{1/2} u + W'(u) = 0` everywhere on `ℝ`. -/
theorem fracLaplacian1D_unitPeierlsNabarroKink_add_deriv_eq_zero (x : ℝ) :
    fracLaplacian1D (1 / 2) unitPeierlsNabarroKink x +
      deriv unitPeierlsNabarroPotential (unitPeierlsNabarroKink x) = 0 := by
  have hpos := unitPeierlsNabarroKink_pos x
  have hlt := unitPeierlsNabarroKink_lt_one x
  rw [fracLaplacian1D_unitPeierlsNabarroKink, deriv_unitPeierlsNabarroPotential_eq]
  split_ifs with h0 h1
  · linarith
  · have harg : 2 * Real.pi * unitPeierlsNabarroKink x = 2 * Real.arctan x + Real.pi := by
      rw [unitPeierlsNabarroKink_def]; ring_nf; rw [mul_inv_cancel₀ Real.pi_ne_zero]; ring
    have hsin : Real.sin (2 * Real.pi * unitPeierlsNabarroKink x) =
        -(2 * x / (1 + x ^ 2)) := by
      rw [harg, Real.sin_add_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hsq : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      calc -(2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)))
          = -(2 * x / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) := by ring
        _ = -(2 * x / (1 + x ^ 2)) := by rw [hsq]
    rw [hsin]
    have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  · exact absurd hlt.le h1

/-- Strict refutation at `x = 1` of the paper's unflipped Allen–Cahn sign `(-Δ)^s v = W'(v)`. -/
theorem fracLaplacian1D_unitPeierlsNabarroKink_one_ne_deriv :
    fracLaplacian1D (1 / 2) unitPeierlsNabarroKink 1 ≠
      deriv unitPeierlsNabarroPotential (unitPeierlsNabarroKink 1) := by
  intro h
  have h0 := fracLaplacian1D_unitPeierlsNabarroKink_add_deriv_eq_zero 1
  rw [← h, fracLaplacian1D_unitPeierlsNabarroKink] at h0
  have hpos : 0 < Real.pi⁻¹ * (1 / (1 + (1 : ℝ) ^ 2)) := by positivity
  linarith

/-- Non-vacuity instantiation of `allen_cahn_heaviside_asymptotic_symm` on the unit
Peierls–Nabarro kink and `C³` double-well potential at `s = 1 / 2`. -/
theorem allen_cahn_heaviside_asymptotic_unitPeierlsNabarroKink :
    ∃ C > 0, ∃ θ > 0, ∀ x : ℝ, 1 ≤ |x| →
      |unitPeierlsNabarroKink x - heavisideStep x +
        (fracLaplacianConst1D (1 / 2) /
          (2 * (1 / 2 : ℝ) * deriv (deriv unitPeierlsNabarroPotential) 0)) *
          (x / |x| ^ (1 + 2 * (1 / 2 : ℝ)))| ≤
        C / |x| ^ (θ + 2 * (1 / 2 : ℝ)) :=
  allen_cahn_heaviside_asymptotic_symm (by norm_num) (by norm_num)
    contDiff_three_unitPeierlsNabarroPotential
    deriv_unitPeierlsNabarroPotential_zero
    (by rw [secondDeriv_unitPeierlsNabarroPotential_zero]; norm_num)
    deriv_unitPeierlsNabarroPotential_one
    (by rw [secondDeriv_unitPeierlsNabarroPotential_zero,
      secondDeriv_unitPeierlsNabarroPotential_one])
    (fun _ ht ↦ deriv_unitPeierlsNabarroPotential_neg ht)
    (fun _ ht ↦ deriv_unitPeierlsNabarroPotential_gt_one ht)
    contDiffAt_two_unitPeierlsNabarroKink
    fracLaplacian1D_unitPeierlsNabarroKink_add_deriv_eq_zero
    tendsto_unitPeierlsNabarroKink_atBot
    tendsto_unitPeierlsNabarroKink_atTop

/-- Strict refutation of the unnormalized asymptotic formula missing `c_{1, 2s} = π⁻¹` at
`s = 1 / 2`, comparing against `tendsto_rpow_mul_one_sub_atTop`. -/
theorem not_allen_cahn_unnormalized_heaviside_asymptotic :
    ¬ ∃ C > 0, ∃ θ > 0, ∀ x : ℝ, 1 ≤ |x| →
      |unitPeierlsNabarroKink x - heavisideStep x +
        (1 / (2 * (1 / 2 : ℝ) * deriv (deriv unitPeierlsNabarroPotential) 0)) *
          (x / |x| ^ (1 + 2 * (1 / 2 : ℝ)))| ≤
        C / |x| ^ (θ + 2 * (1 / 2 : ℝ)) := by
  have ht_pi := tendsto_rpow_mul_one_sub_atTop (s := 1 / 2) (by norm_num) (by norm_num)
    contDiff_three_unitPeierlsNabarroPotential
    deriv_unitPeierlsNabarroPotential_zero
    (by rw [secondDeriv_unitPeierlsNabarroPotential_zero]; norm_num)
    deriv_unitPeierlsNabarroPotential_one
    (by rw [secondDeriv_unitPeierlsNabarroPotential_one]; norm_num)
    unitPeierlsNabarroKink_mem_Icc
    contDiffAt_two_unitPeierlsNabarroKink
    fracLaplacian1D_unitPeierlsNabarroKink_add_deriv_eq_zero
    tendsto_unitPeierlsNabarroKink_atBot
    tendsto_unitPeierlsNabarroKink_atTop
  rw [fracLaplacianConst1D_half, secondDeriv_unitPeierlsNabarroPotential_one,
    show Real.pi⁻¹ / (2 * (1 / 2 : ℝ) * 1) = Real.pi⁻¹ by norm_num] at ht_pi
  rintro ⟨C, _, θ, hθ_pos, hbound⟩
  have ht_one :
      Tendsto (fun x : ℝ ↦ x ^ (2 * (1 / 2 : ℝ)) * (1 - unitPeierlsNabarroKink x))
        atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 : Tendsto (fun x : ℝ ↦ C * x ^ (-θ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hθ_pos).const_mul C
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hxb := hbound x (by rw [abs_of_pos hx_pos]; exact hx)
    rw [heavisideStep_of_nonneg hx_pos.le, secondDeriv_unitPeierlsNabarroPotential_zero,
      abs_of_pos hx_pos, show (1 : ℝ) / (2 * (1 / 2 : ℝ) * 1) = 1 by norm_num, one_mul,
      show 1 + 2 * (1 / 2 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two,
      show x / x ^ 2 = x⁻¹ by field_simp,
      show x ^ (θ + 2 * (1 / 2 : ℝ)) = x ^ (θ + 1) by congr 1; ring] at hxb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _),
      show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one]
    have hid : x * (1 - unitPeierlsNabarroKink x) - 1 =
        -(x * (unitPeierlsNabarroKink x - 1 + x⁻¹)) := by
      have hx0 : x ≠ 0 := hx_pos.ne'
      field_simp; ring
    rw [hid, abs_neg, abs_mul, abs_of_pos hx_pos]
    refine (mul_le_mul_of_nonneg_left hxb hx_pos.le).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, mul_left_comm, ← Real.rpow_one_add' hx_pos.le
      (by linarith)]
    congr 2; ring
  have hpi : Real.pi⁻¹ = 1 := tendsto_nhds_unique ht_pi ht_one
  have hpi1 : Real.pi = 1 := inv_eq_one.mp hpi
  linarith [Real.two_le_pi]

end ErrataWitnesses

end Papers.arxiv_2205_04084

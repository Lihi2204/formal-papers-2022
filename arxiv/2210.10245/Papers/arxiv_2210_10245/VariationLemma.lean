/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2210_10245.GlobalCenter
public import Papers.arxiv_2210_10245.VariationLemmaCore

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Instantiation of the Chicone–Jacobs Variation Lemma on `\eqref{SP}`

Instantiations of the Chicone–Jacobs variation lemma (`\label{VLEMA}`, from
`Papers.arxiv_2210_10245.VariationLemmaCore`) on the perturbed harmonic oscillator `\eqref{SP}`
(`x' = -y`, `y' = x + λ sin x`).

## Main declarations

* `Papers.arxiv_2210_10245.exists_perturbed_potential_family_at_zero`: explicit global `C^2`
  action-angle family on `(-1/2, 1/2)` and period derivative zero equivalence for
  `evenCenterPeriod`.
* `Papers.arxiv_2210_10245.centerPeriodFun_potentialSystem_variation_deriv`: differentiability and
  exact Melnikov derivative formula for `Dynamics.centerPeriodFun` at `λ = 0`.
* `Papers.arxiv_2210_10245.centerPeriodFun_potentialSystem_variation_deriv_zero_iff`: zero
  derivative equivalence for `Dynamics.centerPeriodFun` at `λ = 0`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{VLEMA}` (lines 219–237, Chicone–Jacobs variation lemma instantiated on `\eqref{SP}`):
    `exists_perturbed_potential_family_at_zero`,
    `centerPeriodFun_potentialSystem_variation_deriv`,
    `centerPeriodFun_potentialSystem_variation_deriv_zero_iff`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Part 1: Smooth Action-Angle Family for `\eqref{SP}` -/

private noncomputable def bumpFn : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def bumpCutoff (lam : ℝ) : ℝ := lam * bumpFn lam

private lemma contDiff_bumpCutoff : ContDiff ℝ (⊤ : ℕ∞) bumpCutoff :=
  contDiff_id.mul bumpFn.contDiff

private lemma bumpCutoff_eq_of_mem_Ioo {lam : ℝ} (hlam : lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    bumpCutoff lam = lam := by
  have hmem : lam ∈ Metric.closedBall (0 : ℝ) bumpFn.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    dsimp only [bumpFn]; exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  dsimp only [bumpCutoff]; rw [bumpFn.one_of_mem_closedBall hmem, mul_one]

private lemma abs_bumpCutoff_lt_one (lam : ℝ) : |bumpCutoff lam| < 1 := by
  dsimp only [bumpCutoff]
  by_cases hlt : |lam| < 1
  · rw [abs_mul, abs_of_nonneg bumpFn.nonneg]
    calc |lam| * bumpFn lam ≤ |lam| * 1 := mul_le_mul_of_nonneg_left bumpFn.le_one (abs_nonneg lam)
      _ < 1 := by linarith
  · push Not at hlt
    rw [bumpFn.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hlt), mul_zero, abs_zero]
    exact zero_lt_one

private noncomputable def cosDivQuot (ξ u : ℝ) : ℝ :=
  dslope (dslope (fun v ↦ Real.cos (ξ * v)) 1) (-1) u

private lemma contDiff_cosDivQuot (ξ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cosDivQuot ξ) := by
  have h1 : AnalyticOnNhd ℝ (fun v : ℝ ↦ Real.cos (ξ * v)) univ :=
    fun v _ ↦ Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
  exact ((h1.dslope 1).dslope (-1)).contDiff

private lemma cos_sub_cos_eq_mul_cosDivQuot (ξ u : ℝ) :
    Real.cos (ξ * u) - Real.cos ξ = -(1 - u ^ 2) * cosDivQuot ξ u := by
  by_cases hu1 : u = 1
  · subst hu1; simp
  by_cases hum1 : u = -1
  · subst hum1; simp
  have h1 : dslope (fun v ↦ Real.cos (ξ * v)) 1 (-1) = 0 := by
    rw [dslope_of_ne _ (by norm_num : (-1 : ℝ) ≠ 1), slope_def_field]; simp [Real.cos_neg]
  have h2 : dslope (fun v ↦ Real.cos (ξ * v)) 1 u = (Real.cos (ξ * u) - Real.cos ξ) / (u - 1) := by
    rw [dslope_of_ne _ hu1, slope_def_field]; ring
  dsimp only [cosDivQuot]
  rw [dslope_of_ne _ hum1, slope_def_field, h1, h2, sub_zero]
  field_simp [sub_ne_zero.mpr hu1, (fun h ↦ hum1 (by linarith) : u + 1 ≠ 0)]; ring

private lemma cosDivQuot_eq_of_ne {ξ u : ℝ} (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    cosDivQuot ξ u = -(Real.cos (ξ * u) - Real.cos ξ) / (1 - u ^ 2) := by
  have hne : 1 - u ^ 2 ≠ 0 := fun h ↦ by
    rcases mul_eq_zero.mp (show (u - 1) * (u + 1) = 0 by linarith) with h1 | h2
    · exact hu1 (sub_eq_zero.mp h1)
    · exact hum1 (by linarith)
  rw [eq_div_iff hne]; linarith [cos_sub_cos_eq_mul_cosDivQuot ξ u]

private lemma tendsto_add_inv_nat (x : ℝ) :
    Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 3)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
    refine h2.congr fun n ↦ ?_; push_cast; ring_nf
  simpa using tendsto_const_nhds.add h1

private lemma cosDivQuot_neg_one (ξ : ℝ) : cosDivQuot ξ (-1) = cosDivQuot ξ 1 := by
  let v : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 3)
  have hv_tend : Tendsto v atTop (𝓝 1) := tendsto_add_inv_nat 1
  have hlim1 : Tendsto (fun n ↦ cosDivQuot ξ (-v n)) atTop (𝓝 (cosDivQuot ξ (-1))) :=
    (contDiff_cosDivQuot ξ).continuous.continuousAt.tendsto.comp hv_tend.neg
  have hlim2 : Tendsto (fun n ↦ cosDivQuot ξ (v n)) atTop (𝓝 (cosDivQuot ξ 1)) :=
    (contDiff_cosDivQuot ξ).continuous.continuousAt.tendsto.comp hv_tend
  have heq : (fun n ↦ cosDivQuot ξ (-v n)) = fun n ↦ cosDivQuot ξ (v n) := by
    ext n; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    rw [cosDivQuot_eq_of_ne (by dsimp [v]; linarith) (by dsimp [v]; linarith),
      cosDivQuot_eq_of_ne (by dsimp [v]; linarith) (by dsimp [v]; linarith)]
    simp [Real.cos_neg]
  rw [heq] at hlim1; exact tendsto_nhds_unique hlim1 hlim2

private lemma cosDivQuot_neg (ξ u : ℝ) : cosDivQuot ξ (-u) = cosDivQuot ξ u := by
  by_cases hu1 : u = 1
  · subst hu1; exact cosDivQuot_neg_one ξ
  · by_cases hum1 : u = -1
    · subst hum1; simpa using (cosDivQuot_neg_one ξ).symm
    · rw [cosDivQuot_eq_of_ne (fun h ↦ hum1 (by linarith)) (fun h ↦ hu1 (by linarith)),
        cosDivQuot_eq_of_ne hu1 hum1]; simp [Real.cos_neg]

private lemma signed_cosDivQuot_le {ξ s v : ℝ} (hξ : 0 < ξ)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    s * cosDivQuot ξ v ≤ ξ ^ 2 / 2 := by
  have hv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hc := isGlobalEvenCenter_potentialSystem (isGlobalPotentialParam_of_mem_Icc hs)
  have hvle : |ξ * v| ≤ ξ := by
    rw [abs_mul, abs_of_pos hξ]; exact mul_le_of_le_one_right hξ.le (abs_le.mpr ⟨hv.1.le, hv.2.le⟩)
  have hGle : potentialSystemEnergy s (ξ * v) ≤ potentialSystemEnergy s ξ := by
    have habs_eq : potentialSystemEnergy s |ξ * v| = potentialSystemEnergy s (ξ * v) := by
      rcases le_total 0 (ξ * v) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hc.even_energy]
    rw [← habs_eq]; exact hc.strictMonoOn_energy.monotoneOn (abs_nonneg _) hξ.le hvle
  have heq : potentialSystemEnergy s ξ - potentialSystemEnergy s (ξ * v) =
      (1 - v ^ 2) * (ξ ^ 2 / 2 - s * cosDivQuot ξ v) := by
    simp only [potentialSystemEnergy_apply]
    rw [show Real.cos (ξ * v) = Real.cos ξ - (1 - v ^ 2) * cosDivQuot ξ v by
      linarith [cos_sub_cos_eq_mul_cosDivQuot ξ v]]; ring
  nlinarith

private lemma abs_cosDivQuot_le {ξ u : ℝ} (hξ : 0 < ξ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    |cosDivQuot ξ u| ≤ ξ ^ 2 / 2 := by
  have hopen : ∀ v ∈ Ioo (-1 : ℝ) 1, |cosDivQuot ξ v| ≤ ξ ^ 2 / 2 := fun v hv ↦ abs_le.mpr
    ⟨by linarith [signed_cosDivQuot_le hξ ⟨le_rfl, by norm_num⟩ hv],
     by linarith [signed_cosDivQuot_le hξ ⟨by norm_num, le_rfl⟩ hv]⟩
  exact le_on_closure hopen (contDiff_cosDivQuot ξ).continuous.abs.continuousOn continuousOn_const
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact hu)

private noncomputable def energyQuotKernel (ξ lam u : ℝ) : ℝ :=
  ξ ^ 2 / 2 - bumpCutoff lam * cosDivQuot ξ u

private lemma contDiff_energyQuotKernel (ξ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (energyQuotKernel ξ)) := by
  unfold Function.uncurry energyQuotKernel
  exact contDiff_const.sub ((contDiff_bumpCutoff.comp contDiff_fst).mul
    ((contDiff_cosDivQuot ξ).comp contDiff_snd))

private lemma energyQuotKernel_pos {ξ : ℝ} (hξ : 0 < ξ) (lam : ℝ) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) : 0 < energyQuotKernel ξ lam u := by
  dsimp only [energyQuotKernel]
  have h1 : |bumpCutoff lam * cosDivQuot ξ u| ≤ |bumpCutoff lam| * (ξ ^ 2 / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_cosDivQuot_le hξ hu) (abs_nonneg _)
  have h2 := mul_lt_mul_of_pos_right (abs_bumpCutoff_lt_one lam) (by positivity : 0 < ξ ^ 2 / 2)
  linarith [(abs_lt.mp (h1.trans_lt h2)).2]

private lemma energyQuotKernel_le {ξ : ℝ} (hξ : 0 < ξ) (lam : ℝ) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) : energyQuotKernel ξ lam u ≤ ξ ^ 2 := by
  dsimp only [energyQuotKernel]
  have h1 : |bumpCutoff lam * cosDivQuot ξ u| ≤ 1 * (ξ ^ 2 / 2) := by
    rw [abs_mul]; exact mul_le_mul (abs_bumpCutoff_lt_one lam).le (abs_cosDivQuot_le hξ hu)
      (abs_nonneg _) zero_le_one
  linarith [(abs_le.mp h1).1]

private lemma energy_sub_eq_mul_energyQuotKernel {ξ lam : ℝ}
    (hlam : lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) (u : ℝ) :
    potentialSystemEnergy lam ξ - potentialSystemEnergy lam (ξ * u) =
      (1 - u ^ 2) * energyQuotKernel ξ lam u := by
  simp only [potentialSystemEnergy_apply, energyQuotKernel, bumpCutoff_eq_of_mem_Ioo hlam]
  rw [show Real.cos (ξ * u) = Real.cos ξ - (1 - u ^ 2) * cosDivQuot ξ u by
    linarith [cos_sub_cos_eq_mul_cosDivQuot ξ u]]; ring

private noncomputable def angleTimeIntegrand (ξ lam α : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * ξ * (energyQuotKernel ξ lam (Real.sin α)) ^ (-(1 / 2 : ℝ))

private lemma contDiff_angleTimeIntegrand {ξ : ℝ} (hξ : 0 < ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (angleTimeIntegrand ξ)) :=
  contDiff_const.mul (ContDiff.rpow_const_of_ne
    ((contDiff_energyQuotKernel ξ).comp (contDiff_fst.prodMk (Real.contDiff_sin.comp contDiff_snd)))
    fun p ↦ (energyQuotKernel_pos hξ p.1 ⟨Real.neg_one_le_sin p.2, Real.sin_le_one p.2⟩).ne')

private lemma continuous_angleTimeIntegrand {ξ : ℝ} (hξ : 0 < ξ) (lam : ℝ) :
    Continuous (angleTimeIntegrand ξ lam) :=
  (contDiff_angleTimeIntegrand hξ).continuous.comp (continuous_const.prodMk continuous_id)

private lemma angleTimeIntegrand_pos {ξ : ℝ} (hξ : 0 < ξ) (lam α : ℝ) :
    0 < angleTimeIntegrand ξ lam α := by
  dsimp only [angleTimeIntegrand]
  exact mul_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) hξ)
    (Real.rpow_pos_of_pos
      (energyQuotKernel_pos hξ lam ⟨Real.neg_one_le_sin α, Real.sin_le_one α⟩) _)

private lemma angleTimeIntegrand_ge_inv_sqrt_two {ξ : ℝ} (hξ : 0 < ξ) (lam α : ℝ) :
    (Real.sqrt 2)⁻¹ ≤ angleTimeIntegrand ξ lam α := by
  dsimp only [angleTimeIntegrand]
  have hmem : Real.sin α ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_sin α, Real.sin_le_one α⟩
  have hrpow := Real.rpow_le_rpow_of_nonpos
    (energyQuotKernel_pos hξ lam hmem) (energyQuotKernel_le hξ lam hmem)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [show (ξ ^ 2) ^ (-(1 / 2 : ℝ)) = ξ⁻¹ by
    rw [← Real.rpow_natCast ξ 2, ← Real.rpow_mul hξ.le]
    norm_num; exact Real.rpow_neg_one ξ] at hrpow
  calc (Real.sqrt 2)⁻¹ = (1 / Real.sqrt 2) * ξ * ξ⁻¹ := by
        field_simp [hξ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    _ ≤ (1 / Real.sqrt 2) * ξ * (energyQuotKernel ξ lam (Real.sin α)) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

private lemma angleTimeIntegrand_zero {ξ : ℝ} (hξ : 0 < ξ) (α : ℝ) :
    angleTimeIntegrand ξ 0 α = 1 := by
  dsimp only [angleTimeIntegrand, energyQuotKernel, bumpCutoff]; simp only [zero_mul, sub_zero]
  rw [show (ξ ^ 2 / 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (ξ ^ 2 / 2))⁻¹ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)],
    Real.sqrt_div (sq_nonneg ξ), Real.sqrt_sq hξ.le]
  field_simp [hξ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma angleTimeIntegrand_neg (ξ lam α : ℝ) :
    angleTimeIntegrand ξ lam (-α) = angleTimeIntegrand ξ lam α := by
  simp only [angleTimeIntegrand, energyQuotKernel, Real.sin_neg, cosDivQuot_neg]

private lemma angleTimeIntegrand_add_pi (ξ lam α : ℝ) :
    angleTimeIntegrand ξ lam (α + Real.pi) = angleTimeIntegrand ξ lam α := by
  simp only [angleTimeIntegrand, energyQuotKernel, Real.sin_add_pi, cosDivQuot_neg]

private noncomputable def angleTimeMap (ξ lam θ : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..θ, angleTimeIntegrand ξ lam α

private lemma angleTimeMap_eq_mul_integral (ξ lam θ : ℝ) :
    angleTimeMap ξ lam θ = θ * ∫ s in (0 : ℝ)..1, angleTimeIntegrand ξ lam (θ * s) := by
  by_cases hθ : θ = 0
  · subst hθ; simp [angleTimeMap]
  · rw [intervalIntegral.integral_comp_mul_left (fun α ↦ angleTimeIntegrand ξ lam α) hθ]
    simp only [mul_zero, mul_one, smul_eq_mul, angleTimeMap]
    rw [← mul_assoc, mul_inv_cancel₀ hθ, one_mul]

private lemma contDiff_angleTimeMap {ξ : ℝ} (hξ : 0 < ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (angleTimeMap ξ)) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦ angleTimeIntegrand ξ p.1 (p.2 * s)) :=
    (contDiff_angleTimeIntegrand hξ).comp
      ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
  have heq : Function.uncurry (angleTimeMap ξ) =
      fun p : ℝ × ℝ ↦ p.2 * ∫ s in Ioc (0 : ℝ) 1, angleTimeIntegrand ξ p.1 (p.2 * s) := by
    ext p; rw [Function.uncurry_apply_pair, angleTimeMap_eq_mul_integral,
      intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  exact contDiff_snd.mul (hf.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by simp))

private lemma hasDerivAt_angleTimeMap {ξ : ℝ} (hξ : 0 < ξ) (lam θ : ℝ) :
    HasDerivAt (angleTimeMap ξ lam) (angleTimeIntegrand ξ lam θ) θ :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_angleTimeIntegrand hξ lam).intervalIntegrable 0 θ)
    ((continuous_angleTimeIntegrand hξ lam).stronglyMeasurableAtFilter _ _)
    (continuous_angleTimeIntegrand hξ lam).continuousAt

private lemma strictMono_angleTimeMap {ξ : ℝ} (hξ : 0 < ξ) (lam : ℝ) :
    StrictMono (angleTimeMap ξ lam) :=
  strictMono_of_deriv_pos fun θ ↦ by
    rw [(hasDerivAt_angleTimeMap hξ lam θ).deriv]; exact angleTimeIntegrand_pos hξ lam θ

private lemma bijective_angleTimeMap {ξ : ℝ} (hξ : 0 < ξ) (lam : ℝ) :
    Function.Bijective (angleTimeMap ξ lam) := by
  refine ⟨(strictMono_angleTimeMap hξ lam).injective, ?_⟩
  have hcont : Continuous (angleTimeMap ξ lam) :=
    (contDiff_angleTimeMap hξ).continuous.comp (continuous_const.prodMk continuous_id)
  have hbound : ∀ θ : ℝ, 0 ≤ θ → (Real.sqrt 2)⁻¹ * θ ≤ angleTimeMap ξ lam θ := fun θ hθ ↦ by
    dsimp only [angleTimeMap]
    calc (Real.sqrt 2)⁻¹ * θ = ∫ _ in (0 : ℝ)..θ, (Real.sqrt 2)⁻¹ := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ α in (0 : ℝ)..θ, angleTimeIntegrand ξ lam α :=
          intervalIntegral.integral_mono_on hθ intervalIntegrable_const
            ((continuous_angleTimeIntegrand hξ lam).intervalIntegrable 0 θ)
            fun α _ ↦ angleTimeIntegrand_ge_inv_sqrt_two hξ lam α
  have hbound_neg : ∀ θ : ℝ, θ ≤ 0 → angleTimeMap ξ lam θ ≤ (Real.sqrt 2)⁻¹ * θ := fun θ hθ ↦ by
    dsimp only [angleTimeMap]; rw [intervalIntegral.integral_symm]
    have h1 : (Real.sqrt 2)⁻¹ * (-θ) ≤ ∫ α in θ..(0 : ℝ), angleTimeIntegrand ξ lam α := by
      calc (Real.sqrt 2)⁻¹ * (-θ) = ∫ _ in θ..(0 : ℝ), (Real.sqrt 2)⁻¹ := by
            rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul, mul_comm]
        _ ≤ ∫ α in θ..(0 : ℝ), angleTimeIntegrand ξ lam α :=
            intervalIntegral.integral_mono_on hθ intervalIntegrable_const
              ((continuous_angleTimeIntegrand hξ lam).intervalIntegrable θ 0)
              fun α _ ↦ angleTimeIntegrand_ge_inv_sqrt_two hξ lam α
    linarith
  exact hcont.surjective
    (tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono hbound)
      (Tendsto.const_mul_atTop (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) tendsto_id))
    (tendsto_atBot_mono' atBot (eventually_le_atBot 0 |>.mono hbound_neg)
      (Tendsto.const_mul_atBot (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) tendsto_id))

private lemma angleTimeMap_zero (ξ lam : ℝ) : angleTimeMap ξ lam 0 = 0 := by simp [angleTimeMap]

private lemma angleTimeMap_at_zero_param {ξ : ℝ} (hξ : 0 < ξ) (θ : ℝ) :
    angleTimeMap ξ 0 θ = θ := by
  dsimp only [angleTimeMap]
  simp only [angleTimeIntegrand_zero hξ, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one]

private lemma angleTimeMap_add_two_pi {ξ : ℝ} (hξ : 0 < ξ) (lam θ : ℝ) :
    angleTimeMap ξ lam (θ + 2 * Real.pi) =
      angleTimeMap ξ lam θ + 4 * angleTimeMap ξ lam (Real.pi / 2) := by
  let I : ℝ → ℝ := angleTimeIntegrand ξ lam
  have hcont : Continuous I := continuous_angleTimeIntegrand hξ lam
  have hper : ∀ α : ℝ, I (α + Real.pi) = I α := angleTimeIntegrand_add_pi ξ lam
  have heven : ∀ α : ℝ, I (-α) = I α := angleTimeIntegrand_neg ξ lam
  have hq2 : (∫ α in (Real.pi / 2)..Real.pi, I α) = ∫ α in (0 : ℝ)..(Real.pi / 2), I α := by
    have h1 := intervalIntegral.integral_comp_sub_left I Real.pi (a := 0) (b := Real.pi / 2)
    rw [show (fun x : ℝ ↦ I (Real.pi - x)) = I from funext fun x ↦ by
      rw [show Real.pi - x = -x + Real.pi by ring, hper, heven], sub_zero,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1; exact h1.symm
  have hpi : (∫ α in (0 : ℝ)..Real.pi, I α) = 2 * ∫ α in (0 : ℝ)..(Real.pi / 2), I α := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi), hq2]; ring
  have hpi2 : (∫ α in Real.pi..(2 * Real.pi), I α) = ∫ α in (0 : ℝ)..Real.pi, I α := by
    have h1 := intervalIntegral.integral_comp_add_right I Real.pi (a := 0) (b := Real.pi)
    rw [show (fun x : ℝ ↦ I (x + Real.pi)) = I from funext hper, zero_add,
      show Real.pi + Real.pi = 2 * Real.pi by ring] at h1; exact h1.symm
  have h2pi : angleTimeMap ξ lam (2 * Real.pi) = 4 * angleTimeMap ξ lam (Real.pi / 2) := by
    dsimp only [angleTimeMap]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi)
      (hcont.intervalIntegrable Real.pi (2 * Real.pi)), hpi2, hpi]; ring
  let D : ℝ → ℝ := fun s ↦ angleTimeMap ξ lam (s + 2 * Real.pi) - angleTimeMap ξ lam s
  have hD_deriv : ∀ s : ℝ, HasDerivAt D 0 s := fun s ↦ by
    have h1 := (hasDerivAt_angleTimeMap hξ lam (s + 2 * Real.pi)).comp s
      ((hasDerivAt_id s).add_const (2 * Real.pi))
    have h2 := hasDerivAt_angleTimeMap hξ lam s
    have hper2 : I (s + 2 * Real.pi) * 1 - I s = 0 := by
      rw [show s + 2 * Real.pi = (s + Real.pi) + Real.pi by ring, hper, hper, mul_one, sub_self]
    exact (h1.sub h2).congr_deriv hper2
  have hD_const : D θ = D 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hD_deriv s).differentiableAt) (fun s ↦ (hD_deriv s).deriv) θ 0
  dsimp only [D] at hD_const; rw [zero_add, angleTimeMap_zero, sub_zero, h2pi] at hD_const; linarith

private lemma angleTimeMap_half_pi_eq_quarter_period {ξ : ℝ} (hξ : 0 < ξ)
    {lam : ℝ} (hlam : lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    angleTimeMap ξ lam (Real.pi / 2) =
      evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ) / 4 := by
  have hparam : IsGlobalPotentialParam lam :=
    isGlobalPotentialParam_of_mem_Icc ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hc := isGlobalEvenCenter_potentialSystem hparam
  have hh : 0 < potentialSystemEnergy lam ξ := hc.energy_pos_of_ne hξ.ne'
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (potentialSystemEnergy lam ξ - potentialSystemEnergy lam u))⁻¹
  have hcongr : (∫ α in (0 : ℝ)..(Real.pi / 2), Real.sqrt 2 * angleTimeIntegrand ξ lam α) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), (g ∘ fun t ↦ ξ * Real.sin t) α * (ξ * Real.cos α) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {α : ℝ | ¬ α ≠ Real.pi / 2} = 0)] with α hne hmem
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hmem
    have hcos_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], lt_of_le_of_ne hmem.2 hne⟩
    have hH_pos := energyQuotKernel_pos hξ lam ⟨Real.neg_one_le_sin α, Real.sin_le_one α⟩
    have hsub : potentialSystemEnergy lam ξ - potentialSystemEnergy lam (ξ * Real.sin α) =
        (Real.cos α) ^ 2 * energyQuotKernel ξ lam (Real.sin α) := by
      rw [energy_sub_eq_mul_energyQuotKernel hlam (Real.sin α),
        show 1 - (Real.sin α) ^ 2 = (Real.cos α) ^ 2 by linarith [Real.sin_sq_add_cos_sq α]]
    dsimp only [Function.comp_apply, g, angleTimeIntegrand]
    rw [hsub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos_pos.le, mul_inv,
      show (energyQuotKernel ξ lam (Real.sin α)) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (energyQuotKernel ξ lam (Real.sin α)))⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hH_pos.le]]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hcos_pos.ne']
  have hcov : (∫ α in (0 : ℝ)..(Real.pi / 2), (g ∘ fun t ↦ ξ * Real.sin t) α * (ξ * Real.cos α)) =
      ∫ u in (0 : ℝ)..ξ,
        (Real.sqrt (potentialSystemEnergy lam ξ - potentialSystemEnergy lam u))⁻¹ := by
    have h1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := Real.pi / 2) (f := fun t ↦ ξ * Real.sin t) (f' := fun t ↦ ξ * Real.cos t)
      (g := g) ((continuous_const.mul Real.continuous_sin).continuousOn)
      (fun t _ ↦ ((Real.hasDerivAt_sin t).const_mul ξ).congr_deriv (by ring))
      (fun t ht ↦ by
        rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
          max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
        exact mul_nonneg hξ.le
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩))
    simpa [g, Real.sin_zero, Real.sin_pi_div_two] using h1
  have hper := evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hh
  rw [turningPoint_eq_of_eq hc hξ] at hper
  dsimp only [angleTimeMap]
  have hmain : 4 * ∫ α in (0 : ℝ)..(Real.pi / 2), angleTimeIntegrand ξ lam α =
      evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ) := by
    calc 4 * ∫ α in (0 : ℝ)..(Real.pi / 2), angleTimeIntegrand ξ lam α
        = (2 * (Real.sqrt 2 * Real.sqrt 2)) * ∫ α in (0 : ℝ)..(Real.pi / 2),
            angleTimeIntegrand ξ lam α := by rw [Real.mul_self_sqrt zero_le_two]; ring
      _ = 2 * Real.sqrt 2 * ∫ α in (0 : ℝ)..(Real.pi / 2),
            Real.sqrt 2 * angleTimeIntegrand ξ lam α := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ = evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ) := by
          rw [hcongr, hcov, ← hper]
  linarith

private noncomputable def timeAngleMap {ξ : ℝ} (hξ : 0 < ξ) (lam : ℝ) : ℝ → ℝ :=
  Function.surjInv (bijective_angleTimeMap hξ lam).2

private lemma angleTimeMap_timeAngleMap {ξ : ℝ} (hξ : 0 < ξ) (lam t : ℝ) :
    angleTimeMap ξ lam (timeAngleMap hξ lam t) = t :=
  Function.surjInv_eq (bijective_angleTimeMap hξ lam).2 t

private lemma timeAngleMap_angleTimeMap {ξ : ℝ} (hξ : 0 < ξ) (lam θ : ℝ) :
    timeAngleMap hξ lam (angleTimeMap ξ lam θ) = θ :=
  (bijective_angleTimeMap hξ lam).1 (angleTimeMap_timeAngleMap hξ lam (angleTimeMap ξ lam θ))

private lemma contDiff_timeAngleMap {ξ : ℝ} (hξ : 0 < ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (timeAngleMap hξ)) := by
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, angleTimeMap ξ p.1 p.2)
  let invF : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, timeAngleMap hξ q.1 q.2)
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_fst.prodMk (contDiff_angleTimeMap hξ)
  have hΨ_left : ∀ p : ℝ × ℝ, invF (Ψ p) = p := fun ⟨lam, θ⟩ ↦ by
    simp [Ψ, invF, timeAngleMap_angleTimeMap]
  rw [contDiff_iff_contDiffAt]
  rintro ⟨lam₀, t₀⟩
  let θ₀ := timeAngleMap hξ lam₀ t₀
  let p₀ : ℝ × ℝ := (lam₀, θ₀)
  have hp₀ : Ψ p₀ = (lam₀, t₀) := Prod.ext rfl (angleTimeMap_timeAngleMap hξ lam₀ t₀)
  have hΦ_diff : DifferentiableAt ℝ (Function.uncurry (angleTimeMap ξ)) p₀ :=
    ((contDiff_angleTimeMap hξ).differentiable (by decide)).differentiableAt
  let a : ℝ := fderiv ℝ (Function.uncurry (angleTimeMap ξ)) p₀ (1, 0)
  let b : ℝ := angleTimeIntegrand ξ lam₀ θ₀
  have hb_pos : 0 < b := angleTimeIntegrand_pos hξ lam₀ θ₀
  have hb_eq : fderiv ℝ (Function.uncurry (angleTimeMap ξ)) p₀ (0, 1) = b := by
    simpa using (hΦ_diff.hasFDerivAt.comp_hasDerivAt θ₀
      ((hasDerivAt_const θ₀ lam₀).hasFDerivAt.prodMk
        (hasDerivAt_id θ₀).hasFDerivAt).hasDerivAt).unique
      (hasDerivAt_angleTimeMap hξ lam₀ θ₀)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v.1, a * v.1 + b * v.2)
      invFun := fun w ↦ (w.1, b⁻¹ * (w.2 - a * w.1))
      left_inv := fun v ↦ by
        ext <;> · first | rfl | (dsimp only; field_simp [hb_pos.ne']; ring)
      right_inv := fun w ↦ by
        ext <;> · first | rfl | (dsimp only; field_simp [hb_pos.ne']; ring)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring)
      continuous_toFun := continuous_fst.prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst))) }
  have hΨ_fderiv : HasFDerivAt Ψ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ := by
    refine (hasFDerivAt_fst.prodMk hΦ_diff.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
        have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        ext
        · simp [L]
        · dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, L]
          rw [huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb_eq]
          dsimp only [a]
          simp only [ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
            zero_add]
          ring)
  have hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ p₀ := hΨ_smooth.contDiffAt
  set invΨ := hΨ_at.localInverse hΨ_fderiv (by decide)
  have hev : invF =ᶠ[𝓝 (Ψ p₀)] invΨ := by
    filter_upwards [(hΨ_at.hasStrictFDerivAt hΨ_fderiv (by decide)).eventually_right_inverse]
      with q hq
    have h1 : invF (Ψ (invΨ q)) = invF q := congrArg invF hq
    rw [hΨ_left] at h1; exact h1.symm
  have hcont_pair : ContDiffAt ℝ (⊤ : ℕ∞) invF (lam₀, t₀) := by
    rw [← hp₀]; exact (hΨ_at.to_localInverse hΨ_fderiv (by decide)).congr_of_eventuallyEq hev
  exact contDiffAt_snd.comp (lam₀, t₀) hcont_pair

private noncomputable def shiftedAngle {ξ : ℝ} (hξ : 0 < ξ) (lam t : ℝ) : ℝ :=
  timeAngleMap hξ lam (t + angleTimeMap ξ lam (Real.pi / 2))

private lemma contDiff_shiftedAngle {ξ : ℝ} (hξ : 0 < ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (shiftedAngle hξ)) :=
  (contDiff_timeAngleMap hξ).comp (contDiff_fst.prodMk (contDiff_snd.add
    (((contDiff_angleTimeMap hξ).comp (contDiff_id.prodMk contDiff_const)).comp contDiff_fst)))

private lemma hasDerivAt_shiftedAngle {ξ : ℝ} (hξ : 0 < ξ) (lam t : ℝ) :
    HasDerivAt (shiftedAngle hξ lam) (angleTimeIntegrand ξ lam (shiftedAngle hξ lam t))⁻¹ t := by
  have hcont : Continuous (shiftedAngle hξ lam) :=
    (contDiff_shiftedAngle hξ).continuous.comp (continuous_const.prodMk continuous_id)
  have hf : HasDerivAt (fun θ ↦ angleTimeMap ξ lam θ - angleTimeMap ξ lam (Real.pi / 2))
      (angleTimeIntegrand ξ lam (shiftedAngle hξ lam t)) (shiftedAngle hξ lam t) :=
    (hasDerivAt_angleTimeMap hξ lam (shiftedAngle hξ lam t)).sub_const _
  refine hf.of_local_left_inverse hcont.continuousAt (angleTimeIntegrand_pos hξ lam _).ne'
    (Eventually.of_forall fun s ↦ ?_)
  dsimp only [shiftedAngle]; rw [angleTimeMap_timeAngleMap]; ring

private lemma shiftedAngle_zero {ξ : ℝ} (hξ : 0 < ξ) (lam : ℝ) :
    shiftedAngle hξ lam 0 = Real.pi / 2 := by
  dsimp only [shiftedAngle]; rw [zero_add, timeAngleMap_angleTimeMap]

private lemma shiftedAngle_period {ξ : ℝ} (hξ : 0 < ξ)
    {lam : ℝ} (hlam : lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    shiftedAngle hξ lam
        (evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ)) =
      Real.pi / 2 + 2 * Real.pi := by
  dsimp only [shiftedAngle]
  rw [show evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ) +
      angleTimeMap ξ lam (Real.pi / 2) = angleTimeMap ξ lam (Real.pi / 2 + 2 * Real.pi) by
    rw [angleTimeMap_add_two_pi hξ lam (Real.pi / 2),
      angleTimeMap_half_pi_eq_quarter_period hξ hlam]; ring,
    timeAngleMap_angleTimeMap]

private lemma shiftedAngle_at_zero_param {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    shiftedAngle hξ 0 t = t + Real.pi / 2 := by
  apply (bijective_angleTimeMap hξ 0).1; dsimp only [shiftedAngle]
  rw [angleTimeMap_timeAngleMap, angleTimeMap_at_zero_param hξ, angleTimeMap_at_zero_param hξ]

private noncomputable def perturbedSolX {ξ : ℝ} (hξ : 0 < ξ) (lam t : ℝ) : ℝ :=
  ξ * Real.sin (shiftedAngle hξ lam t)

private noncomputable def perturbedSolY {ξ : ℝ} (hξ : 0 < ξ) (lam t : ℝ) : ℝ :=
  -ξ * Real.cos (shiftedAngle hξ lam t) * (angleTimeIntegrand ξ lam (shiftedAngle hξ lam t))⁻¹

private lemma perturbedSolY_deriv_eq {ξ : ℝ} (hξ : 0 < ξ)
    {lam : ℝ} (hlam : lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) (α : ℝ) :
    HasDerivAt (fun a ↦ -ξ * Real.cos a * (angleTimeIntegrand ξ lam a)⁻¹)
      (potentialSystemForce lam (ξ * Real.sin α) * angleTimeIntegrand ξ lam α) α := by
  let M : ℝ → ℝ := fun a ↦ Real.cos a * Real.sqrt (energyQuotKernel ξ lam (Real.sin a))
  have hH_pos : ∀ a : ℝ, 0 < energyQuotKernel ξ lam (Real.sin a) :=
    fun a ↦ energyQuotKernel_pos hξ lam ⟨Real.neg_one_le_sin a, Real.sin_le_one a⟩
  have hM_smooth : ContDiff ℝ (⊤ : ℕ∞) M := by
    have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun a ↦ energyQuotKernel ξ lam (Real.sin a)) :=
      ((contDiff_energyQuotKernel ξ).comp (contDiff_const.prodMk contDiff_id)).comp
        Real.contDiff_sin
    have hsqrt_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun a ↦ Real.sqrt (energyQuotKernel ξ lam (Real.sin a))) := by
      rw [show (fun a ↦ Real.sqrt (energyQuotKernel ξ lam (Real.sin a))) =
        fun a ↦ (energyQuotKernel ξ lam (Real.sin a)) ^ (1 / 2 : ℝ) from
        funext fun a ↦ Real.sqrt_eq_rpow _]
      exact ContDiff.rpow_const_of_ne hH_smooth fun a ↦ (hH_pos a).ne'
    exact Real.contDiff_cos.mul hsqrt_smooth
  have hM_diff : ∀ a : ℝ, DifferentiableAt ℝ M a :=
    fun a ↦ (hM_smooth.differentiable (by decide)).differentiableAt
  have hfun_eq : (fun a ↦ -ξ * Real.cos a * (angleTimeIntegrand ξ lam a)⁻¹) =
      fun a ↦ -Real.sqrt 2 * M a := by
    ext a; dsimp only [angleTimeIntegrand, M]
    rw [mul_inv, mul_inv, show ((energyQuotKernel ξ lam (Real.sin a)) ^ (-(1 / 2 : ℝ)))⁻¹ =
      Real.sqrt (energyQuotKernel ξ lam (Real.sin a)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hH_pos a).le, neg_neg]]
    field_simp [hξ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hsq_id : (fun a ↦ (M a) ^ 2) =
      fun a ↦ potentialSystemEnergy lam ξ - potentialSystemEnergy lam (ξ * Real.sin a) := by
    ext a; dsimp only [M]
    rw [mul_pow, Real.sq_sqrt (hH_pos a).le, energy_sub_eq_mul_energyQuotKernel hlam (Real.sin a),
      show (Real.cos a) ^ 2 = 1 - (Real.sin a) ^ 2 by linarith [Real.sin_sq_add_cos_sq a]]
  have hderiv_rel : ∀ a : ℝ,
      Real.sqrt (energyQuotKernel ξ lam (Real.sin a)) * deriv M a =
        -(ξ / 2) * potentialSystemForce lam (ξ * Real.sin a) := by
    have hcont1 :
        Continuous (fun a ↦ Real.sqrt (energyQuotKernel ξ lam (Real.sin a)) * deriv M a) :=
      (((contDiff_energyQuotKernel ξ).continuous.comp (continuous_const.prodMk continuous_id)).comp
        Real.continuous_sin).sqrt.mul
        (((hM_smooth.fderiv_right (m := 1) (by decide)).continuous).clm_apply continuous_const)
    have hcont2 : Continuous (fun a ↦ -(ξ / 2) * potentialSystemForce lam (ξ * Real.sin a)) :=
      continuous_const.mul ((continuous_id.add (continuous_const.mul Real.continuous_sin)).comp
        (continuous_const.mul Real.continuous_sin))
    have hcos_case : ∀ a : ℝ, Real.cos a ≠ 0 →
        Real.sqrt (energyQuotKernel ξ lam (Real.sin a)) * deriv M a =
          -(ξ / 2) * potentialSystemForce lam (ξ * Real.sin a) := by
      intro a hcos
      have h1 : HasDerivAt (fun t ↦ (M t) ^ 2) (2 * M a * deriv M a) a := by
        rw [show (fun t ↦ (M t) ^ 2) = fun t ↦ M t * M t from funext fun t ↦ sq (M t)]
        exact ((hM_diff a).hasDerivAt.mul (hM_diff a).hasDerivAt).congr_deriv (by ring)
      have h2 : HasDerivAt
          (fun t ↦ potentialSystemEnergy lam ξ - potentialSystemEnergy lam (ξ * Real.sin t))
          (-potentialSystemForce lam (ξ * Real.sin a) * (ξ * Real.cos a)) a := by
        have hc := ((hasDerivAt_potentialSystemEnergy lam (ξ * Real.sin a)).comp a
          ((Real.hasDerivAt_sin a).const_mul ξ)).const_sub (potentialSystemEnergy lam ξ)
        exact hc.congr_deriv (by ring)
      rw [hsq_id] at h1
      have heq := h1.unique h2; dsimp only [M] at heq
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hcos); linarith
    intro a
    by_cases hcos : Real.cos a ≠ 0
    · exact hcos_case a hcos
    · push Not at hcos
      let s : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 3)
      have hs_tend : Tendsto s atTop (𝓝 a) := tendsto_add_inv_nat a
      have hlim1 := hcont1.continuousAt.tendsto.comp hs_tend
      have hlim2 := hcont2.continuousAt.tendsto.comp hs_tend
      have heq_seq : (fun a ↦ Real.sqrt (energyQuotKernel ξ lam (Real.sin a)) * deriv M a) ∘ s =
          (fun a ↦ -(ξ / 2) * potentialSystemForce lam (ξ * Real.sin a)) ∘ s := by
        ext n; dsimp only [Function.comp_apply]; apply hcos_case (s n); intro hcosn
        dsimp only [s] at hcosn
        rw [Real.cos_add, hcos, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hcosn
        have hpos_ang : 0 < 1 / ((n : ℝ) + 3) := by positivity
        have hlt_pi : 1 / ((n : ℝ) + 3) < Real.pi := by
          have : 1 / ((n : ℝ) + 3) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith [Real.two_le_pi]
        rcases hcosn with hsina | hsinn
        · have := Real.sin_sq_add_cos_sq a; rw [hsina, hcos] at this; norm_num at this
        · exact (Real.sin_pos_of_pos_of_lt_pi hpos_ang hlt_pi).ne' hsinn
      rw [heq_seq] at hlim1; exact tendsto_nhds_unique hlim1 hlim2
  rw [hfun_eq]
  refine ((hM_diff α).hasDerivAt.const_mul (-Real.sqrt 2)).congr_deriv ?_
  dsimp only [angleTimeIntegrand]
  rw [show (energyQuotKernel ξ lam (Real.sin α)) ^ (-(1 / 2 : ℝ)) =
    (Real.sqrt (energyQuotKernel ξ lam (Real.sin α)))⁻¹ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hH_pos α).le]]
  have hH_ne : Real.sqrt (energyQuotKernel ξ lam (Real.sin α)) ≠ 0 :=
    (Real.sqrt_pos.mpr (hH_pos α)).ne'
  apply mul_left_cancel₀ hH_ne
  rw [show Real.sqrt (energyQuotKernel ξ lam (Real.sin α)) * (-Real.sqrt 2 * deriv M α) =
    -Real.sqrt 2 * (Real.sqrt (energyQuotKernel ξ lam (Real.sin α)) * deriv M α) by ring,
    hderiv_rel α]
  field_simp [hH_ne, (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [Real.sq_sqrt zero_le_two]

/-- **Instantiation of the Chicone–Jacobs variation lemma on `\eqref{SP}`**:
For every `ξ > 0`, there exists a global `C^2` family `(x(λ, t), y(λ, t))` of periodic solutions
to `x' = -y`, `y' = x + λ sin x` with `(x(λ, 0), y(λ, 0)) = (ξ, 0)`, period
`T(λ) = evenCenterPeriod (potentialSystemEnergy λ) (potentialSystemEnergy λ ξ)` on `(-1/2, 1/2)`,
and `(x(0, t), y(0, t)) = (ξ cos t, ξ sin t)`, giving
`T'(0) = 0 ↔ ∫_0^{2π} ξ cos θ sin(ξ cos θ) dθ = 0`. -/
theorem exists_perturbed_potential_family_at_zero {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ x y : ℝ → ℝ → ℝ,
      ContDiff ℝ 2 (Function.uncurry x) ∧
      ContDiff ℝ 2 (Function.uncurry y) ∧
      (∀ lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        IsPlanarPotentialSol (potentialSystemForce lam) (x lam) (y lam) ∧
          x lam 0 = ξ ∧ y lam 0 = 0 ∧
          x lam (evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ)) = ξ ∧
          y lam (evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ)) = 0) ∧
      (∀ t : ℝ, x 0 t = ξ * Real.cos t ∧ y 0 t = ξ * Real.sin t) ∧
      (deriv (fun lam ↦
        evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ)) 0 = 0 ↔
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ξ * Real.cos θ * Real.sin (ξ * Real.cos θ) = 0) := by
  let x : ℝ → ℝ → ℝ := perturbedSolX hξ
  let y : ℝ → ℝ → ℝ := perturbedSolY hξ
  let T : ℝ → ℝ := fun lam ↦
    evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ)
  have hx_smooth : ContDiff ℝ 2 (Function.uncurry x) :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_shiftedAngle hξ))).of_le (by decide)
  have hy_smooth : ContDiff ℝ 2 (Function.uncurry y) := by
    have hI_comp : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ ↦ angleTimeIntegrand ξ p.1 (shiftedAngle hξ p.1 p.2)) :=
      (contDiff_angleTimeIntegrand hξ).comp (contDiff_fst.prodMk (contDiff_shiftedAngle hξ))
    exact ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_shiftedAngle hξ))).mul
      (hI_comp.inv fun p ↦ (angleTimeIntegrand_pos hξ p.1 _).ne')).of_le (by decide)
  have hsol : ∀ lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      IsPlanarPotentialSol (potentialSystemForce lam) (x lam) (y lam) ∧
        x lam 0 = ξ ∧ y lam 0 = 0 ∧ x lam (T lam) = ξ ∧ y lam (T lam) = 0 := by
    intro lam hlam
    refine ⟨fun t ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have hθ := hasDerivAt_shiftedAngle hξ lam t
      have hx' := ((Real.hasDerivAt_sin (shiftedAngle hξ lam t)).const_mul ξ).comp t hθ
      have hy' := (perturbedSolY_deriv_eq hξ hlam (shiftedAngle hξ lam t)).comp t hθ
      have hpos := angleTimeIntegrand_pos hξ lam (shiftedAngle hξ lam t)
      refine ⟨hx'.congr_deriv (by dsimp only [y, perturbedSolY]; ring), hy'.congr_deriv ?_⟩
      dsimp only [x, perturbedSolX]; rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    · dsimp only [x, perturbedSolX]; rw [shiftedAngle_zero, Real.sin_pi_div_two, mul_one]
    · dsimp only [y, perturbedSolY]; rw [shiftedAngle_zero, Real.cos_pi_div_two, mul_zero, zero_mul]
    · dsimp only [x, perturbedSolX, T]
      rw [shiftedAngle_period hξ hlam, Real.sin_add_two_pi, Real.sin_pi_div_two, mul_one]
    · dsimp only [y, perturbedSolY, T]
      rw [shiftedAngle_period hξ hlam, Real.cos_add_two_pi, Real.cos_pi_div_two, mul_zero, zero_mul]
  have hunp : ∀ t : ℝ, x 0 t = ξ * Real.cos t ∧ y 0 t = ξ * Real.sin t := fun t ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [x, perturbedSolX]; rw [shiftedAngle_at_zero_param, Real.sin_add_pi_div_two]
    · dsimp only [y, perturbedSolY]
      rw [shiftedAngle_at_zero_param, angleTimeIntegrand_zero hξ, Real.cos_add_pi_div_two,
        inv_one, mul_one]; ring
  have hT_eq : ∀ lam ∈ Ioo (-1 / 2 : ℝ) (1 / 2), T lam = 4 * angleTimeMap ξ lam (Real.pi / 2) :=
    fun lam hlam ↦ by linarith [angleTimeMap_half_pi_eq_quarter_period hξ hlam]
  have hT0 : T 0 = 2 * Real.pi := by
    rw [hT_eq 0 ⟨by norm_num, by norm_num⟩, angleTimeMap_at_zero_param hξ]; ring
  have hT_diff : DifferentiableAt ℝ T 0 := by
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun lam ↦ 4 * angleTimeMap ξ lam (Real.pi / 2)) :=
      contDiff_const.mul ((contDiff_angleTimeMap hξ).comp (contDiff_id.prodMk contDiff_const))
    have hev : T =ᶠ[𝓝 0] fun lam ↦ 4 * angleTimeMap ξ lam (Real.pi / 2) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
        with lam hlam using hT_eq lam hlam
    exact ((hsmooth.differentiable (by decide)).differentiableAt).congr_of_eventuallyEq hev
  have hIoo_eq : Ioo (-(1 / 2 : ℝ)) (1 / 2) = Ioo (-1 / 2 : ℝ) (1 / 2) := by ring_nf
  have hode_var : ∀ lam ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), ∀ t : ℝ,
      HasDerivAt (x lam) (-y lam t + lam * (0 : ℝ)) t ∧
        HasDerivAt (y lam) (x lam t + lam * Real.sin (x lam t, y lam t).1) t := by
    intro lam hlam t; rw [hIoo_eq] at hlam
    obtain ⟨hx', hy'⟩ := (hsol lam hlam).1 t
    refine ⟨hx'.congr_deriv (by ring), hy'.congr_deriv ?_⟩
    simp [potentialSystemForce_apply]
  have hiff := chicone_jacobs_variation_period_deriv_zero_iff
    (f := fun _ ↦ 0) (g := fun p ↦ Real.sin p.1) (x := x) (y := y) (T := T)
    (by norm_num : (0 : ℝ) < 1 / 2) hξ.ne' contDiff_const
    (Real.contDiff_sin.comp contDiff_fst) hx_smooth hy_smooth hT_diff hT0 hode_var
    (fun lam hlam ↦ by rw [hIoo_eq] at hlam; exact ⟨(hsol lam hlam).2.1, (hsol lam hlam).2.2.1⟩)
    (fun lam hlam ↦ by
      rw [hIoo_eq] at hlam
      exact ⟨(hsol lam hlam).2.2.2.1, (hsol lam hlam).2.2.2.2⟩)
  simp only [mul_zero, sub_zero] at hiff
  exact ⟨x, y, hx_smooth, hy_smooth, hsol, hunp, hiff⟩

/-! ### Part 2: Direct Analytic `Dynamics.centerPeriodFun` Instantiation on `\eqref{SP}` -/

private lemma perturbedHarmonicVec_potentialSystem_eq (lam : ℝ) :
    perturbedHarmonicVec (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ Real.sin p.1) lam =
      potentialPlanarVec (potentialSystemForce lam) := by
  ext p <;> simp [perturbedHarmonicVec_apply, potentialPlanarVec_apply, potentialSystemForce_apply]

private lemma potentialSystem_center_mem_Ioo {ξ : ℝ} (lam : ℝ) (hlam : lam ∈ Ioo (-1 : ℝ) 1) :
    Dynamics.IsPlanarCenter (perturbedHarmonicVec (fun _ : ℝ × ℝ ↦ (0 : ℝ))
        (fun p : ℝ × ℝ ↦ Real.sin p.1) lam) Set.univ (0, 0) ∧
      (ξ, 0) ∈ Dynamics.periodAnnulus (perturbedHarmonicVec (fun _ : ℝ × ℝ ↦ (0 : ℝ))
        (fun p : ℝ × ℝ ↦ Real.sin p.1) lam) Set.univ (0, 0) := by
  rw [perturbedHarmonicVec_potentialSystem_eq]
  have hc := (isPlanarCenter_potentialSystem_iff lam).mp
    (isGlobalPotentialParam_of_mem_Icc ⟨hlam.1.le, hlam.2.le⟩)
  refine ⟨hc.1, ?_⟩
  rw [hc.2]
  exact mem_univ _

/-- **Direct analytic instantiation of the Chicone–Jacobs variation lemma on
`\eqref{SP}`**: for every `ξ > 0`, `λ ↦ Dynamics.centerPeriodFun (potentialPlanarVec
(potentialSystemForce λ)) Set.univ (ξ, 0)` is differentiable at `λ = 0` with Melnikov
derivative `-(1 / ξ) * ∫_0^{2π} cos θ sin(ξ cos θ) dθ`. -/
theorem centerPeriodFun_potentialSystem_variation_deriv {ξ : ℝ} (hξ : 0 < ξ) :
    DifferentiableAt ℝ
      (fun lam ↦
        Dynamics.centerPeriodFun (potentialPlanarVec (potentialSystemForce lam)) Set.univ
          (ξ, 0)) 0 ∧
    deriv
      (fun lam ↦
        Dynamics.centerPeriodFun (potentialPlanarVec (potentialSystemForce lam)) Set.univ
          (ξ, 0)) 0 =
      -(1 / ξ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos θ * Real.sin (ξ * Real.cos θ) := by
  have hres := chicone_jacobs_variation_lemma_analytic
    (f := fun _ : ℝ × ℝ ↦ (0 : ℝ)) (g := fun p : ℝ × ℝ ↦ Real.sin p.1)
    (Ω := Set.univ) (J := Ioo (-1 : ℝ) 1) (ξ := ξ) isOpen_univ
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ Real.analyticAt_sin.comp analyticAt_fst) hξ
    (subset_univ _) (by rw [isOpen_Ioo.interior_eq]; exact ⟨by norm_num, by norm_num⟩)
    (fun lam hlam ↦ potentialSystem_center_mem_Ioo lam hlam)
  simp_rw [perturbedHarmonicVec_potentialSystem_eq] at hres
  refine ⟨hres.1, ?_⟩
  rw [hres.2]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ξ * Real.cos θ * Real.sin (ξ * Real.cos θ) - ξ * Real.sin θ * (0 : ℝ))) =
      ξ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin (ξ * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hcongr]
  field_simp [hξ.ne']

/-- **Zero-derivative equivalence for `Dynamics.centerPeriodFun` on `\eqref{SP}`**: for every `ξ
> 0`, the derivative at `λ = 0` of
`Dynamics.centerPeriodFun` for `\eqref{SP}` at `(ξ, 0)` vanishes iff
`∫_0^{2π} ξ cos θ sin(ξ cos θ) dθ = 0`. -/
theorem centerPeriodFun_potentialSystem_variation_deriv_zero_iff {ξ : ℝ} (hξ : 0 < ξ) :
    deriv
      (fun lam ↦
        Dynamics.centerPeriodFun (potentialPlanarVec (potentialSystemForce lam)) Set.univ
          (ξ, 0)) 0 = 0 ↔
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ξ * Real.cos θ * Real.sin (ξ * Real.cos θ) = 0 := by
  have hiff := chicone_jacobs_variation_lemma_analytic_iff
    (f := fun _ : ℝ × ℝ ↦ (0 : ℝ)) (g := fun p : ℝ × ℝ ↦ Real.sin p.1)
    (Ω := Set.univ) (J := Ioo (-1 : ℝ) 1) (ξ := ξ) isOpen_univ
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ Real.analyticAt_sin.comp analyticAt_fst) hξ
    (subset_univ _) (by rw [isOpen_Ioo.interior_eq]; exact ⟨by norm_num, by norm_num⟩)
    (fun lam hlam ↦ potentialSystem_center_mem_Ioo lam hlam)
  simp_rw [perturbedHarmonicVec_potentialSystem_eq] at hiff
  simpa only [mul_zero, sub_zero] using hiff

end Papers.arxiv_2210_10245

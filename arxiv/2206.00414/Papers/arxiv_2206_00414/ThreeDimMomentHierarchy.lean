module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.ThreeDimHigherLadder

import PaperLib.Analysis.Sobolev.PeriodicSpatialMorrey
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Three-Dimensional `Q_{0,m}`, `L^\infty`, and Dynamic Inverse Length-Scale Hierarchy

This module formalizes Step 3 (`m`-uniform `Q_{0,m}` for `m > 2` and `\|u\|_\infty` bounds,
`\label{um1}`–`\label{um6}`, `\label{Q2b}`–`\label{Q2c}`) and the 3D dynamic inverse length-scale
bounds of Section 3, Section 7.1, and Appendix C of `arXiv:2206.00414v2` under
standard Lean axioms.

## Main declarations

* Pointwise `m`-uniform `Q_{0,m}` (`m > 2`) and `L^\infty` bounds:
  `Papers.arxiv_2206_00414.exists_threeDimNormQ_zero_le_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_threeDimNormQ_zero_le`,
  `Papers.arxiv_2206_00414.exists_unitSupNorm_three_le_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_unitSupNorm_three_le`.
* Finite-horizon and `limsup` bounds on `Q_{0,m}` (`m > 2`) and `\|u\|_\infty`:
  `Papers.arxiv_2206_00414.exists_timeAvg_threeDimNormQ_zero_le_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_timeAvg_threeDimNormQ_zero_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_threeDimNormQ_zero_le_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_threeDimNormQ_zero_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_threeDimNormQ_zero_le_of_one_le`,
  `Papers.arxiv_2206_00414.exists_timeAvg_unitSupNorm_three_le_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_timeAvg_unitSupNorm_three_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_unitSupNorm_three_le_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_unitSupNorm_three_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_unitSupNorm_three_le_of_one_le`.
* Three-dimensional dynamic inverse length scales (`L = 1`, `\nu = \mathrm{Re}_\nu^{-1}`):
  `IsPeriodicITTSolutionOn.timeAvg_invLengthScale_three_one_one_le`,
  `IsPeriodicITTSolutionOn.limsup_timeAvg_invLengthScale_three_one_one_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_invLengthScale_three_two_one_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_invLengthScale_three_two_one_le_of_one_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_invLengthScale_three_higher_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_invLengthScale_three_zero_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_invLengthScale_three_zero_le_of_one_le`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{sec:scaling}`, `\label{subsec:est3}` (`\label{Q2a}`–`\label{Q2c}`),
    and `\label{appB}` (`\label{um1}`–`\label{um6}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter MeasureTheory PeriodicBox Set Topology
open scoped ContDiff Real

/-! ### 1. Pointwise `m`-Uniform 3D `Q_{0,m}` and `L^\infty` Interpolations -/

private lemma unitLpNorm_four_rpow {d : ℕ} {e : ℝ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    unitLpNorm 4 u ^ e = (∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ)) ^ (e / 4) := by
  have hint_nn : 0 ≤ ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ) :=
    setIntegral_nonneg (measurableSet_unitPeriodicBox d) fun _ _ ↦ by positivity
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, ← Real.rpow_mul hint_nn]
  congr 1; ring

private lemma unitSobolevEnergy_two_half_rpow (a : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a = threeDimNormQ 2 1 u ^ (3 * a / 2) := by
  have hE2 := unitSobolevEnergy_nonneg 2 u
  rw [threeDimNormQ_two_one, sobolevH_apply, ← Real.rpow_mul hE2, ← Real.rpow_mul hE2]
  congr 1; ring

private lemma add_rpow_le_two_rpow_mul {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  rcases le_total x y with hxy | hyx
  · calc (x + y) ^ r ≤ (2 * y) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hr
      _ = 2 ^ r * y ^ r := Real.mul_rpow zero_le_two hy
      _ ≤ 2 ^ r * (x ^ r + y ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hx r))
            (Real.rpow_nonneg zero_le_two r)
  · calc (x + y) ^ r ≤ (2 * x) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hr
      _ = 2 ^ r * x ^ r := Real.mul_rpow zero_le_two hx
      _ ≤ 2 ^ r * (x ^ r + y ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hy r))
            (Real.rpow_nonneg zero_le_two r)

/-- Pointwise `m`-uniform zero-mean 3D `Q_{0,m}` interpolation for `m > 2`. -/
theorem exists_threeDimNormQ_zero_le_of_zeroMean :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u →
          threeDimNormQ 0 m u ≤
            C * threeDimNormQ 2 1 u ^ (9 * (m - 2) / (5 * (2 * m - 3))) *
              (∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ)) ^ ((m + 3) / (5 * (2 * m - 3))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_two_mul_three_le_h2_l4_of_zeroMean (k := 3)
  let C : ℝ := max C₀ 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {m} hm u hu_zm hu_cd ↦ ?_⟩
  have hm_pos : 0 < m := by linarith
  have hden_pos : 0 < 2 * m - 3 := by linarith
  let a : ℝ := 3 * (m - 2) / (5 * m)
  let α : ℝ := 2 * m / (2 * m - 3)
  have hα_pos : 0 < α := div_pos (by linarith) hden_pos
  have ha_nn : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have h1a_nn : 0 ≤ 1 - a := by
    rw [sub_nonneg]; dsimp [a]; rw [div_le_one (by positivity)]; linarith
  have hH2_nn : 0 ≤ unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _
  have hL4_nn : 0 ≤ unitLpNorm 4 u := unitLpNorm_nonneg 4 u
  have hpt := hC₀ hm u hu_zm hu_cd
  dsimp only at hpt
  have hpow := Real.rpow_le_rpow (unitLpNorm_nonneg _ _) hpt hα_pos.le
  rw [← threeDimNormQ_zero_eq m u, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _) (by positivity), ← Real.rpow_mul hC₀_pos.le,
    ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hL4_nn, unitSobolevEnergy_two_half_rpow,
    unitLpNorm_four_rpow] at hpow
  have hC_exp_le : (1 - 2 / m) * α ≤ 1 := by
    dsimp [α]
    rw [show (1 - 2 / m) * (2 * m / (2 * m - 3)) = 2 * (m - 2) / (2 * m - 3) by field_simp]
    exact div_le_one_of_le₀ (by linarith) hden_pos.le
  have hC_exp_nn : 0 ≤ (1 - 2 / m) * α :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr hm.le)) hα_pos.le
  have hC_bd : C₀ ^ ((1 - 2 / m) * α) ≤ C :=
    (Real.rpow_le_rpow hC₀_pos.le (le_max_left _ _) hC_exp_nn).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hC_exp_le).trans_eq (Real.rpow_one C))
  have hp_eq : 3 * (a * α) / 2 = 9 * (m - 2) / (5 * (2 * m - 3)) := by
    dsimp [a, α]; field_simp; ring
  have hq_eq : (1 - a) * α / 4 = (m + 3) / (5 * (2 * m - 3)) := by
    dsimp [a, α]; field_simp; ring
  rw [hp_eq, hq_eq] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_bd (Real.rpow_nonneg (threeDimNormQ_nonneg 2 1 u) _))
    (Real.rpow_nonneg (setIntegral_nonneg (measurableSet_unitPeriodicBox 3)
      fun _ _ ↦ by positivity) _))

/-- Pointwise `m`-uniform arbitrary-mean 3D `Q_{0,m}` interpolation (`m > 2`). -/
theorem exists_threeDimNormQ_zero_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
          threeDimNormQ 0 m u ≤
            C * (threeDimNormQ 2 1 u ^ (9 * (m - 2) / (5 * (2 * m - 3))) *
              (∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ)) ^ ((m + 3) / (5 * (2 * m - 3))) +
              (∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ)) ^ (m / (2 * (2 * m - 3)))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_two_mul_three_le_h2_l4 (k := 3)
  let C₁ : ℝ := max C₀ 1
  refine ⟨16 * C₁, by positivity, fun {m} hm u hu_per hu_cd ↦ ?_⟩
  have hm_pos : 0 < m := by linarith
  have hden_pos : 0 < 2 * m - 3 := by linarith
  let a : ℝ := 3 * (m - 2) / (5 * m)
  let α : ℝ := 2 * m / (2 * m - 3)
  have hα_pos : 0 < α := div_pos (by linarith) hden_pos
  have hα_le4 : α ≤ 4 := by dsimp [α]; rw [div_le_iff₀ hden_pos]; linarith
  have hH2_nn : 0 ≤ unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _
  have hL4_nn : 0 ≤ unitLpNorm 4 u := unitLpNorm_nonneg 4 u
  have hpt := hC₀ hm u hu_per hu_cd
  dsimp only at hpt
  have hpow₀ := Real.rpow_le_rpow (unitLpNorm_nonneg _ _) hpt hα_pos.le
  rw [← threeDimNormQ_zero_eq m u, Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _) (by positivity),
    ← Real.rpow_mul hC₀_pos.le] at hpow₀
  have hsplit :
      ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a * unitLpNorm 4 u ^ (1 - a) + unitLpNorm 4 u) ^ α ≤
        2 ^ α *
          (((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a * unitLpNorm 4 u ^ (1 - a)) ^ α +
            unitLpNorm 4 u ^ α) :=
    add_rpow_le_two_rpow_mul (by positivity) hL4_nn hα_pos.le
  have hpow := hpow₀.trans (mul_le_mul_of_nonneg_left hsplit (Real.rpow_nonneg hC₀_pos.le _))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hH2_nn,
    ← Real.rpow_mul hL4_nn, unitSobolevEnergy_two_half_rpow, unitLpNorm_four_rpow,
    unitLpNorm_four_rpow] at hpow
  have hC_exp_le : (1 - 2 / m) * α ≤ 1 := by
    dsimp [α]
    rw [show (1 - 2 / m) * (2 * m / (2 * m - 3)) = 2 * (m - 2) / (2 * m - 3) by field_simp]
    exact div_le_one_of_le₀ (by linarith) hden_pos.le
  have hC_exp_nn : 0 ≤ (1 - 2 / m) * α :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr hm.le)) hα_pos.le
  have hC_bd : C₀ ^ ((1 - 2 / m) * α) ≤ C₁ :=
    (Real.rpow_le_rpow hC₀_pos.le (le_max_left _ _) hC_exp_nn).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hC_exp_le).trans_eq (Real.rpow_one C₁))
  have h2_bd : (2 : ℝ) ^ α ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hα_le4).trans_eq (by norm_num)
  have hp_eq : 3 * (a * α) / 2 = 9 * (m - 2) / (5 * (2 * m - 3)) := by
    dsimp [a, α]; field_simp; ring
  have hq_eq : (1 - a) * α / 4 = (m + 3) / (5 * (2 * m - 3)) := by
    dsimp [a, α]; field_simp; ring
  have hr_eq : α / 4 = m / (2 * (2 * m - 3)) := by dsimp [α]; field_simp; ring
  rw [hp_eq, hq_eq, hr_eq] at hpow
  have hmul : C₀ ^ ((1 - 2 / m) * α) * 2 ^ α ≤ 16 * C₁ :=
    (mul_le_mul hC_bd h2_bd (Real.rpow_nonneg zero_le_two _) (by positivity)).trans_eq
      (mul_comm _ _)
  have hQ_nn : 0 ≤ threeDimNormQ 2 1 u := threeDimNormQ_nonneg 2 1 u
  have hI_nn : 0 ≤ ∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ) :=
    setIntegral_nonneg (measurableSet_unitPeriodicBox 3) fun _ _ ↦ by positivity
  calc threeDimNormQ 0 m u
      ≤ C₀ ^ ((1 - 2 / m) * α) * (2 ^ α * _) := hpow
    _ = (C₀ ^ ((1 - 2 / m) * α) * 2 ^ α) * _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmul (by positivity)

/-- Pointwise zero-mean 3D `L^\infty`–`Q_{2,1}`–`L^4` interpolation. -/
theorem exists_unitSupNorm_three_le_of_zeroMean :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u →
        unitSupNorm u ≤
          C * threeDimNormQ 2 1 u ^ (9 / 10 : ℝ) *
            (∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ)) ^ (1 / 10 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_unitSupNorm_three_le_h2_l4_of_zeroMean (k := 3)
  refine ⟨C, hC_pos, fun u hu_zm hu_cd ↦ ?_⟩
  refine (hC u hu_zm hu_cd).trans_eq ?_
  rw [unitSobolevEnergy_two_half_rpow, unitLpNorm_four_rpow]
  norm_num

/-- Pointwise arbitrary-mean 3D `L^\infty`–`Q_{2,1}`–`L^4` interpolation. -/
theorem exists_unitSupNorm_three_le :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        unitSupNorm u ≤
          C * (threeDimNormQ 2 1 u ^ (9 / 10 : ℝ) *
            (∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ)) ^ (1 / 10 : ℝ) +
            (∫ x in unitPeriodicBox 3, ‖u x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_unitSupNorm_three_le_h2_l4 (k := 3)
  refine ⟨C, hC_pos, fun u hu_per hu_cd ↦ ?_⟩
  refine (hC u hu_per hu_cd).trans_eq ?_
  rw [unitSobolevEnergy_two_half_rpow, unitLpNorm_four_rpow, unitLpNorm_def, periodicLpNorm_def,
    periodicBox_one]
  norm_num

/-! ### 2. Finite-Horizon and `limsup` Bounds on `Q_{0,m}` (`m > 2`) and `\|u\|_\infty` -/

private lemma continuousOn_l4_three {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ ∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) (Set.Icc 0 T) := by
  have hcont := hsol.continuousOn_unitLpNorm_iteratedGradHSNorm hU (m := 2) zero_lt_two hsub 0
  refine (hcont.rpow_const fun _ _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 4)).congr fun t _ ↦ ?_
  dsimp only
  rw [← threeDimNormQ_zero_two (u t), threeDimNormQ_apply, scalingExponent_three]
  norm_num

private lemma continuousOn_threeDimNormQ_zero {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {T m : ℝ} (hm : 2 < m) (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ threeDimNormQ 0 m (u t)) (Set.Icc 0 T) := by
  have hm_pos : 0 < m := by linarith
  have hα_pos : 0 < scalingExponent 0 m 3 := scalingExponent_pos hm_pos (by push_cast; linarith)
  exact ((hsol.continuousOn_unitLpNorm_iteratedGradHSNorm hU hm_pos hsub 0).rpow_const
    fun _ _ ↦ Or.inr hα_pos.le).congr fun t _ ↦ threeDimNormQ_apply 0 m (u t)

private lemma continuousOn_threeDimNormQ_two_one {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ threeDimNormQ 2 1 (u t)) (Set.Icc 0 T) :=
  (((hsol.continuousOn_sobolevH hU 2).mono hsub).rpow_const
    fun _ _ ↦ Or.inr (by norm_num)).congr fun t _ ↦ threeDimNormQ_two_one (u t)

private lemma rpow_neg_le_add_mh {e r S T : ℝ} (he : e ≤ r) (hr : r ≤ S) (hT : 0 < T) :
    T ^ (-r) ≤ T ^ (-e) + T ^ (-S) := by
  have h1 : 0 ≤ T ^ (-e) := Real.rpow_nonneg hT.le _
  have h2 : 0 ≤ T ^ (-S) := Real.rpow_nonneg hT.le _
  rcases le_or_gt T 1 with hT1 | hT1
  · exact (Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith)).trans (le_add_of_nonneg_left h1)
  · exact (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans (le_add_of_nonneg_right h2)

private lemma prod_rpow_transient_le {A₀ B₀ A₁ B₁ p q T : ℝ}
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hT : 0 < T) :
    let e : ℝ := min (p / 3) q
    (A₀ + B₀ * (T ^ (-(1 / 3 : ℝ)) + T⁻¹)) ^ p * (A₁ + B₁ * T⁻¹) ^ q ≤
      A₀ ^ p * A₁ ^ q +
        (A₀ ^ p * B₁ ^ q + 2 * B₀ ^ p * A₁ ^ q + 2 * B₀ ^ p * B₁ ^ q) * (T ^ (-e) + T⁻¹) := by
  intro e
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have h13 : 0 ≤ T ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hT.le _
  have hinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hp_tr : (T ^ (-(1 / 3 : ℝ)) + T⁻¹) ^ p ≤ T ^ (-(p / 3)) + T ^ (-p) := by
    refine (Real.rpow_add_le_add_rpow h13 hinv hp.le hp1).trans_eq ?_
    rw [← Real.rpow_mul hT.le, ← Real.rpow_neg_one T, ← Real.rpow_mul hT.le]
    congr 2 <;> ring
  have hq_tr : (B₁ * T⁻¹) ^ q = B₁ ^ q * T ^ (-q) := by
    rw [Real.mul_rpow hB₁ hinv, ← Real.rpow_neg_one T, ← Real.rpow_mul hT.le, neg_one_mul]
  have hleft : (A₀ + B₀ * (T ^ (-(1 / 3 : ℝ)) + T⁻¹)) ^ p ≤
      A₀ ^ p + B₀ ^ p * (T ^ (-(p / 3)) + T ^ (-p)) := by
    refine (Real.rpow_add_le_add_rpow hA₀ (mul_nonneg hB₀ (add_nonneg h13 hinv))
      hp.le hp1).trans ?_
    rw [Real.mul_rpow hB₀ (add_nonneg h13 hinv)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hp_tr (Real.rpow_nonneg hB₀ p)) _
  have hright : (A₁ + B₁ * T⁻¹) ^ q ≤ A₁ ^ q + B₁ ^ q * T ^ (-q) := by
    refine (Real.rpow_add_le_add_rpow hA₁ (mul_nonneg hB₁ hinv) hq.le hq1).trans ?_
    rw [hq_tr]
  have h_e1 : T ^ (-(p / 3)) ≤ T ^ (-e) + T⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      rpow_neg_le_add_mh (e := e) (r := p / 3) (S := 1) (min_le_left _ _) (by linarith) hT
  have h_e2 : T ^ (-p) ≤ T ^ (-e) + T⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      rpow_neg_le_add_mh (e := e) (r := p) (S := 1) ((min_le_left _ _).trans (by linarith)) hp1 hT
  have h_e3 : T ^ (-q) ≤ T ^ (-e) + T⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      rpow_neg_le_add_mh (e := e) (r := q) (S := 1) (min_le_right _ _) hq1 hT
  have h_e4 : T ^ (-(p / 3)) * T ^ (-q) ≤ T ^ (-e) + T⁻¹ := by
    rw [← Real.rpow_add hT, show -(p / 3) + -q = -(p / 3 + q) by ring]
    simpa only [Real.rpow_neg_one] using
      rpow_neg_le_add_mh (e := e) (r := p / 3 + q) (S := 1) ((min_le_right _ _).trans (by linarith))
        (by linarith) hT
  have h_e5 : T ^ (-p) * T ^ (-q) ≤ T ^ (-e) + T⁻¹ := by
    rw [← Real.rpow_add hT, show -p + -q = -(p + q) by ring, hpq, Real.rpow_neg_one]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hT.le _)
  have hmul := mul_le_mul hleft hright (by positivity) (by positivity)
  have hsum1 : T ^ (-(p / 3)) + T ^ (-p) ≤ 2 * (T ^ (-e) + T⁻¹) := by linarith
  have hsum2 : (T ^ (-(p / 3)) + T ^ (-p)) * T ^ (-q) ≤ 2 * (T ^ (-e) + T⁻¹) := by linarith
  have hA₀p : 0 ≤ A₀ ^ p := Real.rpow_nonneg hA₀ p
  have hB₀p : 0 ≤ B₀ ^ p := Real.rpow_nonneg hB₀ p
  have hA₁q : 0 ≤ A₁ ^ q := Real.rpow_nonneg hA₁ q
  have hB₁q : 0 ≤ B₁ ^ q := Real.rpow_nonneg hB₁ q
  calc (A₀ + B₀ * (T ^ (-(1 / 3 : ℝ)) + T⁻¹)) ^ p * (A₁ + B₁ * T⁻¹) ^ q
      ≤ (A₀ ^ p + B₀ ^ p * (T ^ (-(p / 3)) + T ^ (-p))) * (A₁ ^ q + B₁ ^ q * T ^ (-q)) := hmul
    _ = A₀ ^ p * A₁ ^ q + A₀ ^ p * B₁ ^ q * T ^ (-q) +
          B₀ ^ p * A₁ ^ q * (T ^ (-(p / 3)) + T ^ (-p)) +
          B₀ ^ p * B₁ ^ q * ((T ^ (-(p / 3)) + T ^ (-p)) * T ^ (-q)) := by ring
    _ ≤ A₀ ^ p * A₁ ^ q + A₀ ^ p * B₁ ^ q * (T ^ (-e) + T⁻¹) +
          B₀ ^ p * A₁ ^ q * (2 * (T ^ (-e) + T⁻¹)) +
          B₀ ^ p * B₁ ^ q * (2 * (T ^ (-e) + T⁻¹)) := by gcongr
    _ = _ := by ring

private lemma timeAvg_prod_q21_l4_le {C₂ K₂ : ℝ} {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p_f)
    (hC₂ : 0 < C₂) (hK₂_nn : 0 ≤ K₂)
    (hK₂ : ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
      timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t)) ≤
        C₂ * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
          P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
          P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) +
          K₂ * (T ^ (-(1 / 3 : ℝ)) + T ^ (-(2 / 3 : ℝ)) + T⁻¹))
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
      timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t) ^ p *
          (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ q) ≤
        C₂ ^ p * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
          P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
          P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p *
          (P.activityParam ^ 2) ^ q + K * (T ^ (-min (p / 3) q) + T⁻¹) := by
  let M₂₁ : ℝ := P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
    P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
    P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν
  have hM₂₁_nn : 0 ≤ M₂₁ := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos
    dsimp [M₂₁]; positivity
  let A₀ : ℝ := C₂ * M₂₁; let B₀ : ℝ := 2 * K₂
  let A₁ : ℝ := P.activityParam ^ 2; let B₁ : ℝ := sobolevH 0 (u 0) / P.Re_β
  have hA₀_nn : 0 ≤ A₀ := mul_nonneg hC₂.le hM₂₁_nn
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg zero_le_two hK₂_nn
  have hA₁_nn : 0 ≤ A₁ := sq_nonneg _
  have hB₁_nn : 0 ≤ B₁ := div_nonneg (sobolevH_nonneg 0 (u 0)) P.Re_β_pos.le
  refine ⟨A₀ ^ p * B₁ ^ q + 2 * B₀ ^ p * A₁ ^ q + 2 * B₀ ^ p * B₁ ^ q, by positivity,
    fun {T} hT hsub ↦ ?_⟩
  have hhold := timeAvg_mul_rpow_le hT hp hq hpq (continuousOn_threeDimNormQ_two_one hU hsol hsub)
    (continuousOn_l4_three hU hsol hsub)
    (fun t _ ↦ threeDimNormQ_nonneg 2 1 (u t))
    (fun t _ ↦ setIntegral_nonneg (measurableSet_unitPeriodicBox 3) fun _ _ ↦ by positivity)
  have h21_bd : timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t)) ≤
      A₀ + B₀ * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
    have hbd := hK₂ hT hsub
    have h23 : T ^ (-(2 / 3 : ℝ)) ≤ T ^ (-(1 / 3 : ℝ)) + T⁻¹ := by
      simpa only [Real.rpow_neg_one] using
        rpow_neg_le_add_mh (e := 1 / 3) (r := 2 / 3) (S := 1) (by norm_num) (by norm_num) hT
    dsimp [A₀, B₀, M₂₁]
    linarith [mul_le_mul_of_nonneg_left (by linarith :
      T ^ (-(1 / 3 : ℝ)) + T ^ (-(2 / 3 : ℝ)) + T⁻¹ ≤ 2 * (T ^ (-(1 / 3 : ℝ)) + T⁻¹)) hK₂_nn]
  have hl4_bd : timeAvg T (fun t ↦ ∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ≤
      A₁ + B₁ * T⁻¹ := by
    have h4 := hsol.timeAvg_integral_norm_pow_four_le hU hT hsub
    have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
      max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
    have hdiv : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (P.Re_β * T) ≤
        (sobolevH 0 (u 0) / P.Re_β) * T⁻¹ := by
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_right hmax (mul_pos P.Re_β_pos hT).le
    dsimp [A₁, B₁]; linarith
  have hmul := mul_le_mul
    (Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦ threeDimNormQ_nonneg 2 1 _) h21_bd hp.le)
    (Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦ setIntegral_nonneg
      (measurableSet_unitPeriodicBox 3) fun _ _ ↦ by positivity) hl4_bd hq.le)
    (Real.rpow_nonneg (timeAvg_nonneg hT fun _ _ ↦ setIntegral_nonneg
      (measurableSet_unitPeriodicBox 3) fun _ _ ↦ by positivity) _)
    (Real.rpow_nonneg (by positivity) _)
  have htr := prod_rpow_transient_le hA₀_nn hB₀_nn hA₁_nn hB₁_nn hp hq hpq hT
  have hA₀_eq : A₀ ^ p = C₂ ^ p * M₂₁ ^ p := by dsimp [A₀]; rw [Real.mul_rpow hC₂.le hM₂₁_nn]
  rw [← hA₀_eq]
  exact hhold.trans (hmul.trans htr)

private lemma timeAvg_l4_rpow_le {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p_f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p_f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {T : ℝ} (hT : 0 < T) (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ r) ≤
      (P.activityParam ^ 2) ^ r + (sobolevH 0 (u 0) / P.Re_β) ^ r * T ^ (-r) := by
  have hjen := timeAvg_rpow_le hT hr0 hr1 (continuousOn_l4_three hU hsol hsub)
    fun _ _ ↦ setIntegral_nonneg (measurableSet_unitPeriodicBox 3) fun _ _ ↦ by positivity
  have h4 := hsol.timeAvg_integral_norm_pow_four_le hU hT hsub
  have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
    max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
  have hdiv : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (P.Re_β * T) ≤
      (sobolevH 0 (u 0) / P.Re_β) * T⁻¹ := by
    rw [← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right hmax (mul_pos P.Re_β_pos hT).le
  have hbd : timeAvg T (fun t ↦ ∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ≤
      P.activityParam ^ 2 + (sobolevH 0 (u 0) / P.Re_β) * T⁻¹ := by linarith
  have hpow := (Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦ setIntegral_nonneg
    (measurableSet_unitPeriodicBox 3) fun _ _ ↦ by positivity) hbd hr0.le).trans
    (Real.rpow_add_le_add_rpow (sq_nonneg _)
      (mul_nonneg (div_nonneg (sobolevH_nonneg 0 (u 0)) P.Re_β_pos.le) (inv_nonneg.mpr hT.le))
      hr0.le hr1)
  rw [Real.mul_rpow (div_nonneg (sobolevH_nonneg 0 (u 0)) P.Re_β_pos.le) (inv_nonneg.mpr hT.le),
    ← Real.rpow_neg_one T, ← Real.rpow_mul hT.le, neg_one_mul] at hpow
  exact hjen.trans hpow

private lemma limsup_le_of_transient_bound {f : ℝ → ℝ} {M K e S : ℝ}
    (he : 0 < e) (hS : 0 < S) (hf_nn : ∀ T > 0, 0 ≤ f T)
    (hf_le : ∀ T > 0, f T ≤ M + K * (T ^ (-e) + T ^ (-S))) :
    Filter.limsup f Filter.atTop ≤ M := by
  have hlim : Tendsto (fun T ↦ M + K * (T ^ (-e) + T ^ (-S))) Filter.atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_rpow_neg_atTop he).add (tendsto_rpow_neg_atTop hS)).const_mul K)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ hf_nn _ hT)
  exact (Filter.limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
    hf_le _ hT) hcob hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-- Finite-horizon `m`-uniform zero-mean 3D `Q_{0,m}` bound (`m > 2`, `\label{um3}`–`\label{um5}`).
-/
theorem exists_timeAvg_threeDimNormQ_zero_le_of_zeroMean :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            (∀ t ∈ Set.Icc 0 T, IsPeriodicZeroMean 1 (u t)) →
              timeAvg T (fun t ↦ threeDimNormQ 0 m (u t)) ≤
                C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                    P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                    P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^
                    (9 * (m - 2) / (5 * (2 * m - 3))) *
                  (P.activityParam ^ 2) ^ ((m + 3) / (5 * (2 * m - 3))) +
                  K * (T ^ (-e) + T ^ (-S)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_threeDimNormQ_zero_le_of_zeroMean
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_timeAvg_threeDimNormQ_two_one_le
  let M_C₂ : ℝ := max C₂ 1
  refine ⟨C₁ * M_C₂, by positivity, fun {m} hm ↦ ?_⟩
  let p_m : ℝ := 9 * (m - 2) / (5 * (2 * m - 3))
  let q_m : ℝ := (m + 3) / (5 * (2 * m - 3))
  have hden : 0 < 2 * m - 3 := by linarith
  have hp_pos : 0 < p_m := div_pos (by linarith) (by linarith)
  have hq_pos : 0 < q_m := div_pos (by linarith) (by linarith)
  have hpq : p_m + q_m = 1 := by
    dsimp [p_m, q_m]; rw [← add_div, div_eq_one_iff_eq (by positivity)]; ring
  have hp_le1 : p_m ≤ 1 := by linarith
  refine ⟨min (p_m / 3) q_m, lt_min (by positivity) hq_pos, 1, le_rfl,
    fun {P U} hU {u p_f} hsol ↦ ?_⟩
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := hC₂ hU hsol
  obtain ⟨K, hK_nn, hbd⟩ := timeAvg_prod_q21_l4_le hU hsol hC₂_pos hK₂_nn hK₂ hp_pos hq_pos hpq
  refine ⟨C₁ * K, mul_nonneg hC₁_pos.le hK_nn, fun {T} hT hsub hzm ↦ ?_⟩
  have hprod_c : ContinuousOn (fun t ↦ threeDimNormQ 2 1 (u t) ^ p_m *
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ q_m) (Set.Icc 0 T) :=
    ((continuousOn_threeDimNormQ_two_one hU hsol hsub).rpow_const fun _ _ ↦ Or.inr hp_pos.le).mul
      ((continuousOn_l4_three hU hsol hsub).rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hmono := timeAvg_mono hT
    ((continuousOn_threeDimNormQ_zero hU hsol hm hsub).intervalIntegrable_of_Icc hT.le)
    ((hprod_c.const_mul C₁).intervalIntegrable_of_Icc hT.le) fun t ht ↦ by
    simpa only [mul_assoc] using hC₁ hm (u t) (hzm t ht) ((hsol.u_spatial_smooth t (hsub ht)).of_le
      (by simp))
  rw [timeAvg_const_mul] at hmono
  have hC₂_bd : C₂ ^ p_m ≤ M_C₂ :=
    (Real.rpow_le_rpow hC₂_pos.le (le_max_left _ _) hp_pos.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hp_le1).trans_eq (Real.rpow_one _))
  have hM_nn : 0 ≤ (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p_m *
      (P.activityParam ^ 2) ^ q_m := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  have hstep := hmono.trans (mul_le_mul_of_nonneg_left (hbd hT hsub) hC₁_pos.le)
  have hmain : C₁ * (C₂ ^ p_m * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p_m *
      (P.activityParam ^ 2) ^ q_m) ≤
      C₁ * M_C₂ * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p_m *
      (P.activityParam ^ 2) ^ q_m := by
    have := mul_le_mul_of_nonneg_right hC₂_bd hM_nn
    nlinarith [hC₁_pos]
  rw [Real.rpow_neg_one]; linarith

/-- Finite-horizon `m`-uniform arbitrary-mean 3D `Q_{0,m}` bound (`m > 2`,
`\label{um3}`–`\label{um5}`). -/
theorem exists_timeAvg_threeDimNormQ_zero_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ threeDimNormQ 0 m (u t)) ≤
              C * ((P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                  P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                  P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^
                  (9 * (m - 2) / (5 * (2 * m - 3))) *
                (P.activityParam ^ 2) ^ ((m + 3) / (5 * (2 * m - 3))) +
                (P.activityParam ^ 2) ^ (m / (2 * (2 * m - 3)))) +
                K * (T ^ (-e) + T ^ (-S)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_threeDimNormQ_zero_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_timeAvg_threeDimNormQ_two_one_le
  let M_C₂ : ℝ := max C₂ 1
  refine ⟨C₁ * M_C₂, by positivity, fun {m} hm ↦ ?_⟩
  let p_m : ℝ := 9 * (m - 2) / (5 * (2 * m - 3))
  let q_m : ℝ := (m + 3) / (5 * (2 * m - 3))
  let r_m : ℝ := m / (2 * (2 * m - 3))
  have hden : 0 < 2 * m - 3 := by linarith
  have hp_pos : 0 < p_m := div_pos (by linarith) (by linarith)
  have hq_pos : 0 < q_m := div_pos (by linarith) (by linarith)
  have hr_pos : 0 < r_m := div_pos (by linarith) (by linarith)
  have hpq : p_m + q_m = 1 := by
    dsimp [p_m, q_m]; rw [← add_div, div_eq_one_iff_eq (by positivity)]; ring
  have hp_le1 : p_m ≤ 1 := by linarith
  have hq_le1 : q_m ≤ 1 := by linarith
  have hr_le1 : r_m ≤ 1 := by dsimp [r_m]; rw [div_le_one (by linarith)]; linarith
  let e₀ : ℝ := min (p_m / 3) q_m
  let e : ℝ := min e₀ r_m
  have he₀_pos : 0 < e₀ := lt_min (by positivity) hq_pos
  have he_pos : 0 < e := lt_min he₀_pos hr_pos
  refine ⟨e, he_pos, 1, le_rfl, fun {P U} hU {u p_f} hsol ↦ ?_⟩
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := hC₂ hU hsol
  obtain ⟨K₁, hK₁_nn, hbd₁⟩ := timeAvg_prod_q21_l4_le hU hsol hC₂_pos hK₂_nn hK₂ hp_pos hq_pos hpq
  let K_r := (sobolevH 0 (u 0) / P.Re_β) ^ r_m
  have hKr_nn : 0 ≤ K_r := Real.rpow_nonneg (div_nonneg (sobolevH_nonneg 0 (u 0)) P.Re_β_pos.le) _
  refine ⟨C₁ * (2 * K₁ + K_r),
    mul_nonneg hC₁_pos.le (add_nonneg (mul_nonneg zero_le_two hK₁_nn) hKr_nn),
    fun {T} hT hsub ↦ ?_⟩
  have hl4_c := continuousOn_l4_three hU hsol hsub
  have hprod_c : ContinuousOn (fun t ↦ threeDimNormQ 2 1 (u t) ^ p_m *
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ q_m) (Set.Icc 0 T) :=
    ((continuousOn_threeDimNormQ_two_one hU hsol hsub).rpow_const fun _ _ ↦ Or.inr hp_pos.le).mul
      (hl4_c.rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hr_c : ContinuousOn (fun t ↦ (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ r_m)
      (Set.Icc 0 T) := hl4_c.rpow_const fun _ _ ↦ Or.inr hr_pos.le
  have hsum_c : ContinuousOn (fun t ↦ threeDimNormQ 2 1 (u t) ^ p_m *
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ q_m +
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ r_m) (Set.Icc 0 T) :=
    hprod_c.add hr_c
  have hmono := timeAvg_mono hT
    ((continuousOn_threeDimNormQ_zero hU hsol hm hsub).intervalIntegrable_of_Icc hT.le)
    ((hsum_c.const_mul C₁).intervalIntegrable_of_Icc hT.le) fun t ht ↦ by
    simpa only [mul_assoc] using hC₁ hm (u t) (hsol.u_periodic t (hsub ht))
      ((hsol.u_spatial_smooth t (hsub ht)).of_le (by simp))
  rw [timeAvg_const_mul, timeAvg_add (hprod_c.intervalIntegrable_of_Icc hT.le)
    (hr_c.intervalIntegrable_of_Icc hT.le)] at hmono
  have hbd₂ := timeAvg_l4_rpow_le hU hsol hr_pos hr_le1 hT hsub
  have htr1 : T ^ (-e₀) + T⁻¹ ≤ 2 * (T ^ (-e) + T⁻¹) := by
    have hle1 : T ^ (-e₀) ≤ T ^ (-e) + T⁻¹ := by
      simpa only [Real.rpow_neg_one] using
        rpow_neg_le_add_mh (e := e) (r := e₀) (S := 1) (min_le_left _ _)
          ((min_le_right _ _).trans hq_le1) hT
    linarith [Real.rpow_nonneg hT.le (-e), inv_nonneg.mpr hT.le]
  have htr2 : T ^ (-r_m) ≤ T ^ (-e) + T⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      rpow_neg_le_add_mh (e := e) (r := r_m) (S := 1) (min_le_right _ _) hr_le1 hT
  have hC₂_bd : C₂ ^ p_m ≤ M_C₂ :=
    (Real.rpow_le_rpow hC₂_pos.le (le_max_left _ _) hp_pos.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hp_le1).trans_eq (Real.rpow_one _))
  have hM_nn : 0 ≤ (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p_m *
      (P.activityParam ^ 2) ^ q_m := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  have h1 := (hbd₁ hT hsub).trans (add_le_add_right (by
    calc K₁ * (T ^ (-e₀) + T⁻¹) ≤ K₁ * (2 * (T ^ (-e) + T⁻¹)) :=
          mul_le_mul_of_nonneg_left htr1 hK₁_nn
      _ = (2 * K₁) * (T ^ (-e) + T⁻¹) := by ring) _)
  have h2 := hbd₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left htr2 hKr_nn) _)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₁_pos.le
  have hC₂_mul := mul_le_mul_of_nonneg_right hC₂_bd hM_nn
  have hMC₂ : (P.activityParam ^ 2) ^ r_m ≤ M_C₂ * (P.activityParam ^ 2) ^ r_m :=
    le_mul_of_one_le_left (Real.rpow_nonneg (sq_nonneg _) _) (le_max_right _ _)
  rw [Real.rpow_neg_one]
  nlinarith [hC₁_pos]

/-- Unconditional asymptotic zero-mean `Q_{0,m}` bound (`m > 2`). -/
theorem exists_limsup_timeAvg_threeDimNormQ_zero_le_of_zeroMean :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          (∀ t ∈ Set.Ici (0 : ℝ), IsPeriodicZeroMean 1 (u t)) →
          ∀ {m : ℝ}, 2 < m →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 0 m (u t))) Filter.atTop ≤
              C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                  P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                  P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^
                  (9 * (m - 2) / (5 * (2 * m - 3))) *
                (P.activityParam ^ 2) ^ ((m + 3) / (5 * (2 * m - 3))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_threeDimNormQ_zero_le_of_zeroMean
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub hzm {m} hm ↦ ?_⟩
  obtain ⟨e, he_pos, S, hS, hbd⟩ := hC hm
  obtain ⟨K, _, hK⟩ := hbd hU hsol
  exact limsup_le_of_transient_bound he_pos (lt_of_lt_of_le zero_lt_one hS)
    (fun T hT ↦ timeAvg_nonneg hT fun _ _ ↦ threeDimNormQ_nonneg 0 m _)
    (fun T hT ↦ hK hT (fun _ hτ ↦ hsub hτ.1) fun _ hτ ↦ hzm _ hτ.1)

/-- Unconditional asymptotic arbitrary-mean `Q_{0,m}` bound (`m > 2`). -/
theorem exists_limsup_timeAvg_threeDimNormQ_zero_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          ∀ {m : ℝ}, 2 < m →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 0 m (u t))) Filter.atTop ≤
              C * ((P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                  P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                  P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^
                  (9 * (m - 2) / (5 * (2 * m - 3))) *
                (P.activityParam ^ 2) ^ ((m + 3) / (5 * (2 * m - 3))) +
                (P.activityParam ^ 2) ^ (m / (2 * (2 * m - 3)))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_threeDimNormQ_zero_le
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub {m} hm ↦ ?_⟩
  obtain ⟨e, he_pos, S, hS, hbd⟩ := hC hm
  obtain ⟨K, _, hK⟩ := hbd hU hsol
  exact limsup_le_of_transient_bound he_pos (lt_of_lt_of_le zero_lt_one hS)
    (fun T hT ↦ timeAvg_nonneg hT fun _ _ ↦ threeDimNormQ_nonneg 0 m _)
    (fun T hT ↦ hK hT (fun _ hτ ↦ hsub hτ.1))

private lemma m21_le_three_dominant {P : DimensionlessITT}
    (hα : 1 ≤ P.α₀) (hA : 1 ≤ P.activityParam) (hν : 1 ≤ P.Re_ν) :
    P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν ≤
      3 * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) := by
  have hle1 : ∀ {x e : ℝ}, 1 ≤ x → e ≤ 1 → x ^ e ≤ x := fun hx he ↦
    (Real.rpow_le_rpow_of_exponent_le hx he).trans_eq (Real.rpow_one _)
  have hν23 : P.Re_ν ^ (2 / 3 : ℝ) ≤ P.Re_ν ^ (7 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hν (by norm_num)
  have hν17 : P.Re_ν ≤ P.Re_ν ^ (7 / 3 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hν (by norm_num : (1 : ℝ) ≤ 7 / 3)).trans_eq'
      (Real.rpow_one P.Re_ν)
  have hα23 := hle1 hα (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hα13 := hle1 hα (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hA13 := hle1 hA (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hA23 := hle1 hA (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos
  have ht2 : P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) ≤
      P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by gcongr
  have ht3 : P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν ≤
      P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by gcongr
  linarith

/-- Dominant-parameters `\mathcal{A}_0`-restored asymptotic `Q_{0,m}` bound (`m > 2`). -/
theorem exists_limsup_timeAvg_threeDimNormQ_zero_le_of_one_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ → 1 ≤ P.activityParam → 1 ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          ∀ {m : ℝ}, 2 < m →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 0 m (u t))) Filter.atTop ≤
              C * P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) *
                (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^
                  (9 * (m - 2) / (5 * (2 * m - 3))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_threeDimNormQ_zero_le
  refine ⟨4 * C, by positivity, fun {P U} hU hα1 hA1 hν1 {u p} hsol hsub {m} hm ↦ ?_⟩
  let p_m : ℝ := 9 * (m - 2) / (5 * (2 * m - 3))
  let q_m : ℝ := (m + 3) / (5 * (2 * m - 3))
  let r_m : ℝ := m / (2 * (2 * m - 3))
  have hden : 0 < 2 * m - 3 := by linarith
  have hp_pos : 0 < p_m := div_pos (by linarith) (by linarith)
  have hq_pos : 0 < q_m := div_pos (by linarith) (by linarith)
  have hpq : p_m + q_m = 1 := by
    dsimp [p_m, q_m]; rw [← add_div, div_eq_one_iff_eq (by positivity)]; ring
  have hp_le1 : p_m ≤ 1 := by linarith
  have hA_nn := P.activityParam_pos.le
  have hdom_nn : 0 ≤ P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  have hm21 := m21_le_three_dominant hα1 hA1 hν1
  have hm21_pow := Real.rpow_le_rpow (by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity) hm21 hp_pos.le
  rw [Real.mul_rpow (by norm_num) hdom_nn] at hm21_pow
  have h3_bd : (3 : ℝ) ^ p_m ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hp_le1).trans_eq
      (Real.rpow_one 3)
  have hA2_q : (P.activityParam ^ 2) ^ q_m =
      P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) := by
    rw [← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA_nn]
    congr 1; dsimp [q_m]; ring
  have ht1 : (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p_m *
      (P.activityParam ^ 2) ^ q_m ≤
      3 * (P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) *
        (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ p_m) := by
    have h1 := hm21_pow.trans (mul_le_mul_of_nonneg_right h3_bd (Real.rpow_nonneg hdom_nn _))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (sq_nonneg P.activityParam) q_m)
    rw [hA2_q] at h2 ⊢; refine h2.trans_eq ?_; ring
  have ht2 : (P.activityParam ^ 2) ^ r_m ≤
      P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) *
        (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ p_m := by
    have hr_eq : (P.activityParam ^ 2) ^ r_m = P.activityParam ^ (m / (2 * m - 3)) := by
      rw [← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA_nn]
      congr 1; dsimp [r_m]; field_simp
    have hexp_le : m / (2 * m - 3) ≤ 2 * (m + 3) / (5 * (2 * m - 3)) + p_m := by
      dsimp [p_m]; rw [← add_div, div_le_div_iff₀ hden (by linarith)]; nlinarith
    have hAp_le : P.activityParam ^ (m / (2 * m - 3)) ≤
        P.activityParam ^ (2 * (m + 3) / (5 * (2 * m - 3))) * P.activityParam ^ p_m := by
      rw [← Real.rpow_add P.activityParam_pos]
      exact Real.rpow_le_rpow_of_exponent_le hA1 hexp_le
    have hA_dom : P.activityParam ^ p_m ≤
        (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ p_m := by
      have h1 : P.activityParam ≤ P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
        have : 1 ≤ P.α₀ * P.Re_ν ^ (7 / 3 : ℝ) :=
          one_le_mul_of_one_le_of_one_le hα1 (Real.one_le_rpow hν1 (by norm_num))
        nlinarith [P.activityParam_pos]
      exact Real.rpow_le_rpow hA_nn h1 hp_pos.le
    rw [hr_eq]
    exact hAp_le.trans (mul_le_mul_of_nonneg_left hA_dom (Real.rpow_nonneg hA_nn _))
  have hlim := hC hU hsol hsub hm
  nlinarith [hC_pos]

/-- Finite-horizon zero-mean 3D `\|u\|_\infty` bound. -/
theorem exists_timeAvg_unitSupNorm_three_le_of_zeroMean :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          (∀ t ∈ Set.Icc 0 T, IsPeriodicZeroMean 1 (u t)) →
            timeAvg T (fun t ↦ unitSupNorm (u t)) ≤
              C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                  P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                  P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ (9 / 10 : ℝ) *
                (P.activityParam ^ 2) ^ (1 / 10 : ℝ) + K * (T ^ (-(1 / 10 : ℝ)) + T⁻¹) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitSupNorm_three_le_of_zeroMean
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_timeAvg_threeDimNormQ_two_one_le
  refine ⟨C₁ * C₂ ^ (9 / 10 : ℝ), by positivity, fun {P U} hU {u p_f} hsol ↦ ?_⟩
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := hC₂ hU hsol
  obtain ⟨K, hK_nn, hbd⟩ := timeAvg_prod_q21_l4_le hU hsol hC₂_pos hK₂_nn hK₂
    (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  refine ⟨C₁ * K, mul_nonneg hC₁_pos.le hK_nn, fun {T} hT hsub hzm ↦ ?_⟩
  have hprod_c : ContinuousOn (fun t ↦ threeDimNormQ 2 1 (u t) ^ (9 / 10 : ℝ) *
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ (1 / 10 : ℝ)) (Set.Icc 0 T) :=
    ((continuousOn_threeDimNormQ_two_one hU hsol hsub).rpow_const
        fun _ _ ↦ Or.inr (by norm_num)).mul
      ((continuousOn_l4_three hU hsol hsub).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hmono := timeAvg_mono hT
    ((hsol.continuousOn_unitSupNorm hU hsub).intervalIntegrable_of_Icc hT.le)
    ((hprod_c.const_mul C₁).intervalIntegrable_of_Icc hT.le) fun t ht ↦ by
    simpa only [mul_assoc] using hC₁ (u t) (hzm t ht) ((hsol.u_spatial_smooth t (hsub ht)).of_le
      (by simp))
  rw [timeAvg_const_mul] at hmono
  have hmin : min ((9 / 10 : ℝ) / 3) (1 / 10) = 1 / 10 := by norm_num
  rw [hmin] at hbd
  exact (hmono.trans (mul_le_mul_of_nonneg_left (hbd hT hsub) hC₁_pos.le)).trans_eq (by ring)

/-- Finite-horizon arbitrary-mean 3D `\|u\|_\infty` bound. -/
theorem exists_timeAvg_unitSupNorm_three_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ unitSupNorm (u t)) ≤
            C * ((P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ (9 / 10 : ℝ) *
              (P.activityParam ^ 2) ^ (1 / 10 : ℝ) +
              (P.activityParam ^ 2) ^ (1 / 4 : ℝ)) + K * (T ^ (-(1 / 10 : ℝ)) + T⁻¹) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitSupNorm_three_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_timeAvg_threeDimNormQ_two_one_le
  refine ⟨C₁ * max (C₂ ^ (9 / 10 : ℝ)) 1, by positivity, fun {P U} hU {u p_f} hsol ↦ ?_⟩
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := hC₂ hU hsol
  obtain ⟨K₁, hK₁_nn, hbd₁⟩ := timeAvg_prod_q21_l4_le hU hsol hC₂_pos hK₂_nn hK₂
    (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  let K_r := (sobolevH 0 (u 0) / P.Re_β) ^ (1 / 4 : ℝ)
  have hKr_nn : 0 ≤ K_r := Real.rpow_nonneg (div_nonneg (sobolevH_nonneg 0 (u 0)) P.Re_β_pos.le) _
  refine ⟨C₁ * (K₁ + K_r), mul_nonneg hC₁_pos.le (add_nonneg hK₁_nn hKr_nn),
    fun {T} hT hsub ↦ ?_⟩
  have hl4_c := continuousOn_l4_three hU hsol hsub
  have hprod_c : ContinuousOn (fun t ↦ threeDimNormQ 2 1 (u t) ^ (9 / 10 : ℝ) *
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ (1 / 10 : ℝ)) (Set.Icc 0 T) :=
    ((continuousOn_threeDimNormQ_two_one hU hsol hsub).rpow_const
        fun _ _ ↦ Or.inr (by norm_num)).mul
      (hl4_c.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hr_c : ContinuousOn (fun t ↦ (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ))
      (Set.Icc 0 T) := hl4_c.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hsum_c : ContinuousOn (fun t ↦ threeDimNormQ 2 1 (u t) ^ (9 / 10 : ℝ) *
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ (1 / 10 : ℝ) +
      (∫ x in unitPeriodicBox 3, ‖u t x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) (Set.Icc 0 T) :=
    hprod_c.add hr_c
  have hmono := timeAvg_mono hT
    ((hsol.continuousOn_unitSupNorm hU hsub).intervalIntegrable_of_Icc hT.le)
    ((hsum_c.const_mul C₁).intervalIntegrable_of_Icc hT.le) fun t ht ↦ by
    simpa only [mul_assoc] using hC₁ (u t) (hsol.u_periodic t (hsub ht))
      ((hsol.u_spatial_smooth t (hsub ht)).of_le (by simp))
  rw [timeAvg_const_mul, timeAvg_add (hprod_c.intervalIntegrable_of_Icc hT.le)
    (hr_c.intervalIntegrable_of_Icc hT.le)] at hmono
  have hmin : min ((9 / 10 : ℝ) / 3) (1 / 10) = 1 / 10 := by norm_num
  rw [hmin] at hbd₁
  have hbd₂ := timeAvg_l4_rpow_le hU hsol (r := 1 / 4) (by norm_num) (by norm_num) hT hsub
  have htr : T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-(1 / 10 : ℝ)) + T⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      rpow_neg_le_add_mh (e := 1 / 10) (r := 1 / 4) (S := 1) (by norm_num) (by norm_num) hT
  have h1 := hbd₁ hT hsub
  have h2 := hbd₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left htr hKr_nn) _)
  have hM_nn : 0 ≤ (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ (9 / 10 : ℝ) *
      (P.activityParam ^ 2) ^ (1 / 10 : ℝ) := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  have hC₂_m := mul_le_mul_of_nonneg_right (le_max_left (C₂ ^ (9 / 10 : ℝ)) 1) hM_nn
  have hMC₂ : (P.activityParam ^ 2) ^ (1 / 4 : ℝ) ≤
      max (C₂ ^ (9 / 10 : ℝ)) 1 * (P.activityParam ^ 2) ^ (1 / 4 : ℝ) :=
    le_mul_of_one_le_left (Real.rpow_nonneg (sq_nonneg _) _) (le_max_right _ _)
  nlinarith [hC₁_pos]

/-- Unconditional asymptotic zero-mean 3D `\|u\|_\infty` bound. -/
theorem exists_limsup_timeAvg_unitSupNorm_three_le_of_zeroMean :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          (∀ t ∈ Set.Ici (0 : ℝ), IsPeriodicZeroMean 1 (u t)) →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ unitSupNorm (u t))) Filter.atTop ≤
            C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ (9 / 10 : ℝ) *
              (P.activityParam ^ 2) ^ (1 / 10 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_unitSupNorm_three_le_of_zeroMean
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub hzm ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hC hU hsol
  exact limsup_le_of_transient_bound (e := 1 / 10) (S := 1) (by norm_num) zero_lt_one
    (fun T hT ↦ timeAvg_nonneg hT fun _ _ ↦ unitSupNorm_nonneg _)
    (fun T hT ↦ by
      rw [Real.rpow_neg_one]
      exact hK hT (fun _ hτ ↦ hsub hτ.1) fun _ hτ ↦ hzm _ hτ.1)

/-- Unconditional asymptotic arbitrary-mean 3D `\|u\|_\infty` bound. -/
theorem exists_limsup_timeAvg_unitSupNorm_three_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ unitSupNorm (u t))) Filter.atTop ≤
            C * ((P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ (9 / 10 : ℝ) *
              (P.activityParam ^ 2) ^ (1 / 10 : ℝ) +
              (P.activityParam ^ 2) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_unitSupNorm_three_le
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hC hU hsol
  exact limsup_le_of_transient_bound (e := 1 / 10) (S := 1) (by norm_num) zero_lt_one
    (fun T hT ↦ timeAvg_nonneg hT fun _ _ ↦ unitSupNorm_nonneg _)
    (fun T hT ↦ by simpa only [Real.rpow_neg_one] using hK hT (fun _ hτ ↦ hsub hτ.1))

/-- Dominant-parameters `\mathcal{A}_0`-restored asymptotic 3D `\|u\|_\infty` bound. -/
theorem exists_limsup_timeAvg_unitSupNorm_three_le_of_one_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ → 1 ≤ P.activityParam → 1 ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ unitSupNorm (u t))) Filter.atTop ≤
            C * P.activityParam ^ (1 / 5 : ℝ) *
              (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ (9 / 10 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_unitSupNorm_three_le
  refine ⟨4 * C, by positivity, fun {P U} hU hα1 hA1 hν1 {u p} hsol hsub ↦ ?_⟩
  have hA_nn := P.activityParam_pos.le
  have hdom_nn : 0 ≤ P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  have hm21 := Real.rpow_le_rpow (by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity)
    (m21_le_three_dominant hα1 hA1 hν1) (by norm_num : (0 : ℝ) ≤ 9 / 10)
  rw [Real.mul_rpow (by norm_num) hdom_nn] at hm21
  have h3_bd : (3 : ℝ) ^ (9 / 10 : ℝ) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)).trans_eq
      (Real.rpow_one 3)
  have hA2_10 : (P.activityParam ^ 2) ^ (1 / 10 : ℝ) = P.activityParam ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA_nn]; norm_num
  have ht1 : (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
      P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
      P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ (9 / 10 : ℝ) *
      (P.activityParam ^ 2) ^ (1 / 10 : ℝ) ≤
      3 * (P.activityParam ^ (1 / 5 : ℝ) *
        (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ (9 / 10 : ℝ)) := by
    have h1 := hm21.trans (mul_le_mul_of_nonneg_right h3_bd (Real.rpow_nonneg hdom_nn _))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (sq_nonneg P.activityParam) (1 / 10))
    rw [hA2_10] at h2 ⊢; refine h2.trans_eq ?_; ring
  have ht2 : (P.activityParam ^ 2) ^ (1 / 4 : ℝ) ≤
      P.activityParam ^ (1 / 5 : ℝ) *
        (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ (9 / 10 : ℝ) := by
    have hr_eq : (P.activityParam ^ 2) ^ (1 / 4 : ℝ) = P.activityParam ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA_nn]; norm_num
    have hAp_le : P.activityParam ^ (1 / 2 : ℝ) ≤
        P.activityParam ^ (1 / 5 : ℝ) * P.activityParam ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add P.activityParam_pos]
      exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    have hA_dom : P.activityParam ^ (9 / 10 : ℝ) ≤
        (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ (9 / 10 : ℝ) := by
      have h1 : P.activityParam ≤ P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
        have : 1 ≤ P.α₀ * P.Re_ν ^ (7 / 3 : ℝ) :=
          one_le_mul_of_one_le_of_one_le hα1 (Real.one_le_rpow hν1 (by norm_num))
        nlinarith [P.activityParam_pos]
      exact Real.rpow_le_rpow hA_nn h1 (by norm_num)
    rw [hr_eq]
    exact hAp_le.trans (mul_le_mul_of_nonneg_left hA_dom (Real.rpow_nonneg hA_nn _))
  have hlim := hC hU hsol hsub
  nlinarith [hC_pos]

/-! ### 3. Three-Dimensional Dynamic Inverse Length Scales -/

private lemma invLengthScale_nonneg {d : ℕ} {L ν : ℝ} (hL : 0 ≤ L) (hν : 0 ≤ ν) (n : ℕ)
    (m : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ invLengthScale L ν n m u := by
  rw [invLengthScale_apply]
  exact mul_nonneg (inv_nonneg.mpr hL)
    (Real.rpow_nonneg (dimlessNormF_nonneg hL hν n m u) _)

private lemma limsup_invLengthScale_three_of_timeAvg_bound {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    (hsub : Set.Ici (0 : ℝ) ⊆ U) {n : ℕ} {m M K e S : ℝ} (hm : 0 < m)
    (hden : (3 : ℝ) < 2 * m * ((n : ℝ) + 1)) (hM_pos : 0 < M) (he : 0 < e) (hS : 0 < S)
    (havg : ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
      timeAvg T (fun t ↦ threeDimNormQ n m (u t)) ≤ M + K * (T ^ (-e) + T ^ (-S))) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ n m (u t)))
        Filter.atTop ≤
      P.Re_ν ^ (1 / ((n : ℝ) + 1)) * M ^ (1 / (((n : ℝ) + 1) * scalingExponent n m 3)) := by
  have hden3 : ((3 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; exact hden
  have hα_pos : 0 < scalingExponent n m 3 := scalingExponent_pos hm hden3
  let r : ℝ := 1 / (((n : ℝ) + 1) * scalingExponent n m 3)
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  let B : ℝ → ℝ := fun T ↦ P.Re_ν ^ (1 / ((n : ℝ) + 1)) * (M + K * (T ^ (-e) + T ^ (-S))) ^ r
  have htr : Tendsto (fun T : ℝ ↦ M + K * (T ^ (-e) + T ^ (-S))) Filter.atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_rpow_neg_atTop he).add (tendsto_rpow_neg_atTop hS)).const_mul K)
  have hlim : Tendsto B Filter.atTop (𝓝 (P.Re_ν ^ (1 / ((n : ℝ) + 1)) * M ^ r)) :=
    ((Real.continuousAt_rpow_const M r (Or.inl hM_pos.ne')).tendsto.comp htr).const_mul _
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ n m (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ timeAvg_nonneg hT fun _ _ ↦
        invLengthScale_nonneg zero_le_one (inv_nonneg.mpr P.Re_ν_pos.le) n m _)
  calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ n m (u t)))
        Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hIcc : Set.Icc 0 T ⊆ U := fun _ hτ ↦ hsub hτ.1
        have hls := timeAvg_invLengthScale_three_le (inv_pos.mpr P.Re_ν_pos) hT hm hden
          (hsol.continuousOn_unitLpNorm_iteratedGradHSNorm hU hm hIcc n)
        rw [inv_inv] at hls
        exact hls.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (timeAvg_nonneg hT fun _ _ ↦ threeDimNormQ_nonneg n m _) (havg hT hIcc) hr_nn)
          (Real.rpow_nonneg P.Re_ν_pos.le _))
    _ = P.Re_ν ^ (1 / ((n : ℝ) + 1)) * M ^ r := hlim.limsup_eq

/-- Finite-horizon 3D inverse length scale at `(n = 1, m = 1)`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_invLengthScale_three_one_one_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {T : ℝ} (hT : 0 < T) (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 1 1 (u t)) ≤
      P.Re_ν ^ (1 / 2 : ℝ) * (timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t))) ^ (1 / 4 : ℝ) := by
  have hls := timeAvg_invLengthScale_three_le (n := 1) (m := 1) (inv_pos.mpr P.Re_ν_pos) hT
    one_pos (by norm_num) (hsol.continuousOn_unitLpNorm_iteratedGradHSNorm hU one_pos hsub 1)
  rw [inv_inv, scalingExponent_one_one_three] at hls
  norm_num at hls ⊢
  exact hls

/-- Asymptotic 3D inverse length scale at `(n = 1, m = 1)`:
`\limsup_{T \to \infty} \langle \ell_{1,1,3}^{-1} \rangle_T \le
\alpha_0^{1/4} \mathcal{A}_0^{1/4} \mathrm{Re}_\nu^{3/4}`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_invLengthScale_three_one_one_le
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 1 1 (u t))) Filter.atTop ≤
      P.α₀ ^ (1 / 4 : ℝ) * P.activityParam ^ (1 / 4 : ℝ) * P.Re_ν ^ (3 / 4 : ℝ) := by
  have hM_pos : 0 < P.α₀ * P.activityParam * P.Re_ν :=
    mul_pos (mul_pos P.α₀_pos P.activityParam_pos) P.Re_ν_pos
  have hlim := limsup_invLengthScale_three_of_timeAvg_bound hU hsol hsub (n := 1) (m := 1)
    one_pos (by norm_num) hM_pos zero_lt_one zero_lt_one (K := P.Re_ν * sobolevH 0 (u 0))
    fun {T} hT hIcc ↦ by
      have h1 := hsol.timeAvg_threeDimNormQ_one_one_le hU hT hIcc
      have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
        max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax P.Re_ν_pos.le) hT.le
      have htr : P.Re_ν * sobolevH 0 (u 0) / T ≤ P.Re_ν * sobolevH 0 (u 0) * (T ^ (-1 : ℝ) +
          T ^ (-1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg_one]
        linarith [mul_nonneg (mul_nonneg P.Re_ν_pos.le (sobolevH_nonneg 0 (u 0)))
          (inv_nonneg.mpr hT.le)]
      linarith
  rw [scalingExponent_one_one_three] at hlim
  refine hlim.trans_eq ?_
  have h24 : (1 : ℝ) / ((1 : ℕ) + 1) = 1 / 2 := by norm_num
  have h14 : 1 / (((1 : ℕ) + 1 : ℝ) * 2) = 1 / 4 := by norm_num
  rw [h24, h14, Real.mul_rpow (mul_pos P.α₀_pos P.activityParam_pos).le P.Re_ν_pos.le,
    Real.mul_rpow P.α₀_pos.le P.activityParam_pos.le,
    ← mul_assoc _ _ (P.Re_ν ^ (1 / 4 : ℝ)), mul_comm (P.Re_ν ^ (1 / 2 : ℝ)), mul_assoc,
    ← Real.rpow_add P.Re_ν_pos]
  norm_num

/-- Unconditional asymptotic 3D inverse length-scale bound at `(n = 2, m = 1)`. -/
theorem exists_limsup_timeAvg_invLengthScale_three_two_one_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 2 1 (u t)))
              Filter.atTop ≤
            C * P.Re_ν ^ (1 / 3 : ℝ) *
              (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_threeDimNormQ_two_one_le
  refine ⟨C ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hC_pos _, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, hK_nn, hK⟩ := hC hU hsol
  let M₂₁ : ℝ := P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
    P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
    P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν
  have hM₂₁_pos : 0 < M₂₁ := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; dsimp [M₂₁]; positivity
  have hlim := limsup_invLengthScale_three_of_timeAvg_bound hU hsol hsub (n := 2) (m := 1)
    one_pos (by norm_num) (mul_pos hC_pos hM₂₁_pos) (by norm_num : (0 : ℝ) < 1 / 3) zero_lt_one
    (K := 2 * K) fun {T} hT hIcc ↦ by
      have hbd := hK hT hIcc
      have h23 : T ^ (-(2 / 3 : ℝ)) ≤ T ^ (-(1 / 3 : ℝ)) + T⁻¹ := by
        simpa only [Real.rpow_neg_one] using
          rpow_neg_le_add_mh (e := 1 / 3) (r := 2 / 3) (S := 1) (by norm_num) (by norm_num) hT
      have hsum : T ^ (-(1 / 3 : ℝ)) + T ^ (-(2 / 3 : ℝ)) + T⁻¹ ≤
          2 * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by linarith
      rw [Real.rpow_neg_one]
      linarith [mul_le_mul_of_nonneg_left hsum hK_nn]
  refine hlim.trans_eq ?_
  have hsc : scalingExponent 2 1 3 = 2 / 3 := by rw [scalingExponent_three]; norm_num
  have h13 : (1 : ℝ) / ((2 : ℕ) + 1) = 1 / 3 := by norm_num
  have h12 : 1 / (((2 : ℕ) + 1 : ℝ) * (2 / 3)) = 1 / 2 := by norm_num
  rw [hsc, h13, h12, Real.mul_rpow hC_pos.le hM₂₁_pos.le]
  ring

/-- Dominant-parameters `\mathcal{A}_0`-restored asymptotic 3D inverse length-scale bound at
`(n = 2, m = 1)`: `\mathrm{Re}_\nu^{1/3}(\alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu^{7/3})^{1/2} =
\alpha_0^{1/2} \mathcal{A}_0^{1/2} \mathrm{Re}_\nu^{3/2}`. -/
theorem exists_limsup_timeAvg_invLengthScale_three_two_one_le_of_one_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ → 1 ≤ P.activityParam → 1 ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 2 1 (u t)))
              Filter.atTop ≤
            C * P.α₀ ^ (1 / 2 : ℝ) * P.activityParam ^ (1 / 2 : ℝ) * P.Re_ν ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_invLengthScale_three_two_one_le
  refine ⟨C * 3 ^ (1 / 2 : ℝ), by positivity,
    fun {P U} hU hα1 hA1 hν1 {u p} hsol hsub ↦ ?_⟩
  have hdom_nn : 0 ≤ P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  have hm21 := Real.rpow_le_rpow (by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity)
    (m21_le_three_dominant hα1 hA1 hν1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (by norm_num) hdom_nn,
    Real.mul_rpow (mul_pos P.α₀_pos P.activityParam_pos).le (Real.rpow_nonneg P.Re_ν_pos.le _),
    Real.mul_rpow P.α₀_pos.le P.activityParam_pos.le, ← Real.rpow_mul P.Re_ν_pos.le] at hm21
  have hlim := (hC hU hsol hsub).trans (mul_le_mul_of_nonneg_left hm21
    (mul_nonneg hC_pos.le (Real.rpow_nonneg P.Re_ν_pos.le _)))
  refine hlim.trans_eq ?_
  have hν_eq : P.Re_ν ^ (1 / 3 : ℝ) * P.Re_ν ^ (7 / 3 * (1 / 2 : ℝ)) = P.Re_ν ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add P.Re_ν_pos]; congr 1; norm_num
  calc C * P.Re_ν ^ (1 / 3 : ℝ) *
        (3 ^ (1 / 2 : ℝ) *
          (P.α₀ ^ (1 / 2 : ℝ) * P.activityParam ^ (1 / 2 : ℝ) * P.Re_ν ^ (7 / 3 * (1 / 2 : ℝ))))
      = C * 3 ^ (1 / 2 : ℝ) * P.α₀ ^ (1 / 2 : ℝ) * P.activityParam ^ (1 / 2 : ℝ) *
          (P.Re_ν ^ (1 / 3 : ℝ) * P.Re_ν ^ (7 / 3 * (1 / 2 : ℝ))) := by ring
    _ = _ := by rw [hν_eq]

/-- Higher-order (`n \ge 2`, `m \ge 1`) asymptotic 3D inverse length-scale bound. -/
theorem exists_limsup_timeAvg_invLengthScale_three_higher_le {n m : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ n m (u t)))
              Filter.atTop ≤ M P := by
  obtain ⟨M_Q, hMQ_pos, e, he_pos, S, hS, hMQ⟩ := exists_timeAvg_threeDimNormQ_higher_le hn hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (3 : ℝ) < 2 * (m : ℝ) * ((n : ℝ) + 1) := by nlinarith
  refine ⟨fun P ↦ P.Re_ν ^ (1 / ((n : ℝ) + 1)) *
      M_Q P ^ (1 / (((n : ℝ) + 1) * scalingExponent n m 3)),
    fun P ↦ mul_pos (Real.rpow_pos_of_pos P.Re_ν_pos _)
      (Real.rpow_pos_of_pos (hMQ_pos P) _), fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hMQ hU hsol
  exact limsup_invLengthScale_three_of_timeAvg_bound hU hsol hsub hm_pos hden (hMQ_pos P) he_pos
    (lt_of_lt_of_le zero_lt_one hS) hK

/-- Unconditional `m`-uniform zero-order (`n = 0`, `m > 2`) asymptotic 3D inverse length-scale
bound. -/
theorem exists_limsup_timeAvg_invLengthScale_three_zero_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 0 m (u t)))
                Filter.atTop ≤
              C * P.Re_ν *
                ((P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                    P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                    P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^
                    (9 * (m - 2) / (5 * (2 * m - 3))) *
                  (P.activityParam ^ 2) ^ ((m + 3) / (5 * (2 * m - 3))) +
                  (P.activityParam ^ 2) ^ (m / (2 * (2 * m - 3)))) ^ ((2 * m - 3) / (2 * m)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_threeDimNormQ_zero_le
  let M_C : ℝ := max C 1
  refine ⟨M_C, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun {m} hm {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨e, he_pos, S, hS, hbd⟩ := hC hm
  obtain ⟨K, _, hK⟩ := hbd hU hsol
  have hm_pos : 0 < m := by linarith
  have hden : (3 : ℝ) < 2 * m * (((0 : ℕ) : ℝ) + 1) := by push_cast; linarith
  let M_base : ℝ := (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
    P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
    P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^
      (9 * (m - 2) / (5 * (2 * m - 3))) *
    (P.activityParam ^ 2) ^ ((m + 3) / (5 * (2 * m - 3))) +
    (P.activityParam ^ 2) ^ (m / (2 * (2 * m - 3)))
  have hM_base_pos : 0 < M_base := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos
    dsimp [M_base]; positivity
  have hlim := limsup_invLengthScale_three_of_timeAvg_bound hU hsol hsub hm_pos hden
    (mul_pos hC_pos hM_base_pos) he_pos (lt_of_lt_of_le zero_lt_one hS) hK
  have h10 : (1 : ℝ) / ((0 : ℕ) + 1) = 1 := by norm_num
  have hsc : 1 / (((0 : ℕ) + 1 : ℝ) * scalingExponent 0 m 3) = (2 * m - 3) / (2 * m) := by
    rw [scalingExponent_three]; push_cast; norm_num
  rw [h10, hsc, Real.rpow_one, Real.mul_rpow hC_pos.le hM_base_pos.le] at hlim
  have hC_bd : C ^ ((2 * m - 3) / (2 * m)) ≤ M_C :=
    (Real.rpow_le_rpow hC_pos.le (le_max_left _ _) (div_nonneg (by linarith) (by linarith))).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
        (div_le_one_of_le₀ (by linarith) (by linarith))).trans_eq (Real.rpow_one _))
  refine hlim.trans ?_
  calc P.Re_ν * (C ^ ((2 * m - 3) / (2 * m)) * M_base ^ ((2 * m - 3) / (2 * m)))
      ≤ P.Re_ν * (M_C * M_base ^ ((2 * m - 3) / (2 * m))) := by gcongr; exact P.Re_ν_pos.le
    _ = M_C * P.Re_ν * _ := by dsimp [M_base]; ring

/-- Dominant-parameters `\mathcal{A}_0`-restored `m`-uniform zero-order (`n = 0`, `m > 2`)
asymptotic 3D inverse length-scale bound. -/
theorem exists_limsup_timeAvg_invLengthScale_three_zero_le_of_one_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        1 ≤ P.α₀ → 1 ≤ P.activityParam → 1 ≤ P.Re_ν →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 0 m (u t)))
                Filter.atTop ≤
              C * P.Re_ν * P.activityParam ^ ((m + 3) / (5 * m)) *
                (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ (9 * (m - 2) / (10 * m)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_invLengthScale_three_zero_le
  refine ⟨4 * C, by positivity, fun {m} hm {P U} hU hα1 hA1 hν1 {u p} hsol hsub ↦ ?_⟩
  let p_m : ℝ := 9 * (m - 2) / (5 * (2 * m - 3))
  let q_m : ℝ := (m + 3) / (5 * (2 * m - 3))
  let r_m : ℝ := m / (2 * (2 * m - 3))
  let γ : ℝ := (2 * m - 3) / (2 * m)
  have hm_pos : 0 < m := by linarith
  have hden : 0 < 2 * m - 3 := by linarith
  have hp_pos : 0 < p_m := div_pos (by linarith) (by linarith)
  have hp_le1 : p_m ≤ 1 := by dsimp [p_m]; rw [div_le_one (by linarith)]; linarith
  have hγ_nn : 0 ≤ γ := div_nonneg hden.le (by linarith)
  have hγ_le1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one (by linarith)]; linarith
  have hA_nn := P.activityParam_pos.le
  have hdom_nn : 0 ≤ P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  have hm21 := m21_le_three_dominant hα1 hA1 hν1
  have hm21_pow := Real.rpow_le_rpow (by
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity)
    hm21 hp_pos.le
  rw [Real.mul_rpow (by norm_num) hdom_nn] at hm21_pow
  have h3_bd : (3 : ℝ) ^ p_m ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hp_le1).trans_eq (Real.rpow_one 3)
  have hA2_q : (P.activityParam ^ 2) ^ q_m = P.activityParam ^ (2 * q_m) := by
    rw [← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA_nn]; push_cast; rfl
  have hbase_bd :
      (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
          P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
          P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p_m *
        (P.activityParam ^ 2) ^ q_m + (P.activityParam ^ 2) ^ r_m ≤
      4 * (P.activityParam ^ (2 * q_m) *
        (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ p_m) := by
    have ht1 : (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
        P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
        P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) ^ p_m *
        (P.activityParam ^ 2) ^ q_m ≤
        3 * (P.activityParam ^ (2 * q_m) *
          (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ p_m) := by
      have h1 := hm21_pow.trans (mul_le_mul_of_nonneg_right h3_bd (Real.rpow_nonneg hdom_nn _))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (sq_nonneg P.activityParam) q_m)
      rw [hA2_q] at h2 ⊢; refine h2.trans_eq ?_; ring
    have ht2 : (P.activityParam ^ 2) ^ r_m ≤
        P.activityParam ^ (2 * q_m) *
          (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ p_m := by
      have hr_eq : (P.activityParam ^ 2) ^ r_m = P.activityParam ^ (m / (2 * m - 3)) := by
        rw [← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA_nn]
        congr 1; dsimp [r_m]; field_simp
      have hexp_le : m / (2 * m - 3) ≤ 2 * q_m + p_m := by
        dsimp [q_m, p_m]
        rw [mul_div_assoc', ← add_div, div_le_div_iff₀ hden (by linarith)]; nlinarith
      have hAp_le : P.activityParam ^ (m / (2 * m - 3)) ≤
          P.activityParam ^ (2 * q_m) * P.activityParam ^ p_m := by
        rw [← Real.rpow_add P.activityParam_pos]
        exact Real.rpow_le_rpow_of_exponent_le hA1 hexp_le
      have hA_dom : P.activityParam ^ p_m ≤
          (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ)) ^ p_m := by
        have h1 : P.activityParam ≤ P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
          have : 1 ≤ P.α₀ * P.Re_ν ^ (7 / 3 : ℝ) :=
            one_le_mul_of_one_le_of_one_le hα1 (Real.one_le_rpow hν1 (by norm_num))
          nlinarith [P.activityParam_pos]
        exact Real.rpow_le_rpow hA_nn h1 hp_pos.le
      rw [hr_eq]
      exact hAp_le.trans (mul_le_mul_of_nonneg_left hA_dom (Real.rpow_nonneg hA_nn _))
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hbase_bd hγ_nn
  rw [Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hdom_nn _),
    ← Real.rpow_mul hA_nn, ← Real.rpow_mul hdom_nn] at hpow
  have h4_bd : (4 : ℝ) ^ γ ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hγ_le1).trans_eq
      (Real.rpow_one 4)
  have hqγ : 2 * q_m * γ = (m + 3) / (5 * m) := by dsimp [q_m, γ]; field_simp
  have hpγ : p_m * γ = 9 * (m - 2) / (10 * m) := by
    dsimp [p_m, γ]
    rw [div_mul_div_comm, show 5 * (2 * m - 3) * (2 * m) = 10 * m * (2 * m - 3) by ring,
      mul_div_mul_right _ _ hden.ne']
  rw [hqγ, hpγ] at hpow
  have hlim := hC hm hU hsol hsub
  have hcomb := hpow.trans (mul_le_mul_of_nonneg_right h4_bd (by positivity))
  have hfin := hlim.trans (mul_le_mul_of_nonneg_left hcomb (mul_pos hC_pos P.Re_ν_pos).le)
  refine hfin.trans_eq ?_; ring

end Papers.arxiv_2206_00414

end

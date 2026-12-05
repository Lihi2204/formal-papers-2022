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

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2210_10245.VariationLemma

import PaperLib.Analysis.SpecialFunctions.BesselZero
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2210_10245.BesselOneAsymptotics
import Papers.arxiv_2210_10245.NilpotentAsymptotics
import Papers.arxiv_2210_10245.PeriodAsymptotics
import Papers.arxiv_2210_10245.PreliminaryLemmas

/-!
# Section 3 Analysis: Non-Isochronicity, Opial Ratio, and Bessel Function $J_1$

Formalization of the Section 3 analytical steps (`main.tex`,
`arXiv:2210.10245v2`, lines 241–297) for the planar potential system
$x' = -y$, $y' = x + \lambda \sin x$.

## Main declarations

* **Non-isochronicity for $\lambda \neq 0$**:
  `Papers.arxiv_2210_10245.nonisochronous_potentialSystem_of_ne_zero`,
  `Papers.arxiv_2210_10245.local_nonisochronous_potentialSystem_of_ne_zero`.
* **Small-energy Taylor expansion `\eqref{ASPTH}`**:
  `Papers.arxiv_2210_10245.evenCenterPeriod_potentialSystem_isBigO_sq`.
* **Opial ratio $G_\lambda(x)/x^2$ non-monotonicity and existence of a critical period**:
  `Papers.arxiv_2210_10245.potentialSystemEnergy_div_sq`,
  `Papers.arxiv_2210_10245.hasDerivAt_potentialSystemEnergy_div_sq`,
  `Papers.arxiv_2210_10245.strictAntiOn_potentialSystemEnergy_div_sq_Ioo`,
  `Papers.arxiv_2210_10245.strictMonoOn_potentialSystemEnergy_div_sq_Ioo`,
  `Papers.arxiv_2210_10245.not_monotone_potentialSystemEnergy_div_sq`,
  `Papers.arxiv_2210_10245.not_monotone_evenCenterPeriod_potentialSystem`,
  `Papers.arxiv_2210_10245.exists_isCriticalPeriod_potentialSystem`.
* **Bessel function $J_1(\xi)$ identities, ODE, series, asymptotics, zeros,
  and $T_\lambda'(\xi,0)=0$**:
  `Papers.arxiv_2210_10245.integral_sin_mul_cos_eq_four_mul_half_pi`,
  `Papers.arxiv_2210_10245.integral_half_pi_sin_mul_sin_eq_unit`,
  `Papers.arxiv_2210_10245.integral_unit_sin_mul_div_sqrt_eq_two_pi_mul_besselJ_one`,
  `Papers.arxiv_2210_10245.integral_sin_mul_cos_eq_two_pi_mul_besselJ_one`,
  `Papers.arxiv_2210_10245.besselJ_one_ode`,
  `Papers.arxiv_2210_10245.hasSum_besselJ_one`,
  `Papers.arxiv_2210_10245.besselJ_one_zero`,
  `Papers.arxiv_2210_10245.besselJ_one_isBigO_sub`,
  `Papers.arxiv_2210_10245.infinite_posZeros_besselJ_one`,
  `Papers.arxiv_2210_10245.deriv_besselJ_one_ne_zero_of_eq_zero`,
  `Papers.arxiv_2210_10245.deriv_param_evenCenterPeriod_potentialSystem_zero_iff`,
  `Papers.arxiv_2210_10245.deriv_param_centerPeriodFun_potentialSystem_zero_iff`,
  `Papers.arxiv_2210_10245.deriv_evenCenterPeriod_comp_energy`,
  `Papers.arxiv_2210_10245.deriv_evenCenterPeriod_comp_energy_eq_zero_iff`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - Lines 246–247 (non-isochronicity via `\label{URABE}`):
    `nonisochronous_potentialSystem_of_ne_zero`, `local_nonisochronous_potentialSystem_of_ne_zero`.
  - Lines 249–253 (`\eqref{ASPTH}`): `evenCenterPeriod_potentialSystem_isBigO_sq`.
  - Lines 260–268 (Opial ratio and critical period via `\label{OLEMA}`):
    `potentialSystemEnergy_div_sq`, `hasDerivAt_potentialSystemEnergy_div_sq`,
    `strictAntiOn_potentialSystemEnergy_div_sq_Ioo`,
    `strictMonoOn_potentialSystemEnergy_div_sq_Ioo`,
    `not_monotone_potentialSystemEnergy_div_sq`,
    `not_monotone_evenCenterPeriod_potentialSystem`, `exists_isCriticalPeriod_potentialSystem`.
  - Lines 270–297 (Bessel $J_1(\xi)$ quadrature, ODE, series, asymptotics, zeros, and
    variational criterion via `\label{VLEMA}`): `integral_sin_mul_cos_eq_four_mul_half_pi`,
    `integral_half_pi_sin_mul_sin_eq_unit`,
    `integral_unit_sin_mul_div_sqrt_eq_two_pi_mul_besselJ_one`,
    `integral_sin_mul_cos_eq_two_pi_mul_besselJ_one`, `besselJ_one_ode`, `hasSum_besselJ_one`,
    `besselJ_one_zero`, `besselJ_one_isBigO_sub`, `infinite_posZeros_besselJ_one`,
    `deriv_besselJ_one_ne_zero_of_eq_zero`, `deriv_param_evenCenterPeriod_potentialSystem_zero_iff`,
    `deriv_param_centerPeriodFun_potentialSystem_zero_iff`,
    `deriv_evenCenterPeriod_comp_energy`, `deriv_evenCenterPeriod_comp_energy_eq_zero_iff`.

## Formalization notes

- Global results (`nonisochronous_potentialSystem_of_ne_zero`,
  `not_monotone_evenCenterPeriod_potentialSystem`, `exists_isCriticalPeriod_potentialSystem`)
  assume `IsGlobalPotentialParam lam` and `lam ≠ 0`, matching the exact global-center locus
  explained in `Papers/arxiv_2210_10245/README.md`, while
  `local_nonisochronous_potentialSystem_of_ne_zero` requires only `lam ≥ -1` and `lam ≠ 0` and
  `evenCenterPeriod_potentialSystem_isBigO_sq` holds for all `lam > -1`.
- The semilinear outer-boundary bounds cited on lines 255–258 of `main.tex` are proved in
  `Papers.arxiv_2210_10245.semilinear_potentialSystemPeriod_bounds`, and the $2\pi$-periodic
  orbit oscillations of lines 294–319 are proved in `Papers.arxiv_2210_10245.MainTheorem`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Part 1: Non-isochronicity for `λ ≠ 0` (`main.tex`, lines 242–243) -/

/-- For every global-center parameter `λ ≠ 0`, the origin of `x' = -y`, `y' = x + λ sin x` is
non-isochronous (`main.tex`, lines 242–243, via Urabe's isochronicity theorem):
the period function is not constant on `(0, E₀)` for any `E₀ > 0` (nor on `(0, ∞)`). -/
theorem nonisochronous_potentialSystem_of_ne_zero {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) :
    (∀ E₀ : ℝ, 0 < E₀ → ∀ T₀ : ℝ,
      ¬ ∀ E ∈ Ioo 0 E₀, evenCenterPeriod (potentialSystemEnergy lam) E = T₀) ∧
    (¬ ∃ T₀ : ℝ, ∀ E ∈ Ioi (0 : ℝ), evenCenterPeriod (potentialSystemEnergy lam) E = T₀) := by
  have hloc : ∀ E₀ : ℝ, 0 < E₀ → ∀ T₀ : ℝ,
      ¬ ∀ E ∈ Ioo 0 E₀, evenCenterPeriod (potentialSystemEnergy lam) E = T₀ := by
    intro E₀ hE₀ T₀ hiso
    have hc := isGlobalEvenCenter_potentialSystem hlam
    rcases eq_or_lt_of_le hlam.neg_one_le with rfl | hlam1
    · obtain ⟨δ, hδ, hδ_ge⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        (tendsto_atTop.mp tendsto_evenCenterPeriod_potentialSystem_neg_one_zero (T₀ + 1)))
      let E := min (δ / 2) (E₀ / 2)
      have hE_pos : 0 < E := lt_min (half_pos hδ) (half_pos hE₀)
      have hE_lt : E < E₀ := (min_le_right _ _).trans_lt (half_lt_self hE₀)
      have hE_dist : dist E 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hE_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      linarith [hδ_ge hE_dist hE_pos, hiso E ⟨hE_pos, hE_lt⟩]
    · have hE1 : 0 < potentialSystemEnergy lam 1 := hc.energy_pos_of_ne one_ne_zero
      let E_max := min E₀ (potentialSystemEnergy lam 1)
      have hE_max : 0 < E_max := lt_min hE₀ hE1
      have hg_cont : ContinuousOn (potentialSystemForce lam) (Ioo (-1) 1) :=
        (continuous_id.add (continuous_const.mul Real.continuous_sin)).continuousOn
      have hneg : ∀ x ∈ Ioo (-1 : ℝ) 0, potentialSystemForce lam x < 0 := fun x hx ↦ by
        have hp := hc.force_pos (-x) (neg_pos.mpr hx.2)
        rw [hc.odd_force x] at hp; linarith
      have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < potentialSystemForce lam x :=
        fun x hx ↦ hc.force_pos x hx.1
      have hlt1 : ∀ E ∈ Ioo 0 E_max, turningPoint (potentialSystemEnergy lam) E < 1 := by
        intro E hE
        have htp := turningPoint_spec hc hE.1
        have hE_lt1 : E < potentialSystemEnergy lam 1 := hE.2.trans_le (min_le_right _ _)
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq] at htp; linarith [htp.2]
        · have := hc.strictMonoOn_energy zero_le_one htp.1.le hgt; linarith [htp.2]
      have hiso_loc : ∀ E ∈ Ioo 0 E_max,
          ODE.hamiltonianPeriod (potentialSystemEnergy lam) E
            (ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (-Real.sqrt E))
            (ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (Real.sqrt E)) = T₀ := by
        intro E hE
        have hw := isHamiltonianWell_potentialSystemEnergy hlam hlam1 zero_lt_one
        set a := turningPoint (potentialSystemEnergy lam) E
        have ha : 0 < a := turningPoint_pos hc hE.1
        have ha1 : a < 1 := hlt1 E hE
        have hGa : potentialSystemEnergy lam a = E := energy_turningPoint hc hE.1
        have hr_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE.1
        have hr_lt : Real.sqrt E < Real.sqrt (potentialSystemEnergy lam 1) :=
          Real.sqrt_lt_sqrt hE.1.le (hE.2.trans_le (min_le_right _ _))
        have hpos_inv : ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (Real.sqrt E) = a := by
          refine ODE.chiconeInv_eq_of_coord_eq hw
            ⟨by linarith [hr_pos, hr_lt], hr_lt⟩ ⟨by linarith [ha, ha1], ha1⟩ ?_
          rw [ODE.chiconeCoord_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith), hGa]
        have hneg_inv :
            ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (-Real.sqrt E) = -a := by
          refine ODE.chiconeInv_eq_of_coord_eq hw
            ⟨by linarith [hr_pos, hr_lt], by linarith [hr_pos, hr_lt]⟩
            ⟨by linarith [ha, ha1], by linarith [ha, ha1]⟩ ?_
          rw [ODE.chiconeCoord_apply, ite_eq_left_iff.mpr (fun h ↦ by linarith),
            hc.even_energy, hGa]
        rw [hpos_inv, hneg_inv, ← evenCenterPeriod_apply]
        exact hiso E ⟨hE.1, hE.2.trans_le (min_le_left _ _)⟩
      obtain ⟨_, _, U, hU_open, h0U, _, hlin⟩ := urabe_linear_of_isochronous_odd
        hc.odd_force hg_cont (by norm_num) zero_lt_one hE_max hc.energy_zero
        (fun x _ ↦ hc.hasDerivAt_energy x) hneg hpos hiso_loc
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
      let x := min (δ / 2) (1 / 2 : ℝ)
      have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
      have hx_mem : x ∈ U := hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      have hlin_x := hlin x hx_mem
      have hd0 : deriv (potentialSystemForce lam) 0 = 1 + lam := by
        simpa using (hasDerivAt_potentialSystemForce lam 0).deriv
      rw [potentialSystemForce_apply, hd0] at hlin_x
      have hsin_lt : Real.sin x < x := Real.sin_lt hx_pos
      have hx_mul : lam * (Real.sin x - x) = 0 := by linarith
      rcases mul_eq_zero.mp hx_mul with rfl | h0
      · exact hne rfl
      · linarith
  exact ⟨hloc, fun ⟨T₀, hiso⟩ ↦ hloc 1 zero_lt_one T₀ fun E hE ↦ hiso E hE.1⟩

/-- For every `λ ≥ -1` with `λ ≠ 0`, the origin of `x' = -y`, `y' = x + λ sin x` is locally
non-isochronous (`main.tex`, lines 242–243, via Urabe's isochronicity theorem):
the period function is not constant on `(0, E₀)` for any `0 < E₀ ≤ min (1 / 2) (G_λ 1)`. -/
theorem local_nonisochronous_potentialSystem_of_ne_zero {lam : ℝ}
    (hlam1 : -1 ≤ lam) (hne : lam ≠ 0) :
    ∀ E₀ : ℝ, 0 < E₀ → E₀ ≤ min (1 / 2) (potentialSystemEnergy lam 1) →
      ∀ T₀ : ℝ, ¬ ∀ E ∈ Ioo 0 E₀, evenCenterPeriod (potentialSystemEnergy lam) E = T₀ := by
  intro E₀ hE₀ hE₀_le T₀ hiso
  rcases eq_or_lt_of_le hlam1 with rfl | hlam1_lt
  · exact (nonisochronous_potentialSystem_of_ne_zero
      (isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩) hne).1 E₀ hE₀ T₀ hiso
  · have hg_odd : ∀ x : ℝ, potentialSystemForce lam (-x) = -potentialSystemForce lam x :=
      fun x ↦ by simp only [potentialSystemForce_apply, Real.sin_neg]; ring
    have hg_cont : ContinuousOn (potentialSystemForce lam) (Ioo (-1) 1) :=
      (continuous_id.add (continuous_const.mul Real.continuous_sin)).continuousOn
    have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < potentialSystemForce lam x := fun x hx ↦ by
      rcases le_or_gt lam 1 with hle | hgt
      · exact isGlobalPotentialParam_of_mem_Icc ⟨hlam1_lt.le, hle⟩ x hx.1
      · rw [potentialSystemForce_apply]
        have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le
          (hx.2.le.trans (by linarith [Real.two_le_pi]))
        nlinarith [hx.1]
    have hiso_loc : ∀ E ∈ Ioo 0 E₀,
        ODE.hamiltonianPeriod (potentialSystemEnergy lam) E
          (ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (-Real.sqrt E))
          (ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (Real.sqrt E)) = T₀ :=
      fun E hE ↦ by
        rw [← evenCenterPeriod_potentialSystem_local_eq_chiconePeriod
          hlam1_lt hE.1 (hE.2.trans_le hE₀_le)]
        exact hiso E hE
    obtain ⟨_, _, U, hU_open, h0U, _, hlin⟩ := urabe_linear_of_isochronous_odd_nhd
      hg_odd hg_cont zero_lt_one hE₀ (by simp)
      (fun x _ ↦ hasDerivAt_potentialSystemEnergy lam x) hpos hiso_loc
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    let x := min (δ / 2) (1 / 2 : ℝ)
    have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
    have hx_mem : x ∈ U := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hlin_x := hlin x hx_mem
    have hd0 : deriv (potentialSystemForce lam) 0 = 1 + lam := by
      simpa using (hasDerivAt_potentialSystemForce lam 0).deriv
    rw [potentialSystemForce_apply, hd0] at hlin_x
    have hsin_lt : Real.sin x < x := Real.sin_lt hx_pos
    have hx_mul : lam * (Real.sin x - x) = 0 := by linarith
    rcases mul_eq_zero.mp hx_mul with rfl | h0
    · exact hne rfl
    · linarith

/-! ### Part 2: Small-energy Taylor expansion `\eqref{ASPTH}` (`main.tex`, lines 245–249) -/

/-- Asymptotic expansion `\eqref{ASPTH}` (`main.tex`, line 248): for `λ > -1`,
`T(h) - (2π / √(1 + λ) + λ π / (4 (1 + λ)^(5/2)) * h) = O(h^2)` as `h → 0⁺`. -/
theorem evenCenterPeriod_potentialSystem_isBigO_sq {lam : ℝ} (hlam1 : -1 < lam) :
    IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ evenCenterPeriod (potentialSystemEnergy lam) h -
        (2 * Real.pi / Real.sqrt (1 + lam) +
          (lam * Real.pi / (4 * (1 + lam) ^ ((5 : ℝ) / 2))) * h))
      (fun h ↦ h ^ 2) := by
  obtain ⟨T_ext, hT_an, hev, hT0, hT'0⟩ := exists_analyticAt_evenCenterPeriod_zero hlam1
  have hT'_diff : DifferentiableAt ℝ (deriv T_ext) 0 := hT_an.deriv.differentiableAt
  obtain ⟨C, hC_pos, hC_bound⟩ := hT'_diff.hasDerivAt.isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC_bound
  obtain ⟨r, hr_pos, hr_an⟩ := hT_an.exists_ball_analyticOnNhd
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.eventually_nhds_iff.mp hC_bound
  obtain ⟨δ₂, hδ₂, hδ₂_eq⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let δ := min r (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hr_pos (lt_min hδ₁ hδ₂)
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have hh_r : h < r := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_δ₁ : h < δ₁ := lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hh_δ₂ : h < δ₂ := lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hTeq : evenCenterPeriod (potentialSystemEnergy lam) h = T_ext h :=
    (hδ₂_eq (by rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]; exact hh_δ₂) hh.1).symm
  rw [hTeq, ← hT0, ← hT'0]
  let g : ℝ → ℝ := fun t ↦ T_ext t - (T_ext 0 + deriv T_ext 0 * t)
  have hg0 : g 0 = 0 := by simp [g]
  have hgh_deriv : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt g (deriv T_ext t - deriv T_ext 0) t := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hh_r
    have hdT : HasDerivAt T_ext (deriv T_ext t) t := (hr_an t ht_ball).differentiableAt.hasDerivAt
    have hdL : HasDerivAt (fun s : ℝ ↦ T_ext 0 + deriv T_ext 0 * s) (deriv T_ext 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (deriv T_ext 0)).const_add (T_ext 0)
    exact hdT.sub hdL
  have hg_cont : ContinuousOn g (Icc 0 h) :=
    fun t ht ↦ (hgh_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ deriv T_ext t - deriv T_ext 0) hh.1 hg_cont
    fun t ht ↦ hgh_deriv t (Ioo_subset_Icc_self ht)
  rw [hg0, sub_zero, sub_zero, eq_div_iff hh.1.ne'] at hc_eq
  have hc_lt : |c| < δ₁ := by
    rw [abs_of_pos hc_mem.1]
    exact hc_mem.2.trans hh_δ₁
  have hc_bnd := hδ₁_bound (by simpa [Real.dist_eq] using hc_lt)
  rw [sub_zero] at hc_bnd
  simp only [Real.norm_eq_abs] at hc_bnd ⊢
  have habs_c : |c| ≤ h := by rw [abs_of_pos hc_mem.1]; exact hc_mem.2.le
  calc |g h| = |(deriv T_ext c - deriv T_ext 0) * h| := by rw [← hc_eq]
    _ = |deriv T_ext c - deriv T_ext 0| * h := by rw [abs_mul, abs_of_pos hh.1]
    _ ≤ (C * |c|) * h := mul_le_mul_of_nonneg_right hc_bnd hh.1.le
    _ ≤ (C * h) * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_c hC_pos.le) hh.1.le
    _ = C * |h ^ 2| := by rw [abs_of_pos (sq_pos_of_pos hh.1)]; ring

/-! ### Part 3: Opial ratio `G_λ(x) / x^2` and existence of a critical period
(`main.tex`, lines 256–264) -/

/-- Formula `G_λ(x) / x^2 = 1/2 + λ (1 - cos x) / x^2` for `x ≠ 0` (`main.tex`, line 258). -/
theorem potentialSystemEnergy_div_sq (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    potentialSystemEnergy lam x / x ^ 2 = 1 / 2 + lam * (1 - Real.cos x) / x ^ 2 := by
  rw [potentialSystemEnergy_apply]; field_simp [hx]

/-- Derivative formula `[G_λ(x) / x^2]' = λ (x sin x - 2 + 2 cos x) / x^3` for `x ≠ 0`
(`main.tex`, line 260). -/
theorem hasDerivAt_potentialSystemEnergy_div_sq (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ potentialSystemEnergy lam u / u ^ 2)
      (lam * (x * Real.sin x - 2 + 2 * Real.cos x) / x ^ 3) x := by
  have hd_num := hasDerivAt_potentialSystemEnergy lam x
  have hd_den : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
    ((hasDerivAt_id x).fun_pow 2).congr_deriv (by simp)
  refine (hd_num.div hd_den (pow_ne_zero 2 hx)).congr_deriv ?_
  rw [potentialSystemForce_apply, potentialSystemEnergy_apply]
  field_simp [hx]; ring

private lemma trig_opial_num_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    x * Real.sin x - 2 + 2 * Real.cos x < 0 := by
  let ϕ : ℝ → ℝ := fun u ↦ u * Real.sin u - 2 + 2 * Real.cos u
  let ϕ' : ℝ → ℝ := fun u ↦ u * Real.cos u - Real.sin u
  let ϕ'' : ℝ → ℝ := fun u ↦ -u * Real.sin u
  have hϕ_d : ∀ u : ℝ, HasDerivAt ϕ (ϕ' u) u := fun u ↦
    ((((hasDerivAt_id u).mul (Real.hasDerivAt_sin u)).sub_const 2).add
      ((Real.hasDerivAt_cos u).const_mul 2)).congr_deriv (by dsimp only [ϕ']; simp; ring)
  have hϕ'_d : ∀ u : ℝ, HasDerivAt ϕ' (ϕ'' u) u := fun u ↦
    (((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).sub (Real.hasDerivAt_sin u)).congr_deriv
      (by dsimp only [ϕ'']; simp)
  have hϕ'_anti : AntitoneOn ϕ' (Icc 0 Real.pi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun u _ ↦ (hϕ'_d u).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hϕ'_d u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hϕ'_d u).deriv]
        dsimp only [ϕ'']
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2.le
        nlinarith [hu.1]
  have hϕ_anti : StrictAntiOn ϕ (Icc 0 Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
      (fun u _ ↦ (hϕ_d u).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hϕ_d u).deriv]
        have hlt : ϕ' u ≤ ϕ' 0 := hϕ'_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
        have hne : ϕ' u ≠ 0 := by
          intro h0
          have hzero : ϕ' (u / 2) = 0 := by
            have h1 : ϕ' (u / 2) ≤ ϕ' 0 :=
              hϕ'_anti ⟨le_rfl, Real.pi_pos.le⟩
                ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩ (by linarith [hu.1])
            have h2 : ϕ' u ≤ ϕ' (u / 2) :=
              hϕ'_anti ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩
                ⟨hu.1.le, hu.2.le⟩ (by linarith [hu.1])
            have h0' : ϕ' 0 = 0 := by simp [ϕ']
            linarith
          have hmvt := exists_hasDerivAt_eq_slope ϕ' ϕ'' (by linarith [hu.1] : (0 : ℝ) < u / 2)
            (fun v _ ↦ (hϕ'_d v).continuousAt.continuousWithinAt)
            (fun v _ ↦ hϕ'_d v)
          rcases hmvt with ⟨c, hc, hceq⟩
          have h0' : ϕ' 0 = 0 := by simp [ϕ']
          rw [hzero, h0', sub_zero, zero_div] at hceq
          dsimp only [ϕ''] at hceq
          have hsin_c : 0 < Real.sin c :=
            Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, hu.2, Real.pi_pos])
          nlinarith [hc.1]
        have h0' : ϕ' 0 = 0 := by simp [ϕ']
        exact lt_of_le_of_ne (by linarith) hne
  rcases le_or_gt x Real.pi with hle | hgt
  · have hlt := hϕ_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hle⟩ hx.1
    simpa [ϕ] using hlt
  · have hϕ'_mono : MonotoneOn ϕ' (Icc Real.pi (2 * Real.pi)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc Real.pi (2 * Real.pi))
        (fun u _ ↦ (hϕ'_d u).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hϕ'_d u).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Icc] at hu; rw [(hϕ'_d u).deriv]
          dsimp only [ϕ'']
          have hsin : Real.sin u ≤ 0 := by
            rw [← Real.sin_sub_two_pi u]
            exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hu.2]) (by linarith [hu.1])
          nlinarith [hu.1, Real.pi_pos]
    have hderiv_mono : MonotoneOn (deriv ϕ) (interior (Icc Real.pi (2 * Real.pi))) :=
      fun a ha b hb hab ↦ by
        rw [(hϕ_d a).deriv, (hϕ_d b).deriv]
        exact hϕ'_mono (interior_subset ha) (interior_subset hb) hab
    have hconv : ConvexOn ℝ (Icc Real.pi (2 * Real.pi)) ϕ :=
      hderiv_mono.convexOn_of_deriv (convex_Icc Real.pi (2 * Real.pi))
        (fun u _ ↦ (hϕ_d u).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hϕ_d u).differentiableAt.differentiableWithinAt)
    let t := (x - Real.pi) / Real.pi
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hgt) Real.pi_pos
    have ht_lt : t < 1 := by
      rw [div_lt_one Real.pi_pos]; linarith [hx.2]
    have hcomb : (1 - t) • Real.pi + t • (2 * Real.pi) = x := by
      dsimp only [t]; rw [smul_eq_mul, smul_eq_mul]; field_simp [Real.pi_pos.ne']; ring
    have hineq := hconv.2 ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    have hpi_val : ϕ Real.pi = -4 := by simp [ϕ]; ring
    have h2pi_val : ϕ (2 * Real.pi) = 0 := by simp [ϕ]
    rw [hpi_val, h2pi_val] at hineq
    dsimp only [ϕ] at hineq
    nlinarith

/-- For `λ > 0`, `x ↦ G_λ(x) / x^2` is strictly decreasing on `(0, 2π)` (`main.tex`, line 261). -/
theorem strictAntiOn_potentialSystemEnergy_div_sq_Ioo {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun x : ℝ ↦ potentialSystemEnergy lam x / x ^ 2) (Ioo 0 (2 * Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * Real.pi)) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hasDerivAt_potentialSystemEnergy_div_sq lam hx.1.ne').continuousAt.continuousWithinAt
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_potentialSystemEnergy_div_sq lam hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hlam (trig_opial_num_neg_of_mem_Ioo hx)) (pow_pos hx.1 3)

/-- For `λ < 0`, `x ↦ G_λ(x) / x^2` is strictly increasing on `(0, 2π)` (`main.tex`, line 261). -/
theorem strictMonoOn_potentialSystemEnergy_div_sq_Ioo {lam : ℝ} (hlam : lam < 0) :
    StrictMonoOn (fun x : ℝ ↦ potentialSystemEnergy lam x / x ^ 2) (Ioo 0 (2 * Real.pi)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (2 * Real.pi)) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hasDerivAt_potentialSystemEnergy_div_sq lam hx.1.ne').continuousAt.continuousWithinAt
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_potentialSystemEnergy_div_sq lam hx.1.ne').deriv]
  exact div_pos
    (mul_pos_of_neg_of_neg hlam (trig_opial_num_neg_of_mem_Ioo hx)) (pow_pos hx.1 3)

/-- For every `λ ≠ 0`, `x ↦ G_λ(x) / x^2` is neither monotone increasing nor monotone decreasing
on `(0, ∞)` (`main.tex`, line 262). -/
theorem not_monotone_potentialSystemEnergy_div_sq {lam : ℝ} (hne : lam ≠ 0) :
    ¬ MonotoneOn (fun x : ℝ ↦ potentialSystemEnergy lam x / x ^ 2) (Ioi 0) ∧
      ¬ AntitoneOn (fun x : ℝ ↦ potentialSystemEnergy lam x / x ^ 2) (Ioi 0) := by
  have hpi : Real.pi ∈ Ioi (0 : ℝ) := Real.pi_pos
  have h2pi : 2 * Real.pi ∈ Ioi (0 : ℝ) := mul_pos two_pos Real.pi_pos
  have h3pi : 3 * Real.pi ∈ Ioi (0 : ℝ) := mul_pos (by norm_num) Real.pi_pos
  have hv1 : potentialSystemEnergy lam Real.pi / Real.pi ^ 2 = 1 / 2 + 2 * lam / Real.pi ^ 2 := by
    rw [potentialSystemEnergy_div_sq lam Real.pi_pos.ne', Real.cos_pi]; ring
  have hv2 : potentialSystemEnergy lam (2 * Real.pi) / (2 * Real.pi) ^ 2 = 1 / 2 := by
    rw [potentialSystemEnergy_div_sq lam h2pi.ne', Real.cos_two_pi]; ring
  have hv3 : potentialSystemEnergy lam (3 * Real.pi) / (3 * Real.pi) ^ 2 =
      1 / 2 + 2 * lam / (9 * Real.pi ^ 2) := by
    rw [potentialSystemEnergy_div_sq lam h3pi.ne',
      show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    field_simp [Real.pi_pos.ne']; ring
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨fun hmon ↦ ?_, fun hant ↦ ?_⟩
    · have hle := hmon h2pi h3pi (by linarith [Real.pi_pos])
      dsimp only at hle; rw [hv2, hv3] at hle
      have hterm : 2 * lam / (9 * Real.pi ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    · have hle := hant hpi h2pi (by linarith [Real.pi_pos])
      dsimp only at hle; rw [hv1, hv2] at hle
      have hterm : 2 * lam / Real.pi ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
  · refine ⟨fun hmon ↦ ?_, fun hant ↦ ?_⟩
    · have hle := hmon hpi h2pi (by linarith [Real.pi_pos])
      dsimp only at hle; rw [hv1, hv2] at hle
      have hterm : 0 < 2 * lam / Real.pi ^ 2 := div_pos (by linarith) (by positivity)
      linarith
    · have hle := hant h2pi h3pi (by linarith [Real.pi_pos])
      dsimp only at hle; rw [hv2, hv3] at hle
      have hterm : 0 < 2 * lam / (9 * Real.pi ^ 2) := div_pos (by linarith) (by positivity)
      linarith

/-- By Opial's monotonicity theorem, for every global-center parameter `λ ≠ 0`,
the period function `T(h)` is not monotone on `(0, ∞)` (`main.tex`, lines 262–263). -/
theorem not_monotone_evenCenterPeriod_potentialSystem {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) :
    ¬ MonotoneOn (evenCenterPeriod (potentialSystemEnergy lam)) (Ioi 0) ∧
      ¬ AntitoneOn (evenCenterPeriod (potentialSystemEnergy lam)) (Ioi 0) := by
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have hg_cont : Continuous (potentialSystemForce lam) :=
    continuous_id.add (continuous_const.mul Real.continuous_sin)
  obtain ⟨hnot_inc, hnot_dec⟩ := not_monotone_potentialSystemEnergy_div_sq hne
  refine ⟨fun hinc ↦ ?_, fun hdec ↦ ?_⟩
  · rcases opial_monotone_potential_div_sq hc hg_cont (Or.inl hinc) with h1 | h2
    · exact hnot_inc h1
    · exact hnot_dec h2
  · rcases opial_monotone_potential_div_sq hc hg_cont (Or.inr hdec) with h1 | h2
    · exact hnot_inc h1
    · exact hnot_dec h2

private lemma isCriticalPeriod_of_analytic_deriv_eq_zero {T : ℝ → ℝ}
    (hT_diff : DifferentiableOn ℝ T (Ioi 0))
    (hT'_an : AnalyticOnNhd ℝ (deriv T) (Ioi 0)) (hT'_ne_zero : ¬ EqOn (deriv T) 0 (Ioi 0))
    {c : ℝ} (hc : c ∈ Ioi (0 : ℝ)) (hd0 : deriv T c = 0) :
    IsCriticalPeriod T c := by
  have hc_deriv : HasDerivAt T 0 c :=
    (hT_diff.differentiableAt (Ioi_mem_nhds hc)).hasDerivAt.congr_deriv hd0
  refine ⟨hc, hc_deriv, ?_⟩
  rcases AnalyticAt.eventually_eq_zero_or_eventually_ne_zero (hT'_an c hc) with heq | hne'
  · exfalso
    have hfreq : ∃ᶠ z in 𝓝[≠] c, deriv T z = 0 := by
      obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp heq
      rw [Filter.frequently_iff_seq_forall]
      refine ⟨fun n : ℕ ↦ c + δ / ((n : ℝ) + 2), ?_, ?_⟩
      · rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦
          ne_of_gt (lt_add_of_pos_right c (div_pos hδ (by positivity)))⟩
        have h1 : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h2 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have h3 := h2.const_mul δ
          rw [mul_zero] at h3
          refine h3.congr fun n ↦ ?_; push_cast; ring
        simpa using tendsto_const_nhds.add h1
      · intro n
        refine hclose ?_
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact hT'_ne_zero
      (hT'_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi hc hfreq)
  · exact hne'

/-- For every global-center parameter `λ ≠ 0`, there exists at least one critical period in
`(0, ∞)`, deduced from Opial's non-monotonicity theorem and real-analyticity of `T`
(`main.tex`, lines 263–264). -/
theorem exists_isCriticalPeriod_potentialSystem {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) :
    ∃ h ∈ Ioi (0 : ℝ), IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h := by
  let T := evenCenterPeriod (potentialSystemEnergy lam)
  have hT_an : AnalyticOnNhd ℝ T (Ioi 0) := analyticOnNhd_evenCenterPeriod_potentialSystem hlam
  have hT_diff : DifferentiableOn ℝ T (Ioi 0) :=
    differentiableOn_evenCenterPeriod_potentialSystem hlam
  obtain ⟨hnot_inc, hnot_dec⟩ := not_monotone_evenCenterPeriod_potentialSystem hlam hne
  have hex_dec : ∃ x₁ ∈ Ioi (0 : ℝ), ∃ x₂ ∈ Ioi (0 : ℝ), x₁ < x₂ ∧ T x₂ < T x₁ := by
    by_contra hall; push Not at hall
    exact hnot_inc fun a ha b hb hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact hall a ha b hb hlt
  have hex_inc : ∃ y₁ ∈ Ioi (0 : ℝ), ∃ y₂ ∈ Ioi (0 : ℝ), y₁ < y₂ ∧ T y₁ < T y₂ := by
    by_contra hall; push Not at hall
    exact hnot_dec fun a ha b hb hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact hall a ha b hb hlt
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hTx12⟩ := hex_dec
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12, hTy12⟩ := hex_inc
  have hT'_an : AnalyticOnNhd ℝ (deriv T) (Ioi 0) := fun z hz ↦ (hT_an z hz).deriv
  have hT'_ne_zero : ¬ EqOn (deriv T) 0 (Ioi 0) := by
    intro hzero
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope T (deriv T) hx12
      (hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le hx₁ hu.1)
      fun u hu ↦ (hT_diff.differentiableAt (Ioi_mem_nhds (lt_trans hx₁ hu.1))).hasDerivAt
    have hc_pos : c ∈ Ioi (0 : ℝ) := lt_trans hx₁ hc_mem.1
    rw [hzero hc_pos, Pi.zero_apply] at hc_eq
    have hsub0 : T x₂ - T x₁ = 0 :=
      (div_eq_zero_iff.mp hc_eq.symm).resolve_right (sub_ne_zero.mpr hx12.ne')
    linarith
  let L := min x₁ y₁
  let R := max x₂ y₂
  have hL_pos : 0 < L := lt_min hx₁ hy₁
  have hLR : L < R := lt_of_le_of_lt (min_le_left x₁ y₁) (hx12.trans_le (le_max_left x₂ y₂))
  have hcont_LR : ContinuousOn T (Icc L R) :=
    hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le hL_pos hu.1
  obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨L, ⟨le_rfl, hLR.le⟩⟩ hcont_LR
  by_cases hm_open : m ∈ Ioo L R
  · have hm_pos := lt_trans hL_pos hm_open.1
    have hmax_m : IsLocalMax T m := hm_max.isLocalMax (Icc_mem_nhds hm_open.1 hm_open.2)
    exact ⟨m, hm_pos,
      isCriticalPeriod_of_analytic_deriv_eq_zero hT_diff hT'_an hT'_ne_zero hm_pos
        hmax_m.deriv_eq_zero⟩
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm_open
    rcases hm_open with hmL | hmR
    · have hm_eq_L : m = L := le_antisymm hmL hm_mem.1
      have hy1_ge_L : L ≤ y₁ := min_le_right x₁ y₁
      have hy2_le_R : y₂ ≤ R := le_max_right x₂ y₂
      have hTy2_le : T y₂ ≤ T L := by
        rw [← hm_eq_L]
        exact hm_max ⟨hy1_ge_L.trans hy12.le, hy2_le_R⟩
      have hTy1_lt_L : T y₁ < T L := lt_of_lt_of_le hTy12 hTy2_le
      have hy1_gt_L : L < y₁ := lt_of_le_of_ne hy1_ge_L fun h ↦ by
        rw [h] at hTy1_lt_L; linarith
      have hLy2 : L < y₂ := hy1_gt_L.trans hy12
      have hcont_Ly2 : ContinuousOn T (Icc L y₂) :=
        hcont_LR.mono fun u hu ↦ ⟨hu.1, hu.2.trans hy2_le_R⟩
      obtain ⟨w, hw_mem, hw_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨L, ⟨le_rfl, hLy2.le⟩⟩ hcont_Ly2
      have hw_le_y1 : T w ≤ T y₁ := hw_min ⟨hy1_gt_L.le, hy12.le⟩
      have hw_ne_L : w ≠ L := fun h ↦ by rw [h] at hw_le_y1; linarith
      have hw_ne_y2 : w ≠ y₂ := fun h ↦ by rw [h] at hw_le_y1; linarith
      have hw_open : w ∈ Ioo L y₂ :=
        ⟨lt_of_le_of_ne hw_mem.1 (Ne.symm hw_ne_L), lt_of_le_of_ne hw_mem.2 hw_ne_y2⟩
      have hmin_T : IsLocalMin T w := hw_min.isLocalMin (Icc_mem_nhds hw_open.1 hw_open.2)
      have hw_pos := lt_trans hL_pos hw_open.1
      exact ⟨w, hw_pos,
        isCriticalPeriod_of_analytic_deriv_eq_zero hT_diff hT'_an hT'_ne_zero hw_pos
          hmin_T.deriv_eq_zero⟩
    · have hm_eq_R : m = R := le_antisymm hm_mem.2 hmR
      have hx1_ge_L : L ≤ x₁ := min_le_left x₁ y₁
      have hx2_le_R : x₂ ≤ R := le_max_left x₂ y₂
      have hTx1_le : T x₁ ≤ T R := by
        rw [← hm_eq_R]
        exact hm_max ⟨hx1_ge_L, hx12.le.trans hx2_le_R⟩
      have hTx2_lt_R : T x₂ < T R := lt_of_lt_of_le hTx12 hTx1_le
      have hx2_lt_R : x₂ < R := lt_of_le_of_ne hx2_le_R fun h ↦ by
        rw [h] at hTx2_lt_R; linarith
      have hx1R : x₁ < R := hx12.trans hx2_lt_R
      have hcont_x1R : ContinuousOn T (Icc x₁ R) :=
        hcont_LR.mono fun u hu ↦ ⟨hx1_ge_L.trans hu.1, hu.2⟩
      obtain ⟨w, hw_mem, hw_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨x₁, ⟨le_rfl, hx1R.le⟩⟩ hcont_x1R
      have hw_le_x2 : T w ≤ T x₂ := hw_min ⟨hx12.le, hx2_lt_R.le⟩
      have hw_ne_x1 : w ≠ x₁ := fun h ↦ by rw [h] at hw_le_x2; linarith
      have hw_ne_R : w ≠ R := fun h ↦ by rw [h] at hw_le_x2; linarith
      have hw_open : w ∈ Ioo x₁ R :=
        ⟨lt_of_le_of_ne hw_mem.1 (Ne.symm hw_ne_x1), lt_of_le_of_ne hw_mem.2 hw_ne_R⟩
      have hmin_T : IsLocalMin T w := hw_min.isLocalMin (Icc_mem_nhds hw_open.1 hw_open.2)
      have hw_pos := lt_trans hx₁ hw_open.1
      exact ⟨w, hw_pos,
        isCriticalPeriod_of_analytic_deriv_eq_zero hT_diff hT'_an hT'_ne_zero hw_pos
          hmin_T.deriv_eq_zero⟩

/-! ### Part 4: Bessel function `J_1(ξ)` identities, ODE, series, and `T_λ'(ξ, 0) = 0` -/

/-- Polar symmetry reduction (`main.tex`, line 270):
`∫ s in 0..(2π), sin(ξ cos s) cos s = 4 * ∫ u in 0..(π/2), sin(ξ sin u) sin u`. -/
theorem integral_sin_mul_cos_eq_four_mul_half_pi (ξ : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (ξ * Real.cos s) * Real.cos s =
      4 * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (ξ * Real.sin u) * Real.sin u := by
  let f : ℝ → ℝ := fun s ↦ Real.sin (ξ * Real.cos s) * Real.cos s
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hsplit1 : ∫ s in (0 : ℝ)..(2 * Real.pi), f s =
      (∫ s in (0 : ℝ)..Real.pi, f s) + ∫ s in Real.pi..(2 * Real.pi), f s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 Real.pi)
      (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hrefl1 : ∫ s in Real.pi..(2 * Real.pi), f s = ∫ s in (0 : ℝ)..Real.pi, f s := by
    have hcomp := intervalIntegral.integral_comp_sub_left f (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    have hcongr : (∫ x in (0 : ℝ)..Real.pi, f (2 * Real.pi - x)) = ∫ x in (0 : ℝ)..Real.pi, f x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [f]; rw [Real.cos_two_pi_sub]
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring, hcongr] at hcomp
    exact hcomp.symm
  have hsplit2 : ∫ s in (0 : ℝ)..Real.pi, f s =
      (∫ s in (0 : ℝ)..(Real.pi / 2), f s) + ∫ s in (Real.pi / 2)..Real.pi, f s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (Real.pi / 2))
      (hf_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hq1 : ∫ s in (0 : ℝ)..(Real.pi / 2), f s =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (ξ * Real.sin u) * Real.sin u := by
    have hcomp := intervalIntegral.integral_comp_sub_left f (Real.pi / 2)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hcongr : (∫ u in (0 : ℝ)..(Real.pi / 2), f (Real.pi / 2 - u)) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (ξ * Real.sin u) * Real.sin u :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [f]; rw [Real.cos_pi_div_two_sub]
    rw [sub_zero, sub_self, hcongr] at hcomp
    exact hcomp.symm
  have hq2 : ∫ s in (Real.pi / 2)..Real.pi, f s =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (ξ * Real.sin u) * Real.sin u := by
    have hcomp := intervalIntegral.integral_comp_add_right f (Real.pi / 2)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hcongr : (∫ u in (0 : ℝ)..(Real.pi / 2), f (u + Real.pi / 2)) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (ξ * Real.sin u) * Real.sin u :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [f]; rw [Real.cos_add_pi_div_two, mul_neg, mul_neg, Real.sin_neg]; ring
    rw [zero_add, add_halves, hcongr] at hcomp
    exact hcomp.symm
  rw [hsplit1, hrefl1, hsplit2, hq1, hq2]; ring

/-- Substitution `w = sin u` (`main.tex`, line 271):
`∫ u in 0..(π/2), sin(ξ sin u) sin u = ∫ w in 0..1, sin(ξ w) * (w / √(1 - w^2))`. -/
theorem integral_half_pi_sin_mul_sin_eq_unit (ξ : ℝ) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (ξ * Real.sin u) * Real.sin u =
      ∫ w in (0 : ℝ)..1, Real.sin (ξ * w) * (w / Real.sqrt (1 - w ^ 2)) := by
  let φ : ℝ → ℝ := fun w ↦ Real.sin (ξ * w) * (w / Real.sqrt (1 - w ^ 2))
  have h_inv_int : IntervalIntegrable (fun w : ℝ ↦ (Real.sqrt (1 - w ^ 2))⁻¹) volume 0 1 :=
    ODE.intervalIntegrable_inv_sqrt_right_turning
      (Q := fun w ↦ -w) (U := fun w ↦ w ^ 2) (E := 1) zero_lt_one
      (fun w ↦ ((hasDerivAt_id w).pow 2).congr_deriv (by simp))
      (fun w hw ↦ by
        have hlt : w ^ 2 < 1 ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hw.1, abs_of_pos zero_lt_one]; exact hw.2)
        linarith)
      (by norm_num) (by norm_num)
  have h_mul_cont : ContinuousOn (fun w : ℝ ↦ Real.sin (ξ * w) * w) (uIcc 0 1) := by fun_prop
  have hφ_int : IntervalIntegrable φ volume 0 1 :=
    (h_inv_int.mul_continuousOn h_mul_cont).congr fun w _ ↦ by dsimp only [φ]; ring
  have hφ_on : IntegrableOn φ (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hφ_int
  have hF_cont : ContinuousOn (fun x : ℝ ↦ ∫ w in (0 : ℝ)..x, φ w) (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hφ_on
  have h_sub : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∫ u in (0 : ℝ)..b, Real.sin (ξ * Real.sin u) * Real.sin u =
        ∫ w in (0 : ℝ)..(Real.sin b), φ w := by
    intro b hb
    have h_deriv : ∀ u ∈ uIcc 0 b, HasDerivAt Real.sin (Real.cos u) u :=
      fun u _ ↦ Real.hasDerivAt_sin u
    have h_cont_cos : ContinuousOn Real.cos (uIcc 0 b) := Real.continuous_cos.continuousOn
    have h_img_lt : ∀ w ∈ Real.sin '' uIcc 0 b, w ^ 2 < 1 := by
      rintro w ⟨u, hu, rfl⟩
      rw [uIcc_of_le hb.1.le] at hu
      have hu_nonneg : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, hb.2, Real.pi_pos])
      have hu_lt_one : Real.sin u < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos, hu.1], by linarith [hu.2, hb.2]⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ (lt_of_le_of_lt hu.2 hb.2)
      nlinarith
    have hφ_cont : ContinuousOn φ (Real.sin '' uIcc 0 b) := by
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      refine continuousOn_id.div ?_ fun w hw ↦ ?_
      · exact (Continuous.continuousOn (by fun_prop)).sqrt
      · exact (Real.sqrt_pos.mpr (sub_pos.mpr (h_img_lt w hw))).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' h_deriv h_cont_cos hφ_cont
    rw [Real.sin_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hb.1.le] at hu
    have hcos_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], lt_of_le_of_lt hu.2 hb.2⟩
    have hsqrt : Real.sqrt (1 - Real.sin u ^ 2) = Real.cos u := by
      rw [show 1 - Real.sin u ^ 2 = Real.cos u ^ 2 by linarith [Real.sin_sq_add_cos_sq u],
        Real.sqrt_sq hcos_pos.le]
    dsimp only [Function.comp_def, φ]
    rw [hsqrt]
    field_simp [hcos_pos.ne']
  have hL_tend : Tendsto (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, Real.sin (ξ * Real.sin u) * Real.sin u)
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (ξ * Real.sin u) * Real.sin u)) := by
    have hcont : Continuous (fun b : ℝ ↦
        ∫ u in (0 : ℝ)..b, Real.sin (ξ * Real.sin u) * Real.sin u) :=
      intervalIntegral.continuous_primitive (fun a b ↦ (by fun_prop : Continuous fun u : ℝ ↦
        Real.sin (ξ * Real.sin u) * Real.sin u).intervalIntegrable a b) 0
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_tend : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝[Icc (0 : ℝ) 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsin_pi2 : ContinuousAt Real.sin (Real.pi / 2) := Real.continuous_sin.continuousAt
      simpa [Real.sin_pi_div_two] using hsin_pi2.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with b hb
      exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hb.1.le (by linarith [hb.2, Real.pi_pos]),
        Real.sin_le_one b⟩
  have hR_tend : Tendsto (fun b : ℝ ↦ ∫ w in (0 : ℝ)..(Real.sin b), φ w)
      (𝓝[<] (Real.pi / 2)) (𝓝 (∫ w in (0 : ℝ)..1, φ w)) :=
    (hF_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp hsin_tend
  have hL_eq_R : Tendsto (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, Real.sin (ξ * Real.sin u) * Real.sin u)
      (𝓝[<] (Real.pi / 2)) (𝓝 (∫ w in (0 : ℝ)..1, φ w)) := by
    refine hR_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with b hb
    exact (h_sub b hb).symm
  exact tendsto_nhds_unique hL_tend hL_eq_R

/-- Bessel integral identity (`main.tex`, line 272):
`∫ s in 0..(2π), sin(ξ cos s) cos s = 2π J_1(ξ)`. -/
theorem integral_sin_mul_cos_eq_two_pi_mul_besselJ_one (ξ : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (ξ * Real.cos s) * Real.cos s =
      2 * Real.pi * Real.besselJ 1 ξ := by
  have hja := congrArg Complex.im (Real.integral_jacobiAnger_phase 1 ξ 0)
  have hint_im : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * ((Real.cos (θ - 0) : ℝ) : ℂ))).im =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((Real.cos (θ - 0) : ℝ) : ℂ))).im := by
    have hcont : Continuous (fun θ : ℝ ↦
        Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((Real.cos (θ - 0) : ℝ) : ℂ))) := by fun_prop
    exact (Complex.imCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable 0 (2 * Real.pi))).symm
  rw [hint_im] at hja
  have hcongr_im : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * ((Real.cos (θ - 0) : ℝ) : ℂ))).im) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos (ξ * Real.cos θ)) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (ξ * Real.cos θ) * Real.cos θ := by
    have hpt : ∀ θ : ℝ,
        (Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((Real.cos (θ - 0) : ℝ) : ℂ))).im =
        Real.sin θ * Real.cos (ξ * Real.cos θ) + Real.sin (ξ * Real.cos θ) * Real.cos θ := by
      intro θ
      rw [sub_zero, Nat.cast_one, ← Complex.exp_add,
        show Complex.I * (1 : ℂ) * (θ : ℂ) + Complex.I * (ξ : ℂ) * (Real.cos θ : ℂ) =
          (((θ + ξ * Real.cos θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        Real.sin_add]
      ring
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ Real.sin θ * Real.cos (ξ * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Real.sin θ * Real.cos (ξ * Real.cos θ)).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ Real.sin (ξ * Real.cos θ) * Real.cos θ) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Real.sin (ξ * Real.cos θ) * Real.cos θ).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, intervalIntegral.integral_add hi1 hi2]
  have hodd_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos (ξ * Real.cos θ) = 0 := by
    let g : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.cos (ξ * Real.cos θ)
    have hcomp := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    have hneg : (∫ θ in (0 : ℝ)..(2 * Real.pi), g (2 * Real.pi - θ)) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [g]; rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]; ring
    rw [sub_zero, sub_self, hneg] at hcomp
    linarith
  rw [hcongr_im, hodd_int, zero_add] at hja
  simpa [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] using hja

/-- Unit-interval Bessel quadrature identity (`main.tex`, lines 271–272):
`4 * ∫ w in 0..1, sin(ξ w) * (w / √(1 - w^2)) = 2π J_1(ξ)`. -/
theorem integral_unit_sin_mul_div_sqrt_eq_two_pi_mul_besselJ_one (ξ : ℝ) :
    4 * ∫ w in (0 : ℝ)..1, Real.sin (ξ * w) * (w / Real.sqrt (1 - w ^ 2)) =
      2 * Real.pi * Real.besselJ 1 ξ := by
  rw [← integral_half_pi_sin_mul_sin_eq_unit ξ, ← integral_sin_mul_cos_eq_four_mul_half_pi ξ,
    integral_sin_mul_cos_eq_two_pi_mul_besselJ_one ξ]

/-- Bessel's differential equation of order one (`main.tex`, line 278):
`ξ^2 J_1''(ξ) + ξ J_1'(ξ) + (ξ^2 - 1) J_1(ξ) = 0`. -/
theorem besselJ_one_ode (ξ : ℝ) :
    ξ ^ 2 * deriv (deriv (Real.besselJ 1)) ξ + ξ * deriv (Real.besselJ 1) ξ +
      (ξ ^ 2 - 1) * Real.besselJ 1 ξ = 0 := by
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (Real.besselJ 1) := by
    simpa using Real.contDiff_besselJ_natCast 1
  have hd1 : ∀ x : ℝ, HasDerivAt (Real.besselJ 1) (deriv (Real.besselJ 1) x) x := fun x ↦
    ((hc1.differentiable (by decide)).differentiableAt).hasDerivAt
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv (Real.besselJ 1)) (deriv (deriv (Real.besselJ 1)) x) x :=
    fun x ↦
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
        (((hc1.fderiv_right (m := 1) (by decide)).differentiable
          (by decide)).differentiableAt)).hasDerivAt
  have hrel : ∀ x : ℝ, Real.besselJ 1 x + x * deriv (Real.besselJ 1) x = x * Real.besselJ 0 x := by
    intro x
    have hprod : HasDerivAt (fun y : ℝ ↦ y * Real.besselJ 1 y)
        (1 * Real.besselJ 1 x + x * deriv (Real.besselJ 1) x) x :=
      (hasDerivAt_id x).mul (hd1 x)
    linarith [hprod.unique (Real.hasDerivAt_mul_besselJ_one x)]
  have hlhs : HasDerivAt (fun x : ℝ ↦ Real.besselJ 1 x + x * deriv (Real.besselJ 1) x)
      (deriv (Real.besselJ 1) ξ +
        (1 * deriv (Real.besselJ 1) ξ + ξ * deriv (deriv (Real.besselJ 1)) ξ)) ξ :=
    (hd1 ξ).add ((hasDerivAt_id ξ).mul (hd2 ξ))
  have hrhs : HasDerivAt (fun x : ℝ ↦ x * Real.besselJ 0 x)
      (1 * Real.besselJ 0 ξ + ξ * (-Real.besselJ 1 ξ)) ξ :=
    (hasDerivAt_id ξ).mul (Real.hasDerivAt_besselJ_zero ξ)
  rw [show (fun x : ℝ ↦ Real.besselJ 1 x + x * deriv (Real.besselJ 1) x) =
    fun x : ℝ ↦ x * Real.besselJ 0 x from funext hrel] at hlhs
  have heq := hlhs.unique hrhs
  have hrel_ξ := hrel ξ
  linear_combination ξ * heq - hrel_ξ

/-- Power series expansion of `J_1(ξ)` (`main.tex`, line 280):
`J_1(ξ) = ∑_{m=0}^∞ (-1)^m / (m! (m+1)!) (ξ / 2)^(2m + 1)`. -/
theorem hasSum_besselJ_one (ξ : ℝ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) *
        (ξ / 2) ^ (2 * m + 1))
      (Real.besselJ 1 ξ) := by
  simpa [div_mul_eq_mul_div] using Real.hasSum_besselJ_natCast 1 ξ

/-- Value at zero (`main.tex`, line 282): `J_1(0) = 0`. -/
theorem besselJ_one_zero : Real.besselJ 1 0 = 0 := by
  have h := hasSum_besselJ_one 0
  have h0 :
      (fun m : ℕ ↦ (-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) *
        ((0 : ℝ) / 2) ^ (2 * m + 1)) =
      fun _ ↦ 0 := by
    ext m
    simp [zero_pow (Nat.succ_ne_zero (2 * m))]
  rw [h0] at h
  exact h.unique hasSum_zero

/-- Large-argument asymptotic expansion (`main.tex`, line 284):
`J_1(ξ) - √(2 / (π ξ)) * cos (ξ - 3π / 4) = O(ξ ^ (-3 / 2))` as `ξ → +∞`. -/
theorem besselJ_one_isBigO_sub :
    IsBigO atTop
      (fun ξ : ℝ ↦ Real.besselJ 1 ξ -
        Real.sqrt (2 / (Real.pi * ξ)) * Real.cos (ξ - 3 * Real.pi / 4))
      (fun ξ : ℝ ↦ ξ ^ (-(3 / 2 : ℝ))) :=
  besselJ_one_sub_hankel_lead_isBigO

/-- `J_1` has infinitely many positive zeros (`main.tex`, line 281). -/
theorem infinite_posZeros_besselJ_one :
    {ξ : ℝ | 0 < ξ ∧ Real.besselJ 1 ξ = 0}.Infinite := by
  simpa using Real.infinite_posZeros_besselJ_natCast 1

/-- Every positive zero of `J_1` is simple (`J_1'(ξ) ≠ 0`) (`main.tex`, line 281). -/
theorem deriv_besselJ_one_ne_zero_of_eq_zero {ξ : ℝ} (hξ : 0 < ξ) (hz : Real.besselJ 1 ξ = 0) :
    deriv (Real.besselJ 1) ξ ≠ 0 := by
  simpa using Real.deriv_besselJ_natCast_ne_zero_of_eq_zero 1 hξ (by simpa using hz)

/-- Variational criterion at `λ = 0` (`main.tex`, lines 285–287): for `ξ > 0`,
`∂T/∂λ(ξ, 0) = 0 ↔ J_1(ξ) = 0`. -/
theorem deriv_param_evenCenterPeriod_potentialSystem_zero_iff {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (fun lam ↦
      evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam ξ)) 0 = 0 ↔
      Real.besselJ 1 ξ = 0 := by
  obtain ⟨_, _, _, _, _, _, hiff⟩ := exists_perturbed_potential_family_at_zero hξ
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ξ * Real.cos θ * Real.sin (ξ * Real.cos θ)) =
      ξ * (2 * Real.pi * Real.besselJ 1 ξ) := by
    rw [← integral_sin_mul_cos_eq_two_pi_mul_besselJ_one ξ, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hiff, hcongr, mul_eq_zero, mul_eq_zero]
  simp [hξ.ne', Real.pi_pos.ne']

/-- Variational criterion at `λ = 0` for `Dynamics.centerPeriodFun` (`main.tex`, lines 285–287):
for `ξ > 0`, `d/dλ [centerPeriodFun (potentialPlanarVec g_λ) Set.univ (ξ, 0)]|_{λ = 0} = 0 ↔
J_1(ξ) = 0`. -/
theorem deriv_param_centerPeriodFun_potentialSystem_zero_iff {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (fun lam ↦
      Dynamics.centerPeriodFun (potentialPlanarVec (potentialSystemForce lam)) Set.univ
        (ξ, 0)) 0 = 0 ↔
      Real.besselJ 1 ξ = 0 := by
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ξ * Real.cos θ * Real.sin (ξ * Real.cos θ)) =
      ξ * (2 * Real.pi * Real.besselJ 1 ξ) := by
    rw [← integral_sin_mul_cos_eq_two_pi_mul_besselJ_one ξ,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [centerPeriodFun_potentialSystem_variation_deriv_zero_iff hξ, hcongr, mul_eq_zero,
    mul_eq_zero]
  simp [hξ.ne', Real.pi_pos.ne']

/-- Chain rule between energy and turning-point parametrizations (`main.tex`, line 288):
for any global even center `(g, G)` whose period function `T` is differentiable on `(0, ∞)`
and `ξ > 0`, `d/dξ [T(G(ξ))] = g(ξ) T'(G(ξ))`. -/
theorem deriv_evenCenterPeriod_comp_energy {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
    (hT_diff : DifferentiableOn ℝ (evenCenterPeriod G) (Ioi 0)) {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (fun u : ℝ ↦ evenCenterPeriod G (G u)) ξ = g ξ * deriv (evenCenterPeriod G) (G ξ) := by
  have hGξ : 0 < G ξ := hc.energy_pos_of_ne hξ.ne'
  have hTd : DifferentiableAt ℝ (evenCenterPeriod G) (G ξ) :=
    hT_diff.differentiableAt (Ioi_mem_nhds hGξ)
  have hcomp := hTd.hasDerivAt.comp ξ (hc.hasDerivAt_energy ξ)
  simpa [Function.comp_def, mul_comm] using hcomp.deriv

/-- Equivalence of critical periods under energy vs turning-point parametrization
(`main.tex`, lines 288–290): for `λ` in `IsGlobalPotentialParam` and `ξ > 0`,
`d/dξ [T(G_λ(ξ))] = 0 ↔ T'(G_λ(ξ)) = 0`. -/
theorem deriv_evenCenterPeriod_comp_energy_eq_zero_iff {lam ξ : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hξ : 0 < ξ) :
    deriv (fun u : ℝ ↦ evenCenterPeriod (potentialSystemEnergy lam)
      (potentialSystemEnergy lam u)) ξ = 0 ↔
      deriv (evenCenterPeriod (potentialSystemEnergy lam))
        (potentialSystemEnergy lam ξ) = 0 := by
  rw [deriv_evenCenterPeriod_comp_energy (isGlobalEvenCenter_potentialSystem hlam)
    (differentiableOn_evenCenterPeriod_potentialSystem hlam) hξ, mul_eq_zero]
  exact or_iff_right (hlam ξ hξ).ne'

end Papers.arxiv_2210_10245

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

public import Papers.arxiv_2210_10245.GlobalCenter
public import Papers.arxiv_2210_10245.GlobalParamThreshold
public import Papers.arxiv_2210_10245.PeriodAsymptotics

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Theorem: Alternating Quadrature, $2\pi$-Periodic Orbits, and Infinitely Many Critical Periods

Formalization of the alternating quadrature bounds (`\eqref{GJTHK}`–`\eqref{GJTHKB}`), countable
infinitely many $2\pi$-periodic orbits, and Theorem `\ref{MRT}`
(`main.tex`, `arXiv:2210.10245v2`, lines 155–158 and 297–319) for
the planar potential system $x' = -y$, $y' = x + \lambda \sin x$:

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - Lines 155–158 and 297–319 (`Theorem \ref{MRT}` at lines 155–158 and 319, `\eqref{GJTHK}` at
    lines 303–311, `\eqref{GJTHKB}` at lines 313–317): main critical-period and periodic-orbit
    theorems below.

## Main declarations

* **Turning points & alternating quadrature bounds (`\eqref{GJTHK}`, `\eqref{GJTHKB}`)**:
  `Papers.arxiv_2210_10245.potentialSystemEnergy_two_mul_nat_mul_pi`,
  `Papers.arxiv_2210_10245.turningPoint_two_mul_nat_mul_pi`,
  `Papers.arxiv_2210_10245.potentialSystemEnergy_two_mul_add_one_mul_pi`,
  `Papers.arxiv_2210_10245.turningPoint_two_mul_add_one_mul_pi`,
  `Papers.arxiv_2210_10245.two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi`,
  `Papers.arxiv_2210_10245.two_pi_le_evenCenterPeriod_two_mul_nat_mul_pi`,
  `Papers.arxiv_2210_10245.evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi`,
  `Papers.arxiv_2210_10245.evenCenterPeriod_two_mul_add_one_mul_pi_le_two_pi`,
  `Papers.arxiv_2210_10245.evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi`,
  `Papers.arxiv_2210_10245.two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi`.
* **Infinitely many $2\pi$-periodic solutions**:
  `Papers.arxiv_2210_10245.exists_two_pi_period_energy_mem_Ioo`,
  `Papers.arxiv_2210_10245.infinite_two_pi_period_energies`,
  `Papers.arxiv_2210_10245.exists_two_pi_periodic_orbit_mem_Ioo`,
  `Papers.arxiv_2210_10245.exists_criticalPeriod_between_two_pi_energies`.
* **Main Theorem (`Theorem \ref{MRT}`) & `Dynamics.centerPeriodFun` bridges**:
  `Papers.arxiv_2210_10245.main_theorem_infinitely_many_critical_periods`,
  `Papers.arxiv_2210_10245.main_theorem_infinitely_many_critical_periods_mem_Ico`,
  `Papers.arxiv_2210_10245.main_theorem_infinitely_many_critical_periods_mem_Icc`,
  `Papers.arxiv_2210_10245.main_theorem_centerPeriodFun_infinitely_many_critical_periods`,
  `Papers.arxiv_2210_10245.main_theorem_abscissa_infinitely_many_critical_periods`,
  `Papers.arxiv_2210_10245.main_theorem_witness_one`,
  `Papers.arxiv_2210_10245.main_theorem_witness_neg_one`,
  `Papers.arxiv_2210_10245.main_theorem_witness_two`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Part 1: Turning points and alternating quadrature (`\eqref{GJTHK}`, `\eqref{GJTHKB}`) -/

/-- Potential energy at `x_k = 2kπ`: `G_λ(2kπ) = 2(kπ)^2` (`main.tex`, line 305). -/
theorem potentialSystemEnergy_two_mul_nat_mul_pi (lam : ℝ) (k : ℕ) :
    potentialSystemEnergy lam (2 * (k : ℝ) * Real.pi) = 2 * ((k : ℝ) * Real.pi) ^ 2 := by
  rw [potentialSystemEnergy_apply,
    show 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_nat_mul_two_pi]
  ring

/-- Right turning point for `h_k = 2(kπ)^2` (`k ≥ 1`): `x_h = 2kπ` (`main.tex`, lines 303–305). -/
theorem turningPoint_two_mul_nat_mul_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) {k : ℕ} (hk : 1 ≤ k) :
    turningPoint (potentialSystemEnergy lam) (2 * ((k : ℝ) * Real.pi) ^ 2) =
      2 * (k : ℝ) * Real.pi := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [← potentialSystemEnergy_two_mul_nat_mul_pi lam k]
  exact turningPoint_eq_of_eq (isGlobalEvenCenter_potentialSystem hlam) (by positivity)

/-- Potential energy at `x̄_k = (2k + 1)π`: `G_λ((2k + 1)π) = ((2k + 1)π)^2 / 2 + 2λ`
(`main.tex`, line 313). -/
theorem potentialSystemEnergy_two_mul_add_one_mul_pi (lam : ℝ) (k : ℕ) :
    potentialSystemEnergy lam ((2 * (k : ℝ) + 1) * Real.pi) =
      ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam := by
  rw [potentialSystemEnergy_apply,
    show (2 * (k : ℝ) + 1) * Real.pi = (k : ℝ) * (2 * Real.pi) + Real.pi by ring,
    Real.cos_nat_mul_two_pi_add_pi]
  ring

/-- Right turning point for `h̄_k = ((2k + 1)π)^2 / 2 + 2λ`: `x_h = (2k + 1)π`
(`main.tex`, line 313). -/
theorem turningPoint_two_mul_add_one_mul_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (k : ℕ) :
    turningPoint (potentialSystemEnergy lam) (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam) =
      (2 * (k : ℝ) + 1) * Real.pi := by
  rw [← potentialSystemEnergy_two_mul_add_one_mul_pi lam k]
  exact turningPoint_eq_of_eq (isGlobalEvenCenter_potentialSystem hlam) (by positivity)

private lemma harmonic_half_integral_eq_two_pi {a : ℝ} (ha : 0 < a) :
    2 * Real.sqrt 2 * ∫ x in (0 : ℝ)..a, (Real.sqrt (a ^ 2 / 2 - x ^ 2 / 2))⁻¹ = 2 * Real.pi := by
  have hcongr : (∫ x in (0 : ℝ)..a, (Real.sqrt (a ^ 2 / 2 - x ^ 2 / 2))⁻¹) =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..a, (Real.sqrt (a ^ 2 - x ^ 2))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have halg : a ^ 2 / 2 - x ^ 2 / 2 = (1 / 2) * (a ^ 2 - x ^ 2) := by ring
    rw [halg, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one, one_div,
      mul_inv, inv_inv, mul_comm]
  rw [hcongr, MeasureTheory.integral_inv_sqrt_sub_sq ha,
    show 2 * Real.sqrt 2 * (Real.sqrt 2 * (Real.pi / 2)) =
      (Real.sqrt 2 * Real.sqrt 2) * Real.pi by ring,
    Real.mul_self_sqrt zero_le_two]

private lemma intervalIntegrable_inv_sqrt_potential_half {lam a : ℝ}
    (hlam : IsGlobalPotentialParam lam) (ha : 0 < a) :
    IntervalIntegrable
      (fun x ↦ (Real.sqrt (potentialSystemEnergy lam a - potentialSystemEnergy lam x))⁻¹)
      volume 0 a := by
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have h2 := ODE.intervalIntegrable_inv_sqrt_right_turning
    (Q := fun x ↦ -potentialSystemForce lam x)
    (U := fun x ↦ 2 * potentialSystemEnergy lam x) (E := 2 * potentialSystemEnergy lam a) ha
    (fun x ↦ ((hc.hasDerivAt_energy x).const_mul 2).congr_deriv (by ring))
    (fun x hx ↦ by have hlt := hc.strictMonoOn_energy hx.1 ha.le hx.2; linarith)
    rfl (by linarith [hc.force_pos a ha])
  refine (h2.const_mul (Real.sqrt 2)).congr fun x _ ↦ ?_
  rw [show 2 * potentialSystemEnergy lam a - 2 * potentialSystemEnergy lam x =
    2 * (potentialSystemEnergy lam a - potentialSystemEnergy lam x) by ring,
    Real.sqrt_mul zero_le_two, mul_inv]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma intervalIntegrable_inv_sqrt_harmonic_half {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun x ↦ (Real.sqrt (a ^ 2 / 2 - x ^ 2 / 2))⁻¹) volume 0 a := by
  have h2 := ODE.intervalIntegrable_inv_sqrt_right_turning
    (Q := fun x ↦ -x) (U := fun x ↦ x ^ 2) (E := a ^ 2) ha
    (fun x ↦ ((hasDerivAt_id x).pow 2).congr_deriv (by simp))
    (fun x hx ↦ sq_lt_sq.mpr (by rw [abs_of_nonneg hx.1, abs_of_pos ha]; exact hx.2))
    rfl (by linarith)
  refine (h2.const_mul (Real.sqrt 2)).congr fun x _ ↦ ?_
  rw [show a ^ 2 - x ^ 2 = 2 * (a ^ 2 / 2 - x ^ 2 / 2) by ring,
    Real.sqrt_mul zero_le_two, mul_inv]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma evenCenterPeriod_lt_two_pi_of_sub_gt {lam a x₀ : ℝ}
    (hlam : IsGlobalPotentialParam lam) (ha : 0 < a) (hx₀ : x₀ ∈ Ioo 0 a)
    (hle : ∀ x ∈ Ioo 0 a, a ^ 2 / 2 - x ^ 2 / 2 ≤
      potentialSystemEnergy lam a - potentialSystemEnergy lam x)
    (hlt : a ^ 2 / 2 - x₀ ^ 2 / 2 <
      potentialSystemEnergy lam a - potentialSystemEnergy lam x₀) :
    evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam a) < 2 * Real.pi := by
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have hGa_pos : 0 < potentialSystemEnergy lam a := hc.energy_pos_of_ne ha.ne'
  rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hGa_pos,
    turningPoint_eq_of_eq hc ha, ← harmonic_half_integral_eq_two_pi ha]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let f : ℝ → ℝ := fun x ↦ (Real.sqrt (potentialSystemEnergy lam a - potentialSystemEnergy lam x))⁻¹
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (a ^ 2 / 2 - x ^ 2 / 2))⁻¹
  have hf_int := intervalIntegrable_inv_sqrt_potential_half hlam ha
  have hg_int := intervalIntegrable_inv_sqrt_harmonic_half ha
  have hsub_pos : 0 < ∫ x in (0 : ℝ)..a, (g x - f x) := by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    have hnonneg : ∀ x ∈ Ioo 0 a, 0 ≤ g x - f x := fun x hx ↦ by
      have hpos1 : 0 < a ^ 2 / 2 - x ^ 2 / 2 := by nlinarith [hx.1, hx.2]
      have hle1 : f x ≤ g x := inv_anti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_le_sqrt (hle x hx))
      linarith
    have hdiff_pos0 : 0 < g x₀ - f x₀ := by
      have hpos1 : 0 < a ^ 2 / 2 - x₀ ^ 2 / 2 := by nlinarith [hx₀.1, hx₀.2]
      have hlt1 : f x₀ < g x₀ :=
        inv_strictAnti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_lt_sqrt hpos1.le hlt)
      linarith
    have hcont_diff : ContinuousAt (fun x ↦ g x - f x) x₀ := by
      have hpos1 : 0 < a ^ 2 / 2 - x₀ ^ 2 / 2 := by nlinarith [hx₀.1, hx₀.2]
      have hpos2 : 0 < potentialSystemEnergy lam a - potentialSystemEnergy lam x₀ := by linarith
      have hg_c : ContinuousAt g x₀ :=
        ((continuousAt_const.sub ((continuousAt_id.pow 2).div_const 2)).sqrt).inv₀
          (Real.sqrt_pos.mpr hpos1).ne'
      have hf_c : ContinuousAt f x₀ :=
        ((continuousAt_const.sub hc.continuous_energy.continuousAt).sqrt).inv₀
          (Real.sqrt_pos.mpr hpos2).ne'
      exact hg_c.sub hf_c
    obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp
      (hcont_diff.tendsto.eventually (Ioi_mem_nhds hdiff_pos0))
    let r := min δ (min x₀ (a - x₀))
    have hr : 0 < r := lt_min hδ (lt_min hx₀.1 (sub_pos.mpr hx₀.2))
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hnonneg x hx)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp (hg_int.sub hf_int))).mpr ?_
    have hsub : Ioo (x₀ - r) (x₀ + r) ⊆ Function.support (fun x ↦ g x - f x) ∩ Ioo 0 a := by
      intro x hx
      have hmem0 : x ∈ Ioo 0 a :=
        ⟨by linarith [hx.1, min_le_right δ (min x₀ (a - x₀)), min_le_left x₀ (a - x₀)],
         by linarith [hx.2, min_le_right δ (min x₀ (a - x₀)), min_le_right x₀ (a - x₀)]⟩
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1, min_le_left δ (min x₀ (a - x₀))],
               by linarith [hx.2, min_le_left δ (min x₀ (a - x₀))]⟩
      exact ⟨(hclose hdist).ne', hmem0⟩
    have hvol : (0 : ENNReal) < volume (Ioo (x₀ - r) (x₀ + r)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol.trans_le (measure_mono hsub)
  rw [intervalIntegral.integral_sub hg_int hf_int] at hsub_pos
  linarith

private lemma two_pi_lt_evenCenterPeriod_of_sub_lt {lam a x₀ : ℝ}
    (hlam : IsGlobalPotentialParam lam) (ha : 0 < a) (hx₀ : x₀ ∈ Ioo 0 a)
    (hle : ∀ x ∈ Ioo 0 a,
      potentialSystemEnergy lam a - potentialSystemEnergy lam x ≤ a ^ 2 / 2 - x ^ 2 / 2)
    (hlt : potentialSystemEnergy lam a - potentialSystemEnergy lam x₀ <
      a ^ 2 / 2 - x₀ ^ 2 / 2) :
    2 * Real.pi < evenCenterPeriod (potentialSystemEnergy lam) (potentialSystemEnergy lam a) := by
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have hGa_pos : 0 < potentialSystemEnergy lam a := hc.energy_pos_of_ne ha.ne'
  rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hGa_pos,
    turningPoint_eq_of_eq hc ha, ← harmonic_half_integral_eq_two_pi ha]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let f : ℝ → ℝ := fun x ↦ (Real.sqrt (potentialSystemEnergy lam a - potentialSystemEnergy lam x))⁻¹
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (a ^ 2 / 2 - x ^ 2 / 2))⁻¹
  have hf_int := intervalIntegrable_inv_sqrt_potential_half hlam ha
  have hg_int := intervalIntegrable_inv_sqrt_harmonic_half ha
  have hsub_pos : 0 < ∫ x in (0 : ℝ)..a, (f x - g x) := by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    have hnonneg : ∀ x ∈ Ioo 0 a, 0 ≤ f x - g x := fun x hx ↦ by
      have hpos1 : 0 < potentialSystemEnergy lam a - potentialSystemEnergy lam x := by
        have := hc.strictMonoOn_energy hx.1.le ha.le hx.2; linarith
      have hle1 : g x ≤ f x := inv_anti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_le_sqrt (hle x hx))
      linarith
    have hdiff_pos0 : 0 < f x₀ - g x₀ := by
      have hpos1 : 0 < potentialSystemEnergy lam a - potentialSystemEnergy lam x₀ := by
        have := hc.strictMonoOn_energy hx₀.1.le ha.le hx₀.2; linarith
      have hlt1 : g x₀ < f x₀ :=
        inv_strictAnti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_lt_sqrt hpos1.le hlt)
      linarith
    have hcont_diff : ContinuousAt (fun x ↦ f x - g x) x₀ := by
      have hpos1 : 0 < a ^ 2 / 2 - x₀ ^ 2 / 2 := by nlinarith [hx₀.1, hx₀.2]
      have hpos2 : 0 < potentialSystemEnergy lam a - potentialSystemEnergy lam x₀ := by
        have := hc.strictMonoOn_energy hx₀.1.le ha.le hx₀.2; linarith
      have hg_c : ContinuousAt g x₀ :=
        ((continuousAt_const.sub ((continuousAt_id.pow 2).div_const 2)).sqrt).inv₀
          (Real.sqrt_pos.mpr hpos1).ne'
      have hf_c : ContinuousAt f x₀ :=
        ((continuousAt_const.sub hc.continuous_energy.continuousAt).sqrt).inv₀
          (Real.sqrt_pos.mpr hpos2).ne'
      exact hf_c.sub hg_c
    obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp
      (hcont_diff.tendsto.eventually (Ioi_mem_nhds hdiff_pos0))
    let r := min δ (min x₀ (a - x₀))
    have hr : 0 < r := lt_min hδ (lt_min hx₀.1 (sub_pos.mpr hx₀.2))
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hnonneg x hx)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp (hf_int.sub hg_int))).mpr ?_
    have hsub : Ioo (x₀ - r) (x₀ + r) ⊆ Function.support (fun x ↦ f x - g x) ∩ Ioo 0 a := by
      intro x hx
      have hmem0 : x ∈ Ioo 0 a :=
        ⟨by linarith [hx.1, min_le_right δ (min x₀ (a - x₀)), min_le_left x₀ (a - x₀)],
         by linarith [hx.2, min_le_right δ (min x₀ (a - x₀)), min_le_right x₀ (a - x₀)]⟩
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1, min_le_left δ (min x₀ (a - x₀))],
               by linarith [hx.2, min_le_left δ (min x₀ (a - x₀))]⟩
      exact ⟨(hclose hdist).ne', hmem0⟩
    have hvol : (0 : ENNReal) < volume (Ioo (x₀ - r) (x₀ + r)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol.trans_le (measure_mono hsub)
  rw [intervalIntegral.integral_sub hf_int hg_int] at hsub_pos
  linarith

/-- Strict lower bound in `\eqref{GJTHK}` (`main.tex`, lines 303–311): for `λ > 0` and `k ≥ 1`,
`2π < T(2(kπ)^2)`. -/
theorem two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hlam_pos : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    2 * Real.pi < evenCenterPeriod (potentialSystemEnergy lam) (2 * ((k : ℝ) * Real.pi) ^ 2) := by
  have hk_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have ha : 0 < 2 * (k : ℝ) * Real.pi := by positivity
  rw [← potentialSystemEnergy_two_mul_nat_mul_pi lam k]
  refine two_pi_lt_evenCenterPeriod_of_sub_lt hlam ha
    ⟨Real.pi_pos, by nlinarith [Real.pi_pos]⟩ (fun x _ ↦ ?_) ?_
  · rw [potentialSystemEnergy_two_mul_nat_mul_pi, potentialSystemEnergy_apply]
    have hcos : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
    nlinarith
  · rw [potentialSystemEnergy_two_mul_nat_mul_pi, potentialSystemEnergy_apply, Real.cos_pi]
    nlinarith

/-- Non-strict lower bound `\eqref{GJTHK}` (`main.tex`, lines 303–311): for `λ > 0` and `k ≥ 1`,
`2π ≤ T(2(kπ)^2)`. -/
theorem two_pi_le_evenCenterPeriod_two_mul_nat_mul_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hlam_pos : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    2 * Real.pi ≤ evenCenterPeriod (potentialSystemEnergy lam) (2 * ((k : ℝ) * Real.pi) ^ 2) :=
  (two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi hlam hlam_pos hk).le

/-- Strict upper bound in `\eqref{GJTHKB}` (`main.tex`, lines 313–317): for `λ > 0` and `k : ℕ`,
`T(((2k + 1)π)^2 / 2 + 2λ) < 2π`. -/
theorem evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hlam_pos : 0 < lam) (k : ℕ) :
    evenCenterPeriod (potentialSystemEnergy lam)
      (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam) < 2 * Real.pi := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity
  rw [← potentialSystemEnergy_two_mul_add_one_mul_pi lam k]
  refine evenCenterPeriod_lt_two_pi_of_sub_gt hlam ha
    ⟨half_pos Real.pi_pos, by nlinarith [Real.pi_pos]⟩ (fun x _ ↦ ?_) ?_
  · rw [potentialSystemEnergy_two_mul_add_one_mul_pi, potentialSystemEnergy_apply]
    have hcos : 0 ≤ 1 + Real.cos x := by linarith [Real.neg_one_le_cos x]
    nlinarith
  · rw [potentialSystemEnergy_two_mul_add_one_mul_pi, potentialSystemEnergy_apply,
      Real.cos_pi_div_two]
    nlinarith

/-- Non-strict upper bound `\eqref{GJTHKB}` (`main.tex`, lines 313–317): for `λ > 0` and `k : ℕ`,
`T(((2k + 1)π)^2 / 2 + 2λ) ≤ 2π`. -/
theorem evenCenterPeriod_two_mul_add_one_mul_pi_le_two_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hlam_pos : 0 < lam) (k : ℕ) :
    evenCenterPeriod (potentialSystemEnergy lam)
      (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam) ≤ 2 * Real.pi :=
  (evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi hlam hlam_pos k).le

/-- Symmetric strict upper bound for `λ < 0` (`main.tex`, lines 301, 303–311): for `λ < 0` and
`k ≥ 1`, `T(2(kπ)^2) < 2π`. -/
theorem evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hlam_neg : lam < 0) {k : ℕ} (hk : 1 ≤ k) :
    evenCenterPeriod (potentialSystemEnergy lam) (2 * ((k : ℝ) * Real.pi) ^ 2) < 2 * Real.pi := by
  have hk_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have ha : 0 < 2 * (k : ℝ) * Real.pi := by positivity
  rw [← potentialSystemEnergy_two_mul_nat_mul_pi lam k]
  refine evenCenterPeriod_lt_two_pi_of_sub_gt hlam ha
    ⟨Real.pi_pos, by nlinarith [Real.pi_pos]⟩ (fun x _ ↦ ?_) ?_
  · rw [potentialSystemEnergy_two_mul_nat_mul_pi, potentialSystemEnergy_apply]
    have hcos : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
    nlinarith
  · rw [potentialSystemEnergy_two_mul_nat_mul_pi, potentialSystemEnergy_apply, Real.cos_pi]
    nlinarith

/-- Symmetric strict lower bound for `λ < 0` (`main.tex`, lines 301, 313–317): for `λ < 0` and
`k : ℕ`, `2π < T(((2k + 1)π)^2 / 2 + 2λ)`. -/
theorem two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hlam_neg : lam < 0) (k : ℕ) :
    2 * Real.pi < evenCenterPeriod (potentialSystemEnergy lam)
      (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam) := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity
  rw [← potentialSystemEnergy_two_mul_add_one_mul_pi lam k]
  refine two_pi_lt_evenCenterPeriod_of_sub_lt hlam ha
    ⟨half_pos Real.pi_pos, by nlinarith [Real.pi_pos]⟩ (fun x _ ↦ ?_) ?_
  · rw [potentialSystemEnergy_two_mul_add_one_mul_pi, potentialSystemEnergy_apply]
    have hcos : 0 ≤ 1 + Real.cos x := by linarith [Real.neg_one_le_cos x]
    nlinarith
  · rw [potentialSystemEnergy_two_mul_add_one_mul_pi, potentialSystemEnergy_apply,
      Real.cos_pi_div_two]
    nlinarith

/-! ### Part 2: Countable infinitely many `2π`-periodic solutions (`main.tex`, line 319) -/

private lemma energy_even_lt_energy_odd {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) {k : ℕ} (hk : 1 ≤ k) :
    2 * ((k : ℝ) * Real.pi) ^ 2 < ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam := by
  have hk_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hpi_ge : 2 ≤ Real.pi := Real.two_le_pi
  have hlam_ge : -1 ≤ lam := hlam.neg_one_le
  have hpi_sq : 4 ≤ Real.pi ^ 2 := by nlinarith
  nlinarith

/-- Existence of a `2π`-period energy level in `(h_k, h̄_k)` for every `k ≥ 1` and global-center
parameter `λ ≠ 0` (`main.tex`, line 319). -/
theorem exists_two_pi_period_energy_mem_Ioo {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ h ∈ Ioo (2 * ((k : ℝ) * Real.pi) ^ 2) (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam),
      evenCenterPeriod (potentialSystemEnergy lam) h = 2 * Real.pi := by
  let a := 2 * ((k : ℝ) * Real.pi) ^ 2
  let b := ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := energy_even_lt_energy_odd hlam hk
  have hcont : ContinuousOn (evenCenterPeriod (potentialSystemEnergy lam)) (Icc a b) :=
    (differentiableOn_evenCenterPeriod_potentialSystem hlam).continuousOn.mono
      fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hTa := evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi hlam hneg hk
    have hTb := two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi hlam hneg k
    obtain ⟨h, hh, hTh⟩ := intermediate_value_Ioo hab.le hcont ⟨hTa, hTb⟩
    exact ⟨h, hh, hTh⟩
  · have hTa := two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi hlam hpos hk
    have hTb := evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi hlam hpos k
    obtain ⟨h, hh, hTh⟩ := intermediate_value_Ioo' hab.le hcont ⟨hTb, hTa⟩
    exact ⟨h, hh, hTh⟩

/-- Infinitely many positive energy levels have minimal period `2π` (`main.tex`, line 319). -/
theorem infinite_two_pi_period_energies {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) :
    {h : ℝ | 0 < h ∧ evenCenterPeriod (potentialSystemEnergy lam) h = 2 * Real.pi}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  let k := Nat.succ (Nat.ceil (max B 0))
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨h, hh, hTh⟩ := exists_two_pi_period_energy_mem_Ioo hlam hne hk
  have hk_ge : max B 0 ≤ (k : ℝ) := by
    have hceil : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
    have hsucc : (Nat.ceil (max B 0) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    exact hceil.trans hsucc
  have hk_ge1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have ha_pos : 0 < 2 * ((k : ℝ) * Real.pi) ^ 2 := by positivity
  have h_le : h ≤ B := hB ⟨lt_trans ha_pos hh.1, hTh⟩
  have hk_lt_a : (k : ℝ) < 2 * ((k : ℝ) * Real.pi) ^ 2 := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hpi_sq : 4 ≤ Real.pi ^ 2 := by nlinarith
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc (k : ℝ) ≤ (k : ℝ) ^ 2 := hk_sq
      _ < 2 * (k : ℝ) ^ 2 * 4 := by nlinarith
      _ ≤ 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by nlinarith
      _ = 2 * ((k : ℝ) * Real.pi) ^ 2 := by ring
  linarith [le_max_left B 0, hh.1]

/-- Existence of a non-constant `2π`-periodic solution of `x' = -y`, `y' = x + λ sin x` with
minimal period `2π` in every interval `(h_k, h̄_k)` (`k ≥ 1`) (`main.tex`, line 319). -/
theorem exists_two_pi_periodic_orbit_mem_Ioo {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ h ∈ Ioo (2 * ((k : ℝ) * Real.pi) ^ 2) (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam),
      ∃ x y : ℝ → ℝ, IsPlanarPotentialSol (potentialSystemForce lam) x y ∧
        (∀ t : ℝ, y t ^ 2 / 2 + potentialSystemEnergy lam (x t) = h) ∧
        Function.Periodic x (2 * Real.pi) ∧
        Function.Periodic y (2 * Real.pi) ∧
        (∀ T' : ℝ, 0 < T' → Function.Periodic x T' → Function.Periodic y T' → 2 * Real.pi ≤ T') ∧
        ¬ (∀ t : ℝ, x t = x 0 ∧ y t = y 0) := by
  obtain ⟨h, hh, hTh⟩ := exists_two_pi_period_energy_mem_Ioo hlam hne hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := lt_trans (by positivity) hh.1
  have hg_cont : Continuous (potentialSystemForce lam) :=
    continuous_id.add (continuous_const.mul Real.continuous_sin)
  obtain ⟨x, y, hsol, henerg, hpx, hpy, hleast, hnonconst⟩ :=
    exists_periodic_orbit_of_isGlobalEvenCenter
      (isGlobalEvenCenter_potentialSystem hlam) hg_cont hh_pos
  rw [hTh] at hpx hpy hleast
  exact ⟨h, hh, x, y, hsol, henerg, hpx, hpy, hleast, hnonconst⟩

/-! ### Part 3: Main Theorem (`Theorem \ref{MRT}`, `main.tex`, lines 155–158, 319) -/

private lemma isCriticalPeriod_of_deriv_eq_zero {lam c : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) (hc : c ∈ Ioi (0 : ℝ))
    (hd0 : deriv (evenCenterPeriod (potentialSystemEnergy lam)) c = 0) :
    IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := by
  let T := evenCenterPeriod (potentialSystemEnergy lam)
  have hT_an : AnalyticOnNhd ℝ T (Ioi 0) := analyticOnNhd_evenCenterPeriod_potentialSystem hlam
  have hT'_an : AnalyticOnNhd ℝ (deriv T) (Ioi 0) := fun z hz ↦ (hT_an z hz).deriv
  have hT_diff : DifferentiableOn ℝ T (Ioi 0) :=
    differentiableOn_evenCenterPeriod_potentialSystem hlam
  refine ⟨hc, hd0 ▸ (hT_diff.differentiableAt (Ioi_mem_nhds hc)).hasDerivAt, ?_⟩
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
    have hall_zero : EqOn (deriv T) 0 (Ioi 0) :=
      hT'_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi hc hfreq
    let a₁ : ℝ := 2 * ((1 : ℕ) * Real.pi) ^ 2
    let b₁ : ℝ := ((2 * (1 : ℕ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam
    have ha₁ : 0 < a₁ := by dsimp only [a₁]; positivity
    have hab₁ : a₁ < b₁ := energy_even_lt_energy_odd hlam le_rfl
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope T (deriv T) hab₁
      (hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le ha₁ hu.1)
      fun u hu ↦ (hT_diff.differentiableAt (Ioi_mem_nhds (lt_trans ha₁ hu.1))).hasDerivAt
    have hξ_pos : ξ ∈ Ioi (0 : ℝ) := lt_trans ha₁ hξ.1
    rw [hall_zero hξ_pos, Pi.zero_apply] at hξ_eq
    have hsub0 : T b₁ - T a₁ = 0 :=
      (div_eq_zero_iff.mp hξ_eq.symm).resolve_right (sub_ne_zero.mpr hab₁.ne')
    have hTab : T a₁ = T b₁ := by linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h1 := evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi hlam hneg le_rfl
      have h2 := two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi hlam hneg 1
      dsimp only [T, a₁, b₁] at hTab
      simp only [Nat.cast_one, one_mul] at hTab h1 h2
      linarith
    · have h1 := two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi hlam hpos le_rfl
      have h2 := evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi hlam hpos 1
      dsimp only [T, a₁, b₁] at hTab
      simp only [Nat.cast_one, one_mul] at hTab h1 h2
      linarith
  · exact hne'

private lemma isStrictLocalMinPeriod_of_isLocalMin {lam c : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) (hc : c ∈ Ioi (0 : ℝ))
    (hmin : IsLocalMin (evenCenterPeriod (potentialSystemEnergy lam)) c) :
    IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := by
  let T := evenCenterPeriod (potentialSystemEnergy lam)
  have hT_diff : DifferentiableOn ℝ T (Ioi 0) :=
    differentiableOn_evenCenterPeriod_potentialSystem hlam
  have hcrit := isCriticalPeriod_of_deriv_eq_zero hlam hne hc hmin.deriv_eq_zero
  obtain ⟨δ₁, hδ₁, hne_deriv⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcrit.2.2)
  obtain ⟨δ₂, hδ₂, hle_min⟩ := Metric.eventually_nhds_iff.mp hmin
  let δ := min (c / 2) (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min (half_pos hc) (lt_min hδ₁ hδ₂)
  refine ⟨hc, eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩)⟩
  intro E hE_dist hE_ne
  have hE_pos : 0 < E := by
    rw [Real.dist_eq, abs_lt] at hE_dist
    linarith [min_le_left (c / 2) (min δ₁ δ₂)]
  have hE_δ₁ : dist E c < δ₁ :=
    hE_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hE_δ₂ : dist E c < δ₂ :=
    hE_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hle : T c ≤ T E := hle_min hE_δ₂
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases lt_or_gt_of_ne hE_ne with hlt | hgt
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope T (deriv T) hlt
      (hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le hE_pos hu.1)
      fun u hu ↦ (hT_diff.differentiableAt (Ioi_mem_nhds (lt_trans hE_pos hu.1))).hasDerivAt
    dsimp only [T] at hξ_eq
    rw [heq, sub_self, zero_div] at hξ_eq
    have hξ_dist : dist ξ c < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
      have hE_abs := abs_lt.mp (by simpa [Real.dist_eq] using hE_δ₁)
      linarith [hξ.1]
    exact hne_deriv hξ_dist hξ.2.ne hξ_eq
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope T (deriv T) hgt
      (hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le hc hu.1)
      fun u hu ↦ (hT_diff.differentiableAt (Ioi_mem_nhds (lt_trans hc hu.1))).hasDerivAt
    dsimp only [T] at hξ_eq
    rw [heq, sub_self, zero_div] at hξ_eq
    have hξ_dist : dist ξ c < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      have hE_abs := abs_lt.mp (by simpa [Real.dist_eq] using hE_δ₁)
      linarith [hξ.2]
    exact hne_deriv hξ_dist hξ.1.ne' hξ_eq

private lemma isStrictLocalMaxPeriod_of_isLocalMax {lam c : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) (hc : c ∈ Ioi (0 : ℝ))
    (hmax : IsLocalMax (evenCenterPeriod (potentialSystemEnergy lam)) c) :
    IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := by
  let T := evenCenterPeriod (potentialSystemEnergy lam)
  have hT_diff : DifferentiableOn ℝ T (Ioi 0) :=
    differentiableOn_evenCenterPeriod_potentialSystem hlam
  have hcrit := isCriticalPeriod_of_deriv_eq_zero hlam hne hc hmax.deriv_eq_zero
  obtain ⟨δ₁, hδ₁, hne_deriv⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcrit.2.2)
  obtain ⟨δ₂, hδ₂, hge_max⟩ := Metric.eventually_nhds_iff.mp hmax
  let δ := min (c / 2) (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min (half_pos hc) (lt_min hδ₁ hδ₂)
  refine ⟨hc, eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩)⟩
  intro E hE_dist hE_ne
  have hE_pos : 0 < E := by
    rw [Real.dist_eq, abs_lt] at hE_dist
    linarith [min_le_left (c / 2) (min δ₁ δ₂)]
  have hE_δ₁ : dist E c < δ₁ :=
    hE_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hE_δ₂ : dist E c < δ₂ :=
    hE_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hge : T E ≤ T c := hge_max hE_δ₂
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  rcases lt_or_gt_of_ne hE_ne with hlt | hgt
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope T (deriv T) hlt
      (hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le hE_pos hu.1)
      fun u hu ↦ (hT_diff.differentiableAt (Ioi_mem_nhds (lt_trans hE_pos hu.1))).hasDerivAt
    dsimp only [T] at hξ_eq
    rw [heq, sub_self, zero_div] at hξ_eq
    have hξ_dist : dist ξ c < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
      have hE_abs := abs_lt.mp (by simpa [Real.dist_eq] using hE_δ₁)
      linarith [hξ.1]
    exact hne_deriv hξ_dist hξ.2.ne hξ_eq
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope T (deriv T) hgt
      (hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le hc hu.1)
      fun u hu ↦ (hT_diff.differentiableAt (Ioi_mem_nhds (lt_trans hc hu.1))).hasDerivAt
    dsimp only [T] at hξ_eq
    rw [heq, sub_self, zero_div] at hξ_eq
    have hξ_dist : dist ξ c < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      have hE_abs := abs_lt.mp (by simpa [Real.dist_eq] using hE_δ₁)
      linarith [hξ.2]
    exact hne_deriv hξ_dist hξ.1.ne' hξ_eq

private lemma exists_interior_min_of_mid_lt {lam a m b : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0)
    (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hTm_a : evenCenterPeriod (potentialSystemEnergy lam) m <
      evenCenterPeriod (potentialSystemEnergy lam) a)
    (hTm_b : evenCenterPeriod (potentialSystemEnergy lam) m <
      evenCenterPeriod (potentialSystemEnergy lam) b) :
    ∃ c ∈ Ioo a b,
      IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c ∧
      IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := by
  let T := evenCenterPeriod (potentialSystemEnergy lam)
  have hcont : ContinuousOn T (Icc a b) :=
    (differentiableOn_evenCenterPeriod_potentialSystem hlam).continuousOn.mono
      fun x hx ↦ lt_of_lt_of_le ha hx.1
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, (ham.trans hmb).le⟩⟩ hcont
  have hc_le_m : T c ≤ T m := hc_min ⟨ham.le, hmb.le⟩
  have hc_ne_a : c ≠ a := fun h ↦ by rw [h] at hc_le_m; linarith
  have hc_ne_b : c ≠ b := fun h ↦ by rw [h] at hc_le_m; linarith
  have hc_open : c ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hc_mem.1 (Ne.symm hc_ne_a), lt_of_le_of_ne hc_mem.2 hc_ne_b⟩
  have hc_pos : c ∈ Ioi (0 : ℝ) := lt_trans ha hc_open.1
  have hloc : IsLocalMin T c := hc_min.isLocalMin (Icc_mem_nhds hc_open.1 hc_open.2)
  exact ⟨c, hc_open, isCriticalPeriod_of_deriv_eq_zero hlam hne hc_pos hloc.deriv_eq_zero,
    isStrictLocalMinPeriod_of_isLocalMin hlam hne hc_pos hloc⟩

private lemma exists_interior_max_of_mid_gt {lam a m b : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0)
    (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hTm_a : evenCenterPeriod (potentialSystemEnergy lam) a <
      evenCenterPeriod (potentialSystemEnergy lam) m)
    (hTm_b : evenCenterPeriod (potentialSystemEnergy lam) b <
      evenCenterPeriod (potentialSystemEnergy lam) m) :
    ∃ c ∈ Ioo a b,
      IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c ∧
      IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := by
  let T := evenCenterPeriod (potentialSystemEnergy lam)
  have hcont : ContinuousOn T (Icc a b) :=
    (differentiableOn_evenCenterPeriod_potentialSystem hlam).continuousOn.mono
      fun x hx ↦ lt_of_lt_of_le ha hx.1
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, (ham.trans hmb).le⟩⟩ hcont
  have hm_le_c : T m ≤ T c := hc_max ⟨ham.le, hmb.le⟩
  have hc_ne_a : c ≠ a := fun h ↦ by rw [h] at hm_le_c; linarith
  have hc_ne_b : c ≠ b := fun h ↦ by rw [h] at hm_le_c; linarith
  have hc_open : c ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hc_mem.1 (Ne.symm hc_ne_a), lt_of_le_of_ne hc_mem.2 hc_ne_b⟩
  have hc_pos : c ∈ Ioi (0 : ℝ) := lt_trans ha hc_open.1
  have hloc : IsLocalMax T c := hc_max.isLocalMax (Icc_mem_nhds hc_open.1 hc_open.2)
  exact ⟨c, hc_open, isCriticalPeriod_of_deriv_eq_zero hlam hne hc_pos hloc.deriv_eq_zero,
    isStrictLocalMaxPeriod_of_isLocalMax hlam hne hc_pos hloc⟩

private noncomputable def energyIdxSeq (lam : ℝ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    let n := energyIdxSeq lam m
    max (n + 1) (Nat.succ (Nat.ceil (((2 * (n : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam)))

private lemma one_le_energyIdxSeq (lam : ℝ) (m : ℕ) : 1 ≤ energyIdxSeq lam m := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    dsimp only [energyIdxSeq]
    exact le_trans (Nat.le_add_left 1 _) (le_max_left _ _)

private lemma strictMono_energyIdxSeq (lam : ℝ) : StrictMono (energyIdxSeq lam) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  dsimp only [energyIdxSeq]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma odd_energy_lt_next_even_energy (lam : ℝ) (m : ℕ) :
    ((2 * (energyIdxSeq lam m : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam <
      2 * ((energyIdxSeq lam (m + 1) : ℝ) * Real.pi) ^ 2 := by
  let b := ((2 * (energyIdxSeq lam m : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam
  let n₁ := energyIdxSeq lam (m + 1)
  have hk1 : (1 : ℝ) ≤ (n₁ : ℝ) := Nat.one_le_cast.mpr (one_le_energyIdxSeq lam (m + 1))
  have hb_le : b ≤ (n₁ : ℝ) := by
    have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
    have h2 : (Nat.ceil b : ℝ) ≤ (Nat.succ (Nat.ceil b) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    have h3 : (Nat.succ (Nat.ceil b) : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    exact h1.trans (h2.trans h3)
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hpi_sq : 4 ≤ Real.pi ^ 2 := by nlinarith
  have hn1_sq : (n₁ : ℝ) ≤ (n₁ : ℝ) ^ 2 := by nlinarith
  have h1_sq : (1 : ℝ) ≤ (n₁ : ℝ) ^ 2 := by nlinarith
  have hlt_sq : (n₁ : ℝ) ^ 2 < 2 * ((n₁ : ℝ) ^ 2 * Real.pi ^ 2) := by nlinarith
  calc b ≤ (n₁ : ℝ) := hb_le
    _ ≤ (n₁ : ℝ) ^ 2 := hn1_sq
    _ < 2 * ((n₁ : ℝ) ^ 2 * Real.pi ^ 2) := hlt_sq
    _ = 2 * ((n₁ : ℝ) * Real.pi) ^ 2 := by ring

/-- By Rolle's theorem and real-analyticity of `T`, any two distinct `2π`-period energy levels
`0 < h₁ < h₂` (`λ ≠ 0`) bracket at least one critical period in `(h₁, h₂)` (`main.tex`, line 319).
-/
theorem exists_criticalPeriod_between_two_pi_energies {lam h₁ h₂ : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) (hh₁ : 0 < h₁) (hlt : h₁ < h₂)
    (hT1 : evenCenterPeriod (potentialSystemEnergy lam) h₁ = 2 * Real.pi)
    (hT2 : evenCenterPeriod (potentialSystemEnergy lam) h₂ = 2 * Real.pi) :
    ∃ c ∈ Ioo h₁ h₂, IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := by
  let T := evenCenterPeriod (potentialSystemEnergy lam)
  have hT_diff : DifferentiableOn ℝ T (Ioi 0) :=
    differentiableOn_evenCenterPeriod_potentialSystem hlam
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt
    (hT_diff.continuousOn.mono fun u hu ↦ lt_of_lt_of_le hh₁ hu.1)
    (by rw [show T h₁ = 2 * Real.pi from hT1, show T h₂ = 2 * Real.pi from hT2])
  exact ⟨c, hc_mem, isCriticalPeriod_of_deriv_eq_zero hlam hne (lt_trans hh₁ hc_mem.1) hc_deriv⟩

/-- **Main Theorem (`Theorem \ref{MRT}`, `main.tex`, lines 155–158, 319)**:
For every global-center parameter `λ ≠ 0`, the potential system `x' = -y`, `y' = x + λ sin x`
possesses infinitely many critical periods, infinitely many strict local minimum periods, and
infinitely many strict local maximum periods, arranged along a strictly increasing unbounded
sequence `(c_k)_{k ≥ 0}` alternating between strict local minima and strict local maxima. -/
theorem main_theorem_infinitely_many_critical_periods {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) :
    {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      ∃ c : ℕ → ℝ, StrictMono c ∧ Tendsto c atTop atTop ∧
        (∀ k : ℕ, IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
        (0 < lam → ∀ k : ℕ,
          (Even k → IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
          (Odd k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k))) ∧
        (lam < 0 → ∀ k : ℕ,
          (Even k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
          (Odd k →
            IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k))) := by
  let a : ℕ → ℝ := fun m ↦ 2 * ((energyIdxSeq lam m : ℝ) * Real.pi) ^ 2
  let b : ℕ → ℝ := fun m ↦ ((2 * (energyIdxSeq lam m : ℝ) + 1) * Real.pi) ^ 2 / 2 + 2 * lam
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ by
    have hk : (1 : ℝ) ≤ (energyIdxSeq lam m : ℝ) :=
      Nat.one_le_cast.mpr (one_le_energyIdxSeq lam m)
    dsimp only [a]; positivity
  have hab : ∀ m : ℕ, a m < b m := fun m ↦
    energy_even_lt_energy_odd hlam (one_le_energyIdxSeq lam m)
  have hba : ∀ m : ℕ, b m < a (m + 1) := odd_energy_lt_next_even_energy lam
  have ha_ge_id : ∀ m : ℕ, (m : ℝ) ≤ a m := fun m ↦ by
    have hm_le : (m : ℝ) ≤ (energyIdxSeq lam m : ℝ) :=
      Nat.cast_le.mpr ((strictMono_energyIdxSeq lam).id_le m)
    have hk1 : (1 : ℝ) ≤ (energyIdxSeq lam m : ℝ) :=
      Nat.one_le_cast.mpr (one_le_energyIdxSeq lam m)
    have hidx_sq : (energyIdxSeq lam m : ℝ) ≤ (energyIdxSeq lam m : ℝ) ^ 2 := by nlinarith
    have h1_sq : (1 : ℝ) ≤ (energyIdxSeq lam m : ℝ) ^ 2 := by nlinarith
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hpi_sq : 4 ≤ Real.pi ^ 2 := by nlinarith
    have hmul : (energyIdxSeq lam m : ℝ) ^ 2 ≤
        2 * ((energyIdxSeq lam m : ℝ) ^ 2 * Real.pi ^ 2) := by nlinarith
    dsimp only [a]
    linarith [hm_le, hidx_sq, show 2 * ((energyIdxSeq lam m : ℝ) * Real.pi) ^ 2 =
      2 * ((energyIdxSeq lam m : ℝ) ^ 2 * Real.pi ^ 2) by ring]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have heven_step : ∀ j : ℕ, ∃ c ∈ Ioo (a (3 * j)) (a (3 * j + 1)),
        IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c ∧
        IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := fun j ↦
      exists_interior_max_of_mid_gt hlam hne (ha_pos (3 * j)) (hab (3 * j)) (hba (3 * j))
        (lt_trans
          (evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi hlam hneg
            (one_le_energyIdxSeq lam (3 * j)))
          (two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi hlam hneg (energyIdxSeq lam (3 * j))))
        (lt_trans
          (evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi hlam hneg
            (one_le_energyIdxSeq lam (3 * j + 1)))
          (two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi hlam hneg (energyIdxSeq lam (3 * j))))
    have hodd_step : ∀ j : ℕ, ∃ c ∈ Ioo (b (3 * j + 1)) (b (3 * j + 2)),
        IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c ∧
        IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := fun j ↦
      exists_interior_min_of_mid_lt hlam hne (lt_trans (ha_pos (3 * j + 1)) (hab (3 * j + 1)))
        (hba (3 * j + 1)) (hab (3 * j + 2))
        (lt_trans
          (evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi hlam hneg
            (one_le_energyIdxSeq lam (3 * j + 2)))
          (two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi hlam hneg
            (energyIdxSeq lam (3 * j + 1))))
        (lt_trans
          (evenCenterPeriod_two_mul_nat_mul_pi_lt_two_pi hlam hneg
            (one_le_energyIdxSeq lam (3 * j + 2)))
          (two_pi_lt_evenCenterPeriod_two_mul_add_one_mul_pi hlam hneg
            (energyIdxSeq lam (3 * j + 2))))
    let ce : ℕ → ℝ := fun j ↦ Classical.choose (heven_step j)
    let co : ℕ → ℝ := fun j ↦ Classical.choose (hodd_step j)
    let c : ℕ → ℝ := fun k ↦ if Even k then ce (k / 2) else co (k / 2)
    have hce_spec (j : ℕ) := Classical.choose_spec (heven_step j)
    have hco_spec (j : ℕ) := Classical.choose_spec (hodd_step j)
    have hc_even (j : ℕ) : c (2 * j) = ce j := by
      dsimp only [c]; rw [ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left j zero_lt_two]
    have hc_odd (j : ℕ) : c (2 * j + 1) = co j := by
      dsimp only [c]; rw [ite_eq_right (Nat.not_even_two_mul_add_one j)]
      congr 1; omega
    have hc_mono : StrictMono c := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by ring, hc_even j, hc_odd j]
        exact lt_trans (hce_spec j).1.2 (lt_trans (hab (3 * j + 1)) (hco_spec j).1.1)
      · rw [hc_odd j, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, hc_even (j + 1)]
        have h3 : a (3 * j + 2 + 1) = a (3 * (j + 1)) := by
          rw [show 3 * j + 2 + 1 = 3 * (j + 1) by omega]
        exact lt_trans (hco_spec j).1.2 (lt_trans (hba (3 * j + 2)) (h3 ▸ (hce_spec (j + 1)).1.1))
    have hc_tendsto : Tendsto c atTop atTop := by
      refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by ring, hc_even j]
        have hcast : ((2 * j : ℕ) : ℝ) ≤ ((3 * j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * j ≤ 3 * j)
        exact hcast.trans ((ha_ge_id (3 * j)).trans (hce_spec j).1.1.le)
      · rw [hc_odd j]
        have hcast : ((2 * j + 1 : ℕ) : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * j + 1 ≤ 3 * j + 1)
        exact hcast.trans ((ha_ge_id (3 * j + 1)).trans ((hab (3 * j + 1)).le.trans
          (hco_spec j).1.1.le))
    have hc_crit :
        ∀ k : ℕ, IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k) := by
      intro k
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by ring, hc_even j]; exact (hce_spec j).2.1
      · rw [hc_odd j]; exact (hco_spec j).2.1
    have hc_alt_neg : ∀ k : ℕ,
        (Even k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
        (Odd k → IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) := by
      intro k
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨fun _ ↦ ?_, fun hodd ↦
          absurd (⟨j, rfl⟩ : Even (j + j)) (Nat.not_even_iff_odd.mpr hodd)⟩
        rw [show j + j = 2 * j by ring, hc_even j]; exact (hce_spec j).2.2
      · refine ⟨fun heven ↦ absurd heven (Nat.not_even_two_mul_add_one j), fun _ ↦ ?_⟩
        rw [hc_odd j]; exact (hco_spec j).2.2
    have hinf_crit :
        {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite :=
      (Set.infinite_range_of_injective hc_mono.injective).mono (Set.range_subset_iff.mpr hc_crit)
    have hinf_max : {h : ℝ |
        IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite :=
      (Set.infinite_range_of_injective (fun i j hij ↦ by
        have := hc_mono.injective ((hc_even i).trans (hij.trans (hc_even j).symm))
        omega)).mono (Set.range_subset_iff.mpr fun j ↦ (hce_spec j).2.2)
    have hinf_min : {h : ℝ |
        IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite :=
      (Set.infinite_range_of_injective (fun i j hij ↦ by
        have := hc_mono.injective ((hc_odd i).trans (hij.trans (hc_odd j).symm))
        omega)).mono (Set.range_subset_iff.mpr fun j ↦ (hco_spec j).2.2)
    exact ⟨hinf_crit, hinf_min, hinf_max, c, hc_mono, hc_tendsto, hc_crit,
      fun hp ↦ absurd hp (not_lt.mpr hneg.le), fun _ ↦ hc_alt_neg⟩
  · have heven_step : ∀ j : ℕ, ∃ c ∈ Ioo (a (3 * j)) (a (3 * j + 1)),
        IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c ∧
        IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := fun j ↦
      exists_interior_min_of_mid_lt hlam hne (ha_pos (3 * j)) (hab (3 * j)) (hba (3 * j))
        (lt_trans
          (evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi hlam hpos (energyIdxSeq lam (3 * j)))
          (two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi hlam hpos
            (one_le_energyIdxSeq lam (3 * j))))
        (lt_trans
          (evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi hlam hpos (energyIdxSeq lam (3 * j)))
          (two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi hlam hpos
            (one_le_energyIdxSeq lam (3 * j + 1))))
    have hodd_step : ∀ j : ℕ, ∃ c ∈ Ioo (b (3 * j + 1)) (b (3 * j + 2)),
        IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c ∧
        IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) c := fun j ↦
      exists_interior_max_of_mid_gt hlam hne (lt_trans (ha_pos (3 * j + 1)) (hab (3 * j + 1)))
        (hba (3 * j + 1)) (hab (3 * j + 2))
        (lt_trans
          (evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi hlam hpos
            (energyIdxSeq lam (3 * j + 1)))
          (two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi hlam hpos
            (one_le_energyIdxSeq lam (3 * j + 2))))
        (lt_trans
          (evenCenterPeriod_two_mul_add_one_mul_pi_lt_two_pi hlam hpos
            (energyIdxSeq lam (3 * j + 2)))
          (two_pi_lt_evenCenterPeriod_two_mul_nat_mul_pi hlam hpos
            (one_le_energyIdxSeq lam (3 * j + 2))))
    let ce : ℕ → ℝ := fun j ↦ Classical.choose (heven_step j)
    let co : ℕ → ℝ := fun j ↦ Classical.choose (hodd_step j)
    let c : ℕ → ℝ := fun k ↦ if Even k then ce (k / 2) else co (k / 2)
    have hce_spec (j : ℕ) := Classical.choose_spec (heven_step j)
    have hco_spec (j : ℕ) := Classical.choose_spec (hodd_step j)
    have hc_even (j : ℕ) : c (2 * j) = ce j := by
      dsimp only [c]; rw [ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left j zero_lt_two]
    have hc_odd (j : ℕ) : c (2 * j + 1) = co j := by
      dsimp only [c]; rw [ite_eq_right (Nat.not_even_two_mul_add_one j)]
      congr 1; omega
    have hc_mono : StrictMono c := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by ring, hc_even j, hc_odd j]
        exact lt_trans (hce_spec j).1.2 (lt_trans (hab (3 * j + 1)) (hco_spec j).1.1)
      · rw [hc_odd j, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, hc_even (j + 1)]
        have h3 : a (3 * j + 2 + 1) = a (3 * (j + 1)) := by
          rw [show 3 * j + 2 + 1 = 3 * (j + 1) by omega]
        exact lt_trans (hco_spec j).1.2 (lt_trans (hba (3 * j + 2)) (h3 ▸ (hce_spec (j + 1)).1.1))
    have hc_tendsto : Tendsto c atTop atTop := by
      refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by ring, hc_even j]
        have hcast : ((2 * j : ℕ) : ℝ) ≤ ((3 * j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * j ≤ 3 * j)
        exact hcast.trans ((ha_ge_id (3 * j)).trans (hce_spec j).1.1.le)
      · rw [hc_odd j]
        have hcast : ((2 * j + 1 : ℕ) : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * j + 1 ≤ 3 * j + 1)
        exact hcast.trans ((ha_ge_id (3 * j + 1)).trans ((hab (3 * j + 1)).le.trans
          (hco_spec j).1.1.le))
    have hc_crit :
        ∀ k : ℕ, IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k) := by
      intro k
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by ring, hc_even j]; exact (hce_spec j).2.1
      · rw [hc_odd j]; exact (hco_spec j).2.1
    have hc_alt_pos : ∀ k : ℕ,
        (Even k → IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
        (Odd k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) := by
      intro k
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨fun _ ↦ ?_, fun hodd ↦
          absurd (⟨j, rfl⟩ : Even (j + j)) (Nat.not_even_iff_odd.mpr hodd)⟩
        rw [show j + j = 2 * j by ring, hc_even j]; exact (hce_spec j).2.2
      · refine ⟨fun heven ↦ absurd heven (Nat.not_even_two_mul_add_one j), fun _ ↦ ?_⟩
        rw [hc_odd j]; exact (hco_spec j).2.2
    have hinf_crit :
        {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite :=
      (Set.infinite_range_of_injective hc_mono.injective).mono (Set.range_subset_iff.mpr hc_crit)
    have hinf_min : {h : ℝ |
        IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite :=
      (Set.infinite_range_of_injective (fun i j hij ↦ by
        have := hc_mono.injective ((hc_even i).trans (hij.trans (hc_even j).symm))
        omega)).mono (Set.range_subset_iff.mpr fun j ↦ (hce_spec j).2.2)
    have hinf_max : {h : ℝ |
        IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite :=
      (Set.infinite_range_of_injective (fun i j hij ↦ by
        have := hc_mono.injective ((hc_odd i).trans (hij.trans (hc_odd j).symm))
        omega)).mono (Set.range_subset_iff.mpr fun j ↦ (hco_spec j).2.2)
    exact ⟨hinf_crit, hinf_min, hinf_max, c, hc_mono, hc_tendsto, hc_crit,
      fun _ ↦ hc_alt_pos, fun hn ↦ absurd hn (not_lt.mpr hpos.le)⟩

/-- Sharp-interval form of `Theorem \ref{MRT}` (`main.tex`, lines 155–158, 297–319) on the full
global-center parameter interval `λ ∈ [-1, λ_m)` with `λ ≠ 0`. -/
theorem main_theorem_infinitely_many_critical_periods_mem_Ico {lam : ℝ}
    (hlam : lam ∈ Ico (-1 : ℝ) criticalGlobalParam) (hne : lam ≠ 0) :
    {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      ∃ c : ℕ → ℝ, StrictMono c ∧ Tendsto c atTop atTop ∧
        (∀ k : ℕ, IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
        (0 < lam → ∀ k : ℕ,
          (Even k → IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
          (Odd k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k))) ∧
        (lam < 0 → ∀ k : ℕ,
          (Even k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
          (Odd k →
            IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k))) :=
  main_theorem_infinitely_many_critical_periods
    ((isGlobalPotentialParam_iff_mem_Ico lam).mpr hlam) hne

/-- Specialization of `Theorem \ref{MRT}` (`main.tex`, lines 155–158) to every `λ ∈ [-1, 1]`
with `λ ≠ 0`. -/
theorem main_theorem_infinitely_many_critical_periods_mem_Icc {lam : ℝ}
    (hlam : lam ∈ Icc (-1 : ℝ) 1) (hne : lam ≠ 0) :
    {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite ∧
      ∃ c : ℕ → ℝ, StrictMono c ∧ Tendsto c atTop atTop ∧
        (∀ k : ℕ, IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
        (0 < lam → ∀ k : ℕ,
          (Even k → IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
          (Odd k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k))) ∧
        (lam < 0 → ∀ k : ℕ,
          (Even k → IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k)) ∧
          (Odd k → IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) (c k))) :=
  main_theorem_infinitely_many_critical_periods (isGlobalPotentialParam_of_mem_Icc hlam) hne

private lemma isCriticalPeriod_congr_nhds {T₁ T₂ : ℝ → ℝ} {c : ℝ}
    (hEq : T₁ =ᶠ[𝓝 c] T₂) (hc : IsCriticalPeriod T₁ c) : IsCriticalPeriod T₂ c := by
  refine ⟨hc.1, hc.2.1.congr_of_eventuallyEq hEq.symm, ?_⟩
  have hderiv_eq : ∀ᶠ E in 𝓝[≠] c, deriv T₁ E = deriv T₂ E :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr hEq)).mono
      fun _ hE ↦ Filter.EventuallyEq.deriv_eq hE
  exact (hderiv_eq.and hc.2.2).mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2

private lemma isStrictLocalMinPeriod_congr_nhds {T₁ T₂ : ℝ → ℝ} {c : ℝ}
    (hEq : T₁ =ᶠ[𝓝 c] T₂) (hc : IsStrictLocalMinPeriod T₁ c) :
    IsStrictLocalMinPeriod T₂ c := by
  refine ⟨hc.1, ?_⟩
  have hc_eq : T₁ c = T₂ c := hEq.eq_of_nhds
  have hwithin : ∀ᶠ E in 𝓝[≠] c, T₁ E = T₂ E := hEq.filter_mono nhdsWithin_le_nhds
  exact (hwithin.and hc.2).mono fun _ ⟨hE, hlt⟩ ↦ by rwa [← hc_eq, ← hE]

private lemma isStrictLocalMaxPeriod_congr_nhds {T₁ T₂ : ℝ → ℝ} {c : ℝ}
    (hEq : T₁ =ᶠ[𝓝 c] T₂) (hc : IsStrictLocalMaxPeriod T₁ c) :
    IsStrictLocalMaxPeriod T₂ c := by
  refine ⟨hc.1, ?_⟩
  have hc_eq : T₁ c = T₂ c := hEq.eq_of_nhds
  have hwithin : ∀ᶠ E in 𝓝[≠] c, T₁ E = T₂ E := hEq.filter_mono nhdsWithin_le_nhds
  exact (hwithin.and hc.2).mono fun _ ⟨hE, hlt⟩ ↦ by rwa [← hc_eq, ← hE]

/-- Transfer of `Theorem \ref{MRT}` (`main.tex`, lines 155–158) to the canonical dynamical
period function `Dynamics.centerPeriodFun` evaluated along the positive turning-point curve
`h ↦ (turningPoint (potentialSystemEnergy lam) h, 0)`. -/
theorem main_theorem_centerPeriodFun_infinitely_many_critical_periods {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) :
    let T : ℝ → ℝ := fun h ↦
      Dynamics.centerPeriodFun (potentialPlanarVec (potentialSystemForce lam)) Set.univ
        (turningPoint (potentialSystemEnergy lam) h, 0)
    (∀ h > 0, T h = evenCenterPeriod (potentialSystemEnergy lam) h) ∧
    {h : ℝ | IsCriticalPeriod T h}.Infinite ∧
    {h : ℝ | IsStrictLocalMinPeriod T h}.Infinite ∧
    {h : ℝ | IsStrictLocalMaxPeriod T h}.Infinite := by
  intro T
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have hEq : ∀ h > 0, T h = evenCenterPeriod (potentialSystemEnergy lam) h := fun h hh ↦ by
    have htp : 0 < turningPoint (potentialSystemEnergy lam) h := turningPoint_pos hc hh
    have hne0 : (turningPoint (potentialSystemEnergy lam) h, (0 : ℝ)) ≠ (0, 0) := by
      simp [htp.ne']
    dsimp only [T]
    rw [centerPeriodFun_potentialSystem_eq hlam hne0, zero_pow two_ne_zero, zero_div, zero_add,
      energy_turningPoint hc hh]
  have hEv : ∀ {c : ℝ}, 0 < c → evenCenterPeriod (potentialSystemEnergy lam) =ᶠ[𝓝 c] T :=
    fun hc_pos ↦ Filter.Eventually.mono (Ioi_mem_nhds hc_pos) fun h hh ↦ (hEq h hh).symm
  obtain ⟨hinf_crit, hinf_min, hinf_max, _⟩ :=
    main_theorem_infinitely_many_critical_periods hlam hne
  refine ⟨hEq,
    hinf_crit.mono (fun c (hc_crit : c ∈ {h : ℝ |
        IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}) ↦
      isCriticalPeriod_congr_nhds (hEv hc_crit.1) hc_crit),
    hinf_min.mono (fun c (hc_min : c ∈ {h : ℝ |
        IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}) ↦
      isStrictLocalMinPeriod_congr_nhds (hEv hc_min.1) hc_min),
    hinf_max.mono (fun c (hc_max : c ∈ {h : ℝ |
        IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}) ↦
      isStrictLocalMaxPeriod_congr_nhds (hEv hc_max.1) hc_max)⟩

/-- Transfer of infinitely many `2π`-periodic orbits and `Theorem \ref{MRT}` (`main.tex`,
lines 155–158, 319) to the canonical dynamical period function `ξ ↦ centerPeriodFun ... (ξ, 0)`
parametrized by the positive abscissa `ξ > 0`. -/
theorem main_theorem_abscissa_infinitely_many_critical_periods {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : lam ≠ 0) :
    let T_absc : ℝ → ℝ := fun ξ ↦
      Dynamics.centerPeriodFun (potentialPlanarVec (potentialSystemForce lam)) Set.univ (ξ, 0)
    {ξ : ℝ | 0 < ξ ∧ T_absc ξ = 2 * Real.pi}.Infinite ∧
    {ξ : ℝ | IsCriticalPeriod T_absc ξ}.Infinite := by
  intro T_absc
  have hc := isGlobalEvenCenter_potentialSystem hlam
  let G := potentialSystemEnergy lam
  let g := potentialSystemForce lam
  let T₀ := evenCenterPeriod G
  have hT_absc : ∀ ξ > 0, T_absc ξ = T₀ (G ξ) := fun ξ hξ ↦ by
    have hne0 : (ξ, (0 : ℝ)) ≠ (0, 0) := by simp [hξ.ne']
    dsimp only [T_absc, T₀, G]
    rw [centerPeriodFun_potentialSystem_eq hlam hne0, zero_pow two_ne_zero, zero_div, zero_add]
  have htp_inj : Set.InjOn (turningPoint G) (Ioi 0) := (strictMonoOn_turningPoint hc).injOn
  refine ⟨?_, ?_⟩
  · have hinf := infinite_two_pi_period_energies hlam hne
    have hsub : {h : ℝ | 0 < h ∧ T₀ h = 2 * Real.pi} ⊆ Ioi (0 : ℝ) := fun _ hh ↦ hh.1
    refine (hinf.image (htp_inj.mono hsub)).mono ?_
    rintro _ ⟨h, ⟨hh, hTh⟩, rfl⟩
    have htp_pos : 0 < turningPoint G h := turningPoint_pos hc hh
    refine ⟨htp_pos, ?_⟩
    rw [hT_absc _ htp_pos]
    dsimp only [T₀, G]
    rw [energy_turningPoint hc hh]
    exact hTh
  · have hT₀_diff : DifferentiableOn ℝ T₀ (Ioi 0) :=
      differentiableOn_evenCenterPeriod_potentialSystem hlam
    have hhasDeriv_absc : ∀ η > 0, HasDerivAt T_absc (deriv T₀ (G η) * g η) η := fun η hη ↦ by
      have hGη : 0 < G η := hc.energy_pos_of_ne hη.ne'
      have hT₀_at : DifferentiableAt ℝ T₀ (G η) := hT₀_diff.differentiableAt (Ioi_mem_nhds hGη)
      have hcomp : HasDerivAt (fun u ↦ T₀ (G u)) (deriv T₀ (G η) * g η) η :=
        hT₀_at.hasDerivAt.comp η (hc.hasDerivAt_energy η)
      have hEv : T_absc =ᶠ[𝓝 η] fun u ↦ T₀ (G u) :=
        Filter.Eventually.mono (Ioi_mem_nhds hη) fun u hu ↦ hT_absc u hu
      exact hcomp.congr_of_eventuallyEq hEv
    have hderiv_absc : ∀ η > 0, deriv T_absc η = deriv T₀ (G η) * g η :=
      fun η hη ↦ (hhasDeriv_absc η hη).deriv
    obtain ⟨hinf_crit, _⟩ := main_theorem_infinitely_many_critical_periods hlam hne
    have hsub : {c : ℝ | IsCriticalPeriod T₀ c} ⊆ Ioi (0 : ℝ) := fun _ hc_crit ↦ hc_crit.1
    refine (hinf_crit.image (htp_inj.mono hsub)).mono ?_
    rintro _ ⟨c, (hc_crit : IsCriticalPeriod T₀ c), rfl⟩
    set ξ := turningPoint G c
    have hξ : 0 < ξ := turningPoint_pos hc hc_crit.1
    have hGξ : G ξ = c := energy_turningPoint hc hc_crit.1
    refine ⟨hξ, ?_, ?_⟩
    · exact (hhasDeriv_absc ξ hξ).congr_deriv (by rw [hGξ, hc_crit.2.1.deriv, zero_mul])
    · have htend_G : Tendsto G (𝓝[≠] ξ) (𝓝[≠] c) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have ht : Tendsto G (𝓝[≠] ξ) (𝓝 (G ξ)) :=
            hc.continuous_energy.continuousAt.tendsto.mono_left
              (nhdsWithin_le_nhds : 𝓝[≠] ξ ≤ 𝓝 ξ)
          rwa [hGξ] at ht
        · have hη_pos : ∀ᶠ η in 𝓝[≠] ξ, 0 < η :=
            nhdsWithin_le_nhds (Ioi_mem_nhds hξ)
          exact (hη_pos.and self_mem_nhdsWithin).mono fun η ⟨hη, hne_ξ⟩ hEq ↦
            hne_ξ (hc.strictMonoOn_energy.injOn hη.le hξ.le (hEq.trans hGξ.symm))
      have hderiv_T₀ : ∀ᶠ η in 𝓝[≠] ξ, deriv T₀ (G η) ≠ 0 := htend_G.eventually hc_crit.2.2
      have hη_pos : ∀ᶠ η in 𝓝[≠] ξ, 0 < η := nhdsWithin_le_nhds (Ioi_mem_nhds hξ)
      exact (hη_pos.and hderiv_T₀).mono fun η ⟨hη, hd0⟩ ↦ by
        rw [hderiv_absc η hη]
        exact mul_ne_zero hd0 (hc.force_pos η hη).ne'

/-- Unconditional non-degenerate witness of `Theorem \ref{MRT}` at `λ = 1`. -/
theorem main_theorem_witness_one :
    IsGlobalPotentialParam 1 ∧ (1 : ℝ) ≠ 0 ∧
      {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy 1)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy 1)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy 1)) h}.Infinite :=
  let hlam : IsGlobalPotentialParam 1 := isGlobalPotentialParam_of_mem_Icc ⟨by norm_num, le_rfl⟩
  let hmain := main_theorem_infinitely_many_critical_periods hlam one_ne_zero
  ⟨hlam, one_ne_zero, hmain.1, hmain.2.1, hmain.2.2.1⟩

/-- Unconditional non-degenerate witness of `Theorem \ref{MRT}` at the nilpotent global-center
parameter `λ = -1`. -/
theorem main_theorem_witness_neg_one :
    IsGlobalPotentialParam (-1) ∧ (-1 : ℝ) ≠ 0 ∧
      {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy (-1))) h}.Infinite ∧
      {h : ℝ |
        IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy (-1))) h}.Infinite ∧
      {h : ℝ |
        IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy (-1))) h}.Infinite :=
  let hlam : IsGlobalPotentialParam (-1) := isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩
  let hne : (-1 : ℝ) ≠ 0 := by norm_num
  let hmain := main_theorem_infinitely_many_critical_periods hlam hne
  ⟨hlam, hne, hmain.1, hmain.2.1, hmain.2.2.1⟩

/-- Unconditional non-degenerate witness of `Theorem \ref{MRT}` at `λ = 2 > 1`. -/
theorem main_theorem_witness_two :
    IsGlobalPotentialParam 2 ∧ (2 : ℝ) ≠ 0 ∧
      {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy 2)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy 2)) h}.Infinite ∧
      {h : ℝ | IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy 2)) h}.Infinite :=
  let hne : (2 : ℝ) ≠ 0 := by norm_num
  let hmain := main_theorem_infinitely_many_critical_periods isGlobalPotentialParam_two hne
  ⟨isGlobalPotentialParam_two, hne, hmain.1, hmain.2.1, hmain.2.2.1⟩

end Papers.arxiv_2210_10245

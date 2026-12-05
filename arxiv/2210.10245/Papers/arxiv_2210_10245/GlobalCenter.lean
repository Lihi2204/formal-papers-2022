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

public import PaperLib.Analysis.PlanarHamiltonian.ChiconePeriod
public import PaperLib.Analysis.PlanarHamiltonian.Quadrature
public import PaperLib.Dynamics.PlanarCenter.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2210_10245.CoreDefs

import PaperLib.Dynamics.PlanarCenter.ReversibleCenter
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.FilledHull

/-!
# Global-Center Characterization for `x' = -y, y' = x + λ sin x`

Positivity of the even-center period function, initial-value uniqueness, and necessary and
sufficient conditions for the planar potential system
$$x'(t) = -y(t), \qquad y'(t) = g_\lambda(x(t)) = x(t) + \lambda \sin(x(t))$$
to have a global center at the origin (`IsGlobalPotentialParam`), together with canonical bridges
to `Dynamics.IsPlanarCenter`, `Dynamics.IsNonDegeneratePlanarCenter`, `Dynamics.periodAnnulus`,
`Dynamics.IsPeriodicOrbitSurrounding`, and `Dynamics.centerPeriodFun`.

## Main declarations

* `Papers.arxiv_2210_10245.evenCenterPeriod_pos`: positivity `T(h) > 0` for all `h > 0`.
* `Papers.arxiv_2210_10245.isGlobalPotentialParam_two`: membership `2 ∈ IsGlobalPotentialParam`.
* `Papers.arxiv_2210_10245.eq_of_isPlanarPotentialSol_eq_zero`: uniqueness of solutions with
  identical initial data at `t = 0`.
* `Papers.arxiv_2210_10245.isPlanarIntegralCurveIn_iff_isPlanarPotentialSol` and
  `Papers.arxiv_2210_10245.isNonDegeneratePlanarCenter_potentialSystem`: vector-field integral
  curve equivalence and Teixeira–Yang reversible center bridge for `λ > -1`.
* `Papers.arxiv_2210_10245.isPeriodicOrbitSurrounding_of_isGlobalEvenCenter`,
  `Papers.arxiv_2210_10245.exists_periodic_orbit_through_of_isGlobalPotentialParam`, and
  `Papers.arxiv_2210_10245.exists_minimal_periodic_orbit_through_of_isGlobalPotentialParam`:
  existence of enclosed periodic orbits of minimal period `T(h)`.
* `Papers.arxiv_2210_10245.isGlobalPotentialParam_of_globalCenter`,
  `Papers.arxiv_2210_10245.isGlobalPotentialParam_iff_globalCenter`,
  `Papers.arxiv_2210_10245.periodAnnulus_potentialSystem_eq_univ`,
  `Papers.arxiv_2210_10245.isPlanarCenter_potentialSystem_iff`,
  `Papers.arxiv_2210_10245.centerPeriodFun_potentialSystem_eq`,
  `Papers.arxiv_2210_10245.nilpotentPlanarCenter_potentialSystem_neg_one`, and
  `Papers.arxiv_2210_10245.isGlobalEvenCenter_of_globalCenter`: global-center characterization,
  maximal period annulus `Set.univ`, period function agreement, nilpotent center witness at
  `λ = -1`, and energy coercivity from global periodic orbits.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - Section 1 period function & global center (lines 65–83, 114–129): `evenCenterPeriod_pos`,
    `exists_periodic_orbit_through_of_isGlobalPotentialParam`,
    `exists_minimal_periodic_orbit_through_of_isGlobalPotentialParam`,
    `isGlobalPotentialParam_of_globalCenter`, `isGlobalPotentialParam_iff_globalCenter`,
    `nilpotentPlanarCenter_potentialSystem_neg_one`, `isGlobalEvenCenter_of_globalCenter`.
- Canonical bridges to `PaperLib.Dynamics.PlanarCenter.{Basic,ReversibleCenter}` and
  `TauCeti.Topology.FilledHull`: `isPlanarIntegralCurveIn_iff_isPlanarPotentialSol`,
  `isNonDegeneratePlanarCenter_potentialSystem`,
  `isPeriodicOrbitSurrounding_of_isGlobalEvenCenter`, `periodAnnulus_potentialSystem_eq_univ`,
  `isPlanarCenter_potentialSystem_iff`, `centerPeriodFun_potentialSystem_eq`,
  `nilpotentPlanarCenter_potentialSystem_neg_one`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-- Positivity of the even-center period `T(h) > 0` for every energy level `h > 0`. -/
theorem evenCenterPeriod_pos {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) {h : ℝ} (hh : 0 < h) :
    0 < evenCenterPeriod G h := by
  rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hh]
  refine mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr two_pos)) ?_
  set a := turningPoint G h
  have ha : 0 < a := turningPoint_pos hc hh
  have hGa : G a = h := energy_turningPoint hc hh
  have hint2 : IntervalIntegrable (fun u ↦ (Real.sqrt (2 * h - 2 * G u))⁻¹) volume 0 a :=
    ODE.intervalIntegrable_inv_sqrt_right_turning
      (Q := fun x ↦ -g x) (U := fun x ↦ 2 * G x) (E := 2 * h) ha
      (fun x ↦ ((hc.hasDerivAt_energy x).const_mul 2).congr_deriv (by ring))
      (fun x hx ↦ by
        have hlt : G x < G a := hc.strictMonoOn_energy hx.1 ha.le hx.2
        linarith)
      (by linarith) (by linarith [hc.force_pos a ha])
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hint_ioc : IntegrableOn (fun x ↦ (Real.sqrt (h - G x))⁻¹) (Ioc 0 a) volume := by
    refine (hint2.const_mul (Real.sqrt 2)).1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [show 2 * h - 2 * G x = 2 * (h - G x) by ring, Real.sqrt_mul two_pos.le, mul_inv]
    field_simp [h2ne]
  rw [intervalIntegral.integral_of_le ha.le]
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioc 0 a))] fun x ↦ (Real.sqrt (h - G x))⁻¹ :=
    Filter.Eventually.of_forall fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hint_ioc).mpr ?_
  have hsub : Ioo 0 a ⊆ Function.support (fun x ↦ (Real.sqrt (h - G x))⁻¹) ∩ Ioc 0 a := by
    intro x hx
    refine ⟨?_, Ioo_subset_Ioc_self hx⟩
    have hlt : G x < G a := hc.strictMonoOn_energy hx.1.le ha.le hx.2
    have hpos : 0 < (Real.sqrt (h - G x))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    exact hpos.ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)

/-- `λ = 2` belongs to `IsGlobalPotentialParam` (`x + 2 sin x > 0` for all `x > 0`). -/
theorem isGlobalPotentialParam_two : IsGlobalPotentialParam 2 := by
  intro x hx
  rw [potentialSystemForce_apply]
  rcases le_or_gt x Real.pi with hle | hgt
  · have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.le hle
    linarith
  · have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hsin : -1 ≤ Real.sin x := Real.neg_one_le_sin x
    linarith

/-- Forward and backward uniqueness of initial value problems for `x' = -y, y' = g_λ(x)` via
exponential energy decay/growth. -/
theorem eq_of_isPlanarPotentialSol_eq_zero {lam : ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (h₁ : IsPlanarPotentialSol (potentialSystemForce lam) x₁ y₁)
    (h₂ : IsPlanarPotentialSol (potentialSystemForce lam) x₂ y₂)
    (hx0 : x₁ 0 = x₂ 0) (hy0 : y₁ 0 = y₂ 0) : x₁ = x₂ ∧ y₁ = y₂ := by
  let E : ℝ → ℝ := fun t ↦ (x₁ t - x₂ t) ^ 2 + (y₁ t - y₂ t) ^ 2
  let C : ℝ := 2 * (2 + |lam|)
  have hE0 : E 0 = 0 := by simp [E, hx0, hy0]
  have hEnn : ∀ t : ℝ, 0 ≤ E t := fun t ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hEderiv : ∀ t : ℝ, HasDerivAt E
      (2 * (x₁ t - x₂ t) * (-(y₁ t - y₂ t)) +
        2 * (y₁ t - y₂ t) * (potentialSystemForce lam (x₁ t) -
          potentialSystemForce lam (x₂ t))) t :=
    fun t ↦ by
      have hdx : HasDerivAt (fun s ↦ x₁ s - x₂ s) (-(y₁ t - y₂ t)) t :=
        ((h₁ t).1.sub (h₂ t).1).congr_deriv (by ring)
      have hdy : HasDerivAt (fun s ↦ y₁ s - y₂ s)
          (potentialSystemForce lam (x₁ t) - potentialSystemForce lam (x₂ t)) t :=
        (h₁ t).2.sub (h₂ t).2
      have hsq1 : HasDerivAt (fun s ↦ (x₁ s - x₂ s) ^ 2)
          (2 * (x₁ t - x₂ t) * (-(y₁ t - y₂ t))) t :=
        (hdx.pow 2).congr_deriv (by ring)
      have hsq2 : HasDerivAt (fun s ↦ (y₁ s - y₂ s) ^ 2)
          (2 * (y₁ t - y₂ t) *
            (potentialSystemForce lam (x₁ t) - potentialSystemForce lam (x₂ t))) t :=
        (hdy.fun_pow 2).congr_deriv (by ring)
      exact hsq1.add hsq2
  have hbound : ∀ t : ℝ,
      |2 * (x₁ t - x₂ t) * (-(y₁ t - y₂ t)) +
        2 * (y₁ t - y₂ t) *
          (potentialSystemForce lam (x₁ t) - potentialSystemForce lam (x₂ t))| ≤ C * E t :=
    fun t ↦ by
      set dx := x₁ t - x₂ t
      set dy := y₁ t - y₂ t
      set dg := potentialSystemForce lam (x₁ t) - potentialSystemForce lam (x₂ t)
      have hsin : |Real.sin (x₁ t) - Real.sin (x₂ t)| ≤ |dx| :=
        Real.abs_sin_sub_sin_le (x₁ t) (x₂ t)
      have hdg : |dg| ≤ (1 + |lam|) * |dx| := by
        have hdg_eq : dg = dx + lam * (Real.sin (x₁ t) - Real.sin (x₂ t)) := by
          simp only [dg, dx, potentialSystemForce_apply]; ring
        rw [hdg_eq]
        calc |dx + lam * (Real.sin (x₁ t) - Real.sin (x₂ t))|
            ≤ |dx| + |lam * (Real.sin (x₁ t) - Real.sin (x₂ t))| := abs_add_le _ _
          _ = |dx| + |lam| * |Real.sin (x₁ t) - Real.sin (x₂ t)| := by rw [abs_mul]
          _ ≤ |dx| + |lam| * |dx| := by gcongr
          _ = (1 + |lam|) * |dx| := by ring
      have hprod : 2 * (|dx| * |dy|) ≤ E t := by
        linarith [two_mul_le_add_sq |dx| |dy|, sq_abs dx, sq_abs dy]
      have hlam_nn : 0 ≤ 2 + |lam| := by linarith [abs_nonneg lam]
      calc |2 * dx * (-dy) + 2 * dy * dg|
          ≤ |2 * dx * (-dy)| + |2 * dy * dg| := abs_add_le _ _
        _ = 2 * (|dx| * |dy|) + 2 * |dy| * |dg| := by
            simp only [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
        _ ≤ 2 * (|dx| * |dy|) + 2 * |dy| * ((1 + |lam|) * |dx|) := by gcongr
        _ = (2 + |lam|) * (2 * (|dx| * |dy|)) := by ring
        _ ≤ (2 + |lam|) * E t := mul_le_mul_of_nonneg_left hprod hlam_nn
        _ ≤ 2 * (2 + |lam|) * E t := by nlinarith [hEnn t]
  have hf_pos_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-C * s) * E s)
      (Real.exp (-C * t) *
        (2 * (x₁ t - x₂ t) * (-(y₁ t - y₂ t)) +
          2 * (y₁ t - y₂ t) *
            (potentialSystemForce lam (x₁ t) - potentialSystemForce lam (x₂ t)) - C * E t)) t :=
    fun t ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
        simpa using (((hasDerivAt_id t).const_mul (-C)).exp).congr_deriv (by simp; ring)
      exact (hexp.mul (hEderiv t)).congr_deriv (by ring)
  have hf_pos_anti : Antitone (fun s ↦ Real.exp (-C * s) * E s) := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hf_pos_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hf_pos_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (abs_le.mp (hbound t)).2)
  have hf_neg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (C * s) * E s)
      (Real.exp (C * t) *
        (2 * (x₁ t - x₂ t) * (-(y₁ t - y₂ t)) +
          2 * (y₁ t - y₂ t) *
            (potentialSystemForce lam (x₁ t) - potentialSystemForce lam (x₂ t)) + C * E t)) t :=
    fun t ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (C * s)) (C * Real.exp (C * t)) t := by
        simpa using (((hasDerivAt_id t).const_mul C).exp).congr_deriv (by dsimp only [id]; ring)
      exact (hexp.mul (hEderiv t)).congr_deriv (by ring)
  have hf_neg_mono : Monotone (fun s ↦ Real.exp (C * s) * E s) := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hf_neg_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hf_neg_deriv t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hbound t)).1])
  have hE_zero : ∀ t : ℝ, E t = 0 := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · have hle := hf_pos_anti ht
      simp only [mul_zero, Real.exp_zero, hE0] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hEnn t)
    · have hle := hf_neg_mono ht.le
      simp only [mul_zero, Real.exp_zero, hE0] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hEnn t)
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
  · have h := hE_zero t
    dsimp only [E] at h
    have hsq : (x₁ t - x₂ t) ^ 2 = 0 := by nlinarith [sq_nonneg (y₁ t - y₂ t)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · have h := hE_zero t
    dsimp only [E] at h
    have hsq : (y₁ t - y₂ t) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ t - x₂ t)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma energy_pos_of_ne_zero {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
    {x₀ y₀ : ℝ} (hne : (x₀, y₀) ≠ (0, 0)) : 0 < y₀ ^ 2 / 2 + G x₀ := by
  by_cases hx₀ : x₀ = 0
  · have hy₀ : y₀ ≠ 0 := fun hy ↦ hne (Prod.ext hx₀ hy)
    rw [hx₀, hc.energy_zero, add_zero]
    exact div_pos (sq_pos_of_ne_zero hy₀) two_pos
  · linarith [hc.energy_pos_of_ne hx₀, div_nonneg (sq_nonneg y₀) two_pos.le]

private lemma mem_Icc_turningPoint_of_energy_le {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
    {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : G x ≤ h) :
    x ∈ Icc (-turningPoint G h) (turningPoint G h) := by
  have ha : 0 < turningPoint G h := turningPoint_pos hc hh
  have hGa : G (turningPoint G h) = h := energy_turningPoint hc hh
  refine ⟨?_, ?_⟩
  · by_contra hlt'; push Not at hlt'
    have hpos : 0 < -x := by linarith
    have := hc.strictMonoOn_energy ha.le hpos.le (by linarith)
    rw [hc.even_energy] at this
    linarith
  · by_contra hlt'; push Not at hlt'
    have := hc.strictMonoOn_energy ha.le (by linarith : 0 ≤ x) hlt'
    linarith

private lemma isPeriodicOrbit_symm_surj {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
    (hg_cont : Continuous g) {h : ℝ} (hh : 0 < h) :
    ∃ x y : ℝ → ℝ, IsPlanarPotentialSol g x y ∧ (∀ t : ℝ, y t ^ 2 / 2 + G (x t) = h) ∧
      Function.Periodic x (evenCenterPeriod G h) ∧
      Function.Periodic y (evenCenterPeriod G h) ∧
      (∀ T' : ℝ, 0 < T' → Function.Periodic x T' → Function.Periodic y T' →
        evenCenterPeriod G h ≤ T') ∧
      (∀ x₀ y₀ : ℝ, y₀ ^ 2 / 2 + G x₀ = h → ∃ t₀ : ℝ, x t₀ = x₀ ∧ y t₀ = y₀) := by
  set a := turningPoint G h
  have ha : 0 < a := turningPoint_pos hc hh
  set U : ℝ → ℝ := fun u ↦ 2 * G u
  have hU : ∀ u : ℝ, HasDerivAt U (-2 * (-g u)) u :=
    fun u ↦ ((hc.hasDerivAt_energy u).const_mul 2).congr_deriv (by ring)
  have hUcont : Continuous U := continuous_const.mul hc.continuous_energy
  have hUeven : ∀ u : ℝ, U (-u) = U u := fun u ↦ by simp [U, hc.even_energy u]
  have hU0 : U 0 = 0 := by simp [U, hc.energy_zero]
  have hE : 0 < 2 * h := by linarith
  have hlt : ∀ u ∈ Ico (0 : ℝ) a, U u < 2 * h := fun u hu ↦ by
    have := hc.strictMonoOn_energy hu.1 ha.le hu.2
    dsimp only [U]
    linarith [energy_turningPoint hc hh]
  have haE : U a = 2 * h := by dsimp only [U]; linarith [energy_turningPoint hc hh]
  have hQa : -g a < 0 := neg_lt_zero.mpr (hc.force_pos a ha)
  have hint0 := ODE.intervalIntegrable_inv_sqrt_right_turning
    (Q := fun z ↦ -g z) (U := U) (E := 2 * h) ha hU hlt haE hQa
  set q := ODE.quadratureTime U (2 * h) 0 a
  set xb := ODE.symmPeriodicSol U (2 * h) a
  set yb : ℝ → ℝ := fun t ↦ -ODE.symmPeriodicSolDeriv U (2 * h) a t
  have hper_eq : 4 * q = evenCenterPeriod G h := by
    rw [evenCenterPeriod_apply, ODE.hamiltonianPeriod_eq_two_mul_quadratureTime,
      ODE.quadratureTime_even_symm hUeven hint0]; dsimp only [q, U]; ring
  have hode := ODE.symmPeriodicSol_hasDerivAt ha hU hUeven hlt haE hQa hg_cont.neg
  have hsol_base : IsPlanarPotentialSol g xb yb := fun t ↦ by
    obtain ⟨h1, h2⟩ := hode t
    exact ⟨h1.congr_deriv (by dsimp only [yb]; ring), (h2.neg).congr_deriv (by ring)⟩
  have henergy_base : ∀ t : ℝ, yb t ^ 2 / 2 + G (xb t) = h := fun t ↦ by
    have hcons := ODE.energy_const_of_newton hU (fun s ↦ (hode s).1) (fun s ↦ (hode s).2) 0 t
    have hxb0 : xb 0 = 0 := ODE.symmPeriodicSol_zero ha hUcont hUeven hlt hint0
    have hv0 : ODE.symmPeriodicSolDeriv U (2 * h) a 0 = Real.sqrt (2 * h - U 0) :=
      ODE.symmPeriodicSolDeriv_zero ha hUcont hUeven hlt hint0
    have hv0sq : ODE.symmPeriodicSolDeriv U (2 * h) a 0 ^ 2 = 2 * h := by
      rw [hv0, hU0, sub_zero, Real.sq_sqrt hE.le]
    dsimp only [yb, U] at hcons ⊢
    dsimp only [xb, U] at hxb0
    rw [hxb0, hc.energy_zero, mul_zero, add_zero, hv0sq] at hcons
    linarith [hcons, neg_sq (ODE.symmPeriodicSolDeriv U (2 * h) a t)]
  have hper_xb : Function.Periodic xb (evenCenterPeriod G h) := by
    rw [← hper_eq]
    exact ODE.symmPeriodicSol_periodic ha hUcont hUeven hlt hint0
  have hper_yb : Function.Periodic yb (evenCenterPeriod G h) := by
    rw [← hper_eq]
    intro t
    have h1 := hode (t + 4 * q)
    have h2 := hode t
    have hperx : (fun s ↦ xb (s + 4 * q)) = xb :=
      funext (ODE.symmPeriodicSol_periodic ha hUcont hUeven hlt hint0)
    dsimp only [xb] at hperx
    have h1' := h1.1.comp t ((hasDerivAt_id t).add_const (4 * q))
    dsimp only [Function.comp_def, id] at h1'
    rw [hperx, mul_one] at h1'
    have hveq := h1'.unique h2.1
    dsimp only [yb]
    rw [hveq]
  refine ⟨xb, yb, hsol_base, henergy_base, hper_xb, hper_yb, ?_, ?_⟩
  · intro T' hT' hpx _
    rw [← hper_eq]
    exact (ODE.symmPeriodicSol_least_period ha hUcont hUeven hlt hint0 hT' hpx).1
  · intro x₀ y₀ hx₀y₀
    have hx₀_Icc : x₀ ∈ Icc (-a) a :=
      mem_Icc_turningPoint_of_energy_le hc hh (by linarith [sq_nonneg y₀, hx₀y₀])
    have hxb_negq : xb (-q) = -a := by
      dsimp only [xb]
      rw [ODE.symmPeriodicSol_neg ha hUcont hUeven hlt hint0,
        ODE.symmPeriodicSol_quarter ha hUcont hUeven hlt hint0]
    have hxb_posq : xb q = a := ODE.symmPeriodicSol_quarter ha hUcont hUeven hlt hint0
    have hxb_cont : Continuous xb :=
      continuous_iff_continuousAt.mpr fun t ↦ (hsol_base t).1.continuousAt
    have hq_nn : -q ≤ q := by
      have hqp := ODE.quadratureTime_pos ha hUcont hint0 (fun u hu ↦ hlt u ⟨hu.1.le, hu.2⟩)
      linarith
    have hx₀_mem : x₀ ∈ Icc (xb (-q)) (xb q) := ⟨by linarith [hx₀_Icc.1, hxb_negq],
      by linarith [hx₀_Icc.2, hxb_posq]⟩
    obtain ⟨t₁, ht₁_Icc, hxt₁⟩ := intermediate_value_Icc hq_nn hxb_cont.continuousOn hx₀_mem
    have hyb_nonpos : yb t₁ ≤ 0 := by
      have hlt_all : ∀ u ∈ Ioo (-a) a, U u < 2 * h := fun u hu ↦ by
        rcases le_or_gt 0 u with hu0 | hu0
        · exact hlt u ⟨hu0, hu.2⟩
        · have hUneg_u : U (-u) = U u := hUeven u
          linarith [hlt (-u) ⟨by linarith, by linarith [hu.1]⟩, hUneg_u]
      have hUneg : U (-a) = 2 * h := by rw [hUeven, haE]
      have hint_all : IntervalIntegrable (fun u ↦ (Real.sqrt (2 * h - U u))⁻¹) volume (-a) a :=
        (show IntervalIntegrable (fun u ↦ (Real.sqrt (2 * h - U u))⁻¹) volume (-a) 0 from by
          simpa [hUeven] using (hint0.comp_sub_left 0).symm).trans hint0
      have hT2 : ODE.quadratureTime U (2 * h) (-a) a = 2 * q :=
        ODE.quadratureTime_even_symm hUeven hint0
      have hmem : t₁ + q ∈ Icc 0 (ODE.quadratureTime U (2 * h) (-a) a) :=
        ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2, hT2]⟩
      have hder_nn : 0 ≤ ODE.asymmPeriodicSolDeriv U (2 * h) (-a) a (t₁ + q) := by
        rcases eq_or_lt_of_le hmem.1 with h0 | hpos
        · rw [← h0, ODE.asymmPeriodicSolDeriv_zero (by linarith) hUcont hint_all hlt_all hUneg haE]
        · rcases eq_or_lt_of_le hmem.2 with h2 | hlt2
          · rw [h2, ODE.asymmPeriodicSolDeriv_half (by linarith) hUcont hint_all hlt_all hUneg haE]
          · exact (ODE.asymmPeriodicSolDeriv_pos_of_mem_Ioo (by linarith) hUcont hint_all hlt_all
              ⟨hpos, hlt2⟩).le
      dsimp only [yb]
      rw [ODE.symmPeriodicSolDeriv_def]
      linarith
    have hysq_eq : yb t₁ ^ 2 = y₀ ^ 2 := by
      have he := henergy_base t₁
      rw [hxt₁] at he
      linarith [hx₀y₀]
    rcases le_or_gt y₀ 0 with hy₀_le | hy₀_pos
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq_eq with heq | hneg
      · exact ⟨t₁, hxt₁, heq⟩
      · exact ⟨t₁, hxt₁, by linarith⟩
    · have hybt₁ : yb t₁ = -y₀ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq_eq with heq | hneg
        · linarith
        · exact hneg
      have hrefl_x : xb (2 * q - t₁) = x₀ := by
        dsimp only [xb, q]
        rw [ODE.symmPeriodicSol_reflect ha hUcont hUeven hlt hint0 t₁]
        exact hxt₁
      have hrefl_y : yb (2 * q - t₁) = y₀ := by
        have hfun : (fun s ↦ xb (2 * q - s)) = xb :=
          funext (ODE.symmPeriodicSol_reflect ha hUcont hUeven hlt hint0)
        have hd1 : HasDerivAt (fun s ↦ xb (2 * q - s)) (-yb (2 * q - t₁) * (-1)) t₁ := by
          simpa [Function.comp_def] using
            (hsol_base (2 * q - t₁)).1.comp t₁ ((hasDerivAt_id t₁).const_sub (2 * q))
        rw [hfun] at hd1
        have hyeq : -yb (2 * q - t₁) * (-1) = -yb t₁ := hd1.unique (hsol_base t₁).1
        linarith
      exact ⟨2 * q - t₁, hrefl_x, hrefl_y⟩

private lemma isPeriodicOrbitSurrounding_of_energy_surj {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) {h T : ℝ} (hh : 0 < h) (hT : 0 < T)
    {x y : ℝ → ℝ} (henergy : ∀ t : ℝ, y t ^ 2 / 2 + G (x t) = h)
    (hpx : Function.Periodic x T) (hpy : Function.Periodic y T)
    (hsurj : ∀ x₀ y₀ : ℝ, y₀ ^ 2 / 2 + G x₀ = h → ∃ t₀ : ℝ, x t₀ = x₀ ∧ y t₀ = y₀) :
    Dynamics.IsPeriodicOrbitSurrounding (0, 0) (fun t ↦ (x t, y t)) := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (x t, y t)
  refine ⟨⟨T, hT, fun t ↦ Prod.ext (hpx t) (hpy t)⟩, ?_, ?_⟩
  · let H : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 / 2 + G p.1
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | H p < h}
    have hH_cont : Continuous H :=
      (continuous_snd.pow 2 |>.div_const 2).add (hc.continuous_energy.comp continuous_fst)
    have hS_open : IsOpen S := isOpen_Iio.preimage hH_cont
    have hS_sub : S ⊆ Icc (-turningPoint G h) (turningPoint G h) ×ˢ
        Icc (-Real.sqrt (2 * h)) (Real.sqrt (2 * h)) := by
      intro p hp
      have hp_lt : p.2 ^ 2 / 2 + G p.1 < h := hp
      have hp1 : p.1 ∈ Icc (-turningPoint G h) (turningPoint G h) :=
        mem_Icc_turningPoint_of_energy_le hc hh (by linarith [sq_nonneg p.2])
      have hp2_sq : p.2 ^ 2 ≤ 2 * h := by
        have hGp_nn : 0 ≤ G p.1 := by
          by_cases hp1_0 : p.1 = 0
          · rw [hp1_0, hc.energy_zero]
          · exact (hc.energy_pos_of_ne hp1_0).le
        linarith
      have hp2 : p.2 ∈ Icc (-Real.sqrt (2 * h)) (Real.sqrt (2 * h)) :=
        abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hp2_sq))
      exact ⟨hp1, hp2⟩
    have hSb : Bornology.IsBounded S :=
      (isCompact_Icc.prod isCompact_Icc).isBounded.subset hS_sub
    have hfr : frontier S ⊆ Set.range γ := by
      intro p hp
      have hcl : closure S ⊆ {q : ℝ × ℝ | H q ≤ h} :=
        closure_minimal (fun _ (hq : H _ < h) ↦ hq.le) (isClosed_Iic.preimage hH_cont)
      have hle : H p ≤ h := hcl hp.1
      have hnot_lt : ¬ H p < h := fun hpS ↦ hp.2 (hS_open.interior_eq.symm ▸ hpS)
      obtain ⟨t, ht1, ht2⟩ := hsurj p.1 p.2 (le_antisymm hle (not_lt.mp hnot_lt))
      exact ⟨t, Prod.ext ht1 ht2⟩
    exact TauCeti.subset_filledHull_of_frontier_subset hSb hfr (by simpa [S, H, hc.energy_zero])
  · rintro ⟨t, ht⟩
    have h0 := henergy t
    have hxt : x t = 0 := congrArg Prod.fst ht
    have hyt : y t = 0 := congrArg Prod.snd ht
    rw [hxt, hyt, hc.energy_zero] at h0
    linarith

private lemma exists_minimal_orbit_through_of_isGlobalEvenCenter {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g) {x₀ y₀ : ℝ}
    (hne : (x₀, y₀) ≠ (0, 0)) :
    ∃ x y : ℝ → ℝ, IsPlanarPotentialSol g x y ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
      (∀ t : ℝ, y t ^ 2 / 2 + G (x t) = y₀ ^ 2 / 2 + G x₀) ∧
      Function.Periodic x (evenCenterPeriod G (y₀ ^ 2 / 2 + G x₀)) ∧
      Function.Periodic y (evenCenterPeriod G (y₀ ^ 2 / 2 + G x₀)) ∧
      (∀ T' : ℝ, 0 < T' → Function.Periodic x T' → Function.Periodic y T' →
        evenCenterPeriod G (y₀ ^ 2 / 2 + G x₀) ≤ T') ∧
      Dynamics.IsPeriodicOrbitSurrounding (0, 0) (fun t ↦ (x t, y t)) := by
  set h := y₀ ^ 2 / 2 + G x₀
  have hh : 0 < h := energy_pos_of_ne_zero hc hne
  obtain ⟨xb, yb, hsol, henergy, hpx, hpy, hmin, hsurj⟩ :=
    isPeriodicOrbit_symm_surj hc hg_cont hh
  have hsurr_b : Dynamics.IsPeriodicOrbitSurrounding (0, 0) (fun t ↦ (xb t, yb t)) :=
    isPeriodicOrbitSurrounding_of_energy_surj hc hh (evenCenterPeriod_pos hc hh)
      henergy hpx hpy hsurj
  obtain ⟨t₀, hxt₀, hyt₀⟩ := hsurj x₀ y₀ rfl
  refine ⟨fun t ↦ xb (t + t₀), fun t ↦ yb (t + t₀), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨hd1, hd2⟩ := hsol (t + t₀)
    exact ⟨by simpa [Function.comp_def] using
        (hd1.comp t ((hasDerivAt_id t).add_const t₀)).congr_deriv (by ring),
      by simpa [Function.comp_def] using
        (hd2.comp t ((hasDerivAt_id t).add_const t₀)).congr_deriv (by ring)⟩
  · simpa using hxt₀
  · simpa using hyt₀
  · intro t; exact henergy (t + t₀)
  · intro t
    dsimp only
    rw [show t + evenCenterPeriod G h + t₀ = (t + t₀) + evenCenterPeriod G h by ring]
    exact hpx (t + t₀)
  · intro t
    dsimp only
    rw [show t + evenCenterPeriod G h + t₀ = (t + t₀) + evenCenterPeriod G h by ring]
    exact hpy (t + t₀)
  · intro T' hT' hpx' hpy'
    refine hmin T' hT' (fun s ↦ ?_) (fun s ↦ ?_)
    · have h1 := hpx' (s - t₀)
      dsimp only at h1; rwa [sub_add_cancel, show s - t₀ + T' + t₀ = s + T' by ring] at h1
    · have h1 := hpy' (s - t₀)
      dsimp only at h1; rwa [sub_add_cancel, show s - t₀ + T' + t₀ = s + T' by ring] at h1
  · exact hsurr_b.shift t₀

private lemma contDiffOn_potentialPlanarVec_force (lam : ℝ) :
    ContDiffOn ℝ 1 (potentialPlanarVec (potentialSystemForce lam)) Set.univ := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (-p.2, p.1 + lam * Real.sin p.1)) :=
    contDiff_snd.neg.prodMk
      (contDiff_fst.add (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)))
  simpa [potentialPlanarVec_def, potentialSystemForce_def] using h1.contDiffOn

/-- Equivalence between `Dynamics.IsPlanarIntegralCurveIn` for `potentialPlanarVec g` on
`Set.univ` and `IsPlanarPotentialSol g x y`. -/
theorem isPlanarIntegralCurveIn_iff_isPlanarPotentialSol (g x y : ℝ → ℝ) :
    Dynamics.IsPlanarIntegralCurveIn (potentialPlanarVec g) Set.univ (x 0, y 0)
        (fun t ↦ (x t, y t)) ↔
      IsPlanarPotentialSol g x y := by
  refine ⟨fun ⟨_, _, hd⟩ t ↦ ?_, fun h ↦ ⟨rfl, fun _ ↦ mem_univ _, fun t ↦ (h t).1.prodMk (h t).2⟩⟩
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)⟩

/-- Every potential system `x' = -y, y' = x + λ sin x` with `λ > -1` has a non-degenerate planar
center at `(0, 0)` on `Set.univ` by the Teixeira–Yang reversible center theorem. -/
theorem isNonDegeneratePlanarCenter_potentialSystem {lam : ℝ} (hlam1 : -1 < lam) :
    Dynamics.IsNonDegeneratePlanarCenter (potentialPlanarVec (potentialSystemForce lam))
      Set.univ (0, 0) := by
  have hX : ContDiffOn ℝ 1 (potentialPlanarVec (potentialSystemForce lam)) Set.univ :=
    contDiffOn_potentialPlanarVec_force lam
  have hdiff : DifferentiableAt ℝ (potentialPlanarVec (potentialSystemForce lam)) (0, 0) :=
    (hX.contDiffAt (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  have hdet : 0 < Dynamics.planarJacobianDet (potentialPlanarVec (potentialSystemForce lam))
      (0, 0) := by
    rw [Dynamics.planarJacobianDet_eq_partials hdiff]
    have h1 : deriv (fun x ↦ (potentialPlanarVec (potentialSystemForce lam) (x, (0 : ℝ))).1) 0 =
        0 := by simp
    have h2 : deriv (fun y ↦ (potentialPlanarVec (potentialSystemForce lam) ((0 : ℝ), y)).2) 0 =
        0 := by simp
    have h3 : deriv (fun y ↦ (potentialPlanarVec (potentialSystemForce lam) ((0 : ℝ), y)).1) 0 =
        -1 := by simp
    have h4 : deriv (fun x ↦ (potentialPlanarVec (potentialSystemForce lam) (x, (0 : ℝ))).2) 0 =
        1 + lam := by simp [potentialPlanarVec_apply]
    rw [h1, h2, h3, h4]
    linarith
  exact Dynamics.isNonDegeneratePlanarCenter_of_isReversibleOn_planarFlipY isOpen_univ (mem_univ _)
    hX (by simp) hdet fun _ _ ↦ by ext <;> simp

/-- Every positive energy level `h > 0` of a global even center `(g, G)` (`G' = g`, `g` continuous)
carries a periodic solution surrounding `(0, 0)` with minimal period `evenCenterPeriod G h`. -/
theorem isPeriodicOrbitSurrounding_of_isGlobalEvenCenter {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g) {h : ℝ} (hh : 0 < h) :
    ∃ x y : ℝ → ℝ, IsPlanarPotentialSol g x y ∧ (∀ t : ℝ, y t ^ 2 / 2 + G (x t) = h) ∧
      Function.Periodic x (evenCenterPeriod G h) ∧
      Function.Periodic y (evenCenterPeriod G h) ∧
      (∀ T' : ℝ, 0 < T' → Function.Periodic x T' → Function.Periodic y T' →
        evenCenterPeriod G h ≤ T') ∧
      Dynamics.IsPeriodicOrbitSurrounding (0, 0) (fun t ↦ (x t, y t)) := by
  obtain ⟨x, y, hsol, henergy, hpx, hpy, hmin, hsurj⟩ := isPeriodicOrbit_symm_surj hc hg_cont hh
  exact ⟨x, y, hsol, henergy, hpx, hpy, hmin, isPeriodicOrbitSurrounding_of_energy_surj hc hh
    (evenCenterPeriod_pos hc hh) henergy hpx hpy hsurj⟩

/-- Existence of a non-constant periodic orbit passing through any nonzero initial point
`(x₀, y₀) ≠ (0, 0)` when `λ ∈ IsGlobalPotentialParam`. -/
theorem exists_periodic_orbit_through_of_isGlobalPotentialParam {lam x₀ y₀ : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : (x₀, y₀) ≠ (0, 0)) :
    ∃ x y : ℝ → ℝ, IsPlanarPotentialSol (potentialSystemForce lam) x y ∧
      x 0 = x₀ ∧ y 0 = y₀ ∧
      Function.Periodic x (evenCenterPeriod (potentialSystemEnergy lam)
        (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀)) ∧
      Function.Periodic y (evenCenterPeriod (potentialSystemEnergy lam)
        (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀)) ∧
      ¬ (∀ t : ℝ, x t = x₀ ∧ y t = y₀) := by
  have hc : IsGlobalEvenCenter (potentialSystemForce lam) (potentialSystemEnergy lam) :=
    isGlobalEvenCenter_potentialSystem hlam
  have hg_cont : Continuous (potentialSystemForce lam) :=
    continuous_id.add (continuous_const.mul Real.continuous_sin)
  obtain ⟨x, y, hsol, hx0, hy0, _, hpx, hpy, _, hsurr⟩ :=
    exists_minimal_orbit_through_of_isGlobalEvenCenter hc hg_cont hne
  obtain ⟨t, ht⟩ := hsurr.exists_ne_zero
  exact ⟨x, y, hsol, hx0, hy0, hpx, hpy,
    fun hconst ↦ ht (Prod.ext ((hconst t).1.trans hx0.symm) ((hconst t).2.trans hy0.symm))⟩

/-- Existence of a non-constant periodic orbit of minimal period `T(h)` conserving energy `h`
passing through any nonzero initial point `(x₀, y₀) ≠ (0, 0)` when
`λ ∈ IsGlobalPotentialParam`. -/
theorem exists_minimal_periodic_orbit_through_of_isGlobalPotentialParam {lam x₀ y₀ : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : (x₀, y₀) ≠ (0, 0)) :
    ∃ x y : ℝ → ℝ, IsPlanarPotentialSol (potentialSystemForce lam) x y ∧
      x 0 = x₀ ∧ y 0 = y₀ ∧
      (∀ t : ℝ, y t ^ 2 / 2 + potentialSystemEnergy lam (x t) =
        y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀) ∧
      Function.Periodic x (evenCenterPeriod (potentialSystemEnergy lam)
        (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀)) ∧
      Function.Periodic y (evenCenterPeriod (potentialSystemEnergy lam)
        (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀)) ∧
      (∀ T' : ℝ, 0 < T' → Function.Periodic x T' → Function.Periodic y T' →
        evenCenterPeriod (potentialSystemEnergy lam)
          (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀) ≤ T') ∧
      ¬ (∀ t : ℝ, x t = x₀ ∧ y t = y₀) := by
  have hc : IsGlobalEvenCenter (potentialSystemForce lam) (potentialSystemEnergy lam) :=
    isGlobalEvenCenter_potentialSystem hlam
  have hg_cont : Continuous (potentialSystemForce lam) :=
    continuous_id.add (continuous_const.mul Real.continuous_sin)
  obtain ⟨x, y, hsol, hx0, hy0, henergy, hpx, hpy, hmin, hsurr⟩ :=
    exists_minimal_orbit_through_of_isGlobalEvenCenter hc hg_cont hne
  obtain ⟨t, ht⟩ := hsurr.exists_ne_zero
  exact ⟨x, y, hsol, hx0, hy0, henergy, hpx, hpy, hmin,
    fun hconst ↦ ht (Prod.ext ((hconst t).1.trans hx0.symm) ((hconst t).2.trans hy0.symm))⟩

/-- Converse: if every nonzero initial state `(x₀, y₀) ≠ (0, 0)` lies on a non-constant periodic
orbit of `x' = -y, y' = g_λ(x)`, then `λ ∈ IsGlobalPotentialParam` (`g_λ(x) > 0` for `x > 0`). -/
theorem isGlobalPotentialParam_of_globalCenter {lam : ℝ}
    (hgc : ∀ x₀ y₀ : ℝ, (x₀, y₀) ≠ (0, 0) →
      ∃ x y : ℝ → ℝ, ∃ T > 0, IsPlanarPotentialSol (potentialSystemForce lam) x y ∧
        x 0 = x₀ ∧ y 0 = y₀ ∧ Function.Periodic x T ∧ Function.Periodic y T ∧
        ¬ (∀ t : ℝ, x t = x₀ ∧ y t = y₀)) :
    IsGlobalPotentialParam lam := by
  have hno_eq : ∀ x_e : ℝ, 0 < x_e → potentialSystemForce lam x_e ≠ 0 := by
    intro x_e hxe hzero
    obtain ⟨x, y, _, _, hsol, hx0, hy0, _, _, hnc⟩ := hgc x_e 0 (by simp [hxe.ne'])
    have hconst_sol : IsPlanarPotentialSol (potentialSystemForce lam) (fun _ ↦ x_e) (fun _ ↦ 0) :=
      fun t ↦ ⟨by simpa using hasDerivAt_const t x_e,
        by simpa using (hasDerivAt_const t (0 : ℝ)).congr_deriv hzero.symm⟩
    obtain ⟨hx_eq, hy_eq⟩ := eq_of_isPlanarPotentialSol_eq_zero hsol hconst_sol hx0 hy0
    apply hnc
    intro t
    exact ⟨congrFun hx_eq t, congrFun hy_eq t⟩
  intro x₁ hx₁
  by_contra hle; push Not at hle
  rcases le_or_gt (-1 : ℝ) lam with hlam1 | hlam1
  · have hpos_small : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 < potentialSystemForce lam u := by
      intro u hu0 hu1
      rcases le_or_gt lam 1 with hlam_le | hlam_gt
      · exact isGlobalPotentialParam_of_mem_Icc ⟨hlam1, hlam_le⟩ u hu0
      · rw [potentialSystemForce_apply]
        have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0.le
          (hu1.trans (by linarith [Real.two_le_pi]))
        nlinarith
    set x₂ := min x₁ 1
    have hx₂_pos : 0 < x₂ := lt_min hx₁ zero_lt_one
    have hx₂_le1 : x₂ ≤ 1 := min_le_right x₁ 1
    have hx₂_lex₁ : x₂ ≤ x₁ := min_le_left x₁ 1
    have hgx₂ : 0 < potentialSystemForce lam x₂ := hpos_small x₂ hx₂_pos hx₂_le1
    have hg_cont : Continuous (potentialSystemForce lam) :=
      continuous_id.add (continuous_const.mul Real.continuous_sin)
    obtain ⟨x_e, hxe_Icc, hxe_zero⟩ := intermediate_value_Icc' hx₂_lex₁ hg_cont.continuousOn
      ⟨hle, hgx₂.le⟩
    exact hno_eq x_e (lt_of_lt_of_le hx₂_pos hxe_Icc.1) hxe_zero
  · have h1 : HasDerivAt (potentialSystemForce lam) (1 + lam) 0 := by
      simpa only [Real.cos_zero, mul_one] using hasDerivAt_potentialSystemForce lam 0
    have hneg : 1 + lam < 0 := by linarith
    have hev := (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp h1)).2 0 hneg
    rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨δ, hδ, hclose⟩
    set x₂ := δ / 2
    have hx₂_pos : 0 < x₂ := half_pos hδ
    have hG_cont : Continuous (potentialSystemEnergy lam) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_potentialSystemEnergy lam u).continuousAt
    obtain ⟨c, hc_Ioo, hc_slope⟩ := exists_hasDerivAt_eq_slope (potentialSystemEnergy lam)
      (potentialSystemForce lam) hx₂_pos hG_cont.continuousOn
      fun u _ ↦ hasDerivAt_potentialSystemEnergy lam u
    have hc_close := hclose (y := c)
      (by
        dsimp only [x₂] at hc_Ioo
        rw [Real.dist_eq, sub_zero, abs_of_pos hc_Ioo.1]
        linarith [hc_Ioo.2])
      hc_Ioo.1.ne'
    rw [slope_def_field, show potentialSystemForce lam 0 = 0 by simp, sub_zero, sub_zero,
      div_neg_iff] at hc_close
    have hgc_neg : potentialSystemForce lam c < 0 := by
      rcases hc_close with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith [hc_Ioo.1]
      · exact hnum
    rw [show potentialSystemEnergy lam 0 = 0 by simp, sub_zero, sub_zero,
      eq_div_iff hx₂_pos.ne'] at hc_slope
    have hGx₂_neg : potentialSystemEnergy lam x₂ < 0 := by
      nlinarith [hc_slope, hgc_neg, hx₂_pos]
    obtain ⟨x, y, T, hT, hsol, hx0, hy0, _, hyp, _⟩ := hgc x₂ 0 (by simp [hx₂_pos.ne'])
    have hyT : y T = 0 := by simpa [hy0] using hyp 0
    have hy_cont : Continuous y :=
      continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.continuousAt
    obtain ⟨t₀, _, ht₀_deriv⟩ := exists_hasDerivAt_eq_zero hT hy_cont.continuousOn
      (by rw [hy0, hyT]) fun t _ ↦ (hsol t).2
    have hg_xt₀ : potentialSystemForce lam (x t₀) = 0 := ht₀_deriv
    have hU : ∀ u : ℝ, HasDerivAt (fun z ↦ 2 * potentialSystemEnergy lam z)
        (-2 * (-potentialSystemForce lam u)) u :=
      fun u ↦ ((hasDerivAt_potentialSystemEnergy lam u).const_mul 2).congr_deriv (by ring)
    have hcons := ODE.energy_const_of_newton hU (fun s ↦ (hsol s).1)
      (fun s ↦ ((hsol s).2.neg).congr_deriv (by ring)) 0 t₀
    rw [hx0, hy0] at hcons
    have hxt₀_ne : x t₀ ≠ 0 := by
      intro h0
      rw [h0, show potentialSystemEnergy lam 0 = 0 by simp] at hcons
      nlinarith [sq_nonneg (-y t₀), hGx₂_neg]
    have hg_abs : potentialSystemForce lam |x t₀| = 0 := by
      rcases le_or_gt 0 (x t₀) with hge | hlt
      · rwa [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, potentialSystemForce_apply, Real.sin_neg]
        have h0 : x t₀ + lam * Real.sin (x t₀) = 0 := hg_xt₀
        linarith
    exact hno_eq |x t₀| (abs_pos.mpr hxt₀_ne) hg_abs

/-- Characterization of `IsGlobalPotentialParam lam`: `x + λ sin x > 0` for all `x > 0` if and
only if every nonzero point `(x₀, y₀) ≠ (0, 0)` lies on a non-constant periodic orbit of
`x' = -y, y' = g_λ(x)`. -/
theorem isGlobalPotentialParam_iff_globalCenter (lam : ℝ) :
    IsGlobalPotentialParam lam ↔
      ∀ x₀ y₀ : ℝ, (x₀, y₀) ≠ (0, 0) →
        ∃ x y : ℝ → ℝ, ∃ T > 0, IsPlanarPotentialSol (potentialSystemForce lam) x y ∧
          x 0 = x₀ ∧ y 0 = y₀ ∧ Function.Periodic x T ∧ Function.Periodic y T ∧
          ¬ (∀ t : ℝ, x t = x₀ ∧ y t = y₀) := by
  refine ⟨fun hlam x₀ y₀ hne ↦ ?_, isGlobalPotentialParam_of_globalCenter⟩
  obtain ⟨x, y, hsol, hx0, hy0, hpx, hpy, hnc⟩ :=
    exists_periodic_orbit_through_of_isGlobalPotentialParam hlam hne
  have hc := isGlobalEvenCenter_potentialSystem hlam
  exact ⟨x, y, evenCenterPeriod (potentialSystemEnergy lam)
    (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀),
    evenCenterPeriod_pos hc (energy_pos_of_ne_zero hc hne),
    hsol, hx0, hy0, hpx, hpy, hnc⟩

/-- For every global-center parameter `λ ∈ IsGlobalPotentialParam`, the maximal period annulus
of `potentialPlanarVec (potentialSystemForce lam)` around `(0, 0)` is all of `Set.univ`. -/
theorem periodAnnulus_potentialSystem_eq_univ {lam : ℝ} (hlam : IsGlobalPotentialParam lam) :
    Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce lam)) Set.univ (0, 0) =
      Set.univ := by
  refine Subset.antisymm (subset_univ _)
    (Dynamics.subset_periodAnnulus_of_isOpen isOpen_univ Subset.rfl fun r hr ↦ ?_)
  have hc : IsGlobalEvenCenter (potentialSystemForce lam) (potentialSystemEnergy lam) :=
    isGlobalEvenCenter_potentialSystem hlam
  have hg_cont : Continuous (potentialSystemForce lam) :=
    continuous_id.add (continuous_const.mul Real.continuous_sin)
  obtain ⟨x, y, hsol, hx0, hy0, _, _, _, _, hsurr⟩ :=
    exists_minimal_orbit_through_of_isGlobalEvenCenter hc hg_cont hr.2
  have hcurve : Dynamics.IsPlanarIntegralCurveIn (potentialPlanarVec (potentialSystemForce lam))
      Set.univ r (fun t ↦ (x t, y t)) := by
    have h0 : (x 0, y 0) = r := Prod.ext hx0 hy0
    rw [← h0]
    exact (isPlanarIntegralCurveIn_iff_isPlanarPotentialSol _ x y).mpr hsol
  exact ⟨fun t ↦ (x t, y t), hcurve, hsurr⟩

/-- Global-center characterization in `Dynamics`: `λ ∈ IsGlobalPotentialParam` if and only if
`(0, 0)` is a planar center of `potentialPlanarVec (potentialSystemForce lam)` with maximal
period annulus equal to `Set.univ`. -/
theorem isPlanarCenter_potentialSystem_iff (lam : ℝ) :
    IsGlobalPotentialParam lam ↔
      Dynamics.IsPlanarCenter (potentialPlanarVec (potentialSystemForce lam)) Set.univ (0, 0) ∧
      Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce lam)) Set.univ (0, 0) =
        Set.univ := by
  refine ⟨fun hlam ↦ ⟨?_, periodAnnulus_potentialSystem_eq_univ hlam⟩, fun ⟨_, hpa⟩ ↦ ?_⟩
  · rw [Dynamics.isPlanarCenter_iff_mem_periodAnnulus, periodAnnulus_potentialSystem_eq_univ hlam]
    exact ⟨mem_univ _, by simp, mem_univ _⟩
  · refine isGlobalPotentialParam_of_globalCenter fun x₀ y₀ hne ↦ ?_
    have hmem : (x₀, y₀) ∈
        Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce lam)) Set.univ (0, 0) :=
      hpa.symm ▸ mem_univ (x₀, y₀)
    obtain ⟨δ, hcurve, hsurr⟩ :=
      Dynamics.definesPeriodicOrbitSurrounding_of_mem_periodAnnulus hmem hne
    obtain ⟨T, hT, hper⟩ := hsurr.1
    obtain ⟨t, ht⟩ := hsurr.exists_ne_zero
    have hsol : IsPlanarPotentialSol (potentialSystemForce lam)
        (fun s ↦ (δ s).1) (fun s ↦ (δ s).2) :=
      (isPlanarIntegralCurveIn_iff_isPlanarPotentialSol _ _ _).mp
        (by simpa [hcurve.1] using hcurve)
    exact ⟨fun s ↦ (δ s).1, fun s ↦ (δ s).2, T, hT, hsol,
      congrArg Prod.fst hcurve.1, congrArg Prod.snd hcurve.1,
      fun s ↦ congrArg Prod.fst (hper s), fun s ↦ congrArg Prod.snd (hper s),
      fun hconst ↦ ht (Prod.ext ((hconst t).1.trans (congrArg Prod.fst hcurve.1).symm)
        ((hconst t).2.trans (congrArg Prod.snd hcurve.1).symm))⟩

/-- For `λ ∈ IsGlobalPotentialParam` and `(x₀, y₀) ≠ (0, 0)`, `Dynamics.centerPeriodFun` agrees
with `evenCenterPeriod (potentialSystemEnergy lam) (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀)`. -/
theorem centerPeriodFun_potentialSystem_eq {lam x₀ y₀ : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hne : (x₀, y₀) ≠ (0, 0)) :
    Dynamics.centerPeriodFun (potentialPlanarVec (potentialSystemForce lam)) Set.univ (x₀, y₀) =
      evenCenterPeriod (potentialSystemEnergy lam)
        (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀) := by
  obtain ⟨x, y, hsol, hx0, hy0, _, hpx, hpy, hmin, _⟩ :=
    exists_minimal_periodic_orbit_through_of_isGlobalPotentialParam hlam hne
  let γ : ℝ → ℝ × ℝ := fun t ↦ (x t, y t)
  have hcurve : Dynamics.IsPlanarIntegralCurveIn (potentialPlanarVec (potentialSystemForce lam))
      Set.univ (x₀, y₀) γ := by
    have h0 : (x 0, y 0) = (x₀, y₀) := Prod.ext hx0 hy0
    rw [← h0]
    exact (isPlanarIntegralCurveIn_iff_isPlanarPotentialSol _ x y).mpr hsol
  rw [Dynamics.centerPeriodFun_eq_orbitMinimalPeriod isOpen_univ
    (contDiffOn_potentialPlanarVec_force lam) hcurve, Dynamics.orbitMinimalPeriod_def]
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have hT_pos : 0 < evenCenterPeriod (potentialSystemEnergy lam)
      (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀) :=
    evenCenterPeriod_pos hc (energy_pos_of_ne_zero hc hne)
  have hleast : IsLeast {T : ℝ | 0 < T ∧ Function.Periodic γ T}
      (evenCenterPeriod (potentialSystemEnergy lam)
        (y₀ ^ 2 / 2 + potentialSystemEnergy lam x₀)) :=
    ⟨⟨hT_pos, fun t ↦ Prod.ext (hpx t) (hpy t)⟩, fun _ ⟨hT', hper⟩ ↦
      hmin _ hT' (fun t ↦ congrArg Prod.fst (hper t)) (fun t ↦ congrArg Prod.snd (hper t))⟩
  exact hleast.csInf_eq

/-- At `λ = -1`, `(0, 0)` is a nilpotent global planar center: it is a planar center with maximal
period annulus `Set.univ`, zero Jacobian determinant, and zero trace. -/
theorem nilpotentPlanarCenter_potentialSystem_neg_one :
    Dynamics.IsPlanarCenter (potentialPlanarVec (potentialSystemForce (-1))) Set.univ (0, 0) ∧
    Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce (-1))) Set.univ (0, 0) =
      Set.univ ∧
    Dynamics.planarJacobianDet (potentialPlanarVec (potentialSystemForce (-1))) (0, 0) = 0 ∧
    Dynamics.planarTrace (potentialPlanarVec (potentialSystemForce (-1))) (0, 0) = 0 := by
  have hc := (isPlanarCenter_potentialSystem_iff (-1)).mp
    (isGlobalPotentialParam_of_mem_Icc ⟨le_rfl, by norm_num⟩)
  have hdiff : DifferentiableAt ℝ (potentialPlanarVec (potentialSystemForce (-1))) (0, 0) :=
    ((contDiffOn_potentialPlanarVec_force (-1)).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  refine ⟨hc.1, hc.2, ?_, ?_⟩
  · rw [Dynamics.planarJacobianDet_eq_partials hdiff]
    simp [potentialPlanarVec_apply]
  · rw [Dynamics.planarTrace_eq_partials hdiff]
    simp

/-- Coercivity from global periodicity: if an even potential `G` (`G(0) = 0`, `G' = g` with
`g(x) > 0` for `x > 0`) admits a periodic solution through `(0, y₀)` for every `y₀ ≠ 0`, then
`G(x) → +∞` as `x → +∞`, so `(g, G)` is a `IsGlobalEvenCenter`. -/
theorem isGlobalEvenCenter_of_globalCenter {g G : ℝ → ℝ}
    (heven : ∀ x : ℝ, G (-x) = G x) (hG0 : G 0 = 0)
    (hG : ∀ x : ℝ, HasDerivAt G (g x) x) (hg_pos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hgc : ∀ y₀ : ℝ, y₀ ≠ 0 →
      ∃ x y : ℝ → ℝ, ∃ T > 0, IsPlanarPotentialSol g x y ∧
        x 0 = 0 ∧ y 0 = y₀ ∧ Function.Periodic x T ∧ Function.Periodic y T) :
    IsGlobalEvenCenter g G := by
  refine ⟨heven, hG0, hG, hg_pos, ?_⟩
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  have hmono_strict : StrictMonoOn G (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hGcont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(hG x).deriv]
      exact hg_pos x hx
  have hmono : MonotoneOn G (Ici 0) := hmono_strict.monotoneOn
  rw [Filter.tendsto_atTop_atTop]
  intro b
  by_contra hnb
  push Not at hnb
  have hbd : ∀ x : ℝ, 0 ≤ x → G x < b := fun x hx ↦ by
    rcases hnb x with ⟨a, hxa, hba⟩
    exact lt_of_le_of_lt (hmono hx (hx.trans hxa) hxa) hba
  have hG_even_bd : ∀ z : ℝ, G z < max b 0 := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · exact lt_of_lt_of_le (hbd z hz) (le_max_left b 0)
    · rw [← heven z]
      exact lt_of_lt_of_le (hbd (-z) (neg_pos.mpr hz).le) (le_max_left b 0)
  set B : ℝ := max b 0
  have hB_nn : 0 ≤ B := le_max_right b 0
  set y₀ : ℝ := Real.sqrt (2 * (B + 1))
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨x, y, T, hT, hsol, hx0, hy0, hpx, _⟩ := hgc y₀ hy₀_pos.ne'
  have hU : ∀ u : ℝ, HasDerivAt (fun z ↦ 2 * G z) (-2 * (-g u)) u :=
    fun u ↦ ((hG u).const_mul 2).congr_deriv (by ring)
  have hcons : ∀ t : ℝ, y t ^ 2 / 2 + G (x t) = B + 1 := fun t ↦ by
    have hc := ODE.energy_const_of_newton hU (fun s ↦ (hsol s).1)
      (fun s ↦ ((hsol s).2.neg).congr_deriv (by ring)) 0 t
    change (-y t) ^ 2 + 2 * G (x t) = (-y 0) ^ 2 + 2 * G (x 0) at hc
    rw [hx0, hy0, hG0, neg_sq, neg_sq, Real.sq_sqrt (by linarith)] at hc
    linarith
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).1.continuousAt
  have hxT : x T = x 0 := by simpa using hpx 0
  obtain ⟨t₀, _, ht₀⟩ := exists_hasDerivAt_eq_zero hT hx_cont.continuousOn hxT.symm
    fun t _ ↦ (hsol t).1
  have hyt₀_zero : y t₀ = 0 := neg_eq_zero.mp ht₀
  have hct₀ := hcons t₀
  rw [hyt₀_zero] at hct₀
  have hlt : G (x t₀) < B := hG_even_bd (x t₀)
  linarith

end Papers.arxiv_2210_10245

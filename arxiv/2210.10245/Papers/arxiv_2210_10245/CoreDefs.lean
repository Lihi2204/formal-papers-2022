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

public import Papers.arxiv_2210_10245.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Basic Properties and Local Hamiltonian Wells for `x' = -y, y' = x + λ sin x`

Core properties, canonical Hamiltonian wells, turning points, quadrature period formulas, and
global/local potential-well lemmas for the planar potential system
$$x'(t) = -y(t), \qquad y'(t) = g_\lambda(x(t)) = x(t) + \lambda \sin(x(t))$$
with even potential energy $G_\lambda(x) = \frac{x^2}{2} + \lambda(1 - \cos x)$, building on
`Papers.arxiv_2210_10245.Defs`.

## Main declarations

* **System equivalence & even-center theory**:
  `Papers.arxiv_2210_10245.isPlanarPotentialSol_iff_secondDeriv`,
  `Papers.arxiv_2210_10245.turningPoint_spec`,
  `Papers.arxiv_2210_10245.evenCenterPeriod_eq_two_sqrt_two_mul_integral`,
  `Papers.arxiv_2210_10245.exists_periodic_orbit_of_isGlobalEvenCenter`.
* **Well & global-center properties of `(g_λ, G_λ)`**:
  `Papers.arxiv_2210_10245.isGlobalEvenCenter_potentialSystem`,
  `Papers.arxiv_2210_10245.isGlobalPotentialParam_of_mem_Icc`,
  `Papers.arxiv_2210_10245.isHamiltonianWell_potentialSystemEnergy`.
* **Local (`λ > -1`) well, turning-point, and period formulas**:
  `Papers.arxiv_2210_10245.strictMonoOn_potentialSystemEnergy_Icc_pi`,
  `Papers.arxiv_2210_10245.isHamiltonianWell_potentialSystemEnergy_of_le_pi`,
  `Papers.arxiv_2210_10245.existsUnique_turningPoint_potentialSystem_local`,
  `Papers.arxiv_2210_10245.turningPoint_potentialSystem_local_spec`,
  `Papers.arxiv_2210_10245.turningPoint_eq_of_eq_potentialSystem_local`,
  `Papers.arxiv_2210_10245.evenCenterPeriod_potentialSystem_local_eq_chiconePeriod`,
  `Papers.arxiv_2210_10245.evenCenterPeriod_potentialSystem_local_eq_integral`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\eqref{SN}` (lines 54–63): `isPlanarPotentialSol_iff_secondDeriv`.
  - Section 1 period function & critical periods (lines 65–83): `turningPoint_spec`,
    `evenCenterPeriod_eq_two_sqrt_two_mul_integral`,
    `exists_periodic_orbit_of_isGlobalEvenCenter`.
  - `\eqref{SP}` (lines 114–129): `isGlobalEvenCenter_potentialSystem`,
    `isGlobalPotentialParam_of_mem_Icc`, `isHamiltonianWell_potentialSystemEnergy`, and local
    well lemmas for `λ > -1`.

## Formalization notes

See `Papers/arxiv_2210_10245/README.md` (`## Formalization Notes`) for parameter-range
clarifications in `main.tex` (`λ = 0` isochronous case and the
exact threshold `λ_m < 4.603338849` characterized in `GlobalParamThreshold`), reflected in
`IsGlobalPotentialParam` and the local (`λ > -1`) well results below.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Section 1: Planar potential systems, turning points, and period function -/

/-- Equivalence between the first-order phase-plane system `\eqref{SN}` and the conservative
Newtonian second-order equation `x''(t) + g(x(t)) = 0` (`main.tex`, lines 54–59). -/
theorem isPlanarPotentialSol_iff_secondDeriv (g x : ℝ → ℝ) :
    IsPlanarPotentialSol g x (fun t ↦ -deriv x t) ↔
      ∀ t : ℝ, DifferentiableAt ℝ x t ∧ HasDerivAt (deriv x) (-g (x t)) t := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨hx, hy⟩ := h t
    refine ⟨hx.differentiableAt, ?_⟩
    exact (hy.neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (neg_neg (deriv x u)).symm)
  · obtain ⟨hx, hdx⟩ := h t
    have h1 : HasDerivAt x (-(-deriv x t)) t := by
      rw [neg_neg]
      exact hx.hasDerivAt
    exact ⟨h1, (hdx.neg).congr_deriv (neg_neg (g (x t)))⟩

section GlobalEvenCenter
variable {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
include hc

theorem IsGlobalEvenCenter.continuous_energy : Continuous G :=
  continuous_iff_continuousAt.mpr fun x ↦ (hc.hasDerivAt_energy x).continuousAt

theorem IsGlobalEvenCenter.strictMonoOn_energy : StrictMonoOn G (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuous_energy.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx
    rw [(hc.hasDerivAt_energy x).deriv]
    exact hc.force_pos x hx

theorem IsGlobalEvenCenter.energy_pos_of_ne {x : ℝ} (hx : x ≠ 0) : 0 < G x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [← hc.even_energy x, ← hc.energy_zero]
    exact hc.strictMonoOn_energy le_rfl (neg_pos.mpr hlt).le (neg_pos.mpr hlt)
  · rw [← hc.energy_zero]
    exact hc.strictMonoOn_energy le_rfl hgt.le hgt

theorem IsGlobalEvenCenter.odd_force (x : ℝ) : g (-x) = -g x := by
  have h1 : HasDerivAt (fun u ↦ G (-u)) (-g (-x)) x :=
    ((hc.hasDerivAt_energy (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  rw [show (fun u ↦ G (-u)) = G from funext hc.even_energy] at h1
  linarith [h1.unique (hc.hasDerivAt_energy x)]

theorem IsGlobalEvenCenter.existsUnique_turningPoint {h : ℝ} (hh : 0 < h) :
    ∃! x : ℝ, 0 < x ∧ G x = h := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hc.tendsto_energy_atTop.eventually_gt_atTop h)
  let b := max R 1
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hGb : h < G b := hR b (le_max_left R 1)
  have hmem : h ∈ Icc (G 0) (G b) := ⟨by linarith [hc.energy_zero], hGb.le⟩
  obtain ⟨x, hxIcc, hGx⟩ := intermediate_value_Icc hb0.le hc.continuous_energy.continuousOn hmem
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hc.energy_zero] at hGx; linarith
  have hxpos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hx0)
  exact ⟨x, ⟨hxpos, hGx⟩, fun y ⟨hypos, hGy⟩ ↦
    hc.strictMonoOn_energy.injOn hypos.le hxpos.le (hGy.trans hGx.symm)⟩

end GlobalEvenCenter

theorem turningPoint_spec {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) {h : ℝ} (hh : 0 < h) :
    0 < turningPoint G h ∧ G (turningPoint G h) = h := by
  have hex : ∃ x : ℝ, 0 < x ∧ G x = h :=
    let ⟨x, hx, _⟩ := hc.existsUnique_turningPoint hh; ⟨x, hx⟩
  classical
  rw [turningPoint_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

theorem turningPoint_pos {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) {h : ℝ} (hh : 0 < h) :
    0 < turningPoint G h := (turningPoint_spec hc hh).1

theorem energy_turningPoint {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) {h : ℝ} (hh : 0 < h) :
    G (turningPoint G h) = h := (turningPoint_spec hc hh).2

theorem turningPoint_eq_of_eq {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) {x : ℝ} (hx : 0 < x) :
    turningPoint G (G x) = x := by
  have hh : 0 < G x := hc.energy_pos_of_ne hx.ne'
  exact (hc.existsUnique_turningPoint hh).unique (turningPoint_spec hc hh) ⟨hx, rfl⟩

theorem strictMonoOn_turningPoint {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) :
    StrictMonoOn (turningPoint G) (Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have h1 := turningPoint_spec hc hh₁
  have h2 := turningPoint_spec hc hh₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · linarith [h1.2, h2.2, congrArg G heq]
  · have := hc.strictMonoOn_energy h2.1.le h1.1.le hlt'
    linarith [h1.2, h2.2]

private lemma evenCenterPeriod_eq_integral_of_spec {g G : ℝ → ℝ} {h : ℝ}
    (hGeven : ∀ x : ℝ, G (-x) = G x)
    (hGderiv : ∀ x : ℝ, HasDerivAt G (g x) x)
    (ha : 0 < turningPoint G h)
    (hGa : G (turningPoint G h) = h)
    (hga : 0 < g (turningPoint G h))
    (hlt : ∀ x ∈ Ico (0 : ℝ) (turningPoint G h), G x < h) :
    evenCenterPeriod G h =
      2 * Real.sqrt 2 * ∫ x in (0 : ℝ)..turningPoint G h, (Real.sqrt (h - G x))⁻¹ := by
  set a := turningPoint G h
  have hint : IntervalIntegrable (fun u ↦ (Real.sqrt (2 * h - 2 * G u))⁻¹) volume 0 a :=
    ODE.intervalIntegrable_inv_sqrt_right_turning
      (Q := fun x ↦ -g x) (U := fun x ↦ 2 * G x) (E := 2 * h) ha
      (fun x ↦ ((hGderiv x).const_mul 2).congr_deriv (by ring))
      (fun x hx ↦ by linarith [hlt x hx]) (by linarith) (by linarith)
  rw [evenCenterPeriod_apply, ODE.hamiltonianPeriod_eq_two_mul_quadratureTime,
    ODE.quadratureTime_even_symm (fun x ↦ by simp [hGeven x]) hint, ODE.quadratureTime_def]
  have hcongr : (∫ u in (0 : ℝ)..a, (Real.sqrt (2 * h - 2 * G u))⁻¹) =
      (Real.sqrt 2)⁻¹ * ∫ x in (0 : ℝ)..a, (Real.sqrt (h - G x))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show 2 * h - 2 * G x = 2 * (h - G x) by ring, Real.sqrt_mul two_pos.le, mul_inv]
  rw [hcongr, ← mul_assoc, ← mul_assoc]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  congr 1
  field_simp [h2ne]
  linarith

/-- Half-interval quadrature representation `T(h) = 2 * √2 * ∫ x in 0..x_h, (√(h - G(x)))⁻¹`
(`main.tex`, equations `\eqref{GJTHK}`–`\eqref{GJTHKB}`). -/
theorem evenCenterPeriod_eq_two_sqrt_two_mul_integral {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) {h : ℝ} (hh : 0 < h) :
    evenCenterPeriod G h =
      2 * Real.sqrt 2 * ∫ x in (0 : ℝ)..turningPoint G h, (Real.sqrt (h - G x))⁻¹ := by
  have ha := turningPoint_pos hc hh
  have hGa := energy_turningPoint hc hh
  exact evenCenterPeriod_eq_integral_of_spec hc.even_energy hc.hasDerivAt_energy ha hGa
    (hc.force_pos _ ha) fun x hx ↦ by
      rw [← hGa]
      exact hc.strictMonoOn_energy hx.1 ha.le hx.2

/-- Every energy level `h > 0` of an even global-center potential `G` (`G' = g`, `g` continuous)
carries a non-constant periodic solution of `x' = -y, y' = g(x)` with energy `y^2 / 2 + G(x) = h`
and minimal period `evenCenterPeriod G h`. -/
theorem exists_periodic_orbit_of_isGlobalEvenCenter {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g) {h : ℝ} (hh : 0 < h) :
    ∃ x y : ℝ → ℝ, IsPlanarPotentialSol g x y ∧
      (∀ t : ℝ, y t ^ 2 / 2 + G (x t) = h) ∧
      Function.Periodic x (evenCenterPeriod G h) ∧
      Function.Periodic y (evenCenterPeriod G h) ∧
      (∀ T' : ℝ, 0 < T' → Function.Periodic x T' → Function.Periodic y T' →
        evenCenterPeriod G h ≤ T') ∧
      ¬ (∀ t : ℝ, x t = x 0 ∧ y t = y 0) := by
  set a := turningPoint G h
  have ha : 0 < a := turningPoint_pos hc hh
  have hGa : G a = h := energy_turningPoint hc hh
  have hU : ∀ u : ℝ, HasDerivAt (fun z ↦ 2 * G z) (-2 * (-g u)) u :=
    fun u ↦ ((hc.hasDerivAt_energy u).const_mul 2).congr_deriv (by ring)
  have hUcont : Continuous (fun z ↦ 2 * G z) := continuous_const.mul hc.continuous_energy
  have hUeven : ∀ u : ℝ, 2 * G (-u) = 2 * G u := fun u ↦ by simp [hc.even_energy u]
  have hU0 : 2 * G 0 = 0 := by simp [hc.energy_zero]
  have hE : 0 < 2 * h := by linarith
  have hlt : ∀ u ∈ Ico (0 : ℝ) a, 2 * G u < 2 * h := fun u hu ↦ by
    have := hc.strictMonoOn_energy hu.1 ha.le hu.2; linarith
  have haE : 2 * G a = 2 * h := by linarith
  have hQa : -g a < 0 := neg_lt_zero.mpr (hc.force_pos a ha)
  have hint0 := ODE.intervalIntegrable_inv_sqrt_right_turning
    (Q := fun z ↦ -g z) (U := fun u ↦ 2 * G u) (E := 2 * h) ha hU hlt haE hQa
  set x := ODE.symmPeriodicSol (fun u ↦ 2 * G u) (2 * h) a
  set v := ODE.symmPeriodicSolDeriv (fun u ↦ 2 * G u) (2 * h) a
  have hper_eq : 4 * ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a = evenCenterPeriod G h := by
    rw [evenCenterPeriod_apply, ODE.hamiltonianPeriod_eq_two_mul_quadratureTime,
      ODE.quadratureTime_even_symm hUeven hint0]; ring
  have hode := ODE.symmPeriodicSol_hasDerivAt ha hU hUeven hlt haE hQa hg_cont.neg
  refine ⟨x, fun t ↦ -v t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨h1, h2⟩ := hode t
    exact ⟨h1.congr_deriv (by ring), (h2.neg).congr_deriv (by ring)⟩
  · intro t
    have hcons := ODE.energy_const_of_newton hU (fun s ↦ (hode s).1) (fun s ↦ (hode s).2) 0 t
    change v t ^ 2 + 2 * G (x t) = v 0 ^ 2 + 2 * G (x 0) at hcons
    have hx0 : x 0 = 0 := ODE.symmPeriodicSol_zero ha hUcont hUeven hlt hint0
    have hv0 : v 0 = Real.sqrt (2 * h - 2 * G 0) :=
      ODE.symmPeriodicSolDeriv_zero ha hUcont hUeven hlt hint0
    have hv0sq : v 0 ^ 2 = 2 * h := by rw [hv0, hU0, sub_zero, Real.sq_sqrt hE.le]
    have hneg_sq : (-v t) ^ 2 = v t ^ 2 := neg_sq (v t)
    dsimp only
    rw [hx0, hc.energy_zero, mul_zero, add_zero, hv0sq] at hcons
    linarith [hcons, hneg_sq]
  · rw [← hper_eq]
    exact ODE.symmPeriodicSol_periodic ha hUcont hUeven hlt hint0
  · rw [← hper_eq]
    intro t
    have h1 := hode (t + 4 * ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a)
    have h2 := hode t
    have hperx : (fun s ↦ x (s + 4 * ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a)) = x :=
      funext (ODE.symmPeriodicSol_periodic ha hUcont hUeven hlt hint0)
    have h1' := h1.1.comp t
      ((hasDerivAt_id t).add_const (4 * ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a))
    change HasDerivAt (fun s ↦ x (s + 4 * ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a))
      (v (t + 4 * ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a) * 1) t at h1'
    rw [hperx, mul_one] at h1'
    have hveq := h1'.unique h2.1
    dsimp only
    rw [hveq]
  · intro T' hT' hpx _
    rw [← hper_eq]
    exact (ODE.symmPeriodicSol_least_period ha hUcont hUeven hlt hint0 hT' hpx).1
  · intro hconst
    have hquad := ODE.quadratureTime_pos ha hUcont hint0 fun u hu ↦ hlt u ⟨hu.1.le, hu.2⟩
    have h0 := (ODE.symmPeriodicSol_eq_zero_iff ha hUcont hUeven hlt hint0 0).mpr ⟨0, by simp⟩
    have h1 := ODE.symmPeriodicSol_eq_zero_iff ha hUcont hUeven hlt hint0
      (ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a)
    have hxt : x (ODE.quadratureTime (fun u ↦ 2 * G u) (2 * h) 0 a) = x 0 := (hconst _).1
    dsimp only [x] at hxt
    rw [hxt, h0] at h1
    rcases h1.mp rfl with ⟨k, hk⟩
    have h2 : (2 * (k : ℝ)) = 1 := mul_right_cancel₀ hquad.ne' (by linarith)
    have h2' : (2 * k : ℤ) = 1 := by exact_mod_cast h2
    omega

/-! ### Section 2: Critical periods and local extrema -/

theorem IsStrictLocalMinPeriod.isLocalMin {T : ℝ → ℝ} {h : ℝ}
    (hmin : IsStrictLocalMinPeriod T h) : IsLocalMin T h := by
  rw [IsLocalMin, IsMinFilter, ← nhdsWithin_univ, ← compl_union_self {h}, nhdsWithin_union,
    eventually_sup]
  refine ⟨hmin.2.mono fun _ hlt ↦ hlt.le, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with E (hE : E = h); simp [hE]

theorem IsStrictLocalMaxPeriod.isLocalMax {T : ℝ → ℝ} {h : ℝ}
    (hmax : IsStrictLocalMaxPeriod T h) : IsLocalMax T h := by
  rw [IsLocalMax, IsMaxFilter, ← nhdsWithin_univ, ← compl_union_self {h}, nhdsWithin_union,
    eventually_sup]
  refine ⟨hmax.2.mono fun _ hlt ↦ hlt.le, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with E (hE : E = h); simp [hE]

/-! ### Section 3: Derivatives, global wells, and local (`λ > -1`) wells for `g_λ` -/

/-- First derivative `g_λ'(x) = 1 + λ cos x`. -/
theorem hasDerivAt_potentialSystemForce (lam x : ℝ) :
    HasDerivAt (potentialSystemForce lam) (1 + lam * Real.cos x) x :=
  (hasDerivAt_id x).fun_add ((Real.hasDerivAt_sin x).const_mul lam)

/-- Second derivative `g_λ''(x) = -λ sin x`. -/
theorem hasDerivAt_deriv_potentialSystemForce (lam x : ℝ) :
    HasDerivAt (fun u ↦ 1 + lam * Real.cos u) (-lam * Real.sin x) x := by
  have h := ((Real.hasDerivAt_cos x).const_mul lam).const_add (1 : ℝ)
  exact h.congr_deriv (by ring)

/-- Third derivative `g_λ'''(x) = -λ cos x`. -/
theorem hasDerivAt_secondDeriv_potentialSystemForce (lam x : ℝ) :
    HasDerivAt (fun u ↦ -lam * Real.sin u) (-lam * Real.cos x) x := by
  have h := (Real.hasDerivAt_sin x).const_mul (-lam)
  exact h.congr_deriv (by ring)

/-- Potential derivative `G_λ'(x) = g_λ(x)`. -/
theorem hasDerivAt_potentialSystemEnergy (lam x : ℝ) :
    HasDerivAt (potentialSystemEnergy lam) (potentialSystemForce lam x) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x :=
    (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun u ↦ lam * (1 - Real.cos u)) (lam * Real.sin x) x :=
    (((Real.hasDerivAt_cos x).const_sub (1 : ℝ)).const_mul lam).congr_deriv (by ring)
  exact h1.fun_add h2

theorem IsGlobalPotentialParam.neg_one_le {lam : ℝ} (hlam : IsGlobalPotentialParam lam) :
    -1 ≤ lam := by
  by_contra hlt; push Not at hlt
  have h1 : HasDerivAt (potentialSystemForce lam) (1 + lam) 0 := by
    simpa only [Real.cos_zero, mul_one] using hasDerivAt_potentialSystemForce lam 0
  have hneg : 1 + lam < 0 := by linarith
  have hev := (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp h1)).2 0 hneg
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨δ, hδ, hclose⟩
  have hpos := hlam (δ / 2) (half_pos hδ)
  have hsl := hclose (y := δ / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    (half_pos hδ).ne'
  rw [slope_def_field, show potentialSystemForce lam 0 = 0 by simp, sub_zero, sub_zero,
    div_neg_iff] at hsl
  rcases hsl with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith [half_pos hδ]

/-- Every `λ ∈ [-1, 1]` lies in `IsGlobalPotentialParam`. -/
theorem isGlobalPotentialParam_of_mem_Icc {lam : ℝ} (hlam : lam ∈ Icc (-1 : ℝ) 1) :
    IsGlobalPotentialParam lam := by
  intro x hx
  rw [potentialSystemForce_apply]
  have hsin_lt : |Real.sin x| < x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.le
        (hx1.trans (by linarith [Real.two_le_pi])))]
      exact Real.sin_lt hx
    · exact (Real.abs_sin_le_one x).trans_lt hx1
  have habs : |lam * Real.sin x| ≤ |Real.sin x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hlam.1, hlam.2⟩)
  linarith [(abs_lt.mp (habs.trans_lt hsin_lt)).1]

/-- `(g_λ, G_λ)` is a global even center for every `λ ∈ IsGlobalPotentialParam` (in particular
for all `λ ∈ [-1, 1]`). -/
theorem isGlobalEvenCenter_potentialSystem {lam : ℝ} (hlam : IsGlobalPotentialParam lam) :
    IsGlobalEvenCenter (potentialSystemForce lam) (potentialSystemEnergy lam) where
  even_energy x := by simp [potentialSystemEnergy_apply]
  energy_zero := by simp [potentialSystemEnergy_apply]
  hasDerivAt_energy := hasDerivAt_potentialSystemEnergy lam
  force_pos := hlam
  tendsto_energy_atTop := by
    have hlow : ∀ x : ℝ, 4 ≤ x → x ^ 2 / 2 - 2 * |lam| ≤ potentialSystemEnergy lam x := fun x _ ↦ by
      rw [potentialSystemEnergy_apply]
      have h1 : 1 - Real.cos x ≤ 2 := by linarith [Real.neg_one_le_cos x]
      have h2 : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
      have h3 : -|lam| * (1 - Real.cos x) ≤ lam * (1 - Real.cos x) :=
        mul_le_mul_of_nonneg_right (neg_abs_le lam) h2
      have h4 : -2 * |lam| ≤ -|lam| * (1 - Real.cos x) := by nlinarith [abs_nonneg lam]
      linarith
    have ht : Tendsto (fun x : ℝ ↦ x ^ 2 / 2 - 2 * |lam|) atTop atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.atTop_div_const zero_lt_two
          (tendsto_pow_atTop (by decide : 2 ≠ 0)))
        tendsto_const_nhds
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop 4 |>.mono hlow) ht

/-- For `λ > -1` in `IsGlobalPotentialParam`, `G_λ` satisfies `ODE.IsHamiltonianWell` on `(-R, R)`
for every `R > 0`. -/
theorem isHamiltonianWell_potentialSystemEnergy {lam R : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hlam1 : -1 < lam) (hR : 0 < R) :
    ODE.IsHamiltonianWell (potentialSystemEnergy lam) (potentialSystemForce lam)
      (fun x ↦ 1 + lam * Real.cos x) (fun x ↦ -lam * Real.sin x)
      (-R) R 0 (potentialSystemEnergy lam R) := by
  have hc := isGlobalEvenCenter_potentialSystem hlam
  refine ⟨neg_lt_zero.mpr hR, hR, hc.energy_pos_of_ne hR.ne', hc.energy_zero,
    by simp [potentialSystemForce_apply], by simp; linarith,
    fun v _ ↦ hasDerivAt_potentialSystemEnergy lam v,
    fun v _ ↦ hasDerivAt_potentialSystemForce lam v,
    fun v _ ↦ hasDerivAt_deriv_potentialSystemForce lam v,
    (continuous_const.mul Real.continuous_sin).continuousOn,
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun E hE ↦ ?_, fun E hE ↦ ?_⟩
  · have hpos := hlam (-v) (neg_pos.mpr hv.2)
    have hodd := hc.odd_force (-v)
    rw [neg_neg] at hodd
    linarith
  · exact hlam v hv.1
  · refine ⟨-turningPoint (potentialSystemEnergy lam) E, ?_, ?_⟩
    · have htp := turningPoint_spec hc hE.1
      have hlt_R : turningPoint (potentialSystemEnergy lam) E < R := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt'
        · linarith [htp.2, hE.2, congrArg (potentialSystemEnergy lam) heq]
        · have := hc.strictMonoOn_energy hR.le htp.1.le hlt'
          linarith [htp.2, hE.2]
      exact ⟨by linarith, neg_lt_zero.mpr htp.1⟩
    · rw [hc.even_energy, energy_turningPoint hc hE.1]
  · refine ⟨turningPoint (potentialSystemEnergy lam) E, ?_, energy_turningPoint hc hE.1⟩
    have htp := turningPoint_spec hc hE.1
    have hlt_R : turningPoint (potentialSystemEnergy lam) E < R := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt'
      · linarith [htp.2, hE.2, congrArg (potentialSystemEnergy lam) heq]
      · have := hc.strictMonoOn_energy hR.le htp.1.le hlt'
        linarith [htp.2, hE.2]
    exact ⟨htp.1, hlt_R⟩

private lemma potentialSystemForce_pos_Ioc_pi {lam x : ℝ} (hlam1 : -1 < lam)
    (hx0 : 0 < x) (hxpi : x ≤ Real.pi) : 0 < potentialSystemForce lam x := by
  rcases le_or_gt lam 1 with hle | hgt
  · exact isGlobalPotentialParam_of_mem_Icc ⟨hlam1.le, hle⟩ x hx0
  · rw [potentialSystemForce_apply]
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le hxpi
    nlinarith

/-- For every `λ > -1`, `G_λ` is strictly increasing on `[0, π]`. -/
theorem strictMonoOn_potentialSystemEnergy_Icc_pi {lam : ℝ} (hlam1 : -1 < lam) :
    StrictMonoOn (potentialSystemEnergy lam) (Icc 0 Real.pi) := by
  have hcont : Continuous (potentialSystemEnergy lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialSystemEnergy lam x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_potentialSystemEnergy lam x).deriv]
  exact potentialSystemForce_pos_Ioc_pi hlam1 hx.1 hx.2.le

/-- For every `λ > -1` and `0 < R ≤ π`, `G_λ` satisfies `ODE.IsHamiltonianWell` on `(-R, R)`
without requiring `IsGlobalPotentialParam lam`. -/
theorem isHamiltonianWell_potentialSystemEnergy_of_le_pi {lam R : ℝ}
    (hlam1 : -1 < lam) (hR0 : 0 < R) (hRpi : R ≤ Real.pi) :
    ODE.IsHamiltonianWell (potentialSystemEnergy lam) (potentialSystemForce lam)
      (fun x ↦ 1 + lam * Real.cos x) (fun x ↦ -lam * Real.sin x)
      (-R) R 0 (potentialSystemEnergy lam R) := by
  have hGcont : Continuous (potentialSystemEnergy lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialSystemEnergy lam x).continuousAt
  have hGR : 0 < potentialSystemEnergy lam R := by
    rw [show (0 : ℝ) = potentialSystemEnergy lam 0 by simp]
    exact strictMonoOn_potentialSystemEnergy_Icc_pi hlam1
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hR0.le, hRpi⟩ hR0
  have hright : ∀ E ∈ Ioo 0 (potentialSystemEnergy lam R),
      ∃ z ∈ Ioo 0 R, potentialSystemEnergy lam z = E := fun E hE ↦
    intermediate_value_Ioo hR0.le hGcont.continuousOn
      (by simpa [potentialSystemEnergy_apply] using hE)
  refine ⟨neg_lt_zero.mpr hR0, hR0, hGR, by simp, by simp, by simp; linarith,
    fun v _ ↦ hasDerivAt_potentialSystemEnergy lam v,
    fun v _ ↦ hasDerivAt_potentialSystemForce lam v,
    fun v _ ↦ hasDerivAt_deriv_potentialSystemForce lam v,
    (continuous_const.mul Real.continuous_sin).continuousOn,
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun E hE ↦ ?_, hright⟩
  · have hpos := potentialSystemForce_pos_Ioc_pi hlam1 (neg_pos.mpr hv.2)
      (by linarith [hv.1, hRpi])
    rw [potentialSystemForce_apply, Real.sin_neg] at hpos
    rw [potentialSystemForce_apply]
    linarith
  · exact potentialSystemForce_pos_Ioc_pi hlam1 hv.1 (hv.2.le.trans hRpi)
  · obtain ⟨z, hz, hGz⟩ := hright E hE
    refine ⟨-z, ⟨by linarith [hz.2], neg_lt_zero.mpr hz.1⟩, ?_⟩
    simpa [potentialSystemEnergy_apply] using hGz

/-- Unique positive turning point for `G_λ(x) = h` for every `λ > -1` and sufficiently small
positive energy `0 < h < min (1 / 2) (G_λ 1)`. -/
theorem existsUnique_turningPoint_potentialSystem_local {lam h : ℝ}
    (hlam1 : -1 < lam) (hh0 : 0 < h) (hh_lt : h < min (1 / 2) (potentialSystemEnergy lam 1)) :
    ∃! x : ℝ, 0 < x ∧ potentialSystemEnergy lam x = h := by
  rcases le_or_gt lam 1 with hlam_le | hlam_gt
  · exact (isGlobalEvenCenter_potentialSystem
      (isGlobalPotentialParam_of_mem_Icc ⟨hlam1.le, hlam_le⟩)).existsUnique_turningPoint hh0
  · have hGcont : Continuous (potentialSystemEnergy lam) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialSystemEnergy lam x).continuousAt
    have hh_lt1 : h < potentialSystemEnergy lam 1 := hh_lt.trans_le (min_le_right _ _)
    have hh_lt_half : h < 1 / 2 := hh_lt.trans_le (min_le_left _ _)
    obtain ⟨x, hxIoo, hGx⟩ := intermediate_value_Ioo zero_le_one hGcont.continuousOn
      (by rw [show potentialSystemEnergy lam 0 = 0 by simp]; exact ⟨hh0, hh_lt1⟩)
    refine ⟨x, ⟨hxIoo.1, hGx⟩, fun y ⟨hy0, hGy⟩ ↦ ?_⟩
    have hy_sq : y ^ 2 / 2 ≤ potentialSystemEnergy lam y := by
      rw [potentialSystemEnergy_apply]
      have h1 : 0 ≤ lam * (1 - Real.cos y) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one y))
      linarith
    have hy1 : y < 1 := by
      by_contra hge; push Not at hge
      have hsq : 1 ≤ y ^ 2 := by nlinarith
      linarith
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact (strictMonoOn_potentialSystemEnergy_Icc_pi hlam1).injOn
      ⟨hy0.le, hy1.le.trans hpi⟩ ⟨hxIoo.1.le, hxIoo.2.le.trans hpi⟩ (hGy.trans hGx.symm)

/-- Local turning-point specification: `0 < x_h < 1` and `G_λ(x_h) = h` for all `λ > -1` and
`0 < h < min (1 / 2) (G_λ 1)`. -/
theorem turningPoint_potentialSystem_local_spec {lam h : ℝ}
    (hlam1 : -1 < lam) (hh0 : 0 < h) (hh_lt : h < min (1 / 2) (potentialSystemEnergy lam 1)) :
    0 < turningPoint (potentialSystemEnergy lam) h ∧
      turningPoint (potentialSystemEnergy lam) h < 1 ∧
      potentialSystemEnergy lam (turningPoint (potentialSystemEnergy lam) h) = h := by
  have hGcont : Continuous (potentialSystemEnergy lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialSystemEnergy lam x).continuousAt
  have hh_lt1 : h < potentialSystemEnergy lam 1 := hh_lt.trans_le (min_le_right _ _)
  obtain ⟨x₀, hx₀, hGx₀⟩ := intermediate_value_Ioo zero_le_one hGcont.continuousOn
    (by rw [show potentialSystemEnergy lam 0 = 0 by simp]; exact ⟨hh0, hh_lt1⟩)
  have hu := existsUnique_turningPoint_potentialSystem_local hlam1 hh0 hh_lt
  have hex : ∃ x : ℝ, 0 < x ∧ potentialSystemEnergy lam x = h := ⟨x₀, hx₀.1, hGx₀⟩
  have hspec : 0 < turningPoint (potentialSystemEnergy lam) h ∧
      potentialSystemEnergy lam (turningPoint (potentialSystemEnergy lam) h) = h := by
    classical
    rw [turningPoint_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hxeq : turningPoint (potentialSystemEnergy lam) h = x₀ :=
    hu.unique hspec ⟨hx₀.1, hGx₀⟩
  exact ⟨hspec.1, hxeq ▸ hx₀.2, hspec.2⟩

/-- Inversion identity `turningPoint (G_λ) (G_λ x) = x` on `x ∈ (0, 1)` when `λ > -1` and
`G_λ(x) < min (1 / 2) (G_λ 1)`. -/
theorem turningPoint_eq_of_eq_potentialSystem_local {lam x : ℝ}
    (hlam1 : -1 < lam) (hx0 : 0 < x) (hx1 : x < 1)
    (hGx : potentialSystemEnergy lam x < min (1 / 2) (potentialSystemEnergy lam 1)) :
    turningPoint (potentialSystemEnergy lam) (potentialSystemEnergy lam x) = x := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hh0 : 0 < potentialSystemEnergy lam x := by
    rw [show (0 : ℝ) = potentialSystemEnergy lam 0 by simp]
    exact strictMonoOn_potentialSystemEnergy_Icc_pi hlam1
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, hx1.le.trans hpi⟩ hx0
  have hu := existsUnique_turningPoint_potentialSystem_local hlam1 hh0 hGx
  have htp := turningPoint_potentialSystem_local_spec hlam1 hh0 hGx
  exact hu.unique ⟨htp.1, htp.2.2⟩ ⟨hx0, rfl⟩

/-- Bridge between `evenCenterPeriod` and `ODE.hamiltonianPeriod` using the `(-1, 1)` Chicone
inverse for all `λ > -1` and `0 < h < min (1 / 2) (G_λ 1)`. -/
theorem evenCenterPeriod_potentialSystem_local_eq_chiconePeriod {lam h : ℝ}
    (hlam1 : -1 < lam) (hh0 : 0 < h) (hh_lt : h < min (1 / 2) (potentialSystemEnergy lam 1)) :
    evenCenterPeriod (potentialSystemEnergy lam) h =
      ODE.hamiltonianPeriod (potentialSystemEnergy lam) h
        (ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (-Real.sqrt h))
        (ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (Real.sqrt h)) := by
  have hw := isHamiltonianWell_potentialSystemEnergy_of_le_pi hlam1 zero_lt_one
    (by linarith [Real.two_le_pi])
  obtain ⟨hx0, hx1, hGx⟩ := turningPoint_potentialSystem_local_spec hlam1 hh0 hh_lt
  set x := turningPoint (potentialSystemEnergy lam) h
  have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
  have hsqrt_lt : Real.sqrt h < Real.sqrt (potentialSystemEnergy lam 1) :=
    Real.sqrt_lt_sqrt hh0.le (hh_lt.trans_le (min_le_right _ _))
  have hinv_pos : ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (Real.sqrt h) = x := by
    refine ODE.chiconeInv_eq_of_coord_eq hw ⟨by linarith, hsqrt_lt⟩ ⟨by linarith, hx1⟩ ?_
    simp only [ODE.chiconeCoord_apply, hx0.not_gt, ↓reduceIte, hGx]
  have hinv_neg : ODE.chiconeInv (potentialSystemEnergy lam) (-1) 1 0 (-Real.sqrt h) = -x := by
    refine ODE.chiconeInv_eq_of_coord_eq hw ⟨neg_lt_neg hsqrt_lt, by linarith⟩
      ⟨by linarith, by linarith⟩ ?_
    simp only [ODE.chiconeCoord_apply, neg_lt_zero.mpr hx0, ↓reduceIte]
    have hGeven : potentialSystemEnergy lam (-x) = potentialSystemEnergy lam x := by
      simp [potentialSystemEnergy_apply]
    rw [hGeven, hGx]
  rw [evenCenterPeriod_apply, hinv_pos, hinv_neg]

/-- Half-interval quadrature representation of `evenCenterPeriod` for `G_λ` across all
`λ > -1` and `0 < h < min (1 / 2) (G_λ 1)`. -/
theorem evenCenterPeriod_potentialSystem_local_eq_integral {lam h : ℝ}
    (hlam1 : -1 < lam) (hh0 : 0 < h) (hh_lt : h < min (1 / 2) (potentialSystemEnergy lam 1)) :
    evenCenterPeriod (potentialSystemEnergy lam) h =
      2 * Real.sqrt 2 * ∫ x in (0 : ℝ)..turningPoint (potentialSystemEnergy lam) h,
        (Real.sqrt (h - potentialSystemEnergy lam x))⁻¹ := by
  obtain ⟨ha, ha1, hGa⟩ := turningPoint_potentialSystem_local_spec hlam1 hh0 hh_lt
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  refine evenCenterPeriod_eq_integral_of_spec
    (fun x ↦ by simp [potentialSystemEnergy_apply])
    (hasDerivAt_potentialSystemEnergy lam) ha hGa
    (potentialSystemForce_pos_Ioc_pi hlam1 ha (ha1.le.trans hpi))
    fun x hx ↦ ?_
  rw [← hGa]
  exact strictMonoOn_potentialSystemEnergy_Icc_pi hlam1
    ⟨hx.1, hx.2.le.trans (ha1.le.trans hpi)⟩ ⟨ha.le, ha1.le.trans hpi⟩ hx.2

end Papers.arxiv_2210_10245

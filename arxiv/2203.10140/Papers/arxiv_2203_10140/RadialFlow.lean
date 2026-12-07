module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Ibragimov, Ernest Zakirov, Ilya
   Indrupskiy, Daniil Anikeev, "Fundamentals in Peaceman Model for Well-Block radius For
   Non-Linear Flows Near Well", arXiv:2203.10140v1, https://arxiv.org/abs/2203.10140v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Green.HarmonicIdentities
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Flux
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient

/-!
# Continuous Planar Radial Darcy and Forchheimer Flows on Annuli

This module formalizes the continuous radial ODEs, 2D planar harmonic annular boundary-value
problems, flux conservation identities, well connection transmissibility / productivity indices,
and two-term Forchheimer radial solutions from Ibragimov, Zakirov, Indrupskiy, and Anikeev,
*Fundamentals in Peaceman Model for Well-Block radius For Non-Linear Flows Near Well*
(`arXiv:2203.10140v1`), under standard Lean axioms.

## Main declarations

- **Annuli**: `planarAnnulus`, `mem_planarAnnulus`, `isOpen_planarAnnulus`,
  `isBounded_planarAnnulus`, `closure_planarAnnulus`, `frontier_planarAnnulus`.
- **1D & 2D radial Darcy flow**: `darcyRadialPressure`, `planarRadialDarcyPressure`,
  `hasDerivAt_darcyRadialPressure`, `darcy_radial_ode_solution`, `darcy_radial_ode_unique`,
  `darcy_pressure_drop`, `planarRadialDarcyPressure_harmonicOnNhd`,
  `planarRadialDarcyPressure_flux_circleMap`, `integral_normalDerivFlux_radial`,
  `darcy_radial_flux_integral`.
- **Annular BVP & uniqueness**: `planarAnnulus_dirichlet_unique`,
  `planarAnnulus_const_boundary_eq_radial`, `integral_normalDerivFlux_circleMap_eq_of_harmonicOn`,
  `planarAnnulus_flux_conserved`, `bvp_annulus_darcy_solution`,
  `bvp_annulus_darcy_solution_of_interior_flux`, `planarAnnulus_dirichlet_flux_unique`.
- **Well index & capacity**: `wellIndex`, `productivityIndex`, `radialDarcyWellIndex`,
  `annularCapacity`, `wellIndex_planarRadialDarcyPressure`,
  `dirichletEnergy_planarRadialDarcyPressure`, `annularCapacity_eq_dirichletEnergy`.
- **Forchheimer radial ODE**: `forchheimerRadialPressure`, `forchheimerRadialPressureSigned`,
  `hasDerivAt_forchheimerRadialPressure`, `forchheimerRadialPressure_deriv`,
  `forchheimerRadialPressure_drop`, `forchheimer_radial_ode_solution`,
  `forchheimer_radial_ode_unique`, `forchheimer_pressure_drop_eq`.

## Source correspondence (`AAPeaceman_Find_Arch.tex`)

- Section 3 (Eqs. (3.1)–(3.5)): `wellIndex`, `productivityIndex`,
  `flowRate_eq_wellIndex_mul_div`, `radialDarcyWellIndex`, `wellIndex_planarRadialDarcyPressure`.
- Section 5.1 (Eqs. (5.1)–(5.4)): `darcyRadialPressure`, `darcy_pressure_drop`.
- Section 5.3 (Eqs. (5.17)–(5.18), (5.26), (5.29)–(5.30), Definition 2): `planarAnnulus`,
  `planarRadialDarcyPressure`, `darcy_radial_ode_solution`, `darcy_radial_ode_unique`,
  `bvp_annulus_darcy_solution`, `planarAnnulus_dirichlet_flux_unique`,
  `annularCapacity_eq_dirichletEnergy`.
- Section 5.4 (Eqs. (5.41)–(5.45)), Section 5.5 (Eqs. (5.47)–(5.48)), and Section 6.1 (Eq. (6.1)):
  `forchheimerRadialPressure`, `forchheimerRadialPressureSigned`,
  `hasDerivAt_forchheimerRadialPressure`, `forchheimerRadialPressure_drop`,
  `forchheimer_radial_ode_solution`, `forchheimer_radial_ode_unique`,
  `forchheimer_pressure_drop_eq`.

## Formalization Notes

See `README.md#formalization-notes` for sign and exponent discrepancies in the source text;
this module formalizes the mathematically consistent inward-flow Darcy and quadratic-in-rate
Forchheimer radial laws.
-/

public section

noncomputable section

open Complex InnerProductSpace Laplacian MeasureTheory Metric Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2203_10140

private lemma neg_I_mul_deriv_circleMap (r t : ℝ) :
    -Complex.I * deriv (circleMap 0 r) t = circleMap 0 r t := by
  rw [deriv_circleMap, show -Complex.I * (circleMap 0 r t * Complex.I) =
    -(Complex.I * Complex.I) * circleMap 0 r t by ring, Complex.I_mul_I, neg_neg, one_mul]

private lemma log_div_ne_zero_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : Real.log (b / a) ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (div_pos (lt_trans ha hab) ha)
    (by rw [ne_eq, div_eq_one_iff_eq ha.ne']; exact hab.ne')

private lemma eqOn_Ioi_of_hasDerivAt {p g f : ℝ → ℝ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hp : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt p (f r) r)
    (hg : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g (f r) r) (hanchor : p R₁ = g R₁) :
    ∀ r ∈ Ioi (0 : ℝ), p r = g r :=
  isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
    (fun r hr ↦ (hp r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hg r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by rw [(hp r hr).deriv, (hg r hr).deriv]) hR₁ hanchor

private lemma annulusCycle_normalDerivFlux_eq (v u : ℂ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∑ γ ∈ FreeAbelianGroup.support (PaperLib.Green.annulusCycle 0 a b ha hb),
      (FreeAbelianGroup.coeff γ (PaperLib.Green.annulusCycle 0 a b ha hb) : ℝ) *
        ∫ t in γ.a..γ.b, PaperLib.Green.normalDerivFlux v u γ t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux v u (circleMap 0 b) t) -
        ∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux v u (circleMap 0 a) t := by
  let L : TauCeti.Contour.Cycle →+ ℝ := FreeAbelianGroup.lift fun γ ↦
    ∫ t in γ.a..γ.b, PaperLib.Green.normalDerivFlux v u γ t
  have hL (r : ℝ) (hr : 0 < r) : L (FreeAbelianGroup.of (PaperLib.Green.circlePiecewiseC1 0 r hr)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux v u (circleMap 0 r) t := by
    simp only [L, FreeAbelianGroup.lift_apply_of, PaperLib.Green.circlePiecewiseC1_a,
      PaperLib.Green.circlePiecewiseC1_b]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have heq : EqOn (PaperLib.Green.circlePiecewiseC1 0 r hr) (circleMap 0 r)
        (uIoo 0 (2 * Real.pi)) := fun _ hs ↦
      PaperLib.Green.circlePiecewiseC1_apply hr (uIoo_subset_uIcc_self hs)
    rw [PaperLib.Green.normalDerivFlux_apply, PaperLib.Green.normalDerivFlux_apply, heq ht,
      heq.deriv isOpen_Ioo ht]
  have hLC (C : TauCeti.Contour.Cycle) : L C = ∑ γ ∈ FreeAbelianGroup.support C,
      (FreeAbelianGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, PaperLib.Green.normalDerivFlux v u γ t := by
    conv_lhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of C]
    simp only [map_sum, map_zsmul, L, FreeAbelianGroup.lift_apply_of, zsmul_eq_mul]
  rw [← hLC, PaperLib.Green.annulusCycle_def, map_sub, hL b hb, hL a ha]

/-! ### Part 1: Euclidean Planar Annuli -/

section PlanarAnnulus

/-- Open Euclidean annulus `{z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂}` around the origin. -/
def planarAnnulus (R₁ R₂ : ℝ) : Set ℂ := {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂}

/-- Defining formula for `planarAnnulus`. -/
theorem planarAnnulus_def (R₁ R₂ : ℝ) : planarAnnulus R₁ R₂ = {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂} := by
  rw [planarAnnulus]

/-- Membership characterization for `planarAnnulus`. -/
@[simp, grind =]
theorem mem_planarAnnulus {R₁ R₂ : ℝ} {z : ℂ} :
    z ∈ planarAnnulus R₁ R₂ ↔ R₁ < ‖z‖ ∧ ‖z‖ < R₂ := by rw [planarAnnulus_def]; rfl

/-- Every open annulus `planarAnnulus R₁ R₂` is open in `ℂ`. -/
theorem isOpen_planarAnnulus (R₁ R₂ : ℝ) : IsOpen (planarAnnulus R₁ R₂) := by
  change IsOpen ((fun z : ℂ ↦ ‖z‖) ⁻¹' Ioo R₁ R₂); exact isOpen_Ioo.preimage continuous_norm

/-- Every annulus `planarAnnulus R₁ R₂` is bounded in `ℂ`. -/
theorem isBounded_planarAnnulus (R₁ R₂ : ℝ) : Bornology.IsBounded (planarAnnulus R₁ R₂) :=
  (isBounded_ball (x := (0 : ℂ)) (r := R₂)).subset fun _ hz ↦
    by simpa only [mem_ball, dist_zero_right] using (mem_planarAnnulus.mp hz).2

/-- When `0 ≤ R₁`, the annulus `planarAnnulus R₁ R₂` avoids the origin `0`. -/
theorem planarAnnulus_subset_compl_zero {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) :
    planarAnnulus R₁ R₂ ⊆ ({0}ᶜ : Set ℂ) := fun z hz hz0 ↦ by
  rw [mem_planarAnnulus, mem_singleton_iff.mp hz0, norm_zero] at hz; linarith

/-- Any circle of radius `r ∈ (R₁, R₂)` with `0 ≤ r` lies in `planarAnnulus R₁ R₂`. -/
theorem circleMap_mem_planarAnnulus {R₁ R₂ r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : R₁ < r)
    (hr₂ : r < R₂) (t : ℝ) : circleMap 0 r t ∈ planarAnnulus R₁ R₂ := by
  rw [mem_planarAnnulus, norm_circleMap_zero, abs_of_nonneg hr₀]; exact ⟨hr₁, hr₂⟩

/-- For `0 ≤ R₁ < R₂`, the closure of `planarAnnulus R₁ R₂` is `{z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂}`. -/
theorem closure_planarAnnulus {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) :
    closure (planarAnnulus R₁ R₂) = {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := by
  apply Subset.antisymm
  · exact closure_minimal (fun z hz ↦ ⟨(mem_planarAnnulus.mp hz).1.le,
      (mem_planarAnnulus.mp hz).2.le⟩) (isClosed_Icc.preimage continuous_norm)
  · rintro z ⟨hz₁, hz₂⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (ε / 2) ((R₂ - R₁) / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos (sub_pos.mpr hR₁₂))
    have ht_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have ht_half : t ≤ (R₂ - R₁) / 2 := min_le_right _ _
    rcases lt_or_eq_of_le hz₁ with hgt | heq₁
    · rcases lt_or_eq_of_le hz₂ with hlt | heq₂
      · exact ⟨z, mem_planarAnnulus.mpr ⟨hgt, hlt⟩, by simpa using hε⟩
      · have hR₂ : 0 < R₂ := lt_of_le_of_lt hR₁ hR₁₂
        refine ⟨((R₂ - t) / R₂) • z, mem_planarAnnulus.mpr ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (div_pos (by linarith) hR₂).le, heq₂,
            div_mul_cancel₀ _ hR₂.ne']; exact ⟨by linarith, by linarith⟩
        · have hsub : z - ((R₂ - t) / R₂) • z = (t / R₂) • z := by
            calc z - ((R₂ - t) / R₂) • z = (1 - (R₂ - t) / R₂) • z := by rw [sub_smul, one_smul]
              _ = (t / R₂) • z := by congr 1; field_simp [hR₂.ne']; ring
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_pos ht_pos hR₂).le, heq₂,
            div_mul_cancel₀ _ hR₂.ne']; exact ht_eps
    · rcases eq_or_lt_of_le hR₁ with rfl | hR₁_pos
      · refine ⟨(t : ℂ), mem_planarAnnulus.mpr ?_, ?_⟩
        · rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ⟨ht_pos, by linarith⟩
        · rw [norm_eq_zero.mp heq₁.symm, dist_zero_left, Complex.norm_real,
            Real.norm_of_nonneg ht_pos.le]; exact ht_eps
      · refine ⟨((R₁ + t) / R₁) • z, mem_planarAnnulus.mpr ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (div_pos (by positivity) hR₁_pos).le, ← heq₁,
            div_mul_cancel₀ _ hR₁_pos.ne']; exact ⟨by linarith, by linarith⟩
        · have hsub : z - ((R₁ + t) / R₁) • z = (-(t / R₁)) • z := by
            calc z - ((R₁ + t) / R₁) • z = (1 - (R₁ + t) / R₁) • z := by rw [sub_smul, one_smul]
              _ = (-(t / R₁)) • z := by congr 1; field_simp [hR₁_pos.ne']; ring
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (div_pos ht_pos hR₁_pos).le, ← heq₁, div_mul_cancel₀ _ hR₁_pos.ne']
          exact ht_eps

/-- For `0 ≤ R₁ < R₂`, the frontier of `planarAnnulus R₁ R₂` is `{z : ℂ | ‖z‖ = R₁ ∨ ‖z‖ = R₂}`. -/
theorem frontier_planarAnnulus {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) :
    frontier (planarAnnulus R₁ R₂) = {z : ℂ | ‖z‖ = R₁ ∨ ‖z‖ = R₂} := by
  rw [(isOpen_planarAnnulus R₁ R₂).frontier_eq, closure_planarAnnulus hR₁ hR₁₂]
  ext z; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_planarAnnulus, not_and, not_lt]
  refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm h2 (hn hgt))
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hR₁₂.le⟩, fun h ↦ absurd h (lt_irrefl _)⟩
    · exact ⟨⟨hR₁₂.le, le_rfl⟩, fun _ ↦ le_rfl⟩

/-- For `0 ≤ R₁ < R₂`, the frontier of `planarAnnulus R₁ R₂` is `sphere 0 R₁ ∪ sphere 0 R₂`. -/
theorem frontier_planarAnnulus_eq_union_sphere {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) :
    frontier (planarAnnulus R₁ R₂) = sphere (0 : ℂ) R₁ ∪ sphere (0 : ℂ) R₂ := by
  rw [frontier_planarAnnulus hR₁ hR₁₂]
  ext z; simp only [mem_ofPred_eq, mem_union, mem_sphere, dist_zero_right]

end PlanarAnnulus

/-! ### Part 2: 1D Radial Darcy ODE, Uniqueness, and 2D Harmonic Extension -/

section DarcyRadial

/-- One-dimensional radial Darcy pressure profile
`p(r) = (α * q / (2π)) * log (r / R₁) + p₁`, anchored at radius `R₁` with pressure `p₁`. -/
def darcyRadialPressure (α q R₁ p₁ r : ℝ) : ℝ :=
  (α * q / (2 * Real.pi)) * Real.log (r / R₁) + p₁

/-- Defining formula for `darcyRadialPressure`. -/
theorem darcyRadialPressure_def (α q R₁ p₁ r : ℝ) :
    darcyRadialPressure α q R₁ p₁ r = (α * q / (2 * Real.pi)) * Real.log (r / R₁) + p₁ := by
  rw [darcyRadialPressure]

/-- At the anchor radius `R₁ ≠ 0`, `darcyRadialPressure` evaluates to `p₁`. -/
@[simp, grind =]
theorem darcyRadialPressure_self {α q R₁ p₁ : ℝ} (hR₁ : R₁ ≠ 0) :
    darcyRadialPressure α q R₁ p₁ R₁ = p₁ := by
  rw [darcyRadialPressure_def, div_self hR₁, Real.log_one, mul_zero, zero_add]

/-- Re-anchoring `darcyRadialPressure` from nonzero radius `R₁` to nonzero radius `R₂`. -/
theorem darcyRadialPressure_change_base {α q R₁ R₂ p₁ r : ℝ}
    (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) (hr : r ≠ 0) :
    darcyRadialPressure α q R₁ p₁ r =
      darcyRadialPressure α q R₂ (darcyRadialPressure α q R₁ p₁ R₂) r := by
  rw [darcyRadialPressure_def, darcyRadialPressure_def, darcyRadialPressure_def,
    Real.log_div hr hR₁, Real.log_div hr hR₂, Real.log_div hR₂ hR₁]; ring

/-- Pressure difference between two nonzero radii for `darcyRadialPressure`. -/
theorem darcyRadialPressure_sub {α q R₁ p₁ r₁ r₂ : ℝ}
    (hR₁ : R₁ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    darcyRadialPressure α q R₁ p₁ r₂ - darcyRadialPressure α q R₁ p₁ r₁ =
      (α * q / (2 * Real.pi)) * Real.log (r₂ / r₁) := by
  rw [darcyRadialPressure_def, darcyRadialPressure_def,
    Real.log_div hr₂ hR₁, Real.log_div hr₁ hR₁, Real.log_div hr₂ hr₁]; ring

/-- Derivative of `darcyRadialPressure` away from `r = 0` (for `R₁ ≠ 0`). -/
theorem hasDerivAt_darcyRadialPressure {α q R₁ p₁ r : ℝ} (hR₁ : R₁ ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (darcyRadialPressure α q R₁ p₁) (α * q / (2 * Real.pi * r)) r := by
  have hlog := (((hasDerivAt_id r).div_const R₁).log (div_ne_zero hr hR₁)).const_mul
    (α * q / (2 * Real.pi)) |>.add_const p₁
  convert hlog using 1
  · ext x; simp only [id_eq, darcyRadialPressure_def]
  · simp only [id_eq]; field_simp

/-- Derivative formula via `deriv` for `darcyRadialPressure`. -/
theorem deriv_darcyRadialPressure {α q R₁ p₁ r : ℝ} (hR₁ : R₁ ≠ 0) (hr : r ≠ 0) :
    deriv (darcyRadialPressure α q R₁ p₁) r = α * q / (2 * Real.pi * r) :=
  (hasDerivAt_darcyRadialPressure hR₁ hr).deriv

/-- `darcyRadialPressure` solves the radial Darcy ODE `-p'(r) = α * v_r(r)` with inward radial
flux law `2π r v_r(r) = -q` on `(0, ∞)`. -/
theorem darcy_radial_ode_solution {α q R₁ p₁ : ℝ} (hR₁ : R₁ ≠ 0) (v_r : ℝ → ℝ)
    (hv : ∀ r ∈ Ioi (0 : ℝ), 2 * Real.pi * r * v_r r = -q) :
    darcyRadialPressure α q R₁ p₁ R₁ = p₁ ∧
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (darcyRadialPressure α q R₁ p₁) (-(α * v_r r)) r ∧
        -deriv (darcyRadialPressure α q R₁ p₁) r = α * v_r r := by
  refine ⟨darcyRadialPressure_self hR₁, fun r hr ↦ ?_⟩
  have hr_ne := hr.ne'; have hpi := Real.pi_ne_zero
  have hv_eq : -(α * v_r r) = α * q / (2 * Real.pi * r) := by
    have hq : q = -(2 * Real.pi * r * v_r r) := by linarith [hv r hr]
    rw [hq]; field_simp
  have hhas := hv_eq ▸ hasDerivAt_darcyRadialPressure (α := α) (q := q) (p₁ := p₁) hR₁ hr_ne
  exact ⟨hhas, by rw [hhas.deriv, neg_neg]⟩

/-- Uniqueness of radial Darcy ODE solutions on `(0, ∞)` anchored at `R₁ > 0`. -/
theorem darcy_radial_ode_unique {α q R₁ : ℝ} (hR₁ : 0 < R₁) {p : ℝ → ℝ}
    (hp : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt p (α * q / (2 * Real.pi * r)) r) :
    ∀ r ∈ Ioi (0 : ℝ), p r = darcyRadialPressure α q R₁ (p R₁) r :=
  eqOn_Ioi_of_hasDerivAt hR₁ hp (fun _ hr ↦ hasDerivAt_darcyRadialPressure hR₁.ne' hr.ne')
    (darcyRadialPressure_self hR₁.ne').symm

/-- Uniqueness of radial Darcy ODE solutions `-p'(r) = α * v_r(r)` under `2π r v_r(r) = -q`. -/
theorem darcy_radial_ode_unique_of_flux {α q R₁ : ℝ} (hR₁ : 0 < R₁) (v_r : ℝ → ℝ)
    (hv : ∀ r ∈ Ioi (0 : ℝ), 2 * Real.pi * r * v_r r = -q) {p : ℝ → ℝ}
    (hp : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt p (-(α * v_r r)) r) :
    ∀ r ∈ Ioi (0 : ℝ), p r = darcyRadialPressure α q R₁ (p R₁) r := by
  refine darcy_radial_ode_unique hR₁ fun r hr ↦ ?_
  have hr_ne := hr.ne'; have hpi := Real.pi_ne_zero
  have hq : q = -(2 * Real.pi * r * v_r r) := by linarith [hv r hr]
  have heq : -(α * v_r r) = α * q / (2 * Real.pi * r) := by rw [hq]; field_simp
  exact heq ▸ hp r hr

/-- Pressure drop identity between any two positive radii `R₁, R₂` for a radial Darcy solution. -/
theorem darcy_pressure_drop {α q R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {p : ℝ → ℝ}
    (hp : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt p (α * q / (2 * Real.pi * r)) r) :
    p R₂ - p R₁ = (α * q / (2 * Real.pi)) * Real.log (R₂ / R₁) := by
  rw [darcy_radial_ode_unique hR₁ hp R₂ hR₂, darcyRadialPressure_def]; ring

/-- Two-dimensional planar radial Darcy pressure extension `z ↦ p(‖z‖)` on `ℂ`. -/
def planarRadialDarcyPressure (α q R₁ p₁ : ℝ) (z : ℂ) : ℝ :=
  (α * q / (2 * Real.pi)) * Real.log (‖z‖ / R₁) + p₁

/-- Defining formula for `planarRadialDarcyPressure`. -/
theorem planarRadialDarcyPressure_def (α q R₁ p₁ : ℝ) (z : ℂ) :
    planarRadialDarcyPressure α q R₁ p₁ z =
      (α * q / (2 * Real.pi)) * Real.log (‖z‖ / R₁) + p₁ := by rw [planarRadialDarcyPressure]

/-- Identification of `planarRadialDarcyPressure` with `darcyRadialPressure ‖z‖`. -/
@[simp, grind =]
theorem planarRadialDarcyPressure_eq (α q R₁ p₁ : ℝ) (z : ℂ) :
    planarRadialDarcyPressure α q R₁ p₁ z = darcyRadialPressure α q R₁ p₁ ‖z‖ := by
  rw [planarRadialDarcyPressure_def, darcyRadialPressure_def]

/-- Radial invariance of `planarRadialDarcyPressure` on circles `‖z‖ = r`. -/
theorem planarRadialDarcyPressure_eq_of_norm_eq {α q R₁ p₁ r : ℝ} {z : ℂ} (hz : ‖z‖ = r) :
    planarRadialDarcyPressure α q R₁ p₁ z = darcyRadialPressure α q R₁ p₁ r := by
  rw [planarRadialDarcyPressure_eq, hz]

/-- Evaluation of `planarRadialDarcyPressure` on `circleMap 0 r t` (`0 ≤ r`). -/
theorem planarRadialDarcyPressure_circleMap {α q R₁ p₁ r t : ℝ} (hr : 0 ≤ r) :
    planarRadialDarcyPressure α q R₁ p₁ (circleMap 0 r t) = darcyRadialPressure α q R₁ p₁ r := by
  rw [planarRadialDarcyPressure_eq, norm_circleMap_zero, abs_of_nonneg hr]

/-- Away from the origin (and for `R₁ ≠ 0`), `planarRadialDarcyPressure` is an affine transform of
`TauCeti.planarNewtonianKernel`. -/
theorem planarRadialDarcyPressure_eq_planarNewtonianKernel {α q R₁ p₁ : ℝ} {z : ℂ}
    (hR₁ : R₁ ≠ 0) (hz : z ≠ 0) :
    planarRadialDarcyPressure α q R₁ p₁ z =
      -(α * q) * TauCeti.planarNewtonianKernel z +
        (p₁ - (α * q / (2 * Real.pi)) * Real.log R₁) := by
  rw [planarRadialDarcyPressure_def, TauCeti.planarNewtonianKernel_def,
    Real.log_div (norm_ne_zero_iff.mpr hz) hR₁]; ring

/-- `planarRadialDarcyPressure` is harmonic on the punctured plane `{0}ᶜ`. -/
theorem planarRadialDarcyPressure_harmonicOnNhd_compl_zero (α q R₁ p₁ : ℝ) :
    HarmonicOnNhd (planarRadialDarcyPressure α q R₁ p₁) ({0}ᶜ : Set ℂ) := by
  rcases eq_or_ne R₁ 0 with rfl | hR₁
  · have hc : planarRadialDarcyPressure α q 0 p₁ = fun _ ↦ p₁ := by
      ext z; rw [planarRadialDarcyPressure_def, div_zero, Real.log_zero, mul_zero, zero_add]
    rw [hc]; exact harmonicOnNhd_const p₁
  · intro z hz
    have hnhd : planarRadialDarcyPressure α q R₁ p₁ =ᶠ[𝓝 z]
        fun w ↦ (-(α * q)) • TauCeti.planarNewtonianKernel w +
          (p₁ - (α * q / (2 * Real.pi)) * Real.log R₁) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
      rw [planarRadialDarcyPressure_eq_planarNewtonianKernel hR₁ (mem_compl_singleton_iff.mp hw),
        smul_eq_mul]
    exact (harmonicAt_congr_nhds hnhd).mpr ((TauCeti.harmonicAt_planarNewtonianKernel
      (mem_compl_singleton_iff.mp hz)).const_smul.add (harmonicAt_const _))

/-- `planarRadialDarcyPressure` is harmonic on every annulus `planarAnnulus R₁ R₂` with `0 ≤ R₁`. -/
theorem planarRadialDarcyPressure_harmonicOnNhd {α q R₁ p₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) :
    HarmonicOnNhd (planarRadialDarcyPressure α q R₁ p₁) (planarAnnulus R₁ R₂) :=
  (planarRadialDarcyPressure_harmonicOnNhd_compl_zero α q R₁ p₁).mono
    (planarAnnulus_subset_compl_zero hR₁)

/-- Pointwise outward normal-derivative flux of `planarRadialDarcyPressure` on `circleMap 0 r`
(`R₁ ≠ 0`, `r ≠ 0`). -/
theorem normalDerivFlux_planarRadialDarcyPressure_circleMap {α q R₁ p₁ r : ℝ}
    (hR₁ : R₁ ≠ 0) (hr : r ≠ 0) (t : ℝ) :
    PaperLib.Green.normalDerivFlux 1 (planarRadialDarcyPressure α q R₁ p₁)
        (circleMap 0 r) t = α * q / (2 * Real.pi) := by
  let z := circleMap 0 r t
  have hz0 : z ≠ 0 := circleMap_ne_center hr
  have hnhd : planarRadialDarcyPressure α q R₁ p₁ =ᶠ[𝓝 z]
      fun w ↦ -(α * q) * TauCeti.planarNewtonianKernel w +
        (p₁ - (α * q / (2 * Real.pi)) * Real.log R₁) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz0] with w hw
    exact planarRadialDarcyPressure_eq_planarNewtonianKernel hR₁ (mem_compl_singleton_iff.mp hw)
  have hfderiv : fderiv ℝ (planarRadialDarcyPressure α q R₁ p₁) z =
      -(α * q) • fderiv ℝ TauCeti.planarNewtonianKernel z := by
    rw [hnhd.fderiv_eq, fderiv_add_const,
      fderiv_const_mul (TauCeti.hasFDerivAt_planarNewtonianKernel hz0).differentiableAt]
  rw [PaperLib.Green.normalDerivFlux_eq_mul_fderiv, Pi.one_apply, one_mul,
    neg_I_mul_deriv_circleMap, hfderiv, smul_apply, smul_eq_mul,
    TauCeti.fderiv_planarNewtonianKernel_self hz0]; ring

/-- Integrated outward normal flux of `planarRadialDarcyPressure` around `circleMap 0 r`. -/
theorem integral_normalDerivFlux_planarRadialDarcyPressure_circleMap {α q R₁ p₁ r : ℝ}
    (hR₁ : R₁ ≠ 0) (hr : r ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 (planarRadialDarcyPressure α q R₁ p₁)
          (circleMap 0 r) t) = α * q := by
  simp_rw [normalDerivFlux_planarRadialDarcyPressure_circleMap hR₁ hr]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Darcy flux normalization on any positive circle `circleMap 0 r` (`α ≠ 0`, `0 < R₁`, `0 < r`). -/
theorem planarRadialDarcyPressure_flux_circleMap {α q R₁ p₁ r : ℝ}
    (hα : α ≠ 0) (hR₁ : 0 < R₁) (hr : 0 < r) :
    α⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 (planarRadialDarcyPressure α q R₁ p₁)
          (circleMap 0 r) t) = q := by
  rw [integral_normalDerivFlux_planarRadialDarcyPressure_circleMap hR₁.ne' hr.ne',
    inv_mul_cancel_left₀ hα]

/-- Reservoir-thickness Darcy flux identity `h * (k / μ) * ∫ ∂p/∂ν ds = q` when `α = μ / (k h)`. -/
theorem planarRadialDarcyPressure_darcy_flux_thickness {k μ h q R₁ p₁ r : ℝ}
    (hk : k ≠ 0) (hμ : μ ≠ 0) (hh : h ≠ 0) (hR₁ : 0 < R₁) (hr : 0 < r) :
    h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 (planarRadialDarcyPressure (μ / (k * h)) q R₁ p₁)
          (circleMap 0 r) t) = q := by
  rw [integral_normalDerivFlux_planarRadialDarcyPressure_circleMap hR₁.ne' hr.ne']; field_simp

private lemma hasFDerivAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm_sq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id z).norm_sq
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnz)).comp_hasFDerivAt z hnorm_sq
  have heq : ((fun x ↦ √x) ∘ fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ‖w‖ := by
    ext w; exact Real.sqrt_sq (norm_nonneg w)
  have hmap : (1 / (2 * √(‖z‖ ^ 2))) • (2 • innerSL ℝ z) = ‖z‖⁻¹ • innerSL ℝ z := by
    ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      Real.sqrt_sq (norm_nonneg z)]; field_simp
  rwa [heq, hmap] at hsqrt

/-- Circle normal-flux formula for any function agreeing locally on an annulus `r₁ < ‖w‖ < r₂`
with a radial profile `f ‖w‖` differentiable at `r ∈ (r₁, r₂)`. -/
theorem integral_normalDerivFlux_radial {u : ℂ → ℝ} {f : ℝ → ℝ} {r₁ r r₂ d : ℝ}
    (hr₁₀ : 0 ≤ r₁) (hr₁ : r₁ < r) (hr₂ : r < r₂)
    (hu : ∀ w ∈ planarAnnulus r₁ r₂, u w = f ‖w‖) (hd : HasDerivAt f d r) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r) t) = 2 * Real.pi * r * d := by
  have hr_pos : 0 < r := lt_of_le_of_lt hr₁₀ hr₁
  have hpt (t : ℝ) : PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r) t = r * d := by
    set z := circleMap 0 r t
    have hz_norm : ‖z‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr_pos]
    have hf : HasFDerivAt (fun w : ℂ ↦ f ‖w‖) (d • (‖z‖⁻¹ • innerSL ℝ z)) z :=
      (hz_norm ▸ hd).comp_hasFDerivAt z (hasFDerivAt_norm_complex (circleMap_ne_center hr_pos.ne'))
    have hnhd : u =ᶠ[𝓝 z] fun w ↦ f ‖w‖ := by
      filter_upwards [(isOpen_planarAnnulus r₁ r₂).mem_nhds
        (circleMap_mem_planarAnnulus hr_pos.le hr₁ hr₂ t)] with w hw; exact hu w hw
    rw [PaperLib.Green.normalDerivFlux_eq_mul_fderiv, Pi.one_apply, one_mul,
      neg_I_mul_deriv_circleMap, hnhd.fderiv_eq, hf.fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    change d * (‖z‖⁻¹ * ⟪z, z⟫_ℝ) = r * d
    rw [real_inner_self_eq_norm_sq, hz_norm]; have hne : r ≠ 0 := hr_pos.ne'; field_simp
  simp_rw [hpt]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Any radial Darcy ODE solution `p` on `(0, ∞)` induces the 2D circle flux `α * q`. -/
theorem darcy_radial_flux_integral {α q r : ℝ} (hr : 0 < r) {p : ℝ → ℝ}
    (hp : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt p (α * q / (2 * Real.pi * s)) s) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 (fun w ↦ p ‖w‖) (circleMap 0 r) t) = α * q := by
  have hint := integral_normalDerivFlux_radial (u := fun w ↦ p ‖w‖) (f := p)
    (r₁ := r / 2) (r := r) (r₂ := 2 * r) (by positivity) (half_lt_self hr) (by linarith)
    (fun _ _ ↦ rfl) (hp r hr)
  rw [hint]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hr_ne : r ≠ 0 := hr.ne'; field_simp

end DarcyRadial

/-! ### Part 3: Annular Harmonic Boundary-Value Uniqueness and Flux Conservation -/

section AnnularHarmonicBVP

/-- Dirichlet uniqueness on a planar annulus `planarAnnulus R₁ R₂` (`0 ≤ R₁ < R₂`). -/
theorem planarAnnulus_dirichlet_unique {R₁ R₂ : ℝ} {u v : ℂ → ℝ}
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂)
    (hu : HarmonicOnNhd u (planarAnnulus R₁ R₂))
    (hv : HarmonicOnNhd v (planarAnnulus R₁ R₂))
    (huc : ContinuousOn u (closure (planarAnnulus R₁ R₂)))
    (hvc : ContinuousOn v (closure (planarAnnulus R₁ R₂)))
    (hbdy : ∀ z : ℂ, ‖z‖ = R₁ ∨ ‖z‖ = R₂ → u z = v z) :
    ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → u z = v z := by
  have hΔ : ∀ z ∈ planarAnnulus R₁ R₂, Δ u z = Δ v z := fun z hz ↦ by
    rw [(hu z hz).2.self_of_nhds, (hv z hz).2.self_of_nhds]
  have hfr : EqOn u v (frontier (planarAnnulus R₁ R₂)) := fun z hz ↦ by
    rw [frontier_planarAnnulus hR₁ hR₁₂] at hz; exact hbdy z hz
  have heq := TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier
    (isOpen_planarAnnulus R₁ R₂) (isBounded_planarAnnulus R₁ R₂)
    hu.contDiffOn hv.contDiffOn huc hvc hΔ hfr
  intro z hz₁ hz₂; exact heq ((closure_planarAnnulus hR₁ hR₁₂).symm ▸ ⟨hz₁, hz₂⟩)

/-- Any harmonic function on `planarAnnulus R₁ R₂` (`0 < R₁ < R₂`), continuous on its closure and
constant on both boundary circles (`u = p₁` on `‖z‖ = R₁`, `u = p₂` on `‖z‖ = R₂`), equals the
radial Darcy profile with effective flux `2π (p₂ - p₁) / log (R₂ / R₁)`. -/
theorem planarAnnulus_const_boundary_eq_radial {R₁ R₂ p₁ p₂ : ℝ} {u : ℂ → ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (hu : HarmonicOnNhd u (planarAnnulus R₁ R₂))
    (huc : ContinuousOn u {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂})
    (hbdy₁ : ∀ z : ℂ, ‖z‖ = R₁ → u z = p₁)
    (hbdy₂ : ∀ z : ℂ, ‖z‖ = R₂ → u z = p₂) :
    ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ →
      u z = planarRadialDarcyPressure 1 (2 * Real.pi * (p₂ - p₁) / Real.log (R₂ / R₁)) R₁ p₁ z := by
  let q_eff := 2 * Real.pi * (p₂ - p₁) / Real.log (R₂ / R₁)
  have hlog := log_div_ne_zero_of_lt hR₁ hR₁₂
  have hv_cont : ContinuousOn (planarRadialDarcyPressure 1 q_eff R₁ p₁)
      (closure (planarAnnulus R₁ R₂)) := by
    rw [closure_planarAnnulus hR₁.le hR₁₂]
    refine (planarRadialDarcyPressure_harmonicOnNhd_compl_zero 1 q_eff R₁ p₁).continuousOn.mono
      fun _ hz hz0 ↦ by
        have hz' : R₁ ≤ ‖(0 : ℂ)‖ := ((mem_singleton_iff.mp hz0) ▸ hz).1
        rw [norm_zero] at hz'; linarith
  refine planarAnnulus_dirichlet_unique hR₁.le hR₁₂ hu (planarRadialDarcyPressure_harmonicOnNhd
    hR₁.le) ((closure_planarAnnulus hR₁.le hR₁₂).symm ▸ huc) hv_cont fun z hz ↦ ?_
  rcases hz with hz1 | hz2
  · rw [hbdy₁ z hz1, planarRadialDarcyPressure_eq_of_norm_eq hz1, darcyRadialPressure_self hR₁.ne']
  · rw [hbdy₂ z hz2, planarRadialDarcyPressure_eq_of_norm_eq hz2, darcyRadialPressure_def]
    have hpi := Real.pi_ne_zero; field_simp; ring

/-- Conservation of outward circle flux between concentric circles inside a harmonic domain `U`. -/
theorem integral_normalDerivFlux_circleMap_eq_of_harmonicOn {U : Set ℂ} {u : ℂ → ℝ}
    {r₁ r₂ : ℝ} (hU : IsOpen U) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsub : ∀ z : ℂ, min r₁ r₂ ≤ ‖z‖ → ‖z‖ ≤ max r₁ r₂ → z ∈ U)
    (hu : HarmonicOnNhd u U) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r₂) t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r₁) t := by
  have hle_case : ∀ a b : ℝ, ∀ ha : 0 < a, ∀ hb : 0 < b, a ≤ b →
      (∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → z ∈ U) →
      (∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux 1 u (circleMap 0 b) t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux 1 u (circleMap 0 a) t := by
    intro a b ha hb hab hsub_ab
    obtain ⟨htr, hnull⟩ := PaperLib.Green.annulusCycle_isIn_and_isNullHomologous (z₀ := (0 : ℂ))
      (U := U) ha hb hab (fun z hza hzb ↦ hsub_ab z (by simpa using hza) (by simpa using hzb))
    have hzero :=
      (PaperLib.Contour.Cycle.integral_normalDerivFlux_eq_zero_of_harmonicOn
        (PaperLib.Green.annulusCycle 0 a b ha hb) hU htr hu hnull).2
    linarith [hzero, annulusCycle_normalDerivFlux_eq 1 u ha hb]
  rcases le_total r₁ r₂ with h | h
  · exact hle_case r₁ r₂ hr₁ hr₂ h fun z hz₁ hz₂ ↦ hsub z (by rwa [min_eq_left h])
      (by rwa [max_eq_right h])
  · exact (hle_case r₂ r₁ hr₂ hr₁ h fun z hz₁ hz₂ ↦ hsub z (by rwa [min_eq_right h])
      (by rwa [max_eq_left h])).symm

/-- Conservation of outward circle flux for functions harmonic on `planarAnnulus R₁ R₂`. -/
theorem planarAnnulus_flux_conserved {R₁ R₂ r₁ r₂ : ℝ} {u : ℂ → ℝ} (hR₁ : 0 ≤ R₁)
    (hr₁_low : R₁ < r₁) (hr₁_high : r₁ < R₂) (hr₂_low : R₁ < r₂) (hr₂_high : r₂ < R₂)
    (hu : HarmonicOnNhd u (planarAnnulus R₁ R₂)) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r₂) t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r₁) t :=
  integral_normalDerivFlux_circleMap_eq_of_harmonicOn (isOpen_planarAnnulus R₁ R₂)
    (lt_of_le_of_lt hR₁ hr₁_low) (lt_of_le_of_lt hR₁ hr₂_low)
    (fun _ hz₁ hz₂ ↦ mem_planarAnnulus.mpr ⟨lt_of_lt_of_le (lt_min hr₁_low hr₂_low) hz₁,
      lt_of_le_of_lt hz₂ (max_lt hr₁_high hr₂_high)⟩) hu

/-- Annular harmonic BVP characterization with interior-circle flux: if `u` is harmonic on
`planarAnnulus θ R` (`0 < θ < R`), continuous on `{z | θ ≤ ‖z‖ ≤ R}`, constant on `‖z‖ = θ`,
equals `p_R` on `‖z‖ = R`, and carries Darcy flux `q` on some circle `circleMap 0 r` (`θ < r < R`),
then `u = planarRadialDarcyPressure α q R p_R` throughout the closed annulus. -/
theorem bvp_annulus_darcy_solution_of_interior_flux {θ R r α q p_R : ℝ} {u : ℂ → ℝ}
    (hθ : 0 < θ) (hθr : θ < r) (hrR : r < R) (hα : α ≠ 0)
    (hu : HarmonicOnNhd u (planarAnnulus θ R))
    (huc : ContinuousOn u {z : ℂ | θ ≤ ‖z‖ ∧ ‖z‖ ≤ R})
    (hinner : ∃ p_θ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u z = p_θ)
    (houter : ∀ z : ℂ, ‖z‖ = R → u z = p_R)
    (hflux : α⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r) t) = q) :
    ∀ z : ℂ, θ ≤ ‖z‖ → ‖z‖ ≤ R → u z = planarRadialDarcyPressure α q R p_R z := by
  obtain ⟨p_θ, hp_θ⟩ := hinner; have hθR := lt_trans hθr hrR
  have hR_pos := lt_trans hθ hθR; have hr_pos := lt_trans hθ hθr
  let q_eff := 2 * Real.pi * (p_R - p_θ) / Real.log (R / θ)
  have hu_eq := planarAnnulus_const_boundary_eq_radial hθ hθR hu huc hp_θ houter
  have hflux_u : (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r) t) = q_eff := by
    have hcongr (t : ℝ) : PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r) t =
        PaperLib.Green.normalDerivFlux 1 (planarRadialDarcyPressure 1 q_eff θ p_θ)
          (circleMap 0 r) t := by
      have hnhd : u =ᶠ[𝓝 (circleMap 0 r t)] planarRadialDarcyPressure 1 q_eff θ p_θ := by
        filter_upwards [(isOpen_planarAnnulus θ R).mem_nhds
          (circleMap_mem_planarAnnulus hr_pos.le hθr hrR t)] with w hw
        exact hu_eq w hw.1.le hw.2.le
      rw [PaperLib.Green.normalDerivFlux_eq_mul_fderiv,
        PaperLib.Green.normalDerivFlux_eq_mul_fderiv, hnhd.fderiv_eq]
    simp_rw [hcongr]
    rw [integral_normalDerivFlux_planarRadialDarcyPressure_circleMap hθ.ne' hr_pos.ne', one_mul]
  have hq_eff : q_eff = α * q := by
    rw [← hflux, ← hflux_u, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  intro z hz₁ hz₂
  rw [hu_eq z hz₁ hz₂]
  change planarRadialDarcyPressure 1 q_eff θ p_θ z = planarRadialDarcyPressure α q R p_R z
  rw [hq_eff, planarRadialDarcyPressure_eq,
    darcyRadialPressure_change_base hθ.ne' hR_pos.ne' (lt_of_lt_of_le hθ hz₁).ne', ← hq_eff]
  have hvalR : darcyRadialPressure 1 q_eff θ p_θ R = p_R := by
    have hlog := log_div_ne_zero_of_lt hθ hθR; have hpi := Real.pi_ne_zero
    rw [darcyRadialPressure_def]; dsimp only [q_eff]; field_simp; ring
  rw [hvalR, hq_eff, planarRadialDarcyPressure_eq, darcyRadialPressure_def, darcyRadialPressure_def]
  ring_nf

/-- Annular harmonic BVP characterization: on an open neighborhood `U` of `{z : ℂ | θ ≤ ‖z‖ ≤ R}`
(`0 < θ < R`), a harmonic function constant on `‖z‖ = θ`, equal to `p_R` on `‖z‖ = R`, and having
Darcy flux `q` across `circleMap 0 θ` equals `planarRadialDarcyPressure α q R p_R`. -/
theorem bvp_annulus_darcy_solution {θ R α q p_R : ℝ} {U : Set ℂ} {u : ℂ → ℝ}
    (hθ : 0 < θ) (hθR : θ < R) (hα : α ≠ 0) (hU : IsOpen U)
    (hsub : ∀ z : ℂ, θ ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U) (hu : HarmonicOnNhd u U)
    (hinner : ∃ p_θ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u z = p_θ)
    (houter : ∀ z : ℂ, ‖z‖ = R → u z = p_R)
    (hflux : α⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u (circleMap 0 θ) t) = q) :
    ∀ z : ℂ, θ ≤ ‖z‖ → ‖z‖ ≤ R → u z = planarRadialDarcyPressure α q R p_R z := by
  let r := (θ + R) / 2
  have hθr : θ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have heq := integral_normalDerivFlux_circleMap_eq_of_harmonicOn hU hθ (lt_trans hθ hθr)
    (fun z hz₁ hz₂ ↦ hsub z (le_trans (le_min le_rfl hθr.le) hz₁)
      (le_trans hz₂ (max_le hθR.le hrR.le))) hu
  exact bvp_annulus_darcy_solution_of_interior_flux hθ hθr hrR hα
    (hu.mono fun z hz ↦ hsub z (mem_planarAnnulus.mp hz).1.le (mem_planarAnnulus.mp hz).2.le)
    (hu.continuousOn.mono fun z hz ↦ hsub z hz.1 hz.2) hinner houter (heq.symm ▸ hflux)

/-- Uniqueness for the annular harmonic Dirichlet-flux BVP: two harmonic functions on `U` agreeing
on the outer circle `‖z‖ = R`, each constant on the inner circle `‖z‖ = θ`, and carrying equal
normal flux across `circleMap 0 θ` coincide throughout the closed annulus. -/
theorem planarAnnulus_dirichlet_flux_unique {θ R : ℝ} {U : Set ℂ} {u₁ u₂ : ℂ → ℝ}
    (hθ : 0 < θ) (hθR : θ < R) (hU : IsOpen U)
    (hsub : ∀ z : ℂ, θ ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U)
    (hu₁ : HarmonicOnNhd u₁ U) (hu₂ : HarmonicOnNhd u₂ U)
    (hinner₁ : ∃ c₁ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₁ z = c₁)
    (hinner₂ : ∃ c₂ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₂ z = c₂)
    (houter : ∀ z : ℂ, ‖z‖ = R → u₁ z = u₂ z)
    (hflux : (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 θ) t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u₂ (circleMap 0 θ) t) :
    ∀ z : ℂ, θ ≤ ‖z‖ → ‖z‖ ≤ R → u₁ z = u₂ z := by
  obtain ⟨c₁, hc₁⟩ := hinner₁; obtain ⟨c₂, hc₂⟩ := hinner₂
  let w : ℂ → ℝ := u₁ - u₂
  have hcirc (t : ℝ) : circleMap 0 θ t ∈ U := hsub _
    (by simp [norm_circleMap_zero, abs_of_pos hθ])
    (by simp [norm_circleMap_zero, abs_of_pos hθ, hθR.le])
  have hint_fn (u : ℂ → ℝ) (hu : HarmonicOnNhd u U) :
      IntervalIntegrable (PaperLib.Green.normalDerivFlux 1 u (circleMap 0 θ)) volume 0
        (2 * Real.pi) := by
    have hcc := (contDiff_circleMap 0 θ (n := 1)).continuous
    have hcg : Continuous (fun t ↦ PaperLib.Green.planarGrad u (circleMap 0 θ t)) :=
      continuousOn_univ.mp
        ((PaperLib.ContDiffOn.continuousOn_planarGrad hU
          (hu.contDiffOn.of_le (by norm_num))).comp
          hcc.continuousOn fun t _ ↦ hcirc t)
    have hcf : Continuous (PaperLib.Green.normalDerivFlux 1 u (circleMap 0 θ)) := by
      have heq : PaperLib.Green.normalDerivFlux 1 u (circleMap 0 θ) = fun t ↦
          ⟪PaperLib.Green.planarGrad u (circleMap 0 θ t), circleMap 0 θ t⟫_ℝ := by
        ext t; rw [PaperLib.Green.normalDerivFlux_apply, Pi.one_apply, one_mul,
          neg_I_mul_deriv_circleMap]
      rw [heq]; exact hcg.inner hcc
    exact hcf.intervalIntegrable 0 (2 * Real.pi)
  have hflux_pt (t : ℝ) : PaperLib.Green.normalDerivFlux 1 w (circleMap 0 θ) t =
      PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 θ) t -
        PaperLib.Green.normalDerivFlux 1 u₂ (circleMap 0 θ) t := by
    rw [PaperLib.Green.normalDerivFlux_eq_mul_fderiv, PaperLib.Green.normalDerivFlux_eq_mul_fderiv,
      PaperLib.Green.normalDerivFlux_eq_mul_fderiv]; simp only [Pi.one_apply, one_mul]
    change fderiv ℝ (fun z ↦ u₁ z - u₂ z) (circleMap 0 θ t) _ = _
    rw [fderiv_fun_sub ((hu₁ _ (hcirc t)).1.differentiableAt (by norm_num))
      ((hu₂ _ (hcirc t)).1.differentiableAt (by norm_num)), sub_apply]
  have hw_flux : (1 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 w (circleMap 0 θ) t) = 0 := by
    simp_rw [hflux_pt]
    rw [intervalIntegral.integral_sub (hint_fn u₁ hu₁) (hint_fn u₂ hu₂), hflux, sub_self, mul_zero]
  have hw_zero := bvp_annulus_darcy_solution (p_R := 0) hθ hθR one_ne_zero hU hsub (hu₁.sub hu₂)
    ⟨c₁ - c₂, fun z hz ↦ by simp [hc₁ z hz, hc₂ z hz]⟩ (fun z hz ↦ by simp [houter z hz]) hw_flux
  intro z hz₁ hz₂
  have hz := hw_zero z hz₁ hz₂
  simp only [planarRadialDarcyPressure_def, mul_zero, zero_div, zero_mul, zero_add] at hz
  exact sub_eq_zero.mp hz

end AnnularHarmonicBVP

/-! ### Part 4: Well Connection Transmissibility, Productivity Index, and Annular Capacity -/

section WellIndexAndCapacity

/-- Well connection transmissibility factor (well index `T_w = q_w μ / (p₀ - p_w)`). -/
def wellIndex (q_w μ p₀ p_w : ℝ) : ℝ := q_w * μ / (p₀ - p_w)

/-- Defining formula for `wellIndex`. -/
theorem wellIndex_def (q_w μ p₀ p_w : ℝ) : wellIndex q_w μ p₀ p_w = q_w * μ / (p₀ - p_w) := by
  rw [wellIndex]

/-- Well productivity index `PI = q_w μ / (⟨p⟩ - p_w)`. -/
def productivityIndex (q_w μ p_avg p_w : ℝ) : ℝ := q_w * μ / (p_avg - p_w)

/-- Defining formula for `productivityIndex`. -/
theorem productivityIndex_def (q_w μ p_avg p_w : ℝ) :
    productivityIndex q_w μ p_avg p_w = q_w * μ / (p_avg - p_w) := by rw [productivityIndex]

/-- Axisymmetric radial Darcy well index `2π k h / log (R₀ / r_w)` on `(r_w, R₀)`. -/
def radialDarcyWellIndex (k h r_w R₀ : ℝ) : ℝ := 2 * Real.pi * k * h / Real.log (R₀ / r_w)

/-- Defining formula for `radialDarcyWellIndex`. -/
theorem radialDarcyWellIndex_def (k h r_w R₀ : ℝ) :
    radialDarcyWellIndex k h r_w R₀ = 2 * Real.pi * k * h / Real.log (R₀ / r_w) := by
  rw [radialDarcyWellIndex]

/-- Harmonic condenser capacity `2π / log (R₂ / R₁)` of an annulus `R₁ < ‖z‖ < R₂`. -/
def annularCapacity (R₁ R₂ : ℝ) : ℝ := 2 * Real.pi / Real.log (R₂ / R₁)

/-- Defining formula for `annularCapacity`. -/
theorem annularCapacity_def (R₁ R₂ : ℝ) :
    annularCapacity R₁ R₂ = 2 * Real.pi / Real.log (R₂ / R₁) := by rw [annularCapacity]

/-- Factorization `T_w = k h · cap(r_w, R₀)` of the radial Darcy well index. -/
theorem radialDarcyWellIndex_eq_mul_annularCapacity (k h r_w R₀ : ℝ) :
    radialDarcyWellIndex k h r_w R₀ = k * h * annularCapacity r_w R₀ := by
  rw [radialDarcyWellIndex_def, annularCapacity_def]; ring

/-- Inflow relation `q_w = (T_w / μ) (p₀ - p_w)` whenever `μ ≠ 0` and `p₀ ≠ p_w`. -/
theorem flowRate_eq_wellIndex_mul_div {q_w μ p₀ p_w : ℝ} (hμ : μ ≠ 0) (hp : p₀ ≠ p_w) :
    q_w = (wellIndex q_w μ p₀ p_w / μ) * (p₀ - p_w) := by
  rw [wellIndex_def]; have hsub : p₀ - p_w ≠ 0 := sub_ne_zero.mpr hp; field_simp

/-- Productivity-index inflow relation `q_w = (PI / μ) (⟨p⟩ - p_w)` for `μ ≠ 0`, `⟨p⟩ ≠ p_w`. -/
theorem flowRate_eq_productivityIndex_mul_div {q_w μ p_avg p_w : ℝ} (hμ : μ ≠ 0)
    (hp : p_avg ≠ p_w) :
    q_w = (productivityIndex q_w μ p_avg p_w / μ) * (p_avg - p_w) := by
  rw [productivityIndex_def]; have hsub : p_avg - p_w ≠ 0 := sub_ne_zero.mpr hp; field_simp

/-- For the 2D radial harmonic Darcy solution with `α = μ / (k h)`, the well index equals
`2π k h / log (R₀ / r_w)`, independent of `q_w` and `μ`. -/
theorem wellIndex_planarRadialDarcyPressure {k h μ q_w r_w R₀ p_w : ℝ} {z₀ : ℂ}
    (hrw : 0 < r_w) (hR₀ : r_w < R₀) (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hq : q_w ≠ 0) (hz₀ : ‖z₀‖ = R₀) :
    wellIndex q_w μ (planarRadialDarcyPressure (μ / (k * h)) q_w r_w p_w z₀) p_w =
      radialDarcyWellIndex k h r_w R₀ := by
  have hlog := log_div_ne_zero_of_lt hrw hR₀; have hpi := Real.pi_ne_zero
  rw [wellIndex_def, radialDarcyWellIndex_def, planarRadialDarcyPressure_eq_of_norm_eq hz₀,
    darcyRadialPressure_def, add_sub_cancel_right]; field_simp

/-- Linear inflow formula `q_w = (T_w / μ) (p(z₀) - p_w)` for `planarRadialDarcyPressure`
holding for all flow rates `q_w` (including `q_w = 0`). -/
theorem flowRate_planarRadialDarcyPressure_eq_wellIndex {k h μ q_w r_w R₀ p_w : ℝ} {z₀ : ℂ}
    (hrw : 0 < r_w) (hR₀ : r_w < R₀) (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0) (hz₀ : ‖z₀‖ = R₀) :
    q_w = (radialDarcyWellIndex k h r_w R₀ / μ) *
      (planarRadialDarcyPressure (μ / (k * h)) q_w r_w p_w z₀ - p_w) := by
  have hlog := log_div_ne_zero_of_lt hrw hR₀; have hpi := Real.pi_ne_zero
  rw [radialDarcyWellIndex_def, planarRadialDarcyPressure_eq_of_norm_eq hz₀,
    darcyRadialPressure_def, add_sub_cancel_right]; field_simp

private lemma ae_restrict_notMem_sphere (U : Set ℂ) (r : ℝ) :
    ∀ᵐ z ∂volume.restrict U, z ∉ sphere (0 : ℂ) r := by
  refine ae_restrict_of_ae (mem_ae_iff.mpr ?_)
  have hc : {x : ℂ | x ∉ sphere (0 : ℂ) r}ᶜ = sphere (0 : ℂ) r := by ext x; simp
  change volume {x : ℂ | x ∉ sphere (0 : ℂ) r}ᶜ = 0
  rw [hc, ← closedBall_sdiff_ball, measure_sdiff ball_subset_closedBall
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]

/-- Dirichlet energy of `planarRadialDarcyPressure α q R₁ p₁` on `planarAnnulus R₁ R₂`
(`0 < R₁ < R₂`) equals `(α * q)² / (2π) * log (R₂ / R₁)`. -/
theorem dirichletEnergy_planarRadialDarcyPressure {α q R₁ R₂ p₁ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    (∫ z in planarAnnulus R₁ R₂,
        ‖PaperLib.Green.planarGrad (planarRadialDarcyPressure α q R₁ p₁) z‖ ^ 2) =
      (α * q) ^ 2 / (2 * Real.pi) * Real.log (R₂ / R₁) := by
  let u := planarRadialDarcyPressure α q R₁ p₁; have hR₂ := lt_trans hR₁ hR₁₂
  let U : Set ℂ := ({0}ᶜ : Set ℂ); have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hu_harm := planarRadialDarcyPressure_harmonicOnNhd_compl_zero α q R₁ p₁
  obtain ⟨htr, hnull⟩ := PaperLib.Green.annulusCycle_isIn_and_isNullHomologous (z₀ := (0 : ℂ))
    (U := U) hR₁ hR₂ hR₁₂.le fun z hz₁ _ hz0 ↦ by
      rw [mem_singleton_iff.mp hz0, sub_zero, norm_zero] at hz₁; linarith
  have h1 := PaperLib.Contour.Cycle.green_first_identity
    (PaperLib.Green.annulusCycle 0 R₁ R₂ hR₁ hR₂) hU htr
    hu_harm.contDiffOn (hu_harm.contDiffOn.of_le (by norm_num)) hnull
  have hae_U : ∀ᵐ z ∂volume.restrict U,
      (PaperLib.Green.annulusCycle 0 R₁ R₂ hR₁ hR₂).windingWeight z *
        (u z * Δ u z + ⟪PaperLib.Green.planarGrad u z, PaperLib.Green.planarGrad u z⟫_ℝ) =
      (planarAnnulus R₁ R₂).indicator (fun w ↦ ‖PaperLib.Green.planarGrad u w‖ ^ 2) z := by
    filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_notMem_sphere U R₁,
      ae_restrict_notMem_sphere U R₂] with z hzU hnz1 hnz2
    have hΔ : Δ u z = 0 := (hu_harm z hzU).2.self_of_nhds
    rw [hΔ, mul_zero, zero_add, real_inner_self_eq_norm_sq]
    have hz_tr : z ∉ (PaperLib.Green.annulusCycle 0 R₁ R₂ hR₁ hR₂).trace := fun hm ↦ by
      rcases PaperLib.Green.trace_annulusCycle_subset 0 R₁ R₂ hR₁ hR₂ hm with h | h
      · exact hnz2 h
      · exact hnz1 h
    rw [TauCeti.Contour.Cycle.windingWeight_eq_of_notMem _ hz_tr]
    by_cases hmem : z ∈ planarAnnulus R₁ R₂
    · rw [PaperLib.Green.windingNumber_annulusCycle_eq_one hR₁ hR₂
        (by simpa using (mem_planarAnnulus.mp hmem).1)
        (by simpa using (mem_planarAnnulus.mp hmem).2),
        Complex.one_re, one_mul, indicator_of_mem hmem]
    · have hout : ‖z - 0‖ < R₁ ∨ R₂ < ‖z - 0‖ := by
        rw [sub_zero]; by_contra h; push Not at h
        exact hmem (mem_planarAnnulus.mpr ⟨lt_of_le_of_ne h.1 (fun he ↦
          hnz1 (by simpa [mem_sphere, dist_zero_right] using he.symm)),
          lt_of_le_of_ne h.2 (fun he ↦ hnz2 (by simpa [mem_sphere, dist_zero_right] using he))⟩)
      rw [PaperLib.Green.windingNumber_annulusCycle_eq_zero hR₁ hR₂ hR₁₂.le hout,
        Complex.zero_re, zero_mul, indicator_of_notMem hmem]
  have harea_eq : (∫ z in U, (PaperLib.Green.annulusCycle 0 R₁ R₂ hR₁ hR₂).windingWeight z *
        (u z * Δ u z + ⟪PaperLib.Green.planarGrad u z, PaperLib.Green.planarGrad u z⟫_ℝ)) =
      ∫ z in planarAnnulus R₁ R₂, ‖PaperLib.Green.planarGrad u z‖ ^ 2 := by
    rw [integral_congr_ae hae_U, setIntegral_indicator (isOpen_planarAnnulus R₁ R₂).measurableSet,
      inter_eq_right.mpr (planarAnnulus_subset_compl_zero hR₁.le)]
  have hcircle (r : ℝ) (hr : 0 < r) :
      (∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux u u (circleMap 0 r) t) =
        darcyRadialPressure α q R₁ p₁ r * (α * q) := by
    have hpt (t : ℝ) : PaperLib.Green.normalDerivFlux u u (circleMap 0 r) t =
        darcyRadialPressure α q R₁ p₁ r * PaperLib.Green.normalDerivFlux 1 u (circleMap 0 r) t := by
      rw [PaperLib.Green.normalDerivFlux_apply, PaperLib.Green.normalDerivFlux_apply, Pi.one_apply,
        one_mul]
      dsimp only [u]; rw [planarRadialDarcyPressure_circleMap hr.le]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [integral_normalDerivFlux_planarRadialDarcyPressure_circleMap hR₁.ne' hr.ne']
  rw [← harea_eq, ← h1.2.2, annulusCycle_normalDerivFlux_eq u u hR₁ hR₂, hcircle R₂ hR₂,
    hcircle R₁ hR₁, darcyRadialPressure_self hR₁.ne', darcyRadialPressure_def]; ring

/-- The annular harmonic capacity `2π / log (R₂ / R₁)` equals the Dirichlet energy of the unit
radial harmonic potential `planarRadialDarcyPressure 1 (annularCapacity R₁ R₂) R₁ 0` on
`planarAnnulus R₁ R₂` (`0 < R₁ < R₂`). -/
theorem annularCapacity_eq_dirichletEnergy {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    (∫ z in planarAnnulus R₁ R₂,
        ‖PaperLib.Green.planarGrad
          (planarRadialDarcyPressure 1 (annularCapacity R₁ R₂) R₁ 0) z‖ ^ 2) =
      annularCapacity R₁ R₂ := by
  have hlog := log_div_ne_zero_of_lt hR₁ hR₁₂; have hpi := Real.pi_ne_zero
  rw [dirichletEnergy_planarRadialDarcyPressure hR₁ hR₁₂, annularCapacity_def]; field_simp

end WellIndexAndCapacity

/-! ### Part 5: Two-Term Forchheimer Radial ODE and Uniqueness -/

section ForchheimerRadial

private lemma hasDerivAt_darcy_add_inv {α q c R₁ p₁ r : ℝ} (hR₁ : R₁ ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (α * q / (2 * Real.pi)) * Real.log (x / R₁) +
        (c / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / x) + p₁)
      (α * q / (2 * Real.pi * r) + c / (4 * Real.pi ^ 2 * r ^ 2)) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) / x) (-(r ^ 2)⁻¹) r := by
    simpa only [one_div] using hasDerivAt_inv hr
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 / R₁ - 1 / x) (1 / r ^ 2) r := by
    convert hinv.const_sub (1 / R₁) using 1; ring
  convert (hasDerivAt_darcyRadialPressure (α := α) (q := q) (R₁ := R₁) (p₁ := p₁) hR₁ hr).add
    (hsub.const_mul (c / (4 * Real.pi ^ 2))) using 1
  · ext x; simp only [Pi.add_apply, darcyRadialPressure_def]; ring
  · ring

/-- One-dimensional two-term Forchheimer radial pressure profile
`p(r) = (α q / (2π)) log (r / R₁) + (β q² / (4π²)) (1 / R₁ - 1 / r) + p₁`,
matching quadratic-in-rate radial production (`q ≥ 0`). -/
def forchheimerRadialPressure (α β q R₁ p₁ r : ℝ) : ℝ :=
  (α * q / (2 * Real.pi)) * Real.log (r / R₁) +
    (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / r) + p₁

/-- Defining formula for `forchheimerRadialPressure`. -/
theorem forchheimerRadialPressure_def (α β q R₁ p₁ r : ℝ) :
    forchheimerRadialPressure α β q R₁ p₁ r = (α * q / (2 * Real.pi)) * Real.log (r / R₁) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / r) + p₁ := by rw [forchheimerRadialPressure]

/-- At `r = R₁ ≠ 0`, `forchheimerRadialPressure` evaluates to `p₁`. -/
@[simp, grind =]
theorem forchheimerRadialPressure_self {α β q R₁ p₁ : ℝ} (hR₁ : R₁ ≠ 0) :
    forchheimerRadialPressure α β q R₁ p₁ R₁ = p₁ := by
  rw [forchheimerRadialPressure_def, div_self hR₁, Real.log_one]; ring

/-- When `β = 0`, `forchheimerRadialPressure` reduces to `darcyRadialPressure`. -/
@[simp]
theorem forchheimerRadialPressure_zero_beta (α q R₁ p₁ r : ℝ) :
    forchheimerRadialPressure α 0 q R₁ p₁ r = darcyRadialPressure α q R₁ p₁ r := by
  simp [forchheimerRadialPressure_def, darcyRadialPressure_def]

/-- Signed two-term Forchheimer radial pressure profile using `q * |q|` for arbitrary flow
direction `q ∈ ℝ` in `-p'(r) = α₁ v_r + β₁ v_r |v_r|`. -/
def forchheimerRadialPressureSigned (α β q R₁ p₁ r : ℝ) : ℝ :=
  (α * q / (2 * Real.pi)) * Real.log (r / R₁) +
    (β * (q * |q|) / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / r) + p₁

/-- Defining formula for `forchheimerRadialPressureSigned`. -/
theorem forchheimerRadialPressureSigned_def (α β q R₁ p₁ r : ℝ) :
    forchheimerRadialPressureSigned α β q R₁ p₁ r = (α * q / (2 * Real.pi)) * Real.log (r / R₁) +
      (β * (q * |q|) / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / r) + p₁ := by
  rw [forchheimerRadialPressureSigned]

/-- For production `0 ≤ q`, `forchheimerRadialPressureSigned` coincides with
`forchheimerRadialPressure`. -/
theorem forchheimerRadialPressureSigned_eq_of_nonneg {α β q R₁ p₁ r : ℝ} (hq : 0 ≤ q) :
    forchheimerRadialPressureSigned α β q R₁ p₁ r = forchheimerRadialPressure α β q R₁ p₁ r := by
  rw [forchheimerRadialPressureSigned_def, forchheimerRadialPressure_def, abs_of_nonneg hq, ← sq]

/-- At `r = R₁ ≠ 0`, `forchheimerRadialPressureSigned` evaluates to `p₁`. -/
@[simp, grind =]
theorem forchheimerRadialPressureSigned_self {α β q R₁ p₁ : ℝ} (hR₁ : R₁ ≠ 0) :
    forchheimerRadialPressureSigned α β q R₁ p₁ R₁ = p₁ := by
  rw [forchheimerRadialPressureSigned_def, div_self hR₁, Real.log_one]; ring

/-- When `β = 0`, `forchheimerRadialPressureSigned` reduces to `darcyRadialPressure`. -/
@[simp]
theorem forchheimerRadialPressureSigned_zero_beta (α q R₁ p₁ r : ℝ) :
    forchheimerRadialPressureSigned α 0 q R₁ p₁ r = darcyRadialPressure α q R₁ p₁ r := by
  simp [forchheimerRadialPressureSigned_def, darcyRadialPressure_def]

/-- Derivative of `forchheimerRadialPressure` away from `r = 0` (`R₁ ≠ 0`). -/
theorem hasDerivAt_forchheimerRadialPressure {α β q R₁ p₁ r : ℝ} (hR₁ : R₁ ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (forchheimerRadialPressure α β q R₁ p₁)
      (α * q / (2 * Real.pi * r) + β * q ^ 2 / (4 * Real.pi ^ 2 * r ^ 2)) r := by
  have heq : (fun x : ℝ ↦ (α * q / (2 * Real.pi)) * Real.log (x / R₁) +
      ((β * q ^ 2) / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / x) + p₁) =
      forchheimerRadialPressure α β q R₁ p₁ := by ext x; rw [forchheimerRadialPressure_def]
  exact heq ▸ hasDerivAt_darcy_add_inv (q := q) hR₁ hr

/-- Derivative via `deriv` for `forchheimerRadialPressure`. -/
theorem forchheimerRadialPressure_deriv {α β q R₁ p₁ r : ℝ} (hR₁ : R₁ ≠ 0) (hr : r ≠ 0) :
    deriv (forchheimerRadialPressure α β q R₁ p₁) r =
      α * q / (2 * Real.pi * r) + β * q ^ 2 / (4 * Real.pi ^ 2 * r ^ 2) :=
  (hasDerivAt_forchheimerRadialPressure hR₁ hr).deriv

/-- Derivative of `forchheimerRadialPressureSigned` away from `r = 0` (`R₁ ≠ 0`). -/
theorem hasDerivAt_forchheimerRadialPressureSigned {α β q R₁ p₁ r : ℝ} (hR₁ : R₁ ≠ 0)
    (hr : r ≠ 0) :
    HasDerivAt (forchheimerRadialPressureSigned α β q R₁ p₁)
      (α * q / (2 * Real.pi * r) + β * (q * |q|) / (4 * Real.pi ^ 2 * r ^ 2)) r := by
  have heq : (fun x : ℝ ↦ (α * q / (2 * Real.pi)) * Real.log (x / R₁) +
      ((β * (q * |q|)) / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / x) + p₁) =
      forchheimerRadialPressureSigned α β q R₁ p₁ := by
    ext x; rw [forchheimerRadialPressureSigned_def]
  exact heq ▸ hasDerivAt_darcy_add_inv (q := q) hR₁ hr

/-- `forchheimerRadialPressureSigned (α₁ / h) (β₁ / h²)` solves the two-term Forchheimer radial
ODE `-p'(r) = α₁ v_r(r) + β₁ v_r(r) |v_r(r)|` under inward flux `2π r h v_r(r) = -q`. -/
theorem forchheimer_radial_ode_solution {α₁ β₁ h q R₁ p₁ : ℝ}
    (hh : 0 < h) (hR₁ : R₁ ≠ 0) (v_r : ℝ → ℝ)
    (hv : ∀ r ∈ Ioi (0 : ℝ), 2 * Real.pi * r * h * v_r r = -q) :
    forchheimerRadialPressureSigned (α₁ / h) (β₁ / h ^ 2) q R₁ p₁ R₁ = p₁ ∧
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (forchheimerRadialPressureSigned (α₁ / h) (β₁ / h ^ 2) q R₁ p₁)
          (-(α₁ * v_r r + β₁ * (v_r r * |v_r r|))) r ∧
        -deriv (forchheimerRadialPressureSigned (α₁ / h) (β₁ / h ^ 2) q R₁ p₁) r =
          α₁ * v_r r + β₁ * (v_r r * |v_r r|) := by
  refine ⟨forchheimerRadialPressureSigned_self hR₁, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr; have hpi := Real.pi_ne_zero
  have hr_ne : r ≠ 0 := hr_pos.ne'; have hh_ne : h ≠ 0 := hh.ne'
  have hv_eq : v_r r = -q / (2 * Real.pi * r * h) := by have := hv r hr; field_simp; linarith
  have hv_abs : v_r r * |v_r r| = -(q * |q|) / (4 * Real.pi ^ 2 * r ^ 2 * h ^ 2) := by
    rw [hv_eq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi * r * h)]; ring
  have hrhs : -(α₁ * v_r r + β₁ * (v_r r * |v_r r|)) =
      (α₁ / h) * q / (2 * Real.pi * r) + (β₁ / h ^ 2) * (q * |q|) / (4 * Real.pi ^ 2 * r ^ 2) := by
    rw [hv_abs, hv_eq]; field_simp; ring
  have hhas := hrhs ▸ hasDerivAt_forchheimerRadialPressureSigned
    (α := α₁ / h) (β := β₁ / h ^ 2) (q := q) (p₁ := p₁) hR₁ hr_ne
  exact ⟨hhas, by rw [hhas.deriv, neg_neg]⟩

/-- Pressure drop formula for `forchheimerRadialPressure` between two nonzero radii `r₁, r₂`. -/
theorem forchheimerRadialPressure_drop {α β q R₁ p₁ r₁ r₂ : ℝ} (hR₁ : R₁ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hr₂ : r₂ ≠ 0) :
    forchheimerRadialPressure α β q R₁ p₁ r₂ - forchheimerRadialPressure α β q R₁ p₁ r₁ =
      (α * q / (2 * Real.pi)) * Real.log (r₂ / r₁) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / r₁ - 1 / r₂) := by
  rw [forchheimerRadialPressure_def, forchheimerRadialPressure_def, Real.log_div hr₂ hR₁,
    Real.log_div hr₁ hR₁, Real.log_div hr₂ hr₁]; ring

/-- Pressure drop formula for `forchheimerRadialPressureSigned` between nonzero radii `r₁, r₂`. -/
theorem forchheimerRadialPressureSigned_drop {α β q R₁ p₁ r₁ r₂ : ℝ} (hR₁ : R₁ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hr₂ : r₂ ≠ 0) :
    forchheimerRadialPressureSigned α β q R₁ p₁ r₂ -
        forchheimerRadialPressureSigned α β q R₁ p₁ r₁ =
      (α * q / (2 * Real.pi)) * Real.log (r₂ / r₁) +
        (β * (q * |q|) / (4 * Real.pi ^ 2)) * (1 / r₁ - 1 / r₂) := by
  rw [forchheimerRadialPressureSigned_def, forchheimerRadialPressureSigned_def,
    Real.log_div hr₂ hR₁, Real.log_div hr₁ hR₁, Real.log_div hr₂ hr₁]; ring

/-- Uniqueness of two-term Forchheimer radial ODE solutions on `(0, ∞)` anchored at `R₁ > 0`. -/
theorem forchheimer_radial_ode_unique {α β q R₁ : ℝ} (hR₁ : 0 < R₁) {p : ℝ → ℝ}
    (hp : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt p (α * q / (2 * Real.pi * r) + β * q ^ 2 / (4 * Real.pi ^ 2 * r ^ 2)) r) :
    ∀ r ∈ Ioi (0 : ℝ), p r = forchheimerRadialPressure α β q R₁ (p R₁) r :=
  eqOn_Ioi_of_hasDerivAt hR₁ hp (fun _ hr ↦ hasDerivAt_forchheimerRadialPressure hR₁.ne' hr.ne')
    (forchheimerRadialPressure_self hR₁.ne').symm

/-- Uniqueness of signed two-term Forchheimer radial ODE solutions `-p'(r) = α₁ v_r + β₁ v_r |v_r|`
under `2π r h v_r(r) = -q` on `(0, ∞)`. -/
theorem forchheimer_radial_ode_signed_unique {α₁ β₁ h q R₁ : ℝ} (hh : 0 < h) (hR₁ : 0 < R₁)
    (v_r : ℝ → ℝ) (hv : ∀ r ∈ Ioi (0 : ℝ), 2 * Real.pi * r * h * v_r r = -q) {p : ℝ → ℝ}
    (hp : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt p (-(α₁ * v_r r + β₁ * (v_r r * |v_r r|))) r) :
    ∀ r ∈ Ioi (0 : ℝ),
      p r = forchheimerRadialPressureSigned (α₁ / h) (β₁ / h ^ 2) q R₁ (p R₁) r :=
  eqOn_Ioi_of_hasDerivAt hR₁ hp (fun r hr ↦ ((forchheimer_radial_ode_solution (α₁ := α₁)
    (β₁ := β₁) hh hR₁.ne' (p₁ := p R₁) v_r hv).2 r hr).1)
    (forchheimerRadialPressureSigned_self hR₁.ne').symm

/-- Pressure drop identity `p(R₂) - p(R₁)` for any solution `p` of the two-term Forchheimer radial
ODE on `(0, ∞)`. -/
theorem forchheimer_pressure_drop_eq {α β q R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {p : ℝ → ℝ}
    (hp : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt p (α * q / (2 * Real.pi * r) + β * q ^ 2 / (4 * Real.pi ^ 2 * r ^ 2)) r) :
    p R₂ - p R₁ = (α * q / (2 * Real.pi)) * Real.log (R₂ / R₁) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R₁ - 1 / R₂) := by
  rw [forchheimer_radial_ode_unique hR₁ hp R₂ hR₂, forchheimerRadialPressure_def]; ring

end ForchheimerRadial

end Papers.arxiv_2203_10140

end

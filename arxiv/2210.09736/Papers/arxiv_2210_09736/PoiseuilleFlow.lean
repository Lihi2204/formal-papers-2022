module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rundong Zhou, Nicolas Grisouard, "Spectral
   solver for Cauchy problems in polar coordinates using discrete Hankel transforms",
   arXiv:2210.09736 (v4), https://arxiv.org/abs/2210.09736. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_09736.ErrorAndLaplacian

import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Impulse Start of a Poiseuille Pipe Flow

Formalization of Section 3.2 (`\label{sec:Poiseuille}`) of Rundong Zhou and Nicolas Grisouard,
*Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms*
(`arXiv:2210.09736v4`).

## Main declarations

* `poiseuilleSteady1D`, `poiseuilleSteady1D_unit_circle`, `laplacian_poiseuilleSteady1D`,
  `poiseuilleSteady1D_solves_steady_pde`, `fourierBesselCoeff_poiseuilleProfile`: classical
  stationary parabolic Poiseuille flow `u_∞(r) = ((1 - r^2) / 4) G Re`, steady PDE satisfaction,
  and exact `q = 0` Fourier–Bessel coefficient extraction.
* `poiseuilleMode1D`, `summable_poiseuilleMode1D`, `poiseuilleAnalytical1D`,
  `poiseuilleTrunc1D`, `poiseuilleAnalytical1D_unit_circle`, `poiseuilleTrunc1D_unit_circle`,
  `poiseuilleTrunc1D_solves_pde`, `tendsto_poiseuilleAnalytical1D_atTop`: exact analytical Bessel
  series for the 1-D impulse-started Poiseuille pipe flow (`\label{eq:poiseuille}`,
  `\label{eq:poiseuille_analytical}`), unconditional convergence, transient PDE verification, and
  `t → ∞` convergence to `u_∞`.
* `poiseuilleEulerStep`, `poiseuilleSteady2D`, `poiseuilleSteady2D_unit_circle`,
  `poiseuilleSteady2D_polar`, `poiseuilleSteady2D_conj`, `poiseuilleSteady2D_neg_conj`,
  `poiseuilleSteady2D_solves_pde`: forward-Euler operator-splitting step and exact 2-D steady
  velocity field for nonconstant pressure gradient `G = y = r sin θ`, `Re = 1`.

## Source correspondence

* `sections/example.tex` (`\label{sec:Poiseuille}`,
  `\label{eq:poiseuille}`, `\label{eq:poiseuille_analytical}`).

## Axioms

All declarations are proved from standard Lean axioms.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Laplacian InnerProductSpace

namespace Papers.arxiv_2210_09736

/-! ### 1. Stationary Parabolic Poiseuille Profile -/

/-- Classical stationary parabolic Poiseuille flow profile
`u_∞(z) = ((1 - ‖z‖^2) / 4) G Re` (`\label{sec:Poiseuille}`). -/
@[expose] def poiseuilleSteady1D (G Re : ℝ) (z : ℂ) : ℝ :=
  ((1 - ‖z‖ ^ 2) / 4) * (G * Re)

/-- Unapplied definition of `poiseuilleSteady1D`. -/
theorem poiseuilleSteady1D_def :
    poiseuilleSteady1D = fun (G Re : ℝ) (z : ℂ) ↦ ((1 - ‖z‖ ^ 2) / 4) * (G * Re) :=
  rfl

/-- Evaluation of `poiseuilleSteady1D`. -/
@[simp]
theorem poiseuilleSteady1D_apply (G Re : ℝ) (z : ℂ) :
    poiseuilleSteady1D G Re z = ((1 - ‖z‖ ^ 2) / 4) * (G * Re) :=
  rfl

/-- Stationary Poiseuille flow vanishes on the unit circle boundary `‖z‖ = 1`. -/
theorem poiseuilleSteady1D_unit_circle (G Re : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    poiseuilleSteady1D G Re z = 0 := by
  simp [poiseuilleSteady1D_apply, hz]

/-- Exact 2-D Laplacian `Δ u_∞(z) = -(G Re)` of the parabolic Poiseuille profile on `ℂ`. -/
theorem laplacian_poiseuilleSteady1D (G Re : ℝ) (z : ℂ) :
    Δ (poiseuilleSteady1D G Re) z = -(G * Re) := by
  let f₁ : ℂ → ℝ := fun _ ↦ (G * Re / 4 : ℝ)
  let f₂ : ℂ → ℝ := (G * Re / 4 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2
  have hrew : poiseuilleSteady1D G Re = f₁ - f₂ := by
    ext w
    simp only [poiseuilleSteady1D_apply, Pi.sub_apply, Pi.smul_apply, f₁, f₂, smul_eq_mul]
    ring
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hcd1 : ContDiffAt ℝ 2 f₁ z := contDiffAt_const
  have hcd2 : ContDiffAt ℝ 2 f₂ z :=
    ((contDiff_norm_sq (E := ℂ) ℝ).contDiffAt.of_le h2le).const_smul (G * Re / 4 : ℝ)
  rw [hrew, hcd1.laplacian_sub hcd2,
    InnerProductSpace.laplacian_smul _ ((contDiff_norm_sq (E := ℂ) ℝ).contDiffAt.of_le h2le),
    TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
  have hconst : Δ f₁ z = 0 := congrFun InnerProductSpace.laplacian_const z
  rw [hconst]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Stationary Poiseuille flow solves the steady-state PDE `G + Re⁻¹ Δ u_∞ = 0` for `Re ≠ 0`. -/
theorem poiseuilleSteady1D_solves_steady_pde (G : ℝ) {Re : ℝ} (hRe : Re ≠ 0) (z : ℂ) :
    G + Re⁻¹ * Δ (poiseuilleSteady1D G Re) z = 0 := by
  rw [laplacian_poiseuilleSteady1D]
  field_simp [hRe]
  ring

/-- Exact `q = 0` Fourier–Bessel coefficient `a_{0, k} = 2 / (k_{0, k}^3 J_1(k_{0, k}))`
of the parabolic profile `(1 - r^2) / 4` (`\label{eq:poiseuille_analytical}`). -/
theorem fourierBesselCoeff_poiseuilleProfile {k : ℕ} (hk : 1 ≤ k) :
    fourierBesselCoeff 0 (fun r ↦ (1 - r ^ 2) / 4) k =
      2 / (Real.besselJZero k ^ 3 * Real.besselJ 1 (Real.besselJZero k)) := by
  rw [fourierBesselCoeff_apply]
  simp only [Nat.cast_zero, zero_add, Real.besselJNatZero_zero_eq_besselJZero,
    Real.integral_poiseuille_profile_mul_besselJ_zero hk]
  have hJ1 : Real.besselJ 1 (Real.besselJZero k) ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 hk
    rwa [Nat.cast_zero, zero_add, Real.besselJNatZero_zero_eq_besselJZero] at h
  have hk_pos : 0 < Real.besselJZero k := Real.besselJZero_pos hk
  field_simp [hJ1, hk_pos.ne']

/-! ### 2. Analytical 1-D Impulse-Started Poiseuille Series -/

/-- Single radial Bessel mode
`2 (J_0(k_{0, i} ‖z‖) / (k_{0, i}^3 J_1(k_{0, i}))) exp(-k_{0, i}^2 t / Re) (G Re)`
of the impulse-started Poiseuille flow (`\label{eq:poiseuille_analytical}`). -/
@[expose] def poiseuilleMode1D (G Re t : ℝ) (i : ℕ) (z : ℂ) : ℝ :=
  2 * Real.besselJ 0 (Real.besselJZero i * ‖z‖) /
      (Real.besselJZero i ^ 3 * Real.besselJ 1 (Real.besselJZero i)) *
    Real.exp (-(Real.besselJZero i ^ 2 * t / Re)) * (G * Re)

/-- Unapplied definition of `poiseuilleMode1D`. -/
theorem poiseuilleMode1D_def :
    poiseuilleMode1D = fun (G Re t : ℝ) (i : ℕ) (z : ℂ) ↦
      2 * Real.besselJ 0 (Real.besselJZero i * ‖z‖) /
          (Real.besselJZero i ^ 3 * Real.besselJ 1 (Real.besselJZero i)) *
        Real.exp (-(Real.besselJZero i ^ 2 * t / Re)) * (G * Re) :=
  rfl

/-- Evaluation of `poiseuilleMode1D`. -/
@[simp]
theorem poiseuilleMode1D_apply (G Re t : ℝ) (i : ℕ) (z : ℂ) :
    poiseuilleMode1D G Re t i z =
      2 * Real.besselJ 0 (Real.besselJZero i * ‖z‖) /
          (Real.besselJZero i ^ 3 * Real.besselJ 1 (Real.besselJZero i)) *
        Real.exp (-(Real.besselJZero i ^ 2 * t / Re)) * (G * Re) :=
  rfl

private lemma three_quarter_mul_le_besselJZero {m : ℕ} (hm : 1 ≤ m) :
    (3 / 4 : ℝ) * (m : ℝ) ≤ Real.besselJZero m := by
  have h := Real.sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_zero hm
  rw [Real.besselJNatZero_zero_eq_besselJZero, sq (0 : ℝ), mul_zero, add_zero] at h
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnonneg : 0 ≤ (m : ℝ) - 1 / 4 := by linarith
  rw [Real.sqrt_sq hnonneg] at h
  linarith

private lemma abs_poiseuilleMode1D_le {G Re t : ℝ} (hRe : 0 < Re) (ht : 0 ≤ t)
    {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    |poiseuilleMode1D G Re t m z| ≤
      (32 * |G * Re| / (9 * Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)|)) *
        Real.exp (-(Real.besselJZero 1 ^ 2 * t / Re)) * (1 / ((m : ℝ) ^ (2 : ℕ))) := by
  rw [poiseuilleMode1D_apply, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hk1_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have hkm_pos : 0 < Real.besselJZero m := Real.besselJZero_pos hm
  have hJ1_1_ne : Real.besselJ 1 (Real.besselJZero 1) ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 le_rfl
    rwa [Nat.cast_zero, zero_add, Real.besselJNatZero_zero_eq_besselJZero] at h
  have hJ1_m_ne : Real.besselJ 1 (Real.besselJZero m) ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 hm
    rwa [Nat.cast_zero, zero_add, Real.besselJNatZero_zero_eq_besselJZero] at h
  have hJ1_bound :
      Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| / Real.besselJZero m ≤
        |Real.besselJ 1 (Real.besselJZero m)| :=
    Real.abs_besselJ_one_besselJZero_ge hm
  have hkm_ge : (3 / 4 : ℝ) * (m : ℝ) ≤ Real.besselJZero m := three_quarter_mul_le_besselJZero hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hJ0_le : |Real.besselJ 0 (Real.besselJZero m * ‖z‖)| ≤ 1 :=
    Real.abs_besselJ_zero_le_one _
  have hdenom_ge :
      (9 / 16 : ℝ) * Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| * (m : ℝ) ^ 2 ≤
        Real.besselJZero m ^ 3 * |Real.besselJ 1 (Real.besselJZero m)| := by
    have h1 : Real.besselJZero m ^ 3 *
        (Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| / Real.besselJZero m) ≤
        Real.besselJZero m ^ 3 * |Real.besselJ 1 (Real.besselJZero m)| :=
      mul_le_mul_of_nonneg_left hJ1_bound (pow_nonneg hkm_pos.le 3)
    have h2 : Real.besselJZero m ^ 3 *
        (Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| / Real.besselJZero m) =
        Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| * Real.besselJZero m ^ 2 := by
      field_simp [hkm_pos.ne']
    have h3 : ((3 / 4 : ℝ) * (m : ℝ)) ^ 2 ≤ Real.besselJZero m ^ 2 := by nlinarith
    have h4 : 0 < Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| :=
      mul_pos hk1_pos (abs_pos.mpr hJ1_1_ne)
    nlinarith
  have hexp_le : Real.exp (-(Real.besselJZero m ^ 2 * t / Re)) ≤
      Real.exp (-(Real.besselJZero 1 ^ 2 * t / Re)) := by
    refine Real.exp_le_exp.mpr ?_
    have hk_le : Real.besselJZero 1 ≤ Real.besselJZero m :=
      Real.strictMono_besselJZero.monotone hm
    have hsq : Real.besselJZero 1 ^ 2 ≤ Real.besselJZero m ^ 2 := by nlinarith
    have hmul : Real.besselJZero 1 ^ 2 * t ≤ Real.besselJZero m ^ 2 * t :=
      mul_le_mul_of_nonneg_right hsq ht
    have hdiv : Real.besselJZero 1 ^ 2 * t / Re ≤ Real.besselJZero m ^ 2 * t / Re :=
      div_le_div_of_nonneg_right hmul hRe.le
    linarith
  have hfrac : 2 * |Real.besselJ 0 (Real.besselJZero m * ‖z‖)| /
      (|Real.besselJZero m ^ 3| * |Real.besselJ 1 (Real.besselJZero m)|) ≤
      2 / ((9 / 16 : ℝ) * Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| *
        (m : ℝ) ^ 2) := by
    rw [abs_of_pos (pow_pos hkm_pos 3)]
    have hnum : 2 * |Real.besselJ 0 (Real.besselJZero m * ‖z‖)| ≤ 2 := by linarith
    have hlo_pos : 0 < (9 / 16 : ℝ) * Real.besselJZero 1 *
        |Real.besselJ 1 (Real.besselJZero 1)| * (m : ℝ) ^ 2 := by
      have h4 : 0 < Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| :=
        mul_pos hk1_pos (abs_pos.mpr hJ1_1_ne)
      positivity
    exact div_le_div₀ (by norm_num) hnum hlo_pos hdenom_ge
  rw [abs_of_pos (Real.exp_pos _)]
  have hprod : (2 * |Real.besselJ 0 (Real.besselJZero m * ‖z‖)| /
      (|Real.besselJZero m ^ 3| * |Real.besselJ 1 (Real.besselJZero m)|)) *
      Real.exp (-(Real.besselJZero m ^ 2 * t / Re)) * |G * Re| ≤
      (2 / ((9 / 16 : ℝ) * Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)| *
        (m : ℝ) ^ 2)) * Real.exp (-(Real.besselJZero 1 ^ 2 * t / Re)) * |G * Re| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul hfrac hexp_le (Real.exp_pos _).le (by positivity)
  refine hprod.trans_eq ?_
  have hk1_ne : Real.besselJZero 1 ≠ 0 := hk1_pos.ne'
  have hJ1_abs_ne : |Real.besselJ 1 (Real.besselJZero 1)| ≠ 0 := abs_ne_zero.mpr hJ1_1_ne
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  field_simp [hk1_ne, hJ1_abs_ne, hm_ne]
  ring

/-- Unconditional summability of the 1-D Poiseuille Bessel series for all `0 < Re`, `0 ≤ t`,
and `z : ℂ` (`\label{eq:poiseuille_analytical}`). -/
theorem summable_poiseuilleMode1D (G : ℝ) {Re t : ℝ} (hRe : 0 < Re) (ht : 0 ≤ t) (z : ℂ) :
    Summable (fun i : ℕ ↦ poiseuilleMode1D G Re t (i + 1) z) := by
  set C : ℝ :=
    (32 * |G * Re| / (9 * Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)|)) *
      Real.exp (-(Real.besselJZero 1 ^ 2 * t / Re))
  have hp : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) ^ (2 : ℕ))) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun i : ℕ ↦ 1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
    (summable_nat_add_iff 1).mpr hp
  have hdom : Summable (fun i : ℕ ↦ C * (1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ)))) :=
    hshift.mul_left C
  refine Summable.of_norm_bounded hdom fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_poiseuilleMode1D_le hRe ht (by omega) z

/-- Exact analytical 1-D impulse-started Poiseuille pipe flow velocity
`u(z, t) = [ (1 - ‖z‖^2)/4 - 2 ∑_{i=1}^∞ (J_0(k_{0, i} ‖z‖) / (k_{0, i}^3 J_1(k_{0, i})))`
`exp(-k_{0, i}^2 t / Re) ] G Re` (`\label{eq:poiseuille_analytical}`). -/
@[expose] def poiseuilleAnalytical1D (G Re t : ℝ) (z : ℂ) : ℝ :=
  poiseuilleSteady1D G Re z - ∑' i : ℕ, poiseuilleMode1D G Re t (i + 1) z

/-- Unapplied definition of `poiseuilleAnalytical1D`. -/
theorem poiseuilleAnalytical1D_def :
    poiseuilleAnalytical1D = fun (G Re t : ℝ) (z : ℂ) ↦
      poiseuilleSteady1D G Re z - ∑' i : ℕ, poiseuilleMode1D G Re t (i + 1) z :=
  rfl

/-- Evaluation of `poiseuilleAnalytical1D`. -/
@[simp]
theorem poiseuilleAnalytical1D_apply (G Re t : ℝ) (z : ℂ) :
    poiseuilleAnalytical1D G Re t z =
      poiseuilleSteady1D G Re z - ∑' i : ℕ, poiseuilleMode1D G Re t (i + 1) z :=
  rfl

/-- `N`-mode spectral truncation of `poiseuilleAnalytical1D`. -/
@[expose] def poiseuilleTrunc1D (N : ℕ) (G Re t : ℝ) (z : ℂ) : ℝ :=
  poiseuilleSteady1D G Re z - ∑ i ∈ Finset.range N, poiseuilleMode1D G Re t (i + 1) z

/-- Unapplied definition of `poiseuilleTrunc1D`. -/
theorem poiseuilleTrunc1D_def :
    poiseuilleTrunc1D = fun (N : ℕ) (G Re t : ℝ) (z : ℂ) ↦
      poiseuilleSteady1D G Re z - ∑ i ∈ Finset.range N, poiseuilleMode1D G Re t (i + 1) z :=
  rfl

/-- Evaluation of `poiseuilleTrunc1D`. -/
@[simp]
theorem poiseuilleTrunc1D_apply (N : ℕ) (G Re t : ℝ) (z : ℂ) :
    poiseuilleTrunc1D N G Re t z =
      poiseuilleSteady1D G Re z - ∑ i ∈ Finset.range N, poiseuilleMode1D G Re t (i + 1) z :=
  rfl

/-- `poiseuilleAnalytical1D` satisfies the homogeneous Dirichlet boundary condition `u = 0` on
the unit circle `‖z‖ = 1` (`\label{eq:poiseuille}`). -/
theorem poiseuilleAnalytical1D_unit_circle (G Re t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    poiseuilleAnalytical1D G Re t z = 0 := by
  have hmode : ∀ i : ℕ, poiseuilleMode1D G Re t (i + 1) z = 0 := fun i ↦ by
    rw [poiseuilleMode1D_apply, hz, mul_one, Real.besselJ_besselJZero (by omega)]
    ring
  rw [poiseuilleAnalytical1D_apply, poiseuilleSteady1D_unit_circle G Re hz]
  simp only [hmode, tsum_zero, sub_self]

/-- Homogeneous Dirichlet boundary condition for `poiseuilleTrunc1D` on `‖z‖ = 1`. -/
theorem poiseuilleTrunc1D_unit_circle (N : ℕ) (G Re t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    poiseuilleTrunc1D N G Re t z = 0 := by
  have hmode : ∀ i : ℕ, poiseuilleMode1D G Re t (i + 1) z = 0 := fun i ↦ by
    rw [poiseuilleMode1D_apply, hz, mul_one, Real.besselJ_besselJZero (by omega)]
    ring
  rw [poiseuilleTrunc1D_apply, poiseuilleSteady1D_unit_circle G Re hz]
  simp only [hmode, Finset.sum_const_zero, sub_self]

private lemma besselJRadial_zero_eq_besselJ_zero (t : ℝ) :
    Real.besselJRadial 0 t = Real.besselJ 0 t := by
  rw [Real.besselJRadial_def, Real.besselJ_eq_rpow_mul_besselJOrderReduced]
  simp

private lemma poiseuilleMode1D_eq_diskEigenmode_re (G Re t : ℝ) (i : ℕ) (z : ℂ) :
    (poiseuilleMode1D G Re t (i + 1) z : ℂ) =
      ((2 * (G * Re) /
          (Real.besselJZero (i + 1) ^ 3 * Real.besselJ 1 (Real.besselJZero (i + 1))) *
        Real.exp (-(Real.besselJZero (i + 1) ^ 2 * t / Re)) : ℝ) : ℂ) *
        diskEigenmode 0 (i + 1) z := by
  rw [diskEigenmode_apply]
  simp only [le_refl, ↓reduceIte, Int.natAbs_zero, pow_zero, one_mul, Nat.cast_zero,
    besselZeroAbs_apply, Real.besselJNatZero_zero_eq_besselJZero,
    besselJRadial_zero_eq_besselJ_zero]
  rw [poiseuilleMode1D_apply]
  push_cast
  ring

private lemma laplacian_poiseuilleMode1D (G Re t : ℝ) (i : ℕ) (z : ℂ) :
    Δ (fun w : ℂ ↦ (poiseuilleMode1D G Re t (i + 1) w : ℂ)) z =
      -((Real.besselJZero (i + 1) : ℂ) ^ 2) * (poiseuilleMode1D G Re t (i + 1) z : ℂ) := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  set c : ℂ :=
    ((2 * (G * Re) /
        (Real.besselJZero (i + 1) ^ 3 * Real.besselJ 1 (Real.besselJZero (i + 1))) *
      Real.exp (-(Real.besselJZero (i + 1) ^ 2 * t / Re)) : ℝ) : ℂ)
  have hfun : (fun w : ℂ ↦ (poiseuilleMode1D G Re t (i + 1) w : ℂ)) =
      c • diskEigenmode 0 (i + 1) := by
    ext w
    exact poiseuilleMode1D_eq_diskEigenmode_re G Re t i w
  rw [hfun,
    InnerProductSpace.laplacian_smul _ ((contDiff_diskEigenmode 0 (i + 1)).contDiffAt.of_le h2le),
    laplacian_diskEigenmode, smul_eq_mul,
    poiseuilleMode1D_eq_diskEigenmode_re G Re t i z,
    besselZeroAbs_apply, Int.natAbs_zero, Real.besselJNatZero_zero_eq_besselJZero]
  dsimp only [c]
  ring

private lemma hasDerivAt_finset_sum_pois {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (f' : ι → ℂ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u : ℝ ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma contDiff_finset_sum_pois {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma laplacian_ofReal_norm_sq (z : ℂ) :
    Δ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z = 4 := by
  have hcd : ContDiff ℝ ∞ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := ∞)).comp (contDiff_norm_sq (E := ℂ) ℝ)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
    ((hcd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) z)]
  have hfd : ∀ w : ℂ, fderiv ℝ (fun u : ℂ ↦ ((‖u‖ ^ 2 : ℝ) : ℂ)) w =
      Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ w) := by
    intro w
    have hc := Complex.ofRealCLM.hasFDerivAt.comp w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    exact_mod_cast hc.fderiv
  have hfd1 : (fun w : ℂ ↦ fderiv ℝ (fun u : ℂ ↦ ((‖u‖ ^ 2 : ℝ) : ℂ)) w 1) =
      fun w : ℂ ↦ (2 : ℂ) * (w.re : ℂ) := by
    ext w
    rw [hfd w]
    simp [Complex.inner, mul_comm]
  have hfdI : (fun w : ℂ ↦ fderiv ℝ (fun u : ℂ ↦ ((‖u‖ ^ 2 : ℝ) : ℂ)) w Complex.I) =
      fun w : ℂ ↦ (2 : ℂ) * (w.im : ℂ) := by
    ext w
    rw [hfd w]
    simp [Complex.inner, mul_comm]
  rw [hfd1, hfdI]
  have hre : HasFDerivAt (fun w : ℂ ↦ (2 : ℂ) * (w.re : ℂ))
      ((2 : ℂ) • (Complex.ofRealCLM.comp Complex.reCLM)) z :=
    (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.const_mul (2 : ℂ)
  have him : HasFDerivAt (fun w : ℂ ↦ (2 : ℂ) * (w.im : ℂ))
      ((2 : ℂ) • (Complex.ofRealCLM.comp Complex.imCLM)) z :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.const_mul (2 : ℂ)
  rw [hre.fderiv, him.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.one_re, smul_eq_mul, Complex.imCLM_apply, Complex.I_im]
  norm_num

/-- Exact transient PDE verification `\partial_t u_N = G + Re⁻¹ \nabla^2 u_N` for the `N`-mode
Poiseuille solution (`\label{eq:poiseuille}`, `\label{eq:poiseuille_analytical}`). -/
theorem poiseuilleTrunc1D_solves_pde (N : ℕ) (G : ℝ) {Re : ℝ} (hRe : Re ≠ 0) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s ↦ (poiseuilleTrunc1D N G Re s z : ℂ))
      ((G : ℂ) + ((Re : ℂ)⁻¹) * Δ (fun w ↦ (poiseuilleTrunc1D N G Re t w : ℂ)) z) t := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hmode_deriv : ∀ i : ℕ,
      HasDerivAt (fun s : ℝ ↦ (poiseuilleMode1D G Re s (i + 1) z : ℂ))
        ((-(Real.besselJZero (i + 1) : ℂ) ^ 2 / (Re : ℂ)) *
          (poiseuilleMode1D G Re t (i + 1) z : ℂ)) t := by
    intro i
    set α : ℝ := 2 * Real.besselJ 0 (Real.besselJZero (i + 1) * ‖z‖) /
      (Real.besselJZero (i + 1) ^ 3 * Real.besselJ 1 (Real.besselJZero (i + 1))) * (G * Re)
    set lam : ℝ := Real.besselJZero (i + 1) ^ 2 / Re
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id' t).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ ↦ α * Real.exp (-lam * s))
        (α * (Real.exp (-lam * t) * (-lam))) t :=
      ((Real.hasDerivAt_exp (-lam * t)).comp t hlin).const_mul α
    have hc : HasDerivAt (fun s : ℝ ↦ ((α * Real.exp (-lam * s) : ℝ) : ℂ))
        (((α * (Real.exp (-lam * t) * (-lam)) : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hexp
    have hrew : (fun s : ℝ ↦ ((α * Real.exp (-lam * s) : ℝ) : ℂ)) =
        fun s : ℝ ↦ (poiseuilleMode1D G Re s (i + 1) z : ℂ) := by
      ext s
      rw [poiseuilleMode1D_apply]
      congr 1
      dsimp only [α, lam]
      ring
    rw [hrew] at hc
    refine hc.congr_deriv ?_
    rw [poiseuilleMode1D_apply]
    dsimp only [α, lam]
    push_cast
    ring
  have hsum_deriv : HasDerivAt
      (fun s : ℝ ↦ ∑ i ∈ Finset.range N, (poiseuilleMode1D G Re s (i + 1) z : ℂ))
      (∑ i ∈ Finset.range N,
        (-(Real.besselJZero (i + 1) : ℂ) ^ 2 / (Re : ℂ)) *
          (poiseuilleMode1D G Re t (i + 1) z : ℂ)) t :=
    hasDerivAt_finset_sum_pois (Finset.range N) _ _ t fun i _ ↦ hmode_deriv i
  have hfull_deriv : HasDerivAt (fun s : ℝ ↦ (poiseuilleTrunc1D N G Re s z : ℂ))
      (0 - ∑ i ∈ Finset.range N,
        (-(Real.besselJZero (i + 1) : ℂ) ^ 2 / (Re : ℂ)) *
          (poiseuilleMode1D G Re t (i + 1) z : ℂ)) t := by
    have hrew : (fun s : ℝ ↦ (poiseuilleTrunc1D N G Re s z : ℂ)) =
        fun s : ℝ ↦ (poiseuilleSteady1D G Re z : ℂ) -
          ∑ i ∈ Finset.range N, (poiseuilleMode1D G Re s (i + 1) z : ℂ) := by
      ext s
      rw [poiseuilleTrunc1D_apply]
      push_cast
      rfl
    rw [hrew]
    exact (hasDerivAt_const t (poiseuilleSteady1D G Re z : ℂ)).sub hsum_deriv
  let s₁ : ℂ → ℂ := fun _ ↦ ((G * Re / 4 : ℝ) : ℂ)
  let s₂ : ℂ → ℂ := ((G * Re / 4 : ℝ) : ℂ) • fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)
  have hs_eq : (fun w : ℂ ↦ (poiseuilleSteady1D G Re w : ℂ)) = s₁ - s₂ := by
    ext w
    simp only [poiseuilleSteady1D_apply, Pi.sub_apply, Pi.smul_apply, s₁, s₂, smul_eq_mul]
    push_cast
    ring
  have hs₁_cd : ContDiff ℝ ∞ s₁ := contDiff_const
  have hnorm_c : ContDiff ℝ ∞ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := ∞)).comp (contDiff_norm_sq (E := ℂ) ℝ)
  have hs₂_cd : ContDiff ℝ ∞ s₂ := contDiff_const.mul hnorm_c
  have hsteady_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ (poiseuilleSteady1D G Re w : ℂ)) := by
    rw [hs_eq]
    exact hs₁_cd.sub hs₂_cd
  have hmode_cd : ∀ i : ℕ, ContDiff ℝ ∞ (fun w : ℂ ↦ (poiseuilleMode1D G Re t (i + 1) w : ℂ)) := by
    intro i
    rw [show (fun w : ℂ ↦ (poiseuilleMode1D G Re t (i + 1) w : ℂ)) =
        ((2 * (G * Re) /
            (Real.besselJZero (i + 1) ^ 3 * Real.besselJ 1 (Real.besselJZero (i + 1))) *
          Real.exp (-(Real.besselJZero (i + 1) ^ 2 * t / Re)) : ℝ) : ℂ) •
          diskEigenmode 0 (i + 1) from
      funext fun w ↦ poiseuilleMode1D_eq_diskEigenmode_re G Re t i w]
    exact contDiff_const.mul (contDiff_diskEigenmode 0 (i + 1))
  have hsum_cd : ContDiff ℝ ∞
      (fun w : ℂ ↦ ∑ i ∈ Finset.range N, (poiseuilleMode1D G Re t (i + 1) w : ℂ)) :=
    contDiff_finset_sum_pois (Finset.range N) _ fun i _ ↦ hmode_cd i
  have hlap_steady : Δ (fun w : ℂ ↦ (poiseuilleSteady1D G Re w : ℂ)) z = -((G * Re : ℝ) : ℂ) := by
    rw [hs_eq, (hs₁_cd.contDiffAt.of_le h2le).laplacian_sub (hs₂_cd.contDiffAt.of_le h2le),
      congrFun InnerProductSpace.laplacian_const z]
    dsimp only [s₂]
    rw [InnerProductSpace.laplacian_smul _ (hnorm_c.contDiffAt.of_le h2le),
      laplacian_ofReal_norm_sq]
    simp only [Pi.zero_apply, smul_eq_mul]
    push_cast
    ring
  have hlap_sum : ∀ (s : Finset ℕ) (w : ℂ),
      Δ (fun u : ℂ ↦ ∑ i ∈ s, (poiseuilleMode1D G Re t (i + 1) u : ℂ)) w =
      ∑ i ∈ s, Δ (fun u : ℂ ↦ (poiseuilleMode1D G Re t (i + 1) u : ℂ)) w := by
    intro s w
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact congrFun InnerProductSpace.laplacian_const w
    | @insert i s hi ih =>
      have hsplit : (fun u : ℂ ↦ ∑ k ∈ insert i s, (poiseuilleMode1D G Re t (k + 1) u : ℂ)) =
          (fun u : ℂ ↦ (poiseuilleMode1D G Re t (i + 1) u : ℂ)) +
          (fun u : ℂ ↦ ∑ k ∈ s, (poiseuilleMode1D G Re t (k + 1) u : ℂ)) :=
        funext fun u ↦ Finset.sum_insert hi
      have hscd : ContDiff ℝ ∞ (fun u : ℂ ↦ ∑ k ∈ s, (poiseuilleMode1D G Re t (k + 1) u : ℂ)) :=
        contDiff_finset_sum_pois s _ fun k _ ↦ hmode_cd k
      rw [hsplit, ((hmode_cd i).contDiffAt.of_le h2le).laplacian_add (hscd.contDiffAt.of_le h2le),
        ih, Finset.sum_insert hi]
  let u₁ : ℂ → ℂ := fun w ↦ (poiseuilleSteady1D G Re w : ℂ)
  let u₂ : ℂ → ℂ := fun w ↦ ∑ i ∈ Finset.range N, (poiseuilleMode1D G Re t (i + 1) w : ℂ)
  have hlap_trunc : Δ (fun w : ℂ ↦ (poiseuilleTrunc1D N G Re t w : ℂ)) z =
      -((G * Re : ℝ) : ℂ) -
        ∑ i ∈ Finset.range N,
          (-((Real.besselJZero (i + 1) : ℂ) ^ 2) * (poiseuilleMode1D G Re t (i + 1) z : ℂ)) := by
    have hsplit : (fun w : ℂ ↦ (poiseuilleTrunc1D N G Re t w : ℂ)) = u₁ - u₂ := by
      ext w
      simp only [poiseuilleTrunc1D_apply, Pi.sub_apply, u₁, u₂]
      push_cast
      rfl
    rw [hsplit, (hsteady_cd.contDiffAt.of_le h2le).laplacian_sub (hsum_cd.contDiffAt.of_le h2le),
      hlap_steady, hlap_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ laplacian_poiseuilleMode1D G Re t i z)
  refine hfull_deriv.congr_deriv ?_
  rw [hlap_trunc]
  have hRec : (Re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRe
  calc
    0 - ∑ i ∈ Finset.range N,
          (-(Real.besselJZero (i + 1) : ℂ) ^ 2 / (Re : ℂ)) *
            (poiseuilleMode1D G Re t (i + 1) z : ℂ) =
      ((G : ℂ) + ((Re : ℂ)⁻¹) * (-((G * Re : ℝ) : ℂ))) -
        ((Re : ℂ)⁻¹) * ∑ i ∈ Finset.range N,
          (-((Real.besselJZero (i + 1) : ℂ) ^ 2) * (poiseuilleMode1D G Re t (i + 1) z : ℂ)) := by
      rw [Finset.mul_sum]
      push_cast
      have hcancel : (G : ℂ) + ((Re : ℂ)⁻¹) * (-((G : ℂ) * (Re : ℂ))) = 0 := by
        field_simp [hRec]
        ring
      rw [hcancel]
      refine congrArg (0 - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      field_simp [hRec]
    _ = (G : ℂ) + ((Re : ℂ)⁻¹) *
          (-((G * Re : ℝ) : ℂ) -
            ∑ i ∈ Finset.range N,
              (-((Real.besselJZero (i + 1) : ℂ) ^ 2) *
                (poiseuilleMode1D G Re t (i + 1) z : ℂ))) := by
      ring

/-- Steady-state limit `lim_{t → ∞} u(z, t) = ((1 - ‖z‖^2)/4) G Re` of the 1-D impulse-started
Poiseuille flow for `0 < Re` (`\label{sec:Poiseuille}`). -/
theorem tendsto_poiseuilleAnalytical1D_atTop (G : ℝ) {Re : ℝ} (hRe : 0 < Re) (z : ℂ) :
    Tendsto (fun t ↦ poiseuilleAnalytical1D G Re t z) atTop (𝓝 (poiseuilleSteady1D G Re z)) := by
  set K : ℝ :=
    (32 * |G * Re| / (9 * Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)|)) *
      ∑' i : ℕ, 1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ))
  have hp : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) ^ (2 : ℕ))) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun i : ℕ ↦ 1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
    (summable_nat_add_iff 1).mpr hp
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖poiseuilleAnalytical1D G Re t z - poiseuilleSteady1D G Re z‖ ≤
        K * Real.exp (-(Real.besselJZero 1 ^ 2 / Re) * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, poiseuilleAnalytical1D_apply, sub_sub_cancel_left, abs_neg]
    set C : ℝ :=
      (32 * |G * Re| / (9 * Real.besselJZero 1 * |Real.besselJ 1 (Real.besselJZero 1)|)) *
        Real.exp (-(Real.besselJZero 1 ^ 2 * t / Re))
    have hC_nonneg : 0 ≤ C := by
      have hk1 : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
      have hJ1 : Real.besselJ 1 (Real.besselJZero 1) ≠ 0 := by
        have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 le_rfl
        rwa [Nat.cast_zero, zero_add, Real.besselJNatZero_zero_eq_besselJZero] at h
      have hJ1_abs : 0 < |Real.besselJ 1 (Real.besselJZero 1)| := abs_pos.mpr hJ1
      positivity
    have hdom : Summable (fun i : ℕ ↦ C * (1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ)))) :=
      hshift.mul_left C
    have hle : ∀ i : ℕ,
        ‖poiseuilleMode1D G Re t (i + 1) z‖ ≤ C * (1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := fun i ↦ by
      rw [Real.norm_eq_abs]
      exact abs_poiseuilleMode1D_le hRe ht (by omega) z
    have hsum_norm : Summable (fun i : ℕ ↦ ‖poiseuilleMode1D G Re t (i + 1) z‖) :=
      hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    calc
      |∑' i : ℕ, poiseuilleMode1D G Re t (i + 1) z| ≤
          ∑' i : ℕ, ‖poiseuilleMode1D G Re t (i + 1) z‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' i : ℕ, C * (1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := hsum_norm.tsum_le_tsum hle hdom
      _ = C * ∑' i : ℕ, 1 / (((i + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := tsum_mul_left
      _ = K * Real.exp (-(Real.besselJZero 1 ^ 2 / Re) * t) := by
        dsimp only [C, K]
        have harg : -(Real.besselJZero 1 ^ 2 * t / Re) = -(Real.besselJZero 1 ^ 2 / Re) * t := by
          ring
        rw [harg]
        ring
  have hdecay : Tendsto (fun t : ℝ ↦ K * Real.exp (-(Real.besselJZero 1 ^ 2 / Re) * t))
      atTop (𝓝 0) := by
    have hk1 : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
    have hrate : 0 < Real.besselJZero 1 ^ 2 / Re := by positivity
    have hlim : Tendsto (fun t : ℝ ↦ -(Real.besselJZero 1 ^ 2 / Re) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlim)
  have hzero : Tendsto (fun t ↦ poiseuilleAnalytical1D G Re t z - poiseuilleSteady1D G Re z)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hdecay (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  have hadd := hzero.add_const (poiseuilleSteady1D G Re z)
  simpa only [sub_add_cancel, zero_add] using hadd

/-! ### 3. Operator-Splitting Step and Exact 2-D Steady Profile -/

/-- Operator-splitting time step with exact viscous diffusion `psiInt` and forward-Euler
constant pressure gradient forcing `\Delta u = G \Delta t` (`\label{sec:Poiseuille}`). -/
@[expose] def poiseuilleEulerStep (G Re dt : ℝ) (N : ℕ) (a : ℤ → ℕ → ℂ) (z : ℂ) : ℂ :=
  psiInt N a Re⁻¹ dt z + (G * dt : ℂ)

/-- Unapplied definition of `poiseuilleEulerStep`. -/
theorem poiseuilleEulerStep_def :
    poiseuilleEulerStep = fun (G Re dt : ℝ) (N : ℕ) (a : ℤ → ℕ → ℂ) (z : ℂ) ↦
      psiInt N a Re⁻¹ dt z + (G * dt : ℂ) :=
  rfl

/-- Evaluation of `poiseuilleEulerStep`. -/
@[simp]
theorem poiseuilleEulerStep_apply (G Re dt : ℝ) (N : ℕ) (a : ℤ → ℕ → ℂ) (z : ℂ) :
    poiseuilleEulerStep G Re dt N a z = psiInt N a Re⁻¹ dt z + (G * dt : ℂ) :=
  rfl

/-- Exact 2-D steady Poiseuille velocity profile `u(x, y) = (1 / 8) y (1 - x^2 - y^2)` for
nonconstant vertical pressure gradient `G = y = r sin θ` and `Re = 1` (`\label{sec:Poiseuille}`). -/
@[expose] def poiseuilleSteady2D (z : ℂ) : ℝ :=
  (1 / 8) * z.im * (1 - ‖z‖ ^ 2)

/-- Unapplied definition of `poiseuilleSteady2D`. -/
theorem poiseuilleSteady2D_def :
    poiseuilleSteady2D = fun z : ℂ ↦ (1 / 8) * z.im * (1 - ‖z‖ ^ 2) :=
  rfl

/-- Evaluation of `poiseuilleSteady2D`. -/
@[simp]
theorem poiseuilleSteady2D_apply (z : ℂ) :
    poiseuilleSteady2D z = (1 / 8) * z.im * (1 - ‖z‖ ^ 2) :=
  rfl

/-- `poiseuilleSteady2D` satisfies the homogeneous Dirichlet boundary condition on `‖z‖ = 1`. -/
theorem poiseuilleSteady2D_unit_circle {z : ℂ} (hz : ‖z‖ = 1) :
    poiseuilleSteady2D z = 0 := by
  simp [poiseuilleSteady2D_apply, hz]

/-- Polar-coordinate formula `poiseuilleSteady2D (r e^{i θ}) = (1 / 8) r (1 - r^2) sin θ`. -/
theorem poiseuilleSteady2D_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    poiseuilleSteady2D ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (1 / 8) * r * (1 - r ^ 2) * Real.sin θ := by
  rw [poiseuilleSteady2D_apply]
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have him : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = r * Real.sin θ := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  rw [hnorm, him]
  ring

/-- Odd reflection symmetry across `y = 0` (`z ↦ \bar{z}`) matching `G(\bar{z}) = -G(z)`. -/
theorem poiseuilleSteady2D_conj (z : ℂ) :
    poiseuilleSteady2D (starRingEnd ℂ z) = -poiseuilleSteady2D z := by
  simp [poiseuilleSteady2D_apply]

/-- Even reflection symmetry across `x = 0` (`z ↦ -\bar{z}`) matching `G(-\bar{z}) = G(z)`. -/
theorem poiseuilleSteady2D_neg_conj (z : ℂ) :
    poiseuilleSteady2D (-starRingEnd ℂ z) = poiseuilleSteady2D z := by
  simp [poiseuilleSteady2D_apply]

/-- Exact 2-D steady PDE `y + \nabla^2 u = 0` for `poiseuilleSteady2D` with `G = y`, `Re = 1`
(`\label{sec:Poiseuille}`). -/
theorem poiseuilleSteady2D_solves_pde (z : ℂ) :
    z.im + Δ poiseuilleSteady2D z = 0 := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  let L : ℂ →L[ℝ] ℝ := (1 / 8 : ℝ) • Complex.imCLM
  let g₁ : ℂ → ℝ := fun _ ↦ (1 : ℝ)
  let g₂ : ℂ → ℝ := fun w ↦ ‖w‖ ^ 2
  have hrew : poiseuilleSteady2D = fun w : ℂ ↦ L w * (g₁ - g₂) w := by
    ext w
    simp only [poiseuilleSteady2D_apply, Pi.sub_apply, L, g₁, g₂,
      smul_apply, Complex.imCLM_apply, smul_eq_mul]
  have hf_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ L w) := L.contDiff
  have hg_cd : ContDiff ℝ ∞ (g₁ - g₂) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hlap_f : Δ (fun w : ℂ ↦ L w) z = 0 := by
    rw [TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (fun w : ℂ ↦ L w) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
      fderiv_const_apply L]
    simp
  have hlap_g : Δ (g₁ - g₂) z = -4 := by
    rw [(contDiffAt_const (c := (1 : ℝ))).laplacian_sub
        ((contDiff_norm_sq (E := ℂ) ℝ).contDiffAt.of_le h2le),
      congrFun InnerProductSpace.laplacian_const z, TauCeti.laplacian_norm_sq,
      Complex.finrank_real_complex]
    simp only [Pi.zero_apply, Nat.cast_ofNat]
    ring
  have hfd_f1 : fderiv ℝ (fun w : ℂ ↦ L w) z 1 = 0 := by
    rw [L.fderiv]
    simp [L]
  have hfd_fI : fderiv ℝ (fun w : ℂ ↦ L w) z Complex.I = 1 / 8 := by
    rw [L.fderiv]
    simp [L]
  have hfd_gI : fderiv ℝ (g₁ - g₂) z Complex.I = -2 * z.im := by
    have hsub := (hasFDerivAt_const (1 : ℝ) z).sub (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    rw [hsub.fderiv]
    simp [Complex.inner]
  rw [hrew, (hf_cd.contDiffAt.of_le h2le).laplacian_fun_mul_complex (hg_cd.contDiffAt.of_le h2le),
    hlap_f, hlap_g, hfd_f1, hfd_fI, hfd_gI]
  simp only [Pi.sub_apply, L, g₁, g₂, smul_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

end Papers.arxiv_2210_09736

end

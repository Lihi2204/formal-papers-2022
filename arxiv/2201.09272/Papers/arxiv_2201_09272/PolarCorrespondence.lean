

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Antonio J. Ureña, "An
   antimaximum principle for periodic solutions of a forced oscillator", arXiv:2201.09272,
   https://arxiv.org/abs/2201.09272, DOI: https://doi.org/10.1142/S0219199722500419. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2201_09272.OscillatorODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Correspondence and Convexity Equivalence on the Plane

This module formalizes Section 3 of Alain Albouy and Antonio J. Ureña, *An antimaximum principle
for periodic solutions of a forced oscillator* (`arXiv:2201.09272`), establishing the linear
isomorphism between positively homogeneous `C^2` functions on `ℝ² \ {0}` and `2π`-periodic `C^2`
functions on `ℝ`, together with the polar Hessian formula and Lemma 1:

1. **Polar frames and function spaces**: `Oscillator.polarVec`, `Oscillator.unitCircleVec`,
   `Oscillator.tangentCircleVec`, `Oscillator.PosHomC2Plane` (`ℋ`), and `Oscillator.PeriodicC2Fun`
   (`ℱ`).
2. **Bijective correspondence `Φ : ℋ ≃ₗ[ℝ] ℱ`**: `Oscillator.polarLift`,
   `Oscillator.polarLift_mem_posHomC2Plane`, and `Oscillator.polarToPeriodic`.
3. **Polar Hessian and Lemma 1**: `Oscillator.deriv2_comp_polarLine`,
   `Oscillator.fderiv_fderiv_polarVec`, `Oscillator.convexOn_iff_deriv2_add_nonneg`, and
   `Oscillator.exists_linearMap_eq_iff_deriv2_add_eq_zero`.

## Main declarations

* `Oscillator.polarVec`, `Oscillator.polarVec_def`, `Oscillator.polarVec_apply_zero`,
  `Oscillator.polarVec_apply_one`, `Oscillator.polarVec_zero`, `Oscillator.smul_polarVec`,
  `Oscillator.norm_polarVec`, `Oscillator.polarVec_ne_zero`.
* `Oscillator.unitCircleVec`, `Oscillator.unitCircleVec_def`, `Oscillator.unitCircleVec_apply_zero`,
  `Oscillator.unitCircleVec_apply_one`, `Oscillator.smul_unitCircleVec`,
  `Oscillator.norm_unitCircleVec`, `Oscillator.inner_unitCircleVec_self`,
  `Oscillator.unitCircleVec_ne_zero`, `Oscillator.unitCircleVec_periodic`.
* `Oscillator.tangentCircleVec`, `Oscillator.tangentCircleVec_def`,
  `Oscillator.tangentCircleVec_apply_zero`, `Oscillator.tangentCircleVec_apply_one`,
  `Oscillator.norm_tangentCircleVec`, `Oscillator.inner_tangentCircleVec_self`,
  `Oscillator.inner_unitCircleVec_tangentCircleVec`,
  `Oscillator.inner_tangentCircleVec_unitCircleVec`.
* `Oscillator.PosHomC2Plane`, `Oscillator.mem_posHomC2Plane_iff`.
* `Oscillator.PeriodicC2Fun`, `Oscillator.mem_periodicC2Fun_iff`.
* `Oscillator.polarLift`, `Oscillator.polarLift_def`, `Oscillator.polarLift_zero`,
  `Oscillator.polarLift_polarVec`, `Oscillator.polarLift_mem_posHomC2Plane`.
* `Oscillator.polarToPeriodic`, `Oscillator.polarToPeriodic_apply`,
  `Oscillator.polarToPeriodic_symm_apply`, `Oscillator.posHomC2Plane_apply_polarVec`.
* `Oscillator.deriv2_comp_polarLine`, `Oscillator.fderiv_fderiv_polarVec`.
* `Oscillator.convexOn_iff_deriv2_add_nonneg`,
  `Oscillator.exists_linearMap_eq_iff_deriv2_add_eq_zero`.

## Source correspondence

Corresponds to Section 3 (`\label{eq3}`, `\label{lem1}`) of
`main.tex` (`arXiv:2201.09272`).
-/

@[expose] public section

namespace Papers.arxiv_2201_09272.Oscillator

/-! ### 1. Polar Coordinates and Linear Spaces `ℋ` and `ℱ` -/

section PolarGeometry

/-- The planar vector in `EuclideanSpace ℝ (Fin 2)` with polar coordinates `(r, θ)`:
`(r * cos θ, r * sin θ)`. -/
noncomputable def polarVec (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

/-- The unit radial vector `(cos θ, sin θ)` on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarVec 1 θ

/-- The unit tangent vector `(-sin θ, cos θ)` orthogonal to `unitCircleVec θ`. -/
noncomputable def tangentCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional expansion of `polarVec`. -/
theorem polarVec_def (r θ : ℝ) :
    polarVec r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] :=
  rfl

/-- Definitional expansion of `unitCircleVec`. -/
theorem unitCircleVec_def (θ : ℝ) : unitCircleVec θ = polarVec 1 θ :=
  rfl

/-- Definitional expansion of `tangentCircleVec`. -/
theorem tangentCircleVec_def (θ : ℝ) :
    tangentCircleVec θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] :=
  rfl

@[simp, grind =]
theorem polarVec_apply_zero (r θ : ℝ) : polarVec r θ 0 = r * Real.cos θ :=
  rfl

@[simp, grind =]
theorem polarVec_apply_one (r θ : ℝ) : polarVec r θ 1 = r * Real.sin θ :=
  rfl

@[simp, grind =]
theorem unitCircleVec_apply_zero (θ : ℝ) : unitCircleVec θ 0 = Real.cos θ := by
  simp [unitCircleVec]

@[simp, grind =]
theorem unitCircleVec_apply_one (θ : ℝ) : unitCircleVec θ 1 = Real.sin θ := by
  simp [unitCircleVec]

@[simp, grind =]
theorem tangentCircleVec_apply_zero (θ : ℝ) : tangentCircleVec θ 0 = -Real.sin θ :=
  rfl

@[simp, grind =]
theorem tangentCircleVec_apply_one (θ : ℝ) : tangentCircleVec θ 1 = Real.cos θ :=
  rfl

@[simp]
theorem polarVec_zero (θ : ℝ) : polarVec 0 θ = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem smul_unitCircleVec (r θ : ℝ) : r • unitCircleVec θ = polarVec r θ := by
  ext i; fin_cases i <;> simp

@[simp]
theorem smul_polarVec (t r θ : ℝ) : t • polarVec r θ = polarVec (t * r) θ := by
  ext i; fin_cases i <;> simp [mul_assoc]

@[simp]
theorem norm_polarVec (r θ : ℝ) : ‖polarVec r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, polarVec_apply_zero, polarVec_apply_one, Real.norm_eq_abs,
    sq_abs]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [h, Real.sqrt_sq_eq_abs]

@[simp]
theorem norm_unitCircleVec (θ : ℝ) : ‖unitCircleVec θ‖ = 1 := by
  simp [unitCircleVec]

@[simp]
theorem norm_tangentCircleVec (θ : ℝ) : ‖tangentCircleVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, tangentCircleVec_apply_zero, tangentCircleVec_apply_one,
    Real.norm_eq_abs, sq_abs]
  have h : (-Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [h, Real.sqrt_one]

/-- `unitCircleVec θ` has unit inner product with itself. -/
theorem inner_unitCircleVec_self (θ : ℝ) :
    inner ℝ (unitCircleVec θ) (unitCircleVec θ) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, dotProduct, star_trivial, unitCircleVec_apply_zero,
    unitCircleVec_apply_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- `tangentCircleVec θ` has unit inner product with itself. -/
theorem inner_tangentCircleVec_self (θ : ℝ) :
    inner ℝ (tangentCircleVec θ) (tangentCircleVec θ) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, dotProduct, star_trivial, tangentCircleVec_apply_zero,
    tangentCircleVec_apply_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

@[simp]
theorem inner_unitCircleVec_tangentCircleVec (θ : ℝ) :
    inner ℝ (unitCircleVec θ) (tangentCircleVec θ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, dotProduct, star_trivial, unitCircleVec_apply_zero,
    unitCircleVec_apply_one, tangentCircleVec_apply_zero, tangentCircleVec_apply_one]
  ring

@[simp]
theorem inner_tangentCircleVec_unitCircleVec (θ : ℝ) :
    inner ℝ (tangentCircleVec θ) (unitCircleVec θ) = 0 := by
  rw [real_inner_comm, inner_unitCircleVec_tangentCircleVec]

/-- For nonzero radius `r`, `polarVec r θ` is nonzero. -/
theorem polarVec_ne_zero {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : polarVec r θ ≠ 0 := by
  intro h
  have := congrArg norm h
  simp [abs_eq_zero, hr] at this

/-- Every point `unitCircleVec θ` on the unit circle is nonzero. -/
theorem unitCircleVec_ne_zero (θ : ℝ) : unitCircleVec θ ≠ 0 :=
  polarVec_ne_zero one_ne_zero θ

/-- `unitCircleVec` is `2π`-periodic. -/
theorem unitCircleVec_periodic : Function.Periodic unitCircleVec (2 * Real.pi) := by
  intro θ
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma contDiff_unitCircleVec : ContDiff ℝ (⊤ : ℕ∞) unitCircleVec := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [unitCircleVec] using Real.contDiff_cos
  · simpa [unitCircleVec] using Real.contDiff_sin

private lemma inner_unitCircleVec_eq (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ z (unitCircleVec θ) = z 0 * Real.cos θ + z 1 * Real.sin θ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct]
  ring

private lemma inner_tangentCircleVec_eq (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ z (tangentCircleVec θ) = -(z 0 * Real.sin θ) + z 1 * Real.cos θ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct]
  ring

private lemma eq_polarVec_norm_arg (z : EuclideanSpace ℝ (Fin 2)) :
    z = polarVec ‖z‖ (Complex.arg ⟨z 0, z 1⟩) := by
  set w : ℂ := ⟨z 0, z 1⟩
  have hnorm : ‖w‖ = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
    simp [w, Fin.sum_univ_two, sq]
  ext i; fin_cases i
  · simp only [← hnorm]
    exact (Complex.norm_mul_cos_arg w).symm
  · simp only [← hnorm]
    exact (Complex.norm_mul_sin_arg w).symm

/-- The real vector space `ℋ` of functions `ρ : EuclideanSpace ℝ (Fin 2) → ℝ` that are continuous
on `ℝ²`, `C^2` on `ℝ² \ {0}`, and positively homogeneous of degree `1`. -/
def PosHomC2Plane : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {ρ | Continuous ρ ∧ ContDiffOn ℝ 2 ρ ({0}ᶜ) ∧ Convex.IsPositivelyHomogeneous ρ}
  zero_mem' := ⟨continuous_const, contDiffOn_const, fun _ _ _ ↦ by simp⟩
  add_mem' := fun {ρ₁ ρ₂} h₁ h₂ ↦
    ⟨h₁.1.add h₂.1, ContDiffOn.add h₁.2.1 h₂.2.1, h₁.2.2.add h₂.2.2⟩
  smul_mem' := fun c {ρ} h ↦
    ⟨continuous_const.mul h.1, ContDiffOn.mul contDiffOn_const h.2.1, h.2.2.smul c⟩

/-- Membership characterization for `PosHomC2Plane`. -/
@[simp, grind =]
theorem mem_posHomC2Plane_iff {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    ρ ∈ PosHomC2Plane ↔
      Continuous ρ ∧ ContDiffOn ℝ 2 ρ ({0}ᶜ) ∧ Convex.IsPositivelyHomogeneous ρ :=
  Iff.rfl

/-- The real vector space `ℱ` of `2π`-periodic `C^2` functions `u : ℝ → ℝ`. -/
def PeriodicC2Fun : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi)}
  zero_mem' := ⟨contDiff_const, fun _ ↦ rfl⟩
  add_mem' := fun {u₁ u₂} h₁ h₂ ↦ ⟨ContDiff.add h₁.1 h₂.1, h₁.2.add h₂.2⟩
  smul_mem' := fun c {u} h ↦ ⟨ContDiff.mul contDiff_const h.1, fun x ↦ by
    simp [Pi.smul_apply, smul_eq_mul, h.2 x]⟩

/-- Membership characterization for `PeriodicC2Fun`. -/
@[simp, grind =]
theorem mem_periodicC2Fun_iff {u : ℝ → ℝ} :
    u ∈ PeriodicC2Fun ↔ ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) :=
  Iff.rfl

/-- Polar lift of a function `u : ℝ → ℝ` to a positively homogeneous degree-`1` function on
`EuclideanSpace ℝ (Fin 2)`: `polarLift u 0 = 0` and `polarLift u z = ‖z‖ * u (arg z)` for
`z ≠ 0`. -/
noncomputable def polarLift (u : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z = 0 then 0 else ‖z‖ * u (Complex.arg ⟨z 0, z 1⟩)

/-- Definitional expansion of `polarLift`. -/
theorem polarLift_def (u : ℝ → ℝ) :
    polarLift u = fun z ↦ if z = 0 then 0 else ‖z‖ * u (Complex.arg ⟨z 0, z 1⟩) :=
  rfl

@[simp, grind =]
theorem polarLift_zero (u : ℝ → ℝ) : polarLift u 0 = 0 := by
  simp [polarLift]

private lemma periodic_eq_of_cos_sin_eq {u : ℝ → ℝ} (hper : Function.Periodic u (2 * Real.pi))
    {θ₁ θ₂ : ℝ} (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    u θ₁ = u θ₂ := by
  have hcos : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ₁ - θ₂)).mp hcos
  have hEq : θ₁ = θ₂ + k * (2 * Real.pi) := by linarith
  rw [hEq]
  exact hper.int_mul k θ₂

/-- Evaluation of `polarLift u` in polar coordinates for `0 ≤ r` when `u` is `2π`-periodic. -/
theorem polarLift_polarVec {u : ℝ → ℝ} (hper : Function.Periodic u (2 * Real.pi))
    {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarLift u (polarVec r θ) = r * u θ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [polarLift]
  · have hne : polarVec r θ ≠ 0 := polarVec_ne_zero hr_pos.ne' θ
    simp only [polarLift, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), norm_polarVec,
      abs_of_pos hr_pos]
    congr 1
    set w : ℂ := ⟨r * Real.cos θ, r * Real.sin θ⟩
    have hw_norm : ‖w‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h : (r * Real.cos θ) * (r * Real.cos θ) + (r * Real.sin θ) * (r * Real.sin θ) = r ^ 2 :=
        by nlinarith [Real.cos_sq_add_sin_sq θ]
      simp [w, h, Real.sqrt_sq hr]
    have hw0 : w ≠ 0 := by
      intro hw; rw [hw, norm_zero] at hw_norm; linarith
    have hc : Real.cos (Complex.arg w) = Real.cos θ := by
      rw [Complex.cos_arg hw0, hw_norm]
      simp [w, mul_div_cancel_left₀ _ hr_pos.ne']
    have hs : Real.sin (Complex.arg w) = Real.sin θ := by
      rw [Complex.sin_arg, hw_norm]
      simp [w, mul_div_cancel_left₀ _ hr_pos.ne']
    exact periodic_eq_of_cos_sin_eq hper hc hs

private lemma polarLift_eq_arctan_of_inner_pos {u : ℝ → ℝ}
    (hper : Function.Periodic u (2 * Real.pi)) {θ₀ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < inner ℝ z (unitCircleVec θ₀)) :
    polarLift u z = ‖z‖ *
      u (θ₀ + Real.arctan (inner ℝ z (tangentCircleVec θ₀) / inner ℝ z (unitCircleVec θ₀))) := by
  set x : ℝ := inner ℝ z (unitCircleVec θ₀)
  set y : ℝ := inner ℝ z (tangentCircleVec θ₀)
  set φ : ℝ := Real.arctan (y / x)
  have hx_def : x = z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ := inner_unitCircleVec_eq z θ₀
  have hy_def : y = -(z 0 * Real.sin θ₀) + z 1 * Real.cos θ₀ := inner_tangentCircleVec_eq z θ₀
  have hxy_sq : x ^ 2 + y ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    have hnsq : (Real.sqrt (∑ i : Fin 2, ‖z i‖ ^ 2)) ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    rw [hnsq, hx_def, hy_def]
    nlinarith [Real.cos_sq_add_sin_sq θ₀]
  have hz_norm_pos : 0 < ‖z‖ := by
    have hsq : 0 < ‖z‖ ^ 2 := by nlinarith [sq_nonneg y]
    nlinarith [norm_nonneg z]
  have hz_eq : z = polarVec ‖z‖ (θ₀ + φ) := by
    have hcos_φ : Real.cos φ = 1 / Real.sqrt (1 + (y / x) ^ 2) := Real.cos_arctan (y / x)
    have hsin_φ : Real.sin φ = (y / x) / Real.sqrt (1 + (y / x) ^ 2) := Real.sin_arctan (y / x)
    have hsqrt : Real.sqrt (1 + (y / x) ^ 2) = ‖z‖ / x := by
      have h1 : 1 + (y / x) ^ 2 = (‖z‖ / x) ^ 2 := by
        field_simp [hpos.ne']
        nlinarith [hxy_sq]
      rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg z) hpos.le)]
    have hx_eq : ‖z‖ * Real.cos φ = x := by
      rw [hcos_φ, hsqrt]
      field_simp [hpos.ne', hz_norm_pos.ne']
    have hy_eq : ‖z‖ * Real.sin φ = y := by
      rw [hsin_φ, hsqrt]
      field_simp [hpos.ne', hz_norm_pos.ne']
    have hpyth : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
    have h0 : z 0 = x * Real.cos θ₀ - y * Real.sin θ₀ := by
      rw [hx_def, hy_def]
      calc
        z 0 = z 0 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [hpyth, mul_one]
        _ = (z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀) * Real.cos θ₀ -
            (-(z 0 * Real.sin θ₀) + z 1 * Real.cos θ₀) * Real.sin θ₀ := by ring
    have h1 : z 1 = x * Real.sin θ₀ + y * Real.cos θ₀ := by
      rw [hx_def, hy_def]
      calc
        z 1 = z 1 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [hpyth, mul_one]
        _ = (z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀) * Real.sin θ₀ +
            (-(z 0 * Real.sin θ₀) + z 1 * Real.cos θ₀) * Real.cos θ₀ := by ring
    ext i; fin_cases i
    · change z 0 = (polarVec ‖z‖ (θ₀ + φ)) 0
      rw [polarVec_apply_zero, Real.cos_add, h0, ← hx_eq, ← hy_eq]
      ring
    · change z 1 = (polarVec ‖z‖ (θ₀ + φ)) 1
      rw [polarVec_apply_one, Real.sin_add, h1, ← hx_eq, ← hy_eq]
      ring
  conv_lhs => rw [hz_eq]
  rw [polarLift_polarVec hper (norm_nonneg z)]

/-- The polar lift of a `2π`-periodic `C^2` function belongs to `PosHomC2Plane`. -/
theorem polarLift_mem_posHomC2Plane {u : ℝ → ℝ} (hu : u ∈ PeriodicC2Fun) :
    polarLift u ∈ PosHomC2Plane := by
  obtain ⟨hu_c2, hu_per⟩ := hu
  have hu_cont : Continuous u := hu_c2.continuous
  have hhom : Convex.IsPositivelyHomogeneous (polarLift u) := by
    intro z t ht
    have hz := eq_polarVec_norm_arg z
    conv_lhs => rw [hz, smul_polarVec]
    conv_rhs => rw [hz]
    rw [polarLift_polarVec hu_per (mul_nonneg ht (norm_nonneg z)),
      polarLift_polarVec hu_per (norm_nonneg z), mul_assoc]
  have hc2 : ContDiffOn ℝ 2 (polarLift u) ({0}ᶜ) := by
    intro z₀ hz₀
    have hz₀_ne : z₀ ≠ 0 := hz₀
    set θ₀ : ℝ := Complex.arg ⟨z₀ 0, z₀ 1⟩
    have hz₀_eq : z₀ = polarVec ‖z₀‖ θ₀ := eq_polarVec_norm_arg z₀
    have hinner_pos : 0 < inner ℝ z₀ (unitCircleVec θ₀) := by
      have : inner ℝ z₀ (unitCircleVec θ₀) = ‖z₀‖ := by
        conv_lhs => rw [hz₀_eq, ← smul_unitCircleVec]
        rw [real_inner_smul_left, inner_unitCircleVec_self, mul_one]
      rw [this]
      exact norm_pos_iff.mpr hz₀_ne
    set U : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < inner ℝ z (unitCircleVec θ₀)}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hU_nhds : U ∈ nhds z₀ := hU_open.mem_nhds hinner_pos
    have hEq_nhds : polarLift u =ᶠ[nhds z₀] fun z ↦
        ‖z‖ * u (θ₀ + Real.arctan
          (inner ℝ z (tangentCircleVec θ₀) / inner ℝ z (unitCircleVec θ₀))) := by
      filter_upwards [hU_nhds] with z hz
      exact polarLift_eq_arctan_of_inner_pos hu_per hz
    have hsmooth_norm : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) z₀ :=
      contDiffAt_norm ℝ hz₀_ne
    have hsmooth_num : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z (tangentCircleVec θ₀)) z₀ := by
      have hlin : (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z (tangentCircleVec θ₀)) =
          fun z ↦ (innerSL ℝ (tangentCircleVec θ₀)) z := by
        ext z; exact (real_inner_comm z (tangentCircleVec θ₀)).symm
      rw [hlin]
      exact ((innerSL ℝ (tangentCircleVec θ₀)).contDiff (n := (2 : WithTop ℕ∞))).contDiffAt
    have hsmooth_den : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z (unitCircleVec θ₀)) z₀ := by
      have hlin : (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z (unitCircleVec θ₀)) =
          fun z ↦ (innerSL ℝ (unitCircleVec θ₀)) z := by
        ext z; exact (real_inner_comm z (unitCircleVec θ₀)).symm
      rw [hlin]
      exact ((innerSL ℝ (unitCircleVec θ₀)).contDiff (n := (2 : WithTop ℕ∞))).contDiffAt
    have hsmooth_ang : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          θ₀ + Real.arctan (inner ℝ z (tangentCircleVec θ₀) / inner ℝ z (unitCircleVec θ₀))) z₀ :=
      contDiffAt_const.add
        ((Real.contDiff_arctan.contDiffAt).comp z₀ (hsmooth_num.div hsmooth_den hinner_pos.ne'))
    have hsmooth_rhs : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖z‖ * u (θ₀ + Real.arctan
          (inner ℝ z (tangentCircleVec θ₀) / inner ℝ z (unitCircleVec θ₀)))) z₀ :=
      hsmooth_norm.mul (hu_c2.contDiffAt.comp z₀ hsmooth_ang)
    exact (hsmooth_rhs.congr_of_eventuallyEq hEq_nhds).contDiffWithinAt
  have hcont : Continuous (polarLift u) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ = 0
    · subst hz₀
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, |u θ| ≤ M := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hu_cont.continuousOn
        refine ⟨max M 0, le_max_right _ _, fun θ ↦ ?_⟩
        set k : ℤ := ⌊θ / (2 * Real.pi)⌋
        set θ' : ℝ := θ - k * (2 * Real.pi)
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨?_, ?_⟩
          · have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
            have := (le_div_iff₀ h2pi).mp hle
            linarith
          · have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
            have := (div_lt_iff₀ h2pi).mp hlt
            linarith
        have hu_eq : u θ = u θ' := by
          have : θ = θ' + k * (2 * Real.pi) := by ring
          rw [this]
          exact hu_per.int_mul k θ'
        rw [hu_eq]
        exact le_trans (by simpa [Real.norm_eq_abs] using hM θ' hθ'_mem) (le_max_left _ _)
      obtain ⟨M, hM0, hM⟩ := hbdd
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (M + 1), div_pos hε (by linarith), fun z hz ↦ ?_⟩
      rw [polarLift_zero, dist_zero_right, Real.norm_eq_abs]
      rw [dist_zero_right] at hz
      by_cases hzn : z = 0
      · simp [hzn, hε]
      · simp only [polarLift, ite_eq_right_iff.mpr (fun h ↦ absurd h hzn), abs_mul, abs_norm]
        calc
          ‖z‖ * |u (Complex.arg ⟨z 0, z 1⟩)| ≤ ‖z‖ * M :=
            mul_le_mul_of_nonneg_left (hM _) (norm_nonneg z)
          _ < (ε / (M + 1)) * (M + 1) := by
            have h1 : ‖z‖ * M ≤ ‖z‖ * (M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
            have h2 : ‖z‖ * (M + 1) < (ε / (M + 1)) * (M + 1) :=
              mul_lt_mul_of_pos_right hz (by linarith)
            linarith
          _ = ε := div_mul_cancel₀ ε (by linarith)
    · have hmem : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ nhds z₀ :=
        isOpen_compl_singleton.mem_nhds hz₀
      exact (hc2.continuousOn.continuousAt hmem)
  exact ⟨hcont, hc2, hhom⟩

/-- The canonical linear equivalence `Φ : ℋ ≃ₗ[ℝ] ℱ` between `PosHomC2Plane` and
`PeriodicC2Fun`, given by restricting to the unit circle and inverting by `polarLift`. -/
noncomputable def polarToPeriodic : PosHomC2Plane ≃ₗ[ℝ] PeriodicC2Fun where
  toFun ρ :=
    ⟨fun θ ↦ ρ.1 (unitCircleVec θ), by
      refine ⟨?_, fun θ ↦ by simp [unitCircleVec_periodic θ]⟩
      refine ρ.2.2.1.comp_contDiff (contDiff_unitCircleVec.of_le (by simp)) fun θ ↦ ?_
      exact unitCircleVec_ne_zero θ⟩
  map_add' _ _ := by ext θ; rfl
  map_smul' _ _ := by ext θ; rfl
  invFun u := ⟨polarLift u.1, polarLift_mem_posHomC2Plane u.2⟩
  left_inv ρ := by
    ext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [ρ.2.2.2.map_zero]
    · set θ : ℝ := Complex.arg ⟨z 0, z 1⟩
      have hz_eq : z = polarVec ‖z‖ θ := eq_polarVec_norm_arg z
      have hper : Function.Periodic (fun t ↦ ρ.1 (unitCircleVec t)) (2 * Real.pi) :=
        fun t ↦ by simp [unitCircleVec_periodic t]
      change polarLift (fun t ↦ ρ.1 (unitCircleVec t)) z = ρ.1 z
      conv_lhs => rw [hz_eq]
      rw [polarLift_polarVec hper (norm_nonneg z) θ]
      conv_rhs => rw [hz_eq, ← smul_unitCircleVec]
      exact (ρ.2.2.2 (unitCircleVec θ) (norm_nonneg z)).symm
  right_inv u := by
    ext θ
    change polarLift u.1 (unitCircleVec θ) = u.1 θ
    simpa [unitCircleVec] using polarLift_polarVec u.2.2 zero_le_one θ

@[simp, grind =]
theorem polarToPeriodic_apply (ρ : PosHomC2Plane) (θ : ℝ) :
    (polarToPeriodic ρ).1 θ = ρ.1 (unitCircleVec θ) := rfl

@[simp, grind =]
theorem polarToPeriodic_symm_apply (u : PeriodicC2Fun) (z : EuclideanSpace ℝ (Fin 2)) :
    (polarToPeriodic.symm u).1 z = polarLift u.1 z := rfl

/-- Evaluation of `ρ ∈ PosHomC2Plane` at `polarVec r θ` for `0 ≤ r` in terms of
`polarToPeriodic ρ`. -/
theorem posHomC2Plane_apply_polarVec (ρ : PosHomC2Plane) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ρ.1 (polarVec r θ) = r * (polarToPeriodic ρ).1 θ := by
  rw [← smul_unitCircleVec, ρ.2.2.2 (unitCircleVec θ) hr, polarToPeriodic_apply]

end PolarGeometry

/-! ### 2. Polar Hessian Formula, Convexity Characterization (Lemma 1), and Linearity Bridge -/

section PolarHessianAndLemma1

private lemma polarLine_eventuallyEq_polar_prod (ρ : PosHomC2Plane) {r : ℝ} (hr : 0 < r)
    (θ a b : ℝ) :
    (fun t : ℝ ↦ ρ.1 (polarVec r θ + t • (a • unitCircleVec θ + b • tangentCircleVec θ))) =ᶠ[
      nhds (0 : ℝ)]
      fun t : ℝ ↦ Real.sqrt ((r + a * t) ^ 2 + (b * t) ^ 2) *
        (polarToPeriodic ρ).1 (θ + Real.arctan ((b * t) / (r + a * t))) := by
  set u : ℝ → ℝ := (polarToPeriodic ρ).1
  have hu_per : Function.Periodic u (2 * Real.pi) := (polarToPeriodic ρ).2.2
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ polarVec r θ + t • (a • unitCircleVec θ + b • tangentCircleVec θ)
  have hρ_eq : ρ.1 = polarLift u := by
    have h := polarToPeriodic.left_inv ρ
    ext z
    exact (congrArg (fun f : PosHomC2Plane ↦ f.1 z) h).symm
  have hx_γ : ∀ t, inner ℝ (γ t) (unitCircleVec θ) = r + a * t := fun t ↦ by
    simp only [γ, inner_add_left, real_inner_smul_left, ← smul_unitCircleVec,
      inner_unitCircleVec_self, inner_tangentCircleVec_unitCircleVec]
    ring
  have hy_γ : ∀ t, inner ℝ (γ t) (tangentCircleVec θ) = b * t := fun t ↦ by
    simp only [γ, inner_add_left, real_inner_smul_left, ← smul_unitCircleVec,
      inner_unitCircleVec_tangentCircleVec, inner_tangentCircleVec_self]
    ring
  have hnorm_γ : ∀ t, ‖γ t‖ = Real.sqrt ((r + a * t) ^ 2 + (b * t) ^ 2) := fun t ↦ by
    have hsq : ‖γ t‖ ^ 2 = (r + a * t) ^ 2 + (b * t) ^ 2 := by
      have h1 : inner ℝ (γ t) (unitCircleVec θ) ^ 2 +
          inner ℝ (γ t) (tangentCircleVec θ) ^ 2 = ‖γ t‖ ^ 2 := by
        rw [inner_unitCircleVec_eq, inner_tangentCircleVec_eq, EuclideanSpace.norm_eq]
        have hnsq : (Real.sqrt (∑ i : Fin 2, ‖(γ t) i‖ ^ 2)) ^ 2 =
            (γ t) 0 ^ 2 + (γ t) 1 ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp [Fin.sum_univ_two, Real.norm_eq_abs]
        rw [hnsq]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      rw [hx_γ t, hy_γ t] at h1
      exact h1.symm
    rw [← Real.sqrt_sq (norm_nonneg (γ t)), hsq]
  have hnhds : {t : ℝ | 0 < r + a * t} ∈ nhds (0 : ℝ) :=
    (isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds (by simpa using hr)
  filter_upwards [hnhds] with t ht
  rw [hρ_eq, polarLift_eq_arctan_of_inner_pos hu_per (by rwa [hx_γ t]), hx_γ t, hy_γ t, hnorm_γ t]

/-- Second directional derivative of `ρ ∈ PosHomC2Plane` along a line through `polarVec r θ` in
the moving orthonormal frame `{unitCircleVec θ, tangentCircleVec θ}`:
`(ρ ∘ γ)''(0) = ((u''(θ) + u(θ)) / r) * b^2`. -/
theorem deriv2_comp_polarLine (ρ : PosHomC2Plane) {r : ℝ} (hr : 0 < r) (θ a b : ℝ) :
    deriv (deriv (fun t : ℝ ↦
      ρ.1 (polarVec r θ + t • (a • unitCircleVec θ + b • tangentCircleVec θ)))) 0 =
      ((deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ) / r) * b ^ 2 := by
  set u : ℝ → ℝ := (polarToPeriodic ρ).1
  have hu_c2 : ContDiff ℝ 2 u := (polarToPeriodic ρ).2.1
  set Q : ℝ → ℝ := fun t ↦ (r + a * t) ^ 2 + (b * t) ^ 2
  set R : ℝ → ℝ := fun t ↦ Real.sqrt (Q t)
  set Φ : ℝ → ℝ := fun t ↦ θ + Real.arctan ((b * t) / (r + a * t))
  set g : ℝ → ℝ := fun t ↦ R t * u (Φ t)
  have hderiv2_eq : deriv (deriv (fun t : ℝ ↦
      ρ.1 (polarVec r θ + t • (a • unitCircleVec θ + b • tangentCircleVec θ)))) 0 =
      deriv (deriv g) 0 :=
    (polarLine_eventuallyEq_polar_prod ρ hr θ a b).deriv.deriv_eq
  rw [hderiv2_eq]
  have hnhds : {t : ℝ | 0 < r + a * t} ∈ nhds (0 : ℝ) :=
    (isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds (by simpa using hr)
  have hQ_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < Q t := by
    filter_upwards [hnhds] with t ht
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _)
  have hQ_deriv : ∀ t, HasDerivAt Q (2 * a * (r + a * t) + 2 * b ^ 2 * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (r + a * s) ^ 2) (2 * (r + a * t) ^ (2 - 1) * a) t :=
      (by simpa using ((hasDerivAt_id t).const_mul a).const_add r : HasDerivAt _ a t).pow 2
    have h2 : HasDerivAt (fun s ↦ (b * s) ^ 2) (2 * (b * t) ^ (2 - 1) * b) t :=
      (by simpa using (hasDerivAt_id t).const_mul b : HasDerivAt _ b t).pow 2
    convert h1.add h2 using 1; ring
  have hR_deriv_ev : ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt R ((a * (r + a * t) + b ^ 2 * t) / R t) t := by
    filter_upwards [hQ_pos] with t hQt
    have h1 := (hQ_deriv t).sqrt hQt.ne'
    convert h1 using 1
    have hRt : R t ≠ 0 := (Real.sqrt_pos.mpr hQt).ne'
    field_simp [hRt]; ring
  have hΦ_deriv_ev : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt Φ ((b * r) / Q t) t := by
    filter_upwards [hnhds] with t ht
    have hnum : HasDerivAt (fun s ↦ b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
    have hden : HasDerivAt (fun s ↦ r + a * s) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).const_add r
    have hquot : HasDerivAt (fun s ↦ (b * s) / (r + a * s))
        ((b * (r + a * t) - b * t * a) / (r + a * t) ^ 2) t := hnum.div hden ht.ne'
    have harctan : HasDerivAt (fun s ↦ Real.arctan ((b * s) / (r + a * s)))
        (1 / (1 + (b * t / (r + a * t)) ^ 2) *
          ((b * (r + a * t) - b * t * a) / (r + a * t) ^ 2)) t := hquot.arctan
    have hQt : Q t ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _)).ne'
    refine (harctan.const_add θ).congr_deriv ?_
    have h1q : 1 + (b * t / (r + a * t)) ^ 2 = Q t / (r + a * t) ^ 2 := by
      dsimp only [Q]; rw [div_pow, one_add_div (pow_ne_zero 2 ht.ne')]
    rw [h1q]; field_simp [ht.ne', hQt]; ring
  have hu_diff1 : Differentiable ℝ u := hu_c2.differentiable (by norm_num)
  have hu_diff2 : Differentiable ℝ (deriv u) := by
    have h := hu_c2
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at h
    exact h.2.2.differentiable (by norm_num)
  have hg'_eq_ev : deriv g =ᶠ[nhds (0 : ℝ)] fun t ↦
      ((a * (r + a * t) + b ^ 2 * t) / R t) * u (Φ t) +
        R t * (deriv u (Φ t) * ((b * r) / Q t)) := by
    filter_upwards [hR_deriv_ev, hΦ_deriv_ev] with t hRt hΦt
    exact (hRt.mul ((hu_diff1 (Φ t)).hasDerivAt.comp t hΦt)).deriv
  rw [hg'_eq_ev.deriv_eq]
  have hQ0 : Q 0 = r ^ 2 := by simp [Q]
  have hR0 : R 0 = r := by simp [R, hQ0, Real.sqrt_sq hr.le]
  have hΦ0 : Φ 0 = θ := by simp [Φ]
  have hR'_0 : HasDerivAt R a 0 := by
    have h := hR_deriv_ev.self_of_nhds
    simpa [hR0, mul_div_cancel_right₀ _ hr.ne'] using h
  have hΦ'_0 : HasDerivAt Φ (b / r) 0 := by
    have h := hΦ_deriv_ev.self_of_nhds
    convert h using 1
    rw [hQ0]
    field_simp [hr.ne']
  have hQ'_0 : HasDerivAt Q (2 * a * r) 0 := by
    simpa using hQ_deriv 0
  have hterm1 : HasDerivAt (fun t ↦ ((a * (r + a * t) + b ^ 2 * t) / R t) * u (Φ t))
      (((b ^ 2) / r) * u θ + a * (deriv u θ * (b / r))) 0 := by
    have hnum : HasDerivAt (fun t ↦ a * (r + a * t) + b ^ 2 * t) (a ^ 2 + b ^ 2) 0 := by
      have h1 : HasDerivAt (fun t ↦ a * (r + a * t)) (a * a) 0 := by
        have hlin : HasDerivAt (fun t ↦ r + a * t) a 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add r
        exact hlin.const_mul a
      have h2 : HasDerivAt (fun t ↦ b ^ 2 * t) (b ^ 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (b ^ 2)
      convert h1.add h2 using 1; ring
    have hquot : HasDerivAt (fun t ↦ (a * (r + a * t) + b ^ 2 * t) / R t) (b ^ 2 / r) 0 := by
      have hq := hnum.div hR'_0 (by rw [hR0]; exact hr.ne')
      convert hq using 1
      rw [hR0]
      field_simp [hr.ne']
      ring
    have hucomp : HasDerivAt (fun t ↦ u (Φ t)) (deriv u θ * (b / r)) 0 := by
      have hc := (hu_diff1 (Φ 0)).hasDerivAt.comp 0 hΦ'_0
      simpa [Function.comp_def, hΦ0] using hc
    have hprod := hquot.mul hucomp
    convert hprod using 1
    simp [hR0, hΦ0, mul_div_cancel_right₀ _ hr.ne']
  have hterm2 : HasDerivAt (fun t ↦ R t * (deriv u (Φ t) * ((b * r) / Q t)))
      (a * (deriv u θ * (b / r)) + r * (deriv (deriv u) θ * (b / r) * (b / r) +
        deriv u θ * (-(2 * a * b) / r ^ 2))) 0 := by
    have hu'comp : HasDerivAt (fun t ↦ deriv u (Φ t)) (deriv (deriv u) θ * (b / r)) 0 := by
      have hc := (hu_diff2 (Φ 0)).hasDerivAt.comp 0 hΦ'_0
      simpa [Function.comp_def, hΦ0] using hc
    have hinvQ : HasDerivAt (fun t ↦ (b * r) / Q t) (-(2 * a * b) / r ^ 2) 0 := by
      have hq := (hasDerivAt_const (0 : ℝ) (b * r)).div hQ'_0 (by rw [hQ0]; positivity)
      convert hq using 1
      rw [hQ0]
      field_simp [hr.ne']
      ring
    have hinner : HasDerivAt (fun t ↦ deriv u (Φ t) * ((b * r) / Q t))
        (deriv (deriv u) θ * (b / r) * (b * r / Q 0) +
          deriv u θ * (-(2 * a * b) / r ^ 2)) 0 := by
      simpa [Pi.mul_def, hΦ0] using hu'comp.mul hinvQ
    have hprod := hR'_0.mul hinner
    convert hprod using 1
    simp only [hR0, hΦ0, hQ0]
    field_simp [hr.ne']
  have hsum : HasDerivAt (fun t ↦ ((a * (r + a * t) + b ^ 2 * t) / R t) * u (Φ t) +
      R t * (deriv u (Φ t) * ((b * r) / Q t)))
      (((b ^ 2) / r) * u θ + a * (deriv u θ * (b / r)) +
        (a * (deriv u θ * (b / r)) + r * (deriv (deriv u) θ * (b / r) * (b / r) +
          deriv u θ * (-(2 * a * b) / r ^ 2)))) 0 := by
    simpa [Pi.add_def] using hterm1.add hterm2
  rw [hsum.deriv]
  field_simp [hr.ne']
  ring

private lemma fderiv_fderiv_apply_self_eq_deriv2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x v : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ f) x v v = deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • v
  have hγ_deriv : ∀ t, HasDerivAt γ v t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    simpa [γ] using h1.const_add x
  have hf_ev_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y := by
    have hev := hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
    filter_upwards [hev] with y hy
    exact hy.differentiableAt (by norm_num)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hderiv1_ev : deriv (fun t ↦ f (γ t)) =ᶠ[nhds (0 : ℝ)]
      fun t ↦ fderiv ℝ f (γ t) v := by
    have hpre : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ f (γ t) :=
      hγ_cont.continuousAt.tendsto.eventually (by simpa [γ] using hf_ev_diff)
    filter_upwards [hpre] with t ht
    have hcomp := (ht.hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    exact hcomp.deriv
  rw [hderiv1_ev.deriv_eq]
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
      have h := hf
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
        contDiffAt_succ_iff_hasFDerivAt] at h
      obtain ⟨f', ⟨U, hU_nhds, hU_deriv⟩, hf'c⟩ := h
      have heq : fderiv ℝ f =ᶠ[nhds x] f' := by
        filter_upwards [hU_nhds] with y hy
        exact (hU_deriv y hy).fderiv
      exact hf'c.congr_of_eventuallyEq heq
    exact h1.differentiableAt (by norm_num)
  have hcomp2 : HasDerivAt (fun t ↦ fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) x v) 0 := by
    have hγ0 : γ 0 = x := by simp [γ]
    have h := hf'_diff.hasFDerivAt
    rw [← hγ0] at h
    have hc : HasDerivAt (fderiv ℝ f ∘ γ) (fderiv ℝ (fderiv ℝ f) (γ 0) v) 0 :=
      h.comp_hasDerivAt 0 (hγ_deriv 0)
    rw [hγ0] at hc
    exact hc
  have heval : HasDerivAt (fun t ↦ fderiv ℝ f (γ t) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    exact ev.hasFDerivAt.comp_hasDerivAt 0 hcomp2
  exact heval.deriv.symm

/-- Full Hessian bilinear form of `ρ ∈ PosHomC2Plane` at `polarVec r θ` (`r > 0`) in the moving
orthonormal basis `{unitCircleVec θ, tangentCircleVec θ}`:
`Hess ρ(r e^{iθ}) (a₁ e_r + b₁ e_θ, a₂ e_r + b₂ e_θ) = ((u''(θ) + u(θ)) / r) * b₁ * b₂`. -/
theorem fderiv_fderiv_polarVec (ρ : PosHomC2Plane) {r : ℝ} (hr : 0 < r) (θ a₁ b₁ a₂ b₂ : ℝ) :
    fderiv ℝ (fderiv ℝ ρ.1) (polarVec r θ)
        (a₁ • unitCircleVec θ + b₁ • tangentCircleVec θ)
        (a₂ • unitCircleVec θ + b₂ • tangentCircleVec θ) =
      ((deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ) / r) * b₁ * b₂ := by
  set x : EuclideanSpace ℝ (Fin 2) := polarVec r θ
  have hx_ne : x ≠ 0 := polarVec_ne_zero hr.ne' θ
  have hρ_c2 : ContDiffAt ℝ 2 ρ.1 x :=
    ρ.2.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx_ne)
  set H := fderiv ℝ (fderiv ℝ ρ.1) x
  have hsymm : ∀ v w, H v w = H w v := fun v w ↦
    hρ_c2.isSymmSndFDerivAt (by simp) v w
  set v₁ : EuclideanSpace ℝ (Fin 2) := a₁ • unitCircleVec θ + b₁ • tangentCircleVec θ
  set v₂ : EuclideanSpace ℝ (Fin 2) := a₂ • unitCircleVec θ + b₂ • tangentCircleVec θ
  have hpol : 2 * H v₁ v₂ = H (v₁ + v₂) (v₁ + v₂) - H v₁ v₁ - H v₂ v₂ := by
    have hadd : H (v₁ + v₂) (v₁ + v₂) = H v₁ v₁ + H v₁ v₂ + H v₂ v₁ + H v₂ v₂ := by
      simp only [map_add, add_apply]
      ring
    linarith [hadd, hsymm v₁ v₂]
  have hdiag : ∀ a b : ℝ,
      H (a • unitCircleVec θ + b • tangentCircleVec θ)
        (a • unitCircleVec θ + b • tangentCircleVec θ) =
      ((deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ) / r) * b ^ 2 := by
    intro a b
    rw [fderiv_fderiv_apply_self_eq_deriv2 hρ_c2]
    exact deriv2_comp_polarLine ρ hr θ a b
  have hsum : v₁ + v₂ = (a₁ + a₂) • unitCircleVec θ + (b₁ + b₂) • tangentCircleVec θ := by
    simp only [v₁, v₂, add_smul]
    abel
  have h1 := hdiag a₁ b₁
  have h2 := hdiag a₂ b₂
  have h12 : H (v₁ + v₂) (v₁ + v₂) =
      ((deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ) / r) * (b₁ + b₂) ^ 2 := by
    rw [hsum]; exact hdiag (a₁ + a₂) (b₁ + b₂)
  linarith [hpol, h1, h2, h12]

private lemma deriv2_nonneg_of_convexOn_univ {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hdiff1 : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ g t)
    (hdiff2 : DifferentiableAt ℝ (deriv g) 0) :
    0 ≤ deriv (deriv g) 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hdiff1
  have hmono : MonotoneOn (deriv g) (Metric.ball (0 : ℝ) ε) :=
    (hg.subset (Set.subset_univ _) (convex_ball (0 : ℝ) ε)).monotoneOn_deriv fun x hx ↦ hball hx
  have hslope_nonneg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ (deriv g t - deriv g 0) / t := by
    have hmem : Set.Ioo (0 : ℝ) ε ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hε
    filter_upwards [hmem] with t ht
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
    have ht_mem : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    exact div_nonneg (sub_nonneg.mpr (hmono h0_mem ht_mem ht.1.le)) ht.1.le
  have htend : Filter.Tendsto (fun t ↦ (deriv g t - deriv g 0) / t)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (deriv (deriv g) 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff2.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun x hx ↦ (Set.mem_Ioi.mp hx).ne')
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  exact ge_of_tendsto htend hslope_nonneg

private lemma deriv2_add_nonneg_of_convexOn (ρ : PosHomC2Plane)
    (hconv : ConvexOn ℝ Set.univ ρ.1) (θ : ℝ) :
    0 ≤ deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ := by
  set u : ℝ → ℝ := (polarToPeriodic ρ).1
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ polarVec 1 θ + t • tangentCircleVec θ
  set g : ℝ → ℝ := fun t ↦ ρ.1 (γ t)
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hγ_aff : γ (a * x + b * y) = a • γ x + b • γ y := by
      simp only [γ, smul_add, smul_smul]
      calc
        polarVec 1 θ + (a * x + b * y) • tangentCircleVec θ
            = (a + b) • polarVec 1 θ + (a * x + b * y) • tangentCircleVec θ := by
              rw [hab, one_smul]
        _ = a • polarVec 1 θ + (a * x) • tangentCircleVec θ +
              (b • polarVec 1 θ + (b * y) • tangentCircleVec θ) := by
              rw [add_smul, add_smul]; abel
    simpa [g, hγ_aff, smul_eq_mul] using hconv.2 (Set.mem_univ (γ x)) (Set.mem_univ (γ y))
      ha hb hab
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_c2 : ContDiffAt ℝ 2 g 0 := by
    have h0 : γ 0 ≠ 0 := by simpa [γ] using polarVec_ne_zero one_ne_zero θ
    exact (ρ.2.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0)).comp 0 hγ_c2.contDiffAt
  have hg_diff1 : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ g t := by
    filter_upwards [hg_c2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with t ht
    exact ht.differentiableAt (by norm_num)
  have hg_diff2 : DifferentiableAt ℝ (deriv g) 0 := by
    have h1 : ContDiffAt ℝ 1 (deriv g) 0 := by
      have h := hg_c2
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
        contDiffAt_succ_iff_hasFDerivAt] at h
      obtain ⟨g', ⟨U, hU_nhds, hU_deriv⟩, hg'c⟩ := h
      have hder : deriv g =ᶠ[nhds (0 : ℝ)] fun t ↦ g' t 1 := by
        filter_upwards [hU_nhds] with t ht
        exact (hU_deriv t ht).hasDerivAt.deriv
      have hev : ContDiffAt ℝ 1 (fun t : ℝ ↦ g' t 1) 0 :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := (1 : WithTop ℕ∞))).comp_contDiffAt
          0 hg'c
      exact hev.congr_of_eventuallyEq hder
    exact h1.differentiableAt (by norm_num)
  have hnonneg : 0 ≤ deriv (deriv g) 0 := deriv2_nonneg_of_convexOn_univ hg_conv hg_diff1 hg_diff2
  have hcalc := deriv2_comp_polarLine ρ zero_lt_one θ 0 1
  simp only [zero_smul, zero_add, one_smul, div_one, one_pow, mul_one] at hcalc
  change 0 ≤ deriv (deriv u) θ + u θ
  linarith [hnonneg, hcalc]

private lemma convexOn_of_deriv2_add_nonneg (ρ : PosHomC2Plane)
    (hu_nonneg : ∀ θ : ℝ, 0 ≤ deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ) :
    ConvexOn ℝ Set.univ ρ.1 := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin 2) := z₂ - z₁
  set w : EuclideanSpace ℝ (Fin 2) :=
    if v = 0 then unitCircleVec 0 else WithLp.toLp 2 ![-v 1, v 0]
  have hw_ne : w ≠ 0 := by
    by_cases hv : v = 0
    · simp [w, hv, unitCircleVec_ne_zero]
    · simp only [w, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
      intro h0
      apply hv
      ext i; fin_cases i
      · exact by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
      · exact by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
  have hw_orth : inner ℝ v w = 0 := by
    by_cases hv : v = 0
    · simp [hv]
    · simp only [w, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Fin.sum_univ_two, dotProduct]; ring
  have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_ne)
  have hseg_avoid : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ s : ℝ, (z₁ + ε • w) + s • v ≠ 0 := by
    set c₀ : ℝ := -(inner ℝ z₁ w) / (‖w‖ ^ 2)
    have hne_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ≠ c₀ := by
      rcases le_or_gt c₀ 0 with hc₀ | hc₀
      · filter_upwards [self_mem_nhdsWithin] with ε hε; linarith [Set.mem_Ioi.mp hε]
      · filter_upwards [Ioo_mem_nhdsGT hc₀] with ε hε; exact hε.2.ne
    filter_upwards [hne_ev] with ε hε s hs
    have hinner := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z w) hs
    simp only [inner_add_left, real_inner_smul_left, hw_orth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, inner_zero_left] at hinner
    exact hε (eq_div_of_mul_eq hw_norm_pos.ne' (by linarith))
  have hineq_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ρ.1 (a • (z₁ + ε • w) + b • (z₂ + ε • w)) ≤
        a * ρ.1 (z₁ + ε • w) + b * ρ.1 (z₂ + ε • w) := by
    filter_upwards [hseg_avoid] with ε hε
    set g : ℝ → ℝ := fun s ↦ ρ.1 ((z₁ + ε • w) + s • v)
    have hg_c2 : ContDiff ℝ 2 g :=
      ρ.2.2.1.comp_contDiff (contDiff_const.add (contDiff_id.smul contDiff_const)) hε
    have hg_diff1 : Differentiable ℝ g := hg_c2.differentiable (by norm_num)
    have hg_diff2 : Differentiable ℝ (deriv g) := by
      have h := hg_c2
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at h
      exact h.2.2.differentiable (by norm_num)
    have hg_d2_nonneg : ∀ s : ℝ, 0 ≤ deriv (deriv g) s := fun s ↦ by
      set x : EuclideanSpace ℝ (Fin 2) := (z₁ + ε • w) + s • v
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr (hε s)
      set θ : ℝ := Complex.arg ⟨x 0, x 1⟩
      have hx_eq : x = polarVec ‖x‖ θ := eq_polarVec_norm_arg x
      set α : ℝ := inner ℝ v (unitCircleVec θ)
      set β : ℝ := inner ℝ v (tangentCircleVec θ)
      have hv_decomp : v = α • unitCircleVec θ + β • tangentCircleVec θ := by
        have hα : α = v 0 * Real.cos θ + v 1 * Real.sin θ := inner_unitCircleVec_eq v θ
        have hβ : β = -(v 0 * Real.sin θ) + v 1 * Real.cos θ := inner_tangentCircleVec_eq v θ
        have hpy := Real.cos_sq_add_sin_sq θ
        ext i; fin_cases i
        · change v 0 = (α • unitCircleVec θ + β • tangentCircleVec θ) 0
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            unitCircleVec_apply_zero, tangentCircleVec_apply_zero, hα, hβ]
          calc
            v 0 = v 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hpy, mul_one]
            _ = (v 0 * Real.cos θ + v 1 * Real.sin θ) * Real.cos θ +
                  (-(v 0 * Real.sin θ) + v 1 * Real.cos θ) * -Real.sin θ := by ring
        · change v 1 = (α • unitCircleVec θ + β • tangentCircleVec θ) 1
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            unitCircleVec_apply_one, tangentCircleVec_apply_one, hα, hβ]
          calc
            v 1 = v 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hpy, mul_one]
            _ = (v 0 * Real.cos θ + v 1 * Real.sin θ) * Real.sin θ +
                  (-(v 0 * Real.sin θ) + v 1 * Real.cos θ) * Real.cos θ := by ring
      have hshift : (fun t ↦ g (t + s)) = fun t ↦
          ρ.1 (polarVec ‖x‖ θ + t • (α • unitCircleVec θ + β • tangentCircleVec θ)) := by
        ext t; simp only [g, ← hv_decomp, ← hx_eq, x]; rw [add_smul]; abel_nf
      have hd2_shift : deriv (deriv g) s = deriv (deriv (fun t ↦ g (t + s))) 0 := by
        have h1 : deriv (fun t ↦ g (t + s)) = fun t ↦ deriv g (t + s) :=
          funext fun t ↦ deriv_comp_add_const g s t
        rw [h1, deriv_comp_add_const (deriv g) s 0, zero_add]
      rw [hd2_shift, hshift, deriv2_comp_polarLine ρ hr θ α β]
      exact mul_nonneg (div_nonneg (hu_nonneg θ) hr.le) (sq_nonneg β)
    have hconv_ab : g (a * (0 : ℝ) + b * (1 : ℝ)) ≤ a * g 0 + b * g 1 := by
      simpa [smul_eq_mul] using
        (convexOn_univ_of_deriv2_nonneg hg_diff1 hg_diff2 hg_d2_nonneg).2
          (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
    have hpt : (z₁ + ε • w) + (a * (0 : ℝ) + b * (1 : ℝ)) • v =
        a • (z₁ + ε • w) + b • (z₂ + ε • w) := by
      have h1 : (z₁ + ε • w) + b • v = (1 - b) • z₁ + b • z₂ + ε • w := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have ha' : a = 1 - b := by linarith
      rw [mul_zero, zero_add, mul_one, h1, ← ha']
      calc
        a • z₁ + b • z₂ + ε • w = a • z₁ + b • z₂ + (a + b) • ε • w := by rw [hab, one_smul]
        _ = a • (z₁ + ε • w) + b • (z₂ + ε • w) := by rw [add_smul, smul_add, smul_add]; abel
    have hg0 : g 0 = ρ.1 (z₁ + ε • w) := by simp [g]
    have hg1 : g 1 = ρ.1 (z₂ + ε • w) := by
      change ρ.1 ((z₁ + ε • w) + (1 : ℝ) • v) = ρ.1 (z₂ + ε • w)
      rw [one_smul]; dsimp only [v]; abel_nf
    have hgab : g (a * (0 : ℝ) + b * (1 : ℝ)) = ρ.1 (a • (z₁ + ε • w) + b • (z₂ + ε • w)) := by
      change ρ.1 ((z₁ + ε • w) + (a * (0 : ℝ) + b * (1 : ℝ)) • v) = _; rw [hpt]
    rwa [hg0, hg1, hgab] at hconv_ab
  have hlhs : Filter.Tendsto (fun ε : ℝ ↦ ρ.1 (a • (z₁ + ε • w) + b • (z₂ + ε • w)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (ρ.1 (a • z₁ + b • z₂))) := by
    have hcont : Continuous (fun ε : ℝ ↦ ρ.1 (a • (z₁ + ε • w) + b • (z₂ + ε • w))) :=
      ρ.2.1.comp (((continuous_const.add (continuous_id.smul continuous_const)).const_smul a).add
        ((continuous_const.add (continuous_id.smul continuous_const)).const_smul b))
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hrhs : Filter.Tendsto (fun ε : ℝ ↦ a * ρ.1 (z₁ + ε • w) + b * ρ.1 (z₂ + ε • w))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (a * ρ.1 z₁ + b * ρ.1 z₂)) := by
    have hcont : Continuous (fun ε : ℝ ↦ a * ρ.1 (z₁ + ε • w) + b * ρ.1 (z₂ + ε • w)) :=
      (continuous_const.mul (ρ.2.1.comp (continuous_const.add
        (continuous_id.smul continuous_const)))).add
        (continuous_const.mul (ρ.2.1.comp (continuous_const.add
          (continuous_id.smul continuous_const))))
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto hlhs hrhs hineq_ev

/-- A function `ρ ∈ PosHomC2Plane` is convex on `ℝ²` if and only if its restriction
`u = polarToPeriodic ρ` satisfies `u''(θ) + u(θ) ≥ 0` for all `θ ∈ ℝ`. -/
theorem convexOn_iff_deriv2_add_nonneg (ρ : PosHomC2Plane) :
    ConvexOn ℝ Set.univ ρ.1 ↔
      ∀ θ : ℝ, 0 ≤ deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ :=
  ⟨deriv2_add_nonneg_of_convexOn ρ, convexOn_of_deriv2_add_nonneg ρ⟩

/-- A function `ρ ∈ PosHomC2Plane` is linear if and only if its restriction
`u = polarToPeriodic ρ` satisfies the homogeneous oscillator equation `u''(θ) + u(θ) = 0` for
all `θ ∈ ℝ`. -/
theorem exists_linearMap_eq_iff_deriv2_add_eq_zero (ρ : PosHomC2Plane) :
    (∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, ∀ z, ρ.1 z = L z) ↔
      ∀ θ : ℝ, deriv (deriv (polarToPeriodic ρ).1) θ + (polarToPeriodic ρ).1 θ = 0 := by
  set u : ℝ → ℝ := (polarToPeriodic ρ).1
  constructor
  · rintro ⟨L, hL⟩ θ
    set α : ℝ := L (EuclideanSpace.single 0 1)
    set β : ℝ := L (EuclideanSpace.single 1 1)
    have hL_eval : ∀ z : EuclideanSpace ℝ (Fin 2), L z = α * z 0 + β * z 1 := fun z ↦ by
      have hz : z = z 0 • EuclideanSpace.single 0 (1 : ℝ) +
          z 1 • EuclideanSpace.single 1 (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hu_eq : u = fun t ↦ α * Real.cos t + β * Real.sin t := by
      ext t
      simp only [u, polarToPeriodic_apply, hL, hL_eval, unitCircleVec_apply_zero,
        unitCircleVec_apply_one]
    have hd1 : ∀ t, HasDerivAt u (-α * Real.sin t + β * Real.cos t) t := fun t ↦ by
      rw [hu_eq]
      have h1 := (Real.hasDerivAt_cos t).const_mul α
      have h2 := (Real.hasDerivAt_sin t).const_mul β
      convert h1.add h2 using 1
      ring
    have hd1_eq : deriv u = fun t ↦ -α * Real.sin t + β * Real.cos t :=
      funext fun t ↦ (hd1 t).deriv
    have hd2 : HasDerivAt (deriv u) (-(α * Real.cos θ + β * Real.sin θ)) θ := by
      rw [hd1_eq]
      have h1 := (Real.hasDerivAt_sin θ).const_mul (-α)
      have h2 := (Real.hasDerivAt_cos θ).const_mul β
      convert h1.add h2 using 1
      ring
    rw [hd2.deriv, hu_eq]
    ring
  · intro hode
    have hsol : IsOscillatorSolution 1 0 u := by
      refine ⟨(polarToPeriodic ρ).2.1, fun θ ↦ ?_⟩
      simpa using hode θ
    set α : ℝ := u 0
    set β : ℝ := deriv u 0
    have hu_form : ∀ θ, u θ = α * Real.cos θ + β * Real.sin θ := fun θ ↦ by
      simpa [α, β] using eq_cos_add_sin_of_isOscillatorSolution_zero one_ne_zero hsol θ
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ α * z 0 + β * z 1
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring }
    refine ⟨L, fun z ↦ ?_⟩
    set r : ℝ := ‖z‖
    set θ : ℝ := Complex.arg ⟨z 0, z 1⟩
    have hz_eq : z = polarVec r θ := eq_polarVec_norm_arg z
    have hρ_val : ρ.1 z = r * u θ := by
      conv_lhs => rw [hz_eq]
      exact posHomC2Plane_apply_polarVec ρ (norm_nonneg z) θ
    have hz0 : z 0 = r * Real.cos θ := by
      conv_lhs => rw [hz_eq]; simp
    have hz1 : z 1 = r * Real.sin θ := by
      conv_lhs => rw [hz_eq]; simp
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hρ_val, hu_form θ, hz0, hz1]
    ring

end PolarHessianAndLemma1

end Papers.arxiv_2201_09272.Oscillator

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Degond, Angelika Manhart, Sara
   Merino-Aceituno, Diane Peurichard, Lorenzo Sala, "How environment affects active particle
   swarms: a case study", arXiv:2206.00329, https://arxiv.org/abs/2206.00329, DOI:
   https://doi.org/10.1098/rsos.220791. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Tactic

/-!
# Continuum Active-Particle Swarm Model: Operators and PDE Definitions

This module defines the two-dimensional Euclidean spatial operators, discrete alignment
observables, continuum closure coefficients, the nonlinear continuum PDE model for self-propelled
active particles in an environment of spring-tethered obstacles, and its linearized perturbation
PDE system around uniform steady states from `arXiv:2206.00329v1`.

## Main declarations

* `Papers.arxiv_2206_00329.rot90`, `projPerpReal`, `dotComplex`, `projPerpComplex`:
  quarter-turn rotation, real and complexified orthogonal projections onto `Ω₀⊥`, and
  orthonormal frame identities on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2206_00329.meanFlux`, `meanDirection`: discrete neighbourhood flux `J_k` and
  normalized alignment direction `ᾱ_k`.
* `Papers.arxiv_2206_00329.IsRotationallyInvariant`, `fourierTransform2D`,
  `radialFourierTransform`: 2D Fourier transform and its radial profile.
* `Papers.arxiv_2206_00329.spatialConv`, `spatialConvReal`, `spatialGrad`, `spatialDiv`,
  `spatialDivReal`, `biLaplacian`, `hessianDet`: spatial convolution, gradient, divergence,
  bi-Laplacian, and Hessian determinant operators on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2206_00329.vonMisesPartition`, `vonMisesDensity`, `orientCoeff1`,
  `orientCoeff2`, `orientCoeff3`, `IsOrientClosureProfile`, `transportCoeff`, `viscosityCoeff`:
  von Mises orientation closure constants and macroscopic transport/viscosity coefficients.
* `Papers.arxiv_2206_00329.obstacleDensity`, `fluxVelocity`, `IsContinuumSolution`,
  `IsLinearizedSolution`: nonlinear continuum PDE system and linearized perturbation PDE system
  with classical differentiability guards.

## Source correspondence

* Source: `arXiv:2206.00329v1` (`main.tex`):
  * Section 2.1, `\eqref{eqn:meanDir}`: `meanFlux`, `meanDirection`.
  * Section 2.2.2, `\eqref{eqmacro}`, `\eqref{eq:rhof}`,
    `\eqref{eq:bar_symbol}`, `\eqref{viscocoeff}`, `\eqref{eq:dcoeff}`, `\eqref{eq:c_constants}`:
    `vonMisesPartition`, `vonMisesDensity`, `orientCoeff1`, `orientCoeff2`, `orientCoeff3`,
    `IsOrientClosureProfile`, `transportCoeff`, `viscosityCoeff`, `obstacleDensity`,
    `fluxVelocity`, `IsContinuumSolution`.
  * Section 4.1, `\eqref{eq:linSys}`:
    `fourierTransform2D`, `radialFourierTransform`, `IsLinearizedSolution`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Complex
open scoped RealInnerProductSpace Laplacian

namespace Papers.arxiv_2206_00329

section Geometry2D

/-- Counterclockwise rotation by `π / 2` in `ℝ²`, sending `(v₀, v₁)` to `(-v₁, v₀)`. -/
def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = WithLp.toLp 2 ![-v 1, v 0] := by
  rfl

@[simp]
theorem rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := by
  rfl

@[simp]
theorem rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := by
  rfl

/-- Applying `rot90` twice negates any vector in `ℝ²`. -/
@[simp]
theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  ext j
  fin_cases j <;> simp

/-- `rot90` preserves the Euclidean norm on `ℝ²`. -/
@[simp]
theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rot90_apply_zero, rot90_apply_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

/-- Every vector in `ℝ²` is orthogonal to its image under `rot90`. -/
@[simp]
theorem inner_rot90_right (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot90 v⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, rot90_apply_zero, rot90_apply_one]
  ring

/-- `rot90 v` is orthogonal to `v` in `ℝ²`. -/
@[simp]
theorem inner_rot90_left (v : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 v, v⟫ = 0 := by
  rw [real_inner_comm, inner_rot90_right]

/-- Orthonormal expansion of any `k ∈ ℝ²` in the frame `(Ω₀, rot90 Ω₀)` when `‖Ω₀‖ = 1`. -/
theorem eq_inner_smul_add_inner_rot90_smul {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    (k : EuclideanSpace ℝ (Fin 2)) :
    k = ⟪k, Ω₀⟫ • Ω₀ + ⟪k, rot90 Ω₀⟫ • rot90 Ω₀ := by
  have hunit : Ω₀ 0 ^ 2 + Ω₀ 1 ^ 2 = 1 := by
    have hsq : ‖Ω₀‖ ^ 2 = 1 := by rw [hΩ₀]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  ext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      rot90_apply_zero, rot90_apply_one]
  · linear_combination -k 0 * hunit
  · linear_combination -k 1 * hunit

/-- Parseval identity `‖k‖² = ⟪k, Ω₀⟫² + ⟪k, rot90 Ω₀⟫²` for a unit vector `Ω₀ ∈ ℝ²`. -/
theorem norm_sq_eq_inner_sq_add_inner_rot90_sq {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    (k : EuclideanSpace ℝ (Fin 2)) :
    ‖k‖ ^ 2 = ⟪k, Ω₀⟫ ^ 2 + ⟪k, rot90 Ω₀⟫ ^ 2 := by
  have hunit : Ω₀ 0 ^ 2 + Ω₀ 1 ^ 2 = 1 := by
    have hsq : ‖Ω₀‖ ^ 2 = 1 := by rw [hΩ₀]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [star_trivial, rot90_apply_zero, rot90_apply_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (k 0 * Ω₀ 0 + k 1 * Ω₀ 1)]

/-- `k ∈ ℝ²` is parallel to a unit vector `Ω₀` if and only if `⟪k, rot90 Ω₀⟫ = 0`. -/
theorem inner_rot90_eq_zero_iff_exists_smul {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    (k : EuclideanSpace ℝ (Fin 2)) :
    ⟪k, rot90 Ω₀⟫ = 0 ↔ ∃ c : ℝ, k = c • Ω₀ := by
  constructor
  · intro h
    refine ⟨⟪k, Ω₀⟫, ?_⟩
    conv_lhs => rw [eq_inner_smul_add_inner_rot90_smul hΩ₀ k]
    rw [h, zero_smul, add_zero]
  · rintro ⟨c, rfl⟩
    rw [inner_smul_left, inner_rot90_right, mul_zero]

/-- When `k` is orthogonal to `rot90 Ω₀` for unit `Ω₀`, its norm equals `|⟪k, Ω₀⟫|`. -/
theorem norm_eq_abs_inner_of_inner_rot90_eq_zero {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : ⟪k, rot90 Ω₀⟫ = 0) :
    ‖k‖ = |⟪k, Ω₀⟫| := by
  have hsq : ‖k‖ ^ 2 = |⟪k, Ω₀⟫| ^ 2 := by
    rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hΩ₀ k, hk, sq_abs]
    ring
  nlinarith [norm_nonneg k, abs_nonneg ⟪k, Ω₀⟫]

/-- Orthogonal projection `P_{Ω₀⊥} v = v - ⟪v, Ω₀⟫ • Ω₀` onto the line orthogonal to `Ω₀`. -/
noncomputable def projPerpReal (Ω₀ v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v - ⟪v, Ω₀⟫ • Ω₀

theorem projPerpReal_def (Ω₀ v : EuclideanSpace ℝ (Fin 2)) :
    projPerpReal Ω₀ v = v - ⟪v, Ω₀⟫ • Ω₀ := by
  rfl

/-- For unit `Ω₀`, `projPerpReal Ω₀ v` equals `⟪v, rot90 Ω₀⟫ • rot90 Ω₀`. -/
theorem projPerpReal_eq_inner_rot90_smul {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    projPerpReal Ω₀ v = ⟪v, rot90 Ω₀⟫ • rot90 Ω₀ := by
  rw [projPerpReal_def]
  nth_rw 1 [eq_inner_smul_add_inner_rot90_smul hΩ₀ v]
  abel

/-- For unit `Ω₀`, `projPerpReal Ω₀ Ω₀ = 0`. -/
theorem projPerpReal_self {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1) :
    projPerpReal Ω₀ Ω₀ = 0 := by
  rw [projPerpReal_eq_inner_rot90_smul hΩ₀, inner_rot90_right, zero_smul]

/-- For unit `Ω₀`, `projPerpReal Ω₀ v` is orthogonal to `Ω₀`. -/
theorem inner_projPerpReal_left {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪Ω₀, projPerpReal Ω₀ v⟫ = 0 := by
  rw [projPerpReal_eq_inner_rot90_smul hΩ₀, inner_smul_right, inner_rot90_right, mul_zero]

/-- Complex bilinear pairing `u · w = u₀ w₀ + u₁ w₁` between `u ∈ ℝ²` and `w ∈ ℂ²`. -/
def dotComplex (u : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℂ) : ℂ :=
  ∑ j : Fin 2, (u j : ℂ) * w j

theorem dotComplex_def (u : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℂ) :
    dotComplex u w = ∑ j : Fin 2, (u j : ℂ) * w j := by
  rfl

@[simp]
theorem dotComplex_zero_right (u : EuclideanSpace ℝ (Fin 2)) : dotComplex u 0 = 0 := by
  simp [dotComplex_def]

@[simp]
theorem dotComplex_smul_right (u : EuclideanSpace ℝ (Fin 2)) (c : ℂ) (w : Fin 2 → ℂ) :
    dotComplex u (c • w) = c * dotComplex u w := by
  simp only [dotComplex_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem dotComplex_add_right (u : EuclideanSpace ℝ (Fin 2)) (w₁ w₂ : Fin 2 → ℂ) :
    dotComplex u (w₁ + w₂) = dotComplex u w₁ + dotComplex u w₂ := by
  simp [dotComplex_def, mul_add, Finset.sum_add_distrib]

/-- Complex bilinear pairing of two real vectors coincides with the cast of their inner product. -/
theorem dotComplex_ofReal (u v : EuclideanSpace ℝ (Fin 2)) :
    dotComplex u (fun j ↦ (v j : ℂ)) = (⟪u, v⟫ : ℂ) := by
  rw [dotComplex_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [star_trivial, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Complexified orthogonal projection `P_{Ω₀⊥} w = w - (Ω₀ · w) Ω₀` on `ℂ²`. -/
def projPerpComplex (Ω₀ : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun j ↦ w j - dotComplex Ω₀ w * (Ω₀ j : ℂ)

theorem projPerpComplex_def (Ω₀ : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℂ) :
    projPerpComplex Ω₀ w = fun j ↦ w j - dotComplex Ω₀ w * (Ω₀ j : ℂ) := by
  rfl

@[simp]
theorem projPerpComplex_apply (Ω₀ : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℂ) (j : Fin 2) :
    projPerpComplex Ω₀ w j = w j - dotComplex Ω₀ w * (Ω₀ j : ℂ) := by
  rfl

/-- If `Ω₀ · w = 0`, then `projPerpComplex Ω₀ w = w`. -/
theorem projPerpComplex_of_dotComplex_eq_zero {Ω₀ : EuclideanSpace ℝ (Fin 2)} {w : Fin 2 → ℂ}
    (hw : dotComplex Ω₀ w = 0) :
    projPerpComplex Ω₀ w = w := by
  ext j
  simp [hw]

/-- For unit `Ω₀`, `projPerpComplex Ω₀ w` equals `(rot90 Ω₀ · w) • (rot90 Ω₀)`. -/
theorem projPerpComplex_eq_dotComplex_rot90 {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    (w : Fin 2 → ℂ) :
    projPerpComplex Ω₀ w = fun j ↦ dotComplex (rot90 Ω₀) w * (rot90 Ω₀ j : ℂ) := by
  have hunit : (Ω₀ 0 : ℂ) ^ 2 + (Ω₀ 1 : ℂ) ^ 2 = 1 := by
    have hsq : Ω₀ 0 ^ 2 + Ω₀ 1 ^ 2 = 1 := by
      have h1 : ‖Ω₀‖ ^ 2 = 1 := by rw [hΩ₀]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    exact_mod_cast hsq
  ext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, projPerpComplex_apply, dotComplex_def, Fin.sum_univ_two,
      rot90_apply_zero, rot90_apply_one, Complex.ofReal_neg]
  · linear_combination -w 0 * hunit
  · linear_combination -w 1 * hunit

/-- For unit `Ω₀`, a complex vector `w ∈ ℂ²` satisfies `Ω₀ · w = 0` iff `w = ω • rot90 Ω₀`. -/
theorem dotComplex_eq_zero_iff_exists_smul_rot90 {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    (w : Fin 2 → ℂ) :
    dotComplex Ω₀ w = 0 ↔ ∃ ω : ℂ, w = fun j ↦ ω * (rot90 Ω₀ j : ℂ) := by
  constructor
  · intro hw
    refine ⟨dotComplex (rot90 Ω₀) w, ?_⟩
    have h1 := projPerpComplex_of_dotComplex_eq_zero hw
    have h2 := projPerpComplex_eq_dotComplex_rot90 hΩ₀ w
    exact h1.symm.trans h2
  · rintro ⟨ω, rfl⟩
    rw [dotComplex_def, Fin.sum_univ_two]
    simp only [rot90_apply_zero, rot90_apply_one, Complex.ofReal_neg]
    ring

/-- For unit `Ω₀`, `ω • rot90 Ω₀ = 0` in `ℂ²` if and only if `ω = 0`. -/
theorem smul_rot90_eq_zero_iff {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1) (ω : ℂ) :
    (fun j ↦ ω * (rot90 Ω₀ j : ℂ)) = 0 ↔ ω = 0 := by
  constructor
  · intro h
    have h0 : ω * (-(Ω₀ 1 : ℂ)) = 0 := by
      simpa [rot90_apply_zero] using congr_fun h 0
    have h1 : ω * (Ω₀ 0 : ℂ) = 0 := by
      simpa [rot90_apply_one] using congr_fun h 1
    have hunit : (Ω₀ 0 : ℂ) ^ 2 + (Ω₀ 1 : ℂ) ^ 2 = 1 := by
      have hsq : Ω₀ 0 ^ 2 + Ω₀ 1 ^ 2 = 1 := by
        have h1' : ‖Ω₀‖ ^ 2 = 1 := by rw [hΩ₀]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1'
        simpa [Real.norm_eq_abs, sq_abs] using h1'
      exact_mod_cast hsq
    calc
      ω = ω * ((Ω₀ 0 : ℂ) ^ 2 + (Ω₀ 1 : ℂ) ^ 2) := by rw [hunit, mul_one]
      _ = (ω * (Ω₀ 0 : ℂ)) * (Ω₀ 0 : ℂ) - (ω * (-(Ω₀ 1 : ℂ))) * (Ω₀ 1 : ℂ) := by ring
      _ = 0 := by rw [h0, h1]; ring
  · rintro rfl
    ext j
    simp

end Geometry2D

section DiscreteAlignment

/-- Discrete neighbourhood orientation flux `J_k = ∑_{‖Z_k - Z_j‖ ≤ r_A} α_j`. -/
noncomputable def meanFlux {M : ℕ} (Z α : Fin M → EuclideanSpace ℝ (Fin 2)) (r_A : ℝ)
    (k : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  let _ := Classical.propDecidable
  ∑ j ∈ Finset.univ.filter (fun j ↦ ‖Z k - Z j‖ ≤ r_A), α j

theorem meanFlux_def {M : ℕ} (Z α : Fin M → EuclideanSpace ℝ (Fin 2)) (r_A : ℝ) (k : Fin M) :
    meanFlux Z α r_A k =
      let _ := Classical.propDecidable
      ∑ j ∈ Finset.univ.filter (fun j ↦ ‖Z k - Z j‖ ≤ r_A), α j := by
  rfl

/-- Normalized mean neighbour direction `ᾱ_k = J_k / ‖J_k‖` in the individual-based model. -/
noncomputable def meanDirection {M : ℕ} (Z α : Fin M → EuclideanSpace ℝ (Fin 2)) (r_A : ℝ)
    (k : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  ‖meanFlux Z α r_A k‖⁻¹ • meanFlux Z α r_A k

theorem meanDirection_def {M : ℕ} (Z α : Fin M → EuclideanSpace ℝ (Fin 2)) (r_A : ℝ)
    (k : Fin M) :
    meanDirection Z α r_A k = ‖meanFlux Z α r_A k‖⁻¹ • meanFlux Z α r_A k := by
  rfl

end DiscreteAlignment

section FourierAndOperators

/-- Rotational invariance of a scalar potential `ϕ : ℝ² → ℝ`: `ϕ x` depends only on `‖x‖`. -/
def IsRotationallyInvariant (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → ϕ x = ϕ y

theorem isRotationallyInvariant_def (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsRotationallyInvariant ϕ =
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → ϕ x = ϕ y) := by
  rfl

/-- Two-dimensional Fourier transform `ϕ̂(k) = ∫_{ℝ²} exp(-i ⟪k, x⟫) ϕ(x) dx`. -/
noncomputable def fourierTransform2D (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 2),
    Complex.exp (-Complex.I * (⟪k, x⟫ : ℂ)) * (ϕ x : ℂ)

theorem fourierTransform2D_def (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierTransform2D ϕ k =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪k, x⟫ : ℂ)) * (ϕ x : ℂ) := by
  rfl

/-- Real radial Fourier profile `ϕ̂_z := Re(ϕ̂(z • e₀))` for `z ∈ ℝ`. -/
noncomputable def radialFourierTransform (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) : ℝ :=
  (fourierTransform2D ϕ (z • EuclideanSpace.single 0 (1 : ℝ))).re

theorem radialFourierTransform_def (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) :
    radialFourierTransform ϕ z =
      (fourierTransform2D ϕ (z • EuclideanSpace.single 0 (1 : ℝ))).re := by
  rfl

/-- Spatial convolution `(ρ(·, t) * ϕ)(x)` for a complex-valued scalar field `ρ`. -/
noncomputable def spatialConv (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℂ :=
  MeasureTheory.convolution (fun y ↦ ρ y t) (fun y ↦ (ϕ y : ℂ))
    (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume x

theorem spatialConv_def (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    spatialConv ρ ϕ x t =
      MeasureTheory.convolution (fun y ↦ ρ y t) (fun y ↦ (ϕ y : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume x := by
  rfl

/-- Spatial convolution `(ρ(·, t) * ϕ)(x)` for a real-valued scalar field `ρ`. -/
noncomputable def spatialConvReal (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  MeasureTheory.convolution (fun y ↦ ρ y t) ϕ
    (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume x

theorem spatialConvReal_def (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    spatialConvReal ρ ϕ x t =
      MeasureTheory.convolution (fun y ↦ ρ y t) ϕ
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume x := by
  rfl

/-- Coordinate spatial gradient `∇ f(x) ∈ ℂ²` of a complex scalar field on `ℝ²`. -/
noncomputable def spatialGrad (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun j ↦ fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))

theorem spatialGrad_def (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad f x = fun j ↦ fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

@[simp]
theorem spatialGrad_apply (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    spatialGrad f x j = fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- Spatial divergence `∇ · v(x) ∈ ℂ` of a complex vector field `v : ℝ² → ℂ²`. -/
noncomputable def spatialDiv (v : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ j : Fin 2, fderiv ℝ (fun y ↦ v y j) x (EuclideanSpace.single j (1 : ℝ))

theorem spatialDiv_def (v : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv v x =
      ∑ j : Fin 2, fderiv ℝ (fun y ↦ v y j) x (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- Spatial divergence `∇ · v(x) ∈ ℝ` of a real vector field `v : ℝ² → ℝ²`. -/
noncomputable def spatialDivReal (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 2, fderiv ℝ (fun y ↦ v y j) x (EuclideanSpace.single j (1 : ℝ))

theorem spatialDivReal_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDivReal v x =
      ∑ j : Fin 2, fderiv ℝ (fun y ↦ v y j) x (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- Spatial bi-Laplacian `Δ² f = Δ (Δ f)` on `ℝ²`. -/
noncomputable def biLaplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) : EuclideanSpace ℝ (Fin 2) → F :=
  Δ (Δ f)

theorem biLaplacian_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    biLaplacian f = Δ (Δ f) := by
  rfl

/-- Hessian determinant `det ℍ(f)(x) = ∂₀₀ f · ∂₁₁ f - ∂₀₁ f · ∂₁₀ f` on `ℝ²`. -/
noncomputable def hessianDet (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 (1 : ℝ))) x
      (EuclideanSpace.single 0 (1 : ℝ)) *
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 (1 : ℝ))) x
      (EuclideanSpace.single 1 (1 : ℝ)) -
  fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 (1 : ℝ))) x
      (EuclideanSpace.single 1 (1 : ℝ)) *
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 (1 : ℝ))) x
      (EuclideanSpace.single 0 (1 : ℝ))

theorem hessianDet_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hessianDet f x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 (1 : ℝ))) x
          (EuclideanSpace.single 0 (1 : ℝ)) *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 (1 : ℝ))) x
          (EuclideanSpace.single 1 (1 : ℝ)) -
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 (1 : ℝ))) x
          (EuclideanSpace.single 1 (1 : ℝ)) *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 (1 : ℝ))) x
          (EuclideanSpace.single 0 (1 : ℝ)) := by
  rfl

end FourierAndOperators

section ContinuumParameters

/-- Normalization constant `Z = ∫₀^{2π} exp((ν / d_s) cos θ) dθ` of the von Mises equilibrium. -/
noncomputable def vonMisesPartition (ν d_s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((ν / d_s) * Real.cos θ)

theorem vonMisesPartition_def (ν d_s : ℝ) :
    vonMisesPartition ν d_s =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((ν / d_s) * Real.cos θ) := by
  rfl

/-- Von Mises angular equilibrium `m(θ) = Z⁻¹ exp((ν / d_s) cos θ)` on `[0, 2π]`. -/
noncomputable def vonMisesDensity (ν d_s θ : ℝ) : ℝ :=
  (1 / vonMisesPartition ν d_s) * Real.exp ((ν / d_s) * Real.cos θ)

theorem vonMisesDensity_def (ν d_s θ : ℝ) :
    vonMisesDensity ν d_s θ =
      (1 / vonMisesPartition ν d_s) * Real.exp ((ν / d_s) * Real.cos θ) := by
  rfl

/-- First orientation closure constant `c₁ = ∫₀^{2π} cos θ m(θ) dθ`. -/
noncomputable def orientCoeff1 (ν d_s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity ν d_s θ

theorem orientCoeff1_def (ν d_s : ℝ) :
    orientCoeff1 ν d_s =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity ν d_s θ := by
  rfl

/-- ODE closure relation `(ν / d_s) sin θ g'(θ) + g''(θ) = sin θ` with `h(θ) = g(θ) / sin θ`
on `(0, π)` defining the auxiliary profile for `c₂`. -/
def IsOrientClosureProfile (ν d_s : ℝ) (g h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (ν / d_s) * Real.sin θ * deriv g θ + deriv (deriv g) θ = Real.sin θ ∧
        h θ = g θ / Real.sin θ)

theorem isOrientClosureProfile_def (ν d_s : ℝ) (g h : ℝ → ℝ) :
    IsOrientClosureProfile ν d_s g h =
      (ContDiff ℝ 2 g ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
          (ν / d_s) * Real.sin θ * deriv g θ + deriv (deriv g) θ = Real.sin θ ∧
            h θ = g θ / Real.sin θ) := by
  rfl

/-- Second orientation closure constant
`c₂ = (∫₀^π sin² θ cos θ m(θ) h(θ) dθ) / (∫₀^π sin² θ m(θ) h(θ) dθ)`. -/
noncomputable def orientCoeff2 (ν d_s : ℝ) (h : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ * vonMisesDensity ν d_s θ * h θ) /
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * vonMisesDensity ν d_s θ * h θ)

theorem orientCoeff2_def (ν d_s : ℝ) (h : ℝ → ℝ) :
    orientCoeff2 ν d_s h =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ * vonMisesDensity ν d_s θ * h θ) /
        (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * vonMisesDensity ν d_s θ * h θ) := by
  rfl

/-- Third orientation closure constant `c₃ = d_s / ν`. -/
noncomputable def orientCoeff3 (ν d_s : ℝ) : ℝ :=
  d_s / ν

theorem orientCoeff3_def (ν d_s : ℝ) : orientCoeff3 ν d_s = d_s / ν := by
  rfl

/-- Continuum transport speed `d_i = u₀ c_i`. -/
def transportCoeff (u₀ c : ℝ) : ℝ :=
  u₀ * c

theorem transportCoeff_def (u₀ c : ℝ) : transportCoeff u₀ c = u₀ * c := by
  rfl

/-- Continuum orientation viscosity coefficient `γ_s = (r_A² / 8) (d_s / ν + c₂)`. -/
noncomputable def viscosityCoeff (r_A ν d_s c₂ : ℝ) : ℝ :=
  (r_A ^ 2 / 8) * (d_s / ν + c₂)

theorem viscosityCoeff_def (r_A ν d_s c₂ : ℝ) :
    viscosityCoeff r_A ν d_s c₂ = (r_A ^ 2 / 8) * (d_s / ν + c₂) := by
  rfl

end ContinuumParameters

section ContinuumAndLinearizedPDE

/-- Truncated obstacle density with uniform anchor density `ρ_A = 1`:
`ρ_f(x, t) = 1 + (1/κ) Δ ρ̄_g + (1/κ²) det ℍ(ρ̄_g) - (η/κ²) ∂_t Δ ρ̄_g`. -/
noncomputable def obstacleDensity (κ η : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  1 + (1 / κ) * Δ (fun y ↦ spatialConvReal ρ ϕ y t) x +
    (1 / κ ^ 2) * hessianDet (fun y ↦ spatialConvReal ρ ϕ y t) x -
    (η / κ ^ 2) * deriv (fun s ↦ Δ (fun y ↦ spatialConvReal ρ ϕ y s) x) t

theorem obstacleDensity_def (κ η : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    obstacleDensity κ η ϕ ρ x t =
      1 + (1 / κ) * Δ (fun y ↦ spatialConvReal ρ ϕ y t) x +
        (1 / κ ^ 2) * hessianDet (fun y ↦ spatialConvReal ρ ϕ y t) x -
        (η / κ ^ 2) * deriv (fun s ↦ Δ (fun y ↦ spatialConvReal ρ ϕ y s) x) t := by
  rfl

/-- Continuum transport velocity `c Ω - (1/ζ) ∇ ρ̄_f - (μ/ζ) ∇ ρ_g` (`U` for `c = d₁`,
`V` for `c = d₂`). -/
noncomputable def fluxVelocity (c μ κ ζ η : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c • Ω x t -
    (1 / ζ) • gradient (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t) x -
    (μ / ζ) • gradient (fun y ↦ ρ y t) x

theorem fluxVelocity_def (c μ κ ζ η : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    fluxVelocity c μ κ ζ η ϕ ρ Ω x t =
      c • Ω x t -
        (1 / ζ) • gradient (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t) x -
        (μ / ζ) • gradient (fun y ↦ ρ y t) x := by
  rfl

/-- Classical solution of the nonlinear continuum PDE system for `(ρ_g, Ω)` on `ℝ² × ℝ`:
`∂_t ρ_g + ∇ · (U ρ_g) = 0`, `ρ_g ∂_t Ω + ρ_g (V · ∇) Ω + d₃ P_{Ω⊥} ∇ ρ_g = γ_s P_{Ω⊥} Δ(ρ_g Ω)`,
and unit-vector constraint `‖Ω‖ = 1`, together with pointwise differentiability of all terms. -/
def IsContinuumSolution (μ κ ζ η d₁ d₂ d₃ γ_s : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    DifferentiableAt ℝ (ρ x) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ ρ y t • fluxVelocity d₁ μ κ ζ η ϕ ρ Ω y t) x ∧
    DifferentiableAt ℝ (Ω x) t ∧
    DifferentiableAt ℝ (fun y ↦ Ω y t) x ∧
    ContDiffAt ℝ 2 (fun y ↦ ρ y t • Ω y t) x ∧
    ContDiffAt ℝ 2 (fun y ↦ spatialConvReal ρ ϕ y t) x ∧
    DifferentiableAt ℝ (fun s ↦ Δ (fun y ↦ spatialConvReal ρ ϕ y s) x) t ∧
    DifferentiableAt ℝ (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t) x ∧
    deriv (ρ x) t +
      spatialDivReal (fun y ↦ ρ y t • fluxVelocity d₁ μ κ ζ η ϕ ρ Ω y t) x = 0 ∧
    ρ x t • deriv (Ω x) t +
      ρ x t • fderiv ℝ (fun y ↦ Ω y t) x (fluxVelocity d₂ μ κ ζ η ϕ ρ Ω x t) +
      d₃ • projPerpReal (Ω x t) (gradient (fun y ↦ ρ y t) x) =
      γ_s • projPerpReal (Ω x t) (Δ (fun y ↦ ρ y t • Ω y t) x) ∧
    ‖Ω x t‖ = 1

theorem isContinuumSolution_def (μ κ ζ η d₁ d₂ d₃ γ_s : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsContinuumSolution μ κ ζ η d₁ d₂ d₃ γ_s ϕ ρ Ω =
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        DifferentiableAt ℝ (ρ x) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ ρ y t • fluxVelocity d₁ μ κ ζ η ϕ ρ Ω y t) x ∧
        DifferentiableAt ℝ (Ω x) t ∧
        DifferentiableAt ℝ (fun y ↦ Ω y t) x ∧
        ContDiffAt ℝ 2 (fun y ↦ ρ y t • Ω y t) x ∧
        ContDiffAt ℝ 2 (fun y ↦ spatialConvReal ρ ϕ y t) x ∧
        DifferentiableAt ℝ (fun s ↦ Δ (fun y ↦ spatialConvReal ρ ϕ y s) x) t ∧
        DifferentiableAt ℝ (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t) x ∧
        deriv (ρ x) t +
          spatialDivReal (fun y ↦ ρ y t • fluxVelocity d₁ μ κ ζ η ϕ ρ Ω y t) x = 0 ∧
        ρ x t • deriv (Ω x) t +
          ρ x t • fderiv ℝ (fun y ↦ Ω y t) x (fluxVelocity d₂ μ κ ζ η ϕ ρ Ω x t) +
          d₃ • projPerpReal (Ω x t) (gradient (fun y ↦ ρ y t) x) =
          γ_s • projPerpReal (Ω x t) (Δ (fun y ↦ ρ y t • Ω y t) x) ∧
        ‖Ω x t‖ = 1 := by
  rfl

/-- Classical solution of the linearized continuum PDE system around a uniform state `(ρ₀, Ω₀)`
(with `ρ_A = 1`, `μ̄ = μ/ζ`, `λ̄ = 1/(κ ζ)`, `γ = η/κ`):
1. `∂_t ρ₁ + d₁ Ω₀ · ∇ ρ₁ + d₁ ρ₀ ∇ · Ω₁ = μ̄ ρ₀ Δ ρ₁ + ρ₀ λ̄ (Δ² ρ̄̄₁ - γ Δ² ∂_t ρ̄̄₁)`,
2. `ρ₀ ∂_t Ω₁ + ρ₀ d₂ (Ω₀ · ∇) Ω₁ + d₃ P_{Ω₀⊥} ∇ ρ₁ = γ_s ρ₀ P_{Ω₀⊥} Δ Ω₁`,
3. `Ω₀ · Ω₁ = 0`,
together with pointwise classical differentiability of all differential operators. -/
def IsLinearizedSolution (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (Ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin 2 → ℂ)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    DifferentiableAt ℝ (ρ₁ x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ ρ₁ y t) x ∧
    DifferentiableAt ℝ (Ω₁ x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ Ω₁ y t) x ∧
    ContDiffAt ℝ 4 (fun y ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y t) x ∧
    DifferentiableAt ℝ (fun s ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ x s) t ∧
    ContDiffAt ℝ 4 (fun y ↦ deriv (fun s ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y s) t) x ∧
    deriv (ρ₁ x) t + (d₁ : ℂ) * fderiv ℝ (fun y ↦ ρ₁ y t) x Ω₀ +
      (d₁ : ℂ) * (ρ₀ : ℂ) * spatialDiv (fun y ↦ Ω₁ y t) x =
      ((μ / ζ : ℝ) : ℂ) * (ρ₀ : ℂ) * Δ (fun y ↦ ρ₁ y t) x +
        (ρ₀ : ℂ) * ((1 / (κ * ζ) : ℝ) : ℂ) *
          (biLaplacian (fun y ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y t) x -
            ((η / κ : ℝ) : ℂ) *
              biLaplacian (fun y ↦ deriv (fun s ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y s) t) x) ∧
    (ρ₀ : ℂ) • deriv (Ω₁ x) t +
      ((ρ₀ * d₂ : ℝ) : ℂ) • fderiv ℝ (fun y ↦ Ω₁ y t) x Ω₀ +
      (d₃ : ℂ) • projPerpComplex Ω₀ (spatialGrad (fun y ↦ ρ₁ y t) x) =
      ((γ_s * ρ₀ : ℝ) : ℂ) • projPerpComplex Ω₀ (Δ (fun y ↦ Ω₁ y t) x) ∧
    dotComplex Ω₀ (Ω₁ x t) = 0

theorem isLinearizedSolution_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
    (Ω₁ : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin 2 → ℂ)) :
    IsLinearizedSolution ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ ρ₁ Ω₁ =
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        DifferentiableAt ℝ (ρ₁ x) t ∧
        ContDiffAt ℝ 2 (fun y ↦ ρ₁ y t) x ∧
        DifferentiableAt ℝ (Ω₁ x) t ∧
        ContDiffAt ℝ 2 (fun y ↦ Ω₁ y t) x ∧
        ContDiffAt ℝ 4 (fun y ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y t) x ∧
        DifferentiableAt ℝ (fun s ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ x s) t ∧
        ContDiffAt ℝ 4 (fun y ↦ deriv (fun s ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y s) t) x ∧
        deriv (ρ₁ x) t + (d₁ : ℂ) * fderiv ℝ (fun y ↦ ρ₁ y t) x Ω₀ +
          (d₁ : ℂ) * (ρ₀ : ℂ) * spatialDiv (fun y ↦ Ω₁ y t) x =
          ((μ / ζ : ℝ) : ℂ) * (ρ₀ : ℂ) * Δ (fun y ↦ ρ₁ y t) x +
            (ρ₀ : ℂ) * ((1 / (κ * ζ) : ℝ) : ℂ) *
              (biLaplacian (fun y ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y t) x -
                ((η / κ : ℝ) : ℂ) *
                  biLaplacian
                    (fun y ↦ deriv (fun s ↦ spatialConv (spatialConv ρ₁ ϕ) ϕ y s) t) x) ∧
        (ρ₀ : ℂ) • deriv (Ω₁ x) t +
          ((ρ₀ * d₂ : ℝ) : ℂ) • fderiv ℝ (fun y ↦ Ω₁ y t) x Ω₀ +
          (d₃ : ℂ) • projPerpComplex Ω₀ (spatialGrad (fun y ↦ ρ₁ y t) x) =
          ((γ_s * ρ₀ : ℝ) : ℂ) • projPerpComplex Ω₀ (Δ (fun y ↦ Ω₁ y t) x) ∧
        dotComplex Ω₀ (Ω₁ x t) = 0 := by
  rfl

end ContinuumAndLinearizedPDE

end Papers.arxiv_2206_00329

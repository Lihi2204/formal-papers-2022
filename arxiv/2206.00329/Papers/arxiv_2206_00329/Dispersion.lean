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

public import Papers.arxiv_2206_00329.Defs

import Mathlib.Tactic

/-!
# Plane-Wave Dispersion Relations, Routh–Hurwitz Invariants, and Repulsion Potentials

This module defines plane-wave observables, linear stability and instability predicates,
dispersion functions, parallel and non-parallel dispersion relations, Routh–Hurwitz stability
invariants, explicit compactly supported repulsion potentials, and bifurcation parameters from
Sections 3.1.1 and 4.1 of `arXiv:2206.00329v1`.

## Main declarations

* `Papers.arxiv_2206_00329.planeWaveScalar`, `planeWaveVec`, `HasNontrivialPlaneWave`,
  `IsLinearlyUnstable`, `IsLinearlyStable`, `IsStrictlyLinearlyStable`: plane-wave solutions and
  linear stability/instability predicates.
* `Papers.arxiv_2206_00329.dispF`, `dispG`, `alphaParallelDensity`, `alphaParallelOrient`,
  `dispPoly`, `dispPolySource`, `routhHurwitz1`, `routhHurwitz2`: dispersion functions, parallel
  eigenvalues, non-parallel quadratic dispersion polynomials, and Routh–Hurwitz expressions.
* `Papers.arxiv_2206_00329.agentRepulsionPotential`, `obstacleRepulsionPotential`,
  `obstacleRepulsionProfile`, `stabilityConst`, `normalizedStabilityConst`, `bifurcationParam`:
  explicit compactly supported repulsion potentials and stability/bifurcation parameters.

## Source correspondence

* Source: `arXiv:2206.00329v1` (`main.tex`):
  * Section 3.1.1, `\eqref{potentials}`: `agentRepulsionPotential`, `obstacleRepulsionPotential`,
    `obstacleRepulsionProfile`.
  * Section 4.1, `\eqref{eq:c_0}`,
    `\eqref{eq:bifurcation_parameter}`, `\eqref{eq:FG}`, `\eqref{eq:abbrev}`,
    `\eqref{eq:wave-form-observables}`, `\eqref{alphaA}`, `\eqref{eq:stable_case}`,
    `\eqref{alphaB}`, `\eqref{eq:RH1}`, `\eqref{eq:RH2}`, `\eqref{eq:condition_existence}`:
    `planeWaveScalar`, `planeWaveVec`, `HasNontrivialPlaneWave`, `IsLinearlyUnstable`,
    `IsLinearlyStable`, `IsStrictlyLinearlyStable`, `dispF`, `dispG`, `alphaParallelDensity`,
    `alphaParallelOrient`, `dispPoly`, `dispPolySource`, `routhHurwitz1`, `routhHurwitz2`,
    `stabilityConst`, `normalizedStabilityConst`, `bifurcationParam`.

## Formalization Notes

* Equation `\eqref{alphaB}` in `main.tex` (line 605) prints an extraneous factor `ρ₀` in the term
  `d₁ (ρ₀ d₃ k₁² - d₂ k₀²)`; `dispPoly` records the exact dispersion polynomial from
  `\eqref{eq:condition_existence}` (consistent with `\eqref{eq:linSys}` and `\eqref{eq:RH2}`),
  while `dispPolySource` records the literal printed expression from `\eqref{alphaB}` for the
  compiling counterexample in `PlaneWaveStability.lean`.
-/

public section

open MeasureTheory Complex
open scoped RealInnerProductSpace Laplacian

namespace Papers.arxiv_2206_00329

section PlaneWavesAndDispersion

/-- Scalar plane-wave observable `ρ₁(x, t) = ρAmp * exp(i ⟪k, x⟫ + α t)`. -/
noncomputable def planeWaveScalar (k : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℂ :=
  ρAmp * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ) + α * (t : ℂ))

theorem planeWaveScalar_def (k : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planeWaveScalar k α ρAmp x t =
      ρAmp * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ) + α * (t : ℂ)) := by
  rfl

/-- Vector plane-wave observable `Ω₁(x, t) = ΩAmp * exp(i ⟪k, x⟫ + α t)`. -/
noncomputable def planeWaveVec (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) (ΩAmp : Fin 2 → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Fin 2 → ℂ :=
  fun j ↦ ΩAmp j * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ) + α * (t : ℂ))

theorem planeWaveVec_def (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) (ΩAmp : Fin 2 → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planeWaveVec k α ΩAmp x t =
      fun j ↦ ΩAmp j * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ) + α * (t : ℂ)) := by
  rfl

/-- Existence of a non-trivial plane-wave solution `(ρAmp, ΩAmp) ≠ (0, 0)` of the linearized
PDE system for wave vector `k` and temporal exponent `α`. -/
def HasNontrivialPlaneWave (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) : Prop :=
  ∃ (ρAmp : ℂ) (ΩAmp : Fin 2 → ℂ), (ρAmp ≠ 0 ∨ ΩAmp ≠ 0) ∧
    IsLinearizedSolution ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ
      (planeWaveScalar k α ρAmp) (planeWaveVec k α ΩAmp)

theorem hasNontrivialPlaneWave_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) :
    HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α =
      ∃ (ρAmp : ℂ) (ΩAmp : Fin 2 → ℂ), (ρAmp ≠ 0 ∨ ΩAmp ≠ 0) ∧
        IsLinearizedSolution ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ
          (planeWaveScalar k α ρAmp) (planeWaveVec k α ΩAmp) := by
  rfl

/-- Linear instability of the linearized PDE system around `(ρ₀, Ω₀)`: there exists a
non-trivial plane-wave mode with strictly positive growth rate `Re(α) > 0`. -/
def IsLinearlyUnstable (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ), 0 < α.re ∧
    HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α

theorem isLinearlyUnstable_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsLinearlyUnstable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ =
      ∃ (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ), 0 < α.re ∧
        HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α := by
  rfl

/-- Linear stability (absence of exponentially growing plane-wave modes): `¬ IsLinearlyUnstable`. -/
def IsLinearlyStable (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ¬ IsLinearlyUnstable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ

theorem isLinearlyStable_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ =
      ¬ IsLinearlyUnstable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ := by
  rfl

/-- Strict linear damping of all non-constant modes: every non-trivial plane-wave mode with
`k ≠ 0` has strictly negative growth rate `Re(α) < 0`. -/
def IsStrictlyLinearlyStable (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ), k ≠ 0 →
    HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α → α.re < 0

theorem isStrictlyLinearlyStable_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsStrictlyLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ =
      ∀ (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ), k ≠ 0 →
        HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α → α.re < 0 := by
  rfl

/-- Dispersion function `F(z) = z² (ρ₀ / ζ) ((1/κ) z² ϕ̂_z² - μ)`. -/
noncomputable def dispF (ρ₀ μ κ ζ : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) : ℝ :=
  z ^ 2 * (ρ₀ / ζ) * ((1 / κ) * z ^ 2 * (radialFourierTransform ϕ z) ^ 2 - μ)

theorem dispF_def (ρ₀ μ κ ζ : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) :
    dispF ρ₀ μ κ ζ ϕ z =
      z ^ 2 * (ρ₀ / ζ) * ((1 / κ) * z ^ 2 * (radialFourierTransform ϕ z) ^ 2 - μ) := by
  rfl

/-- Dispersion function `G(z) = 1 + ρ₀ (η / (κ² ζ)) z⁴ ϕ̂_z²`. -/
noncomputable def dispG (ρ₀ κ ζ η : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) : ℝ :=
  1 + ρ₀ * (η / (κ ^ 2 * ζ)) * z ^ 4 * (radialFourierTransform ϕ z) ^ 2

theorem dispG_def (ρ₀ κ ζ η : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) :
    dispG ρ₀ κ ζ η ϕ z =
      1 + ρ₀ * (η / (κ ^ 2 * ζ)) * z ^ 4 * (radialFourierTransform ϕ z) ^ 2 := by
  rfl

/-- `dispG` is strictly positive whenever `ρ₀ ≥ 0`, `ζ > 0`, and `η ≥ 0`. -/
theorem dispG_pos {ρ₀ κ ζ η : ℝ} (hρ₀ : 0 ≤ ρ₀) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) :
    0 < dispG ρ₀ κ ζ η ϕ z := by
  rw [dispG_def]
  have hterm : 0 ≤ ρ₀ * (η / (κ ^ 2 * ζ)) * z ^ 4 * (radialFourierTransform ϕ z) ^ 2 := by
    positivity
  linarith

/-- Parallel density-mode growth rate `α₁(k) = -i d₁ k₀ / G(|k₀|) + F(|k₀|) / G(|k₀|)`
where `k₀ = ⟪k, Ω₀⟫`. -/
noncomputable def alphaParallelDensity (ρ₀ μ κ ζ η d₁ : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -Complex.I * ((d₁ * ⟪k, Ω₀⟫ / dispG ρ₀ κ ζ η ϕ (|⟪k, Ω₀⟫|) : ℝ) : ℂ) +
    ((dispF ρ₀ μ κ ζ ϕ (|⟪k, Ω₀⟫|) / dispG ρ₀ κ ζ η ϕ (|⟪k, Ω₀⟫|) : ℝ) : ℂ)

theorem alphaParallelDensity_def (ρ₀ μ κ ζ η d₁ : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    alphaParallelDensity ρ₀ μ κ ζ η d₁ Ω₀ ϕ k =
      -Complex.I * ((d₁ * ⟪k, Ω₀⟫ / dispG ρ₀ κ ζ η ϕ (|⟪k, Ω₀⟫|) : ℝ) : ℂ) +
        ((dispF ρ₀ μ κ ζ ϕ (|⟪k, Ω₀⟫|) / dispG ρ₀ κ ζ η ϕ (|⟪k, Ω₀⟫|) : ℝ) : ℂ) := by
  rfl

/-- Real part of `alphaParallelDensity` equals `F(|k₀|) / G(|k₀|)`. -/
@[simp]
theorem alphaParallelDensity_re (ρ₀ μ κ ζ η d₁ : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    (alphaParallelDensity ρ₀ μ κ ζ η d₁ Ω₀ ϕ k).re =
      dispF ρ₀ μ κ ζ ϕ (|⟪k, Ω₀⟫|) / dispG ρ₀ κ ζ η ϕ (|⟪k, Ω₀⟫|) := by
  rw [alphaParallelDensity_def]
  simp

/-- Parallel orientation-mode growth rate `α₂(k) = -i d₂ k₀ - ‖k‖² γ_s`. -/
noncomputable def alphaParallelOrient (d₂ γ_s : ℝ)
    (Ω₀ k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -Complex.I * ((d₂ * ⟪k, Ω₀⟫ : ℝ) : ℂ) - ((‖k‖ ^ 2 * γ_s : ℝ) : ℂ)

theorem alphaParallelOrient_def (d₂ γ_s : ℝ)
    (Ω₀ k : EuclideanSpace ℝ (Fin 2)) :
    alphaParallelOrient d₂ γ_s Ω₀ k =
      -Complex.I * ((d₂ * ⟪k, Ω₀⟫ : ℝ) : ℂ) - ((‖k‖ ^ 2 * γ_s : ℝ) : ℂ) := by
  rfl

/-- Real part of `alphaParallelOrient` equals `-(‖k‖² * γ_s)`. -/
@[simp]
theorem alphaParallelOrient_re (d₂ γ_s : ℝ)
    (Ω₀ k : EuclideanSpace ℝ (Fin 2)) :
    (alphaParallelOrient d₂ γ_s Ω₀ k).re = -(‖k‖ ^ 2 * γ_s) := by
  rw [alphaParallelOrient_def]
  simp [-Complex.ofReal_pow]

/-- Exact quadratic dispersion polynomial in `α` for wave vector `k`:
`G α² + α [G ‖k‖² γ_s - F + i k₀ (G d₂ + d₁)] + d₁ (d₃ k₁² - d₂ k₀²) - ‖k‖² γ_s F`
`+ i (d₁ k₀ ‖k‖² γ_s - d₂ k₀ F)`. -/
noncomputable def dispPoly (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) : ℂ :=
  (dispG ρ₀ κ ζ η ϕ ‖k‖ : ℂ) * α ^ 2 +
    α * (((dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
      Complex.I * ((⟪k, Ω₀⟫ * (dispG ρ₀ κ ζ η ϕ ‖k‖ * d₂ + d₁) : ℝ) : ℂ)) +
    ((d₁ * (d₃ * ⟪k, rot90 Ω₀⟫ ^ 2 - d₂ * ⟪k, Ω₀⟫ ^ 2) -
      ‖k‖ ^ 2 * γ_s * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
    Complex.I * ((d₁ * ⟪k, Ω₀⟫ * ‖k‖ ^ 2 * γ_s -
      d₂ * ⟪k, Ω₀⟫ * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ)

theorem dispPoly_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) :
    dispPoly ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α =
      (dispG ρ₀ κ ζ η ϕ ‖k‖ : ℂ) * α ^ 2 +
        α * (((dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
          Complex.I * ((⟪k, Ω₀⟫ * (dispG ρ₀ κ ζ η ϕ ‖k‖ * d₂ + d₁) : ℝ) : ℂ)) +
        ((d₁ * (d₃ * ⟪k, rot90 Ω₀⟫ ^ 2 - d₂ * ⟪k, Ω₀⟫ ^ 2) -
          ‖k‖ ^ 2 * γ_s * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
        Complex.I * ((d₁ * ⟪k, Ω₀⟫ * ‖k‖ ^ 2 * γ_s -
          d₂ * ⟪k, Ω₀⟫ * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) := by
  rfl

/-- Unrepaired quadratic expression containing the extraneous factor `ρ₀` in front of `d₃ k₁²`,
retained to state the compiling counterexample when `ρ₀ ≠ 1`. -/
noncomputable def dispPolySource (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) : ℂ :=
  (dispG ρ₀ κ ζ η ϕ ‖k‖ : ℂ) * α ^ 2 +
    α * (((dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
      Complex.I * ((⟪k, Ω₀⟫ * (dispG ρ₀ κ ζ η ϕ ‖k‖ * d₂ + d₁) : ℝ) : ℂ)) +
    ((d₁ * (ρ₀ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2 - d₂ * ⟪k, Ω₀⟫ ^ 2) -
      ‖k‖ ^ 2 * γ_s * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
    Complex.I * ((d₁ * ⟪k, Ω₀⟫ * ‖k‖ ^ 2 * γ_s -
      d₂ * ⟪k, Ω₀⟫ * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ)

theorem dispPolySource_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) :
    dispPolySource ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α =
      (dispG ρ₀ κ ζ η ϕ ‖k‖ : ℂ) * α ^ 2 +
        α * (((dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
          Complex.I * ((⟪k, Ω₀⟫ * (dispG ρ₀ κ ζ η ϕ ‖k‖ * d₂ + d₁) : ℝ) : ℂ)) +
        ((d₁ * (ρ₀ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2 - d₂ * ⟪k, Ω₀⟫ ^ 2) -
          ‖k‖ ^ 2 * γ_s * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) +
        Complex.I * ((d₁ * ⟪k, Ω₀⟫ * ‖k‖ ^ 2 * γ_s -
          d₂ * ⟪k, Ω₀⟫ * dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℝ) : ℂ) := by
  rfl

/-- First Routh–Hurwitz quantity `G(‖k‖) ‖k‖² γ_s - F(‖k‖)`. -/
noncomputable def routhHurwitz1 (ρ₀ μ κ ζ η γ_s : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖

theorem routhHurwitz1_def (ρ₀ μ κ ζ η γ_s : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    routhHurwitz1 ρ₀ μ κ ζ η γ_s ϕ k =
      dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖ := by
  rfl

/-- Second Routh–Hurwitz quantity `H(k)` for complex quadratic root stability. -/
noncomputable def routhHurwitz2 (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖) ^ 2 *
      (d₁ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2) -
    γ_s * dispF ρ₀ μ κ ζ ϕ ‖k‖ * ‖k‖ ^ 2 *
      ((d₁ - d₂ * dispG ρ₀ κ ζ η ϕ ‖k‖) ^ 2 * ⟪k, Ω₀⟫ ^ 2 +
        (dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖) ^ 2)

theorem routhHurwitz2_def (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ)
    (Ω₀ : EuclideanSpace ℝ (Fin 2)) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    routhHurwitz2 ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k =
      (dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖) ^ 2 *
          (d₁ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2) -
        γ_s * dispF ρ₀ μ κ ζ ϕ ‖k‖ * ‖k‖ ^ 2 *
          ((d₁ - d₂ * dispG ρ₀ κ ζ η ϕ ‖k‖) ^ 2 * ⟪k, Ω₀⟫ ^ 2 +
            (dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s - dispF ρ₀ μ κ ζ ϕ ‖k‖) ^ 2) := by
  rfl

end PlaneWavesAndDispersion

section ExplicitPotentials

/-- Compactly supported agent-agent repulsion potential
`ψ(x) = (6 μ / (π r_R²)) (max (1 - ‖x‖ / r_R) 0)²`. -/
noncomputable def agentRepulsionPotential (μ r_R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (6 * μ / (Real.pi * r_R ^ 2)) * (max (1 - ‖x‖ / r_R) 0) ^ 2

theorem agentRepulsionPotential_def (μ r_R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    agentRepulsionPotential μ r_R x =
      (6 * μ / (Real.pi * r_R ^ 2)) * (max (1 - ‖x‖ / r_R) 0) ^ 2 := by
  rfl

/-- Compactly supported agent-obstacle repulsion potential
`ϕ(x) = (3 C_ϕ / (2 π τ)) (max (1 - ‖x‖ / τ) 0)²`. -/
noncomputable def obstacleRepulsionPotential (C_ϕ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 * C_ϕ / (2 * Real.pi * τ)) * (max (1 - ‖x‖ / τ) 0) ^ 2

theorem obstacleRepulsionPotential_def (C_ϕ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleRepulsionPotential C_ϕ τ x =
      (3 * C_ϕ / (2 * Real.pi * τ)) * (max (1 - ‖x‖ / τ) 0) ^ 2 := by
  rfl

/-- One-dimensional radial profile `r ↦ (3 C_ϕ / (2 π τ)) (max (1 - r / τ) 0)²` of
`obstacleRepulsionPotential`. -/
noncomputable def obstacleRepulsionProfile (C_ϕ τ r : ℝ) : ℝ :=
  (3 * C_ϕ / (2 * Real.pi * τ)) * (max (1 - r / τ) 0) ^ 2

theorem obstacleRepulsionProfile_def (C_ϕ τ r : ℝ) :
    obstacleRepulsionProfile C_ϕ τ r =
      (3 * C_ϕ / (2 * Real.pi * τ)) * (max (1 - r / τ) 0) ^ 2 := by
  rfl

/-- `obstacleRepulsionPotential` evaluates `obstacleRepulsionProfile` at `‖x‖`. -/
theorem obstacleRepulsionPotential_eq_profile (C_ϕ τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleRepulsionPotential C_ϕ τ x = obstacleRepulsionProfile C_ϕ τ ‖x‖ := by
  rfl

/-- `obstacleRepulsionPotential` is rotationally invariant for all `C_ϕ, τ ∈ ℝ`. -/
theorem isRotationallyInvariant_obstacleRepulsionPotential (C_ϕ τ : ℝ) :
    IsRotationallyInvariant (obstacleRepulsionPotential C_ϕ τ) := by
  rw [isRotationallyInvariant_def]
  intro x y hxy
  rw [obstacleRepulsionPotential_def, obstacleRepulsionPotential_def, hxy]

/-- Critical stability constant `c₀ = sup_{z ≥ 0} z² ϕ̂_z²`. -/
noncomputable def stabilityConst (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun z : ℝ ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2) '' Set.Ici (0 : ℝ))

theorem stabilityConst_def (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    stabilityConst ϕ =
      sSup ((fun z : ℝ ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2) '' Set.Ici (0 : ℝ)) := by
  rfl

/-- Normalized critical stability constant `c₀' = c₀ / C_ϕ²` for `obstacleRepulsionPotential`. -/
noncomputable def normalizedStabilityConst (C_ϕ τ : ℝ) : ℝ :=
  stabilityConst (obstacleRepulsionPotential C_ϕ τ) / C_ϕ ^ 2

theorem normalizedStabilityConst_def (C_ϕ τ : ℝ) :
    normalizedStabilityConst C_ϕ τ =
      stabilityConst (obstacleRepulsionPotential C_ϕ τ) / C_ϕ ^ 2 := by
  rfl

/-- Dimensionless bifurcation parameter `b_p = μ κ / (C_ϕ² c₀')`. -/
noncomputable def bifurcationParam (μ κ C_ϕ τ : ℝ) : ℝ :=
  μ * κ / (C_ϕ ^ 2 * normalizedStabilityConst C_ϕ τ)

theorem bifurcationParam_def (μ κ C_ϕ τ : ℝ) :
    bifurcationParam μ κ C_ϕ τ =
      μ * κ / (C_ϕ ^ 2 * normalizedStabilityConst C_ϕ τ) := by
  rfl

end ExplicitPotentials

end Papers.arxiv_2206_00329

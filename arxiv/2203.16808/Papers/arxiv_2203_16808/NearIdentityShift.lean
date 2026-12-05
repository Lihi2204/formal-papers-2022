/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.Defs
public import Papers.arxiv_2203_16808.PeriodicBVP

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Near-Identity Coordinate Change and Shifted Fast-Time System (`arXiv:2203.16808v1`)

Near-identity boundary-layer coordinate transformation, transformed fast-time oscillatory system,
equilibrium-at-origin identities, periodicity, spatial regularity, and exact trajectory equivalence
in Appendix B of Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging with
Application to Bio-Inspired 3D Source Seeking* (`arXiv:2203.16808v1`,
`3d_source_seeking.tex`):

1. **Near-identity transformation (`nearIdZ`, `nearIdY`)**:
   `z = y - φ₀(x) - ε φ₁(x, θ) - ε² φ₂(x, θ)` and `y = z + φ₀(x) + ε φ₁(x, θ) + ε² φ₂(x, θ)`.
2. **Shifted fast-time system (`shiftedV1`, `shiftedV2`, `shiftedH1`, `shiftedH2`, `shiftedV3`,
   `shiftedH3`, `IsShiftedSingPertSolIn`, `IsShiftedSingPertSolOn`)**: rescaled dynamics under
   `τ = ω (t - t₀)` (`ω = (ε ^ 2)⁻¹`, fast phase `θ = τ + (ε ^ 2)⁻¹ * t₀`).
3. **Origin equilibria, regularity, and trajectory equivalence (`shiftedV1_zero`,
   `shiftedV2_zero`, `shiftedH1_zero`, `shiftedH2_zero`,
   `IsRegularSingPert.isSingPertSolIn_iff_isShiftedSingPertSolIn`,
   `IsRegularSingPert.isSingPertSolIn_of_isShiftedSingPertSolIn`)**.

## Main declarations

* `Papers.arxiv_2203_16808.nearIdZ`, `Papers.arxiv_2203_16808.nearIdY`,
  `Papers.arxiv_2203_16808.nearIdZ_nearIdY`, `Papers.arxiv_2203_16808.nearIdY_nearIdZ`.
* `Papers.arxiv_2203_16808.shiftedV1`, `Papers.arxiv_2203_16808.shiftedV2`,
  `Papers.arxiv_2203_16808.shiftedH1`, `Papers.arxiv_2203_16808.shiftedH2`,
  `Papers.arxiv_2203_16808.shiftedV3`, `Papers.arxiv_2203_16808.shiftedH3`.
* `Papers.arxiv_2203_16808.IsShiftedSingPertSolIn`,
  `Papers.arxiv_2203_16808.IsShiftedSingPertSolOn`.
* `Papers.arxiv_2203_16808.shiftedV1_zero`, `Papers.arxiv_2203_16808.shiftedV2_zero`,
  `Papers.arxiv_2203_16808.shiftedH1_zero`, `Papers.arxiv_2203_16808.shiftedH2_zero`.
* `Papers.arxiv_2203_16808.IsRegularSingPert.isSingPertSolIn_iff_isShiftedSingPertSolIn`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.isSingPertSolIn_of_isShiftedSingPertSolIn`.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`):
  - : `Papers.arxiv_2203_16808.nearIdZ`,
    `Papers.arxiv_2203_16808.nearIdY`, `Papers.arxiv_2203_16808.nearIdZ_nearIdY`,
    `Papers.arxiv_2203_16808.nearIdY_nearIdZ`.
  - , :
    `Papers.arxiv_2203_16808.shiftedV1`, `Papers.arxiv_2203_16808.shiftedV2`,
    `Papers.arxiv_2203_16808.shiftedH1`, `Papers.arxiv_2203_16808.shiftedH2`,
    `Papers.arxiv_2203_16808.shiftedV3`, `Papers.arxiv_2203_16808.shiftedH3`,
    `Papers.arxiv_2203_16808.IsShiftedSingPertSolIn`,
    `Papers.arxiv_2203_16808.IsShiftedSingPertSolOn`,
    `Papers.arxiv_2203_16808.shiftedV1_zero`, `Papers.arxiv_2203_16808.shiftedV2_zero`,
    `Papers.arxiv_2203_16808.shiftedH1_zero`, `Papers.arxiv_2203_16808.shiftedH2_zero`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.isSingPertSolIn_iff_isShiftedSingPertSolIn`.

## Formalization Notes

1. In  (`arXiv:2203.16808v1`, lines 359–390), substituting
   `t = t₀ + ε² τ` (`ω = 1 / ε²`) into `f_i(x, y, ω t)` and `g_i(x, y, ω t)` yields the fast
   phase `θ = τ + ω t₀ = τ + (ε ^ 2)⁻¹ * t₀` (which equals `τ` only when `t₀ = 0`). Evaluating
   `φ_i` and `v_i, h_i` at `θ = τ + (ε ^ 2)⁻¹ * t₀` preserves exact trajectory equivalence and
   uniform-in-`t₀` remainder bounds for all `t₀ ∈ ℝ`.
2. In  (`arXiv:2203.16808v1`, line 388), `h₂` evaluates
   `∂_w g₁(x, w, τ)|_{w = φ₀(x)}` at `φ₀(x)` rather than `z + φ₀(x)`, leaving an
   `ε² (∂_w g₁(x, z + φ₀(x), θ) - ∂_w g₁(x, φ₀(x), θ)) φ₁(x, θ)` contribution in `ε³ h₃`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2203_16808

open ODE

universe u

/-! ### 1. Near-Identity Boundary-Layer Coordinate Change -/

section NearIdentityCoords

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near-identity shifted fast coordinate `z = y - φ₀(x) - ε φ₁(x, τ) - ε² φ₂(x, τ)`. -/
noncomputable def nearIdZ (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (ε : ℝ) (x : E) (y : F) (τ : ℝ) : F :=
  y - φ₀ x - ε • reducedPhi1 φ₀ A T f₁ g₁ x τ - (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.nearIdZ`. -/
theorem nearIdZ_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (ε : ℝ) (x : E) (y : F) (τ : ℝ) : nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x y τ =
      y - φ₀ x - ε • reducedPhi1 φ₀ A T f₁ g₁ x τ -
        (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ := rfl

/-- Inverse near-identity coordinate map `y = z + φ₀(x) + ε φ₁(x, τ) + ε² φ₂(x, τ)`. -/
noncomputable def nearIdY (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (ε : ℝ) (x : E) (z : F) (τ : ℝ) : F :=
  z + φ₀ x + ε • reducedPhi1 φ₀ A T f₁ g₁ x τ + (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.nearIdY`. -/
theorem nearIdY_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (ε : ℝ) (x : E) (z : F) (τ : ℝ) : nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z τ =
      z + φ₀ x + ε • reducedPhi1 φ₀ A T f₁ g₁ x τ +
        (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ := rfl

/-- Left-inverse property `nearIdZ ... (nearIdY ... z) = z`. -/
@[simp, grind =] theorem nearIdZ_nearIdY (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (ε : ℝ) (x : E) (z : F) (τ : ℝ) :
    nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z τ) τ = z := by
  simp only [nearIdZ_def, nearIdY_def]; abel

/-- Right-inverse property `nearIdY ... (nearIdZ ... y) = y`. -/
@[simp, grind =] theorem nearIdY_nearIdZ (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (ε : ℝ) (x : E) (y : F) (τ : ℝ) :
    nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x y τ) τ = y := by
  simp only [nearIdZ_def, nearIdY_def]; abel

/-- At `ε = 0`, `nearIdZ` reduces to `y - φ₀ x`. -/
@[simp, grind =] theorem nearIdZ_zero_eps (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (y : F) (τ : ℝ) :
    nearIdZ φ₀ A T f₁ f₂ g₁ g₂ 0 x y τ = y - φ₀ x := by simp [nearIdZ_def]

/-- At `ε = 0`, `nearIdY` reduces to `z + φ₀ x`. -/
@[simp, grind =] theorem nearIdY_zero_eps (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (z : F) (τ : ℝ) :
    nearIdY φ₀ A T f₁ f₂ g₁ g₂ 0 x z τ = z + φ₀ x := by simp [nearIdY_def]

/-- `T`-periodicity of `nearIdZ` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.nearIdZ_periodic [FiniteDimensional ℝ F] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (ε : ℝ) (x : E) (y : F) (τ : ℝ) :
    nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x y (τ + T) = nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x y τ := by
  simp only [nearIdZ_def, hreg.reducedPhi1_periodic x τ, hreg.reducedPhi2_periodic x τ]

/-- `T`-periodicity of `nearIdY` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.nearIdY_periodic [FiniteDimensional ℝ F] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (ε : ℝ) (x : E) (z : F) (τ : ℝ) :
    nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z (τ + T) = nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z τ := by
  simp only [nearIdY_def, hreg.reducedPhi1_periodic x τ, hreg.reducedPhi2_periodic x τ]

end NearIdentityCoords

/-! ### 2. Shifted Fast-Time Vector Fields and Solution Predicates -/

section ShiftedSystemDefs

section
variable {E F : Type u} [Add F]

/-- First-order shifted slow vector field `v₁(x, z, τ) = f₁(x, z + φ₀ x, τ)`. -/
def shiftedV1 (φ₀ : E → F) (f₁ : E → F → ℝ → E) (x : E) (z : F) (τ : ℝ) : E :=
  f₁ x (z + φ₀ x) τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.shiftedV1`. -/
theorem shiftedV1_def (φ₀ : E → F) (f₁ : E → F → ℝ → E) (x : E) (z : F) (τ : ℝ) :
    shiftedV1 φ₀ f₁ x z τ = f₁ x (z + φ₀ x) τ := rfl
end

section
variable {E F : Type u} [AddZeroClass F]

/-- At `z = 0`, `shiftedV1` agrees with `reducedTildeF1` (`v₁(x, 0, τ) = \tilde{f}_1(x, τ)`). -/
@[simp, grind =] theorem shiftedV1_zero (φ₀ : E → F) (f₁ : E → F → ℝ → E) (x : E) (τ : ℝ) :
    shiftedV1 φ₀ f₁ x 0 τ = reducedTildeF1 φ₀ f₁ x τ := by simp [shiftedV1_def]
end

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second-order shifted slow vector field
`v₂(x, z, τ) = f₂(x, z + φ₀ x, τ) + C(x, z + φ₀ x, τ) φ₁(x, τ)`. -/
noncomputable def shiftedV2 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (z : F) (τ : ℝ) : E :=
  f₂ x (z + φ₀ x) τ + reducedC f₁ x (z + φ₀ x) τ (reducedPhi1 φ₀ A T f₁ g₁ x τ)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.shiftedV2`. -/
theorem shiftedV2_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (g₁ : E → F → ℝ → F) (x : E) (z : F) (τ : ℝ) : shiftedV2 φ₀ A T f₁ f₂ g₁ x z τ =
      f₂ x (z + φ₀ x) τ + reducedC f₁ x (z + φ₀ x) τ (reducedPhi1 φ₀ A T f₁ g₁ x τ) := rfl

/-- First-order shifted boundary-layer vector field
`h₁(x, z, τ) = g₁(x, z + φ₀ x, τ) - ∂_x φ₀(x) f₁(x, z + φ₀ x, τ) - b₁(x, τ)`. -/
noncomputable def shiftedH1 (φ₀ : E → F) (f₁ : E → F → ℝ → E) (g₁ : E → F → ℝ → F)
    (x : E) (z : F) (τ : ℝ) : F :=
  g₁ x (z + φ₀ x) τ - fderiv ℝ φ₀ x (f₁ x (z + φ₀ x) τ) - reducedB1 φ₀ f₁ g₁ x τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.shiftedH1`. -/
theorem shiftedH1_def (φ₀ : E → F) (f₁ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (z : F)
    (τ : ℝ) : shiftedH1 φ₀ f₁ g₁ x z τ =
      g₁ x (z + φ₀ x) τ - fderiv ℝ φ₀ x (f₁ x (z + φ₀ x) τ) - reducedB1 φ₀ f₁ g₁ x τ := rfl

/-- Second-order shifted boundary-layer vector field
`h₂(x, z, τ) = g₂(x, z + φ₀ x, τ) - ∂_x φ₀(x) f₂(x, z + φ₀ x, τ)
  - ∂_x φ₁(x, τ) f₁(x, z + φ₀ x, τ) + ∂_w g₁(x, w, τ)|_{w = φ₀ x} φ₁(x, τ) - b₂(x, τ)`. -/
noncomputable def shiftedH2 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (z : F) (τ : ℝ) : F :=
  g₂ x (z + φ₀ x) τ - fderiv ℝ φ₀ x (f₂ x (z + φ₀ x) τ) -
    fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ) x (f₁ x (z + φ₀ x) τ) +
    fderiv ℝ (fun w ↦ g₁ x w τ) (φ₀ x) (reducedPhi1 φ₀ A T f₁ g₁ x τ) -
    reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.shiftedH2`. -/
theorem shiftedH2_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (x : E) (z : F) (τ : ℝ) : shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ x z τ =
      g₂ x (z + φ₀ x) τ - fderiv ℝ φ₀ x (f₂ x (z + φ₀ x) τ) -
        fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ) x (f₁ x (z + φ₀ x) τ) +
        fderiv ℝ (fun w ↦ g₁ x w τ) (φ₀ x) (reducedPhi1 φ₀ A T f₁ g₁ x τ) -
        reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x τ := rfl

/-- Exact transformed slow right-hand side `(ε ^ 2) • singPertTotalX ...` at `t = t₀ + ε² τ`
and `y = nearIdY ... ε x z (τ + (ε ^ 2)⁻¹ * t₀)`. -/
noncomputable def exactTauRHSX (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E) (g₁ g₂ : E → F → ℝ → F)
    (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) : E :=
  (ε ^ 2) • singPertTotalX f₁ f₂ f₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ) x
    (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z (τ + (ε ^ 2)⁻¹ * t₀))

/-- Definitional unfolding of `Papers.arxiv_2203_16808.exactTauRHSX`. -/
theorem exactTauRHSX_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (f₃ : E → F → ℝ → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) :
    exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ =
      (ε ^ 2) • singPertTotalX f₁ f₂ f₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ) x
        (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z (τ + (ε ^ 2)⁻¹ * t₀)) := rfl

/-- Exact transformed fast right-hand side `dz/dτ` under `t = t₀ + ε² τ` and
`z = nearIdZ ... ε x y (τ + (ε ^ 2)⁻¹ * t₀)`. -/
noncomputable def exactTauRHSZ (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) : F :=
  let θ := τ + (ε ^ 2)⁻¹ * t₀; let dx := exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ
  (ε ^ 2) • singPertTotalY φ₀ A g₁ g₂ g₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ) x
      (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z θ) - fderiv ℝ φ₀ x dx -
    ε • (A (reducedPhi1 φ₀ A T f₁ g₁ x θ) + reducedB1 φ₀ f₁ g₁ x θ) -
    ε • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x dx -
    (ε ^ 2) • (A (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x θ) + reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x θ) -
    (ε ^ 2) • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx

/-- Definitional unfolding of `Papers.arxiv_2203_16808.exactTauRHSZ`. -/
theorem exactTauRHSZ_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (f₃ : E → F → ℝ → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) :
    exactTauRHSZ φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε x z τ =
      let θ := τ + (ε ^ 2)⁻¹ * t₀; let dx := exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ
      (ε ^ 2) • singPertTotalY φ₀ A g₁ g₂ g₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ) x
          (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z θ) - fderiv ℝ φ₀ x dx -
        ε • (A (reducedPhi1 φ₀ A T f₁ g₁ x θ) + reducedB1 φ₀ f₁ g₁ x θ) -
        ε • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x dx -
        (ε ^ 2) • (A (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x θ) + reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x θ) -
        (ε ^ 2) • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx := rfl

/-- Third-order shifted slow remainder `v₃(x, z, τ, ε)`, defined
for `0 < ε` so that `dx/dτ = ε v₁ + ε² v₂ + ε³ v₃` holds identically under `t = t₀ + ε² τ`. -/
noncomputable def shiftedV3 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E) (g₁ g₂ : E → F → ℝ → F)
    (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) : E :=
  if 0 < ε then let θ := τ + (ε ^ 2)⁻¹ * t₀
    (ε ^ 3)⁻¹ • (exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ -
      (ε • shiftedV1 φ₀ f₁ x z θ + (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ x z θ)) else 0

/-- Definitional unfolding of `Papers.arxiv_2203_16808.shiftedV3`. -/
theorem shiftedV3_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (f₃ : E → F → ℝ → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) :
    shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ = if 0 < ε then let θ := τ + (ε ^ 2)⁻¹ * t₀
      (ε ^ 3)⁻¹ • (exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ -
        (ε • shiftedV1 φ₀ f₁ x z θ + (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ x z θ)) else 0 := rfl

/-- Third-order shifted boundary-layer remainder `h₃(x, z, τ, ε)`,
defined for `0 < ε` so that `dz/dτ = A z + ε h₁ + ε² h₂ + ε³ h₃` holds identically under
`t = t₀ + ε² τ`. -/
noncomputable def shiftedH3 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) : F :=
  if 0 < ε then let θ := τ + (ε ^ 2)⁻¹ * t₀
    (ε ^ 3)⁻¹ • (exactTauRHSZ φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε x z τ -
      (A z + ε • shiftedH1 φ₀ f₁ g₁ x z θ + (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ x z θ)) else 0

/-- Definitional unfolding of `Papers.arxiv_2203_16808.shiftedH3`. -/
theorem shiftedH3_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) (f₁ f₂ : E → F → ℝ → E)
    (f₃ : E → F → ℝ → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (t₀ ε : ℝ) (x : E) (z : F) (τ : ℝ) :
    shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε x z τ = if 0 < ε then let θ := τ + (ε ^ 2)⁻¹ * t₀
      (ε ^ 3)⁻¹ • (exactTauRHSZ φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε x z τ -
        (A z + ε • shiftedH1 φ₀ f₁ g₁ x z θ + (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ x z θ))
    else 0 := rfl

/-- Solution predicate for the shifted fast-time system on a
fast-time interval `J` starting from `(x₀, z₀)` at `τ = 0`, with slow state in `X ⊆ E` and phase
`θ = τ + (ε ^ 2)⁻¹ * t₀`. -/
def IsShiftedSingPertSolIn (X : Set E) (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (t₀ ε : ℝ) (J : Set ℝ) (x₀ : E) (z₀ : F) (x : ℝ → E) (z : ℝ → F) : Prop :=
  x 0 = x₀ ∧ z 0 = z₀ ∧ ∀ τ ∈ J, let θ := τ + (ε ^ 2)⁻¹ * t₀
    x τ ∈ X ∧
      HasDerivWithinAt x (ε • shiftedV1 φ₀ f₁ (x τ) (z τ) θ +
        (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x τ) (z τ) θ +
        (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x τ) (z τ) τ) J τ ∧
      HasDerivWithinAt z (A (z τ) + ε • shiftedH1 φ₀ f₁ g₁ (x τ) (z τ) θ +
        (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x τ) (z τ) θ +
        (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x τ) (z τ) τ) J τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.IsShiftedSingPertSolIn`. -/
theorem isShiftedSingPertSolIn_def (X : Set E) (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E) (g₁ g₂ : E → F → ℝ → F)
    (g₃ : E → F → ℝ → ℝ → F) (t₀ ε : ℝ) (J : Set ℝ) (x₀ : E) (z₀ : F) (x : ℝ → E) (z : ℝ → F) :
    IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε J x₀ z₀ x z =
      (x 0 = x₀ ∧ z 0 = z₀ ∧ ∀ τ ∈ J, let θ := τ + (ε ^ 2)⁻¹ * t₀
        x τ ∈ X ∧
          HasDerivWithinAt x (ε • shiftedV1 φ₀ f₁ (x τ) (z τ) θ +
            (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x τ) (z τ) θ +
            (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x τ) (z τ) τ) J τ ∧
          HasDerivWithinAt z (A (z τ) + ε • shiftedH1 φ₀ f₁ g₁ (x τ) (z τ) θ +
            (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x τ) (z τ) θ +
            (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x τ) (z τ) τ) J τ) := rfl

/-- Characterization of `Papers.arxiv_2203_16808.IsShiftedSingPertSolIn`. -/
@[simp, grind =]
theorem isShiftedSingPertSolIn_iff {X : Set E} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {t₀ ε : ℝ} {J : Set ℝ} {x₀ : E} {z₀ : F} {x : ℝ → E} {z : ℝ → F} :
    IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε J x₀ z₀ x z ↔
      x 0 = x₀ ∧ z 0 = z₀ ∧ ∀ τ ∈ J, let θ := τ + (ε ^ 2)⁻¹ * t₀
        x τ ∈ X ∧
          HasDerivWithinAt x (ε • shiftedV1 φ₀ f₁ (x τ) (z τ) θ +
            (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x τ) (z τ) θ +
            (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x τ) (z τ) τ) J τ ∧
          HasDerivWithinAt z (A (z τ) + ε • shiftedH1 φ₀ f₁ g₁ (x τ) (z τ) θ +
            (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x τ) (z τ) θ +
            (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x τ) (z τ) τ) J τ := Iff.rfl

/-- Unconstrained solution predicate for the shifted fast-time system (`X = Set.univ`). -/
def IsShiftedSingPertSolOn (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (t₀ ε : ℝ) (J : Set ℝ) (x₀ : E) (z₀ : F) (x : ℝ → E) (z : ℝ → F) : Prop :=
  IsShiftedSingPertSolIn univ φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε J x₀ z₀ x z

/-- Characterization of `Papers.arxiv_2203_16808.IsShiftedSingPertSolOn`. -/
@[simp, grind =]
theorem isShiftedSingPertSolOn_iff {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {t₀ ε : ℝ} {J : Set ℝ} {x₀ : E} {z₀ : F} {x : ℝ → E} {z : ℝ → F} :
    IsShiftedSingPertSolOn φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε J x₀ z₀ x z ↔
      x 0 = x₀ ∧ z 0 = z₀ ∧ ∀ τ ∈ J, let θ := τ + (ε ^ 2)⁻¹ * t₀
        HasDerivWithinAt x (ε • shiftedV1 φ₀ f₁ (x τ) (z τ) θ +
          (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x τ) (z τ) θ +
          (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x τ) (z τ) τ) J τ ∧
        HasDerivWithinAt z (A (z τ) + ε • shiftedH1 φ₀ f₁ g₁ (x τ) (z τ) θ +
          (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x τ) (z τ) θ +
          (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x τ) (z τ) τ) J τ := by
  simp [IsShiftedSingPertSolOn]

/-- At `z = 0`, `shiftedV2` agrees with `reducedTildeF2` (`v₂(x, 0, τ) = \tilde{f}_2(x, τ)`). -/
@[simp, grind =] theorem shiftedV2_zero (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (τ : ℝ) :
    shiftedV2 φ₀ A T f₁ f₂ g₁ x 0 τ = reducedTildeF2 φ₀ A T f₁ f₂ g₁ x τ := by
  simp [shiftedV2_def, reducedTildeF2_def]

/-- Equilibrium at the origin for the first-order boundary-layer field: `h₁(x, 0, τ) = 0`. -/
@[simp, grind =]
theorem shiftedH1_zero (φ₀ : E → F) (f₁ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (τ : ℝ) :
    shiftedH1 φ₀ f₁ g₁ x 0 τ = 0 := by simp [shiftedH1_def, reducedB1_def]

/-- Equilibrium at the origin for the second-order boundary-layer field: `h₂(x, 0, τ) = 0`. -/
@[simp, grind =]
theorem shiftedH2_zero (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (τ : ℝ) :
    shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ x 0 τ = 0 := by simp [shiftedH2_def, reducedB2_def]

section ShiftedRegularity

variable [FiniteDimensional ℝ F]

/-- `T`-periodicity of `shiftedV1` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.shiftedV1_periodic {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (z : F) (τ : ℝ) :
    shiftedV1 φ₀ f₁ x z (τ + T) = shiftedV1 φ₀ f₁ x z τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  exact (hper x (z + φ₀ x) τ).1

/-- `T`-periodicity of `shiftedV2` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.shiftedV2_periodic {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (z : F) (τ : ℝ) :
    shiftedV2 φ₀ A T f₁ f₂ g₁ x z (τ + T) = shiftedV2 φ₀ A T f₁ f₂ g₁ x z τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  have hf₁ : (fun w ↦ f₁ x w (τ + T)) = fun w ↦ f₁ x w τ := funext fun w ↦ (hper x w τ).1
  simp only [shiftedV2_def, reducedC_def, (hper x (z + φ₀ x) τ).2.1, hf₁,
    hreg.reducedPhi1_periodic x τ]

/-- `T`-periodicity of `shiftedH1` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.shiftedH1_periodic {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (z : F) (τ : ℝ) :
    shiftedH1 φ₀ f₁ g₁ x z (τ + T) = shiftedH1 φ₀ f₁ g₁ x z τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  simp only [shiftedH1_def, (hper x (z + φ₀ x) τ).1, (hper x (z + φ₀ x) τ).2.2.1,
    hreg.reducedB1_periodic x τ]

/-- `T`-periodicity of `shiftedH2` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.shiftedH2_periodic {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (z : F) (τ : ℝ) :
    shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ x z (τ + T) = shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ x z τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  have hφ₁_fn : (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w (τ + T)) =
      fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ := funext fun w ↦ hreg.reducedPhi1_periodic w τ
  have hg₁_fn : (fun w ↦ g₁ x w (τ + T)) = fun w ↦ g₁ x w τ :=
    funext fun w ↦ (hper x w τ).2.2.1
  simp only [shiftedH2_def, (hper x (z + φ₀ x) τ).2.2.2, (hper x (z + φ₀ x) τ).2.1,
    (hper x (z + φ₀ x) τ).1, hφ₁_fn, hreg.reducedPhi1_periodic x τ, hg₁_fn,
    hreg.reducedB2_periodic x τ]

/-- `C^{2,0}` spatial-parametric regularity of `shiftedV1` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.contDiffSpatial_shiftedV1 {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert (E := E) (F := F) f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffSpatial 2 (shiftedV1 φ₀ f₁) := by
  obtain ⟨hf₁, _, _, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  exact hf₁.shift_snd (hφ₀.of_le (by decide))

/-- `C^{1,0}` spatial-parametric regularity of `shiftedV2` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.contDiffSpatial_shiftedV2 {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert (E := E) (F := F) f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffSpatial 1 (shiftedV2 φ₀ A T f₁ f₂ g₁) := by
  obtain ⟨hf₁, hf₂, _, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  exact (hf₂.shift_snd (hφ₀.of_le (by decide))).add
    ((hf₁.fderiv_snd.shift_snd (hφ₀.of_le (by decide))).clm_apply
      ((hreg.contDiffParam_reducedPhi1.of_le (by decide)).comp_contDiff_right contDiff_fst))

/-- `C^{2,0}` spatial-parametric regularity of `shiftedH1` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.contDiffSpatial_shiftedH1 {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert (E := E) (F := F) f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffSpatial 2 (shiftedH1 φ₀ f₁ g₁) := by
  obtain ⟨hf₁, _, hg₁, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hφ₀_2 : ContDiff ℝ 2 φ₀ := hφ₀.of_le (by decide)
  exact ((hg₁.shift_snd hφ₀_2).sub ((contDiffParam_const_time
    ((hφ₀.fderiv_right (by norm_num)).comp contDiff_fst)).clm_apply (hf₁.shift_snd hφ₀_2))).sub
    (hreg.contDiffParam_reducedB1.comp_contDiff_right contDiff_fst)

/-- `C^{1,0}` spatial-parametric regularity of `shiftedH2` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.contDiffSpatial_shiftedH2 {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert (E := E) (F := F) f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffSpatial 1 (shiftedH2 φ₀ A T f₁ f₂ g₁ g₂) := by
  obtain ⟨hf₁, hf₂, hg₁, hg₂, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hφ₀_1 : ContDiff ℝ 1 φ₀ := hφ₀.of_le (by decide)
  have hφ₁_p := hreg.contDiffParam_reducedPhi1
  exact ((((hg₂.shift_snd hφ₀_1).sub ((contDiffParam_const_time
    ((hφ₀.fderiv_right (by norm_num)).comp contDiff_fst)).clm_apply
    (hf₂.shift_snd hφ₀_1))).sub
    ((hφ₁_p.fderiv_right.comp_contDiff_right contDiff_fst).clm_apply
      ((hf₁.shift_snd (hφ₀.of_le (by decide))).of_le (by decide)))).add
    (((hg₁.fderiv_snd.comp_snd hφ₀_1).comp_contDiff_right contDiff_fst).clm_apply
      ((hφ₁_p.of_le (by decide)).comp_contDiff_right contDiff_fst))).sub
    (hreg.contDiffParam_reducedB2.comp_contDiff_right contDiff_fst)

end ShiftedRegularity

end ShiftedSystemDefs

/-! ### 3. Exact Trajectory Equivalence Under Coordinate and Time Rescaling -/

section TrajectoryEquivalence

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasFDerivAt_uncurry_of_partial [CompleteSpace F]
    {Φ : E → ℝ → F} {Dx : E → ℝ → (E →L[ℝ] F)} {Dτ : E → ℝ → F}
    (hDx_deriv : ∀ x τ, HasFDerivAt (fun w ↦ Φ w τ) (Dx x τ) x)
    (hDτ_deriv : ∀ x τ, HasDerivAt (fun s ↦ Φ x s) (Dτ x τ) τ)
    (hDτ_cont : Continuous (fun p : E × ℝ ↦ Dτ p.1 p.2)) (x₀ : E) (τ₀ : ℝ) :
    HasFDerivAt (uncurry Φ) ((Dx x₀ τ₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (Dτ x₀ τ₀)) (x₀, τ₀) := by
  have hslice : HasFDerivAt (fun p : E × ℝ ↦ Φ p.1 τ₀)
      ((Dx x₀ τ₀).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x₀, τ₀) := by
    simpa only [Function.comp_def] using HasFDerivAt.comp (x₀, τ₀) (hDx_deriv x₀ τ₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ) (p := (x₀, τ₀)))
  let R : E × ℝ → F := fun p ↦ ∫ s in τ₀..p.2, Dτ p.1 s
  have hDτ_time (x : E) : Continuous (fun s ↦ Dτ x s) :=
    hDτ_cont.comp (continuous_const.prodMk continuous_id)
  have hR_eq (p : E × ℝ) : R p = Φ p.1 p.2 - Φ p.1 τ₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hDτ_deriv p.1 s) ((hDτ_time p.1).intervalIntegrable τ₀ p.2)
  have hR_deriv : HasFDerivAt R
      ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (Dτ x₀ τ₀)) (x₀, τ₀) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hDτ_cont.continuousAt c hc
    filter_upwards [ball_mem_nhds (x₀, τ₀) hδ] with p hp
    rw [show R (x₀, τ₀) = 0 by simp [R], sub_zero,
      show ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (Dτ x₀ τ₀)) (p - (x₀, τ₀)) =
        ∫ s in τ₀..p.2, Dτ x₀ τ₀ by simp [intervalIntegral.integral_const],
      ← intervalIntegral.integral_sub ((hDτ_time p.1).intervalIntegrable τ₀ p.2)
        intervalIntegrable_const]
    have hbound : ∀ s ∈ uIoc τ₀ p.2, ‖Dτ p.1 s - Dτ x₀ τ₀‖ ≤ c := fun s hs ↦ by
      have hs_u := uIoc_subset_uIcc hs
      have hds : |s - τ₀| ≤ |p.2 - τ₀| := by
        rcases le_total τ₀ p.2 with hle | hle
        · rw [uIcc_of_le hle] at hs_u
          rw [abs_of_nonneg (sub_nonneg.mpr hs_u.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith only [hs_u.2]
        · rw [uIcc_of_ge hle] at hs_u
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_u.2), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith only [hs_u.1]
      have hps : dist (p.1, s) (x₀, τ₀) < δ := by
        rw [Prod.dist_eq]; exact (max_le_max le_rfl (by simpa [Real.dist_eq] using hds)).trans_lt hp
      have hlt := hd hps; rw [dist_eq_norm] at hlt; exact hlt.le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (p - (x₀, τ₀))) hc.le)
  have heq : uncurry Φ = (fun p : E × ℝ ↦ Φ p.1 τ₀) + R := by ext ⟨x, τ⟩; simp [hR_eq (x, τ)]
  rw [heq]; exact hslice.add hR_deriv

variable [FiniteDimensional ℝ F]

private lemma hasFDerivAt_uncurry_periodicBVPSol {Φ b : E → ℝ → F} {A : F →L[ℝ] F}
    (hΦ : ContDiffParam 1 Φ) (hb : ContDiffParam 1 b)
    (hode : ∀ x τ, HasDerivAt (fun s ↦ Φ x s) (A (Φ x τ) + b x τ) τ) (x₀ : E) (τ₀ : ℝ) :
    HasFDerivAt (uncurry Φ) ((fderiv ℝ (fun w ↦ Φ w τ₀) x₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (A (Φ x₀ τ₀) + b x₀ τ₀)) (x₀, τ₀) :=
  hasFDerivAt_uncurry_of_partial
    (fun x τ ↦ ((hΦ.contDiff τ).differentiable (by decide) x).hasFDerivAt)
    hode ((A.continuous.comp hΦ.continuous).add hb.continuous) x₀ τ₀

private lemma IsRegularSingPert.hasDerivWithinAt_nearIdZ_of_sol {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {I : Set ℝ} {t₀ ε : ℝ} (hε : 0 < ε) {x : ℝ → E} {y : ℝ → F} {τ : ℝ}
    (hx : HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ)
      (x (t₀ + (ε ^ 2) * τ)) (y (t₀ + (ε ^ 2) * τ))) I (t₀ + (ε ^ 2) * τ))
    (hy : HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ)
      (x (t₀ + (ε ^ 2) * τ)) (y (t₀ + (ε ^ 2) * τ))) I (t₀ + (ε ^ 2) * τ)) :
    let J := (fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' I; let xS : ℝ → E := fun s ↦ x (t₀ + (ε ^ 2) * s)
    let zS : ℝ → F := fun s ↦ nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε
      (x (t₀ + (ε ^ 2) * s)) (y (t₀ + (ε ^ 2) * s)) (s + (ε ^ 2)⁻¹ * t₀)
    let θ := τ + (ε ^ 2)⁻¹ * t₀
    HasDerivWithinAt zS
      (A (zS τ) + ε • shiftedH1 φ₀ f₁ g₁ (xS τ) (zS τ) θ +
        (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (xS τ) (zS τ) θ +
        (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (xS τ) (zS τ) τ) J τ := by
  intro J xS zS θ
  have hβ : HasDerivWithinAt (fun s : ℝ ↦ t₀ + (ε ^ 2) * s) (ε ^ 2) J τ := by
    simpa using (((hasDerivAt_id' τ).const_mul (ε ^ 2)).const_add t₀).hasDerivWithinAt (s := J)
  have hmaps : MapsTo (fun s : ℝ ↦ t₀ + (ε ^ 2) * s) J I := by
    rintro s ⟨t, ht, rfl⟩; dsimp only
    rwa [show t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀)) = t by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul, add_sub_cancel]]
  have hxS : HasDerivWithinAt xS (exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (xS τ) (zS τ) τ) J τ := by
    refine (hx.scomp τ hβ hmaps).congr_deriv ?_; dsimp [exactTauRHSX, xS, zS]; rw [nearIdY_nearIdZ]
  have hyS : HasDerivWithinAt (fun s ↦ y (t₀ + (ε ^ 2) * s))
      ((ε ^ 2) • singPertTotalY φ₀ A g₁ g₂ g₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ) (xS τ)
        (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (xS τ) (zS τ) θ)) J τ := by
    refine (hy.scomp τ hβ hmaps).congr_deriv ?_; dsimp [xS, zS, θ]; rw [nearIdY_nearIdZ]
  obtain ⟨_, _, _, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hd_φ₀ :=
    ((hφ₀.differentiable (by decide)).differentiableAt).hasFDerivAt.comp_hasDerivWithinAt τ hxS
  have hθ : HasDerivWithinAt (fun s : ℝ ↦ s + (ε ^ 2)⁻¹ * t₀) 1 J τ :=
    ((hasDerivAt_id' τ).add_const ((ε ^ 2)⁻¹ * t₀)).hasDerivWithinAt
  have hd_φ₁ := (hasFDerivAt_uncurry_periodicBVPSol (hreg.contDiffParam_reducedPhi1.of_le
    (by decide)) (hreg.contDiffParam_reducedB1.of_le (by decide))
    hreg.hasDerivAt_reducedPhi1 (xS τ) θ).comp_hasDerivWithinAt_of_eq τ
    (HasDerivWithinAt.prodMk hxS hθ) rfl
  have hd_φ₂ := (hasFDerivAt_uncurry_periodicBVPSol hreg.contDiffParam_reducedPhi2
    hreg.contDiffParam_reducedB2 hreg.hasDerivAt_reducedPhi2 (xS τ) θ).comp_hasDerivWithinAt_of_eq
    τ (HasDerivWithinAt.prodMk hxS hθ) rfl
  refine (((hyS.sub hd_φ₀).sub (hd_φ₁.const_smul ε)).sub (hd_φ₂.const_smul (ε ^ 2))).congr_deriv ?_
  dsimp [shiftedH3, exactTauRHSZ]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hε).elim, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hε.ne'),
    one_smul, add_sub_cancel]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', one_smul, smul_add]; abel

private lemma IsRegularSingPert.hasDerivWithinAt_nearIdY_of_shifted {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {I : Set ℝ} {t₀ ε : ℝ} (hε : 0 < ε) {xS : ℝ → E} {zS : ℝ → F} {t : ℝ} (ht : t ∈ I)
    (hxS : ∀ τ ∈ (fun s ↦ (ε ^ 2)⁻¹ * (s - t₀)) '' I,
      let θ := τ + (ε ^ 2)⁻¹ * t₀
      HasDerivWithinAt xS (ε • shiftedV1 φ₀ f₁ (xS τ) (zS τ) θ +
        (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (xS τ) (zS τ) θ +
        (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (xS τ) (zS τ) τ)
        ((fun s ↦ (ε ^ 2)⁻¹ * (s - t₀)) '' I) τ)
    (hzS : ∀ τ ∈ (fun s ↦ (ε ^ 2)⁻¹ * (s - t₀)) '' I,
      let θ := τ + (ε ^ 2)⁻¹ * t₀
      HasDerivWithinAt zS (A (zS τ) + ε • shiftedH1 φ₀ f₁ g₁ (xS τ) (zS τ) θ +
        (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (xS τ) (zS τ) θ +
        (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (xS τ) (zS τ) τ)
        ((fun s ↦ (ε ^ 2)⁻¹ * (s - t₀)) '' I) τ) :
    let ω := (ε ^ 2)⁻¹; let x : ℝ → E := fun s ↦ xS (ω * (s - t₀))
    let y : ℝ → F := fun s ↦ nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (x s) (zS (ω * (s - t₀))) (ω * s)
    HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) I t ∧
    HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) I t := by
  intro ω x y
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'; have hε3 : ε ^ 3 ≠ 0 := pow_ne_zero 3 hε.ne'
  let τ : ℝ := ω * (t - t₀); have hθ_eq : τ + ω * t₀ = ω * t := by dsimp [τ]; ring
  have ht_eq : t₀ + (ε ^ 2) * τ = t := by
    dsimp [τ, ω]; rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, add_sub_cancel]
  have hα : HasDerivWithinAt (fun s : ℝ ↦ ω * (s - t₀)) ω I t := by
    simpa using (((hasDerivAt_id' t).sub_const t₀).const_mul ω).hasDerivWithinAt (s := I)
  have hmaps : MapsTo (fun s : ℝ ↦ ω * (s - t₀)) I ((fun s ↦ ω * (s - t₀)) '' I) := mapsTo_image _ I
  have hx_ode_τ : HasDerivWithinAt xS (exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (xS τ) (zS τ) τ)
      ((fun s ↦ ω * (s - t₀)) '' I) τ := by
    refine (hxS τ ⟨t, ht, rfl⟩).congr_deriv ?_; dsimp [shiftedV3]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hε).elim, smul_smul, mul_inv_cancel₀ hε3, one_smul,
      add_sub_cancel]
  have hz_ode_τ : HasDerivWithinAt zS (exactTauRHSZ φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (xS τ) (zS τ) τ)
      ((fun s ↦ ω * (s - t₀)) '' I) τ := by
    refine (hzS τ ⟨t, ht, rfl⟩).congr_deriv ?_; dsimp [shiftedH3]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hε).elim, smul_smul, mul_inv_cancel₀ hε3, one_smul,
      add_sub_cancel]
  have hx_deriv : HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) I t := by
    refine (hx_ode_τ.scomp t hα hmaps).congr_deriv ?_
    dsimp [exactTauRHSX, x, y, τ, ω]; rw [smul_smul, inv_mul_cancel₀ hε2, one_smul, ht_eq, hθ_eq]
  have hz_deriv : HasDerivWithinAt (fun s ↦ zS (ω * (s - t₀)))
      (ω • exactTauRHSZ φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (xS τ) (zS τ) τ) I t :=
    hz_ode_τ.scomp t hα hmaps
  obtain ⟨_, _, _, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hd_φ₀ :=
    ((hφ₀.differentiable (by decide)).differentiableAt).hasFDerivAt.comp_hasDerivWithinAt t hx_deriv
  have hωt : HasDerivWithinAt (fun s : ℝ ↦ ω * s) ω I t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ω).hasDerivWithinAt (s := I)
  have hd_φ₁ := (hasFDerivAt_uncurry_periodicBVPSol (hreg.contDiffParam_reducedPhi1.of_le
    (by decide)) (hreg.contDiffParam_reducedB1.of_le (by decide))
    hreg.hasDerivAt_reducedPhi1 (x t) (ω * t)).comp_hasDerivWithinAt_of_eq t
    (HasDerivWithinAt.prodMk hx_deriv hωt) rfl
  have hd_φ₂ := (hasFDerivAt_uncurry_periodicBVPSol hreg.contDiffParam_reducedPhi2
    hreg.contDiffParam_reducedB2 hreg.hasDerivAt_reducedPhi2
    (x t) (ω * t)).comp_hasDerivWithinAt_of_eq t (HasDerivWithinAt.prodMk hx_deriv hωt) rfl
  refine ⟨hx_deriv, (((hz_deriv.add hd_φ₀).add (hd_φ₁.const_smul ε)).add
    (hd_φ₂.const_smul (ε ^ 2))).congr_deriv ?_⟩
  have hdx_rel : exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (xS τ) (zS τ) τ =
      (ε ^ 2) • singPertTotalX f₁ f₂ f₃ ω t (x t) (y t) := by
    dsimp [exactTauRHSX, x, y, τ, ω]; rw [ht_eq, hθ_eq]
  have hsqrt : Real.sqrt ω = ε⁻¹ := by dsimp [ω]; rw [Real.sqrt_inv, Real.sqrt_sq hε.le]
  have hinv_sqrt : (Real.sqrt ω)⁻¹ = ε := by rw [hsqrt, inv_inv]
  have hω_eps : ω * ε = ε⁻¹ := by
    dsimp [ω]; rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
  have hω_eps2 : ω * (ε ^ 2) = 1 := by dsimp [ω]; exact inv_mul_cancel₀ hε2
  have hc1 : ω * (ε ^ 2 * (ε ^ 2)⁻¹) = ω := by rw [mul_inv_cancel₀ hε2, mul_one]
  have hc2 : ω * (ε ^ 2 * ε⁻¹) = ε⁻¹ := by rw [← mul_assoc, hω_eps2, one_mul]
  have hc3 : ω * (ε ^ 2 * ε) = ε := by rw [← mul_assoc, hω_eps2, one_mul]
  have hc6 : ε * ω = ε⁻¹ := by rw [mul_comm]; exact hω_eps
  have hc7 : ε ^ 2 * ω = 1 := by rw [mul_comm]; exact hω_eps2
  have hxt_rel : x t = xS τ := rfl
  have hy_rel : y t = nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (xS τ) (zS τ) (ω * t) := rfl
  have hω_t : ω * t = (ε ^ 2)⁻¹ * t := rfl
  have hω_t2 : (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w (ω * t)) =
      fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w ((ε ^ 2)⁻¹ * t) := rfl
  have hω_t3 : (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w (ω * t)) =
      fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w ((ε ^ 2)⁻¹ * t) := rfl
  dsimp [exactTauRHSZ]
  rw [hdx_rel, ht_eq, hθ_eq, ← hxt_rel, ← hy_rel]
  simp only [singPertTotalX_apply]
  rw [hinv_sqrt, hsqrt, hω_t, hω_t2, hω_t3]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', map_add, map_sub, map_smul,
    smul_sub, smul_add, smul_smul, hc1, hc2, hc3, hc6, hc7, hω_eps, hω_eps2, one_smul]
  dsimp [ω]; simp only [sq, mul_inv, ← mul_assoc, inv_mul_cancel₀ hε.ne',
    mul_inv_cancel₀ hε.ne', inv_mul_cancel_right₀ hε.ne', mul_inv_cancel_right₀ hε.ne',
    one_mul]; abel

/-- **Exact trajectory equivalence (–)**:
for `0 < ε` and `ω = (ε ^ 2)⁻¹`, `(x, y)` solves the original singularly perturbed system on `I`
from `(x₀, y₀)` at `t₀` if and only if `(x(t₀ + ε² τ), nearIdZ ... (x(t₀ + ε² τ)) (y(t₀ + ε² τ))
(τ + ω t₀))` solves the shifted fast-time system on `τ = ω (t - t₀)` (`t ∈ I`) from
`(x₀, nearIdZ ... x₀ y₀ (ω t₀))`. -/
theorem IsRegularSingPert.isSingPertSolIn_iff_isShiftedSingPertSolIn {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {X : Set E} {I : Set ℝ} {t₀ ε : ℝ} (hε : 0 < ε) {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F} :
    IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A (ε ^ 2)⁻¹ I t₀ x₀ y₀ x y ↔
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
        ((fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' I) x₀
        (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ ((ε ^ 2)⁻¹ * t₀))
        (fun τ ↦ x (t₀ + (ε ^ 2) * τ))
        (fun τ ↦ nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (x (t₀ + (ε ^ 2) * τ))
          (y (t₀ + (ε ^ 2) * τ)) (τ + (ε ^ 2)⁻¹ * t₀)) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  constructor
  · rintro ⟨hx₀, hy₀, hsol⟩
    refine ⟨by simp [hx₀], by simp [hx₀, hy₀], ?_⟩; rintro τ ⟨t, ht, rfl⟩
    have ht_eq : t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀)) = t := by
      rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, add_sub_cancel]
    obtain ⟨hxX, hx_d, hy_d⟩ := hsol t ht
    have hx_d' : HasDerivWithinAt x
        (singPertTotalX f₁ f₂ f₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀)))
          (x (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀))))
          (y (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀)))))
        I (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀))) := by simpa only [ht_eq] using hx_d
    have hy_d' : HasDerivWithinAt y
        (singPertTotalY φ₀ A g₁ g₂ g₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀)))
          (x (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀))))
          (y (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀)))))
        I (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀))) := by simpa only [ht_eq] using hy_d
    refine ⟨by simpa [ht_eq] using hxX, ?_, hasDerivWithinAt_nearIdZ_of_sol hreg hε hx_d' hy_d'⟩
    have hβ : HasDerivWithinAt (fun s : ℝ ↦ t₀ + (ε ^ 2) * s) (ε ^ 2)
        ((fun s ↦ (ε ^ 2)⁻¹ * (s - t₀)) '' I) ((ε ^ 2)⁻¹ * (t - t₀)) := by
      simpa using (((hasDerivAt_id' ((ε ^ 2)⁻¹ * (t - t₀))).const_mul
        (ε ^ 2)).const_add t₀).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ t₀ + (ε ^ 2) * s)
        ((fun s ↦ (ε ^ 2)⁻¹ * (s - t₀)) '' I) I := by
      rintro s ⟨r, hr, rfl⟩; dsimp only
      rwa [show t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (r - t₀)) = r by
        rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, add_sub_cancel]]
    refine (hx_d'.scomp ((ε ^ 2)⁻¹ * (t - t₀)) hβ hmaps).congr_deriv ?_; dsimp [shiftedV3]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hε).elim, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hε.ne'),
      one_smul, add_sub_cancel]; dsimp [exactTauRHSX]; rw [nearIdY_nearIdZ]
  · rintro ⟨hx₀, hz₀, hsol⟩
    have hx_t₀ : x t₀ = x₀ := by have h0 := hx₀; simp only [mul_zero, add_zero] at h0; exact h0
    have hy_t₀ : y t₀ = y₀ := by
      have h0 := hz₀; simp only [mul_zero, add_zero, zero_add, hx_t₀] at h0
      have hinv := congrArg (fun w ↦ nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x₀ w ((ε ^ 2)⁻¹ * t₀)) h0
      simpa only [nearIdY_nearIdZ] using hinv
    refine ⟨hx_t₀, hy_t₀, fun t ht ↦ ?_⟩
    have ht_eq : t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (t - t₀)) = t := by
      rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, add_sub_cancel]
    obtain ⟨hxX, _, _⟩ := hsol _ ⟨t, ht, rfl⟩
    have hrec := hasDerivWithinAt_nearIdY_of_shifted hreg hε ht
      (fun τ hτ ↦ (hsol τ hτ).2.1) (fun τ hτ ↦ (hsol τ hτ).2.2)
    have hx_pt : ∀ s, x (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (s - t₀))) = x s := fun s ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, add_sub_cancel]
    have hy_pt0 : ∀ s, y (t₀ + (ε ^ 2) * ((ε ^ 2)⁻¹ * (s - t₀))) = y s := fun s ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, add_sub_cancel]
    have hy_pt : ∀ s, nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (x s)
        (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (x s) (y s) ((ε ^ 2)⁻¹ * (s - t₀) + (ε ^ 2)⁻¹ * t₀))
        ((ε ^ 2)⁻¹ * s) = y s := fun s ↦ by
      rw [show (ε ^ 2)⁻¹ * (s - t₀) + (ε ^ 2)⁻¹ * t₀ = (ε ^ 2)⁻¹ * s by ring, nearIdY_nearIdZ]
    dsimp only at hrec; simp only [hx_pt, hy_pt0] at hrec; simp only [hy_pt] at hrec
    exact ⟨by simpa only [ht_eq] using hxX, hrec.1, hrec.2⟩

/-- Inverse trajectory reconstruction: from a shifted fast-time solution `(xS, zS)` on
`(fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' I`, reconstruct a solution `(x, y)` of the original system
via `x(t) = xS((ε ^ 2)⁻¹ * (t - t₀))` and `y(t) = nearIdY ... (x(t)) (zS((ε ^ 2)⁻¹ * (t - t₀)))
((ε ^ 2)⁻¹ * t)`. -/
theorem IsRegularSingPert.isSingPertSolIn_of_isShiftedSingPertSolIn {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {X : Set E} {I : Set ℝ} {t₀ ε : ℝ} (hε : 0 < ε) {x₀ : E} {y₀ : F} {xS : ℝ → E} {zS : ℝ → F}
    (hshift : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
      ((fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' I) x₀
      (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ ((ε ^ 2)⁻¹ * t₀)) xS zS) :
    IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A (ε ^ 2)⁻¹ I t₀ x₀ y₀
      (fun t ↦ xS ((ε ^ 2)⁻¹ * (t - t₀)))
      (fun t ↦ nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (xS ((ε ^ 2)⁻¹ * (t - t₀)))
        (zS ((ε ^ 2)⁻¹ * (t - t₀))) ((ε ^ 2)⁻¹ * t)) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  refine (hreg.isSingPertSolIn_iff_isShiftedSingPertSolIn hε).mpr ?_
  have hx_eq : (fun τ ↦ xS ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ - t₀))) = xS := by
    ext τ; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul]
  have hz_eq : (fun τ ↦ nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε
      (xS ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ - t₀)))
      (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (xS ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ - t₀)))
        (zS ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ - t₀))) ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)))
      (τ + (ε ^ 2)⁻¹ * t₀)) = zS := by
    ext τ; rw [show (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ - t₀) = τ by
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul],
      show (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ) = τ + (ε ^ 2)⁻¹ * t₀ by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul, add_comm], nearIdZ_nearIdY]
  rwa [hx_eq, hz_eq]

end TrajectoryEquivalence


end Papers.arxiv_2203_16808

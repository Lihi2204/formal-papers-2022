/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylindrical Coordinate Calculus and Equations for Steady MHD and Hall--MHD

Establishes the coordinate change calculus between Cartesian coordinates `(x₁, x₂, x₃)` and
cylindrical coordinates `(r, θ, z)` on `EuclideanSpace ℝ (Fin 3)`, the cylindrical divergence
identity, the three cylindrical momentum equations, the cylindrical decomposition and pointwise
bounds for `|∇u|²`, and rigidity of gradient-free fields with axisymmetric swirl or radial
components.

## Main declarations

* `Papers.arxiv_2212_05809.cylPartialR`, `Papers.arxiv_2212_05809.cylPartialTheta`,
  `Papers.arxiv_2212_05809.cylPartialZ`, `Papers.arxiv_2212_05809.cylLaplacian`,
  `Papers.arxiv_2212_05809.cylAdvection`:
  cylindrical partial derivatives, scalar Laplacian, and advection operator.
* `Papers.arxiv_2212_05809.deriv_cylPoint_r`, `Papers.arxiv_2212_05809.deriv_cylPoint_theta`,
  `Papers.arxiv_2212_05809.deriv_cylPoint_z`,
  `Papers.arxiv_2212_05809.partialDeriv_zero_at_cylPoint`,
  `Papers.arxiv_2212_05809.partialDeriv_one_at_cylPoint`:
  forward and inverse chain-rule formulas between `(r, θ, z)` and `(x₁, x₂, x₃)`.
* `Papers.arxiv_2212_05809.cyl_divergence_eq`:
  cylindrical divergence identity `\eqref{eq: divu=divb=0}`.
* `Papers.arxiv_2212_05809.cyl_momentum_radial`, `Papers.arxiv_2212_05809.cyl_momentum_swirl`,
  `Papers.arxiv_2212_05809.cyl_momentum_axial`:
  the three cylindrical momentum equations `\eqref{eq: cylindrical}`.
* `Papers.arxiv_2212_05809.gradNormSq3_at_cylPoint`,
  `Papers.arxiv_2212_05809.gradNormSq3_eq_cyl_components`:
  cylindrical representation of `|∇u|²` and pointwise derivative bounds.
* `Papers.arxiv_2212_05809.const_field_of_gradNormSq3_eq_zero`,
  `Papers.arxiv_2212_05809.const_field_axial_of_axisymmetric_swirl`,
  `Papers.arxiv_2212_05809.const_field_axial_of_axisymmetric_radial`:
  Liouville rigidity consequences of `|∇u|² = 0` under axisymmetry.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 1:
* Cylindrical momentum equations `\eqref{eq: cylindrical}`: `cyl_momentum_radial`,
  `cyl_momentum_swirl`, `cyl_momentum_axial`.
* Cylindrical divergence identity `\eqref{eq: divu=divb=0}`: `cyl_divergence_eq`.
* Cylindrical gradient `∇ = (∂_r, r⁻¹ ∂_θ, ∂_z)` and Laplacian
  `Δ = ∂_r² + r⁻¹ ∂_r + r⁻² ∂_θ² + ∂_z²`: `gradNormSq3_at_cylPoint`, `cylLaplacian`.
* Concluding deductions in Sections 3.1--3.2 (`∇u = ∇b = 0` with axisymmetric swirl or radial
  components implies `(0, 0, c)`): `const_field_axial_of_axisymmetric_swirl`,
  `const_field_axial_of_axisymmetric_radial`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open scoped ContDiff InnerProductSpace

section CylindricalOperators

/-- Radial partial derivative `∂_r g(r, θ, z)` of a scalar function in cylindrical
coordinates. -/
def cylPartialR (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  deriv (fun ρ ↦ g ρ θ z) r

lemma cylPartialR_def (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylPartialR g r θ z = deriv (fun ρ ↦ g ρ θ z) r := rfl

/-- Azimuthal partial derivative `∂_θ g(r, θ, z)` of a scalar function in cylindrical
coordinates. -/
def cylPartialTheta (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  deriv (fun φ ↦ g r φ z) θ

lemma cylPartialTheta_def (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylPartialTheta g r θ z = deriv (fun φ ↦ g r φ z) θ := rfl

/-- Axial partial derivative `∂_z g(r, θ, z)` of a scalar function in cylindrical
coordinates. -/
def cylPartialZ (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  deriv (fun ζ ↦ g r θ ζ) z

lemma cylPartialZ_def (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylPartialZ g r θ z = deriv (fun ζ ↦ g r θ ζ) z := rfl

/-- Cylindrical scalar Laplacian `(∂_r² + r⁻¹ ∂_r + r⁻² ∂_θ² + ∂_z²) g(r, θ, z)`. -/
def cylLaplacian (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  cylPartialR (cylPartialR g) r θ z + r⁻¹ * cylPartialR g r θ z +
    r⁻¹ ^ 2 * cylPartialTheta (cylPartialTheta g) r θ z +
    cylPartialZ (cylPartialZ g) r θ z

lemma cylLaplacian_def (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylLaplacian g r θ z =
      cylPartialR (cylPartialR g) r θ z + r⁻¹ * cylPartialR g r θ z +
        r⁻¹ ^ 2 * cylPartialTheta (cylPartialTheta g) r θ z +
        cylPartialZ (cylPartialZ g) r θ z := rfl

/-- Cylindrical advection operator `(u^r ∂_r + r⁻¹ u^θ ∂_θ + u^z ∂_z) g(r, θ, z)`. -/
def cylAdvection (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  cylRadialComp u r θ z * cylPartialR g r θ z +
    r⁻¹ * cylSwirlComp u r θ z * cylPartialTheta g r θ z +
    cylAxialComp u r θ z * cylPartialZ g r θ z

lemma cylAdvection_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) :
    cylAdvection u g r θ z =
      cylRadialComp u r θ z * cylPartialR g r θ z +
        r⁻¹ * cylSwirlComp u r θ z * cylPartialTheta g r θ z +
        cylAxialComp u r θ z * cylPartialZ g r θ z := rfl

lemma norm_radialUnit (θ : ℝ) : ‖radialUnit θ‖ = 1 := by
  have hsq : ‖radialUnit θ‖ ^ 2 = 1 := by
    rw [radialUnit_def, norm_sq_vec3]
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  nlinarith [norm_nonneg (radialUnit θ)]

lemma norm_swirlUnit (θ : ℝ) : ‖swirlUnit θ‖ = 1 := by
  have hsq : ‖swirlUnit θ‖ ^ 2 = 1 := by
    rw [swirlUnit_def, norm_sq_vec3]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg (swirlUnit θ)]

lemma norm_axialUnit : ‖axialUnit‖ = 1 := by
  have hsq : ‖axialUnit‖ ^ 2 = 1 := by
    rw [axialUnit_def, norm_sq_vec3]
    ring
  nlinarith [norm_nonneg axialUnit]

lemma norm_sq_eq_cyl_inner (v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    ‖v‖ ^ 2 =
      ⟪v, radialUnit θ⟫_ℝ ^ 2 + ⟪v, swirlUnit θ⟫_ℝ ^ 2 + ⟪v, axialUnit⟫_ℝ ^ 2 := by
  rw [← vec3_eta v, radialUnit_def, swirlUnit_def, axialUnit_def,
    inner_vec3, inner_vec3, inner_vec3, norm_sq_vec3]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 =
        (v 0 ^ 2 + v 1 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + v 2 ^ 2 := by
      rw [hsc, mul_one]
    _ = (v 0 * Real.cos θ + v 1 * Real.sin θ + v 2 * 0) ^ 2 +
          (v 0 * -Real.sin θ + v 1 * Real.cos θ + v 2 * 0) ^ 2 +
          (v 0 * 0 + v 1 * 0 + v 2 * 1) ^ 2 := by ring

end CylindricalOperators

section CylindricalChainRule

private lemma contDiff_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ g :=
  hg.differentiable (by simp)

private lemma vec3_basis_decomp (x₁ x₂ x₃ : ℝ) :
    vec3 x₁ x₂ x₃ =
      x₁ • EuclideanSpace.single 0 (1 : ℝ) +
      x₂ • EuclideanSpace.single 1 (1 : ℝ) +
      x₃ • EuclideanSpace.single 2 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [vec3_apply, EuclideanSpace.single]

private lemma clm_apply_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) (x₁ x₂ x₃ : ℝ) :
    L (vec3 x₁ x₂ x₃) =
      x₁ • L (EuclideanSpace.single 0 1) +
      x₂ • L (EuclideanSpace.single 1 1) +
      x₃ • L (EuclideanSpace.single 2 1) := by
  rw [vec3_basis_decomp, map_add, map_add, map_smul, map_smul, map_smul]

private lemma hasDerivAt_cylPoint_r (r θ z : ℝ) :
    HasDerivAt (fun ρ ↦ cylPoint ρ θ z) (vec3 (Real.cos θ) (Real.sin θ) 0) r := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : (fun ρ ↦ cylPoint ρ θ z) = fun ρ ↦
      (ρ * Real.cos θ) • e₀ + (ρ * Real.sin θ) • e₁ + z • e₂ := by
    funext ρ; exact vec3_basis_decomp _ _ _
  rw [hfun, vec3_basis_decomp]
  simpa [Pi.add_apply, one_mul] using
    ((((hasDerivAt_id r).mul_const (Real.cos θ)).smul_const e₀).add
      (((hasDerivAt_id r).mul_const (Real.sin θ)).smul_const e₁)).add_const (z • e₂)

private lemma hasDerivAt_cylPoint_theta (r θ z : ℝ) :
    HasDerivAt (fun φ ↦ cylPoint r φ z) (vec3 (-r * Real.sin θ) (r * Real.cos θ) 0) θ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : (fun φ ↦ cylPoint r φ z) = fun φ ↦
      (r * Real.cos φ) • e₀ + (r * Real.sin φ) • e₁ + z • e₂ := by
    funext φ; exact vec3_basis_decomp _ _ _
  have hc : HasDerivAt (fun φ ↦ r * Real.cos φ) (-r * Real.sin θ) θ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (Real.hasDerivAt_cos θ).const_mul r
  rw [hfun, vec3_basis_decomp]
  simpa [Pi.add_apply] using
    ((hc.smul_const e₀).add
      (((Real.hasDerivAt_sin θ).const_mul r).smul_const e₁)).add_const (z • e₂)

private lemma hasDerivAt_cylPoint_z (r θ z : ℝ) :
    HasDerivAt (fun ζ ↦ cylPoint r θ ζ) (vec3 0 0 1) z := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : (fun ζ ↦ cylPoint r θ ζ) = fun ζ ↦
      (r * Real.cos θ) • e₀ + (r * Real.sin θ) • e₁ + ζ • e₂ := by
    funext ζ; exact vec3_basis_decomp _ _ _
  rw [hfun, vec3_basis_decomp]
  simpa [Pi.add_apply, one_mul] using
    ((hasDerivAt_id z).smul_const e₂).const_add ((r * Real.cos θ) • e₀ + (r * Real.sin θ) • e₁)

private lemma contDiff_cylPoint_r (θ z : ℝ) :
    ContDiff ℝ ∞ (fun ρ ↦ cylPoint ρ θ z) := by
  have hfun : (fun ρ ↦ cylPoint ρ θ z) = fun ρ ↦
      (ρ * Real.cos θ) • EuclideanSpace.single 0 (1 : ℝ) +
      (ρ * Real.sin θ) • EuclideanSpace.single 1 (1 : ℝ) +
      z • EuclideanSpace.single 2 (1 : ℝ) := by
    funext ρ; exact vec3_basis_decomp _ _ _
  rw [hfun]
  exact ((contDiff_id.mul contDiff_const).smul contDiff_const).add
    ((contDiff_id.mul contDiff_const).smul contDiff_const) |>.add contDiff_const

private lemma contDiff_cylPoint_theta (r z : ℝ) :
    ContDiff ℝ ∞ (fun φ ↦ cylPoint r φ z) := by
  have hfun : (fun φ ↦ cylPoint r φ z) = fun φ ↦
      (r * Real.cos φ) • EuclideanSpace.single 0 (1 : ℝ) +
      (r * Real.sin φ) • EuclideanSpace.single 1 (1 : ℝ) +
      z • EuclideanSpace.single 2 (1 : ℝ) := by
    funext φ; exact vec3_basis_decomp _ _ _
  rw [hfun]
  exact ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const) |>.add contDiff_const

private lemma contDiff_cylPoint_z (r θ : ℝ) :
    ContDiff ℝ ∞ (fun ζ ↦ cylPoint r θ ζ) := by
  have hfun : (fun ζ ↦ cylPoint r θ ζ) = fun ζ ↦
      (r * Real.cos θ) • EuclideanSpace.single 0 (1 : ℝ) +
      (r * Real.sin θ) • EuclideanSpace.single 1 (1 : ℝ) +
      ζ • EuclideanSpace.single 2 (1 : ℝ) := by
    funext ζ; exact vec3_basis_decomp _ _ _
  rw [hfun]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma contDiff_partialDeriv {i : Fin 3} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const

/-- Radial derivative of `f (cylPoint r θ z)` via the chain rule. -/
theorem deriv_cylPoint_r {r θ z : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : DifferentiableAt ℝ f (cylPoint r θ z)) :
    deriv (fun ρ ↦ f (cylPoint ρ θ z)) r =
      Real.cos θ * partialDeriv 0 f (cylPoint r θ z) +
      Real.sin θ * partialDeriv 1 f (cylPoint r θ z) := by
  have hc := (hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_cylPoint_r r θ z)).deriv
  simp only [Function.comp_def] at hc
  rw [hc, clm_apply_vec3]
  simp [partialDeriv_def, smul_eq_mul]

/-- Azimuthal derivative of `f (cylPoint r θ z)` via the chain rule. -/
theorem deriv_cylPoint_theta {r θ z : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : DifferentiableAt ℝ f (cylPoint r θ z)) :
    deriv (fun φ ↦ f (cylPoint r φ z)) θ =
      -r * Real.sin θ * partialDeriv 0 f (cylPoint r θ z) +
      r * Real.cos θ * partialDeriv 1 f (cylPoint r θ z) := by
  have hc := (hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_cylPoint_theta r θ z)).deriv
  simp only [Function.comp_def] at hc
  rw [hc, clm_apply_vec3]
  simp [partialDeriv_def, smul_eq_mul]

/-- Axial derivative of `f (cylPoint r θ z)` via the chain rule. -/
theorem deriv_cylPoint_z {r θ z : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : DifferentiableAt ℝ f (cylPoint r θ z)) :
    deriv (fun ζ ↦ f (cylPoint r θ ζ)) z =
      partialDeriv 2 f (cylPoint r θ z) := by
  have hc := (hf.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_cylPoint_z r θ z)).deriv
  simp only [Function.comp_def] at hc
  rw [hc, clm_apply_vec3]
  simp [partialDeriv_def]

/-- Inverse cylindrical chain rule for `∂_{x₁} f(r cos θ, r sin θ, z)` when `r ≠ 0`. -/
theorem partialDeriv_zero_at_cylPoint {r θ z : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : DifferentiableAt ℝ f (cylPoint r θ z)) (hr : r ≠ 0) :
    partialDeriv 0 f (cylPoint r θ z) =
      Real.cos θ * deriv (fun ρ ↦ f (cylPoint ρ θ z)) r -
      r⁻¹ * Real.sin θ * deriv (fun φ ↦ f (cylPoint r φ z)) θ := by
  rw [deriv_cylPoint_r hf, deriv_cylPoint_theta hf]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  exact (calc
    Real.cos θ * (Real.cos θ * partialDeriv 0 f (cylPoint r θ z) +
        Real.sin θ * partialDeriv 1 f (cylPoint r θ z)) -
      r⁻¹ * Real.sin θ * (-r * Real.sin θ * partialDeriv 0 f (cylPoint r θ z) +
        r * Real.cos θ * partialDeriv 1 f (cylPoint r θ z))
      = (Real.sin θ ^ 2 * (r * r⁻¹) + Real.cos θ ^ 2) * partialDeriv 0 f (cylPoint r θ z) +
          (1 - r * r⁻¹) * Real.sin θ * Real.cos θ * partialDeriv 1 f (cylPoint r θ z) := by
        ring
    _ = partialDeriv 0 f (cylPoint r θ z) := by rw [hrr, mul_one, hsc]; ring).symm

/-- Inverse cylindrical chain rule for `∂_{x₂} f(r cos θ, r sin θ, z)` when `r ≠ 0`. -/
theorem partialDeriv_one_at_cylPoint {r θ z : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : DifferentiableAt ℝ f (cylPoint r θ z)) (hr : r ≠ 0) :
    partialDeriv 1 f (cylPoint r θ z) =
      Real.sin θ * deriv (fun ρ ↦ f (cylPoint ρ θ z)) r +
      r⁻¹ * Real.cos θ * deriv (fun φ ↦ f (cylPoint r φ z)) θ := by
  rw [deriv_cylPoint_r hf, deriv_cylPoint_theta hf]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  exact (calc
    Real.sin θ * (Real.cos θ * partialDeriv 0 f (cylPoint r θ z) +
        Real.sin θ * partialDeriv 1 f (cylPoint r θ z)) +
      r⁻¹ * Real.cos θ * (-r * Real.sin θ * partialDeriv 0 f (cylPoint r θ z) +
        r * Real.cos θ * partialDeriv 1 f (cylPoint r θ z))
      = (1 - r * r⁻¹) * Real.sin θ * Real.cos θ * partialDeriv 0 f (cylPoint r θ z) +
          (Real.sin θ ^ 2 + Real.cos θ ^ 2 * (r * r⁻¹)) * partialDeriv 1 f (cylPoint r θ z) := by
        ring
    _ = partialDeriv 1 f (cylPoint r θ z) := by rw [hrr, mul_one, hsc]; ring).symm

/-- Radial derivative of a vector field `u (cylPoint r θ z)`. -/
theorem vecDeriv_cylPoint_r {r θ z : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u (cylPoint r θ z)) :
    deriv (fun ρ ↦ u (cylPoint ρ θ z)) r =
      Real.cos θ • vecPartialDeriv 0 u (cylPoint r θ z) +
      Real.sin θ • vecPartialDeriv 1 u (cylPoint r θ z) := by
  have hc := (hu.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_cylPoint_r r θ z)).deriv
  simp only [Function.comp_def] at hc
  rw [hc, clm_apply_vec3]
  simp [vecPartialDeriv_def]

/-- Azimuthal derivative of a vector field `u (cylPoint r θ z)`. -/
theorem vecDeriv_cylPoint_theta {r θ z : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u (cylPoint r θ z)) :
    deriv (fun φ ↦ u (cylPoint r φ z)) θ =
      (-r * Real.sin θ) • vecPartialDeriv 0 u (cylPoint r θ z) +
      (r * Real.cos θ) • vecPartialDeriv 1 u (cylPoint r θ z) := by
  have hc := (hu.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_cylPoint_theta r θ z)).deriv
  simp only [Function.comp_def] at hc
  rw [hc, clm_apply_vec3]
  simp [vecPartialDeriv_def]

/-- Axial derivative of a vector field `u (cylPoint r θ z)`. -/
theorem vecDeriv_cylPoint_z {r θ z : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u (cylPoint r θ z)) :
    deriv (fun ζ ↦ u (cylPoint r θ ζ)) z =
      vecPartialDeriv 2 u (cylPoint r θ z) := by
  have hc := (hu.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_cylPoint_z r θ z)).deriv
  simp only [Function.comp_def] at hc
  rw [hc, clm_apply_vec3]
  simp [vecPartialDeriv_def]

private lemma contDiff_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ u y j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu

private lemma diffAt_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y ↦ u y j) x :=
  contDiff_diff (contDiff_coord hu j) x

private lemma diffAt_cylR {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (r θ z : ℝ) :
    DifferentiableAt ℝ (fun ρ ↦ f (cylPoint ρ θ z)) r :=
  contDiff_diff (hf.comp (contDiff_cylPoint_r θ z)) r

private lemma diffAt_cylTheta {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (r θ z : ℝ) : DifferentiableAt ℝ (fun φ ↦ f (cylPoint r φ z)) θ :=
  contDiff_diff (hf.comp (contDiff_cylPoint_theta r z)) θ

private lemma diffAt_cylZ {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (r θ z : ℝ) :
    DifferentiableAt ℝ (fun ζ ↦ f (cylPoint r θ ζ)) z :=
  contDiff_diff (hf.comp (contDiff_cylPoint_z r θ)) z

private lemma diffAt_cylPartialR_r {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (r θ z : ℝ) :
    DifferentiableAt ℝ (fun ρ ↦ cylPartialR (fun s φ ζ ↦ f (cylPoint s φ ζ)) ρ θ z) r := by
  have hfun : (fun ρ ↦ cylPartialR (fun s φ ζ ↦ f (cylPoint s φ ζ)) ρ θ z) =
      fun ρ ↦ Real.cos θ * partialDeriv 0 f (cylPoint ρ θ z) +
        Real.sin θ * partialDeriv 1 f (cylPoint ρ θ z) := by
    ext ρ; exact deriv_cylPoint_r (contDiff_diff hf _)
  rw [hfun]
  exact contDiff_diff
    ((contDiff_const.mul ((contDiff_partialDeriv hf).comp (contDiff_cylPoint_r θ z))).add
      (contDiff_const.mul ((contDiff_partialDeriv hf).comp (contDiff_cylPoint_r θ z)))) r

private lemma diffAt_cylPartialTheta_theta {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (r θ z : ℝ) :
    DifferentiableAt ℝ (fun φ ↦ cylPartialTheta (fun ρ s ζ ↦ f (cylPoint ρ s ζ)) r φ z) θ := by
  have hfun : (fun φ ↦ cylPartialTheta (fun ρ s ζ ↦ f (cylPoint ρ s ζ)) r φ z) =
      fun φ ↦ (-r * Real.sin φ) * partialDeriv 0 f (cylPoint r φ z) +
        (r * Real.cos φ) * partialDeriv 1 f (cylPoint r φ z) := by
    ext φ; exact deriv_cylPoint_theta (contDiff_diff hf _)
  rw [hfun]
  exact contDiff_diff (((contDiff_const.mul Real.contDiff_sin).mul
    ((contDiff_partialDeriv hf).comp (contDiff_cylPoint_theta r z))).add
    ((contDiff_const.mul Real.contDiff_cos).mul
      ((contDiff_partialDeriv hf).comp (contDiff_cylPoint_theta r z)))) θ

private lemma diffAt_cylPartialZ_z {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (r θ z : ℝ) :
    DifferentiableAt ℝ (fun ζ ↦ cylPartialZ (fun ρ φ s ↦ f (cylPoint ρ φ s)) r θ ζ) z := by
  have hfun : (fun ζ ↦ cylPartialZ (fun ρ φ s ↦ f (cylPoint ρ φ s)) r θ ζ) =
      fun ζ ↦ partialDeriv 2 f (cylPoint r θ ζ) := by
    ext ζ; exact deriv_cylPoint_z (contDiff_diff hf _)
  rw [hfun]
  exact contDiff_diff ((contDiff_partialDeriv hf).comp (contDiff_cylPoint_z r θ)) z

private lemma cylPartialR_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    cylPartialR (cylRadialComp u) r θ z =
      cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * Real.cos θ +
      cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * Real.sin θ := by
  have d0 := diffAt_cylR (contDiff_coord hu 0) r θ z
  have d1 := diffAt_cylR (contDiff_coord hu 1) r θ z
  change deriv (fun ρ ↦ u (cylPoint ρ θ z) 0 * Real.cos θ +
    u (cylPoint ρ θ z) 1 * Real.sin θ) r = _
  rw [deriv_fun_add (d0.mul_const _) (d1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field]
  rfl

private lemma cylPartialTheta_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    cylPartialTheta (cylRadialComp u) r θ z =
      cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * Real.cos θ +
      cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * Real.sin θ +
      cylSwirlComp u r θ z := by
  have d0 := diffAt_cylTheta (contDiff_coord hu 0) r θ z
  have d1 := diffAt_cylTheta (contDiff_coord hu 1) r θ z
  change deriv (fun φ ↦ u (cylPoint r φ z) 0 * Real.cos φ +
    u (cylPoint r φ z) 1 * Real.sin φ) θ = _
  rw [deriv_fun_add (d0.fun_mul Real.differentiableAt_cos)
      (d1.fun_mul Real.differentiableAt_sin),
    deriv_fun_mul d0 Real.differentiableAt_cos, deriv_fun_mul d1 Real.differentiableAt_sin,
    Real.deriv_cos, Real.deriv_sin]
  simp only [cylPartialTheta, cylSwirlComp_def]
  ring

private lemma cylPartialZ_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    cylPartialZ (cylRadialComp u) r θ z =
      cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * Real.cos θ +
      cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * Real.sin θ := by
  have d0 := diffAt_cylZ (contDiff_coord hu 0) r θ z
  have d1 := diffAt_cylZ (contDiff_coord hu 1) r θ z
  change deriv (fun ζ ↦ u (cylPoint r θ ζ) 0 * Real.cos θ +
    u (cylPoint r θ ζ) 1 * Real.sin θ) z = _
  rw [deriv_fun_add (d0.mul_const _) (d1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field]
  rfl

private lemma cylPartialR_cylSwirlComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    cylPartialR (cylSwirlComp u) r θ z =
      -cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * Real.sin θ +
      cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * Real.cos θ := by
  have d0 := diffAt_cylR (contDiff_coord hu 0) r θ z
  have d1 := diffAt_cylR (contDiff_coord hu 1) r θ z
  change deriv (fun ρ ↦ -u (cylPoint ρ θ z) 0 * Real.sin θ +
    u (cylPoint ρ θ z) 1 * Real.cos θ) r = _
  rw [deriv_fun_add (d0.fun_neg.mul_const _) (d1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field, deriv.fun_neg]
  rfl

private lemma cylPartialTheta_cylSwirlComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    cylPartialTheta (cylSwirlComp u) r θ z =
      -cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * Real.sin θ +
      cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * Real.cos θ -
      cylRadialComp u r θ z := by
  have d0 := diffAt_cylTheta (contDiff_coord hu 0) r θ z
  have d1 := diffAt_cylTheta (contDiff_coord hu 1) r θ z
  change deriv (fun φ ↦ -u (cylPoint r φ z) 0 * Real.sin φ +
    u (cylPoint r φ z) 1 * Real.cos φ) θ = _
  rw [deriv_fun_add (d0.fun_neg.fun_mul Real.differentiableAt_sin)
      (d1.fun_mul Real.differentiableAt_cos),
    deriv_fun_mul d0.fun_neg Real.differentiableAt_sin,
    deriv_fun_mul d1 Real.differentiableAt_cos,
    deriv.fun_neg, Real.deriv_sin, Real.deriv_cos]
  simp only [cylPartialTheta, cylRadialComp_def]
  ring

private lemma cylPartialZ_cylSwirlComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    cylPartialZ (cylSwirlComp u) r θ z =
      -cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * Real.sin θ +
      cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * Real.cos θ := by
  have d0 := diffAt_cylZ (contDiff_coord hu 0) r θ z
  have d1 := diffAt_cylZ (contDiff_coord hu 1) r θ z
  change deriv (fun ζ ↦ -u (cylPoint r θ ζ) 0 * Real.sin θ +
    u (cylPoint r θ ζ) 1 * Real.cos θ) z = _
  rw [deriv_fun_add (d0.fun_neg.mul_const _) (d1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field, deriv.fun_neg]
  rfl

end CylindricalChainRule

section CylindricalDivergence

/-- Cylindrical divergence identity `\eqref{eq: divu=divb=0}`:
`∂_r (r u^r) + ∂_θ u^θ + ∂_z (r u^z) = r (∇ · u)`. -/
theorem cyl_divergence_eq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (_hr : 0 < r) (θ z : ℝ) :
    deriv (fun ρ ↦ ρ * cylRadialComp u ρ θ z) r +
      deriv (fun φ ↦ cylSwirlComp u r φ z) θ +
      deriv (fun ζ ↦ r * cylAxialComp u r θ ζ) z =
    r * divergence3 u (cylPoint r θ z) := by
  have hrcomp : DifferentiableAt ℝ (fun ρ ↦ cylRadialComp u ρ θ z) r :=
    ((diffAt_cylR (contDiff_coord hu 0) r θ z).mul_const (Real.cos θ)).add
      ((diffAt_cylR (contDiff_coord hu 1) r θ z).mul_const (Real.sin θ))
  have hdr : deriv (fun ρ ↦ ρ * cylRadialComp u ρ θ z) r =
      cylRadialComp u r θ z + r * cylPartialR (cylRadialComp u) r θ z := by
    change deriv (fun ρ ↦ id ρ * cylRadialComp u ρ θ z) r = _
    rw [deriv_fun_mul differentiableAt_id hrcomp, deriv_id r, one_mul]
    rfl
  have hdz : deriv (fun ζ ↦ r * cylAxialComp u r θ ζ) z =
      r * cylPartialZ (cylAxialComp u) r θ z := by
    change deriv (fun ζ ↦ r * u (cylPoint r θ ζ) 2) z = _
    rw [deriv_const_mul r (diffAt_cylZ (contDiff_coord hu 2) r θ z)]
    rfl
  rw [hdr, hdz]
  change cylRadialComp u r θ z + r * cylPartialR (cylRadialComp u) r θ z +
    cylPartialTheta (cylSwirlComp u) r θ z + r * cylPartialZ (cylAxialComp u) r θ z = _
  rw [cylPartialR_cylRadialComp hu, cylPartialTheta_cylSwirlComp hu]
  simp only [cylPartialR, cylPartialTheta, cylPartialZ, cylAxialComp_def]
  rw [deriv_cylPoint_r (diffAt_coord hu 0 _), deriv_cylPoint_r (diffAt_coord hu 1 _),
    deriv_cylPoint_theta (diffAt_coord hu 0 _), deriv_cylPoint_theta (diffAt_coord hu 1 _),
    deriv_cylPoint_z (diffAt_coord hu 2 _)]
  have huat := contDiff_diff hu (cylPoint r θ z)
  simp only [divergence3_def, Fin.sum_univ_three, vecPartialDeriv_coord huat]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    cylRadialComp u r θ z +
        r * ((Real.cos θ * partialDeriv 0 (fun y ↦ u y 0) (cylPoint r θ z) +
          Real.sin θ * partialDeriv 1 (fun y ↦ u y 0) (cylPoint r θ z)) * Real.cos θ +
          (Real.cos θ * partialDeriv 0 (fun y ↦ u y 1) (cylPoint r θ z) +
          Real.sin θ * partialDeriv 1 (fun y ↦ u y 1) (cylPoint r θ z)) * Real.sin θ) +
        (-(-r * Real.sin θ * partialDeriv 0 (fun y ↦ u y 0) (cylPoint r θ z) +
          r * Real.cos θ * partialDeriv 1 (fun y ↦ u y 0) (cylPoint r θ z)) * Real.sin θ +
          (-r * Real.sin θ * partialDeriv 0 (fun y ↦ u y 1) (cylPoint r θ z) +
          r * Real.cos θ * partialDeriv 1 (fun y ↦ u y 1) (cylPoint r θ z)) * Real.cos θ -
          cylRadialComp u r θ z) +
        r * partialDeriv 2 (fun y ↦ u y 2) (cylPoint r θ z)
      = r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
          (partialDeriv 0 (fun y ↦ u y 0) (cylPoint r θ z) +
            partialDeriv 1 (fun y ↦ u y 1) (cylPoint r θ z)) +
          r * partialDeriv 2 (fun y ↦ u y 2) (cylPoint r θ z) := by ring
    _ = r * (partialDeriv 0 (fun y ↦ u y 0) (cylPoint r θ z) +
          partialDeriv 1 (fun y ↦ u y 1) (cylPoint r θ z) +
          partialDeriv 2 (fun y ↦ u y 2) (cylPoint r θ z)) := by rw [hsc]; ring

end CylindricalDivergence

section CylindricalMomentum

private lemma advection_eq_cylAdvection
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {r θ z : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : DifferentiableAt ℝ f (cylPoint r θ z)) (hr : r ≠ 0) :
    ∑ i : Fin 3, u (cylPoint r θ z) i * partialDeriv i f (cylPoint r θ z) =
      cylAdvection u (fun ρ φ ζ ↦ f (cylPoint ρ φ ζ)) r θ z := by
  simp only [Fin.sum_univ_three]
  rw [partialDeriv_zero_at_cylPoint hf hr, partialDeriv_one_at_cylPoint hf hr,
    ← deriv_cylPoint_z hf]
  simp only [cylAdvection, cylRadialComp_def, cylSwirlComp_def, cylAxialComp_def,
    cylPartialR, cylPartialTheta, cylPartialZ]
  ring

private lemma laplacian3_at_cylPoint
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : r ≠ 0) (θ z : ℝ) :
    laplacian3 f (cylPoint r θ z) =
      cylLaplacian (fun ρ φ ζ ↦ f (cylPoint ρ φ ζ)) r θ z := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (partialDeriv i f) (cylPoint r θ z) :=
    fun i ↦ contDiff_diff (contDiff_partialDeriv hf) _
  have h00 : cylPartialR (cylPartialR (fun ρ φ ζ ↦ f (cylPoint ρ φ ζ))) r θ z =
      Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 f) (cylPoint r θ z) +
      Real.cos θ * Real.sin θ * partialDeriv 1 (partialDeriv 0 f) (cylPoint r θ z) +
      Real.sin θ * Real.cos θ * partialDeriv 0 (partialDeriv 1 f) (cylPoint r θ z) +
      Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 f) (cylPoint r θ z) := by
    have hfun : (fun ρ ↦ cylPartialR (fun s φ ζ ↦ f (cylPoint s φ ζ)) ρ θ z) =
        fun ρ ↦ Real.cos θ * partialDeriv 0 f (cylPoint ρ θ z) +
          Real.sin θ * partialDeriv 1 f (cylPoint ρ θ z) := by
      ext ρ; exact deriv_cylPoint_r (contDiff_diff hf _)
    have d0 := diffAt_cylR (contDiff_partialDeriv (i := 0) hf) r θ z
    have d1 := diffAt_cylR (contDiff_partialDeriv (i := 1) hf) r θ z
    change deriv (fun ρ ↦ cylPartialR (fun s φ ζ ↦ f (cylPoint s φ ζ)) ρ θ z) r = _
    rw [hfun, deriv_fun_add (d0.const_mul _) (d1.const_mul _),
      deriv_const_mul _ d0, deriv_const_mul _ d1,
      deriv_cylPoint_r (hd 0), deriv_cylPoint_r (hd 1)]
    ring
  have h11 : cylPartialTheta (cylPartialTheta (fun ρ φ ζ ↦ f (cylPoint ρ φ ζ))) r θ z =
      -r * Real.cos θ * partialDeriv 0 f (cylPoint r θ z) -
      r * Real.sin θ * partialDeriv 1 f (cylPoint r θ z) +
      r ^ 2 * Real.sin θ ^ 2 * partialDeriv 0 (partialDeriv 0 f) (cylPoint r θ z) -
      r ^ 2 * Real.sin θ * Real.cos θ * partialDeriv 1 (partialDeriv 0 f) (cylPoint r θ z) -
      r ^ 2 * Real.cos θ * Real.sin θ * partialDeriv 0 (partialDeriv 1 f) (cylPoint r θ z) +
      r ^ 2 * Real.cos θ ^ 2 * partialDeriv 1 (partialDeriv 1 f) (cylPoint r θ z) := by
    have hfun : (fun φ ↦ cylPartialTheta (fun ρ s ζ ↦ f (cylPoint ρ s ζ)) r φ z) =
        fun φ ↦ (-r * Real.sin φ) * partialDeriv 0 f (cylPoint r φ z) +
          (r * Real.cos φ) * partialDeriv 1 f (cylPoint r φ z) := by
      ext φ; exact deriv_cylPoint_theta (contDiff_diff hf _)
    have d0 := diffAt_cylTheta (contDiff_partialDeriv (i := 0) hf) r θ z
    have d1 := diffAt_cylTheta (contDiff_partialDeriv (i := 1) hf) r θ z
    have ds : DifferentiableAt ℝ (fun φ ↦ -r * Real.sin φ) θ :=
      Real.differentiableAt_sin.const_mul (-r)
    have dc : DifferentiableAt ℝ (fun φ ↦ r * Real.cos φ) θ :=
      Real.differentiableAt_cos.const_mul r
    have hds : deriv (fun φ ↦ -r * Real.sin φ) θ = -r * Real.cos θ :=
      ((Real.hasDerivAt_sin θ).const_mul (-r)).deriv
    have hdc : deriv (fun φ ↦ r * Real.cos φ) θ = -r * Real.sin θ := by simp
    change deriv (fun φ ↦ cylPartialTheta (fun ρ s ζ ↦ f (cylPoint ρ s ζ)) r φ z) θ = _
    rw [hfun, deriv_fun_add (ds.fun_mul d0) (dc.fun_mul d1),
      deriv_fun_mul ds d0, deriv_fun_mul dc d1,
      hds, hdc, deriv_cylPoint_theta (hd 0), deriv_cylPoint_theta (hd 1)]
    ring
  have h22 : cylPartialZ (cylPartialZ (fun ρ φ ζ ↦ f (cylPoint ρ φ ζ))) r θ z =
      partialDeriv 2 (partialDeriv 2 f) (cylPoint r θ z) := by
    have hfun : (fun ζ ↦ cylPartialZ (fun ρ φ s ↦ f (cylPoint ρ φ s)) r θ ζ) =
        fun ζ ↦ partialDeriv 2 f (cylPoint r θ ζ) := by
      ext ζ; exact deriv_cylPoint_z (contDiff_diff hf _)
    change deriv (fun ζ ↦ cylPartialZ (fun ρ φ s ↦ f (cylPoint ρ φ s)) r θ ζ) z = _
    rw [hfun, deriv_cylPoint_z (hd 2)]
  simp only [cylLaplacian, laplacian3_def, Fin.sum_univ_three]
  rw [h00, h11, h22]
  have hr1 : cylPartialR (fun ρ φ ζ ↦ f (cylPoint ρ φ ζ)) r θ z =
      Real.cos θ * partialDeriv 0 f (cylPoint r θ z) +
      Real.sin θ * partialDeriv 1 f (cylPoint r θ z) :=
    deriv_cylPoint_r (contDiff_diff hf _)
  rw [hr1]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hr2 : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp
  have hr1' : ∀ a : ℝ, a * r * r⁻¹ ^ 2 = a * r⁻¹ := fun a ↦ by field_simp
  calc
    partialDeriv 0 (partialDeriv 0 f) (cylPoint r θ z) +
        partialDeriv 1 (partialDeriv 1 f) (cylPoint r θ z) +
        partialDeriv 2 (partialDeriv 2 f) (cylPoint r θ z)
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * partialDeriv 0 (partialDeriv 0 f) (cylPoint r θ z) +
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) * partialDeriv 1 (partialDeriv 1 f) (cylPoint r θ z) +
          partialDeriv 2 (partialDeriv 2 f) (cylPoint r θ z) := by rw [hsc]; ring
    _ = Real.cos θ ^ 2 * partialDeriv 0 (partialDeriv 0 f) (cylPoint r θ z) +
          Real.sin θ ^ 2 * (r ^ 2 * r⁻¹ ^ 2) * partialDeriv 0 (partialDeriv 0 f) (cylPoint r θ z) +
          Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 f) (cylPoint r θ z) +
          Real.cos θ ^ 2 * (r ^ 2 * r⁻¹ ^ 2) * partialDeriv 1 (partialDeriv 1 f) (cylPoint r θ z) +
          (1 - r ^ 2 * r⁻¹ ^ 2) * Real.sin θ * Real.cos θ *
            partialDeriv 1 (partialDeriv 0 f) (cylPoint r θ z) +
          (1 - r ^ 2 * r⁻¹ ^ 2) * Real.cos θ * Real.sin θ *
            partialDeriv 0 (partialDeriv 1 f) (cylPoint r θ z) +
          partialDeriv 2 (partialDeriv 2 f) (cylPoint r θ z) := by rw [hr2]; ring
    _ = _ := by
        ring_nf
        rw [hr1', hr1']
        ring

private lemma deriv_linear_comb {f₀ f₁ : ℝ → ℝ} {c₀ c₁ x : ℝ}
    (hf₀ : DifferentiableAt ℝ f₀ x) (hf₁ : DifferentiableAt ℝ f₁ x) :
    deriv (fun t ↦ f₀ t * c₀ + f₁ t * c₁) x = deriv f₀ x * c₀ + deriv f₁ x * c₁ := by
  rw [deriv_fun_add (hf₀.mul_const c₀) (hf₁.mul_const c₁),
    deriv_mul_const_field, deriv_mul_const_field]

private lemma deriv_neg_linear_comb {f₀ f₁ : ℝ → ℝ} {c₀ c₁ x : ℝ}
    (hf₀ : DifferentiableAt ℝ f₀ x) (hf₁ : DifferentiableAt ℝ f₁ x) :
    deriv (fun t ↦ -f₀ t * c₀ + f₁ t * c₁) x = -deriv f₀ x * c₀ + deriv f₁ x * c₁ := by
  rw [deriv_fun_add (hf₀.fun_neg.mul_const c₀) (hf₁.mul_const c₁),
    deriv_mul_const_field, deriv_mul_const_field, deriv.fun_neg]

private lemma deriv_rot_comb {f₀ f₁ g : ℝ → ℝ} {θ : ℝ}
    (hf₀ : DifferentiableAt ℝ f₀ θ) (hf₁ : DifferentiableAt ℝ f₁ θ)
    (hg : DifferentiableAt ℝ g θ) :
    deriv (fun φ ↦ -f₀ φ * Real.sin φ + f₁ φ * Real.cos φ - g φ) θ =
      -deriv f₀ θ * Real.sin θ - f₀ θ * Real.cos θ +
      deriv f₁ θ * Real.cos θ - f₁ θ * Real.sin θ - deriv g θ := by
  rw [deriv_fun_sub ((hf₀.fun_neg.fun_mul Real.differentiableAt_sin).fun_add
      (hf₁.fun_mul Real.differentiableAt_cos)) hg,
    deriv_fun_add (hf₀.fun_neg.fun_mul Real.differentiableAt_sin)
      (hf₁.fun_mul Real.differentiableAt_cos),
    deriv_fun_mul hf₀.fun_neg Real.differentiableAt_sin,
    deriv_fun_mul hf₁ Real.differentiableAt_cos,
    deriv.fun_neg, Real.deriv_sin, Real.deriv_cos]
  ring

private lemma cylLaplacian_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : r ≠ 0) (θ z : ℝ) :
    cylLaplacian (cylRadialComp u) r θ z - cylRadialComp u r θ z / r ^ 2 =
      laplacian3 (fun y ↦ u y 0) (cylPoint r θ z) * Real.cos θ +
      laplacian3 (fun y ↦ u y 1) (cylPoint r θ z) * Real.sin θ +
      2 / r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z := by
  have hc0 := contDiff_coord hu 0
  have hc1 := contDiff_coord hu 1
  have hrr : cylPartialR (cylPartialR (cylRadialComp u)) r θ z =
      cylPartialR (cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0)) r θ z * Real.cos θ +
      cylPartialR (cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1)) r θ z * Real.sin θ := by
    have hfun : (fun ρ ↦ cylPartialR (cylRadialComp u) ρ θ z) =
        fun ρ ↦ cylPartialR (fun s φ ζ ↦ u (cylPoint s φ ζ) 0) ρ θ z * Real.cos θ +
          cylPartialR (fun s φ ζ ↦ u (cylPoint s φ ζ) 1) ρ θ z * Real.sin θ := by
      ext ρ; exact cylPartialR_cylRadialComp hu ρ θ z
    change deriv (fun ρ ↦ cylPartialR (cylRadialComp u) ρ θ z) r = _
    rw [hfun, deriv_linear_comb (diffAt_cylPartialR_r hc0 r θ z) (diffAt_cylPartialR_r hc1 r θ z)]
    rfl
  have htt : cylPartialTheta (cylPartialTheta (cylRadialComp u)) r θ z =
      cylPartialTheta (cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0)) r θ z * Real.cos θ +
      cylPartialTheta (cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1)) r θ z * Real.sin θ +
      2 * cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z := by
    have hfun : (fun φ ↦ cylPartialTheta (cylRadialComp u) r φ z) =
        fun φ ↦ cylPartialTheta (fun ρ s ζ ↦ u (cylPoint ρ s ζ) 0) r φ z * Real.cos φ +
          cylPartialTheta (fun ρ s ζ ↦ u (cylPoint ρ s ζ) 1) r φ z * Real.sin φ +
          cylSwirlComp u r φ z := by
      ext φ; exact cylPartialTheta_cylRadialComp hu r φ z
    have d0 := diffAt_cylPartialTheta_theta hc0 r θ z
    have d1 := diffAt_cylPartialTheta_theta hc1 r θ z
    have ds : DifferentiableAt ℝ (fun φ ↦ cylSwirlComp u r φ z) θ :=
      ((diffAt_cylTheta hc0 r θ z).fun_neg.fun_mul Real.differentiableAt_sin).fun_add
        ((diffAt_cylTheta hc1 r θ z).fun_mul Real.differentiableAt_cos)
    change deriv (fun φ ↦ cylPartialTheta (cylRadialComp u) r φ z) θ = _
    rw [hfun, deriv_fun_add ((d0.fun_mul Real.differentiableAt_cos).fun_add
        (d1.fun_mul Real.differentiableAt_sin)) ds,
      deriv_fun_add (d0.fun_mul Real.differentiableAt_cos)
        (d1.fun_mul Real.differentiableAt_sin),
      deriv_fun_mul d0 Real.differentiableAt_cos, deriv_fun_mul d1 Real.differentiableAt_sin,
      Real.deriv_cos, Real.deriv_sin]
    change _ + cylPartialTheta (cylSwirlComp u) r θ z = _
    rw [cylPartialTheta_cylSwirlComp hu]
    simp only [cylPartialTheta, cylRadialComp_def]
    ring
  have hzz : cylPartialZ (cylPartialZ (cylRadialComp u)) r θ z =
      cylPartialZ (cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0)) r θ z * Real.cos θ +
      cylPartialZ (cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1)) r θ z * Real.sin θ := by
    have hfun : (fun ζ ↦ cylPartialZ (cylRadialComp u) r θ ζ) =
        fun ζ ↦ cylPartialZ (fun ρ φ s ↦ u (cylPoint ρ φ s) 0) r θ ζ * Real.cos θ +
          cylPartialZ (fun ρ φ s ↦ u (cylPoint ρ φ s) 1) r θ ζ * Real.sin θ := by
      ext ζ; exact cylPartialZ_cylRadialComp hu r θ ζ
    change deriv (fun ζ ↦ cylPartialZ (cylRadialComp u) r θ ζ) z = _
    rw [hfun, deriv_linear_comb (diffAt_cylPartialZ_z hc0 r θ z) (diffAt_cylPartialZ_z hc1 r θ z)]
    rfl
  rw [cylLaplacian, hrr, cylPartialR_cylRadialComp hu, htt, hzz,
    laplacian3_at_cylPoint hc0 hr, laplacian3_at_cylPoint hc1 hr]
  simp only [cylLaplacian, div_eq_mul_inv, inv_pow]
  ring

private lemma cylLaplacian_cylSwirlComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : r ≠ 0) (θ z : ℝ) :
    cylLaplacian (cylSwirlComp u) r θ z - cylSwirlComp u r θ z / r ^ 2 =
      -laplacian3 (fun y ↦ u y 0) (cylPoint r θ z) * Real.sin θ +
      laplacian3 (fun y ↦ u y 1) (cylPoint r θ z) * Real.cos θ -
      2 / r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z := by
  have hc0 := contDiff_coord hu 0
  have hc1 := contDiff_coord hu 1
  have hrr : cylPartialR (cylPartialR (cylSwirlComp u)) r θ z =
      -cylPartialR (cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0)) r θ z * Real.sin θ +
      cylPartialR (cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1)) r θ z * Real.cos θ := by
    have hfun : (fun ρ ↦ cylPartialR (cylSwirlComp u) ρ θ z) =
        fun ρ ↦ -cylPartialR (fun s φ ζ ↦ u (cylPoint s φ ζ) 0) ρ θ z * Real.sin θ +
          cylPartialR (fun s φ ζ ↦ u (cylPoint s φ ζ) 1) ρ θ z * Real.cos θ := by
      ext ρ; exact cylPartialR_cylSwirlComp hu ρ θ z
    change deriv (fun ρ ↦ cylPartialR (cylSwirlComp u) ρ θ z) r = _
    rw [hfun,
      deriv_neg_linear_comb (diffAt_cylPartialR_r hc0 r θ z) (diffAt_cylPartialR_r hc1 r θ z)]
    rfl
  have htt : cylPartialTheta (cylPartialTheta (cylSwirlComp u)) r θ z =
      -cylPartialTheta (cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0)) r θ z * Real.sin θ +
      cylPartialTheta (cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1)) r θ z * Real.cos θ -
      2 * cylPartialTheta (cylRadialComp u) r θ z + cylSwirlComp u r θ z := by
    have hfun : (fun φ ↦ cylPartialTheta (cylSwirlComp u) r φ z) =
        fun φ ↦ -cylPartialTheta (fun ρ s ζ ↦ u (cylPoint ρ s ζ) 0) r φ z * Real.sin φ +
          cylPartialTheta (fun ρ s ζ ↦ u (cylPoint ρ s ζ) 1) r φ z * Real.cos φ -
          cylRadialComp u r φ z := by
      ext φ; exact cylPartialTheta_cylSwirlComp hu r φ z
    have dr : DifferentiableAt ℝ (fun φ ↦ cylRadialComp u r φ z) θ :=
      ((diffAt_cylTheta hc0 r θ z).mul Real.differentiableAt_cos).add
        ((diffAt_cylTheta hc1 r θ z).mul Real.differentiableAt_sin)
    change deriv (fun φ ↦ cylPartialTheta (cylSwirlComp u) r φ z) θ = _
    rw [hfun,
      deriv_rot_comb (diffAt_cylPartialTheta_theta hc0 r θ z)
        (diffAt_cylPartialTheta_theta hc1 r θ z) dr]
    change _ - cylPartialTheta (cylRadialComp u) r θ z = _
    rw [cylPartialTheta_cylRadialComp hu]
    simp only [cylPartialTheta, cylSwirlComp_def]
    ring
  have hzz : cylPartialZ (cylPartialZ (cylSwirlComp u)) r θ z =
      -cylPartialZ (cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0)) r θ z * Real.sin θ +
      cylPartialZ (cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1)) r θ z * Real.cos θ := by
    have hfun : (fun ζ ↦ cylPartialZ (cylSwirlComp u) r θ ζ) =
        fun ζ ↦ -cylPartialZ (fun ρ φ s ↦ u (cylPoint ρ φ s) 0) r θ ζ * Real.sin θ +
          cylPartialZ (fun ρ φ s ↦ u (cylPoint ρ φ s) 1) r θ ζ * Real.cos θ := by
      ext ζ; exact cylPartialZ_cylSwirlComp hu r θ ζ
    change deriv (fun ζ ↦ cylPartialZ (cylSwirlComp u) r θ ζ) z = _
    rw [hfun,
      deriv_neg_linear_comb (diffAt_cylPartialZ_z hc0 r θ z) (diffAt_cylPartialZ_z hc1 r θ z)]
    rfl
  rw [cylLaplacian, hrr, cylPartialR_cylSwirlComp hu, htt, hzz,
    laplacian3_at_cylPoint hc0 hr, laplacian3_at_cylPoint hc1 hr]
  simp only [cylLaplacian, div_eq_mul_inv, inv_pow]
  ring

private lemma momentum_coord_eq
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (∑ i : Fin 3, u x i * partialDeriv i (fun y ↦ u y j) x) +
      gradient3 p x j -
      (∑ i : Fin 3, b x i * partialDeriv i (fun y ↦ b y j) x) -
      laplacian3 (fun y ↦ u y j) x = 0 := by
  have hmomP := hmom x
  have hj : (convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x) j = 0 := by
    rw [hmomP]; rfl
  have huat := contDiff_diff hu x
  have hbat := contDiff_diff hb x
  simp only [PiLp.sub_apply, PiLp.add_apply, convective3_def, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecPartialDeriv_coord huat,
    vecPartialDeriv_coord hbat, vecLaplacian3_def] at hj
  fin_cases j <;> simpa using hj

/-- Radial cylindrical momentum equation `\eqref{eq: cylindrical}_1`:
`u · ∇ u^r - (u^θ)² / r + (2 / r²) ∂_θ u^θ + ∂_r p = b · ∇ b^r - (b^θ)² / r + (Δ - 1/r²) u^r`. -/
theorem cyl_momentum_radial
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylAdvection u (cylRadialComp u) r θ z - (cylSwirlComp u r θ z) ^ 2 / r +
      2 / r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z +
      deriv (fun ρ ↦ p (cylPoint ρ θ z)) r =
    cylAdvection b (cylRadialComp b) r θ z - (cylSwirlComp b r θ z) ^ 2 / r +
      (cylLaplacian (cylRadialComp u) r θ z - cylRadialComp u r θ z / r ^ 2) := by
  have hr0 : r ≠ 0 := hr.ne'
  have h0 := momentum_coord_eq hu hb hmom (cylPoint r θ z) 0
  have h1 := momentum_coord_eq hu hb hmom (cylPoint r θ z) 1
  simp only [gradient3_def, vec3_zero, vec3_one] at h0 h1
  have hu0 := advection_eq_cylAdvection u (diffAt_coord hu 0 (cylPoint r θ z)) hr0
  have hu1 := advection_eq_cylAdvection u (diffAt_coord hu 1 (cylPoint r θ z)) hr0
  have hb0 := advection_eq_cylAdvection b (diffAt_coord hb 0 (cylPoint r θ z)) hr0
  have hb1 := advection_eq_cylAdvection b (diffAt_coord hb 1 (cylPoint r θ z)) hr0
  have hcomb : (∑ i : Fin 3, u (cylPoint r θ z) i *
        partialDeriv i (fun y ↦ u y 0) (cylPoint r θ z)) * Real.cos θ +
      (∑ i : Fin 3, u (cylPoint r θ z) i *
        partialDeriv i (fun y ↦ u y 1) (cylPoint r θ z)) * Real.sin θ +
      (Real.cos θ * partialDeriv 0 p (cylPoint r θ z) +
        Real.sin θ * partialDeriv 1 p (cylPoint r θ z)) -
      ((∑ i : Fin 3, b (cylPoint r θ z) i *
          partialDeriv i (fun y ↦ b y 0) (cylPoint r θ z)) * Real.cos θ +
        (∑ i : Fin 3, b (cylPoint r θ z) i *
          partialDeriv i (fun y ↦ b y 1) (cylPoint r θ z)) * Real.sin θ) -
      (laplacian3 (fun y ↦ u y 0) (cylPoint r θ z) * Real.cos θ +
        laplacian3 (fun y ↦ u y 1) (cylPoint r θ z) * Real.sin θ) = 0 := by
    linear_combination h0 * Real.cos θ + h1 * Real.sin θ
  rw [hu0, hu1, hb0, hb1, ← deriv_cylPoint_r (contDiff_diff hp _)] at hcomb
  have hlap := cylLaplacian_cylRadialComp hu hr0 θ z
  have hr2 : (r ^ 2)⁻¹ = r⁻¹ ^ 2 := (inv_pow r 2).symm
  simp only [cylAdvection, cylPartialR_cylRadialComp hu, cylPartialTheta_cylRadialComp hu,
    cylPartialZ_cylRadialComp hu, cylPartialR_cylRadialComp hb,
    cylPartialTheta_cylRadialComp hb, cylPartialZ_cylRadialComp hb, div_eq_mul_inv,
    hr2] at hcomb hlap ⊢
  linear_combination hcomb - hlap

/-- Swirl cylindrical momentum equation `\eqref{eq: cylindrical}_2`:
`u · ∇ u^θ + u^θ u^r / r - (2 / r²) ∂_θ u^r + r⁻¹ ∂_θ p =
  b · ∇ b^θ + b^r b^θ / r + (Δ - 1/r²) u^θ`. -/
theorem cyl_momentum_swirl
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylAdvection u (cylSwirlComp u) r θ z +
      cylSwirlComp u r θ z * cylRadialComp u r θ z / r -
      2 / r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z +
      r⁻¹ * deriv (fun φ ↦ p (cylPoint r φ z)) θ =
    cylAdvection b (cylSwirlComp b) r θ z +
      cylRadialComp b r θ z * cylSwirlComp b r θ z / r +
      (cylLaplacian (cylSwirlComp u) r θ z - cylSwirlComp u r θ z / r ^ 2) := by
  have hr0 : r ≠ 0 := hr.ne'
  have h0 := momentum_coord_eq hu hb hmom (cylPoint r θ z) 0
  have h1 := momentum_coord_eq hu hb hmom (cylPoint r θ z) 1
  simp only [gradient3_def, vec3_zero, vec3_one] at h0 h1
  have hu0 := advection_eq_cylAdvection u (diffAt_coord hu 0 (cylPoint r θ z)) hr0
  have hu1 := advection_eq_cylAdvection u (diffAt_coord hu 1 (cylPoint r θ z)) hr0
  have hb0 := advection_eq_cylAdvection b (diffAt_coord hb 0 (cylPoint r θ z)) hr0
  have hb1 := advection_eq_cylAdvection b (diffAt_coord hb 1 (cylPoint r θ z)) hr0
  have hpth : r⁻¹ * deriv (fun φ ↦ p (cylPoint r φ z)) θ =
      -partialDeriv 0 p (cylPoint r θ z) * Real.sin θ +
      partialDeriv 1 p (cylPoint r θ z) * Real.cos θ := by
    rw [deriv_cylPoint_theta (contDiff_diff hp _)]
    field_simp
  have hcomb : -(∑ i : Fin 3, u (cylPoint r θ z) i *
        partialDeriv i (fun y ↦ u y 0) (cylPoint r θ z)) * Real.sin θ +
      (∑ i : Fin 3, u (cylPoint r θ z) i *
        partialDeriv i (fun y ↦ u y 1) (cylPoint r θ z)) * Real.cos θ +
      (-partialDeriv 0 p (cylPoint r θ z) * Real.sin θ +
        partialDeriv 1 p (cylPoint r θ z) * Real.cos θ) -
      (-(∑ i : Fin 3, b (cylPoint r θ z) i *
          partialDeriv i (fun y ↦ b y 0) (cylPoint r θ z)) * Real.sin θ +
        (∑ i : Fin 3, b (cylPoint r θ z) i *
          partialDeriv i (fun y ↦ b y 1) (cylPoint r θ z)) * Real.cos θ) -
      (-laplacian3 (fun y ↦ u y 0) (cylPoint r θ z) * Real.sin θ +
        laplacian3 (fun y ↦ u y 1) (cylPoint r θ z) * Real.cos θ) = 0 := by
    linear_combination -h0 * Real.sin θ + h1 * Real.cos θ
  rw [hu0, hu1, hb0, hb1, ← hpth] at hcomb
  have hlap := cylLaplacian_cylSwirlComp hu hr0 θ z
  have hr2 : (r ^ 2)⁻¹ = r⁻¹ ^ 2 := (inv_pow r 2).symm
  simp only [cylAdvection, cylPartialR_cylSwirlComp hu, cylPartialTheta_cylSwirlComp hu,
    cylPartialZ_cylSwirlComp hu, cylPartialR_cylSwirlComp hb, cylPartialTheta_cylSwirlComp hb,
    cylPartialZ_cylSwirlComp hb, div_eq_mul_inv, hr2] at hcomb hlap ⊢
  linear_combination hcomb - hlap

/-- Axial cylindrical momentum equation `\eqref{eq: cylindrical}_3`:
`u · ∇ u^z + ∂_z p = b · ∇ b^z + Δ u^z`. -/
theorem cyl_momentum_axial
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylAdvection u (cylAxialComp u) r θ z + deriv (fun ζ ↦ p (cylPoint r θ ζ)) z =
    cylAdvection b (cylAxialComp b) r θ z + cylLaplacian (cylAxialComp u) r θ z := by
  have hr0 : r ≠ 0 := hr.ne'
  have h2 := momentum_coord_eq hu hb hmom (cylPoint r θ z) 2
  simp only [gradient3_def, vec3_two] at h2
  rw [advection_eq_cylAdvection u (diffAt_coord hu 2 (cylPoint r θ z)) hr0,
    advection_eq_cylAdvection b (diffAt_coord hb 2 (cylPoint r θ z)) hr0,
    ← deriv_cylPoint_z (contDiff_diff hp _),
    laplacian3_at_cylPoint (contDiff_coord hu 2) hr0] at h2
  change cylAdvection u (cylAxialComp u) r θ z + deriv (fun ζ ↦ p (cylPoint r θ ζ)) z -
    cylAdvection b (cylAxialComp b) r θ z - cylLaplacian (cylAxialComp u) r θ z = 0 at h2
  linarith

end CylindricalMomentum

section CylindricalGradientBounds

/-- Squared Jacobian Frobenius norm in cylindrical coordinates:
`|∇u|² = |∂_r u|² + r⁻² |∂_θ u|² + |∂_z u|²`. -/
theorem gradNormSq3_at_cylPoint
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hu : DifferentiableAt ℝ u (cylPoint r θ z)) :
    gradNormSq3 u (cylPoint r θ z) =
      ‖deriv (fun ρ ↦ u (cylPoint ρ θ z)) r‖ ^ 2 +
      r⁻¹ ^ 2 * ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ ^ 2 +
      ‖deriv (fun ζ ↦ u (cylPoint r θ ζ)) z‖ ^ 2 := by
  have hr0 : r ≠ 0 := hr.ne'
  rw [vecDeriv_cylPoint_r hu, vecDeriv_cylPoint_theta hu, vecDeriv_cylPoint_z hu,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [gradNormSq3_def, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hr2 : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp
  calc
    (vecPartialDeriv 0 u (cylPoint r θ z) 0 ^ 2 +
        vecPartialDeriv 0 u (cylPoint r θ z) 1 ^ 2 +
        vecPartialDeriv 0 u (cylPoint r θ z) 2 ^ 2) +
      (vecPartialDeriv 1 u (cylPoint r θ z) 0 ^ 2 +
        vecPartialDeriv 1 u (cylPoint r θ z) 1 ^ 2 +
        vecPartialDeriv 1 u (cylPoint r θ z) 2 ^ 2) +
      (vecPartialDeriv 2 u (cylPoint r θ z) 0 ^ 2 +
        vecPartialDeriv 2 u (cylPoint r θ z) 1 ^ 2 +
        vecPartialDeriv 2 u (cylPoint r θ z) 2 ^ 2)
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
          (vecPartialDeriv 0 u (cylPoint r θ z) 0 ^ 2 +
            vecPartialDeriv 0 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 0 u (cylPoint r θ z) 2 ^ 2) +
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
          (vecPartialDeriv 1 u (cylPoint r θ z) 0 ^ 2 +
            vecPartialDeriv 1 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 1 u (cylPoint r θ z) 2 ^ 2) +
        (vecPartialDeriv 2 u (cylPoint r θ z) 0 ^ 2 +
          vecPartialDeriv 2 u (cylPoint r θ z) 1 ^ 2 +
          vecPartialDeriv 2 u (cylPoint r θ z) 2 ^ 2) := by rw [hsc]; ring
    _ = (Real.cos θ ^ 2 + (r ^ 2 * r⁻¹ ^ 2) * Real.sin θ ^ 2) *
          (vecPartialDeriv 0 u (cylPoint r θ z) 0 ^ 2 +
            vecPartialDeriv 0 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 0 u (cylPoint r θ z) 2 ^ 2) +
        (Real.sin θ ^ 2 + (r ^ 2 * r⁻¹ ^ 2) * Real.cos θ ^ 2) *
          (vecPartialDeriv 1 u (cylPoint r θ z) 0 ^ 2 +
            vecPartialDeriv 1 u (cylPoint r θ z) 1 ^ 2 +
            vecPartialDeriv 1 u (cylPoint r θ z) 2 ^ 2) +
        2 * (1 - r ^ 2 * r⁻¹ ^ 2) * Real.sin θ * Real.cos θ *
          (vecPartialDeriv 0 u (cylPoint r θ z) 0 * vecPartialDeriv 1 u (cylPoint r θ z) 0 +
            vecPartialDeriv 0 u (cylPoint r θ z) 1 * vecPartialDeriv 1 u (cylPoint r θ z) 1 +
            vecPartialDeriv 0 u (cylPoint r θ z) 2 * vecPartialDeriv 1 u (cylPoint r θ z) 2) +
        (vecPartialDeriv 2 u (cylPoint r θ z) 0 ^ 2 +
          vecPartialDeriv 2 u (cylPoint r θ z) 1 ^ 2 +
          vecPartialDeriv 2 u (cylPoint r θ z) 2 ^ 2) := by rw [hr2]; ring
    _ = _ := by ring

private lemma sq_le_gradNormSq3_of_inner_r
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hu : DifferentiableAt ℝ u (cylPoint r θ z))
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    ⟪deriv (fun ρ ↦ u (cylPoint ρ θ z)) r, e⟫_ℝ ^ 2 ≤ gradNormSq3 u (cylPoint r θ z) := by
  have hcs : |⟪deriv (fun ρ ↦ u (cylPoint ρ θ z)) r, e⟫_ℝ| ≤
      ‖deriv (fun ρ ↦ u (cylPoint ρ θ z)) r‖ := by
    simpa [he] using abs_real_inner_le_norm (deriv (fun ρ ↦ u (cylPoint ρ θ z)) r) e
  have hsq : ⟪deriv (fun ρ ↦ u (cylPoint ρ θ z)) r, e⟫_ℝ ^ 2 ≤
      ‖deriv (fun ρ ↦ u (cylPoint ρ θ z)) r‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [gradNormSq3_at_cylPoint hr θ z hu]
  nlinarith [sq_nonneg (r⁻¹ * ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖),
    sq_nonneg ‖deriv (fun ζ ↦ u (cylPoint r θ ζ)) z‖]

private lemma sq_le_gradNormSq3_of_inner_theta
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hu : DifferentiableAt ℝ u (cylPoint r θ z))
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    (r⁻¹ * ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, e⟫_ℝ) ^ 2 ≤
      gradNormSq3 u (cylPoint r θ z) := by
  have hcs : |⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, e⟫_ℝ| ≤
      ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ := by
    simpa [he] using abs_real_inner_le_norm (deriv (fun φ ↦ u (cylPoint r φ z)) θ) e
  have hsq : ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, e⟫_ℝ ^ 2 ≤
      ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [gradNormSq3_at_cylPoint hr θ z hu]
  have hmul : r⁻¹ ^ 2 * ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, e⟫_ℝ ^ 2 ≤
      r⁻¹ ^ 2 * ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg r⁻¹)
  nlinarith [sq_nonneg ‖deriv (fun ρ ↦ u (cylPoint ρ θ z)) r‖,
    sq_nonneg ‖deriv (fun ζ ↦ u (cylPoint r θ ζ)) z‖]

private lemma sq_le_gradNormSq3_of_inner_z
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hu : DifferentiableAt ℝ u (cylPoint r θ z))
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    ⟪deriv (fun ζ ↦ u (cylPoint r θ ζ)) z, e⟫_ℝ ^ 2 ≤ gradNormSq3 u (cylPoint r θ z) := by
  have hcs : |⟪deriv (fun ζ ↦ u (cylPoint r θ ζ)) z, e⟫_ℝ| ≤
      ‖deriv (fun ζ ↦ u (cylPoint r θ ζ)) z‖ := by
    simpa [he] using abs_real_inner_le_norm (deriv (fun ζ ↦ u (cylPoint r θ ζ)) z) e
  have hsq : ⟪deriv (fun ζ ↦ u (cylPoint r θ ζ)) z, e⟫_ℝ ^ 2 ≤
      ‖deriv (fun ζ ↦ u (cylPoint r θ ζ)) z‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [gradNormSq3_at_cylPoint hr θ z hu]
  nlinarith [sq_nonneg ‖deriv (fun ρ ↦ u (cylPoint ρ θ z)) r‖,
    sq_nonneg (r⁻¹ * ‖deriv (fun φ ↦ u (cylPoint r φ z)) θ‖)]

private lemma abs_le_sqrt_of_sq_le {a S : ℝ} (h : a ^ 2 ≤ S) : |a| ≤ Real.sqrt S := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

private lemma inner_vecDeriv_r_unit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z a b c : ℝ) :
    ⟪deriv (fun ρ ↦ u (cylPoint ρ θ z)) r, vec3 a b c⟫_ℝ =
      cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * a +
      cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * b +
      cylPartialR (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 2) r θ z * c := by
  have huat := contDiff_diff hu (cylPoint r θ z)
  rw [vecDeriv_cylPoint_r huat]
  simp only [cylPartialR]
  rw [deriv_cylPoint_r (diffAt_coord hu 0 _), deriv_cylPoint_r (diffAt_coord hu 1 _),
    deriv_cylPoint_r (diffAt_coord hu 2 _),
    ← vec3_eta (vecPartialDeriv 0 u (cylPoint r θ z)),
    ← vec3_eta (vecPartialDeriv 1 u (cylPoint r θ z)),
    smul_vec3, smul_vec3, vec3_add, inner_vec3,
    vecPartialDeriv_coord huat 0 0, vecPartialDeriv_coord huat 0 1, vecPartialDeriv_coord huat 0 2,
    vecPartialDeriv_coord huat 1 0, vecPartialDeriv_coord huat 1 1, vecPartialDeriv_coord huat 1 2]

private lemma inner_vecDeriv_theta_unit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z a b c : ℝ) :
    ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, vec3 a b c⟫_ℝ =
      cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * a +
      cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * b +
      cylPartialTheta (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 2) r θ z * c := by
  have huat := contDiff_diff hu (cylPoint r θ z)
  rw [vecDeriv_cylPoint_theta huat]
  simp only [cylPartialTheta]
  rw [deriv_cylPoint_theta (diffAt_coord hu 0 _), deriv_cylPoint_theta (diffAt_coord hu 1 _),
    deriv_cylPoint_theta (diffAt_coord hu 2 _),
    ← vec3_eta (vecPartialDeriv 0 u (cylPoint r θ z)),
    ← vec3_eta (vecPartialDeriv 1 u (cylPoint r θ z)),
    smul_vec3, smul_vec3, vec3_add, inner_vec3,
    vecPartialDeriv_coord huat 0 0, vecPartialDeriv_coord huat 0 1, vecPartialDeriv_coord huat 0 2,
    vecPartialDeriv_coord huat 1 0, vecPartialDeriv_coord huat 1 1, vecPartialDeriv_coord huat 1 2]

private lemma inner_vecDeriv_z_unit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z a b c : ℝ) :
    ⟪deriv (fun ζ ↦ u (cylPoint r θ ζ)) z, vec3 a b c⟫_ℝ =
      cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 0) r θ z * a +
      cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 1) r θ z * b +
      cylPartialZ (fun ρ φ ζ ↦ u (cylPoint ρ φ ζ) 2) r θ z * c := by
  have huat := contDiff_diff hu (cylPoint r θ z)
  rw [vecDeriv_cylPoint_z huat]
  simp only [cylPartialZ]
  rw [deriv_cylPoint_z (diffAt_coord hu 0 _), deriv_cylPoint_z (diffAt_coord hu 1 _),
    deriv_cylPoint_z (diffAt_coord hu 2 _),
    ← vec3_eta (vecPartialDeriv 2 u (cylPoint r θ z)), inner_vec3,
    vecPartialDeriv_coord huat 2 0, vecPartialDeriv_coord huat 2 1, vecPartialDeriv_coord huat 2 2]

private lemma inner_vecDeriv_r_radialUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun ρ ↦ u (cylPoint ρ θ z)) r, radialUnit θ⟫_ℝ =
      cylPartialR (cylRadialComp u) r θ z := by
  rw [radialUnit_def, inner_vecDeriv_r_unit hu, cylPartialR_cylRadialComp hu]
  ring

private lemma inner_vecDeriv_theta_radialUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, radialUnit θ⟫_ℝ =
      cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z := by
  rw [radialUnit_def, inner_vecDeriv_theta_unit hu, cylPartialTheta_cylRadialComp hu]
  ring

private lemma inner_vecDeriv_z_radialUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun ζ ↦ u (cylPoint r θ ζ)) z, radialUnit θ⟫_ℝ =
      cylPartialZ (cylRadialComp u) r θ z := by
  rw [radialUnit_def, inner_vecDeriv_z_unit hu, cylPartialZ_cylRadialComp hu]
  ring

private lemma inner_vecDeriv_r_swirlUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun ρ ↦ u (cylPoint ρ θ z)) r, swirlUnit θ⟫_ℝ =
      cylPartialR (cylSwirlComp u) r θ z := by
  rw [swirlUnit_def, inner_vecDeriv_r_unit hu, cylPartialR_cylSwirlComp hu]
  ring

private lemma inner_vecDeriv_theta_swirlUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, swirlUnit θ⟫_ℝ =
      cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z := by
  rw [swirlUnit_def, inner_vecDeriv_theta_unit hu, cylPartialTheta_cylSwirlComp hu]
  ring

private lemma inner_vecDeriv_z_swirlUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun ζ ↦ u (cylPoint r θ ζ)) z, swirlUnit θ⟫_ℝ =
      cylPartialZ (cylSwirlComp u) r θ z := by
  rw [swirlUnit_def, inner_vecDeriv_z_unit hu, cylPartialZ_cylSwirlComp hu]
  ring

private lemma inner_vecDeriv_r_axialUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun ρ ↦ u (cylPoint ρ θ z)) r, axialUnit⟫_ℝ =
      cylPartialR (cylAxialComp u) r θ z := by
  rw [axialUnit_def, inner_vecDeriv_r_unit hu]
  simp only [cylPartialR, cylAxialComp_def]
  ring

private lemma inner_vecDeriv_theta_axialUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun φ ↦ u (cylPoint r φ z)) θ, axialUnit⟫_ℝ =
      cylPartialTheta (cylAxialComp u) r θ z := by
  rw [axialUnit_def, inner_vecDeriv_theta_unit hu]
  simp only [cylPartialTheta, cylAxialComp_def]
  ring

private lemma inner_vecDeriv_z_axialUnit
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    ⟪deriv (fun ζ ↦ u (cylPoint r θ ζ)) z, axialUnit⟫_ℝ =
      cylPartialZ (cylAxialComp u) r θ z := by
  rw [axialUnit_def, inner_vecDeriv_z_unit hu]
  simp only [cylPartialZ, cylAxialComp_def]
  ring

/-- Expansion of `|∇u|²` in terms of the nine cylindrical velocity gradient components. -/
theorem gradNormSq3_eq_cyl_components
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    gradNormSq3 u (cylPoint r θ z) =
      cylPartialR (cylRadialComp u) r θ z ^ 2 +
      (r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z)) ^ 2 +
      cylPartialZ (cylRadialComp u) r θ z ^ 2 +
      cylPartialR (cylSwirlComp u) r θ z ^ 2 +
      (r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)) ^ 2 +
      cylPartialZ (cylSwirlComp u) r θ z ^ 2 +
      cylPartialR (cylAxialComp u) r θ z ^ 2 +
      (r⁻¹ * cylPartialTheta (cylAxialComp u) r θ z) ^ 2 +
      cylPartialZ (cylAxialComp u) r θ z ^ 2 := by
  rw [gradNormSq3_at_cylPoint hr θ z (contDiff_diff hu _),
    norm_sq_eq_cyl_inner _ θ, norm_sq_eq_cyl_inner _ θ, norm_sq_eq_cyl_inner _ θ,
    inner_vecDeriv_r_radialUnit hu, inner_vecDeriv_r_swirlUnit hu, inner_vecDeriv_r_axialUnit hu,
    inner_vecDeriv_theta_radialUnit hu, inner_vecDeriv_theta_swirlUnit hu,
    inner_vecDeriv_theta_axialUnit hu,
    inner_vecDeriv_z_radialUnit hu, inner_vecDeriv_z_swirlUnit hu, inner_vecDeriv_z_axialUnit hu]
  ring

/-- Pointwise bound `|∂_r u^r| ≤ |∇u|`. -/
theorem abs_cylPartialR_cylRadialComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |cylPartialR (cylRadialComp u) r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_r_radialUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_r hr θ z (contDiff_diff hu _) _ (norm_radialUnit θ))

/-- Pointwise bound `|∂_z u^r| ≤ |∇u|`. -/
theorem abs_cylPartialZ_cylRadialComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |cylPartialZ (cylRadialComp u) r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_z_radialUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_z hr θ z (contDiff_diff hu _) _ (norm_radialUnit θ))

/-- Pointwise bound `|r⁻¹ (∂_θ u^r - u^θ)| ≤ |∇u|`. -/
theorem abs_inv_mul_cylPartialTheta_sub_swirl_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z)| ≤
      Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_theta_radialUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_theta hr θ z (contDiff_diff hu _) _ (norm_radialUnit θ))

/-- Pointwise bound `|∂_r u^θ| ≤ |∇u|`. -/
theorem abs_cylPartialR_cylSwirlComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |cylPartialR (cylSwirlComp u) r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_r_swirlUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_r hr θ z (contDiff_diff hu _) _ (norm_swirlUnit θ))

/-- Pointwise bound `|∂_z u^θ| ≤ |∇u|`. -/
theorem abs_cylPartialZ_cylSwirlComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |cylPartialZ (cylSwirlComp u) r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_z_swirlUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_z hr θ z (contDiff_diff hu _) _ (norm_swirlUnit θ))

/-- Pointwise bound `|r⁻¹ (∂_θ u^θ + u^r)| ≤ |∇u|`. -/
theorem abs_inv_mul_cylPartialTheta_add_radial_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)| ≤
      Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_theta_swirlUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_theta hr θ z (contDiff_diff hu _) _ (norm_swirlUnit θ))

/-- Pointwise bound `|∂_r u^z| ≤ |∇u|`. -/
theorem abs_cylPartialR_cylAxialComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |cylPartialR (cylAxialComp u) r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_r_axialUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_r hr θ z (contDiff_diff hu _) _ norm_axialUnit)

/-- Pointwise bound `|r⁻¹ ∂_θ u^z| ≤ |∇u|`. -/
theorem abs_inv_mul_cylPartialTheta_cylAxialComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |r⁻¹ * cylPartialTheta (cylAxialComp u) r θ z| ≤
      Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_theta_axialUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_theta hr θ z (contDiff_diff hu _) _ norm_axialUnit)

/-- Pointwise bound `|∂_z u^z| ≤ |∇u|`. -/
theorem abs_cylPartialZ_cylAxialComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    |cylPartialZ (cylAxialComp u) r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  rw [← inner_vecDeriv_z_axialUnit hu]
  exact abs_le_sqrt_of_sq_le
    (sq_le_gradNormSq3_of_inner_z hr θ z (contDiff_diff hu _) _ norm_axialUnit)

end CylindricalGradientBounds

section AxisymmetricRigidity

/-- Any smooth vector field on `ℝ³` with `|∇u|² = 0` everywhere is constant. -/
theorem const_field_of_gradNormSq3_eq_zero
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hgrad : ∀ x, gradNormSq3 u x = 0) :
    ∃ c : EuclideanSpace ℝ (Fin 3), ∀ x, u x = c := by
  refine ⟨u 0, fun x ↦ ?_⟩
  exact is_const_of_fderiv_eq_zero (contDiff_diff hu)
    (fun y ↦ fderiv_eq_zero_of_gradNormSq3_eq_zero (hgrad y)) x 0

/-- A smooth gradient-free vector field whose swirl component `u^θ` is axisymmetric has the
purely axial constant form `(0, 0, c)`. -/
theorem const_field_axial_of_axisymmetric_swirl
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hgrad : ∀ x, gradNormSq3 u x = 0)
    (hax : IsAxisymmetricCylComp (cylSwirlComp u)) :
    ∃ c : ℝ, ∀ x, u x = vec3 0 0 c := by
  obtain ⟨v, hv⟩ := const_field_of_gradNormSq3_eq_zero hu hgrad
  have hpi := hax 1 zero_lt_one 0 Real.pi 0
  have hpi2 := hax 1 zero_lt_one 0 (Real.pi / 2) 0
  simp only [cylSwirlComp_def, hv, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi hpi2
  have hv1 : v 1 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  refine ⟨v 2, fun x ↦ ?_⟩
  rw [hv x, ← vec3_eta v]
  simp [hv0, hv1]

/-- A smooth gradient-free vector field whose radial component `u^r` is axisymmetric has the
purely axial constant form `(0, 0, c)`. -/
theorem const_field_axial_of_axisymmetric_radial
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hgrad : ∀ x, gradNormSq3 u x = 0)
    (hax : IsAxisymmetricCylComp (cylRadialComp u)) :
    ∃ c : ℝ, ∀ x, u x = vec3 0 0 c := by
  obtain ⟨v, hv⟩ := const_field_of_gradNormSq3_eq_zero hu hgrad
  have hpi := hax 1 zero_lt_one 0 Real.pi 0
  have hpi2 := hax 1 zero_lt_one 0 (Real.pi / 2) 0
  simp only [cylRadialComp_def, hv, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi hpi2
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  refine ⟨v 2, fun x ↦ ?_⟩
  rw [hv x, ← vec3_eta v]
  simp [hv0, hv1]

end AxisymmetricRigidity

end Papers.arxiv_2212_05809

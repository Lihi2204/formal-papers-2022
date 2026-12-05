/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E Hampton, James D Meiss,
   "Visualizing Attractors of the Three-Dimensional Generalized H\'{e}non Map", arXiv:2206.07855
   (v1), https://arxiv.org/abs/2206.07855, DOI: https://doi.org/10.1063/5.0103436. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Analysis.ODE.RouthHurwitz

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Core Definitions for the 3D Generalized Hénon Map

This module defines the three-dimensional generalized quadratic diffeomorphism `L(x, y, z)`, its
inverse (for `δ ≠ 0`), its Jacobian matrix `DL(x, y, z)` and Fréchet derivative, the affine
conjugacy normalizing `a + b + c = 1` and `τ = 0`, the fixed-point coordinates `x_±`, `x_SN`,
`α_SN`, the bounding-cube radius `κ`, and the `(SC)` / `(MC)` study parameters.

## Main declarations

* `Papers.arxiv_2206_07855.q3dQuad`, `Papers.arxiv_2206_07855.q3dMap`,
  `Papers.arxiv_2206_07855.q3dInv`, `Papers.arxiv_2206_07855.q3dEquiv`.
* `Papers.arxiv_2206_07855.q3dJacobian`, `Papers.arxiv_2206_07855.hasFDerivAt_q3dMap`,
  `Papers.arxiv_2206_07855.jacobianMatrix_q3dMap`,
  `Papers.arxiv_2206_07855.trace_q3dJacobian`,
  `Papers.arxiv_2206_07855.principalMinorSum_two_q3dJacobian`,
  `Papers.arxiv_2206_07855.det_q3dJacobian`,
  `Papers.arxiv_2206_07855.continuous_q3dJacobian`.
* `Papers.arxiv_2206_07855.IsNormalizedParam`,
  `Papers.arxiv_2206_07855.diagAffineMap`, `Papers.arxiv_2206_07855.diagAffineEquiv`,
  `Papers.arxiv_2206_07855.exists_affine_conjugate_normalized`.
* `Papers.arxiv_2206_07855.henon3dMap`, `Papers.arxiv_2206_07855.scDelta`,
  `Papers.arxiv_2206_07855.mcDelta`, `Papers.arxiv_2206_07855.IsSCParams`,
  `Papers.arxiv_2206_07855.IsMCParams`.
* `Papers.arxiv_2206_07855.alphaSN`, `Papers.arxiv_2206_07855.xSN`,
  `Papers.arxiv_2206_07855.xPlus`, `Papers.arxiv_2206_07855.xMinus`,
  `Papers.arxiv_2206_07855.fixedPtVec`, `Papers.arxiv_2206_07855.kappa`.

## Source correspondence

* Section 1 (`3DBif.tex:273-318`): `\bsplit{Q3DMap}`, `\beq{ParamSpace}`,
  `(SC)`, `(MC)`.
* Section 3 (`3DBif.tex:497-538`): `\bsplit{FixedPoints}`, `DL(x, y, z)`.
* Section 4 (`3DBif.tex:628-633`): `\beq{kappa}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07855

open Matrix
open scoped Matrix

/-- Quadratic polynomial `G(x, y) = α + τ x - σ y + a x^2 + b x y + c y^2`. -/
def q3dQuad (α τ σ a b c x y : ℝ) : ℝ :=
  α + τ * x - σ * y + a * x ^ 2 + b * x * y + c * y ^ 2

/-- Definitional equation for `q3dQuad`. -/
theorem q3dQuad_def (α τ σ a b c x y : ℝ) :
    q3dQuad α τ σ a b c x y = α + τ * x - σ * y + a * x ^ 2 + b * x * y + c * y ^ 2 := by
  rw [q3dQuad]

/-- Simplification of `q3dQuad` applied to coordinates `(x, y)`. -/
@[simp, grind =]
theorem q3dQuad_apply (α τ σ a b c x y : ℝ) :
    q3dQuad α τ σ a b c x y = α + τ * x - σ * y + a * x ^ 2 + b * x * y + c * y ^ 2 := by
  rw [q3dQuad]

/-- The 3D generalized quadratic Hénon map `L(x, y, z) = (δ z + G(x, y), x, y)` on
`Fin 3 → ℝ`. -/
def q3dMap (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![δ * ξ 2 + q3dQuad α τ σ a b c (ξ 0) (ξ 1), ξ 0, ξ 1]

/-- Definitional equation for `q3dMap`. -/
theorem q3dMap_def (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dMap δ α τ σ a b c ξ = ![δ * ξ 2 + q3dQuad α τ σ a b c (ξ 0) (ξ 1), ξ 0, ξ 1] := by
  rw [q3dMap]

/-- First coordinate of `q3dMap`. -/
@[simp]
theorem q3dMap_zero (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dMap δ α τ σ a b c ξ 0 = δ * ξ 2 + q3dQuad α τ σ a b c (ξ 0) (ξ 1) := by
  rw [q3dMap]; simp

/-- Second coordinate of `q3dMap`. -/
@[simp]
theorem q3dMap_one (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dMap δ α τ σ a b c ξ 1 = ξ 0 := by
  rw [q3dMap]; simp

/-- Third coordinate of `q3dMap`. -/
@[simp]
theorem q3dMap_two (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dMap δ α τ σ a b c ξ 2 = ξ 1 := by
  rw [q3dMap]; simp

/-- Inverse map `L⁻¹(u, v, w) = (v, w, δ⁻¹ (u - G(v, w)))` for `δ ≠ 0`. -/
noncomputable def q3dInv (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ξ 1, ξ 2, δ⁻¹ * (ξ 0 - q3dQuad α τ σ a b c (ξ 1) (ξ 2))]

/-- Definitional equation for `q3dInv`. -/
theorem q3dInv_def (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dInv δ α τ σ a b c ξ = ![ξ 1, ξ 2, δ⁻¹ * (ξ 0 - q3dQuad α τ σ a b c (ξ 1) (ξ 2))] := by
  rw [q3dInv]

/-- First coordinate of `q3dInv`. -/
@[simp]
theorem q3dInv_zero (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dInv δ α τ σ a b c ξ 0 = ξ 1 := by
  rw [q3dInv]; simp

/-- Second coordinate of `q3dInv`. -/
@[simp]
theorem q3dInv_one (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dInv δ α τ σ a b c ξ 1 = ξ 2 := by
  rw [q3dInv]; simp

/-- Third coordinate of `q3dInv`. -/
@[simp]
theorem q3dInv_two (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dInv δ α τ σ a b c ξ 2 = δ⁻¹ * (ξ 0 - q3dQuad α τ σ a b c (ξ 1) (ξ 2)) := by
  rw [q3dInv]; simp

/-- Left inverse property `L⁻¹(L(ξ)) = ξ` whenever `δ ≠ 0`. -/
theorem q3dInv_q3dMap {δ : ℝ} (hδ : δ ≠ 0) (α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dInv δ α τ σ a b c (q3dMap δ α τ σ a b c ξ) = ξ := by
  ext i; fin_cases i
  · simp
  · simp
  · simp [inv_mul_cancel_left₀ hδ]

/-- Right inverse property `L(L⁻¹(ξ)) = ξ` whenever `δ ≠ 0`. -/
theorem q3dMap_q3dInv {δ : ℝ} (hδ : δ ≠ 0) (α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dMap δ α τ σ a b c (q3dInv δ α τ σ a b c ξ) = ξ := by
  ext i; fin_cases i
  · simp [mul_inv_cancel_left₀ hδ]
  · simp
  · simp

/-- Bundled equivalence on `Fin 3 → ℝ` induced by `q3dMap` when `δ ≠ 0`. -/
noncomputable def q3dEquiv {δ : ℝ} (hδ : δ ≠ 0) (α τ σ a b c : ℝ) :
    (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) where
  toFun := q3dMap δ α τ σ a b c
  invFun := q3dInv δ α τ σ a b c
  left_inv := q3dInv_q3dMap hδ α τ σ a b c
  right_inv := q3dMap_q3dInv hδ α τ σ a b c

/-- Evaluation of `q3dEquiv`. -/
@[simp]
theorem q3dEquiv_apply {δ : ℝ} (hδ : δ ≠ 0) (α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dEquiv hδ α τ σ a b c ξ = q3dMap δ α τ σ a b c ξ := by
  rw [q3dEquiv]; rfl

/-- Inverse evaluation of `q3dEquiv`. -/
@[simp]
theorem q3dEquiv_symm_apply {δ : ℝ} (hδ : δ ≠ 0) (α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    (q3dEquiv hδ α τ σ a b c).symm ξ = q3dInv δ α τ σ a b c ξ := by
  rw [q3dEquiv]; rfl

/-- Coordinate Jacobian matrix `DL(x, y, z)` of `q3dMap` at `ξ = (x, y, z)`. -/
def q3dJacobian (δ τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![τ + 2 * a * ξ 0 + b * ξ 1, -σ + b * ξ 0 + 2 * c * ξ 1, δ],
    ![1, 0, 0], ![0, 1, 0]]

/-- Definitional equation for `q3dJacobian`. -/
theorem q3dJacobian_def (δ τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    q3dJacobian δ τ σ a b c ξ =
      Matrix.of ![![τ + 2 * a * ξ 0 + b * ξ 1, -σ + b * ξ 0 + 2 * c * ξ 1, δ],
        ![1, 0, 0], ![0, 1, 0]] := by
  rw [q3dJacobian]

/-- Entry evaluation of `q3dJacobian`. -/
@[simp]
theorem q3dJacobian_apply (δ τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) (i j : Fin 3) :
    q3dJacobian δ τ σ a b c ξ i j =
      ![![τ + 2 * a * ξ 0 + b * ξ 1, -σ + b * ξ 0 + 2 * c * ξ 1, δ],
        ![1, 0, 0], ![0, 1, 0]] i j := by
  rw [q3dJacobian, Matrix.of_apply]

/-- Trace of `q3dJacobian δ τ σ a b c ξ`. -/
theorem trace_q3dJacobian (δ τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    (q3dJacobian δ τ σ a b c ξ).trace = τ + 2 * a * ξ 0 + b * ξ 1 := by
  rw [Matrix.trace_fin_three]; simp

/-- Second trace (order-`2` principal minor sum) of `q3dJacobian δ τ σ a b c ξ`. -/
theorem principalMinorSum_two_q3dJacobian (δ τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    (q3dJacobian δ τ σ a b c ξ).principalMinorSum 2 = σ - b * ξ 0 - 2 * c * ξ 1 := by
  rw [Matrix.principalMinorSum_two_fin_three]; simp; ring

/-- Determinant of `q3dJacobian δ τ σ a b c ξ` equals `δ`. -/
theorem det_q3dJacobian (δ τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    (q3dJacobian δ τ σ a b c ξ).det = δ := by
  rw [Matrix.det_fin_three]; simp

/-- Continuity of `ξ ↦ q3dJacobian δ τ σ a b c ξ`. -/
theorem continuous_q3dJacobian (δ τ σ a b c : ℝ) :
    Continuous (q3dJacobian δ τ σ a b c) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [q3dJacobian_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val] <;>
    fun_prop

/-- Explicit Fréchet derivative of `q3dMap` at every `ξ : Fin 3 → ℝ`. -/
theorem hasFDerivAt_q3dMap (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    HasFDerivAt (q3dMap δ α τ σ a b c)
      (Matrix.toLin' (q3dJacobian δ τ σ a b c ξ)).toContinuousLinearMap ξ := by
  let p₀ : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun j ↦ ContinuousLinearMap.proj j
  have hp0 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 0) (p₀ 0) ξ := (p₀ 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 1) (p₀ 1) ξ := (p₀ 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 2) (p₀ 2) ξ := (p₀ 2).hasFDerivAt
  have hsq0 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 0 ^ 2) ((ξ 0) • p₀ 0 + (ξ 0) • p₀ 0) ξ := by
    simpa [pow_two] using hp0.fun_mul hp0
  have hmul01 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 0 * u 1)
      ((ξ 0) • p₀ 1 + (ξ 1) • p₀ 0) ξ :=
    hp0.fun_mul hp1
  have hsq1 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 1 ^ 2) ((ξ 1) • p₀ 1 + (ξ 1) • p₀ 1) ξ := by
    simpa [pow_two] using hp1.fun_mul hp1
  let row0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    δ • p₀ 2 + (0 + τ • p₀ 0 - σ • p₀ 1 + a • ((ξ 0) • p₀ 0 + (ξ 0) • p₀ 0) +
      b • ((ξ 0) • p₀ 1 + (ξ 1) • p₀ 0) + c • ((ξ 1) • p₀ 1 + (ξ 1) • p₀ 1))
  have hG : HasFDerivAt (fun u : Fin 3 → ℝ ↦ q3dMap δ α τ σ a b c u 0) row0 ξ := by
    have hfun : (fun u : Fin 3 → ℝ ↦ q3dMap δ α τ σ a b c u 0) =
        (fun u : Fin 3 → ℝ ↦ δ * u 2 + (α + τ * u 0 - σ * u 1 + a * u 0 ^ 2 +
          b * (u 0 * u 1) + c * u 1 ^ 2)) := by
      ext u; simp [mul_assoc]
    rw [hfun]
    exact (hp2.const_mul δ).add ((((((hasFDerivAt_const α ξ).add (hp0.const_mul τ)).sub
      (hp1.const_mul σ)).add (hsq0.const_mul a)).add (hmul01.const_mul b)).add
        (hsq1.const_mul c))
  have hpi : HasFDerivAt (fun u : Fin 3 → ℝ ↦ fun i ↦ q3dMap δ α τ σ a b c u i)
      (ContinuousLinearMap.pi ![row0, p₀ 0, p₀ 1]) ξ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hG
    · exact hp0
    · exact hp1
  refine hpi.congr_fderiv ?_
  ext v i
  fin_cases i
  · simp [row0, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p₀]
    ring
  · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p₀]
  · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p₀]

/-- `q3dMap δ α τ σ a b c` is differentiable at every point `ξ : Fin 3 → ℝ`. -/
theorem differentiableAt_q3dMap (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    DifferentiableAt ℝ (q3dMap δ α τ σ a b c) ξ :=
  (hasFDerivAt_q3dMap δ α τ σ a b c ξ).differentiableAt

/-- `q3dMap δ α τ σ a b c` is everywhere differentiable on `Fin 3 → ℝ`. -/
theorem differentiable_q3dMap (δ α τ σ a b c : ℝ) :
    Differentiable ℝ (q3dMap δ α τ σ a b c) :=
  differentiableAt_q3dMap δ α τ σ a b c

/-- Coordinate Jacobian `Dynamics.jacobianMatrix` of `q3dMap` equals `q3dJacobian`. -/
theorem jacobianMatrix_q3dMap (δ α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) :
    Dynamics.jacobianMatrix (q3dMap δ α τ σ a b c) ξ = q3dJacobian δ τ σ a b c ξ :=
  Dynamics.jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_q3dMap δ α τ σ a b c ξ)

/-- Normalized parameter convention `a + b + c = 1` and `τ = 0`. -/
def IsNormalizedParam (τ a b c : ℝ) : Prop :=
  a + b + c = 1 ∧ τ = 0

/-- Definitional equation for `IsNormalizedParam`. -/
theorem isNormalizedParam_def (τ a b c : ℝ) :
    IsNormalizedParam τ a b c = (a + b + c = 1 ∧ τ = 0) := by
  rw [IsNormalizedParam]

/-- Equivalence characterizing `IsNormalizedParam`. -/
@[simp]
theorem isNormalizedParam_iff (τ a b c : ℝ) :
    IsNormalizedParam τ a b c ↔ a + b + c = 1 ∧ τ = 0 := by
  rw [IsNormalizedParam]

/-- Diagonal affine coordinate map `ξ ↦ (s * ξ₀ + t, s * ξ₁ + t, s * ξ₂ + t)`. -/
def diagAffineMap (s t : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ s * ξ i + t

/-- Evaluation of `diagAffineMap`. -/
@[simp]
theorem diagAffineMap_apply (s t : ℝ) (ξ : Fin 3 → ℝ) (i : Fin 3) :
    diagAffineMap s t ξ i = s * ξ i + t := by
  rw [diagAffineMap]

/-- Bundled diagonal affine equivalence `ξ ↦ s • ξ + const t` for `s ≠ 0`. -/
noncomputable def diagAffineEquiv {s : ℝ} (hs : s ≠ 0) (t : ℝ) : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) where
  toFun := diagAffineMap s t
  invFun := diagAffineMap s⁻¹ (-t / s)
  left_inv ξ := by
    ext i; simp; field_simp [hs]; ring
  right_inv ξ := by
    ext i; simp; field_simp [hs]; ring

/-- Evaluation of `diagAffineEquiv`. -/
@[simp]
theorem diagAffineEquiv_apply {s : ℝ} (hs : s ≠ 0) (t : ℝ) (ξ : Fin 3 → ℝ) :
    diagAffineEquiv hs t ξ = diagAffineMap s t ξ := by
  rw [diagAffineEquiv]; rfl

/-- Inverse evaluation of `diagAffineEquiv`. -/
@[simp]
theorem diagAffineEquiv_symm_apply {s : ℝ} (hs : s ≠ 0) (t : ℝ) (ξ : Fin 3 → ℝ) :
    (diagAffineEquiv hs t).symm ξ = diagAffineMap s⁻¹ (-t / s) ξ := by
  rw [diagAffineEquiv]; rfl

/-- **Affine normalization of `q3dMap`**: whenever `a + b + c ≠ 0` and `2 * a + b ≠ 0`, a
diagonal affine conjugacy puts `q3dMap δ α τ σ a b c` into normalized parameter form
`a' + b' + c' = 1` and `τ' = 0` with identical determinant `δ`. -/
theorem exists_affine_conjugate_normalized (δ α τ σ a b c : ℝ)
    (hs : a + b + c ≠ 0) (hlin : 2 * a + b ≠ 0) :
    ∃ (s t α' σ' a' b' c' : ℝ) (hsn : s ≠ 0),
      IsNormalizedParam 0 a' b' c' ∧
      ∀ ξ : Fin 3 → ℝ,
        diagAffineEquiv hsn t (q3dMap δ α τ σ a b c ((diagAffineEquiv hsn t).symm ξ)) =
          q3dMap δ α' 0 σ' a' b' c' ξ := by
  let s : ℝ := a + b + c
  have hs' : s ≠ 0 := hs
  let t : ℝ := τ * s / (2 * a + b)
  let a' : ℝ := a / s
  let b' : ℝ := b / s
  let c' : ℝ := c / s
  let σ' : ℝ := σ + (b + 2 * c) * t / s
  let α' : ℝ := s * α + (1 - δ - τ + σ) * t + s * t ^ 2 / s
  have ht_eq : τ - (2 * a + b) * t / s = 0 := by
    dsimp [t]; field_simp [hs', hlin]; ring
  refine ⟨s, t, α', σ', a', b', c', hs', ?_, fun ξ ↦ ?_⟩
  · rw [isNormalizedParam_iff]
    refine ⟨?_, rfl⟩
    dsimp [a', b', c', s]
    field_simp [hs']
  · ext i
    fin_cases i
    · change diagAffineEquiv hs' t (q3dMap δ α τ σ a b c ((diagAffineEquiv hs' t).symm ξ)) 0 =
        q3dMap δ α' 0 σ' a' b' c' ξ 0
      simp only [diagAffineEquiv_apply, diagAffineEquiv_symm_apply, diagAffineMap_apply,
        q3dMap_zero, q3dQuad_apply]
      have hid :
          s * (δ * (s⁻¹ * ξ 2 + -t / s) +
            (α + τ * (s⁻¹ * ξ 0 + -t / s) - σ * (s⁻¹ * ξ 1 + -t / s) +
              a * (s⁻¹ * ξ 0 + -t / s) ^ 2 + b * (s⁻¹ * ξ 0 + -t / s) * (s⁻¹ * ξ 1 + -t / s) +
              c * (s⁻¹ * ξ 1 + -t / s) ^ 2)) + t =
            δ * ξ 2 + (α' + (τ - (2 * a + b) * t / s) * ξ 0 - σ' * ξ 1 +
              a' * ξ 0 ^ 2 + b' * ξ 0 * ξ 1 + c' * ξ 1 ^ 2) := by
        dsimp [a', b', c', σ', α']
        field_simp [hs']
        dsimp [s]
        ring
      rw [hid, ht_eq]
    · change diagAffineEquiv hs' t (q3dMap δ α τ σ a b c ((diagAffineEquiv hs' t).symm ξ)) 1 =
        q3dMap δ α' 0 σ' a' b' c' ξ 1
      simp; field_simp [hs']; ring
    · change diagAffineEquiv hs' t (q3dMap δ α τ σ a b c ((diagAffineEquiv hs' t).symm ξ)) 2 =
        q3dMap δ α' 0 σ' a' b' c' ξ 2
      simp; field_simp [hs']; ring

/-- The classical 3D Hénon map: `q3dMap δ α 0 σ 1 0 0`. -/
def henon3dMap (δ α σ : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  q3dMap δ α 0 σ 1 0 0

/-- Definitional equation for `henon3dMap`. -/
theorem henon3dMap_def (δ α σ : ℝ) :
    henon3dMap δ α σ = q3dMap δ α 0 σ 1 0 0 := by
  rw [henon3dMap]

/-- Component evaluation of `henon3dMap`. -/
@[simp]
theorem henon3dMap_apply (δ α σ : ℝ) (ξ : Fin 3 → ℝ) :
    henon3dMap δ α σ ξ = ![δ * ξ 2 + α - σ * ξ 1 + ξ 0 ^ 2, ξ 0, ξ 1] := by
  rw [henon3dMap]
  ext i; fin_cases i <;> simp; ring

/-- Strongly contracting `(SC)` Jacobian parameter `δ = 0.05`. -/
noncomputable def scDelta : ℝ := 0.05

/-- Moderately contracting `(MC)` Jacobian parameter `δ = 0.7`. -/
noncomputable def mcDelta : ℝ := 0.7

/-- Predicate identifying the `(SC)` parameter regime `(a, c, δ) = (1, 0, 0.05)`. -/
def IsSCParams (a c δ : ℝ) : Prop :=
  a = 1 ∧ c = 0 ∧ δ = scDelta

/-- Definitional equation for `IsSCParams`. -/
theorem isSCParams_def (a c δ : ℝ) :
    IsSCParams a c δ = (a = 1 ∧ c = 0 ∧ δ = scDelta) := by
  rw [IsSCParams]

/-- Equivalence characterizing `IsSCParams`. -/
@[simp]
theorem isSCParams_iff (a c δ : ℝ) :
    IsSCParams a c δ ↔ a = 1 ∧ c = 0 ∧ δ = scDelta := by
  rw [IsSCParams]

/-- Predicate identifying the `(MC)` parameter regime `(a, c, δ) = (1, 0, 0.7)`. -/
def IsMCParams (a c δ : ℝ) : Prop :=
  a = 1 ∧ c = 0 ∧ δ = mcDelta

/-- Definitional equation for `IsMCParams`. -/
theorem isMCParams_def (a c δ : ℝ) :
    IsMCParams a c δ = (a = 1 ∧ c = 0 ∧ δ = mcDelta) := by
  rw [IsMCParams]

/-- Equivalence characterizing `IsMCParams`. -/
@[simp]
theorem isMCParams_iff (a c δ : ℝ) :
    IsMCParams a c δ ↔ a = 1 ∧ c = 0 ∧ δ = mcDelta := by
  rw [IsMCParams]

/-- Saddle–node critical parameter `α_SN = (σ - δ + 1)^2 / 4`. -/
noncomputable def alphaSN (δ σ : ℝ) : ℝ :=
  (σ - δ + 1) ^ 2 / 4

/-- Definitional equation for `alphaSN`. -/
theorem alphaSN_def (δ σ : ℝ) :
    alphaSN δ σ = (σ - δ + 1) ^ 2 / 4 := by
  rw [alphaSN]

/-- Saddle–node fixed-point coordinate `x_SN = (σ - δ + 1) / 2`. -/
noncomputable def xSN (δ σ : ℝ) : ℝ :=
  (σ - δ + 1) / 2

/-- Definitional equation for `xSN`. -/
theorem xSN_def (δ σ : ℝ) :
    xSN δ σ = (σ - δ + 1) / 2 := by
  rw [xSN]

/-- Fixed-point coordinate `x_+ = x_SN + √(α_SN - α)`. -/
noncomputable def xPlus (δ α σ : ℝ) : ℝ :=
  xSN δ σ + Real.sqrt (alphaSN δ σ - α)

/-- Definitional equation for `xPlus`. -/
theorem xPlus_def (δ α σ : ℝ) :
    xPlus δ α σ = xSN δ σ + Real.sqrt (alphaSN δ σ - α) := by
  rw [xPlus]

/-- Fixed-point coordinate `x_- = x_SN - √(α_SN - α)`. -/
noncomputable def xMinus (δ α σ : ℝ) : ℝ :=
  xSN δ σ - Real.sqrt (alphaSN δ σ - α)

/-- Definitional equation for `xMinus`. -/
theorem xMinus_def (δ α σ : ℝ) :
    xMinus δ α σ = xSN δ σ - Real.sqrt (alphaSN δ σ - α) := by
  rw [xMinus]

/-- Diagonal fixed-point vector `(x, x, x)` in `Fin 3 → ℝ`. -/
def fixedPtVec (x : ℝ) : Fin 3 → ℝ :=
  ![x, x, x]

/-- Definitional equation for `fixedPtVec`. -/
theorem fixedPtVec_def (x : ℝ) :
    fixedPtVec x = ![x, x, x] := by
  rw [fixedPtVec]

/-- Coordinate evaluation of `fixedPtVec`. -/
@[simp]
theorem fixedPtVec_apply (x : ℝ) (i : Fin 3) :
    fixedPtVec x i = x := by
  rw [fixedPtVec]; fin_cases i <;> rfl

/-- Bounding-cube half-width `κ = (|σ| + δ + 1 + √((|σ| + δ + 1)^2 + 4 |α|)) / 2`. -/
noncomputable def kappa (δ α σ : ℝ) : ℝ :=
  (|σ| + δ + 1 + Real.sqrt ((|σ| + δ + 1) ^ 2 + 4 * |α|)) / 2

/-- Definitional equation for `kappa`. -/
theorem kappa_def (δ α σ : ℝ) :
    kappa δ α σ = (|σ| + δ + 1 + Real.sqrt ((|σ| + δ + 1) ^ 2 + 4 * |α|)) / 2 := by
  rw [kappa]

end Papers.arxiv_2206_07855

end

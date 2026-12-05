module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Karjoun, A. Beljadid, "A numerical model
   preserving nontrivial steady-state solutions for predicting waves run-up on coastal areas",
   arXiv:2210.01499 (v1), https://arxiv.org/abs/2210.01499. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Governing Equations of the Two-Dimensional Shallow Water System

This module formalizes the two-dimensional Saint-Venant (shallow water) system with variable
bottom topography and Manning bed friction, together with its conservative formulation,
primitive-to-conservative equivalence, Fréchet flux Jacobians, characteristic polynomial and
explicit eigenvectors, and continuous steady-state solutions (both lake-at-rest and nontrivial
sloping-bed steady states).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2210_01499

open scoped Matrix

public section

/-! ### Manning Bed Roughness Coefficient -/

/-- The Manning bed roughness coefficient `C_f = g * n_f ^ 2 / h ^ (1 / 3)`. -/
noncomputable def manningCoeff (g n_f h : ℝ) : ℝ :=
  g * n_f ^ 2 / h ^ ((1 : ℝ) / 3)

/-- Unfolding identity for `manningCoeff`. -/
theorem manningCoeff_def (g n_f h : ℝ) :
    manningCoeff g n_f h = g * n_f ^ 2 / h ^ ((1 : ℝ) / 3) := by rfl

/-- `manningCoeff` is strictly positive for positive gravity, nonzero roughness, and positive
water depth. -/
theorem manningCoeff_pos {g n_f h : ℝ} (hg : 0 < g) (hn : n_f ≠ 0) (hh : 0 < h) :
    0 < manningCoeff g n_f h := by
  rw [manningCoeff_def]
  exact div_pos (mul_pos hg (sq_pos_of_ne_zero hn)) (Real.rpow_pos_of_pos hh _)

/-- `manningCoeff` is nonnegative for nonnegative gravity and water depth. -/
theorem manningCoeff_nonneg {g n_f h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    0 ≤ manningCoeff g n_f h := by
  rw [manningCoeff_def]
  exact div_nonneg (mul_nonneg hg (sq_nonneg n_f)) (Real.rpow_nonneg hh _)

/-! ### Conservative Fluxes and Source Terms -/

/-- The `x`-direction conservative flux `F(U, B)` for state `U = ![w, q_x, q_y]` and bed `B`. -/
noncomputable def swFluxF (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  ![U 1, (U 1) ^ 2 / (U 0 - B) + (g / 2) * (U 0 - B) ^ 2, U 1 * U 2 / (U 0 - B)]

/-- Unfolding identity for `swFluxF`. -/
theorem swFluxF_def (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxF g U B =
      ![U 1, (U 1) ^ 2 / (U 0 - B) + (g / 2) * (U 0 - B) ^ 2, U 1 * U 2 / (U 0 - B)] := by
  rfl

/-- First component of `swFluxF`. -/
@[simp] theorem swFluxF_zero (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxF g U B 0 = U 1 := by rfl

/-- Second component of `swFluxF`. -/
@[simp] theorem swFluxF_one (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxF g U B 1 = (U 1) ^ 2 / (U 0 - B) + (g / 2) * (U 0 - B) ^ 2 := by rfl

/-- Third component of `swFluxF`. -/
@[simp] theorem swFluxF_two (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxF g U B 2 = U 1 * U 2 / (U 0 - B) := by rfl

/-- The `y`-direction conservative flux `G(U, B)` for state `U = ![w, q_x, q_y]` and bed `B`. -/
noncomputable def swFluxG (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  ![U 2, U 1 * U 2 / (U 0 - B), (U 2) ^ 2 / (U 0 - B) + (g / 2) * (U 0 - B) ^ 2]

/-- Unfolding identity for `swFluxG`. -/
theorem swFluxG_def (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxG g U B =
      ![U 2, U 1 * U 2 / (U 0 - B), (U 2) ^ 2 / (U 0 - B) + (g / 2) * (U 0 - B) ^ 2] := by
  rfl

/-- First component of `swFluxG`. -/
@[simp] theorem swFluxG_zero (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxG g U B 0 = U 2 := by rfl

/-- Second component of `swFluxG`. -/
@[simp] theorem swFluxG_one (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxG g U B 1 = U 1 * U 2 / (U 0 - B) := by rfl

/-- Third component of `swFluxG`. -/
@[simp] theorem swFluxG_two (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFluxG g U B 2 = (U 2) ^ 2 / (U 0 - B) + (g / 2) * (U 0 - B) ^ 2 := by rfl

/-- The bottom topography source vector `S(U, B, ∂_x B, ∂_y B)`. -/
noncomputable def swTopoSource (g : ℝ) (U : Fin 3 → ℝ) (B Bx By : ℝ) : Fin 3 → ℝ :=
  ![0, -g * (U 0 - B) * Bx, -g * (U 0 - B) * By]

/-- Unfolding identity for `swTopoSource`. -/
theorem swTopoSource_def (g : ℝ) (U : Fin 3 → ℝ) (B Bx By : ℝ) :
    swTopoSource g U B Bx By = ![0, -g * (U 0 - B) * Bx, -g * (U 0 - B) * By] := by rfl

/-- First component of `swTopoSource`. -/
@[simp] theorem swTopoSource_zero (g : ℝ) (U : Fin 3 → ℝ) (B Bx By : ℝ) :
    swTopoSource g U B Bx By 0 = 0 := by rfl

/-- Second component of `swTopoSource`. -/
@[simp] theorem swTopoSource_one (g : ℝ) (U : Fin 3 → ℝ) (B Bx By : ℝ) :
    swTopoSource g U B Bx By 1 = -g * (U 0 - B) * Bx := by rfl

/-- Third component of `swTopoSource`. -/
@[simp] theorem swTopoSource_two (g : ℝ) (U : Fin 3 → ℝ) (B Bx By : ℝ) :
    swTopoSource g U B Bx By 2 = -g * (U 0 - B) * By := by rfl

/-- The Manning bed friction source vector `M(U, B)` in conservative variables. -/
noncomputable def swFrictionSource (g n_f : ℝ) (U : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  ![0,
    -(g * n_f ^ 2 / (U 0 - B) ^ ((7 : ℝ) / 3)) * U 1 * Real.sqrt ((U 1) ^ 2 + (U 2) ^ 2),
    -(g * n_f ^ 2 / (U 0 - B) ^ ((7 : ℝ) / 3)) * U 2 * Real.sqrt ((U 1) ^ 2 + (U 2) ^ 2)]

/-- Unfolding identity for `swFrictionSource`. -/
theorem swFrictionSource_def (g n_f : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFrictionSource g n_f U B =
      ![0,
        -(g * n_f ^ 2 / (U 0 - B) ^ ((7 : ℝ) / 3)) * U 1 * Real.sqrt ((U 1) ^ 2 + (U 2) ^ 2),
        -(g * n_f ^ 2 / (U 0 - B) ^ ((7 : ℝ) / 3)) * U 2 *
          Real.sqrt ((U 1) ^ 2 + (U 2) ^ 2)] := by
  rfl

/-- First component of `swFrictionSource`. -/
@[simp] theorem swFrictionSource_zero (g n_f : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFrictionSource g n_f U B 0 = 0 := by rfl

/-- Second component of `swFrictionSource`. -/
@[simp] theorem swFrictionSource_one (g n_f : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFrictionSource g n_f U B 1 =
      -(g * n_f ^ 2 / (U 0 - B) ^ ((7 : ℝ) / 3)) * U 1 * Real.sqrt ((U 1) ^ 2 + (U 2) ^ 2) := by
  rfl

/-- Third component of `swFrictionSource`. -/
@[simp] theorem swFrictionSource_two (g n_f : ℝ) (U : Fin 3 → ℝ) (B : ℝ) :
    swFrictionSource g n_f U B 2 =
      -(g * n_f ^ 2 / (U 0 - B) ^ ((7 : ℝ) / 3)) * U 2 * Real.sqrt ((U 1) ^ 2 + (U 2) ^ 2) := by
  rfl

/-! ### Primitive-to-Conservative Equivalence -/

/-- Conservative-to-primitive equivalence for `swFluxF` when `U 0 - B ≠ 0`. -/
theorem swFluxF_eq_primitive (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) (hh : U 0 - B ≠ 0) :
    let h := U 0 - B
    let u := U 1 / h
    let v := U 2 / h
    swFluxF g U B = ![h * u, h * u ^ 2 + (g / 2) * h ^ 2, h * u * v] := by
  intro h u v
  ext i
  match i with
  | 0 => simp [h, u]; field_simp
  | 1 => simp [h, u]; field_simp
  | 2 => simp [h, u, v]; field_simp

/-- Conservative-to-primitive equivalence for `swFluxG` when `U 0 - B ≠ 0`. -/
theorem swFluxG_eq_primitive (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) (hh : U 0 - B ≠ 0) :
    let h := U 0 - B
    let u := U 1 / h
    let v := U 2 / h
    swFluxG g U B = ![h * v, h * u * v, h * v ^ 2 + (g / 2) * h ^ 2] := by
  intro h u v
  ext i
  match i with
  | 0 => simp [h, v]; field_simp
  | 1 => simp [h, u, v]; field_simp
  | 2 => simp [h, v]; field_simp

/-- Conservative-to-primitive equivalence for `swFrictionSource` when `0 < U 0 - B`. -/
theorem swFrictionSource_eq_primitive (g n_f : ℝ) (U : Fin 3 → ℝ) (B : ℝ) (hh : 0 < U 0 - B) :
    let h := U 0 - B
    let u := U 1 / h
    let v := U 2 / h
    swFrictionSource g n_f U B =
      ![0,
        -manningCoeff g n_f h * u * Real.sqrt (u ^ 2 + v ^ 2),
        -manningCoeff g n_f h * v * Real.sqrt (u ^ 2 + v ^ 2)] := by
  intro h u v
  have hh0 : h ≠ 0 := hh.ne'
  have hsqrt : Real.sqrt (u ^ 2 + v ^ 2) = Real.sqrt ((U 1) ^ 2 + (U 2) ^ 2) / h := by
    have hsq : u ^ 2 + v ^ 2 = ((U 1) ^ 2 + (U 2) ^ 2) / h ^ 2 := by
      simp only [u, v]; field_simp
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]
  have hrpow : (U 0 - B) ^ ((7 : ℝ) / 3) = h ^ ((1 : ℝ) / 3) * h ^ 2 := by
    have hadd : ((7 : ℝ) / 3) = (1 : ℝ) / 3 + (2 : ℕ) := by norm_num
    rw [hadd, Real.rpow_add hh, Real.rpow_natCast]
  have hpos13 : h ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  ext i
  match i with
  | 0 => simp
  | 1 =>
    simp only [swFrictionSource_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      manningCoeff_def, hsqrt, hrpow, u]
    field_simp
  | 2 =>
    simp only [swFrictionSource_two, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      manningCoeff_def, hsqrt, hrpow, v]
    field_simp

/-! ### Flux Jacobians, Fréchet Derivatives, and Eigenstructure -/

/-- The Jacobian matrix `∂F/∂U` of the `x`-direction shallow water flux. -/
noncomputable def swJacobianF (g h u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ![![0, 1, 0], ![g * h - u ^ 2, 2 * u, 0], ![-u * v, v, u]] i j

/-- Unfolding identity for `swJacobianF`. -/
theorem swJacobianF_def (g h u v : ℝ) :
    swJacobianF g h u v =
      Matrix.of fun i j ↦
        ![![0, 1, 0], ![g * h - u ^ 2, 2 * u, 0], ![-u * v, v, u]] i j := by rfl

/-- Entry evaluation lemma for `swJacobianF`. -/
@[simp] theorem swJacobianF_apply (g h u v : ℝ) (i j : Fin 3) :
    swJacobianF g h u v i j =
      ![![0, 1, 0], ![g * h - u ^ 2, 2 * u, 0], ![-u * v, v, u]] i j := by rfl

/-- The Jacobian matrix `∂G/∂U` of the `y`-direction shallow water flux. -/
noncomputable def swJacobianG (g h u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ![![0, 0, 1], ![-u * v, v, u], ![g * h - v ^ 2, 0, 2 * v]] i j

/-- Unfolding identity for `swJacobianG`. -/
theorem swJacobianG_def (g h u v : ℝ) :
    swJacobianG g h u v =
      Matrix.of fun i j ↦
        ![![0, 0, 1], ![-u * v, v, u], ![g * h - v ^ 2, 0, 2 * v]] i j := by rfl

/-- Entry evaluation lemma for `swJacobianG`. -/
@[simp] theorem swJacobianG_apply (g h u v : ℝ) (i j : Fin 3) :
    swJacobianG g h u v i j =
      ![![0, 0, 1], ![-u * v, v, u], ![g * h - v ^ 2, 0, 2 * v]] i j := by rfl

/-- The normal flux Jacobian `n_x • ∂F/∂U + n_y • ∂G/∂U` along direction `(n_x, n_y)`. -/
noncomputable def swNormalJacobian (g h u v nx ny : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  nx • swJacobianF g h u v + ny • swJacobianG g h u v

/-- Unfolding identity for `swNormalJacobian`. -/
theorem swNormalJacobian_def (g h u v nx ny : ℝ) :
    swNormalJacobian g h u v nx ny =
      nx • swJacobianF g h u v + ny • swJacobianG g h u v := by rfl

/-- Entry evaluation lemma for `swNormalJacobian`. -/
@[simp] theorem swNormalJacobian_apply (g h u v nx ny : ℝ) (i j : Fin 3) :
    swNormalJacobian g h u v nx ny i j =
      nx * swJacobianF g h u v i j + ny * swJacobianG g h u v i j := by rfl

private theorem hasFDerivAt_coord (i : Fin 3) (U : Fin 3 → ℝ) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ V i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt

private theorem hasFDerivAt_inv_depth (U : Fin 3 → ℝ) (B : ℝ) (hh : U 0 - B ≠ 0) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 0 - B)⁻¹)
      (-((U 0 - B) ^ 2)⁻¹ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) U :=
  (hasDerivAt_inv hh).comp_hasFDerivAt U ((hasFDerivAt_coord 0 U).sub_const B)

private theorem hasFDerivAt_congr_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f₁ f₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f₁ x) (heq : f₁ = f₂) : HasFDerivAt f f₂ x :=
  heq ▸ h

private theorem hasFDerivAt_quad_pres (g : ℝ) (i : Fin 3) (U : Fin 3 → ℝ) (B : ℝ)
    (hh : U 0 - B ≠ 0) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V i) ^ 2 / (V 0 - B) + (g / 2) * (V 0 - B) ^ 2)
      ((g * (U 0 - B) - (U i / (U 0 - B)) ^ 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        (2 * (U i / (U 0 - B))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) U := by
  have h1 := ((hasFDerivAt_coord i U).pow 2).mul (hasFDerivAt_inv_depth U B hh)
  have h2 := (((hasFDerivAt_coord 0 U).sub_const B).pow 2).const_mul (g / 2)
  have hfun : (fun V : Fin 3 → ℝ ↦ (V i) ^ 2 / (V 0 - B) + (g / 2) * (V 0 - B) ^ 2) =
      (fun V : Fin 3 → ℝ ↦ (V i) ^ 2 * (V 0 - B)⁻¹) +
      (fun V : Fin 3 → ℝ ↦ (g / 2) * (V 0 - B) ^ 2) := by
    ext V; simp [div_eq_mul_inv]
  rw [hfun]
  refine hasFDerivAt_congr_fderiv (h1.add h2) ?_
  ext V
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

private theorem hasFDerivAt_cross_flux (U : Fin 3 → ℝ) (B : ℝ) (hh : U 0 - B ≠ 0) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 * V 2 / (V 0 - B))
      ((-(U 1 / (U 0 - B)) * (U 2 / (U 0 - B))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        (U 2 / (U 0 - B)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        (U 1 / (U 0 - B)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) U := by
  have hprod := ((hasFDerivAt_coord 1 U).mul (hasFDerivAt_coord 2 U)).mul
    (hasFDerivAt_inv_depth U B hh)
  have hfun : (fun V : Fin 3 → ℝ ↦ V 1 * V 2 / (V 0 - B)) =
      (fun V : Fin 3 → ℝ ↦ V 1 * V 2) * (fun V : Fin 3 → ℝ ↦ (V 0 - B)⁻¹) := by
    ext V; simp [div_eq_mul_inv]
  rw [hfun]
  refine hasFDerivAt_congr_fderiv hprod ?_
  ext V
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply, smul_eq_mul]
  field_simp
  ring

/-- Fréchet derivative of `swFluxF` with respect to conservative state `U`. -/
theorem hasFDerivAt_swFluxF (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) (hh : U 0 - B ≠ 0) :
    HasFDerivAt (fun V ↦ swFluxF g V B)
      (swJacobianF g (U 0 - B) (U 1 / (U 0 - B))
        (U 2 / (U 0 - B))).mulVecLin.toContinuousLinearMap U := by
  rw [hasFDerivAt_pi']
  intro i
  match i with
  | 0 =>
    refine hasFDerivAt_congr_fderiv (by simpa [swFluxF_zero] using hasFDerivAt_coord 1 U) ?_
    ext V; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 1 =>
    refine hasFDerivAt_congr_fderiv
      (by simpa [swFluxF_one] using hasFDerivAt_quad_pres g 1 U B hh) ?_
    ext V; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 2 =>
    refine hasFDerivAt_congr_fderiv
      (by simpa [swFluxF_two] using hasFDerivAt_cross_flux U B hh) ?_
    ext V; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Fréchet derivative of `swFluxG` with respect to conservative state `U`. -/
theorem hasFDerivAt_swFluxG (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) (hh : U 0 - B ≠ 0) :
    HasFDerivAt (fun V ↦ swFluxG g V B)
      (swJacobianG g (U 0 - B) (U 1 / (U 0 - B))
        (U 2 / (U 0 - B))).mulVecLin.toContinuousLinearMap U := by
  rw [hasFDerivAt_pi']
  intro i
  match i with
  | 0 =>
    refine hasFDerivAt_congr_fderiv (by simpa [swFluxG_zero] using hasFDerivAt_coord 2 U) ?_
    ext V; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 1 =>
    refine hasFDerivAt_congr_fderiv
      (by simpa [swFluxG_one] using hasFDerivAt_cross_flux U B hh) ?_
    ext V; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 2 =>
    refine hasFDerivAt_congr_fderiv
      (by simpa [swFluxG_two] using hasFDerivAt_quad_pres g 2 U B hh) ?_
    ext V; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Fréchet derivative of the normal flux `n_x • F(U, B) + n_y • G(U, B)` with respect to `U`. -/
theorem hasFDerivAt_normalFlux (g : ℝ) (U : Fin 3 → ℝ) (B nx ny : ℝ) (hh : U 0 - B ≠ 0) :
    HasFDerivAt (fun V ↦ nx • swFluxF g V B + ny • swFluxG g V B)
      (swNormalJacobian g (U 0 - B) (U 1 / (U 0 - B))
        (U 2 / (U 0 - B)) nx ny).mulVecLin.toContinuousLinearMap U := by
  have hFG := ((hasFDerivAt_swFluxF g U B hh).const_smul nx).add
    ((hasFDerivAt_swFluxG g U B hh).const_smul ny)
  refine hasFDerivAt_congr_fderiv hFG ?_
  ext V i
  simp [swNormalJacobian_def]

/-- Characteristic polynomial factorization of `swNormalJacobian` along any unit normal
`(n_x, n_y)` with nonnegative `g * h`, yielding eigenvalues `u * n_x + v * n_y ± √(g * h)` and
`u * n_x + v * n_y`. -/
theorem charpoly_swNormalJacobian (g h u v nx ny : ℝ)
    (hn : nx ^ 2 + ny ^ 2 = 1) (hgh : 0 ≤ g * h) :
    (swNormalJacobian g h u v nx ny).charpoly =
      (Polynomial.X - Polynomial.C (u * nx + v * ny - Real.sqrt (g * h))) *
      (Polynomial.X - Polynomial.C (u * nx + v * ny)) *
      (Polynomial.X - Polynomial.C (u * nx + v * ny + Real.sqrt (g * h))) := by
  have hdet : (swNormalJacobian g h u v nx ny).charpoly =
      (Polynomial.X - Polynomial.C (u * nx + v * ny)) *
      ((Polynomial.X - Polynomial.C (u * nx + v * ny)) ^ 2 -
        Polynomial.C (g * h * (nx ^ 2 + ny ^ 2))) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue,
      Fin.reduceEq, ite_true, ite_false, swNormalJacobian_apply, swJacobianF_apply,
      swJacobianG_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_add, map_sub, map_mul, map_neg, map_pow,
      map_zero, map_one, map_ofNat]
    ring
  have hsq : Polynomial.C (g * h) = Polynomial.C (Real.sqrt (g * h)) ^ 2 := by
    rw [← map_pow, Real.sq_sqrt hgh]
  rw [hdet, hn, mul_one, hsq]
  simp only [map_add, map_sub]
  ring

/-- First right eigenvector of `swNormalJacobian` for eigenvalue
`u * n_x + v * n_y - √(g * h)`. -/
noncomputable def swEigenvectorOne (g h u v nx ny : ℝ) : Fin 3 → ℝ :=
  ![1, u - Real.sqrt (g * h) * nx, v - Real.sqrt (g * h) * ny]

/-- Unfolding identity for `swEigenvectorOne`. -/
theorem swEigenvectorOne_def (g h u v nx ny : ℝ) :
    swEigenvectorOne g h u v nx ny =
      ![1, u - Real.sqrt (g * h) * nx, v - Real.sqrt (g * h) * ny] := by rfl

/-- First component of `swEigenvectorOne`. -/
@[simp] theorem swEigenvectorOne_zero (g h u v nx ny : ℝ) :
    swEigenvectorOne g h u v nx ny 0 = 1 := by rfl

/-- Second component of `swEigenvectorOne`. -/
@[simp] theorem swEigenvectorOne_one (g h u v nx ny : ℝ) :
    swEigenvectorOne g h u v nx ny 1 = u - Real.sqrt (g * h) * nx := by rfl

/-- Third component of `swEigenvectorOne`. -/
@[simp] theorem swEigenvectorOne_two (g h u v nx ny : ℝ) :
    swEigenvectorOne g h u v nx ny 2 = v - Real.sqrt (g * h) * ny := by rfl

/-- Second right eigenvector of `swNormalJacobian` for shear eigenvalue `u * n_x + v * n_y`. -/
noncomputable def swEigenvectorTwo (nx ny : ℝ) : Fin 3 → ℝ :=
  ![0, -ny, nx]

/-- Unfolding identity for `swEigenvectorTwo`. -/
theorem swEigenvectorTwo_def (nx ny : ℝ) :
    swEigenvectorTwo nx ny = ![0, -ny, nx] := by rfl

/-- First component of `swEigenvectorTwo`. -/
@[simp] theorem swEigenvectorTwo_zero (nx ny : ℝ) : swEigenvectorTwo nx ny 0 = 0 := by rfl

/-- Second component of `swEigenvectorTwo`. -/
@[simp] theorem swEigenvectorTwo_one (nx ny : ℝ) : swEigenvectorTwo nx ny 1 = -ny := by rfl

/-- Third component of `swEigenvectorTwo`. -/
@[simp] theorem swEigenvectorTwo_two (nx ny : ℝ) : swEigenvectorTwo nx ny 2 = nx := by rfl

/-- Third right eigenvector of `swNormalJacobian` for eigenvalue
`u * n_x + v * n_y + √(g * h)`. -/
noncomputable def swEigenvectorThree (g h u v nx ny : ℝ) : Fin 3 → ℝ :=
  ![1, u + Real.sqrt (g * h) * nx, v + Real.sqrt (g * h) * ny]

/-- Unfolding identity for `swEigenvectorThree`. -/
theorem swEigenvectorThree_def (g h u v nx ny : ℝ) :
    swEigenvectorThree g h u v nx ny =
      ![1, u + Real.sqrt (g * h) * nx, v + Real.sqrt (g * h) * ny] := by rfl

/-- First component of `swEigenvectorThree`. -/
@[simp] theorem swEigenvectorThree_zero (g h u v nx ny : ℝ) :
    swEigenvectorThree g h u v nx ny 0 = 1 := by rfl

/-- Second component of `swEigenvectorThree`. -/
@[simp] theorem swEigenvectorThree_one (g h u v nx ny : ℝ) :
    swEigenvectorThree g h u v nx ny 1 = u + Real.sqrt (g * h) * nx := by rfl

/-- Third component of `swEigenvectorThree`. -/
@[simp] theorem swEigenvectorThree_two (g h u v nx ny : ℝ) :
    swEigenvectorThree g h u v nx ny 2 = v + Real.sqrt (g * h) * ny := by rfl

/-- `swEigenvectorOne` is a nonzero right eigenvector of `swNormalJacobian` for eigenvalue
`u * n_x + v * n_y - √(g * h)`. -/
theorem swNormalJacobian_mulVec_eigenvector_one (g h u v nx ny : ℝ)
    (hn : nx ^ 2 + ny ^ 2 = 1) (hgh : 0 ≤ g * h) :
    swNormalJacobian g h u v nx ny *ᵥ swEigenvectorOne g h u v nx ny =
      (u * nx + v * ny - Real.sqrt (g * h)) • swEigenvectorOne g h u v nx ny ∧
      swEigenvectorOne g h u v nx ny ≠ 0 := by
  have hsq : Real.sqrt (g * h) ^ 2 = g * h := Real.sq_sqrt hgh
  constructor
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, swNormalJacobian_apply,
      swJacobianF_apply, swJacobianG_apply, swEigenvectorOne_def, Pi.smul_apply, smul_eq_mul]
    match i with
    | 0 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
           linear_combination -Real.sqrt (g * h) * hn
    | 1 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
           linear_combination -nx * hsq - Real.sqrt (g * h) * u * hn
    | 2 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
           linear_combination -ny * hsq - Real.sqrt (g * h) * v * hn
  · intro hzero
    have h0 := congr_fun hzero 0
    simp at h0

/-- `swEigenvectorTwo` is a nonzero right eigenvector of `swNormalJacobian` for shear eigenvalue
`u * n_x + v * n_y`. -/
theorem swNormalJacobian_mulVec_eigenvector_two (g h u v nx ny : ℝ)
    (hn : nx ^ 2 + ny ^ 2 = 1) :
    swNormalJacobian g h u v nx ny *ᵥ swEigenvectorTwo nx ny =
      (u * nx + v * ny) • swEigenvectorTwo nx ny ∧
      swEigenvectorTwo nx ny ≠ 0 := by
  constructor
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, swNormalJacobian_apply,
      swJacobianF_apply, swJacobianG_apply, swEigenvectorTwo_def, Pi.smul_apply, smul_eq_mul]
    match i with
    | 0 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]; ring
    | 1 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]; ring
    | 2 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]; ring
  · intro hzero
    have h1 : -ny = 0 := by simpa using congr_fun hzero 1
    have h2 : nx = 0 := by simpa using congr_fun hzero 2
    rw [h2, neg_eq_zero.mp h1] at hn
    norm_num at hn

/-- `swEigenvectorThree` is a nonzero right eigenvector of `swNormalJacobian` for eigenvalue
`u * n_x + v * n_y + √(g * h)`. -/
theorem swNormalJacobian_mulVec_eigenvector_three (g h u v nx ny : ℝ)
    (hn : nx ^ 2 + ny ^ 2 = 1) (hgh : 0 ≤ g * h) :
    swNormalJacobian g h u v nx ny *ᵥ swEigenvectorThree g h u v nx ny =
      (u * nx + v * ny + Real.sqrt (g * h)) • swEigenvectorThree g h u v nx ny ∧
      swEigenvectorThree g h u v nx ny ≠ 0 := by
  have hsq : Real.sqrt (g * h) ^ 2 = g * h := Real.sq_sqrt hgh
  constructor
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, swNormalJacobian_apply,
      swJacobianF_apply, swJacobianG_apply, swEigenvectorThree_def, Pi.smul_apply, smul_eq_mul]
    match i with
    | 0 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
           linear_combination Real.sqrt (g * h) * hn
    | 1 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
           linear_combination -nx * hsq + Real.sqrt (g * h) * u * hn
    | 2 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
           linear_combination -ny * hsq + Real.sqrt (g * h) * v * hn
  · intro hzero
    have h0 := congr_fun hzero 0
    simp at h0

/-! ### Continuous Steady-State Solutions -/

/-- The constant equilibrium water depth `h₀ = (n_f ^ 2 * q₀ ^ 2 / B₀) ^ (3 / 10)` for
nontrivial steady flow with constant discharge `q₀` over a planar bed of slope `-B₀`. -/
noncomputable def nontrivialSteadyDepth (n_f q₀ B₀ : ℝ) : ℝ :=
  (n_f ^ 2 * q₀ ^ 2 / B₀) ^ ((3 : ℝ) / 10)

/-- Unfolding identity for `nontrivialSteadyDepth`. -/
theorem nontrivialSteadyDepth_def (n_f q₀ B₀ : ℝ) :
    nontrivialSteadyDepth n_f q₀ B₀ = (n_f ^ 2 * q₀ ^ 2 / B₀) ^ ((3 : ℝ) / 10) := by rfl

/-- `nontrivialSteadyDepth` is strictly positive for nonzero roughness, nonzero discharge, and
positive downward bed slope `B₀`. -/
theorem nontrivialSteadyDepth_pos {n_f q₀ B₀ : ℝ} (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) :
    0 < nontrivialSteadyDepth n_f q₀ B₀ := by
  rw [nontrivialSteadyDepth_def]
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos (sq_pos_of_ne_zero hn) (sq_pos_of_ne_zero hq)) hB) _

/-- Exponent identity `h ^ (7 / 3) * h = h ^ (10 / 3)` for positive water depth `h`. -/
theorem rpow_seven_thirds_mul_self {h : ℝ} (hh : 0 < h) :
    h ^ ((7 : ℝ) / 3) * h = h ^ ((10 : ℝ) / 3) := by
  rw [← Real.rpow_add_one hh.ne']
  norm_num

/-- Power identity `B₀ * h₀ ^ (10 / 3) = n_f ^ 2 * q₀ ^ 2` for `nontrivialSteadyDepth`. -/
theorem nontrivialSteadyDepth_rpow_ten_thirds {n_f q₀ B₀ : ℝ}
    (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) :
    B₀ * (nontrivialSteadyDepth n_f q₀ B₀) ^ ((10 : ℝ) / 3) = n_f ^ 2 * q₀ ^ 2 := by
  have hx : 0 ≤ n_f ^ 2 * q₀ ^ 2 / B₀ :=
    le_of_lt (div_pos (mul_pos (sq_pos_of_ne_zero hn) (sq_pos_of_ne_zero hq)) hB)
  rw [nontrivialSteadyDepth_def, ← Real.rpow_mul hx]
  norm_num
  exact mul_div_cancel₀ _ hB.ne'

/-- Characterization of `nontrivialSteadyDepth` as the unique positive solution of
`B₀ * h₀ ^ (10 / 3) = n_f ^ 2 * q₀ ^ 2`. -/
theorem nontrivialSteadyDepth_eq_iff {n_f q₀ B₀ h₀ : ℝ}
    (hn : n_f ≠ 0) (hq : q₀ ≠ 0) (hB : 0 < B₀) (hh : 0 < h₀) :
    B₀ * h₀ ^ ((10 : ℝ) / 3) = n_f ^ 2 * q₀ ^ 2 ↔
      h₀ = nontrivialSteadyDepth n_f q₀ B₀ := by
  constructor
  · intro heq
    have hdiv : h₀ ^ ((10 : ℝ) / 3) = n_f ^ 2 * q₀ ^ 2 / B₀ :=
      (eq_div_iff hB.ne').mpr (by linarith)
    have hpow := congrArg (fun x : ℝ ↦ x ^ ((3 : ℝ) / 10)) hdiv
    rw [← Real.rpow_mul hh.le] at hpow
    norm_num at hpow
    simpa [nontrivialSteadyDepth_def] using hpow
  · intro heq
    rw [heq]
    exact nontrivialSteadyDepth_rpow_ten_thirds hn hq hB

private theorem hasDerivAt_dir_eval {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dB : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hB : HasFDerivAt B dB p) (e : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ B (p + t • e)) (dB e) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • e) e 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) e).const_add p
  exact hB.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)

private theorem hasDerivAt_depth_lakeAtRest (w₀ : ℝ)
    {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dB : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hB : HasFDerivAt B dB p) (e : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ w₀ - B (p + t • e)) (-dB e) 0 := by
  have h := (hasDerivAt_dir_eval hB e).neg.const_add w₀
  simpa only [sub_eq_add_neg, Pi.neg_apply] using h

private theorem hasDerivAt_zero_div_lakeAtRest (w₀ c : ℝ) (hc : c = 0)
    {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dB : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hB : HasFDerivAt B dB p) (hw : B p < w₀) (e : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ c / (w₀ - B (p + t • e))) 0 0 := by
  have hdir := hasDerivAt_depth_lakeAtRest w₀ hB e
  have hh0 : w₀ - B (p + (0 : ℝ) • e) ≠ 0 := by simpa using sub_ne_zero.mpr hw.ne'
  have hq := (hasDerivAt_const (0 : ℝ) c).div hdir hh0
  have hval : (0 * (w₀ - B (p + (0 : ℝ) • e)) - c * (-dB e)) /
      (w₀ - B (p + (0 : ℝ) • e)) ^ 2 = 0 := by rw [hc]; ring
  rw [hval] at hq
  exact hq

private theorem hasDerivAt_pres_lakeAtRest (g w₀ : ℝ)
    {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dB : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hB : HasFDerivAt B dB p) (hw : B p < w₀) (e : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun t : ℝ ↦ (0 : ℝ) ^ 2 / (w₀ - B (p + t • e)) + (g / 2) * (w₀ - B (p + t • e)) ^ 2)
      (-g * (w₀ - B p) * dB e) 0 := by
  have hdiv := hasDerivAt_zero_div_lakeAtRest w₀ ((0 : ℝ) ^ 2) (by norm_num) hB hw e
  have hdir := hasDerivAt_depth_lakeAtRest w₀ hB e
  have hpres : HasDerivAt (fun t : ℝ ↦ (g / 2) * (w₀ - B (p + t • e)) ^ 2)
      (-g * (w₀ - B p) * dB e) 0 := by
    have hsq := HasDerivAt.const_mul (g / 2) (hdir.pow 2)
    have hval : (g / 2) * ((2 : ℕ) * (w₀ - B (p + (0 : ℝ) • e)) ^ (2 - 1) * (-dB e)) =
        -g * (w₀ - B p) * dB e := by
      simp only [zero_smul, add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      ring
    rw [hval] at hsq
    exact hsq
  have hadd := hdiv.add hpres
  rw [zero_add] at hadd
  exact hadd

/-- Directional derivative along the `x`-axis of `swFluxF` for a lake-at-rest state with
constant free-surface elevation `w₀ > B p`. -/
theorem hasDerivAt_swFluxF_lakeAtRest (g w₀ : ℝ)
    {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dB : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hB : HasFDerivAt B dB p) (hw : B p < w₀) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    HasDerivAt (fun t : ℝ ↦ swFluxF g ![w₀, 0, 0] (B (p + t • e₀)))
      ![0, -g * (w₀ - B p) * dB e₀, 0] 0 := by
  intro e₀
  rw [hasDerivAt_pi]
  intro i
  match i with
  | 0 => simpa [swFluxF_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | 1 => simpa only [swFluxF_one, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hasDerivAt_pres_lakeAtRest g w₀ hB hw e₀
  | 2 => simpa only [swFluxF_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] using
      hasDerivAt_zero_div_lakeAtRest w₀ ((0 : ℝ) * 0) (by norm_num) hB hw e₀

/-- Directional derivative along the `y`-axis of `swFluxG` for a lake-at-rest state with
constant free-surface elevation `w₀ > B p`. -/
theorem hasDerivAt_swFluxG_lakeAtRest (g w₀ : ℝ)
    {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dB : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hB : HasFDerivAt B dB p) (hw : B p < w₀) :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    HasDerivAt (fun t : ℝ ↦ swFluxG g ![w₀, 0, 0] (B (p + t • e₁)))
      ![0, 0, -g * (w₀ - B p) * dB e₁] 0 := by
  intro e₁
  rw [hasDerivAt_pi]
  intro i
  match i with
  | 0 => simpa [swFluxG_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | 1 => simpa only [swFluxG_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] using
      hasDerivAt_zero_div_lakeAtRest w₀ ((0 : ℝ) * 0) (by norm_num) hB hw e₁
  | 2 => simpa only [swFluxG_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] using
      hasDerivAt_pres_lakeAtRest g w₀ hB hw e₁

/-- Continuous PDE steady-state balance for the lake-at-rest state `U = ![w₀, 0, 0]` over a
differentiable bottom topography `B` with positive water depth `w₀ > B p`. -/
theorem lakeAtRest_pde_balance (g n_f w₀ : ℝ)
    {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dB : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hB : HasFDerivAt B dB p) (hw : B p < w₀) :
    let U : Fin 3 → ℝ := ![w₀, 0, 0]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Bx : ℝ := dB e₀
    let By : ℝ := dB e₁
    ∃ dF_x dG_y : Fin 3 → ℝ,
      HasDerivAt (fun t : ℝ ↦ swFluxF g U (B (p + t • e₀))) dF_x 0 ∧
      HasDerivAt (fun t : ℝ ↦ swFluxG g U (B (p + t • e₁))) dG_y 0 ∧
      dF_x + dG_y = swTopoSource g U (B p) Bx By + swFrictionSource g n_f U (B p) := by
  intro U e₀ e₁ Bx By
  refine ⟨![0, -g * (w₀ - B p) * Bx, 0], ![0, 0, -g * (w₀ - B p) * By],
    hasDerivAt_swFluxF_lakeAtRest g w₀ hB hw, hasDerivAt_swFluxG_lakeAtRest g w₀ hB hw, ?_⟩
  ext i
  match i with
  | 0 => simp [U]
  | 1 => simp [U, Bx]
  | 2 => simp [U, By]

/-- Pointwise balance between topographic and Manning friction source terms for the
`x`-direction nontrivial steady state. -/
theorem nontrivialSteadyX_source_balance (g n_f q₀ B₀ b : ℝ)
    (hn : n_f ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) :
    let h₀ := nontrivialSteadyDepth n_f q₀ B₀
    swTopoSource g ![h₀ + b, q₀, 0] b (-B₀) 0 +
      swFrictionSource g n_f ![h₀ + b, q₀, 0] b = 0 := by
  intro h₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos hn hq.ne' hB
  have hrpow_pos : h₀ ^ ((7 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh0 _).ne'
  have hbal : B₀ * (h₀ ^ ((7 : ℝ) / 3) * h₀) = n_f ^ 2 * q₀ ^ 2 := by
    rw [rpow_seven_thirds_mul_self hh0]
    exact nontrivialSteadyDepth_rpow_ten_thirds hn hq.ne' hB
  ext i
  match i with
  | 0 => simp
  | 1 =>
    simp only [Pi.add_apply, Pi.zero_apply, swTopoSource_one, swFrictionSource_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, add_sub_cancel_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_sq hq.le]
    field_simp
    linear_combination g * hbal
  | 2 => simp

/-- Full continuous PDE steady-state balance for the `x`-direction nontrivial steady flow over
the inclined planar bed `B x = b_c - B₀ * x 0`. -/
theorem nontrivialSteadyX_pde_balance (g n_f q₀ B₀ b_c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (hn : n_f ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) :
    let h₀ : ℝ := nontrivialSteadyDepth n_f q₀ B₀
    let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ b_c - B₀ * x 0
    let U : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ := fun x ↦ ![h₀ + B x, q₀, 0]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    HasDerivAt (fun t : ℝ ↦ B (p + t • e₀)) (-B₀) 0 ∧
      HasDerivAt (fun t : ℝ ↦ B (p + t • e₁)) 0 0 ∧
      (∀ x, swFluxF g (U x) (B x) = ![q₀, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2, 0]) ∧
      (∀ x, swFluxG g (U x) (B x) = ![0, 0, (g / 2) * h₀ ^ 2]) ∧
      HasDerivAt (fun t : ℝ ↦ swFluxF g (U (p + t • e₀)) (B (p + t • e₀))) 0 0 ∧
      HasDerivAt (fun t : ℝ ↦ swFluxG g (U (p + t • e₁)) (B (p + t • e₁))) 0 0 ∧
      swTopoSource g (U p) (B p) (-B₀) 0 + swFrictionSource g n_f (U p) (B p) = 0 := by
  intro h₀ B U e₀ e₁
  have hFconst : ∀ x, swFluxF g (U x) (B x) = ![q₀, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2, 0] := by
    intro x; ext i; match i with | 0 => simp [U] | 1 => simp [U] | 2 => simp [U]
  have hGconst : ∀ x, swFluxG g (U x) (B x) = ![0, 0, (g / 2) * h₀ ^ 2] := by
    intro x; ext i; match i with | 0 => simp [U] | 1 => simp [U] | 2 => simp [U]
  refine ⟨?_, ?_, hFconst, hGconst, ?_, ?_, nontrivialSteadyX_source_balance g n_f q₀ B₀ (B p)
    hn hq hB⟩
  · have hfun : (fun t : ℝ ↦ B (p + t • e₀)) = fun t : ℝ ↦ b_c - B₀ * (p 0 + t) := by
      ext t; simp [B, e₀]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ b_c - B₀ * (p 0 + t)) (0 - B₀ * (0 + 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) b_c).sub
        (HasDerivAt.const_mul B₀ ((hasDerivAt_const (0 : ℝ) (p 0)).add (hasDerivAt_id (0 : ℝ))))
    simpa using hlin
  · have hfun : (fun t : ℝ ↦ B (p + t • e₁)) = fun _ : ℝ ↦ b_c - B₀ * p 0 := by
      ext t; simp [B, e₁]
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) _
  · have hfun : (fun t : ℝ ↦ swFluxF g (U (p + t • e₀)) (B (p + t • e₀))) =
        fun _ : ℝ ↦ ![q₀, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2, 0] := by
      ext t i; exact congr_fun (hFconst (p + t • e₀)) i
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) _
  · have hfun : (fun t : ℝ ↦ swFluxG g (U (p + t • e₁)) (B (p + t • e₁))) =
        fun _ : ℝ ↦ ![0, 0, (g / 2) * h₀ ^ 2] := by
      ext t i; exact congr_fun (hGconst (p + t • e₁)) i
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) _

/-- Pointwise balance between topographic and Manning friction source terms for the
`y`-direction nontrivial steady state. -/
theorem nontrivialSteadyY_source_balance (g n_f q₀ B₀ b : ℝ)
    (hn : n_f ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) :
    let h₀ := nontrivialSteadyDepth n_f q₀ B₀
    swTopoSource g ![h₀ + b, 0, q₀] b 0 (-B₀) +
      swFrictionSource g n_f ![h₀ + b, 0, q₀] b = 0 := by
  intro h₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos hn hq.ne' hB
  have hrpow_pos : h₀ ^ ((7 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh0 _).ne'
  have hbal : B₀ * (h₀ ^ ((7 : ℝ) / 3) * h₀) = n_f ^ 2 * q₀ ^ 2 := by
    rw [rpow_seven_thirds_mul_self hh0]
    exact nontrivialSteadyDepth_rpow_ten_thirds hn hq.ne' hB
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 =>
    simp only [Pi.add_apply, Pi.zero_apply, swTopoSource_two, swFrictionSource_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, add_sub_cancel_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, Real.sqrt_sq hq.le]
    field_simp
    linear_combination g * hbal

/-- Full continuous PDE steady-state balance for the `y`-direction nontrivial steady flow over
the inclined planar bed `B x = b_c - B₀ * x 1`. -/
theorem nontrivialSteadyY_pde_balance (g n_f q₀ B₀ b_c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (hn : n_f ≠ 0) (hq : 0 < q₀) (hB : 0 < B₀) :
    let h₀ : ℝ := nontrivialSteadyDepth n_f q₀ B₀
    let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ b_c - B₀ * x 1
    let U : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ := fun x ↦ ![h₀ + B x, 0, q₀]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    HasDerivAt (fun t : ℝ ↦ B (p + t • e₀)) 0 0 ∧
      HasDerivAt (fun t : ℝ ↦ B (p + t • e₁)) (-B₀) 0 ∧
      (∀ x, swFluxF g (U x) (B x) = ![0, (g / 2) * h₀ ^ 2, 0]) ∧
      (∀ x, swFluxG g (U x) (B x) = ![q₀, 0, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2]) ∧
      HasDerivAt (fun t : ℝ ↦ swFluxF g (U (p + t • e₀)) (B (p + t • e₀))) 0 0 ∧
      HasDerivAt (fun t : ℝ ↦ swFluxG g (U (p + t • e₁)) (B (p + t • e₁))) 0 0 ∧
      swTopoSource g (U p) (B p) 0 (-B₀) + swFrictionSource g n_f (U p) (B p) = 0 := by
  intro h₀ B U e₀ e₁
  have hFconst : ∀ x, swFluxF g (U x) (B x) = ![0, (g / 2) * h₀ ^ 2, 0] := by
    intro x; ext i; match i with | 0 => simp [U] | 1 => simp [U] | 2 => simp [U]
  have hGconst : ∀ x, swFluxG g (U x) (B x) = ![q₀, 0, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2] := by
    intro x; ext i; match i with | 0 => simp [U] | 1 => simp [U] | 2 => simp [U]
  refine ⟨?_, ?_, hFconst, hGconst, ?_, ?_, nontrivialSteadyY_source_balance g n_f q₀ B₀ (B p)
    hn hq hB⟩
  · have hfun : (fun t : ℝ ↦ B (p + t • e₀)) = fun _ : ℝ ↦ b_c - B₀ * p 1 := by
      ext t; simp [B, e₀]
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) _
  · have hfun : (fun t : ℝ ↦ B (p + t • e₁)) = fun t : ℝ ↦ b_c - B₀ * (p 1 + t) := by
      ext t; simp [B, e₁]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ b_c - B₀ * (p 1 + t)) (0 - B₀ * (0 + 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) b_c).sub
        (HasDerivAt.const_mul B₀ ((hasDerivAt_const (0 : ℝ) (p 1)).add (hasDerivAt_id (0 : ℝ))))
    simpa using hlin
  · have hfun : (fun t : ℝ ↦ swFluxF g (U (p + t • e₀)) (B (p + t • e₀))) =
        fun _ : ℝ ↦ ![0, (g / 2) * h₀ ^ 2, 0] := by
      ext t i; exact congr_fun (hFconst (p + t • e₀)) i
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) _
  · have hfun : (fun t : ℝ ↦ swFluxG g (U (p + t • e₁)) (B (p + t • e₁))) =
        fun _ : ℝ ↦ ![q₀, 0, q₀ ^ 2 / h₀ + (g / 2) * h₀ ^ 2] := by
      ext t i; exact congr_fun (hGconst (p + t • e₁)) i
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) _

end

end Papers.arxiv_2210_01499

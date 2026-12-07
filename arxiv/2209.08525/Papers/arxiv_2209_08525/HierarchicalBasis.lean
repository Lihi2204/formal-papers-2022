module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Hierarchical Legendre Bubble Basis and 1D Mixed `hp`-FEM Function Spaces

This module formalizes under standard Lean axioms Section 2.2 (master element, affine physical
element mapping, hierarchical Legendre bubble shape functions, Table 1 polynomial approximation
spaces) and the Section 3 degree-of-freedom (DOF) counts of Balázs Tóth, Zsombor Molnár, and
Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined
theories of thermodynamics* (`arXiv:2209.08525v2`).

## Main declarations

* Master element & affine mapping: `externalShapePoly₁`, `externalShapePoly₁_def`,
  `externalShapePoly₂`, `externalShapePoly₂_def`, `externalShape₁`, `externalShape₁_def`,
  `externalShape₂`, `externalShape₂_def`, `elementMap`, `elementAffineEquiv`, `integral_elementMap`.
* Hierarchical Legendre bubble functions: `legendrePoly`, `legendreSequence`,
  `linearIndependent_legendrePoly`, `linearIndependent_eval_legendrePoly_Ioo`, `hierShapePoly`,
  `bubbleShapeFun`, `paperShapeFun`, `hierShapePoly_add_two_eq_integratedLegendre`,
  `derivative_hierShapePoly_add_two`, `eval_hierShapePoly_add_two_eq_integral`,
  `integral_deriv_hierShapePoly_orthonormal`, `integral_deriv_hierShapePoly_orth_external`,
  `linearIndependent_hierShapePoly`, `linearIndependent_eval_hierShapePoly_Ioo`,
  `hierBasisDegreeLE`.
* Global 1D `hp`-FEM spaces & 1D de Rham compatibility: `HpConformingDOF`, `HpHomogLeftDOF`,
  `HpBrokenDOF`, `homogLeftToConforming`, `extendHomogLeftCoeff`, `hpVertexBasis`,
  `hpBubbleBasis`, `hpConformingBasis`, `hpConformingEval`, `hpConformingDeriv`, `hpBrokenBasis`,
  `hpBrokenEval`, `continuous_hpConformingEval`, `hpConformingEval_eq_primitive`,
  `integral_sq_hpConformingEval_eq_zero_iff`, `integral_sq_hpBrokenEval_eq_zero_iff`,
  `hpHomogDerivMap`, `hpHomogDerivEquiv`.
* Table 1 and Section 3 DOF counts: `HeatModel`,
  `tempPolyDegree`, `fluxPolyDegree`, `uniformMesh`, `card_hpConformingDOF`,
  `card_hpHomogLeftDOF`, `card_hpBrokenDOF`, `section3_dof_counts`.

## Source correspondence

* Section 2.2 (`\Omega_{\mathrm{mas}}`, `N_1`, `N_2`, `x^i`): `externalShapePoly₁`,
  `externalShapePoly₂`, `externalShape₁`, `externalShape₂`, `elementMap`, `elementAffineEquiv`.
* Section 2.2 (bubble modes `N_k`, `k \ge 3`): `legendrePoly`, `hierShapePoly`, `paperShapeFun`,
  `hierShapePoly_add_two_eq_integratedLegendre`, `integral_deriv_hierShapePoly_orthonormal`,
  `hierBasisDegreeLE`.
* Section 2.2: `HeatModel`, `tempPolyDegree`, `fluxPolyDegree`,
  `HpConformingDOF`, `HpHomogLeftDOF`, `HpBrokenDOF`, `hpHomogDerivEquiv`.
* Section 3 (uniform `n = 8, 20, 52` meshes, `p = 2..8` DOF counts): `uniformMesh`,
  `card_hpConformingDOF`, `card_hpHomogLeftDOF`, `card_hpBrokenDOF`, `section3_dof_counts`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Finset MeasureTheory Set
open scoped Polynomial

/-! ### Section 1: Master Element `Ω_mas = (-1, 1)` and Affine Element Mapping -/

/-- External linear master shape polynomial `N₁(X) = (1 - X) / 2` on `[-1, 1]`. -/
@[expose] def externalShapePoly₁ : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
theorem externalShapePoly₁_def :
    externalShapePoly₁ = Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := rfl

/-- External linear master shape polynomial `N₂(X) = (1 + X) / 2` on `[-1, 1]`. -/
@[expose] def externalShapePoly₂ : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)
theorem externalShapePoly₂_def :
    externalShapePoly₂ = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := rfl

/-- External linear master shape function `N₁(η) = (1 - η) / 2`. -/
@[expose] def externalShape₁ (η : ℝ) : ℝ := (1 - η) / 2
theorem externalShape₁_def (η : ℝ) : externalShape₁ η = (1 - η) / 2 := rfl

/-- External linear master shape function `N₂(η) = (1 + η) / 2`. -/
@[expose] def externalShape₂ (η : ℝ) : ℝ := (1 + η) / 2
theorem externalShape₂_def (η : ℝ) : externalShape₂ η = (1 + η) / 2 := rfl

@[simp, grind =] theorem eval_externalShapePoly₁ (η : ℝ) :
    externalShapePoly₁.eval η = externalShape₁ η := by
  simp [externalShapePoly₁_def, externalShape₁_def]; ring
@[simp, grind =] theorem eval_externalShapePoly₂ (η : ℝ) :
    externalShapePoly₂.eval η = externalShape₂ η := by
  simp [externalShapePoly₂_def, externalShape₂_def]; ring
@[simp, grind =] theorem externalShape₁_neg_one : externalShape₁ (-1) = 1 := by
  rw [externalShape₁_def]; norm_num
@[simp, grind =] theorem externalShape₁_zero : externalShape₁ 0 = 1 / 2 := by
  rw [externalShape₁_def]; norm_num
@[simp, grind =] theorem externalShape₁_one : externalShape₁ 1 = 0 := by
  rw [externalShape₁_def]; norm_num
@[simp, grind =] theorem externalShape₂_neg_one : externalShape₂ (-1) = 0 := by
  rw [externalShape₂_def]; norm_num
@[simp, grind =] theorem externalShape₂_zero : externalShape₂ 0 = 1 / 2 := by
  rw [externalShape₂_def]; norm_num
@[simp, grind =] theorem externalShape₂_one : externalShape₂ 1 = 1 := by
  rw [externalShape₂_def]; norm_num

/-- Partition of unity `N₁(η) + N₂(η) = 1` on `ℝ`. -/
@[simp, grind =] theorem externalShape₁_add_externalShape₂ (η : ℝ) :
    externalShape₁ η + externalShape₂ η = 1 := by rw [externalShape₁_def, externalShape₂_def]; ring

/-- Formal derivative of `externalShapePoly₁` is `-1 / 2`. -/
@[simp] theorem derivative_externalShapePoly₁ :
    externalShapePoly₁.derivative = Polynomial.C (-1 / 2 : ℝ) := by
  rw [externalShapePoly₁_def]; simp only [Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_sub, mul_neg, mul_one,
    ← Polynomial.C_neg]; congr 1; norm_num

/-- Formal derivative of `externalShapePoly₂` is `1 / 2`. -/
@[simp] theorem derivative_externalShapePoly₂ :
    externalShapePoly₂.derivative = Polynomial.C (1 / 2 : ℝ) := by rw [externalShapePoly₂_def]; simp

/-- Pointwise derivative `HasDerivAt externalShape₁ (-1 / 2) η`. -/
theorem hasDerivAt_externalShape₁ (η : ℝ) : HasDerivAt externalShape₁ (-1 / 2) η := by
  rw [show externalShape₁ = fun t : ℝ ↦ (1 - t) / 2 from funext externalShape₁_def]
  simpa using (((hasDerivAt_id η).const_sub 1).div_const 2)

/-- Pointwise derivative `HasDerivAt externalShape₂ (1 / 2) η`. -/
theorem hasDerivAt_externalShape₂ (η : ℝ) : HasDerivAt externalShape₂ (1 / 2) η := by
  rw [show externalShape₂ = fun t : ℝ ↦ (1 + t) / 2 from funext externalShape₂_def]
  simpa using (((hasDerivAt_id η).const_add 1).div_const 2)

/-- Exact degree `(externalShapePoly₁).natDegree = 1`. -/
@[simp] theorem natDegree_externalShapePoly₁ : externalShapePoly₁.natDegree = 1 := by
  rw [externalShapePoly₁_def, Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0),
    show (1 - Polynomial.X : ℝ[X]) = -(Polynomial.X - Polynomial.C (1 : ℝ)) by simp,
    Polynomial.natDegree_neg]; exact Polynomial.natDegree_X_sub_C 1

/-- Exact degree `(externalShapePoly₂).natDegree = 1`. -/
@[simp] theorem natDegree_externalShapePoly₂ : externalShapePoly₂.natDegree = 1 := by
  rw [externalShapePoly₂_def, Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0),
    add_comm, show Polynomial.X + (1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
    Polynomial.natDegree_X_add_C]

/-- Affine physical element mapping `x(η) = N₁(η) xL + N₂(η) xR`. -/
@[expose] def elementMap (xL xR η : ℝ) : ℝ := externalShape₁ η * xL + externalShape₂ η * xR
theorem elementMap_def (xL xR η : ℝ) :
    elementMap xL xR η = externalShape₁ η * xL + externalShape₂ η * xR := rfl

/-- Explicit affine formula `elementMap xL xR η = ((xR - xL) / 2) * η + (xL + xR) / 2`. -/
theorem elementMap_eq_affine (xL xR η : ℝ) :
    elementMap xL xR η = ((xR - xL) / 2) * η + (xL + xR) / 2 := by
  rw [elementMap_def, externalShape₁_def, externalShape₂_def]; ring

@[simp, grind =] theorem elementMap_neg_one (xL xR : ℝ) : elementMap xL xR (-1) = xL := by
  rw [elementMap_def, externalShape₁_neg_one, externalShape₂_neg_one]; ring
@[simp, grind =] theorem elementMap_one (xL xR : ℝ) : elementMap xL xR 1 = xR := by
  rw [elementMap_def, externalShape₁_one, externalShape₂_one]; ring
@[simp, grind =] theorem elementMap_zero (xL xR : ℝ) : elementMap xL xR 0 = (xL + xR) / 2 := by
  rw [elementMap_def, externalShape₁_zero, externalShape₂_zero]; ring

/-- Strict monotonicity of `elementMap xL xR` when `xL < xR`. -/
theorem strictMono_elementMap {xL xR : ℝ} (hx : xL < xR) : StrictMono (elementMap xL xR) := by
  intro η₁ η₂ hη; rw [elementMap_eq_affine, elementMap_eq_affine]
  linarith [mul_lt_mul_of_pos_left hη (div_pos (sub_pos.mpr hx) two_pos)]

/-- Pointwise derivative `HasDerivAt (elementMap xL xR) ((xR - xL) / 2) η`. -/
theorem hasDerivAt_elementMap (xL xR η : ℝ) :
    HasDerivAt (elementMap xL xR) ((xR - xL) / 2) η := by
  rw [show elementMap xL xR = fun t ↦ ((xR - xL) / 2) * t + (xL + xR) / 2 from
    funext (elementMap_eq_affine xL xR)]
  simpa using (((hasDerivAt_id η).const_mul ((xR - xL) / 2)).add_const ((xL + xR) / 2))

/-- Bundled `AffineEquiv` from the master interval `[-1, 1]` onto `[xL, xR]` when `xL < xR`. -/
@[expose] def elementAffineEquiv {xL xR : ℝ} (hx : xL < xR) : ℝ ≃ᵃ[ℝ] ℝ where
  toFun := elementMap xL xR
  invFun := fun x ↦ (2 * x - (xL + xR)) / (xR - xL)
  left_inv η := by
    have hne := sub_ne_zero.mpr hx.ne'; rw [elementMap_eq_affine]; field_simp [hne]; ring
  right_inv x := by
    have hne := sub_ne_zero.mpr hx.ne'; rw [elementMap_eq_affine]; field_simp [hne]; ring
  linear :=
    { toFun := fun v ↦ ((xR - xL) / 2) * v
      map_add' := fun u v ↦ by ring
      map_smul' := fun c v ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      invFun := fun w ↦ (2 / (xR - xL)) * w
      left_inv := fun v ↦ by have hne := sub_ne_zero.mpr hx.ne'; field_simp [hne]
      right_inv := fun w ↦ by have hne := sub_ne_zero.mpr hx.ne'; field_simp [hne] }
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_fn_mk,
      elementMap_eq_affine]; ring

@[simp, grind =] theorem coe_elementAffineEquiv {xL xR : ℝ} (hx : xL < xR) (η : ℝ) :
    elementAffineEquiv hx η = elementMap xL xR η := rfl
theorem symm_elementAffineEquiv_apply {xL xR : ℝ} (hx : xL < xR) (x : ℝ) :
    (elementAffineEquiv hx).symm x = (2 * x - (xL + xR)) / (xR - xL) := rfl
@[simp] theorem symm_elementAffineEquiv_elementMap {xL xR : ℝ} (hx : xL < xR) (η : ℝ) :
    (elementAffineEquiv hx).symm (elementMap xL xR η) = η := by
  rw [← coe_elementAffineEquiv hx]; exact (elementAffineEquiv hx).symm_apply_apply η
@[simp] theorem symm_elementAffineEquiv_left {xL xR : ℝ} (hx : xL < xR) :
    (elementAffineEquiv hx).symm xL = -1 := by
  have hne := sub_ne_zero.mpr hx.ne'; rw [symm_elementAffineEquiv_apply]; field_simp [hne]; ring
@[simp] theorem symm_elementAffineEquiv_right {xL xR : ℝ} (hx : xL < xR) :
    (elementAffineEquiv hx).symm xR = 1 := by
  have hne := sub_ne_zero.mpr hx.ne'; rw [symm_elementAffineEquiv_apply]; field_simp [hne]; ring

/-- Derivative of `(elementAffineEquiv hx).symm` is `2 / (xR - xL)`. -/
theorem hasDerivAt_symm_elementAffineEquiv {xL xR : ℝ} (hx : xL < xR) (x : ℝ) :
    HasDerivAt (fun y ↦ (elementAffineEquiv hx).symm y) (2 / (xR - xL)) x := by
  rw [show (fun y ↦ (elementAffineEquiv hx).symm y) =
      fun y ↦ (2 / (xR - xL)) * y - (xL + xR) / (xR - xL) from
    funext fun y ↦ by rw [symm_elementAffineEquiv_apply]; ring]
  simpa using (((hasDerivAt_id x).const_mul (2 / (xR - xL))).sub_const ((xL + xR) / (xR - xL)))

/-- Continuity of the inverse element map. -/
theorem continuous_symm_elementAffineEquiv {xL xR : ℝ} (hx : xL < xR) :
    Continuous (fun x ↦ (elementAffineEquiv hx).symm x) := by
  rw [show (fun x ↦ (elementAffineEquiv hx).symm x) = fun x ↦ (2 * x - (xL + xR)) / (xR - xL)
    from funext (symm_elementAffineEquiv_apply hx)]; fun_prop

/-- Order characterization for the inverse element map on `(-1, 1)`. -/
theorem symm_elementAffineEquiv_mem_Ioo_iff {xL xR : ℝ} (hx : xL < xR) (x : ℝ) :
    (elementAffineEquiv hx).symm x ∈ Set.Ioo (-1 : ℝ) 1 ↔ x ∈ Set.Ioo xL xR := by
  have hne : 0 < xR - xL := sub_pos.mpr hx
  rw [symm_elementAffineEquiv_apply, Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hne, div_lt_iff₀ hne]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Order characterization for the inverse element map on `[-1, 1]`. -/
theorem symm_elementAffineEquiv_mem_Icc_iff {xL xR : ℝ} (hx : xL < xR) (x : ℝ) :
    (elementAffineEquiv hx).symm x ∈ Set.Icc (-1 : ℝ) 1 ↔ x ∈ Set.Icc xL xR := by
  have hne : 0 < xR - xL := sub_pos.mpr hx
  rw [symm_elementAffineEquiv_apply, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hne, div_le_iff₀ hne]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Open interval bijection `elementMap xL xR '' Ioo (-1) 1 = Ioo xL xR` for `xL < xR`. -/
theorem image_elementMap_Ioo {xL xR : ℝ} (hx : xL < xR) :
    elementMap xL xR '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo xL xR := by
  ext x; constructor
  · rintro ⟨η, hη, rfl⟩
    rwa [← symm_elementAffineEquiv_mem_Ioo_iff hx, symm_elementAffineEquiv_elementMap]
  · intro hxI; exact ⟨_, (symm_elementAffineEquiv_mem_Ioo_iff hx x).mpr hxI,
      (elementAffineEquiv hx).apply_symm_apply x⟩

/-- Closed interval bijection `elementMap xL xR '' Icc (-1) 1 = Icc xL xR` for `xL < xR`. -/
theorem image_elementMap_Icc {xL xR : ℝ} (hx : xL < xR) :
    elementMap xL xR '' Set.Icc (-1 : ℝ) 1 = Set.Icc xL xR := by
  ext x; constructor
  · rintro ⟨η, hη, rfl⟩
    rwa [← symm_elementAffineEquiv_mem_Icc_iff hx, symm_elementAffineEquiv_elementMap]
  · intro hxI; exact ⟨_, (symm_elementAffineEquiv_mem_Icc_iff hx x).mpr hxI,
      (elementAffineEquiv hx).apply_symm_apply x⟩

/-- Change-of-variables formula on `[xL, xR]` via `elementMap xL xR`. -/
theorem integral_elementMap {xL xR : ℝ} (hx : xL < xR) (g : ℝ → ℝ) :
    ∫ x in xL..xR, g x = ((xR - xL) / 2) * ∫ η in (-1 : ℝ)..1, g (elementMap xL xR η) := by
  have hpos : (xR - xL) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx.ne') two_ne_zero
  rw [show (fun η ↦ g (elementMap xL xR η)) = fun η ↦ g (((xR - xL) / 2) * η + (xL + xR) / 2)
      from funext fun η ↦ by rw [elementMap_eq_affine],
    intervalIntegral.integral_comp_mul_add g hpos ((xL + xR) / 2)]
  simp only [smul_eq_mul]
  rw [show (xR - xL) / 2 * (-1 : ℝ) + (xL + xR) / 2 = xL by ring,
    show (xR - xL) / 2 * (1 : ℝ) + (xL + xR) / 2 = xR by ring, ← mul_assoc,
    mul_inv_cancel₀ hpos, one_mul]

/-! ### Section 2: Hierarchical Legendre Shape Functions & Bubble Modes -/

/-- Classical Legendre polynomial `L_m(X) = P_m^{(0, 0)}(X)` on `[-1, 1]`. -/
@[expose] def legendrePoly (m : ℕ) : ℝ[X] := Polynomial.jacobiPoly ℝ 0 0 m
theorem legendrePoly_def (m : ℕ) : legendrePoly m = Polynomial.jacobiPoly ℝ 0 0 m := rfl
@[simp, grind =] theorem natDegree_legendrePoly (m : ℕ) : (legendrePoly m).natDegree = m := by
  rw [legendrePoly_def]
  exact Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) m
@[simp, grind =] theorem eval_one_legendrePoly (m : ℕ) : (legendrePoly m).eval 1 = 1 := by
  rw [legendrePoly_def, Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one]
@[simp, grind =] theorem eval_neg_one_legendrePoly (m : ℕ) :
    (legendrePoly m).eval (-1) = (-1 : ℝ) ^ m := by
  rw [legendrePoly_def, Polynomial.eval_neg_one_jacobiPoly, zero_add, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one, mul_one]

/-- Legendre polynomials packaged as a `Polynomial.Sequence ℝ`. -/
@[expose] def legendreSequence : Polynomial.Sequence ℝ where
  elems' := legendrePoly
  degree_eq' i := by
    have hne : legendrePoly i ≠ 0 := by
      rw [legendrePoly_def]; exact Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 i
    rw [Polynomial.degree_eq_natDegree hne, natDegree_legendrePoly]
@[simp, grind =] theorem legendreSequence_apply (m : ℕ) : legendreSequence m = legendrePoly m := rfl

/-- Linear independence of the Legendre polynomial family `legendrePoly j` (`j : Fin (p + 1)`). -/
theorem linearIndependent_legendrePoly (p : ℕ) :
    LinearIndependent ℝ (fun j : Fin (p + 1) ↦ legendrePoly j.val) :=
  legendreSequence.linearIndependent.comp (Fin.val : Fin (p + 1) → ℕ) Fin.val_injective

/-- Linear independence of `legendrePoly` evaluated on `Set.Ioo (-1) 1` for every `p : ℕ`. -/
theorem linearIndependent_eval_legendrePoly_Ioo (p : ℕ) :
    LinearIndependent ℝ
      (fun j : Fin (p + 1) ↦ fun x : Set.Ioo (-1 : ℝ) 1 ↦ (legendrePoly j.val).eval x.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hpoly : ∑ i : Fin (p + 1), c i • legendrePoly i.val = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ by
        simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul] using
          congrFun hc ⟨x, hx⟩)
  exact Fintype.linearIndependent_iff.mp (linearIndependent_legendrePoly p) c hpoly j

/-- Unified 0-indexed hierarchical Legendre shape polynomials `(N₁, N₂, N₃, N₄, ...)` on `[-1, 1]`.
-/
@[expose] def hierShapePoly : ℕ → ℝ[X]
  | 0 => externalShapePoly₁
  | 1 => externalShapePoly₂
  | m + 2 => Polynomial.C (1 / Real.sqrt (2 * (2 * ((m : ℝ) + 3) - 3))) *
      (legendrePoly (m + 2) - legendrePoly m)
theorem hierShapePoly_def (j : ℕ) :
    hierShapePoly j = match j with
      | 0 => externalShapePoly₁
      | 1 => externalShapePoly₂
      | m + 2 => Polynomial.C (1 / Real.sqrt (2 * (2 * ((m : ℝ) + 3) - 3))) *
          (legendrePoly (m + 2) - legendrePoly m) := by rcases j with _ | _ | m <;> rfl
@[grind =] theorem hierShapePoly_zero : hierShapePoly 0 = externalShapePoly₁ := rfl
@[grind =] theorem hierShapePoly_one : hierShapePoly 1 = externalShapePoly₂ := rfl
@[grind =] theorem hierShapePoly_add_two (m : ℕ) :
    hierShapePoly (m + 2) = Polynomial.C (1 / Real.sqrt (2 * (2 * ((m : ℝ) + 3) - 3))) *
      (legendrePoly (m + 2) - legendrePoly m) := rfl

/-- Paper's 1-indexed bubble shape function `N_k(η)` for `k ≥ 3`. -/
@[expose] def bubbleShapeFun (k : ℕ) (η : ℝ) : ℝ :=
  if 3 ≤ k then
    ((legendrePoly (k - 1)).eval η - (legendrePoly (k - 3)).eval η) /
      Real.sqrt (2 * (2 * (k : ℝ) - 3))
  else 0

/-- Paper's 1-indexed shape function family `N_k(η)` for `k ≥ 1`. -/
@[expose] def paperShapeFun (k : ℕ) (η : ℝ) : ℝ :=
  if k = 0 then 0 else if k = 1 then externalShape₁ η else if k = 2 then externalShape₂ η
  else bubbleShapeFun k η
@[simp, grind =] theorem paperShapeFun_one (η : ℝ) :
    paperShapeFun 1 η = externalShape₁ η := by simp [paperShapeFun]
@[simp, grind =] theorem paperShapeFun_two (η : ℝ) :
    paperShapeFun 2 η = externalShape₂ η := by simp [paperShapeFun]
@[grind =] theorem paperShapeFun_eq_eval_hierShapePoly {k : ℕ} (hk : 1 ≤ k) (η : ℝ) :
    paperShapeFun k η = (hierShapePoly (k - 1)).eval η := by
  rcases eq_or_lt_of_le hk with rfl | hk1; · simp [paperShapeFun, hierShapePoly_zero]
  rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk2; · simp [paperShapeFun, hierShapePoly_one]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  simp only [paperShapeFun, show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega,
    show m + 3 ≠ 2 by omega, ↓reduceIte, bubbleShapeFun, show 3 ≤ m + 3 by omega,
    show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega, hierShapePoly_add_two,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
  push_cast; ring
@[grind =] theorem bubbleShapeFun_eq_eval_hierShapePoly {k : ℕ} (hk : 3 ≤ k) (η : ℝ) :
    bubbleShapeFun k η = (hierShapePoly (k - 1)).eval η := by
  rw [← paperShapeFun_eq_eval_hierShapePoly (by omega) η]
  simp [paperShapeFun, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]

/-- Exact bridge between `hierShapePoly (m + 2)` and `Quadrature.integratedLegendre (m + 1)`. -/
theorem hierShapePoly_add_two_eq_integratedLegendre (m : ℕ) :
    hierShapePoly (m + 2) =
      Polynomial.C (Real.sqrt ((2 * (m : ℝ) + 3) / 2)) * Quadrature.integratedLegendre (m + 1) := by
  rw [hierShapePoly_add_two, legendrePoly_def, legendrePoly_def,
    Quadrature.integratedLegendre_succ, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hm3 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
  rw [show 2 * (2 * ((m : ℝ) + 3) - 3) = 2 * (2 * (m : ℝ) + 3) by ring,
    Real.sqrt_mul zero_le_two, Real.sqrt_div hm3.le]
  field_simp [(Real.sqrt_pos.mpr hm3).ne', (Real.sqrt_pos.mpr two_pos).ne']
  rw [Real.sq_sqrt hm3.le]
@[simp, grind =] theorem eval_neg_one_hierShapePoly_zero : (hierShapePoly 0).eval (-1) = 1 := by
  simp [hierShapePoly_zero]
@[simp, grind =] theorem eval_one_hierShapePoly_zero : (hierShapePoly 0).eval 1 = 0 := by
  simp [hierShapePoly_zero]
@[simp, grind =] theorem eval_neg_one_hierShapePoly_one : (hierShapePoly 1).eval (-1) = 0 := by
  simp [hierShapePoly_one]
@[simp, grind =] theorem eval_one_hierShapePoly_one : (hierShapePoly 1).eval 1 = 1 := by
  simp [hierShapePoly_one]
@[simp, grind =] theorem eval_neg_one_hierShapePoly_add_two (m : ℕ) :
    (hierShapePoly (m + 2)).eval (-1) = 0 := by
  rw [hierShapePoly_add_two_eq_integratedLegendre, Polynomial.eval_mul,
    Quadrature.eval_neg_one_integratedLegendre, mul_zero]
@[simp, grind =] theorem eval_one_hierShapePoly_add_two (m : ℕ) :
    (hierShapePoly (m + 2)).eval 1 = 0 := by
  rw [hierShapePoly_add_two_eq_integratedLegendre, Polynomial.eval_mul,
    Quadrature.eval_one_integratedLegendre]; simp

/-- Exact formal derivative `(hierShapePoly (m + 2)).derivative = √((2m + 3)/2) * L_{m + 1}`. -/
@[simp] theorem derivative_hierShapePoly_add_two (m : ℕ) :
    (hierShapePoly (m + 2)).derivative =
      Polynomial.C (Real.sqrt ((2 * (m : ℝ) + 3) / 2)) * legendrePoly (m + 1) := by
  rw [hierShapePoly_add_two_eq_integratedLegendre, Polynomial.derivative_C_mul,
    Quadrature.derivative_integratedLegendre, legendrePoly_def]

/-- Integral representation of the hierarchical Legendre bubble modes on `ℝ`. -/
theorem eval_hierShapePoly_add_two_eq_integral (m : ℕ) (η : ℝ) :
    (hierShapePoly (m + 2)).eval η =
      Real.sqrt ((2 * (m : ℝ) + 3) / 2) * ∫ s in (-1 : ℝ)..η, (legendrePoly (m + 1)).eval s := by
  rw [hierShapePoly_add_two_eq_integratedLegendre, Polynomial.eval_mul, Polynomial.eval_C,
    legendrePoly_def, Quadrature.integral_jacobiPoly_zero_zero_eq_integratedLegendre]

/-- Exact `H^1(-1, 1)`-seminorm orthonormality of all hierarchical bubble derivatives:
`∫_{-1}^1 N'_{m+3}(η) N'_{r+3}(η) dη = δ_{mr}`. -/
theorem integral_deriv_hierShapePoly_orthonormal (m r : ℕ) :
    ∫ η in (-1 : ℝ)..1,
      (hierShapePoly (m + 2)).derivative.eval η * (hierShapePoly (r + 2)).derivative.eval η =
      if m = r then 1 else 0 := by
  simp only [derivative_hierShapePoly_add_two, Polynomial.eval_mul, Polynomial.eval_C,
    legendrePoly_def]
  rw [show (fun η : ℝ ↦
      Real.sqrt ((2 * (m : ℝ) + 3) / 2) * (Polynomial.jacobiPoly ℝ 0 0 (m + 1)).eval η *
        (Real.sqrt ((2 * (r : ℝ) + 3) / 2) * (Polynomial.jacobiPoly ℝ 0 0 (r + 1)).eval η)) =
      fun η : ℝ ↦
        (Real.sqrt ((2 * (m : ℝ) + 3) / 2) * Real.sqrt ((2 * (r : ℝ) + 3) / 2)) *
          ((1 - η) ^ (0 : ℝ) * (1 + η) ^ (0 : ℝ) *
            (Polynomial.jacobiPoly ℝ 0 0 (m + 1)).eval η *
            (Polynomial.jacobiPoly ℝ 0 0 (r + 1)).eval η) from by
      ext η; simp only [Real.rpow_zero, mul_one, one_mul]; ring,
    intervalIntegral.integral_const_mul]
  split_ifs with hmr
  · subst hmr
    have hnorm : ∫ η in (-1 : ℝ)..1, (1 - η) ^ (0 : ℝ) * (1 + η) ^ (0 : ℝ) *
          (Polynomial.jacobiPoly ℝ 0 0 (m + 1)).eval η *
          (Polynomial.jacobiPoly ℝ 0 0 (m + 1)).eval η = 2 / (2 * (m : ℝ) + 3) := by
      have h0 := Polynomial.jacobiNormSq_zero_zero (m + 1)
      rw [Polynomial.jacobiNormSq_def] at h0
      rw [show (fun η : ℝ ↦ (1 - η) ^ (0 : ℝ) * (1 + η) ^ (0 : ℝ) *
            (Polynomial.jacobiPoly ℝ 0 0 (m + 1)).eval η *
            (Polynomial.jacobiPoly ℝ 0 0 (m + 1)).eval η) =
          fun η : ℝ ↦ Polynomial.jacobiWeight 0 0 η *
            (Polynomial.jacobiPoly ℝ 0 0 (m + 1)).eval η ^ 2 by
        ext η; rw [Polynomial.jacobiWeight_def]; ring, h0]
      push_cast; ring
    rw [hnorm, Real.mul_self_sqrt (by positivity)]
    field_simp [(by positivity : 2 * (m : ℝ) + 3 ≠ 0)]
  · rw [Polynomial.integral_jacobiPoly_mul_eq_zero (by norm_num) (by norm_num) (by omega), mul_zero]

/-- Exact `H^1(-1, 1)`-seminorm orthogonality between every bubble mode (`m + 2`) and the two
external linear shape functions `N₁, N₂`. -/
theorem integral_deriv_hierShapePoly_orth_external (m : ℕ) :
    (∫ η in (-1 : ℝ)..1,
        (hierShapePoly (m + 2)).derivative.eval η * (hierShapePoly 0).derivative.eval η = 0) ∧
      (∫ η in (-1 : ℝ)..1,
        (hierShapePoly (m + 2)).derivative.eval η * (hierShapePoly 1).derivative.eval η = 0) := by
  have hvanish : ∀ c : ℝ,
      ∫ η in (-1 : ℝ)..1, (hierShapePoly (m + 2)).derivative.eval η * c = 0 := fun c ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun η _ ↦ ((hierShapePoly (m + 2)).hasDerivAt η).mul_const c)
      (((hierShapePoly (m + 2)).derivative.continuous.mul continuous_const).intervalIntegrable _ _),
      eval_one_hierShapePoly_add_two, eval_neg_one_hierShapePoly_add_two, zero_mul, sub_self]
  exact ⟨by simpa [hierShapePoly_zero, derivative_externalShapePoly₁] using hvanish (-1 / 2),
    by simpa [hierShapePoly_one, derivative_externalShapePoly₂] using hvanish (1 / 2)⟩

/-- Exact `natDegree` of `hierShapePoly (m + 2)` is `m + 2`. -/
@[simp, grind =] theorem natDegree_hierShapePoly_add_two (m : ℕ) :
    (hierShapePoly (m + 2)).natDegree = m + 2 := by
  rw [hierShapePoly_add_two_eq_integratedLegendre,
    Polynomial.natDegree_C_mul (Real.sqrt_pos.mpr (by positivity)).ne',
    Quadrature.natDegree_integratedLegendre]

/-- Degree bound `(hierShapePoly j).degree ≤ j` for all `1 ≤ j`. -/
theorem degree_hierShapePoly_le {j : ℕ} (hj : 1 ≤ j) :
    (hierShapePoly j).degree ≤ (j : WithBot ℕ) := by
  rcases j with _ | _ | m
  · omega
  · exact Polynomial.degree_le_natDegree.trans (by simp [hierShapePoly_one])
  · exact Polynomial.degree_le_natDegree.trans (by rw [natDegree_hierShapePoly_add_two])

/-- Every hierarchical shape polynomial `hierShapePoly j` (`j ≤ d`) lies in
`Polynomial.degreeLE ℝ d` whenever `1 ≤ d`. -/
theorem hierShapePoly_mem_degreeLE {j d : ℕ} (hd : 1 ≤ d) (hjd : j ≤ d) :
    hierShapePoly j ∈ Polynomial.degreeLE ℝ d := by
  rw [Polynomial.mem_degreeLE]
  rcases j with _ | _ | m
  · exact Polynomial.degree_le_natDegree.trans (by
      rw [hierShapePoly_zero, natDegree_externalShapePoly₁]; exact WithBot.coe_le_coe.mpr hd)
  · exact Polynomial.degree_le_natDegree.trans (by
      rw [hierShapePoly_one, natDegree_externalShapePoly₂]; exact WithBot.coe_le_coe.mpr hd)
  · exact (degree_hierShapePoly_le (by omega)).trans (WithBot.coe_le_coe.mpr hjd)

/-- Helper: split a sum over `Fin (d + 1)` (`1 ≤ d`) into indices `0`, `1`, and `m + 2`. -/
private lemma sum_fin_succ_split_two {d : ℕ} (hd : 1 ≤ d) (f : Fin (d + 1) → ℝ) :
    ∑ i : Fin (d + 1), f i =
      f ⟨0, Nat.succ_pos d⟩ + f ⟨1, Nat.succ_lt_succ hd⟩ +
        ∑ m : Fin (d - 1), f ⟨m.val + 2, by have hm := m.isLt; omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

private lemma span_hierShapePoly_zero_one :
    Submodule.span ℝ {hierShapePoly 0, hierShapePoly 1} = Polynomial.degreeLE ℝ 1 := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro p (rfl | rfl)
    · exact hierShapePoly_mem_degreeLE le_rfl (Nat.zero_le 1)
    · exact hierShapePoly_mem_degreeLE le_rfl le_rfl
  · intro p hp
    rw [Polynomial.mem_degreeLE] at hp
    let r : ℝ[X] := p - (Polynomial.C (p.eval (-1)) * hierShapePoly 0 +
      Polynomial.C (p.eval 1) * hierShapePoly 1)
    have hr0 : r = 0 := by
      have hr_deg : r.degree ≤ (1 : WithBot ℕ) := (Polynomial.degree_sub_le _ _).trans (max_le hp
        ((Polynomial.degree_add_le _ _).trans (max_le
          (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp [hierShapePoly_zero]))))
          (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp [hierShapePoly_one])))))))
      by_contra hr_ne
      have hcard : ({-1, 1} : Finset ℝ).card ≤ r.roots.card := Multiset.card_le_card
        ((Multiset.le_iff_subset ({-1, 1} : Finset ℝ).nodup).mpr fun x hx ↦ by
          simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact (Polynomial.mem_roots hr_ne).mpr (by simp [r]))
      have hpair : ({-1, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
      have hdeg := Polynomial.card_roots' r
      have hnat : r.natDegree ≤ 1 := Polynomial.natDegree_le_of_degree_le hr_deg
      omega
    rw [show p = p.eval (-1) • hierShapePoly 0 + p.eval 1 • hierShapePoly 1 by
      simpa [r, Polynomial.smul_eq_C_mul] using sub_eq_zero.mp hr0]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Polynomial linear independence of `hierShapePoly j` on `Fin (d + 1)` for `1 ≤ d`. -/
theorem linearIndependent_hierShapePoly {d : ℕ} (hd : 1 ≤ d) :
    LinearIndependent ℝ (fun j : Fin (d + 1) ↦ hierShapePoly j.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hc_split : ∀ x : ℝ, c ⟨0, Nat.succ_pos d⟩ * (hierShapePoly 0).eval x +
      c ⟨1, Nat.succ_lt_succ hd⟩ * (hierShapePoly 1).eval x + ∑ m : Fin (d - 1),
        c ⟨m.val + 2, by have hm := m.isLt; omega⟩ * (hierShapePoly (m.val + 2)).eval x = 0 :=
    fun x ↦ by
      have hsum : ∑ i : Fin (d + 1), c i * (hierShapePoly i.val).eval x = 0 := by
        simpa [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul] using
          congrArg (Polynomial.eval x) hc
      rwa [sum_fin_succ_split_two hd] at hsum
  have hc0 : c ⟨0, Nat.succ_pos d⟩ = 0 := by
    have h := hc_split (-1)
    have hs : ∑ m : Fin (d - 1), c ⟨m.val + 2, by have hm := m.isLt; omega⟩ *
        (hierShapePoly (m.val + 2)).eval (-1) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [eval_neg_one_hierShapePoly_add_two, mul_zero]
    rw [eval_neg_one_hierShapePoly_zero, eval_neg_one_hierShapePoly_one] at h; linarith
  have hc1 : c ⟨1, Nat.succ_lt_succ hd⟩ = 0 := by
    have h := hc_split 1
    have hs : ∑ m : Fin (d - 1), c ⟨m.val + 2, by have hm := m.isLt; omega⟩ *
        (hierShapePoly (m.val + 2)).eval 1 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [eval_one_hierShapePoly_add_two, mul_zero]
    rw [eval_one_hierShapePoly_zero, eval_one_hierShapePoly_one] at h; linarith
  have hbub : ∑ m : Fin (d - 1),
      c ⟨m.val + 2, by have hm := m.isLt; omega⟩ • hierShapePoly (m.val + 2) = 0 := by
    apply Polynomial.funext; intro x
    have h := hc_split x; rw [hc0, hc1, zero_mul, zero_mul, zero_add, zero_add] at h
    simpa [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul] using h
  have hbub_zero : ∀ m : Fin (d - 1), c ⟨m.val + 2, by have hm := m.isLt; omega⟩ = 0 := by
    have hderiv_sum : ∑ m : Fin (d - 1), c ⟨m.val + 2, by have hm := m.isLt; omega⟩ •
        (hierShapePoly (m.val + 2)).derivative = 0 := by
      simpa [Polynomial.derivative_sum, Polynomial.derivative_smul] using
        congrArg Polynomial.derivative hbub
    intro r
    have hint_zero : ∫ η in (-1 : ℝ)..1, (∑ m : Fin (d - 1),
        c ⟨m.val + 2, by have hm := m.isLt; omega⟩ •
          (hierShapePoly (m.val + 2)).derivative).eval η *
        (hierShapePoly (r.val + 2)).derivative.eval η = 0 := by rw [hderiv_sum]; simp
    rw [show (fun η : ℝ ↦ (∑ m : Fin (d - 1), c ⟨m.val + 2, by have hm := m.isLt; omega⟩ •
          (hierShapePoly (m.val + 2)).derivative).eval η *
        (hierShapePoly (r.val + 2)).derivative.eval η) = fun η : ℝ ↦ ∑ m : Fin (d - 1),
          c ⟨m.val + 2, by have hm := m.isLt; omega⟩ * ((hierShapePoly (m.val + 2)).derivative.eval
            η * (hierShapePoly (r.val + 2)).derivative.eval η) from funext fun η ↦ by
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, intervalIntegral.integral_finsetSum]
      at hint_zero
    · simp_rw [intervalIntegral.integral_const_mul, integral_deriv_hierShapePoly_orthonormal]
        at hint_zero
      rw [Finset.sum_eq_single r] at hint_zero
      · simpa using hint_zero
      · intro m _ hmr; simp [Fin.val_ne_of_ne hmr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · exact fun m _ ↦ (((hierShapePoly (m.val + 2)).derivative.continuous.mul
        (hierShapePoly (r.val + 2)).derivative.continuous).const_mul _).intervalIntegrable _ _
  have hjlt := j.isLt
  rcases Nat.lt_trichotomy j.val 1 with hj0 | hj1 | hj2
  · rw [show j = ⟨0, Nat.succ_pos d⟩ from Fin.ext (by dsimp; omega)]; exact hc0
  · rw [show j = ⟨1, Nat.succ_lt_succ hd⟩ from Fin.ext (by dsimp; exact hj1)]; exact hc1
  · rw [show j = ⟨(j.val - 2) + 2, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hbub_zero ⟨j.val - 2, by omega⟩

/-- Linear independence of `hierShapePoly` on the open master interval `Set.Ioo (-1) 1`. -/
theorem linearIndependent_eval_hierShapePoly_Ioo {d : ℕ} (hd : 1 ≤ d) :
    LinearIndependent ℝ
      (fun j : Fin (d + 1) ↦ fun x : Set.Ioo (-1 : ℝ) 1 ↦ (hierShapePoly j.val).eval x.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hpoly : ∑ i : Fin (d + 1), c i • hierShapePoly i.val = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_)
    simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul] using
      congrFun hc ⟨x, hx⟩
  exact Fintype.linearIndependent_iff.mp (linearIndependent_hierShapePoly hd) c hpoly j

/-- Span of `{hierShapePoly j | j < d + 1}` equals `Polynomial.degreeLE ℝ d` for all `1 ≤ d`. -/
theorem top_le_span_hierShapePoly {d : ℕ} (hd : 1 ≤ d) :
    ⊤ ≤ Submodule.span ℝ (Set.range fun j : Fin (d + 1) ↦
      (⟨hierShapePoly j.val, hierShapePoly_mem_degreeLE hd (Nat.le_of_lt_succ j.isLt)⟩ :
        Polynomial.degreeLE ℝ d)) := by
  have hspan : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      Polynomial.degreeLE ℝ k ≤ Submodule.span ℝ
        ((Polynomial.degreeLE ℝ d).subtype '' Set.range fun j : Fin (d + 1) ↦
          (⟨hierShapePoly j.val, hierShapePoly_mem_degreeLE hd (Nat.le_of_lt_succ j.isLt)⟩ :
            Polynomial.degreeLE ℝ d)) := by
    intro k hk1 hkd; induction k with
    | zero => omega
    | succ k' ih =>
      rcases eq_or_lt_of_le hk1 with hkeq | hkgt
      · obtain rfl : k' = 0 := by omega
        rw [show ((0 + 1 : ℕ) : WithBot ℕ) = (1 : WithBot ℕ) by norm_num,
          ← span_hierShapePoly_zero_one, Submodule.span_le]
        rintro p (rfl | rfl)
        · exact Submodule.subset_span ⟨⟨hierShapePoly 0,
            hierShapePoly_mem_degreeLE hd (by omega)⟩, ⟨⟨0, Nat.succ_pos d⟩, rfl⟩, rfl⟩
        · exact Submodule.subset_span ⟨⟨hierShapePoly 1,
            hierShapePoly_mem_degreeLE hd (by omega)⟩, ⟨⟨1, Nat.succ_lt_succ hd⟩, rfl⟩, rfl⟩
      · have ih' := ih (by omega) (by omega)
        intro p hp; rw [Polynomial.mem_degreeLE] at hp
        let m : ℕ := k' - 1; let Q : ℝ[X] := hierShapePoly (m + 2)
        have hQdeg : Q.natDegree = k' + 1 := by
          change (hierShapePoly (m + 2)).natDegree = k' + 1
          rw [natDegree_hierShapePoly_add_two]; omega
        have hQ_lc : Q.coeff (k' + 1) ≠ 0 := by
          rw [← hQdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr
            fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQdeg; omega
        let a : ℝ := p.coeff (k' + 1) / Q.coeff (k' + 1); let q : ℝ[X] := p - Polynomial.C a * Q
        have hq_deg : q.degree ≤ (k' : WithBot ℕ) := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · have hq_le := (Polynomial.natDegree_sub_le p (Polynomial.C a * Q)).trans
              (max_le (Polynomial.natDegree_le_of_degree_le hp)
                ((Polynomial.natDegree_C_mul_le _ _).trans hQdeg.le))
            have hq_coeff : q.coeff (k' + 1) = 0 := by simp [q, a, div_mul_cancel₀ _ hQ_lc]
            have hq_lt : q.natDegree < k' + 1 := lt_of_le_of_ne hq_le fun heq ↦
              Polynomial.leadingCoeff_ne_zero.mpr hq0
                (by rw [Polynomial.leadingCoeff, heq]; exact hq_coeff)
            rw [Polynomial.degree_eq_natDegree hq0]
            exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hq_lt)
        have hQ_mem : Q ∈ Submodule.span ℝ ((Polynomial.degreeLE ℝ d).subtype '' Set.range
            fun j : Fin (d + 1) ↦ (⟨hierShapePoly j.val, hierShapePoly_mem_degreeLE hd
              (Nat.le_of_lt_succ j.isLt)⟩ : Polynomial.degreeLE ℝ d)) :=
          Submodule.subset_span ⟨⟨Q, hierShapePoly_mem_degreeLE hd (by omega)⟩,
            ⟨⟨m + 2, by omega⟩, rfl⟩, rfl⟩
        rw [show p = q + a • Q by simp [q, Polynomial.smul_eq_C_mul]]
        exact Submodule.add_mem _ (ih' (Polynomial.mem_degreeLE.mpr hq_deg))
          (Submodule.smul_mem _ _ hQ_mem)
  intro x _; have hx := hspan d hd le_rfl x.2; rw [← Submodule.map_span] at hx
  rcases hx with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy

/-- Hierarchical Legendre shape-function basis `(N₁, N₂, N₃, ..., N_{d+1})` of
`Polynomial.degreeLE ℝ d` for every `d ≥ 1`. -/
@[expose] def hierBasisDegreeLE (d : ℕ) (hd : 1 ≤ d) :
    Module.Basis (Fin (d + 1)) ℝ (Polynomial.degreeLE ℝ d) :=
  Module.Basis.mk
    (v := fun j : Fin (d + 1) ↦
      (⟨hierShapePoly j.val, hierShapePoly_mem_degreeLE hd (Nat.le_of_lt_succ j.isLt)⟩ :
        Polynomial.degreeLE ℝ d))
    (LinearIndependent.of_comp (Polynomial.degreeLE ℝ d).subtype
      (linearIndependent_hierShapePoly hd))
    (top_le_span_hierShapePoly hd)
@[simp] theorem coe_hierBasisDegreeLE_apply (d : ℕ) (hd : 1 ≤ d) (j : Fin (d + 1)) :
    ((hierBasisDegreeLE d hd j : Polynomial.degreeLE ℝ d) : ℝ[X]) = hierShapePoly j.val := by
  simp [hierBasisDegreeLE]

/-! ### Section 3: Global 1D `hp`-FEM Function Spaces and 1D de Rham Compatibility -/

/-- Global `C^0` conforming `hp`-FEM DOF index type. -/
abbrev HpConformingDOF (n : ℕ) (d : Fin n → ℕ) : Type := Fin (n + 1) ⊕ (Σ i : Fin n, Fin (d i - 1))
/-- Left-homogeneous (`u(0) = 0`) `C^0` conforming `hp`-FEM DOF index type. -/
abbrev HpHomogLeftDOF (n : ℕ) (d : Fin n → ℕ) : Type := Fin n ⊕ (Σ i : Fin n, Fin (d i - 1))
/-- Broken `L^2` `hp`-FEM DOF index type: `p i + 1` local polynomial DOFs on each element `i`. -/
abbrev HpBrokenDOF (n : ℕ) (p : Fin n → ℕ) : Type := Σ i : Fin n, Fin (p i + 1)

/-- Canonical embedding of left-homogeneous DOFs into full conforming DOFs via `Fin.succ`. -/
@[expose] def homogLeftToConforming {n : ℕ} {d : Fin n → ℕ} :
    HpHomogLeftDOF n d → HpConformingDOF n d := Sum.map Fin.succ id

/-- Extension by zero of left-homogeneous DOF coefficients to full conforming DOF coefficients. -/
@[expose] def extendHomogLeftCoeff {n : ℕ} {d : Fin n → ℕ} :
    (HpHomogLeftDOF n d → ℝ) →ₗ[ℝ] (HpConformingDOF n d → ℝ) where
  toFun c := Sum.elim (Fin.cons 0 (fun j ↦ c (Sum.inl j))) (fun b ↦ c (Sum.inr b))
  map_add' c₁ c₂ := by
    ext x; rcases x with v | b; · exact Fin.cases (by simp) (fun _ ↦ by simp) v
    · simp
  map_smul' r c := by
    ext x; rcases x with v | b; · exact Fin.cases (by simp) (fun _ ↦ by simp) v
    · simp
@[simp] theorem extendHomogLeftCoeff_inl_zero {n : ℕ} {d : Fin n → ℕ}
    (c : HpHomogLeftDOF n d → ℝ) : extendHomogLeftCoeff c (Sum.inl 0) = 0 := rfl
@[simp] theorem extendHomogLeftCoeff_inl_succ {n : ℕ} {d : Fin n → ℕ}
    (c : HpHomogLeftDOF n d → ℝ) (j : Fin n) :
    extendHomogLeftCoeff c (Sum.inl j.succ) = c (Sum.inl j) := rfl
@[simp] theorem extendHomogLeftCoeff_inr {n : ℕ} {d : Fin n → ℕ}
    (c : HpHomogLeftDOF n d → ℝ) (b : Σ i : Fin n, Fin (d i - 1)) :
    extendHomogLeftCoeff c (Sum.inr b) = c (Sum.inr b) := rfl

section HpSpaces
variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

/-- Elementwise local affine hat function clamped to `[-1, 1]` on `ℝ`. -/
def clampedCellHat (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (i : Fin n)
    (rightMode : Bool) (x : ℝ) : ℝ :=
  let η := max (-1 : ℝ) (min (1 : ℝ) ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x))
  if rightMode then externalShape₂ η else externalShape₁ η

private lemma continuous_clampedCellHat (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (i : Fin n) (rightMode : Bool) : Continuous (clampedCellHat hmesh i rightMode) := by
  have hc : Continuous fun x : ℝ ↦ max (-1 : ℝ)
      (min (1 : ℝ) ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)) :=
    continuous_const.max (continuous_const.min
      (continuous_symm_elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)))
  cases rightMode <;> [exact ((continuous_const.sub hc).div_const 2);
    exact ((continuous_const.add hc).div_const 2)]

/-- Continuous piecewise-affine vertex hat function `hpVertexBasis`. -/
def hpVertexBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (v : Fin (n + 1))
    (x : ℝ) : ℝ :=
  if x ≤ nodes v then
    if hv : 0 < v.val then clampedCellHat hmesh ⟨v.val - 1, by omega⟩ true x else 1
  else
    if hv : v.val < n then clampedCellHat hmesh ⟨v.val, hv⟩ false x else 1

/-- Continuity of `hpVertexBasis hmesh v` on all of `ℝ`. -/
theorem continuous_hpVertexBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (v : Fin (n + 1)) : Continuous (hpVertexBasis hmesh v) := by
  let fL : ℝ → ℝ :=
    if hv : 0 < v.val then clampedCellHat hmesh ⟨v.val - 1, by omega⟩ true else fun _ ↦ 1
  let fR : ℝ → ℝ :=
    if hv : v.val < n then clampedCellHat hmesh ⟨v.val, hv⟩ false else fun _ ↦ 1
  have hfL : Continuous fL := by
    dsimp [fL]; split_ifs
    · exact continuous_clampedCellHat hmesh _ true
    · exact continuous_const
  have hfR : Continuous fR := by
    dsimp [fR]; split_ifs
    · exact continuous_clampedCellHat hmesh _ false
    · exact continuous_const
  have hmatch : fL (nodes v) = fR (nodes v) := by
    have hL : fL (nodes v) = 1 := by
      dsimp [fL]; split_ifs with hv
      · let iL : Fin n := ⟨v.val - 1, by omega⟩
        have hsucc : iL.succ = v := Fin.ext (by simp [iL]; omega)
        have hs : (elementAffineEquiv (hmesh.apply_castSucc_lt_succ iL)).symm (nodes v) = 1 := by
          rw [← hsucc]; exact symm_elementAffineEquiv_right _
        simp [clampedCellHat, hs]
      · rfl
    have hR : fR (nodes v) = 1 := by
      dsimp [fR]; split_ifs with hv
      · let iR : Fin n := ⟨v.val, hv⟩
        have hcast : iR.castSucc = v := Fin.ext rfl
        have hs : (elementAffineEquiv (hmesh.apply_castSucc_lt_succ iR)).symm (nodes v) = -1 := by
          rw [← hcast]; exact symm_elementAffineEquiv_left _
        simp [clampedCellHat, hs]
      · rfl
    exact hL.trans hR.symm
  rw [show hpVertexBasis hmesh v = fun x ↦ if x ≤ nodes v then fL x else fR x by
    ext x; dsimp only [hpVertexBasis, fL, fR]; split_ifs <;> rfl]
  exact continuous_if_le continuous_id continuous_const hfL.continuousOn hfR.continuousOn
    fun _ hx ↦ hx ▸ hmatch

/-- Behavior of `hpVertexBasis hmesh v` on `Set.Icc (nodes i.castSucc) (nodes i.succ)`. -/
theorem hpVertexBasis_on_cell (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (v : Fin (n + 1)) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Icc (nodes i.castSucc) (nodes i.succ)) :
    hpVertexBasis hmesh v x =
      if v = i.castSucc then
        externalShape₁ ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)
      else if v = i.succ then
        externalShape₂ ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)
      else 0 := by
  have hη := (symm_elementAffineEquiv_mem_Icc_iff (hmesh.apply_castSucc_lt_succ i) x).mpr hx
  have hclamp : max (-1 : ℝ) (min (1 : ℝ) ((elementAffineEquiv
      (hmesh.apply_castSucc_lt_succ i)).symm x)) =
      (elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x := by
    rw [min_eq_right hη.2, max_eq_right hη.1]
  rcases Nat.lt_trichotomy v.val i.val with hlt | heq | hgt
  · have hne1 : v ≠ i.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hne2 : v ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hnotle : ¬ (x ≤ nodes v) :=
      not_le.mpr ((hmesh.strictMono (Fin.lt_def.mpr (by simp [hlt]))).trans_le hx.1)
    have hvn : v.val < n := lt_trans hlt i.isLt
    have hge_one : (1 : ℝ) ≤
        (elementAffineEquiv (hmesh.apply_castSucc_lt_succ ⟨v.val, hvn⟩)).symm x := by
      have hnode_le : nodes (⟨v.val, hvn⟩ : Fin n).succ ≤ x := (hmesh.isIntervalSubdivision.monotone
        (Fin.le_iff_val_le_val.mpr (by simp; omega))).trans hx.1
      rw [symm_elementAffineEquiv_apply, le_div_iff₀ (sub_pos.mpr (hmesh.apply_castSucc_lt_succ _))]
      linarith
    simp only [hpVertexBasis, clampedCellHat, hnotle, ↓reduceIte, hvn, ↓reduceDIte, hne1, hne2,
      Bool.false_eq_true, min_eq_left hge_one, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      externalShape₁_one]
  · obtain rfl : v = i.castSucc := Fin.ext heq; rw [ite_eq_left rfl]
    by_cases hx0 : x ≤ nodes i.castSucc
    · obtain rfl : x = nodes i.castSucc := le_antisymm hx0 hx.1
      simp only [hpVertexBasis, clampedCellHat, le_rfl, ↓reduceIte, symm_elementAffineEquiv_left]
      split_ifs with hv0
      · let iL : Fin n := ⟨i.castSucc.val - 1, by omega⟩
        have hsucc : iL.succ = i.castSucc := Fin.ext (by simp [iL]; omega)
        have hs : (elementAffineEquiv (hmesh.apply_castSucc_lt_succ iL)).symm
            (nodes i.castSucc) = 1 := by rw [← hsucc]; exact symm_elementAffineEquiv_right _
        rw [hs]; norm_num
      · norm_num
    · simp only [hpVertexBasis, clampedCellHat, hx0, ↓reduceIte, Fin.val_castSucc, i.isLt,
        ↓reduceDIte, Bool.false_eq_true, hclamp]
  · have hne1 : v ≠ i.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    rcases eq_or_lt_of_le (by omega : i.val + 1 ≤ v.val) with heq2 | hgt2
    · obtain rfl : v = i.succ := Fin.ext heq2.symm
      simp only [hpVertexBasis, clampedCellHat, hx.2, ↓reduceIte, hne1, Fin.val_succ,
        Nat.zero_lt_succ, ↓reduceDIte, hclamp]
    · have hne2 : v ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      have hxle : x ≤ nodes v :=
        hx.2.trans (hmesh.strictMono (Fin.lt_def.mpr (by simp [hgt2]))).le
      have hle_neg_one : (elementAffineEquiv (hmesh.apply_castSucc_lt_succ
          ⟨v.val - 1, by omega⟩)).symm x ≤ -1 := by
        have hle_node : x ≤ nodes (⟨v.val - 1, by omega⟩ : Fin n).castSucc := hx.2.trans
          (hmesh.isIntervalSubdivision.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega)))
        rw [symm_elementAffineEquiv_apply,
          div_le_iff₀ (sub_pos.mpr (hmesh.apply_castSucc_lt_succ _))]; linarith
      simp only [hpVertexBasis, clampedCellHat, hxle, ↓reduceIte, (by omega : 0 < v.val),
        ↓reduceDIte, hne1, hne2, min_eq_right (hle_neg_one.trans (by norm_num : (-1 : ℝ) ≤ 1)),
        max_eq_left hle_neg_one, externalShape₂_neg_one]

/-- Kronecker-delta nodal property `hpVertexBasis hmesh v (nodes w) = if v = w then 1 else 0`. -/
theorem hpVertexBasis_node (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (v w : Fin (n + 1)) : hpVertexBasis hmesh v (nodes w) = if v = w then 1 else 0 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) w
  · let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hi : Fin.last n = iLast.succ := Fin.ext (by simp [iLast]; omega)
    have hmem : nodes (Fin.last n) ∈ Set.Icc (nodes iLast.castSucc) (nodes iLast.succ) := by
      rw [hi]; exact ⟨(hmesh.apply_castSucc_lt_succ iLast).le, le_rfl⟩
    rw [hpVertexBasis_on_cell hmesh v iLast hmem, hi, symm_elementAffineEquiv_right]
    by_cases hvi : v = iLast.castSucc
    · subst hvi; simp [(Fin.castSucc_lt_succ : iLast.castSucc < iLast.succ).ne]
    · by_cases hvl : v = iLast.succ
      · subst hvl; simp [(Fin.castSucc_lt_succ : iLast.castSucc < iLast.succ).ne']
      · simp [hvi, hvl]
  · rw [hpVertexBasis_on_cell hmesh v i ⟨le_rfl, (hmesh.apply_castSucc_lt_succ i).le⟩,
      symm_elementAffineEquiv_left]
    by_cases hvi : v = i.castSucc
    · subst hvi; simp
    · by_cases hvs : v = i.succ <;> simp [hvi, hvs]

/-- Global `C^0` hierarchical bubble shape function supported on `[nodes i.castSucc, nodes i.succ]`.
-/
def hpBubbleBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (i : Fin n) (m : Fin (d i - 1)) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (nodes i.castSucc) (nodes i.succ) then
    (hierShapePoly (m.val + 2)).eval
      ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)
  else 0

/-- Continuity of `hpBubbleBasis` on all of `ℝ`. -/
theorem continuous_hpBubbleBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (i : Fin n) (m : Fin (d i - 1)) :
    Continuous (hpBubbleBasis hmesh d i m) := by
  let hlt := hmesh.apply_castSucc_lt_succ i
  let g : ℝ → ℝ := fun x ↦ (hierShapePoly (m.val + 2)).eval ((elementAffineEquiv hlt).symm x)
  have hfr : ∀ x ∈ frontier (Set.Icc (nodes i.castSucc) (nodes i.succ)), g x = 0 := fun x hx ↦ by
    rw [frontier_Icc hlt.le] at hx
    rcases hx with rfl | rfl
    · simp only [g, symm_elementAffineEquiv_left, eval_neg_one_hierShapePoly_add_two]
    · simp only [g, symm_elementAffineEquiv_right, eval_one_hierShapePoly_add_two]
  exact ((hierShapePoly (m.val + 2)).continuous.comp
    (continuous_symm_elementAffineEquiv hlt)).piecewise hfr continuous_const

/-- Vanishing of `hpBubbleBasis` outside `(nodes i.castSucc, nodes i.succ)`. -/
theorem hpBubbleBasis_eq_zero_of_not_mem_Ioo (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (i : Fin n) (m : Fin (d i - 1)) {x : ℝ}
    (hx : x ∉ Set.Ioo (nodes i.castSucc) (nodes i.succ)) :
    hpBubbleBasis hmesh d i m x = 0 := by
  dsimp only [hpBubbleBasis]; split_ifs with hIcc
  · rcases eq_or_lt_of_le hIcc.1 with rfl | hx1
    · rw [symm_elementAffineEquiv_left, eval_neg_one_hierShapePoly_add_two]
    · rcases eq_or_lt_of_le hIcc.2 with rfl | hx2
      · rw [symm_elementAffineEquiv_right, eval_one_hierShapePoly_add_two]
      · exact absurd ⟨hx1, hx2⟩ hx
  · rfl

/-- Vanishing of `hpBubbleBasis` at all mesh vertices `nodes v`. -/
theorem hpBubbleBasis_node (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (i : Fin n) (m : Fin (d i - 1)) (v : Fin (n + 1)) :
    hpBubbleBasis hmesh d i m (nodes v) = 0 := by
  refine hpBubbleBasis_eq_zero_of_not_mem_Ioo hmesh d i m fun hv ↦ ?_
  have h1 := Fin.lt_def.mp (hmesh.strictMono.lt_iff_lt.mp hv.1)
  have h2 := Fin.lt_def.mp (hmesh.strictMono.lt_iff_lt.mp hv.2)
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega

/-- Global `C^0` conforming `hp`-FEM basis indexed by `HpConformingDOF n d`. -/
@[expose]
def hpConformingBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ) :
    HpConformingDOF n d → ℝ → ℝ
  | Sum.inl v => hpVertexBasis hmesh v
  | Sum.inr ⟨i, m⟩ => hpBubbleBasis hmesh d i m

/-- Continuity of every conforming `hp`-FEM basis function on `ℝ`. -/
theorem continuous_hpConformingBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (α : HpConformingDOF n d) : Continuous (hpConformingBasis hmesh d α) := by
  rcases α with v | ⟨i, m⟩
  · exact continuous_hpVertexBasis hmesh v
  · exact continuous_hpBubbleBasis hmesh d i m

/-- Linear evaluation map `(HpConformingDOF n d → ℝ) →ₗ[ℝ] (ℝ → ℝ)` for `V_h`. -/
@[expose]
def hpConformingEval (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ) :
    (HpConformingDOF n d → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun c x := ∑ α : HpConformingDOF n d, c α * hpConformingBasis hmesh d α x
  map_add' c₁ c₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem hpConformingEval_apply
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) (x : ℝ) :
    hpConformingEval hmesh d c x =
      ∑ α : HpConformingDOF n d, c α * hpConformingBasis hmesh d α x := rfl

/-- Global continuity of any function in the conforming `hp`-FEM space. -/
theorem continuous_hpConformingEval (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) :
    Continuous (hpConformingEval hmesh d c) :=
  continuous_finsetSum _ fun α _ ↦ continuous_const.mul (continuous_hpConformingBasis hmesh d α)

/-- Nodal evaluation of `hpConformingEval` extracts the vertex coefficient `c (Sum.inl v)`. -/
theorem hpConformingEval_node (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) (v : Fin (n + 1)) :
    hpConformingEval hmesh d c (nodes v) = c (Sum.inl v) := by
  rw [hpConformingEval_apply, Fintype.sum_sum_type]
  have hbub : ∑ b : (Σ i : Fin n, Fin (d i - 1)),
      c (Sum.inr b) * hpConformingBasis hmesh d (Sum.inr b) (nodes v) = 0 :=
    Finset.sum_eq_zero fun ⟨i, m⟩ _ ↦ by simp [hpConformingBasis, hpBubbleBasis_node]
  rw [hbub, add_zero, Finset.sum_eq_single v]
  · simp [hpConformingBasis, hpVertexBasis_node hn]
  · intro w _ hwv; rw [hpConformingBasis, hpVertexBasis_node hn]
    split_ifs with h
    · exact absurd h hwv
    · exact mul_zero _
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Left boundary value `hpConformingEval hmesh d (extendHomogLeftCoeff c) 0 = 0`. -/
theorem hpConformingEval_extendHomogLeftCoeff_zero (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) :
    hpConformingEval hmesh d (extendHomogLeftCoeff c) 0 = 0 := by
  conv_lhs => rw [← hmesh.isIntervalSubdivision.apply_zero]
  rw [hpConformingEval_node hn hmesh d _ 0, extendHomogLeftCoeff_inl_zero]

/-- Explicit local polynomial expansion of `hpConformingEval hmesh d c` on element `i`. -/
theorem hpConformingEval_on_cell (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Icc (nodes i.castSucc) (nodes i.succ)) :
    hpConformingEval hmesh d c x =
      let η := (elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x
      c (Sum.inl i.castSucc) * externalShape₁ η +
        c (Sum.inl i.succ) * externalShape₂ η +
        ∑ m : Fin (d i - 1), c (Sum.inr ⟨i, m⟩) * (hierShapePoly (m.val + 2)).eval η := by
  rw [hpConformingEval_apply, Fintype.sum_sum_type]
  have hne_cs : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hvert : ∑ v : Fin (n + 1), c (Sum.inl v) * hpVertexBasis hmesh v x =
      c (Sum.inl i.castSucc) *
          externalShape₁ ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x) +
        c (Sum.inl i.succ) *
          externalShape₂ ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_cs.symm, Finset.mem_univ i.succ⟩)]
    have hrest : ∑ v ∈ (Finset.univ.erase i.castSucc).erase i.succ,
        c (Sum.inl v) * hpVertexBasis hmesh v x = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hv; rw [hpVertexBasis_on_cell hmesh v i hx]
        split_ifs with h1 h2
        · exact absurd h1 hv.2.1
        · exact absurd h2 hv.1
        · exact mul_zero _
    rw [hrest, add_zero, hpVertexBasis_on_cell hmesh i.castSucc i hx,
      hpVertexBasis_on_cell hmesh i.succ i hx]; simp [hne_cs.symm]
  have hbub : ∑ b : (Σ j : Fin n, Fin (d j - 1)), c (Sum.inr b) * hpBubbleBasis hmesh d b.1 b.2 x =
      ∑ m : Fin (d i - 1), c (Sum.inr ⟨i, m⟩) * (hierShapePoly (m.val + 2)).eval
        ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun m _ ↦ by simp [hpBubbleBasis, hx]
    · intro j _ hji; refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hnot : x ∉ Set.Ioo (nodes j.castSucc) (nodes j.succ) := fun hxj ↦ by
        have h1 := Fin.lt_def.mp (hmesh.strictMono.lt_iff_lt.mp (hxj.1.trans_le hx.2))
        have h2 := Fin.lt_def.mp (hmesh.strictMono.lt_iff_lt.mp (hx.1.trans_lt hxj.2))
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; exact hji (Fin.ext (by omega))
      rw [hpBubbleBasis_eq_zero_of_not_mem_Ioo hmesh d j m hnot, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change ∑ v : Fin (n + 1), c (Sum.inl v) * hpVertexBasis hmesh v x +
      ∑ b : (Σ j : Fin n, Fin (d j - 1)), c (Sum.inr b) * hpBubbleBasis hmesh d b.1 b.2 x = _
  rw [hvert, hbub]

/-- Elementwise local polynomial derivative of `hpConformingEval hmesh d c`. -/
def hpConformingCellDerivPoly (nodes : Fin (n + 1) → ℝ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) (i : Fin n) : ℝ[X] :=
  Polynomial.C (2 / (nodes i.succ - nodes i.castSucc)) *
    (Polynomial.C (c (Sum.inl i.castSucc)) * externalShapePoly₁.derivative +
      Polynomial.C (c (Sum.inl i.succ)) * externalShapePoly₂.derivative +
      ∑ m : Fin (d i - 1),
        Polynomial.C (c (Sum.inr ⟨i, m⟩)) * (hierShapePoly (m.val + 2)).derivative)

/-- Global elementwise derivative of `hpConformingEval hmesh d c` on `(0, ℓ)`. -/
def hpConformingDeriv (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioc 0 ℓ then
    let i := (hmesh.isIntervalSubdivision.existsUnique_mem_Ioc hx).choose
    (hpConformingCellDerivPoly nodes d c i).eval
      ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)
  else 0

/-- Exact formula for `hpConformingDeriv` on `(nodes i.castSucc, nodes i.succ)`. -/
theorem hpConformingDeriv_on_Ioo (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Ioo (nodes i.castSucc) (nodes i.succ)) :
    hpConformingDeriv hmesh d c x =
      (hpConformingCellDerivPoly nodes d c i).eval
        ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x) := by
  have hx_ioc : x ∈ Set.Ioc 0 ℓ :=
    ⟨(hmesh.isIntervalSubdivision.mem_Icc i.castSucc).1.trans_lt hx.1,
      hx.2.le.trans (hmesh.isIntervalSubdivision.mem_Icc i.succ).2⟩
  dsimp only [hpConformingDeriv]
  rw [dite_eq_left hx_ioc,
    (hmesh.isIntervalSubdivision.existsUnique_mem_Ioc hx_ioc).choose_spec.2 i
      (Set.Ioo_subset_Ioc_self hx)]

/-- On each open element `(nodes i.castSucc, nodes i.succ)`, `hpConformingEval hmesh d c` has
classical derivative `hpConformingDeriv hmesh d c`. -/
theorem hasDerivAt_hpConformingEval_on_Ioo (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Ioo (nodes i.castSucc) (nodes i.succ)) :
    HasDerivAt (hpConformingEval hmesh d c) (hpConformingDeriv hmesh d c x) x := by
  let hlt := hmesh.apply_castSucc_lt_succ i
  let P : ℝ[X] := Polynomial.C (c (Sum.inl i.castSucc)) * externalShapePoly₁ +
    Polynomial.C (c (Sum.inl i.succ)) * externalShapePoly₂ +
    ∑ m : Fin (d i - 1), Polynomial.C (c (Sum.inr ⟨i, m⟩)) * hierShapePoly (m.val + 2)
  have hP_eval : ∀ y ∈ Set.Ioo (nodes i.castSucc) (nodes i.succ),
      hpConformingEval hmesh d c y = P.eval ((elementAffineEquiv hlt).symm y) := fun y hy ↦ by
    rw [hpConformingEval_on_cell hmesh d c i (Set.Ioo_subset_Icc_self hy)]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, eval_externalShapePoly₁, eval_externalShapePoly₂]
  have hd_P : HasDerivAt (fun y ↦ P.eval ((elementAffineEquiv hlt).symm y))
      (hpConformingDeriv hmesh d c x) x := by
    have hcomp := (P.hasDerivAt ((elementAffineEquiv hlt).symm x)).comp x
      (hasDerivAt_symm_elementAffineEquiv hlt x)
    rw [hpConformingDeriv_on_Ioo hmesh d c i hx]
    have hderiv_eq : P.derivative * Polynomial.C (2 / (nodes i.succ - nodes i.castSucc)) =
        hpConformingCellDerivPoly nodes d c i := by
      simp only [P, hpConformingCellDerivPoly, Polynomial.derivative_add, Polynomial.derivative_sum,
        Polynomial.derivative_C_mul]; ring
    exact hcomp.congr_deriv (by rw [← hderiv_eq, Polynomial.eval_mul, Polynomial.eval_C])
  exact hd_P.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hP_eval)

/-- Continuity of the local polynomial derivative on the closed element `i`. -/
theorem continuousOn_hpConformingDeriv_cell (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) (i : Fin n) :
    ContinuousOn (fun x ↦ (hpConformingCellDerivPoly nodes d c i).eval
      ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x))
      (Set.Icc (nodes i.castSucc) (nodes i.succ)) :=
  ((hpConformingCellDerivPoly nodes d c i).continuous.comp
    (continuous_symm_elementAffineEquiv (hmesh.apply_castSucc_lt_succ i))).continuousOn

/-- Cell-level interval integrability of `hpConformingDeriv`. -/
theorem intervalIntegrable_hpConformingDeriv_cell
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) (i : Fin n) :
    IntervalIntegrable (hpConformingDeriv hmesh d c) volume (nodes i.castSucc) (nodes i.succ) := by
  refine ((continuousOn_hpConformingDeriv_cell hmesh d c i).intervalIntegrable_of_Icc
    (hmesh.apply_castSucc_lt_succ i).le).congr_ae ?_
  have hsing : ∀ᵐ x ∂volume, x ≠ nodes i.succ := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hsing] with x hne hx
  rw [Set.uIoc_of_le (hmesh.apply_castSucc_lt_succ i).le] at hx
  exact (hpConformingDeriv_on_Ioo hmesh d c i ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩).symm

/-- Global interval integrability of `hpConformingDeriv` on `0..ℓ`. -/
theorem intervalIntegrable_hpConformingDeriv
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) :
    IntervalIntegrable (hpConformingDeriv hmesh d c) volume 0 ℓ := by
  let g : ℕ → ℝ := fun k ↦ if hk : k ≤ n then nodes ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hint := IntervalIntegrable.trans_iterate_Ico (μ := volume) (f := hpConformingDeriv hmesh d c)
    (a := g) (Nat.zero_le n) fun i hi ↦ by
      have hi1 : i < n := (Set.mem_Ico.mp hi).2
      rw [show g i = nodes (⟨i, hi1⟩ : Fin n).castSucc by
            dsimp [g]; split_ifs with h <;> [rfl; omega],
        show g (i + 1) = nodes (⟨i, hi1⟩ : Fin n).succ by
            dsimp [g]; split_ifs with h <;> [rfl; omega]]
      exact intervalIntegrable_hpConformingDeriv_cell hmesh d c ⟨i, hi1⟩
  rwa [show g 0 = 0 by dsimp [g]; exact hmesh.isIntervalSubdivision.apply_zero,
    show g n = ℓ by dsimp [g]; rw [dite_eq_left_of_eq_true (eq_true le_rfl)]
                    exact hmesh.isIntervalSubdivision.apply_last] at hint

/-- Square-integrability (`MemLp · 2`) of `hpConformingDeriv` on `Set.Ioo 0 ℓ`. -/
theorem memLp_hpConformingDeriv (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) :
    MemLp (hpConformingDeriv hmesh d c) 2 (volume.restrict (Set.Ioo 0 ℓ)) := by
  have hcell : ∀ i : Fin n, MemLp (hpConformingDeriv hmesh d c) 2
      (volume.restrict (Set.Ioc (nodes i.castSucc) (nodes i.succ))) := fun i ↦ by
    refine ((continuousOn_hpConformingDeriv_cell hmesh d c i).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self 2).ae_eq ?_
    have hsing : ∀ᵐ x ∂volume, x ≠ nodes i.succ := by rw [ae_iff]; simp
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hsing] with x hne hx
    exact (hpConformingDeriv_on_Ioo hmesh d c i ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩).symm
  have hunion : ∀ s : Finset (Fin n), MemLp (hpConformingDeriv hmesh d c) 2
      (volume.restrict (⋃ i ∈ s, Set.Ioc (nodes i.castSucc) (nodes i.succ))) := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty]
      exact memLp_measure_zero
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ((hcell i).add_measure ih).mono_measure (Measure.restrict_union_le _ _)
  have hres := hunion Finset.univ
  rw [show (⋃ i ∈ (Finset.univ : Finset (Fin n)), Set.Ioc (nodes i.castSucc) (nodes i.succ)) =
      ⋃ i : Fin n, Set.Ioc (nodes i.castSucc) (nodes i.succ) by simp] at hres
  exact hres.mono_measure (Measure.restrict_mono (by
    rw [hmesh.isIntervalSubdivision.iUnion_Ioc_castSucc_succ]
    exact Set.Ioo_subset_Ioc_self) le_rfl)

/-- Fundamental theorem of calculus primitive identity for `hpConformingEval` on `[0, ℓ]`. -/
theorem hpConformingEval_eq_primitive (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) :
    ∀ x ∈ Set.Icc 0 ℓ,
      hpConformingEval hmesh d c x =
        hpConformingEval hmesh d c 0 + ∫ s in (0 : ℝ)..x, hpConformingDeriv hmesh d c s := by
  intro x hx
  have hint_0x := (intervalIntegrable_hpConformingDeriv hmesh d c).mono_set
    (by rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hmesh.isIntervalSubdivision.le]
        exact Set.Icc_subset_Icc_right hx.2)
  have hd_off : ∀ t ∈ Set.Ioo 0 x \ Set.range nodes,
      HasDerivAt (hpConformingEval hmesh d c) (hpConformingDeriv hmesh d c t) t := by
    intro t ⟨ht, ht_range⟩
    obtain ⟨i, hi, -⟩ :=
      hmesh.isIntervalSubdivision.existsUnique_mem_Ioc ⟨ht.1, ht.2.le.trans hx.2⟩
    exact hasDerivAt_hpConformingEval_on_Ioo hmesh d c i
      ⟨hi.1, lt_of_le_of_ne hi.2 fun hEq ↦ ht_range ⟨i.succ, hEq.symm⟩⟩
  linarith [MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (hpConformingEval hmesh d c) (hpConformingDeriv hmesh d c) hx.1 (Set.countable_range nodes)
    (continuous_hpConformingEval hmesh d c).continuousOn hd_off hint_0x]

/-- Broken `L^2` `hp`-FEM basis indexed by `HpBrokenDOF n p` with Legendre polynomials. -/
@[expose] def hpBrokenBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : Fin n → ℕ) :
    HpBrokenDOF n p → ℝ → ℝ
  | ⟨i, j⟩ => Set.indicator (Set.Ioo (nodes i.castSucc) (nodes i.succ))
      fun x ↦ (legendrePoly j.val).eval
        ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)

/-- Linear evaluation map `(HpBrokenDOF n p → ℝ) →ₗ[ℝ] (ℝ → ℝ)` for the broken `L^2` space. -/
@[expose] def hpBrokenEval (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : Fin n → ℕ) :
    (HpBrokenDOF n p → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun c x := ∑ α : HpBrokenDOF n p, c α * hpBrokenBasis hmesh p α x
  map_add' c₁ c₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem hpBrokenEval_apply (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : Fin n → ℕ) (c : HpBrokenDOF n p → ℝ) (x : ℝ) :
    hpBrokenEval hmesh p c x = ∑ α : HpBrokenDOF n p, c α * hpBrokenBasis hmesh p α x := rfl

/-- Elementwise restriction of `hpBrokenEval hmesh p c` to
`Set.Ioo (nodes i.castSucc) (nodes i.succ)`. -/
theorem hpBrokenEval_on_Ioo (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : Fin n → ℕ)
    (c : HpBrokenDOF n p → ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Ioo (nodes i.castSucc) (nodes i.succ)) :
    hpBrokenEval hmesh p c x = ∑ j : Fin (p i + 1), c ⟨i, j⟩ *
      (legendrePoly j.val).eval ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x) := by
  rw [hpBrokenEval_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [hpBrokenBasis, Set.indicator_of_mem hx]
  · intro i' _ hi'; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hpBrokenBasis, Set.indicator_of_notMem (Set.disjoint_right.1
      (Order.pairwiseDisjoint_Ioo_castSucc_succ hmesh.isIntervalSubdivision.monotone
        trivial trivial hi') hx)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `MemLp · 2` integrability of `hpBrokenEval hmesh p c` on `Set.Ioo 0 ℓ`. -/
theorem memLp_hpBrokenEval (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : Fin n → ℕ)
    (c : HpBrokenDOF n p → ℝ) :
    MemLp (hpBrokenEval hmesh p c) 2 (volume.restrict (Set.Ioo 0 ℓ)) := by
  refine memLp_finsetSum Finset.univ fun ⟨i, j⟩ _ ↦ ?_
  have hm : MemLp (fun x ↦ (legendrePoly j.val).eval
      ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)) 2
      (volume.restrict (Set.Ioo (nodes i.castSucc) (nodes i.succ))) :=
    ((legendrePoly j.val).continuous.comp
      (continuous_symm_elementAffineEquiv (hmesh.apply_castSucc_lt_succ i))).continuousOn
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Set.Ioo_subset_Icc_self 2
  exact (((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hm).mono_measure
    Measure.restrict_le_self).const_mul _

/-- `L^2(0, ℓ)` nondegeneracy of the broken `hp`-FEM basis for arbitrary polynomial degrees `p`:
`∫_0^ℓ (hpBrokenEval hmesh p c x)^2 dx = 0 ↔ c = 0`. -/
theorem integral_sq_hpBrokenEval_eq_zero_iff (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : Fin n → ℕ) (c : HpBrokenDOF n p → ℝ) :
    ∫ x in Set.Ioo 0 ℓ, (hpBrokenEval hmesh p c x) ^ 2 = 0 ↔ c = 0 := by
  constructor
  · intro hint
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (memLp_hpBrokenEval hmesh p c).integrable_sq).mp hint
    ext ⟨i, j⟩
    have hae_cell := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo
      (hmesh.isIntervalSubdivision.mem_Icc i.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc i.succ).2) hae0
    have hcont_cell : ContinuousOn (fun x ↦ ∑ k : Fin (p i + 1), c ⟨i, k⟩ *
        (legendrePoly k.val).eval ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x))
        (Set.Ioo (nodes i.castSucc) (nodes i.succ)) := continuousOn_finsetSum _ fun k _ ↦
      continuousOn_const.mul ((legendrePoly k.val).continuous.comp
        (continuous_symm_elementAffineEquiv (hmesh.apply_castSucc_lt_succ i))).continuousOn
    have hzero_on_Ioo := MeasureTheory.Measure.eqOn_open_of_ae_eq (by
      filter_upwards [hae_cell, ae_restrict_mem measurableSet_Ioo] with x hx_sq hx_ioo
      have hsq : (hpBrokenEval hmesh p c x) ^ 2 = 0 := hx_sq
      rw [← hpBrokenEval_on_Ioo hmesh p c i hx_ioo]; exact sq_eq_zero_iff.mp hsq :
        (fun x ↦ ∑ k : Fin (p i + 1), c ⟨i, k⟩ * (legendrePoly k.val).eval
          ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x)) =ᵐ[
          volume.restrict (Set.Ioo (nodes i.castSucc) (nodes i.succ))] 0)
      isOpen_Ioo hcont_cell continuousOn_const
    have hmaster : ∑ k : Fin (p i + 1), c ⟨i, k⟩ • (fun η : Set.Ioo (-1 : ℝ) 1 ↦
        (legendrePoly k.val).eval η.val) = 0 := by
      ext η
      have hx_mem : elementMap (nodes i.castSucc) (nodes i.succ) η.val ∈
          Set.Ioo (nodes i.castSucc) (nodes i.succ) := by
        rw [← image_elementMap_Ioo (hmesh.apply_castSucc_lt_succ i)]; exact ⟨η.val, η.2, rfl⟩
      have h0 := hzero_on_Ioo hx_mem
      dsimp only at h0; rw [symm_elementAffineEquiv_elementMap] at h0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    exact Fintype.linearIndependent_iff.mp (linearIndependent_eval_legendrePoly_Ioo (p i))
      (fun k ↦ c ⟨i, k⟩) hmaster j
  · rintro rfl; simp

/-- `L^2(0, ℓ)` nondegeneracy of the global `C^0` conforming `hp`-FEM space when `∀ i, 1 ≤ d i`:
`∫_0^ℓ (hpConformingEval hmesh d c x)^2 dx = 0 ↔ c = 0`. -/
theorem integral_sq_hpConformingEval_eq_zero_iff (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) (c : HpConformingDOF n d → ℝ) :
    ∫ x in Set.Ioo 0 ℓ, (hpConformingEval hmesh d c x) ^ 2 = 0 ↔ c = 0 := by
  constructor
  · intro hint
    have hcont := continuous_hpConformingEval hmesh d c
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Set.Ioo_subset_Icc_self 2).integrable_sq).mp hint
    have hzero_Ioo := MeasureTheory.Measure.eqOn_open_of_ae_eq (by
      filter_upwards [hae0] with x hx; exact sq_eq_zero_iff.mp hx :
        hpConformingEval hmesh d c =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0)
      isOpen_Ioo hcont.continuousOn continuousOn_const
    have hzero_Icc : ∀ x ∈ Set.Icc 0 ℓ, hpConformingEval hmesh d c x = 0 := fun x hx ↦
      hzero_Ioo.closure hcont continuous_const
        (by rw [closure_Ioo (hmesh.lt_of_pos hn).ne]; exact hx)
    have hzero_v : ∀ v : Fin (n + 1), c (Sum.inl v) = 0 := fun v ↦ by
      rw [← hpConformingEval_node hn hmesh d c v]
      exact hzero_Icc (nodes v) (hmesh.isIntervalSubdivision.mem_Icc v)
    have hzero_b : ∀ i : Fin n, ∀ m : Fin (d i - 1), c (Sum.inr ⟨i, m⟩) = 0 := fun i m ↦ by
      have hcell : ∀ η ∈ Set.Ioo (-1 : ℝ) 1,
          ∑ r : Fin (d i - 1), c (Sum.inr ⟨i, r⟩) * (hierShapePoly (r.val + 2)).eval η = 0 := by
        intro η hη; let x := elementMap (nodes i.castSucc) (nodes i.succ) η
        have hx_ioo : x ∈ Set.Ioo (nodes i.castSucc) (nodes i.succ) := by
          dsimp [x]; rw [← image_elementMap_Ioo (hmesh.apply_castSucc_lt_succ i)]
          exact ⟨η, hη, rfl⟩
        have hx0 := hzero_Icc x ⟨(hmesh.isIntervalSubdivision.mem_Icc i.castSucc).1.trans
          hx_ioo.1.le, hx_ioo.2.le.trans (hmesh.isIntervalSubdivision.mem_Icc i.succ).2⟩
        rw [hpConformingEval_on_cell hmesh d c i (Set.Ioo_subset_Icc_self hx_ioo),
          hzero_v i.castSucc, hzero_v i.succ] at hx0
        dsimp only [x] at hx0
        rw [symm_elementAffineEquiv_elementMap, zero_mul, zero_mul, add_zero, zero_add] at hx0
        exact hx0
      let coeff : Fin (d i + 1) → ℝ := fun k ↦
        if hk : 2 ≤ k.val then c (Sum.inr ⟨i, ⟨k.val - 2, by have := k.isLt; omega⟩⟩) else 0
      have hpoly_eval : ∑ k : Fin (d i + 1), coeff k •
          (fun η : Set.Ioo (-1 : ℝ) 1 ↦ (hierShapePoly k.val).eval η.val) = 0 := by
        ext η
        have hsplit : ∑ k : Fin (d i + 1), coeff k * (hierShapePoly k.val).eval η.val =
            ∑ r : Fin (d i - 1), c (Sum.inr ⟨i, r⟩) * (hierShapePoly (r.val + 2)).eval η.val := by
          rw [sum_fin_succ_split_two (hd i)]
          simp only [show coeff ⟨0, Nat.succ_pos (d i)⟩ = 0 by simp [coeff],
            show coeff ⟨1, Nat.succ_lt_succ (hd i)⟩ = 0 by simp [coeff], zero_mul, zero_add]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [coeff, show 2 ≤ r.val + 2 by omega]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsplit] using hcell η.val η.2
      have hk_zero := Fintype.linearIndependent_iff.mp
        (linearIndependent_eval_hierShapePoly_Ioo (hd i)) coeff hpoly_eval
        ⟨m.val + 2, by have := m.isLt; omega⟩
      simpa [coeff, show (2 : ℕ) ≤ m.val + 2 by omega] using hk_zero
    ext α; rcases α with v | ⟨i, m⟩ <;> [exact hzero_v v; exact hzero_b i m]
  · rintro rfl; simp

/-- Entrywise formula for `hpHomogDerivMap` using `Fin.cases` on `Fin (d i - 1 + 1)`. -/
@[expose]
def hpHomogDerivEntry (nodes : Fin (n + 1) → ℝ) (d : Fin n → ℕ) (c : HpHomogLeftDOF n d → ℝ) :
    HpBrokenDOF n (fun i ↦ d i - 1) → ℝ
  | ⟨i, j⟩ =>
    let c' := extendHomogLeftCoeff c
    let h_i := nodes i.succ - nodes i.castSucc
    Fin.cases ((c' (Sum.inl i.succ) - c' (Sum.inl i.castSucc)) / h_i)
      (fun m ↦ (2 / h_i) * Real.sqrt ((2 * (m.val : ℝ) + 3) / 2) * c (Sum.inr ⟨i, m⟩)) j
@[simp] theorem hpHomogDerivEntry_zero (nodes : Fin (n + 1) → ℝ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) (i : Fin n) :
    hpHomogDerivEntry nodes d c ⟨i, 0⟩ =
      (extendHomogLeftCoeff c (Sum.inl i.succ) - extendHomogLeftCoeff c (Sum.inl i.castSucc)) /
        (nodes i.succ - nodes i.castSucc) := rfl
@[simp] theorem hpHomogDerivEntry_succ (nodes : Fin (n + 1) → ℝ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) (i : Fin n) (m : Fin (d i - 1)) :
    hpHomogDerivEntry nodes d c ⟨i, m.succ⟩ =
      (2 / (nodes i.succ - nodes i.castSucc)) * Real.sqrt ((2 * (m.val : ℝ) + 3) / 2) *
        c (Sum.inr ⟨i, m⟩) := rfl

/-- Coefficient-level spatial derivative map from left-homogeneous conforming `hp`-FEM DOFs
(degree `d i`) to broken `L^2` Legendre DOFs (degree `d i - 1`). -/
@[expose] def hpHomogDerivMap (nodes : Fin (n + 1) → ℝ) (d : Fin n → ℕ) :
    (HpHomogLeftDOF n d → ℝ) →ₗ[ℝ] (HpBrokenDOF n (fun i ↦ d i - 1) → ℝ) where
  toFun c := hpHomogDerivEntry nodes d c
  map_add' c₁ c₂ := by
    ext ⟨i, j⟩; refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [Pi.add_apply] <;> ring
  map_smul' r c := by
    ext ⟨i, j⟩; refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [Pi.smul_apply] <;> ring
@[simp, grind =] theorem hpHomogDerivMap_apply (nodes : Fin (n + 1) → ℝ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) (α : HpBrokenDOF n (fun i ↦ d i - 1)) :
    hpHomogDerivMap nodes d c α = hpHomogDerivEntry nodes d c α := rfl

/-- Exact pointwise agreement on each open element `Set.Ioo (nodes i.castSucc) (nodes i.succ)`
between `hpBrokenEval` of `hpHomogDerivMap` and `hpConformingDeriv` of `extendHomogLeftCoeff`. -/
theorem hpBrokenEval_hpHomogDerivMap_on_Ioo (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpHomogLeftDOF n d → ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Ioo (nodes i.castSucc) (nodes i.succ)) :
    hpBrokenEval hmesh (fun k ↦ d k - 1) (hpHomogDerivMap nodes d c) x =
      hpConformingDeriv hmesh d (extendHomogLeftCoeff c) x := by
  let c' := extendHomogLeftCoeff c
  let η := (elementAffineEquiv (hmesh.apply_castSucc_lt_succ i)).symm x
  have hne := (sub_pos.mpr (hmesh.apply_castSucc_lt_succ i)).ne'
  rw [hpBrokenEval_on_Ioo hmesh _ _ i hx, hpConformingDeriv_on_Ioo hmesh d c' i hx,
    Fin.sum_univ_succ]
  have h0 : hpHomogDerivMap nodes d c ⟨i, 0⟩ * (legendrePoly (0 : Fin (d i - 1 + 1)).val).eval η =
      (2 / (nodes i.succ - nodes i.castSucc)) *
        (c' (Sum.inl i.castSucc) * externalShapePoly₁.derivative.eval η +
          c' (Sum.inl i.succ) * externalShapePoly₂.derivative.eval η) := by
    simp only [hpHomogDerivMap_apply, hpHomogDerivEntry_zero, Fin.val_zero,
      show (legendrePoly 0).eval η = 1 by simp [legendrePoly], mul_one,
      derivative_externalShapePoly₁, derivative_externalShapePoly₂, Polynomial.eval_C]
    change (c' (Sum.inl i.succ) - c' (Sum.inl i.castSucc)) / (nodes i.succ - nodes i.castSucc) = _
    field_simp [hne]; ring
  have hm : ∑ m : Fin (d i - 1), hpHomogDerivMap nodes d c ⟨i, m.succ⟩ *
        (legendrePoly m.succ.val).eval η = (2 / (nodes i.succ - nodes i.castSucc)) *
      ∑ m : Fin (d i - 1), c' (Sum.inr ⟨i, m⟩) * (hierShapePoly (m.val + 2)).derivative.eval η := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hpHomogDerivMap_apply, hpHomogDerivEntry_succ, Fin.val_succ,
      derivative_hierShapePoly_add_two, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [c']; rw [extendHomogLeftCoeff_inr]; ring
  rw [h0, hm]; simp only [hpConformingCellDerivPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_finsetSum, c']; ring

/-- Injectivity of `hpHomogDerivMap` for arbitrary degree vectors `d`. -/
theorem hpHomogDerivMap_injective (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) : Function.Injective (hpHomogDerivMap nodes d) := by
  rw [injective_iff_map_eq_zero]; intro c hc; let c' := extendHomogLeftCoeff c
  have hvert : ∀ k : ℕ, (hk : k ≤ n) → c' (Sum.inl ⟨k, Nat.lt_succ_of_le hk⟩) = 0 := by
    intro k; induction k with
    | zero => intro _; exact extendHomogLeftCoeff_inl_zero c
    | succ m ih =>
      intro hm; let i : Fin n := ⟨m, by omega⟩
      have h0 := congrFun hc ⟨i, 0⟩
      simp only [hpHomogDerivMap_apply, hpHomogDerivEntry_zero, Pi.zero_apply] at h0
      have hdiff : c' (Sum.inl i.succ) - c' (Sum.inl i.castSucc) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (sub_pos.mpr (hmesh.apply_castSucc_lt_succ i)).ne'
      have him := ih (by omega)
      rw [(Fin.ext rfl : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = i.succ)]
      rw [(Fin.ext rfl : (⟨m, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = i.castSucc)] at him
      linarith
  ext α; rcases α with j | ⟨i, m⟩
  · have hsucc := hvert (j.val + 1) j.isLt
    rw [(Fin.ext rfl : (⟨j.val + 1, Nat.lt_succ_of_le j.isLt⟩ : Fin (n + 1)) = j.succ)] at hsucc
    simpa [c'] using hsucc
  · have h0 := congrFun hc ⟨i, m.succ⟩
    simp only [hpHomogDerivMap_apply, hpHomogDerivEntry_succ, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero
      (div_pos two_pos (sub_pos.mpr (hmesh.apply_castSucc_lt_succ i))).ne'
      (Real.sqrt_pos.mpr (by positivity)).ne')

/-- First-order finite-element de Rham compatibility in 1D: for any conforming degree vector `d`,
`hpHomogDerivMap nodes d` induces a linear equivalence
`(HpHomogLeftDOF n d → ℝ) ≃ₗ[ℝ] (HpBrokenDOF n (fun i ↦ d i - 1) → ℝ)` realizing
`\partial_x (V_h \cap H_{0,L}^1) = Q_h`. -/
@[expose]
def hpHomogDerivEquiv (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ) :
    (HpHomogLeftDOF n d → ℝ) ≃ₗ[ℝ] (HpBrokenDOF n (fun i ↦ d i - 1) → ℝ) :=
  (hpHomogDerivMap nodes d).linearEquivOfInjective (hpHomogDerivMap_injective hmesh d) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [HpHomogLeftDOF, HpBrokenDOF, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_sigma, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]; omega)
@[simp, grind =] theorem hpHomogDerivEquiv_apply
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) :
    hpHomogDerivEquiv hmesh d c = hpHomogDerivMap nodes d c := rfl

end HpSpaces

/-- Table 1 thermodynamic models: Maxwell--Cattaneo--Vernotte
(MCV) and Guyer--Krumhansl (GK). -/
inductive HeatModel : Type | mcv | gk deriving DecidableEq, Repr

/-- Table 1 polynomial degree for temperature `T, u`. -/
@[expose] def tempPolyDegree (_ : HeatModel) (p : ℕ) : ℕ := p + 1

/-- Table 1 polynomial degree for heat flux `q, v`. -/
@[expose] def fluxPolyDegree : HeatModel → ℕ → ℕ | .mcv, p => p | .gk, p => p + 1
@[simp, grind =] theorem tempPolyDegree_mcv (p : ℕ) : tempPolyDegree .mcv p = p + 1 := rfl
@[simp, grind =] theorem tempPolyDegree_gk (p : ℕ) : tempPolyDegree .gk p = p + 1 := rfl
@[simp, grind =] theorem fluxPolyDegree_mcv (p : ℕ) : fluxPolyDegree .mcv p = p := rfl
@[simp, grind =] theorem fluxPolyDegree_gk (p : ℕ) : fluxPolyDegree .gk p = p + 1 := rfl

/-- Uniform mesh subdivision of `[0, ℓ]` into `n` elements (`nodes k = k * ℓ / n`). -/
@[expose] def uniformMesh (n : ℕ) (ℓ : ℝ) (k : Fin (n + 1)) : ℝ := (k.val : ℝ) * ℓ / n
/-- Uniform mesh nodes `k ↦ k * ℓ / n` form a strict interval subdivision of `[0, ℓ]`. -/
theorem uniformMesh_isStrictIntervalSubdivision {n : ℕ} (hn : 0 < n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Order.IsStrictIntervalSubdivision (uniformMesh n ℓ) 0 ℓ :=
  Order.isStrictIntervalSubdivision_iff.mpr ⟨fun _ _ hij ↦ div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) hℓ) (Nat.cast_pos.mpr hn),
    by simp [uniformMesh],
    by simp [uniformMesh, mul_div_cancel_left₀ ℓ (Nat.cast_ne_zero.mpr hn.ne')]⟩

/-- Exact DOF cardinality of `HpConformingDOF n d`: `n + 1 + ∑ i, (d i - 1)`. -/
theorem card_hpConformingDOF (n : ℕ) (d : Fin n → ℕ) :
    Fintype.card (HpConformingDOF n d) = n + 1 + ∑ i : Fin n, (d i - 1) := by simp [HpConformingDOF]
/-- Exact DOF cardinality of `HpHomogLeftDOF n d`: `n + ∑ i, (d i - 1)`. -/
theorem card_hpHomogLeftDOF (n : ℕ) (d : Fin n → ℕ) :
    Fintype.card (HpHomogLeftDOF n d) = n + ∑ i : Fin n, (d i - 1) := by simp [HpHomogLeftDOF]
/-- Exact DOF cardinality of `HpBrokenDOF n p`: `∑ i, (p i + 1)`. -/
theorem card_hpBrokenDOF (n : ℕ) (p : Fin n → ℕ) :
    Fintype.card (HpBrokenDOF n p) = ∑ i : Fin n, (p i + 1) := by simp [HpBrokenDOF]
/-- Uniform degree-`d` conforming DOF count equals `n * d + 1` whenever `1 ≤ d`. -/
theorem card_hpConformingDOF_uniform (n d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (HpConformingDOF n (fun _ ↦ d)) = n * d + 1 := by
  rw [card_hpConformingDOF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  zify [hd]; ring
/-- Uniform degree-`d` left-homogeneous conforming DOF count equals `n * d` whenever `1 ≤ d`. -/
theorem card_hpHomogLeftDOF_uniform (n d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (HpHomogLeftDOF n (fun _ ↦ d)) = n * d := by
  rw [card_hpHomogLeftDOF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  zify [hd]; ring
/-- Uniform degree-`p` broken DOF count equals `n * (p + 1)`. -/
theorem card_hpBrokenDOF_uniform (n p : ℕ) :
    Fintype.card (HpBrokenDOF n (fun _ ↦ p)) = n * (p + 1) := by
  rw [card_hpBrokenDOF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Section 3 mesh/degree benchmark DOF counts for the Section 2 mixed spaces (`T` in
`HpHomogLeftDOF`, `q` unconstrained) on the benchmark uniform meshes (`MCV` `n = 20`, `GK`
`n = 8, 52`, polynomial degree endpoints `p = 2, 8`). -/
theorem section3_dof_counts :
    Fintype.card (HpHomogLeftDOF 20 (fun _ ↦ tempPolyDegree .mcv 2)) +
        Fintype.card (HpBrokenDOF 20 (fun _ ↦ fluxPolyDegree .mcv 2)) = 120 ∧
      Fintype.card (HpHomogLeftDOF 20 (fun _ ↦ tempPolyDegree .mcv 8)) +
        Fintype.card (HpBrokenDOF 20 (fun _ ↦ fluxPolyDegree .mcv 8)) = 360 ∧
      Fintype.card (HpHomogLeftDOF 8 (fun _ ↦ tempPolyDegree .gk 2)) +
        Fintype.card (HpConformingDOF 8 (fun _ ↦ fluxPolyDegree .gk 2)) = 49 ∧
      Fintype.card (HpHomogLeftDOF 8 (fun _ ↦ tempPolyDegree .gk 8)) +
        Fintype.card (HpConformingDOF 8 (fun _ ↦ fluxPolyDegree .gk 8)) = 145 ∧
      Fintype.card (HpHomogLeftDOF 52 (fun _ ↦ tempPolyDegree .gk 2)) +
        Fintype.card (HpConformingDOF 52 (fun _ ↦ fluxPolyDegree .gk 2)) = 313 ∧
      Fintype.card (HpHomogLeftDOF 52 (fun _ ↦ tempPolyDegree .gk 8)) +
        Fintype.card (HpConformingDOF 52 (fun _ ↦ fluxPolyDegree .gk 8)) = 937 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_hpHomogLeftDOF_uniform 20 _ (by simp [tempPolyDegree]), card_hpBrokenDOF_uniform]
    simp [tempPolyDegree, fluxPolyDegree]
  · rw [card_hpHomogLeftDOF_uniform 20 _ (by simp [tempPolyDegree]), card_hpBrokenDOF_uniform]
    simp [tempPolyDegree, fluxPolyDegree]
  all_goals
    rw [card_hpHomogLeftDOF_uniform _ _ (by simp [tempPolyDegree]),
      card_hpConformingDOF_uniform _ _ (by simp [fluxPolyDegree])]
    simp [tempPolyDegree, fluxPolyDegree]
end Papers.arxiv_2209_08525
end

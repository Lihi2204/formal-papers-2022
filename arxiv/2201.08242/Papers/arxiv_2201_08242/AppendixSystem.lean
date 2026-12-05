module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice

import Mathlib.Algebra.Polynomial.Roots

/-! # Homogeneous Norm Equation and Polynomial System Over Degree-Four Extensions

Formalizes the homogeneous degree-four norm equation over a finite field $F$ and an $F$-algebra
field $E$, its bivariate expansion, $\le 2$ root bound, and solution classification over
$[E : F] = 4$, proved under standard Lean axioms.

## Main declarations
* `sistemoneF1`, `sistemoneF2`, `sistemoneF3`, `sistemoneEq1`, `sistemoneEq2`, `sistemoneEq3`,
  `IsSistemoneSolution`: eight-variable polynomials and System (3) (`Papers.arxiv_2201_08242`).
* `numDenLHS`, `numDenRHS`, `numDenCoeff13`, `numDenCoeff22`, `numDenCoeff31`,
  `numDenLHS_sub_numDenRHS_eq_sistemone`, `card_numDen_ratio_solutions_le_two`,
  `card_nonProportional_numDen_solutions_le_two`: degree-four norm equation and $\le 2$ bound.
* `SistemoneC1`, `SistemoneC2`, `SistemoneC3`, `sistemone_branches_pairwise_disjoint`,
  `thm_o_sistemone`: mutually exclusive branches and complete classification.

## Source correspondence (`arXiv:2201.08242`, `main.tex`)
*  (`main.tex:282–311`): `numDenLHS`, `numDenRHS`, `numDenCoeff*`,
  `numDenLHS_sub_numDenRHS*`, `card_numDen_*_le_two`.
* ,  (`main.tex:312–325, 548–568`):
  `sistemoneF*`, `sistemoneEq*`, `IsSistemoneSolution`, `isSistemoneSolution_iff_sistemoneF`.
*  (`main.tex:538–647`): `SistemoneC1`, `SistemoneC2`, `SistemoneC3`,
  `sistemone_branches_pairwise_disjoint`, `thm_o_sistemone`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2201_08242
/-! ### 1. Eight-Variable Polynomials and the Frobenius System -/
section SistemoneDefs

/-- The degree-two eight-variable polynomial $f_1(y_0, y_1, y_2, y_3, z_0, z_1, z_2, z_3)$. -/
def sistemoneF1 {E : Type*} [CommRing E] (y0 y1 y2 y3 z0 z1 z2 z3 : E) : E :=
  y0 * z1 - y0 * z2 + y1 * z2 - y1 * z3 - y2 * z0 + y2 * z3 + y3 * z0 - y3 * z1
theorem sistemoneF1_def {E : Type*} [CommRing E] : sistemoneF1 (E := E) = fun y0 y1 y2 y3 z0 z1
    z2 z3 ↦ y0 * z1 - y0 * z2 + y1 * z2 - y1 * z3 - y2 * z0 + y2 * z3 + y3 * z0 - y3 * z1 := by
  rfl
@[simp, grind =] theorem sistemoneF1_apply {E : Type*} [CommRing E] (y0 y1 y2 y3 z0 z1 z2 z3 :
    E) : sistemoneF1 y0 y1 y2 y3 z0 z1 z2 z3 =
    y0 * z1 - y0 * z2 + y1 * z2 - y1 * z3 - y2 * z0 + y2 * z3 + y3 * z0 - y3 * z1 := by rfl
/-- The degree-four eight-variable polynomial $f_2(y_0, y_1, y_2, y_3, z_0, z_1, z_2, z_3)$. -/
def sistemoneF2 {E : Type*} [CommRing E] (y0 y1 y2 y3 z0 z1 z2 z3 : E) : E :=
  y0 * y1 * z1 * z2 - y0 * y1 * z2 * z3 - y0 * y2 * z0 * z2 + y0 * y2 * z1 * z3 + y0 * y3 *
  z0 * z1 - y0 * y3 * z1 * z2 - y1 * y2 * z0 * z3 + y1 * y2 * z2 * z3 + y1 * y3 * z0 * z2 - y1 *
  y3 * z1 * z3 - y2 * y3 * z0 * z1 + y2 * y3 * z0 * z3
theorem sistemoneF2_def {E : Type*} [CommRing E] : sistemoneF2 (E := E) = fun y0 y1 y2 y3 z0 z1
    z2 z3 ↦ y0 * y1 * z1 * z2 - y0 * y1 * z2 * z3 - y0 * y2 * z0 * z2 + y0 * y2 * z1 * z3 +
    y0 * y3 * z0 * z1 - y0 * y3 * z1 * z2 - y1 * y2 * z0 * z3 + y1 * y2 * z2 * z3 + y1 * y3 *
    z0 * z2 - y1 * y3 * z1 * z3 - y2 * y3 * z0 * z1 + y2 * y3 * z0 * z3 := by rfl
@[simp, grind =] theorem sistemoneF2_apply {E : Type*} [CommRing E] (y0 y1 y2 y3 z0 z1 z2 z3 :
    E) : sistemoneF2 y0 y1 y2 y3 z0 z1 z2 z3 = y0 * y1 * z1 * z2 - y0 * y1 * z2 * z3 - y0 * y2 *
    z0 * z2 + y0 * y2 * z1 * z3 + y0 * y3 * z0 * z1 - y0 * y3 * z1 * z2 - y1 * y2 * z0 * z3 +
    y1 * y2 * z2 * z3 + y1 * y3 * z0 * z2 - y1 * y3 * z1 * z3 - y2 * y3 * z0 * z1 +
    y2 * y3 * z0 * z3 := by rfl
/-- The degree-six eight-variable polynomial $f_3(y_0, y_1, y_2, y_3, z_0, z_1, z_2, z_3)$. -/
def sistemoneF3 {E : Type*} [CommRing E] (y0 y1 y2 y3 z0 z1 z2 z3 : E) : E :=
  y0 * y1 * y2 * z0 * z2 * z3 - y0 * y1 * y2 * z1 * z2 * z3 - y0 * y1 * y3 * z0 * z1 * z2 + y0 *
  y1 * y3 * z1 * z2 * z3 + y0 * y2 * y3 * z0 * z1 * z2 - y0 * y2 * y3 * z0 * z1 * z3 + y1 * y2 *
  y3 * z0 * z1 * z3 - y1 * y2 * y3 * z0 * z2 * z3
theorem sistemoneF3_def {E : Type*} [CommRing E] : sistemoneF3 (E := E) = fun y0 y1 y2 y3 z0 z1
    z2 z3 ↦ y0 * y1 * y2 * z0 * z2 * z3 - y0 * y1 * y2 * z1 * z2 * z3 - y0 * y1 * y3 * z0 * z1 *
    z2 + y0 * y1 * y3 * z1 * z2 * z3 + y0 * y2 * y3 * z0 * z1 * z2 - y0 * y2 * y3 * z0 * z1 * z3 +
    y1 * y2 * y3 * z0 * z1 * z3 - y1 * y2 * y3 * z0 * z2 * z3 := by rfl
@[simp, grind =] theorem sistemoneF3_apply {E : Type*} [CommRing E] (y0 y1 y2 y3 z0 z1 z2 z3 :
    E) : sistemoneF3 y0 y1 y2 y3 z0 z1 z2 z3 = y0 * y1 * y2 * z0 * z2 * z3 - y0 * y1 * y2 * z1 *
    z2 * z3 - y0 * y1 * y3 * z0 * z1 * z2 + y0 * y1 * y3 * z1 * z2 * z3 + y0 * y2 * y3 * z0 * z1 *
    z2 - y0 * y2 * y3 * z0 * z1 * z3 + y1 * y2 * y3 * z0 * z1 * z3 -
    y1 * y2 * y3 * z0 * z2 * z3 := by rfl
/-- First Frobenius polynomial equation in $(Y, Z)$ with $q = |F|$. -/
def sistemoneEq1 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (Y Z : E) : E :=
  let q := Fintype.card F; Y * Z ^ q - Y * Z ^ (q ^ 2) + Y ^ q * Z ^ (q ^ 2) - Y ^ q * Z ^ (q ^ 3)
  - Y ^ (q ^ 2) * Z + Y ^ (q ^ 2) * Z ^ (q ^ 3) + Y ^ (q ^ 3) * Z - Y ^ (q ^ 3) * Z ^ q
theorem sistemoneEq1_def (F : Type*) [Fintype F] {E : Type*} [CommRing E] : sistemoneEq1 F (E :=
    E) = fun Y Z ↦ let q := Fintype.card F; Y * Z ^ q - Y * Z ^ (q ^ 2) + Y ^ q * Z ^ (q ^ 2) -
    Y ^ q * Z ^ (q ^ 3) - Y ^ (q ^ 2) * Z + Y ^ (q ^ 2) * Z ^ (q ^ 3) + Y ^ (q ^ 3) * Z -
    Y ^ (q ^ 3) * Z ^ q := by rfl
@[simp, grind =] theorem sistemoneEq1_apply (F : Type*) [Fintype F] {E : Type*} [CommRing E]
    (Y Z : E) : sistemoneEq1 F Y Z = let q := Fintype.card F; Y * Z ^ q - Y * Z ^ (q ^ 2) +
    Y ^ q * Z ^ (q ^ 2) - Y ^ q * Z ^ (q ^ 3) - Y ^ (q ^ 2) * Z + Y ^ (q ^ 2) * Z ^ (q ^ 3) +
    Y ^ (q ^ 3) * Z - Y ^ (q ^ 3) * Z ^ q := by rfl
/-- Second Frobenius polynomial equation in $(Y, Z)$ with $q = |F|$. -/
def sistemoneEq2 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (Y Z : E) : E :=
  let q := Fintype.card F; Y ^ (q + 1) * Z ^ (q ^ 2 + q) - Y ^ (q + 1) * Z ^ (q ^ 3 + q ^ 2) -
  Y ^ (q ^ 2 + 1) * Z ^ (q ^ 2 + 1) + Y ^ (q ^ 2 + 1) * Z ^ (q ^ 3 + q) + Y ^ (q ^ 3 + 1) *
  Z ^ (q + 1) - Y ^ (q ^ 3 + 1) * Z ^ (q ^ 2 + q) - Y ^ (q ^ 2 + q) * Z ^ (q ^ 3 + 1) +
  Y ^ (q ^ 2 + q) * Z ^ (q ^ 3 + q ^ 2) + Y ^ (q ^ 3 + q) * Z ^ (q ^ 2 + 1) - Y ^ (q ^ 3 + q) *
  Z ^ (q ^ 3 + q) - Y ^ (q ^ 3 + q ^ 2) * Z ^ (q + 1) + Y ^ (q ^ 3 + q ^ 2) * Z ^ (q ^ 3 + 1)
theorem sistemoneEq2_def (F : Type*) [Fintype F] {E : Type*} [CommRing E] : sistemoneEq2 F (E :=
    E) = fun Y Z ↦ let q := Fintype.card F; Y ^ (q + 1) * Z ^ (q ^ 2 + q) - Y ^ (q + 1) *
    Z ^ (q ^ 3 + q ^ 2) - Y ^ (q ^ 2 + 1) * Z ^ (q ^ 2 + 1) + Y ^ (q ^ 2 + 1) * Z ^ (q ^ 3 + q) +
    Y ^ (q ^ 3 + 1) * Z ^ (q + 1) - Y ^ (q ^ 3 + 1) * Z ^ (q ^ 2 + q) - Y ^ (q ^ 2 + q) *
    Z ^ (q ^ 3 + 1) + Y ^ (q ^ 2 + q) * Z ^ (q ^ 3 + q ^ 2) + Y ^ (q ^ 3 + q) * Z ^ (q ^ 2 + 1) -
    Y ^ (q ^ 3 + q) * Z ^ (q ^ 3 + q) - Y ^ (q ^ 3 + q ^ 2) * Z ^ (q + 1) + Y ^ (q ^ 3 + q ^ 2) *
    Z ^ (q ^ 3 + 1) := by rfl
@[simp, grind =] theorem sistemoneEq2_apply (F : Type*) [Fintype F] {E : Type*} [CommRing E]
    (Y Z : E) : sistemoneEq2 F Y Z = let q := Fintype.card F; Y ^ (q + 1) * Z ^ (q ^ 2 + q) -
    Y ^ (q + 1) * Z ^ (q ^ 3 + q ^ 2) - Y ^ (q ^ 2 + 1) * Z ^ (q ^ 2 + 1) + Y ^ (q ^ 2 + 1) *
    Z ^ (q ^ 3 + q) + Y ^ (q ^ 3 + 1) * Z ^ (q + 1) - Y ^ (q ^ 3 + 1) * Z ^ (q ^ 2 + q) -
    Y ^ (q ^ 2 + q) * Z ^ (q ^ 3 + 1) + Y ^ (q ^ 2 + q) * Z ^ (q ^ 3 + q ^ 2) + Y ^ (q ^ 3 + q) *
    Z ^ (q ^ 2 + 1) - Y ^ (q ^ 3 + q) * Z ^ (q ^ 3 + q) - Y ^ (q ^ 3 + q ^ 2) * Z ^ (q + 1) +
    Y ^ (q ^ 3 + q ^ 2) * Z ^ (q ^ 3 + 1) := by rfl
/-- Third Frobenius polynomial equation in $(Y, Z)$ with $q = |F|$. -/
def sistemoneEq3 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (Y Z : E) : E :=
  let q := Fintype.card F; Y ^ (q ^ 2 + q + 1) * Z ^ (q ^ 3 + q ^ 2 + 1) - Y ^ (q ^ 2 + q + 1) *
  Z ^ (q ^ 3 + q ^ 2 + q) - Y ^ (q ^ 3 + q + 1) * Z ^ (q ^ 2 + q + 1) + Y ^ (q ^ 3 + q + 1) *
  Z ^ (q ^ 3 + q ^ 2 + q) + Y ^ (q ^ 3 + q ^ 2 + 1) * Z ^ (q ^ 2 + q + 1) - Y ^ (q ^ 3 + q ^ 2 +
  1) * Z ^ (q ^ 3 + q + 1) + Y ^ (q ^ 3 + q ^ 2 + q) * Z ^ (q ^ 3 + q + 1) - Y ^ (q ^ 3 + q ^ 2 +
  q) * Z ^ (q ^ 3 + q ^ 2 + 1)
theorem sistemoneEq3_def (F : Type*) [Fintype F] {E : Type*} [CommRing E] : sistemoneEq3 F (E :=
    E) = fun Y Z ↦ let q := Fintype.card F; Y ^ (q ^ 2 + q + 1) * Z ^ (q ^ 3 + q ^ 2 + 1) -
    Y ^ (q ^ 2 + q + 1) * Z ^ (q ^ 3 + q ^ 2 + q) - Y ^ (q ^ 3 + q + 1) * Z ^ (q ^ 2 + q + 1) +
    Y ^ (q ^ 3 + q + 1) * Z ^ (q ^ 3 + q ^ 2 + q) + Y ^ (q ^ 3 + q ^ 2 + 1) * Z ^ (q ^ 2 + q +
    1) - Y ^ (q ^ 3 + q ^ 2 + 1) * Z ^ (q ^ 3 + q + 1) + Y ^ (q ^ 3 + q ^ 2 + q) * Z ^ (q ^ 3 +
    q + 1) - Y ^ (q ^ 3 + q ^ 2 + q) * Z ^ (q ^ 3 + q ^ 2 + 1) := by rfl
@[simp, grind =] theorem sistemoneEq3_apply (F : Type*) [Fintype F] {E : Type*} [CommRing E]
    (Y Z : E) : sistemoneEq3 F Y Z = let q := Fintype.card F; Y ^ (q ^ 2 + q + 1) * Z ^ (q ^ 3 +
    q ^ 2 + 1) - Y ^ (q ^ 2 + q + 1) * Z ^ (q ^ 3 + q ^ 2 + q) - Y ^ (q ^ 3 + q + 1) * Z ^ (q ^ 2
    + q + 1) + Y ^ (q ^ 3 + q + 1) * Z ^ (q ^ 3 + q ^ 2 + q) + Y ^ (q ^ 3 + q ^ 2 + 1) * Z ^ (q ^
    2 + q + 1) - Y ^ (q ^ 3 + q ^ 2 + 1) * Z ^ (q ^ 3 + q + 1) + Y ^ (q ^ 3 + q ^ 2 + q) *
    Z ^ (q ^ 3 + q + 1) - Y ^ (q ^ 3 + q ^ 2 + q) * Z ^ (q ^ 3 + q ^ 2 + 1) := by rfl
/-- Joint solution predicate for the three-equation Frobenius polynomial system in $(Y, Z)$. -/
def IsSistemoneSolution (F : Type*) [Fintype F] {E : Type*} [CommRing E] (Y Z : E) : Prop :=
  sistemoneEq1 F Y Z = 0 ∧ sistemoneEq2 F Y Z = 0 ∧ sistemoneEq3 F Y Z = 0
theorem isSistemoneSolution_def (F : Type*) [Fintype F] {E : Type*} [CommRing E] :
    IsSistemoneSolution F (E := E) = fun Y Z ↦ sistemoneEq1 F Y Z = 0 ∧ sistemoneEq2 F Y Z = 0 ∧
      sistemoneEq3 F Y Z = 0 := by rfl
@[simp, grind =] theorem isSistemoneSolution_iff_eqs (F : Type*) [Fintype F] {E : Type*}
    [CommRing E] (Y Z : E) : IsSistemoneSolution F Y Z ↔ sistemoneEq1 F Y Z = 0 ∧
      sistemoneEq2 F Y Z = 0 ∧ sistemoneEq3 F Y Z = 0 := by exact Iff.rfl
/-- Change-of-variables identity for `sistemoneEq1` in terms of `sistemoneF1`. -/
theorem sistemoneEq1_eq_sistemoneF1 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (Y Z : E) :
    sistemoneEq1 F Y Z = sistemoneF1 (Y ^ (Fintype.card F ^ 0)) (Y ^ (Fintype.card F ^ 1))
      (Y ^ (Fintype.card F ^ 2)) (Y ^ (Fintype.card F ^ 3)) (Z ^ (Fintype.card F ^ 0))
      (Z ^ (Fintype.card F ^ 1)) (Z ^ (Fintype.card F ^ 2)) (Z ^ (Fintype.card F ^ 3)) := by
  simp only [sistemoneEq1_apply, sistemoneF1_apply, pow_zero, pow_one]
/-- Change-of-variables identity for `sistemoneEq2` in terms of `sistemoneF2`. -/
theorem sistemoneEq2_eq_sistemoneF2 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (Y Z : E) :
    sistemoneEq2 F Y Z = sistemoneF2 (Y ^ (Fintype.card F ^ 0)) (Y ^ (Fintype.card F ^ 1))
      (Y ^ (Fintype.card F ^ 2)) (Y ^ (Fintype.card F ^ 3)) (Z ^ (Fintype.card F ^ 0))
      (Z ^ (Fintype.card F ^ 1)) (Z ^ (Fintype.card F ^ 2)) (Z ^ (Fintype.card F ^ 3)) := by
  simp only [sistemoneEq2_apply, sistemoneF2_apply, pow_zero, pow_one, pow_add]; ring
/-- Change-of-variables identity for `sistemoneEq3` in terms of `sistemoneF3`. -/
theorem sistemoneEq3_eq_sistemoneF3 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (Y Z : E) :
    sistemoneEq3 F Y Z = sistemoneF3 (Y ^ (Fintype.card F ^ 0)) (Y ^ (Fintype.card F ^ 1))
      (Y ^ (Fintype.card F ^ 2)) (Y ^ (Fintype.card F ^ 3)) (Z ^ (Fintype.card F ^ 0))
      (Z ^ (Fintype.card F ^ 1)) (Z ^ (Fintype.card F ^ 2)) (Z ^ (Fintype.card F ^ 3)) := by
  simp only [sistemoneEq3_apply, sistemoneF3_apply, pow_zero, pow_one, pow_add]; ring
/-- Equivalence between `IsSistemoneSolution F Y Z` and the eight-variable polynomial system at
$y_i = Y^{q^i}$, $z_i = Z^{q^i}$. -/
theorem isSistemoneSolution_iff_sistemoneF (F : Type*) [Fintype F] {E : Type*} [CommRing E]
    (Y Z : E) : IsSistemoneSolution F Y Z ↔ sistemoneF1 (Y ^ (Fintype.card F ^ 0))
    (Y ^ (Fintype.card F ^ 1)) (Y ^ (Fintype.card F ^ 2)) (Y ^ (Fintype.card F ^ 3))
    (Z ^ (Fintype.card F ^ 0)) (Z ^ (Fintype.card F ^ 1)) (Z ^ (Fintype.card F ^ 2))
    (Z ^ (Fintype.card F ^ 3)) = 0 ∧ sistemoneF2 (Y ^ (Fintype.card F ^ 0))
    (Y ^ (Fintype.card F ^ 1)) (Y ^ (Fintype.card F ^ 2)) (Y ^ (Fintype.card F ^ 3))
    (Z ^ (Fintype.card F ^ 0)) (Z ^ (Fintype.card F ^ 1)) (Z ^ (Fintype.card F ^ 2))
    (Z ^ (Fintype.card F ^ 3)) = 0 ∧ sistemoneF3 (Y ^ (Fintype.card F ^ 0))
    (Y ^ (Fintype.card F ^ 1)) (Y ^ (Fintype.card F ^ 2)) (Y ^ (Fintype.card F ^ 3))
    (Z ^ (Fintype.card F ^ 0)) (Z ^ (Fintype.card F ^ 1)) (Z ^ (Fintype.card F ^ 2))
    (Z ^ (Fintype.card F ^ 3)) = 0 := by
  rw [isSistemoneSolution_iff_eqs, sistemoneEq1_eq_sistemoneF1, sistemoneEq2_eq_sistemoneF2,
    sistemoneEq3_eq_sistemoneF3]
end SistemoneDefs

/-! ### 2. Homogeneous Degree-Four Norm Equation and Root Bound -/
section NumDenEquation
open Polynomial

/-- Left-hand side of the homogeneous degree-four norm equation in $(c_1, c_2) \in F^2$. -/
def numDenLHS (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (α₁ α₂ β₁ β₂ : E) (c₁ c₂ : F) : E := let q := Fintype.card F;
  (algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ ^ q + algebraMap F E c₂ * α₂ ^ (q ^ 2) * β₂ ^ q) *
  (algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ (q ^ 2) + algebraMap F E c₂ * α₂ ^ (q ^ 3) *
    β₂ ^ (q ^ 2)) * (algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 3) + algebraMap F E c₂ * α₂ *
    β₂ ^ (q ^ 3)) * (algebraMap F E c₁ * α₁ ^ q * β₁ + algebraMap F E c₂ * α₂ ^ q * β₂)
theorem numDenLHS_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (α₁ α₂ β₁ β₂ : E) : numDenLHS F α₁ α₂ β₁ β₂ = fun c₁ c₂ ↦ let q := Fintype.card F;
  (algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ ^ q + algebraMap F E c₂ * α₂ ^ (q ^ 2) * β₂ ^ q) *
  (algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ (q ^ 2) + algebraMap F E c₂ * α₂ ^ (q ^ 3) *
    β₂ ^ (q ^ 2)) * (algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 3) + algebraMap F E c₂ * α₂ *
    β₂ ^ (q ^ 3)) * (algebraMap F E c₁ * α₁ ^ q * β₁ + algebraMap F E c₂ * α₂ ^ q * β₂) := by rfl
@[simp, grind =] theorem numDenLHS_apply (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (α₁ α₂ β₁ β₂ : E) (c₁ c₂ : F) : numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ =
  let q := Fintype.card F; (algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ ^ q + algebraMap F E c₂ *
    α₂ ^ (q ^ 2) * β₂ ^ q) * (algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ (q ^ 2) + algebraMap F E c₂
    * α₂ ^ (q ^ 3) * β₂ ^ (q ^ 2)) * (algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 3) + algebraMap F E c₂ *
    α₂ * β₂ ^ (q ^ 3)) * (algebraMap F E c₁ * α₁ ^ q * β₁ + algebraMap F E c₂ * α₂ ^ q * β₂) := by
  rfl
/-- Right-hand side of the homogeneous degree-four norm equation in $(c_1, c_2) \in F^2$. -/
def numDenRHS (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (α₁ α₂ β₁ β₂ : E) (c₁ c₂ : F) : E := let q := Fintype.card F;
  (algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ + algebraMap F E c₂ * α₂ ^ (q ^ 2) * β₂) *
  (algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ q + algebraMap F E c₂ * α₂ ^ (q ^ 3) * β₂ ^ q) *
  (algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 2) + algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 2)) *
  (algebraMap F E c₁ * α₁ ^ q * β₁ ^ (q ^ 3) + algebraMap F E c₂ * α₂ ^ q * β₂ ^ (q ^ 3))
theorem numDenRHS_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (α₁ α₂ β₁ β₂ : E) : numDenRHS F α₁ α₂ β₁ β₂ = fun c₁ c₂ ↦ let q := Fintype.card F;
  (algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ + algebraMap F E c₂ * α₂ ^ (q ^ 2) * β₂) *
  (algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ q + algebraMap F E c₂ * α₂ ^ (q ^ 3) * β₂ ^ q) *
  (algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 2) + algebraMap F E c₂ * α₂ * β₂ ^ (q ^ 2)) *
  (algebraMap F E c₁ * α₁ ^ q * β₁ ^ (q ^ 3) + algebraMap F E c₂ * α₂ ^ q * β₂ ^ (q ^ 3)) := by
  rfl
@[simp, grind =] theorem numDenRHS_apply (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (α₁ α₂ β₁ β₂ : E) (c₁ c₂ : F) : numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ =
  let q := Fintype.card F; (algebraMap F E c₁ * α₁ ^ (q ^ 2) * β₁ + algebraMap F E c₂ *
    α₂ ^ (q ^ 2) * β₂) * (algebraMap F E c₁ * α₁ ^ (q ^ 3) * β₁ ^ q + algebraMap F E c₂ *
    α₂ ^ (q ^ 3) * β₂ ^ q) * (algebraMap F E c₁ * α₁ * β₁ ^ (q ^ 2) + algebraMap F E c₂ * α₂ *
    β₂ ^ (q ^ 2)) * (algebraMap F E c₁ * α₁ ^ q * β₁ ^ (q ^ 3) + algebraMap F E c₂ * α₂ ^ q *
    β₂ ^ (q ^ 3)) := by rfl

/-- Homogeneous coefficient of $c_1 c_2^3$ in `numDenLHS - numDenRHS`. -/
def numDenCoeff13 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (α₁ α₂ β₁ β₂ : E) : E :=
  let q := Fintype.card F; -α₁ * α₂ ^ (q + q ^ 2 + q ^ 3) * β₁ ^ (q ^ 2) * β₂ ^ (1 + q + q ^ 3) +
  α₁ * α₂ ^ (q + q ^ 2 + q ^ 3) * β₁ ^ (q ^ 3) * β₂ ^ (1 + q + q ^ 2) + α₁ ^ q * α₂ ^ (1 + q ^ 2
  + q ^ 3) * β₁ * β₂ ^ (q + q ^ 2 + q ^ 3) - α₁ ^ q * α₂ ^ (1 + q ^ 2 + q ^ 3) * β₁ ^ (q ^ 3) *
  β₂ ^ (1 + q + q ^ 2) - α₁ ^ (q ^ 2) * α₂ ^ (1 + q + q ^ 3) * β₁ * β₂ ^ (q + q ^ 2 + q ^ 3) +
  α₁ ^ (q ^ 2) * α₂ ^ (1 + q + q ^ 3) * β₁ ^ q * β₂ ^ (1 + q ^ 2 + q ^ 3) - α₁ ^ (q ^ 3) *
  α₂ ^ (1 + q + q ^ 2) * β₁ ^ q * β₂ ^ (1 + q ^ 2 + q ^ 3) + α₁ ^ (q ^ 3) * α₂ ^ (1 + q +
  q ^ 2) * β₁ ^ (q ^ 2) * β₂ ^ (1 + q + q ^ 3)
theorem numDenCoeff13_def (F : Type*) [Fintype F] {E : Type*} [CommRing E] : numDenCoeff13 F (E :=
    E) = fun α₁ α₂ β₁ β₂ ↦ let q := Fintype.card F; -α₁ * α₂ ^ (q + q ^ 2 + q ^ 3) *
    β₁ ^ (q ^ 2) * β₂ ^ (1 + q + q ^ 3) + α₁ * α₂ ^ (q + q ^ 2 + q ^ 3) * β₁ ^ (q ^ 3) *
    β₂ ^ (1 + q + q ^ 2) + α₁ ^ q * α₂ ^ (1 + q ^ 2 + q ^ 3) * β₁ * β₂ ^ (q + q ^ 2 + q ^ 3) -
    α₁ ^ q * α₂ ^ (1 + q ^ 2 + q ^ 3) * β₁ ^ (q ^ 3) * β₂ ^ (1 + q + q ^ 2) - α₁ ^ (q ^ 2) *
    α₂ ^ (1 + q + q ^ 3) * β₁ * β₂ ^ (q + q ^ 2 + q ^ 3) + α₁ ^ (q ^ 2) * α₂ ^ (1 + q + q ^ 3) *
    β₁ ^ q * β₂ ^ (1 + q ^ 2 + q ^ 3) - α₁ ^ (q ^ 3) * α₂ ^ (1 + q + q ^ 2) * β₁ ^ q *
    β₂ ^ (1 + q ^ 2 + q ^ 3) + α₁ ^ (q ^ 3) * α₂ ^ (1 + q + q ^ 2) * β₁ ^ (q ^ 2) * β₂ ^ (1 + q
    + q ^ 3) := by rfl
@[simp, grind =] theorem numDenCoeff13_apply (F : Type*) [Fintype F] {E : Type*} [CommRing E]
    (α₁ α₂ β₁ β₂ : E) : numDenCoeff13 F α₁ α₂ β₁ β₂ = let q := Fintype.card F; -α₁ * α₂ ^ (q +
    q ^ 2 + q ^ 3) * β₁ ^ (q ^ 2) * β₂ ^ (1 + q + q ^ 3) + α₁ * α₂ ^ (q + q ^ 2 + q ^ 3) *
    β₁ ^ (q ^ 3) * β₂ ^ (1 + q + q ^ 2) + α₁ ^ q * α₂ ^ (1 + q ^ 2 + q ^ 3) * β₁ * β₂ ^ (q +
    q ^ 2 + q ^ 3) - α₁ ^ q * α₂ ^ (1 + q ^ 2 + q ^ 3) * β₁ ^ (q ^ 3) * β₂ ^ (1 + q + q ^ 2) -
    α₁ ^ (q ^ 2) * α₂ ^ (1 + q + q ^ 3) * β₁ * β₂ ^ (q + q ^ 2 + q ^ 3) + α₁ ^ (q ^ 2) * α₂ ^ (1
    + q + q ^ 3) * β₁ ^ q * β₂ ^ (1 + q ^ 2 + q ^ 3) - α₁ ^ (q ^ 3) * α₂ ^ (1 + q + q ^ 2) *
    β₁ ^ q * β₂ ^ (1 + q ^ 2 + q ^ 3) + α₁ ^ (q ^ 3) * α₂ ^ (1 + q + q ^ 2) * β₁ ^ (q ^ 2) *
    β₂ ^ (1 + q + q ^ 3) := by rfl
/-- Homogeneous coefficient of $c_1^2 c_2^2$ in `numDenLHS - numDenRHS`. -/
def numDenCoeff22 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (α₁ α₂ β₁ β₂ : E) : E :=
  let q := Fintype.card F; α₁ ^ (1 + q) * α₂ ^ (q ^ 2 + q ^ 3) * β₁ ^ (1 + q ^ 3) * β₂ ^ (q +
  q ^ 2) - α₁ ^ (1 + q) * α₂ ^ (q ^ 2 + q ^ 3) * β₁ ^ (q ^ 2 + q ^ 3) * β₂ ^ (1 + q) - α₁ ^ (1 +
  q ^ 2) * α₂ ^ (q + q ^ 3) * β₁ ^ (1 + q ^ 2) * β₂ ^ (q + q ^ 3) + α₁ ^ (1 + q ^ 2) * α₂ ^ (q +
  q ^ 3) * β₁ ^ (q + q ^ 3) * β₂ ^ (1 + q ^ 2) - α₁ ^ (1 + q ^ 3) * α₂ ^ (q + q ^ 2) * β₁ ^ (q +
  q ^ 2) * β₂ ^ (1 + q ^ 3) + α₁ ^ (1 + q ^ 3) * α₂ ^ (q + q ^ 2) * β₁ ^ (q ^ 2 + q ^ 3) *
  β₂ ^ (1 + q) + α₁ ^ (q + q ^ 2) * α₂ ^ (1 + q ^ 3) * β₁ ^ (1 + q) * β₂ ^ (q ^ 2 + q ^ 3) -
  α₁ ^ (q + q ^ 2) * α₂ ^ (1 + q ^ 3) * β₁ ^ (1 + q ^ 3) * β₂ ^ (q + q ^ 2) + α₁ ^ (q + q ^ 3) *
  α₂ ^ (1 + q ^ 2) * β₁ ^ (1 + q ^ 2) * β₂ ^ (q + q ^ 3) - α₁ ^ (q + q ^ 3) * α₂ ^ (1 + q ^ 2) *
  β₁ ^ (q + q ^ 3) * β₂ ^ (1 + q ^ 2) - α₁ ^ (q ^ 2 + q ^ 3) * α₂ ^ (1 + q) * β₁ ^ (1 + q) *
  β₂ ^ (q ^ 2 + q ^ 3) + α₁ ^ (q ^ 2) * α₁ ^ (q ^ 3) * α₂ ^ (1 + q) * β₁ ^ (q + q ^ 2) *
  β₂ ^ (1 + q ^ 3)
theorem numDenCoeff22_def (F : Type*) [Fintype F] {E : Type*} [CommRing E] : numDenCoeff22 F (E :=
    E) = fun α₁ α₂ β₁ β₂ ↦ let q := Fintype.card F; α₁ ^ (1 + q) * α₂ ^ (q ^ 2 + q ^ 3) *
    β₁ ^ (1 + q ^ 3) * β₂ ^ (q + q ^ 2) - α₁ ^ (1 + q) * α₂ ^ (q ^ 2 + q ^ 3) * β₁ ^ (q ^ 2 +
    q ^ 3) * β₂ ^ (1 + q) - α₁ ^ (1 + q ^ 2) * α₂ ^ (q + q ^ 3) * β₁ ^ (1 + q ^ 2) * β₂ ^ (q +
    q ^ 3) + α₁ ^ (1 + q ^ 2) * α₂ ^ (q + q ^ 3) * β₁ ^ (q + q ^ 3) * β₂ ^ (1 + q ^ 2) - α₁ ^ (1
    + q ^ 3) * α₂ ^ (q + q ^ 2) * β₁ ^ (q + q ^ 2) * β₂ ^ (1 + q ^ 3) + α₁ ^ (1 + q ^ 3) *
    α₂ ^ (q + q ^ 2) * β₁ ^ (q ^ 2 + q ^ 3) * β₂ ^ (1 + q) + α₁ ^ (q + q ^ 2) * α₂ ^ (1 + q ^ 3)
    * β₁ ^ (1 + q) * β₂ ^ (q ^ 2 + q ^ 3) - α₁ ^ (q + q ^ 2) * α₂ ^ (1 + q ^ 3) * β₁ ^ (1 +
    q ^ 3) * β₂ ^ (q + q ^ 2) + α₁ ^ (q + q ^ 3) * α₂ ^ (1 + q ^ 2) * β₁ ^ (1 + q ^ 2) *
    β₂ ^ (q + q ^ 3) - α₁ ^ (q + q ^ 3) * α₂ ^ (1 + q ^ 2) * β₁ ^ (q + q ^ 3) * β₂ ^ (1 + q ^ 2)
    - α₁ ^ (q ^ 2 + q ^ 3) * α₂ ^ (1 + q) * β₁ ^ (1 + q) * β₂ ^ (q ^ 2 + q ^ 3) + α₁ ^ (q ^ 2) *
    α₁ ^ (q ^ 3) * α₂ ^ (1 + q) * β₁ ^ (q + q ^ 2) * β₂ ^ (1 + q ^ 3) := by rfl
@[simp, grind =] theorem numDenCoeff22_apply (F : Type*) [Fintype F] {E : Type*} [CommRing E]
    (α₁ α₂ β₁ β₂ : E) : numDenCoeff22 F α₁ α₂ β₁ β₂ = let q := Fintype.card F; α₁ ^ (1 + q) *
    α₂ ^ (q ^ 2 + q ^ 3) * β₁ ^ (1 + q ^ 3) * β₂ ^ (q + q ^ 2) - α₁ ^ (1 + q) * α₂ ^ (q ^ 2 +
    q ^ 3) * β₁ ^ (q ^ 2 + q ^ 3) * β₂ ^ (1 + q) - α₁ ^ (1 + q ^ 2) * α₂ ^ (q + q ^ 3) * β₁ ^ (1
    + q ^ 2) * β₂ ^ (q + q ^ 3) + α₁ ^ (1 + q ^ 2) * α₂ ^ (q + q ^ 3) * β₁ ^ (q + q ^ 3) *
    β₂ ^ (1 + q ^ 2) - α₁ ^ (1 + q ^ 3) * α₂ ^ (q + q ^ 2) * β₁ ^ (q + q ^ 2) * β₂ ^ (1 + q ^ 3)
    + α₁ ^ (1 + q ^ 3) * α₂ ^ (q + q ^ 2) * β₁ ^ (q ^ 2 + q ^ 3) * β₂ ^ (1 + q) + α₁ ^ (q +
    q ^ 2) * α₂ ^ (1 + q ^ 3) * β₁ ^ (1 + q) * β₂ ^ (q ^ 2 + q ^ 3) - α₁ ^ (q + q ^ 2) * α₂ ^ (1
    + q ^ 3) * β₁ ^ (1 + q ^ 3) * β₂ ^ (q + q ^ 2) + α₁ ^ (q + q ^ 3) * α₂ ^ (1 + q ^ 2) *
    β₁ ^ (1 + q ^ 2) * β₂ ^ (q + q ^ 3) - α₁ ^ (q + q ^ 3) * α₂ ^ (1 + q ^ 2) * β₁ ^ (q + q ^ 3)
    * β₂ ^ (1 + q ^ 2) - α₁ ^ (q ^ 2 + q ^ 3) * α₂ ^ (1 + q) * β₁ ^ (1 + q) * β₂ ^ (q ^ 2 +
    q ^ 3) + α₁ ^ (q ^ 2) * α₁ ^ (q ^ 3) * α₂ ^ (1 + q) * β₁ ^ (q + q ^ 2) *
    β₂ ^ (1 + q ^ 3) := by rfl
/-- Homogeneous coefficient of $c_1^3 c_2$ in `numDenLHS - numDenRHS`. -/
def numDenCoeff31 (F : Type*) [Fintype F] {E : Type*} [CommRing E] (α₁ α₂ β₁ β₂ : E) : E :=
  let q := Fintype.card F; α₁ ^ (1 + q + q ^ 2) * α₂ ^ (q ^ 3) * β₁ ^ (1 + q + q ^ 3) *
  β₂ ^ (q ^ 2) - α₁ ^ (1 + q + q ^ 2) * α₂ ^ (q ^ 3) * β₁ ^ (1 + q ^ 2 + q ^ 3) * β₂ ^ q +
  α₁ ^ (1 + q + q ^ 3) * α₂ ^ (q ^ 2) * β₁ ^ (1 + q ^ 2 + q ^ 3) * β₂ ^ q - α₁ ^ (1 + q + q ^ 3)
  * α₂ ^ (q ^ 2) * β₁ ^ (q + q ^ 2 + q ^ 3) * β₂ - α₁ ^ (1 + q ^ 2 + q ^ 3) * α₂ ^ q * β₁ ^ (1
  + q + q ^ 2) * β₂ ^ (q ^ 3) + α₁ ^ (1 + q ^ 2 + q ^ 3) * α₂ ^ q * β₁ ^ (q + q ^ 2 + q ^ 3) *
  β₂ + α₁ ^ (q + q ^ 2 + q ^ 3) * α₂ * β₁ ^ (1 + q + q ^ 2) * β₂ ^ (q ^ 3) - α₁ ^ (q + q ^ 2 +
  q ^ 3) * α₂ * β₁ ^ (1 + q + q ^ 3) * β₂ ^ (q ^ 2)
theorem numDenCoeff31_def (F : Type*) [Fintype F] {E : Type*} [CommRing E] : numDenCoeff31 F (E :=
    E) = fun α₁ α₂ β₁ β₂ ↦ let q := Fintype.card F; α₁ ^ (1 + q + q ^ 2) * α₂ ^ (q ^ 3) *
    β₁ ^ (1 + q + q ^ 3) * β₂ ^ (q ^ 2) - α₁ ^ (1 + q + q ^ 2) * α₂ ^ (q ^ 3) * β₁ ^ (1 + q ^ 2
    + q ^ 3) * β₂ ^ q + α₁ ^ (1 + q + q ^ 3) * α₂ ^ (q ^ 2) * β₁ ^ (1 + q ^ 2 + q ^ 3) * β₂ ^ q
    - α₁ ^ (1 + q + q ^ 3) * α₂ ^ (q ^ 2) * β₁ ^ (q + q ^ 2 + q ^ 3) * β₂ - α₁ ^ (1 + q ^ 2 +
    q ^ 3) * α₂ ^ q * β₁ ^ (1 + q + q ^ 2) * β₂ ^ (q ^ 3) + α₁ ^ (1 + q ^ 2 + q ^ 3) * α₂ ^ q *
    β₁ ^ (q + q ^ 2 + q ^ 3) * β₂ + α₁ ^ (q + q ^ 2 + q ^ 3) * α₂ * β₁ ^ (1 + q + q ^ 2) *
    β₂ ^ (q ^ 3) - α₁ ^ (q + q ^ 2 + q ^ 3) * α₂ * β₁ ^ (1 + q + q ^ 3) * β₂ ^ (q ^ 2) := by rfl
@[simp, grind =] theorem numDenCoeff31_apply (F : Type*) [Fintype F] {E : Type*} [CommRing E]
    (α₁ α₂ β₁ β₂ : E) : numDenCoeff31 F α₁ α₂ β₁ β₂ = let q := Fintype.card F; α₁ ^ (1 + q +
    q ^ 2) * α₂ ^ (q ^ 3) * β₁ ^ (1 + q + q ^ 3) * β₂ ^ (q ^ 2) - α₁ ^ (1 + q + q ^ 2) *
    α₂ ^ (q ^ 3) * β₁ ^ (1 + q ^ 2 + q ^ 3) * β₂ ^ q + α₁ ^ (1 + q + q ^ 3) * α₂ ^ (q ^ 2) *
    β₁ ^ (1 + q ^ 2 + q ^ 3) * β₂ ^ q - α₁ ^ (1 + q + q ^ 3) * α₂ ^ (q ^ 2) * β₁ ^ (q + q ^ 2 +
    q ^ 3) * β₂ - α₁ ^ (1 + q ^ 2 + q ^ 3) * α₂ ^ q * β₁ ^ (1 + q + q ^ 2) * β₂ ^ (q ^ 3) +
    α₁ ^ (1 + q ^ 2 + q ^ 3) * α₂ ^ q * β₁ ^ (q + q ^ 2 + q ^ 3) * β₂ + α₁ ^ (q + q ^ 2 + q ^ 3)
    * α₂ * β₁ ^ (1 + q + q ^ 2) * β₂ ^ (q ^ 3) - α₁ ^ (q + q ^ 2 + q ^ 3) * α₂ * β₁ ^ (1 + q +
    q ^ 3) * β₂ ^ (q ^ 2) := by rfl
/-- Exact homogeneous bivariate expansion of `numDenLHS - numDenRHS`: the $c_2^4$ and $c_1^4$
terms vanish, leaving `numDenCoeff13`, `numDenCoeff22`, and `numDenCoeff31`. -/
theorem numDenLHS_sub_numDenRHS (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (α₁ α₂ β₁ β₂ : E) (c₁ c₂ : F) :
    numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ - numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ =
      algebraMap F E c₁ * (algebraMap F E c₂) ^ 3 * numDenCoeff13 F α₁ α₂ β₁ β₂ +
        (algebraMap F E c₁) ^ 2 * (algebraMap F E c₂) ^ 2 * numDenCoeff22 F α₁ α₂ β₁ β₂ +
        (algebraMap F E c₁) ^ 3 * algebraMap F E c₂ * numDenCoeff31 F α₁ α₂ β₁ β₂ := by
  simp only [numDenLHS_apply, numDenRHS_apply, numDenCoeff13_apply, numDenCoeff22_apply,
    numDenCoeff31_apply, pow_add, pow_one]; ring
/-- Scaling identity relating `numDenCoeff13` to `sistemoneEq1 F (β₁ / β₂) (α₁ / α₂)`. -/
theorem numDenCoeff13_eq_sistemoneEq1 (F : Type*) [Fintype F] {E : Type*} [Field E]
    {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) : numDenCoeff13 F α₁ α₂ β₁ β₂ =
      (α₂ * β₂) ^ (1 + Fintype.card F + Fintype.card F ^ 2 + Fintype.card F ^ 3) *
        sistemoneEq1 F (β₁ / β₂) (α₁ / α₂) := by
  rw [numDenCoeff13_apply, sistemoneEq1_apply]; simp only [div_pow]; field_simp
  simp only [pow_add, pow_one]; ring
/-- Scaling identity relating `numDenCoeff22` to `sistemoneEq2 F (β₁ / β₂) (α₁ / α₂)`. -/
theorem numDenCoeff22_eq_sistemoneEq2 (F : Type*) [Fintype F] {E : Type*} [Field E]
    {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) : numDenCoeff22 F α₁ α₂ β₁ β₂ =
      (α₂ * β₂) ^ (1 + Fintype.card F + Fintype.card F ^ 2 + Fintype.card F ^ 3) *
        sistemoneEq2 F (β₁ / β₂) (α₁ / α₂) := by
  rw [numDenCoeff22_apply, sistemoneEq2_apply]; simp only [div_pow]; field_simp
  simp only [pow_add, pow_one]; ring
/-- Scaling identity relating `numDenCoeff31` to `-sistemoneEq3 F (β₁ / β₂) (α₁ / α₂)`. -/
theorem numDenCoeff31_eq_neg_sistemoneEq3 (F : Type*) [Fintype F] {E : Type*} [Field E]
    {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) : numDenCoeff31 F α₁ α₂ β₁ β₂ =
      -((α₂ * β₂) ^ (1 + Fintype.card F + Fintype.card F ^ 2 + Fintype.card F ^ 3) *
        sistemoneEq3 F (β₁ / β₂) (α₁ / α₂)) := by
  rw [numDenCoeff31_apply, sistemoneEq3_apply]; simp only [div_pow]; field_simp
  simp only [pow_add, pow_one]; ring
/-- Normalized factorization of `numDenLHS - numDenRHS` in terms of `sistemoneEq1`,
`sistemoneEq2`, and `sistemoneEq3` at $Y = \beta_1 / \beta_2$ and $Z = \alpha_1 / \alpha_2$. -/
theorem numDenLHS_sub_numDenRHS_eq_sistemone (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) (c₁ c₂ : F) :
    numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ - numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ =
      (α₂ * β₂) ^ (1 + Fintype.card F + Fintype.card F ^ 2 + Fintype.card F ^ 3) *
        (algebraMap F E c₁ * (algebraMap F E c₂) ^ 3 * sistemoneEq1 F (β₁ / β₂) (α₁ / α₂) +
          (algebraMap F E c₁) ^ 2 * (algebraMap F E c₂) ^ 2 *
            sistemoneEq2 F (β₁ / β₂) (α₁ / α₂) - (algebraMap F E c₁) ^ 3 * algebraMap F E c₂ *
            sistemoneEq3 F (β₁ / β₂) (α₁ / α₂)) := by
  rw [numDenLHS_sub_numDenRHS, numDenCoeff13_eq_sistemoneEq1 F hα₂ hβ₂,
    numDenCoeff22_eq_sistemoneEq2 F hα₂ hβ₂, numDenCoeff31_eq_neg_sistemoneEq3 F hα₂ hβ₂]; ring
/-- Vanishing of the three homogeneous coefficients is equivalent to `IsSistemoneSolution`. -/
theorem numDenCoeffs_eq_zero_iff_isSistemoneSolution (F : Type*) [Fintype F] {E : Type*}
    [Field E] {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) : (numDenCoeff13 F α₁ α₂ β₁ β₂ = 0
    ∧ numDenCoeff22 F α₁ α₂ β₁ β₂ = 0 ∧ numDenCoeff31 F α₁ α₂ β₁ β₂ = 0) ↔
      IsSistemoneSolution F (β₁ / β₂) (α₁ / α₂) := by
  have hs : (α₂ * β₂) ^ (1 + Fintype.card F + Fintype.card F ^ 2 + Fintype.card F ^ 3) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hα₂ hβ₂)
  rw [numDenCoeff13_eq_sistemoneEq1 F hα₂ hβ₂, numDenCoeff22_eq_sistemoneEq2 F hα₂ hβ₂,
    numDenCoeff31_eq_neg_sistemoneEq3 F hα₂ hβ₂, isSistemoneSolution_iff_eqs, neg_eq_zero,
    mul_eq_zero_iff_left hs, mul_eq_zero_iff_left hs, mul_eq_zero_iff_left hs]
/-- Solutions $(Y, Z) = (\beta_1 / \beta_2, \alpha_1 / \alpha_2)$ satisfy `numDenLHS = numDenRHS`
identically for all $c_1, c_2 \in F$. -/
theorem numDenLHS_eq_numDenRHS_of_isSistemoneSolution (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hsol : IsSistemoneSolution F (β₁ / β₂) (α₁ / α₂)) (c₁ c₂ : F) :
    numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ = numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ := by
  rcases hsol with ⟨h1, h2, h3⟩; apply sub_eq_zero.mp
  rw [numDenLHS_sub_numDenRHS_eq_sistemone F hα₂ hβ₂, h1, h2, h3]; ring
/-- Degree-four homogeneity of `numDenLHS` in $(c_1, c_2) \in F^2$. -/
theorem numDenLHS_mul (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (α₁ α₂ β₁ β₂ : E) (μ c₁ c₂ : F) : numDenLHS F α₁ α₂ β₁ β₂ (μ * c₁) (μ * c₂) =
      (algebraMap F E μ) ^ 4 * numDenLHS F α₁ α₂ β₁ β₂ c₁ c₂ := by
  simp only [numDenLHS_apply, map_mul]; ring
/-- Degree-four homogeneity of `numDenRHS` in $(c_1, c_2) \in F^2$. -/
theorem numDenRHS_mul (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (α₁ α₂ β₁ β₂ : E) (μ c₁ c₂ : F) : numDenRHS F α₁ α₂ β₁ β₂ (μ * c₁) (μ * c₂) =
      (algebraMap F E μ) ^ 4 * numDenRHS F α₁ α₂ β₁ β₂ c₁ c₂ := by
  simp only [numDenRHS_apply, map_mul]; ring
/-- When `¬ IsSistemoneSolution F (β₁ / β₂) (α₁ / α₂)`, at most two nonzero $\lambda \in F$
satisfy `numDenLHS F α₁ α₂ β₁ β₂ lam 1 = numDenRHS F α₁ α₂ β₁ β₂ lam 1`. -/
theorem card_numDen_ratio_solutions_le_two (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {E : Type*} [Field E] [Algebra F E] [DecidableEq E] {α₁ α₂ β₁ β₂ : E}
    (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) (hnot : ¬ IsSistemoneSolution F (β₁ / β₂) (α₁ / α₂)) :
    (Finset.univ.filter (fun lam : F ↦
        lam ≠ 0 ∧ numDenLHS F α₁ α₂ β₁ β₂ lam 1 = numDenRHS F α₁ α₂ β₁ β₂ lam 1)).card ≤ 2 := by
  let Q : Polynomial E := C (sistemoneEq1 F (β₁ / β₂) (α₁ / α₂)) +
    C (sistemoneEq2 F (β₁ / β₂) (α₁ / α₂)) * X - C (sistemoneEq3 F (β₁ / β₂) (α₁ / α₂)) * X ^ 2
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hnot (by
    have h0 := congrArg (fun p : Polynomial E ↦ p.coeff 0) hQ0
    have h1 := congrArg (fun p : Polynomial E ↦ p.coeff 1) hQ0
    have h2 := congrArg (fun p : Polynomial E ↦ p.coeff 2) hQ0
    simp only [Q, coeff_zero, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      ite_true, Nat.reduceEqDiff, ite_false, mul_one, mul_zero, add_zero, zero_add, sub_zero,
      zero_sub, neg_eq_zero] at h0 h1 h2
    exact (isSistemoneSolution_iff_eqs F (β₁ / β₂) (α₁ / α₂)).mpr ⟨h0, h1, h2⟩)
  have hQ_deg : Q.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    simp only [Q, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
      show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega, ↓reduceIte, mul_zero,
      add_zero, sub_self]
  set S := Finset.univ.filter (fun lam : F ↦
    lam ≠ 0 ∧ numDenLHS F α₁ α₂ β₁ β₂ lam 1 = numDenRHS F α₁ α₂ β₁ β₂ lam 1)
  have hsub : S.val.map (algebraMap F E) ≤ Q.roots := by
    rw [Multiset.le_iff_subset (S.nodup.map (algebraMap F E).injective)]
    rintro x hx; rcases Multiset.mem_map.mp hx with ⟨lam, hlamS, rfl⟩
    have hlam := (Finset.mem_filter.mp hlamS).2; have hsub0 := sub_eq_zero.mpr hlam.2
    simp only [numDenLHS_sub_numDenRHS_eq_sistemone F hα₂ hβ₂, map_one, one_pow, mul_one] at hsub0
    rw [mem_roots hQ_ne, IsRoot.def]; apply mul_left_cancel₀ ((map_ne_zero (algebraMap F E)).mpr
      hlam.1)
    simp only [Q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, mul_zero]
    have hs : (α₂ * β₂) ^ (1 + Fintype.card F + Fintype.card F ^ 2 + Fintype.card F ^ 3) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero hα₂ hβ₂)
    linear_combination (mul_eq_zero.mp hsub0).resolve_left hs
  exact ((Multiset.card_map _ _).symm.trans_le (Multiset.card_le_card hsub)).trans
    ((card_roots' Q).trans hQ_deg)
/-- Any finite set of pairwise non-$F$-proportional pairs $(c_1, c_2) \in F^2$ with
$c_1 c_2 \ne 0$ solving `numDenLHS = numDenRHS` has cardinality at most $2$ when
`¬ IsSistemoneSolution` holds. -/
theorem card_nonProportional_numDen_solutions_le_two (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {α₁ α₂ β₁ β₂ : E} (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hnot : ¬ IsSistemoneSolution F (β₁ / β₂) (α₁ / α₂)) (P : Finset (F × F))
    (hsol : ∀ p ∈ P, p.1 * p.2 ≠ 0 ∧
      numDenLHS F α₁ α₂ β₁ β₂ p.1 p.2 = numDenRHS F α₁ α₂ β₁ β₂ p.1 p.2)
    (hnonprop : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ μ : F, q ≠ (μ * p.1, μ * p.2)) : P.card ≤ 2 := by
  classical
  refine (Finset.card_le_card_of_injOn (fun p : F × F ↦ p.1 / p.2) (fun p hp ↦ ?_)
    (fun p hp q hq (hdiv : p.1 / p.2 = q.1 / q.2) ↦ by_contra fun hpq ↦ ?_)).trans
    (card_numDen_ratio_solutions_le_two F hα₂ hβ₂ hnot)
  · obtain ⟨hnz, heq⟩ := hsol p hp; have hp2 := right_ne_zero_of_mul hnz
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      div_ne_zero (left_ne_zero_of_mul hnz) hp2, ?_⟩)
    have hL := numDenLHS_mul F α₁ α₂ β₁ β₂ p.2 (p.1 / p.2) 1
    have hR := numDenRHS_mul F α₁ α₂ β₁ β₂ p.2 (p.1 / p.2) 1
    rw [mul_div_cancel₀ p.1 hp2, mul_one p.2] at hL hR
    exact mul_left_cancel₀ (pow_ne_zero 4 ((map_ne_zero (algebraMap F E)).mpr hp2))
      (by rw [← hL, ← hR, heq])
  · have hp2 := right_ne_zero_of_mul (hsol p hp).1; have hq2 := right_ne_zero_of_mul (hsol q hq).1
    exact hnonprop p hp q hq hpq (q.2 / p.2) (Prod.ext ((div_mul_cancel₀ q.1 hq2).symm.trans
      (by rw [← hdiv]; ring)) (div_mul_cancel₀ q.2 hp2).symm)
end NumDenEquation

/-! ### 3. Solution Branches and Complete Classification Over Degree-Four Extensions -/
section Classification

/-- First solution branch `(C1)`: $Y \in \mathbb{F}_q$ or $Z \in \mathbb{F}_q$. -/
def SistemoneC1 (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] (Y Z : E) : Prop :=
  Y ∈ IntermediateField.frobeniusPow F E 1 ∨ Z ∈ IntermediateField.frobeniusPow F E 1
theorem sistemoneC1_def (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] :
    SistemoneC1 F E = fun Y Z ↦ Y ∈ IntermediateField.frobeniusPow F E 1 ∨
      Z ∈ IntermediateField.frobeniusPow F E 1 := by rfl
@[simp, grind =] theorem sistemoneC1_iff (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] (Y Z : E) : SistemoneC1 F E Y Z ↔ Y ∈ IntermediateField.frobeniusPow F E 1 ∨
      Z ∈ IntermediateField.frobeniusPow F E 1 := by exact Iff.rfl
/-- Second solution branch `(C2)`: $Y \notin \mathbb{F}_{q^2}$ and $Z = \rho Y^{q + 1}$ for some
$\rho \in \mathbb{F}_q^\times$. -/
def SistemoneC2 (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] (Y Z : E) : Prop :=
  Y ∉ IntermediateField.frobeniusPow F E 2 ∧
    ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1)
theorem sistemoneC2_def (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] :
    SistemoneC2 F E = fun Y Z ↦ Y ∉ IntermediateField.frobeniusPow F E 2 ∧
      ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1) := by rfl
@[simp, grind =] theorem sistemoneC2_iff (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] (Y Z : E) : SistemoneC2 F E Y Z ↔ Y ∉ IntermediateField.frobeniusPow F E 2 ∧
      ∃ ρ : Fˣ, Z = algebraMap F E (ρ : F) * Y ^ (Fintype.card F + 1) := by exact Iff.rfl
/-- Third solution branch `(C3)`: $Z \notin \mathbb{F}_{q^2}$ and $Y = \rho / Z^{q^2 + q}$ for
some $\rho \in \mathbb{F}_q^\times$. -/
def SistemoneC3 (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] (Y Z : E) : Prop :=
  Z ∉ IntermediateField.frobeniusPow F E 2 ∧
    ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F)
theorem sistemoneC3_def (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] :
    SistemoneC3 F E = fun Y Z ↦ Z ∉ IntermediateField.frobeniusPow F E 2 ∧
      ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F) := by rfl
@[simp, grind =] theorem sistemoneC3_iff (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] (Y Z : E) : SistemoneC3 F E Y Z ↔ Z ∉ IntermediateField.frobeniusPow F E 2 ∧
      ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F) := by
  exact Iff.rfl

private lemma algebraMap_pow_card_pow {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (c : F) (k : ℕ) : (algebraMap F E c) ^ (Fintype.card F ^ k) = algebraMap F E c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ← map_pow, FiniteField.pow_card]
private lemma mem_frob1 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 1 ↔ x ^ Fintype.card F = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card, pow_one]
private lemma mem_frob2 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 2 ↔ x ^ (Fintype.card F ^ 2) = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card]
private lemma pow_card4 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (x : E) : x ^ (Fintype.card F ^ 4) = x := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F; let _ : Fintype E := Fintype.ofFinite E
  have hc : Fintype.card E = Fintype.card F ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [← hc]; exact FiniteField.pow_card x
private lemma pow_card_inj (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {a b : E} (hab : a ^ Fintype.card F = b ^ Fintype.card F) : a = b := by
  have h (x : E) := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  simp only [pow_one, Nat.card_eq_fintype_card] at h
  exact (FiniteField.frobeniusAlgHom F E).injective (by
    change (FiniteField.frobeniusAlgHom F E) a = (FiniteField.frobeniusAlgHom F E) b; rwa [h, h])
private lemma exists_units_of_frob1 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {r : E} (hr0 : r ≠ 0) (hrq : r ^ Fintype.card F = r) :
    ∃ ρ : Fˣ, algebraMap F E (ρ : F) = r := by
  have hr : r ∈ IntermediateField.frobeniusPow F E 1 := mem_frob1.mpr hrq
  rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hr
  rcases hr with ⟨c, hc⟩; exact ⟨Units.mk0 c (fun h0 ↦ hr0 (by rw [← hc, h0, map_zero])), hc⟩

/-- Branches `(C1)` and `(C2)` are mutually exclusive. -/
theorem not_sistemoneC1_and_sistemoneC2 {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (Y Z : E) : ¬ (SistemoneC1 F E Y Z ∧ SistemoneC2 F E Y Z) := by
  rintro ⟨h1, hY2, ρ, rfl⟩; have hY0 : Y ≠ 0 := fun h0 ↦ hY2 (h0 ▸ zero_mem _)
  rcases h1 with hY1 | hZ1
  · exact hY2 (IntermediateField.frobeniusPow_le_of_dvd ⟨2, rfl⟩ hY1)
  · rw [mem_frob1, mul_pow, ← map_pow, FiniteField.pow_card, ← pow_mul] at hZ1
    have hp := mul_left_cancel₀ ((map_ne_zero (algebraMap F E)).mpr ρ.ne_zero) hZ1
    set q := Fintype.card F
    rw [show (q + 1) * q = q + q ^ 2 by ring, pow_add, pow_add, pow_one] at hp
    exact hY2 (mem_frob2.mpr (mul_left_cancel₀ (pow_ne_zero q hY0) hp))
/-- Branches `(C1)` and `(C3)` are mutually exclusive. -/
theorem not_sistemoneC1_and_sistemoneC3 {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (Y Z : E) : ¬ (SistemoneC1 F E Y Z ∧ SistemoneC3 F E Y Z) := by
  rintro ⟨h1, hZ2, ρ, rfl⟩; have hZ0 : Z ≠ 0 := fun h0 ↦ hZ2 (h0 ▸ zero_mem _)
  rcases h1 with hY1 | hZ1
  · set q := Fintype.card F
    rw [mem_frob1, div_pow, ← map_pow, FiniteField.pow_card, ← pow_mul,
      div_eq_div_iff (pow_ne_zero _ hZ0) (pow_ne_zero _ hZ0)] at hY1
    have hp := (mul_left_cancel₀ ((map_ne_zero (algebraMap F E)).mpr ρ.ne_zero) hY1).symm
    rw [show (q ^ 2 + q) * q = q ^ 2 + q ^ 3 by ring, pow_add, pow_add] at hp
    exact hZ2 (mem_frob2.mpr (pow_card_inj F (by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
                                                 exact mul_left_cancel₀ (pow_ne_zero _ hZ0) hp)))
  · exact hZ2 (IntermediateField.frobeniusPow_le_of_dvd ⟨2, rfl⟩ hZ1)
/-- Over $[E : F] = 4$, branches `(C2)` and `(C3)` are mutually exclusive. -/
theorem not_sistemoneC2_and_sistemoneC3 {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) (Y Z : E) :
    ¬ (SistemoneC2 F E Y Z ∧ SistemoneC3 F E Y Z) := by
  rintro ⟨⟨hY2, ρ', hZ⟩, ⟨hZ2, ρ, hY⟩⟩; set q := Fintype.card F
  have hY0 : Y ≠ 0 := fun h0 ↦ hY2 (h0 ▸ zero_mem _)
  have hZ0 : Z ≠ 0 := fun h0 ↦ hZ2 (h0 ▸ zero_mem _)
  have hYZ := (hY ▸ div_mul_cancel₀ _ (pow_ne_zero _ hZ0) :
    Y * Z ^ (q ^ 2 + q) = algebraMap F E (ρ : F))
  rw [hZ, mul_pow, pow_add, algebraMap_pow_card_pow _ 2, ← map_pow, FiniteField.pow_card,
    ← map_mul, ← sq, ← pow_mul] at hYZ
  set W := algebraMap F E ((ρ' : F) ^ 2) * Y ^ (1 + q + q ^ 2 + q ^ 3)
  have hWY : W * Y ^ (q ^ 2) = algebraMap F E (ρ : F) := by
    dsimp [W]; rw [mul_assoc, ← pow_add, show (1 + q + q ^ 2 + q ^ 3) + q ^ 2 =
      1 + (q + 1) * (q ^ 2 + q) by ring, pow_add, pow_one]; linear_combination hYZ
  have hWq : W ^ q = W := by
    dsimp [W]; rw [mul_pow, ← map_pow, FiniteField.pow_card, ← pow_mul, show (1 + q + q ^ 2 +
      q ^ 3) * q = (q + q ^ 2 + q ^ 3) + q ^ 4 by ring, pow_add, pow_card4 hdim, ← pow_succ,
      show q + q ^ 2 + q ^ 3 + 1 = 1 + q + q ^ 2 + q ^ 3 by ring]
  have hWYq : (W * Y ^ (q ^ 2)) ^ q = W * Y ^ (q ^ 2) := by
    rw [hWY, ← map_pow, FiniteField.pow_card]
  rw [mul_pow, hWq] at hWYq
  have hYq3 := mul_left_cancel₀ (mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr
    (pow_ne_zero 2 ρ'.ne_zero)) (pow_ne_zero (1 + q + q ^ 2 + q ^ 3) hY0)) hWYq
  exact hY2 (IntermediateField.frobeniusPow_le_of_dvd ⟨2, rfl⟩ (mem_frob1.mpr (pow_card_inj F
    (pow_card_inj F (by rw [← pow_mul Y q q, ← sq, hYq3, sq, pow_mul])))))
/-- Over $[E : F] = 4$, `SistemoneC1`, `SistemoneC2`, and `SistemoneC3` are pairwise disjoint. -/
theorem sistemone_branches_pairwise_disjoint {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) (Y Z : E) :
    ¬ (SistemoneC1 F E Y Z ∧ SistemoneC2 F E Y Z) ∧
      ¬ (SistemoneC1 F E Y Z ∧ SistemoneC3 F E Y Z) ∧
      ¬ (SistemoneC2 F E Y Z ∧ SistemoneC3 F E Y Z) :=
  ⟨not_sistemoneC1_and_sistemoneC2 Y Z,
    not_sistemoneC1_and_sistemoneC3 Y Z, not_sistemoneC2_and_sistemoneC3 hdim Y Z⟩
private lemma four_factor_diff_eq_sistemoneF {R : Type*} [CommRing R] (t y0 y1 y2 y3 z0 z1 z2 z3 :
    R) : (t - z2 * y1) * (t - z3 * y2) * (t - z0 * y3) * (t - z1 * y0) -
      (t - z2 * y0) * (t - z3 * y1) * (t - z0 * y2) * (t - z1 * y3) =
    -t ^ 3 * sistemoneF1 y0 y1 y2 y3 z0 z1 z2 z3 + t ^ 2 * sistemoneF2 y0 y1 y2 y3 z0 z1 z2 z3 +
      t * sistemoneF3 y0 y1 y2 y3 z0 z1 z2 z3 := by
  rw [sistemoneF1_apply, sistemoneF2_apply, sistemoneF3_apply]; ring
private lemma isSistemoneSolution_iff_orbit_match {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 4) (Y Z : E) :
    IsSistemoneSolution F Y Z ↔ let q := Fintype.card F
      Z ^ (q ^ 2) * Y = Z ^ (q ^ 2) * Y ^ q ∨ Z ^ (q ^ 2) * Y = Z ^ (q ^ 3) * Y ^ (q ^ 2) ∨
        Z ^ (q ^ 2) * Y = Z * Y ^ (q ^ 3) ∨ Z ^ (q ^ 2) * Y = Z ^ q * Y := by
  open Polynomial in
  set q := Fintype.card F
  set a0 := Z ^ (q ^ 2) * Y ^ q; set a1 := Z ^ (q ^ 3) * Y ^ (q ^ 2)
  set a2 := Z * Y ^ (q ^ 3); set a3 := Z ^ q * Y; set b0 := Z ^ (q ^ 2) * Y
  set b1 := Z ^ (q ^ 3) * Y ^ q; set b2 := Z * Y ^ (q ^ 2); set b3 := Z ^ q * Y ^ (q ^ 3)
  constructor
  · intro hsol; rw [isSistemoneSolution_iff_sistemoneF] at hsol; rcases hsol with ⟨hf1, hf2, hf3⟩
    have hid := four_factor_diff_eq_sistemoneF b0 (Y ^ (q ^ 0)) (Y ^ (q ^ 1)) (Y ^ (q ^ 2))
      (Y ^ (q ^ 3)) (Z ^ (q ^ 0)) (Z ^ (q ^ 1)) (Z ^ (q ^ 2)) (Z ^ (q ^ 3))
    rw [hf1, hf2, hf3] at hid; simp only [pow_zero, pow_one, mul_zero, add_zero] at hid
    simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using
      (by linear_combination hid : (b0 - a0) * (b0 - a1) * (b0 - a2) * (b0 - a3) = 0)
  · intro horb
    have hZ4 : Z ^ (q ^ 3 * q) = Z := by rw [show q ^ 3 * q = q ^ 4 by ring, pow_card4 hdim Z]
    have hY4 : Y ^ (q ^ 3 * q) = Y := by rw [show q ^ 3 * q = q ^ 4 by ring, pow_card4 hdim Y]
    have hpow : a0 ^ q = a1 ∧ a1 ^ q = a2 ∧ a2 ^ q = a3 ∧ a3 ^ q = a0 ∧
        b0 ^ q = b1 ∧ b1 ^ q = b2 ∧ b2 ^ q = b3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [a0, a1, a2, a3, b0, b1, b2, b3, mul_pow, ← pow_mul, hZ4, hY4, sq] <;> ring_nf
    let L (u : E) : Polynomial E := X - C u
    have hcyc : ∀ {c0 c1 c2 c3 : E}, b0 = c0 → c0 ^ q = c1 → c1 ^ q = c2 → c2 ^ q = c3 →
        L c0 * L c1 * L c2 * L c3 = L b0 * L b1 * L b2 * L b3 := by
      rintro c0 c1 c2 c3 rfl hc0 hc1 hc2
      rw [hpow.2.2.2.2.1] at hc0; subst hc0; rw [hpow.2.2.2.2.2.1] at hc1; subst hc1
      rw [hpow.2.2.2.2.2.2] at hc2; subst hc2; rfl
    have hpoly_eq : L a0 * L a1 * L a2 * L a3 = L b0 * L b1 * L b2 * L b3 := by
      rcases horb with h0 | h1 | h2 | h3
      · exact hcyc h0 hpow.1 hpow.2.1 hpow.2.2.1
      · exact (by ring : L a0 * L a1 * L a2 * L a3 = L a1 * L a2 * L a3 * L a0).trans
          (hcyc h1 hpow.2.1 hpow.2.2.1 hpow.2.2.2.1)
      · exact (by ring : L a0 * L a1 * L a2 * L a3 = L a2 * L a3 * L a0 * L a1).trans
          (hcyc h2 hpow.2.2.1 hpow.2.2.2.1 hpow.1)
      · exact (by ring : L a0 * L a1 * L a2 * L a3 = L a3 * L a0 * L a1 * L a2).trans
          (hcyc h3 hpow.2.2.2.1 hpow.1 hpow.2.1)
    have hidP := four_factor_diff_eq_sistemoneF X (C (Y ^ (q ^ 0))) (C (Y ^ (q ^ 1)))
      (C (Y ^ (q ^ 2))) (C (Y ^ (q ^ 3))) (C (Z ^ (q ^ 0))) (C (Z ^ (q ^ 1))) (C (Z ^ (q ^ 2)))
      (C (Z ^ (q ^ 3)))
    simp only [sistemoneF1_apply, sistemoneF2_apply, sistemoneF3_apply, ← map_mul, ← map_sub,
      ← map_add] at hidP
    simp only [← sistemoneF1_apply, ← sistemoneF2_apply, ← sistemoneF3_apply, pow_zero, pow_one]
      at hidP
    rw [sub_eq_zero.mpr (by simpa [L, a0, a1, a2, a3, b0, b1, b2, b3] using hpoly_eq)] at hidP
    have hidP' : -(X ^ 3 * C (sistemoneEq1 F Y Z)) + X ^ 2 * C (sistemoneEq2 F Y Z) +
        X * C (sistemoneEq3 F Y Z) = 0 := by
      rw [sistemoneEq1_eq_sistemoneF1, sistemoneEq2_eq_sistemoneF2, sistemoneEq3_eq_sistemoneF3]
      simpa only [pow_zero, pow_one, neg_mul] using hidP.symm
    have hc (k : ℕ) := congrArg (fun p : Polynomial E ↦ p.coeff k) hidP'
    have hc3 := hc 3; have hc2 := hc 2; have hc1 := hc 1
    simp only [coeff_add, coeff_neg, coeff_mul_C, coeff_X_pow, coeff_X, coeff_zero, ite_true,
      Nat.reduceEqDiff, ite_false, one_mul, zero_mul, neg_zero, add_zero, zero_add,
      neg_eq_zero] at hc3 hc2 hc1
    rw [isSistemoneSolution_iff_eqs]; exact ⟨hc3, hc2, hc1⟩
/-- Complete classification of `IsSistemoneSolution` over a degree-four extension $[E : F] = 4$
into `SistemoneC1`, `SistemoneC2`, and `SistemoneC3`. -/
theorem thm_o_sistemone {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (Y Z : E) : IsSistemoneSolution F Y Z ↔
      SistemoneC1 F E Y Z ∨ SistemoneC2 F E Y Z ∨ SistemoneC3 F E Y Z := by
  rw [isSistemoneSolution_iff_orbit_match hdim]; set q := Fintype.card F
  constructor
  · intro horb
    by_cases hY0 : Y = 0; · exact Or.inl (Or.inl (hY0 ▸ zero_mem _))
    by_cases hZ0 : Z = 0; · exact Or.inl (Or.inr (hZ0 ▸ zero_mem _))
    rcases horb with h0 | h1 | h2 | h3
    · exact Or.inl (Or.inl (mem_frob1.mpr (mul_left_cancel₀ (pow_ne_zero _ hZ0) h0).symm))
    · have hpow := congrArg (· ^ (q ^ 2)) h1; simp only [mul_pow, ← pow_mul] at hpow
      rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring, show q ^ 3 * q ^ 2 = q ^ 4 * q by ring,
        pow_mul, pow_card4 hdim Z, pow_card4 hdim Y] at hpow
      obtain ⟨ρ, hρ⟩ := exists_units_of_frob1 (div_ne_zero hZ0 (pow_ne_zero _ hY0)) (by
        rw [div_pow, ← pow_mul, div_eq_div_iff (pow_ne_zero _ hY0) (pow_ne_zero _ hY0),
          show (q + 1) * q = q ^ 2 + q by ring, pow_add, pow_add, pow_one]
        linear_combination (norm := ring) -Y ^ q * hpow)
      have hZ := hρ ▸ (div_mul_cancel₀ Z (pow_ne_zero _ hY0)).symm
      by_cases hY2 : Y ∈ IntermediateField.frobeniusPow F E 2
      · exact Or.inl (Or.inr (mem_frob1.mpr (by rw [hZ, mul_pow, ← map_pow, FiniteField.pow_card,
          ← pow_mul, show (q + 1) * q = q ^ 2 + q by ring, pow_add, mem_frob2.mp hY2, pow_add,
          pow_one, mul_comm Y])))
      · exact Or.inr (Or.inl ⟨hY2, ρ, hZ⟩)
    · have hpow := congrArg (· ^ q) h2; simp only [mul_pow, ← pow_mul] at hpow
      rw [show q ^ 2 * q = q ^ 3 by ring, show q ^ 3 * q = q ^ 4 by ring, pow_card4 hdim Y]
        at hpow
      obtain ⟨ρ, hρ⟩ := exists_units_of_frob1 (mul_ne_zero hY0 (pow_ne_zero _ hZ0)) (by
        rw [mul_pow, ← pow_mul, show (q ^ 2 + q) * q = q ^ 3 + q ^ 2 by ring, pow_add, pow_add]
        linear_combination (norm := ring) Z ^ (q ^ 2) * hpow)
      have hY := hρ ▸ (mul_div_cancel_right₀ Y (pow_ne_zero _ hZ0)).symm
      by_cases hZ2 : Z ∈ IntermediateField.frobeniusPow F E 2
      · exact Or.inl (Or.inl (mem_frob1.mpr (by rw [hY, div_pow, ← map_pow, FiniteField.pow_card,
          pow_add, mem_frob2.mp hZ2, mul_pow, ← pow_mul, ← sq, mem_frob2.mp hZ2, mul_comm])))
      · exact Or.inr (Or.inr ⟨hZ2, ρ, hY⟩)
    · exact Or.inl (Or.inr (mem_frob1.mpr (pow_card_inj F (by
        rw [← pow_mul, ← sq]; exact mul_right_cancel₀ hY0 h3))))
  · rintro (hC1 | ⟨_, ρ, rfl⟩ | ⟨hZ2, ρ, rfl⟩)
    · rcases hC1 with hY1 | hZ1
      · exact Or.inl (by rw [mem_frob1.mp hY1])
      · have hZ1' := mem_frob1.mp hZ1
        exact Or.inr (Or.inr (Or.inr (by rw [sq, pow_mul, hZ1', hZ1'])))
    · right; left; simp only [mul_pow, ← pow_mul]
      rw [algebraMap_pow_card_pow _ 2, algebraMap_pow_card_pow _ 3, show (q + 1) * q ^ 2 =
        q ^ 3 + q ^ 2 by ring, show (q + 1) * q ^ 3 = q ^ 4 + q ^ 3 by ring, pow_add, pow_add,
        pow_card4 hdim Y]; ring
    · right; right; left; have hZ0 : Z ≠ 0 := fun h0 ↦ hZ2 (h0 ▸ zero_mem _)
      rw [div_pow, algebraMap_pow_card_pow _ 3, show (Z ^ (q ^ 2 + q)) ^ (q ^ 3) = Z ^ q * Z by
        rw [← pow_mul, show (q ^ 2 + q) * q ^ 3 = q ^ 4 * q + q ^ 4 by ring, pow_add, pow_mul,
          pow_card4 hdim Z], mul_div_assoc', mul_div_assoc', div_eq_div_iff (pow_ne_zero _ hZ0)
        (mul_ne_zero (pow_ne_zero _ hZ0) hZ0), pow_add]; ring
end Classification
end Papers.arxiv_2201_08242

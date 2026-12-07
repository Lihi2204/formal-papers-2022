module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud Soufbaf, Gholam Reza Rokni Lamouki,
   Khosro Tajbakhsh, "Dynamics of Performances in a Competitive Model", arXiv:2212.07630v4,
   https://arxiv.org/abs/2212.07630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2212_07630.Model

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-!
# Equilibria, Cardano Cubic Reduction, Shifted Expansion, and Linearizations

Equilibria, origin Jacobian `J_0` (Eq. (16)), Cardano cubic reduction (Eq. (8)),
positivity Regions I & II, 4th-order shifted expansion (Eq. (17)), and Jacobian `J_1(δ)`
for the dimensionless LV-RM model (`RO_LV-RM.tex`, L192–225, L253–310) under standard axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2212_07630

/-! ### 1. Equilibria and Origin Linearization (`J_0`) -/

/-- Equilibrium predicate for the dimensionless LV-RM vector field on `positiveDenominatorSet`. -/
@[expose] def IsEquilibrium (φ : LVRMCoefficients) (x : Fin 3 → ℝ) : Prop :=
  x ∈ positiveDenominatorSet φ ∧ lvrmField φ x = 0
lemma isEquilibrium_def (φ) :
    IsEquilibrium φ = fun x ↦ x ∈ positiveDenominatorSet φ ∧ lvrmField φ x = 0 := rfl
@[simp, grind =] lemma isEquilibrium_iff (φ x) :
    IsEquilibrium φ x ↔ x ∈ positiveDenominatorSet φ ∧ lvrmField φ x = 0 := Iff.rfl

/-- Strictly positive equilibrium predicate for the dimensionless LV-RM system. -/
@[expose] def IsStrictPositiveEquilibrium (φ : LVRMCoefficients) (x : Fin 3 → ℝ) : Prop :=
  IsEquilibrium φ x ∧ ∀ i, 0 < x i
lemma isStrictPositiveEquilibrium_def (φ) :
    IsStrictPositiveEquilibrium φ = fun x ↦ IsEquilibrium φ x ∧ ∀ i, 0 < x i := rfl
@[simp, grind =] lemma isStrictPositiveEquilibrium_iff (φ x) :
    IsStrictPositiveEquilibrium φ x ↔ IsEquilibrium φ x ∧ ∀ i, 0 < x i := Iff.rfl

/-- The origin `0 : Fin 3 → ℝ` is always an equilibrium of `lvrmField φ`. -/
theorem zero_isEquilibrium (φ : LVRMCoefficients) : IsEquilibrium φ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [lvrmField_def]

/-- Jacobian matrix `J_0 = diag(1, -μ, -ν)` of `lvrmField φ` at the origin. -/
@[expose] def jacobianOrigin (φ : LVRMCoefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -φ.mu, -φ.nu]
lemma jacobianOrigin_def : jacobianOrigin = fun φ ↦ Matrix.diagonal ![1, -φ.mu, -φ.nu] := rfl
@[simp, grind =] lemma jacobianOrigin_mulVec (φ v) :
    (jacobianOrigin φ).mulVec v = ![v 0, -φ.mu * v 1, -φ.nu * v 2] := by
  ext i; fin_cases i <;> simp [jacobianOrigin_def, Matrix.mulVec_diagonal]
@[simp, grind =] lemma jacobianOrigin_apply_same (φ i) :
    jacobianOrigin φ i i = ![1, -φ.mu, -φ.nu] i := by simp [jacobianOrigin_def]
@[simp, grind =] lemma jacobianOrigin_apply_of_ne (φ) {i j : Fin 3} (hij : i ≠ j) :
    jacobianOrigin φ i j = 0 := by simp [jacobianOrigin_def, hij]

/-- Factored characteristic polynomial of `J_0 = diag(1, -μ, -ν)`. -/
theorem charpoly_jacobianOrigin (φ : LVRMCoefficients) : (jacobianOrigin φ).charpoly =
    (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C φ.mu) *
      (Polynomial.X + Polynomial.C φ.nu) := by
  rw [jacobianOrigin_def, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp [sub_eq_add_neg, mul_assoc]

/-- Expanded negated characteristic polynomial matching Eq. (16). -/
theorem neg_charpoly_jacobianOrigin_eq (φ : LVRMCoefficients) : -(jacobianOrigin φ).charpoly =
    -Polynomial.X ^ 3 + Polynomial.C (-φ.mu - φ.nu + 1) * Polynomial.X ^ 2 +
      Polynomial.C (φ.mu * (-φ.nu) + φ.mu + φ.nu) * Polynomial.X +
      Polynomial.C (φ.mu * φ.nu) := by
  rw [charpoly_jacobianOrigin]; simp only [map_add, map_sub, map_neg, map_mul, map_one]; ring

/-- The eigenvalues of `J_0` are `{1, -φ.mu, -φ.nu}`. -/
theorem isRoot_charpoly_jacobianOrigin_iff (φ : LVRMCoefficients) (r : ℝ) :
    (jacobianOrigin φ).charpoly.IsRoot r ↔ r = 1 ∨ r = -φ.mu ∨ r = -φ.nu := by
  rw [Polynomial.IsRoot, charpoly_jacobianOrigin]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-! ### 2. Positive Equilibrium Cubic Reduction and Cardano Formula (Eq. (8)) -/

/-- Auxiliary combination `υ(φ) = a α β`. -/
@[expose] def equilUpsilon (φ : LVRMCoefficients) : ℝ := φ.a * φ.alpha * φ.beta
lemma equilUpsilon_def : equilUpsilon = fun φ ↦ φ.a * φ.alpha * φ.beta := rfl
@[simp, grind =] lemma equilUpsilon_apply (φ) : equilUpsilon φ = φ.a * φ.alpha * φ.beta := rfl

/-- Auxiliary combination `ξ(φ) = α b β`. -/
@[expose] def equilXi (φ : LVRMCoefficients) : ℝ := φ.alpha * φ.b * φ.beta
lemma equilXi_def : equilXi = fun φ ↦ φ.alpha * φ.b * φ.beta := rfl
@[simp, grind =] lemma equilXi_apply (φ) : equilXi φ = φ.alpha * φ.b * φ.beta := rfl

/-- Leading cubic coefficient `C_3(φ) = -b υ(φ)`. -/
@[expose] def equilCubicC3 (φ : LVRMCoefficients) : ℝ := -φ.b * equilUpsilon φ
lemma equilCubicC3_def : equilCubicC3 = fun φ ↦ -φ.b * equilUpsilon φ := rfl
@[simp, grind =] lemma equilCubicC3_apply (φ) :
    equilCubicC3 φ = -φ.b * (φ.a * φ.alpha * φ.beta) := rfl

/-- Quadratic cubic coefficient `C_2(φ) = b υ(φ) - ξ(φ) - υ(φ)`. -/
@[expose] def equilCubicC2 (φ : LVRMCoefficients) : ℝ :=
  φ.b * equilUpsilon φ - equilXi φ - equilUpsilon φ
lemma equilCubicC2_def :
    equilCubicC2 = fun φ ↦ φ.b * equilUpsilon φ - equilXi φ - equilUpsilon φ := rfl
@[simp, grind =] lemma equilCubicC2_apply (φ) : equilCubicC2 φ =
    φ.b * (φ.a * φ.alpha * φ.beta) - φ.alpha * φ.b * φ.beta - φ.a * φ.alpha * φ.beta := rfl

/-- Linear cubic coefficient `C_1(φ)`. -/
@[expose] def equilCubicC1 (φ : LVRMCoefficients) : ℝ :=
  -(-φ.a * φ.beta * φ.mu + φ.alpha * φ.beta - φ.alpha * φ.b * φ.nu + φ.beta * φ.c +
    φ.alpha * φ.d - equilXi φ - equilUpsilon φ)
lemma equilCubicC1_def : equilCubicC1 = fun φ ↦ -(-φ.a * φ.beta * φ.mu + φ.alpha * φ.beta -
    φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d - equilXi φ - equilUpsilon φ) := rfl
@[simp, grind =] lemma equilCubicC1_apply (φ) : equilCubicC1 φ =
    -(-φ.a * φ.beta * φ.mu + φ.alpha * φ.beta - φ.alpha * φ.b * φ.nu + φ.beta * φ.c +
      φ.alpha * φ.d - φ.alpha * φ.b * φ.beta - φ.a * φ.alpha * φ.beta) := rfl

/-- Constant cubic coefficient `C_0(φ) = α β + α ν + β μ`. -/
@[expose] def equilCubicC0 (φ : LVRMCoefficients) : ℝ :=
  φ.alpha * φ.beta + φ.alpha * φ.nu + φ.beta * φ.mu
lemma equilCubicC0_def :
    equilCubicC0 = fun φ ↦ φ.alpha * φ.beta + φ.alpha * φ.nu + φ.beta * φ.mu := rfl
@[simp, grind =] lemma equilCubicC0_apply (φ) :
    equilCubicC0 φ = φ.alpha * φ.beta + φ.alpha * φ.nu + φ.beta * φ.mu := rfl

/-- Denominator `-a β μ + b β μ + β c + α d` of `Y^*` in Eq. (8). -/
@[expose] def denomY (φ : LVRMCoefficients) : ℝ :=
  -φ.a * φ.beta * φ.mu + φ.b * φ.beta * φ.mu + φ.beta * φ.c + φ.alpha * φ.d
lemma denomY_def : denomY = fun φ ↦
    -φ.a * φ.beta * φ.mu + φ.b * φ.beta * φ.mu + φ.beta * φ.c + φ.alpha * φ.d := rfl
@[simp, grind =] lemma denomY_apply (φ) :
    denomY φ = -φ.a * φ.beta * φ.mu + φ.b * φ.beta * φ.mu + φ.beta * φ.c + φ.alpha * φ.d := rfl

/-- Denominator `a α ν - α b ν + β c + α d` of `Z^*` in Eq. (8). -/
@[expose] def denomZ (φ : LVRMCoefficients) : ℝ :=
  φ.a * φ.alpha * φ.nu - φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d
lemma denomZ_def : denomZ = fun φ ↦
    φ.a * φ.alpha * φ.nu - φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d := rfl
@[simp, grind =] lemma denomZ_apply (φ) :
    denomZ φ = φ.a * φ.alpha * φ.nu - φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d := rfl

/-- Rational expression `Y^*(X)` from Eq. (8). -/
@[expose] def rationalY (φ : LVRMCoefficients) (X : ℝ) : ℝ :=
  (-φ.a * φ.alpha * φ.d * X ^ 2 + φ.a * φ.alpha * φ.d * X + φ.a * φ.mu * φ.nu - φ.b * φ.mu *
    φ.nu - φ.c * φ.nu + φ.alpha * φ.d + φ.d * φ.mu - φ.alpha * φ.d * X) /
    (-φ.a * φ.beta * φ.mu + φ.b * φ.beta * φ.mu + φ.beta * φ.c + φ.alpha * φ.d)
lemma rationalY_def (φ) : rationalY φ = fun X ↦ (-φ.a * φ.alpha * φ.d * X ^ 2 +
    φ.a * φ.alpha * φ.d * X + φ.a * φ.mu * φ.nu - φ.b * φ.mu * φ.nu - φ.c * φ.nu +
    φ.alpha * φ.d + φ.d * φ.mu - φ.alpha * φ.d * X) /
    (-φ.a * φ.beta * φ.mu + φ.b * φ.beta * φ.mu + φ.beta * φ.c + φ.alpha * φ.d) := rfl
@[simp, grind =] lemma rationalY_apply (φ X) : rationalY φ X =
    (-φ.a * φ.alpha * φ.d * X ^ 2 + φ.a * φ.alpha * φ.d * X + φ.a * φ.mu * φ.nu - φ.b * φ.mu *
      φ.nu - φ.c * φ.nu + φ.alpha * φ.d + φ.d * φ.mu - φ.alpha * φ.d * X) /
      (-φ.a * φ.beta * φ.mu + φ.b * φ.beta * φ.mu + φ.beta * φ.c + φ.alpha * φ.d) := rfl

/-- Rational expression `Z^*(X)` from Eq. (8). -/
@[expose] def rationalZ (φ : LVRMCoefficients) (X : ℝ) : ℝ :=
  (-φ.a * φ.mu * φ.nu - φ.b * φ.beta * φ.c * X ^ 2 + φ.b * φ.beta * φ.c * X + φ.b * φ.mu *
    φ.nu + φ.beta * φ.c + φ.c * φ.nu - φ.beta * φ.c * X - φ.d * φ.mu) /
    (φ.a * φ.alpha * φ.nu - φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d)
lemma rationalZ_def (φ) : rationalZ φ = fun X ↦ (-φ.a * φ.mu * φ.nu - φ.b * φ.beta * φ.c * X ^ 2 +
    φ.b * φ.beta * φ.c * X + φ.b * φ.mu * φ.nu + φ.beta * φ.c + φ.c * φ.nu - φ.beta * φ.c * X -
    φ.d * φ.mu) / (φ.a * φ.alpha * φ.nu - φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d) :=
  rfl
@[simp, grind =] lemma rationalZ_apply (φ X) : rationalZ φ X =
    (-φ.a * φ.mu * φ.nu - φ.b * φ.beta * φ.c * X ^ 2 + φ.b * φ.beta * φ.c * X + φ.b * φ.mu *
      φ.nu + φ.beta * φ.c + φ.c * φ.nu - φ.beta * φ.c * X - φ.d * φ.mu) /
      (φ.a * φ.alpha * φ.nu - φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d) := rfl

/-- Cardano parameter `P(φ)` verbatim from Footnote 2. -/
@[expose] def cardanoP (φ : LVRMCoefficients) : ℝ :=
  3 * φ.b * equilUpsilon φ * (-φ.a * φ.beta * φ.mu + φ.alpha * φ.beta - φ.alpha * φ.b * φ.nu +
    φ.beta * φ.c + φ.alpha * φ.d - equilXi φ - equilUpsilon φ) -
    (-φ.b * equilUpsilon φ + equilXi φ + equilUpsilon φ) ^ 2
lemma cardanoP_def : cardanoP = fun φ ↦ 3 * φ.b * equilUpsilon φ * (-φ.a * φ.beta * φ.mu +
    φ.alpha * φ.beta - φ.alpha * φ.b * φ.nu + φ.beta * φ.c + φ.alpha * φ.d - equilXi φ -
    equilUpsilon φ) - (-φ.b * equilUpsilon φ + equilXi φ + equilUpsilon φ) ^ 2 := rfl

/-- Simplified depressed-cubic expression `P(φ) = 3 C_3 C_1 - C_2^2`. -/
theorem cardanoP_eq (φ : LVRMCoefficients) :
    cardanoP φ = 3 * equilCubicC3 φ * equilCubicC1 φ - equilCubicC2 φ ^ 2 := by
  rw [cardanoP_def]; simp only [equilCubicC3_apply, equilCubicC2_apply, equilCubicC1_apply,
    equilUpsilon_apply, equilXi_apply]; ring

/-- Cardano parameter `Q(φ)` verbatim from Footnote 3. -/
@[expose] def cardanoQ (φ : LVRMCoefficients) : ℝ :=
  let u := equilUpsilon φ; let ξ := equilXi φ; -2 * φ.a * φ.alpha * φ.beta * u ^ 2 -
  2 * φ.alpha * φ.beta * φ.b ^ 2 * ξ * u / φ.a + 9 * φ.a * φ.beta * φ.b ^ 2 * φ.mu * u ^ 2 +
  2 * φ.a * φ.b ^ 2 * ξ * u ^ 2 - 9 * φ.a * φ.beta * φ.b * φ.mu * u ^ 2 + 3 * φ.a * φ.b * ξ *
  u ^ 2 - 3 * φ.a * ξ * u ^ 2 - 3 * φ.alpha * φ.beta * φ.b ^ 2 * ξ * u - 9 * φ.alpha * φ.b ^ 2 *
  φ.nu * ξ * u + 9 * φ.alpha * φ.b ^ 3 * φ.nu * u ^ 2 + 18 * φ.alpha * φ.b ^ 2 * φ.nu * u ^ 2 +
  18 * φ.beta * φ.b ^ 2 * φ.mu * u ^ 2 - 9 * φ.beta * φ.b ^ 2 * φ.c * u ^ 2 - 9 * φ.alpha *
  φ.b ^ 2 * φ.d * u ^ 2 + 3 * φ.b ^ 2 * ξ * u ^ 2 + 3 * φ.alpha * φ.beta * φ.b * ξ * u +
  9 * φ.beta * φ.b * φ.c * ξ * u + 9 * φ.beta * φ.b * φ.c * u ^ 2 + 9 * φ.alpha * φ.b * φ.d *
  ξ * u + 9 * φ.alpha * φ.b * φ.d * u ^ 2 + 12 * φ.b * ξ * u ^ 2 + 3 * ξ * u ^ 2
lemma cardanoQ_def (φ) : cardanoQ φ =
    let u := equilUpsilon φ; let ξ := equilXi φ; -2 * φ.a * φ.alpha * φ.beta * u ^ 2 -
    2 * φ.alpha * φ.beta * φ.b ^ 2 * ξ * u / φ.a + 9 * φ.a * φ.beta * φ.b ^ 2 * φ.mu * u ^ 2 +
    2 * φ.a * φ.b ^ 2 * ξ * u ^ 2 - 9 * φ.a * φ.beta * φ.b * φ.mu * u ^ 2 + 3 * φ.a * φ.b * ξ *
    u ^ 2 - 3 * φ.a * ξ * u ^ 2 - 3 * φ.alpha * φ.beta * φ.b ^ 2 * ξ * u - 9 * φ.alpha * φ.b ^ 2 *
    φ.nu * ξ * u + 9 * φ.alpha * φ.b ^ 3 * φ.nu * u ^ 2 + 18 * φ.alpha * φ.b ^ 2 * φ.nu * u ^ 2 +
    18 * φ.beta * φ.b ^ 2 * φ.mu * u ^ 2 - 9 * φ.beta * φ.b ^ 2 * φ.c * u ^ 2 - 9 * φ.alpha *
    φ.b ^ 2 * φ.d * u ^ 2 + 3 * φ.b ^ 2 * ξ * u ^ 2 + 3 * φ.alpha * φ.beta * φ.b * ξ * u +
    9 * φ.beta * φ.b * φ.c * ξ * u + 9 * φ.beta * φ.b * φ.c * u ^ 2 + 9 * φ.alpha * φ.b * φ.d *
    ξ * u + 9 * φ.alpha * φ.b * φ.d * u ^ 2 + 12 * φ.b * ξ * u ^ 2 + 3 * ξ * u ^ 2 := rfl

/-- Simplified depressed-cubic expression `Q(φ) = 27 C_3^2 C_0 - 9 C_3 C_2 C_1 + 2 C_2^3`
when `φ.a ≠ 0`. -/
theorem cardanoQ_eq {φ : LVRMCoefficients} (ha : φ.a ≠ 0) :
    cardanoQ φ = 27 * equilCubicC3 φ ^ 2 * equilCubicC0 φ -
      9 * equilCubicC3 φ * equilCubicC2 φ * equilCubicC1 φ + 2 * equilCubicC2 φ ^ 3 := by
  rw [cardanoQ_def]; simp only [equilCubicC3_apply, equilCubicC2_apply, equilCubicC1_apply,
    equilCubicC0_apply, equilUpsilon_apply, equilXi_apply]; field_simp [ha]; ring

/-- Real Cardano root formula `X^*(φ)` verbatim from Eq. (8) via `Real.signedCbrt`. -/
@[expose] def cardanoX (φ : LVRMCoefficients) : ℝ :=
  let u := equilUpsilon φ; let ξ := equilXi φ; let P := cardanoP φ; let Q := cardanoQ φ;
  let w := Real.signedCbrt (Real.sqrt (4 * P ^ 3 + Q ^ 2) + Q);
  -(-φ.b * u + ξ + u) / (3 * φ.b * u) + w / (3 * Real.signedCbrt 2 * φ.b * u) -
    Real.signedCbrt 2 * P / (3 * φ.b * u * w)
lemma cardanoX_def : cardanoX = fun φ ↦
    let u := equilUpsilon φ; let ξ := equilXi φ; let P := cardanoP φ; let Q := cardanoQ φ;
    let w := Real.signedCbrt (Real.sqrt (4 * P ^ 3 + Q ^ 2) + Q);
    -(-φ.b * u + ξ + u) / (3 * φ.b * u) + w / (3 * Real.signedCbrt 2 * φ.b * u) -
      Real.signedCbrt 2 * P / (3 * φ.b * u * w) := rfl

/-- Algebraic equivalence between equilibria with nonzero coordinates and solutions of the
Cardano cubic together with `Y^*` and `Z^*` in Eq. (8). -/
theorem equilibrium_iff_cubic_and_rational {φ : LVRMCoefficients} {x : Fin 3 → ℝ}
    (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0) (hdenY : denomY φ ≠ 0) (hdenZ : denomZ φ ≠ 0)
    (hx : ∀ i, x i ≠ 0) :
    IsEquilibrium φ x ↔ x ∈ positiveDenominatorSet φ ∧
      equilCubicC3 φ * x 0 ^ 3 + equilCubicC2 φ * x 0 ^ 2 +
        equilCubicC1 φ * x 0 + equilCubicC0 φ = 0 ∧
      x 1 = rationalY φ (x 0) ∧ x 2 = rationalZ φ (x 0) := by
  constructor
  · rintro ⟨hden, hfield⟩
    have ha : 1 + φ.a * x 0 ≠ 0 := hden.1; have hb : 1 + φ.b * x 0 ≠ 0 := hden.2
    have h1 : 1 - x 0 - x 1 / (1 + φ.a * x 0) - x 2 / (1 + φ.b * x 0) = 0 := by
      have hf : lvrmField φ x 0 = 0 := congrFun hfield 0; rw [lvrmField_zero] at hf
      exact (mul_eq_zero.mp (by linear_combination hf :
        x 0 * (1 - x 0 - x 1 / (1 + φ.a * x 0) - x 2 / (1 + φ.b * x 0)) = 0)).resolve_left (hx 0)
    have hZ_lin : φ.alpha * (1 + φ.a * x 0) * x 2 = (φ.c - φ.a * φ.mu) * x 0 - φ.mu := by
      have hf : lvrmField φ x 1 = 0 := congrFun hfield 1; rw [lvrmField_one] at hf
      have h2 := (mul_eq_zero.mp (by linear_combination hf :
        x 1 * (φ.c * x 0 / (1 + φ.a * x 0) - φ.mu - φ.alpha * x 2) = 0)).resolve_left (hx 1)
      have hm := congrArg ((1 + φ.a * x 0) * ·) h2
      rw [mul_zero, mul_sub, mul_sub, mul_div_cancel₀ _ ha] at hm; linear_combination -hm
    have hY_lin : φ.beta * (1 + φ.b * x 0) * x 1 = (φ.d - φ.b * φ.nu) * x 0 - φ.nu := by
      have hf : lvrmField φ x 2 = 0 := congrFun hfield 2; rw [lvrmField_two] at hf
      have h3 := (mul_eq_zero.mp (by linear_combination hf :
        x 2 * (φ.d * x 0 / (1 + φ.b * x 0) - φ.nu - φ.beta * x 1) = 0)).resolve_left (hx 2)
      have hm := congrArg ((1 + φ.b * x 0) * ·) h3
      rw [mul_zero, mul_sub, mul_sub, mul_div_cancel₀ _ hb] at hm; linear_combination -hm
    have hcub : equilCubicC3 φ * x 0 ^ 3 + equilCubicC2 φ * x 0 ^ 2 +
        equilCubicC1 φ * x 0 + equilCubicC0 φ = 0 := by
      simp only [equilCubicC3_apply, equilCubicC2_apply, equilCubicC1_apply, equilCubicC0_apply]
      linear_combination φ.alpha * φ.beta * (1 + φ.a * x 0) * (1 + φ.b * x 0) * h1 +
        φ.alpha * φ.beta * (1 + φ.b * x 0) * mul_div_cancel₀ (x 1) ha +
        φ.alpha * φ.beta * (1 + φ.a * x 0) * mul_div_cancel₀ (x 2) hb +
        φ.alpha * hY_lin + φ.beta * hZ_lin
    have hcub' := hcub; simp only [equilCubicC3_apply, equilCubicC2_apply,
      equilCubicC1_apply, equilCubicC0_apply] at hcub'
    refine ⟨hden, hcub, mul_left_cancel₀ hdenY ?_, mul_left_cancel₀ hdenZ ?_⟩
    · rw [rationalY_apply, ← denomY_apply φ, mul_div_cancel₀ _ hdenY, denomY_apply]
      refine mul_left_cancel₀ (mul_ne_zero hβ hb) ?_
      rw [mul_left_comm, hY_lin]; linear_combination -φ.d * hcub'
    · rw [rationalZ_apply, ← denomZ_apply φ, mul_div_cancel₀ _ hdenZ, denomZ_apply]
      refine mul_left_cancel₀ (mul_ne_zero hα ha) ?_
      rw [mul_left_comm, hZ_lin]; linear_combination -φ.c * hcub'
  · rintro ⟨hden, hcub, hY, hZ⟩
    refine ⟨hden, ?_⟩
    have ha : 1 + φ.a * x 0 ≠ 0 := hden.1; have hb : 1 + φ.b * x 0 ≠ 0 := hden.2
    have hcub' := hcub; simp only [equilCubicC3_apply, equilCubicC2_apply,
      equilCubicC1_apply, equilCubicC0_apply] at hcub'
    have hY_lin : φ.beta * (1 + φ.b * x 0) * x 1 = (φ.d - φ.b * φ.nu) * x 0 - φ.nu := by
      have hYm : denomY φ * x 1 = denomY φ * rationalY φ (x 0) := by rw [hY]
      rw [rationalY_apply, ← denomY_apply φ, mul_div_cancel₀ _ hdenY, denomY_apply] at hYm
      apply mul_left_cancel₀ hdenY; rw [denomY_apply]
      linear_combination φ.beta * (1 + φ.b * x 0) * hYm + φ.d * hcub'
    have hZ_lin : φ.alpha * (1 + φ.a * x 0) * x 2 = (φ.c - φ.a * φ.mu) * x 0 - φ.mu := by
      have hZm : denomZ φ * x 2 = denomZ φ * rationalZ φ (x 0) := by rw [hZ]
      rw [rationalZ_apply, ← denomZ_apply φ, mul_div_cancel₀ _ hdenZ, denomZ_apply] at hZm
      apply mul_left_cancel₀ hdenZ; rw [denomZ_apply]
      linear_combination φ.alpha * (1 + φ.a * x 0) * hZm + φ.c * hcub'
    ext i; fin_cases i
    · change lvrmField φ x 0 = 0; rw [lvrmField_zero]
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) ha) hb); rw [mul_zero]
      linear_combination -φ.alpha * φ.beta * (1 + φ.b * x 0) * mul_div_cancel₀ (x 0 * x 1) ha -
        φ.alpha * φ.beta * (1 + φ.a * x 0) * mul_div_cancel₀ (x 0 * x 2) hb -
        x 0 * φ.alpha * hY_lin - x 0 * φ.beta * hZ_lin + x 0 * hcub'
    · change lvrmField φ x 1 = 0; rw [lvrmField_one]; apply mul_left_cancel₀ ha; rw [mul_zero]
      linear_combination mul_div_cancel₀ (φ.c * x 0 * x 1) ha - x 1 * hZ_lin
    · change lvrmField φ x 2 = 0; rw [lvrmField_two]; apply mul_left_cancel₀ hb; rw [mul_zero]
      linear_combination mul_div_cancel₀ (φ.d * x 0 * x 2) hb - x 2 * hY_lin

/-- Algebraic equivalence between strictly positive equilibria of `lvrmField φ` and
solutions of the Cardano cubic together with `Y^*` and `Z^*` in Eq. (8). -/
theorem isStrictPositiveEquilibrium_iff_cubic_and_rational {φ : LVRMCoefficients}
    {x : Fin 3 → ℝ} (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0)
    (hdenY : denomY φ ≠ 0) (hdenZ : denomZ φ ≠ 0) :
    IsStrictPositiveEquilibrium φ x ↔ x ∈ positiveDenominatorSet φ ∧ (∀ i, 0 < x i) ∧
      equilCubicC3 φ * x 0 ^ 3 + equilCubicC2 φ * x 0 ^ 2 +
        equilCubicC1 φ * x 0 + equilCubicC0 φ = 0 ∧
      x 1 = rationalY φ (x 0) ∧ x 2 = rationalZ φ (x 0) := by
  constructor
  · rintro ⟨heq, hpos⟩
    rcases (equilibrium_iff_cubic_and_rational hα hβ hdenY hdenZ fun i ↦ (hpos i).ne').mp heq
      with ⟨hden, hcub, hY, hZ⟩
    exact ⟨hden, hpos, hcub, hY, hZ⟩
  · rintro ⟨hden, hpos, hcub, hY, hZ⟩
    exact ⟨(equilibrium_iff_cubic_and_rational hα hβ hdenY hdenZ fun i ↦ (hpos i).ne').mpr
      ⟨hden, hcub, hY, hZ⟩, hpos⟩

/-- When `4 P^3 + Q^2 ≥ 0` and the radical denominator `w = ³√(√(4 P^3 + Q^2) + Q)` is nonzero,
`cardanoX φ` solves the equilibrium cubic equation. -/
theorem cardanoX_isRoot_of_nonneg {φ : LVRMCoefficients}
    (ha : φ.a ≠ 0) (hb : φ.b ≠ 0) (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0)
    (hΔ : 0 ≤ 4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2)
    (hw : Real.signedCbrt (Real.sqrt (4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2) + cardanoQ φ) ≠ 0) :
    equilCubicC3 φ * cardanoX φ ^ 3 + equilCubicC2 φ * cardanoX φ ^ 2 +
      equilCubicC1 φ * cardanoX φ + equilCubicC0 φ = 0 := by
  set P := cardanoP φ; set Q := cardanoQ φ; set D := Real.sqrt (4 * P ^ 3 + Q ^ 2)
  set w := Real.signedCbrt (D + Q); set c2 : ℝ := Real.signedCbrt 2
  have hw_ne : w ≠ 0 := hw
  have hc2_cube : c2 ^ 3 = 2 := Real.signedCbrt_pow_three 2
  have hc2_ne : c2 ≠ 0 := fun h ↦ by simp [h] at hc2_cube
  have hw_cube : w ^ 3 = D + Q := Real.signedCbrt_pow_three (D + Q)
  have hD_sq : D ^ 2 = 4 * P ^ 3 + Q ^ 2 := Real.sq_sqrt hΔ
  have hC3_ne : equilCubicC3 φ ≠ 0 := by
    rw [equilCubicC3_apply]; exact mul_ne_zero (neg_ne_zero.mpr hb) (by positivity)
  have hbu_ne : 3 * φ.b * equilUpsilon φ ≠ 0 := by rw [equilUpsilon_apply]; positivity
  set u := w / c2; set v := -(c2 * P) / w
  have ht_eq : -3 * equilCubicC3 φ * cardanoX φ - equilCubicC2 φ = u + v := by
    change -3 * equilCubicC3 φ * (-(-φ.b * equilUpsilon φ + equilXi φ + equilUpsilon φ) /
      (3 * φ.b * equilUpsilon φ) + w / (3 * c2 * φ.b * equilUpsilon φ) -
      c2 * P / (3 * φ.b * equilUpsilon φ * w)) - equilCubicC2 φ = u + v
    rw [show -3 * equilCubicC3 φ = 3 * φ.b * equilUpsilon φ by
        simp [equilCubicC3_apply, equilUpsilon_apply]; ring,
      show equilCubicC2 φ = φ.b * equilUpsilon φ - equilXi φ - equilUpsilon φ by
        simp [equilCubicC2_apply, equilUpsilon_apply, equilXi_apply]]
    dsimp only [u, v]
    field_simp [hbu_ne, hc2_ne, hw_ne]; ring
  have hdep : (u + v) ^ 3 + 3 * P * (u + v) - Q = 0 := by
    have huv : u * v = -P := by dsimp only [u, v]; field_simp [hc2_ne, hw_ne]
    have hu3 : u ^ 3 = (D + Q) / 2 := by dsimp only [u]; rw [div_pow, hw_cube, hc2_cube]
    have hv3 : v ^ 3 = -(D - Q) / 2 := by
      dsimp only [v]; rw [div_pow, show (-(c2 * P)) ^ 3 = -(2 * P ^ 3) by
        rw [neg_pow, mul_pow, hc2_cube]; ring, hw_cube]
      field_simp [show D + Q ≠ 0 from fun hDQ ↦ hw_ne (by simp [w, hDQ])]
      linear_combination hD_sq
    calc (u + v) ^ 3 + 3 * P * (u + v) - Q
        = u ^ 3 + v ^ 3 + 3 * (u * v + P) * (u + v) - Q := by ring
      _ = 0 := by rw [hu3, hv3, huv]; ring
  have hred : (u + v) ^ 3 + 3 * P * (u + v) - Q = -27 * equilCubicC3 φ ^ 2 *
      (equilCubicC3 φ * cardanoX φ ^ 3 + equilCubicC2 φ * cardanoX φ ^ 2 +
        equilCubicC1 φ * cardanoX φ + equilCubicC0 φ) := by
    rw [← ht_eq]; dsimp only [P, Q]; rw [cardanoP_eq, cardanoQ_eq ha]; ring
  have hmul : (-27 * equilCubicC3 φ ^ 2) * (equilCubicC3 φ * cardanoX φ ^ 3 +
      equilCubicC2 φ * cardanoX φ ^ 2 + equilCubicC1 φ * cardanoX φ + equilCubicC0 φ) = 0 := by
    linear_combination -hred + hdep
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC3_ne))

/-- Corollary of `cardanoX_isRoot_of_nonneg` requiring `P ≠ 0 ∨ 0 < Q` (ensuring `w ≠ 0`). -/
theorem cardanoX_isRoot_of_ne_zero_or_nonneg {φ : LVRMCoefficients}
    (ha : φ.a ≠ 0) (hb : φ.b ≠ 0) (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0)
    (hΔ : 0 ≤ 4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2) (hPQ : cardanoP φ ≠ 0 ∨ 0 < cardanoQ φ) :
    equilCubicC3 φ * cardanoX φ ^ 3 + equilCubicC2 φ * cardanoX φ ^ 2 +
      equilCubicC1 φ * cardanoX φ + equilCubicC0 φ = 0 := by
  refine cardanoX_isRoot_of_nonneg ha hb hα hβ hΔ ?_
  rcases hPQ with hP | hQpos
  · intro hw0; have hDQ := Real.signedCbrt_eq_zero_iff.mp hw0
    have h4P3 : 4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2 = (-cardanoQ φ) ^ 2 := by
      rw [show -cardanoQ φ = Real.sqrt (4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2) by linarith,
        Real.sq_sqrt hΔ]
    exact hP ((pow_eq_zero_iff (n := 3) (by norm_num)).mp (by linarith))
  · intro hw0; linarith [Real.signedCbrt_eq_zero_iff.mp hw0,
      Real.sqrt_nonneg (4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2)]

/-- Division-free real Cardano root `X^*_{reg}(φ)` via `PaperLib`'s `Real.cardanoRoot` on the
depressed cubic `t^3 + 3 P t - Q = 0`, avoiding division by `w` and valid across `P = 0 ∧ Q ≤ 0`. -/
@[expose] def cardanoRootX (φ : LVRMCoefficients) : ℝ :=
  let u := equilUpsilon φ; let ξ := equilXi φ;
  -(-φ.b * u + ξ + u) / (3 * φ.b * u) +
    Real.cardanoRoot (3 * cardanoP φ) (-cardanoQ φ) / (3 * φ.b * u)
lemma cardanoRootX_def : cardanoRootX = fun φ ↦
    let u := equilUpsilon φ; let ξ := equilXi φ;
    -(-φ.b * u + ξ + u) / (3 * φ.b * u) +
      Real.cardanoRoot (3 * cardanoP φ) (-cardanoQ φ) / (3 * φ.b * u) := rfl

/-- When `4 P^3 + Q^2 ≥ 0` (including the singular locus `P = 0 ∧ Q ≤ 0`), `cardanoRootX φ` solves
the equilibrium cubic equation without dividing by `w`. -/
theorem cardanoRootX_isRoot_of_nonneg {φ : LVRMCoefficients}
    (ha : φ.a ≠ 0) (hb : φ.b ≠ 0) (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0)
    (hΔ : 0 ≤ 4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2) :
    equilCubicC3 φ * cardanoRootX φ ^ 3 + equilCubicC2 φ * cardanoRootX φ ^ 2 +
      equilCubicC1 φ * cardanoRootX φ + equilCubicC0 φ = 0 := by
  set P := cardanoP φ; set Q := cardanoQ φ
  have hC3_ne : equilCubicC3 φ ≠ 0 := by
    rw [equilCubicC3_apply]; exact mul_ne_zero (neg_ne_zero.mpr hb) (by positivity)
  have hbu_ne : 3 * φ.b * equilUpsilon φ ≠ 0 := by rw [equilUpsilon_apply]; positivity
  have hdisc : Real.depressedCubicDiscriminant (3 * P) (-Q) ≤ 0 := by
    rw [Real.depressedCubicDiscriminant_def]; linarith [hΔ]
  have hdep : Real.cardanoRoot (3 * P) (-Q) ^ 3 + 3 * P * Real.cardanoRoot (3 * P) (-Q) - Q =
      0 := by
    simpa [Real.depressedCubic_def, sub_eq_add_neg] using Real.depressedCubic_cardanoRoot hdisc
  have ht_eq : -3 * equilCubicC3 φ * cardanoRootX φ - equilCubicC2 φ =
      Real.cardanoRoot (3 * P) (-Q) := by
    rw [cardanoRootX_def]
    rw [show -3 * equilCubicC3 φ = 3 * φ.b * equilUpsilon φ by
        simp [equilCubicC3_apply, equilUpsilon_apply]; ring,
      show equilCubicC2 φ = φ.b * equilUpsilon φ - equilXi φ - equilUpsilon φ by
        simp [equilCubicC2_apply, equilUpsilon_apply, equilXi_apply]]
    field_simp [hbu_ne]; ring
  have hred : Real.cardanoRoot (3 * P) (-Q) ^ 3 + 3 * P * Real.cardanoRoot (3 * P) (-Q) - Q =
      -27 * equilCubicC3 φ ^ 2 * (equilCubicC3 φ * cardanoRootX φ ^ 3 +
        equilCubicC2 φ * cardanoRootX φ ^ 2 + equilCubicC1 φ * cardanoRootX φ +
        equilCubicC0 φ) := by
    rw [← ht_eq]; dsimp only [P, Q]; rw [cardanoP_eq, cardanoQ_eq ha]; ring
  have hmul : (-27 * equilCubicC3 φ ^ 2) * (equilCubicC3 φ * cardanoRootX φ ^ 3 +
      equilCubicC2 φ * cardanoRootX φ ^ 2 + equilCubicC1 φ * cardanoRootX φ +
      equilCubicC0 φ) = 0 := by
    linear_combination -hred + hdep
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC3_ne))

/-- Whenever `w ≠ 0` and `4 P^3 + Q^2 ≥ 0`, `cardanoRootX φ` agrees with `cardanoX φ`. -/
theorem cardanoRootX_eq_cardanoX {φ : LVRMCoefficients}
    (ha : φ.a ≠ 0) (hb : φ.b ≠ 0) (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0)
    (hΔ : 0 ≤ 4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2)
    (hw : Real.signedCbrt (Real.sqrt (4 * cardanoP φ ^ 3 + cardanoQ φ ^ 2) + cardanoQ φ) ≠ 0) :
    cardanoRootX φ = cardanoX φ := by
  set P := cardanoP φ; set Q := cardanoQ φ; set D := Real.sqrt (4 * P ^ 3 + Q ^ 2)
  set w := Real.signedCbrt (D + Q); set c2 : ℝ := Real.signedCbrt 2
  have hc2_cube : c2 ^ 3 = 2 := Real.signedCbrt_pow_three 2
  have hc2_ne : c2 ≠ 0 := fun h ↦ by simp [h] at hc2_cube
  have hbu_ne : 3 * φ.b * equilUpsilon φ ≠ 0 := by rw [equilUpsilon_apply]; positivity
  have hDQ_ne : D + Q ≠ 0 := fun hDQ ↦ hw (by simp [w, hDQ])
  have hD_sq : D ^ 2 = 4 * P ^ 3 + Q ^ 2 := Real.sq_sqrt hΔ
  have hrad : Real.sqrt (Real.depressedCubicRadicand (3 * P) (-Q)) = D / 2 := by
    rw [Real.depressedCubicRadicand_def,
      show (-Q) ^ 2 / 4 + (3 * P) ^ 3 / 27 = (4 * P ^ 3 + Q ^ 2) / 4 by ring,
      Real.sqrt_div hΔ, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h1 : Real.signedCbrt (-(-Q) / 2 + Real.sqrt (Real.depressedCubicRadicand (3 * P) (-Q))) =
      w / c2 := by
    rw [hrad, show -(-Q) / 2 + D / 2 = (D + Q) / 2 by ring, Real.signedCbrt_div]
  have h2 : Real.signedCbrt (-(-Q) / 2 - Real.sqrt (Real.depressedCubicRadicand (3 * P) (-Q))) =
      -(c2 * P) / w := by
    have harg : -(-Q) / 2 - Real.sqrt (Real.depressedCubicRadicand (3 * P) (-Q)) =
        -(2 * P ^ 3) / (D + Q) := by
      rw [hrad]; field_simp [hDQ_ne]; linear_combination -hD_sq
    rw [harg, Real.signedCbrt_div, Real.signedCbrt_neg, Real.signedCbrt_mul, Real.signedCbrt_cube]
  have hroot : Real.cardanoRoot (3 * P) (-Q) = w / c2 - c2 * P / w := by
    rw [Real.cardanoRoot_def, h1, h2]; ring
  rw [cardanoRootX_def, cardanoX_def]
  change -(-φ.b * equilUpsilon φ + equilXi φ + equilUpsilon φ) / (3 * φ.b * equilUpsilon φ) +
      Real.cardanoRoot (3 * P) (-Q) / (3 * φ.b * equilUpsilon φ) =
    -(-φ.b * equilUpsilon φ + equilXi φ + equilUpsilon φ) / (3 * φ.b * equilUpsilon φ) +
      w / (3 * c2 * φ.b * equilUpsilon φ) - c2 * P / (3 * φ.b * equilUpsilon φ * w)
  rw [hroot]
  field_simp [hbu_ne, hc2_ne, hw]; ring

/-- At the singular triple-root locus `P = 0 ∧ Q = 0` (where `w = 0`, so Eq. (8)'s `1 / w` term
becomes `0 / 0`), the equilibrium cubic factors as `C_3 (X - X_0)^3` with triple root
`X_0 = -(-b υ + ξ + υ) / (3 b υ) = cardanoRootX φ`. -/
theorem cardanoX_tripleRoot_of_P_Q_eq_zero {φ : LVRMCoefficients}
    (ha : φ.a ≠ 0) (hb : φ.b ≠ 0) (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0)
    (hP : cardanoP φ = 0) (hQ : cardanoQ φ = 0) :
    let X₀ : ℝ := -(-φ.b * equilUpsilon φ + equilXi φ + equilUpsilon φ) /
      (3 * φ.b * equilUpsilon φ);
    cardanoRootX φ = X₀ ∧
      (∀ X : ℝ, equilCubicC3 φ * X ^ 3 + equilCubicC2 φ * X ^ 2 +
        equilCubicC1 φ * X + equilCubicC0 φ = equilCubicC3 φ * (X - X₀) ^ 3) ∧
      equilCubicC3 φ * X₀ ^ 3 + equilCubicC2 φ * X₀ ^ 2 +
        equilCubicC1 φ * X₀ + equilCubicC0 φ = 0 := by
  intro X₀
  have hC3_ne : equilCubicC3 φ ≠ 0 := by
    rw [equilCubicC3_apply]; exact mul_ne_zero (neg_ne_zero.mpr hb) (by positivity)
  have hbu_ne : 3 * φ.b * equilUpsilon φ ≠ 0 := by rw [equilUpsilon_apply]; positivity
  have hcr0 : cardanoRootX φ = X₀ := by
    dsimp only [cardanoRootX]
    rw [hP, hQ, mul_zero, neg_zero,
      Real.cardanoRoot_eq_zero_of_q_eq_zero (le_refl 0), zero_div, add_zero]
  refine ⟨hcr0, fun X ↦ ?_, ?_⟩
  · have ht : -3 * equilCubicC3 φ * X - equilCubicC2 φ = -3 * equilCubicC3 φ * (X - X₀) := by
      dsimp only [X₀]
      rw [show -3 * equilCubicC3 φ = 3 * φ.b * equilUpsilon φ by
          simp [equilCubicC3_apply, equilUpsilon_apply]; ring,
        show equilCubicC2 φ = φ.b * equilUpsilon φ - equilXi φ - equilUpsilon φ by
          simp [equilCubicC2_apply, equilUpsilon_apply, equilXi_apply]]
      field_simp [hbu_ne]; ring
    have hred : (-3 * equilCubicC3 φ * X - equilCubicC2 φ) ^ 3 +
        3 * cardanoP φ * (-3 * equilCubicC3 φ * X - equilCubicC2 φ) - cardanoQ φ =
        -27 * equilCubicC3 φ ^ 2 * (equilCubicC3 φ * X ^ 3 + equilCubicC2 φ * X ^ 2 +
          equilCubicC1 φ * X + equilCubicC0 φ) := by
      rw [cardanoP_eq, cardanoQ_eq ha]; ring
    rw [hP, hQ, ht] at hred
    have hmul : (-27 * equilCubicC3 φ ^ 2) * (equilCubicC3 φ * X ^ 3 + equilCubicC2 φ * X ^ 2 +
        equilCubicC1 φ * X + equilCubicC0 φ) =
        (-27 * equilCubicC3 φ ^ 2) * (equilCubicC3 φ * (X - X₀) ^ 3) := by
      linear_combination -hred
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC3_ne)) hmul
  · rw [← hcr0]
    exact cardanoRootX_isRoot_of_nonneg ha hb hα hβ (by rw [hP, hQ]; norm_num)

/-- Complex Cardano root identity without denominator or discriminant sign restrictions:
for any `s₁, s₂ : ℂ` with `s₁^3 + s₂^3 = Q` and `s₁ * s₂ = -P`, the shifted complex
value `X` solves the equilibrium cubic over `ℂ`. -/
theorem cardano_complex_isRoot {φ : LVRMCoefficients}
    (ha : φ.a ≠ 0) (hb : φ.b ≠ 0) (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0)
    {s₁ s₂ : ℂ} (hsum : s₁ ^ 3 + s₂ ^ 3 = (cardanoQ φ : ℂ))
    (hprod : s₁ * s₂ = -(cardanoP φ : ℂ)) :
    let ups : ℂ := (equilUpsilon φ : ℂ); let xi : ℂ := (equilXi φ : ℂ);
    let X : ℂ := -(-(φ.b : ℂ) * ups + xi + ups) / (3 * φ.b * ups) + (s₁ + s₂) / (3 * φ.b * ups);
    (equilCubicC3 φ : ℂ) * X ^ 3 + (equilCubicC2 φ : ℂ) * X ^ 2 +
      (equilCubicC1 φ : ℂ) * X + (equilCubicC0 φ : ℂ) = 0 := by
  intro ups xi X
  have hC3_ne : (equilCubicC3 φ : ℂ) ≠ 0 := by
    exact_mod_cast show equilCubicC3 φ ≠ 0 by
      rw [equilCubicC3_apply]
      exact mul_ne_zero (neg_ne_zero.mpr hb) (mul_ne_zero (mul_ne_zero ha hα) hβ)
  have hb_c : (φ.b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hups_c : (equilUpsilon φ : ℂ) ≠ 0 := by
    exact_mod_cast show equilUpsilon φ ≠ 0 by
      rw [equilUpsilon_apply]
      exact mul_ne_zero (mul_ne_zero ha hα) hβ
  have ht : -3 * (equilCubicC3 φ : ℂ) * X - (equilCubicC2 φ : ℂ) = s₁ + s₂ := by
    dsimp only [X, ups, xi]
    rw [show -3 * (equilCubicC3 φ : ℂ) = 3 * (φ.b : ℂ) * (equilUpsilon φ : ℂ) by
        push_cast [equilCubicC3_apply, equilUpsilon_apply]; ring,
      show (equilCubicC2 φ : ℂ) = (φ.b : ℂ) * (equilUpsilon φ : ℂ) - (equilXi φ : ℂ) -
        (equilUpsilon φ : ℂ) by
          push_cast [equilCubicC2_apply, equilUpsilon_apply, equilXi_apply]; rfl]
    field_simp [hb_c, hups_c]; ring
  have hdep : (s₁ + s₂) ^ 3 + 3 * (cardanoP φ : ℂ) * (s₁ + s₂) - (cardanoQ φ : ℂ) = 0 := by
    linear_combination 3 * (s₁ + s₂) * hprod + hsum
  have hred : (s₁ + s₂) ^ 3 + 3 * (cardanoP φ : ℂ) * (s₁ + s₂) - (cardanoQ φ : ℂ) =
      -27 * (equilCubicC3 φ : ℂ) ^ 2 * ((equilCubicC3 φ : ℂ) * X ^ 3 +
        (equilCubicC2 φ : ℂ) * X ^ 2 + (equilCubicC1 φ : ℂ) * X + (equilCubicC0 φ : ℂ)) := by
    rw [← ht, show (cardanoP φ : ℂ) = 3 * (equilCubicC3 φ : ℂ) * (equilCubicC1 φ : ℂ) -
        (equilCubicC2 φ : ℂ) ^ 2 by exact_mod_cast cardanoP_eq φ,
      show (cardanoQ φ : ℂ) = 27 * (equilCubicC3 φ : ℂ) ^ 2 * (equilCubicC0 φ : ℂ) -
        9 * (equilCubicC3 φ : ℂ) * (equilCubicC2 φ : ℂ) * (equilCubicC1 φ : ℂ) +
        2 * (equilCubicC2 φ : ℂ) ^ 3 by exact_mod_cast cardanoQ_eq ha]; ring
  have hmul : (-27 * (equilCubicC3 φ : ℂ) ^ 2) * ((equilCubicC3 φ : ℂ) * X ^ 3 +
      (equilCubicC2 φ : ℂ) * X ^ 2 + (equilCubicC1 φ : ℂ) * X + (equilCubicC0 φ : ℂ)) = 0 := by
    linear_combination -hred + hdep
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC3_ne))

/-- Unconditional existence of Cardano splitting elements `s₁, s₂ : ℂ` and a complex root of
the equilibrium cubic for any `φ` with `a, b, α, β ≠ 0`. -/
theorem exists_cardano_complex_root {φ : LVRMCoefficients}
    (ha : φ.a ≠ 0) (hb : φ.b ≠ 0) (hα : φ.alpha ≠ 0) (hβ : φ.beta ≠ 0) :
    ∃ s₁ s₂ : ℂ, s₁ ^ 3 + s₂ ^ 3 = (cardanoQ φ : ℂ) ∧ s₁ * s₂ = -(cardanoP φ : ℂ) ∧
      let ups : ℂ := (equilUpsilon φ : ℂ); let xi : ℂ := (equilXi φ : ℂ);
      let X : ℂ := -(-(φ.b : ℂ) * ups + xi + ups) / (3 * φ.b * ups) + (s₁ + s₂) / (3 * φ.b * ups);
      (equilCubicC3 φ : ℂ) * X ^ 3 + (equilCubicC2 φ : ℂ) * X ^ 2 +
        (equilCubicC1 φ : ℂ) * X + (equilCubicC0 φ : ℂ) = 0 := by
  set P : ℂ := (cardanoP φ : ℂ); set Q : ℂ := (cardanoQ φ : ℂ)
  by_cases h0 : Q = 0 ∧ P = 0
  · have hQr : (0 : ℂ) ^ 3 + (0 : ℂ) ^ 3 = (cardanoQ φ : ℂ) := by simpa [Q] using h0.1.symm
    have hPr : (0 : ℂ) * 0 = -(cardanoP φ : ℂ) := by
      simpa [P] using show (0 : ℂ) = -P by simp [h0.2]
    exact ⟨0, 0, hQr, hPr, cardano_complex_isRoot ha hb hα hβ hQr hPr⟩
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (4 * P ^ 3 + Q ^ 2) (by norm_num : 0 < 2)
    have hne : Q + δ ≠ 0 ∨ Q - δ ≠ 0 := by
      by_contra hcon; push Not at hcon
      have hQ : Q = 0 := by linear_combination (hcon.1 + hcon.2) / 2
      have hδ0 : δ = 0 := by linear_combination hcon.1 - hQ
      exact h0 ⟨hQ, (pow_eq_zero_iff (n := 3) (by norm_num)).mp
        (by rw [hQ, hδ0] at hδ; linear_combination -hδ / 4)⟩
    obtain ⟨δ', hδ', hQδ'⟩ : ∃ δ' : ℂ, δ' ^ 2 = 4 * P ^ 3 + Q ^ 2 ∧ Q + δ' ≠ 0 :=
      hne.elim (fun h ↦ ⟨δ, hδ, h⟩) (fun h ↦ ⟨-δ, by linear_combination hδ,
        fun hq ↦ h (by linear_combination hq)⟩)
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq ((Q + δ') / 2) (by norm_num : 0 < 3)
    have hs₁_ne : s₁ ≠ 0 := fun hs ↦ hQδ' (by
      have h1 : (0 : ℂ) = (Q + δ') / 2 := by simpa [hs] using hs₁
      linear_combination -2 * h1)
    have hsum : s₁ ^ 3 + (-P / s₁) ^ 3 = Q := by
      rw [hs₁, show (-P / s₁) ^ 3 = -(P ^ 3) / s₁ ^ 3 by ring, hs₁,
        show P ^ 3 = (δ' ^ 2 - Q ^ 2) / 4 by linear_combination -hδ' / 4]
      field_simp [hQδ']; ring
    have hprod : s₁ * (-P / s₁) = -P := by field_simp [hs₁_ne]
    exact ⟨s₁, -P / s₁, hsum, hprod, cardano_complex_isRoot ha hb hα hβ hsum hprod⟩

/-! ### 3. Positivity Regions I and II (L211–223) -/

/-- Region I positivity condition on `(φ, X)` guaranteeing `0 ≤ rationalY φ X`. -/
@[expose] def InRegionI (φ : LVRMCoefficients) (X : ℝ) : Prop :=
  1 < φ.a ∧ φ.a ≤ φ.b ∧ 0 < φ.nu ∧
    φ.nu ≤ (φ.alpha * (-φ.d) - φ.d * φ.mu) / (φ.a * φ.mu - φ.b * φ.mu - φ.c) ∧ 0 < X ∧
    X ≤ (1 / 2 : ℝ) * Real.sqrt ((φ.alpha * φ.a ^ 2 * φ.d + 4 * φ.a ^ 2 * φ.mu * φ.nu -
      4 * φ.a * φ.b * φ.mu * φ.nu - 4 * φ.a * φ.c * φ.nu + 2 * φ.alpha * φ.a * φ.d +
      4 * φ.a * φ.d * φ.mu + φ.alpha * φ.d) / (φ.a ^ 2 * φ.alpha * φ.d)) + (φ.a - 1) / (2 * φ.a)
lemma inRegionI_def (φ) : InRegionI φ = fun X ↦ 1 < φ.a ∧ φ.a ≤ φ.b ∧ 0 < φ.nu ∧
    φ.nu ≤ (φ.alpha * (-φ.d) - φ.d * φ.mu) / (φ.a * φ.mu - φ.b * φ.mu - φ.c) ∧ 0 < X ∧
    X ≤ (1 / 2 : ℝ) * Real.sqrt ((φ.alpha * φ.a ^ 2 * φ.d + 4 * φ.a ^ 2 * φ.mu * φ.nu -
      4 * φ.a * φ.b * φ.mu * φ.nu - 4 * φ.a * φ.c * φ.nu + 2 * φ.alpha * φ.a * φ.d + 4 * φ.a *
      φ.d * φ.mu + φ.alpha * φ.d) / (φ.a ^ 2 * φ.alpha * φ.d)) + (φ.a - 1) / (2 * φ.a) := rfl
@[simp, grind =] lemma inRegionI_iff (φ X) : InRegionI φ X ↔ 1 < φ.a ∧ φ.a ≤ φ.b ∧ 0 < φ.nu ∧
    φ.nu ≤ (φ.alpha * (-φ.d) - φ.d * φ.mu) / (φ.a * φ.mu - φ.b * φ.mu - φ.c) ∧ 0 < X ∧
    X ≤ (1 / 2 : ℝ) * Real.sqrt ((φ.alpha * φ.a ^ 2 * φ.d + 4 * φ.a ^ 2 * φ.mu * φ.nu -
      4 * φ.a * φ.b * φ.mu * φ.nu - 4 * φ.a * φ.c * φ.nu + 2 * φ.alpha * φ.a * φ.d + 4 * φ.a *
      φ.d * φ.mu + φ.alpha * φ.d) / (φ.a ^ 2 * φ.alpha * φ.d)) + (φ.a - 1) / (2 * φ.a) := Iff.rfl

/-- Region II positivity condition on `(φ, X)` guaranteeing `0 ≤ rationalZ φ X`. -/
@[expose] def InRegionII (φ : LVRMCoefficients) (X : ℝ) : Prop :=
  1 < φ.b ∧ φ.b ≤ φ.a ∧ 0 < φ.mu ∧
    φ.mu ≤ (φ.beta * φ.c + φ.c * φ.nu) / (φ.a * φ.nu - φ.b * φ.nu + φ.d) ∧ 0 < X ∧
    X ≤ (1 / 2 : ℝ) * Real.sqrt ((-4 * φ.a * φ.b * φ.mu * φ.nu + φ.beta * φ.b ^ 2 * φ.c +
      4 * φ.b ^ 2 * φ.mu * φ.nu + 2 * φ.beta * φ.b * φ.c + 4 * φ.b * φ.c * φ.nu -
      4 * φ.b * φ.d * φ.mu + φ.beta * φ.c) / (φ.b ^ 2 * φ.beta * φ.c)) + (φ.b - 1) / (2 * φ.b)
lemma inRegionII_def (φ) : InRegionII φ = fun X ↦ 1 < φ.b ∧ φ.b ≤ φ.a ∧ 0 < φ.mu ∧
    φ.mu ≤ (φ.beta * φ.c + φ.c * φ.nu) / (φ.a * φ.nu - φ.b * φ.nu + φ.d) ∧ 0 < X ∧
    X ≤ (1 / 2 : ℝ) * Real.sqrt ((-4 * φ.a * φ.b * φ.mu * φ.nu + φ.beta * φ.b ^ 2 * φ.c +
      4 * φ.b ^ 2 * φ.mu * φ.nu + 2 * φ.beta * φ.b * φ.c + 4 * φ.b * φ.c * φ.nu - 4 * φ.b *
      φ.d * φ.mu + φ.beta * φ.c) / (φ.b ^ 2 * φ.beta * φ.c)) + (φ.b - 1) / (2 * φ.b) := rfl
@[simp, grind =] lemma inRegionII_iff (φ X) : InRegionII φ X ↔ 1 < φ.b ∧ φ.b ≤ φ.a ∧ 0 < φ.mu ∧
    φ.mu ≤ (φ.beta * φ.c + φ.c * φ.nu) / (φ.a * φ.nu - φ.b * φ.nu + φ.d) ∧ 0 < X ∧
    X ≤ (1 / 2 : ℝ) * Real.sqrt ((-4 * φ.a * φ.b * φ.mu * φ.nu + φ.beta * φ.b ^ 2 * φ.c +
      4 * φ.b ^ 2 * φ.mu * φ.nu + 2 * φ.beta * φ.b * φ.c + 4 * φ.b * φ.c * φ.nu - 4 * φ.b *
      φ.d * φ.mu + φ.beta * φ.c) / (φ.b ^ 2 * φ.beta * φ.c)) + (φ.b - 1) / (2 * φ.b) := Iff.rfl

private lemma concave_quad_nonneg_of_root_bound {k m C X : ℝ}
    (hk1 : 1 < k) (hm : 0 < m) (hC : 0 ≤ C) (hX0 : 0 < X)
    (hXub : X ≤ (1 / 2 : ℝ) * Real.sqrt (((k - 1) ^ 2 * m + 4 * k * C) / (k ^ 2 * m)) +
      (k - 1) / (2 * k)) : 0 ≤ -k * m * X ^ 2 + (k - 1) * m * X + C := by
  have hk : 0 < k := by linarith
  set rad := ((k - 1) ^ 2 * m + 4 * k * C) / (k ^ 2 * m); set S := Real.sqrt rad
  have hden : 0 < k ^ 2 * m := mul_pos (sq_pos_of_pos hk) hm
  have hS_sq : S ^ 2 = rad := Real.sq_sqrt (div_nonneg (by positivity) hden.le)
  have hsq : ((k - 1) / k) ^ 2 ≤ S ^ 2 := by
    rw [hS_sq, div_pow, div_le_div_iff₀ (sq_pos_of_pos hk) hden]
    linarith [show 0 ≤ 4 * k * C * k ^ 2 by positivity]
  have hS_ge : (k - 1) / k ≤ S := by
    nlinarith [div_nonneg (sub_nonneg.mpr hk1.le) hk.le, Real.sqrt_nonneg rad]
  have hlb : (k - 1) / (2 * k) - (1 / 2 : ℝ) * S ≤ X := by
    linarith [show (k - 1) / (2 * k) = (1 / 2 : ℝ) * ((k - 1) / k) by ring, hS_ge, hX0]
  have hquad : 0 ≤ (k * m) * ((X - ((k - 1) / (2 * k) - (1 / 2 : ℝ) * S)) *
      (((k - 1) / (2 * k) + (1 / 2 : ℝ) * S) - X)) :=
    mul_nonneg (mul_pos hk hm).le (mul_nonneg (sub_nonneg.mpr hlb) (sub_nonneg.mpr (by linarith)))
  rw [show (k * m) * ((X - ((k - 1) / (2 * k) - (1 / 2 : ℝ) * S)) *
      (((k - 1) / (2 * k) + (1 / 2 : ℝ) * S) - X)) = (k * m) * ((1 / 4 : ℝ) * S ^ 2) -
      (k * m) * (X - (k - 1) / (2 * k)) ^ 2 by ring,
    show (k * m) * ((1 / 4 : ℝ) * S ^ 2) = (k - 1) ^ 2 * m / (4 * k) + C by
      rw [hS_sq]; dsimp only [rad]; field_simp [hk.ne', hm.ne']] at hquad
  linarith [show (k - 1) ^ 2 * m / (4 * k) + C - (k * m) * (X - (k - 1) / (2 * k)) ^ 2 =
    -k * m * X ^ 2 + (k - 1) * m * X + C by field_simp [hk.ne']; ring]

/-- In Region I with strictly positive parameters, `rationalY φ X` is nonnegative. -/
theorem rationalY_nonneg_of_inRegionI {φ : LVRMCoefficients} {X : ℝ}
    (hφ : φ.IsPositive) (hReg : InRegionI φ X) : 0 ≤ rationalY φ X := by
  rcases hφ with ⟨_, _, hc, hd, hmu, _, halpha, hbeta⟩
  rcases hReg with ⟨ha1, hab, _, hnu_ub, hX_pos, hX_ub⟩
  have hden_pos : 0 < denomY φ := by
    rw [denomY_apply]; linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hbeta.le) hmu.le,
      add_pos (mul_pos hbeta hc) (mul_pos halpha hd)]
  have hlin_neg : φ.a * φ.mu - φ.b * φ.mu - φ.c < 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hmu.le]
  have hCY : 0 ≤ φ.a * φ.mu * φ.nu - φ.b * φ.mu * φ.nu - φ.c * φ.nu +
      φ.alpha * φ.d + φ.d * φ.mu := by
    have hm := mul_le_mul_of_nonpos_right hnu_ub hlin_neg.le
    rw [div_mul_cancel₀ _ hlin_neg.ne] at hm; linarith
  rw [show (φ.alpha * φ.a ^ 2 * φ.d + 4 * φ.a ^ 2 * φ.mu * φ.nu - 4 * φ.a * φ.b * φ.mu * φ.nu -
      4 * φ.a * φ.c * φ.nu + 2 * φ.alpha * φ.a * φ.d + 4 * φ.a * φ.d * φ.mu + φ.alpha * φ.d) /
      (φ.a ^ 2 * φ.alpha * φ.d) = ((φ.a - 1) ^ 2 * (φ.alpha * φ.d) + 4 * φ.a *
      (φ.a * φ.mu * φ.nu - φ.b * φ.mu * φ.nu - φ.c * φ.nu + φ.alpha * φ.d + φ.d * φ.mu)) /
      (φ.a ^ 2 * (φ.alpha * φ.d)) by ring] at hX_ub
  have hnum := concave_quad_nonneg_of_root_bound ha1 (mul_pos halpha hd) hCY hX_pos hX_ub
  rw [rationalY_apply, ← denomY_apply φ]; refine div_nonneg ?_ hden_pos.le; linarith

/-- In Region II with strictly positive parameters, `rationalZ φ X` is nonnegative. -/
theorem rationalZ_nonneg_of_inRegionII {φ : LVRMCoefficients} {X : ℝ}
    (hφ : φ.IsPositive) (hReg : InRegionII φ X) : 0 ≤ rationalZ φ X := by
  rcases hφ with ⟨_, _, hc, hd, _, hnu, halpha, hbeta⟩
  rcases hReg with ⟨hb1, hba, _, hmu_ub, hX_pos, hX_ub⟩
  have hden_pos : 0 < denomZ φ := by
    rw [denomZ_apply]; linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hba) halpha.le) hnu.le,
      add_pos (mul_pos hbeta hc) (mul_pos halpha hd)]
  have hlin_pos : 0 < φ.a * φ.nu - φ.b * φ.nu + φ.d := by
    linarith [mul_nonneg (sub_nonneg.mpr hba) hnu.le]
  have hCZ : 0 ≤ -φ.a * φ.mu * φ.nu + φ.b * φ.mu * φ.nu + φ.beta * φ.c +
      φ.c * φ.nu - φ.d * φ.mu := by
    have hm := mul_le_mul_of_nonneg_right hmu_ub hlin_pos.le
    rw [div_mul_cancel₀ _ hlin_pos.ne'] at hm; linarith
  rw [show (-4 * φ.a * φ.b * φ.mu * φ.nu + φ.beta * φ.b ^ 2 * φ.c + 4 * φ.b ^ 2 * φ.mu * φ.nu +
      2 * φ.beta * φ.b * φ.c + 4 * φ.b * φ.c * φ.nu - 4 * φ.b * φ.d * φ.mu + φ.beta * φ.c) /
      (φ.b ^ 2 * φ.beta * φ.c) = ((φ.b - 1) ^ 2 * (φ.beta * φ.c) + 4 * φ.b *
      (-φ.a * φ.mu * φ.nu + φ.b * φ.mu * φ.nu + φ.beta * φ.c + φ.c * φ.nu - φ.d * φ.mu)) /
      (φ.b ^ 2 * (φ.beta * φ.c)) by ring] at hX_ub
  have hnum := concave_quad_nonneg_of_root_bound hb1 (mul_pos hbeta hc) hCZ hX_pos hX_ub
  rw [rationalZ_apply, ← denomZ_apply φ]; refine div_nonneg ?_ hden_pos.le; linarith

/-! ### 4. Fourth-Order Shifted Expansion (Eq. (17)) and Jacobian `J_1(δ)` -/

/-- Coefficients `(b_1..b_{14}, c_1..c_{11}, d_1..d_{11})` of Eq. (17). -/
@[ext]
structure ShiftCoefficients where
  /-- Coefficient `b_1` of `x`. -/ b1 : ℝ
  /-- Coefficient `b_2` of `x^2`. -/ b2 : ℝ
  /-- Coefficient `b_3` of `x^3`. -/ b3 : ℝ
  /-- Coefficient `b_4` of `x^4`. -/ b4 : ℝ
  /-- Coefficient `b_5` of `y`. -/ b5 : ℝ
  /-- Coefficient `b_6` of `z`. -/ b6 : ℝ
  /-- Coefficient `b_7` of `x y`. -/ b7 : ℝ
  /-- Coefficient `b_8` of `x^2 y`. -/ b8 : ℝ
  /-- Coefficient `b_9` of `x^3 y`. -/ b9 : ℝ
  /-- Coefficient `b_{10}` of `x^4 y`. -/ b10 : ℝ
  /-- Coefficient `b_{11}` of `x z`. -/ b11 : ℝ
  /-- Coefficient `b_{12}` of `x^2 z`. -/ b12 : ℝ
  /-- Coefficient `b_{13}` of `x^3 z`. -/ b13 : ℝ
  /-- Coefficient `b_{14}` of `x^4 z`. -/ b14 : ℝ
  /-- Coefficient `c_1` of `y`. -/ c1 : ℝ
  /-- Coefficient `c_2` of `x`. -/ c2 : ℝ
  /-- Coefficient `c_3` of `x^2`. -/ c3 : ℝ
  /-- Coefficient `c_4` of `x^3`. -/ c4 : ℝ
  /-- Coefficient `c_5` of `x^4`. -/ c5 : ℝ
  /-- Coefficient `c_6` of `x y`. -/ c6 : ℝ
  /-- Coefficient `c_7` of `x^2 y`. -/ c7 : ℝ
  /-- Coefficient `c_8` of `x^3 y`. -/ c8 : ℝ
  /-- Coefficient `c_9` of `x^4 y`. -/ c9 : ℝ
  /-- Coefficient `c_{10}` of `z`. -/ c10 : ℝ
  /-- Coefficient `c_{11}` of `y z`. -/ c11 : ℝ
  /-- Coefficient `d_1` of `z`. -/ d1 : ℝ
  /-- Coefficient `d_2` of `x`. -/ d2 : ℝ
  /-- Coefficient `d_3` of `x^2`. -/ d3 : ℝ
  /-- Coefficient `d_4` of `x^3`. -/ d4 : ℝ
  /-- Coefficient `d_5` of `x^4`. -/ d5 : ℝ
  /-- Coefficient `d_6` of `y`. -/ d6 : ℝ
  /-- Coefficient `d_7` of `x z`. -/ d7 : ℝ
  /-- Coefficient `d_8` of `x^2 z`. -/ d8 : ℝ
  /-- Coefficient `d_9` of `x^3 z`. -/ d9 : ℝ
  /-- Coefficient `d_{10}` of `x^4 z`. -/ d10 : ℝ
  /-- Coefficient `d_{11}` of `y z`. -/ d11 : ℝ

/-- Exact Taylor shift coefficients of `lvrmField φ` at `E` up to order 4 in `x`. -/
@[expose] def shiftCoefficientsAt (φ : LVRMCoefficients) (E : Fin 3 → ℝ) : ShiftCoefficients :=
  let A := 1 + φ.a * E 0; let B := 1 + φ.b * E 0;
  { b1 := 1 - 2 * E 0 - E 1 / A ^ 2 - E 2 / B ^ 2, b2 := -1 + φ.a * E 1 / A ^ 3 +
      φ.b * E 2 / B ^ 3, b3 := -(φ.a ^ 2) * E 1 / A ^ 4 - φ.b ^ 2 * E 2 / B ^ 4,
    b4 := φ.a ^ 3 * E 1 / A ^ 5 + φ.b ^ 3 * E 2 / B ^ 5, b5 := -E 0 / A, b6 := -E 0 / B,
    b7 := -1 / A ^ 2, b8 := φ.a / A ^ 3, b9 := -(φ.a ^ 2) / A ^ 4, b10 := φ.a ^ 3 / A ^ 5,
    b11 := -1 / B ^ 2, b12 := φ.b / B ^ 3, b13 := -(φ.b ^ 2) / B ^ 4, b14 := φ.b ^ 3 / B ^ 5,
    c1 := φ.c * E 0 / A - φ.mu - φ.alpha * E 2, c2 := φ.c * E 1 / A ^ 2,
    c3 := -φ.c * φ.a * E 1 / A ^ 3, c4 := φ.c * φ.a ^ 2 * E 1 / A ^ 4, c5 := -φ.c * φ.a ^ 3 *
      E 1 / A ^ 5, c6 := φ.c / A ^ 2, c7 := -φ.c * φ.a / A ^ 3, c8 := φ.c * φ.a ^ 2 / A ^ 4,
    c9 := -φ.c * φ.a ^ 3 / A ^ 5, c10 := -φ.alpha * E 1, c11 := -φ.alpha,
    d1 := φ.d * E 0 / B - φ.nu - φ.beta * E 1, d2 := φ.d * E 2 / B ^ 2,
    d3 := -φ.d * φ.b * E 2 / B ^ 3, d4 := φ.d * φ.b ^ 2 * E 2 / B ^ 4, d5 := -φ.d * φ.b ^ 3 *
      E 2 / B ^ 5, d6 := -φ.beta * E 2, d7 := φ.d / B ^ 2, d8 := -φ.d * φ.b / B ^ 3,
    d9 := φ.d * φ.b ^ 2 / B ^ 4, d10 := -φ.d * φ.b ^ 3 / B ^ 5, d11 := -φ.beta }
lemma shiftCoefficientsAt_def (φ) : shiftCoefficientsAt φ = fun E ↦
    let A := 1 + φ.a * E 0; let B := 1 + φ.b * E 0;
    { b1 := 1 - 2 * E 0 - E 1 / A ^ 2 - E 2 / B ^ 2, b2 := -1 + φ.a * E 1 / A ^ 3 +
        φ.b * E 2 / B ^ 3, b3 := -(φ.a ^ 2) * E 1 / A ^ 4 - φ.b ^ 2 * E 2 / B ^ 4,
      b4 := φ.a ^ 3 * E 1 / A ^ 5 + φ.b ^ 3 * E 2 / B ^ 5, b5 := -E 0 / A, b6 := -E 0 / B,
      b7 := -1 / A ^ 2, b8 := φ.a / A ^ 3, b9 := -(φ.a ^ 2) / A ^ 4, b10 := φ.a ^ 3 / A ^ 5,
      b11 := -1 / B ^ 2, b12 := φ.b / B ^ 3, b13 := -(φ.b ^ 2) / B ^ 4, b14 := φ.b ^ 3 / B ^ 5,
      c1 := φ.c * E 0 / A - φ.mu - φ.alpha * E 2, c2 := φ.c * E 1 / A ^ 2,
      c3 := -φ.c * φ.a * E 1 / A ^ 3, c4 := φ.c * φ.a ^ 2 * E 1 / A ^ 4, c5 := -φ.c * φ.a ^ 3 *
        E 1 / A ^ 5, c6 := φ.c / A ^ 2, c7 := -φ.c * φ.a / A ^ 3, c8 := φ.c * φ.a ^ 2 / A ^ 4,
      c9 := -φ.c * φ.a ^ 3 / A ^ 5, c10 := -φ.alpha * E 1, c11 := -φ.alpha,
      d1 := φ.d * E 0 / B - φ.nu - φ.beta * E 1, d2 := φ.d * E 2 / B ^ 2,
      d3 := -φ.d * φ.b * E 2 / B ^ 3, d4 := φ.d * φ.b ^ 2 * E 2 / B ^ 4, d5 := -φ.d * φ.b ^ 3 *
        E 2 / B ^ 5, d6 := -φ.beta * E 2, d7 := φ.d / B ^ 2, d8 := -φ.d * φ.b / B ^ 3,
      d9 := φ.d * φ.b ^ 2 / B ^ 4, d10 := -φ.d * φ.b ^ 3 / B ^ 5, d11 := -φ.beta } := rfl
@[simp, grind =] lemma shiftCoefficientsAt_b1 (φ E) : (shiftCoefficientsAt φ E).b1 =
    1 - 2 * E 0 - E 1 / (1 + φ.a * E 0) ^ 2 - E 2 / (1 + φ.b * E 0) ^ 2 := rfl
@[simp, grind =] lemma shiftCoefficientsAt_b5 (φ E) :
    (shiftCoefficientsAt φ E).b5 = -E 0 / (1 + φ.a * E 0) := rfl
@[simp, grind =] lemma shiftCoefficientsAt_b6 (φ E) :
    (shiftCoefficientsAt φ E).b6 = -E 0 / (1 + φ.b * E 0) := rfl
@[simp, grind =] lemma shiftCoefficientsAt_c1 (φ E) :
    (shiftCoefficientsAt φ E).c1 = φ.c * E 0 / (1 + φ.a * E 0) - φ.mu - φ.alpha * E 2 := rfl
@[simp, grind =] lemma shiftCoefficientsAt_c2 (φ E) :
    (shiftCoefficientsAt φ E).c2 = φ.c * E 1 / (1 + φ.a * E 0) ^ 2 := rfl
@[simp, grind =] lemma shiftCoefficientsAt_c10 (φ E) :
    (shiftCoefficientsAt φ E).c10 = -φ.alpha * E 1 := rfl
@[simp, grind =] lemma shiftCoefficientsAt_d1 (φ E) :
    (shiftCoefficientsAt φ E).d1 = φ.d * E 0 / (1 + φ.b * E 0) - φ.nu - φ.beta * E 1 := rfl
@[simp, grind =] lemma shiftCoefficientsAt_d2 (φ E) :
    (shiftCoefficientsAt φ E).d2 = φ.d * E 2 / (1 + φ.b * E 0) ^ 2 := rfl
@[simp, grind =] lemma shiftCoefficientsAt_d6 (φ E) :
    (shiftCoefficientsAt φ E).d6 = -φ.beta * E 2 := rfl

/-- Fourth-order polynomial vector field `(F^1_φ, F^2_φ, F^3_φ)` in Eq. (17). -/
@[expose] def shiftedPolyField (ψ : ShiftCoefficients) (xyz : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ψ.b10 * xyz 0 ^ 4 * xyz 1 + ψ.b9 * xyz 0 ^ 3 * xyz 1 + ψ.b8 * xyz 0 ^ 2 * xyz 1 +
      ψ.b7 * xyz 0 * xyz 1 + ψ.b14 * xyz 0 ^ 4 * xyz 2 + ψ.b13 * xyz 0 ^ 3 * xyz 2 +
      ψ.b12 * xyz 0 ^ 2 * xyz 2 + ψ.b11 * xyz 0 * xyz 2 + ψ.b4 * xyz 0 ^ 4 + ψ.b3 * xyz 0 ^ 3 +
      ψ.b2 * xyz 0 ^ 2 + ψ.b1 * xyz 0 + ψ.b5 * xyz 1 + ψ.b6 * xyz 2,
    ψ.c9 * xyz 0 ^ 4 * xyz 1 + ψ.c8 * xyz 0 ^ 3 * xyz 1 + ψ.c7 * xyz 0 ^ 2 * xyz 1 +
      ψ.c6 * xyz 0 * xyz 1 + ψ.c5 * xyz 0 ^ 4 + ψ.c4 * xyz 0 ^ 3 + ψ.c3 * xyz 0 ^ 2 +
      ψ.c2 * xyz 0 + ψ.c11 * xyz 1 * xyz 2 + ψ.c1 * xyz 1 + ψ.c10 * xyz 2,
    ψ.d10 * xyz 0 ^ 4 * xyz 2 + ψ.d9 * xyz 0 ^ 3 * xyz 2 + ψ.d8 * xyz 0 ^ 2 * xyz 2 +
      ψ.d7 * xyz 0 * xyz 2 + ψ.d5 * xyz 0 ^ 4 + ψ.d4 * xyz 0 ^ 3 + ψ.d3 * xyz 0 ^ 2 +
      ψ.d2 * xyz 0 + ψ.d11 * xyz 1 * xyz 2 + ψ.d6 * xyz 1 + ψ.d1 * xyz 2]
lemma shiftedPolyField_def (ψ) : shiftedPolyField ψ = fun xyz ↦
    ![ψ.b10 * xyz 0 ^ 4 * xyz 1 + ψ.b9 * xyz 0 ^ 3 * xyz 1 + ψ.b8 * xyz 0 ^ 2 * xyz 1 +
        ψ.b7 * xyz 0 * xyz 1 + ψ.b14 * xyz 0 ^ 4 * xyz 2 + ψ.b13 * xyz 0 ^ 3 * xyz 2 +
        ψ.b12 * xyz 0 ^ 2 * xyz 2 + ψ.b11 * xyz 0 * xyz 2 + ψ.b4 * xyz 0 ^ 4 + ψ.b3 * xyz 0 ^ 3 +
        ψ.b2 * xyz 0 ^ 2 + ψ.b1 * xyz 0 + ψ.b5 * xyz 1 + ψ.b6 * xyz 2,
      ψ.c9 * xyz 0 ^ 4 * xyz 1 + ψ.c8 * xyz 0 ^ 3 * xyz 1 + ψ.c7 * xyz 0 ^ 2 * xyz 1 +
        ψ.c6 * xyz 0 * xyz 1 + ψ.c5 * xyz 0 ^ 4 + ψ.c4 * xyz 0 ^ 3 + ψ.c3 * xyz 0 ^ 2 +
        ψ.c2 * xyz 0 + ψ.c11 * xyz 1 * xyz 2 + ψ.c1 * xyz 1 + ψ.c10 * xyz 2,
      ψ.d10 * xyz 0 ^ 4 * xyz 2 + ψ.d9 * xyz 0 ^ 3 * xyz 2 + ψ.d8 * xyz 0 ^ 2 * xyz 2 +
        ψ.d7 * xyz 0 * xyz 2 + ψ.d5 * xyz 0 ^ 4 + ψ.d4 * xyz 0 ^ 3 + ψ.d3 * xyz 0 ^ 2 +
        ψ.d2 * xyz 0 + ψ.d11 * xyz 1 * xyz 2 + ψ.d6 * xyz 1 + ψ.d1 * xyz 2] := rfl
@[simp, grind =] lemma shiftedPolyField_zero (ψ xyz) : shiftedPolyField ψ xyz 0 =
    ψ.b10 * xyz 0 ^ 4 * xyz 1 + ψ.b9 * xyz 0 ^ 3 * xyz 1 + ψ.b8 * xyz 0 ^ 2 * xyz 1 +
      ψ.b7 * xyz 0 * xyz 1 + ψ.b14 * xyz 0 ^ 4 * xyz 2 + ψ.b13 * xyz 0 ^ 3 * xyz 2 +
      ψ.b12 * xyz 0 ^ 2 * xyz 2 + ψ.b11 * xyz 0 * xyz 2 + ψ.b4 * xyz 0 ^ 4 + ψ.b3 * xyz 0 ^ 3 +
      ψ.b2 * xyz 0 ^ 2 + ψ.b1 * xyz 0 + ψ.b5 * xyz 1 + ψ.b6 * xyz 2 := rfl
@[simp, grind =] lemma shiftedPolyField_one (ψ xyz) : shiftedPolyField ψ xyz 1 =
    ψ.c9 * xyz 0 ^ 4 * xyz 1 + ψ.c8 * xyz 0 ^ 3 * xyz 1 + ψ.c7 * xyz 0 ^ 2 * xyz 1 +
      ψ.c6 * xyz 0 * xyz 1 + ψ.c5 * xyz 0 ^ 4 + ψ.c4 * xyz 0 ^ 3 + ψ.c3 * xyz 0 ^ 2 +
      ψ.c2 * xyz 0 + ψ.c11 * xyz 1 * xyz 2 + ψ.c1 * xyz 1 + ψ.c10 * xyz 2 := rfl
@[simp, grind =] lemma shiftedPolyField_two (ψ xyz) : shiftedPolyField ψ xyz 2 =
    ψ.d10 * xyz 0 ^ 4 * xyz 2 + ψ.d9 * xyz 0 ^ 3 * xyz 2 + ψ.d8 * xyz 0 ^ 2 * xyz 2 +
      ψ.d7 * xyz 0 * xyz 2 + ψ.d5 * xyz 0 ^ 4 + ψ.d4 * xyz 0 ^ 3 + ψ.d3 * xyz 0 ^ 2 +
      ψ.d2 * xyz 0 + ψ.d11 * xyz 1 * xyz 2 + ψ.d6 * xyz 1 + ψ.d1 * xyz 2 := rfl

private lemma add_mul_inv_shift_taylor4 {a E0 x : ℝ}
    (hA : 1 + a * E0 ≠ 0) (hAx : 1 + a * (E0 + x) ≠ 0) :
    (E0 + x) / (1 + a * (E0 + x)) = E0 * (1 + a * E0)⁻¹ + x * (1 + a * E0)⁻¹ ^ 2 -
      a * x ^ 2 * (1 + a * E0)⁻¹ ^ 3 + a ^ 2 * x ^ 3 * (1 + a * E0)⁻¹ ^ 4 -
      a ^ 3 * x ^ 4 * (1 + a * E0)⁻¹ ^ 5 +
      a ^ 4 * x ^ 5 / ((1 + a * E0) ^ 5 * (1 + a * (E0 + x))) := by
  set A := 1 + a * E0; set Ax := 1 + a * (E0 + x); set rA := A⁻¹; set rAx := Ax⁻¹
  have hp (k : ℕ) : A ^ k * rA ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hA, one_pow]
  have hD : A ^ 5 * Ax ≠ 0 := mul_ne_zero (pow_ne_zero 5 hA) hAx
  rw [div_eq_mul_inv, div_eq_mul_inv]; apply mul_left_cancel₀ hD
  calc (A ^ 5 * Ax) * ((E0 + x) * rAx) = (E0 + x) * A ^ 5 * (Ax * rAx) := by ring
    _ = (E0 * A ^ 4 + x * A ^ 3 - a * x ^ 2 * A ^ 2 + a ^ 2 * x ^ 3 * A - a ^ 3 * x ^ 4) *
          Ax + a ^ 4 * x ^ 5 := by rw [mul_inv_cancel₀ hAx, mul_one]; dsimp only [A, Ax]; ring
    _ = E0 * A ^ 4 * Ax * (A ^ 1 * rA ^ 1) + x * A ^ 3 * Ax * (A ^ 2 * rA ^ 2) -
          a * x ^ 2 * A ^ 2 * Ax * (A ^ 3 * rA ^ 3) + a ^ 2 * x ^ 3 * A * Ax * (A ^ 4 * rA ^ 4) -
          a ^ 3 * x ^ 4 * Ax * (A ^ 5 * rA ^ 5) +
          a ^ 4 * x ^ 5 * ((A ^ 5 * Ax) * (A ^ 5 * Ax)⁻¹) := by
        simp only [hp, mul_inv_cancel₀ hD, mul_one]; ring
    _ = (A ^ 5 * Ax) * (E0 * rA + x * rA ^ 2 - a * x ^ 2 * rA ^ 3 + a ^ 2 * x ^ 3 * rA ^ 4 -
          a ^ 3 * x ^ 4 * rA ^ 5 + a ^ 4 * x ^ 5 * (A ^ 5 * Ax)⁻¹) := by ring

/-- Exact 4th-order shifted expansion identity showing the remainder is divisible by `xyz 0 ^ 5`
with denominators `(1 + a * E 0)^5 * (1 + a * (E 0 + x))` and its `b`-analog. -/
theorem lvrmField_sub_eq_shiftedPolyField_add_remainder (φ : LVRMCoefficients)
    {E xyz : Fin 3 → ℝ} (hE : E ∈ positiveDenominatorSet φ)
    (hEx : E + xyz ∈ positiveDenominatorSet φ) :
    lvrmField φ (E + xyz) - lvrmField φ E - shiftedPolyField (shiftCoefficientsAt φ E) xyz =
      ![-((E 1 + xyz 1) * φ.a ^ 4 * xyz 0 ^ 5 / ((1 + φ.a * E 0) ^ 5 *
            (1 + φ.a * (E 0 + xyz 0)))) - (E 2 + xyz 2) * φ.b ^ 4 * xyz 0 ^ 5 /
            ((1 + φ.b * E 0) ^ 5 * (1 + φ.b * (E 0 + xyz 0))),
        φ.c * (E 1 + xyz 1) * φ.a ^ 4 * xyz 0 ^ 5 /
          ((1 + φ.a * E 0) ^ 5 * (1 + φ.a * (E 0 + xyz 0))),
        φ.d * (E 2 + xyz 2) * φ.b ^ 4 * xyz 0 ^ 5 /
          ((1 + φ.b * E 0) ^ 5 * (1 + φ.b * (E 0 + xyz 0)))] := by
  have heA := add_mul_inv_shift_taylor4 hE.1 hEx.1
  have heB := add_mul_inv_shift_taylor4 hE.2 hEx.2
  ext i; match i with
  | 0 =>
    simp only [Pi.sub_apply, Matrix.cons_val_zero]
    rw [lvrmField_zero, lvrmField_zero, shiftedPolyField_zero, shiftCoefficientsAt_def]
    simp only [Pi.add_apply]; rw [show (E 0 + xyz 0) * (E 1 + xyz 1) / (1 + φ.a * (E 0 + xyz 0)) =
        (E 1 + xyz 1) * ((E 0 + xyz 0) / (1 + φ.a * (E 0 + xyz 0))) by ring,
      show (E 0 + xyz 0) * (E 2 + xyz 2) / (1 + φ.b * (E 0 + xyz 0)) =
        (E 2 + xyz 2) * ((E 0 + xyz 0) / (1 + φ.b * (E 0 + xyz 0))) by ring, heA, heB]
    simp only [div_eq_mul_inv, inv_pow]; ring
  | 1 =>
    simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [lvrmField_one, lvrmField_one, shiftedPolyField_one, shiftCoefficientsAt_def]
    simp only [Pi.add_apply]; rw [show φ.c * (E 0 + xyz 0) * (E 1 + xyz 1) /
        (1 + φ.a * (E 0 + xyz 0)) = φ.c * (E 1 + xyz 1) *
        ((E 0 + xyz 0) / (1 + φ.a * (E 0 + xyz 0))) by ring, heA]
    simp only [div_eq_mul_inv, inv_pow]; ring
  | 2 =>
    simp only [Pi.sub_apply, Matrix.cons_val]
    rw [lvrmField_two, lvrmField_two, shiftedPolyField_two, shiftCoefficientsAt_def]
    simp only [Pi.add_apply]; rw [show φ.d * (E 0 + xyz 0) * (E 2 + xyz 2) /
        (1 + φ.b * (E 0 + xyz 0)) = φ.d * (E 2 + xyz 2) *
        ((E 0 + xyz 0) / (1 + φ.b * (E 0 + xyz 0))) by ring, heB]
    simp only [div_eq_mul_inv, inv_pow]; ring

/-- Linear-part projection `δ = (b_1, b_5, b_6, c_1, c_2, c_{10}, d_1, d_2, d_6)` in `J_1(δ)`. -/
@[ext]
structure LinearizationEntries where
  /-- Entry `(0, 0)` (`b_1`). -/ b1 : ℝ
  /-- Entry `(0, 1)` (`b_5`). -/ b5 : ℝ
  /-- Entry `(0, 2)` (`b_6`). -/ b6 : ℝ
  /-- Entry `(1, 1)` (`c_1`). -/ c1 : ℝ
  /-- Entry `(1, 0)` (`c_2`). -/ c2 : ℝ
  /-- Entry `(1, 2)` (`c_{10}`). -/ c10 : ℝ
  /-- Entry `(2, 2)` (`d_1`). -/ d1 : ℝ
  /-- Entry `(2, 0)` (`d_2`). -/ d2 : ℝ
  /-- Entry `(2, 1)` (`d_6`). -/ d6 : ℝ

/-- Linear projection `P : ShiftCoefficients → LinearizationEntries`. -/
@[expose] def projLinearization (ψ : ShiftCoefficients) : LinearizationEntries where
  b1 := ψ.b1; b5 := ψ.b5; b6 := ψ.b6; c1 := ψ.c1; c2 := ψ.c2; c10 := ψ.c10
  d1 := ψ.d1; d2 := ψ.d2; d6 := ψ.d6
lemma projLinearization_def : projLinearization = fun ψ ↦
    { b1 := ψ.b1, b5 := ψ.b5, b6 := ψ.b6, c1 := ψ.c1, c2 := ψ.c2, c10 := ψ.c10,
      d1 := ψ.d1, d2 := ψ.d2, d6 := ψ.d6 } := rfl
@[simp, grind =] lemma projLinearization_b1 (ψ) : (projLinearization ψ).b1 = ψ.b1 := rfl
@[simp, grind =] lemma projLinearization_b5 (ψ) : (projLinearization ψ).b5 = ψ.b5 := rfl
@[simp, grind =] lemma projLinearization_b6 (ψ) : (projLinearization ψ).b6 = ψ.b6 := rfl
@[simp, grind =] lemma projLinearization_c1 (ψ) : (projLinearization ψ).c1 = ψ.c1 := rfl
@[simp, grind =] lemma projLinearization_c2 (ψ) : (projLinearization ψ).c2 = ψ.c2 := rfl
@[simp, grind =] lemma projLinearization_c10 (ψ) : (projLinearization ψ).c10 = ψ.c10 := rfl
@[simp, grind =] lemma projLinearization_d1 (ψ) : (projLinearization ψ).d1 = ψ.d1 := rfl
@[simp, grind =] lemma projLinearization_d2 (ψ) : (projLinearization ψ).d2 = ψ.d2 := rfl
@[simp, grind =] lemma projLinearization_d6 (ψ) : (projLinearization ψ).d6 = ψ.d6 := rfl

/-- Linearization entries `P(shiftCoefficientsAt φ E)` at a state `E : Fin 3 → ℝ`. -/
@[expose] def lvrmLinearizationAt (φ : LVRMCoefficients) (E : Fin 3 → ℝ) : LinearizationEntries :=
  projLinearization (shiftCoefficientsAt φ E)
lemma lvrmLinearizationAt_def (φ) :
    lvrmLinearizationAt φ = fun E ↦ projLinearization (shiftCoefficientsAt φ E) := rfl
@[simp, grind =] lemma lvrmLinearizationAt_b1 (φ E) : (lvrmLinearizationAt φ E).b1 =
    1 - 2 * E 0 - E 1 / (1 + φ.a * E 0) ^ 2 - E 2 / (1 + φ.b * E 0) ^ 2 := rfl
@[simp, grind =] lemma lvrmLinearizationAt_b5 (φ E) :
    (lvrmLinearizationAt φ E).b5 = -E 0 / (1 + φ.a * E 0) := rfl
@[simp, grind =] lemma lvrmLinearizationAt_b6 (φ E) :
    (lvrmLinearizationAt φ E).b6 = -E 0 / (1 + φ.b * E 0) := rfl
@[simp, grind =] lemma lvrmLinearizationAt_c1 (φ E) :
    (lvrmLinearizationAt φ E).c1 = φ.c * E 0 / (1 + φ.a * E 0) - φ.mu - φ.alpha * E 2 := rfl
@[simp, grind =] lemma lvrmLinearizationAt_c2 (φ E) :
    (lvrmLinearizationAt φ E).c2 = φ.c * E 1 / (1 + φ.a * E 0) ^ 2 := rfl
@[simp, grind =] lemma lvrmLinearizationAt_c10 (φ E) :
    (lvrmLinearizationAt φ E).c10 = -φ.alpha * E 1 := rfl
@[simp, grind =] lemma lvrmLinearizationAt_d1 (φ E) :
    (lvrmLinearizationAt φ E).d1 = φ.d * E 0 / (1 + φ.b * E 0) - φ.nu - φ.beta * E 1 := rfl
@[simp, grind =] lemma lvrmLinearizationAt_d2 (φ E) :
    (lvrmLinearizationAt φ E).d2 = φ.d * E 2 / (1 + φ.b * E 0) ^ 2 := rfl
@[simp, grind =] lemma lvrmLinearizationAt_d6 (φ E) :
    (lvrmLinearizationAt φ E).d6 = -φ.beta * E 2 := rfl

/-- Jacobian matrix `J_1(δ)` from Eq. (17). -/
@[expose] def jacobianMatrix (δ : LinearizationEntries) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![δ.b1, δ.b5, δ.b6], ![δ.c2, δ.c1, δ.c10], ![δ.d2, δ.d6, δ.d1]]
lemma jacobianMatrix_def : jacobianMatrix = fun δ ↦
    ![![δ.b1, δ.b5, δ.b6], ![δ.c2, δ.c1, δ.c10], ![δ.d2, δ.d6, δ.d1]] := rfl
@[simp, grind =] lemma jacobianMatrix_mulVec (δ v) : (jacobianMatrix δ).mulVec v =
    ![δ.b1 * v 0 + δ.b5 * v 1 + δ.b6 * v 2, δ.c2 * v 0 + δ.c1 * v 1 + δ.c10 * v 2,
      δ.d2 * v 0 + δ.d6 * v 1 + δ.d1 * v 2] := by
  ext i; fin_cases i <;> simp [jacobianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] lemma jacobianMatrix_00 (δ) : jacobianMatrix δ 0 0 = δ.b1 := rfl
@[simp, grind =] lemma jacobianMatrix_01 (δ) : jacobianMatrix δ 0 1 = δ.b5 := rfl
@[simp, grind =] lemma jacobianMatrix_02 (δ) : jacobianMatrix δ 0 2 = δ.b6 := rfl
@[simp, grind =] lemma jacobianMatrix_10 (δ) : jacobianMatrix δ 1 0 = δ.c2 := rfl
@[simp, grind =] lemma jacobianMatrix_11 (δ) : jacobianMatrix δ 1 1 = δ.c1 := rfl
@[simp, grind =] lemma jacobianMatrix_12 (δ) : jacobianMatrix δ 1 2 = δ.c10 := rfl
@[simp, grind =] lemma jacobianMatrix_20 (δ) : jacobianMatrix δ 2 0 = δ.d2 := rfl
@[simp, grind =] lemma jacobianMatrix_21 (δ) : jacobianMatrix δ 2 1 = δ.d6 := rfl
@[simp, grind =] lemma jacobianMatrix_22 (δ) : jacobianMatrix δ 2 2 = δ.d1 := rfl

/-- Characteristic polynomial of `J_1(δ)` matching L303–304. -/
theorem charpoly_jacobianMatrix (δ : LinearizationEntries) : (jacobianMatrix δ).charpoly =
    Polynomial.X ^ 3 + Polynomial.C (-(δ.b1 + δ.c1 + δ.d1)) * Polynomial.X ^ 2 +
      Polynomial.C (δ.b1 * δ.c1 - δ.b5 * δ.c2 + δ.b1 * δ.d1 - δ.b6 * δ.d2 +
        δ.c1 * δ.d1 - δ.c10 * δ.d6) * Polynomial.X +
      Polynomial.C (-(δ.b1 * δ.c1 * δ.d1 - δ.b5 * δ.c2 * δ.d1 - δ.b6 * δ.c1 * δ.d2 +
        δ.b5 * δ.c10 * δ.d2 + δ.b6 * δ.c2 * δ.d6 - δ.b1 * δ.c10 * δ.d6)) := by
  rw [Matrix.charpoly_fin_three_eq]
  have htr : (jacobianMatrix δ).trace = δ.b1 + δ.c1 + δ.d1 := by
    simp [Matrix.trace, Fin.sum_univ_three, add_assoc]
  have hdet : (jacobianMatrix δ).det = δ.b1 * δ.c1 * δ.d1 - δ.b5 * δ.c2 * δ.d1 -
      δ.b6 * δ.c1 * δ.d2 + δ.b5 * δ.c10 * δ.d2 + δ.b6 * δ.c2 * δ.d6 - δ.b1 * δ.c10 * δ.d6 := by
    rw [Matrix.det_fin_three]; simp; ring
  simp only [jacobianMatrix_00, jacobianMatrix_01, jacobianMatrix_02, jacobianMatrix_10,
    jacobianMatrix_11, jacobianMatrix_12, jacobianMatrix_20, jacobianMatrix_21, jacobianMatrix_22]
  rw [htr, hdet]; simp only [map_neg, map_add, map_sub, map_mul]; ring

/-- Evaluating `jacobianMatrix (lvrmLinearizationAt φ 0)` recovers `jacobianOrigin φ`. -/
theorem jacobianMatrix_zero_eq_jacobianOrigin (φ : LVRMCoefficients) :
    jacobianMatrix (lvrmLinearizationAt φ 0) = jacobianOrigin φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma hasFDerivAt_quot {f g : (Fin 3 → ℝ) → ℝ} {f' g' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {E : Fin 3 → ℝ} (hf : HasFDerivAt f f' E) (hg : HasFDerivAt g g' E) (hgE : g E ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x) ((g E)⁻¹ • f' - (f E / g E ^ 2) • g') E := by
  convert hf.mul ((hasFDerivAt_inv hgE).comp E hg) using 1
  · funext x; simp [div_eq_mul_inv]
  · ext v; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring

/-- Exact Fréchet derivative of `lvrmField φ` at any point `E ∈ positiveDenominatorSet φ`. -/
theorem hasFDerivAt_lvrmField {φ : LVRMCoefficients} {E : Fin 3 → ℝ}
    (hE : E ∈ positiveDenominatorSet φ) :
    HasFDerivAt (lvrmField φ)
      (jacobianMatrix (lvrmLinearizationAt φ E)).mulVecLin.toContinuousLinearMap E := by
  have hA : 1 + φ.a * E 0 ≠ 0 := hE.1; have hB : 1 + φ.b * E 0 ≠ 0 := hE.2
  have hArA : (1 + φ.a * E 0)⁻¹ = (1 + φ.a * E 0) * ((1 + φ.a * E 0) ^ 2)⁻¹ := by
    rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  have hBrB : (1 + φ.b * E 0)⁻¹ = (1 + φ.b * E 0) * ((1 + φ.b * E 0) ^ 2)⁻¹ := by
    rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
  have h0 := p0.hasFDerivAt (x := E); have h1 := p1.hasFDerivAt (x := E)
  have h2 := p2.hasFDerivAt (x := E)
  have hdA : HasFDerivAt (fun x : Fin 3 → ℝ ↦ 1 + φ.a * x 0) (φ.a • p0) E :=
    (hasFDerivAt_const_add_iff (1 : ℝ)).mpr (h0.const_mul φ.a)
  have hdB : HasFDerivAt (fun x : Fin 3 → ℝ ↦ 1 + φ.b * x 0) (φ.b • p0) E :=
    (hasFDerivAt_const_add_iff (1 : ℝ)).mpr (h0.const_mul φ.b)
  set J := (jacobianMatrix (lvrmLinearizationAt φ E)).mulVecLin.toContinuousLinearMap
  refine hasFDerivAt_pi'' fun i ↦ ?_; match i with
  | 0 =>
    convert ((h0.mul ((hasFDerivAt_const (1 : ℝ) E).sub h0)).sub
      (hasFDerivAt_quot (h0.mul h1) hdA hA)).sub (hasFDerivAt_quot (h0.mul h2) hdB hB) using 1
    · funext x; rw [lvrmField_zero]; rfl
    · ext v; simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.coe_mulVecLin, jacobianMatrix_mulVec,
        Matrix.cons_val_zero, lvrmLinearizationAt_b1, lvrmLinearizationAt_b5,
        lvrmLinearizationAt_b6, sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul,
        Pi.mul_apply, Pi.sub_apply, p0, p1, p2, div_eq_mul_inv]; rw [hArA, hBrB]; ring
  | 1 =>
    convert ((hasFDerivAt_quot ((h0.const_mul φ.c).mul h1) hdA hA).sub
      (h1.const_mul φ.mu)).sub ((h1.const_mul φ.alpha).mul h2) using 1
    · funext x; rw [lvrmField_one]; rfl
    · ext v; simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.coe_mulVecLin, jacobianMatrix_mulVec,
        Matrix.cons_val_one, Matrix.cons_val_zero, lvrmLinearizationAt_c2, lvrmLinearizationAt_c1,
        lvrmLinearizationAt_c10, sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
        p0, p1, p2, div_eq_mul_inv]; rw [hArA]; ring
  | 2 =>
    convert ((hasFDerivAt_quot ((h0.const_mul φ.d).mul h2) hdB hB).sub
      (h2.const_mul φ.nu)).sub ((h2.const_mul φ.beta).mul h1) using 1
    · funext x; rw [lvrmField_two]; rfl
    · ext v; simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.coe_mulVecLin, jacobianMatrix_mulVec,
        Matrix.cons_val, lvrmLinearizationAt_d2, lvrmLinearizationAt_d6, lvrmLinearizationAt_d1,
        sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
        p0, p1, p2, div_eq_mul_inv]; rw [hBrB]; ring

/-- Exact Fréchet derivative of `lvrmField φ` at the origin equals `jacobianOrigin φ`. -/
theorem hasFDerivAt_lvrmField_zero (φ : LVRMCoefficients) :
    HasFDerivAt (lvrmField φ) (jacobianOrigin φ).mulVecLin.toContinuousLinearMap 0 := by
  have h0 := hasFDerivAt_lvrmField (zero_isEquilibrium φ).1
  rwa [jacobianMatrix_zero_eq_jacobianOrigin] at h0

/-- At any equilibrium `E` with `E 1 ≠ 0`, the `(1, 1)` entry `c_1` vanishes. -/
theorem lvrmLinearizationAt_c1_eq_zero {φ : LVRMCoefficients} {E : Fin 3 → ℝ}
    (hEq : lvrmField φ E = 0) (hE1 : E 1 ≠ 0) : (lvrmLinearizationAt φ E).c1 = 0 := by
  have hf1 : lvrmField φ E 1 = 0 := congrFun hEq 1; rw [lvrmField_one] at hf1
  exact (mul_eq_zero.mp (by rw [lvrmLinearizationAt_c1]; linear_combination hf1 :
    E 1 * (lvrmLinearizationAt φ E).c1 = 0)).resolve_left hE1

/-- At any equilibrium `E` with `E 2 ≠ 0`, the `(2, 2)` entry `d_1` vanishes. -/
theorem lvrmLinearizationAt_d1_eq_zero {φ : LVRMCoefficients} {E : Fin 3 → ℝ}
    (hEq : lvrmField φ E = 0) (hE2 : E 2 ≠ 0) : (lvrmLinearizationAt φ E).d1 = 0 := by
  have hf2 : lvrmField φ E 2 = 0 := congrFun hEq 2; rw [lvrmField_two] at hf2
  exact (mul_eq_zero.mp (by rw [lvrmLinearizationAt_d1]; linear_combination hf2 :
    E 2 * (lvrmLinearizationAt φ E).d1 = 0)).resolve_left hE2

end Papers.arxiv_2212_07630

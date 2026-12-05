module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, "Kupershmidt operators on
Hom-Malcev algebras and their deformation", arXiv:2205.03762 (v1),
https://arxiv.org/abs/2205.03762 (DOI: 10.1142/S0219887823500469). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Octonion.Basic
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import Papers.arxiv_2205_03762.HomPreMalcev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples of Non-Lie Malcev / Hom-Pre-Malcev Algebras and Section 3 Sharpness Counterexamples

Explicit finite-dimensional non-Lie Malcev, pre-Malcev, Hom-Malcev, and Hom-pre-Malcev algebras
from Section 3 of Harrathi, Mabrouk, Ncib, and Silvestrov (`arXiv:2205.03762v1`), canonical
bridges from `Mathlib`'s `LeftPreLieAlgebra`, `SagleMalcev4`, and `TauCeti.Octonion`, and sharpness
counterexamples for Section 3 hypotheses and errata, proved under standard Lean axioms.

## Main declarations

* **Left pre-Lie bridge (`HomPreMalcev`)**:
  `HomPreLieAlgebra.ofLeftPreLieAlgebra`, `HomPreLieAlgebra.ofLeftPreLieAlgebra_isMultiplicative`,
  `PreMalcevAlgebra.ofLeftPreLieAlgebra`.
* **Sagle's 4D non-Lie Malcev example (`Sagle4DExample`)**:
  `Sagle4D`, `sagleMalcev4ToSagle4DHom`, `equivSagleMalcev4`, `malcevJacobian_e₁_e₂_e₃`,
  `rotaBaxterOp`, `rotaBaxterOp_isRotaBaxter`, `untwistedPreMalcev`, `printedAlpha`,
  `printedAlpha_lie_e₂_e₃_ne`, `printedTwisted_not_homMalcev`, `morphismPosE4`, `morphismPosE2`,
  `twistedHomPreMalcevPosE4`, `twistedHomPreMalcevPosE2`, `symplecticForm4D`,
  `symplecticForm4D_isSymplecticForm`, `symplecticTwistedHomPreMalcev4D`.
* **Sagle's 5D non-Lie Malcev example (`Sagle5DExample`)**:
  `Sagle5D`, `malcevJacobian_e₁_e₄_e₅`, `rotaBaxterOp`, `rotaBaxterOp_isRotaBaxter`,
  `untwistedPreMalcev`, `twistMorphism`, `preMalcevTwistEnd`, `twistedHomPreMalcev`,
  `isRotaBaxter_twistBy_iff`, `twistMorphismNeg`, `isRotaBaxter_twistBy_neg`.
* **Section 3 sharpness counterexamples & octonion witness (`Section3Counterexamples`)**:
  `nonMultRotaBaxter_not_hpm`, `nonMultSymplectic_counterexample`,
  `nonMultAltBimodule_not_isRepresentation`, `diagramTopArrow_printed_not_hpm`,
  `octonionHomAlt`, `octonionHomAlt_not_associative`, `octonionRotaBaxterOp`,
  `octonionRotaBaxterOp_isRotaBaxter`, `octonionPreAlt`, `octonionPreAlt_nontrivial`.

## Source correspondence

* `main.tex` (`arXiv:2205.03762v1`), Section 3:
  `\label{ex:4dmalcev}`,
  `\label{Diagramme1}`.

## Formalization Notes

* In `\label{ex:4dmalcev}`, the printed map `\alpha(e_2) = -e_2 + b_3 e_3`, `\alpha(e_3) = -e_3`,
  `\alpha(e_4) = -e_4` satisfies `\alpha([e_2, e_3]) = -2 e_4 \neq 2 e_4 = [\alpha(e_2),
  \alpha(e_3)]`, failing both multiplicativity and the Hom-Malcev identity; setting `\alpha(e_4) =
  e_4` (`morphismPosE4`) or `\alpha(e_2) = e_2 + b_3 e_3` (`morphismPosE2`) repairs the morphism.
* In `\label{ex:5dmalcev}`, the printed `\alpha` is both a `MalcevHom` and an untwisted
  `PreMalcevAlgebra` endomorphism, yielding the displayed `5 × 5` Hom-pre-Malcev table via
  `PreMalcevAlgebra.twist`, while `\mathcal{R}` commutes with `\alpha` iff `a_4 = 0 \vee
  \lambda_2 = 0` (and unconditionally when `\alpha(e_5) = -(a_4 / a_5)\lambda_2 e_3 + e_5`).
-/

public section

namespace Papers.arxiv_2205_03762

/-! ### 1. Canonical `Mathlib` `LeftPreLieAlgebra` Bridge -/

namespace HomPreMalcev

namespace HomPreLieAlgebra

/-- Every `Mathlib` `LeftPreLieAlgebra R L` embeds canonically as an untwisted
`HomPreLieAlgebra R L` with `twist = LinearMap.id`. -/
def ofLeftPreLieAlgebra (R L : Type*) [CommRing R] [LeftPreLieRing L] [LeftPreLieAlgebra R L] :
    HomPreLieAlgebra R L where
  mul := LinearMap.mul R L
  twist := LinearMap.id
  hom_pre_lie x y z := by
    simp only [hplDefect_apply, HomAlgebra.homAssociator_apply, LinearMap.mul_apply',
      LinearMap.id_coe, id_eq]
    exact sub_eq_zero.mpr (LeftPreLieRing.assoc_symm x y z)
/-- Definitional unfolding of `HomPreLieAlgebra.ofLeftPreLieAlgebra`. -/
theorem ofLeftPreLieAlgebra_def (R L : Type*) [CommRing R] [LeftPreLieRing L]
    [LeftPreLieAlgebra R L] : (ofLeftPreLieAlgebra R L).toHomAlgebra =
      ⟨⟨LinearMap.id⟩, LinearMap.mul R L⟩ := by rfl
/-- Evaluation of multiplication in `HomPreLieAlgebra.ofLeftPreLieAlgebra`. -/
@[simp, grind =] theorem ofLeftPreLieAlgebra_mul_apply {R L : Type*} [CommRing R]
    [LeftPreLieRing L] [LeftPreLieAlgebra R L] (x y : L) :
    (ofLeftPreLieAlgebra R L).mul x y = x * y := by rfl
/-- Twisting map of `HomPreLieAlgebra.ofLeftPreLieAlgebra` is `LinearMap.id`. -/
@[simp, grind =] theorem ofLeftPreLieAlgebra_twist (R L : Type*) [CommRing R] [LeftPreLieRing L]
    [LeftPreLieAlgebra R L] : (ofLeftPreLieAlgebra R L).twist = LinearMap.id := by rfl
/-- The untwisted `HomPreLieAlgebra` induced by a `LeftPreLieAlgebra` is multiplicative. -/
theorem ofLeftPreLieAlgebra_isMultiplicative (R L : Type*) [CommRing R] [LeftPreLieRing L]
    [LeftPreLieAlgebra R L] : (ofLeftPreLieAlgebra R L).IsMultiplicative := by
  rw [isMultiplicative_iff]; intro x y; simp

end HomPreLieAlgebra

namespace PreMalcevAlgebra

/-- Every `Mathlib` `LeftPreLieAlgebra R L` induces a classical `PreMalcevAlgebra R L`. -/
def ofLeftPreLieAlgebra (R L : Type*) [CommRing R] [LeftPreLieRing L] [LeftPreLieAlgebra R L] :
    PreMalcevAlgebra R L :=
  ((HomPreLieAlgebra.ofLeftPreLieAlgebra R L).toHomPreMalcevAlgebra
    (HomPreLieAlgebra.ofLeftPreLieAlgebra_isMultiplicative R L)).toPreMalcevAlgebraOfTwistEqId
    ((HomPreLieAlgebra.toHomPreMalcevAlgebra_twist _ _).trans
      (HomPreLieAlgebra.ofLeftPreLieAlgebra_twist R L))
/-- Definitional unfolding of `PreMalcevAlgebra.ofLeftPreLieAlgebra`. -/
theorem ofLeftPreLieAlgebra_def (R L : Type*) [CommRing R] [LeftPreLieRing L]
    [LeftPreLieAlgebra R L] : ofLeftPreLieAlgebra R L =
      ((HomPreLieAlgebra.ofLeftPreLieAlgebra R L).toHomPreMalcevAlgebra
        (HomPreLieAlgebra.ofLeftPreLieAlgebra_isMultiplicative R L)).toPreMalcevAlgebraOfTwistEqId
        ((HomPreLieAlgebra.toHomPreMalcevAlgebra_twist _ _).trans
          (HomPreLieAlgebra.ofLeftPreLieAlgebra_twist R L)) := by rfl
/-- Evaluation of multiplication in `PreMalcevAlgebra.ofLeftPreLieAlgebra`. -/
@[simp, grind =] theorem ofLeftPreLieAlgebra_mul_apply {R L : Type*} [CommRing R]
    [LeftPreLieRing L] [LeftPreLieAlgebra R L] (x y : L) :
    (ofLeftPreLieAlgebra R L).mul x y = x * y := by simp [ofLeftPreLieAlgebra_def]

end PreMalcevAlgebra
end HomPreMalcev

/-! ### 2. Sagle's 4D Non-Lie Malcev Algebra -/

namespace Sagle4DExample

/-- Four-dimensional coordinate carrier for Sagle's non-Lie Malcev algebra. -/
@[ext] structure Sagle4D (R : Type*) where
  /-- First coordinate along `e₁`. -/
  x₁ : R
  /-- Second coordinate along `e₂`. -/
  x₂ : R
  /-- Third coordinate along `e₃`. -/
  x₃ : R
  /-- Fourth coordinate along `e₄`. -/
  x₄ : R

namespace Sagle4D
section SMul
variable {R S : Type*} [SMul S R]
/-- Coordinatewise scalar multiplication on `Sagle4D R`. -/
instance instSMul : SMul S (Sagle4D R) := ⟨fun s x ↦ ⟨s • x.1, s • x.2, s • x.3, s • x.4⟩⟩
@[simp] private lemma smul_coords (s : S) (x : Sagle4D R) :
    (s • x).x₁ = s • x.x₁ ∧ (s • x).x₂ = s • x.x₂ ∧
      (s • x).x₃ = s • x.x₃ ∧ (s • x).x₄ = s • x.x₄ := ⟨rfl, rfl, rfl, rfl⟩
end SMul

section ModuleAndMalcev
variable {R : Type*} [CommRing R]
/-- Zero vector in `Sagle4D R`. -/
instance instZero : Zero (Sagle4D R) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Coordinatewise addition on `Sagle4D R`. -/
instance instAdd : Add (Sagle4D R) := ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2, x.3 + y.3, x.4 + y.4⟩⟩
/-- Coordinatewise negation on `Sagle4D R`. -/
instance instNeg : Neg (Sagle4D R) := ⟨fun x ↦ ⟨-x.1, -x.2, -x.3, -x.4⟩⟩
/-- Coordinatewise subtraction on `Sagle4D R`. -/
instance instSub : Sub (Sagle4D R) := ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2, x.3 - y.3, x.4 - y.4⟩⟩

@[simp] private lemma zero_coords : (0 : Sagle4D R).x₁ = 0 ∧ (0 : Sagle4D R).x₂ = 0 ∧
    (0 : Sagle4D R).x₃ = 0 ∧ (0 : Sagle4D R).x₄ = 0 := ⟨rfl, rfl, rfl, rfl⟩
@[simp] private lemma add_coords (x y : Sagle4D R) : (x + y).x₁ = x.x₁ + y.x₁ ∧
    (x + y).x₂ = x.x₂ + y.x₂ ∧ (x + y).x₃ = x.x₃ + y.x₃ ∧ (x + y).x₄ = x.x₄ + y.x₄ :=
  ⟨rfl, rfl, rfl, rfl⟩
@[simp] private lemma neg_coords (x : Sagle4D R) : (-x).x₁ = -x.x₁ ∧ (-x).x₂ = -x.x₂ ∧
    (-x).x₃ = -x.x₃ ∧ (-x).x₄ = -x.x₄ := ⟨rfl, rfl, rfl, rfl⟩
@[simp] private lemma sub_coords (x y : Sagle4D R) : (x - y).x₁ = x.x₁ - y.x₁ ∧
    (x - y).x₂ = x.x₂ - y.x₂ ∧ (x - y).x₃ = x.x₃ - y.x₃ ∧ (x - y).x₄ = x.x₄ - y.x₄ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Additive commutative group structure on `Sagle4D R`. -/
instance instAddCommGroup : AddCommGroup (Sagle4D R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- `R`-module structure on `Sagle4D R`. -/
instance instModule : Module R (Sagle4D R) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- Sagle's 4D bracket `[e₁, e₂] = -e₂`, `[e₁, e₃] = -e₃`, `[e₁, e₄] = e₄`, `[e₂, e₃] = 2 e₄`. -/
instance instBracket : Bracket (Sagle4D R) (Sagle4D R) where
  bracket x y := ⟨0, -(x.x₁ * y.x₂ - x.x₂ * y.x₁), -(x.x₁ * y.x₃ - x.x₃ * y.x₁),
    (x.x₁ * y.x₄ - x.x₄ * y.x₁) + 2 * (x.x₂ * y.x₃ - x.x₃ * y.x₂)⟩

/-- Coordinate formulas for the Sagle 4D bracket. -/
@[simp] theorem lie_coords (x y : Sagle4D R) :
    ⁅x, y⁆.x₁ = 0 ∧ ⁅x, y⁆.x₂ = -(x.x₁ * y.x₂ - x.x₂ * y.x₁) ∧
      ⁅x, y⁆.x₃ = -(x.x₁ * y.x₃ - x.x₃ * y.x₁) ∧
      ⁅x, y⁆.x₄ = (x.x₁ * y.x₄ - x.x₄ * y.x₁) + 2 * (x.x₂ * y.x₃ - x.x₃ * y.x₂) :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Evaluation of the Sagle 4D bracket on coordinate vectors. -/
@[simp] theorem lie_mk (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : R) :
    ⁅(⟨x₁, x₂, x₃, x₄⟩ : Sagle4D R), (⟨y₁, y₂, y₃, y₄⟩ : Sagle4D R)⁆ =
      ⟨0, -(x₁ * y₂ - x₂ * y₁), -(x₁ * y₃ - x₃ * y₁),
        (x₁ * y₄ - x₄ * y₁) + 2 * (x₂ * y₃ - x₃ * y₂)⟩ := rfl

/-- `Sagle4D R` is a `MalcevRing` over any commutative ring `R`. -/
instance instMalcevRing : MalcevRing (Sagle4D R) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp <;> ring
  malcev_jacobi _ _ _ := by ext <;> simp [malcevJacobian_apply] <;> ring

/-- `Sagle4D R` is a `MalcevAlgebra` over any commutative ring `R`. -/
instance instMalcevAlgebra : MalcevAlgebra R (Sagle4D R) where
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

private lemma eq_sum_basis (x : Sagle4D R) :
    x = x.x₁ • ⟨1, 0, 0, 0⟩ + x.x₂ • ⟨0, 1, 0, 0⟩ + x.x₃ • ⟨0, 0, 1, 0⟩ + x.x₄ • ⟨0, 0, 0, 1⟩ := by
  ext <;> simp
end ModuleAndMalcev
end Sagle4D

section BasisAndNonLie
variable {R : Type*} [CommRing R]
/-- First basis vector `e₁ = (1, 0, 0, 0)` of `Sagle4D R`. -/
def e₁ : Sagle4D R := ⟨1, 0, 0, 0⟩
/-- Second basis vector `e₂ = (0, 1, 0, 0)` of `Sagle4D R`. -/
def e₂ : Sagle4D R := ⟨0, 1, 0, 0⟩
/-- Third basis vector `e₃ = (0, 0, 1, 0)` of `Sagle4D R`. -/
def e₃ : Sagle4D R := ⟨0, 0, 1, 0⟩
/-- Fourth basis vector `e₄ = (0, 0, 0, 1)` of `Sagle4D R`. -/
def e₄ : Sagle4D R := ⟨0, 0, 0, 1⟩
/-- Definitional coordinate form of `e₁`. -/
theorem e₁_def : (e₁ : Sagle4D R) = ⟨1, 0, 0, 0⟩ := by rfl
/-- Definitional coordinate form of `e₂`. -/
theorem e₂_def : (e₂ : Sagle4D R) = ⟨0, 1, 0, 0⟩ := by rfl
/-- Definitional coordinate form of `e₃`. -/
theorem e₃_def : (e₃ : Sagle4D R) = ⟨0, 0, 1, 0⟩ := by rfl
/-- Definitional coordinate form of `e₄`. -/
theorem e₄_def : (e₄ : Sagle4D R) = ⟨0, 0, 0, 1⟩ := by rfl

/-- Defining basis bracket relations of `Sagle4D R`. -/
theorem basis_brackets :
    ⁅(e₁ : Sagle4D R), (e₂ : Sagle4D R)⁆ = -e₂ ∧
      ⁅(e₁ : Sagle4D R), (e₃ : Sagle4D R)⁆ = -e₃ ∧
      ⁅(e₁ : Sagle4D R), (e₄ : Sagle4D R)⁆ = e₄ ∧
      ⁅(e₂ : Sagle4D R), (e₃ : Sagle4D R)⁆ = (2 : R) • e₄ ∧
      ⁅(e₂ : Sagle4D R), (e₄ : Sagle4D R)⁆ = 0 ∧
      ⁅(e₃ : Sagle4D R), (e₄ : Sagle4D R)⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def])

/-- Non-Lie Malcev Jacobian `J(e₁, e₂, e₃) = -6 • e₄` on `Sagle4D R`. -/
theorem malcevJacobian_e₁_e₂_e₃ :
    malcevJacobian (e₁ : Sagle4D R) (e₂ : Sagle4D R) (e₃ : Sagle4D R) = -(6 : R) • e₄ := by
  ext <;> simp [malcevJacobian_apply, e₁_def, e₂_def, e₃_def, e₄_def]; ring

/-- Whenever `(6 : R) ≠ 0`, `Sagle4D R` has nonzero Malcev Jacobian (hence is not a Lie algebra). -/
theorem malcevJacobian_e₁_e₂_e₃_ne_zero (h6 : (6 : R) ≠ 0) :
    malcevJacobian (e₁ : Sagle4D R) (e₂ : Sagle4D R) (e₃ : Sagle4D R) ≠ 0 := by
  rw [malcevJacobian_e₁_e₂_e₃]; intro h
  exact h6 (by simpa [e₄_def] using congrArg Sagle4D.x₄ h)
end BasisAndNonLie

section CanonicalBridge
variable (R : Type*) [CommRing R]

/-- Canonical `MalcevHom` embedding `_root_.HomBracketAlgebra.SagleMalcev4 R` into `Sagle4D R`
over any commutative ring `R`, mapping `(y₀, y₁, y₂, y₃) ↦ (-y₀, y₁, y₂, 2 y₃)`. -/
def sagleMalcev4ToSagle4DHom :
    MalcevHom R (_root_.HomBracketAlgebra.SagleMalcev4 R) (Sagle4D R) where
  toFun y := ⟨-y.coord 0, y.coord 1, y.coord 2, 2 * y.coord 3⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp; ring
  map_lie' _ _ := by ext <;> simp <;> ring
/-- Definitional evaluation formula for `sagleMalcev4ToSagle4DHom`. -/
theorem sagleMalcev4ToSagle4DHom_def (y : _root_.HomBracketAlgebra.SagleMalcev4 R) :
    sagleMalcev4ToSagle4DHom R y = ⟨-y.coord 0, y.coord 1, y.coord 2, 2 * y.coord 3⟩ := by rfl
/-- Evaluation formula for `sagleMalcev4ToSagle4DHom`. -/
@[simp, grind =] theorem sagleMalcev4ToSagle4DHom_apply
    (y : _root_.HomBracketAlgebra.SagleMalcev4 R) :
    sagleMalcev4ToSagle4DHom R y = ⟨-y.coord 0, y.coord 1, y.coord 2, 2 * y.coord 3⟩ := by rfl

/-- Canonical `MalcevEquiv` identifying `_root_.HomBracketAlgebra.SagleMalcev4 R` with `Sagle4D R`
whenever `(2 : R)` is invertible. -/
def equivSagleMalcev4 [Invertible (2 : R)] :
    MalcevEquiv R (_root_.HomBracketAlgebra.SagleMalcev4 R) (Sagle4D R) where
  toFun y := ⟨-y.coord 0, y.coord 1, y.coord 2, 2 * y.coord 3⟩
  invFun z := ⟨![-z.x₁, z.x₂, z.x₃, ⅟(2 : R) * z.x₄]⟩
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv z := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp; ring
  map_lie' _ _ := by ext <;> simp <;> ring
/-- Definitional evaluation formula for `equivSagleMalcev4`. -/
theorem equivSagleMalcev4_def [Invertible (2 : R)]
    (y : _root_.HomBracketAlgebra.SagleMalcev4 R) :
    equivSagleMalcev4 R y = ⟨-y.coord 0, y.coord 1, y.coord 2, 2 * y.coord 3⟩ := by rfl
/-- Evaluation formula for `equivSagleMalcev4`. -/
@[simp, grind =] theorem equivSagleMalcev4_apply [Invertible (2 : R)]
    (y : _root_.HomBracketAlgebra.SagleMalcev4 R) :
    equivSagleMalcev4 R y = ⟨-y.coord 0, y.coord 1, y.coord 2, 2 * y.coord 3⟩ := by rfl
/-- Inverse evaluation formula for `equivSagleMalcev4`. -/
@[simp, grind =] theorem equivSagleMalcev4_symm_apply [Invertible (2 : R)] (z : Sagle4D R) :
    (equivSagleMalcev4 R).symm z = ⟨![-z.x₁, z.x₂, z.x₃, ⅟(2 : R) * z.x₄]⟩ := by rfl
end CanonicalBridge

section FieldOperators
variable {K : Type*} [Field K]

/-- Two-parameter Rota–Baxter operator `ℛ(e₁) = e₁ + (a₄ / 2) e₄`, `ℛ(e₂) = l₁ e₃`,
`ℛ(e₃) = ℛ(e₄) = 0` on `Sagle4D K`. -/
def rotaBaxterOp (a₄ l₁ : K) : Module.End K (Sagle4D K) where
  toFun x := ⟨x.x₁, 0, l₁ * x.x₂, (a₄ / 2) * x.x₁⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
/-- Coordinate formula for `Sagle4DExample.rotaBaxterOp`. -/
theorem rotaBaxterOp_def (a₄ l₁ : K) (x : Sagle4D K) :
    rotaBaxterOp a₄ l₁ x = ⟨x.x₁, 0, l₁ * x.x₂, (a₄ / 2) * x.x₁⟩ := by rfl
/-- Evaluation of `rotaBaxterOp a₄ l₁` on coordinate vectors. -/
@[simp, grind =] theorem rotaBaxterOp_mk (a₄ l₁ x₁ x₂ x₃ x₄ : K) :
    rotaBaxterOp a₄ l₁ ⟨x₁, x₂, x₃, x₄⟩ = ⟨x₁, 0, l₁ * x₂, (a₄ / 2) * x₁⟩ := by rfl

/-- Action of `rotaBaxterOp a₄ l₁` on the basis `e₁, e₂, e₃, e₄`. -/
theorem rotaBaxterOp_basis (a₄ l₁ : K) :
    rotaBaxterOp a₄ l₁ e₁ = e₁ + (a₄ / 2) • e₄ ∧ rotaBaxterOp a₄ l₁ e₂ = l₁ • e₃ ∧
      rotaBaxterOp a₄ l₁ e₃ = 0 ∧ rotaBaxterOp a₄ l₁ e₄ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def])

/-- Verbatim printed linear map `α(e₁) = e₁ + a₄ e₄`, `α(e₂) = -e₂ + b₃ e₃`, `α(e₃) = -e₃`,
`α(e₄) = -e₄` on `Sagle4D K`. -/
def printedAlpha (a₄ b₃ : K) : Module.End K (Sagle4D K) where
  toFun x := ⟨x.x₁, -x.x₂, b₃ * x.x₂ - x.x₃, a₄ * x.x₁ - x.x₄⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
/-- Coordinate formula for `Sagle4DExample.printedAlpha`. -/
theorem printedAlpha_def (a₄ b₃ : K) (x : Sagle4D K) :
    printedAlpha a₄ b₃ x = ⟨x.x₁, -x.x₂, b₃ * x.x₂ - x.x₃, a₄ * x.x₁ - x.x₄⟩ := by rfl
/-- Evaluation of `printedAlpha a₄ b₃` on coordinate vectors. -/
@[simp, grind =] theorem printedAlpha_mk (a₄ b₃ x₁ x₂ x₃ x₄ : K) :
    printedAlpha a₄ b₃ ⟨x₁, x₂, x₃, x₄⟩ = ⟨x₁, -x₂, b₃ * x₂ - x₃, a₄ * x₁ - x₄⟩ := by rfl

/-- Action of `printedAlpha a₄ b₃` on the basis `e₁, e₂, e₃, e₄`. -/
theorem printedAlpha_basis (a₄ b₃ : K) :
    printedAlpha a₄ b₃ e₁ = e₁ + a₄ • e₄ ∧ printedAlpha a₄ b₃ e₂ = -e₂ + b₃ • e₃ ∧
      printedAlpha a₄ b₃ e₃ = -e₃ ∧ printedAlpha a₄ b₃ e₄ = -e₄ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def])

/-- Verbatim twisted Hom-algebra `(Sagle4D K, α ∘ [-, -], α)` using `printedAlpha a₄ b₃`. -/
def printedTwistedHomAlgebra (a₄ b₃ : K) : HomAlgebra K (Sagle4D K) where
  mul := (_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).bracket.compr₂
    (printedAlpha a₄ b₃)
  twist := printedAlpha a₄ b₃
/-- Definitional unfolding of `printedTwistedHomAlgebra`. -/
theorem printedTwistedHomAlgebra_def (a₄ b₃ : K) :
    printedTwistedHomAlgebra a₄ b₃ =
      ⟨⟨printedAlpha a₄ b₃⟩,
        (_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).bracket.compr₂
          (printedAlpha a₄ b₃)⟩ := by rfl
/-- Multiplication in `printedTwistedHomAlgebra` evaluates `printedAlpha ∘ ⁅·, ·⁆`. -/
@[simp, grind =] theorem printedTwistedHomAlgebra_mul_apply (a₄ b₃ : K) (x y : Sagle4D K) :
    (printedTwistedHomAlgebra a₄ b₃).mul x y = printedAlpha a₄ b₃ ⁅x, y⁆ := by rfl
/-- Twisting map of `printedTwistedHomAlgebra` is `printedAlpha a₄ b₃`. -/
@[simp, grind =] theorem printedTwistedHomAlgebra_twist (a₄ b₃ : K) :
    (printedTwistedHomAlgebra a₄ b₃).twist = printedAlpha a₄ b₃ := by rfl

/-- First repaired two-parameter Malcev endomorphism family on `Sagle4D K` (`α(e₄) = e₄`). -/
def morphismPosE4 (a₄ b₃ : K) : MalcevHom K (Sagle4D K) (Sagle4D K) where
  toFun x := ⟨x.x₁, -x.x₂, b₃ * x.x₂ - x.x₃, a₄ * x.x₁ + x.x₄⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  map_lie' _ _ := by ext <;> simp <;> ring
/-- Coordinate formula for `morphismPosE4`. -/
theorem morphismPosE4_def (a₄ b₃ : K) (x : Sagle4D K) :
    morphismPosE4 a₄ b₃ x = ⟨x.x₁, -x.x₂, b₃ * x.x₂ - x.x₃, a₄ * x.x₁ + x.x₄⟩ := by rfl
/-- Evaluation of `morphismPosE4` on coordinate vectors. -/
@[simp, grind =] theorem morphismPosE4_mk (a₄ b₃ x₁ x₂ x₃ x₄ : K) :
    morphismPosE4 a₄ b₃ ⟨x₁, x₂, x₃, x₄⟩ = ⟨x₁, -x₂, b₃ * x₂ - x₃, a₄ * x₁ + x₄⟩ := by rfl

/-- Second repaired two-parameter Malcev endomorphism family on `Sagle4D K`
(`α(e₂) = e₂ + b₃ e₃`, `α(e₄) = -e₄`). -/
def morphismPosE2 (a₄ b₃ : K) : MalcevHom K (Sagle4D K) (Sagle4D K) where
  toFun x := ⟨x.x₁, x.x₂, b₃ * x.x₂ - x.x₃, a₄ * x.x₁ - x.x₄⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  map_lie' _ _ := by ext <;> simp <;> ring
/-- Coordinate formula for `morphismPosE2`. -/
theorem morphismPosE2_def (a₄ b₃ : K) (x : Sagle4D K) :
    morphismPosE2 a₄ b₃ x = ⟨x.x₁, x.x₂, b₃ * x.x₂ - x.x₃, a₄ * x.x₁ - x.x₄⟩ := by rfl
/-- Evaluation of `morphismPosE2` on coordinate vectors. -/
@[simp, grind =] theorem morphismPosE2_mk (a₄ b₃ x₁ x₂ x₃ x₄ : K) :
    morphismPosE2 a₄ b₃ ⟨x₁, x₂, x₃, x₄⟩ = ⟨x₁, x₂, b₃ * x₂ - x₃, a₄ * x₁ - x₄⟩ := by rfl

/-- Nondegenerate symplectic 2-cocycle `ω(x, y) = (x₁ y₄ - x₄ y₁) - (x₂ y₃ - x₃ y₂)` on
`Sagle4D K`. -/
def symplecticForm4D : Sagle4D K →ₗ[K] Sagle4D K →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ (x.x₁ * y.x₄ - x.x₄ * y.x₁) - (x.x₂ * y.x₃ - x.x₃ * y.x₂))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
/-- Definitional formula for `symplecticForm4D`. -/
theorem symplecticForm4D_def (x y : Sagle4D K) :
    symplecticForm4D x y = (x.x₁ * y.x₄ - x.x₄ * y.x₁) - (x.x₂ * y.x₃ - x.x₃ * y.x₂) := by rfl
/-- Coordinate evaluation of `symplecticForm4D`. -/
@[simp, grind =] theorem symplecticForm4D_apply (x y : Sagle4D K) :
    symplecticForm4D x y = (x.x₁ * y.x₄ - x.x₄ * y.x₁) - (x.x₂ * y.x₃ - x.x₃ * y.x₂) := by rfl

/-- `twistBy (morphismPosE4 0 b₃)` is regular for all `b₃ : K`. -/
theorem twistBy_posE4_isRegular (b₃ : K) :
    HomMalcev.IsRegular
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K)) := by
  rw [HomMalcev.isRegular_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ ⟨x.x₁, -x.x₂, -b₃ * x.x₂ - x.x₃, x.x₄⟩,
    fun ⟨_, _, _, _⟩ ↦ by ext <;> simp, fun ⟨_, _, _, _⟩ ↦ by ext <;> simp⟩

/-- `symplecticForm4D` is a symplectic structure on `twistBy (morphismPosE4 0 b₃)`. -/
theorem symplecticForm4D_isSymplecticForm (b₃ : K) :
    HomMalcev.IsSymplecticForm
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K))
      symplecticForm4D := by
  rw [HomMalcev.isSymplecticForm_iff]
  refine ⟨fun x ↦ by simp; ring, ?_, fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by simp; ring,
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by simp; ring⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun ξ ↦ ⟨ξ e₄, -ξ e₃, ξ e₂, -ξ e₁⟩, fun x ↦ by ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def],
      fun ξ ↦ ?_⟩
  ext y; conv_rhs => rw [Sagle4D.eq_sum_basis y]
  simp only [map_add, map_smul, smul_eq_mul, symplecticForm4D_apply,
    ← e₁_def, ← e₂_def, ← e₃_def, ← e₄_def]; ring
end FieldOperators

section CharZeroResults
variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, `Sagle4D K` is genuinely non-Lie. -/
theorem malcevJacobian_ne_zero_charZero :
    malcevJacobian (e₁ : Sagle4D K) (e₂ : Sagle4D K) (e₃ : Sagle4D K) ≠ 0 :=
  malcevJacobian_e₁_e₂_e₃_ne_zero (by norm_num)

/-- `rotaBaxterOp a₄ l₁` is a Rota–Baxter operator of weight `0` on `Sagle4D K`. -/
theorem rotaBaxterOp_isRotaBaxter (a₄ l₁ : K) :
    HomMalcev.IsRotaBaxter (_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K))
      (rotaBaxterOp a₄ l₁) := by
  rw [HomMalcev.isRotaBaxter_iff]
  exact ⟨by ext ⟨_, _, _, _⟩ <;> simp,
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by ext <;> simp <;> ring⟩

/-- Untwisted `PreMalcevAlgebra K (Sagle4D K)` induced by `rotaBaxterOp a₄ l₁`. -/
noncomputable def untwistedPreMalcev (a₄ l₁ : K) : HomPreMalcev.PreMalcevAlgebra K (Sagle4D K) :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  (HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo
    (inferInstance : (_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).IsMultiplicative)
    (rotaBaxterOp_isRotaBaxter a₄ l₁)).toPreMalcevAlgebraOfTwistEqId
    (LinearMap.ext fun _ ↦ by simp)
/-- Definitional unfolding of `Sagle4DExample.untwistedPreMalcev`. -/
theorem untwistedPreMalcev_def (a₄ l₁ : K) :
    untwistedPreMalcev a₄ l₁ =
      let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      (HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo
        (inferInstance : (_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).IsMultiplicative)
        (rotaBaxterOp_isRotaBaxter a₄ l₁)).toPreMalcevAlgebraOfTwistEqId
        (LinearMap.ext fun _ ↦ by simp) := by rfl
/-- Evaluation of multiplication in `Sagle4DExample.untwistedPreMalcev`. -/
@[simp, grind =] theorem untwistedPreMalcev_mul_apply (a₄ l₁ : K) (x y : Sagle4D K) :
    (untwistedPreMalcev a₄ l₁).mul x y = ⁅rotaBaxterOp a₄ l₁ x, y⁆ := by
  simp [untwistedPreMalcev_def]

/-- Complete `4 × 4` multiplication table of `untwistedPreMalcev a₄ l₁`. -/
theorem untwistedPreMalcev_table (a₄ l₁ : K) :
    let m := (untwistedPreMalcev a₄ l₁).mul
    m e₁ e₁ = -(a₄ / 2) • e₄ ∧ m e₁ e₂ = -e₂ ∧ m e₁ e₃ = -e₃ ∧ m e₁ e₄ = e₄ ∧
      m e₂ e₁ = l₁ • e₃ ∧ m e₂ e₂ = -(2 * l₁) • e₄ ∧ m e₂ e₃ = 0 ∧ m e₂ e₄ = 0 ∧
      (∀ u : Sagle4D K, m e₃ u = 0) ∧ (∀ u : Sagle4D K, m e₄ u = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ⟨_, _, _, _⟩ ↦ ?_, fun ⟨_, _, _, _⟩ ↦ ?_⟩ <;>
    (ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def])

/-- For every `a₄, b₃ : K`, `printedAlpha a₄ b₃` fails `α([e₂, e₃]) = [α(e₂), α(e₃)]`. -/
theorem printedAlpha_lie_e₂_e₃_ne (a₄ b₃ : K) :
    printedAlpha a₄ b₃ ⁅(e₂ : Sagle4D K), (e₃ : Sagle4D K)⁆ = -(2 : K) • e₄ ∧
      ⁅printedAlpha a₄ b₃ e₂, printedAlpha a₄ b₃ e₃⁆ = (2 : K) • e₄ ∧
      printedAlpha a₄ b₃ ⁅(e₂ : Sagle4D K), (e₃ : Sagle4D K)⁆ ≠
        ⁅printedAlpha a₄ b₃ e₂, printedAlpha a₄ b₃ e₃⁆ := by
  refine ⟨by ext <;> simp [e₂_def, e₃_def, e₄_def], by ext <;> simp [e₂_def, e₃_def, e₄_def],
    fun h ↦ ?_⟩
  have h4 := congrArg Sagle4D.x₄ h; simp [e₂_def, e₃_def] at h4; norm_num at h4

/-- For every `a₄, b₃ : K`, `printedTwistedHomAlgebra a₄ b₃` fails both multiplicativity and the
Hom-Malcev identity at `(e₁, e₂, e₃)`. -/
theorem printedTwisted_not_homMalcev (a₄ b₃ : K) :
    let H := printedTwistedHomAlgebra a₄ b₃
    ¬ H.IsMultiplicative ∧
      HomAlgebra.homJacobian H.mul H.twist (H.twist e₁) (H.twist e₂) (H.mul e₁ e₃) ≠
        H.mul (HomAlgebra.homJacobian H.mul H.twist e₁ e₂ e₃) (H.twist (H.twist e₁)) := by
  refine ⟨fun hm ↦ ?_, fun hJ ↦ ?_⟩
  · have h4 := congrArg Sagle4D.x₄ (HomAlgebra.isMultiplicative_iff.mp hm e₂ e₃)
    simp [e₂_def, e₃_def] at h4; norm_num at h4
  · have h4 := congrArg Sagle4D.x₄ hJ
    simp [HomAlgebra.homJacobian_apply, e₁_def, e₂_def, e₃_def] at h4; norm_num at h4

/-- Both repaired families `morphismPosE4` and `morphismPosE2` are non-identity (`α(e₃) = -e₃`). -/
theorem repaired_morphisms_ne_id (a₄ b₃ : K) :
    (morphismPosE4 a₄ b₃).toLinearMap ≠ LinearMap.id ∧
      (morphismPosE2 a₄ b₃).toLinearMap ≠ LinearMap.id := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h3 := congrArg Sagle4D.x₃ (LinearMap.congr_fun h1 e₃); simp [e₃_def] at h3; norm_num at h3
  · have h3 := congrArg Sagle4D.x₃ (LinearMap.congr_fun h2 e₃); simp [e₃_def] at h3; norm_num at h3

/-- `rotaBaxterOp 0 l₁` lifts to `twistBy (morphismPosE4 0 b₃)` for all `l₁, b₃`. -/
theorem rotaBaxterOp_isRotaBaxter_posE4 (l₁ b₃ : K) :
    HomMalcev.IsRotaBaxter
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K))
      (rotaBaxterOp 0 l₁) := by
  rw [HomMalcev.isRotaBaxter_twistBy_iff_commute (morphismPosE4 0 b₃)
    (rotaBaxterOp_isRotaBaxter 0 l₁)]
  ext ⟨_, _, _, _⟩ <;> simp

/-- `rotaBaxterOp a₄ 0` lifts to `twistBy (morphismPosE2 a₄ b₃)` for all `a₄, b₃`. -/
theorem rotaBaxterOp_isRotaBaxter_posE2 (a₄ b₃ : K) :
    HomMalcev.IsRotaBaxter
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE2 a₄ b₃ : Sagle4D K →ₗ[K] Sagle4D K))
      (rotaBaxterOp a₄ 0) := by
  rw [HomMalcev.isRotaBaxter_twistBy_iff_commute (morphismPosE2 a₄ b₃)
    (rotaBaxterOp_isRotaBaxter a₄ 0)]
  ext ⟨_, _, _, _⟩ <;> simp; ring

/-- Repaired multiplicative Hom-pre-Malcev algebra on `Sagle4D K` along `morphismPosE4 0 b₃`. -/
noncomputable def twistedHomPreMalcevPosE4 (l₁ b₃ : K) :
    HomPreMalcev.HomPreMalcevAlgebra K (Sagle4D K) :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo
    (inferInstance :
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K)).IsMultiplicative)
    (rotaBaxterOp_isRotaBaxter_posE4 l₁ b₃)
/-- Definitional unfolding of `twistedHomPreMalcevPosE4`. -/
theorem twistedHomPreMalcevPosE4_def (l₁ b₃ : K) :
    twistedHomPreMalcevPosE4 l₁ b₃ =
      let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo
        (inferInstance :
          ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
            (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K)).IsMultiplicative)
        (rotaBaxterOp_isRotaBaxter_posE4 l₁ b₃) := by rfl
/-- Multiplication formula for `twistedHomPreMalcevPosE4`. -/
@[simp, grind =] theorem twistedHomPreMalcevPosE4_mul_apply (l₁ b₃ : K) (x y : Sagle4D K) :
    (twistedHomPreMalcevPosE4 l₁ b₃).mul x y = morphismPosE4 0 b₃ ⁅rotaBaxterOp 0 l₁ x, y⁆ := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero; simp [twistedHomPreMalcevPosE4_def]

/-- Repaired multiplicative Hom-pre-Malcev algebra on `Sagle4D K` along `morphismPosE2 a₄ b₃`. -/
noncomputable def twistedHomPreMalcevPosE2 (a₄ b₃ : K) :
    HomPreMalcev.HomPreMalcevAlgebra K (Sagle4D K) :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo
    (inferInstance :
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE2 a₄ b₃ : Sagle4D K →ₗ[K] Sagle4D K)).IsMultiplicative)
    (rotaBaxterOp_isRotaBaxter_posE2 a₄ b₃)
/-- Definitional unfolding of `twistedHomPreMalcevPosE2`. -/
theorem twistedHomPreMalcevPosE2_def (a₄ b₃ : K) :
    twistedHomPreMalcevPosE2 a₄ b₃ =
      let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo
        (inferInstance :
          ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
            (morphismPosE2 a₄ b₃ : Sagle4D K →ₗ[K] Sagle4D K)).IsMultiplicative)
        (rotaBaxterOp_isRotaBaxter_posE2 a₄ b₃) := by rfl
/-- Multiplication formula for `twistedHomPreMalcevPosE2`. -/
@[simp, grind =] theorem twistedHomPreMalcevPosE2_mul_apply (a₄ b₃ : K) (x y : Sagle4D K) :
    (twistedHomPreMalcevPosE2 a₄ b₃).mul x y = morphismPosE2 a₄ b₃ ⁅rotaBaxterOp a₄ 0 x, y⁆ := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero; simp [twistedHomPreMalcevPosE2_def]

/-- Both repaired families yield multiplicative Hom-pre-Malcev algebras on non-Lie Hom-Malcev
algebras (`homJacobiator e₁ e₂ e₃ ≠ 0`). -/
theorem twistedHomPreMalcev_repaired_properties (a₄ l₁ b₃ : K) :
    (twistedHomPreMalcevPosE4 l₁ b₃).IsMultiplicative ∧
      (twistedHomPreMalcevPosE2 a₄ b₃).IsMultiplicative ∧
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K)).IsHomMalcev ∧
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K)).homJacobiator e₁ e₂ e₃ ≠ 0 ∧
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE2 a₄ b₃ : Sagle4D K →ₗ[K] Sagle4D K)).IsHomMalcev ∧
      ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
        (morphismPosE2 a₄ b₃ : Sagle4D K →ₗ[K] Sagle4D K)).homJacobiator e₁ e₂ e₃ ≠ 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo_isMultiplicative _ _,
    HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo_isMultiplicative _ _,
    inferInstance, fun h1 ↦ ?_, inferInstance, fun h2 ↦ ?_⟩
  · have h4 := congrArg Sagle4D.x₄ h1
    simp [_root_.HomBracketAlgebra.homJacobiator_def, e₁_def, e₂_def, e₃_def] at h4
    norm_num at h4
  · have h4 := congrArg Sagle4D.x₄ h2
    simp [_root_.HomBracketAlgebra.homJacobiator_def, e₁_def, e₂_def, e₃_def] at h4
    norm_num at h4

/-- Compatible multiplicative Hom-pre-Malcev algebra on `Sagle4D K` induced by `symplecticForm4D` on
the regular non-Lie twisted Hom-Malcev algebra. -/
noncomputable def symplecticTwistedHomPreMalcev4D (b₃ : K) :
    HomPreMalcev.HomPreMalcevAlgebra K (Sagle4D K) :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  HomPreMalcev.symplecticHomPreMalcevOfInvertibleTwo (twistBy_posE4_isRegular b₃)
    (symplecticForm4D_isSymplecticForm b₃) inferInstance
/-- Definitional unfolding of `symplecticTwistedHomPreMalcev4D`. -/
theorem symplecticTwistedHomPreMalcev4D_def (b₃ : K) :
    symplecticTwistedHomPreMalcev4D b₃ =
      let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      HomPreMalcev.symplecticHomPreMalcevOfInvertibleTwo (twistBy_posE4_isRegular b₃)
        (symplecticForm4D_isSymplecticForm b₃) inferInstance := by rfl
/-- Twisting map of `symplecticTwistedHomPreMalcev4D`. -/
@[simp, grind =] theorem symplecticTwistedHomPreMalcev4D_twist (b₃ : K) :
    (symplecticTwistedHomPreMalcev4D b₃).twist = (morphismPosE4 0 b₃).toLinearMap := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  simp [symplecticTwistedHomPreMalcev4D_def]; rfl

/-- Joint non-vacuity witness for `symplecticHomPreMalcevOfInvertibleTwo` on a 4D regular,
multiplicative, non-Lie Hom-Malcev algebra with `twist ≠ id`. -/
theorem symplecticTwistedHomPreMalcev4D_nonvacuous (b₃ : K) :
    let A := (_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle4D K)).twistBy
      (morphismPosE4 (0 : K) b₃ : Sagle4D K →ₗ[K] Sagle4D K)
    let P := symplecticTwistedHomPreMalcev4D b₃
    A.IsHomMalcev ∧ HomMalcev.IsRegular A ∧ A.IsMultiplicative ∧
      A.twist ≠ LinearMap.id ∧ A.homJacobiator e₁ e₂ e₃ ≠ 0 ∧
      HomMalcev.IsSymplecticForm A symplecticForm4D ∧
      P.IsMultiplicative ∧ HomPreMalcev.IsCompatible P A := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨inferInstance, twistBy_posE4_isRegular b₃, inferInstance,
    (repaired_morphisms_ne_id 0 b₃).1,
    (twistedHomPreMalcev_repaired_properties 0 0 b₃).2.2.2.1,
    symplecticForm4D_isSymplecticForm b₃,
    (HomPreMalcev.symplecticHomPreMalcevOfInvertibleTwo_isMultiplicative_and_isCompatible
      _ _ _).1,
    (HomPreMalcev.symplecticHomPreMalcevOfInvertibleTwo_isMultiplicative_and_isCompatible
      _ _ _).2⟩
end CharZeroResults
end Sagle4DExample

/-! ### 3. Sagle's 5D Non-Lie Malcev Algebra -/

namespace Sagle5DExample

/-- Five-dimensional coordinate carrier for Sagle's non-Lie Malcev algebra. -/
@[ext] structure Sagle5D (R : Type*) where
  /-- First coordinate along `e₁`. -/
  x₁ : R
  /-- Second coordinate along `e₂`. -/
  x₂ : R
  /-- Third coordinate along `e₃`. -/
  x₃ : R
  /-- Fourth coordinate along `e₄`. -/
  x₄ : R
  /-- Fifth coordinate along `e₅`. -/
  x₅ : R

namespace Sagle5D
section SMul
variable {R S : Type*} [SMul S R]
/-- Coordinatewise scalar multiplication on `Sagle5D R`. -/
instance instSMul : SMul S (Sagle5D R) :=
  ⟨fun s x ↦ ⟨s • x.1, s • x.2, s • x.3, s • x.4, s • x.5⟩⟩
@[simp] private lemma smul_coords (s : S) (x : Sagle5D R) :
    (s • x).x₁ = s • x.x₁ ∧ (s • x).x₂ = s • x.x₂ ∧ (s • x).x₃ = s • x.x₃ ∧
      (s • x).x₄ = s • x.x₄ ∧ (s • x).x₅ = s • x.x₅ := ⟨rfl, rfl, rfl, rfl, rfl⟩
end SMul

section ModuleAndMalcev
variable {R : Type*} [CommRing R]
/-- Zero vector in `Sagle5D R`. -/
instance instZero : Zero (Sagle5D R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Coordinatewise addition on `Sagle5D R`. -/
instance instAdd : Add (Sagle5D R) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2, x.3 + y.3, x.4 + y.4, x.5 + y.5⟩⟩
/-- Coordinatewise negation on `Sagle5D R`. -/
instance instNeg : Neg (Sagle5D R) := ⟨fun x ↦ ⟨-x.1, -x.2, -x.3, -x.4, -x.5⟩⟩
/-- Coordinatewise subtraction on `Sagle5D R`. -/
instance instSub : Sub (Sagle5D R) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2, x.3 - y.3, x.4 - y.4, x.5 - y.5⟩⟩

@[simp] private lemma zero_coords : (0 : Sagle5D R).x₁ = 0 ∧ (0 : Sagle5D R).x₂ = 0 ∧
    (0 : Sagle5D R).x₃ = 0 ∧ (0 : Sagle5D R).x₄ = 0 ∧ (0 : Sagle5D R).x₅ = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] private lemma add_coords (x y : Sagle5D R) : (x + y).x₁ = x.x₁ + y.x₁ ∧
    (x + y).x₂ = x.x₂ + y.x₂ ∧ (x + y).x₃ = x.x₃ + y.x₃ ∧ (x + y).x₄ = x.x₄ + y.x₄ ∧
    (x + y).x₅ = x.x₅ + y.x₅ := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] private lemma neg_coords (x : Sagle5D R) : (-x).x₁ = -x.x₁ ∧ (-x).x₂ = -x.x₂ ∧
    (-x).x₃ = -x.x₃ ∧ (-x).x₄ = -x.x₄ ∧ (-x).x₅ = -x.x₅ := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[simp] private lemma sub_coords (x y : Sagle5D R) : (x - y).x₁ = x.x₁ - y.x₁ ∧
    (x - y).x₂ = x.x₂ - y.x₂ ∧ (x - y).x₃ = x.x₃ - y.x₃ ∧ (x - y).x₄ = x.x₄ - y.x₄ ∧
    (x - y).x₅ = x.x₅ - y.x₅ := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Additive commutative group structure on `Sagle5D R`. -/
instance instAddCommGroup : AddCommGroup (Sagle5D R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- `R`-module structure on `Sagle5D R`. -/
instance instModule : Module R (Sagle5D R) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- Sagle's 5D bracket `[e₁, e₄] = e₂`, `[e₂, e₅] = e₃`. -/
instance instBracket : Bracket (Sagle5D R) (Sagle5D R) where
  bracket x y := ⟨0, x.x₁ * y.x₄ - x.x₄ * y.x₁, x.x₂ * y.x₅ - x.x₅ * y.x₂, 0, 0⟩

/-- Coordinate formulas for the Sagle 5D bracket. -/
@[simp] theorem lie_coords (x y : Sagle5D R) :
    ⁅x, y⁆.x₁ = 0 ∧ ⁅x, y⁆.x₂ = x.x₁ * y.x₄ - x.x₄ * y.x₁ ∧
      ⁅x, y⁆.x₃ = x.x₂ * y.x₅ - x.x₅ * y.x₂ ∧ ⁅x, y⁆.x₄ = 0 ∧ ⁅x, y⁆.x₅ = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Evaluation of the Sagle 5D bracket on coordinate vectors. -/
@[simp] theorem lie_mk (x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : R) :
    ⁅(⟨x₁, x₂, x₃, x₄, x₅⟩ : Sagle5D R), (⟨y₁, y₂, y₃, y₄, y₅⟩ : Sagle5D R)⁆ =
      ⟨0, x₁ * y₄ - x₄ * y₁, x₂ * y₅ - x₅ * y₂, 0, 0⟩ := rfl

/-- `Sagle5D R` is a `MalcevRing` over any commutative ring `R`. -/
instance instMalcevRing : MalcevRing (Sagle5D R) where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp <;> ring
  malcev_jacobi _ _ _ := by ext <;> simp [malcevJacobian_apply]

/-- `Sagle5D R` is a `MalcevAlgebra` over any commutative ring `R`. -/
instance instMalcevAlgebra : MalcevAlgebra R (Sagle5D R) where
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring
end ModuleAndMalcev
end Sagle5D

section BasisAndNonLie
variable {R : Type*} [CommRing R]
/-- First basis vector `e₁` of `Sagle5D R`. -/
def e₁ : Sagle5D R := ⟨1, 0, 0, 0, 0⟩
/-- Second basis vector `e₂` of `Sagle5D R`. -/
def e₂ : Sagle5D R := ⟨0, 1, 0, 0, 0⟩
/-- Third basis vector `e₃` of `Sagle5D R`. -/
def e₃ : Sagle5D R := ⟨0, 0, 1, 0, 0⟩
/-- Fourth basis vector `e₄` of `Sagle5D R`. -/
def e₄ : Sagle5D R := ⟨0, 0, 0, 1, 0⟩
/-- Fifth basis vector `e₅` of `Sagle5D R`. -/
def e₅ : Sagle5D R := ⟨0, 0, 0, 0, 1⟩
/-- Definitional coordinate form of `e₁`. -/
theorem e₁_def : (e₁ : Sagle5D R) = ⟨1, 0, 0, 0, 0⟩ := by rfl
/-- Definitional coordinate form of `e₂`. -/
theorem e₂_def : (e₂ : Sagle5D R) = ⟨0, 1, 0, 0, 0⟩ := by rfl
/-- Definitional coordinate form of `e₃`. -/
theorem e₃_def : (e₃ : Sagle5D R) = ⟨0, 0, 1, 0, 0⟩ := by rfl
/-- Definitional coordinate form of `e₄`. -/
theorem e₄_def : (e₄ : Sagle5D R) = ⟨0, 0, 0, 1, 0⟩ := by rfl
/-- Definitional coordinate form of `e₅`. -/
theorem e₅_def : (e₅ : Sagle5D R) = ⟨0, 0, 0, 0, 1⟩ := by rfl

/-- Defining basis bracket relations of `Sagle5D R`. -/
theorem basis_brackets :
    ⁅(e₁ : Sagle5D R), (e₄ : Sagle5D R)⁆ = e₂ ∧
      ⁅(e₂ : Sagle5D R), (e₅ : Sagle5D R)⁆ = e₃ ∧
      ⁅(e₁ : Sagle5D R), (e₂ : Sagle5D R)⁆ = 0 ∧
      ⁅(e₁ : Sagle5D R), (e₅ : Sagle5D R)⁆ = 0 ∧
      ⁅(e₄ : Sagle5D R), (e₅ : Sagle5D R)⁆ = 0 ∧
      ∀ x : Sagle5D R, ⁅x, (e₃ : Sagle5D R)⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x ↦ ?_⟩ <;>
    (ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def, e₅_def])

/-- Non-Lie Malcev Jacobian `J(e₁, e₄, e₅) = e₃` on `Sagle5D R`. -/
theorem malcevJacobian_e₁_e₄_e₅ :
    malcevJacobian (e₁ : Sagle5D R) (e₄ : Sagle5D R) (e₅ : Sagle5D R) = e₃ := by
  ext <;> simp [malcevJacobian_apply, e₁_def, e₃_def, e₄_def, e₅_def]

/-- Over any nontrivial commutative ring `R`, `Sagle5D R` is genuinely non-Lie. -/
theorem malcevJacobian_ne_zero [Nontrivial R] :
    malcevJacobian (e₁ : Sagle5D R) (e₄ : Sagle5D R) (e₅ : Sagle5D R) ≠ 0 := by
  rw [malcevJacobian_e₁_e₄_e₅]; intro h; exact one_ne_zero (congrArg Sagle5D.x₃ h)

/-- Every 3-fold bracket vanishes in `Sagle5D R`, so `ofMalcevAlgebra R (Sagle5D R)` satisfies
`SatisfiesSagleHom` over any commutative ring `R`. -/
theorem ofMalcevAlgebra_satisfiesSagleHom :
    HomMalcev.SatisfiesSagleHom (_root_.HomBracketAlgebra.ofMalcevAlgebra R (Sagle5D R)) := by
  rw [HomMalcev.satisfiesSagleHom_iff]; intro x y z t; ext <;> simp
end BasisAndNonLie

section FieldExamples
variable {K : Type*} [Field K]

/-- Three-parameter Rota–Baxter operator `ℛ(e₁) = e₁ + a₄ e₄ + a₅ e₅`, `ℛ(e₂) = b e₃`,
`ℛ(e₄) = -(b / a₅) e₂`, `ℛ(e₃) = ℛ(e₅) = 0` on `Sagle5D K`. -/
def rotaBaxterOp (a₄ a₅ b : K) : Module.End K (Sagle5D K) where
  toFun x := ⟨x.x₁, -(b / a₅) * x.x₄, b * x.x₂, a₄ * x.x₁, a₅ * x.x₁⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
/-- Coordinate formula for `Sagle5DExample.rotaBaxterOp`. -/
theorem rotaBaxterOp_def (a₄ a₅ b : K) (x : Sagle5D K) :
    rotaBaxterOp a₄ a₅ b x = ⟨x.x₁, -(b / a₅) * x.x₄, b * x.x₂, a₄ * x.x₁, a₅ * x.x₁⟩ := by rfl
/-- Evaluation of `Sagle5DExample.rotaBaxterOp` on coordinate vectors. -/
@[simp, grind =] theorem rotaBaxterOp_mk (a₄ a₅ b x₁ x₂ x₃ x₄ x₅ : K) :
    rotaBaxterOp a₄ a₅ b ⟨x₁, x₂, x₃, x₄, x₅⟩ =
      ⟨x₁, -(b / a₅) * x₄, b * x₂, a₄ * x₁, a₅ * x₁⟩ := by rfl

/-- Action of `rotaBaxterOp a₄ a₅ b` on `e₁, e₂, e₃, e₄, e₅`. -/
theorem rotaBaxterOp_basis (a₄ a₅ b : K) (_ha₅ : a₅ ≠ 0) :
    rotaBaxterOp a₄ a₅ b e₁ = e₁ + a₄ • e₄ + a₅ • e₅ ∧ rotaBaxterOp a₄ a₅ b e₂ = b • e₃ ∧
      rotaBaxterOp a₄ a₅ b e₃ = 0 ∧ rotaBaxterOp a₄ a₅ b e₄ = -(b / a₅) • e₂ ∧
      rotaBaxterOp a₄ a₅ b e₅ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def, e₅_def])

/-- Whenever `a₅ ≠ 0`, `rotaBaxterOp a₄ a₅ b` is a Rota–Baxter operator of weight `0`. -/
theorem rotaBaxterOp_isRotaBaxter (a₄ a₅ b : K) (ha₅ : a₅ ≠ 0) :
    HomMalcev.IsRotaBaxter (_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle5D K))
      (rotaBaxterOp a₄ a₅ b) := by
  rw [HomMalcev.isRotaBaxter_iff]
  refine ⟨by ext ⟨_, _, _, _, _⟩ <;> simp, fun ⟨x₁, x₂, x₃, x₄, x₅⟩ ⟨y₁, y₂, y₃, y₄, y₅⟩ ↦ ?_⟩
  ext
  · simp
  · simp; ring
  · simp only [rotaBaxterOp_mk, neg_mul, _root_.HomBracketAlgebra.ofMalcevAlgebra_bracket,
      Sagle5D.lie_mk, mul_neg, sub_neg_eq_add, map_add, mul_zero, Sagle5D.add_coords]
    rw [show -(b / a₅ * x₄ * (a₅ * y₁)) + a₅ * x₁ * (b / a₅ * y₄) =
        (b / a₅ * a₅) * (x₁ * y₄ - x₄ * y₁) by ring, div_mul_cancel₀ b ha₅]; ring
  · simp
  · simp

/-- Untwisted `PreMalcevAlgebra K (Sagle5D K)` induced by `rotaBaxterOp a₄ a₅ b` (`a₅ ≠ 0`). -/
def untwistedPreMalcev (a₄ a₅ b : K) (ha₅ : a₅ ≠ 0) : HomPreMalcev.PreMalcevAlgebra K (Sagle5D K) :=
  (HomPreMalcev.rotaBaxterHomPreMalcevOfSagleHom ofMalcevAlgebra_satisfiesSagleHom
    inferInstance (rotaBaxterOp_isRotaBaxter a₄ a₅ b ha₅)).toPreMalcevAlgebraOfTwistEqId
    (LinearMap.ext fun _ ↦ by simp)
/-- Definitional unfolding of `Sagle5DExample.untwistedPreMalcev`. -/
theorem untwistedPreMalcev_def (a₄ a₅ b : K) (ha₅ : a₅ ≠ 0) :
    untwistedPreMalcev a₄ a₅ b ha₅ =
      (HomPreMalcev.rotaBaxterHomPreMalcevOfSagleHom ofMalcevAlgebra_satisfiesSagleHom
        inferInstance (rotaBaxterOp_isRotaBaxter a₄ a₅ b ha₅)).toPreMalcevAlgebraOfTwistEqId
        (LinearMap.ext fun _ ↦ by simp) := by rfl
/-- Evaluation of multiplication in `Sagle5DExample.untwistedPreMalcev`. -/
@[simp, grind =] theorem untwistedPreMalcev_mul_apply (a₄ a₅ b : K) (ha₅ : a₅ ≠ 0)
    (x y : Sagle5D K) :
    (untwistedPreMalcev a₄ a₅ b ha₅).mul x y = ⁅rotaBaxterOp a₄ a₅ b x, y⁆ := by
  simp [untwistedPreMalcev_def]

/-- Complete `5 × 5` multiplication table of `untwistedPreMalcev a₄ a₅ b ha₅`. -/
theorem untwistedPreMalcev_table (a₄ a₅ b : K) (ha₅ : a₅ ≠ 0) :
    let m := (untwistedPreMalcev a₄ a₅ b ha₅).mul
    m e₁ e₁ = -a₄ • e₂ ∧ m e₁ e₂ = -a₅ • e₃ ∧ m e₁ e₃ = 0 ∧ m e₁ e₄ = e₂ ∧ m e₁ e₅ = 0 ∧
      (∀ u : Sagle5D K, m e₂ u = 0) ∧ (∀ u : Sagle5D K, m e₃ u = 0) ∧
      m e₄ e₁ = 0 ∧ m e₄ e₂ = 0 ∧ m e₄ e₃ = 0 ∧ m e₄ e₄ = 0 ∧ m e₄ e₅ = -(b / a₅) • e₃ ∧
      (∀ u : Sagle5D K, m e₅ u = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun ⟨_, _, _, _, _⟩ ↦ ?_, fun ⟨_, _, _, _, _⟩ ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, fun ⟨_, _, _, _, _⟩ ↦ ?_⟩ <;>
    (ext <;> simp [e₁_def, e₂_def, e₃_def, e₄_def, e₅_def])

/-- Twisting Malcev endomorphism `α(e₄) = l₂ e₃ + e₄`, `α(e₅) = (a₄ / a₅) l₂ e₃ + e₅`. -/
def twistMorphism (a₄ a₅ l₂ : K) : MalcevHom K (Sagle5D K) (Sagle5D K) where
  toFun x := ⟨x.x₁, x.x₂, x.x₃ + l₂ * x.x₄ + (a₄ / a₅) * l₂ * x.x₅, x.x₄, x.x₅⟩
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring
  map_lie' _ _ := by ext <;> simp
/-- Coordinate formula for `twistMorphism`. -/
theorem twistMorphism_def (a₄ a₅ l₂ : K) (x : Sagle5D K) :
    twistMorphism a₄ a₅ l₂ x =
      ⟨x.x₁, x.x₂, x.x₃ + l₂ * x.x₄ + (a₄ / a₅) * l₂ * x.x₅, x.x₄, x.x₅⟩ := by rfl
/-- Evaluation of `twistMorphism` on coordinate vectors. -/
@[simp, grind =] theorem twistMorphism_mk (a₄ a₅ l₂ x₁ x₂ x₃ x₄ x₅ : K) :
    twistMorphism a₄ a₅ l₂ ⟨x₁, x₂, x₃, x₄, x₅⟩ =
      ⟨x₁, x₂, x₃ + l₂ * x₄ + (a₄ / a₅) * l₂ * x₅, x₄, x₅⟩ := by rfl

/-- Whenever `l₂ ≠ 0`, `twistMorphism a₄ a₅ l₂` is non-identity (`α(e₄) = l₂ e₃ + e₄ ≠ e₄`). -/
theorem twistMorphism_ne_id (a₄ a₅ : K) {l₂ : K} (hl₂ : l₂ ≠ 0) :
    (twistMorphism a₄ a₅ l₂).toLinearMap ≠ LinearMap.id := by
  intro h; have h3 := congrArg Sagle5D.x₃ (LinearMap.congr_fun h e₄)
  exact hl₂ (by simpa [e₄_def] using h3)

/-- `twistMorphism a₄ a₅ l₂` is also an endomorphism of `untwistedPreMalcev a₄ a₅ b ha₅`. -/
def preMalcevTwistEnd (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) :
    HomPreMalcev.HomPreMalcevHom
      (untwistedPreMalcev a₄ a₅ b ha₅).toHomPreMalcevAlgebra
      (untwistedPreMalcev a₄ a₅ b ha₅).toHomPreMalcevAlgebra where
  toLinearMap := (twistMorphism a₄ a₅ l₂).toLinearMap
  map_mul' := fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ↦ by ext <;> simp
  map_twist' _ := rfl
/-- Definitional underlying map of `preMalcevTwistEnd`. -/
theorem preMalcevTwistEnd_def (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) :
    (preMalcevTwistEnd a₄ a₅ b l₂ ha₅).toLinearMap =
      (twistMorphism a₄ a₅ l₂).toLinearMap := by rfl
/-- Evaluation of `preMalcevTwistEnd`. -/
@[simp, grind =] theorem preMalcevTwistEnd_apply (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) (x : Sagle5D K) :
    preMalcevTwistEnd a₄ a₅ b l₂ ha₅ x = twistMorphism a₄ a₅ l₂ x := by rfl

/-- Multiplicative Hom-pre-Malcev algebra `(Sagle5D K, ·_α, α)` obtained via
`PreMalcevAlgebra.twist`. -/
def twistedHomPreMalcev (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) :
    HomPreMalcev.HomPreMalcevAlgebra K (Sagle5D K) :=
  (untwistedPreMalcev a₄ a₅ b ha₅).twist (preMalcevTwistEnd a₄ a₅ b l₂ ha₅)
/-- Definitional unfolding of `twistedHomPreMalcev`. -/
theorem twistedHomPreMalcev_def (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) :
    twistedHomPreMalcev a₄ a₅ b l₂ ha₅ =
      (untwistedPreMalcev a₄ a₅ b ha₅).twist (preMalcevTwistEnd a₄ a₅ b l₂ ha₅) := by rfl
/-- Multiplication in `twistedHomPreMalcev` equals `α ⁅ℛ x, y⁆ = ⁅ℛ x, y⁆`. -/
@[simp, grind =] theorem twistedHomPreMalcev_mul_apply (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0)
    (x y : Sagle5D K) :
    (twistedHomPreMalcev a₄ a₅ b l₂ ha₅).mul x y = ⁅rotaBaxterOp a₄ a₅ b x, y⁆ := by
  rcases x with ⟨_, _, _, _, _⟩; rcases y with ⟨_, _, _, _, _⟩
  ext <;> simp [twistedHomPreMalcev_def]

/-- Multiplicativity and `5 × 5` table agreement of `twistedHomPreMalcev`. -/
theorem twistedHomPreMalcev_properties (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) :
    (twistedHomPreMalcev a₄ a₅ b l₂ ha₅).IsMultiplicative ∧
      (twistedHomPreMalcev a₄ a₅ b l₂ ha₅).mul = (untwistedPreMalcev a₄ a₅ b ha₅).mul :=
  ⟨HomPreMalcev.PreMalcevAlgebra.twist_isMultiplicative _ _,
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp⟩

/-- Over a characteristic-zero field `K` (`a₅ ≠ 0`), `rotaBaxterOp a₄ a₅ b` is a Rota–Baxter
operator on `(ofMalcevAlgebra K (Sagle5D K)).twistBy (twistMorphism a₄ a₅ l₂)` if and only if
`a₄ = 0 ∨ l₂ = 0`. -/
theorem isRotaBaxter_twistBy_iff [CharZero K] (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) :
    HomMalcev.IsRotaBaxter
        ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle5D K)).twistBy
          (twistMorphism a₄ a₅ l₂ : Sagle5D K →ₗ[K] Sagle5D K))
        (rotaBaxterOp a₄ a₅ b) ↔ a₄ = 0 ∨ l₂ = 0 := by
  rw [HomMalcev.isRotaBaxter_twistBy_iff_commute (twistMorphism a₄ a₅ l₂)
    (rotaBaxterOp_isRotaBaxter a₄ a₅ b ha₅)]
  constructor
  · intro hcomm
    have h3 := sub_eq_zero.mpr (congrArg Sagle5D.x₃ (LinearMap.congr_fun hcomm e₁)).symm
    simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, e₁_def, twistMorphism_mk,
      rotaBaxterOp_mk] at h3
    rw [show b * 0 + l₂ * (a₄ * 1) + a₄ / a₅ * l₂ * (a₅ * 1) - b * 0 =
        (1 + (a₄ / a₅ * a₅) * 0 + 1) * (l₂ * a₄) - l₂ * a₄ + a₄ / a₅ * a₅ * l₂ by ring,
      div_mul_cancel₀ a₄ ha₅, show (1 + a₄ * 0 + 1) * (l₂ * a₄) - l₂ * a₄ + a₄ * l₂ =
        (2 : K) * (a₄ * l₂) by ring] at h3
    exact mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
  · intro h; ext ⟨x₁, x₂, x₃, x₄, x₅⟩
    · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk, twistMorphism_mk]
    · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk, twistMorphism_mk]
    · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk, twistMorphism_mk]
      rw [show a₄ / a₅ * l₂ * (a₅ * x₁) = (a₄ / a₅ * a₅) * l₂ * x₁ by ring,
        div_mul_cancel₀ a₄ ha₅]
      rcases h with rfl | rfl <;> ring
    · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk, twistMorphism_mk]
    · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk, twistMorphism_mk]

/-- Sign-adjusted Malcev endomorphism `α(e₄) = l₂ e₃ + e₄`, `α(e₅) = -(a₄ / a₅) l₂ e₃ + e₅` making
`rotaBaxterOp` commute with `α` unconditionally. -/
def twistMorphismNeg (a₄ a₅ l₂ : K) : MalcevHom K (Sagle5D K) (Sagle5D K) where
  toFun x := ⟨x.x₁, x.x₂, x.x₃ + l₂ * x.x₄ - (a₄ / a₅) * l₂ * x.x₅, x.x₄, x.x₅⟩
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring
  map_lie' _ _ := by ext <;> simp
/-- Coordinate formula for `twistMorphismNeg`. -/
theorem twistMorphismNeg_def (a₄ a₅ l₂ : K) (x : Sagle5D K) :
    twistMorphismNeg a₄ a₅ l₂ x =
      ⟨x.x₁, x.x₂, x.x₃ + l₂ * x.x₄ - (a₄ / a₅) * l₂ * x.x₅, x.x₄, x.x₅⟩ := by rfl
/-- Evaluation of `twistMorphismNeg` on coordinate vectors. -/
@[simp, grind =] theorem twistMorphismNeg_mk (a₄ a₅ l₂ x₁ x₂ x₃ x₄ x₅ : K) :
    twistMorphismNeg a₄ a₅ l₂ ⟨x₁, x₂, x₃, x₄, x₅⟩ =
      ⟨x₁, x₂, x₃ + l₂ * x₄ - (a₄ / a₅) * l₂ * x₅, x₄, x₅⟩ := by rfl

/-- For `twistMorphismNeg a₄ a₅ l₂` (`a₅ ≠ 0`), `rotaBaxterOp a₄ a₅ b` is a Rota–Baxter operator on
`twistBy (twistMorphismNeg a₄ a₅ l₂)` unconditionally for all `a₄, b, l₂ : K`. -/
theorem isRotaBaxter_twistBy_neg (a₄ a₅ b l₂ : K) (ha₅ : a₅ ≠ 0) :
    HomMalcev.IsRotaBaxter
        ((_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle5D K)).twistBy
          (twistMorphismNeg a₄ a₅ l₂ : Sagle5D K →ₗ[K] Sagle5D K))
        (rotaBaxterOp a₄ a₅ b) := by
  rw [HomMalcev.isRotaBaxter_twistBy_iff_commute (twistMorphismNeg a₄ a₅ l₂)
    (rotaBaxterOp_isRotaBaxter a₄ a₅ b ha₅)]
  ext ⟨x₁, x₂, x₃, x₄, x₅⟩
  · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk,
      twistMorphismNeg_mk]
  · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk,
      twistMorphismNeg_mk]
  · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk,
      twistMorphismNeg_mk]
    rw [show a₄ / a₅ * l₂ * (a₅ * x₁) = (a₄ / a₅ * a₅) * l₂ * x₁ by ring,
      div_mul_cancel₀ a₄ ha₅]
    ring
  · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk,
      twistMorphismNeg_mk]
  · simp only [LinearMap.comp_apply, MalcevHom.coe_toLinearMap, rotaBaxterOp_mk,
      twistMorphismNeg_mk]
end FieldExamples
end Sagle5DExample

/-! ### 4. Section 3 Sharpness Counterexamples & Octonion Witness -/

namespace Section3Counterexamples
section FieldCounterexamples
variable (K : Type*) [Field K]

/-- Three-dimensional regular non-multiplicative Hom-Malcev algebra on `Fin 3 → K` with
`[e₀, e₁] = e₁`, `[e₀, e₂] = e₀`, `[e₁, e₂] = e₁` and `twist u = ![u 0, u 1, 2 * u 2]`. -/
def nonMult3DHomMalcev : _root_.HomBracketAlgebra K (Fin 3 → K) where
  bracket := LinearMap.mk₂ K
    (fun u v ↦ ![u 0 * v 2 - u 2 * v 0, (u 0 * v 1 - u 1 * v 0) + (u 1 * v 2 - u 2 * v 1), 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
  twist := { toFun u := ![u 0, u 1, 2 * u 2]
             map_add' _ _ := by ext i; fin_cases i <;> simp; ring
             map_smul' _ _ := by ext i; fin_cases i <;> simp; ring }
  bracket_self _ := by ext i; fin_cases i <;> simp <;> ring
/-- Definitional bracket of `nonMult3DHomMalcev`. -/
theorem nonMult3DHomMalcev_def (u v : Fin 3 → K) : (nonMult3DHomMalcev K).bracket u v =
    ![u 0 * v 2 - u 2 * v 0, (u 0 * v 1 - u 1 * v 0) + (u 1 * v 2 - u 2 * v 1), 0] := by rfl
/-- Bracket evaluation of `nonMult3DHomMalcev`. -/
@[simp, grind =] theorem nonMult3DHomMalcev_bracket_apply (u v : Fin 3 → K) :
    (nonMult3DHomMalcev K).bracket u v =
      ![u 0 * v 2 - u 2 * v 0, (u 0 * v 1 - u 1 * v 0) + (u 1 * v 2 - u 2 * v 1), 0] := by rfl
/-- Twisting map evaluation of `nonMult3DHomMalcev`. -/
@[simp, grind =] theorem nonMult3DHomMalcev_twist_apply (u : Fin 3 → K) :
    (nonMult3DHomMalcev K).twist u = ![u 0, u 1, 2 * u 2] := by rfl
/-- `nonMult3DHomMalcev K` satisfies the Hom-Malcev identity. -/
theorem nonMult3DHomMalcev_isHomMalcev : (nonMult3DHomMalcev K).IsHomMalcev := by
  rw [HomAlgebra.isHomMalcev_iff_homJacobian]; intro _ _ _
  ext i; fin_cases i <;> simp [HomAlgebra.homJacobian_apply] <;> ring

/-- Weight-`0` Rota–Baxter operator `R_op u = ![u 1, 0, u 2]` on `nonMult3DHomMalcev K`. -/
def nonMult3DRotaBaxterOp : Module.End K (Fin 3 → K) where
  toFun u := ![u 1, 0, u 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
/-- Definitional formula for `nonMult3DRotaBaxterOp`. -/
theorem nonMult3DRotaBaxterOp_def (u : Fin 3 → K) :
    nonMult3DRotaBaxterOp K u = ![u 1, 0, u 2] := by rfl
/-- Coordinate evaluation of `nonMult3DRotaBaxterOp`. -/
@[simp, grind =] theorem nonMult3DRotaBaxterOp_apply (u : Fin 3 → K) :
    nonMult3DRotaBaxterOp K u = ![u 1, 0, u 2] := by rfl

/-- Without multiplicativity of `A`, a Rota–Baxter operator of weight `0` on `A` need not induce a
Hom-pre-Malcev algebra via `x · y = [R_op x, y]` (sharpness of `IsMultiplicative` in
`HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo`). -/
theorem nonMultRotaBaxter_not_hpm [CharZero K] :
    let A := nonMult3DHomMalcev K
    let R_op := nonMult3DRotaBaxterOp K
    let H : HomAlgebra K (Fin 3 → K) := { toHomModule := A.toHomModule, mul := A.bracket.comp R_op }
    A.IsHomMalcev ∧ HomMalcev.IsRegular A ∧ ¬ A.IsMultiplicative ∧ HomMalcev.IsRotaBaxter A R_op ∧
      HomPreMalcev.hpmDefect H ![0, 1, 0] ![0, 0, 1] ![0, 1, 0] ![0, 1, 0] ≠ 0 := by
  refine ⟨nonMult3DHomMalcev_isHomMalcev K, HomMalcev.isRegular_iff.mpr <|
      Function.bijective_iff_has_inverse.mpr ⟨fun u ↦ ![u 0, u 1, u 2 / 2],
        fun u ↦ by ext i; fin_cases i <;> simp,
        fun u ↦ by ext i; fin_cases i <;> simp; ring⟩,
    fun hm ↦ ?_, HomMalcev.isRotaBaxter_iff.mpr ⟨by ext u i; fin_cases i <;> simp,
      fun u v ↦ by ext i; fin_cases i <;> simp; ring⟩, fun hd ↦ ?_⟩
  · have h0 := congrFun ((_root_.HomBracketAlgebra.isMultiplicative_iff _).mp hm
      ![1, 0, 0] ![0, 0, 1]) 0
    simp at h0
  · have h1 := congrFun hd 1
    simp [HomPreMalcev.hpmDefect_apply, HomAlgebra.commutator_apply] at h1

/-- Symplectically rotated `aff(2)` Hom-Malcev algebra on `Fin 2 → K` with `[e₀, e₁] = e₁` and
`twist ![x₀, x₁] = ![x₁, -x₀]`. -/
def nonMultSymplecticHomMalcev : _root_.HomBracketAlgebra K (Fin 2 → K) where
  bracket := LinearMap.mk₂ K (fun u v ↦ ![0, u 0 * v 1 - u 1 * v 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
  twist := { toFun u := ![u 1, -u 0]
             map_add' _ _ := by ext i; fin_cases i <;> simp; ring
             map_smul' _ _ := by ext i; fin_cases i <;> simp }
  bracket_self _ := by ext i; fin_cases i <;> simp; ring
/-- Definitional bracket of `nonMultSymplecticHomMalcev`. -/
theorem nonMultSymplecticHomMalcev_def (u v : Fin 2 → K) :
    (nonMultSymplecticHomMalcev K).bracket u v = ![0, u 0 * v 1 - u 1 * v 0] := by rfl
/-- Bracket evaluation of `nonMultSymplecticHomMalcev`. -/
@[simp, grind =] theorem nonMultSymplecticHomMalcev_bracket_apply (u v : Fin 2 → K) :
    (nonMultSymplecticHomMalcev K).bracket u v = ![0, u 0 * v 1 - u 1 * v 0] := by rfl
/-- Twisting map evaluation of `nonMultSymplecticHomMalcev`. -/
@[simp, grind =] theorem nonMultSymplecticHomMalcev_twist_apply (u : Fin 2 → K) :
    (nonMultSymplecticHomMalcev K).twist u = ![u 1, -u 0] := by rfl
/-- `nonMultSymplecticHomMalcev K` satisfies the Hom-Malcev identity. -/
theorem nonMultSymplecticHomMalcev_isHomMalcev : (nonMultSymplecticHomMalcev K).IsHomMalcev := by
  rw [HomAlgebra.isHomMalcev_iff_homJacobian]; intro _ _ _
  ext i; fin_cases i <;> simp [HomAlgebra.homJacobian_apply]; ring

/-- Standard area form `ω(u, v) = u 0 * v 1 - u 1 * v 0` on `Fin 2 → K`. -/
def symplecticForm2D : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v ↦ u 0 * v 1 - u 1 * v 0)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
/-- Definitional formula for `symplecticForm2D`. -/
theorem symplecticForm2D_def (u v : Fin 2 → K) :
    symplecticForm2D K u v = u 0 * v 1 - u 1 * v 0 := by rfl
/-- Evaluation of `symplecticForm2D`. -/
@[simp, grind =] theorem symplecticForm2D_apply (u v : Fin 2 → K) :
    symplecticForm2D K u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Unique bilinear product `u · v = ![-(u 1 * v 1), u 0 * v 1]` satisfying
`ω(u · v, α z) = ω(α v, [z, u])` on `nonMultSymplecticHomMalcev K`. -/
def nonMultSymplecticMul : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun u v ↦ ![-(u 1 * v 1), u 0 * v 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
/-- Definitional formula for `nonMultSymplecticMul`. -/
theorem nonMultSymplecticMul_def (u v : Fin 2 → K) :
    nonMultSymplecticMul K u v = ![-(u 1 * v 1), u 0 * v 1] := by rfl
/-- Evaluation of `nonMultSymplecticMul`. -/
@[simp, grind =] theorem nonMultSymplecticMul_apply (u v : Fin 2 → K) :
    nonMultSymplecticMul K u v = ![-(u 1 * v 1), u 0 * v 1] := by rfl

/-- Regular non-multiplicative symplectic Hom-Malcev counterexample: `(nonMultSymplecticHomMalcev K,
symplecticForm2D K)` is regular and symplectic, admits no compatible multiplicative Hom-pre-Malcev
structure, and its symplectic product `ω(x · y, α z) = ω(α y, [z, x])` violates `hpmDefect = 0`. -/
theorem nonMultSymplectic_counterexample [CharZero K] :
    let A := nonMultSymplecticHomMalcev K
    let ω := symplecticForm2D K
    let m := nonMultSymplecticMul K
    A.IsHomMalcev ∧ HomMalcev.IsRegular A ∧ HomMalcev.IsSymplecticForm A ω ∧ ¬ A.IsMultiplicative ∧
      (¬ ∃ P : HomPreMalcev.HomPreMalcevAlgebra K (Fin 2 → K),
        P.IsMultiplicative ∧ HomPreMalcev.IsCompatible P A) ∧
      (∀ x y z : Fin 2 → K, ω (m x y) (A.twist z) = ω (A.twist y) (A.bracket z x)) ∧
      HomPreMalcev.hpmDefect { toHomModule := A.toHomModule, mul := m }
        ![0, 1] ![1, 0] ![0, 1] ![0, 1] ≠ 0 := by
  have hNotMult : ¬ (nonMultSymplecticHomMalcev K).IsMultiplicative := fun hm ↦ by
    have h0 := congrFun ((_root_.HomBracketAlgebra.isMultiplicative_iff _).mp hm
      ![1, 0] ![0, 1]) 0
    simp at h0
  refine ⟨nonMultSymplecticHomMalcev_isHomMalcev K, HomMalcev.isRegular_iff.mpr <|
      Function.bijective_iff_has_inverse.mpr ⟨fun u ↦ ![-u 1, u 0],
        fun u ↦ by ext i; fin_cases i <;> simp, fun u ↦ by ext i; fin_cases i <;> simp⟩,
    HomMalcev.isSymplecticForm_iff.mpr ⟨fun _ ↦ by simp; ring,
      Function.bijective_iff_has_inverse.mpr ⟨fun ξ ↦ ![ξ ![0, 1], -ξ ![1, 0]],
        fun u ↦ by ext i; fin_cases i <;> simp,
        fun ξ ↦ LinearMap.ext fun y ↦ by
          have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by ext i; fin_cases i <;> simp
          conv_rhs => rw [hy]
          simp only [map_add, map_smul, smul_eq_mul, symplecticForm2D_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring⟩,
      fun _ _ ↦ by simp; ring, fun _ _ _ ↦ by simp; ring⟩,
    hNotMult, fun ⟨P, hMultP, hComp⟩ ↦
      hNotMult ((_root_.HomBracketAlgebra.isMultiplicative_iff _).mpr
        (by
          obtain ⟨hbr, htw⟩ := HomPreMalcev.isCompatible_iff.mp hComp
          rw [← hbr, ← htw]
          exact fun x y ↦ hMultP.twist_commutator x y)),
    fun _ _ _ ↦ by simp; ring, fun hd ↦ ?_⟩
  have h0 := congrFun hd 0
  simp [HomPreMalcev.hpmDefect_apply, HomAlgebra.commutator_apply] at h0

/-- Non-multiplicative Hom-alternative bimodule `(Fin 2 → K, l, 0, β)` over `(K, 0, id)` whose
difference action `l - r` fails `HomMalcev.IsRepresentation` (sharpness of
`IsMultiplicativeBimodule` in `HomAlternative.IsMultiplicativeBimodule.isRepresentation_sub`). -/
theorem nonMultAltBimodule_not_isRepresentation :
    let A : HomAlternative.HomAlternativeAlgebra K K :=
      { mul := 0, twist := LinearMap.id,
        left_hom_alt := fun _ _ ↦ by simp [HomAlgebra.homAssociator_apply],
        right_hom_alt := fun _ _ ↦ by simp [HomAlgebra.homAssociator_apply] }
    let l : K →ₗ[K] Module.End K (Fin 2 → K) := LinearMap.mk₂ K (fun c v ↦ ![0, c * v 0])
      (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
      (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
      (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
      (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    let β : Module.End K (Fin 2 → K) :=
      { toFun v := ![v 0, 0]
        map_add' _ _ := by ext i; fin_cases i <;> simp
        map_smul' _ _ := by ext i; fin_cases i <;> simp }
    HomAlternative.IsBimodule A l 0 β ∧ ¬ HomAlternative.IsMultiplicativeBimodule A l 0 β ∧
      ¬ HomMalcev.IsRepresentation A.toHomBracketAlgebra (l - 0) β := by
  intro A l β
  have hMultA : A.IsMultiplicative := fun _ _ ↦ rfl
  have hNotRep : ¬ HomMalcev.IsRepresentation A.toHomBracketAlgebra (l - 0) β := fun hr ↦ by
    have h1 := congrFun (hr.twist_apply 1 ![1, 0]) 1
    simp [A, l, β] at h1
  exact ⟨HomAlternative.isBimodule_iff.mpr ⟨fun _ ↦ LinearMap.ext fun v ↦ by
      ext i; fin_cases i <;> simp [A, l, β], fun _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [A, l, β]⟩,
    fun hMB ↦ hNotRep (hMB.isRepresentation_sub hMultA), hNotRep⟩

/-- Upper-triangular `2 × 2` Hom-alternative algebra on `Fin 3 → K` (`twist = id`). -/
def upperTriHomAlt : HomAlternative.HomAlternativeAlgebra K (Fin 3 → K) where
  mul := LinearMap.mk₂ K (fun u v ↦ ![u 0 * v 0, u 0 * v 1 + u 1 * v 2, u 2 * v 2])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
  twist := LinearMap.id
  left_hom_alt _ _ := by ext i; fin_cases i <;> simp [HomAlgebra.homAssociator_apply] <;> ring
  right_hom_alt _ _ := by ext i; fin_cases i <;> simp [HomAlgebra.homAssociator_apply] <;> ring
/-- Definitional multiplication of `upperTriHomAlt`. -/
theorem upperTriHomAlt_def (u v : Fin 3 → K) :
    (upperTriHomAlt K).mul u v = ![u 0 * v 0, u 0 * v 1 + u 1 * v 2, u 2 * v 2] := by rfl
/-- Multiplication evaluation of `upperTriHomAlt`. -/
@[simp, grind =] theorem upperTriHomAlt_mul_apply (u v : Fin 3 → K) :
    (upperTriHomAlt K).mul u v = ![u 0 * v 0, u 0 * v 1 + u 1 * v 2, u 2 * v 2] := by rfl
/-- Twisting map of `upperTriHomAlt` is `LinearMap.id`. -/
@[simp, grind =] theorem upperTriHomAlt_twist :
    (upperTriHomAlt K).twist = LinearMap.id := by rfl

/-- Weight-`0` Rota–Baxter operator `R_op ![a, b, d] = ![b, 0, 0]` on `upperTriHomAlt K`. -/
def upperTriRotaBaxterOp : Module.End K (Fin 3 → K) where
  toFun u := ![u 1, 0, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
/-- Definitional formula for `upperTriRotaBaxterOp`. -/
theorem upperTriRotaBaxterOp_def (u : Fin 3 → K) : upperTriRotaBaxterOp K u = ![u 1, 0, 0] := by rfl
/-- Evaluation of `upperTriRotaBaxterOp`. -/
@[simp, grind =] theorem upperTriRotaBaxterOp_apply (u : Fin 3 → K) :
    upperTriRotaBaxterOp K u = ![u 1, 0, 0] := by rfl

/-- `upperTriRotaBaxterOp K` is a Rota–Baxter operator of weight `0` on `upperTriHomAlt K`. -/
theorem upperTriRotaBaxterOp_isRotaBaxter :
    HomAlternative.IsRotaBaxter (upperTriHomAlt K) (upperTriRotaBaxterOp K) :=
  HomAlternative.isRotaBaxter_iff.mpr ⟨by ext u i; fin_cases i <;> simp,
    fun u v ↦ by ext i; fin_cases i <;> simp⟩

/-- On the multiplicative Hom-pre-alternative algebra
`rotaBaxterHomPreAlternative (upperTriRotaBaxterOp_isRotaBaxter K)`, `subAdjacentPreMalcevMul`
(`x ≻ y - y ≺ x`) yields a compatible Hom-pre-Malcev algebra, whereas `printedSubAdjacentFormula`
(`x ≺ y - x ≻ y`) violates both commutator compatibility and `hpmDefect = 0`. -/
theorem diagramTopArrow_printed_not_hpm [CharZero K] :
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let P := HomAlternative.rotaBaxterHomPreAlternative (upperTriRotaBaxterOp_isRotaBaxter K)
    let hMultP : P.IsMultiplicative :=
      HomAlternative.rotaBaxterHomPreAlternative_isMultiplicative
        (HomAlternative.HomAlternativeAlgebra.isMultiplicative_iff.mpr fun _ _ ↦ by simp)
        (upperTriRotaBaxterOp_isRotaBaxter K)
    let mPrint := P.printedSubAdjacentFormula
    (P.toHomPreMalcevAlgebraOfInvertibleTwo hMultP).mul = P.subAdjacentPreMalcevMul ∧
      mPrint ![1, 0, 0] ![0, 1, 0] - mPrint ![0, 1, 0] ![1, 0, 0] ≠
        P.toHomAlgebra.commutator ![1, 0, 0] ![0, 1, 0] ∧
      HomPreMalcev.hpmDefect { toHomModule := P.toHomModule, mul := mPrint }
        ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![0, 1, 0] ≠ 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨HomPreAlternative.HomPreAlternativeAlgebra.toHomPreMalcevAlgebraOfInvertibleTwo_mul _ _,
    fun hc ↦ ?_, fun hd ↦ ?_⟩
  · have h0 := congrFun hc 0
    simp [HomAlgebra.commutator_apply] at h0
  · have h0 := congrFun hd 0
    simp [HomPreMalcev.hpmDefect_apply, HomAlgebra.commutator_apply] at h0
end FieldCounterexamples

section OctonionExample

/-- Canonical Zorn split octonions over `ℚ` viewed as an untwisted `HomAlternativeAlgebra`. -/
def octonionHomAlt : HomAlternative.HomAlternativeAlgebra ℚ (TauCeti.Octonion ℚ) :=
  HomAlternative.HomAlternativeAlgebra.ofAlternative ℚ (TauCeti.Octonion ℚ)

/-- Definitional unfolding of `octonionHomAlt`. -/
theorem octonionHomAlt_def : octonionHomAlt =
    HomAlternative.HomAlternativeAlgebra.ofAlternative ℚ (TauCeti.Octonion ℚ) := by rfl

/-- `octonionHomAlt` is multiplicative. -/
theorem octonionHomAlt_isMultiplicative : octonionHomAlt.IsMultiplicative := by
  rw [octonionHomAlt_def]
  exact HomAlternative.HomAlternativeAlgebra.ofAlternative_isMultiplicative ℚ _

/-- `octonionHomAlt` is genuinely non-associative. -/
theorem octonionHomAlt_not_associative :
    ¬ Std.Associative (fun x y ↦ octonionHomAlt.mul x y) :=
  TauCeti.Octonion.not_associative

/-- Weight-`0` Rota–Baxter operator `x ↦ upperVec ℚ ![x.v 1, 0, 0]` on `TauCeti.Octonion ℚ`. -/
def octonionRotaBaxterOp : Module.End ℚ (TauCeti.Octonion ℚ) where
  toFun x := TauCeti.Octonion.upperVec ℚ ![x.v 1, 0, 0]
  map_add' _ _ := TauCeti.Octonion.ext (by simp) (by simp)
    (funext fun i ↦ by fin_cases i <;> simp) (by simp)
  map_smul' _ _ := TauCeti.Octonion.ext (by simp) (by simp)
    (funext fun i ↦ by fin_cases i <;> simp) (by simp)

/-- Definitional formula for `octonionRotaBaxterOp`. -/
theorem octonionRotaBaxterOp_def (x : TauCeti.Octonion ℚ) :
    octonionRotaBaxterOp x = TauCeti.Octonion.upperVec ℚ ![x.v 1, 0, 0] := by rfl

/-- Coordinate evaluation of `octonionRotaBaxterOp`. -/
@[simp, grind =] theorem octonionRotaBaxterOp_apply (x : TauCeti.Octonion ℚ) :
    octonionRotaBaxterOp x = TauCeti.Octonion.upperVec ℚ ![x.v 1, 0, 0] := by rfl

/-- `octonionRotaBaxterOp` is a Rota–Baxter operator of weight `0` on `octonionHomAlt`. -/
theorem octonionRotaBaxterOp_isRotaBaxter :
    HomAlternative.IsRotaBaxter octonionHomAlt octonionRotaBaxterOp := by
  rw [HomAlternative.isRotaBaxter_iff]
  refine ⟨by rfl, fun x y ↦ ?_⟩
  have hl : octonionRotaBaxterOp x * octonionRotaBaxterOp y = 0 := by
    rw [octonionRotaBaxterOp_apply, octonionRotaBaxterOp_apply,
      TauCeti.Octonion.upperVec_mul_upperVec, TauCeti.Octonion.lowerVec_eq_zero]
    ext i; fin_cases i <;> simp [crossProduct]
  change octonionRotaBaxterOp x * octonionRotaBaxterOp y =
    octonionRotaBaxterOp (octonionRotaBaxterOp x * y + x * octonionRotaBaxterOp y)
  rw [hl, octonionRotaBaxterOp_apply]
  symm; rw [TauCeti.Octonion.upperVec_eq_zero]
  ext i; fin_cases i <;> simp

/-- Multiplicative Hom-pre-alternative algebra on `TauCeti.Octonion ℚ` induced by
`octonionRotaBaxterOp`. -/
def octonionPreAlt : HomPreAlternative.HomPreAlternativeAlgebra ℚ (TauCeti.Octonion ℚ) :=
  HomAlternative.rotaBaxterHomPreAlternative octonionRotaBaxterOp_isRotaBaxter

/-- Definitional unfolding of `octonionPreAlt`. -/
theorem octonionPreAlt_def :
    octonionPreAlt =
      HomAlternative.rotaBaxterHomPreAlternative octonionRotaBaxterOp_isRotaBaxter := by rfl

/-- `octonionPreAlt` is multiplicative. -/
theorem octonionPreAlt_isMultiplicative : octonionPreAlt.IsMultiplicative := by
  rw [octonionPreAlt_def]
  exact HomAlternative.rotaBaxterHomPreAlternative_isMultiplicative
    octonionHomAlt_isMultiplicative octonionRotaBaxterOp_isRotaBaxter

/-- Joint non-associativity and non-triviality witness on `TauCeti.Octonion ℚ`: `octonionPreAlt`
is multiplicative with `octonionRotaBaxterOp ≠ 0`, `prec ≠ 0`, `succ ≠ 0`, and
`subAdjacentPreMalcevMul ≠ 0`, and its compatible `HomPreMalcevAlgebra` has non-zero product. -/
theorem octonionPreAlt_nontrivial :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    ¬ Std.Associative (fun x y ↦ octonionHomAlt.mul x y) ∧
      octonionRotaBaxterOp ≠ 0 ∧ octonionPreAlt.IsMultiplicative ∧
      octonionPreAlt.prec ≠ 0 ∧ octonionPreAlt.succ ≠ 0 ∧
      octonionPreAlt.subAdjacentPreMalcevMul ≠ 0 ∧
      (octonionPreAlt.toHomPreMalcevAlgebraOfInvertibleTwo
        octonionPreAlt_isMultiplicative).mul ≠ 0 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  refine ⟨octonionHomAlt_not_associative, fun hR ↦ ?_, octonionPreAlt_isMultiplicative,
    fun hp ↦ ?_, fun hs ↦ ?_, fun hm ↦ ?_, fun hpm ↦ ?_⟩
  · have h := LinearMap.congr_fun hR (TauCeti.Octonion.upperVec ℚ ![0, 1, 0])
    have h0 := congrArg (fun z : TauCeti.Octonion ℚ ↦ z.v 0) h
    simp at h0
  · have h := LinearMap.congr_fun (LinearMap.congr_fun hp (TauCeti.Octonion.diagIdempotentOne ℚ))
      (TauCeti.Octonion.upperVec ℚ ![0, 1, 0])
    have h0 := congrArg (fun z : TauCeti.Octonion ℚ ↦ z.v 0) h
    simp [octonionPreAlt_def, octonionHomAlt_def] at h0
  · have h := LinearMap.congr_fun (LinearMap.congr_fun hs
      (TauCeti.Octonion.upperVec ℚ ![0, 1, 0])) (TauCeti.Octonion.diagIdempotentTwo ℚ)
    have h0 := congrArg (fun z : TauCeti.Octonion ℚ ↦ z.v 0) h
    simp [octonionPreAlt_def, octonionHomAlt_def] at h0
  · have h := LinearMap.congr_fun (LinearMap.congr_fun hm
      (TauCeti.Octonion.upperVec ℚ ![0, 1, 0])) (TauCeti.Octonion.diagIdempotentTwo ℚ)
    have h0 := congrArg (fun z : TauCeti.Octonion ℚ ↦ z.v 0) h
    simp [octonionPreAlt_def, octonionHomAlt_def] at h0
  · have h := LinearMap.congr_fun (LinearMap.congr_fun hpm
      (TauCeti.Octonion.upperVec ℚ ![0, 1, 0])) (TauCeti.Octonion.diagIdempotentTwo ℚ)
    have h0 := congrArg (fun z : TauCeti.Octonion ℚ ↦ z.v 0) h
    simp [octonionPreAlt_def, octonionHomAlt_def] at h0
end OctonionExample

end Section3Counterexamples
end Papers.arxiv_2205_03762
end

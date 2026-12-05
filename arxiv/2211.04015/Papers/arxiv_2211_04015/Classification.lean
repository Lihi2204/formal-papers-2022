module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sin-Ei Takahasi, Kiyoshi Shirayanagi,
   Makoto Tsukada, "A Classification of Two-dimensional Endo-commutative Algebras over F_2",
   arXiv:2211.04015v1, https://arxiv.org/abs/2211.04015. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04015.StraightAlgebras

import Mathlib.Tactic.FinCases

open scoped Papers.arxiv_2211_04015.NonUnitalAlgEquiv

/-!
# Complete 21-Class Classification of Two-Dimensional Endo-Commutative `F_2`-Algebras

This module synthesizes Sections 1, 6, and 9 of Takahasi, Shirayanagi, and Tsukada
(`arXiv:2211.04015` v1):

- **Explicit basis multiplication tables** (`ecc2_basis_mul_tables`, `ecs2_basis_mul_tables`)
  matching the `2 × 2` multiplication tables `(e²  ef; fe  f²)` of Theorems 1 and 2.
- **Unified 21-class classification** (`ec2Rep`, `not_algEquiv_ec2Rep`,
  `classification_twoDim_endoCommutative`): every two-dimensional endo-commutative algebra over
  `F_2 = ZMod 2` is isomorphic to a unique representative among the 8 curled classes
  `ECC^2_0, ..., ECC^2_7` and 13 straight classes `ECS^2_1, ..., ECS^2_{13}`.
- **Purely endo-commutative algebras** (`IsPurelyEndoCommutative`,
  `purely_endoCommutative_twoDim_classification`): among the 21 isomorphism classes, exactly the
  eight algebras `ECC^2_2, ECC^2_3, ECS^2_1, ECS^2_2, ECS^2_3, ECS^2_4, ECS^2_{12}, ECS^2_{13}`
  are neither zeropotent, unital, commutative, nor associative.
- **Hierarchy comparison (Section 1)**: curled unital/commutative/associative 2D `F_2`-algebras
  are automatically endo-commutative; straight unital or associative 2D `F_2`-algebras are
  endo-commutative (with `S'_{10} = S_{11} = ECS^2_{11}` correcting the Section 1 /
  Proposition 8(iii) remark), while commutative straight 2D `F_2`-algebras need not be
  endo-commutative (`S'_1`).
-/

@[expose] public section

namespace Papers.arxiv_2211_04015

open NonAssocAlgebra

/-! ### 1. Basis Multiplication Tables for Theorems 1 and 2 -/

/-- Explicit basis multiplication tables `(e²  ef; fe  f²)` on `{e₀, e₁}` for the eight curled
representatives `ECC²₀, ..., ECC²₇` of Theorem 1 (`thm:ec-curled`). -/
theorem ecc2_basis_mul_tables :
    (AlgOfMat.e₀ ECC2_0 * AlgOfMat.e₀ ECC2_0 = 0 ∧
      AlgOfMat.e₀ ECC2_0 * AlgOfMat.e₁ ECC2_0 = 0 ∧
      AlgOfMat.e₁ ECC2_0 * AlgOfMat.e₀ ECC2_0 = 0 ∧
      AlgOfMat.e₁ ECC2_0 * AlgOfMat.e₁ ECC2_0 = 0) ∧
    (AlgOfMat.e₀ ECC2_1 * AlgOfMat.e₀ ECC2_1 = 0 ∧
      AlgOfMat.e₀ ECC2_1 * AlgOfMat.e₁ ECC2_1 = AlgOfMat.e₁ ECC2_1 ∧
      AlgOfMat.e₁ ECC2_1 * AlgOfMat.e₀ ECC2_1 = AlgOfMat.e₁ ECC2_1 ∧
      AlgOfMat.e₁ ECC2_1 * AlgOfMat.e₁ ECC2_1 = 0) ∧
    (AlgOfMat.e₀ ECC2_2 * AlgOfMat.e₀ ECC2_2 = 0 ∧
      AlgOfMat.e₀ ECC2_2 * AlgOfMat.e₁ ECC2_2 = AlgOfMat.e₁ ECC2_2 ∧
      AlgOfMat.e₁ ECC2_2 * AlgOfMat.e₀ ECC2_2 = AlgOfMat.e₀ ECC2_2 ∧
      AlgOfMat.e₁ ECC2_2 * AlgOfMat.e₁ ECC2_2 = 0) ∧
    (AlgOfMat.e₀ ECC2_3 * AlgOfMat.e₀ ECC2_3 = 0 ∧
      AlgOfMat.e₀ ECC2_3 * AlgOfMat.e₁ ECC2_3 = AlgOfMat.e₀ ECC2_3 ∧
      AlgOfMat.e₁ ECC2_3 * AlgOfMat.e₀ ECC2_3 = AlgOfMat.e₁ ECC2_3 ∧
      AlgOfMat.e₁ ECC2_3 * AlgOfMat.e₁ ECC2_3 = 0) ∧
    (AlgOfMat.e₀ ECC2_4 * AlgOfMat.e₀ ECC2_4 = AlgOfMat.e₀ ECC2_4 ∧
      AlgOfMat.e₀ ECC2_4 * AlgOfMat.e₁ ECC2_4 = AlgOfMat.e₁ ECC2_4 ∧
      AlgOfMat.e₁ ECC2_4 * AlgOfMat.e₀ ECC2_4 = 0 ∧
      AlgOfMat.e₁ ECC2_4 * AlgOfMat.e₁ ECC2_4 = 0) ∧
    (AlgOfMat.e₀ ECC2_5 * AlgOfMat.e₀ ECC2_5 = AlgOfMat.e₀ ECC2_5 ∧
      AlgOfMat.e₀ ECC2_5 * AlgOfMat.e₁ ECC2_5 = 0 ∧
      AlgOfMat.e₁ ECC2_5 * AlgOfMat.e₀ ECC2_5 = AlgOfMat.e₁ ECC2_5 ∧
      AlgOfMat.e₁ ECC2_5 * AlgOfMat.e₁ ECC2_5 = 0) ∧
    (AlgOfMat.e₀ ECC2_6 * AlgOfMat.e₀ ECC2_6 = AlgOfMat.e₀ ECC2_6 ∧
      AlgOfMat.e₀ ECC2_6 * AlgOfMat.e₁ ECC2_6 = 0 ∧
      AlgOfMat.e₁ ECC2_6 * AlgOfMat.e₀ ECC2_6 = 0 ∧
      AlgOfMat.e₁ ECC2_6 * AlgOfMat.e₁ ECC2_6 = AlgOfMat.e₁ ECC2_6) ∧
    (AlgOfMat.e₀ ECC2_7 * AlgOfMat.e₀ ECC2_7 = AlgOfMat.e₀ ECC2_7 ∧
      AlgOfMat.e₀ ECC2_7 * AlgOfMat.e₁ ECC2_7 = AlgOfMat.e₀ ECC2_7 + AlgOfMat.e₁ ECC2_7 ∧
      AlgOfMat.e₁ ECC2_7 * AlgOfMat.e₀ ECC2_7 = AlgOfMat.e₀ ECC2_7 + AlgOfMat.e₁ ECC2_7 ∧
      AlgOfMat.e₁ ECC2_7 * AlgOfMat.e₁ ECC2_7 = AlgOfMat.e₁ ECC2_7) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (apply OfBilin.ext; decide)

/-- Explicit basis multiplication tables `(e²  ef; fe  f²)` on `{e₀, e₁}` for the thirteen
straight representatives `ECS²₁, ..., ECS²₁₃` of Theorem 2 (`thm:ec-straight`). -/
theorem ecs2_basis_mul_tables :
    (AlgOfMat.e₀ ECS2_1 * AlgOfMat.e₀ ECS2_1 = AlgOfMat.e₁ ECS2_1 ∧
      AlgOfMat.e₀ ECS2_1 * AlgOfMat.e₁ ECS2_1 = 0 ∧
      AlgOfMat.e₁ ECS2_1 * AlgOfMat.e₀ ECS2_1 = AlgOfMat.e₁ ECS2_1 ∧
      AlgOfMat.e₁ ECS2_1 * AlgOfMat.e₁ ECS2_1 = 0) ∧
    (AlgOfMat.e₀ ECS2_2 * AlgOfMat.e₀ ECS2_2 = AlgOfMat.e₁ ECS2_2 ∧
      AlgOfMat.e₀ ECS2_2 * AlgOfMat.e₁ ECS2_2 = AlgOfMat.e₁ ECS2_2 ∧
      AlgOfMat.e₁ ECS2_2 * AlgOfMat.e₀ ECS2_2 = 0 ∧
      AlgOfMat.e₁ ECS2_2 * AlgOfMat.e₁ ECS2_2 = 0) ∧
    (AlgOfMat.e₀ ECS2_3 * AlgOfMat.e₀ ECS2_3 = AlgOfMat.e₁ ECS2_3 ∧
      AlgOfMat.e₀ ECS2_3 * AlgOfMat.e₁ ECS2_3 = AlgOfMat.e₀ ECS2_3 + AlgOfMat.e₁ ECS2_3 ∧
      AlgOfMat.e₁ ECS2_3 * AlgOfMat.e₀ ECS2_3 = AlgOfMat.e₀ ECS2_3 ∧
      AlgOfMat.e₁ ECS2_3 * AlgOfMat.e₁ ECS2_3 = AlgOfMat.e₁ ECS2_3) ∧
    (AlgOfMat.e₀ ECS2_4 * AlgOfMat.e₀ ECS2_4 = AlgOfMat.e₁ ECS2_4 ∧
      AlgOfMat.e₀ ECS2_4 * AlgOfMat.e₁ ECS2_4 = AlgOfMat.e₀ ECS2_4 ∧
      AlgOfMat.e₁ ECS2_4 * AlgOfMat.e₀ ECS2_4 = AlgOfMat.e₀ ECS2_4 + AlgOfMat.e₁ ECS2_4 ∧
      AlgOfMat.e₁ ECS2_4 * AlgOfMat.e₁ ECS2_4 = AlgOfMat.e₁ ECS2_4) ∧
    (AlgOfMat.e₀ ECS2_5 * AlgOfMat.e₀ ECS2_5 = AlgOfMat.e₁ ECS2_5 ∧
      AlgOfMat.e₀ ECS2_5 * AlgOfMat.e₁ ECS2_5 = AlgOfMat.e₀ ECS2_5 ∧
      AlgOfMat.e₁ ECS2_5 * AlgOfMat.e₀ ECS2_5 = AlgOfMat.e₀ ECS2_5 ∧
      AlgOfMat.e₁ ECS2_5 * AlgOfMat.e₁ ECS2_5 = AlgOfMat.e₀ ECS2_5 + AlgOfMat.e₁ ECS2_5) ∧
    (AlgOfMat.e₀ ECS2_6 * AlgOfMat.e₀ ECS2_6 = AlgOfMat.e₁ ECS2_6 ∧
      AlgOfMat.e₀ ECS2_6 * AlgOfMat.e₁ ECS2_6 = 0 ∧
      AlgOfMat.e₁ ECS2_6 * AlgOfMat.e₀ ECS2_6 = 0 ∧
      AlgOfMat.e₁ ECS2_6 * AlgOfMat.e₁ ECS2_6 = AlgOfMat.e₀ ECS2_6) ∧
    (AlgOfMat.e₀ ECS2_7 * AlgOfMat.e₀ ECS2_7 = AlgOfMat.e₁ ECS2_7 ∧
      AlgOfMat.e₀ ECS2_7 * AlgOfMat.e₁ ECS2_7 = AlgOfMat.e₀ ECS2_7 + AlgOfMat.e₁ ECS2_7 ∧
      AlgOfMat.e₁ ECS2_7 * AlgOfMat.e₀ ECS2_7 = AlgOfMat.e₀ ECS2_7 + AlgOfMat.e₁ ECS2_7 ∧
      AlgOfMat.e₁ ECS2_7 * AlgOfMat.e₁ ECS2_7 = AlgOfMat.e₀ ECS2_7) ∧
    (AlgOfMat.e₀ ECS2_8 * AlgOfMat.e₀ ECS2_8 = AlgOfMat.e₁ ECS2_8 ∧
      AlgOfMat.e₀ ECS2_8 * AlgOfMat.e₁ ECS2_8 = 0 ∧
      AlgOfMat.e₁ ECS2_8 * AlgOfMat.e₀ ECS2_8 = 0 ∧
      AlgOfMat.e₁ ECS2_8 * AlgOfMat.e₁ ECS2_8 = 0) ∧
    (AlgOfMat.e₀ ECS2_9 * AlgOfMat.e₀ ECS2_9 = AlgOfMat.e₁ ECS2_9 ∧
      AlgOfMat.e₀ ECS2_9 * AlgOfMat.e₁ ECS2_9 = AlgOfMat.e₁ ECS2_9 ∧
      AlgOfMat.e₁ ECS2_9 * AlgOfMat.e₀ ECS2_9 = AlgOfMat.e₁ ECS2_9 ∧
      AlgOfMat.e₁ ECS2_9 * AlgOfMat.e₁ ECS2_9 = 0) ∧
    (AlgOfMat.e₀ ECS2_10 * AlgOfMat.e₀ ECS2_10 = AlgOfMat.e₁ ECS2_10 ∧
      AlgOfMat.e₀ ECS2_10 * AlgOfMat.e₁ ECS2_10 = AlgOfMat.e₁ ECS2_10 ∧
      AlgOfMat.e₁ ECS2_10 * AlgOfMat.e₀ ECS2_10 = AlgOfMat.e₁ ECS2_10 ∧
      AlgOfMat.e₁ ECS2_10 * AlgOfMat.e₁ ECS2_10 = AlgOfMat.e₁ ECS2_10) ∧
    (AlgOfMat.e₀ ECS2_11 * AlgOfMat.e₀ ECS2_11 = AlgOfMat.e₁ ECS2_11 ∧
      AlgOfMat.e₀ ECS2_11 * AlgOfMat.e₁ ECS2_11 = AlgOfMat.e₀ ECS2_11 ∧
      AlgOfMat.e₁ ECS2_11 * AlgOfMat.e₀ ECS2_11 = AlgOfMat.e₀ ECS2_11 ∧
      AlgOfMat.e₁ ECS2_11 * AlgOfMat.e₁ ECS2_11 = AlgOfMat.e₁ ECS2_11) ∧
    (AlgOfMat.e₀ ECS2_12 * AlgOfMat.e₀ ECS2_12 = AlgOfMat.e₁ ECS2_12 ∧
      AlgOfMat.e₀ ECS2_12 * AlgOfMat.e₁ ECS2_12 = AlgOfMat.e₁ ECS2_12 ∧
      AlgOfMat.e₁ ECS2_12 * AlgOfMat.e₀ ECS2_12 = AlgOfMat.e₀ ECS2_12 ∧
      AlgOfMat.e₁ ECS2_12 * AlgOfMat.e₁ ECS2_12 = AlgOfMat.e₀ ECS2_12) ∧
    (AlgOfMat.e₀ ECS2_13 * AlgOfMat.e₀ ECS2_13 = AlgOfMat.e₁ ECS2_13 ∧
      AlgOfMat.e₀ ECS2_13 * AlgOfMat.e₁ ECS2_13 = AlgOfMat.e₀ ECS2_13 ∧
      AlgOfMat.e₁ ECS2_13 * AlgOfMat.e₀ ECS2_13 = AlgOfMat.e₁ ECS2_13 ∧
      AlgOfMat.e₁ ECS2_13 * AlgOfMat.e₁ ECS2_13 = AlgOfMat.e₀ ECS2_13) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (apply OfBilin.ext; decide)

/-! ### 2. Unified 21-Class Classification of Two-Dimensional Endo-Commutative `F_2`-Algebras -/

/-- Canonical 21-element list of isomorphism-class representatives of two-dimensional
endo-commutative algebras over `F_2`: indices `0..7` are `ECC²₀, ..., ECC²₇` (curled) and
indices `8..20` are `ECS²₁, ..., ECS²₁₃` (straight). -/
def ec2Rep (i : Fin 21) : StructMat :=
  if h : i.val < 8 then ecc2Rep ⟨i.val, h⟩ else ecs2Rep ⟨i.val - 8, by omega⟩

private theorem ec2Rep_of_lt {i : Fin 21} (h : i.val < 8) :
    ec2Rep i = ecc2Rep ⟨i.val, h⟩ := dite_eq_left h

private theorem ec2Rep_of_ge {i : Fin 21} (h : ¬i.val < 8) :
    ec2Rep i = ecs2Rep ⟨i.val - 8, by omega⟩ := dite_eq_right h

private theorem isCurled_ecc2Rep (i : Fin 8) : IsCurled (ZMod 2) (AlgOfMat (ecc2Rep i)) := by
  have hmem : ecc2Rep i ∈ ECCAll := by fin_cases i <;> decide
  exact (mem_eccAll_isEndoCommutative_and_isCurled hmem).2

private theorem isStraight_ecs2Rep (i : Fin 13) : IsStraight (ZMod 2) (AlgOfMat (ecs2Rep i)) := by
  have hmem : ecs2Rep i ∈ ECSSet := by fin_cases i <;> decide
  exact (mem_ecsSet_isEndoCommutative_and_isStraight hmem).2

/-- No two distinct representatives among the 21 classes `ECC²₀, ..., ECC²₇, ECS²₁, ..., ECS²₁₃`
are isomorphic. -/
theorem not_algEquiv_ec2Rep {i j : Fin 21} (hij : i ≠ j) :
    ¬Nonempty (AlgOfMat (ec2Rep i) ≃ₙₐ[ZMod 2] AlgOfMat (ec2Rep j)) := by
  by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
  · rw [ec2Rep_of_lt hi, ec2Rep_of_lt hj]
    exact not_algEquiv_ecc2Rep (by intro h; apply hij; ext; simpa using congrArg Fin.val h)
  · rw [ec2Rep_of_lt hi, ec2Rep_of_ge hj]
    rintro ⟨φ⟩
    exact (isStraight_ecs2Rep _) ((isCurled_congr φ).mp (isCurled_ecc2Rep _))
  · rw [ec2Rep_of_ge hi, ec2Rep_of_lt hj]
    rintro ⟨φ⟩
    exact (isStraight_ecs2Rep _) ((isCurled_congr φ.symm).mp (isCurled_ecc2Rep _))
  · rw [ec2Rep_of_ge hi, ec2Rep_of_ge hj]
    exact not_algEquiv_ecs2Rep
      (by intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega)

/-- **Complete Classification (Theorems 1 & 2, Section 1)**: Up to algebra isomorphism,
two-dimensional endo-commutative algebras over `F_2` are classified into 21 pairwise non-isomorphic
classes (`8` curled and `13` straight). -/
theorem classification_twoDim_endoCommutative {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2) :
    IsEndoCommutative A ↔ ∃! i : Fin 21, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ec2Rep i)) := by
  constructor
  · intro hec
    have hex : ∃ i : Fin 21, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ec2Rep i)) := by
      by_cases hcurled : IsCurled (ZMod 2) A
      · rcases ((classification_twoDim_endoCommutative_curled hdim hcurled).mp hec) with
          ⟨i, hi, _⟩
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        rw [ec2Rep_of_lt i.isLt]
        exact hi
      · have hstraight : IsStraight (ZMod 2) A := hcurled
        rcases ((classification_twoDim_endoCommutative_straight hdim hstraight).mp hec) with
          ⟨i, hi, _⟩
        refine ⟨⟨i.val + 8, by omega⟩, ?_⟩
        rw [ec2Rep_of_ge (by dsimp; omega)]
        have hsub : (⟨(i.val + 8) - 8, by omega⟩ : Fin 13) = i := by ext; dsimp; omega
        rw [hsub]
        exact hi
    rcases hex with ⟨i, hi⟩
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    by_contra hne
    rcases hi with ⟨ψi⟩
    rcases hj with ⟨ψj⟩
    exact not_algEquiv_ec2Rep hne ⟨ψj.symm.trans ψi⟩
  · rintro ⟨i, hφ, _⟩
    by_cases hi : i.val < 8
    · rw [ec2Rep_of_lt hi] at hφ
      rcases hφ with ⟨φ⟩
      have hmem : ecc2Rep ⟨i.val, hi⟩ ∈ ECCAll := by
        generalize (⟨i.val, hi⟩ : Fin 8) = k; fin_cases k <;> decide
      exact (isEndoCommutative_congr φ).mpr (mem_eccAll_isEndoCommutative_and_isCurled hmem).1
    · rw [ec2Rep_of_ge hi] at hφ
      rcases hφ with ⟨φ⟩
      have hmem : ecs2Rep ⟨i.val - 8, by omega⟩ ∈ ECSSet := by
        generalize (⟨i.val - 8, by omega⟩ : Fin 13) = k; fin_cases k <;> decide
      exact (isEndoCommutative_congr φ).mpr (mem_ecsSet_isEndoCommutative_and_isStraight hmem).1

/-! ### 3. Purely Endo-Commutative Algebras and Section 1 Hierarchy Comparison -/

/-- A nonassociative algebra over `F_2` is *purely endo-commutative* (in the sense of Section 1)
if it is endo-commutative without being zeropotent, unital, commutative, or associative. -/
def IsPurelyEndoCommutative (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  IsEndoCommutative A ∧ ¬IsZeropotent A ∧ ¬IsUnitalMul A ∧
    ¬IsCommutativeMul A ∧ ¬IsAssociativeMul A

/-- **Section 1 Curled Purely Endo-Commutative Classification**: Among two-dimensional curled
`F_2`-algebras, only `ECC²₂` and `ECC²₃` are purely endo-commutative. -/
theorem purely_endoCommutative_curled_classification {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    IsPurelyEndoCommutative A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_2) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_3) := by
  rcases curled_special_classification hdim hcurled with ⟨hz, hu, hc, ha⟩
  constructor
  · rintro ⟨hec, hnz, hnu, hnc, hna⟩
    rcases ((classification_twoDim_endoCommutative_curled hdim hcurled).mp hec) with ⟨i, hi, _⟩
    fin_cases i
    · exact absurd (hz.mpr (Or.inl hi)) hnz
    · exact absurd (hz.mpr (Or.inr hi)) hnz
    · exact Or.inl hi
    · exact Or.inr hi
    · exact absurd (ha.mpr (Or.inr (Or.inl hi))) hna
    · exact absurd (ha.mpr (Or.inr (Or.inr (Or.inl hi)))) hna
    · exact absurd (hu.mpr hi) hnu
    · exact absurd (hc.mpr (Or.inr (Or.inr (Or.inr hi)))) hnc
  · rintro (h2 | h3)
    · have hec : IsEndoCommutative A :=
        (classification_twoDim_endoCommutative_curled hdim hcurled).mpr
          ⟨2, h2, fun j hj ↦ by
            by_contra hne
            rcases h2 with ⟨ψ2⟩; rcases hj with ⟨ψj⟩
            exact not_algEquiv_ecc2Rep hne ⟨ψj.symm.trans ψ2⟩⟩
      refine ⟨hec, ?_, ?_, ?_, ?_⟩
      · rw [hz]; rintro (h0 | h1)
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 0) ⟨h2.some.symm.trans h0.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 1) ⟨h2.some.symm.trans h1.some⟩
      · rw [hu]; intro h6
        exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 6) ⟨h2.some.symm.trans h6.some⟩
      · rw [hc]; rintro (h0 | h1 | h6 | h7)
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 0) ⟨h2.some.symm.trans h0.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 1) ⟨h2.some.symm.trans h1.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 6) ⟨h2.some.symm.trans h6.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 7) ⟨h2.some.symm.trans h7.some⟩
      · rw [ha]; rintro (h0 | h4 | h5 | h6)
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 0) ⟨h2.some.symm.trans h0.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 4) ⟨h2.some.symm.trans h4.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 5) ⟨h2.some.symm.trans h5.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (2 : Fin 8) ≠ 6) ⟨h2.some.symm.trans h6.some⟩
    · have hec : IsEndoCommutative A :=
        (classification_twoDim_endoCommutative_curled hdim hcurled).mpr
          ⟨3, h3, fun j hj ↦ by
            by_contra hne
            rcases h3 with ⟨ψ3⟩; rcases hj with ⟨ψj⟩
            exact not_algEquiv_ecc2Rep hne ⟨ψj.symm.trans ψ3⟩⟩
      refine ⟨hec, ?_, ?_, ?_, ?_⟩
      · rw [hz]; rintro (h0 | h1)
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 0) ⟨h3.some.symm.trans h0.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 1) ⟨h3.some.symm.trans h1.some⟩
      · rw [hu]; intro h6
        exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 6) ⟨h3.some.symm.trans h6.some⟩
      · rw [hc]; rintro (h0 | h1 | h6 | h7)
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 0) ⟨h3.some.symm.trans h0.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 1) ⟨h3.some.symm.trans h1.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 6) ⟨h3.some.symm.trans h6.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 7) ⟨h3.some.symm.trans h7.some⟩
      · rw [ha]; rintro (h0 | h4 | h5 | h6)
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 0) ⟨h3.some.symm.trans h0.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 4) ⟨h3.some.symm.trans h4.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 5) ⟨h3.some.symm.trans h5.some⟩
        · exact not_algEquiv_ecc2Rep (by decide : (3 : Fin 8) ≠ 6) ⟨h3.some.symm.trans h6.some⟩

/-- **Section 1 Straight Purely Endo-Commutative Classification**: Among two-dimensional straight
`F_2`-algebras, only `ECS²₁, ECS²₂, ECS²₃, ECS²₄, ECS²₁₂, ECS²₁₃` are purely
endo-commutative. -/
theorem purely_endoCommutative_straight_classification {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2)
    (hstraight : IsStraight (ZMod 2) A) :
    IsPurelyEndoCommutative A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_1) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_2) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_3) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_4) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_12) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_13) := by
  rcases straight_special_classification_corrected hdim hstraight with ⟨hu, hc, _, ha, _⟩
  constructor
  · rintro ⟨hec, _, hnu, hnc, hna⟩
    rcases ((classification_twoDim_endoCommutative_straight hdim hstraight).mp hec) with
      ⟨i, hi, _⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · exact absurd (hc.mpr (Or.inl ⟨4, by decide, by decide, hi⟩)) hnc
    · exact absurd (hc.mpr (Or.inl ⟨5, by decide, by decide, hi⟩)) hnc
    · exact absurd (hu.mpr (Or.inl hi)) hnu
    · exact absurd (ha.mpr (Or.inr (Or.inl hi))) hna
    · exact absurd (hc.mpr (Or.inl ⟨8, by decide, by decide, hi⟩)) hnc
    · exact absurd (ha.mpr (Or.inr (Or.inr (Or.inl hi)))) hna
    · exact absurd (hu.mpr (Or.inr hi)) hnu
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))
  · intro hcases
    have hex : ∃ i ∈ ({0, 1, 2, 3, 11, 12} : Finset (Fin 13)),
        Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ecs2Rep i)) := by
      rcases hcases with h1 | h2 | h3 | h4 | h12 | h13
      · exact ⟨0, by decide, h1⟩
      · exact ⟨1, by decide, h2⟩
      · exact ⟨2, by decide, h3⟩
      · exact ⟨3, by decide, h4⟩
      · exact ⟨11, by decide, h12⟩
      · exact ⟨12, by decide, h13⟩
    rcases hex with ⟨i, hiMem, hi⟩
    have hec : IsEndoCommutative A :=
      (classification_twoDim_endoCommutative_straight hdim hstraight).mpr
        ⟨i, hi, fun j hj ↦ by
          by_contra hne
          rcases hi with ⟨ψi⟩; rcases hj with ⟨ψj⟩
          exact not_algEquiv_ecs2Rep hne ⟨ψj.symm.trans ψi⟩⟩
    refine ⟨hec, ?_, ?_, ?_, ?_⟩
    · intro hz
      rcases (isStraight_iff_exists (ZMod 2) A).mp hstraight with ⟨x, hx⟩
      exact hx 0 (by rw [zero_smul]; exact hz.mul_self_eq_zero x)
    · rw [hu]; rintro (h7 | h11)
      · have hne6 : i ≠ 6 := by intro h; subst h; simp at hiMem
        exact not_algEquiv_ecs2Rep hne6 ⟨hi.some.symm.trans h7.some⟩
      · have hne10 : i ≠ 10 := by intro h; subst h; simp at hiMem
        exact not_algEquiv_ecs2Rep hne10 ⟨hi.some.symm.trans h11.some⟩
    · rw [hc]; rintro (⟨k, hk1, hk2, hk⟩ | ⟨M, hS', ⟨ψM⟩⟩)
      · have hnek : i ≠ k := by
          intro h; subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hiMem
          rcases hiMem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        exact not_algEquiv_ecs2Rep hnek ⟨hi.some.symm.trans hk.some⟩
      · exact not_isEndoCommutative_of_mem_S'CommSet hS' ((isEndoCommutative_congr ψM).mp hec)
    · rw [ha]; rintro (h7 | h8 | h10 | h11)
      · have hne6 : i ≠ 6 := by intro h; subst h; simp at hiMem
        exact not_algEquiv_ecs2Rep hne6 ⟨hi.some.symm.trans h7.some⟩
      · have hne7 : i ≠ 7 := by intro h; subst h; simp at hiMem
        exact not_algEquiv_ecs2Rep hne7 ⟨hi.some.symm.trans h8.some⟩
      · have hne9 : i ≠ 9 := by intro h; subst h; simp at hiMem
        exact not_algEquiv_ecs2Rep hne9 ⟨hi.some.symm.trans h10.some⟩
      · have hne10 : i ≠ 10 := by intro h; subst h; simp at hiMem
        exact not_algEquiv_ecs2Rep hne10 ⟨hi.some.symm.trans h11.some⟩

/-- **Complete Purely Endo-Commutative Classification (Section 1)**: In the family of all
two-dimensional algebras over `F_2`, only the eight pairwise non-isomorphic algebras
`ECC²₂, ECC²₃, ECS²₁, ECS²₂, ECS²₃, ECS²₄, ECS²₁₂, ECS²₁₃` are endo-commutative without being
zeropotent, unital, commutative, or associative. -/
theorem purely_endoCommutative_twoDim_classification {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2) :
    IsPurelyEndoCommutative A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_2) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECC2_3) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_1) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_2) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_3) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_4) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_12) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_13) := by
  by_cases hcurled : IsCurled (ZMod 2) A
  · rw [purely_endoCommutative_curled_classification hdim hcurled]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h | h | h | h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · rcases h with ⟨φ⟩; exfalso; exact (isStraight_ecs2Rep 0) ((isCurled_congr φ).mp hcurled)
      · rcases h with ⟨φ⟩; exfalso; exact (isStraight_ecs2Rep 1) ((isCurled_congr φ).mp hcurled)
      · rcases h with ⟨φ⟩; exfalso; exact (isStraight_ecs2Rep 2) ((isCurled_congr φ).mp hcurled)
      · rcases h with ⟨φ⟩; exfalso; exact (isStraight_ecs2Rep 3) ((isCurled_congr φ).mp hcurled)
      · rcases h with ⟨φ⟩; exfalso; exact (isStraight_ecs2Rep 11) ((isCurled_congr φ).mp hcurled)
      · rcases h with ⟨φ⟩; exfalso; exact (isStraight_ecs2Rep 12) ((isCurled_congr φ).mp hcurled)
  · have hstraight : IsStraight (ZMod 2) A := hcurled
    rw [purely_endoCommutative_straight_classification hdim hstraight]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · rintro (h | h | h | h | h | h | h | h)
      · rcases h with ⟨φ⟩; exfalso; exact hcurled ((isCurled_congr φ.symm).mp (isCurled_ecc2Rep 2))
      · rcases h with ⟨φ⟩; exfalso; exact hcurled ((isCurled_congr φ.symm).mp (isCurled_ecc2Rep 3))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **Section 1 Hierarchy (Curled Case)**: Every unital, commutative, or associative
two-dimensional curled algebra over `F_2` is endo-commutative. -/
theorem curled_special_imp_endoCommutative {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2) (hcurled : IsCurled (ZMod 2) A) :
    (IsUnitalMul A → IsEndoCommutative A) ∧
    (IsCommutativeMul A → IsEndoCommutative A) ∧
    (IsAssociativeMul A → IsEndoCommutative A) := by
  have h := isEndoCommutative_of_curled_of_special hdim hcurled
  exact ⟨fun hu ↦ h (Or.inl hu), fun hc ↦ h (Or.inr (Or.inl hc)),
    fun ha ↦ h (Or.inr (Or.inr ha))⟩

/-- **Section 1 Hierarchy (Straight Unital Case)**: Every unital two-dimensional straight algebra
over `F_2` is endo-commutative. -/
theorem straight_unital_imp_endoCommutative {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2)
    (hstraight : IsStraight (ZMod 2) A) (hu : IsUnitalMul A) :
    IsEndoCommutative A := by
  rcases straight_special_classification_corrected hdim hstraight with ⟨hu_iff, _, _, _, _⟩
  rcases hu_iff.mp hu with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · exact (isEndoCommutative_congr φ).mpr
      (mem_ecsSet_isEndoCommutative_and_isStraight (by decide : ECS2_7 ∈ ECSSet)).1
  · exact (isEndoCommutative_congr φ).mpr
      (mem_ecsSet_isEndoCommutative_and_isStraight (by decide : ECS2_11 ∈ ECSSet)).1

/-- **Section 1 Counterexample (Commutative Straight Non-Endo-Commutative)**: The straight
two-dimensional `F_2`-algebra `S'_1 = S(0, 0, 1, 0, 1, 0)` is commutative and straight, yet
not endo-commutative. -/
theorem isCommutativeMul_and_not_isEndoCommutative_S'1 :
    IsCommutativeMul (AlgOfMat S'1) ∧ IsStraight (ZMod 2) (AlgOfMat S'1) ∧
      ¬IsEndoCommutative (AlgOfMat S'1) :=
  ⟨(isCommutativeMul_straightAlg_iff 0 0 1 0 1 0).mpr (by decide),
   isStraight_straightAlg 0 0 1 0 1 0,
   not_isEndoCommutative_of_mem_S'CommSet (by decide)⟩

/-- **Section 1 Hierarchy (Straight Associative Case, Corrected)**: Every associative
two-dimensional straight algebra over `F_2` is both commutative and endo-commutative. -/
theorem straight_associative_imp_commutative_and_endoCommutative {A : Type*}
    [NonUnitalNonAssocRing A] [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2)
    (hstraight : IsStraight (ZMod 2) A) (ha : IsAssociativeMul A) :
    IsCommutativeMul A ∧ IsEndoCommutative A :=
  (straight_special_classification_corrected hdim hstraight).2.2.2.2 ha

end Papers.arxiv_2211_04015

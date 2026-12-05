module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Tushar Gona, Hitakshi
   Lahrani, "Topologies, Posets and Finite Quandles", arXiv:2209.14518,
   https://arxiv.org/abs/2209.14518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14518.Defs
public import Papers.arxiv_2209_14518.NonConnected
public import Papers.arxiv_2209_14518.Computations34

import Mathlib.Tactic.FinCases

/-!
# Order 5 Finite Quandle and Continuous Poset Computations (Parts II and III)

Formalization of Table 4 Parts II and III (`n = 5`, remaining 11 non-trivial, non-connected
quandles) of Mohamed Elhamdadi, Tushar Gona, and Hitakshi Lahrani, "Topologies, Posets and
Finite Quandles" (`arXiv:2209.14518v1`), under standard Lean axioms:

1. **Order 5, Part II (Table 4 Part II, Rows 1–8)**:
   - Verification of all eight quandles `t4Part2Row1`–`t4Part2Row8` and all valid right- and
     left-continuous posets across all eight rows (fixing the missing leading parenthesis typo on
     Row 4 RC #3 `[(0, 1), (1, 2), (2, 3), (2, 4)]` and missing comma on Row 1 RC #1).
   - Disproof of Row 1 LC #1 `[(0, 1), (1, 2), (3, 4)]` and LC #3 `[(0, 1), (1, 2)]` (while LC #2
     `[(3, 4)]` is valid).
   - Disproof of Row 5 RC #2 `[(0, 1), (1, 3), (1, 4)]` (while RC #1 and RC #3 are valid).
   - Proof of non-existence of nontrivial left-continuous posets on Row 7 (`None`) via
     `no_nontrivial_isLeftContinuousPoset_of_leftMul_separating`.
2. **Order 5, Part III (Table 4 Part III, Rows 1–3)**:
   - Verification of all three quandles `t4Part3Row1`–`t4Part3Row3` and all valid right- and
     left-continuous posets.
   - Disproof of Row 1 LC #1 `[(0, 1), (2, 3)]` and Row 2 LC #1 `[(0, 1), (2, 3)]` (while
     `[(0, 1)]` is valid in both rows).
   - Proof of non-existence of nontrivial left-continuous posets on Row 3 (`None`) via
     `no_nontrivial_isLeftContinuousPoset_of_leftMul_separating`.
-/

@[expose] public section

namespace Papers.arxiv_2209_14518

open scoped Quandles

/-! ### 1. Order 5 Quandles and Posets, Part II (Table 4 Part II, Rows 1–8) -/

section Order5PartII

/-- Multiplication table of `t4Part2Row1`. -/
def t4Part2Row1Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 0 1 1) (f5 1 1 1 0 0) (f5 2 2 2 2 2) (f5 3 3 4 3 3) (f5 4 4 3 4 4)

/-- Multiplication table of `t4Part2Row2`. -/
def t4Part2Row2Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 0 1 1) (f5 1 1 1 2 2) (f5 2 2 2 0 0) (f5 3 3 3 3 3) (f5 4 4 4 4 4)

/-- Multiplication table of `t4Part2Row3`. -/
def t4Part2Row3Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 0 1 2) (f5 1 1 1 2 0) (f5 2 2 2 0 1) (f5 3 3 3 3 3) (f5 4 4 4 4 4)

/-- Multiplication table of `t4Part2Row4`. -/
def t4Part2Row4Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 0 0 0) (f5 1 1 1 1 1) (f5 2 2 2 2 2) (f5 4 4 4 3 3) (f5 3 3 3 4 4)

/-- Multiplication table of `t4Part2Row5`. -/
def t4Part2Row5Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 0 0 0) (f5 1 1 1 2 2) (f5 2 2 2 1 1) (f5 4 4 4 3 3) (f5 3 3 3 4 4)

/-- Multiplication table of `t4Part2Row6`. -/
def t4Part2Row6Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 0 1 1) (f5 1 1 1 2 2) (f5 2 2 2 0 0) (f5 4 4 4 3 3) (f5 3 3 3 4 4)

/-- Multiplication table of `t4Part2Row7`. -/
def t4Part2Row7Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 0 0 0) (f5 1 1 4 2 3) (f5 2 3 2 4 1) (f5 3 4 1 3 2) (f5 4 2 3 1 4)

/-- Multiplication table of `t4Part2Row8`. -/
def t4Part2Row8Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 1 1 1) (f5 1 1 0 0 0) (f5 2 2 2 2 3) (f5 3 3 3 3 2) (f5 4 4 4 4 4)

/-- Order-five quandle `t4Part2Row1`. -/
@[instance_reducible] def t4Part2Row1 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row1Mul rfl

/-- Order-five quandle `t4Part2Row2`. -/
@[instance_reducible] def t4Part2Row2 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row2Mul rfl

/-- Order-five quandle `t4Part2Row3`. -/
@[instance_reducible] def t4Part2Row3 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row3Mul rfl

/-- Order-five quandle `t4Part2Row4`. -/
@[instance_reducible] def t4Part2Row4 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row4Mul rfl

/-- Order-five quandle `t4Part2Row5`. -/
@[instance_reducible] def t4Part2Row5 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row5Mul rfl

/-- Order-five quandle `t4Part2Row6`. -/
@[instance_reducible] def t4Part2Row6 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row6Mul rfl

/-- Order-five quandle `t4Part2Row7`. -/
@[instance_reducible] def t4Part2Row7 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row7Mul rfl

/-- Order-five quandle `t4Part2Row8`. -/
@[instance_reducible] def t4Part2Row8 : Quandle (Fin 5) := quandleOfMul 5 t4Part2Row8Mul rfl

/-- All four right-continuous posets and the valid left-continuous poset `[(3, 4)]` for
`t4Part2Row1`. -/
theorem t4Part2Row1_valid_posets :
    AllRightContinuous t4Part2Row1.toShelf
      [[(0, 2), (1, 2), (2, 3), (2, 4)], [(0, 2), (1, 2)],
       [(2, 3), (2, 4)], [(0, 3), (0, 4), (1, 3), (1, 4)]] ∧
    AllLeftContinuous t4Part2Row1.toShelf [[(3, 4)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- No left-continuous poset on `t4Part2Row1` can satisfy `0 ≤ 2`, since `z = 3` and `z = 4`
force `3 ≤ 4` and `4 ≤ 3`. -/
theorem t4Part2Row1_not_le_zero_two (p : PartialOrder (Fin 5))
    (hp : @IsLeftContinuousPoset (Fin 5) t4Part2Row1.toShelf p) : ¬ p.le 0 2 := fun hle ↦
  absurd (p.le_antisymm _ _ (hp.monotone_qLeftMul 3 hle) (hp.monotone_qLeftMul 4 hle)) (by decide)

/-- Disproof of left-continuity for `((0, 1), (1, 2), (3, 4))` on `t4Part2Row1`: `0 ≤ 2` holds,
whereas `qMul 4 0 = 4` is not below `qMul 4 2 = 3`. -/
theorem t4Part2Row1_lc1_not_leftContinuous :
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part2Row1.toShelf
      (certPoset [(0, 1), (1, 2), (3, 4)] rfl) := by
  let _ := t4Part2Row1
  let p : PartialOrder (Fin 5) := certPoset [(0, 1), (1, 2), (3, 4)] rfl
  let _ := p
  refine not_isLeftContinuousPoset_of_witness (x := (0 : Fin 5)) (y := 2) (z := 4)
    ((certPoset_le_iff _ 0 2).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 4 3).mp hle) (by decide)

/-- Disproof of left-continuity for `((0, 1), (1, 2))` on `t4Part2Row1`: `0 ≤ 2` holds, whereas
`qMul 3 0 = 3` is not below `qMul 3 2 = 4`. -/
theorem t4Part2Row1_lc3_not_leftContinuous :
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part2Row1.toShelf (certPoset [(0, 1), (1, 2)] rfl) := by
  let _ := t4Part2Row1
  let p : PartialOrder (Fin 5) := certPoset [(0, 1), (1, 2)] rfl
  let _ := p
  refine not_isLeftContinuousPoset_of_witness (x := (0 : Fin 5)) (y := 2) (z := 3)
    ((certPoset_le_iff _ 0 2).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 3 4).mp hle) (by decide)

/-- Valid right-continuous and left-continuous posets for `t4Part2Row2`. -/
theorem t4Part2Row2_valid_posets :
    AllRightContinuous t4Part2Row2.toShelf
      [[(0, 3), (1, 3), (2, 3), (3, 4)], [(0, 3), (1, 3), (2, 3)], [(3, 4)]] ∧
    AllLeftContinuous t4Part2Row2.toShelf
      [[(0, 1), (1, 2), (3, 4)], [(3, 4)], [(0, 1), (1, 2)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous and left-continuous posets for `t4Part2Row3`. -/
theorem t4Part2Row3_valid_posets :
    AllRightContinuous t4Part2Row3.toShelf
      [[(0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4)],
       [(0, 3), (1, 3), (2, 3)], [(3, 4)]] ∧
    AllLeftContinuous t4Part2Row3.toShelf [[(0, 1), (1, 2)], [(0, 1)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous and left-continuous posets for `t4Part2Row4`. -/
theorem t4Part2Row4_valid_posets :
    AllRightContinuous t4Part2Row4.toShelf
      [[(0, 1), (0, 2)], [(0, 1), (1, 3), (1, 4)], [(0, 1), (1, 2), (2, 3), (2, 4)]] ∧
    AllLeftContinuous t4Part2Row4.toShelf
      [[(0, 1), (0, 2)], [(0, 1), (1, 2), (3, 4)], [(0, 1), (3, 4)], [(3, 4)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous and left-continuous posets for `t4Part2Row5`. -/
theorem t4Part2Row5_valid_posets :
    AllRightContinuous t4Part2Row5.toShelf
      [[(0, 1), (0, 2)], [(1, 3), (1, 4), (2, 3), (2, 4)]] ∧
    AllLeftContinuous t4Part2Row5.toShelf
      [[(0, 1), (0, 2)], [(0, 1), (1, 2), (3, 4)], [(0, 1), (3, 4)], [(3, 4)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Disproof of right-continuity for `((0, 1), (1, 3), (1, 4))` on `t4Part2Row5`: `0 ≤ 1` holds,
whereas `qMul 0 3 = 0` is not below `qMul 1 3 = 2`. -/
theorem t4Part2Row5_rc2_not_rightContinuous :
    ¬ @IsRightContinuousPoset (Fin 5) t4Part2Row5.toShelf
      (certPoset [(0, 1), (1, 3), (1, 4)] rfl) := by
  let _ := t4Part2Row5
  let p : PartialOrder (Fin 5) := certPoset [(0, 1), (1, 3), (1, 4)] rfl
  let _ := p
  refine not_isRightContinuousPoset_of_witness (x := (0 : Fin 5)) (y := 1) (z := 3)
    ((certPoset_le_iff _ 0 1).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 0 2).mp hle) (by decide)

/-- Valid right-continuous and left-continuous posets for `t4Part2Row6`. -/
theorem t4Part2Row6_valid_posets :
    AllRightContinuous t4Part2Row6.toShelf [[(0, 4), (1, 4), (2, 4), (0, 3), (1, 3), (2, 3)]] ∧
    AllLeftContinuous t4Part2Row6.toShelf
      [[(0, 1), (0, 2)], [(0, 1), (1, 2), (3, 4)], [(0, 1), (3, 4)], [(3, 4)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous poset for `t4Part2Row7`. -/
theorem t4Part2Row7_rc_valid :
    AllRightContinuous t4Part2Row7.toShelf [[(0, 1), (0, 2), (0, 3), (0, 4)]] :=
  allRightContinuous_of_bool _ rfl

/-- Non-existence of any nontrivial left-continuous poset on `t4Part2Row7`, proved by separating
points via left multiplications. -/
theorem t4Part2Row7_no_nontrivial_lc (p : PartialOrder (Fin 5))
    (hp : @IsLeftContinuousPoset (Fin 5) t4Part2Row7.toShelf p) : ∀ x y : Fin 5, ¬ p.lt x y :=
  @no_nontrivial_isLeftContinuousPoset_of_leftMul_separating (Fin 5) t4Part2Row7.toRack _
    (@forall_eq_of_checkLeftMulSeparating 5 t4Part2Row7.toShelf rfl) p hp

/-- Valid right-continuous and left-continuous posets for `t4Part2Row8`. -/
theorem t4Part2Row8_valid_posets :
    AllRightContinuous t4Part2Row8.toShelf
      [[(1, 2), (0, 2), (1, 3), (0, 3), (2, 4), (3, 4)],
       [(1, 4), (0, 4)], [(1, 2), (0, 2), (1, 3), (0, 3)]] ∧
    AllLeftContinuous t4Part2Row8.toShelf [[(0, 1), (2, 3)], [(0, 1)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

end Order5PartII

/-! ### 2. Order 5 Quandles and Posets, Part III (Table 4 Part III, Rows 1–3) -/

section Order5PartIII

/-- Multiplication table of `t4Part3Row1`. -/
def t4Part3Row1Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 1 1 1) (f5 1 1 0 0 0) (f5 2 2 2 4 3) (f5 3 3 4 3 2) (f5 4 4 3 2 4)

/-- Multiplication table of `t4Part3Row2`. -/
def t4Part3Row2Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 1 1 1) (f5 1 1 0 0 0) (f5 2 2 2 2 2) (f5 4 4 4 3 3) (f5 3 3 3 4 4)

/-- Multiplication table of `t4Part3Row3`. -/
def t4Part3Row3Mul : Fin 5 → Fin 5 → Fin 5 :=
  f5 (f5 0 0 1 1 1) (f5 1 1 0 0 0) (f5 3 4 2 4 3) (f5 4 2 4 3 2) (f5 2 3 3 2 4)

/-- Order-five quandle `t4Part3Row1`. -/
@[instance_reducible] def t4Part3Row1 : Quandle (Fin 5) := quandleOfMul 5 t4Part3Row1Mul rfl

/-- Order-five quandle `t4Part3Row2`. -/
@[instance_reducible] def t4Part3Row2 : Quandle (Fin 5) := quandleOfMul 5 t4Part3Row2Mul rfl

/-- Order-five quandle `t4Part3Row3`. -/
@[instance_reducible] def t4Part3Row3 : Quandle (Fin 5) := quandleOfMul 5 t4Part3Row3Mul rfl

/-- Valid right-continuous poset and valid left-continuous poset `[(0, 1)]` for `t4Part3Row1`. -/
theorem t4Part3Row1_valid_posets :
    AllRightContinuous t4Part3Row1.toShelf [[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]] ∧
    AllLeftContinuous t4Part3Row1.toShelf [[(0, 1)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- No left-continuous poset on `t4Part3Row1` can satisfy `2 ≤ 3`, since `z = 4` forces
`3 ≤ 2`. -/
theorem t4Part3Row1_not_le_two_three (p : PartialOrder (Fin 5))
    (hp : @IsLeftContinuousPoset (Fin 5) t4Part3Row1.toShelf p) : ¬ p.le 2 3 := fun hle ↦
  absurd (p.le_antisymm _ _ hle (hp.monotone_qLeftMul 4 hle)) (by decide)

/-- Disproof of left-continuity for `((0, 1), (2, 3))` on `t4Part3Row1`: `2 ≤ 3` holds,
whereas `qMul 3 2 = 4` is not below `qMul 3 3 = 3`. -/
theorem t4Part3Row1_lc1_not_leftContinuous :
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part3Row1.toShelf (certPoset [(0, 1), (2, 3)] rfl) := by
  let _ := t4Part3Row1
  let p : PartialOrder (Fin 5) := certPoset [(0, 1), (2, 3)] rfl
  let _ := p
  refine not_isLeftContinuousPoset_of_witness (x := (2 : Fin 5)) (y := 3) (z := 3)
    ((certPoset_le_iff _ 2 3).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 4 3).mp hle) (by decide)

/-- Valid right-continuous posets and valid left-continuous poset `[(0, 1)]` for
`t4Part3Row2`. -/
theorem t4Part3Row2_valid_posets :
    AllRightContinuous t4Part3Row2.toShelf
      [[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
       [(0, 2), (1, 2)], [(2, 3), (2, 4)], [(0, 3), (0, 4), (1, 3), (1, 4)]] ∧
    AllLeftContinuous t4Part3Row2.toShelf [[(0, 1)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- No left-continuous poset on `t4Part3Row2` can satisfy `2 ≤ 3`, since `z = 3` and `z = 4`
force `4 ≤ 3` and `3 ≤ 4`. -/
theorem t4Part3Row2_not_le_two_three (p : PartialOrder (Fin 5))
    (hp : @IsLeftContinuousPoset (Fin 5) t4Part3Row2.toShelf p) : ¬ p.le 2 3 := fun hle ↦
  absurd (p.le_antisymm _ _ (hp.monotone_qLeftMul 3 hle) (hp.monotone_qLeftMul 4 hle)) (by decide)

/-- Disproof of left-continuity for `((0, 1), (2, 3))` on `t4Part3Row2`: `2 ≤ 3` holds,
whereas `qMul 3 2 = 4` is not below `qMul 3 3 = 3`. -/
theorem t4Part3Row2_lc1_not_leftContinuous :
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part3Row2.toShelf (certPoset [(0, 1), (2, 3)] rfl) := by
  let _ := t4Part3Row2
  let p : PartialOrder (Fin 5) := certPoset [(0, 1), (2, 3)] rfl
  let _ := p
  refine not_isLeftContinuousPoset_of_witness (x := (2 : Fin 5)) (y := 3) (z := 3)
    ((certPoset_le_iff _ 2 3).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 4 3).mp hle) (by decide)

/-- Valid right-continuous poset for `t4Part3Row3`. -/
theorem t4Part3Row3_rc_valid :
    AllRightContinuous t4Part3Row3.toShelf [[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]] :=
  allRightContinuous_of_bool _ rfl

/-- Non-existence of any nontrivial left-continuous poset on `t4Part3Row3`, proved by separating
points via left multiplications. -/
theorem t4Part3Row3_no_nontrivial_lc (p : PartialOrder (Fin 5))
    (hp : @IsLeftContinuousPoset (Fin 5) t4Part3Row3.toShelf p) : ∀ x y : Fin 5, ¬ p.lt x y :=
  @no_nontrivial_isLeftContinuousPoset_of_leftMul_separating (Fin 5) t4Part3Row3.toRack _
    (@forall_eq_of_checkLeftMulSeparating 5 t4Part3Row3.toShelf rfl) p hp

end Order5PartIII

end Papers.arxiv_2209_14518

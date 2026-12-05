module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shudi Liang, Xue-ping Wang, "Constructing
   2-uninorms on bounded lattices by using additive generators", arXiv:2211.17105,
   https://arxiv.org/abs/2211.17105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17105.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Bounded Lattices and Additive Generator Examples

This module constructs the concrete bounded lattices and generator tables used to illustrate
Section 3 of Shudi Liang and Xue-ping Wang, "Constructing 2-uninorms on bounded lattices by using
additive generators" (`arXiv:2211.17105v1`), under standard Lean axioms.

## Main declarations

- **Finite 16-element bounded lattices**: `LatticeL1` and `LatticeL2` with `Lattice`,
  `BoundedOrder`, `DecidableEq`, `Fintype`, and decidable order instances, boundary identities
  (`bot_eq_zero`, `top_eq_one`), order characterizations (`l1_le_iff`, `l2_le_iff`), and
  parameter orderings (`e1_le_a`, `a_le_e2`, `e1_lt_a`, `a_lt_e2`).
- **Finite-lattice generators and operation table**: `eg1Gen`, `eg1TableOp`, and `eg3Gen1` through
  `eg3Gen5`, together with injectivity, strict monotonicity, monotonicity, commutativity of
  `eg1TableOp`, and neutral-element lemmas.
- **Real-indexed bounded lattice**: `Eg2Branch`, `IsInEg2Set`, `Example32Lattice`, `branchOf`,
  `eg2Gen`, named elements (`eg2_x0`, `eg2_x3`, `eg2_x4`, `eg2_x5`, `eg2_x56`, `eg2_x66`,
  `eg2_x291`, `eg2_x7`, `eg2_x9`, `eg2_x10`), `Lattice` and `BoundedOrder` instances,
  comparability/incomparability characterizations, and injectivity/monotonicity of `eg2Gen`.

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
- `\label{FIG:eg1}`: `LatticeL1`, `LatticeL2`.
- `\label{TB:1}`: `eg1Gen`.
- `\label{TB:3}`: `eg1TableOp`.
- `\label{FIG:eg2}`: `Example32Lattice`, `IsInEg2Set`, `Eg2Branch`, `eg2Gen`.
- `\label{TB:5}`–`\label{TB:9}`: `eg3Gen1`, `eg3Gen2`, `eg3Gen3`, `eg3Gen4`, `eg3Gen5`.
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Bitmask helpers for finite bounded lattices -/

/-- Auxiliary loop scanning bit positions `0, ..., n - 1` for the lowest set bit of `m`. -/
def bitFirstAux (n m : Nat) : Nat → Nat
  | 0 => n - 1
  | k + 1 =>
    let idx := n - (k + 1)
    if m.testBit idx then idx else bitFirstAux n m k

/-- Return the smallest index in `Fin n` whose bit is set in `m` (or `n - 1` if none). -/
def firstBitFin {n : Nat} (hn : 0 < n) (m : Nat) : Fin n :=
  ⟨min (bitFirstAux n m n) (n - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩

/-! ### The 16-element bounded lattice `L₁` -/

/-- The 16-element bounded lattice `L₁`. -/
inductive LatticeL1 : Type
  | zero | x1 | x2 | e1 | x3 | x4 | x5 | x6
  | a | x7 | x8 | x9 | e2 | x10 | x11 | one
  deriving DecidableEq, Repr

namespace LatticeL1

/-- Topological index of an element of `LatticeL1` in `Fin 16`. -/
def toFin : LatticeL1 → Fin 16
  | zero => 0  | x1  => 1  | x2  => 2  | e1  => 3  | x3 => 4  | x4  => 5  | x5  => 6  | x6 => 7
  | a    => 8  | x7  => 9  | x8  => 10 | x9  => 11 | e2 => 12 | x10 => 13 | x11 => 14 | one => 15

/-- Element of `LatticeL1` corresponding to an index in `Fin 16`. -/
def ofFin (i : Fin 16) : LatticeL1 :=
  match i.1 with
  | 0  => zero | 1  => x1  | 2  => x2  | 3  => e1  | 4  => x3  | 5  => x4  | 6  => x5  | 7  => x6
  | 8  => a    | 9  => x7  | 10 => x8  | 11 => x9  | 12 => e2  | 13 => x10 | 14 => x11 | _  => one

/-- Equivalence between `LatticeL1` and `Fin 16`. -/
def equivFin : LatticeL1 ≃ Fin 16 where
  toFun := toFin
  invFun := ofFin
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | n + 16 => omega

/-- Single-bit mask of an element of `LatticeL1`. -/
def bit (x : LatticeL1) : Nat := 1 <<< (toFin x).1

/-- Down-set bitmask encoding `{z : LatticeL1 | z ≤ x}`. -/
def downMask (x : LatticeL1) : Nat :=
  let m0  := bit zero;           let m1  := bit x1  ||| m0
  let m2  := bit x2  ||| m1;     let m3  := bit e1  ||| m2
  let m4  := bit x3  ||| m2;     let m5  := bit x4  ||| m3 ||| m4
  let m6  := bit x5  ||| m3;     let m7  := bit x6  ||| m6
  let m8  := bit a   ||| m5 ||| m6
  let m9  := bit x7  ||| m5;     let m10 := bit x8  ||| m4
  let m11 := bit x9  ||| m8 ||| m7
  let m12 := bit e2  ||| m9 ||| m11
  let m13 := bit x10 ||| m12;    let m14 := bit x11 ||| m10 ||| m13
  let m15 := bit one ||| m14
  match x with
  | zero => m0 | x1  => m1  | x2  => m2  | e1  => m3
  | x3   => m4 | x4  => m5  | x5  => m6  | x6  => m7
  | a    => m8 | x7  => m9  | x8  => m10 | x9  => m11
  | e2   => m12 | x10 => m13 | x11 => m14 | one => m15

/-- Up-set bitmask encoding `{z : LatticeL1 | x ≤ z}`. -/
def upMask (x : LatticeL1) : Nat :=
  let u15 := bit one;            let u14 := bit x11 ||| u15
  let u13 := bit x10 ||| u14;    let u12 := bit e2  ||| u13
  let u11 := bit x9  ||| u12;    let u10 := bit x8  ||| u14
  let u9  := bit x7  ||| u12;    let u8  := bit a   ||| u11
  let u7  := bit x6  ||| u11;    let u6  := bit x5  ||| u7 ||| u8
  let u5  := bit x4  ||| u9 ||| u8
  let u4  := bit x3  ||| u5 ||| u10
  let u3  := bit e1  ||| u6 ||| u5
  let u2  := bit x2  ||| u3 ||| u4
  let u1  := bit x1  ||| u2;     let u0  := bit zero ||| u1
  match x with
  | zero => u0 | x1  => u1  | x2  => u2  | e1  => u3
  | x3   => u4 | x4  => u5  | x5  => u6  | x6  => u7
  | a    => u8 | x7  => u9  | x8  => u10 | x9  => u11
  | e2   => u12 | x10 => u13 | x11 => u14 | one => u15

/-- Order relation on `LatticeL1`. -/
def le (x y : LatticeL1) : Prop := (downMask x &&& downMask y) = downMask x

/-- Join operation on `LatticeL1`. -/
def sup (x y : LatticeL1) : LatticeL1 :=
  ofFin (firstBitFin (by decide : 0 < 16) (upMask x &&& upMask y))

/-- Meet operation on `LatticeL1`. -/
def inf (x y : LatticeL1) : LatticeL1 :=
  ofFin ⟨min (Nat.log2 (downMask x &&& downMask y)) 15,
    Nat.lt_succ_of_le (Nat.min_le_right _ 15)⟩

instance : Fintype LatticeL1 where
  elems := Finset.univ.map equivFin.symm.toEmbedding
  complete x := Finset.mem_map.mpr ⟨toFin x, Finset.mem_univ _, equivFin.left_inv x⟩

instance : LE LatticeL1 where le := le

instance : DecidableRel (· ≤ · : LatticeL1 → LatticeL1 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable ((downMask x &&& downMask y) = downMask x))

private lemma log2_downMask (x : LatticeL1) : Nat.log2 (downMask x) = (toFin x).1 := by
  cases x <;> decide

private lemma downMask_injective : Function.Injective downMask := by
  intro x y h
  have hlog := congrArg Nat.log2 h
  rw [log2_downMask, log2_downMask] at hlog
  exact equivFin.injective (Fin.ext hlog)

private lemma le_iff_upMask (x y : LatticeL1) :
    x ≤ y ↔ (upMask x &&& upMask y) = upMask y := by
  revert y; cases x <;> decide

private lemma downMask_inf (x y : LatticeL1) :
    downMask (inf x y) = downMask x &&& downMask y := by
  revert y; cases x <;> decide

private lemma upMask_sup (x y : LatticeL1) :
    upMask (sup x y) = upMask x &&& upMask y := by
  revert y; cases x <;> decide

instance : PartialOrder LatticeL1 where
  le_refl x := Nat.and_self (downMask x)
  le_trans _ _ _ hxy hyz := by
    change (downMask _ &&& downMask _) = downMask _ at hxy hyz ⊢
    rw [← hxy, Nat.and_assoc, hyz, hxy]
  le_antisymm _ _ hxy hyx := by
    change (downMask _ &&& downMask _) = downMask _ at hxy hyx
    exact downMask_injective (by rw [← hxy, Nat.and_comm, hyx])

instance : DecidableRel (· < · : LatticeL1 → LatticeL1 → Prop) :=
  decidableLTOfDecidableLE

instance : Lattice LatticeL1 where
  sup := sup
  inf := inf
  le_sup_left x y := by rw [le_iff_upMask, upMask_sup, ← Nat.and_assoc, Nat.and_self]
  le_sup_right x y := by
    rw [le_iff_upMask, upMask_sup, ← Nat.and_assoc, Nat.and_comm (upMask y) (upMask x),
      Nat.and_assoc, Nat.and_self]
  sup_le x y z hxz hyz := by
    rw [le_iff_upMask] at hxz hyz ⊢
    rw [upMask_sup, Nat.and_assoc, hyz, hxz]
  inf_le_left x y := by
    change (downMask (inf x y) &&& downMask x) = downMask (inf x y)
    rw [downMask_inf, Nat.and_assoc, Nat.and_comm (downMask y) (downMask x),
      ← Nat.and_assoc, Nat.and_self]
  inf_le_right x y := by
    change (downMask (inf x y) &&& downMask y) = downMask (inf x y)
    rw [downMask_inf, Nat.and_assoc, Nat.and_self]
  le_inf x y z hxy hxz := by
    change (downMask x &&& downMask (inf y z)) = downMask x
    change (downMask x &&& downMask y) = downMask x at hxy
    change (downMask x &&& downMask z) = downMask x at hxz
    rw [downMask_inf, ← Nat.and_assoc, hxy, hxz]

instance : BoundedOrder LatticeL1 where
  top := one
  bot := zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- The bottom element of `LatticeL1` is `LatticeL1.zero`. -/
@[simp] lemma bot_eq_zero : (⊥ : LatticeL1) = zero := rfl

/-- The top element of `LatticeL1` is `LatticeL1.one`. -/
@[simp] lemma top_eq_one : (⊤ : LatticeL1) = one := rfl

/-- Characterization of the order relation on `LatticeL1` via down-set bitmasks. -/
lemma le_iff (x y : LatticeL1) : x ≤ y ↔ (downMask x &&& downMask y) = downMask x := Iff.rfl

/-- Characterization of the order relation on `LatticeL1` via bit testing. -/
lemma le_iff_testBit (x y : LatticeL1) : x ≤ y ↔ (downMask y).testBit (toFin x).1 = true := by
  revert y; cases x <;> decide

/-- Characterization of the strict order on `LatticeL1`. -/
lemma lt_iff (x y : LatticeL1) : x < y ↔ (downMask x &&& downMask y) = downMask x ∧ x ≠ y := by
  rw [lt_iff_le_and_ne, le_iff]

/-- In `LatticeL1`, `e₁ ≤ a`. -/
lemma e1_le_a : e1 ≤ a := by decide

/-- In `LatticeL1`, `a ≤ e₂`. -/
lemma a_le_e2 : a ≤ e2 := by decide

/-- In `LatticeL1`, `e₁ < a`. -/
lemma e1_lt_a : e1 < a := by decide

/-- In `LatticeL1`, `a < e₂`. -/
lemma a_lt_e2 : a < e2 := by decide

end LatticeL1

/-- Order characterization on `LatticeL1`. -/
lemma l1_le_iff (x y : LatticeL1) :
    x ≤ y ↔ (LatticeL1.downMask x &&& LatticeL1.downMask y) = LatticeL1.downMask x :=
  LatticeL1.le_iff x y

/-! ### The 16-element bounded lattice `L₂` -/

/-- The 16-element bounded lattice `L₂` differing from `L₁` in that `x₈` covers `x₁` instead of
`x₃`. -/
inductive LatticeL2 : Type
  | zero | x1 | x2 | e1 | x3 | x4 | x5 | x6
  | a | x7 | x8 | x9 | e2 | x10 | x11 | one
  deriving DecidableEq, Repr

namespace LatticeL2

/-- Topological index of an element of `LatticeL2` in `Fin 16`. -/
def toFin : LatticeL2 → Fin 16
  | zero => 0  | x1  => 1  | x2  => 2  | e1  => 3  | x3 => 4  | x4  => 5  | x5  => 6  | x6 => 7
  | a    => 8  | x7  => 9  | x8  => 10 | x9  => 11 | e2 => 12 | x10 => 13 | x11 => 14 | one => 15

/-- Element of `LatticeL2` corresponding to an index in `Fin 16`. -/
def ofFin (i : Fin 16) : LatticeL2 :=
  match i.1 with
  | 0  => zero | 1  => x1  | 2  => x2  | 3  => e1  | 4  => x3  | 5  => x4  | 6  => x5  | 7  => x6
  | 8  => a    | 9  => x7  | 10 => x8  | 11 => x9  | 12 => e2  | 13 => x10 | 14 => x11 | _  => one

/-- Equivalence between `LatticeL2` and `Fin 16`. -/
def equivFin : LatticeL2 ≃ Fin 16 where
  toFun := toFin
  invFun := ofFin
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | n + 16 => omega

/-- Single-bit mask of an element of `LatticeL2`. -/
def bit (x : LatticeL2) : Nat := 1 <<< (toFin x).1

/-- Down-set bitmask encoding `{z : LatticeL2 | z ≤ x}`. -/
def downMask (x : LatticeL2) : Nat :=
  let m0  := bit zero;           let m1  := bit x1  ||| m0
  let m2  := bit x2  ||| m1;     let m3  := bit e1  ||| m2
  let m4  := bit x3  ||| m2;     let m5  := bit x4  ||| m3 ||| m4
  let m6  := bit x5  ||| m3;     let m7  := bit x6  ||| m6
  let m8  := bit a   ||| m5 ||| m6
  let m9  := bit x7  ||| m5;     let m10 := bit x8  ||| m1
  let m11 := bit x9  ||| m8 ||| m7
  let m12 := bit e2  ||| m9 ||| m11
  let m13 := bit x10 ||| m12;    let m14 := bit x11 ||| m10 ||| m13
  let m15 := bit one ||| m14
  match x with
  | zero => m0 | x1  => m1  | x2  => m2  | e1  => m3
  | x3   => m4 | x4  => m5  | x5  => m6  | x6  => m7
  | a    => m8 | x7  => m9  | x8  => m10 | x9  => m11
  | e2   => m12 | x10 => m13 | x11 => m14 | one => m15

/-- Up-set bitmask encoding `{z : LatticeL2 | x ≤ z}`. -/
def upMask (x : LatticeL2) : Nat :=
  let u15 := bit one;            let u14 := bit x11 ||| u15
  let u13 := bit x10 ||| u14;    let u12 := bit e2  ||| u13
  let u11 := bit x9  ||| u12;    let u10 := bit x8  ||| u14
  let u9  := bit x7  ||| u12;    let u8  := bit a   ||| u11
  let u7  := bit x6  ||| u11;    let u6  := bit x5  ||| u7 ||| u8
  let u5  := bit x4  ||| u9 ||| u8
  let u4  := bit x3  ||| u5;     let u3  := bit e1  ||| u6 ||| u5
  let u2  := bit x2  ||| u3 ||| u4
  let u1  := bit x1  ||| u2 ||| u10
  let u0  := bit zero ||| u1
  match x with
  | zero => u0 | x1  => u1  | x2  => u2  | e1  => u3
  | x3   => u4 | x4  => u5  | x5  => u6  | x6  => u7
  | a    => u8 | x7  => u9  | x8  => u10 | x9  => u11
  | e2   => u12 | x10 => u13 | x11 => u14 | one => u15

/-- Order relation on `LatticeL2`. -/
def le (x y : LatticeL2) : Prop := (downMask x &&& downMask y) = downMask x

/-- Join operation on `LatticeL2`. -/
def sup (x y : LatticeL2) : LatticeL2 :=
  ofFin (firstBitFin (by decide : 0 < 16) (upMask x &&& upMask y))

/-- Meet operation on `LatticeL2`. -/
def inf (x y : LatticeL2) : LatticeL2 :=
  ofFin ⟨min (Nat.log2 (downMask x &&& downMask y)) 15,
    Nat.lt_succ_of_le (Nat.min_le_right _ 15)⟩

instance : Fintype LatticeL2 where
  elems := Finset.univ.map equivFin.symm.toEmbedding
  complete x := Finset.mem_map.mpr ⟨toFin x, Finset.mem_univ _, equivFin.left_inv x⟩

instance : LE LatticeL2 where le := le

instance : DecidableRel (· ≤ · : LatticeL2 → LatticeL2 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable ((downMask x &&& downMask y) = downMask x))

private lemma log2_downMask (x : LatticeL2) : Nat.log2 (downMask x) = (toFin x).1 := by
  cases x <;> decide

private lemma downMask_injective : Function.Injective downMask := by
  intro x y h
  have hlog := congrArg Nat.log2 h
  rw [log2_downMask, log2_downMask] at hlog
  exact equivFin.injective (Fin.ext hlog)

private lemma le_iff_upMask (x y : LatticeL2) :
    x ≤ y ↔ (upMask x &&& upMask y) = upMask y := by
  revert y; cases x <;> decide

private lemma downMask_inf (x y : LatticeL2) :
    downMask (inf x y) = downMask x &&& downMask y := by
  revert y; cases x <;> decide

private lemma upMask_sup (x y : LatticeL2) :
    upMask (sup x y) = upMask x &&& upMask y := by
  revert y; cases x <;> decide

instance : PartialOrder LatticeL2 where
  le_refl x := Nat.and_self (downMask x)
  le_trans _ _ _ hxy hyz := by
    change (downMask _ &&& downMask _) = downMask _ at hxy hyz ⊢
    rw [← hxy, Nat.and_assoc, hyz, hxy]
  le_antisymm _ _ hxy hyx := by
    change (downMask _ &&& downMask _) = downMask _ at hxy hyx
    exact downMask_injective (by rw [← hxy, Nat.and_comm, hyx])

instance : DecidableRel (· < · : LatticeL2 → LatticeL2 → Prop) :=
  decidableLTOfDecidableLE

instance : Lattice LatticeL2 where
  sup := sup
  inf := inf
  le_sup_left x y := by rw [le_iff_upMask, upMask_sup, ← Nat.and_assoc, Nat.and_self]
  le_sup_right x y := by
    rw [le_iff_upMask, upMask_sup, ← Nat.and_assoc, Nat.and_comm (upMask y) (upMask x),
      Nat.and_assoc, Nat.and_self]
  sup_le x y z hxz hyz := by
    rw [le_iff_upMask] at hxz hyz ⊢
    rw [upMask_sup, Nat.and_assoc, hyz, hxz]
  inf_le_left x y := by
    change (downMask (inf x y) &&& downMask x) = downMask (inf x y)
    rw [downMask_inf, Nat.and_assoc, Nat.and_comm (downMask y) (downMask x),
      ← Nat.and_assoc, Nat.and_self]
  inf_le_right x y := by
    change (downMask (inf x y) &&& downMask y) = downMask (inf x y)
    rw [downMask_inf, Nat.and_assoc, Nat.and_self]
  le_inf x y z hxy hxz := by
    change (downMask x &&& downMask (inf y z)) = downMask x
    change (downMask x &&& downMask y) = downMask x at hxy
    change (downMask x &&& downMask z) = downMask x at hxz
    rw [downMask_inf, ← Nat.and_assoc, hxy, hxz]

instance : BoundedOrder LatticeL2 where
  top := one
  bot := zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- The bottom element of `LatticeL2` is `LatticeL2.zero`. -/
@[simp] lemma bot_eq_zero : (⊥ : LatticeL2) = zero := rfl

/-- The top element of `LatticeL2` is `LatticeL2.one`. -/
@[simp] lemma top_eq_one : (⊤ : LatticeL2) = one := rfl

/-- Characterization of the order relation on `LatticeL2` via down-set bitmasks. -/
lemma le_iff (x y : LatticeL2) : x ≤ y ↔ (downMask x &&& downMask y) = downMask x := Iff.rfl

/-- Characterization of the order relation on `LatticeL2` via bit testing. -/
lemma le_iff_testBit (x y : LatticeL2) : x ≤ y ↔ (downMask y).testBit (toFin x).1 = true := by
  revert y; cases x <;> decide

/-- Characterization of the strict order on `LatticeL2`. -/
lemma lt_iff (x y : LatticeL2) : x < y ↔ (downMask x &&& downMask y) = downMask x ∧ x ≠ y := by
  rw [lt_iff_le_and_ne, le_iff]

/-- In `LatticeL2`, `e₁ ≤ a`. -/
lemma e1_le_a : e1 ≤ a := by decide

/-- In `LatticeL2`, `a ≤ e₂`. -/
lemma a_le_e2 : a ≤ e2 := by decide

/-- In `LatticeL2`, `e₁ < a`. -/
lemma e1_lt_a : e1 < a := by decide

/-- In `LatticeL2`, `a < e₂`. -/
lemma a_lt_e2 : a < e2 := by decide

end LatticeL2

/-- Order characterization on `LatticeL2`. -/
lemma l2_le_iff (x y : LatticeL2) :
    x ≤ y ↔ (LatticeL2.downMask x &&& LatticeL2.downMask y) = LatticeL2.downMask x :=
  LatticeL2.le_iff x y

/-! ### Finite-lattice generators and explicit 2-uninorm table -/

private lemma l1_inj_of_int {f : LatticeL1 → EReal} {g : LatticeL1 → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) (hg : ∀ x y, g x = g y → x = y) :
    Function.Injective f := by
  intro x y h
  rw [hfg, hfg, EReal.coe_eq_coe_iff, Int.cast_inj] at h
  exact hg x y h

private lemma l1_strictMono_of_int {f : LatticeL1 → EReal} {g : LatticeL1 → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) (hg : ∀ x y, x < y → g x < g y) :
    StrictMono f := by
  intro x y hxy
  rw [hfg, hfg, EReal.coe_lt_coe_iff, Int.cast_lt]
  exact hg x y hxy

private lemma l2_inj_of_int {f : LatticeL2 → EReal} {g : LatticeL2 → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) (hg : ∀ x y, g x = g y → x = y) :
    Function.Injective f := by
  intro x y h
  rw [hfg, hfg, EReal.coe_eq_coe_iff, Int.cast_inj] at h
  exact hg x y h

private lemma l2_strictMono_of_int {f : LatticeL2 → EReal} {g : LatticeL2 → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) (hg : ∀ x y, x < y → g x < g y) :
    StrictMono f := by
  intro x y hxy
  rw [hfg, hfg, EReal.coe_lt_coe_iff, Int.cast_lt]
  exact hg x y hxy

/-- Additive generator `f : LatticeL1 → EReal` in the first finite example. -/
noncomputable def eg1Gen : LatticeL1 → EReal
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 12 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private def eg1GenInt : LatticeL1 → ℤ
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 12 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private lemma eg1Gen_eq_coe (x : LatticeL1) : eg1Gen x = ((eg1GenInt x : ℝ) : EReal) := by
  cases x <;> simp [eg1Gen, eg1GenInt] <;> norm_cast

/-- Injectivity of `eg1Gen`. -/
lemma eg1Gen_injective : Function.Injective eg1Gen :=
  l1_inj_of_int eg1Gen_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Strict monotonicity of `eg1Gen`. -/
lemma eg1Gen_strictMono : StrictMono eg1Gen :=
  l1_strictMono_of_int eg1Gen_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Monotonicity of `eg1Gen`. -/
lemma eg1Gen_monotone : Monotone eg1Gen := eg1Gen_strictMono.monotone

/-- Explicit binary operation on `LatticeL1` defined by the 16×16 2-uninorm table. -/
def eg1TableOp : LatticeL1 → LatticeL1 → LatticeL1
  | .zero, _ => .zero
  | .x1, .zero | .x1, .x1 | .x1, .x2 => .zero | .x1, _ => .x1
  | .x2, .zero | .x2, .x1 => .zero | .x2, .x2 => .x1 | .x2, _ => .x2
  | .x3, .zero => .zero | .x3, .x1 => .x1 | .x3, .x2 => .x2
  | .x3, .x3 => .x4 | .x3, .e1 => .x3 | .x3, _ => .a
  | .x4, .zero => .zero | .x4, .x1 => .x1 | .x4, .x2 => .x2 | .x4, .e1 => .x4 | .x4, _ => .a
  | .e1, .zero => .zero | .e1, .x1 => .x1 | .e1, .x2 => .x2 | .e1, .x3 => .x3
  | .e1, .x4 => .x4 | .e1, .e1 => .e1 | .e1, .x5 => .x5 | .e1, _ => .a
  | .x5, .zero => .zero | .x5, .x1 => .x1 | .x5, .x2 => .x2 | .x5, .e1 => .x5 | .x5, _ => .a
  | .x6, .zero => .zero | .x6, .x1 => .x1 | .x6, .x2 => .x2 | .x6, _ => .a
  | .a, .zero => .zero | .a, .x1 => .x1 | .a, .x2 => .x2 | .a, _ => .a
  | .x7, .zero => .zero | .x7, .x1 => .x1 | .x7, .x2 => .x2 | .x7, _ => .a
  | .x8, .zero => .zero | .x8, .x1 => .x1 | .x8, .x2 => .x2 | .x8, _ => .a
  | .x9, .zero => .zero | .x9, .x1 => .x1 | .x9, .x2 => .x2
  | .x9, .x9 | .x9, .e2 => .x9 | .x9, .x10 => .x10 | .x9, .x11 => .x11
  | .x9, .one => .one | .x9, _ => .a
  | .e2, .zero => .zero | .e2, .x1 => .x1 | .e2, .x2 => .x2 | .e2, .x9 => .x9
  | .e2, .e2 => .e2 | .e2, .x10 => .x10 | .e2, .x11 => .x11 | .e2, .one => .one | .e2, _ => .a
  | .x10, .zero => .zero | .x10, .x1 => .x1 | .x10, .x2 => .x2
  | .x10, .x9 | .x10, .e2 | .x10, .x10 => .x10 | .x10, .x11 => .x11
  | .x10, .one => .one | .x10, _ => .a
  | .x11, .zero => .zero | .x11, .x1 => .x1 | .x11, .x2 => .x2
  | .x11, .x9 | .x11, .e2 | .x11, .x10 | .x11, .x11 => .x11 | .x11, .one => .one | .x11, _ => .a
  | .one, .zero => .zero | .one, .x1 => .x1 | .one, .x2 => .x2
  | .one, .x9 | .one, .e2 | .one, .x10 | .one, .x11 | .one, .one => .one | .one, _ => .a

/-- Commutativity of `eg1TableOp`. -/
lemma eg1TableOp_comm (x y : LatticeL1) : eg1TableOp x y = eg1TableOp y x := by
  revert y; cases x <;> decide

/-- Neutral element `e₁` on `{x : LatticeL1 | x ≤ a}` for `eg1TableOp`. -/
lemma eg1TableOp_neutral_left_of_le {x : LatticeL1} (hx : x ≤ LatticeL1.a) :
    eg1TableOp .e1 x = x := by
  revert hx; cases x <;> decide

/-- Neutral element `e₂` on `{x : LatticeL1 | a ≤ x}` for `eg1TableOp`. -/
lemma eg1TableOp_neutral_left_of_ge {x : LatticeL1} (hx : LatticeL1.a ≤ x) :
    eg1TableOp .e2 x = x := by
  revert hx; cases x <;> decide

/-- First counterexample function `f₁ : LatticeL1 → EReal` violating closure condition (i). -/
noncomputable def eg3Gen1 : LatticeL1 → EReal
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 10 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private def eg3Gen1Int : LatticeL1 → ℤ
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 10 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private lemma eg3Gen1_eq_coe (x : LatticeL1) : eg3Gen1 x = ((eg3Gen1Int x : ℝ) : EReal) := by
  cases x <;> simp [eg3Gen1, eg3Gen1Int] <;> norm_cast

/-- Injectivity of `eg3Gen1`. -/
lemma eg3Gen1_injective : Function.Injective eg3Gen1 :=
  l1_inj_of_int eg3Gen1_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Strict monotonicity of `eg3Gen1`. -/
lemma eg3Gen1_strictMono : StrictMono eg3Gen1 :=
  l1_strictMono_of_int eg3Gen1_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Monotonicity of `eg3Gen1`. -/
lemma eg3Gen1_monotone : Monotone eg3Gen1 := eg3Gen1_strictMono.monotone

/-- Second counterexample function `f₂ : LatticeL1 → EReal` violating common-summand
comparability condition (ii). -/
noncomputable def eg3Gen2 : LatticeL1 → EReal
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 9  | .x5  => 12 | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private def eg3Gen2Int : LatticeL1 → ℤ
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 9  | .x5  => 12 | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private lemma eg3Gen2_eq_coe (x : LatticeL1) : eg3Gen2 x = ((eg3Gen2Int x : ℝ) : EReal) := by
  cases x <;> simp [eg3Gen2, eg3Gen2Int] <;> norm_cast

/-- Injectivity of `eg3Gen2`. -/
lemma eg3Gen2_injective : Function.Injective eg3Gen2 :=
  l1_inj_of_int eg3Gen2_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Strict monotonicity of `eg3Gen2`. -/
lemma eg3Gen2_strictMono : StrictMono eg3Gen2 :=
  l1_strictMono_of_int eg3Gen2_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Monotonicity of `eg3Gen2`. -/
lemma eg3Gen2_monotone : Monotone eg3Gen2 := eg3Gen2_strictMono.monotone

/-- Third counterexample function `f₃ : LatticeL2 → EReal` violating mixed-sign comparability
condition (iii). -/
noncomputable def eg3Gen3 : LatticeL2 → EReal
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 12 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private def eg3Gen3Int : LatticeL2 → ℤ
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 12 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private lemma eg3Gen3_eq_coe (x : LatticeL2) : eg3Gen3 x = ((eg3Gen3Int x : ℝ) : EReal) := by
  cases x <;> simp [eg3Gen3, eg3Gen3Int] <;> norm_cast

/-- Injectivity of `eg3Gen3`. -/
lemma eg3Gen3_injective : Function.Injective eg3Gen3 :=
  l2_inj_of_int eg3Gen3_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Strict monotonicity of `eg3Gen3`. -/
lemma eg3Gen3_strictMono : StrictMono eg3Gen3 :=
  l2_strictMono_of_int eg3Gen3_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Monotonicity of `eg3Gen3`. -/
lemma eg3Gen3_monotone : Monotone eg3Gen3 := eg3Gen3_strictMono.monotone

/-- Fourth counterexample function `f₄ : LatticeL1 → EReal` violating upper comparability
condition (iv). -/
noncomputable def eg3Gen4 : LatticeL1 → EReal
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 12 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 19 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private def eg3Gen4Int : LatticeL1 → ℤ
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 6   | .x4  => 12 | .x5  => 9  | .x6  => 14
  | .a    => 15  | .x7  => 13 | .x8  => 19 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private lemma eg3Gen4_eq_coe (x : LatticeL1) : eg3Gen4 x = ((eg3Gen4Int x : ℝ) : EReal) := by
  cases x <;> simp [eg3Gen4, eg3Gen4Int] <;> norm_cast

/-- Injectivity of `eg3Gen4`. -/
lemma eg3Gen4_injective : Function.Injective eg3Gen4 :=
  l1_inj_of_int eg3Gen4_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Strict monotonicity of `eg3Gen4`. -/
lemma eg3Gen4_strictMono : StrictMono eg3Gen4 :=
  l1_strictMono_of_int eg3Gen4_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Monotonicity of `eg3Gen4`. -/
lemma eg3Gen4_monotone : Monotone eg3Gen4 := eg3Gen4_strictMono.monotone

/-- Fifth counterexample function `f₅ : LatticeL1 → EReal` violating sum comparability with `a`
condition (v). -/
noncomputable def eg3Gen5 : LatticeL1 → EReal
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 9   | .x4  => 13 | .x5  => 6  | .x6  => 12
  | .a    => 15  | .x7  => 14 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private def eg3Gen5Int : LatticeL1 → ℤ
  | .zero => -11 | .x1  => -8 | .x2  => -4 | .e1  => 0
  | .x3   => 9   | .x4  => 13 | .x5  => 6  | .x6  => 12
  | .a    => 15  | .x7  => 14 | .x8  => 11 | .x9  => 17
  | .e2   => 18  | .x10 => 20 | .x11 => 22 | .one => 24

private lemma eg3Gen5_eq_coe (x : LatticeL1) : eg3Gen5 x = ((eg3Gen5Int x : ℝ) : EReal) := by
  cases x <;> simp [eg3Gen5, eg3Gen5Int] <;> norm_cast

/-- Injectivity of `eg3Gen5`. -/
lemma eg3Gen5_injective : Function.Injective eg3Gen5 :=
  l1_inj_of_int eg3Gen5_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Strict monotonicity of `eg3Gen5`. -/
lemma eg3Gen5_strictMono : StrictMono eg3Gen5 :=
  l1_strictMono_of_int eg3Gen5_eq_coe (fun x y h ↦ by revert y h; cases x <;> decide)

/-- Monotonicity of `eg3Gen5`. -/
lemma eg3Gen5_monotone : Monotone eg3Gen5 := eg3Gen5_strictMono.monotone

/-! ### The infinite real-indexed bounded lattice -/

/-- The 20 disjoint real intervals/singletons forming the branches of the real-indexed lattice. -/
inductive Eg2Branch : Type
  | B | CL | LL | LLi | RL | RLi | RLo | LLo | P3 | P4
  | P5 | CU | RUo | LU | P579 | LUo | C69 | P9 | C99 | T
  deriving DecidableEq, Repr

namespace Eg2Branch

/-- Topological index of a branch in `Fin 20`. -/
def toFin : Eg2Branch → Fin 20
  | B    => 0  | CL   => 1  | LL  => 2  | LLi  => 3  | RL  => 4
  | RLi  => 5  | RLo  => 6  | LLo => 7  | P3   => 8  | P4  => 9
  | P5   => 10 | CU   => 11 | RUo => 12 | LU   => 13 | P579 => 14
  | LUo  => 15 | C69  => 16 | P9  => 17 | C99  => 18 | T   => 19

/-- Branch corresponding to a topological index in `Fin 20`. -/
def ofFin (i : Fin 20) : Eg2Branch :=
  match i.1 with
  | 0  => B    | 1  => CL   | 2  => LL  | 3  => LLi | 4  => RL
  | 5  => RLi  | 6  => RLo  | 7  => LLo | 8  => P3  | 9  => P4
  | 10 => P5   | 11 => CU   | 12 => RUo | 13 => LU  | 14 => P579
  | 15 => LUo  | 16 => C69  | 17 => P9  | 18 => C99 | _  => T

/-- Equivalence between `Eg2Branch` and `Fin 20`. -/
def equivFin : Eg2Branch ≃ Fin 20 where
  toFun := toFin
  invFun := ofFin
  left_inv b := by cases b <;> rfl
  right_inv i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
    | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
    | n + 20 => omega

/-- Single-bit mask of a branch. -/
def bit (b : Eg2Branch) : Nat := 1 <<< (toFin b).1

/-- Down-set bitmask encoding `{c : Eg2Branch | c ≤ b}`. -/
def downMask (b : Eg2Branch) : Nat :=
  let m0  := bit B;                    let m1  := bit CL   ||| m0
  let m2  := bit LL   ||| m0;          let m3  := bit LLi  ||| m2
  let m4  := bit RL   ||| m0;          let m5  := bit RLi  ||| m4
  let m6  := bit RLo  ||| m4;          let m7  := bit LLo  ||| m2
  let m8  := bit P3   ||| m1 ||| m3 ||| m5
  let m9  := bit P4   ||| m8;          let m10 := bit P5   ||| m9  ||| m6 ||| m7
  let m11 := bit CU   ||| m10;         let m12 := bit RUo  ||| m10
  let m13 := bit LU   ||| m10;         let m14 := bit P579 ||| m11 ||| m13
  let m15 := bit LUo  ||| m13;         let m16 := bit C69  ||| m14
  let m17 := bit P9   ||| m16 ||| m15; let m18 := bit C99  ||| m17
  let m19 := bit T    ||| m18 ||| m12
  match b with
  | B    => m0  | CL   => m1  | LL  => m2  | LLi  => m3  | RL  => m4
  | RLi  => m5  | RLo  => m6  | LLo => m7  | P3   => m8  | P4  => m9
  | P5   => m10 | CU   => m11 | RUo => m12 | LU   => m13 | P579 => m14
  | LUo  => m15 | C69  => m16 | P9  => m17 | C99  => m18 | T   => m19

/-- Up-set bitmask encoding `{c : Eg2Branch | b ≤ c}`. -/
def upMask (b : Eg2Branch) : Nat :=
  let u19 := bit T;                    let u18 := bit C99  ||| u19
  let u17 := bit P9   ||| u18;         let u16 := bit C69  ||| u17
  let u15 := bit LUo  ||| u17;         let u14 := bit P579 ||| u16
  let u13 := bit LU   ||| u14 ||| u15; let u12 := bit RUo  ||| u19
  let u11 := bit CU   ||| u14;         let u10 := bit P5   ||| u11 ||| u12 ||| u13
  let u9  := bit P4   ||| u10;         let u8  := bit P3   ||| u9
  let u7  := bit LLo  ||| u10;         let u6  := bit RLo  ||| u10
  let u5  := bit RLi  ||| u8;          let u4  := bit RL   ||| u5  ||| u6
  let u3  := bit LLi  ||| u8;          let u2  := bit LL   ||| u3  ||| u7
  let u1  := bit CL   ||| u8;          let u0  := bit B    ||| u1  ||| u2  ||| u4
  match b with
  | B    => u0  | CL   => u1  | LL  => u2  | LLi  => u3  | RL  => u4
  | RLi  => u5  | RLo  => u6  | LLo => u7  | P3   => u8  | P4  => u9
  | P5   => u10 | CU   => u11 | RUo => u12 | LU   => u13 | P579 => u14
  | LUo  => u15 | C69  => u16 | P9  => u17 | C99  => u18 | T   => u19

/-- Order relation on `Eg2Branch`. -/
def le (b₁ b₂ : Eg2Branch) : Prop := (downMask b₁ &&& downMask b₂) = downMask b₁

/-- Join operation on `Eg2Branch`. -/
def join (b₁ b₂ : Eg2Branch) : Eg2Branch :=
  ofFin (firstBitFin (by decide : 0 < 20) (upMask b₁ &&& upMask b₂))

/-- Meet operation on `Eg2Branch`. -/
def meet (b₁ b₂ : Eg2Branch) : Eg2Branch :=
  ofFin ⟨min (Nat.log2 (downMask b₁ &&& downMask b₂)) 19,
    Nat.lt_succ_of_le (Nat.min_le_right _ 19)⟩

instance : Fintype Eg2Branch where
  elems := Finset.univ.map equivFin.symm.toEmbedding
  complete b := Finset.mem_map.mpr ⟨toFin b, Finset.mem_univ _, equivFin.left_inv b⟩

instance : LE Eg2Branch where le := le

instance : DecidableRel (· ≤ · : Eg2Branch → Eg2Branch → Prop) :=
  fun b₁ b₂ ↦ inferInstanceAs (Decidable ((downMask b₁ &&& downMask b₂) = downMask b₁))

private lemma log2_downMask (b : Eg2Branch) : Nat.log2 (downMask b) = (toFin b).1 := by
  cases b <;> decide

private lemma downMask_injective : Function.Injective downMask := by
  intro b₁ b₂ h
  have hlog := congrArg Nat.log2 h
  rw [log2_downMask, log2_downMask] at hlog
  exact equivFin.injective (Fin.ext hlog)

private lemma le_iff_upMask (b₁ b₂ : Eg2Branch) :
    b₁ ≤ b₂ ↔ (upMask b₁ &&& upMask b₂) = upMask b₂ := by revert b₂; cases b₁ <;> decide

private lemma downMask_meet (b₁ b₂ : Eg2Branch) :
    downMask (meet b₁ b₂) = downMask b₁ &&& downMask b₂ := by revert b₂; cases b₁ <;> decide

private lemma upMask_join (b₁ b₂ : Eg2Branch) :
    upMask (join b₁ b₂) = upMask b₁ &&& upMask b₂ := by revert b₂; cases b₁ <;> decide

instance : PartialOrder Eg2Branch where
  le_refl b := Nat.and_self (downMask b)
  le_trans _ _ _ h₁₂ h₂₃ := by
    change (downMask _ &&& downMask _) = downMask _ at h₁₂ h₂₃ ⊢
    rw [← h₁₂, Nat.and_assoc, h₂₃, h₁₂]
  le_antisymm _ _ h₁₂ h₂₁ := by
    change (downMask _ &&& downMask _) = downMask _ at h₁₂ h₂₁
    exact downMask_injective (by rw [← h₁₂, Nat.and_comm, h₂₁])

instance : DecidableRel (· < · : Eg2Branch → Eg2Branch → Prop) := decidableLTOfDecidableLE

instance : Lattice Eg2Branch where
  sup := join
  inf := meet
  le_sup_left b₁ b₂ := by rw [le_iff_upMask, upMask_join, ← Nat.and_assoc, Nat.and_self]
  le_sup_right b₁ b₂ := by
    rw [le_iff_upMask, upMask_join, ← Nat.and_assoc, Nat.and_comm (upMask b₂) (upMask b₁),
      Nat.and_assoc, Nat.and_self]
  sup_le b₁ b₂ b₃ h₁₃ h₂₃ := by
    rw [le_iff_upMask] at h₁₃ h₂₃ ⊢; rw [upMask_join, Nat.and_assoc, h₂₃, h₁₃]
  inf_le_left b₁ b₂ := by
    change (downMask (meet b₁ b₂) &&& downMask b₁) = downMask (meet b₁ b₂)
    rw [downMask_meet, Nat.and_assoc, Nat.and_comm (downMask b₂) (downMask b₁),
      ← Nat.and_assoc, Nat.and_self]
  inf_le_right b₁ b₂ := by
    change (downMask (meet b₁ b₂) &&& downMask b₂) = downMask (meet b₁ b₂)
    rw [downMask_meet, Nat.and_assoc, Nat.and_self]
  le_inf b₁ b₂ b₃ h₁₂ h₁₃ := by
    change (downMask b₁ &&& downMask (meet b₂ b₃)) = downMask b₁
    change (downMask b₁ &&& downMask b₂) = downMask b₁ at h₁₂
    change (downMask b₁ &&& downMask b₃) = downMask b₁ at h₁₃
    rw [downMask_meet, ← Nat.and_assoc, h₁₂, h₁₃]

instance : BoundedOrder Eg2Branch where
  top := T
  bot := B
  le_top b := by cases b <;> decide
  bot_le b := by cases b <;> decide

/-- Membership predicate for each branch interval/singleton in `ℝ`. -/
def mem (b : Eg2Branch) (r : ℝ) : Prop :=
  match b with
  | B    => 0 ≤ r ∧ r ≤ 2           | CL   => 2 < r ∧ r ≤ 22 / 10
  | LL   => 23 / 10 ≤ r ∧ r ≤ 24 / 10 | LLi => 24 / 10 < r ∧ r ≤ 249 / 100
  | RL   => 25 / 10 ≤ r ∧ r ≤ 271 / 100 | RLi => 271 / 100 < r ∧ r ≤ 279 / 100
  | RLo  => 28 / 10 ≤ r ∧ r ≤ 29 / 10 | LLo => 291 / 100 ≤ r ∧ r ≤ 299 / 100
  | P3   => r = 3                   | P4   => r = 4
  | P5   => r = 5                   | CU   => 5 < r ∧ r ≤ 549 / 100
  | RUo  => 551 / 100 ≤ r ∧ r ≤ 56 / 10 | LU => 561 / 100 ≤ r ∧ r ≤ 57 / 10
  | P579 => r = 579 / 100           | LUo  => 58 / 10 ≤ r ∧ r ≤ 59 / 10
  | C69  => 6 ≤ r ∧ r < 9           | P9   => r = 9
  | C99  => 9 < r ∧ r < 99 / 10     | T    => 99 / 10 ≤ r ∧ r ≤ 10

private def lo100 : Eg2Branch → Nat
  | B    => 0   | CL   => 200 | LL  => 230 | LLi => 240 | RL  => 250
  | RLi  => 271 | RLo  => 280 | LLo => 291 | P3  => 300 | P4  => 400
  | P5   => 500 | CU   => 500 | RUo => 551 | LU  => 561 | P579 => 579
  | LUo  => 580 | C69  => 600 | P9  => 900 | C99 => 900 | T   => 990

private def hi100 : Eg2Branch → Nat
  | B    => 200 | CL   => 220 | LL  => 240 | LLi => 249 | RL  => 271
  | RLi  => 279 | RLo  => 290 | LLo => 299 | P3  => 300 | P4  => 400
  | P5   => 500 | CU   => 549 | RUo => 560 | LU  => 570 | P579 => 579
  | LUo  => 590 | C69  => 900 | P9  => 900 | C99 => 990 | T   => 1000

private def loOpen : Eg2Branch → Bool
  | CL | LLi | RLi | CU | C99 => true | _ => false

private def hiOpen : Eg2Branch → Bool
  | C69 | C99 => true | _ => false

private lemma mem_bounds {b : Eg2Branch} {r : ℝ} (hr : b.mem r) :
    (if b.loOpen then (b.lo100 : ℝ) / 100 < r else (b.lo100 : ℝ) / 100 ≤ r) ∧
    (if b.hiOpen then r < (b.hi100 : ℝ) / 100 else r ≤ (b.hi100 : ℝ) / 100) := by
  cases b <;> simp only [mem, lo100, hi100, loOpen, hiOpen, Bool.false_eq_true, ↓reduceIte] at hr ⊢
  all_goals constructor <;> linarith

private lemma toFin_lt_of_lt {b₁ b₂ : Eg2Branch} (h : b₁ < b₂) :
    (toFin b₁).1 < (toFin b₂).1 := by
  revert b₂ h; cases b₁ <;> decide

private lemma sep_of_toFin_lt {b₁ b₂ : Eg2Branch} (h : (toFin b₁).1 < (toFin b₂).1) :
    b₁.hi100 < b₂.lo100 ∨ (b₁.hi100 = b₂.lo100 ∧ (b₁.hiOpen = true ∨ b₂.loOpen = true)) := by
  revert b₂ h; cases b₁ <;> decide

private lemma val_lt_of_toFin_lt {b₁ b₂ : Eg2Branch} {r₁ r₂ : ℝ}
    (hlt : (toFin b₁).1 < (toFin b₂).1) (h₁ : b₁.mem r₁) (h₂ : b₂.mem r₂) : r₁ < r₂ := by
  obtain ⟨_, h₁u⟩ := mem_bounds h₁
  obtain ⟨h₂l, _⟩ := mem_bounds h₂
  have h₁le : r₁ ≤ (b₁.hi100 : ℝ) / 100 := by
    cases ho : b₁.hiOpen <;> simp [ho] at h₁u <;> linarith
  have h₂ge : (b₂.lo100 : ℝ) / 100 ≤ r₂ := by
    cases ho : b₂.loOpen <;> simp [ho] at h₂l <;> linarith
  rcases sep_of_toFin_lt hlt with hsep | ⟨heq, ho₁ | ho₂⟩
  · have : (b₁.hi100 : ℝ) < (b₂.lo100 : ℝ) := Nat.cast_lt.mpr hsep
    linarith
  · simp only [ho₁, ↓reduceIte] at h₁u; rw [heq] at h₁u; linarith
  · simp only [ho₂, ↓reduceIte] at h₂l; rw [← heq] at h₂l; linarith

end Eg2Branch

/-- Real subset underlying the infinite real-indexed bounded lattice. -/
def IsInEg2Set (r : ℝ) : Prop := ∃ b : Eg2Branch, b.mem r

/-- Definitional equality for `IsInEg2Set`. -/
lemma isInEg2Set_def (r : ℝ) : IsInEg2Set r = ∃ b : Eg2Branch, b.mem r := rfl

/-- Characterization of `IsInEg2Set`. -/
@[simp, grind =]
lemma isInEg2Set_iff {r : ℝ} : IsInEg2Set r ↔ ∃ b : Eg2Branch, b.mem r := Iff.rfl

/-- Every real in `[0, 2]` belongs to `IsInEg2Set`. -/
lemma isInEg2Set_of_Icc_0_2 {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : IsInEg2Set r := ⟨.B, h0, h2⟩

/-- Every real in `[5, 5.49]` belongs to `IsInEg2Set`. -/
lemma isInEg2Set_of_Icc_5_549 {r : ℝ} (h5 : 5 ≤ r) (h549 : r ≤ 549 / 100) : IsInEg2Set r := by
  rcases eq_or_lt_of_le h5 with rfl | hlt
  · exact ⟨.P5, rfl⟩
  · exact ⟨.CU, hlt, h549⟩

/-- Every real in `[6, 9]` belongs to `IsInEg2Set`. -/
lemma isInEg2Set_of_Icc_6_9 {r : ℝ} (h6 : 6 ≤ r) (h9 : r ≤ 9) : IsInEg2Set r := by
  rcases eq_or_lt_of_le h9 with rfl | hlt
  · exact ⟨.P9, rfl⟩
  · exact ⟨.C69, h6, hlt⟩

/-- Every real in `[6, 7]` belongs to `IsInEg2Set`. -/
lemma isInEg2Set_of_Icc_6_7 {r : ℝ} (h6 : 6 ≤ r) (h7 : r ≤ 7) : IsInEg2Set r :=
  isInEg2Set_of_Icc_6_9 h6 (by linarith)

/-- Every real in `[6, 10]` belongs to `IsInEg2Set`. -/
lemma isInEg2Set_of_Icc_6_10 {r : ℝ} (h6 : 6 ≤ r) (h10 : r ≤ 10) : IsInEg2Set r := by
  rcases le_or_gt r 9 with hr9 | hr9
  · exact isInEg2Set_of_Icc_6_9 h6 hr9
  · rcases lt_or_ge r (99 / 10) with hr99 | hr99
    · exact ⟨.C99, hr9, hr99⟩
    · exact ⟨.T, hr99, h10⟩

/-- Infinite real-indexed bounded lattice on `IsInEg2Set`. -/
@[ext]
structure Example32Lattice : Type where
  /-- Underlying real index `r` of element `x_r`. -/
  val : ℝ
  /-- Proof that `val` belongs to the defining union of real intervals. -/
  mem : IsInEg2Set val

/-- Constructor for `Example32Lattice` from a real number and a membership proof. -/
def Example32Lattice.ofReal (r : ℝ) (hr : IsInEg2Set r) : Example32Lattice := ⟨r, hr⟩

/-- Value of `Example32Lattice.ofReal`. -/
@[simp]
lemma Example32Lattice.ofReal_val (r : ℝ) (hr : IsInEg2Set r) :
    (Example32Lattice.ofReal r hr).val = r := rfl

/-- Branch classification of any real number (valid on `IsInEg2Set`). -/
noncomputable def branchOfVal (r : ℝ) : Eg2Branch := by
  classical
  exact
    if r ≤ 2 then .B else if r ≤ 22 / 10 then .CL else if r ≤ 24 / 10 then .LL
    else if r ≤ 249 / 100 then .LLi else if r ≤ 271 / 100 then .RL
    else if r ≤ 279 / 100 then .RLi else if r ≤ 29 / 10 then .RLo
    else if r ≤ 299 / 100 then .LLo else if r = 3 then .P3 else if r = 4 then .P4
    else if r = 5 then .P5 else if r ≤ 549 / 100 then .CU else if r ≤ 56 / 10 then .RUo
    else if r ≤ 57 / 10 then .LU else if r = 579 / 100 then .P579
    else if r ≤ 59 / 10 then .LUo else if r < 9 then .C69 else if r = 9 then .P9
    else if r < 99 / 10 then .C99 else .T

private lemma ite_step_true {α : Type*} {c : Prop} [Decidable c] {a b d : α}
    (hc : c) (ha : a = d) : (if c then a else b) = d := by
  rw [ite_eq_left hc, ha]

private lemma ite_step_false {α : Type*} {c : Prop} [Decidable c] {a b d : α}
    (hc : ¬ c) (hb : b = d) : (if c then a else b) = d := by
  rw [ite_eq_right hc, hb]

private lemma branchOfVal_eq_of_mem {b : Eg2Branch} {r : ℝ} (hb : b.mem r) :
    branchOfVal r = b := by
  classical
  unfold branchOfVal
  cases b <;> simp only [Eg2Branch.mem] at hb
  all_goals
    repeat (first
      | rfl
      | (apply ite_step_true; · linarith)
      | (apply ite_step_false; · linarith))

/-- Branch of an element of `Example32Lattice`. -/
noncomputable def branchOf (x : Example32Lattice) : Eg2Branch := branchOfVal x.val

/-- Every element belongs to the interval of its assigned branch. -/
lemma branchOf_mem (x : Example32Lattice) : (branchOf x).mem x.val := by
  obtain ⟨b, hb⟩ := x.mem
  simpa [branchOf, branchOfVal_eq_of_mem hb] using hb

/-- Characterization of `branchOf x = b`. -/
lemma branchOf_eq_iff {x : Example32Lattice} {b : Eg2Branch} : branchOf x = b ↔ b.mem x.val :=
  ⟨fun h ↦ h ▸ branchOf_mem x, fun h ↦ branchOfVal_eq_of_mem h⟩

/-- Bottom element `x₀` (`0`) of `Example32Lattice`. -/
def eg2_x0 : Example32Lattice := ⟨0, ⟨.B, by norm_num [Eg2Branch.mem]⟩⟩

/-- Boundary element `x₂` (`2`) of `Example32Lattice`. -/
def eg2_x2 : Example32Lattice := ⟨2, ⟨.B, by norm_num [Eg2Branch.mem]⟩⟩

/-- Boundary element `x_{2.4}` (`2.4`) of `Example32Lattice`. -/
noncomputable def eg2_x24 : Example32Lattice := ⟨24 / 10, ⟨.LL, by norm_num [Eg2Branch.mem]⟩⟩

/-- Boundary element `x_{2.71}` (`2.71`) of `Example32Lattice`. -/
noncomputable def eg2_x271 : Example32Lattice := ⟨271 / 100, ⟨.RL, by norm_num [Eg2Branch.mem]⟩⟩

/-- Element `x_{2.91}` (`2.91`) of `Example32Lattice`. -/
noncomputable def eg2_x291 : Example32Lattice := ⟨291 / 100, ⟨.LLo, by norm_num [Eg2Branch.mem]⟩⟩

/-- Element `x₃` (`3`) of `Example32Lattice`. -/
def eg2_x3 : Example32Lattice := ⟨3, ⟨.P3, by norm_num [Eg2Branch.mem]⟩⟩

/-- Neutral element `e₁ = x₄` (`4`) of `Example32Lattice`. -/
def eg2_x4 : Example32Lattice := ⟨4, ⟨.P4, by norm_num [Eg2Branch.mem]⟩⟩

/-- Element `x₅` (`5`) of `Example32Lattice`. -/
def eg2_x5 : Example32Lattice := ⟨5, ⟨.P5, by norm_num [Eg2Branch.mem]⟩⟩

/-- Element `x_{5.6}` (`5.6`) of `Example32Lattice`. -/
noncomputable def eg2_x56 : Example32Lattice := ⟨56 / 10, ⟨.RUo, by norm_num [Eg2Branch.mem]⟩⟩

/-- Boundary element `x_{5.7}` (`5.7`) of `Example32Lattice`. -/
noncomputable def eg2_x57 : Example32Lattice := ⟨57 / 10, ⟨.LU, by norm_num [Eg2Branch.mem]⟩⟩

/-- Element `x_{5.79}` (`5.79`) of `Example32Lattice`. -/
noncomputable def eg2_x579 : Example32Lattice :=
  ⟨579 / 100, ⟨.P579, by norm_num [Eg2Branch.mem]⟩⟩

/-- Element `x_{6.6}` (`6.6`) of `Example32Lattice`. -/
noncomputable def eg2_x66 : Example32Lattice := ⟨66 / 10, ⟨.C69, by norm_num [Eg2Branch.mem]⟩⟩

/-- Absorbing/threshold element `a = x₇` (`7`) of `Example32Lattice`. -/
def eg2_x7 : Example32Lattice := ⟨7, ⟨.C69, by norm_num [Eg2Branch.mem]⟩⟩

/-- Upper neutral element `e₂ = x₉` (`9`) of `Example32Lattice`. -/
def eg2_x9 : Example32Lattice := ⟨9, ⟨.P9, by norm_num [Eg2Branch.mem]⟩⟩

/-- Boundary element `x_{9.9}` (`9.9`) of `Example32Lattice`. -/
noncomputable def eg2_x99 : Example32Lattice := ⟨99 / 10, ⟨.T, by norm_num [Eg2Branch.mem]⟩⟩

/-- Top element `x₁₀` (`10`) of `Example32Lattice`. -/
def eg2_x10 : Example32Lattice := ⟨10, ⟨.T, by norm_num [Eg2Branch.mem]⟩⟩

/-- Minimum element of a branch (used for joins of incomparable branches). -/
noncomputable def eg2BranchMin : Eg2Branch → Example32Lattice
  | .P3 => eg2_x3 | .P5 => eg2_x5 | .P579 => eg2_x579 | .P9 => eg2_x9 | .T => eg2_x99
  | _   => eg2_x0

/-- Maximum element of a branch (used for meets of incomparable branches). -/
noncomputable def eg2BranchMax : Eg2Branch → Example32Lattice
  | .B => eg2_x2 | .LL => eg2_x24 | .RL => eg2_x271 | .P5 => eg2_x5 | .LU => eg2_x57
  | _  => eg2_x10

/-- Partial order relation on `Example32Lattice`. -/
noncomputable def Example32Lattice.le (x y : Example32Lattice) : Prop :=
  branchOf x < branchOf y ∨ (branchOf x = branchOf y ∧ x.val ≤ y.val)

/-- Join operation on `Example32Lattice`. -/
noncomputable def Example32Lattice.sup (x y : Example32Lattice) : Example32Lattice := by
  classical
  exact
    if branchOf x = branchOf y then (if x.val ≤ y.val then y else x)
    else if branchOf x ≤ branchOf y then y
    else if branchOf y ≤ branchOf x then x
    else eg2BranchMin (Eg2Branch.join (branchOf x) (branchOf y))

/-- Meet operation on `Example32Lattice`. -/
noncomputable def Example32Lattice.inf (x y : Example32Lattice) : Example32Lattice := by
  classical
  exact
    if branchOf x = branchOf y then (if x.val ≤ y.val then x else y)
    else if branchOf x ≤ branchOf y then x
    else if branchOf y ≤ branchOf x then y
    else eg2BranchMax (Eg2Branch.meet (branchOf x) (branchOf y))

noncomputable instance : LE Example32Lattice where le := Example32Lattice.le

private lemma branchOf_le_of_le {x y : Example32Lattice} (h : x ≤ y) :
    branchOf x ≤ branchOf y := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Real-value monotonicity of `Example32Lattice`. -/
lemma eg2_val_le_of_le {x y : Example32Lattice} (h : x ≤ y) : x.val ≤ y.val := by
  rcases h with hlt | ⟨_, hle⟩
  · exact (Eg2Branch.val_lt_of_toFin_lt (Eg2Branch.toFin_lt_of_lt hlt)
      (branchOf_mem x) (branchOf_mem y)).le
  · exact hle

noncomputable instance : PartialOrder Example32Lattice where
  le_refl x := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := by
    rcases hxy with hlt | ⟨heq₁, hle₁⟩
    · exact Or.inl (lt_of_lt_of_le hlt (branchOf_le_of_le hyz))
    · rcases hyz with hlt₂ | ⟨heq₂, hle₂⟩
      · exact Or.inl (heq₁ ▸ hlt₂)
      · exact Or.inr ⟨heq₁.trans heq₂, hle₁.trans hle₂⟩
  le_antisymm _ _ hxy hyx :=
    Example32Lattice.ext (le_antisymm (eg2_val_le_of_le hxy) (eg2_val_le_of_le hyx))

private lemma join_branch_spec {b₁ b₂ : Eg2Branch} (h₁ : ¬ b₁ ≤ b₂) (h₂ : ¬ b₂ ≤ b₁) :
    let j := Eg2Branch.join b₁ b₂
    j = .P3 ∨ j = .P5 ∨ j = .P579 ∨ j = .P9 ∨ j = .T := by
  revert b₂ h₁ h₂; cases b₁ <;> decide

private lemma meet_branch_spec {b₁ b₂ : Eg2Branch} (h₁ : ¬ b₁ ≤ b₂) (h₂ : ¬ b₂ ≤ b₁) :
    let m := Eg2Branch.meet b₁ b₂
    m = .B ∨ m = .LL ∨ m = .RL ∨ m = .P5 ∨ m = .LU := by
  revert b₂ h₁ h₂; cases b₁ <;> decide

private lemma branchOf_eg2BranchMin {j : Eg2Branch}
    (hj : j = .P3 ∨ j = .P5 ∨ j = .P579 ∨ j = .P9 ∨ j = .T) :
    branchOf (eg2BranchMin j) = j := by
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    rw [branchOf_eq_iff] <;>
    norm_num [eg2BranchMin, eg2_x3, eg2_x5, eg2_x579, eg2_x9, eg2_x99, Eg2Branch.mem]

private lemma eg2BranchMin_le_of_branch {j : Eg2Branch}
    (hj : j = .P3 ∨ j = .P5 ∨ j = .P579 ∨ j = .P9 ∨ j = .T)
    {z : Example32Lattice} (hz : branchOf z = j) : eg2BranchMin j ≤ z := by
  have hmem := branchOf_mem z
  rw [hz] at hmem
  refine Or.inr ⟨(branchOf_eg2BranchMin hj).trans hz.symm, ?_⟩
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Eg2Branch.mem] at hmem <;>
    simp only [eg2BranchMin, eg2_x3, eg2_x5, eg2_x579, eg2_x9, eg2_x99] <;> linarith

private lemma branchOf_eg2BranchMax {m : Eg2Branch}
    (hm : m = .B ∨ m = .LL ∨ m = .RL ∨ m = .P5 ∨ m = .LU) :
    branchOf (eg2BranchMax m) = m := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    rw [branchOf_eq_iff] <;>
    norm_num [eg2BranchMax, eg2_x2, eg2_x24, eg2_x271, eg2_x5, eg2_x57, Eg2Branch.mem]

private lemma le_eg2BranchMax_of_branch {m : Eg2Branch}
    (hm : m = .B ∨ m = .LL ∨ m = .RL ∨ m = .P5 ∨ m = .LU)
    {z : Example32Lattice} (hz : branchOf z = m) : z ≤ eg2BranchMax m := by
  have hmem := branchOf_mem z
  rw [hz] at hmem
  refine Or.inr ⟨hz.trans (branchOf_eg2BranchMax hm).symm, ?_⟩
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Eg2Branch.mem] at hmem <;>
    simp only [eg2BranchMax, eg2_x2, eg2_x24, eg2_x271, eg2_x5, eg2_x57] <;> linarith

noncomputable instance : Lattice Example32Lattice where
  sup := Example32Lattice.sup
  inf := Example32Lattice.inf
  le_sup_left x y := by
    classical
    unfold Example32Lattice.sup
    split_ifs with heq hxy hle₁ hle₂
    · exact Or.inr ⟨heq, hxy⟩
    · exact le_rfl
    · exact Or.inl (lt_of_le_of_ne hle₁ heq)
    · exact le_rfl
    · have hj := join_branch_spec hle₁ hle₂
      refine Or.inl ?_
      rw [branchOf_eg2BranchMin hj]
      refine lt_of_le_of_ne (le_sup_left : branchOf x ≤ branchOf x ⊔ branchOf y) ?_
      exact fun h ↦ hle₂ (h ▸ (le_sup_right : branchOf y ≤ branchOf x ⊔ branchOf y))
  le_sup_right x y := by
    classical
    unfold Example32Lattice.sup
    split_ifs with heq hxy hle₁ hle₂
    · exact le_rfl
    · exact Or.inr ⟨heq.symm, (not_le.mp hxy).le⟩
    · exact le_rfl
    · exact Or.inl (lt_of_le_of_ne hle₂ (Ne.symm heq))
    · have hj := join_branch_spec hle₁ hle₂
      refine Or.inl ?_
      rw [branchOf_eg2BranchMin hj]
      refine lt_of_le_of_ne (le_sup_right : branchOf y ≤ branchOf x ⊔ branchOf y) ?_
      exact fun h ↦ hle₁ (h ▸ (le_sup_left : branchOf x ≤ branchOf x ⊔ branchOf y))
  sup_le x y z hxz hyz := by
    classical
    unfold Example32Lattice.sup
    split_ifs with heq hxy hle₁ hle₂
    · exact hyz
    · exact hxz
    · exact hyz
    · exact hxz
    · have hj := join_branch_spec hle₁ hle₂
      have hjoin : Eg2Branch.join (branchOf x) (branchOf y) ≤ branchOf z :=
        sup_le (a := branchOf x) (b := branchOf y) (branchOf_le_of_le hxz) (branchOf_le_of_le hyz)
      rcases lt_or_eq_of_le hjoin with hlt | hjeq
      · exact Or.inl (by rw [branchOf_eg2BranchMin hj]; exact hlt)
      · exact eg2BranchMin_le_of_branch hj hjeq.symm
  inf_le_left x y := by
    classical
    unfold Example32Lattice.inf
    split_ifs with heq hxy hle₁ hle₂
    · exact le_rfl
    · exact Or.inr ⟨heq.symm, (not_le.mp hxy).le⟩
    · exact le_rfl
    · exact Or.inl (lt_of_le_of_ne hle₂ (Ne.symm heq))
    · have hm := meet_branch_spec hle₁ hle₂
      refine Or.inl ?_
      rw [branchOf_eg2BranchMax hm]
      refine lt_of_le_of_ne (inf_le_left : branchOf x ⊓ branchOf y ≤ branchOf x) ?_
      exact fun h ↦ hle₁ (h ▸ (inf_le_right : branchOf x ⊓ branchOf y ≤ branchOf y))
  inf_le_right x y := by
    classical
    unfold Example32Lattice.inf
    split_ifs with heq hxy hle₁ hle₂
    · exact Or.inr ⟨heq, hxy⟩
    · exact le_rfl
    · exact Or.inl (lt_of_le_of_ne hle₁ heq)
    · exact le_rfl
    · have hm := meet_branch_spec hle₁ hle₂
      refine Or.inl ?_
      rw [branchOf_eg2BranchMax hm]
      refine lt_of_le_of_ne (inf_le_right : branchOf x ⊓ branchOf y ≤ branchOf y) ?_
      exact fun h ↦ hle₂ (h ▸ (inf_le_left : branchOf x ⊓ branchOf y ≤ branchOf x))
  le_inf x y z hxy hxz := by
    classical
    unfold Example32Lattice.inf
    split_ifs with heq hyz hle₁ hle₂
    · exact hxy
    · exact hxz
    · exact hxy
    · exact hxz
    · have hm := meet_branch_spec hle₁ hle₂
      have hmeet : branchOf x ≤ Eg2Branch.meet (branchOf y) (branchOf z) :=
        le_inf (branchOf_le_of_le hxy) (branchOf_le_of_le hxz)
      rcases lt_or_eq_of_le hmeet with hlt | hmeq
      · exact Or.inl (by rw [branchOf_eg2BranchMax hm]; exact hlt)
      · exact le_eg2BranchMax_of_branch hm hmeq

noncomputable instance : BoundedOrder Example32Lattice where
  top := eg2_x10
  bot := eg2_x0
  le_top x := by
    have ht : branchOf eg2_x10 = .T := by
      rw [branchOf_eq_iff]; norm_num [eg2_x10, Eg2Branch.mem]
    rcases lt_or_eq_of_le (le_top : branchOf x ≤ .T) with hlt | heq
    · exact Or.inl (ht ▸ hlt)
    · have hm := branchOf_mem x; rw [heq] at hm; exact Or.inr ⟨heq.trans ht.symm, hm.2⟩
  bot_le x := by
    have hb : branchOf eg2_x0 = .B := by
      rw [branchOf_eq_iff]; norm_num [eg2_x0, Eg2Branch.mem]
    rcases lt_or_eq_of_le (bot_le : .B ≤ branchOf x) with hlt | heq
    · exact Or.inl (hb ▸ hlt)
    · have hm := branchOf_mem x; rw [← heq] at hm; exact Or.inr ⟨hb.trans heq, hm.1⟩

/-- The bottom element of `Example32Lattice` is `eg2_x0`. -/
@[simp] lemma eg2_bot_eq_x0 : (⊥ : Example32Lattice) = eg2_x0 := rfl

/-- The top element of `Example32Lattice` is `eg2_x10`. -/
@[simp] lemma eg2_top_eq_x10 : (⊤ : Example32Lattice) = eg2_x10 := rfl

/-- Characterization of `x ≤ y` on `Example32Lattice`. -/
lemma eg2_le_iff {x y : Example32Lattice} :
    x ≤ y ↔ branchOf x < branchOf y ∨ (branchOf x = branchOf y ∧ x.val ≤ y.val) := Iff.rfl

/-- Real-value strict monotonicity of `Example32Lattice`. -/
lemma eg2_val_lt_of_lt {x y : Example32Lattice} (h : x < y) : x.val < y.val := by
  rcases h.1 with hlt | ⟨_, hle⟩
  · exact Eg2Branch.val_lt_of_toFin_lt (Eg2Branch.toFin_lt_of_lt hlt)
      (branchOf_mem x) (branchOf_mem y)
  · exact lt_of_le_of_ne hle (fun hval ↦ h.ne (Example32Lattice.ext hval))

/-- Characterization of `x < y` on `Example32Lattice`. -/
lemma eg2_lt_iff {x y : Example32Lattice} :
    x < y ↔ branchOf x < branchOf y ∨ (branchOf x = branchOf y ∧ x.val < y.val) := by
  constructor
  · intro h
    rcases h.1 with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne hle (fun hv ↦ h.ne (Example32Lattice.ext hv))⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact lt_of_le_of_ne (Or.inl hlt) (fun heq ↦ lt_irrefl _ (heq ▸ hlt))
    · refine lt_of_le_of_ne (Or.inr ⟨heq, hlt.le⟩) (fun heq' ↦ ?_)
      subst heq'; exact lt_irrefl _ hlt

/-- Comparability in `Example32Lattice` is equivalent to comparability of branches. -/
lemma eg2_areComparable_iff {x y : Example32Lattice} :
    AreComparable x y ↔ AreComparable (branchOf x) (branchOf y) := by
  constructor
  · rintro (h | h) <;> [exact Or.inl (branchOf_le_of_le h); exact Or.inr (branchOf_le_of_le h)]
  · rintro (h | h)
    · rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inl (Or.inl hlt)
      · rcases le_total x.val y.val with hxy | hyx
        · exact Or.inl (Or.inr ⟨heq, hxy⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, hyx⟩)
    · rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inr (Or.inl hlt)
      · rcases le_total x.val y.val with hxy | hyx
        · exact Or.inl (Or.inr ⟨heq.symm, hxy⟩)
        · exact Or.inr (Or.inr ⟨heq, hyx⟩)

/-- Membership in `incompSet` on `Example32Lattice` reduces to branch incomparability. -/
lemma eg2_mem_incompSet_iff {a x : Example32Lattice} :
    x ∈ incompSet a ↔ branchOf x ∈ incompSet (branchOf a) := by
  rw [mem_incompSet_iff_not_areComparable, mem_incompSet_iff_not_areComparable,
    eg2_areComparable_iff]

/-- Branch characterization of `incompSet eg2_x4`. -/
lemma eg2_mem_incompSet_x4_iff {x : Example32Lattice} :
    x ∈ incompSet eg2_x4 ↔ branchOf x = .RLo ∨ branchOf x = .LLo := by
  have hx4 : branchOf eg2_x4 = .P4 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x4, Eg2Branch.mem]
  rw [eg2_mem_incompSet_iff, hx4, mem_incompSet_iff, IncompRel]
  cases branchOf x <;> decide

/-- Branch characterization of `incompSet eg2_x7`. -/
lemma eg2_mem_incompSet_x7_iff {x : Example32Lattice} :
    x ∈ incompSet eg2_x7 ↔ branchOf x = .RUo ∨ branchOf x = .LUo := by
  have hx7 : branchOf eg2_x7 = .C69 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x7, Eg2Branch.mem]
  rw [eg2_mem_incompSet_iff, hx7, mem_incompSet_iff, IncompRel]
  cases branchOf x <;> decide

/-- In `Example32Lattice`, `x₄ < x₇`. -/
lemma eg2_x4_lt_x7 : eg2_x4 < eg2_x7 := by
  refine eg2_lt_iff.mpr (Or.inl ?_)
  have hx4 : branchOf eg2_x4 = .P4 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x4, Eg2Branch.mem]
  have hx7 : branchOf eg2_x7 = .C69 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x7, Eg2Branch.mem]
  rw [hx4, hx7]; decide

/-- In `Example32Lattice`, `x₄ ≤ x₇`. -/
lemma eg2_x4_le_x7 : eg2_x4 ≤ eg2_x7 := eg2_x4_lt_x7.le

/-- In `Example32Lattice`, `x₇ < x₉`. -/
lemma eg2_x7_lt_x9 : eg2_x7 < eg2_x9 := by
  refine eg2_lt_iff.mpr (Or.inl ?_)
  have hx7 : branchOf eg2_x7 = .C69 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x7, Eg2Branch.mem]
  have hx9 : branchOf eg2_x9 = .P9 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x9, Eg2Branch.mem]
  rw [hx7, hx9]; decide

/-- In `Example32Lattice`, `x₇ ≤ x₉`. -/
lemma eg2_x7_le_x9 : eg2_x7 ≤ eg2_x9 := eg2_x7_lt_x9.le

/-- Any element with index `< 4` actually has index `≤ 3`. -/
lemma eg2_val_le_3_of_val_lt_4 {x : Example32Lattice} (hx : x.val < 4) : x.val ≤ 3 := by
  have hm := branchOf_mem x
  cases hbx : branchOf x <;> rw [hbx] at hm <;> simp only [Eg2Branch.mem] at hm <;> linarith

/-- Any element with index `> 4` actually has index `≥ 5`. -/
lemma eg2_5_le_val_of_4_lt_val {x : Example32Lattice} (hx : 4 < x.val) : 5 ≤ x.val := by
  have hm := branchOf_mem x
  cases hbx : branchOf x <;> rw [hbx] at hm <;> simp only [Eg2Branch.mem] at hm <;> linarith

private lemma lt_P5_of_mem_le_3 {b : Eg2Branch} {r : ℝ} (hm : b.mem r) (hr : r ≤ 3) : b < .P5 := by
  cases b <;> simp only [Eg2Branch.mem] at hm <;> first | decide | exfalso; linarith

private lemma P5_le_of_mem_5_le {b : Eg2Branch} {r : ℝ} (hm : b.mem r) (hr : 5 ≤ r) : .P5 ≤ b := by
  cases b <;> simp only [Eg2Branch.mem] at hm <;> first | decide | exfalso; linarith

private lemma C69_le_of_mem_7_le {b : Eg2Branch} {r : ℝ} (hm : b.mem r) (hr : 7 ≤ r) :
    .C69 ≤ b := by
  cases b <;> simp only [Eg2Branch.mem] at hm <;> first | decide | exfalso; linarith

/-- Every element with index `≤ 3` lies strictly below every element with index `≥ 5`. -/
lemma eg2_lt_of_val_le_3_of_5_le_val {x y : Example32Lattice}
    (hx : x.val ≤ 3) (hy : 5 ≤ y.val) : x < y :=
  eg2_lt_iff.mpr (Or.inl (lt_of_lt_of_le (lt_P5_of_mem_le_3 (branchOf_mem x) hx)
    (P5_le_of_mem_5_le (branchOf_mem y) hy)))

private lemma eg2_chain_above_C69 {b₁ b₂ : Eg2Branch}
    (h₁ : .C69 ≤ b₁) (h₂ : .C69 ≤ b₂) : AreComparable b₁ b₂ := by
  have hlin : ∀ b : Eg2Branch, .C69 ≤ b → b = .C69 ∨ b = .P9 ∨ b = .C99 ∨ b = .T := by
    intro b hb; revert hb; cases b <;> decide
  rw [areComparable_iff]
  rcases hlin b₁ h₁ with rfl | rfl | rfl | rfl <;>
    rcases hlin b₂ h₂ with rfl | rfl | rfl | rfl <;> decide

/-- Elements with index `≥ 7` form a chain in `Example32Lattice`. -/
lemma eg2_areComparable_of_7_le {x y : Example32Lattice}
    (hx : 7 ≤ x.val) (hy : 7 ≤ y.val) : AreComparable x y := by
  rw [eg2_areComparable_iff]
  exact eg2_chain_above_C69
    (C69_le_of_mem_7_le (branchOf_mem x) hx)
    (C69_le_of_mem_7_le (branchOf_mem y) hy)

/-- Any element with index in `[6, 7]` satisfies `x ≤ x₇`. -/
lemma eg2_le_x7_of_6_le_le_7 {x : Example32Lattice} (hx6 : 6 ≤ x.val) (hx7 : x.val ≤ 7) :
    x ≤ eg2_x7 := by
  have hbx : branchOf x = .C69 := branchOf_eq_iff.mpr ⟨hx6, by linarith⟩
  have hx7b : branchOf eg2_x7 = .C69 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x7, Eg2Branch.mem]
  exact Or.inr ⟨hbx.trans hx7b.symm, hx7⟩

/-- Any element with index `≤ 2` is comparable with every element of `Example32Lattice`. -/
lemma eg2_areComparable_of_val_le_2 {x y : Example32Lattice} (hx : x.val ≤ 2) :
    AreComparable x y := by
  have hbx : branchOf x = .B :=
    branchOf_eq_iff.mpr ⟨eg2_val_le_of_le (bot_le : eg2_x0 ≤ x), hx⟩
  rw [eg2_areComparable_iff, hbx]
  exact Or.inl bot_le

/-- Elements with indices in `[6, 7]` are pairwise comparable in `Example32Lattice`. -/
lemma eg2_areComparable_of_6_le_le_7 {x y : Example32Lattice}
    (hx6 : 6 ≤ x.val) (hx7 : x.val ≤ 7) (hy6 : 6 ≤ y.val) (hy7 : y.val ≤ 7) :
    AreComparable x y := by
  have hbx : branchOf x = .C69 := branchOf_eq_iff.mpr ⟨hx6, by linarith⟩
  have hby : branchOf y = .C69 := branchOf_eq_iff.mpr ⟨hy6, by linarith⟩
  rw [eg2_areComparable_iff, hbx, hby, areComparable_iff]
  exact Or.inl le_rfl

/-- In `Example32Lattice`, `x_{5.6}` is incomparable with `x₇`. -/
lemma eg2_x56_mem_incompSet_x7 : eg2_x56 ∈ incompSet eg2_x7 := by
  rw [eg2_mem_incompSet_x7_iff]
  left; rw [branchOf_eq_iff]; norm_num [eg2_x56, Eg2Branch.mem]

/-- In `Example32Lattice`, `x_{5.6}` is incomparable with `x_{6.6}`. -/
lemma eg2_x56_mem_incompSet_x66 : eg2_x56 ∈ incompSet eg2_x66 := by
  rw [eg2_mem_incompSet_iff, mem_incompSet_iff, IncompRel]
  have hb1 : branchOf eg2_x56 = .RUo := by
    rw [branchOf_eq_iff]; norm_num [eg2_x56, Eg2Branch.mem]
  have hb2 : branchOf eg2_x66 = .C69 := by
    rw [branchOf_eq_iff]; norm_num [eg2_x66, Eg2Branch.mem]
  rw [hb1, hb2]; decide

/-- In `Example32Lattice`, `x_{2.91}` is incomparable with `x₄`. -/
lemma eg2_x291_mem_incompSet_x4 : eg2_x291 ∈ incompSet eg2_x4 := by
  rw [eg2_mem_incompSet_x4_iff]
  right; rw [branchOf_eq_iff]; norm_num [eg2_x291, Eg2Branch.mem]

/-- Additive generator `f(x_r) = r - 4` on `Example32Lattice`. -/
def eg2Gen (x : Example32Lattice) : EReal := ((x.val - 4 : ℝ) : EReal)

/-- Definitional equality for `eg2Gen`. -/
lemma eg2Gen_def (x : Example32Lattice) : eg2Gen x = ((x.val - 4 : ℝ) : EReal) := rfl

/-- Evaluation formula for `eg2Gen`. -/
@[simp, grind =]
lemma eg2Gen_apply (x : Example32Lattice) : eg2Gen x = ((x.val - 4 : ℝ) : EReal) := rfl

/-- Value of `eg2Gen` at `x₀`. -/
lemma eg2Gen_map_x0 : eg2Gen eg2_x0 = (-4 : ℝ) := by norm_num [eg2Gen, eg2_x0]

/-- Value of `eg2Gen` at `x₄` (`e₁`). -/
lemma eg2Gen_map_x4 : eg2Gen eg2_x4 = 0 := by norm_num [eg2Gen, eg2_x4]

/-- Value of `eg2Gen` at `x₇` (`a`). -/
lemma eg2Gen_map_x7 : eg2Gen eg2_x7 = (3 : ℝ) := by norm_num [eg2Gen, eg2_x7]

/-- Value of `eg2Gen` at `x₉` (`e₂`). -/
lemma eg2Gen_map_x9 : eg2Gen eg2_x9 = (5 : ℝ) := by norm_num [eg2Gen, eg2_x9]

/-- Value of `eg2Gen` at `x₁₀`. -/
lemma eg2Gen_map_x10 : eg2Gen eg2_x10 = (6 : ℝ) := by norm_num [eg2Gen, eg2_x10]

/-- Injectivity of `eg2Gen`. -/
lemma eg2Gen_injective : Function.Injective eg2Gen := by
  intro x y h
  rw [eg2Gen_def, eg2Gen_def, EReal.coe_eq_coe_iff] at h
  exact Example32Lattice.ext (by linarith)

/-- Strict monotonicity of `eg2Gen`. -/
lemma eg2Gen_strictMono : StrictMono eg2Gen := by
  intro x y hxy
  rw [eg2Gen_def, eg2Gen_def, EReal.coe_lt_coe_iff]
  linarith [eg2_val_lt_of_lt hxy]

/-- Monotonicity of `eg2Gen`. -/
lemma eg2Gen_monotone : Monotone eg2Gen := eg2Gen_strictMono.monotone

end Papers.arxiv_2211_17105

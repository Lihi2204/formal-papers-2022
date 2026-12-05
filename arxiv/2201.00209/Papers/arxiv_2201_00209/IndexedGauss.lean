module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "Cobordism
   invariants for knots with two indices", arXiv:2201.00209, https://arxiv.org/abs/2201.00209.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.KnotTheory.GaussCode.Unbased
public import TauCeti.KnotTheory.GaussCode.Kink
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Relation
import TauCeti.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Parity-indexed Gauss diagrams and Reidemeister moves

This module equips based and unbased oriented Gauss codes from `TauCeti` with a
`ZMod 2 × ZMod 2`-valued crossing parity function, models the parity-respecting Reidemeister
moves on long and compact virtual knot diagrams, and proves invariance of the crossing-parity
count parities (`a`-evenness, `b`-evenness, and `c`-evenness).

## Main declarations

* `Papers.arxiv_2201_00209.idxA`, `idxB`, `idxC`: the three nontrivial elements of
  `ZMod 2 × ZMod 2`.
* `Papers.arxiv_2201_00209.parity_add_add_eq_zero_cases`: trichotomy for three parities
  summing to zero (`0 + 0 + 0`, two equal nontrivial plus one trivial, or `{idxA, idxB, idxC}`).
* `Papers.arxiv_2201_00209.IndexedGaussCode`: based oriented Gauss code with crossing parities.
* `Papers.arxiv_2201_00209.UnbasedIndexedGaussCode`: quotient of `IndexedGaussCode` by
  cyclic basepoint rotation, with forgetful map to `TauCeti.OrientedGaussCode`.
* `Papers.arxiv_2201_00209.IndexedGaussCode.parityCount`, `IsParityEven`, `IsAEven`,
  `IsBEven`, `IsCEven`, and unbased counterparts: crossing-parity counts and evenness conditions.
* `Papers.arxiv_2201_00209.IsRelabelStep`, `IsR1Step`, `IsR2Step`, `IsR3Step`,
  `LongIndexedEquiv`, `CompactIndexedEquiv`: parity-respecting Reidemeister equivalence on long
  and compact diagrams.
* `Papers.arxiv_2201_00209.even_parityCount_of_longIndexedEquiv` and
  `even_parityCount_of_compactIndexedEquiv`: invariance of `a`-, `b`-, and `c`-evenness.

## Source correspondence

* Section 1 (`twoindicesJan1.tex`): two-parity crossing types `0, a, b, c` in `ZMod 2 × ZMod 2`
  and the three-term Reidemeister-3 parity relation `p + q + r = 0`.
* Section 2, Definition 1 (`twoindicesJan1.tex`): `a`-even, `b`-even, and `c`-even knots and
  their invariance under parity-respecting Reidemeister moves.

## Formalization Notes

None for the definitions and statements formalized in this module.
-/

public section

namespace Papers.arxiv_2201_00209

open TauCeti

/-! ### Two-parity crossing indices in `ZMod 2 × ZMod 2` -/

/-- Crossing parity type `a`, represented by `(1, 0)` in `ZMod 2 × ZMod 2`. -/
@[expose] def idxA : ZMod 2 × ZMod 2 := (1, 0)

/-- Crossing parity type `b`, represented by `(0, 1)` in `ZMod 2 × ZMod 2`. -/
@[expose] def idxB : ZMod 2 × ZMod 2 := (0, 1)

/-- Crossing parity type `c`, represented by `(1, 1)` in `ZMod 2 × ZMod 2`. -/
@[expose] def idxC : ZMod 2 × ZMod 2 := (1, 1)

/-- Unfolding lemma for `idxA`. -/
theorem idxA_def : idxA = ((1, 0) : ZMod 2 × ZMod 2) := rfl

/-- Unfolding lemma for `idxB`. -/
theorem idxB_def : idxB = ((0, 1) : ZMod 2 × ZMod 2) := rfl

/-- Unfolding lemma for `idxC`. -/
theorem idxC_def : idxC = ((1, 1) : ZMod 2 × ZMod 2) := rfl

/-- Type `a` is nontrivial. -/
@[simp] theorem idxA_ne_zero : idxA ≠ 0 := by decide

/-- Type `b` is nontrivial. -/
@[simp] theorem idxB_ne_zero : idxB ≠ 0 := by decide

/-- Type `c` is nontrivial. -/
@[simp] theorem idxC_ne_zero : idxC ≠ 0 := by decide

/-- Types `a` and `b` are distinct. -/
@[simp] theorem idxA_ne_idxB : idxA ≠ idxB := by decide

/-- Types `a` and `c` are distinct. -/
@[simp] theorem idxA_ne_idxC : idxA ≠ idxC := by decide

/-- Types `b` and `c` are distinct. -/
@[simp] theorem idxB_ne_idxC : idxB ≠ idxC := by decide

/-- Types `b` and `a` are distinct. -/
@[simp] theorem idxB_ne_idxA : idxB ≠ idxA := by decide

/-- Types `c` and `a` are distinct. -/
@[simp] theorem idxC_ne_idxA : idxC ≠ idxA := by decide

/-- Types `c` and `b` are distinct. -/
@[simp] theorem idxC_ne_idxB : idxC ≠ idxB := by decide

/-- In `ZMod 2 × ZMod 2`, types `a` and `b` sum to `c`. -/
@[simp] theorem idxA_add_idxB : idxA + idxB = idxC := by decide

/-- In `ZMod 2 × ZMod 2`, types `a` and `c` sum to `b`. -/
@[simp] theorem idxA_add_idxC : idxA + idxC = idxB := by decide

/-- In `ZMod 2 × ZMod 2`, types `b` and `c` sum to `a`. -/
@[simp] theorem idxB_add_idxC : idxB + idxC = idxA := by decide

/-- Every element of `ZMod 2 × ZMod 2` has order dividing `2`. -/
@[simp] theorem parity_add_self (p : ZMod 2 × ZMod 2) : p + p = 0 := by
  rcases p with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

/-- Negation is the identity in `ZMod 2 × ZMod 2`. -/
@[simp] theorem parity_neg_eq_self (p : ZMod 2 × ZMod 2) : -p = p := by
  rcases p with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

/-- Classification of the four elements of `ZMod 2 × ZMod 2`. -/
theorem eq_zero_or_a_or_b_or_c (p : ZMod 2 × ZMod 2) :
    p = 0 ∨ p = idxA ∨ p = idxB ∨ p = idxC := by
  rcases p with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

/-- Three elements of `ZMod 2 × ZMod 2` sum to `0` if and only if either all three are trivial,
two are equal and nontrivial while the third is trivial, or the three are pairwise distinct and
nontrivial (forming `{idxA, idxB, idxC}`). -/
theorem parity_add_add_eq_zero_iff (p q r : ZMod 2 × ZMod 2) :
    p + q + r = 0 ↔
      (p = 0 ∧ q = 0 ∧ r = 0) ∨
      ((p = 0 ∧ q = r ∧ q ≠ 0) ∨ (q = 0 ∧ p = r ∧ p ≠ 0) ∨
        (r = 0 ∧ p = q ∧ p ≠ 0)) ∨
      (p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  rcases r with ⟨x₃, y₃⟩
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
    fin_cases x₃ <;> fin_cases y₃ <;> decide

/-- Trichotomy for three parities `p + q + r = 0`. -/
theorem parity_add_add_eq_zero_cases {p q r : ZMod 2 × ZMod 2} (h : p + q + r = 0) :
    (p = 0 ∧ q = 0 ∧ r = 0) ∨
      ((p = 0 ∧ q = r ∧ q ≠ 0) ∨ (q = 0 ∧ p = r ∧ p ≠ 0) ∨
        (r = 0 ∧ p = q ∧ p ≠ 0)) ∨
      (p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) :=
  (parity_add_add_eq_zero_iff p q r).mp h

/-- If three pairwise distinct nontrivial parities sum to `0`, their unordered triple equals
`{idxA, idxB, idxC}`. -/
theorem parity_triple_eq_abc {p q r : ZMod 2 × ZMod 2}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ({p, q, r} : Finset (ZMod 2 × ZMod 2)) = {idxA, idxB, idxC} := by
  rcases eq_zero_or_a_or_b_or_c p with rfl | rfl | rfl | rfl <;>
    rcases eq_zero_or_a_or_b_or_c q with rfl | rfl | rfl | rfl <;>
    rcases eq_zero_or_a_or_b_or_c r with rfl | rfl | rfl | rfl <;>
    simp_all [Finset.ext_iff] <;> tauto

/-! ### Parity-indexed based oriented Gauss codes -/

/-- A based oriented Gauss code with `n` crossings, each assigned a `ZMod 2 × ZMod 2` parity. -/
@[ext]
structure IndexedGaussCode (n : ℕ) where
  /-- The underlying based oriented Gauss code. -/
  code : TauCeti.BasedOrientedGaussCode n
  /-- The two-parity index attached to each crossing. -/
  parity : Fin n → ZMod 2 × ZMod 2

namespace IndexedGaussCode

variable {n : ℕ}

/-- The crossing-free parity-indexed Gauss code. -/
@[expose] def empty : IndexedGaussCode 0 where
  code := BasedOrientedGaussCode.empty
  parity := Fin.elim0

/-- Underlying code of `empty`. -/
@[simp] theorem code_empty : (empty : IndexedGaussCode 0).code = BasedOrientedGaussCode.empty := rfl

/-- Crossing parity map of `empty`. -/
@[simp] theorem parity_empty : (empty : IndexedGaussCode 0).parity = Fin.elim0 := rfl

/-- Every crossing-free parity-indexed Gauss code equals `empty`. -/
theorem eq_empty (D : IndexedGaussCode 0) : D = empty := by
  cases D with
  | mk c p =>
    simp only [empty]
    congr 1
    · exact BasedOrientedGaussCode.eq_empty c
    · funext i
      exact Fin.elim0 i

/-- Move the base point of a parity-indexed Gauss code forward by one visit. -/
@[expose] def rotateBasepoint (n : ℕ) : Equiv.Perm (IndexedGaussCode n) where
  toFun D := ⟨BasedOrientedGaussCode.rotateBasepoint n D.code, D.parity⟩
  invFun D := ⟨(BasedOrientedGaussCode.rotateBasepoint n).symm D.code, D.parity⟩
  left_inv D := by ext <;> simp
  right_inv D := by ext <;> simp

/-- Rotating the base point forward rotates the underlying Gauss code. -/
@[simp] theorem code_rotateBasepoint (D : IndexedGaussCode n) :
    (rotateBasepoint n D).code = BasedOrientedGaussCode.rotateBasepoint n D.code := rfl

/-- Rotating the base point backward rotates the underlying Gauss code backward. -/
@[simp] theorem code_rotateBasepoint_symm (D : IndexedGaussCode n) :
    ((rotateBasepoint n).symm D).code =
      (BasedOrientedGaussCode.rotateBasepoint n).symm D.code := rfl

/-- Rotating the base point preserves crossing parities. -/
@[simp] theorem parity_rotateBasepoint (D : IndexedGaussCode n) :
    (rotateBasepoint n D).parity = D.parity := rfl

/-- Rotating the base point backward preserves crossing parities. -/
@[simp] theorem parity_rotateBasepoint_symm (D : IndexedGaussCode n) :
    ((rotateBasepoint n).symm D).parity = D.parity := rfl

/-- Rotating the base point forward `k` times rotates the underlying code `k` times. -/
@[simp] theorem code_rotateBasepoint_pow (D : IndexedGaussCode n) (k : ℕ) :
    ((rotateBasepoint n ^ k) D).code =
      (BasedOrientedGaussCode.rotateBasepoint n ^ k) D.code := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, code_rotateBasepoint, pow_succ, Equiv.Perm.mul_apply]

/-- Rotating the base point forward `k` times preserves crossing parities. -/
@[simp] theorem parity_rotateBasepoint_pow (D : IndexedGaussCode n) (k : ℕ) :
    ((rotateBasepoint n ^ k) D).parity = D.parity := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, parity_rotateBasepoint]

/-- Rotating the base point by an integer power `k` rotates the underlying code by `k`. -/
@[simp] theorem code_rotateBasepoint_zpow (D : IndexedGaussCode n) (k : ℤ) :
    ((rotateBasepoint n ^ k) D).code =
      (BasedOrientedGaussCode.rotateBasepoint n ^ k) D.code := by
  have h : Function.Semiconj (fun E : IndexedGaussCode n => E.code)
      (rotateBasepoint n) (BasedOrientedGaussCode.rotateBasepoint n) := fun _ => rfl
  exact h.perm_zpow_right k D

/-- Rotating the base point by an integer power `k` preserves crossing parities. -/
@[simp] theorem parity_rotateBasepoint_zpow (D : IndexedGaussCode n) (k : ℤ) :
    ((rotateBasepoint n ^ k) D).parity = D.parity := by
  have h : Function.Semiconj (fun E : IndexedGaussCode n => E.parity)
      (rotateBasepoint n) (1 : Equiv.Perm (Fin n → ZMod 2 × ZMod 2)) := fun _ => rfl
  simpa using h.perm_zpow_right k D

/-- Relabel the crossings of a parity-indexed Gauss code by `e : Fin n ≃ Fin n`. -/
@[expose] def relabel (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) : IndexedGaussCode n where
  code := D.code.relabel e
  parity := D.parity ∘ e.symm

/-- Relabelling transports the underlying based oriented Gauss code. -/
@[simp] theorem code_relabel (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) :
    (D.relabel e).code = D.code.relabel e := rfl

/-- Relabelling transports crossing parities along `e.symm`. -/
@[simp] theorem parity_relabel (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) (c : Fin n) :
    (D.relabel e).parity c = D.parity (e.symm c) := rfl

/-- Relabelling by the identity leaves the diagram unchanged. -/
@[simp] theorem relabel_refl (D : IndexedGaussCode n) :
    D.relabel (Equiv.refl (Fin n)) = D := by
  ext c <;> simp

/-- Successive relabellings compose. -/
@[simp] theorem relabel_relabel (D : IndexedGaussCode n) (e f : Fin n ≃ Fin n) :
    (D.relabel e).relabel f = D.relabel (e.trans f) := by
  ext c <;> simp

/-- Relabelling commutes with rotating the base point forward. -/
@[simp] theorem relabel_rotateBasepoint (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) :
    (rotateBasepoint n D).relabel e = rotateBasepoint n (D.relabel e) := by
  ext c <;> simp

/-- Relabelling commutes with rotating the base point backward. -/
@[simp] theorem relabel_rotateBasepoint_symm (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) :
    ((rotateBasepoint n).symm D).relabel e = (rotateBasepoint n).symm (D.relabel e) := by
  ext c <;> simp

/-- Insert a kink of trivial parity `0` at visit position `k`, with first-visit overness `o`
and crossing sign `s`. -/
@[expose] noncomputable def insertKink (D : IndexedGaussCode n) (k : Fin (2 * n + 1))
    (o : Bool) (s : ℤˣ) : IndexedGaussCode (n + 1) where
  code := D.code.insertKink k o s
  parity := Fin.lastCases 0 D.parity

/-- Underlying code after inserting a kink. -/
@[simp] theorem code_insertKink (D : IndexedGaussCode n) (k : Fin (2 * n + 1))
    (o : Bool) (s : ℤˣ) :
    (D.insertKink k o s).code = D.code.insertKink k o s := rfl

/-- Old crossings retain their parities after kink insertion. -/
@[simp] theorem parity_insertKink_castSucc (D : IndexedGaussCode n) (k : Fin (2 * n + 1))
    (o : Bool) (s : ℤˣ) (c : Fin n) :
    (D.insertKink k o s).parity c.castSucc = D.parity c := by
  simp [insertKink]

/-- The newly inserted kink crossing has trivial parity `0`. -/
@[simp] theorem parity_insertKink_last (D : IndexedGaussCode n) (k : Fin (2 * n + 1))
    (o : Bool) (s : ℤˣ) :
    (D.insertKink k o s).parity (Fin.last n) = 0 := by
  simp [insertKink]

/-- The setoid identifying parity-indexed Gauss codes up to basepoint rotation. -/
private def unbasedSetoid (n : ℕ) : Setoid (IndexedGaussCode n) :=
  Equiv.Perm.SameCycle.setoid (rotateBasepoint n)

end IndexedGaussCode

/-! ### Parity-indexed unbased oriented Gauss codes -/

/-- A parity-indexed unbased oriented Gauss code with `n` crossings, obtained by quotienting
`IndexedGaussCode n` by cyclic rotation of the base point. -/
def UnbasedIndexedGaussCode (n : ℕ) :=
  Quotient (IndexedGaussCode.unbasedSetoid n)

namespace IndexedGaussCode

variable {n : ℕ}

/-- Forget the base point of a parity-indexed Gauss code. -/
def forgetBasepoint (D : IndexedGaussCode n) : UnbasedIndexedGaussCode n :=
  Quotient.mk'' D

/-- Two based parity-indexed Gauss codes represent the same unbased diagram exactly when an
integral basepoint rotation relates them. -/
@[simp] theorem forgetBasepoint_eq_iff {D E : IndexedGaussCode n} :
    D.forgetBasepoint = E.forgetBasepoint ↔ ∃ k : ℤ, (rotateBasepoint n ^ k) D = E := by
  simp only [forgetBasepoint, UnbasedIndexedGaussCode, Quotient.eq_iff_equiv]
  rfl

/-- Rotating the base point forward does not change the unbased diagram. -/
@[simp] theorem forgetBasepoint_rotateBasepoint (D : IndexedGaussCode n) :
    (rotateBasepoint n D).forgetBasepoint = D.forgetBasepoint := by
  rw [forgetBasepoint_eq_iff]
  exact ⟨-1, by simp⟩

/-- Rotating the base point forward `k` times does not change the unbased diagram. -/
@[simp] theorem forgetBasepoint_rotateBasepoint_pow (D : IndexedGaussCode n) (k : ℕ) :
    ((rotateBasepoint n ^ k) D).forgetBasepoint = D.forgetBasepoint := by
  induction k generalizing D with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- Rotating the base point backward does not change the unbased diagram. -/
@[simp] theorem forgetBasepoint_rotateBasepoint_symm (D : IndexedGaussCode n) :
    ((rotateBasepoint n).symm D).forgetBasepoint = D.forgetBasepoint := by
  rw [forgetBasepoint_eq_iff]
  exact ⟨1, by simp⟩

end IndexedGaussCode

namespace UnbasedIndexedGaussCode

variable {n : ℕ}

/-- Descend a basepoint-invariant function on `IndexedGaussCode n` to
`UnbasedIndexedGaussCode n`. -/
protected def lift {α : Sort*} (f : IndexedGaussCode n → α)
    (h : ∀ D, f (IndexedGaussCode.rotateBasepoint n D) = f D) :
    UnbasedIndexedGaussCode n → α :=
  Quotient.lift f fun _ _ hDE => Equiv.Perm.SameCycle.apply_eq_of_apply_eq hDE h

/-- Evaluating a lifted function at `D.forgetBasepoint` recovers `f D`. -/
@[simp] protected theorem lift_forgetBasepoint {α : Sort*} (f : IndexedGaussCode n → α)
    (h : ∀ D, f (IndexedGaussCode.rotateBasepoint n D) = f D) (D : IndexedGaussCode n) :
    UnbasedIndexedGaussCode.lift f h D.forgetBasepoint = f D := by
  simp [UnbasedIndexedGaussCode.lift, IndexedGaussCode.forgetBasepoint]

/-- Induction principle on `UnbasedIndexedGaussCode n` by choosing a based representative. -/
@[elab_as_elim]
protected theorem inductionOn {motive : UnbasedIndexedGaussCode n → Prop}
    (u : UnbasedIndexedGaussCode n)
    (h : ∀ D : IndexedGaussCode n, motive D.forgetBasepoint) : motive u :=
  Quotient.inductionOn u h

/-- Forget the crossing parities, retaining the underlying `TauCeti.OrientedGaussCode n`. -/
def toOrientedGaussCode (u : UnbasedIndexedGaussCode n) : OrientedGaussCode n :=
  UnbasedIndexedGaussCode.lift (fun D => D.code.forgetBasepoint)
    (fun D => by simp) u

/-- Taking the underlying unbased oriented Gauss code commutes with `forgetBasepoint`. -/
@[simp] theorem toOrientedGaussCode_forgetBasepoint (D : IndexedGaussCode n) :
    D.forgetBasepoint.toOrientedGaussCode = D.code.forgetBasepoint := by
  simp [toOrientedGaussCode]

/-- The crossing parity map of an unbased diagram (well-defined since rotation fixes parities). -/
def parity (u : UnbasedIndexedGaussCode n) : Fin n → ZMod 2 × ZMod 2 :=
  UnbasedIndexedGaussCode.lift IndexedGaussCode.parity
    IndexedGaussCode.parity_rotateBasepoint u

/-- The crossing parities of `D.forgetBasepoint` equal those of `D`. -/
@[simp] theorem parity_forgetBasepoint (D : IndexedGaussCode n) :
    D.forgetBasepoint.parity = D.parity :=
  UnbasedIndexedGaussCode.lift_forgetBasepoint IndexedGaussCode.parity
    IndexedGaussCode.parity_rotateBasepoint D

/-- Relabel the crossings of an unbased parity-indexed Gauss code. -/
def relabel (u : UnbasedIndexedGaussCode n) (e : Fin n ≃ Fin n) :
    UnbasedIndexedGaussCode n :=
  Quotient.map' (fun D : IndexedGaussCode n => D.relabel e) (by
    intro D E h
    exact Equiv.Perm.SameCycle.map (τ := IndexedGaussCode.rotateBasepoint n)
      (g := fun D => D.relabel e) h fun D => IndexedGaussCode.relabel_rotateBasepoint D e) u

/-- Relabelling commutes with `forgetBasepoint`. -/
@[simp] theorem relabel_forgetBasepoint (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) :
    D.forgetBasepoint.relabel e = (D.relabel e).forgetBasepoint := by
  unfold relabel IndexedGaussCode.forgetBasepoint
  apply Quotient.map'_mk''

/-- Relabelling by the identity has no effect. -/
@[simp] theorem relabel_refl (u : UnbasedIndexedGaussCode n) :
    u.relabel (Equiv.refl (Fin n)) = u := by
  refine u.inductionOn fun D => ?_
  simp

/-- Successive relabellings compose. -/
@[simp] theorem relabel_relabel (u : UnbasedIndexedGaussCode n) (e f : Fin n ≃ Fin n) :
    (u.relabel e).relabel f = u.relabel (e.trans f) := by
  refine u.inductionOn fun D => ?_
  simp

/-- Relabelling commutes with forgetting parities. -/
@[simp] theorem toOrientedGaussCode_relabel (u : UnbasedIndexedGaussCode n)
    (e : Fin n ≃ Fin n) :
    (u.relabel e).toOrientedGaussCode = u.toOrientedGaussCode.relabel e := by
  refine u.inductionOn fun D => ?_
  simp

/-- Relabelling transports crossing parities along `e.symm`. -/
@[simp] theorem parity_relabel (u : UnbasedIndexedGaussCode n) (e : Fin n ≃ Fin n) (c : Fin n) :
    (u.relabel e).parity c = u.parity (e.symm c) := by
  refine u.inductionOn fun D => ?_
  simp

end UnbasedIndexedGaussCode

/-! ### Crossing-parity counts and Definition 1 (`a`-, `b`-, `c`-evenness) -/

namespace IndexedGaussCode

variable {n : ℕ}

/-- The number of crossings of `D` having parity `p`. -/
@[expose] def parityCount (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) : ℕ :=
  (Finset.univ.filter fun c : Fin n => D.parity c = p).card

/-- Unfolding lemma for `IndexedGaussCode.parityCount`. -/
theorem parityCount_def (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    D.parityCount p = (Finset.univ.filter fun c : Fin n => D.parity c = p).card := rfl

/-- Sum-of-indicators expression for `parityCount`. -/
theorem parityCount_eq_sum (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    D.parityCount p = ∑ c : Fin n, if D.parity c = p then 1 else 0 := by
  rw [parityCount, Finset.card_filter]

/-- Basepoint rotation preserves crossing-parity counts. -/
@[simp] theorem parityCount_rotateBasepoint (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    (rotateBasepoint n D).parityCount p = D.parityCount p := rfl

/-- Basepoint backward rotation preserves crossing-parity counts. -/
@[simp] theorem parityCount_rotateBasepoint_symm (D : IndexedGaussCode n)
    (p : ZMod 2 × ZMod 2) :
    ((rotateBasepoint n).symm D).parityCount p = D.parityCount p := rfl

/-- Relabelling crossings preserves crossing-parity counts. -/
@[simp] theorem parityCount_relabel (D : IndexedGaussCode n) (e : Fin n ≃ Fin n)
    (p : ZMod 2 × ZMod 2) :
    (D.relabel e).parityCount p = D.parityCount p := by
  simp only [parityCount_eq_sum, parity_relabel]
  exact e.symm.sum_comp (fun c => if D.parity c = p then 1 else 0)

/-- Inserting a kink leaves the count of every nontrivial crossing parity unchanged. -/
@[simp] theorem parityCount_insertKink_of_ne_zero (D : IndexedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    (D.insertKink k o s).parityCount p = D.parityCount p := by
  simp only [parityCount_eq_sum, Fin.sum_univ_castSucc, parity_insertKink_castSucc,
    parity_insertKink_last]
  simp [hp.symm]

/-- Inserting a kink increases the count of trivial-parity crossings by `1`. -/
@[simp] theorem parityCount_insertKink_zero (D : IndexedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) :
    (D.insertKink k o s).parityCount 0 = D.parityCount 0 + 1 := by
  rw [parityCount_eq_sum, parityCount_eq_sum, Fin.sum_univ_castSucc]
  simp

/-- A diagram `D` is `p`-even if the number of crossings of parity `p` is even. -/
@[expose] def IsParityEven (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) : Prop :=
  Even (D.parityCount p)

/-- A diagram `D` is `a`-even if the number of `a`-crossings is even. -/
@[expose] def IsAEven (D : IndexedGaussCode n) : Prop := D.IsParityEven idxA

/-- A diagram `D` is `b`-even if the number of `b`-crossings is even. -/
@[expose] def IsBEven (D : IndexedGaussCode n) : Prop := D.IsParityEven idxB

/-- A diagram `D` is `c`-even if the number of `c`-crossings is even. -/
@[expose] def IsCEven (D : IndexedGaussCode n) : Prop := D.IsParityEven idxC

/-- A diagram `D` is `p`-odd if the number of crossings of parity `p` is odd. -/
@[expose] def IsParityOdd (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) : Prop :=
  Odd (D.parityCount p)

/-- A diagram `D` is `a`-odd if the number of `a`-crossings is odd. -/
@[expose] def IsAOdd (D : IndexedGaussCode n) : Prop := D.IsParityOdd idxA

/-- A diagram `D` is `b`-odd if the number of `b`-crossings is odd. -/
@[expose] def IsBOdd (D : IndexedGaussCode n) : Prop := D.IsParityOdd idxB

/-- A diagram `D` is `c`-odd if the number of `c`-crossings is odd. -/
@[expose] def IsCOdd (D : IndexedGaussCode n) : Prop := D.IsParityOdd idxC

/-- Unfolding lemma for `IsParityEven`. -/
theorem isParityEven_def (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    D.IsParityEven p ↔ Even (D.parityCount p) := Iff.rfl

/-- Unfolding lemma for `IsAEven`. -/
theorem isAEven_def (D : IndexedGaussCode n) : D.IsAEven ↔ D.IsParityEven idxA := Iff.rfl

/-- Unfolding lemma for `IsBEven`. -/
theorem isBEven_def (D : IndexedGaussCode n) : D.IsBEven ↔ D.IsParityEven idxB := Iff.rfl

/-- Unfolding lemma for `IsCEven`. -/
theorem isCEven_def (D : IndexedGaussCode n) : D.IsCEven ↔ D.IsParityEven idxC := Iff.rfl

/-- Unfolding lemma for `IsParityOdd`. -/
theorem isParityOdd_def (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    D.IsParityOdd p ↔ Odd (D.parityCount p) := Iff.rfl

/-- A diagram is `p`-odd if and only if it is not `p`-even. -/
theorem isParityOdd_iff_not_isParityEven (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    D.IsParityOdd p ↔ ¬ D.IsParityEven p :=
  Nat.not_even_iff_odd.symm

/-- A diagram is `a`-odd if and only if it is not `a`-even. -/
theorem isAOdd_iff_not_isAEven (D : IndexedGaussCode n) : D.IsAOdd ↔ ¬ D.IsAEven :=
  D.isParityOdd_iff_not_isParityEven idxA

/-- A diagram is `b`-odd if and only if it is not `b`-even. -/
theorem isBOdd_iff_not_isBEven (D : IndexedGaussCode n) : D.IsBOdd ↔ ¬ D.IsBEven :=
  D.isParityOdd_iff_not_isParityEven idxB

/-- A diagram is `c`-odd if and only if it is not `c`-even. -/
theorem isCOdd_iff_not_isCEven (D : IndexedGaussCode n) : D.IsCOdd ↔ ¬ D.IsCEven :=
  D.isParityOdd_iff_not_isParityEven idxC

end IndexedGaussCode

namespace UnbasedIndexedGaussCode

variable {n : ℕ}

/-- The number of crossings of `u` having parity `p`. -/
@[expose] def parityCount (u : UnbasedIndexedGaussCode n) (p : ZMod 2 × ZMod 2) : ℕ :=
  (Finset.univ.filter fun c : Fin n => u.parity c = p).card

/-- Unfolding lemma for `UnbasedIndexedGaussCode.parityCount`. -/
theorem parityCount_def (u : UnbasedIndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    u.parityCount p = (Finset.univ.filter fun c : Fin n => u.parity c = p).card := rfl

/-- The crossing-parity count of `D.forgetBasepoint` equals that of `D`. -/
@[simp] theorem parityCount_forgetBasepoint (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    D.forgetBasepoint.parityCount p = D.parityCount p := by
  simp [parityCount, IndexedGaussCode.parityCount]

/-- Relabelling crossings preserves crossing-parity counts of an unbased diagram. -/
@[simp] theorem parityCount_relabel (u : UnbasedIndexedGaussCode n) (e : Fin n ≃ Fin n)
    (p : ZMod 2 × ZMod 2) :
    (u.relabel e).parityCount p = u.parityCount p := by
  refine u.inductionOn fun D => ?_
  simp

/-- An unbased diagram `u` is `p`-even if the number of crossings of parity `p` is even. -/
@[expose] def IsParityEven (u : UnbasedIndexedGaussCode n) (p : ZMod 2 × ZMod 2) : Prop :=
  Even (u.parityCount p)

/-- An unbased diagram `u` is `a`-even if the number of `a`-crossings is even. -/
@[expose] def IsAEven (u : UnbasedIndexedGaussCode n) : Prop := u.IsParityEven idxA

/-- An unbased diagram `u` is `b`-even if the number of `b`-crossings is even. -/
@[expose] def IsBEven (u : UnbasedIndexedGaussCode n) : Prop := u.IsParityEven idxB

/-- An unbased diagram `u` is `c`-even if the number of `c`-crossings is even. -/
@[expose] def IsCEven (u : UnbasedIndexedGaussCode n) : Prop := u.IsParityEven idxC

/-- An unbased diagram `u` is `p`-odd if the number of crossings of parity `p` is odd. -/
@[expose] def IsParityOdd (u : UnbasedIndexedGaussCode n) (p : ZMod 2 × ZMod 2) : Prop :=
  Odd (u.parityCount p)

/-- An unbased diagram `u` is `a`-odd if the number of `a`-crossings is odd. -/
@[expose] def IsAOdd (u : UnbasedIndexedGaussCode n) : Prop := u.IsParityOdd idxA

/-- An unbased diagram `u` is `b`-odd if the number of `b`-crossings is odd. -/
@[expose] def IsBOdd (u : UnbasedIndexedGaussCode n) : Prop := u.IsParityOdd idxB

/-- An unbased diagram `u` is `c`-odd if the number of `c`-crossings is odd. -/
@[expose] def IsCOdd (u : UnbasedIndexedGaussCode n) : Prop := u.IsParityOdd idxC

/-- `D.forgetBasepoint` is `p`-even iff `D` is `p`-even. -/
@[simp] theorem isParityEven_forgetBasepoint (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2) :
    D.forgetBasepoint.IsParityEven p ↔ D.IsParityEven p := by
  simp [IsParityEven, IndexedGaussCode.IsParityEven]

/-- `D.forgetBasepoint` is `a`-even iff `D` is `a`-even. -/
@[simp] theorem isAEven_forgetBasepoint (D : IndexedGaussCode n) :
    D.forgetBasepoint.IsAEven ↔ D.IsAEven := by
  simp [IsAEven, IndexedGaussCode.IsAEven]

/-- `D.forgetBasepoint` is `b`-even iff `D` is `b`-even. -/
@[simp] theorem isBEven_forgetBasepoint (D : IndexedGaussCode n) :
    D.forgetBasepoint.IsBEven ↔ D.IsBEven := by
  simp [IsBEven, IndexedGaussCode.IsBEven]

/-- `D.forgetBasepoint` is `c`-even iff `D` is `c`-even. -/
@[simp] theorem isCEven_forgetBasepoint (D : IndexedGaussCode n) :
    D.forgetBasepoint.IsCEven ↔ D.IsCEven := by
  simp [IsCEven, IndexedGaussCode.IsCEven]

/-- An unbased diagram is `p`-odd iff it is not `p`-even. -/
theorem isParityOdd_iff_not_isParityEven (u : UnbasedIndexedGaussCode n)
    (p : ZMod 2 × ZMod 2) :
    u.IsParityOdd p ↔ ¬ u.IsParityEven p :=
  Nat.not_even_iff_odd.symm

/-- An unbased diagram is `a`-odd iff it is not `a`-even. -/
theorem isAOdd_iff_not_isAEven (u : UnbasedIndexedGaussCode n) : u.IsAOdd ↔ ¬ u.IsAEven :=
  u.isParityOdd_iff_not_isParityEven idxA

/-- An unbased diagram is `b`-odd iff it is not `b`-even. -/
theorem isBOdd_iff_not_isBEven (u : UnbasedIndexedGaussCode n) : u.IsBOdd ↔ ¬ u.IsBEven :=
  u.isParityOdd_iff_not_isParityEven idxB

/-- An unbased diagram is `c`-odd iff it is not `c`-even. -/
theorem isCOdd_iff_not_isCEven (u : UnbasedIndexedGaussCode n) : u.IsCOdd ↔ ¬ u.IsCEven :=
  u.isParityOdd_iff_not_isParityEven idxC

end UnbasedIndexedGaussCode

/-! ### Parity-respecting Reidemeister moves -/

/-- Crossing relabelling step between parity-indexed Gauss codes. -/
@[expose] def IsRelabelStep {n : ℕ} (D D' : IndexedGaussCode n) : Prop :=
  ∃ e : Fin n ≃ Fin n, D' = D.relabel e

/-- First Reidemeister move: inserting a kink of trivial parity `0`. -/
@[expose] def IsR1Step {n : ℕ} (D : IndexedGaussCode n) (D' : IndexedGaussCode (n + 1)) : Prop :=
  ∃ (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ), D' = D.insertKink k o s

/-- Second Reidemeister move: creating a bigon of two crossings `x = (Fin.last n).castSucc` and
`y = Fin.last (n + 1)` with identical parity, opposite crossing signs, and adjacent visits
`(p₀, p₁)` on one strand and `(q₀, q₁)` on the opposite strand (covering both parallel and
anti-parallel orientations). -/
@[expose] def IsR2Step {n : ℕ} (D : IndexedGaussCode n) (D' : IndexedGaussCode (n + 2)) : Prop :=
  let x : Fin (n + 2) := (Fin.last n).castSucc
  let y : Fin (n + 2) := Fin.last (n + 1)
  ∃ (vEmb : Fin (2 * n) → Fin (2 * (n + 2))) (p₀ p₁ q₀ q₁ : Fin (2 * (n + 2))),
    StrictMono vEmb ∧
    p₁.val = p₀.val + 1 ∧
    q₁.val = q₀.val + 1 ∧
    p₀ ≠ q₀ ∧ p₀ ≠ q₁ ∧ p₁ ≠ q₀ ∧ p₁ ≠ q₁ ∧
    (∀ i : Fin (2 * (n + 2)),
      i ∈ Set.range vEmb ↔ i ≠ p₀ ∧ i ≠ p₁ ∧ i ≠ q₀ ∧ i ≠ q₁) ∧
    (∀ j : Fin (2 * n), D'.code.visit (vEmb j) = (D.code.visit j).castAdd 2) ∧
    (∀ j : Fin (2 * n), D'.code.over (vEmb j) = D.code.over j) ∧
    (∀ c : Fin n, D'.code.sign (c.castAdd 2) = D.code.sign c) ∧
    (∀ c : Fin n, D'.parity (c.castAdd 2) = D.parity c) ∧
    ((D'.code.visit p₀ = x ∧ D'.code.visit p₁ = y) ∨
      (D'.code.visit p₀ = y ∧ D'.code.visit p₁ = x)) ∧
    ((D'.code.visit q₀ = x ∧ D'.code.visit q₁ = y) ∨
      (D'.code.visit q₀ = y ∧ D'.code.visit q₁ = x)) ∧
    D'.code.over p₀ = D'.code.over p₁ ∧
    D'.code.sign x = -D'.code.sign y ∧
    D'.parity x = D'.parity y

/-- Third Reidemeister move: sliding one strand across a crossing of two others along three
pairwise disjoint adjacent visit pairs `(i₁, j₁)` (top strand: both over), `(i₂, j₂)` (middle
strand: `c₁₂` under, `c₂₃` over), and `(i₃, j₃)` (bottom strand: both under), where the three
crossings satisfy `D.parity c₁₂ + D.parity c₁₃ + D.parity c₂₃ = 0`. -/
@[expose] def IsR3Step {n : ℕ} (D D' : IndexedGaussCode n) : Prop :=
  ∃ (c₁₂ c₁₃ c₂₃ : Fin n) (i₁ j₁ i₂ j₂ i₃ j₃ : Fin (2 * n)),
    c₁₂ ≠ c₁₃ ∧ c₁₂ ≠ c₂₃ ∧ c₁₃ ≠ c₂₃ ∧
    j₁.val = i₁.val + 1 ∧ j₂.val = i₂.val + 1 ∧ j₃.val = i₃.val + 1 ∧
    i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    i₁ ≠ i₃ ∧ i₁ ≠ j₃ ∧ j₁ ≠ i₃ ∧ j₁ ≠ j₃ ∧
    i₂ ≠ i₃ ∧ i₂ ≠ j₃ ∧ j₂ ≠ i₃ ∧ j₂ ≠ j₃ ∧
    ((D.code.visit i₁ = c₁₂ ∧ D.code.visit j₁ = c₁₃) ∨
      (D.code.visit i₁ = c₁₃ ∧ D.code.visit j₁ = c₁₂)) ∧
    D.code.over i₁ = true ∧ D.code.over j₁ = true ∧
    ((D.code.visit i₂ = c₁₂ ∧ D.code.visit j₂ = c₂₃) ∨
      (D.code.visit i₂ = c₂₃ ∧ D.code.visit j₂ = c₁₂)) ∧
    (D.code.visit i₂ = c₁₂ → D.code.over i₂ = false) ∧
    (D.code.visit i₂ = c₂₃ → D.code.over i₂ = true) ∧
    (D.code.visit j₂ = c₁₂ → D.code.over j₂ = false) ∧
    (D.code.visit j₂ = c₂₃ → D.code.over j₂ = true) ∧
    ((D.code.visit i₃ = c₁₃ ∧ D.code.visit j₃ = c₂₃) ∨
      (D.code.visit i₃ = c₂₃ ∧ D.code.visit j₃ = c₁₃)) ∧
    D.code.over i₃ = false ∧ D.code.over j₃ = false ∧
    D.parity c₁₂ + D.parity c₁₃ + D.parity c₂₃ = 0 ∧
    D'.parity = D.parity ∧
    D'.code.sign = D.code.sign ∧
    let σ := Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ * Equiv.swap i₃ j₃
    D'.code.visit = D.code.visit ∘ σ ∧
    D'.code.over = D.code.over ∘ σ

/-- Sign coherence around an oriented R3 triangle `(c₁₂, c₁₃, c₂₃)` realized on a surface:
each crossing's sign matches the product of the oriented strand traversal directions and a shared
orientation sign `ε ∈ {±1}` of the triangle's 2-cell. -/
@[expose] def IsTriangleSignCoherent {n : ℕ} (D : IndexedGaussCode n)
    (c₁₂ c₁₃ c₂₃ : Fin n) (i₁ i₂ i₃ : Fin (2 * n)) : Prop :=
  let d₁ : ℤˣ := if D.code.visit i₁ = c₁₂ then 1 else -1
  let d₂ : ℤˣ := if D.code.visit i₂ = c₁₂ then 1 else -1
  let d₃ : ℤˣ := if D.code.visit i₃ = c₁₃ then 1 else -1
  ∃ ε : ℤˣ,
    D.code.sign c₁₂ = ε * d₁ * d₂ ∧
    D.code.sign c₁₃ = ε * d₁ * d₃ ∧
    D.code.sign c₂₃ = ε * d₂ * d₃

/-- Symmetry of `IsR3Step`: applying the same three-pair swap to `D'` returns to `D`. -/
theorem isR3Step_symm {n : ℕ} {D D' : IndexedGaussCode n} (h : IsR3Step D D') :
    IsR3Step D' D := by
  rcases h with ⟨c₁₂, c₁₃, c₂₃, i₁, j₁, i₂, j₂, i₃, j₃,
    hc₁₂, hc₁₃, hc₂₃, hj₁, hj₂, hj₃,
    h12a, h12b, h12c, h12d, h13a, h13b, h13c, h13d, h23a, h23b, h23c, h23d,
    hv₁, ho₁i, ho₁j, hv₂, ho₂ia, ho₂ib, ho₂ja, ho₂jb, hv₃, ho₃i, ho₃j,
    hpar_sum, hpar, hsign, hvis, hover⟩
  let σ := Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ * Equiv.swap i₃ j₃
  have hσi₁ : σ i₁ = j₁ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h13a h13b,
      Equiv.swap_apply_of_ne_of_ne h12a h12b]
  have hσj₁ : σ j₁ = i₁ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h13c h13d,
      Equiv.swap_apply_of_ne_of_ne h12c h12d]
  have hσi₂ : σ i₂ = j₂ := by
    have h₁ : Equiv.swap i₃ j₃ i₂ = i₂ := Equiv.swap_apply_of_ne_of_ne h23a h23b
    have h₂ : Equiv.swap i₂ j₂ i₂ = j₂ := Equiv.swap_apply_left i₂ j₂
    have h₃ : Equiv.swap i₁ j₁ j₂ = j₂ := Equiv.swap_apply_of_ne_of_ne h12b.symm h12d.symm
    simp [σ, h₁, h₂, h₃]
  have hσj₂ : σ j₂ = i₂ := by
    have h₁ : Equiv.swap i₃ j₃ j₂ = j₂ := Equiv.swap_apply_of_ne_of_ne h23c h23d
    have h₂ : Equiv.swap i₂ j₂ j₂ = i₂ := Equiv.swap_apply_right i₂ j₂
    have h₃ : Equiv.swap i₁ j₁ i₂ = i₂ := Equiv.swap_apply_of_ne_of_ne h12a.symm h12c.symm
    simp [σ, h₁, h₂, h₃]
  have hσi₃ : σ i₃ = j₃ := by
    have h₁ : Equiv.swap i₃ j₃ i₃ = j₃ := Equiv.swap_apply_left i₃ j₃
    have h₂ : Equiv.swap i₂ j₂ j₃ = j₃ := Equiv.swap_apply_of_ne_of_ne h23b.symm h23d.symm
    have h₃ : Equiv.swap i₁ j₁ j₃ = j₃ := Equiv.swap_apply_of_ne_of_ne h13b.symm h13d.symm
    simp [σ, h₁, h₂, h₃]
  have hσj₃ : σ j₃ = i₃ := by
    have h₁ : Equiv.swap i₃ j₃ j₃ = i₃ := Equiv.swap_apply_right i₃ j₃
    have h₂ : Equiv.swap i₂ j₂ i₃ = i₃ := Equiv.swap_apply_of_ne_of_ne h23a.symm h23c.symm
    have h₃ : Equiv.swap i₁ j₁ i₃ = i₃ := Equiv.swap_apply_of_ne_of_ne h13a.symm h13c.symm
    simp [σ, h₁, h₂, h₃]
  have hσ_sq : ∀ x, σ (σ x) = x := by
    intro x
    by_cases hx₁ : x = i₁
    · rw [hx₁, hσi₁, hσj₁]
    by_cases hx₂ : x = j₁
    · rw [hx₂, hσj₁, hσi₁]
    by_cases hx₃ : x = i₂
    · rw [hx₃, hσi₂, hσj₂]
    by_cases hx₄ : x = j₂
    · rw [hx₄, hσj₂, hσi₂]
    by_cases hx₅ : x = i₃
    · rw [hx₅, hσi₃, hσj₃]
    by_cases hx₆ : x = j₃
    · rw [hx₆, hσj₃, hσi₃]
    have hfix : σ x = x := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne hx₅ hx₆,
        Equiv.swap_apply_of_ne_of_ne hx₃ hx₄, Equiv.swap_apply_of_ne_of_ne hx₁ hx₂]
    rw [hfix, hfix]
  have hvis_apply : ∀ x, D'.code.visit x = D.code.visit (σ x) := fun x => congrFun hvis x
  have hover_apply : ∀ x, D'.code.over x = D.code.over (σ x) := fun x => congrFun hover x
  refine ⟨c₁₂, c₁₃, c₂₃, i₁, j₁, i₂, j₂, i₃, j₃,
    hc₁₂, hc₁₃, hc₂₃, hj₁, hj₂, hj₃,
    h12a, h12b, h12c, h12d, h13a, h13b, h13c, h13d, h23a, h23b, h23c, h23d,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpar.symm, hsign.symm, ?_, ?_⟩
  · rw [hvis_apply i₁, hvis_apply j₁, hσi₁, hσj₁]
    rcases hv₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rw [hover_apply i₁, hσi₁]; exact ho₁j
  · rw [hover_apply j₁, hσj₁]; exact ho₁i
  · rw [hvis_apply i₂, hvis_apply j₂, hσi₂, hσj₂]
    rcases hv₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rw [hvis_apply i₂, hover_apply i₂, hσi₂]; exact ho₂ja
  · rw [hvis_apply i₂, hover_apply i₂, hσi₂]; exact ho₂jb
  · rw [hvis_apply j₂, hover_apply j₂, hσj₂]; exact ho₂ia
  · rw [hvis_apply j₂, hover_apply j₂, hσj₂]; exact ho₂ib
  · rw [hvis_apply i₃, hvis_apply j₃, hσi₃, hσj₃]
    rcases hv₃ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rw [hover_apply i₃, hσi₃]; exact ho₃j
  · rw [hover_apply j₃, hσj₃]; exact ho₃i
  · rw [hpar]; exact hpar_sum
  · funext x
    change D.code.visit x = D'.code.visit (σ x)
    rw [hvis_apply (σ x), hσ_sq x]
  · funext x
    change D.code.over x = D'.code.over (σ x)
    rw [hover_apply (σ x), hσ_sq x]

/-- Elementary parity-respecting Reidemeister step on based (long) indexed Gauss diagrams. -/
inductive LongIndexedStep : (Σ n, IndexedGaussCode n) → (Σ n, IndexedGaussCode n) → Prop
  | relabel {n : ℕ} {D D' : IndexedGaussCode n} :
      IsRelabelStep D D' → LongIndexedStep ⟨n, D⟩ ⟨n, D'⟩
  | r1 {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 1)} :
      IsR1Step D D' → LongIndexedStep ⟨n, D⟩ ⟨n + 1, D'⟩
  | r2 {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 2)} :
      IsR2Step D D' → LongIndexedStep ⟨n, D⟩ ⟨n + 2, D'⟩
  | r3 {n : ℕ} {D D' : IndexedGaussCode n} :
      IsR3Step D D' → LongIndexedStep ⟨n, D⟩ ⟨n, D'⟩

/-- Parity-respecting Reidemeister equivalence on based (long) indexed Gauss diagrams. -/
@[expose] def LongIndexedEquiv :
    (Σ n, IndexedGaussCode n) → (Σ n, IndexedGaussCode n) → Prop :=
  Relation.EqvGen LongIndexedStep

/-- `LongIndexedEquiv` is an equivalence relation. -/
theorem longIndexedEquiv_equivalence : Equivalence LongIndexedEquiv :=
  Relation.EqvGen.is_equivalence _

/-- Reflexivity of `LongIndexedEquiv`. -/
@[refl] theorem longIndexedEquiv_refl (x : Σ n, IndexedGaussCode n) :
    LongIndexedEquiv x x :=
  Relation.EqvGen.refl x

/-- Symmetry of `LongIndexedEquiv`. -/
@[symm] theorem longIndexedEquiv_symm {x y : Σ n, IndexedGaussCode n}
    (h : LongIndexedEquiv x y) : LongIndexedEquiv y x :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `LongIndexedEquiv`. -/
@[trans] theorem longIndexedEquiv_trans {x y z : Σ n, IndexedGaussCode n}
    (hxy : LongIndexedEquiv x y) (hyz : LongIndexedEquiv y z) : LongIndexedEquiv x z :=
  Relation.EqvGen.trans _ _ _ hxy hyz

/-- Elementary Reidemeister step on compact (unbased) parity-indexed Gauss diagrams, lifted across
arbitrary basepoint rotations of representatives so moves may cross the base point. -/
@[expose] def CompactIndexedStep :
    (Σ n, UnbasedIndexedGaussCode n) → (Σ n, UnbasedIndexedGaussCode n) → Prop
  | ⟨n₁, u₁⟩, ⟨n₂, u₂⟩ =>
    ∃ (d₁ : IndexedGaussCode n₁) (d₂ : IndexedGaussCode n₂),
      d₁.forgetBasepoint = u₁ ∧ d₂.forgetBasepoint = u₂ ∧
      LongIndexedStep ⟨n₁, d₁⟩ ⟨n₂, d₂⟩

/-- Parity-respecting Reidemeister equivalence on compact (unbased) indexed Gauss diagrams. -/
@[expose] def CompactIndexedEquiv :
    (Σ n, UnbasedIndexedGaussCode n) → (Σ n, UnbasedIndexedGaussCode n) → Prop :=
  Relation.EqvGen CompactIndexedStep

/-- `CompactIndexedEquiv` is an equivalence relation. -/
theorem compactIndexedEquiv_equivalence : Equivalence CompactIndexedEquiv :=
  Relation.EqvGen.is_equivalence _

/-- Reflexivity of `CompactIndexedEquiv`. -/
@[refl] theorem compactIndexedEquiv_refl (x : Σ n, UnbasedIndexedGaussCode n) :
    CompactIndexedEquiv x x :=
  Relation.EqvGen.refl x

/-- Symmetry of `CompactIndexedEquiv`. -/
@[symm] theorem compactIndexedEquiv_symm {x y : Σ n, UnbasedIndexedGaussCode n}
    (h : CompactIndexedEquiv x y) : CompactIndexedEquiv y x :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `CompactIndexedEquiv`. -/
@[trans] theorem compactIndexedEquiv_trans {x y z : Σ n, UnbasedIndexedGaussCode n}
    (hxy : CompactIndexedEquiv x y) (hyz : CompactIndexedEquiv y z) :
    CompactIndexedEquiv x z :=
  Relation.EqvGen.trans _ _ _ hxy hyz

private theorem compactIndexedEquiv_of_longIndexedEquiv_aux
    {x y : Σ n, IndexedGaussCode n} (h : LongIndexedEquiv x y) :
    CompactIndexedEquiv ⟨x.1, x.2.forgetBasepoint⟩ ⟨y.1, y.2.forgetBasepoint⟩ := by
  induction h with
  | rel a b hab =>
    rcases a with ⟨na, da⟩
    rcases b with ⟨nb, db⟩
    exact Relation.EqvGen.rel _ _ ⟨da, db, rfl, rfl, hab⟩
  | refl a =>
    rcases a with ⟨na, da⟩
    exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Long-knot Reidemeister equivalence descends to compact-knot Reidemeister equivalence. -/
theorem compactIndexedEquiv_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    CompactIndexedEquiv ⟨n, D.forgetBasepoint⟩ ⟨m, D'.forgetBasepoint⟩ :=
  compactIndexedEquiv_of_longIndexedEquiv_aux h

/-- Relabelling crossings induces a compact Reidemeister equivalence. -/
theorem compactIndexedEquiv_relabel {n : ℕ} (u : UnbasedIndexedGaussCode n)
    (e : Fin n ≃ Fin n) :
    CompactIndexedEquiv ⟨n, u⟩ ⟨n, u.relabel e⟩ := by
  refine u.inductionOn fun D => ?_
  rw [UnbasedIndexedGaussCode.relabel_forgetBasepoint]
  exact Relation.EqvGen.rel _ _ ⟨D, D.relabel e, rfl, rfl, LongIndexedStep.relabel ⟨e, rfl⟩⟩

/-- Crossing relabelling induces a long-knot Reidemeister equivalence. -/
theorem longIndexedEquiv_relabel {n : ℕ} {D D' : IndexedGaussCode n} (h : IsRelabelStep D D') :
    LongIndexedEquiv ⟨n, D⟩ ⟨n, D'⟩ :=
  Relation.EqvGen.rel _ _ (LongIndexedStep.relabel h)

/-- An R1 move induces a long-knot Reidemeister equivalence. -/
theorem longIndexedEquiv_r1 {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 1)}
    (h : IsR1Step D D') : LongIndexedEquiv ⟨n, D⟩ ⟨n + 1, D'⟩ :=
  Relation.EqvGen.rel _ _ (LongIndexedStep.r1 h)

/-- An R2 move induces a long-knot Reidemeister equivalence. -/
theorem longIndexedEquiv_r2 {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 2)}
    (h : IsR2Step D D') : LongIndexedEquiv ⟨n, D⟩ ⟨n + 2, D'⟩ :=
  Relation.EqvGen.rel _ _ (LongIndexedStep.r2 h)

/-- An R3 move induces a long-knot Reidemeister equivalence. -/
theorem longIndexedEquiv_r3 {n : ℕ} {D D' : IndexedGaussCode n} (h : IsR3Step D D') :
    LongIndexedEquiv ⟨n, D⟩ ⟨n, D'⟩ :=
  Relation.EqvGen.rel _ _ (LongIndexedStep.r3 h)

/-- An R1 move on representatives induces a compact Reidemeister equivalence. -/
theorem compactIndexedEquiv_r1 {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 1)}
    (h : IsR1Step D D') :
    CompactIndexedEquiv ⟨n, D.forgetBasepoint⟩ ⟨n + 1, D'.forgetBasepoint⟩ :=
  Relation.EqvGen.rel _ _ ⟨D, D', rfl, rfl, LongIndexedStep.r1 h⟩

/-- An R2 move on representatives induces a compact Reidemeister equivalence. -/
theorem compactIndexedEquiv_r2 {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 2)}
    (h : IsR2Step D D') :
    CompactIndexedEquiv ⟨n, D.forgetBasepoint⟩ ⟨n + 2, D'.forgetBasepoint⟩ :=
  Relation.EqvGen.rel _ _ ⟨D, D', rfl, rfl, LongIndexedStep.r2 h⟩

/-- An R3 move on representatives induces a compact Reidemeister equivalence. -/
theorem compactIndexedEquiv_r3 {n : ℕ} {D D' : IndexedGaussCode n} (h : IsR3Step D D') :
    CompactIndexedEquiv ⟨n, D.forgetBasepoint⟩ ⟨n, D'.forgetBasepoint⟩ :=
  Relation.EqvGen.rel _ _ ⟨D, D', rfl, rfl, LongIndexedStep.r3 h⟩

/-- In any second Reidemeister bigon, the visits `(p₀, p₁)` on the first strand are partnered with
`(q₀, q₁)` on the second strand (in either parallel or anti-parallel order), forcing both visits
`q₀` and `q₁` to have the opposite over/under status from `p₀` and `p₁`. -/
theorem isR2Step_partner_and_over {n : ℕ} {D' : IndexedGaussCode (n + 2)}
    {p₀ p₁ q₀ q₁ : Fin (2 * (n + 2))}
    (hpq₀ : p₀ ≠ q₀) (hpq₁ : p₀ ≠ q₁) (hp₁q₀ : p₁ ≠ q₀) (hp₁q₁ : p₁ ≠ q₁)
    (hvp : (D'.code.visit p₀ = (Fin.last n).castSucc ∧ D'.code.visit p₁ = Fin.last (n + 1)) ∨
      (D'.code.visit p₀ = Fin.last (n + 1) ∧ D'.code.visit p₁ = (Fin.last n).castSucc))
    (hvq : (D'.code.visit q₀ = (Fin.last n).castSucc ∧ D'.code.visit q₁ = Fin.last (n + 1)) ∨
      (D'.code.visit q₀ = Fin.last (n + 1) ∧ D'.code.visit q₁ = (Fin.last n).castSucc))
    (hop : D'.code.over p₀ = D'.code.over p₁) :
    ((D'.code.partner.val p₀ = q₀ ∧ D'.code.partner.val p₁ = q₁) ∨
      (D'.code.partner.val p₀ = q₁ ∧ D'.code.partner.val p₁ = q₀)) ∧
    D'.code.over q₀ = !D'.code.over p₀ ∧
    D'.code.over q₁ = !D'.code.over p₀ := by
  have hpartner_of_eq : ∀ {u v : Fin (2 * (n + 2))}, u ≠ v →
      D'.code.visit u = D'.code.visit v → D'.code.partner.val u = v := by
    intro u v huv hvis
    rcases (D'.code.visit_eq_iff u v).mp hvis with rfl | h
    · exact (huv rfl).elim
    · exact h.symm
  rcases hvp with ⟨hp₀x, hp₁y⟩ | ⟨hp₀y, hp₁x⟩ <;> rcases hvq with ⟨hq₀x, hq₁y⟩ | ⟨hq₀y, hq₁x⟩
  · have h₀ : D'.code.partner.val p₀ = q₀ := hpartner_of_eq hpq₀ (hp₀x.trans hq₀x.symm)
    have h₁ : D'.code.partner.val p₁ = q₁ := hpartner_of_eq hp₁q₁ (hp₁y.trans hq₁y.symm)
    refine ⟨Or.inl ⟨h₀, h₁⟩, ?_, ?_⟩
    · rw [← h₀, D'.code.over_partner]
    · rw [← h₁, D'.code.over_partner, hop]
  · have h₀ : D'.code.partner.val p₀ = q₁ := hpartner_of_eq hpq₁ (hp₀x.trans hq₁x.symm)
    have h₁ : D'.code.partner.val p₁ = q₀ := hpartner_of_eq hp₁q₀ (hp₁y.trans hq₀y.symm)
    refine ⟨Or.inr ⟨h₀, h₁⟩, ?_, ?_⟩
    · rw [← h₁, D'.code.over_partner, hop]
    · rw [← h₀, D'.code.over_partner]
  · have h₀ : D'.code.partner.val p₀ = q₁ := hpartner_of_eq hpq₁ (hp₀y.trans hq₁y.symm)
    have h₁ : D'.code.partner.val p₁ = q₀ := hpartner_of_eq hp₁q₀ (hp₁x.trans hq₀x.symm)
    refine ⟨Or.inr ⟨h₀, h₁⟩, ?_, ?_⟩
    · rw [← h₁, D'.code.over_partner, hop]
    · rw [← h₀, D'.code.over_partner]
  · have h₀ : D'.code.partner.val p₀ = q₀ := hpartner_of_eq hpq₀ (hp₀y.trans hq₀y.symm)
    have h₁ : D'.code.partner.val p₁ = q₁ := hpartner_of_eq hp₁q₁ (hp₁x.trans hq₁x.symm)
    refine ⟨Or.inl ⟨h₀, h₁⟩, ?_, ?_⟩
    · rw [← h₀, D'.code.over_partner]
    · rw [← h₁, D'.code.over_partner, hop]

/-! ### Invariance of crossing-parity count parities (Definition 1) -/

/-- A crossing relabelling step preserves all crossing-parity counts. -/
theorem parityCount_eq_of_isRelabelStep {n : ℕ} {D D' : IndexedGaussCode n}
    (h : IsRelabelStep D D') (p : ZMod 2 × ZMod 2) :
    D'.parityCount p = D.parityCount p := by
  rcases h with ⟨e, rfl⟩
  exact D.parityCount_relabel e p

/-- A first Reidemeister step preserves crossing-parity counts for all nontrivial parities. -/
theorem parityCount_eq_of_isR1Step {n : ℕ} {D : IndexedGaussCode n}
    {D' : IndexedGaussCode (n + 1)} (h : IsR1Step D D') {p : ZMod 2 × ZMod 2}
    (hp : p ≠ 0) :
    D'.parityCount p = D.parityCount p := by
  rcases h with ⟨k, o, s, rfl⟩
  exact D.parityCount_insertKink_of_ne_zero k o s hp

/-- A second Reidemeister step increases every crossing-parity count by either `0` or `2`. -/
theorem parityCount_isR2Step {n : ℕ} {D : IndexedGaussCode n}
    {D' : IndexedGaussCode (n + 2)} (h : IsR2Step D D') (p : ZMod 2 × ZMod 2) :
    D'.parityCount p =
      D.parityCount p + 2 * (if D'.parity (Fin.last n).castSucc = p then 1 else 0) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpar_old, _, _, _, _, hpar_new⟩
  rw [IndexedGaussCode.parityCount_eq_sum, IndexedGaussCode.parityCount_eq_sum]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcast : (fun c : Fin n => if D'.parity c.castSucc.castSucc = p then 1 else 0) =
      fun c : Fin n => if D.parity c = p then 1 else 0 := by
    funext c
    have hc : c.castSucc.castSucc = c.castAdd 2 := rfl
    rw [hc, hpar_old c]
  rw [hcast, ← hpar_new]
  ring

/-- A second Reidemeister step preserves the parity of every crossing-parity count. -/
theorem even_parityCount_iff_of_isR2Step {n : ℕ} {D : IndexedGaussCode n}
    {D' : IndexedGaussCode (n + 2)} (h : IsR2Step D D') (p : ZMod 2 × ZMod 2) :
    Even (D.parityCount p) ↔ Even (D'.parityCount p) := by
  rw [parityCount_isR2Step h p, Nat.even_add]
  split_ifs <;> simp

/-- A third Reidemeister step preserves all crossing-parity counts. -/
theorem parityCount_eq_of_isR3Step {n : ℕ} {D D' : IndexedGaussCode n}
    (h : IsR3Step D D') (p : ZMod 2 × ZMod 2) :
    D'.parityCount p = D.parityCount p := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hpar, _⟩
  simp [IndexedGaussCode.parityCount, hpar]

/-- Every elementary long-knot Reidemeister step preserves the parity of the count of any
nontrivial crossing parity `p ≠ 0`. -/
theorem even_parityCount_of_longIndexedStep {x y : Σ n, IndexedGaussCode n}
    (h : LongIndexedStep x y) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    Even (x.2.parityCount p) ↔ Even (y.2.parityCount p) := by
  cases h with
  | relabel hrel => simp [parityCount_eq_of_isRelabelStep hrel p]
  | r1 hr1 => simp [parityCount_eq_of_isR1Step hr1 hp]
  | r2 hr2 => exact even_parityCount_iff_of_isR2Step hr2 p
  | r3 hr3 => simp [parityCount_eq_of_isR3Step hr3 p]

private theorem even_parityCount_of_longIndexedEquiv_aux
    {x y : Σ n, IndexedGaussCode n} (h : LongIndexedEquiv x y)
    {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    x.2.IsParityEven p ↔ y.2.IsParityEven p := by
  change Even (x.2.parityCount p) ↔ Even (y.2.parityCount p)
  induction h with
  | rel _ _ hstep => exact even_parityCount_of_longIndexedStep hstep hp
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Parity-respecting Reidemeister equivalence on long diagrams preserves the parity of the count
of every nontrivial crossing type `p ≠ 0`. -/
theorem even_parityCount_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    D.IsParityEven p ↔ D'.IsParityEven p :=
  even_parityCount_of_longIndexedEquiv_aux h hp

/-- Invariance of `a`-evenness under long-knot Reidemeister equivalence. -/
theorem isAEven_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    D.IsAEven ↔ D'.IsAEven :=
  even_parityCount_of_longIndexedEquiv h idxA_ne_zero

/-- Invariance of `b`-evenness under long-knot Reidemeister equivalence. -/
theorem isBEven_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    D.IsBEven ↔ D'.IsBEven :=
  even_parityCount_of_longIndexedEquiv h idxB_ne_zero

/-- Invariance of `c`-evenness under long-knot Reidemeister equivalence. -/
theorem isCEven_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    D.IsCEven ↔ D'.IsCEven :=
  even_parityCount_of_longIndexedEquiv h idxC_ne_zero

/-- Invariance of `a`-oddness under long-knot Reidemeister equivalence. -/
theorem isAOdd_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    D.IsAOdd ↔ D'.IsAOdd := by
  simp only [IndexedGaussCode.isAOdd_iff_not_isAEven, isAEven_of_longIndexedEquiv h]

/-- Invariance of `b`-oddness under long-knot Reidemeister equivalence. -/
theorem isBOdd_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    D.IsBOdd ↔ D'.IsBOdd := by
  simp only [IndexedGaussCode.isBOdd_iff_not_isBEven, isBEven_of_longIndexedEquiv h]

/-- Invariance of `c`-oddness under long-knot Reidemeister equivalence. -/
theorem isCOdd_of_longIndexedEquiv {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    D.IsCOdd ↔ D'.IsCOdd := by
  simp only [IndexedGaussCode.isCOdd_iff_not_isCEven, isCEven_of_longIndexedEquiv h]

/-- Every elementary compact Reidemeister step preserves the parity of the count of any
nontrivial crossing type `p ≠ 0`. -/
theorem even_parityCount_of_compactIndexedStep {x y : Σ n, UnbasedIndexedGaussCode n}
    (h : CompactIndexedStep x y) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    Even (x.2.parityCount p) ↔ Even (y.2.parityCount p) := by
  rcases x with ⟨nx, ux⟩
  rcases y with ⟨ny, uy⟩
  rcases h with ⟨dx, dy, rfl, rfl, hstep⟩
  simpa using even_parityCount_of_longIndexedStep hstep hp

private theorem even_parityCount_of_compactIndexedEquiv_aux
    {x y : Σ n, UnbasedIndexedGaussCode n} (h : CompactIndexedEquiv x y)
    {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    x.2.IsParityEven p ↔ y.2.IsParityEven p := by
  change Even (x.2.parityCount p) ↔ Even (y.2.parityCount p)
  induction h with
  | rel _ _ hstep => exact even_parityCount_of_compactIndexedStep hstep hp
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Parity-respecting Reidemeister equivalence on compact diagrams preserves the parity of the
count of every nontrivial crossing type `p ≠ 0` (Definition 1). -/
theorem even_parityCount_of_compactIndexedEquiv {n m : ℕ}
    {u : UnbasedIndexedGaussCode n} {u' : UnbasedIndexedGaussCode m}
    (h : CompactIndexedEquiv ⟨n, u⟩ ⟨m, u'⟩) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    u.IsParityEven p ↔ u'.IsParityEven p :=
  even_parityCount_of_compactIndexedEquiv_aux h hp

/-- Invariance of `a`-evenness under compact-knot Reidemeister equivalence. -/
theorem isAEven_of_compactIndexedEquiv {n m : ℕ}
    {u : UnbasedIndexedGaussCode n} {u' : UnbasedIndexedGaussCode m}
    (h : CompactIndexedEquiv ⟨n, u⟩ ⟨m, u'⟩) :
    u.IsAEven ↔ u'.IsAEven :=
  even_parityCount_of_compactIndexedEquiv h idxA_ne_zero

/-- Invariance of `b`-evenness under compact-knot Reidemeister equivalence. -/
theorem isBEven_of_compactIndexedEquiv {n m : ℕ}
    {u : UnbasedIndexedGaussCode n} {u' : UnbasedIndexedGaussCode m}
    (h : CompactIndexedEquiv ⟨n, u⟩ ⟨m, u'⟩) :
    u.IsBEven ↔ u'.IsBEven :=
  even_parityCount_of_compactIndexedEquiv h idxB_ne_zero

/-- Invariance of `c`-evenness under compact-knot Reidemeister equivalence. -/
theorem isCEven_of_compactIndexedEquiv {n m : ℕ}
    {u : UnbasedIndexedGaussCode n} {u' : UnbasedIndexedGaussCode m}
    (h : CompactIndexedEquiv ⟨n, u⟩ ⟨m, u'⟩) :
    u.IsCEven ↔ u'.IsCEven :=
  even_parityCount_of_compactIndexedEquiv h idxC_ne_zero

/-- Invariance of `a`-oddness under compact-knot Reidemeister equivalence. -/
theorem isAOdd_of_compactIndexedEquiv {n m : ℕ}
    {u : UnbasedIndexedGaussCode n} {u' : UnbasedIndexedGaussCode m}
    (h : CompactIndexedEquiv ⟨n, u⟩ ⟨m, u'⟩) :
    u.IsAOdd ↔ u'.IsAOdd := by
  simp only [UnbasedIndexedGaussCode.isAOdd_iff_not_isAEven, isAEven_of_compactIndexedEquiv h]

/-- Invariance of `b`-oddness under compact-knot Reidemeister equivalence. -/
theorem isBOdd_of_compactIndexedEquiv {n m : ℕ}
    {u : UnbasedIndexedGaussCode n} {u' : UnbasedIndexedGaussCode m}
    (h : CompactIndexedEquiv ⟨n, u⟩ ⟨m, u'⟩) :
    u.IsBOdd ↔ u'.IsBOdd := by
  simp only [UnbasedIndexedGaussCode.isBOdd_iff_not_isBEven, isBEven_of_compactIndexedEquiv h]

/-- Invariance of `c`-oddness under compact-knot Reidemeister equivalence. -/
theorem isCOdd_of_compactIndexedEquiv {n m : ℕ}
    {u : UnbasedIndexedGaussCode n} {u' : UnbasedIndexedGaussCode m}
    (h : CompactIndexedEquiv ⟨n, u⟩ ⟨m, u'⟩) :
    u.IsCOdd ↔ u'.IsCOdd := by
  simp only [UnbasedIndexedGaussCode.isCOdd_iff_not_isCEven, isCEven_of_compactIndexedEquiv h]

/-! ### Non-vacuity and realizability witnesses for R1, R2, and R3 -/

/-- Every diagram admits a first Reidemeister move inserting a kink of parity `0`. -/
theorem exists_isR1Step {n : ℕ} (D : IndexedGaussCode n) (k : Fin (2 * n + 1))
    (o : Bool) (s : ℤˣ) :
    ∃ D' : IndexedGaussCode (n + 1), IsR1Step D D' :=
  ⟨D.insertKink k o s, k, o, s, rfl⟩

/-- Auxiliary matching function for inserting an R2 bigon at the end of `D`. -/
private def r2PartnerFun {n : ℕ} (D : BasedOrientedGaussCode n)
    (i : Fin (2 * (n + 2))) : Fin (2 * (n + 2)) :=
  if h : i.val < 2 * n then ⟨(D.partner.val ⟨i.val, h⟩).val, by omega⟩
  else if i.val = 2 * n then ⟨2 * n + 2, by omega⟩
  else if i.val = 2 * n + 1 then ⟨2 * n + 3, by omega⟩
  else if i.val = 2 * n + 2 then ⟨2 * n, by omega⟩
  else ⟨2 * n + 1, by omega⟩

private theorem r2PartnerFun_involutive {n : ℕ} (D : BasedOrientedGaussCode n) :
    Function.Involutive (r2PartnerFun D) := by
  intro i
  by_cases h₁ : i.val < 2 * n
  · have hp : (D.partner.val ⟨i.val, h₁⟩).val < 2 * n := (D.partner.val ⟨i.val, h₁⟩).isLt
    simp only [r2PartnerFun, h₁, ↓reduceDIte, hp]
    ext
    simp [D.partner.apply_apply]
  · have hi := i.isLt
    have hcas : i.val = 2 * n ∨ i.val = 2 * n + 1 ∨
        i.val = 2 * n + 2 ∨ i.val = 2 * n + 3 := by omega
    rcases hcas with h | h | h | h
    · simp [r2PartnerFun, h, Fin.ext_iff]
    · simp [r2PartnerFun, h, Fin.ext_iff]
    · simp [r2PartnerFun, h, Fin.ext_iff]
    · simp only [r2PartnerFun, h, Fin.ext_iff]
      have hlt : ¬ 2 * n + 1 < 2 * n := by omega
      simp [hlt]

private theorem r2PartnerFun_ne {n : ℕ} (D : BasedOrientedGaussCode n)
    (i : Fin (2 * (n + 2))) : r2PartnerFun D i ≠ i := by
  by_cases h₁ : i.val < 2 * n
  · simp only [r2PartnerFun, h₁, ↓reduceDIte]
    intro h
    have hv : (D.partner.val ⟨i.val, h₁⟩).val = i.val := congrArg Fin.val h
    exact D.partner.apply_ne ⟨i.val, h₁⟩ (Fin.ext hv)
  · have hi := i.isLt
    have hcas : i.val = 2 * n ∨ i.val = 2 * n + 1 ∨
        i.val = 2 * n + 2 ∨ i.val = 2 * n + 3 := by omega
    rcases hcas with h | h | h | h <;> intro heq <;> have hv := congrArg Fin.val heq
    · simp [r2PartnerFun, h] at hv
    · simp [r2PartnerFun, h] at hv
    · simp [r2PartnerFun, h] at hv
    · simp only [r2PartnerFun, h] at hv
      have hlt : ¬ 2 * n + 3 < 2 * n := by omega
      simp [hlt] at hv

private def r2Partner {n : ℕ} (D : BasedOrientedGaussCode n) :
    PerfectMatching (Fin (2 * (n + 2))) :=
  let f := Function.Involutive.toPerm (r2PartnerFun D) (r2PartnerFun_involutive D)
  PerfectMatching.mk f
    (fun i => by
      dsimp only [f]
      rw [Function.Involutive.coe_toPerm]
      exact r2PartnerFun_involutive D i)
    (fun i => by
      dsimp only [f]
      rw [Function.Involutive.coe_toPerm]
      exact r2PartnerFun_ne D i)

private theorem r2Partner_val {n : ℕ} (D : BasedOrientedGaussCode n)
    (i : Fin (2 * (n + 2))) : (r2Partner D).val i = r2PartnerFun D i := by
  rw [r2Partner, PerfectMatching.val_mk, Function.Involutive.coe_toPerm]

/-- Insert a second Reidemeister bigon of two crossings of parity `p` and signs `s`, `-s` at
the end of a parity-indexed Gauss diagram `D`. -/
def IndexedGaussCode.insertR2End {n : ℕ} (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2)
    (o : Bool) (s : ℤˣ) : IndexedGaussCode (n + 2) where
  code :=
    { visit := fun i =>
        if h : i.val < 2 * n then (D.code.visit ⟨i.val, h⟩).castAdd 2
        else if i.val = 2 * n ∨ i.val = 2 * n + 2 then (Fin.last n).castSucc
        else Fin.last (n + 1)
      over := fun i =>
        if h : i.val < 2 * n then D.code.over ⟨i.val, h⟩
        else if i.val < 2 * n + 2 then o else !o
      sign := fun c =>
        if h : c.val < n then D.code.sign ⟨c.val, h⟩
        else if c.val = n then s else -s
      partner := r2Partner D.code
      visit_eq_iff := by
        intro i j
        rw [r2Partner_val]
        simp only [r2PartnerFun]
        by_cases hi : i.val < 2 * n <;> by_cases hj : j.val < 2 * n
        · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd]
          rw [← Fin.ext_iff, D.code.visit_eq_iff]
          simp [Fin.ext_iff]
        · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd]
          split_ifs <;> simp_all <;> omega
        · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd]
          split_ifs <;> simp_all <;> omega
        · have hi_lt := i.isLt
          have hj_lt := j.isLt
          simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
          split_ifs <;> simp_all <;> omega
      over_partner := by
        intro i
        rw [r2Partner_val]
        simp only [r2PartnerFun]
        by_cases hi : i.val < 2 * n
        · have hp : (D.code.partner.val ⟨i.val, hi⟩).val < 2 * n :=
            (D.code.partner.val ⟨i.val, hi⟩).isLt
          simp [hi, hp, D.code.over_partner]
        · have hi_lt := i.isLt
          have hcas : i.val = 2 * n ∨ i.val = 2 * n + 1 ∨
              i.val = 2 * n + 2 ∨ i.val = 2 * n + 3 := by omega
          rcases hcas with h | h | h | h
          · simp [h]
          · simp [h]
          · simp [h]
          · simp [h] }
  parity c := if h : c.val < n then D.parity ⟨c.val, h⟩ else p

/-- `D.insertR2End p o s` realizes a genuine second Reidemeister move `IsR2Step`. -/
theorem isR2Step_insertR2End {n : ℕ} (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2)
    (o : Bool) (s : ℤˣ) :
    IsR2Step D (D.insertR2End p o s) := by
  let vEmb : Fin (2 * n) → Fin (2 * (n + 2)) := fun j => ⟨j.val, by omega⟩
  let p₀ : Fin (2 * (n + 2)) := ⟨2 * n, by omega⟩
  let p₁ : Fin (2 * (n + 2)) := ⟨2 * n + 1, by omega⟩
  let q₀ : Fin (2 * (n + 2)) := ⟨2 * n + 2, by omega⟩
  let q₁ : Fin (2 * (n + 2)) := ⟨2 * n + 3, by omega⟩
  refine ⟨vEmb, p₀, p₁, q₀, q₁, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro a b hab; exact hab
  · simp [Fin.ext_iff, p₀, q₀]
  · simp [Fin.ext_iff, p₀, q₁]
  · simp [Fin.ext_iff, p₁, q₀]
  · simp [Fin.ext_iff, p₁, q₁]
  · intro i
    constructor
    · rintro ⟨j, rfl⟩
      have hj := j.isLt
      simp [Fin.ext_iff, vEmb, p₀, p₁, q₀, q₁]; omega
    · rintro ⟨h1, h2, h3, h4⟩
      have hi := i.isLt
      simp only [ne_eq, Fin.ext_iff, p₀, p₁, q₀, q₁] at h1 h2 h3 h4
      exact ⟨⟨i.val, by omega⟩, rfl⟩
  · intro j; simp [IndexedGaussCode.insertR2End, vEmb, j.isLt]
  · intro j; simp [IndexedGaussCode.insertR2End, vEmb, j.isLt]
  · intro c; simp [IndexedGaussCode.insertR2End, c.isLt]
  · intro c; simp [IndexedGaussCode.insertR2End, c.isLt]
  · left; simp [IndexedGaussCode.insertR2End, p₀, p₁]
  · left; simp [IndexedGaussCode.insertR2End, q₀, q₁]
  · simp [IndexedGaussCode.insertR2End, p₀, p₁]
  · simp [IndexedGaussCode.insertR2End]
  · simp [IndexedGaussCode.insertR2End]

/-- Every diagram admits a second Reidemeister move of any parity `p`. -/
theorem exists_isR2Step {n : ℕ} (D : IndexedGaussCode n) (p : ZMod 2 × ZMod 2)
    (o : Bool) (s : ℤˣ) :
    ∃ D' : IndexedGaussCode (n + 2), IsR2Step D D' :=
  ⟨D.insertR2End p o s, isR2Step_insertR2End D p o s⟩

/-- Concrete 3-crossing R3 initial diagram with parities `(idxA, idxB, idxC)` and visit word
`[0, 1, 0, 2, 1, 2]`. -/
def r3WitnessBefore : IndexedGaussCode 3 where
  code :=
    { visit := ![0, 1, 0, 2, 1, 2]
      over := ![true, true, false, true, false, false]
      sign := fun _ => 1
      partner := PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5)
        (by intro i; fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def])
        (by intro i; fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def])
      visit_eq_iff := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      over_partner := by
        intro i
        fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] }
  parity := ![idxA, idxB, idxC]

/-- Concrete 3-crossing R3 post-move diagram with parities `(idxA, idxB, idxC)` and visit word
`[1, 0, 2, 0, 2, 1]`. -/
def r3WitnessAfter : IndexedGaussCode 3 where
  code :=
    { visit := ![1, 0, 2, 0, 2, 1]
      over := ![true, true, true, false, false, false]
      sign := fun _ => 1
      partner := PerfectMatching.mk (Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4)
        (by intro i; fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def])
        (by intro i; fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def])
      visit_eq_iff := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      over_partner := by
        intro i
        fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] }
  parity := ![idxA, idxB, idxC]

/-- Visit word of `r3WitnessBefore`. -/
@[simp] theorem r3WitnessBefore_visit :
    r3WitnessBefore.code.visit = ![0, 1, 0, 2, 1, 2] := by rfl

/-- Over/under map of `r3WitnessBefore`. -/
@[simp] theorem r3WitnessBefore_over :
    r3WitnessBefore.code.over = ![true, true, false, true, false, false] := by rfl

/-- Partner involution of `r3WitnessBefore`. -/
theorem r3WitnessBefore_partner (i : Fin 6) :
    r3WitnessBefore.code.partner.val i = (![2, 4, 0, 5, 1, 3] : Fin 6 → Fin 6) i := by
  fin_cases i <;> simp [r3WitnessBefore, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

/-- Crossing parities of `r3WitnessBefore`. -/
@[simp] theorem r3WitnessBefore_parity :
    r3WitnessBefore.parity = ![idxA, idxB, idxC] := by rfl

/-- Visit word of `r3WitnessAfter`. -/
@[simp] theorem r3WitnessAfter_visit :
    r3WitnessAfter.code.visit = ![1, 0, 2, 0, 2, 1] := by rfl

/-- Over/under map of `r3WitnessAfter`. -/
@[simp] theorem r3WitnessAfter_over :
    r3WitnessAfter.code.over = ![true, true, true, false, false, false] := by rfl

/-- Partner involution of `r3WitnessAfter`. -/
theorem r3WitnessAfter_partner (i : Fin 6) :
    r3WitnessAfter.code.partner.val i = (![5, 3, 4, 1, 2, 0] : Fin 6 → Fin 6) i := by
  fin_cases i <;> simp [r3WitnessAfter, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

/-- Crossing parities of `r3WitnessAfter`. -/
@[simp] theorem r3WitnessAfter_parity :
    r3WitnessAfter.parity = ![idxA, idxB, idxC] := by rfl

/-- `r3WitnessBefore` and `r3WitnessAfter` satisfy `IsR3Step` and triangle sign coherence. -/
theorem isR3Step_r3Witness :
    IsR3Step r3WitnessBefore r3WitnessAfter ∧
      IsTriangleSignCoherent r3WitnessBefore 0 1 2 0 2 4 := by
  refine ⟨⟨0, 1, 2, 0, 1, 2, 3, 4, 5, by decide, by decide, by decide, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩,
    ⟨1, by simp [r3WitnessBefore], by simp [r3WitnessBefore], by simp [r3WitnessBefore]⟩⟩
  refine ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩, fun _ => rfl,
    (fun h => absurd h (by simp [r3WitnessBefore])),
    (fun h => absurd h (by simp [r3WitnessBefore])),
    fun _ => rfl, Or.inl ⟨rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp [r3WitnessBefore, r3WitnessAfter, Equiv.swap_apply_def]
  · funext i
    fin_cases i <;>
      simp [r3WitnessBefore, r3WitnessAfter, Equiv.swap_apply_def]

end Papers.arxiv_2201_00209

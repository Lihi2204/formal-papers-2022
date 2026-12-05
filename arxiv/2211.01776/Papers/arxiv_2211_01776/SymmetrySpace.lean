module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Symmetry Subspaces of Boolean Functions

Formalizes Section 1 (information-content counting observation) and Section 2 (Preliminaries) of
Hans Zantema, *"Complexity of Simon's problem in classical sense"* (`arXiv:2211.01776`).

For a function `f : BitString n → α` (with `BitString n = Fin n → Bool` under coordinatewise XOR),
the symmetry set `V(f) = { s | ∀ x, f (x + s) = f x }` forms an `𝔽₂`-vector space
(`ZMod 2`-submodule) of dimension `0 ≤ k ≤ n` and cardinality `2^k`. For a multi-output function
`f : BitString n → Fin m → Bool`, `V(f) = ⋂ i, V(f_i)`. We also define the shift set
`V(f, g) = { s | ∀ x, f x = g (x + s) }` used in Section 4.

## Main definitions

* `Papers.arxiv_2211_01776.boolToZMod2`, `Papers.arxiv_2211_01776.zmod2ToBool`:
  canonical ring equivalence between `Bool` (as `BooleanRing`) and `ZMod 2`.
* `Papers.arxiv_2211_01776.bitStringToZMod2`, `Papers.arxiv_2211_01776.zmod2ToBitString`:
  canonical additive equivalence between `BitString n` and `Fin n → ZMod 2`.
* `Papers.arxiv_2211_01776.symmetrySet`: the period/symmetry set `V(f)`.
* `Papers.arxiv_2211_01776.shiftSet`: the shift/translation set `V(f, g)`.
* `Papers.arxiv_2211_01776.symmetrySubspace`: the `ZMod 2`-subspace `V(f) ⊆ Fin n → ZMod 2`.

## Main results

* `Papers.arxiv_2211_01776.card_subspace_eq_two_pow_finrank`,
  `Papers.arxiv_2211_01776.finrank_subspace_le`: every `𝔽₂`-subspace of `𝔽₂^n` has size `2^k`
  for `0 ≤ k ≤ n`.
* `Papers.arxiv_2211_01776.finrank_eq_zero_iff`,
  `Papers.arxiv_2211_01776.finrank_eq_one_iff`: characterizations of 0- and 1-dimensional
  subspaces (Simon's problem asks for the unique nonzero vector when `dim V(f) = 1`).
* `Papers.arxiv_2211_01776.symmetrySubspace_pi`: `V(f) = ⋂ i, V(f_i)` for multi-output
  Boolean functions.
* `Papers.arxiv_2211_01776.shiftSet_symm`, `Papers.arxiv_2211_01776.shiftSet_eq_coset`:
  symmetry and coset structure of `V(f, g)`.
* `Papers.arxiv_2211_01776.card_functions_with_symmetry`: Section 1 counting observation that
  for any nonzero `s ∈ BitString n`, there are `(2^m)^(2^(n - 1))` functions
  `f : BitString n → BitString m` with `s ∈ V(f)`.
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib

/-! ### Canonical equivalence between `Bool` and `ZMod 2` -/

/-- Canonical map from `Bool` to `ZMod 2` identifying `false ↦ 0` and `true ↦ 1`. -/
@[expose] def boolToZMod2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Canonical map from `ZMod 2` to `Bool` identifying `0 ↦ false` and `1 ↦ true`. -/
@[expose] def zmod2ToBool (a : ZMod 2) : Bool :=
  decide (a = 1)

@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

@[simp]
theorem boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  fin_cases a
  · change boolToZMod2 (zmod2ToBool 0) = 0; decide
  · change boolToZMod2 (zmod2ToBool 1) = 1; decide

@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

@[simp]
theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide

@[simp]
theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

theorem zmod2ToBool_eq_false_iff (a : ZMod 2) : zmod2ToBool a = false ↔ a = 0 := by
  fin_cases a
  · change zmod2ToBool 0 = false ↔ (0 : ZMod 2) = 0; decide
  · change zmod2ToBool 1 = false ↔ (1 : ZMod 2) = 0; decide

theorem zmod2ToBool_eq_true_iff (a : ZMod 2) : zmod2ToBool a = true ↔ a = 1 := by
  fin_cases a
  · change zmod2ToBool 0 = true ↔ (0 : ZMod 2) = 1; decide
  · change zmod2ToBool 1 = true ↔ (1 : ZMod 2) = 1; decide

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_add (a b : Bool) :
    boolToZMod2 (a + b) = boolToZMod2 a + boolToZMod2 b := by
  rw [Bool.add_eq_xor, boolToZMod2_xor]

theorem zmod2ToBool_add (a b : ZMod 2) :
    zmod2ToBool (a + b) = xor (zmod2ToBool a) (zmod2ToBool b) := by
  fin_cases a <;> fin_cases b
  · change zmod2ToBool (0 + 0) = xor (zmod2ToBool 0) (zmod2ToBool 0); decide
  · change zmod2ToBool (0 + 1) = xor (zmod2ToBool 0) (zmod2ToBool 1); decide
  · change zmod2ToBool (1 + 0) = xor (zmod2ToBool 1) (zmod2ToBool 0); decide
  · change zmod2ToBool (1 + 1) = xor (zmod2ToBool 1) (zmod2ToBool 1); decide

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Canonical ring equivalence between `Bool` (with XOR and AND) and `ZMod 2`. -/
@[expose] def boolRingEquivZMod2 : Bool ≃+* ZMod 2 where
  toFun := boolToZMod2
  invFun := zmod2ToBool
  left_inv := zmod2ToBool_boolToZMod2
  right_inv := boolToZMod2_zmod2ToBool
  map_mul' := boolToZMod2_and
  map_add' := boolToZMod2_add

/-- Coordinatewise additive equivalence from `BitString n` to `Fin n → ZMod 2`. -/
@[expose] def bitStringToZMod2 {n : ℕ} : BitString n ≃+ (Fin n → ZMod 2) where
  toFun x i := boolToZMod2 (x i)
  invFun v i := zmod2ToBool (v i)
  left_inv x := funext fun i => zmod2ToBool_boolToZMod2 (x i)
  right_inv v := funext fun i => boolToZMod2_zmod2ToBool (v i)
  map_add' x y := funext fun i => boolToZMod2_add (x i) (y i)

/-- Coordinatewise additive equivalence from `Fin n → ZMod 2` to `BitString n`. -/
abbrev zmod2ToBitString {n : ℕ} : (Fin n → ZMod 2) ≃+ BitString n :=
  bitStringToZMod2.symm

@[simp]
theorem bitStringToZMod2_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    bitStringToZMod2 x i = boolToZMod2 (x i) := rfl

@[simp]
theorem zmod2ToBitString_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    zmod2ToBitString v i = zmod2ToBool (v i) := rfl

@[simp]
theorem zmod2ToBitString_add {n : ℕ} (u v : Fin n → ZMod 2) :
    zmod2ToBitString (u + v) = zmod2ToBitString u + zmod2ToBitString v :=
  map_add zmod2ToBitString u v

theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 :=
  BitString.add_self x

theorem zmod2_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext i
  change v i + v i = 0
  have h : zmod2ToBool (v i + v i) = false := by
    rw [zmod2ToBool_add, Bool.xor_self]
  have h0 : boolToZMod2 (zmod2ToBool (v i + v i)) = boolToZMod2 false := congrArg boolToZMod2 h
  simpa only [boolToZMod2_zmod2ToBool, boolToZMod2_false] using h0

/-! ### Symmetry sets, shift sets, and `𝔽₂`-subspaces -/

/-- The symmetry (period) set `V(f) = { s ∈ B^n | ∀ x, f (x + s) = f x }` of a function
`f : BitString n → α` (Section 2 of `arXiv:2211.01776`). -/
def symmetrySet {n : ℕ} {α : Type*} (f : BitString n → α) : Set (BitString n) :=
  {s | ∀ x, f (x + s) = f x}

/-- Membership characterization for `symmetrySet`. -/
theorem mem_symmetrySet_iff {n : ℕ} {α : Type*} {f : BitString n → α} {s : BitString n} :
    s ∈ symmetrySet f ↔ ∀ x, f (x + s) = f x :=
  Iff.rfl

/-- The shift set `V(f, g) = { s ∈ B^n | ∀ x, f x = g (x + s) }` of two functions
`f, g : BitString n → α` (Section 4 of `arXiv:2211.01776`). -/
def shiftSet {n : ℕ} {α : Type*} (f g : BitString n → α) : Set (BitString n) :=
  {s | ∀ x, f x = g (x + s)}

/-- Membership characterization for `shiftSet`. -/
theorem mem_shiftSet_iff {n : ℕ} {α : Type*} {f g : BitString n → α} {s : BitString n} :
    s ∈ shiftSet f g ↔ ∀ x, f x = g (x + s) :=
  Iff.rfl

/-- `V(f, f)` coincides with `V(f)`. -/
theorem shiftSet_self {n : ℕ} {α : Type*} (f : BitString n → α) :
    shiftSet f f = symmetrySet f := by
  ext s
  simp only [mem_shiftSet_iff, mem_symmetrySet_iff, eq_comm]

/-- Lemma 2(1) of `arXiv:2211.01776`: `V(f, g) = V(g, f)` for all functions `f, g`. -/
theorem shiftSet_symm {n : ℕ} {α : Type*} (f g : BitString n → α) :
    shiftSet f g = shiftSet g f := by
  ext s
  constructor <;> intro h x
  · simpa [BitString.add_cancel_right] using (h (x + s)).symm
  · simpa [BitString.add_cancel_right] using (h (x + s)).symm

/-- Lemma 2(3) (equality of symmetry sets) of `arXiv:2211.01776`:
if `s ∈ V(f, g)`, then `V(f) = V(g)`. -/
theorem symmetrySet_eq_of_mem_shiftSet {n : ℕ} {α : Type*} {f g : BitString n → α}
    {s : BitString n} (hs : s ∈ shiftSet f g) :
    symmetrySet f = symmetrySet g := by
  ext t
  constructor <;> intro ht x
  · calc
      g (x + t) = f (x + t + s) := by
        simpa [BitString.add_cancel_right] using (hs (x + t + s)).symm
      _ = f (x + s + t) := by rw [add_right_comm]
      _ = f (x + s) := ht (x + s)
      _ = g x := by simpa [BitString.add_cancel_right] using hs (x + s)
  · calc
      f (x + t) = g (x + t + s) := hs (x + t)
      _ = g (x + s + t) := by rw [add_right_comm]
      _ = g (x + s) := ht (x + s)
      _ = f x := (hs x).symm

/-- Lemma 2(3) (coset characterization) of `arXiv:2211.01776`:
if `s ∈ V(f, g)`, then `V(f, g) = s + V(f)`. -/
theorem shiftSet_eq_coset {n : ℕ} {α : Type*} {f g : BitString n → α}
    {s : BitString n} (hs : s ∈ shiftSet f g) :
    shiftSet f g = (fun t => s + t) '' symmetrySet f := by
  ext u
  constructor
  · intro hu
    refine ⟨s + u, ?_, BitString.add_cancel_left s u⟩
    intro x
    calc
      f (x + (s + u)) = g (x + (s + u) + s) := hs _
      _ = g (x + u) := by
        congr 1
        rw [← add_assoc, add_right_comm (x + s) u s, BitString.add_cancel_right]
      _ = f x := (hu x).symm
  · rintro ⟨t, ht, rfl⟩ x
    calc
      f x = f (x + t) := (ht x).symm
      _ = g (x + t + s) := hs (x + t)
      _ = g (x + (s + t)) := by rw [add_assoc, add_comm t s]

/-- The symmetry space `V(f)` as a `ZMod 2`-subspace of `Fin n → ZMod 2`
(Section 2 of `arXiv:2211.01776`). -/
def symmetrySubspace {n : ℕ} {α : Type*} (f : BitString n → α) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {s | zmod2ToBitString s ∈ symmetrySet f}
  zero_mem' := fun x => by simp [map_zero]
  add_mem' := fun {a b} ha hb x => by
    rw [zmod2ToBitString_add, ← add_assoc, hb (x + zmod2ToBitString a), ha x]
  smul_mem' := fun c {a} ha => by
    fin_cases c
    · change (0 : ZMod 2) • a ∈ _
      rw [zero_smul]
      exact fun x => by simp
    · change (1 : ZMod 2) • a ∈ _
      rwa [one_smul]

/-- Membership characterization for `symmetrySubspace`. -/
theorem mem_symmetrySubspace_iff {n : ℕ} {α : Type*} {f : BitString n → α}
    {s : Fin n → ZMod 2} :
    s ∈ symmetrySubspace f ↔ ∀ x, f (x + zmod2ToBitString s) = f x :=
  Iff.rfl

/-- Membership in `symmetrySubspace` via `bitStringToZMod2`. -/
theorem bitStringToZMod2_mem_symmetrySubspace_iff {n : ℕ} {α : Type*} {f : BitString n → α}
    {s : BitString n} :
    bitStringToZMod2 s ∈ symmetrySubspace f ↔ s ∈ symmetrySet f := by
  simp [mem_symmetrySubspace_iff, mem_symmetrySet_iff]

/-- Multi-output intersection property (Section 2 of `arXiv:2211.01776`):
for `f : BitString n → (Fin m → α)`, `V(f) = ⋂ i, V(f_i)`. -/
theorem symmetrySubspace_pi {n : ℕ} {ι α : Type*} (f : BitString n → ι → α) :
    symmetrySubspace f = ⨅ i : ι, symmetrySubspace (fun x => f x i) := by
  ext s
  simp only [Submodule.mem_iInf, mem_symmetrySubspace_iff, funext_iff]
  exact forall_comm

/-- Section 2 property: the dimension of any subspace `V ⊆ 𝔽₂^n` satisfies `dim V ≤ n`. -/
theorem finrank_subspace_le {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) V ≤ n := by
  simpa only [Module.finrank_fin_fun] using Submodule.finrank_le V

/-- Section 2 property: every subspace `V ⊆ 𝔽₂^n` has cardinality `2^(dim V)`. -/
theorem card_subspace_eq_two_pow_finrank {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using h

/-- Section 2 property: every basis of a `k`-dimensional subspace `V ⊆ 𝔽₂^n` has size `k`. -/
theorem card_basis_eq_finrank {n : ℕ} {ι : Type*} [Fintype ι]
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (b : Module.Basis ι (ZMod 2) V) :
    Fintype.card ι = Module.finrank (ZMod 2) V :=
  (Module.finrank_eq_card_basis b).symm

/-- Section 2 property: `dim V = 0 ↔ V = {0}`. -/
theorem finrank_eq_zero_iff {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) V = 0 ↔ V = ⊥ :=
  Submodule.finrank_eq_zero

/-- Section 2 property: `dim V = 1 ↔ ∃ s ≠ 0, V = {0, s}`. -/
theorem finrank_eq_one_iff {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) V = 1 ↔
      ∃ s : Fin n → ZMod 2, s ≠ 0 ∧ (V : Set (Fin n → ZMod 2)) = {0, s} := by
  constructor
  · intro h
    have hcard : Nat.card V = 2 := by
      rw [card_subspace_eq_two_pow_finrank, h, pow_one]
    have hne : V ≠ ⊥ := by
      intro hbot
      rw [(finrank_eq_zero_iff V).mpr hbot] at h
      omega
    obtain ⟨s, hsV, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨s, hs0, ?_⟩
    have hsub : ({0, s} : Set (Fin n → ZMod 2)) ⊆ V := by
      rintro x (rfl | rfl)
      · exact V.zero_mem
      · exact hsV
    have hfin : (V : Set (Fin n → ZMod 2)).Finite := Set.toFinite _
    have hcardV : (V : Set (Fin n → ZMod 2)).ncard = 2 := by
      rw [Set.ncard_def]
      exact hcard
    have hcardPair : ({0, s} : Set (Fin n → ZMod 2)).ncard = 2 := by
      rw [Set.ncard_pair hs0.symm]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcardV, hcardPair]) hfin).symm
  · rintro ⟨s, hs0, hV⟩
    have hcardV : Nat.card V = 2 := by
      have hncard : (V : Set (Fin n → ZMod 2)).ncard = 2 := by
        rw [hV, Set.ncard_pair hs0.symm]
      rw [Set.ncard_def] at hncard
      exact hncard
    have hpow := card_subspace_eq_two_pow_finrank V
    rw [hcardV] at hpow
    have : (2 : ℕ) ^ 1 = 2 ^ Module.finrank (ZMod 2) V := by simpa using hpow
    exact (Nat.pow_right_injective (by decide : 1 < 2) this).symm

/-- Section 2 property: `V(f)` contains a nonzero vector iff `dim V(f) ≠ 0`. -/
theorem exists_ne_zero_mem_symmetrySet_iff {n : ℕ} {α : Type*} (f : BitString n → α) :
    (∃ s : BitString n, s ≠ 0 ∧ s ∈ symmetrySet f) ↔
      Module.finrank (ZMod 2) (symmetrySubspace f) ≠ 0 := by
  rw [ne_eq, finrank_eq_zero_iff, ← ne_eq, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨s, hs0, hs⟩
    refine ⟨bitStringToZMod2 s, bitStringToZMod2_mem_symmetrySubspace_iff.mpr hs, ?_⟩
    intro h0
    apply hs0
    simpa only [map_zero, AddEquiv.symm_apply_apply] using congrArg zmod2ToBitString h0
  · rintro ⟨v, hv, hv0⟩
    refine ⟨zmod2ToBitString v, ?_, hv⟩
    intro h0
    apply hv0
    simpa only [map_zero, AddEquiv.apply_symm_apply] using congrArg bitStringToZMod2 h0

/-! ### Section 1 information-content counting observation -/

/-- Section 1 counting observation (`arXiv:2211.01776`, lines 71–75): for any nonzero vector
`s ∈ BitString n` (with `s i = true`) and any finite codomain `α`, the functions
`f : BitString n → α` satisfying `s ∈ V(f)` are in bijection with functions
`{x : BitString n // x i = false} → α`, and hence have cardinality
`Fintype.card α ^ 2 ^ (n - 1)`. -/
def symmetryFuncEquiv {n : ℕ} {α : Type*} (s : BitString n) (i : Fin n) (hi : s i = true) :
    {f : BitString n → α // s ∈ symmetrySet f} ≃ ({x : BitString n // x i = false} → α) where
  toFun f x := f.1 x.1
  invFun g :=
    ⟨fun x =>
      if hxi : x i = true then
        g ⟨x + s, by simp [Pi.add_apply, Bool.add_eq_xor, hxi, hi]⟩
      else
        g ⟨x, Bool.eq_false_iff.mpr hxi⟩,
      fun x => by
        dsimp only
        by_cases hxi : x i = true
        · have hxs : (x + s) i = false := by simp [Pi.add_apply, Bool.add_eq_xor, hxi, hi]
          simp [hxi, hxs]
        · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
          have hxs : (x + s) i = true := by simp [Pi.add_apply, Bool.add_eq_xor, hxf, hi]
          simp [hxf, hxs, BitString.add_cancel_right]⟩
  left_inv f := by
    ext x
    dsimp only
    by_cases hxi : x i = true
    · simp [hxi, f.2 x]
    · simp [hxi]
  right_inv g := by
    ext ⟨x, hx⟩
    simp [hx]

/-- Cardinality of the half-cube `{x : BitString n // x i = false}` is `2 ^ (n - 1)`. -/
theorem card_halfCube {n : ℕ} (i : Fin n) :
    Fintype.card {x : BitString n // x i = false} = 2 ^ (n - 1) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  let e : {x : BitString n // x i = false} × Bool ≃ BitString n :=
    { toFun := fun p => Function.update p.1.1 i p.2
      invFun := fun x => (⟨Function.update x i false, by simp⟩, x i)
      left_inv := fun ⟨⟨x, hx⟩, b⟩ => by
        refine Prod.ext (Subtype.ext ?_) (by simp)
        ext j
        by_cases hj : j = i
        · subst hj; simp [hx]
        · simp [Function.update, hj]
      right_inv := fun x => by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update, hj] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, BitString.card] at hcard
  have hpow : 2 ^ (n - 1) * 2 = 2 ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  omega

/-- Exact count of functions `f : BitString n → BitString m` having a given nonzero period `s`:
there are `(2^m)^(2^(n - 1))` such functions (and in particular `2^(2^(n - 1))` for `m = 1`). -/
theorem card_functions_with_symmetry {n m : ℕ} {s : BitString n} (hs : s ≠ 0) :
    Nat.card {f : BitString n → BitString m // s ∈ symmetrySet f} =
      (2 ^ m) ^ (2 ^ (n - 1)) := by
  have hi : ∃ i : Fin n, s i = true := by
    by_contra hall
    apply hs
    ext i
    push Not at hall
    exact Bool.eq_false_iff.mpr (hall i)
  obtain ⟨i, hi⟩ := hi
  rw [Nat.card_congr (symmetryFuncEquiv s i hi), Nat.card_eq_fintype_card,
    Fintype.card_fun, BitString.card, card_halfCube i]

end Papers.arxiv_2211_01776

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Mommen, Bart Jacobs, "Verification of
   C++ Programs with VeriFast", arXiv:2212.13754, https://arxiv.org/abs/2212.13754. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.NNRat.Lemmas

/-!
# Core VeriFast C++ Symbolic Heap and Class Hierarchy Definitions

Core data structures and separation-logic heap model for the formalization of
Niels Mommen and Bart Jacobs, *Verification of C++ Programs with VeriFast* (`arXiv:2212.13754`,
`main.tex` §§2–6).

## Main definitions

* `Addr`: symbolic C++ pointer addresses (`null`, `root`, and subobject `fieldPtr` with
  nonnegative offset, `main.tex:79, 116, 130`).
* `TypeInfo` and `typeid`: unique runtime type identifiers (`std::type_info*`, `main.tex:166, 235`).
* `FieldDecl`, `DirectBase`, `ClassDecl`, `ClassHierarchy`: C++ class declarations, inheritance
  relations (`DirectBaseRel`, `DerivesFrom`, `WellFoundedHierarchy`), and polymorphism
  (`IsPolymorphic`, `main.tex:71–173`).
* `Chunk` and `SymHeap`: VeriFast fractional-permission symbolic heaps modeled on canonical
  `Mathlib` finitely supported maps `Chunk →₀ ℚ≥0` (`main.tex:69, 75, 96, 139, 168, 235`).
* `Assertion`, `emp`, `sep`, `entails`, `chunkAssert`, `fieldAny`, `vtypeAnyFrac`:
  separation-logic assertions and frame-monotone entailment over `SymHeap`.

## Main results

* `typeid_injective`: distinct classes map to distinct `std::type_info` tokens (`main.tex:166`).
* `isPolymorphic_of_derivesFrom`: polymorphism is inherited along derivation chains
  (`main.tex:162`).
* `wellFounded_directBaseRel`: well-foundedness of `SubobjectDep` implies acyclic inheritance.
* `consumeRel_unique`, `not_consumeRel_of_lt`: exact fractional chunk consumption without
  truncated subtraction.
* `sep_comm`, `sep_assoc`, `sep_emp`, `emp_sep`, `sep_mono`: commutative-monoid and framing
  laws for separation-logic assertions over `SymHeap`.
-/

public section

namespace Papers.arxiv_2212_13754

/-! ### Symbolic Pointer Addresses (`main.tex:79, 116, 130`) -/

/-- Symbolic pointer address in VeriFast for C++ (`main.tex:79, 116, 130`):
    either the null pointer (`0`), a root object allocation address, or a subobject
    field pointer `field_ptr(parent, offset)` with nonnegative offset `offset : ℕ`. -/
inductive Addr where
  /-- Null pointer (`0`), on which member function calls are undefined behaviour (`main.tex:79`). -/
  | null
  /-- Root allocation address for a stack or heap object (`main.tex:75, 96`). -/
  | root (id : ℕ)
  /-- Subobject address `field_ptr(parent, offset)` with `offset ≥ 0` (`main.tex:116, 130`). -/
  | fieldPtr (parent : Addr) (offset : ℕ)
  deriving DecidableEq, Repr

/-- Non-nullness predicate for symbolic C++ addresses (`main.tex:79`).
    A root allocation address is non-null, `null` is not, and a `fieldPtr` subobject
    address is non-null iff its parent address is non-null. -/
@[expose] def Addr.isNonNull : Addr → Prop
  | .null => False
  | .root _ => True
  | .fieldPtr p _ => p.isNonNull

@[simp] theorem Addr.isNonNull_null : ¬ Addr.null.isNonNull := id

@[simp] theorem Addr.isNonNull_root (id : ℕ) : (Addr.root id).isNonNull := trivial

@[simp] theorem Addr.isNonNull_fieldPtr (p : Addr) (offset : ℕ) :
    (Addr.fieldPtr p offset).isNonNull ↔ p.isNonNull := Iff.rfl

/-- Nesting depth of `fieldPtr` projections on an address. -/
@[expose] def Addr.depth : Addr → ℕ
  | .null => 0
  | .root _ => 0
  | .fieldPtr p _ => p.depth + 1

@[simp] theorem Addr.depth_null : Addr.null.depth = 0 := rfl

@[simp] theorem Addr.depth_root (id : ℕ) : (Addr.root id).depth = 0 := rfl

@[simp] theorem Addr.depth_fieldPtr (p : Addr) (offset : ℕ) :
    (Addr.fieldPtr p offset).depth = p.depth + 1 := rfl

/-- A `fieldPtr` subobject address is syntactically distinct from its parent address. -/
theorem Addr.fieldPtr_ne_self (p : Addr) (offset : ℕ) : Addr.fieldPtr p offset ≠ p := by
  intro h
  have hd := congrArg Addr.depth h
  simp at hd

/-- Root allocation identifier underlying an address (`none` for `null` chains). -/
@[expose] def Addr.rootId : Addr → Option ℕ
  | .null => none
  | .root id => some id
  | .fieldPtr p _ => p.rootId

@[simp] theorem Addr.rootId_null : Addr.null.rootId = none := rfl

@[simp] theorem Addr.rootId_root (id : ℕ) : (Addr.root id).rootId = some id := rfl

@[simp] theorem Addr.rootId_fieldPtr (p : Addr) (offset : ℕ) :
    (Addr.fieldPtr p offset).rootId = p.rootId := rfl

/-- Non-null addresses have a unique underlying root allocation identifier. -/
theorem Addr.isNonNull_iff_rootId_isSome (a : Addr) : a.isNonNull ↔ a.rootId.isSome := by
  induction a with
  | null => simp
  | root id => simp
  | fieldPtr p o ih => simpa using ih

/-! ### Runtime Type Identifiers (`main.tex:166, 235`) -/

/-- Unique `std::type_info` token representing a C++ class type in VeriFast ghost code
    (`main.tex:166, 235`). -/
@[ext]
structure TypeInfo (C : Type*) where
  /-- The C++ class uniquely represented by this `std::type_info` token. -/
  cls : C
  deriving DecidableEq, Repr

/-- VeriFast ghost `typeid(S)` operator evaluating to `S_type_info` (`main.tex:166`). -/
@[expose] def typeid {C : Type*} (S : C) : TypeInfo C := ⟨S⟩

@[simp] theorem typeid_cls {C : Type*} (S : C) : (typeid S).cls = S := rfl

/-- Every C++ class type has a unique `std::type_info` token (`main.tex:166, 235`). -/
theorem typeid_injective {C : Type*} : Function.Injective (typeid (C := C)) := by
  intro S₁ S₂ h
  exact congrArg TypeInfo.cls h

/-- Equality of `typeid` tokens is equivalent to equality of the underlying classes. -/
@[simp] theorem typeid_eq_iff {C : Type*} (S₁ S₂ : C) :
    typeid S₁ = typeid S₂ ↔ S₁ = S₂ :=
  typeid_injective.eq_iff

/-! ### Class Declarations and Inheritance Hierarchy (`main.tex:71–173`) -/

/-- Classification of a C++ class data member type as primitive or class-typed
    (`main.tex:85–88, 102`). -/
inductive FieldType (C : Type*) where
  /-- Primitive data member initialized by expression or unspecified value (`main.tex:87–88`). -/
  | primitive
  /-- Nested class-typed data member constructed/destructed via its class (`main.tex:86, 102`). -/
  | classType (cls : C)
  deriving DecidableEq, Repr

/-- Declaration of a data member in a C++ class (`main.tex:73–75, 85–88`). -/
@[ext]
structure FieldDecl (C F V : Type*) where
  /-- Field identifier. -/
  name : F
  /-- Whether the field has primitive or class type. -/
  fieldType : FieldType C
  /-- Optional default member initializer value (`main.tex:73–75`). -/
  defaultInit : Option V
  deriving DecidableEq

/-- Value selected for a primitive field during constructor initialization (`main.tex:85–90`):
    an initializer-list entry takes precedence over the class default member initializer,
    which takes precedence over an unspecified value `unspec`. -/
@[expose] def selectFieldInit {C F V : Type*}
    (initList : F → Option V) (f : FieldDecl C F V) (unspec : V) : V :=
  match initList f.name with
  | some v => v
  | none => f.defaultInit.getD unspec

@[simp] theorem selectFieldInit_initList {C F V : Type*}
    (initList : F → Option V) (f : FieldDecl C F V) (unspec v : V)
    (h : initList f.name = some v) :
    selectFieldInit initList f unspec = v := by
  simp [selectFieldInit, h]

@[simp] theorem selectFieldInit_default {C F V : Type*}
    (initList : F → Option V) (f : FieldDecl C F V) (unspec v : V)
    (hInit : initList f.name = none) (hDef : f.defaultInit = some v) :
    selectFieldInit initList f unspec = v := by
  simp [selectFieldInit, hInit, hDef]

@[simp] theorem selectFieldInit_unspec {C F V : Type*}
    (initList : F → Option V) (f : FieldDecl C F V) (unspec : V)
    (hInit : initList f.name = none) (hDef : f.defaultInit = none) :
    selectFieldInit initList f unspec = unspec := by
  simp [selectFieldInit, hInit, hDef]

/-- Direct base-class specifier pairing a base class with its nonnegative subobject offset
    `D_B_offset ≥ 0` (`main.tex:114–116`). -/
@[ext]
structure DirectBase (C : Type*) where
  /-- Direct base class identifier. -/
  base : C
  /-- Nonnegative subobject offset `D_B_offset` (`main.tex:116`). -/
  offset : ℕ
  deriving DecidableEq, Repr

/-- C++ class declaration capturing direct bases in derivation order, data members in
    declaration order, virtual/defined member functions, and instance predicates
    (`main.tex` §§3–6). -/
@[ext]
structure ClassDecl (C F M P V : Type*) where
  /-- Direct base classes in declared derivation order (`main.tex:133, 144`). -/
  bases : List (DirectBase C)
  /-- Data members in order of declaration (`main.tex:75, 85, 102`). -/
  fields : List (FieldDecl C F V)
  /-- Member functions declared `virtual` in this class (`main.tex:162`). -/
  virtualMethods : List M
  /-- Member functions defined (implemented or overridden) in this class (`main.tex:162, 243`). -/
  definedMethods : List M
  /-- Instance predicates declared or overridden in this class (`main.tex:229, 235`). -/
  instancePreds : List P

/-- A C++ class hierarchy mapping each class identifier to its declaration. -/
@[ext]
structure ClassHierarchy (C F M P V : Type*) where
  /-- Class declaration lookup table. -/
  decl : C → ClassDecl C F M P V

section HierarchyPredicates

variable {C F M P V : Type*}

/-- Direct inheritance relation: `DirectBaseRel H B D` holds when `B` is a direct base
    class of `D` (`main.tex:114`). -/
@[expose] def DirectBaseRel (H : ClassHierarchy C F M P V) (B D : C) : Prop :=
  ∃ b ∈ (H.decl D).bases, b.base = B

/-- Reflexive-transitive derivation relation: `DerivesFrom H D B` holds when `D` equals `B`
    or transitively derives from `B` (`main.tex:114, 122`). -/
@[expose] def DerivesFrom (H : ClassHierarchy C F M P V) (D B : C) : Prop :=
  Relation.ReflTransGen (fun X Y ↦ DirectBaseRel H Y X) D B

/-- Strict transitive derivation relation: `StrictDerivesFrom H D B` holds when `D` derives
    from `B` through at least one direct base step (`main.tex:114`). -/
@[expose] def StrictDerivesFrom (H : ClassHierarchy C F M P V) (D B : C) : Prop :=
  Relation.TransGen (fun X Y ↦ DirectBaseRel H Y X) D B

/-- Direct subobject dependency relation `SubobjectDep H B S`: `B` is either a direct base
    class of `S` or the class type of a data member of `S` (`main.tex:86, 102, 133`). -/
@[expose] def SubobjectDep (H : ClassHierarchy C F M P V) (B S : C) : Prop :=
  DirectBaseRel H B S ∨ ∃ f ∈ (H.decl S).fields, f.fieldType = .classType B

/-- Acyclicity / well-foundedness of C++ inheritance and by-value class-field containment. -/
@[expose] def WellFoundedHierarchy (H : ClassHierarchy C F M P V) : Prop :=
  WellFounded (SubobjectDep H)

/-- `HasBases H S` holds when class `S` derives from at least one direct base class
    (`main.tex:139, 145, 156`). -/
@[expose] def HasBases (H : ClassHierarchy C F M P V) (S : C) : Prop :=
  (H.decl S).bases ≠ []

/-- `IsPolymorphic H S` holds when class `S` declares or inherits at least one `virtual`
    member function (`main.tex:162`). -/
@[expose] def IsPolymorphic (H : ClassHierarchy C F M P V) (S : C) : Prop :=
  ∃ B, DerivesFrom H S B ∧ (H.decl B).virtualMethods ≠ []

/-- `DistinctBaseOffsets H` asserts that every class assigns distinct nonnegative subobject
    offsets to its direct base classes (`main.tex:116, 130`). -/
@[expose] def DistinctBaseOffsets (H : ClassHierarchy C F M P V) : Prop :=
  ∀ S, ((H.decl S).bases.map DirectBase.offset).Nodup

/-- Every class derives from itself. -/
theorem derivesFrom_refl (H : ClassHierarchy C F M P V) (S : C) : DerivesFrom H S S :=
  Relation.ReflTransGen.refl

/-- Transitivity of class derivation. -/
theorem derivesFrom_trans {H : ClassHierarchy C F M P V} {D B A : C}
    (hDB : DerivesFrom H D B) (hBA : DerivesFrom H B A) : DerivesFrom H D A :=
  Relation.ReflTransGen.trans hDB hBA

/-- A direct base relationship yields a derivation step. -/
theorem derivesFrom_of_directBase {H : ClassHierarchy C F M P V} {B D : C}
    (h : DirectBaseRel H B D) : DerivesFrom H D B :=
  Relation.ReflTransGen.single h

/-- Polymorphism is preserved by derivation: any class deriving from a polymorphic base
    is itself polymorphic (`main.tex:162`). -/
theorem isPolymorphic_of_derivesFrom {H : ClassHierarchy C F M P V} {D B : C}
    (hDB : DerivesFrom H D B) (hB : IsPolymorphic H B) : IsPolymorphic H D := by
  rcases hB with ⟨A, hBA, hVirt⟩
  exact ⟨A, derivesFrom_trans hDB hBA, hVirt⟩

/-- Any class declaring a virtual member function is polymorphic (`main.tex:162`). -/
theorem isPolymorphic_of_virtualMethods {H : ClassHierarchy C F M P V} {S : C}
    (h : (H.decl S).virtualMethods ≠ []) : IsPolymorphic H S :=
  ⟨S, derivesFrom_refl H S, h⟩

/-- Well-foundedness of subobject dependencies implies well-foundedness of direct
    inheritance. -/
theorem wellFounded_directBaseRel {H : ClassHierarchy C F M P V}
    (hWF : WellFoundedHierarchy H) : WellFounded (DirectBaseRel H) :=
  Subrelation.wf (fun h ↦ Or.inl h) hWF

/-- In a well-founded hierarchy, no class strictly derives from itself. -/
theorem not_strictDerivesFrom_self {H : ClassHierarchy C F M P V}
    (hWF : WellFoundedHierarchy H) (S : C) : ¬ StrictDerivesFrom H S S := by
  have hInv : WellFounded (Relation.TransGen (DirectBaseRel H)) :=
    (wellFounded_directBaseRel hWF).transGen
  have hSw : ∀ X Y, StrictDerivesFrom H X Y → Relation.TransGen (DirectBaseRel H) Y X := by
    intro X Y h
    induction h with
    | single hxy => exact Relation.TransGen.single hxy
    | tail _ hyz ih => exact Relation.TransGen.head hyz ih
  intro hSelf
  exact hInv.irrefl.irrefl S (hSw S S hSelf)

/-- In a well-founded hierarchy, direct inheritance is irreflexive. -/
theorem not_directBaseRel_self {H : ClassHierarchy C F M P V}
    (hWF : WellFoundedHierarchy H) (S : C) : ¬ DirectBaseRel H S S :=
  fun h ↦ not_strictDerivesFrom_self hWF S (Relation.TransGen.single h)

end HierarchyPredicates

/-! ### VeriFast Separation-Logic Chunks and Fractional Symbolic Heaps (`main.tex` §§2–6) -/

/-- Separation-logic heap chunks produced and consumed by VeriFast when verifying C++
    programs (`main.tex:69, 75, 96, 139, 168, 235`). -/
inductive Chunk (C F P V : Type*) where
  /-- C heap allocation chunk `malloc_block` produced by `malloc` and consumed by `free`
      (`main.tex:69`). -/
  | mallocBlock (cls : C) (addr : Addr)
  /-- C++ heap allocation chunk `new_block_S(addr)` produced by `new` and consumed by `delete`
      (`main.tex:69, 96, 110, 263`). -/
  | newBlock (cls : C) (addr : Addr)
  /-- Field points-to chunk `S_m(addr, val)` (`main.tex:75, 102`). -/
  | field (cls : C) (fld : F) (addr : Addr) (val : V)
  /-- Base-construction witness chunk `S_bases_constructed(addr)` (`main.tex:139, 145, 156`). -/
  | basesConstructed (cls : C) (addr : Addr)
  /-- Runtime-type predicate chunk `S_vtype(addr, info)` (`main.tex:168–172, 186–214`). -/
  | vtype (cls : C) (addr : Addr) (info : TypeInfo C)
  /-- Dynamically bound instance predicate chunk `S#pred(addr, info, args)`
      (`main.tex:235–247`). -/
  | instPred (cls : C) (pred : P) (addr : Addr) (info : TypeInfo C) (args : List V)
  deriving DecidableEq

/-- A VeriFast fractional-permission symbolic heap, represented as a canonical `Mathlib`
    finitely supported map `Chunk →₀ ℚ≥0` assigning each chunk its accumulated nonnegative
    rational permission fraction. Empty heap is `0`; separating conjunction is `+`. -/
abbrev SymHeap (C F P V : Type*) := Chunk C F P V →₀ ℚ≥0

section SymHeapAPI

variable {C F P V : Type*}

/-- Singleton symbolic heap containing chunk `c` with permission fraction `q` (default `1`). -/
@[expose] noncomputable def chunkHeap (c : Chunk C F P V) (q : ℚ≥0 := 1) : SymHeap C F P V :=
  Finsupp.single c q

@[simp] theorem chunkHeap_zero (c : Chunk C F P V) : chunkHeap c 0 = 0 :=
  Finsupp.single_zero c

/-- Splitting and merging fractional permissions on the same chunk. -/
theorem chunkHeap_add (c : Chunk C F P V) (p q : ℚ≥0) :
    chunkHeap c (p + q) = chunkHeap c p + chunkHeap c q :=
  Finsupp.single_add c p q

@[simp] theorem chunkHeap_apply_self (c : Chunk C F P V) (q : ℚ≥0) :
    chunkHeap c q c = q :=
  Finsupp.single_eq_same

theorem chunkHeap_apply_of_ne {c c' : Chunk C F P V} (q : ℚ≥0) (h : c ≠ c') :
    chunkHeap c q c' = 0 :=
  Finsupp.single_eq_of_ne h.symm

/-- Predicate asserting that symbolic heap `h` holds a positive permission fraction of `c`. -/
@[expose] def hasPositiveFrac (h : SymHeap C F P V) (c : Chunk C F P V) : Prop :=
  0 < h c

/-- Exact symbolic consumption relation: `ConsumeRel Δ h h'` holds iff `h = h' + Δ`, i.e.
    symbolic heap `h` contains at least all chunk fractions in `Δ` and removing `Δ` leaves
    exact remainder `h'`. -/
@[expose] def ConsumeRel (Δ : SymHeap C F P V) (h h' : SymHeap C F P V) : Prop :=
  h = h' + Δ

/-- Producing `Δ` then consuming `Δ` restores the exact starting heap. -/
theorem consumeRel_add_right (h Δ : SymHeap C F P V) : ConsumeRel Δ (h + Δ) h := rfl

/-- Consuming `Δ` from `h` with zero residual heap means `h = Δ`. -/
theorem eq_of_consumeRel_zero {Δ h : SymHeap C F P V} (hc : ConsumeRel Δ h 0) : h = Δ := by
  simpa [ConsumeRel] using hc

/-- Exact consumption uniquely determines the residual symbolic heap. -/
theorem consumeRel_unique {Δ h h₁ h₂ : SymHeap C F P V}
    (h1 : ConsumeRel Δ h h₁) (h2 : ConsumeRel Δ h h₂) : h₁ = h₂ :=
  add_right_cancel (h1.symm.trans h2)

/-- Framing property of exact consumption: if `Δ` can be consumed from `h` leaving `h'`,
    then `Δ` can be consumed from `h + frame` leaving `h' + frame`. -/
theorem consumeRel_frame {Δ h h' : SymHeap C F P V} (frame : SymHeap C F P V)
    (hc : ConsumeRel Δ h h') : ConsumeRel Δ (h + frame) (h' + frame) := by
  change h + frame = (h' + frame) + Δ
  rw [hc, add_right_comm]

/-- If `Δ` is consumable from `h`, then `Δ ≤ h` pointwise on every chunk. -/
theorem le_of_consumeRel {Δ h h' : SymHeap C F P V} (hc : ConsumeRel Δ h h') : Δ ≤ h := by
  intro c
  rw [hc, Finsupp.add_apply]
  exact le_add_of_nonneg_left (zero_le (a := h' c))

/-- If `h` has strictly less permission on some chunk `c` than `Δ` requires, `Δ` cannot be
    consumed from `h`. -/
theorem not_consumeRel_of_lt {Δ h : SymHeap C F P V} {c : Chunk C F P V}
    (hlt : h c < Δ c) : ¬ ∃ h', ConsumeRel Δ h h' := by
  rintro ⟨h', hc⟩
  have hle : Δ c ≤ h c := le_of_consumeRel hc c
  exact not_lt_of_ge hle hlt

/-- Consuming a nonzero chunk from the empty heap `0` is impossible. -/
theorem not_consumeRel_zero_of_ne_zero {Δ : SymHeap C F P V} (hΔ : Δ ≠ 0) :
    ¬ ∃ h', ConsumeRel Δ 0 h' := by
  rintro ⟨h', hc⟩
  have hle : Δ ≤ 0 := le_of_consumeRel hc
  exact hΔ (le_antisymm hle (fun c ↦ zero_le (a := Δ c)))

/-- Sequential consumption composes additively. -/
theorem consumeRel_comp {Δ₁ Δ₂ h₀ h₁ h₂ : SymHeap C F P V}
    (h01 : ConsumeRel Δ₁ h₀ h₁) (h12 : ConsumeRel Δ₂ h₁ h₂) :
    ConsumeRel (Δ₁ + Δ₂) h₀ h₂ := by
  change h₀ = h₂ + (Δ₁ + Δ₂)
  rw [h01, h12, add_assoc, add_comm Δ₂ Δ₁]

/-- Summing a list of heaps in reverse order yields the same `SymHeap`. -/
theorem list_sum_reverse (ls : List (SymHeap C F P V)) : ls.reverse.sum = ls.sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp [List.reverse_cons, List.sum_append, ih, add_comm]

/-- A sum of heaps has permission `0` on chunk `c` iff every element in the list has
    permission `0` on `c`. -/
theorem list_sum_apply_eq_zero_iff (ls : List (SymHeap C F P V)) (c : Chunk C F P V) :
    ls.sum c = 0 ↔ ∀ h ∈ ls, h c = 0 := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, Finsupp.add_apply, _root_.add_eq_zero_iff_of_nonneg (zero_le (a := x c))
      (zero_le (a := xs.sum c)), ih]
    simp

end SymHeapAPI

/-! ### Separation-Logic Assertions (`main.tex` §§3–6) -/

/-- A separation-logic assertion over VeriFast symbolic heaps. -/
abbrev Assertion (C F P V : Type*) := SymHeap C F P V → Prop

section AssertionAPI

variable {C F P V : Type*}

/-- Empty-heap assertion `emp` (`h = 0`). -/
@[expose] def emp : Assertion C F P V := fun h ↦ h = 0

/-- Separating conjunction `A ∗ B` (`&*&` in VeriFast, `main.tex:247`). -/
@[expose] def sep (A B : Assertion C F P V) : Assertion C F P V :=
  fun h ↦ ∃ h₁ h₂, h = h₁ + h₂ ∧ A h₁ ∧ B h₂

/-- Semantic entailment `A ⊢ B` between separation-logic assertions. -/
@[expose] def entails (A B : Assertion C F P V) : Prop :=
  ∀ h, A h → B h

/-- Exact single-chunk assertion holding permission `q` (default `1`) of chunk `c`. -/
@[expose] def chunkAssert (c : Chunk C F P V) (q : ℚ≥0 := 1) : Assertion C F P V :=
  fun h ↦ h = chunkHeap c q

/-- Existential dummy-pattern field assertion `S_m(addr, _)` consumed during primitive field
    destruction (`main.tex:102`). -/
@[expose] def fieldAny (S : C) (m : F) (addr : Addr) : Assertion C F P V :=
  fun h ↦ ∃ v : V, h = chunkHeap (.field S m addr v) 1

/-- Existential positive-fraction `vtype` assertion `(some fraction of) S_vtype(addr, _)`
    required for virtual member function calls (`main.tex:172, 243`). -/
@[expose] def vtypeAnyFrac (S : C) (addr : Addr) : Assertion C F P V :=
  fun h ↦ ∃ (q : ℚ≥0) (info : TypeInfo C), 0 < q ∧ h = chunkHeap (.vtype S addr info) q

/-- Pure boolean/propositional assertion holding on the empty heap. -/
@[expose] def pureAssert (φ : Prop) : Assertion C F P V :=
  fun h ↦ h = 0 ∧ φ

/-- Commutativity of separating conjunction. -/
theorem sep_comm (A B : Assertion C F P V) : sep A B = sep B A := by
  funext h
  apply propext
  constructor <;> rintro ⟨h₁, h₂, rfl, hA, hB⟩
  · exact ⟨h₂, h₁, add_comm h₁ h₂, hB, hA⟩
  · exact ⟨h₂, h₁, add_comm h₁ h₂, hB, hA⟩

/-- Associativity of separating conjunction. -/
theorem sep_assoc (A B D : Assertion C F P V) : sep (sep A B) D = sep A (sep B D) := by
  funext h
  apply propext
  constructor
  · rintro ⟨_, h₃, rfl, ⟨h₁, h₂, rfl, hA, hB⟩, hD⟩
    exact ⟨h₁, h₂ + h₃, add_assoc h₁ h₂ h₃, hA, ⟨h₂, h₃, rfl, hB, hD⟩⟩
  · rintro ⟨h₁, _, rfl, hA, ⟨h₂, h₃, rfl, hB, hD⟩⟩
    exact ⟨h₁ + h₂, h₃, (add_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, rfl, hA, hB⟩, hD⟩

/-- Right unit law for `emp`. -/
@[simp] theorem sep_emp (A : Assertion C F P V) : sep A emp = A := by
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, rfl, hA, rfl⟩
    simpa using hA
  · intro hA
    exact ⟨h, 0, (add_zero h).symm, hA, rfl⟩

/-- Left unit law for `emp`. -/
@[simp] theorem emp_sep (A : Assertion C F P V) : sep emp A = A := by
  rw [sep_comm, sep_emp]

/-- Reflexivity of separation-logic entailment. -/
theorem entails_refl (A : Assertion C F P V) : entails A A := fun _ h ↦ h

/-- Transitivity of separation-logic entailment. -/
theorem entails_trans {A B D : Assertion C F P V}
    (h1 : entails A B) (h2 : entails B D) : entails A D :=
  fun h hA ↦ h2 h (h1 h hA)

/-- Frame monotonicity of separating conjunction under entailment. -/
theorem sep_mono {A₁ A₂ B₁ B₂ : Assertion C F P V}
    (hA : entails A₁ A₂) (hB : entails B₁ B₂) : entails (sep A₁ B₁) (sep A₂ B₂) := by
  rintro h ⟨h₁, h₂, rfl, h1, h2⟩
  exact ⟨h₁, h₂, rfl, hA h₁ h1, hB h₂ h2⟩

end AssertionAPI

end Papers.arxiv_2212_13754

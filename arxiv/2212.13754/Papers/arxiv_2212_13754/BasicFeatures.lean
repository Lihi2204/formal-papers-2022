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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2212_13754.Defs

import Mathlib.Data.NNRat.Lemmas

/-!
# VeriFast C++ Basic Features, Classes, and Objects (§§2–3)

Formalization of Sections 2 and 3 of Niels Mommen and Bart Jacobs,
*Verification of C++ Programs with VeriFast* (`arXiv:2212.13754`,
`main.tex` lines 63–110).

## Main definitions

* `LValueRef`, `evalRefAsAddr`, `addrOfRef`, `lvalueToRvalue`: C++ lvalue references as
  pointer-equivalent addresses with implicit dereference (`main.tex:66`).
* `flatFieldsHeap`: field chunks produced in declaration order by a class constructor
  (`main.tex:75, 85–90`).
* `BasicAction` and `basicHeapLTS`: `Cslib.LTS` symbolic-execution transition system for
  `malloc`/`free`, `new`/`delete`, flat object construction/destruction, and delegating
  constructors (`main.tex:69, 81–110`).
* `NonStaticMemberSpec` and `NonStaticMethodVerified`: non-static member function
  verification with non-null `this` assumption and zero-leak postcondition consumption
  (`main.tex:77–79`).
* `AllocKind` and `ExplicitDtorAllowed`: prohibition of explicit destructor calls on
  stack-allocated objects (`main.tex:108`).

## Main results

* `addrOfRef_eq_evalRefAsAddr` and `lvalueToRvalue_iff_ptr_field`: address-of-reference
  and implicit dereference laws (`main.tex:66`).
* `new_cannot_free` and `malloc_cannot_delete`: `new`/`delete` and `malloc`/`free` cannot
  be used interchangeably (`main.tex:69`).
* `memberCall_rejects_null` and `memberCall_zero_leak`: non-static member calls forbid
  null targets and leak zero chunks (`main.tex:79`).
* `ctor_dtor_flat_fields_balanced`: declaration-order field construction followed by
  reverse-order field destruction restores the exact symbolic heap (`main.tex:89–92, 103–106`).
* `delegating_ctor_skips_direct_fields`: delegating constructors defer field initialization
  to the target constructor (`main.tex:94`).
* `delete_prevents_double_destruction`: heap `delete` consumes `new_block_S(addr)`, making
  double destruction impossible (`main.tex:110`).
-/

public section

namespace Papers.arxiv_2212_13754

/-! ### §2.1 Lvalue References (`main.tex:66`) -/

/-- A C++ lvalue reference in VeriFast, storing the address of the referenced object
    (`main.tex:66`). -/
@[ext]
structure LValueRef where
  /-- Address of the referenced object. -/
  target : Addr
  deriving DecidableEq, Repr

/-- Default evaluation of an lvalue reference returns the address of the referenced object
    (`main.tex:66`). -/
@[expose] def evalRefAsAddr (r : LValueRef) : Addr := r.target

/-- Taking the address of an lvalue reference (`&r`) produces a pointer to the referenced
    object (`main.tex:66`). -/
@[expose] def addrOfRef (r : LValueRef) : Addr := r.target

/-- Lvalue-to-rvalue conversion on an lvalue reference implicitly dereferences its pointer
    by requiring a positive-fraction field chunk at `r.target` (`main.tex:66`). -/
@[expose] def lvalueToRvalue {C F P V : Type*}
    (h : SymHeap C F P V) (S : C) (m : F) (r : LValueRef) (v : V) : Prop :=
  hasPositiveFrac h (.field S m r.target v)

/-- Taking the address of an lvalue reference agrees with its default pointer evaluation
    (`main.tex:66`). -/
theorem addrOfRef_eq_evalRefAsAddr (r : LValueRef) : addrOfRef r = evalRefAsAddr r := rfl

/-- Implicit lvalue-to-rvalue dereference of a reference holds iff the underlying pointer
    holds a positive-fraction field chunk (`main.tex:66`). -/
theorem lvalueToRvalue_iff_ptr_field {C F P V : Type*}
    (h : SymHeap C F P V) (S : C) (m : F) (r : LValueRef) (v : V) :
    lvalueToRvalue h S m r v ↔ hasPositiveFrac h (.field S m (addrOfRef r) v) :=
  Iff.rfl

/-! ### §3 Non-Static Member Functions (`main.tex:77–79`) -/

/-- Specification of a non-static member function with implicit `this` parameter
    (`main.tex:77–79`). -/
structure NonStaticMemberSpec (C F P V : Type*) where
  /-- Precondition parameterized by the implicit `this` address. -/
  pre : Addr → Assertion C F P V
  /-- Postcondition parameterized by the implicit `this` address. -/
  post : Addr → Assertion C F P V

/-- Call-site obligation for a non-static member function on target `thisAddr`:
    the target must be provably non-null, and the precondition must be consumable from `h`,
    producing the postcondition with framing (`main.tex:79`). -/
@[expose] def NonStaticCallValid {C F P V : Type*}
    (spec : NonStaticMemberSpec C F P V) (thisAddr : Addr)
    (h_in h_out : SymHeap C F P V) : Prop :=
  thisAddr.isNonNull ∧
    ∃ h_pre h_post h_frame,
      h_in = h_pre + h_frame ∧
      spec.pre thisAddr h_pre ∧
      spec.post thisAddr h_post ∧
      h_out = h_post + h_frame

/-- Body verification judgment for a non-static member function (`main.tex:79`):
    for every fresh non-null `thisAddr`, producing `pre` and executing `body` reaches a
    state where consuming `post` leaves zero leaked chunks (`0`). -/
@[expose] def NonStaticMethodVerified {C F P V : Type*}
    (spec : NonStaticMemberSpec C F P V)
    (body : Addr → SymHeap C F P V → SymHeap C F P V → Prop) : Prop :=
  ∀ thisAddr : Addr, thisAddr.isNonNull →
    ∀ h_pre h_mid, spec.pre thisAddr h_pre → body thisAddr h_pre h_mid →
      ∃ h_post, spec.post thisAddr h_post ∧ ConsumeRel h_post h_mid 0

/-- Calling a non-static member function on a null pointer is unconditionally rejected
    (`main.tex:79`). -/
theorem memberCall_rejects_null {C F P V : Type*}
    (spec : NonStaticMemberSpec C F P V) (h_in h_out : SymHeap C F P V) :
    ¬ NonStaticCallValid spec Addr.null h_in h_out := by
  rintro ⟨hnn, _⟩
  exact Addr.isNonNull_null hnn

/-- Every verified non-static member function consumes its postcondition with zero leaked
    chunks (`main.tex:79`). -/
theorem memberCall_zero_leak {C F P V : Type*}
    {spec : NonStaticMemberSpec C F P V}
    {body : Addr → SymHeap C F P V → SymHeap C F P V → Prop}
    (hVer : NonStaticMethodVerified spec body)
    {thisAddr : Addr} (hnn : thisAddr.isNonNull)
    {h_pre h_mid : SymHeap C F P V}
    (hPre : spec.pre thisAddr h_pre) (hBody : body thisAddr h_pre h_mid) :
    ∃ h_post, spec.post thisAddr h_post ∧ h_mid = h_post := by
  rcases hVer thisAddr hnn h_pre h_mid hPre hBody with ⟨h_post, hPost, hCons⟩
  exact ⟨h_post, hPost, eq_of_consumeRel_zero hCons⟩

/-- Concrete inhabitant of `NonStaticMethodVerified` (`main.tex:79`): a member function
    updating field `S_m(this, v₀)` to `S_m(this, v₁)` satisfies its contract with zero
    leaked chunks. -/
theorem nonStaticMethodVerified_fieldWrite {C F P V : Type*}
    (S : C) (m : F) (v₀ v₁ : V) :
    NonStaticMethodVerified
      (NonStaticMemberSpec.mk
        (fun a ↦ chunkAssert (P := P) (.field S m a v₀) 1)
        (fun a ↦ chunkAssert (P := P) (.field S m a v₁) 1))
      (fun a h_in h_out ↦
        ∃ h_mid, ConsumeRel (chunkHeap (.field S m a v₀) 1) h_in h_mid ∧
          h_out = h_mid + chunkHeap (.field S m a v₁) 1) := by
  rintro a _ h_pre _ hPre ⟨h_rem, hCons, rfl⟩
  change h_pre = chunkHeap (.field S m a v₀) 1 at hPre
  have hZero : h_rem = 0 := by
    apply consumeRel_unique hCons
    simpa [hPre] using consumeRel_add_right 0 (chunkHeap (.field S m a v₀) 1)
  refine ⟨chunkHeap (.field S m a v₁) 1, rfl, ?_⟩
  simpa [hZero] using consumeRel_add_right 0 (chunkHeap (.field S m a v₁) 1)

/-! ### §2 & §§3.1–3.2 Heap Allocation, Construction, and Destruction (`main.tex:69, 81–110`) -/

section FlatObjects

variable {C F P V : Type*}

/-- Symbolic heap of primitive field chunks produced in declaration order for class `S` at
    `addr` (`main.tex:75, 85–90`). -/
@[expose] noncomputable def flatFieldsHeap (S : C) (addr : Addr)
    (fields : List (FieldDecl C F V)) (initList : F → Option V) (unspec : V) :
    SymHeap C F P V :=
  (fields.map fun f ↦
    match f.fieldType with
    | .primitive => chunkHeap (.field S f.name addr (selectFieldInit initList f unspec)) 1
    | .classType _ => 0).sum

/-- Symbolic heap of primitive field chunks consumed in reverse order of declaration during
    destruction (`main.tex:102–106`), where `vals f` records the value matched by the
    wildcard pattern `S_m(addr, _)`. -/
@[expose] noncomputable def flatFieldsDestructHeap (S : C) (addr : Addr)
    (fields : List (FieldDecl C F V)) (vals : F → V) : SymHeap C F P V :=
  (fields.reverse.map fun f ↦
    match f.fieldType with
    | .primitive => chunkHeap (.field S f.name addr (vals f.name)) 1
    | .classType _ => 0).sum

/-- Reverse-order primitive field destruction matches declaration-order construction whenever
    every primitive field matches its initialized value (`main.tex:89–92, 102–106`). -/
theorem flatFieldsDestructHeap_eq_flatFieldsHeap (S : C) (addr : Addr)
    (fields : List (FieldDecl C F V)) (initList : F → Option V) (unspec : V)
    (vals : F → V)
    (hMatch : ∀ f ∈ fields, f.fieldType = .primitive →
      vals f.name = selectFieldInit initList f unspec) :
    (flatFieldsDestructHeap (P := P) S addr fields vals : SymHeap C F P V) =
      flatFieldsHeap (P := P) S addr fields initList unspec := by
  unfold flatFieldsDestructHeap flatFieldsHeap
  rw [List.map_reverse, list_sum_reverse]
  congr 1
  apply List.map_congr_left
  intro f hf
  cases hft : f.fieldType with
  | primitive =>
    rw [hMatch f hf hft]
  | classType _ => rfl

/-- Symbolic execution actions for C `malloc`/`free`, C++ `new`/`delete`, and flat object
    construction and destruction (`main.tex:69, 81–110`). -/
inductive BasicAction (C F V : Type*) where
  /-- C heap allocation producing `malloc_block` (`main.tex:69`). -/
  | malloc (S : C) (addr : Addr)
  /-- C heap deallocation consuming `malloc_block` (`main.tex:69`). -/
  | free (S : C) (addr : Addr)
  /-- Step (1) of constructor: produce field chunks in declaration order (`main.tex:90`). -/
  | constructFlat (S : C) (addr : Addr) (fields : List (FieldDecl C F V))
      (initList : F → Option V) (unspec : V)
  /-- Step (2) of destructor: consume field chunks in reverse order (`main.tex:105`). -/
  | destructFlat (S : C) (addr : Addr) (fields : List (FieldDecl C F V)) (vals : F → V)
  /-- C++ `new S`: construct object and produce `new_block_S(addr)` (`main.tex:69, 96`). -/
  | newFlat (S : C) (addr : Addr) (fields : List (FieldDecl C F V))
      (initList : F → Option V) (unspec : V)
  /-- C++ `delete addr`: destruct object and consume `new_block_S(addr)` (`main.tex:69, 110`). -/
  | deleteFlat (S : C) (addr : Addr) (fields : List (FieldDecl C F V)) (vals : F → V)

/-- Single-step symbolic execution relation for `BasicAction`. -/
@[expose] def BasicStep (h : SymHeap C F P V) (a : BasicAction C F V)
    (h' : SymHeap C F P V) : Prop :=
  match a with
  | .malloc S addr =>
      addr.isNonNull ∧ h' = h + chunkHeap (.mallocBlock S addr) 1
  | .free S addr =>
      addr.isNonNull ∧ ConsumeRel (chunkHeap (.mallocBlock S addr) 1) h h'
  | .constructFlat S addr fields initList unspec =>
      addr.isNonNull ∧ h' = h + flatFieldsHeap S addr fields initList unspec
  | .destructFlat S addr fields vals =>
      addr.isNonNull ∧ ConsumeRel (flatFieldsDestructHeap S addr fields vals) h h'
  | .newFlat S addr fields initList unspec =>
      addr.isNonNull ∧
      h' = h + flatFieldsHeap S addr fields initList unspec + chunkHeap (.newBlock S addr) 1
  | .deleteFlat S addr fields vals =>
      addr.isNonNull ∧
      ∃ h_mid,
        ConsumeRel (flatFieldsDestructHeap S addr fields vals) h h_mid ∧
        ConsumeRel (chunkHeap (.newBlock S addr) 1) h_mid h'

/-- Canonical `Cslib.LTS` symbolic-execution labeled transition system for §2 and §3
    operations (`main.tex:69, 81–110`). -/
@[expose] def basicHeapLTS : Cslib.LTS (SymHeap C F P V) (BasicAction C F V) where
  Tr := BasicStep

/-- Helper: `flatFieldsHeap` contains zero permission for any `mallocBlock` chunk. -/
theorem flatFieldsHeap_apply_mallocBlock (S S' : C) (addr addr' : Addr)
    (fields : List (FieldDecl C F V)) (initList : F → Option V) (unspec : V) :
    (flatFieldsHeap (P := P) S addr fields initList unspec) (.mallocBlock S' addr') = 0 := by
  unfold flatFieldsHeap
  rw [list_sum_apply_eq_zero_iff]
  intro h hh
  rcases List.mem_map.mp hh with ⟨f, _, rfl⟩
  cases f.fieldType with
  | primitive => exact chunkHeap_apply_of_ne 1 (by intro hc; cases hc)
  | classType _ => simp

/-- Helper: `flatFieldsHeap` contains zero permission for any `newBlock` chunk. -/
theorem flatFieldsHeap_apply_newBlock (S S' : C) (addr addr' : Addr)
    (fields : List (FieldDecl C F V)) (initList : F → Option V) (unspec : V) :
    (flatFieldsHeap (P := P) S addr fields initList unspec) (.newBlock S' addr') = 0 := by
  unfold flatFieldsHeap
  rw [list_sum_apply_eq_zero_iff]
  intro h hh
  rcases List.mem_map.mp hh with ⟨f, _, rfl⟩
  cases f.fieldType with
  | primitive => exact chunkHeap_apply_of_ne 1 (by intro hc; cases hc)
  | classType _ => simp

/-- **§2 (`main.tex:69`)**: An object allocated on the heap via C++ `new` (starting from a
    frame holding no `malloc_block` chunk for `(S', addr)`) cannot be destroyed by C `free`. -/
theorem new_cannot_free {S S' : C} {addr : Addr} {fields : List (FieldDecl C F V)}
    {initList : F → Option V} {unspec : V} {h₀ h₁ : SymHeap C F P V}
    (hFrame : h₀ (.mallocBlock S' addr) = 0)
    (hNew : (basicHeapLTS (C := C) (F := F) (P := P) (V := V)).Tr h₀
      (.newFlat S addr fields initList unspec) h₁) :
    ¬ ∃ h₂, (basicHeapLTS (C := C) (F := F) (P := P) (V := V)).Tr h₁ (.free S' addr) h₂ := by
  rcases hNew with ⟨_, rfl⟩
  rintro ⟨h₂, _, hCons⟩
  have hne : (Chunk.newBlock S addr : Chunk C F P V) ≠ .mallocBlock S' addr := by
    intro hc; cases hc
  have hZero : (h₀ + flatFieldsHeap (P := P) S addr fields initList unspec +
      chunkHeap (.newBlock S addr) 1 : SymHeap C F P V) (.mallocBlock S' addr) = 0 := by
    rw [Finsupp.add_apply, Finsupp.add_apply, hFrame, flatFieldsHeap_apply_mallocBlock,
      chunkHeap_apply_of_ne 1 hne]
    simp
  have hlt : (h₀ + flatFieldsHeap (P := P) S addr fields initList unspec +
      chunkHeap (.newBlock S addr) 1 : SymHeap C F P V) (.mallocBlock S' addr) <
      (chunkHeap (.mallocBlock S' addr) 1 : SymHeap C F P V) (.mallocBlock S' addr) := by
    rw [hZero, chunkHeap_apply_self]
    exact zero_lt_one
  exact not_consumeRel_of_lt hlt ⟨h₂, hCons⟩

/-- **§2 (`main.tex:69`)**: An object allocated on the heap via C `malloc` (starting from a
    frame holding no `new_block` chunk for `(S', addr)`) cannot be destroyed by C++ `delete`. -/
theorem malloc_cannot_delete {S S' : C} {addr : Addr} {fields : List (FieldDecl C F V)}
    {vals : F → V} {h₀ h₁ : SymHeap C F P V}
    (hFrame : h₀ (.newBlock S' addr) = 0)
    (hMalloc : (basicHeapLTS (C := C) (F := F) (P := P) (V := V)).Tr h₀ (.malloc S addr) h₁) :
    ¬ ∃ h₂, (basicHeapLTS (C := C) (F := F) (P := P) (V := V)).Tr h₁
      (.deleteFlat S' addr fields vals) h₂ := by
  rcases hMalloc with ⟨_, rfl⟩
  rintro ⟨h₂, _, h_mid, hConsF, hConsN⟩
  have hComp : ConsumeRel (flatFieldsDestructHeap (P := P) S' addr fields vals +
      chunkHeap (.newBlock S' addr) 1) (h₀ + chunkHeap (.mallocBlock S addr) 1) h₂ :=
    consumeRel_comp hConsF hConsN
  have hle : (flatFieldsDestructHeap (P := P) S' addr fields vals +
      chunkHeap (.newBlock S' addr) 1 : SymHeap C F P V) (.newBlock S' addr) ≤
      (h₀ + chunkHeap (.mallocBlock S addr) 1 : SymHeap C F P V) (.newBlock S' addr) :=
    le_of_consumeRel hComp (.newBlock S' addr)
  have hne : (Chunk.mallocBlock S addr : Chunk C F P V) ≠ .newBlock S' addr := by
    intro hc; cases hc
  have hRhs : (h₀ + chunkHeap (.mallocBlock S addr) 1 : SymHeap C F P V)
      (.newBlock S' addr) = 0 := by
    rw [Finsupp.add_apply, hFrame, chunkHeap_apply_of_ne 1 hne]
    simp
  have hLhs : (1 : ℚ≥0) ≤ (flatFieldsDestructHeap (P := P) S' addr fields vals +
      chunkHeap (.newBlock S' addr) 1 : SymHeap C F P V) (.newBlock S' addr) := by
    rw [Finsupp.add_apply, chunkHeap_apply_self]
    exact le_add_of_nonneg_left (zero_le (a := _))
  rw [hRhs] at hle
  exact not_lt_of_ge (le_trans hLhs hle) zero_lt_one

/-- **§§3.1–3.2 (`main.tex:89–92, 103–106`)**: Constructing primitive fields in declaration
    order followed by destructing them in reverse order with matching field values is a
    valid `Cslib.LTS.MTr` trace returning to the exact initial symbolic heap `h`. -/
theorem ctor_dtor_fields_roundtrip (S : C) {addr : Addr} (hnn : addr.isNonNull)
    (fields : List (FieldDecl C F V)) (initList : F → Option V) (unspec : V)
    (vals : F → V)
    (hMatch : ∀ f ∈ fields, f.fieldType = .primitive →
      vals f.name = selectFieldInit initList f unspec)
    (h : SymHeap C F P V) :
    (basicHeapLTS (C := C) (F := F) (P := P) (V := V)).MTr h
      [.constructFlat S addr fields initList unspec,
       .destructFlat S addr fields vals] h := by
  refine Cslib.LTS.MTr.stepL ⟨hnn, rfl⟩ ?_
  apply Cslib.LTS.MTr.single
  refine ⟨hnn, ?_⟩
  rw [flatFieldsDestructHeap_eq_flatFieldsHeap (P := P) S addr fields initList unspec vals hMatch]
  exact consumeRel_add_right h _

/-- **§3.2 (`main.tex:110`)**: Heap allocation via `new` followed by `delete` consumes the
    object's field chunks and its unique `new_block_S(addr)` chunk, restoring the frame `h₀`;
    if `h₀` holds no extra `new_block_S(addr)` chunk, any second `delete` on `(S, addr)` is
    impossible (preventing double destruction). -/
theorem delete_prevents_double_destruction (S : C) {addr : Addr} (hnn : addr.isNonNull)
    (fields : List (FieldDecl C F V)) (initList : F → Option V) (unspec : V)
    (vals vals' : F → V)
    (hMatch : ∀ f ∈ fields, f.fieldType = .primitive →
      vals f.name = selectFieldInit initList f unspec)
    {h₀ : SymHeap C F P V} (hFresh : h₀ (.newBlock S addr) = 0) :
    (basicHeapLTS (C := C) (F := F) (P := P) (V := V)).MTr h₀
      [.newFlat S addr fields initList unspec,
       .deleteFlat S addr fields vals] h₀ ∧
    ¬ ∃ h₂, (basicHeapLTS (C := C) (F := F) (P := P) (V := V)).Tr h₀
      (.deleteFlat S addr fields vals') h₂ := by
  constructor
  · refine Cslib.LTS.MTr.stepL ⟨hnn, rfl⟩ ?_
    apply Cslib.LTS.MTr.single
    refine ⟨hnn, h₀ + chunkHeap (.newBlock S addr) 1, ?_, ?_⟩
    · rw [flatFieldsDestructHeap_eq_flatFieldsHeap (P := P) S addr fields initList unspec vals
        hMatch]
      change h₀ + flatFieldsHeap S addr fields initList unspec +
          chunkHeap (.newBlock S addr) 1 =
        (h₀ + chunkHeap (.newBlock S addr) 1) + flatFieldsHeap S addr fields initList unspec
      rw [add_right_comm]
    · exact consumeRel_add_right h₀ _
  · rintro ⟨h₂, _, h_mid, hConsF, hConsN⟩
    have hComp : ConsumeRel (flatFieldsDestructHeap (P := P) S addr fields vals' +
        chunkHeap (.newBlock S addr) 1) h₀ h₂ :=
      consumeRel_comp hConsF hConsN
    have hle : (flatFieldsDestructHeap (P := P) S addr fields vals' +
        chunkHeap (.newBlock S addr) 1 : SymHeap C F P V) (.newBlock S addr) ≤
        h₀ (.newBlock S addr) :=
      le_of_consumeRel hComp (.newBlock S addr)
    rw [hFresh, Finsupp.add_apply, chunkHeap_apply_self] at hle
    have h1 : (1 : ℚ≥0) ≤
        flatFieldsDestructHeap (P := P) S addr fields vals' (.newBlock S addr) + 1 :=
      le_add_of_nonneg_left (zero_le (a := _))
    exact not_lt_of_ge (le_trans h1 hle) zero_lt_one

/-! ### §3.1 Delegating Constructors (`main.tex:94`) & §3.2 Stack Lifetime (`main.tex:108`) -/

/-- Verification relation for a delegating constructor `C` that delegates to target
    constructor `targetCtor` (skipping direct field initialization) and then executes its
    own body `body` (`main.tex:94`). -/
@[expose] def DelegatingCtorStep
    (targetCtor body : SymHeap C F P V → SymHeap C F P V → Prop)
    (h_in h_out : SymHeap C F P V) : Prop :=
  ∃ h_mid, targetCtor h_in h_mid ∧ body h_mid h_out

/-- **§3.1 (`main.tex:94`)**: A delegating constructor with an empty body (`Eq`) has the
    exact same symbolic heap effect as its target constructor, without re-initializing
    fields. -/
theorem delegatingCtor_empty_body
    (targetCtor : SymHeap C F P V → SymHeap C F P V → Prop)
    (h_in h_out : SymHeap C F P V) :
    DelegatingCtorStep targetCtor Eq h_in h_out ↔ targetCtor h_in h_out := by
  constructor
  · rintro ⟨h_mid, hT, rfl⟩
    exact hT
  · intro hT
    exact ⟨h_out, hT, rfl⟩

/-- Allocation storage duration of a C++ object (`main.tex:96, 108`). -/
inductive AllocKind where
  /-- Automatic storage duration on the stack (destroyed at scope exit, `main.tex:108`). -/
  | stack
  /-- Dynamic storage duration on the heap (destroyed via `delete`, `main.tex:96, 110`). -/
  | heap
  deriving DecidableEq, Repr

/-- Whether VeriFast permits an explicit destructor call on an object of storage duration
    `kind` (`main.tex:108, 259`). -/
@[expose] def ExplicitDtorAllowed : AllocKind → Prop
  | .stack => False
  | .heap => False

/-- **§3.2 & §7 (`main.tex:108, 259`)**: Explicit destructor calls on stack-allocated objects
    are disallowed by VeriFast to prevent undefined behaviour on automatic scope-exit
    destruction. -/
theorem stack_explicit_dtor_disallowed : ¬ ExplicitDtorAllowed .stack := id

end FlatObjects

/-! ### Concrete Non-Vacuity Witness for §§2–3 -/

/-- Concrete two-field C++ class (`Point { int x = 1; int y = 42; }`) witnessing joint
    satisfiability of field initialization precedence, balanced construction/destruction,
    and double-`delete` prevention. -/
theorem basicFeatures_witness :
    ∃ (fx fy : FieldDecl String String ℤ)
      (initList : String → Option ℤ),
      selectFieldInit initList fx 0 = 10 ∧
      selectFieldInit initList fy 0 = 42 ∧
      (basicHeapLTS (C := String) (F := String) (P := String) (V := ℤ)).MTr 0
        [.newFlat "Point" (.root 1) [fx, fy] initList 0,
         .deleteFlat "Point" (.root 1) [fx, fy] (fun m ↦ if m = "x" then 10 else 42)] 0 ∧
      ¬ ∃ h₂, (basicHeapLTS (C := String) (F := String) (P := String) (V := ℤ)).Tr 0
        (.deleteFlat "Point" (.root 1) [fx, fy] (fun _ ↦ 0)) h₂ := by
  let fx : FieldDecl String String ℤ := ⟨"x", .primitive, some 1⟩
  let fy : FieldDecl String String ℤ := ⟨"y", .primitive, some 42⟩
  let initList : String → Option ℤ := fun m ↦ if m = "x" then some 10 else none
  refine ⟨fx, fy, initList, ?_, ?_, ?_⟩
  · simp [fx, initList]
  · simp [fy, initList]
  · exact delete_prevents_double_destruction (C := String) (F := String) (P := String)
      (V := ℤ) "Point" (addr := .root 1) (Addr.isNonNull_root 1) [fx, fy] initList 0
      (fun m ↦ if m = "x" then 10 else 42) (fun _ ↦ 0)
      (by
        intro f hf _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp [fx, fy, initList])
      (h₀ := 0) (by simp)

end Papers.arxiv_2212_13754

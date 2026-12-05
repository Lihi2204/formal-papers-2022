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
public import Papers.arxiv_2212_13754.Inheritance
public import Papers.arxiv_2212_13754.VirtualMethods

import Mathlib.Data.NNRat.Lemmas

/-!
# VeriFast C++ Instance Predicates, `thisType`, and Limitations (§§6–7)

Formalization of Sections 6 and 7 of Niels Mommen and Bart Jacobs,
*Verification of C++ Programs with VeriFast* (`arXiv:2212.13754`,
`main.tex` lines 228–263), together with an unconditional
non-degenerate 4-class polymorphic multiple-inheritance diamond witness inhabiting all
standing hypotheses jointly.

## Main definitions

* `evalInstPredExplicit` and `evalInstPredUnindexed`: explicit-index instance predicate
  evaluation and polymorphic vs. non-polymorphic syntactic sugar desugaring
  (`main.tex:235, 245–247`).
* `IsVirtualIn`, `IsFinalOverrider`, `OverridesAllPolyBases`, `staticThisType`, and
  `dynamicThisType`: final-overrider dynamic dispatch, VeriFast's mandatory override check
  across polymorphic direct bases, and the `thisType` ghost variable (`main.tex:162, 239–243`).
* `polyNewHeap` and `CanDeletePoly`: heap allocation and `delete` verification for
  polymorphic class hierarchies (`main.tex:96, 110, 263`).
* `diamondHierarchy`: concrete 4-class polymorphic diamond (`D <: B, C`, `B, C <: A`)
  serving as a non-degenerate intended-domain witness.

## Main results

* `evalInstPredUnindexed_nonPoly`, `evalInstPredUnindexed_poly`, and
  `instPred_distinct_class_index`: instance predicate desugaring and index separation
  (`main.tex:235, 247`).
* `thisType_callSite_eq_callee_of_overridesAll` and `thisType_mismatch_without_override`:
  call-site and callee `thisType` agreement under mandatory overriding, and sharpness
  counterexample when an inherited virtual method is not overridden (`main.tex:243`).
* `behavSubtyping_restored_with_instPred`: instance predicates restore behavioural
  subtyping without modifying the base method specification (`main.tex:249–253`).
* `delete_via_base_pointer_rejected`: heap-allocated derived objects cannot be destroyed
  via `delete` through a base pointer (`main.tex:263`).
* `multi_poly_base_virtual_dtor_obstruction`: single-parent instance-predicate overriding
  cannot simultaneously satisfy virtual destructor contracts of two distinct polymorphic
  bases (`main.tex:261`).
* `diamond_polymorphic_hierarchy_witness`: unconditional joint inhabitation of
  `WellFoundedHierarchy`, `DistinctBaseOffsets`, `OverridesAllPolyBases`, `DiamondSpec`,
  and `IsPolymorphic`.
-/

public section

namespace Papers.arxiv_2212_13754

/-! ### §6 Instance Predicates and Explicit-Target Desugaring (`main.tex:228–247`) -/

section InstancePreds

variable {C F M P V : Type*}

/-- Explicit-index instance predicate assertion `addr->pred(info)(args)` evaluating to
    `S#pred(addr, info, args)` (`main.tex:235, 245`). -/
@[expose] def evalInstPredExplicit (S : C) (pred : P) (addr : Addr)
    (info : TypeInfo C) (args : List V) : Assertion C F P V :=
  chunkAssert (.instPred S pred addr info args) 1

/-- Unindexed explicit-target instance predicate assertion `s_addr->s_pred(args)`
    (`main.tex:247`):
    - when `S` is non-polymorphic, evaluates directly to `S#s_pred(s_addr, S_type_info, args)`;
    - when `S` is polymorphic, desugars to
      `S_vtype(s_addr, ?s_type) &*& S#s_pred(s_addr, s_type, args)`. -/
@[expose] noncomputable def evalInstPredUnindexed (H : ClassHierarchy C F M P V)
    (S : C) (pred : P) (addr : Addr) (args : List V) : Assertion C F P V :=
  if @decide (IsPolymorphic H S) (Classical.propDecidable _) then
    fun h ↦ ∃ info : TypeInfo C,
      sep (chunkAssert (.vtype S addr info) 1)
          (chunkAssert (.instPred S pred addr info args) 1) h
  else
    chunkAssert (.instPred S pred addr (typeid S) args) 1

/-- **§6 (`main.tex:247`)**: For a non-polymorphic class `S`, `s_addr->s_pred(args)`
    evaluates directly to `S#s_pred(s_addr, S_type_info, args)`. -/
theorem evalInstPredUnindexed_nonPoly {H : ClassHierarchy C F M P V} {S : C}
    (hNonPoly : ¬ IsPolymorphic H S) (pred : P) (addr : Addr) (args : List V) :
    evalInstPredUnindexed H S pred addr args =
      evalInstPredExplicit S pred addr (typeid S) args := by
  unfold evalInstPredUnindexed evalInstPredExplicit
  simp [hNonPoly]

/-- **§6 (`main.tex:247`)**: For a polymorphic class `S`, `s_addr->s_pred(args)` desugars
    to `∃ info, S_vtype(s_addr, info) ∗ S#s_pred(s_addr, info, args)`. -/
theorem evalInstPredUnindexed_poly {H : ClassHierarchy C F M P V} {S : C}
    (hPoly : IsPolymorphic H S) (pred : P) (addr : Addr) (args : List V) (h : SymHeap C F P V) :
    evalInstPredUnindexed H S pred addr args h ↔
      ∃ info : TypeInfo C,
        sep (chunkAssert (.vtype S addr info) 1)
            (evalInstPredExplicit S pred addr info args) h := by
  unfold evalInstPredUnindexed evalInstPredExplicit
  simp [hPoly]

/-- **§6 (`main.tex:235`)**: Distinct classes have distinct `std::type_info` indices,
    separating overridden versions of an instance predicate chunk. -/
theorem instPred_distinct_class_index (S : C) (pred : P) (addr : Addr)
    {D₁ D₂ : C} (hne : D₁ ≠ D₂) (args : List V) :
    (Chunk.instPred (F := F) S pred addr (typeid D₁) args) ≠
      .instPred S pred addr (typeid D₂) args := by
  intro hc
  exact hne (typeid_injective (Chunk.instPred.inj hc).2.2.2.1)

/-! ### §6 `thisType` Ghost Variable and Mandatory Overriding (`main.tex:239–243`) -/

/-- Method `m` is a virtual member function of class `S` (declared in `S` or inherited
    from some base class `B`, `main.tex:162`). -/
@[expose] def IsVirtualIn (H : ClassHierarchy C F M P V) (S : C) (m : M) : Prop :=
  ∃ B, DerivesFrom H S B ∧ m ∈ (H.decl B).virtualMethods

/-- Any class with a virtual member function is polymorphic (`main.tex:162`). -/
theorem isPolymorphic_of_isVirtualIn {H : ClassHierarchy C F M P V} {S : C} {m : M}
    (hV : IsVirtualIn H S m) : IsPolymorphic H S := by
  rcases hV with ⟨B, hSB, hm⟩
  refine ⟨B, hSB, ?_⟩
  intro hnil
  rw [hnil] at hm
  exact List.not_mem_nil hm

/-- **§5 (`main.tex:162`)**: Class `K` is a *final overrider* of member function `m` for
    dynamic object type `D` iff `D` derives from `K`, `K` defines `m`, and no class `X`
    strictly between `D` and `K` (`DerivesFrom H D X` and `StrictDerivesFrom H X K`)
    overrides `m`. -/
@[expose] def IsFinalOverrider (H : ClassHierarchy C F M P V) (D K : C) (m : M) : Prop :=
  DerivesFrom H D K ∧
  m ∈ (H.decl K).definedMethods ∧
  ∀ X, DerivesFrom H D X → StrictDerivesFrom H X K → m ∉ (H.decl X).definedMethods

/-- **§6 (`main.tex:243`, citing Barnett et al. 2004)**: VeriFast's mandatory overriding
    requirement: every derived class `D` defines (overrides) every virtual member function
    of all of its polymorphic direct base classes. -/
@[expose] def OverridesAllPolyBases (H : ClassHierarchy C F M P V) : Prop :=
  ∀ D b, b ∈ (H.decl D).bases → IsPolymorphic H b.base →
    ∀ m, IsVirtualIn H b.base m → m ∈ (H.decl D).definedMethods

/-- Value of the `thisType` ghost variable during verification of a non-static member
    function declared in `calleeClass`: equals `typeid calleeClass` (`main.tex:243`). -/
@[expose] def staticThisType (calleeClass : C) : TypeInfo C := typeid calleeClass

/-- Value of the `thisType` ghost variable during verification of a dynamically bound
    virtual call with `S_vtype(addr, info)`: equals `info` (`main.tex:243`). -/
@[expose] def dynamicThisType (info : TypeInfo C) : TypeInfo C := info

/-- Helper: if `D` strictly derives from `B` and `m` is virtual in `B`, then under
    `OverridesAllPolyBases H`, `D` defines `m`. -/
theorem definedMethods_of_strictDerivesFrom {H : ClassHierarchy C F M P V}
    (hOv : OverridesAllPolyBases H) {D B : C} (hStrict : StrictDerivesFrom H D B)
    {m : M} (hVirt : IsVirtualIn H B m) : m ∈ (H.decl D).definedMethods := by
  induction hStrict with
  | single h =>
    rcases h with ⟨b, hb, rfl⟩
    exact hOv D b hb (isPolymorphic_of_isVirtualIn hVirt) m hVirt
  | tail _ hXB ih =>
    rcases hVirt with ⟨A, hBA, hmA⟩
    exact ih ⟨A, derivesFrom_trans (derivesFrom_of_directBase hXB) hBA, hmA⟩

/-- **§6 Headline Theorem — Call-Site / Callee `thisType` Consistency (`main.tex:243`)**:
    In a well-founded hierarchy satisfying `OverridesAllPolyBases H`, whenever `D` strictly
    derives from `B` and `m` is a virtual method of `B`:
    1. `D` defines `m` and is a final overrider of `m` in `D`,
    2. `D` is the **unique** final overrider of `m` in `D` (`IsFinalOverrider H D K m → K = D`),
    3. Hence for any dispatched final overrider `K`, the callee's static `thisType` matches
       the call site's dynamic `thisType = typeid D` (`staticThisType K = dynamicThisType
       (typeid D)`). -/
theorem thisType_callSite_eq_callee_of_overridesAll {H : ClassHierarchy C F M P V}
    (hWF : WellFoundedHierarchy H) (hOv : OverridesAllPolyBases H)
    {D B : C} (hStrict : StrictDerivesFrom H D B)
    {m : M} (hVirt : IsVirtualIn H B m) :
    IsFinalOverrider H D D m ∧
    ∀ K, IsFinalOverrider H D K m →
      K = D ∧ staticThisType K = dynamicThisType (typeid D) := by
  have hDefD : m ∈ (H.decl D).definedMethods :=
    definedMethods_of_strictDerivesFrom hOv hStrict hVirt
  constructor
  · refine ⟨derivesFrom_refl H D, hDefD, ?_⟩
    intro X hDX hXD
    have hSelf : StrictDerivesFrom H D D := by
      rcases Relation.ReflTransGen.cases_head hDX with rfl | ⟨Y, hDY, hYX⟩
      · exact hXD
      · exact Relation.TransGen.trans
          (Relation.TransGen.head' hDY hYX) hXD
    exact absurd hSelf (not_strictDerivesFrom_self hWF D)
  · intro K ⟨hDK, _, hNoOverride⟩
    rcases Relation.ReflTransGen.cases_head hDK with rfl | ⟨Y, hDY, hYK⟩
    · exact ⟨rfl, rfl⟩
    · have hStrictDK : StrictDerivesFrom H D K := Relation.TransGen.head' hDY hYK
      exact absurd hDefD (hNoOverride D (derivesFrom_refl H D) hStrictDK)

/-- **§6 Sharpness Counterexample (`main.tex:243`)**:
    Without `OverridesAllPolyBases`, if `D` derives from `B` (`D ≠ B`) and neither `D` nor
    any strict intermediate class overrides `m` while `B` defines `m`, then `B` is the final
    overrider of `m` for dynamic type `D`, causing a strict mismatch between the callee's
    static `thisType` (`typeid B`) and the call site's dynamic `thisType` (`typeid D`). -/
theorem thisType_mismatch_without_override {H : ClassHierarchy C F M P V}
    {D B : C} (hne : D ≠ B) (hDB : DerivesFrom H D B) {m : M}
    (hDefB : m ∈ (H.decl B).definedMethods)
    (hNoMid : ∀ X, DerivesFrom H D X → StrictDerivesFrom H X B → m ∉ (H.decl X).definedMethods) :
    IsFinalOverrider H D B m ∧
    staticThisType B ≠ dynamicThisType (typeid D) := by
  refine ⟨⟨hDB, hDefB, hNoMid⟩, ?_⟩
  intro heq
  exact hne (typeid_injective heq).symm

/-- **§6 Resolution of Behavioural Subtyping (`main.tex:249–253`)**:
    When a virtual method contract is written with an instance predicate parameterized by
    `thisType`, the overriding method contract instantiated at `thisType = typeid B` passes
    VeriFast's 4-step `BehavSubtypingCheck` against the base contract without modifying the
    base method's specification. -/
theorem behavSubtyping_restored_with_instPred (A B : C) (valid : P) (addr : Addr)
    (args : List V) :
    let contractAt : TypeInfo C → MethodContract C F P V := fun info ↦
      ⟨evalInstPredExplicit A valid addr info args,
       evalInstPredExplicit A valid addr info args⟩
    BehavSubtypingCheck (contractAt (typeid B)) (contractAt (typeid B)) :=
  behavSubtyping_refl _

end InstancePreds

/-! ### §7 Documented Limitations (`main.tex:255–263`) -/

section Limitations

variable {C F M P V : Type*}

/-- Helper: `polyCoreFootprint` never produces any `new_block` chunk. -/
theorem polyCoreFootprint_apply_newBlock_zero (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S X : C) (addr addr' : Addr) :
    polyCoreFootprint H hWF fieldOffset initVal S addr (.newBlock X addr') = 0 := by
  induction S using hWF.induction generalizing addr with
  | h S ih =>
    rw [polyCoreFootprint_eq, Finsupp.add_apply, Finsupp.add_apply]
    have h1 : ((H.decl S).bases.map fun b ↦
        polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum
        (.newBlock X addr') = 0 := by
      rw [list_sum_apply_eq_zero_iff]
      intro h hh
      rcases List.mem_map.mp hh with ⟨b, hb, rfl⟩
      exact ih b.base (Or.inl ⟨b, hb, rfl⟩) (.fieldPtr addr b.offset)
    have h2 : (if (H.decl S).bases.isEmpty then (0 : SymHeap C F P V)
        else chunkHeap (.basesConstructed S addr) 1) (.newBlock X addr') = 0 := by
      split_ifs
      · simp
      · exact chunkHeap_apply_of_ne 1 (by intro hc; cases hc)
    have h3 : (((H.decl S).fields.map fun f ↦
        match f.fieldType with
        | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
        | .classType S' =>
          polyFullFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset f.name))).sum : SymHeap C F P V)
        (.newBlock X addr') = 0 := by
      rw [list_sum_apply_eq_zero_iff]
      intro h hh
      rcases List.mem_map.mp hh with ⟨f, hf, rfl⟩
      cases hft : f.fieldType with
      | primitive => exact chunkHeap_apply_of_ne 1 (by intro hc; cases hc)
      | classType S' =>
        rw [polyFullFootprint_apply,
          ih S' (Or.inr ⟨f, hf, hft⟩) (.fieldPtr addr (fieldOffset f.name)),
          selfVtypeChunk_apply_newBlock, zero_add]
    rw [h1, h2, zero_add, zero_add]
    exact h3

/-- Helper: `polyFullFootprint` never produces any `new_block` chunk. -/
theorem polyFullFootprint_apply_newBlock_zero (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S X : C) (addr addr' : Addr) :
    polyFullFootprint H hWF fieldOffset initVal S addr (.newBlock X addr') = 0 := by
  rw [polyFullFootprint_apply, polyCoreFootprint_apply_newBlock_zero,
    selfVtypeChunk_apply_newBlock, zero_add]

/-- Symbolic heap produced by heap-allocating an object of class `D` at `d_addr` via `new D`:
    the full polymorphic object footprint plus `new_block_D(d_addr)` (`main.tex:96, 263`). -/
@[expose] noncomputable def polyNewHeap (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (D : C) (d_addr : Addr) : SymHeap C F P V :=
  polyFullFootprint H hWF fieldOffset initVal D d_addr + chunkHeap (.newBlock D d_addr) 1

/-- Verification judgment for C++ `delete` on a pointer of static class type `S` at `addr`
    (`main.tex:110, 263`): verifies destructor of `S` and consumes `new_block_S(addr)`. -/
@[expose] def CanDeletePoly (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) (h h' : SymHeap C F P V) : Prop :=
  addr.isNonNull ∧
    ∃ h_mid,
      ConsumeRel (polyFullFootprint H hWF fieldOffset initVal S addr) h h_mid ∧
      ConsumeRel (chunkHeap (.newBlock S addr) 1) h_mid h'

/-- **§7 Headline Theorem — Deleting a Derived Heap Object via a Base Pointer Is Rejected
    (`main.tex:263`)**:
    When a derived object of class `D` (`D ≠ B`) is heap-allocated via `new D` (producing
    `new_block_D(d_addr)`), VeriFast rejects `delete` on a base pointer `(B *) d_addr`
    along any derivation path `p : DerivationPath H D B` — even when both `D` and `B` are
    polymorphic — because `delete` requires `new_block_B(p.subobjAddr d_addr)`, which has
    zero permission in the heap. -/
theorem delete_via_base_pointer_rejected (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    {D B : C} (hne : D ≠ B) (p : DerivationPath H D B) (d_addr : Addr)
    {h₀ : SymHeap C F P V} (hFresh : h₀ (.newBlock B (p.subobjAddr d_addr)) = 0) :
    ¬ ∃ h₂, CanDeletePoly H hWF fieldOffset initVal B (p.subobjAddr d_addr)
      (h₀ + polyNewHeap H hWF fieldOffset initVal D d_addr) h₂ := by
  rintro ⟨h₂, _, h_mid, hConsFoot, hConsNew⟩
  have hComp := consumeRel_comp hConsFoot hConsNew
  have hle := le_of_consumeRel hComp (.newBlock B (p.subobjAddr d_addr))
  have hChunkNe : (Chunk.newBlock (F := F) (P := P) (V := V) D d_addr) ≠
      .newBlock B (p.subobjAddr d_addr) := by
    intro hc
    exact hne (Chunk.newBlock.inj hc).1
  have hRhs : (h₀ + polyNewHeap H hWF fieldOffset initVal D d_addr)
      (.newBlock B (p.subobjAddr d_addr)) = 0 := by
    unfold polyNewHeap
    rw [Finsupp.add_apply, Finsupp.add_apply, hFresh,
      polyFullFootprint_apply_newBlock_zero, chunkHeap_apply_of_ne 1 hChunkNe]
    simp
  rw [hRhs, Finsupp.add_apply, chunkHeap_apply_self] at hle
  have h1 : (1 : ℚ≥0) ≤
      polyFullFootprint H hWF fieldOffset initVal B (p.subobjAddr d_addr)
        (.newBlock B (p.subobjAddr d_addr)) + 1 :=
    le_add_of_nonneg_left (zero_le (a := _))
  exact not_lt_of_ge (le_trans h1 hle) zero_lt_one

/-- **§7 Theorem — Multiple-Polymorphic-Base Virtual Destructor Obstruction (`main.tex:261`)**:
    If two distinct polymorphic base classes `B₁ ≠ B₂` have virtual destructor contracts
    requiring distinct instance-predicate chunks `B₁#pred₁(addr₁, typeid D, [])` and
    `B₂#pred₂(addr₂, typeid D, [])` (with postcondition `emp`), then a single-base
    overriding destructor contract indexing only `B₁`'s instance predicate satisfies
    `BehavSubtypingCheck` for `B₁` but **cannot** satisfy `BehavSubtypingCheck` for `B₂`. -/
theorem multi_poly_base_virtual_dtor_obstruction
    {B₁ B₂ D : C} (hne : B₁ ≠ B₂) (pred₁ pred₂ : P) (addr₁ addr₂ : Addr) :
    let dtorB1 : MethodContract C F P V :=
      ⟨evalInstPredExplicit B₁ pred₁ addr₁ (typeid D) [], emp⟩
    let dtorB2 : MethodContract C F P V :=
      ⟨evalInstPredExplicit B₂ pred₂ addr₂ (typeid D) [], emp⟩
    BehavSubtypingCheck dtorB1 dtorB1 ∧ ¬ BehavSubtypingCheck dtorB2 dtorB1 := by
  intro dtorB1 dtorB2
  refine ⟨behavSubtyping_refl dtorB1, ?_⟩
  intro hSub
  have hPre2 : dtorB2.pre (chunkHeap (.instPred B₂ pred₂ addr₂ (typeid D) []) 1) := rfl
  rcases hSub _ hPre2 with ⟨h_sub, h_frame, hEq, hPre1, _⟩
  change h_sub = chunkHeap (.instPred B₁ pred₁ addr₁ (typeid D) []) 1 at hPre1
  rw [hPre1] at hEq
  have hAt := congrArg
    (fun (h : SymHeap C F P V) ↦ h (.instPred B₁ pred₁ addr₁ (typeid D) [])) hEq
  have hChunkNe : (Chunk.instPred (F := F) (V := V) B₂ pred₂ addr₂ (typeid D) []) ≠
      .instPred B₁ pred₁ addr₁ (typeid D) [] := by
    intro hc
    exact hne (Chunk.instPred.inj hc).1.symm
  rw [chunkHeap_apply_of_ne 1 hChunkNe, Finsupp.add_apply, chunkHeap_apply_self] at hAt
  have hle : (1 : ℚ≥0) ≤ 0 := by
    calc (1 : ℚ≥0) ≤ 1 + h_frame (.instPred B₁ pred₁ addr₁ (typeid D) []) :=
          le_add_of_nonneg_right (zero_le (a := _))
    _ = 0 := hAt.symm
  exact not_lt_of_ge hle zero_lt_one

end Limitations

/-! ### Unconditional Non-Degenerate Polymorphic Diamond Witness -/

/-- Four-class C++ diamond (`A`, `B`, `C`, `D`) where `B` and `C` both derive from
    polymorphic `A`, and `D` derives from both `B` (offset `0`) and `C` (offset `8`),
    matching `main.tex:130, 180–186, 243`. -/
inductive DiamondClass where
  /-- Common polymorphic base class `A`. -/
  | A
  /-- First direct base class `B` of `D`, deriving from `A`. -/
  | B
  /-- Second direct base class `C` of `D`, deriving from `A`. -/
  | C
  /-- Most-derived diamond class `D` deriving from `B` and `C`. -/
  | D
  deriving DecidableEq, Repr

/-- Concrete polymorphic diamond hierarchy over `DiamondClass` with virtual method `"foo"`,
    overridden in every derived class, distinct base offsets (`0` and `8`), and primitive
    fields on each class. -/
@[expose] def diamondHierarchy : ClassHierarchy DiamondClass String String String ℤ where
  decl
    | .A =>
      { bases := []
        fields := [⟨"a_val", .primitive, some 1⟩]
        virtualMethods := ["foo"]
        definedMethods := ["foo"]
        instancePreds := ["valid"] }
    | .B =>
      { bases := [⟨.A, 0⟩]
        fields := [⟨"b_val", .primitive, some 2⟩]
        virtualMethods := []
        definedMethods := ["foo"]
        instancePreds := ["valid"] }
    | .C =>
      { bases := [⟨.A, 0⟩]
        fields := [⟨"c_val", .primitive, some 3⟩]
        virtualMethods := []
        definedMethods := ["foo"]
        instancePreds := ["valid"] }
    | .D =>
      { bases := [⟨.B, 0⟩, ⟨.C, 8⟩]
        fields := [⟨"d_val", .primitive, some 4⟩]
        virtualMethods := []
        definedMethods := ["foo"]
        instancePreds := ["valid"] }

private def diamondRank : DiamondClass → ℕ
  | .A => 0
  | .B => 1
  | .C => 1
  | .D => 2

/-- Well-foundedness of `diamondHierarchy`. -/
theorem diamondHierarchy_wf : WellFoundedHierarchy diamondHierarchy := by
  refine Subrelation.wf (r := InvImage (· < ·) diamondRank) ?_
    (InvImage.wf diamondRank Nat.lt_wfRel.wf)
  intro X Y hDep
  rcases hDep with ⟨b, hb, rfl⟩ | ⟨f, hf, hft⟩
  · cases Y <;> simp only [diamondHierarchy, List.mem_cons, List.not_mem_nil, or_false] at hb
    · subst hb; change diamondRank .A < diamondRank .B; decide
    · subst hb; change diamondRank .A < diamondRank .C; decide
    · rcases hb with rfl | rfl
      · change diamondRank .B < diamondRank .D; decide
      · change diamondRank .C < diamondRank .D; decide
  · cases Y <;> simp only [diamondHierarchy, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
      subst hf <;> cases hft

/-- Concrete `DiamondSpec` witnessing that `diamondHierarchy` is a genuine diamond. -/
@[expose] def diamondHierarchy_spec :
    DiamondSpec diamondHierarchy .D .B .C .A where
  bEdge := ⟨.B, 0⟩
  bEdge_mem := by simp [diamondHierarchy]
  bEdge_base := rfl
  cEdge := ⟨.C, 8⟩
  cEdge_mem := by simp [diamondHierarchy]
  cEdge_base := rfl
  offsets_ne := by decide
  baEdge := ⟨.A, 0⟩
  baEdge_mem := by simp [diamondHierarchy]
  baEdge_base := rfl
  caEdge := ⟨.A, 0⟩
  caEdge_mem := by simp [diamondHierarchy]
  caEdge_base := rfl

/-- **Joint Non-Vacuity Witness**: All standing hypotheses (`WellFoundedHierarchy`,
    `DistinctBaseOffsets`, `OverridesAllPolyBases`, `DiamondSpec`, `IsPolymorphic`) hold
    simultaneously on the concrete 4-class polymorphic diamond `diamondHierarchy`, and the
    headline theorems fire jointly on `Addr.root 1` (distinct `A`-subobjects, ambiguous
    implicit upcast, sibling-branch `vtype` absence after constructing `B`, balanced
    5-step constructor/destructor, `thisType` consistency, and `delete`-via-base
    rejection). -/
theorem diamond_polymorphic_hierarchy_witness :
    WellFoundedHierarchy diamondHierarchy ∧
    DistinctBaseOffsets diamondHierarchy ∧
    OverridesAllPolyBases diamondHierarchy ∧
    IsPolymorphic diamondHierarchy .D ∧
    ¬ UnambiguousUpcast diamondHierarchy .D .A ∧
    (∃ h_afterB,
      (polyLTS diamondHierarchy diamondHierarchy_wf (fun _ ↦ 0) (fun _ _ ↦ 0)).MTr 0
        (polyCtorBasesTrace .D [⟨.B, 0⟩] (.root 1)) h_afterB ∧
      ¬ VirtualCallGuard .B (.fieldPtr (.root 1) 0) h_afterB ∧
      ¬ VirtualCallGuard .D (.root 1) h_afterB) ∧
    (∀ K, IsFinalOverrider diamondHierarchy .D K "foo" →
      staticThisType K = dynamicThisType (typeid .D)) ∧
    ¬ ∃ h₂, CanDeletePoly diamondHierarchy diamondHierarchy_wf (fun _ ↦ 0) (fun _ _ ↦ 0)
      .A (diamondHierarchy_spec.pathViaB.subobjAddr (.root 1))
      (0 + polyNewHeap diamondHierarchy diamondHierarchy_wf (fun _ ↦ 0) (fun _ _ ↦ 0)
        .D (.root 1)) h₂ := by
  have hWF := diamondHierarchy_wf
  have hDist : DistinctBaseOffsets diamondHierarchy := by
    intro S
    cases S <;> simp [diamondHierarchy]
  have hOv : OverridesAllPolyBases diamondHierarchy := by
    intro cls b hb _ m hVirt
    have hm : m = "foo" := by
      rcases hVirt with ⟨X, _, hmX⟩
      cases X <;> simp only [diamondHierarchy, List.mem_cons, List.not_mem_nil, or_false] at hmX
      exact hmX
    subst hm
    cases cls <;> simp [diamondHierarchy] at hb ⊢
  have hDerDA : DerivesFrom diamondHierarchy .D .A :=
    (derivationPath_nonempty_iff_derivesFrom diamondHierarchy .D .A).mp
      ⟨diamondHierarchy_spec.pathViaB⟩
  have hStrictDA : StrictDerivesFrom diamondHierarchy .D .A :=
    Relation.TransGen.head ⟨⟨.B, 0⟩, by simp [diamondHierarchy], rfl⟩
      (Relation.TransGen.single ⟨⟨.A, 0⟩, by simp [diamondHierarchy], rfl⟩)
  have hVirtA : IsVirtualIn diamondHierarchy .A "foo" :=
    ⟨.A, derivesFrom_refl diamondHierarchy .A, by simp [diamondHierarchy]⟩
  have hPolyD : IsPolymorphic diamondHierarchy .D :=
    isPolymorphic_of_derivesFrom hDerDA (isPolymorphic_of_isVirtualIn hVirtA)
  refine ⟨hWF, hDist, hOv, hPolyD,
    diamond_implicit_upcast_ambiguous diamondHierarchy_spec, ?_, ?_, ?_⟩
  · have hMtr := polyCtorBasesTrace_mtr diamondHierarchy hWF (fun _ ↦ 0) (fun _ _ ↦ 0)
      .D (.root 1) [⟨.B, 0⟩]
      (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        simp [diamondHierarchy]) 0
    have hIso := poly_ctor_sibling_vtype_absent diamondHierarchy hWF (fun _ ↦ 0) (fun _ _ ↦ 0)
      .D (.root 1) [⟨.B, 0⟩] (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hMtr
    exact ⟨_, hMtr, (hIso.2.2 ⟨.B, 0⟩ (by simp [diamondHierarchy])).2, hIso.2.1⟩
  · intro K hFin
    exact ((thisType_callSite_eq_callee_of_overridesAll hWF hOv hStrictDA hVirtA).2 K hFin).2
  · exact delete_via_base_pointer_rejected diamondHierarchy hWF (fun _ ↦ 0) (fun _ _ ↦ 0)
      (by decide) diamondHierarchy_spec.pathViaB (.root 1) (h₀ := 0) rfl

end Papers.arxiv_2212_13754

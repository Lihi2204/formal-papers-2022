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

import Mathlib.Data.NNRat.Lemmas

/-!
# VeriFast C++ Virtual Methods, `vtype` Chunks, and Behavioural Subtyping (§5)

Formalization of Section 5 of Niels Mommen and Bart Jacobs,
*Verification of C++ Programs with VeriFast* (`arXiv:2212.13754`,
`main.tex` lines 161–226).

## Main definitions

* `polyDirectBases`, `vtypeBody`, `VtypeAction`, `vtypeLTS`, and `VirtualCallGuard`:
  `S_vtype(addr, info)` predicate unfolding, opacity when no polymorphic direct base exists,
  and positive-fraction virtual-call guard (`main.tex:164–173`).
* `polyCoreFootprint`, `polyFullFootprint`, `PolyAction`, `polyLTS`, `polyCtorTrace`, and
  `polyDtorTrace`: 5-step polymorphic constructor and destructor symbolic execution on
  `Cslib.LTS` (`main.tex:174–214`).
* `MethodContract`, `BehavSubtypingCheck`, `LocalCommand`, `FrameClosed`, `HoarePartial`,
  and `HoareTotal`: VeriFast's 4-step behavioural subtyping check and separation-logic
  contract refinement (`main.tex:216–226`).

## Main results

* `openVtype_opaque_rejected`, `open_close_vtype_roundtrip`, and `openVtype_along_path`:
  `vtype` opacity, exact open/close roundtrip, and transitive base `vtype` extraction along
  derivation paths (`main.tex:168–172`).
* `poly_ctor_sibling_vtype_absent`: immediate step-(1a) consumption of base `vtype` chunks
  guarantees zero `vtype` permission for already-constructed sibling branches and for `D`,
  rejecting undefined cross-branch virtual calls during construction (`main.tex:179–192`).
* `poly_ctor_body_enables_base_vcalls`: once all bases complete, step (2) produces
  `D_vtype(d_addr, typeid D)`, enabling virtual calls on `D` and its polymorphic bases with
  dynamic type `D` (`main.tex:184, 193`).
* `poly_dtor_derived_and_sibling_vtype_absent`: during base destruction, `D_vtype` and all
  sibling `vtype` chunks are absent while the currently destructing base holds its own
  `B_vtype` chunk (`main.tex:200–214`).
* `poly_ctor_dtor_balanced`: full 5-step polymorphic construction followed by 5-step
  destruction restores the exact starting heap (`main.tex:187–214`).
* `behavSubtyping_sound_partial`, `behavSubtyping_sound_total`, `behavSubtyping_refl`,
  `behavSubtyping_trans`, and `behavSubtyping_violation_extra_field`: soundness of the
  4-step behavioural subtyping check and failure when an overriding method strengthens its
  precondition with an extra field chunk (`main.tex:216–226`).
-/

public section

namespace Papers.arxiv_2212_13754

/-! ### §5.1 `vtype` Predicate Open/Close and Virtual Call Guard (`main.tex:164–173`) -/

section VtypeSection

variable {C F M P V : Type*}

/-- Direct base classes of `S` that are polymorphic (`main.tex:168`). -/
noncomputable def polyDirectBases (H : ClassHierarchy C F M P V) (S : C) :
    List (DirectBase C) :=
  (H.decl S).bases.filter fun b ↦
    @decide (IsPolymorphic H b.base) (Classical.propDecidable _)

/-- Membership characterization for `polyDirectBases`. -/
theorem mem_polyDirectBases_iff (H : ClassHierarchy C F M P V) (S : C) (b : DirectBase C) :
    b ∈ polyDirectBases H S ↔ b ∈ (H.decl S).bases ∧ IsPolymorphic H b.base := by
  unfold polyDirectBases
  simp only [List.mem_filter, decide_eq_true_eq]

/-- `polyDirectBases H S` is nonempty iff `S` has at least one polymorphic direct base. -/
theorem polyDirectBases_ne_nil_iff (H : ClassHierarchy C F M P V) (S : C) :
    polyDirectBases H S ≠ [] ↔ ∃ b ∈ (H.decl S).bases, IsPolymorphic H b.base := by
  constructor
  · intro hne
    rcases List.exists_mem_of_ne_nil (polyDirectBases H S) hne with ⟨b, hb⟩
    exact ⟨b, (mem_polyDirectBases_iff H S b).mp hb⟩
  · rintro ⟨b, hb, hpoly⟩
    intro hnil
    have hmem : b ∈ polyDirectBases H S := (mem_polyDirectBases_iff H S b).mpr ⟨hb, hpoly⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem

/-- Separating conjunction of `B_i_vtype(field_ptr(addr, S_B_i_offset), info)` over all
    polymorphic direct bases of `S`, defining the body of `S_vtype(addr, info)` when `S`
    has at least one polymorphic direct base (`main.tex:168–170`). -/
@[expose] noncomputable def vtypeBody (H : ClassHierarchy C F M P V) (S : C)
    (addr : Addr) (info : TypeInfo C) : SymHeap C F P V :=
  ((polyDirectBases H S).map fun b ↦
    chunkHeap (.vtype b.base (.fieldPtr addr b.offset) info) 1).sum

/-- VeriFast virtual-call guard (`main.tex:172`): calling a virtual member function on an
    object at `addr` with static class type `S` requires `addr.isNonNull` and some positive
    fraction of an `S_vtype(addr, _)` chunk in the symbolic heap. -/
@[expose] def VirtualCallGuard (S : C) (addr : Addr) (h : SymHeap C F P V) : Prop :=
  addr.isNonNull ∧ ∃ info : TypeInfo C, hasPositiveFrac h (.vtype S addr info)

/-- Ghost `open` / `close` actions for `S_vtype` predicates (`main.tex:168–172`). -/
inductive VtypeAction (C : Type*) where
  /-- Open `S_vtype(addr, info)` into polymorphic direct base `vtype` chunks. -/
  | openVtype (S : C) (addr : Addr) (info : TypeInfo C)
  /-- Close polymorphic direct base `vtype` chunks back into `S_vtype(addr, info)`. -/
  | closeVtype (S : C) (addr : Addr) (info : TypeInfo C)

/-- Single-step symbolic execution relation for opening and closing `vtype` chunks
    (`main.tex:168–170`). When `polyDirectBases H S = []`, `S_vtype` is opaque and neither
    open nor close applies. -/
@[expose] def VtypeStep (H : ClassHierarchy C F M P V)
    (h : SymHeap C F P V) (a : VtypeAction C) (h' : SymHeap C F P V) : Prop :=
  match a with
  | .openVtype S addr info =>
      polyDirectBases H S ≠ [] ∧
      ∃ h_mid, ConsumeRel (chunkHeap (.vtype S addr info) 1) h h_mid ∧
        h' = h_mid + vtypeBody H S addr info
  | .closeVtype S addr info =>
      polyDirectBases H S ≠ [] ∧
      ∃ h_mid, ConsumeRel (vtypeBody H S addr info) h h_mid ∧
        h' = h_mid + chunkHeap (.vtype S addr info) 1

/-- Canonical `Cslib.LTS` for `vtype` predicate opening and closing (`main.tex:168–172`). -/
@[expose] def vtypeLTS (H : ClassHierarchy C F M P V) :
    Cslib.LTS (SymHeap C F P V) (VtypeAction C) where
  Tr := VtypeStep H

/-- **§5.1 (`main.tex:168`)**: When class `S` has no polymorphic direct bases, `S_vtype` is
    opaque and cannot be opened. -/
theorem openVtype_opaque_rejected (H : ClassHierarchy C F M P V) (S : C)
    (hOpaque : polyDirectBases H S = []) (addr : Addr) (info : TypeInfo C)
    (h : SymHeap C F P V) :
    ¬ ∃ h', (vtypeLTS H).Tr h (.openVtype S addr info) h' := by
  rintro ⟨h', hne, _⟩
  exact hne hOpaque

/-- **§5.1 (`main.tex:170`)**: When `S` has at least one polymorphic direct base, opening
    `S_vtype(addr, info)` retrieves all polymorphic direct base `vtype` chunks, and closing
    restores the exact original symbolic heap. -/
theorem open_close_vtype_roundtrip (H : ClassHierarchy C F M P V) (S : C)
    (hPolyBases : polyDirectBases H S ≠ []) (addr : Addr) (info : TypeInfo C)
    (h₀ : SymHeap C F P V) :
    (vtypeLTS H).MTr (h₀ + chunkHeap (.vtype S addr info) 1)
      [.openVtype S addr info, .closeVtype S addr info]
      (h₀ + chunkHeap (.vtype S addr info) 1) := by
  refine Cslib.LTS.MTr.stepL ⟨hPolyBases, h₀, consumeRel_add_right h₀ _, rfl⟩ ?_
  exact Cslib.LTS.MTr.single _ ⟨hPolyBases, h₀, consumeRel_add_right h₀ _, rfl⟩

/-- Helper: if `x` appears in list `ls` of heaps, then `ls.sum` splits as `x + frame`. -/
private theorem list_sum_split_of_mem {α : Type*} [AddCommMonoid α] {x : α} {ls : List α}
    (hx : x ∈ ls) : ∃ rest : α, ls.sum = x + rest := by
  induction ls with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨ys.sum, List.sum_cons⟩
    · rcases ih hmem with ⟨rest, hsum⟩
      refine ⟨y + rest, ?_⟩
      rw [List.sum_cons, hsum, add_left_comm]

/-- **§5.1 (`main.tex:170–172`)**: Opening `D_vtype(d_addr, info)` repeatedly along any
    derivation path `p : DerivationPath H D B` to a polymorphic base `B` produces a heap
    containing a full `B_vtype(p.subobjAddr d_addr, info)` chunk (with the same runtime
    `info`), thereby satisfying `VirtualCallGuard B (p.subobjAddr d_addr)` whenever
    `d_addr.isNonNull`. -/
theorem openVtype_along_path {H : ClassHierarchy C F M P V} {D B : C}
    (p : DerivationPath H D B) (hPolyB : IsPolymorphic H B)
    (d_addr : Addr) (info : TypeInfo C) (h₀ : SymHeap C F P V) :
    ∃ (trace : List (VtypeAction C)) (h_rem : SymHeap C F P V),
      (vtypeLTS H).MTr (h₀ + chunkHeap (.vtype D d_addr info) 1) trace
        (h_rem + chunkHeap (.vtype B (p.subobjAddr d_addr) info) 1) := by
  induction p generalizing d_addr h₀ with
  | refl S =>
    exact ⟨[], h₀, Cslib.LTS.MTr.refl⟩
  | @step X Y Z b hb hY rest ih =>
    have hDerYZ : DerivesFrom H Y Z :=
      (derivationPath_nonempty_iff_derivesFrom H Y Z).mp ⟨rest⟩
    have hPolyY : IsPolymorphic H Y := isPolymorphic_of_derivesFrom hDerYZ hPolyB
    have hbPoly : b ∈ polyDirectBases H X :=
      (mem_polyDirectBases_iff H X b).mpr ⟨hb, hY.symm ▸ hPolyY⟩
    have hNonEmpty : polyDirectBases H X ≠ [] := by
      intro hnil
      rw [hnil] at hbPoly
      exact List.not_mem_nil hbPoly
    have hOpenStep : (vtypeLTS H).Tr (h₀ + chunkHeap (.vtype X d_addr info) 1)
        (.openVtype X d_addr info) (h₀ + vtypeBody H X d_addr info) :=
      ⟨hNonEmpty, h₀, consumeRel_add_right h₀ _, rfl⟩
    have hMemBody : chunkHeap (F := F) (P := P) (V := V)
        (.vtype b.base (.fieldPtr d_addr b.offset) info) 1 ∈
        ((polyDirectBases H X).map fun b' ↦
          chunkHeap (.vtype b'.base (.fieldPtr d_addr b'.offset) info) 1) :=
      List.mem_map.mpr ⟨b, hbPoly, rfl⟩
    rcases list_sum_split_of_mem hMemBody with ⟨restBody, hBodyEq⟩
    have hSplit : h₀ + vtypeBody H X d_addr info =
        (h₀ + restBody) + chunkHeap (.vtype Y (.fieldPtr d_addr b.offset) info) 1 := by
      unfold vtypeBody
      rw [hBodyEq, hY, add_comm (chunkHeap _ 1) restBody, add_assoc]
    rcases ih hPolyB (.fieldPtr d_addr b.offset) (h₀ + restBody) with ⟨tr, h_rem, hMtr⟩
    refine ⟨.openVtype X d_addr info :: tr, h_rem, ?_⟩
    rw [hSplit] at hOpenStep
    exact Cslib.LTS.MTr.stepL hOpenStep hMtr

/-- Corollary (`main.tex:172`): opening `D_vtype(d_addr, info)` along a path to a
    polymorphic base `B` enables a virtual call on `B` at `p.subobjAddr d_addr` when
    `d_addr.isNonNull`. -/
theorem virtualCallGuard_of_openVtype_along_path {H : ClassHierarchy C F M P V} {D B : C}
    (p : DerivationPath H D B) (hPolyB : IsPolymorphic H B)
    {d_addr : Addr} (hnn : d_addr.isNonNull) (info : TypeInfo C) (h₀ : SymHeap C F P V) :
    ∃ (trace : List (VtypeAction C)) (h_out : SymHeap C F P V),
      (vtypeLTS H).MTr (h₀ + chunkHeap (.vtype D d_addr info) 1) trace h_out ∧
      VirtualCallGuard B (p.subobjAddr d_addr) h_out ∧
      1 ≤ h_out (.vtype B (p.subobjAddr d_addr) info) := by
  rcases openVtype_along_path p hPolyB d_addr info h₀ with ⟨tr, h_rem, hMtr⟩
  refine ⟨tr, h_rem + chunkHeap (.vtype B (p.subobjAddr d_addr) info) 1, hMtr, ?_, ?_⟩
  · refine ⟨(p.subobjAddr_isNonNull d_addr).mpr hnn, info, ?_⟩
    change 0 < (h_rem + chunkHeap (.vtype B (p.subobjAddr d_addr) info) 1 : SymHeap C F P V)
      (.vtype B (p.subobjAddr d_addr) info)
    rw [Finsupp.add_apply, chunkHeap_apply_self]
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (zero_le (a := _)))
  · rw [Finsupp.add_apply, chunkHeap_apply_self]
    exact le_add_of_nonneg_left (zero_le (a := _))

end VtypeSection

/-! ### §5.2 Polymorphic Construction, Destruction, and Sibling-Branch Isolation
(`main.tex:174–214`) -/

section PolymorphicLifecycle

variable {C F M P V : Type*}

/-- Optional root `vtype` chunk `S_vtype(addr, typeid S)` for polymorphic `S`, or `0` for
    non-polymorphic `S` (`main.tex:193, 205`). -/
@[expose] noncomputable def selfVtypeChunk (H : ClassHierarchy C F M P V) (S : C)
    (addr : Addr) : SymHeap C F P V :=
  if @decide (IsPolymorphic H S) (Classical.propDecidable _) then
    chunkHeap (.vtype S addr (typeid S)) 1
  else 0

theorem selfVtypeChunk_of_poly {H : ClassHierarchy C F M P V} {S : C}
    (hPoly : IsPolymorphic H S) (addr : Addr) :
    selfVtypeChunk H S addr = chunkHeap (.vtype S addr (typeid S)) 1 := by
  unfold selfVtypeChunk
  simp [hPoly]

theorem selfVtypeChunk_of_not_poly {H : ClassHierarchy C F M P V} {S : C}
    (hNot : ¬ IsPolymorphic H S) (addr : Addr) :
    selfVtypeChunk H S addr = 0 := by
  unfold selfVtypeChunk
  simp [hNot]

/-- `selfVtypeChunk` holds zero permission for any `new_block` chunk. -/
theorem selfVtypeChunk_apply_newBlock (H : ClassHierarchy C F M P V) (S X : C)
    (addr addr' : Addr) :
    selfVtypeChunk H S addr (.newBlock X addr') = 0 := by
  unfold selfVtypeChunk
  split_ifs
  · exact chunkHeap_apply_of_ne 1 (by intro hc; cases hc)
  · simp

/-- Non-root-`vtype` footprint left behind by constructing class `S` at `addr` after step
    (1a) consumes every direct base's `vtype` chunk (`main.tex:187–198`):
    contains each direct base's `polyCoreFootprint`, `S_bases_constructed(addr)` if
    `HasBases H S`, primitive field chunks at `addr`, and full polymorphic footprints of
    class-typed member fields. -/
noncomputable def polyCoreFootprint (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V) :
    C → Addr → SymHeap C F P V :=
  hWF.fix fun S rec addr ↦
    let basesHeap : SymHeap C F P V :=
      ((H.decl S).bases.attach.map fun ⟨b, hb⟩ ↦
        rec b.base (Or.inl ⟨b, hb, rfl⟩) (.fieldPtr addr b.offset)).sum
    let bcHeap : SymHeap C F P V :=
      if (H.decl S).bases.isEmpty then 0 else chunkHeap (.basesConstructed S addr) 1
    let fieldsHeap : SymHeap C F P V :=
      ((H.decl S).fields.attach.map fun ⟨f, hf⟩ ↦
        match hft : f.fieldType with
        | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
        | .classType S' =>
          rec S' (Or.inr ⟨f, hf, hft⟩) (.fieldPtr addr (fieldOffset f.name)) +
            selfVtypeChunk H S' (.fieldPtr addr (fieldOffset f.name))).sum
    basesHeap + bcHeap + fieldsHeap

/-- Full polymorphic object footprint produced by the 5-step constructor of `S` at `addr`
    (`main.tex:187–198`): `polyCoreFootprint` plus `S_vtype(addr, typeid S)` if `S` is
    polymorphic. -/
@[expose] noncomputable def polyFullFootprint (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) : SymHeap C F P V :=
  polyCoreFootprint H hWF fieldOffset initVal S addr + selfVtypeChunk H S addr

/-- Pointwise decomposition of `polyFullFootprint` into core footprint plus root `vtype`. -/
theorem polyFullFootprint_apply (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) (c : Chunk C F P V) :
    polyFullFootprint H hWF fieldOffset initVal S addr c =
      polyCoreFootprint H hWF fieldOffset initVal S addr c + selfVtypeChunk H S addr c :=
  Finsupp.add_apply _ _ c

/-- Unfolding equation for `polyCoreFootprint`. -/
theorem polyCoreFootprint_eq (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) :
    polyCoreFootprint H hWF fieldOffset initVal S addr =
      ((H.decl S).bases.map fun b ↦
        polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum +
      (if (H.decl S).bases.isEmpty then 0 else chunkHeap (.basesConstructed S addr) 1) +
      ((H.decl S).fields.map fun f ↦
        match f.fieldType with
        | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
        | .classType S' =>
          polyFullFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset f.name))).sum := by
  conv_lhs => unfold polyCoreFootprint
  rw [WellFounded.fix_eq (hwf := hWF)]
  dsimp only
  congr 1
  · congr 1
    congr 1
    change List.map (fun x : {b // b ∈ (H.decl S).bases} ↦
        polyCoreFootprint H hWF fieldOffset initVal x.1.base (.fieldPtr addr x.1.offset))
        (H.decl S).bases.attach = _
    rw [List.map_attach_eq_pmap]
    dsimp only
    exact List.pmap_eq_map _
  · congr 1
    trans List.map (fun x : {f // f ∈ (H.decl S).fields} ↦
        match x.1.fieldType with
        | .primitive => chunkHeap (.field S x.1.name addr (initVal S x.1.name)) 1
        | .classType S' =>
          polyFullFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset x.1.name))) (H.decl S).fields.attach
    · apply List.map_congr_left
      rintro ⟨f, hf⟩ _
      cases f.fieldType <;> rfl
    · rw [List.map_attach_eq_pmap]
      dsimp only
      exact List.pmap_eq_map _

/-- Every chunk in `polyCoreFootprint` resides inside the subobject tree rooted at `addr`. -/
theorem polyCoreFootprint_localized (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) :
    HeapLocalizedAt addr (polyCoreFootprint H hWF fieldOffset initVal S addr) := by
  induction S using hWF.induction generalizing addr with
  | h S ih =>
    rw [polyCoreFootprint_eq]
    refine heapLocalizedAt_add (heapLocalizedAt_add ?_ ?_) ?_
    · apply heapLocalizedAt_list_sum
      intro h hh
      rcases List.mem_map.mp hh with ⟨b, hb, rfl⟩
      exact heapLocalizedAt_mono (.step b.offset (.refl addr))
        (ih b.base (Or.inl ⟨b, hb, rfl⟩) (.fieldPtr addr b.offset))
    · split_ifs
      · exact heapLocalizedAt_zero addr
      · exact heapLocalizedAt_chunkHeap 1 (.refl addr)
    · apply heapLocalizedAt_list_sum
      intro h hh
      rcases List.mem_map.mp hh with ⟨f, hf, rfl⟩
      cases hft : f.fieldType with
      | primitive => exact heapLocalizedAt_chunkHeap 1 (.refl addr)
      | classType S' =>
        refine heapLocalizedAt_mono (.step (fieldOffset f.name) (.refl addr)) ?_
        unfold polyFullFootprint
        refine heapLocalizedAt_add (ih S' (Or.inr ⟨f, hf, hft⟩) _) ?_
        unfold selfVtypeChunk
        split_ifs
        · exact heapLocalizedAt_chunkHeap 1 (.refl _)
        · exact heapLocalizedAt_zero _

/-- Every chunk in `polyFullFootprint` resides inside the subobject tree rooted at `addr`. -/
theorem polyFullFootprint_localized (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) :
    HeapLocalizedAt addr (polyFullFootprint H hWF fieldOffset initVal S addr) := by
  unfold polyFullFootprint
  refine heapLocalizedAt_add (polyCoreFootprint_localized H hWF fieldOffset initVal S addr) ?_
  unfold selfVtypeChunk
  split_ifs
  · exact heapLocalizedAt_chunkHeap 1 (.refl addr)
  · exact heapLocalizedAt_zero addr

/-- Key structural invariant (`main.tex:186–198`): `polyCoreFootprint` holds **zero**
    permission for any `vtype` chunk at its root address `addr`. -/
theorem polyCoreFootprint_apply_vtype_root_zero (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S X : C) (addr : Addr) (info : TypeInfo C) :
    polyCoreFootprint H hWF fieldOffset initVal S addr (.vtype X addr info) = 0 := by
  rw [polyCoreFootprint_eq, Finsupp.add_apply, Finsupp.add_apply]
  have h1 : ((H.decl S).bases.map fun b ↦
      polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum
      (.vtype X addr info) = 0 := by
    rw [list_sum_apply_eq_zero_iff]
    intro h hh
    rcases List.mem_map.mp hh with ⟨b, _, rfl⟩
    exact heapLocalizedAt_apply_eq_zero
      (polyCoreFootprint_localized H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
      (Addr.not_isSubobjectOf_fieldPtr_self addr b.offset)
  have h2 : (if (H.decl S).bases.isEmpty then (0 : SymHeap C F P V)
      else chunkHeap (.basesConstructed S addr) 1) (.vtype X addr info) = 0 := by
    split_ifs
    · simp
    · exact chunkHeap_apply_of_ne 1 (by intro hc; cases hc)
  have h3 : (((H.decl S).fields.map fun f ↦
      match f.fieldType with
      | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
      | .classType S' =>
        polyFullFootprint H hWF fieldOffset initVal S'
          (.fieldPtr addr (fieldOffset f.name))).sum : SymHeap C F P V)
      (.vtype X addr info) = 0 := by
    rw [list_sum_apply_eq_zero_iff]
    intro h hh
    rcases List.mem_map.mp hh with ⟨f, _, rfl⟩
    cases f.fieldType with
    | primitive => exact chunkHeap_apply_of_ne 1 (by intro hc; cases hc)
    | classType S' =>
      exact heapLocalizedAt_apply_eq_zero
        (polyFullFootprint_localized H hWF fieldOffset initVal S'
          (.fieldPtr addr (fieldOffset f.name)))
        (Addr.not_isSubobjectOf_fieldPtr_self addr (fieldOffset f.name))
  rw [h1, h2, h3]
  simp

/-- Single-step symbolic execution actions for the 5-step polymorphic constructor and 5-step
    polymorphic destructor (`main.tex:187–214`). -/
inductive PolyAction (C F : Type*) where
  /-- Constructor step 1: verify direct base constructor for `b` (`main.tex:188`). -/
  | ctorBase (D : C) (b : DirectBase C) (addr : Addr)
  /-- Constructor step 1a: consume `b.base`'s `vtype` chunk if polymorphic (`main.tex:191`). -/
  | consumeBaseVtype (D : C) (b : DirectBase C) (addr : Addr)
  /-- Constructor step 2: produce `D_vtype(addr, typeid D)` if polymorphic (`main.tex:193`). -/
  | produceSelfVtype (D : C) (addr : Addr)
  /-- Constructor step 3: produce `D_bases_constructed(addr)` if `HasBases H D` (`main.tex:195`). -/
  | produceBasesConstructed (D : C) (addr : Addr)
  /-- Constructor step 4: initialize fields of `D` in declaration order (`main.tex:196`). -/
  | initFields (D : C) (addr : Addr)
  /-- Destructor step 2: destruct fields of `D` in reverse declaration order (`main.tex:203`). -/
  | destructFields (D : C) (addr : Addr)
  /-- Destructor step 3: consume `D_vtype(addr, typeid D)` if polymorphic (`main.tex:205`). -/
  | consumeSelfVtype (D : C) (addr : Addr)
  /-- Destructor step 4: consume `D_bases_constructed(addr)` if `HasBases H D` (`main.tex:207`). -/
  | consumeBasesConstructed (D : C) (addr : Addr)
  /-- Destructor step 5a: produce `b.base`'s `vtype` chunk before base dtor (`main.tex:211`). -/
  | produceBaseVtype (D : C) (b : DirectBase C) (addr : Addr)
  /-- Destructor step 5: verify direct base destructor for `b` (`main.tex:208`). -/
  | dtorBase (D : C) (b : DirectBase C) (addr : Addr)

/-- Single-step symbolic execution relation for the 5-step polymorphic constructor and
    5-step polymorphic destructor (`main.tex:187–214`). -/
@[expose] def PolyStep (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V)
    (h : SymHeap C F P V) (a : PolyAction C F) (h' : SymHeap C F P V) : Prop :=
  match a with
  | .ctorBase D b addr =>
      b ∈ (H.decl D).bases ∧
      h' = h + polyFullFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)
  | .consumeBaseVtype D b addr =>
      b ∈ (H.decl D).bases ∧
      ConsumeRel (selfVtypeChunk H b.base (.fieldPtr addr b.offset)) h h'
  | .produceSelfVtype D addr =>
      h' = h + selfVtypeChunk H D addr
  | .produceBasesConstructed D addr =>
      h' = h + (if (H.decl D).bases.isEmpty then 0 else chunkHeap (.basesConstructed D addr) 1)
  | .initFields D addr =>
      h' = h + ((H.decl D).fields.map fun f ↦
        match f.fieldType with
        | .primitive => chunkHeap (.field D f.name addr (initVal D f.name)) 1
        | .classType S' =>
          polyFullFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset f.name))).sum
  | .destructFields D addr =>
      ConsumeRel ((H.decl D).fields.reverse.map fun f ↦
        match f.fieldType with
        | .primitive => chunkHeap (.field D f.name addr (initVal D f.name)) 1
        | .classType S' =>
          polyFullFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset f.name))).sum h h'
  | .consumeSelfVtype D addr =>
      ConsumeRel (selfVtypeChunk H D addr) h h'
  | .consumeBasesConstructed D addr =>
      ConsumeRel (if (H.decl D).bases.isEmpty then 0 else chunkHeap (.basesConstructed D addr) 1)
        h h'
  | .produceBaseVtype D b addr =>
      b ∈ (H.decl D).bases ∧
      h' = h + selfVtypeChunk H b.base (.fieldPtr addr b.offset)
  | .dtorBase D b addr =>
      b ∈ (H.decl D).bases ∧
      ConsumeRel (polyFullFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
        h h'

/-- Canonical `Cslib.LTS` for §5.2 polymorphic construction and destruction (`main.tex:187–214`). -/
@[expose] def polyLTS (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V) :
    Cslib.LTS (SymHeap C F P V) (PolyAction C F) where
  Tr := PolyStep H hWF fieldOffset initVal

/-- Trace of step (1) + step (1a) for a list `bs` of direct bases in derivation order
    (`main.tex:188–192`). -/
@[expose] def polyCtorBasesTrace (D : C) (bs : List (DirectBase C)) (addr : Addr) :
    List (PolyAction C F) :=
  bs.flatMap fun b ↦ [.ctorBase D b addr, .consumeBaseVtype D b addr]

/-- Complete trace of the 5-step polymorphic constructor (empty body, `main.tex:187–198`). -/
@[expose] def polyCtorTrace (H : ClassHierarchy C F M P V) (D : C) (addr : Addr) :
    List (PolyAction C F) :=
  polyCtorBasesTrace D (H.decl D).bases addr ++
    [.produceSelfVtype D addr, .produceBasesConstructed D addr, .initFields D addr]

/-- Trace of step (5a) + step (5) for a list `bs` of direct bases in reverse derivation
    order (`main.tex:208–212`). -/
@[expose] def polyDtorBasesTrace (D : C) (bs : List (DirectBase C)) (addr : Addr) :
    List (PolyAction C F) :=
  bs.reverse.flatMap fun b ↦ [.produceBaseVtype D b addr, .dtorBase D b addr]

/-- Complete trace of the 5-step polymorphic destructor (empty body, `main.tex:201–214`). -/
@[expose] def polyDtorTrace (H : ClassHierarchy C F M P V) (D : C) (addr : Addr) :
    List (PolyAction C F) :=
  [.destructFields D addr, .consumeSelfVtype D addr, .consumeBasesConstructed D addr] ++
    polyDtorBasesTrace D (H.decl D).bases addr

/-- Exact net effect of executing `polyCtorBasesTrace` (step 1 + step 1a) on a list `bs`
    of direct bases: leaves precisely the sum of `polyCoreFootprint`s (all base `vtype`
    chunks consumed). -/
theorem polyCtorBasesTrace_mtr (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V) (D : C) (addr : Addr)
    (bs : List (DirectBase C)) (hbs : ∀ b ∈ bs, b ∈ (H.decl D).bases) (h₀ : SymHeap C F P V) :
    (polyLTS H hWF fieldOffset initVal).MTr h₀ (polyCtorBasesTrace D bs addr)
      (h₀ + (bs.map fun b ↦
        polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum) := by
  induction bs generalizing h₀ with
  | nil => simp [polyCtorBasesTrace]
  | cons b rest ih =>
    have hb : b ∈ (H.decl D).bases := hbs b (List.mem_cons_self ..)
    have hrest : ∀ b' ∈ rest, b' ∈ (H.decl D).bases :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hStep1 : (polyLTS H hWF fieldOffset initVal).Tr h₀ (.ctorBase D b addr)
        (h₀ + polyFullFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)) :=
      ⟨hb, rfl⟩
    have hStep1a : (polyLTS H hWF fieldOffset initVal).Tr
        (h₀ + polyFullFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
        (.consumeBaseVtype D b addr)
        (h₀ + polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)) := by
      refine ⟨hb, ?_⟩
      change h₀ + (polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset) +
        selfVtypeChunk H b.base (.fieldPtr addr b.offset)) = _
      rw [add_assoc]
    have hTail := ih hrest
      (h₀ + polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
    simpa [polyCtorBasesTrace, List.flatMap_cons, List.map_cons, List.sum_cons, add_assoc] using
      Cslib.LTS.MTr.stepL hStep1 (Cslib.LTS.MTr.stepL hStep1a hTail)

/-- Determinism of `polyCtorBasesTrace`: any heap reached by `polyCtorBasesTrace D bs addr`
    equals `h₀` plus the sum of `polyCoreFootprint`s of `bs`. -/
theorem polyCtorBasesTrace_det (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V) (D : C) (addr : Addr)
    (bs : List (DirectBase C)) {h₀ h₁ : SymHeap C F P V}
    (hTrace : (polyLTS H hWF fieldOffset initVal).MTr h₀ (polyCtorBasesTrace D bs addr) h₁) :
    h₁ = h₀ + (bs.map fun b ↦
      polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum := by
  induction bs generalizing h₀ with
  | nil =>
    simpa [polyCtorBasesTrace] using (Cslib.LTS.MTr.nil_eq _ hTrace).symm
  | cons b rest ih =>
    simp only [polyCtorBasesTrace, List.flatMap_cons, List.cons_append, List.nil_append] at hTrace
    rcases (Cslib.LTS.MTr.cons_iff).mp hTrace with ⟨h_after1, ⟨_, rfl⟩, hTrace1⟩
    rcases (Cslib.LTS.MTr.cons_iff).mp hTrace1 with ⟨h_after1a, ⟨_, hCons⟩, hTrace2⟩
    have hEq1a : h_after1a = h₀ + polyCoreFootprint H hWF fieldOffset initVal b.base
        (.fieldPtr addr b.offset) := by
      apply consumeRel_unique hCons
      change h₀ + (polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset) +
        selfVtypeChunk H b.base (.fieldPtr addr b.offset)) = _
      rw [add_assoc]
    rw [hEq1a] at hTrace2
    have hTail := ih hTrace2
    simpa [List.map_cons, List.sum_cons, add_assoc] using hTail

/-- Exact net effect of executing `polyDtorBasesTrace` (step 5a + step 5) on a list `bs`
    of direct bases in reverse derivation order. -/
theorem polyDtorBasesTrace_mtr (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V) (D : C) (addr : Addr)
    (bs : List (DirectBase C)) (hbs : ∀ b ∈ bs, b ∈ (H.decl D).bases) (h₀ : SymHeap C F P V) :
    (polyLTS H hWF fieldOffset initVal).MTr
      (h₀ + (bs.map fun b ↦
        polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum)
      (polyDtorBasesTrace D bs addr) h₀ := by
  induction bs generalizing h₀ with
  | nil => simp [polyDtorBasesTrace]
  | cons b rest ih =>
    have hb : b ∈ (H.decl D).bases := hbs b (List.mem_cons_self ..)
    have hrest : ∀ b' ∈ rest, b' ∈ (H.decl D).bases :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hMid := ih hrest
      (h₀ + polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
    rw [add_assoc] at hMid
    have hStep5a : (polyLTS H hWF fieldOffset initVal).Tr
        (h₀ + polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
        (.produceBaseVtype D b addr)
        (h₀ + polyFullFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)) := by
      refine ⟨hb, ?_⟩
      unfold polyFullFootprint
      rw [add_assoc]
    have hStep5 : (polyLTS H hWF fieldOffset initVal).Tr
        (h₀ + polyFullFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
        (.dtorBase D b addr) h₀ :=
      ⟨hb, consumeRel_add_right h₀ _⟩
    have hPair : (polyLTS H hWF fieldOffset initVal).MTr
        (h₀ + polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
        [.produceBaseVtype D b addr, .dtorBase D b addr] h₀ :=
      Cslib.LTS.MTr.stepL hStep5a (Cslib.LTS.MTr.single _ hStep5)
    simpa [polyDtorBasesTrace, List.reverse_cons, List.flatMap_append, List.map_cons,
      List.sum_cons] using Cslib.LTS.MTr.comp _ hMid hPair

/-- **§5.2 Headline Theorem — Sibling-Branch Virtual Call Isolation During Construction
    (`main.tex:179, 184–192`)**:
    After constructing any prefix `bs` of direct bases of `D` (with step (1a) consuming
    each polymorphic base's `vtype` chunk immediately after its constructor finishes),
    starting from a fresh frame `h₀` holding no `vtype` chunks at `d_addr` or at any
    direct-base subobject address `fieldPtr d_addr b.offset`, the resulting intermediate
    heap `h_mid` has **zero** permission for:
    1. `D_vtype(d_addr, _)` (disallowing virtual calls on `D`), and
    2. `B_vtype(fieldPtr d_addr b.offset, _)` for **every** direct base `b` of `D`
       (including every already-constructed sibling `b ∈ bs`!), statically rejecting
       undefined virtual calls into sibling inheritance branches while later bases
       construct. -/
theorem poly_ctor_sibling_vtype_absent (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (D : C) (d_addr : Addr) (bs : List (DirectBase C))
    {h₀ h_mid : SymHeap C F P V}
    (hFreshD : ∀ X info, h₀ (.vtype X d_addr info) = 0)
    (hFreshB : ∀ b ∈ (H.decl D).bases, ∀ X info,
      h₀ (.vtype X (.fieldPtr d_addr b.offset) info) = 0)
    (hTrace : (polyLTS H hWF fieldOffset initVal).MTr h₀ (polyCtorBasesTrace D bs d_addr) h_mid) :
    (∀ X info, h_mid (.vtype X d_addr info) = 0) ∧
    ¬ VirtualCallGuard D d_addr h_mid ∧
    (∀ b ∈ (H.decl D).bases,
      (∀ X info, h_mid (.vtype X (.fieldPtr d_addr b.offset) info) = 0) ∧
      ¬ VirtualCallGuard b.base (.fieldPtr d_addr b.offset) h_mid) := by
  have hEq := polyCtorBasesTrace_det H hWF fieldOffset initVal D d_addr bs hTrace
  have hZeroD : ∀ X info, h_mid (.vtype X d_addr info) = 0 := by
    intro X info
    rw [hEq, Finsupp.add_apply, hFreshD X info, zero_add, list_sum_apply_eq_zero_iff]
    intro h hh
    rcases List.mem_map.mp hh with ⟨b', _, rfl⟩
    exact heapLocalizedAt_apply_eq_zero
      (polyCoreFootprint_localized H hWF fieldOffset initVal b'.base (.fieldPtr d_addr b'.offset))
      (Addr.not_isSubobjectOf_fieldPtr_self d_addr b'.offset)
  have hNoCallD : ¬ VirtualCallGuard D d_addr h_mid := by
    rintro ⟨_, info, hpos⟩
    change 0 < h_mid (.vtype D d_addr info) at hpos
    rw [hZeroD D info] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hZeroD, hNoCallD, ?_⟩
  intro b hb
  have hZeroB : ∀ X info, h_mid (.vtype X (.fieldPtr d_addr b.offset) info) = 0 := by
    intro X info
    rw [hEq, Finsupp.add_apply, hFreshB b hb X info, zero_add, list_sum_apply_eq_zero_iff]
    intro h hh
    rcases List.mem_map.mp hh with ⟨b', _, rfl⟩
    by_cases hOff : b'.offset = b.offset
    · rw [hOff]
      exact polyCoreFootprint_apply_vtype_root_zero H hWF fieldOffset initVal
        b'.base X (.fieldPtr d_addr b.offset) info
    · exact heapLocalizedAt_apply_eq_zero
        (polyCoreFootprint_localized H hWF fieldOffset initVal b'.base (.fieldPtr d_addr b'.offset))
        (fun hSub ↦ fieldPtr_subobject_disjoint hOff hSub (.refl _))
  refine ⟨hZeroB, ?_⟩
  rintro ⟨_, info, hpos⟩
  change 0 < h_mid (.vtype b.base (.fieldPtr d_addr b.offset) info) at hpos
  rw [hZeroB b.base info] at hpos
  exact lt_irrefl 0 hpos

/-- **§5.2 Headline Theorem — Constructor Body Virtual Calls (`main.tex:184, 193–198`)**:
    Once steps (1)–(4) of polymorphic `D`'s constructor finish at non-null `d_addr`, the
    heap contains `D_vtype(d_addr, typeid D)` (enabling virtual calls on `D` with dynamic
    type `D`), and opening `D_vtype` along any path to a polymorphic base `B` enables
    virtual calls on `B` with dynamic type `typeid D`. -/
theorem poly_ctor_body_enables_base_vcalls (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    {D B : C} (hPolyD : IsPolymorphic H D) (p : DerivationPath H D B)
    (hPolyB : IsPolymorphic H B) {d_addr : Addr} (hnn : d_addr.isNonNull)
    (h₀ : SymHeap C F P V) :
    let h_ctor := h₀ + polyFullFootprint H hWF fieldOffset initVal D d_addr
    VirtualCallGuard D d_addr h_ctor ∧
    ∃ (trace : List (VtypeAction C)) (h_open : SymHeap C F P V),
      (vtypeLTS H).MTr h_ctor trace h_open ∧
      VirtualCallGuard B (p.subobjAddr d_addr) h_open ∧
      1 ≤ h_open (.vtype B (p.subobjAddr d_addr) (typeid D)) := by
  intro h_ctor
  have hRewr : h_ctor = (h₀ + polyCoreFootprint H hWF fieldOffset initVal D d_addr) +
      chunkHeap (.vtype D d_addr (typeid D)) 1 := by
    simp only [h_ctor, polyFullFootprint, selfVtypeChunk_of_poly hPolyD, add_assoc]
  constructor
  · refine ⟨hnn, typeid D, ?_⟩
    change 0 < h_ctor (.vtype D d_addr (typeid D))
    rw [hRewr, Finsupp.add_apply, chunkHeap_apply_self]
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (zero_le (a := _)))
  · rw [hRewr]
    exact virtualCallGuard_of_openVtype_along_path p hPolyB hnn (typeid D) _

/-- **§5.2 Headline Theorem — Destructor Base Isolation & Sub-Hierarchy Access
    (`main.tex:200–214`)**:
    During polymorphic `D`'s destructor after steps (2)–(4) have consumed `D_vtype` and
    `D_bases_constructed`, right after step (5a) produces `B_j_vtype(fieldPtr d_addr o_j,
    typeid B_j)` before verifying polymorphic base `b_j`'s destructor (while remaining
    undestructed bases `bs_rem` hold their `polyCoreFootprint`s):
    1. `VirtualCallGuard b_j.base (.fieldPtr d_addr b_j.offset) h_prep` **holds** with
       dynamic type `typeid b_j.base` (allowing virtual calls in `b_j`'s own sub-hierarchy),
    2. `¬ VirtualCallGuard D d_addr h_prep` (disabling virtual calls on derived class `D`),
    3. For every sibling direct base `b_i` with `b_i.offset ≠ b_j.offset`,
       `¬ VirtualCallGuard b_i.base (.fieldPtr d_addr b_i.offset) h_prep` (disabling
       virtual calls into sibling inheritance branches). -/
theorem poly_dtor_derived_and_sibling_vtype_absent (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (D : C) {d_addr : Addr} (hnn : d_addr.isNonNull)
    (bs_rem : List (DirectBase C)) (b_j : DirectBase C) (hbjPoly : IsPolymorphic H b_j.base)
    {h₀ : SymHeap C F P V}
    (hFreshD : ∀ X info, h₀ (.vtype X d_addr info) = 0)
    (hFreshB : ∀ b ∈ (H.decl D).bases, ∀ X info,
      h₀ (.vtype X (.fieldPtr d_addr b.offset) info) = 0) :
    let h_prep : SymHeap C F P V :=
      h₀ + (bs_rem.map fun b ↦
        polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr d_addr b.offset)).sum +
      selfVtypeChunk H b_j.base (.fieldPtr d_addr b_j.offset)
    VirtualCallGuard b_j.base (.fieldPtr d_addr b_j.offset) h_prep ∧
    ¬ VirtualCallGuard D d_addr h_prep ∧
    (∀ b_i ∈ (H.decl D).bases, b_i.offset ≠ b_j.offset →
      ¬ VirtualCallGuard b_i.base (.fieldPtr d_addr b_i.offset) h_prep) := by
  intro h_prep
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(Addr.isNonNull_fieldPtr d_addr b_j.offset).mpr hnn, typeid b_j.base, ?_⟩
    change 0 < h_prep (.vtype b_j.base (.fieldPtr d_addr b_j.offset) (typeid b_j.base))
    simp only [h_prep, selfVtypeChunk_of_poly hbjPoly, Finsupp.add_apply, chunkHeap_apply_self]
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (zero_le (a := _)))
  · rintro ⟨_, info, hpos⟩
    change 0 < h_prep (.vtype D d_addr info) at hpos
    have hZero : h_prep (.vtype D d_addr info) = 0 := by
      simp only [h_prep, selfVtypeChunk_of_poly hbjPoly, Finsupp.add_apply, hFreshD D info,
        zero_add]
      have hSum : (bs_rem.map fun b ↦
          polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr d_addr b.offset)).sum
          (.vtype D d_addr info) = 0 := by
        rw [list_sum_apply_eq_zero_iff]
        intro h hh
        rcases List.mem_map.mp hh with ⟨b', _, rfl⟩
        exact heapLocalizedAt_apply_eq_zero
          (polyCoreFootprint_localized H hWF fieldOffset initVal b'.base
            (.fieldPtr d_addr b'.offset))
          (Addr.not_isSubobjectOf_fieldPtr_self d_addr b'.offset)
      have hVne : (Chunk.vtype (F := F) (P := P) (V := V) b_j.base
          (.fieldPtr d_addr b_j.offset) (typeid b_j.base)) ≠ .vtype D d_addr info := by
        intro hc
        exact Addr.fieldPtr_ne_self d_addr b_j.offset (Chunk.vtype.inj hc).2.1
      rw [hSum, chunkHeap_apply_of_ne 1 hVne, add_zero]
    rw [hZero] at hpos
    exact lt_irrefl 0 hpos
  · intro b_i hbi hne
    rintro ⟨_, info, hpos⟩
    change 0 < h_prep (.vtype b_i.base (.fieldPtr d_addr b_i.offset) info) at hpos
    have hZero : h_prep (.vtype b_i.base (.fieldPtr d_addr b_i.offset) info) = 0 := by
      simp only [h_prep, selfVtypeChunk_of_poly hbjPoly, Finsupp.add_apply, hFreshB b_i hbi,
        zero_add]
      have hSum : (bs_rem.map fun b ↦
          polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr d_addr b.offset)).sum
          (.vtype b_i.base (.fieldPtr d_addr b_i.offset) info) = 0 := by
        rw [list_sum_apply_eq_zero_iff]
        intro h hh
        rcases List.mem_map.mp hh with ⟨b', _, rfl⟩
        by_cases hOff : b'.offset = b_i.offset
        · rw [hOff]
          exact polyCoreFootprint_apply_vtype_root_zero H hWF fieldOffset initVal
            b'.base b_i.base (.fieldPtr d_addr b_i.offset) info
        · exact heapLocalizedAt_apply_eq_zero
            (polyCoreFootprint_localized H hWF fieldOffset initVal b'.base
              (.fieldPtr d_addr b'.offset))
            (fun hSub ↦ fieldPtr_subobject_disjoint hOff hSub (.refl _))
      have hVne : (Chunk.vtype (F := F) (P := P) (V := V) b_j.base
          (.fieldPtr d_addr b_j.offset) (typeid b_j.base)) ≠
          .vtype b_i.base (.fieldPtr d_addr b_i.offset) info := by
        intro hc
        exact hne (Addr.fieldPtr.inj (Chunk.vtype.inj hc).2.1).2.symm
      rw [hSum, chunkHeap_apply_of_ne 1 hVne, add_zero]
    rw [hZero] at hpos
    exact lt_irrefl 0 hpos

/-- **§5.2 Headline Theorem — Polymorphic Constructor/Destructor Symmetry (`main.tex:187–214`)**:
    For any well-founded hierarchy `H` and class `D`, executing the 5-step polymorphic
    constructor produces `h₀ + polyFullFootprint H hWF fieldOffset initVal D addr`, and
    following it with the 5-step polymorphic destructor restores exact heap `h₀` with zero
    leaked chunks. -/
theorem poly_ctor_dtor_balanced (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (D : C) (addr : Addr) (h₀ : SymHeap C F P V) :
    (polyLTS H hWF fieldOffset initVal).MTr h₀ (polyCtorTrace H D addr)
      (h₀ + polyFullFootprint H hWF fieldOffset initVal D addr) ∧
    (polyLTS H hWF fieldOffset initVal).MTr h₀
      (polyCtorTrace H D addr ++ polyDtorTrace H D addr) h₀ := by
  have hBases := polyCtorBasesTrace_mtr H hWF fieldOffset initVal D addr (H.decl D).bases
    (fun _ h ↦ h) h₀
  let bSum := ((H.decl D).bases.map fun b ↦
    polyCoreFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum
  let svChunk := selfVtypeChunk H D addr
  let bcChunk : SymHeap C F P V :=
    if (H.decl D).bases.isEmpty then 0 else chunkHeap (.basesConstructed D addr) 1
  let fSum := ((H.decl D).fields.map fun f ↦
    match f.fieldType with
    | .primitive => chunkHeap (.field D f.name addr (initVal D f.name)) 1
    | .classType S' =>
      polyFullFootprint H hWF fieldOffset initVal S'
        (.fieldPtr addr (fieldOffset f.name))).sum
  have hS2 : (polyLTS H hWF fieldOffset initVal).Tr (h₀ + bSum)
      (.produceSelfVtype D addr) (h₀ + bSum + svChunk) := rfl
  have hS3 : (polyLTS H hWF fieldOffset initVal).Tr (h₀ + bSum + svChunk)
      (.produceBasesConstructed D addr) (h₀ + bSum + svChunk + bcChunk) := rfl
  have hS4 : (polyLTS H hWF fieldOffset initVal).Tr (h₀ + bSum + svChunk + bcChunk)
      (.initFields D addr) (h₀ + bSum + svChunk + bcChunk + fSum) := rfl
  have hFootEq : h₀ + bSum + svChunk + bcChunk + fSum =
      h₀ + polyFullFootprint H hWF fieldOffset initVal D addr := by
    unfold polyFullFootprint
    rw [polyCoreFootprint_eq]
    simp only [bSum, svChunk, bcChunk, fSum]
    rw [add_assoc h₀, add_assoc h₀, add_assoc h₀]
    congr 1
    rw [add_right_comm _ svChunk bcChunk, add_right_comm _ svChunk fSum, add_assoc]
  have hCtor : (polyLTS H hWF fieldOffset initVal).MTr h₀ (polyCtorTrace H D addr)
      (h₀ + polyFullFootprint H hWF fieldOffset initVal D addr) := by
    have h1 := Cslib.LTS.MTr.comp _ hBases
      (Cslib.LTS.MTr.stepL hS2 (Cslib.LTS.MTr.stepL hS3 (Cslib.LTS.MTr.single _ hS4)))
    simpa [polyCtorTrace, hFootEq] using h1
  refine ⟨hCtor, ?_⟩
  have hD2 : (polyLTS H hWF fieldOffset initVal).Tr
      (h₀ + polyFullFootprint H hWF fieldOffset initVal D addr)
      (.destructFields D addr) (h₀ + bSum + bcChunk + svChunk) := by
    change ConsumeRel _ _ _
    rw [List.map_reverse, list_sum_reverse]
    change h₀ + polyFullFootprint H hWF fieldOffset initVal D addr =
      (h₀ + bSum + bcChunk + svChunk) + fSum
    rw [← hFootEq]
    rw [add_right_comm (h₀ + bSum) svChunk bcChunk]
  have hD3 : (polyLTS H hWF fieldOffset initVal).Tr (h₀ + bSum + bcChunk + svChunk)
      (.consumeSelfVtype D addr) (h₀ + bSum + bcChunk) :=
    consumeRel_add_right (h₀ + bSum + bcChunk) svChunk
  have hD4 : (polyLTS H hWF fieldOffset initVal).Tr (h₀ + bSum + bcChunk)
      (.consumeBasesConstructed D addr) (h₀ + bSum) :=
    consumeRel_add_right (h₀ + bSum) bcChunk
  have hD5 := polyDtorBasesTrace_mtr H hWF fieldOffset initVal D addr (H.decl D).bases
    (fun _ h ↦ h) h₀
  have hDtor : (polyLTS H hWF fieldOffset initVal).MTr
      (h₀ + polyFullFootprint H hWF fieldOffset initVal D addr)
      (polyDtorTrace H D addr) h₀ :=
    Cslib.LTS.MTr.stepL hD2 (Cslib.LTS.MTr.stepL hD3 (Cslib.LTS.MTr.stepL hD4 hD5))
  exact Cslib.LTS.MTr.comp _ hCtor hDtor

end PolymorphicLifecycle

/-! ### §5.3 Behavioural Subtyping (`main.tex:216–226`) -/

section BehaviouralSubtyping

variable {C F P V : Type*}

/-- Precondition/postcondition contract of a virtual member function (`main.tex:218`). -/
structure MethodContract (C F P V : Type*) where
  /-- Method precondition assertion. -/
  pre : Assertion C F P V
  /-- Method postcondition assertion. -/
  post : Assertion C F P V

/-- **§5.3 (`main.tex:218`)**: VeriFast's 4-step behavioural subtyping check between an
    overridden base contract `overridden` and an overriding derived contract `overriding`:
    1. produce `overridden.pre` (`h_pre`),
    2. consume `overriding.pre` (`h_pre = h_sub + h_frame` with `overriding.pre h_sub`),
    3. produce `overriding.post` (yielding `h_post_sub + h_frame`),
    4. consume `overridden.post` (`overridden.post (h_post_sub + h_frame)`). -/
@[expose] def BehavSubtypingCheck (overridden overriding : MethodContract C F P V) : Prop :=
  ∀ h_pre, overridden.pre h_pre →
    ∃ h_sub h_frame,
      h_pre = h_sub + h_frame ∧
      overriding.pre h_sub ∧
      ∀ h_post_sub, overriding.post h_post_sub → overridden.post (h_post_sub + h_frame)

/-- Reynolds separation-logic locality (frame property) for a command relation `cmd`:
    whenever `cmd` is safe on footprint `h_sub` (`∃ h_s, cmd h_sub h_s`), any execution of
    `cmd` on `h_sub + h_frame` decomposes into an execution on `h_sub` preserving `h_frame`
    untouched. -/
@[expose] def LocalCommand (cmd : SymHeap C F P V → SymHeap C F P V → Prop) : Prop :=
  ∀ h_sub h_frame h_out, (∃ h_s, cmd h_sub h_s) → cmd (h_sub + h_frame) h_out →
    ∃ h_sub', cmd h_sub h_sub' ∧ h_out = h_sub' + h_frame

/-- Forward frame closure of a command relation `cmd`. -/
@[expose] def FrameClosed (cmd : SymHeap C F P V → SymHeap C F P V → Prop) : Prop :=
  ∀ h_sub h_sub' frame, cmd h_sub h_sub' → cmd (h_sub + frame) (h_sub' + frame)

/-- Canonical separation-logic chunk-rewrite command consuming `Δ_in` and producing `Δ_out`. -/
@[expose] def ChunkRewriteCmd (Δ_in Δ_out : SymHeap C F P V)
    (h h' : SymHeap C F P V) : Prop :=
  ∃ h_mid, ConsumeRel Δ_in h h_mid ∧ h' = h_mid + Δ_out

/-- Every `ChunkRewriteCmd` satisfies Reynolds locality (`LocalCommand`). -/
theorem localCommand_chunkRewrite (Δ_in Δ_out : SymHeap C F P V) :
    LocalCommand (ChunkRewriteCmd Δ_in Δ_out) := by
  rintro h_sub h_frame _ ⟨_, h_m1, hSubEq, rfl⟩ ⟨h_m2, hTotEq, rfl⟩
  have hMidEq : h_m2 = h_m1 + h_frame := by
    apply consumeRel_unique hTotEq
    exact consumeRel_frame h_frame hSubEq
  refine ⟨h_m1 + Δ_out, ⟨h_m1, hSubEq, rfl⟩, ?_⟩
  rw [hMidEq, add_right_comm]

/-- Every `ChunkRewriteCmd` is forward frame-closed (`FrameClosed`). -/
theorem frameClosed_chunkRewrite (Δ_in Δ_out : SymHeap C F P V) :
    FrameClosed (ChunkRewriteCmd Δ_in Δ_out) := by
  rintro h_sub _ frame ⟨h_mid, hCons, rfl⟩
  refine ⟨h_mid + frame, consumeRel_frame frame hCons, ?_⟩
  rw [add_right_comm]

/-- Partial-correctness separation-logic Hoare triple `{pre} cmd {post}`. -/
@[expose] def HoarePartial (pre : Assertion C F P V)
    (cmd : SymHeap C F P V → SymHeap C F P V → Prop) (post : Assertion C F P V) : Prop :=
  ∀ h h', pre h → cmd h h' → post h'

/-- Total-correctness separation-logic Hoare triple `[pre] cmd [post]`. -/
@[expose] def HoareTotal (pre : Assertion C F P V)
    (cmd : SymHeap C F P V → SymHeap C F P V → Prop) (post : Assertion C F P V) : Prop :=
  ∀ h, pre h → ∃ h', cmd h h' ∧ post h'

/-- Reflexivity of behavioural subtyping. -/
theorem behavSubtyping_refl (spec : MethodContract C F P V) :
    BehavSubtypingCheck spec spec := by
  intro h_pre hPre
  exact ⟨h_pre, 0, (add_zero h_pre).symm, hPre, fun h_post hPost ↦ by simpa using hPost⟩

/-- Transitivity of behavioural subtyping across multi-level inheritance chains. -/
theorem behavSubtyping_trans {specA specB specC : MethodContract C F P V}
    (hAB : BehavSubtypingCheck specA specB) (hBC : BehavSubtypingCheck specB specC) :
    BehavSubtypingCheck specA specC := by
  intro h_preA hPreA
  rcases hAB h_preA hPreA with ⟨h_preB, f₁, hEq1, hPreB, hPost1⟩
  rcases hBC h_preB hPreB with ⟨h_preC, f₂, hEq2, hPreC, hPost2⟩
  refine ⟨h_preC, f₂ + f₁, ?_, hPreC, ?_⟩
  · rw [hEq1, hEq2, add_assoc]
  · intro h_postC hPostC
    have hPostB := hPost2 h_postC hPostC
    simpa [add_assoc] using hPost1 (h_postC + f₂) hPostB

/-- **§5.3 Headline Theorem — Soundness of Behavioural Subtyping (Partial Correctness,
    `main.tex:218`)**:
    If `overriding` passes VeriFast's 4-step behavioural subtyping check against
    `overridden`, and `cmd` is Reynolds-local, safe on `overriding.pre`, and satisfies
    `HoarePartial` for `overriding`, then `cmd` also satisfies `HoarePartial` for
    `overridden`. -/
theorem behavSubtyping_sound_partial
    {overridden overriding : MethodContract C F P V}
    {cmd : SymHeap C F P V → SymHeap C F P V → Prop}
    (hSub : BehavSubtypingCheck overridden overriding)
    (hLoc : LocalCommand cmd)
    (hSafe : ∀ h, overriding.pre h → ∃ h', cmd h h')
    (hTriple : HoarePartial overriding.pre cmd overriding.post) :
    HoarePartial overridden.pre cmd overridden.post := by
  intro h_in h_out hPre hCmd
  rcases hSub h_in hPre with ⟨h_sub, h_frame, rfl, hSubPre, hPostFrame⟩
  rcases hLoc h_sub h_frame h_out (hSafe h_sub hSubPre) hCmd with ⟨h_sub', hCmdSub, rfl⟩
  exact hPostFrame h_sub' (hTriple h_sub h_sub' hSubPre hCmdSub)

/-- **§5.3 Headline Theorem — Soundness of Behavioural Subtyping (Total Correctness,
    `main.tex:218`)**:
    If `overriding` passes VeriFast's 4-step behavioural subtyping check against
    `overridden`, then any frame-closed overriding implementation satisfying `HoareTotal`
    for `overriding` also satisfies `HoareTotal` for `overridden`. -/
theorem behavSubtyping_sound_total
    {overridden overriding : MethodContract C F P V}
    {cmd : SymHeap C F P V → SymHeap C F P V → Prop}
    (hSub : BehavSubtypingCheck overridden overriding)
    (hFrame : FrameClosed cmd)
    (hTriple : HoareTotal overriding.pre cmd overriding.post) :
    HoareTotal overridden.pre cmd overridden.post := by
  intro h_in hPre
  rcases hSub h_in hPre with ⟨h_sub, h_frame, rfl, hSubPre, hPostFrame⟩
  rcases hTriple h_sub hSubPre with ⟨h_sub', hCmdSub, hSubPost⟩
  exact ⟨h_sub' + h_frame, hFrame h_sub h_sub' h_frame hCmdSub, hPostFrame h_sub' hSubPost⟩

/-- **§5.3 Counterexample (`main.tex:222–226`)**:
    When base method `A::foo` has precondition `emp` while overriding method `B::foo`
    requires an additional field chunk `B_m(addr, v)`, behavioural subtyping fails because
    the overridden precondition does not imply the overriding precondition. -/
theorem behavSubtyping_violation_extra_field (B : C) (fld : F) (addr : Addr) (v : V)
    (postA postB : Assertion C F P V) :
    ¬ BehavSubtypingCheck
        (MethodContract.mk (emp (C := C) (F := F) (P := P) (V := V)) postA)
        (MethodContract.mk (chunkAssert (.field B fld addr v) 1) postB) := by
  intro hCheck
  rcases hCheck 0 rfl with ⟨h_sub, h_frame, hEq, hSubPre, _⟩
  change h_sub = chunkHeap (.field B fld addr v) 1 at hSubPre
  rw [hSubPre] at hEq
  have hAt := congrArg (fun (h : SymHeap C F P V) ↦ h (.field B fld addr v)) hEq
  simp only [Finsupp.zero_apply, Finsupp.add_apply, chunkHeap_apply_self] at hAt
  have hle : (1 : ℚ≥0) ≤ 0 := by
    calc (1 : ℚ≥0) ≤ 1 + h_frame (.field B fld addr v) := le_add_of_nonneg_right (zero_le (a := _))
    _ = 0 := hAt.symm
  exact not_lt_of_ge hle zero_lt_one

end BehaviouralSubtyping

end Papers.arxiv_2212_13754

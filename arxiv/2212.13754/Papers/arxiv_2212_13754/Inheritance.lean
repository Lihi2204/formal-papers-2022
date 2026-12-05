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
# VeriFast C++ Inheritance, Upcasts, Diamond Ambiguity, and Construction (§4)

Formalization of Section 4 of Niels Mommen and Bart Jacobs,
*Verification of C++ Programs with VeriFast* (`arXiv:2212.13754`,
`main.tex` lines 112–159).

## Main definitions

* `Addr.IsSubobjectOf` and `HeapLocalizedAt`: subobject tree membership and spatial
  localization of symbolic heaps under a root address.
* `DerivationPath`, `DerivationPath.subobjAddr`, and `UnambiguousUpcast`: derivation paths
  in a C++ class hierarchy and iterated `field_ptr` upcast addressing (`main.tex:114–124`).
* `DiamondSpec`: multiple-inheritance diamond `D <: B, C` with `B, C <: A` (`main.tex:130`).
* `inheritanceFootprint`, `InhAction`, `inhLTS`, and `InhMemberCallValid`: 4-step
  inheritance constructor/destructor symbolic execution and `S_bases_constructed` guard
  (`main.tex:132–159`).

## Main results

* `fieldPtr_subobject_disjoint`: distinct direct-base offsets yield disjoint subobject trees.
* `derivationPath_nonempty_iff_derivesFrom` and `upcast_unique_addr`: correspondence between
  derivation paths and upcasts (`main.tex:122`).
* `diamond_subobjAddr_ne`, `diamond_implicit_upcast_ambiguous`, and
  `diamond_explicit_cast_disambiguates`: distinct `A`-subobjects and ambiguity resolution in
  multiple-inheritance diamonds (`main.tex:126–130`).
* `basesConstructed_absent_during_base_ctors`: `S_bases_constructed(addr)` is absent during
  base-class construction, blocking premature member calls (`main.tex:139, 144–145`).
* `inheritance_ctor_dtor_balanced`: the 4-step constructor followed by the 4-step destructor
  restores the exact initial symbolic heap with zero leaked chunks (`main.tex:141–159`).
-/

public section

namespace Papers.arxiv_2212_13754

/-! ### Subobject Tree Localization -/

/-- `Addr.IsSubobjectOf a r` holds when address `a` lies within the subobject tree rooted
    at address `r` (obtained by zero or more `fieldPtr` projections from `r`). -/
inductive Addr.IsSubobjectOf : Addr → Addr → Prop where
  /-- Every address is a subobject of itself. -/
  | refl (r : Addr) : Addr.IsSubobjectOf r r
  /-- A `fieldPtr` projection of a subobject of `r` remains a subobject of `r`. -/
  | step {a r : Addr} (offset : ℕ) :
      Addr.IsSubobjectOf a r → Addr.IsSubobjectOf (.fieldPtr a offset) r

/-- Transitivity of subobject tree containment. -/
theorem Addr.IsSubobjectOf.trans {a b r : Addr}
    (hab : a.IsSubobjectOf b) (hbr : b.IsSubobjectOf r) : a.IsSubobjectOf r := by
  induction hab with
  | refl => exact hbr
  | step o _ ih => exact .step o (ih hbr)

/-- Every subobject has nesting depth at least that of its root. -/
theorem Addr.IsSubobjectOf.depth_le {a r : Addr} (h : a.IsSubobjectOf r) : r.depth ≤ a.depth := by
  induction h with
  | refl => exact le_refl _
  | step _ _ ih => exact Nat.le_succ_of_le ih

/-- Two roots of equal depth containing a common subobject must coincide. -/
theorem Addr.isSubobjectOf_eq_of_depth_eq {a r₁ r₂ : Addr}
    (h₁ : a.IsSubobjectOf r₁) (h₂ : a.IsSubobjectOf r₂) (hd : r₁.depth = r₂.depth) :
    r₁ = r₂ := by
  induction h₁ with
  | refl =>
    cases h₂ with
    | refl => rfl
    | step o h₂' =>
      have hle := h₂'.depth_le
      simp only [Addr.depth_fieldPtr] at hd
      omega
  | step o h₁' ih =>
    cases h₂ with
    | refl =>
      have hle := h₁'.depth_le
      simp only [Addr.depth_fieldPtr] at hd
      omega
    | step o' h₂' =>
      exact ih h₂' hd

/-- A parent address is never contained in the subobject tree of any of its `fieldPtr`
    children. -/
theorem Addr.not_isSubobjectOf_fieldPtr_self (r : Addr) (offset : ℕ) :
    ¬ r.IsSubobjectOf (.fieldPtr r offset) := by
  intro h
  have hle := h.depth_le
  simp only [Addr.depth_fieldPtr] at hle
  omega

/-- Distinct direct-base offsets from the same parent yield completely disjoint subobject
    trees (`main.tex:116, 130`). -/
theorem fieldPtr_subobject_disjoint {d a : Addr} {o₁ o₂ : ℕ} (hne : o₁ ≠ o₂)
    (h₁ : a.IsSubobjectOf (.fieldPtr d o₁)) (h₂ : a.IsSubobjectOf (.fieldPtr d o₂)) : False := by
  have heq : Addr.fieldPtr d o₁ = Addr.fieldPtr d o₂ :=
    Addr.isSubobjectOf_eq_of_depth_eq h₁ h₂ (by simp)
  cases heq
  exact hne rfl

/-- Primary target address carried by a VeriFast heap chunk. -/
@[expose] def Chunk.addr {C F P V : Type*} : Chunk C F P V → Addr
  | .mallocBlock _ a => a
  | .newBlock _ a => a
  | .field _ _ a _ => a
  | .basesConstructed _ a => a
  | .vtype _ a _ => a
  | .instPred _ _ a _ _ => a

/-- Spatial localization predicate: every chunk with nonzero permission in `h` resides at
    an address inside the subobject tree rooted at `root`. -/
@[expose] def HeapLocalizedAt {C F P V : Type*} (root : Addr) (h : SymHeap C F P V) : Prop :=
  ∀ c, h c ≠ 0 → c.addr.IsSubobjectOf root

section LocalizationLemmas

variable {C F P V : Type*}

/-- The empty heap is localized at every address. -/
theorem heapLocalizedAt_zero (root : Addr) : HeapLocalizedAt root (0 : SymHeap C F P V) := by
  intro c hc
  exact absurd rfl hc

/-- Singleton heaps are localized at any root containing the chunk's address. -/
theorem heapLocalizedAt_chunkHeap {root : Addr} {c : Chunk C F P V} (q : ℚ≥0)
    (hsub : c.addr.IsSubobjectOf root) : HeapLocalizedAt root (chunkHeap c q) := by
  intro c' hc'
  by_cases heq : c = c'
  · subst heq; exact hsub
  · exact absurd (chunkHeap_apply_of_ne q heq) hc'

/-- Separating conjunction preserves spatial localization. -/
theorem heapLocalizedAt_add {root : Addr} {h₁ h₂ : SymHeap C F P V}
    (h1 : HeapLocalizedAt root h₁) (h2 : HeapLocalizedAt root h₂) :
    HeapLocalizedAt root (h₁ + h₂) := by
  intro c hc
  by_cases h1c : h₁ c = 0
  · apply h2 c
    intro h2c
    apply hc
    simp [Finsupp.add_apply, h1c, h2c]
  · exact h1 c h1c

/-- List sums preserve spatial localization. -/
theorem heapLocalizedAt_list_sum {root : Addr} {ls : List (SymHeap C F P V)}
    (hl : ∀ h ∈ ls, HeapLocalizedAt root h) : HeapLocalizedAt root ls.sum := by
  induction ls with
  | nil => exact heapLocalizedAt_zero root
  | cons x xs ih =>
    rw [List.sum_cons]
    exact heapLocalizedAt_add (hl x (List.mem_cons_self ..))
      (ih (fun h hh ↦ hl h (List.mem_cons_of_mem x hh)))

/-- Localization is monotone with respect to subobject containment. -/
theorem heapLocalizedAt_mono {r₁ r₂ : Addr} {h : SymHeap C F P V}
    (hsub : r₁.IsSubobjectOf r₂) (hl : HeapLocalizedAt r₁ h) : HeapLocalizedAt r₂ h :=
  fun c hc ↦ (hl c hc).trans hsub

/-- Any chunk outside the localized subobject tree has zero permission in `h`. -/
theorem heapLocalizedAt_apply_eq_zero {root : Addr} {h : SymHeap C F P V}
    (hl : HeapLocalizedAt root h) {c : Chunk C F P V} (hnot : ¬ c.addr.IsSubobjectOf root) :
    h c = 0 := by
  classical
  by_contra hne
  exact hnot (hl c hne)

end LocalizationLemmas

/-! ### §§4.1–4.2 Derivation Paths, Upcasts, and Diamond Ambiguity (`main.tex:114–130`) -/

section Upcasts

variable {C F M P V : Type*}

/-- An explicit inheritance path from derived class `D` to base class `B` recording the
    sequence of direct-base subobject offsets (`main.tex:116–130`). -/
inductive DerivationPath (H : ClassHierarchy C F M P V) : C → C → Type _ where
  /-- Zero-step reflexive derivation path `S →* S`. -/
  | refl (S : C) : DerivationPath H S S
  /-- Direct base step `D → B` along base specifier `b` followed by `B →* A`. -/
  | step {D B A : C} (b : DirectBase C) (hb : b ∈ (H.decl D).bases) (hB : b.base = B)
      (rest : DerivationPath H B A) : DerivationPath H D A

/-- Iterated `field_ptr` upcast address computed along a derivation path (`main.tex:116, 122, 130`):
    for `D →[o₁] B →[o₂] A`, produces `fieldPtr (fieldPtr d o₁) o₂`. -/
@[expose] def DerivationPath.subobjAddr {H : ClassHierarchy C F M P V} {D B : C} :
    DerivationPath H D B → Addr → Addr
  | .refl _, addr => addr
  | .step b _ _ rest, addr => rest.subobjAddr (.fieldPtr addr b.offset)

/-- Composition (concatenation) of derivation paths. -/
@[expose] def DerivationPath.comp {H : ClassHierarchy C F M P V} {D B A : C} :
    DerivationPath H D B → DerivationPath H B A → DerivationPath H D A
  | .refl _, p₂ => p₂
  | .step b hb hB rest, p₂ => .step b hb hB (rest.comp p₂)

/-- Upcast address computation is functorial under path composition. -/
theorem DerivationPath.subobjAddr_comp {H : ClassHierarchy C F M P V} {D B A : C}
    (p₁ : DerivationPath H D B) (p₂ : DerivationPath H B A) (addr : Addr) :
    (p₁.comp p₂).subobjAddr addr = p₂.subobjAddr (p₁.subobjAddr addr) := by
  induction p₁ generalizing addr with
  | refl => rfl
  | step b hb hB rest ih => exact ih p₂ (Addr.fieldPtr addr b.offset)

/-- Every upcast address along a derivation path lies inside the subobject tree of `addr`. -/
theorem DerivationPath.subobjAddr_isSubobjectOf {H : ClassHierarchy C F M P V} {D B : C}
    (p : DerivationPath H D B) (addr : Addr) :
    (p.subobjAddr addr).IsSubobjectOf addr := by
  induction p generalizing addr with
  | refl => exact .refl addr
  | step b _ _ rest ih =>
    exact (ih (Addr.fieldPtr addr b.offset)).trans (.step b.offset (.refl addr))

/-- Upcasting preserves non-nullness (`main.tex:122`). -/
theorem DerivationPath.subobjAddr_isNonNull {H : ClassHierarchy C F M P V} {D B : C}
    (p : DerivationPath H D B) (addr : Addr) :
    (p.subobjAddr addr).isNonNull ↔ addr.isNonNull := by
  induction p generalizing addr with
  | refl => exact Iff.rfl
  | step b _ _ rest ih =>
    simpa [DerivationPath.subobjAddr] using ih (Addr.fieldPtr addr b.offset)

/-- Existence of a `DerivationPath` from `D` to `B` is equivalent to `DerivesFrom H D B`
    (`main.tex:122`). -/
theorem derivationPath_nonempty_iff_derivesFrom (H : ClassHierarchy C F M P V) (D B : C) :
    Nonempty (DerivationPath H D B) ↔ DerivesFrom H D B := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | refl S => exact derivesFrom_refl H S
    | step b hb hB _ ih =>
      exact derivesFrom_trans (derivesFrom_of_directBase ⟨b, hb, hB⟩) ih
  · intro h
    induction h with
    | refl => exact ⟨.refl D⟩
    | tail _ hStep ih =>
      rcases ih with ⟨p⟩
      rcases hStep with ⟨b, hb, hB⟩
      exact ⟨p.comp (.step b hb hB (.refl _))⟩

/-- **§4.1–§4.2 (`main.tex:122, 130`)**: An implicit upcast from `D` to `B` is unambiguous iff
    there is a unique derivation path from `D` to `B`. -/
@[expose] def UnambiguousUpcast (H : ClassHierarchy C F M P V) (D B : C) : Prop :=
  ∃ p : DerivationPath H D B, ∀ q : DerivationPath H D B, q = p

/-- Under an unambiguous upcast, every derivation path yields the same subobject address. -/
theorem upcast_unique_addr {H : ClassHierarchy C F M P V} {D B : C}
    (hU : UnambiguousUpcast H D B) (p₁ p₂ : DerivationPath H D B) (addr : Addr) :
    p₁.subobjAddr addr = p₂.subobjAddr addr := by
  rcases hU with ⟨p, hp⟩
  rw [hp p₁, hp p₂]

/-- Multiple-inheritance diamond specification (`main.tex:130`): class `D` directly derives
    from `B` and `C'` at distinct offsets, and both `B` and `C'` directly derive from `A`. -/
structure DiamondSpec (H : ClassHierarchy C F M P V) (D B C' A : C) where
  /-- Direct base specifier from `D` to `B`. -/
  bEdge : DirectBase C
  /-- `bEdge` appears in `D`'s direct base list. -/
  bEdge_mem : bEdge ∈ (H.decl D).bases
  /-- Target class of `bEdge` is `B`. -/
  bEdge_base : bEdge.base = B
  /-- Direct base specifier from `D` to `C'`. -/
  cEdge : DirectBase C
  /-- `cEdge` appears in `D`'s direct base list. -/
  cEdge_mem : cEdge ∈ (H.decl D).bases
  /-- Target class of `cEdge` is `C'`. -/
  cEdge_base : cEdge.base = C'
  /-- The two direct base subobjects of `D` reside at distinct offsets (`main.tex:130`). -/
  offsets_ne : bEdge.offset ≠ cEdge.offset
  /-- Direct base specifier from `B` to `A`. -/
  baEdge : DirectBase C
  /-- `baEdge` appears in `B`'s direct base list. -/
  baEdge_mem : baEdge ∈ (H.decl B).bases
  /-- Target class of `baEdge` is `A`. -/
  baEdge_base : baEdge.base = A
  /-- Direct base specifier from `C'` to `A`. -/
  caEdge : DirectBase C
  /-- `caEdge` appears in `C'`'s direct base list. -/
  caEdge_mem : caEdge ∈ (H.decl C').bases
  /-- Target class of `caEdge` is `A`. -/
  caEdge_base : caEdge.base = A

/-- Derivation path `D → B → A` in a diamond hierarchy (`main.tex:130`). -/
@[expose] def DiamondSpec.pathViaB {H : ClassHierarchy C F M P V} {D B C' A : C}
    (dia : DiamondSpec H D B C' A) : DerivationPath H D A :=
  .step dia.bEdge dia.bEdge_mem dia.bEdge_base
    (.step dia.baEdge dia.baEdge_mem dia.baEdge_base (.refl A))

/-- Derivation path `D → C' → A` in a diamond hierarchy (`main.tex:130`). -/
@[expose] def DiamondSpec.pathViaC {H : ClassHierarchy C F M P V} {D B C' A : C}
    (dia : DiamondSpec H D B C' A) : DerivationPath H D A :=
  .step dia.cEdge dia.cEdge_mem dia.cEdge_base
    (.step dia.caEdge dia.caEdge_mem dia.caEdge_base (.refl A))

/-- **§4.2 (`main.tex:130`)**: In a multiple-inheritance diamond, the two `A`-subobject
    addresses `field_ptr(field_ptr(d, D_B_offset), B_A_offset)` and
    `field_ptr(field_ptr(d, D_C_offset), C_A_offset)` are strictly distinct. -/
theorem diamond_subobjAddr_ne {H : ClassHierarchy C F M P V} {D B C' A : C}
    (dia : DiamondSpec H D B C' A) (d_addr : Addr) :
    dia.pathViaB.subobjAddr d_addr ≠ dia.pathViaC.subobjAddr d_addr := by
  intro heq
  simp only [DiamondSpec.pathViaB, DiamondSpec.pathViaC, DerivationPath.subobjAddr] at heq
  have h1 := (Addr.fieldPtr.inj heq).1
  exact dia.offsets_ne (Addr.fieldPtr.inj h1).2

/-- **§4.2 (`main.tex:130`)**: Implicit upcasting from `D` to `A` is ambiguous in any
    multiple-inheritance diamond. -/
theorem diamond_implicit_upcast_ambiguous {H : ClassHierarchy C F M P V} {D B C' A : C}
    (dia : DiamondSpec H D B C' A) : ¬ UnambiguousUpcast H D A := by
  intro hU
  exact diamond_subobjAddr_ne dia (.root 0)
    (upcast_unique_addr hU dia.pathViaB dia.pathViaC (.root 0))

/-- **§4.2 (`main.tex:130`)**: An explicit intermediate cast `(B *) d_addr` selects the
    unique `A`-subobject reachable through `B` whenever `B → A` is unambiguous. -/
theorem diamond_explicit_cast_disambiguates {H : ClassHierarchy C F M P V} {D B C' A : C}
    (dia : DiamondSpec H D B C' A) (hBA : UnambiguousUpcast H B A)
    (q : DerivationPath H B A) (d_addr : Addr) :
    q.subobjAddr (.fieldPtr d_addr dia.bEdge.offset) = dia.pathViaB.subobjAddr d_addr := by
  let pBA : DerivationPath H B A := .step dia.baEdge dia.baEdge_mem dia.baEdge_base (.refl A)
  have heq := upcast_unique_addr hBA q pBA (.fieldPtr d_addr dia.bEdge.offset)
  simpa [DiamondSpec.pathViaB, pBA, DerivationPath.subobjAddr] using heq

end Upcasts

/-! ### §4.3 Inheritance Construction, Destruction, and `bases_constructed` (`main.tex:132–159`) -/

section InheritanceLifecycle

variable {C F M P V : Type*}

/-- Recursive symbolic heap footprint produced by the 4-step inheritance constructor of
    class `S` at address `addr` (`main.tex:141–149`), defined by well-founded recursion on
    `SubobjectDep H`:
    1. construct each direct base `b` at `fieldPtr addr b.offset`;
    2. produce `S_bases_constructed(addr)` if `HasBases H S`;
    3. initialize each primitive field `S_m(addr, initVal S m)` and each class-typed field
       `S'` at `fieldPtr addr (fieldOffset m)`. -/
noncomputable def inheritanceFootprint (H : ClassHierarchy C F M P V)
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
        | .classType S' => rec S' (Or.inr ⟨f, hf, hft⟩) (.fieldPtr addr (fieldOffset f.name))).sum
    basesHeap + bcHeap + fieldsHeap

/-- Unfolding equation for `inheritanceFootprint` (`main.tex:141–149`). -/
theorem inheritanceFootprint_eq (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) :
    inheritanceFootprint H hWF fieldOffset initVal S addr =
      ((H.decl S).bases.map fun b ↦
        inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum +
      (if (H.decl S).bases.isEmpty then 0 else chunkHeap (.basesConstructed S addr) 1) +
      ((H.decl S).fields.map fun f ↦
        match f.fieldType with
        | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
        | .classType S' =>
          inheritanceFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset f.name))).sum := by
  conv_lhs => unfold inheritanceFootprint
  rw [WellFounded.fix_eq (hwf := hWF)]
  dsimp only
  congr 1
  · congr 1
    congr 1
    change List.map (fun x : {b // b ∈ (H.decl S).bases} ↦
        inheritanceFootprint H hWF fieldOffset initVal x.1.base (.fieldPtr addr x.1.offset))
        (H.decl S).bases.attach = _
    rw [List.map_attach_eq_pmap]
    dsimp only
    exact List.pmap_eq_map _
  · congr 1
    trans List.map (fun x : {f // f ∈ (H.decl S).fields} ↦
        match x.1.fieldType with
        | .primitive => chunkHeap (.field S x.1.name addr (initVal S x.1.name)) 1
        | .classType S' =>
          inheritanceFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset x.1.name))) (H.decl S).fields.attach
    · apply List.map_congr_left
      rintro ⟨f, hf⟩ _
      cases f.fieldType <;> rfl
    · rw [List.map_attach_eq_pmap]
      dsimp only
      exact List.pmap_eq_map _

/-- Every chunk produced by `inheritanceFootprint` at `addr` lies inside the subobject tree
    rooted at `addr`. -/
theorem inheritanceFootprint_localized (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) :
    HeapLocalizedAt addr (inheritanceFootprint H hWF fieldOffset initVal S addr) := by
  induction S using hWF.induction generalizing addr with
  | h S ih =>
    rw [inheritanceFootprint_eq]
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
        exact heapLocalizedAt_mono (.step (fieldOffset f.name) (.refl addr))
          (ih S' (Or.inr ⟨f, hf, hft⟩) (.fieldPtr addr (fieldOffset f.name)))

/-- Single-step symbolic actions for the 4-step inheritance constructor and 4-step
    inheritance destructor (`main.tex:141–159`). -/
inductive InhAction (C F : Type*) where
  /-- Step 1 (ctor): construct direct base `b` at `fieldPtr addr b.offset` (`main.tex:144`). -/
  | ctorBase (S : C) (b : DirectBase C) (addr : Addr)
  /-- Step 2 (ctor): produce `S_bases_constructed(addr)` if `HasBases H S` (`main.tex:145`). -/
  | produceBasesConstructed (S : C) (addr : Addr)
  /-- Step 3 (ctor): initialize fields of `S` in declaration order (`main.tex:147`). -/
  | initFields (S : C) (addr : Addr)
  /-- Step 2 (dtor): destruct fields of `S` in reverse declaration order (`main.tex:154`). -/
  | destructFields (S : C) (addr : Addr)
  /-- Step 3 (dtor): consume `S_bases_constructed(addr)` if `HasBases H S` (`main.tex:156`). -/
  | consumeBasesConstructed (S : C) (addr : Addr)
  /-- Step 4 (dtor): destruct direct base `b` at `fieldPtr addr b.offset` (`main.tex:157`). -/
  | dtorBase (S : C) (b : DirectBase C) (addr : Addr)

/-- Single-step symbolic execution relation for inheritance construction and destruction
    (`main.tex:141–159`). -/
@[expose] def InhStep (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V)
    (h : SymHeap C F P V) (a : InhAction C F) (h' : SymHeap C F P V) : Prop :=
  match a with
  | .ctorBase S b addr =>
      b ∈ (H.decl S).bases ∧
      h' = h + inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)
  | .produceBasesConstructed S addr =>
      h' = h + (if (H.decl S).bases.isEmpty then 0 else chunkHeap (.basesConstructed S addr) 1)
  | .initFields S addr =>
      h' = h + ((H.decl S).fields.map fun f ↦
        match f.fieldType with
        | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
        | .classType S' =>
          inheritanceFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset f.name))).sum
  | .destructFields S addr =>
      ConsumeRel ((H.decl S).fields.reverse.map fun f ↦
        match f.fieldType with
        | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
        | .classType S' =>
          inheritanceFootprint H hWF fieldOffset initVal S'
            (.fieldPtr addr (fieldOffset f.name))).sum h h'
  | .consumeBasesConstructed S addr =>
      ConsumeRel (if (H.decl S).bases.isEmpty then 0 else chunkHeap (.basesConstructed S addr) 1)
        h h'
  | .dtorBase S b addr =>
      b ∈ (H.decl S).bases ∧
      ConsumeRel (inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
        h h'

/-- Canonical `Cslib.LTS` transition system for §4 inheritance construction and destruction. -/
@[expose] def inhLTS (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V) :
    Cslib.LTS (SymHeap C F P V) (InhAction C F) where
  Tr := InhStep H hWF fieldOffset initVal

/-- Member function call guard in the presence of inheritance (`main.tex:139`):
    calling a member function on `(S, addr)` requires `addr.isNonNull`, and whenever `S`
    derives from at least one class (`HasBases H S`), also requires a positive fraction of
    `S_bases_constructed(addr)`. -/
@[expose] def InhMemberCallGuard (H : ClassHierarchy C F M P V) (S : C) (addr : Addr)
    (h : SymHeap C F P V) : Prop :=
  addr.isNonNull ∧ (HasBases H S → hasPositiveFrac h (.basesConstructed S addr))

/-- Exact sequence of `InhAction`s for constructing a list of direct bases in derivation order
    (`main.tex:144`). -/
@[expose] def ctorBasesTrace (S : C) (bs : List (DirectBase C)) (addr : Addr) :
    List (InhAction C F) :=
  bs.map (fun b ↦ .ctorBase S b addr)

/-- Exact sequence of `InhAction`s for the 4-step inheritance constructor (with empty body,
    `main.tex:141–149`). -/
@[expose] def inhCtorTrace (H : ClassHierarchy C F M P V) (S : C) (addr : Addr) :
    List (InhAction C F) :=
  ctorBasesTrace S (H.decl S).bases addr ++ [.produceBasesConstructed S addr, .initFields S addr]

/-- Exact sequence of `InhAction`s for the 4-step inheritance destructor (with empty body,
    reverse field and reverse base order, `main.tex:151–159`). -/
@[expose] def inhDtorTrace (H : ClassHierarchy C F M P V) (S : C) (addr : Addr) :
    List (InhAction C F) :=
  [.destructFields S addr, .consumeBasesConstructed S addr] ++
    (H.decl S).bases.reverse.map (fun b ↦ .dtorBase S b addr)

/-- Helper: constructing any sublist of direct bases produces the sum of their footprints. -/
theorem ctorBasesTrace_mtr (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V) (S : C) (addr : Addr)
    (bs : List (DirectBase C)) (hbs : ∀ b ∈ bs, b ∈ (H.decl S).bases) (h₀ : SymHeap C F P V) :
    (inhLTS H hWF fieldOffset initVal).MTr h₀ (ctorBasesTrace S bs addr)
      (h₀ + (bs.map fun b ↦
        inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum) := by
  induction bs generalizing h₀ with
  | nil => simp [ctorBasesTrace]
  | cons b rest ih =>
    have hb : b ∈ (H.decl S).bases := hbs b (List.mem_cons_self ..)
    have hrest : ∀ b' ∈ rest, b' ∈ (H.decl S).bases :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hStep : (inhLTS H hWF fieldOffset initVal).Tr h₀ (.ctorBase S b addr)
        (h₀ + inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)) :=
      ⟨hb, rfl⟩
    have hTail := ih hrest
      (h₀ + inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
    simpa [ctorBasesTrace, List.map_cons, List.sum_cons, add_assoc] using
      Cslib.LTS.MTr.stepL hStep hTail

/-- Helper: destructing a list of direct bases in reverse order consumes their footprints. -/
theorem dtorBasesTrace_mtr (H : ClassHierarchy C F M P V) (hWF : WellFoundedHierarchy H)
    (fieldOffset : F → ℕ) (initVal : C → F → V) (S : C) (addr : Addr)
    (bs : List (DirectBase C)) (hbs : ∀ b ∈ bs, b ∈ (H.decl S).bases) (h₀ : SymHeap C F P V) :
    (inhLTS H hWF fieldOffset initVal).MTr
      (h₀ + (bs.map fun b ↦
        inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum)
      (bs.reverse.map fun b ↦ .dtorBase S b addr) h₀ := by
  induction bs generalizing h₀ with
  | nil => simp
  | cons b rest ih =>
    have hb : b ∈ (H.decl S).bases := hbs b (List.mem_cons_self ..)
    have hrest : ∀ b' ∈ rest, b' ∈ (H.decl S).bases :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.sum_cons]
    have hMid := ih hrest
      (h₀ + inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset))
    rw [add_assoc] at hMid
    exact Cslib.LTS.MTr.stepR _ hMid ⟨hb, consumeRel_add_right h₀ _⟩

/-- **§4.3 (`main.tex:139, 144–145`)**: During step (1) of `S`'s constructor — after
    constructing any prefix `bs` of direct bases of `S`, before step (2) produces
    `S_bases_constructed(addr)` — `S_bases_constructed(addr)` has zero permission in the
    heap (starting from any fresh frame `h₀`), so calling any member function on `S` is
    disallowed whenever `HasBases H S`. -/
theorem basesConstructed_absent_during_base_ctors (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) (hHas : HasBases H S)
    (bs : List (DirectBase C))
    {h₀ h₁ : SymHeap C F P V} (hFresh : h₀ (.basesConstructed S addr) = 0)
    (hTrace : (inhLTS H hWF fieldOffset initVal).MTr h₀ (ctorBasesTrace S bs addr) h₁) :
    h₁ (.basesConstructed S addr) = 0 ∧ ¬ InhMemberCallGuard H S addr h₁ := by
  have hDet : ∀ (l : List (DirectBase C)) (h h' : SymHeap C F P V),
      (inhLTS H hWF fieldOffset initVal).MTr h (ctorBasesTrace S l addr) h' →
      h' = h + (l.map fun b ↦
        inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum := by
    intro l
    induction l with
    | nil =>
      intro h h' hm
      simpa [ctorBasesTrace] using (Cslib.LTS.MTr.nil_eq _ hm).symm
    | cons b rest ih =>
      intro h h' hm
      rcases (Cslib.LTS.MTr.cons_iff).mp hm with ⟨hm', ⟨_, rfl⟩, htail⟩
      have heq := ih _ _ htail
      simpa [List.map_cons, List.sum_cons, add_assoc] using heq
  have heq := hDet bs h₀ h₁ hTrace
  have hZero : h₁ (.basesConstructed S addr) = 0 := by
    rw [heq, Finsupp.add_apply, hFresh, zero_add, list_sum_apply_eq_zero_iff]
    intro h hh
    rcases List.mem_map.mp hh with ⟨b, _, rfl⟩
    have hLoc := inheritanceFootprint_localized H hWF fieldOffset initVal b.base
      (.fieldPtr addr b.offset)
    exact heapLocalizedAt_apply_eq_zero hLoc (Addr.not_isSubobjectOf_fieldPtr_self addr b.offset)
  refine ⟨hZero, ?_⟩
  rintro ⟨_, hGuard⟩
  have hPos := hGuard hHas
  change 0 < h₁ (.basesConstructed S addr) at hPos
  rw [hZero] at hPos
  exact lt_irrefl 0 hPos

/-- **§4.3 (`main.tex:141–159`)**: Running the 4-step inheritance constructor of any class `S`
    in a well-founded hierarchy produces `inheritanceFootprint`, and following it with the
    4-step inheritance destructor (in reverse field and reverse base order) restores the
    exact initial symbolic heap `h₀` with zero leaked chunks. -/
theorem inheritance_ctor_dtor_balanced (H : ClassHierarchy C F M P V)
    (hWF : WellFoundedHierarchy H) (fieldOffset : F → ℕ) (initVal : C → F → V)
    (S : C) (addr : Addr) (h₀ : SymHeap C F P V) :
    (inhLTS H hWF fieldOffset initVal).MTr h₀ (inhCtorTrace H S addr)
      (h₀ + inheritanceFootprint H hWF fieldOffset initVal S addr) ∧
    (inhLTS H hWF fieldOffset initVal).MTr h₀
      (inhCtorTrace H S addr ++ inhDtorTrace H S addr) h₀ := by
  have hCtorBases := ctorBasesTrace_mtr H hWF fieldOffset initVal S addr (H.decl S).bases
    (fun _ h ↦ h) h₀
  let bSum := ((H.decl S).bases.map fun b ↦
    inheritanceFootprint H hWF fieldOffset initVal b.base (.fieldPtr addr b.offset)).sum
  let bcChunk : SymHeap C F P V :=
    if (H.decl S).bases.isEmpty then 0 else chunkHeap (.basesConstructed S addr) 1
  let fSum := ((H.decl S).fields.map fun f ↦
    match f.fieldType with
    | .primitive => chunkHeap (.field S f.name addr (initVal S f.name)) 1
    | .classType S' =>
      inheritanceFootprint H hWF fieldOffset initVal S'
        (.fieldPtr addr (fieldOffset f.name))).sum
  have hStepBC : (inhLTS H hWF fieldOffset initVal).Tr (h₀ + bSum)
      (.produceBasesConstructed S addr) (h₀ + bSum + bcChunk) := rfl
  have hStepF : (inhLTS H hWF fieldOffset initVal).Tr (h₀ + bSum + bcChunk)
      (.initFields S addr) (h₀ + bSum + bcChunk + fSum) := rfl
  have hCtor : (inhLTS H hWF fieldOffset initVal).MTr h₀ (inhCtorTrace H S addr)
      (h₀ + inheritanceFootprint H hWF fieldOffset initVal S addr) := by
    have h1 := Cslib.LTS.MTr.comp _ hCtorBases
      (Cslib.LTS.MTr.stepL hStepBC (Cslib.LTS.MTr.single _ hStepF))
    have hFoot : h₀ + bSum + bcChunk + fSum =
        h₀ + inheritanceFootprint H hWF fieldOffset initVal S addr := by
      rw [inheritanceFootprint_eq]
      simp only [bSum, bcChunk, fSum, add_assoc]
    simpa [inhCtorTrace, hFoot] using h1
  refine ⟨hCtor, ?_⟩
  have hDtorF : (inhLTS H hWF fieldOffset initVal).Tr
      (h₀ + inheritanceFootprint H hWF fieldOffset initVal S addr)
      (.destructFields S addr) (h₀ + bSum + bcChunk) := by
    change ConsumeRel _ _ _
    rw [List.map_reverse, list_sum_reverse, inheritanceFootprint_eq]
    change h₀ + (bSum + bcChunk + fSum) = h₀ + bSum + bcChunk + fSum
    simp only [add_assoc]
  have hDtorBC : (inhLTS H hWF fieldOffset initVal).Tr (h₀ + bSum + bcChunk)
      (.consumeBasesConstructed S addr) (h₀ + bSum) :=
    consumeRel_add_right (h₀ + bSum) bcChunk
  have hDtorBases := dtorBasesTrace_mtr H hWF fieldOffset initVal S addr (H.decl S).bases
    (fun _ h ↦ h) h₀
  have hDtor : (inhLTS H hWF fieldOffset initVal).MTr
      (h₀ + inheritanceFootprint H hWF fieldOffset initVal S addr)
      (inhDtorTrace H S addr) h₀ :=
    Cslib.LTS.MTr.stepL hDtorF (Cslib.LTS.MTr.stepL hDtorBC hDtorBases)
  exact Cslib.LTS.MTr.comp _ hCtor hDtor

end InheritanceLifecycle

end Papers.arxiv_2212_13754

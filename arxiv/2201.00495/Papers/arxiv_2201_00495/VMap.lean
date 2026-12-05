module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kiselyov, Jeremy Yallop, "let (rec)
   insertion without Effects, Lights or Magic", arXiv:2201.00495,
   https://arxiv.org/abs/2201.00495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00495.VirtualBindings

import Mathlib.Data.Finset.Union

/-!
# Locus-Indexed Virtual-Binding Maps (`ℒ ↣ 𝒱'^X`, §3.1)

Formalizes the locus-indexed virtual-binding map `VMap K D C := DMap Loc (VTable K D C)` and its
operations (`empty`, `singleton`, `lookupOrEmpty`, `modify`, `merge`, `map`) together with their
ω-Scott-continuity proofs from Kiselyov & Yallop,
*let (rec) insertion without Effects, Lights or Magic* (`arXiv:2201.00495`), §3.1.

## Main definitions

* `VMap K D C`: locus-indexed virtual-binding map `ℒ ↣ 𝒱'^X` (§3.1 L725, L738).
* `VMap.lookupOrEmpty`, `VMap.modify`, `VMap.merge`, `VMap.map`: operations on locus maps.

## Main results

* `VMap.merge_ωScottContinuous`: pointwise merging of locus maps is ω-Scott-continuous.
* `VMap.lookupOrEmpty_ωScottContinuous`: lookup at a fixed locus is ω-Scott-continuous.
* `VMap.map_ωScottContinuous`: functorial map on deferred slots is ω-Scott-continuous.
-/

public section

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

universe u v w

/-- Locus-indexed virtual-binding map `ℒ ↣ 𝒱'^X` (§3.1, L725, L738). -/
public abbrev VMap (K : Type u) (D : Type v) (C : Type w) : Type max u v w :=
  DMap Loc (VTable K D C)

/-- Empty locus-indexed virtual-binding map `∅`. -/
@[expose] public def VMap.empty {K : Type u} {D : Type v} {C : Type w} : VMap K D C :=
  DMap.empty

/-- Singleton locus map `{l ↦ v}`. -/
@[expose] public def VMap.singleton {K : Type u} {D : Type v} {C : Type w}
    (l : Loc) (v : VTable K D C) : VMap K D C :=
  DMap.singleton l v

@[simp] theorem VMap.lookup_empty {K : Type u} {D : Type v} {C : Type w} (l : Loc) :
    (VMap.empty : VMap K D C).lookup l = none := rfl

@[simp] theorem VMap.lookup_singleton_self {K : Type u} {D : Type v} {C : Type w}
    (l : Loc) (v : VTable K D C) : (VMap.singleton l v).lookup l = some v :=
  DMap.lookup_singleton_self l v

theorem VMap.lookup_singleton_ne {K : Type u} {D : Type v} {C : Type w}
    {l l' : Loc} (h : l' ≠ l) (v : VTable K D C) : (VMap.singleton l v).lookup l' = none :=
  DMap.lookup_singleton_ne h v

theorem VMap.lookup_singleton_eq {K : Type u} {D : Type v} {C : Type w}
    (l l' : Loc) (v : VTable K D C) :
    (VMap.singleton l v).lookup l' = if l' = l then some v else none :=
  DMap.lookup_singleton_eq l l' v

@[simp] theorem VMap.erase_singleton_self {K : Type u} {D : Type v} {C : Type w}
    (l : Loc) (v : VTable K D C) : (VMap.singleton l v).erase l = DMap.empty :=
  DMap.erase_singleton_self l v

/-- Lookup `ν(l)`, defaulting to `VTable.empty` if `l ∉ dom ν` (§3.1, L740–741). -/
@[expose] public def VMap.lookupOrEmpty {K : Type u} {D : Type v} {C : Type w}
    (ν : VMap K D C) (l : Loc) : VTable K D C :=
  (ν.lookup l).getD VTable.empty

/-- Evaluation equation for `VMap.lookupOrEmpty`. -/
theorem VMap.lookupOrEmpty_eq {K : Type u} {D : Type v} {C : Type w}
    (ν : VMap K D C) (l : Loc) : VMap.lookupOrEmpty ν l = (ν.lookup l).getD VTable.empty := rfl

@[simp] theorem VMap.lookupOrEmpty_empty {K : Type u} {D : Type v} {C : Type w} (l : Loc) :
    VMap.lookupOrEmpty (DMap.empty : VMap K D C) l = VTable.empty := rfl

@[simp] theorem VMap.lookupOrEmpty_vmapEmpty {K : Type u} {D : Type v} {C : Type w} (l : Loc) :
    VMap.lookupOrEmpty (VMap.empty : VMap K D C) l = VTable.empty := rfl

@[simp] theorem VMap.lookupOrEmpty_singleton_self {K : Type u} {D : Type v} {C : Type w}
    (l : Loc) (v : VTable K D C) : VMap.lookupOrEmpty (VMap.singleton l v) l = v := by
  simp [VMap.lookupOrEmpty]

theorem VMap.lookupOrEmpty_singleton_ne {K : Type u} {D : Type v} {C : Type w}
    {l l' : Loc} (h : l' ≠ l) (v : VTable K D C) :
    VMap.lookupOrEmpty (VMap.singleton l v) l' = VTable.empty := by
  simp [VMap.lookupOrEmpty, VMap.lookup_singleton_ne h]

/-- Modify the virtual-binding table at locus `l` by update function `u` (§2.1 L476, §3.1 L792). -/
@[expose] public def VMap.modify {K : Type u} {D : Type v} {C : Type w}
    (ν : VMap K D C) (l : Loc) (u : VTable K D C → VTable K D C) : VMap K D C :=
  ν.insert l (u (VMap.lookupOrEmpty ν l))

/-- Evaluation equation for `VMap.modify`. -/
theorem VMap.modify_eq {K : Type u} {D : Type v} {C : Type w}
    (ν : VMap K D C) (l : Loc) (u : VTable K D C → VTable K D C) :
    VMap.modify ν l u = ν.insert l (u (VMap.lookupOrEmpty ν l)) := rfl

/-- Merge two locus-indexed virtual-binding maps pointwise via `VTable.mergeTable`
(§3.1, L872–876). -/
@[expose] public def VMap.merge {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (ν₁ ν₂ : VMap K D C) : VMap K D C where
  toFun l :=
    match ν₁.lookup l, ν₂.lookup l with
    | some v₁, some v₂ => some (v₁.mergeTable v₂)
    | some v₁, none => some v₁
    | none, some v₂ => some v₂
    | none, none => none
  dom := ν₁.dom ∪ ν₂.dom
  mem_dom l := by
    simp only [Finset.mem_union, ν₁.mem_dom, ν₂.mem_dom]
    change (ν₁.lookup l).isSome ∨ (ν₂.lookup l).isSome ↔ _
    cases ν₁.lookup l <;> cases ν₂.lookup l <;> simp

/-- Pointwise lookup equation for `VMap.merge`. -/
theorem VMap.lookup_merge {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (ν₁ ν₂ : VMap K D C) (l : Loc) :
    (VMap.merge ν₁ ν₂).lookup l =
      match ν₁.lookup l, ν₂.lookup l with
      | some v₁, some v₂ => some (v₁.mergeTable v₂)
      | some v₁, none => some v₁
      | none, some v₂ => some v₂
      | none, none => none := rfl

@[simp]
theorem VMap.merge_empty_left {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (ν : VMap K D C) : VMap.merge VMap.empty ν = ν := by
  apply DMap.ext_lookup; intro l
  change (match (VMap.empty : VMap K D C).lookup l, ν.lookup l with
    | some v₁, some v₂ => some (v₁.mergeTable v₂)
    | some v₁, none => some v₁
    | none, some v₂ => some v₂
    | none, none => none) = ν.lookup l
  cases ν.lookup l <;> rfl

@[simp]
theorem VMap.merge_empty_right {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (ν : VMap K D C) : VMap.merge ν VMap.empty = ν := by
  apply DMap.ext_lookup; intro l
  change (match ν.lookup l, (VMap.empty : VMap K D C).lookup l with
    | some v₁, some v₂ => some (v₁.mergeTable v₂)
    | some v₁, none => some v₁
    | none, some v₂ => some v₂
    | none, none => none) = ν.lookup l
  cases ν.lookup l <;> rfl

/-- Map a function across all deferred (`inr`) slots of a `VMap`. -/
@[expose] public def VMap.map {K : Type u} {D : Type v} {C : Type w} {C' : Type*}
    (f : C → C') (ν : VMap K D C) : VMap K D C' :=
  DMap.map (VTable.map f) ν

@[simp] theorem VMap.lookup_map {K : Type u} {D : Type v} {C : Type w} {C' : Type*}
    (f : C → C') (ν : VMap K D C) (l : Loc) :
    (VMap.map f ν).lookup l = (ν.lookup l).map (VTable.map f) := rfl

@[simp]
theorem VMap.map_id {K : Type u} {D : Type v} {C : Type w} (ν : VMap K D C) :
    VMap.map id ν = ν := by
  unfold VMap.map
  have : (VTable.map (K := K) (D := D) (id : C → C)) = id := funext VTable.map_id
  rw [this, DMap.map_id]

theorem VMap.map_comp {K : Type u} {D : Type v} {C : Type w} {C' : Type*} {C'' : Type*}
    (g : C' → C'') (f : C → C') (ν : VMap K D C) :
    VMap.map g (VMap.map f ν) = VMap.map (g ∘ f) ν := by
  unfold VMap.map
  rw [DMap.map_comp]
  congr 1; funext v; exact VTable.map_comp g f v

theorem VMap.map_ωScottContinuous {K : Type u} {D : Type v} {C : Type w} {C' : Type*}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] [OmegaCompletePartialOrder C']
    {f : C → C'} (hf : ωScottContinuous f) :
    ωScottContinuous (VMap.map f : VMap K D C → VMap K D C') :=
  DMap.map_ωScottContinuous (VTable.map_ωScottContinuous hf)

/-- `VMap.merge` is ω-Scott-continuous in `(ν₁, ν₂)` jointly. -/
theorem VMap.merge_ωScottContinuous {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] :
    ωScottContinuous (fun p : VMap K D C × VMap K D C => VMap.merge p.1 p.2) := by
  have hmono : Monotone (fun p : VMap K D C × VMap K D C => VMap.merge p.1 p.2) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    refine ⟨by change a₁.dom ∪ b₁.dom = a₂.dom ∪ b₂.dom; rw [ha.1, hb.1], fun l v₁ v₂ h1 h2 => ?_⟩
    have hdomA : (a₁.lookup l).isSome ↔ (a₂.lookup l).isSome := by
      change (a₁.toFun l).isSome ↔ (a₂.toFun l).isSome
      rw [← a₁.mem_dom, ← a₂.mem_dom, ha.1]
    have hdomB : (b₁.lookup l).isSome ↔ (b₂.lookup l).isSome := by
      change (b₁.toFun l).isSome ↔ (b₂.toFun l).isSome
      rw [← b₁.mem_dom, ← b₂.mem_dom, hb.1]
    change (match a₁.lookup l, b₁.lookup l with
      | some x, some y => some (x.mergeTable y)
      | some x, none => some x
      | none, some y => some y
      | none, none => none) = some v₁ at h1
    change (match a₂.lookup l, b₂.lookup l with
      | some x, some y => some (x.mergeTable y)
      | some x, none => some x
      | none, some y => some y
      | none, none => none) = some v₂ at h2
    cases ha1 : a₁.lookup l with
    | none =>
      have ha2 : a₂.lookup l = none := by
        cases h : a₂.lookup l with
        | none => rfl
        | some _ => simp [ha1, h] at hdomA
      cases hb1 : b₁.lookup l with
      | none => simp [ha1, hb1] at h1
      | some y₁ =>
        cases hb2 : b₂.lookup l with
        | none => simp [hb1, hb2] at hdomB
        | some y₂ =>
          simp only [ha1, hb1, Option.some.injEq] at h1
          simp only [ha2, hb2, Option.some.injEq] at h2
          subst h1; subst h2; exact hb.2 l y₁ y₂ hb1 hb2
    | some x₁ =>
      cases ha2 : a₂.lookup l with
      | none => simp [ha1, ha2] at hdomA
      | some x₂ =>
        cases hb1 : b₁.lookup l with
        | none =>
          have hb2 : b₂.lookup l = none := by
            cases h : b₂.lookup l with
            | none => rfl
            | some _ => simp [hb1, h] at hdomB
          simp only [ha1, hb1, Option.some.injEq] at h1
          simp only [ha2, hb2, Option.some.injEq] at h2
          subst h1; subst h2; exact ha.2 l x₁ x₂ ha1 ha2
        | some y₁ =>
          cases hb2 : b₂.lookup l with
          | none => simp [hb1, hb2] at hdomB
          | some y₂ =>
            simp only [ha1, hb1, Option.some.injEq] at h1
            simp only [ha2, hb2, Option.some.injEq] at h2
            subst h1; subst h2
            exact (VTable.mergeTable_ωScottContinuous).monotone
              (show (x₁, y₁) ≤ (x₂, y₂) from ⟨ha.2 l x₁ x₂ ha1 ha2, hb.2 l y₁ y₂ hb1 hb2⟩)
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  apply DMap.ext_lookup
  intro l
  let aC := c.map OrderHom.fst
  let bC := c.map OrderHom.snd
  let mC := c.map ⟨fun p : VMap K D C × VMap K D C => VMap.merge p.1 p.2, hmono⟩
  change (VMap.merge (ωSup aC) (ωSup bC)).lookup l = (ωSup mC).lookup l
  by_cases ha0 : l ∈ (aC 0).dom <;> by_cases hb0 : l ∈ (bC 0).dom
  · have hm0 : l ∈ (mC 0).dom := Finset.mem_union_left _ ha0
    rw [VMap.lookup_merge, DMap.lookup_ωSup_of_mem mC hm0,
      DMap.lookup_ωSup_of_mem aC ha0, DMap.lookup_ωSup_of_mem bC hb0]
    simp only [Option.some.injEq]
    have hmt := (VTable.mergeTable_ωScottContinuous (K := K) (D := D) (C := C)).map_ωSup
      ((DMap.chainAt aC l ha0).zip (DMap.chainAt bC l hb0))
    rw [Prod.ωSup_zip] at hmt
    rw [hmt]; apply congrArg ωSup; apply Chain.ext; funext i
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp
      (((aC i).mem_dom l).mp ((aC.monotone (Nat.zero_le i)).1 ▸ ha0))
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp
      (((bC i).mem_dom l).mp ((bC.monotone (Nat.zero_le i)).1 ▸ hb0))
    change (DMap.chainAt aC l ha0 i).mergeTable (DMap.chainAt bC l hb0 i) = DMap.chainAt mC l hm0 i
    rw [DMap.chainAt_eq_of_lookup aC l ha0 i hva, DMap.chainAt_eq_of_lookup bC l hb0 i hvb]
    exact (DMap.chainAt_eq_of_lookup mC l hm0 i (by
      change (VMap.merge (aC i) (bC i)).lookup l = some (va.mergeTable vb)
      rw [VMap.lookup_merge, show (aC i).lookup l = some va from hva,
        show (bC i).lookup l = some vb from hvb])).symm
  · have hm0 : l ∈ (mC 0).dom := Finset.mem_union_left _ ha0
    rw [VMap.lookup_merge, DMap.lookup_ωSup_of_mem mC hm0,
      DMap.lookup_ωSup_of_mem aC ha0, DMap.lookup_ωSup_of_not_mem bC hb0]
    simp only [Option.some.injEq]; apply congrArg ωSup; apply Chain.ext; funext i
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp
      (((aC i).mem_dom l).mp ((aC.monotone (Nat.zero_le i)).1 ▸ ha0))
    have hbi : (bC i).lookup l = none := by
      cases h : (bC i).toFun l with
      | none => exact h
      | some _ =>
        exact absurd ((bC.monotone (Nat.zero_le i)).1 ▸ ((bC i).mem_dom l).mpr (by simp [h])) hb0
    rw [DMap.chainAt_eq_of_lookup aC l ha0 i hva]
    exact (DMap.chainAt_eq_of_lookup mC l hm0 i (by
      change (VMap.merge (aC i) (bC i)).lookup l = some va
      rw [VMap.lookup_merge, show (aC i).lookup l = some va from hva, hbi])).symm
  · have hm0 : l ∈ (mC 0).dom := Finset.mem_union_right _ hb0
    rw [VMap.lookup_merge, DMap.lookup_ωSup_of_mem mC hm0,
      DMap.lookup_ωSup_of_not_mem aC ha0, DMap.lookup_ωSup_of_mem bC hb0]
    simp only [Option.some.injEq]; apply congrArg ωSup; apply Chain.ext; funext i
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp
      (((bC i).mem_dom l).mp ((bC.monotone (Nat.zero_le i)).1 ▸ hb0))
    have hai : (aC i).lookup l = none := by
      cases h : (aC i).toFun l with
      | none => exact h
      | some _ =>
        exact absurd ((aC.monotone (Nat.zero_le i)).1 ▸ ((aC i).mem_dom l).mpr (by simp [h])) ha0
    rw [DMap.chainAt_eq_of_lookup bC l hb0 i hvb]
    exact (DMap.chainAt_eq_of_lookup mC l hm0 i (by
      change (VMap.merge (aC i) (bC i)).lookup l = some vb
      rw [VMap.lookup_merge, hai, show (bC i).lookup l = some vb from hvb])).symm
  · have hm0 : l ∉ (mC 0).dom := by
      change l ∉ (aC 0).dom ∪ (bC 0).dom; simp [ha0, hb0]
    rw [VMap.lookup_merge, DMap.lookup_ωSup_of_not_mem mC hm0,
      DMap.lookup_ωSup_of_not_mem aC ha0, DMap.lookup_ωSup_of_not_mem bC hb0]

/-- `VMap.lookupOrEmpty` at a fixed locus `l` is ω-Scott-continuous. -/
theorem VMap.lookupOrEmpty_ωScottContinuous {K : Type u} {D : Type v} {C : Type w}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] (l : Loc) :
    ωScottContinuous (fun ν : VMap K D C => VMap.lookupOrEmpty ν l) := by
  have hmono : Monotone (fun ν : VMap K D C => VMap.lookupOrEmpty ν l) := by
    intro ν₁ ν₂ h
    change (ν₁.lookup l).getD VTable.empty ≤ (ν₂.lookup l).getD VTable.empty
    cases h1 : ν₁.lookup l with
    | some v₁ =>
      have h2is := (ν₂.mem_dom l).mp
        (h.1 ▸ (ν₁.mem_dom l).mpr (by change (ν₁.lookup l).isSome; simp [h1]))
      obtain ⟨v₂, h2⟩ := Option.isSome_iff_exists.mp h2is
      rw [show ν₂.lookup l = some v₂ from h2]
      exact h.2 l v₁ v₂ h1 h2
    | none =>
      cases h2 : ν₂.lookup l with
      | none => exact le_rfl
      | some v₂ =>
        exact absurd
          ((ν₁.mem_dom l).mp (h.1.symm ▸ (ν₂.mem_dom l).mpr
            (by change (ν₂.lookup l).isSome; simp [h2])))
          (by change ¬(ν₁.lookup l).isSome; simp [h1])
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  unfold VMap.lookupOrEmpty
  by_cases hl : l ∈ (c 0).dom
  · rw [DMap.lookup_ωSup_of_mem c hl]
    simp only [Option.getD_some]
    apply congrArg ωSup; apply Chain.ext; funext i
    have hi := ((c i).mem_dom l).mp ((c.monotone (Nat.zero_le i)).1 ▸ hl)
    obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp hi
    rw [DMap.chainAt_eq_of_lookup c l hl i hvi]
    change vi = ((c i).toFun l).getD VTable.empty
    rw [hvi]; rfl
  · rw [DMap.lookup_ωSup_of_not_mem c hl]
    simp only [Option.getD_none]
    apply le_antisymm
    · have h0 : (c 0).lookup l = none := by
        rw [← DMap.toFun_eq_lookup]
        cases h : (c 0).toFun l with
        | none => rfl
        | some v => exact absurd ((c 0).mem_dom l |>.mpr (by simp [h])) hl
      have hle0 := le_ωSup (c.map ⟨fun ν => VMap.lookupOrEmpty ν l, hmono⟩) 0
      simpa [VMap.lookupOrEmpty, h0] using hle0
    · apply ωSup_le; intro i
      have hi : (c i).toFun l = none := by
        cases h : (c i).toFun l with
        | none => rfl
        | some v =>
          exact absurd ((c.monotone (Nat.zero_le i)).1 ▸ ((c i).mem_dom l |>.mpr (by simp [h]))) hl
      change ((c i).toFun l).getD VTable.empty ≤ VTable.empty
      rw [hi]; exact le_rfl

end Papers.arxiv_2201_00495

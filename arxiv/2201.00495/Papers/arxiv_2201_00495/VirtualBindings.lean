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

public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2201_00495.Domain
public import Papers.arxiv_2201_00495.Syntax

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Virtual-Binding Tables, Topological Ordering, and Merging (§3.1–3.2)

Formalizes the virtual-binding structures `ℬ'^X` and `𝒱'^X` together with `addb`, `addClass`,
`ordered`, `mergeTable`, and their preorder, topological-ordering, and ω-Scott-continuity
properties from Kiselyov & Yallop,
*let (rec) insertion without Effects, Lights or Magic* (`arXiv:2201.00495`), §§3.1–3.2.

## Main definitions

* `VClass D C`: equivalence class `⟨n, rhs, n̄⟩ ∈ ℬ'^X` (§3.1 L729, §3.2 L1056).
* `VTable K D C`: per-locus virtual-binding table `⟨R, b⟩ ∈ 𝒱'^X` (§3.1 L727), with
  `addb`, `addClass`, `orderedKeys`, `ordered`, and `mergeTable`.

## Main results

* `VTable.addb_isLinearOrder`, `VTable.addClass_isLinearOrder`,
  `VTable.mergeTable_isLinearOrder`: `addb` and `merge` preserve the linear-order invariant.
* `VTable.orderedKeys_respects_rel`, `VTable.orderedKeys_isTopologicalOrder`: `ordered`
  produces a deterministic topological ordering consistent with `R` (matching
  `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`).
* `VTable.addClass_ωScottContinuous`, `VTable.addb_ωScottContinuous`,
  `VTable.mergeTable_ωScottContinuous`: ω-Scott-continuity of all virtual-binding table operations.
-/

public section

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

universe u v w

/-! ### Virtual-Binding Equivalence Classes `VClass` (`ℬ'^X`) -/

/-- One equivalence class of virtual bindings `⟨n, rhs, n̄⟩ ∈ ℬ'^X` (§3.1 L729, §3.2 L1056). -/
@[ext]
structure VClass (D : Type u) (C : Type v) : Type max u v where
  /-- Representative bound variable name `n`. -/
  name : Name
  /-- Canonical code denotation (`inl d`) or deferred generator approximation (`inr c`). -/
  rhs : D ⊕ C
  /-- Equivalent variable names `n̄` to be substituted with `name`. -/
  aliases : Finset Name

/-- Whether a virtual-binding class is canonical (`Sum.inl`, §3.2 L1094). -/
@[expose] public def VClass.isCanonical {D : Type u} {C : Type v} (cls : VClass D C) : Bool :=
  cls.rhs.isLeft

/-- Map a function across the deferred (`inr`) slot of a `VClass`. -/
@[expose] public def VClass.map {D : Type u} {C : Type v} {C' : Type w}
    (f : C → C') (cls : VClass D C) : VClass D C' where
  name := cls.name
  rhs := cls.rhs.map id f
  aliases := cls.aliases

@[simp] theorem VClass.map_name {D : Type u} {C : Type v} {C' : Type w}
    (f : C → C') (cls : VClass D C) : (cls.map f).name = cls.name := rfl
@[simp] theorem VClass.map_rhs {D : Type u} {C : Type v} {C' : Type w}
    (f : C → C') (cls : VClass D C) : (cls.map f).rhs = cls.rhs.map id f := rfl
@[simp] theorem VClass.map_aliases {D : Type u} {C : Type v} {C' : Type w}
    (f : C → C') (cls : VClass D C) : (cls.map f).aliases = cls.aliases := rfl

@[simp]
theorem VClass.map_id {D : Type u} {C : Type v} (cls : VClass D C) :
    cls.map id = cls := by
  cases cls with | mk n r ns => cases r <;> rfl

theorem VClass.map_comp {D : Type u} {C : Type v} {C' : Type w} {C'' : Type*}
    (g : C' → C'') (f : C → C') (cls : VClass D C) :
    (cls.map f).map g = cls.map (g ∘ f) := by
  cases cls with | mk n r ns => cases r <;> rfl

/-- Extract the canonical `inl` payload of a `VClass` when `rhs.isLeft = true`. -/
@[expose] public def VClass.getInl {D : Type u} {C : Type v} (cls : VClass D C)
    (h : cls.rhs.isLeft = true) : D :=
  match hr : cls.rhs with
  | .inl d => d
  | .inr _ => absurd (by simp [hr] : cls.rhs.isLeft = false) (by rw [h]; decide)

/-- Extract the deferred `inr` payload of a `VClass` when `rhs.isLeft = false`. -/
@[expose] public def VClass.getInr {D : Type u} {C : Type v} (cls : VClass D C)
    (h : cls.rhs.isLeft = false) : C :=
  match hr : cls.rhs with
  | .inr c => c
  | .inl _ => absurd (by simp [hr] : cls.rhs.isLeft = true) (by rw [h]; decide)

theorem VClass.getInl_eq_of_eq {D : Type u} {C : Type v} {cls : VClass D C} {d : D}
    (hr : cls.rhs = .inl d) {h : cls.rhs.isLeft = true} : cls.getInl h = d := by
  unfold VClass.getInl
  split
  · rename_i d' h'; rw [hr] at h'; cases h'; rfl
  · rename_i _ h'; rw [hr] at h'; cases h'

theorem VClass.getInr_eq_of_eq {D : Type u} {C : Type v} {cls : VClass D C} {c : C}
    (hr : cls.rhs = .inr c) {h : cls.rhs.isLeft = false} : cls.getInr h = c := by
  unfold VClass.getInr
  split
  · rename_i c' h'; rw [hr] at h'; cases h'; rfl
  · rename_i _ h'; rw [hr] at h'; cases h'

/-- Componentwise partial order on `VClass D C`. -/
@[expose] public def VClass.le {D : Type u} {C : Type v} [PartialOrder D] [PartialOrder C]
    (a b : VClass D C) : Prop :=
  a.name = b.name ∧ a.aliases = b.aliases ∧
    match a.rhs, b.rhs with
    | .inl d₁, .inl d₂ => d₁ ≤ d₂
    | .inr c₁, .inr c₂ => c₁ ≤ c₂
    | _, _ => False

instance instPartialOrderVClass {D : Type u} {C : Type v}
    [PartialOrder D] [PartialOrder C] : PartialOrder (VClass D C) where
  le := VClass.le
  le_refl a := by
    refine ⟨rfl, rfl, ?_⟩
    cases a.rhs <;> exact le_rfl
  le_trans a b c hab hbc := by
    refine ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, ?_⟩
    have h1 := hab.2.2; have h2 := hbc.2.2
    cases ha : a.rhs <;> cases hb : b.rhs <;> cases hc : c.rhs <;>
      rw [ha, hb] at h1 <;> rw [hb, hc] at h2
    · exact le_trans h1 h2
    · exact False.elim h2
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h2
    · exact le_trans h1 h2
  le_antisymm a b hab hba := by
    apply VClass.ext hab.1 _ hab.2.1
    have h1 := hab.2.2; have h2 := hba.2.2
    cases ha : a.rhs <;> cases hb : b.rhs <;> rw [ha, hb] at h1 <;> rw [hb, ha] at h2
    · exact congrArg Sum.inl (le_antisymm h1 h2)
    · exact False.elim h1
    · exact False.elim h1
    · exact congrArg Sum.inr (le_antisymm h1 h2)

theorem VClass.isLeft_eq_of_le {D : Type u} {C : Type v} [PartialOrder D] [PartialOrder C]
    {a b : VClass D C} (h : a ≤ b) : a.rhs.isLeft = b.rhs.isLeft := by
  have hr := h.2.2
  cases ha : a.rhs <;> cases hb : b.rhs <;> rw [ha, hb] at hr
  · rfl
  · exact False.elim hr
  · exact False.elim hr
  · rfl

theorem VClass.getInl_le_of_le {D : Type u} {C : Type v} [PartialOrder D] [PartialOrder C]
    {a b : VClass D C} (h : a ≤ b) (ha : a.rhs.isLeft = true) (hb : b.rhs.isLeft = true) :
    a.getInl ha ≤ b.getInl hb := by
  have hr := h.2.2
  cases har : a.rhs with
  | inr _ => simp [har] at ha
  | inl da =>
    cases hbr : b.rhs with
    | inr _ => simp [hbr] at hb
    | inl db =>
      rw [VClass.getInl_eq_of_eq har, VClass.getInl_eq_of_eq hbr]
      rw [har, hbr] at hr; exact hr

theorem VClass.getInr_le_of_le {D : Type u} {C : Type v} [PartialOrder D] [PartialOrder C]
    {a b : VClass D C} (h : a ≤ b) (ha : a.rhs.isLeft = false) (hb : b.rhs.isLeft = false) :
    a.getInr ha ≤ b.getInr hb := by
  have hr := h.2.2
  cases har : a.rhs with
  | inl _ => simp [har] at ha
  | inr ca =>
    cases hbr : b.rhs with
    | inl _ => simp [hbr] at hb
    | inr cb =>
      rw [VClass.getInr_eq_of_eq har, VClass.getInr_eq_of_eq hbr]
      rw [har, hbr] at hr; exact hr

/-- Extract the `D`-chain from a canonical `VClass` chain. -/
@[expose] public def VClass.chainInl {D : Type u} {C : Type v} [PartialOrder D] [PartialOrder C]
    (c : Chain (VClass D C)) (h₀ : (c 0).rhs.isLeft = true) : Chain D where
  toFun i :=
    (c i).getInl ((VClass.isLeft_eq_of_le (c.monotone (Nat.zero_le i))).symm.trans h₀)
  monotone' _ _ hij := VClass.getInl_le_of_le (c.monotone hij) _ _

/-- Extract the `C`-chain from a deferred `VClass` chain. -/
@[expose] public def VClass.chainInr {D : Type u} {C : Type v} [PartialOrder D] [PartialOrder C]
    (c : Chain (VClass D C)) (h₀ : (c 0).rhs.isLeft = false) : Chain C where
  toFun i :=
    (c i).getInr ((VClass.isLeft_eq_of_le (c.monotone (Nat.zero_le i))).symm.trans h₀)
  monotone' _ _ hij := VClass.getInr_le_of_le (c.monotone hij) _ _

/-- Componentwise ω-supremum on `VClass D C`. -/
noncomputable def VClass.ωSupImpl {D : Type u} {C : Type v}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C]
    (c : Chain (VClass D C)) : VClass D C where
  name := (c 0).name
  rhs :=
    if h : (c 0).rhs.isLeft = true then .inl (ωSup (VClass.chainInl c h))
    else .inr (ωSup (VClass.chainInr c (Bool.eq_false_iff.mpr h)))
  aliases := (c 0).aliases

noncomputable instance instOmegaCompletePartialOrderVClass {D : Type u} {C : Type v}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] :
    OmegaCompletePartialOrder (VClass D C) where
  ωSup := VClass.ωSupImpl
  le_ωSup c i := by
    have h0i : c 0 ≤ c i := c.monotone (Nat.zero_le i)
    refine ⟨h0i.1.symm, h0i.2.1.symm, ?_⟩
    simp only [VClass.ωSupImpl]
    split_ifs with h
    · have hi : (c i).rhs.isLeft = true := (VClass.isLeft_eq_of_le h0i).symm.trans h
      cases hir : (c i).rhs with
      | inr _ => simp [hir] at hi
      | inl d =>
        have hch : VClass.chainInl c h i = d := VClass.getInl_eq_of_eq (h := hi) hir
        rw [← hch]; exact le_ωSup (VClass.chainInl c h) i
    · have h0f : (c 0).rhs.isLeft = false := Bool.eq_false_iff.mpr h
      have hi : (c i).rhs.isLeft = false := (VClass.isLeft_eq_of_le h0i).symm.trans h0f
      cases hir : (c i).rhs with
      | inl _ => simp [hir] at hi
      | inr v =>
        have hch : VClass.chainInr c h0f i = v := VClass.getInr_eq_of_eq (h := hi) hir
        rw [← hch]; exact le_ωSup (VClass.chainInr c h0f) i
  ωSup_le c x hx := by
    have h0 : c 0 ≤ x := hx 0
    refine ⟨h0.1, h0.2.1, ?_⟩
    simp only [VClass.ωSupImpl]
    split_ifs with h
    · have hxl : x.rhs.isLeft = true := (VClass.isLeft_eq_of_le h0).symm.trans h
      cases hxr : x.rhs with
      | inr _ => simp [hxr] at hxl
      | inl dx =>
        apply ωSup_le; intro i
        have hi : (c i).rhs.isLeft = true :=
          (VClass.isLeft_eq_of_le (c.monotone (Nat.zero_le i))).symm.trans h
        have hle := VClass.getInl_le_of_le (hx i) hi hxl
        rw [VClass.getInl_eq_of_eq hxr] at hle
        exact hle
    · have h0f : (c 0).rhs.isLeft = false := Bool.eq_false_iff.mpr h
      have hxl : x.rhs.isLeft = false := (VClass.isLeft_eq_of_le h0).symm.trans h0f
      cases hxr : x.rhs with
      | inl _ => simp [hxr] at hxl
      | inr cx =>
        apply ωSup_le; intro i
        have hi : (c i).rhs.isLeft = false :=
          (VClass.isLeft_eq_of_le (c.monotone (Nat.zero_le i))).symm.trans h0f
        have hle := VClass.getInr_le_of_le (hx i) hi hxl
        rw [VClass.getInr_eq_of_eq hxr] at hle
        exact hle

theorem VClass.rhs_ωSup_inl {D : Type u} {C : Type v}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C]
    (c : Chain (VClass D C)) (h : (c 0).rhs.isLeft = true) :
    (ωSup c).rhs = .inl (ωSup (VClass.chainInl c h)) := by
  change (VClass.ωSupImpl c).rhs = _
  simp [VClass.ωSupImpl, h]

theorem VClass.rhs_ωSup_inr {D : Type u} {C : Type v}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C]
    (c : Chain (VClass D C)) (h : (c 0).rhs.isLeft = false) :
    (ωSup c).rhs = .inr (ωSup (VClass.chainInr c h)) := by
  change (VClass.ωSupImpl c).rhs = _
  simp [VClass.ωSupImpl, h]

/-- `VClass.map f` is ω-Scott-continuous whenever `f` is ω-Scott-continuous. -/
theorem VClass.map_ωScottContinuous {D : Type u} {C : Type v} {C' : Type w}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] [OmegaCompletePartialOrder C']
    {f : C → C'} (hf : ωScottContinuous f) :
    ωScottContinuous (VClass.map f : VClass D C → VClass D C') := by
  have hmono : Monotone (VClass.map f : VClass D C → VClass D C') := by
    intro a b hab
    refine ⟨hab.1, hab.2.1, ?_⟩
    have hr := hab.2.2
    cases ha : a.rhs <;> cases hb : b.rhs <;>
      rw [ha, hb] at hr <;> simp only [VClass.map, ha, hb, Sum.map_inl, Sum.map_inr, id_eq]
    · exact hr
    · exact False.elim hr
    · exact False.elim hr
    · exact hf.monotone hr
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let outC : Chain (VClass D C') := c.map ⟨VClass.map f, hmono⟩
  apply VClass.ext
  · rfl
  · change ((ωSup c).rhs).map id f = (ωSup outC).rhs
    by_cases h : (c 0).rhs.isLeft = true
    · have hout : (outC 0).rhs.isLeft = true := by
        change ((c 0).rhs.map id f).isLeft = true
        cases hr : (c 0).rhs <;> simp_all
      rw [VClass.rhs_ωSup_inl c h, VClass.rhs_ωSup_inl outC hout]
      simp only [Sum.map_inl, id_eq, Sum.inl.injEq]
      apply congrArg ωSup; ext i
      have hi : (c i).rhs.isLeft = true :=
        (VClass.isLeft_eq_of_le (c.monotone (Nat.zero_le i))).symm.trans h
      cases hir : (c i).rhs with
      | inr _ => simp [hir] at hi
      | inl di =>
        have hi' : (outC i).rhs = .inl di := by
          change ((c i).rhs).map id f = .inl di; rw [hir]; rfl
        have hiOut : (outC i).rhs.isLeft = true := by simp [hi']
        change (c i).getInl hi = (outC i).getInl hiOut
        rw [VClass.getInl_eq_of_eq (h := hi) hir, VClass.getInl_eq_of_eq (h := hiOut) hi']
    · have hf0 : (c 0).rhs.isLeft = false := Bool.eq_false_iff.mpr h
      have hout : (outC 0).rhs.isLeft = false := by
        change ((c 0).rhs.map id f).isLeft = false
        cases hr : (c 0).rhs <;> simp_all
      rw [VClass.rhs_ωSup_inr c hf0, VClass.rhs_ωSup_inr outC hout]
      simp only [Sum.map_inr, Sum.inr.injEq, hf.map_ωSup]
      apply congrArg ωSup; ext i
      have hi : (c i).rhs.isLeft = false :=
        (VClass.isLeft_eq_of_le (c.monotone (Nat.zero_le i))).symm.trans hf0
      cases hir : (c i).rhs with
      | inl _ => simp [hir] at hi
      | inr ci =>
        have hi' : (outC i).rhs = .inr (f ci) := by
          change ((c i).rhs).map id f = .inr (f ci); rw [hir]; rfl
        have hiOut : (outC i).rhs.isLeft = false := by simp [hi']
        change f ((c i).getInr hi) = (outC i).getInr hiOut
        rw [VClass.getInr_eq_of_eq (h := hi) hir, VClass.getInr_eq_of_eq (h := hiOut) hi']
  · rfl

/-! ### Per-Locus Virtual-Binding Tables `VTable` (`𝒱'^X`) -/

/-- Per-locus virtual-binding table `⟨R, b⟩ ∈ 𝒱'^X` (§3.1 L727). -/
@[ext]
structure VTable (K : Type u) (D : Type v) (C : Type w) : Type max u v w where
  /-- Dependency preorder `R ⊆ 𝒦 × 𝒦`. -/
  rel : Finset (K × K)
  /-- Equivalence classes indexed by memoization key `b : 𝒦 ↣ ℬ'^X`. -/
  binds : DMap K (VClass D C)

/-- Empty virtual-binding table `⟨∅, ∅⟩`. -/
@[expose] public def VTable.empty {K : Type u} {D : Type v} {C : Type w} : VTable K D C :=
  ⟨∅, DMap.empty⟩

@[simp] theorem VTable.rel_empty {K : Type u} {D : Type v} {C : Type w} :
    (VTable.empty : VTable K D C).rel = ∅ := rfl
@[simp] theorem VTable.binds_empty {K : Type u} {D : Type v} {C : Type w} :
    (VTable.empty : VTable K D C).binds = DMap.empty := rfl

/-- Map a function across all deferred (`inr`) slots of a `VTable`. -/
@[expose] public def VTable.map {K : Type u} {D : Type v} {C : Type w} {C' : Type*}
    (f : C → C') (v : VTable K D C) : VTable K D C' where
  rel := v.rel
  binds := v.binds.map (VClass.map f)

@[simp] theorem VTable.rel_map {K : Type u} {D : Type v} {C : Type w} {C' : Type*}
    (f : C → C') (v : VTable K D C) : (v.map f).rel = v.rel := rfl
@[simp] theorem VTable.binds_map {K : Type u} {D : Type v} {C : Type w} {C' : Type*}
    (f : C → C') (v : VTable K D C) : (v.map f).binds = v.binds.map (VClass.map f) := rfl

@[simp]
theorem VTable.map_id {K : Type u} {D : Type v} {C : Type w} (v : VTable K D C) :
    v.map id = v := by
  apply VTable.ext
  · rfl
  · change v.binds.map (VClass.map id) = v.binds
    have : (VClass.map (D := D) (id : C → C)) = id := funext VClass.map_id
    rw [this, DMap.map_id]

theorem VTable.map_comp {K : Type u} {D : Type v} {C : Type w} {C' : Type*} {C'' : Type*}
    (g : C' → C'') (f : C → C') (v : VTable K D C) :
    (v.map f).map g = v.map (g ∘ f) := by
  apply VTable.ext
  · rfl
  · change (v.binds.map (VClass.map f)).map (VClass.map g) = v.binds.map (VClass.map (g ∘ f))
    rw [DMap.map_comp]
    congr 1; funext cls; exact VClass.map_comp g f cls

instance instPartialOrderVTable {K : Type u} {D : Type v} {C : Type w}
    [PartialOrder D] [PartialOrder C] : PartialOrder (VTable K D C) where
  le v₁ v₂ := v₁.rel = v₂.rel ∧ v₁.binds ≤ v₂.binds
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h12 h23 := ⟨h12.1.trans h23.1, le_trans h12.2 h23.2⟩
  le_antisymm _ _ h12 h21 := VTable.ext h12.1 (le_antisymm h12.2 h21.2)

/-- Projection `VTable.binds` as an `OrderHom`. -/
@[expose] public def VTable.bindsHom {K : Type u} {D : Type v} {C : Type w}
    [PartialOrder D] [PartialOrder C] : VTable K D C →o DMap K (VClass D C) where
  toFun := VTable.binds
  monotone' _ _ h := h.2

noncomputable instance instOmegaCompletePartialOrderVTable {K : Type u} {D : Type v}
    {C : Type w} [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] :
    OmegaCompletePartialOrder (VTable K D C) where
  ωSup c := ⟨(c 0).rel, ωSup (c.map VTable.bindsHom)⟩
  le_ωSup c i :=
    ⟨(c.monotone (Nat.zero_le i)).1.symm, le_ωSup (c.map VTable.bindsHom) i⟩
  ωSup_le c v hv :=
    ⟨(hv 0).1, ωSup_le (c.map VTable.bindsHom) v.binds (fun i => (hv i).2)⟩

/-- `VTable.map f` is ω-Scott-continuous whenever `f` is ω-Scott-continuous. -/
theorem VTable.map_ωScottContinuous {K : Type u} {D : Type v} {C : Type w} {C' : Type*}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] [OmegaCompletePartialOrder C']
    {f : C → C'} (hf : ωScottContinuous f) :
    ωScottContinuous (VTable.map f : VTable K D C → VTable K D C') := by
  have hbm := DMap.map_ωScottContinuous (α := K) (VClass.map_ωScottContinuous (D := D) hf)
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨fun _ _ hv => ⟨hv.1, hbm.monotone hv.2⟩, fun c => ?_⟩
  apply VTable.ext
  · rfl
  · change (ωSup (c.map VTable.bindsHom)).map (VClass.map f) = _
    rw [hbm.map_ωSup]
    congr 1

/-- Domain of the preorder relation `rel`. -/
@[expose] public def VTable.relDom {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (v : VTable K D C) : Finset K :=
  v.rel.image Prod.fst ∪ v.rel.image Prod.snd

/-- Expansion lemma for `VTable.relDom`. -/
theorem VTable.relDom_eq {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (v : VTable K D C) : v.relDom = v.rel.image Prod.fst ∪ v.rel.image Prod.snd := rfl

/-- `addb k ⟨n, rhs⟩ ⟨R, b⟩` (§3.1, L809–825). -/
@[expose] public def VTable.addb {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (k : K) (n : Name) (rhs : D ⊕ C) (v : VTable K D C) : VTable K D C :=
  match v.binds.lookup k with
  | some cls =>
      let aliases' := if n = cls.name then cls.aliases else insert n cls.aliases
      ⟨v.rel, v.binds.insert k ⟨cls.name, cls.rhs, aliases'⟩⟩
  | none =>
      let newPairs := insert (k, k) (v.relDom.image fun k' => (k', k))
      ⟨v.rel ∪ newPairs, v.binds.insert k ⟨n, rhs, ∅⟩⟩

/-- Semantic reduction of `VTable.addb` when key `k` is absent. -/
theorem VTable.addb_of_none {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} {k : K} (h : v.binds.lookup k = none) (n : Name) (rhs : D ⊕ C) :
    v.addb k n rhs =
      ⟨v.rel ∪ insert (k, k) (v.relDom.image fun k' => (k', k)),
       v.binds.insert k ⟨n, rhs, ∅⟩⟩ := by
  simp [VTable.addb, h]

/-- Semantic reduction of `VTable.addb` when key `k` is already bound to `cls`. -/
theorem VTable.addb_of_some {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} {k : K} {cls : VClass D C} (h : v.binds.lookup k = some cls)
    (n : Name) (rhs : D ⊕ C) :
    v.addb k n rhs =
      ⟨v.rel, v.binds.insert k
        ⟨cls.name, cls.rhs, if n = cls.name then cls.aliases else insert n cls.aliases⟩⟩ := by
  simp [VTable.addb, h]

/-- Add an entire virtual equivalence class `⟨n, rhs, aliases⟩` at key `k`, preserving all
equivalent alias names when merging virtual-binding tables (§3.1, L872–876). -/
@[expose] public def VTable.addClass {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (k : K) (cls : VClass D C) (v : VTable K D C) : VTable K D C :=
  match v.binds.lookup k with
  | some existing =>
      let extra := (insert cls.name cls.aliases).erase existing.name
      ⟨v.rel, v.binds.insert k ⟨existing.name, existing.rhs, existing.aliases ∪ extra⟩⟩
  | none =>
      let newPairs := insert (k, k) (v.relDom.image fun k' => (k', k))
      ⟨v.rel ∪ newPairs, v.binds.insert k ⟨cls.name, cls.rhs, cls.aliases.erase cls.name⟩⟩

/-- Semantic reduction of `VTable.addClass` when key `k` is absent. -/
theorem VTable.addClass_of_none {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} {k : K} (h : v.binds.lookup k = none) (cls : VClass D C) :
    v.addClass k cls =
      ⟨v.rel ∪ insert (k, k) (v.relDom.image fun k' => (k', k)),
       v.binds.insert k ⟨cls.name, cls.rhs, cls.aliases.erase cls.name⟩⟩ := by
  simp [VTable.addClass, h]

/-- Semantic reduction of `VTable.addClass` when key `k` is already bound to `existing`. -/
theorem VTable.addClass_of_some {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} {k : K} {existing : VClass D C} (h : v.binds.lookup k = some existing)
    (cls : VClass D C) :
    v.addClass k cls =
      ⟨v.rel, v.binds.insert k
        ⟨existing.name, existing.rhs,
          existing.aliases ∪ (insert cls.name cls.aliases).erase existing.name⟩⟩ := by
  simp [VTable.addClass, h]

/-- When `cls.aliases = ∅`, `addClass` coincides with `addb`. -/
theorem VTable.addClass_empty_aliases {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (k : K) (n : Name) (rhs : D ⊕ C) (v : VTable K D C) :
    v.addClass k ⟨n, rhs, ∅⟩ = v.addb k n rhs := by
  unfold VTable.addClass VTable.addb
  cases h : v.binds.lookup k with
  | none => simp
  | some existing =>
    dsimp only
    apply VTable.ext
    · rfl
    · change v.binds.insert k _ = v.binds.insert k _
      congr 1
      apply VClass.ext
      · rfl
      · rfl
      · by_cases hne : n = existing.name
        · subst hne; simp
        · ext x
          by_cases hx : x = n
          · subst hx; simp [hne]
          · simp [hx, hne]

/-- Whether every virtual-binding class in `v` is canonical (`Sum.inl`, §3.2 L1094). -/
@[expose] public def VTable.IsCanonical {K : Type u} {D : Type v} {C : Type w}
    (v : VTable K D C) : Prop :=
  ∀ k cls, v.binds.lookup k = some cls → cls.rhs.isLeft = true

/-- Characterization of `VTable.IsCanonical`. -/
theorem VTable.isCanonical_iff {K : Type u} {D : Type v} {C : Type w} (v : VTable K D C) :
    v.IsCanonical ↔ ∀ k cls, v.binds.lookup k = some cls → cls.rhs.isLeft = true := Iff.rfl

/-- Linear-order invariant on `VTable`: `rel` is a reflexive, transitive, antisymmetric, total
order whose field equals `binds.dom`. -/
structure VTable.IsLinearOrder {K : Type u} {D : Type v} {C : Type w}
    (v : VTable K D C) : Prop where
  /-- Every edge in `rel` connects keys in `binds.dom`. -/
  mem_dom : ∀ p ∈ v.rel, p.1 ∈ v.binds.dom ∧ p.2 ∈ v.binds.dom
  /-- Reflexivity on `binds.dom`. -/
  refl : ∀ k ∈ v.binds.dom, (k, k) ∈ v.rel
  /-- Transitivity of `rel`. -/
  trans : ∀ a b c, (a, b) ∈ v.rel → (b, c) ∈ v.rel → (a, c) ∈ v.rel
  /-- Antisymmetry of `rel`. -/
  antisymm : ∀ a b, (a, b) ∈ v.rel → (b, a) ∈ v.rel → a = b
  /-- Totality of `rel` on `binds.dom`. -/
  total : ∀ a ∈ v.binds.dom, ∀ b ∈ v.binds.dom, (a, b) ∈ v.rel ∨ (b, a) ∈ v.rel

theorem VTable.empty_isLinearOrder {K : Type u} {D : Type v} {C : Type w} :
    (VTable.empty : VTable K D C).IsLinearOrder where
  mem_dom _ hp := by simp [VTable.empty] at hp
  refl _ hk := by simp [VTable.empty] at hk
  trans _ _ _ h := by simp [VTable.empty] at h
  antisymm _ _ h := by simp [VTable.empty] at h
  total _ ha := by simp [VTable.empty] at ha

private theorem VTable.relDom_eq_dom {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} (hv : v.IsLinearOrder) : v.relDom = v.binds.dom := by
  ext k
  simp only [VTable.relDom, Finset.mem_union, Finset.mem_image, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact (hv.mem_dom _ hab).1
    · exact (hv.mem_dom _ hab).2
  · intro hk
    exact Or.inl ⟨k, k, hv.refl k hk, rfl⟩

/-- `addClass` preserves `IsLinearOrder`. -/
theorem VTable.addClass_isLinearOrder {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} (hv : v.IsLinearOrder) (k : K) (cls : VClass D C) :
    (v.addClass k cls).IsLinearOrder := by
  unfold VTable.addClass
  cases hk : v.binds.lookup k with
  | some existing =>
    dsimp only
    have hmem : k ∈ v.binds.dom :=
      (v.binds.mem_dom k).mpr (by change (v.binds.lookup k).isSome; simp [hk])
    let newCls : VClass D C :=
      ⟨existing.name, existing.rhs,
        existing.aliases ∪ (insert cls.name cls.aliases).erase existing.name⟩
    have hdom : (v.binds.insert k newCls).dom = v.binds.dom := by
      simp [DMap.dom_insert, Finset.insert_eq_of_mem hmem]
    exact {
      mem_dom := fun p hp => by rw [hdom]; exact hv.mem_dom p hp
      refl := fun x hx => by rw [hdom] at hx; exact hv.refl x hx
      trans := hv.trans
      antisymm := hv.antisymm
      total := fun a ha b hb => by rw [hdom] at ha hb; exact hv.total a ha b hb
    }
  | none =>
    dsimp only
    have hnot : k ∉ v.binds.dom := by
      intro hmem
      have his := (v.binds.mem_dom k).mp hmem
      change (v.binds.lookup k).isSome at his
      simp [hk] at his
    have hrd : v.relDom = v.binds.dom := VTable.relDom_eq_dom hv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, hrd,
        DMap.dom_insert] at hp ⊢
      rcases hp with hrel | rfl | ⟨k', hk', rfl⟩
      · exact ⟨Or.inr (hv.mem_dom p hrel).1, Or.inr (hv.mem_dom p hrel).2⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr hk', Or.inl rfl⟩
    · intro x hx
      simp only [DMap.dom_insert, Finset.mem_insert] at hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, hrd]
      rcases hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hv.refl x hx)
    · intro a b c hab hbc
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq,
        hrd] at hab hbc ⊢
      rcases hab with hab | ⟨rfl, rfl⟩ | ⟨k', hk', rfl, rfl⟩
      · rcases hbc with hbc | ⟨rfl, rfl⟩ | ⟨k'', hk'', rfl, rfl⟩
        · exact Or.inl (hv.trans a b c hab hbc)
        · exact absurd (hv.mem_dom _ hab).2 hnot
        · exact Or.inr (Or.inr ⟨a, (hv.mem_dom _ hab).1, rfl, rfl⟩)
      · rcases hbc with hbc | ⟨_, rfl⟩ | ⟨k'', hk'', hka, rfl⟩
        · exact absurd (hv.mem_dom _ hbc).1 hnot
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd (hka ▸ hk'') hnot
      · rcases hbc with hbc | ⟨_, rfl⟩ | ⟨k'', hk'', hka, rfl⟩
        · exact absurd (hv.mem_dom _ hbc).1 hnot
        · exact Or.inr (Or.inr ⟨k', hk', rfl, rfl⟩)
        · exact absurd (hka ▸ hk'') hnot
    · intro a b hab hba
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq,
        hrd] at hab hba
      rcases hab with hab | ⟨rfl, rfl⟩ | ⟨k', hk', rfl, rfl⟩
      · rcases hba with hba | ⟨rfl, rfl⟩ | ⟨k'', _, rfl, rfl⟩
        · exact hv.antisymm a b hab hba
        · exact rfl
        · exact absurd (hv.mem_dom _ hab).1 hnot
      · rfl
      · rcases hba with hba | ⟨_, hkb⟩ | ⟨k'', hk'', hkeq, _⟩
        · exact absurd (hv.mem_dom _ hba).1 hnot
        · exact hkb
        · exact absurd (hkeq ▸ hk'') hnot
    · intro a ha b hb
      simp only [DMap.dom_insert, Finset.mem_insert] at ha hb
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq, hrd]
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b, hb, rfl, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨a, ha, rfl, rfl⟩))
      · rcases hv.total a ha b hb with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)

/-- `addb` preserves `IsLinearOrder`. -/
theorem VTable.addb_isLinearOrder {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} (hv : v.IsLinearOrder) (k : K) (n : Name) (rhs : D ⊕ C) :
    (v.addb k n rhs).IsLinearOrder := by
  rw [← VTable.addClass_empty_aliases]
  exact VTable.addClass_isLinearOrder hv k ⟨n, rhs, ∅⟩

/-! ### Deterministic Topological Ordering `ordered` via Predecessor Rank (§3.1, L841–843) -/

/-- Number of predecessors of `k` in `v.rel` (among keys in `v.binds.dom`). -/
@[expose] public def VTable.rank {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (v : VTable K D C) (k : K) : ℕ :=
  (v.binds.dom.filter fun k' => (k', k) ∈ v.rel).card

/-- Evaluation equation for `VTable.rank`. -/
theorem VTable.rank_eq {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (v : VTable K D C) (k : K) : v.rank k = (v.binds.dom.filter fun k' => (k', k) ∈ v.rel).card :=
  rfl

/-- Strictly smaller rank along strict edges of any `IsLinearOrder` table. -/
theorem VTable.rank_lt_of_rel {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} (hv : v.IsLinearOrder) {k₁ k₂ : K}
    (hrel : (k₁, k₂) ∈ v.rel) (hne : k₁ ≠ k₂) : v.rank k₁ < v.rank k₂ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨k₂, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      exact ⟨(hv.mem_dom _ hrel).2, hv.refl k₂ (hv.mem_dom _ hrel).2⟩
    · simp only [Finset.mem_filter, not_and]
      intro _ h21
      exact hne (hv.antisymm k₁ k₂ hrel h21)
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hv.trans x k₁ k₂ hx.2 hrel⟩

/-- Key comparator ordering first by predecessor rank and breaking ties by the order on `K`. -/
@[expose] public def VTable.keyOrder {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) (k₁ k₂ : K) : Prop :=
  v.rank k₁ < v.rank k₂ ∨ (v.rank k₁ = v.rank k₂ ∧ k₁ ≤ k₂)

/-- Characterization of `VTable.keyOrder`. -/
theorem VTable.keyOrder_iff {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) (k₁ k₂ : K) :
    v.keyOrder k₁ k₂ ↔ v.rank k₁ < v.rank k₂ ∨ (v.rank k₁ = v.rank k₂ ∧ k₁ ≤ k₂) := Iff.rfl

instance instDecidableRelKeyOrder {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : DecidableRel v.keyOrder := fun _ _ => by
  unfold VTable.keyOrder; infer_instance

instance instIsTotalKeyOrder {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : Std.Total v.keyOrder where
  total a b := by
    unfold VTable.keyOrder
    rcases lt_trichotomy (v.rank a) (v.rank b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

instance instIsTransKeyOrder {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : IsTrans K v.keyOrder where
  trans a b c hab hbc := by
    unfold VTable.keyOrder at hab hbc ⊢
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

instance instIsAntisymmKeyOrder {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : Std.Antisymm v.keyOrder where
  antisymm a b hab hba := by
    unfold VTable.keyOrder at hab hba
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (by omega : False) id
    · exact absurd (by omega : False) id
    · exact le_antisymm l1 l2

/-- Deterministic topologically sorted list of keys in `v.binds.dom`. -/
@[expose] public def VTable.orderedKeys {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : List K :=
  v.binds.dom.sort v.keyOrder

/-- Evaluation equation for `VTable.orderedKeys`. -/
theorem VTable.orderedKeys_eq {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : v.orderedKeys = v.binds.dom.sort v.keyOrder := rfl

/-- Deterministic topologically sorted list of `(key, VClass)` bindings (`ordered`, §3.1 L841). -/
@[expose] public def VTable.ordered {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : List (K × VClass D C) :=
  v.orderedKeys.filterMap fun k => (v.binds.lookup k).map fun cls => (k, cls)

/-- Evaluation equation for `VTable.ordered`. -/
theorem VTable.ordered_eq {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) :
    v.ordered = v.orderedKeys.filterMap fun k => (v.binds.lookup k).map fun cls => (k, cls) := rfl

theorem VTable.mem_orderedKeys {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) (k : K) : k ∈ v.orderedKeys ↔ k ∈ v.binds.dom :=
  Finset.mem_sort (s := v.binds.dom) v.keyOrder

theorem VTable.nodup_orderedKeys {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) : v.orderedKeys.Nodup :=
  Finset.sort_nodup v.binds.dom v.keyOrder

theorem VTable.orderedKeys_map {K : Type u} [LinearOrder K] {D : Type v} {C : Type w} {C' : Type*}
    (f : C → C') (v : VTable K D C) : (v.map f).orderedKeys = v.orderedKeys :=
  rfl

theorem VTable.ordered_map {K : Type u} [LinearOrder K] {D : Type v} {C : Type w} {C' : Type*}
    (f : C → C') (v : VTable K D C) :
    (v.map f).ordered = v.ordered.map (Prod.map id (VClass.map f)) := by
  unfold VTable.ordered
  rw [VTable.orderedKeys_map]
  induction v.orderedKeys with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons]
    cases h : v.binds.lookup k with
    | none =>
      have hm : (v.map f).binds.lookup k = none := by simp [h]
      simp only [hm, Option.map_none, ih]
    | some cls =>
      have hm : (v.map f).binds.lookup k = some (cls.map f) := by simp [h]
      simp only [hm, Option.map_some, List.map_cons, Prod.map_apply, id_eq, ih]

private theorem sublist_pair_of_pairwise {α : Type*} {r : α → α → Prop}
    {l : List α} (hp : l.Pairwise r) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hnot : ¬ r b a) (hne : a ≠ b) : List.Sublist [a, b] l := by
  induction l with
  | nil => simp at ha
  | cons hd tl ih =>
    simp only [List.pairwise_cons] at hp
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | hatl <;> rcases hb with rfl | hbtl
    · exact absurd rfl hne
    · exact List.Sublist.cons_cons a (List.singleton_sublist.mpr hbtl)
    · exact absurd (hp.1 a hatl) hnot
    · exact List.Sublist.cons hd (ih hp.2 hatl hbtl)

/-- `orderedKeys` respects the strict dependency order: if `(k₁, k₂) ∈ v.rel` and `k₁ ≠ k₂`,
then `k₁` precedes `k₂` in `v.orderedKeys`. -/
theorem VTable.orderedKeys_respects_rel {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    {v : VTable K D C} (hv : v.IsLinearOrder) {k₁ k₂ : K}
    (hrel : (k₁, k₂) ∈ v.rel) (hne : k₁ ≠ k₂) : List.Sublist [k₁, k₂] v.orderedKeys := by
  have hp : v.orderedKeys.Pairwise v.keyOrder := Finset.pairwise_sort v.binds.dom v.keyOrder
  have h1 : k₁ ∈ v.orderedKeys := (v.mem_orderedKeys k₁).mpr (hv.mem_dom _ hrel).1
  have h2 : k₂ ∈ v.orderedKeys := (v.mem_orderedKeys k₂).mpr (hv.mem_dom _ hrel).2
  have hlt : v.rank k₁ < v.rank k₂ := VTable.rank_lt_of_rel hv hrel hne
  have hnot : ¬ v.keyOrder k₂ k₁ := by
    unfold VTable.keyOrder
    omega
  exact sublist_pair_of_pairwise hp h1 h2 hnot hne

/-- Strict dependency adjacency list on the subtype of keys `{k // k ∈ v.binds.dom}`. -/
@[expose] public def VTable.strictAdj {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v : VTable K D C) (u : {k : K // k ∈ v.binds.dom}) : List {k : K // k ∈ v.binds.dom} :=
  (v.orderedKeys.attach).filterMap fun ⟨k, hk⟩ =>
    if (u.1, k) ∈ v.rel ∧ u.1 ≠ k then some ⟨k, (v.mem_orderedKeys k).mp hk⟩ else none

/-- Bridge to `CslibFrontier`: for any `IsLinearOrder` table `v`, `v.orderedKeys` (viewed on the
finite domain subtype) satisfies `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder`. -/
theorem VTable.orderedKeys_isTopologicalOrder {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} {v : VTable K D C} (hv : v.IsLinearOrder) :
    Cslib.Algorithms.Lean.DFS.IsTopologicalOrder v.strictAdj
      (v.orderedKeys.attach.map fun ⟨k, hk⟩ => ⟨k, (v.mem_orderedKeys k).mp hk⟩) where
  nodup := by
    apply List.Nodup.map
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      dsimp only at hab
      exact Subtype.ext (congrArg (fun x : {k : K // k ∈ v.binds.dom} => x.1) hab)
    · exact List.nodup_attach.mpr v.nodup_orderedKeys
  mem u := by
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨u.1, (v.mem_orderedKeys u.1).mpr u.2, rfl⟩
  sublist u w hedge := by
    change w ∈ v.strictAdj u at hedge
    simp only [VTable.strictAdj, List.mem_filterMap, List.mem_attach, true_and,
      Subtype.exists] at hedge
    obtain ⟨k, hk, hcond⟩ := hedge
    split_ifs at hcond with hrel
    · simp only [Option.some.injEq] at hcond
      have hsub : List.Sublist [u.1, w.1] v.orderedKeys := by
        have hwk : k = w.1 := congrArg Subtype.val hcond
        rw [← hwk]
        exact VTable.orderedKeys_respects_rel hv hrel.1 hrel.2
      have hmap : List.Sublist ([u, w].map Subtype.val)
          ((v.orderedKeys.attach.map fun ⟨x, hx⟩ =>
            (⟨x, (v.mem_orderedKeys x).mp hx⟩ : {x // x ∈ v.binds.dom})).map Subtype.val) := by
        simpa [List.map_map] using hsub
      exact (List.sublist_map_iff.mp hmap).elim fun l ⟨hl, hval⟩ => by
        cases l with
        | nil => simp at hval
        | cons a l1 =>
          cases l1 with
          | nil => simp at hval
          | cons b l2 =>
            cases l2 with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hval
              have ha : a = u := Subtype.ext hval.1.symm
              have hb : b = w := Subtype.ext hval.2.symm
              rwa [ha, hb] at hl
            | cons _ _ => simp at hval

/-! ### Merging Virtual-Binding Tables and Locus Maps (`merge`, §3.1 L872–876) -/

/-- Merge virtual-binding table `v₂` into `v₁` by adding the equivalence classes of `v₂`
one-by-one in `v₂.ordered` topological order (§3.1, L872–876). -/
@[expose] public def VTable.mergeTable {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v₁ v₂ : VTable K D C) : VTable K D C :=
  v₂.ordered.foldl (fun acc p => acc.addClass p.1 p.2) v₁

/-- Folding equation for `VTable.mergeTable`. -/
theorem VTable.mergeTable_eq_foldl {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    (v₁ v₂ : VTable K D C) :
    v₁.mergeTable v₂ = v₂.ordered.foldl (fun acc p => acc.addClass p.1 p.2) v₁ := rfl

/-- `mergeTable` preserves `IsLinearOrder`. -/
theorem VTable.mergeTable_isLinearOrder {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    {v₁ v₂ : VTable K D C} (h₁ : v₁.IsLinearOrder) :
    (v₁.mergeTable v₂).IsLinearOrder := by
  unfold VTable.mergeTable
  generalize v₂.ordered = l
  induction l generalizing v₁ with
  | nil => exact h₁
  | cons p rest ih => exact ih (VTable.addClass_isLinearOrder h₁ p.1 p.2)

/-- `VTable.addClass` preserves `IsCanonical` when the added class is canonical. -/
theorem VTable.addClass_isCanonical {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    {v : VTable K D C} (hv : v.IsCanonical) {k : K} {cls : VClass D C}
    (hcls : cls.rhs.isLeft = true) : (v.addClass k cls).IsCanonical := by
  intro k' c' hc'
  unfold VTable.addClass at hc'
  cases h : v.binds.lookup k with
  | some existing =>
    simp only [h] at hc'
    by_cases hkk : k' = k
    · subst k'
      simp only [DMap.lookup_insert, Option.some.injEq] at hc'
      subst hc'
      exact hv k existing h
    · rw [DMap.lookup_insert_of_ne hkk] at hc'
      exact hv k' c' hc'
  | none =>
    simp only [h] at hc'
    by_cases hkk : k' = k
    · subst k'
      simp only [DMap.lookup_insert, Option.some.injEq] at hc'
      subst hc'
      exact hcls
    · rw [DMap.lookup_insert_of_ne hkk] at hc'
      exact hv k' c' hc'

/-- `VTable.mergeTable` preserves `IsCanonical`. -/
theorem VTable.mergeTable_isCanonical {K : Type u} [LinearOrder K] {D : Type v} {C : Type w}
    {v₁ v₂ : VTable K D C} (h₁ : v₁.IsCanonical) (h₂ : v₂.IsCanonical) :
    (v₁.mergeTable v₂).IsCanonical := by
  unfold VTable.mergeTable
  have hall : ∀ p ∈ v₂.ordered, p.2.rhs.isLeft = true := by
    intro p hp
    simp only [VTable.ordered, List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨k, _, cls, hlk, rfl⟩ := hp
    exact h₂ k cls hlk
  generalize v₂.ordered = l at hall ⊢
  induction l generalizing v₁ with
  | nil => exact h₁
  | cons p rest ih =>
    exact ih (VTable.addClass_isCanonical h₁ (hall p List.mem_cons_self))
      (fun q hq => hall q (List.mem_cons_of_mem p hq))

/-! ### ω-Scott-Continuity of `addClass`, `addb`, and `mergeTable` -/

private theorem VClass.ωSup_rhs_eq_of_rhs_eq {D : Type u} {C : Type v}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C]
    (c₁ c₂ : Chain (VClass D C)) (h : ∀ i, (c₁ i).rhs = (c₂ i).rhs) :
    (ωSup c₁).rhs = (ωSup c₂).rhs := by
  by_cases hl : (c₁ 0).rhs.isLeft = true
  · have hl2 : (c₂ 0).rhs.isLeft = true := by rw [← h 0]; exact hl
    rw [VClass.rhs_ωSup_inl c₁ hl, VClass.rhs_ωSup_inl c₂ hl2]
    congr 1; apply congrArg ωSup; ext i
    have hi1 : (c₁ i).rhs.isLeft = true :=
      (VClass.isLeft_eq_of_le (c₁.monotone (Nat.zero_le i))).symm.trans hl
    cases h1 : (c₁ i).rhs with
    | inr _ => simp [h1] at hi1
    | inl d =>
      have h2 : (c₂ i).rhs = .inl d := (h i).symm.trans h1
      have hi2 : (c₂ i).rhs.isLeft = true := by simp [h2]
      change (c₁ i).getInl hi1 = (c₂ i).getInl hi2
      rw [VClass.getInl_eq_of_eq (h := hi1) h1, VClass.getInl_eq_of_eq (h := hi2) h2]
  · have hf1 : (c₁ 0).rhs.isLeft = false := Bool.eq_false_iff.mpr hl
    have hf2 : (c₂ 0).rhs.isLeft = false := by rw [← h 0]; exact hf1
    rw [VClass.rhs_ωSup_inr c₁ hf1, VClass.rhs_ωSup_inr c₂ hf2]
    congr 1; apply congrArg ωSup; ext i
    have hi1 : (c₁ i).rhs.isLeft = false :=
      (VClass.isLeft_eq_of_le (c₁.monotone (Nat.zero_le i))).symm.trans hf1
    cases h1 : (c₁ i).rhs with
    | inl _ => simp [h1] at hi1
    | inr v =>
      have h2 : (c₂ i).rhs = .inr v := (h i).symm.trans h1
      have hi2 : (c₂ i).rhs.isLeft = false := by simp [h2]
      change (c₁ i).getInr hi1 = (c₂ i).getInr hi2
      rw [VClass.getInr_eq_of_eq (h := hi1) h1, VClass.getInr_eq_of_eq (h := hi2) h2]

/-- `VTable.addClass k` is ω-Scott-continuous in `(cls, v)`. -/
theorem VTable.addClass_ωScottContinuous {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] (k : K) :
    ωScottContinuous (fun p : VClass D C × VTable K D C => p.2.addClass k p.1) := by
  have hmono : Monotone (fun p : VClass D C × VTable K D C => p.2.addClass k p.1) := by
    rintro ⟨c₁, v₁⟩ ⟨c₂, v₂⟩ ⟨hc, hv⟩
    change v₁.addClass k c₁ ≤ v₂.addClass k c₂
    unfold VTable.addClass
    cases h1 : v₁.binds.lookup k with
    | some e₁ =>
      have hk2 : (v₂.binds.lookup k).isSome :=
        (v₂.binds.mem_dom k).mp
          (hv.2.1 ▸ (v₁.binds.mem_dom k).mpr (by change (v₁.binds.lookup k).isSome; simp [h1]))
      cases h2 : v₂.binds.lookup k with
      | none => simp [h2] at hk2
      | some e₂ =>
        dsimp only
        have he : e₁ ≤ e₂ := hv.2.2 k e₁ e₂ h1 h2
        refine ⟨hv.1, ?_, ?_⟩
        · change Insert.insert k v₁.binds.dom = Insert.insert k v₂.binds.dom
          rw [hv.2.1]
        · intro x a₁ a₂ ha1 ha2
          by_cases hxk : x = k
          · subst x
            simp only [DMap.lookup_insert, Option.some.injEq] at ha1 ha2
            subst ha1; subst ha2
            exact ⟨he.1, by rw [he.1, he.2.1, hc.1, hc.2.1], he.2.2⟩
          · rw [DMap.lookup_insert_of_ne hxk] at ha1 ha2
            exact hv.2.2 x a₁ a₂ ha1 ha2
    | none =>
      cases h2 : v₂.binds.lookup k with
      | some e₂ =>
        have hk1 : (v₁.binds.lookup k).isSome :=
          (v₁.binds.mem_dom k).mp
            (hv.2.1.symm ▸ (v₂.binds.mem_dom k).mpr
              (by change (v₂.binds.lookup k).isSome; simp [h2]))
        simp [h1] at hk1
      | none =>
        dsimp only
        have hrel : v₁.rel = v₂.rel := hv.1
        have hrd : v₁.relDom = v₂.relDom := by simp [VTable.relDom, hrel]
        refine ⟨by simp [hrel, hrd], ?_, ?_⟩
        · change Insert.insert k v₁.binds.dom = Insert.insert k v₂.binds.dom
          rw [hv.2.1]
        · intro x a₁ a₂ ha1 ha2
          by_cases hxk : x = k
          · subst x
            simp only [DMap.lookup_insert, Option.some.injEq] at ha1 ha2
            subst ha1; subst ha2
            exact ⟨hc.1, by rw [hc.1, hc.2.1], hc.2.2⟩
          · rw [DMap.lookup_insert_of_ne hxk] at ha1 ha2
            exact hv.2.2 x a₁ a₂ ha1 ha2
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let clsSup : VClass D C := ωSup (c.map OrderHom.fst)
  let vSup : VTable K D C := ωSup (c.map OrderHom.snd)
  let outChain : Chain (VTable K D C) := c.map ⟨fun p => p.2.addClass k p.1, hmono⟩
  let bInChain : Chain (DMap K (VClass D C)) := (c.map OrderHom.snd).map VTable.bindsHom
  let bOutChain : Chain (DMap K (VClass D C)) := outChain.map VTable.bindsHom
  have hne_lookup : ∀ {x : K}, x ≠ k →
      (ωSup bInChain).lookup x = (ωSup bOutChain).lookup x := by
    intro x hxk
    have hstep : ∀ i, (bOutChain i).lookup x = (bInChain i).lookup x := fun i => by
      change ((c i).2.addClass k (c i).1).binds.lookup x = (c i).2.binds.lookup x
      unfold VTable.addClass
      cases (c i).2.binds.lookup k <;> exact DMap.lookup_insert_of_ne hxk _ _
    by_cases hx0 : x ∈ (bInChain 0).dom
    · have hxOut : x ∈ (bOutChain 0).dom := by
        rw [(bOutChain 0).mem_dom_iff_lookup, hstep 0, ← (bInChain 0).mem_dom_iff_lookup]
        exact hx0
      rw [DMap.lookup_ωSup_of_mem bInChain hx0, DMap.lookup_ωSup_of_mem bOutChain hxOut]
      congr 1; apply congrArg ωSup; apply Chain.ext; funext i
      have hisx := ((bInChain i).mem_dom x).mp ((bInChain.monotone (Nat.zero_le i)).1 ▸ hx0)
      obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hisx
      rw [DMap.chainAt_eq_of_lookup bInChain x hx0 i hvx]
      exact (DMap.chainAt_eq_of_lookup bOutChain x hxOut i ((hstep i).trans hvx)).symm
    · have hxOut : x ∉ (bOutChain 0).dom := fun hm => hx0 <| by
        rw [(bInChain 0).mem_dom_iff_lookup, ← hstep 0, ← (bOutChain 0).mem_dom_iff_lookup]
        exact hm
      rw [DMap.lookup_ωSup_of_not_mem bInChain hx0, DMap.lookup_ωSup_of_not_mem bOutChain hxOut]
  cases h0 : (c 0).2.binds.lookup k with
  | some e₀ =>
    have hk0 : k ∈ (bInChain 0).dom :=
      (c 0).2.binds.mem_dom k |>.mpr (by change ((c 0).2.binds.lookup k).isSome; simp [h0])
    have hkSup : vSup.binds.lookup k = some (ωSup (DMap.chainAt bInChain k hk0)) :=
      DMap.lookup_ωSup_of_mem bInChain hk0
    apply VTable.ext
    · change (vSup.addClass k clsSup).rel = (outChain 0).rel
      simp only [VTable.addClass, hkSup, outChain, Chain.coe_map, OrderHom.coe_mk,
        Function.comp_apply, h0]
      rfl
    · apply DMap.ext_lookup; intro x
      change (vSup.addClass k clsSup).binds.lookup x = (ωSup bOutChain).lookup x
      simp only [VTable.addClass, hkSup]
      by_cases hxk : x = k
      · subst x
        have hxOut : k ∈ (bOutChain 0).dom := by
          change k ∈ ((c 0).2.addClass k (c 0).1).binds.dom; simp [VTable.addClass, h0]
        have h0out : (bOutChain 0).lookup k = some
            { name := e₀.name, rhs := e₀.rhs,
              aliases := e₀.aliases ∪
                (Insert.insert (c 0).1.name (c 0).1.aliases).erase e₀.name } := by
          change ((c 0).2.addClass k (c 0).1).binds.lookup k = _; simp [VTable.addClass, h0]
        rw [DMap.lookup_insert, DMap.lookup_ωSup_of_mem bOutChain hxOut]
        congr 1; apply VClass.ext
        · change (DMap.chainAt bInChain k hk0 0).name = (DMap.chainAt bOutChain k hxOut 0).name
          rw [DMap.chainAt_eq_of_lookup bInChain k hk0 0 h0,
            DMap.chainAt_eq_of_lookup bOutChain k hxOut 0 h0out]
        · exact VClass.ωSup_rhs_eq_of_rhs_eq (DMap.chainAt bInChain k hk0)
            (DMap.chainAt bOutChain k hxOut) fun i => by
              have his := ((bInChain i).mem_dom k).mp ((bInChain.monotone (Nat.zero_le i)).1 ▸ hk0)
              obtain ⟨ei, hei⟩ := Option.isSome_iff_exists.mp his
              have hiout : (bOutChain i).lookup k = some
                  { name := ei.name, rhs := ei.rhs,
                    aliases := ei.aliases ∪
                      (Insert.insert (c i).1.name (c i).1.aliases).erase ei.name } := by
                change ((c i).2.addClass k (c i).1).binds.lookup k = _
                simp [VTable.addClass, show (c i).2.binds.lookup k = some ei from hei]
              rw [DMap.chainAt_eq_of_lookup bInChain k hk0 i hei,
                DMap.chainAt_eq_of_lookup bOutChain k hxOut i hiout]
        · change (DMap.chainAt bInChain k hk0 0).aliases ∪
              (Insert.insert (c 0).1.name (c 0).1.aliases).erase
                (DMap.chainAt bInChain k hk0 0).name = (DMap.chainAt bOutChain k hxOut 0).aliases
          rw [DMap.chainAt_eq_of_lookup bInChain k hk0 0 h0,
            DMap.chainAt_eq_of_lookup bOutChain k hxOut 0 h0out]
      · rw [DMap.lookup_insert_of_ne hxk]; exact hne_lookup hxk
  | none =>
    have hk0 : k ∉ (bInChain 0).dom := fun hmem => by
      have his := (c 0).2.binds.mem_dom k |>.mp hmem
      change ((c 0).2.binds.lookup k).isSome at his
      simp [h0] at his
    have hkSup : vSup.binds.lookup k = none := DMap.lookup_ωSup_of_not_mem bInChain hk0
    have hci_none : ∀ i, (c i).2.binds.lookup k = none := fun i => by
      cases h : (c i).2.binds.lookup k with
      | none => rfl
      | some _ =>
        have hmem : k ∈ (c i).2.binds.dom :=
          (c i).2.binds.mem_dom k |>.mpr (by change ((c i).2.binds.lookup k).isSome; simp [h])
        exact absurd ((c.monotone (Nat.zero_le i)).2.2.1 ▸ hmem) hk0
    apply VTable.ext
    · change (vSup.addClass k clsSup).rel = (outChain 0).rel
      simp only [VTable.addClass, hkSup, outChain, Chain.coe_map, OrderHom.coe_mk,
        Function.comp_apply, h0]
      rfl
    · apply DMap.ext_lookup; intro x
      change (vSup.addClass k clsSup).binds.lookup x = (ωSup bOutChain).lookup x
      simp only [VTable.addClass, hkSup]
      by_cases hxk : x = k
      · subst x
        have hxOut : k ∈ (bOutChain 0).dom := by
          change k ∈ ((c 0).2.addClass k (c 0).1).binds.dom; simp [VTable.addClass, h0]
        have h0out : (bOutChain 0).lookup k = some
            { name := (c 0).1.name, rhs := (c 0).1.rhs,
              aliases := (c 0).1.aliases.erase (c 0).1.name } := by
          change ((c 0).2.addClass k (c 0).1).binds.lookup k = _; simp [VTable.addClass, h0]
        rw [DMap.lookup_insert, DMap.lookup_ωSup_of_mem bOutChain hxOut]
        congr 1; apply VClass.ext
        · change (VClass.ωSupImpl _).name = (VClass.ωSupImpl _).name
          have h2 := DMap.chainAt_eq_of_lookup bOutChain k hxOut 0 h0out
          simp [VClass.ωSupImpl, h2]
        · exact VClass.ωSup_rhs_eq_of_rhs_eq (c.map OrderHom.fst)
            (DMap.chainAt bOutChain k hxOut) fun i => by
              have hiout : (bOutChain i).lookup k = some
                  { name := (c i).1.name, rhs := (c i).1.rhs,
                    aliases := (c i).1.aliases.erase (c i).1.name } := by
                change ((c i).2.addClass k (c i).1).binds.lookup k = _
                simp [VTable.addClass, hci_none i]
              rw [DMap.chainAt_eq_of_lookup bOutChain k hxOut i hiout]
              rfl
        · change (VClass.ωSupImpl _).aliases.erase (VClass.ωSupImpl _).name =
              (VClass.ωSupImpl _).aliases
          have h2 := DMap.chainAt_eq_of_lookup bOutChain k hxOut 0 h0out
          simp [VClass.ωSupImpl, h2]
      · rw [DMap.lookup_insert_of_ne hxk]; exact hne_lookup hxk

/-- `VTable.addb k n` is ω-Scott-continuous in `(cls.rhs, v)`. -/
theorem VTable.addb_ωScottContinuous {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] (k : K) (n : Name) :
    ωScottContinuous (fun p : VClass D C × VTable K D C => p.2.addb k n p.1.rhs) := by
  have hmk : ωScottContinuous (fun p : VClass D C × VTable K D C =>
      (⟨n, p.1.rhs, ∅⟩, p.2) : VClass D C × VTable K D C → VClass D C × VTable K D C) := by
    have hmono : Monotone (fun p : VClass D C × VTable K D C =>
        (⟨n, p.1.rhs, ∅⟩, p.2) : VClass D C × VTable K D C → VClass D C × VTable K D C) :=
      fun _ _ hab => ⟨⟨rfl, rfl, hab.1.2.2⟩, hab.2⟩
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨hmono, fun c => ?_⟩
    apply Prod.ext _ rfl
    apply VClass.ext rfl _ rfl
    exact VClass.ωSup_rhs_eq_of_rhs_eq (c.map OrderHom.fst)
      ((c.map ⟨fun p => (⟨n, p.1.rhs, ∅⟩, p.2), hmono⟩).map OrderHom.fst) (fun _ => rfl)
  have hcomp := (VTable.addClass_ωScottContinuous (K := K) (D := D) (C := C) k).comp hmk
  have heq : (fun p : VClass D C × VTable K D C => p.2.addb k n p.1.rhs) =
      (fun p : VClass D C × VTable K D C => p.2.addClass k ⟨n, p.1.rhs, ∅⟩) := by
    funext p; exact (VTable.addClass_empty_aliases k n p.1.rhs p.2).symm
  rw [heq]
  exact hcomp

private theorem VTable.orderedKeys_eq_of_le {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} [PartialOrder D] [PartialOrder C]
    {v₁ v₂ : VTable K D C} (h : v₁ ≤ v₂) : v₁.orderedKeys = v₂.orderedKeys := by
  unfold VTable.orderedKeys
  have hdom : v₁.binds.dom = v₂.binds.dom := h.2.1
  have hrel : v₁.rel = v₂.rel := h.1
  have hrank : ∀ k, v₁.rank k = v₂.rank k := fun k => by simp [VTable.rank, hdom, hrel]
  have hord : v₁.keyOrder = v₂.keyOrder := by
    funext a b; simp [VTable.keyOrder, hrank]
  congr 1

private def VTable.foldAddKeys {K : Type u} [DecidableEq K] {D : Type v} {C : Type w}
    (ks : List K) (v₁ v₂ : VTable K D C) : VTable K D C :=
  ks.foldl (fun acc k => match v₂.binds.lookup k with
    | some cls => acc.addClass k cls
    | none => acc) v₁

private theorem VTable.mergeTable_eq_foldAddKeys {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} (v₁ v₂ : VTable K D C) :
    v₁.mergeTable v₂ = VTable.foldAddKeys v₂.orderedKeys v₁ v₂ := by
  unfold VTable.mergeTable VTable.ordered VTable.foldAddKeys
  generalize v₂.orderedKeys = ks
  induction ks generalizing v₁ with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons, List.foldl_cons]
    cases h : v₂.binds.lookup k with
    | none => simpa using ih v₁
    | some cls => simpa using ih (v₁.addClass k cls)

private theorem VTable.foldAddKeys_ωScottContinuous {K : Type u} [DecidableEq K]
    {D : Type v} {C : Type w} [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C]
    (ks : List K) :
    ωScottContinuous (fun p : VTable K D C × VTable K D C => VTable.foldAddKeys ks p.1 p.2) := by
  induction ks with
  | nil =>
    exact ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h.1, fun _ => rfl⟩
  | cons k rest ih =>
    let stepFn : VTable K D C × VTable K D C → VTable K D C × VTable K D C :=
      fun p => (match p.2.binds.lookup k with | some cls => p.1.addClass k cls | none => p.1, p.2)
    have hstep : ωScottContinuous stepFn := by
      have hmono : Monotone stepFn := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
        refine ⟨?_, hb⟩
        change (match b₁.binds.lookup k with | some cls => a₁.addClass k cls | none => a₁) ≤
          (match b₂.binds.lookup k with | some cls => a₂.addClass k cls | none => a₂)
        cases h1 : b₁.binds.lookup k with
        | some c₁ =>
          have h2is := (b₂.binds.mem_dom k).mp
            (hb.2.1 ▸ (b₁.binds.mem_dom k).mpr (by change (b₁.binds.lookup k).isSome; simp [h1]))
          obtain ⟨c₂, h2⟩ := Option.isSome_iff_exists.mp h2is
          rw [show b₂.binds.lookup k = some c₂ from h2]
          exact (VTable.addClass_ωScottContinuous k).monotone
            (show (c₁, a₁) ≤ (c₂, a₂) from ⟨hb.2.2 k c₁ c₂ h1 h2, ha⟩)
        | none =>
          cases h2 : b₂.binds.lookup k with
          | none => exact ha
          | some c₂ =>
            have h1is := (b₁.binds.mem_dom k).mp
              (hb.2.1.symm ▸ (b₂.binds.mem_dom k).mpr
                (by change (b₂.binds.lookup k).isSome; simp [h2]))
            change (b₁.binds.lookup k).isSome at h1is
            simp [h1] at h1is
      apply ωScottContinuous.of_monotone_map_ωSup
      refine ⟨hmono, fun c => ?_⟩
      apply Prod.ext
      · let bChain : Chain (DMap K (VClass D C)) := (c.map OrderHom.snd).map VTable.bindsHom
        cases h0 : (c 0).2.binds.lookup k with
        | some c₀ =>
          have hk0 : k ∈ (bChain 0).dom :=
            (c 0).2.binds.mem_dom k |>.mpr (by change ((c 0).2.binds.lookup k).isSome; simp [h0])
          have hSup : (ωSup (c.map OrderHom.snd)).binds.lookup k =
              some (ωSup (DMap.chainAt bChain k hk0)) :=
            DMap.lookup_ωSup_of_mem bChain hk0
          change (match (ωSup (c.map OrderHom.snd)).binds.lookup k with
            | some cls => (ωSup (c.map OrderHom.fst)).addClass k cls
            | none => ωSup (c.map OrderHom.fst)) =
            ωSup ((c.map ⟨stepFn, hmono⟩).map OrderHom.fst)
          rw [hSup]
          dsimp only
          have hadd := (VTable.addClass_ωScottContinuous (K := K) (D := D) (C := C) k).map_ωSup
            ((DMap.chainAt bChain k hk0).zip (c.map OrderHom.fst))
          have hzip : ωSup ((DMap.chainAt bChain k hk0).zip (c.map OrderHom.fst)) =
              (ωSup (DMap.chainAt bChain k hk0), ωSup (c.map OrderHom.fst)) := Prod.ωSup_zip _ _
          rw [hzip] at hadd
          change (ωSup (DMap.chainAt bChain k hk0), ωSup (c.map OrderHom.fst)).2.addClass k
            (ωSup (DMap.chainAt bChain k hk0), ωSup (c.map OrderHom.fst)).1 = _
          rw [hadd]
          apply congrArg ωSup; apply Chain.ext; funext i
          have his := ((c i).2.binds.mem_dom k).mp ((c.monotone (Nat.zero_le i)).2.2.1 ▸ hk0)
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp his
          change (c i).1.addClass k (DMap.chainAt bChain k hk0 i) =
            (match (c i).2.binds.lookup k with
              | some cls => (c i).1.addClass k cls
              | none => (c i).1)
          rw [DMap.chainAt_eq_of_lookup bChain k hk0 i hci,
            show (c i).2.binds.lookup k = some ci from hci]
        | none =>
          have hk0 : k ∉ (c 0).2.binds.dom := fun hm => by
            have his := (c 0).2.binds.mem_dom k |>.mp hm
            change ((c 0).2.binds.lookup k).isSome at his
            simp [h0] at his
          have hSup : (ωSup (c.map OrderHom.snd)).binds.lookup k = none :=
            DMap.lookup_ωSup_of_not_mem bChain hk0
          change (match (ωSup (c.map OrderHom.snd)).binds.lookup k with
            | some cls => (ωSup (c.map OrderHom.fst)).addClass k cls
            | none => ωSup (c.map OrderHom.fst)) =
            ωSup ((c.map ⟨stepFn, hmono⟩).map OrderHom.fst)
          rw [hSup]
          apply congrArg ωSup; apply Chain.ext; funext i
          have hnone : (c i).2.binds.lookup k = none := by
            cases h : (c i).2.binds.lookup k with
            | none => rfl
            | some ci =>
              have hm := (c i).2.binds.mem_dom k |>.mpr
                (by change ((c i).2.binds.lookup k).isSome; simp [h])
              exact absurd ((c.monotone (Nat.zero_le i)).2.2.1 ▸ hm) hk0
          change (c i).1 =
            (match (c i).2.binds.lookup k with
              | some cls => (c i).1.addClass k cls
              | none => (c i).1)
          rw [hnone]
      · rfl
    exact ih.comp hstep

/-- `VTable.mergeTable` is ω-Scott-continuous in `(v₁, v₂)` jointly. -/
theorem VTable.mergeTable_ωScottContinuous {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder C] :
    ωScottContinuous (fun p : VTable K D C × VTable K D C => p.1.mergeTable p.2) := by
  have hmono : Monotone (fun p : VTable K D C × VTable K D C => p.1.mergeTable p.2) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    change a₁.mergeTable b₁ ≤ a₂.mergeTable b₂
    rw [VTable.mergeTable_eq_foldAddKeys, VTable.mergeTable_eq_foldAddKeys,
      VTable.orderedKeys_eq_of_le hb]
    exact (VTable.foldAddKeys_ωScottContinuous b₂.orderedKeys).monotone ⟨ha, hb⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let ks := (c 0).2.orderedKeys
  have hks : ∀ i, (c i).2.orderedKeys = ks := fun i =>
    (VTable.orderedKeys_eq_of_le (c.monotone (Nat.zero_le i)).2).symm
  have hksSup : (ωSup (c.map OrderHom.snd)).orderedKeys = ks :=
    (VTable.orderedKeys_eq_of_le (le_ωSup (c.map OrderHom.snd) 0)).symm
  change (ωSup (c.map OrderHom.fst)).mergeTable (ωSup (c.map OrderHom.snd)) = _
  rw [VTable.mergeTable_eq_foldAddKeys, hksSup]
  have hf := (VTable.foldAddKeys_ωScottContinuous (K := K) (D := D) (C := C) ks).map_ωSup c
  have hsupC : ωSup c = (ωSup (c.map OrderHom.fst), ωSup (c.map OrderHom.snd)) := rfl
  rw [hsupC] at hf
  rw [hf]
  apply congrArg ωSup; apply Chain.ext; funext i
  change VTable.foldAddKeys ks (c i).1 (c i).2 = (c i).1.mergeTable (c i).2
  rw [VTable.mergeTable_eq_foldAddKeys, hks i]

end Papers.arxiv_2201_00495

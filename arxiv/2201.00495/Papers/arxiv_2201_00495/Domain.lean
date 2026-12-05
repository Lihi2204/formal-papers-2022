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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.OmegaCompletePartialOrder

import Mathlib.Data.Finset.Insert

/-!
# Pointed Lifting and Same-Domain Finite Map ω-CPOs

Core `OmegaCompletePartialOrder` combinators supporting the Scott–Strachey and virtual-binding
domains of Kiselyov & Yallop, *let (rec) insertion without Effects, Lights or Magic*
(`arXiv:2201.00495`), §§2–3.

## Main definitions

* `Lifted α`: pointed lifting `α_⊥` of an `OmegaCompletePartialOrder`, with strict `map` and
  `bind` and their ω-Scott-continuity proofs.
* `DMap α β`: finite maps `α ↣ β` (§2.1, L472–477) with a same-domain
  `OmegaCompletePartialOrder` structure and ω-Scott-continuous `insert`, `erase`, and `map`.

## Main results

* `Lifted.ωSup_of_all_bot`, `Lifted.ωSup_eq_up_of_tail`: characterization of ω-suprema in
  `Lifted α`.
* `Lifted.up_ωScottContinuous`, `Lifted.map_ωScottContinuous`, `Lifted.bind_ωScottContinuous`.
* `DMap.insert_ωScottContinuous`, `DMap.erase_ωScottContinuous`, `DMap.map_ωScottContinuous`.
-/

public section

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

universe u v w

/-! ### Pointed Lifting `Lifted α` (`α_⊥`) -/

/-- Pointed lifting `α_⊥` adding a fresh bottom element `bot` below every element of `α`. -/
inductive Lifted (α : Type u) : Type u where
  /-- Undefined / diverging element `⊥`. -/
  | bot
  /-- Defined element `up a`. -/
  | up (a : α)
  deriving DecidableEq, Repr

/-- Order relation on `Lifted α`: `bot ≤ x` for all `x`, and `up a ≤ up b ↔ a ≤ b`. -/
@[expose] public def Lifted.le {α : Type u} [PartialOrder α] : Lifted α → Lifted α → Prop
  | .bot, _ => True
  | .up _, .bot => False
  | .up a, .up b => a ≤ b

instance instPartialOrderLifted {α : Type u} [PartialOrder α] :
    PartialOrder (Lifted α) where
  le := Lifted.le
  le_refl x := by cases x <;> simp [Lifted.le]
  le_trans x y z hxy hyz := by
    cases x with
    | bot => trivial
    | up a =>
      cases y with
      | bot => exact False.elim hxy
      | up b =>
        cases z with
        | bot => exact False.elim hyz
        | up c => exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x with
    | bot =>
      cases y with
      | bot => rfl
      | up b => exact False.elim hyx
    | up a =>
      cases y with
      | bot => exact False.elim hxy
      | up b => exact congrArg Lifted.up (le_antisymm hxy hyx)

instance instOrderBotLifted {α : Type u} [PartialOrder α] :
    OrderBot (Lifted α) where
  bot := .bot
  bot_le x := by cases x <;> trivial

@[simp]
theorem Lifted.bot_eq {α : Type u} [PartialOrder α] : (⊥ : Lifted α) = Lifted.bot := rfl

@[simp]
theorem Lifted.up_le_up_iff {α : Type u} [PartialOrder α] {a b : α} :
    Lifted.up a ≤ Lifted.up b ↔ a ≤ b := Iff.rfl

@[simp]
theorem Lifted.not_up_le_bot {α : Type u} [PartialOrder α] {a : α} :
    ¬ (Lifted.up a ≤ Lifted.bot) := fun h => h

/-- Extract the underlying value of a non-bottom `Lifted` element. -/
@[expose] public def Lifted.get {α : Type u} : (x : Lifted α) → x ≠ .bot → α
  | .up a, _ => a
  | .bot, h => absurd rfl h

@[simp]
theorem Lifted.get_up {α : Type u} (a : α) (h : Lifted.up a ≠ .bot) :
    Lifted.get (.up a) h = a := rfl

private theorem Lifted.get_eq_of_eq_up {α : Type u} {x : Lifted α} {a : α}
    (h : x = .up a) (hne : x ≠ .bot) : x.get hne = a := by
  subst h; rfl

private theorem Lifted.ne_bot_of_le {α : Type u} [PartialOrder α] {x y : Lifted α}
    (hx : x ≠ .bot) (hxy : x ≤ y) : y ≠ .bot := by
  cases x with
  | bot => exact absurd rfl hx
  | up a =>
    cases y with
    | bot => exact absurd hxy Lifted.not_up_le_bot
    | up b => exact fun h => by cases h

private theorem Lifted.get_le_get {α : Type u} [PartialOrder α] {x y : Lifted α}
    (hx : x ≠ .bot) (hy : y ≠ .bot) (hxy : x ≤ y) : x.get hx ≤ y.get hy := by
  cases x with
  | bot => exact absurd rfl hx
  | up a =>
    cases y with
    | bot => exact absurd rfl hy
    | up b => exact hxy

private def Lifted.tailChain {α : Type u} [PartialOrder α] (c : Chain (Lifted α))
    (i₀ : ℕ) (h₀ : c i₀ ≠ .bot) : Chain α where
  toFun k := (c (i₀ + k)).get (Lifted.ne_bot_of_le h₀ (c.monotone (Nat.le_add_right i₀ k)))
  monotone' _ _ hjk :=
    Lifted.get_le_get _ _ (c.monotone (Nat.add_le_add_left hjk i₀))

/-- ω-supremum on `Lifted α`. -/
noncomputable def Lifted.ωSupImpl {α : Type u} [OmegaCompletePartialOrder α]
    (c : Chain (Lifted α)) : Lifted α := by
  classical
  exact if h : ∃ i, c i ≠ .bot then
    .up (ωSup (Lifted.tailChain c (Classical.choose h) (Classical.choose_spec h)))
  else .bot

noncomputable instance instOmegaCompletePartialOrderLifted {α : Type u}
    [OmegaCompletePartialOrder α] : OmegaCompletePartialOrder (Lifted α) where
  ωSup := Lifted.ωSupImpl
  le_ωSup c i := by
    classical
    unfold Lifted.ωSupImpl
    split_ifs with h
    · cases hci : c i with
      | bot => exact bot_le
      | up a =>
        have hi₀ := Classical.choose_spec h
        let i₀ := Classical.choose h
        have hle : c i ≤ c (i₀ + i) := c.monotone (Nat.le_add_left i i₀)
        have hne : c (i₀ + i) ≠ .bot :=
          Lifted.ne_bot_of_le hi₀ (c.monotone (Nat.le_add_right i₀ i))
        have ha : a ≤ (c (i₀ + i)).get hne := by
          have h1 : (c i).get (by rw [hci]; exact fun e => by cases e) ≤ (c (i₀ + i)).get hne :=
            Lifted.get_le_get _ hne hle
          simpa [hci] using h1
        exact Lifted.up_le_up_iff.mpr (le_trans ha (le_ωSup (Lifted.tailChain c i₀ hi₀) i))
    · have hbot : c i = .bot := by
        by_contra hne
        exact h ⟨i, hne⟩
      rw [hbot]
  ωSup_le c x hx := by
    classical
    unfold Lifted.ωSupImpl
    split_ifs with h
    · have hi₀ := Classical.choose_spec h
      let i₀ := Classical.choose h
      cases x with
      | bot =>
        exact absurd (Lifted.ne_bot_of_le hi₀ (hx i₀)) (fun e => e rfl)
      | up b =>
        apply Lifted.up_le_up_iff.mpr
        apply ωSup_le
        intro k
        exact Lifted.get_le_get _ (fun e => by cases e) (hx (i₀ + k))
    · exact bot_le

/-- If every element of a `Lifted` chain is `bot`, its `ωSup` is `bot`. -/
theorem Lifted.ωSup_of_all_bot {α : Type u} [OmegaCompletePartialOrder α]
    {c : Chain (Lifted α)} (h : ∀ i, c i = .bot) : ωSup c = .bot := by
  apply le_antisymm _ bot_le
  exact ωSup_le c .bot fun i => by rw [h i]

/-- If a `Lifted` chain equals `.up (c' k)` from index `N` onward, its `ωSup` is `.up (ωSup c')`. -/
theorem Lifted.ωSup_eq_up_of_tail {α : Type u} [OmegaCompletePartialOrder α]
    {c : Chain (Lifted α)} (N : ℕ) (c' : Chain α) (h : ∀ k, c (N + k) = .up (c' k)) :
    ωSup c = .up (ωSup c') := by
  apply le_antisymm
  · apply ωSup_le
    intro i
    have h1 : c i ≤ c (N + i) := c.monotone (Nat.le_add_left i N)
    rw [h i] at h1
    exact le_trans h1 (Lifted.up_le_up_iff.mpr (le_ωSup c' i))
  · have hup : ∀ k, Lifted.up (c' k) ≤ ωSup c := fun k => by
      rw [← h k]; exact le_ωSup c (N + k)
    have hne : ωSup c ≠ .bot := Lifted.ne_bot_of_le (fun e => by cases e) (hup 0)
    cases hsup : ωSup c with
    | bot => exact absurd hsup hne
    | up b =>
      rw [Lifted.up_le_up_iff]
      apply ωSup_le
      intro k
      have hk := hup k
      rw [hsup, Lifted.up_le_up_iff] at hk
      exact hk

/-- `Lifted.up` is ω-Scott-continuous. -/
theorem Lifted.up_ωScottContinuous {α : Type u} [OmegaCompletePartialOrder α] :
    ωScottContinuous (Lifted.up : α → Lifted α) := by
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨fun _ _ h => h, fun c => ?_⟩
  symm
  exact Lifted.ωSup_eq_up_of_tail 0 c (fun k => by rw [Nat.zero_add]; rfl)

/-- Strict functorial map on `Lifted`. -/
@[expose] public def Lifted.map {α : Type u} {β : Type v} (f : α → β) : Lifted α → Lifted β
  | .bot => .bot
  | .up a => .up (f a)

@[simp] theorem Lifted.map_bot {α : Type u} {β : Type v} (f : α → β) :
    Lifted.map f .bot = .bot := rfl

@[simp] theorem Lifted.map_up {α : Type u} {β : Type v} (f : α → β) (a : α) :
    Lifted.map f (.up a) = .up (f a) := rfl

/-- Strict monadic bind on `Lifted`. -/
@[expose] public def Lifted.bind {α : Type u} {β : Type v} : Lifted α → (α → Lifted β) → Lifted β
  | .bot, _ => .bot
  | .up a, f => f a

@[simp] theorem Lifted.bind_bot {α : Type u} {β : Type v} (f : α → Lifted β) :
    Lifted.bind .bot f = .bot := rfl

@[simp] theorem Lifted.bind_up {α : Type u} {β : Type v} (a : α) (f : α → Lifted β) :
    Lifted.bind (.up a) f = f a := rfl

/-- `Lifted.map f` is ω-Scott-continuous whenever `f` is ω-Scott-continuous. -/
theorem Lifted.map_ωScottContinuous {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β]
    {f : α → β} (hf : ωScottContinuous f) : ωScottContinuous (Lifted.map f) := by
  have hmono : Monotone (Lifted.map f) := by
    intro x y hxy
    cases x with
    | bot => exact bot_le
    | up a =>
      cases y with
      | bot => exact False.elim hxy
      | up b => exact hf.monotone hxy
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  by_cases h : ∃ i, c i ≠ .bot
  · obtain ⟨i₀, hi₀⟩ := h
    let c' := Lifted.tailChain c i₀ hi₀
    have htail : ∀ k, c (i₀ + k) = .up (c' k) := fun k => by
      cases hck : c (i₀ + k) with
      | bot =>
        exact absurd hck (Lifted.ne_bot_of_le hi₀ (c.monotone (Nat.le_add_right i₀ k)))
      | up a =>
        exact congrArg Lifted.up (Lifted.get_eq_of_eq_up hck _).symm
    have hsup : ωSup c = .up (ωSup c') := Lifted.ωSup_eq_up_of_tail i₀ c' htail
    rw [hsup, Lifted.map_up, hf.map_ωSup]
    symm
    exact Lifted.ωSup_eq_up_of_tail i₀ (c'.map ⟨f, hf.monotone⟩) (fun k => by
      change Lifted.map f (c (i₀ + k)) = Lifted.up (f (c' k))
      rw [htail k]; rfl)
  · push Not at h
    have hsup : ωSup c = .bot := Lifted.ωSup_of_all_bot h
    rw [hsup, Lifted.map_bot]
    symm
    exact Lifted.ωSup_of_all_bot (fun i => by
      change Lifted.map f (c i) = .bot
      rw [h i]; rfl)

/-- `Lifted.bind` is ω-Scott-continuous in both arguments jointly. -/
theorem Lifted.bind_ωScottContinuous {α : Type u} {β : Type v} {γ : Type w}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] [OmegaCompletePartialOrder γ]
    {g : α → Lifted β} (hg : ωScottContinuous g)
    {f : α → β → Lifted γ} (hf : ωScottContinuous (fun p : α × β => f p.1 p.2)) :
    ωScottContinuous (fun a => (g a).bind (f a)) := by
  have hmono : Monotone (fun a => (g a).bind (f a)) := by
    intro a₁ a₂ hle
    have hgle : g a₁ ≤ g a₂ := hg.monotone hle
    cases hg1 : g a₁ with
    | bot =>
      change Lifted.bind (g a₁) (f a₁) ≤ Lifted.bind (g a₂) (f a₂)
      rw [hg1, Lifted.bind_bot]; exact bot_le
    | up b₁ =>
      cases hg2 : g a₂ with
      | bot =>
        rw [hg1, hg2] at hgle
        exact False.elim hgle
      | up b₂ =>
        rw [hg1, hg2, Lifted.up_le_up_iff] at hgle
        change Lifted.bind (g a₁) (f a₁) ≤ Lifted.bind (g a₂) (f a₂)
        rw [hg1, hg2, Lifted.bind_up, Lifted.bind_up]
        exact hf.monotone (show (a₁, b₁) ≤ (a₂, b₂) from ⟨hle, hgle⟩)
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  by_cases h : ∃ i, g (c i) ≠ .bot
  · obtain ⟨i₀, hi₀⟩ := h
    let gc : Chain (Lifted β) := c.map ⟨g, hg.monotone⟩
    let c' : Chain β := Lifted.tailChain gc i₀ hi₀
    have htail : ∀ k, g (c (i₀ + k)) = .up (c' k) := fun k => by
      cases hck : g (c (i₀ + k)) with
      | bot =>
        exact absurd hck (Lifted.ne_bot_of_le hi₀ (gc.monotone (Nat.le_add_right i₀ k)))
      | up b =>
        exact congrArg Lifted.up (Lifted.get_eq_of_eq_up hck _).symm
    have hgsup : g (ωSup c) = .up (ωSup c') := by
      rw [hg.map_ωSup]
      exact Lifted.ωSup_eq_up_of_tail i₀ c' htail
    change Lifted.bind (g (ωSup c)) (f (ωSup c)) = _
    rw [hgsup, Lifted.bind_up]
    let cShift : Chain α :=
      ⟨fun k => c (i₀ + k), fun _ _ hjk => c.monotone (Nat.add_le_add_left hjk i₀)⟩
    have hcShift : ωSup cShift = ωSup c := by
      apply le_antisymm
      · exact ωSup_le _ _ fun k => le_ωSup c (i₀ + k)
      · exact ωSup_le _ _ fun i => le_trans (c.monotone (Nat.le_add_left i i₀)) (le_ωSup cShift i)
    rw [← hcShift]
    have hzip := hf.map_ωSup (cShift.zip c')
    have hzipSup : ωSup (cShift.zip c') = (ωSup cShift, ωSup c') := Prod.ωSup_zip cShift c'
    rw [hzipSup] at hzip
    rw [hzip]
    apply le_antisymm
    · apply ωSup_le
      intro k
      change f (c (i₀ + k)) (c' k) ≤ ωSup (c.map ⟨fun a => (g a).bind (f a), hmono⟩)
      have hEq : (g (c (i₀ + k))).bind (f (c (i₀ + k))) = f (c (i₀ + k)) (c' k) := by
        rw [htail k]; rfl
      rw [← hEq]
      exact le_ωSup (c.map ⟨fun a => (g a).bind (f a), hmono⟩) (i₀ + k)
    · apply ωSup_le
      intro i
      have hstep : (g (c i)).bind (f (c i)) ≤ (g (c (i₀ + i))).bind (f (c (i₀ + i))) :=
        hmono (c.monotone (Nat.le_add_left i i₀))
      rw [htail i, Lifted.bind_up] at hstep
      exact le_trans hstep (le_ωSup ((cShift.zip c').map ⟨fun p => f p.1 p.2, hf.monotone⟩) i)
  · push Not at h
    have hgsup : g (ωSup c) = .bot := by
      rw [hg.map_ωSup]
      exact Lifted.ωSup_of_all_bot h
    change Lifted.bind (g (ωSup c)) (f (ωSup c)) = _
    rw [hgsup, Lifted.bind_bot]
    symm
    exact Lifted.ωSup_of_all_bot (fun i => by
      change (g (c i)).bind (f (c i)) = .bot
      rw [h i]; rfl)

/-! ### Finite Maps `DMap α β` (`α ↣ β`) with Same-Domain ω-CPO Structure -/

/-- Finite map `α ↣ β` backed by a function `α → Option β` and its finite domain `dom : Finset α`
(§2.1, L472–477). -/
@[ext]
structure DMap (α : Type u) (β : Type v) : Type max u v where
  /-- Lookup function returning `some b` on `dom` and `none` outside `dom`. -/
  toFun : α → Option β
  /-- Finite domain of keys. -/
  dom : Finset α
  /-- Domain compatibility invariant. -/
  mem_dom : ∀ a, a ∈ dom ↔ (toFun a).isSome

/-- Lookup a key in a `DMap`. -/
@[expose] public def DMap.lookup {α : Type u} {β : Type v} (a : α) (m : DMap α β) : Option β :=
  m.toFun a

/-- `m.toFun a` is definitionally `m.lookup a`. -/
theorem DMap.toFun_eq_lookup {α : Type u} {β : Type v} (m : DMap α β) (a : α) :
    m.toFun a = m.lookup a := rfl

/-- Domain membership characterized via `DMap.lookup`. -/
theorem DMap.mem_dom_iff_lookup {α : Type u} {β : Type v} (m : DMap α β) (a : α) :
    a ∈ m.dom ↔ (m.lookup a).isSome := m.mem_dom a

/-- Two `DMap`s with equal lookups at every key are equal. -/
theorem DMap.ext_lookup {α : Type u} {β : Type v} {m₁ m₂ : DMap α β}
    (h : ∀ a, m₁.lookup a = m₂.lookup a) : m₁ = m₂ := by
  apply DMap.ext
  · funext a; exact h a
  · ext a
    rw [m₁.mem_dom, m₂.mem_dom]
    change (m₁.lookup a).isSome ↔ (m₂.lookup a).isSome
    rw [h a]

/-- Empty finite map `∅`. -/
@[expose] public def DMap.empty {α : Type u} {β : Type v} : DMap α β where
  toFun _ := none
  dom := ∅
  mem_dom _ := by simp

@[simp]
theorem DMap.lookup_empty {α : Type u} {β : Type v} (a : α) :
    (DMap.empty : DMap α β).lookup a = none := rfl

@[simp]
theorem DMap.toFun_empty {α : Type u} {β : Type v} (a : α) :
    (DMap.empty : DMap α β).toFun a = none := rfl

@[simp]
theorem DMap.dom_empty {α : Type u} {β : Type v} :
    (DMap.empty : DMap α β).dom = ∅ := rfl

/-- Insert/overwrite a single association `m[a ↦ b]`. -/
@[expose] public def DMap.insert {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (b : β) (m : DMap α β) : DMap α β where
  toFun x := if x = a then some b else m.toFun x
  dom := Insert.insert a m.dom
  mem_dom x := by
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa, m.mem_dom]

@[simp]
theorem DMap.lookup_insert {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (b : β) (m : DMap α β) : (m.insert a b).lookup a = some b := by
  simp [DMap.lookup, DMap.insert]

theorem DMap.lookup_insert_of_ne {α : Type u} {β : Type v} [DecidableEq α]
    {a x : α} (h : x ≠ a) (b : β) (m : DMap α β) : (m.insert a b).lookup x = m.lookup x := by
  simp [DMap.lookup, DMap.insert, h]

/-- General lookup equation for `DMap.insert`. -/
theorem DMap.lookup_insert_eq {α : Type u} {β : Type v} [DecidableEq α]
    (a x : α) (b : β) (m : DMap α β) :
    (m.insert a b).lookup x = if x = a then some b else m.lookup x := rfl

@[simp]
theorem DMap.dom_insert {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (b : β) (m : DMap α β) : (m.insert a b).dom = Insert.insert a m.dom := rfl

/-- Singleton finite map `{a ↦ b}`. -/
@[expose] public def DMap.singleton {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (b : β) : DMap α β :=
  DMap.empty.insert a b

@[simp]
theorem DMap.lookup_singleton_self {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (b : β) : (DMap.singleton a b).lookup a = some b :=
  DMap.lookup_insert a b DMap.empty

theorem DMap.lookup_singleton_ne {α : Type u} {β : Type v} [DecidableEq α]
    {a x : α} (h : x ≠ a) (b : β) : (DMap.singleton a b).lookup x = none := by
  rw [DMap.singleton, DMap.lookup_insert_of_ne h]; rfl

/-- General lookup equation for `DMap.singleton`. -/
theorem DMap.lookup_singleton_eq {α : Type u} {β : Type v} [DecidableEq α]
    (a x : α) (b : β) : (DMap.singleton a b).lookup x = if x = a then some b else none := rfl

@[simp]
theorem DMap.dom_singleton {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (b : β) : (DMap.singleton a b).dom = {a} := rfl

/-- Restriction `m|_{≠ a}` removing key `a` (§2.1, L474). -/
@[expose] public def DMap.erase {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (m : DMap α β) : DMap α β where
  toFun x := if x = a then none else m.toFun x
  dom := m.dom.erase a
  mem_dom x := by
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa, m.mem_dom]

@[simp]
theorem DMap.lookup_erase_self {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (m : DMap α β) : (m.erase a).lookup a = none := by
  simp [DMap.lookup, DMap.erase]

theorem DMap.lookup_erase_ne {α : Type u} {β : Type v} [DecidableEq α]
    {a x : α} (h : x ≠ a) (m : DMap α β) : (m.erase a).lookup x = m.lookup x := by
  simp [DMap.lookup, DMap.erase, h]

/-- General lookup equation for `DMap.erase`. -/
theorem DMap.lookup_erase_eq {α : Type u} {β : Type v} [DecidableEq α]
    (a x : α) (m : DMap α β) :
    (m.erase a).lookup x = if x = a then none else m.lookup x := rfl

@[simp]
theorem DMap.erase_singleton_self {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (b : β) : (DMap.singleton a b).erase a = DMap.empty := by
  apply DMap.ext_lookup; intro x
  by_cases hxa : x = a
  · subst hxa; simp
  · rw [DMap.lookup_erase_ne hxa, DMap.lookup_singleton_ne hxa]; rfl

@[simp]
theorem DMap.dom_erase {α : Type u} {β : Type v} [DecidableEq α]
    (a : α) (m : DMap α β) : (m.erase a).dom = m.dom.erase a := rfl

/-- Map a function over all values of a `DMap`, preserving its domain. -/
@[expose] public def DMap.map {α : Type u} {β : Type v} {γ : Type w}
    (f : β → γ) (m : DMap α β) : DMap α γ where
  toFun a := (m.toFun a).map f
  dom := m.dom
  mem_dom a := by
    rw [m.mem_dom a]
    cases m.toFun a <;> simp

@[simp]
theorem DMap.lookup_map {α : Type u} {β : Type v} {γ : Type w}
    (f : β → γ) (m : DMap α β) (a : α) :
    (m.map f).lookup a = (m.lookup a).map f := rfl

@[simp]
theorem DMap.dom_map {α : Type u} {β : Type v} {γ : Type w}
    (f : β → γ) (m : DMap α β) : (m.map f).dom = m.dom := rfl

@[simp]
theorem DMap.map_id {α : Type u} {β : Type v} (m : DMap α β) :
    m.map id = m := by
  apply DMap.ext_lookup; intro a; simp

theorem DMap.map_comp {α : Type u} {β : Type v} {γ : Type w} {δ : Type*}
    (g : γ → δ) (f : β → γ) (m : DMap α β) :
    (m.map f).map g = m.map (g ∘ f) := by
  apply DMap.ext_lookup; intro a
  change ((m.lookup a).map f).map g = (m.lookup a).map (g ∘ f)
  cases m.lookup a <;> rfl

/-- Same-domain pointwise partial order on `DMap α β`: `m₁ ≤ m₂` iff `m₁.dom = m₂.dom` and
`b₁ ≤ b₂` at every key in the domain. -/
@[expose] public def DMap.le {α : Type u} {β : Type v} [PartialOrder β]
    (m₁ m₂ : DMap α β) : Prop :=
  m₁.dom = m₂.dom ∧ ∀ a b₁ b₂, m₁.lookup a = some b₁ → m₂.lookup a = some b₂ → b₁ ≤ b₂

instance instPartialOrderDMap {α : Type u} {β : Type v} [PartialOrder β] :
    PartialOrder (DMap α β) where
  le := DMap.le
  le_refl m := ⟨rfl, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact le_rfl⟩
  le_trans m₁ m₂ m₃ h12 h23 := by
    refine ⟨h12.1.trans h23.1, fun a b₁ b₃ h1 h3 => ?_⟩
    have ha : a ∈ m₂.dom := by
      rw [← h12.1, m₁.mem_dom]; change (m₁.lookup a).isSome; simp [h1]
    have his : (m₂.lookup a).isSome := (m₂.mem_dom a).mp ha
    cases h2 : m₂.lookup a with
    | none => simp [h2] at his
    | some b₂ => exact le_trans (h12.2 a b₁ b₂ h1 h2) (h23.2 a b₂ b₃ h2 h3)
  le_antisymm m₁ m₂ h12 h21 := by
    apply DMap.ext_lookup
    intro a
    cases h1 : m₁.lookup a with
    | none =>
      cases h2 : m₂.lookup a with
      | none => rfl
      | some b₂ =>
        have ha : a ∈ m₁.dom := by
          rw [h12.1, m₂.mem_dom]; change (m₂.lookup a).isSome; simp [h2]
        have his : (m₁.lookup a).isSome := (m₁.mem_dom a).mp ha
        simp [h1] at his
    | some b₁ =>
      cases h2 : m₂.lookup a with
      | none =>
        have ha : a ∈ m₂.dom := by
          rw [← h12.1, m₁.mem_dom]; change (m₁.lookup a).isSome; simp [h1]
        have his : (m₂.lookup a).isSome := (m₂.mem_dom a).mp ha
        simp [h2] at his
      | some b₂ =>
        exact congrArg some (le_antisymm (h12.2 a b₁ b₂ h1 h2) (h21.2 a b₂ b₁ h2 h1))

/-- Extract the value chain at a key `a ∈ (c 0).dom` from a `DMap` chain `c`. -/
@[expose] public def DMap.chainAt {α : Type u} {β : Type v} [PartialOrder β]
    (c : Chain (DMap α β)) (a : α) (ha : a ∈ (c 0).dom) : Chain β where
  toFun i :=
    ((c i).lookup a).get (by
      have hdom : (c 0).dom = (c i).dom := (c.monotone (Nat.zero_le i)).1
      exact (c i).mem_dom a |>.mp (hdom ▸ ha))
  monotone' i j hij := by
    have hle := c.monotone hij
    have hi : ((c i).lookup a).isSome :=
      (c i).mem_dom a |>.mp ((c.monotone (Nat.zero_le i)).1 ▸ ha)
    have hj : ((c j).lookup a).isSome :=
      (c j).mem_dom a |>.mp ((c.monotone (Nat.zero_le j)).1 ▸ ha)
    exact hle.2 a _ _ (Option.some_get hi).symm (Option.some_get hj).symm

theorem DMap.chainAt_eq_of_lookup {α : Type u} {β : Type v} [PartialOrder β]
    (c : Chain (DMap α β)) (a : α) (ha : a ∈ (c 0).dom) (i : ℕ) {b : β}
    (h : (c i).lookup a = some b) : DMap.chainAt c a ha i = b := by
  have h1 : some (DMap.chainAt c a ha i) = some b := by
    change some (((c i).lookup a).get _) = some b
    rw [Option.some_get, h]
  exact Option.some.inj h1

/-- Pointwise ω-supremum on `DMap α β` over the constant finite domain `(c 0).dom`. -/
noncomputable def DMap.ωSupImpl {α : Type u} {β : Type v} [OmegaCompletePartialOrder β]
    (c : Chain (DMap α β)) : DMap α β where
  toFun a := by
    classical
    exact if h : a ∈ (c 0).dom then some (ωSup (DMap.chainAt c a h)) else none
  dom := (c 0).dom
  mem_dom a := by
    classical
    by_cases h : a ∈ (c 0).dom <;> simp [h]

noncomputable instance instOmegaCompletePartialOrderDMap {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder β] : OmegaCompletePartialOrder (DMap α β) where
  ωSup := DMap.ωSupImpl
  le_ωSup c i := by
    classical
    have hdom : (c 0).dom = (c i).dom := (c.monotone (Nat.zero_le i)).1
    refine ⟨hdom.symm, fun a b₁ b₂ h1 h2 => ?_⟩
    have ha : a ∈ (c 0).dom := by
      rw [hdom, (c i).mem_dom]; change ((c i).lookup a).isSome; simp [h1]
    simp only [DMap.lookup, DMap.ωSupImpl, ha, ↓reduceDIte, Option.some.injEq] at h2
    subst h2
    rw [← DMap.chainAt_eq_of_lookup c a ha i h1]
    exact le_ωSup (DMap.chainAt c a ha) i
  ωSup_le c m hm := by
    classical
    have hdom : (c 0).dom = m.dom := (hm 0).1
    refine ⟨hdom, fun a b₁ b₂ h1 h2 => ?_⟩
    have ha : a ∈ (c 0).dom := by
      rw [hdom, m.mem_dom]; change (m.lookup a).isSome; simp [h2]
    simp only [DMap.lookup, DMap.ωSupImpl, ha, ↓reduceDIte, Option.some.injEq] at h1
    subst h1
    apply ωSup_le
    intro i
    have hi : ((c i).lookup a).isSome :=
      (c i).mem_dom a |>.mp ((c.monotone (Nat.zero_le i)).1 ▸ ha)
    exact (hm i).2 a _ b₂ (Option.some_get hi).symm h2

theorem DMap.lookup_ωSup_of_mem {α : Type u} {β : Type v} [OmegaCompletePartialOrder β]
    (c : Chain (DMap α β)) {a : α} (ha : a ∈ (c 0).dom) :
    (ωSup c).lookup a = some (ωSup (DMap.chainAt c a ha)) := by
  classical
  change (if h : a ∈ (c 0).dom then some (ωSup (DMap.chainAt c a h)) else none) = _
  simp [ha]

theorem DMap.lookup_ωSup_of_not_mem {α : Type u} {β : Type v} [OmegaCompletePartialOrder β]
    (c : Chain (DMap α β)) {a : α} (ha : a ∉ (c 0).dom) :
    (ωSup c).lookup a = none := by
  classical
  change (if h : a ∈ (c 0).dom then some (ωSup (DMap.chainAt c a h)) else none) = none
  simp [ha]

theorem DMap.dom_ωSup {α : Type u} {β : Type v} [OmegaCompletePartialOrder β]
    (c : Chain (DMap α β)) : (ωSup c).dom = (c 0).dom := by
  change (DMap.ωSupImpl c).dom = (c 0).dom
  rfl

/-- `DMap.insert` is ω-Scott-continuous in `(b, m)`. -/
theorem DMap.insert_ωScottContinuous {α : Type u} {β : Type v} [DecidableEq α]
    [OmegaCompletePartialOrder β] (a : α) :
    ωScottContinuous (fun p : β × DMap α β => p.2.insert a p.1) := by
  have hmono : Monotone (fun p : β × DMap α β => p.2.insert a p.1) := by
    rintro ⟨b₁, m₁⟩ ⟨b₂, m₂⟩ ⟨hb, hm⟩
    refine ⟨?_, fun x v₁ v₂ h1 h2 => ?_⟩
    · change Insert.insert a m₁.dom = Insert.insert a m₂.dom
      rw [hm.1]
    · by_cases hxa : x = a
      · subst hxa; simp only [DMap.lookup_insert, Option.some.injEq] at h1 h2
        subst h1; subst h2; exact hb
      · rw [DMap.lookup_insert_of_ne hxa] at h1 h2
        exact hm.2 x v₁ v₂ h1 h2
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  apply DMap.ext_lookup
  intro x
  have hsup : ωSup c = (ωSup (c.map OrderHom.fst), ωSup (c.map OrderHom.snd)) := rfl
  let outC : Chain (DMap α β) := c.map ⟨fun p : β × DMap α β => p.2.insert a p.1, hmono⟩
  by_cases hxa : x = a
  · subst hxa
    have ha0 : x ∈ (outC 0).dom := by simp [outC]
    rw [hsup, DMap.lookup_insert, DMap.lookup_ωSup_of_mem outC ha0]
    congr 1; apply congrArg ωSup; ext i
    exact (DMap.chainAt_eq_of_lookup outC x ha0 i (DMap.lookup_insert x (c i).1 (c i).2)).symm
  · rw [hsup, DMap.lookup_insert_of_ne hxa]
    by_cases hx0 : x ∈ (c 0).2.dom
    · have hx0' : x ∈ (outC 0).dom := Finset.mem_insert_of_mem hx0
      rw [DMap.lookup_ωSup_of_mem (c.map OrderHom.snd) hx0, DMap.lookup_ωSup_of_mem outC hx0']
      congr 1; apply congrArg ωSup; ext i
      have his := ((c i).2.mem_dom x).mp ((c.monotone (Nat.zero_le i)).2.1 ▸ hx0)
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp his
      rw [DMap.chainAt_eq_of_lookup (c.map OrderHom.snd) x hx0 i hvi]
      exact (DMap.chainAt_eq_of_lookup outC x hx0' i
        (by
          change (DMap.insert a (c i).1 (c i).2).lookup x = some vi
          rw [DMap.lookup_insert_of_ne hxa]; exact hvi)).symm
    · have hx0' : x ∉ (outC 0).dom := by simp [outC, hxa, hx0]
      rw [DMap.lookup_ωSup_of_not_mem (c.map OrderHom.snd) hx0,
        DMap.lookup_ωSup_of_not_mem outC hx0']

/-- `DMap.erase` is ω-Scott-continuous. -/
theorem DMap.erase_ωScottContinuous {α : Type u} {β : Type v} [DecidableEq α]
    [OmegaCompletePartialOrder β] (a : α) :
    ωScottContinuous (DMap.erase a : DMap α β → DMap α β) := by
  have hmono : Monotone (DMap.erase a : DMap α β → DMap α β) := by
    intro m₁ m₂ hm
    refine ⟨?_, fun x v₁ v₂ h1 h2 => ?_⟩
    · change m₁.dom.erase a = m₂.dom.erase a
      rw [hm.1]
    · by_cases hxa : x = a
      · subst hxa; simp at h1
      · rw [DMap.lookup_erase_ne hxa] at h1 h2
        exact hm.2 x v₁ v₂ h1 h2
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  apply DMap.ext_lookup
  intro x
  let outC : Chain (DMap α β) := c.map ⟨DMap.erase a, hmono⟩
  by_cases hxa : x = a
  · subst hxa
    rw [DMap.lookup_erase_self, DMap.lookup_ωSup_of_not_mem outC (by simp [outC])]
  · rw [DMap.lookup_erase_ne hxa]
    by_cases hx0 : x ∈ (c 0).dom
    · have hx0' : x ∈ (outC 0).dom := Finset.mem_erase.mpr ⟨hxa, hx0⟩
      rw [DMap.lookup_ωSup_of_mem c hx0, DMap.lookup_ωSup_of_mem outC hx0']
      congr 1; apply congrArg ωSup; ext i
      have his := ((c i).mem_dom x).mp ((c.monotone (Nat.zero_le i)).1 ▸ hx0)
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp his
      rw [DMap.chainAt_eq_of_lookup c x hx0 i hvi]
      exact (DMap.chainAt_eq_of_lookup outC x hx0' i
        (by
          change (DMap.erase a (c i)).lookup x = some vi
          rw [DMap.lookup_erase_ne hxa]; exact hvi)).symm
    · have hx0' : x ∉ (outC 0).dom := by simp [outC, hx0]
      rw [DMap.lookup_ωSup_of_not_mem c hx0, DMap.lookup_ωSup_of_not_mem outC hx0']

/-- `DMap.map f` is ω-Scott-continuous whenever `f` is ω-Scott-continuous. -/
theorem DMap.map_ωScottContinuous {α : Type u} {β : Type v} {γ : Type w}
    [OmegaCompletePartialOrder β] [OmegaCompletePartialOrder γ]
    {f : β → γ} (hf : ωScottContinuous f) :
    ωScottContinuous (DMap.map f : DMap α β → DMap α γ) := by
  have hmono : Monotone (DMap.map f : DMap α β → DMap α γ) := by
    intro m₁ m₂ hm
    refine ⟨hm.1, fun a c₁ c₂ h1 h2 => ?_⟩
    simp only [DMap.lookup_map, Option.map_eq_some_iff] at h1 h2
    obtain ⟨b₁, hb1, rfl⟩ := h1
    obtain ⟨b₂, hb2, rfl⟩ := h2
    exact hf.monotone (hm.2 a b₁ b₂ hb1 hb2)
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  apply DMap.ext_lookup
  intro a
  let outC : Chain (DMap α γ) := c.map ⟨DMap.map f, hmono⟩
  by_cases ha0 : a ∈ (c 0).dom
  · rw [DMap.lookup_map, DMap.lookup_ωSup_of_mem c ha0, DMap.lookup_ωSup_of_mem outC ha0]
    simp only [Option.map_some, Option.some.injEq, hf.map_ωSup]
    apply congrArg ωSup; ext i
    have his := ((c i).mem_dom a).mp ((c.monotone (Nat.zero_le i)).1 ▸ ha0)
    obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp his
    change f (DMap.chainAt c a ha0 i) = DMap.chainAt outC a ha0 i
    rw [DMap.chainAt_eq_of_lookup c a ha0 i hvi]
    exact (DMap.chainAt_eq_of_lookup outC a ha0 i
      (by
        change ((c i).toFun a).map f = some (f vi)
        rw [hvi]; rfl)).symm
  · rw [DMap.lookup_map, DMap.lookup_ωSup_of_not_mem c ha0, DMap.lookup_ωSup_of_not_mem outC ha0]
    rfl

end Papers.arxiv_2201_00495

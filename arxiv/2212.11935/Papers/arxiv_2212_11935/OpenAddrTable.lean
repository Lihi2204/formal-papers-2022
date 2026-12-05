module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alif Ahmed, Farzana Ahmed Siddique, Kevin
   Skadron, "GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates
   and Analysis", arXiv:2212.11935, https://arxiv.org/abs/2212.11935. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11935.CacheFriendlyHash
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# GraphTango Open-Addressing Hash Table with Tombstones

This module formalizes the open-addressing hash-table operations with `empty`, `deleted`
(tombstone), and `occupied` slot markers from Section 5.1 of Alif Ahmed, Farzana Ahmed Siddique,
and Kevin Skadron, *GraphTango: A Hybrid Representation Format for Efficient Streaming Graph
Updates and Analysis* (`arXiv:2212.11935`, `main.tex:398`).

## Main definitions

* `Papers.arxiv_2212_11935.Slot` and `OpenAddrTable`: open-addressing slot states (`empty`,
  `deleted`, `occupied`) and table representation over `Fin m`.
* `Papers.arxiv_2212_11935.OpenAddrTable.WF`: probe-chain continuity, key uniqueness, and
  non-fullness invariant for open addressing with tombstones.
* `Papers.arxiv_2212_11935.OpenAddrTable.lookup`, `insert`, `delete`, `rehash`: executable
  probing algorithms with first-tombstone reuse on insertion and tombstone clearing on rehash.

## Main results

* `OpenAddrTable.lookup_eq_some_iff`, `OpenAddrTable.lookup_eq_none_iff`: soundness and
  completeness of probing lookup across tombstones.
* `OpenAddrTable.wf_delete`, `OpenAddrTable.lookup_delete`: deletion preserves `WF` and updates
  the abstract key-value map.
* `OpenAddrTable.wf_insert`, `OpenAddrTable.lookup_insert`: insertion (including first-tombstone
  reuse) preserves `WF` and updates the abstract key-value map.
* `OpenAddrTable.rehash_spec`: rehashing into capacity `m' > t.liveCount` yields a well-formed,
  tombstone-free table with identical lookup semantics.
-/

public section

namespace Papers.arxiv_2212_11935

/-- Entry state of a slot in GraphTango's open-addressing hash table (`main.tex:398`):
either empty, a deleted tombstone, or an occupied `{key, value}` pair. -/
inductive Slot (K V : Type*) where
  /-- Unoccupied slot that terminates probe chains. -/
  | empty
  /-- Tombstone marker left by deletion; skipped during lookup and reusable during insertion. -/
  | deleted
  /-- Valid stored `{key, value}` pair. -/
  | occupied (key : K) (val : V)
  deriving DecidableEq, Repr

namespace Slot

/-- Return `true` iff the slot holds a live `{key, value}` entry. -/
def isOccupied {K V : Type*} : Slot K V → Bool
  | .occupied _ _ => true
  | _ => false

/-- Return `true` iff the slot is `.empty`. -/
def isEmpty {K V : Type*} : Slot K V → Bool
  | .empty => true
  | _ => false

end Slot

/-- An open-addressing hash table of capacity `m` (`main.tex:398`). -/
@[ext]
structure OpenAddrTable (K V : Type*) (m : ℕ) where
  /-- Slot array indexed by `Fin m`. -/
  slots : Fin m → Slot K V

namespace OpenAddrTable

/-- The all-empty open-addressing hash table of capacity `m`. -/
def empty (K V : Type*) (m : ℕ) : OpenAddrTable K V m :=
  ⟨fun _ => .empty⟩

/-- Read slot `s` of `empty` gives `.empty`. -/
@[simp]
theorem empty_slots (K V : Type*) (m : ℕ) (s : Fin m) :
    (empty K V m).slots s = .empty := by
  rfl

/-- Update a single slot `s` of `t` to `x`. -/
def setSlot {K V : Type*} {m : ℕ} (t : OpenAddrTable K V m) (s : Fin m) (x : Slot K V) :
    OpenAddrTable K V m :=
  ⟨Function.update t.slots s x⟩

/-- Reading slot `s'` after `setSlot t s x` gives `Function.update t.slots s x s'`. -/
@[simp]
theorem setSlot_slots {K V : Type*} {m : ℕ} (t : OpenAddrTable K V m) (s s' : Fin m)
    (x : Slot K V) :
    (t.setSlot s x).slots s' = Function.update t.slots s x s' := by
  rfl

/-- Number of currently occupied (`live`) slots in `t`. -/
def liveCount {K V : Type*} {m : ℕ} (t : OpenAddrTable K V m) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun s => (t.slots s).isOccupied = true).card

/-- Number of `.empty` slots remaining in `t`. -/
def emptyCount {K V : Type*} {m : ℕ} (t : OpenAddrTable K V m) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun s => (t.slots s).isEmpty = true).card

/-- Predicate that `t` contains zero tombstone (`.deleted`) markers. -/
def NoTombstones {K V : Type*} {m : ℕ} (t : OpenAddrTable K V m) : Prop :=
  ∀ s : Fin m, t.slots s ≠ .deleted

/-- Well-formedness invariant for an open-addressing hash table with tombstones under probe
permutation family `π`:
1. Every key occurs in at most one occupied slot.
2. Every occupied key `k` at probe position `π k i` has no `.empty` slot at any earlier probe
   `π k j` (`j < i`).
3. At least one `.empty` slot exists (guaranteeing probe termination). -/
structure WF {K V : Type*} {m : ℕ} (π : K → Equiv.Perm (Fin m))
    (t : OpenAddrTable K V m) : Prop where
  /-- Each key appears in at most one occupied slot. -/
  uniqueKey : ∀ {s₁ s₂ : Fin m} {k : K} {v₁ v₂ : V},
    t.slots s₁ = .occupied k v₁ → t.slots s₂ = .occupied k v₂ → s₁ = s₂
  /-- Probe-chain continuity: no `.empty` slot precedes an occupied key along its probe sequence. -/
  probeChain : ∀ {k : K} {i : Fin m} {v : V},
    t.slots (π k i) = .occupied k v →
      ∀ j : Fin m, j.val < i.val → t.slots (π k j) ≠ .empty
  /-- At least one slot is `.empty`. -/
  existsEmpty : ∃ s : Fin m, t.slots s = .empty

/-- An empty table of positive capacity is well-formed. -/
theorem wf_empty {K V : Type*} {m : ℕ} (hm : 0 < m) (π : K → Equiv.Perm (Fin m)) :
    WF π (empty K V m) where
  uniqueKey h₁ _ := by cases h₁
  probeChain h := by cases h
  existsEmpty := ⟨⟨0, hm⟩, rfl⟩

/-- The empty table contains zero tombstones. -/
theorem noTombstones_empty (K V : Type*) (m : ℕ) : (empty K V m).NoTombstones :=
  fun _ h => by cases h

/-- Auxiliary probe loop searching for `k`, stopping at `.occupied k _` or `.empty`
(`main.tex:398`). -/
def findKeySlotAux {K V : Type*} [DecidableEq K] {m : ℕ} (t : OpenAddrTable K V m)
    (σ : Equiv.Perm (Fin m)) (k : K) : ℕ → ℕ → Option (Fin m)
  | 0, _ => none
  | rem + 1, idx =>
    if h : idx < m then
      let s := σ ⟨idx, h⟩
      match t.slots s with
      | .empty => none
      | .deleted => findKeySlotAux t σ k rem (idx + 1)
      | .occupied k' _ =>
        if k' = k then some s else findKeySlotAux t σ k rem (idx + 1)
    else none

/-- Locate the slot holding key `k` by open-addressing probing (`main.tex:398`). -/
def findKeySlot {K V : Type*} [DecidableEq K] {m : ℕ} (π : K → Equiv.Perm (Fin m))
    (t : OpenAddrTable K V m) (k : K) : Option (Fin m) :=
  findKeySlotAux t (π k) k m 0

/-- Look up the value associated with `k` in `t` (`main.tex:398`). -/
def lookup {K V : Type*} [DecidableEq K] {m : ℕ} (π : K → Equiv.Perm (Fin m))
    (t : OpenAddrTable K V m) (k : K) : Option V :=
  match findKeySlot π t k with
  | none => none
  | some s =>
    match t.slots s with
    | .occupied _ v => some v
    | _ => none

/-- Auxiliary probe loop for insertion (`main.tex:398`): probes until `k` or `.empty`, tracking the
first encountered `.deleted` tombstone so a fresh insertion reuses it. -/
def findInsertSlotAux {K V : Type*} [DecidableEq K] {m : ℕ} (t : OpenAddrTable K V m)
    (σ : Equiv.Perm (Fin m)) (k : K) : ℕ → ℕ → Option (Fin m) → Option (Fin m)
  | 0, _, firstDel => firstDel
  | rem + 1, idx, firstDel =>
    if h : idx < m then
      let s := σ ⟨idx, h⟩
      match t.slots s with
      | .empty => some (firstDel.getD s)
      | .deleted =>
        findInsertSlotAux t σ k rem (idx + 1) (firstDel.or (some s))
      | .occupied k' _ =>
        if k' = k then some s
        else findInsertSlotAux t σ k rem (idx + 1) firstDel
    else firstDel

/-- Determine the target slot for inserting `k` (existing slot if present, else first encountered
tombstone before the first `.empty` slot, else the first `.empty` slot, `main.tex:398`). -/
def findInsertSlot {K V : Type*} [DecidableEq K] {m : ℕ} (π : K → Equiv.Perm (Fin m))
    (t : OpenAddrTable K V m) (k : K) : Option (Fin m) :=
  findInsertSlotAux t (π k) k m 0 none

/-- Insert `(k, v)` into `t` following GraphTango's open-addressing insertion algorithm
(`main.tex:398`). -/
def insert {K V : Type*} [DecidableEq K] {m : ℕ} (π : K → Equiv.Perm (Fin m))
    (t : OpenAddrTable K V m) (k : K) (v : V) : OpenAddrTable K V m :=
  match findInsertSlot π t k with
  | none => t
  | some s => t.setSlot s (.occupied k v)

/-- Delete `k` from `t` by marking its occupied slot `.deleted` (tombstone) if found
(`main.tex:398`). -/
def delete {K V : Type*} [DecidableEq K] {m : ℕ} (π : K → Equiv.Perm (Fin m))
    (t : OpenAddrTable K V m) (k : K) : OpenAddrTable K V m :=
  match findKeySlot π t k with
  | none => t
  | some s => t.setSlot s .deleted

/-- Extract all live `(key, val)` pairs from `t`. -/
def entries {K V : Type*} {m : ℕ} (t : OpenAddrTable K V m) : List (K × V) :=
  (List.finRange m).filterMap fun s =>
    match t.slots s with
    | .occupied k v => some (k, v)
    | _ => none

/-- Rehash all live entries of `t` into a fresh tombstone-free table of capacity `m'` under probe
family `π'` (`main.tex:320-321, 335, 348`). -/
def rehash {K V : Type*} [DecidableEq K] {m m' : ℕ} (π' : K → Equiv.Perm (Fin m'))
    (t : OpenAddrTable K V m) : OpenAddrTable K V m' :=
  (entries t).foldl (fun acc kv => insert π' acc kv.1 kv.2) (empty K V m')

/-! ### Probe-loop correctness and invariant preservation -/

private theorem findKeySlotAux_spec {K V : Type*} [DecidableEq K] {m : ℕ}
    (t : OpenAddrTable K V m) (σ : Equiv.Perm (Fin m)) (k : K) :
    ∀ (rem idx : ℕ), idx + rem = m →
      (∀ i : Fin m, idx ≤ i.val → (∃ v, t.slots (σ i) = .occupied k v) →
        (∀ j : Fin m, idx ≤ j.val → j.val < i.val →
          t.slots (σ j) ≠ .empty ∧ ∀ v', t.slots (σ j) ≠ .occupied k v') →
        findKeySlotAux t σ k rem idx = some (σ i)) ∧
      ((∀ i : Fin m, idx ≤ i.val → ∀ v, t.slots (σ i) ≠ .occupied k v) →
        findKeySlotAux t σ k rem idx = none)
  | 0, idx, hsum => by
    constructor
    · intro i hi _ _; omega
    · intro _; rfl
  | rem + 1, idx, hsum => by
    have hidx : idx < m := by omega
    have ih := findKeySlotAux_spec t σ k rem (idx + 1) (by omega)
    constructor
    · intro i hi ⟨v, hv⟩ hpre
      dsimp only [findKeySlotAux]
      simp only [hidx, ↓reduceDIte]
      by_cases heq : idx = i.val
      · have hfin : (⟨idx, hidx⟩ : Fin m) = i := Fin.ext heq
        rw [hfin, hv]
        simp
      · have hlt : idx < i.val := by omega
        obtain ⟨hne_empty, hne_occ⟩ := hpre ⟨idx, hidx⟩ (le_refl idx) hlt
        cases hslot : t.slots (σ ⟨idx, hidx⟩) with
        | empty => exact absurd hslot hne_empty
        | deleted =>
          exact ih.1 i (by omega) ⟨v, hv⟩ fun j hj1 hj2 => hpre j (by omega) hj2
        | occupied k' v' =>
          have hne : k' ≠ k := fun hk => hne_occ v' (hk ▸ hslot)
          simp only [hne, ↓reduceIte]
          exact ih.1 i (by omega) ⟨v, hv⟩ fun j hj1 hj2 => hpre j (by omega) hj2
    · intro hnone
      dsimp only [findKeySlotAux]
      simp only [hidx, ↓reduceDIte]
      cases hslot : t.slots (σ ⟨idx, hidx⟩) with
      | empty => rfl
      | deleted =>
        exact ih.2 fun i hi v => hnone i (by omega) v
      | occupied k' v' =>
        have hne : k' ≠ k := fun hk => hnone ⟨idx, hidx⟩ (le_refl idx) v' (hk ▸ hslot)
        simp only [hne, ↓reduceIte]
        exact ih.2 fun i hi v => hnone i (by omega) v

private theorem findKeySlot_eq_some_of_occupied {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t)
    {s : Fin m} {k : K} {v : V} (hs : t.slots s = .occupied k v) :
    findKeySlot π t k = some s := by
  let i := (π k).symm s
  have hi : π k i = s := Equiv.apply_symm_apply (π k) s
  rw [← hi]
  refine (findKeySlotAux_spec t (π k) k m 0 (Nat.zero_add m)).1 i (Nat.zero_le _)
    ⟨v, by rwa [hi]⟩ ?_
  intro j _ hji
  refine ⟨hwf.probeChain (by rwa [hi]) j hji, fun v' hocc => ?_⟩
  have heq : π k j = π k i := hwf.uniqueKey hocc (by rwa [hi])
  have hj : j = i := (π k).injective heq
  omega

private theorem findKeySlot_eq_none_of_not_occupied {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} {k : K}
    (hnone : ∀ s : Fin m, ∀ v : V, t.slots s ≠ .occupied k v) :
    findKeySlot π t k = none :=
  (findKeySlotAux_spec t (π k) k m 0 (Nat.zero_add m)).2 fun i _ v => hnone (π k i) v

/-- **Lookup soundness and completeness (`main.tex:398`)**: in a well-formed table, `lookup π t k`
returns `some v` if and only if some slot holds `.occupied k v`. -/
theorem lookup_eq_some_iff {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t) (k : K) (v : V) :
    lookup π t k = some v ↔ ∃ s : Fin m, t.slots s = .occupied k v := by
  constructor
  · intro h
    dsimp only [lookup] at h
    cases hf : findKeySlot π t k with
    | none => simp [hf] at h
    | some s =>
      rw [hf] at h
      cases hs : t.slots s with
      | empty => simp [hs] at h
      | deleted => simp [hs] at h
      | occupied k' v' =>
        simp only [hs, Option.some.injEq] at h
        subst h
        by_cases hpres : ∃ s' v'', t.slots s' = .occupied k v''
        · obtain ⟨s', v'', hs'⟩ := hpres
          have hfs' := findKeySlot_eq_some_of_occupied hwf hs'
          rw [hf] at hfs'
          cases Option.some.inj hfs'
          rw [hs] at hs'
          cases hs'
          exact ⟨s, hs⟩
        · push Not at hpres
          have hfn := findKeySlot_eq_none_of_not_occupied (π := π) (t := t) hpres
          rw [hf] at hfn
          cases hfn
  · rintro ⟨s, hs⟩
    dsimp only [lookup]
    rw [findKeySlot_eq_some_of_occupied hwf hs]
    simp [hs]

/-- In a well-formed table, `lookup π t k = none` iff no slot holds key `k`. -/
theorem lookup_eq_none_iff {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t) (k : K) :
    lookup π t k = none ↔ ∀ s : Fin m, ∀ v : V, t.slots s ≠ .occupied k v := by
  constructor
  · intro h s v hs
    have hsome := (lookup_eq_some_iff hwf k v).mpr ⟨s, hs⟩
    rw [h] at hsome
    cases hsome
  · intro h
    dsimp only [lookup]
    rw [findKeySlot_eq_none_of_not_occupied h]

/-- Looking up any key in the empty table returns `none`. -/
@[simp]
theorem lookup_empty {K V : Type*} [DecidableEq K] {m : ℕ} (hm : 0 < m)
    (π : K → Equiv.Perm (Fin m)) (k : K) :
    lookup π (empty K V m) k = none :=
  (lookup_eq_none_iff (wf_empty hm π) k).mpr fun _ _ h => by cases h

/-- **Deletion preserves well-formedness (`main.tex:398`)**: marking the target slot `.deleted`
preserves all remaining probe chains, key uniqueness, and existence of an `.empty` slot. -/
theorem wf_delete {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t) (k : K) :
    WF π (delete π t k) := by
  dsimp only [delete]
  cases hf : findKeySlot π t k with
  | none => exact hwf
  | some s₀ =>
    have hs₀_not_empty : t.slots s₀ ≠ .empty := by
      intro hemp
      by_cases hpres : ∃ s v, t.slots s = .occupied k v
      · obtain ⟨s, v, hsv⟩ := hpres
        have hfs := findKeySlot_eq_some_of_occupied hwf hsv
        rw [hf] at hfs
        cases Option.some.inj hfs
        rw [hemp] at hsv
        cases hsv
      · push Not at hpres
        have hfn := findKeySlot_eq_none_of_not_occupied (π := π) (t := t) hpres
        rw [hf] at hfn
        cases hfn
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ s₂ k' v₁ v₂ h₁ h₂
      rw [setSlot_slots] at h₁ h₂
      have hs₁ : s₁ ≠ s₀ := by intro heq; subst heq; simp at h₁
      have hs₂ : s₂ ≠ s₀ := by intro heq; subst heq; simp at h₂
      rw [Function.update_of_ne hs₁] at h₁
      rw [Function.update_of_ne hs₂] at h₂
      exact hwf.uniqueKey h₁ h₂
    · intro k' i v hi j hji
      rw [setSlot_slots] at hi ⊢
      have his₀ : π k' i ≠ s₀ := by
        intro heq; rw [heq, Function.update_self] at hi; cases hi
      rw [Function.update_of_ne his₀] at hi
      by_cases hjs₀ : π k' j = s₀
      · rw [hjs₀, Function.update_self]; intro h; cases h
      · rw [Function.update_of_ne hjs₀]
        exact hwf.probeChain hi j hji
    · obtain ⟨se, hse⟩ := hwf.existsEmpty
      have hne : se ≠ s₀ := fun heq => hs₀_not_empty (heq ▸ hse)
      exact ⟨se, by rw [setSlot_slots, Function.update_of_ne hne, hse]⟩

/-- **Deletion correctness (`main.tex:398`)**: deleting `k` removes `k` and leaves every other key's
binding unchanged. -/
theorem lookup_delete {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t) (k k' : K) :
    lookup π (delete π t k) k' = if k' = k then none else lookup π t k' := by
  have hwf' := wf_delete hwf k
  split_ifs with hkk'
  · subst hkk'
    refine (lookup_eq_none_iff hwf' k').mpr fun s v hs => ?_
    dsimp only [delete] at hs
    cases hf : findKeySlot π t k' with
    | none =>
      rw [hf] at hs
      have hfs := findKeySlot_eq_some_of_occupied hwf hs
      rw [hf] at hfs
      cases hfs
    | some s₀ =>
      rw [hf, setSlot_slots] at hs
      by_cases hss₀ : s = s₀
      · subst hss₀; simp at hs
      · rw [Function.update_of_ne hss₀] at hs
        have hfs := findKeySlot_eq_some_of_occupied hwf hs
        rw [hf] at hfs
        exact hss₀ (Option.some.inj hfs).symm
  · cases hval : lookup π t k' with
    | none =>
      have hnone := (lookup_eq_none_iff hwf k').mp hval
      refine (lookup_eq_none_iff hwf' k').mpr fun s v hs => ?_
      dsimp only [delete] at hs
      cases hf : findKeySlot π t k with
      | none => rw [hf] at hs; exact hnone s v hs
      | some s₀ =>
        rw [hf, setSlot_slots] at hs
        by_cases hss₀ : s = s₀
        · subst hss₀; simp at hs
        · rw [Function.update_of_ne hss₀] at hs; exact hnone s v hs
    | some v =>
      obtain ⟨s, hs⟩ := (lookup_eq_some_iff hwf k' v).mp hval
      refine (lookup_eq_some_iff hwf' k' v).mpr ⟨s, ?_⟩
      dsimp only [delete]
      cases hf : findKeySlot π t k with
      | none => exact hs
      | some s₀ =>
        have hss₀ : s ≠ s₀ := by
          intro heq
          subst heq
          by_cases hpres : ∃ s₁ v₁, t.slots s₁ = .occupied k v₁
          · obtain ⟨s₁, v₁, hs₁⟩ := hpres
            have hfs₁ := findKeySlot_eq_some_of_occupied hwf hs₁
            rw [hf] at hfs₁
            cases Option.some.inj hfs₁
            rw [hs] at hs₁
            cases hs₁
            exact hkk' rfl
          · push Not at hpres
            have hfn := findKeySlot_eq_none_of_not_occupied (π := π) (t := t) hpres
            rw [hf] at hfn
            cases hfn
        rw [setSlot_slots, Function.update_of_ne hss₀, hs]

/-- Deletion never decreases `emptyCount` (tombstones do not overwrite `.empty` slots). -/
theorem emptyCount_le_delete {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t) (k : K) :
    t.emptyCount ≤ (delete π t k).emptyCount := by
  dsimp only [delete]
  cases hf : findKeySlot π t k with
  | none => exact le_refl _
  | some s₀ =>
    have hs₀_ne : t.slots s₀ ≠ .empty := by
      intro hemp
      by_cases hpres : ∃ s v, t.slots s = .occupied k v
      · obtain ⟨s, v, hsv⟩ := hpres
        have hfs := findKeySlot_eq_some_of_occupied hwf hsv
        rw [hf] at hfs
        cases Option.some.inj hfs
        rw [hemp] at hsv; cases hsv
      · push Not at hpres
        have hfn := findKeySlot_eq_none_of_not_occupied (π := π) (t := t) hpres
        rw [hf] at hfn; cases hfn
    dsimp only [emptyCount]
    refine Finset.card_le_card fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have hemp : t.slots s = .empty := by
      cases h : t.slots s <;> simp [h, Slot.isEmpty] at hs ⊢
    have hne : s ≠ s₀ := fun h => hs₀_ne (h ▸ hemp)
    rw [setSlot_slots, Function.update_of_ne hne, hemp]
    rfl

private theorem findInsertSlotAux_of_occupied {K V : Type*} [DecidableEq K] {m : ℕ}
    (t : OpenAddrTable K V m) (σ : Equiv.Perm (Fin m)) (k : K) :
    ∀ (rem idx : ℕ) (firstDel : Option (Fin m)), idx + rem = m →
      ∀ (i : Fin m), idx ≤ i.val → (∃ v, t.slots (σ i) = .occupied k v) →
      (∀ j : Fin m, idx ≤ j.val → j.val < i.val →
        t.slots (σ j) ≠ .empty ∧ ∀ v', t.slots (σ j) ≠ .occupied k v') →
      findInsertSlotAux t σ k rem idx firstDel = some (σ i)
  | 0, idx, _, hsum, i, hi, _, _ => by omega
  | rem + 1, idx, firstDel, hsum, i, hi, ⟨v, hv⟩, hpre => by
    have hidx : idx < m := by omega
    dsimp only [findInsertSlotAux]
    simp only [hidx, ↓reduceDIte]
    by_cases heq : idx = i.val
    · have hfin : (⟨idx, hidx⟩ : Fin m) = i := Fin.ext heq
      rw [hfin, hv]
      simp
    · have hlt : idx < i.val := by omega
      obtain ⟨hne_empty, hne_occ⟩ := hpre ⟨idx, hidx⟩ (le_refl idx) hlt
      cases hslot : t.slots (σ ⟨idx, hidx⟩) with
      | empty => exact absurd hslot hne_empty
      | deleted =>
        exact findInsertSlotAux_of_occupied t σ k rem (idx + 1)
          (firstDel.or (some (σ ⟨idx, hidx⟩))) (by omega) i (by omega) ⟨v, hv⟩
          fun j hj1 hj2 => hpre j (by omega) hj2
      | occupied k' v' =>
        have hne : k' ≠ k := fun hk => hne_occ v' (hk ▸ hslot)
        simp only [hne, ↓reduceIte]
        exact findInsertSlotAux_of_occupied t σ k rem (idx + 1) firstDel (by omega) i (by omega)
          ⟨v, hv⟩ fun j hj1 hj2 => hpre j (by omega) hj2

private theorem findInsertSlotAux_of_absent {K V : Type*} [DecidableEq K] {m : ℕ}
    (t : OpenAddrTable K V m) (σ : Equiv.Perm (Fin m)) (k : K) :
    ∀ (rem idx : ℕ) (firstDel : Option (Fin m)), idx + rem = m →
      (∀ i : Fin m, idx ≤ i.val → ∀ v, t.slots (σ i) ≠ .occupied k v) →
      (∃ i : Fin m, idx ≤ i.val ∧ t.slots (σ i) = .empty) →
      (∀ d : Fin m, firstDel = some d →
        ∃ j₀ : Fin m, σ j₀ = d ∧ t.slots d = .deleted ∧
          ∀ j : Fin m, j.val < j₀.val → t.slots (σ j) ≠ .empty) →
      (∀ j : Fin m, j.val < idx → t.slots (σ j) ≠ .empty) →
      ∃ s : Fin m, findInsertSlotAux t σ k rem idx firstDel = some s ∧
        (t.slots s = .empty ∨ t.slots s = .deleted) ∧
        (∃ i₀ : Fin m, σ i₀ = s ∧ ∀ j : Fin m, j.val < i₀.val → t.slots (σ j) ≠ .empty)
  | 0, idx, _, hsum, _, ⟨i, hi, _⟩, _, _ => by omega
  | rem + 1, idx, firstDel, hsum, hnone, hex, hfd, hprev => by
    have hidx : idx < m := by omega
    dsimp only [findInsertSlotAux]
    simp only [hidx, ↓reduceDIte]
    cases hslot : t.slots (σ ⟨idx, hidx⟩) with
    | empty =>
      cases firstDel with
      | none =>
        refine ⟨σ ⟨idx, hidx⟩, rfl, Or.inl hslot, ⟨idx, hidx⟩, rfl, hprev⟩
      | some d =>
        obtain ⟨j₀, hj₀, hdel, hchain⟩ := hfd d rfl
        exact ⟨d, rfl, Or.inr hdel, j₀, hj₀, hchain⟩
    | deleted =>
      have hex' : ∃ i : Fin m, idx + 1 ≤ i.val ∧ t.slots (σ i) = .empty := by
        obtain ⟨i, hi, hemp⟩ := hex
        have hne : i.val ≠ idx := fun heq => by
          have hfin : i = ⟨idx, hidx⟩ := Fin.ext heq
          rw [hfin, hslot] at hemp; cases hemp
        exact ⟨i, by omega, hemp⟩
      have hfd' : ∀ d : Fin m, (firstDel.or (some (σ ⟨idx, hidx⟩))) = some d →
          ∃ j₀ : Fin m, σ j₀ = d ∧ t.slots d = .deleted ∧
            ∀ j : Fin m, j.val < j₀.val → t.slots (σ j) ≠ .empty := by
        intro d hd
        cases firstDel with
        | none =>
          have hdeq : σ ⟨idx, hidx⟩ = d := Option.some.inj hd
          exact ⟨⟨idx, hidx⟩, hdeq, hdeq ▸ hslot, hprev⟩
        | some d₀ =>
          exact hfd d hd
      have hprev' : ∀ j : Fin m, j.val < idx + 1 → t.slots (σ j) ≠ .empty := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hprev j hlt
        · have hfin : j = ⟨idx, hidx⟩ := Fin.ext heq
          rw [hfin, hslot]; intro h; cases h
      exact findInsertSlotAux_of_absent t σ k rem (idx + 1)
        (firstDel.or (some (σ ⟨idx, hidx⟩))) (by omega)
        (fun i hi v => hnone i (by omega) v) hex' hfd' hprev'
    | occupied k' v' =>
      have hne : k' ≠ k := fun hk => hnone ⟨idx, hidx⟩ (le_refl idx) v' (hk ▸ hslot)
      simp only [hne, ↓reduceIte]
      have hex' : ∃ i : Fin m, idx + 1 ≤ i.val ∧ t.slots (σ i) = .empty := by
        obtain ⟨i, hi, hemp⟩ := hex
        have hne' : i.val ≠ idx := fun heq => by
          have hfin : i = ⟨idx, hidx⟩ := Fin.ext heq
          rw [hfin, hslot] at hemp; cases hemp
        exact ⟨i, by omega, hemp⟩
      have hprev' : ∀ j : Fin m, j.val < idx + 1 → t.slots (σ j) ≠ .empty := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hprev j hlt
        · have hfin : j = ⟨idx, hidx⟩ := Fin.ext heq
          rw [hfin, hslot]; intro h; cases h
      exact findInsertSlotAux_of_absent t σ k rem (idx + 1) firstDel (by omega)
        (fun i hi v => hnone i (by omega) v) hex' hfd hprev'

/-- If `2 ≤ t.emptyCount`, then there exist two distinct `.empty` slots in `t`. -/
theorem exists_two_empty_of_two_le_emptyCount {K V : Type*} {m : ℕ}
    {t : OpenAddrTable K V m} (h : 2 ≤ t.emptyCount) :
    ∃ s₁ s₂ : Fin m, s₁ ≠ s₂ ∧ t.slots s₁ = .empty ∧ t.slots s₂ = .empty := by
  have h1lt : 1 < ((Finset.univ : Finset (Fin m)).filter
      fun s => (t.slots s).isEmpty = true).card := by
    dsimp only [emptyCount] at h; omega
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp h1lt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
  refine ⟨s₁, s₂, hne, ?_, ?_⟩
  · cases hslot : t.slots s₁ <;> simp [hslot, Slot.isEmpty] at hs₁ ⊢
  · cases hslot : t.slots s₂ <;> simp [hslot, Slot.isEmpty] at hs₂ ⊢

private theorem findInsertSlot_of_occupied {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t)
    {k : K} {s : Fin m} {v₀ : V} (hs : t.slots s = .occupied k v₀) :
    findInsertSlot π t k = some s := by
  let i := (π k).symm s
  have hi : π k i = s := Equiv.apply_symm_apply (π k) s
  dsimp only [findInsertSlot]
  rw [← hi]
  refine findInsertSlotAux_of_occupied t (π k) k m 0 none (Nat.zero_add m) i (Nat.zero_le _)
    ⟨v₀, by rwa [hi]⟩ ?_
  intro j _ hji
  refine ⟨hwf.probeChain (by rwa [hi]) j hji, fun v' hocc => ?_⟩
  have heq := (π k).injective (hwf.uniqueKey hocc (by rwa [hi]))
  omega

/-- **Insertion preserves well-formedness (`main.tex:398`)**: when either `k` is already present or
at least two `.empty` slots exist (`2 ≤ t.emptyCount`), `insert π t k v` preserves `WF π`. -/
theorem wf_insert {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t)
    (k : K) (v : V) (hroom : (∃ s v₀, t.slots s = .occupied k v₀) ∨ 2 ≤ t.emptyCount) :
    WF π (insert π t k v) := by
  by_cases hpres : ∃ s v₀, t.slots s = .occupied k v₀
  · obtain ⟨s, v₀, hs⟩ := hpres
    have hfind : findInsertSlot π t k = some s := findInsertSlot_of_occupied hwf hs
    dsimp only [insert]
    rw [hfind]
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ s₂ k' v₁ v₂ h₁ h₂
      rw [setSlot_slots] at h₁ h₂
      by_cases h1 : s₁ = s <;> by_cases h2 : s₂ = s
      · rw [h1, h2]
      · subst h1
        rw [Function.update_self] at h₁
        cases h₁
        rw [Function.update_of_ne h2] at h₂
        exact absurd (hwf.uniqueKey h₂ hs) h2
      · subst h2
        rw [Function.update_self] at h₂
        cases h₂
        rw [Function.update_of_ne h1] at h₁
        exact absurd (hwf.uniqueKey h₁ hs) h1
      · rw [Function.update_of_ne h1] at h₁
        rw [Function.update_of_ne h2] at h₂
        exact hwf.uniqueKey h₁ h₂
    · intro k' i' v' hi' j hji
      rw [setSlot_slots] at hi' ⊢
      by_cases hj : π k' j = s
      · rw [hj, Function.update_self]; intro h; cases h
      · rw [Function.update_of_ne hj]
        by_cases hi_s : π k' i' = s
        · rw [hi_s, Function.update_self] at hi'
          cases hi'
          exact hwf.probeChain (hi_s ▸ hs) j hji
        · rw [Function.update_of_ne hi_s] at hi'
          exact hwf.probeChain hi' j hji
    · obtain ⟨se, hse⟩ := hwf.existsEmpty
      have hne : se ≠ s := fun heq => by rw [heq, hs] at hse; cases hse
      exact ⟨se, by rw [setSlot_slots, Function.update_of_ne hne, hse]⟩
  · have htwo : 2 ≤ t.emptyCount := hroom.resolve_left hpres
    push Not at hpres
    obtain ⟨se, hse⟩ := hwf.existsEmpty
    obtain ⟨s, hfind, _, i₀, hi₀, hchain⟩ :=
      findInsertSlotAux_of_absent t (π k) k m 0 none (Nat.zero_add m)
        (fun i _ v' => hpres (π k i) v')
        ⟨(π k).symm se, Nat.zero_le _, by rwa [Equiv.apply_symm_apply]⟩
        (fun _ h => by cases h)
        (fun _ hj => absurd hj (Nat.not_lt_zero _))
    dsimp only [insert]
    rw [show findInsertSlot π t k = some s from hfind]
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ s₂ k' v₁ v₂ h₁ h₂
      rw [setSlot_slots] at h₁ h₂
      by_cases h1 : s₁ = s <;> by_cases h2 : s₂ = s
      · rw [h1, h2]
      · subst h1
        rw [Function.update_self] at h₁
        cases h₁
        rw [Function.update_of_ne h2] at h₂
        exact absurd h₂ (hpres s₂ v₂)
      · subst h2
        rw [Function.update_self] at h₂
        cases h₂
        rw [Function.update_of_ne h1] at h₁
        exact absurd h₁ (hpres s₁ v₁)
      · rw [Function.update_of_ne h1] at h₁
        rw [Function.update_of_ne h2] at h₂
        exact hwf.uniqueKey h₁ h₂
    · intro k' i' v' hi' j hji
      rw [setSlot_slots] at hi' ⊢
      by_cases hj : π k' j = s
      · rw [hj, Function.update_self]; intro h; cases h
      · rw [Function.update_of_ne hj]
        by_cases hi_s : π k' i' = s
        · rw [hi_s, Function.update_self] at hi'
          cases hi'
          have hi_eq : i' = i₀ := (π k).injective (hi_s.trans hi₀.symm)
          exact hchain j (hi_eq ▸ hji)
        · rw [Function.update_of_ne hi_s] at hi'
          exact hwf.probeChain hi' j hji
    · obtain ⟨e₁, e₂, hne, he₁, he₂⟩ := exists_two_empty_of_two_le_emptyCount htwo
      by_cases hs1 : e₁ = s
      · exact ⟨e₂, by rw [setSlot_slots, Function.update_of_ne (fun h => hne (hs1.trans h.symm)),
          he₂]⟩
      · exact ⟨e₁, by rw [setSlot_slots, Function.update_of_ne hs1, he₁]⟩

/-- **Insertion correctness (`main.tex:398`)**: inserting `(k, v)` sets `lookup k = some v` and
leaves every other key `k' ≠ k` unchanged. -/
theorem lookup_insert {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t)
    (k : K) (v : V) (hroom : (∃ s v₀, t.slots s = .occupied k v₀) ∨ 2 ≤ t.emptyCount) (k' : K) :
    lookup π (insert π t k v) k' = if k' = k then some v else lookup π t k' := by
  have hwf' := wf_insert hwf k v hroom
  have hfind_some : ∃ s, findInsertSlot π t k = some s ∧
      ((∃ v₀, t.slots s = .occupied k v₀) ∨
        ((∀ s' v', t.slots s' ≠ .occupied k v') ∧
          (t.slots s = .empty ∨ t.slots s = .deleted))) := by
    by_cases hpres : ∃ s v₀, t.slots s = .occupied k v₀
    · obtain ⟨s, v₀, hs⟩ := hpres
      exact ⟨s, findInsertSlot_of_occupied hwf hs, Or.inl ⟨v₀, hs⟩⟩
    · push Not at hpres
      obtain ⟨se, hse⟩ := hwf.existsEmpty
      obtain ⟨s, hfind, hkind, _, _, _⟩ :=
        findInsertSlotAux_of_absent t (π k) k m 0 none (Nat.zero_add m)
          (fun i _ v' => hpres (π k i) v')
          ⟨(π k).symm se, Nat.zero_le _, by rwa [Equiv.apply_symm_apply]⟩
          (fun _ h => by cases h)
          (fun _ hj => absurd hj (Nat.not_lt_zero _))
      exact ⟨s, hfind, Or.inr ⟨hpres, hkind⟩⟩
  obtain ⟨s, hfind, hspec⟩ := hfind_some
  split_ifs with hkk'
  · subst hkk'
    refine (lookup_eq_some_iff hwf' k' v).mpr ⟨s, ?_⟩
    dsimp only [insert]
    rw [hfind, setSlot_slots, Function.update_self]
  · cases hval : lookup π t k' with
    | none =>
      have hnone := (lookup_eq_none_iff hwf k').mp hval
      refine (lookup_eq_none_iff hwf' k').mpr fun s' v' hs' => ?_
      dsimp only [insert] at hs'
      rw [hfind, setSlot_slots] at hs'
      by_cases hss' : s' = s
      · subst hss'
        rw [Function.update_self] at hs'
        cases hs'
        exact hkk' rfl
      · rw [Function.update_of_ne hss'] at hs'
        exact hnone s' v' hs'
    | some v' =>
      obtain ⟨s', hs'⟩ := (lookup_eq_some_iff hwf k' v').mp hval
      refine (lookup_eq_some_iff hwf' k' v').mpr ⟨s', ?_⟩
      dsimp only [insert]
      rw [hfind, setSlot_slots]
      have hss' : s' ≠ s := by
        intro heq
        subst heq
        rcases hspec with ⟨v₀, hs₀⟩ | ⟨_, hkind⟩
        · rw [hs'] at hs₀; cases hs₀; exact hkk' rfl
        · rcases hkind with h1 | h2 <;> rw [hs'] at * <;> cases ‹_›
      rw [Function.update_of_ne hss', hs']

/-- Updating an already-present key overwrites its occupied slot in place without consuming any
`.empty` slot. -/
theorem emptyCount_le_insert_of_occupied {K V : Type*} [DecidableEq K] {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t)
    {k : K} {s₀ : Fin m} {v₀ : V} (hs₀ : t.slots s₀ = .occupied k v₀) (v : V) :
    t.emptyCount ≤ (insert π t k v).emptyCount := by
  have hfind : findInsertSlot π t k = some s₀ := findInsertSlot_of_occupied hwf hs₀
  dsimp only [insert, emptyCount]
  rw [hfind]
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  have hs_emp : t.slots s = .empty := by
    cases h : t.slots s <;> simp [h, Slot.isEmpty] at hs ⊢
  have hne : s ≠ s₀ := fun h => by rw [h, hs₀] at hs_emp; cases hs_emp
  rw [setSlot_slots, Function.update_of_ne hne, hs_emp]; rfl

/-- Insertion decreases `emptyCount` by at most `1`. -/
theorem emptyCount_le_insert_add_one {K V : Type*} [DecidableEq K] {m : ℕ}
    (π : K → Equiv.Perm (Fin m)) (t : OpenAddrTable K V m) (k : K) (v : V) :
    t.emptyCount ≤ (insert π t k v).emptyCount + 1 := by
  dsimp only [insert]
  cases hf : findInsertSlot π t k with
  | none => exact Nat.le_succ _
  | some s =>
    dsimp only [emptyCount]
    have hsub : ((Finset.univ : Finset (Fin m)).filter fun s' => (t.slots s').isEmpty = true) ⊆
        Insert.insert s ((Finset.univ : Finset (Fin m)).filter fun s' =>
          ((t.setSlot s (.occupied k v)).slots s').isEmpty = true) := by
      intro s' hs'
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
      by_cases h : s' = s
      · exact Or.inl h
      · exact Or.inr (by rw [setSlot_slots, Function.update_of_ne h]; exact hs')
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Insertion into a tombstone-free table preserves `NoTombstones`. -/
theorem noTombstones_insert {K V : Type*} [DecidableEq K] {m : ℕ}
    (π : K → Equiv.Perm (Fin m)) (t : OpenAddrTable K V m) (k : K) (v : V)
    (hnt : t.NoTombstones) :
    (insert π t k v).NoTombstones := by
  dsimp only [insert]
  cases hf : findInsertSlot π t k with
  | none => exact hnt
  | some s =>
    intro s'
    rw [setSlot_slots]
    by_cases h : s' = s
    · rw [h, Function.update_self]; intro hd; cases hd
    · rw [Function.update_of_ne h]; exact hnt s'

/-- `emptyCount` of the empty table of capacity `m` equals `m`. -/
@[simp]
theorem emptyCount_empty (K V : Type*) (m : ℕ) : (empty K V m).emptyCount = m := by
  simp [emptyCount, Slot.isEmpty]

private theorem foldl_insert_spec {K V : Type*} [DecidableEq K] {m' : ℕ}
    (π' : K → Equiv.Perm (Fin m')) :
    ∀ (l : List (K × V)) (acc : OpenAddrTable K V m'),
      acc.WF π' → acc.NoTombstones → l.length + 1 ≤ acc.emptyCount →
      (l.map Prod.fst).Nodup → (∀ kv ∈ l, lookup π' acc kv.1 = none) →
      let res := l.foldl (fun a kv => insert π' a kv.1 kv.2) acc
      res.WF π' ∧ res.NoTombstones ∧
        (∀ k : K, lookup π' res k =
          match l.find? (fun kv => decide (kv.1 = k)) with
          | some kv => some kv.2
          | none => lookup π' acc k)
  | [], acc, hwf, hnt, _, _, _ => ⟨hwf, hnt, fun _ => rfl⟩
  | kv :: rest, acc, hwf, hnt, hcap, hnodup, hdisj => by
    have htwo : 2 ≤ acc.emptyCount := by simp only [List.length_cons] at hcap; omega
    have hwf1 : (insert π' acc kv.1 kv.2).WF π' := wf_insert hwf kv.1 kv.2 (Or.inr htwo)
    have hnt1 : (insert π' acc kv.1 kv.2).NoTombstones :=
      noTombstones_insert π' acc kv.1 kv.2 hnt
    have hec1 : acc.emptyCount ≤ (insert π' acc kv.1 kv.2).emptyCount + 1 :=
      emptyCount_le_insert_add_one π' acc kv.1 kv.2
    have hcap1 : rest.length + 1 ≤ (insert π' acc kv.1 kv.2).emptyCount := by
      simp only [List.length_cons] at hcap; omega
    have hnodup' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hnotmem : kv.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnodup).1
    have hdisj1 : ∀ p ∈ rest, lookup π' (insert π' acc kv.1 kv.2) p.1 = none := by
      intro p hp
      have hne : p.1 ≠ kv.1 := fun h => hnotmem (h ▸ List.mem_map_of_mem hp)
      rw [lookup_insert hwf kv.1 kv.2 (Or.inr htwo) p.1,
        ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact hdisj p (List.mem_cons_of_mem kv hp)
    obtain ⟨hwfR, hntR, hlookR⟩ :=
      foldl_insert_spec π' rest (insert π' acc kv.1 kv.2) hwf1 hnt1 hcap1 hnodup' hdisj1
    refine ⟨hwfR, hntR, fun k => ?_⟩
    dsimp only [List.foldl_cons]
    rw [hlookR k]
    by_cases hk : kv.1 = k
    · subst hk
      have hfind_rest : rest.find? (fun p => decide (p.1 = kv.1)) = none := by
        rw [List.find?_eq_none]
        intro p hp hdec
        exact hnotmem ((of_decide_eq_true hdec) ▸ List.mem_map_of_mem hp)
      rw [hfind_rest, List.find?_cons_of_pos (p := fun p : K × V => decide (p.1 = kv.1))
        (decide_eq_true rfl)]
      rw [lookup_insert hwf kv.1 kv.2 (Or.inr htwo) kv.1]
      simp
    · rw [List.find?_cons_of_neg (by simp [hk])]
      cases hfr : rest.find? (fun p => decide (p.1 = k)) with
      | some p => rfl
      | none =>
        rw [lookup_insert hwf kv.1 kv.2 (Or.inr htwo) k]
        simp [Ne.symm hk]

private theorem entries_spec {K V : Type*} {m : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t) :
    (entries t).length = t.liveCount ∧
    ((entries t).map Prod.fst).Nodup ∧
    (∀ k v, (k, v) ∈ entries t ↔ ∃ s : Fin m, t.slots s = .occupied k v) := by
  have hmem : ∀ kv : K × V, kv ∈ entries t ↔ ∃ s : Fin m, t.slots s = .occupied kv.1 kv.2 := by
    intro ⟨k, v⟩
    simp only [entries, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨s, hs⟩
      cases hslot : t.slots s with
      | empty => simp [hslot] at hs
      | deleted => simp [hslot] at hs
      | occupied k' v' =>
        simp only [hslot, Option.some.injEq, Prod.mk.injEq] at hs
        exact ⟨s, hs.1 ▸ hs.2 ▸ hslot⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, by simp [hs]⟩
  have hlen : (entries t).length = t.liveCount := by
    dsimp only [entries, liveCount]
    have hmap : (List.finRange m).filterMap
        (fun s => match t.slots s with | .occupied k v => some (k, v) | _ => none) =
        ((List.finRange m).filter fun s => (t.slots s).isOccupied).filterMap
        (fun s => match t.slots s with | .occupied k v => some (k, v) | _ => none) := by
      induction List.finRange m with
      | nil => rfl
      | cons a l ih =>
        cases hslot : t.slots a <;>
          simp only [List.filterMap_cons, List.filter_cons, hslot, Slot.isOccupied,
            Bool.false_eq_true, ↓reduceIte, ih]
    rw [hmap]
    have hlen_fm : ∀ (l : List (Fin m)),
        (l.filter fun s => (t.slots s).isOccupied).length =
        ((l.filter fun s => (t.slots s).isOccupied).filterMap
          fun s => match t.slots s with | .occupied k v => some (k, v) | _ => none).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        cases hslot : t.slots a with
        | empty =>
          have hf : (Slot.empty : Slot K V).isOccupied = false := rfl
          simp only [List.filter_cons, hslot, hf, Bool.false_eq_true, ↓reduceIte]
          exact ih
        | deleted =>
          have hf : (Slot.deleted : Slot K V).isOccupied = false := rfl
          simp only [List.filter_cons, hslot, hf, Bool.false_eq_true, ↓reduceIte]
          exact ih
        | occupied k v =>
          have ht : (Slot.occupied k v).isOccupied = true := rfl
          simp only [List.filter_cons, hslot, ht, ↓reduceIte, List.filterMap_cons,
            List.length_cons]
          exact congrArg (· + 1) ih
    rw [← hlen_fm]
    have hnod : (List.finRange m).Nodup := List.nodup_finRange m
    have hcard : ((Finset.univ : Finset (Fin m)).filter fun s =>
        (t.slots s).isOccupied = true).card =
        ((List.finRange m).filter fun s => (t.slots s).isOccupied).length := by
      rw [← List.toFinset_card_of_nodup (hnod.filter _)]
      congr 1
      ext s
      simp
    exact hcard.symm
  have hnodup : ((entries t).map Prod.fst).Nodup := by
    dsimp only [entries]
    have hgen : ∀ (l : List (Fin m)), l.Nodup →
        ((l.filterMap fun s =>
            match t.slots s with | .occupied k v => some (k, v) | _ => none).map Prod.fst).Nodup :=
      by
      intro l hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
        cases hslot : t.slots a with
        | empty => simp [hslot, ih hrest]
        | deleted => simp [hslot, ih hrest]
        | occupied k v =>
          simp only [List.filterMap_cons, hslot, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hrest⟩
          intro hmem_rest
          simp only [List.mem_map, List.mem_filterMap] at hmem_rest
          obtain ⟨⟨k', v'⟩, ⟨s', hs'mem, hs'slot⟩, rfl⟩ := hmem_rest
          cases hss' : t.slots s' with
          | empty => simp [hss'] at hs'slot
          | deleted => simp [hss'] at hs'slot
          | occupied k'' v'' =>
            simp only [hss', Option.some.injEq, Prod.mk.injEq] at hs'slot
            have heq := hwf.uniqueKey hslot (hs'slot.1 ▸ hss')
            exact ha (heq ▸ hs'mem)
    exact hgen (List.finRange m) (List.nodup_finRange m)
  exact ⟨hlen, hnodup, fun k v => hmem (k, v)⟩

/-- **Rehash correctness and tombstone elimination (`main.tex:320-321, 335, 348, 398`)**:
rehashing a well-formed table into any fresh table of capacity `m' > t.liveCount` (such as
GraphTango's `m' = 2 * newCap`) yields a well-formed table with zero tombstones and identical
key-value bindings. -/
theorem rehash_spec {K V : Type*} [DecidableEq K] {m m' : ℕ}
    {π : K → Equiv.Perm (Fin m)} {t : OpenAddrTable K V m} (hwf : WF π t)
    (π' : K → Equiv.Perm (Fin m')) (hcap : t.liveCount < m') :
    (rehash π' t).WF π' ∧ (rehash π' t).NoTombstones ∧
      ∀ k : K, lookup π' (rehash π' t) k = lookup π t k := by
  obtain ⟨hlen, hnodup, hmem⟩ := entries_spec hwf
  have hm' : 0 < m' := by omega
  have hfold := foldl_insert_spec π' (entries t) (empty K V m') (wf_empty hm' π')
    (fun _ h => by cases h) (by rw [hlen, emptyCount_empty]; omega) hnodup
    (fun kv _ => lookup_empty hm' π' kv.1)
  refine ⟨hfold.1, hfold.2.1, fun k => ?_⟩
  dsimp only [rehash]
  rw [hfold.2.2 k, lookup_empty hm' π' k]
  cases hfind : (entries t).find? (fun kv => decide (kv.1 = k)) with
  | none =>
    symm
    refine (lookup_eq_none_iff hwf k).mpr fun s v hs => ?_
    have hkv := (hmem k v).mpr ⟨s, hs⟩
    have hbad := (List.find?_eq_none.mp hfind) (k, v) hkv
    simp at hbad
  | some kv =>
    have hkv_mem := List.mem_of_find?_eq_some hfind
    have hdec := List.find?_some (p := fun kv : K × V => decide (kv.1 = k)) hfind
    have hkv_eq : kv.1 = k := of_decide_eq_true hdec
    have hex := (hmem kv.1 kv.2).mp hkv_mem
    symm
    exact (lookup_eq_some_iff hwf k kv.2).mpr (hkv_eq ▸ hex)

/-- Non-degenerate concrete witness on GraphTango's `N = 8` cache-line open-addressing table
(`M = 16`, `128` slots) demonstrating insertion, deletion (tombstone), tombstone reuse, and
tombstone-clearing rehash. -/
theorem paper_openAddrTable_witness :
    let p1 : Equiv.Perm (Fin 16) := Equiv.refl _
    let p2 : Equiv.Perm (Fin 8) := linearOffsetPerm 8 ⟨3, by decide⟩
    let π : ℕ → Equiv.Perm (Fin (16 * 8)) := fun _ => cacheFriendlyPerm p1 p2
    let t0 := empty ℕ ℕ (16 * 8)
    let t1 := insert π t0 42 7
    let t2 := insert π t1 99 13
    let t3 := delete π t2 42
    let t4 := insert π t3 105 21
    WF π t4 ∧
    lookup π t4 42 = none ∧
    lookup π t4 99 = some 13 ∧
    lookup π t4 105 = some 21 := by
  intro p1 p2 π t0 t1 t2 t3 t4
  have hwf0 : WF π t0 := wf_empty (by decide) π
  have hec0 : t0.emptyCount = 128 := by simp [t0]
  have hroom0 : (∃ s v₀, t0.slots s = .occupied 42 v₀) ∨ 2 ≤ t0.emptyCount :=
    Or.inr (by omega)
  have hwf1 : WF π t1 := wf_insert hwf0 42 7 hroom0
  have hec1 : t0.emptyCount ≤ t1.emptyCount + 1 := emptyCount_le_insert_add_one π t0 42 7
  have hroom1 : (∃ s v₀, t1.slots s = .occupied 99 v₀) ∨ 2 ≤ t1.emptyCount :=
    Or.inr (by omega)
  have hwf2 : WF π t2 := wf_insert hwf1 99 13 hroom1
  have hec2 : t1.emptyCount ≤ t2.emptyCount + 1 := emptyCount_le_insert_add_one π t1 99 13
  have hwf3 : WF π t3 := wf_delete hwf2 42
  have hec3 : t2.emptyCount ≤ t3.emptyCount := emptyCount_le_delete hwf2 42
  have hroom3 : (∃ s v₀, t3.slots s = .occupied 105 v₀) ∨ 2 ≤ t3.emptyCount :=
    Or.inr (by omega)
  have hwf4 : WF π t4 := wf_insert hwf3 105 21 hroom3
  refine ⟨hwf4, ?_, ?_, ?_⟩
  · rw [lookup_insert hwf3 105 21 hroom3 42]; simp only [show (42 : ℕ) ≠ 105 by decide, ↓reduceIte]
    rw [lookup_delete hwf2 42 42]; simp
  · rw [lookup_insert hwf3 105 21 hroom3 99]; simp only [show (99 : ℕ) ≠ 105 by decide, ↓reduceIte]
    rw [lookup_delete hwf2 42 99]; simp only [show (99 : ℕ) ≠ 42 by decide, ↓reduceIte]
    rw [lookup_insert hwf1 99 13 hroom1 99]; simp
  · rw [lookup_insert hwf3 105 21 hroom3 105]; simp

end OpenAddrTable

end Papers.arxiv_2212_11935

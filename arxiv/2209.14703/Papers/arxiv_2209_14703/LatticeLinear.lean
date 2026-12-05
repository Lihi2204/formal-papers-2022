module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Tanmay Gupta, Sandeep S Kulkarni,
   "Fully Lattice Linear Algorithms", arXiv:2209.14703v1, https://arxiv.org/abs/2209.14703v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.PiLex

import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.BoundedOrder.Basic

/-!
# Lattice Linear State Spaces and Predicates

This module formalizes the foundational definitions of `<`-lattices (Definition 1,
`definition:<-lattice`), forbidden nodes (Definition 2, `definition:forbidden-node`),
lattice linear predicates (Definition 3, `definition:llp`), and partitioned lattice linear
state spaces from Arya Tanmay Gupta and Sandeep S Kulkarni,
*Fully Lattice Linear Algorithms* (`arXiv:2209.14703`, Sections 2–4).

## Main definitions

- `Papers.«arxiv-2209.14703».IsLtLatticeWith`: a labelled transition system (`Cslib.LTS`) on
  global states `∀ i : V, D i` forming a `<`-lattice on a subset `S` with respect to given
  local linear orders (Definition 1).
- `Papers.«arxiv-2209.14703».FormsLtLattice`: existence of local linear orders making `S` a
  `<`-lattice (Definition 1).
- `Papers.«arxiv-2209.14703».HasTransitionClosedLatticePartition`: a partition of all global
  states into transition-closed blocks equipped with partial orders whose non-greatest elements
  all admit outgoing transitions.
- `Papers.«arxiv-2209.14703».IsFullyLatticeLinear`: a partition of all global states into
  transition-closed `<`-lattices (Abstract, Section 4).
- `Papers.«arxiv-2209.14703».IsForbiddenNode`, `Papers.«arxiv-2209.14703».IsForbiddenNodeIn`:
  forbidden-node predicate (Definition 2, citing Garg 2020).
- `Papers.«arxiv-2209.14703».IsLatticeLinearPred`,
  `Papers.«arxiv-2209.14703».IsLatticeLinearPredIn`: lattice linear predicates (Definition 3,
  citing Garg 2020).

## Main results

- `Papers.«arxiv-2209.14703».pred_of_not_exists_isForbiddenNode`: under a lattice linear
  predicate, any state with no forbidden node satisfies the predicate.
- `Papers.«arxiv-2209.14703».isLatticeLinearPred_of_inf_closed`: on a finite nonempty product
  lattice, closure under pairwise meet implies lattice linearity.
- `Papers.«arxiv-2209.14703».IsFullyLatticeLinear.toHasTransitionClosedLatticePartition`:
  every fully lattice linear LTS admits a transition-closed lattice partition.
- `Papers.«arxiv-2209.14703».HasTransitionClosedLatticePartition.unique_terminal_of_canReach`:
  any two terminal states reachable from the same initial state in a transition-closed lattice
  partition must coincide (confluence to a unique supremum per block).
- `Papers.«arxiv-2209.14703».not_isForbiddenNode_of_canReach_pred`: a node whose local state
  is unchanged at a strictly greater reachable state satisfying `P` cannot be forbidden.
-/

public section

namespace Papers.arxiv_2209_14703

open Cslib

universe u v w

section LtLattice

variable {V : Type u} {D : V → Type v} {A : Type w}

/-- A labelled transition system `lts` on product global states `∀ i : V, D i` forms a
`<`-lattice on a state subset `S` with respect to local linear orders `ord`
(Definition 1, `definition:<-lattice` of `arXiv:2209.14703`).

Condition `closed` keeps transitions within `S`; `single_step` encodes (1)(a) that every move
strictly advances exactly one node `j` while leaving all other nodes unchanged; `closest` encodes
(1)(b) that every transition targets a `<`-minimal successor of `s`; and `not_greatest_has_step`
encodes (2) that every non-supremum state in `S` admits an outgoing transition. -/
structure IsLtLatticeWith (ord : ∀ i : V, LinearOrder (D i))
    (lts : LTS (∀ i : V, D i) A) (S : Set (∀ i : V, D i)) : Prop where
  /-- Transitions stay within the subset `S`. -/
  closed : ∀ ⦃s⦄, s ∈ S → ∀ ⦃a s'⦄, lts.Tr s a s' → s' ∈ S
  /-- (1)(a): Each transition strictly increases exactly one process's local state. -/
  single_step : ∀ ⦃s⦄, s ∈ S → ∀ ⦃a s'⦄, lts.Tr s a s' →
    ∃ j : V, (ord j).lt (s j) (s' j) ∧ ∀ k : V, k ≠ j → s k = s' k
  /-- (1)(b): Each transition moves to a closest (`<`-minimal) successor of `s`. -/
  closest : ∀ ⦃s⦄, s ∈ S → ∀ ⦃a s'⦄, lts.Tr s a s' →
    ¬ ∃ b s'', (@Pi.partialOrder V D fun i ↦ (ord i).toPartialOrder).lt s'' s' ∧ lts.Tr s b s''
  /-- (2): Every state in `S` that is not a greatest element (supremum) of `S` has an outgoing
  transition. -/
  not_greatest_has_step : ∀ ⦃s⦄, s ∈ S →
    ¬ @IsGreatest (∀ i : V, D i) (@Pi.partialOrder V D fun i ↦ (ord i).toPartialOrder).toLE S s →
    ∃ a s', lts.Tr s a s'

/-- The states in `S` form a `<`-lattice (i.e., `S` is a lattice linear state space) if there
exist local linear orders on the node domains satisfying Definition 1 (`definition:<-lattice`). -/
def FormsLtLattice (lts : LTS (∀ i : V, D i) A) (S : Set (∀ i : V, D i)) : Prop :=
  ∃ ord : ∀ i : V, LinearOrder (D i), IsLtLatticeWith ord lts S

/-- Semantic characterization of `FormsLtLattice`. -/
theorem formsLtLattice_iff {lts : LTS (∀ i : V, D i) A} {S : Set (∀ i : V, D i)} :
    FormsLtLattice lts S ↔ ∃ ord : ∀ i : V, LinearOrder (D i), IsLtLatticeWith ord lts S :=
  Iff.rfl

/-- Every transition in a `<`-lattice strictly increases the global state in the product partial
order `Pi.partialOrder` (Section 2, `main.tex:81`). -/
theorem IsLtLatticeWith.tr_lt {ord : ∀ i : V, LinearOrder (D i)}
    {lts : LTS (∀ i : V, D i) A} {S : Set (∀ i : V, D i)}
    (h : IsLtLatticeWith ord lts S) {s s' : ∀ i : V, D i} {a : A}
    (hs : s ∈ S) (htr : lts.Tr s a s') :
    (@Pi.partialOrder V D fun i ↦ (ord i).toPartialOrder).lt s s' := by
  let _ : ∀ i, LinearOrder (D i) := ord
  obtain ⟨j, hj, hother⟩ := h.single_step hs htr
  rw [Pi.lt_def]
  refine ⟨fun k ↦ ?_, j, hj⟩
  by_cases hkj : k = j
  · subst hkj
    exact le_of_lt hj
  · rw [hother k hkj]

/-- In a `<`-lattice, every transition preserves membership in `S` across multi-step runs. -/
theorem IsLtLatticeWith.mTr_mem {ord : ∀ i : V, LinearOrder (D i)}
    {lts : LTS (∀ i : V, D i) A} {S : Set (∀ i : V, D i)}
    (h : IsLtLatticeWith ord lts S) {s s' : ∀ i : V, D i} {μs : List A}
    (hs : s ∈ S) (hmtr : lts.MTr s μs s') : s' ∈ S := by
  induction hmtr with
  | refl => exact hs
  | stepL htr _ ih => exact ih (h.closed hs htr)

/-- Every terminal state in a `<`-lattice is the unique greatest element (supremum) of `S`. -/
theorem IsLtLatticeWith.isGreatest_of_isTerminal {ord : ∀ i : V, LinearOrder (D i)}
    {lts : LTS (∀ i : V, D i) A} {S : Set (∀ i : V, D i)}
    (h : IsLtLatticeWith ord lts S) {s : ∀ i : V, D i}
    (hs : s ∈ S) (hterm : lts.IsTerminal s) :
    @IsGreatest (∀ i : V, D i) (@Pi.partialOrder V D fun i ↦ (ord i).toPartialOrder).toLE S s := by
  by_contra hng
  obtain ⟨a, s', htr⟩ := h.not_greatest_has_step hs hng
  exact hterm a s' htr

/-- A general transition-closed lattice partition of a state space `State`: the states are
partitioned into blocks (indexed by the fibers of `block`), each block is closed under
transitions, and each block carries a partial order in which every non-greatest element admits
an outgoing transition (weakening Definition 1 to arbitrary partial orders per block). -/
def HasTransitionClosedLatticePartition {State : Type u} {Label : Type w}
    (lts : LTS State Label) : Prop :=
  ∃ (Idx : Type u) (block : State → Idx),
    (∀ ⦃s μ s'⦄, lts.Tr s μ s' → block s' = block s) ∧
    ∀ c : Idx, ∃ (po : PartialOrder State),
      ∀ s : State, block s = c →
        ¬ @IsGreatest State po.toLE {t | block t = c} s →
        ∃ μ s', lts.Tr s μ s'

/-- A labelled transition system on product global states is *(fully) lattice linear*
(Abstract, Section 4, `main.tex:50, 263-266`) if the entire global state space partitions into
subsets `S_c` such that each subset is closed under transitions and forms a `<`-lattice
(Definition 1). -/
def IsFullyLatticeLinear (lts : LTS (∀ i : V, D i) A) : Prop :=
  ∃ (Idx : Type max u v) (block : (∀ i : V, D i) → Idx),
    ∀ c : Idx, FormsLtLattice lts {s | block s = c}

/-- Semantic characterization of `IsFullyLatticeLinear`. -/
theorem isFullyLatticeLinear_iff {lts : LTS (∀ i : V, D i) A} :
    IsFullyLatticeLinear lts ↔
      ∃ (Idx : Type max u v) (block : (∀ i : V, D i) → Idx),
        ∀ c : Idx, FormsLtLattice lts {s | block s = c} :=
  Iff.rfl

/-- Every fully lattice linear algorithm induces a transition-closed lattice partition. -/
theorem IsFullyLatticeLinear.toHasTransitionClosedLatticePartition
    {lts : LTS (∀ i : V, D i) A} (h : IsFullyLatticeLinear lts) :
    HasTransitionClosedLatticePartition lts := by
  obtain ⟨Idx, block, hblock⟩ := h
  refine ⟨Idx, block, ?_, ?_⟩
  · intro s μ s' htr
    obtain ⟨ord, hlat⟩ := hblock (block s)
    exact hlat.closed rfl htr
  · intro c
    obtain ⟨ord, hlat⟩ := hblock c
    refine ⟨@Pi.partialOrder V D fun i ↦ (ord i).toPartialOrder, ?_⟩
    intro s hs hng
    exact hlat.not_greatest_has_step hs hng

/-- In any transition-closed lattice partition, multi-step transitions remain in the same block. -/
theorem HasTransitionClosedLatticePartition.block_eq_of_mTr
    {State : Type u} {Label : Type w} {lts : LTS State Label}
    {Idx : Type u} {block : State → Idx}
    (hclosed : ∀ ⦃s μ s'⦄, lts.Tr s μ s' → block s' = block s)
    {s s' : State} {μs : List Label} (hmtr : lts.MTr s μs s') :
    block s' = block s := by
  induction hmtr with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans (hclosed htr)

/-- In any LTS admitting a transition-closed lattice partition, every initial state locks into
a single block with at most one terminal state (the unique supremum of that block). -/
theorem HasTransitionClosedLatticePartition.unique_terminal_of_canReach
    {State : Type u} {Label : Type w} {lts : LTS State Label}
    (h : HasTransitionClosedLatticePartition lts)
    {s₀ t₁ t₂ : State}
    (hreach₁ : lts.CanReach s₀ t₁) (hreach₂ : lts.CanReach s₀ t₂)
    (hterm₁ : lts.IsTerminal t₁) (hterm₂ : lts.IsTerminal t₂) :
    t₁ = t₂ := by
  obtain ⟨Idx, block, hclosed, hpo⟩ := h
  obtain ⟨μs₁, hmtr₁⟩ := hreach₁
  obtain ⟨μs₂, hmtr₂⟩ := hreach₂
  have hb₁ : block t₁ = block s₀ :=
    HasTransitionClosedLatticePartition.block_eq_of_mTr hclosed hmtr₁
  have hb₂ : block t₂ = block s₀ :=
    HasTransitionClosedLatticePartition.block_eq_of_mTr hclosed hmtr₂
  obtain ⟨po, hstep⟩ := hpo (block s₀)
  let _ : PartialOrder State := po
  have hg₁ : IsGreatest {t | block t = block s₀} t₁ := by
    by_contra hng
    obtain ⟨μ, s', htr⟩ := hstep t₁ hb₁ hng
    exact hterm₁ μ s' htr
  have hg₂ : IsGreatest {t | block t = block s₀} t₂ := by
    by_contra hng
    obtain ⟨μ, s', htr⟩ := hstep t₂ hb₂ hng
    exact hterm₂ μ s' htr
  exact hg₁.unique hg₂

/-- Any two terminal states reachable from the same initial state in a fully lattice linear
system must coincide. -/
theorem IsFullyLatticeLinear.unique_terminal_of_canReach
    {lts : LTS (∀ i : V, D i) A} (h : IsFullyLatticeLinear lts)
    {s₀ t₁ t₂ : ∀ i : V, D i}
    (hreach₁ : lts.CanReach s₀ t₁) (hreach₂ : lts.CanReach s₀ t₂)
    (hterm₁ : lts.IsTerminal t₁) (hterm₂ : lts.IsTerminal t₂) :
    t₁ = t₂ :=
  h.toHasTransitionClosedLatticePartition.unique_terminal_of_canReach
    hreach₁ hreach₂ hterm₁ hterm₂

end LtLattice

section LatticeLinearPredicate

variable {V : Type u} {D : V → Type v} [∀ i, PartialOrder (D i)]

/-- Node `i` is *forbidden* in global state `s` with respect to predicate `P` and state set `S`
(Definition 2, `definition:forbidden-node` of `arXiv:2209.14703`, citing Garg 2020):
`P s` fails, and no strictly greater state `s' ∈ S` leaving node `i` unchanged satisfies `P`. -/
def IsForbiddenNodeIn (S : Set (∀ i : V, D i)) (P : (∀ i : V, D i) → Prop)
    (i : V) (s : ∀ i : V, D i) : Prop :=
  ¬ P s ∧ ∀ s' ∈ S, s < s' → s' i = s i → ¬ P s'

/-- Node `i` is *forbidden* in global state `s` with respect to predicate `P` on the full
product state space (Definition 2, `definition:forbidden-node`). -/
def IsForbiddenNode (P : (∀ i : V, D i) → Prop) (i : V) (s : ∀ i : V, D i) : Prop :=
  ¬ P s ∧ ∀ s' : ∀ i : V, D i, s < s' → s' i = s i → ¬ P s'

/-- Semantic characterization of `IsForbiddenNode`. -/
theorem isForbiddenNode_iff {P : (∀ i : V, D i) → Prop} {i : V} {s : ∀ i : V, D i} :
    IsForbiddenNode P i s ↔ ¬ P s ∧ ∀ s' : ∀ i : V, D i, s < s' → s' i = s i → ¬ P s' :=
  Iff.rfl

/-- `IsForbiddenNode` coincides with `IsForbiddenNodeIn Set.univ`. -/
theorem isForbiddenNodeIn_univ_iff (P : (∀ i : V, D i) → Prop) (i : V) (s : ∀ i : V, D i) :
    IsForbiddenNodeIn Set.univ P i s ↔ IsForbiddenNode P i s := by
  simp only [IsForbiddenNodeIn, IsForbiddenNode, Set.mem_univ, forall_true_left]

/-- Predicate `P` is *lattice linear* on `S` (Definition 3, `definition:llp` of
`arXiv:2209.14703`, citing Garg 2020): every state `s ∈ S` violating `P` has at least one
forbidden node. -/
def IsLatticeLinearPredIn (S : Set (∀ i : V, D i)) (P : (∀ i : V, D i) → Prop) : Prop :=
  ∀ s ∈ S, ¬ P s → ∃ i : V, IsForbiddenNodeIn S P i s

/-- Predicate `P` is *lattice linear* on the full product state space (Definition 3,
`definition:llp`). -/
def IsLatticeLinearPred (P : (∀ i : V, D i) → Prop) : Prop :=
  ∀ s : ∀ i : V, D i, ¬ P s → ∃ i : V, IsForbiddenNode P i s

/-- `IsLatticeLinearPred` coincides with `IsLatticeLinearPredIn Set.univ`. -/
theorem isLatticeLinearPredIn_univ_iff (P : (∀ i : V, D i) → Prop) :
    IsLatticeLinearPredIn Set.univ P ↔ IsLatticeLinearPred P := by
  simp only [IsLatticeLinearPredIn, IsLatticeLinearPred, Set.mem_univ, forall_true_left,
    isForbiddenNodeIn_univ_iff]

/-- If `P` is lattice linear and no node is forbidden in `s`, then `P s` holds
(Section 3, `main.tex:114`). -/
theorem pred_of_not_exists_isForbiddenNode {P : (∀ i : V, D i) → Prop}
    (hll : IsLatticeLinearPred P) {s : ∀ i : V, D i}
    (hno : ¬ ∃ i : V, IsForbiddenNode P i s) : P s := by
  by_contra hns
  exact hno (hll s hns)

/-- If `P` is lattice linear on `S` and no node is forbidden in `s ∈ S`, then `P s` holds. -/
theorem pred_of_not_exists_isForbiddenNodeIn {S : Set (∀ i : V, D i)}
    {P : (∀ i : V, D i) → Prop} (hll : IsLatticeLinearPredIn S P) {s : ∀ i : V, D i}
    (hs : s ∈ S) (hno : ¬ ∃ i : V, IsForbiddenNodeIn S P i s) : P s := by
  by_contra hns
  exact hno (hll s hs hns)

/-- If a state `t` satisfying `P` is reachable from `s` by a nonempty execution along which
every transition strictly increases in a partial order, and `t i = s i`, then `i` is not
forbidden in `s` under Definition 2. -/
theorem not_isForbiddenNode_of_lt_pred {P : (∀ i : V, D i) → Prop} {i : V}
    {s t : ∀ i : V, D i} (hlt : s < t) (heq : t i = s i) (ht : P t) :
    ¬ IsForbiddenNode P i s :=
  fun hforb ↦ hforb.2 t hlt heq ht

/-- Any strict partial order compatible with an LTS's transitions makes every strictly
later reachable `P`-state witness that unchanged nodes cannot be Garg-forbidden. -/
theorem not_isForbiddenNode_of_mTr_ne_nil {A : Type w} {lts : LTS (∀ i : V, D i) A}
    (hmono : ∀ ⦃s a s'⦄, lts.Tr s a s' → s < s')
    {P : (∀ i : V, D i) → Prop} {i : V} {s t : ∀ i : V, D i} {μs : List A}
    (hmtr : lts.MTr s μs t) (hne : μs ≠ []) (heq : t i = s i) (ht : P t) :
    ¬ IsForbiddenNode P i s := by
  have hlt : ∀ ⦃u v : ∀ j : V, D j⦄ {l : List A}, lts.MTr u l v → l ≠ [] → u < v := by
    intro u v l hm hl
    induction hm with
    | refl => exact absurd rfl hl
    | stepL htr hrest ih =>
      rename_i s₁ μ s₂ μs' s₃
      cases μs' with
      | nil =>
        rw [hrest.nil_eq] at htr
        exact hmono htr
      | cons μ' μs'' =>
        exact lt_trans (hmono htr) (ih (List.cons_ne_nil μ' μs''))
  exact not_isForbiddenNode_of_lt_pred (hlt hmtr hne) heq ht

end LatticeLinearPredicate

section MeetClosure

variable {V : Type u} {D : V → Type v}

/-- On a finite nonempty product lattice, any predicate closed under pairwise meet (`⊓`) is
lattice linear (Garg 2020 characterization of Definition 3). -/
theorem isLatticeLinearPred_of_inf_closed [Finite V] [Nonempty V] [∀ i, LinearOrder (D i)]
    {P : (∀ i : V, D i) → Prop}
    (hinf : ∀ s₁ s₂, P s₁ → P s₂ → P (s₁ ⊓ s₂)) :
    IsLatticeLinearPred P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro s hns
  by_contra hno
  push Not at hno
  have hex : ∀ i : V, ∃ s' : ∀ j : V, D j, s < s' ∧ s' i = s i ∧ P s' := by
    intro i
    have hni := hno i
    simp only [IsForbiddenNode, hns, not_false_eq_true, true_and, not_forall, not_not] at hni
    obtain ⟨s', hlt, heq, hPs'⟩ := hni
    exact ⟨s', hlt, heq, hPs'⟩
  choose f hlt heq hPf using hex
  have hmem : ∀ (t : Finset V) (ht : t.Nonempty), P (t.inf' ht f) := by
    intro t ht
    refine Finset.Nonempty.cons_induction (s := t) ?_ ?_ ht
    · intro a
      simpa only [Finset.inf'_singleton] using hPf a
    · intro a t ha ht ih
      rw [Finset.inf'_cons]
      exact hinf (f a) (t.inf' ht f) (hPf a) ih
  have hPinf : P (Finset.univ.inf' Finset.univ_nonempty f) := hmem Finset.univ Finset.univ_nonempty
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty f = s := by
    apply le_antisymm
    · intro i
      calc (Finset.univ.inf' Finset.univ_nonempty f) i
          ≤ f i i := Finset.inf'_le (f := f) (Finset.mem_univ i) i
        _ = s i := heq i
    · exact Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ le_of_lt (hlt i)
  rw [hinf_eq] at hPinf
  exact hns hPinf

end MeetClosure

end Papers.arxiv_2209_14703

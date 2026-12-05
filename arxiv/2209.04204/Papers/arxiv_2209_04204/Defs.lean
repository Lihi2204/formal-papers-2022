module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Kingsley Nosa Onaiwu, and Deborah Olayide Ajayi, "Hamiltonian Complete Number of
   Some Variants of Caterpillar Graphs", arXiv:2209.04204, https://arxiv.org/abs/2209.04204.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Hamiltonian Completion Numbers and Pendant Edges

Core definitions and general properties of the Hamiltonian completion number $\lambda_H(G)$,
the Hamiltonian path completion number $\delta_H(G)$, and the pendant-edge set $P(G)$ on
canonical `Mathlib` `SimpleGraph` carriers (reusing `SimpleGraph.HasHamiltonianPath` from
`PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal` and `SimpleGraph.IsLeaf`
from `PaperLib.Combinatorics.Caterpillar.Basic`), together with existence, bounds, and
isomorphism invariance.

## Main declarations

- `Papers.arxiv_2209_04204.IsHamiltonianCompletion`: extra edge set making `G` Hamiltonian.
- `Papers.arxiv_2209_04204.IsHamiltonianPathCompletion`: extra edge set giving `G` a spanning
  path.
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber`: $\lambda_H(G)$, minimum number of added
  edges to make `G` Hamiltonian.
- `Papers.arxiv_2209_04204.hamiltonianPathCompleteNumber`: $\delta_H(G)$, minimum number of
  added edges to make `G` have a spanning path.
- `Papers.arxiv_2209_04204.pendantEdges`: $P(G)$, the set of pendant edges of `G`.
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_eq_of_iso`,
  `Papers.arxiv_2209_04204.hamiltonianPathCompleteNumber_eq_of_iso`: isomorphism invariance.

## Source correspondence

Corresponds to Section 2 (Preliminaries) and Section 3 (Definition 3.1) of
`main.tex` (`arXiv:2209.04204v2`).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

variable {V W : Type*}

private lemma isDiag_sym2_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {e : Sym2 α} : (Sym2.map f e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with | h a b =>
    simp [Sym2.mk_isDiag_iff, hf.eq_iff]

/-! ### 1. Completion Sets, Completion Numbers, and Pendant Edges -/

section Definitions

/-- An extra edge set `E` (disjoint from `G.edgeSet`, with no diagonal pairs) is a
**Hamiltonian completion set** of `G` if adjoining `E` makes `G` Hamiltonian. -/
def IsHamiltonianCompletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧ Disjoint (E : Set (Sym2 V)) G.edgeSet ∧
    (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsHamiltonian

lemma isHamiltonianCompletion_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) :
    IsHamiltonianCompletion G E =
      ((∀ e ∈ E, ¬ e.IsDiag) ∧ Disjoint (E : Set (Sym2 V)) G.edgeSet ∧
        (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsHamiltonian) := by
  unfold IsHamiltonianCompletion; rfl

@[simp, grind =] lemma isHamiltonianCompletion_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {E : Finset (Sym2 V)} :
    IsHamiltonianCompletion G E ↔
      (∀ e ∈ E, ¬ e.IsDiag) ∧ Disjoint (E : Set (Sym2 V)) G.edgeSet ∧
        (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsHamiltonian := by
  rw [isHamiltonianCompletion_def]

/-- An extra edge set `E` (disjoint from `G.edgeSet`, with no diagonal pairs) is a
**Hamiltonian path completion set** of `G` if adjoining `E` gives a spanning path. -/
def IsHamiltonianPathCompletion [DecidableEq V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧ Disjoint (E : Set (Sym2 V)) G.edgeSet ∧
    (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).HasHamiltonianPath

lemma isHamiltonianPathCompletion_def [DecidableEq V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) :
    IsHamiltonianPathCompletion G E =
      ((∀ e ∈ E, ¬ e.IsDiag) ∧ Disjoint (E : Set (Sym2 V)) G.edgeSet ∧
        (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).HasHamiltonianPath) := by
  unfold IsHamiltonianPathCompletion; rfl

@[simp, grind =] lemma isHamiltonianPathCompletion_iff [DecidableEq V]
    {G : SimpleGraph V} {E : Finset (Sym2 V)} :
    IsHamiltonianPathCompletion G E ↔
      (∀ e ∈ E, ¬ e.IsDiag) ∧ Disjoint (E : Set (Sym2 V)) G.edgeSet ∧
        (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).HasHamiltonianPath := by
  rw [isHamiltonianPathCompletion_def]

/-- The **Hamiltonian complete number** $\lambda_H(G)$ of a finite simple graph `G`: the minimum
cardinality of a supergraph edge addition `E` making `G` Hamiltonian (equals `0` if `G` is already
Hamiltonian, or by default if no Hamiltonian supergraph exists, i.e., `|V| ∈ {0, 2}`). -/
noncomputable def hamiltonianCompleteNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianCompletion G E}

lemma hamiltonianCompleteNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    hamiltonianCompleteNumber G =
      sInf {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianCompletion G E} := by
  unfold hamiltonianCompleteNumber; rfl

/-- The **Hamiltonian path complete number** $\delta_H(G)$ of a finite simple graph `G`: the
minimum cardinality of an extra edge set `E` giving `G` a spanning path. -/
noncomputable def hamiltonianPathCompleteNumber [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianPathCompletion G E}

lemma hamiltonianPathCompleteNumber_def [DecidableEq V] (G : SimpleGraph V) :
    hamiltonianPathCompleteNumber G =
      sInf {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianPathCompletion G E} := by
  unfold hamiltonianPathCompleteNumber; rfl

/-- The set of **pendant edges** $P(G)$ of a simple graph `G`: edges in `G.edgeSet` incident to
at least one leaf (`G.IsLeaf`) vertex. -/
def pendantEdges (G : SimpleGraph V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ v ∈ e, G.IsLeaf v}

lemma pendantEdges_def (G : SimpleGraph V) :
    pendantEdges G = {e ∈ G.edgeSet | ∃ v ∈ e, G.IsLeaf v} := by
  unfold pendantEdges; rfl

@[simp, grind =] lemma mem_pendantEdges_iff {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ pendantEdges G ↔ e ∈ G.edgeSet ∧ ∃ v ∈ e, G.IsLeaf v := by
  rw [pendantEdges_def]; rfl

/-- In any connected finite graph on at least `3` vertices, no two leaves are adjacent, so
`pendantEdges G` is in bijection with `G.leafSet` and `(pendantEdges G).ncard = G.leafSet.ncard`. -/
theorem ncard_pendantEdges_eq_ncard_leafSet [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    (pendantEdges G).ncard = G.leafSet.ncard := by
  classical
  let f : V → Sym2 V := fun v ↦
    if hv : G.IsLeaf v then s(v, hv.choose) else s(v, v)
  have hmem : ∀ v ∈ G.leafSet, f v ∈ pendantEdges G := by
    intro v hv
    have hv' : G.IsLeaf v := hv
    have hadj : G.Adj v hv'.choose := hv'.choose_spec.1
    refine ⟨?_, v, ?_, hv'⟩
    · simp only [f, hv', ↓reduceDIte, mem_edgeSet]; exact hadj
    · simp only [f, hv', ↓reduceDIte, Sym2.mem_mk_left]
  have hinj : Set.InjOn f G.leafSet := by
    intro u hu v hv hEq
    have hu' : G.IsLeaf u := hu
    have hv' : G.IsLeaf v := hv
    simp only [f, hu', hv', ↓reduceDIte] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨huv, _⟩ | ⟨h1, _⟩
    · exact huv
    · exact (hG.not_adj_of_isLeaf_of_isLeaf hcard hv' hu'
        (h1 ▸ hv'.choose_spec.1)).elim
  have himg : f '' G.leafSet = pendantEdges G := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩; exact hmem v hv
    · intro e he
      rcases he with ⟨heG, v, hve, hv⟩
      induction e using Sym2.ind with | h a b =>
        have hab : G.Adj a b := heG
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · have hb : hv.choose = b := (hv.choose_spec.2 b hab).symm
          refine ⟨v, hv, ?_⟩
          simp only [f, hv, ↓reduceDIte, hb]
        · have ha : hv.choose = a := (hv.choose_spec.2 a hab.symm).symm
          refine ⟨v, hv, ?_⟩
          simp only [f, hv, ↓reduceDIte, ha, Sym2.eq_swap]
  rw [← himg, hinj.ncard_image]

end Definitions

/-! ### 2. Existence, Bounds, and Isomorphism Invariance -/

section BasicAPI

/-- Every finite graph with `3 ≤ Fintype.card V` admits a Hamiltonian completion set. -/
theorem exists_isHamiltonianCompletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ E : Finset (Sym2 V), IsHamiltonianCompletion G E := by
  classical
  let E : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset
  refine ⟨E, fun e he ↦ ?_, ?_, ?_⟩
  · exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
  · rw [Set.disjoint_left]
    intro e he hG
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).2 (mem_edgeFinset.mpr hG)
  · have htop : G ⊔ fromEdgeSet (E : Set (Sym2 V)) = ⊤ := by
      ext u v
      simp only [sup_adj, fromEdgeSet_adj, Finset.mem_coe, E, Finset.mem_sdiff,
        mem_edgeFinset, mem_edgeSet, top_adj]
      by_cases huv : u = v
      · simp [huv]
      · by_cases hG : G.Adj u v <;> simp [huv, hG]
    rw [htop]
    exact isHamiltonian_top hcard

/-- Every finite graph on a nonempty vertex type admits a Hamiltonian path completion set. -/
theorem exists_isHamiltonianPathCompletion [Finite V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : ∃ E : Finset (Sym2 V), IsHamiltonianPathCompletion G E := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset
  refine ⟨E, fun e he ↦ ?_, ?_, ?_⟩
  · exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
  · rw [Set.disjoint_left]
    intro e he hG
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).2 (mem_edgeFinset.mpr hG)
  · have htop : G ⊔ fromEdgeSet (E : Set (Sym2 V)) = ⊤ := by
      ext u v
      simp only [sup_adj, fromEdgeSet_adj, Finset.mem_coe, E, Finset.mem_sdiff,
        mem_edgeFinset, mem_edgeSet, top_adj]
      by_cases huv : u = v
      · simp [huv]
      · by_cases hG : G.Adj u v <;> simp [huv, hG]
    rw [htop]
    exact hasHamiltonianPath_top

/-- Upper bound: any Hamiltonian completion set `E` bounds `hamiltonianCompleteNumber G`. -/
theorem hamiltonianCompleteNumber_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : IsHamiltonianCompletion G E) :
    hamiltonianCompleteNumber G ≤ E.card :=
  Nat.sInf_le ⟨E, rfl, hE⟩

/-- Existence of a minimum-cardinality Hamiltonian completion set when `3 ≤ Fintype.card V`. -/
theorem exists_card_eq_hamiltonianCompleteNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ E : Finset (Sym2 V), E.card = hamiltonianCompleteNumber G ∧ IsHamiltonianCompletion G E :=
  Nat.sInf_mem
    (s := {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianCompletion G E})
    (let ⟨E, hE⟩ := exists_isHamiltonianCompletion G hcard; ⟨E.card, E, rfl, hE⟩)

/-- Lower bound: if every Hamiltonian completion set has size at least `k`, then
`k ≤ hamiltonianCompleteNumber G` (for `3 ≤ Fintype.card V`). -/
theorem le_hamiltonianCompleteNumber [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hk : ∀ E : Finset (Sym2 V), IsHamiltonianCompletion G E → k ≤ E.card) :
    k ≤ hamiltonianCompleteNumber G := by
  obtain ⟨E, hEc, hE⟩ := exists_card_eq_hamiltonianCompleteNumber G hcard
  exact hEc ▸ hk E hE

/-- Upper bound: any Hamiltonian path completion set `E` bounds
`hamiltonianPathCompleteNumber G`. -/
theorem hamiltonianPathCompleteNumber_le [DecidableEq V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hE : IsHamiltonianPathCompletion G E) :
    hamiltonianPathCompleteNumber G ≤ E.card :=
  Nat.sInf_le ⟨E, rfl, hE⟩

/-- Existence of a minimum-cardinality Hamiltonian path completion set on nonempty finite types. -/
theorem exists_card_eq_hamiltonianPathCompleteNumber [Finite V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ E : Finset (Sym2 V), E.card = hamiltonianPathCompleteNumber G ∧
      IsHamiltonianPathCompletion G E :=
  Nat.sInf_mem
    (s := {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianPathCompletion G E})
    (let ⟨E, hE⟩ := exists_isHamiltonianPathCompletion G; ⟨E.card, E, rfl, hE⟩)

/-- Lower bound on `hamiltonianPathCompleteNumber G` for nonempty finite graphs. -/
theorem le_hamiltonianPathCompleteNumber [Finite V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ}
    (hk : ∀ E : Finset (Sym2 V), IsHamiltonianPathCompletion G E → k ≤ E.card) :
    k ≤ hamiltonianPathCompleteNumber G := by
  obtain ⟨E, hEc, hE⟩ := exists_card_eq_hamiltonianPathCompleteNumber G
  exact hEc ▸ hk E hE

/-- `hamiltonianCompleteNumber G = 0` for any Hamiltonian graph. -/
theorem hamiltonianCompleteNumber_eq_zero_of_isHamiltonian [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) : hamiltonianCompleteNumber G = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (hamiltonianCompleteNumber_le (E := ∅) ⟨by simp, by simp, ?_⟩).trans_eq
    Finset.card_empty
  simpa using hG

/-- For `3 ≤ Fintype.card V`, `hamiltonianCompleteNumber G = 0` iff `G.IsHamiltonian`. -/
theorem hamiltonianCompleteNumber_eq_zero_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) : hamiltonianCompleteNumber G = 0 ↔ G.IsHamiltonian := by
  refine ⟨fun h0 ↦ ?_, hamiltonianCompleteNumber_eq_zero_of_isHamiltonian⟩
  obtain ⟨E, hEc, _, _, hH⟩ := exists_card_eq_hamiltonianCompleteNumber G hcard
  rw [h0, Finset.card_eq_zero] at hEc
  subst hEc
  simpa using hH

private def sup_fromEdgeSet_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (E : Finset (Sym2 V)) :
    (G ⊔ fromEdgeSet (E : Set (Sym2 V))) ≃g
      (H ⊔ fromEdgeSet
        ((E.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩ : Finset (Sym2 W)) :
          Set (Sym2 W))) where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [sup_adj, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro (hab | ⟨⟨y, hy, hyEq⟩, hne⟩)
      · exact Or.inl (f.map_rel_iff.mp hab)
      · right
        have hy' : y = s(a, b) := Sym2.map.injective f.injective (hyEq.trans rfl)
        exact ⟨hy' ▸ hy, fun h ↦ hne (congrArg f h)⟩
    · rintro (hab | ⟨hab, hne⟩)
      · exact Or.inl (f.map_rel_iff.mpr hab)
      · exact Or.inr ⟨⟨s(a, b), hab, rfl⟩, f.injective.ne hne⟩

private lemma map_isHamiltonianCompletion [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (E : Finset (Sym2 V))
    (hE : IsHamiltonianCompletion G E) :
    IsHamiltonianCompletion H (E.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩) := by
  obtain ⟨hnd, hdisj, hH⟩ := hE
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact fun hd ↦ hnd y hy ((isDiag_sym2_map_iff f.injective).mp hd)
  · rw [Set.disjoint_left]
    intro x hx hH_mem
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    have hyG : y ∈ G.edgeSet := by
      induction y using Sym2.ind with | h a b =>
        simpa [mem_edgeSet, f.map_rel_iff] using hH_mem
    exact Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr hy) hyG
  · have hiso := sup_fromEdgeSet_iso f E
    intro hcardW
    have hcardV : Fintype.card V ≠ 1 := by rwa [Fintype.card_congr f.toEquiv]
    obtain ⟨a, c, hc⟩ := hH hcardV
    exact ⟨hiso.toHom a, c.map hiso.toHom, hc.map (f := hiso.toHom) hiso.bijective⟩

private lemma map_isHamiltonianPathCompletion [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (E : Finset (Sym2 V)) (hE : IsHamiltonianPathCompletion G E) :
    IsHamiltonianPathCompletion H (E.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩) := by
  obtain ⟨hnd, hdisj, hH⟩ := hE
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact fun hd ↦ hnd y hy ((isDiag_sym2_map_iff f.injective).mp hd)
  · rw [Set.disjoint_left]
    intro x hx hH_mem
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    have hyG : y ∈ G.edgeSet := by
      induction y using Sym2.ind with | h a b =>
        simpa [mem_edgeSet, f.map_rel_iff] using hH_mem
    exact Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr hy) hyG
  · exact (sup_fromEdgeSet_iso f E).hasHamiltonianPath_iff.mp hH

/-- Graph isomorphisms preserve `hamiltonianCompleteNumber`. -/
theorem hamiltonianCompleteNumber_eq_of_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    hamiltonianCompleteNumber G = hamiltonianCompleteNumber H := by
  have hset : {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianCompletion G E} =
      {k : ℕ | ∃ E : Finset (Sym2 W), E.card = k ∧ IsHamiltonianCompletion H E} := by
    ext k
    constructor
    · rintro ⟨E, rfl, hE⟩
      exact ⟨E.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩, by simp,
        map_isHamiltonianCompletion e E hE⟩
    · rintro ⟨E, rfl, hE⟩
      exact ⟨E.map ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩, by simp,
        map_isHamiltonianCompletion e.symm E hE⟩
  rw [hamiltonianCompleteNumber_def, hamiltonianCompleteNumber_def, hset]

/-- Graph isomorphisms preserve `hamiltonianPathCompleteNumber`. -/
theorem hamiltonianPathCompleteNumber_eq_of_iso [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    hamiltonianPathCompleteNumber G = hamiltonianPathCompleteNumber H := by
  have hset : {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧ IsHamiltonianPathCompletion G E} =
      {k : ℕ | ∃ E : Finset (Sym2 W), E.card = k ∧ IsHamiltonianPathCompletion H E} := by
    ext k
    constructor
    · rintro ⟨E, rfl, hE⟩
      exact ⟨E.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩, by simp,
        map_isHamiltonianPathCompletion e E hE⟩
    · rintro ⟨E, rfl, hE⟩
      exact ⟨E.map ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩, by simp,
        map_isHamiltonianPathCompletion e.symm E hE⟩
  rw [hamiltonianPathCompleteNumber_def, hamiltonianPathCompleteNumber_def, hset]

end BasicAPI

end Papers.arxiv_2209_04204

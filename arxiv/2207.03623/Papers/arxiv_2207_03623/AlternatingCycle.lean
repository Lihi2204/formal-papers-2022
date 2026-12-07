module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2207_03623.DartCycle
public import Papers.arxiv_2207_03623.AuxiliaryGraph

/-!
# Alternating Cycles in `L₂^H(G)` and Closed Dynamic `H`-Trails

This module formalizes (under standard Lean axioms) alternating cycles in the auxiliary graph
`L₂^H(G)` relative to `jointMatching G H c`, together with the forward construction mapping closed
dynamic `H`-trails (and cyclic dart sequences) in `G` to alternating cycles in `L₂^H(G)`:

1. **Alternating cycles in `L₂^H(G)` (`IsAlternatingCycle`, `StartsWithMJ`)**: edge-alternation
   characterization, even-length parity, starting-edge parity, and cyclic walk rotation helpers.
2. **Closed dynamic `H`-trail to alternating cycle (`dartsToVerts`, `dartSeqToCycle`,
   `trailToCycle`)**: interleaving dart lists into `L₂^H(G)` vertices, cycle/alternating/Euler
   correspondence (`dartSeqToCycle_isEuler_iff`, `trailToCycle_isEuler_iff`).

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v2`), Section 3:
 and auxiliary alternating-cycle rotation results.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph

variable {α β γ δ : Type*}

/-- Computable `DecidableEq` instance on `L2Vert G` when `α` and `β` have decidable equality. -/
instance instDecidableEqL2Vert {G : Graph α β} [DecidableEq α] [DecidableEq β] :
    DecidableEq (L2Vert G) :=
  fun u v ↦ decidable_of_iff (u.fst = v.fst ∧ u.edge = v.edge) L2Vert.ext_iff.symm

/-! ### Alternating Cycles in `L₂^H(G)` and Cycle Rotation Helpers -/

section AlternatingCycles

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- A closed walk `C` in `L₂^H(G)` is an alternating cycle with respect to `jointMatching G H c`
if `C.IsCycle` and edges around every vertex of `C` alternate in `jointMatching G H c`. -/
@[mk_iff isAlternatingCycle_def]
structure IsAlternatingCycle (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    {v : L2Vert G} (C : (L2H G H c).Walk v v) : Prop where
  isCycle : C.IsCycle
  isAlternating : C.toSubgraph.spanningCoe.IsAlternating (jointMatching G H c).spanningCoe

/-- Copying a closed walk along an endpoint equality preserves `IsAlternatingCycle`. -/
@[simp] theorem isAlternatingCycle_copy {v v' : L2Vert G} (C : (L2H G H c).Walk v v) (hv : v = v') :
    IsAlternatingCycle G H c (C.copy hv hv) ↔ IsAlternatingCycle G H c C := by subst hv; rfl

/-- Rotating an alternating cycle to another vertex in its support preserves
`IsAlternatingCycle`. -/
@[simp] theorem isAlternatingCycle_rotate [DecidableEq (L2Vert G)] {v u : L2Vert G}
    (C : (L2H G H c).Walk v v) (hu : u ∈ C.support) :
    IsAlternatingCycle G H c (C.rotate u hu) ↔ IsAlternatingCycle G H c C := by
  simp [isAlternatingCycle_def]

/-- Reversing an alternating cycle preserves `IsAlternatingCycle`. -/
@[simp] theorem isAlternatingCycle_reverse {v : L2Vert G} (C : (L2H G H c).Walk v v) :
    IsAlternatingCycle G H c C.reverse ↔ IsAlternatingCycle G H c C := by
  simp [isAlternatingCycle_def]

/-- Two cycles with equal underlying subgraphs satisfy `IsAlternatingCycle` together. -/
theorem isAlternatingCycle_of_toSubgraph_eq {v₁ v₂ : L2Vert G}
    {C₁ : (L2H G H c).Walk v₁ v₁} {C₂ : (L2H G H c).Walk v₂ v₂} (hC₁ : IsAlternatingCycle G H c C₁)
    (hC₂ : C₂.IsCycle) (hsub : C₁.toSubgraph = C₂.toSubgraph) : IsAlternatingCycle G H c C₂ :=
  ⟨hC₂, hsub ▸ hC₁.2⟩

private theorem cycle_edge_index_adj {v : L2Vert G} (C : (L2H G H c).Walk v v) (hC : C.IsCycle)
    {j : ℕ} (hj : j < C.length) : C.getVert j ≠ C.getVert ((j + 1) % C.length + 1) ∧
      C.toSubgraph.spanningCoe.Adj (C.getVert (j + 1)) (C.getVert j) ∧
      C.toSubgraph.spanningCoe.Adj (C.getVert (j + 1)) (C.getVert ((j + 1) % C.length + 1)) := by
  have hlen := hC.three_le_length; have hadj1 := (C.toSubgraph_adj_getVert hj).symm
  by_cases hj1 : j + 1 < C.length
  · rw [Nat.mod_eq_of_lt hj1]
    exact ⟨by simpa using hC.getVert_sub_one_ne_getVert_add_one (i := j + 1) hj1.le,
      hadj1, C.toSubgraph_adj_getVert hj1⟩
  · have hj_eq : j + 1 = C.length := by omega
    have hne : C.getVert j ≠ C.getVert 1 := by
      rw [show j = C.length - 1 by omega]; exact hC.snd_ne_penultimate.symm
    have hadj2 : C.toSubgraph.Adj (C.getVert (j + 1)) (C.getVert 1) := by
      simpa [hj_eq, C.getVert_length] using C.toSubgraph_adj_getVert (by omega : 0 < C.length)
    simpa [hj_eq, Nat.mod_self] using And.intro hne (And.intro hadj1 hadj2)

private theorem edges_getElem_next {v : L2Vert G} (C : (L2H G H c).Walk v v) {j : ℕ}
    (hj : j < C.length) : C.edges[(j + 1) % C.length]'(by
      simpa using Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
      s(C.getVert (j + 1), C.getVert ((j + 1) % C.length + 1)) := by
  rw [C.getElem_edges (by simpa using Nat.mod_lt _ (Nat.zero_lt_of_lt hj))]
  by_cases hlt : j + 1 < C.length
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [show j + 1 = C.length by omega, Nat.mod_self, C.getVert_length, C.getVert_zero]

/-- A closed walk in `L₂^H(G)` is an alternating cycle iff it is a cycle whose consecutive edges
alternate in `jointMatching G H c`. -/
theorem isAlternatingCycle_iff_edges_alternating {v : L2Vert G} (C : (L2H G H c).Walk v v) :
    IsAlternatingCycle G H c C ↔ C.IsCycle ∧ ∀ (j : ℕ) (hj : j < C.length),
      (C.edges[j]'(by simpa using hj) ∈ (jointMatching G H c).edgeSet ↔
        C.edges[(j + 1) % C.length]'(by simpa using Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) ∉
          (jointMatching G H c).edgeSet) := by
  constructor
  · intro hC; refine ⟨hC.1, fun j hj ↦ ?_⟩
    obtain ⟨hne, hadj1, hadj2⟩ := cycle_edge_index_adj C hC.1 hj
    have hxor := hC.2 hne hadj1 hadj2
    simp only [SimpleGraph.Subgraph.spanningCoe_adj, ← SimpleGraph.Subgraph.mem_edgeSet] at hxor
    rwa [C.getElem_edges (by simpa using hj), Sym2.eq_swap, edges_getElem_next C hj]
  · rintro ⟨hC, hEdges⟩; refine ⟨hC, fun x w w' hww' hxw hxw' ↦ ?_⟩
    obtain ⟨i, hix, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hxw)
    have hlen : 3 ≤ C.length := hC.three_le_length
    have hx_pair : ∃ j < C.length, x = C.getVert (j + 1) ∧
        (w = C.getVert j ∧ w' = C.getVert ((j + 1) % C.length + 1) ∨
          w' = C.getVert j ∧ w = C.getVert ((j + 1) % C.length + 1)) := by
      have pair_tac : ∀ {a b : L2Vert G}, w ∈ ({a, b} : Set (L2Vert G)) →
          w' ∈ ({a, b} : Set (L2Vert G)) → (w = a ∧ w' = b ∨ w' = a ∧ w = b) := by
        intro a b hw hw'; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
        rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;>
          first | exact (hww' rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      by_cases hend : i = 0 ∨ i = C.length
      · have hxv : x = v := hend.elim (fun h ↦ hix.symm.trans (h ▸ C.getVert_zero))
          (fun h ↦ hix.symm.trans (h ▸ C.getVert_length))
        have hw : w ∈ C.toSubgraph.neighborSet v := hxv ▸ hxw
        have hw' : w' ∈ C.toSubgraph.neighborSet v := hxv ▸ hxw'
        rw [hC.neighborSet_toSubgraph_endpoint, Set.pair_comm] at hw hw'
        simp only [SimpleGraph.Walk.snd, SimpleGraph.Walk.penultimate] at hw hw'
        refine ⟨C.length - 1, Nat.sub_lt (by omega) zero_lt_one,
          by rw [Nat.sub_add_cancel (by omega), C.getVert_length, hxv], ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; exact pair_tac hw hw'
      · have hipos : 0 < i := by omega
        have hilt : i < C.length := by omega
        have hw : w ∈ C.toSubgraph.neighborSet (C.getVert i) := hix ▸ hxw
        have hw' : w' ∈ C.toSubgraph.neighborSet (C.getVert i) := hix ▸ hxw'
        rw [hC.neighborSet_toSubgraph_internal hipos.ne' hilt] at hw hw'
        refine ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hipos, hix], ?_⟩
        rw [Nat.sub_add_cancel hipos, Nat.mod_eq_of_lt hilt]; exact pair_tac hw hw'
    obtain ⟨j, hj, hx_eq, hw_pair⟩ := hx_pair; have hadj := hEdges j hj
    rw [C.getElem_edges (by simpa using hj), Sym2.eq_swap, edges_getElem_next C hj] at hadj
    simp only [SimpleGraph.Subgraph.spanningCoe_adj, ← SimpleGraph.Subgraph.mem_edgeSet]
    rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [by rwa [hx_eq], by rw [hx_eq]; exact iff_not_comm.mp hadj]

/-- Edge-alternation characterization of an alternating cycle. -/
theorem IsAlternatingCycle.edges_alternating {v : L2Vert G} {C : (L2H G H c).Walk v v}
    (hC : IsAlternatingCycle G H c C) {j : ℕ} (hj : j < C.length) :
    C.edges[j]'(by simpa using hj) ∈ (jointMatching G H c).edgeSet ↔
      C.edges[(j + 1) % C.length]'(by simpa using Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) ∉
        (jointMatching G H c).edgeSet := ((isAlternatingCycle_iff_edges_alternating C).mp hC).2 j hj

/-- Every alternating cycle satisfies a parity formula relating all edges to the first edge. -/
theorem IsAlternatingCycle.edges_mem_jointMatching_iff_even {v : L2Vert G}
    {C : (L2H G H c).Walk v v} (hC : IsAlternatingCycle G H c C) : ∀ (j : ℕ) (hj : j < C.length),
      C.edges[j]'(by simpa using hj) ∈ (jointMatching G H c).edgeSet ↔
        (Even j ↔ C.edges[0]'(by have := hC.1.three_le_length; simp; omega) ∈
          (jointMatching G H c).edgeSet) := by
  intro j; induction j with | zero => intro _; simp | succ j ih =>
    intro hj; have hj0 : j < C.length := Nat.lt_of_succ_lt hj
    have ih' := ih hj0; have halt := hC.edges_alternating hj0
    simp only [Nat.mod_eq_of_lt hj] at halt; rw [Nat.even_add_one]; tauto

/-- Every alternating cycle has even length. -/
theorem IsAlternatingCycle.even_length {v : L2Vert G} {C : (L2H G H c).Walk v v}
    (hC : IsAlternatingCycle G H c C) : Even C.length := by
  have hpos : 0 < C.length := lt_of_lt_of_le (by omega) hC.1.three_le_length
  have hj : C.length - 1 < C.length := Nat.sub_lt hpos zero_lt_one
  have h1 := hC.edges_mem_jointMatching_iff_even (C.length - 1) hj
  have h2 := hC.edges_alternating hj
  simp only [show (C.length - 1 + 1) % C.length = 0 by rw [Nat.sub_add_cancel hpos, Nat.mod_self]]
    at h2
  have he : Even (C.length - 1 + 1) := (Nat.not_even_iff_odd.mp (by tauto)).add_one
  rwa [Nat.sub_add_cancel hpos] at he

/-- Every alternating cycle has length at least `4`. -/
theorem IsAlternatingCycle.four_le_length {v : L2Vert G} {C : (L2H G H c).Walk v v}
    (hC : IsAlternatingCycle G H c C) : 4 ≤ C.length := by
  have := hC.1.three_le_length; obtain ⟨m, _⟩ := hC.even_length; omega

/-- A closed walk in `L₂^H(G)` starts with a joint-matching edge if it is nonempty and its first
edge lies in `jointMatching G H c`. -/
def StartsWithMJ (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) {v : L2Vert G}
    (C : (L2H G H c).Walk v v) : Prop :=
  ∀ h : C ≠ .nil, C.edges.head (by simpa using h) ∈ (jointMatching G H c).edgeSet

/-- Unfolding characterization of `StartsWithMJ`. -/
theorem startsWithMJ_def {v : L2Vert G} (C : (L2H G H c).Walk v v) : StartsWithMJ G H c C ↔
    ∀ h : C ≠ .nil, C.edges.head (by simpa using h) ∈ (jointMatching G H c).edgeSet := Iff.rfl

/-- Characterization of `StartsWithMJ` in terms of the `0`-th edge of `C`. -/
theorem startsWithMJ_iff_getElem_zero {v : L2Vert G} {C : (L2H G H c).Walk v v} (hne : C ≠ .nil) :
    StartsWithMJ G H c C ↔ C.edges[0]'(by
      have hnil : ¬ C.Nil := by simpa [SimpleGraph.Walk.eq_nil_iff_nil] using hne
      simpa using SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil) ∈
        (jointMatching G H c).edgeSet := by
  have hh := List.head_eq_getElem_zero (by simpa using hne : C.edges ≠ [])
  exact ⟨fun h ↦ by rw [← hh]; exact h hne, fun h _ ↦ by rwa [hh]⟩

/-- An alternating cycle starts in `jointMatching G H c` iff its even-indexed edges do. -/
theorem IsAlternatingCycle.startsWithMJ_iff_even_mem {v : L2Vert G} {C : (L2H G H c).Walk v v}
    (hC : IsAlternatingCycle G H c C) : StartsWithMJ G H c C ↔ ∀ (j : ℕ) (hj : j < C.length),
      (Even j ↔ C.edges[j]'(by simpa using hj) ∈ (jointMatching G H c).edgeSet) := by
  rw [startsWithMJ_iff_getElem_zero hC.1.ne_nil]
  refine ⟨fun h0 j hj ↦ ?_, fun h ↦ (h 0 (by have := hC.1.three_le_length; omega)).mp Even.zero⟩
  have he := hC.edges_mem_jointMatching_iff_even j hj
  exact ⟨fun hv ↦ he.mpr (by tauto), fun hm ↦ (he.mp hm).mpr h0⟩

/-- An alternating cycle does not start in `jointMatching G H c` iff its odd-indexed edges do. -/
theorem IsAlternatingCycle.not_startsWithMJ_iff_odd_mem {v : L2Vert G} {C : (L2H G H c).Walk v v}
    (hC : IsAlternatingCycle G H c C) : ¬ StartsWithMJ G H c C ↔ ∀ (j : ℕ) (hj : j < C.length),
      (Odd j ↔ C.edges[j]'(by simpa using hj) ∈ (jointMatching G H c).edgeSet) := by
  rw [startsWithMJ_iff_getElem_zero hC.1.ne_nil]
  refine ⟨fun h0 j hj ↦ ?_, fun h hm ↦
    Nat.not_odd_zero ((h 0 (by have := hC.1.three_le_length; omega)).mpr hm)⟩
  have he := hC.edges_mem_jointMatching_iff_even j hj; rw [← Nat.not_even_iff_odd]; tauto

private theorem list_idxOf_getElem_le {X : Type*} [DecidableEq X] (l : List X) {k : ℕ}
    (hk : k < l.length) : l.idxOf l[k] ≤ k := by
  induction l generalizing k with | nil => simp at hk | cons a t ih => cases k with
  | zero => simp
  | succ k => rw [List.getElem_cons_succ, List.idxOf_cons]; split_ifs
              · exact Nat.zero_le _
              · exact Nat.succ_le_succ (ih (Nat.succ_lt_succ_iff.mp hk))

/-- Characterization of `(C.rotate (C.getVert k) _).darts` for a cycle `C` and `k < C.length`. -/
theorem isCycle_rotate_darts_eq {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v : V}
    {C : G.Walk v v} (hC : C.IsCycle) {k : ℕ} (hk : k < C.length) :
    (C.rotate (C.getVert k) (C.getVert_mem_support k)).darts = C.darts.rotate k := by
  have hk_lt : k < C.support.length := by rw [C.length_support]; omega
  have hle : C.support.idxOf (C.getVert k) ≤ k := by
    simpa [C.support_getElem_eq_getVert hk_lt] using list_idxOf_getElem_le C.support hk_lt
  have hidx := hC.getVert_injOn' (Nat.le_trans hle (Nat.le_sub_one_of_lt hk))
    (Nat.le_sub_one_of_lt hk) (C.getVert_support_idxOf (C.getVert_mem_support k))
  rw [SimpleGraph.Walk.rotate, SimpleGraph.Walk.darts_append,
    C.dropUntil_eq_drop (C.getVert_mem_support k), C.takeUntil_eq_take (C.getVert_mem_support k),
    SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_drop,
    SimpleGraph.Walk.darts_take, hidx, List.rotate_eq_drop_append_take (by simpa using hk.le)]

/-- Rotating an alternating cycle starting outside `M_J` by one step yields one starting in
`M_J`. -/
theorem IsAlternatingCycle.startsWithMJ_rotate_snd [DecidableEq (L2Vert G)] {v : L2Vert G}
    {C : (L2H G H c).Walk v v} (hC : IsAlternatingCycle G H c C) (h0 : ¬ StartsWithMJ G H c C) :
    StartsWithMJ G H c (C.rotate C.snd (C.getVert_mem_support 1)) := by
  have h1lt : 1 < C.length := lt_of_lt_of_le (by omega) hC.1.three_le_length
  have hnil : C.rotate C.snd (C.getVert_mem_support 1) ≠ .nil := by
    simpa [SimpleGraph.Walk.eq_nil_iff_nil] using hC.1.not_nil
  rw [startsWithMJ_iff_getElem_zero hnil]
  have hedges : (C.rotate C.snd (C.getVert_mem_support 1)).edges = C.edges.rotate 1 := by
    simp only [SimpleGraph.Walk.edges_eq_map_darts, isCycle_rotate_darts_eq hC.1 h1lt,
      List.map_rotate]
  have hget : (C.rotate C.snd (C.getVert_mem_support 1)).edges[0]'(by
      have hn : ¬ (C.rotate C.snd (C.getVert_mem_support 1)).Nil := by
        simpa [SimpleGraph.Walk.eq_nil_iff_nil] using hnil
      simpa using SimpleGraph.Walk.not_nil_iff_lt_length.mp hn) =
      C.edges[1]'(by simpa using h1lt) := by
    simp [hedges, Nat.mod_eq_of_lt (by simpa using h1lt)]
  rw [hget]; exact (hC.not_startsWithMJ_iff_odd_mem.mp h0 1 h1lt).mp odd_one

/-- For a closed walk `C`, `C.darts.map Dart.toProd` equals `C.support.dropLast.zip
(C.support.dropLast.rotate 1)`. -/
theorem walk_map_dart_toProd_eq_zip_dropLast {V : Type*} {G : SimpleGraph V} {v : V}
    (C : G.Walk v v) :
    C.darts.map SimpleGraph.Dart.toProd = C.support.dropLast.zip (C.support.dropLast.rotate 1) := by
  have hdl : C.support.dropLast.length = C.length := by simp
  refine List.ext_getElem (by simp [List.length_zip]) fun j hj1 hj2 ↦ ?_
  have hj : j < C.length := by simpa using hj1
  rw [List.getElem_map, SimpleGraph.Walk.darts_getElem_eq_getVert j (by simpa using hj),
    List.getElem_zip, List.getElem_rotate]; ext
  · simp [C.getVert_eq_support_getElem hj.le, List.getElem_dropLast]
  · by_cases hj' : j + 1 < C.length
    · have hmod : (j + 1) % C.support.dropLast.length = j + 1 := by
        rw [hdl]; exact Nat.mod_eq_of_lt hj'
      simp only [hmod, List.getElem_dropLast]; exact C.getVert_eq_support_getElem hj'.le
    · have hj_eq : j + 1 = C.length := by omega
      have hmod : (j + 1) % C.support.dropLast.length = 0 := by rw [hdl, hj_eq, Nat.mod_self]
      simp only [hmod, List.getElem_dropLast]
      conv_lhs => rw [hj_eq, C.getVert_length, ← C.getVert_zero,
        C.getVert_eq_support_getElem (Nat.zero_le _)]

/-- Rotating a closed walk to its own starting vertex returns the walk unchanged. -/
theorem walk_rotate_self {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v : V}
    (C : G.Walk v v) : C.rotate v C.start_mem_support = C := by simp [SimpleGraph.Walk.rotate]

/-- `Walk.rotate` is independent of the choice of `DecidableEq` instance. -/
theorem walk_rotate_decEq_irrel {V : Type*} {G : SimpleGraph V} (d₁ d₂ : DecidableEq V)
    {v u : V} (C : G.Walk v v) (hu : u ∈ C.support) :
    @SimpleGraph.Walk.rotate V G v d₁ C u hu = @SimpleGraph.Walk.rotate V G v d₂ C u hu := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂; rfl

/-- Two cycles are related by `Walk.rotate` iff their dart lists are cyclic rotations. -/
theorem isCycle_exists_rotate_iff_darts_isRotated {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {v₁ v₂ : V} {C₁ : G.Walk v₁ v₁} {C₂ : G.Walk v₂ v₂} (h₁ : C₁.IsCycle) (h₂ : C₂.IsCycle) :
    (∃ hv : v₂ ∈ C₁.support, C₁.rotate v₂ hv = C₂) ↔ C₁.darts.IsRotated C₂.darts := by
  constructor
  · rintro ⟨hv, rfl⟩; exact (C₁.rotate_darts v₂ hv).symm
  · rintro ⟨n, hn⟩; have hpos : 0 < C₁.length := lt_of_lt_of_le (by omega) h₁.three_le_length
    let m := n % C₁.length
    have hmod : C₁.darts.rotate m = C₂.darts := by
      simpa [m, SimpleGraph.Walk.length_darts] using (List.rotate_mod C₁.darts n).trans hn
    have hdarts : (C₁.rotate (C₁.getVert m) (C₁.getVert_mem_support m)).darts = C₂.darts :=
      (isCycle_rotate_darts_eq h₁ (Nat.mod_lt n hpos)).trans hmod
    have hne : C₂.darts ≠ [] := by simpa [SimpleGraph.Walk.darts_eq_nil] using h₂.not_nil
    have hne' : (C₁.rotate (C₁.getVert m) (C₁.getVert_mem_support m)).darts ≠ [] := by
      rw [hdarts]; exact hne
    have hhd : C₁.getVert m = v₂ := by
      have h1 := congrArg (fun d : G.Dart ↦ d.fst) (SimpleGraph.Walk.head_darts_eq_firstDart hne')
      have h2 := congrArg (fun d : G.Dart ↦ d.fst) (SimpleGraph.Walk.head_darts_eq_firstDart hne)
      have hhd_eq : ((C₁.rotate (C₁.getVert m) (C₁.getVert_mem_support m)).darts.head hne').fst =
          (C₂.darts.head hne).fst := by simp_rw [hdarts]
      exact h1.symm.trans (hhd_eq.trans h2)
    subst hhd; exact ⟨C₁.getVert_mem_support m, SimpleGraph.Walk.darts_injective hdarts⟩

/-- Rotating a cycle twice equals a single rotation. -/
theorem isCycle_rotate_rotate_eq {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v u w : V}
    {C : G.Walk v v} (hC : C.IsCycle) (hu : u ∈ C.support) (hw : w ∈ (C.rotate u hu).support) :
    (C.rotate u hu).rotate w hw = C.rotate w ((C.mem_support_rotate_iff u hu).mp hw) := by
  have h1 : C.darts.IsRotated ((C.rotate u hu).rotate w hw).darts :=
    ((SimpleGraph.Walk.rotate_darts _ _ _).trans (SimpleGraph.Walk.rotate_darts _ _ _)).symm
  exact (isCycle_exists_rotate_iff_darts_isRotated hC
    ((hC.rotate hu).rotate hw)).mpr h1 |>.choose_spec.symm

end AlternatingCycles

/-! ### From Closed Dynamic `H`-Trails to Alternating Cycles -/

section TrailToCycle

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Convert a list of linked darts `(x, y, e)` into interleaved vertices `f(x, e), f(y, e)`. -/
def dartsToVerts (G : Graph α β) :
    (l : List (α × α × β)) → (∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) → List (L2Vert G)
  | [], _ => []
  | d :: ds, hl => ⟨d.1, d.2.2, (hl d (by simp)).inc_left⟩ ::
      ⟨d.2.1, d.2.2, (hl d (by simp)).inc_right⟩ ::
      dartsToVerts G ds (fun x hx ↦ hl x (by simp [hx]))

private theorem dartsToVerts_length (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) : (dartsToVerts G l hl).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [dartsToVerts, List.length_cons, ih]; omega

private theorem dartsToVerts_proof_irrel (l : List (α × α × β))
    (hl₁ hl₂ : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) :
    dartsToVerts G l hl₁ = dartsToVerts G l hl₂ := by
  induction l with | nil => rfl | cons _ _ _ => simp only [dartsToVerts]

private theorem dartsToVerts_append (l₁ l₂ : List (α × α × β))
    (hl₁ : ∀ d ∈ l₁, G.IsLink d.2.2 d.1 d.2.1) (hl₂ : ∀ d ∈ l₂, G.IsLink d.2.2 d.1 d.2.1)
    (hl : ∀ d ∈ l₁ ++ l₂, G.IsLink d.2.2 d.1 d.2.1) :
    dartsToVerts G (l₁ ++ l₂) hl = dartsToVerts G l₁ hl₁ ++ dartsToVerts G l₂ hl₂ := by
  induction l₁ with
  | nil => exact dartsToVerts_proof_irrel l₂ _ hl₂
  | cons _ _ ih =>
    simp only [List.cons_append, dartsToVerts]; rw [ih (fun x hx ↦ hl₁ x (by simp [hx])) _]

/-- Interleaved vertex list of a rotated dart list equals the `(2 * n)`-rotation of `dartsToVerts`.
-/
theorem dartsToVerts_rotate (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) (n : ℕ)
    (hrot : ∀ d ∈ l.rotate n, G.IsLink d.2.2 d.1 d.2.1) :
    dartsToVerts G (l.rotate n) hrot = (dartsToVerts G l hl).rotate (2 * n) := by
  induction n generalizing l with
  | zero => simp only [List.rotate_zero, Nat.mul_zero]
  | succ n ih => cases l with | nil => rfl | cons d ds =>
    have hds : ∀ x ∈ ds ++ [d], G.IsLink x.2.2 x.1 x.2.1 := fun x hx ↦
      hl x (by simpa [or_comm] using hx)
    have hrot' : ∀ x ∈ (ds ++ [d]).rotate n, G.IsLink x.2.2 x.1 x.2.1 := by
      simpa [List.rotate_cons_succ] using hrot
    have hrot1 : (dartsToVerts G (d :: ds) hl).rotate 2 = dartsToVerts G (ds ++ [d]) hds := by
      rw [dartsToVerts_append ds [d] (fun x hx ↦ hl x (by simp [hx]))
        (fun x hx ↦ hl x (by simp [List.mem_singleton.mp hx])) hds]
      simp [dartsToVerts, List.rotate_cons_succ]
    rw [show dartsToVerts G ((d :: ds).rotate (n + 1)) hrot =
        dartsToVerts G ((ds ++ [d]).rotate n) hrot' by simp only [List.rotate_cons_succ],
      ih (ds ++ [d]) hds hrot', ← hrot1, List.rotate_rotate, Nat.mul_add, mul_one, Nat.add_comm 2]

private theorem edge_mem_of_mem_dartsToVerts {l : List (α × α × β)}
    {hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1} {u : L2Vert G}
    (hu : u ∈ dartsToVerts G l hl) : u.edge ∈ l.map (·.2.2) := by
  induction l with
  | nil => simp [dartsToVerts] at hu
  | cons d ds ih =>
    simp only [dartsToVerts, List.mem_cons] at hu; rcases hu with rfl | rfl | hu'
    exacts [List.mem_cons_self, List.mem_cons_self, List.mem_cons_of_mem _ (ih hu')]

private theorem dartsToVerts_nodup [G.Loopless] (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) (hnodup : (l.map (·.2.2)).Nodup) :
    (dartsToVerts G l hl).Nodup := by
  induction l with
  | nil => simp [dartsToVerts]
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [dartsToVerts, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨fun h ↦ (hl d (by simp)).ne (congrArg L2Vert.fst h),
        fun h ↦ hnodup.1 (edge_mem_of_mem_dartsToVerts h)⟩,
      fun h ↦ hnodup.1 (edge_mem_of_mem_dartsToVerts h),
      ih (fun x hx ↦ hl x (by simp [hx])) hnodup.2⟩

private theorem l2H_adj_of_dynamicStep [G.Loopless] {d₁ d₂ : α × α × β}
    (hd₁ : G.IsLink d₁.2.2 d₁.1 d₁.2.1) (hd₂ : G.IsLink d₂.2.2 d₂.1 d₂.2.1)
    (hne : d₁.2.2 ≠ d₂.2.2) (hstep : DynamicStep G H c d₁ d₂) :
    (L2H G H c).Adj ⟨d₁.2.1, d₁.2.2, hd₁.inc_right⟩ ⟨d₂.1, d₂.2.2, hd₂.inc_left⟩ := by
  rw [l2H_adj]; rcases hstep with ⟨hfst, hsnd⟩ | ⟨hsnd, hadj⟩
  · exact Or.inr ⟨by change d₁.2.1 ≠ d₂.1; rw [hsnd]; exact hd₂.ne.symm,
      ⟨d₁.1, d₁.2.1, hd₁, hfst.symm ▸ hsnd.symm ▸ hd₂⟩⟩
  · exact Or.inl ⟨hsnd, hne, hadj hd₁.edge_mem hd₂.edge_mem⟩

private theorem dartsToVerts_isChain [G.Loopless] (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) (hnodup : (l.map (·.2.2)).Nodup)
    (hchain : l.IsChain (DynamicStep G H c)) : (dartsToVerts G l hl).IsChain (L2H G H c).Adj := by
  induction l with
  | nil => simp [dartsToVerts]
  | cons d₁ rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have h1 : (L2H G H c).Adj ⟨d₁.1, d₁.2.2, (hl d₁ (by simp)).inc_left⟩
        ⟨d₁.2.1, d₁.2.2, (hl d₁ (by simp)).inc_right⟩ :=
      (l2H_adj G H c _ _).mpr (Or.inr ⟨(hl d₁ (by simp)).ne,
        parallel_self_of_mem (hl d₁ (by simp)).edge_mem⟩)
    have ih_r := ih (fun x hx ↦ hl x (by simp [hx])) hnodup.2 (List.isChain_cons.mp hchain).2
    cases rest with
    | nil => exact .cons_cons h1 (.singleton _)
    | cons d₂ ds => exact (ih_r.cons_cons (l2H_adj_of_dynamicStep (hl d₁ (by simp))
        (hl d₂ (by simp)) (fun heq ↦ hnodup.1 (by simp [heq]))
        (List.isChain_cons_cons.mp hchain).1)).cons_cons h1

private theorem dartsToVerts_getElem_even (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) {i : ℕ} (hi : i < l.length) :
    (dartsToVerts G l hl)[2 * i]'(by rw [dartsToVerts_length]; omega) =
      ⟨l[i].1, l[i].2.2, (hl l[i] (List.getElem_mem hi)).inc_left⟩ := by
  induction l generalizing i with | nil => simp at hi | cons d ds ih =>
  cases i with
  | zero => rfl
  | succ i =>
    simp only [dartsToVerts, Nat.mul_add, List.getElem_cons_succ]
    exact ih (fun x hx ↦ hl x (by simp [hx])) (Nat.succ_lt_succ_iff.mp hi)

private theorem dartsToVerts_getElem_odd (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) {i : ℕ} (hi : i < l.length) :
    (dartsToVerts G l hl)[2 * i + 1]'(by rw [dartsToVerts_length]; omega) =
      ⟨l[i].2.1, l[i].2.2, (hl l[i] (List.getElem_mem hi)).inc_right⟩ := by
  induction l generalizing i with | nil => simp at hi | cons d ds ih =>
  cases i with
  | zero => rfl
  | succ i =>
    simp only [dartsToVerts, Nat.mul_add, Nat.add_assoc, List.getElem_cons_succ]
    exact ih (fun x hx ↦ hl x (by simp [hx])) (Nat.succ_lt_succ_iff.mp hi)

private theorem dartsToVerts_head (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) (hne : l ≠ []) (hne' : dartsToVerts G l hl ≠ []) :
    (dartsToVerts G l hl).head hne' =
      ⟨(l.head hne).1, (l.head hne).2.2, (hl (l.head hne) (List.head_mem hne)).inc_left⟩ := by
  cases l with | nil => exact (hne rfl).elim | cons _ _ => rfl

private theorem dartsToVerts_getLast (l : List (α × α × β))
    (hl : ∀ d ∈ l, G.IsLink d.2.2 d.1 d.2.1) (hne : l ≠ []) (hne' : dartsToVerts G l hl ≠ []) :
    (dartsToVerts G l hl).getLast hne' = ⟨(l.getLast hne).2.1, (l.getLast hne).2.2,
      (hl (l.getLast hne) (List.getLast_mem hne)).inc_right⟩ := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons d ds ih =>
    cases ds with
    | nil => rfl
    | cons d₂ ds' =>
      simpa [dartsToVerts, List.getLast_cons (List.cons_ne_nil d₂ ds')] using
        ih (fun x hx ↦ hl x (by simp [hx])) (List.cons_ne_nil _ _) (by simp [dartsToVerts])

/-- Nonemptiness of `D.darts` for any valid cyclic dart sequence `D`. -/
theorem DynamicDartSeq.darts_ne_nil (D : DynamicDartSeq G H c) : D.darts ≠ [] := fun h ↦ by
  have := D.valid.1; simp [h] at this

/-- Starting vertex `f(x₀, e₀)` in `L₂^H(G)` of the cycle associated with `D`. -/
def dartSeqHeadVert (D : DynamicDartSeq G H c) : L2Vert G :=
  let d := D.darts.head D.darts_ne_nil
  ⟨d.1, d.2.2, (D.valid.2.2.1 d (List.head_mem _)).inc_left⟩

/-- Unfolding characterization of `dartSeqHeadVert`. -/
theorem dartSeqHeadVert_def (D : DynamicDartSeq G H c) : dartSeqHeadVert D =
    ⟨(D.darts.head D.darts_ne_nil).1, (D.darts.head D.darts_ne_nil).2.2,
      (D.valid.2.2.1 _ (List.head_mem _)).inc_left⟩ := rfl

/-- Chain adjacency of the support vertex list of `dartSeqToCycle D`. -/
theorem dartSeq_supportVerts_isChain [G.Loopless] (D : DynamicDartSeq G H c) :
    (dartsToVerts G D.darts D.valid.2.2.1 ++ [dartSeqHeadVert D]).IsChain (L2H G H c).Adj := by
  have hne := D.darts_ne_nil
  have hne' : dartsToVerts G D.darts D.valid.2.2.1 ≠ [] := fun h0 ↦ by
    have hl := congrArg List.length h0; rw [dartsToVerts_length, List.length_nil] at hl
    have := D.valid.1; omega
  refine (dartsToVerts_isChain D.darts D.valid.2.2.1 D.valid.2.1
    D.valid.2.2.2.1).append (List.isChain_singleton _) fun x hx y hy ↦ ?_
  rw [List.getLast?_eq_some_getLast hne', Option.mem_some_iff] at hx
  simp only [List.head?_cons, Option.mem_some_iff] at hy; subst x y
  rw [dartsToVerts_getLast D.darts D.valid.2.2.1 hne hne', dartSeqHeadVert_def]
  have hne_edge : (D.darts.getLast hne).2.2 ≠ (D.darts.head hne).2.2 := fun heq ↦ by
    have hlen := D.valid.1; rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at heq
    have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp D.valid.2.1
      (a₁ := ⟨D.darts.length - 1, by simp; omega⟩) (a₂ := ⟨0, by simp; omega⟩) (by simp [heq]))
    dsimp at this; omega
  exact l2H_adj_of_dynamicStep (D.valid.2.2.1 _ (List.getLast_mem hne))
    (D.valid.2.2.1 _ (List.head_mem hne)) hne_edge (D.valid.2.2.2.2 hne)

/-- Alternating cycle walk in `L₂^H(G)` corresponding to a valid cyclic dart sequence `D`. -/
def dartSeqToCycle [G.Loopless] (D : DynamicDartSeq G H c) :
    (L2H G H c).Walk (dartSeqHeadVert D) (dartSeqHeadVert D) :=
  let vs := dartsToVerts G D.darts D.valid.2.2.1 ++ [dartSeqHeadVert D]
  have hne : vs ≠ [] := by simp [vs]
  have hhead : vs.head hne = dartSeqHeadVert D := by
    have hne' : dartsToVerts G D.darts D.valid.2.2.1 ≠ [] := fun h0 ↦ by
      have hl := congrArg List.length h0; rw [dartsToVerts_length, List.length_nil] at hl
      have := D.valid.1; omega
    simp only [vs, List.head_append_of_ne_nil hne']
    exact dartsToVerts_head D.darts D.valid.2.2.1 D.darts_ne_nil hne'
  (SimpleGraph.Walk.ofSupport vs hne (dartSeq_supportVerts_isChain D)).copy hhead (by simp [vs])

/-- Exact vertex support of `dartSeqToCycle D`. -/
@[simp] theorem dartSeqToCycle_support [G.Loopless] (D : DynamicDartSeq G H c) :
    (dartSeqToCycle D).support = dartsToVerts G D.darts D.valid.2.2.1 ++ [dartSeqHeadVert D] := by
  simp [dartSeqToCycle]

/-- Length of `dartSeqToCycle D` is `2 * D.darts.length`. -/
@[simp] theorem dartSeqToCycle_length [G.Loopless] (D : DynamicDartSeq G H c) :
    (dartSeqToCycle D).length = 2 * D.darts.length := by
  have h := congrArg List.length (dartSeqToCycle_support D)
  rw [SimpleGraph.Walk.length_support, List.length_append, List.length_singleton,
    dartsToVerts_length] at h; omega

/-- Even-indexed vertices of `dartSeqToCycle D` are `f(d.1, d.2.2)`. -/
theorem dartSeqToCycle_getVert_even [G.Loopless] (D : DynamicDartSeq G H c) {i : ℕ}
    (hi : i < D.darts.length) : (dartSeqToCycle D).getVert (2 * i) =
      ⟨D.darts[i].1, D.darts[i].2.2, (D.valid.2.2.1 _ (List.getElem_mem hi)).inc_left⟩ := by
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by rw [dartSeqToCycle_length]; omega)]
  simp only [dartSeqToCycle_support]
  rw [List.getElem_append_left (by rw [dartsToVerts_length]; omega),
    dartsToVerts_getElem_even D.darts D.valid.2.2.1 hi]

/-- Odd-indexed vertices of `dartSeqToCycle D` are `f(d.2.1, d.2.2)`. -/
theorem dartSeqToCycle_getVert_odd [G.Loopless] (D : DynamicDartSeq G H c) {i : ℕ}
    (hi : i < D.darts.length) : (dartSeqToCycle D).getVert (2 * i + 1) =
      ⟨D.darts[i].2.1, D.darts[i].2.2, (D.valid.2.2.1 _ (List.getElem_mem hi)).inc_right⟩ := by
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by rw [dartSeqToCycle_length]; omega)]
  simp only [dartSeqToCycle_support]
  rw [List.getElem_append_left (by rw [dartsToVerts_length]; omega),
    dartsToVerts_getElem_odd D.darts D.valid.2.2.1 hi]

/-- Even-indexed edges of `dartSeqToCycle D` lie in `jointMatching G H c`. -/
theorem dartSeqToCycle_edges_even [G.Loopless] (D : DynamicDartSeq G H c) {i : ℕ}
    (hi : i < D.darts.length) :
    (dartSeqToCycle D).edges[2 * i]'(by simp [dartSeqToCycle_length]; omega) =
      s(⟨D.darts[i].1, D.darts[i].2.2, (D.valid.2.2.1 _ (List.getElem_mem hi)).inc_left⟩,
        ⟨D.darts[i].2.1, D.darts[i].2.2, (D.valid.2.2.1 _ (List.getElem_mem hi)).inc_right⟩) ∧
    (dartSeqToCycle D).edges[2 * i]'(by simp [dartSeqToCycle_length]; omega) ∈
      (jointMatching G H c).edgeSet := by
  rw [(dartSeqToCycle D).getElem_edges (by simp [dartSeqToCycle_length]; omega),
    dartSeqToCycle_getVert_even D hi, dartSeqToCycle_getVert_odd D hi,
    jointMatching_mem_edgeSet_iff]
  exact ⟨rfl, (D.valid.2.2.1 _ (List.getElem_mem hi)).ne, rfl⟩

/-- Odd-indexed edges of `dartSeqToCycle D` connect consecutive darts outside `M_J`. -/
theorem dartSeqToCycle_edges_odd [G.Loopless] (D : DynamicDartSeq G H c) {i : ℕ}
    (hi : i < D.darts.length) :
    let j := (i + 1) % D.darts.length
    have hj : j < D.darts.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
    (dartSeqToCycle D).edges[2 * i + 1]'(by simp [dartSeqToCycle_length]; omega) =
      s(⟨D.darts[i].2.1, D.darts[i].2.2, (D.valid.2.2.1 _ (List.getElem_mem hi)).inc_right⟩,
        ⟨D.darts[j].1, D.darts[j].2.2, (D.valid.2.2.1 _ (List.getElem_mem hj)).inc_left⟩) ∧
    (dartSeqToCycle D).edges[2 * i + 1]'(by simp [dartSeqToCycle_length]; omega) ∉
      (jointMatching G H c).edgeSet := by
  intro j hj
  rw [(dartSeqToCycle D).getElem_edges (by simp [dartSeqToCycle_length]; omega),
    dartSeqToCycle_getVert_odd D hi]
  have hvert : (dartSeqToCycle D).getVert (2 * i + 1 + 1) =
      ⟨D.darts[j].1, D.darts[j].2.2, (D.valid.2.2.1 _ (List.getElem_mem hj)).inc_left⟩ := by
    by_cases hlt : i + 1 < D.darts.length
    · simpa [show j = i + 1 from Nat.mod_eq_of_lt hlt, Nat.mul_add, Nat.add_assoc] using
        dartSeqToCycle_getVert_even D hlt
    · rw [show 2 * i + 1 + 1 = (dartSeqToCycle D).length by rw [dartSeqToCycle_length]; omega,
        (dartSeqToCycle D).getVert_length, dartSeqHeadVert_def]
      simp [show j = 0 by simp [j, show i + 1 = D.darts.length by omega], List.head_eq_getElem_zero]
  rw [hvert, jointMatching_mem_edgeSet_iff]; refine ⟨rfl, fun hbad ↦ ?_⟩; have hlen := D.valid.1
  have hij : i ≠ j := by
    dsimp [j]; by_cases hlt : i + 1 < D.darts.length
    exacts [by rw [Nat.mod_eq_of_lt hlt]; omega,
      by rw [show i + 1 = D.darts.length by omega, Nat.mod_self]; omega]
  exact hij (congrArg Fin.val (List.nodup_iff_injective_getElem.mp D.valid.2.1
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using hbad.2)))

/-- `dartSeqToCycle D` is a cycle in `L₂^H(G)`. -/
theorem dartSeqToCycle_isCycle [G.Loopless] (D : DynamicDartSeq G H c) :
    (dartSeqToCycle D).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length]
  have hnil : ¬ (dartSeqToCycle D).Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length, dartSeqToCycle_length]; have := D.valid.1; omega
  refine ⟨?_, by rw [dartSeqToCycle_length]; have := D.valid.1; omega⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_dropLast hnil,
    dartSeqToCycle_support, List.dropLast_concat]
  exact dartsToVerts_nodup D.darts D.valid.2.2.1 D.valid.2.1

/-- `dartSeqToCycle D` is an alternating cycle in `L₂^H(G)`. -/
theorem dartSeqToCycle_isAlternatingCycle [G.Loopless] (D : DynamicDartSeq G H c) :
    IsAlternatingCycle G H c (dartSeqToCycle D) := by
  rw [isAlternatingCycle_iff_edges_alternating]; refine ⟨dartSeqToCycle_isCycle D, fun j hj ↦ ?_⟩
  have hlen : (dartSeqToCycle D).length = 2 * D.darts.length := dartSeqToCycle_length D
  rw [hlen] at hj; rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · have hi : i < D.darts.length := by omega
    have hev := (dartSeqToCycle_edges_even D hi).2; have hodd := (dartSeqToCycle_edges_odd D hi).2
    simp only [Nat.mod_eq_of_lt (by rw [hlen]; omega : 2 * i + 1 < (dartSeqToCycle D).length)]
    tauto
  · have hi : i < D.darts.length := by omega
    have hodd := (dartSeqToCycle_edges_odd D hi).2
    have hmod : (2 * i + 1 + 1) % (dartSeqToCycle D).length = 2 * ((i + 1) % D.darts.length) := by
      rw [hlen]; by_cases hlt : i + 1 < D.darts.length
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega),
          show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      · rw [show i + 1 = D.darts.length by omega, Nat.mod_self, Nat.mul_zero,
          show 2 * i + 1 + 1 = 2 * D.darts.length by omega, Nat.mod_self]
    have hev := (dartSeqToCycle_edges_even D (Nat.mod_lt (i + 1) (Nat.zero_lt_of_lt hi))).2
    simp only [hmod]; tauto

/-- `dartSeqToCycle D` starts with an edge of `jointMatching G H c`. -/
theorem dartSeqToCycle_startsWithMJ [G.Loopless] (D : DynamicDartSeq G H c) :
    StartsWithMJ G H c (dartSeqToCycle D) := by
  rw [startsWithMJ_iff_getElem_zero (dartSeqToCycle_isCycle D).ne_nil]
  simpa using (dartSeqToCycle_edges_even D (i := 0) (by have := D.valid.1; omega)).2

/-- `u ∈ (dartSeqToCycle D).support ↔ u.edge ∈ D.edges`. -/
theorem mem_dartSeqToCycle_support_iff [G.Loopless] (D : DynamicDartSeq G H c) (u : L2Vert G) :
    u ∈ (dartSeqToCycle D).support ↔ u.edge ∈ D.edges := by
  constructor
  · intro hu; rw [dartSeqToCycle_support] at hu
    exact (List.mem_append.mp hu).elim edge_mem_of_mem_dartsToVerts fun h ↦ by
      rw [List.mem_singleton.mp h]; exact List.mem_map_of_mem (List.head_mem D.darts_ne_nil)
  · intro hu; rw [DynamicDartSeq.edges_def, List.mem_map] at hu
    obtain ⟨d, hd, hde⟩ := hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hlink := D.valid.2.2.1 _ (List.getElem_mem hi)
    rcases u.inc.eq_or_eq_of_isLink (hde.symm ▸ hlink) with hfst | hsnd
    · have heq : u = ⟨D.darts[i].1, D.darts[i].2.2, hlink.inc_left⟩ := L2Vert.ext hfst hde.symm
      rw [heq, ← dartSeqToCycle_getVert_even D hi]; exact SimpleGraph.Walk.getVert_mem_support _ _
    · have heq : u = ⟨D.darts[i].2.1, D.darts[i].2.2, hlink.inc_right⟩ := L2Vert.ext hsnd hde.symm
      rw [heq, ← dartSeqToCycle_getVert_odd D hi]; exact SimpleGraph.Walk.getVert_mem_support _ _

/-- `D` is Euler iff `dartSeqToCycle D` is a Hamiltonian cycle. -/
theorem dartSeqToCycle_isEuler_iff [G.Loopless] [DecidableEq (L2Vert G)]
    (D : DynamicDartSeq G H c) : D.IsEuler ↔ (dartSeqToCycle D).IsHamiltonianCycle := by
  rw [DynamicDartSeq.isEuler_def,
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨fun hD ↦ ⟨dartSeqToCycle_isCycle D, fun u ↦
      (mem_dartSeqToCycle_support_iff D u).mpr (hD u.edge u.edge_mem)⟩, fun hH e he ↦ ?_⟩
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact (mem_dartSeqToCycle_support_iff D ⟨x, e, hxy.inc_left⟩).mp (hH.2 ⟨x, e, hxy.inc_left⟩)

/-- Canonical starting vertex `f(W.fst, W.firstEdge)` in `L₂^H(G)` of a dynamic `H`-walk `W`. -/
def DynamicHWalk.headL2Vert (W : DynamicHWalk G H c) : L2Vert G :=
  ⟨W.fst, W.firstEdge, W.headBlock.headEdge_isLink.inc_left⟩

/-- Unfolding characterization of `DynamicHWalk.headL2Vert`. -/
theorem DynamicHWalk.headL2Vert_def (W : DynamicHWalk G H c) :
    W.headL2Vert = ⟨W.fst, W.firstEdge, W.headBlock.headEdge_isLink.inc_left⟩ := rfl

/-- Starting vertex of `dartSeqToCycle (toDartSeq W htr hcl)` equals `W.headL2Vert`. -/
theorem dartSeqHeadVert_toDartSeq (W : DynamicHWalk G H c) (htr : W.IsTrail) (hcl : W.IsClosed) :
    dartSeqHeadVert (toDartSeq W htr hcl) = W.headL2Vert := by
  have hne := (toDartSeq W htr hcl).darts_ne_nil
  have hhd : (toDartSeq W htr hcl).darts.head hne = (W.fst, W.headBlock.snd, W.firstEdge) := by
    rw [DynamicHWalk.list_head_eq_of_eq
      ((toDartSeq_darts W htr hcl).trans (DynamicHWalk.darts_eq_flatMap_darts W)) hne,
      DynamicHWalk.head_flatMap_of_ne_nil ParallelBlock.darts W.blocks W.blocks_ne_nil
        (fun b _ ↦ b.darts_ne_nil)]
    simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, List.head_map,
      DynamicHWalk.fst_def, DynamicHWalk.firstEdge_def, DynamicHWalk.headBlock_def]
  exact L2Vert.ext (congrArg Prod.fst hhd) (congrArg (fun d ↦ d.2.2) hhd)

/-- Alternating cycle in `L₂^H(G)` associated with a closed dynamic `H`-trail `W`. -/
def trailToCycle [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail) (hcl : W.IsClosed) :
    (L2H G H c).Walk W.headL2Vert W.headL2Vert :=
  (dartSeqToCycle (toDartSeq W htr hcl)).copy (dartSeqHeadVert_toDartSeq W htr hcl)
    (dartSeqHeadVert_toDartSeq W htr hcl)

/-- `trailToCycle` equals the endpoint-adjusted copy of `dartSeqToCycle (toDartSeq W htr hcl)`. -/
theorem trailToCycle_eq_copy [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) : trailToCycle W htr hcl = (dartSeqToCycle (toDartSeq W htr hcl)).copy
      (dartSeqHeadVert_toDartSeq W htr hcl) (dartSeqHeadVert_toDartSeq W htr hcl) := rfl

/-- Darts of `trailToCycle W htr hcl` coincide with `(dartSeqToCycle (toDartSeq W htr hcl)).darts`.
-/
@[simp] theorem trailToCycle_darts [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) :
    (trailToCycle W htr hcl).darts = (dartSeqToCycle (toDartSeq W htr hcl)).darts := by
  simp [trailToCycle]

/-- Length of `trailToCycle W htr hcl`. -/
@[simp] theorem trailToCycle_length [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) : (trailToCycle W htr hcl).length = 2 * W.edges.length := by
  simp [trailToCycle]

/-- `trailToCycle W htr hcl` is a cycle in `L₂^H(G)`. -/
theorem trailToCycle_isCycle [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) : (trailToCycle W htr hcl).IsCycle :=
  (SimpleGraph.Walk.isCycle_copy _ _).mpr (dartSeqToCycle_isCycle (toDartSeq W htr hcl))

/-- `trailToCycle W htr hcl` is an alternating cycle in `L₂^H(G)`. -/
theorem trailToCycle_isAlternatingCycle [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) : IsAlternatingCycle G H c (trailToCycle W htr hcl) :=
  (isAlternatingCycle_copy _ _).mpr (dartSeqToCycle_isAlternatingCycle (toDartSeq W htr hcl))

/-- `trailToCycle W htr hcl` starts with an edge in `jointMatching G H c`. -/
theorem trailToCycle_startsWithMJ [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) : StartsWithMJ G H c (trailToCycle W htr hcl) := fun hne ↦ by
  simpa [trailToCycle, SimpleGraph.Walk.edges_copy] using
    dartSeqToCycle_startsWithMJ (toDartSeq W htr hcl) (fun h0 ↦ hne (by simp [trailToCycle, h0]))

/-- Even-indexed vertices of `trailToCycle W htr hcl` match `W.darts[i].1`. -/
theorem trailToCycle_getVert_even [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) {i : ℕ} (hi : i < W.darts.length) :
    (trailToCycle W htr hcl).getVert (2 * i) = ⟨W.darts[i].1, W.darts[i].2.2,
      (W.isLink_of_mem_darts (List.getElem_mem hi)).inc_left⟩ := by
  simpa [trailToCycle] using dartSeqToCycle_getVert_even (toDartSeq W htr hcl) hi

/-- Odd-indexed vertices of `trailToCycle W htr hcl` match `W.darts[i].2.1`. -/
theorem trailToCycle_getVert_odd [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) {i : ℕ} (hi : i < W.darts.length) :
    (trailToCycle W htr hcl).getVert (2 * i + 1) = ⟨W.darts[i].2.1, W.darts[i].2.2,
      (W.isLink_of_mem_darts (List.getElem_mem hi)).inc_right⟩ := by
  simpa [trailToCycle] using dartSeqToCycle_getVert_odd (toDartSeq W htr hcl) hi

/-- `u ∈ (trailToCycle W htr hcl).support ↔ u.edge ∈ W.edges`. -/
theorem trailToCycle_mem_support_iff [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) (u : L2Vert G) :
    u ∈ (trailToCycle W htr hcl).support ↔ u.edge ∈ W.edges := by
  simpa [trailToCycle, DynamicDartSeq.edges_def] using
    mem_dartSeqToCycle_support_iff (toDartSeq W htr hcl) u

/-- `W` is Euler iff `trailToCycle W htr hcl` is a Hamiltonian cycle in `L₂^H(G)`. -/
theorem trailToCycle_isEuler_iff [G.Loopless] [DecidableEq (L2Vert G)] (W : DynamicHWalk G H c)
    (htr : W.IsTrail) (hcl : W.IsClosed) :
    W.IsEuler ↔ (trailToCycle W htr hcl).IsHamiltonianCycle := by
  rw [← toDartSeq_isEuler_iff W htr hcl, dartSeqToCycle_isEuler_iff]; simp [trailToCycle]

end TrailToCycle

end Papers.arxiv_2207_03623

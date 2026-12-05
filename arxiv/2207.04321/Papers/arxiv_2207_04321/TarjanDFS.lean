module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import Papers.arxiv_2207_04321.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# CSR Digraph Bridge and Tarjan's Articulation-Point Theorem

This module provides the pure graph-theoretic foundation for the `O(n m)` Word-RAM formalization
of Algorithm 1 (Theorem 2.4) and the augmentation loop (Lemma 2.5) from Raed Jaberi,
*Minimum strongly biconnected spanning directed subgraph problem* (`arXiv:2207.04321`).

## Main definitions

- `csrDigraph`: the loopless `Digraph (Fin G.n)` represented by a CSR graph
  `G : Cslib.Algorithms.WordRAM.DFS.Graph`.
- `arcListDigraph`: the loopless `Digraph (Fin n)` formed by the first `k` pairs `(src i, dst i)`.
- `IsAnc`: DFS-tree ancestor relation induced by a parent function `par : Fin n → ℕ`.
- `TarjanTree`: post-DFS certificate bundling discovery times, low-link values, parent pointers,
  no-cross-edges, and low-link witnesses on a connected simple graph on `Fin n`.

## Main results

- `arcCount_csrDigraph_le_m`, `card_le_m_of_isStronglyConnected`: arc-count bounds relating
  `csrDigraph G` to `G.m`.
- `arcCount_arcListDigraph_le`, `underlyingGraph_arcListDigraph_append`: size and edge-addition
  semantics for in-memory arc lists.
- `TarjanTree.isCutVertex_zero_of_two_children`, `TarjanTree.isCutVertex_of_low_ge_disc`:
  soundness of Tarjan's root and non-root articulation-point criteria.
- `TarjanTree.isBiconnected_of_no_cut`: completeness of Tarjan's criterion (if neither root nor
  non-root triggers, the graph is biconnected).
- `not_same_block_of_cut_separated`, `exists_cross_arc_of_cutVertex`: removing a cut vertex `c`
  separates vertices into distinct blocks, and any strongly biconnected supergraph contains a
  directed arc crossing the cut-induced partition.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.Algorithms.WordRAM.DFS

/-! ### 1. CSR Digraph Bridge -/

section CSRBridge

/-- The loopless directed graph on `Fin G.n` represented by a Word-RAM CSR graph `G`: an arc
`u → v` is present iff `u ≠ v` and `v ∈ G.adj u`. -/
def csrDigraph (G : Cslib.Algorithms.WordRAM.DFS.Graph) : Digraph (Fin G.n) where
  Adj u v := u ≠ v ∧ v ∈ G.adj u

/-- Adjacency characterization for `csrDigraph`. -/
theorem csrDigraph_adj (G : Cslib.Algorithms.WordRAM.DFS.Graph) {u v : Fin G.n} :
    (csrDigraph G).Adj u v ↔ u ≠ v ∧ v ∈ G.adj u :=
  Iff.rfl

/-- `csrDigraph G` is always loopless. -/
theorem csrDigraph_isLoopless (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    IsLoopless (csrDigraph G) :=
  isLoopless_iff.mpr fun _ h => h.1 rfl

private theorem csrOffset_eq_sum_fin {N : ℕ} (adj : Fin N → List (Fin N)) (k : ℕ)
    (hk : k ≤ N) :
    csrOffset adj k = ∑ u : Fin N, if u.val < k then (adj u).length else 0 := by
  induction k with
  | zero => simp [csrOffset]
  | succ k ih =>
    have hlt : k < N := by omega
    rw [csrOffset_succ adj hlt, ih (by omega)]
    let fk : Fin N := ⟨k, hlt⟩
    have hsplit : (∑ u : Fin N, if u.val < k + 1 then (adj u).length else 0) =
        (∑ u : Fin N, if u.val < k then (adj u).length else 0) + (adj fk).length := by
      have hterm : ∀ u : Fin N,
          (if u.val < k + 1 then (adj u).length else 0) =
            (if u.val < k then (adj u).length else 0) +
              (if u = fk then (adj u).length else 0) := by
        intro u
        by_cases h1 : u.val < k
        · have hne : u ≠ fk := fun heq => by simp [fk, heq] at h1
          simp [h1, Nat.lt_succ_of_lt h1, hne]
        · by_cases h2 : u = fk
          · subst h2; simp [fk]
          · have hnot : ¬u.val < k + 1 := by
              intro hlt'
              apply h2
              exact Fin.ext (by simp [fk]; omega)
            simp [h1, h2, hnot]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit]

/-- The CSR total arc count `G.m` equals the sum of adjacency-list lengths. -/
theorem graph_m_eq_sum (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    G.m = ∑ u : Fin G.n, (G.adj u).length := by
  have h := csrOffset_eq_sum_fin G.adj G.n le_rfl
  simpa [Cslib.Algorithms.WordRAM.DFS.Graph.m] using h

/-- The number of simple directed arcs in `csrDigraph G` is at most the CSR arc count `G.m`. -/
theorem arcCount_csrDigraph_le_m (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    arcCount (csrDigraph G) ≤ G.m := by
  classical
  rw [graph_m_eq_sum]
  have hcard : arcCount (csrDigraph G) =
      ∑ u : Fin G.n, (Finset.univ.filter fun v : Fin G.n => (csrDigraph G).Adj u v).card := by
    rw [arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  rw [hcard]
  refine Finset.sum_le_sum fun u _ => ?_
  calc
    (Finset.univ.filter fun v : Fin G.n => (csrDigraph G).Adj u v).card
        ≤ (G.adj u).toFinset.card := by
          refine Finset.card_le_card fun v hv => ?_
          rw [Finset.mem_filter] at hv
          exact List.mem_toFinset.mpr hv.2.2
    _ ≤ (G.adj u).length := List.toFinset_card_le (G.adj u)

/-- Every strongly connected CSR graph on `n ≥ 2` vertices has `n ≤ G.m`. -/
theorem card_le_m_of_isStronglyConnected (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hn : 2 ≤ G.n) (hsc : IsStronglyConnected (csrDigraph G)) : G.n ≤ G.m := by
  have hcard : 2 ≤ Fintype.card (Fin G.n) := by simpa using hn
  have h1 := card_le_arcCount_of_isStronglyConnected hcard hsc
  rw [Fintype.card_fin] at h1
  exact h1.trans (arcCount_csrDigraph_le_m G)

end CSRBridge

/-! ### 2. In-Memory Arc-List Digraph -/

section ArcList

/-- The loopless directed graph on `Fin n` whose arcs are the pairs `(src i, dst i)` for `i < k`
with `src i ≠ dst i`. -/
def arcListDigraph (n : ℕ) (src dst : ℕ → ℕ) (k : ℕ) : Digraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i < k, src i = u.val ∧ dst i = v.val

/-- Adjacency characterization for `arcListDigraph`. -/
theorem arcListDigraph_adj {n : ℕ} {src dst : ℕ → ℕ} {k : ℕ} {u v : Fin n} :
    (arcListDigraph n src dst k).Adj u v ↔
      u ≠ v ∧ ∃ i < k, src i = u.val ∧ dst i = v.val :=
  Iff.rfl

/-- `arcListDigraph` is always loopless. -/
theorem arcListDigraph_isLoopless (n : ℕ) (src dst : ℕ → ℕ) (k : ℕ) :
    IsLoopless (arcListDigraph n src dst k) :=
  isLoopless_iff.mpr fun _ h => h.1 rfl

/-- An empty arc list produces the bottom digraph. -/
theorem arcListDigraph_zero (n : ℕ) (src dst : ℕ → ℕ) :
    arcListDigraph n src dst 0 = ⊥ := by
  ext u v
  simp [arcListDigraph]

/-- Extending an arc list while preserving earlier entries yields a supergraph. -/
theorem arcListDigraph_mono {n : ℕ} {src₁ dst₁ src₂ dst₂ : ℕ → ℕ} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂)
    (hsrc : ∀ i < k₁, src₁ i = src₂ i) (hdst : ∀ i < k₁, dst₁ i = dst₂ i) :
    arcListDigraph n src₁ dst₁ k₁ ≤ arcListDigraph n src₂ dst₂ k₂ := by
  intro u v ⟨hne, i, hi, hs, hd⟩
  exact ⟨hne, i, lt_of_lt_of_le hi hle, (hsrc i hi).symm.trans hs, (hdst i hi).symm.trans hd⟩

/-- Congruence for `arcListDigraph` when `src` and `dst` agree on `i < k`. -/
theorem arcListDigraph_congr {n : ℕ} {src₁ dst₁ src₂ dst₂ : ℕ → ℕ} {k : ℕ}
    (hsrc : ∀ i < k, src₁ i = src₂ i) (hdst : ∀ i < k, dst₁ i = dst₂ i) :
    arcListDigraph n src₁ dst₁ k = arcListDigraph n src₂ dst₂ k :=
  le_antisymm (arcListDigraph_mono le_rfl hsrc hdst)
    (arcListDigraph_mono le_rfl (fun i hi => (hsrc i hi).symm) (fun i hi => (hdst i hi).symm))

/-- Appending a single loopless arc `(u, v)` at index `k` adds the edge `s(u, v)` to the
underlying undirected graph. -/
theorem underlyingGraph_arcListDigraph_append {n : ℕ} {src dst src' dst' : ℕ → ℕ} {k : ℕ}
    {u v : Fin n} (huv : u ≠ v)
    (hsrc : ∀ i < k, src' i = src i) (hdst : ∀ i < k, dst' i = dst i)
    (hsk : src' k = u.val) (hdk : dst' k = v.val) :
    underlyingGraph (arcListDigraph n src' dst' (k + 1)) =
      underlyingGraph (arcListDigraph n src dst k) ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
  ext a b
  simp only [underlyingGraph_adj, arcListDigraph_adj, SimpleGraph.sup_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, ⟨_, i, hi, hs, hd⟩ | ⟨_, i, hi, hs, hd⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨hab, Or.inl ⟨hab, i, hlt, (hsrc i hlt).symm.trans hs,
          (hdst i hlt).symm.trans hd⟩⟩
      · exact Or.inr ⟨Or.inl ⟨Fin.ext (hs.symm.trans hsk), Fin.ext (hd.symm.trans hdk)⟩, hab⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨hab, Or.inr ⟨hab.symm, i, hlt, (hsrc i hlt).symm.trans hs,
          (hdst i hlt).symm.trans hd⟩⟩
      · exact Or.inr ⟨Or.inr ⟨Fin.ext (hd.symm.trans hdk), Fin.ext (hs.symm.trans hsk)⟩, hab⟩
  · rintro (⟨hab, ⟨_, i, hi, hs, hd⟩ | ⟨_, i, hi, hs, hd⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hab⟩)
    · exact ⟨hab, Or.inl ⟨hab, i, Nat.lt_succ_of_lt hi, (hsrc i hi).trans hs,
        (hdst i hi).trans hd⟩⟩
    · exact ⟨hab, Or.inr ⟨hab.symm, i, Nat.lt_succ_of_lt hi, (hsrc i hi).trans hs,
        (hdst i hi).trans hd⟩⟩
    · exact ⟨huv, Or.inl ⟨huv, k, Nat.lt_succ_self k, hsk, hdk⟩⟩
    · exact ⟨huv.symm, Or.inr ⟨huv, k, Nat.lt_succ_self k, hsk, hdk⟩⟩

/-- The number of arcs in `arcListDigraph n src dst k` is at most `k`. -/
theorem arcCount_arcListDigraph_le (n : ℕ) (src dst : ℕ → ℕ) (k : ℕ) :
    arcCount (arcListDigraph n src dst k) ≤ k := by
  classical
  let s : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => (arcListDigraph n src dst k).Adj p.1 p.2
  have h1 : arcCount (arcListDigraph n src dst k) = s.card :=
    arcCount_eq_card_filter (arcListDigraph n src dst k)
  rw [h1]
  let f : Fin n × Fin n → ℕ × ℕ := fun p => (p.1.val, p.2.val)
  have hfinj : Function.Injective f := fun p q h => by
    cases p; cases q
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hsub : s.image f ⊆ (Finset.range k).image (fun i => (src i, dst i)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hadj := (Finset.mem_filter.mp hp).2
    rcases hadj.2 with ⟨i, hi, hs, hd⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, Prod.ext hs hd⟩
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injective s hfinj).symm
    _ ≤ ((Finset.range k).image (fun i => (src i, dst i))).card := Finset.card_le_card hsub
    _ ≤ (Finset.range k).card := Finset.card_image_le
    _ = k := Finset.card_range k

end ArcList

/-! ### 3. DFS Tree Ancestry and Tarjan's Articulation-Point Theorem -/

section Tarjan

/-- Parent-to-child step relation for a DFS tree rooted at `0 : Fin n`. -/
def TreeStep {n : ℕ} (par : Fin n → ℕ) (x y : Fin n) : Prop :=
  y.val ≠ 0 ∧ par y = x.val

/-- DFS-tree ancestry: `IsAnc par u v` holds iff `v` lies in the subtree rooted at `u`. -/
def IsAnc {n : ℕ} (par : Fin n → ℕ) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (TreeStep par) u v

/-- Reflexivity of `IsAnc`. -/
theorem IsAnc.refl {n : ℕ} {par : Fin n → ℕ} (u : Fin n) : IsAnc par u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsAnc`. -/
theorem IsAnc.trans {n : ℕ} {par : Fin n → ℕ} {u v w : Fin n}
    (h1 : IsAnc par u v) (h2 : IsAnc par v w) : IsAnc par u w :=
  Relation.ReflTransGen.trans h1 h2

/-- A single parent-to-child step gives `IsAnc`. -/
theorem IsAnc.single {n : ℕ} {par : Fin n → ℕ} {u v : Fin n}
    (hv : v.val ≠ 0) (hp : par v = u.val) : IsAnc par u v :=
  Relation.ReflTransGen.single ⟨hv, hp⟩

/-- Monotonicity of `IsAnc` when `par` is preserved on all vertices along a path. -/
theorem IsAnc.mono_of_eq {n : ℕ} {par₁ par₂ : Fin n → ℕ} {P : Fin n → Prop}
    (hP : ∀ x y, y.val ≠ 0 → par₁ y = x.val → P y → P x)
    (heq : ∀ y, P y → par₂ y = par₁ y)
    {u v : Fin n} (h : IsAnc par₁ u v) (hPv : P v) : IsAnc par₂ u v := by
  induction h with
  | refl => exact .refl _
  | @tail b c h1 hbc ih =>
    have hPb : P b := hP b c hbc.1 hbc.2 hPv
    exact (ih hPb).trans (.single hbc.1 ((heq c hPv).trans hbc.2))

/-- Post-DFS certificate computed by Tarjan's articulation-point DFS on a connected simple graph
`U : SimpleGraph (Fin n)` with `2 ≤ n`, rooted at `0`. -/
structure TarjanTree {n : ℕ} (U : SimpleGraph (Fin n)) where
  /-- At least two vertices so root `0` exists and non-root vertices exist. -/
  two_le : 2 ≤ n
  /-- Discovery timestamps `1 ≤ disc v ≤ n`. -/
  disc : Fin n → ℕ
  /-- Low-link values. -/
  low : Fin n → ℕ
  /-- Parent pointers (`par 0 = n`; for `v ≠ 0`, `par v < n`). -/
  par : Fin n → ℕ
  /-- Root child count. -/
  rootChildren : ℕ
  /-- Every vertex is discovered (`disc v ≥ 1`). -/
  disc_pos : ∀ v : Fin n, 0 < disc v
  /-- Root `0` is discovered first (`disc 0 = 1`). -/
  disc_zero : disc ⟨0, by omega⟩ = 1
  /-- Discovery times are injective. -/
  disc_inj : Function.Injective disc
  /-- Root has sentinel parent `n`. -/
  par_zero : par ⟨0, by omega⟩ = n
  /-- Every non-root vertex has an in-bounds parent. -/
  par_lt : ∀ v : Fin n, v.val ≠ 0 → par v < n
  /-- Every tree edge `{par v, v}` is an edge of `U`. -/
  par_adj : ∀ v : Fin n, (hv : v.val ≠ 0) → U.Adj ⟨par v, par_lt v hv⟩ v
  /-- Discovery time strictly increases from parent to child. -/
  disc_par_lt : ∀ v : Fin n, (hv : v.val ≠ 0) → disc ⟨par v, par_lt v hv⟩ < disc v
  /-- `rootChildren` counts the DFS-tree children of root `0`. -/
  rootChildren_eq : rootChildren =
    (Finset.univ.filter fun w : Fin n => w.val ≠ 0 ∧ par w = 0).card
  /-- DFS no-cross-edges property: every edge of `U` connects an ancestor and a descendant. -/
  no_cross : ∀ x y : Fin n, U.Adj x y → IsAnc par x y ∨ IsAnc par y x
  /-- Low-link upper bound by own discovery time. -/
  low_le_disc : ∀ u : Fin n, low u ≤ disc u
  /-- Low-link upper bound by every non-parent neighbor's discovery time. -/
  low_le_back : ∀ u w : Fin n, U.Adj u w → w.val ≠ par u → low u ≤ disc w
  /-- Low-link monotonicity along tree edges. -/
  low_le_child : ∀ u w : Fin n, w.val ≠ 0 → par w = u.val → low u ≤ low w
  /-- Low-link witness: if `low u < disc u`, some descendant of `u` has an edge to a vertex
  with discovery time `low u`. -/
  low_witness : ∀ u : Fin n, low u = disc u ∨
    ∃ x y : Fin n, IsAnc par u x ∧ U.Adj x y ∧ y.val ≠ par x ∧ disc y = low u

namespace TarjanTree

variable {n : ℕ} {U : SimpleGraph (Fin n)} (T : TarjanTree U)

/-- Discovery time is monotone along `IsAnc`. -/
theorem disc_le_of_isAnc {u v : Fin n} (h : IsAnc T.par u v) : T.disc u ≤ T.disc v := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    have hlt := T.disc_par_lt c hbc.1
    have hbeq : (⟨T.par c, T.par_lt c hbc.1⟩ : Fin n) = b := Fin.ext hbc.2
    rw [hbeq] at hlt
    omega

/-- Discovery time strictly increases along proper ancestry. -/
theorem disc_lt_of_isAnc_ne {u v : Fin n} (h : IsAnc T.par u v) (hne : u ≠ v) :
    T.disc u < T.disc v := by
  have hle := T.disc_le_of_isAnc h
  have hdne : T.disc u ≠ T.disc v := fun heq => hne (T.disc_inj heq)
  omega

/-- `IsAnc` is antisymmetric. -/
theorem eq_of_isAnc_of_isAnc {u v : Fin n} (h1 : IsAnc T.par u v) (h2 : IsAnc T.par v u) :
    u = v :=
  T.disc_inj (le_antisymm (T.disc_le_of_isAnc h1) (T.disc_le_of_isAnc h2))

/-- Root `0` is an ancestor of every vertex. -/
theorem isAnc_zero (v : Fin n) : IsAnc T.par ⟨0, by have := T.two_le; omega⟩ v := by
  suffices ∀ d (x : Fin n), T.disc x ≤ d → IsAnc T.par ⟨0, by have := T.two_le; omega⟩ x from
    this (T.disc v) v le_rfl
  intro d
  induction d with
  | zero =>
    intro x hx
    exact absurd hx (by have := T.disc_pos x; omega)
  | succ d ih =>
    intro x hx
    by_cases hx0 : x.val = 0
    · have hxeq : x = ⟨0, by have := T.two_le; omega⟩ := Fin.ext hx0
      rw [hxeq]
      exact .refl _
    · let p : Fin n := ⟨T.par x, T.par_lt x hx0⟩
      have hlt : T.disc p < T.disc x := T.disc_par_lt x hx0
      exact (ih p (by omega)).trans (.single hx0 rfl)

/-- If `a` and `b` are both ancestors of `x`, then one is an ancestor of the other. -/
theorem isAnc_total_of_common_desc {a b x : Fin n}
    (ha : IsAnc T.par a x) (hb : IsAnc T.par b x) :
    IsAnc T.par a b ∨ IsAnc T.par b a := by
  induction hb with
  | refl => exact Or.inl ha
  | @tail c d hbc hcd ih =>
    rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨e, hae, hed⟩
    · exact Or.inr (IsAnc.trans hbc (IsAnc.single hcd.1 hcd.2))
    · have hec : e = c := Fin.ext (hed.2.symm.trans hcd.2)
      subst hec
      exact ih hae

/-- Every strict descendant `v` of `u` descends from a unique direct child `w` of `u`. -/
theorem exists_child_isAnc_of_isAnc_ne {u v : Fin n} (h : IsAnc T.par u v) (hne : u ≠ v) :
    ∃ w : Fin n, w.val ≠ 0 ∧ T.par w = u.val ∧ IsAnc T.par w v := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, huw, hwv⟩
  · exact absurd rfl hne
  · exact ⟨w, huw.1, huw.2, hwv⟩

/-- Low-link is monotone along `IsAnc`. -/
theorem low_le_of_isAnc {u v : Fin n} (h : IsAnc T.par u v) : T.low u ≤ T.low v := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih => exact ih.trans (T.low_le_child b c hbc.1 hbc.2)

/-- Lifting an ancestor chain `u → ... → v` to a walk in `U` whose support lies inside the
subtree of `u`. -/
theorem exists_walk_in_subtree {u v : Fin n} (h : IsAnc T.par u v) :
    ∃ p : U.Walk u v, ∀ z ∈ p.support, IsAnc T.par u z := by
  induction h with
  | refl =>
    exact ⟨.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact .refl _⟩
  | @tail b c h1 hbc ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : U.Adj b c := by
      have hpa := T.par_adj c hbc.1
      have hbeq : (⟨T.par c, T.par_lt c hbc.1⟩ : Fin n) = b := Fin.ext hbc.2
      rwa [hbeq] at hpa
    refine ⟨p.append (.cons hadj .nil), fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append] at hz
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hp z hz
    · exact IsAnc.trans h1 (IsAnc.single hbc.1 hbc.2)

/-- Every walk from a vertex inside `S` to a vertex outside `S` crosses an edge from `S` to `Sᶜ`. -/
private theorem exists_crossing_edge {S : Set (Fin n)} {a b : Fin n}
    (p : U.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : Fin n, x ∈ p.support ∧ y ∈ p.support ∧ x ∈ S ∧ y ∉ S ∧ U.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons a c b hac q ih =>
    by_cases hc : c ∈ S
    · obtain ⟨x, y, hx, hy, hxS, hyS, hxy⟩ := ih hc hb
      exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxS, hyS, hxy⟩
    · exact ⟨a, c, SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ q.start_mem_support, ha, hc, hac⟩

/-- **Tarjan Root Soundness**: if root `0` has at least two DFS-tree children, then `0` is a
cut vertex of `U`. -/
theorem isCutVertex_zero_of_two_children (h2 : 2 ≤ T.rootChildren) :
    U.IsCutVertex ⟨0, by have := T.two_le; omega⟩ := by
  let r : Fin n := ⟨0, by have := T.two_le; omega⟩
  have h1lt : 1 < (Finset.univ.filter fun w : Fin n => w.val ≠ 0 ∧ T.par w = 0).card := by
    rw [← T.rootChildren_eq]; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter] at hw₁ hw₂
  obtain ⟨_, hw₁_ne, hw₁_par⟩ := hw₁
  obtain ⟨_, hw₂_ne, hw₂_par⟩ := hw₂
  have hw₁_r : w₁ ≠ r := fun h => hw₁_ne (by simp [r, h])
  have hw₂_r : w₂ ≠ r := fun h => hw₂_ne (by simp [r, h])
  have hnot_anc : ¬IsAnc T.par w₁ w₂ := by
    intro h
    obtain ⟨c, hc_ne, hc_par, _⟩ := T.exists_child_isAnc_of_isAnc_ne h hne
    have hlt1 : T.disc r < T.disc w₁ := by
      have := T.disc_par_lt w₁ hw₁_ne
      simpa [r, hw₁_par] using this
    have hlt2 : T.disc w₁ < T.disc w₂ := T.disc_lt_of_isAnc_ne h hne
    rcases Relation.ReflTransGen.cases_tail h with heq | ⟨p, hp1, hp2⟩
    · exact hne heq.symm
    · have hpr : p = r := Fin.ext (hp2.2.symm.trans hw₂_par)
      subst hpr
      have := T.disc_le_of_isAnc hp1
      omega
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨w₁, w₂, hw₁_r, hw₂_r, ?_, fun p => ?_⟩
  · obtain ⟨p1, _⟩ := T.exists_walk_in_subtree (T.isAnc_zero w₁)
    obtain ⟨p2, _⟩ := T.exists_walk_in_subtree (T.isAnc_zero w₂)
    exact ⟨p1.reverse.append p2⟩
  · by_contra hr_not
    obtain ⟨x, y, hx_sup, hy_sup, hx_anc, hy_nanc, hxy⟩ :=
      exists_crossing_edge (S := {z | IsAnc T.par w₁ z}) p (.refl _) hnot_anc
    have hy_ne_r : y ≠ r := fun h => hr_not (by simpa only [r, ← h] using hy_sup)
    rcases T.no_cross x y hxy with hxy_anc | hyx_anc
    · exact hy_nanc (hx_anc.trans hxy_anc)
    · rcases T.isAnc_total_of_common_desc hx_anc hyx_anc with hw₁y | hyw₁
      · exact hy_nanc hw₁y
      · rcases Relation.ReflTransGen.cases_tail hyw₁ with rfl | ⟨q, hyq, hqw₁⟩
        · exact hy_nanc (.refl _)
        · have hqr : q = r := Fin.ext (hqw₁.2.symm.trans hw₁_par)
          subst hqr
          have h0 : T.disc y ≤ T.disc r := T.disc_le_of_isAnc hyq
          have h1 : T.disc r ≤ T.disc y := T.disc_le_of_isAnc (T.isAnc_zero y)
          exact hy_ne_r (T.disc_inj (le_antisymm h0 h1))

/-- **Tarjan Non-Root Soundness**: if a non-root vertex `u` has a DFS-tree child `w` with
`disc u ≤ low w`, then `u` is a cut vertex of `U`. -/
theorem isCutVertex_of_low_ge_disc {u w : Fin n} (hu : u.val ≠ 0)
    (hw : w.val ≠ 0) (hpar : T.par w = u.val) (hlow : T.disc u ≤ T.low w) :
    U.IsCutVertex u := by
  let r : Fin n := ⟨0, by have := T.two_le; omega⟩
  have hu_r : u ≠ r := fun h => hu (by simp [r, h])
  have hdu_lt_dw : T.disc u < T.disc w := by
    have := T.disc_par_lt w hw
    have heq : (⟨T.par w, T.par_lt w hw⟩ : Fin n) = u := Fin.ext hpar
    rwa [heq] at this
  have hw_u : w ≠ u := fun h => by rw [h] at hdu_lt_dw; omega
  have hr_u : r ≠ u := hu_r.symm
  have hr_nanc : ¬IsAnc T.par w r := by
    intro h
    have h1 := T.disc_le_of_isAnc h
    have h2 : T.disc r ≤ T.disc u := T.disc_le_of_isAnc (T.isAnc_zero u)
    omega
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨w, r, hw_u, hr_u, ?_, fun p => ?_⟩
  · obtain ⟨pw, _⟩ := T.exists_walk_in_subtree (T.isAnc_zero w)
    exact ⟨pw.reverse⟩
  · by_contra hu_not
    obtain ⟨x, y, hx_sup, hy_sup, hx_anc, hy_nanc, hxy⟩ :=
      exists_crossing_edge (S := {z | IsAnc T.par w z}) p (.refl _) hr_nanc
    have hy_ne_u : y ≠ u := fun h => hu_not (h ▸ hy_sup)
    rcases T.no_cross x y hxy with hxy_anc | hyx_anc
    · exact hy_nanc (hx_anc.trans hxy_anc)
    · rcases T.isAnc_total_of_common_desc hx_anc hyx_anc with hwy | hyw
      · exact hy_nanc hwy
      · have hyu : IsAnc T.par y u := by
          rcases Relation.ReflTransGen.cases_tail hyw with rfl | ⟨q, hyq, hqw⟩
          · exact absurd (.refl _) hy_nanc
          · have hqu : q = u := Fin.ext (hqw.2.symm.trans hpar)
            exact hqu ▸ hyq
        have hdy_lt_du : T.disc y < T.disc u := T.disc_lt_of_isAnc_ne hyu hy_ne_u
        have hy_ne_par_x : y.val ≠ T.par x := by
          intro hEq
          by_cases hxw : x = w
          · subst hxw
            have : y = u := Fin.ext (hEq.trans hpar)
            exact hy_ne_u this
          · rcases Relation.ReflTransGen.cases_tail hx_anc with rfl | ⟨q, hwq, hqx⟩
            · exact hxw rfl
            · have hyq : y = q := Fin.ext (hEq.trans hqx.2)
              subst hyq
              have := T.disc_le_of_isAnc hwq
              omega
        have hlow_le : T.low w ≤ T.disc y :=
          (T.low_le_of_isAnc hx_anc).trans (T.low_le_back x y hxy hy_ne_par_x)
        omega

/-- Every connected graph with a `TarjanTree` is connected. -/
theorem connected (T : TarjanTree U) : U.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by have := T.two_le; omega⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨pa, _⟩ := T.exists_walk_in_subtree (T.isAnc_zero a)
  obtain ⟨pb, _⟩ := T.exists_walk_in_subtree (T.isAnc_zero b)
  exact ⟨pa.reverse.append pb⟩

/-- Helper: if `¬IsAnc T.par c v`, then there is a walk from `v` to `0` avoiding `c`. -/
private theorem exists_walk_to_zero_avoiding_of_not_isAnc {c v : Fin n}
    (hnot : ¬IsAnc T.par c v) :
    ∃ p : U.Walk v ⟨0, by have := T.two_le; omega⟩, c ∉ p.support := by
  suffices ∀ d (x : Fin n), T.disc x ≤ d → ¬IsAnc T.par c x →
      ∃ p : U.Walk x ⟨0, by have := T.two_le; omega⟩, c ∉ p.support from
    this (T.disc v) v le_rfl hnot
  intro d
  induction d with
  | zero =>
    intro x hx
    exact absurd hx (by have := T.disc_pos x; omega)
  | succ d ih =>
    intro x hx hncx
    have hxc : x ≠ c := fun h => hncx (h ▸ .refl _)
    by_cases hx0 : x.val = 0
    · have hxeq : x = ⟨0, by have := T.two_le; omega⟩ := Fin.ext hx0
      rw [hxeq] at hxc ⊢
      exact ⟨.nil, by simp [hxc.symm]⟩
    · let q : Fin n := ⟨T.par x, T.par_lt x hx0⟩
      have hlt : T.disc q < T.disc x := T.disc_par_lt x hx0
      have hncq : ¬IsAnc T.par c q := fun h => hncx (h.trans (.single hx0 rfl))
      obtain ⟨p, hp⟩ := ih q (by omega) hncq
      refine ⟨.cons (T.par_adj x hx0).symm p, ?_⟩
      simp [SimpleGraph.Walk.support_cons, hxc.symm, hp]

/-- **Tarjan Completeness**: if root `0` has fewer than two children and every non-root vertex `u`
satisfies `low w < disc u` for every tree child `w` of `u`, then `U` is biconnected. -/
theorem isBiconnected_of_no_cut (hroot : T.rootChildren < 2)
    (hnonroot : ∀ u w : Fin n, u.val ≠ 0 → w.val ≠ 0 → T.par w = u.val → T.low w < T.disc u) :
    IsBiconnected U := by
  rw [isBiconnected_iff]
  refine ⟨T.connected, fun c hc => ?_⟩
  let r : Fin n := ⟨0, by have := T.two_le; omega⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
  obtain ⟨a, b, hac, hbc, _, hall⟩ := hc
  by_cases hc0 : c.val = 0
  · have hceq : c = r := Fin.ext hc0
    subst hceq
    have hcard_le : (Finset.univ.filter fun w : Fin n => w.val ≠ 0 ∧ T.par w = 0).card ≤ 1 := by
      rw [← T.rootChildren_eq]; omega
    obtain ⟨wa, hwa_ne, hwa_par, hwa_anc⟩ :=
      T.exists_child_isAnc_of_isAnc_ne (T.isAnc_zero a) hac.symm
    obtain ⟨wb, hwb_ne, hwb_par, hwb_anc⟩ :=
      T.exists_child_isAnc_of_isAnc_ne (T.isAnc_zero b) hbc.symm
    have hw_eq : wa = wb := by
      have hmem1 : wa ∈ Finset.univ.filter (fun w : Fin n => w.val ≠ 0 ∧ T.par w = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa_ne, hwa_par⟩
      have hmem2 : wb ∈ Finset.univ.filter (fun w : Fin n => w.val ≠ 0 ∧ T.par w = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb_ne, hwb_par⟩
      exact Finset.card_le_one.mp hcard_le wa hmem1 wb hmem2
    subst hw_eq
    obtain ⟨pa, hpa⟩ := T.exists_walk_in_subtree hwa_anc
    obtain ⟨pb, hpb⟩ := T.exists_walk_in_subtree hwb_anc
    have hmem := hall (pa.reverse.append pb)
    rw [SimpleGraph.Walk.support_append] at hmem
    simp only [SimpleGraph.Walk.support_reverse, List.mem_append, List.mem_reverse] at hmem
    have hanc_r : IsAnc T.par wa r := by
      rcases hmem with hr1 | hr2
      · exact hpa r hr1
      · exact hpb r (List.mem_of_mem_tail hr2)
    have h1 := T.disc_le_of_isAnc hanc_r
    have h2 := T.disc_par_lt wa hwa_ne
    have h3 : (⟨T.par wa, T.par_lt wa hwa_ne⟩ : Fin n) = r := Fin.ext hwa_par
    rw [h3] at h2
    omega
  · suffices hreach : ∀ v : Fin n, v ≠ c → ∃ p : U.Walk v r, c ∉ p.support by
      obtain ⟨pa, hpa⟩ := hreach a hac
      obtain ⟨pb, hpb⟩ := hreach b hbc
      have hmem := hall (pa.append pb.reverse)
      rw [SimpleGraph.Walk.support_append] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact hpa h1
      · have h3 := List.mem_of_mem_tail h2
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h3
        exact hpb h3
    intro v hvc
    by_cases hanc : IsAnc T.par c v
    · obtain ⟨w, hw_ne, hw_par, hw_anc⟩ := T.exists_child_isAnc_of_isAnc_ne hanc hvc.symm
      have hlow_lt : T.low w < T.disc c := hnonroot c w hc0 hw_ne hw_par
      have hdc_lt_dw : T.disc c < T.disc w := by
        have := T.disc_par_lt w hw_ne
        have heq : (⟨T.par w, T.par_lt w hw_ne⟩ : Fin n) = c := Fin.ext hw_par
        rwa [heq] at this
      have hlow_ne : T.low w ≠ T.disc w := by omega
      rcases T.low_witness w with heq | ⟨x, y, hwx, hxy, _, hdy⟩
      · exact absurd heq hlow_ne
      · obtain ⟨p1, hp1⟩ := T.exists_walk_in_subtree hw_anc
        obtain ⟨p2, hp2⟩ := T.exists_walk_in_subtree hwx
        have hncy : ¬IsAnc T.par c y := by
          intro hcy
          have := T.disc_le_of_isAnc hcy
          omega
        obtain ⟨p3, hp3⟩ := T.exists_walk_to_zero_avoiding_of_not_isAnc hncy
        have hnot_in_w : ∀ z, IsAnc T.par w z → z ≠ c := by
          intro z hzw hzc
          subst hzc
          have := T.disc_le_of_isAnc hzw
          omega
        refine ⟨p1.reverse.append (p2.append (.cons hxy p3)), ?_⟩
        intro hmem
        rw [SimpleGraph.Walk.support_append] at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          exact hnot_in_w c (hp1 c h1) rfl
        · have h2' := List.mem_of_mem_tail h2
          rw [SimpleGraph.Walk.support_append] at h2'
          rcases List.mem_append.mp h2' with h2a | h2b
          · exact hnot_in_w c (hp2 c h2a) rfl
          · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at h2b
            exact hp3 h2b
    · exact T.exists_walk_to_zero_avoiding_of_not_isAnc hanc

end TarjanTree

end Tarjan

/-! ### 4. Cut-Vertex Separation and Crossing Arcs -/

section CutSeparation

/-- If two vertices `u ≠ c` and `w ≠ c` are separated by removing cut vertex `c` from `U`
(i.e. not reachable from each other in `U.induce ({c}ᶜ)`), then no block of `U` contains both
`u` and `w`. -/
theorem not_same_block_of_cut_separated {V : Type*} {U : SimpleGraph V} {c u w : V}
    (hu : u ≠ c) (hw : w ≠ c)
    (hsep : ¬(U.induce ({c}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    ∀ B : Set V, U.IsBlock B → ¬(u ∈ B ∧ w ∈ B) := by
  intro B hB ⟨huB, hwB⟩
  apply hsep
  have hbi : IsBiconnected (U.induce B) := isBiconnected_iff.mpr ⟨hB.connected, hB.not_isCutVertex⟩
  by_cases hcB : c ∈ B
  · obtain ⟨p⟩ := hbi.preconnected_induce_compl ⟨c, hcB⟩
      ⟨⟨u, huB⟩, fun h => hu (congrArg Subtype.val h)⟩
      ⟨⟨w, hwB⟩, fun h => hw (congrArg Subtype.val h)⟩
    let f : {x : B // x ≠ ⟨c, hcB⟩} → ({c}ᶜ : Set V) :=
      fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩
    have hf : ∀ x y, ((U.induce B).induce ({⟨c, hcB⟩}ᶜ : Set B)).Adj x y →
        (U.induce ({c}ᶜ : Set V)).Adj (f x) (f y) := fun _ _ h => h
    let hom : ((U.induce B).induce ({⟨c, hcB⟩}ᶜ : Set B)) →g U.induce ({c}ᶜ : Set V) :=
      ⟨f, @hf⟩
    exact ⟨p.map hom⟩
  · obtain ⟨p⟩ := hB.connected ⟨u, huB⟩ ⟨w, hwB⟩
    let f : B → ({c}ᶜ : Set V) := fun x => ⟨x.1, fun h => hcB (h ▸ x.2)⟩
    have hf : ∀ x y, (U.induce B).Adj x y → (U.induce ({c}ᶜ : Set V)).Adj (f x) (f y) :=
      fun _ _ h => h
    let hom : U.induce B →g U.induce ({c}ᶜ : Set V) := ⟨f, @hf⟩
    exact ⟨p.map hom⟩

/-- Given a connected subgraph `H ≤ G` of a strongly biconnected digraph `G` and a cut vertex `c`
of `underlyingGraph H`, let `comp` indicate reachability from an anchor `r ≠ c` in
`(underlyingGraph H).induce ({c}ᶜ)`. Then `G` contains a directed arc `(u, w)` with `u ≠ c`,
`w ≠ c`, and `comp u ≠ comp w`. -/
theorem exists_cross_arc_of_cutVertex {V : Type*} {G H : Digraph V} {c : V}
    (hG : IsStronglyBiconnected G) (hc : (underlyingGraph H).IsCutVertex c)
    {r : V} (hr : r ≠ c)
    (comp : V → ℕ)
    (hcomp : ∀ v (hv : v ≠ c),
      comp v = 1 ↔ ((underlyingGraph H).induce ({c}ᶜ : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩) :
    ∃ u w : V, G.Adj u w ∧ u ≠ w ∧ u ≠ c ∧ w ≠ c ∧ comp u ≠ comp w := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
  obtain ⟨a, b, hac, hbc, _, hall⟩ := hc
  have hnot_ab : ¬((underlyingGraph H).induce ({c}ᶜ : Set V)).Reachable ⟨a, hac⟩ ⟨b, hbc⟩ := by
    rintro ⟨p⟩
    let hom : (underlyingGraph H).induce ({c}ᶜ : Set V) →g underlyingGraph H :=
      ⟨Subtype.val, fun h => h⟩
    have hmem := hall (p.map hom)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    exact x.2 hx
  have hex_unreach : ∃ z : V, ∃ hz : z ≠ c,
      ¬((underlyingGraph H).induce ({c}ᶜ : Set V)).Reachable ⟨r, hr⟩ ⟨z, hz⟩ := by
    by_cases hra : ((underlyingGraph H).induce ({c}ᶜ : Set V)).Reachable ⟨r, hr⟩ ⟨a, hac⟩
    · exact ⟨b, hbc, fun hrb => hnot_ab (hra.symm.trans hrb)⟩
    · exact ⟨a, hac, hra⟩
  obtain ⟨z, hz, hrz⟩ := hex_unreach
  have hG_pre : ((underlyingGraph G).induce ({c}ᶜ : Set V)).Preconnected :=
    hG.isBiconnected_underlyingGraph.preconnected_induce_compl c
  obtain ⟨p⟩ := hG_pre ⟨r, hr⟩ ⟨z, hz⟩
  have hcross : ∀ {x y : ({c}ᶜ : Set V)} (q : ((underlyingGraph G).induce ({c}ᶜ : Set V)).Walk x y),
      comp x.1 = 1 → comp y.1 ≠ 1 →
      ∃ u w : ({c}ᶜ : Set V), (underlyingGraph G).Adj u.1 w.1 ∧ comp u.1 ≠ comp w.1 := by
    intro x y q
    induction q with
    | nil => intro h1 h2; exact absurd h1 h2
    | @cons x t y hxt q ih =>
      intro hx hy
      by_cases ht : comp t.1 = 1
      · exact ih ht hy
      · exact ⟨x, t, hxt, fun h => ht (h.symm.trans hx)⟩
  have hcr : comp r = 1 := (hcomp r hr).mpr (.refl _)
  have hcz : comp z ≠ 1 := fun h => hrz ((hcomp z hz).mp h)
  obtain ⟨u, w, huw, hne_comp⟩ := hcross p hcr hcz
  rw [underlyingGraph_adj] at huw
  rcases huw.2 with h1 | h2
  · exact ⟨u.1, w.1, h1, huw.1, u.2, w.2, hne_comp⟩
  · exact ⟨w.1, u.1, h2, huw.1.symm, w.2, u.2, hne_comp.symm⟩

/-- Every crossing arc `(u, w)` with `u ≠ c`, `w ≠ c`, `comp u ≠ comp w` joins vertices in
different blocks of `underlyingGraph H`. -/
theorem not_same_block_of_comp_ne {V : Type*} {U : SimpleGraph V} {c r u w : V}
    (hr : r ≠ c) (hu : u ≠ c) (hw : w ≠ c)
    (comp : V → ℕ)
    (hcomp : ∀ v (hv : v ≠ c),
      comp v = 1 ↔ (U.induce ({c}ᶜ : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩)
    (hcomp01 : ∀ v, comp v = 0 ∨ comp v = 1)
    (hne : comp u ≠ comp w) :
    ∀ B : Set V, U.IsBlock B → ¬(u ∈ B ∧ w ∈ B) := by
  refine not_same_block_of_cut_separated hu hw fun hreach => hne ?_
  rcases hcomp01 u with hu0 | hu1 <;> rcases hcomp01 w with hw0 | hw1
  · rw [hu0, hw0]
  · have hru : (U.induce ({c}ᶜ : Set V)).Reachable ⟨r, hr⟩ ⟨u, hu⟩ :=
      ((hcomp w hw).mp hw1).trans hreach.symm
    have := (hcomp u hu).mpr hru
    omega
  · have hrw : (U.induce ({c}ᶜ : Set V)).Reachable ⟨r, hr⟩ ⟨w, hw⟩ :=
      ((hcomp u hu).mp hu1).trans hreach
    have := (hcomp w hw).mpr hrw
    omega
  · rw [hu1, hw1]

end CutSeparation

end Papers.arxiv_2207_04321

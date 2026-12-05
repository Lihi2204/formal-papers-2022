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

public import CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence
public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2207_04321.Defs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1: Branching Initialization, Block Augmentation, and Approximation Ratios

This module formalizes Section 2's combinatorial algorithm and approximation guarantees
(Algorithm 1, Lemmas 2.2, 2.3, and 2.5, plus the branching fact at `main.tex:223` and the
formalization note on line 13 of Algorithm 1) from Raed Jaberi, *Minimum strongly biconnected
spanning directed subgraph problem* (`arXiv:2207.04321`).

## Main definitions

- `addArc`: insert a single directed arc `(u, w)` into a `Digraph V`.
- `IsAlgo1AugmentStep`: one iteration of lines 10–14 of Algorithm 1 (adding an arc `(u, w)` of
  `G \ H` whose endpoints do not belong to the same strongly biconnected component of `H`).
- `Algo1WhileTrace`: valid execution trace of lines 10–14 terminating at a biconnected underlying
  graph.
- `IsAlgo1Output`: any output produced by lines 1–14 of Algorithm 1 on `G`.

## Main results

- `exists_isOutArborescence_le`, `exists_isInArborescence_le`: spanning branchings in strongly
  connected digraphs.
- `branching_union_isStronglyConnected`, `branching_union_arcCount_le`,
  `exists_branching_union_not_isStronglyBiconnected`: union of out- and in-arborescences has at
  most `2 * (n - 1)` arcs and is strongly connected, but not necessarily strongly biconnected
  (`main.tex:223`).
- `not_exists_cross_scc_edge_of_isStronglyConnected`: formalization-note witness explaining why
  line 13 of Algorithm 1 (`main.tex:244-245`) must test strongly *biconnected* components rather
  than strongly *connected* components.
- `exists_cross_sbcc_edge`: existence of an augmenting cross-SBCC arc whenever `H` is strongly
  connected and not yet strongly biconnected.
- `algo1Output_isStronglyBiconnected`: Lemma 2.2 (`main.tex:251-256`).
- `algo1Output_arcCount_le`, `algo1Output_three_approx`: Lemma 2.3 (`\label{def:optsolution2esb}`,
  `main.tex:258-264`).
- `lemma2_5_augment_arcCount_le`, `lemma2_5_augment_approx_rat`: Lemma 2.5 (`main.tex:273-279`).
-/

public section

namespace Papers.arxiv_2207_04321

/-! ### 1. Spanning Out- and In-Arborescences (Lines 1–9 of Algorithm 1) -/

section BranchingGeneral

variable {V : Type*}

/-- Helper: directed reachability in at most `k` steps. -/
private def ReachIn (G : Digraph V) (r : V) : ℕ → V → Prop
  | 0, v => v = r
  | k + 1, v => ∃ u, ReachIn G r k u ∧ G.Adj u v

private theorem exists_reachIn_of_reflTransGen {G : Digraph V} {r v : V}
    (h : Relation.ReflTransGen G.Adj r v) : ∃ k : ℕ, ReachIn G r k v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, b, hk, hbc⟩

/-- Every strongly connected digraph admits a spanning out-arborescence rooted at any vertex `r`
(lines 3 and 7 of Algorithm 1, `main.tex:235-239`). -/
theorem exists_isOutArborescence_le {G : Digraph V} (hG : IsStronglyConnected G) (r : V) :
    ∃ T : Digraph V, T ≤ G ∧ T.IsOutArborescence r := by
  classical
  have hreach : ∀ v : V, ∃ k : ℕ, ReachIn G r k v :=
    fun v => exists_reachIn_of_reflTransGen (hG.reachable r v)
  let dist : V → ℕ := fun v => Nat.find (hreach v)
  have hdist_spec : ∀ v : V, ReachIn G r (dist v) v := fun v => Nat.find_spec (hreach v)
  have hdist_le : ∀ v k, ReachIn G r k v → dist v ≤ k := fun v _ hk => Nat.find_min' (hreach v) hk
  have hdist_zero : ∀ v, dist v = 0 ↔ v = r := by
    intro v
    constructor
    · intro h0
      have hr0 := hdist_spec v
      rw [h0] at hr0
      exact hr0
    · intro hEq
      subst hEq
      exact Nat.eq_zero_of_le_zero (hdist_le v 0 rfl)
  have hpred : ∀ v : V, v ≠ r → ∃ u : V, G.Adj u v ∧ dist u < dist v := by
    intro v hvr
    have hpos : 0 < dist v := Nat.pos_of_ne_zero (mt (hdist_zero v).mp hvr)
    cases hd : dist v with
    | zero => omega
    | succ d =>
      have hspec := hdist_spec v
      rw [hd] at hspec
      obtain ⟨u, hu, huv⟩ := hspec
      exact ⟨u, huv, by have := hdist_le u d hu; omega⟩
  let p : V → V := fun v => if h : v = r then r else (hpred v h).choose
  refine ⟨Digraph.outParentDigraph r p, ?_, ?_⟩
  · intro u v huv
    rw [Digraph.outParentDigraph_adj] at huv
    rcases huv with ⟨hvr, rfl⟩
    dsimp only [p]
    split_ifs with h
    · exact (hvr h).elim
    · exact (hpred v hvr).choose_spec.1
  · rw [Digraph.isOutArborescence_outParentDigraph_iff]
    intro v
    suffices ∀ d : ℕ, ∀ w : V, dist w ≤ d → ∃ n : ℕ, p^[n] w = r from
      this (dist v) v le_rfl
    intro d
    induction d with
    | zero =>
      intro w hw
      exact ⟨0, (hdist_zero w).mp (Nat.eq_zero_of_le_zero hw)⟩
    | succ d ih =>
      intro w hw
      by_cases hwr : w = r
      · exact ⟨0, hwr⟩
      · have hlt : dist (p w) < dist w := by
          dsimp only [p]
          split_ifs
          exact (hpred w hwr).choose_spec.2
        obtain ⟨n, hn⟩ := ih (p w) (by omega)
        exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

/-- Reversing a strongly connected digraph preserves strong connectivity. -/
theorem IsStronglyConnected.reverse {G : Digraph V} (hG : IsStronglyConnected G) :
    IsStronglyConnected G.reverse := by
  rw [isStronglyConnected_iff]
  intro u v
  induction hG.reachable v u with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.head (Digraph.reverse_adj.mpr hbc) ih

/-- Every strongly connected digraph admits a spanning in-arborescence rooted at any vertex `r`. -/
theorem exists_isInArborescence_le {G : Digraph V} (hG : IsStronglyConnected G) (r : V) :
    ∃ T : Digraph V, T ≤ G ∧ T.IsInArborescence r := by
  obtain ⟨T_r, hle, hT_r⟩ := exists_isOutArborescence_le hG.reverse r
  refine ⟨T_r.reverse, fun _ _ h => hle h, ?_⟩
  rw [Digraph.isOutArborescence_iff] at hT_r
  refine ⟨fun w => hT_r.1 w, fun v hv => hT_r.2.1 v hv, fun v => ?_⟩
  induction hT_r.2.2 v with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.head (Digraph.reverse_adj.mpr hbc) ih

/-- The union of an out-arborescence rooted at `v` in `G` and the reversal of an out-arborescence
rooted at `v` in `G.reverse` is strongly connected (lines 1–9 of Algorithm 1, `main.tex:255`). -/
theorem branching_union_isStronglyConnected {T Tv : Digraph V} {v : V}
    (hT : T.IsOutArborescence v) (hTv : Tv.IsOutArborescence v) :
    IsStronglyConnected (T ⊔ Tv.reverse) := by
  rw [Digraph.isOutArborescence_iff] at hT hTv
  rw [isStronglyConnected_iff]
  intro u w
  have hu : Relation.ReflTransGen (T ⊔ Tv.reverse).Adj u v := by
    induction hTv.2.2 u with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.head (Or.inr (Digraph.reverse_adj.mpr hbc)) ih
  have hw : Relation.ReflTransGen (T ⊔ Tv.reverse).Adj v w := by
    induction hT.2.2 w with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact ih.tail (Or.inl hbc)
  exact hu.trans hw

end BranchingGeneral

section BranchingCounts

variable {V : Type*} [Fintype V]

/-- Reversing a finite digraph preserves `arcCount`. -/
theorem arcCount_reverse (G : Digraph V) : arcCount G.reverse = arcCount G := by
  classical
  simp only [arcCount_eq_card_filter]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.reverse_adj] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.reverse_adj]
    exact hp

/-- A finite out-arborescence has at most `|V| - 1` arcs. -/
theorem arcCount_le_of_isOutArborescence {T : Digraph V} {r : V}
    (hT : T.IsOutArborescence r) : arcCount T ≤ Fintype.card V - 1 := by
  classical
  rw [arcCount_eq_card_filter]
  exact (Digraph.IsBranching.of_isOutArborescence hT).card_arcs_le

/-- A finite in-arborescence has at most `|V| - 1` arcs. -/
theorem arcCount_le_of_isInArborescence {T : Digraph V} {r : V}
    (hT : T.IsInArborescence r) : arcCount T ≤ Fintype.card V - 1 := by
  rw [← arcCount_reverse]
  exact arcCount_le_of_isOutArborescence (T := T.reverse) (r := r) (by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨fun u => hT.not_adj_root u, fun v hv => hT.existsUnique_adj v hv, fun v => ?_⟩
    have hreach := hT.reachable v
    clear hT
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.head (Digraph.reverse_adj.mpr hbc) ih)

/-- The union of an out-arborescence and an in-arborescence rooted at `v` has at most
`2 * (|V| - 1)` arcs (`main.tex:223`, `main.tex:263`). -/
theorem branching_union_arcCount_le {T Tv : Digraph V} {v : V}
    (hT : T.IsOutArborescence v) (hTv : Tv.IsOutArborescence v) :
    arcCount (T ⊔ Tv.reverse) ≤ 2 * (Fintype.card V - 1) := by
  have h1 := arcCount_le_of_isOutArborescence hT
  have h2 : arcCount Tv.reverse ≤ Fintype.card V - 1 := by
    rw [arcCount_reverse]
    exact arcCount_le_of_isOutArborescence hTv
  have hsup := arcCount_sup_le T Tv.reverse
  omega

end BranchingCounts

section BowtieCounterexample

/-- Concrete 5-vertex strongly biconnected digraph (two triangles sharing vertex `0`, plus chord
`1 → 3`) witnessing that the union of outgoing and incoming branchings rooted at `0` need not be
strongly biconnected (`main.tex:223`). -/
private def bowtieArcs : List (Fin 5 × Fin 5) :=
  [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0), (1, 3)]

private def bowtieOutTreeArcs : List (Fin 5 × Fin 5) :=
  [(0, 1), (1, 2), (0, 3), (3, 4)]

private def bowtieRevOutTreeArcs : List (Fin 5 × Fin 5) :=
  [(0, 2), (2, 1), (0, 4), (4, 3)]

/-- **Fact (`main.tex:223`)**: Even in a strongly biconnected digraph, the union of an outgoing
branching and an incoming branching rooted at a vertex `v` is not necessarily strongly
biconnected. -/
theorem exists_branching_union_not_isStronglyBiconnected :
    ∃ (G T Tv : Digraph (Fin 5)) (v : Fin 5),
      IsStronglyBiconnected G ∧ T ≤ G ∧ Tv ≤ G.reverse ∧
      T.IsOutArborescence v ∧ Tv.IsOutArborescence v ∧
      ¬IsStronglyBiconnected (T ⊔ Tv.reverse) := by
  let G : Digraph (Fin 5) := ⟨fun a b => (a, b) ∈ bowtieArcs⟩
  let T : Digraph (Fin 5) := ⟨fun a b => (a, b) ∈ bowtieOutTreeArcs⟩
  let Tv : Digraph (Fin 5) := ⟨fun a b => (a, b) ∈ bowtieRevOutTreeArcs⟩
  have hTle : T ≤ G := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hTvle : Tv ≤ G.reverse := by
    intro a b hab
    rw [Digraph.reverse_adj]
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hT_arb : T.IsOutArborescence 0 := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨fun u hu => by fin_cases u <;> revert hu <;> decide, ?_, ?_⟩
    · intro x hx
      fin_cases x
      · exact (hx rfl).elim
      · exact ⟨0, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
      · exact ⟨1, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
      · exact ⟨0, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
      · exact ⟨3, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
    · intro x
      fin_cases x
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (by decide)
      · exact Relation.ReflTransGen.head (b := (1 : Fin 5)) (by decide)
          (Relation.ReflTransGen.single (by decide))
      · exact Relation.ReflTransGen.single (by decide)
      · exact Relation.ReflTransGen.head (b := (3 : Fin 5)) (by decide)
          (Relation.ReflTransGen.single (by decide))
  have hTv_arb : Tv.IsOutArborescence 0 := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨fun u hu => by fin_cases u <;> revert hu <;> decide, ?_, ?_⟩
    · intro x hx
      fin_cases x
      · exact (hx rfl).elim
      · exact ⟨2, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
      · exact ⟨0, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
      · exact ⟨4, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
      · exact ⟨0, by decide, fun u hu => by fin_cases u <;> revert hu <;> decide⟩
    · intro x
      fin_cases x
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (b := (2 : Fin 5)) (by decide)
          (Relation.ReflTransGen.single (by decide))
      · exact Relation.ReflTransGen.single (by decide)
      · exact Relation.ReflTransGen.head (b := (4 : Fin 5)) (by decide)
          (Relation.ReflTransGen.single (by decide))
      · exact Relation.ReflTransGen.single (by decide)
  have hGsc : IsStronglyConnected G :=
    (branching_union_isStronglyConnected hT_arb hTv_arb).mono
      (sup_le hTle (fun _ _ h => hTvle h))
  have hGsb : IsStronglyBiconnected G := by
    rw [isStronglyBiconnected_iff, isBiconnected_iff]
    refine ⟨hGsc, hGsc.connected_underlyingGraph, fun c hc => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    have h02 : (underlyingGraph G).Adj 0 2 :=
      underlyingGraph_adj.mpr ⟨by decide, Or.inr (by decide)⟩
    have h21 : (underlyingGraph G).Adj 2 1 :=
      underlyingGraph_adj.mpr ⟨by decide, Or.inr (by decide)⟩
    have h13 : (underlyingGraph G).Adj 1 3 :=
      underlyingGraph_adj.mpr ⟨by decide, Or.inl (by decide)⟩
    have h34 : (underlyingGraph G).Adj 3 4 :=
      underlyingGraph_adj.mpr ⟨by decide, Or.inl (by decide)⟩
    have h40 : (underlyingGraph G).Adj 4 0 :=
      underlyingGraph_adj.mpr ⟨by decide, Or.inl (by decide)⟩
    have hbase : ∀ x : Fin 5, x ≠ c →
        ∃ p : (underlyingGraph G).Walk (if c = 0 then 2 else 0) x, c ∉ p.support := by
      intro x hxc
      fin_cases c
      · dsimp only
        fin_cases x
        · exact (hxc rfl).elim
        · exact ⟨.cons h21 .nil, by simp⟩
        · exact ⟨.nil, by simp⟩
        · exact ⟨.cons h21 (.cons h13 .nil), by simp⟩
        · exact ⟨.cons h21 (.cons h13 (.cons h34 .nil)), by simp⟩
      · dsimp only
        fin_cases x
        · exact ⟨.nil, by simp⟩
        · exact (hxc rfl).elim
        · exact ⟨.cons h02 .nil, by simp⟩
        · exact ⟨.cons h40.symm (.cons h34.symm .nil), by simp⟩
        · exact ⟨.cons h40.symm .nil, by simp⟩
      · dsimp only
        fin_cases x
        · exact ⟨.nil, by simp⟩
        · exact ⟨.cons h40.symm (.cons h34.symm (.cons h13.symm .nil)), by simp⟩
        · exact (hxc rfl).elim
        · exact ⟨.cons h40.symm (.cons h34.symm .nil), by simp⟩
        · exact ⟨.cons h40.symm .nil, by simp⟩
      · dsimp only
        fin_cases x
        · exact ⟨.nil, by simp⟩
        · exact ⟨.cons h02 (.cons h21 .nil), by simp⟩
        · exact ⟨.cons h02 .nil, by simp⟩
        · exact (hxc rfl).elim
        · exact ⟨.cons h40.symm .nil, by simp⟩
      · dsimp only
        fin_cases x
        · exact ⟨.nil, by simp⟩
        · exact ⟨.cons h02 (.cons h21 .nil), by simp⟩
        · exact ⟨.cons h02 .nil, by simp⟩
        · exact ⟨.cons h02 (.cons h21 (.cons h13 .nil)), by simp⟩
        · exact (hxc rfl).elim
    obtain ⟨pu, hpu⟩ := hbase u huc
    obtain ⟨pw, hpw⟩ := hbase w hwc
    have hmem := hall (pu.reverse.append pw)
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hmem
    exact hmem.elim hpu hpw
  have hnot : ¬IsStronglyBiconnected (T ⊔ Tv.reverse) := by
    intro hsb
    apply hsb.isBiconnected_underlyingGraph.not_isCutVertex 0
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨1, 3, by decide, by decide,
      hsb.isBiconnected_underlyingGraph.connected 1 3, ?_⟩
    intro p
    by_contra hno
    let side : Fin 5 → Bool := fun x => decide (x = 1 ∨ x = 2)
    have hstep : ∀ {a b : Fin 5}, (underlyingGraph (T ⊔ Tv.reverse)).Adj a b →
        a ≠ 0 → b ≠ 0 → side a = side b := by
      intro a b hab ha hb
      rw [underlyingGraph_adj] at hab
      simp only [Digraph.sup_adj, Digraph.reverse_adj] at hab
      fin_cases a <;> fin_cases b <;> revert hab ha hb <;> decide
    have hwalk : ∀ {a b : Fin 5} (q : (underlyingGraph (T ⊔ Tv.reverse)).Walk a b),
        (0 : Fin 5) ∉ q.support → side a = side b := by
      intro a b q
      induction q with
      | nil => intro _; rfl
      | @cons a c b hac q ih =>
        intro hq
        have ha0 : a ≠ 0 := fun h => hq (by simp [h])
        have hc0 : c ≠ 0 := fun h => hq (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
        exact (hstep hac ha0 hc0).trans (ih fun h => hq (List.mem_cons_of_mem _ h))
    have hEq := hwalk p hno
    revert hEq
    decide
  exact ⟨G, T, Tv, 0, hGsb, hTle, hTvle, hT_arb, hTv_arb, hnot⟩

end BowtieCounterexample

/-! ### 2. Formalization Note on Algorithm 1 Line 13 and Cross-SBCC Augmentation -/

section AddArcGeneral

variable {V : Type*}

/-- Insert a single directed arc `(u, w)` into a digraph `H`. -/
def addArc (H : Digraph V) (u w : V) : Digraph V where
  Adj a b := H.Adj a b ∨ (a = u ∧ b = w)

/-- Adjacency characterization of `addArc`. -/
theorem addArc_adj {H : Digraph V} {u w a b : V} :
    (addArc H u w).Adj a b ↔ H.Adj a b ∨ (a = u ∧ b = w) :=
  Iff.rfl

/-- `H` is a subgraph of `addArc H u w`. -/
theorem le_addArc (H : Digraph V) (u w : V) : H ≤ addArc H u w :=
  fun _ _ h => Or.inl h

/-- `addArc H u w ≤ G` whenever `H ≤ G` and `G.Adj u w`. -/
theorem addArc_le_of_adj {H G : Digraph V} {u w : V} (hle : H ≤ G) (huw : G.Adj u w) :
    addArc H u w ≤ G := by
  rintro a b (hab | ⟨rfl, rfl⟩)
  · exact hle hab
  · exact huw

/-- Adding arc `(u, w)` (`u ≠ w`) adds the undirected edge `{u, w}` to the underlying graph. -/
theorem underlyingGraph_addArc {H : Digraph V} {u w : V} (hne : u ≠ w) :
    underlyingGraph (addArc H u w) = underlyingGraph H ⊔ SimpleGraph.fromEdgeSet {s(u, w)} := by
  ext a b
  simp only [underlyingGraph_adj, addArc_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, (h1 | ⟨rfl, rfl⟩) | (h2 | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨hab, Or.inl h1⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inl ⟨hab, Or.inr h2⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab⟩
  · rintro (⟨hab, h1 | h2⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hab⟩)
    · exact ⟨hab, Or.inl (Or.inl h1)⟩
    · exact ⟨hab, Or.inr (Or.inl h2)⟩
    · exact ⟨hne, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Formalization Note witness (`main.tex:244-245`)**: In Algorithm 1, lines 1–9 produce a
strongly connected subgraph `H = G_v`, so every pair of vertices already belongs to the same
strongly connected component of `H`. Thus no arc `(u, w)` can have `u` and `w` in distinct
strongly *connected* components; line 13 requires strongly *biconnected* components (matching
line 11). -/
theorem not_exists_cross_scc_edge_of_isStronglyConnected {H : Digraph V}
    (hH : IsStronglyConnected H) :
    ¬∃ u w : V, ¬(Relation.ReflTransGen H.Adj u w ∧ Relation.ReflTransGen H.Adj w u) := by
  rintro ⟨u, w, hnot⟩
  exact hnot ⟨hH.reachable u w, hH.reachable w u⟩

/-- Helper: project an induced walk back to the ambient graph preserving its support. -/
private def walkOfInduce {U : SimpleGraph V} {S : Set V} :
    ∀ {a b : S} (p : (U.induce S).Walk a b),
      { q : U.Walk a.1 b.1 // q.support = List.map Subtype.val p.support }
  | _, _, .nil => ⟨.nil, rfl⟩
  | _, _, .cons h p =>
    let ⟨q, hq⟩ := walkOfInduce p
    ⟨.cons h q, by
      change _ :: q.support = _ :: List.map Subtype.val p.support
      rw [hq]⟩

/-- Whenever `G` is strongly biconnected and `H ≤ G` is strongly connected but not yet strongly
biconnected, there exists an arc `(u, w)` of `G \ H` whose endpoints do not belong to any common
strongly biconnected component of `H`. -/
theorem exists_cross_sbcc_edge {G H : Digraph V}
    (hG : IsStronglyBiconnected G) (hHsc : IsStronglyConnected H)
    (hnot : ¬IsBiconnected (underlyingGraph H)) :
    ∃ u w : V, G.Adj u w ∧ ¬H.Adj u w ∧
      ∀ C : Set V, IsStronglyBiconnectedComponent H C → ¬(u ∈ C ∧ w ∈ C) := by
  have : Nonempty V := hG.isBiconnected_underlyingGraph.connected.nonempty
  have hHconn : (underlyingGraph H).Connected := hHsc.connected_underlyingGraph
  have hex_cut : ∃ c : V, (underlyingGraph H).IsCutVertex c := by
    by_contra hall
    push Not at hall
    exact hnot (isBiconnected_iff.mpr ⟨hHconn, hall⟩)
  obtain ⟨c, hc⟩ := hex_cut
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
  obtain ⟨x₀, y₀, hx₀c, hy₀c, -, hall_cut⟩ := hc
  let U := underlyingGraph H
  let Uc := U.induce ({c}ᶜ : Set V)
  let A : Set V := {z : V | ∃ hzc : z ≠ c, Uc.Reachable ⟨x₀, hx₀c⟩ ⟨z, hzc⟩}
  have hx₀A : x₀ ∈ A := ⟨hx₀c, SimpleGraph.Reachable.refl _⟩
  have hy₀nA : y₀ ∉ A := by
    rintro ⟨hzc, hreach⟩
    obtain ⟨p⟩ := hreach
    obtain ⟨q, hq⟩ := walkOfInduce p
    have hc_mem := hall_cut q
    rw [hq, List.mem_map] at hc_mem
    obtain ⟨z, -, hzc⟩ := hc_mem
    exact z.2 hzc
  have hGc := hG.isBiconnected_underlyingGraph.preconnected_induce_compl c
  obtain ⟨pG⟩ := hGc ⟨x₀, hx₀c⟩ ⟨y₀, hy₀c⟩
  have hcross : ∀ {a b : ↑({c}ᶜ : Set V)}
      (q : ((underlyingGraph G).induce ({c}ᶜ : Set V)).Walk a b),
      a.1 ∈ A → b.1 ∉ A →
      ∃ x y : ↑({c}ᶜ : Set V), (underlyingGraph G).Adj x.1 y.1 ∧ x.1 ∈ A ∧ y.1 ∉ A := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons a z b haz q ih =>
      intro ha hb
      by_cases hz : z.1 ∈ A
      · exact ih hz hb
      · exact ⟨a, z, haz, ha, hz⟩
  obtain ⟨a, b, habG, haA, hbnA⟩ := hcross pG hx₀A hy₀nA
  have hnoU : ¬U.Adj a.1 b.1 := by
    intro habU
    obtain ⟨hac, hreach⟩ := haA
    have hbc : b.1 ≠ c := b.2
    have hstep : Uc.Adj ⟨a.1, hac⟩ ⟨b.1, hbc⟩ := habU
    exact hbnA ⟨hbc, hreach.trans hstep.reachable⟩
  have hnoBlock : ∀ B : Set V, U.IsBlock B → ¬(a.1 ∈ B ∧ b.1 ∈ B) := by
    intro B hB ⟨haB, hbB⟩
    have ha_ne_c : a.1 ≠ c := a.2
    have hb_ne_c : b.1 ≠ c := b.2
    obtain ⟨pB, hpB⟩ : ∃ q : U.Walk a.1 b.1, c ∉ q.support := by
      by_cases hcB : c ∈ B
      · obtain ⟨q, hq⟩ :=
          (hB.connected ⟨a.1, haB⟩ ⟨b.1, hbB⟩).exists_walk_notMem_support_of_not_isCutVertex
            (hB.not_isCutVertex ⟨c, hcB⟩)
            (fun h => ha_ne_c (congrArg Subtype.val h))
            (fun h => hb_ne_c (congrArg Subtype.val h))
        obtain ⟨q', hq'⟩ := walkOfInduce q
        refine ⟨q', ?_⟩
        rw [hq', List.mem_map]
        rintro ⟨z, hz, hzc⟩
        have hzEq : z = ⟨c, hcB⟩ := Subtype.ext hzc
        exact hq (hzEq ▸ hz)
      · obtain ⟨q⟩ := hB.connected ⟨a.1, haB⟩ ⟨b.1, hbB⟩
        obtain ⟨q', hq'⟩ := walkOfInduce q
        refine ⟨q', ?_⟩
        rw [hq', List.mem_map]
        rintro ⟨z, -, rfl⟩
        exact hcB z.2
    have hreach_ab : Uc.Reachable ⟨a.1, ha_ne_c⟩ ⟨b.1, hb_ne_c⟩ := by
      have : ∀ {x y : V} (q : U.Walk x y), c ∉ q.support →
          ∀ (hx : x ≠ c) (hy : y ≠ c), Uc.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro _ hx _; exact SimpleGraph.Reachable.refl _
        | @cons x z y hxz q ih =>
          intro hq hx hy
          have hzc : z ≠ c := fun h => hq (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
          have hstep : Uc.Adj ⟨x, hx⟩ ⟨z, hzc⟩ := hxz
          exact hstep.reachable.trans (ih (fun h => hq (List.mem_cons_of_mem _ h)) hzc hy)
      exact this pB hpB ha_ne_c hb_ne_c
    obtain ⟨hac, hreach_x0a⟩ := haA
    exact hbnA ⟨hb_ne_c, hreach_x0a.trans hreach_ab⟩
  rw [underlyingGraph_adj] at habG
  rcases habG.2 with h1 | h2
  · refine ⟨a.1, b.1, h1, fun hH1 => hnoU (underlyingGraph_adj.mpr ⟨habG.1, Or.inl hH1⟩),
      fun C hC => ?_⟩
    rw [isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hHsc] at hC
    exact hnoBlock C hC
  · refine ⟨b.1, a.1, h2, fun hH2 => hnoU (underlyingGraph_adj.mpr ⟨habG.1, Or.inr hH2⟩),
      fun C hC ⟨hbC, haC⟩ => ?_⟩
    rw [isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hHsc] at hC
    exact hnoBlock C hC ⟨haC, hbC⟩

/-- One step of the while loop (lines 10–14 of Algorithm 1, `main.tex:242-246`): when `H` is not
yet biconnected, add an arc `(u, w)` of `G \ H` whose endpoints lie in different strongly
biconnected components of `H`. -/
def IsAlgo1AugmentStep (G H H' : Digraph V) : Prop :=
  ¬IsBiconnected (underlyingGraph H) ∧
  ∃ u w : V, G.Adj u w ∧ ¬H.Adj u w ∧
    (∀ C : Set V, IsStronglyBiconnectedComponent H C → ¬(u ∈ C ∧ w ∈ C)) ∧
    H' = addArc H u w

/-- A valid execution trace of the while loop (lines 10–14 of Algorithm 1) taking `k` steps from
`H₀` to a subgraph `H_end` whose underlying graph is biconnected. -/
inductive Algo1WhileTrace (G : Digraph V) : Digraph V → Digraph V → ℕ → Prop
  | done {H : Digraph V} (hbic : IsBiconnected (underlyingGraph H)) :
      Algo1WhileTrace G H H 0
  | step {H H' H_end : Digraph V} {k : ℕ}
      (hstep : IsAlgo1AugmentStep G H H')
      (hrest : Algo1WhileTrace G H' H_end k) :
      Algo1WhileTrace G H H_end (k + 1)

/-- Soundness of any valid while-loop trace (independent of finiteness): the terminal subgraph
is a strongly biconnected spanning subgraph of `G`. -/
theorem Algo1WhileTrace.isStronglyBiconnected {G H₀ H_end : Digraph V} {k : ℕ}
    (htrace : Algo1WhileTrace G H₀ H_end k)
    (hle₀ : H₀ ≤ G) (hH₀ : IsStronglyConnected H₀) :
    H_end ≤ G ∧ IsStronglyBiconnected H_end := by
  induction htrace with
  | done hbic =>
    exact ⟨hle₀, isStronglyBiconnected_iff.mpr ⟨hH₀, hbic⟩⟩
  | @step H H' H_end k hstep _ ih =>
    rcases hstep with ⟨-, u, w, huwG, -, -, rfl⟩
    exact ih (addArc_le_of_adj hle₀ huwG) (hH₀.mono (le_addArc H u w))

/-- A spanning subgraph `H_out` is a valid output of Algorithm 1
(`\label{algo:approximationalgorithmforsbss}`, `main.tex:227-250`) on input `G` if there exist a
root `v : V`, an out-arborescence `T ≤ G` rooted at `v`, an out-arborescence `Tv ≤ G.reverse`
rooted at `v`, and a terminating while-loop trace from `T ⊔ Tv.reverse` to `H_out`. -/
def IsAlgo1Output (G H_out : Digraph V) : Prop :=
  ∃ (v : V) (T Tv : Digraph V) (k : ℕ),
    T ≤ G ∧ Tv ≤ G.reverse ∧
    T.IsOutArborescence v ∧ Tv.IsOutArborescence v ∧
    Algo1WhileTrace G (T ⊔ Tv.reverse) H_out k

/-- **Lemma 2.2 (`main.tex:251-256`)**: Every output of Algorithm 1 on a strongly biconnected
digraph `G` is a strongly biconnected spanning subgraph of `G`. -/
theorem algo1Output_isStronglyBiconnected {G H_out : Digraph V}
    (hout : IsAlgo1Output G H_out) : H_out ≤ G ∧ IsStronglyBiconnected H_out := by
  obtain ⟨_, T, Tv, _, hTle, hTvle, hT, hTv, htrace⟩ := hout
  have hle : T ⊔ Tv.reverse ≤ G := sup_le hTle fun _ _ h => hTvle h
  have hsc : IsStronglyConnected (T ⊔ Tv.reverse) := branching_union_isStronglyConnected hT hTv
  exact htrace.isStronglyBiconnected hle hsc

end AddArcGeneral

section AugmentationFinite

variable {V : Type*} [Finite V]

/-- Existence of a terminating execution of the while loop (lines 10–14) from any strongly
connected spanning subgraph `H₀ ≤ G` of a strongly biconnected finite digraph `G`. -/
theorem exists_algo1WhileTrace {G H₀ : Digraph V}
    (hG : IsStronglyBiconnected G) (hle₀ : H₀ ≤ G) (hH₀ : IsStronglyConnected H₀) :
    ∃ (H_end : Digraph V) (k : ℕ), Algo1WhileTrace G H₀ H_end k := by
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ b : ℕ, ∀ H : Digraph V, H ≤ G → IsStronglyConnected H →
      blockCount (underlyingGraph H) ≤ b →
      ∃ (H_end : Digraph V) (k : ℕ), Algo1WhileTrace G H H_end k from
    this (blockCount (underlyingGraph H₀)) H₀ hle₀ hH₀ le_rfl
  intro b
  induction b with
  | zero =>
    intro H _ hHsc hb0
    have : Nonempty V := hG.isBiconnected_underlyingGraph.connected.nonempty
    have hbic : IsBiconnected (underlyingGraph H) :=
      (isBiconnected_iff_blockCount_le_one hHsc.connected_underlyingGraph).mpr (by omega)
    exact ⟨H, 0, .done hbic⟩
  | succ b ih =>
    intro H hle hHsc hb
    by_cases hbic : IsBiconnected (underlyingGraph H)
    · exact ⟨H, 0, .done hbic⟩
    · obtain ⟨u, w, huwG, hnotH, hcross⟩ := exists_cross_sbcc_edge hG hHsc hbic
      have hnot_blk : ∀ B : Set V, (underlyingGraph H).IsBlock B → ¬(u ∈ B ∧ w ∈ B) := fun B hB =>
        hcross B ((isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hHsc).mpr hB)
      have hne : u ≠ w := by
        intro hEq
        subst hEq
        obtain ⟨B, hB, huB⟩ := (underlyingGraph H).exists_isBlock_mem u
        exact hnot_blk B hB ⟨huB, huB⟩
      have : Nonempty V := hG.isBiconnected_underlyingGraph.connected.nonempty
      have hlt : blockCount (underlyingGraph (addArc H u w)) < blockCount (underlyingGraph H) := by
        rw [underlyingGraph_addArc hne]
        exact blockCount_addEdge_lt hHsc.connected_underlyingGraph hnot_blk
      obtain ⟨H_end, k, htrace⟩ := ih (addArc H u w) (addArc_le_of_adj hle huwG)
        (hHsc.mono (le_addArc H u w)) (by omega)
      exact ⟨H_end, k + 1, .step ⟨hbic, u, w, huwG, hnotH, hcross, rfl⟩ htrace⟩

/-- Algorithm 1 produces a valid output on every strongly biconnected finite digraph. -/
theorem exists_isAlgo1Output {G : Digraph V} (hG : IsStronglyBiconnected G) :
    ∃ H_out : Digraph V, IsAlgo1Output G H_out := by
  obtain ⟨v⟩ := hG.isBiconnected_underlyingGraph.connected.nonempty
  obtain ⟨T, hTle, hT⟩ := exists_isOutArborescence_le hG.isStronglyConnected v
  obtain ⟨Tv, hTvle, hTv⟩ := exists_isOutArborescence_le hG.isStronglyConnected.reverse v
  have hle : T ⊔ Tv.reverse ≤ G := sup_le hTle fun _ _ h => hTvle h
  have hsc : IsStronglyConnected (T ⊔ Tv.reverse) := branching_union_isStronglyConnected hT hTv
  obtain ⟨H_out, k, htrace⟩ := exists_algo1WhileTrace hG hle hsc
  exact ⟨H_out, v, T, Tv, k, hTle, hTvle, hT, hTv, htrace⟩

end AugmentationFinite

section AugmentationBounds

variable {V : Type*} [Fintype V]

/-- Inserting a single arc increases `arcCount` by at most `1`. -/
theorem arcCount_addArc_le (H : Digraph V) (u w : V) :
    arcCount (addArc H u w) ≤ arcCount H + 1 := by
  classical
  simp only [arcCount_eq_card_filter]
  have hsub : (Finset.univ.filter fun e : V × V => (addArc H u w).Adj e.1 e.2) ⊆
      insert (u, w) (Finset.univ.filter fun e : V × V => H.Adj e.1 e.2) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, addArc_adj] at he
    rcases he with h | ⟨h1, h2⟩
    · exact Finset.mem_insert_of_mem (by simp [h])
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Invariant of any valid while-loop trace starting from a strongly connected subgraph `H₀ ≤ G`:
it yields a strongly biconnected spanning subgraph `H_end ≤ G` with `k ≤ blockCount U(H₀) - 1`
added arcs (`k ≤ |V| - 1` in general). -/
theorem Algo1WhileTrace.spec {G H₀ H_end : Digraph V} {k : ℕ}
    (htrace : Algo1WhileTrace G H₀ H_end k)
    (hle₀ : H₀ ≤ G) (hH₀ : IsStronglyConnected H₀) :
    H_end ≤ G ∧ IsStronglyBiconnected H_end ∧
      arcCount H_end ≤ arcCount H₀ + k ∧
      k + blockCount (underlyingGraph H_end) ≤ blockCount (underlyingGraph H₀) := by
  induction htrace with
  | done hbic =>
    exact ⟨hle₀, isStronglyBiconnected_iff.mpr ⟨hH₀, hbic⟩, by omega, by omega⟩
  | @step H H' H_end k hstep _ ih =>
    rcases hstep with ⟨_, u, w, huwG, -, hcross, rfl⟩
    have hle' : addArc H u w ≤ G := addArc_le_of_adj hle₀ huwG
    have hsc' : IsStronglyConnected (addArc H u w) := hH₀.mono (le_addArc H u w)
    obtain ⟨hEnd_le, hEnd_sb, hEnd_arc, hEnd_blk⟩ := ih hle' hsc'
    have hnot_blk : ∀ B : Set V, (underlyingGraph H).IsBlock B → ¬(u ∈ B ∧ w ∈ B) := by
      intro B hB
      exact hcross B
        ((isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hH₀).mpr hB)
    have hne : u ≠ w := by
      intro hEq
      subst hEq
      obtain ⟨B, hB, huB⟩ := (underlyingGraph H).exists_isBlock_mem u
      exact hnot_blk B hB ⟨huB, huB⟩
    have hconnH : (underlyingGraph H).Connected := by
      have : Nonempty V := ⟨u⟩
      exact hH₀.connected_underlyingGraph
    have hlt_blk : blockCount (underlyingGraph (addArc H u w)) <
        blockCount (underlyingGraph H) := by
      rw [underlyingGraph_addArc hne]
      exact blockCount_addEdge_lt hconnH hnot_blk
    have harc_step := arcCount_addArc_le H u w
    exact ⟨hEnd_le, hEnd_sb, by omega, by omega⟩

/-- Every valid while-loop trace starting from a strongly connected subgraph `H₀ ≤ G` on a
nonempty vertex set takes at most `|V| - 1` iterations (at most `|V| - 2` when `2 ≤ |V|`). -/
theorem Algo1WhileTrace.steps_le_card_sub_one [Nonempty V] {G H₀ H_end : Digraph V} {k : ℕ}
    (htrace : Algo1WhileTrace G H₀ H_end k)
    (hle₀ : H₀ ≤ G) (hH₀ : IsStronglyConnected H₀) :
    k ≤ Fintype.card V - 1 := by
  obtain ⟨-, hEnd_sb, -, hblk⟩ := htrace.spec hle₀ hH₀
  by_cases h2 : 2 ≤ Fintype.card V
  · have hU₀ := blockCount_le_card_sub_one hH₀.connected_underlyingGraph h2
    have hUend := blockCount_le_card_sub_one hEnd_sb.isBiconnected_underlyingGraph.connected h2
    omega
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hbic₀ : IsBiconnected (underlyingGraph H₀) := by
      rw [isBiconnected_iff]
      refine ⟨hH₀.connected_underlyingGraph, fun v hv => ?_⟩
      rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv
      obtain ⟨u, _, huv, _, _, _⟩ := hv
      exact huv (Subsingleton.elim u v)
    cases htrace with
    | done _ => omega
    | step hstep _ => exact (hstep.1 hbic₀).elim

/-- **Lemma 2.3 (`\label{def:optsolution2esb}`, `main.tex:259-264`)**: The number of arcs in the
output of Algorithm 1 is at most `3 * (n - 1)`. -/
theorem algo1Output_arcCount_le {G H_out : Digraph V} (hout : IsAlgo1Output G H_out) :
    arcCount H_out ≤ 3 * (Fintype.card V - 1) := by
  obtain ⟨v, T, Tv, _, hTle, hTvle, hT, hTv, htrace⟩ := hout
  have : Nonempty V := ⟨v⟩
  have hle : T ⊔ Tv.reverse ≤ G := sup_le hTle fun _ _ h => hTvle h
  have hsc : IsStronglyConnected (T ⊔ Tv.reverse) := branching_union_isStronglyConnected hT hTv
  obtain ⟨-, -, harc, -⟩ := htrace.spec hle hsc
  have hinit := branching_union_arcCount_le hT hTv
  have hsteps := htrace.steps_le_card_sub_one hle hsc
  omega

/-- **Approximation factor of Algorithm 1 (`main.tex:258`)**: Algorithm 1 is a `3`-approximation
algorithm for the minimum strongly biconnected spanning directed subgraph problem. -/
theorem algo1Output_three_approx {G H_out : Digraph V}
    (hG : IsStronglyBiconnected G) (hout : IsAlgo1Output G H_out) :
    arcCount H_out ≤ 3 * optSBSS G := by
  have h3 := algo1Output_arcCount_le hout
  by_cases h2 : 2 ≤ Fintype.card V
  · have hge := card_le_optSBSS h2 hG
    omega
  · have : Nonempty V := hG.isBiconnected_underlyingGraph.connected.nonempty
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega

/-- **Lemma 2.5 (combinatorial arc bound, `main.tex:273-279`)**: Running the while loop of
Algorithm 1 (lines 10–14) on any strongly connected spanning subgraph `G₁ ≤ G` of a strongly
biconnected digraph `G` yields a strongly biconnected spanning subgraph `H` with at most
`arcCount G₁ + (n - 1)` arcs. -/
theorem lemma2_5_augment_arcCount_le {G G₁ : Digraph V}
    (hG : IsStronglyBiconnected G) (hle₁ : G₁ ≤ G) (hG₁ : IsStronglyConnected G₁) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧
      arcCount H ≤ arcCount G₁ + (Fintype.card V - 1) := by
  have : Nonempty V := hG.isBiconnected_underlyingGraph.connected.nonempty
  obtain ⟨H, _, htrace⟩ := exists_algo1WhileTrace hG hle₁ hG₁
  obtain ⟨hHle, hHsb, hHarc, -⟩ := htrace.spec hle₁ hG₁
  have hk := htrace.steps_le_card_sub_one hle₁ hG₁
  exact ⟨H, hHle, hHsb, by omega⟩

/-- **Lemma 2.5 (`main.tex:273-279`)**: If `G₁ ≤ G` is the output of a `t`-approximation for the
minimum strongly connected spanning subgraph problem on `G` (`0 ≤ t`), then the while loop of
Algorithm 1 obtains a strongly biconnected spanning subgraph of `G` with size at most
`(1 + t) * optSBSS G`. -/
theorem lemma2_5_augment_approx_rat {G G₁ : Digraph V} {t : ℚ}
    (ht : 0 ≤ t) (hG : IsStronglyBiconnected G) (hle₁ : G₁ ≤ G)
    (hG₁ : IsStronglyConnected G₁) (happrox : (arcCount G₁ : ℚ) ≤ t * (optSCSS G : ℚ)) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧
      (arcCount H : ℚ) ≤ (1 + t) * (optSBSS G : ℚ) := by
  obtain ⟨H, hHle, hHsb, hHarc⟩ := lemma2_5_augment_arcCount_le hG hle₁ hG₁
  refine ⟨H, hHle, hHsb, ?_⟩
  have hopt_le : (optSCSS G : ℚ) ≤ (optSBSS G : ℚ) := by
    exact_mod_cast optSCSS_le_optSBSS hG
  have hG₁_le : (arcCount G₁ : ℚ) ≤ t * (optSBSS G : ℚ) :=
    happrox.trans (mul_le_mul_of_nonneg_left hopt_le ht)
  have hsub_le : ((Fintype.card V - 1 : ℕ) : ℚ) ≤ (optSBSS G : ℚ) := by
    by_cases h2 : 2 ≤ Fintype.card V
    · have hge := card_le_optSBSS h2 hG
      have hsub : Fintype.card V - 1 ≤ optSBSS G := by omega
      exact_mod_cast hsub
    · have : Nonempty V := hG.isBiconnected_underlyingGraph.connected.nonempty
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      have h0 : Fintype.card V - 1 = 0 := by omega
      rw [h0]
      simp
  have hHarc_q : (arcCount H : ℚ) ≤ (arcCount G₁ : ℚ) + ((Fintype.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast hHarc
  linarith

/-- Non-vacuity witness for Algorithm 1 and Lemma 2.5 on a concrete 3-cycle digraph. -/
theorem algorithm1_nonvacuity :
    ∃ (G H : Digraph (Fin 3)),
      IsLoopless G ∧ IsStronglyBiconnected G ∧ IsAlgo1Output G H ∧
      arcCount H = 3 ∧ optSBSS G = 3 := by
  let G : Digraph (Fin 3) := ⟨fun a b => (a.val + 1) % 3 = b.val⟩
  have hloop : IsLoopless G := by
    rw [isLoopless_iff]
    intro v hv
    fin_cases v <;> revert hv <;> decide
  have hsc : IsStronglyConnected G := by
    rw [isStronglyConnected_iff]
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.head (b := (1 : Fin 3)) (by decide)
        (Relation.ReflTransGen.single (by decide))
    · exact Relation.ReflTransGen.head (b := (2 : Fin 3)) (by decide)
        (Relation.ReflTransGen.single (by decide))
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.head (b := (0 : Fin 3)) (by decide)
        (Relation.ReflTransGen.single (by decide))
    · exact Relation.ReflTransGen.refl
  have hbic : IsBiconnected (underlyingGraph G) := by
    rw [isBiconnected_iff]
    refine ⟨hsc.connected_underlyingGraph, fun c hc => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    by_cases huw : u = w
    · subst huw
      have hmem := hall .nil
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact huc hmem.symm
    · have hadj : (underlyingGraph G).Adj u w := by
        rw [underlyingGraph_adj]
        fin_cases c <;> fin_cases u <;> fin_cases w <;>
          first | exact (huc rfl).elim | exact (hwc rfl).elim | exact (huw rfl).elim | decide
      have hmem := hall (.cons hadj .nil)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact huc rfl
      · exact hwc rfl
  have hGsb : IsStronglyBiconnected G := isStronglyBiconnected_iff.mpr ⟨hsc, hbic⟩
  obtain ⟨H, hout⟩ := exists_isAlgo1Output hGsb
  obtain ⟨hHle, hHsb⟩ := algo1Output_isStronglyBiconnected hout
  have hGcard : arcCount G = 3 := by
    rw [arcCount_eq_card_filter]
    decide
  have hHge : 3 ≤ arcCount H := card_le_arcCount_of_isStronglyConnected (by decide)
    hHsb.isStronglyConnected
  have hHle_card : arcCount H ≤ 3 := (arcCount_mono hHle).trans hGcard.le
  have hopt_le : optSBSS G ≤ 3 := (optSBSS_le le_rfl hGsb).trans hGcard.le
  have hopt_ge : 3 ≤ optSBSS G := card_le_optSBSS (by decide) hGsb
  exact ⟨G, H, hloop, hGsb, hout, by omega, by omega⟩

end AugmentationBounds

end Papers.arxiv_2207_04321

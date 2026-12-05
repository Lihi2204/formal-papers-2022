module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.SocketTrees

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Hypergraph Branchwidth, Robertson–Seymour Clique Branchwidth, and Hyperclique Branchwidth

This module proves the branchwidth results used in Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Hypergraph branchwidth API**: `hypergraphBranchwidth_le_of_binTree`, `le_hypergraphBranchwidth`,
  `hypergraphBranchwidth_eq_zero_of_card_le_one`, and subhypergraph monotonicity
  `hypergraphBranchwidth_mono`.
* **Lemma 7.5**: For `v > k ≥ 3`, the complete `k`-uniform hypergraph on `v` vertices has
  branchwidth `v` (`branchwidth_complete_uniformHypergraph`).
* **Claim 2.1 (Robertson–Seymour)**: For `n ≥ 3`,
  `hypergraphBranchwidth (completeGraph (Fin n)).toUniformHypergraph = (2 * n + 2) / 3`
  (`branchwidth_completeGraph`), and for every finite simple graph `G`,
  `hypergraphBranchwidth G.toUniformHypergraph ≤ (2 * Fintype.card V + 2) / 3`
  (`branchwidth_simpleGraph_le`).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

namespace Papers.toc_v018a016

open Cslib.Circuits.Frontier.Carving
open scoped HyperTensorNetwork SocketedMap

/-! ### Helper lemmas for hypergraph branchwidth -/

/-- Upper bound on `hypergraphBranchwidth P` from any `BinTree` over `P`'s edges. -/
theorem hypergraphBranchwidth_le_of_binTree {k : ℕ} {V : Type*}
    (P : TauCeti.UniformHypergraph k V) {t : BinTree {e : Finset V // e ∈ P.edges}}
    (hp : IsTreePartition t Set.univ) {w : ℕ}
    (hw : ∀ S, t.IsSubtreeSet S → (hyperMiddleSet P S).ncard ≤ w) :
    hypergraphBranchwidth P ≤ w := by
  obtain ⟨n, T, hT⟩ := BinTree.exists_socketTree_of_treePartition t hp
  have hTw : hyperBranchDecompWidth P T ≤ w := by
    refine T.costWidth_le_iff.mpr fun u v huv => ?_
    rcases hT u v huv with hS | hSc
    · exact hw _ hS
    · rw [← hyperMiddleSet_compl]
      exact hw _ hSc
  rw [hypergraphBranchwidth_eq_sInf]
  exact le_trans (Nat.sInf_le ⟨n, T, rfl⟩) hTw

/-- Lower bound on `hypergraphBranchwidth P` when every branch decomposition has width at least `w`
(for nonempty `P.edges`). -/
theorem le_hypergraphBranchwidth {k : ℕ} {V : Type*}
    (P : TauCeti.UniformHypergraph k V) (hne : P.edges.Nonempty) {w : ℕ}
    (hw : ∀ (n : ℕ) (D : HypergraphBranchDecomp P (Fin n)), w ≤ hyperBranchDecompWidth P D) :
    w ≤ hypergraphBranchwidth P := by
  have : Nonempty {e : Finset V // e ∈ P.edges} := let ⟨e, he⟩ := hne; ⟨⟨e, he⟩⟩
  obtain ⟨n₀, ⟨D₀⟩⟩ := exists_socketTree_of_finite_nonempty {e : Finset V // e ∈ P.edges}
  rw [hypergraphBranchwidth_eq_sInf]
  exact le_csInf ⟨hyperBranchDecompWidth P D₀, n₀, D₀, rfl⟩ fun _ ⟨n, D, hEq⟩ => hEq ▸ hw n D

/-- A hypergraph with at most one edge has branchwidth `0`. -/
theorem hypergraphBranchwidth_eq_zero_of_card_le_one {k : ℕ} {V : Type*}
    (P : TauCeti.UniformHypergraph k V) (hcard : P.edges.card ≤ 1) :
    hypergraphBranchwidth P = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hemp : IsEmpty {e : Finset V // e ∈ P.edges} :=
      ⟨fun ⟨e, he⟩ => by rw [Finset.card_eq_zero.mp h0] at he; exact Finset.notMem_empty e he⟩
    have hset : {w : ℕ | ∃ (n : ℕ) (D : HypergraphBranchDecomp P (Fin n)),
        hyperBranchDecompWidth P D = w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro n D _
      have hne : Nonempty (Fin n) := D.isTree.connected.nonempty
      by_cases h1n : Fintype.card (Fin n) = 1
      · obtain ⟨v⟩ := hne
        have hdeg0 : (D.tree.neighborSet v).ncard = 0 := by
          have : D.tree.neighborSet v = ∅ := by
            ext u
            simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
            have hsub : Subsingleton (Fin n) :=
              Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1n)
            rw [Subsingleton.elim u v]
            exact D.tree.loopless.irrefl v
          rw [this, Set.ncard_empty]
        exact hemp.elim (D.leaf.symm ⟨v, by omega⟩)
      · have hge2 : 2 ≤ Fintype.card (Fin n) := by
          have hpos : 0 < Fintype.card (Fin n) := Fintype.card_pos
          omega
        classical
        have hsum : ∑ v : Fin n, D.tree.degree v = 2 * D.tree.edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges D.tree
        have htree : D.tree.edgeFinset.card + 1 = Fintype.card (Fin n) := by
          have hc := (SimpleGraph.isTree_iff_connected_and_card.mp D.isTree).2
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
          simpa [SimpleGraph.edgeFinset] using hc
        have hex : ∃ v : Fin n, D.tree.degree v ≤ 1 := by
          by_contra hall
          push Not at hall
          have h2 : 2 * Fintype.card (Fin n) ≤ ∑ v : Fin n, D.tree.degree v := by
            calc 2 * Fintype.card (Fin n) = ∑ _v : Fin n, 2 := by simp [mul_comm]
              _ ≤ ∑ v : Fin n, D.tree.degree v := Finset.sum_le_sum fun v _ => hall v
          omega
        rcases hex with ⟨v, hv⟩
        have hv' : (D.tree.neighborSet v).ncard ≤ 1 := by
          rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
          exact hv
        exact hemp.elim (D.leaf.symm ⟨v, hv'⟩)
    rw [hypergraphBranchwidth_eq_sInf, hset, Nat.sInf_empty]
  · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have hmem : e₀ ∈ P.edges := by rw [he₀]; simp
    have hpart : IsTreePartition (BinTree.leaf (⟨e₀, hmem⟩ : {e : Finset V // e ∈ P.edges}))
        Set.univ := by
      refine ⟨List.nodup_singleton _, ?_⟩
      ext ⟨e, he⟩
      simp only [BinTree.leafSet_leaf, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rw [he₀, Finset.mem_singleton] at he
      exact Subtype.ext he
    have hle := hypergraphBranchwidth_le_of_binTree P hpart (w := 0) fun S hS => by
      cases hS with
      | here _ =>
        have hSu : (BinTree.leaf (⟨e₀, hmem⟩ : {e : Finset V // e ∈ P.edges})).leafSet =
            Set.univ := by
          rw [BinTree.leafSet_leaf]
          ext ⟨e, he⟩
          simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
          rw [he₀, Finset.mem_singleton] at he
          exact Subtype.ext he
        rw [hSu, hyperMiddleSet_univ, Set.ncard_empty]
    omega

/-- Restrict a binary tree on edges of `P₂` to edges lying in a subhypergraph `P₁`. -/
private def restrictEdgeTree {k : ℕ} {V : Type*}
    {P₁ P₂ : TauCeti.UniformHypergraph k V} [DecidablePred (· ∈ P₁.edges)] :
    BinTree {e : Finset V // e ∈ P₂.edges} → Option (BinTree {e : Finset V // e ∈ P₁.edges})
  | .leaf e => if h : e.1 ∈ P₁.edges then some (.leaf ⟨e.1, h⟩) else none
  | .node l r => treeJoinOpt (restrictEdgeTree l) (restrictEdgeTree r)

/-- Monotonicity of hypergraph branchwidth under taking subhypergraphs (`P₁.edges ⊆ P₂.edges`). -/
theorem hypergraphBranchwidth_mono {k : ℕ} {V : Type*}
    {P₁ P₂ : TauCeti.UniformHypergraph k V} (hsub : P₁.edges ⊆ P₂.edges) :
    hypergraphBranchwidth P₁ ≤ hypergraphBranchwidth P₂ := by
  classical
  by_cases h1 : P₁.edges.card ≤ 1
  · rw [hypergraphBranchwidth_eq_zero_of_card_le_one P₁ h1]
    exact Nat.zero_le _
  · have hne₁ : P₁.edges.Nonempty := Finset.card_pos.mp (by omega)
    have hne₂ : P₂.edges.Nonempty := hne₁.mono hsub
    have : Nonempty {e : Finset V // e ∈ P₂.edges} := let ⟨e, he⟩ := hne₂; ⟨⟨e, he⟩⟩
    obtain ⟨n₀, ⟨D₀⟩⟩ := exists_socketTree_of_finite_nonempty {e : Finset V // e ∈ P₂.edges}
    obtain ⟨n, D₂, hD₂⟩ :=
      Nat.sInf_mem (s := {w : ℕ | ∃ (n : ℕ) (D : HypergraphBranchDecomp P₂ (Fin n)),
        hyperBranchDecompWidth P₂ D = w}) ⟨hyperBranchDecompWidth P₂ D₀, n₀, D₀, rfl⟩
    obtain ⟨t₂, hp₂, ht₂⟩ := exists_treePartition_of_socketTree D₂
    have hrestrict : ∀ t : BinTree {e : Finset V // e ∈ P₂.edges},
        (treeLeaves t).Nodup →
        match restrictEdgeTree (P₁ := P₁) t with
        | none => ∀ e ∈ t.leafSet, e.1 ∉ P₁.edges
        | some t' =>
          IsTreePartition t' {e : {e : Finset V // e ∈ P₁.edges} | ⟨e.1, hsub e.2⟩ ∈ t.leafSet} ∧
          ∀ S, t'.IsSubtreeSet S →
            ∃ S₂, t.IsSubtreeSet S₂ ∧ S = {e | ⟨e.1, hsub e.2⟩ ∈ S₂} := by
      intro t
      induction t with
      | leaf e =>
        intro _
        dsimp only [restrictEdgeTree]
        split_ifs with he
        · refine ⟨?_, fun S hS => ?_⟩
          · have hset : {e' : {e : Finset V // e ∈ P₁.edges} |
                ⟨e'.1, hsub e'.2⟩ ∈ (BinTree.leaf e).leafSet} = {⟨e.1, he⟩} := by
              ext ⟨e', he'⟩
              simp [BinTree.leafSet_leaf, Subtype.ext_iff]
            rw [hset]
            exact isTreePartition_leaf (⟨e.1, he⟩ : {e : Finset V // e ∈ P₁.edges})
          · cases hS with
            | here _ =>
              refine ⟨(BinTree.leaf e).leafSet, BinTree.IsSubtreeSet.here _, ?_⟩
              ext ⟨e', he'⟩
              simp [BinTree.leafSet_leaf, Subtype.ext_iff]
        · intro e' he'
          rw [BinTree.leafSet_leaf, Set.mem_singleton_iff] at he'
          subst he'
          exact he
      | node l r ihl ihr =>
        intro hnd
        rw [treeLeaves_node, List.nodup_append] at hnd
        have hl := ihl hnd.1
        have hr := ihr hnd.2.1
        have hdisj : Disjoint
            {e : {e : Finset V // e ∈ P₁.edges} | ⟨e.1, hsub e.2⟩ ∈ l.leafSet}
            {e : {e : Finset V // e ∈ P₁.edges} | ⟨e.1, hsub e.2⟩ ∈ r.leafSet} := by
          rw [Set.disjoint_left]
          intro e hel her
          exact hnd.2.2 ⟨e.1, hsub e.2⟩ ((mem_treeLeaves_iff_mem_leafSet _ _).mpr hel)
            ⟨e.1, hsub e.2⟩ ((mem_treeLeaves_iff_mem_leafSet _ _).mpr her) rfl
        have hunion : {e : {e : Finset V // e ∈ P₁.edges} |
              ⟨e.1, hsub e.2⟩ ∈ (BinTree.node l r).leafSet} =
            {e : {e : Finset V // e ∈ P₁.edges} | ⟨e.1, hsub e.2⟩ ∈ l.leafSet} ∪
            {e : {e : Finset V // e ∈ P₁.edges} | ⟨e.1, hsub e.2⟩ ∈ r.leafSet} := by
          ext e
          simp [BinTree.leafSet_node]
        dsimp only [restrictEdgeTree]
        cases hrl : restrictEdgeTree (P₁ := P₁) l <;> cases hrr : restrictEdgeTree (P₁ := P₁) r
        · simp only [treeJoinOpt_none_left]
          intro e he
          rw [BinTree.leafSet_node] at he
          rcases he with hel | her
          · rw [hrl] at hl; exact hl e hel
          · rw [hrr] at hr; exact hr e her
        · simp only [treeJoinOpt_none_left]
          rw [hrl] at hl; rw [hrr] at hr
          have hemp_l : {e : {e : Finset V // e ∈ P₁.edges} |
              ⟨e.1, hsub e.2⟩ ∈ l.leafSet} = ∅ := by
            ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hm; exact hl ⟨e.1, hsub e.2⟩ hm e.2
          rw [hunion, hemp_l, Set.empty_union]
          refine ⟨hr.1, fun S hS => ?_⟩
          obtain ⟨S₂, hS₂, rfl⟩ := hr.2 S hS
          exact ⟨S₂, BinTree.IsSubtreeSet.right hS₂, rfl⟩
        · simp only [treeJoinOpt_some_none]
          rw [hrl] at hl; rw [hrr] at hr
          have hemp_r : {e : {e : Finset V // e ∈ P₁.edges} |
              ⟨e.1, hsub e.2⟩ ∈ r.leafSet} = ∅ := by
            ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hm; exact hr ⟨e.1, hsub e.2⟩ hm e.2
          rw [hunion, hemp_r, Set.union_empty]
          refine ⟨hl.1, fun S hS => ?_⟩
          obtain ⟨S₂, hS₂, rfl⟩ := hl.2 S hS
          exact ⟨S₂, BinTree.IsSubtreeSet.left hS₂, rfl⟩
        · simp only [treeJoinOpt_some_some]
          rw [hrl] at hl; rw [hrr] at hr
          rw [hunion]
          refine ⟨isTreePartition_node hl.1 hr.1 hdisj, fun S hS => ?_⟩
          cases hS with
          | here _ =>
            refine ⟨(BinTree.node l r).leafSet, BinTree.IsSubtreeSet.here _, ?_⟩
            rw [BinTree.leafSet_node, hl.1.2, hr.1.2, ← hunion]
          | left hSl =>
            obtain ⟨S₂, hS₂, rfl⟩ := hl.2 S hSl
            exact ⟨S₂, BinTree.IsSubtreeSet.left hS₂, rfl⟩
          | right hSr =>
            obtain ⟨S₂, hS₂, rfl⟩ := hr.2 S hSr
            exact ⟨S₂, BinTree.IsSubtreeSet.right hS₂, rfl⟩
    have hres := hrestrict t₂ hp₂.1
    cases hrt : restrictEdgeTree (P₁ := P₁) t₂ with
    | none =>
      rw [hrt] at hres
      obtain ⟨e, he⟩ := hne₁
      exact False.elim (hres ⟨e, hsub he⟩ (by rw [hp₂.2]; trivial) he)
    | some t₁ =>
      rw [hrt] at hres
      have hp₁ : IsTreePartition t₁ Set.univ := by
        have hset : {e : {e : Finset V // e ∈ P₁.edges} |
            ⟨e.1, hsub e.2⟩ ∈ t₂.leafSet} = Set.univ := by
          ext e; simp [hp₂.2]
        simpa [hset] using hres.1
      rw [hypergraphBranchwidth_eq_sInf (P := P₂), ← hD₂]
      refine hypergraphBranchwidth_le_of_binTree P₁ hp₁ fun S hS => ?_
      obtain ⟨S₂, hS₂, rfl⟩ := hres.2 S hS
      have hmid_sub : hyperMiddleSet P₁ {e | ⟨e.1, hsub e.2⟩ ∈ S₂} ⊆ hyperMiddleSet P₂ S₂ := by
        rintro v ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩
        exact ⟨⟨⟨e₁.1, hsub e₁.2⟩, he₁, hv₁⟩, ⟨⟨e₂.1, hsub e₂.2⟩, he₂, hv₂⟩⟩
      have hfin₂ : (hyperMiddleSet P₂ S₂).Finite := by
        have hfin_side : (edgeSideVertices P₂ S₂).Finite := by
          refine ((P₂.edges.biUnion id).finite_toSet).subset fun v hv => ?_
          rcases hv with ⟨e, _, hve⟩
          exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e.1, e.2, hve⟩)
        exact hfin_side.inter_of_left _
      have hle_ncard := Set.ncard_le_ncard hmid_sub hfin₂
      rcases ht₂ S₂ hS₂ with rfl | ⟨u, v, huv, rfl⟩
      · rw [hyperMiddleSet_univ, Set.ncard_empty] at hle_ncard
        exact hle_ncard.trans (Nat.zero_le _)
      · exact hle_ncard.trans (D₂.cost_cutSet_le
          (fun X => (hyperMiddleSet P₂ X).ncard) huv)

/-! ### Lemma 7.5: Branchwidth of complete `k`-uniform hypergraphs (`v > k ≥ 3`) -/

/-- **Lemma 7.5** (Austrin–Kaski–Kubjas 2022, §7.2): For `v > k ≥ 3`, the complete `k`-uniform
hypergraph on `v` vertices has branchwidth `v`. -/
theorem branchwidth_complete_uniformHypergraph {v k : ℕ} (hk : 3 ≤ k) (hkv : k < v) :
    hypergraphBranchwidth (TauCeti.UniformHypergraph.complete k (Fin v)) = v := by
  classical
  set P := TauCeti.UniformHypergraph.complete k (Fin v)
  have hne : P.edges.Nonempty := by
    have hpos : 0 < P.edges.card := by
      rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
      exact Nat.choose_pos (le_of_lt hkv)
    exact Finset.card_pos.mp hpos
  refine le_antisymm ?_ ?_
  · have : Nonempty {e : Finset (Fin v) // e ∈ P.edges} := let ⟨e, he⟩ := hne; ⟨⟨e, he⟩⟩
    obtain ⟨n, ⟨D⟩⟩ := exists_socketTree_of_finite_nonempty {e : Finset (Fin v) // e ∈ P.edges}
    rw [hypergraphBranchwidth_eq_sInf]
    refine le_trans (Nat.sInf_le ⟨n, D, rfl⟩) ?_
    refine D.costWidth_le_iff.mpr fun u w _ => ?_
    calc (hyperMiddleSet P (D.cutSet u w)).ncard
        ≤ (Set.univ : Set (Fin v)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = v := by simp
  · refine le_hypergraphBranchwidth P hne fun n D => ?_
    have hextend : ∀ A : Finset (Fin v), A.card ≤ k →
        ∃ S : {e : Finset (Fin v) // e ∈ P.edges}, A ⊆ S.1 := by
      intro A hA
      have hcard_u : (Finset.univ \ A).card + A.card = v := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
      have hle : k - A.card ≤ (Finset.univ \ A).card := by omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
      have hdisj : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
      have hcard : (A ∪ B).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hBcard]
        omega
      exact ⟨⟨A ∪ B, TauCeti.UniformHypergraph.mem_edges_complete.mpr hcard⟩,
        Finset.subset_union_left⟩
    have hcover : ∀ u w, D.tree.Adj u w →
        edgeSideVertices P (D.cutSet u w) = Set.univ ∨
        edgeSideVertices P (D.cutSet w u) = Set.univ := by
      intro u w huw
      by_contra h
      push Not at h
      have hex1 : ∃ i₁ : Fin v, i₁ ∉ edgeSideVertices P (D.cutSet u w) := by
        by_contra hall
        push Not at hall
        exact h.1 (Set.eq_univ_iff_forall.mpr hall)
      have hex2 : ∃ i₂ : Fin v, i₂ ∉ edgeSideVertices P (D.cutSet w u) := by
        by_contra hall
        push Not at hall
        exact h.2 (Set.eq_univ_iff_forall.mpr hall)
      rcases hex1 with ⟨i₁, hi₁⟩
      rcases hex2 with ⟨i₂, hi₂⟩
      have hcard12 : ({i₁, i₂} : Finset (Fin v)).card ≤ k :=
        (Finset.card_le_two).trans (by omega)
      obtain ⟨S, hS⟩ := hextend {i₁, i₂} hcard12
      by_cases hSin : S ∈ D.cutSet u w
      · exact hi₁ ⟨S, hSin, hS (by simp)⟩
      · have hSin' : S ∈ D.cutSet w u := by
          rw [D.cutSet_compl_of_adj huw]
          exact hSin
        exact hi₂ ⟨S, hSin', hS (by simp)⟩
    by_cases hboth : ∃ u w, D.tree.Adj u w ∧
        edgeSideVertices P (D.cutSet u w) = Set.univ ∧
        edgeSideVertices P (D.cutSet w u) = Set.univ
    · rcases hboth with ⟨u, w, huw, h1, h2⟩
      have hmid : (hyperMiddleSet P (D.cutSet u w)).ncard = v := by
        have hcomp : edgeSideVertices P (D.cutSet u w)ᶜ = Set.univ := by
          rw [← D.cutSet_compl_of_adj huw]
          exact h2
        rw [hyperMiddleSet_eq_inter, h1, hcomp, Set.inter_univ, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      have hle' := D.cost_cutSet_le (fun S => (hyperMiddleSet P S).ncard) huw
      rw [hmid] at hle'
      exact hle'
    · exfalso
      have : Nonempty (Fin n) := D.isTree.connected.nonempty
      let dir : Fin n → Fin n → Prop := fun u w => edgeSideVertices P (D.cutSet w u) = Set.univ
      have hanti : ∀ u w, D.tree.Adj u w → (dir u w ↔ ¬ dir w u) := by
        intro u w huw
        constructor
        · intro h1 h2
          exact hboth ⟨u, w, huw, h2, h1⟩
        · intro hnot
          rcases hcover u w huw with h1 | h2
          · exact absurd h1 hnot
          · exact h2
      obtain ⟨x, hx⟩ := exists_sink_of_tree_orientation D.isTree dir hanti
      have hx_gt : 1 < (D.tree.neighborSet x).ncard := by
        by_contra hle1
        push Not at hle1
        let S₀ : {e : Finset (Fin v) // e ∈ P.edges} := D.leaf.symm ⟨x, hle1⟩
        have hleaf_x : (D.leaf S₀).1 = x := by simp [S₀]
        by_cases hdeg0 : (D.tree.neighborSet x).ncard = 0
        · have hsub : Subsingleton {e : Finset (Fin v) // e ∈ P.edges} := by
            refine ⟨fun e₁ e₂ => ?_⟩
            apply D.leaf.injective
            apply Subtype.ext
            have hEq : ∀ z : Fin n, z = x := fun z => by
              by_contra hzx
              obtain ⟨p⟩ := D.isTree.connected.preconnected x z
              cases p with
              | nil => exact hzx rfl
              | @cons _ y _ hxy _ =>
                have : y ∈ D.tree.neighborSet x := hxy
                have hpos : 0 < (D.tree.neighborSet x).ncard :=
                  Set.ncard_pos (Set.toFinite _) |>.mpr ⟨y, this⟩
                omega
            rw [hEq (D.leaf e₁).1, hEq (D.leaf e₂).1]
          have hcard1 : P.edges.card ≤ 1 := by
            have := Fintype.card_le_one_iff_subsingleton.mpr hsub
            simpa using this
          rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin] at hcard1
          have h4 : 4 ≤ v.choose k := by
            have h1 : k + 1 ≤ v := hkv
            calc 4 ≤ (k + 1).choose k := by rw [Nat.choose_succ_self_right]; omega
              _ ≤ v.choose k := Nat.choose_le_choose k h1
          omega
        · have hne_nb : (D.tree.neighborSet x).Nonempty :=
            (Set.ncard_pos (Set.toFinite _)).mp (by omega)
          obtain ⟨y, hxy⟩ := hne_nb
          have hside_x : D.isTree.treeSide x y = {x} := by
            rw [D.isTree.treeSide_eq_insert_biUnion hxy]
            have hemp : {c : Fin n | D.tree.Adj x c ∧ c ≠ y} = ∅ := by
              ext c
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
              intro hxc
              have hcard_nb : (D.tree.neighborSet x).ncard = 1 := by omega
              obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard_nb
              have hyz : y = z := by
                have : y ∈ D.tree.neighborSet x := hxy
                rw [hz] at this; exact this
              have hcz : c = z := by
                have : c ∈ D.tree.neighborSet x := hxc
                rw [hz] at this; exact this
              exact hcz.trans hyz.symm
            simp [hemp]
          have hcut_x : D.cutSet x y = {S₀} := by
            ext S
            simp only [SocketTree.mem_cutSet_iff, hside_x, Set.mem_singleton_iff]
            constructor
            · intro hSx
              apply D.leaf.injective
              exact Subtype.ext (hSx.trans hleaf_x.symm)
            · rintro rfl; exact hleaf_x
          have huniv_x : edgeSideVertices P (D.cutSet x y) = Set.univ := hx y hxy
          rw [hcut_x] at huniv_x
          have hcard_S₀ : (S₀.1 : Set (Fin v)).ncard = v := by
            rw [← edgeSideVertices_singleton P S₀, huniv_x]
            simp
          rw [Set.ncard_coe_finset, P.edge_card S₀.1 S₀.2] at hcard_S₀
          omega
      have hdeg3 : (D.tree.neighborSet x).ncard = 3 := D.internal_deg_three x hx_gt
      obtain ⟨y₁, y₂, y₃, h12, h13, h23, hnb3⟩ := Set.ncard_eq_three.mp hdeg3
      have hy₁ : D.tree.Adj x y₁ := by
        change y₁ ∈ D.tree.neighborSet x; rw [hnb3]; simp
      have hy₂ : D.tree.Adj x y₂ := by
        change y₂ ∈ D.tree.neighborSet x; rw [hnb3]; simp
      have hy₃ : D.tree.Adj x y₃ := by
        change y₃ ∈ D.tree.neighborSet x; rw [hnb3]; simp
      have hmiss : ∀ y, D.tree.Adj x y → ∃ i : Fin v, i ∉ edgeSideVertices P (D.cutSet y x) := by
        intro y hxy
        have hnot : ¬ dir x y := (hanti x y hxy).not.mpr (not_not.mpr (hx y hxy))
        have hne_u : edgeSideVertices P (D.cutSet y x) ≠ Set.univ := hnot
        by_contra hall
        push Not at hall
        exact hne_u (Set.eq_univ_iff_forall.mpr hall)
      obtain ⟨i₁, hi₁⟩ := hmiss y₁ hy₁
      obtain ⟨i₂, hi₂⟩ := hmiss y₂ hy₂
      obtain ⟨i₃, hi₃⟩ := hmiss y₃ hy₃
      have hcard123 : ({i₁, i₂, i₃} : Finset (Fin v)).card ≤ k := by
        have h3 : ({i₁, i₂, i₃} : Finset (Fin v)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        omega
      obtain ⟨S, hS⟩ := hextend {i₁, i₂, i₃} hcard123
      have hne_x : (D.leaf S).1 ≠ x := by
        intro heq
        have hle1 := (D.leaf S).2
        rw [heq, hdeg3] at hle1
        omega
      let c := D.isTree.parent (D.leaf S).1 x
      have hxc : D.tree.Adj x c := D.isTree.adj_parent (D.leaf S).1 (Ne.symm hne_x)
      have hS_in_c : S ∈ D.cutSet c x := by
        change (D.leaf S).1 ∈ D.isTree.treeSide c x
        simp only [SimpleGraph.IsTree.mem_treeSide]
        have hlen := D.isTree.length_pathTo_parent (D.leaf S).1 (Ne.symm hne_x)
        dsimp only [c]
        omega
      have hc_mem : c ∈ ({y₁, y₂, y₃} : Set (Fin n)) := by
        rw [← hnb3]; exact hxc
      rcases hc_mem with rfl | rfl | rfl
      · exact hi₁ ⟨S, hS_in_c, hS (by simp)⟩
      · exact hi₂ ⟨S, hS_in_c, hS (by simp)⟩
      · exact hi₃ ⟨S, hS_in_c, hS (by simp)⟩

/-! ### Claim 2.1 (Robertson–Seymour): Branchwidth of `K_n` and general simple graphs -/

/-- **Claim 2.1 (Robertson–Seymour, upper bound on `K_n`)**: For `n ≥ 3`,
`hypergraphBranchwidth (completeGraph (Fin n)).toUniformHypergraph ≤ (2 * n + 2) / 3`. -/
theorem branchwidth_completeGraph_le {n : ℕ} (hn : 3 ≤ n) :
    hypergraphBranchwidth (SimpleGraph.completeGraph (Fin n)).toUniformHypergraph ≤
      (2 * n + 2) / 3 := by
  classical
  set G := SimpleGraph.completeGraph (Fin n)
  set P := G.toUniformHypergraph
  let a := n / 3
  let b := (n + 1) / 3
  let part : Fin n → Fin 3 := fun i =>
    if i.1 < a then 0 else if i.1 < a + b then 1 else 2
  let EType := {e : Finset (Fin n) // e ∈ P.edges}
  let edgeGroup : EType → Fin 3 := fun e =>
    if ∀ v ∈ e.1, part v = 0 ∨ part v = 1 then 0
    else if ∀ v ∈ e.1, part v = 1 ∨ part v = 2 then 1
    else 2
  have hedgeGroup_spec : ∀ e : EType,
      (edgeGroup e = 0 → ∀ v ∈ e.1, part v = 0 ∨ part v = 1) ∧
      (edgeGroup e = 1 → ∀ v ∈ e.1, part v = 1 ∨ part v = 2) ∧
      (edgeGroup e = 2 → ∀ v ∈ e.1, part v = 2 ∨ part v = 0) := by
    intro e
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp (P.edge_card e.1 e.2)
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · dsimp only [edgeGroup] at h0
      split_ifs at h0 with c0 c1
      · exact c0
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    · dsimp only [edgeGroup] at h1
      split_ifs at h1 with c0 c1
      · exact absurd h1 (by decide)
      · exact c1
      · exact absurd h1 (by decide)
    · dsimp only [edgeGroup] at h2
      split_ifs at h2 with c0 c1
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · push Not at c0 c1
        rcases c0 with ⟨w₁, hw₁, h10, h11⟩
        rcases c1 with ⟨w₂, hw₂, h21, h22⟩
        have hw₁2 : part w₁ = 2 := by generalize h : part w₁ = p; fin_cases p <;> simp_all
        have hw₂0 : part w₂ = 0 := by generalize h : part w₂ = p; fin_cases p <;> simp_all
        have hne12 : w₁ ≠ w₂ := fun h => by
          rw [h, hw₂0] at hw₁2; exact absurd hw₁2 (by decide)
        have heq12 : e.1 = {w₁, w₂} := by
          have hsub : {w₁, w₂} ⊆ e.1 :=
            Finset.insert_subset hw₁ (Finset.singleton_subset_iff.mpr hw₂)
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [P.edge_card e.1 e.2, Finset.card_pair hne12])).symm
        intro w hw
        rw [heq12, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inl hw₁2
        · exact Or.inr hw₂0
  let S₀ : Set EType := {e | edgeGroup e = 0}
  let S₁ : Set EType := {e | edgeGroup e = 1}
  let S₂ : Set EType := {e | edgeGroup e = 2}
  have hdisj01 : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun e h0 h1 => by
    change edgeGroup e = 0 at h0; change edgeGroup e = 1 at h1
    rw [h0] at h1; exact absurd h1 (by decide)
  have hdisj01_2 : Disjoint (S₀ ∪ S₁) S₂ := Set.disjoint_left.mpr fun e h01 h2 => by
    change edgeGroup e = 2 at h2
    rcases h01 with h0 | h1
    · change edgeGroup e = 0 at h0; rw [h0] at h2; exact absurd h2 (by decide)
    · change edgeGroup e = 1 at h1; rw [h1] at h2; exact absurd h2 (by decide)
  have huniv : S₀ ∪ S₁ ∪ S₂ = Set.univ := by
    ext e
    simp only [S₀, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    generalize h : edgeGroup e = p; fin_cases p <;> simp
  let o₀ := treeOfSet S₀ (Set.toFinite S₀)
  let o₁ := treeOfSet S₁ (Set.toFinite S₁)
  let o₂ := treeOfSet S₂ (Set.toFinite S₂)
  let o01 := treeJoinOpt o₀ o₁
  let o012 := treeJoinOpt o01 o₂
  have hs0 := treeOfSet_spec S₀ (Set.toFinite S₀)
  have hs1 := treeOfSet_spec S₁ (Set.toFinite S₁)
  have hs2 := treeOfSet_spec S₂ (Set.toFinite S₂)
  have hspec01 := treeJoinOpt_spec hdisj01 hs0 hs1
  change match o01 with
    | none => S₀ ∪ S₁ = ∅
    | some t => IsTreePartition t (S₀ ∪ S₁) ∧ _ at hspec01
  have hspec012 := treeJoinOpt_spec (o₁ := o01) (o₂ := o₂) hdisj01_2
    (by
      revert hspec01
      generalize o01 = x
      intro hspec01
      cases x with
      | none => exact hspec01
      | some t => exact hspec01.1) hs2
  change match o012 with
    | none => S₀ ∪ S₁ ∪ S₂ = ∅
    | some t => IsTreePartition t (S₀ ∪ S₁ ∪ S₂) ∧ _ at hspec012
  have hcard_pair : ∀ (p₁ p₂ : Fin 3), p₁ ≠ p₂ →
      (Finset.univ.filter fun i : Fin n => part i = p₁ ∨ part i = p₂).card ≤ (2 * n + 2) / 3 := by
    have hc0 : (Finset.univ.filter fun i : Fin n => part i = 0).card = a := by
      have hEq : (Finset.univ.filter fun i : Fin n => part i = 0) =
          Finset.univ.filter fun i : Fin n => i.1 < a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, part]
        split_ifs <;> simp_all
      rw [hEq]
      conv_rhs => rw [← Fintype.card_fin a, ← Finset.card_univ]
      refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin a)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; injection h with hv; exact Fin.ext hv
      · intro j _
        exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    have hc1 : (Finset.univ.filter fun i : Fin n => part i = 1).card = b := by
      have hEq : (Finset.univ.filter fun i : Fin n => part i = 1) =
          Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < a + b := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, part]
        split_ifs <;> constructor <;> intro h <;> omega
      rw [hEq]
      conv_rhs => rw [← Fintype.card_fin b, ← Finset.card_univ]
      refine Finset.card_bij (fun i hi => (⟨i.1 - a, by
        have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin b)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        injection h with hv
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨a + j.1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by change a ≤ a + j.1; omega, by change a + j.1 < a + b; omega⟩,
          Fin.ext (by simp)⟩
    have hc2 : (Finset.univ.filter fun i : Fin n => part i = 2).card = n - a - b := by
      have htot : (Finset.univ.filter fun i : Fin n => part i = 0).card +
          (Finset.univ.filter fun i : Fin n => part i = 1).card +
          (Finset.univ.filter fun i : Fin n => part i = 2).card = n := by
        have h01 : Disjoint (Finset.univ.filter fun i : Fin n => part i = 0)
            (Finset.univ.filter fun i : Fin n => part i = 1) :=
          Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
        have h012 : Disjoint ((Finset.univ.filter fun i : Fin n => part i = 0) ∪
            (Finset.univ.filter fun i : Fin n => part i = 1))
            (Finset.univ.filter fun i : Fin n => part i = 2) :=
          Finset.disjoint_left.mpr fun i hi h2 => by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h2
            rcases hi with h0 | h1 <;> rw [h2] at * <;> contradiction
        rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012]
        have hu : (Finset.univ.filter fun i : Fin n => part i = 0) ∪
            (Finset.univ.filter fun i : Fin n => part i = 1) ∪
            (Finset.univ.filter fun i : Fin n => part i = 2) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          generalize h : part i = p; fin_cases p <;> simp
        rw [hu, Finset.card_univ, Fintype.card_fin]
      omega
    intro p₁ p₂ hne
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => part i = p₁)
        (Finset.univ.filter fun i : Fin n => part i = p₂) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hu : (Finset.univ.filter fun i : Fin n => part i = p₁ ∨ part i = p₂) =
        (Finset.univ.filter fun i : Fin n => part i = p₁) ∪
        (Finset.univ.filter fun i : Fin n => part i = p₂) := by
      ext i; simp
    rw [hu, Finset.card_union_of_disjoint hdisj]
    match p₁, p₂ with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
    | 0, 1 | 1, 0 => rw [hc0, hc1]; dsimp only [a, b]; omega
    | 0, 2 | 2, 0 => rw [hc0, hc2]; dsimp only [a, b]; omega
    | 1, 2 | 2, 1 => rw [hc1, hc2]; dsimp only [a, b]; omega
  have hmid_of_sub : ∀ (r : Fin 3) (S : Set EType),
      S ⊆ {e | edgeGroup e = r} → (hyperMiddleSet P S).ncard ≤ (2 * n + 2) / 3 := by
    intro r S hS
    fin_cases r
    · have hsub : hyperMiddleSet P S ⊆
          ↑(Finset.univ.filter fun i : Fin n => part i = 0 ∨ part i = 1) := by
        rintro v ⟨⟨e, he, hve⟩, _⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, (hedgeGroup_spec e).1 (hS he) v hve⟩)
      exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
        (by rw [Set.ncard_coe_finset]; exact hcard_pair 0 1 (by decide))
    · have hsub : hyperMiddleSet P S ⊆
          ↑(Finset.univ.filter fun i : Fin n => part i = 1 ∨ part i = 2) := by
        rintro v ⟨⟨e, he, hve⟩, _⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, (hedgeGroup_spec e).2.1 (hS he) v hve⟩)
      exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
        (by rw [Set.ncard_coe_finset]; exact hcard_pair 1 2 (by decide))
    · have hsub : hyperMiddleSet P S ⊆
          ↑(Finset.univ.filter fun i : Fin n => part i = 2 ∨ part i = 0) := by
        rintro v ⟨⟨e, he, hve⟩, _⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, (hedgeGroup_spec e).2.2 (hS he) v hve⟩)
      exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
        (by rw [Set.ncard_coe_finset]; exact hcard_pair 2 0 (by decide))
  cases htree : o012 with
  | none =>
    rw [htree, huniv] at hspec012
    have hneE : (Set.univ : Set EType).Nonempty := by
      have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        simp [G, Fin.ext_iff]
      exact ⟨⟨{⟨0, by omega⟩, ⟨1, by omega⟩},
        SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr h01⟩, trivial⟩
    exact False.elim (hneE.ne_empty hspec012)
  | some t =>
    rw [htree, huniv] at hspec012
    refine hypergraphBranchwidth_le_of_binTree P hspec012.1 fun S hS => ?_
    rcases hspec012.2 S hS with rfl | ⟨t01, ht01, hSt01⟩ | ⟨t₂, ht₂, hSt₂⟩
    · rw [hyperMiddleSet_univ, Set.ncard_empty]
      exact Nat.zero_le _
    · rw [ht01] at hspec01
      rcases hspec01.2 S hSt01 with rfl | ⟨t₀, ht₀, hSt₀⟩ | ⟨t₁, ht₁, hSt₁⟩
      · have hc : (S₀ ∪ S₁)ᶜ ⊆ S₂ := by
          intro e he
          have : e ∈ S₀ ∪ S₁ ∪ S₂ := by rw [huniv]; trivial
          rcases this with h01 | h2
          · exact absurd h01 he
          · exact h2
        rw [← hyperMiddleSet_compl]
        exact hmid_of_sub 2 (S₀ ∪ S₁)ᶜ hc
      · rw [ht₀] at hs0
        exact hmid_of_sub 0 S (hSt₀.subset_leafSet.trans (le_of_eq hs0.2))
      · rw [ht₁] at hs1
        exact hmid_of_sub 1 S (hSt₁.subset_leafSet.trans (le_of_eq hs1.2))
    · have ht₂' : treeOfSet S₂ (Set.toFinite S₂) = some t₂ := ht₂
      rw [ht₂'] at hs2
      exact hmid_of_sub 2 S (hSt₂.subset_leafSet.trans (le_of_eq hs2.2))

/-- **Claim 2.1 (Robertson–Seymour, exact value on `K_n`)**: For every `n ≥ 3`,
`hypergraphBranchwidth (completeGraph (Fin n)).toUniformHypergraph = (2 * n + 2) / 3`
(i.e. `⌈2n/3⌉`). -/
theorem branchwidth_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    hypergraphBranchwidth (SimpleGraph.completeGraph (Fin n)).toUniformHypergraph =
      (2 * n + 2) / 3 := by
  classical
  set G := SimpleGraph.completeGraph (Fin n)
  set P := G.toUniformHypergraph
  refine le_antisymm (branchwidth_completeGraph_le hn) ?_
  have hne : P.edges.Nonempty := by
    have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [G, Fin.ext_iff]
    exact ⟨{⟨0, by omega⟩, ⟨1, by omega⟩},
      SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr h01⟩
  refine le_hypergraphBranchwidth P hne fun m D => ?_
  have hpair_mem : ∀ {i j : Fin n}, i ≠ j → ({i, j} : Finset (Fin n)) ∈ P.edges := by
    intro i j hij
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hij
  by_cases hnone : ∃ u w, D.tree.Adj u w ∧
      edgeSideVertices P (D.cutSet u w) ≠ Set.univ ∧
      edgeSideVertices P (D.cutSet w u) ≠ Set.univ
  · rcases hnone with ⟨u, w, huw, h1, h2⟩
    have hex1 : ∃ i₁ : Fin n, i₁ ∉ edgeSideVertices P (D.cutSet u w) := by
      by_contra hall; push Not at hall; exact h1 (Set.eq_univ_iff_forall.mpr hall)
    have hex2 : ∃ i₂ : Fin n, i₂ ∉ edgeSideVertices P (D.cutSet w u) := by
      by_contra hall; push Not at hall; exact h2 (Set.eq_univ_iff_forall.mpr hall)
    rcases hex1 with ⟨i₁, hi₁⟩
    rcases hex2 with ⟨i₂, hi₂⟩
    have h12 : i₁ = i₂ := by
      by_contra hne12
      let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{i₁, i₂}, hpair_mem hne12⟩
      by_cases hS : S ∈ D.cutSet u w
      · exact hi₁ ⟨S, hS, by simp [S]⟩
      · exact hi₂ ⟨S, by rw [D.cutSet_compl_of_adj huw]; exact hS, by simp [S]⟩
    subst h12
    have hsub : ({i₁}ᶜ : Set (Fin n)) ⊆ hyperMiddleSet P (D.cutSet u w) := by
      intro j hj
      have hji : j ≠ i₁ := hj
      have hj1 : j ∈ edgeSideVertices P (D.cutSet u w) := by
        by_contra hnj
        let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{j, i₁}, hpair_mem hji⟩
        by_cases hS : S ∈ D.cutSet u w
        · exact hnj ⟨S, hS, by simp [S]⟩
        · exact hi₂ ⟨S, by rw [D.cutSet_compl_of_adj huw]; exact hS, by simp [S]⟩
      have hj2 : j ∈ edgeSideVertices P (D.cutSet u w)ᶜ := by
        rw [← D.cutSet_compl_of_adj huw]
        by_contra hnj
        let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{j, i₁}, hpair_mem hji⟩
        by_cases hS : S ∈ D.cutSet u w
        · exact hi₁ ⟨S, hS, by simp [S]⟩
        · exact hnj ⟨S, by rw [D.cutSet_compl_of_adj huw]; exact hS, by simp [S]⟩
      exact ⟨hj1, hj2⟩
    have hncard : n - 1 ≤ (hyperMiddleSet P (D.cutSet u w)).ncard := by
      have hcomp : ({i₁}ᶜ : Set (Fin n)).ncard = n - 1 := by
        have hEq : ({i₁}ᶜ : Set (Fin n)) = ↑(Finset.univ.erase i₁) := by
          ext j; simp
        rw [hEq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i₁),
          Finset.card_univ, Fintype.card_fin]
      rw [← hcomp]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hbound : (2 * n + 2) / 3 ≤ n - 1 := by omega
    exact hbound.trans (hncard.trans (D.cost_cutSet_le
      (fun S => (hyperMiddleSet P S).ncard) huw))
  · push Not at hnone
    by_cases hboth : ∃ u w, D.tree.Adj u w ∧
        edgeSideVertices P (D.cutSet u w) = Set.univ ∧
        edgeSideVertices P (D.cutSet w u) = Set.univ
    · rcases hboth with ⟨u, w, huw, h1, h2⟩
      have hmid : (hyperMiddleSet P (D.cutSet u w)).ncard = n := by
        have hc : edgeSideVertices P (D.cutSet u w)ᶜ = Set.univ := by
          rw [← D.cutSet_compl_of_adj huw]; exact h2
        rw [hyperMiddleSet_eq_inter, h1, hc, Set.inter_univ, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      have hle : (2 * n + 2) / 3 ≤ n := by omega
      have hle' := D.cost_cutSet_le (fun S => (hyperMiddleSet P S).ncard) huw
      rw [hmid] at hle'
      exact hle.trans hle'
    · have : Nonempty (Fin m) := D.isTree.connected.nonempty
      let dir : Fin m → Fin m → Prop := fun u w => edgeSideVertices P (D.cutSet w u) = Set.univ
      have hanti : ∀ u w, D.tree.Adj u w → (dir u w ↔ ¬ dir w u) := by
        intro u w huw
        constructor
        · intro h1 h2; exact hboth ⟨u, w, huw, h2, h1⟩
        · intro hnot
          exact hnone u w huw hnot
      obtain ⟨x, hx⟩ := exists_sink_of_tree_orientation D.isTree dir hanti
      have hx_gt : 1 < (D.tree.neighborSet x).ncard := by
        by_contra hle1
        push Not at hle1
        let S₀ : {e : Finset (Fin n) // e ∈ P.edges} := D.leaf.symm ⟨x, hle1⟩
        have hleaf_x : (D.leaf S₀).1 = x := by simp [S₀]
        by_cases hdeg0 : (D.tree.neighborSet x).ncard = 0
        · have hsub : Subsingleton {e : Finset (Fin n) // e ∈ P.edges} := by
            refine ⟨fun e₁ e₂ => ?_⟩
            apply D.leaf.injective; apply Subtype.ext
            have hEq : ∀ z : Fin m, z = x := fun z => by
              by_contra hzx
              obtain ⟨p⟩ := D.isTree.connected.preconnected x z
              cases p with
              | nil => exact hzx rfl
              | @cons _ y _ hxy _ =>
                have : 0 < (D.tree.neighborSet x).ncard :=
                  (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy⟩
                omega
            rw [hEq (D.leaf e₁).1, hEq (D.leaf e₂).1]
          have hcard1 : P.edges.card ≤ 1 := by
            simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
          have h3 : 3 ≤ P.edges.card := by
            have heq : P.edges.card = n.choose 2 := by
              have : P = TauCeti.UniformHypergraph.complete 2 (Fin n) := by
                ext e
                simp only [P, G, SimpleGraph.mem_toUniformHypergraph_edges,
                  TauCeti.UniformHypergraph.mem_edges_complete, SimpleGraph.isNClique_iff,
                  SimpleGraph.isClique_iff, Set.Pairwise, SimpleGraph.completeGraph_eq_top,
                  SimpleGraph.top_adj, and_iff_right_iff_imp]
                intro _ _ _ _ _ hne; exact hne
              rw [this, TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
            rw [heq]
            calc 3 = Nat.choose 3 2 := by decide
              _ ≤ Nat.choose n 2 := Nat.choose_le_choose 2 hn
          omega
        · obtain ⟨y, hxy⟩ :=
            (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (D.tree.neighborSet x).ncard)
          have hside_x : D.isTree.treeSide x y = {x} := by
            rw [D.isTree.treeSide_eq_insert_biUnion hxy]
            have hemp : {c : Fin m | D.tree.Adj x c ∧ c ≠ y} = ∅ := by
              ext c
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
              intro hxc
              obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (by omega : (D.tree.neighborSet x).ncard = 1)
              have hyz : y = z := by have : y ∈ D.tree.neighborSet x := hxy; rwa [hz] at this
              have hcz : c = z := by have : c ∈ D.tree.neighborSet x := hxc; rwa [hz] at this
              exact hcz.trans hyz.symm
            simp [hemp]
          have hcut_x : D.cutSet x y = {S₀} := by
            ext S
            simp only [SocketTree.mem_cutSet_iff, hside_x, Set.mem_singleton_iff]
            exact ⟨fun hSx => D.leaf.injective (Subtype.ext (hSx.trans hleaf_x.symm)),
              fun h => h ▸ hleaf_x⟩
          have huniv_x : edgeSideVertices P (D.cutSet x y) = Set.univ := hx y hxy
          rw [hcut_x] at huniv_x
          have hcard_S₀ : (S₀.1 : Set (Fin n)).ncard = n := by
            rw [← edgeSideVertices_singleton P S₀, huniv_x]; simp
          rw [Set.ncard_coe_finset, P.edge_card S₀.1 S₀.2] at hcard_S₀
          omega
      have hdeg3 : (D.tree.neighborSet x).ncard = 3 := D.internal_deg_three x hx_gt
      obtain ⟨y₁, y₂, y₃, h12, h13, h23, hnb3⟩ := Set.ncard_eq_three.mp hdeg3
      have hy₁ : D.tree.Adj x y₁ := by
        change y₁ ∈ D.tree.neighborSet x; rw [hnb3]; simp
      have hy₂ : D.tree.Adj x y₂ := by
        change y₂ ∈ D.tree.neighborSet x; rw [hnb3]; simp
      have hy₃ : D.tree.Adj x y₃ := by
        change y₃ ∈ D.tree.neighborSet x; rw [hnb3]; simp
      let U₁ := edgeSideVertices P (D.cutSet y₁ x)
      let U₂ := edgeSideVertices P (D.cutSet y₂ x)
      let U₃ := edgeSideVertices P (D.cutSet y₃ x)
      have hU_ne : U₁ ≠ Set.univ ∧ U₂ ≠ Set.univ ∧ U₃ ≠ Set.univ := by
        refine ⟨(hanti x y₁ hy₁).not.mpr (not_not.mpr (hx y₁ hy₁)),
          (hanti x y₂ hy₂).not.mpr (not_not.mpr (hx y₂ hy₂)),
          (hanti x y₃ hy₃).not.mpr (not_not.mpr (hx y₃ hy₃))⟩
      have hcover_edges : ∀ S : {e : Finset (Fin n) // e ∈ P.edges},
          S ∈ D.cutSet y₁ x ∨ S ∈ D.cutSet y₂ x ∨ S ∈ D.cutSet y₃ x := by
        intro S
        have hne_x : (D.leaf S).1 ≠ x := by
          intro heq
          have hle1 := (D.leaf S).2
          rw [heq, hdeg3] at hle1; omega
        let c := D.isTree.parent (D.leaf S).1 x
        have hxc : D.tree.Adj x c := D.isTree.adj_parent (D.leaf S).1 (Ne.symm hne_x)
        have hS_in_c : S ∈ D.cutSet c x := by
          change (D.leaf S).1 ∈ D.isTree.treeSide c x
          simp only [SimpleGraph.IsTree.mem_treeSide]
          have hlen := D.isTree.length_pathTo_parent (D.leaf S).1 (Ne.symm hne_x)
          dsimp only [c]
          omega
        have hc_mem : c ∈ ({y₁, y₂, y₃} : Set (Fin m)) := by rw [← hnb3]; exact hxc
        rcases hc_mem with rfl | rfl | rfl
        · exact Or.inl hS_in_c
        · exact Or.inr (Or.inl hS_in_c)
        · exact Or.inr (Or.inr hS_in_c)
      have htwo : ∀ v : Fin n, (v ∈ U₁ ∧ v ∈ U₂) ∨ (v ∈ U₁ ∧ v ∈ U₃) ∨ (v ∈ U₂ ∧ v ∈ U₃) := by
        intro v
        by_contra hnot
        have honly : (v ∉ U₂ ∧ v ∉ U₃) ∨ (v ∉ U₁ ∧ v ∉ U₃) ∨ (v ∉ U₁ ∧ v ∉ U₂) := by
          by_cases h1 : v ∈ U₁ <;> by_cases h2 : v ∈ U₂ <;> by_cases h3 : v ∈ U₃ <;> simp_all
        rcases honly with ⟨hn2, hn3⟩ | ⟨hn1, hn3⟩ | ⟨hn1, hn2⟩
        · apply hU_ne.1
          ext w
          simp only [Set.mem_univ, iff_true]
          by_cases hwv : w = v
          · subst hwv
            obtain ⟨u, huv⟩ : ∃ u : Fin n, u ≠ w :=
              ⟨if w.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
                split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
                  dsimp only at this <;> omega⟩
            let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{w, u}, hpair_mem huv.symm⟩
            rcases hcover_edges S with hS | hS | hS
            · exact ⟨S, hS, by simp [S]⟩
            · exact absurd ⟨S, hS, by simp [S]⟩ hn2
            · exact absurd ⟨S, hS, by simp [S]⟩ hn3
          · let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{v, w}, hpair_mem (Ne.symm hwv)⟩
            rcases hcover_edges S with hS | hS | hS
            · exact ⟨S, hS, by simp [S]⟩
            · exact absurd ⟨S, hS, by simp [S]⟩ hn2
            · exact absurd ⟨S, hS, by simp [S]⟩ hn3
        · apply hU_ne.2.1
          ext w
          simp only [Set.mem_univ, iff_true]
          by_cases hwv : w = v
          · subst hwv
            obtain ⟨u, huv⟩ : ∃ u : Fin n, u ≠ w :=
              ⟨if w.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
                split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
                  dsimp only at this <;> omega⟩
            let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{w, u}, hpair_mem huv.symm⟩
            rcases hcover_edges S with hS | hS | hS
            · exact absurd ⟨S, hS, by simp [S]⟩ hn1
            · exact ⟨S, hS, by simp [S]⟩
            · exact absurd ⟨S, hS, by simp [S]⟩ hn3
          · let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{v, w}, hpair_mem (Ne.symm hwv)⟩
            rcases hcover_edges S with hS | hS | hS
            · exact absurd ⟨S, hS, by simp [S]⟩ hn1
            · exact ⟨S, hS, by simp [S]⟩
            · exact absurd ⟨S, hS, by simp [S]⟩ hn3
        · apply hU_ne.2.2
          ext w
          simp only [Set.mem_univ, iff_true]
          by_cases hwv : w = v
          · subst hwv
            obtain ⟨u, huv⟩ : ∃ u : Fin n, u ≠ w :=
              ⟨if w.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
                split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
                  dsimp only at this <;> omega⟩
            let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{w, u}, hpair_mem huv.symm⟩
            rcases hcover_edges S with hS | hS | hS
            · exact absurd ⟨S, hS, by simp [S]⟩ hn1
            · exact absurd ⟨S, hS, by simp [S]⟩ hn2
            · exact ⟨S, hS, by simp [S]⟩
          · let S : {e : Finset (Fin n) // e ∈ P.edges} := ⟨{v, w}, hpair_mem (Ne.symm hwv)⟩
            rcases hcover_edges S with hS | hS | hS
            · exact absurd ⟨S, hS, by simp [S]⟩ hn1
            · exact absurd ⟨S, hS, by simp [S]⟩ hn2
            · exact ⟨S, hS, by simp [S]⟩
      let B₁ := hyperMiddleSet P (D.cutSet y₁ x)
      let B₂ := hyperMiddleSet P (D.cutSet y₂ x)
      let B₃ := hyperMiddleSet P (D.cutSet y₃ x)
      have hdisj12 : D.cutSet y₂ x ⊆ (D.cutSet y₁ x)ᶜ := fun S hS h1 =>
        Set.disjoint_left.mp (D.isTree.disjoint_treeSide_of_adj hy₁ hy₂ h12) h1 hS
      have hdisj13 : D.cutSet y₃ x ⊆ (D.cutSet y₁ x)ᶜ := fun S hS h1 =>
        Set.disjoint_left.mp (D.isTree.disjoint_treeSide_of_adj hy₁ hy₃ h13) h1 hS
      have hdisj21 : D.cutSet y₁ x ⊆ (D.cutSet y₂ x)ᶜ := fun S hS h2 =>
        Set.disjoint_left.mp (D.isTree.disjoint_treeSide_of_adj hy₂ hy₁ h12.symm) h2 hS
      have hdisj23 : D.cutSet y₃ x ⊆ (D.cutSet y₂ x)ᶜ := fun S hS h2 =>
        Set.disjoint_left.mp (D.isTree.disjoint_treeSide_of_adj hy₂ hy₃ h23) h2 hS
      have hdisj31 : D.cutSet y₁ x ⊆ (D.cutSet y₃ x)ᶜ := fun S hS h3 =>
        Set.disjoint_left.mp (D.isTree.disjoint_treeSide_of_adj hy₃ hy₁ h13.symm) h3 hS
      have hdisj32 : D.cutSet y₂ x ⊆ (D.cutSet y₃ x)ᶜ := fun S hS h3 =>
        Set.disjoint_left.mp (D.isTree.disjoint_treeSide_of_adj hy₃ hy₂ h23.symm) h3 hS
      have hB_two : ∀ v : Fin n,
          (if v ∈ B₁ then 1 else 0) + (if v ∈ B₂ then 1 else 0) +
            (if v ∈ B₃ then 1 else 0) ≥ 2 := by
        intro v
        rcases htwo v with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
        · have hb1 : v ∈ B₁ := ⟨h1, let ⟨S, hS, hv⟩ := h2; ⟨S, hdisj12 hS, hv⟩⟩
          have hb2 : v ∈ B₂ := ⟨h2, let ⟨S, hS, hv⟩ := h1; ⟨S, hdisj21 hS, hv⟩⟩
          simp [hb1, hb2]
        · have hb1 : v ∈ B₁ := ⟨h1, let ⟨S, hS, hv⟩ := h3; ⟨S, hdisj13 hS, hv⟩⟩
          have hb3 : v ∈ B₃ := ⟨h3, let ⟨S, hS, hv⟩ := h1; ⟨S, hdisj31 hS, hv⟩⟩
          simp [hb1, hb3]
        · have hb2 : v ∈ B₂ := ⟨h2, let ⟨S, hS, hv⟩ := h3; ⟨S, hdisj23 hS, hv⟩⟩
          have hb3 : v ∈ B₃ := ⟨h3, let ⟨S, hS, hv⟩ := h2; ⟨S, hdisj32 hS, hv⟩⟩
          simp [hb2, hb3]
      have hsum_ge : 2 * n ≤ B₁.ncard + B₂.ncard + B₃.ncard := by
        have hnc : ∀ B : Set (Fin n), B.ncard = ∑ v : Fin n, if v ∈ B then 1 else 0 := by
          intro B
          have hEq : B = ↑(Finset.univ.filter fun v : Fin n => v ∈ B) := by ext v; simp
          conv_lhs => rw [hEq, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hnc B₁, hnc B₂, hnc B₃, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc 2 * n = ∑ _v : Fin n, 2 := by simp [mul_comm]
          _ ≤ ∑ v : Fin n, ((if v ∈ B₁ then 1 else 0) + (if v ∈ B₂ then 1 else 0) +
              (if v ∈ B₃ then 1 else 0)) := Finset.sum_le_sum fun v _ => hB_two v
      have hle1 : B₁.ncard ≤ hyperBranchDecompWidth P D :=
        D.cost_cutSet_le (fun S => (hyperMiddleSet P S).ncard) hy₁.symm
      have hle2 : B₂.ncard ≤ hyperBranchDecompWidth P D :=
        D.cost_cutSet_le (fun S => (hyperMiddleSet P S).ncard) hy₂.symm
      have hle3 : B₃.ncard ≤ hyperBranchDecompWidth P D :=
        D.cost_cutSet_le (fun S => (hyperMiddleSet P S).ncard) hy₃.symm
      omega

/-- **Claim 2.1 (consequence for every finite simple graph `G`)**:
`hypergraphBranchwidth G.toUniformHypergraph ≤ ⌈2|V(G)|/3⌉`. -/
theorem branchwidth_simpleGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hypergraphBranchwidth G.toUniformHypergraph ≤ (2 * Fintype.card V + 2) / 3 := by
  classical
  set n := Fintype.card V
  by_cases hn : n < 3
  · have hcard : G.toUniformHypergraph.edges.card ≤ 1 := by
      have hle := G.toUniformHypergraph.card_edges_le
      have hc : n.choose 2 ≤ 1 := by
        interval_cases n <;> decide
      exact hle.trans hc
    rw [hypergraphBranchwidth_eq_zero_of_card_le_one _ hcard]
    exact Nat.zero_le _
  · push Not at hn
    let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := G.comap e.symm
    have hsub : G'.toUniformHypergraph.edges ⊆
        (SimpleGraph.completeGraph (Fin n)).toUniformHypergraph.edges := by
      intro s hs
      rw [SimpleGraph.mem_toUniformHypergraph_edges] at hs ⊢
      refine ⟨fun x hx y hy hxy => hxy, hs.card_eq⟩
    have hle_fin : hypergraphBranchwidth G'.toUniformHypergraph ≤ (2 * n + 2) / 3 :=
      (hypergraphBranchwidth_mono hsub).trans (branchwidth_completeGraph_le hn)
    have heq : hypergraphBranchwidth G.toUniformHypergraph =
        hypergraphBranchwidth G'.toUniformHypergraph := by
      let edgeEquiv : {s : Finset V // s ∈ G.toUniformHypergraph.edges} ≃
          {s : Finset (Fin n) // s ∈ G'.toUniformHypergraph.edges} :=
        { toFun := fun s => ⟨s.1.map e.toEmbedding, by
            rw [SimpleGraph.mem_toUniformHypergraph_edges]
            have hs := SimpleGraph.mem_toUniformHypergraph_edges.mp s.2
            refine ⟨fun x hx y hy hxy => ?_, by simpa using hs.card_eq⟩
            simp only [Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding] at hx hy
            rcases hx with ⟨a, ha, rfl⟩
            rcases hy with ⟨b, hb, rfl⟩
            have hab : a ≠ b := fun h => hxy (congrArg e h)
            change G.Adj (e.symm (e a)) (e.symm (e b))
            simpa using hs.1 ha hb hab⟩
          invFun := fun s => ⟨s.1.map e.symm.toEmbedding, by
            rw [SimpleGraph.mem_toUniformHypergraph_edges]
            have hs := SimpleGraph.mem_toUniformHypergraph_edges.mp s.2
            refine ⟨fun x hx y hy hxy => ?_, by simpa using hs.card_eq⟩
            simp only [Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding] at hx hy
            rcases hx with ⟨a, ha, rfl⟩
            rcases hy with ⟨b, hb, rfl⟩
            have hab : a ≠ b := fun h => hxy (congrArg e.symm h)
            exact hs.1 ha hb hab⟩
          left_inv := fun s => Subtype.ext (by
            ext x
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
              Equiv.symm_apply_apply, exists_eq_right])
          right_inv := fun s => Subtype.ext (by
            ext x
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
              Equiv.apply_symm_apply, exists_eq_right]) }
      have hmid_eq : ∀ S : Set {s : Finset V // s ∈ G.toUniformHypergraph.edges},
          (hyperMiddleSet G.toUniformHypergraph S).ncard =
            (hyperMiddleSet G'.toUniformHypergraph (edgeEquiv '' S)).ncard := by
        intro S
        have himg : e '' hyperMiddleSet G.toUniformHypergraph S =
            hyperMiddleSet G'.toUniformHypergraph (edgeEquiv '' S) := by
          ext y
          constructor
          · rintro ⟨x, ⟨⟨s₁, hs₁, hx₁⟩, ⟨s₂, hs₂, hx₂⟩⟩, rfl⟩
            refine ⟨⟨edgeEquiv s₁, Set.mem_image_of_mem _ hs₁, ?_⟩,
              ⟨edgeEquiv s₂, fun hm => ?_, ?_⟩⟩
            · exact Finset.mem_map.mpr ⟨x, hx₁, rfl⟩
            · rcases hm with ⟨s', hs', heq'⟩
              exact hs₂ (edgeEquiv.injective heq' ▸ hs')
            · exact Finset.mem_map.mpr ⟨x, hx₂, rfl⟩
          · rintro ⟨⟨s₁, ⟨t₁, ht₁, rfl⟩, hy₁⟩, ⟨s₂, hs₂, hy₂⟩⟩
            refine ⟨e.symm y, ⟨⟨t₁, ht₁, ?_⟩, ⟨edgeEquiv.symm s₂, ?_, ?_⟩⟩, e.apply_symm_apply y⟩
            · rcases Finset.mem_map.mp hy₁ with ⟨a, ha, rfl⟩
              simpa using ha
            · intro hm
              exact hs₂ ⟨edgeEquiv.symm s₂, hm, edgeEquiv.apply_symm_apply s₂⟩
            · exact Finset.mem_map.mpr ⟨y, hy₂, rfl⟩
        rw [← himg, Set.ncard_image_of_injective _ e.injective]
      have hset_eq :
          {w : ℕ | ∃ (m : ℕ) (D : HypergraphBranchDecomp G.toUniformHypergraph (Fin m)),
            hyperBranchDecompWidth G.toUniformHypergraph D = w} =
          {w : ℕ | ∃ (m : ℕ) (D : HypergraphBranchDecomp G'.toUniformHypergraph (Fin m)),
            hyperBranchDecompWidth G'.toUniformHypergraph D = w} := by
        ext w
        constructor
        · rintro ⟨m, D, rfl⟩
          let D' : HypergraphBranchDecomp G'.toUniformHypergraph (Fin m) :=
            { tree := D.tree
              isTree := D.isTree
              degree_le_three := D.degree_le_three
              leaf := edgeEquiv.symm.trans D.leaf
              internal_deg_three := D.internal_deg_three }
          refine ⟨m, D', ?_⟩
          refine le_antisymm ?_ ?_
          · refine D'.costWidth_le_iff.mpr fun u v huv => ?_
            have hcut : D'.cutSet u v = edgeEquiv '' D.cutSet u v := by
              ext s
              simp only [SocketTree.mem_cutSet_iff, Set.mem_image, D',
                Equiv.trans_apply]
              constructor
              · intro hs; exact ⟨edgeEquiv.symm s, hs, edgeEquiv.apply_symm_apply s⟩
              · rintro ⟨t, ht, rfl⟩; simpa using ht
            rw [hcut, ← hmid_eq]
            exact D.cost_cutSet_le
              (fun S => (hyperMiddleSet G.toUniformHypergraph S).ncard) huv
          · refine D.costWidth_le_iff.mpr fun u v huv => ?_
            have hcut : D'.cutSet u v = edgeEquiv '' D.cutSet u v := by
              ext s
              simp only [SocketTree.mem_cutSet_iff, Set.mem_image, D',
                Equiv.trans_apply]
              constructor
              · intro hs; exact ⟨edgeEquiv.symm s, hs, edgeEquiv.apply_symm_apply s⟩
              · rintro ⟨t, ht, rfl⟩; simpa using ht
            rw [hmid_eq, ← hcut]
            exact D'.cost_cutSet_le
              (fun S => (hyperMiddleSet G'.toUniformHypergraph S).ncard) huv
        · rintro ⟨m, D', rfl⟩
          let D : HypergraphBranchDecomp G.toUniformHypergraph (Fin m) :=
            { tree := D'.tree
              isTree := D'.isTree
              degree_le_three := D'.degree_le_three
              leaf := edgeEquiv.trans D'.leaf
              internal_deg_three := D'.internal_deg_three }
          refine ⟨m, D, ?_⟩
          refine le_antisymm ?_ ?_
          · refine D.costWidth_le_iff.mpr fun u v huv => ?_
            have hcut : D'.cutSet u v = edgeEquiv '' D.cutSet u v := by
              ext s
              simp only [SocketTree.mem_cutSet_iff, Set.mem_image, D,
                Equiv.trans_apply]
              constructor
              · intro hs; exact ⟨edgeEquiv.symm s, by simpa using hs, edgeEquiv.apply_symm_apply s⟩
              · rintro ⟨t, ht, rfl⟩; exact ht
            rw [hmid_eq, ← hcut]
            exact D'.cost_cutSet_le
              (fun S => (hyperMiddleSet G'.toUniformHypergraph S).ncard) huv
          · refine D'.costWidth_le_iff.mpr fun u v huv => ?_
            have hcut : D'.cutSet u v = edgeEquiv '' D.cutSet u v := by
              ext s
              simp only [SocketTree.mem_cutSet_iff, Set.mem_image, D,
                Equiv.trans_apply]
              constructor
              · intro hs; exact ⟨edgeEquiv.symm s, by simpa using hs, edgeEquiv.apply_symm_apply s⟩
              · rintro ⟨t, ht, rfl⟩; exact ht
            rw [hcut, ← hmid_eq]
            exact D.cost_cutSet_le
              (fun S => (hyperMiddleSet G.toUniformHypergraph S).ncard) huv
      rw [hypergraphBranchwidth_eq_sInf, hypergraphBranchwidth_eq_sInf, hset_eq]
    rw [heq]
    exact hle_fin

end Papers.toc_v018a016

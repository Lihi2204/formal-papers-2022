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

public import Papers.toc_v018a016.HomFormBase

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for `P`-Linear Forms via Branchwidth (§5.3, Lemma 5.6 & Theorem 1.1(2))

This module completes the proof of Lemma 5.6 (and Theorem 1.1(2)) of Per Austrin, Petteri Kaski,
and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Zero-branchwidth case (`lemma_5_6_homForm_bw_zero`)**: pairwise-disjoint edges are evaluated
  in `O(n ^ k)` operations via one constant-`1` core vertex per edge.
* **Stage-2 degree-1 lift (`homLiftMap`, `homLiftRealization`, `paddedHomFormOfLift`)**: restores
  degree-1 vertices outside the Kronecker power at cost `O(n ^ k)` with zero logarithmic overhead.
* **Lemma 5.6 (`lemma_5_6_homForm`, `lemma_5_6_graph`)**: for any fixed `k`-uniform hypergraph
  `P` (`k ≥ 1`, `P.edges.Nonempty`) and every `ε > 0`, `homFormMap F P n` is evaluated in
  `O(n ^ k + n ^ (bw(P) * (ω + ε) / 2))` operations (and cost), specializing to
  `O(n ^ 2 + n ^ (bw(G) * (ω + ε) / 2))` for finite simple graphs `G`.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Local tree-folding and sub-boundary helpers -/

/-- Left-fold a nonempty list of binary trees into a single binary tree. -/
private def foldNonemptyTrees {α : Type*} : (l : List (BinTree α)) → l ≠ [] → BinTree α
  | [], h => absurd rfl h
  | t :: rest, _ => rest.foldl BinTree.node t

private theorem treeLeaves_foldl_node {α : Type*} (acc : BinTree α) (ts : List (BinTree α)) :
    treeLeaves (ts.foldl BinTree.node acc) = treeLeaves acc ++ ts.flatMap treeLeaves := by
  induction ts generalizing acc with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, treeLeaves_node, List.append_assoc]

private theorem treeLeaves_foldNonemptyTrees {α : Type*} (l : List (BinTree α)) (hl : l ≠ []) :
    treeLeaves (foldNonemptyTrees l hl) = l.flatMap treeLeaves := by
  cases l with
  | nil => exact absurd rfl hl
  | cons t rest => exact treeLeaves_foldl_node t rest

private theorem hom_subBoundary_union_subset {F : Type*} (D : HyperTensorNetwork.{0} F)
    (S₁ S₂ : Finset D.V) :
    D.subBoundary (S₁ ∪ S₂) ⊆ D.subBoundary S₁ ∪ D.subBoundary S₂ := by
  classical
  intro m hm
  rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hout⟩
  rcases Finset.mem_union.mp hu with h1 | h2
  · refine Finset.mem_union_left _ ((D.mem_subBoundary_iff _ m).mpr ⟨⟨u, h1, hinc⟩, ?_⟩)
    rcases hout with hbd | ⟨u', hu', hinc'⟩
    · exact Or.inl hbd
    · exact Or.inr ⟨u', fun h => hu' (Finset.mem_union_left _ h), hinc'⟩
  · refine Finset.mem_union_right _ ((D.mem_subBoundary_iff _ m).mpr ⟨⟨u, h2, hinc⟩, ?_⟩)
    rcases hout with hbd | ⟨u', hu', hinc'⟩
    · exact Or.inl hbd
    · exact Or.inr ⟨u', fun h => hu' (Finset.mem_union_right _ h), hinc'⟩

/-! ### Branchwidth-zero case (`bw(P) = 0`) -/

/-- When `hypergraphBranchwidth P = 0`, all edges of `P` are pairwise disjoint, so `homFormMap`
is constant `1` and admits a direct exact realization with `execTreeCost ≤ n ^ k` and
`execTreeOpCount ≤ 2 * |E(P)| * n ^ k` (zero logarithmic factor). -/
theorem lemma_5_6_homForm_bw_zero (F : Type*) [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hk : 0 < k) (hP : P.edges.Nonempty)
    (hbw : hypergraphBranchwidth P = 0) :
    ∀ n : ℕ, (hn : 0 < n) →
      ∃ (Q : PaddedRealization (homFormMap F P hk hP n hn))
        (t : BinTree (Q.real.attach 0).V),
        (Q.real.attach 0).IsLoopless ∧
        (Q.real.attach 0).IsExecTree t ∧
        Q.real.cost ≤ n ^ k ∧
        (Q.real.attach 0).execTreeCost t ≤ n ^ k ∧
        (Q.real.attach 0).execTreeOpCount t ≤ 2 * P.edges.card * n ^ k ∧
        (Q.real.attach 0).execTreeArithOpCount t ≤ 2 * P.edges.card * n ^ k := by
  classical
  obtain ⟨T₀, hpart, hw⟩ := exists_opt_branchTree P hP
  have hdisj : ∀ (idx₁ idx₂ : Fin P.edges.card) (v : V),
      v ∈ (homFormEdgeEquiv P idx₁).1 → v ∈ (homFormEdgeEquiv P idx₂).1 → idx₁ = idx₂ := by
    intro idx₁ idx₂ v hv1 hv2
    by_contra hne
    obtain ⟨q, hq⟩ := TreeNode.exists_leaf_of_mem ((mem_treeLeaves_iff_mem_leafSet T₀ idx₁).mpr
      (by rw [hpart.2]; trivial))
    have hmem : v ∈ treeCrossSet P T₀ q := by
      rw [treeCrossSet_of_classify_inr hq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1, idx₂, Ne.symm hne, hv2⟩
    have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
    have hle := hw q
    omega
  intro n hn
  let A := homFormMap F P hk hP n hn
  let core : HyperTensorNetwork.{0} F :=
    { V := Fin P.edges.card
      E := Σ idx : Fin P.edges.card, {v : V // v ∈ (homFormEdgeEquiv P idx).1}
      fintypeV := inferInstance
      decEqV := inferInstance
      fintypeE := inferInstance
      decEqE := inferInstance
      inc := fun idx m => idx = m.1
      decInc := fun _ _ => inferInstance
      boundary := fun _ => True
      decBoundary := fun _ => inferInstance
      nondeg := fun m => ⟨m.1, rfl⟩
      idx := fun _ => Fin n
      fintypeIdx := fun _ => inferInstance
      decEqIdx := fun _ => inferInstance
      nonemptyIdx := fun _ => ⟨⟨0, hn⟩⟩
      tensor := fun _ _ => 1 }
  let R : Realization A :=
    { core := core
      boundaryEquiv :=
        { toFun := fun ⟨m, _⟩ => .inl m
          invFun := fun m => match m with | .inl q => ⟨q, True.intro⟩ | .inr mo => mo.elim
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun m => by cases m with | inl _ => rfl | inr mo => exact mo.elim }
      idxEquiv := fun _ => Equiv.refl _
      value_eq := fun x => by
        have hcore1 : ∀ y, core.value y = 1 := fun y => by
          let _ := core.fintypeE; let _ := core.decEqE
          let _ := core.decBoundary; let _ := core.fintypeIdx
          rw [core.value_eq_sum_prod]
          have hsub : Subsingleton (Position core.InternalMode (fun e => core.idx e.1)) :=
            ⟨fun f g => funext fun ⟨_, hm⟩ => False.elim (hm True.intro)⟩
          have huniq : Unique (Position core.InternalMode (fun e => core.idx e.1)) :=
            { default := fun ⟨_, hm⟩ => False.elim (hm True.intro)
              uniq := fun _ => Subsingleton.elim _ _ }
          rw [Fintype.sum_unique]
          exact Finset.prod_eq_one fun _ _ => rfl
        rw [hcore1]
        let j : ∀ idx : Fin P.edges.card,
            Position {v : V // v ∈ (homFormEdgeEquiv P idx).1} (fun _ => Fin n) :=
          fun idx v => x (.inl ⟨idx, v⟩)
        let j' : Position PEmpty.{1} (fun m => m.elim) := fun m => m.elim
        have hx : x = A.combinePos j j' := by
          funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
        have hhat := hatTensor_homFormMap (F := F) P hk hP n hn j j'
        rw [← hx] at hhat
        rw [hhat]
        have hEx : ∃ σ : V → Fin n, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}), j idx v = σ v.1 := by
          refine ⟨fun v => if h : ∃ idx : Fin P.edges.card, v ∈ (homFormEdgeEquiv P idx).1
              then j h.choose ⟨v, h.choose_spec⟩ else ⟨0, hn⟩, fun idx v => ?_⟩
          have hv : ∃ idx' : Fin P.edges.card, v.1 ∈ (homFormEdgeEquiv P idx').1 := ⟨idx, v.2⟩
          dsimp only
          rw [dite_eq_left hv]
          have hEq : hv.choose = idx := hdisj hv.choose idx v.1 hv.choose_spec v.2
          have hgen : ∀ (idx' : Fin P.edges.card) (hv' : v.1 ∈ (homFormEdgeEquiv P idx').1),
              idx' = idx → j idx v = j idx' ⟨v.1, hv'⟩ := by
            rintro idx' hv' rfl; rfl
          exact hgen hv.choose hv.choose_spec hEq
        exact (ite_eq_left_iff.mpr fun h => absurd hEx h).symm }
  let D := R.attach 0
  let _ := D.fintypeV; let _ := D.decEqV; let _ := D.fintypeE
  let _ := D.decEqE; let _ := D.decInc
  let vL (idx : Fin P.edges.card) : D.V := Sum.inl idx
  let vR (idx : Fin P.edges.card) : D.V := Sum.inr idx
  have hbd_D : ∀ m : D.E, ¬ D.boundary m := fun m h => by
    rcases h with ⟨_, mo, _⟩
    exact mo.elim
  have hinc_sock : ∀ (idx : Fin P.edges.card) (m : D.E), D.inc (vR idx) m ↔ m.1 = idx :=
    fun idx m => by
      let idx' : Fin A.arity := idx
      refine (R.isInputMode_iff (k := idx') (e := (m : R.core.E))).trans ?_
      constructor
      · rintro ⟨_, v, hEq⟩; exact (Sigma.mk.inj_iff.mp (Sum.inl.inj hEq)).1
      · rcases m with ⟨idx'', v⟩
        intro hEq; dsimp only at hEq; subst hEq
        exact ⟨True.intro, v, rfl⟩
  have hll : D.IsLoopless := by
    intro m hloop
    have hcard1 := hloop.2
    have hne : vL m.1 ≠ vR m.1 := by intro h; cases h
    have hsub : ({vL m.1, vR m.1} : Finset D.V) ⊆
        Finset.univ.filter fun u => D.inc u m :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hinc_sock m.1 m).mpr rfl⟩))
    have hcard1' : (Finset.univ.filter fun u => D.inc u m).card = 1 := by convert hcard1
    have h2' := (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
    omega
  let pairT (idx : Fin P.edges.card) : BinTree D.V :=
    .node (.leaf (vL idx)) (.leaf (vR idx))
  have hsubB_pair : ∀ idx : Fin P.edges.card, D.subBoundary (treeFinset (pairT idx)) = ∅ := by
    intro idx
    ext m
    simp only [Finset.notMem_empty, iff_false]
    intro hm
    rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hbd | ⟨u', hu', hinc'⟩⟩
    · exact hbd_D m hbd
    · rw [treeFinset_node, treeFinset_leaf, treeFinset_leaf, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_singleton] at hu hu'
      push Not at hu'
      have hm1 : m.1 = idx := by
        rcases hu with rfl | rfl
        · exact hinc.symm
        · exact (hinc_sock idx m).mp hinc
      cases u' with
      | inl idx' => have : idx' = idx := hinc'.trans hm1; exact hu'.1 (congrArg vL this)
      | inr idx' =>
        have : idx' = idx := ((hinc_sock idx' m).mp hinc').symm.trans hm1
        exact hu'.2 (congrArg vR this)
  have hpair_cost : ∀ idx : Fin P.edges.card,
      D.execTreeCost (pairT idx) ≤ n ^ k ∧ D.execTreeOpCount (pairT idx) ≤ n ^ k := fun idx => by
    have hnode : D.nodeCost (.leaf (vL idx)) (.leaf (vR idx)) ≤ n ^ k := by
      rw [D.nodeCost_eq_prod]
      have hsub : D.subBoundary (treeFinset (.leaf (vL idx))) ∪
          D.subBoundary (treeFinset (.leaf (vR idx))) ⊆
          Finset.univ.image fun v : {v : V // v ∈ (homFormEdgeEquiv P idx).1} =>
            (⟨idx, v⟩ : D.E) := by
        intro m hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · rcases (D.mem_subBoundary_iff _ m).mp h1 with ⟨⟨u, hu, hinc⟩, _⟩
          rw [treeFinset_leaf, Finset.mem_singleton] at hu; subst hu
          rcases m with ⟨idx', v⟩
          have : idx = idx' := hinc; subst this
          exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
        · rcases (D.mem_subBoundary_iff _ m).mp h2 with ⟨⟨u, hu, hinc⟩, _⟩
          rw [treeFinset_leaf, Finset.mem_singleton] at hu; subst hu
          rcases m with ⟨idx', v⟩
          have : idx' = idx := (hinc_sock idx _).mp hinc; subst this
          exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      have h1 := Finset.prod_le_prod_of_subset_of_one_le hsub fun m _ _ =>
        Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
      have h2 : (∏ m ∈ Finset.univ.image (fun v : {v : V // v ∈ (homFormEdgeEquiv P idx).1} =>
          (⟨idx, v⟩ : D.E)), @Fintype.card _ (D.fintypeIdx m)) = n ^ k := by
        rw [Finset.prod_image (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)]
        have hcardk : Fintype.card {v : V // v ∈ (homFormEdgeEquiv P idx).1} = k := by
          simpa [Fintype.card_coe] using
            P.edge_card (homFormEdgeEquiv P idx).1 (homFormEdgeEquiv P idx).2
        change (∏ _v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}, Fintype.card (Fin n)) = n ^ k
        rw [Finset.prod_congr rfl fun _ _ => Fintype.card_fin n, Finset.prod_const,
          Finset.card_univ, hcardk]
      exact h1.trans_eq h2
    refine ⟨?_, ?_⟩
    · rw [D.execTreeCost_node, D.execTreeCost_leaf, D.execTreeCost_leaf]
      exact max_le hnode (max_le (Nat.zero_le _) (Nat.zero_le _))
    · rw [D.execTreeOpCount_node, D.execTreeOpCount_leaf, D.execTreeOpCount_leaf]
      omega
  have hlist_ne : (List.finRange P.edges.card).map pairT ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_finRange ⟨0, Finset.card_pos.mpr hP⟩))
  let t : BinTree D.V := foldNonemptyTrees ((List.finRange P.edges.card).map pairT) hlist_ne
  have hfold_empty : ∀ (acc : BinTree D.V) (ts : List (BinTree D.V)),
      D.subBoundary (treeFinset acc) = ∅ →
      (∀ u ∈ ts, D.subBoundary (treeFinset u) = ∅) →
      D.execTreeCost acc ≤ n ^ k →
      (∀ u ∈ ts, D.execTreeCost u ≤ n ^ k) →
      D.subBoundary (treeFinset (ts.foldl BinTree.node acc)) = ∅ ∧
      D.execTreeCost (ts.foldl BinTree.node acc) ≤ n ^ k ∧
      D.execTreeOpCount (ts.foldl BinTree.node acc) ≤
        D.execTreeOpCount acc + (ts.map D.execTreeOpCount).sum + ts.length := by
    intro acc ts
    induction ts generalizing acc with
    | nil =>
      intro hsb _ hca _
      exact ⟨hsb, hca, by simp⟩
    | cons u rest ih =>
      intro hsb hts hca htc
      have hsb_u := hts u (List.mem_cons_self ..)
      have hsub_un : D.subBoundary (treeFinset (.node acc u)) = ∅ := by
        rw [treeFinset_node, ← Finset.subset_empty]
        exact (hom_subBoundary_union_subset D _ _).trans (by rw [hsb, hsb_u, Finset.union_empty])
      have hnode1 : D.nodeCost acc u = 1 := by
        rw [D.nodeCost_eq_prod, hsb, hsb_u, Finset.union_empty, Finset.prod_empty]
      have hca' : D.execTreeCost (.node acc u) ≤ n ^ k := by
        rw [D.execTreeCost_node, hnode1]
        exact max_le (Nat.one_le_pow k n hn) (max_le hca (htc u (List.mem_cons_self ..)))
      obtain ⟨h1, h2, h3⟩ := ih (.node acc u) hsub_un
        (fun w hw => hts w (List.mem_cons_of_mem _ hw)) hca'
        (fun w hw => htc w (List.mem_cons_of_mem _ hw))
      refine ⟨h1, h2, ?_⟩
      rw [D.execTreeOpCount_node, hnode1] at h3
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hcost_op : D.execTreeCost t ≤ n ^ k ∧
      D.execTreeOpCount t ≤ 2 * P.edges.card * n ^ k := by
    have hrec : ∀ (l : List (Fin P.edges.card)) (hl : l.map pairT ≠ []),
        D.execTreeCost (foldNonemptyTrees (l.map pairT) hl) ≤ n ^ k ∧
        D.execTreeOpCount (foldNonemptyTrees (l.map pairT) hl) ≤ 2 * l.length * n ^ k := by
      intro l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons idx rest =>
        change D.execTreeCost (List.foldl BinTree.node (pairT idx) (rest.map pairT)) ≤ n ^ k ∧
          D.execTreeOpCount (List.foldl BinTree.node (pairT idx) (rest.map pairT)) ≤
            2 * (idx :: rest).length * n ^ k
        obtain ⟨_, hc, ho⟩ := hfold_empty (pairT idx) (rest.map pairT)
          (hsubB_pair idx)
          (fun u hu => by rcases List.mem_map.mp hu with ⟨i, _, rfl⟩; exact hsubB_pair i)
          (hpair_cost idx).1
          (fun u hu => by rcases List.mem_map.mp hu with ⟨i, _, rfl⟩; exact (hpair_cost i).1)
        refine ⟨hc, ?_⟩
        have hsum_le : ∀ r : List (Fin P.edges.card),
            ((r.map pairT).map D.execTreeOpCount).sum ≤ r.length * n ^ k := by
          intro r
          induction r with
          | nil => simp
          | cons j r' ih' =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hj := (hpair_cost j).2
            nlinarith
        have hlen_le : rest.length ≤ rest.length * n ^ k :=
          Nat.le_mul_of_pos_right _ (pow_pos hn k)
        have hidx_le := (hpair_cost idx).2
        have hrest_le := hsum_le rest
        simp only [List.length_map, List.length_cons] at ho ⊢
        nlinarith
    have := hrec (List.finRange P.edges.card) hlist_ne
    simpa [t, List.length_finRange] using this
  have ht_exec : D.IsExecTree t := by
    have hnd : (treeLeaves t).Nodup := by
      dsimp only [t]
      rw [treeLeaves_foldNonemptyTrees, List.nodup_flatMap]
      refine ⟨fun tr htr => ?_, ?_⟩
      · rcases List.mem_map.mp htr with ⟨idx, _, rfl⟩
        dsimp only [pairT]
        rw [treeLeaves_node, treeLeaves_leaf, treeLeaves_leaf, List.singleton_append,
          List.nodup_cons, List.mem_singleton]
        exact ⟨(fun h => by cases h), List.nodup_singleton _⟩
      · have hpw : (List.finRange P.edges.card).Pairwise (· ≠ ·) := List.nodup_finRange _
        refine (List.pairwise_map.mpr (hpw.imp fun {a b} hab => ?_))
        intro u ha hb
        simp only [pairT, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          List.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with hEq | hEq
        · exact hab (Sum.inl.inj hEq)
        · cases hEq
        · cases hEq
        · exact hab (Sum.inr.inj hEq)
    refine ⟨hnd, ?_⟩
    ext u
    simp only [Set.mem_univ, iff_true, ← mem_treeLeaves_iff_mem_leafSet]
    dsimp only [t]
    rw [treeLeaves_foldNonemptyTrees, List.mem_flatMap]
    cases u with
    | inl idx =>
      refine ⟨pairT idx, List.mem_map_of_mem (List.mem_finRange idx), ?_⟩
      exact List.mem_append_left _ (List.mem_singleton_self _)
    | inr idx =>
      let idx' : Fin P.edges.card := idx
      refine ⟨pairT idx', List.mem_map_of_mem (List.mem_finRange idx'), ?_⟩
      exact List.mem_append_right _ (List.mem_singleton_self _)
  let Q : PaddedRealization A :=
    { padded := A
      arity_eq := rfl
      inEmbed := fun _ => Function.Embedding.refl _
      outEmbed := Function.Embedding.refl _
      real := R
      hatTensor_eq := fun _ _ => rfl }
  refine ⟨Q, t, hll, ht_exec,
    (HyperTensorNetwork.netCost_le_execTreeCost hll ht_exec).trans hcost_op.1,
    hcost_op.1, hcost_op.2, (D.execTreeArithOpCount_le_execTreeOpCount t).trans hcost_op.2⟩

/-! ### Stage-2 lift: attaching degree-1 vertices outside the Kronecker power -/

/-- Degree-1 vertices of edge `idx` of `P`: vertices appearing in edge `idx` and in no other edge.
-/
@[expose] noncomputable def leafOwnSet {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (idx : Fin P.edges.card) : Finset V :=
  (homFormEdgeEquiv P idx).1 \ leafCrossSet P idx

/-- Input mode type of socket `idx` in `homLiftMap`. -/
abbrev HomLiftInMode {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (q : ℕ) (idx : Fin P.edges.card) : Type :=
  (Option {v : V // v ∈ leafCrossSet P idx} × ULift.{0} (Fin q)) ⊕
    {v : V // v ∈ leafOwnSet P idx}

/-- Index type family for `homLiftMap`. -/
@[expose] def homLiftInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (c q n : ℕ) (idx : Fin P.edges.card)
    (m : HomLiftInMode P q idx) : Type :=
  match m with
  | .inl (o, _) => homCrossInIdx P c idx o
  | .inr _ => Fin n

/-- Finiteness of input index sets for `homLiftMap`. -/
scoped instance instFintypeHomLiftInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (c q n : ℕ) :
    ∀ idx m, Fintype (homLiftInIdx P c q n idx m)
  | idx, .inl (o, _) => instFintypeHomCrossInIdx P c idx o
  | _, .inr _ => inferInstanceAs (Fintype (Fin n))

/-- Decidable equality on input index sets for `homLiftMap`. -/
scoped instance instDecEqHomLiftInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (c q n : ℕ) :
    ∀ idx m, DecidableEq (homLiftInIdx P c q n idx m)
  | idx, .inl (o, _) => instDecEqHomCrossInIdx P c idx o
  | _, .inr _ => inferInstanceAs (DecidableEq (Fin n))

theorem nonemptyHomLiftInIdx {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) {c q n : ℕ} (hc : 0 < c) (hn : 0 < n) :
    ∀ idx m, Nonempty (homLiftInIdx P c q n idx m)
  | idx, .inl (o, _) => nonemptyHomCrossInIdx P hc idx o
  | _, .inr _ => ⟨⟨0, hn⟩⟩

/-- Lifted map adding each edge's degree-1 modes (of cardinality `n`) alongside the `q`-th
Kronecker power of `homCrossMap`. -/
@[expose] noncomputable def homLiftMap (F : Type*) [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hP : P.edges.Nonempty)
    {c q n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 0 < n) : SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ P.edges.card (Finset.card_pos.mpr hP)
    (HomLiftInMode P q) inferInstance inferInstance (fun _ => ⟨.inl (none, ⟨⟨0, hq⟩⟩)⟩)
    PEmpty.{1} inferInstance inferInstance
    (homLiftInIdx P c q n) (instFintypeHomLiftInIdx P c q n) (instDecEqHomLiftInIdx P c q n)
    (nonemptyHomLiftInIdx P hc hn)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    fun j _ =>
      ((homCrossMap F P hP c hc).kronPow q hq).hatTensor
        (((homCrossMap F P hP c hc).kronPow q hq).combinePos
          (fun idx p => j idx (.inl p)) (fun e => e.1.elim))

theorem hatTensor_homLiftMap {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} (hP : P.edges.Nonempty)
    {c q n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 0 < n)
    (j : ∀ idx : Fin P.edges.card, Position (HomLiftInMode P q idx) (homLiftInIdx P c q n idx))
    (j' : Position PEmpty.{1} (fun e => e.elim)) :
    (homLiftMap F P hP hc hq hn).hatTensor ((homLiftMap F P hP hc hq hn).combinePos j j') =
      ((homCrossMap F P hP c hc).kronPow q hq).hatTensor
        (((homCrossMap F P hP c hc).kronPow q hq).combinePos
          (fun idx p => j idx (.inl p)) (fun e => e.1.elim)) := by
  let _ : ∀ idx, Nonempty (HomLiftInMode P q idx) := fun _ => ⟨.inl (none, ⟨⟨0, hq⟩⟩)⟩
  let _ := nonemptyHomLiftInIdx P (q := q) hc hn
  let _ : ∀ e : PEmpty.{1}, Fintype e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, DecidableEq e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, Nonempty e.elim := fun e => e.elim
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- Stage-2 realization of `homLiftMap`: attaches one constant-`1` vertex `.inr idx` per edge to
absorb the degree-1 modes of socket `idx`. -/
@[expose] noncomputable def homLiftRealization {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} (hP : P.edges.Nonempty)
    {c q n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 0 < n)
    (Rq : Realization ((homCrossMap F P hP c hc).kronPow q hq)) :
    Realization (homLiftMap F P hP hc hq hn) :=
  let _ := Rq.core.fintypeV; let _ := Rq.core.decEqV
  let _ := Rq.core.fintypeE; let _ := Rq.core.decEqE
  let core : HyperTensorNetwork.{0} F :=
    { V := Rq.core.V ⊕ Fin P.edges.card
      E := Rq.core.E ⊕ (Σ idx : Fin P.edges.card, {v : V // v ∈ leafOwnSet P idx})
      fintypeV := inferInstance
      decEqV := inferInstance
      fintypeE := inferInstance
      decEqE := inferInstance
      inc := fun u m =>
        match u, m with
        | .inl v, .inl e => Rq.core.inc v e
        | .inr idx, .inr ⟨idx', _⟩ => idx = idx'
        | _, _ => False
      decInc := fun u m => by
        cases u <;> cases m
        · exact Rq.core.decInc _ _
        · exact inferInstanceAs (Decidable False)
        · exact inferInstanceAs (Decidable False)
        · exact inferInstance
      boundary := fun m => match m with | .inl e => Rq.core.boundary e | .inr _ => True
      decBoundary := fun m => by
        cases m with
        | inl e => exact Rq.core.decBoundary e
        | inr _ => exact inferInstanceAs (Decidable True)
      nondeg := fun m => by
        cases m with
        | inl e => let ⟨v, hv⟩ := Rq.core.nondeg e; exact ⟨.inl v, hv⟩
        | inr q' => exact ⟨.inr q'.1, rfl⟩
      idx := fun m => match m with | .inl e => Rq.core.idx e | .inr _ => Fin n
      fintypeIdx := fun m => by
        cases m with | inl e => exact Rq.core.fintypeIdx e | inr _ => exact inferInstance
      decEqIdx := fun m => by
        cases m with | inl e => exact Rq.core.decEqIdx e | inr _ => exact inferInstance
      nonemptyIdx := fun m => by
        cases m with | inl e => exact Rq.core.nonemptyIdx e | inr _ => exact ⟨⟨0, hn⟩⟩
      tensor := fun u x =>
        match u with
        | .inl v => Rq.core.tensor v fun e => x ⟨.inl e.1, e.2⟩
        | .inr _ => 1 }
  let bEquiv : core.BoundaryMode ≃ (homLiftMap F P hP hc hq hn).AllModes :=
    { toFun := fun ⟨m, hm⟩ =>
        match m, hm with
        | .inl e, hm =>
          match Rq.boundaryEquiv ⟨e, hm⟩ with
          | .inl ⟨idx, p⟩ => .inl ⟨idx, .inl p⟩
          | .inr mo => mo.1.elim
        | .inr ⟨idx, v⟩, _ => .inl ⟨idx, .inr v⟩
      invFun := fun a =>
        match a with
        | .inl ⟨idx, .inl p⟩ =>
          let b := Rq.boundaryEquiv.symm (.inl ⟨idx, p⟩)
          ⟨.inl b.1, b.2⟩
        | .inl ⟨idx, .inr v⟩ => ⟨.inr ⟨idx, v⟩, True.intro⟩
        | .inr mo => mo.elim
      left_inv := fun ⟨m, hm⟩ => by
        cases m with
        | inr _ => rfl
        | inl e =>
          dsimp only
          cases h : Rq.boundaryEquiv ⟨e, hm⟩ with
          | inr mo => exact mo.1.elim
          | inl p =>
            have hb : Rq.boundaryEquiv.symm (.inl p) = ⟨e, hm⟩ := by
              rw [← h, Equiv.symm_apply_apply]
            exact Subtype.ext (congrArg (fun b : Rq.core.BoundaryMode => Sum.inl b.1) hb)
      right_inv := fun a => by
        rcases a with ⟨idx, p | v⟩ | mo
        · dsimp only
          have h : Rq.boundaryEquiv (Rq.boundaryEquiv.symm (.inl ⟨idx, p⟩)) = .inl ⟨idx, p⟩ :=
            Equiv.apply_symm_apply _ _
          rw [h]
        · rfl
        · exact mo.elim }
  let iEquiv : ∀ b : core.BoundaryMode, core.idx b.1 ≃
      (homLiftMap F P hP hc hq hn).allIdx (bEquiv b) := fun ⟨m, hm⟩ =>
    match m, hm with
    | .inr ⟨_, _⟩, _ => Equiv.refl _
    | .inl e, hm =>
      (Rq.idxEquiv ⟨e, hm⟩).trans (Equiv.cast (by
        dsimp only [bEquiv, Equiv.coe_fn_mk]
        cases h : Rq.boundaryEquiv ⟨e, hm⟩ with
        | inr mo => exact mo.1.elim
        | inl p => rfl))
  { core := core
    boundaryEquiv := bEquiv
    idxEquiv := iEquiv
    value_eq := fun x => by
      let _ := core.fintypeE; let _ := core.decEqE
      let _ := core.decBoundary; let _ := core.fintypeIdx
      let _ := Rq.core.fintypeE; let _ := Rq.core.decEqE
      let _ := Rq.core.decBoundary; let _ := Rq.core.fintypeIdx
      rw [core.value_eq_sum_prod]
      let eInt : Position Rq.core.InternalMode (fun e => Rq.core.idx e.1) ≃
          Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun g ⟨m, hm⟩ =>
            match m, hm with
            | .inl e, hm => g ⟨e, hm⟩
            | .inr _, hm => False.elim (hm True.intro)
          invFun := fun g ⟨e, he⟩ => g ⟨.inl e, he⟩
          left_inv := fun _ => rfl
          right_inv := fun g => funext fun ⟨m, hm⟩ => by
            cases m with | inl _ => rfl | inr _ => exact False.elim (hm True.intro) }
      rw [← Fintype.sum_equiv eInt _ _ fun _ => rfl]
      let j : ∀ idx : Fin P.edges.card,
          Position (HomLiftInMode P q idx) (homLiftInIdx P c q n idx) :=
        fun idx o => x (.inl ⟨idx, o⟩)
      let j' : Position PEmpty.{1} (fun e => e.elim) := fun e => e.elim
      have hx : x = (homLiftMap F P hP hc hq hn).combinePos j j' := by
        funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
      let xq : Position ((homCrossMap F P hP c hc).kronPow q hq).AllModes
          ((homCrossMap F P hP c hc).kronPow q hq).allIdx :=
        ((homCrossMap F P hP c hc).kronPow q hq).combinePos
          (fun idx p => j idx (.inl p)) (fun e => e.1.elim)
      have hterm : ∀ g : Position Rq.core.InternalMode (fun e => Rq.core.idx e.1),
          (∏ u : core.V, core.tensor u (fun e => core.combinePos
            (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g) e.1)) =
          ∏ v : Rq.core.V, Rq.core.tensor v (fun e => Rq.core.combinePos
            (fun b => (Rq.idxEquiv b).symm (xq (Rq.boundaryEquiv b))) g e.1) := fun g => by
        change (∏ u : Rq.core.V ⊕ Fin P.edges.card, _) = _
        rw [Fintype.prod_sum_type, Finset.prod_eq_one (fun _ _ => rfl), mul_one]
        refine Finset.prod_congr rfl fun v _ =>
          congrArg (Rq.core.tensor v) (funext fun ⟨e, he⟩ => ?_)
        dsimp only
        by_cases hbd : Rq.core.boundary e
        · rw [core.combinePos_of_boundary _ _ (e := .inl e) hbd,
            Rq.core.combinePos_of_boundary _ _ (e := e) hbd]
          dsimp only [iEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.cast_apply]
          apply congrArg (Rq.idxEquiv ⟨e, hbd⟩).symm
          apply eq_of_heq
          refine (cast_heq _ _).trans ?_
          dsimp only [bEquiv, Equiv.coe_fn_mk]
          cases h : Rq.boundaryEquiv ⟨e, hbd⟩ with
          | inr mo => exact mo.1.elim
          | inl p => rfl
        · rw [core.combinePos_of_not_boundary _ _ (e := .inl e) hbd,
            Rq.core.combinePos_of_not_boundary _ _ (e := e) hbd]
          rfl
      rw [Finset.sum_congr rfl fun g _ => hterm g, ← Rq.core.value_eq_sum_prod, Rq.value_eq,
        hx, hatTensor_homLiftMap (F := F) hP hc hq hn j j'] }

/-- Leaf-substitution map on `BinTree` (`BinTree.bind`). -/
private def bindBinTree {α β : Type*} (f : α → BinTree β) : BinTree α → BinTree β
  | .leaf v => f v
  | .node l r => .node (bindBinTree f l) (bindBinTree f r)

/-- Stage-2 execution tree theorem: replacing each socket leaf in `tq` eliminates all degree-1
modes at cost `≤ c ^ k * n ^ k`, leaving all higher contraction costs identical to `tq`. -/
private theorem exists_homLift_execTree {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} (_hk : 0 < k) (hP : P.edges.Nonempty)
    {c q n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 0 < n) (hcq_le : c ^ q ≤ c * n)
    (Rq : Realization ((homCrossMap F P hP c hc).kronPow q hq))
    (hll_q : (Rq.attach 0).IsLoopless)
    (tq : BinTree (Rq.attach 0).V) (htq : (Rq.attach 0).IsExecTree tq) :
    let Rlift := homLiftRealization hP hc hq hn Rq
    let Dlift := Rlift.attach 0
    Dlift.IsLoopless ∧
    ∃ tL : BinTree Dlift.V, Dlift.IsExecTree tL ∧
      Dlift.execTreeCost tL ≤ max ((Rq.attach 0).execTreeCost tq) (c ^ k * n ^ k) ∧
      Dlift.execTreeOpCount tL ≤ (Rq.attach 0).execTreeOpCount tq +
        P.edges.card * (c ^ k * n ^ k) := by
  classical
  intro Rlift Dlift
  let Dq := Rq.attach 0
  let _ := Dlift.fintypeV; let _ := Dlift.decEqV; let _ := Dlift.fintypeE
  let _ := Dlift.decEqE; let _ := Dlift.decInc
  let _ := Dq.fintypeV; let _ := Dq.decEqV; let _ := Dq.fintypeE
  let _ := Dq.decEqE; let _ := Dq.decInc
  let embCore (u : Rq.core.V) : Dlift.V := Sum.inl (.inl u)
  let embOwn (idx : Fin P.edges.card) : Dlift.V := Sum.inl (.inr idx)
  let embSock (idx : Fin P.edges.card) : Dlift.V := Sum.inr idx
  let fRep : Dq.V → BinTree Dlift.V := fun v =>
    match v with
    | .inl u => .leaf (embCore u)
    | .inr idx => .node (.leaf (embSock idx)) (.leaf (embOwn idx))
  have hbd_Dq : ∀ e : Dq.E, ¬ Dq.boundary e := fun e h => by
    rcases h with ⟨_, mo, _⟩; exact mo.1.elim
  have hbd_Dl : ∀ m : Dlift.E, ¬ Dlift.boundary m := fun m h => by
    rcases h with ⟨_, mo, _⟩; exact mo.elim
  have hbd_lift : ∀ (e : Rq.core.E) (hbd : Rq.core.boundary e),
      Rlift.boundaryEquiv ⟨.inl e, hbd⟩ =
        match Rq.boundaryEquiv ⟨e, hbd⟩ with
        | .inl ⟨idx, p⟩ => .inl ⟨idx, .inl p⟩
        | .inr mo => mo.1.elim := fun _ _ => rfl
  have hinc_sock_inl : ∀ (idx : Fin P.edges.card) (e : Rq.core.E),
      Dlift.inc (embSock idx) (.inl e) ↔ Dq.inc (.inr idx) e := fun idx e => by
    let idxL : Fin (homLiftMap F P hP hc hq hn).arity := idx
    let idxQ : Fin ((homCrossMap F P hP c hc).kronPow q hq).arity := idx
    let eL : Rlift.core.E := .inl e
    refine (Rlift.isInputMode_iff (k := idxL) (e := eL)).trans
      ((?_ : _ ↔ _).trans (Rq.isInputMode_iff (k := idxQ) (e := e)).symm)
    constructor
    · rintro ⟨hbd, m, hEq⟩
      have hEq' : (match Rq.boundaryEquiv ⟨e, hbd⟩ with
          | .inl ⟨idx, p⟩ => .inl ⟨idx, .inl p⟩
          | .inr mo => mo.1.elim) = (Sum.inl ⟨idxL, m⟩ : (homLiftMap F P hP hc hq hn).AllModes) :=
        (hbd_lift e hbd).symm.trans hEq
      cases h : Rq.boundaryEquiv ⟨e, hbd⟩ with
      | inr mo => exact mo.1.elim
      | inl p =>
        rw [h] at hEq'
        have hsig : (⟨p.1, .inl p.2⟩ : Σ idx : Fin P.edges.card, HomLiftInMode P q idx) =
            ⟨idx, m⟩ := Sum.inl.inj hEq'
        rcases p with ⟨idx', p'⟩
        have hi : idx' = idx := (Sigma.mk.inj_iff.mp hsig).1
        subst hi
        exact ⟨hbd, p', h⟩
    · rintro ⟨hbd, p, h⟩
      refine ⟨hbd, .inl p, ?_⟩
      refine (hbd_lift e hbd).trans ?_
      rw [h]
  have hinc_sock_inr : ∀ (idx idx' : Fin P.edges.card) (v : {v : V // v ∈ leafOwnSet P idx'}),
      Dlift.inc (embSock idx) (.inr ⟨idx', v⟩) ↔ idx' = idx := fun idx idx' v => by
    let idxL : Fin (homLiftMap F P hP hc hq hn).arity := idx
    let eL : Rlift.core.E := .inr ⟨idx', v⟩
    refine (Rlift.isInputMode_iff (k := idxL) (e := eL)).trans ?_
    constructor
    · rintro ⟨_, m, hEq⟩
      exact (Sigma.mk.inj_iff.mp (Sum.inl.inj hEq)).1
    · rintro rfl; exact ⟨True.intro, .inr v, rfl⟩
  have hll : Dlift.IsLoopless := by
    intro m ⟨_, hcard1⟩
    have hnot1 : ∀ u₁ u₂ : Dlift.V, u₁ ≠ u₂ → Dlift.inc u₁ m → Dlift.inc u₂ m → False :=
        fun u₁ u₂ hne h1 h2 => by
      have hsub : ({u₁, u₂} : Finset Dlift.V) ⊆ Finset.univ.filter fun u => Dlift.inc u m :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      have hcard1' : (Finset.univ.filter fun u => Dlift.inc u m).card = 1 := by convert hcard1
      have h2' := (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
      omega
    rcases m with e | ⟨idx, v⟩
    · have hge2 : 2 ≤ (Finset.univ.filter fun u : Dq.V => Dq.inc u e).card := by
        have hpos : 0 < (Finset.univ.filter fun u : Dq.V => Dq.inc u e).card := by
          obtain ⟨u, hu⟩ := Dq.nondeg e
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        have hne1 : (Finset.univ.filter fun u : Dq.V => Dq.inc u e).card ≠ 1 := by
          intro h1; exact hll_q e ⟨hbd_Dq e, by convert h1⟩
        omega
      obtain ⟨u₁, hu1, u₂, hu2, hne⟩ := Finset.one_lt_card.mp
        (by omega : 1 < (Finset.univ.filter fun u : Dq.V => Dq.inc u e).card)
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      let embV : Dq.V → Dlift.V := fun u => match u with | .inl v => embCore v | .inr i => embSock i
      have hemb_inj : Function.Injective embV := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      have hemb_inc : ∀ u : Dq.V, Dq.inc u e → Dlift.inc (embV u) (.inl e) := fun u hu => by
        cases u with
        | inl _ => exact hu
        | inr i => exact (hinc_sock_inl i e).mpr hu
      exact hnot1 (embV u₁) (embV u₂) (fun h => hne (hemb_inj h)) (hemb_inc u₁ h1) (hemb_inc u₂ h2)
    · exact hnot1 (embOwn idx) (embSock idx) (fun h => by cases h) rfl
        ((hinc_sock_inr idx idx v).mpr rfl)
  -- Track `treeLeaves`, `subBoundary`, `execTreeCost`, `execTreeOpCount` along `bindBinTree fRep`.
  have hmem_rep : ∀ (u : BinTree Dq.V) (w : Dlift.V),
      w ∈ treeLeaves (bindBinTree fRep u) ↔
        match w with
        | .inl (.inl v) => (.inl v : Dq.V) ∈ treeLeaves u
        | .inl (.inr idx) => (.inr idx : Dq.V) ∈ treeLeaves u
        | .inr idx => (.inr idx : Dq.V) ∈ treeLeaves u := by
    intro u
    induction u with
    | leaf v =>
      intro w
      cases v with
      | inl v₀ =>
        rcases w with (w₀ | idx) | idx
        · change embCore w₀ ∈ [embCore v₀] ↔ (Sum.inl w₀ : Dq.V) ∈ [Sum.inl v₀]
          rw [List.mem_singleton, List.mem_singleton]
          exact ⟨fun h => congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h)),
            fun h => congrArg embCore (Sum.inl.inj h)⟩
        · change embOwn idx ∈ [embCore v₀] ↔ (Sum.inr idx : Dq.V) ∈ [Sum.inl v₀]
          rw [List.mem_singleton, List.mem_singleton]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        · let idx' : Fin P.edges.card := idx
          change embSock idx' ∈ [embCore v₀] ↔ (Sum.inr idx' : Dq.V) ∈ [Sum.inl v₀]
          rw [List.mem_singleton, List.mem_singleton]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | inr idx₀ =>
        let idx₀' : Fin P.edges.card := idx₀
        rcases w with (w₀ | idx) | idx
        · change embCore w₀ ∈ [embSock idx₀'] ++ [embOwn idx₀'] ↔
            (Sum.inl w₀ : Dq.V) ∈ [Sum.inr idx₀]
          rw [List.mem_append, List.mem_singleton, List.mem_singleton, List.mem_singleton]
          exact ⟨fun h => Or.elim h (fun h => by cases h) (fun h => by cases h),
            fun h => by cases h⟩
        · change embOwn idx ∈ [embSock idx₀'] ++ [embOwn idx₀'] ↔
            (Sum.inr idx : Dq.V) ∈ [Sum.inr idx₀]
          rw [List.mem_append, List.mem_singleton, List.mem_singleton, List.mem_singleton]
          exact ⟨fun h => Or.elim h (fun h => by cases h)
              (fun h => congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))),
            fun h => Or.inr (congrArg embOwn (Sum.inr.inj h))⟩
        · let idx' : Fin P.edges.card := idx
          change embSock idx' ∈ [embSock idx₀'] ++ [embOwn idx₀'] ↔
            (Sum.inr idx' : Dq.V) ∈ [Sum.inr idx₀]
          rw [List.mem_append, List.mem_singleton, List.mem_singleton, List.mem_singleton]
          exact ⟨fun h => Or.elim h (fun h => congrArg Sum.inr (Sum.inr.inj h))
              (fun h => by cases h),
            fun h => Or.inl (congrArg embSock (Sum.inr.inj h))⟩
    | node l r ihl ihr =>
      rintro ((w₀ | idx) | idx)
      · exact List.mem_append.trans ((or_congr (ihl (embCore w₀)) (ihr (embCore w₀))).trans
          List.mem_append.symm)
      · exact List.mem_append.trans ((or_congr (ihl (embOwn idx)) (ihr (embOwn idx))).trans
          List.mem_append.symm)
      · let idx' : Fin P.edges.card := idx
        exact List.mem_append.trans ((or_congr (ihl (embSock idx')) (ihr (embSock idx'))).trans
          List.mem_append.symm)
  have hsubB_rep : ∀ (u : BinTree Dq.V) (m : Dlift.E),
      m ∈ Dlift.subBoundary (treeFinset (bindBinTree fRep u)) ↔
        ∃ e : Dq.E, m = .inl e ∧ e ∈ Dq.subBoundary (treeFinset u) := by
    intro u m
    rw [Dlift.mem_subBoundary_iff]
    cases m with
    | inr qv =>
      rcases qv with ⟨idx, v⟩
      simp only [reduceCtorEq, false_and, exists_false, iff_false]
      rintro ⟨⟨w, hw, hinc⟩, hbd | ⟨w', hw', hinc'⟩⟩
      · exact hbd_Dl _ hbd
      · rw [mem_treeFinset_iff_mem_treeLeaves, hmem_rep] at hw hw'
        have hin : (.inr idx : Dq.V) ∈ treeLeaves u := by
          rcases w with (v₀ | idx') | idx'
          · cases hinc
          · have hi : idx' = idx := hinc; subst hi; exact hw
          · have hi : idx = idx' := (hinc_sock_inr idx' idx v).mp hinc; subst hi; exact hw
        rcases w' with (v₀ | idx') | idx'
        · cases hinc'
        · have hi : idx' = idx := hinc'; subst hi; exact hw' hin
        · have hi : idx = idx' := (hinc_sock_inr idx' idx v).mp hinc'; subst hi; exact hw' hin
    | inl e =>
      constructor
      · rintro ⟨⟨w, hw, hinc⟩, hbd | ⟨w', hw', hinc'⟩⟩
        · exact False.elim (hbd_Dl _ hbd)
        · refine ⟨e, rfl, (Dq.mem_subBoundary_iff _ _).mpr ?_⟩
          rw [mem_treeFinset_iff_mem_treeLeaves, hmem_rep] at hw hw'
          refine ⟨?_, Or.inr ?_⟩
          · rcases w with (v₀ | idx') | idx'
            · exact ⟨.inl v₀, (mem_treeFinset_iff_mem_treeLeaves u _).mpr hw, hinc⟩
            · cases hinc
            · exact ⟨.inr idx', (mem_treeFinset_iff_mem_treeLeaves u _).mpr hw,
                (hinc_sock_inl idx' e).mp hinc⟩
          · rcases w' with (v₀ | idx') | idx'
            · exact ⟨.inl v₀, fun h => hw' ((mem_treeFinset_iff_mem_treeLeaves u _).mp h), hinc'⟩
            · cases hinc'
            · exact ⟨.inr idx', fun h => hw' ((mem_treeFinset_iff_mem_treeLeaves u _).mp h),
                (hinc_sock_inl idx' e).mp hinc'⟩
      · rintro ⟨e', hEq, he⟩
        rcases Sum.inl.inj hEq with rfl
        rcases (Dq.mem_subBoundary_iff _ _).mp he with ⟨⟨w, hw, hinc⟩, hbd | ⟨w', hw', hinc'⟩⟩
        · exact False.elim (hbd_Dq _ hbd)
        · rw [mem_treeFinset_iff_mem_treeLeaves] at hw hw'
          refine ⟨?_, Or.inr ?_⟩
          · cases w with
            | inl v₀ =>
              exact ⟨embCore v₀, (mem_treeFinset_iff_mem_treeLeaves _ _).mpr
                ((hmem_rep u _).mpr hw), hinc⟩
            | inr idx' =>
              exact ⟨embSock idx', (mem_treeFinset_iff_mem_treeLeaves _ _).mpr
                ((hmem_rep u _).mpr hw), (hinc_sock_inl idx' e).mpr hinc⟩
          · cases w' with
            | inl v₀ =>
              exact ⟨embCore v₀, fun h => hw' ((hmem_rep u _).mp
                ((mem_treeFinset_iff_mem_treeLeaves _ _).mp h)), hinc'⟩
            | inr idx' =>
              exact ⟨embSock idx', fun h => hw' ((hmem_rep u _).mp
                ((mem_treeFinset_iff_mem_treeLeaves _ _).mp h)), (hinc_sock_inl idx' e).mpr hinc'⟩
  have hsock_step_cost : ∀ idx : Fin P.edges.card,
      Dlift.nodeCost (.leaf (embSock idx)) (.leaf (embOwn idx)) ≤ c ^ k * n ^ k := fun idx => by
    rw [Dlift.nodeCost_eq_prod]
    let idxQ : Fin ((homCrossMap F P hP c hc).kronPow q hq).arity := idx
    let fCross : Option {v : V // v ∈ leafCrossSet P idx} × ULift.{0} (Fin q) → Dlift.E :=
      fun p => Sum.inl (Rq.boundaryEquiv.symm (.inl ⟨idxQ, p⟩)).1
    let fOwn : {v : V // v ∈ leafOwnSet P idx} → Dlift.E := fun v => Sum.inr ⟨idx, v⟩
    let S_in : Finset Dlift.E := Finset.univ.image fCross ∪ Finset.univ.image fOwn
    have hsub : Dlift.subBoundary (treeFinset (.leaf (embSock idx))) ∪
        Dlift.subBoundary (treeFinset (.leaf (embOwn idx))) ⊆ S_in := by
      intro m hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases (Dlift.mem_subBoundary_iff _ m).mp h1 with ⟨⟨u, hu, hinc⟩, _⟩
        rw [treeFinset_leaf, Finset.mem_singleton] at hu; subst hu
        cases m with
        | inl e =>
          rcases (Rq.isInputMode_iff idxQ e).mp ((hinc_sock_inl idx e).mp hinc) with ⟨hbd, p, hEq⟩
          have hb : Rq.boundaryEquiv.symm (.inl ⟨idxQ, p⟩) = ⟨e, hbd⟩ := by
            rw [← hEq, Equiv.symm_apply_apply]
          let p' : Option {v : V // v ∈ leafCrossSet P idx} × ULift.{0} (Fin q) := p
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨p', Finset.mem_univ p', congrArg (fun b : Rq.core.BoundaryMode => Sum.inl b.1) hb⟩)
        | inr qv =>
          rcases qv with ⟨idx', v⟩
          have hi : idx' = idx := (hinc_sock_inr idx idx' v).mp hinc; subst hi
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      · rcases (Dlift.mem_subBoundary_iff _ m).mp h2 with ⟨⟨u, hu, hinc⟩, _⟩
        rw [treeFinset_leaf, Finset.mem_singleton] at hu; subst hu
        cases m with
        | inl _ => cases hinc
        | inr qv =>
          rcases qv with ⟨idx', v⟩
          have hi : idx = idx' := hinc; subst hi
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    have h1 := Finset.prod_le_prod_of_subset_of_one_le hsub fun m _ _ =>
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (Dlift.nonemptyIdx m))
    have hdisj : Disjoint (Finset.univ.image fCross) (Finset.univ.image fOwn) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rcases Finset.mem_image.mp hm1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hm2 with ⟨_, _, hEq⟩
      cases hEq
    have hprod_S : (∏ m ∈ S_in, @Fintype.card _ (Dlift.fintypeIdx m)) =
        (c ^ q) ^ (leafCrossSet P idx).card * n ^ (leafOwnSet P idx).card := by
      dsimp only [S_in]
      rw [Finset.prod_union hdisj]
      congr 1
      · rw [Finset.prod_image (fun p₁ _ p₂ _ hEq => by
          have hb := Subtype.ext (Sum.inl.inj hEq)
          have h2 := Rq.boundaryEquiv.symm.injective hb
          exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h2)).2)]
        have hcard_p : ∀ p : Option {v : V // v ∈ leafCrossSet P idx} × ULift.{0} (Fin q),
            @Fintype.card _ (Dlift.fintypeIdx (fCross p)) =
              match p.1 with | none => 1 | some _ => c := fun ⟨o, t⟩ => by
          let b := Rq.boundaryEquiv.symm (.inl ⟨idxQ, (o, t)⟩)
          have heq_b : Rq.boundaryEquiv b = .inl ⟨idxQ, (o, t)⟩ := Equiv.apply_symm_apply _ _
          have hcard_e := Fintype.card_congr (Rq.idxEquiv b)
          rw [heq_b] at hcard_e
          change Fintype.card (Rq.core.idx b.1) = _
          rw [hcard_e]
          cases o with
          | none => exact Fintype.card_punit
          | some _ => exact Fintype.card_fin c
        rw [Finset.prod_congr rfl fun p _ => hcard_p p, Fintype.prod_prod_type,
          Fintype.prod_option, Finset.prod_const_one, one_mul]
        have hinner : ∀ _v : {v : V // v ∈ leafCrossSet P idx},
            (∏ _t : ULift.{0} (Fin q), c) = c ^ q := fun _ => by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]
        rw [Finset.prod_congr rfl fun v _ => hinner v, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe]
      · rw [Finset.prod_image (g := fOwn) (fun _ _ _ _ hEq => eq_of_heq (Sigma.mk.inj_iff.mp
          (Sum.inr.inj hEq)).2)]
        change (∏ _v : {v : V // v ∈ leafOwnSet P idx}, Fintype.card (Fin n)) = _
        rw [Finset.prod_congr rfl fun _ _ => Fintype.card_fin n, Finset.prod_const,
          Finset.card_univ, Fintype.card_coe]
    have hcard_sum : (leafCrossSet P idx).card + (leafOwnSet P idx).card = k := by
      have hsub_e : leafCrossSet P idx ⊆ (homFormEdgeEquiv P idx).1 := fun v hv =>
        (Finset.mem_filter.mp hv).2.1
      rw [leafOwnSet, Finset.card_sdiff_of_subset hsub_e,
        P.edge_card (homFormEdgeEquiv P idx).1 (homFormEdgeEquiv P idx).2]
      have hle : (leafCrossSet P idx).card ≤ k := by
        have := Finset.card_le_card hsub_e
        rwa [P.edge_card (homFormEdgeEquiv P idx).1 (homFormEdgeEquiv P idx).2] at this
      omega
    have hbound : (c ^ q) ^ (leafCrossSet P idx).card * n ^ (leafOwnSet P idx).card ≤
        c ^ k * n ^ k := by
      calc (c ^ q) ^ (leafCrossSet P idx).card * n ^ (leafOwnSet P idx).card
          ≤ (c * n) ^ (leafCrossSet P idx).card * n ^ (leafOwnSet P idx).card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcq_le _)
        _ = c ^ (leafCrossSet P idx).card *
              (n ^ (leafCrossSet P idx).card * n ^ (leafOwnSet P idx).card) := by
            rw [mul_pow, mul_assoc]
        _ = c ^ (leafCrossSet P idx).card * n ^ k := by rw [← pow_add, hcard_sum]
        _ ≤ c ^ k * n ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc (by omega))
    exact (h1.trans_eq hprod_S).trans hbound
  -- Structural induction on `u` for `Nodup`, `execTreeCost`, and `execTreeOpCount`.
  let isRightDq : Dq.V → Bool := fun v => match v with | .inl _ => false | .inr _ => true
  have htree_ind : ∀ u : BinTree Dq.V, (treeLeaves u).Nodup →
      (treeLeaves (bindBinTree fRep u)).Nodup ∧
      Dlift.execTreeCost (bindBinTree fRep u) ≤ max (Dq.execTreeCost u) (c ^ k * n ^ k) ∧
      Dlift.execTreeOpCount (bindBinTree fRep u) ≤
        Dq.execTreeOpCount u +
          ((treeLeaves u).filter isRightDq).length * (c ^ k * n ^ k) := by
    intro u
    induction u with
    | leaf v =>
      intro _
      cases v with
      | inl v₀ =>
        refine ⟨by dsimp only [bindBinTree, fRep]; exact List.nodup_singleton _, ?_, ?_⟩
        · dsimp only [bindBinTree, fRep]; rw [Dlift.execTreeCost_leaf]; exact Nat.zero_le _
        · dsimp only [bindBinTree, fRep]; rw [Dlift.execTreeOpCount_leaf]; exact Nat.zero_le _
      | inr idx =>
        let idx' : Fin P.edges.card := idx
        let vS : Dq.V := Sum.inr idx
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [bindBinTree, fRep]
          rw [treeLeaves_node, treeLeaves_leaf, treeLeaves_leaf, List.singleton_append,
            List.nodup_cons, List.mem_singleton]
          exact ⟨(fun h => by cases h), List.nodup_singleton _⟩
        · dsimp only [bindBinTree, fRep]
          change Dlift.execTreeCost (.node (.leaf (embSock idx')) (.leaf (embOwn idx'))) ≤ _
          rw [Dlift.execTreeCost_node, Dlift.execTreeCost_leaf, Dlift.execTreeCost_leaf]
          exact max_le ((hsock_step_cost idx').trans (le_max_right _ _))
            (max_le (Nat.zero_le _) (Nat.zero_le _))
        · dsimp only [bindBinTree, fRep]
          have h1 : Dlift.execTreeOpCount (.node (.leaf (embSock idx')) (.leaf (embOwn idx'))) =
              Dlift.nodeCost (.leaf (embSock idx')) (.leaf (embOwn idx')) := by
            rw [Dlift.execTreeOpCount_node, Dlift.execTreeOpCount_leaf, Dlift.execTreeOpCount_leaf,
              add_zero, add_zero]
          have h2 : Dq.execTreeOpCount (.leaf vS) = 0 := Dq.execTreeOpCount_leaf vS
          have hlen : ((treeLeaves (.leaf vS)).filter isRightDq).length = 1 := rfl
          change Dlift.execTreeOpCount (.node (.leaf (embSock idx')) (.leaf (embOwn idx'))) ≤
            Dq.execTreeOpCount (.leaf vS) +
              ((treeLeaves (.leaf vS)).filter isRightDq).length * (c ^ k * n ^ k)
          rw [h1, h2, hlen, one_mul, zero_add]
          exact hsock_step_cost idx'
    | node l r ihl ihr =>
      intro hnd
      rw [treeLeaves_node, List.nodup_append] at hnd
      obtain ⟨hndL, hcostL, hopL⟩ := ihl hnd.1
      obtain ⟨hndR, hcostR, hopR⟩ := ihr hnd.2.1
      have hnode_eq : Dlift.nodeCost (bindBinTree fRep l) (bindBinTree fRep r) =
          Dq.nodeCost l r := by
        rw [Dlift.nodeCost_eq_prod, Dq.nodeCost_eq_prod]
        have hno_inr : ∀ (p : Σ idx : Fin P.edges.card, {v : V // v ∈ leafOwnSet P idx}),
            (Sum.inr p : Dlift.E) ∉
              Dlift.subBoundary (treeFinset (bindBinTree fRep l)) ∪
              Dlift.subBoundary (treeFinset (bindBinTree fRep r)) := by
          intro p hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases (hsubB_rep l _).mp h1 with ⟨_, hEq, _⟩; cases hEq
          · rcases (hsubB_rep r _).mp h2 with ⟨_, hEq, _⟩; cases hEq
        refine Finset.prod_bij (fun m hm =>
            match m, hm with
            | .inl e, _ => e
            | .inr p, hm => False.elim (hno_inr p hm)) ?_ ?_ ?_ ?_
        · intro m hm
          rcases m with e | p
          · rcases Finset.mem_union.mp hm with h1 | h2
            · rcases (hsubB_rep l (.inl e)).mp h1 with ⟨e', hEq, he'⟩
              rcases Sum.inl.inj hEq with rfl; exact Finset.mem_union_left _ he'
            · rcases (hsubB_rep r (.inl e)).mp h2 with ⟨e', hEq, he'⟩
              rcases Sum.inl.inj hEq with rfl; exact Finset.mem_union_right _ he'
          · exact False.elim (hno_inr p hm)
        · intro m₁ hm₁ m₂ hm₂ hEq
          rcases m₁ with e₁ | p₁
          · rcases m₂ with e₂ | p₂
            · exact congrArg Sum.inl hEq
            · exact False.elim (hno_inr p₂ hm₂)
          · exact False.elim (hno_inr p₁ hm₁)
        · intro e he
          refine ⟨.inl e, ?_, rfl⟩
          rcases Finset.mem_union.mp he with h1 | h2
          · exact Finset.mem_union_left _ ((hsubB_rep l (.inl e)).mpr ⟨e, rfl, h1⟩)
          · exact Finset.mem_union_right _ ((hsubB_rep r (.inl e)).mpr ⟨e, rfl, h2⟩)
        · intro m hm
          rcases m with e | p
          · rfl
          · exact False.elim (hno_inr p hm)
      refine ⟨?_, ?_, ?_⟩
      · rw [bindBinTree, treeLeaves_node, List.nodup_append]
        refine ⟨hndL, hndR, fun a ha b hb hEq => ?_⟩
        subst hEq
        rw [hmem_rep l] at ha; rw [hmem_rep r] at hb
        rcases a with (v₀ | idx) | idx
        · exact hnd.2.2 (.inl v₀) ha (.inl v₀) hb rfl
        · exact hnd.2.2 (.inr idx) ha (.inr idx) hb rfl
        · exact hnd.2.2 (.inr idx) ha (.inr idx) hb rfl
      · simp only [bindBinTree, Dlift.execTreeCost_node, Dq.execTreeCost_node, hnode_eq]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (max_le (hcostL.trans (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_max_left _ _))) (le_max_right _ _)))
            (hcostR.trans (max_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_max_left _ _))) (le_max_right _ _))))
      · have hfilt : ((treeLeaves (.node l r)).filter isRightDq).length =
            ((treeLeaves l).filter isRightDq).length +
            ((treeLeaves r).filter isRightDq).length := by
          rw [treeLeaves_node, List.filter_append, List.length_append]
        dsimp only [bindBinTree]
        rw [Dlift.execTreeOpCount_node, Dq.execTreeOpCount_node, hnode_eq, hfilt]
        nlinarith
  obtain ⟨hndL, hcostL, hopL⟩ := htree_ind tq htq.1
  have htL_exec : Dlift.IsExecTree (bindBinTree fRep tq) := by
    refine ⟨hndL, ?_⟩
    ext w
    simp only [Set.mem_univ, iff_true, ← mem_treeLeaves_iff_mem_leafSet, hmem_rep tq w]
    rcases w with (v₀ | idx) | idx
    · exact (mem_treeLeaves_iff_mem_leafSet tq _).mpr (by rw [htq.2]; trivial)
    · exact (mem_treeLeaves_iff_mem_leafSet tq _).mpr (by rw [htq.2]; trivial)
    · exact (mem_treeLeaves_iff_mem_leafSet tq _).mpr (by rw [htq.2]; trivial)
  have hfilt_le : ((treeLeaves tq).filter isRightDq).length ≤ P.edges.card := by
    have hnd_f : ((treeLeaves tq).filter isRightDq).Nodup := htq.1.filter _
    have hcard_f : ((treeLeaves tq).filter isRightDq).length =
        (((treeLeaves tq).filter isRightDq).toFinset).card :=
      (List.toFinset_card_of_nodup hnd_f).symm
    rw [hcard_f]
    have hsub_f : ((treeLeaves tq).filter isRightDq).toFinset ⊆
        Finset.univ.image (Sum.inr : Fin P.edges.card → Dq.V) := by
      intro v hv
      have hv' := (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
      cases v with
      | inl _ => simp [isRightDq] at hv'
      | inr idx => exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩
    exact (Finset.card_le_card hsub_f).trans ((Finset.card_image_le).trans (by simp))
  exact ⟨hll, bindBinTree fRep tq, htL_exec, hcostL,
    hopL.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hfilt_le) _)⟩

/-- Zero-padding `homFormMap F P n` into `homLiftMap F P c q n` whenever `n ≤ c ^ q`. -/
@[expose] noncomputable def paddedHomFormOfLift {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hk : 0 < k) (hP : P.edges.Nonempty)
    {c q n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 0 < n) (hn_le : n ≤ c ^ q)
    (Rlift : Realization (homLiftMap F P hP hc hq hn)) :
    PaddedRealization (homFormMap F P hk hP n hn) :=
  let en : Fin n ↪ (Fin q → Fin c) :=
    embedFinOfLeCard (by simpa [Fintype.card_pi, Fintype.card_fin] using hn_le)
  let inEmbed (idx : Fin P.edges.card) :
      Position {v : V // v ∈ (homFormEdgeEquiv P idx).1} (fun _ => Fin n) ↪
        Position (HomLiftInMode P q idx) (homLiftInIdx P c q n idx) :=
    { toFun := fun pos m =>
        match m with
        | .inl (none, _) => PUnit.unit
        | .inl (some v, t) => en (pos ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩) t.down
        | .inr v => pos ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
      inj' := fun p₁ p₂ hEq => by
        classical
        funext ⟨v, hv⟩
        by_cases hc_v : v ∈ leafCrossSet P idx
        · apply en.injective
          funext t
          exact congrFun hEq (.inl (some ⟨v, hc_v⟩, ⟨t⟩))
        · have ho_v : v ∈ leafOwnSet P idx := Finset.mem_sdiff.mpr ⟨hv, hc_v⟩
          exact congrFun hEq (.inr ⟨v, ho_v⟩) }
  let outEmbed : Position PEmpty.{1} (fun e => e.elim) ↪ Position PEmpty.{1} (fun e => e.elim) :=
    Function.Embedding.refl _
  { padded := homLiftMap F P hP hc hq hn
    arity_eq := rfl
    inEmbed := inEmbed
    outEmbed := outEmbed
    real := Rlift
    hatTensor_eq := fun j j' => by
      have hv_edge : ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ leafCrossSet P idx}),
          v.1 ∈ (homFormEdgeEquiv P idx).1 := fun idx v => (Finset.mem_filter.mp v.2).2.1
      classical
      have hite_pos : ∀ {Q : Prop} {dQ : Decidable Q} {a b : F} (hQ : Q),
          @ite F Q dQ a b = a := by
        intro Q dQ a b hQ; cases dQ with | isTrue _ => rfl | isFalse hf => exact absurd hQ hf
      have hite_neg : ∀ {Q : Prop} {dQ : Decidable Q} {a b : F} (hQ : ¬Q),
          @ite F Q dQ a b = b := by
        intro Q dQ a b hQ; cases dQ with | isTrue ht => exact absurd ht hQ | isFalse _ => rfl
      let jLift : (idx : Fin (homLiftMap F P hP hc hq hn).arity) →
          Position ((homLiftMap F P hP hc hq hn).inModes idx)
            ((homLiftMap F P hP hc hq hn).inIdx idx) :=
        fun idx => inEmbed idx (j idx)
      let jLift' : Position (homLiftMap F P hP hc hq hn).outModes
          (homLiftMap F P hP hc hq hn).outIdx := outEmbed j'
      change (homLiftMap F P hP hc hq hn).hatTensor
          ((homLiftMap F P hP hc hq hn).combinePos jLift jLift') =
        (homFormMap F P hk hP n hn).hatTensor ((homFormMap F P hk hP n hn).combinePos j j')
      rw [hatTensor_homLiftMap (F := F) hP hc hq hn jLift jLift', SocketedMap.hatTensor_kronPow,
        hatTensor_homFormMap (F := F) P hk hP n hn j j']
      trans (∏ t : Fin q, if ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
          (v : {v : V // v ∈ leafCrossSet P idx}),
          en (j idx ⟨v.1, hv_edge idx v⟩) t = σ v.1
        then (1 : F) else 0)
      · refine Finset.prod_congr rfl fun t _ => ?_
        let jt : ∀ idx : Fin (homCrossMap F P hP c hc).arity,
            Position ((homCrossMap F P hP c hc).inModes idx)
              ((homCrossMap F P hP c hc).inIdx idx) :=
          fun idx o => match o with
            | none => PUnit.unit
            | some v => en (j idx ⟨v.1, hv_edge idx v⟩) t
        let jt' : Position (homCrossMap F P hP c hc).outModes
            (homCrossMap F P hP c hc).outIdx := fun e => e.elim
        refine (congrArg (homCrossMap F P hP c hc).hatTensor (show _ =
            (homCrossMap F P hP c hc).combinePos jt jt' from funext fun e => by
          cases e with
          | inr mo => exact mo.elim
          | inl p =>
            rcases p with ⟨idx, o⟩
            cases o with | none => rfl | some _ => rfl)).trans ?_
        rw [hatTensor_homCrossMap (F := F) hP hc jt jt']
        by_cases hσ : ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ leafCrossSet P idx}),
            en (j idx ⟨v.1, hv_edge idx v⟩) t = σ v.1
        · exact (hite_pos hσ).trans (hite_pos hσ).symm
        · exact (hite_neg hσ).trans (hite_neg hσ).symm
      by_cases hEx : ∃ σ : V → Fin n, ∀ (idx : Fin P.edges.card)
          (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}), j idx v = σ v.1
      · rcases hEx with ⟨σ, hσ⟩
        refine (Finset.prod_eq_one fun t _ => hite_pos ⟨fun w => en (σ w) t, fun idx v =>
          congrFun (congrArg en (hσ idx ⟨v.1, hv_edge idx v⟩)) t⟩).trans ?_
        exact (hite_pos ⟨σ, hσ⟩).symm
      · have hnotall : ∃ t : Fin q, ¬ ∃ σ : V → Fin c, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ leafCrossSet P idx}),
            en (j idx ⟨v.1, hv_edge idx v⟩) t = σ v.1 := by
          by_contra hall
          push Not at hall
          choose σt hσt using hall
          apply hEx
          refine ⟨fun w => if hw : ∃ idx : Fin P.edges.card, w ∈ (homFormEdgeEquiv P idx).1
              then j hw.choose ⟨w, hw.choose_spec⟩ else ⟨0, hn⟩, fun idx v => ?_⟩
          have hw : ∃ idx' : Fin P.edges.card, v.1 ∈ (homFormEdgeEquiv P idx').1 := ⟨idx, v.2⟩
          dsimp only
          refine Eq.trans ?_ (dite_eq_left hw).symm
          by_cases hEqIdx : idx = hw.choose
          · have hgen : ∀ (idx' : Fin P.edges.card) (hv' : v.1 ∈ (homFormEdgeEquiv P idx').1),
                idx = idx' → j idx v = j idx' ⟨v.1, hv'⟩ := by
              rintro idx' hv' rfl; rfl
            exact hgen hw.choose hw.choose_spec hEqIdx
          · have hv1 : v.1 ∈ leafCrossSet P idx :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hw.choose, Ne.symm hEqIdx,
                hw.choose_spec⟩
            have hv2 : v.1 ∈ leafCrossSet P hw.choose :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.choose_spec, idx, hEqIdx, v.2⟩
            apply en.injective
            funext t
            exact (hσt t idx ⟨v.1, hv1⟩).trans (hσt t hw.choose ⟨v.1, hv2⟩).symm
        rcases hnotall with ⟨t, ht⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (hite_neg ht)).trans (hite_neg hEx).symm }

/-! ### Lemma 5.6: General `P`-linear forms and simple graphs -/

/-- Real-arithmetic bound helper for `lemma_5_6_homForm` (`1 ≤ w`). -/
private theorem lemma_5_6_real_bounds {k w c B cbase Vcore Vsock Ecard q n : ℕ} {ω ε : ℝ}
    (hc2 : 2 ≤ c) (hw1 : 1 ≤ w) (hB1 : 1 ≤ B) (hcbase1 : 1 ≤ cbase) (hε : 0 < ε) (hn : 1 ≤ n)
    (hω2 : 2 ≤ ω)
    (hB_hi : (B : ℝ) ≤ (c : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2))
    (hcq1_le_n : c ^ (q - 1) ≤ n) (hq_log : (q : ℝ) ≤ Real.log (n : ℝ) / Real.log (c : ℝ) + 1) :
    let α_log : ℝ := 1 / Real.log (c : ℝ)
    let δ_log : ℝ := (w : ℝ) * ε / 4
    let C_log : ℝ := ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) * (1 / δ_log + 1)
    let C : ℝ := max (C_log * (cbase : ℝ)) ((max 1 Ecard : ℕ) * (c : ℝ) ^ k)
    let bound : ℝ := C * ((n : ℝ) ^ k + (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2))
    (((q * Vcore + Vsock) * (B ^ (q - 1) * cbase) + Ecard * (c ^ k * n ^ k) : ℕ) : ℝ) ≤ bound ∧
    ((max (B ^ (q - 1) * cbase) (c ^ k * n ^ k) : ℕ) : ℝ) ≤ bound := by
  intro α_log δ_log C_log C bound
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
  have hB_rpos : (0 : ℝ) < B := by exact_mod_cast hB1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hw_rpos : (0 : ℝ) < w := by exact_mod_cast hw1
  have hδ_pos : 0 < δ_log := by dsimp only [δ_log]; positivity
  have hB_q1 : ((B ^ (q - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2) := by
    have hcq1_r : (c : ℝ) ^ (q - 1) ≤ (n : ℝ) := by exact_mod_cast hcq1_le_n
    push_cast
    calc (B : ℝ) ^ (q - 1)
        = (B : ℝ) ^ ((q - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((c : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2)) ^ ((q - 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow hB_rpos.le hB_hi (Nat.cast_nonneg _)
      _ = ((c : ℝ) ^ ((q - 1 : ℕ) : ℝ)) ^ ((w : ℝ) * (ω + ε / 2) / 2) := by
          rw [← Real.rpow_mul hc0.le, ← Real.rpow_mul hc0.le, mul_comm]
      _ = ((c : ℝ) ^ (q - 1)) ^ ((w : ℝ) * (ω + ε / 2) / 2) := by rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2) :=
          Real.rpow_le_rpow (by positivity) hcq1_r (by positivity)
  have hV_le : ((q * Vcore + Vsock : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ δ_log := by
    have hlog := log_add_one_le_rpow hδ_pos hn
    have hq_r : (q : ℝ) ≤ α_log * Real.log (n : ℝ) + 1 := by
      simpa only [α_log, one_div_mul_eq_div] using hq_log
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hVc_nn : (0 : ℝ) ≤ Vcore := Nat.cast_nonneg _
    have hVs_nn : (0 : ℝ) ≤ Vsock := Nat.cast_nonneg _
    have hα_nn : 0 ≤ α_log := by dsimp only [α_log]; positivity
    have hlin : ((q * Vcore + Vsock : ℕ) : ℝ) ≤
        ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) * (Real.log (n : ℝ) + 1) := by
      have h1 : (q : ℝ) * (Vcore : ℝ) ≤ (α_log * Real.log (n : ℝ) + 1) * (Vcore : ℝ) :=
        mul_le_mul_of_nonneg_right hq_r hVc_nn
      have h2 : 0 ≤ (Vcore : ℝ) * Real.log (n : ℝ) := mul_nonneg hVc_nn hlog_nn
      have h3 : 0 ≤ (Vsock : ℝ) * Real.log (n : ℝ) := mul_nonneg hVs_nn hlog_nn
      have h4 : 0 ≤ (Vcore : ℝ) * α_log := mul_nonneg hVc_nn hα_nn
      have hcast : ((q * Vcore + Vsock : ℕ) : ℝ) = (q : ℝ) * (Vcore : ℝ) + (Vsock : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith
    calc ((q * Vcore + Vsock : ℕ) : ℝ)
        ≤ ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) * (Real.log (n : ℝ) + 1) := hlin
      _ ≤ ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) *
            ((1 / δ_log + 1) * (n : ℝ) ^ δ_log) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (n : ℝ) ^ δ_log := by dsimp only [C_log]; ring
  have hterm1 : (((q * Vcore + Vsock) * (B ^ (q - 1) * cbase) : ℕ) : ℝ) ≤
      C * (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) := by
    have hcast : (((q * Vcore + Vsock) * (B ^ (q - 1) * cbase) : ℕ) : ℝ) =
        ((q * Vcore + Vsock : ℕ) : ℝ) * (((B ^ (q - 1) : ℕ) : ℝ) * (cbase : ℝ)) := by
      push_cast; ring
    rw [hcast]
    have hmul := mul_le_mul hV_le (mul_le_mul_of_nonneg_right hB_q1 (Nat.cast_nonneg cbase))
      (by positivity) (by positivity)
    have hrpow : (n : ℝ) ^ δ_log * (n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2) ≤
        (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [δ_log]; linarith)
    have hC1 : C_log * (cbase : ℝ) ≤ C := le_max_left _ _
    have hClog_nn : 0 ≤ C_log * (cbase : ℝ) := by dsimp only [C_log, α_log]; positivity
    calc _ ≤ (C_log * (n : ℝ) ^ δ_log) * ((n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2) * (cbase : ℝ)) :=
            hmul
      _ = (C_log * (cbase : ℝ)) * ((n : ℝ) ^ δ_log * (n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2)) := by
            ring
      _ ≤ (C_log * (cbase : ℝ)) * (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) :=
            mul_le_mul_of_nonneg_left hrpow hClog_nn
      _ ≤ C * (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) :=
            mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hn0.le _)
  have hterm1_base : ((B ^ (q - 1) * cbase : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) := by
    have h1_le_Clog : (1 : ℝ) ≤ C_log := by
      have h1 : (1 : ℝ) ≤ (Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1 := by
        have : 0 ≤ (Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) := by
          dsimp only [α_log]; positivity
        linarith
      have h2 : (1 : ℝ) ≤ 1 / δ_log + 1 := by
        have : 0 ≤ 1 / δ_log := by positivity
        linarith
      dsimp only [C_log]; nlinarith
    have hC1 : (cbase : ℝ) ≤ C := by
      have hle : (cbase : ℝ) ≤ C_log * (cbase : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right h1_le_Clog (Nat.cast_nonneg cbase)
      exact hle.trans (le_max_left _ _)
    have hexp_le : (n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2) ≤ (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
    push_cast
    calc (B : ℝ) ^ (q - 1) * (cbase : ℝ)
        ≤ (n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2) * (cbase : ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa using hB_q1) (Nat.cast_nonneg _)
      _ = (cbase : ℝ) * (n : ℝ) ^ ((w : ℝ) * (ω + ε / 2) / 2) := mul_comm _ _
      _ ≤ C * (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) :=
          mul_le_mul hC1 hexp_le (Real.rpow_nonneg hn0.le _)
            (le_trans (Nat.cast_nonneg _) hC1)
  have hterm2 : ((Ecard * (c ^ k * n ^ k) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ k := by
    have hE_le : (Ecard : ℝ) ≤ ((max 1 Ecard : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 Ecard
    have hC2 : ((max 1 Ecard : ℕ) : ℝ) * (c : ℝ) ^ k ≤ C := le_max_right _ _
    push_cast
    calc (Ecard : ℝ) * ((c : ℝ) ^ k * (n : ℝ) ^ k)
        = ((Ecard : ℝ) * (c : ℝ) ^ k) * (n : ℝ) ^ k := by ring
      _ ≤ (((max 1 Ecard : ℕ) : ℝ) * (c : ℝ) ^ k) * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_le (by positivity))
            (by positivity)
      _ ≤ C * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hterm2_single : ((c ^ k * n ^ k : ℕ) : ℝ) ≤ C * (n : ℝ) ^ k := by
    have h1_le : (1 : ℝ) ≤ ((max 1 Ecard : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 Ecard
    have hC2 : ((max 1 Ecard : ℕ) : ℝ) * (c : ℝ) ^ k ≤ C := le_max_right _ _
    push_cast
    calc (c : ℝ) ^ k * (n : ℝ) ^ k
        = (1 * (c : ℝ) ^ k) * (n : ℝ) ^ k := by ring
      _ ≤ (((max 1 Ecard : ℕ) : ℝ) * (c : ℝ) ^ k) * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le (by positivity))
            (by positivity)
      _ ≤ C * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  have hbound_eq : bound = C * (n : ℝ) ^ k + C * (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) := by
    dsimp only [bound]; ring
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, hbound_eq]
    linarith only [hterm1, hterm2]
  · rw [Nat.cast_max, hbound_eq]
    have hnn1 : 0 ≤ C * (n : ℝ) ^ k := mul_nonneg hC_nn (by positivity)
    have hnn2 : 0 ≤ C * (n : ℝ) ^ ((w : ℝ) * (ω + ε) / 2) :=
      mul_nonneg hC_nn (Real.rpow_nonneg hn0.le _)
    exact max_le (by linarith only [hterm1_base, hnn1]) (by linarith only [hterm2_single, hnn2])

/-- **Lemma 5.6 (General `k`-uniform pattern hypergraph `P`, Theorem 1.1(2))**:
For any fixed `k`-uniform hypergraph `P` (`k ≥ 1`, `P.edges.Nonempty`) and every `ε > 0`,
`homFormMap F P n` admits a zero-padded tensor network realization and binary execution tree with
cost and operation count `O(n ^ k + n ^ (bw(P) * (ω + ε) / 2))`. -/
theorem lemma_5_6_homForm (F : Type*) [Field F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hk : 0 < k) (hP : P.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      let bound : ℝ :=
        C * ((n : ℝ) ^ k + (n : ℝ) ^ ((hypergraphBranchwidth P : ℝ) * (omegaRank F + ε) / 2))
      ∃ (Q : PaddedRealization (homFormMap F P hk hP n (by omega)))
        (t : BinTree (Q.real.attach 0).V),
        (Q.real.attach 0).IsLoopless ∧
        (Q.real.attach 0).IsExecTree t ∧
        (Q.real.cost : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeCost t : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeOpCount t : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeArithOpCount t : ℝ) ≤ bound := by
  set w := hypergraphBranchwidth P with hw_def
  by_cases hw0 : w = 0
  · let C0 : ℝ := (2 * P.edges.card : ℕ)
    have hC0_pos : 0 < C0 := by
      have : 0 < P.edges.card := Finset.card_pos.mpr hP
      dsimp only [C0]; positivity
    refine ⟨C0, hC0_pos, fun n hn => ?_⟩
    obtain ⟨Q, t, hll, ht, hrc, htc, hto, _⟩ :=
      lemma_5_6_homForm_bw_zero F P hk hP hw0 n (by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((w : ℝ) * (omegaRank F + ε) / 2) := Real.rpow_nonneg hn0.le _
    have hbound_ge : C0 * (n : ℝ) ^ k ≤
        C0 * ((n : ℝ) ^ k + (n : ℝ) ^ ((w : ℝ) * (omegaRank F + ε) / 2)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrpow_nn) hC0_pos.le
    have hC0_ge1 : (1 : ℝ) ≤ C0 := by
      have : 1 ≤ 2 * P.edges.card := by have := Finset.card_pos.mpr hP; omega
      dsimp only [C0]; exact_mod_cast this
    have hnk_le : ((n ^ k : ℕ) : ℝ) ≤ C0 * (n : ℝ) ^ k := by
      push_cast
      simpa using mul_le_mul_of_nonneg_right hC0_ge1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ k)
    have hop_le : ((Q.real.attach 0).execTreeOpCount t : ℝ) ≤ C0 * (n : ℝ) ^ k := by
      have h1 : ((Q.real.attach 0).execTreeOpCount t : ℝ) ≤ ((2 * P.edges.card * n ^ k : ℕ) : ℝ) :=
        Nat.cast_le.mpr hto
      simpa [C0, Nat.cast_mul, Nat.cast_pow] using h1
    have htc_le : ((Q.real.attach 0).execTreeCost t : ℝ) ≤ C0 * (n : ℝ) ^ k :=
      (Nat.cast_le.mpr htc).trans hnk_le
    have hrc_le : (Q.real.cost : ℝ) ≤ C0 * (n : ℝ) ^ k :=
      (Nat.cast_le.mpr hrc).trans hnk_le
    have hta_le : ((Q.real.attach 0).execTreeArithOpCount t : ℝ) ≤ C0 * (n : ℝ) ^ k :=
      (Nat.cast_le.mpr ((Q.real.attach 0).execTreeArithOpCount_le_execTreeOpCount t)).trans hop_le
    exact ⟨Q, t, hll, ht, hrc_le.trans hbound_ge, htc_le.trans hbound_ge,
      hop_le.trans hbound_ge, hta_le.trans hbound_ge⟩
  · have hw1 : 1 ≤ w := by omega
    obtain ⟨T₀, hpart, hw_tree⟩ := exists_opt_branchTree P hP
    rw [← hw_def] at hw_tree
    have hδ : 0 < ε / 2 := by linarith
    obtain ⟨c, d, hc2, hd_ge, hd_hi, hrank0⟩ :=
      exists_base_mm_rank_of_gt_omegaTriple_nat F (a := 1) (b := 1) (e := 1) hδ
    simp only [pow_one] at hd_ge hd_hi
    have hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _) :=
      rank_mm_of_le_triple (by simp) (by simp) (by simp) hrank0
    have hω_eq : omegaTriple F (1 : ℕ) (1 : ℕ) (1 : ℕ) = omegaRank F := by
      have ⟨hlo, hhi⟩ := omega_clique_bounds F (v := 3) (le_refl 3)
      norm_num at hlo hhi ⊢; linarith
    rw [hω_eq] at hd_hi
    have hc1 : 1 ≤ c := by omega
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
    have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
    have hd1 : 1 ≤ d := le_trans (Nat.mul_pos hc1 hc1) ((le_max_left _ _).trans hd_ge)
    have hω2 : 2 ≤ omegaRank F := (omegaRank_bounds F).1
    let Rbase := homCrossBaseRealization P hP T₀ hpart hc1 hd1 hrank
    obtain ⟨hll_base, tbase, htbase, hamort_base⟩ :=
      homCrossBase_execTree P hP T₀ hpart hw_tree hc1 hd1 hrank
    let B : ℕ := max (c ^ w) (Finset.univ.sup (nodeTotalRank P T₀ c d))
    have hB1 : 1 ≤ B := (Nat.one_le_pow w c hc1).trans (le_max_left _ _)
    have hB_hi : (B : ℝ) ≤ (c : ℝ) ^ ((w : ℝ) * (omegaRank F + ε / 2) / 2) := by
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_pow, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc1) ?_
        have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
        nlinarith
      · have hsup : ((Finset.univ.sup (nodeTotalRank P T₀ c d) : ℕ) : ℝ) ≤
            (c : ℝ) ^ ((w : ℝ) * (omegaRank F + ε / 2) / 2) := by
          by_cases hne_int : (Finset.univ : Finset (IntNode T₀)).Nonempty
          · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup _ hne_int (nodeTotalRank P T₀ c d)
            rw [hp₀]
            exact nodeTotalRank_le_rpow hpart.1 hw_tree hc1 hd1 hω2 hδ.le hd_hi p₀
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne_int, Finset.sup_empty, Nat.bot_eq_zero,
              Nat.cast_zero]
            positivity
        exact hsup
    let cbase : ℕ := max 1 ((Rbase.attach 0).execTreeCost tbase)
    have hcbase1 : 1 ≤ cbase := le_max_left 1 _
    let Vcore : ℕ := Fintype.card Rbase.core.V
    let Vsock : ℕ := P.edges.card
    let α_log : ℝ := 1 / Real.log (c : ℝ)
    let δ_log : ℝ := (w : ℝ) * ε / 4
    let C_log : ℝ := ((Vcore : ℝ) * α_log + (Vcore : ℝ) + (Vsock : ℝ) + 1) * (1 / δ_log + 1)
    let C_const : ℝ := max (C_log * (cbase : ℝ)) ((max 1 P.edges.card : ℕ) * (c : ℝ) ^ k)
    have hC_pos : 0 < C_const := by
      have h1 : (0 : ℝ) < (max 1 P.edges.card : ℕ) * (c : ℝ) ^ k := by
        have : 1 ≤ max 1 P.edges.card := le_max_left 1 _
        positivity
      exact lt_of_lt_of_le h1 (le_max_right _ _)
    refine ⟨C_const, hC_pos, fun n hn => ?_⟩
    obtain ⟨q, hq1, hn_le_cq, hcq1_le_n, hq_log⟩ := exists_pow_bracket hc2 hn
    have hcq_le_cn : c ^ q ≤ c * n := by
      have hq_eq : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq_eq, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left c hcq1_le_n
    have hn_pos : 0 < n := by omega
    let Rq := Rbase.kronPow q hq1
    have hll_q : (Rq.attach 0).IsLoopless :=
      Realization.kronPow_attach_isLoopless (Realization.core_isLoopless_of_attach hll_base) q hq1
    obtain ⟨tq, htq, htq_cost⟩ := exists_kronPow_execTree Rbase tbase htbase q hq1
    obtain ⟨hll_L, tL, htL, hcost_L, hop_L⟩ :=
      exists_homLift_execTree hk hP hc1 hq1 hn_pos hcq_le_cn Rq hll_q tq htq
    let Rlift := homLiftRealization hP hc1 hq1 hn_pos Rq
    let Q := paddedHomFormOfLift P hk hP hc1 hq1 hn_pos hn_le_cq Rlift
    have hq_cost_nat : (Rq.attach 0).execTreeCost tq ≤ B ^ (q - 1) * cbase :=
      htq_cost.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hamort_base _) (le_max_right 1 _))
    have hcard_Vq : Fintype.card (Rq.attach 0).V = q * Vcore + Vsock := by
      change Fintype.card ((Rbase.core.V × ULift (Fin q)) ⊕ Fin P.edges.card) = _
      simp [Vcore, Vsock, mul_comm]
    have hq_op_nat : (Rq.attach 0).execTreeOpCount tq ≤
        (q * Vcore + Vsock) * (B ^ (q - 1) * cbase) := by
      have h1 := execTreeOpCount_le_card_mul_execTreeCost htq
      rw [hcard_Vq] at h1
      exact h1.trans (Nat.mul_le_mul_left _ hq_cost_nat)
    have hcost_nat :
        (Q.real.attach 0).execTreeCost tL ≤ max (B ^ (q - 1) * cbase) (c ^ k * n ^ k) :=
      hcost_L.trans (max_le (hq_cost_nat.trans (le_max_left _ _)) (le_max_right _ _))
    have hop_nat : (Q.real.attach 0).execTreeOpCount tL ≤
        (q * Vcore + Vsock) * (B ^ (q - 1) * cbase) + P.edges.card * (c ^ k * n ^ k) :=
      hop_L.trans (Nat.add_le_add_right hq_op_nat _)
    obtain ⟨hop_bd, hcost_bd⟩ :=
      lemma_5_6_real_bounds (k := k) (Vcore := Vcore) (Vsock := Vsock) (Ecard := P.edges.card)
        hc2 hw1 hB1 hcbase1 hε hn hω2 hB_hi hcq1_le_n hq_log
    have hcost_real : ((Q.real.attach 0).execTreeCost tL : ℝ) ≤
        C_const * ((n : ℝ) ^ k + (n : ℝ) ^ ((w : ℝ) * (omegaRank F + ε) / 2)) :=
      (Nat.cast_le.mpr hcost_nat).trans hcost_bd
    have hop_real : ((Q.real.attach 0).execTreeOpCount tL : ℝ) ≤
        C_const * ((n : ℝ) ^ k + (n : ℝ) ^ ((w : ℝ) * (omegaRank F + ε) / 2)) :=
      (Nat.cast_le.mpr hop_nat).trans hop_bd
    have harith_real : ((Q.real.attach 0).execTreeArithOpCount tL : ℝ) ≤
        C_const * ((n : ℝ) ^ k + (n : ℝ) ^ ((w : ℝ) * (omegaRank F + ε) / 2)) :=
      (Nat.cast_le.mpr ((Q.real.attach 0).execTreeArithOpCount_le_execTreeOpCount tL)).trans
        hop_real
    have hreal_cost : (Q.real.cost : ℝ) ≤
        C_const * ((n : ℝ) ^ k + (n : ℝ) ^ ((w : ℝ) * (omegaRank F + ε) / 2)) :=
      (Nat.cast_le.mpr (HyperTensorNetwork.netCost_le_execTreeCost hll_L htL)).trans hcost_real
    exact ⟨Q, tL, hll_L, htL, hreal_cost, hcost_real, hop_real, harith_real⟩

/-- **Lemma 5.6 (Pattern simple graph `G`)**: For any finite simple graph `G` with at least one
edge and every `ε > 0`, the `G`-linear form of order `n` is evaluated in
`O(n ^ 2 + n ^ (bw(G) * (ω + ε) / 2))` operations (and cost). -/
theorem lemma_5_6_graph (F : Type*) [Field F]
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.toUniformHypergraph.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      let P := G.toUniformHypergraph
      let bound : ℝ :=
        C * ((n : ℝ) ^ 2 + (n : ℝ) ^ ((hypergraphBranchwidth P : ℝ) * (omegaRank F + ε) / 2))
      ∃ (Q : PaddedRealization (homFormMap F P (by omega) hG n (by omega)))
        (t : BinTree (Q.real.attach 0).V),
        (Q.real.attach 0).IsLoopless ∧
        (Q.real.attach 0).IsExecTree t ∧
        (Q.real.cost : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeCost t : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeOpCount t : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeArithOpCount t : ℝ) ≤ bound :=
  lemma_5_6_homForm F G.toUniformHypergraph (by omega) hG hε

end Papers.toc_v018a016

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakander Hayat, Muhammad Arshad, Kinkar
   Chandra Das, "On the Sombor index of graphs with given connectivity and number of bridges",
   arXiv:2208.09993, https://arxiv.org/abs/2208.09993. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09993.CycleAndTreeExtremal
public import Papers.arxiv_2208_09993.DisjointCycleMinimizer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Unicyclic Graphs in $\mathbb{B}_n^k$ and Main Bridge-Class Theorem

Completes the classification of connected graphs on $n$ vertices with $k$ bridges achieving the
minimum Sombor index (`arXiv:2208.09993`, Sections 3 and 4):

- `somborIndex_ge_of_one_bridge` (**Theorem 3**): for $G \in \mathbb{B}_n^1$
  ($n \ge 4$), $SO(G) \ge 2(n - 3)\sqrt{2} + \sqrt{10} + 2\sqrt{13}$ with equality iff
  $G \cong \mathbb{P}_n^1$.
- `somborIndex_ge_of_bridges` (**Theorem 4**): for $G \in \mathbb{B}_n^k$
  ($2 \le k \le n - 3$), $SO(G) \ge 2(n - 4)\sqrt{2} + \sqrt{5} + 3\sqrt{13}$ with equality iff
  $G \cong \mathbb{P}_n^k$.
- `somborIndex_ge_of_inBridgeClass` (**Section 4 Main Theorem**, `Sombor-index--R0.tex` lines
  555–567): unified sharp lower bound and lollipop characterization across all valid bridge
  counts $k \in \{0, 1, \dots, n - 3, n - 1\}$.

## Main declarations

- `Papers.arxiv_2208_09993.bridgeClassLowerBound`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_one_bridge`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_bridges`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_inBridgeClass`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 3:
  `inBridgeClass_pendantTransferSwitch_of_tree_cut`.
- Section 4, Theorem 3: `somborIndex_ge_of_one_bridge`.
- Section 4, Theorem 4: `somborIndex_ge_of_bridges`.
- Section 4, Main Theorem (lines 555–567): `somborIndex_ge_of_inBridgeClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Spanning Tree Cut and Bridge-Class Preservation under Pendant Transfers -/

section UnicyclicTreeCut

theorem delete_cycle_edge_isTree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u₀ c_1 : V} {hadj_c0 : G.Adj u₀ c_1} {C_rest : G.Walk c_1 u₀}
    (hconn : G.Connected)
    (hC : (Walk.cons hadj_c0 C_rest).IsCycle)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset) :
    (G.deleteEdges {s(u₀, c_1)}).IsTree := by
  let C : G.Walk u₀ u₀ := Walk.cons hadj_c0 C_rest
  let T : SimpleGraph V := G.deleteEdges {s(u₀, c_1)}
  have hC_trail := hC.isTrail
  rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at hC_trail
  have h_not_rest : s(u₀, c_1) ∉ C_rest.edges := hC_trail.1
  have hC_rest_T : ∀ e ∈ C_rest.edges, e ∈ T.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨C_rest.adj_of_mem_edges he, fun heq ↦ h_not_rest (heq ▸ he)⟩
  let q_alt : T.Walk c_1 u₀ := C_rest.transfer T fun e he ↦ hC_rest_T e he
  have hT_conn : T.Connected := by
    have : Nonempty V := hconn.nonempty
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected a b
    induction w with
    | nil => exact Reachable.rfl
    | @cons x y z hadj _ ih =>
      by_cases heq : s(x, y) = s(u₀, c_1)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact q_alt.reverse.reachable.trans ih
        · exact q_alt.reachable.trans ih
      · have hadjT : T.Adj x y := deleteEdges_adj.mpr ⟨hadj, heq⟩
        exact (Adj.reachable hadjT).trans ih
  have hT_acyc : T.IsAcyclic := by
    intro v p hp
    have hpG : (p.mapLe (deleteEdges_le {s(u₀, c_1)})).IsCycle :=
      hp.mapLe (deleteEdges_le {s(u₀, c_1)})
    have heq_edges := hall_eq (p.mapLe (deleteEdges_le {s(u₀, c_1)})) C hpG hC
    have he_in : s(u₀, c_1) ∈ (p.mapLe (deleteEdges_le {s(u₀, c_1)})).edges := by
      rw [← List.mem_toFinset, heq_edges, List.mem_toFinset]
      simp [C, Walk.edges_cons]
    rw [Walk.mapLe, Walk.edges_map, List.mem_map] at he_in
    obtain ⟨e, he_p, he_eq⟩ := he_in
    have he_eq' : e = s(u₀, c_1) := by simpa using he_eq
    have hadjT : T.Adj u₀ c_1 := p.adj_of_mem_edges (he_eq' ▸ he_p)
    exact (deleteEdges_adj.mp hadjT).2 rfl
  exact ⟨hT_conn, hT_acyc⟩

private lemma card_edgeFinset_of_unique_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hcard : Fintype.card V = n) (hconn : G.Connected)
    {u₀ c_1 : V} {hadj_c0 : G.Adj u₀ c_1} {C_rest : G.Walk c_1 u₀}
    (hC : (Walk.cons hadj_c0 C_rest).IsCycle)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset) :
    G.edgeFinset.card = n := by
  classical
  have hT := delete_cycle_edge_isTree hconn hC hall_eq
  have hT_edges : (G.deleteEdges {s(u₀, c_1)}).edgeFinset.card + 1 = Fintype.card V := by
    have h1 := hT.card_edgeFinset
    have : Nonempty V := hconn.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    omega
  have hsplit : G.edgeFinset = insert s(u₀, c_1) (G.deleteEdges {s(u₀, c_1)}).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_insert]
      constructor
      · intro hab
        by_cases h : s(a, b) = s(u₀, c_1)
        · exact Or.inl h
        · exact Or.inr ⟨hab, h⟩
      · rintro (h | ⟨hab, _⟩)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj_c0
          · exact hadj_c0.symm
        · exact hab
  have hnot_mem : s(u₀, c_1) ∉ (G.deleteEdges {s(u₀, c_1)}).edgeFinset := by
    simp [mem_edgeFinset]
  have hcard_eq : G.edgeFinset.card = (G.deleteEdges {s(u₀, c_1)}).edgeFinset.card + 1 := by
    rw [hsplit, Finset.card_insert_of_notMem hnot_mem]
  omega

theorem inBridgeClass_pendantTransferSwitch_of_tree_cut {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n k : ℕ} (hG : InBridgeClass G n k)
    {u₀ c_1 : V} {hadj_c0 : G.Adj u₀ c_1} {C_rest : G.Walk c_1 u₀}
    (hC : (Walk.cons hadj_c0 C_rest).IsCycle)
    (hC_len : (Walk.cons hadj_c0 C_rest).length = n - k)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset)
    {u_hub v_leaf w_branch : V}
    (h_adj_w : (G.deleteEdges {s(u₀, c_1)}).Adj u_hub w_branch)
    (q_full : (G.deleteEdges {s(u₀, c_1)}).Walk u_hub v_leaf)
    (hq_path : q_full.IsPath) (hw_not_q : w_branch ∉ q_full.support)
    (hvl_ne_wb : v_leaf ≠ w_branch) (hnot_vl_wb : ¬ G.Adj v_leaf w_branch)
    (hvl_not_C : v_leaf ∉ (Walk.cons hadj_c0 C_rest).support)
    (hw_not_C : w_branch ∉ (Walk.cons hadj_c0 C_rest).support) :
    InBridgeClass (pendantTransferSwitch G u_hub v_leaf w_branch) n k := by
  classical
  let C : G.Walk u₀ u₀ := Walk.cons hadj_c0 C_rest
  let e_C : Sym2 V := s(u₀, c_1)
  let T : SimpleGraph V := G.deleteEdges {e_C}
  let G' : SimpleGraph V := pendantTransferSwitch G u_hub v_leaf w_branch
  have hT : T.IsTree := delete_cycle_edge_isTree hG.connected hC hall_eq
  have hnot_vl_wb_T : ¬ T.Adj v_leaf w_branch := fun h ↦ hnot_vl_wb (deleteEdges_adj.mp h).1
  have hT'_tree : (tauSwitch T u_hub v_leaf w_branch).IsTree :=
    tauSwitch_isTree T hT h_adj_w q_full hw_not_q hvl_ne_wb hnot_vl_wb_T
  have heC_not_vw : e_C ≠ s(v_leaf, w_branch) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;>
      exact hvl_not_C (by simp [Walk.support_cons])
  have heC_not_uw : e_C ≠ s(u_hub, w_branch) := fun h ↦
    (deleteEdges_adj.mp h_adj_w).2 (Set.mem_singleton_iff.mpr h.symm)
  have hG'_del_eq : G'.deleteEdges {e_C} = tauSwitch T u_hub v_leaf w_branch := by
    ext a b
    simp only [G', T, tauSwitch_adj, pendantTransferSwitch_adj, deleteEdges_adj,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨(⟨hadjG, hne_uw⟩ | ⟨heq_vw, hne_ab⟩), hne_eC⟩
      · exact Or.inl ⟨⟨hadjG, hne_eC⟩, hne_uw⟩
      · exact Or.inr ⟨heq_vw, hne_ab⟩
    · rintro (⟨⟨hadjG, hne_eC⟩, hne_uw⟩ | ⟨heq_vw, hne_ab⟩)
      · exact ⟨Or.inl ⟨hadjG, hne_uw⟩, hne_eC⟩
      · refine ⟨Or.inr ⟨heq_vw, hne_ab⟩, ?_⟩
        rw [heq_vw]
        exact heC_not_vw.symm
  have hadj_c0' : G'.Adj u₀ c_1 := by
    refine Or.inl ⟨hadj_c0, ?_⟩
    simp only [fromEdgeSet_adj, Set.mem_singleton_iff, ne_eq, not_and]
    intro h _
    exact heC_not_uw h
  have hG'_conn : G'.Connected := by
    refine hT'_tree.connected.mono fun a b hab ↦ ?_
    rw [← hG'_del_eq] at hab
    exact (deleteEdges_adj.mp hab).1
  have hC_trail := hC.isTrail
  rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at hC_trail
  have hC_rest_G' : ∀ e ∈ C_rest.edges, e ∈ G'.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadjT : T.Adj x y := deleteEdges_adj.mpr
        ⟨C_rest.adj_of_mem_edges he,
          fun heq ↦ hC_trail.1 (by rwa [Set.mem_singleton_iff.mp heq] at he)⟩
      have hadjT' : (tauSwitch T u_hub v_leaf w_branch).Adj x y :=
        Or.inl ⟨hadjT, by
          simp only [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, not_and]
          rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) _
          · exact hw_not_C
              (by simp [Walk.support_cons, C_rest.snd_mem_support_of_mem_edges he])
          · exact hw_not_C
              (by simp [Walk.support_cons, C_rest.fst_mem_support_of_mem_edges he])⟩
      rw [← hG'_del_eq] at hadjT'
      exact (deleteEdges_adj.mp hadjT').1
  let C_rest' : G'.Walk c_1 u₀ := C_rest.transfer G' fun e he ↦ hC_rest_G' e he
  let C' : G'.Walk u₀ u₀ := Walk.cons hadj_c0' C_rest'
  have hC'_edges : C'.edges = C.edges := by
    simp [C', C, C_rest', Walk.edges_cons, Walk.edges_transfer]
  have hC'_supp : C'.support = C.support := by
    simp [C', C, C_rest', Walk.support_cons, Walk.support_transfer]
  have hC'_cyc : C'.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def, hC'_edges, hC'_supp]
    exact ⟨hC.isTrail.edges_nodup, by simp [C'], hC.support_nodup⟩
  have hT'_isTree : (G'.deleteEdges {e_C}).IsTree := hG'_del_eq ▸ hT'_tree
  have hG'_card_edges : G'.edgeFinset.card = n := by
    have h1 := hT'_isTree.card_edgeFinset
    have : Nonempty V := hG.connected.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hsplit : G'.edgeFinset = insert e_C (G'.deleteEdges {e_C}).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff,
          Finset.mem_insert]
        constructor
        · intro hab
          by_cases h : s(a, b) = e_C
          · exact Or.inl h
          · exact Or.inr ⟨hab, h⟩
        · rintro (h | ⟨hab, _⟩)
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj_c0'
            · exact hadj_c0'.symm
          · exact hab
    have hnot_mem : e_C ∉ (G'.deleteEdges {e_C}).edgeFinset := by
      simp [mem_edgeFinset]
    rw [hsplit, Finset.card_insert_of_notMem hnot_mem]
    have hcard := hG.card_eq
    omega
  have hbr_eq : bridgeFinset G' = G'.edgeFinset \ C'.edges.toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_bridgeFinset, Finset.mem_sdiff, mem_edgeFinset, List.mem_toFinset]
      refine ⟨fun ⟨hadj, hbr⟩ ↦ ⟨hadj, fun heC ↦
        (isBridge_iff_not_mem_cycle hadj).mp hbr C' hC'_cyc heC⟩,
        fun ⟨hadj, hnotC⟩ ↦ ⟨hadj, (isBridge_iff_not_mem_cycle hadj).mpr fun uD D hD heD ↦ ?_⟩⟩
      exfalso
      have heC_in_D : e_C ∈ D.edges := by
        by_contra heC_not_D
        have hD_T' : ∀ g ∈ D.edges, g ∈ (G'.deleteEdges {e_C}).edgeSet := by
          intro g hg
          induction g using Sym2.ind with
          | _ x y =>
            refine deleteEdges_adj.mpr ⟨D.adj_of_mem_edges hg, fun hgeC ↦ ?_⟩
            rw [Set.mem_singleton_iff] at hgeC
            exact heC_not_D (hgeC ▸ hg)
        let D_T' : (G'.deleteEdges {e_C}).Walk uD uD :=
          D.transfer (G'.deleteEdges {e_C}) hD_T'
        have hD_T'_cyc : D_T'.IsCycle := by
          rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_transfer, Walk.support_transfer]
          refine ⟨hD.isTrail.edges_nodup, ?_, hD.support_nodup⟩
          intro hnil
          have := congrArg Walk.length hnil
          rw [Walk.length_transfer, Walk.length_nil] at this
          have h3 := hD.three_le_length
          omega
        exact hT'_isTree.isAcyclic D_T' hD_T'_cyc
      have hu0_D : u₀ ∈ D.support := Walk.fst_mem_support_of_mem_edges D heC_in_D
      let D_rot : G'.Walk u₀ u₀ := (D.dropUntil u₀ hu0_D).append (D.takeUntil u₀ hu0_D)
      obtain ⟨hD_rot, hD_rot_e⟩ := rotate_isCycle hD hu0_D
      have heC_in_Drot : e_C ∈ D_rot.edges := (hD_rot_e e_C).mpr heC_in_D
      have h_edges_eq_of_first : ∀ (D0 : G'.Walk u₀ u₀),
          D0.IsCycle → (∀ g, g ∈ D0.edges ↔ g ∈ D.edges) →
          (∃ (hadj_first : G'.Adj u₀ c_1) (D_tail : G'.Walk c_1 u₀),
            D0 = Walk.cons hadj_first D_tail) →
          s(a, b) ∈ C'.edges := by
        rintro D0 hD0 hD0_e ⟨hadj_first, D_tail, hD0_eq⟩
        have hD0_tr := hD0.isTrail
        rw [hD0_eq, Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at hD0_tr
        have hDtail_T' : ∀ g ∈ D_tail.edges, g ∈ (G'.deleteEdges {e_C}).edgeSet := by
          intro g hg
          induction g using Sym2.ind with
          | _ x y =>
            refine deleteEdges_adj.mpr ⟨D_tail.adj_of_mem_edges hg, fun hgeC ↦ ?_⟩
            rw [Set.mem_singleton_iff] at hgeC
            exact hD0_tr.1 (by rwa [hgeC] at hg)
        let p_dt : (G'.deleteEdges {e_C}).Walk c_1 u₀ :=
          D_tail.transfer (G'.deleteEdges {e_C}) hDtail_T'
        let p_cr : (G'.deleteEdges {e_C}).Walk c_1 u₀ :=
          C_rest'.transfer (G'.deleteEdges {e_C}) fun g hg ↦ by
            induction g using Sym2.ind with
            | _ x y =>
              refine deleteEdges_adj.mpr ⟨C_rest'.adj_of_mem_edges hg, fun hgeC ↦ ?_⟩
              rw [Set.mem_singleton_iff] at hgeC
              have hC'_tr := hC'_cyc.isTrail
              rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at hC'_tr
              exact hC'_tr.1 (by rwa [hgeC] at hg)
        have hp_dt_path : p_dt.IsPath := by
          have h1 : (Walk.cons hadj_first D_tail).IsCycle := hD0_eq ▸ hD0
          have h2 : D_tail.IsPath := by simpa using h1.isPath_tail
          rw [Walk.isPath_def, Walk.support_transfer]
          exact h2.support_nodup
        have hp_cr_path : p_cr.IsPath := by
          have h1 : (Walk.cons hadj_c0' C_rest').IsCycle := hC'_cyc
          have h2 : C_rest'.IsPath := by simpa using h1.isPath_tail
          rw [Walk.isPath_def, Walk.support_transfer]
          exact h2.support_nodup
        have hp_eq := (hT'_isTree.existsUnique_path c_1 u₀).unique hp_dt_path hp_cr_path
        have hab_D0 : s(a, b) ∈ D0.edges := (hD0_e s(a, b)).mpr heD
        rw [hD0_eq, Walk.edges_cons, List.mem_cons] at hab_D0
        rcases hab_D0 with heq_ab | hab_tail
        · rw [heq_ab]
          simp [C', Walk.edges_cons]
        · have hab_pdt : s(a, b) ∈ p_dt.edges := by
            rw [Walk.edges_transfer]; exact hab_tail
          rw [hp_eq, Walk.edges_transfer] at hab_pdt
          simp [C', Walk.edges_cons, hab_pdt]
      rcases hD_eq : D_rot with _ | @⟨_, w1, _, hadj_w1, D_tail⟩
      · exact absurd hD_eq hD_rot.ne_nil
      · by_cases hw1_c1 : w1 = c_1
        · subst hw1_c1
          exact hnotC (h_edges_eq_of_first D_rot hD_rot hD_rot_e ⟨hadj_w1, D_tail, hD_eq⟩)
        · rcases hD_rev : D_tail.reverse with _ | @⟨_, w2, _, hadj_w2, D_mid⟩
          · have hnil : D_tail = Walk.nil := by
              have := congrArg Walk.reverse hD_rev; simpa using this
            rw [hnil] at hD_eq
            have h3 : 3 ≤ D_rot.length := hD_rot.three_le_length
            rw [hD_eq, Walk.length_cons, Walk.length_nil] at h3
            omega
          · have hw2_c1 : w2 = c_1 := by
              have heC' := heC_in_Drot
              rw [hD_eq, Walk.edges_cons, List.mem_cons] at heC'
              rcases heC' with heq | he_tail
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
                · exact absurd h.symm hw1_c1
                · exact absurd h2 (G'.ne_of_adj hadj_c0').symm
              · have he_rev : s(u₀, c_1) ∈ D_tail.reverse.edges := by
                  rw [Walk.edges_reverse, List.mem_reverse]; exact he_tail
                rw [hD_rev, Walk.edges_cons, List.mem_cons] at he_rev
                rcases he_rev with heq | he_mid
                · rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
                  · exact h.symm
                  · exact absurd h2 (G'.ne_of_adj hadj_c0').symm
                · exfalso
                  have h1 : (Walk.cons hadj_w1 D_tail).IsCycle := hD_eq ▸ hD_rot
                  have h2 : D_tail.IsPath := by simpa using h1.isPath_tail
                  have h3 : (Walk.cons hadj_w2 D_mid).IsPath := hD_rev ▸ h2.reverse
                  have hu0_not_mid := ((Walk.cons_isPath_iff hadj_w2 D_mid).mp h3).2
                  exact hu0_not_mid (Walk.fst_mem_support_of_mem_edges D_mid he_mid)
            subst hw2_c1
            exact hnotC (h_edges_eq_of_first D_rot.reverse hD_rot.reverse
              (fun g ↦ by rw [Walk.edges_reverse, List.mem_reverse]; exact hD_rot_e g)
              ⟨hadj_w2, D_mid.append (Walk.cons hadj_w1.symm Walk.nil),
                by rw [hD_eq, Walk.reverse_cons, hD_rev, Walk.cons_append]⟩)
  have hC'_sub_G' : C'.edges.toFinset ⊆ G'.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      exact mem_edgeFinset.mpr (C'.adj_of_mem_edges (List.mem_toFinset.mp he))
  have hC'_card : C'.edges.toFinset.card = n - k := by
    rw [List.toFinset_card_of_nodup (Walk.IsTrail.edges_nodup hC'_cyc.isTrail), Walk.length_edges,
      show C'.length = C.length by simp [C', C, C_rest'], hC_len]
  refine ⟨hG.card_eq, hG'_conn, ?_⟩
  rw [bridgeCount_def, hbr_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hC'_sub_G',
    hG'_card_edges, hC'_card]
  have hk_le : k ≤ n := by
    have h1 : (bridgeFinset G).card ≤ G.edgeFinset.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [← bridgeCount_def, hG.bridgeCount_eq] at h1
    have h2 : G.edgeFinset.card = n :=
      card_edgeFinset_of_unique_cycle hG.card_eq hG.connected hC hall_eq
    omega
  omega

end UnicyclicTreeCut

/-! ### 2. Branch-Leaf Extraction and Cycle Degree Helpers -/

section BranchHelpers

theorem exists_leaf_in_tree_branch {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u_hub v_1 : V}
    (hadj_v1 : T.Adj u_hub v_1) :
    ∃ (v_leaf v_prev : V) (q_full : T.Walk u_hub v_leaf),
      q_full.IsPath ∧ v_1 ∈ q_full.support ∧ v_leaf ≠ u_hub ∧
      T.degree v_leaf = 1 ∧ T.Adj v_prev v_leaf ∧
      (∀ z, T.Adj v_leaf z → z = v_prev) ∧
      (v_prev = u_hub ∨ (v_prev ≠ u_hub ∧ 2 ≤ T.degree v_prev)) := by
  classical
  let B : Finset V := Finset.univ.filter fun z : V ↦
    ∃ (q : T.Walk v_1 z), q.IsPath ∧ u_hub ∉ q.support
  have hv1_ne_hub : v_1 ≠ u_hub := (T.ne_of_adj hadj_v1).symm
  have hv1_B : v_1 ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_univ v_1, Walk.nil, Walk.IsPath.nil, by simp [hv1_ne_hub.symm]⟩
  obtain ⟨v_leaf, hvl_B, hvl_max⟩ :=
    Finset.exists_max_image B (fun z ↦ T.dist v_1 z) ⟨v_1, hv1_B⟩
  obtain ⟨_, q_v1, hqv1_path, hhub_not_qv1⟩ := Finset.mem_filter.mp hvl_B
  let q_full : T.Walk u_hub v_leaf := Walk.cons hadj_v1 q_v1
  have hq_full_path : q_full.IsPath :=
    (Walk.cons_isPath_iff hadj_v1 q_v1).mpr ⟨hqv1_path, hhub_not_qv1⟩
  have hvl_ne_hub : v_leaf ≠ u_hub := fun h ↦ hhub_not_qv1 (h ▸ Walk.end_mem_support q_v1)
  have h_dist_eq_len : ∀ {a b : V} (p : T.Walk a b), p.IsPath → T.dist a b = p.length := by
    intro a b p hp
    obtain ⟨q', hq', hq'_len⟩ := (hT.connected.preconnected a b).exists_path_of_dist
    rw [← hq'_len, (hT.existsUnique_path a b).unique hq' hp]
  have hdeg_pos : ∀ z : V, 1 ≤ T.degree z := by
    intro z
    rw [← T.card_neighborFinset_eq_degree]
    obtain ⟨w, hwz⟩ := Fintype.exists_ne_of_one_lt_card
      (by
        have h2 : 2 ≤ Fintype.card V := by
          have hne : u_hub ≠ v_1 := T.ne_of_adj hadj_v1
          exact Fintype.one_lt_card_iff.mpr ⟨u_hub, v_1, hne⟩
        omega) z
    obtain ⟨p⟩ := hT.connected.preconnected z w
    cases p with
    | nil => exact absurd rfl hwz
    | @cons _ y _ hadj _ =>
      exact Finset.one_le_card.mpr ⟨y, (T.mem_neighborFinset z y).mpr hadj⟩
  generalize hqv1_rev : q_v1.reverse = q_rev
  rcases q_rev with _ | @⟨_, v_prev, _, hadj_vp, q_rest⟩
  · have hqv1_nil : q_v1 = Walk.nil := by
      have := congrArg Walk.reverse hqv1_rev
      simpa using this
    subst hqv1_nil
    have hvl_deg1 : T.degree v_1 = 1 := by
      by_contra hne1
      have hnb2 : 1 < (T.neighborFinset v_1).card := by
        rw [T.card_neighborFinset_eq_degree]
        have := hdeg_pos v_1; omega
      obtain ⟨w1, w2, hw1, hw2, hw12⟩ := Finset.one_lt_card_iff.mp hnb2
      rw [T.mem_neighborFinset] at hw1 hw2
      obtain ⟨w, hadj_w, hw_ne_hub⟩ : ∃ w, T.Adj v_1 w ∧ w ≠ u_hub := by
        by_cases h1 : w1 = u_hub
        · exact ⟨w2, hw2, fun h ↦ hw12 (h1.trans h.symm)⟩
        · exact ⟨w1, hw1, h1⟩
      have hwB : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Walk.cons hadj_w Walk.nil,
        (Walk.cons_isPath_iff hadj_w Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hadj_w]⟩,
        by simp [hv1_ne_hub.symm, hw_ne_hub.symm]⟩
      have hdist_w : T.dist v_1 w = 1 := by
        rw [h_dist_eq_len (Walk.cons hadj_w Walk.nil)
          ((Walk.cons_isPath_iff hadj_w Walk.nil).mpr
            ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hadj_w]⟩)]
        simp
      have hdist_vl : T.dist v_1 v_1 = 0 := T.dist_self
      have hle := hvl_max w hwB
      omega
    have hvl_only : ∀ z, T.Adj v_1 z → z = u_hub := by
      intro z hadj_z
      by_contra hne
      have hcard2 : 2 ≤ (T.neighborFinset v_1).card := Finset.one_lt_card.mpr
        ⟨u_hub, (T.mem_neighborFinset v_1 u_hub).mpr hadj_v1.symm,
         z, (T.mem_neighborFinset v_1 z).mpr hadj_z, Ne.symm hne⟩
      rw [T.card_neighborFinset_eq_degree] at hcard2
      omega
    exact ⟨v_1, u_hub, q_full, hq_full_path, by simp [q_full], hv1_ne_hub,
      hvl_deg1, hadj_v1, hvl_only, Or.inl rfl⟩
  · have hqv1_rev_path : (Walk.cons hadj_vp q_rest).IsPath := by
      rw [← hqv1_rev]; exact hqv1_path.reverse
    obtain ⟨hqrest_path, hvl_not_qrest⟩ := (Walk.cons_isPath_iff hadj_vp q_rest).mp hqv1_rev_path
    have hvp_mem_qv1 : v_prev ∈ q_v1.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse, hqv1_rev]
      simp [Walk.support_cons]
    have hvp_ne_hub : v_prev ≠ u_hub := fun h ↦ hhub_not_qv1 (h ▸ hvp_mem_qv1)
    have hvp_ne_vl : v_prev ≠ v_leaf := (T.ne_of_adj hadj_vp).symm
    have hvl_deg1 : T.degree v_leaf = 1 := by
      by_contra hne1
      have hnb2 : 1 < (T.neighborFinset v_leaf).card := by
        rw [T.card_neighborFinset_eq_degree]
        have := hdeg_pos v_leaf; omega
      obtain ⟨w1, w2, hw1, hw2, hw12⟩ := Finset.one_lt_card_iff.mp hnb2
      rw [T.mem_neighborFinset] at hw1 hw2
      obtain ⟨w, hadj_w, hw_ne_vp⟩ : ∃ w, T.Adj v_leaf w ∧ w ≠ v_prev := by
        by_cases h1 : w1 = v_prev
        · exact ⟨w2, hw2, fun h ↦ hw12 (h1.trans h.symm)⟩
        · exact ⟨w1, hw1, h1⟩
      have hw_not_qv1 : w ∉ q_v1.support := by
        intro hw_mem
        have hw_qrest : w ∈ q_rest.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hqv1_rev,
            Walk.support_cons, List.mem_cons] at hw_mem
          rcases hw_mem with rfl | h
          · exact absurd rfl (T.ne_of_adj hadj_w)
          · exact h
        have h1 : (Walk.cons hadj_vp (q_rest.takeUntil w hw_qrest)).IsPath := by
          refine (Walk.cons_isPath_iff hadj_vp _).mpr ⟨hqrest_path.takeUntil hw_qrest, fun hm ↦
            hvl_not_qrest (Walk.support_takeUntil_subset_support q_rest hw_qrest hm)⟩
        have h2 : (Walk.cons hadj_w Walk.nil).IsPath := by
          simp [Walk.cons_isPath_iff, T.ne_of_adj hadj_w]
        have heq_p := (hT.existsUnique_path v_leaf w).unique h1 h2
        have hlen_eq := congrArg Walk.length heq_p
        simp only [Walk.length_cons, Walk.length_nil] at hlen_eq
        have hlen0 : (q_rest.takeUntil w hw_qrest).length = 0 := by omega
        rcases h_tu : q_rest.takeUntil w hw_qrest with _ | _
        · exact hw_ne_vp rfl
        · rw [h_tu] at hlen0; simp at hlen0
      have hw_ne_hub : w ≠ u_hub := by
        rintro rfl
        have h1 : q_full.IsPath := hq_full_path
        have h2 : (Walk.cons hadj_w.symm Walk.nil).IsPath := by
          simp [Walk.cons_isPath_iff, hvl_ne_hub.symm]
        have heq_p := (hT.existsUnique_path w v_leaf).unique h1 h2
        have hlen_eq := congrArg Walk.length heq_p
        simp only [q_full, Walk.length_cons, Walk.length_nil] at hlen_eq
        have hrev_len := congrArg Walk.length hqv1_rev
        simp only [Walk.length_reverse, Walk.length_cons] at hrev_len
        omega
      let rw_path : T.Walk v_1 w := (Walk.cons hadj_w.symm q_v1.reverse).reverse
      have hrw_isPath : rw_path.IsPath := by
        refine Walk.IsPath.reverse ((Walk.cons_isPath_iff hadj_w.symm q_v1.reverse).mpr
          ⟨hqv1_path.reverse, ?_⟩)
        rw [Walk.support_reverse, List.mem_reverse]
        exact hw_not_qv1
      have hhub_not_rw : u_hub ∉ rw_path.support := by
        simp only [rw_path, Walk.support_reverse, Walk.support_cons, List.mem_reverse,
          List.mem_cons, not_or]
        exact ⟨hw_ne_hub.symm, hhub_not_qv1⟩
      have hwB : w ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, rw_path, hrw_isPath, hhub_not_rw⟩
      have hdist_w : T.dist v_1 w = q_v1.length + 1 := by
        rw [h_dist_eq_len rw_path hrw_isPath]
        simp [rw_path]
      have hdist_vl : T.dist v_1 v_leaf = q_v1.length := h_dist_eq_len q_v1 hqv1_path
      have hle := hvl_max w hwB
      omega
    have hvl_only : ∀ z, T.Adj v_leaf z → z = v_prev := by
      intro z hadj_z
      by_contra hne
      have hcard2 : 2 ≤ (T.neighborFinset v_leaf).card := Finset.one_lt_card.mpr
        ⟨v_prev, (T.mem_neighborFinset v_leaf v_prev).mpr hadj_vp,
         z, (T.mem_neighborFinset v_leaf z).mpr hadj_z, Ne.symm hne⟩
      rw [T.card_neighborFinset_eq_degree] at hcard2
      omega
    have hvp_deg2 : 2 ≤ T.degree v_prev := by
      cases q_rest with
      | nil =>
        rw [← T.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨v_leaf, (T.mem_neighborFinset v_1 v_leaf).mpr hadj_vp.symm,
           u_hub, (T.mem_neighborFinset v_1 u_hub).mpr hadj_v1.symm,
           hvl_ne_hub⟩
      | @cons _ w_prev2 _ hadj_prev2 q_rest'' =>
        have hne_w : v_leaf ≠ w_prev2 := by
          rintro rfl
          exact hvl_not_qrest (Walk.snd_mem_support_of_mem_edges
            (Walk.cons hadj_prev2 q_rest'') List.mem_cons_self)
        rw [← T.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨v_leaf, (T.mem_neighborFinset v_prev v_leaf).mpr hadj_vp.symm,
           w_prev2, (T.mem_neighborFinset v_prev w_prev2).mpr hadj_prev2, hne_w⟩
    exact ⟨v_leaf, v_prev, q_full, hq_full_path, by simp [q_full], hvl_ne_hub,
      hvl_deg1, hadj_vp.symm, hvl_only, Or.inr ⟨hvp_ne_hub, hvp_deg2⟩⟩

private lemma cycle_two_neighbors_of_mem {V : Type*}
    {G : SimpleGraph V} {u₀ x : V} {C : G.Walk u₀ u₀}
    (hC : C.IsCycle) (hx : x ∈ C.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧
      ∀ z : V, s(x, z) ∈ C.edges → z = a ∨ z = b := by
  classical
  let C_rot : G.Walk x x := (C.dropUntil x hx).append (C.takeUntil x hx)
  obtain ⟨hC_rot, hC_rot_e⟩ := rotate_isCycle hC hx
  rcases hC_eq : C_rot with _ | @⟨_, a, _, hadj_a, C_rest⟩
  · exact absurd hC_eq hC_rot.ne_nil
  · rcases hC_rev : C_rest.reverse with _ | @⟨_, b, _, hadj_b, C_mid⟩
    · have hrest_nil : C_rest = Walk.nil := by
        have := congrArg Walk.reverse hC_rev; simpa using this
      rw [hrest_nil] at hC_eq
      have h3 : 3 ≤ C_rot.length := hC_rot.three_le_length
      rw [hC_eq, Walk.length_cons, Walk.length_nil] at h3
      omega
    · have ha_ne_b : a ≠ b := by
        rintro rfl
        have htr : C_rot.IsTrail := hC_rot.isTrail
        rw [hC_eq, Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htr
        apply htr.1
        have hmem_rev : s(x, a) ∈ C_rest.reverse.edges := by
          rw [hC_rev, Walk.edges_cons]
          exact List.mem_cons_self
        rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
        exact hmem_rev
      refine ⟨a, b, ha_ne_b, hadj_a, hadj_b, fun z hzC ↦ ?_⟩
      have heC : s(x, z) ∈ C_rot.edges := (hC_rot_e s(x, z)).mpr hzC
      rw [hC_eq, Walk.edges_cons, List.mem_cons] at heC
      rcases heC with heq | he_rest
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact absurd rfl (G.ne_of_adj hadj_a)
      · have he_rev : s(x, z) ∈ C_rest.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact he_rest
        rw [hC_rev, Walk.edges_cons, List.mem_cons] at he_rev
        rcases he_rev with heq | he_mid
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact Or.inr rfl
          · exact absurd rfl (G.ne_of_adj hadj_b)
        · exfalso
          have h1 : (Walk.cons hadj_a C_rest).IsCycle := hC_eq ▸ hC_rot
          have h2 : C_rest.IsPath := by simpa using h1.isPath_tail
          have h3 : (Walk.cons hadj_b C_mid).IsPath := hC_rev ▸ h2.reverse
          have hx_not_mid := ((Walk.cons_isPath_iff hadj_b C_mid).mp h3).2
          exact hx_not_mid (Walk.fst_mem_support_of_mem_edges C_mid he_mid)

theorem two_le_degree_of_mem_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ x : V} {C : G.Walk u₀ u₀}
    (hC : C.IsCycle) (hx : x ∈ C.support) :
    2 ≤ G.degree x := by
  classical
  obtain ⟨a, b, ha_ne_b, hadj_a, hadj_b, _⟩ := cycle_two_neighbors_of_mem hC hx
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_lt_card.mpr
    ⟨a, (G.mem_neighborFinset x a).mpr hadj_a,
     b, (G.mem_neighborFinset x b).mpr hadj_b, ha_ne_b⟩

private lemma edge_in_cycle_of_endpoints_in_support {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u₀ x y : V} {C : G.Walk u₀ u₀}
    (hC : C.IsCycle)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset)
    (hx : x ∈ C.support) (hy : y ∈ C.support) (hadj : G.Adj x y) :
    s(x, y) ∈ C.edges := by
  by_contra hnotC
  obtain ⟨P, hP_path, hP_sub⟩ := exists_path_along_cycle_between hC hx hy
  let D : G.Walk x x := Walk.cons hadj P.reverse
  have hD_cyc : D.IsCycle := by
    refine (Walk.cons_isCycle_iff (h := hadj) (p := P.reverse)).mpr ⟨hP_path.reverse, ?_⟩
    intro hmem
    have hmem_P : s(x, y) ∈ P.edges := by
      rw [Walk.edges_reverse, List.mem_reverse] at hmem
      exact hmem
    exact hnotC (hP_sub s(x, y) hmem_P)
  have heq := hall_eq D C hD_cyc hC
  have hmemD : s(x, y) ∈ D.edges.toFinset := by simp [D, Walk.edges_cons]
  rw [heq, List.mem_toFinset] at hmemD
  exact hnotC hmemD

theorem exists_neighbor_outside_cycle_of_three_le_degree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ x : V} {C : G.Walk u₀ u₀}
    (hC : C.IsCycle)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset)
    (hx : x ∈ C.support) (hdeg3 : 3 ≤ G.degree x) :
    ∃ y ∉ C.support, G.Adj x y := by
  classical
  obtain ⟨a, b, _, _, _, hcycle_nb⟩ := cycle_two_neighbors_of_mem hC hx
  have hsub_ab : (G.neighborFinset x).filter (fun z ↦ z ∈ C.support) ⊆ {a, b} := by
    intro z hz
    simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton] at hz ⊢
    exact hcycle_nb z (edge_in_cycle_of_endpoints_in_support hC hall_eq hx hz.2 hz.1)
  have hcard_in : ((G.neighborFinset x).filter (fun z ↦ z ∈ C.support)).card ≤ 2 :=
    (Finset.card_le_card hsub_ab).trans (Finset.card_insert_le a {b})
  have hsplit : (G.neighborFinset x).card =
      ((G.neighborFinset x).filter (fun z ↦ z ∈ C.support)).card +
      ((G.neighborFinset x).filter (fun z ↦ z ∉ C.support)).card :=
    (Finset.card_filter_add_card_filter_not (fun z ↦ z ∈ C.support)).symm
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hpos : 0 < ((G.neighborFinset x).filter (fun z ↦ z ∉ C.support)).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, G.mem_neighborFinset] at hy
  exact ⟨y, hy.2, hy.1⟩

theorem exists_two_neighbors_outside_cycle_of_four_le_degree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ x : V} {C : G.Walk u₀ u₀}
    (hC : C.IsCycle)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset)
    (hx : x ∈ C.support) (hdeg4 : 4 ≤ G.degree x) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ y₁ ∉ C.support ∧ y₂ ∉ C.support ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  classical
  obtain ⟨y₁, hy₁_notC, hadj_y1⟩ :=
    exists_neighbor_outside_cycle_of_three_le_degree hC hall_eq hx (by omega)
  obtain ⟨a, b, _, _, _, hcycle_nb⟩ := cycle_two_neighbors_of_mem hC hx
  have hsub_aby1 : (G.neighborFinset x).filter (fun z ↦ z ∈ C.support ∨ z = y₁) ⊆
      {a, b, y₁} := by
    intro z hz
    simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton] at hz ⊢
    rcases hz.2 with hzC | rfl
    · rcases hcycle_nb z (edge_in_cycle_of_endpoints_in_support hC hall_eq hx hzC hz.1) with
        rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hcard_in :
      ((G.neighborFinset x).filter (fun z ↦ z ∈ C.support ∨ z = y₁)).card ≤ 3 := by
    have h1 := Finset.card_le_card hsub_aby1
    have h2 := Finset.card_insert_le a {b, y₁}
    have h3 := Finset.card_insert_le b {y₁}
    rw [Finset.card_singleton] at h3
    omega
  have hsplit : (G.neighborFinset x).card =
      ((G.neighborFinset x).filter (fun z ↦ z ∈ C.support ∨ z = y₁)).card +
      ((G.neighborFinset x).filter (fun z ↦ ¬ (z ∈ C.support ∨ z = y₁))).card :=
    (Finset.card_filter_add_card_filter_not (fun z ↦ z ∈ C.support ∨ z = y₁)).symm
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hpos : 0 <
      ((G.neighborFinset x).filter (fun z ↦ ¬ (z ∈ C.support ∨ z = y₁))).card := by omega
  obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, G.mem_neighborFinset, not_or] at hy₂
  exact ⟨y₁, y₂, Ne.symm hy₂.2.2, hy₁_notC, hy₂.2.1, hadj_y1, hy₂.1⟩

end BranchHelpers

/-! ### 3. Isomorphism of Terminal Unicyclic Graphs to $\mathbb{P}_n^k$ -/

section UnicyclicTerminalIsoLollipop

private def iso_of_adj_imp_of_card_edgeFinset_eq {α β : Type*} [Fintype α] [Fintype β]
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : α ≃ β) (hmap : ∀ a b : α, G₁.Adj a b → G₂.Adj (φ a) (φ b))
    (hcard : G₁.edgeFinset.card = G₂.edgeFinset.card) :
    G₁ ≃g G₂ := by
  let emb : Sym2 α ↪ Sym2 β :=
    ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  have hsub : G₁.edgeFinset.map emb ⊆ G₂.edgeFinset := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    induction e₀ using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at he₀
      exact G₂.mem_edgeFinset.mpr (hmap a b he₀)
  have heq_edges : G₁.edgeFinset.map emb = G₂.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hcard])
  refine { toEquiv := φ, map_rel_iff' := ?_ }
  intro a b
  refine ⟨fun hadj2 ↦ ?_, hmap a b⟩
  have hmem2 : emb s(a, b) ∈ G₁.edgeFinset.map emb := by
    rw [heq_edges]; exact G₂.mem_edgeFinset.mpr hadj2
  rw [Finset.mem_map] at hmem2
  obtain ⟨e₀, he₀, heq0⟩ := hmem2
  have heq_ab : e₀ = s(a, b) := Sym2.map.injective φ.injective heq0
  exact mem_edgeFinset.mp (heq_ab ▸ he₀)

/-- A connected unicyclic graph on `n` vertices with cycle length `n - k` (`1 ≤ k ≤ n - 3`)
whose cycle anchor `u₀` has degree `3`, all other cycle vertices have degree `2`, and all
non-cycle vertices have degree `≤ 2` is isomorphic to $\mathbb{P}_n^k$. -/
theorem nonempty_iso_lollipopGraph_of_unicyclic_terminal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : InBridgeClass G n k) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn3 : k ≤ n - 3)
    {u₀ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) (hC_len : C.length = n - k)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset)
    (hdeg_u0 : G.degree u₀ = 3)
    (hdeg_C : ∀ z ∈ C.support, z ≠ u₀ → G.degree z = 2)
    (hdeg_out : ∀ y ∉ C.support, G.degree y ≤ 2) :
    Nonempty (G ≃g lollipopGraph n k) := by
  classical
  have hk_ne : k ≠ n - 1 := by omega
  rcases hC_eq : C with _ | @⟨_, c_1, _, hadj_c0, C_rest⟩
  · exact absurd hC_eq hC.ne_nil
  · let e_C : Sym2 V := s(u₀, c_1)
    let T : SimpleGraph V := G.deleteEdges {e_C}
    have hT : T.IsTree := delete_cycle_edge_isTree hG.connected (hC_eq ▸ hC) hall_eq
    have hG_edge_card : G.edgeFinset.card = n :=
      card_edgeFinset_of_unique_cycle hG.card_eq hG.connected (hC_eq ▸ hC) hall_eq
    have hC_supp_eq : C.support = u₀ :: C_rest.support := by simp [hC_eq, Walk.support_cons]
    have hC_tail_nodup : C.support.tail.Nodup := hC.support_nodup
    have hC_supp_tail_eq : C.support.tail = C_rest.support := by simp [hC_supp_eq]
    have hC_tail_len : C.support.tail.length = n - k := by
      have h1 := Walk.length_support C
      rw [hC_supp_eq, List.length_cons, hC_len] at h1
      rw [hC_supp_tail_eq]
      omega
    have hu0_mem_rest : u₀ ∈ C_rest.support := Walk.end_mem_support C_rest
    let cycList : List V := u₀ :: C_rest.support.dropLast
    have hcycList_len : cycList.length = n - k := by
      have hlen_rest : C_rest.support.length = n - k := by
        rw [← hC_supp_tail_eq]; exact hC_tail_len
      simp [cycList, List.length_dropLast, hlen_rest]
      omega
    have h_rot1 : cycList.rotate 1 = C_rest.support := by
      have hne : C_rest.support ≠ [] := Walk.support_ne_nil C_rest
      have hlast : C_rest.support.getLast hne = u₀ := Walk.getLast_support C_rest
      have hdl := List.dropLast_append_getLast hne
      rw [hlast] at hdl
      simp [cycList, List.rotate_cons_succ, hdl]
    have hcycList_nodup : cycList.Nodup := by
      rw [← List.nodup_rotate (n := 1), h_rot1, ← hC_supp_tail_eq]
      exact hC_tail_nodup
    have hcycList_mem_iff : ∀ x : V, x ∈ cycList ↔ x ∈ C.support := by
      intro x
      rw [← List.mem_rotate (n := 1), h_rot1, hC_supp_eq, List.mem_cons]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hx0 ↦ hx0 ▸ hu0_mem_rest) id⟩
    have hwalk_step : ∀ {a b : V} (w : G.Walk a b) (i : ℕ) (hi : i + 1 < w.support.length),
        G.Adj w.support[i] w.support[i + 1] := by
      intro a b w
      induction w with
      | nil => intro i hi; simp at hi
      | @cons x y z hxy r ih =>
        intro i hi
        cases i with
        | zero =>
          cases r <;> exact hxy
        | succ j =>
          simp only [Walk.support_cons, List.length_cons] at hi ⊢
          exact ih j (by omega)
    have hcyc_adj : ∀ (j : ℕ) (hj : j < n - k),
        G.Adj (cycList[j]'(by omega))
          (cycList[(j + 1) % (n - k)]'(by rw [hcycList_len]; exact Nat.mod_lt _ (by omega))) := by
      intro j hj
      have hC_supp_len : C.support.length = n - k + 1 := by
        rw [Walk.length_support, hC_len]
      have hC_step := hwalk_step C j (by omega)
      have hj_cyc : cycList[j]'(by omega) = C.support[j]'(by omega) := by
        cases j with
        | zero => simp [cycList, hC_supp_eq]
        | succ j' => simp only [cycList, hC_supp_eq, List.getElem_cons_succ, List.getElem_dropLast]
      rcases eq_or_lt_of_le (show j + 1 ≤ n - k by omega) with hj_last | hj_mid
      · have hmod : (j + 1) % (n - k) = 0 := by rw [hj_last, Nat.mod_self]
        simp only [hmod]
        have hnk_eq' : C.support[j + 1]'(by omega) = u₀ := by
          have hlast := Walk.getLast_support C
          rw [List.getLast_eq_getElem] at hlast
          have hidx : C.support.length - 1 = j + 1 := by omega
          simp only [hidx] at hlast
          exact hlast
        have h_step_u0 : ∀ x : V, C.support[j + 1]'(by omega) = x → G.Adj C.support[j] x := by
          rintro x rfl
          exact hC_step
        rw [hj_cyc, show cycList[0]'(by omega) = u₀ by simp [cycList]]
        exact h_step_u0 u₀ hnk_eq'
      · have hidx_eq :
            cycList[(j + 1) % (n - k)]'(by rw [hcycList_len]; exact Nat.mod_lt _ (by omega)) =
              cycList[j + 1]'(by omega) := by
          congr 1
          exact Nat.mod_eq_of_lt hj_mid
        have hj1_cyc : cycList[j + 1]'(by omega) = C.support[j + 1]'(by omega) := by
          simp only [cycList, hC_supp_eq, List.getElem_cons_succ, List.getElem_dropLast]
        rw [hj_cyc, hidx_eq, hj1_cyc]
        exact hC_step
    let P_set : V → Prop := fun y ↦ y = u₀ ∨ y ∉ C.support
    let T_sub : SimpleGraph {y : V // P_set y} := T.induce {y : V | P_set y}
    have hno_cross : ∀ z ∈ C.support, z ≠ u₀ → ∀ w, G.Adj z w → w ∈ C.support := by
      intro z hz hzu0 w hzw
      by_contra hw_notC
      let C_rot : G.Walk z z := (C.dropUntil z hz).append (C.takeUntil z hz)
      obtain ⟨hC_rot, hC_rot_e⟩ := rotate_isCycle hC hz
      rcases hC_rot_eq : C_rot with _ | @⟨_, a, _, hadj_a, C_r⟩
      · exact absurd hC_rot_eq hC_rot.ne_nil
      · rcases hC_r_rev : C_r.reverse with _ | @⟨_, b, _, hadj_b, _⟩
        · have hnil : C_r = Walk.nil := by
            have := congrArg Walk.reverse hC_r_rev; simpa using this
          rw [hnil] at hC_rot_eq
          have h3 : 3 ≤ C_rot.length := hC_rot.three_le_length
          rw [hC_rot_eq, Walk.length_cons, Walk.length_nil] at h3
          omega
        · have ha_C : a ∈ C.support := by
            apply Walk.snd_mem_support_of_mem_edges C
            apply (hC_rot_e s(z, a)).mp
            change s(z, a) ∈ C_rot.edges
            rw [hC_rot_eq]
            simp
          have hb_C : b ∈ C.support := by
            have he_rev : s(z, b) ∈ C_r.reverse.edges := by simp [hC_r_rev]
            rw [Walk.edges_reverse, List.mem_reverse] at he_rev
            apply Walk.snd_mem_support_of_mem_edges C
            apply (hC_rot_e s(z, b)).mp
            change s(z, b) ∈ C_rot.edges
            rw [hC_rot_eq]
            simp [he_rev]
          have ha_ne_b : a ≠ b := by
            rintro rfl
            have htr : C_rot.IsTrail := hC_rot.isTrail
            rw [hC_rot_eq, Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htr
            apply htr.1
            have he_rev : s(z, a) ∈ C_r.reverse.edges := by simp [hC_r_rev]
            rwa [Walk.edges_reverse, List.mem_reverse] at he_rev
          have hcard3 : 2 < (G.neighborFinset z).card := by
            rw [Finset.two_lt_card]
            exact ⟨a, (G.mem_neighborFinset z a).mpr hadj_a,
              b, (G.mem_neighborFinset z b).mpr hadj_b,
              w, (G.mem_neighborFinset z w).mpr hzw,
              ha_ne_b, fun h ↦ hw_notC (h ▸ ha_C), fun h ↦ hw_notC (h ▸ hb_C)⟩
          rw [G.card_neighborFinset_eq_degree] at hcard3
          have := hdeg_C z hz hzu0
          omega
    have hTsub_conn : T_sub.Connected := by
      have : Nonempty {y : V // P_set y} := ⟨⟨u₀, Or.inl rfl⟩⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
      suffices h_to_u0 : ∀ x (hx : P_set x), T_sub.Reachable ⟨x, hx⟩ ⟨u₀, Or.inl rfl⟩ by
        exact (h_to_u0 a ha).trans (h_to_u0 b hb).symm
      intro x hx
      rcases hx with rfl | hx_notC
      · exact Reachable.rfl
      · obtain ⟨p⟩ := hT.connected.preconnected x u₀
        have hp_path : p.bypass.IsPath := Walk.bypass_isPath p
        have hp_in_P : ∀ v ∈ p.bypass.support, P_set v := by
          intro v hv
          by_cases hv_u0 : v = u₀
          · exact Or.inl hv_u0
          · right
            intro hvC
            obtain ⟨q1, q2, hq_eq⟩ := Walk.mem_support_iff_exists_append.mp hv
            have h_enters_u0 : ∀ {a b : V} (w : T.Walk a b),
                a ∉ C.support → b ∈ C.support → u₀ ∈ w.support := by
              intro a b w ha_notC hb_C
              induction w with
              | nil => exact absurd hb_C ha_notC
              | cons hxy r ih =>
                rename_i s t _
                by_cases ht_C : t ∈ C.support
                · have htu0 : t = u₀ := by
                    by_contra htu0
                    exact ha_notC (hno_cross t ht_C htu0 s (deleteEdges_adj.mp hxy).1.symm)
                  rw [Walk.support_cons, List.mem_cons]
                  exact Or.inr (htu0 ▸ Walk.start_mem_support r)
                · rw [Walk.support_cons, List.mem_cons]
                  exact Or.inr (ih ht_C hb_C)
            have hu0_q1 : u₀ ∈ q1.support := h_enters_u0 q1 hx_notC hvC
            have hu0_q2 : u₀ ∈ q2.support := Walk.end_mem_support q2
            have hq2_cons : q2.support = v :: q2.support.tail := by
              have hne := Walk.support_ne_nil q2
              have hhead := Walk.head_support q2
              conv_lhs => rw [← List.cons_head_tail hne, hhead]
            rw [hq2_cons, List.mem_cons] at hu0_q2
            have hu0_q2_tail : u₀ ∈ q2.support.tail := hu0_q2.resolve_left (Ne.symm hv_u0)
            have hnodup : (q1.support ++ q2.support.tail).Nodup := by
              rw [← Walk.support_append, ← hq_eq]
              exact hp_path.support_nodup
            exact (List.nodup_append.mp hnodup).2.2 u₀ hu0_q1 u₀ hu0_q2_tail rfl
        let p_sub : T_sub.Walk ⟨x, Or.inr hx_notC⟩ ⟨u₀, Or.inl rfl⟩ :=
          p.bypass.induce {y : V | P_set y} hp_in_P
        exact p_sub.reachable
    have hTsub_acyc : T_sub.IsAcyclic := by
      intro v p hp
      exact hT.isAcyclic _
        (hp.map (f := (Embedding.induce {y : V | P_set y}).toRelHom) Subtype.val_injective)
    have hTsub_tree : T_sub.IsTree := ⟨hTsub_conn, hTsub_acyc⟩
    have hTsub_card : Fintype.card {y : V // P_set y} = k + 1 := by
      have hcard_V := hG.card_eq
      have hC_fin_card : cycList.toFinset.card = n - k := by
        rw [List.toFinset_card_of_nodup hcycList_nodup, hcycList_len]
      have hsub_eq : Finset.univ.filter (fun y : V ↦ P_set y) =
          insert u₀ (Finset.univ \ cycList.toFinset) := by
        ext y
        simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_sdiff, List.mem_toFinset, hcycList_mem_iff]
      rw [Fintype.card_subtype, hsub_eq, Finset.card_insert_of_notMem, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hcard_V, hC_fin_card]
      · omega
      · simp [List.mem_toFinset, hcycList_mem_iff, Walk.start_mem_support]
    have hTsub_deg_u0 : T_sub.degree ⟨u₀, Or.inl rfl⟩ = 1 := by
      obtain ⟨y₁, hy₁_notC, hadj_u0_y1⟩ :=
        exists_neighbor_outside_cycle_of_three_le_degree hC hall_eq
          (Walk.start_mem_support C) (by omega)
      have hy1_P : P_set y₁ := Or.inr hy₁_notC
      have hy1_ne_u0 : y₁ ≠ u₀ := fun h ↦ hy₁_notC (h ▸ Walk.start_mem_support C)
      have hadj_sub : T_sub.Adj ⟨u₀, Or.inl rfl⟩ ⟨y₁, hy1_P⟩ := by
        change T.Adj u₀ y₁
        refine deleteEdges_adj.mpr ⟨hadj_u0_y1, fun heq ↦ ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
        · exact hy₁_notC (by simp [hC_eq, Walk.support_cons])
        · exact hy1_ne_u0 h2
      rw [← T_sub.card_neighborFinset_eq_degree]
      have hnb_eq : T_sub.neighborFinset ⟨u₀, Or.inl rfl⟩ = {⟨y₁, hy1_P⟩} := by
        ext ⟨z, hz⟩
        simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.mk.injEq]
        refine ⟨fun hadj_sub_z ↦ ?_, fun h ↦ (Subtype.ext h : (⟨z, hz⟩ : {y : V // P_set y}) =
          ⟨y₁, hy1_P⟩) ▸ hadj_sub⟩
        have hadj_z : G.Adj u₀ z := (deleteEdges_adj.mp hadj_sub_z).1
        by_contra hz_ne_y1
        have hz_notC : z ∉ C.support := by
          rcases hz with rfl | h
          · exact absurd rfl (G.ne_of_adj hadj_z)
          · exact h
        rcases hC_rev : C_rest.reverse with _ | @⟨_, c_last, _, hadj_clast, _⟩
        · have hnil : C_rest = Walk.nil := by
            have := congrArg Walk.reverse hC_rev; simpa using this
          rw [hnil] at hC_eq
          have hlen := congrArg Walk.length hC_eq
          have h3 := hC.three_le_length
          simp at hlen; omega
        · have hc1_C : c_1 ∈ C.support := by simp [hC_supp_eq]
          have hcl_C : c_last ∈ C.support := by
            have he_rev : s(u₀, c_last) ∈ C_rest.reverse.edges := by simp [hC_rev]
            rw [Walk.edges_reverse, List.mem_reverse] at he_rev
            exact Walk.snd_mem_support_of_mem_edges C
              (by rw [hC_eq, Walk.edges_cons]; exact List.mem_cons_of_mem _ he_rev)
          have hc1_ne_cl : c_1 ≠ c_last := by
            rintro rfl
            have htr := hC.isTrail
            rw [hC_eq, Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htr
            apply htr.1
            have he_rev : s(u₀, c_1) ∈ C_rest.reverse.edges := by simp [hC_rev]
            rwa [Walk.edges_reverse, List.mem_reverse] at he_rev
          have hcard4 : 4 ≤ (G.neighborFinset u₀).card := by
            have hsub4 : ({c_1, c_last, y₁, z} : Finset V) ⊆ G.neighborFinset u₀ := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset] at hw ⊢
              rcases hw with rfl | rfl | rfl | rfl
              · exact hadj_c0
              · exact hadj_clast
              · exact hadj_u0_y1
              · exact hadj_z
            have h1 : c_1 ∉ ({c_last, y₁, z} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hc1_ne_cl, fun h ↦ hy₁_notC (h ▸ hc1_C), fun h ↦ hz_notC (h ▸ hc1_C)⟩
            have h2 : c_last ∉ ({y₁, z} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ hy₁_notC (h ▸ hcl_C), fun h ↦ hz_notC (h ▸ hcl_C)⟩
            have h3 : y₁ ∉ ({z} : Finset V) := by simp [Ne.symm hz_ne_y1]
            have hc4 : ({c_1, c_last, y₁, z} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                Finset.card_insert_of_notMem h3, Finset.card_singleton]
            rw [← hc4]
            exact Finset.card_le_card hsub4
          rw [G.card_neighborFinset_eq_degree] at hcard4
          omega
      rw [hnb_eq, Finset.card_singleton]
    have hTsub_deg2 : ∀ v : {y : V // P_set y}, T_sub.degree v ≤ 2 := by
      rintro ⟨y, hy⟩
      by_cases hy_u0 : y = u₀
      · have hsub_eq : (⟨y, hy⟩ : {y : V // P_set y}) = ⟨u₀, Or.inl rfl⟩ := Subtype.ext hy_u0
        rw [hsub_eq, hTsub_deg_u0]
        omega
      · have hy_notC : y ∉ C.support := hy.resolve_left hy_u0
        have hle_G : T_sub.degree ⟨y, hy⟩ ≤ G.degree y := by
          rw [← T_sub.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          have hsub : (T_sub.neighborFinset ⟨y, hy⟩).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
              G.neighborFinset y := by
            intro w hw
            rw [Finset.mem_map] at hw
            obtain ⟨⟨z, hz⟩, hmem, rfl⟩ := hw
            rw [mem_neighborFinset] at hmem
            rw [G.mem_neighborFinset]
            exact (deleteEdges_adj.mp hmem).1
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
          exact Finset.card_le_card hsub
        exact hle_G.trans (hdeg_out y hy_notC)
    obtain ⟨ep0⟩ := hTsub_tree.nonempty_iso_pathGraph_of_degree_le_two hTsub_deg2
    let m_card := Fintype.card {y : V // P_set y}
    have hm_card : m_card = k + 1 := hTsub_card
    have hep0_u0_end : ep0 ⟨u₀, Or.inl rfl⟩ = ⟨0, by omega⟩ ∨
        ep0 ⟨u₀, Or.inl rfl⟩ = ⟨m_card - 1, by omega⟩ := by
      by_contra hnot
      push Not at hnot
      have hdeg_ep := ep0.degree_eq ⟨u₀, Or.inl rfl⟩
      rw [hTsub_deg_u0] at hdeg_ep
      have hv0 : (ep0 ⟨u₀, Or.inl rfl⟩ : ℕ) ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      have hvn : (ep0 ⟨u₀, Or.inl rfl⟩ : ℕ) ≠ m_card - 1 := fun h ↦ hnot.2 (Fin.ext h)
      let a1 : Fin m_card := ⟨(ep0 ⟨u₀, Or.inl rfl⟩ : ℕ) - 1, by omega⟩
      let a2 : Fin m_card := ⟨(ep0 ⟨u₀, Or.inl rfl⟩ : ℕ) + 1, by omega⟩
      have h1 : a1 ∈ (pathGraph m_card).neighborFinset (ep0 ⟨u₀, Or.inl rfl⟩) := by
        simp [mem_neighborFinset, pathGraph_adj, a1]; omega
      have h2 : a2 ∈ (pathGraph m_card).neighborFinset (ep0 ⟨u₀, Or.inl rfl⟩) := by
        simp [mem_neighborFinset, pathGraph_adj, a2]
      have hne12 : a1 ≠ a2 := by simp [Fin.ext_iff, a1, a2]
      have h2le : 2 ≤ (pathGraph m_card).degree (ep0 ⟨u₀, Or.inl rfl⟩) := by
        rw [← (pathGraph m_card).card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨a1, h1, a2, h2, hne12⟩
      rw [hdeg_ep] at h2le
      norm_num at h2le
    let e_tail : {y : V // P_set y} ≃ Fin (k + 1) :=
      (if ep0 ⟨u₀, Or.inl rfl⟩ = ⟨0, by omega⟩ then ep0.toEquiv
       else ep0.toEquiv.trans Fin.revPerm).trans (finCongr hm_card)
    have het_u0 : e_tail ⟨u₀, Or.inl rfl⟩ = ⟨0, by omega⟩ := by
      simp only [e_tail]
      split
      · next h => ext; simp [h]
      · next h =>
        rcases hep0_u0_end with h1 | h2
        · exact absurd h1 h
        · ext; simp [h2, Fin.rev]; omega
    have het_adj : ∀ a b : {y : V // P_set y},
        (pathGraph (k + 1)).Adj (e_tail a) (e_tail b) → G.Adj a.1 b.1 := by
      intro a b hab
      have hab' : (pathGraph m_card).Adj
          ((if ep0 ⟨u₀, Or.inl rfl⟩ = ⟨0, by omega⟩ then ep0.toEquiv
            else ep0.toEquiv.trans Fin.revPerm) a)
          ((if ep0 ⟨u₀, Or.inl rfl⟩ = ⟨0, by omega⟩ then ep0.toEquiv
            else ep0.toEquiv.trans Fin.revPerm) b) := by
        simpa [e_tail, pathGraph_adj] using hab
      have hTsub_adj : T_sub.Adj a b := by
        split at hab'
        · exact ep0.map_rel_iff'.mp hab'
        · rw [← ep0.map_rel_iff']
          simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, pathGraph_adj,
            Fin.revPerm_apply, Fin.val_rev] at hab' ⊢
          omega
      exact (deleteEdges_adj.mp hTsub_adj).1
    let f_fwd : Fin n → V := fun i ↦
      if hi : (i : ℕ) < n - k then
        cycList[(i : ℕ)]'(by omega)
      else
        (e_tail.symm ⟨(i : ℕ) - (n - k) + 1, by omega⟩).1
    have hf_inj : Function.Injective f_fwd := by
      intro i j hij
      dsimp only [f_fwd] at hij
      split_ifs at hij with hi hj hj
      · have hidx := (List.Nodup.getElem_inj_iff hcycList_nodup).mp hij
        exact Fin.ext hidx
      · exfalso
        have hmem_C : cycList[(i : ℕ)]'(by omega) ∈ C.support :=
          (hcycList_mem_iff _).mp (List.getElem_mem _)
        have hP := (e_tail.symm ⟨(j : ℕ) - (n - k) + 1, by omega⟩).2
        rw [← hij] at hP
        rcases hP with hu0_eq | hnotC
        · have h_eq_idx : (⟨(j : ℕ) - (n - k) + 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := by
            rw [← het_u0]
            apply e_tail.symm.injective
            rw [e_tail.symm_apply_apply]
            exact Subtype.ext (hij.symm.trans hu0_eq)
          injection h_eq_idx with hval
          omega
        · exact hnotC hmem_C
      · exfalso
        have hmem_C : cycList[(j : ℕ)]'(by omega) ∈ C.support :=
          (hcycList_mem_iff _).mp (List.getElem_mem _)
        have hP := (e_tail.symm ⟨(i : ℕ) - (n - k) + 1, by omega⟩).2
        rw [hij] at hP
        rcases hP with hu0_eq | hnotC
        · have h_eq_idx : (⟨(i : ℕ) - (n - k) + 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := by
            rw [← het_u0]
            apply e_tail.symm.injective
            rw [e_tail.symm_apply_apply]
            exact Subtype.ext (hij.trans hu0_eq)
          injection h_eq_idx with hval
          omega
        · exact hnotC hmem_C
      · have hsub_eq : e_tail.symm ⟨(i : ℕ) - (n - k) + 1, by omega⟩ =
            e_tail.symm ⟨(j : ℕ) - (n - k) + 1, by omega⟩ := Subtype.ext hij
        have hidx := e_tail.symm.injective hsub_eq
        injection hidx with hval
        exact Fin.ext (by omega)
    let φ : Fin n ≃ V := Equiv.ofBijective f_fwd
      ((Fintype.bijective_iff_injective_and_card f_fwd).mpr ⟨hf_inj, by simp [hG.card_eq]⟩)
    have hmap_adj : ∀ a b : Fin n, (lollipopGraph n k).Adj a b → G.Adj (φ a) (φ b) := by
      intro a b hab
      rw [lollipopGraph_adj_of_ne hk_ne] at hab
      change G.Adj (f_fwd a) (f_fwd b)
      dsimp only [f_fwd]
      rcases hab with ⟨ha_lt, hb_lt, hmod | hmod⟩ |
          ⟨_, ⟨ha0, hb_eq⟩ | ⟨hb0, ha_eq⟩⟩ | ⟨ha_ge, hb_ge, hstep | hstep⟩
      · rw [dite_eq_left ha_lt, dite_eq_left hb_lt]
        have heq_b : (b : ℕ) = ((a : ℕ) + 1) % (n - k) := hmod.symm
        simp only [heq_b]
        exact hcyc_adj (a : ℕ) ha_lt
      · rw [dite_eq_left ha_lt, dite_eq_left hb_lt]
        have heq_a : (a : ℕ) = ((b : ℕ) + 1) % (n - k) := hmod.symm
        simp only [heq_a]
        exact (hcyc_adj (b : ℕ) hb_lt).symm
      · have hb_not : ¬ (b : ℕ) < n - k := by omega
        rw [dite_eq_left (by omega : (a : ℕ) < n - k), dite_eq_right hb_not]
        have ha_idx : (a : ℕ) = 0 := ha0
        simp only [ha_idx, hb_eq]
        have hu0_eq : cycList[0]'(by omega) = (⟨u₀, Or.inl rfl⟩ : {y : V // P_set y}).1 := rfl
        rw [hu0_eq]
        refine het_adj ⟨u₀, Or.inl rfl⟩ (e_tail.symm ⟨n - k - (n - k) + 1, by omega⟩) ?_
        rw [het_u0, e_tail.apply_symm_apply, pathGraph_adj]
        left; simp
      · have ha_not : ¬ (a : ℕ) < n - k := by omega
        rw [dite_eq_right ha_not, dite_eq_left (by omega : (b : ℕ) < n - k)]
        have hb_idx : (b : ℕ) = 0 := hb0
        simp only [hb_idx, ha_eq]
        have hu0_eq : cycList[0]'(by omega) = (⟨u₀, Or.inl rfl⟩ : {y : V // P_set y}).1 := rfl
        rw [hu0_eq]
        refine (het_adj ⟨u₀, Or.inl rfl⟩ (e_tail.symm ⟨n - k - (n - k) + 1, by omega⟩) ?_).symm
        rw [het_u0, e_tail.apply_symm_apply, pathGraph_adj]
        left; simp
      · have ha_not : ¬ (a : ℕ) < n - k := by omega
        have hb_not : ¬ (b : ℕ) < n - k := by omega
        rw [dite_eq_right ha_not, dite_eq_right hb_not]
        refine het_adj _ _ ?_
        rw [e_tail.apply_symm_apply, e_tail.apply_symm_apply, pathGraph_adj]
        left; dsimp only; omega
      · have ha_not : ¬ (a : ℕ) < n - k := by omega
        have hb_not : ¬ (b : ℕ) < n - k := by omega
        rw [dite_eq_right ha_not, dite_eq_right hb_not]
        refine het_adj _ _ ?_
        rw [e_tail.apply_symm_apply, e_tail.apply_symm_apply, pathGraph_adj]
        right; dsimp only; omega
    have hcard_eq : (lollipopGraph n k).edgeFinset.card = G.edgeFinset.card := by
      rw [card_edgeFinset_lollipopGraph hk1 hkn3, hG_edge_card]
    exact ⟨(iso_of_adj_imp_of_card_edgeFinset_eq (lollipopGraph n k) G φ hmap_adj hcard_eq).symm⟩

end UnicyclicTerminalIsoLollipop

end Papers.arxiv_2208_09993

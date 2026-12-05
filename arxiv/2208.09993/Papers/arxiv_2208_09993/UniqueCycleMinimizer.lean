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

public import Papers.arxiv_2208_09993.CycleSwitches

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unicyclic Structure of Sombor Index Minimizers in $\mathbb{B}_n^k$

Formalizes Lemma 1 and Claim 1 of Sakander Hayat,
Muhammad Arshad, and Kinkar Chandra Das, *On the Sombor index of graphs with given connectivity
and number of bridges* (`arXiv:2208.09993`):

- `existsUnique_cycle_length_sub_of_min_somborIndex`: any graph $\Gamma \in \mathbb{B}_n^k$
  ($k < n - 1$) minimizing the Sombor index in $\mathbb{B}_n^k$ has pairwise edge-disjoint cycles
  (Claim 1), is unicyclic with a unique cycle of length $n - k$, and has $n$ edges.

## Main declarations

- `Papers.arxiv_2208_09993.existsUnique_cycle_length_sub_of_min_somborIndex`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 3:
  `existsUnique_cycle_length_sub_of_min_somborIndex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Cycle Neighbors and Bridge-Avoidance Helpers -/

section CycleHelpers

private lemma exists_walks_avoiding_edge_of_isPath {V : Type*} {G : SimpleGraph V}
    {a b x y : V} {Q : G.Walk a b} (hQ : Q.IsPath) (he : s(x, y) ∈ Q.edges) :
    ((G.deleteEdges {s(x, y)}).Reachable x a ∧ (G.deleteEdges {s(x, y)}).Reachable y b) ∨
    ((G.deleteEdges {s(x, y)}).Reachable x b ∧ (G.deleteEdges {s(x, y)}).Reachable y a) := by
  induction Q with
  | nil => simp at he
  | @cons u w v hadj Q' ih =>
    have hnd := hQ.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he_eq | he'
    · have hQ'_del : (G.deleteEdges {s(x, y)}).Reachable w v := by
        refine ⟨Q'.transfer _ fun f hf ↦ ?_⟩
        induction f using Sym2.ind with
        | _ p q =>
          rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨Q'.adj_of_mem_edges hf, fun h ↦ hnd.1 (by rw [← he_eq, ← h]; exact hf)⟩
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Reachable.rfl, hQ'_del⟩
      · exact Or.inr ⟨hQ'_del, Reachable.rfl⟩
    · have hadj_del : (G.deleteEdges {s(x, y)}).Adj u w := by
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hadj, fun h ↦ hnd.1 (by rw [h]; exact he')⟩
      rcases ih hQ.of_cons he' with ⟨hxw, hyv⟩ | ⟨hxv, hyw⟩
      · exact Or.inl ⟨hxw.trans (Adj.reachable hadj_del).symm, hyv⟩
      · exact Or.inr ⟨hxv, hyw.trans (Adj.reachable hadj_del).symm⟩

private lemma not_isBridge_of_path_with_alt_walk {V : Type*} {G : SimpleGraph V}
    {a b : V} {Q : G.Walk a b} (hQ : Q.IsPath) {p_alt : G.Walk a b}
    (hdisj : ∀ f ∈ p_alt.edges, f ∉ Q.edges) {e : Sym2 V} (he : e ∈ Q.edges) :
    ¬ G.IsBridge e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [isBridge_iff]
    intro hbr
    apply hbr
    have hp_del : (G.deleteEdges {s(x, y)}).Reachable a b := by
      refine ⟨p_alt.transfer _ fun f hf ↦ ?_⟩
      induction f using Sym2.ind with
      | _ p q =>
        rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨p_alt.adj_of_mem_edges hf, fun h ↦ hdisj _ hf (by rw [h]; exact he)⟩
    rcases exists_walks_avoiding_edge_of_isPath hQ he with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact (hxa.trans hp_del).trans hyb.symm
    · exact (hxb.trans hp_del.symm).trans hya.symm

/-- Edges of `p.takeUntil x hx` are a subset of `p.edges`. -/
theorem edges_takeUntil_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support)
    (e : Sym2 V) (he : e ∈ (p.takeUntil x hx).edges) : e ∈ p.edges := by
  have hspec := Walk.take_spec p hx
  rw [← hspec, Walk.edges_append, List.mem_append]
  exact Or.inl he

/-- Edges of `p.dropUntil x hx` are a subset of `p.edges`. -/
theorem edges_dropUntil_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support)
    (e : Sym2 V) (he : e ∈ (p.dropUntil x hx).edges) : e ∈ p.edges := by
  have hspec := Walk.take_spec p hx
  rw [← hspec, Walk.edges_append, List.mem_append]
  exact Or.inr he

/-- Concatenating two internally vertex-disjoint paths yields a path. -/
theorem isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun z hzp w hwq heq ↦ ?_⟩
  subst heq
  have hzb := hdisj z hzp (List.mem_of_mem_tail hwq)
  subst hzb
  have hnd := hq.support_nodup
  rcases q with _ | @⟨_, w0, _, hadj0, q0⟩
  · simp [Walk.support_nil] at hwq
  · rw [Walk.support_cons, List.tail_cons] at hwq
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 hwq

end CycleHelpers

/-! ### 2. Cycle Construction and Single-Cotree-Edge Characterization -/

section UniqueCycleCore

/-- Prepending a closing edge `hadj : G.Adj b a` to a path `p : G.Walk a b` forms a cycle. -/
theorem isCycle_of_path_cons {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hadj : G.Adj b a) (hnot : s(b, a) ∉ p.edges) :
    (Walk.cons hadj p).IsCycle where
  edges_nodup := by
    rw [Walk.edges_cons, List.nodup_cons]
    exact ⟨hnot, hp.isTrail.edges_nodup⟩
  ne_nil := by simp
  support_nodup := by
    rw [Walk.support_cons, List.tail_cons]
    exact hp.support_nodup

/-- A connected graph `G` with a spanning tree `T` whose cotree has cardinality `1` is unicyclic
with unique cycle of length `|V| - bridgeCount G` and edge count `|V|`. -/
theorem existsUnique_cycle_of_card_coTree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree)
    (hco : (G.coTree T).edgeFinset.card = 1) :
    ∃ (u₀ : V) (C : G.Walk u₀ u₀),
      C.IsCycle ∧ C.length = Fintype.card V - bridgeCount G ∧
      (∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.edges.toFinset = C.edges.toFinset) ∧
      G.edgeFinset.card = Fintype.card V := by
  classical
  obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hco
  have hc₀_mem : c₀ ∈ (G.coTree T).edgeFinset := by
    rw [hc₀_eq, Finset.mem_singleton]
  induction c₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have hc₀_adj : (G.coTree T).Adj u₀ v₀ := (mem_edgeFinset.mp hc₀_mem)
    let C : G.Walk v₀ v₀ := fundamentalCycle hTG hT hc₀_adj
    have hC_cyc : C.IsCycle := fundamentalCycle_isCycle hTG hT hc₀_adj
    have hC_edges : ∀ e, e ∈ C.edges ↔ e = s(u₀, v₀) ∨ e ∈ (hT.uniquePath u₀ v₀).edges :=
      fun e ↦ mem_fundamentalCycle_edges_iff hTG hT hc₀_adj
    have hedge_card : G.edgeFinset.card = Fintype.card V := by
      have h1 := card_edgeFinset_coTree_add_card_verts hTG hT
      rw [hco] at h1
      omega
    have huniq : ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.edges.toFinset = C.edges.toFinset := by
      intro u p hp
      have hc0_in_p : s(u₀, v₀) ∈ p.edges := by
        by_contra hnot
        have h_in_T : ∀ e ∈ p.edges, e ∈ T.edgeSet := by
          intro e he
          have heG : e ∈ G.edgeFinset := by
            induction e using Sym2.ind with
            | _ x y => exact G.mem_edgeFinset.mpr (p.adj_of_mem_edges he)
          have hnot_co : e ∉ (G.coTree T).edgeFinset := by
            rw [hc₀_eq, Finset.mem_singleton]
            exact fun h ↦ hnot (h ▸ he)
          rw [edgeFinset_coTree, Finset.mem_sdiff] at hnot_co
          have he_T : e ∈ T.edgeFinset := by tauto
          exact mem_edgeFinset.mp he_T
        let pT : T.Walk u u := p.transfer T fun e he ↦ h_in_T e he
        have hpT_cyc : pT.IsCycle := hp.transfer fun e he ↦ h_in_T e he
        rcases hpT_eq : pT with _ | @⟨_, w, _, hadj_T, q'⟩
        · exact hpT_cyc.ne_nil hpT_eq
        · rw [hpT_eq] at hpT_cyc
          have hbr_T : T.IsBridge s(u, w) := (isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) hadj_T
          exact (isBridge_iff_not_mem_cycle (T.mem_edgeSet.mpr hadj_T)).mp hbr_T
            (Walk.cons hadj_T q') hpT_cyc (by simp [Walk.edges_cons])
      obtain ⟨q_av, hq_av_path, hq_av_sub, hq_av_not⟩ :=
        exists_path_along_cycle_avoiding_edge hp hc0_in_p
      have hq_in_T : ∀ e ∈ q_av.edges, e ∈ T.edgeSet := by
        intro e he
        have heG : e ∈ G.edgeFinset := by
          induction e using Sym2.ind with
          | _ x y => exact G.mem_edgeFinset.mpr (q_av.adj_of_mem_edges he)
        have hnot_co : e ∉ (G.coTree T).edgeFinset := by
          rw [hc₀_eq, Finset.mem_singleton]
          exact fun h ↦ hq_av_not (h ▸ he)
        rw [edgeFinset_coTree, Finset.mem_sdiff] at hnot_co
        have he_T : e ∈ T.edgeFinset := by tauto
        exact mem_edgeFinset.mp he_T
      let qT : T.Walk u₀ v₀ := q_av.transfer T fun e he ↦ hq_in_T e he
      have hqT_path : qT.IsPath := hq_av_path.transfer fun e he ↦ hq_in_T e he
      have hqT_eq : qT = hT.uniquePath u₀ v₀ :=
        (hT.existsUnique_path u₀ v₀).unique hqT_path (hT.uniquePath_isPath u₀ v₀)
      have hq_edges_eq : q_av.edges = (hT.uniquePath u₀ v₀).edges := by
        rw [← hqT_eq, Walk.edges_transfer]
      ext e
      simp only [List.mem_toFinset, hC_edges]
      refine ⟨fun he_p ↦ ?_, fun he_C ↦ ?_⟩
      · by_cases hec0 : e = s(u₀, v₀)
        · exact Or.inl hec0
        · right
          have heG : e ∈ G.edgeFinset := by
            induction e using Sym2.ind with
            | _ x y => exact G.mem_edgeFinset.mpr (p.adj_of_mem_edges he_p)
          have he_T : e ∈ T.edgeSet := by
            have hnot_co : e ∉ (G.coTree T).edgeFinset := by
              rw [hc₀_eq, Finset.mem_singleton]
              exact hec0
            rw [edgeFinset_coTree, Finset.mem_sdiff] at hnot_co
            have he_Tf : e ∈ T.edgeFinset := by tauto
            exact mem_edgeFinset.mp he_Tf
          have hnot_brG : ¬ G.IsBridge e :=
            (isBridge_iff_not_mem_cycle (mem_edgeFinset.mp heG)).not.mpr (by
              push Not; exact ⟨u, p, hp, he_p⟩)
          have hex_c := (isBridge_iff_forall_not_mem_uniquePath_edges hTG hT he_T).not.mp hnot_brG
          push Not at hex_c
          obtain ⟨c, hc_mem, he_up⟩ := hex_c
          have hc_eq : c = s(u₀, v₀) := by
            have hc_f : c ∈ (G.coTree T).edgeFinset := mem_edgeFinset.mpr hc_mem
            rw [hc₀_eq, Finset.mem_singleton] at hc_f
            exact hc_f
          have h_up_eq : (hT.uniquePath c.out.1 c.out.2).edges.toFinset =
              (hT.uniquePath u₀ v₀).edges.toFinset := by
            have hout : s(c.out.1, c.out.2) = s(u₀, v₀) := c.out_eq.trans hc_eq
            generalize c.out.1 = a, c.out.2 = b at hout ⊢
            rw [Sym2.eq_iff] at hout
            rcases hout with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · have hp_eq : hT.uniquePath a b = (hT.uniquePath b a).reverse :=
                (hT.existsUnique_path a b).unique (hT.uniquePath_isPath a b)
                  (hT.uniquePath_isPath b a).reverse
              rw [hp_eq, Walk.edges_reverse]
              ext x; simp
          have hmem_f : e ∈ (hT.uniquePath u₀ v₀).edges.toFinset :=
            h_up_eq ▸ (List.mem_toFinset.mpr he_up)
          exact List.mem_toFinset.mp hmem_f
      · rcases he_C with rfl | he_up
        · exact hc0_in_p
        · rw [← hq_edges_eq] at he_up
          exact hq_av_sub e he_up
    have hbr_eq : bridgeFinset G = G.edgeFinset \ C.edges.toFinset := by
      ext e
      simp only [mem_bridgeFinset, Finset.mem_sdiff, mem_edgeFinset, List.mem_toFinset]
      refine ⟨fun ⟨heG, hbr⟩ ↦ ⟨heG, fun heC ↦ ?_⟩, fun ⟨heG, hnotC⟩ ↦ ⟨heG, ?_⟩⟩
      · exact (isBridge_iff_not_mem_cycle heG).mp hbr C hC_cyc heC
      · rw [isBridge_iff_not_mem_cycle heG]
        intro u p hp he_p
        have heq_f := huniq p hp
        have hmem_f : e ∈ C.edges.toFinset := heq_f ▸ (List.mem_toFinset.mpr he_p)
        exact hnotC (List.mem_toFinset.mp hmem_f)
    have hC_card : C.edges.toFinset.card = C.length := by
      rw [List.toFinset_card_of_nodup hC_cyc.isTrail.edges_nodup, Walk.length_edges]
    have hC_sub : C.edges.toFinset ⊆ G.edgeFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ x y => exact G.mem_edgeFinset.mpr (C.adj_of_mem_edges he)
    have hbr_card : bridgeCount G + C.length = Fintype.card V := by
      rw [bridgeCount_def, hbr_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub,
        hedge_card, hC_card]
      have := Finset.card_le_card hC_sub
      rw [hedge_card, hC_card] at this
      omega
    exact ⟨v₀, C, hC_cyc, by omega, huniq, hedge_card⟩

end UniqueCycleCore

/-! ### 3. Main Theorem of Section 3 (`Lemma 1`) -/

section LemmaUniqueCycle

/-- Deleting a chord `s(a, b)` of a cycle `C` strictly decreases the Sombor index within
`InBridgeClass G n k`. -/
theorem exists_inBridgeClass_lt_of_chord {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hG : InBridgeClass G n k)
    {u₀ a b : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle)
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hadj : G.Adj a b) (hnotC : s(a, b) ∉ C.edges) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      InBridgeClass G' n k ∧ G'.somborIndex < G.somborIndex := by
  classical
  let D : Finset (Sym2 V) := {s(a, b)}
  let E0 : Finset (Sym2 V) := ∅
  let G' := switchEdges G D E0
  have hC_in_G' : ∀ e ∈ C.edges, e ∈ (switchEdges G D E0).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, switchEdges_adj, D, E0, Finset.coe_singleton, Set.mem_singleton_iff,
        Finset.coe_empty, Set.mem_empty_iff_false, false_and, or_false]
      exact ⟨C.adj_of_mem_edges he, fun h ↦ hnotC (by rwa [← h])⟩
  let C' : (switchEdges G D E0).Walk u₀ u₀ :=
    C.transfer (switchEdges G D E0) fun e he ↦ hC_in_G' e he
  have hC'_cyc : C'.IsCycle := hC.transfer fun e he ↦ hC_in_G' e he
  have hC'_edges : C'.edges = C.edges := Walk.edges_transfer _ _
  have hC'_supp : C'.support = C.support := Walk.support_transfer _ _
  have hnot_br_ab : ¬ G.IsBridge s(a, b) := by
    obtain ⟨p, _, hp_edges⟩ := exists_path_along_cycle_between hC ha hb
    rw [isBridge_iff]
    intro hbr
    apply hbr
    refine ⟨p.transfer _ fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨p.adj_of_mem_edges he, fun h ↦ hnotC (hp_edges _ (by rwa [← h]))⟩
  have hG'_class : InBridgeClass G' n k := by
    refine inBridgeClass_switchEdges_of_cycle_reroute hG D E0 (C' := C') hC'_cyc
      (by simp [E0]) (by simp [E0])
      (fun e he ↦ by
        simp only [D, Finset.mem_singleton] at he
        subst he; rw [hC'_edges]; exact hnotC)
      (fun e he ↦ by
        simp only [D, Finset.mem_singleton] at he
        rwa [he])
      (fun x y hxy ↦ by
        simp only [D, Finset.mem_singleton, Sym2.eq_iff] at hxy
        rw [hC'_supp]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨hb, ha⟩)
      (fun e heC' heG hbrG ↦
        (isBridge_iff_not_mem_cycle heG).mp hbrG C hC (hC'_edges ▸ heC'))
      (by simp [E0])
  have hG'_eq : G' = G.deleteEdges {s(a, b)} := by
    ext x y
    simp [G', D, E0, switchEdges_adj, deleteEdges_adj]
  have hlt : G'.somborIndex < G.somborIndex := by
    convert somborIndex_deleteEdge_lt G hadj using 2
  exact ⟨G', inferInstance, hG'_class, hlt⟩

private lemma not_isCycle_of_sub_path {V : Type*}
    {G : SimpleGraph V} {a b u : V} (q : G.Walk a b) (hq : q.IsPath)
    (C_sub : G.Walk u u) (hsub : ∀ f ∈ C_sub.edges, f ∈ q.edges) :
    ¬ C_sub.IsCycle := by
  classical
  intro hcyc
  induction q generalizing u with
  | nil =>
    rcases C_sub with _ | @⟨_, w0, _, hadj0, q0⟩
    · exact hcyc.ne_nil rfl
    · have := hsub s(u, w0) (by simp [Walk.edges_cons])
      simp at this
  | @cons x y z hxy q' ih =>
    obtain ⟨hq'_path, hx_not_q'⟩ := (Walk.cons_isPath_iff hxy q').mp hq
    by_cases hx_in : x ∈ C_sub.support
    · obtain ⟨hC_rot, hC_rot_e⟩ := rotate_isCycle hcyc hx_in
      let C_rot := (C_sub.dropUntil x hx_in).append (C_sub.takeUntil x hx_in)
      obtain ⟨za, zb, hzab, hza_e, hzb_e⟩ :=
        cycle_exists_two_neighbors hC_rot (Walk.start_mem_support C_rot)
      have hza_q : s(x, za) ∈ (Walk.cons hxy q').edges :=
        hsub _ ((hC_rot_e _).mp hza_e)
      have hzb_q : s(x, zb) ∈ (Walk.cons hxy q').edges :=
        hsub _ ((hC_rot_e _).mp hzb_e)
      have h_eq_y : ∀ w, s(x, w) ∈ (Walk.cons hxy q').edges → w = y := by
        intro w hw
        rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hw
        rcases hw with (⟨_, rfl⟩ | ⟨h1, _⟩) | hw'
        · rfl
        · exact absurd h1 (G.ne_of_adj hxy)
        · exact absurd (Walk.fst_mem_support_of_mem_edges q' hw') hx_not_q'
      exact hzab ((h_eq_y za hza_q).trans (h_eq_y zb hzb_q).symm)
    · refine ih hq'_path C_sub (fun f hf ↦ ?_) hcyc
      have hf_q := hsub f hf
      rw [Walk.edges_cons, List.mem_cons] at hf_q
      rcases hf_q with rfl | hf'
      · exact absurd (Walk.fst_mem_support_of_mem_edges C_sub hf) hx_in
      · exact hf'

private lemma mem_edges_of_mem_cycle_sub_ne {V : Type*}
    {G : SimpleGraph V} {u₀ u_1 u_l : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle)
    (hul_C : s(u_1, u_l) ∈ C.edges) (p_av : G.Walk u_l u_1)
    (hp_av_path : p_av.IsPath) (hp_av_sub : ∀ f ∈ p_av.edges, f ∈ C.edges)
    (hp_av_not : s(u_1, u_l) ∉ p_av.edges)
    {e : Sym2 V} (heC : e ∈ C.edges) (hene : e ≠ s(u_1, u_l)) :
    e ∈ p_av.edges := by
  classical
  by_contra he_not
  have hadj_1l : G.Adj u_1 u_l := C.adj_of_mem_edges hul_C
  have hcyc_p : (Walk.cons hadj_1l p_av).IsCycle :=
    isCycle_of_path_cons hp_av_path hadj_1l hp_av_not
  induction e using Sym2.ind with
  | _ ea eb =>
    have hea : ea ∈ C.support := Walk.fst_mem_support_of_mem_edges C heC
    obtain ⟨hC_ea, hC_ea_e⟩ := rotate_isCycle hC hea
    let C_ea := (C.dropUntil ea hea).append (C.takeUntil ea hea)
    change C_ea.IsCycle at hC_ea
    change ∀ f, f ∈ C_ea.edges ↔ f ∈ C.edges at hC_ea_e
    have he_in_ea : s(ea, eb) ∈ C_ea.edges := (hC_ea_e _).mpr heC
    rcases hC_ea_eq : C_ea with _ | @⟨_, w, _, hadj_w, q_ea⟩
    · exact absurd hC_ea_eq hC_ea.ne_nil
    · rw [hC_ea_eq] at hC_ea he_in_ea hC_ea_e
      have hq_ea_path : q_ea.IsPath := by
        rw [Walk.isPath_def]; simpa [Walk.support_cons] using hC_ea.support_nodup
      by_cases hweb : w = eb
      · subst hweb
        refine not_isCycle_of_sub_path q_ea hq_ea_path (Walk.cons hadj_1l p_av)
          (fun f hf ↦ ?_) hcyc_p
        have hfC : f ∈ C.edges := by
          rw [Walk.edges_cons, List.mem_cons] at hf
          rcases hf with rfl | hf'
          · exact hul_C
          · exact hp_av_sub f hf'
        have hf_ea : f ∈ (Walk.cons hadj_w q_ea).edges := (hC_ea_e f).mpr hfC
        rw [Walk.edges_cons, List.mem_cons] at hf_ea
        rcases hf_ea with h_eq | hf'
        · exfalso
          rw [Walk.edges_cons, List.mem_cons] at hf
          rcases hf with h1 | h2
          · exact hene (h_eq.symm.trans h1)
          · exact he_not (h_eq ▸ h2)
        · exact hf'
      · rcases hq_rev : q_ea.reverse with _ | @⟨_, v_last, _, hadj_last, q_init_rev⟩
        · have hnil : q_ea = Walk.nil := by
            have := congrArg Walk.reverse hq_rev; simpa using this
          rw [hnil] at he_in_ea
          rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he_in_ea
          rcases he_in_ea with (⟨_, rfl⟩ | ⟨h1, _⟩) | h2
          · exact hweb rfl
          · exact G.ne_of_adj hadj_w h1
          · simp at h2
        · let q_init := q_init_rev.reverse
          have hq_ea_eq : q_ea = q_init.append (Walk.cons hadj_last.symm Walk.nil) := by
            have := congrArg Walk.reverse hq_rev
            simpa [q_init, Walk.reverse_cons] using this
          have hq_init_path : q_init.IsPath := (hq_ea_eq ▸ hq_ea_path).of_append_left
          have hv_not_init : ea ∉ q_init.support := by
            have hnd := hq_ea_path.support_nodup
            rw [hq_ea_eq, Walk.support_append, Walk.support_cons, Walk.support_nil,
              List.tail_cons, List.nodup_append] at hnd
            exact fun h ↦ hnd.2.2 ea h ea (List.mem_singleton.mpr rfl) rfl
          have hv_eq_eb : v_last = eb := by
            rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he_in_ea
            rcases he_in_ea with (⟨_, rfl⟩ | ⟨h1, _⟩) | h2
            · exact absurd rfl hweb
            · exact absurd h1 (G.ne_of_adj hadj_w)
            · rw [hq_ea_eq, Walk.edges_append, List.mem_append] at h2
              rcases h2 with h_in_1 | h_in_2
              · exact absurd (Walk.fst_mem_support_of_mem_edges q_init h_in_1) hv_not_init
              · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
                  Sym2.eq_iff] at h_in_2
                rcases h_in_2 with ⟨_, h_eb_ea⟩ | ⟨_, rfl⟩
                · subst h_eb_ea
                  exact absurd rfl (G.ne_of_adj (C.adj_of_mem_edges heC))
                · rfl
          subst hv_eq_eb
          let q_full := Walk.cons hadj_w q_init
          have hq_full_path : q_full.IsPath :=
            (Walk.cons_isPath_iff hadj_w q_init).mpr ⟨hq_init_path, hv_not_init⟩
          refine not_isCycle_of_sub_path q_full hq_full_path (Walk.cons hadj_1l p_av)
            (fun f hf ↦ ?_) hcyc_p
          have hfC : f ∈ C.edges := by
            rw [Walk.edges_cons, List.mem_cons] at hf
            rcases hf with rfl | hf'
            · exact hul_C
            · exact hp_av_sub f hf'
          have hf_ea : f ∈ (Walk.cons hadj_w q_ea).edges := (hC_ea_e f).mpr hfC
          rw [Walk.edges_cons, List.mem_cons] at hf_ea
          rcases hf_ea with rfl | hf'
          · simp [q_full, Walk.edges_cons]
          · rw [hq_ea_eq, Walk.edges_append, List.mem_append] at hf'
            rcases hf' with h1 | h2
            · simp [q_full, Walk.edges_cons, h1]
            · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at h2
              rw [Sym2.eq_swap] at h2
              exfalso
              rw [Walk.edges_cons, List.mem_cons] at hf
              rcases hf with h1 | h2'
              · exact hene (h2.symm.trans h1)
              · exact he_not (h2 ▸ h2')

/-- Rerouting a cycle `C` along an ear `Q` via the $\gamma$-operation decreases the Sombor index
within `InBridgeClass G n k`. -/
theorem exists_inBridgeClass_lt_of_ear {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hG : InBridgeClass G n k)
    {u₀ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle)
    (hchordless : ∀ x ∈ C.support, ∀ y ∈ C.support, G.Adj x y → s(x, y) ∈ C.edges)
    (hex_ear : ∃ (x y : V) (Q : G.Walk x y),
      Q.IsPath ∧ x ∈ C.support ∧ y ∈ C.support ∧ x ≠ y ∧ 2 ≤ Q.length ∧
      ∀ e ∈ Q.edges, e ∉ C.edges) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      InBridgeClass G' n k ∧ G'.somborIndex < G.somborIndex := by
  classical
  let P : ℕ → Prop := fun len ↦ ∃ (x y : V) (Q : G.Walk x y),
    Q.IsPath ∧ x ∈ C.support ∧ y ∈ C.support ∧ x ≠ y ∧ 2 ≤ len ∧ Q.length = len ∧
    ∀ e ∈ Q.edges, e ∉ C.edges
  have hP_ex : ∃ len, P len := by
    obtain ⟨x, y, Q, hQ, hx, hy, hxy, hlen, hnot⟩ := hex_ear
    exact ⟨Q.length, x, y, Q, hQ, hx, hy, hxy, hlen, rfl, hnot⟩
  let m := Nat.find hP_ex
  obtain ⟨u_1, u_r, Q, hQ_path, hu1_C, hur_C, hu1_ne_ur, hm_ge2, hQ_len, hQ_notC⟩ :=
    Nat.find_spec hP_ex
  rcases hQ_rev : Q.reverse with _ | @⟨_, u_prev, _, h_pr_symm, Q'_rev⟩
  · have hQ_nil : Q = Walk.nil := by
      have := congrArg Walk.reverse hQ_rev
      simpa using this
    rw [hQ_nil] at hQ_len; simp at hQ_len; omega
  let Q' : G.Walk u_1 u_prev := Q'_rev.reverse
  have hQ_eq : Q = Q'.append (Walk.cons h_pr_symm.symm Walk.nil) := by
    have := congrArg Walk.reverse hQ_rev
    simpa [Q', Walk.reverse_cons] using this
  have hQ'_path : Q'.IsPath := by
    have h1 : (Q'.append (Walk.cons h_pr_symm.symm Walk.nil)).IsPath := hQ_eq ▸ hQ_path
    exact h1.of_append_left
  have hQ'_len : Q'.length + 1 = m := by
    dsimp only [m]
    rw [← hQ_len, hQ_eq, Walk.length_append, Walk.length_cons, Walk.length_nil]
  have hQ'_edges_sub : ∀ e ∈ Q'.edges, e ∈ Q.edges := by
    intro e he
    rw [hQ_eq, Walk.edges_append, List.mem_append]
    exact Or.inl he
  have hQ'_internal_notC : ∀ z ∈ Q'.support, z ≠ u_1 → z ∉ C.support := by
    intro z hz hzu1 hzC
    obtain ⟨Qz, hQz_eq⟩ : ∃ Qz : G.Walk u_1 z, Qz = Q'.takeUntil z hz := ⟨_, rfl⟩
    have hQz_path : Qz.IsPath := hQz_eq ▸ hQ'_path.takeUntil hz
    have hQz_notC : ∀ e ∈ Qz.edges, e ∉ C.edges := fun e he ↦
      hQ_notC e (hQ'_edges_sub e (edges_takeUntil_subset Q' hz e (hQz_eq ▸ he)))
    have hQz_len_lt : Qz.length < m := by
      have h1 := Walk.length_takeUntil_le_length Q' hz
      rw [hQz_eq]
      dsimp only [m]
      omega
    rcases Qz with _ | @⟨_, w, _, hadj_w, Qz'⟩
    · exact hzu1 rfl
    · rcases Qz' with _ | @⟨_, w2, _, hadj_w2, Qz''⟩
      · have he_in_C : s(u_1, z) ∈ C.edges := hchordless u_1 hu1_C z hzC hadj_w
        exact hQz_notC s(u_1, z) (by simp [Walk.edges_cons]) he_in_C
      · have hQz_ge2 :
            2 ≤ (Walk.cons hadj_w (Walk.cons hadj_w2 Qz'')).length := by simp
        exact Nat.find_min hP_ex hQz_len_lt
          ⟨u_1, z, Walk.cons hadj_w (Walk.cons hadj_w2 Qz''), hQz_path, hu1_C, hzC, hzu1.symm,
            hQz_ge2, rfl, hQz_notC⟩
  have hup_ne_u1 : u_prev ≠ u_1 := by
    rintro rfl
    rcases hQ'_eq : Q' with _ | @⟨_, w0, _, h0, q0⟩
    · rw [hQ'_eq] at hQ'_len; simp at hQ'_len; omega
    · have hnd := hQ'_eq ▸ hQ'_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.end_mem_support q0)
  have hup_notC : u_prev ∉ C.support :=
    hQ'_internal_notC u_prev (Walk.end_mem_support Q') hup_ne_u1
  obtain ⟨w_a, w_b, hwa_ne_wb, hwa_C, hwb_C⟩ := cycle_exists_two_neighbors hC hu1_C
  have hex_ul : ∃ u_l : V, u_l ≠ u_r ∧ s(u_1, u_l) ∈ C.edges := by
    by_cases hwa_ur : w_a = u_r
    · exact ⟨w_b, fun h ↦ hwa_ne_wb (hwa_ur.trans h.symm), hwb_C⟩
    · exact ⟨w_a, hwa_ur, hwa_C⟩
  obtain ⟨u_l, hul_ne_ur, hul_C⟩ := hex_ul
  have hadj_1l : G.Adj u_1 u_l := C.adj_of_mem_edges hul_C
  have hul_C_supp : u_l ∈ C.support := Walk.snd_mem_support_of_mem_edges C hul_C
  have hul_ne_u1 : u_l ≠ u_1 := (G.ne_of_adj hadj_1l).symm
  have hup_ne_ul : u_prev ≠ u_l := fun h ↦ hup_notC (h ▸ hul_C_supp)
  have hup_ne_ur : u_prev ≠ u_r := fun h ↦ hup_notC (h ▸ hur_C)
  obtain ⟨p_av, hp_av_path, hp_av_sub, hp_av_not⟩ :=
    exists_path_along_cycle_avoiding_edge hC hul_C
  have hp_av_C_supp : ∀ z ∈ p_av.support, z ∈ C.support := by
    have h_edge_of_supp : ∀ {a b : V} (q : G.Walk a b) (z : V),
        z ∈ q.support → z ≠ a → ∃ e ∈ q.edges, z ∈ e := by
      intro a b q z hz hza
      induction q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact absurd hz hza
      | @cons x y w hxy q' ih =>
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact absurd rfl hza
        · by_cases hzy : z = y
          · subst hzy; exact ⟨s(x, z), by simp [Walk.edges_cons], Sym2.mem_mk_right _ _⟩
          · obtain ⟨e, he, hze⟩ := ih hz' hzy
            exact ⟨e, by simp [Walk.edges_cons, he], hze⟩
    intro z hz
    by_cases hzu1 : z = u_1
    · subst hzu1; exact hu1_C
    · obtain ⟨e, he_p, hze⟩ := h_edge_of_supp p_av z hz hzu1
      have he_C := hp_av_sub e he_p
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.mem_iff] at hze
        rcases hze with rfl | rfl
        · exact Walk.fst_mem_support_of_mem_edges C he_C
        · exact Walk.snd_mem_support_of_mem_edges C he_C
  let p_concat : G.Walk u_l u_prev := p_av.reverse.append Q'
  have hp_concat_path : p_concat.IsPath := by
    refine isPath_append_of_disjoint hp_av_path.reverse hQ'_path fun z hz1 hz2 ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    by_contra hzu1
    exact hQ'_internal_notC z hz2 hzu1 (hp_av_C_supp z hz1)
  have h_ur_mem : u_r ∈ p_concat.support := by
    have hp_rev_sub : ∀ f ∈ p_av.reverse.edges, f ∈ C.edges := fun f hf ↦
      hp_av_sub f (by rwa [Walk.edges_reverse, List.mem_reverse] at hf)
    have hp_rev_not : s(u_1, u_l) ∉ p_av.reverse.edges := by
      rwa [Walk.edges_reverse, List.mem_reverse]
    have hur_pav : u_r ∈ p_av.support := by
      obtain ⟨za, zb, hzab, hza_C, hzb_C⟩ := cycle_exists_two_neighbors hC hur_C
      have h_one : s(u_r, za) ∈ p_av.reverse.edges ∨ s(u_r, zb) ∈ p_av.reverse.edges := by
        by_cases h1 : s(u_r, za) = s(u_1, u_l)
        · right
          refine mem_edges_of_mem_cycle_sub_ne hC hul_C p_av.reverse hp_av_path.reverse
            hp_rev_sub hp_rev_not hzb_C fun h2 ↦ ?_
          rw [Sym2.eq_iff] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hzab h4.symm
          · exact hul_ne_ur h3.symm
          · exact hul_ne_ur rfl
          · exact hzab h4.symm
        · exact Or.inl (mem_edges_of_mem_cycle_sub_ne hC hul_C p_av.reverse
            hp_av_path.reverse hp_rev_sub hp_rev_not hza_C h1)
      rcases h_one with h_in | h_in
      · rw [Walk.edges_reverse, List.mem_reverse] at h_in
        exact Walk.fst_mem_support_of_mem_edges p_av h_in
      · rw [Walk.edges_reverse, List.mem_reverse] at h_in
        exact Walk.fst_mem_support_of_mem_edges p_av h_in
    simp only [p_concat, Walk.support_append, Walk.support_reverse, List.mem_append,
      List.mem_reverse]
    exact Or.inl hur_pav
  have hnot_pl_in_concat : s(u_prev, u_l) ∉ p_concat.edges := by
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, not_or]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · exact hup_notC (hp_av_C_supp u_prev (Walk.fst_mem_support_of_mem_edges p_av hmem))
    · exact hQ'_internal_notC u_l (Walk.snd_mem_support_of_mem_edges Q' hmem)
        hul_ne_u1 hul_C_supp
  have hnot_pr_in_concat : s(u_prev, u_r) ∉ p_concat.edges := by
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, not_or]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · exact hup_notC (hp_av_C_supp u_prev (Walk.fst_mem_support_of_mem_edges p_av hmem))
    · have hQ_nodup := hQ_path.isTrail.edges_nodup
      rw [hQ_eq, Walk.edges_append, List.nodup_append] at hQ_nodup
      exact hQ_nodup.2.2 s(u_prev, u_r) hmem s(u_prev, u_r) (by simp) rfl
  have hnot_1l_in_concat : s(u_1, u_l) ∉ p_concat.edges := by
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, not_or]
    exact ⟨hp_av_not, fun hmem ↦ hQ_notC s(u_1, u_l) (hQ'_edges_sub _ hmem) hul_C⟩
  have h_pr_not_bridge : ¬ G.IsBridge s(u_prev, u_r) := by
    obtain ⟨p_1r, _, hp1r_edges⟩ := exists_path_along_cycle_between hC hu1_C hur_C
    rw [isBridge_iff]
    intro hreach
    have hp_del : (G.deleteEdges {s(u_prev, u_r)}).Reachable u_prev u_r := by
      refine ⟨(Q'.reverse.append p_1r).transfer _ fun e he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
        rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
        rcases he with he1 | he2
        · refine ⟨Q'.reverse.adj_of_mem_edges (by rwa [Walk.edges_reverse, List.mem_reverse]), ?_⟩
          have hQ_nodup := hQ_path.isTrail.edges_nodup
          rw [hQ_eq, Walk.edges_append, List.nodup_append] at hQ_nodup
          intro heq
          exact hQ_nodup.2.2 s(u_prev, u_r) (heq ▸ he1) s(u_prev, u_r) (by simp) rfl
        · refine ⟨p_1r.adj_of_mem_edges he2, fun heq ↦ hup_notC ?_⟩
          have heC : s(u_prev, u_r) ∈ C.edges := hp1r_edges _ (by rwa [← heq])
          exact Walk.fst_mem_support_of_mem_edges C heC
    exact hreach hp_del
  have h_1l_not_bridge : ¬ G.IsBridge s(u_1, u_l) := by
    rw [isBridge_iff]
    intro hreach
    have hp_del : (G.deleteEdges {s(u_1, u_l)}).Reachable u_1 u_l := by
      refine ⟨p_av.transfer _ fun e he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨p_av.adj_of_mem_edges he, fun heq ↦ hp_av_not (by rwa [← heq])⟩
    exact hreach hp_del
  by_cases h_adj_pl : G.Adj u_prev u_l
  · let D : Finset (Sym2 V) := {s(u_prev, u_r)}
    let A0 : Finset (Sym2 V) := ∅
    let G' := switchEdges G D A0
    have hp_concat_G' : ∀ e ∈ p_concat.edges, e ∈ (switchEdges G D A0).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeSet, switchEdges_adj, D, A0, Finset.coe_singleton,
          Set.mem_singleton_iff, Finset.coe_empty, Set.mem_empty_iff_false, false_and, or_false]
        exact ⟨p_concat.adj_of_mem_edges he, fun h ↦ hnot_pr_in_concat (by rwa [← h])⟩
    have hadj_pl' : (switchEdges G D A0).Adj u_prev u_l := by
      simp only [switchEdges_adj, D, A0, Finset.coe_singleton, Set.mem_singleton_iff,
        Finset.coe_empty, Set.mem_empty_iff_false, false_and, or_false]
      refine ⟨h_adj_pl, ?_⟩
      rw [Sym2.eq_iff]
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hul_ne_ur h2
      · exact hup_ne_ur h1
    let p_G' : (switchEdges G D A0).Walk u_l u_prev :=
      p_concat.transfer (switchEdges G D A0) fun e he ↦ hp_concat_G' e he
    let C' : (switchEdges G D A0).Walk u_prev u_prev := Walk.cons hadj_pl' p_G'
    have hC'_cyc : C'.IsCycle := by
      refine isCycle_of_path_cons
        (hp_concat_path.transfer fun e he ↦ hp_concat_G' e he) hadj_pl' ?_
      rw [Walk.edges_transfer]
      exact hnot_pl_in_concat
    have hC'_supp : C'.support = u_prev :: p_concat.support := by
      simp [C', p_G', Walk.support_cons, Walk.support_transfer]
    have hG'_class : InBridgeClass G' n k := by
      refine inBridgeClass_switchEdges_of_cycle_reroute hG D A0 (C' := C') hC'_cyc
        (by simp [A0]) (by simp [A0])
        (fun e he ↦ by
          simp only [D, Finset.mem_singleton] at he
          subst he
          simp only [C', p_G', Walk.edges_cons, Walk.edges_transfer, List.mem_cons, Sym2.eq_iff]
          rintro ((⟨_, h2⟩ | ⟨h1, _⟩) | hmem)
          · exact hul_ne_ur h2.symm
          · exact hup_ne_ul h1
          · exact hnot_pr_in_concat hmem)
        (fun e he ↦ by
          simp only [D, Finset.mem_singleton] at he
          rwa [he])
        (fun x y hxy ↦ by
          simp only [D, Finset.mem_singleton, Sym2.eq_iff] at hxy
          rw [hC'_supp]
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ h_ur_mem⟩
          · exact ⟨List.mem_cons_of_mem _ h_ur_mem, List.mem_cons_self⟩)
        (fun e heC' heG hbrG ↦ by
          let C_G : G.Walk u_prev u_prev := Walk.cons h_adj_pl p_concat
          have hCG_cyc : C_G.IsCycle :=
            isCycle_of_path_cons hp_concat_path h_adj_pl hnot_pl_in_concat
          have hCG_edges : C_G.edges = C'.edges := by
            simp [C_G, C', p_G', Walk.edges_cons, Walk.edges_transfer]
          exact (isBridge_iff_not_mem_cycle heG).mp hbrG C_G hCG_cyc
            (hCG_edges ▸ heC'))
        (by simp [A0])
    have hG'_eq : G' = G.deleteEdges {s(u_prev, u_r)} := by
      ext x y; simp [G', D, A0, switchEdges_adj, deleteEdges_adj]
    have hlt : G'.somborIndex < G.somborIndex := by
      convert somborIndex_deleteEdge_lt G h_pr_symm.symm using 2
    exact ⟨G', inferInstance, hG'_class, hlt⟩
  · let D : Finset (Sym2 V) := {s(u_prev, u_r), s(u_1, u_l)}
    let A : Finset (Sym2 V) := {s(u_prev, u_l)}
    let G' := switchEdges G D A
    have hG'_gamma : switchEdges G D A = gammaSwitch G u_prev u_r u_1 u_l := by
      ext a b
      simp [D, A, gammaSwitch_adj, switchEdges_adj]
    have hp_concat_G' : ∀ e ∈ p_concat.edges, e ∈ (switchEdges G D A).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, hG'_gamma, gammaSwitch_adj]
        refine Or.inl ⟨p_concat.adj_of_mem_edges he, ?_⟩
        rintro (h1 | h2)
        · exact hnot_pr_in_concat (h1 ▸ he)
        · exact hnot_1l_in_concat (h2 ▸ he)
    have hadj_pl' : (switchEdges G D A).Adj u_prev u_l := by
      rw [hG'_gamma, gammaSwitch_adj]
      exact Or.inr ⟨rfl, hup_ne_ul⟩
    let p_G' : (switchEdges G D A).Walk u_l u_prev :=
      p_concat.transfer (switchEdges G D A) fun e he ↦ hp_concat_G' e he
    let C' : (switchEdges G D A).Walk u_prev u_prev := Walk.cons hadj_pl' p_G'
    have hC'_cyc : C'.IsCycle := by
      refine isCycle_of_path_cons
        (hp_concat_path.transfer fun e he ↦ hp_concat_G' e he) hadj_pl' ?_
      rw [Walk.edges_transfer]
      exact hnot_pl_in_concat
    have hC'_supp : C'.support = u_prev :: p_concat.support := by
      simp [C', p_G', Walk.support_cons, Walk.support_transfer]
    have hG'_class : InBridgeClass G' n k := by
      refine inBridgeClass_switchEdges_of_cycle_reroute hG D A (C' := C') hC'_cyc
        (fun e he ↦ by
          simp only [A, Finset.mem_singleton] at he
          subst he
          simp [C', Walk.edges_cons])
        (fun e he ↦ by
          simp only [A, Finset.mem_singleton] at he
          subst he
          exact h_adj_pl)
        (fun e he ↦ by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
          simp only [C', p_G', Walk.edges_cons, Walk.edges_transfer, List.mem_cons, not_or]
          rcases he with rfl | rfl
          · refine ⟨?_, hnot_pr_in_concat⟩
            rw [Sym2.eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact hul_ne_ur h.symm
            · exact hup_ne_ul h
          · refine ⟨?_, hnot_1l_in_concat⟩
            rw [Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hup_ne_u1 h.symm
            · exact hup_ne_ul h.symm)
        (fun e he ↦ by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact h_pr_not_bridge
          · exact h_1l_not_bridge)
        (fun x y hxy ↦ by
          simp only [D, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hxy
          rw [hC'_supp]
          have h_u1_mem : u_1 ∈ p_concat.support := by
            simp only [p_concat, Walk.support_append, List.mem_append]
            exact Or.inl (Walk.end_mem_support p_av.reverse)
          have h_ul_mem : u_l ∈ p_concat.support := by
            simp only [p_concat, Walk.support_append, List.mem_append]
            exact Or.inl (Walk.start_mem_support p_av.reverse)
          rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ h_ur_mem⟩
          · exact ⟨List.mem_cons_of_mem _ h_ur_mem, List.mem_cons_self⟩
          · exact ⟨List.mem_cons_of_mem _ h_u1_mem, List.mem_cons_of_mem _ h_ul_mem⟩
          · exact ⟨List.mem_cons_of_mem _ h_ul_mem, List.mem_cons_of_mem _ h_u1_mem⟩)
        (fun e heC' heG hbrG ↦ by
          obtain ⟨p_1r, _, hp1r_edges⟩ := exists_path_along_cycle_between hC hu1_C hur_C
          dsimp only [C', p_G', p_concat] at heC'
          simp only [Walk.edges_cons, Walk.edges_transfer,
            Walk.edges_append, Walk.edges_reverse, List.mem_cons, List.mem_append,
            List.mem_reverse] at heC'
          rcases heC' with rfl | he_pav | he_Q'
          · exact h_adj_pl heG
          · exact (isBridge_iff_not_mem_cycle heG).mp hbrG C hC (hp_av_sub e he_pav)
          · exact not_isBridge_of_path_with_alt_walk hQ_path
              (fun f hf hQ ↦ hQ_notC f hQ (hp1r_edges f hf)) (hQ'_edges_sub e he_Q') hbrG)
        (fun x y hxy ↦ by
          simp only [A, Finset.mem_singleton] at hxy
          rw [Sym2.eq_iff] at hxy
          have h_in_C' : ∀ e ∈ p_concat.edges, e ∈ C'.edges := fun e he ↦ by
            simp [C', p_G', Walk.edges_cons, Walk.edges_transfer, he]
          rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]
            refine ⟨Q'.reverse.append p_av, fun e he ↦ ?_⟩
            rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
            rcases he with he1 | he2
            · left; exact h_in_C' e (by simp [p_concat, Walk.edges_append, he1])
            · by_cases he1l : e = s(u_1, u_l)
              · right; simp [D, he1l]
              · left
                exact h_in_C' e (by simp [p_concat, Walk.edges_append, Walk.edges_reverse, he2])
          · rw [hx, hy]
            refine ⟨p_av.reverse.append Q', fun e he ↦ ?_⟩
            rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
            rcases he with he1 | he2
            · by_cases he1l : e = s(u_1, u_l)
              · right; simp [D, he1l]
              · left
                exact h_in_C' e (by simp [p_concat, Walk.edges_append, Walk.edges_reverse, he1])
            · left; exact h_in_C' e (by simp [p_concat, Walk.edges_append, he2]))
    have hnodup : ([u_prev, u_r, u_1, u_l] : List V).Nodup := by
      simp [hup_ne_ur, hup_ne_u1, hup_ne_ul, hu1_ne_ur.symm, hul_ne_ur.symm, hul_ne_u1.symm]
    have hlt : G'.somborIndex < G.somborIndex := by
      convert somborIndex_gammaSwitch_general_lt G h_pr_symm.symm hadj_1l h_adj_pl hnodup using 2
    exact ⟨G', inferInstance, hG'_class, hlt⟩

private lemma disjoint_support_of_edge_disjoint_cycle_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V}
    (hclaim1 : ∀ ⦃u₁ u₂ : V⦄ (p₁ : G.Walk u₁ u₁) (p₂ : G.Walk u₂ u₂),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset ≠ p₂.edges.toFinset →
      Disjoint p₁.edges.toFinset p₂.edges.toFinset)
    {w₁ w₂ u_1 u_2 v_2 : V} {C₁ : G.Walk w₁ w₁} {C₂ : G.Walk w₂ w₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hdisj_e : Disjoint C₁.edges.toFinset C₂.edges.toFinset)
    {p₁ : G.Walk u_1 u_2} {p₂ : G.Walk u_1 v_2}
    (hp₁_path : p₁.IsPath) (hp₁_sub : ∀ f ∈ p₁.edges, f ∈ C₁.edges)
    (hp₂_path : p₂.IsPath) (hp₂_sub : ∀ f ∈ p₂.edges, f ∈ C₂.edges) :
    ∀ z ∈ p₁.reverse.support, z ∈ p₂.support → z = u_1 := by
  classical
  by_contra hnot_disj
  push Not at hnot_disj
  let P_len : ℕ → Prop := fun m ↦ ∃ (z : V) (q : G.Walk u_1 z),
    q.IsPath ∧ z ≠ u_1 ∧ z ∈ p₁.reverse.support ∧ q.length = m ∧ ∀ f ∈ q.edges, f ∈ C₂.edges
  have hP_ex : ∃ m, P_len m := by
    obtain ⟨z, hz1, hz2, hzu1⟩ := hnot_disj
    exact ⟨(p₂.takeUntil z hz2).length, z, p₂.takeUntil z hz2, hp₂_path.takeUntil hz2,
      hzu1, hz1, rfl, fun f hf ↦ hp₂_sub f (edges_takeUntil_subset p₂ hz2 f hf)⟩
  obtain ⟨z, q, hq_path, hzu1, hz1, hq_len, hq_sub⟩ := Nat.find_spec hP_ex
  rw [Walk.support_reverse, List.mem_reverse] at hz1
  let r1 : G.Walk u_1 z := p₁.takeUntil z hz1
  have hr1_path : r1.IsPath := hp₁_path.takeUntil hz1
  have hr1_sub : ∀ f ∈ r1.edges, f ∈ C₁.edges := fun f hf ↦
    hp₁_sub f (edges_takeUntil_subset p₁ hz1 f hf)
  have h_inter_only : ∀ x ∈ q.support, x ∈ r1.support → x = u_1 ∨ x = z := by
    intro x hxq hxr1
    by_cases hxu1 : x = u_1
    · exact Or.inl hxu1
    · right
      by_contra hxz
      let qx : G.Walk u_1 x := q.takeUntil x hxq
      have hqx_lt : qx.length < Nat.find hP_ex := by
        rw [← hq_len]
        have hle := Walk.length_takeUntil_le_length q hxq
        have hne_len : qx.length ≠ q.length := by
          intro heq
          have hspec_x := Walk.take_spec q hxq
          have hdrop0 : (q.dropUntil x hxq).length = 0 := by
            have := congrArg Walk.length hspec_x
            rw [Walk.length_append] at this
            dsimp only [qx] at heq
            omega
          rcases hdrop_eq : q.dropUntil x hxq with _ | _
          · exact hxz rfl
          · rw [hdrop_eq, Walk.length_cons] at hdrop0; omega
        dsimp only [qx] at hne_len ⊢
        omega
      have hx_in_p1 : x ∈ p₁.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        exact Walk.support_takeUntil_subset_support p₁ hz1 hxr1
      exact Nat.find_min hP_ex hqx_lt
        ⟨x, qx, hq_path.takeUntil hxq, hxu1, hx_in_p1, rfl,
          fun f hf ↦ hq_sub f (edges_takeUntil_subset q hxq f hf)⟩
  let C_int : G.Walk u_1 u_1 := q.append r1.reverse
  have hC_int_cyc : C_int.IsCycle := by
    refine { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }
    · rw [Walk.edges_append, List.nodup_append, Walk.edges_reverse, List.nodup_reverse]
      refine ⟨hq_path.isTrail.edges_nodup, hr1_path.isTrail.edges_nodup,
        fun e1 he1 e2 he2 heq ↦ ?_⟩
      subst heq
      exact Finset.disjoint_left.mp hdisj_e
        (List.mem_toFinset.mpr (hr1_sub e1 (List.mem_reverse.mp he2)))
        (List.mem_toFinset.mpr (hq_sub e1 he1))
    · intro hnil
      rcases hq_eq : q with _ | @⟨_, wq, _, hadj_q, q'⟩
      · exact hzu1 rfl
      · dsimp only [C_int] at hnil
        rw [hq_eq] at hnil; cases hnil
    · rcases hq_eq : q with _ | @⟨_, wq, _, hadj_q, q'⟩
      · exfalso; exact hzu1 rfl
      rcases hr1_eq : r1 with _ | @⟨_, wr, _, hadj_r, r1'⟩
      · exfalso; exact hzu1 rfl
      have hq_path' := hq_eq ▸ hq_path
      have hr1_path' := hr1_eq ▸ hr1_path
      obtain ⟨hq'_path, hu1_not_q'⟩ := (Walk.cons_isPath_iff hadj_q q').mp hq_path'
      obtain ⟨hr1'_path, hu1_not_r1'⟩ := (Walk.cons_isPath_iff hadj_r r1').mp hr1_path'
      have hsupp_int : C_int.support.tail =
          q'.support ++ (r1'.reverse.append (Walk.cons hadj_r.symm Walk.nil)).support.tail := by
        simp only [C_int, hq_eq, hr1_eq, Walk.reverse_cons, Walk.support_cons,
          Walk.support_append, List.cons_append, List.tail_cons]
      rw [hsupp_int, List.nodup_append]
      have hr1_rev_supp : (r1'.reverse.append (Walk.cons hadj_r.symm Walk.nil)).support =
          r1'.reverse.support ++ [u_1] := by
        simp [Walk.support_append, Walk.support_cons]
      have hr1_rev_nodup : (r1'.reverse.support ++ [u_1]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hr1'_path.reverse.support_nodup, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb heq
        rw [Walk.support_reverse, List.mem_reverse] at ha
        exact hu1_not_r1' ha
      have htail_sub : (r1'.reverse.append (Walk.cons hadj_r.symm Walk.nil)).support.tail.Sublist
          (r1'.reverse.support ++ [u_1]) := by
        rw [← hr1_rev_supp]; exact List.tail_sublist _
      refine ⟨hq'_path.support_nodup, hr1_rev_nodup.sublist htail_sub, fun x hxq' y hyr1' heq ↦ ?_⟩
      subst heq
      have hxr1_mem : x ∈ r1'.reverse.support ++ [u_1] := htail_sub.subset hyr1'
      rw [List.mem_append, List.mem_singleton] at hxr1_mem
      rcases hxr1_mem with hxr1_rev | rfl
      · rw [Walk.support_reverse, List.mem_reverse] at hxr1_rev
        have hxq_mem : x ∈ q.support := by
          rw [hq_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ hxq'
        have hxr1_full : x ∈ r1.support := by
          rw [hr1_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ hxr1_rev
        rcases h_inter_only x hxq_mem hxr1_full with rfl | rfl
        · exact hu1_not_q' hxq'
        · have hlast_r1 : r1'.support.getLast (Walk.support_ne_nil r1') = x :=
            Walk.getLast_support r1'
          rcases hrev_eq : r1'.reverse.support with _ | ⟨h0, t0⟩
          · exact Walk.support_ne_nil _ hrev_eq
          · have hsup_eq : r1'.support = t0.reverse ++ [h0] := by
              have := congrArg List.reverse hrev_eq
              simpa [Walk.support_reverse] using this
            have hh0 : h0 = x := by
              have h1 : (t0.reverse ++ [h0]).getLast (by simp) = x := by
                simpa only [hsup_eq] using hlast_r1
              simp only [List.getLast_append_singleton] at h1
              exact h1
            subst hh0
            rw [hr1_rev_supp] at hyr1'
            rw [hrev_eq] at hyr1' hr1_rev_nodup
            simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton,
              List.nodup_cons, List.nodup_append, not_or] at hyr1' hr1_rev_nodup
            rcases hyr1' with hmem | rfl
            · exact hr1_rev_nodup.1.1 hmem
            · exact hr1_rev_nodup.1.2 rfl
      · exact hu1_not_q' hxq'
  rcases hq_eq : q with _ | @⟨_, wq, _, hadj_q, q'⟩
  · exact hzu1 rfl
  rcases hr1_eq : r1 with _ | @⟨_, wr, _, hadj_r, r1'⟩
  · exact hzu1 rfl
  have he_C2 : s(u_1, wq) ∈ C₂.edges := hq_sub _ (by rw [hq_eq]; simp [Walk.edges_cons])
  have he_C1 : s(u_1, wr) ∈ C₁.edges := hr1_sub _ (by rw [hr1_eq]; simp [Walk.edges_cons])
  have he_int2 : s(u_1, wq) ∈ C_int.edges := by
    simp [C_int, hq_eq, Walk.edges_append, Walk.edges_cons]
  have he_int1 : s(u_1, wr) ∈ C_int.edges := by
    simp [C_int, hr1_eq, Walk.edges_append, Walk.edges_reverse, Walk.edges_cons, Sym2.eq_swap]
  have hCint_eq1 : C_int.edges.toFinset = C₁.edges.toFinset := by
    by_contra hne
    exact Finset.disjoint_left.mp (hclaim1 C_int C₁ hC_int_cyc hC₁ hne)
      (List.mem_toFinset.mpr he_int1) (List.mem_toFinset.mpr he_C1)
  have hCint_eq2 : C_int.edges.toFinset = C₂.edges.toFinset := by
    by_contra hne
    exact Finset.disjoint_left.mp (hclaim1 C_int C₂ hC_int_cyc hC₂ hne)
      (List.mem_toFinset.mpr he_int2) (List.mem_toFinset.mpr he_C2)
  exact Finset.disjoint_left.mp hdisj_e
    (hCint_eq1 ▸ List.mem_toFinset.mpr he_int1)
    (hCint_eq2 ▸ List.mem_toFinset.mpr he_int1)

private def vertexCycleMerge {V : Type*} (G : SimpleGraph V)
    (u_1 u_2 v_2 : V) : SimpleGraph V :=
  switchEdges G {s(u_1, u_2), s(u_1, v_2)} {s(u_2, v_2)}

private lemma vertexCycleMerge_adj {V : Type*} (G : SimpleGraph V)
    (u_1 u_2 v_2 x y : V) :
    (vertexCycleMerge G u_1 u_2 v_2).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(u_1, u_2) ∧ s(x, y) ≠ s(u_1, v_2)) ∨
      (s(x, y) = s(u_2, v_2) ∧ x ≠ y) := by
  simp [vertexCycleMerge, switchEdges_adj, not_or]

/-- Merging two edge-disjoint cycles sharing a vertex `u_1` decreases the Sombor index within
`InBridgeClass G n k`. -/
theorem exists_inBridgeClass_lt_of_touching_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hG : InBridgeClass G n k)
    (hclaim1 : ∀ ⦃u₁ u₂ : V⦄ (p₁ : G.Walk u₁ u₁) (p₂ : G.Walk u₂ u₂),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset ≠ p₂.edges.toFinset →
      Disjoint p₁.edges.toFinset p₂.edges.toFinset)
    {w₁ w₂ u_1 : V} {C₁ : G.Walk w₁ w₁} {C₂ : G.Walk w₂ w₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hdisj_e : Disjoint C₁.edges.toFinset C₂.edges.toFinset)
    (hu1_1 : u_1 ∈ C₁.support) (hu1_2 : u_1 ∈ C₂.support) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      InBridgeClass G' n k ∧ G'.somborIndex < G.somborIndex := by
  classical
  obtain ⟨u_2, _, _, hu12_C₁, _⟩ := cycle_exists_two_neighbors hC₁ hu1_1
  obtain ⟨v_2, _, _, hu1v2_C₂, _⟩ := cycle_exists_two_neighbors hC₂ hu1_2
  have hadj_12 : G.Adj u_1 u_2 := C₁.adj_of_mem_edges hu12_C₁
  have hadj_1v2 : G.Adj u_1 v_2 := C₂.adj_of_mem_edges hu1v2_C₂
  have hu2_ne_v2 : u_2 ≠ v_2 := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj_e (List.mem_toFinset.mpr hu12_C₁)
      (List.mem_toFinset.mpr hu1v2_C₂)
  have hnot_u2v2 : ¬ G.Adj u_2 v_2 := by
    intro h22
    let p_23 : G.Walk u_2 u_1 := Walk.cons h22 (Walk.cons hadj_1v2.symm Walk.nil)
    let T3 : G.Walk u_1 u_1 := Walk.cons hadj_12 p_23
    have hT3_cyc : T3.IsCycle := by
      refine { edges_nodup := ?_, ne_nil := by simp [T3], support_nodup := ?_ }
      · simp only [T3, p_23, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, List.nodup_nil]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact G.ne_of_adj hadj_12 h
          · exact G.ne_of_adj hadj_1v2 h
        · rw [Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact G.ne_of_adj hadj_1v2 h
          · exact hu2_ne_v2 h
        · rw [Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hu2_ne_v2 h
          · exact (G.ne_of_adj hadj_12).symm h
      · simp [T3, p_23, hu2_ne_v2, (G.ne_of_adj hadj_12).symm, (G.ne_of_adj hadj_1v2).symm]
    have hT3_eq_C₁ : T3.edges.toFinset = C₁.edges.toFinset := by
      by_contra hne
      exact Finset.disjoint_left.mp (hclaim1 T3 C₁ hT3_cyc hC₁ hne)
        (List.mem_toFinset.mpr (show s(u_1, u_2) ∈ T3.edges by simp [T3, Walk.edges_cons]))
        (List.mem_toFinset.mpr hu12_C₁)
    have hT3_eq_C₂ : T3.edges.toFinset = C₂.edges.toFinset := by
      by_contra hne
      exact Finset.disjoint_left.mp (hclaim1 T3 C₂ hT3_cyc hC₂ hne)
        (List.mem_toFinset.mpr (show s(u_1, v_2) ∈ T3.edges by
          simp [T3, p_23, Walk.edges_cons, Sym2.eq_swap]))
        (List.mem_toFinset.mpr hu1v2_C₂)
    exact Finset.disjoint_left.mp hdisj_e
      (hT3_eq_C₁ ▸ List.mem_toFinset.mpr
        (show s(u_1, u_2) ∈ T3.edges by simp [T3, Walk.edges_cons]))
      (hT3_eq_C₂ ▸ List.mem_toFinset.mpr
        (show s(u_1, u_2) ∈ T3.edges by simp [T3, Walk.edges_cons]))
  obtain ⟨p₁, hp₁_path, hp₁_sub, hp₁_not⟩ :=
    exists_path_along_cycle_avoiding_edge hC₁ hu12_C₁
  obtain ⟨p₂, hp₂_path, hp₂_sub, hp₂_not⟩ :=
    exists_path_along_cycle_avoiding_edge hC₂ hu1v2_C₂
  have hdisj_supp : ∀ z ∈ p₁.reverse.support, z ∈ p₂.support → z = u_1 :=
    disjoint_support_of_edge_disjoint_cycle_paths hclaim1 hC₁ hC₂ hdisj_e
      hp₁_path hp₁_sub hp₂_path hp₂_sub
  let D : Finset (Sym2 V) := {s(u_1, u_2), s(u_1, v_2)}
  let A : Finset (Sym2 V) := {s(u_2, v_2)}
  let G' := switchEdges G D A
  have hG'_merge : switchEdges G D A = vertexCycleMerge G u_1 u_2 v_2 := by
    simp [vertexCycleMerge, D, A]
  let p_concat : G.Walk u_2 v_2 := p₁.reverse.append p₂
  have hp_concat_path : p_concat.IsPath :=
    isPath_append_of_disjoint hp₁_path.reverse hp₂_path hdisj_supp
  have hnot_12_concat : s(u_1, u_2) ∉ p_concat.edges := by
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, not_or]
    exact ⟨hp₁_not, fun h ↦ Finset.disjoint_left.mp hdisj_e
      (List.mem_toFinset.mpr hu12_C₁) (List.mem_toFinset.mpr (hp₂_sub _ h))⟩
  have hnot_1v2_concat : s(u_1, v_2) ∉ p_concat.edges := by
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, not_or]
    exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj_e
      (List.mem_toFinset.mpr (hp₁_sub _ h)) (List.mem_toFinset.mpr hu1v2_C₂), hp₂_not⟩
  have hnot_u2v2_concat : s(u_2, v_2) ∉ p_concat.edges := fun h ↦
    hnot_u2v2 (p_concat.adj_of_mem_edges h)
  have hp_concat_G' : ∀ e ∈ p_concat.edges, e ∈ (switchEdges G D A).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, hG'_merge, vertexCycleMerge_adj]
      exact Or.inl ⟨p_concat.adj_of_mem_edges he,
        fun h ↦ hnot_12_concat (h ▸ he), fun h ↦ hnot_1v2_concat (h ▸ he)⟩
  have hadj_22' : (switchEdges G D A).Adj v_2 u_2 := by
    rw [hG'_merge, vertexCycleMerge_adj]
    exact Or.inr ⟨Sym2.eq_swap, hu2_ne_v2.symm⟩
  let p_G' : (switchEdges G D A).Walk u_2 v_2 :=
    p_concat.transfer (switchEdges G D A) fun e he ↦ hp_concat_G' e he
  let C' : (switchEdges G D A).Walk v_2 v_2 := Walk.cons hadj_22' p_G'
  have hC'_cyc : C'.IsCycle := by
    refine isCycle_of_path_cons
      (hp_concat_path.transfer fun e he ↦ hp_concat_G' e he) hadj_22' ?_
    rw [Walk.edges_transfer, Sym2.eq_swap]
    exact hnot_u2v2_concat
  have hC'_supp : C'.support = v_2 :: p_concat.support := by
    simp [C', p_G', Walk.support_cons, Walk.support_transfer]
  have h_not_br12 : ¬ G.IsBridge s(u_1, u_2) := by
    rw [isBridge_iff]
    intro hbr
    refine hbr ⟨p₁.transfer _ fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨p₁.adj_of_mem_edges he, fun h ↦ hp₁_not (h ▸ he)⟩
  have h_not_br1v2 : ¬ G.IsBridge s(u_1, v_2) := by
    rw [isBridge_iff]
    intro hbr
    refine hbr ⟨p₂.transfer _ fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨p₂.adj_of_mem_edges he, fun h ↦ hp₂_not (h ▸ he)⟩
  have hG'_class : InBridgeClass G' n k := by
    refine inBridgeClass_switchEdges_of_cycle_reroute hG D A (C' := C') hC'_cyc
      (fun e he ↦ by
        simp only [A, Finset.mem_singleton] at he
        subst he; simp [C', Walk.edges_cons, Sym2.eq_swap])
      (fun e he ↦ by
        simp only [A, Finset.mem_singleton] at he
        subst he; exact hnot_u2v2)
      (fun e he ↦ by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
        dsimp only [C', p_G']
        simp only [Walk.edges_cons, Walk.edges_transfer, List.mem_cons, not_or]
        rcases he with rfl | rfl
        · refine ⟨?_, hnot_12_concat⟩
          rw [Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact G.ne_of_adj hadj_1v2 h
          · exact hu2_ne_v2 h
        · refine ⟨?_, hnot_1v2_concat⟩
          rw [Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact G.ne_of_adj hadj_1v2 h
          · exact G.ne_of_adj hadj_12 h)
      (fun e he ↦ by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h_not_br12
        · exact h_not_br1v2)
      (fun x y hxy ↦ by
        simp only [D, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hxy
        rw [hC'_supp]
        have hu1_mem : u_1 ∈ p_concat.support := by
          simp only [p_concat, Walk.support_append, Walk.support_reverse, List.mem_append,
            List.mem_reverse]
          exact Or.inl (Walk.start_mem_support p₁)
        have hu2_mem : u_2 ∈ p_concat.support := by
          simp only [p_concat, Walk.support_append, Walk.support_reverse, List.mem_append,
            List.mem_reverse]
          exact Or.inl (Walk.end_mem_support p₁)
        have hv2_mem : v_2 ∈ p_concat.support := by
          rcases hp2_eq : p₂ with _ | @⟨_, w2, _, h2, q2⟩
          · exact absurd rfl (G.ne_of_adj hadj_1v2)
          · simp only [p_concat, hp2_eq, Walk.support_append, Walk.support_cons, List.tail_cons,
              List.mem_append]
            exact Or.inr (Walk.end_mem_support q2)
        rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨List.mem_cons_of_mem _ hu1_mem, List.mem_cons_of_mem _ hu2_mem⟩
        · exact ⟨List.mem_cons_of_mem _ hu2_mem, List.mem_cons_of_mem _ hu1_mem⟩
        · exact ⟨List.mem_cons_of_mem _ hu1_mem, List.mem_cons_of_mem _ hv2_mem⟩
        · exact ⟨List.mem_cons_of_mem _ hv2_mem, List.mem_cons_of_mem _ hu1_mem⟩)
      (fun e heC' heG hbrG ↦ by
        dsimp only [C', p_G', p_concat] at heC'
        simp only [Walk.edges_cons, Walk.edges_transfer,
          Walk.edges_append, Walk.edges_reverse, List.mem_cons, List.mem_append,
          List.mem_reverse] at heC'
        rcases heC' with rfl | he_p1 | he_p2
        · exact hnot_u2v2 (G.mem_edgeSet.mp heG).symm
        · exact (isBridge_iff_not_mem_cycle heG).mp hbrG C₁ hC₁ (hp₁_sub e he_p1)
        · exact (isBridge_iff_not_mem_cycle heG).mp hbrG C₂ hC₂ (hp₂_sub e he_p2))
      (fun x y hxy ↦ by
        simp only [A, Finset.mem_singleton] at hxy
        rw [Sym2.eq_iff] at hxy
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1 h2
          refine ⟨Walk.cons hadj_12.symm (Walk.cons hadj_1v2 Walk.nil), fun e he ↦ ?_⟩
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
            Sym2.eq_swap] at he
          rcases he with rfl | rfl <;> right <;> simp [D]
        · subst h1 h2
          refine ⟨Walk.cons hadj_1v2.symm (Walk.cons hadj_12 Walk.nil), fun e he ↦ ?_⟩
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
            Sym2.eq_swap] at he
          rcases he with rfl | rfl <;> right <;> simp [D])
  have hnodup : ([u_1, u_2, v_2] : List V).Nodup := by
    simp [G.ne_of_adj hadj_12, G.ne_of_adj hadj_1v2, hu2_ne_v2]
  have hlt : G'.somborIndex < G.somborIndex := by
    convert somborIndex_vertexCycleMerge_lt G hadj_12 hadj_1v2 hnot_u2v2 hnodup using 2
    · simp [G', D, A]
  exact ⟨G', inferInstance, hG'_class, hlt⟩

end LemmaUniqueCycle

end Papers.arxiv_2208_09993

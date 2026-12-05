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

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries on Bridges, Connectivity, and the Sombor Index

Formalizes Sections 1 and 2 of Sakander Hayat, Muhammad Arshad, and Kinkar Chandra Das,
*On the Sombor index of graphs with given connectivity and number of bridges*
(`arXiv:2208.09993`):

- Graph classes `InBridgeClass G n k` ($\mathbb{B}_n^k$, connected graphs of order `n` with `k`
  bridges) and `InConnectivityClass G n k` ($\mathbb{V}_n^k$, connected graphs of order `n` with
  vertex connectivity `k` for `1 ≤ k ≤ n - 1`).
- Bridge-cycle characterization (`isBridge_iff_not_mem_cycle`), tree-bridge characterization
  (`isTree_iff_bridgeCount_eq_sub_one`), edge-count bound for connected cyclic graphs
  (`card_verts_le_card_edgeFinset_of_not_isAcyclic`), antipodal leaf property in trees
  (`IsTree.degree_eq_one_of_antipodal`), and strict edge-deletion monotonicity of the Sombor
  index (`somborIndex_deleteEdge_lt`).

## Main declarations

- `Papers.arxiv_2208_09993.bridgeFinset`, `Papers.arxiv_2208_09993.bridgeCount`,
  `Papers.arxiv_2208_09993.InBridgeClass`, `Papers.arxiv_2208_09993.InConnectivityClass`
- `Papers.arxiv_2208_09993.isBridge_iff_not_mem_cycle`
- `Papers.arxiv_2208_09993.isTree_iff_bridgeCount_eq_sub_one`
- `Papers.arxiv_2208_09993.card_verts_le_card_edgeFinset_of_not_isAcyclic`
- `Papers.arxiv_2208_09993.IsTree.degree_eq_one_of_antipodal`
- `Papers.arxiv_2208_09993.somborIndex_deleteEdge_lt`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 1: Sombor index $SO(\Gamma)$ via `SimpleGraph.somborIndex`.
- Section 2: `isBridge_iff_not_mem_cycle`.
- Section 2: `isTree_iff_bridgeCount_eq_sub_one`.
- Section 2: `card_verts_le_card_edgeFinset_of_not_isAcyclic`.
- Section 2: `IsTree.degree_eq_one_of_antipodal`.
- Section 2: `somborIndex_deleteEdge_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Graph Families $\mathbb{B}_n^k$ and $\mathbb{V}_n^k$ -/

section Classes

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The finite set of bridge edges of a finite simple graph `G`. -/
noncomputable def bridgeFinset (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ G.IsBridge e

/-- Definitional expansion of `bridgeFinset`. -/
theorem mem_bridgeFinset {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ bridgeFinset G ↔ e ∈ G.edgeSet ∧ G.IsBridge e := by
  classical
  simp only [bridgeFinset, Finset.mem_filter, mem_edgeFinset]

/-- The number of bridges of a finite simple graph `G`. -/
noncomputable def bridgeCount (G : SimpleGraph V) : ℕ :=
  (bridgeFinset G).card

/-- Definitional expansion of `bridgeCount`. -/
theorem bridgeCount_def (G : SimpleGraph V) :
    bridgeCount G = (bridgeFinset G).card := rfl

private lemma iso_isBridge_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} : G.IsBridge s(u, v) ↔ H.IsBridge s(e u, e v) := by
  rw [isBridge_iff_forall_walk_mem_edges, isBridge_iff_forall_walk_mem_edges]
  refine ⟨fun h q ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h ((q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v))
    rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at hp
    obtain ⟨a, ha, ha_eq⟩ := hp
    have hmap : Sym2.map e (Sym2.map e.symm a) = Sym2.map e s(u, v) := congrArg (Sym2.map e) ha_eq
    induction a using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, RelIso.apply_symm_apply] at hmap
      rwa [← hmap]
  · have hq := h (p.map e.toHom)
    rw [Walk.edges_map, List.mem_map] at hq
    obtain ⟨a, ha, ha_eq⟩ := hq
    have ha' : a = s(u, v) := Sym2.map.injective e.injective ha_eq
    rwa [← ha']

/-- Graph isomorphisms preserve `bridgeCount`. -/
theorem Iso.bridgeCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    bridgeCount G = bridgeCount H := by
  classical
  unfold bridgeCount
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, ?_, by
      induction b using Sym2.ind with | _ u v => simp⟩)
  · induction a using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hbr⟩ := mem_bridgeFinset.mp ha
      exact mem_bridgeFinset.mpr ⟨e.map_adj_iff.mpr hadj, (iso_isBridge_iff e).mp hbr⟩
  · induction b using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hbr⟩ := mem_bridgeFinset.mp hb
      exact mem_bridgeFinset.mpr ⟨e.symm.map_adj_iff.mpr hadj, (iso_isBridge_iff e.symm).mp hbr⟩

/-- Membership in $\mathbb{B}_n^k$: `G` is a connected simple graph of order `n` having `k`
bridges. -/
structure InBridgeClass (G : SimpleGraph V) (n k : ℕ) : Prop where
  /-- Order of the graph is `n`. -/
  card_eq : Fintype.card V = n
  /-- The graph is connected. -/
  connected : G.Connected
  /-- The number of bridges equals `k`. -/
  bridgeCount_eq : bridgeCount G = k

/-- Membership in $\mathbb{V}_n^k$: `G` is a connected simple graph of order `n` having vertex
connectivity `k` with `1 ≤ k ≤ n - 1`. -/
structure InConnectivityClass (G : SimpleGraph V) (n k : ℕ) : Prop where
  /-- Order of the graph is `n`. -/
  card_eq : Fintype.card V = n
  /-- The graph is connected. -/
  connected : G.Connected
  /-- Positive vertex-connectivity lower bound `1 ≤ k`. -/
  one_le_k : 1 ≤ k
  /-- Proper upper bound `k ≤ n - 1` (written `k < n`). -/
  k_lt_n : k < n
  /-- Vertex connectivity equals `k`. -/
  vertexConnectivity_eq : G.vertexConnectivity = k

end Classes

/-! ### 2. Preliminary Graph-Theoretic Results (Section 2) -/

section Section2

variable {V : Type*}

/-- **Bridge-Cycle Characterization**: an edge `e ∈ G.edgeSet` is a bridge if and only if no
cycle of `G` traverses `e`. -/
theorem isBridge_iff_not_mem_cycle {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → e ∉ p.edges :=
  G.isBridge_iff_forall_cycle_notMem he

/-- **Tree-Bridge Characterization**: a finite simple graph of order `n ≥ 1` is a tree if and
only if it has `n - 1` bridges. -/
theorem isTree_iff_bridgeCount_eq_sub_one [Fintype V] (G : SimpleGraph V)
    (hne : 1 ≤ Fintype.card V) :
    G.IsTree ↔ bridgeCount G = Fintype.card V - 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hne
  refine ⟨fun hT ↦ ?_, fun hcnt ↦ ?_⟩
  · have hsub : bridgeFinset G = G.edgeFinset := by
      ext e
      simp only [mem_bridgeFinset, mem_edgeFinset]
      exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, (isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) he⟩⟩
    have hcard := hT.card_edgeFinset
    rw [bridgeCount_def, hsub]
    omega
  · let H : SimpleGraph V := fromEdgeSet (bridgeFinset G : Set (Sym2 V))
    have hHG : H ≤ G := by
      intro u v huv
      rw [fromEdgeSet_adj] at huv
      exact (mem_bridgeFinset.mp huv.1).1
    have hH_edges : H.edgeFinset = bridgeFinset G := by
      ext e
      simp only [H, mem_edgeFinset, edgeSet_fromEdgeSet, Finset.mem_coe, Set.mem_sdiff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      exact G.not_isDiag_of_mem_edgeSet (mem_bridgeFinset.mp h).1
    have hH_acyclic : H.IsAcyclic := by
      rw [isAcyclic_iff_forall_isBridge]
      intro e he
      have he_mem : e ∈ bridgeFinset G := by
        rw [← hH_edges]
        exact mem_edgeFinset.mpr he
      have heG : G.IsBridge e := (mem_bridgeFinset.mp he_mem).2
      induction e using Sym2.ind with
      | _ u v =>
        rw [isBridge_iff] at heG ⊢
        refine fun hreach ↦ heG (hreach.mono ?_)
        intro a b hab
        rw [deleteEdges_adj] at hab ⊢
        exact ⟨hHG hab.1, hab.2⟩
    have hH_card : H.edgeSet.ncard + 1 = Nat.card V := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, hH_edges, ← bridgeCount_def, hcnt,
        Nat.card_eq_fintype_card]
      omega
    have hH_tree : H.IsTree :=
      isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hH_acyclic, hH_card⟩
    have hco_empty : (G.coTree H).edgeFinset = ∅ := by
      by_contra hne_co
      obtain ⟨ec, hec⟩ := Finset.nonempty_iff_ne_empty.mpr hne_co
      obtain ⟨et, het⟩ := exists_tuckerMatrix_ne_zero_of_coTree hH_tree ⟨ec, hec⟩
      have hnotbr : ¬ G.IsBridge et.1 :=
        (exists_tuckerMatrix_ne_zero_iff_not_isBridge hHG hH_tree et).mp ⟨⟨ec, hec⟩, het⟩
      have het_mem : et.1 ∈ bridgeFinset G := by
        have h2 : et.1 ∈ H.edgeSet := mem_edgeFinset.mp et.2
        rw [edgeSet_fromEdgeSet] at h2
        exact h2.1
      exact hnotbr (mem_bridgeFinset.mp het_mem).2
    have hGH : G = H := by
      ext u v
      refine ⟨fun huv ↦ ?_, fun huv ↦ hHG huv⟩
      by_contra hnot
      have hmem : s(u, v) ∈ (G.coTree H).edgeFinset := by
        rw [mem_edgeFinset, edgeSet_coTree]
        exact ⟨huv, hnot⟩
      rw [hco_empty] at hmem
      exact Finset.notMem_empty _ hmem
    rwa [hGH]

/-- **Connected Cyclic Graph Edge Lower Bound**: a finite connected simple graph containing at
least one cycle (`¬ G.IsAcyclic`) has at least as many edges as vertices. -/
theorem card_verts_le_card_edgeFinset_of_not_isAcyclic [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) :
    Fintype.card V ≤ G.edgeFinset.card := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hle : Fintype.card V - 1 ≤ G.edgeFinset.card := by
    rw [← hT.card_edgeFinset]
    exact Finset.card_le_card (edgeFinset_mono hTG)
  have hne : G.edgeFinset.card ≠ Fintype.card V - 1 := by
    intro heq
    have hcard : Nat.card G.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card, heq, Nat.card_eq_fintype_card]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    exact hcyc (isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩).isAcyclic
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- **Antipodal Vertices in a Tree are Leaves**: if `x, y` are antipodal vertices
(`T.dist x y = T.diam`) in a finite tree `T` with at least two vertices, then
`T.degree x = 1` and `T.degree y = 1`. -/
theorem IsTree.degree_eq_one_of_antipodal [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {x y : V} (hxy : T.dist x y = T.diam) :
    T.degree x = 1 ∧ T.degree y = 1 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have ediam_ne : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have aux : ∀ {a b : V}, T.dist a b = T.diam → T.degree a = 1 := by
    intro a b hab
    have ha_pos : 1 ≤ T.degree a := by
      have hne : ∃ z, z ≠ a := Fintype.exists_ne_of_one_lt_card hcard a
      obtain ⟨z, hza⟩ := hne
      obtain ⟨p⟩ := hT.connected.preconnected a z
      cases p with
      | nil => exact absurd rfl hza
      | @cons _ w _ hadj _ =>
        rw [← T.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨w, (T.mem_neighborFinset a w).mpr hadj⟩
    by_contra hne1
    have ha2 : 1 < (T.neighborFinset a).card := by
      rw [T.card_neighborFinset_eq_degree]
      omega
    obtain ⟨z₁, z₂, hz₁, hz₂, hz12⟩ := Finset.one_lt_card_iff.mp ha2
    rw [T.mem_neighborFinset] at hz₁ hz₂
    obtain ⟨p, hp, -⟩ := hT.existsUnique_path a b
    have hplen : p.length = T.diam := by
      obtain ⟨p0, hp0, hp0_len⟩ := (hT.connected.preconnected a b).exists_path_of_dist
      rw [(hT.existsUnique_path a b).unique hp hp0, hp0_len, hab]
    have hmem_supp : ∀ {z : V}, T.Adj a z → z ∈ p.support := by
      intro z haz
      by_contra hz_not
      let q : T.Walk z b := Walk.cons haz.symm p
      have hq : q.IsPath := (Walk.cons_isPath_iff haz.symm p).mpr ⟨hp, hz_not⟩
      have hqdist : T.dist z b = q.length := by
        obtain ⟨q0, hq0, hq0_len⟩ := (hT.connected.preconnected z b).exists_path_of_dist
        rw [← hq0_len, (hT.existsUnique_path z b).unique hq0 hq]
      have hle_diam : T.dist z b ≤ T.diam := T.dist_le_diam ediam_ne
      rw [hqdist, Walk.length_cons, hplen] at hle_diam
      omega
    have hz₁_mem := hmem_supp hz₁
    have hz₂_mem := hmem_supp hz₂
    have h_second : ∀ {z : V}, T.Adj a z → z ∈ p.support →
        ∃ (w : V) (hadj : T.Adj a w) (p' : T.Walk w b), p = Walk.cons hadj p' ∧ z = w := by
      intro z haz hzmem
      cases p with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hzmem
        exact absurd hzmem (T.ne_of_adj haz).symm
      | @cons _ w _ hadj p' =>
        refine ⟨w, hadj, p', rfl, ?_⟩
        by_contra hzw
        rw [Walk.support_cons, List.mem_cons] at hzmem
        rcases hzmem with hz_eq | hz_tail
        · exact absurd hz_eq (T.ne_of_adj haz).symm
        · have hp'_path : p'.IsPath := ((Walk.cons_isPath_iff hadj p').mp hp).1
          let r := p'.takeUntil z hz_tail
          have ha_not_r : a ∉ r.support := fun ha_r ↦
            ((Walk.cons_isPath_iff hadj p').mp hp).2
              (Walk.support_takeUntil_subset_support p' hz_tail ha_r)
          have hpath1 : (Walk.cons hadj r).IsPath :=
            (Walk.cons_isPath_iff hadj r).mpr ⟨hp'_path.takeUntil hz_tail, ha_not_r⟩
          have hpath2 : (Walk.cons haz Walk.nil).IsPath := by
            simp [Walk.cons_isPath_iff, T.ne_of_adj haz]
          have heq_paths := (hT.existsUnique_path a z).unique hpath1 hpath2
          have hlen_eq := congrArg Walk.length heq_paths
          simp only [Walk.length_cons, Walk.length_nil] at hlen_eq
          have hwz : w = z := by
            have hlen : (p'.takeUntil z hz_tail).length = 0 := by
              change r.length = 0; omega
            generalize p'.takeUntil z hz_tail = r0 at hlen
            cases r0 with
            | nil => rfl
            | cons _ _ => simp at hlen
          exact hzw hwz.symm
    obtain ⟨w₁, hadj₁, p₁, hp₁, rfl⟩ := h_second hz₁ hz₁_mem
    obtain ⟨w₂, hadj₂, p₂, hp₂, rfl⟩ := h_second hz₂ hz₂_mem
    rw [hp₁] at hp₂
    cases hp₂
    exact hz12 rfl
  exact ⟨aux hxy, aux (by rwa [T.dist_comm])⟩

/-- **Strict Edge-Deletion Monotonicity of the Sombor Index**: removing any edge `xy` from a
finite simple graph `G` strictly decreases its Sombor index. -/
theorem somborIndex_deleteEdge_lt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hadj : G.Adj x y) :
    let _ : DecidableRel (G.deleteEdges {s(x, y)}).Adj := by
      classical exact inferInstance
    (G.deleteEdges {s(x, y)}).somborIndex < G.somborIndex := by
  classical
  let H := G.deleteEdges {s(x, y)}
  have hHG : H ≤ G := deleteEdges_le _
  have hedge : H.edgeFinset = G.edgeFinset.erase s(x, y) := by
    ext e
    simp only [H, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_erase, and_comm]
  let wG : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩
  let wH : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((H.degree u : ℝ) ^ 2 + (H.degree v : ℝ) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩
  have hH_sum : H.somborIndex = ∑ e ∈ H.edgeFinset, wH e := rfl
  have hG_sum : G.somborIndex = ∑ e ∈ G.edgeFinset, wG e := rfl
  have hle_each : ∀ e ∈ G.edgeFinset.erase s(x, y), wH e ≤ wG e := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
      · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (H.degree_le_of_le hHG)) 2
      · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (H.degree_le_of_le hHG)) 2
  have hxy_mem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  have hxy_pos : 0 < wG s(x, y) := by
    change 0 < Real.sqrt ((G.degree x : ℝ) ^ 2 + (G.degree y : ℝ) ^ 2)
    have hx : 1 ≤ G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩
    have hx' : (1 : ℝ) ≤ G.degree x := Nat.one_le_cast.mpr hx
    exact Real.sqrt_pos.mpr (by positivity)
  intro _
  rw [hH_sum, hedge, hG_sum, ← Finset.add_sum_erase G.edgeFinset wG hxy_mem]
  linarith [Finset.sum_le_sum hle_each]

end Section2

end Papers.arxiv_2208_09993

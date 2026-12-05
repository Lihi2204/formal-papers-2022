module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Hoang Ha, "Spanning trees of
   $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices", arXiv:2201.01043
   (v1), https://arxiv.org/abs/2201.01043. Original paper copyright (c) 2022 Pham Hoang Ha,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01043.Defs

/-!
# Tree Surgery Toolkit for `arXiv:2201.01043v1`

Provides reusable tree-modification lemmas needed in Section 4 of `arXiv:2201.01043v1`:
- Tree-cut and `splitSide` convexity/reachability helpers,
- Hanging-path degree characterization and reducible-stem convex-hull theorem,
- Exact degree and edge-count accounting for `swapEdges`,
- Spanning-tree criterion via `IsTree` $\iff$ `Connected ∧ |E| + 1 = |V|`,
- Leaf-count drop lemmas for 1-, 2-, and 3-edge swaps.
-/

@[expose] public section

namespace Papers.arxiv_2201_01043

open SimpleGraph Finset

variable {V : Type*}

/-! ### 1. Tree Path & Cut Helpers -/

section TreeCutHelpers

/-- If `w` lies on `P_T[u, v]`, then every vertex of `P_T[u, w]` lies on `P_T[u, v]`. -/
theorem mem_support_of_mem_uniquePath_left {T : SimpleGraph V} (hT : T.IsTree) {u v w x : V}
    (hw : w ∈ (hT.uniquePath u v).support) (hx : x ∈ (hT.uniquePath u w).support) :
    x ∈ (hT.uniquePath u v).support := by
  rw [← hT.uniquePath_append_of_mem_support hw, Walk.support_append]
  exact List.mem_append_left _ hx

/-- If `w` lies on `P_T[u, v]`, then every vertex of `P_T[w, v]` lies on `P_T[u, v]`. -/
theorem mem_support_of_mem_uniquePath_right {T : SimpleGraph V} (hT : T.IsTree) {u v w x : V}
    (hw : w ∈ (hT.uniquePath u v).support) (hx : x ∈ (hT.uniquePath w v).support) :
    x ∈ (hT.uniquePath u v).support := by
  have hw' : w ∈ (hT.uniquePath v u).support := by
    rw [← hT.uniquePath_reverse u v, Walk.support_reverse]; exact List.mem_reverse.mpr hw
  have hx' : x ∈ (hT.uniquePath v w).support := by
    rw [← hT.uniquePath_reverse w v, Walk.support_reverse]; exact List.mem_reverse.mpr hx
  have := mem_support_of_mem_uniquePath_left hT hw' hx'
  rw [← hT.uniquePath_reverse u v, Walk.support_reverse] at this
  exact List.mem_reverse.mp this

/-- An edge `{a, b}` of a tree `T` disconnects `splitSide a b` from `splitSide b a`: any vertex
`w ∈ splitSide a b` has `a ∈ P_T[w, b]`, and conversely. -/
theorem mem_splitSide_iff_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {a b w : V} :
    w ∈ hT.splitSide a b ↔ a ∈ (hT.uniquePath w b).support := by
  rw [hT.splitSide_def, hT.mem_sector_iff, hT.isAncestor_def,
    ← hT.uniquePath_reverse w b, Walk.support_reverse, List.mem_reverse]

/-- An edge `{a, b}` of a tree `T` satisfies: `w ∈ splitSide a b` iff `b ∉ P_T[w, a]`. -/
theorem mem_splitSide_iff_notMem_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {a b w : V}
    (hab : T.Adj a b) : w ∈ hT.splitSide a b ↔ b ∉ (hT.uniquePath w a).support := by
  constructor
  · intro hw hb
    have hw2 : w ∈ hT.splitSide b a := (mem_splitSide_iff_mem_uniquePath hT).mpr hb
    exact Set.disjoint_left.mp (hT.disjoint_splitSide hab) hw hw2
  · intro hnb
    by_contra hw
    have hw2 : w ∈ hT.splitSide b a := by rw [← hT.compl_splitSide hab]; exact hw
    exact hnb ((mem_splitSide_iff_mem_uniquePath hT).mp hw2)

/-- Deleting `{a, b}` leaves `splitSide a b` connected: every `w ∈ splitSide a b` reaches `a` in
`T.deleteEdges {s(a, b)}`. -/
theorem reachable_deleteEdge_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree) {a b w : V}
    (hab : T.Adj a b) (hw : w ∈ hT.splitSide a b) :
    (T.deleteEdges {s(a, b)}).Reachable w a := by
  have hnb : b ∉ (hT.uniquePath w a).support :=
    (mem_splitSide_iff_notMem_uniquePath hT hab).mp hw
  refine ⟨(hT.uniquePath w a).transfer (T.deleteEdges {s(a, b)}) ?_⟩
  intro e he
  rw [edgeSet_deleteEdges]
  refine ⟨(hT.uniquePath w a).edges_subset_edgeSet he, ?_⟩
  intro hmem
  have heq : e = s(a, b) := by simpa using hmem
  rw [heq] at he
  exact hnb (Walk.snd_mem_support_of_mem_edges _ he)

/-- Any two vertices on the same side of `{a, b}` remain reachable after deleting `{a, b}`. -/
theorem reachable_deleteEdge_of_same_splitSide {T : SimpleGraph V} (hT : T.IsTree) {a b u v : V}
    (hab : T.Adj a b) (hu : u ∈ hT.splitSide a b) (hv : v ∈ hT.splitSide a b) :
    (T.deleteEdges {s(a, b)}).Reachable u v :=
  (reachable_deleteEdge_of_mem_splitSide hT hab hu).trans
    (reachable_deleteEdge_of_mem_splitSide hT hab hv).symm

/-- Any walk in `T.deleteEdges E` where `s(a, b) ∈ E` stays inside `splitSide a b`. -/
theorem mem_splitSide_of_walk_deleteEdges {T : SimpleGraph V} (hT : T.IsTree) {E : Set (Sym2 V)}
    {a b u v : V} (hab : T.Adj a b) (hE : s(a, b) ∈ E) (q : (T.deleteEdges E).Walk u v)
    (hu : u ∈ hT.splitSide a b) : v ∈ hT.splitSide a b := by
  induction q with
  | nil => exact hu
  | @cons x₁ x₂ x₃ hadj _ ih =>
    have hTadj : T.Adj x₁ x₂ := hadj.1
    have hne : s(x₁, x₂) ≠ s(a, b) := fun h ↦ by
      have hmem : s(x₁, x₂) ∈ E := h ▸ hE
      exact hadj.2 ⟨hmem, hTadj.ne⟩
    have hx₂ : x₂ ∈ hT.splitSide a b := by
      by_contra hx₂'
      have hx₂b : x₂ ∈ hT.splitSide b a := by rw [← hT.compl_splitSide hab]; exact hx₂'
      have ⟨h1, h2⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hab hTadj hu hx₂b
      exact hne (by rw [h1, h2])
    exact ih hx₂

/-- `splitSide` is convex along tree paths: if `u, v ∈ splitSide a b` and `w ∈ P_T[u, v]`, then
`w ∈ splitSide a b`. -/
theorem mem_splitSide_of_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {a b u v w : V}
    (hab : T.Adj a b) (hu : u ∈ hT.splitSide a b) (hv : v ∈ hT.splitSide a b)
    (hw : w ∈ (hT.uniquePath u v).support) : w ∈ hT.splitSide a b := by
  classical
  obtain ⟨p⟩ := reachable_deleteEdge_of_same_splitSide hT hab hu hv
  have hpath := p.toPath
  have hwalk_eq : hpath.1.mapLe (deleteEdges_le {s(a, b)}) = hT.uniquePath u v := by
    have hP : (hpath.1.mapLe (deleteEdges_le {s(a, b)})).IsPath := by
      rw [Walk.isPath_def]
      simp [Walk.mapLe, hpath.2.support_nodup]
    exact hT.uniquePath_eq_of_isPath hP
  have hwsupp : w ∈ hpath.1.support := by
    have hsup : (hpath.1.mapLe (deleteEdges_le {s(a, b)})).support = hpath.1.support := by
      simp [Walk.mapLe]
    rw [← hsup, hwalk_eq]
    exact hw
  exact mem_splitSide_of_walk_deleteEdges hT hab (Set.mem_singleton _)
    (hpath.1.takeUntil w hwsupp) hu

/-- If `a` and `b` are adjacent in `T`, `u ∈ splitSide a b`, and `v ∈ splitSide b a`, then
`s(a, b) ∈ (hT.uniquePath u v).edges`. -/
theorem edge_mem_uniquePath_of_splitSide {T : SimpleGraph V} (hT : T.IsTree) {a b u v : V}
    (hab : T.Adj a b) (hu : u ∈ hT.splitSide a b) (hv : v ∈ hT.splitSide b a) :
    s(a, b) ∈ (hT.uniquePath u v).edges := by
  by_contra hne
  let q : (T.deleteEdges {s(a, b)}).Walk u v :=
    (hT.uniquePath u v).transfer (T.deleteEdges {s(a, b)}) fun e he ↦ by
      rw [edgeSet_deleteEdges]
      refine ⟨(hT.uniquePath u v).edges_subset_edgeSet he, ?_⟩
      intro hmem
      have heq : e = s(a, b) := by simpa using hmem
      exact hne (heq ▸ he)
  have hv' := mem_splitSide_of_walk_deleteEdges hT hab (Set.mem_singleton _) q hu
  exact Set.disjoint_left.mp (hT.disjoint_splitSide hab) hv' hv

/-- If `u, v ∈ splitSide a b`, then `s(a, b)` does NOT lie on `P_T[u, v]`. -/
theorem edge_notMem_uniquePath_of_same_splitSide {T : SimpleGraph V} (hT : T.IsTree) {a b u v : V}
    (hab : T.Adj a b) (hu : u ∈ hT.splitSide a b) (hv : v ∈ hT.splitSide a b) :
    s(a, b) ∉ (hT.uniquePath u v).edges := by
  intro hmem
  have hb : b ∈ (hT.uniquePath u v).support := Walk.snd_mem_support_of_mem_edges _ hmem
  have hb_side := mem_splitSide_of_mem_uniquePath hT hab hu hv hb
  exact hT.notMem_splitSide_of_adj hab hb_side

/-- If `s(a, b)` is a tree edge and `c ∈ splitSide a b` with `T.Adj c d` and `s(c, d) ≠ s(a, b)`,
then `d ∈ splitSide a b`. -/
theorem mem_splitSide_of_adj_ne_edge {T : SimpleGraph V} (hT : T.IsTree) {a b c d : V}
    (hab : T.Adj a b) (hcd : T.Adj c d) (hne : s(c, d) ≠ s(a, b))
    (hc : c ∈ hT.splitSide a b) : d ∈ hT.splitSide a b := by
  by_contra hd
  have hdb : d ∈ hT.splitSide b a := by rw [← hT.compl_splitSide hab]; exact hd
  have ⟨h1, h2⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hab hcd hc hdb
  exact hne (by rw [h1, h2])

/-- If `b ∈ splitSide c d` and `d ∈ splitSide a b` for tree edges `s(a, b)` and `s(c, d)`,
then `splitSide d c ⊆ splitSide a b`. -/
theorem splitSide_subset_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree) {a b c d : V}
    (hab : T.Adj a b) (hcd : T.Adj c d) (hba : b ∈ hT.splitSide c d)
    (hdc : d ∈ hT.splitSide a b) : hT.splitSide d c ⊆ hT.splitSide a b := by
  classical
  intro w hw
  by_cases hne : s(a, b) = s(c, d)
  · rw [Sym2.eq_iff] at hne
    rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hdc (hT.notMem_splitSide_of_adj hab)
    · exact hw
  obtain ⟨q⟩ := reachable_deleteEdge_of_mem_splitSide hT hcd.symm hw
  have hq' : (T.deleteEdges {s(a, b)}).Walk w d := by
    refine q.transfer (T.deleteEdges {s(a, b)}) fun e he ↦ ?_
    have hTe := q.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at hTe ⊢
    refine ⟨hTe.1, ?_⟩
    intro heq
    have hes : e = s(a, b) := by simpa using heq
    have ha_cd : a ∈ hT.splitSide c d :=
      mem_splitSide_of_adj_ne_edge hT hcd hab.symm (by rw [Sym2.eq_swap]; exact hne) hba
    have hmem_a : a ∈ q.support := by
      rw [hes] at he; exact Walk.fst_mem_support_of_mem_edges _ he
    have ha_dc : a ∈ hT.splitSide d c :=
      mem_splitSide_of_walk_deleteEdges hT hcd.symm (by simp [Sym2.eq_swap])
        (q.takeUntil a hmem_a) hw
    exact Set.disjoint_left.mp (hT.disjoint_splitSide hcd) ha_cd ha_dc
  exact mem_splitSide_of_walk_deleteEdges hT hab (Set.mem_singleton _) hq'.reverse hdc

/-- Deleting a set `D` of edges of `T` keeps two vertices `u, v` connected whenever no edge of `D`
separates `u` from `v`. -/
theorem reachable_deleteEdges_of_forall_same_side {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set (Sym2 V)} {u v : V}
    (hD : ∀ e ∈ D, ∀ a b : V, e = s(a, b) → T.Adj a b →
      (u ∈ hT.splitSide a b ∧ v ∈ hT.splitSide a b) ∨
      (u ∈ hT.splitSide b a ∧ v ∈ hT.splitSide b a)) :
    (T.deleteEdges D).Reachable u v := by
  refine ⟨(hT.uniquePath u v).transfer (T.deleteEdges D) ?_⟩
  intro e he
  rw [edgeSet_deleteEdges]
  have hTe : e ∈ T.edgeSet := (hT.uniquePath u v).edges_subset_edgeSet he
  refine ⟨hTe, fun heD ↦ ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := hTe
    rcases hD s(a, b) heD a b rfl hab with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact edge_notMem_uniquePath_of_same_splitSide hT hab hu hv he
    · exact edge_notMem_uniquePath_of_same_splitSide hT hab.symm hu hv
        (by rwa [Sym2.eq_swap])

end TreeCutHelpers

/-! ### 2. Hanging Paths and Reducible Stem Characterization -/

section HangingPaths

/-- Every vertex of a leaf's hanging path `P_T[x, y_x]` other than `x` and `y_x` has degree `2`
in `T`. -/
theorem degree_eq_two_of_mem_uniquePath_nearestBranch {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (hB : T.branchVertexSet.Nonempty) {x : V} (hx : T.IsLeaf x)
    {w : V} (hw : w ∈ (hT.uniquePath x (nearestBranch hT hB x hx)).support)
    (hwx : w ≠ x) (hwy : w ≠ nearestBranch hT hB x hx) : T.degree w = 2 := by
  have hnotB : ¬ T.IsBranchVertex w :=
    not_isBranchVertex_of_mem_uniquePath_nearestBranch hT hB hx hw hwy
  have hlt3 : T.degree w < 3 := by
    by_contra hge
    exact hnotB (isBranchVertex_iff_three_le_degree.mpr (by omega))
  have hne1 : T.degree w ≠ 1 := by
    intro h1
    have hwL : T.IsLeaf w := isLeaf_iff_degree_eq_one.mpr h1
    have hu1 : T.Adj w (firstNeighbor hT w x) := firstNeighbor_adj hT hwx
    have hu2 : T.Adj w (firstNeighbor hT w (nearestBranch hT hB x hx)) := firstNeighbor_adj hT hwy
    obtain ⟨u, _, hu_uniq⟩ := hwL
    have heq : firstNeighbor hT w x = firstNeighbor hT w (nearestBranch hT hB x hx) :=
      (hu_uniq _ hu1).trans (hu_uniq _ hu2).symm
    have hdist1 : T.dist x (firstNeighbor hT w x) + 1 = T.dist x w := by
      have := hT.vertexLength_treeParent_add_one hwx
      simpa [firstNeighbor_def, T.vertexLength_def] using this
    have hu2_mem : firstNeighbor hT w (nearestBranch hT hB x hx) ∈
        (hT.uniquePath x (nearestBranch hT hB x hx)).support :=
      mem_support_of_mem_uniquePath_right hT hw (firstNeighbor_mem_support hT hwy)
    have hdist2 : T.dist x (firstNeighbor hT w (nearestBranch hT hB x hx)) = T.dist x w + 1 := by
      have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
      have hdb := hT.dist_add_dist_eq_of_mem_uniquePath_support hu2_mem
      have hdc := hT.dist_add_dist_eq_of_mem_uniquePath_support (firstNeighbor_mem_support hT hwy)
      have h12 : T.dist w (firstNeighbor hT w (nearestBranch hT hB x hx)) = 1 :=
        dist_eq_one_iff_adj.mpr hu2
      change T.dist w (firstNeighbor hT w (nearestBranch hT hB x hx)) +
        T.dist (firstNeighbor hT w (nearestBranch hT hB x hx)) (nearestBranch hT hB x hx) =
        T.dist w (nearestBranch hT hB x hx) at hdc
      omega
    rw [heq] at hdist1
    omega
  have hcard : 2 ≤ Fintype.card V := by
    have hne : x ≠ nearestBranch hT hB x hx := fun h ↦
      (nearestBranch_isBranchVertex hT hB hx).not_isLeaf (h ▸ hx)
    exact Fintype.one_lt_card_iff.mpr ⟨x, nearestBranch hT hB x hx, hne⟩
  have hge1 : 1 ≤ T.degree w := hT.one_le_degree hcard w
  omega

/-- If `x` is a leaf with nearest branch vertex `b = y_x`, then `splitSide b_x b` consists precisely
of `V(P_T[x, b]) \ {b}`. -/
theorem mem_splitSide_firstNeighbor_nearestBranch_iff {T : SimpleGraph V}
    (hT : T.IsTree) (hB : T.branchVertexSet.Nonempty) {x : V} (hx : T.IsLeaf x) {w : V} :
    let b := nearestBranch hT hB x hx
    w ∈ hT.splitSide (firstNeighbor hT b x) b ↔
      w ∈ (hT.uniquePath x b).support ∧ w ≠ b := by
  classical
  intro b
  have hbx : b ≠ x := fun h ↦ by
    have hbB : T.IsBranchVertex b := nearestBranch_isBranchVertex hT hB hx
    exact hbB.not_isLeaf (h ▸ hx)
  have hbadj : T.Adj b (firstNeighbor hT b x) := firstNeighbor_adj hT hbx
  constructor
  · intro hw
    have hwb : w ≠ b := fun h ↦ hT.notMem_splitSide_of_adj hbadj.symm (h ▸ hw)
    refine ⟨?_, hwb⟩
    by_contra hnot
    have hcomm : ((hT.uniquePath w b).support.filter
        (· ∈ (hT.uniquePath x b).support)).toFinset.Nonempty :=
      ⟨b, by simp⟩
    obtain ⟨z, hz_mem, hz_min⟩ := Finset.exists_min_image _ (fun t ↦ T.dist w t) hcomm
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz_mem
    have hzw : z ≠ w := fun h ↦ hnot (h ▸ hz_mem.2)
    have hzb : z ≠ b := by
      intro h
      have hfn_mem : firstNeighbor hT b x ∈
          ((hT.uniquePath w b).support.filter (· ∈ (hT.uniquePath x b).support)).toFinset := by
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        refine ⟨(mem_splitSide_iff_mem_uniquePath hT).mp hw, ?_⟩
        have := firstNeighbor_mem_support hT hbx
        rw [← hT.uniquePath_reverse x b, Walk.support_reverse] at this
        exact List.mem_reverse.mp this
      have hle := hz_min _ hfn_mem
      rw [h] at hle
      have hlt := (hT.mem_splitSide_iff_dist_lt hbadj.symm).mp hw
      omega
    have hzx : z ≠ x := by
      intro h
      have h1 : T.Adj x (firstNeighbor hT x b) := firstNeighbor_adj hT hbx.symm
      have h2 : T.Adj x (firstNeighbor hT x w) := firstNeighbor_adj hT (h ▸ hzw)
      obtain ⟨u, _, hu_uniq⟩ := hx
      have heq : firstNeighbor hT x b = firstNeighbor hT x w :=
        (hu_uniq _ h1).trans (hu_uniq _ h2).symm
      have hfn_wb : firstNeighbor hT x w ∈ (hT.uniquePath w b).support := by
        have hmem_wx : firstNeighbor hT x w ∈ (hT.uniquePath w x).support := by
          rw [← hT.uniquePath_reverse x w, Walk.support_reverse]
          exact List.mem_reverse.mpr (firstNeighbor_mem_support hT (h ▸ hzw))
        exact mem_support_of_mem_uniquePath_left hT (h ▸ hz_mem.1) hmem_wx
      have hfn_xb : firstNeighbor hT x w ∈ (hT.uniquePath x b).support :=
        heq ▸ firstNeighbor_mem_support hT hbx.symm
      have hle := hz_min (firstNeighbor hT x w) (by simp [hfn_wb, hfn_xb])
      have hdist := hT.vertexLength_treeParent_add_one (h ▸ hzw)
      rw [T.vertexLength_def, T.vertexLength_def, ← firstNeighbor_def] at hdist
      rw [h] at hle
      omega
    have hu1 : T.Adj z (firstNeighbor hT z x) := firstNeighbor_adj hT hzx
    have hu2 : T.Adj z (firstNeighbor hT z b) := firstNeighbor_adj hT hzb
    have hu3 : T.Adj z (firstNeighbor hT z w) := firstNeighbor_adj hT hzw
    have hne12 : firstNeighbor hT z x ≠ firstNeighbor hT z b := by
      intro heq
      have hd1 : T.dist x (firstNeighbor hT z x) + 1 = T.dist x z := by
        have := hT.vertexLength_treeParent_add_one hzx
        simpa [firstNeighbor_def, T.vertexLength_def] using this
      have hmem2 := mem_support_of_mem_uniquePath_right hT hz_mem.2
        (firstNeighbor_mem_support hT hzb)
      have hd2 : T.dist x (firstNeighbor hT z b) = T.dist x z + 1 := by
        have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_mem.2
        have hdb := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem2
        have hdc := hT.dist_add_dist_eq_of_mem_uniquePath_support (firstNeighbor_mem_support hT hzb)
        have h12 : T.dist z (firstNeighbor hT z b) = 1 := dist_eq_one_iff_adj.mpr hu2
        change T.dist z (firstNeighbor hT z b) + T.dist (firstNeighbor hT z b) b = T.dist z b at hdc
        omega
      rw [heq] at hd1; omega
    have hnot_mem_u3 : firstNeighbor hT z w ∉ (hT.uniquePath x b).support := by
      intro hmem
      have hu3_wb : firstNeighbor hT z w ∈ (hT.uniquePath w b).support := by
        have hmem_wz : firstNeighbor hT z w ∈ (hT.uniquePath w z).support := by
          rw [← hT.uniquePath_reverse z w, Walk.support_reverse]
          exact List.mem_reverse.mpr (firstNeighbor_mem_support hT hzw)
        exact mem_support_of_mem_uniquePath_left hT hz_mem.1 hmem_wz
      have hle := hz_min (firstNeighbor hT z w) (by simp [hu3_wb, hmem])
      have hdist := hT.vertexLength_treeParent_add_one hzw
      rw [T.vertexLength_def, T.vertexLength_def, ← firstNeighbor_def] at hdist
      omega
    have hne13 : firstNeighbor hT z x ≠ firstNeighbor hT z w := fun h ↦
      hnot_mem_u3 (h ▸ mem_support_of_mem_uniquePath_left hT hz_mem.2
        (by rw [← hT.uniquePath_reverse z x, Walk.support_reverse]
            exact List.mem_reverse.mpr (firstNeighbor_mem_support hT hzx)))
    have hne23 : firstNeighbor hT z b ≠ firstNeighbor hT z w := fun h ↦
      hnot_mem_u3 (h ▸ mem_support_of_mem_uniquePath_right hT hz_mem.2
        (firstNeighbor_mem_support hT hzb))
    exact not_isBranchVertex_of_mem_uniquePath_nearestBranch hT hB hx hz_mem.2 hzb
      ⟨_, _, _, hu1, hu2, hu3, hne12, hne13, hne23⟩
  · rintro ⟨hw_supp, hwb⟩
    have hx_side : x ∈ hT.splitSide (firstNeighbor hT b x) b :=
      mem_splitSide_firstNeighbor hT hbx
    by_contra hnw
    have hwb_side : w ∈ hT.splitSide b (firstNeighbor hT b x) := by
      rw [← hT.compl_splitSide hbadj.symm]; exact hnw
    have hb_in : b ∈ (hT.uniquePath w x).support := by
      have hed := edge_mem_uniquePath_of_splitSide hT hbadj hwb_side hx_side
      exact Walk.fst_mem_support_of_mem_edges _ hed
    have hb_in' : b ∈ (hT.uniquePath x w).support := by
      rw [← hT.uniquePath_reverse w x, Walk.support_reverse]
      exact List.mem_reverse.mpr hb_in
    have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_supp
    have hdb := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_in'
    have hpos : 0 < T.dist w b := by
      rw [← T.vertexLength_def]; exact hT.vertexLength_pos_of_ne hwb.symm
    have hsym : T.dist b w = T.dist w b := dist_comm
    omega

/-- In a tree `T` with `B(T) ≠ ∅`, a vertex `v` belongs to `reducibleStemVerts hT hB` iff `v` lies
on `P_T[b₁, b₂]` for some (possibly equal) branch vertices `b₁, b₂ ∈ B(T)`. -/
theorem mem_reducibleStemVerts_iff_exists_branch_path {T : SimpleGraph V} [Fintype V]
    (hT : T.IsTree) (hB : T.branchVertexSet.Nonempty) {v : V} :
    v ∈ reducibleStemVerts hT hB ↔
      ∃ b₁ b₂ : V, T.IsBranchVertex b₁ ∧ T.IsBranchVertex b₂ ∧
        v ∈ (hT.uniquePath b₁ b₂).support := by
  classical
  constructor
  · intro hv
    by_cases hvB : T.IsBranchVertex v
    · exact ⟨v, v, hvB, hvB, by simp⟩
    · have hv_notL : ¬ T.IsLeaf v := by
        intro hvL
        have hmem := (mem_reducibleStemVerts_iff hT hB).mp hv v hvL (Walk.start_mem_support _)
        exact (nearestBranch_isBranchVertex hT hB hvL).not_isLeaf (hmem ▸ hvL)
      obtain ⟨b₀, hb₀⟩ := hB
      have hcard : 2 ≤ Fintype.card V :=
        Fintype.one_lt_card_iff.mpr ⟨v, b₀, fun h ↦ hvB (h ▸ hb₀)⟩
      have hdeg2 : T.degree v = 2 := by
        have hge1 := hT.one_le_degree hcard v
        have hne1 : T.degree v ≠ 1 := fun h ↦ hv_notL (isLeaf_iff_degree_eq_one.mpr h)
        have hlt3 : T.degree v < 3 := by
          by_contra hge; exact hvB (isBranchVertex_iff_three_le_degree.mpr (by omega))
        omega
      obtain ⟨u₁, u₂, hne12, hN⟩ := Finset.card_eq_two.mp
        (by rw [T.card_neighborFinset_eq_degree]; exact hdeg2)
      have hadj1 : T.Adj v u₁ := (mem_neighborFinset T v u₁).mp (by rw [hN]; simp)
      have hadj2 : T.Adj v u₂ := (mem_neighborFinset T v u₂).mp (by rw [hN]; simp)
      have hside_branch : ∀ u : V, T.Adj v u →
          ∃ b : V, T.IsBranchVertex b ∧ b ∈ hT.splitSide u v := by
        intro u hvu
        by_contra hno
        push Not at hno
        let S : Finset V := Finset.univ.filter fun w ↦ w ∈ hT.splitSide u v
        have hSne : S.Nonempty := ⟨u, by simp [S, hT.self_mem_splitSide]⟩
        obtain ⟨x, hxS, hx_max⟩ := Finset.exists_max_image S (fun w ↦ T.dist v w) hSne
        have hx_side : x ∈ hT.splitSide u v := (Finset.mem_filter.mp hxS).2
        have hxv : x ≠ v := fun h ↦ hT.notMem_splitSide_of_adj hvu.symm (h ▸ hx_side)
        have hxL : T.IsLeaf x := by
          refine ⟨firstNeighbor hT x v, firstNeighbor_adj hT hxv, fun y hxy ↦ ?_⟩
          by_contra hyne
          have hy_side : y ∈ hT.splitSide u v := by
            by_cases hyv : y = v
            · subst hyv
              exfalso
              have := (firstNeighbor_eq_iff hT hxv).mpr ⟨hxy, Walk.end_mem_support _⟩
              exact hyne this.symm
            · exact mem_splitSide_of_adj_ne_edge hT hvu.symm hxy
                (fun h ↦ by
                  rw [Sym2.eq_iff] at h
                  rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
                  · exact hyv rfl
                  · exact hxv rfl) hx_side
          have hle := hx_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_side⟩)
          have hchild := (hT.adj_iff_isChild_or_isChild (o := v)).mp hxy
          rcases hchild with hc | hc
          · have hd := hc.vertexLength_eq
            rw [T.vertexLength_def, T.vertexLength_def] at hd
            omega
          · have hpar := hT.isAncestor_treeParent_of_isChild hc
            rw [← firstNeighbor_def] at hpar
            exact hyne hpar.symm
        let yx := nearestBranch hT ⟨b₀, hb₀⟩ x hxL
        have hyx_B : T.IsBranchVertex yx := nearestBranch_isBranchVertex hT ⟨b₀, hb₀⟩ hxL
        have hyx_not : yx ∉ hT.splitSide u v := hno yx hyx_B
        have hyx_v : yx ∈ hT.splitSide v u := by
          rw [← hT.compl_splitSide hvu.symm]; exact hyx_not
        have hv_mem : v ∈ (hT.uniquePath x yx).support :=
          Walk.snd_mem_support_of_mem_edges _
            (edge_mem_uniquePath_of_splitSide hT hvu.symm hx_side hyx_v)
        have hveq := (mem_reducibleStemVerts_iff hT ⟨b₀, hb₀⟩).mp hv x hxL hv_mem
        exact hvB (hveq ▸ hyx_B)
      obtain ⟨b₁, hb₁B, hb₁S⟩ := hside_branch u₁ hadj1
      obtain ⟨b₂, hb₂B, hb₂S⟩ := hside_branch u₂ hadj2
      have hb₂_vu₁ : b₂ ∈ hT.splitSide v u₁ := by
        have hsub : hT.splitSide u₂ v ⊆ hT.splitSide v u₁ :=
          splitSide_subset_of_mem_splitSide hT hadj1 hadj2
            (hT.mem_splitSide_of_adj_ne hadj2 hadj1 hne12)
            (hT.mem_splitSide_of_adj_ne hadj1 hadj2 hne12.symm)
        exact hsub hb₂S
      have hed := edge_mem_uniquePath_of_splitSide hT hadj1.symm hb₁S hb₂_vu₁
      exact ⟨b₁, b₂, hb₁B, hb₂B, Walk.snd_mem_support_of_mem_edges _ hed⟩
  · rintro ⟨b₁, b₂, hb₁B, hb₂B, hv⟩
    rw [mem_reducibleStemVerts_iff]
    intro x hx hvx
    by_contra hne
    let b := nearestBranch hT hB x hx
    have hv_side : v ∈ hT.splitSide (firstNeighbor hT b x) b :=
      (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hx).mpr ⟨hvx, hne⟩
    have hbx : b ≠ x := fun h ↦ by
      have hbB : T.IsBranchVertex b := nearestBranch_isBranchVertex hT hB hx
      exact hbB.not_isLeaf (h ▸ hx)
    have hbadj : T.Adj b (firstNeighbor hT b x) := firstNeighbor_adj hT hbx
    have hb1_not : b₁ ∉ hT.splitSide (firstNeighbor hT b x) b := fun h ↦ by
      have ⟨hsupp, hneb⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hx).mp h
      exact not_isBranchVertex_of_mem_uniquePath_nearestBranch hT hB hx hsupp hneb hb₁B
    have hb2_not : b₂ ∉ hT.splitSide (firstNeighbor hT b x) b := fun h ↦ by
      have ⟨hsupp, hneb⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hx).mp h
      exact not_isBranchVertex_of_mem_uniquePath_nearestBranch hT hB hx hsupp hneb hb₂B
    have hb1_s : b₁ ∈ hT.splitSide b (firstNeighbor hT b x) := by
      rw [← hT.compl_splitSide hbadj.symm]; exact hb1_not
    have hb2_s : b₂ ∈ hT.splitSide b (firstNeighbor hT b x) := by
      rw [← hT.compl_splitSide hbadj.symm]; exact hb2_not
    have hv_other := mem_splitSide_of_mem_uniquePath hT hbadj hb1_s hb2_s hv
    exact Set.disjoint_left.mp (hT.disjoint_splitSide hbadj) hv_other hv_side

end HangingPaths

/-! ### 3. Edge-Swap Spanning Tree Construction & Degree/Leaf Accounting -/

section EdgeSwap

/-- `swapEdges T D A` deletes edge set `D` from `T` and adds edge set `A`. -/
def swapEdges (T : SimpleGraph V) (D A : Finset (Sym2 V)) : SimpleGraph V :=
  (T.deleteEdges (D : Set (Sym2 V))) ⊔ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- Adjacency characterization of `swapEdges T D A`. -/
@[scoped simp] theorem swapEdges_adj {T : SimpleGraph V} {D A : Finset (Sym2 V)} {u v : V} :
    (swapEdges T D A).Adj u v ↔
      (T.Adj u v ∧ s(u, v) ∉ D) ∨ (s(u, v) ∈ A ∧ u ≠ v) := by
  unfold swapEdges
  simp only [sup_adj, deleteEdges_adj, fromEdgeSet_adj, Finset.mem_coe]

/-- If `A ⊆ E(G)` and `T ≤ G`, then `swapEdges T D A ≤ G`. -/
theorem swapEdges_le {G T : SimpleGraph V} {D A : Finset (Sym2 V)} (hTG : T ≤ G)
    (hAG : ∀ e ∈ A, e ∈ G.edgeSet) : swapEdges T D A ≤ G := by
  intro u v huv
  rw [swapEdges_adj] at huv
  rcases huv with ⟨hT, _⟩ | ⟨hA, _⟩
  · exact hTG hT
  · exact hAG s(u, v) hA

/-- Edge-set cardinality of `swapEdges T D A` when `D ⊆ T.edgeFinset`, `A` is disjoint from
`T.edgeFinset`, and every edge of `A` is non-diagonal. -/
theorem card_edgeFinset_swapEdges [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {D A : Finset (Sym2 V)}
    (hDT : D ⊆ T.edgeFinset) (hAT : Disjoint A T.edgeFinset)
    (hAdiag : ∀ e ∈ A, ¬ e.IsDiag)
    [DecidableRel (swapEdges T D A).Adj] :
    (swapEdges T D A).edgeFinset.card = T.edgeFinset.card - D.card + A.card := by
  classical
  have hedge : (swapEdges T D A).edgeFinset = (T.edgeFinset \ D) ∪ A := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, swapEdges_adj, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inl ⟨h1, h2⟩
        · have hne : u ≠ v := fun h ↦ hAdiag s(u, v) h1 (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          exact Or.inr ⟨h1, hne⟩
  have hdisj : Disjoint (T.edgeFinset \ D) A :=
    Finset.disjoint_left.mpr fun e he hA ↦
      Finset.disjoint_left.mp hAT hA (Finset.mem_sdiff.mp he).1
  have hcard : ((T.edgeFinset \ D) ∪ A).card = (T.edgeFinset \ D).card + A.card :=
    Finset.card_union_of_disjoint hdisj
  have hsdiff : (T.edgeFinset \ D).card = T.edgeFinset.card - D.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDT]
  have hres : (swapEdges T D A).edgeFinset.card = T.edgeFinset.card - D.card + A.card := by
    rw [hedge, hcard, hsdiff]
  convert hres

/-- Criterion for `swapEdges T D A` to be a tree when `|D| = |A|`: it suffices that
`swapEdges T D A` is connected. -/
theorem isTree_swapEdges_of_connected [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {D A : Finset (Sym2 V)}
    (hDT : ∀ e ∈ D, e ∈ T.edgeSet) (hAT : ∀ e ∈ A, e ∉ T.edgeSet)
    (hAdiag : ∀ e ∈ A, ¬ e.IsDiag) (hcard : D.card = A.card)
    (hconn : (swapEdges T D A).Connected) : (swapEdges T D A).IsTree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hDT' : D ⊆ T.edgeFinset := fun e he ↦ mem_edgeFinset.mpr (hDT e he)
  have hAT' : Disjoint A T.edgeFinset :=
    Finset.disjoint_left.mpr fun e heA heT ↦ hAT e heA (mem_edgeFinset.mp heT)
  have hce := card_edgeFinset_swapEdges hDT' hAT' hAdiag
  have hTce := hT.card_edgeFinset
  have hDle : D.card ≤ T.edgeFinset.card := Finset.card_le_card hDT'
  have hnat : Nat.card (swapEdges T D A).edgeSet = (swapEdges T D A).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card]
  have heq_card : (swapEdges T D A).edgeFinset.card = T.edgeFinset.card := by
    have hce' : (swapEdges T D A).edgeFinset.card = T.edgeFinset.card - D.card + A.card := by
      convert hce
    omega
  rw [hnat, heq_card, Nat.card_eq_fintype_card]
  exact hTce

/-- Exact degree formula for `swapEdges T D A` at any vertex `v`:
`deg_{T'}(v) = deg_T(v) - |{e ∈ D : v ∈ e}| + |{e ∈ A : v ∈ e}|`. -/
theorem degree_swapEdges [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {D A : Finset (Sym2 V)}
    (hDT : ∀ e ∈ D, e ∈ T.edgeSet) (hAT : ∀ e ∈ A, e ∉ T.edgeSet)
    (hAdiag : ∀ e ∈ A, ¬ e.IsDiag) (v : V)
    [DecidableRel (swapEdges T D A).Adj] :
    (swapEdges T D A).degree v =
      T.degree v - (D.filter (v ∈ ·)).card + (A.filter (v ∈ ·)).card := by
  classical
  have hmap : ∀ (S : Finset (Sym2 V)), (∀ e ∈ S, ¬ e.IsDiag) →
      (S.filter (v ∈ ·)).card = (Finset.univ.filter fun w : V ↦ s(v, w) ∈ S).card := by
    intro S hS
    refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
    · intro e he
      have h1 := Finset.mem_filter.mp he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Sym2.other_spec h1.2]
      exact h1.1
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      rw [← Sym2.other_spec h1, ← Sym2.other_spec h2, heq]
    · intro w hw
      have hwS : s(v, w) ∈ S := (Finset.mem_filter.mp hw).2
      have hne : v ≠ w := fun h ↦ hS s(v, w) hwS (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hvmem : v ∈ s(v, w) := Sym2.mem_mk_left v w
      refine ⟨s(v, w), Finset.mem_filter.mpr ⟨hwS, hvmem⟩, ?_⟩
      have hspec := Sym2.other_spec hvmem
      rw [Sym2.eq_iff] at hspec
      rcases hspec with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hne
  have hDdiag : ∀ e ∈ D, ¬ e.IsDiag := fun e he ↦ T.not_isDiag_of_mem_edgeSet (hDT e he)
  rw [hmap D hDdiag, hmap A hAdiag, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  let N_T := T.neighborFinset v
  let N_D := Finset.univ.filter fun w : V ↦ s(v, w) ∈ D
  let N_A := Finset.univ.filter fun w : V ↦ s(v, w) ∈ A
  have hND_sub : N_D ⊆ N_T := by
    intro w hw
    rw [mem_neighborFinset]
    exact hDT s(v, w) (Finset.mem_filter.mp hw).2
  have hNA_disj : Disjoint (N_T \ N_D) N_A := by
    rw [Finset.disjoint_left]
    intro w hw hA
    have hwT : T.Adj v w := (mem_neighborFinset T v w).mp (Finset.mem_sdiff.mp hw).1
    exact hAT s(v, w) (Finset.mem_filter.mp hA).2 hwT
  have hN' : (swapEdges T D A).neighborFinset v = (N_T \ N_D) ∪ N_A := by
    ext w
    simp only [mem_neighborFinset, swapEdges_adj, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and, N_T, N_D, N_A]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h1
    · rintro (⟨h1, h2⟩ | h1)
      · exact Or.inl ⟨h1, h2⟩
      · have hne : v ≠ w := fun h ↦ hAdiag s(v, w) h1 (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        exact Or.inr ⟨h1, hne⟩
  have hcard : ((N_T \ N_D) ∪ N_A).card = (N_T \ N_D).card + N_A.card :=
    Finset.card_union_of_disjoint hNA_disj
  have hsdiff : (N_T \ N_D).card = N_T.card - N_D.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hND_sub]
  have hfinal : ((swapEdges T D A).neighborFinset v).card = N_T.card - N_D.card + N_A.card := by
    rw [hN', hcard, hsdiff]
  convert hfinal

/-- If `s` is a leaf of `T` that is not a leaf of `T'`, and no vertex outside `L(T)` becomes a
leaf of `T'`, then `|L(T')| < |L(T)|`. -/
theorem card_leafFinset_lt_of_lose_one_gain_none [Fintype V] {T T' : SimpleGraph V}
    {s : V} (hs : T.IsLeaf s) (hs' : ¬ T'.IsLeaf s)
    (hno_new : ∀ v : V, T'.IsLeaf v → T.IsLeaf v) :
    T'.leafFinset.card < T.leafFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro v hv
    exact mem_leafFinset.mpr (hno_new v (mem_leafFinset.mp hv))
  · intro heq
    have : s ∈ T'.leafFinset := heq ▸ mem_leafFinset.mpr hs
    exact hs' (mem_leafFinset.mp this)

/-- If two distinct leaves `s, t` of `T` cease to be leaves in `T'`, and every new leaf of `T'`
equals a single vertex `w`, then `|L(T')| < |L(T)|`. -/
theorem card_leafFinset_lt_of_lose_two_gain_at_most_one [Fintype V] {T T' : SimpleGraph V}
    {s t w : V} (hst : s ≠ t) (hs : T.IsLeaf s) (ht : T.IsLeaf t)
    (hs' : ¬ T'.IsLeaf s) (ht' : ¬ T'.IsLeaf t)
    (hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = w) :
    T'.leafFinset.card < T.leafFinset.card := by
  classical
  have hsub : T'.leafFinset ⊆ insert w ((T.leafFinset.erase s).erase t) := by
    intro v hv
    have hvL := mem_leafFinset.mp hv
    rcases hnew v hvL with hvT | hvw
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
        mem_leafFinset.mpr hvT⟩⟩)
      · rintro rfl; exact ht' hvL
      · rintro rfl; exact hs' hvL
    · rw [hvw]; exact Finset.mem_insert_self w _
  have hcard1 : T'.leafFinset.card ≤ (insert w ((T.leafFinset.erase s).erase t)).card :=
    Finset.card_le_card hsub
  have hcard2 : (insert w ((T.leafFinset.erase s).erase t)).card ≤
      ((T.leafFinset.erase s).erase t).card + 1 := Finset.card_insert_le _ _
  have hs_mem : s ∈ T.leafFinset := mem_leafFinset.mpr hs
  have ht_mem : t ∈ T.leafFinset.erase s :=
    Finset.mem_erase.mpr ⟨hst.symm, mem_leafFinset.mpr ht⟩
  have hcard3 : ((T.leafFinset.erase s).erase t).card = T.leafFinset.card - 2 := by
    rw [Finset.card_erase_of_mem ht_mem, Finset.card_erase_of_mem hs_mem]; omega
  have hge2 : 2 ≤ T.leafFinset.card := by
    have : ({s, t} : Finset V) ⊆ T.leafFinset := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_leafFinset.mpr hs
      · exact mem_leafFinset.mpr ht
    have hle := Finset.card_le_card this
    rw [Finset.card_pair hst] at hle
    exact hle
  omega

/-- Combined leaf-count drop lemma for the recurring pattern in Section 4:
`T'` loses leaf `t`, gains at most one new leaf `cs`, and if `cs ≠ s` then `s` also loses leaf
status. -/
theorem card_leafFinset_lt_of_leaf_branch_cut [Fintype V] {T T' : SimpleGraph V}
    {s t cs : V} (hst : s ≠ t) (hs : T.IsLeaf s) (ht : T.IsLeaf t)
    (ht' : ¬ T'.IsLeaf t)
    (hs'_of_ne : cs ≠ s → ¬ T'.IsLeaf s)
    (hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = cs) :
    T'.leafFinset.card < T.leafFinset.card := by
  by_cases hcs : cs = s
  · subst hcs
    exact card_leafFinset_lt_of_lose_one_gain_none ht ht' fun v hv ↦
      (hnew v hv).elim id fun h ↦ h ▸ hs
  · exact card_leafFinset_lt_of_lose_two_gain_at_most_one hst hs ht (hs'_of_ne hcs) ht' hnew

/-- **1-edge swap connectivity**: deleting one tree edge `s(a, b)` and adding an edge `s(u, v)`
joining `splitSide a b` to `splitSide b a` produces a connected graph. -/
theorem connected_swapEdges_one {T : SimpleGraph V} (hT : T.IsTree) {a b u v : V}
    (hab : T.Adj a b) (hu : u ∈ hT.splitSide a b) (hv : v ∈ hT.splitSide b a) :
    (swapEdges T {s(a, b)} {s(u, v)}).Connected := by
  have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp (hT.disjoint_splitSide hab) hu (h ▸ hv)
  have hle : T.deleteEdges {s(a, b)} ≤ swapEdges T {s(a, b)} {s(u, v)} := by
    intro x y hxy
    rw [swapEdges_adj]
    refine Or.inl ⟨hxy.1, fun hmem ↦ ?_⟩
    exact hxy.2 ⟨by simpa using hmem, hxy.1.ne⟩
  have hreach_uv : (swapEdges T {s(a, b)} {s(u, v)}).Reachable u v :=
    Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp, huv⟩)
  have hreach_a : ∀ w : V, (swapEdges T {s(a, b)} {s(u, v)}).Reachable w a := by
    intro w
    by_cases hw : w ∈ hT.splitSide a b
    · exact (reachable_deleteEdge_of_mem_splitSide hT hab hw).mono hle
    · have hwb : w ∈ hT.splitSide b a := by rw [← hT.compl_splitSide hab]; exact hw
      have h1 : (swapEdges T {s(a, b)} {s(u, v)}).Reachable w v :=
        (reachable_deleteEdge_of_same_splitSide hT hab.symm hwb hv).mono
          (by simpa [Sym2.eq_swap] using hle)
      have h2 : (swapEdges T {s(a, b)} {s(u, v)}).Reachable u a :=
        (reachable_deleteEdge_of_mem_splitSide hT hab hu).mono hle
      exact h1.trans (hreach_uv.symm.trans h2)
  have : Nonempty V := ⟨a⟩
  exact Connected.mk fun x y ↦ (hreach_a x).trans (hreach_a y).symm

/-- **General swap connectivity via component representatives**: if every vertex is reachable in
`T.deleteEdges D` from one of the representatives `rep i`, and the representatives are mutually
reachable in `swapEdges T D A`, then `swapEdges T D A` is connected. -/
theorem connected_swapEdges_of_reps {T : SimpleGraph V} {D A : Finset (Sym2 V)}
    {ι : Type*} [Nonempty ι] (rep : ι → V)
    (hcover : ∀ w : V, ∃ i : ι, (T.deleteEdges (D : Set (Sym2 V))).Reachable w (rep i))
    (hreps : ∀ i j : ι, (swapEdges T D A).Reachable (rep i) (rep j)) :
    (swapEdges T D A).Connected := by
  have hle : T.deleteEdges (D : Set (Sym2 V)) ≤ swapEdges T D A := by
    intro x y hxy
    rw [swapEdges_adj]
    exact Or.inl ⟨hxy.1, fun hmem ↦ hxy.2 ⟨hmem, hxy.1.ne⟩⟩
  have : Nonempty V := ⟨rep (Classical.arbitrary ι)⟩
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨j, hj⟩ := hcover y
  exact (hi.mono hle).trans ((hreps i j).trans (hj.mono hle).symm)

end EdgeSwap

end Papers.arxiv_2201_01043

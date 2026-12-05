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

public import Papers.arxiv_2201_01043.TreeSurgery

/-!
# Structural Claims on Optimal Spanning Trees (`arXiv:2201.01043v1`)

Formalizes the optimal-tree branch/leaf lower bounds and the first four structural claims on
optimal spanning trees from Section 4 of Pham Hoang Ha, *Spanning trees of $K_{1,4}$-free graphs
with a bounded number of leaves and branch vertices* (`arXiv:2201.01043v1`), under standard Lean
axioms:
- `branchVertexSet_nonempty_of_sum_ge`, `card_leafFinset_ge_of_sum_ge`: lower bounds on branch
  vertices and leaves of a tree with large `|L(T)| + |B(T)|`.
- `claim1_leaves_indep`: Claim 4.1 (`claim11`) — `L(T)` is an independent set in `G`.
- `claim2_not_adj_neighbor_of_branch`: Claim 4.2 (`claim12`) — no leaf `s` is adjacent in `G` to a
  tree-neighbor `x` of a branch vertex `b` lying on `P_T[s, x]`.
- `claim3_not_adj_pred_on_branch_path`: Claim 4.3 (`claim13`) — no leaf `s` is adjacent in `G` to
  two consecutive vertices along a branch-to-branch path with no internal branch vertices.
- `claim4_unique_leaf_neighbor_of_internal_branch_path`, `claim4_card_leaf_neighbors_le_one`:
  Claim 4.4 (`claim14`) — in a $K_{1,4}$-free graph, each internal vertex of a branch-to-branch
  path with no internal branch vertices has at most one leaf neighbor in `G`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01043

open SimpleGraph Finset

variable {V : Type*}

/-! ### 1. Private Tree & Leaf Helpers -/

section PrivateHelpers

/-- No internal vertex of a unique path in a tree is a leaf. -/
private theorem not_isLeaf_of_mem_uniquePath_internal {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hw : w ∈ (hT.uniquePath u v).support) (hwu : w ≠ u) (hwv : w ≠ v) :
    ¬ T.IsLeaf w := by
  intro hwL
  have h1 : T.Adj w (firstNeighbor hT w u) := firstNeighbor_adj hT hwu
  have h2 : T.Adj w (firstNeighbor hT w v) := firstNeighbor_adj hT hwv
  obtain ⟨z, _, hz_uniq⟩ := hwL
  have heq : firstNeighbor hT w u = firstNeighbor hT w v :=
    (hz_uniq _ h1).trans (hz_uniq _ h2).symm
  have hd1 : T.dist u (firstNeighbor hT w u) + 1 = T.dist u w := by
    have := hT.vertexLength_treeParent_add_one hwu
    simpa [firstNeighbor_def, T.vertexLength_def] using this
  have hmem2 : firstNeighbor hT w v ∈ (hT.uniquePath u v).support :=
    mem_support_of_mem_uniquePath_right hT hw (firstNeighbor_mem_support hT hwv)
  have hd2 : T.dist u (firstNeighbor hT w v) = T.dist u w + 1 := by
    have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
    have hdb := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem2
    have hdc := hT.dist_add_dist_eq_of_mem_uniquePath_support (firstNeighbor_mem_support hT hwv)
    have h12 : T.dist w (firstNeighbor hT w v) = 1 := dist_eq_one_iff_adj.mpr h2
    change T.dist w (firstNeighbor hT w v) + T.dist (firstNeighbor hT w v) v = T.dist w v at hdc
    omega
  rw [heq] at hd1
  omega

/-- Two leaves cannot be adjacent in a tree that contains a branch vertex. -/
private theorem not_adj_of_isLeaf_isLeaf {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {s t : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t) :
    ¬ T.Adj s t := by
  intro hst
  obtain ⟨b, hb⟩ := hB
  have hsb : s ≠ b := fun h ↦ hb.not_isLeaf (h ▸ hs)
  have htb : t ≠ b := fun h ↦ hb.not_isLeaf (h ▸ ht)
  obtain ⟨u, _, hu_uniq⟩ := hs
  have hfn : firstNeighbor hT s b = t :=
    (hu_uniq _ (firstNeighbor_adj hT hsb)).trans (hu_uniq _ hst).symm
  have ht_mem : t ∈ (hT.uniquePath s b).support := hfn ▸ firstNeighbor_mem_support hT hsb
  exact not_isLeaf_of_mem_uniquePath_internal hT ht_mem hst.ne' htb ht

/-- Every vertex distinct from a leaf `s` lies on the `u`-side of the unique incident edge
`{s, u}`. -/
private theorem mem_splitSide_of_isLeaf_ne {T : SimpleGraph V} (hT : T.IsTree)
    {s u w : V} (hs : T.IsLeaf s) (hsu : T.Adj s u) (hws : w ≠ s) :
    w ∈ hT.splitSide u s := by
  obtain ⟨z, _, hz_uniq⟩ := hs
  have hfn : firstNeighbor hT s w = u :=
    (hz_uniq _ (firstNeighbor_adj hT hws.symm)).trans (hz_uniq _ hsu).symm
  simpa [hfn] using mem_splitSide_firstNeighbor hT hws.symm

/-- Reversing the endpoints reverses the support of a tree path, preserving branch-free
interiority. -/
private theorem mem_uniquePath_symm {T : SimpleGraph V} (hT : T.IsTree) {u v w : V}
    (hw : w ∈ (hT.uniquePath u v).support) : w ∈ (hT.uniquePath v u).support := by
  rw [← hT.uniquePath_reverse u v, Walk.support_reverse]
  exact List.mem_reverse.mpr hw

/-- No leaf lies on the unique path between two branch vertices. -/
private theorem notMem_uniquePath_of_isLeaf_of_branches {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ s : V} (hb₁ : T.IsBranchVertex b₁) (hb₂ : T.IsBranchVertex b₂) (hs : T.IsLeaf s) :
    s ∉ (hT.uniquePath b₁ b₂).support := by
  intro hmem
  exact not_isLeaf_of_mem_uniquePath_internal hT hmem
    (fun h ↦ hb₁.not_isLeaf (h ▸ hs)) (fun h ↦ hb₂.not_isLeaf (h ▸ hs)) hs

/-- In a tree `T`, a finite graph with at least one edge has `2 ≤ Fintype.card V`. -/
private theorem two_le_card_of_adj [Fintype V] {T : SimpleGraph V} {u v : V} (h : T.Adj u v) :
    2 ≤ Fintype.card V :=
  Fintype.one_lt_card_iff.mpr ⟨u, v, h.ne⟩

/-- Helper for filtering singleton edge sets by vertex incidence. -/
private theorem card_filter_singleton_mem [DecidableEq V] (a b v : V) :
    (({s(a, b)} : Finset (Sym2 V)).filter (v ∈ ·)).card = if v = a ∨ v = b then 1 else 0 := by
  rw [Finset.filter_singleton]
  by_cases h : v = a ∨ v = b
  · simp [h, Sym2.mem_iff.mpr h]
  · have hm : v ∉ s(a, b) := fun hv ↦ h (Sym2.mem_iff.mp hv)
    simp [h, hm]

/-- Helper for filtering 2-element edge sets by vertex incidence. -/
private theorem card_filter_pair_mem [DecidableEq V] {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (v : V) :
    (({e₁, e₂} : Finset (Sym2 V)).filter (v ∈ ·)).card =
      (if v ∈ e₁ then 1 else 0) + (if v ∈ e₂ then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases h1 : v ∈ e₁
  · by_cases h2 : v ∈ e₂ <;> simp [h1, h2, hne]
  · by_cases h2 : v ∈ e₂ <;> simp [h1, h2]

/-- Helper for filtering 3-element edge sets by vertex incidence. -/
private theorem card_filter_triple_mem [DecidableEq V] {e₁ e₂ e₃ : Sym2 V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (v : V) :
    (({e₁, e₂, e₃} : Finset (Sym2 V)).filter (v ∈ ·)).card =
      (if v ∈ e₁ then 1 else 0) + (if v ∈ e₂ then 1 else 0) + (if v ∈ e₃ then 1 else 0) := by
  have h1 : e₁ ∉ ({e₂, e₃} : Finset (Sym2 V)) := by simp [h12, h13]
  rw [Finset.filter_insert]
  by_cases hm : v ∈ e₁
  · have hnf : e₁ ∉ ({e₂, e₃} : Finset (Sym2 V)).filter (v ∈ ·) := fun h ↦
      h1 (Finset.mem_filter.mp h).1
    simp only [hm, ↓reduceIte, Finset.card_insert_of_notMem hnf, card_filter_pair_mem h23]
    omega
  · simp only [hm, ↓reduceIte, card_filter_pair_mem h23]
    omega

end PrivateHelpers

/-! ### 2. Branch-Vertex and Leaf Lower Bounds -/

section LowerBounds

/-- A tree `T` with `m + k + 3 ≤ |L(T)| + |B(T)|` has at least one branch vertex. -/
theorem branchVertexSet_nonempty_of_sum_ge [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {k m : ℕ} (hge : m + k + 3 ≤ T.leafFinset.card + T.branchVertexFinset.card) :
    T.branchVertexSet.Nonempty := by
  classical
  by_contra hB
  have hBfin : T.branchVertexFinset = ∅ := by
    ext v
    simp only [mem_branchVertexFinset, Finset.notMem_empty, iff_false]
    exact fun hv ↦ hB ⟨v, mem_branchVertexSet_iff.mpr hv⟩
  have hBcard : T.branchVertexFinset.card = 0 := by rw [hBfin, Finset.card_empty]
  by_cases hnt : Nontrivial V
  · have hsum := hT.sum_degree_sub_two_eq_card_leafFinset
    rw [hBfin, Finset.sum_empty, zero_add] at hsum
    omega
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hLfin : T.leafFinset = ∅ := by
      ext v
      simp only [mem_leafFinset, Finset.notMem_empty, iff_false]
      rintro ⟨u, huv, _⟩
      exact huv.ne (Subsingleton.elim v u)
    have hLcard : T.leafFinset.card = 0 := by rw [hLfin, Finset.card_empty]
    omega

/-- If `m ≤ k + 1` and `m + k + 3 ≤ |L(T)| + |B(T)|`, then a tree `T` has at least `m + 2`
leaves. -/
theorem card_leafFinset_ge_of_sum_ge [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {k m : ℕ} (hmk : m ≤ k + 1)
    (hge : m + k + 3 ≤ T.leafFinset.card + T.branchVertexFinset.card) :
    m + 2 ≤ T.leafFinset.card := by
  obtain ⟨b, hb⟩ := branchVertexSet_nonempty_of_sum_ge hT hge
  obtain ⟨u₁, u₂, _, _, _, _, hne, _, _⟩ := isBranchVertex_iff.mp (mem_branchVertexSet_iff.mp hb)
  have : Nontrivial V := ⟨⟨u₁, u₂, hne⟩⟩
  have hle := hT.card_branchVertexFinset_add_two_le_card_leafFinset
  omega

end LowerBounds

/-! ### 3. Independent Leaves and Branch-Neighbor Non-Adjacency -/

section Claims1And2

/-- **Claim 4.1 (`claim11`)**: the leaf set of an optimal spanning tree with at least one branch
vertex is an independent set in `G`. -/
theorem claim1_leaves_indep [Fintype V] {G T : SimpleGraph V}
    (hopt : OptimalSpanningTree G T) (hB : T.branchVertexSet.Nonempty) :
    G.IsIndepSet (T.leafFinset : Set V) := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨hT, hTG, hC1, _⟩ := hopt
  intro s hs_mem t ht_mem hst hG_st
  have hs : T.IsLeaf s := mem_leafFinset.mp (Finset.mem_coe.mp hs_mem)
  have ht : T.IsLeaf t := mem_leafFinset.mp (Finset.mem_coe.mp ht_mem)
  let b := nearestBranch hT hB s hs
  have hb : T.IsBranchVertex b := nearestBranch_isBranchVertex hT hB hs
  have hbs_ne : b ≠ s := fun h ↦ hb.not_isLeaf (h ▸ hs)
  let bs := firstNeighbor hT b s
  have hbadj : T.Adj b bs := firstNeighbor_adj hT hbs_ne
  have hs_side : s ∈ hT.splitSide bs b := mem_splitSide_firstNeighbor hT hbs_ne
  have ht_not_side : t ∉ hT.splitSide bs b := by
    intro ht_side
    have ⟨ht_supp, htb⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp ht_side
    exact not_isLeaf_of_mem_uniquePath_internal hT ht_supp hst.symm htb ht
  have ht_side : t ∈ hT.splitSide b bs := by
    rw [← hT.compl_splitSide hbadj.symm]; exact ht_not_side
  have hnot_Tst : ¬ T.Adj s t := not_adj_of_isLeaf_isLeaf hT hB hs ht
  let D : Finset (Sym2 V) := {s(b, bs)}
  let A : Finset (Sym2 V) := {s(s, t)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he
    simp only [D, Finset.mem_singleton] at he
    rw [he]
    exact hbadj
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he
    simp only [A, Finset.mem_singleton] at he
    rw [he]
    exact hnot_Tst
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_singleton] at he
    rw [he, Sym2.mk_isDiag_iff]
    exact hst
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_singleton] at he
    rw [he]
    exact hG_st
  have hT'_conn : T'.Connected := by
    have hconn := connected_swapEdges_one hT hbadj.symm hs_side ht_side
    simpa [T', D, A, Sym2.eq_swap] using hconn
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag (by simp [D, A]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hbadj
  have hdeg : ∀ v : V, T'.degree v =
      T.degree v - (if v = b ∨ v = bs then 1 else 0) + (if v = s ∨ v = t then 1 else 0) := by
    intro v
    rw [degree_swapEdges hDT hAT hAdiag v, card_filter_singleton_mem, card_filter_singleton_mem]
  have htb : t ≠ b := fun h ↦ hb.not_isLeaf (h ▸ ht)
  have htbs : t ≠ bs := fun h ↦
    ht_not_side (h ▸ hT.self_mem_splitSide bs b)
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, hdeg t]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    simp [htb, htbs, hdt]
  have hs'_of_ne : bs ≠ s → ¬ T'.IsLeaf s := by
    intro hbs_s
    rw [isLeaf_iff_degree_eq_one, hdeg s]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    simp [hbs_ne.symm, hbs_s.symm, hds]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = bs := by
    intro v hv
    by_cases hvbs : v = bs
    · exact Or.inr hvbs
    · left
      rw [isLeaf_iff_degree_eq_one, hdeg v] at hv
      have hdv_ge : 1 ≤ T.degree v := hT.one_le_degree hcardV v
      by_cases hvb : v = b
      · subst hvb
        have hdb : 3 ≤ T.degree b := isBranchVertex_iff_three_le_degree.mp hb
        split_ifs at hv <;> omega
      · rw [isLeaf_iff_degree_eq_one]
        simp only [hvb, hvbs, or_self, ↓reduceIte, tsub_zero] at hv
        split_ifs at hv <;> omega
  have hlt := card_leafFinset_lt_of_leaf_branch_cut hst hs ht ht' hs'_of_ne hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

/-- **Claim 4.2 (`claim12`)**: in an optimal spanning tree, no leaf `s` is adjacent in `G` to a
tree-neighbor `x` of a branch vertex `b` when `b` lies on `P_T[s, x]`. -/
theorem claim2_not_adj_neighbor_of_branch [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) {b x s : V}
    (hb : T.IsBranchVertex b) (hbx : T.Adj b x) (hs : T.IsLeaf s)
    (hmem : b ∈ (hT.uniquePath s x).support) : ¬ G.Adj s x := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  intro hG_sx
  have hs_side : s ∈ hT.splitSide b x := (mem_splitSide_iff_mem_uniquePath hT).mpr hmem
  have hx_side : x ∈ hT.splitSide x b := hT.self_mem_splitSide x b
  have hsb : s ≠ b := fun h ↦ hb.not_isLeaf (h ▸ hs)
  have hsx : s ≠ x := hG_sx.ne
  have hnot_Tsx : ¬ T.Adj s x := fun hTsx ↦
    hsb (hT.eq_endpoints_of_adj_of_mem_splitSide hbx hTsx hs_side hx_side).1
  let D : Finset (Sym2 V) := {s(b, x)}
  let A : Finset (Sym2 V) := {s(s, x)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he
    simp only [D, Finset.mem_singleton] at he
    rw [he]
    exact hbx
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he
    simp only [A, Finset.mem_singleton] at he
    rw [he]
    exact hnot_Tsx
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_singleton] at he
    rw [he, Sym2.mk_isDiag_iff]
    exact hsx
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_singleton] at he
    rw [he]
    exact hG_sx
  have hT'_conn : T'.Connected := connected_swapEdges_one hT hbx hs_side hx_side
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag (by simp [D, A]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hbx
  have hdeg : ∀ v : V, T'.degree v =
      T.degree v - (if v = b ∨ v = x then 1 else 0) + (if v = s ∨ v = x then 1 else 0) := by
    intro v
    rw [degree_swapEdges hDT hAT hAdiag v, card_filter_singleton_mem, card_filter_singleton_mem]
  have hs' : ¬ T'.IsLeaf s := by
    rw [isLeaf_iff_degree_eq_one, hdeg s]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    simp [hsb, hsx, hds]
  have hno_new : ∀ v : V, T'.IsLeaf v → T.IsLeaf v := by
    intro v hv
    rw [isLeaf_iff_degree_eq_one, hdeg v] at hv
    rw [isLeaf_iff_degree_eq_one]
    have hdv_ge : 1 ≤ T.degree v := hT.one_le_degree hcardV v
    by_cases hvb : v = b
    · subst hvb
      have hdb : 3 ≤ T.degree v := isBranchVertex_iff_three_le_degree.mp hb
      split_ifs at hv <;> omega
    · by_cases hvx : v = x
      · subst hvx
        simp only [hvb, or_true, ↓reduceIte] at hv
        omega
      · simp only [hvb, hvx, or_self, ↓reduceIte, tsub_zero] at hv
        split_ifs at hv <;> omega
  have hlt := card_leafFinset_lt_of_lose_one_gain_none hs hs' hno_new
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

end Claims1And2

/-! ### 4. Consecutive-Vertex Non-Adjacency on Branch-to-Branch Paths -/

section Claim3

/-- Path splicing helper for the 2-edge swap replacing `s(x, xm)` and `s(s, sc)` with `s(s, x)`
and `s(s, xm)`: when `u ∈ splitSide x xm` and `v ∈ splitSide xm x`, the unique `u`-`v` path in
`T'` contains both `P_T[u, v]` and `s`. -/
private theorem splice_uniquePath_of_splitSide [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {x xm s sc u v : V} (hx_xm : T.Adj x xm)
    (hT'_tree : (swapEdges T {s(x, xm), s(s, sc)} {s(s, x), s(s, xm)}).IsTree)
    (hsx : s ≠ x) (hsxm : s ≠ xm)
    (hs_not : s ∉ (hT.uniquePath u v).support)
    (hu : u ∈ hT.splitSide x xm) (hv : v ∈ hT.splitSide xm x) :
    (∀ w ∈ (hT.uniquePath u v).support, w ∈ (hT'_tree.uniquePath u v).support) ∧
      s ∈ (hT'_tree.uniquePath u v).support := by
  let T' := swapEdges T {s(x, xm), s(s, sc)} {s(s, x), s(s, xm)}
  have hed : s(x, xm) ∈ (hT.uniquePath u v).edges :=
    edge_mem_uniquePath_of_splitSide hT hx_xm hu hv
  have hx_p : x ∈ (hT.uniquePath u v).support := Walk.fst_mem_support_of_mem_edges _ hed
  have hxm_p : xm ∈ (hT.uniquePath u v).support := Walk.snd_mem_support_of_mem_edges _ hed
  let p₁ := hT.uniquePath u x
  let p₂ := hT.uniquePath xm v
  have hp₁_sub : ∀ w ∈ p₁.support, w ∈ (hT.uniquePath u v).support := fun w hw ↦
    mem_support_of_mem_uniquePath_left hT hx_p hw
  have hp₂_sub : ∀ w ∈ p₂.support, w ∈ (hT.uniquePath u v).support := fun w hw ↦
    mem_support_of_mem_uniquePath_right hT hxm_p hw
  have hp₁_side : ∀ w ∈ p₁.support, w ∈ hT.splitSide x xm := fun w hw ↦
    mem_splitSide_of_mem_uniquePath hT hx_xm hu (hT.self_mem_splitSide x xm) hw
  have hp₂_side : ∀ w ∈ p₂.support, w ∈ hT.splitSide xm x := fun w hw ↦
    mem_splitSide_of_mem_uniquePath hT hx_xm.symm (hT.self_mem_splitSide xm x) hv hw
  have htransfer : ∀ {a b : V} (p : T.Walk a b),
      s ∉ p.support → s(x, xm) ∉ p.edges →
      ∃ q : T'.Walk a b, q.support = p.support := by
    intro a b p hns hne
    refine ⟨p.transfer T' fun e he ↦ ?_, Walk.support_transfer _ _⟩
    have hTe : e ∈ T.edgeSet := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ y z =>
      rw [mem_edgeSet, swapEdges_adj]
      refine Or.inl ⟨hTe, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ hne (h ▸ he), fun h ↦ ?_⟩
      have hs_in : s ∈ s(y, z) := h ▸ Sym2.mem_mk_left s sc
      rcases Sym2.mem_iff.mp hs_in with rfl | rfl
      · exact hns (Walk.fst_mem_support_of_mem_edges _ he)
      · exact hns (Walk.snd_mem_support_of_mem_edges _ he)
  have hs_p₁ : s ∉ p₁.support := fun h ↦ hs_not (hp₁_sub s h)
  have hs_p₂ : s ∉ p₂.support := fun h ↦ hs_not (hp₂_sub s h)
  have hne_p₁ : s(x, xm) ∉ p₁.edges :=
    edge_notMem_uniquePath_of_same_splitSide hT hx_xm hu (hT.self_mem_splitSide x xm)
  have hne_p₂ : s(x, xm) ∉ p₂.edges := by
    have := edge_notMem_uniquePath_of_same_splitSide hT hx_xm.symm
      (hT.self_mem_splitSide xm x) hv
    rwa [Sym2.eq_swap] at this
  obtain ⟨q₁, hq₁_supp⟩ := htransfer p₁ hs_p₁ hne_p₁
  obtain ⟨q₂, hq₂_supp⟩ := htransfer p₂ hs_p₂ hne_p₂
  have hT'_xs : T'.Adj x s := by
    rw [swapEdges_adj]; exact Or.inr ⟨by simp [Sym2.eq_swap], hsx.symm⟩
  have hT'_sxm : T'.Adj s xm := by
    rw [swapEdges_adj]; exact Or.inr ⟨by simp, hsxm⟩
  let q : T'.Walk u v := q₁.append (Walk.cons hT'_xs (Walk.cons hT'_sxm q₂))
  have hq_supp : q.support = p₁.support ++ (s :: p₂.support) := by
    simp [q, Walk.support_append, hq₁_supp, hq₂_supp]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_supp, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath u x).support_nodup,
      List.nodup_cons.mpr ⟨hs_p₂, (hT.uniquePath_isPath xm v).support_nodup⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb₂
    · exact fun h ↦ hs_p₁ (h ▸ ha)
    · exact fun h ↦ Set.disjoint_left.mp (hT.disjoint_splitSide hx_xm)
        (hp₁_side a ha) (h ▸ hp₂_side b hb₂)
  have hq_eq : hT'_tree.uniquePath u v = q := (hT'_tree.uniquePath_eq_of_isPath hq_path).symm
  have hp_orig : (hT.uniquePath u v).support = p₁.support ++ p₂.support := by
    let p' : T.Walk u v := p₁.append (Walk.cons hx_xm p₂)
    have hp'_supp : p'.support = p₁.support ++ p₂.support := by
      simp [p', Walk.support_append]
    have hp'_path : p'.IsPath := by
      rw [Walk.isPath_def, hp'_supp, List.nodup_append]
      refine ⟨(hT.uniquePath_isPath u x).support_nodup,
        (hT.uniquePath_isPath xm v).support_nodup, ?_⟩
      intro a ha b hb h
      exact Set.disjoint_left.mp (hT.disjoint_splitSide hx_xm)
        (hp₁_side a ha) (h ▸ hp₂_side b hb)
    have hpeq : hT.uniquePath u v = p' := (hT.uniquePath_eq_of_isPath hp'_path).symm
    rw [hpeq, hp'_supp]
  rw [hq_eq, hq_supp, hp_orig]
  refine ⟨fun w hw ↦ ?_, by simp⟩
  rcases List.mem_append.mp hw with hw₁ | hw₂
  · exact List.mem_append_left _ hw₁
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hw₂)

/-- **Claim 4.3 (`claim13`)**: along a tree path `P_T[b, r]` between branch vertices with no
internal branch vertices, no leaf `s` is adjacent in `G` to both `x` and `firstNeighbor hT x b`. -/
theorem claim3_not_adj_pred_on_branch_path [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) {b r s x : V}
    (hb : T.IsBranchVertex b) (hr : T.IsBranchVertex r)
    (hbr : ∀ w ∈ (hT.uniquePath b r).support, T.IsBranchVertex w → w = b ∨ w = r)
    (hs : T.IsLeaf s) (hx : x ∈ (hT.uniquePath b r).support) (hxb : x ≠ b)
    (hsx : G.Adj s x) : ¬ G.Adj s (firstNeighbor hT x b) := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, hC2⟩ := hopt
  have hopt' : OptimalSpanningTree G T := by
    rw [optimalSpanningTree_def]; exact ⟨hT, hTG, hC1, hC2⟩
  intro hsxm
  let xm := firstNeighbor hT x b
  have hx_xm : T.Adj x xm := firstNeighbor_adj hT hxb
  have hB : T.branchVertexSet.Nonempty := ⟨b, hb⟩
  let c := nearestBranch hT hB s hs
  have hc : T.IsBranchVertex c := nearestBranch_isBranchVertex hT hB hs
  have hsc_ne : s ≠ c := fun h ↦ hc.not_isLeaf (h ▸ hs)
  let sc := firstNeighbor hT s c
  have hs_sc : T.Adj s sc := firstNeighbor_adj hT hsc_ne
  have hxm_br : xm ∈ (hT.uniquePath b r).support :=
    mem_support_of_mem_uniquePath_left hT hx
      (mem_uniquePath_symm hT (firstNeighbor_mem_support hT hxb))
  have hs_not_br : s ∉ (hT.uniquePath b r).support :=
    notMem_uniquePath_of_isLeaf_of_branches hT hb hr hs
  have hs_ne_x : s ≠ x := fun h ↦ hs_not_br (h ▸ hx)
  have hs_ne_xm : s ≠ xm := fun h ↦ hs_not_br (h ▸ hxm_br)
  have hnot_Tsx : ¬ T.Adj s x := by
    intro hTsx
    have ⟨u, _, hu_uniq⟩ := hs
    have hx_eq_sc : x = sc := (hu_uniq _ hTsx).trans (hu_uniq _ hs_sc).symm
    have hx_stem : x ∈ reducibleStemVerts hT hB :=
      (mem_reducibleStemVerts_iff_exists_branch_path hT hB).mpr ⟨b, r, hb, hr, hx⟩
    have hx_eq_c : x = c := (mem_reducibleStemVerts_iff hT hB).mp hx_stem s hs
      (hx_eq_sc ▸ firstNeighbor_mem_support hT hsc_ne)
    have hx_eq_r : x = r := (hbr x hx (hx_eq_c ▸ hc)).resolve_left hxb
    subst hx_eq_r
    have hs_side : s ∈ hT.splitSide x xm :=
      hT.mem_splitSide_of_adj_ne hx_xm hTsx.symm hs_ne_xm
    have hmem : x ∈ (hT.uniquePath s xm).support :=
      (mem_splitSide_iff_mem_uniquePath hT).mp hs_side
    exact claim2_not_adj_neighbor_of_branch hT hopt' hr hx_xm hs hmem hsxm
  have hnot_Tsxm : ¬ T.Adj s xm := by
    intro hTsxm
    have ⟨u, _, hu_uniq⟩ := hs
    have hxm_eq_sc : xm = sc := (hu_uniq _ hTsxm).trans (hu_uniq _ hs_sc).symm
    have hxm_stem : xm ∈ reducibleStemVerts hT hB :=
      (mem_reducibleStemVerts_iff_exists_branch_path hT hB).mpr ⟨b, r, hb, hr, hxm_br⟩
    have hxm_eq_c : xm = c := (mem_reducibleStemVerts_iff hT hB).mp hxm_stem s hs
      (hxm_eq_sc ▸ firstNeighbor_mem_support hT hsc_ne)
    have hxm_ne_r : xm ≠ r := by
      intro h
      have hd1 : T.dist b xm + 1 = T.dist b x := by
        have := hT.vertexLength_treeParent_add_one hxb
        simpa [xm, firstNeighbor_def, T.vertexLength_def] using this
      have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
      rw [h] at hd1
      omega
    have hxm_eq_b : xm = b := (hbr xm hxm_br (hxm_eq_c ▸ hc)).resolve_right hxm_ne_r
    have hbx_adj : T.Adj b x := hxm_eq_b ▸ hx_xm.symm
    have hbs_adj : T.Adj b s := hxm_eq_b ▸ hTsxm.symm
    have hs_side : s ∈ hT.splitSide b x :=
      hT.mem_splitSide_of_adj_ne hbx_adj hbs_adj hs_ne_x
    have hmem : b ∈ (hT.uniquePath s x).support :=
      (mem_splitSide_iff_mem_uniquePath hT).mp hs_side
    exact claim2_not_adj_neighbor_of_branch hT hopt' hb hbx_adj hs hmem hsx
  have hsc_ne_x : sc ≠ x := fun h ↦ hnot_Tsx (h ▸ hs_sc)
  have hsc_ne_xm : sc ≠ xm := fun h ↦ hnot_Tsxm (h ▸ hs_sc)
  have hD_ne : s(x, xm) ≠ s(s, sc) := fun h ↦ by
    have : s ∈ s(x, xm) := h ▸ Sym2.mem_mk_left s sc
    rcases Sym2.mem_iff.mp this with h1 | h1
    · exact hs_ne_x h1
    · exact hs_ne_xm h1
  have hA_ne : s(s, x) ≠ s(s, xm) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hx_xm.ne h1
    · exact hs_ne_xm h1
  let D : Finset (Sym2 V) := {s(x, xm), s(s, sc)}
  let A : Finset (Sym2 V) := {s(s, x), s(s, xm)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hx_xm
    · exact hs_sc
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hnot_Tsx
    · exact hnot_Tsxm
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
    · exact hs_ne_x
    · exact hs_ne_xm
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hsx
    · exact hsxm
  have hT'_conn : T'.Connected := by
    refine connected_swapEdges_of_reps (rep := ![s, x, xm]) (fun w ↦ ?_) (fun i j ↦ ?_)
    · by_cases hws : w = s
      · exact ⟨0, hws ▸ Reachable.refl _⟩
      · have hw_sc : w ∈ hT.splitSide sc s := mem_splitSide_of_isLeaf_ne hT hs hs_sc hws
        have hx_sc : x ∈ hT.splitSide sc s := mem_splitSide_of_isLeaf_ne hT hs hs_sc hs_ne_x.symm
        have hxm_sc : xm ∈ hT.splitSide sc s :=
          mem_splitSide_of_isLeaf_ne hT hs hs_sc hs_ne_xm.symm
        by_cases hwx : w ∈ hT.splitSide x xm
        · refine ⟨1, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
          simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hwx, hT.self_mem_splitSide x xm⟩
            · exact Or.inr ⟨hwx, hT.self_mem_splitSide x xm⟩
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨hw_sc, hx_sc⟩
            · exact Or.inl ⟨hw_sc, hx_sc⟩
        · have hwxm : w ∈ hT.splitSide xm x := by
            rw [← hT.compl_splitSide hx_xm]; exact hwx
          refine ⟨2, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
          simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨hwxm, hT.self_mem_splitSide xm x⟩
            · exact Or.inl ⟨hwxm, hT.self_mem_splitSide xm x⟩
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨hw_sc, hxm_sc⟩
            · exact Or.inl ⟨hw_sc, hxm_sc⟩
    · have h01 : T'.Reachable s x :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A], hs_ne_x⟩)
      have h02 : T'.Reachable s xm :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A], hs_ne_xm⟩)
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01
      · exact h02
      · exact h01.symm
      · exact Reachable.refl _
      · exact h01.symm.trans h02
      · exact h02.symm
      · exact h02.symm.trans h01
      · exact Reachable.refl _
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag
      (by rw [Finset.card_pair hD_ne, Finset.card_pair hA_ne]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hx_xm
  have hdeg_s : T'.degree s = 2 := by
    rw [degree_swapEdges hDT hAT hAdiag s, card_filter_pair_mem hD_ne,
      card_filter_pair_mem hA_ne]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(x, xm) := by simp [Sym2.mem_iff, hs_ne_x, hs_ne_xm]
    simp [hds, h1]
  have hdeg_sc : T'.degree sc = T.degree sc - 1 := by
    rw [degree_swapEdges hDT hAT hAdiag sc, card_filter_pair_mem hD_ne,
      card_filter_pair_mem hA_ne]
    have h1 : sc ∉ s(x, xm) := by simp [Sym2.mem_iff, hsc_ne_x, hsc_ne_xm]
    have h2 : sc ∉ s(s, x) := by simp [Sym2.mem_iff, hs_sc.ne', hsc_ne_x]
    have h3 : sc ∉ s(s, xm) := by simp [Sym2.mem_iff, hs_sc.ne', hsc_ne_xm]
    simp [h1, h2, h3]
  have hdeg_other : ∀ v : V, v ≠ s → v ≠ sc → T'.degree v = T.degree v := by
    intro v hvs hvsc
    rw [degree_swapEdges hDT hAT hAdiag v, card_filter_pair_mem hD_ne,
      card_filter_pair_mem hA_ne]
    have hdv : 1 ≤ T.degree v := hT.one_le_degree hcardV v
    have h0 : v ∉ s(s, sc) := by simp [Sym2.mem_iff, hvs, hvsc]
    by_cases hvx : v = x
    · subst hvx
      have h1 : v ∉ s(s, xm) := by simp [Sym2.mem_iff, hvs, hx_xm.ne]
      simp [h0, h1]; omega
    · by_cases hvxm : v = xm
      · subst hvxm
        have h1 : xm ∉ s(s, x) := by simp [Sym2.mem_iff, hs_ne_xm.symm, hx_xm.ne']
        simp [h0, h1]; omega
      · have h1 : v ∉ s(x, xm) := by simp [Sym2.mem_iff, hvx, hvxm]
        have h2 : v ∉ s(s, x) := by simp [Sym2.mem_iff, hvs, hvx]
        have h3 : v ∉ s(s, xm) := by simp [Sym2.mem_iff, hvs, hvxm]
        simp [h0, h1, h2, h3]
  have hs' : ¬ T'.IsLeaf s := by
    rw [isLeaf_iff_degree_eq_one, hdeg_s]; decide
  by_cases hsc_c : sc = c
  · have hno_new : ∀ v : V, T'.IsLeaf v → T.IsLeaf v := by
      intro v hv
      by_cases hvs : v = s
      · exact absurd (hvs ▸ hv) hs'
      · by_cases hvsc : v = sc
        · subst hvsc
          rw [isLeaf_iff_degree_eq_one, hdeg_sc] at hv
          have hdc : 3 ≤ T.degree sc :=
            isBranchVertex_iff_three_le_degree.mp (hsc_c ▸ hc)
          omega
        · rw [isLeaf_iff_degree_eq_one, hdeg_other v hvs hvsc] at hv
          exact isLeaf_iff_degree_eq_one.mpr hv
    have hlt := card_leafFinset_lt_of_lose_one_gain_none hs hs' hno_new
    exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)
  · have hdeg_sc_T : T.degree sc = 2 :=
      degree_eq_two_of_mem_uniquePath_nearestBranch hT hB hs
        (firstNeighbor_mem_support hT hsc_ne) hs_sc.ne' hsc_c
    have hsc_leaf' : T'.IsLeaf sc := by
      rw [isLeaf_iff_degree_eq_one, hdeg_sc, hdeg_sc_T]
    have hsc_not_leaf : ¬ T.IsLeaf sc := by
      rw [isLeaf_iff_degree_eq_one, hdeg_sc_T]; decide
    have hleaf_eq : T'.leafFinset = insert sc (T.leafFinset.erase s) := by
      ext v
      simp only [mem_leafFinset, Finset.mem_insert, Finset.mem_erase]
      by_cases hvs : v = s
      · subst hvs
        exact ⟨fun h ↦ absurd h hs',
          fun h ↦ h.elim (fun h1 ↦ absurd h1 hs_sc.ne) (fun h1 ↦ absurd rfl h1.1)⟩
      · by_cases hvsc : v = sc
        · subst hvsc
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hsc_leaf'⟩
        · simp only [hvsc, false_or]
          rw [isLeaf_iff_degree_eq_one, isLeaf_iff_degree_eq_one, hdeg_other v hvs hvsc]
          exact ⟨fun h ↦ ⟨hvs, h⟩, fun h ↦ h.2⟩
    have hleaf_card : T'.leafFinset.card = T.leafFinset.card := by
      have hsc_not_mem : sc ∉ T.leafFinset.erase s := fun h ↦
        hsc_not_leaf (mem_leafFinset.mp (Finset.mem_erase.mp h).2)
      have hs_mem : s ∈ T.leafFinset := mem_leafFinset.mpr hs
      rw [hleaf_eq, Finset.card_insert_of_notMem hsc_not_mem, Finset.card_erase_of_mem hs_mem]
      have hpos : 0 < T.leafFinset.card := Finset.card_pos.mpr ⟨s, hs_mem⟩
      omega
    have hB_iff : ∀ v : V, T'.IsBranchVertex v ↔ T.IsBranchVertex v := by
      intro v
      simp only [isBranchVertex_iff_three_le_degree]
      by_cases hvs : v = s
      · subst hvs
        have hds : T.degree v = 1 := isLeaf_iff_degree_eq_one.mp hs
        rw [hdeg_s, hds]; decide
      · by_cases hvsc : v = sc
        · subst hvsc
          rw [hdeg_sc, hdeg_sc_T]; decide
        · rw [hdeg_other v hvs hvsc]
    have hB' : T'.branchVertexSet.Nonempty := ⟨b, (hB_iff b).mpr hb⟩
    have hstem_sub : reducibleStemVerts hT hB ⊆ reducibleStemVerts hT'_tree hB' := by
      intro v hv
      obtain ⟨b₁, b₂, hb₁, hb₂, hv_p⟩ :=
        (mem_reducibleStemVerts_iff_exists_branch_path hT hB).mp hv
      refine (mem_reducibleStemVerts_iff_exists_branch_path hT'_tree hB').mpr
        ⟨b₁, b₂, (hB_iff b₁).mpr hb₁, (hB_iff b₂).mpr hb₂, ?_⟩
      have hs_nb : s ∉ (hT.uniquePath b₁ b₂).support :=
        notMem_uniquePath_of_isLeaf_of_branches hT hb₁ hb₂ hs
      by_cases hb₁_x : b₁ ∈ hT.splitSide x xm
      · by_cases hb₂_x : b₂ ∈ hT.splitSide x xm
        · have hne_e : s(x, xm) ∉ (hT.uniquePath b₁ b₂).edges :=
            edge_notMem_uniquePath_of_same_splitSide hT hx_xm hb₁_x hb₂_x
          let q : T'.Walk b₁ b₂ := (hT.uniquePath b₁ b₂).transfer T' fun e he ↦ by
            have hTe := (hT.uniquePath b₁ b₂).edges_subset_edgeSet he
            induction e using Sym2.ind with
            | _ y z =>
              rw [mem_edgeSet, swapEdges_adj]
              refine Or.inl ⟨hTe, ?_⟩
              simp only [D, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h ↦ hne_e (h ▸ he), fun h ↦ ?_⟩
              rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left s sc) with rfl | rfl
              · exact hs_nb (Walk.fst_mem_support_of_mem_edges _ he)
              · exact hs_nb (Walk.snd_mem_support_of_mem_edges _ he)
          have hqp : q.IsPath := by
            rw [Walk.isPath_def, Walk.support_transfer]
            exact (hT.uniquePath_isPath b₁ b₂).support_nodup
          rw [← hT'_tree.uniquePath_eq_of_isPath hqp, Walk.support_transfer]
          exact hv_p
        · have hb₂_xm : b₂ ∈ hT.splitSide xm x := by
            rw [← hT.compl_splitSide hx_xm]; exact hb₂_x
          exact (splice_uniquePath_of_splitSide hT hx_xm hT'_tree hs_ne_x hs_ne_xm
            hs_nb hb₁_x hb₂_xm).1 v hv_p
      · have hb₁_xm : b₁ ∈ hT.splitSide xm x := by
          rw [← hT.compl_splitSide hx_xm]; exact hb₁_x
        by_cases hb₂_x : b₂ ∈ hT.splitSide x xm
        · have hv_rev : v ∈ (hT.uniquePath b₂ b₁).support := mem_uniquePath_symm hT hv_p
          have hs_rev : s ∉ (hT.uniquePath b₂ b₁).support := fun h ↦
            hs_nb (mem_uniquePath_symm hT h)
          exact mem_uniquePath_symm hT'_tree
            ((splice_uniquePath_of_splitSide hT hx_xm hT'_tree hs_ne_x hs_ne_xm
              hs_rev hb₂_x hb₁_xm).1 v hv_rev)
        · have hb₂_xm : b₂ ∈ hT.splitSide xm x := by
            rw [← hT.compl_splitSide hx_xm]; exact hb₂_x
          have hne_e : s(x, xm) ∉ (hT.uniquePath b₁ b₂).edges := by
            have := edge_notMem_uniquePath_of_same_splitSide hT hx_xm.symm hb₁_xm hb₂_xm
            rwa [Sym2.eq_swap] at this
          let q : T'.Walk b₁ b₂ := (hT.uniquePath b₁ b₂).transfer T' fun e he ↦ by
            have hTe := (hT.uniquePath b₁ b₂).edges_subset_edgeSet he
            induction e using Sym2.ind with
            | _ y z =>
              rw [mem_edgeSet, swapEdges_adj]
              refine Or.inl ⟨hTe, ?_⟩
              simp only [D, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h ↦ hne_e (h ▸ he), fun h ↦ ?_⟩
              rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left s sc) with rfl | rfl
              · exact hs_nb (Walk.fst_mem_support_of_mem_edges _ he)
              · exact hs_nb (Walk.snd_mem_support_of_mem_edges _ he)
          have hqp : q.IsPath := by
            rw [Walk.isPath_def, Walk.support_transfer]
            exact (hT.uniquePath_isPath b₁ b₂).support_nodup
          rw [← hT'_tree.uniquePath_eq_of_isPath hqp, Walk.support_transfer]
          exact hv_p
    have hs_in_stem' : s ∈ reducibleStemVerts hT'_tree hB' := by
      refine (mem_reducibleStemVerts_iff_exists_branch_path hT'_tree hB').mpr
        ⟨r, b, (hB_iff r).mpr hr, (hB_iff b).mpr hb, ?_⟩
      have hb_side : b ∈ hT.splitSide xm x := mem_splitSide_firstNeighbor hT hxb
      have hr_side : r ∈ hT.splitSide x xm := by
        by_contra hrn
        have hr_xm : r ∈ hT.splitSide xm x := by rw [← hT.compl_splitSide hx_xm]; exact hrn
        exact hT.notMem_splitSide_of_adj hx_xm.symm
          (mem_splitSide_of_mem_uniquePath hT hx_xm.symm hb_side hr_xm hx)
      have hs_rb : s ∉ (hT.uniquePath r b).support := fun h ↦
        hs_not_br (mem_uniquePath_symm hT h)
      exact (splice_uniquePath_of_splitSide hT hx_xm hT'_tree hs_ne_x hs_ne_xm
        hs_rb hr_side hb_side).2
    have hs_not_stem : s ∉ reducibleStemVerts hT hB := fun h ↦
      hsc_ne ((mem_reducibleStemVerts_iff hT hB).mp h s hs (Walk.start_mem_support _))
    have hlt_stem : reducibleStemCard hT < reducibleStemCard hT'_tree := by
      rw [reducibleStemCard_eq hT hB, reducibleStemCard_eq hT'_tree hB']
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hstem_sub, fun heq ↦ hs_not_stem (heq ▸ hs_in_stem')⟩)
    exact absurd (hC2 T' hT'_le hT'_tree hleaf_card) (not_le_of_gt hlt_stem)

end Claim3

/-! ### 5. Unique Leaf Neighbor on Internal Branch-Path Vertices -/

section Claim4

/-- Directional core of the unique-leaf-neighbor claim: derives a contradiction from two distinct
leaf neighbors `s, t` of an internal vertex `x ∈ P_T[b, r]` when `s ∈ splitSide xm x` and
`G.Adj xm xp`. -/
private theorem claim4_aux [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) {b r x s t : V}
    (hb : T.IsBranchVertex b) (hr : T.IsBranchVertex r)
    (hbr : ∀ w ∈ (hT.uniquePath b r).support, T.IsBranchVertex w → w = b ∨ w = r)
    (hx : x ∈ (hT.uniquePath b r).support) (hxb : x ≠ b) (hxr : x ≠ r)
    (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t)
    (hxs : G.Adj x s) (hxt : G.Adj x t)
    (hG_xmxp : G.Adj (firstNeighbor hT x b) (firstNeighbor hT x r))
    (hs_side : s ∈ hT.splitSide (firstNeighbor hT x b) x) : False := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  let xm := firstNeighbor hT x b
  let xp := firstNeighbor hT x r
  have hx_xm : T.Adj x xm := firstNeighbor_adj hT hxb
  have hx_xp : T.Adj x xp := firstNeighbor_adj hT hxr
  have hB : T.branchVertexSet.Nonempty := ⟨b, hb⟩
  have hb_side : b ∈ hT.splitSide xm x := mem_splitSide_firstNeighbor hT hxb
  have hr_side : r ∈ hT.splitSide xp x := mem_splitSide_firstNeighbor hT hxr
  have hxm_ne_xp : xm ≠ xp := by
    intro h
    have hr_xm : r ∈ hT.splitSide xm x := h ▸ hr_side
    exact hT.notMem_splitSide_of_adj hx_xm.symm
      (mem_splitSide_of_mem_uniquePath hT hx_xm.symm hb_side hr_xm hx)
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hx_xm
  have hdeg_x : T.degree x = 2 := by
    have hnotB : ¬ T.IsBranchVertex x := fun h ↦ by
      rcases hbr x hx h with rfl | rfl
      · exact hxb rfl
      · exact hxr rfl
    have hlt3 : T.degree x < 3 := by
      by_contra hge; exact hnotB (isBranchVertex_iff_three_le_degree.mpr (by omega))
    have hne1 : T.degree x ≠ 1 := fun h ↦
      not_isLeaf_of_mem_uniquePath_internal hT hx hxb hxr (isLeaf_iff_degree_eq_one.mpr h)
    have hge1 : 1 ≤ T.degree x := hT.one_le_degree hcardV x
    omega
  have hNx : T.neighborFinset x = {xm, xp} := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_neighborFinset]
      rcases hu with rfl | rfl <;> assumption
    · rw [T.card_neighborFinset_eq_degree, hdeg_x, Finset.card_pair hxm_ne_xp]
  have hsplit_union : ∀ w : V, w ≠ x → w ∈ hT.splitSide xm x ∨ w ∈ hT.splitSide xp x := by
    intro w hwx
    have hfn_mem : firstNeighbor hT x w ∈ ({xm, xp} : Finset V) := by
      rw [← hNx, mem_neighborFinset]; exact firstNeighbor_adj hT hwx.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfn_mem
    rcases hfn_mem with h | h
    · exact Or.inl (h ▸ mem_splitSide_firstNeighbor hT hwx.symm)
    · exact Or.inr (h ▸ mem_splitSide_firstNeighbor hT hwx.symm)
  have hsub_xm_xxp : hT.splitSide xm x ⊆ hT.splitSide x xp :=
    splitSide_subset_of_mem_splitSide hT hx_xp hx_xm
      (hT.mem_splitSide_of_adj_ne hx_xm hx_xp hxm_ne_xp.symm)
      (hT.mem_splitSide_of_adj_ne hx_xp hx_xm hxm_ne_xp)
  have hsub_xp_xxm : hT.splitSide xp x ⊆ hT.splitSide x xm :=
    splitSide_subset_of_mem_splitSide hT hx_xm hx_xp
      (hT.mem_splitSide_of_adj_ne hx_xp hx_xm hxm_ne_xp)
      (hT.mem_splitSide_of_adj_ne hx_xm hx_xp hxm_ne_xp.symm)
  let c := nearestBranch hT hB s hs
  have hc : T.IsBranchVertex c := nearestBranch_isBranchVertex hT hB hs
  have hcs_ne : c ≠ s := fun h ↦ hc.not_isLeaf (h ▸ hs)
  let cs := firstNeighbor hT c s
  have hc_cs : T.Adj c cs := firstNeighbor_adj hT hcs_ne
  have hc_on_sb : c ∈ (hT.uniquePath s b).support := by
    obtain ⟨c', hc'B, hc'mem, hc'min⟩ := exists_nearestBranch_on_path hT hb
    have heq : c = c' := nearestBranch_eq_of_isBranchVertex hT hB hs hc'B hc'min
    exact heq ▸ hc'mem
  have hc_side : c ∈ hT.splitSide xm x :=
    mem_splitSide_of_mem_uniquePath hT hx_xm.symm hs_side hb_side hc_on_sb
  have hcs_side : cs ∈ hT.splitSide xm x :=
    mem_splitSide_of_mem_uniquePath hT hx_xm.symm hs_side hc_side
      (mem_uniquePath_symm hT (firstNeighbor_mem_support hT hcs_ne))
  have hsub_csc_xm : hT.splitSide cs c ⊆ hT.splitSide xm x := by
    intro w hw
    have ⟨hw_supp, _⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp hw
    exact mem_splitSide_of_mem_uniquePath hT hx_xm.symm hs_side hc_side hw_supp
  have hxm_br : xm ∈ (hT.uniquePath b r).support :=
    mem_support_of_mem_uniquePath_left hT hx
      (mem_uniquePath_symm hT (firstNeighbor_mem_support hT hxb))
  have hxp_br : xp ∈ (hT.uniquePath b r).support :=
    mem_support_of_mem_uniquePath_right hT hx (firstNeighbor_mem_support hT hxr)
  have hxm_ccs : xm ∈ hT.splitSide c cs := by
    rw [← hT.compl_splitSide hc_cs.symm]
    intro hxm_in
    have ⟨hxm_supp, hxm_ne_c⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp hxm_in
    have hxm_stem : xm ∈ reducibleStemVerts hT hB :=
      (mem_reducibleStemVerts_iff_exists_branch_path hT hB).mpr ⟨b, r, hb, hr, hxm_br⟩
    exact hxm_ne_c ((mem_reducibleStemVerts_iff hT hB).mp hxm_stem s hs hxm_supp)
  have hxp_ccs : xp ∈ hT.splitSide c cs := by
    rw [← hT.compl_splitSide hc_cs.symm]
    intro hxp_in
    have h1 := hsub_csc_xm hxp_in
    have h2 := hsub_xp_xxm (hT.self_mem_splitSide xp x)
    exact Set.disjoint_left.mp (hT.disjoint_splitSide hx_xm) h2 h1
  have ht_ccs : t ∈ hT.splitSide c cs := by
    rw [← hT.compl_splitSide hc_cs.symm]
    intro ht_in
    have ⟨ht_supp, ht_ne_c⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp ht_in
    exact not_isLeaf_of_mem_uniquePath_internal hT ht_supp hst.symm ht_ne_c ht
  have hs_not_br : s ∉ (hT.uniquePath b r).support :=
    notMem_uniquePath_of_isLeaf_of_branches hT hb hr hs
  have ht_not_br : t ∉ (hT.uniquePath b r).support :=
    notMem_uniquePath_of_isLeaf_of_branches hT hb hr ht
  have hs_ne_xm : s ≠ xm := fun h ↦ hs_not_br (h ▸ hxm_br)
  have hs_ne_xp : s ≠ xp := fun h ↦ hs_not_br (h ▸ hxp_br)
  have ht_ne_xm : t ≠ xm := fun h ↦ ht_not_br (h ▸ hxm_br)
  have ht_ne_xp : t ≠ xp := fun h ↦ ht_not_br (h ▸ hxp_br)
  have hx_ne_c : x ≠ c := fun h ↦ hT.notMem_splitSide_of_adj hx_xm.symm (h ▸ hc_side)
  have hx_ne_cs : x ≠ cs := fun h ↦ hT.notMem_splitSide_of_adj hx_xm.symm (h ▸ hcs_side)
  have ht_ne_c : t ≠ c := fun h ↦ hc.not_isLeaf (h ▸ ht)
  have ht_ne_cs : t ≠ cs := fun h ↦
    hT.notMem_splitSide_of_adj hc_cs (h ▸ ht_ccs)
  have hxm_ne_cs : xm ≠ cs := fun h ↦
    hT.notMem_splitSide_of_adj hc_cs (h ▸ hxm_ccs)
  have hxp_ne_c : xp ≠ c := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hx_xm)
      (hsub_xp_xxm (hT.self_mem_splitSide xp x)) (h ▸ hc_side)
  have hxp_ne_cs : xp ≠ cs := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hx_xm)
      (hsub_xp_xxm (hT.self_mem_splitSide xp x)) (h ▸ hcs_side)
  have hD12 : s(x, xm) ≠ s(x, xp) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hxm_ne_xp h1
    · exact hx_xp.ne h1
  have hD13 : s(x, xm) ≠ s(c, cs) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left x xm) with h1 | h1
    · exact hx_ne_c h1
    · exact hx_ne_cs h1
  have hD23 : s(x, xp) ≠ s(c, cs) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left x xp) with h1 | h1
    · exact hx_ne_c h1
    · exact hx_ne_cs h1
  have hA12 : s(s, x) ≠ s(t, x) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact hst h1
    · exact hxt.ne h1
  have hA13 : s(s, x) ≠ s(xm, xp) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right s x) with h1 | h1
    · exact hx_xm.ne h1
    · exact hx_xp.ne h1
  have hA23 : s(t, x) ≠ s(xm, xp) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right t x) with h1 | h1
    · exact hx_xm.ne h1
    · exact hx_xp.ne h1
  let D : Finset (Sym2 V) := {s(x, xm), s(x, xp), s(c, cs)}
  let A : Finset (Sym2 V) := {s(s, x), s(t, x), s(xm, xp)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hx_xm
    · exact hx_xp
    · exact hc_cs
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · intro hadj
      have hmem : s ∈ ({xm, xp} : Finset V) := by
        rw [← hNx, mem_neighborFinset]; exact hadj.symm
      simp [hs_ne_xm, hs_ne_xp] at hmem
    · intro hadj
      have hmem : t ∈ ({xm, xp} : Finset V) := by
        rw [← hNx, mem_neighborFinset]; exact hadj.symm
      simp [ht_ne_xm, ht_ne_xp] at hmem
    · intro hadj
      have := (hT.eq_endpoints_of_adj_of_mem_splitSide hx_xm.symm hadj
        (hT.self_mem_splitSide xm x) (hsub_xp_xxm (hT.self_mem_splitSide xp x))).2
      exact hx_xp.ne' this
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
    · exact hxs.ne'
    · exact hxt.ne'
    · exact hxm_ne_xp
  have hD_card : D.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hD12, hD13]), Finset.card_pair hD23]
  have hA_card : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hA12, hA13]), Finset.card_pair hA23]
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hxs.symm
    · exact hxt.symm
    · exact hG_xmxp
  have hreach_xm : ∀ w : V, w ∈ hT.splitSide xm x → w ∈ hT.splitSide c cs →
      (T.deleteEdges (D : Set (Sym2 V))).Reachable w xm := by
    intro w hw_xm hw_ccs
    refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hw_xm, hT.self_mem_splitSide xm x⟩
      · exact Or.inl ⟨hw_xm, hT.self_mem_splitSide xm x⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hsub_xm_xxp hw_xm, hsub_xm_xxp (hT.self_mem_splitSide xm x)⟩
      · exact Or.inr ⟨hsub_xm_xxp hw_xm, hsub_xm_xxp (hT.self_mem_splitSide xm x)⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hw_ccs, hxm_ccs⟩
      · exact Or.inr ⟨hw_ccs, hxm_ccs⟩
  have hreach_xp : ∀ w : V, w ∈ hT.splitSide xp x →
      (T.deleteEdges (D : Set (Sym2 V))).Reachable w xp := by
    intro w hw_xp
    have hw_ccs : w ∈ hT.splitSide c cs := by
      rw [← hT.compl_splitSide hc_cs.symm]
      intro hw_in
      exact Set.disjoint_left.mp (hT.disjoint_splitSide hx_xm)
        (hsub_xp_xxm hw_xp) (hsub_csc_xm hw_in)
    refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hsub_xp_xxm hw_xp, hsub_xp_xxm (hT.self_mem_splitSide xp x)⟩
      · exact Or.inr ⟨hsub_xp_xxm hw_xp, hsub_xp_xxm (hT.self_mem_splitSide xp x)⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hw_xp, hT.self_mem_splitSide xp x⟩
      · exact Or.inl ⟨hw_xp, hT.self_mem_splitSide xp x⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hw_ccs, hxp_ccs⟩
      · exact Or.inr ⟨hw_ccs, hxp_ccs⟩
  have hT'_conn : T'.Connected := by
    have hdel_le : T.deleteEdges (D : Set (Sym2 V)) ≤ T' := fun u v huv ↦ by
      rw [swapEdges_adj]; exact Or.inl ⟨huv.1, fun hm ↦ huv.2 ⟨hm, huv.1.ne⟩⟩
    refine connected_swapEdges_of_reps (rep := ![x, s, xm, xp]) (fun w ↦ ?_) (fun i j ↦ ?_)
    · by_cases hwx : w = x
      · exact ⟨0, hwx ▸ Reachable.refl _⟩
      · rcases hsplit_union w hwx with hw_xm | hw_xp
        · by_cases hw_csc : w ∈ hT.splitSide cs c
          · refine ⟨1, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
            simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at he
            rcases he with rfl | rfl | rfl
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr ⟨hw_xm, hs_side⟩
              · exact Or.inl ⟨hw_xm, hs_side⟩
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hsub_xm_xxp hw_xm, hsub_xm_xxp hs_side⟩
              · exact Or.inr ⟨hsub_xm_xxp hw_xm, hsub_xm_xxp hs_side⟩
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr ⟨hw_csc, mem_splitSide_firstNeighbor hT hcs_ne⟩
              · exact Or.inl ⟨hw_csc, mem_splitSide_firstNeighbor hT hcs_ne⟩
          · have hw_ccs : w ∈ hT.splitSide c cs := by
              rw [← hT.compl_splitSide hc_cs.symm]; exact hw_csc
            exact ⟨2, hreach_xm w hw_xm hw_ccs⟩
        · exact ⟨3, hreach_xp w hw_xp⟩
    · have h01 : T'.Reachable x s :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A, Sym2.eq_swap], hxs.ne⟩)
      have h23 : T'.Reachable xm xp :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A], hxm_ne_xp⟩)
      have h0t : T'.Reachable x t :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A, Sym2.eq_swap], hxt.ne⟩)
      have h02 : T'.Reachable x xm := by
        rcases hsplit_union t hxt.ne' with ht_xm | ht_xp
        · exact h0t.trans ((hreach_xm t ht_xm ht_ccs).mono hdel_le)
        · exact h0t.trans (((hreach_xp t ht_xp).mono hdel_le).trans h23.symm)
      have h03 : T'.Reachable x xp := h02.trans h23
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01
      · exact h02
      · exact h03
      · exact h01.symm
      · exact Reachable.refl _
      · exact h01.symm.trans h02
      · exact h01.symm.trans h03
      · exact h02.symm
      · exact h02.symm.trans h01
      · exact Reachable.refl _
      · exact h23
      · exact h03.symm
      · exact h03.symm.trans h01
      · exact h23.symm
      · exact Reachable.refl _
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag (by rw [hD_card, hA_card]) hT'_conn
  have hdeg : ∀ v : V, T'.degree v =
      T.degree v -
        ((if v ∈ s(x, xm) then 1 else 0) + (if v ∈ s(x, xp) then 1 else 0) +
          (if v ∈ s(c, cs) then 1 else 0)) +
        ((if v ∈ s(s, x) then 1 else 0) + (if v ∈ s(t, x) then 1 else 0) +
          (if v ∈ s(xm, xp) then 1 else 0)) := by
    intro v
    rw [degree_swapEdges hDT hAT hAdiag v,
      card_filter_triple_mem hD12 hD13 hD23, card_filter_triple_mem hA12 hA13 hA23]
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, hdeg t]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(x, xm) := by simp [Sym2.mem_iff, hxt.ne', ht_ne_xm]
    have h2 : t ∉ s(x, xp) := by simp [Sym2.mem_iff, hxt.ne', ht_ne_xp]
    have h3 : t ∉ s(c, cs) := by simp [Sym2.mem_iff, ht_ne_c, ht_ne_cs]
    have h4 : t ∉ s(s, x) := by simp [Sym2.mem_iff, hst.symm, hxt.ne']
    have h5 : t ∉ s(xm, xp) := by simp [Sym2.mem_iff, ht_ne_xm, ht_ne_xp]
    simp [hdt, h1, h2, h3, h4, h5]
  have hs'_of_ne : cs ≠ s → ¬ T'.IsLeaf s := by
    intro hcs_s
    rw [isLeaf_iff_degree_eq_one, hdeg s]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(x, xm) := by simp [Sym2.mem_iff, hxs.ne', hs_ne_xm]
    have h2 : s ∉ s(x, xp) := by simp [Sym2.mem_iff, hxs.ne', hs_ne_xp]
    have h3 : s ∉ s(c, cs) := by simp [Sym2.mem_iff, hcs_ne.symm, hcs_s.symm]
    have h4 : s ∉ s(t, x) := by simp [Sym2.mem_iff, hst, hxs.ne']
    have h5 : s ∉ s(xm, xp) := by simp [Sym2.mem_iff, hs_ne_xm, hs_ne_xp]
    simp [hds, h1, h2, h3, h4, h5]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = cs := by
    intro v hv
    by_cases hvcs : v = cs
    · exact Or.inr hvcs
    · left
      by_contra hv_notL
      have hdv_ge2 : 2 ≤ T.degree v := by
        have h1 := hT.one_le_degree hcardV v
        have hne1 : T.degree v ≠ 1 := fun h ↦ hv_notL (isLeaf_iff_degree_eq_one.mpr h)
        omega
      rw [isLeaf_iff_degree_eq_one, hdeg v] at hv
      by_cases hvx : v = x
      · subst hvx
        have h3 : v ∉ s(c, cs) := by simp [Sym2.mem_iff, hx_ne_c, hx_ne_cs]
        have h6 : v ∉ s(xm, xp) := by simp [Sym2.mem_iff, hx_xm.ne, hx_xp.ne]
        simp only [Sym2.mem_mk_left, Sym2.mem_mk_right, h3, h6, ↓reduceIte, hdeg_x] at hv
        omega
      · by_cases hvc : v = c
        · subst hvc
          have hdc : 3 ≤ T.degree c := isBranchVertex_iff_three_le_degree.mp hc
          have h2 : c ∉ s(x, xp) := by simp [Sym2.mem_iff, hx_ne_c.symm, hxp_ne_c.symm]
          by_cases hcxm : c = xm
          · have h6 : c ∈ s(xm, xp) := hcxm ▸ Sym2.mem_mk_left xm xp
            simp only [h2, h6, Sym2.mem_mk_left, ↓reduceIte] at hv
            split_ifs at hv <;> omega
          · have h1 : c ∉ s(x, xm) := by simp [Sym2.mem_iff, hx_ne_c.symm, hcxm]
            simp only [h1, h2, Sym2.mem_mk_left, ↓reduceIte] at hv
            split_ifs at hv <;> omega
        · by_cases hvxm : v = xm
          · subst hvxm
            have h2 : xm ∉ s(x, xp) := by simp [Sym2.mem_iff, hx_xm.ne', hxm_ne_xp]
            have h3 : xm ∉ s(c, cs) := by simp [Sym2.mem_iff, hvc, hvcs]
            simp only [h2, h3, Sym2.mem_mk_right, Sym2.mem_mk_left, ↓reduceIte] at hv
            split_ifs at hv <;> omega
          · by_cases hvxp : v = xp
            · subst hvxp
              have h1 : xp ∉ s(x, xm) := by simp [Sym2.mem_iff, hx_xp.ne', hxm_ne_xp.symm]
              have h3 : xp ∉ s(c, cs) := by simp [Sym2.mem_iff, hvc, hvcs]
              simp only [h1, h3, Sym2.mem_mk_right, ↓reduceIte] at hv
              split_ifs at hv <;> omega
            · have h1 : v ∉ s(x, xm) := by simp [Sym2.mem_iff, hvx, hvxm]
              have h2 : v ∉ s(x, xp) := by simp [Sym2.mem_iff, hvx, hvxp]
              have h3 : v ∉ s(c, cs) := by simp [Sym2.mem_iff, hvc, hvcs]
              simp only [h1, h2, h3, ↓reduceIte] at hv
              split_ifs at hv <;> omega
  have hlt := card_leafFinset_lt_of_leaf_branch_cut hst hs ht ht' hs'_of_ne hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

/-- **Claim 4.4 (`claim14`)**: in a $K_{1,4}$-free graph with an optimal spanning tree `T`, every
internal vertex `x` of a branch-to-branch path `P_T[b, r]` with no internal branch vertices has at
most one leaf neighbor in `G`. -/
theorem claim4_unique_leaf_neighbor_of_internal_branch_path [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hG4 : IsStarFree G 4) (hopt : OptimalSpanningTree G T) {b r x s t : V}
    (hb : T.IsBranchVertex b) (hr : T.IsBranchVertex r)
    (hbr : ∀ w ∈ (hT.uniquePath b r).support, T.IsBranchVertex w → w = b ∨ w = r)
    (hx : x ∈ (hT.uniquePath b r).support) (hxb : x ≠ b) (hxr : x ≠ r)
    (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hxs : G.Adj x s) (hxt : G.Adj x t) : s = t := by
  classical
  by_contra hst
  have hopt_copy := hopt
  rw [optimalSpanningTree_def] at hopt_copy
  obtain ⟨_, hTG, _, _⟩ := hopt_copy
  have hB : T.branchVertexSet.Nonempty := ⟨b, hb⟩
  let xm := firstNeighbor hT x b
  let xp := firstNeighbor hT x r
  have hx_xm : T.Adj x xm := firstNeighbor_adj hT hxb
  have hx_xp : T.Adj x xp := firstNeighbor_adj hT hxr
  have hxm_br : xm ∈ (hT.uniquePath b r).support :=
    mem_support_of_mem_uniquePath_left hT hx
      (mem_uniquePath_symm hT (firstNeighbor_mem_support hT hxb))
  have hxp_br : xp ∈ (hT.uniquePath b r).support :=
    mem_support_of_mem_uniquePath_right hT hx (firstNeighbor_mem_support hT hxr)
  have hxm_ne_xp : xm ≠ xp := by
    intro h
    have hb_side : b ∈ hT.splitSide xm x := mem_splitSide_firstNeighbor hT hxb
    have hr_side : r ∈ hT.splitSide xm x := h ▸ mem_splitSide_firstNeighbor hT hxr
    exact hT.notMem_splitSide_of_adj hx_xm.symm
      (mem_splitSide_of_mem_uniquePath hT hx_xm.symm hb_side hr_side hx)
  have hs_not_br : s ∉ (hT.uniquePath b r).support :=
    notMem_uniquePath_of_isLeaf_of_branches hT hb hr hs
  have ht_not_br : t ∉ (hT.uniquePath b r).support :=
    notMem_uniquePath_of_isLeaf_of_branches hT hb hr ht
  have hs_ne_xm : s ≠ xm := fun h ↦ hs_not_br (h ▸ hxm_br)
  have hs_ne_xp : s ≠ xp := fun h ↦ hs_not_br (h ▸ hxp_br)
  have ht_ne_xm : t ≠ xm := fun h ↦ ht_not_br (h ▸ hxm_br)
  have ht_ne_xp : t ≠ xp := fun h ↦ ht_not_br (h ▸ hxp_br)
  have hbr_rev : ∀ w ∈ (hT.uniquePath r b).support, T.IsBranchVertex w → w = r ∨ w = b := by
    intro w hw hwB
    exact (hbr w (mem_uniquePath_symm hT hw) hwB).symm
  have hx_rev : x ∈ (hT.uniquePath r b).support := mem_uniquePath_symm hT hx
  have hG_xmxp : G.Adj xm xp := by
    have h4 := exists_adj_of_isStarFree_four hG4 (hTG hx_xm) (hTG hx_xp) hxs hxt
      hxm_ne_xp hs_ne_xm.symm ht_ne_xm.symm hs_ne_xp.symm ht_ne_xp.symm hst
    rcases h4 with h | h | h | h | h | h
    · exact h
    · exact absurd h.symm
        (claim3_not_adj_pred_on_branch_path hT hopt hb hr hbr hs hx hxb hxs.symm)
    · exact absurd h.symm
        (claim3_not_adj_pred_on_branch_path hT hopt hb hr hbr ht hx hxb hxt.symm)
    · exact absurd h.symm
        (claim3_not_adj_pred_on_branch_path hT hopt hr hb hbr_rev hs hx_rev hxr hxs.symm)
    · exact absurd h.symm
        (claim3_not_adj_pred_on_branch_path hT hopt hr hb hbr_rev ht hx_rev hxr hxt.symm)
    · exact absurd h (claim1_leaves_indep hopt hB
        (Finset.mem_coe.mpr (mem_leafFinset.mpr hs))
        (Finset.mem_coe.mpr (mem_leafFinset.mpr ht)) hst)
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hx_xm
  have hdeg_x : T.degree x = 2 := by
    have hnotB : ¬ T.IsBranchVertex x := fun h ↦ by
      rcases hbr x hx h with rfl | rfl
      · exact hxb rfl
      · exact hxr rfl
    have hlt3 : T.degree x < 3 := by
      by_contra hge; exact hnotB (isBranchVertex_iff_three_le_degree.mpr (by omega))
    have hne1 : T.degree x ≠ 1 := fun h ↦
      not_isLeaf_of_mem_uniquePath_internal hT hx hxb hxr (isLeaf_iff_degree_eq_one.mpr h)
    have hge1 : 1 ≤ T.degree x := hT.one_le_degree hcardV x
    omega
  have hNx : T.neighborFinset x = {xm, xp} := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_neighborFinset]
      rcases hu with rfl | rfl <;> assumption
    · rw [T.card_neighborFinset_eq_degree, hdeg_x, Finset.card_pair hxm_ne_xp]
  have hs_fn : firstNeighbor hT x s ∈ ({xm, xp} : Finset V) := by
    rw [← hNx, mem_neighborFinset]; exact firstNeighbor_adj hT hxs.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs_fn
  rcases hs_fn with h | h
  · exact claim4_aux hT hopt hb hr hbr hx hxb hxr hs ht hst hxs hxt hG_xmxp
      (by simpa [xm, ← h] using mem_splitSide_firstNeighbor hT hxs.ne)
  · exact claim4_aux hT hopt hr hb hbr_rev hx_rev hxr hxb hs ht hst hxs hxt hG_xmxp.symm
      (by simpa [xp, ← h] using mem_splitSide_firstNeighbor hT hxs.ne)

/-- **Claim 4.4 (`claim14`)** (cardinality form): each internal vertex `x` of a branch-to-branch
path `P_T[b, r]` with no internal branch vertices satisfies `|N_G(x) ∩ L(T)| ≤ 1`. -/
theorem claim4_card_leaf_neighbors_le_one [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] (hT : T.IsTree) (hG4 : IsStarFree G 4) (hopt : OptimalSpanningTree G T)
    {b r x : V} (hb : T.IsBranchVertex b) (hr : T.IsBranchVertex r)
    (hbr : ∀ w ∈ (hT.uniquePath b r).support, T.IsBranchVertex w → w = b ∨ w = r)
    (hx : x ∈ (hT.uniquePath b r).support) (hxb : x ≠ b) (hxr : x ≠ r) :
    (G.neighborFinset x ∩ T.leafFinset).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun s hs t ht ↦ ?_
  rw [Finset.mem_inter, mem_neighborFinset, mem_leafFinset] at hs ht
  exact claim4_unique_leaf_neighbor_of_internal_branch_path hT hG4 hopt hb hr hbr hx hxb hxr
    hs.2 ht.2 hs.1 ht.1

end Claim4

end Papers.arxiv_2201_01043

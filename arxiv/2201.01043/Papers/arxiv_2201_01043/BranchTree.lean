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
# Contracted Branch-Vertex Tree, Oblique Bijection, and Hamiltonian Path (`arXiv:2201.01043v1`)

Provides the three structural graph-theoretic ingredients used in Section 2 and Section 4 of
Pham Hoang Ha, *Spanning trees of $K_{1,4}$-free graphs with a bounded number of leaves and branch
vertices* (`arXiv:2201.01043v1`), under standard Lean axioms:

- `branchTree`, `uniquePath_edges_disjoint_of_branchTree_adj`, `isTree_branchTree`, and
  `card_edgeFinset_branchTree`: the contracted branch-vertex tree `H` on `B(T)` whose edges
  correspond to branch-to-branch paths of `T` with no internal branch vertices, edge-disjointness
  of those paths, the proof that `H` is a tree, and the identity `|E(H)| + 1 = |B(T)|`.
- `card_obliqueEdges_eq_degree`: bijection between tree edges having `v` as an oblique neighbor
  and `G.neighborFinset v`.
- `hasHamiltonianPath_of_card_leaf_add_branch_le_three`: any spanning tree `T` of a finite graph
  `G` with `|L(T)| + |B(T)| ≤ 3` is a Hamiltonian path of `G`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01043

open SimpleGraph Finset

variable {V : Type*}

/-! ### 1. Private Helpers -/

section PrivateHelpers

/-- Reversing the endpoints preserves membership in the support of a unique tree path. -/
private theorem mem_uniquePath_symm {T : SimpleGraph V} (hT : T.IsTree) {u v w : V}
    (hw : w ∈ (hT.uniquePath u v).support) : w ∈ (hT.uniquePath v u).support := by
  rw [← hT.uniquePath_reverse u v, Walk.support_reverse]
  exact List.mem_reverse.mpr hw

/-- If `w` lies on `P_T[o, b]` and `w ≠ b`, then `firstNeighbor hT w b` is at distance
`T.dist o w + 1` from `o`. -/
private theorem dist_firstNeighbor_eq_add_one {T : SimpleGraph V} (hT : T.IsTree) {o w b : V}
    (hw : w ∈ (hT.uniquePath o b).support) (hwb : w ≠ b) :
    T.dist o (firstNeighbor hT w b) = T.dist o w + 1 := by
  have hadj : T.Adj w (firstNeighbor hT w b) := firstNeighbor_adj hT hwb
  have hmem : firstNeighbor hT w b ∈ (hT.uniquePath o b).support :=
    mem_support_of_mem_uniquePath_right hT hw (firstNeighbor_mem_support hT hwb)
  have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
  have hdb := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
  have hdc := hT.dist_add_dist_eq_of_mem_uniquePath_support (firstNeighbor_mem_support hT hwb)
  have h12 : T.dist w (firstNeighbor hT w b) = 1 := dist_eq_one_iff_adj.mpr hadj
  change T.dist w (firstNeighbor hT w b) + T.dist (firstNeighbor hT w b) b = T.dist w b at hdc
  omega

/-- If `s(u, v)` lies on `P_T[x, y]`, then `x` and `y` lie on opposite sides of `s(u, v)`. -/
private theorem mem_splitSide_opposite_of_edge_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : T.Adj u v) (he : s(u, v) ∈ (hT.uniquePath x y).edges) :
    (x ∈ hT.splitSide u v ∧ y ∈ hT.splitSide v u) ∨
      (x ∈ hT.splitSide v u ∧ y ∈ hT.splitSide u v) := by
  by_cases hx : x ∈ hT.splitSide u v
  · refine Or.inl ⟨hx, ?_⟩
    rw [← hT.compl_splitSide huv]
    intro hy
    exact edge_notMem_uniquePath_of_same_splitSide hT huv hx hy he
  · have hxv : x ∈ hT.splitSide v u := by rw [← hT.compl_splitSide huv]; exact hx
    refine Or.inr ⟨hxv, ?_⟩
    rw [← hT.compl_splitSide huv.symm]
    intro hyv
    exact edge_notMem_uniquePath_of_same_splitSide hT huv.symm hxv hyv (by rwa [Sym2.eq_swap])

end PrivateHelpers

/-! ### 2. Contracted Branch-Vertex Tree -/

section BranchTree

/-- The contracted branch-vertex graph `H` of a tree `T`: its vertices are the branch vertices
`B(T)`, and two distinct branch vertices `b, r` are adjacent iff `P_T[b, r]` contains no other
branch vertices. -/
def branchTree {T : SimpleGraph V} (hT : T.IsTree) :
    SimpleGraph {b : V // T.IsBranchVertex b} where
  Adj b r := b ≠ r ∧
    ∀ w ∈ (hT.uniquePath b.1 r.1).support, T.IsBranchVertex w → w = b.1 ∨ w = r.1
  symm := ⟨by
    rintro b r ⟨hne, hno⟩
    refine ⟨hne.symm, fun w hw hwB ↦ (hno w ?_ hwB).symm⟩
    rw [← hT.uniquePath_reverse b.1 r.1, Walk.support_reverse] at hw
    exact List.mem_reverse.mp hw⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `branchTree hT`. -/
@[scoped simp] theorem branchTree_adj {T : SimpleGraph V} (hT : T.IsTree)
    {b r : {b : V // T.IsBranchVertex b}} :
    (branchTree hT).Adj b r ↔
      b ≠ r ∧ ∀ w ∈ (hT.uniquePath b.1 r.1).support, T.IsBranchVertex w → w = b.1 ∨ w = r.1 := by
  unfold branchTree; rfl

/-- Auxiliary lemma: if two `branchTree` edges cross the same tree edge `s(u, v)` with `b₁, b₂` on
the `u`-side and `r₁, r₂` on the `v`-side, then `b₁ = b₂`. -/
private theorem eq_of_branchTree_adj_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v)
    {b₁ r₁ b₂ r₂ : {b : V // T.IsBranchVertex b}}
    (h1 : (branchTree hT).Adj b₁ r₁) (h2 : (branchTree hT).Adj b₂ r₂)
    (hb1 : b₁.1 ∈ hT.splitSide u v) (hr1 : r₁.1 ∈ hT.splitSide v u)
    (hb2 : b₂.1 ∈ hT.splitSide u v) (hr2 : r₂.1 ∈ hT.splitSide v u) :
    b₁ = b₂ := by
  classical
  have hu_b1r1 : u ∈ (hT.uniquePath b₁.1 r₁.1).support :=
    Walk.fst_mem_support_of_mem_edges _ (edge_mem_uniquePath_of_splitSide hT huv hb1 hr1)
  have hu_b2r2 : u ∈ (hT.uniquePath b₂.1 r₂.1).support :=
    Walk.fst_mem_support_of_mem_edges _ (edge_mem_uniquePath_of_splitSide hT huv hb2 hr2)
  have hu_vb1 : u ∈ (hT.uniquePath v b₁.1).support :=
    mem_uniquePath_symm hT ((mem_splitSide_iff_mem_uniquePath hT).mp hb1)
  have hu_vb2 : u ∈ (hT.uniquePath v b₂.1).support :=
    mem_uniquePath_symm hT ((mem_splitSide_iff_mem_uniquePath hT).mp hb2)
  have hcomm_ne : ((hT.uniquePath u b₁.1).support.filter
      (· ∈ (hT.uniquePath u b₂.1).support)).toFinset.Nonempty := ⟨u, by simp⟩
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image _ (fun z ↦ T.dist u z) hcomm_ne
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw_mem
  have hw1 : w ∈ (hT.uniquePath u b₁.1).support := hw_mem.1
  have hw2 : w ∈ (hT.uniquePath u b₂.1).support := hw_mem.2
  have hw_b1r1 : w ∈ (hT.uniquePath b₁.1 r₁.1).support :=
    mem_support_of_mem_uniquePath_left hT hu_b1r1 (mem_uniquePath_symm hT hw1)
  have hw_b2r2 : w ∈ (hT.uniquePath b₂.1 r₂.1).support :=
    mem_support_of_mem_uniquePath_left hT hu_b2r2 (mem_uniquePath_symm hT hw2)
  have hw_side : w ∈ hT.splitSide u v :=
    mem_splitSide_of_mem_uniquePath hT huv (hT.self_mem_splitSide u v) hb1 hw1
  by_cases hwb1 : w = b₁.1
  · have hb1_mem : b₁.1 ∈ (hT.uniquePath b₂.1 r₂.1).support := hwb1 ▸ hw_b2r2
    rcases (branchTree_adj hT).mp h2 |>.2 b₁.1 hb1_mem b₁.2 with h | h
    · exact Subtype.ext h
    · exact absurd (h ▸ hr2) (Set.disjoint_left.mp (hT.disjoint_splitSide huv) hb1)
  · by_cases hwb2 : w = b₂.1
    · have hb2_mem : b₂.1 ∈ (hT.uniquePath b₁.1 r₁.1).support := hwb2 ▸ hw_b1r1
      rcases (branchTree_adj hT).mp h1 |>.2 b₂.1 hb2_mem b₂.2 with h | h
      · exact Subtype.ext h.symm
      · exact absurd (h ▸ hr1) (Set.disjoint_left.mp (hT.disjoint_splitSide huv) hb2)
    · exfalso
      have hwv : w ≠ v := fun h ↦ hT.notMem_splitSide_of_adj huv (h ▸ hw_side)
      let z₁ := firstNeighbor hT w b₁.1
      let z₂ := firstNeighbor hT w b₂.1
      let z₃ := firstNeighbor hT w v
      have hz1 : T.Adj w z₁ := firstNeighbor_adj hT hwb1
      have hz2 : T.Adj w z₂ := firstNeighbor_adj hT hwb2
      have hz3 : T.Adj w z₃ := firstNeighbor_adj hT hwv
      have hw_vb1 : w ∈ (hT.uniquePath v b₁.1).support :=
        mem_support_of_mem_uniquePath_right hT hu_vb1 hw1
      have hw_vb2 : w ∈ (hT.uniquePath v b₂.1).support :=
        mem_support_of_mem_uniquePath_right hT hu_vb2 hw2
      have hd_v1 : T.dist v z₁ = T.dist v w + 1 := dist_firstNeighbor_eq_add_one hT hw_vb1 hwb1
      have hd_v2 : T.dist v z₂ = T.dist v w + 1 := dist_firstNeighbor_eq_add_one hT hw_vb2 hwb2
      have hd_v3 : T.dist v z₃ + 1 = T.dist v w := by
        have := hT.vertexLength_treeParent_add_one hwv
        simpa [z₃, firstNeighbor_def, T.vertexLength_def] using this
      have h13 : z₁ ≠ z₃ := by intro h; rw [h] at hd_v1; omega
      have h23 : z₂ ≠ z₃ := by intro h; rw [h] at hd_v2; omega
      have h12 : z₁ ≠ z₂ := by
        intro h
        have hz1_u1 : z₁ ∈ (hT.uniquePath u b₁.1).support :=
          mem_support_of_mem_uniquePath_right hT hw1 (firstNeighbor_mem_support hT hwb1)
        have hz1_u2 : z₁ ∈ (hT.uniquePath u b₂.1).support :=
          h ▸ mem_support_of_mem_uniquePath_right hT hw2 (firstNeighbor_mem_support hT hwb2)
        have hle := hw_max z₁ (by simp [hz1_u1, hz1_u2])
        have hd_u1 : T.dist u z₁ = T.dist u w + 1 := dist_firstNeighbor_eq_add_one hT hw1 hwb1
        omega
      have hwB : T.IsBranchVertex w := ⟨z₁, z₂, z₃, hz1, hz2, hz3, h12, h13, h23⟩
      rcases (branchTree_adj hT).mp h1 |>.2 w hw_b1r1 hwB with h | h
      · exact hwb1 h
      · exact Set.disjoint_left.mp (hT.disjoint_splitSide huv) hw_side (h ▸ hr1)

/-- If `s(b₁, r₁)` and `s(b₂, r₂)` are distinct edges of `branchTree hT`, then the unique tree
paths `P_T[b₁, r₁]` and `P_T[b₂, r₂]` share no edge. -/
theorem uniquePath_edges_disjoint_of_branchTree_adj {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ r₁ b₂ r₂ : {b : V // T.IsBranchVertex b}}
    (h1 : (branchTree hT).Adj b₁ r₁) (h2 : (branchTree hT).Adj b₂ r₂)
    (hne : s(b₁, r₁) ≠ s(b₂, r₂)) {e : Sym2 V}
    (he1 : e ∈ (hT.uniquePath b₁.1 r₁.1).edges) :
    e ∉ (hT.uniquePath b₂.1 r₂.1).edges := by
  intro he2
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := (hT.uniquePath b₁.1 r₁.1).edges_subset_edgeSet he1
    rcases mem_splitSide_opposite_of_edge_mem_uniquePath hT huv he1 with ⟨hb1, hr1⟩ | ⟨hb1, hr1⟩ <;>
    rcases mem_splitSide_opposite_of_edge_mem_uniquePath hT huv he2 with ⟨hb2, hr2⟩ | ⟨hb2, hr2⟩
    · have hb := eq_of_branchTree_adj_mem_splitSide hT huv h1 h2 hb1 hr1 hb2 hr2
      have hr := eq_of_branchTree_adj_mem_splitSide hT huv.symm h1.symm h2.symm hr1 hb1 hr2 hb2
      exact hne (by rw [hb, hr])
    · have hb := eq_of_branchTree_adj_mem_splitSide hT huv h1 h2.symm hb1 hr1 hr2 hb2
      have hr := eq_of_branchTree_adj_mem_splitSide hT huv.symm h1.symm h2 hr1 hb1 hb2 hr2
      exact hne (by rw [hb, hr, Sym2.eq_swap])
    · have hb := eq_of_branchTree_adj_mem_splitSide hT huv h1.symm h2 hr1 hb1 hb2 hr2
      have hr := eq_of_branchTree_adj_mem_splitSide hT huv.symm h1 h2.symm hb1 hr1 hr2 hb2
      exact hne (by rw [hb, hr, Sym2.eq_swap])
    · have hb := eq_of_branchTree_adj_mem_splitSide hT huv.symm h1 h2 hb1 hr1 hb2 hr2
      have hr := eq_of_branchTree_adj_mem_splitSide hT huv h1.symm h2.symm hr1 hb1 hr2 hb2
      exact hne (by rw [hb, hr])

/-- Whenever a tree `T` has at least one branch vertex, its contracted branch-vertex graph
`branchTree hT` is a tree. -/
theorem isTree_branchTree {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) : (branchTree hT).IsTree := by
  refine ⟨?_, ?_⟩
  · have : Nonempty {b : V // T.IsBranchVertex b} := let ⟨b, hb⟩ := hB; ⟨⟨b, hb⟩⟩
    refine Connected.mk fun b r ↦ ?_
    suffices h : ∀ n (x y : {b : V // T.IsBranchVertex b}),
        T.dist x.1 y.1 = n → (branchTree hT).Reachable x y from h (T.dist b.1 r.1) b r rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hdist
      by_cases hxy : x = y
      · subst hxy; exact Reachable.refl _
      · by_cases hall : ∀ w ∈ (hT.uniquePath x.1 y.1).support,
            T.IsBranchVertex w → w = x.1 ∨ w = y.1
        · exact Adj.reachable ((branchTree_adj hT).mpr ⟨hxy, hall⟩)
        · push Not at hall
          obtain ⟨w, hw_supp, hwB, hwx, hwy⟩ := hall
          let c : {b : V // T.IsBranchVertex b} := ⟨w, hwB⟩
          have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_supp
          have hpos1 : 0 < T.dist x.1 w := by
            rw [← T.vertexLength_def]; exact hT.vertexLength_pos_of_ne hwx
          have hpos2 : 0 < T.dist w y.1 := by
            rw [← T.vertexLength_def]; exact hT.vertexLength_pos_of_ne hwy.symm
          have hr1 := ih (T.dist x.1 w) (by omega) x c rfl
          have hr2 := ih (T.dist w y.1) (by omega) c y rfl
          exact hr1.trans hr2
  · intro b₀ p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ b₁ _ h01 q =>
      have hnotmem : s(b₀, b₁) ∉ q.edges := (List.nodup_cons.mp hp.edges_nodup).1
      have hne01 : b₀.1 ≠ b₁.1 := fun h ↦ ((branchTree_adj hT).mp h01).1 (Subtype.ext h)
      let u := b₀.1
      let v := firstNeighbor hT b₀.1 b₁.1
      have huv : T.Adj u v := firstNeighbor_adj hT hne01
      have hb0_side : b₀.1 ∈ hT.splitSide u v := hT.self_mem_splitSide u v
      have hb1_side : b₁.1 ∈ hT.splitSide v u := mem_splitSide_firstNeighbor hT hne01
      have he01 : s(u, v) ∈ (hT.uniquePath b₀.1 b₁.1).edges :=
        edge_mem_uniquePath_of_splitSide hT huv hb0_side hb1_side
      have hsame : ∀ {x y : {b : V // T.IsBranchVertex b}} (r : (branchTree hT).Walk x y),
          s(b₀, b₁) ∉ r.edges → (x.1 ∈ hT.splitSide u v ↔ y.1 ∈ hT.splitSide u v) := by
        intro x y r hr
        induction r with
        | nil => rfl
        | @cons a c d hac r' ih =>
          rw [Walk.edges_cons, List.mem_cons, not_or] at hr
          have hnot_uv : s(u, v) ∉ (hT.uniquePath a.1 c.1).edges :=
            uniquePath_edges_disjoint_of_branchTree_adj hT h01 hac hr.1 he01
          have hstep : a.1 ∈ hT.splitSide u v ↔ c.1 ∈ hT.splitSide u v := by
            constructor
            · intro ha
              by_contra hc
              have hcv : c.1 ∈ hT.splitSide v u := by rw [← hT.compl_splitSide huv]; exact hc
              exact hnot_uv (edge_mem_uniquePath_of_splitSide hT huv ha hcv)
            · intro hc
              by_contra ha
              have hav : a.1 ∈ hT.splitSide v u := by rw [← hT.compl_splitSide huv]; exact ha
              have hed := edge_mem_uniquePath_of_splitSide hT huv.symm hav hc
              rw [Sym2.eq_swap] at hed
              exact hnot_uv hed
          exact hstep.trans (ih hr.2)
      have hb1_uv : b₁.1 ∈ hT.splitSide u v := (hsame q hnotmem).mpr hb0_side
      exact Set.disjoint_left.mp (hT.disjoint_splitSide huv) hb1_uv hb1_side

/-- The number of edges of the contracted branch-vertex tree `branchTree hT` satisfies
`|E(H)| + 1 = |B(T)|`. -/
theorem card_edgeFinset_branchTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hB : T.branchVertexSet.Nonempty)
    [Fintype (branchTree hT).edgeSet] :
    (branchTree hT).edgeFinset.card + 1 = T.branchVertexFinset.card := by
  classical
  have htree := isTree_branchTree hT hB
  have hcard := htree.card_edgeFinset
  have hsub : Fintype.card {b : V // T.IsBranchVertex b} = T.branchVertexFinset.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [mem_branchVertexFinset]
  rw [← hsub]
  convert hcard

end BranchTree

/-! ### 3. Oblique-Neighbor Degree Bijection -/

section ObliqueBijection

/-- For any spanning tree `T` of `G` and any vertex `v`, `G.Adj v x` holds if and only if `v` is
an oblique neighbor of the edge `s(x, firstNeighbor hT x v)`. Consequently, the number of tree
edges having `v` as an oblique neighbor equals `G.degree v`. -/
theorem card_obliqueEdges_eq_degree [Fintype V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype T.edgeSet]
    (hT : T.IsTree) (v : V)
    [DecidablePred fun e : Sym2 V ↦ ∃ he : e ∈ T.edgeSet, IsObliqueNeighbor G T hT e he v] :
    (T.edgeFinset.filter fun e ↦ ∃ he : e ∈ T.edgeSet, IsObliqueNeighbor G T hT e he v).card =
      G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun e he ↦ farEndpoint hT e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1) v) ?_ ?_ ?_
  · intro e he
    obtain ⟨he', hobl⟩ := (Finset.mem_filter.mp he).2
    rw [mem_neighborFinset]
    exact (isObliqueNeighbor_iff G T hT e he' v).mp hobl
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨he₁', hobl₁⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨he₂', _⟩ := (Finset.mem_filter.mp he₂).2
    have hG : G.Adj v (farEndpoint hT e₁ he₁' v) :=
      (isObliqueNeighbor_iff G T hT e₁ he₁' v).mp hobl₁
    have hxv : farEndpoint hT e₁ he₁' v ≠ v := hG.ne'
    have hnear : ∀ (e : Sym2 V) (he : e ∈ T.edgeSet),
        farEndpoint hT e he v = farEndpoint hT e₁ he₁' v →
        nearEndpoint hT e he v = firstNeighbor hT (farEndpoint hT e₁ he₁' v) v := by
      intro e he hfar
      symm
      rw [firstNeighbor_eq_iff hT hxv]
      refine ⟨hfar ▸ (nearEndpoint_adj_farEndpoint hT he v).symm, ?_⟩
      have hside : v ∈ hT.splitSide (nearEndpoint hT e he v) (farEndpoint hT e₁ he₁' v) :=
        hfar ▸ mem_splitSide_nearEndpoint_farEndpoint hT he v
      exact mem_uniquePath_symm hT ((mem_splitSide_iff_mem_uniquePath hT).mp hside)
    have hn1 := hnear e₁ he₁' rfl
    have hn2 := hnear e₂ he₂' heq.symm
    rw [← mk_nearEndpoint_farEndpoint hT he₁' v, ← mk_nearEndpoint_farEndpoint hT he₂' v,
      hn1, hn2, heq]
  · intro x hx
    have hGvx : G.Adj v x := (mem_neighborFinset G v x).mp hx
    have hxv : x ≠ v := hGvx.ne'
    let e := s(firstNeighbor hT x v, x)
    have heT : e ∈ T.edgeSet := (firstNeighbor_adj hT hxv).symm
    have hv_side : v ∈ hT.splitSide (firstNeighbor hT x v) x := mem_splitSide_firstNeighbor hT hxv
    have hfar : farEndpoint hT e heT v = x := farEndpoint_eq_of_mem_splitSide hT heT rfl hv_side
    have hobl : IsObliqueNeighbor G T hT e heT v := by
      rw [isObliqueNeighbor_iff, hfar]; exact hGvx
    refine ⟨e, Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr heT, heT, hobl⟩, ?_⟩
    exact hfar

end ObliqueBijection

/-! ### 4. Hamiltonian Path from `|L(T)| + |B(T)| ≤ 3` -/

section HamiltonianPath

/-- Any spanning tree `T` of a finite graph `G` with `|L(T)| + |B(T)| ≤ 3` has a Hamiltonian
path (hence `G` has a Hamiltonian path). -/
theorem hasHamiltonianPath_of_card_leaf_add_branch_le_three [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (hle : T.leafFinset.card + T.branchVertexFinset.card ≤ 3) :
    G.HasHamiltonianPath := by
  by_cases hnt : Nontrivial V
  · classical
    have hB_empty : T.branchVertexFinset = ∅ := by
      by_contra hne
      have hpos : 1 ≤ T.branchVertexFinset.card :=
        Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hL : T.branchVertexFinset.card + 2 ≤ T.leafFinset.card :=
        hT.card_branchVertexFinset_add_two_le_card_leafFinset
      omega
    have hL_two : T.leafFinset.card = 2 := by
      have hsum := hT.sum_degree_sub_two_eq_card_leafFinset
      rw [hB_empty, Finset.sum_empty, zero_add] at hsum
      exact hsum.symm
    obtain ⟨u, v, huv, hL_eq⟩ := Finset.card_eq_two.mp hL_two
    have huL : T.IsLeaf u := mem_leafFinset.mp (by rw [hL_eq]; simp)
    have hvL : T.IsLeaf v := mem_leafFinset.mp (by rw [hL_eq]; simp)
    let p := hT.uniquePath u v
    have hcover : ∀ w : V, w ∈ p.support := by
      intro w
      by_contra hw_not
      have hne_supp : p.support.toFinset.Nonempty := ⟨u, by simp [p]⟩
      obtain ⟨z, hz_mem, hz_min⟩ :=
        Finset.exists_min_image p.support.toFinset (fun t ↦ T.dist w t) hne_supp
      have hz_supp : z ∈ p.support := List.mem_toFinset.mp hz_mem
      have hzw : z ≠ w := fun h ↦ hw_not (h ▸ hz_supp)
      let y := firstNeighbor hT z w
      have hzy : T.Adj z y := firstNeighbor_adj hT hzw
      have hy_not : y ∉ p.support := by
        intro hy_supp
        have hle_min := hz_min y (List.mem_toFinset.mpr hy_supp)
        have hd := hT.vertexLength_treeParent_add_one hzw
        rw [T.vertexLength_def, T.vertexLength_def, ← firstNeighbor_def] at hd
        change T.dist w y + 1 = T.dist w z at hd
        omega
      by_cases hzu : z = u
      · subst hzu
        have h1 : T.Adj z (firstNeighbor hT z v) := firstNeighbor_adj hT huv
        obtain ⟨a, _, ha_uniq⟩ := huL
        have heq : y = firstNeighbor hT z v := (ha_uniq _ hzy).trans (ha_uniq _ h1).symm
        exact hy_not (heq ▸ firstNeighbor_mem_support hT huv)
      · by_cases hzv : z = v
        · subst hzv
          have h1 : T.Adj z (firstNeighbor hT z u) := firstNeighbor_adj hT huv.symm
          obtain ⟨a, _, ha_uniq⟩ := hvL
          have heq : y = firstNeighbor hT z u := (ha_uniq _ hzy).trans (ha_uniq _ h1).symm
          exact hy_not (heq ▸ mem_uniquePath_symm hT (firstNeighbor_mem_support hT huv.symm))
        · let a₁ := firstNeighbor hT z u
          let a₂ := firstNeighbor hT z v
          have ha1 : T.Adj z a₁ := firstNeighbor_adj hT hzu
          have ha2 : T.Adj z a₂ := firstNeighbor_adj hT hzv
          have ha1_mem : a₁ ∈ p.support :=
            mem_support_of_mem_uniquePath_left hT hz_supp
              (mem_uniquePath_symm hT (firstNeighbor_mem_support hT hzu))
          have ha2_mem : a₂ ∈ p.support :=
            mem_support_of_mem_uniquePath_right hT hz_supp (firstNeighbor_mem_support hT hzv)
          have hne1y : a₁ ≠ y := fun h ↦ hy_not (h ▸ ha1_mem)
          have hne2y : a₂ ≠ y := fun h ↦ hy_not (h ▸ ha2_mem)
          have hne12 : a₁ ≠ a₂ := by
            intro h
            have hd1 : T.dist u a₁ + 1 = T.dist u z := by
              have := hT.vertexLength_treeParent_add_one hzu
              simpa [a₁, firstNeighbor_def, T.vertexLength_def] using this
            have hd2 : T.dist u a₂ = T.dist u z + 1 :=
              dist_firstNeighbor_eq_add_one hT hz_supp hzv
            rw [h] at hd1
            omega
          have hzB : T.IsBranchVertex z := ⟨a₁, a₂, y, ha1, ha2, hzy, hne12, hne1y, hne2y⟩
          have hz_mem_B : z ∈ T.branchVertexFinset := mem_branchVertexFinset.mpr hzB
          rw [hB_empty] at hz_mem_B
          exact Finset.notMem_empty z hz_mem_B
    have hham : p.IsHamiltonian := by
      intro w
      have hnodup : p.support.Nodup := (hT.uniquePath_isPath u v).support_nodup
      simp [List.Nodup.count hnodup, hcover w]
    have hTHam : T.HasHamiltonianPath := (hasHamiltonianPath_def T).mpr ⟨u, v, p, hham⟩
    exact hTHam.mono hTG
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have : Nonempty V := hT.1.nonempty
    have : Unique V := uniqueOfSubsingleton (Classical.arbitrary V)
    exact hasHamiltonianPath_of_unique G

end HamiltonianPath

end Papers.arxiv_2201_01043

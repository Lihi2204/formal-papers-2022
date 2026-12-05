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

public import Papers.arxiv_2201_01043.Claims1to4

/-!
# Pseudoindependence of Leaves (`arXiv:2201.01043v1`)

Formalizes Claim 4.5 (`claim15`) — the pseudoindependence of the leaf set `L(T)` with respect to an
optimal spanning tree `T` of a $K_{1,4}$-free graph `G` having at least one branch vertex — from
Section 4 of Pham Hoang Ha, *Spanning trees of $K_{1,4}$-free graphs with a bounded number of leaves
and branch vertices* (`arXiv:2201.01043v1`), under standard Lean axioms.

## Main result

- `claim5_leaves_pseudoindependent`: Claim 4.5 (`claim15`) — for an optimal spanning tree `T` of a
  $K_{1,4}$-free graph `G` with at least one branch vertex, `L(T)` is pseudoindependent with respect
  to `T`.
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

/-- An internal vertex `w` of a unique tree path `P_T[u, v]` has distinct first neighbors toward
`u` and toward `v`. -/
private theorem firstNeighbor_ne_of_mem_uniquePath_internal {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hw : w ∈ (hT.uniquePath u v).support) (hwu : w ≠ u) (hwv : w ≠ v) :
    firstNeighbor hT w u ≠ firstNeighbor hT w v := by
  intro heq
  have h2 : T.Adj w (firstNeighbor hT w v) := firstNeighbor_adj hT hwv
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

/-- No internal vertex of a unique path in a tree is a leaf. -/
private theorem not_isLeaf_of_mem_uniquePath_internal {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hw : w ∈ (hT.uniquePath u v).support) (hwu : w ≠ u) (hwv : w ≠ v) :
    ¬ T.IsLeaf w := by
  intro hwL
  obtain ⟨z, _, hz_uniq⟩ := hwL
  exact firstNeighbor_ne_of_mem_uniquePath_internal hT hw hwu hwv
    ((hz_uniq _ (firstNeighbor_adj hT hwu)).trans (hz_uniq _ (firstNeighbor_adj hT hwv)).symm)

/-- A leaf `t ≠ s` lies outside `splitSide bs b`, where `b` is the nearest branch vertex of `s`
and `bs = firstNeighbor hT b s`. -/
private theorem notMem_splitSide_firstNeighbor_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {s t : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t) :
    t ∉ hT.splitSide (firstNeighbor hT (nearestBranch hT hB s hs) s)
      (nearestBranch hT hB s hs) := by
  intro ht_in
  have ⟨ht_supp, htb⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp ht_in
  exact not_isLeaf_of_mem_uniquePath_internal hT ht_supp hst.symm htb ht

/-- In a finite graph with at least one edge, `2 ≤ Fintype.card V`. -/
private theorem two_le_card_of_adj [Fintype V] {T : SimpleGraph V} {u v : V} (h : T.Adj u v) :
    2 ≤ Fintype.card V :=
  Fintype.one_lt_card_iff.mpr ⟨u, v, h.ne⟩

/-- In a tree with at least two vertices, every non-leaf has degree at least `2`. -/
private theorem two_le_degree_of_not_isLeaf [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcardV : 2 ≤ Fintype.card V) {v : V} (hv : ¬ T.IsLeaf v) :
    2 ≤ T.degree v := by
  have h1 := hT.one_le_degree hcardV v
  have hne1 : T.degree v ≠ 1 := fun h ↦ hv (isLeaf_iff_degree_eq_one.mpr h)
  omega

/-- Helper for filtering 2-element edge sets by vertex incidence. -/
private theorem card_filter_pair_mem [DecidableEq V] {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (v : V) :
    (({e₁, e₂} : Finset (Sym2 V)).filter (v ∈ ·)).card =
      (if v ∈ e₁ then 1 else 0) + (if v ∈ e₂ then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases h1 : v ∈ e₁
  · by_cases h2 : v ∈ e₂ <;> simp [h1, h2, hne]
  · by_cases h2 : v ∈ e₂ <;> simp [h1, h2]

/-- Bundles the standard edge-membership, non-loop, and subgraph hypotheses for a 2-edge swap. -/
private theorem pair_swap_hyps [DecidableEq V] {G T : SimpleGraph V} (hTG : T ≤ G)
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : V}
    (hT1 : T.Adj a₁ b₁) (hT2 : T.Adj a₂ b₂)
    (hnT1 : ¬ T.Adj c₁ d₁) (hnT2 : ¬ T.Adj c₂ d₂)
    (hne1 : c₁ ≠ d₁) (hne2 : c₂ ≠ d₂)
    (hG1 : G.Adj c₁ d₁) (hG2 : G.Adj c₂ d₂) :
    (∀ e ∈ ({s(a₁, b₁), s(a₂, b₂)} : Finset (Sym2 V)), e ∈ T.edgeSet) ∧
      (∀ e ∈ ({s(c₁, d₁), s(c₂, d₂)} : Finset (Sym2 V)), e ∉ T.edgeSet) ∧
      (∀ e ∈ ({s(c₁, d₁), s(c₂, d₂)} : Finset (Sym2 V)), ¬ e.IsDiag) ∧
      swapEdges T {s(a₁, b₁), s(a₂, b₂)} {s(c₁, d₁), s(c₂, d₂)} ≤ G := by
  refine ⟨?_, ?_, ?_, swapEdges_le hTG fun e he ↦ ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Sym2.mk_isDiag_iff.not.mpr hne1
    · exact Sym2.mk_isDiag_iff.not.mpr hne2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption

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

/-- If `u, v` both lie in `splitSide p q`, then they lie on the same side of `s(a, d)` whenever
`s(p, q) = s(a, d)`. -/
private theorem same_side_of_sym2_eq {T : SimpleGraph V} (hT : T.IsTree) {p q a d u v : V}
    (hEq : s(p, q) = s(a, d)) (hu : u ∈ hT.splitSide p q) (hv : v ∈ hT.splitSide p q) :
    (u ∈ hT.splitSide a d ∧ v ∈ hT.splitSide a d) ∨
    (u ∈ hT.splitSide d a ∧ v ∈ hT.splitSide d a) := by
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hu, hv⟩

/-- If two distinct tree edges `s(a, b)` and `s(c, d)` satisfy `c ∈ splitSide a b` and
`a ∈ splitSide c d`, then `splitSide d c ⊆ splitSide a b`. -/
private theorem splitSide_subset_of_ne_edge {T : SimpleGraph V} (hT : T.IsTree) {a b c d : V}
    (hab : T.Adj a b) (hcd : T.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (hc : c ∈ hT.splitSide a b) (ha : a ∈ hT.splitSide c d) :
    hT.splitSide d c ⊆ hT.splitSide a b :=
  splitSide_subset_of_mem_splitSide hT hab hcd
    (mem_splitSide_of_adj_ne_edge hT hcd hab hne ha)
    (mem_splitSide_of_adj_ne_edge hT hab hcd hne.symm hc)

/-- Deleting two tree edges keeps `u` and `v` reachable if they lie on the same side of each
deleted edge. -/
private theorem reachable_deleteEdges_pair [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {p₁ q₁ p₂ q₂ u v : V}
    (h1 : (u ∈ hT.splitSide p₁ q₁ ∧ v ∈ hT.splitSide p₁ q₁) ∨
      (u ∈ hT.splitSide q₁ p₁ ∧ v ∈ hT.splitSide q₁ p₁))
    (h2 : (u ∈ hT.splitSide p₂ q₂ ∧ v ∈ hT.splitSide p₂ q₂) ∨
      (u ∈ hT.splitSide q₂ p₂ ∧ v ∈ hT.splitSide q₂ p₂)) :
    (T.deleteEdges (({s(p₁, q₁), s(p₂, q₂)} : Finset (Sym2 V)) : Set (Sym2 V))).Reachable u v := by
  refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at he
  rcases he with rfl | rfl
  · rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact same_side_of_sym2_eq hT hEq hu hv
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hu hv
  · rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact same_side_of_sym2_eq hT hEq hu hv
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hu hv

/-- Deleting three tree edges keeps `u` and `v` reachable if they lie on the same side of each
deleted edge. -/
private theorem reachable_deleteEdges_triple [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {p₁ q₁ p₂ q₂ p₃ q₃ u v : V}
    (h1 : (u ∈ hT.splitSide p₁ q₁ ∧ v ∈ hT.splitSide p₁ q₁) ∨
      (u ∈ hT.splitSide q₁ p₁ ∧ v ∈ hT.splitSide q₁ p₁))
    (h2 : (u ∈ hT.splitSide p₂ q₂ ∧ v ∈ hT.splitSide p₂ q₂) ∨
      (u ∈ hT.splitSide q₂ p₂ ∧ v ∈ hT.splitSide q₂ p₂))
    (h3 : (u ∈ hT.splitSide p₃ q₃ ∧ v ∈ hT.splitSide p₃ q₃) ∨
      (u ∈ hT.splitSide q₃ p₃ ∧ v ∈ hT.splitSide q₃ p₃)) :
    (T.deleteEdges
      (({s(p₁, q₁), s(p₂, q₂), s(p₃, q₃)} : Finset (Sym2 V)) : Set (Sym2 V))).Reachable u v := by
  refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl
  · rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact same_side_of_sym2_eq hT hEq hu hv
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hu hv
  · rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact same_side_of_sym2_eq hT hEq hu hv
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hu hv
  · rcases h3 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact same_side_of_sym2_eq hT hEq hu hv
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hu hv

/-- For a 2-edge swap replacing `{s(b, bs), s(p, q)}` with `{e₁, e₂}` where `b` is a branch vertex
and every endpoint of `s(p, q)` is incident to `e₁` or `e₂`, any new leaf of `T'` equals `bs`. -/
private theorem isLeaf_or_eq_of_swap_pair [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcardV : 2 ≤ Fintype.card V) {b bs p q : V} {e₁ e₂ : Sym2 V}
    (hb : T.IsBranchVertex b) (hD_ne : s(b, bs) ≠ s(p, q)) (hA_ne : e₁ ≠ e₂)
    (hDT : ∀ e ∈ ({s(b, bs), s(p, q)} : Finset (Sym2 V)), e ∈ T.edgeSet)
    (hAT : ∀ e ∈ ({e₁, e₂} : Finset (Sym2 V)), e ∉ T.edgeSet)
    (hAdiag : ∀ e ∈ ({e₁, e₂} : Finset (Sym2 V)), ¬ e.IsDiag)
    (hcov : ∀ v : V, v ∈ s(p, q) → v ∈ e₁ ∨ v ∈ e₂) :
    ∀ v : V, (swapEdges T {s(b, bs), s(p, q)} {e₁, e₂}).IsLeaf v → T.IsLeaf v ∨ v = bs := by
  classical
  intro v hv
  by_cases hvbs : v = bs
  · exact Or.inr hvbs
  · left
    by_contra hv_notL
    have hdv_ge2 : 2 ≤ T.degree v := two_le_degree_of_not_isLeaf hT hcardV hv_notL
    rw [isLeaf_iff_degree_eq_one, degree_swapEdges hDT hAT hAdiag v,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne] at hv
    have hpq : (if v ∈ s(p, q) then 1 else 0) ≤
        (if v ∈ e₁ then 1 else 0) + (if v ∈ e₂ then 1 else 0) := by
      by_cases h : v ∈ s(p, q)
      · rcases hcov v h with h1 | h2
        · simp [h, h1]
        · simp [h, h2]
      · simp [h]
    by_cases hvb : v = b
    · subst v
      have hdb : 3 ≤ T.degree b := isBranchVertex_iff_three_le_degree.mp hb
      simp only [Sym2.mem_mk_left, ↓reduceIte] at hv
      omega
    · have h1 : v ∉ s(b, bs) := by simp [Sym2.mem_iff, hvb, hvbs]
      simp only [h1, ↓reduceIte] at hv
      omega

/-- Reachability along an added edge in `swapEdges T D A`. -/
private theorem reachable_swapEdges_of_mem {T : SimpleGraph V} {D A : Finset (Sym2 V)}
    {u v : V} (hmem : s(u, v) ∈ A) (hne : u ≠ v) :
    (swapEdges T D A).Reachable u v :=
  Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨hmem, hne⟩)

/-- `T.deleteEdges D` is a subgraph of `swapEdges T D A`. -/
private theorem deleteEdges_le_swapEdges {T : SimpleGraph V} {D A : Finset (Sym2 V)} :
    T.deleteEdges (D : Set (Sym2 V)) ≤ swapEdges T D A := fun _ _ huv ↦ by
  rw [swapEdges_adj]; exact Or.inl ⟨huv.1, fun hm ↦ huv.2 ⟨hm, huv.1.ne⟩⟩

/-- Basic incidence and `splitSide` properties of the nearest-branch edge `s(b, b_s)` for a leaf
`s` relative to a distinct leaf `t`. -/
private theorem nearestBranch_cut_props {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {s t : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t)
    (hst : s ≠ t) (b bs : V) (hb_eq : b = nearestBranch hT hB s hs)
    (hbs_eq : bs = firstNeighbor hT b s) :
    T.IsBranchVertex b ∧ b ≠ s ∧ T.Adj b bs ∧
      s ∈ hT.splitSide bs b ∧ t ∉ hT.splitSide bs b ∧ t ∈ hT.splitSide b bs ∧
      t ≠ b ∧ t ≠ bs := by
  subst hb_eq hbs_eq
  have hb : T.IsBranchVertex (nearestBranch hT hB s hs) := nearestBranch_isBranchVertex hT hB hs
  have hbs_ne : nearestBranch hT hB s hs ≠ s := fun h ↦ hb.not_isLeaf (by rwa [h])
  have hb_bs : T.Adj (nearestBranch hT hB s hs) (firstNeighbor hT (nearestBranch hT hB s hs) s) :=
    firstNeighbor_adj hT hbs_ne
  have hs_bsb : s ∈ hT.splitSide (firstNeighbor hT (nearestBranch hT hB s hs) s)
      (nearestBranch hT hB s hs) := mem_splitSide_firstNeighbor hT hbs_ne
  have ht_not_bsb : t ∉ hT.splitSide (firstNeighbor hT (nearestBranch hT hB s hs) s)
      (nearestBranch hT hB s hs) := notMem_splitSide_firstNeighbor_of_isLeaf hT hB hs ht hst
  have ht_bbs : t ∈ hT.splitSide (nearestBranch hT hB s hs)
      (firstNeighbor hT (nearestBranch hT hB s hs) s) := by
    rw [← hT.compl_splitSide hb_bs.symm]; exact ht_not_bsb
  have htb : t ≠ nearestBranch hT hB s hs := fun h ↦ hb.not_isLeaf (by rwa [← h])
  have htbs : t ≠ firstNeighbor hT (nearestBranch hT hB s hs) s :=
    fun h ↦ ht_not_bsb (h ▸ hT.self_mem_splitSide _ _)
  exact ⟨hb, hbs_ne, hb_bs, hs_bsb, ht_not_bsb, ht_bbs, htb, htbs⟩

end PrivateHelpers

/-! ### 2. Swap Contradictions for Claim 4.5 -/

section SwapContradictions

/-- Case 1 swap contradiction: when `s ∈ splitSide a d`, `t ∈ splitSide d a`, `G.Adj s d`, and
`G.Adj t a`, swapping `{s(b, bs), s(a, d)}` with `{s(s, d), s(t, a)}` strictly reduces `|L(T)|`,
contradicting `(C1)`. -/
private theorem claim5_case1_contradiction [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) (hB : T.branchVertexSet.Nonempty)
    {s t a d : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t)
    (had : T.Adj a d) (hs_ad : s ∈ hT.splitSide a d) (ht_da : t ∈ hT.splitSide d a)
    (hsa : s ≠ a) (htd : t ≠ d) (hG_sd : G.Adj s d) (hG_ta : G.Adj t a) : False := by
  classical
  have hopt_copy := hopt
  rw [optimalSpanningTree_def] at hopt_copy
  obtain ⟨_, hTG, hC1, _⟩ := hopt_copy
  let b := nearestBranch hT hB s hs
  let bs := firstNeighbor hT b s
  obtain ⟨hb, hbs_ne, hb_bs, hs_bsb, ht_not_bsb, ht_bbs, htb, htbs⟩ :=
    nearestBranch_cut_props hT hB hs ht hst b bs rfl rfl
  have hsb : s ≠ b := hbs_ne.symm
  have hsd : s ≠ d := hG_sd.ne
  have hta : t ≠ a := hG_ta.ne
  have hD_ne : s(b, bs) ≠ s(a, d) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.disjoint_left.mp (hT.disjoint_splitSide hb_bs) hs_ad hs_bsb
    · exact claim2_not_adj_neighbor_of_branch hT hopt hb hb_bs ht
        ((mem_splitSide_iff_mem_uniquePath hT).mp ht_bbs) hG_ta
  have hA_ne : s(s, d) ≠ s(t, a) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hst h1
    · exact hsa h1
  have hnot_Tsd : ¬ T.Adj s d := fun hTsd ↦
    hsa (hT.eq_endpoints_of_adj_of_mem_splitSide had hTsd hs_ad (hT.self_mem_splitSide d a)).1
  have hnot_Tta : ¬ T.Adj t a := fun hTta ↦
    htd (hT.eq_endpoints_of_adj_of_mem_splitSide had.symm hTta ht_da (hT.self_mem_splitSide a d)).1
  let D : Finset (Sym2 V) := {s(b, bs), s(a, d)}
  let A : Finset (Sym2 V) := {s(s, d), s(t, a)}
  let T' := swapEdges T D A
  obtain ⟨hDT, hAT, hAdiag, hT'_le⟩ :=
    pair_swap_hyps hTG hb_bs had hnot_Tsd hnot_Tta hsd hta hG_sd hG_ta
  have hT'_conn : T'.Connected := by
    by_cases hb_da : b ∈ hT.splitSide d a
    · have ha_bsb : a ∈ hT.splitSide bs b := by
        by_contra ha_not
        have ha_bbs : a ∈ hT.splitSide b bs := by rw [← hT.compl_splitSide hb_bs.symm]; exact ha_not
        have hsub : hT.splitSide a d ⊆ hT.splitSide b bs :=
          splitSide_subset_of_ne_edge hT hb_bs had.symm
            (fun h ↦ hD_ne (h.trans Sym2.eq_swap))
            (mem_splitSide_of_adj_ne_edge hT hb_bs had hD_ne.symm ha_bbs) hb_da
        exact Set.disjoint_left.mp (hT.disjoint_splitSide hb_bs) (hsub hs_ad) hs_bsb
      have hne_swap : s(bs, b) ≠ s(d, a) := fun h ↦
        hD_ne ((Sym2.eq_swap.trans h).trans Sym2.eq_swap)
      have hbs_da : bs ∈ hT.splitSide d a :=
        mem_splitSide_of_adj_ne_edge hT had.symm hb_bs
          (fun h ↦ hD_ne (h.trans Sym2.eq_swap)) hb_da
      have hd_bsb : d ∈ hT.splitSide bs b :=
        mem_splitSide_of_adj_ne_edge hT hb_bs.symm had
          (fun h ↦ hD_ne (Sym2.eq_swap.trans h.symm)) ha_bsb
      have hsub1 : hT.splitSide a d ⊆ hT.splitSide bs b :=
        splitSide_subset_of_ne_edge hT hb_bs.symm had.symm hne_swap hd_bsb hbs_da
      have hsub2 : hT.splitSide b bs ⊆ hT.splitSide d a :=
        splitSide_subset_of_ne_edge hT had.symm hb_bs.symm hne_swap.symm hbs_da hd_bsb
      refine connected_swapEdges_of_reps (rep := ![s, d, b]) (fun w ↦ ?_) (fun i j ↦ ?_)
      · by_cases hw_ad : w ∈ hT.splitSide a d
        · exact ⟨0, reachable_deleteEdges_pair hT (Or.inr ⟨hsub1 hw_ad, hs_bsb⟩)
            (Or.inl ⟨hw_ad, hs_ad⟩)⟩
        · have hw_da : w ∈ hT.splitSide d a := by rw [← hT.compl_splitSide had]; exact hw_ad
          by_cases hw_bbs : w ∈ hT.splitSide b bs
          · exact ⟨2, reachable_deleteEdges_pair hT (Or.inl ⟨hw_bbs, hT.self_mem_splitSide b bs⟩)
              (Or.inr ⟨hw_da, hb_da⟩)⟩
          · have hw_bsb : w ∈ hT.splitSide bs b := by
              rw [← hT.compl_splitSide hb_bs]; exact hw_bbs
            exact ⟨1, reachable_deleteEdges_pair hT (Or.inr ⟨hw_bsb, hd_bsb⟩)
              (Or.inr ⟨hw_da, hT.self_mem_splitSide d a⟩)⟩
      · have h01 : T'.Reachable s d := reachable_swapEdges_of_mem (by simp [A]) hsd
        have hbt : T'.Reachable b t :=
          (reachable_deleteEdges_pair hT (Or.inl ⟨hT.self_mem_splitSide b bs, ht_bbs⟩)
            (Or.inr ⟨hb_da, ht_da⟩)).mono deleteEdges_le_swapEdges
        have hta' : T'.Reachable t a := reachable_swapEdges_of_mem (by simp [A]) hta
        have has : T'.Reachable a s :=
          (reachable_deleteEdges_pair hT (Or.inr ⟨ha_bsb, hs_bsb⟩)
            (Or.inl ⟨hT.self_mem_splitSide a d, hs_ad⟩)).mono deleteEdges_le_swapEdges
        have h20 : T'.Reachable b s := hbt.trans (hta'.trans has)
        fin_cases i <;> fin_cases j
        · exact Reachable.refl _
        · exact h01
        · exact h20.symm
        · exact h01.symm
        · exact Reachable.refl _
        · exact h01.symm.trans h20.symm
        · exact h20
        · exact h20.trans h01
        · exact Reachable.refl _
    · have hb_ad : b ∈ hT.splitSide a d := by rw [← hT.compl_splitSide had.symm]; exact hb_da
      have ha_bbs : a ∈ hT.splitSide b bs := by
        by_contra ha_not
        have ha_bsb : a ∈ hT.splitSide bs b := by rw [← hT.compl_splitSide hb_bs]; exact ha_not
        have hsub : hT.splitSide d a ⊆ hT.splitSide bs b :=
          splitSide_subset_of_ne_edge hT hb_bs.symm had
            (fun h ↦ hD_ne (Sym2.eq_swap.trans h)) ha_bsb
            (mem_splitSide_of_adj_ne_edge hT had hb_bs hD_ne hb_ad)
        exact ht_not_bsb (hsub ht_da)
      have hsub1 : hT.splitSide bs b ⊆ hT.splitSide a d :=
        splitSide_subset_of_ne_edge hT had hb_bs hD_ne.symm hb_ad ha_bbs
      have hsub2 : hT.splitSide d a ⊆ hT.splitSide b bs :=
        splitSide_subset_of_ne_edge hT hb_bs had hD_ne ha_bbs hb_ad
      have hd_bbs : d ∈ hT.splitSide b bs := hsub2 (hT.self_mem_splitSide d a)
      refine connected_swapEdges_of_reps (rep := ![s, a, d]) (fun w ↦ ?_) (fun i j ↦ ?_)
      · by_cases hw_bsb : w ∈ hT.splitSide bs b
        · exact ⟨0, reachable_deleteEdges_pair hT (Or.inr ⟨hw_bsb, hs_bsb⟩)
            (Or.inl ⟨hsub1 hw_bsb, hs_ad⟩)⟩
        · have hw_bbs : w ∈ hT.splitSide b bs := by
            rw [← hT.compl_splitSide hb_bs.symm]; exact hw_bsb
          by_cases hw_ad : w ∈ hT.splitSide a d
          · exact ⟨1, reachable_deleteEdges_pair hT (Or.inl ⟨hw_bbs, ha_bbs⟩)
              (Or.inl ⟨hw_ad, hT.self_mem_splitSide a d⟩)⟩
          · have hw_da : w ∈ hT.splitSide d a := by rw [← hT.compl_splitSide had]; exact hw_ad
            exact ⟨2, reachable_deleteEdges_pair hT (Or.inl ⟨hw_bbs, hd_bbs⟩)
              (Or.inr ⟨hw_da, hT.self_mem_splitSide d a⟩)⟩
      · have h02 : T'.Reachable s d := reachable_swapEdges_of_mem (by simp [A]) hsd
        have hdt : T'.Reachable d t :=
          (reachable_deleteEdges_pair hT (Or.inl ⟨hd_bbs, ht_bbs⟩)
            (Or.inr ⟨hT.self_mem_splitSide d a, ht_da⟩)).mono deleteEdges_le_swapEdges
        have h21 : T'.Reachable d a := hdt.trans (reachable_swapEdges_of_mem (by simp [A]) hta)
        fin_cases i <;> fin_cases j
        · exact Reachable.refl _
        · exact h02.trans h21
        · exact h02
        · exact h21.symm.trans h02.symm
        · exact Reachable.refl _
        · exact h21.symm
        · exact h02.symm
        · exact h21
        · exact Reachable.refl _
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag
      (by rw [Finset.card_pair hD_ne, Finset.card_pair hA_ne]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj had
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, degree_swapEdges hDT hAT hAdiag t,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(b, bs) := by simp [Sym2.mem_iff, htb, htbs]
    have h2 : t ∉ s(a, d) := by simp [Sym2.mem_iff, hta, htd]
    have h3 : t ∉ s(s, d) := by simp [Sym2.mem_iff, hst.symm, htd]
    simp [hdt, h1, h2, h3]
  have hs'_of_ne : bs ≠ s → ¬ T'.IsLeaf s := by
    intro hbs_s
    rw [isLeaf_iff_degree_eq_one, degree_swapEdges hDT hAT hAdiag s,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(b, bs) := by simp [Sym2.mem_iff, hsb, hbs_s.symm]
    have h2 : s ∉ s(a, d) := by simp [Sym2.mem_iff, hsa, hsd]
    have h3 : s ∉ s(t, a) := by simp [Sym2.mem_iff, hst, hsa]
    simp [hds, h1, h2, h3]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = bs :=
    isLeaf_or_eq_of_swap_pair hT hcardV hb hD_ne hA_ne hDT hAT hAdiag fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with hv | hv
      · exact Or.inr (hv ▸ Sym2.mem_mk_right t a)
      · exact Or.inl (hv ▸ Sym2.mem_mk_right s d)
  have hlt := card_leafFinset_lt_of_leaf_branch_cut hst hs ht ht' hs'_of_ne hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

/-- Case 2a swap contradiction: when `s, t ∈ splitSide z x`, `z ∈ splitSide b bs`,
`b ∈ splitSide z x`, `b ≠ z`, `G.Adj s z`, and `G.Adj t x`, swapping `{s(b, bs), s(z, x)}` with
`{s(s, z), s(t, x)}` strictly reduces `|L(T)|`, contradicting `(C1)`. -/
private theorem claim5_case2a_contradiction [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) (hB : T.branchVertexSet.Nonempty)
    {s t z x : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t)
    (hzx : T.Adj z x) (hs_zx : s ∈ hT.splitSide z x) (ht_zx : t ∈ hT.splitSide z x)
    (hz_ne_s : z ≠ s) (hz_ne_t : z ≠ t)
    (hz_bbs : z ∈ hT.splitSide (nearestBranch hT hB s hs)
      (firstNeighbor hT (nearestBranch hT hB s hs) s))
    (hb_zx : nearestBranch hT hB s hs ∈ hT.splitSide z x)
    (hb_ne_z : nearestBranch hT hB s hs ≠ z)
    (hG_sz : G.Adj s z) (hG_tx : G.Adj t x) : False := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  let b := nearestBranch hT hB s hs
  let bs := firstNeighbor hT b s
  obtain ⟨hb, hbs_ne, hb_bs, hs_bsb, _, ht_bbs, htb, htbs⟩ :=
    nearestBranch_cut_props hT hB hs ht hst b bs rfl rfl
  have hbx_ne : b ≠ x := fun h ↦ hT.notMem_splitSide_of_adj hzx (h ▸ hb_zx)
  have hsx_ne : s ≠ x := fun h ↦ hT.notMem_splitSide_of_adj hzx (h ▸ hs_zx)
  have htx_ne : t ≠ x := hG_tx.ne
  have hD_ne : s(b, bs) ≠ s(z, x) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b bs) with h1 | h1
    · exact hb_ne_z h1
    · exact hbx_ne h1
  have hA_ne : s(s, z) ≠ s(t, x) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left s z) with h1 | h1
    · exact hst h1
    · exact hsx_ne h1
  have hsub_xz_bbs : hT.splitSide x z ⊆ hT.splitSide b bs :=
    splitSide_subset_of_ne_edge hT hb_bs hzx hD_ne hz_bbs hb_zx
  have hsub_bsb_zx : hT.splitSide bs b ⊆ hT.splitSide z x :=
    splitSide_subset_of_ne_edge hT hzx hb_bs hD_ne.symm hb_zx hz_bbs
  have hx_bbs : x ∈ hT.splitSide b bs := hsub_xz_bbs (hT.self_mem_splitSide x z)
  have hnot_Tsz : ¬ T.Adj s z := fun hTsz ↦
    hb_ne_z (hT.eq_endpoints_of_adj_of_mem_splitSide hb_bs.symm hTsz hs_bsb hz_bbs).2.symm
  have hnot_Ttx : ¬ T.Adj t x := fun hTtx ↦
    hz_ne_t (hT.eq_endpoints_of_adj_of_mem_splitSide hzx hTtx ht_zx
      (hT.self_mem_splitSide x z)).1.symm
  let D : Finset (Sym2 V) := {s(b, bs), s(z, x)}
  let A : Finset (Sym2 V) := {s(s, z), s(t, x)}
  let T' := swapEdges T D A
  obtain ⟨hDT, hAT, hAdiag, hT'_le⟩ :=
    pair_swap_hyps hTG hb_bs hzx hnot_Tsz hnot_Ttx hz_ne_s.symm htx_ne hG_sz hG_tx
  have hT'_conn : T'.Connected := by
    refine connected_swapEdges_of_reps (rep := ![s, z, x]) (fun w ↦ ?_) (fun i j ↦ ?_)
    · by_cases hw_bsb : w ∈ hT.splitSide bs b
      · exact ⟨0, reachable_deleteEdges_pair hT (Or.inr ⟨hw_bsb, hs_bsb⟩)
          (Or.inl ⟨hsub_bsb_zx hw_bsb, hs_zx⟩)⟩
      · have hw_bbs : w ∈ hT.splitSide b bs := by
          rw [← hT.compl_splitSide hb_bs.symm]; exact hw_bsb
        by_cases hw_zx : w ∈ hT.splitSide z x
        · exact ⟨1, reachable_deleteEdges_pair hT (Or.inl ⟨hw_bbs, hz_bbs⟩)
            (Or.inl ⟨hw_zx, hT.self_mem_splitSide z x⟩)⟩
        · have hw_xz : w ∈ hT.splitSide x z := by rw [← hT.compl_splitSide hzx]; exact hw_zx
          exact ⟨2, reachable_deleteEdges_pair hT (Or.inl ⟨hw_bbs, hx_bbs⟩)
            (Or.inr ⟨hw_xz, hT.self_mem_splitSide x z⟩)⟩
    · have h01 : T'.Reachable s z := reachable_swapEdges_of_mem (by simp [A]) hz_ne_s.symm
      have hzt : T'.Reachable z t :=
        (reachable_deleteEdges_pair hT (Or.inl ⟨hz_bbs, ht_bbs⟩)
          (Or.inl ⟨hT.self_mem_splitSide z x, ht_zx⟩)).mono deleteEdges_le_swapEdges
      have h12 : T'.Reachable z x := hzt.trans (reachable_swapEdges_of_mem (by simp [A]) htx_ne)
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01
      · exact h01.trans h12
      · exact h01.symm
      · exact Reachable.refl _
      · exact h12
      · exact h12.symm.trans h01.symm
      · exact h12.symm
      · exact Reachable.refl _
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag
      (by rw [Finset.card_pair hD_ne, Finset.card_pair hA_ne]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hzx
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, degree_swapEdges hDT hAT hAdiag t,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(b, bs) := by simp [Sym2.mem_iff, htb, htbs]
    have h2 : t ∉ s(z, x) := by simp [Sym2.mem_iff, hz_ne_t.symm, htx_ne]
    have h3 : t ∉ s(s, z) := by simp [Sym2.mem_iff, hst.symm, hz_ne_t.symm]
    simp [hdt, h1, h2, h3]
  have hs'_of_ne : bs ≠ s → ¬ T'.IsLeaf s := by
    intro hbs_s
    rw [isLeaf_iff_degree_eq_one, degree_swapEdges hDT hAT hAdiag s,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(b, bs) := by simp [Sym2.mem_iff, hbs_ne.symm, hbs_s.symm]
    have h2 : s ∉ s(z, x) := by simp [Sym2.mem_iff, hz_ne_s.symm, hsx_ne]
    have h3 : s ∉ s(t, x) := by simp [Sym2.mem_iff, hst, hsx_ne]
    simp [hds, h1, h2, h3]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = bs :=
    isLeaf_or_eq_of_swap_pair hT hcardV hb hD_ne hA_ne hDT hAT hAdiag fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with hv | hv
      · exact Or.inl (hv ▸ Sym2.mem_mk_right s z)
      · exact Or.inr (hv ▸ Sym2.mem_mk_right t x)
  have hlt := card_leafFinset_lt_of_leaf_branch_cut hst hs ht ht' hs'_of_ne hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

/-- Case 2b swap contradiction: when `s, t ∈ splitSide z x`, `T.Adj x y` (`y ≠ z`),
`z ∈ splitSide u ut`, `u ∈ splitSide z x`, `u ≠ z`, `G.Adj s y`, and `G.Adj t x`, swapping
`{s(u, ut), s(x, y)}` with `{s(s, y), s(t, x)}` strictly reduces `|L(T)|`, contradicting `(C1)`. -/
private theorem claim5_case2b_contradiction [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) (hB : T.branchVertexSet.Nonempty)
    {s t z x y : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t)
    (hzx : T.Adj z x) (hxy : T.Adj x y) (hyz : y ≠ z)
    (hs_zx : s ∈ hT.splitSide z x) (ht_zx : t ∈ hT.splitSide z x)
    (hz_ne_t : z ≠ t)
    (hz_uut : z ∈ hT.splitSide (nearestBranch hT hB t ht)
      (firstNeighbor hT (nearestBranch hT hB t ht) t))
    (hu_zx : nearestBranch hT hB t ht ∈ hT.splitSide z x)
    (hu_ne_z : nearestBranch hT hB t ht ≠ z)
    (hG_sy : G.Adj s y) (hG_tx : G.Adj t x) : False := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  let u := nearestBranch hT hB t ht
  have hu : T.IsBranchVertex u := nearestBranch_isBranchVertex hT hB ht
  have hut_ne : u ≠ t := fun h ↦ hu.not_isLeaf (h ▸ ht)
  let ut := firstNeighbor hT u t
  change u ∈ hT.splitSide z x at hu_zx
  change u ≠ z at hu_ne_z
  have hu_ut : T.Adj u ut := firstNeighbor_adj hT hut_ne
  have ht_utu : t ∈ hT.splitSide ut u := mem_splitSide_firstNeighbor hT hut_ne
  have hs_not_utu : s ∉ hT.splitSide ut u :=
    notMem_splitSide_firstNeighbor_of_isLeaf hT hB ht hs hst.symm
  have hs_uut : s ∈ hT.splitSide u ut := by rw [← hT.compl_splitSide hu_ut.symm]; exact hs_not_utu
  have hy_xz : y ∈ hT.splitSide x z := hT.mem_splitSide_of_adj_ne hzx.symm hxy hyz
  have hz_xy : z ∈ hT.splitSide x y := hT.mem_splitSide_of_adj_ne hxy hzx.symm hyz.symm
  have hsub_zx_xy : hT.splitSide z x ⊆ hT.splitSide x y :=
    splitSide_subset_of_mem_splitSide hT hxy hzx.symm hy_xz hz_xy
  have hux_ne : u ≠ x := fun h ↦ hT.notMem_splitSide_of_adj hzx (h ▸ hu_zx)
  have huy_ne : u ≠ y := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hzx) hu_zx (h ▸ hy_xz)
  have hne_uut_zx : s(u, ut) ≠ s(z, x) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u ut) with h1 | h1
    · exact hu_ne_z h1
    · exact hux_ne h1
  have hsub_xz_uut : hT.splitSide x z ⊆ hT.splitSide u ut :=
    splitSide_subset_of_ne_edge hT hu_ut hzx hne_uut_zx hz_uut hu_zx
  have hsub_utu_zx : hT.splitSide ut u ⊆ hT.splitSide z x :=
    splitSide_subset_of_ne_edge hT hzx hu_ut hne_uut_zx.symm hu_zx hz_uut
  have hsub_utu_xy : hT.splitSide ut u ⊆ hT.splitSide x y := hsub_utu_zx.trans hsub_zx_xy
  have hx_uut : x ∈ hT.splitSide u ut := hsub_xz_uut (hT.self_mem_splitSide x z)
  have hy_uut : y ∈ hT.splitSide u ut := hsub_xz_uut hy_xz
  have hs_xy : s ∈ hT.splitSide x y := hsub_zx_xy hs_zx
  have ht_xy : t ∈ hT.splitSide x y := hsub_zx_xy ht_zx
  have hsx_ne : s ≠ x := fun h ↦ hT.notMem_splitSide_of_adj hzx (h ▸ hs_zx)
  have hsy_ne : s ≠ y := hG_sy.ne
  have htx_ne : t ≠ x := hG_tx.ne
  have hty_ne : t ≠ y := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hzx) ht_zx (h ▸ hy_xz)
  have hsu : s ≠ u := fun h ↦ hu.not_isLeaf (h ▸ hs)
  have hsut : s ≠ ut := fun h ↦ hs_not_utu (h ▸ hT.self_mem_splitSide ut u)
  have hD_ne : s(u, ut) ≠ s(x, y) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u ut) with h1 | h1
    · exact hux_ne h1
    · exact huy_ne h1
  have hA_ne : s(s, y) ≠ s(t, x) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left s y) with h1 | h1
    · exact hst h1
    · exact hsx_ne h1
  have hnot_Tsy : ¬ T.Adj s y := fun hTsy ↦
    hsx_ne (hT.eq_endpoints_of_adj_of_mem_splitSide hxy hTsy hs_xy (hT.self_mem_splitSide y x)).1
  have hnot_Ttx : ¬ T.Adj t x := fun hTtx ↦
    hz_ne_t (hT.eq_endpoints_of_adj_of_mem_splitSide hzx hTtx ht_zx
      (hT.self_mem_splitSide x z)).1.symm
  let D : Finset (Sym2 V) := {s(u, ut), s(x, y)}
  let A : Finset (Sym2 V) := {s(s, y), s(t, x)}
  let T' := swapEdges T D A
  obtain ⟨hDT, hAT, hAdiag, hT'_le⟩ :=
    pair_swap_hyps hTG hu_ut hxy hnot_Tsy hnot_Ttx hsy_ne htx_ne hG_sy hG_tx
  have hT'_conn : T'.Connected := by
    refine connected_swapEdges_of_reps (rep := ![t, x, y]) (fun w ↦ ?_) (fun i j ↦ ?_)
    · by_cases hw_utu : w ∈ hT.splitSide ut u
      · exact ⟨0, reachable_deleteEdges_pair hT (Or.inr ⟨hw_utu, ht_utu⟩)
          (Or.inl ⟨hsub_utu_xy hw_utu, ht_xy⟩)⟩
      · have hw_uut : w ∈ hT.splitSide u ut := by
          rw [← hT.compl_splitSide hu_ut.symm]; exact hw_utu
        by_cases hw_xy : w ∈ hT.splitSide x y
        · exact ⟨1, reachable_deleteEdges_pair hT (Or.inl ⟨hw_uut, hx_uut⟩)
            (Or.inl ⟨hw_xy, hT.self_mem_splitSide x y⟩)⟩
        · have hw_yx : w ∈ hT.splitSide y x := by rw [← hT.compl_splitSide hxy]; exact hw_xy
          exact ⟨2, reachable_deleteEdges_pair hT (Or.inl ⟨hw_uut, hy_uut⟩)
            (Or.inr ⟨hw_yx, hT.self_mem_splitSide y x⟩)⟩
    · have h01 : T'.Reachable t x := reachable_swapEdges_of_mem (by simp [A]) htx_ne
      have hxs : T'.Reachable x s :=
        (reachable_deleteEdges_pair hT (Or.inl ⟨hx_uut, hs_uut⟩)
          (Or.inl ⟨hT.self_mem_splitSide x y, hs_xy⟩)).mono deleteEdges_le_swapEdges
      have h12 : T'.Reachable x y := hxs.trans (reachable_swapEdges_of_mem (by simp [A]) hsy_ne)
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01
      · exact h01.trans h12
      · exact h01.symm
      · exact Reachable.refl _
      · exact h12
      · exact h12.symm.trans h01.symm
      · exact h12.symm
      · exact Reachable.refl _
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag
      (by rw [Finset.card_pair hD_ne, Finset.card_pair hA_ne]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hxy
  have hs' : ¬ T'.IsLeaf s := by
    rw [isLeaf_iff_degree_eq_one, degree_swapEdges hDT hAT hAdiag s,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(u, ut) := by simp [Sym2.mem_iff, hsu, hsut]
    have h2 : s ∉ s(x, y) := by simp [Sym2.mem_iff, hsx_ne, hsy_ne]
    have h3 : s ∉ s(t, x) := by simp [Sym2.mem_iff, hst, hsx_ne]
    simp [hds, h1, h2, h3]
  have ht'_of_ne : ut ≠ t → ¬ T'.IsLeaf t := by
    intro hut_t
    rw [isLeaf_iff_degree_eq_one, degree_swapEdges hDT hAT hAdiag t,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(u, ut) := by simp [Sym2.mem_iff, hut_ne.symm, hut_t.symm]
    have h2 : t ∉ s(x, y) := by simp [Sym2.mem_iff, htx_ne, hty_ne]
    have h3 : t ∉ s(s, y) := by simp [Sym2.mem_iff, hst.symm, hty_ne]
    simp [hdt, h1, h2, h3]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = ut :=
    isLeaf_or_eq_of_swap_pair hT hcardV hu hD_ne hA_ne hDT hAT hAdiag fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with hv | hv
      · exact Or.inr (hv ▸ Sym2.mem_mk_right t x)
      · exact Or.inl (hv ▸ Sym2.mem_mk_right s y)
  have hlt := card_leafFinset_lt_of_leaf_branch_cut hst.symm ht hs hs' ht'_of_ne hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

/-- Case 2c swap contradiction: when `s, t ∈ splitSide z x`, `T.Adj x y` (`y ≠ z`),
`z ∈ splitSide b bs`, `b ∈ splitSide z x`, `b ≠ z`, `G.Adj s x`, `G.Adj t x`, and `G.Adj y z`,
swapping `{s(z, x), s(x, y), s(b, bs)}` with `{s(s, x), s(t, x), s(y, z)}` strictly reduces
`|L(T)|`, contradicting `(C1)`. -/
private theorem claim5_case2c_contradiction [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) (hB : T.branchVertexSet.Nonempty)
    {s t z x y : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t)
    (hzx : T.Adj z x) (hxy : T.Adj x y) (hyz : y ≠ z)
    (hs_zx : s ∈ hT.splitSide z x) (ht_zx : t ∈ hT.splitSide z x)
    (hz_ne_s : z ≠ s) (hz_ne_t : z ≠ t)
    (hz_bbs : z ∈ hT.splitSide (nearestBranch hT hB s hs)
      (firstNeighbor hT (nearestBranch hT hB s hs) s))
    (hb_zx : nearestBranch hT hB s hs ∈ hT.splitSide z x)
    (hb_ne_z : nearestBranch hT hB s hs ≠ z)
    (hG_sx : G.Adj s x) (hG_tx : G.Adj t x) (hG_yz : G.Adj y z) : False := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  let b := nearestBranch hT hB s hs
  let bs := firstNeighbor hT b s
  change b ∈ hT.splitSide z x at hb_zx
  change b ≠ z at hb_ne_z
  obtain ⟨hb, hbs_ne, hb_bs, hs_bsb, _, ht_bbs, htb, htbs⟩ :=
    nearestBranch_cut_props hT hB hs ht hst b bs rfl rfl
  have hy_xz : y ∈ hT.splitSide x z := hT.mem_splitSide_of_adj_ne hzx.symm hxy hyz
  have hz_xy : z ∈ hT.splitSide x y := hT.mem_splitSide_of_adj_ne hxy hzx.symm hyz.symm
  have hsub_zx_xy : hT.splitSide z x ⊆ hT.splitSide x y :=
    splitSide_subset_of_mem_splitSide hT hxy hzx.symm hy_xz hz_xy
  have hbx_ne : b ≠ x := fun h ↦ hT.notMem_splitSide_of_adj hzx (h ▸ hb_zx)
  have hby_ne : b ≠ y := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hzx) hb_zx (h ▸ hy_xz)
  have hD12 : s(z, x) ≠ s(x, y) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left z x) with h1 | h1
    · exact hzx.ne h1
    · exact hyz.symm h1
  have hD13 : s(z, x) ≠ s(b, bs) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h.symm ▸ Sym2.mem_mk_left b bs) with h1 | h1
    · exact hb_ne_z h1
    · exact hbx_ne h1
  have hD23 : s(x, y) ≠ s(b, bs) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h.symm ▸ Sym2.mem_mk_left b bs) with h1 | h1
    · exact hbx_ne h1
    · exact hby_ne h1
  have hsub_xz_bbs : hT.splitSide x z ⊆ hT.splitSide b bs :=
    splitSide_subset_of_ne_edge hT hb_bs hzx hD13.symm hz_bbs hb_zx
  have hsub_bsb_zx : hT.splitSide bs b ⊆ hT.splitSide z x :=
    splitSide_subset_of_ne_edge hT hzx hb_bs hD13 hb_zx hz_bbs
  have hx_bbs : x ∈ hT.splitSide b bs := hsub_xz_bbs (hT.self_mem_splitSide x z)
  have hy_bbs : y ∈ hT.splitSide b bs := hsub_xz_bbs hy_xz
  have hsx_ne : s ≠ x := hG_sx.ne
  have htx_ne : t ≠ x := hG_tx.ne
  have hsy_ne : s ≠ y := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hzx) hs_zx (h ▸ hy_xz)
  have hty_ne : t ≠ y := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hzx) ht_zx (h ▸ hy_xz)
  have hA12 : s(s, x) ≠ s(t, x) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left s x) with h1 | h1
    · exact hst h1
    · exact hsx_ne h1
  have hA13 : s(s, x) ≠ s(y, z) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right s x) with h1 | h1
    · exact hxy.ne h1
    · exact hzx.ne' h1
  have hA23 : s(t, x) ≠ s(y, z) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right t x) with h1 | h1
    · exact hxy.ne h1
    · exact hzx.ne' h1
  have hnot_Tsx : ¬ T.Adj s x := fun hTsx ↦
    hz_ne_s (hT.eq_endpoints_of_adj_of_mem_splitSide hzx hTsx hs_zx
      (hT.self_mem_splitSide x z)).1.symm
  have hnot_Ttx : ¬ T.Adj t x := fun hTtx ↦
    hz_ne_t (hT.eq_endpoints_of_adj_of_mem_splitSide hzx hTtx ht_zx
      (hT.self_mem_splitSide x z)).1.symm
  have hnot_Tyz : ¬ T.Adj y z := fun hTyz ↦
    hzx.ne (hT.eq_endpoints_of_adj_of_mem_splitSide hxy.symm hTyz
      (hT.self_mem_splitSide y x) hz_xy).2
  let D : Finset (Sym2 V) := {s(z, x), s(x, y), s(b, bs)}
  let A : Finset (Sym2 V) := {s(s, x), s(t, x), s(y, z)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he; simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he; simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Sym2.mk_isDiag_iff.not.mpr hsx_ne
    · exact Sym2.mk_isDiag_iff.not.mpr htx_ne
    · exact Sym2.mk_isDiag_iff.not.mpr hyz
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hT'_conn : T'.Connected := by
    refine connected_swapEdges_of_reps (rep := ![s, z, x, y]) (fun w ↦ ?_) (fun i j ↦ ?_)
    · by_cases hw_bsb : w ∈ hT.splitSide bs b
      · have hw_zx : w ∈ hT.splitSide z x := hsub_bsb_zx hw_bsb
        exact ⟨0, reachable_deleteEdges_triple hT (Or.inl ⟨hw_zx, hs_zx⟩)
          (Or.inl ⟨hsub_zx_xy hw_zx, hsub_zx_xy hs_zx⟩) (Or.inr ⟨hw_bsb, hs_bsb⟩)⟩
      · have hw_bbs : w ∈ hT.splitSide b bs := by
          rw [← hT.compl_splitSide hb_bs.symm]; exact hw_bsb
        by_cases hw_zx : w ∈ hT.splitSide z x
        · exact ⟨1, reachable_deleteEdges_triple hT (Or.inl ⟨hw_zx, hT.self_mem_splitSide z x⟩)
            (Or.inl ⟨hsub_zx_xy hw_zx, hz_xy⟩) (Or.inl ⟨hw_bbs, hz_bbs⟩)⟩
        · have hw_xz : w ∈ hT.splitSide x z := by rw [← hT.compl_splitSide hzx]; exact hw_zx
          by_cases hw_xy : w ∈ hT.splitSide x y
          · exact ⟨2, reachable_deleteEdges_triple hT (Or.inr ⟨hw_xz, hT.self_mem_splitSide x z⟩)
              (Or.inl ⟨hw_xy, hT.self_mem_splitSide x y⟩) (Or.inl ⟨hw_bbs, hx_bbs⟩)⟩
          · have hw_yx : w ∈ hT.splitSide y x := by rw [← hT.compl_splitSide hxy]; exact hw_xy
            exact ⟨3, reachable_deleteEdges_triple hT (Or.inr ⟨hw_xz, hy_xz⟩)
              (Or.inr ⟨hw_yx, hT.self_mem_splitSide y x⟩) (Or.inl ⟨hw_bbs, hy_bbs⟩)⟩
    · have h02 : T'.Reachable s x := reachable_swapEdges_of_mem (by simp [A]) hsx_ne
      have hzt : T'.Reachable z t :=
        (reachable_deleteEdges_triple hT (Or.inl ⟨hT.self_mem_splitSide z x, ht_zx⟩)
          (Or.inl ⟨hz_xy, hsub_zx_xy ht_zx⟩) (Or.inl ⟨hz_bbs, ht_bbs⟩)).mono
          deleteEdges_le_swapEdges
      have h12 : T'.Reachable z x := hzt.trans (reachable_swapEdges_of_mem (by simp [A]) htx_ne)
      have h31 : T'.Reachable y z := reachable_swapEdges_of_mem (by simp [A]) hyz
      have h01 : T'.Reachable s z := h02.trans h12.symm
      have h03 : T'.Reachable s y := h01.trans h31.symm
      have h23 : T'.Reachable x y := h12.symm.trans h31.symm
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01
      · exact h02
      · exact h03
      · exact h01.symm
      · exact Reachable.refl _
      · exact h12
      · exact h31.symm
      · exact h02.symm
      · exact h12.symm
      · exact Reachable.refl _
      · exact h23
      · exact h03.symm
      · exact h31
      · exact h23.symm
      · exact Reachable.refl _
  have hD_card : D.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hD12, hD13]), Finset.card_pair hD23]
  have hA_card : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hA12, hA13]), Finset.card_pair hA23]
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag (by rw [hD_card, hA_card]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hzx
  have hdeg : ∀ v : V, T'.degree v =
      T.degree v -
        ((if v ∈ s(z, x) then 1 else 0) + (if v ∈ s(x, y) then 1 else 0) +
          (if v ∈ s(b, bs) then 1 else 0)) +
        ((if v ∈ s(s, x) then 1 else 0) + (if v ∈ s(t, x) then 1 else 0) +
          (if v ∈ s(y, z) then 1 else 0)) := fun v ↦ by
    rw [degree_swapEdges hDT hAT hAdiag v,
      card_filter_triple_mem hD12 hD13 hD23, card_filter_triple_mem hA12 hA13 hA23]
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, hdeg t]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(z, x) := by simp [Sym2.mem_iff, hz_ne_t.symm, htx_ne]
    have h2 : t ∉ s(x, y) := by simp [Sym2.mem_iff, htx_ne, hty_ne]
    have h3 : t ∉ s(b, bs) := by simp [Sym2.mem_iff, htb, htbs]
    have h4 : t ∉ s(s, x) := by simp [Sym2.mem_iff, hst.symm, htx_ne]
    have h5 : t ∉ s(y, z) := by simp [Sym2.mem_iff, hty_ne, hz_ne_t.symm]
    simp [hdt, h1, h2, h3, h4, h5]
  have hs'_of_ne : bs ≠ s → ¬ T'.IsLeaf s := by
    intro hbs_s
    rw [isLeaf_iff_degree_eq_one, hdeg s]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(z, x) := by simp [Sym2.mem_iff, hz_ne_s.symm, hsx_ne]
    have h2 : s ∉ s(x, y) := by simp [Sym2.mem_iff, hsx_ne, hsy_ne]
    have h3 : s ∉ s(b, bs) := by simp [Sym2.mem_iff, hbs_ne.symm, hbs_s.symm]
    have h4 : s ∉ s(t, x) := by simp [Sym2.mem_iff, hst, hsx_ne]
    have h5 : s ∉ s(y, z) := by simp [Sym2.mem_iff, hsy_ne, hz_ne_s.symm]
    simp [hds, h1, h2, h3, h4, h5]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = bs := by
    intro v hv
    by_cases hvbs : v = bs
    · exact Or.inr hvbs
    · left
      by_contra hv_notL
      have hdv_ge2 : 2 ≤ T.degree v := two_le_degree_of_not_isLeaf hT hcardV hv_notL
      rw [isLeaf_iff_degree_eq_one, hdeg v] at hv
      have hcov : (if v ∈ s(z, x) then 1 else 0) + (if v ∈ s(x, y) then 1 else 0) ≤
          (if v ∈ s(s, x) then 1 else 0) + (if v ∈ s(t, x) then 1 else 0) +
            (if v ∈ s(y, z) then 1 else 0) := by
        by_cases hvx : v = x
        · subst v; simp
        · by_cases hvz : v = z
          · subst v; simp [hzx.ne, hyz.symm]
          · by_cases hvy : v = y
            · subst v; simp [hyz, hxy.ne']
            · have h1 : v ∉ s(z, x) := by simp [Sym2.mem_iff, hvz, hvx]
              have h2 : v ∉ s(x, y) := by simp [Sym2.mem_iff, hvx, hvy]
              simp [h1, h2]
      by_cases hvb : v = b
      · subst v
        have hdb : 3 ≤ T.degree b := isBranchVertex_iff_three_le_degree.mp hb
        have h1 : b ∉ s(z, x) := by simp [Sym2.mem_iff, hb_ne_z, hbx_ne]
        have h2 : b ∉ s(x, y) := by simp [Sym2.mem_iff, hbx_ne, hby_ne]
        simp only [h1, h2, Sym2.mem_mk_left, ↓reduceIte] at hv
        omega
      · have h3 : v ∉ s(b, bs) := by simp [Sym2.mem_iff, hvb, hvbs]
        simp only [h3, ↓reduceIte] at hv
        have hle2 : (if v ∈ s(z, x) then 1 else 0) + (if v ∈ s(x, y) then 1 else 0) ≤ 2 := by
          split_ifs <;> omega
        omega
  have hlt := card_leafFinset_lt_of_leaf_branch_cut hst hs ht ht' hs'_of_ne hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

end SwapContradictions

/-! ### 3. Main Theorem -/

section MainClaim

/-- Helper: in Case 2, when `s, t ∈ splitSide z x` with `z ≠ s`, `z ≠ t`, and `G.Adj t x`, the
nearest branch vertex `b` of `s` lies in `splitSide z x`, `b ≠ z`, and `z ∈ splitSide b bs`. -/
private theorem case2_nearestBranch_position [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) (hB : T.branchVertexSet.Nonempty)
    {s t z x : V} (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t)
    (hzx : T.Adj z x) (hs_zx : s ∈ hT.splitSide z x) (ht_zx : t ∈ hT.splitSide z x)
    (hz_ne_s : z ≠ s) (hG_tx : G.Adj t x) :
    let b := nearestBranch hT hB s hs
    let bs := firstNeighbor hT b s
    b ∈ hT.splitSide z x ∧ b ≠ z ∧ z ∈ hT.splitSide b bs := by
  classical
  intro b bs
  have hb : T.IsBranchVertex b := nearestBranch_isBranchVertex hT hB hs
  have hbs_ne : b ≠ s := fun h ↦ hb.not_isLeaf (h ▸ hs)
  have hb_bs : T.Adj b bs := firstNeighbor_adj hT hbs_ne
  have hs_bsb : s ∈ hT.splitSide bs b := mem_splitSide_firstNeighbor hT hbs_ne
  have ht_bbs : t ∈ hT.splitSide b bs := by
    rw [← hT.compl_splitSide hb_bs.symm]
    exact notMem_splitSide_firstNeighbor_of_isLeaf hT hB hs ht hst
  have hb_on_st : b ∈ (hT.uniquePath s t).support :=
    Walk.snd_mem_support_of_mem_edges _
      (edge_mem_uniquePath_of_splitSide hT hb_bs.symm hs_bsb ht_bbs)
  have hb_zx : b ∈ hT.splitSide z x := mem_splitSide_of_mem_uniquePath hT hzx hs_zx ht_zx hb_on_st
  have hnot_B_z : ¬ T.IsBranchVertex z := fun hzB ↦
    claim2_not_adj_neighbor_of_branch hT hopt hzB hzx ht
      ((mem_splitSide_iff_mem_uniquePath hT).mp ht_zx) hG_tx
  have hb_ne_z : b ≠ z := fun h ↦ hnot_B_z (h ▸ hb)
  have hz_not_bsb : z ∉ hT.splitSide bs b := by
    intro hz_bsb
    have ⟨hz_supp, hz_ne_b⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp hz_bsb
    have hdeg_z : T.degree z = 2 :=
      degree_eq_two_of_mem_uniquePath_nearestBranch hT hB hs hz_supp hz_ne_s hz_ne_b
    let p₁ := firstNeighbor hT z s
    let p₂ := firstNeighbor hT z b
    have hp12 : p₁ ≠ p₂ := firstNeighbor_ne_of_mem_uniquePath_internal hT hz_supp hz_ne_s hz_ne_b
    have hp1_zx : p₁ ∈ hT.splitSide z x :=
      mem_splitSide_of_mem_uniquePath hT hzx (hT.self_mem_splitSide z x) hs_zx
        (firstNeighbor_mem_support hT hz_ne_s)
    have hp2_zx : p₂ ∈ hT.splitSide z x :=
      mem_splitSide_of_mem_uniquePath hT hzx (hT.self_mem_splitSide z x) hb_zx
        (firstNeighbor_mem_support hT hz_ne_b)
    have hx_ne_p1 : x ≠ p₁ := fun h ↦ hT.notMem_splitSide_of_adj hzx (h ▸ hp1_zx)
    have hx_ne_p2 : x ≠ p₂ := fun h ↦ hT.notMem_splitSide_of_adj hzx (h ▸ hp2_zx)
    have hsub : ({x, p₁, p₂} : Finset V) ⊆ T.neighborFinset z := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact hzx
      · exact firstNeighbor_adj hT hz_ne_s
      · exact firstNeighbor_adj hT hz_ne_b
    have hcard3 : ({x, p₁, p₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hx_ne_p1, hx_ne_p2]), Finset.card_pair hp12]
    have hle := Finset.card_le_card hsub
    rw [hcard3, T.card_neighborFinset_eq_degree, hdeg_z] at hle
    omega
  have hz_bbs : z ∈ hT.splitSide b bs := by rw [← hT.compl_splitSide hb_bs.symm]; exact hz_not_bsb
  exact ⟨hb_zx, hb_ne_z, hz_bbs⟩

/-- **Claim 4.5 (`claim15`)**: in an optimal spanning tree `T` of a $K_{1,4}$-free graph `G` with
at least one branch vertex, the leaf set `L(T)` is pseudoindependent with respect to `T`. -/
theorem claim5_leaves_pseudoindependent [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hG4 : IsStarFree G 4) (hopt : OptimalSpanningTree G T)
    (hB : T.branchVertexSet.Nonempty) :
    IsPseudoindependent G T hT (T.leafFinset : Set V) := by
  classical
  rw [isPseudoindependent_iff]
  intro s hs_mem t ht_mem hst hpa
  rw [pseudoadjacent_iff] at hpa
  obtain ⟨e, he, hobl_s, hobl_t⟩ := hpa
  rw [isObliqueNeighbor_iff] at hobl_s hobl_t
  have hs : T.IsLeaf s := mem_leafFinset.mp (Finset.mem_coe.mp hs_mem)
  have ht : T.IsLeaf t := mem_leafFinset.mp (Finset.mem_coe.mp ht_mem)
  have hnot_G_st : ¬ G.Adj s t := claim1_leaves_indep hopt hB hs_mem ht_mem hst
  by_cases hfar : farEndpoint hT e he s ≠ farEndpoint hT e he t
  · let a := nearEndpoint hT e he s
    let d := farEndpoint hT e he s
    have he_eq : e = s(a, d) := (mk_nearEndpoint_farEndpoint hT he s).symm
    have had : T.Adj a d := nearEndpoint_adj_farEndpoint hT he s
    have hs_ad : s ∈ hT.splitSide a d := mem_splitSide_nearEndpoint_farEndpoint hT he s
    have ht_not_ad : t ∉ hT.splitSide a d := fun ht_ad ↦
      hfar (farEndpoint_eq_of_mem_splitSide hT he he_eq ht_ad).symm
    have ht_da : t ∈ hT.splitSide d a := by rw [← hT.compl_splitSide had]; exact ht_not_ad
    have hfar_t : farEndpoint hT e he t = a :=
      farEndpoint_eq_of_mem_splitSide hT he (he_eq.trans Sym2.eq_swap) ht_da
    have hG_sd : G.Adj s d := hobl_s
    have hG_ta : G.Adj t a := hfar_t ▸ hobl_t
    have hsa : s ≠ a := fun h ↦ hnot_G_st (h ▸ hG_ta.symm)
    have htd : t ≠ d := fun h ↦ hnot_G_st (h ▸ hG_sd)
    exact claim5_case1_contradiction hT hopt hB hs ht hst had hs_ad ht_da hsa htd hG_sd hG_ta
  · push Not at hfar
    let z := nearEndpoint hT e he s
    let x := farEndpoint hT e he s
    have he_eq : e = s(z, x) := (mk_nearEndpoint_farEndpoint hT he s).symm
    have hzx : T.Adj z x := nearEndpoint_adj_farEndpoint hT he s
    have hs_zx : s ∈ hT.splitSide z x := mem_splitSide_nearEndpoint_farEndpoint hT he s
    have ht_zx : t ∈ hT.splitSide z x := by
      by_contra ht_not
      have ht_xz : t ∈ hT.splitSide x z := by rw [← hT.compl_splitSide hzx]; exact ht_not
      have hft : farEndpoint hT e he t = z :=
        farEndpoint_eq_of_mem_splitSide hT he (he_eq.trans Sym2.eq_swap) ht_xz
      exact hzx.ne (hft.symm.trans hfar.symm)
    have hG_sx : G.Adj s x := hobl_s
    have hG_tx : G.Adj t x := by
      change G.Adj t (farEndpoint hT e he s)
      rw [hfar]
      exact hobl_t
    have hz_ne_s : z ≠ s := by
      intro hzs
      have hzL : T.IsLeaf z := hzs.symm ▸ hs
      have hzt : z ≠ t := hzs.symm ▸ hst
      obtain ⟨w, _, hw_uniq⟩ := hzL
      have hfn_eq : firstNeighbor hT z t = x :=
        (hw_uniq _ (firstNeighbor_adj hT hzt)).trans (hw_uniq _ hzx).symm
      exact Set.disjoint_left.mp (hT.disjoint_splitSide hzx) ht_zx
        (hfn_eq ▸ mem_splitSide_firstNeighbor hT hzt)
    have hz_ne_t : z ≠ t := by
      intro hzt
      have hzL : T.IsLeaf z := hzt.symm ▸ ht
      have hzs : z ≠ s := hzt.symm ▸ hst.symm
      obtain ⟨w, _, hw_uniq⟩ := hzL
      have hfn_eq : firstNeighbor hT z s = x :=
        (hw_uniq _ (firstNeighbor_adj hT hzs)).trans (hw_uniq _ hzx).symm
      exact Set.disjoint_left.mp (hT.disjoint_splitSide hzx) hs_zx
        (hfn_eq ▸ mem_splitSide_firstNeighbor hT hzs)
    have hnot_leaf_x : ¬ T.IsLeaf x := fun hxL ↦
      claim1_leaves_indep hopt hB hs_mem (Finset.mem_coe.mpr (mem_leafFinset.mpr hxL))
        hG_sx.ne hG_sx
    have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hzx
    have hdeg_x : 2 ≤ T.degree x := two_le_degree_of_not_isLeaf hT hcardV hnot_leaf_x
    have hy_ex : ∃ y : V, T.Adj x y ∧ y ≠ z := by
      have hne : (T.neighborFinset x \ {z}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans
          (Finset.card_singleton z).le
        rw [T.card_neighborFinset_eq_degree] at hle
        omega
      obtain ⟨y, hy⟩ := hne
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hy
      exact ⟨y, hy.1, hy.2⟩
    obtain ⟨y, hxy, hyz⟩ := hy_ex
    have ⟨hb_zx, hb_ne_z, hz_bbs⟩ :=
      case2_nearestBranch_position hT hopt hB hs ht hst hzx hs_zx ht_zx hz_ne_s hG_tx
    have ⟨hu_zx, hu_ne_z, hz_uut⟩ :=
      case2_nearestBranch_position hT hopt hB ht hs hst.symm hzx ht_zx hs_zx hz_ne_t hG_sx
    have hnot_G_sz : ¬ G.Adj s z := fun hG_sz ↦
      claim5_case2a_contradiction hT hopt hB hs ht hst hzx hs_zx ht_zx hz_ne_s hz_ne_t
        hz_bbs hb_zx hb_ne_z hG_sz hG_tx
    have hnot_G_tz : ¬ G.Adj t z := fun hG_tz ↦
      claim5_case2a_contradiction hT hopt hB ht hs hst.symm hzx ht_zx hs_zx hz_ne_t hz_ne_s
        hz_uut hu_zx hu_ne_z hG_tz hG_sx
    have hnot_G_sy : ¬ G.Adj s y := fun hG_sy ↦
      claim5_case2b_contradiction hT hopt hB hs ht hst hzx hxy hyz hs_zx ht_zx hz_ne_t
        hz_uut hu_zx hu_ne_z hG_sy hG_tx
    have hnot_G_ty : ¬ G.Adj t y := fun hG_ty ↦
      claim5_case2b_contradiction hT hopt hB ht hs hst.symm hzx hxy hyz ht_zx hs_zx hz_ne_s
        hz_bbs hb_zx hb_ne_z hG_ty hG_sx
    have hy_xz : y ∈ hT.splitSide x z := hT.mem_splitSide_of_adj_ne hzx.symm hxy hyz
    have hsy_ne : s ≠ y := fun h ↦
      Set.disjoint_left.mp (hT.disjoint_splitSide hzx) hs_zx (h ▸ hy_xz)
    have hty_ne : t ≠ y := fun h ↦
      Set.disjoint_left.mp (hT.disjoint_splitSide hzx) ht_zx (h ▸ hy_xz)
    have hTG : T ≤ G := (optimalSpanningTree_def G T).mp hopt |>.2.1
    have h4 := exists_adj_of_isStarFree_four hG4 hG_sx.symm hG_tx.symm (hTG hxy) (hTG hzx.symm)
      hst hsy_ne hz_ne_s.symm hty_ne hz_ne_t.symm hyz
    rcases h4 with hG_st | hG_sy | hG_sz | hG_ty | hG_tz | hG_yz
    · exact hnot_G_st hG_st
    · exact hnot_G_sy hG_sy
    · exact hnot_G_sz hG_sz
    · exact hnot_G_ty hG_ty
    · exact hnot_G_tz hG_tz
    · exact claim5_case2c_contradiction hT hopt hB hs ht hst hzx hxy hyz hs_zx ht_zx hz_ne_s
        hz_ne_t hz_bbs hb_zx hb_ne_z hG_sx hG_tx hG_yz

end MainClaim

end Papers.arxiv_2201_01043

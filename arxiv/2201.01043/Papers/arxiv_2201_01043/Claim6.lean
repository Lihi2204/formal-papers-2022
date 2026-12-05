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
# Oblique-Neighbor-Free Edges on Branch-to-Branch Paths (`arXiv:2201.01043v1`)

Formalizes Claim 4.6 (`claim16`) — the existence of an edge with no oblique leaf neighbor on every
branch-to-branch path without internal branch vertices in an optimal spanning tree of a
$K_{1,4}$-free graph — from Section 4 of Pham Hoang Ha, *Spanning trees of $K_{1,4}$-free graphs
with a bounded number of leaves and branch vertices* (`arXiv:2201.01043v1`), under standard Lean
axioms.

## Main result

- `claim6_exists_edge_no_oblique_neighbor`: Claim 4.6 (`claim16`) — for any two distinct branch
  vertices `b, r` with no internal branch vertices on `P_T[b, r]`, some edge `e` of `P_T[b, r]` has
  no oblique neighbor in `L(T)`.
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

/-- No leaf lies on the unique path between two branch vertices. -/
private theorem notMem_uniquePath_of_isLeaf_of_branches {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ s : V} (hb₁ : T.IsBranchVertex b₁) (hb₂ : T.IsBranchVertex b₂) (hs : T.IsLeaf s) :
    s ∉ (hT.uniquePath b₁ b₂).support := by
  intro hmem
  exact not_isLeaf_of_mem_uniquePath_internal hT hmem
    (fun h ↦ hb₁.not_isLeaf (h ▸ hs)) (fun h ↦ hb₂.not_isLeaf (h ▸ hs)) hs

/-- In a finite graph with at least one edge, `2 ≤ Fintype.card V`. -/
private theorem two_le_card_of_adj [Fintype V] {T : SimpleGraph V} {u v : V} (h : T.Adj u v) :
    2 ≤ Fintype.card V :=
  Fintype.one_lt_card_iff.mpr ⟨u, v, h.ne⟩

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

/-- In a tree with at least two vertices, every non-leaf has degree at least `2`. -/
private theorem two_le_degree_of_not_isLeaf [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcardV : 2 ≤ Fintype.card V) {v : V} (hv : ¬ T.IsLeaf v) :
    2 ≤ T.degree v := by
  have h1 := hT.one_le_degree hcardV v
  have hne1 : T.degree v ≠ 1 := fun h ↦ hv (isLeaf_iff_degree_eq_one.mpr h)
  omega

end PrivateHelpers

/-! ### 2. Swap Contradictions for the Non-Adjacent Case -/

section SwapSteps

/-- Step 2 swap contradiction: if `t ∈ L(T)` has `G.Adj t b` with `t ∈ splitSide xp x` and
`s ∈ L(T)` has `G.Adj s x` with `s ∈ splitSide xp x` and `s ≠ t`, then swapping
`{s(b, x), s(c, cs)}` with `{s(t, b), s(s, x)}` strictly reduces `|L(T)|`, contradicting `(C1)`. -/
private theorem claim6_step2_contradiction [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) {b r x xp s t : V}
    (hb : T.IsBranchVertex b) (hr : T.IsBranchVertex r)
    (hbx : T.Adj b x) (hxxp : T.Adj x xp) (hxp_br : xp ∈ (hT.uniquePath b r).support)
    (hNx : ∀ u : V, T.Adj x u → u = b ∨ u = xp)
    (hr_xpx : r ∈ hT.splitSide xp x)
    (hsub_xpx_xb : hT.splitSide xp x ⊆ hT.splitSide x b)
    (hs : T.IsLeaf s) (ht : T.IsLeaf t) (hst : s ≠ t)
    (hs_xpx : s ∈ hT.splitSide xp x) (ht_xpx : t ∈ hT.splitSide xp x)
    (hG_tb : G.Adj t b) (hG_sx : G.Adj s x) : False := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  have hB : T.branchVertexSet.Nonempty := ⟨b, hb⟩
  let c := nearestBranch hT hB s hs
  have hc : T.IsBranchVertex c := nearestBranch_isBranchVertex hT hB hs
  have hcs_ne : c ≠ s := fun h ↦ hc.not_isLeaf (h ▸ hs)
  let cs := firstNeighbor hT c s
  have hc_cs : T.Adj c cs := firstNeighbor_adj hT hcs_ne
  have hc_on_sr : c ∈ (hT.uniquePath s r).support := by
    obtain ⟨c', hc'B, hc'mem, hc'min⟩ := exists_nearestBranch_on_path hT hr
    have heq : c = c' := nearestBranch_eq_of_isBranchVertex hT hB hs hc'B hc'min
    exact heq ▸ hc'mem
  have hc_xpx : c ∈ hT.splitSide xp x :=
    mem_splitSide_of_mem_uniquePath hT hxxp.symm hs_xpx hr_xpx hc_on_sr
  have hcs_xpx : cs ∈ hT.splitSide xp x :=
    mem_splitSide_of_mem_uniquePath hT hxxp.symm hs_xpx hc_xpx
      (mem_uniquePath_symm hT (firstNeighbor_mem_support hT hcs_ne))
  have hsub_csc_xpx : hT.splitSide cs c ⊆ hT.splitSide xp x := by
    intro w hw
    have ⟨hw_supp, _⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp hw
    exact mem_splitSide_of_mem_uniquePath hT hxxp.symm hs_xpx hc_xpx hw_supp
  have hsub_csc_xb : hT.splitSide cs c ⊆ hT.splitSide x b :=
    hsub_csc_xpx.trans hsub_xpx_xb
  have hs_xb : s ∈ hT.splitSide x b := hsub_xpx_xb hs_xpx
  have ht_xb : t ∈ hT.splitSide x b := hsub_xpx_xb ht_xpx
  have hb_ccs : b ∈ hT.splitSide c cs := by
    rw [← hT.compl_splitSide hc_cs.symm]
    intro hb_in
    exact hT.notMem_splitSide_of_adj hbx.symm (hsub_csc_xb hb_in)
  have hx_ccs : x ∈ hT.splitSide c cs := by
    rw [← hT.compl_splitSide hc_cs.symm]
    intro hx_in
    exact hT.notMem_splitSide_of_adj hxxp.symm (hsub_csc_xpx hx_in)
  have ht_ccs : t ∈ hT.splitSide c cs := by
    rw [← hT.compl_splitSide hc_cs.symm]
    intro ht_in
    have ⟨ht_supp, ht_ne_c⟩ := (mem_splitSide_firstNeighbor_nearestBranch_iff hT hB hs).mp ht_in
    exact not_isLeaf_of_mem_uniquePath_internal hT ht_supp hst.symm ht_ne_c ht
  have hb_ne_c : b ≠ c := fun h ↦
    hT.notMem_splitSide_of_adj hbx.symm (h ▸ hsub_xpx_xb hc_xpx)
  have hb_ne_cs : b ≠ cs := fun h ↦
    hT.notMem_splitSide_of_adj hbx.symm (h ▸ hsub_xpx_xb hcs_xpx)
  have hx_ne_c : x ≠ c := fun h ↦ hT.notMem_splitSide_of_adj hxxp.symm (h ▸ hc_xpx)
  have hx_ne_cs : x ≠ cs := fun h ↦ hT.notMem_splitSide_of_adj hxxp.symm (h ▸ hcs_xpx)
  have ht_ne_b : t ≠ b := hG_tb.ne
  have ht_ne_x : t ≠ x := fun h ↦ hT.notMem_splitSide_of_adj hxxp.symm (h ▸ ht_xpx)
  have ht_ne_c : t ≠ c := fun h ↦ hc.not_isLeaf (h ▸ ht)
  have ht_ne_cs : t ≠ cs := fun h ↦ hT.notMem_splitSide_of_adj hc_cs (h ▸ ht_ccs)
  have hs_ne_b : s ≠ b := fun h ↦ hb.not_isLeaf (h ▸ hs)
  have hs_ne_x : s ≠ x := hG_sx.ne
  have hD_ne : s(b, x) ≠ s(c, cs) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b x) with h1 | h1
    · exact hb_ne_c h1
    · exact hb_ne_cs h1
  have hA_ne : s(t, b) ≠ s(s, x) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left t b) with h1 | h1
    · exact hst.symm h1
    · exact ht_ne_x h1
  have hnot_Ttb : ¬ T.Adj t b := fun hTtb ↦
    ht_ne_x (hT.eq_endpoints_of_adj_of_mem_splitSide hbx.symm hTtb ht_xb
      (hT.self_mem_splitSide b x)).1
  have hnot_Tsx : ¬ T.Adj s x := fun hTsx ↦ by
    rcases hNx s hTsx.symm with rfl | rfl
    · exact hs_ne_b rfl
    · exact notMem_uniquePath_of_isLeaf_of_branches hT hb hr hs hxp_br
  let D : Finset (Sym2 V) := {s(b, x), s(c, cs)}
  let A : Finset (Sym2 V) := {s(t, b), s(s, x)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hbx
    · exact hc_cs
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hnot_Ttb
    · exact hnot_Tsx
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
    · exact ht_ne_b
    · exact hs_ne_x
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hG_tb
    · exact hG_sx
  have hreach_x : ∀ w : V, w ∈ hT.splitSide x b → w ∈ hT.splitSide c cs →
      (T.deleteEdges (D : Set (Sym2 V))).Reachable w x := by
    intro w hw_xb hw_ccs
    refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hw_xb (hT.self_mem_splitSide x b)
    · exact same_side_of_sym2_eq hT hEq hw_ccs hx_ccs
  have hT'_conn : T'.Connected := by
    have hdel_le : T.deleteEdges (D : Set (Sym2 V)) ≤ T' := fun u v huv ↦ by
      rw [swapEdges_adj]; exact Or.inl ⟨huv.1, fun hm ↦ huv.2 ⟨hm, huv.1.ne⟩⟩
    refine connected_swapEdges_of_reps (rep := ![b, x, s]) (fun w ↦ ?_) (fun i j ↦ ?_)
    · by_cases hw_bx : w ∈ hT.splitSide b x
      · have hw_ccs : w ∈ hT.splitSide c cs := by
          rw [← hT.compl_splitSide hc_cs.symm]
          intro hw_in
          exact Set.disjoint_left.mp (hT.disjoint_splitSide hbx) hw_bx (hsub_csc_xb hw_in)
        refine ⟨0, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
        simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl
        · exact same_side_of_sym2_eq hT hEq hw_bx (hT.self_mem_splitSide b x)
        · exact same_side_of_sym2_eq hT hEq hw_ccs hb_ccs
      · have hw_xb : w ∈ hT.splitSide x b := by rw [← hT.compl_splitSide hbx]; exact hw_bx
        by_cases hw_csc : w ∈ hT.splitSide cs c
        · refine ⟨2, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
          simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl
          · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hw_xb hs_xb
          · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hw_csc
              (mem_splitSide_firstNeighbor hT hcs_ne)
        · have hw_ccs : w ∈ hT.splitSide c cs := by
            rw [← hT.compl_splitSide hc_cs.symm]; exact hw_csc
          exact ⟨1, hreach_x w hw_xb hw_ccs⟩
    · have h0t : T'.Reachable b t :=
        Adj.reachable (by
          rw [swapEdges_adj]; exact Or.inr ⟨by simp [A, Sym2.eq_swap], ht_ne_b.symm⟩)
      have h01 : T'.Reachable b x := h0t.trans ((hreach_x t ht_xb ht_ccs).mono hdel_le)
      have h21 : T'.Reachable s x :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A], hs_ne_x⟩)
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01
      · exact h01.trans h21.symm
      · exact h01.symm
      · exact Reachable.refl _
      · exact h21.symm
      · exact h21.trans h01.symm
      · exact h21
      · exact Reachable.refl _
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag
      (by rw [Finset.card_pair hD_ne, Finset.card_pair hA_ne]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hbx
  have hdeg : ∀ v : V, T'.degree v =
      T.degree v - ((if v ∈ s(b, x) then 1 else 0) + (if v ∈ s(c, cs) then 1 else 0)) +
        ((if v ∈ s(t, b) then 1 else 0) + (if v ∈ s(s, x) then 1 else 0)) := by
    intro v
    rw [degree_swapEdges hDT hAT hAdiag v,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, hdeg t]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(b, x) := by simp [Sym2.mem_iff, ht_ne_b, ht_ne_x]
    have h2 : t ∉ s(c, cs) := by simp [Sym2.mem_iff, ht_ne_c, ht_ne_cs]
    have h3 : t ∉ s(s, x) := by simp [Sym2.mem_iff, hst.symm, ht_ne_x]
    simp [hdt, h1, h2, h3]
  have hs'_of_ne : cs ≠ s → ¬ T'.IsLeaf s := by
    intro hcs_s
    rw [isLeaf_iff_degree_eq_one, hdeg s]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(b, x) := by simp [Sym2.mem_iff, hs_ne_b, hs_ne_x]
    have h2 : s ∉ s(c, cs) := by simp [Sym2.mem_iff, hcs_ne.symm, hcs_s.symm]
    have h3 : s ∉ s(t, b) := by simp [Sym2.mem_iff, hst, hs_ne_b]
    simp [hds, h1, h2, h3]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = cs := by
    intro v hv
    by_cases hvcs : v = cs
    · exact Or.inr hvcs
    · left
      by_contra hv_notL
      have hdv_ge2 : 2 ≤ T.degree v := two_le_degree_of_not_isLeaf hT hcardV hv_notL
      rw [isLeaf_iff_degree_eq_one, hdeg v] at hv
      by_cases hvb : v = b
      · subst v
        have h2 : b ∉ s(c, cs) := by simp [Sym2.mem_iff, hb_ne_c, hb_ne_cs]
        simp only [Sym2.mem_mk_left, Sym2.mem_mk_right, h2, ↓reduceIte] at hv
        split_ifs at hv <;> omega
      · by_cases hvx : v = x
        · subst v
          have h2 : x ∉ s(c, cs) := by simp [Sym2.mem_iff, hx_ne_c, hx_ne_cs]
          simp only [Sym2.mem_mk_right, h2, ↓reduceIte] at hv
          split_ifs at hv <;> omega
        · by_cases hvc : v = c
          · subst v
            have hdc : 3 ≤ T.degree c := isBranchVertex_iff_three_le_degree.mp hc
            have h1 : c ∉ s(b, x) := by simp [Sym2.mem_iff, hb_ne_c.symm, hx_ne_c.symm]
            simp only [h1, Sym2.mem_mk_left, ↓reduceIte] at hv
            split_ifs at hv <;> omega
          · have h1 : v ∉ s(b, x) := by simp [Sym2.mem_iff, hvb, hvx]
            have h2 : v ∉ s(c, cs) := by simp [Sym2.mem_iff, hvc, hvcs]
            simp only [h1, h2, ↓reduceIte] at hv
            split_ifs at hv <;> omega
  have hlt := card_leafFinset_lt_of_leaf_branch_cut hst hs ht ht' hs'_of_ne hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

/-- Step 4a swap contradiction: if `w` is a neighbor of branch vertex `b` in `T` distinct from `x`
with `G.Adj x w`, and `t ∈ L(T)` satisfies `t ∈ splitSide x b`, `t ≠ x`, `G.Adj t b`, then
swapping `{s(b, x), s(b, w)}` with `{s(b, t), s(x, w)}` loses leaf `t` and creates no new leaf,
contradicting `(C1)`. -/
private theorem claim6_step4a_contradiction [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) {b x w t : V}
    (hb : T.IsBranchVertex b) (hbx : T.Adj b x) (hbw : T.Adj b w) (hwx : w ≠ x)
    (ht : T.IsLeaf t) (ht_xb : t ∈ hT.splitSide x b) (ht_ne_x : t ≠ x)
    (hG_tb : G.Adj t b) (hG_xw : G.Adj x w) : False := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  have hsub_xb_bw : hT.splitSide x b ⊆ hT.splitSide b w :=
    splitSide_subset_of_mem_splitSide hT hbw hbx
      (hT.mem_splitSide_of_adj_ne hbx hbw hwx)
      (hT.mem_splitSide_of_adj_ne hbw hbx hwx.symm)
  have hsub_wb_bx : hT.splitSide w b ⊆ hT.splitSide b x :=
    splitSide_subset_of_mem_splitSide hT hbx hbw
      (hT.mem_splitSide_of_adj_ne hbw hbx hwx.symm)
      (hT.mem_splitSide_of_adj_ne hbx hbw hwx)
  have ht_ne_b : t ≠ b := hG_tb.ne
  have ht_ne_w : t ≠ w := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hbx)
      (hsub_wb_bx (hT.self_mem_splitSide w b)) (h ▸ ht_xb)
  have hD_ne : s(b, x) ≠ s(b, w) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hwx.symm h1
    · exact hbw.ne h1
  have hA_ne : s(b, t) ≠ s(x, w) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b t) with h1 | h1
    · exact hbx.ne h1
    · exact hbw.ne h1
  have hnot_Tbt : ¬ T.Adj b t := fun hTbt ↦
    ht_ne_x (hT.eq_endpoints_of_adj_of_mem_splitSide hbx hTbt
      (hT.self_mem_splitSide b x) ht_xb).2
  have hnot_Txw : ¬ T.Adj x w := fun hTxw ↦
    hbw.ne' (hT.eq_endpoints_of_adj_of_mem_splitSide hbx.symm hTxw
      (hT.self_mem_splitSide x b) (hsub_wb_bx (hT.self_mem_splitSide w b))).2
  let D : Finset (Sym2 V) := {s(b, x), s(b, w)}
  let A : Finset (Sym2 V) := {s(b, t), s(x, w)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hbx
    · exact hbw
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hnot_Tbt
    · exact hnot_Txw
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
    · exact ht_ne_b.symm
    · exact hwx.symm
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hG_tb.symm
    · exact hG_xw
  have hreach_x : ∀ v : V, v ∈ hT.splitSide x b →
      (T.deleteEdges (D : Set (Sym2 V))).Reachable v x := by
    intro v hv_xb
    refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hv_xb (hT.self_mem_splitSide x b)
    · exact same_side_of_sym2_eq hT hEq (hsub_xb_bw hv_xb)
        (hsub_xb_bw (hT.self_mem_splitSide x b))
  have hT'_conn : T'.Connected := by
    have hdel_le : T.deleteEdges (D : Set (Sym2 V)) ≤ T' := fun u v huv ↦ by
      rw [swapEdges_adj]; exact Or.inl ⟨huv.1, fun hm ↦ huv.2 ⟨hm, huv.1.ne⟩⟩
    refine connected_swapEdges_of_reps (rep := ![b, x, w]) (fun v ↦ ?_) (fun i j ↦ ?_)
    · by_cases hv_xb : v ∈ hT.splitSide x b
      · exact ⟨1, hreach_x v hv_xb⟩
      · have hv_bx : v ∈ hT.splitSide b x := by rw [← hT.compl_splitSide hbx.symm]; exact hv_xb
        by_cases hv_wb : v ∈ hT.splitSide w b
        · refine ⟨2, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
          simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl
          · exact same_side_of_sym2_eq hT hEq hv_bx (hsub_wb_bx (hT.self_mem_splitSide w b))
          · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hv_wb
              (hT.self_mem_splitSide w b)
        · have hv_bw : v ∈ hT.splitSide b w := by rw [← hT.compl_splitSide hbw.symm]; exact hv_wb
          refine ⟨0, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
          simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl
          · exact same_side_of_sym2_eq hT hEq hv_bx (hT.self_mem_splitSide b x)
          · exact same_side_of_sym2_eq hT hEq hv_bw (hT.self_mem_splitSide b w)
    · have h0t : T'.Reachable b t :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A], ht_ne_b.symm⟩)
      have h01 : T'.Reachable b x := h0t.trans ((hreach_x t ht_xb).mono hdel_le)
      have h12 : T'.Reachable x w :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A], hwx.symm⟩)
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
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hbx
  have hdeg : ∀ v : V, T'.degree v =
      T.degree v - ((if v ∈ s(b, x) then 1 else 0) + (if v ∈ s(b, w) then 1 else 0)) +
        ((if v ∈ s(b, t) then 1 else 0) + (if v ∈ s(x, w) then 1 else 0)) := by
    intro v
    rw [degree_swapEdges hDT hAT hAdiag v,
      card_filter_pair_mem hD_ne, card_filter_pair_mem hA_ne]
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, hdeg t]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(b, x) := by simp [Sym2.mem_iff, ht_ne_b, ht_ne_x]
    have h2 : t ∉ s(b, w) := by simp [Sym2.mem_iff, ht_ne_b, ht_ne_w]
    have h3 : t ∉ s(x, w) := by simp [Sym2.mem_iff, ht_ne_x, ht_ne_w]
    simp [hdt, h1, h2, h3]
  have hno_new : ∀ v : V, T'.IsLeaf v → T.IsLeaf v := by
    intro v hv
    by_contra hv_notL
    have hdv_ge2 : 2 ≤ T.degree v := two_le_degree_of_not_isLeaf hT hcardV hv_notL
    rw [isLeaf_iff_degree_eq_one, hdeg v] at hv
    by_cases hvb : v = b
    · subst v
      have hdb : 3 ≤ T.degree b := isBranchVertex_iff_three_le_degree.mp hb
      simp only [Sym2.mem_mk_left, ↓reduceIte] at hv
      split_ifs at hv <;> omega
    · by_cases hvx : v = x
      · subst v
        have h2 : x ∉ s(b, w) := by simp [Sym2.mem_iff, hbx.ne', hwx.symm]
        simp only [Sym2.mem_mk_right, Sym2.mem_mk_left, h2, ↓reduceIte] at hv
        split_ifs at hv <;> omega
      · by_cases hvw : v = w
        · subst v
          have h1 : w ∉ s(b, x) := by simp [Sym2.mem_iff, hbw.ne', hwx]
          simp only [h1, Sym2.mem_mk_right, ↓reduceIte] at hv
          split_ifs at hv <;> omega
        · have h1 : v ∉ s(b, x) := by simp [Sym2.mem_iff, hvb, hvx]
          have h2 : v ∉ s(b, w) := by simp [Sym2.mem_iff, hvb, hvw]
          simp only [h1, h2, ↓reduceIte] at hv
          split_ifs at hv <;> omega
  have hlt := card_leafFinset_lt_of_lose_one_gain_none ht ht' hno_new
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

/-- Step 4b swap contradiction: if `G.Adj y bs`, swapping `{s(b, y), s(b, bs), s(x, xp)}` with
`{s(b, t), s(s, xp), s(y, bs)}` loses both leaves `s, t` and creates at most one new leaf `x`,
contradicting `(C1)`. -/
private theorem claim6_step4b_contradiction [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hopt : OptimalSpanningTree G T) {b x xp y bs s t : V}
    (hb : T.IsBranchVertex b) (hbx : T.Adj b x) (hxxp : T.Adj x xp)
    (hby : T.Adj b y) (hb_bs : T.Adj b bs)
    (hy_ne_x : y ≠ x) (hbs_ne_x : bs ≠ x) (hy_ne_bs : y ≠ bs) (ht_ne_xp : t ≠ xp)
    (hsub_bx_xxp : hT.splitSide b x ⊆ hT.splitSide x xp)
    (hsub_xpx_xb : hT.splitSide xp x ⊆ hT.splitSide x b)
    (hs : T.IsLeaf s) (ht : T.IsLeaf t)
    (hs_bsb : s ∈ hT.splitSide bs b) (ht_xpx : t ∈ hT.splitSide xp x)
    (hG_tb : G.Adj t b) (hG_sxp : G.Adj s xp) (hG_ybs : G.Adj y bs) : False := by
  classical
  rw [optimalSpanningTree_def] at hopt
  obtain ⟨_, hTG, hC1, _⟩ := hopt
  have hsub_yb_bx : hT.splitSide y b ⊆ hT.splitSide b x :=
    splitSide_subset_of_mem_splitSide hT hbx hby
      (hT.mem_splitSide_of_adj_ne hby hbx hy_ne_x.symm)
      (hT.mem_splitSide_of_adj_ne hbx hby hy_ne_x)
  have hsub_bsb_bx : hT.splitSide bs b ⊆ hT.splitSide b x :=
    splitSide_subset_of_mem_splitSide hT hbx hb_bs
      (hT.mem_splitSide_of_adj_ne hb_bs hbx hbs_ne_x.symm)
      (hT.mem_splitSide_of_adj_ne hbx hb_bs hbs_ne_x)
  have hsub_yb_bbs : hT.splitSide y b ⊆ hT.splitSide b bs :=
    splitSide_subset_of_mem_splitSide hT hb_bs hby
      (hT.mem_splitSide_of_adj_ne hby hb_bs hy_ne_bs.symm)
      (hT.mem_splitSide_of_adj_ne hb_bs hby hy_ne_bs)
  have hsub_bsb_by : hT.splitSide bs b ⊆ hT.splitSide b y :=
    splitSide_subset_of_mem_splitSide hT hby hb_bs
      (hT.mem_splitSide_of_adj_ne hb_bs hby hy_ne_bs)
      (hT.mem_splitSide_of_adj_ne hby hb_bs hy_ne_bs.symm)
  have hsub_xb_by : hT.splitSide x b ⊆ hT.splitSide b y :=
    splitSide_subset_of_mem_splitSide hT hby hbx
      (hT.mem_splitSide_of_adj_ne hbx hby hy_ne_x)
      (hT.mem_splitSide_of_adj_ne hby hbx hy_ne_x.symm)
  have hsub_xb_bbs : hT.splitSide x b ⊆ hT.splitSide b bs :=
    splitSide_subset_of_mem_splitSide hT hb_bs hbx
      (hT.mem_splitSide_of_adj_ne hbx hb_bs hbs_ne_x)
      (hT.mem_splitSide_of_adj_ne hb_bs hbx hbs_ne_x.symm)
  have hs_bx : s ∈ hT.splitSide b x := hsub_bsb_bx hs_bsb
  have ht_xb : t ∈ hT.splitSide x b := hsub_xpx_xb ht_xpx
  have hxp_xb : xp ∈ hT.splitSide x b := hsub_xpx_xb (hT.self_mem_splitSide xp x)
  have hst : s ≠ t := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hbx) hs_bx (h ▸ ht_xb)
  have hsb : s ≠ b := fun h ↦ hb.not_isLeaf (h ▸ hs)
  have hs_ne_y : s ≠ y := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hb_bs)
      (hsub_yb_bbs (hT.self_mem_splitSide y b)) (h ▸ hs_bsb)
  have hs_ne_x : s ≠ x := fun h ↦
    hT.notMem_splitSide_of_adj hbx (h ▸ hs_bx)
  have hs_ne_xp : s ≠ xp := hG_sxp.ne
  have ht_ne_b : t ≠ b := hG_tb.ne
  have ht_ne_x : t ≠ x := fun h ↦ hT.notMem_splitSide_of_adj hxxp.symm (h ▸ ht_xpx)
  have ht_ne_y : t ≠ y := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hbx)
      (hsub_yb_bx (hT.self_mem_splitSide y b)) (h ▸ ht_xb)
  have ht_ne_bs : t ≠ bs := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hbx)
      (hsub_bsb_bx (hT.self_mem_splitSide bs b)) (h ▸ ht_xb)
  have hb_ne_xp : b ≠ xp := fun h ↦ hT.notMem_splitSide_of_adj hbx.symm (h ▸ hxp_xb)
  have hy_ne_xp : y ≠ xp := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hbx)
      (hsub_yb_bx (hT.self_mem_splitSide y b)) (h ▸ hxp_xb)
  have hbs_ne_xp : bs ≠ xp := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_splitSide hbx)
      (hsub_bsb_bx (hT.self_mem_splitSide bs b)) (h ▸ hxp_xb)
  have hD12 : s(b, y) ≠ s(b, bs) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hy_ne_bs h1
    · exact hb_bs.ne h1
  have hD13 : s(b, y) ≠ s(x, xp) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b y) with h1 | h1
    · exact hbx.ne h1
    · exact hb_ne_xp h1
  have hD23 : s(b, bs) ≠ s(x, xp) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b bs) with h1 | h1
    · exact hbx.ne h1
    · exact hb_ne_xp h1
  have hA12 : s(b, t) ≠ s(s, xp) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b t) with h1 | h1
    · exact hsb.symm h1
    · exact hb_ne_xp h1
  have hA13 : s(b, t) ≠ s(y, bs) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left b t) with h1 | h1
    · exact hby.ne h1
    · exact hb_bs.ne h1
  have hA23 : s(s, xp) ≠ s(y, bs) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right s xp) with h1 | h1
    · exact hy_ne_xp.symm h1
    · exact hbs_ne_xp.symm h1
  have hnot_Tbt : ¬ T.Adj b t := fun hTbt ↦
    ht_ne_x (hT.eq_endpoints_of_adj_of_mem_splitSide hbx hTbt
      (hT.self_mem_splitSide b x) ht_xb).2
  have hnot_Tsxp : ¬ T.Adj s xp := fun hTsxp ↦
    hsb (hT.eq_endpoints_of_adj_of_mem_splitSide hbx hTsxp hs_bx hxp_xb).1
  have hnot_Tybs : ¬ T.Adj y bs := fun hTybs ↦
    hb_bs.ne' (hT.eq_endpoints_of_adj_of_mem_splitSide hby.symm hTybs
      (hT.self_mem_splitSide y b) (hsub_bsb_by (hT.self_mem_splitSide bs b))).2
  let D : Finset (Sym2 V) := {s(b, y), s(b, bs), s(x, xp)}
  let A : Finset (Sym2 V) := {s(b, t), s(s, xp), s(y, bs)}
  let T' := swapEdges T D A
  have hDT : ∀ e ∈ D, e ∈ T.edgeSet := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hby
    · exact hb_bs
    · exact hxxp
  have hAT : ∀ e ∈ A, e ∉ T.edgeSet := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hnot_Tbt
    · exact hnot_Tsxp
    · exact hnot_Tybs
  have hAdiag : ∀ e ∈ A, ¬ e.IsDiag := by
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
    · exact ht_ne_b.symm
    · exact hs_ne_xp
    · exact hy_ne_bs
  have hD_card : D.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hD12, hD13]), Finset.card_pair hD23]
  have hA_card : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hA12, hA13]), Finset.card_pair hA23]
  have hT'_le : T' ≤ G := swapEdges_le hTG fun e he ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hG_tb.symm
    · exact hG_sxp
    · exact hG_ybs
  have hreach_bs : ∀ w : V, w ∈ hT.splitSide bs b →
      (T.deleteEdges (D : Set (Sym2 V))).Reachable w bs := by
    intro w hw_bsb
    refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact same_side_of_sym2_eq hT hEq (hsub_bsb_by hw_bsb)
        (hsub_bsb_by (hT.self_mem_splitSide bs b))
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hw_bsb
        (hT.self_mem_splitSide bs b)
    · exact same_side_of_sym2_eq hT hEq (hsub_bx_xxp (hsub_bsb_bx hw_bsb))
        (hsub_bx_xxp (hsub_bsb_bx (hT.self_mem_splitSide bs b)))
  have hreach_xp : ∀ w : V, w ∈ hT.splitSide xp x →
      (T.deleteEdges (D : Set (Sym2 V))).Reachable w xp := by
    intro w hw_xpx
    refine reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_
    simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact same_side_of_sym2_eq hT hEq (hsub_xb_by (hsub_xpx_xb hw_xpx)) (hsub_xb_by hxp_xb)
    · exact same_side_of_sym2_eq hT hEq (hsub_xb_bbs (hsub_xpx_xb hw_xpx)) (hsub_xb_bbs hxp_xb)
    · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hw_xpx
        (hT.self_mem_splitSide xp x)
  have hT'_conn : T'.Connected := by
    have hdel_le : T.deleteEdges (D : Set (Sym2 V)) ≤ T' := fun u v huv ↦ by
      rw [swapEdges_adj]; exact Or.inl ⟨huv.1, fun hm ↦ huv.2 ⟨hm, huv.1.ne⟩⟩
    refine connected_swapEdges_of_reps (rep := ![b, y, bs, xp]) (fun w ↦ ?_) (fun i j ↦ ?_)
    · by_cases hw_yb : w ∈ hT.splitSide y b
      · refine ⟨1, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
        simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl
        · exact same_side_of_sym2_eq hT (Sym2.eq_swap.trans hEq) hw_yb
            (hT.self_mem_splitSide y b)
        · exact same_side_of_sym2_eq hT hEq (hsub_yb_bbs hw_yb)
            (hsub_yb_bbs (hT.self_mem_splitSide y b))
        · exact same_side_of_sym2_eq hT hEq (hsub_bx_xxp (hsub_yb_bx hw_yb))
            (hsub_bx_xxp (hsub_yb_bx (hT.self_mem_splitSide y b)))
      · by_cases hw_bsb : w ∈ hT.splitSide bs b
        · exact ⟨2, hreach_bs w hw_bsb⟩
        · by_cases hw_xpx : w ∈ hT.splitSide xp x
          · exact ⟨3, hreach_xp w hw_xpx⟩
          · have hw_by : w ∈ hT.splitSide b y := by rw [← hT.compl_splitSide hby.symm]; exact hw_yb
            have hw_bbs : w ∈ hT.splitSide b bs := by
              rw [← hT.compl_splitSide hb_bs.symm]; exact hw_bsb
            have hw_xxp : w ∈ hT.splitSide x xp := by
              rw [← hT.compl_splitSide hxxp.symm]; exact hw_xpx
            refine ⟨0, reachable_deleteEdges_of_forall_same_side hT fun e he a d hEq _ ↦ ?_⟩
            simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at he
            rcases he with rfl | rfl | rfl
            · exact same_side_of_sym2_eq hT hEq hw_by (hT.self_mem_splitSide b y)
            · exact same_side_of_sym2_eq hT hEq hw_bbs (hT.self_mem_splitSide b bs)
            · exact same_side_of_sym2_eq hT hEq hw_xxp
                (hsub_bx_xxp (hT.self_mem_splitSide b x))
    · have h0t : T'.Reachable b t :=
        Adj.reachable (by rw [swapEdges_adj]; exact Or.inr ⟨by simp [A], ht_ne_b.symm⟩)
      have h03 : T'.Reachable b xp := h0t.trans ((hreach_xp t ht_xpx).mono hdel_le)
      have h3s : T'.Reachable xp s :=
        Adj.reachable (by
          rw [swapEdges_adj]; exact Or.inr ⟨by simp [A, Sym2.eq_swap], hs_ne_xp.symm⟩)
      have h32 : T'.Reachable xp bs := h3s.trans ((hreach_bs s hs_bsb).mono hdel_le)
      have h21 : T'.Reachable bs y :=
        Adj.reachable (by
          rw [swapEdges_adj]; exact Or.inr ⟨by simp [A, Sym2.eq_swap], hy_ne_bs.symm⟩)
      have h02 : T'.Reachable b bs := h03.trans h32
      have h01 : T'.Reachable b y := h02.trans h21
      have h31 : T'.Reachable xp y := h32.trans h21
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01
      · exact h02
      · exact h03
      · exact h01.symm
      · exact Reachable.refl _
      · exact h21.symm
      · exact h31.symm
      · exact h02.symm
      · exact h21
      · exact Reachable.refl _
      · exact h32.symm
      · exact h03.symm
      · exact h31
      · exact h32
      · exact Reachable.refl _
  have hT'_tree : T'.IsTree :=
    isTree_swapEdges_of_connected hT hDT hAT hAdiag (by rw [hD_card, hA_card]) hT'_conn
  have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hbx
  have hdeg : ∀ v : V, T'.degree v =
      T.degree v -
        ((if v ∈ s(b, y) then 1 else 0) + (if v ∈ s(b, bs) then 1 else 0) +
          (if v ∈ s(x, xp) then 1 else 0)) +
        ((if v ∈ s(b, t) then 1 else 0) + (if v ∈ s(s, xp) then 1 else 0) +
          (if v ∈ s(y, bs) then 1 else 0)) := by
    intro v
    rw [degree_swapEdges hDT hAT hAdiag v,
      card_filter_triple_mem hD12 hD13 hD23, card_filter_triple_mem hA12 hA13 hA23]
  have ht' : ¬ T'.IsLeaf t := by
    rw [isLeaf_iff_degree_eq_one, hdeg t]
    have hdt : T.degree t = 1 := isLeaf_iff_degree_eq_one.mp ht
    have h1 : t ∉ s(b, y) := by simp [Sym2.mem_iff, ht_ne_b, ht_ne_y]
    have h2 : t ∉ s(b, bs) := by simp [Sym2.mem_iff, ht_ne_b, ht_ne_bs]
    have h3 : t ∉ s(x, xp) := by simp [Sym2.mem_iff, ht_ne_x, ht_ne_xp]
    have h4 : t ∉ s(s, xp) := by simp [Sym2.mem_iff, hst.symm, ht_ne_xp]
    have h5 : t ∉ s(y, bs) := by simp [Sym2.mem_iff, ht_ne_y, ht_ne_bs]
    simp [hdt, h1, h2, h3, h4, h5]
  have hs' : ¬ T'.IsLeaf s := by
    rw [isLeaf_iff_degree_eq_one, hdeg s]
    have hds : T.degree s = 1 := isLeaf_iff_degree_eq_one.mp hs
    have h1 : s ∉ s(b, y) := by simp [Sym2.mem_iff, hsb, hs_ne_y]
    have h3 : s ∉ s(x, xp) := by simp [Sym2.mem_iff, hs_ne_x, hs_ne_xp]
    have h4 : s ∉ s(b, t) := by simp [Sym2.mem_iff, hsb, hst]
    by_cases hsbs : s = bs
    · subst hsbs
      simp [hds, h1, h3, h4]
    · have h2 : s ∉ s(b, bs) := by simp [Sym2.mem_iff, hsb, hsbs]
      have h5 : s ∉ s(y, bs) := by simp [Sym2.mem_iff, hs_ne_y, hsbs]
      simp [hds, h1, h2, h3, h4, h5]
  have hnew : ∀ v : V, T'.IsLeaf v → T.IsLeaf v ∨ v = x := by
    intro v hv
    by_cases hvx : v = x
    · exact Or.inr hvx
    · left
      by_contra hv_notL
      have hdv_ge2 : 2 ≤ T.degree v := two_le_degree_of_not_isLeaf hT hcardV hv_notL
      rw [isLeaf_iff_degree_eq_one, hdeg v] at hv
      by_cases hvb : v = b
      · subst v
        have hdb : 3 ≤ T.degree b := isBranchVertex_iff_three_le_degree.mp hb
        have h3 : b ∉ s(x, xp) := by simp [Sym2.mem_iff, hbx.ne, hb_ne_xp]
        simp only [Sym2.mem_mk_left, h3, ↓reduceIte] at hv
        split_ifs at hv <;> omega
      · by_cases hvy : v = y
        · subst v
          have h2 : y ∉ s(b, bs) := by simp [Sym2.mem_iff, hby.ne', hy_ne_bs]
          have h3 : y ∉ s(x, xp) := by simp [Sym2.mem_iff, hy_ne_x, hy_ne_xp]
          simp only [Sym2.mem_mk_right, Sym2.mem_mk_left, h2, h3, ↓reduceIte] at hv
          split_ifs at hv <;> omega
        · by_cases hvbs : v = bs
          · subst v
            have h1 : bs ∉ s(b, y) := by simp [Sym2.mem_iff, hb_bs.ne', hy_ne_bs.symm]
            have h3 : bs ∉ s(x, xp) := by simp [Sym2.mem_iff, hbs_ne_x, hbs_ne_xp]
            simp only [h1, Sym2.mem_mk_right, h3, ↓reduceIte] at hv
            split_ifs at hv <;> omega
          · by_cases hvxp : v = xp
            · subst v
              have h1 : xp ∉ s(b, y) := by simp [Sym2.mem_iff, hb_ne_xp.symm, hy_ne_xp.symm]
              have h2 : xp ∉ s(b, bs) := by simp [Sym2.mem_iff, hb_ne_xp.symm, hbs_ne_xp.symm]
              simp only [h1, h2, Sym2.mem_mk_right, ↓reduceIte] at hv
              split_ifs at hv <;> omega
            · have h1 : v ∉ s(b, y) := by simp [Sym2.mem_iff, hvb, hvy]
              have h2 : v ∉ s(b, bs) := by simp [Sym2.mem_iff, hvb, hvbs]
              have h3 : v ∉ s(x, xp) := by simp [Sym2.mem_iff, hvx, hvxp]
              simp only [h1, h2, h3, ↓reduceIte] at hv
              split_ifs at hv <;> omega
  have hlt := card_leafFinset_lt_of_lose_two_gain_at_most_one hst hs ht hs' ht' hnew
  exact absurd (hC1 T' hT'_le hT'_tree) (not_le_of_gt hlt)

end SwapSteps

/-! ### 3. Main Theorem -/

section MainClaim

/-- **Claim 4.6 (`claim16`)**: for any two distinct branch vertices `b, r` of an optimal spanning
tree `T` of a $K_{1,4}$-free graph `G` whose unique tree path `P_T[b, r]` contains no internal
branch vertices, there exists an edge `e` on `P_T[b, r]` having no oblique neighbor in `L(T)`. -/
theorem claim6_exists_edge_no_oblique_neighbor [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hG4 : IsStarFree G 4) (hopt : OptimalSpanningTree G T)
    {b r : V} (hbr_ne : b ≠ r) (hb : T.IsBranchVertex b) (hr : T.IsBranchVertex r)
    (hbr : ∀ w ∈ (hT.uniquePath b r).support, T.IsBranchVertex w → w = b ∨ w = r) :
    ∃ (e : Sym2 V) (he : e ∈ T.edgeSet),
      e ∈ (hT.uniquePath b r).edges ∧
      ∀ s : V, T.IsLeaf s → ¬ IsObliqueNeighbor G T hT e he s := by
  classical
  by_cases hbr_adj : T.Adj b r
  · have hbr_mem : s(b, r) ∈ T.edgeSet := hbr_adj
    refine ⟨s(b, r), hbr_mem, edge_mem_uniquePath_of_splitSide hT hbr_adj
      (hT.self_mem_splitSide b r) (hT.self_mem_splitSide r b), fun s hs hobl ↦ ?_⟩
    rw [isObliqueNeighbor_iff] at hobl
    by_cases hs_br : s ∈ hT.splitSide b r
    · rw [farEndpoint_eq_of_mem_splitSide hT hbr_mem rfl hs_br] at hobl
      exact claim2_not_adj_neighbor_of_branch hT hopt hb hbr_adj hs
        ((mem_splitSide_iff_mem_uniquePath hT).mp hs_br) hobl
    · have hs_rb : s ∈ hT.splitSide r b := by rw [← hT.compl_splitSide hbr_adj]; exact hs_br
      rw [farEndpoint_eq_of_mem_splitSide hT hbr_mem Sym2.eq_swap hs_rb] at hobl
      exact claim2_not_adj_neighbor_of_branch hT hopt hr hbr_adj.symm hs
        ((mem_splitSide_iff_mem_uniquePath hT).mp hs_rb) hobl
  · have hopt_copy := hopt
    rw [optimalSpanningTree_def] at hopt_copy
    obtain ⟨_, hTG, _, _⟩ := hopt_copy
    let x := firstNeighbor hT b r
    have hbx : T.Adj b x := firstNeighbor_adj hT hbr_ne
    have hbx_mem : s(b, x) ∈ T.edgeSet := hbx
    have hx_br : x ∈ (hT.uniquePath b r).support := firstNeighbor_mem_support hT hbr_ne
    have hxb : x ≠ b := hbx.ne'
    have hxr : x ≠ r := fun h ↦ hbr_adj (h ▸ hbx)
    let xp := firstNeighbor hT x r
    have hxxp : T.Adj x xp := firstNeighbor_adj hT hxr
    have hxxp_mem : s(x, xp) ∈ T.edgeSet := hxxp
    have hxp_br : xp ∈ (hT.uniquePath b r).support :=
      mem_support_of_mem_uniquePath_right hT hx_br (firstNeighbor_mem_support hT hxr)
    have hr_xb : r ∈ hT.splitSide x b := mem_splitSide_firstNeighbor hT hbr_ne
    have hr_xpx : r ∈ hT.splitSide xp x := mem_splitSide_firstNeighbor hT hxr
    have hxp_xb : xp ∈ hT.splitSide x b :=
      mem_splitSide_of_mem_uniquePath hT hbx.symm (hT.self_mem_splitSide x b) hr_xb
        (firstNeighbor_mem_support hT hxr)
    have hb_ne_xp : b ≠ xp := fun h ↦ hT.notMem_splitSide_of_adj hbx.symm (h ▸ hxp_xb)
    have hfn_xb : firstNeighbor hT x b = b :=
      (firstNeighbor_eq_iff hT hxb).mpr ⟨hbx.symm, Walk.end_mem_support _⟩
    have hcardV : 2 ≤ Fintype.card V := two_le_card_of_adj hbx
    have hdeg_x : T.degree x = 2 := by
      have hnotB : ¬ T.IsBranchVertex x := fun h ↦ by
        rcases hbr x hx_br h with hx1 | hx2
        · exact hxb hx1
        · exact hxr hx2
      have hlt3 : T.degree x < 3 := by
        by_contra hge; exact hnotB (isBranchVertex_iff_three_le_degree.mpr (by omega))
      have hne1 : T.degree x ≠ 1 := fun h ↦
        not_isLeaf_of_mem_uniquePath_internal hT hx_br hxb hxr (isLeaf_iff_degree_eq_one.mpr h)
      have hge1 : 1 ≤ T.degree x := hT.one_le_degree hcardV x
      omega
    have hNx_fin : T.neighborFinset x = {b, xp} := by
      refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [mem_neighborFinset]
        rcases hu with rfl | rfl
        · exact hbx.symm
        · exact hxxp
      · rw [T.card_neighborFinset_eq_degree, hdeg_x, Finset.card_pair hb_ne_xp]
    have hNx : ∀ u : V, T.Adj x u → u = b ∨ u = xp := fun u hu ↦ by
      have hm : u ∈ ({b, xp} : Finset V) := by rw [← hNx_fin, mem_neighborFinset]; exact hu
      simpa using hm
    have hsplit_x : ∀ w : V, w ≠ x → w ∈ hT.splitSide b x ∨ w ∈ hT.splitSide xp x := by
      intro w hwx
      rcases hNx (firstNeighbor hT x w) (firstNeighbor_adj hT hwx.symm) with h | h
      · exact Or.inl (h ▸ mem_splitSide_firstNeighbor hT hwx.symm)
      · exact Or.inr (h ▸ mem_splitSide_firstNeighbor hT hwx.symm)
    have hsub_bx_xxp : hT.splitSide b x ⊆ hT.splitSide x xp :=
      splitSide_subset_of_mem_splitSide hT hxxp hbx.symm
        (hT.mem_splitSide_of_adj_ne hbx.symm hxxp hb_ne_xp.symm)
        (hT.mem_splitSide_of_adj_ne hxxp hbx.symm hb_ne_xp)
    have hsub_xpx_xb : hT.splitSide xp x ⊆ hT.splitSide x b :=
      splitSide_subset_of_mem_splitSide hT hbx.symm hxxp
        (hT.mem_splitSide_of_adj_ne hxxp hbx.symm hb_ne_xp)
        (hT.mem_splitSide_of_adj_ne hbx.symm hxxp hb_ne_xp.symm)
    have he_mem : s(b, x) ∈ (hT.uniquePath b r).edges :=
      edge_mem_uniquePath_of_splitSide hT hbx (hT.self_mem_splitSide b x) hr_xb
    have hf_mem : s(x, xp) ∈ (hT.uniquePath b r).edges :=
      edge_mem_uniquePath_of_splitSide hT hxxp
        (hsub_bx_xxp (hT.self_mem_splitSide b x)) hr_xpx
    by_contra hno
    push Not at hno
    obtain ⟨t, ht, hobl_t⟩ := hno s(b, x) hbx_mem he_mem
    obtain ⟨s, hs, hobl_s⟩ := hno s(x, xp) hxxp_mem hf_mem
    rw [isObliqueNeighbor_iff] at hobl_t hobl_s
    -- Step 1: `t ∈ splitSide xp x` and `G.Adj t b`
    have ht_not_bx : t ∉ hT.splitSide b x := by
      intro ht_bx
      rw [farEndpoint_eq_of_mem_splitSide hT hbx_mem rfl ht_bx] at hobl_t
      exact claim2_not_adj_neighbor_of_branch hT hopt hb hbx ht
        ((mem_splitSide_iff_mem_uniquePath hT).mp ht_bx) hobl_t
    have ht_xb : t ∈ hT.splitSide x b := by rw [← hT.compl_splitSide hbx]; exact ht_not_bx
    have hG_tb : G.Adj t b := by
      rwa [farEndpoint_eq_of_mem_splitSide hT hbx_mem Sym2.eq_swap ht_xb] at hobl_t
    have ht_ne_x : t ≠ x := fun h ↦
      not_isLeaf_of_mem_uniquePath_internal hT hx_br hxb hxr (h ▸ ht)
    have ht_ne_xp : t ≠ xp := fun h ↦
      notMem_uniquePath_of_isLeaf_of_branches hT hb hr ht (h ▸ hxp_br)
    have ht_xpx : t ∈ hT.splitSide xp x :=
      (hsplit_x t ht_ne_x).resolve_left ht_not_bx
    -- Step 2: `s ∈ splitSide b x` and `G.Adj s xp`
    have hs_not_xpx : s ∉ hT.splitSide xp x := by
      intro hs_xpx
      rw [farEndpoint_eq_of_mem_splitSide hT hxxp_mem Sym2.eq_swap hs_xpx] at hobl_s
      have hst : s ≠ t := by
        intro heq
        have hG_tx : G.Adj t x := heq ▸ hobl_s
        have hnot := claim3_not_adj_pred_on_branch_path hT hopt hb hr hbr ht hx_br hxb hG_tx
        rw [hfn_xb] at hnot
        exact hnot hG_tb
      exact claim6_step2_contradiction hT hopt hb hr hbx hxxp hxp_br hNx hr_xpx hsub_xpx_xb
        hs ht hst hs_xpx ht_xpx hG_tb hobl_s
    have hs_xxp : s ∈ hT.splitSide x xp := by
      rw [← hT.compl_splitSide hxxp.symm]; exact hs_not_xpx
    have hG_sxp : G.Adj s xp := by
      rwa [farEndpoint_eq_of_mem_splitSide hT hxxp_mem rfl hs_xxp] at hobl_s
    have hs_ne_x : s ≠ x := fun h ↦
      not_isLeaf_of_mem_uniquePath_internal hT hx_br hxb hxr (h ▸ hs)
    have hs_bx : s ∈ hT.splitSide b x :=
      (hsplit_x s hs_ne_x).resolve_right hs_not_xpx
    -- Step 3: apply `K_{1,4}`-freeness to `b` and its four neighbors `x, bs, y, t`
    have hsb : s ≠ b := fun h ↦ hb.not_isLeaf (h ▸ hs)
    let bs := firstNeighbor hT b s
    have hb_bs : T.Adj b bs := firstNeighbor_adj hT hsb.symm
    have hs_bsb : s ∈ hT.splitSide bs b := mem_splitSide_firstNeighbor hT hsb.symm
    have hbs_ne_x : bs ≠ x := by
      intro h
      have hx_bs : x ∈ (hT.uniquePath b s).support := h ▸ firstNeighbor_mem_support hT hsb.symm
      exact (mem_splitSide_iff_notMem_uniquePath hT hbx).mp hs_bx (mem_uniquePath_symm hT hx_bs)
    have hy_ex : ∃ y : V, T.Adj b y ∧ y ≠ x ∧ y ≠ bs := by
      have hcard_b : 3 ≤ (T.neighborFinset b).card := by
        rw [T.card_neighborFinset_eq_degree]
        exact isBranchVertex_iff_three_le_degree.mp hb
      have hne_sdiff : (T.neighborFinset b \ {x, bs}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : T.neighborFinset b ⊆ {x, bs} := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
        omega
      obtain ⟨y, hy⟩ := hne_sdiff
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hy
      exact ⟨y, hy.1, hy.2.1, hy.2.2⟩
    obtain ⟨y, hby, hy_ne_x, hy_ne_bs⟩ := hy_ex
    have hbs_bx : bs ∈ hT.splitSide b x := hT.mem_splitSide_of_adj_ne hbx hb_bs hbs_ne_x
    have hy_bx : y ∈ hT.splitSide b x := hT.mem_splitSide_of_adj_ne hbx hby hy_ne_x
    have hbs_ne_t : bs ≠ t := fun h ↦
      Set.disjoint_left.mp (hT.disjoint_splitSide hbx) hbs_bx (h ▸ ht_xb)
    have hy_ne_t : y ≠ t := fun h ↦
      Set.disjoint_left.mp (hT.disjoint_splitSide hbx) hy_bx (h ▸ ht_xb)
    have hnot_G_xt : ¬ G.Adj x t := fun hG_xt ↦ by
      have hnot := claim3_not_adj_pred_on_branch_path hT hopt hb hr hbr ht hx_br hxb hG_xt.symm
      rw [hfn_xb] at hnot
      exact hnot hG_tb
    have hnot_G_bst : ¬ G.Adj bs t := fun hG_bst ↦ by
      have hsub : hT.splitSide x b ⊆ hT.splitSide b bs :=
        splitSide_subset_of_mem_splitSide hT hb_bs hbx hbs_bx
          (hT.mem_splitSide_of_adj_ne hb_bs hbx hbs_ne_x.symm)
      exact claim2_not_adj_neighbor_of_branch hT hopt hb hb_bs ht
        ((mem_splitSide_iff_mem_uniquePath hT).mp (hsub ht_xb)) hG_bst.symm
    have hnot_G_yt : ¬ G.Adj y t := fun hG_yt ↦ by
      have hsub : hT.splitSide x b ⊆ hT.splitSide b y :=
        splitSide_subset_of_mem_splitSide hT hby hbx hy_bx
          (hT.mem_splitSide_of_adj_ne hby hbx hy_ne_x.symm)
      exact claim2_not_adj_neighbor_of_branch hT hopt hb hby ht
        ((mem_splitSide_iff_mem_uniquePath hT).mp (hsub ht_xb)) hG_yt.symm
    have h4 := exists_adj_of_isStarFree_four hG4 (hTG hbx) (hTG hb_bs) (hTG hby) hG_tb.symm
      hbs_ne_x.symm hy_ne_x.symm ht_ne_x.symm hy_ne_bs.symm hbs_ne_t hy_ne_t
    -- Step 4: resolve the three remaining adjacency cases
    rcases h4 with hG_xbs | hG_xy | hG_xt | hG_bsy | hG_bst | hG_yt
    · exact claim6_step4a_contradiction hT hopt hb hbx hb_bs hbs_ne_x ht ht_xb ht_ne_x hG_tb hG_xbs
    · exact claim6_step4a_contradiction hT hopt hb hbx hby hy_ne_x ht ht_xb ht_ne_x hG_tb hG_xy
    · exact hnot_G_xt hG_xt
    · exact claim6_step4b_contradiction hT hopt hb hbx hxxp hby hb_bs hy_ne_x hbs_ne_x hy_ne_bs
        ht_ne_xp hsub_bx_xxp hsub_xpx_xb hs ht hs_bsb ht_xpx hG_tb hG_sxp hG_bsy.symm
    · exact hnot_G_bst hG_bst
    · exact hnot_G_yt hG_yt

end MainClaim

end Papers.arxiv_2201_01043

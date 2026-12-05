module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Morteza Hasanvand,
"The existence of m-tree-connected (g,f+f'-m)-factors using (g,f)-factors and
m-tree-connected (m,f')-factors", arXiv:2205.06717 (v1),
https://arxiv.org/abs/2205.06717. Original paper copyright (c) 2022 Morteza Hasanvand,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2205_06717.Defs

/-!
# Matching--Tree Extension for Connected Factors in arXiv:2205.06717

This module formalizes Theorem 2.1 (, lines 206–315) of Morteza Hasanvand's
paper *The existence of $m$-tree-connected $(g, f + f' - m)$-factors using $(g, f)$-factors and
$m$-tree-connected $(m, f')$-factors* (`arXiv:2205.06717v1`).

Given a finite loopless multigraph `G`, a spanning subgraph `F ≤s G`, a matching `M` of `F`
selecting a unique edge from every nontrivial connected component of `F` incident to a non-cut
vertex of `F`, and a spanning tree `T` of `G`, we construct an admissible pair `(H, T₀)` minimizing
`|E(H)|` and secondarily maximizing `|E(H) ∩ M|` to prove that `F \ M` extends to a connected
spanning subgraph `H ≤s G` satisfying
$$d_F(v) \le d_H(v) \le d_T(v) + \max\{0, d_F(v) - 1\}$$
at every vertex $v \in V(G)$.

## Main declarations

* `Papers.arxiv_2205_06717.exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree`:
  extending `F \ M` via a spanning tree `T` to a connected spanning subgraph `H ≤s G` with
  `F.degree v ≤ H.degree v ≤ T.degree v + (F.degree v - 1)`.

## Source correspondence

* Section 2, Theorem 2.1 (, lines 206–315 of `arXiv:2205.06717v1`):
  `exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree`.

## Formalization notes

None.
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Papers.arxiv_2205_06717

/-! ### Private Helpers for Spanning Unions, Restricted Degrees, and Cut-Free Walks -/

section PrivateHelpers

variable {α : Type u} {β : Type v}

private theorem compatible_union_isSpanningSubgraph {G H₁ H₂ : Graph α β}
    (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G) :
    (Graph.Compatible.of_le_le h₁.le h₂.le).union ≤s G := by
  let hc := Graph.Compatible.of_le_le h₁.le h₂.le
  have hV : V(hc.union) = V(G) := by
    rw [hc.vertexSet_union, h₁.vertexSet_eq, h₂.vertexSet_eq, union_self]
  exact ⟨⟨hV.le, fun _ _ _ h ↦ (hc.union_isLink.mp h).elim (·.mono h₁.le) (·.mono h₂.le)⟩, hV⟩

private theorem left_isSpanningSubgraph_union {G H₁ H₂ : Graph α β}
    (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G) :
    H₁ ≤s (Graph.Compatible.of_le_le h₁.le h₂.le).union := by
  let hc := Graph.Compatible.of_le_le h₁.le h₂.le
  have hV : V(H₁) = V(hc.union) := by
    rw [hc.vertexSet_union, h₁.vertexSet_eq, h₂.vertexSet_eq, union_self]
  exact ⟨⟨hV.le, fun _ _ _ h ↦ hc.union_isLink.mpr (Or.inl h)⟩, hV⟩

private theorem right_isSpanningSubgraph_union {G H₁ H₂ : Graph α β}
    (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G) :
    H₂ ≤s (Graph.Compatible.of_le_le h₁.le h₂.le).union := by
  let hc := Graph.Compatible.of_le_le h₁.le h₂.le
  have hV : V(H₂) = V(hc.union) := by
    rw [hc.vertexSet_union, h₁.vertexSet_eq, h₂.vertexSet_eq, union_self]
  exact ⟨⟨hV.le, fun _ _ _ h ↦ hc.union_isLink.mpr (Or.inr h)⟩, hV⟩

private theorem degree_restrict_lt_of_inc_of_notMem {G₀ : Graph α β} [G₀.Loopless] [Finite E(G₀)]
    {EH : Set β} {e : β} {v : α} (hinc : G₀.Inc e v) (hne : e ∉ EH) :
    (G₀.restrict EH).degree v < G₀.degree v := by
  rw [G₀.degree_restrict EH v, G₀.degree_eq_ncard_incidenceSet v]
  exact ncard_lt_ncard ⟨inter_subset_left, fun hsub ↦ hne (hsub hinc).2⟩ (G₀.finite_incidenceSet v)

private theorem incidenceSet_subset_of_degree_restrict_eq {G₀ : Graph α β}
    [G₀.Loopless] [Finite E(G₀)] {EH : Set β} {v : α}
    (heq : (G₀.restrict EH).degree v = G₀.degree v) :
    G₀.incidenceSet v ⊆ EH := by
  rw [G₀.degree_restrict EH v, G₀.degree_eq_ncard_incidenceSet v] at heq
  have hinter : G₀.incidenceSet v ∩ EH = G₀.incidenceSet v :=
    eq_of_subset_of_ncard_le inter_subset_left heq.symm.le (G₀.finite_incidenceSet v)
  exact fun _ he ↦ (hinter ▸ he).2

private theorem notMem_edgeSet_of_disjoint_incidenceSet {G₀ T₀ F : Graph α β}
    (hT₀ : T₀ ≤ G₀) (hF : F ≤ G₀) {v : α} {e : β}
    (hdisj : Disjoint (T₀.incidenceSet v) (F.incidenceSet v)) (heT₀ : e ∈ T₀.incidenceSet v) :
    e ∉ E(F) := fun heF ↦
  disjoint_left.mp hdisj heT₀ ((hF.inc_congr heF).mpr (heT₀.mono hT₀))

private theorem walk_exists_isLink_not_and {K : Graph α β} {P : α → Prop} {z u : α}
    (p : K.Walk z u) (hz : ¬ P z) (hu : P u) :
    ∃ e a b, K.IsLink e a b ∧ ¬ P a ∧ P b := by
  induction p with
  | nil => exact (hz hu).elim
  | @cons z₁ z₂ _ e h _ ih =>
    by_cases hz₂ : P z₂
    · exact ⟨e, z₁, z₂, h, hz, hz₂⟩
    · exact ih hz₂ hu

private theorem reachable_deleteVerts_component_of_not_isCutVertex {F : Graph α β}
    (C : F.ConnectedComponent) {x y u : α} (hncut : ¬ F.IsCutVertex x)
    (hyC : y ∈ V(C.1)) (huC : u ∈ V(C.1)) (hyx : y ≠ x) (hux : u ≠ x) :
    (C.1.deleteVerts {x}).Reachable y u := by
  have hyu_del : (F.deleteVerts {x}).Reachable y u := by
    by_contra hnr
    exact hncut (Graph.isCutVertex_def.mpr
      ⟨y, u, hyx, hux, (C.property.connected.reachable hyC huC).mono C.property.le, hnr⟩)
  obtain ⟨hy_del, ⟨q⟩⟩ := Graph.reachable_def.mp hyu_del
  have hcl := C.property.isClosedSubgraph
  have hwalk : ∀ {a b : α}, (F.deleteVerts {x}).Walk a b →
      a ∈ V(C.1) → a ∈ V(F.deleteVerts {x}) → (C.1.deleteVerts {x}).Reachable a b := by
    intro a b p
    induction p with
    | @nil z =>
      intro hzC hz_del
      exact Graph.Reachable.refl (by
        rw [Graph.vertexSet_deleteVerts] at hz_del ⊢; exact ⟨hzC, hz_del.2⟩)
    | @cons a₁ a₂ _ e h _ ih =>
      intro haC _
      rw [Graph.deleteVerts_isLink] at h
      obtain ⟨hF_link, ha₁_nx, ha₂_nx⟩ := h
      obtain ⟨w, hwC⟩ := (hcl.inc_congr haC).mpr hF_link.inc_left
      have hwa₂ : w = a₂ :=
        (hwC.mono hcl.le).eq_and_eq_or_eq_and_eq hF_link |>.elim (·.2) fun h' ↦ h'.2.trans h'.1
      subst hwa₂
      exact ((Graph.deleteVerts_isLink C.1 {x}).mpr ⟨hwC, ha₁_nx, ha₂_nx⟩).reachable.trans
        (ih hwC.right_mem (by rw [Graph.vertexSet_deleteVerts]; exact ⟨hF_link.right_mem, ha₂_nx⟩))
  exact hwalk q hyC hy_del

/-! ### Admissible `(H, T₀)` Pairs and Degree-Bound Claims -/

private structure AdmPair (G₀ T F : Graph α β) (M : Set E(F)) (xSel : M → α)
    (EH ET₀ : Set β) : Prop where
  eh_sub : EH ⊆ E(G₀)
  et₀_sub : ET₀ ⊆ EH
  f_sdiff : E(F) \ (Subtype.val '' M) ⊆ EH
  t₀_span : (G₀.restrict ET₀).IsSpanningTree (G₀.restrict EH)
  disj_cond : ∀ v ∈ V(G₀),
    ((G₀.restrict EH).degree v = T.degree v + F.degree v ∨
      ∃ e : M, e.1.1 ∉ EH ∧ xSel e = v) →
      Disjoint ((G₀.restrict ET₀).incidenceSet v) (F.incidenceSet v)

private theorem AdmPair.edgeSet_restrict_et₀ {G₀ T F : Graph α β} {M : Set E(F)} {xSel : M → α}
    {EH ET₀ : Set β} (hadm : AdmPair G₀ T F M xSel EH ET₀) :
    E(G₀.restrict ET₀) = ET₀ := by
  rw [Graph.edgeSet_restrict, inter_eq_right.mpr (hadm.et₀_sub.trans hadm.eh_sub)]

private theorem isSpanningTree_restrict_of_isTree {G₀ : Graph α β} {ET₀' EH' : Set β}
    (hsub : ET₀' ⊆ EH') (htree : (G₀.restrict ET₀').IsTree) :
    (G₀.restrict ET₀').IsSpanningTree (G₀.restrict EH') :=
  (Graph.isSpanningTree_def _ _).mpr
    ⟨⟨G₀.restrict_mono_right hsub, by rw [Graph.vertexSet_restrict, Graph.vertexSet_restrict]⟩,
      htree⟩

private theorem AdmPair.disj_of_sub_incidenceSet {G₀ T F : Graph α β} [Finite E(G₀)]
    {M : Set E(F)} {xSel : M → α} {EH ET₀ EH' ET₀' : Set β}
    (hadm : AdmPair G₀ T F M xSel EH ET₀) (hG₀_le : ∀ w, G₀.degree w ≤ T.degree w + F.degree w)
    {z_del : β} (hz_not_F : z_del ∉ E(F))
    (hsub_EH : ∀ e : M, e.1.1 ≠ z_del → e.1.1 ∉ EH' → e.1.1 ∉ EH)
    {v : α} (hv : v ∈ V(G₀))
    (hdeg_le : (G₀.restrict EH').degree v ≤ (G₀.restrict EH).degree v)
    (hinc_ET₀ : (G₀.restrict ET₀').incidenceSet v ⊆ (G₀.restrict ET₀).incidenceSet v)
    (hcond' : (G₀.restrict EH').degree v = T.degree v + F.degree v ∨
      ∃ e : M, e.1.1 ∉ EH' ∧ xSel e = v) :
    Disjoint ((G₀.restrict ET₀').incidenceSet v) (F.incidenceSet v) := by
  refine (hadm.disj_cond v hv ?_).mono_left hinc_ET₀
  rcases hcond' with hdeg' | ⟨e, he_not', rfl⟩
  · have hv_le := (G₀.restrict_le (E₀ := EH)).degree_mono v
    have := hG₀_le v
    exact Or.inl (by omega)
  · exact Or.inr ⟨e, hsub_EH e (fun h ↦ hz_not_F (h ▸ e.1.2)) he_not', rfl⟩

private theorem admPair_init {G₀ T F : Graph α β} [Finite E(T)] [F.Loopless] [Finite E(F)]
    (hTF : T.Compatible F) (hG₀ : G₀ = hTF.union) (hT : T.IsTree)
    (hTG₀ : T ≤s G₀) (hFG₀ : F ≤s G₀) {M : Set E(F)} (xSel : M → α) :
    AdmPair G₀ T F M xSel E(G₀) E(T) := by
  refine ⟨Subset.rfl, hTG₀.le.edgeSet_mono, sdiff_subset.trans hFG₀.le.edgeSet_mono, ?_, ?_⟩
  · rw [hTG₀.restrict_edgeSet, Graph.IsSpanningSubgraph.rfl.restrict_edgeSet]
    exact (Graph.isSpanningTree_def T G₀).mpr ⟨hTG₀, hT⟩
  · intro v _ hcond
    rw [Graph.IsSpanningSubgraph.rfl.restrict_edgeSet] at hcond
    rw [hTG₀.restrict_edgeSet]
    rcases hcond with hdeg | ⟨e, he_not, _⟩
    · have hmod : G₀.degree v + (T ⊓ F).degree v = T.degree v + F.degree v :=
        hG₀ ▸ hTF.degree_union_add_degree_inf v
      have hinf_zero : (T ⊓ F).degree v = 0 := by omega
      rw [(T ⊓ F).degree_eq_ncard_incidenceSet v] at hinf_zero
      have hempty : (T ⊓ F).incidenceSet v = ∅ :=
        (ncard_eq_zero ((T ⊓ F).finite_incidenceSet v)).mp hinf_zero
      rw [hTF.incidenceSet_inf v] at hempty
      exact disjoint_iff_inter_eq_empty.mpr hempty
    · exact (he_not (hFG₀.le.edgeSet_mono e.1.2)).elim

private theorem deleteEdges_matching_le_restrict {G₀ F : Graph α β} (hFG₀ : F ≤s G₀)
    {M : Set E(F)} {EH : Set β} (hsub : E(F) \ (Subtype.val '' M) ⊆ EH) :
    F.deleteEdges (Subtype.val '' M) ≤ G₀.restrict EH :=
  ⟨by rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_restrict, hFG₀.vertexSet_eq],
    fun _ _ _ h ↦ by
      rw [Graph.deleteEdges_isLink] at h
      exact ⟨hsub ⟨h.1.edge_mem, h.2⟩, h.1.mono hFG₀.le⟩⟩

private theorem claim_a_subcase_all_eq {G₀ T F : Graph α β}
    [G₀.Loopless] [Finite E(G₀)]
    (hFG₀ : F ≤s G₀) (hG₀_le : ∀ w, G₀.degree w ≤ T.degree w + F.degree w)
    {M : Set E(F)} {xSel ySel : M → α} (hxy : ∀ e : M, F.IsLink e.1.1 (xSel e) (ySel e))
    {EH ET₀ : Set β} (hadm : AdmPair G₀ T F M xSel EH ET₀)
    (hmin : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → EH.ncard ≤ EH'.ncard)
    {C : F.ConnectedComponent} {e₀ : M} (he₀C : e₀.1.1 ∈ E(C.1))
    (hall : ∀ v ∈ V(C.1), (G₀.restrict EH).degree v = T.degree v + F.degree v) :
    False := by
  set x := xSel e₀
  set xy := e₀.1.1
  have hxF_inc : F.Inc xy x := (hxy e₀).inc_left
  have hxC : x ∈ V(C.1) := C.mem_vertexSet_of_mem_edgeSet_of_inc he₀C hxF_inc
  have hxG₀ : x ∈ V(G₀) := hFG₀.vertexSet_eq ▸ C.property.le.vertexSet_mono hxC
  have hx_eq : (G₀.restrict EH).degree x = T.degree x + F.degree x := hall x hxC
  have hxy_EH : xy ∈ EH :=
    incidenceSet_subset_of_degree_restrict_eq
      (le_antisymm ((G₀.restrict_le (E₀ := EH)).degree_mono x) (by have := hG₀_le x; omega))
      (hxF_inc.mono hFG₀.le)
  have hdisj_x := hadm.disj_cond x hxG₀ (Or.inl hx_eq)
  have hxy_not_ET₀ : xy ∉ ET₀ := fun hmem ↦
    disjoint_left.mp hdisj_x
      (Graph.incidenceSet_restrict G₀ ET₀ x ▸ ⟨hxF_inc.mono hFG₀.le, hmem⟩) hxF_inc
  set EH' := EH \ {xy}
  have hadm' : AdmPair G₀ T F M xSel EH' ET₀ := by
    refine ⟨sdiff_subset.trans hadm.eh_sub,
      subset_sdiff.mpr ⟨hadm.et₀_sub, disjoint_singleton_right.mpr hxy_not_ET₀⟩,
      subset_sdiff.mpr ⟨hadm.f_sdiff, disjoint_singleton_right.mpr fun h ↦ h.2 ⟨e₀.1, e₀.2, rfl⟩⟩,
      isSpanningTree_restrict_of_isTree
        (subset_sdiff.mpr ⟨hadm.et₀_sub, disjoint_singleton_right.mpr hxy_not_ET₀⟩)
        hadm.t₀_span.isTree, ?_⟩
    intro v hv hcond'
    rcases hcond' with hdeg' | ⟨e, he_not', rfl⟩
    · have hv_le := (G₀.restrict_le (E₀ := EH)).degree_mono v
      have hv_sdiff : (G₀.restrict EH').degree v ≤ (G₀.restrict EH).degree v :=
        (G₀.restrict_mono_right sdiff_subset).degree_mono v
      have := hG₀_le v
      exact hadm.disj_cond v hv (Or.inl (by omega))
    · by_cases heq_xy : e.1.1 = xy
      · have he_eq : e = e₀ := Subtype.ext (Subtype.ext heq_xy)
        subst he_eq; exact hdisj_x
      · exact hadm.disj_cond (xSel e) hv (Or.inr ⟨e, fun hmem ↦ he_not' ⟨hmem, heq_xy⟩, rfl⟩)
  have hcard : EH'.ncard + 1 = EH.ncard :=
    ncard_sdiff_singleton_add_one hxy_EH ((Set.toFinite E(G₀)).subset hadm.eh_sub)
  have hle := hmin EH' ET₀ hadm'
  omega

private theorem claim_a_subcase_exists_lt {G₀ T F : Graph α β}
    [G₀.Loopless] [Finite V(G₀)] [Finite E(G₀)] [F.Loopless]
    (hFG₀ : F ≤s G₀) (hG₀_le : ∀ w, G₀.degree w ≤ T.degree w + F.degree w)
    {M : Set E(F)}
    (hM_comp : ∀ C : F.ConnectedComponent, V(C.1).Nontrivial →
      ∃! e : E(F), e ∈ M ∧ e.1 ∈ E(C.1))
    {xSel ySel : M → α} (hxy : ∀ e : M, F.IsLink e.1.1 (xSel e) (ySel e))
    (hx_ncut : ∀ e : M, ¬ F.IsCutVertex (xSel e))
    {EH ET₀ : Set β} (hadm : AdmPair G₀ T F M xSel EH ET₀)
    (hmin : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → EH.ncard ≤ EH'.ncard)
    {C : F.ConnectedComponent} (hCnt : V(C.1).Nontrivial) {u w : α}
    (huC : u ∈ V(C.1)) (hwC : w ∈ V(C.1))
    (hu_eq : (G₀.restrict EH).degree u = T.degree u + F.degree u)
    (hw_ne : (G₀.restrict EH).degree w ≠ T.degree w + F.degree w)
    {e₀ : M} (he₀C : e₀.1.1 ∈ E(C.1)) :
    False := by
  set x := xSel e₀
  set y := ySel e₀
  set xy := e₀.1.1
  let P : α → Prop := fun v ↦ (G₀.restrict EH).degree v = T.degree v + F.degree v
  have hex_ab : ∃ f a b, C.1.IsLink f a b ∧ ¬ P a ∧ P b ∧ (xy ∉ EH → a ≠ x ∧ b ≠ x) := by
    by_cases hxy_EH : xy ∈ EH
    · obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (C.property.connected.reachable hwC huC)
      obtain ⟨f, a, b, hfab, ha, hb⟩ := walk_exists_isLink_not_and (P := P) p hw_ne hu_eq
      exact ⟨f, a, b, hfab, ha, hb, fun hnot ↦ (hnot hxy_EH).elim⟩
    · have hyC : y ∈ V(C.1) := C.mem_vertexSet_of_mem_edgeSet_of_inc he₀C (hxy e₀).inc_right
      have hy_lt : (G₀.restrict EH).degree y < G₀.degree y :=
        degree_restrict_lt_of_inc_of_notMem ((hxy e₀).inc_right.mono hFG₀.le) hxy_EH
      have hx_lt : (G₀.restrict EH).degree x < G₀.degree x :=
        degree_restrict_lt_of_inc_of_notMem ((hxy e₀).inc_left.mono hFG₀.le) hxy_EH
      have hy_notP : ¬ P y := by dsimp only [P]; have := hG₀_le y; omega
      have hx_notP : ¬ P x := by dsimp only [P]; have := hG₀_le x; omega
      have hr := reachable_deleteVerts_component_of_not_isCutVertex C (hx_ncut e₀) hyC huC
        (hxy e₀).ne.symm (fun h ↦ by subst h; exact hx_notP hu_eq)
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
      obtain ⟨f, a, b, hfab, ha, hb⟩ := walk_exists_isLink_not_and (P := P) p hy_notP hu_eq
      rw [Graph.deleteVerts_isLink] at hfab
      exact ⟨f, a, b, hfab.1, ha, hb, fun _ ↦ ⟨by simpa using hfab.2.1, by simpa using hfab.2.2⟩⟩
  obtain ⟨f, a, b, hfC, ha_notP, hb_P, hab_nx⟩ := hex_ab
  have hfF : F.IsLink f a b := hfC.mono C.property.le
  have hbG₀ : b ∈ V(G₀) := hFG₀.vertexSet_eq ▸ hfF.right_mem
  have hf_EH : f ∈ EH :=
    incidenceSet_subset_of_degree_restrict_eq
      (le_antisymm ((G₀.restrict_le (E₀ := EH)).degree_mono b) (by have := hG₀_le b; omega))
      (hfF.inc_right.mono hFG₀.le)
  have hdisj_b := hadm.disj_cond b hbG₀ (Or.inl hb_P)
  have hET₀_eq := hadm.edgeSet_restrict_et₀
  have hf_not_ET₀ : f ∉ E(G₀.restrict ET₀) := fun hf_mem ↦
    disjoint_left.mp hdisj_b
      (Graph.incidenceSet_restrict G₀ ET₀ b ▸ ⟨hfF.inc_right.mono hFG₀.le, hET₀_eq ▸ hf_mem⟩)
      hfF.inc_right
  obtain ⟨bc, hbc_inc, ⟨c, hbc_link⟩, hT'_span⟩ :=
    hadm.t₀_span.exists_inc_exchange ⟨hf_EH, hfF.mono hFG₀.le⟩ hfF.ne hf_not_ET₀
  have hbc_ET₀ : bc ∈ ET₀ := hET₀_eq ▸ hbc_link.edge_mem
  have hbc_EH : bc ∈ EH := hadm.et₀_sub hbc_ET₀
  have hbc_not_F : bc ∉ E(F) :=
    notMem_edgeSet_of_disjoint_incidenceSet Graph.restrict_le hFG₀.le hdisj_b hbc_inc
  set EH' := EH \ {bc}
  set ET₀' := (ET₀ \ {bc}) ∪ {f}
  have hET₀'_sub : ET₀' ⊆ EH' :=
    union_subset (sdiff_subset_sdiff_left hadm.et₀_sub)
      (singleton_subset_iff.mpr ⟨hf_EH, fun h ↦ hbc_not_F (h ▸ hfF.edge_mem)⟩)
  have hT'_tree : (G₀.restrict ET₀').IsTree := by
    have hres_eq : (G₀.restrict EH).restrict ((E(G₀.restrict ET₀) \ {bc}) ∪ {f}) =
        G₀.restrict ET₀' := by
      rw [hET₀_eq]
      exact ((G₀.restrict_isSpanningSubgraph EH).restrict_eq_of_subset
        (by
          rw [Graph.edgeSet_restrict, inter_eq_right.mpr hadm.eh_sub]
          exact hET₀'_sub.trans sdiff_subset)).symm
    exact hres_eq ▸ hT'_span.isTree
  have hadm' : AdmPair G₀ T F M xSel EH' ET₀' := by
    refine ⟨sdiff_subset.trans hadm.eh_sub, hET₀'_sub,
      subset_sdiff.mpr ⟨hadm.f_sdiff, disjoint_singleton_right.mpr fun h ↦ hbc_not_F h.1⟩,
      isSpanningTree_restrict_of_isTree hET₀'_sub hT'_tree, ?_⟩
    intro v hv hcond'
    have hv_ne_ab : v ≠ a ∧ v ≠ b := by
      rcases hcond' with hdeg' | ⟨e, he_not', rfl⟩
      · refine ⟨fun hva ↦ ?_, fun hvb ↦ ?_⟩
        · subst hva
          have hv_le : (G₀.restrict EH).degree v ≤ G₀.degree v :=
            (G₀.restrict_le (E₀ := EH)).degree_mono v
          have hv_sdiff : (G₀.restrict EH').degree v ≤ (G₀.restrict EH).degree v :=
            (G₀.restrict_mono_right sdiff_subset).degree_mono v
          dsimp only [P] at ha_notP; have := hG₀_le v; omega
        · subst hvb
          have hlt_v : (G₀.restrict EH').degree v < G₀.degree v :=
            degree_restrict_lt_of_inc_of_notMem (hbc_inc.mono Graph.restrict_le) (fun h ↦ h.2 rfl)
          have := hG₀_le v; omega
      · have he_not_EH : e.1.1 ∉ EH := fun h ↦ he_not' ⟨h, fun h' ↦ hbc_not_F (h' ▸ e.1.2)⟩
        refine ⟨fun hxa ↦ ?_, fun hxb ↦ ?_⟩
        · have heC : e.1.1 ∈ E(C.1) :=
            ((C.property.isClosedSubgraph.inc_congr hfC.left_mem).mpr
              (hxa ▸ (hxy e).inc_left)).edge_mem
          have he_eq : e = e₀ := Subtype.ext ((hM_comp C hCnt).unique ⟨e.2, heC⟩ ⟨e₀.2, he₀C⟩)
          subst he_eq; exact (hab_nx he_not_EH).1 hxa.symm
        · have heC : e.1.1 ∈ E(C.1) :=
            ((C.property.isClosedSubgraph.inc_congr hfC.right_mem).mpr
              (hxb ▸ (hxy e).inc_left)).edge_mem
          have he_eq : e = e₀ := Subtype.ext ((hM_comp C hCnt).unique ⟨e.2, heC⟩ ⟨e₀.2, he₀C⟩)
          subst he_eq; exact (hab_nx he_not_EH).2 hxb.symm
    refine hadm.disj_of_sub_incidenceSet (EH' := EH') (ET₀' := ET₀') hG₀_le hbc_not_F
      (fun _ hne hnot hmem ↦ hnot ⟨hmem, hne⟩) hv
      ((G₀.restrict_mono_right sdiff_subset).degree_mono v) (fun g hg_mem ↦ ?_) hcond'
    rw [Graph.incidenceSet_restrict] at hg_mem ⊢
    refine ⟨hg_mem.1, hg_mem.2.elim (·.1) fun h ↦ ?_⟩
    rcases (h ▸ hg_mem.1).eq_or_eq_of_isLink (hfF.mono hFG₀.le) with rfl | rfl
    · exact (hv_ne_ab.1 rfl).elim
    · exact (hv_ne_ab.2 rfl).elim
  have hcard : EH'.ncard + 1 = EH.ncard :=
    ncard_sdiff_singleton_add_one hbc_EH ((Set.toFinite E(G₀)).subset hadm.eh_sub)
  have hle := hmin EH' ET₀' hadm'
  omega

private theorem claim_a_degree_le {G₀ T F : Graph α β}
    [G₀.Loopless] [Finite V(G₀)] [Finite E(G₀)] [F.Loopless] [Finite E(F)]
    (hFG₀ : F ≤s G₀) (hG₀_le : ∀ w, G₀.degree w ≤ T.degree w + F.degree w)
    {M : Set E(F)}
    (hM_comp : ∀ C : F.ConnectedComponent, V(C.1).Nontrivial →
      ∃! e : E(F), e ∈ M ∧ e.1 ∈ E(C.1))
    {xSel ySel : M → α} (hxy : ∀ e : M, F.IsLink e.1.1 (xSel e) (ySel e))
    (hx_ncut : ∀ e : M, ¬ F.IsCutVertex (xSel e))
    {EH ET₀ : Set β} (hadm : AdmPair G₀ T F M xSel EH ET₀)
    (hmin : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → EH.ncard ≤ EH'.ncard) :
    ∀ v ∈ V(G₀), (G₀.restrict EH).degree v ≤ T.degree v + (F.degree v - 1) := by
  intro u huG₀
  by_contra! hgt
  have hu_le := (G₀.restrict_le (E₀ := EH)).degree_mono u
  have := hG₀_le u
  have hu_pos : 0 < F.degree u := by omega
  have hu_eq : (G₀.restrict EH).degree u = T.degree u + F.degree u := by omega
  have huF : u ∈ V(F) := hFG₀.vertexSet_eq.symm ▸ huG₀
  let C : F.ConnectedComponent := F.connectedComponentOf u huF
  have huC : u ∈ V(C.1) := F.mem_vertexSet_connectedComponentOf_self huF
  have hCnt : V(C.1).Nontrivial := by
    rw [F.degree_eq_ncard_incidenceSet u] at hu_pos
    obtain ⟨f, ⟨u', hfu'⟩⟩ := (ncard_pos (F.finite_incidenceSet u)).mp hu_pos
    exact ⟨u, huC, u', (F.mem_vertexSet_connectedComponentOf_iff huF).mpr hfu'.reachable, hfu'.ne⟩
  obtain ⟨e_i, ⟨he_iM, he_iC⟩, -⟩ := hM_comp C hCnt
  let e₀ : M := ⟨e_i, he_iM⟩
  by_cases hall : ∀ v ∈ V(C.1), (G₀.restrict EH).degree v = T.degree v + F.degree v
  · exact claim_a_subcase_all_eq hFG₀ hG₀_le hxy hadm hmin (e₀ := e₀) he_iC hall
  · push Not at hall
    obtain ⟨w, hwC, hw_ne⟩ := hall
    exact claim_a_subcase_exists_lt hFG₀ hG₀_le hM_comp hxy hx_ncut hadm hmin hCnt
      huC hwC hu_eq hw_ne (e₀ := e₀) he_iC

private theorem claim_b_exchange_right {G₀ T F : Graph α β}
    [G₀.Loopless] [Finite V(G₀)] [Finite E(G₀)] [Finite E(T)] [F.Loopless]
    (hT : T.IsSpanningTree G₀) (hFG₀ : F ≤s G₀)
    (hG₀_le : ∀ w, G₀.degree w ≤ T.degree w + F.degree w)
    {M : Set E(F)} (hM : F.IsMatching M)
    {xSel ySel : M → α} (hxy : ∀ e : M, F.IsLink e.1.1 (xSel e) (ySel e))
    {EH ET₀ : Set β} (hadm : AdmPair G₀ T F M xSel EH ET₀)
    (hmax : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → EH'.ncard = EH.ncard →
      (EH' ∩ (Subtype.val '' M)).ncard ≤ (EH ∩ (Subtype.val '' M)).ncard)
    (e₀ : M) (hxy_not_EH : e₀.1.1 ∉ EH)
    (hy_deg : (G₀.restrict EH).degree (ySel e₀) + 1 = F.degree (ySel e₀)) :
    False := by
  set Mval : Set β := Subtype.val '' M
  set x := xSel e₀
  set y := ySel e₀
  set xy := e₀.1.1
  have hxy₀ : F.IsLink xy x y := hxy e₀
  have hxG₀ : x ∈ V(G₀) := hFG₀.vertexSet_eq ▸ hxy₀.left_mem
  have hyG₀ : y ∈ V(G₀) := hFG₀.vertexSet_eq ▸ hxy₀.right_mem
  have hVG₀_nt : V(G₀).Nontrivial := ⟨x, hxG₀, y, hyG₀, hxy₀.ne⟩
  have hdisj_x := hadm.disj_cond x hxG₀ (Or.inr ⟨e₀, hxy_not_EH, rfl⟩)
  set H_add := G₀.restrict (insert xy EH)
  have hT₀_add : (G₀.restrict ET₀).IsSpanningTree H_add :=
    (Graph.isSpanningTree_def _ _).mpr ⟨hadm.t₀_span.isSpanningSubgraph.trans
      ⟨G₀.restrict_mono_right (subset_insert xy EH),
        by rw [Graph.vertexSet_restrict, Graph.vertexSet_restrict]⟩, hadm.t₀_span.isTree⟩
  have hET₀_eq := hadm.edgeSet_restrict_et₀
  have hxy_not_ET₀ : xy ∉ E(G₀.restrict ET₀) := fun h ↦ hxy_not_EH (hadm.et₀_sub (hET₀_eq ▸ h))
  obtain ⟨xz, hxz_inc, ⟨z, hxz_link⟩, hT'_span⟩ :=
    hT₀_add.exists_inc_exchange ⟨mem_insert xy EH, hxy₀.symm.mono hFG₀.le⟩ hxy₀.ne.symm hxy_not_ET₀
  have hxz_ET₀ : xz ∈ ET₀ := hET₀_eq ▸ hxz_link.edge_mem
  have hxz_EH : xz ∈ EH := hadm.et₀_sub hxz_ET₀
  have hxz_not_F : xz ∉ E(F) :=
    notMem_edgeSet_of_disjoint_incidenceSet Graph.restrict_le hFG₀.le hdisj_x hxz_inc
  have hxy_ne_xz : xy ≠ xz := fun h ↦ hxz_not_F (h ▸ e₀.1.2)
  set EH' := insert xy (EH \ {xz})
  set ET₀' := insert xy (ET₀ \ {xz})
  have hEH'_sub : EH' ⊆ E(G₀) :=
    insert_subset (hFG₀.le.edgeSet_mono e₀.1.2) (sdiff_subset.trans hadm.eh_sub)
  have hET₀'_sub : ET₀' ⊆ EH' := insert_subset_insert (sdiff_subset_sdiff_left hadm.et₀_sub)
  have hT'_tree : (G₀.restrict ET₀').IsTree := by
    have hset_eq : (E(G₀.restrict ET₀) \ {xz}) ∪ {xy} = ET₀' := by rw [hET₀_eq, union_singleton]
    have hres_eq : H_add.restrict ((E(G₀.restrict ET₀) \ {xz}) ∪ {xy}) = G₀.restrict ET₀' := by
      rw [hset_eq]
      exact ((G₀.restrict_isSpanningSubgraph (insert xy EH)).restrict_eq_of_subset
        (by
          rw [Graph.edgeSet_restrict, inter_eq_right.mpr
            (insert_subset (hFG₀.le.edgeSet_mono e₀.1.2) hadm.eh_sub)]
          exact hET₀'_sub.trans (insert_subset_insert sdiff_subset))).symm
    exact hres_eq ▸ hT'_span.isTree
  have hadm' : AdmPair G₀ T F M xSel EH' ET₀' := by
    refine ⟨hEH'_sub, hET₀'_sub,
      (subset_sdiff.mpr ⟨hadm.f_sdiff, disjoint_singleton_right.mpr fun h ↦ hxz_not_F h.1⟩).trans
        (subset_insert xy _),
      isSpanningTree_restrict_of_isTree hET₀'_sub hT'_tree, ?_⟩
    intro v hv hcond'
    have hv_ne_xy : v ≠ x ∧ v ≠ y := by
      rcases hcond' with hdeg' | ⟨e, he_not', rfl⟩
      · refine ⟨fun hvx ↦ ?_, fun hvy ↦ ?_⟩
        · rw [hvx] at hdeg'
          have hlt_x : (G₀.restrict EH').degree x < G₀.degree x :=
            degree_restrict_lt_of_inc_of_notMem (hxz_inc.mono Graph.restrict_le)
              (fun h ↦ (h.resolve_left hxy_ne_xz.symm).2 rfl)
          have := hG₀_le x; omega
        · rw [hvy] at hdeg'
          have hy_mono : (G₀.restrict EH').degree y ≤ (G₀.restrict (insert xy EH)).degree y :=
            (G₀.restrict_mono_right (insert_subset_insert sdiff_subset)).degree_mono y
          have := G₀.degree_restrict_insert_of_inc hxy_not_EH (hxy₀.inc_right.mono hFG₀.le)
          have : 1 ≤ T.degree y :=
            (Graph.isTreeConnected_one_iff_connected.mpr hT.isTree.connected).le_degree
              (hT.vertexSet_eq.symm ▸ hVG₀_nt) (hT.vertexSet_eq.symm ▸ hyG₀)
          omega
      · refine ⟨fun hvx ↦ ?_, fun hvy ↦ ?_⟩
        · have he_eq : e = e₀ :=
            Subtype.ext (hM.eq_of_inc e.2 e₀.2 (hvx ▸ (hxy e).inc_left) hxy₀.inc_left)
          subst he_eq; exact he_not' (mem_insert xy _)
        · have he_eq : e = e₀ :=
            Subtype.ext (hM.eq_of_inc e.2 e₀.2 (hvy ▸ (hxy e).inc_left) hxy₀.inc_right)
          subst he_eq; exact hxy₀.ne hvy
    have hnot_inc_xy : ¬ G₀.Inc xy v := fun hinc_v ↦
      (hinc_v.eq_or_eq_of_isLink (hxy₀.mono hFG₀.le)).elim
        (fun h ↦ hv_ne_xy.1 h) (fun h ↦ hv_ne_xy.2 h)
    have hinc_EH'_sub : (G₀.restrict EH').incidenceSet v ⊆ (G₀.restrict EH).incidenceSet v := by
      intro g hg_mem
      rw [Graph.incidenceSet_restrict] at hg_mem ⊢
      exact ⟨hg_mem.1, (hg_mem.2.resolve_left fun hgxy ↦ hnot_inc_xy (hgxy ▸ hg_mem.1)).1⟩
    have hdeg_le_v : (G₀.restrict EH').degree v ≤ (G₀.restrict EH).degree v := by
      rw [Graph.degree_eq_ncard_incidenceSet, Graph.degree_eq_ncard_incidenceSet]
      exact ncard_le_ncard hinc_EH'_sub ((G₀.restrict EH).finite_incidenceSet v)
    refine hadm.disj_of_sub_incidenceSet (EH' := EH') (ET₀' := ET₀') hG₀_le hxz_not_F
      (fun _ hne hnot hmem ↦ hnot (Or.inr ⟨hmem, hne⟩)) hv hdeg_le_v (fun g hg_mem ↦ ?_) hcond'
    rw [Graph.incidenceSet_restrict] at hg_mem ⊢
    exact ⟨hg_mem.1, (hg_mem.2.resolve_left fun hgxy ↦ hnot_inc_xy (hgxy ▸ hg_mem.1)).1⟩
  have hEH_fin : EH.Finite := (Set.toFinite E(G₀)).subset hadm.eh_sub
  have hsdiff_card := ncard_sdiff_singleton_add_one hxz_EH hEH_fin
  have hEH'_card : EH'.ncard = EH.ncard := by
    rw [ncard_insert_of_notMem (fun h : xy ∈ EH \ {xz} ↦ hxy_not_EH h.1) hEH_fin.sdiff]
    omega
  have hxz_not_Mval : xz ∉ Mval := by rintro ⟨e, _, rfl⟩; exact hxz_not_F e.2
  have hinter_eq : EH' ∩ Mval = insert xy (EH ∩ Mval) := by
    ext g
    simp only [EH', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨hg1, hgM⟩ ↦ hg1.elim Or.inl fun ⟨hgEH, _⟩ ↦ Or.inr ⟨hgEH, hgM⟩, fun h ↦ ?_⟩
    rcases h with rfl | ⟨hgEH, hgM⟩
    · exact ⟨Or.inl rfl, ⟨e₀.1, e₀.2, rfl⟩⟩
    · exact ⟨Or.inr ⟨hgEH, fun hgeq ↦ hxz_not_Mval (hgeq ▸ hgM)⟩, hgM⟩
  have hinter_card : (EH' ∩ Mval).ncard = (EH ∩ Mval).ncard + 1 := by
    rw [hinter_eq, ncard_insert_of_notMem (fun h : xy ∈ EH ∩ Mval ↦ hxy_not_EH h.1)
      (hEH_fin.inter_of_left Mval)]
  have hle_max := hmax EH' ET₀' hadm' hEH'_card
  omega

private theorem claim_b_le_degree {G₀ T F : Graph α β}
    [G₀.Loopless] [Finite V(G₀)] [Finite E(G₀)] [Finite E(T)] [F.Loopless]
    [Finite E(F)]
    (hT : T.IsSpanningTree G₀) (hFG₀ : F ≤s G₀)
    (hG₀_le : ∀ w, G₀.degree w ≤ T.degree w + F.degree w)
    {M : Set E(F)} (hM : F.IsMatching M)
    {xSel ySel : M → α} (hxy : ∀ e : M, F.IsLink e.1.1 (xSel e) (ySel e))
    {EH ET₀ : Set β} (hadm : AdmPair G₀ T F M xSel EH ET₀)
    (hmax : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → EH'.ncard = EH.ncard →
      (EH' ∩ (Subtype.val '' M)).ncard ≤ (EH ∩ (Subtype.val '' M)).ncard) :
    ∀ v ∈ V(G₀), F.degree v ≤ (G₀.restrict EH).degree v := by
  set Mval : Set β := Subtype.val '' M
  set F' := F.deleteEdges Mval
  have hF'H : F' ≤ G₀.restrict EH := deleteEdges_matching_le_restrict hFG₀ hadm.f_sdiff
  intro u huG₀
  by_contra! hlt
  have hF'_le : F'.degree u ≤ (G₀.restrict EH).degree u := hF'H.degree_mono u
  have hdel_eq : F'.degree u + (F.incidenceSet u ∩ Mval).ncard = F.degree u := by
    have h := F.degree_deleteEdges_add_ncard_inter Mval (F.finite_incidenceSet u)
    rwa [F.loopSet_eq_empty u, empty_inter, ncard_empty, add_zero] at h
  have hncard_le_one : (F.incidenceSet u ∩ Mval).ncard ≤ 1 := by
    rcases (F.incidenceSet u ∩ Mval).eq_empty_or_nonempty with hempty | ⟨g₀, hg₀⟩
    · rw [hempty, ncard_empty]; exact Nat.zero_le 1
    · have hsing : F.incidenceSet u ∩ Mval = {g₀} := by
        ext g; simp only [mem_singleton_iff]
        refine ⟨fun hg ↦ ?_, fun hge ↦ hge ▸ hg₀⟩
        obtain ⟨hgu, e₁, he₁M, rfl⟩ := hg
        obtain ⟨hg₀u, e₂, he₂M, rfl⟩ := hg₀
        exact congrArg Subtype.val (hM.eq_of_inc he₁M he₂M hgu hg₀u)
      rw [hsing, ncard_singleton]
  have hncard_eq_one : (F.incidenceSet u ∩ Mval).ncard = 1 := by omega
  have hH_eq_F' : (G₀.restrict EH).degree u = F'.degree u := by omega
  obtain ⟨_, ⟨hinc_u, e_i, he_iM, rfl⟩⟩ :=
    (ncard_pos ((F.finite_incidenceSet u).inter_of_left Mval)).mp (by omega)
  let e₀ : M := ⟨e_i, he_iM⟩
  set x := xSel e₀
  set y := ySel e₀
  set xy := e₀.1.1
  have hxy₀ : F.IsLink xy x y := hxy e₀
  have hxy_not_EH : xy ∉ EH := by
    intro hxy_EH
    have hsub_ins : insert xy (F'.incidenceSet u) ⊆ (G₀.restrict EH).incidenceSet u :=
      insert_subset (Graph.incidenceSet_restrict G₀ EH u ▸ ⟨hinc_u.mono hFG₀.le, hxy_EH⟩)
        (hF'H.incidenceSet_mono u)
    have hnot_F' : xy ∉ F'.incidenceSet u := fun h ↦
      (Graph.incidenceSet_deleteEdges F Mval u ▸ h).2 ⟨e₀.1, e₀.2, rfl⟩
    have hcard_ins := ncard_le_ncard hsub_ins ((G₀.restrict EH).finite_incidenceSet u)
    rw [ncard_insert_of_notMem hnot_F' (F'.finite_incidenceSet u),
      ← F'.degree_eq_ncard_incidenceSet u, ← (G₀.restrict EH).degree_eq_ncard_incidenceSet u]
        at hcard_ins
    omega
  have hxG₀ : x ∈ V(G₀) := hFG₀.vertexSet_eq ▸ hxy₀.left_mem
  have hyG₀ : y ∈ V(G₀) := hFG₀.vertexSet_eq ▸ hxy₀.right_mem
  have hVG₀_nt : V(G₀).Nontrivial := ⟨x, hxG₀, y, hyG₀, hxy₀.ne⟩
  rcases hinc_u.eq_or_eq_of_isLink hxy₀ with rfl | rfl
  · have hdisj_x := hadm.disj_cond x hxG₀ (Or.inr ⟨e₀, hxy_not_EH, rfl⟩)
    have hdisj_F' : Disjoint ((G₀.restrict ET₀).incidenceSet x) (F'.incidenceSet x) :=
      hdisj_x.mono_right (Graph.deleteEdges_le.incidenceSet_mono x)
    have hunion_sub :
        (G₀.restrict ET₀).incidenceSet x ∪ F'.incidenceSet x ⊆
          (G₀.restrict EH).incidenceSet x :=
      union_subset ((G₀.restrict_mono_right hadm.et₀_sub).incidenceSet_mono x)
        (hF'H.incidenceSet_mono x)
    have hcard_u := ncard_le_ncard hunion_sub ((G₀.restrict EH).finite_incidenceSet x)
    rw [ncard_union_eq hdisj_F' ((G₀.restrict ET₀).finite_incidenceSet x)
      (F'.finite_incidenceSet x),
      ← (G₀.restrict ET₀).degree_eq_ncard_incidenceSet x,
      ← F'.degree_eq_ncard_incidenceSet x,
      ← (G₀.restrict EH).degree_eq_ncard_incidenceSet x] at hcard_u
    have hVT₀_nt : V(G₀.restrict ET₀).Nontrivial := by
      rw [Graph.vertexSet_restrict]; exact hVG₀_nt
    have hxT₀ : x ∈ V(G₀.restrict ET₀) := by rw [Graph.vertexSet_restrict]; exact hxG₀
    have hT₀_pos : 1 ≤ (G₀.restrict ET₀).degree x :=
      (Graph.isTreeConnected_one_iff_connected.mpr hadm.t₀_span.isTree.connected).le_degree
        hVT₀_nt hxT₀
    omega
  · have hy_deg : (G₀.restrict EH).degree y + 1 = F.degree y := by omega
    exact claim_b_exchange_right hT hFG₀ hG₀_le hM hxy hadm hmax e₀ hxy_not_EH hy_deg

end PrivateHelpers

/-! ### Matching--Tree Extension Theorem -/

section MatchingTreeExtension

variable {α : Type u} {β : Type v}

/-- Let `F` be a spanning subgraph of a finite loopless multigraph `G`, let `M` be a matching of
`F` containing a unique edge from every nontrivial connected component of `F` such that every edge
in `M` is incident in `F` to a non-cut vertex of `F`, and let `T` be a spanning tree of `G`. Then
`F.deleteEdges (Subtype.val '' M)` extends to a connected spanning subgraph `H` of `G` satisfying
$d_F(v) \le d_H(v) \le d_T(v) + \max\{0, d_F(v) - 1\}$ (written `T.degree v + (F.degree v - 1)` in
`ℕ`) at every vertex `v ∈ V(G)`. -/
theorem exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree
    {G F T : Graph α β} [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hF : F ≤s G) {M : Set E(F)} (hM : F.IsMatching M)
    (hM_comp : ∀ C : F.ConnectedComponent, V(C.1).Nontrivial →
      ∃! e : E(F), e ∈ M ∧ e.1 ∈ E(C.1))
    (hM_ncut : ∀ e ∈ M, ∃ x, F.Inc e.1 x ∧ ¬ F.IsCutVertex x)
    (hT : T.IsSpanningTree G) :
    ∃ H : Graph α β, H ≤s G ∧ H.Connected ∧ F.deleteEdges (Subtype.val '' M) ≤ H ∧
      ∀ v ∈ V(G), F.degree v ≤ H.degree v ∧ H.degree v ≤ T.degree v + (F.degree v - 1) := by
  classical
  let xSel : M → α := fun e ↦ (hM_ncut e.1 e.2).choose
  have hx_inc : ∀ e : M, F.Inc e.1.1 (xSel e) := fun e ↦ (hM_ncut e.1 e.2).choose_spec.1
  have hx_ncut : ∀ e : M, ¬ F.IsCutVertex (xSel e) := fun e ↦ (hM_ncut e.1 e.2).choose_spec.2
  let ySel : M → α := fun e ↦ (hx_inc e).choose
  have hxy : ∀ e : M, F.IsLink e.1.1 (xSel e) (ySel e) := fun e ↦ (hx_inc e).choose_spec
  let hc := Graph.Compatible.of_le_le hT.le hF.le
  let G₀ := hc.union
  have hG₀G : G₀ ≤s G := compatible_union_isSpanningSubgraph hT.isSpanningSubgraph hF
  have hTG₀ : T ≤s G₀ := left_isSpanningSubgraph_union hT.isSpanningSubgraph hF
  have hFG₀ : F ≤s G₀ := right_isSpanningSubgraph_union hT.isSpanningSubgraph hF
  have : G₀.Loopless := Graph.Loopless.anti hG₀G.le
  have : Finite V(G₀) := hG₀G.le.finite_vertexSet
  have : Finite E(G₀) := hG₀G.le.finite_edgeSet
  have : T.Loopless := Graph.Loopless.anti hT.le
  have : Finite E(T) := hT.le.finite_edgeSet
  have : F.Loopless := Graph.Loopless.anti hF.le
  have : Finite E(F) := hF.le.finite_edgeSet
  have hTG₀_tree : T.IsSpanningTree G₀ := (Graph.isSpanningTree_def T G₀).mpr ⟨hTG₀, hT.isTree⟩
  have hG₀_le : ∀ w, G₀.degree w ≤ T.degree w + F.degree w := fun w ↦ hc.degree_union_le_add w
  have hex_min : ∃ k : ℕ, ∃ EH ET₀, AdmPair G₀ T F M xSel EH ET₀ ∧ EH.ncard = k :=
    ⟨E(G₀).ncard, E(G₀), E(T), admPair_init hc rfl hT.isTree hTG₀ hFG₀ xSel, rfl⟩
  let k₀ := Nat.find hex_min
  obtain ⟨EH₁, ET₁, hadm₁, hk₁⟩ := Nat.find_spec hex_min
  have hmin : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → k₀ ≤ EH'.ncard :=
    fun EH' ET₀' h' ↦ Nat.find_min' hex_min ⟨EH', ET₀', h', rfl⟩
  let Mval : Set β := Subtype.val '' M
  have hex_max : ∃ d : ℕ, ∃ EH ET₀,
      AdmPair G₀ T F M xSel EH ET₀ ∧ EH.ncard = k₀ ∧
        E(G₀).ncard - (EH ∩ Mval).ncard = d :=
    ⟨E(G₀).ncard - (EH₁ ∩ Mval).ncard, EH₁, ET₁, hadm₁, hk₁, rfl⟩
  obtain ⟨EH, ET₀, hadm, hk_eq, hd_eq⟩ := Nat.find_spec hex_max
  have hmin_EH : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → EH.ncard ≤ EH'.ncard := by
    rw [hk_eq]; exact hmin
  have hmax_EH : ∀ EH' ET₀', AdmPair G₀ T F M xSel EH' ET₀' → EH'.ncard = EH.ncard →
      (EH' ∩ Mval).ncard ≤ (EH ∩ Mval).ncard := by
    intro EH' ET₀' hadm' hcard'
    have hle_d := Nat.find_min' hex_max ⟨EH', ET₀', hadm', hcard'.trans hk_eq, rfl⟩
    have hcard₁ : (EH ∩ Mval).ncard ≤ E(G₀).ncard :=
      ncard_le_ncard (inter_subset_left.trans hadm.eh_sub) (Set.toFinite E(G₀))
    have hcard₂ : (EH' ∩ Mval).ncard ≤ E(G₀).ncard :=
      ncard_le_ncard (inter_subset_left.trans hadm'.eh_sub) (Set.toFinite E(G₀))
    omega
  have hclaimA := claim_a_degree_le hFG₀ hG₀_le hM_comp hxy hx_ncut hadm hmin_EH
  have hclaimB := claim_b_le_degree hTG₀_tree hFG₀ hG₀_le hM hxy hadm hmax_EH
  refine ⟨G₀.restrict EH, (G₀.restrict_isSpanningSubgraph EH).trans hG₀G, hadm.t₀_span.connected,
    deleteEdges_matching_le_restrict hFG₀ hadm.f_sdiff, fun v hv ↦ ?_⟩
  have hvG₀ : v ∈ V(G₀) := hG₀G.vertexSet_eq.symm ▸ hv
  exact ⟨hclaimB v hvG₀, hclaimA v hvG₀⟩

end MatchingTreeExtension

end Papers.arxiv_2205_06717

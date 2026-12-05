module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineBlockGenUnivBack
public import Papers.arxiv_2208_12543.XSLPMachineRedFwd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma `lem:regular-reduction`: Backward Correctness & Membership in `XSLP`

Completes **Lemma `lem:regular-reduction`** (`arXiv:2208.12543` lines 650–725):
proves backward correctness (`mem_of_redMap_mem`) of the `ComputableInPL` reduction `redMap`
and combines it with `redMap_mem_of_mem` and `computableInPL_redMap` to establish
`mem_XSLP_of_regularAROSM`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Backward soundness helpers -/

private theorem redEdgeAllows_of_isSatisfyingAssignment {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L K ADom Alt : ℕ} (hK : 1 ≤ K)
    {T₀ : OrderedTree} {η : ℕ → ℕ}
    (hsat : (redBuildBinCSPTD M input S B L K ADom Alt T₀).csp.IsSatisfyingAssignment η)
    {u1 u2 : ℕ} (hedge : redHasEdge (encOrderedTree T₀) K u1 u2 = true) :
    redEdgeAllows M input S B (cfgCount (Fintype.card State) k input.length S)
      L ADom (K * L) Alt (encOrderedTree T₀) K u1 u2 (η u1) (η u2) = true := by
  have hhe := hedge
  simp only [redHasEdge_eq] at hhe; simp only [Bool.and_eq_true] at hhe
  have hu1 : u1 ∈ (redBuildBinCSPTD M input S B L K ADom Alt T₀).csp.graph.vertices :=
    (mem_redBuild_vertices M input S B L K ADom Alt T₀ u1).mpr hhe.1.1
  have hu2 : u2 ∈ (redBuildBinCSPTD M input S B L K ADom Alt T₀).csp.graph.vertices :=
    (mem_redBuild_vertices M input S B L K ADom Alt T₀ u2).mpr hhe.1.2
  have ⟨hne, hasymm⟩ := redHasEdge_ne_and_asymm hK hedge
  have hadj : (redBuildBinCSPTD M input S B L K ADom Alt T₀).csp.graph.toSimpleGraph.Adj u1 u2 := by
    rw [Graph.toSimpleGraph_adj]
    exact ⟨hne, Or.inl ((mem_redBuild_edges M input S B L K ADom Alt T₀ u1 u2).mpr hedge)⟩
  rcases hsat.2 u1 hu1 u2 hu2 hadj with hfwd | hrev
  · exact (mem_redBuild_constraints M input S B L K ADom Alt T₀ u1 u2 (η u1) (η u2)).mp hfwd
  · exfalso
    have hallow :=
      (mem_redBuild_constraints M input S B L K ADom Alt T₀ u2 u1 (η u2) (η u1)).mp hrev
    simp only [redEdgeAllows_eq] at hallow
    simp only [hasymm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hallow

private theorem redEdgeAllows_elim {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B Ncfg L ADom AUb Alt : ℕ}
    {w : List Bool} {K u1 u2 c1 c2 : ℕ}
    (hallow : redEdgeAllows M input S B Ncfg L ADom AUb Alt w K u1 u2 c1 c2 = true) :
    let q1 := unpackDom Ncfg L AUb B Alt c1
    let q2 := unpackDom Ncfg L AUb B Alt c2
    (if redIsConondetEdge w K u1 u2 then
      decide (univBlockLeafCount M input S B Ncfg q1.cfg = some (dyckDegree w (redVNode K u1)) ∧
        guidedEntry M input S B Ncfg L AUb Alt q1
          (dyckChildIdx w (redVNode K u2)) (redVSlot K u2) = some q2)
    else true) = true ∧
    (if redIsNondetEdge K u1 u2 then relE M input S Ncfg L AUb B Alt q1 q2 else true) = true ∧
    (if redIsAccEdge w K u1 u2 then
      relF (Fintype.card State) input.length S q1 q2 else true) = true := by
  simp only [redEdgeAllows_eq] at hallow
  by_cases h1 : (redHasEdge w K u1 u2 &&
      redInDom M input.length S B Ncfg L ADom AUb Alt w K u1 c1 &&
      redInDom M input.length S B Ncfg L ADom AUb Alt w K u2 c2) = true
  · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hallow
    exact ⟨hallow.1.1, hallow.1.2, hallow.2⟩
  · simp only [h1] at hallow; cases hallow

private theorem redEdgeAllows_acc {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B Ncfg L ADom AUb Alt : ℕ}
    {w : List Bool} {K u1 u2 c1 c2 : ℕ}
    (hallow : redEdgeAllows M input S B Ncfg L ADom AUb Alt w K u1 u2 c1 c2 = true)
    (hacc : redIsAccEdge w K u1 u2 = true) :
    relF (Fintype.card State) input.length S
      (unpackDom Ncfg L AUb B Alt c1) (unpackDom Ncfg L AUb B Alt c2) = true := by
  have h := (redEdgeAllows_elim M hallow).2.2
  simp only [hacc, ↓reduceIte] at h
  exact h

private theorem redEdgeAllows_co {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B Ncfg L ADom AUb Alt : ℕ}
    {w : List Bool} {K u1 u2 c1 c2 : ℕ}
    (hallow : redEdgeAllows M input S B Ncfg L ADom AUb Alt w K u1 u2 c1 c2 = true)
    (hco : redIsConondetEdge w K u1 u2 = true) :
    univBlockLeafCount M input S B Ncfg (unpackDom Ncfg L AUb B Alt c1).cfg =
        some (dyckDegree w (redVNode K u1)) ∧
      guidedEntry M input S B Ncfg L AUb Alt (unpackDom Ncfg L AUb B Alt c1)
        (dyckChildIdx w (redVNode K u2)) (redVSlot K u2) =
        some (unpackDom Ncfg L AUb B Alt c2) := by
  have h := (redEdgeAllows_elim M hallow).1
  simp only [hco, ↓reduceIte, decide_eq_true_eq] at h
  exact h

private theorem redEdgeAllows_nd {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B Ncfg L ADom AUb Alt : ℕ}
    {w : List Bool} {K u1 u2 c1 c2 : ℕ}
    (hallow : redEdgeAllows M input S B Ncfg L ADom AUb Alt w K u1 u2 c1 c2 = true)
    (hnd : redIsNondetEdge K u1 u2 = true) :
    relE M input S Ncfg L AUb B Alt
      (unpackDom Ncfg L AUb B Alt c1) (unpackDom Ncfg L AUb B Alt c2) = true := by
  have h := (redEdgeAllows_elim M hallow).2.1
  simp only [hnd, ↓reduceIte] at h
  exact h

private theorem relE_props {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S Ncfg L A B Alt : ℕ} {q q' : DomTuple}
    (hrel : relE M input S Ncfg L A B Alt q q' = true) :
    q.nE ≤ q'.nE ∧ q'.nU = q.nU ∧ 1 ≤ q'.push ∧
      q'.stackLen = q.stackLen + pushLen q'.push ∧ q'.pol < 3 := by
  simp only [relE_eq] at hrel
  split_ifs at hrel with hcond
  exact ⟨hcond.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.2.2.2⟩

/-- Chains `m` consecutive `relE`-related `DomTuple`s starting from `c0` into a configuration
`cEnd` and a tree-prepending operation preserving all 6 XSLP bounds. -/
private theorem chain_exist_segments {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L K Alt : ℕ} :
    ∀ (m : ℕ) (qs : Fin (m + 1) → DomTuple) (c0 : M.Config input), SupportedIn S c0 →
      encodeCfg M S c0 = (qs 0).cfg →
      (qs 0).pol < 3 →
      (∀ t : Fin m, relE M input S (cfgCount (Fintype.card State) k input.length S)
        L (K * L) B Alt (qs t.castSucc) (qs t.succ) = true) →
      ∃ cEnd : M.Config input, SupportedIn S cEnd ∧
        encodeCfg M S cEnd = (qs (Fin.last m)).cfg ∧
        cEnd.output = c0.output ++ (List.ofFn fun t : Fin m => decPush (qs t.succ).push).flatten ∧
        (∀ TEnd : ForallCompTree M input cEnd, TEnd.Accepting →
          TEnd.workingSpace ≤ S →
          TEnd.stackSize ≤ K * L →
          (qs (Fin.last m)).nE + TEnd.nondeterminism ≤ K * L →
          (qs (Fin.last m)).nU + TEnd.conondeterminism ≤ B →
          (qs (Fin.last m)).alt +
            TEnd.alternationAux (domPolToOption (qs (Fin.last m)).pol) ≤ Alt →
          ∃ T0 : ForallCompTree M input c0, T0.Accepting ∧
            T0.workingSpace ≤ S ∧
            T0.stackSize ≤ K * L ∧
            (qs 0).nE + T0.nondeterminism ≤ K * L ∧
            (qs 0).nU + T0.conondeterminism ≤ B ∧
            (qs 0).alt + T0.alternationAux (domPolToOption (qs 0).pol) ≤ Alt)
  | 0, qs, c0, hsupp0, hcfg0, _, _ =>
    ⟨c0, hsupp0, hcfg0, by simp, fun TEnd h1 h2 h3 h4 h5 h6 => ⟨TEnd, h1, h2, h3, h4, h5, h6⟩⟩
  | m + 1, qs, c0, hsupp0, hcfg0, hpol0, hrels => by
    have hrel0 := hrels 0
    have ⟨hnE0, hnU0, _, _, hpol1⟩ := relE_props M hrel0
    have h0c : (0 : Fin (m + 1)).castSucc = 0 := rfl
    have h0s : (0 : Fin (m + 1)).succ = ⟨1, by omega⟩ := rfl
    rw [h0c, h0s] at hnE0 hnU0
    obtain ⟨c1, hcfg1, hch0⟩ := existChainBounded_of_relE M hsupp0 hcfg0 hrel0
    have hsupp1 : SupportedIn S c1 := hch0.supported_end
    have hout1 : c1.output = c0.output ++ decPush (qs ⟨1, by omega⟩).push := hch0.output_eq
    obtain ⟨cEnd, hsuppE, hcfgE, houtE, hprep⟩ :=
      chain_exist_segments M m (fun j => qs j.succ) c1 hsupp1 hcfg1 hpol1
        (fun t => hrels t.succ)
    refine ⟨cEnd, hsuppE, hcfgE, ?_, ?_⟩
    · rw [houtE, hout1, List.append_assoc, List.ofFn_succ, List.flatten_cons]
      rfl
    · intro TEnd h1 h2 h3 h4 h5 h6
      obtain ⟨T1, ha1, hws1, hst1, hnd1, hco1, halt1⟩ := hprep TEnd h1 h2 h3 h4 h5 h6
      obtain ⟨T0, _, ha0, hws0, hst0, hnd0, hco0, halt0⟩ := hch0.prepend_tree T1 hpol0
      rw [h0s] at hnd1 hco1
      refine ⟨T0, ha0 ha1, hws0 hws1, by rw [hst0]; exact hst1, ?_, ?_, ?_⟩
      · rw [hnd0]; change (qs 0).nE + ((qs ⟨1, by omega⟩).nE - (qs 0).nE + T1.nondeterminism) ≤
          K * L; omega
      · rw [hco0, ← hnU0]; exact hco1
      · rw [halt0]; exact halt1

private theorem orderedTree_sizeOf_child_red {cs : List OrderedTree} {i : ℕ} (hi : i < cs.length) :
    sizeOf cs[i] < sizeOf (OrderedTree.node cs) := by
  have hmem : sizeOf cs[i] < sizeOf cs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  simp only [OrderedTree.node.sizeOf_spec]
  omega

/-- Core backward structural recursion on any subtree `sub = .node cs` embedded in `T₀` at
`(pre, suf)`. Reconstructs an accepting resource-bounded `ForallCompTree` rooted at `c`. -/
private theorem redBackward_sub {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L K Alt : ℕ} (hK : 1 ≤ K)
    {T₀ : OrderedTree} {η : ℕ → ℕ}
    (hsat : (redBuildBinCSPTD M input S B L K (K * L) Alt T₀).csp.IsSatisfyingAssignment η) :
    ∀ (sub : OrderedTree) (pre suf : List Bool),
      encOrderedTree T₀ = pre ++ encOrderedTreeAux sub ++ suf →
      ∀ (c : M.Config input), SupportedIn S c →
        encodeCfg M S c = (unpackDom (cfgCount (Fintype.card State) k input.length S)
          L (K * L) B Alt (η (redVId K pre.length 0))).cfg →
        c.output.length = (unpackDom (cfgCount (Fintype.card State) k input.length S)
          L (K * L) B Alt (η (redVId K pre.length 0))).stackLen →
        StackChunksOk (encOrderedTree T₀) K
          (fun u => unpackDom (cfgCount (Fintype.card State) k input.length S)
            L (K * L) B Alt (η u)) pre.length c.output →
        ∃ T : ForallCompTree M input c, T.Accepting ∧
          T.workingSpace ≤ S ∧
          T.stackSize ≤ K * L ∧
          (unpackDom (cfgCount (Fintype.card State) k input.length S)
            L (K * L) B Alt (η (redVId K pre.length 0))).nE + T.nondeterminism ≤ K * L ∧
          (unpackDom (cfgCount (Fintype.card State) k input.length S)
            L (K * L) B Alt (η (redVId K pre.length 0))).nU + T.conondeterminism ≤ B ∧
          (unpackDom (cfgCount (Fintype.card State) k input.length S)
            L (K * L) B Alt (η (redVId K pre.length 0))).alt +
            T.alternationAux (domPolToOption
              (unpackDom (cfgCount (Fintype.card State) k input.length S)
                L (K * L) B Alt (η (redVId K pre.length 0))).pol) ≤ Alt
  | .node cs, pre, suf, hw, c, hsupp, hcfg, hstk, hchunks => by
    set w := encOrderedTree T₀
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    set val : ℕ → DomTuple := fun u => unpackDom Ncfg L (K * L) B Alt (η u)
    set v := pre.length
    have hNpos : 0 < Ncfg := cfgCount_pos (Fintype.card State) k input.length S
    have hv_lt : v < w.length := by
      have := encOrderedTreeAux_len_ge_two (.node cs)
      rw [hw]; simp only [List.length_append]; omega
    have hnv : dyckIsNode w v = true := by rw [hw]; exact dyckIsNode_subtree pre suf (.node cs)
    have hv0_vert : redIsVertex w K (redVId K v 0) = true :=
      redIsVertex_redVId hv_lt (redSlotCount_pos K) hnv (Or.inr rfl)
    have hv0_dom : redInDom M input.length S B Ncfg L (K * L) (K * L) Alt w K (redVId K v 0)
        (η (redVId K v 0)) = true :=
      ((mem_redBuild_domains M input S B L K (K * L) Alt T₀ _ _).mp
        (hsat.1 _ ((mem_redBuild_vertices M input S B L K (K * L) Alt T₀ _).mpr hv0_vert))).2
    have hηv0_lt : η (redVId K v 0) < domCount Ncfg L (K * L) B Alt := by
      by_contra hge
      simp only [redInDom_eq] at hv0_dom
      simp only [hge, ↓reduceIte] at hv0_dom; cases hv0_dom
    have hv0_inRange := unpackDom_inRange hNpos hηv0_lt
    by_cases hcs_nil : cs = []
    · -- Leaf node `(v, 0)`
      have hleaf_v : dyckIsLeaf w v = true := by
        rw [hw, hcs_nil, dyckIsLeaf_subtree]; rfl
      have hv0_dom' := hv0_dom
      simp only [redInDom_eq] at hv0_dom'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hηv0_lt),
        redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)] at hv0_dom'
      simp only [hleaf_v, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv0_dom'
      obtain ⟨⟨⟨⟨⟨_, _⟩, hstk_le⟩, hnE_le⟩, _⟩, ⟨⟨hkind0, hfi_lt⟩, hrelF_self⟩⟩ := hv0_dom'
      have hc_none : c.state = none := by
        rw [← hcfg, compactStateKind_encodeCfg] at hkind0
        cases hst : c.state with
        | none => rfl
        | some st =>
          rw [hst] at hkind0
          cases hmk : M.kind st <;> simp [hmk] at hkind0
      have hfi_eq : compactFinalIndex (Fintype.card State) input.length S (val (redVId K v 0)).cfg =
          M.finalIndex c := by
        rw [← hcfg]; exact compactFinalIndex_encodeCfg M hsupp
      have hfi_lt_out : M.finalIndex c < c.output.length := by
        rw [hstk, ← hfi_eq]; exact hfi_lt
      have hacc_bit : c.output.getD (M.finalIndex c) false = true := by
        rw [hchunks.2 (M.finalIndex c) hfi_lt_out]
        intro u1 hu1 hanc
        dsimp only
        intro hlo hhi
        have hrelF_u1 : relF (Fintype.card State) input.length S (val u1) (val (redVId K v 0)) =
            true := by
          rcases hanc with rfl | ⟨hn1, hs1⟩ | hpa
          · exact hrelF_self
          · have hacc_e : redIsAccEdge w K u1 (redVId K v 0) = true := by
              simp only [redIsAccEdge_eq]
              rw [redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)]
              simp [hleaf_v, hn1, hs1]
            have hedge : redHasEdge w K u1 (redVId K v 0) = true := by
              simp only [redHasEdge_eq]; simp [hu1, hv0_vert, hacc_e]
            exact redEdgeAllows_acc M (redEdgeAllows_of_isSatisfyingAssignment M hK hsat hedge)
              hacc_e
          · have hacc_e : redIsAccEdge w K u1 (redVId K v 0) = true := by
              simp only [redIsAccEdge_eq]
              rw [redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)]
              simp [hleaf_v, hpa]
            have hedge : redHasEdge w K u1 (redVId K v 0) = true := by
              simp only [redHasEdge_eq]; simp [hu1, hv0_vert, hacc_e]
            exact redEdgeAllows_acc M (redEdgeAllows_of_isSatisfyingAssignment M hK hsat hedge)
              hacc_e
        simp only [relF_eq] at hrelF_u1
        rw [hfi_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨hlo, hhi⟩)] at hrelF_u1
        exact hrelF_u1
      refine ⟨.leaf hc_none, ⟨hc_none, hacc_bit⟩, hsupp.cfgSpace_le,
        by simp only [ForallCompTree.stackSize_leaf, hstk]; exact hstk_le,
        by simp only [ForallCompTree.nondeterminism_leaf, Nat.add_zero]; exact hnE_le,
        by simp only [ForallCompTree.conondeterminism_leaf, Nat.add_zero]
           exact hv0_inRange.2.2.2.1,
        by simp only [ForallCompTree.alternationAux_leaf, Nat.add_zero];
           exact hv0_inRange.2.2.2.2.2.1⟩
    · have hcs_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_nil
      have hdeg_v : dyckDegree w v = cs.length := by
        rw [hw]; exact dyckDegree_subtree pre suf cs
      let vi (i : Fin cs.length) : ℕ := v + 1 + ((cs.take i.1).flatMap encOrderedTreeAux).length
      have hvi_props : ∀ i : Fin cs.length,
          vi i < w.length ∧ dyckIsNode w (vi i) = true ∧ vi i ≠ 0 ∧
          dyckParent w (vi i) = v ∧ dyckChildIdx w (vi i) = i.1 := by
        intro i
        set pre_i := pre ++ [true] ++ (cs.take i.1).flatMap encOrderedTreeAux
        set suf_i := (cs.drop (i.1 + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf
        have hw_i : w = pre_i ++ encOrderedTreeAux cs[i.1] ++ suf_i := by
          rw [hw]; exact encOrderedTreeAux_split_child pre suf cs i.1 i.2
        have hpre_i_len : pre_i.length = vi i := by
          simp only [pre_i, vi, v, List.length_append, List.length_singleton]
        have hlt : vi i < w.length := by
          rw [← hpre_i_len, hw_i]; simp only [List.length_append]
          have := encOrderedTreeAux_len_ge_two cs[i.1]; omega
        have hnd : dyckIsNode w (vi i) = true := by
          rw [← hpre_i_len, hw_i]; exact dyckIsNode_subtree pre_i suf_i cs[i.1]
        have hpar_idx := dyckParent_childIdx_subtree pre suf cs i.1 i.2
        rw [← hw] at hpar_idx
        exact ⟨hlt, hnd, by dsimp only [vi]; omega, hpar_idx.1, hpar_idx.2⟩
      have hco_edge : ∀ (i : Fin cs.length) (j : Fin K),
          univBlockLeafCount M input S B Ncfg (val (redVId K v 0)).cfg = some cs.length ∧
          guidedEntry M input S B Ncfg L (K * L) Alt (val (redVId K v 0)) i.1 (j.1 + 1) =
            some (val (redVId K (vi i) (j.1 + 1))) := by
        intro i j
        obtain ⟨hvi_lt, hnvi, hvi_ne0, hpar_vi, hcidx_vi⟩ := hvi_props i
        have hs_lt : j.1 + 1 < redSlotCount K := by simp only [redSlotCount_eq]; omega
        have hu2_vert : redIsVertex w K (redVId K (vi i) (j.1 + 1)) = true :=
          redIsVertex_redVId hvi_lt hs_lt hnvi (Or.inl hvi_ne0)
        have hco : redIsConondetEdge w K (redVId K v 0) (redVId K (vi i) (j.1 + 1)) = true := by
          simp only [redIsConondetEdge_eq]
          rw [redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K),
            redVNode_redVId hs_lt, redVSlot_redVId hs_lt]
          simp [hvi_ne0, hpar_vi, show j.1 + 1 ≤ K by omega]
        have hedge : redHasEdge w K (redVId K v 0) (redVId K (vi i) (j.1 + 1)) = true := by
          simp only [redHasEdge_eq]; simp [hv0_vert, hu2_vert, hco]
        have hres := redEdgeAllows_co M (redEdgeAllows_of_isSatisfyingAssignment M hK hsat hedge)
          hco
        rw [redVNode_redVId (redSlotCount_pos K), redVNode_redVId hs_lt,
          redVSlot_redVId hs_lt, hdeg_v, hcidx_vi] at hres
        exact hres
      have hcnt : univBlockLeafCount M input S B Ncfg (val (redVId K v 0)).cfg =
          some cs.length := (hco_edge ⟨0, hcs_pos⟩ ⟨0, hK⟩).1
      let qs : Fin cs.length → Fin K → DomTuple := fun i j => val (redVId K (vi i) (j.1 + 1))
      have hguided : ∀ (i : Fin cs.length) (j : Fin K),
          guidedEntry M input S B Ncfg L (K * L) Alt (val (redVId K v 0)) i.1 (j.1 + 1) =
            some (qs i j) := fun i j => (hco_edge i j).2
      obtain ⟨T, hTa, hTws, hTst, hTnd, hTco, hTalt, _, _⟩ :=
        univBlock_backward M hK hsupp hcfg hstk hv0_inRange.2.2.2.2.2.2 hcnt qs hguided
          (fun i c_i hsupp_i hcfg_i hout_i => by
            obtain ⟨hvi_lt, hnvi, hvi_ne0, _, _⟩ := hvi_props i
            -- Build the `2 * K + 1`-step existential chain from `(vi i, K)` to `(vi i, 0)`
            let eSlot (t : Fin (2 * K + 2)) : ℕ :=
              if t.1 < 2 * K + 1 then K + t.1 else 0
            have heSlot_lt : ∀ t : Fin (2 * K + 2), eSlot t < redSlotCount K := fun t => by
              unfold eSlot; simp only [redSlotCount_eq]; split_ifs <;> omega
            let eqs (t : Fin (2 * K + 2)) : DomTuple := val (redVId K (vi i) (eSlot t))
            have heqs0 : eqs 0 = qs i ⟨K - 1, by omega⟩ := by
              simp only [eqs, eSlot, qs, Fin.val_zero, show 0 < 2 * K + 1 by omega, ↓reduceIte,
                Nat.add_zero, Nat.sub_add_cancel hK]
            have heqsL : eqs (Fin.last (2 * K + 1)) = val (redVId K (vi i) 0) := by
              simp [eqs, eSlot, Fin.last]
            have hrelE_step : ∀ t : Fin (2 * K + 1),
                relE M input S Ncfg L (K * L) B Alt (eqs t.castSucc) (eqs t.succ) = true := by
              intro t
              have hu1_v := redIsVertex_redVId hvi_lt (heSlot_lt t.castSucc) hnvi (Or.inl hvi_ne0)
              have hu2_v := redIsVertex_redVId hvi_lt (heSlot_lt t.succ) hnvi (Or.inl hvi_ne0)
              have hnd_e : redIsNondetEdge K (redVId K (vi i) (eSlot t.castSucc))
                  (redVId K (vi i) (eSlot t.succ)) = true := by
                simp only [redIsNondetEdge_eq]
                rw [redVNode_redVId (heSlot_lt t.castSucc), redVSlot_redVId (heSlot_lt t.castSucc),
                  redVNode_redVId (heSlot_lt t.succ), redVSlot_redVId (heSlot_lt t.succ)]
                by_cases ht : t.1 < 2 * K
                · have hs1 : eSlot t.castSucc = K + t.1 := by
                    simp only [eSlot, Fin.val_castSucc, show t.1 < 2 * K + 1 by omega, ↓reduceIte]
                  have hs2 : eSlot t.succ = K + (t.1 + 1) := by
                    simp only [eSlot, Fin.val_succ, show t.1 + 1 < 2 * K + 1 by omega, ↓reduceIte]
                  rw [hs1, hs2]
                  simp [hvi_ne0, show K + t.1 < 3 * K by omega, Nat.add_assoc]
                · have hteq : t.1 = 2 * K := by omega
                  have hs1 : eSlot t.castSucc = 3 * K := by
                    simp only [eSlot, Fin.val_castSucc, hteq, show 2 * K < 2 * K + 1 by omega,
                      ↓reduceIte]; omega
                  have hs2 : eSlot t.succ = 0 := by
                    simp only [eSlot, Fin.val_succ, hteq, lt_self_iff_false, ↓reduceIte]
                  rw [hs1, hs2]; simp [hvi_ne0]
              have hedge : redHasEdge w K (redVId K (vi i) (eSlot t.castSucc))
                  (redVId K (vi i) (eSlot t.succ)) = true := by
                simp only [redHasEdge_eq]; simp [hu1_v, hu2_v, hnd_e]
              exact redEdgeAllows_nd M (redEdgeAllows_of_isSatisfyingAssignment M hK hsat hedge)
                hnd_e
            have hqK_pol : (eqs 0).pol < 3 := by
              have hu1_v := redIsVertex_redVId hvi_lt (heSlot_lt 0) hnvi (Or.inl hvi_ne0)
              have hdom := ((mem_redBuild_domains M input S B L K (K * L) Alt T₀ _ _).mp
                (hsat.1 _ ((mem_redBuild_vertices M input S B L K (K * L) Alt T₀ _).mpr hu1_v))).2
              have hlt : η (redVId K (vi i) (eSlot 0)) < domCount Ncfg L (K * L) B Alt := by
                by_contra hge
                dsimp only [Ncfg] at hge
                simp only [redInDom_eq] at hdom
                simp only [hge, ↓reduceIte] at hdom; cases hdom
              exact (unpackDom_inRange hNpos hlt).2.2.2.2.2.2
            obtain ⟨cEnd, hsuppE, hcfgE, houtE, hprep⟩ :=
              chain_exist_segments M (2 * K + 1) eqs c_i hsupp_i
                (by rw [heqs0]; exact hcfg_i) hqK_pol hrelE_step
            -- Establish telescoping stack lengths on all `3 * K + 1` slots of `vi i`
            have hgu_tele := guidedEntry_stackLen_telescope M (hguided i)
            have htele : ∀ j : Fin (3 * K + 1),
                (val (redVId K (vi i) (redChildSlot K j))).stackLen =
                  (if _h0 : j.1 = 0 then c.output.length
                   else (val (redVId K (vi i) (redChildSlot K ⟨j.1 - 1, by omega⟩))).stackLen) +
                    pushLen (val (redVId K (vi i) (redChildSlot K j))).push := by
              intro j
              by_cases hjK : j.1 < K
              · have hs : redChildSlot K j = j.1 + 1 := by
                  simp [redChildSlot_eq, show j.1 < 3 * K by omega]
                rw [hs]
                have hgt := (hgu_tele ⟨j.1, hjK⟩).2
                by_cases hj0 : j.1 = 0
                · simp only [hj0, ↓reduceDIte] at hgt ⊢; rw [hstk]; exact hgt
                · simp only [hj0, ↓reduceDIte] at hgt ⊢
                  have hsp : redChildSlot K ⟨j.1 - 1, by omega⟩ = (j.1 - 1) + 1 := by
                    simp only [redChildSlot_eq, show j.1 - 1 < 3 * K by omega, ↓reduceIte]
                  rw [hsp]; exact hgt
              · have hne0 : j.1 ≠ 0 := by omega
                simp only [hne0, ↓reduceDIte]
                have hrel_j := (relE_props M (hrelE_step ⟨j.1 - K, by omega⟩)).2.2.2.1
                have hs_cur : eSlot (⟨j.1 - K, by omega⟩ : Fin (2 * K + 1)).succ =
                    redChildSlot K j := by
                  unfold eSlot; simp only [redChildSlot_eq]
                  by_cases hj3K : j.1 < 3 * K
                  · simp only [Fin.val_succ, hj3K, ↓reduceIte,
                      show j.1 - K + 1 < 2 * K + 1 by omega]; omega
                  · simp only [Fin.val_succ, hj3K, ↓reduceIte,
                      show ¬ j.1 - K + 1 < 2 * K + 1 by omega]
                have hs_prev : eSlot (⟨j.1 - K, by omega⟩ : Fin (2 * K + 1)).castSucc =
                    redChildSlot K ⟨j.1 - 1, by omega⟩ := by
                  unfold eSlot; simp only [redChildSlot_eq]
                  simp only [Fin.val_castSucc, show j.1 - K < 2 * K + 1 by omega,
                    show j.1 - 1 < 3 * K by omega, ↓reduceIte]; omega
                dsimp only [eqs] at hrel_j
                rw [hs_cur, hs_prev] at hrel_j
                exact hrel_j
            have hout_all : cEnd.output = c.output ++
                (List.ofFn fun j : Fin (3 * K + 1) =>
                  decPush (val (redVId K (vi i) (redChildSlot K j))).push).flatten := by
              rw [houtE, hout_i, List.append_assoc]
              congr 1
              have hsplit : (List.ofFn fun j : Fin (3 * K + 1) =>
                  decPush (val (redVId K (vi i) (redChildSlot K j))).push) =
                  (List.ofFn fun j : Fin K => decPush (qs i j).push) ++
                    List.ofFn fun t : Fin (2 * K + 1) => decPush (eqs t.succ).push := by
                apply List.ext_getElem
                · simp; omega
                · intro t ht1 ht2
                  simp only [List.length_ofFn] at ht1
                  simp only [List.getElem_ofFn]
                  by_cases htK : t < K
                  · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact htK),
                      List.getElem_ofFn]
                    have hs : redChildSlot K ⟨t, by omega⟩ = t + 1 := by
                      simp [redChildSlot_eq, show t < 3 * K by omega]
                    rw [hs]
                  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
                    have hs : redChildSlot K ⟨t, by omega⟩ =
                        eSlot (⟨t - (List.ofFn fun j : Fin K => decPush (qs i j).push).length,
                          by simp only [List.length_ofFn]; omega⟩ : Fin (2 * K + 1)).succ := by
                      simp only [List.length_ofFn, redChildSlot_eq, eSlot, Fin.val_succ]
                      by_cases ht3K : t < 3 * K
                      · simp only [ht3K, show t - K + 1 < 2 * K + 1 by omega, ↓reduceIte]; omega
                      · simp only [ht3K, show ¬ t - K + 1 < 2 * K + 1 by omega, ↓reduceIte]
                    rw [hs]
              rw [hsplit, List.flatten_append]
            have hstk_end : cEnd.output.length = (val (redVId K (vi i) 0)).stackLen := by
              have hpref : ∀ m (hm : m ≤ 3 * K + 1),
                  c.output.length + ((List.ofFn fun j : Fin (3 * K + 1) =>
                    decPush (val (redVId K (vi i) (redChildSlot K j))).push).take
                      m).flatten.length =
                    if _h0 : m = 0 then c.output.length
                    else (val (redVId K (vi i) (redChildSlot K ⟨m - 1, by omega⟩))).stackLen := by
                intro m; induction m with
                | zero => intro _; simp
                | succ m ihm =>
                  intro hm
                  rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatten_append,
                    List.flatten_singleton, List.length_append, ← Nat.add_assoc, ihm (by omega),
                    List.getElem_ofFn, decPush_length]
                  have ht := htele ⟨m, by omega⟩
                  by_cases hm0 : m = 0
                  · subst hm0; simpa using ht.symm
                  · simp only [hm0, ↓reduceDIte, Nat.add_sub_cancel] at ht ⊢; exact ht.symm
              have h1 := hpref (3 * K + 1) le_rfl
              rw [List.take_of_length_le (by simp)] at h1
              simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at h1
              rw [hout_all, List.length_append, h1]
              simp [redChildSlot_eq]
            have hchunks_end : StackChunksOk w K val (vi i) cEnd.output := by
              rw [hout_all]
              exact stackChunksOk_extend_child hw i.2 hchunks htele
            set pre_i := pre ++ [true] ++ (cs.take i.1).flatMap encOrderedTreeAux
            set suf_i := (cs.drop (i.1 + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf
            have hw_i : w = pre_i ++ encOrderedTreeAux cs[i.1] ++ suf_i := by
              rw [hw]; exact encOrderedTreeAux_split_child pre suf cs i.1 i.2
            have hpre_i_len : pre_i.length = vi i := by
              simp only [pre_i, vi, v, List.length_append, List.length_singleton]
            obtain ⟨TEnd, hEa, hEws, hEst, hEnd, hEco, hEalt⟩ :=
              redBackward_sub M hK hsat cs[i.1] pre_i suf_i hw_i cEnd hsuppE
                (by rw [hpre_i_len]; exact hcfgE.trans (congrArg DomTuple.cfg heqsL))
                (by rw [hpre_i_len]; exact hstk_end)
                (by rw [hpre_i_len]; exact hchunks_end)
            obtain ⟨T_i, hia, hiws, hist, hind, hico, hialt⟩ :=
              hprep TEnd hEa hEws hEst (by rw [heqsL, ← hpre_i_len]; exact hEnd)
                (by rw [heqsL, ← hpre_i_len]; exact hEco)
                (by rw [heqsL, ← hpre_i_len]; exact hEalt)
            rw [heqs0] at hind hico hialt
            exact ⟨T_i, hia, hiws, hist, hind, hico, hialt⟩)
      exact ⟨T, hTa, hTws, hTst, hTnd, hTco, hTalt⟩
termination_by sub => sizeOf sub
decreasing_by exact orderedTree_sizeOf_child_red i.2

/-- Backward correctness of `redMap`: if `redMap M enc κ Tfam f d a ∈ BinCSPTD`, then `a ∈ A`. -/
public theorem mem_of_redMap_mem {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    {Tfam : ℕ × ℕ → OrderedTree} {f : ℕ → ℕ} {d : ℕ}
    (hdec : AROSMDecidesWith M enc A
      (fun a => f (κ a) + d * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) + d * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a)))
    {a : α} (hmem : redMap M enc κ Tfam f d a ∈ BinCSPTD) :
    a ∈ A := by
  set input := enc a
  set L := Nat.log2 input.length + 1
  set S := f (κ a) + d * L
  set K := max (f (κ a)) 1
  set T₀ := Tfam (input.length, κ a)
  set w := encOrderedTree T₀
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  have hK : 1 ≤ K := le_max_right _ _
  obtain ⟨_, η, hsat⟩ := hmem
  by_cases hf0 : f (κ a) = 0
  · -- Impossible: `ADom = 0`, so every leaf vertex `(ℓ, 0)` has empty domain
    exfalso
    obtain ⟨ℓ, hℓ_lt, hℓ_node, hℓ_leaf⟩ := exists_dyckLeaf T₀
    have hℓ_vert : redIsVertex w K (redVId K ℓ 0) = true :=
      redIsVertex_redVId hℓ_lt (redSlotCount_pos K) hℓ_node (Or.inr rfl)
    have hdom := ((mem_redBuild_domains M input S S L K (f (κ a) * L) (f (κ a)) T₀ _ _).mp
      (hsat.1 _ ((mem_redBuild_vertices M input S S L K (f (κ a) * L) (f (κ a)) T₀ _).mpr
        hℓ_vert))).2
    simp only [redInDom_eq] at hdom
    by_cases hlt : η (redVId K ℓ 0) < domCount (cfgCount (Fintype.card State) k input.length S)
        L (K * L) S (f (κ a))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), redVNode_redVId (redSlotCount_pos K),
        redVSlot_redVId (redSlotCount_pos K), hf0, zero_mul] at hdom
      simp only [hℓ_leaf, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hdom
      omega
    · simp only [hlt, ↓reduceIte] at hdom; cases hdom
  · have hK_eq : K = f (κ a) := max_eq_left (by omega)
    have hsat' : (redBuildBinCSPTD M input S S L K (K * L) K T₀).csp.IsSatisfyingAssignment η := by
      simpa [redMap_eq, redOfPair_eq, input, L, S, K, T₀, hK_eq] using hsat
    have h0_lt : 0 < w.length := by
      rw [show w = encOrderedTreeAux T₀ from encOrderedTree_apply T₀]
      have := encOrderedTreeAux_len_ge_two T₀; omega
    have h0_node : dyckIsNode w 0 = true := by
      rw [show w = encOrderedTreeAux T₀ from encOrderedTree_apply T₀]
      simp only [dyckIsNode_eq]; rw [encOrderedTreeAux_head_true]; rfl
    have h0_vert : redIsVertex w K (redVId K 0 0) = true :=
      redIsVertex_redVId h0_lt (redSlotCount_pos K) h0_node (Or.inr rfl)
    have h0_dom := ((mem_redBuild_domains M input S S L K (K * L) K T₀ _ _).mp
      (hsat'.1 _ ((mem_redBuild_vertices M input S S L K (K * L) K T₀ _).mpr h0_vert))).2
    have hη0_lt : η (redVId K 0 0) < domCount Ncfg L (K * L) S K := by
      by_contra hge
      dsimp only [Ncfg] at hge
      simp only [redInDom_eq] at h0_dom
      simp only [hge, ↓reduceIte] at h0_dom; cases h0_dom
    have hval0 : unpackDom (cfgCount (Fintype.card State) k input.length S)
        L (K * L) S K (η (redVId K 0 0)) = redInitDom M input.length S := by
      simp only [redInDom_eq] at h0_dom
      dsimp only [Ncfg] at hη0_lt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hη0_lt),
        redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)] at h0_dom
      simp only [and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h0_dom
      exact h0_dom.1.2
    have hw_root : w = [] ++ encOrderedTreeAux T₀ ++ [] := by
      simp [w, encOrderedTree_apply]
    obtain ⟨T, hTa, hTws, hTst, hTnd, hTco, hTalt⟩ :=
      redBackward_sub M hK hsat' T₀ [] [] hw_root (M.initCfg input)
        (supportedIn_init M input S)
        (by simp only [List.length_nil, hval0, redInitDom_eq, encodeCfg_init])
        (by simp only [List.length_nil, hval0, redInitDom_eq]; rfl)
        (stackChunksOk_root M hval0)
    rw [hdec a]
    refine ⟨T, hTa, hTws, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [← hK_eq]; exact hTst
    · simp only [List.length_nil, hval0, redInitDom_eq, Nat.zero_add] at hTnd
      dsimp only; rw [← hK_eq]; exact hTnd
    · simp only [List.length_nil, hval0, redInitDom_eq, Nat.zero_add] at hTco
      exact hTco
    · simp only [List.length_nil, hval0, redInitDom_eq, domPolToOption_zero, Nat.zero_add] at hTalt
      dsimp only; rw [← hK_eq]; exact hTalt

/-! ### Main Theorem: Lemma `lem:regular-reduction` -/

/-- **Lemma `lem:regular-reduction`** (`arXiv:2208.12543` lines 650–725):
every parameterized problem `(A, κ)` decided by a finite-state regular AROSM (with
logspace-computable parameterization `κ`) belongs to `XSLP`. -/
public theorem mem_XSLP_of_regularAROSM {k : ℕ} {State α : Type} [Finite State]
    (M : AROSM k State) {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    (hκ : ComputableInLogSpace κ enc encNat)
    (hreg : IsRegularAROSM M enc κ A) :
    A ∈ XSLP enc κ := by
  let : Fintype State := Fintype.ofFinite State
  obtain ⟨_, Tfam, f, d, hf, hTfam, hdepth, hdec, hcomp⟩ := hreg
  let f1 : ℕ → ℕ := fun m => max (f m) 1
  have hf1 : ComputableNat f1 := ComputableNat.max hf (ComputableNat.const 1)
  let hParam : ℕ → ℕ := fun m => 3 * f1 m ^ 2 + f1 m
  have hhParam : ComputableNat hParam := by
    have h := ComputableNat.add
      (ComputableNat.mul (ComputableNat.const 3) (ComputableNat.mul hf1 hf1)) hf1
    refine h.congr fun m => ?_
    change 3 * f1 m ^ 2 + f1 m = 3 * (f1 m * f1 m) + f1 m
    ring
  refine ⟨redMap M enc κ Tfam f d, hParam, hhParam,
    computableInPL_redMap M hf hκ hTfam, fun a => le_rfl, fun a =>
      ⟨redMap_mem_of_mem M hdepth hcomp, mem_of_redMap_mem M hdec⟩⟩

end Papers.arxiv_2208_12543

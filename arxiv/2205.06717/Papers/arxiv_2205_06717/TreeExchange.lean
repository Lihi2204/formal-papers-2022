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
# Minimal $m$-Tree-Connected Subgraphs and Edge Exchange for arXiv:2205.06717

This module formalizes the minimal $m$-tree-connected subgraph existence theorem, the
Nash–Williams–Tutte edge exchange lemma, and the $K_4$ ambient-subgraph counterexample for Morteza
Hasanvand's paper *The existence of $m$-tree-connected $(g, f + f' - m)$-factors using
$(g, f)$-factors and $m$-tree-connected $(m, f')$-factors* (`arXiv:2205.06717v1`). All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06717.exists_isMinTreeConnectedWith`: every finite $m$-tree-connected
  multigraph `H` containing `x` and `y` admits a minimal $m$-tree-connected subgraph `Q ≤ H`
  containing `x` and `y`.
* `Papers.arxiv_2205_06717.isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith`:
  replacing any edge `e ∈ E(Q)` of a minimal $m$-tree-connected subgraph `Q ≤ H` containing `x`
  and `y` by an external link `f ∈ E(G) \ E(H)` between `x` and `y` preserves $m$-tree-connectivity.
* `Papers.arxiv_2205_06717.exists_minimal_isTreeConnected_subgraph_ambient_not_exchange`:
  $K_4$ counterexample showing that requiring `Q ≤ G` rather than `Q ≤ H` fails for `m = 1`.

## Source correspondence & formalization notes

* Section 3, Lemma 3.1 (, lines 358–360 of `arXiv:2205.06717v1`):
  `exists_isMinTreeConnectedWith`, `isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith`,
  `exists_minimal_isTreeConnected_subgraph_ambient_not_exchange`.
* Statement note (`main.tex`, line 359): the printed text writes "minimal $m$-tree-connected
  subgraph of $G$" instead of "of $H$", whereas Theorem 3.2 (lines 395, 427) applies the lemma
  with `Q ≤ H`. The literal `Q ≤ G` reading fails
  (`exists_minimal_isTreeConnected_subgraph_ambient_not_exchange`), and the intended `Q ≤ H` reading
  holds (`isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith`). See
  `Papers/arxiv_2205_06717/README.md` (`## Formalization Notes`).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Papers.arxiv_2205_06717

section MinTreeConnectedExchange

variable {α : Type u} {β : Type v}

/-- Every finite $m$-tree-connected multigraph `H` containing `x` and `y` admits a minimal
$m$-tree-connected subgraph `Q ≤ H` containing `x` and `y`. -/
theorem exists_isMinTreeConnectedWith {H : Graph α β} [Finite V(H)] [Finite E(H)]
    {m : ℕ} (hHm : H.IsTreeConnected m) {x y : α} (hx : x ∈ V(H)) (hy : y ∈ V(H)) :
    ∃ Q : Graph α β, IsMinTreeConnectedWith Q H m x y := by
  classical
  have hex : ∃ k : ℕ, ∃ Q : Graph α β,
      Q ≤ H ∧ x ∈ V(Q) ∧ y ∈ V(Q) ∧ Q.IsTreeConnected m ∧ V(Q).ncard + E(Q).ncard = k :=
    ⟨V(H).ncard + E(H).ncard, H, le_rfl, hx, hy, hHm, rfl⟩
  obtain ⟨Q, hQH, hxQ, hyQ, hQm, hQcard⟩ := Nat.find_spec hex
  refine ⟨Q, isMinTreeConnectedWith_iff.mpr
    ⟨hQH, hxQ, hyQ, hQm, fun Q' hQ'Q hxQ' hyQ' hQ'm ↦ ?_⟩⟩
  have hmin : Nat.find hex ≤ V(Q').ncard + E(Q').ncard :=
    Nat.find_min' hex ⟨Q', hQ'Q.trans hQH, hxQ', hyQ', hQ'm, rfl⟩
  have hVQ_fin : V(Q).Finite := (Set.toFinite V(H)).subset hQH.vertexSet_mono
  have hEQ_fin : E(Q).Finite := (Set.toFinite E(H)).subset hQH.edgeSet_mono
  have hV_le : V(Q').ncard ≤ V(Q).ncard := ncard_le_ncard hQ'Q.vertexSet_mono hVQ_fin
  have hE_le : E(Q').ncard ≤ E(Q).ncard := ncard_le_ncard hQ'Q.edgeSet_mono hEQ_fin
  exact (Graph.Compatible.of_le hQ'Q).ext
    (eq_of_subset_of_ncard_le hQ'Q.vertexSet_mono (by omega) hVQ_fin)
    (eq_of_subset_of_ncard_le hQ'Q.edgeSet_mono (by omega) hEQ_fin)

private lemma crossPartitionEdgeSet_eq_inter_of_le {K G : Graph α β} (hKG : K ≤ G)
    (P : Set (Set α)) :
    K.crossPartitionEdgeSet P = G.crossPartitionEdgeSet P ∩ E(K) := by
  ext e
  simp only [Graph.mem_crossPartitionEdgeSet_iff, mem_inter_iff]
  refine ⟨fun ⟨heK, u, v, huv, hP⟩ ↦ ⟨⟨hKG.edgeSet_mono heK, u, v, huv.mono hKG, hP⟩, heK⟩,
    fun ⟨⟨_, u, v, huv, hP⟩, heK⟩ ↦ ⟨heK, u, v, (hKG.isLink_iff heK).mpr huv, hP⟩⟩

private lemma induce_restrict_comm (K : Graph α β) (F : Set β) (U : Set α) :
    (K.restrict F).induce U = (K.induce U).restrict F := by
  refine Graph.ext (by simp) fun e u v ↦ ?_
  simp only [Graph.induce_isLink, Graph.restrict_isLink]
  tauto

private lemma sum_ncard_sdiff_one_of_isVertexPartition {K : Graph α β} [Finite V(K)]
    {P : Set (Set α)} (hP : K.IsVertexPartition P) :
    (∑ U ∈ hP.finite.toFinset, (U.ncard - 1)) + P.ncard = V(K).ncard := by
  classical
  let Pfin : Finset (Set α) := hP.finite.toFinset
  have hVK_fin : V(K).Finite := Set.toFinite V(K)
  have hU_pos : ∀ U ∈ Pfin, 1 ≤ U.ncard := fun U hU ↦ by
    have hUP : U ∈ P := hP.finite.mem_toFinset.mp hU
    exact (ncard_pos (hVK_fin.subset (hP.subset_vertexSet hUP))).mpr (hP.nonempty_of_mem hUP)
  have hcard_one : ∑ _U ∈ Pfin, (1 : ℕ) = Pfin.card := by simp
  have hsum_add : (∑ U ∈ Pfin, (U.ncard - 1)) + Pfin.card = ∑ U ∈ Pfin, U.ncard := by
    rw [← hcard_one, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun U hU ↦ Nat.sub_add_cancel (hU_pos U hU)
  have hPcard : Pfin.card = P.ncard := (ncard_eq_toFinset_card P hP.finite).symm
  rw [← hPcard, hsum_add]
  let toFin : Set α → Finset α := fun U ↦ (hVK_fin.subset (inter_subset_right (s := U))).toFinset
  have htoFin_coe : ∀ U ∈ Pfin, ((toFin U : Finset α) : Set α) = U := fun U hU ↦ by
    have hUP : U ∈ P := hP.finite.mem_toFinset.mp hU
    ext z
    simp only [toFin, Finset.mem_coe, Finite.mem_toFinset, mem_inter_iff, and_iff_left_iff_imp]
    exact fun hz ↦ hP.subset_vertexSet hUP hz
  have hsum_fin : ∑ U ∈ Pfin, U.ncard = ∑ U ∈ Pfin, (toFin U).card :=
    Finset.sum_congr rfl fun U hU ↦ by rw [← ncard_coe_finset, htoFin_coe U hU]
  have hdisj_fin : (Pfin : Set (Set α)).PairwiseDisjoint toFin := by
    intro U₁ hU₁ U₂ hU₂ hne
    change Disjoint (toFin U₁) (toFin U₂)
    rw [← Finset.disjoint_coe, htoFin_coe U₁ hU₁, htoFin_coe U₂ hU₂]
    exact hP.pairwiseDisjoint (hP.finite.mem_toFinset.mp hU₁) (hP.finite.mem_toFinset.mp hU₂) hne
  have hbiU : ((Pfin.biUnion toFin : Finset α) : Set α) = V(K) := by
    ext z
    simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe]
    refine ⟨fun ⟨U, hU, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rw [← Finset.mem_coe, htoFin_coe U hU] at hz
      exact hP.subset_vertexSet (hP.finite.mem_toFinset.mp hU) hz
    · obtain ⟨U, hUP, hzU⟩ := hP.exists_mem hz
      have hUf : U ∈ Pfin := hP.finite.mem_toFinset.mpr hUP
      exact ⟨U, hUf, by rwa [← Finset.mem_coe, htoFin_coe U hUf]⟩
  rw [hsum_fin, ← Finset.card_biUnion hdisj_fin, ← ncard_coe_finset, hbiU]

private lemma ncard_edgeSet_eq_cross_add_sum_induce {T : Graph α β} [Finite V(T)] [Finite E(T)]
    {P : Set (Set α)} (hP : T.IsVertexPartition P) :
    E(T).ncard =
      (T.crossPartitionEdgeSet P).ncard + ∑ U ∈ hP.finite.toFinset, E(T.induce U).ncard := by
  classical
  let Pfin : Finset (Set α) := hP.finite.toFinset
  have hET_fin : E(T).Finite := Set.toFinite E(T)
  let toFinE : Set β → Finset β := fun S ↦ (hET_fin.subset (inter_subset_right (s := S))).toFinset
  have hcoe_ind : ∀ U ∈ Pfin, ((toFinE E(T.induce U) : Finset β) : Set β) = E(T.induce U) := by
    intro U hU
    have hUP : U ∈ P := hP.finite.mem_toFinset.mp hU
    ext e
    simp only [toFinE, Finset.mem_coe, Finite.mem_toFinset, mem_inter_iff, and_iff_left_iff_imp]
    exact fun he ↦ (T.induce_le (hP.subset_vertexSet hUP)).edgeSet_mono he
  have hdisj_ind : (Pfin : Set (Set α)).PairwiseDisjoint (fun U ↦ toFinE E(T.induce U)) := by
    intro U₁ hU₁ U₂ hU₂ hne
    change Disjoint (toFinE E(T.induce U₁)) (toFinE E(T.induce U₂))
    rw [← Finset.disjoint_coe, hcoe_ind U₁ hU₁, hcoe_ind U₂ hU₂]
    refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨x₁, y₁, hx₁y₁, hx₁, -⟩ := he₁
    obtain ⟨x₂, y₂, hx₂y₂, hx₂, hy₂⟩ := he₂
    have hU₁P : U₁ ∈ P := hP.finite.mem_toFinset.mp hU₁
    have hU₂P : U₂ ∈ P := hP.finite.mem_toFinset.mp hU₂
    rcases hx₁y₁.eq_and_eq_or_eq_and_eq hx₂y₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (hP.eq_of_mem hU₁P hU₂P hx₁ hx₂)
    · exact hne (hP.eq_of_mem hU₁P hU₂P hx₁ hy₂)
  let innerSet : Set β := ⋃ U ∈ Pfin, E(T.induce U)
  have hinner_coe : ((Pfin.biUnion (fun U ↦ toFinE E(T.induce U)) : Finset β) : Set β) =
      innerSet := by
    ext e
    simp only [Finset.coe_biUnion, mem_iUnion, innerSet]
    exact ⟨fun ⟨U, hU, he⟩ ↦ ⟨U, Finset.mem_coe.mp hU, hcoe_ind U (Finset.mem_coe.mp hU) ▸ he⟩,
      fun ⟨U, hU, he⟩ ↦ ⟨U, Finset.mem_coe.mpr hU, (hcoe_ind U hU).symm ▸ he⟩⟩
  have hsum_inner : innerSet.ncard = ∑ U ∈ Pfin, E(T.induce U).ncard := by
    rw [← hinner_coe, ncard_coe_finset, Finset.card_biUnion hdisj_ind]
    exact Finset.sum_congr rfl fun U hU ↦ by rw [← ncard_coe_finset, hcoe_ind U hU]
  have hdisj_cross : Disjoint (T.crossPartitionEdgeSet P) innerSet := by
    refine disjoint_left.mpr fun e hec hei ↦ ?_
    obtain ⟨U, hU, x, y, hxy, hxU, hyU⟩ := by simpa [innerSet] using hei
    exact (Graph.mem_crossPartitionEdgeSet_iff_of_isLink hxy).mp hec U
      (hP.finite.mem_toFinset.mp hU) ⟨hxU, hyU⟩
  have hunion_eq : T.crossPartitionEdgeSet P ∪ innerSet = E(T) := by
    refine Subset.antisymm
      (union_subset (T.crossPartitionEdgeSet_subset_edgeSet P) ?_) fun e he ↦ ?_
    · rintro e ⟨_, ⟨U, rfl⟩, _, ⟨hU, rfl⟩, heU⟩
      exact (T.induce_le (hP.subset_vertexSet (hP.finite.mem_toFinset.mp hU))).edgeSet_mono heU
    · by_cases hec : e ∈ T.crossPartitionEdgeSet P
      · exact Or.inl hec
      · obtain ⟨x, y, hxy⟩ := T.exists_isLink_of_mem_edgeSet he
        rw [Graph.mem_crossPartitionEdgeSet_iff_of_isLink hxy] at hec
        push Not at hec
        obtain ⟨U, hUP, hxU, hyU⟩ := hec
        exact Or.inr (mem_biUnion (hP.finite.mem_toFinset.mpr hUP) ⟨x, y, hxy, hxU, hyU⟩)
  rw [← hunion_eq, ncard_union_eq hdisj_cross (T.finite_crossPartitionEdgeSet P)
    (hET_fin.subset (hunion_eq ▸ subset_union_right)), hsum_inner]

private lemma isTreeConnected_induce_of_ncard_crossPartitionEdgeSet_le {K : Graph α β}
    [Finite V(K)] [Finite E(K)] {m : ℕ} (hm : 0 < m) (hKm : K.IsTreeConnected m)
    {P : Set (Set α)} (hP : K.IsVertexPartition P)
    (hcross : (K.crossPartitionEdgeSet P).ncard ≤ m * (P.ncard - 1)) :
    ∀ U ∈ P, (K.induce U).IsTreeConnected m := by
  classical
  obtain ⟨Ts, hTs, hdisj⟩ := (Graph.isTreeConnected_def K m).mp hKm
  let Pfin : Finset (Set α) := hP.finite.toFinset
  have hVK_ne : V(K).Nonempty := hKm.nonempty hm
  have hP_pos : 1 ≤ P.ncard := hP.ncard_pos hVK_ne
  have hP_le_V : P.ncard ≤ V(K).ncard := hP.ncard_le_ncard_vertexSet
  have hsumV : (∑ U ∈ Pfin, (U.ncard - 1)) + P.ncard = V(K).ncard :=
    sum_ncard_sdiff_one_of_isVertexPartition hP
  have hVK_fin : V(K).Finite := Set.toFinite V(K)
  have hEK_fin : E(K).Finite := Set.toFinite E(K)
  have hTi_bound : ∀ (i : Fin m),
      (∀ U ∈ Pfin, E((K.restrict (Ts i)).induce U).ncard ≤ U.ncard - 1 ∧
        (E((K.restrict (Ts i)).induce U).ncard = U.ncard - 1 →
          ((K.restrict (Ts i)).induce U).IsTree)) ∧
      P.ncard - 1 ≤ ((K.restrict (Ts i)).crossPartitionEdgeSet P).ncard := by
    intro i
    have hTi_tree : (K.restrict (Ts i)).IsTree := (hTs i).2.isTree
    have hVTi : V(K.restrict (Ts i)) = V(K) := Graph.vertexSet_restrict K (Ts i)
    have hPTi : (K.restrict (Ts i)).IsVertexPartition P := hP.of_vertexSet_eq hVTi.symm
    have hU_step : ∀ U ∈ Pfin, E((K.restrict (Ts i)).induce U).ncard ≤ U.ncard - 1 ∧
        (E((K.restrict (Ts i)).induce U).ncard = U.ncard - 1 →
          ((K.restrict (Ts i)).induce U).IsTree) := by
      intro U hU
      have hUP : U ∈ P := hP.finite.mem_toFinset.mp hU
      have hU_sub : U ⊆ V(K.restrict (Ts i)) := hVTi.symm ▸ hP.subset_vertexSet hUP
      have hUF : ((K.restrict (Ts i)).induce U).IsForest :=
        hTi_tree.isForest.anti ((K.restrict (Ts i)).induce_le hU_sub)
      have hVU_fin : Finite V((K.restrict (Ts i)).induce U) :=
        (hVK_fin.subset (hP.subset_vertexSet hUP)).to_subtype
      have hVU_ne : V((K.restrict (Ts i)).induce U).Nonempty := by
        rw [Graph.vertexSet_induce]; exact hP.nonempty_of_mem hUP
      have hcc_pos : 1 ≤ ((K.restrict (Ts i)).induce U).componentCount :=
        Nat.pos_of_ne_zero (Graph.componentCount_eq_zero_iff.not.mpr hVU_ne.ne_empty)
      have hident := hUF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
      rw [Graph.vertexSet_induce] at hident
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hcc1 : ((K.restrict (Ts i)).induce U).componentCount = 1 := by omega
      exact (Graph.isTree_def _).mpr ⟨Graph.componentCount_eq_one_iff.mp hcc1, hUF⟩
    have hTi_edges := ncard_edgeSet_eq_cross_add_sum_induce hPTi
    have hPF_eq : hPTi.finite.toFinset = Pfin := by ext; simp [Pfin]
    rw [hPF_eq] at hTi_edges
    have hTi_Vcard := hTi_tree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hVTi] at hTi_Vcard
    have hsum_le : ∑ U ∈ Pfin, E((K.restrict (Ts i)).induce U).ncard ≤
        ∑ U ∈ Pfin, (U.ncard - 1) := Finset.sum_le_sum fun U hU ↦ (hU_step U hU).1
    exact ⟨hU_step, by omega⟩
  have hcross_sum_le :
      ∑ i : Fin m, ((K.restrict (Ts i)).crossPartitionEdgeSet P).ncard ≤
        (K.crossPartitionEdgeSet P).ncard := by
    let toFinC : Fin m → Finset β := fun i ↦
      (hEK_fin.subset (((K.restrict (Ts i)).crossPartitionEdgeSet_subset_edgeSet P).trans
        Graph.restrict_le.edgeSet_mono)).toFinset
    have hcoeC : ∀ i, ((toFinC i : Finset β) : Set β) =
        (K.restrict (Ts i)).crossPartitionEdgeSet P := fun i ↦ by ext e; simp [toFinC]
    have hdisjC : (((Finset.univ : Finset (Fin m)) : Set (Fin m))).PairwiseDisjoint toFinC := by
      intro i _ j _ hij
      change Disjoint (toFinC i) (toFinC j)
      rw [← Finset.disjoint_coe, hcoeC i, hcoeC j,
        crossPartitionEdgeSet_eq_inter_of_le Graph.restrict_le,
        crossPartitionEdgeSet_eq_inter_of_le Graph.restrict_le,
        Graph.edgeSet_restrict, Graph.edgeSet_restrict]
      exact (hdisj hij).mono (inter_subset_right.trans inter_subset_right)
        (inter_subset_right.trans inter_subset_right)
    have hsubC : ((Finset.univ.biUnion toFinC : Finset β) : Set β) ⊆
        K.crossPartitionEdgeSet P := by
      intro e he; simp only [Finset.coe_biUnion, mem_iUnion] at he; obtain ⟨i, _, hi⟩ := he
      exact (crossPartitionEdgeSet_eq_inter_of_le Graph.restrict_le P ▸ hcoeC i ▸ hi).1
    have hle := ncard_le_ncard hsubC (K.finite_crossPartitionEdgeSet P)
    rw [ncard_coe_finset, Finset.card_biUnion hdisjC] at hle
    exact le_trans (Finset.sum_le_sum fun i _ ↦ by rw [← ncard_coe_finset, hcoeC i]) hle
  have hsum_const : ∑ _i : Fin m, (P.ncard - 1) = m * (P.ncard - 1) := by simp [Finset.sum_const]
  have hall_cross_eq : ∀ i : Fin m,
      ((K.restrict (Ts i)).crossPartitionEdgeSet P).ncard = P.ncard - 1 := by
    have hsum_eq : ∑ i : Fin m, ((K.restrict (Ts i)).crossPartitionEdgeSet P).ncard =
        ∑ _i : Fin m, (P.ncard - 1) :=
      le_antisymm (hcross_sum_le.trans (hcross.trans_eq hsum_const.symm))
        (Finset.sum_le_sum fun i _ ↦ (hTi_bound i).2)
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ (hTi_bound j).2).mp hsum_eq.symm i
      (Finset.mem_univ i)).symm
  intro U hUP
  have hU_mem : U ∈ Pfin := hP.finite.mem_toFinset.mpr hUP
  refine (Graph.isTreeConnected_def (K.induce U) m).mpr
    ⟨fun i ↦ E(K.induce U) ∩ Ts i, fun i ↦ ⟨inter_subset_left, ?_⟩, fun i j hij ↦ ?_⟩
  · rw [Graph.restrict_edgeSet_inter]
    refine (Graph.isSpanningTree_def _ _).mpr
      ⟨(K.induce U).restrict_isSpanningSubgraph (Ts i), ?_⟩
    rw [← induce_restrict_comm]
    have hPTi : (K.restrict (Ts i)).IsVertexPartition P :=
      hP.of_vertexSet_eq (Graph.vertexSet_restrict K (Ts i)).symm
    have hTi_edges := ncard_edgeSet_eq_cross_add_sum_induce hPTi
    have hPF_eq : hPTi.finite.toFinset = Pfin := by ext; simp [Pfin]
    rw [hPF_eq, hall_cross_eq i] at hTi_edges
    have hTi_Vcard := (hTs i).2.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [Graph.vertexSet_restrict] at hTi_Vcard
    have hsum_ind_eq : ∑ U ∈ Pfin, E((K.restrict (Ts i)).induce U).ncard =
        ∑ U ∈ Pfin, (U.ncard - 1) := by omega
    have hW_eq := (Finset.sum_eq_sum_iff_of_le fun W hW ↦ ((hTi_bound i).1 W hW).1).mp
      hsum_ind_eq U hU_mem
    exact ((hTi_bound i).1 U hU_mem).2 hW_eq
  · exact (hdisj hij).mono inter_subset_right inter_subset_right

/-- If `H` is an $m$-tree-connected spanning subgraph of a finite multigraph `G`, `f ∈ E(G) \ E(H)`
links `x` and `y` in `G`, and `Q` is a minimal $m$-tree-connected subgraph of `H` containing `x` and
`y`, then for every edge `e ∈ E(Q)`, replacing `e` by `f` in `H` yields an $m$-tree-connected
spanning subgraph `G.restrict ((E(H) \ {e}) ∪ {f})`. -/
theorem isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith
    {G H Q : Graph α β} [Finite V(G)] [Finite E(G)] {m : ℕ} {f e : β} {x y : α}
    (hH : H ≤s G) (hHm : H.IsTreeConnected m) (hf : G.IsLink f x y) (hfH : f ∉ E(H))
    (hQ : IsMinTreeConnectedWith Q H m x y) (he : e ∈ E(Q)) :
    (G.restrict ((E(H) \ {e}) ∪ {f})).IsTreeConnected m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Graph.isTreeConnected_zero _
  have hVH_fin : Finite V(H) := hH.le.finite_vertexSet
  have hEH_fin : Finite E(H) := hH.le.finite_edgeSet
  let B : Set β := (E(H) \ {e}) ∪ {f}
  let H' : Graph α β := G.restrict B
  have hB_sub : B ⊆ E(G) :=
    union_subset (sdiff_subset.trans hH.le.edgeSet_mono) (singleton_subset_iff.mpr hf.edge_mem)
  have hEH' : E(H') = B := by rw [Graph.edgeSet_restrict, inter_eq_right.mpr hB_sub]
  have hVG_ne : V(G).Nonempty := ⟨x, hf.left_mem⟩
  rw [H'.isTreeConnected_iff_forall_isVertexPartition (by simpa [H'] using hVG_ne) m]
  intro P hPH'
  have hPG : G.IsVertexPartition P := hPH'.of_vertexSet_eq (Graph.vertexSet_restrict G B)
  have hPH : H.IsVertexPartition P := hPG.of_vertexSet_eq hH.vertexSet_eq.symm
  have hH_nwt : m * (P.ncard - 1) ≤ (H.crossPartitionEdgeSet P).ncard :=
    (H.isTreeConnected_iff_forall_isVertexPartition (hH.vertexSet_eq.symm ▸ hVG_ne) m).mp hHm P hPH
  have hcrossH : H.crossPartitionEdgeSet P = G.crossPartitionEdgeSet P ∩ E(H) :=
    crossPartitionEdgeSet_eq_inter_of_le hH.le P
  have hcrossH' : H'.crossPartitionEdgeSet P = G.crossPartitionEdgeSet P ∩ B := by
    rw [crossPartitionEdgeSet_eq_inter_of_le Graph.restrict_le P, hEH']
  by_cases heP : e ∉ G.crossPartitionEdgeSet P
  · have hsub : H.crossPartitionEdgeSet P ⊆ H'.crossPartitionEdgeSet P := by
      rw [hcrossH, hcrossH']
      exact fun g ⟨hgP, hgH⟩ ↦ ⟨hgP, Or.inl ⟨hgH, fun hge ↦ heP (hge ▸ hgP)⟩⟩
    exact hH_nwt.trans (ncard_le_ncard hsub (H'.finite_crossPartitionEdgeSet P))
  push Not at heP
  have heH : e ∈ H.crossPartitionEdgeSet P := by rw [hcrossH]; exact ⟨heP, hQ.le.edgeSet_mono he⟩
  have hsdiff := ncard_sdiff_singleton_add_one heH (H.finite_crossPartitionEdgeSet P)
  by_cases hfP : f ∈ G.crossPartitionEdgeSet P
  · have hsub : insert f (H.crossPartitionEdgeSet P \ {e}) ⊆ H'.crossPartitionEdgeSet P := by
      rw [hcrossH, hcrossH']
      rintro g (hgf | ⟨⟨hgP, hgH⟩, hge⟩)
      · exact ⟨hgf ▸ hfP, Or.inr (mem_singleton_iff.mpr hgf)⟩
      · exact ⟨hgP, Or.inl ⟨hgH, hge⟩⟩
    have hf_not : f ∉ H.crossPartitionEdgeSet P \ {e} := fun h ↦
      hfH (H.crossPartitionEdgeSet_subset_edgeSet P h.1)
    have hins := ncard_insert_of_notMem hf_not (H.finite_crossPartitionEdgeSet P).sdiff
    have hle := ncard_le_ncard hsub (H'.finite_crossPartitionEdgeSet P)
    omega
  have hsub_sdiff : H.crossPartitionEdgeSet P \ {e} ⊆ H'.crossPartitionEdgeSet P := by
    rw [hcrossH, hcrossH']
    exact fun g ⟨⟨hgP, hgH⟩, hge⟩ ↦ ⟨hgP, Or.inl ⟨hgH, hge⟩⟩
  have hle_H' := ncard_le_ncard hsub_sdiff (H'.finite_crossPartitionEdgeSet P)
  suffices hstrict : m * (P.ncard - 1) + 1 ≤ (H.crossPartitionEdgeSet P).ncard by omega
  have hxy_same : ∃ S₀ ∈ P, x ∈ S₀ ∧ y ∈ S₀ := by
    simpa [Graph.mem_crossPartitionEdgeSet_iff_of_isLink hf] using hfP
  obtain ⟨S₀, hS₀P, hxS₀, hyS₀⟩ := hxy_same
  let Pin : Set (Set α) := {S ∈ P | (S ∩ V(Q)).Nonempty}
  let Pout : Set (Set α) := {S ∈ P | Disjoint S V(Q)}
  let PQ : Set (Set α) := (fun S ↦ S ∩ V(Q)) '' Pin
  have hPin_sub : Pin ⊆ P := fun _ h ↦ h.1
  have hPout_sub : Pout ⊆ P := fun _ h ↦ h.1
  have hS₀_in : S₀ ∈ Pin := ⟨hS₀P, ⟨x, hxS₀, hQ.left_mem⟩⟩
  have hQG : Q ≤ G := hQ.le.trans hH.le
  have hPQ_part : Q.IsVertexPartition PQ := by
    refine (Graph.isVertexPartition_def Q PQ).mpr ⟨?_, ?_, ?_⟩
    · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
      have hneS : S₁ ≠ S₂ := fun h ↦ hne (congrArg (fun S ↦ S ∩ V(Q)) h)
      exact (hPG.pairwiseDisjoint hS₁.1 hS₂.1 hneS).mono inter_subset_left inter_subset_left
    · rintro _ ⟨S, hS, rfl⟩; exact hS.2
    · ext z
      simp only [PQ, sUnion_image, mem_iUnion]
      refine ⟨fun ⟨_, _, hz⟩ ↦ hz.2, fun hzQ ↦ ?_⟩
      obtain ⟨S, hSP, hzS⟩ := hPG.exists_mem (hQG.vertexSet_mono hzQ)
      exact ⟨S, ⟨hSP, ⟨z, hzS, hzQ⟩⟩, hzS, hzQ⟩
  have hinj_PQ : InjOn (fun S : Set α ↦ S ∩ V(Q)) Pin := by
    intro S₁ hS₁ S₂ hS₂ heq
    change S₁ ∩ V(Q) = S₂ ∩ V(Q) at heq
    obtain ⟨z, hz₁⟩ := hS₁.2
    exact hPG.eq_of_mem hS₁.1 hS₂.1 hz₁.1 (heq ▸ hz₁).1
  have hPQ_card : PQ.ncard = Pin.ncard := hinj_PQ.ncard_image
  have hVQ_fin : Finite V(Q) := hQG.finite_vertexSet
  have hEQ_fin : Finite E(Q) := hQG.finite_edgeSet
  have hPQ_strict : m * (PQ.ncard - 1) + 1 ≤ (Q.crossPartitionEdgeSet PQ).ncard := by
    have hQ_nwt := (Q.isTreeConnected_iff_forall_isVertexPartition ⟨x, hQ.left_mem⟩ m).mp
      hQ.isTreeConnected PQ hPQ_part
    by_contra! hlt
    have hle_eq : (Q.crossPartitionEdgeSet PQ).ncard ≤ m * (PQ.ncard - 1) := by omega
    have hind := isTreeConnected_induce_of_ncard_crossPartitionEdgeSet_le hm hQ.isTreeConnected
      hPQ_part hle_eq (S₀ ∩ V(Q)) ⟨S₀, hS₀_in, rfl⟩
    have hQ_ind_eq : Q.induce (S₀ ∩ V(Q)) = Q :=
      hQ.eq_of_le (Q.induce_le inter_subset_right) ⟨hxS₀, hQ.left_mem⟩ ⟨hyS₀, hQ.right_mem⟩ hind
    have hVQ_sub : V(Q) ⊆ S₀ := fun z hz ↦
      ((by rwa [hQ_ind_eq] : z ∈ V(Q.induce (S₀ ∩ V(Q))))).1
    obtain ⟨u, v, huv⟩ := Q.exists_isLink_of_mem_edgeSet he
    exact (Graph.mem_crossPartitionEdgeSet_iff_of_isLink (huv.mono hQG)).mp heP S₀ hS₀P
      ⟨hVQ_sub huv.left_mem, hVQ_sub huv.right_mem⟩
  let W : Set α := ⋃₀ Pin
  let Ptilde : Set (Set α) := insert W Pout
  have hxW : x ∈ W := mem_sUnion.mpr ⟨S₀, hS₀_in, hxS₀⟩
  have hW_not_out : W ∉ Pout := fun hW ↦ disjoint_left.mp hW.2 hxW hQ.left_mem
  have hPin_disj_Pout : Disjoint Pin Pout :=
    disjoint_left.mpr fun _ hSin hSout ↦ not_disjoint_iff_nonempty_inter.mpr hSin.2 hSout.2
  have hPin_union_Pout : Pin ∪ Pout = P := by
    refine Subset.antisymm (union_subset hPin_sub hPout_sub) fun S hSP ↦ ?_
    by_cases hdisj : Disjoint S V(Q)
    · exact Or.inr ⟨hSP, hdisj⟩
    · exact Or.inl ⟨hSP, not_disjoint_iff_nonempty_inter.mp hdisj⟩
  have hP_card_split : P.ncard = Pin.ncard + Pout.ncard := by
    rw [← hPin_union_Pout,
      ncard_union_eq hPin_disj_Pout (hPG.finite.subset hPin_sub) (hPG.finite.subset hPout_sub)]
  have hPin_pos : 1 ≤ Pin.ncard := (ncard_pos (hPG.finite.subset hPin_sub)).mpr ⟨S₀, hS₀_in⟩
  have hPtilde_part : H.IsVertexPartition Ptilde := by
    refine (Graph.isVertexPartition_def H Ptilde).mpr ⟨?_, ?_, ?_⟩
    · refine (pairwiseDisjoint_insert_of_notMem hW_not_out).mpr
        ⟨hPG.pairwiseDisjoint.subset hPout_sub, fun S hSout ↦ ?_⟩
      change Disjoint W S
      rw [disjoint_sUnion_left]
      intro T hTin
      exact hPG.pairwiseDisjoint (hPin_sub hTin) (hPout_sub hSout)
        (fun hTS ↦ disjoint_left.mp hPin_disj_Pout hTin (hTS ▸ hSout))
    · rintro S (rfl | hSout)
      · exact ⟨x, hxW⟩
      · exact hPG.nonempty_of_mem (hPout_sub hSout)
    · rw [sUnion_insert, ← sUnion_union, hPin_union_Pout, hPG.sUnion_eq, hH.vertexSet_eq]
  have hPtilde_card : Ptilde.ncard = Pout.ncard + 1 :=
    ncard_insert_of_notMem hW_not_out (hPG.finite.subset hPout_sub)
  have hH_tilde_nwt : m * Pout.ncard ≤ (H.crossPartitionEdgeSet Ptilde).ncard := by
    have hnwt := (H.isTreeConnected_iff_forall_isVertexPartition (hH.vertexSet_eq.symm ▸ hVG_ne)
      m).mp hHm Ptilde hPtilde_part
    rwa [hPtilde_card, Nat.add_sub_cancel] at hnwt
  have hsub_Q : Q.crossPartitionEdgeSet PQ ⊆ H.crossPartitionEdgeSet P := by
    intro g hg
    obtain ⟨_, u, v, huv, hPQ_cross⟩ := Graph.mem_crossPartitionEdgeSet_iff.mp hg
    refine (Graph.mem_crossPartitionEdgeSet_iff_of_isLink (huv.mono hQ.le)).mpr
      fun S hSP ⟨huS, hvS⟩ ↦ ?_
    have hSin : S ∈ Pin := ⟨hSP, ⟨u, huS, huv.left_mem⟩⟩
    exact hPQ_cross (S ∩ V(Q)) ⟨S, hSin, rfl⟩ ⟨⟨huS, huv.left_mem⟩, ⟨hvS, huv.right_mem⟩⟩
  have hsub_tilde : H.crossPartitionEdgeSet Ptilde ⊆ H.crossPartitionEdgeSet P := by
    intro g hg
    obtain ⟨_, u, v, huv, hPt_cross⟩ := Graph.mem_crossPartitionEdgeSet_iff.mp hg
    refine (Graph.mem_crossPartitionEdgeSet_iff_of_isLink huv).mpr fun S hSP ⟨huS, hvS⟩ ↦ ?_
    rcases (hPin_union_Pout ▸ hSP : S ∈ Pin ∪ Pout) with hSin | hSout
    · exact hPt_cross W (mem_insert W Pout)
        ⟨subset_sUnion_of_mem hSin huS, subset_sUnion_of_mem hSin hvS⟩
    · exact hPt_cross S (mem_insert_of_mem W hSout) ⟨huS, hvS⟩
  have hdisj_cross : Disjoint (Q.crossPartitionEdgeSet PQ) (H.crossPartitionEdgeSet Ptilde) := by
    refine disjoint_left.mpr fun g hgQ hgHt ↦ ?_
    obtain ⟨_, u, v, huv, -⟩ := Graph.mem_crossPartitionEdgeSet_iff.mp hgQ
    obtain ⟨Su, hSuP, huSu⟩ := hPG.exists_mem (hQG.vertexSet_mono huv.left_mem)
    obtain ⟨Sv, hSvP, hvSv⟩ := hPG.exists_mem (hQG.vertexSet_mono huv.right_mem)
    have hSu_in : Su ∈ Pin := ⟨hSuP, ⟨u, huSu, huv.left_mem⟩⟩
    have hSv_in : Sv ∈ Pin := ⟨hSvP, ⟨v, hvSv, huv.right_mem⟩⟩
    exact (Graph.mem_crossPartitionEdgeSet_iff_of_isLink (huv.mono hQ.le)).mp hgHt W
      (mem_insert W Pout) ⟨subset_sUnion_of_mem hSu_in huSu, subset_sUnion_of_mem hSv_in hvSv⟩
  have hunion_le :
      (Q.crossPartitionEdgeSet PQ).ncard + (H.crossPartitionEdgeSet Ptilde).ncard ≤
        (H.crossPartitionEdgeSet P).ncard := by
    rw [← ncard_union_eq hdisj_cross (Q.finite_crossPartitionEdgeSet PQ)
      (H.finite_crossPartitionEdgeSet Ptilde)]
    exact ncard_le_ncard (union_subset hsub_Q hsub_tilde) (H.finite_crossPartitionEdgeSet P)
  have harith : m * (PQ.ncard - 1) + 1 + m * Pout.ncard = m * (P.ncard - 1) + 1 := by
    have hsub_add : Pin.ncard - 1 + Pout.ncard = Pin.ncard + Pout.ncard - 1 := by omega
    rw [hPQ_card, hP_card_split, ← hsub_add, Nat.mul_add]
    omega
  omega

end MinTreeConnectedExchange

/-- Counterexample on $K_4$ showing that if `Q` is merely a minimal $m$-tree-connected subgraph of
the ambient simple graph `G` (rather than of the factor `H`) containing `x` and `y`, then replacing
an edge `e ∈ E(Q)` in `H` by an external link `xy ∈ E(G) \ E(H)` can disconnect `H`: here
`m = 1 > 0`, `G = K_4` on `Fin 4` is simple, loopless, and finite, `H` is the spanning path
`0 - 2 - 1 - 3`, `f = s(0, 1) ∈ E(G) \ E(H)`, `Q` is the two-edge path `0 - 3 - 1` (minimal
connected in `G` containing `0` and `1`), and `e = s(1, 3) ∈ E(Q) ∩ E(H)`, yet `H - e + f` isolates
vertex `3`. -/
theorem exists_minimal_isTreeConnected_subgraph_ambient_not_exchange :
    ∃ (G H Q : Graph (Fin 4) (Sym2 (Fin 4))) (f e : Sym2 (Fin 4)),
      V(G).Finite ∧ E(G).Finite ∧ G.Simple ∧ G.Loopless ∧ 0 < (1 : ℕ) ∧
        H ≤s G ∧ H.IsTreeConnected 1 ∧ G.IsLink f 0 1 ∧ f ∉ E(H) ∧
        IsMinTreeConnectedWith Q G 1 0 1 ∧ e ∈ E(Q) ∧
        ¬ (G.restrict ((E(H) \ {e}) ∪ {f})).IsTreeConnected 1 := by
  let G : Graph (Fin 4) (Sym2 (Fin 4)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  let H : Graph (Fin 4) (Sym2 (Fin 4)) := G.restrict {s(0, 2), s(2, 1), s(1, 3)}
  let Q : Graph (Fin 4) (Sym2 (Fin 4)) :=
    (G.induce ({0, 1, 3} : Set (Fin 4))).restrict {s(0, 3), s(1, 3)}
  have hG_link : ∀ {u v : Fin 4}, u ≠ v → G.IsLink s(u, v) u v := fun huv ↦ by simp [G, huv]
  have hH_span : H ≤s G := G.restrict_isSpanningSubgraph _
  have hH02 : H.IsLink s(0, 2) 0 2 := ⟨by simp, hG_link (by decide)⟩
  have hH21 : H.IsLink s(2, 1) 2 1 := ⟨by simp, hG_link (by decide)⟩
  have hH13 : H.IsLink s(1, 3) 1 3 := ⟨by simp, hG_link (by decide)⟩
  have hH_conn : H.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have hr0 : ∀ w : Fin 4, H.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Graph.Reachable.refl (by simp [H, G])
      · exact hH02.reachable.trans hH21.reachable
      · exact hH02.reachable
      · exact (hH02.reachable.trans hH21.reachable).trans hH13.reachable
    exact ⟨⟨0, by simp [H, G]⟩, fun u v _ _ ↦ (hr0 u).symm.trans (hr0 v)⟩
  have hQG : Q ≤ G := Graph.restrict_le.trans (G.induce_le (subset_univ _))
  have hQ03 : Q.IsLink s(0, 3) 0 3 := ⟨by simp, hG_link (by decide), by simp, by simp⟩
  have hQ31 : Q.IsLink s(1, 3) 3 1 := ⟨by simp, (hG_link (by decide)).symm, by simp, by simp⟩
  have hVQ_mem : ∀ w ∈ V(Q), w = 0 ∨ w = 1 ∨ w = 3 := fun w hw ↦ by simpa [Q] using hw
  have hQ_conn : Q.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have hrQ : ∀ w ∈ V(Q), Q.Reachable 0 w := fun w hw ↦ by
      rcases hVQ_mem w hw with rfl | rfl | rfl
      · exact Graph.Reachable.refl (by simp [Q])
      · exact hQ03.reachable.trans hQ31.reachable
      · exact hQ03.reachable
    exact ⟨⟨0, by simp [Q]⟩, fun u v hu hv ↦ (hrQ u hu).symm.trans (hrQ v hv)⟩
  have hQ_min : IsMinTreeConnectedWith Q G 1 0 1 := by
    refine isMinTreeConnectedWith_iff.mpr
      ⟨hQG, by simp [Q], by simp [Q], Graph.isTreeConnected_one_iff_connected.mpr hQ_conn, ?_⟩
    intro Q' hQ'Q h0Q' h1Q' hQ'1
    have hQ'c : Q'.Connected := Graph.isTreeConnected_one_iff_connected.mp hQ'1
    have hs03_mem : s(0, 3) ∈ E(Q') := by
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hQ'c.reachable h0Q' h1Q')
      cases p with
      | @cons _ z _ g hg _ =>
        rcases hg.mono hQ'Q with ⟨hg_set, hgG, -, -⟩
        rcases hg_set with rfl | rfl
        · exact hg.edge_mem
        · rw [Graph.ofSimpleGraph_isLink] at hgG
          exact absurd (hgG.1 ▸ by simp : (0 : Fin 4) ∈ s(1, 3)) (by decide)
    have hs13_mem : s(1, 3) ∈ E(Q') := by
      obtain ⟨_, ⟨q⟩⟩ := Graph.reachable_def.mp (hQ'c.reachable h1Q' h0Q')
      cases q with
      | @cons _ z _ g hg _ =>
        rcases hg.mono hQ'Q with ⟨hg_set, hgG, -, -⟩
        rcases hg_set with rfl | rfl
        · rw [Graph.ofSimpleGraph_isLink] at hgG
          exact absurd (hgG.1 ▸ by simp : (1 : Fin 4) ∈ s(0, 3)) (by decide)
        · exact hg.edge_mem
    have h3Q' : (3 : Fin 4) ∈ V(Q') := ((hQ'Q.isLink_iff hs03_mem).mpr hQ03).right_mem
    have hV_eq : V(Q') = V(Q) := Subset.antisymm hQ'Q.vertexSet_mono fun w hw ↦ by
      rcases hVQ_mem w hw with rfl | rfl | rfl <;> assumption
    have hE_eq : E(Q') = E(Q) := Subset.antisymm hQ'Q.edgeSet_mono fun g hg ↦ by
      obtain ⟨u, v, huv⟩ := Q.exists_isLink_of_mem_edgeSet hg
      rcases huv.1 with rfl | rfl <;> assumption
    exact (Graph.Compatible.of_le hQ'Q).ext hV_eq hE_eq
  refine ⟨G, H, Q, s(0, 1), s(1, 3), Set.toFinite V(G), Set.toFinite E(G), inferInstance,
    inferInstance, Nat.zero_lt_one, hH_span, Graph.isTreeConnected_one_iff_connected.mpr hH_conn,
    hG_link (by decide), fun hfH ↦ by simpa using (hfH.2 : s(0, 1) ∈ ({s(0, 2), s(2, 1), s(1, 3)} :
      Set (Sym2 (Fin 4)))), hQ_min, hQ31.edge_mem, ?_⟩
  rw [Graph.isTreeConnected_one_iff_connected]
  intro hconn'
  obtain ⟨_, ⟨r⟩⟩ := Graph.reachable_def.mp
    (hconn'.reachable (x := 3) (y := 0) (by simp [G]) (by simp [G]))
  cases r with
  | @cons _ z _ g hg _ =>
    rcases hg with ⟨hg_mem, hgG⟩
    rw [Graph.ofSimpleGraph_isLink] at hgG
    have hsub : (E(H) \ {s(1, 3)}) ∪ {s(0, 1)} ⊆ {s(0, 2), s(2, 1), s(0, 1)} := by
      rintro k (⟨⟨_, hkH⟩, hk13⟩ | rfl) <;> simp_all; tauto
    have hg3 : s(3, z) ∈ ({s(0, 2), s(2, 1), s(0, 1)} : Set (Sym2 (Fin 4))) := hgG.1 ▸ hsub hg_mem
    fin_cases z <;> simp at hg3

end Papers.arxiv_2205_06717

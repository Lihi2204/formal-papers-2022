module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.TuranPartition

import Papers.arxiv_2206_05162.BlowUpEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Apex Extraction and Clean Split Sets for `arXiv:2206.05162`

This module formalizes the greedy apex-vertex extraction (`exists_max_apex_state`) and
matching-elimination clean split (`exists_clean_split_sets`) used in Section 3 of Cheng Chi and
Long-Tu Yuan's paper (`arXiv:2206.05162`), proved under standard Lean axioms:

1. **Maximum apex state (`exists_max_apex_state`)**: extracting a maximal subset `E` of size
   `s < treeBlowUpParamQ T p` completely joined to `p` shrinking pairwise-complete independent
   parts `B_s i`, so every vertex outside `E ∪ ⋃ i, B_s i` misses a part `B_s i` by a large
   margin.
2. **Clean split sets (`exists_clean_split_sets`)**: partitioning the remaining vertices into
   residual sets `C' i` (each disjoint and non-adjacent to `B' i`) and low-degree vertices `D_set`
   via matching elimination (`SimpleGraph.cliqueUnion`) and neighborhood-degree bounds.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-- Greedy extraction of a maximal apex set `E` of size `s < treeBlowUpParamQ T p` completely
joined to `p` pairwise-complete independent sets `B_s i` of size
`D ^ (2 * (treeBlowUpParamQ T p - s) + 2) * M`, such that every vertex outside `E ∪ ⋃ i, B_s i`
has strictly fewer than `D ^ (2 * (treeBlowUpParamQ T p - s)) * M` neighbors in some `B_s i`. -/
theorem exists_max_apex_state {W : Type*} [Fintype W] {T : SimpleGraph W}
    [Fintype T.edgeSet] (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p)
    {n D M : ℕ} (hD4 : 4 ≤ D)
    (hV_M : 2 * Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ M)
    {L : SimpleGraph (Fin n)} [DecidableRel L.Adj]
    (hL_free : (T.edgeBlowUp (p + 1)).Free L)
    (B₀ : Fin p → Finset (Fin n))
    (hB₀_card : ∀ i, (B₀ i).card = D ^ (2 * treeBlowUpParamQ T p + 2) * M)
    (hB₀_disj : Pairwise fun i j ↦ Disjoint (B₀ i) (B₀ j))
    (hB₀_ind : ∀ i, L.IsIndepSet (B₀ i : Set (Fin n)))
    (hB₀_adj : ∀ i j, i ≠ j → ∀ x ∈ B₀ i, ∀ y ∈ B₀ j, L.Adj x y) :
    ∃ (s : ℕ) (E : Finset (Fin n)) (B_s : Fin p → Finset (Fin n)),
      s < treeBlowUpParamQ T p ∧
      #E = s ∧
      (∀ i, (B_s i).card = D ^ (2 * (treeBlowUpParamQ T p - s) + 2) * M) ∧
      (∀ i, Disjoint E (B_s i)) ∧
      (Pairwise fun i j ↦ Disjoint (B_s i) (B_s j)) ∧
      (∀ i, L.IsIndepSet (B_s i : Set (Fin n))) ∧
      (∀ i j, i ≠ j → ∀ x ∈ B_s i, ∀ y ∈ B_s j, L.Adj x y) ∧
      (∀ x ∈ E, ∀ i, ∀ y ∈ B_s i, L.Adj x y) ∧
      ∀ x ∈ Finset.univ \ (E ∪ Finset.univ.biUnion B_s),
        ∃ i : Fin p, #(L.neighborFinset x ∩ B_s i) <
          D ^ (2 * (treeBlowUpParamQ T p - s)) * M := by
  classical
  let q := treeBlowUpParamQ T p
  let State : ℕ → Prop := fun s ↦ ∃ (E : Finset (Fin n)) (B : Fin p → Finset (Fin n)),
    #E = s ∧ (∀ i, (B i).card = D ^ (2 * (q - s) + 2) * M) ∧
    (∀ i, Disjoint E (B i)) ∧ (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
    (∀ i, L.IsIndepSet (B i : Set (Fin n))) ∧
    (∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, L.Adj x y) ∧
    (∀ x ∈ E, ∀ i, ∀ y ∈ B i, L.Adj x y)
  have hState0 : State 0 := by
    refine ⟨∅, B₀, Finset.card_empty, fun i ↦ ?_, fun _ ↦ Finset.disjoint_empty_left _,
      hB₀_disj, hB₀_ind, hB₀_adj, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    simpa [q] using hB₀_card i
  let Ss : Finset ℕ := (Finset.range (q + 1)).filter State
  have hS0 : 0 ∈ Ss := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hState0⟩
  let s : ℕ := Ss.max' ⟨0, hS0⟩
  have hs_mem : s ∈ Ss := Finset.max'_mem Ss ⟨0, hS0⟩
  have hs_filt := Finset.mem_filter.mp hs_mem
  rcases hs_filt with ⟨hs_range, E, B_s, hE_card, hBs_card, hEB_disj, hBs_disj,
    hBs_ind, hBs_adj, hEB_adj⟩
  have hs_le_q : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_range)
  have hs_lt_q : s < q := by
    by_contra! hge
    have hsq : s = q := le_antisymm hs_le_q hge
    obtain ⟨P₀, hP₀_mem, hP₀_bip, hP₀_q⟩ :=
      SimpleGraph.exists_mem_bipartite_indepCoveringNumber_eq
        (exists_mem_treeBlowUpDecompFamily_isBipartite hT hT_ne hp)
    rw [← treeBlowUpParamQ_def] at hP₀_q
    obtain ⟨A₀, hA₀_ic, hA₀_card⟩ :=
      SimpleGraph.exists_isIndepVertexCover_ncard_eq_indepCoveringNumber hP₀_bip
    have hA₀_q : A₀.ncard = q := hA₀_card.trans hP₀_q
    let _ : Fintype A₀ := Fintype.ofFinite A₀
    have hAE_card : Fintype.card A₀ = Fintype.card E := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hA₀_q
      rw [Fintype.card_coe, hE_card, hsq, hA₀_q]
    let eqvAE : A₀ ≃ E := (Fintype.equivFin A₀).trans
      ((Fin.castOrderIso hAE_card).toEquiv.trans (Fintype.equivFin E).symm)
    have hEA : P₀.2.induce A₀ ⊑ L.induce (E : Set (Fin n)) := by
      refine ⟨{
        toHom :=
          { toFun := eqvAE
            map_rel' := by
              intro a₁ a₂ hadj
              have hne : a₁.1 ≠ a₂.1 := Subtype.coe_injective.ne hadj.ne
              exact False.elim
                ((SimpleGraph.isIndepVertexCover_iff.mp hA₀_ic).1 a₁.2 a₂.2 hne hadj) }
        injective' := eqvAE.injective }⟩
    have hBs_size : ∀ i, 2 * Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤
        (B_s i).card := fun i ↦ by
      rw [hBs_card i, hsq, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      have hD_ge : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact hL_free ⟨(edgeBlowUp_isContained_of_copy_induce_vertexCover hT hT_ne hp hP₀_mem
      (SimpleGraph.isIndepVertexCover_iff.mp hA₀_ic).2 E hEA B_s hBs_size
      (fun i x hx y hy ↦ hEB_adj x hx i y hy) hBs_adj hEB_disj hBs_disj).some⟩
  have hterm : ∀ x ∈ Finset.univ \ (E ∪ Finset.univ.biUnion B_s),
      ∃ i : Fin p, #(L.neighborFinset x ∩ B_s i) < D ^ (2 * (q - s)) * M := by
    intro x hx
    by_contra! hge
    have hxE : x ∉ E := fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
    have hxB : ∀ i, x ∉ B_s i := fun i h ↦
      (Finset.mem_sdiff.mp hx).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
    let r : ℕ := D ^ (2 * (q - s)) * M
    have hr_exp : r = D ^ (2 * (q - (s + 1)) + 2) * M := by
      dsimp only [r]
      have hexp : 2 * (q - s) = 2 * (q - (s + 1)) + 2 := by omega
      rw [hexp]
    have hB_next_ex : ∀ i, ∃ Bi ⊆ L.neighborFinset x ∩ B_s i, #Bi = r :=
      fun i ↦ Finset.exists_subset_card_eq (hge i)
    let B_next : Fin p → Finset (Fin n) := fun i ↦ Classical.choose (hB_next_ex i)
    have hBn_spec : ∀ i, B_next i ⊆ L.neighborFinset x ∩ B_s i ∧ #(B_next i) = r :=
      fun i ↦ Classical.choose_spec (hB_next_ex i)
    have hBn_sub : ∀ i, B_next i ⊆ B_s i :=
      fun i ↦ (hBn_spec i).1.trans Finset.inter_subset_right
    have hState_next : State (s + 1) := by
      refine ⟨insert x E, B_next, ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxE, hE_card]
      · rw [(hBn_spec i).2, hr_exp]
      · intro i
        exact Finset.disjoint_insert_left.mpr ⟨fun h ↦ hxB i (hBn_sub i h),
          (hEB_disj i).mono_right (hBn_sub i)⟩
      · intro i j hij
        exact (hBs_disj hij).mono (hBn_sub i) (hBn_sub j)
      · intro i
        exact (hBs_ind i).mono (Finset.coe_subset.mpr (hBn_sub i))
      · intro i j hij u hu v hv
        exact hBs_adj i j hij u (hBn_sub i hu) v (hBn_sub j hv)
      · intro u hu i v hv
        rcases Finset.mem_insert.mp hu with rfl | huE
        · exact (mem_neighborFinset L u v).mp (Finset.mem_inter.mp ((hBn_spec i).1 hv)).1
        · exact hEB_adj u huE i v (hBn_sub i hv)
    have hs1_mem : s + 1 ∈ Ss :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hState_next⟩
    have hle : s + 1 ≤ s := Finset.le_max' Ss (s + 1) hs1_mem
    omega
  exact ⟨s, E, B_s, hs_lt_q, hE_card, hBs_card, hEB_disj, hBs_disj, hBs_ind, hBs_adj,
    hEB_adj, hterm⟩

/-- Refining the output of `exists_max_apex_state` via matching elimination: trims each `B_s i`
to `B' i` of size `n₄ = ((4 * t + 4) ^ 2 - t) * r` and partitions the complement of `E ∪ ⋃ i, B' i`
into `C' i` (disjoint from and non-adjacent to `B' i`) and `D_set` (with degree at most
`n₄ * (p - 1) - K` into `⋃ i, B' i`). -/
theorem exists_clean_split_sets {W : Type*} [Fintype W] {T : SimpleGraph W}
    [Fintype T.edgeSet] (hT : T.IsBipartite) {p : ℕ} (hp : 3 ≤ p)
    {n m_min M n₂ : ℕ} (ht1 : 1 ≤ T.edgeSet.ncard)
    (hmM : m_min ≤ M) (hM1 : 1 ≤ M) (hM_wt : Fintype.card W + T.edgeSet.ncard ≤ M)
    (hV_M : 2 * Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ M)
    (hn₂ : n₂ = (4 * T.edgeSet.ncard + 4) ^ (2 * treeBlowUpParamQ T p + 2) * M)
    {L : SimpleGraph (Fin n)} [DecidableRel L.Adj]
    (hL_free : (T.edgeBlowUp (p + 1)).Free L)
    {s : ℕ} {E : Finset (Fin n)} {B_s : Fin p → Finset (Fin n)}
    (hs_lt_q : s < treeBlowUpParamQ T p)
    (hBs_card : ∀ i, (B_s i).card =
      (4 * T.edgeSet.ncard + 4) ^ (2 * (treeBlowUpParamQ T p - s) + 2) * M)
    (hEB_disj : ∀ i, Disjoint E (B_s i))
    (hBs_disj : Pairwise fun i j ↦ Disjoint (B_s i) (B_s j))
    (hBs_ind : ∀ i, L.IsIndepSet (B_s i : Set (Fin n)))
    (hBs_adj : ∀ i j, i ≠ j → ∀ x ∈ B_s i, ∀ y ∈ B_s j, L.Adj x y)
    (hterm : ∀ x ∈ Finset.univ \ (E ∪ Finset.univ.biUnion B_s),
      ∃ i : Fin p, #(L.neighborFinset x ∩ B_s i) <
        (4 * T.edgeSet.ncard + 4) ^ (2 * (treeBlowUpParamQ T p - s)) * M) :
    ∃ (n₄ K : ℕ) (B' C' : Fin p → Finset (Fin n)) (D_set : Finset (Fin n)),
      0 < K ∧ m_min ≤ n₄ ∧ 1 ≤ n₄ ∧ n₄ ≤ n₂ ∧
      2 * Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ n₄ ∧
      (∀ i, (B' i).card = n₄) ∧
      (∀ i, B' i ⊆ B_s i) ∧
      (∀ i, Disjoint E (B' i)) ∧
      (∀ i, Disjoint E (C' i)) ∧
      (∀ i, Disjoint (B' i) (C' i)) ∧
      (Pairwise fun i j ↦ Disjoint (B' i) (B' j)) ∧
      (Pairwise fun i j ↦ Disjoint (C' i) (C' j)) ∧
      (∀ i j, i ≠ j → Disjoint (B' i) (C' j)) ∧
      (Disjoint E D_set) ∧
      (Disjoint (Finset.univ.biUnion C') D_set) ∧
      (Finset.univ \ Finset.univ.biUnion B' = E ∪ (Finset.univ.biUnion C' ∪ D_set)) ∧
      (∀ i, L.IsIndepSet (B' i : Set (Fin n))) ∧
      (∀ i j, i ≠ j → ∀ x ∈ B' i, ∀ y ∈ B' j, L.Adj x y) ∧
      (∀ i, ∀ x ∈ C' i, ∀ y ∈ B' i, ¬ L.Adj x y) ∧
      (∀ i, ∀ v ∈ C' i, #(L.neighborFinset v ∩ Finset.univ.biUnion B') ≤ n₄ * (p - 1)) ∧
      (∀ v ∈ D_set, #(L.neighborFinset v ∩ Finset.univ.biUnion B') + K ≤ n₄ * (p - 1)) := by
  classical
  let t : ℕ := T.edgeSet.ncard
  let q : ℕ := treeBlowUpParamQ T p
  let D : ℕ := 4 * t + 4
  let n₃ : ℕ := D ^ (2 * (q - s) + 2) * M
  let r : ℕ := D ^ (2 * (q - s)) * M
  have hD4 : 4 ≤ D := by omega
  have hqms_pos : 1 ≤ q - s := by omega
  have hn₃_eq : ∀ i, (B_s i).card = n₃ := hBs_card
  have hn₃_r : n₃ = D ^ 2 * r := by dsimp only [n₃, r]; rw [pow_add]; ring
  have hpow_r : 1 ≤ D ^ (2 * (q - s)) := Nat.one_le_pow _ _ (by omega)
  have hr_pos : 1 ≤ r := Nat.mul_pos hpow_r hM1
  have hrD : r < (D - 1) * (D * r) := by
    have h1 : 3 * 4 ≤ (D - 1) * D := by
      have : 3 ≤ D - 1 := by omega
      nlinarith
    have h2 : r < (D - 1) * D * r := by nlinarith
    rwa [mul_assoc] at h2
  let V_rem : Finset (Fin n) := Finset.univ \ (E ∪ Finset.univ.biUnion B_s)
  let C_orig : Fin p → Finset (Fin n) := fun i ↦
    V_rem.filter (fun x ↦ #(L.neighborFinset x ∩ B_s i) < r ∧
      ∀ j, j ≠ i → (D - 1) * (D * r) ≤ #(L.neighborFinset x ∩ B_s j))
  let D_set : Finset (Fin n) := V_rem \ Finset.univ.biUnion C_orig
  have hC_disj : Pairwise fun i j ↦ Disjoint (C_orig i) (C_orig j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have h1 := (Finset.mem_filter.mp hxi).2.1
    have h2 := (Finset.mem_filter.mp hxj).2.2 i hij
    omega
  have hC_sub_Vrem : ∀ i, C_orig i ⊆ V_rem := fun i ↦ Finset.filter_subset _ _
  have hD_sub_Vrem : D_set ⊆ V_rem := Finset.sdiff_subset
  have hD_prop : ∀ x ∈ D_set, ∃ i j : Fin p, i ≠ j ∧
      #(L.neighborFinset x ∩ B_s i) < r ∧
      #(L.neighborFinset x ∩ B_s j) < (D - 1) * (D * r) := by
    intro x hx
    have hx_rem : x ∈ V_rem := hD_sub_Vrem hx
    obtain ⟨i, hi⟩ := hterm x hx_rem
    by_contra! hnot
    have hxCi : x ∈ C_orig i :=
      Finset.mem_filter.mpr ⟨hx_rem, hi, fun j hj ↦ hnot i j hj.symm hi⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxCi⟩)
  have hBC_no_match : ∀ i₀,
      ¬ SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2) ⊑
        L.induce ((B_s i₀ ∪ C_orig i₀ : Finset (Fin n)) : Set (Fin n)) := by
    intro i₀
    have hS_disj : ∀ i, i ≠ i₀ → Disjoint (B_s i₀ ∪ C_orig i₀) (B_s i) := by
      intro i hi
      refine Finset.disjoint_union_left.mpr ⟨hBs_disj hi.symm, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxC hxB
      exact (Finset.mem_sdiff.mp (hC_sub_Vrem i₀ hxC)).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxB⟩))
    refine not_cliqueUnion_isContained_induce hT hp hL_free (B_s i₀ ∪ C_orig i₀) B_s i₀
      hBs_disj hS_disj hBs_adj ?_
    intro U hU_sub hU_card j hj
    let bad : Finset (Fin n) := U.biUnion (fun u ↦ B_s j \ L.neighborFinset u)
    have hbad_card : #bad ≤ (2 * t) * (D * r) := by
      have hper : ∀ u ∈ U, #(B_s j \ L.neighborFinset u) ≤ D * r := by
        intro u hu
        rcases Finset.mem_union.mp (hU_sub hu) with huB | huC
        · have hsub : B_s j ⊆ L.neighborFinset u := fun y hy ↦
            (mem_neighborFinset L u y).mpr (hBs_adj i₀ j hj.symm u huB y hy)
          rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
          exact Nat.zero_le _
        · have hge := (Finset.mem_filter.mp huC).2.2 j hj
          have hdiff := Finset.card_sdiff_add_card_inter (B_s j) (L.neighborFinset u)
          have hcomm : B_s j ∩ L.neighborFinset u = L.neighborFinset u ∩ B_s j :=
            Finset.inter_comm _ _
          rw [hcomm, hn₃_eq j, hn₃_r] at hdiff
          have hD1 : (D - 1) * (D * r) + D * r = D ^ 2 * r := by
            zify [show 1 ≤ D by omega]; ring
          omega
      calc
        #bad ≤ ∑ u ∈ U, #(B_s j \ L.neighborFinset u) := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U, (D * r) := Finset.sum_le_sum hper
        _ = #U * (D * r) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (2 * t) * (D * r) := by rw [hU_card]
    have hgood_sub : B_s j \ bad ⊆ {y ∈ B_s j | ∀ u ∈ U, L.Adj u y} := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyB, hybad⟩
      refine Finset.mem_filter.mpr ⟨hyB, fun u hu ↦ ?_⟩
      by_contra hnot_adj
      exact hybad (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_sdiff.mpr
        ⟨hyB, fun hmem ↦ hnot_adj ((mem_neighborFinset L u y).mp hmem)⟩⟩)
    have hgood_card : Fintype.card W + Nat.card T.edgeSet ≤ #(B_s j \ bad) := by
      have hdiff := Finset.card_sdiff_add_card_inter (B_s j) bad
      have hle_bad : #(B_s j ∩ bad) ≤ #bad := Finset.card_le_card Finset.inter_subset_right
      have hD_step : (2 * t + 4) * (D * r) + 2 * t * (D * r) ≤ D ^ 2 * r := by
        have hD_le : 4 * t + 4 ≤ D := le_rfl
        nlinarith
      have hDr_ge : M ≤ D * r := by
        have h1 : 1 ≤ D * D ^ (2 * (q - s)) := Nat.mul_pos (by omega) hpow_r
        have h2 : M ≤ (D * D ^ (2 * (q - s))) * M := Nat.le_mul_of_pos_left M h1
        dsimp only [r]; linarith [show D * (D ^ (2 * (q - s)) * M) =
          D * D ^ (2 * (q - s)) * M by ring]
      have hnat : Nat.card T.edgeSet = t := Nat.card_coe_set_eq T.edgeSet
      have hM_4Dr : Fintype.card W + Nat.card T.edgeSet ≤ (2 * t + 4) * (D * r) := by
        have h1 : M ≤ (2 * t + 4) * (D * r) := by nlinarith
        omega
      rw [hn₃_eq j, hn₃_r] at hdiff
      omega
    refine hgood_card.trans (Finset.card_le_card fun y hy ↦ ?_)
    simpa using hgood_sub hy
  have hX'_ex : ∀ i, ∃ X' ⊆ B_s i, #X' = t * r ∧
      ∀ a ∈ B_s i \ X', ∀ b ∈ C_orig i, ¬ L.Adj a b := by
    intro i
    have hdisj_BC : Disjoint (B_s i) (C_orig i) := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      exact (Finset.mem_sdiff.mp (hC_sub_Vrem i hxC)).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxB⟩))
    have hdeg_C : ∀ b ∈ C_orig i, #(L.neighborFinset b ∩ B_s i) ≤ r := fun b hb ↦
      (Finset.mem_filter.mp hb).2.1.le
    have htr_le : t * r ≤ (B_s i).card := by
      rw [hn₃_eq i, hn₃_r]
      have ht_le : t ≤ D ^ 2 := (show t ≤ D by omega).trans (Nat.le_self_pow (by decide) D)
      exact Nat.mul_le_mul_right r ht_le
    exact exists_bipartite_matching_elim L (B_s i) (C_orig i) hdisj_BC
      (hBC_no_match i) hdeg_C htr_le
  let X' : Fin p → Finset (Fin n) := fun i ↦ Classical.choose (hX'_ex i)
  have hX'_spec : ∀ i, X' i ⊆ B_s i ∧ #(X' i) = t * r ∧
      ∀ a ∈ B_s i \ X' i, ∀ b ∈ C_orig i, ¬ L.Adj a b := fun i ↦ Classical.choose_spec (hX'_ex i)
  let B' : Fin p → Finset (Fin n) := fun i ↦ B_s i \ X' i
  let C' : Fin p → Finset (Fin n) := fun i ↦ C_orig i ∪ X' i
  let n₄ : ℕ := n₃ - t * r
  let K : ℕ := (D - t - 1) * r
  have ht_le_D2 : t ≤ D ^ 2 := (show t ≤ D by omega).trans (Nat.le_self_pow (by decide) D)
  have hn₄_eq : n₄ = (D ^ 2 - t) * r := by
    have hsum : (D ^ 2 - t) * r + t * r = D ^ 2 * r := by zify [ht_le_D2]; ring
    dsimp only [n₄]; rw [hn₃_r]; omega
  have hK_pos : 0 < K := Nat.mul_pos (show 1 ≤ D - t - 1 by omega) hr_pos
  have hDt_ge : 1 ≤ D ^ 2 - t := by
    have : 4 * t + 4 ≤ D := le_rfl
    have : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
    omega
  have hM_r : M ≤ r := Nat.le_mul_of_pos_left M hpow_r
  have hr_n₄ : r ≤ n₄ := by rw [hn₄_eq]; exact Nat.le_mul_of_pos_left r hDt_ge
  have hm_n₄ : m_min ≤ n₄ := hmM.trans (hM_r.trans hr_n₄)
  have hn₄_pos : 1 ≤ n₄ := by rw [hn₄_eq]; exact Nat.mul_pos hDt_ge hr_pos
  have hV_n₄ : 2 * Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ n₄ :=
    hV_M.trans (hM_r.trans hr_n₄)
  have hn₄_le : n₄ ≤ n₂ := by
    have hn₃_le_n₂ : n₃ ≤ n₂ := by
      rw [hn₂]
      exact Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hB'_card : ∀ i, (B' i).card = n₄ := fun i ↦ by
    rw [Finset.card_sdiff_of_subset (hX'_spec i).1, hn₃_eq i, (hX'_spec i).2.1]
  have hB'_sub : ∀ i, B' i ⊆ B_s i := fun i ↦ Finset.sdiff_subset
  have hEB'_disj : ∀ i, Disjoint E (B' i) := fun i ↦ (hEB_disj i).mono_right (hB'_sub i)
  have hEC'_disj : ∀ i, Disjoint E (C' i) := fun i ↦ by
    refine Finset.disjoint_union_right.mpr ⟨?_, (hEB_disj i).mono_right (hX'_spec i).1⟩
    rw [Finset.disjoint_left]
    intro x hxE hxC
    exact (Finset.mem_sdiff.mp (hC_sub_Vrem i hxC)).2 (Finset.mem_union_left _ hxE)
  have hBC'_disj : ∀ i, Disjoint (B' i) (C' i) := fun i ↦ by
    refine Finset.disjoint_union_right.mpr ⟨?_,
      Finset.disjoint_left.mpr fun _ hxB hxX ↦ (Finset.mem_sdiff.mp hxB).2 hxX⟩
    rw [Finset.disjoint_left]
    intro x hxB hxC
    exact (Finset.mem_sdiff.mp (hC_sub_Vrem i hxC)).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hB'_sub i hxB⟩))
  have hBB'_disj : Pairwise fun i j ↦ Disjoint (B' i) (B' j) := fun i j hij ↦
    (hBs_disj hij).mono (hB'_sub i) (hB'_sub j)
  have hCC'_disj : Pairwise fun i j ↦ Disjoint (C' i) (C' j) := fun i j hij ↦ by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hC_disj hij, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, (hBs_disj hij).mono (hX'_spec i).1 (hX'_spec j).1⟩⟩
    · rw [Finset.disjoint_left]
      intro x hxC hxX
      exact (Finset.mem_sdiff.mp (hC_sub_Vrem i hxC)).2 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (hX'_spec j).1 hxX⟩))
    · rw [Finset.disjoint_left]
      intro x hxX hxC
      exact (Finset.mem_sdiff.mp (hC_sub_Vrem j hxC)).2 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hX'_spec i).1 hxX⟩))
  have hBC'_ne_disj : ∀ i j, i ≠ j → Disjoint (B' i) (C' j) := fun i j hij ↦ by
    refine Finset.disjoint_union_right.mpr ⟨?_, (hBs_disj hij).mono (hB'_sub i) (hX'_spec j).1⟩
    rw [Finset.disjoint_left]
    intro x hxB hxC
    exact (Finset.mem_sdiff.mp (hC_sub_Vrem j hxC)).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hB'_sub i hxB⟩))
  have hB'_ind : ∀ i, L.IsIndepSet (B' i : Set (Fin n)) := fun i ↦
    (hBs_ind i).mono (Finset.coe_subset.mpr (hB'_sub i))
  have hB'_adj : ∀ i j, i ≠ j → ∀ x ∈ B' i, ∀ y ∈ B' j, L.Adj x y := fun i j hij x hx y hy ↦
    hBs_adj i j hij x (hB'_sub i hx) y (hB'_sub j hy)
  have hBC'_no_edge : ∀ i, ∀ x ∈ C' i, ∀ y ∈ B' i, ¬ L.Adj x y := fun i x hx y hy hadj ↦ by
    rcases Finset.mem_union.mp hx with hxC | hxX
    · exact (hX'_spec i).2.2 y hy x hxC hadj.symm
    · exact hBs_ind i ((hX'_spec i).1 hxX) (hB'_sub i hy) hadj.ne hadj
  let S_L : Finset (Fin n) := Finset.univ.biUnion B'
  have hSL_card : #S_L = n₄ * p := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hBB'_disj hij)]
    simp [hB'_card, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hWrem_eq : Finset.univ \ S_L = E ∪ (Finset.univ.biUnion C' ∪ D_set) := by
    ext x
    constructor
    · intro hx
      have hxSL : x ∉ S_L := (Finset.mem_sdiff.mp hx).2
      by_cases hxE : x ∈ E
      · exact Finset.mem_union_left _ hxE
      · by_cases hxBs : x ∈ Finset.univ.biUnion B_s
        · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxBs
          have hxX : x ∈ X' i := by
            by_contra hxnot
            exact hxSL (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_sdiff.mpr ⟨hxi, hxnot⟩⟩)
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hxX⟩))
        · have hx_rem : x ∈ V_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h ↦ by
            rcases Finset.mem_union.mp h with h | h <;> contradiction⟩
          by_cases hxCs : x ∈ Finset.univ.biUnion C_orig
          · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxCs
            exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hxi⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨hx_rem, hxCs⟩))
    · intro hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxSL ↦ ?_⟩
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxSL
      rcases Finset.mem_union.mp hx with hxE | hCD
      · exact Finset.disjoint_left.mp (hEB'_disj i) hxE hxi
      · rcases Finset.mem_union.mp hCD with hxC | hxD
        · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxC
          by_cases hij : i = j
          · subst hij; exact Finset.disjoint_left.mp (hBC'_disj i) hxi hxj
          · exact Finset.disjoint_left.mp (hBC'_ne_disj i j hij) hxi hxj
        · exact (Finset.mem_sdiff.mp (hD_sub_Vrem hxD)).2 (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hB'_sub i hxi⟩))
  have hED_disj : Disjoint E D_set := by
    rw [Finset.disjoint_left]
    intro x hxE hxD
    exact (Finset.mem_sdiff.mp (hD_sub_Vrem hxD)).2 (Finset.mem_union_left _ hxE)
  have hC'D_disj : Disjoint (Finset.univ.biUnion C') D_set := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxC
    rcases Finset.mem_union.mp hxi with hxCo | hxX
    · exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxCo⟩)
    · exact (Finset.mem_sdiff.mp (hD_sub_Vrem hxD)).2 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hX'_spec i).1 hxX⟩))
  have he_C_each : ∀ i : Fin p, ∀ v ∈ C' i, #(L.neighborFinset v ∩ S_L) ≤ n₄ * (p - 1) := by
    intro i v hv
    have hsub : L.neighborFinset v ∩ S_L ⊆ S_L \ B' i := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyn, hyS⟩
      refine Finset.mem_sdiff.mpr ⟨hyS, fun hyB ↦ ?_⟩
      exact hBC'_no_edge i v hv y hyB ((mem_neighborFinset L v y).mp hyn)
    calc
      #(L.neighborFinset v ∩ S_L) ≤ #(S_L \ B' i) := Finset.card_le_card hsub
      _ = #S_L - #(B' i) := Finset.card_sdiff_of_subset
        (Finset.subset_biUnion_of_mem B' (Finset.mem_univ i))
      _ = n₄ * p - n₄ := by rw [hSL_card, hB'_card i]
      _ = n₄ * (p - 1) := by
          zify [Nat.le_mul_of_pos_right n₄ (show 0 < p by omega), show 1 ≤ p by omega]; ring
  have he_D_each : ∀ v ∈ D_set, #(L.neighborFinset v ∩ S_L) + K ≤ n₄ * (p - 1) := by
    intro v hv
    obtain ⟨i, j, hij, hi, hj⟩ := hD_prop v hv
    have hpart : L.neighborFinset v ∩ S_L =
        Finset.univ.biUnion (fun k : Fin p ↦ L.neighborFinset v ∩ B' k) := by
      ext y
      dsimp only [S_L]
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hy, i, hi⟩ ↦ ⟨i, hy, hi⟩, fun ⟨i, hy, hi⟩ ↦ ⟨hy, i, hi⟩⟩
    have hsum_eq : #(L.neighborFinset v ∩ S_L) =
        ∑ k : Fin p, #(L.neighborFinset v ∩ B' k) := by
      rw [hpart, Finset.card_biUnion]
      intro k₁ _ k₂ _ hk
      exact (hBB'_disj hk).mono Finset.inter_subset_right Finset.inter_subset_right
    have hi_le : #(L.neighborFinset v ∩ B' i) ≤ r := by
      have := Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl (hB'_sub i) :
        L.neighborFinset v ∩ B' i ⊆ L.neighborFinset v ∩ B_s i)
      omega
    have hj_le : #(L.neighborFinset v ∩ B' j) ≤ (D - 1) * (D * r) := by
      have := Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl (hB'_sub j) :
        L.neighborFinset v ∩ B' j ⊆ L.neighborFinset v ∩ B_s j)
      omega
    have hk_le : ∀ k : Fin p, #(L.neighborFinset v ∩ B' k) ≤ n₄ := fun k ↦ by
      rw [← hB'_card k]; exact Finset.card_le_card Finset.inter_subset_right
    have hsplit_ij : ∑ k : Fin p, #(L.neighborFinset v ∩ B' k) ≤
        r + (D - 1) * (D * r) + (p - 2) * n₄ := by
      have hp2 : ((Finset.univ.erase i).erase j).card = p - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      have h1 : ∑ k : Fin p, #(L.neighborFinset v ∩ B' k) =
          #(L.neighborFinset v ∩ B' i) + #(L.neighborFinset v ∩ B' j) +
            ∑ k ∈ (Finset.univ.erase i).erase j, #(L.neighborFinset v ∩ B' k) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        ring
      have h2 : ∑ k ∈ (Finset.univ.erase i).erase j, #(L.neighborFinset v ∩ B' k) ≤
          (p - 2) * n₄ := by
        calc
          ∑ k ∈ (Finset.univ.erase i).erase j, #(L.neighborFinset v ∩ B' k)
            ≤ ∑ _k ∈ (Finset.univ.erase i).erase j, n₄ := Finset.sum_le_sum fun k _ ↦ hk_le k
          _ = ((Finset.univ.erase i).erase j).card * n₄ := by rw [Finset.sum_const, smul_eq_mul]
          _ = (p - 2) * n₄ := by rw [hp2]
      omega
    rw [hsum_eq]
    have halg : r + (D - 1) * (D * r) + K = n₄ := by
      dsimp only [K]; rw [hn₄_eq]
      zify [show 1 ≤ D by omega, show t ≤ D by omega, show 1 ≤ D - t by omega, ht_le_D2]; ring
    have halg2 : (p - 2) * n₄ + n₄ = n₄ * (p - 1) := by
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega]; ring
    omega
  exact ⟨n₄, K, B', C', D_set, hK_pos, hm_n₄, hn₄_pos, hn₄_le, hV_n₄, hB'_card, hB'_sub,
    hEB'_disj, hEC'_disj, hBC'_disj, hBB'_disj, hCC'_disj, hBC'_ne_disj, hED_disj, hC'D_disj,
    hWrem_eq, hB'_ind, hB'_adj, hBC'_no_edge, he_C_each, he_D_each⟩

end Papers.arxiv_2206_05162

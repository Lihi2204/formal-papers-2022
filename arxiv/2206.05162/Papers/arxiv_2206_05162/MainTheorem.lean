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

public import Papers.arxiv_2206_05162.ProgressiveInduction

import Papers.arxiv_2206_05162.PartIndependence
import Mathlib.Tactic.Linarith

/-!
# Main Turán Theorem for Tree Edge Blow-Ups (`arXiv:2206.05162`)

This module completes the formalization of Theorem 1.4 (`THM:main result 1`, `main.tex:303-313`)
of Cheng Chi and Long-Tu Yuan's paper (`arXiv:2206.05162`), resolving Question 1 (`question1`,
`main.tex:222-225`) of Wang, Hou, Liu, and Ma, strictly under standard Lean axioms:

1. **Extremal characterization (`extremal_imp_isInExtremalBlowUpFamily_fin`)**: upgrades a
   clean partition `(E, B', C')` with independent residual parts `C' i` into membership in
   `IsInExtremalBlowUpFamily T p n`.
2. **Main theorem (`main_theorem`)**: proves `THM:main result 1` (`main.tex:303-313`), resolving
   `question1` (`main.tex:222-225`), and strictly generalizes it by omitting the unused hypothesis
   `B.ncard < T.indepNum` ($\alpha(T) > |B|$): for every finite tree `T` with covering
   bipartition `(A, B)` satisfying `A.ncard ≤ B.ncard` and `T.minDegreeOn A = 1`, and every
   integer `p ≥ 3`, there exists `N : ℕ` such that for all `n ≥ N`,
   `extremalNumber n (T.edgeBlowUp (p + 1)) =`
   `turanIndepEdgeCount n p (treeBlowUpParamQ T p) +`
   `familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p)`,
   and the `(T.edgeBlowUp (p + 1))`-free extremal graphs on `n` vertices are precisely the graphs
   in `IsInExtremalBlowUpFamily T p n`.
3. **Joint non-vacuity (`main_theorem_hypotheses_nonempty`)**: instantiates
   `SimpleGraph.doubleBroom_bipartite_witness` on the canonical double broom
   `SimpleGraph.doubleBroom 5 2 2` (with spine path `Fin 4` and `2` leaves at each end,
   corresponding to $B(4, 2, 2)$) to witness that all hypotheses of `THM:main result 1` and
   `question1`, including the strict inequality `B.ncard < T.indepNum`, hold jointly.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-! ### 1. Extremal Graph Characterization on `Fin n` -/

private theorem sum_inter_card_eq_mul_imp_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S E : Finset V)
    (hsum : ∑ v ∈ S, #(G.neighborFinset v ∩ E) = #E * #S) :
    ∀ v ∈ S, ∀ u ∈ E, G.Adj u v := by
  intro v hv u hu
  have hterm : ∀ w ∈ S, #(G.neighborFinset w ∩ E) = #E := by
    intro w hw
    by_contra hne
    have hlt : #(G.neighborFinset w ∩ E) < #E :=
      lt_of_le_of_ne (Finset.card_le_card Finset.inter_subset_right) hne
    have hrest : ∑ x ∈ S.erase w, #(G.neighborFinset x ∩ E) ≤ #(S.erase w) * #E := by
      calc
        ∑ x ∈ S.erase w, #(G.neighborFinset x ∩ E) ≤ ∑ _x ∈ S.erase w, #E :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right
        _ = #(S.erase w) * #E := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_er : #(S.erase w) + 1 = #S := Finset.card_erase_add_one hw
    rw [← Finset.add_sum_erase _ _ hw] at hsum
    have hbound : #(G.neighborFinset w ∩ E) + ∑ x ∈ S.erase w, #(G.neighborFinset x ∩ E) <
        #E * #S := by
      nlinarith
    omega
  have heq : G.neighborFinset v ∩ E = E :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hterm v hv])
  have hu_mem : u ∈ G.neighborFinset v ∩ E := by rwa [heq]
  exact ((mem_neighborFinset G v u).mp (Finset.mem_inter.mp hu_mem).1).symm

private noncomputable def isoJoinOfPartition {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : SimpleGraph V₁} {H : SimpleGraph V₂}
    (E : Finset V) (isoQ : G.induce (E : Set V) ≃g Q)
    (isoH : G.induce ((Finset.univ \ E : Finset V) : Set V) ≃g H)
    (hcross : ∀ v ∈ Finset.univ \ E, ∀ u ∈ E, G.Adj u v) : G ≃g Q.join H := by
  let toFun : V → V₁ ⊕ V₂ := fun x ↦
    if hx : x ∈ E then .inl (isoQ ⟨x, hx⟩)
    else .inr (isoH ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
  let invFun : V₁ ⊕ V₂ → V := fun z ↦ match z with
    | .inl a => (isoQ.symm a).1
    | .inr b => (isoH.symm b).1
  refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · intro x
    dsimp only [toFun, invFun]
    split_ifs <;> simp
  · rintro (a | b)
    · dsimp only [invFun, toFun]
      have ha : (isoQ.symm a).1 ∈ E := (isoQ.symm a).2
      split_ifs
      simp
    · dsimp only [invFun, toFun]
      have hb : (isoH.symm b).1 ∈ Finset.univ \ E := (isoH.symm b).2
      have hnot : (isoH.symm b).1 ∉ E := (Finset.mem_sdiff.mp hb).2
      split_ifs
      simp
  · intro x y
    change (Q.join H).Adj (toFun x) (toFun y) ↔ G.Adj x y
    dsimp only [toFun]
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [hx, hy, ↓reduceDIte]
    · rw [join_adj_inl, isoQ.map_rel_iff]
      rfl
    · have hy' : y ∈ Finset.univ \ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
      simp only [join_adj_inl_inr, true_iff]
      exact hcross y hy' x hx
    · have hx' : x ∈ Finset.univ \ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      simp only [join_adj_inr_inl, true_iff]
      exact (hcross x hx' y hy).symm
    · rw [join_adj_inr, isoH.map_rel_iff]
      rfl

private theorem extremal_imp_isInExtremalBlowUpFamily_fin {W : Type*}
    {T : SimpleGraph W} {p n : ℕ} (hp : 3 ≤ p)
    {L : SimpleGraph (Fin n)} [DecidableRel L.Adj]
    (hL_ext : #L.edgeFinset =
      turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
        familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p))
    {E : Finset (Fin n)} {B' C' : Fin p → Finset (Fin n)}
    (hE_card : #E = treeBlowUpParamQ T p - 1)
    (hE_free : FamilyFree (boundaryFamily T p) (L.induce (E : Set (Fin n))))
    (hcover : E ∪ (Finset.univ.biUnion B' ∪ Finset.univ.biUnion C') = Finset.univ)
    (hB'_ind : ∀ i, L.IsIndepSet (B' i : Set (Fin n)))
    (hBC'_no_edge : ∀ i, ∀ x ∈ C' i, ∀ y ∈ B' i, ¬ L.Adj x y)
    (hC'_ind : ∀ i, L.IsIndepSet (C' i : Set (Fin n))) :
    IsInExtremalBlowUpFamily T p n L := by
  classical
  let q := treeBlowUpParamQ T p
  let parts : Fin p → Finset (Fin n) := fun i ↦ B' i ∪ C' i
  have hparts_ind : ∀ i, L.IsIndepSet (parts i : Set (Fin n)) := by
    intro i x hx y hy hne hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxB | hxC <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyB | hyC
    · exact hB'_ind i hxB hyB hne hadj
    · exact hBC'_no_edge i y hyC x hxB hadj.symm
    · exact hBC'_no_edge i x hxC y hyB hadj
    · exact hC'_ind i hxC hyC hne hadj
  have hcover_parts : E ∪ Finset.univ.biUnion parts = Finset.univ := by
    rw [← hcover]
    ext x
    simp only [parts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      exists_or]
  let V_rest : Finset (Fin n) := Finset.univ \ E
  have hcard_E : Fintype.card (E : Set (Fin n)) = q - 1 := by simpa using hE_card
  have hcard_rest : #(V_rest) = n - (q - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin,
      hE_card]
  have hcard_rest_coe : Fintype.card (V_rest : Set (Fin n)) = n - (q - 1) := by
    simpa using hcard_rest
  have h1 : #(L.induce (E : Set (Fin n))).edgeFinset ≤
      familyExtremalNum (q - 1) (boundaryFamily T p) := by
    rw [← hcard_E]
    exact card_edgeFinset_le_familyExtremalNum hE_free
  have hrem_mem : ∀ v ∈ V_rest, ∃ i : Fin p, v ∈ parts i := by
    intro v hv
    have hmem : v ∈ E ∪ Finset.univ.biUnion parts := hcover_parts ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hmem with hvE | hvP
    · exact False.elim ((Finset.mem_sdiff.mp hv).2 hvE)
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP
      exact ⟨i, hvi⟩
  have hrem_col : (L.induce (V_rest : Set (Fin n))).Colorable p := by
    refine ⟨Coloring.mk (fun v ↦ Classical.choose (hrem_mem v.1 v.2)) ?_⟩
    intro v₁ v₂ hadj heq
    have h1' := Classical.choose_spec (hrem_mem v₁.1 v₁.2)
    have h2' := Classical.choose_spec (hrem_mem v₂.1 v₂.2)
    rw [heq] at h1'
    exact hparts_ind _ h1' h2' (Subtype.coe_injective.ne hadj.ne) hadj
  have hrem_cf := colorable_cliqueFree_succ hrem_col
  have h2 : #(L.induce (V_rest : Set (Fin n))).edgeFinset ≤ turanNumber (n - (q - 1)) p := by
    have hle := hrem_cf.card_edgeFinset_le
    rwa [hcard_rest_coe] at hle
  have h3 : ∑ v ∈ V_rest, #(L.neighborFinset v ∩ E) ≤ (q - 1) * (n - (q - 1)) := by
    calc
      ∑ v ∈ V_rest, #(L.neighborFinset v ∩ E) ≤ ∑ _v ∈ V_rest, #E :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right
      _ = #V_rest * #E := by rw [Finset.sum_const, smul_eq_mul]
      _ = (q - 1) * (n - (q - 1)) := by rw [hcard_rest, hE_card, Nat.mul_comm]
  have hsplit := card_edgeFinset_split L E
  rw [hL_ext, turanIndepEdgeCount_def] at hsplit
  dsimp only [q, V_rest] at h1 h2 h3 hsplit
  have heq1 : #(L.induce (E : Set (Fin n))).edgeFinset =
      familyExtremalNum (q - 1) (boundaryFamily T p) := by
    dsimp only [q]
    omega
  have heq2 : #(L.induce (V_rest : Set (Fin n))).edgeFinset = turanNumber (n - (q - 1)) p := by
    dsimp only [q, V_rest]
    omega
  have heq3 : ∑ v ∈ V_rest, #(L.neighborFinset v ∩ E) = #E * #V_rest := by
    rw [hE_card, hcard_rest]
    dsimp only [q, V_rest]
    omega
  let eqvE : (E : Set (Fin n)) ≃ Fin (q - 1) := Fintype.equivFinOfCardEq hcard_E
  let Q : SimpleGraph (Fin (q - 1)) := (L.induce (E : Set (Fin n))).comap eqvE.symm
  let isoQ : L.induce (E : Set (Fin n)) ≃g Q :=
    { toEquiv := eqvE, map_rel_iff' := fun {a b} ↦ by simp [Q] }
  have hQ_ext : IsFamilyExtremal (boundaryFamily T p) Q := by
    rw [← Iso.isFamilyExtremal_iff isoQ, isFamilyExtremal_iff_card_edgeFinset, hcard_E]
    exact ⟨hE_free, heq1⟩
  have hGrest_free : (⊤ : SimpleGraph (Fin (p + 1))).Free (L.induce (V_rest : Set (Fin n))) :=
    (cliqueFree_card_iff_free_top (G := L.induce (V_rest : Set (Fin n)))
      (β := Fin (p + 1))).mp (by simpa using hrem_cf)
  let _ : Nontrivial (Fin (p + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hGrest_ext : (L.induce (V_rest : Set (Fin n))).IsExtremal
      (⊤ : SimpleGraph (Fin (p + 1))).Free := by
    rw [isExtremal_free_iff]
    refine ⟨hGrest_free, ?_⟩
    rw [extremalNumber_top, Fintype.card_fin, show p + 1 - 1 = p by omega, hcard_rest_coe]
    exact heq2
  have hGrest_turan : (L.induce (V_rest : Set (Fin n))).IsTuranMaximal p := by
    have ht := isExtremal_top_free_iff_isTuranMaximal.mp hGrest_ext
    simpa using ht
  have hiso_turan : Nonempty (L.induce (V_rest : Set (Fin n)) ≃g turanGraph (n - (q - 1)) p) := by
    have h := (isTuranMaximal_iff_nonempty_iso_turanGraph (by omega : 0 < p)).mp hGrest_turan
    rwa [hcard_rest_coe] at h
  obtain ⟨isoT⟩ := hiso_turan
  have hcross := sum_inter_card_eq_mul_imp_adj L V_rest E heq3
  have hqn : q - 1 ≤ n := by
    rw [← hE_card]
    exact (Finset.card_le_univ E).trans_eq (Fintype.card_fin n)
  exact isInExtremalBlowUpFamily_iff.mpr
    ⟨hqn, Q, hQ_ext, ⟨isoJoinOfPartition E isoQ isoT hcross⟩⟩

/-! ### 2. Main Theorem and Joint Non-Vacuity Witness -/

/-- **Main Theorem (`THM:main result 1`, `main.tex:303-313`)**, resolving Question 1
(`question1`, `main.tex:222-225`) of Wang, Hou, Liu, and Ma, and strictly generalizing it by
omitting the unused hypothesis `B.ncard < T.indepNum` ($\alpha(T) > |B|$): for every finite tree
`T` with covering bipartition `(A, B)` satisfying `A.ncard ≤ B.ncard` and `T.minDegreeOn A = 1`,
and every integer `p ≥ 3`, there exists `N : ℕ` such that for all `n ≥ N`,
`extremalNumber n (T.edgeBlowUp (p + 1)) =`
`turanIndepEdgeCount n p (treeBlowUpParamQ T p) +`
`familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p)`,
and the `(T.edgeBlowUp (p + 1))`-free extremal graphs on `n` vertices are precisely the graphs
in `IsInExtremalBlowUpFamily T p n`. -/
theorem main_theorem {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {p : ℕ} (hp : 3 ≤ p) {A B : Set W} (hAB : T.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hle : A.ncard ≤ B.ncard) (hmin : T.minDegreeOn A = 1) :
    ∃ N : ℕ, ∀ n ≥ N,
      extremalNumber n (T.edgeBlowUp (p + 1)) =
        turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
          familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p) ∧
      ∀ {V : Type*} [Fintype V], Fintype.card V = n →
        ∀ (L : SimpleGraph V) [DecidableRel L.Adj],
          L.IsExtremal (T.edgeBlowUp (p + 1)).Free ↔ IsInExtremalBlowUpFamily T p n L := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let _ : Fintype (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) := Fintype.ofFinite _
  obtain ⟨_, u₀, _, v₀, huv₀, _, hne₀⟩ := tree_witness_of_minDegreeOn_eq_one hmin
  let _ : Nontrivial W := ⟨⟨u₀, v₀, hne₀⟩⟩
  have hT_ne : T ≠ ⊥ := isTree_ne_bot hT
  have hBlow_ne : T.edgeBlowUp (p + 1) ≠ ⊥ := fun hbot ↦ by
    have hadj : (T.edgeBlowUp (p + 1)).Adj (.inl u₀) (.inl v₀) :=
      edgeBlowUp_adj_inl_inl.mpr huv₀
    rw [hbot] at hadj
    exact hadj
  let m_min : ℕ := Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2)))
  obtain ⟨n₀, n₁, hn₀_le, hn₁_pos, hpart⟩ :=
    exists_extremal_partition hAB.isBipartite hT_ne hp m_min
  have hstep : ∀ n, n₀ < n → 0 < blowUpExcess T p n →
      ∃ d, 1 ≤ d ∧ d ≤ n₁ * p ∧ blowUpExcess T p n < blowUpExcess T p (n - d) := by
    intro n hn_gt hpos
    obtain ⟨L, _, hL_ext⟩ := exists_isExtremal_free (V := Fin n) hBlow_ne
    rw [isExtremal_free_iff, Fintype.card_fin] at hL_ext
    rcases hpart hn_gt hL_ext.1 hL_ext.2 with
      ⟨n₄, hn₄_1, hn₄_n₁, hlt⟩ |
      ⟨n₄, E, B', C', hm_n₄, _, hE_card, hE_free, hB'_card, hEB'_disj, hEC'_disj,
        hBC'_disj, hBB'_disj, _, hBC'_ne_disj, hcover_all, hB'_ind, hB'_adj, hEB'_adj,
        hBC'_no_edge, hC'_complete⟩
    · exact ⟨n₄ * p, Nat.mul_pos hn₄_1 (by omega), Nat.mul_le_mul_right p hn₄_n₁, hlt⟩
    · have hm_n₄' : Nat.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ n₄ := by
        rw [Nat.card_eq_fintype_card]
        exact hm_n₄
      have hC'_ind := not_adj_in_part hT hp hAB hcov hle hmin hL_ext.1 hm_n₄' hE_card hB'_card
        hEB'_disj hEC'_disj hBC'_disj hBB'_disj hBC'_ne_disj hB'_adj hEB'_adj hC'_complete
      let parts : Fin p → Finset (Fin n) := fun i ↦ B' i ∪ C' i
      have hparts_ind : ∀ i, L.IsIndepSet (parts i : Set (Fin n)) := by
        intro i x hx y hy hne hadj
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxB | hxC <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyB | hyC
        · exact hB'_ind i hxB hyB hne hadj
        · exact hBC'_no_edge i y hyC x hxB hadj.symm
        · exact hBC'_no_edge i x hxC y hyB hadj
        · exact hC'_ind i hxC hyC hne hadj
      have hcover_parts : E ∪ Finset.univ.biUnion parts = Finset.univ := by
        rw [← hcover_all]
        ext x
        simp only [parts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          exists_or]
      have hle_edge := card_edgeFinset_le_extremal_of_indepSet_parts T L
        (Fintype.card_fin n) E hE_card hE_free parts hcover_parts hparts_ind
      rw [hL_ext.2] at hle_edge
      have hex := blowUpExcess_def T p n
      omega
  obtain ⟨N₀, hN₀⟩ := progressive_induction_eventually_zero (Nat.mul_pos hn₁_pos (by omega))
    (fun n hn ↦ blowUpExcess_nonneg hAB.isBipartite hT_ne hp (by omega)) hstep
  refine ⟨max n₀ N₀ + n₁ * p + 1, fun n hn ↦ ?_⟩
  have hn_gt : n₀ < n := by omega
  have hex_n : blowUpExcess T p n = 0 := hN₀ n (by omega)
  have heq_num : extremalNumber n (T.edgeBlowUp (p + 1)) =
      turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
        familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p) := by
    have hex := blowUpExcess_def T p n
    omega
  refine ⟨heq_num, fun {V} _ hV L _ ↦ ?_⟩
  constructor
  · intro hL_ext
    let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hV
    let L_fin : SimpleGraph (Fin n) := L.comap eV.symm
    let isoV : L_fin ≃g L := { toEquiv := eV.symm, map_rel_iff' := fun {a b} ↦ by simp [L_fin] }
    rw [isExtremal_free_iff, hV] at hL_ext
    have hfree_fin : (T.edgeBlowUp (p + 1)).Free L_fin :=
      (free_congr_right isoV).mpr hL_ext.1
    have hcard_fin : #L_fin.edgeFinset = extremalNumber n (T.edgeBlowUp (p + 1)) := by
      rw [isoV.card_edgeFinset_eq, hL_ext.2]
    have hLfin_fam : IsInExtremalBlowUpFamily T p n L_fin := by
      rcases hpart hn_gt hfree_fin hcard_fin with
        ⟨n₄, _, hn₄_n₁, hlt⟩ |
        ⟨n₄, E, B', C', hm_n₄, _, hE_card, hE_free, hB'_card, hEB'_disj, hEC'_disj,
          hBC'_disj, hBB'_disj, _, hBC'_ne_disj, hcover_all, hB'_ind, hB'_adj, hEB'_adj,
          hBC'_no_edge, hC'_complete⟩
      · have hle_sub : N₀ ≤ n - n₄ * p := by
          have : n₄ * p ≤ n₁ * p := Nat.mul_le_mul_right p hn₄_n₁
          omega
        rw [hex_n, hN₀ (n - n₄ * p) hle_sub] at hlt
        exact False.elim (lt_irrefl 0 hlt)
      · have hm_n₄' : Nat.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ n₄ := by
          rw [Nat.card_eq_fintype_card]
          exact hm_n₄
        have hC'_ind := not_adj_in_part hT hp hAB hcov hle hmin hfree_fin hm_n₄' hE_card hB'_card
          hEB'_disj hEC'_disj hBC'_disj hBB'_disj hBC'_ne_disj hB'_adj hEB'_adj hC'_complete
        exact extremal_imp_isInExtremalBlowUpFamily_fin hp (hcard_fin.trans heq_num)
          hE_card hE_free hcover_all hB'_ind hBC'_no_edge hC'_ind
    obtain ⟨hqn, Q, hQ_ext, ⟨iso_fin⟩⟩ := isInExtremalBlowUpFamily_iff.mp hLfin_fam
    exact isInExtremalBlowUpFamily_iff.mpr ⟨hqn, Q, hQ_ext, ⟨isoV.symm.trans iso_fin⟩⟩
  · intro hL_fam
    rw [isExtremal_free_iff, hV, heq_num]
    exact ⟨free_of_isInExtremalBlowUpFamily hAB.isBipartite hT_ne hp hL_fam,
      hL_fam.card_edgeFinset⟩

/-- Joint non-vacuity witness: the canonical double broom `SimpleGraph.doubleBroom 5 2 2`
(with spine path `Fin 4` and `2` leaves at each end, corresponding to $B(4, 2, 2)$) together
with a balanced bipartition `(A, B)` satisfies all hypotheses of `main_theorem` and `question1`
jointly, including the strict inequality `B.ncard < (doubleBroom 5 2 2).indepNum`. -/
theorem main_theorem_hypotheses_nonempty :
    ∃ A B : Set (Fin 4 ⊕ Fin 2 ⊕ Fin 2),
      (doubleBroom 5 2 2).IsTree ∧
      (doubleBroom 5 2 2).IsBipartiteWith A B ∧
      A ∪ B = Set.univ ∧
      A.ncard ≤ B.ncard ∧
      (doubleBroom 5 2 2).minDegreeOn A = 1 ∧
      B.ncard < (doubleBroom 5 2 2).indepNum := by
  obtain ⟨A, B, hTree, hBip, hcov, _, _, hle, hmin, _, hlt⟩ :=
    SimpleGraph.doubleBroom_bipartite_witness (k := 2) (s := 2) (t := 2)
      (by decide) (by decide) (by decide)
  exact ⟨A, B, hTree, hBip, hcov, hle, hmin, hlt⟩

end Papers.arxiv_2206_05162

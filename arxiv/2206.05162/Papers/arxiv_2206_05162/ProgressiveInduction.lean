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

public import Papers.arxiv_2206_05162.ApexExtraction
public import Papers.arxiv_2206_05162.TuranSplitting

import Papers.arxiv_2206_05162.BlowUpEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Progressive Induction and Structural Dichotomy for `arXiv:2206.05162`

This module proves the main structural dichotomy `exists_extremal_partition` of Section 3 of Cheng
Chi and Long-Tu Yuan's paper (`arXiv:2206.05162`), strictly under standard Lean axioms:

Given a bipartite graph `T ≠ ⊥`, `3 ≤ p`, and target part size `m_min`, for any
`(T.edgeBlowUp (p + 1))`-free extremal graph `L` on `n > n₀` vertices, either:
1. `blowUpExcess T p (n - n₄ * p)` strictly exceeds `blowUpExcess T p n` for some
   `1 ≤ n₄ ≤ n₁`, or
2. `L` admits a clean partition into a `boundaryFamily T p`-free apex set `E` of size `q - 1`,
   `p` uniform independent sets `B i` of size `m_min ≤ n₄ ≤ n₁`, and `p` residual sets `C i`
   with complete joins `E`–`B i`, `B i`–`B j` (`i ≠ j`), `C i`–`B j` (`i ≠ j`), and no edges
   between `C i` and `B i`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-- Main structural dichotomy: for any bipartite graph `T ≠ ⊥`, `3 ≤ p`, and target part size
`m_min`, there exist thresholds `n₀` and `n₁ ≥ 1` (with `treeBlowUpParamQ T p - 1 + n₁ * p ≤ n₀`)
such that every `(T.edgeBlowUp (p + 1))`-free extremal graph `L` on `n > n₀` vertices satisfies
either:
1. `∃ n₄, 1 ≤ n₄ ∧ n₄ ≤ n₁ ∧ blowUpExcess T p n < blowUpExcess T p (n - n₄ * p)`, or
2. `L` admits a clean partition into `E`, `B' 0, ..., B' (p - 1)`, `C' 0, ..., C' (p - 1)`
   with `#E = q - 1`, `FamilyFree (boundaryFamily T p) (L.induce E)`, uniform size
   `m_min ≤ n₄ ≤ n₁` for `B' i`, pairwise complete independent parts `B' i`, complete joins
   from `E` to every `B' i`, no edges between `C' i` and `B' i`, and complete joins from
   `C' i` to `B' j` for `i ≠ j`. -/
theorem exists_extremal_partition {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p) (m_min : ℕ) :
    ∃ n₀ n₁ : ℕ, treeBlowUpParamQ T p - 1 + n₁ * p ≤ n₀ ∧ 1 ≤ n₁ ∧
      ∀ {n : ℕ} {L : SimpleGraph (Fin n)} [DecidableRel L.Adj],
        n₀ < n → (T.edgeBlowUp (p + 1)).Free L →
        #L.edgeFinset = extremalNumber n (T.edgeBlowUp (p + 1)) →
        (∃ n₄ : ℕ, 1 ≤ n₄ ∧ n₄ ≤ n₁ ∧
          blowUpExcess T p n < blowUpExcess T p (n - n₄ * p)) ∨
        (∃ (n₄ : ℕ) (E : Finset (Fin n)) (B C : Fin p → Finset (Fin n)),
          m_min ≤ n₄ ∧ n₄ ≤ n₁ ∧
          #E = treeBlowUpParamQ T p - 1 ∧
          FamilyFree (boundaryFamily T p) (L.induce (E : Set (Fin n))) ∧
          (∀ i, (B i).card = n₄) ∧
          (∀ i, Disjoint E (B i)) ∧
          (∀ i, Disjoint E (C i)) ∧
          (∀ i, Disjoint (B i) (C i)) ∧
          (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
          (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
          (∀ i j, i ≠ j → Disjoint (B i) (C j)) ∧
          (E ∪ (Finset.univ.biUnion B ∪ Finset.univ.biUnion C) = Finset.univ) ∧
          (∀ i, L.IsIndepSet (B i : Set (Fin n))) ∧
          (∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, L.Adj x y) ∧
          (∀ x ∈ E, ∀ i, ∀ y ∈ B i, L.Adj x y) ∧
          (∀ i, ∀ x ∈ C i, ∀ y ∈ B i, ¬ L.Adj x y) ∧
          (∀ i, ∀ x ∈ C i, ∀ j, i ≠ j → ∀ y ∈ B j, L.Adj x y)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let t := T.edgeSet.ncard
  let q := treeBlowUpParamQ T p
  have hq1 : 1 ≤ q := one_le_treeBlowUpParamQ hT hT_ne hp
  have ht1 : 1 ≤ t := by
    have hadj : ∃ u v : W, T.Adj u v := by
      by_contra! h
      exact hT_ne (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
        propext (iff_of_false (h u v) id)))
    obtain ⟨u, v, huv⟩ := hadj
    have hnon : T.edgeSet.Nonempty := ⟨s(u, v), huv⟩
    have hne0 : t ≠ 0 := by
      intro h0
      rw [show t = T.edgeSet.ncard from rfl,
        Set.ncard_eq_zero (Set.toFinite T.edgeSet)] at h0
      exact hnon.ne_empty h0
    omega
  let D : ℕ := 4 * t + 4
  have hD4 : 4 ≤ D := by omega
  let V_H : ℕ := Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2)))
  let M : ℕ := max m_min (max 1 (max (2 * V_H) (Fintype.card W + t)))
  have hmM : m_min ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hV_M : 2 * V_H ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM_wt : Fintype.card W + t ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let n₂ : ℕ := D ^ (2 * q + 2) * M
  let n₁ : ℕ := n₂ + 2 * t
  have hn₁_ge : Fintype.card W + t + 2 * t ≤ n₁ := by
    have hD_pow : 1 ≤ D ^ (2 * q + 2) := Nat.one_le_pow _ _ (by omega)
    have hn2_ge : M ≤ n₂ := Nat.le_mul_of_pos_left M hD_pow
    dsimp only [n₁]
    omega
  obtain ⟨n₀, hn₀_le, hturan⟩ := exists_turan_indep_parts hT hp n₁ hn₁_ge
  have hn₁_pos : 1 ≤ n₁ := by omega
  refine ⟨n₀, n₁, hn₀_le, hn₁_pos, ?_⟩
  intro n L _ hn_gt hL_free hL_ext
  have hqn : q - 1 ≤ n := by omega
  have hL_ge : turanIndepEdgeCount n p q + familyExtremalNum (q - 1) (boundaryFamily T p) ≤
      #L.edgeFinset := by
    rw [hL_ext]
    exact turanIndepEdgeCount_add_extremalNumber_le_extremalNumber hT hT_ne hp hqn
  have hL_ge' : turanIndepEdgeCount n p q ≤ #L.edgeFinset := le_trans (Nat.le_add_right _ _) hL_ge
  obtain ⟨B₀, hB₀_card, hB₀_disj, hB₀_ind, hB₀_adj⟩ :=
    hturan hn_gt.le hL_free hL_ge'
  have hB₀_card' : ∀ i, (B₀ i).card = n₂ := fun i ↦ by
    rw [hB₀_card i]; dsimp only [n₁]; omega
  obtain ⟨s, E, B_s, hs_lt_q, hE_card, hBs_card, hEB_disj, hBs_disj, hBs_ind, hBs_adj,
    hEB_adj, hterm⟩ := exists_max_apex_state hT hT_ne hp hD4 hV_M hL_free B₀
      (fun i ↦ by simpa [n₂] using hB₀_card' i) hB₀_disj hB₀_ind hB₀_adj
  have hs_le_qm1 : s ≤ q - 1 := by omega
  obtain ⟨n₄, K, B', C', D_set, hK_pos, hm_n₄, hn₄_pos, hn₄_le_n₂, hV_n₄, hB'_card, hB'_sub,
    hEB'_disj, hEC'_disj, hBC'_disj, hBB'_disj, hCC'_disj, hBC'_ne_disj, hED_disj, hC'D_disj,
    hWrem_eq, hB'_ind, hB'_adj, hBC'_no_edge, he_C_each, he_D_each⟩ :=
    exists_clean_split_sets hT hp ht1 hmM hM1 hM_wt hV_M (n₂ := n₂) rfl hL_free
      hs_lt_q hBs_card hEB_disj hBs_disj hBs_ind hBs_adj hterm
  have hn₄_le : n₄ ≤ n₁ := by dsimp only [n₁]; omega
  have hEB'_adj : ∀ x ∈ E, ∀ i, ∀ y ∈ B' i, L.Adj x y := fun x hx i y hy ↦
    hEB_adj x hx i y (hB'_sub i hy)
  let S_L : Finset (Fin n) := Finset.univ.biUnion B'
  have hSL_card : #S_L = n₄ * p := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hBB'_disj hij)]
    simp [hB'_card, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hEC'_union_disj : Disjoint E (Finset.univ.biUnion C') := by
    rw [Finset.disjoint_left]
    intro x hxE hxC
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxC
    exact Finset.disjoint_left.mp (hEC'_disj i) hxE hxi
  have hWrem_card : #(Finset.univ \ S_L) = n - n₄ * p := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_L),
      Finset.card_univ, Fintype.card_fin, hSL_card]
  have hC'_sum_card : #(Finset.univ.biUnion C') + #E + #D_set = n - n₄ * p := by
    rw [← hWrem_card, hWrem_eq, Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨hEC'_union_disj, hED_disj⟩),
      Finset.card_union_of_disjoint hC'D_disj]
    omega
  let e_L : ℕ := ∑ v ∈ Finset.univ \ S_L, #(L.neighborFinset v ∩ S_L)
  let e_H : ℕ := (q - 1) * n₄ + (n - n₄ * p) * (n₄ * (p - 1))
  have he_E : ∑ v ∈ E, #(L.neighborFinset v ∩ S_L) ≤ #E * (n₄ * p) := by
    calc
      ∑ v ∈ E, #(L.neighborFinset v ∩ S_L) ≤ ∑ _v ∈ E, #S_L :=
        Finset.sum_le_sum fun v _ ↦ Finset.card_le_card Finset.inter_subset_right
      _ = #E * (n₄ * p) := by rw [Finset.sum_const, smul_eq_mul, hSL_card]
  have he_C : ∑ v ∈ Finset.univ.biUnion C', #(L.neighborFinset v ∩ S_L) ≤
      #(Finset.univ.biUnion C') * (n₄ * (p - 1)) := by
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hCC'_disj hij),
      Finset.card_biUnion (fun i _ j _ hij ↦ hCC'_disj hij), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      calc
        ∑ v ∈ C' i, #(L.neighborFinset v ∩ S_L) ≤ ∑ _v ∈ C' i, (n₄ * (p - 1)) :=
          Finset.sum_le_sum fun v hv ↦ he_C_each i v hv
        _ = #(C' i) * (n₄ * (p - 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have he_D : ∑ v ∈ D_set, #(L.neighborFinset v ∩ S_L) + #D_set * K ≤
      #D_set * (n₄ * (p - 1)) := by
    have hsum := Finset.sum_le_sum he_D_each
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul] at hsum
    exact hsum
  have heL_eq : e_L = ∑ v ∈ E, #(L.neighborFinset v ∩ S_L) +
      (∑ v ∈ Finset.univ.biUnion C', #(L.neighborFinset v ∩ S_L) +
        ∑ v ∈ D_set, #(L.neighborFinset v ∩ S_L)) := by
    dsimp only [e_L]
    rw [hWrem_eq, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hEC'_union_disj, hED_disj⟩),
      Finset.sum_union hC'D_disj]
  have heL_bound : e_L + ((q - 1) - #E) * n₄ + #D_set * K ≤ e_H := by
    have hE_mul : #E * (n₄ * p) = #E * n₄ + #E * (n₄ * (p - 1)) := by
      zify [show 1 ≤ p by omega]; ring
    have h_eq : #E * n₄ + ((q - 1) - #E) * n₄ = (q - 1) * n₄ := by
      zify [hs_le_qm1, hE_card]; ring
    have h_rem : #E * (n₄ * (p - 1)) + #(Finset.univ.biUnion C') * (n₄ * (p - 1)) +
        #D_set * (n₄ * (p - 1)) = (n - n₄ * p) * (n₄ * (p - 1)) := by
      rw [← add_mul, ← add_mul, show #E + #(Finset.univ.biUnion C') + #D_set = n - n₄ * p by omega]
    dsimp only [e_H]
    linarith [heL_eq, he_E, he_C, he_D, hE_mul, h_eq, h_rem]
  by_cases hlt_eL : e_L < e_H
  · left
    refine ⟨n₄, hn₄_pos, hn₄_le, ?_⟩
    have hL_split := card_edgeFinset_split L S_L
    have hSL_iso : L.induce (S_L : Set (Fin n)) ≃g completeEquipartiteGraph p n₄ := by
      let eqvB : S_L ≃ Fin p × Fin n₄ :=
        { toFun := fun v ↦
            let i := Classical.choose (Finset.mem_biUnion.mp v.2)
            let eqv_i := Fintype.equivFin (B' i)
            (i, (eqv_i ⟨v.1, (Classical.choose_spec (Finset.mem_biUnion.mp v.2)).2⟩).cast
              ((Fintype.card_coe (B' i)).trans (hB'_card i)))
          invFun := fun ik ↦
            let eqv_i := (Fintype.equivFin (B' ik.1)).symm
            let y := eqv_i (ik.2.cast ((Fintype.card_coe (B' ik.1)).trans (hB'_card ik.1)).symm)
            ⟨y.1, Finset.mem_biUnion.mpr ⟨ik.1, Finset.mem_univ _, y.2⟩⟩
          left_inv := fun v ↦ by
            apply Subtype.ext
            dsimp only
            set i := Classical.choose (Finset.mem_biUnion.mp v.2)
            set eqv_i := Fintype.equivFin (B' i)
            have hv_i : v.1 ∈ B' i := (Classical.choose_spec (Finset.mem_biUnion.mp v.2)).2
            have hcast :
                (((eqv_i ⟨v.1, hv_i⟩).cast ((Fintype.card_coe (B' i)).trans (hB'_card i))).cast
                  ((Fintype.card_coe (B' i)).trans (hB'_card i)).symm) = eqv_i ⟨v.1, hv_i⟩ := by
              ext; simp
            rw [hcast, eqv_i.symm_apply_apply]
          right_inv := fun ⟨i, k⟩ ↦ by
            dsimp only
            set y := (Fintype.equivFin (B' i)).symm
              (k.cast ((Fintype.card_coe (B' i)).trans (hB'_card i)).symm)
            have hy_mem : y.1 ∈ S_L := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, y.2⟩
            set i' := Classical.choose (Finset.mem_biUnion.mp hy_mem)
            have hi' : i' = i := by
              by_contra hne
              have hyB' := (Classical.choose_spec (Finset.mem_biUnion.mp hy_mem)).2
              exact Finset.disjoint_left.mp (hBB'_disj hne) hyB' y.2
            have hcast_eq : ∀ (j : Fin p) (hj : j = i) (hyj : y.1 ∈ B' j),
                (Fintype.equivFin (B' j) ⟨y.1, hyj⟩).cast
                  ((Fintype.card_coe (B' j)).trans (hB'_card j)) = k := by
              rintro j rfl hyj
              have hy_eq : (⟨y.1, hyj⟩ : B' j) = y := rfl
              rw [hy_eq]
              simp only [y, Equiv.apply_symm_apply]
              ext; simp
            exact Prod.ext hi' (hcast_eq i' hi' _) }
      refine { toEquiv := eqvB, map_rel_iff' := ?_ }
      intro v₁ v₂
      change (completeEquipartiteGraph p n₄).Adj (eqvB v₁) (eqvB v₂) ↔ L.Adj v₁.1 v₂.1
      rw [completeEquipartiteGraph_adj]
      dsimp only [eqvB]
      set i₁ := Classical.choose (Finset.mem_biUnion.mp v₁.2)
      set i₂ := Classical.choose (Finset.mem_biUnion.mp v₂.2)
      have hv₁ : v₁.1 ∈ B' i₁ := (Classical.choose_spec (Finset.mem_biUnion.mp v₁.2)).2
      have hv₂ : v₂.1 ∈ B' i₂ := (Classical.choose_spec (Finset.mem_biUnion.mp v₂.2)).2
      constructor
      · intro hne; exact hB'_adj i₁ i₂ hne v₁.1 hv₁ v₂.1 hv₂
      · intro hadj heq
        have hi_eq : i₁ = i₂ := heq
        rw [hi_eq] at hv₁
        exact hB'_ind i₂ hv₁ hv₂ hadj.ne hadj
    have hSL_edges : #(L.induce (S_L : Set (Fin n))).edgeFinset = p.choose 2 * n₄ ^ 2 := by
      rw [hSL_iso.card_edgeFinset_eq, card_edgeFinset_completeEquipartiteGraph]
    have hLrem_free : (T.edgeBlowUp (p + 1)).Free
        (L.induce ((Finset.univ \ S_L : Finset (Fin n)) : Set (Fin n))) := fun ⟨g⟩ ↦
      hL_free ⟨(Copy.induce L _).comp g⟩
    have hLrem_edges :
        #(L.induce ((Finset.univ \ S_L : Finset (Fin n)) : Set (Fin n))).edgeFinset ≤
          extremalNumber (n - n₄ * p) (T.edgeBlowUp (p + 1)) := by
      have hle := card_edgeFinset_le_extremalNumber hLrem_free
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        hWrem_card] at hle
      exact hle
    have hnp_le : n₄ * p ≤ n₁ * p := Nat.mul_le_mul_right p hn₄_le
    have hturan_sub := turanIndepEdgeCount_sub_mul (n := n) (n₄ := n₄) (p := p) (q := q)
      (by omega) (by omega)
    have hex_n := blowUpExcess_def T p n
    have hex_sub := blowUpExcess_def T p (n - n₄ * p)
    let remE : ℕ := #(L.induce ((Finset.univ \ S_L : Finset (Fin n)) : Set (Fin n))).edgeFinset
    have hL_split' : #L.edgeFinset = remE + p.choose 2 * n₄ ^ 2 + e_L := by
      dsimp only [remE, e_L]
      rw [hSL_edges] at hL_split
      omega
    have hL_ext_z : (extremalNumber n (T.edgeBlowUp (p + 1)) : ℤ) =
        (remE : ℤ) + (p.choose 2 * n₄ ^ 2 : ℤ) + (e_L : ℤ) := by
      rw [← hL_ext]; exact_mod_cast hL_split'
    have ht_z : (turanIndepEdgeCount n p (treeBlowUpParamQ T p) : ℤ) =
        (turanIndepEdgeCount (n - n₄ * p) p (treeBlowUpParamQ T p) : ℤ) +
          (p.choose 2 * n₄ ^ 2 : ℤ) + (e_H : ℤ) := by
      exact_mod_cast hturan_sub
    have hrem_z : (remE : ℤ) ≤ (extremalNumber (n - n₄ * p) (T.edgeBlowUp (p + 1)) : ℤ) := by
      exact_mod_cast hLrem_edges
    have heLH_z : (e_L : ℤ) < (e_H : ℤ) := by exact_mod_cast hlt_eL
    linarith
  · have he_eq : e_L = e_H := by omega
    have hE_eq : #E = q - 1 := by
      have : ((q - 1) - #E) * n₄ = 0 := by omega
      have h0 := (Nat.mul_eq_zero.mp this).resolve_right (by omega)
      omega
    have hD_empty : D_set = ∅ := by
      have : #D_set * K = 0 := by omega
      exact Finset.card_eq_zero.mp ((Nat.mul_eq_zero.mp this).resolve_right hK_pos.ne')
    have he_C_eq : ∑ v ∈ Finset.univ.biUnion C', #(L.neighborFinset v ∩ S_L) =
        #(Finset.univ.biUnion C') * (n₄ * (p - 1)) := by
      have hE_le : ∑ v ∈ E, #(L.neighborFinset v ∩ S_L) ≤ (q - 1) * (n₄ * p) := by
        simpa [hE_eq] using he_E
      have hD_zero : ∑ v ∈ D_set, #(L.neighborFinset v ∩ S_L) = 0 := by simp [hD_empty]
      have hC_card_eq : #(Finset.univ.biUnion C') = n - n₄ * p - (q - 1) := by
        rw [hD_empty, Finset.card_empty] at hC'_sum_card
        omega
      have he_H_alt : e_H = (q - 1) * (n₄ * p) + (n - n₄ * p - (q - 1)) * (n₄ * (p - 1)) := by
        dsimp only [e_H]
        zify [show q - 1 ≤ n - n₄ * p by omega, show 1 ≤ p by omega]
        ring
      have hC_mul_eq : #(Finset.univ.biUnion C') * (n₄ * (p - 1)) =
          (n - n₄ * p - (q - 1)) * (n₄ * (p - 1)) := by rw [hC_card_eq]
      linarith [he_eq, heL_eq, hD_zero, hE_le, he_C, he_H_alt, hC_mul_eq]
    have hC'_complete : ∀ i, ∀ x ∈ C' i, ∀ j, i ≠ j → ∀ y ∈ B' j, L.Adj x y := by
      intro i x hx j hij y hy
      have hfull : #(L.neighborFinset x ∩ S_L) = n₄ * (p - 1) := by
        by_contra hne_deg
        have hlt_deg : #(L.neighborFinset x ∩ S_L) < n₄ * (p - 1) :=
          lt_of_le_of_ne (he_C_each i x hx) hne_deg
        have hx_U : x ∈ Finset.univ.biUnion C' :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
        have hsum_lt : ∑ v ∈ Finset.univ.biUnion C', #(L.neighborFinset v ∩ S_L) <
            #(Finset.univ.biUnion C') * (n₄ * (p - 1)) := by
          have hrest_le :
              ∑ v ∈ (Finset.univ.biUnion C').erase x, #(L.neighborFinset v ∩ S_L) ≤
                ((Finset.univ.biUnion C').erase x).card * (n₄ * (p - 1)) := by
            calc
              ∑ v ∈ (Finset.univ.biUnion C').erase x, #(L.neighborFinset v ∩ S_L)
                ≤ ∑ _v ∈ (Finset.univ.biUnion C').erase x, (n₄ * (p - 1)) := by
                  refine Finset.sum_le_sum fun v hv ↦ ?_
                  obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase hv)
                  exact he_C_each k v hvk
              _ = ((Finset.univ.biUnion C').erase x).card * (n₄ * (p - 1)) := by
                  rw [Finset.sum_const, smul_eq_mul]
          rw [← Finset.add_sum_erase _ _ hx_U]
          have hcard_er := Finset.card_erase_add_one hx_U
          calc
            #(L.neighborFinset x ∩ S_L) +
                ∑ v ∈ (Finset.univ.biUnion C').erase x, #(L.neighborFinset v ∩ S_L)
              < n₄ * (p - 1) + ((Finset.univ.biUnion C').erase x).card * (n₄ * (p - 1)) := by
                omega
            _ = #(Finset.univ.biUnion C') * (n₄ * (p - 1)) := by
                rw [← hcard_er]; ring
        omega
      have hsub : L.neighborFinset x ∩ S_L ⊆ S_L \ B' i := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzn, hzS⟩
        exact Finset.mem_sdiff.mpr ⟨hzS, fun hzB ↦
          hBC'_no_edge i x hx z hzB ((mem_neighborFinset L x z).mp hzn)⟩
      have hcard_rhs : #(S_L \ B' i) = n₄ * (p - 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_biUnion_of_mem B' (Finset.mem_univ i)),
          hSL_card, hB'_card i]
        zify [Nat.le_mul_of_pos_right n₄ (show 0 < p by omega), show 1 ≤ p by omega]; ring
      have heq_set : L.neighborFinset x ∩ S_L = S_L \ B' i :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_in : y ∈ S_L \ B' i := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩,
          fun hyi ↦ Finset.disjoint_left.mp (hBB'_disj hij) hyi hy⟩
      rw [← heq_set] at hy_in
      exact (mem_neighborFinset L x y).mp (Finset.mem_inter.mp hy_in).1
    have hE_free : FamilyFree (boundaryFamily T p) (L.induce (E : Set (Fin n))) := by
      rw [familyFree_iff]
      intro B_mem hB_mem ⟨fB⟩
      rw [boundaryFamily_def] at hB_mem
      split_ifs at hB_mem
      · rcases hB_mem with ⟨P, hP, A, hA_cov, _, ⟨eB⟩⟩
        have hEA : P.2.induce A ⊑ L.induce (E : Set (Fin n)) := ⟨fB.comp eB.symm.toCopy⟩
        have hB'_size : ∀ i, 2 * V_H ≤ (B' i).card := fun i ↦ by rw [hB'_card i]; exact hV_n₄
        exact hL_free ⟨(edgeBlowUp_isContained_of_copy_induce_vertexCover hT hT_ne hp hP hA_cov
          E hEA B' hB'_size (fun i x hx y hy ↦ hEB'_adj x hx i y hy)
          hB'_adj hEB'_disj hBB'_disj).some⟩
      · obtain ⟨eB⟩ := mem_singletonFamily_iff.mp hB_mem
        have hcard := Fintype.card_le_of_injective (fB.comp eB.symm.toCopy)
          (fB.comp eB.symm.toCopy).injective
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
          Set.ncard_coe_finset, hE_eq] at hcard
        omega
    have hcover_all : E ∪ (Finset.univ.biUnion B' ∪ Finset.univ.biUnion C') = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hxB : x ∈ Finset.univ.biUnion B'
      · exact Or.inr (Or.inl hxB)
      · have hx_sdiff : x ∈ Finset.univ \ Finset.univ.biUnion B' :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩
        rw [hWrem_eq, hD_empty, Finset.union_empty] at hx_sdiff
        rcases Finset.mem_union.mp hx_sdiff with hxE | hxC
        · exact Or.inl hxE
        · exact Or.inr (Or.inr hxC)
    right
    exact ⟨n₄, E, B', C', hm_n₄, hn₄_le, hE_eq, hE_free, hB'_card, hEB'_disj, hEC'_disj,
      hBC'_disj, hBB'_disj, hCC'_disj, hBC'_ne_disj, hcover_all, hB'_ind, hB'_adj, hEB'_adj,
      hBC'_no_edge, hC'_complete⟩

end Papers.arxiv_2206_05162

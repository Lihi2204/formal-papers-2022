module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Ba, Heping Zhang, "The structure
   connectivity of Data Center Networks", arXiv:2212.13003, https://arxiv.org/abs/2212.13003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13003.BCDCNeighborhood
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.Linarith

/-!
# Path- and Cycle-Structure Connectivity of $B_n$

This module formalizes Section 4 (Lemmas 4.9--4.10 and Theorems 4.11--4.12) of Ba--Zhang
(`arXiv:2212.13003v1`) on the $P_k$-structure, $P_k$-substructure, and $C_k$-substructure
connectivities of the $n$-dimensional BCDC graph $B_n$ (`bcdcGraph n`) for $n \ge 4$ and
$4 \le k \le 2n - 1$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Lemma 4.9 ($P_k$-substructure connectivity lower bound):
  `Papers.arxiv_2212_13003.substructureConnectivity_bcdcGraph_path_ge`.
* Lemma 4.10 ($P_k$-structure connectivity upper bound):
  `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_path_le`.
* Theorem 4.11 ($P_k$-structure and substructure connectivity of $B_n$):
  `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_path_eq`,
  `Papers.arxiv_2212_13003.substructureConnectivity_bcdcGraph_path_eq`.
* Theorem 4.12 ($C_k$-substructure connectivity of $B_n$):
  `Papers.arxiv_2212_13003.substructureConnectivity_bcdcGraph_cycle_eq`.

## Source correspondence

* `arxiv.tex:570-635` (Section 4):
  * Lemma 4.9 (, `arxiv.tex:570-586`):
    `substructureConnectivity_bcdcGraph_path_ge`.
  * Lemma 4.10 (, `arxiv.tex:588-610`):
    `structureConnectivity_bcdcGraph_path_le`.
  * Theorem 4.11 (, `arxiv.tex:612-622`):
    `structureConnectivity_bcdcGraph_path_eq`, `substructureConnectivity_bcdcGraph_path_eq`.
  * Theorem 4.12 (`arxiv.tex:624-635`):
    `substructureConnectivity_bcdcGraph_cycle_eq`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2212_13003

/-! ### 1. Path Subgraphs from Lists and List Slicing Helpers -/

private def listPathSubgraph {V : Type*} (G : SimpleGraph V) (L : List V)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) : G.Subgraph where
  verts := {x | x ∈ L}
  Adj x y := ∃ (i : ℕ) (hi : i + 1 < L.length),
    (x = L[i] ∧ y = L[i + 1]) ∨ (x = L[i + 1] ∧ y = L[i])
  adj_sub := by
    rintro x y ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hadj i hi
    · exact (hadj i hi).symm
  edge_vert := by
    rintro x y ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact List.getElem_mem _
  symm := ⟨by
    rintro x y ⟨i, hi, h | h⟩
    · exact ⟨i, hi, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨i, hi, Or.inl ⟨h.2, h.1⟩⟩⟩

private theorem mem_listPathSubgraph_verts {V : Type*} {G : SimpleGraph V} {L : List V}
    {hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]} {x : V} :
    x ∈ (listPathSubgraph G L hadj).verts ↔ x ∈ L :=
  Iff.rfl

private def listPathSubgraph_iso {V : Type*} [DecidableEq V] {G : SimpleGraph V} {L : List V}
    (hnodup : L.Nodup) (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
    {k : ℕ} (hlen : L.length = k) :
    (listPathSubgraph G L hadj).coe ≃g pathGraph k where
  toFun x := ⟨L.idxOf x.1, hlen ▸ List.idxOf_lt_length_iff.2 x.2⟩
  invFun i := ⟨L[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm), List.getElem_mem _⟩
  left_inv x := by
    ext
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 x.2)
  right_inv i := by
    ext
    dsimp
    exact hnodup.idxOf_getElem i.1 (Nat.lt_of_lt_of_eq i.2 hlen.symm)
  map_rel_iff' := by
    intro a b
    rw [pathGraph_adj]
    have ha_lt : L.idxOf a.1 < L.length := List.idxOf_lt_length_iff.2 a.2
    have hb_lt : L.idxOf b.1 < L.length := List.idxOf_lt_length_iff.2 b.2
    constructor
    · rintro (h | h)
      · change L.idxOf a.1 + 1 = L.idxOf b.1 at h
        refine ⟨L.idxOf a.1, h ▸ hb_lt, Or.inl ⟨?_, ?_⟩⟩
        · exact (List.getElem_idxOf ha_lt).symm
        · simp [h]
      · change L.idxOf b.1 + 1 = L.idxOf a.1 at h
        refine ⟨L.idxOf b.1, h ▸ ha_lt, Or.inr ⟨?_, ?_⟩⟩
        · simp [h]
        · exact (List.getElem_idxOf hb_lt).symm
    · rintro ⟨m, hm, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · have hia : L.idxOf a.1 = m := by rw [ha]; exact hnodup.idxOf_getElem m (by omega)
        have hib : L.idxOf b.1 = m + 1 := by rw [hb]; exact hnodup.idxOf_getElem (m + 1) hm
        left; dsimp; omega
      · have hia : L.idxOf a.1 = m + 1 := by rw [ha]; exact hnodup.idxOf_getElem (m + 1) hm
        have hib : L.idxOf b.1 = m := by rw [hb]; exact hnodup.idxOf_getElem m (by omega)
        right; dsimp; omega

private theorem listAdj_reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) :
    ∀ (i : ℕ) (hi : i + 1 < L.reverse.length), G.Adj L.reverse[i] L.reverse[i + 1] := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hj : L.length - 1 - (i + 1) + 1 < L.length := by omega
  simpa [show L.length - 1 - i = L.length - 1 - (i + 1) + 1 by omega] using
    (hadj (L.length - 1 - (i + 1)) hj).symm

private theorem listAdj_append {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List V}
    (hadj₁ : ∀ (i : ℕ) (hi : i + 1 < L₁.length), G.Adj L₁[i] L₁[i + 1])
    (hadj₂ : ∀ (i : ℕ) (hi : i + 1 < L₂.length), G.Adj L₂[i] L₂[i + 1])
    (h1 : 0 < L₁.length) (h2 : 0 < L₂.length)
    (hlink : G.Adj L₁[L₁.length - 1] L₂[0]) :
    ∀ (i : ℕ) (hi : i + 1 < (L₁ ++ L₂).length),
      G.Adj (L₁ ++ L₂)[i] (L₁ ++ L₂)[i + 1] := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hi1 : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
    exact hadj₁ i hi1
  · by_cases heq : i + 1 = L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hi_eq : i = L₁.length - 1 := by omega
      subst hi_eq
      simpa [show L₁.length - 1 + 1 - L₁.length = 0 by omega] using hlink
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa [show i + 1 - L₁.length = (i - L₁.length) + 1 by omega] using
        hadj₂ (i - L₁.length) (by omega)

private theorem listAdj_drop_take {V : Type*} {G : SimpleGraph V} {L : List V}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (a k : ℕ) (hak : a + k ≤ L.length) :
    ∀ (i : ℕ) (hi : i + 1 < ((L.drop a).take k).length),
      G.Adj ((L.drop a).take k)[i] ((L.drop a).take k)[i + 1] := by
  intro i hi
  rw [List.length_take, List.length_drop] at hi
  have hik : i + 1 < k := by omega
  rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
  simpa [show a + (i + 1) = a + i + 1 by omega] using hadj (a + i) (by omega)

private theorem nodup_drop_take {V : Type*} {L : List V} (h : L.Nodup) (a k : ℕ) :
    ((L.drop a).take k).Nodup :=
  (h.sublist (List.drop_sublist a L)).sublist (List.take_sublist k _)

private theorem length_drop_take {V : Type*} {L : List V} {a k : ℕ} (hak : a + k ≤ L.length) :
    ((L.drop a).take k).length = k := by
  rw [List.length_take, List.length_drop]; omega

private theorem mem_drop_take_of_lt {V : Type*} {L : List V} {q k idx : ℕ}
    (hk : 0 < k) (hqk : q * k ≤ L.length) (hidx : idx < q * k) :
    L[idx] ∈ (L.drop ((idx / k) * k)).take k := by
  have hdiv_lt : idx / k < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmul_le : (idx / k) * k + k ≤ L.length := by
    have : (idx / k + 1) * k ≤ q * k := Nat.mul_le_mul_right k hdiv_lt
    linarith
  have hmod : idx % k < ((L.drop ((idx / k) * k)).take k).length := by
    rw [length_drop_take hmul_le]
    exact Nat.mod_lt idx hk
  have heq : ((L.drop ((idx / k) * k)).take k)[idx % k] = L[idx] := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    exact Nat.div_add_mod' idx k
  rw [← heq]
  exact List.getElem_mem hmod

/-! ### 2. Lower Bound (Lemma 4.9 and Cycle Lower Bound for Theorem 4.12) -/

private theorem not_inter_both_of_connected_of_subset_union {n : ℕ}
    {L R : Finset (BCDCVertex n)} (hdisj : Disjoint L R)
    (hno : ∀ e₁ ∈ L, ∀ e₂ ∈ R, ¬ (bcdcGraph n).Adj e₁ e₂)
    {T : (bcdcGraph n).Subgraph} (hT : T.Connected)
    (hsub : T.verts ⊆ (L : Set (BCDCVertex n)) ∪ (R : Set (BCDCVertex n))) :
    ¬ ((T.verts ∩ (L : Set (BCDCVertex n))).Nonempty ∧
      (T.verts ∩ (R : Set (BCDCVertex n))).Nonempty) := by
  rintro ⟨⟨x, hxT, hxL⟩, ⟨y, hyT, hyR⟩⟩
  obtain ⟨w⟩ := hT ⟨x, hxT⟩ ⟨y, hyT⟩
  have hmemR : ∀ {a b : T.verts} (p : T.coe.Walk a b), a.1 ∈ L → b.1 ∈ R → False := by
    intro a b p
    induction p with
    | nil => exact fun haL haR ↦ Finset.disjoint_left.1 hdisj haL haR
    | @cons a c b hadj p ih =>
      intro haL hbR
      rcases hsub c.2 with hcL | hcR
      · exact ih hcL hbR
      · exact hno a.1 haL c.1 hcR (T.adj_sub hadj)
  exact hmemR w hxL hyR

private theorem lower_substructureConnectivity_bcdcGraph_of_encard_le {W : Type*}
    {H : SimpleGraph W} {n k : ℕ} (hn : 4 ≤ n) (hk1 : 4 ≤ k)
    (hbound : ∀ T : (bcdcGraph n).Subgraph, T.Connected → T.coe ⊑ H → T.verts.encard ≤ k) :
    (if 4 ≤ k ∧ k ≤ n - 1 ∧ k ∣ (n - 1)
      then (((2 * n - 2) / k : ℕ) : ℕ∞)
      else (((2 * n - 1 + k - 1) / k : ℕ) : ℕ∞)) ≤
      (bcdcGraph n).substructureConnectivity H := by
  rw [le_substructureConnectivity_iff]
  intro F hF
  obtain ⟨hFcut, hFmem⟩ := (isSubstructureCut_iff _ _ _).1 hF
  by_contra! hlt
  split_ifs at hlt with hcond
  · cases hFe : F.encard with
    | top => rw [hFe] at hlt; exact (not_top_lt hlt).elim
    | coe c =>
      rw [hFe] at hlt
      have hc : c < (2 * n - 2) / k := by exact_mod_cast hlt
      have hvc : (bcdcGraph n).vertexConnectivity ≤ (subgraphSetVerts F).encard :=
        hFcut.isVertexCut.vertexConnectivity_le
      have hverts : (subgraphSetVerts F).encard ≤ (k : ℕ∞) * F.encard :=
        encard_subgraphSetVerts_le_mul fun T hTF ↦
          hbound T (hFmem T hTF).1 (hFmem T hTF).2
      rw [vertexConnectivity_bcdcGraph (by omega)] at hvc
      rw [hFe] at hverts
      have hle : ((2 * n - 2 : ℕ) : ℕ∞) ≤ ((k * c : ℕ) : ℕ∞) := by
        calc ((2 * n - 2 : ℕ) : ℕ∞) ≤ (subgraphSetVerts F).encard := hvc
          _ ≤ (k : ℕ∞) * (c : ℕ∞) := hverts
          _ = ((k * c : ℕ) : ℕ∞) := by norm_cast
      have hle_nat : 2 * n - 2 ≤ k * c := by exact_mod_cast hle
      have hmul_le : k * (c + 1) ≤ k * ((2 * n - 2) / k) := Nat.mul_le_mul_left k hc
      have hdiv_le : k * ((2 * n - 2) / k) ≤ 2 * n - 2 := Nat.mul_div_le (2 * n - 2) k
      have hk_add : k * c + k = k * (c + 1) := (Nat.mul_succ k c).symm
      omega
  · have hnotdvd : ¬ k ∣ (n - 1) := by
      intro hdvd
      exact hcond ⟨hk1, Nat.le_of_dvd (by omega) hdvd, hdvd⟩
    have hdiv_eq : (2 * n - 1 + k - 1) / k = (2 * n - 2) / k + 1 := by
      rw [show 2 * n - 1 + k - 1 = (2 * n - 2) + k by omega]
      exact Nat.add_div_right (2 * n - 2) (by omega)
    rw [hdiv_eq] at hlt
    cases hFe : F.encard with
    | top => rw [hFe] at hlt; exact (not_top_lt hlt).elim
    | coe c =>
      rw [hFe] at hlt
      have hc : c ≤ (2 * n - 2) / k := Nat.lt_succ_iff.1 (by exact_mod_cast hlt)
      have hverts_le : (subgraphSetVerts F).encard ≤ ((k * c : ℕ) : ℕ∞) := by
        calc (subgraphSetVerts F).encard
            ≤ (k : ℕ∞) * F.encard :=
              encard_subgraphSetVerts_le_mul fun T hTF ↦
                hbound T (hFmem T hTF).1 (hFmem T hTF).2
          _ = ((k * c : ℕ) : ℕ∞) := by rw [hFe]; norm_cast
      have hkc_le : k * c ≤ 2 * n - 2 :=
        (Nat.mul_le_mul_left k hc).trans (Nat.mul_div_le (2 * n - 2) k)
      have hverts_lt : (subgraphSetVerts F).encard < (bcdcGraph n).extraVertexConnectivity 1 := by
        rw [extraVertexConnectivity_bcdcGraph_one hn]
        exact hverts_le.trans_lt (by exact_mod_cast (by omega : k * c < 3 * n - 4))
      obtain ⟨u, _, huN⟩ :=
        exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity hFcut hverts_lt
      have hN_card : ((bcdcGraph n).neighborSet u).encard = ((2 * n - 2 : ℕ) : ℕ∞) := by
        rw [← coe_neighborFinset, Set.encard_coe_eq_coe_finsetCard,
          card_neighborFinset_eq_degree, degree_bcdcGraph (by omega) u]
      have hN_le_kc : 2 * n - 2 ≤ k * c := by
        have h1 : ((2 * n - 2 : ℕ) : ℕ∞) ≤ ((k * c : ℕ) : ℕ∞) :=
          hN_card ▸ (Set.encard_le_encard huN).trans hverts_le
        exact_mod_cast h1
      have hkc_eq : k * c = 2 * n - 2 := le_antisymm hkc_le hN_le_kc
      have hverts_eq_N : subgraphSetVerts F = (bcdcGraph n).neighborSet u := by
        have hfin : (subgraphSetVerts F).Finite :=
          Set.finite_of_encard_le_coe (hverts_le.trans (by rw [hkc_eq]))
        have hsub_fin : (bcdcGraph n).neighborFinset u ⊆ hfin.toFinset := by
          intro x hx
          rw [Set.Finite.mem_toFinset]
          exact huN ((mem_neighborFinset _ _ _).1 hx)
        have h1 : (hfin.toFinset.card : ℕ∞) = (subgraphSetVerts F).encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        have h2 : (((bcdcGraph n).neighborFinset u).card : ℕ∞) = ((2 * n - 2 : ℕ) : ℕ∞) := by
          rw [card_neighborFinset_eq_degree, degree_bcdcGraph (by omega) u]
        have hcard_enat :
            (hfin.toFinset.card : ℕ∞) ≤ (((bcdcGraph n).neighborFinset u).card : ℕ∞) := by
          rw [h1, h2]
          exact hverts_le.trans (by rw [hkc_eq])
        have hcard_fin : hfin.toFinset.card ≤ ((bcdcGraph n).neighborFinset u).card := by
          exact_mod_cast hcard_enat
        have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_fin
        rw [← Set.Finite.coe_toFinset hfin, ← heq_fin, coe_neighborFinset]
      obtain ⟨L, R, hLcard, hRcard, hdisj, hunion, _, _, hLR⟩ :=
        exists_neighborSet_split_bcdcGraph (by omega) u
      let FL : Set (bcdcGraph n).Subgraph :=
        {T ∈ F | (T.verts ∩ (L : Set (BCDCVertex n))).Nonempty}
      let FR : Set (bcdcGraph n).Subgraph :=
        {T ∈ F | (T.verts ∩ (R : Set (BCDCVertex n))).Nonempty}
      have hdisjF : Disjoint FL FR := by
        refine Set.disjoint_left.2 fun T hTL hTR ↦ ?_
        have hTsub : T.verts ⊆ (L : Set (BCDCVertex n)) ∪ (R : Set (BCDCVertex n)) := by
          intro x hxT
          have hxN : x ∈ (bcdcGraph n).neighborSet u := by
            rw [← hverts_eq_N]; exact mem_subgraphSetVerts.2 ⟨T, hTL.1, hxT⟩
          rw [mem_neighborSet, ← mem_neighborFinset, ← hunion, Finset.mem_union] at hxN
          exact hxN
        exact not_inter_both_of_connected_of_subset_union hdisj hLR
          (hFmem T hTL.1).1 hTsub ⟨hTL.2, hTR.2⟩
      have hcovL : (L : Set (BCDCVertex n)) ⊆ subgraphSetVerts FL := by
        intro x hxL
        have hxN : x ∈ (bcdcGraph n).neighborSet u := by
          rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]
          exact Finset.mem_union_left _ hxL
        obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
        exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, ⟨x, hxT, hxL⟩⟩, hxT⟩
      have hcovR : (R : Set (BCDCVertex n)) ⊆ subgraphSetVerts FR := by
        intro x hxR
        have hxN : x ∈ (bcdcGraph n).neighborSet u := by
          rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]
          exact Finset.mem_union_right _ hxR
        obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
        exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, ⟨x, hxT, hxR⟩⟩, hxT⟩
      have hLmul : ((n - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) * FL.encard := by
        rw [← hLcard, ← Set.encard_coe_eq_coe_finsetCard]
        exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovL fun T hT ↦
          (Set.encard_le_encard Set.inter_subset_left).trans
            (hbound T (hFmem T hT.1).1 (hFmem T hT.1).2)
      have hRmul : ((n - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) * FR.encard := by
        rw [← hRcard, ← Set.encard_coe_eq_coe_finsetCard]
        exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovR fun T hT ↦
          (Set.encard_le_encard Set.inter_subset_left).trans
            (hbound T (hFmem T hT.1).1 (hFmem T hT.1).2)
      cases hFL : FL.encard with
      | top =>
        have hle : FL.encard ≤ (c : ℕ∞) := hFe ▸ Set.encard_le_encard (fun _ h ↦ h.1)
        rw [hFL] at hle
        exact absurd hle (by simp)
      | coe cL =>
        cases hFR : FR.encard with
        | top =>
          have hle : FR.encard ≤ (c : ℕ∞) := hFe ▸ Set.encard_le_encard (fun _ h ↦ h.1)
          rw [hFR] at hle
          exact absurd hle (by simp)
        | coe cR =>
          have hFLR : ((cL + cR : ℕ) : ℕ∞) ≤ (c : ℕ∞) := by
            calc ((cL + cR : ℕ) : ℕ∞) = (cL : ℕ∞) + (cR : ℕ∞) := by norm_cast
              _ = FL.encard + FR.encard := by rw [hFL, hFR]
              _ = (FL ∪ FR).encard := (Set.encard_union_eq hdisjF).symm
              _ ≤ F.encard :=
                Set.encard_le_encard (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
              _ = (c : ℕ∞) := hFe
          have hLR_nat : cL + cR ≤ c := by exact_mod_cast hFLR
          have hLn : n - 1 ≤ k * cL := by
            rw [hFL] at hLmul
            exact_mod_cast hLmul
          have hRn : n - 1 ≤ k * cR := by
            rw [hFR] at hRmul
            exact_mod_cast hRmul
          have hsum : k * cL + k * cR ≤ 2 * n - 2 := by
            calc k * cL + k * cR = k * (cL + cR) := (Nat.mul_add k cL cR).symm
              _ ≤ k * c := Nat.mul_le_mul_left k hLR_nat
              _ = 2 * n - 2 := hkc_eq
          have hkdvd : k * cL = n - 1 := by omega
          exact hnotdvd ⟨cL, hkdvd.symm⟩

/-- Lower bound on the $P_k$-substructure connectivity of $B_n$ for `4 ≤ n` and
`4 ≤ k ≤ 2 * n - 1`. -/
theorem substructureConnectivity_bcdcGraph_path_ge {n k : ℕ}
    (hn : 4 ≤ n) (hk1 : 4 ≤ k) (_hk2 : k ≤ 2 * n - 1) :
    (if 4 ≤ k ∧ k ≤ n - 1 ∧ k ∣ (n - 1)
      then (((2 * n - 2) / k : ℕ) : ℕ∞)
      else (((2 * n - 1 + k - 1) / k : ℕ) : ℕ∞)) ≤
      (bcdcGraph n).substructureConnectivity (pathGraph k) :=
  lower_substructureConnectivity_bcdcGraph_of_encard_le hn hk1
    fun _ _ hsub ↦ encard_verts_le_of_isContained_pathGraph hsub

/-! ### 3. Explicit Path Constructions and Lemma 4.10 -/

private noncomputable def leftNbrPath (n : ℕ) (hn : 1 ≤ n) : List (BCDCVertex n) :=
  List.ofFn (bcdcLeftVert hn)

private theorem length_leftNbrPath (n : ℕ) (hn : 1 ≤ n) :
    (leftNbrPath n hn).length = n - 1 := by
  simp [leftNbrPath]

private theorem nodup_leftNbrPath (n : ℕ) (hn : 1 ≤ n) :
    (leftNbrPath n hn).Nodup :=
  List.nodup_ofFn.2 (bcdcLeftVert_injective hn)

private theorem adj_leftNbrPath (n : ℕ) (hn : 1 ≤ n) :
    ∀ (i : ℕ) (hi : i + 1 < (leftNbrPath n hn).length),
      (bcdcGraph n).Adj (leftNbrPath n hn)[i] (leftNbrPath n hn)[i + 1] := by
  intro i hi
  rw [length_leftNbrPath] at hi
  simp only [leftNbrPath, List.getElem_ofFn]
  exact bcdcLeftVert_adj hn (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

private theorem mem_leftNbrPath_iff {n : ℕ} (hn : 1 ≤ n) {e : BCDCVertex n} :
    e ∈ leftNbrPath n hn ↔ ∃ i : Fin (n - 1), e = bcdcLeftVert hn i := by
  simp [leftNbrPath, eq_comm]

private noncomputable def rightNbrPath (n : ℕ) (hn : 1 ≤ n) : List (BCDCVertex n) :=
  List.ofFn (bcdcRightVert hn)

private theorem length_rightNbrPath (n : ℕ) (hn : 1 ≤ n) :
    (rightNbrPath n hn).length = n - 1 := by
  simp [rightNbrPath]

private theorem nodup_rightNbrPath (n : ℕ) (hn : 1 ≤ n) :
    (rightNbrPath n hn).Nodup :=
  List.nodup_ofFn.2 (bcdcRightVert_injective hn)

private theorem adj_rightNbrPath (n : ℕ) (hn : 1 ≤ n) :
    ∀ (i : ℕ) (hi : i + 1 < (rightNbrPath n hn).length),
      (bcdcGraph n).Adj (rightNbrPath n hn)[i] (rightNbrPath n hn)[i + 1] := by
  intro i hi
  rw [length_rightNbrPath] at hi
  simp only [rightNbrPath, List.getElem_ofFn]
  exact bcdcRightVert_adj hn (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

private theorem mem_rightNbrPath_iff {n : ℕ} (hn : 1 ≤ n) {e : BCDCVertex n} :
    e ∈ rightNbrPath n hn ↔ ∃ i : Fin (n - 1), e = bcdcRightVert hn i := by
  simp [rightNbrPath, eq_comm]

private noncomputable def bridgePath (n : ℕ) (hn : 2 ≤ n) : List (BCDCVertex n) :=
  (leftNbrPath n (by omega) ++ [bcdcBridgeLast hn]) ++ (rightNbrPath n (by omega)).reverse

private theorem length_bridgePath (n : ℕ) (hn : 2 ≤ n) :
    (bridgePath n hn).length = 2 * n - 1 := by
  simp only [bridgePath, List.length_append, List.length_singleton, List.length_reverse,
    length_leftNbrPath, length_rightNbrPath]
  omega

private theorem nodup_bridgePath (n : ℕ) (hn : 2 ≤ n) :
    (bridgePath n hn).Nodup := by
  refine List.Nodup.append (List.Nodup.append (nodup_leftNbrPath n (by omega))
    (List.nodup_singleton _) ?_) ?_ ?_
  · intro x hx1 hx2
    rw [List.mem_singleton] at hx2
    rw [mem_leftNbrPath_iff] at hx1
    rcases hx1 with ⟨i, rfl⟩
    exact bcdcBridgeLast_ne_bcdcLeftVert hn i hx2.symm
  · rw [List.nodup_reverse]; exact nodup_rightNbrPath n (by omega)
  · intro x hx1 hx2
    rw [List.mem_append, List.mem_singleton, mem_leftNbrPath_iff] at hx1
    rw [List.mem_reverse, mem_rightNbrPath_iff] at hx2
    rcases hx2 with ⟨j, rfl⟩
    rcases hx1 with ⟨i, h⟩ | h
    · exact bcdcLeftVert_ne_bcdcRightVert (by omega) i j h.symm
    · exact bcdcBridgeLast_ne_bcdcRightVert hn j h.symm

private theorem adj_bridgePath (n : ℕ) (hn : 2 ≤ n) :
    ∀ (i : ℕ) (hi : i + 1 < (bridgePath n hn).length),
      (bcdcGraph n).Adj (bridgePath n hn)[i] (bridgePath n hn)[i + 1] := by
  have h1 : ∀ (i : ℕ) (hi : i + 1 < (leftNbrPath n (by omega) ++ [bcdcBridgeLast hn]).length),
      (bcdcGraph n).Adj (leftNbrPath n (by omega) ++ [bcdcBridgeLast hn])[i]
        (leftNbrPath n (by omega) ++ [bcdcBridgeLast hn])[i + 1] := by
    refine listAdj_append (adj_leftNbrPath n (by omega)) (fun i hi ↦ by simp at hi)
      (by rw [length_leftNbrPath]; omega) (by simp) ?_
    simp only [leftNbrPath, List.length_ofFn, List.getElem_ofFn, List.getElem_singleton]
    exact bcdcLeftVert_last_adj_bcdcBridgeLast hn
  refine listAdj_append h1 (listAdj_reverse (adj_rightNbrPath n (by omega)))
    (by simp [length_leftNbrPath]) (by rw [List.length_reverse, length_rightNbrPath]; omega) ?_
  simp only [List.length_append, List.length_singleton, length_leftNbrPath, Nat.add_sub_cancel]
  rw [List.getElem_append_right (by simp [length_leftNbrPath])]
  simp only [length_leftNbrPath, Nat.sub_self, List.getElem_singleton]
  rw [List.getElem_reverse (by rw [List.length_reverse, length_rightNbrPath]; omega)]
  simp only [Nat.sub_zero, length_rightNbrPath]
  simp only [rightNbrPath, List.getElem_ofFn]
  exact (bcdcRightVert_last_adj_bcdcBridgeLast hn).symm

private theorem mem_bridgePath_iff {n : ℕ} (hn : 2 ≤ n) {e : BCDCVertex n} :
    e ∈ bridgePath n hn ↔
      e = bcdcBridgeLast hn ∨ (∃ i : Fin (n - 1), e = bcdcLeftVert (by omega) i) ∨
        (∃ i : Fin (n - 1), e = bcdcRightVert (by omega) i) := by
  simp only [bridgePath, List.mem_append, List.mem_singleton, List.mem_reverse,
    mem_leftNbrPath_iff, mem_rightNbrPath_iff]
  tauto

private def skipLastDim {n : ℕ} (_hn : 2 ≤ n) (i : Fin (n - 1)) : Fin n :=
  if i.1 < n - 2 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

private theorem skipLastDim_val {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (skipLastDim hn i).1 = if i.1 < n - 2 then i.1 else i.1 + 1 := by
  change (if i.1 < n - 2 then (⟨i.1, by omega⟩ : Fin n) else ⟨i.1 + 1, by omega⟩).1 = _
  split_ifs <;> rfl

private theorem skipLastDim_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (skipLastDim hn i).1 ≠ n - 2 := by
  rw [skipLastDim_val]
  split_ifs <;> omega

private theorem skipLastDim_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (skipLastDim hn) := by
  intro i j h
  have hval := congrArg Fin.val h
  rw [skipLastDim_val, skipLastDim_val] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

private def vExtVert {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) : BCDCVertex n :=
  ⟨s(baseVNbr n ⟨n - 2, by omega⟩,
      crossedCubeNbr n (baseVNbr n ⟨n - 2, by omega⟩) (skipLastDim hn i)),
    (crossedCubeGraph n).mem_edgeSet.2
      (crossedCubeNbr_adj n (baseVNbr n ⟨n - 2, by omega⟩) (skipLastDim hn i))⟩

private theorem vExtVert_val {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (vExtVert hn i : Sym2 (Fin n → Bool)) =
      s(baseVNbr n ⟨n - 2, by omega⟩,
        crossedCubeNbr n (baseVNbr n ⟨n - 2, by omega⟩) (skipLastDim hn i)) :=
  rfl

private theorem vExtVert_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (vExtVert hn) := by
  intro i j h
  have hval := congrArg Subtype.val h
  simp only [vExtVert_val, Sym2.eq_iff] at hval
  rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact skipLastDim_injective hn (crossedCubeNbr_dim_injective n _ h2)
  · exact ((crossedCubeNbr_adj n _ (skipLastDim hn j)).ne h1).elim

private theorem vExtVert_ne_bcdcLeftVert {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    vExtVert hn i ≠ bcdcLeftVert (by omega) j := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [vExtVert_val, bcdcLeftVert_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact baseVNbr_ne_baseV _ h1
  · have hinv : crossedCubeNbr n (baseVNbr n ⟨n - 2, by omega⟩) ⟨n - 2, by omega⟩ =
        baseV n := by
      rw [baseVNbr_def]; exact crossedCubeNbr_involutive n (baseV n) ⟨n - 2, by omega⟩
    have hdim := crossedCubeNbr_dim_injective n _ (h2.trans hinv.symm)
    exact skipLastDim_ne hn i (congrArg Fin.val hdim)

private theorem vExtVert_ne_baseU {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    vExtVert hn i ≠ baseU n (by omega) := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [vExtVert_val, baseU_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact baseVNbr_ne_baseV _ h1
  · exact baseVNbr_ne_baseW (by omega) _ h1

private noncomputable def extVPath (n : ℕ) (hn : 2 ≤ n) : List (BCDCVertex n) :=
  leftNbrPath n (by omega) ++ List.ofFn (vExtVert hn)

private theorem length_extVPath (n : ℕ) (hn : 2 ≤ n) :
    (extVPath n hn).length = 2 * n - 2 := by
  simp only [extVPath, List.length_append, List.length_ofFn, length_leftNbrPath]
  omega

private theorem mem_extVPath_iff {n : ℕ} (hn : 2 ≤ n) {e : BCDCVertex n} :
    e ∈ extVPath n hn ↔
      (∃ i : Fin (n - 1), e = bcdcLeftVert (by omega) i) ∨
        (∃ i : Fin (n - 1), e = vExtVert hn i) := by
  simp only [extVPath, List.mem_append, mem_leftNbrPath_iff, List.mem_ofFn, eq_comm]

private theorem nodup_extVPath (n : ℕ) (hn : 2 ≤ n) : (extVPath n hn).Nodup := by
  refine List.Nodup.append (nodup_leftNbrPath n (by omega))
    (List.nodup_ofFn.2 (vExtVert_injective hn)) ?_
  intro x hx1 hx2
  rw [mem_leftNbrPath_iff] at hx1
  rw [List.mem_ofFn] at hx2
  rcases hx1 with ⟨j, hj⟩
  rcases hx2 with ⟨i, hi⟩
  exact vExtVert_ne_bcdcLeftVert hn i j (hi.trans hj)

private theorem adj_extVPath (n : ℕ) (hn : 2 ≤ n) :
    ∀ (i : ℕ) (hi : i + 1 < (extVPath n hn).length),
      (bcdcGraph n).Adj (extVPath n hn)[i] (extVPath n hn)[i + 1] := by
  refine listAdj_append (adj_leftNbrPath n (by omega)) ?_
    (by rw [length_leftNbrPath]; omega) (by rw [List.length_ofFn]; omega) ?_
  · intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    refine bcdcGraph_adj_iff.2 ⟨fun h ↦ ?_, baseVNbr n ⟨n - 2, by omega⟩, ?_, ?_⟩
    · have := congrArg Fin.val (vExtVert_injective hn h); dsimp at this; omega
    · rw [vExtVert_val]; exact Sym2.mem_mk_left _ _
    · rw [vExtVert_val]; exact Sym2.mem_mk_left _ _
  · simp only [leftNbrPath, List.length_ofFn, List.getElem_ofFn]
    refine bcdcGraph_adj_iff.2 ⟨(vExtVert_ne_bcdcLeftVert hn _ _).symm,
      baseVNbr n ⟨n - 2, by omega⟩, ?_, ?_⟩
    · rw [bcdcLeftVert_val]; exact Sym2.mem_mk_right _ _
    · rw [vExtVert_val]; exact Sym2.mem_mk_left _ _

private def wExtVert {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) : BCDCVertex n :=
  ⟨s(baseWNbr n (by omega) ⟨n - 2, by omega⟩,
      crossedCubeNbr n (baseWNbr n (by omega) ⟨n - 2, by omega⟩) (skipLastDim hn i)),
    (crossedCubeGraph n).mem_edgeSet.2
      (crossedCubeNbr_adj n (baseWNbr n (by omega) ⟨n - 2, by omega⟩) (skipLastDim hn i))⟩

private theorem wExtVert_val {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (wExtVert hn i : Sym2 (Fin n → Bool)) =
      s(baseWNbr n (by omega) ⟨n - 2, by omega⟩,
        crossedCubeNbr n (baseWNbr n (by omega) ⟨n - 2, by omega⟩) (skipLastDim hn i)) :=
  rfl

private theorem wExtVert_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (wExtVert hn) := by
  intro i j h
  have hval := congrArg Subtype.val h
  simp only [wExtVert_val, Sym2.eq_iff] at hval
  rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact skipLastDim_injective hn (crossedCubeNbr_dim_injective n _ h2)
  · exact ((crossedCubeNbr_adj n _ (skipLastDim hn j)).ne h1).elim

private theorem wExtVert_ne_bcdcRightVert {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    wExtVert hn i ≠ bcdcRightVert (by omega) j := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [wExtVert_val, bcdcRightVert_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact baseWNbr_ne_baseW (by omega) _ h1
  · have hinv : crossedCubeNbr n (baseWNbr n (by omega) ⟨n - 2, by omega⟩) ⟨n - 2, by omega⟩ =
        baseW n (by omega) := by
      rw [baseWNbr_def]
      exact crossedCubeNbr_involutive n (baseW n (by omega)) ⟨n - 2, by omega⟩
    have hdim := crossedCubeNbr_dim_injective n _ (h2.trans hinv.symm)
    exact skipLastDim_ne hn i (congrArg Fin.val hdim)

private theorem wExtVert_ne_baseU {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    wExtVert hn i ≠ baseU n (by omega) := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [wExtVert_val, baseU_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact baseWNbr_ne_baseV (by omega) _ h1
  · exact baseWNbr_ne_baseW (by omega) _ h1

private noncomputable def extWPath (n : ℕ) (hn : 2 ≤ n) : List (BCDCVertex n) :=
  rightNbrPath n (by omega) ++ List.ofFn (wExtVert hn)

private theorem length_extWPath (n : ℕ) (hn : 2 ≤ n) :
    (extWPath n hn).length = 2 * n - 2 := by
  simp only [extWPath, List.length_append, List.length_ofFn, length_rightNbrPath]
  omega

private theorem mem_extWPath_iff {n : ℕ} (hn : 2 ≤ n) {e : BCDCVertex n} :
    e ∈ extWPath n hn ↔
      (∃ i : Fin (n - 1), e = bcdcRightVert (by omega) i) ∨
        (∃ i : Fin (n - 1), e = wExtVert hn i) := by
  simp only [extWPath, List.mem_append, mem_rightNbrPath_iff, List.mem_ofFn, eq_comm]

private theorem nodup_extWPath (n : ℕ) (hn : 2 ≤ n) : (extWPath n hn).Nodup := by
  refine List.Nodup.append (nodup_rightNbrPath n (by omega))
    (List.nodup_ofFn.2 (wExtVert_injective hn)) ?_
  intro x hx1 hx2
  rw [mem_rightNbrPath_iff] at hx1
  rw [List.mem_ofFn] at hx2
  rcases hx1 with ⟨j, hj⟩
  rcases hx2 with ⟨i, hi⟩
  exact wExtVert_ne_bcdcRightVert hn i j (hi.trans hj)

private theorem adj_extWPath (n : ℕ) (hn : 2 ≤ n) :
    ∀ (i : ℕ) (hi : i + 1 < (extWPath n hn).length),
      (bcdcGraph n).Adj (extWPath n hn)[i] (extWPath n hn)[i + 1] := by
  refine listAdj_append (adj_rightNbrPath n (by omega)) ?_
    (by rw [length_rightNbrPath]; omega) (by rw [List.length_ofFn]; omega) ?_
  · intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    refine bcdcGraph_adj_iff.2 ⟨fun h ↦ ?_, baseWNbr n (by omega) ⟨n - 2, by omega⟩, ?_, ?_⟩
    · have := congrArg Fin.val (wExtVert_injective hn h); dsimp at this; omega
    · rw [wExtVert_val]; exact Sym2.mem_mk_left _ _
    · rw [wExtVert_val]; exact Sym2.mem_mk_left _ _
  · simp only [rightNbrPath, List.length_ofFn, List.getElem_ofFn]
    refine bcdcGraph_adj_iff.2 ⟨(wExtVert_ne_bcdcRightVert hn _ _).symm,
      baseWNbr n (by omega) ⟨n - 2, by omega⟩, ?_, ?_⟩
    · rw [bcdcRightVert_val]; exact Sym2.mem_mk_right _ _
    · rw [wExtVert_val]; exact Sym2.mem_mk_left _ _

private def w0ExtVert {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) : BCDCVertex n :=
  ⟨s(baseWNbr n (by omega) ⟨0, by omega⟩,
      crossedCubeNbr n (baseWNbr n (by omega) ⟨0, by omega⟩) ⟨i.1 + 1, by omega⟩),
    (crossedCubeGraph n).mem_edgeSet.2
      (crossedCubeNbr_adj n (baseWNbr n (by omega) ⟨0, by omega⟩) ⟨i.1 + 1, by omega⟩)⟩

private theorem w0ExtVert_val {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (w0ExtVert hn i : Sym2 (Fin n → Bool)) =
      s(baseWNbr n (by omega) ⟨0, by omega⟩,
        crossedCubeNbr n (baseWNbr n (by omega) ⟨0, by omega⟩) ⟨i.1 + 1, by omega⟩) :=
  rfl

private theorem w0ExtVert_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (w0ExtVert hn) := by
  intro i j h
  have hval := congrArg Subtype.val h
  simp only [w0ExtVert_val, Sym2.eq_iff] at hval
  rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
  · have hdim := congrArg Fin.val (crossedCubeNbr_dim_injective n _ h2)
    dsimp at hdim
    exact Fin.ext (by omega)
  · exact ((crossedCubeNbr_adj n _ ⟨j.1 + 1, by omega⟩).ne h1).elim

private theorem w0ExtVert_ne_bcdcLeftVert {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    w0ExtVert hn i ≠ bcdcLeftVert (by omega) j := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [w0ExtVert_val, bcdcLeftVert_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact baseWNbr_ne_baseV (by omega) _ h1
  · exact (baseVNbr_ne_baseWNbr (by omega) _ _).symm h1

private theorem w0ExtVert_ne_bcdcBridgeLast {n : ℕ} (hn : 4 ≤ n) (i : Fin (n - 1)) :
    w0ExtVert (by omega) i ≠ bcdcBridgeLast (by omega) := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [w0ExtVert_val, bcdcBridgeLast_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact (baseVNbr_ne_baseWNbr (by omega) _ _).symm h1
  · have h0 := congrArg Fin.val (baseWNbr_injective (by omega) h1)
    dsimp at h0
    omega

private theorem w0ExtVert_ne_bcdcRightVert {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    w0ExtVert hn i ≠ bcdcRightVert (by omega) j := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [w0ExtVert_val, bcdcRightVert_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact baseWNbr_ne_baseW (by omega) _ h1
  · have hinv : crossedCubeNbr n (baseWNbr n (by omega) ⟨0, by omega⟩) ⟨0, by omega⟩ =
        baseW n (by omega) := by
      rw [baseWNbr_def]
      exact crossedCubeNbr_involutive n (baseW n (by omega)) ⟨0, by omega⟩
    have hdim := congrArg Fin.val (crossedCubeNbr_dim_injective n _ (h2.trans hinv.symm))
    dsimp at hdim
    omega

private theorem w0ExtVert_ne_baseU {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    w0ExtVert hn i ≠ baseU n (by omega) := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [w0ExtVert_val, baseU_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact baseWNbr_ne_baseV (by omega) _ h1
  · exact baseWNbr_ne_baseW (by omega) _ h1

private noncomputable def extBridgePath (n : ℕ) (hn : 4 ≤ n) : List (BCDCVertex n) :=
  bridgePath n (by omega) ++ List.ofFn (w0ExtVert (by omega))

private theorem length_extBridgePath (n : ℕ) (hn : 4 ≤ n) :
    (extBridgePath n hn).length = 3 * n - 2 := by
  simp only [extBridgePath, List.length_append, List.length_ofFn, length_bridgePath]
  omega

private theorem mem_extBridgePath_iff {n : ℕ} (hn : 4 ≤ n) {e : BCDCVertex n} :
    e ∈ extBridgePath n hn ↔
      e ∈ bridgePath n (by omega) ∨ ∃ i : Fin (n - 1), e = w0ExtVert (by omega) i := by
  simp only [extBridgePath, List.mem_append, List.mem_ofFn, eq_comm]

private theorem getElem_extBridgePath_left {n : ℕ} (hn : 4 ≤ n) {idx : ℕ}
    (hidx : idx < (bridgePath n (by omega)).length) :
    (extBridgePath n hn)[idx]'(by
      rw [length_extBridgePath]; rw [length_bridgePath] at hidx; omega) =
      (bridgePath n (by omega))[idx] :=
  List.getElem_append_left hidx

private theorem nodup_extBridgePath (n : ℕ) (hn : 4 ≤ n) :
    (extBridgePath n hn).Nodup := by
  refine List.Nodup.append (nodup_bridgePath n (by omega))
    (List.nodup_ofFn.2 (w0ExtVert_injective (by omega))) ?_
  intro x hx1 hx2
  rw [mem_bridgePath_iff] at hx1
  rw [List.mem_ofFn] at hx2
  rcases hx2 with ⟨i, hi⟩
  rcases hx1 with rfl | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact w0ExtVert_ne_bcdcBridgeLast hn i hi
  · exact w0ExtVert_ne_bcdcLeftVert (by omega) i j (hi.trans hj)
  · exact w0ExtVert_ne_bcdcRightVert (by omega) i j (hi.trans hj)

private theorem adj_extBridgePath (n : ℕ) (hn : 4 ≤ n) :
    ∀ (i : ℕ) (hi : i + 1 < (extBridgePath n hn).length),
      (bcdcGraph n).Adj (extBridgePath n hn)[i] (extBridgePath n hn)[i + 1] := by
  refine listAdj_append (adj_bridgePath n (by omega)) ?_
    (by rw [length_bridgePath]; omega) (by rw [List.length_ofFn]; omega) ?_
  · intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    refine bcdcGraph_adj_iff.2 ⟨fun h ↦ ?_, baseWNbr n (by omega) ⟨0, by omega⟩, ?_, ?_⟩
    · have := congrArg Fin.val (w0ExtVert_injective (by omega) h); dsimp at this; omega
    · rw [w0ExtVert_val]; exact Sym2.mem_mk_left _ _
    · rw [w0ExtVert_val]; exact Sym2.mem_mk_left _ _
  · have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    let L₁ := leftNbrPath n hn1 ++ [bcdcBridgeLast hn2]
    let L₂ := (rightNbrPath n hn1).reverse
    have hB : bridgePath n hn2 = L₁ ++ L₂ := rfl
    have hL1 : L₁.length = n := by
      dsimp [L₁]; rw [List.length_append, List.length_singleton, length_leftNbrPath]; omega
    have hlen_l : L₁.length ≤ (bridgePath n hn2).length - 1 := by
      rw [hL1, length_bridgePath]; omega
    have h1 : (L₁ ++ L₂)[(bridgePath n hn2).length - 1]'(by
          rw [← hB, length_bridgePath]; omega) =
        L₂[(bridgePath n hn2).length - 1 - L₁.length]'(by
          dsimp [L₂]; rw [List.length_reverse, length_rightNbrPath, length_bridgePath, hL1]
          omega) :=
      List.getElem_append_right hlen_l
    have hsub : (bridgePath n hn2).length - 1 - L₁.length = (rightNbrPath n hn1).length - 1 := by
      rw [length_bridgePath, length_rightNbrPath, hL1]; omega
    have h2 : L₂[(rightNbrPath n hn1).length - 1]'(by
          dsimp [L₂]; rw [List.length_reverse, length_rightNbrPath]; omega) =
        (rightNbrPath n hn1)[0]'(by rw [length_rightNbrPath]; omega) := by
      dsimp [L₂]
      rw [List.getElem_reverse]
      congr 1
      rw [length_rightNbrPath]
      omega
    have hidx : (bridgePath n hn2)[(bridgePath n hn2).length - 1]'(by
          rw [length_bridgePath]; omega) =
        bcdcRightVert hn1 ⟨0, by omega⟩ := by
      calc (bridgePath n hn2)[(bridgePath n hn2).length - 1]'(by
            rw [length_bridgePath]; omega)
          = (L₁ ++ L₂)[(bridgePath n hn2).length - 1]'(by
              rw [← hB, length_bridgePath]; omega) := rfl
        _ = L₂[(rightNbrPath n hn1).length - 1]'(by
              dsimp [L₂]; rw [List.length_reverse, length_rightNbrPath]; omega) := by
            simpa [hsub] using h1
        _ = (rightNbrPath n hn1)[0]'(by rw [length_rightNbrPath]; omega) := h2
        _ = bcdcRightVert hn1 ⟨0, by omega⟩ := by simp [rightNbrPath]
    rw [hidx, List.getElem_ofFn]
    refine bcdcGraph_adj_iff.2 ⟨(w0ExtVert_ne_bcdcRightVert (by omega) _ _).symm,
      baseWNbr n (by omega) ⟨0, by omega⟩, ?_, ?_⟩
    · rw [bcdcRightVert_val]; exact Sym2.mem_mk_right _ _
    · rw [w0ExtVert_val]; exact Sym2.mem_mk_left _ _

private theorem boolWeight_le_two_bridgePath {n : ℕ} (hn : 2 ≤ n) {e : BCDCVertex n}
    (he : e ∈ bridgePath n hn) :
    e ≠ baseU n (by omega) ∧ ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
  rw [mem_bridgePath_iff] at he
  rcases he with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨bcdcBridgeLast_ne_baseU hn, baseVNbr n ⟨n - 2, by omega⟩, ?_, ?_⟩
    · rw [bcdcBridgeLast_val]; exact Sym2.mem_mk_left _ _
    · simp
  · refine ⟨bcdcLeftVert_ne_baseU (by omega) i, baseV n, ?_, ?_⟩
    · rw [bcdcLeftVert_val]; exact Sym2.mem_mk_left _ _
    · simp
  · refine ⟨bcdcRightVert_ne_baseU (by omega) i, baseW n (by omega), ?_, ?_⟩
    · rw [bcdcRightVert_val]; exact Sym2.mem_mk_left _ _
    · simp

/-- Upper bound on the $P_k$-structure connectivity of $B_n$ for `4 ≤ n` and
`4 ≤ k ≤ 2 * n - 1`. -/
theorem structureConnectivity_bcdcGraph_path_le {n k : ℕ}
    (hn : 4 ≤ n) (hk1 : 4 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    (bcdcGraph n).structureConnectivity (pathGraph k) ≤
      (if 4 ≤ k ∧ k ≤ n - 1 ∧ k ∣ (n - 1)
        then (((2 * n - 2) / k : ℕ) : ℕ∞)
        else (((2 * n - 1 + k - 1) / k : ℕ) : ℕ∞)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  split_ifs with hcond
  · rcases hcond with ⟨_, hk_le, q, hq⟩
    have hq_eq : (2 * n - 2) / k = 2 * q := by
      have h2 : 2 * n - 2 = k * (2 * q) := by
        calc 2 * n - 2 = 2 * (n - 1) := by omega
          _ = 2 * (k * q) := by rw [hq]
          _ = k * (2 * q) := by rw [mul_left_comm]
      rw [h2, Nat.mul_div_right _ (by omega)]
    let leftBlk (j : Fin q) : List (BCDCVertex n) :=
      ((leftNbrPath n hn1).drop (j.1 * k)).take k
    let rightBlk (j : Fin q) : List (BCDCVertex n) :=
      ((rightNbrPath n hn1).drop (j.1 * k)).take k
    have hL_len : ∀ j : Fin q, (leftBlk j).length = k := fun j ↦ by
      refine length_drop_take ?_
      rw [length_leftNbrPath, hq]
      have : (j.1 + 1) * k ≤ q * k := Nat.mul_le_mul_right k j.2
      linarith
    have hR_len : ∀ j : Fin q, (rightBlk j).length = k := fun j ↦ by
      refine length_drop_take ?_
      rw [length_rightNbrPath, hq]
      have : (j.1 + 1) * k ≤ q * k := Nat.mul_le_mul_right k j.2
      linarith
    have hL_adj : ∀ j : Fin q, ∀ (i : ℕ) (hi : i + 1 < (leftBlk j).length),
        (bcdcGraph n).Adj (leftBlk j)[i] (leftBlk j)[i + 1] := fun j ↦
      listAdj_drop_take (adj_leftNbrPath n hn1) (j.1 * k) k (by
        rw [length_leftNbrPath, hq]
        have : (j.1 + 1) * k ≤ q * k := Nat.mul_le_mul_right k j.2
        linarith)
    have hR_adj : ∀ j : Fin q, ∀ (i : ℕ) (hi : i + 1 < (rightBlk j).length),
        (bcdcGraph n).Adj (rightBlk j)[i] (rightBlk j)[i + 1] := fun j ↦
      listAdj_drop_take (adj_rightNbrPath n hn1) (j.1 * k) k (by
        rw [length_rightNbrPath, hq]
        have : (j.1 + 1) * k ≤ q * k := Nat.mul_le_mul_right k j.2
        linarith)
    let TL (j : Fin q) : (bcdcGraph n).Subgraph :=
      listPathSubgraph (bcdcGraph n) (leftBlk j) (hL_adj j)
    let TR (j : Fin q) : (bcdcGraph n).Subgraph :=
      listPathSubgraph (bcdcGraph n) (rightBlk j) (hR_adj j)
    let F : Set (bcdcGraph n).Subgraph := Set.range TL ∪ Set.range TR
    have hF_card : F.encard ≤ (((2 * n - 2) / k : ℕ) : ℕ∞) := by
      rw [hq_eq]
      have hrange : ∀ f : Fin q → (bcdcGraph n).Subgraph, (Set.range f).encard ≤ (q : ℕ∞) :=
        fun f ↦ by
          calc (Set.range f).encard ≤ (Set.univ : Set (Fin q)).encard := by
                rw [← Set.image_univ]; exact Set.encard_image_le _ _
            _ = (q : ℕ∞) := by simp
      calc F.encard ≤ (Set.range TL).encard + (Set.range TR).encard := Set.encard_union_le _ _
        _ ≤ (q : ℕ∞) + (q : ℕ∞) := add_le_add (hrange TL) (hrange TR)
        _ = ((2 * q : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
    have hF_mem : ∀ e ∈ subgraphSetVerts F,
        e ≠ baseU n hn1 ∧ ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
      intro e he
      obtain ⟨T, hTF, heT⟩ := mem_subgraphSetVerts.1 he
      rcases hTF with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have heL : e ∈ leftNbrPath n hn1 :=
          List.mem_of_mem_drop (List.mem_of_mem_take (mem_listPathSubgraph_verts.1 heT))
        obtain ⟨i, rfl⟩ := (mem_leftNbrPath_iff hn1).1 heL
        exact ⟨bcdcLeftVert_ne_baseU hn1 i, baseV n,
          by rw [bcdcLeftVert_val]; exact Sym2.mem_mk_left _ _, by simp⟩
      · have heR : e ∈ rightNbrPath n hn1 :=
          List.mem_of_mem_drop (List.mem_of_mem_take (mem_listPathSubgraph_verts.1 heT))
        obtain ⟨i, rfl⟩ := (mem_rightNbrPath_iff hn1).1 heR
        exact ⟨bcdcRightVert_ne_baseU hn1 i, baseW n hn1,
          by rw [bcdcRightVert_val]; exact Sym2.mem_mk_left _ _, by simp⟩
    have hF_noU : baseU n hn1 ∉ subgraphSetVerts F := fun h ↦ (hF_mem _ h).1 rfl
    have hF_wt : ∀ e ∈ subgraphSetVerts F,
        ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := fun e he ↦ (hF_mem e he).2
    have hF_cov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
      intro e he
      rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hiq : i.1 < q * k := by rw [mul_comm, ← hq]; exact i.2
        have hij : i.1 / k < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have heq : (leftNbrPath n hn1)[i.1]'(by rw [length_leftNbrPath]; exact i.2) =
            bcdcLeftVert hn1 i := by
          simp [leftNbrPath]
        refine mem_subgraphSetVerts.2 ⟨TL ⟨i.1 / k, hij⟩, Or.inl ⟨⟨i.1 / k, hij⟩, rfl⟩, ?_⟩
        rw [mem_listPathSubgraph_verts, ← heq]
        exact mem_drop_take_of_lt (by omega) (by rw [length_leftNbrPath, hq, mul_comm]) hiq
      · have hiq : i.1 < q * k := by rw [mul_comm, ← hq]; exact i.2
        have hij : i.1 / k < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have heq : (rightNbrPath n hn1)[i.1]'(by rw [length_rightNbrPath]; exact i.2) =
            bcdcRightVert hn1 i := by
          simp [rightNbrPath]
        refine mem_subgraphSetVerts.2 ⟨TR ⟨i.1 / k, hij⟩, Or.inr ⟨⟨i.1 / k, hij⟩, rfl⟩, ?_⟩
        rw [mem_listPathSubgraph_verts, ← heq]
        exact mem_drop_take_of_lt (by omega) (by rw [length_rightNbrPath, hq, mul_comm]) hiq
    have htop := topEdge_notMem_of_weight_le_two hn hF_wt
    have hcut : (bcdcGraph n).IsStructureCut (pathGraph k) F := by
      refine (isStructureCut_iff _ _ _).2
        ⟨isSubgraphCut_of_neighborSet_subset_of_compl hF_noU hF_cov htop.1 htop.2, ?_⟩
      rintro T (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨listPathSubgraph_iso (nodup_drop_take (nodup_leftNbrPath n hn1) _ _)
          (hL_adj j) (hL_len j)⟩
      · exact ⟨listPathSubgraph_iso (nodup_drop_take (nodup_rightNbrPath n hn1) _ _)
          (hR_adj j) (hR_len j)⟩
    exact (structureConnectivity_le_encard hcut).trans hF_card
  · by_cases hk_top : k = 2 * n - 1
    · subst hk_top
      have hdiv_one : (2 * n - 1 + (2 * n - 1) - 1) / (2 * n - 1) = 1 := by
        have hlt : 2 * n - 1 + (2 * n - 1) - 1 < 2 * (2 * n - 1) := by omega
        have hle : 1 * (2 * n - 1) ≤ 2 * n - 1 + (2 * n - 1) - 1 := by omega
        exact Nat.le_antisymm
          (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)))
          ((Nat.le_div_iff_mul_le (by omega)).2 hle)
      let T := listPathSubgraph (bcdcGraph n) (bridgePath n hn2) (adj_bridgePath n hn2)
      let F : Set (bcdcGraph n).Subgraph := {T}
      have hF_noU : baseU n hn1 ∉ subgraphSetVerts F := by
        intro h
        rw [subgraphSetVerts_singleton, mem_listPathSubgraph_verts] at h
        exact (boolWeight_le_two_bridgePath hn2 h).1 rfl
      have hF_wt : ∀ e ∈ subgraphSetVerts F,
          ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
        intro e he
        rw [subgraphSetVerts_singleton, mem_listPathSubgraph_verts] at he
        exact (boolWeight_le_two_bridgePath hn2 he).2
      have hF_cov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
        intro e he
        rw [subgraphSetVerts_singleton, mem_listPathSubgraph_verts, mem_bridgePath_iff]
        rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨i, rfl⟩)
      have htop := topEdge_notMem_of_weight_le_two hn hF_wt
      have hcut : (bcdcGraph n).IsStructureCut (pathGraph (2 * n - 1)) F := by
        refine (isStructureCut_iff _ _ _).2
          ⟨isSubgraphCut_of_neighborSet_subset_of_compl hF_noU hF_cov htop.1 htop.2, ?_⟩
        rintro S hS
        rw [Set.mem_singleton_iff] at hS
        subst hS
        exact ⟨listPathSubgraph_iso (nodup_bridgePath n hn2) (adj_bridgePath n hn2)
          (length_bridgePath n hn2)⟩
      have hcard : F.encard ≤ (((2 * n - 1 + (2 * n - 1) - 1) / (2 * n - 1) : ℕ) : ℕ∞) := by
        rw [hdiv_one]; simp [F]
      exact (structureConnectivity_le_encard hcut).trans hcard
    · by_cases hk_mid : n ≤ k
      · have hk_le : k ≤ 2 * n - 2 := by omega
        have hdiv_two : (2 * n - 1 + k - 1) / k = 2 := by
          have hlo : 2 * k ≤ 2 * n - 1 + k - 1 := by omega
          have hhi : 2 * n - 1 + k - 1 < 3 * k := by omega
          exact Nat.le_antisymm
            (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)))
            ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith))
        let L1 := ((extVPath n hn2).drop 0).take k
        let L2 := ((extWPath n hn2).drop 0).take k
        have hL1_len : L1.length = k := length_drop_take (by rw [length_extVPath]; omega)
        have hL2_len : L2.length = k := length_drop_take (by rw [length_extWPath]; omega)
        have hL1_adj : ∀ (i : ℕ) (hi : i + 1 < L1.length),
            (bcdcGraph n).Adj L1[i] L1[i + 1] :=
          listAdj_drop_take (adj_extVPath n hn2) 0 k (by rw [length_extVPath]; omega)
        have hL2_adj : ∀ (i : ℕ) (hi : i + 1 < L2.length),
            (bcdcGraph n).Adj L2[i] L2[i + 1] :=
          listAdj_drop_take (adj_extWPath n hn2) 0 k (by rw [length_extWPath]; omega)
        let T1 := listPathSubgraph (bcdcGraph n) L1 hL1_adj
        let T2 := listPathSubgraph (bcdcGraph n) L2 hL2_adj
        let F : Set (bcdcGraph n).Subgraph := {T1, T2}
        have hF_mem : ∀ e ∈ subgraphSetVerts F,
            e ≠ baseU n hn1 ∧ ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
          intro e he
          simp only [F, subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union] at he
          rcases he with he1 | he2
          · have heV := List.mem_of_mem_drop (List.mem_of_mem_take he1)
            rw [mem_extVPath_iff] at heV
            rcases heV with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · exact ⟨bcdcLeftVert_ne_baseU hn1 i, baseV n,
                by rw [bcdcLeftVert_val]; exact Sym2.mem_mk_left _ _, by simp⟩
            · exact ⟨vExtVert_ne_baseU hn2 i, baseVNbr n ⟨n - 2, by omega⟩,
                by rw [vExtVert_val]; exact Sym2.mem_mk_left _ _, by simp⟩
          · have heW := List.mem_of_mem_drop (List.mem_of_mem_take he2)
            rw [mem_extWPath_iff] at heW
            rcases heW with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · exact ⟨bcdcRightVert_ne_baseU hn1 i, baseW n hn1,
                by rw [bcdcRightVert_val]; exact Sym2.mem_mk_left _ _, by simp⟩
            · exact ⟨wExtVert_ne_baseU hn2 i, baseWNbr n hn1 ⟨n - 2, by omega⟩,
                by rw [wExtVert_val]; exact Sym2.mem_mk_left _ _, by simp⟩
        have hF_noU : baseU n hn1 ∉ subgraphSetVerts F := fun h ↦ (hF_mem _ h).1 rfl
        have hF_wt : ∀ e ∈ subgraphSetVerts F,
            ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := fun e he ↦ (hF_mem e he).2
        have hF_cov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
          intro e he
          simp only [F, subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
          rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · left
            have hi : i.1 < L1.length := by rw [hL1_len]; omega
            have heq : L1[i.1] = bcdcLeftVert hn1 i := by
              simp only [L1, List.drop_zero, List.getElem_take, extVPath]
              rw [List.getElem_append_left (by rw [length_leftNbrPath]; exact i.2)]
              simp [leftNbrPath]
            rw [← heq]
            exact List.getElem_mem hi
          · right
            have hi : i.1 < L2.length := by rw [hL2_len]; omega
            have heq : L2[i.1] = bcdcRightVert hn1 i := by
              simp only [L2, List.drop_zero, List.getElem_take, extWPath]
              rw [List.getElem_append_left (by rw [length_rightNbrPath]; exact i.2)]
              simp [rightNbrPath]
            rw [← heq]
            exact List.getElem_mem hi
        have htop := topEdge_notMem_of_weight_le_two hn hF_wt
        have hcut : (bcdcGraph n).IsStructureCut (pathGraph k) F := by
          refine (isStructureCut_iff _ _ _).2
            ⟨isSubgraphCut_of_neighborSet_subset_of_compl hF_noU hF_cov htop.1 htop.2, ?_⟩
          rintro T (rfl | rfl)
          · exact ⟨listPathSubgraph_iso (nodup_drop_take (nodup_extVPath n hn2) 0 k)
              hL1_adj hL1_len⟩
          · exact ⟨listPathSubgraph_iso (nodup_drop_take (nodup_extWPath n hn2) 0 k)
              hL2_adj hL2_len⟩
        have hcard : F.encard ≤ (((2 * n - 1 + k - 1) / k : ℕ) : ℕ∞) := by
          rw [hdiv_two]
          calc F.encard ≤ ({T2} : Set (bcdcGraph n).Subgraph).encard + 1 :=
                Set.encard_insert_le _ _
            _ = 2 := by simp [one_add_one_eq_two]
        exact (structureConnectivity_le_encard hcut).trans hcard
      · have hk_le : k ≤ n - 1 := by omega
        let q : ℕ := (2 * n - 1 + k - 1) / k
        have hqk_ge : 2 * n - 1 ≤ q * k := by
          have h1 : 2 * n - 1 + k - 1 < (q + 1) * k := by
            have := Nat.lt_mul_div_succ (2 * n - 1 + k - 1) (by omega : 0 < k)
            simpa [q, mul_comm] using this
          have hmul : (q + 1) * k = q * k + k := Nat.succ_mul q k
          omega
        have hqk_le : q * k ≤ 3 * n - 2 := by
          have h1 : q * k ≤ 2 * n - 1 + k - 1 := by
            rw [mul_comm]
            exact Nat.mul_div_le (2 * n - 1 + k - 1) k
          omega
        let blk (j : Fin q) : List (BCDCVertex n) :=
          ((extBridgePath n hn).drop (j.1 * k)).take k
        have hblk_len : ∀ j : Fin q, (blk j).length = k := fun j ↦ by
          refine length_drop_take ?_
          rw [length_extBridgePath]
          have : (j.1 + 1) * k ≤ q * k := Nat.mul_le_mul_right k j.2
          linarith
        have hblk_adj : ∀ j : Fin q, ∀ (i : ℕ) (hi : i + 1 < (blk j).length),
            (bcdcGraph n).Adj (blk j)[i] (blk j)[i + 1] := fun j ↦
          listAdj_drop_take (adj_extBridgePath n hn) (j.1 * k) k (by
            rw [length_extBridgePath]
            have : (j.1 + 1) * k ≤ q * k := Nat.mul_le_mul_right k j.2
            linarith)
        let TB (j : Fin q) : (bcdcGraph n).Subgraph :=
          listPathSubgraph (bcdcGraph n) (blk j) (hblk_adj j)
        let F : Set (bcdcGraph n).Subgraph := Set.range TB
        have hF_card : F.encard ≤ (q : ℕ∞) := by
          calc F.encard ≤ (Set.univ : Set (Fin q)).encard := by
                dsimp only [F]; rw [← Set.image_univ]; exact Set.encard_image_le _ _
            _ = (q : ℕ∞) := by simp
        have hF_mem : ∀ e ∈ subgraphSetVerts F,
            e ≠ baseU n hn1 ∧ ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
          intro e he
          obtain ⟨T, ⟨j, rfl⟩, heT⟩ := mem_subgraphSetVerts.1 he
          have heE : e ∈ extBridgePath n hn :=
            List.mem_of_mem_drop (List.mem_of_mem_take (mem_listPathSubgraph_verts.1 heT))
          rw [mem_extBridgePath_iff] at heE
          rcases heE with heB | ⟨i, rfl⟩
          · exact boolWeight_le_two_bridgePath hn2 heB
          · refine ⟨w0ExtVert_ne_baseU hn2 i, baseWNbr n hn1 ⟨0, by omega⟩, ?_, ?_⟩
            · rw [w0ExtVert_val]; exact Sym2.mem_mk_left _ _
            · simp
        have hF_noU : baseU n hn1 ∉ subgraphSetVerts F := fun h ↦ (hF_mem _ h).1 rfl
        have hF_wt : ∀ e ∈ subgraphSetVerts F,
            ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := fun e he ↦ (hF_mem e he).2
        have hF_cov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
          intro e he
          have heB : e ∈ bridgePath n hn2 := by
            rw [mem_bridgePath_iff]
            rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · exact Or.inr (Or.inl ⟨i, rfl⟩)
            · exact Or.inr (Or.inr ⟨i, rfl⟩)
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 heB
          have hidx_qk : idx < q * k := by rw [length_bridgePath] at hidx_lt; omega
          have hij : idx / k < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hlen_ext : q * k ≤ (extBridgePath n hn).length := by
            rw [length_extBridgePath]; exact hqk_le
          have hmem := mem_drop_take_of_lt (by omega) hlen_ext hidx_qk
          have hget := (getElem_extBridgePath_left hn hidx_lt).trans hidx_eq
          rw [hget] at hmem
          exact mem_subgraphSetVerts.2 ⟨TB ⟨idx / k, hij⟩, ⟨⟨idx / k, hij⟩, rfl⟩, hmem⟩
        have htop := topEdge_notMem_of_weight_le_two hn hF_wt
        have hcut : (bcdcGraph n).IsStructureCut (pathGraph k) F := by
          refine (isStructureCut_iff _ _ _).2
            ⟨isSubgraphCut_of_neighborSet_subset_of_compl hF_noU hF_cov htop.1 htop.2, ?_⟩
          rintro T ⟨j, rfl⟩
          exact ⟨listPathSubgraph_iso (nodup_drop_take (nodup_extBridgePath n hn) _ _)
            (hblk_adj j) (hblk_len j)⟩
        exact (structureConnectivity_le_encard hcut).trans hF_card

/-! ### 4. Theorems 4.11 and 4.12 -/

/-- Exact $P_k$-structure connectivity of $B_n$ for `4 ≤ n` and `4 ≤ k ≤ 2 * n - 1`. -/
theorem structureConnectivity_bcdcGraph_path_eq {n k : ℕ}
    (hn : 4 ≤ n) (hk1 : 4 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    (bcdcGraph n).structureConnectivity (pathGraph k) =
      if 4 ≤ k ∧ k ≤ n - 1 ∧ k ∣ (n - 1)
        then (((2 * n - 2) / k : ℕ) : ℕ∞)
        else (((2 * n - 1 + k - 1) / k : ℕ) : ℕ∞) :=
  le_antisymm (structureConnectivity_bcdcGraph_path_le hn hk1 hk2)
    ((substructureConnectivity_bcdcGraph_path_ge hn hk1 hk2).trans
      (substructureConnectivity_le_structureConnectivity (connected_pathGraph.2 (by omega))))

/-- Exact $P_k$-substructure connectivity of $B_n$ for `4 ≤ n` and `4 ≤ k ≤ 2 * n - 1`. -/
theorem substructureConnectivity_bcdcGraph_path_eq {n k : ℕ}
    (hn : 4 ≤ n) (hk1 : 4 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    (bcdcGraph n).substructureConnectivity (pathGraph k) =
      if 4 ≤ k ∧ k ≤ n - 1 ∧ k ∣ (n - 1)
        then (((2 * n - 2) / k : ℕ) : ℕ∞)
        else (((2 * n - 1 + k - 1) / k : ℕ) : ℕ∞) :=
  le_antisymm
    ((substructureConnectivity_le_structureConnectivity (connected_pathGraph.2 (by omega))).trans
      (structureConnectivity_bcdcGraph_path_le hn hk1 hk2))
    (substructureConnectivity_bcdcGraph_path_ge hn hk1 hk2)

/-- Exact $C_k$-substructure connectivity of $B_n$ for `4 ≤ n` and `4 ≤ k ≤ 2 * n - 1`. -/
theorem substructureConnectivity_bcdcGraph_cycle_eq {n k : ℕ}
    (hn : 4 ≤ n) (hk1 : 4 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    (bcdcGraph n).substructureConnectivity (cycleGraph k) =
      if 4 ≤ k ∧ k ≤ n - 1 ∧ k ∣ (n - 1)
        then (((2 * n - 2) / k : ℕ) : ℕ∞)
        else (((2 * n - 1 + k - 1) / k : ℕ) : ℕ∞) :=
  le_antisymm
    ((substructureConnectivity_anti_right pathGraph_isContained_cycleGraph).trans
      (substructureConnectivity_bcdcGraph_path_eq hn hk1 hk2).le)
    (lower_substructureConnectivity_bcdcGraph_of_encard_le hn hk1
      fun _ _ hsub ↦ encard_verts_le_of_isContained_cycleGraph hsub)

end Papers.arxiv_2212_13003

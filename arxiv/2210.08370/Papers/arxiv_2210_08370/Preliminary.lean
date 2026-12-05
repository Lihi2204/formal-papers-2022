module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.Basic

/-!
# Preliminary Lemmas for $(n,k,t)$-Graphs

Section 3 preliminary structural lemmas and attainability results for Baumann and Briggs,
*A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`, `main.tex`).

## Main declarations

- **Independence number upper bound (`\label{maxalpha}`, repaired)**:
  `IsNKTGraph.card_indepSet_le_of_two_le`,
  `IsNKTGraph.indepNum_lt_of_two_le`,
  `IsNKTGraph.indepNum_le_of_two_le`.
- **Removing an independent set (`\label{minusset}`)**:
  `IsNKTGraph.induce_compl_indepSet`,
  `IsNKTGraph.induce_compl_indepSet_params`.
- **Attainability of independence numbers**:
  `isNKTRGraph_bot_sum_top`, `exists_isNKTGraph_of_le`.
- **Failure of the $(n, k - 1, t)$-property for suboptimal independence number
  (`\label{notkminus1}`)**:
  `not_isNKTGraph_pred_of_isMinNKTLeIndepGraph`,
  `not_isNKTGraph_pred_of_isMinNKTLeIndepGraph_of_two_le`.
- **Edge partition across an independent set**:
  `card_edgeFinset_eq_induce_compl_add_sum`, `one_le_card_neighbors_in_maxIndep`.

## Source correspondence

Corresponds to `main.tex` Section 3 (lines 288--386, 439--458):
- `IsNKTGraph.induce_compl_indepSet` and
  `IsNKTGraph.induce_compl_indepSet_params` ↔ `\label{minusset}`.
- `IsNKTGraph.card_indepSet_le_of_two_le`,
  `IsNKTGraph.indepNum_lt_of_two_le`, and
  `IsNKTGraph.indepNum_le_of_two_le` ↔ Lemma 3.3 (repaired with `2 ≤ t`; `main.tex` lines
  326--338).
- `isNKTRGraph_bot_sum_top` and `exists_isNKTGraph_of_le` ↔
  Section 3 attainability remark (lines 341--342).
- `not_isNKTGraph_pred_of_isMinNKTLeIndepGraph` ↔ `\label{notkminus1}`, together with
  the `2 ≤ t` generalization `not_isNKTGraph_pred_of_isMinNKTLeIndepGraph_of_two_le`.
- `card_edgeFinset_eq_induce_compl_add_sum` and `one_le_card_neighbors_in_maxIndep` ↔
  edge-counting decomposition across a maximum independent set $S$ (lines 439--458).
-/

public section

open Finset

namespace Papers.arxiv_2210_08370

open SimpleGraph

section IndepBound

variable {V : Type*}

/-- In an `(n, k, t)`-graph with `2 ≤ t ≤ k ≤ n`, every independent set has cardinality at most
`k - t + 1`. -/
theorem IsNKTGraph.card_indepSet_le_of_two_le [Fintype V] {G : SimpleGraph V} {n k t : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (hG : IsNKTGraph G n k t)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : #S ≤ k - t + 1 := by
  classical
  by_contra! hgt
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq (by lia : k - t + 2 ≤ #S)
  have hS' : G.IsIndepSet (S' : Set V) := hS.mono (Finset.coe_subset.mpr hS'S)
  have hcompl : t - 2 ≤ #S'ᶜ := by
    rw [Finset.card_compl, hG.card_eq, hS'card]
    lia
  obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint S' X' := Finset.disjoint_left.mpr fun x hxS hxX ↦
    (Finset.mem_compl.mp (hX'sub hxX)) hxS
  have hXcard : #(S' ∪ X') = k := by
    rw [Finset.card_union_of_disjoint hdisj, hS'card, hX'card]
    lia
  obtain ⟨c, hcsub, hc⟩ := (isNKTGraph_iff.mp hG).2 (S' ∪ X') hXcard
  have hcsdiff : c \ S' ⊆ X' := fun x hx ↦ by
    obtain ⟨hxc, hxn⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hcsub hxc)).resolve_left hxn
  have hle_diff : #(c \ S') ≤ t - 2 := (Finset.card_le_card hcsdiff).trans_eq hX'card
  have hsum : #(c ∩ S') + #(c \ S') = t := by
    rw [Finset.card_inter_add_card_sdiff, hc.card_eq]
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by lia : 1 < #(c ∩ S'))
  exact hS' (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 huv
    (hc.isClique (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv)

/-- In an `(n, k, t)`-graph with `2 ≤ t ≤ k ≤ n`, the independence number is strictly less than
`k - t + 2`. -/
theorem IsNKTGraph.indepNum_lt_of_two_le [Fintype V] {G : SimpleGraph V} {n k t : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (hG : IsNKTGraph G n k t) :
    G.indepNum < k - t + 2 := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hle := hG.card_indepSet_le_of_two_le ht htk hkn hS.isIndepSet
  rw [hS.card_eq] at hle
  lia

/-- In an `(n, k, t)`-graph with `2 ≤ t ≤ k ≤ n`, the independence number is at most
`k - t + 1`. -/
theorem IsNKTGraph.indepNum_le_of_two_le [Fintype V] {G : SimpleGraph V} {n k t : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (hG : IsNKTGraph G n k t) :
    G.indepNum ≤ k - t + 1 :=
  Nat.lt_succ_iff.mp (hG.indepNum_lt_of_two_le ht htk hkn)

end IndepBound

section MinusSet

variable {V : Type*}

/-- Removing an independent set `S` from an `(n, k, t)`-graph yields an
`(n - #S, k - #S, t - 1)`-graph. -/
theorem IsNKTGraph.induce_compl_indepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n k t : ℕ} (hG : IsNKTGraph G n k t) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    IsNKTGraph (G.induce (S : Set V)ᶜ) (n - #S) (k - #S) (t - 1) := by
  have hcard : Fintype.card ↑(S : Set V)ᶜ = n - #S := by
    rw [Fintype.card_subtype]
    have hflt : Finset.univ.filter (fun x : V ↦ x ∈ (S : Set V)ᶜ) = Sᶜ := by ext x; simp
    rw [hflt, Finset.card_compl, hG.card_eq]
  rcases le_or_gt t 1 with ht1 | ht2
  · have ht0 : t - 1 = 0 := by lia
    rw [ht0]
    exact isNKTGraph_zero_right.mpr hcard
  · by_cases hkn : k ≤ n
    · by_cases htk : t ≤ k
      · have hSk : #S ≤ k := (hG.card_indepSet_le_of_two_le ht2 htk hkn hS).trans (by lia)
        refine isNKTGraph_iff.mpr ⟨hcard, fun X hX ↦ ?_⟩
        let X' : Finset V := X.map (.subtype _)
        have hX'card : #X' = k - #S := by simp [X', hX]
        have hdisj : Disjoint S X' := Finset.disjoint_left.mpr fun x hxS hxX ↦ by
          rcases Finset.mem_map.mp hxX with ⟨y, -, rfl⟩
          exact y.2 hxS
        have hYcard : #(S ∪ X') = k := by
          rw [Finset.card_union_of_disjoint hdisj, hX'card]
          lia
        obtain ⟨C, hCY, hC⟩ := (isNKTGraph_iff.mp hG).2 (S ∪ X') hYcard
        have hle_inter : #(C ∩ S) ≤ 1 := by
          by_contra! hgt
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
          exact hS (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 huv
            (hC.isClique (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv)
        have hsum : #(C ∩ S) + #(C \ S) = t := by
          rw [Finset.card_inter_add_card_sdiff, hC.card_eq]
        obtain ⟨K, hKC, hKcard⟩ := Finset.exists_subset_card_eq (by lia : t - 1 ≤ #(C \ S))
        have hKX' : K ⊆ X' := fun x hxK ↦ by
          obtain ⟨hxC, hxn⟩ := Finset.mem_sdiff.mp (hKC hxK)
          exact (Finset.mem_union.mp (hCY hxC)).resolve_left hxn
        let K' : Finset ↑(S : Set V)ᶜ := K.subtype (· ∈ (S : Set V)ᶜ)
        have hK'map : K'.map (.subtype _) = K := by
          ext x
          simp only [K', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
          refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hxK ↦ ?_⟩
          rcases Finset.mem_map.mp (hKX' hxK) with ⟨y, -, hyx⟩
          exact ⟨⟨x, hyx ▸ y.2⟩, hxK, rfl⟩
        refine ⟨K', fun y hyK' ↦ ?_, (isNClique_induce_iff _ _ _).mpr ?_⟩
        · have hyX' : y.1 ∈ X' := hKX' (Finset.mem_subtype.mp hyK')
          rcases Finset.mem_map.mp hyX' with ⟨z, hzX, hzy⟩
          exact Subtype.ext hzy ▸ hzX
        · rw [hK'map]
          exact ⟨hC.isClique.subset (hKC.trans Finset.sdiff_subset), hKcard⟩
      · exact absurd hG (not_isNKTGraph_of_le_of_lt hkn (lt_of_not_ge htk))
    · have hS_le : #S ≤ n := hG.card_eq ▸ S.card_le_univ
      exact isNKTGraph_of_card_lt hcard (by lia)

/-- When `2 ≤ t ≤ k ≤ n`, removing an independent set `S` from an `(n, k, t)`-graph preserves
the standing parameter inequalities `1 ≤ t - 1 ≤ k - #S ≤ n - #S`. -/
theorem IsNKTGraph.induce_compl_indepSet_params [Fintype V] {G : SimpleGraph V} {n k t : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (hG : IsNKTGraph G n k t)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    1 ≤ t - 1 ∧ t - 1 ≤ k - #S ∧ k - #S ≤ n - #S := by
  have hle := hG.card_indepSet_le_of_two_le ht htk hkn hS
  lia

end MinusSet

section Attainability

/-- For `1 ≤ t ≤ k ≤ n` and `1 ≤ r ≤ k - t + 1`, the disjoint union of `r - 1` isolated vertices
and a clique of size `n - r + 1` is an `(n, k, t, r)`-graph. -/
theorem isNKTRGraph_bot_sum_top {n k t r : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hr1 : 1 ≤ r) (hr : r ≤ k - t + 1) :
    IsNKTRGraph ((⊥ : SimpleGraph (Fin (r - 1))) ⊕g (⊤ : SimpleGraph (Fin (n - r + 1))))
      n k t r := by
  let H := (⊥ : SimpleGraph (Fin (r - 1))) ⊕g (⊤ : SimpleGraph (Fin (n - r + 1)))
  have hcard : Fintype.card (Fin (r - 1) ⊕ Fin (n - r + 1)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    lia
  have hindep : H.indepNum = r := by
    rw [indepNum_sum_eq_add, indepNum_bot, indepNum_top_of_nonempty,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    lia
  refine isNKTRGraph_iff.mpr ⟨isNKTGraph_iff.mpr ⟨hcard, fun X hX ↦ ?_⟩, hindep⟩
  let XL : Finset (Fin (r - 1)) := X.preimage Sum.inl Sum.inl_injective.injOn
  let XR : Finset (Fin (n - r + 1)) := X.preimage Sum.inr Sum.inr_injective.injOn
  have hsplit : X = XL.disjSum XR := by ext (v | w) <;> simp [XL, XR]
  have hXL : #XL ≤ r - 1 := by simpa using XL.card_le_univ
  have hXR_ge : t ≤ #XR := by
    have hcardX : #XL + #XR = k := by rw [← Finset.card_disjSum, ← hsplit, hX]
    lia
  obtain ⟨CR, hCRX, hCRcard⟩ := Finset.exists_subset_card_eq hXR_ge
  refine ⟨CR.map ⟨Sum.inr, Sum.inr_injective⟩, fun x hx ↦ ?_, ⟨?_, by simp [hCRcard]⟩⟩
  · rcases Finset.mem_map.mp hx with ⟨w, hw, rfl⟩
    exact (Finset.mem_preimage.mp (hCRX hw))
  · rintro _ hx _ hy hne
    rcases Finset.mem_map.mp hx with ⟨w₁, -, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨w₂, -, rfl⟩
    exact sum_adj_inr.mpr ((top_adj w₁ w₂).mpr fun heq ↦ hne (congrArg Sum.inr heq))

/-- For `1 ≤ t ≤ k ≤ n`, there exists an `(n, k, t)`-graph on `Fin n`. -/
theorem exists_isNKTGraph_of_le {n k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsNKTGraph G n k t := by
  have hH := (isNKTRGraph_bot_sum_top ht htk hkn le_rfl (by lia)).isNKTGraph
  let e := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hH.card_eq.symm)
  exact ⟨_, (Iso.isNKTGraph_iff (Iso.comap e _)).mpr hH⟩

end Attainability

section NotKMinus1

variable {V : Type*}

private lemma not_isNKTGraph_pred_of_indepNum_lt_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k t a : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a)
    (hmin : IsMinNKTLeIndepGraph G n k t a) (hle_ind : G.indepNum ≤ a - 1)
    (hltn : G.indepNum < n) : ¬ IsNKTGraph G n (k - 1) t := by
  classical
  have hne : G.edgeFinset.Nonempty := by
    by_contra! hempty
    have hbot : G = ⊥ := by
      ext x y
      simp only [bot_adj, iff_false]
      intro hadj
      exact absurd (hempty ▸ mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)) (Finset.notMem_empty _)
    have hcard : G.indepNum = n := by
      rw [hbot, indepNum_bot, Nat.card_eq_fintype_card, hmin.isNKTGraph.card_eq]
    exact (hcard ▸ hltn).false
  obtain ⟨e, he⟩ := hne
  intro hpred
  induction e using Sym2.ind with
  | _ u v =>
    let G' := G.deleteEdges {s(u, v)}
    have hc_sub : ∀ {c : Finset V}, G.IsNClique t c → u ∉ c → G'.IsNClique t c := by
      intro c hc hu
      refine ⟨fun x hx y hy hne ↦ deleteEdges_adj.mpr ⟨hc.isClique hx hy hne, fun hmem ↦ ?_⟩,
        hc.card_eq⟩
      have hu_mem : u ∈ s(x, y) := Set.mem_singleton_iff.mp hmem ▸ Sym2.mem_mk_left u v
      rcases Sym2.mem_iff.mp hu_mem with rfl | rfl <;> exact hu ‹_›
    have hG'NKT : IsNKTGraph G' n k t := by
      refine isNKTGraph_iff.mpr ⟨hmin.isNKTGraph.card_eq, fun X hX ↦ ?_⟩
      by_cases hu : u ∈ X
      · have hcard_erase : #(X.erase u) = k - 1 :=
          Nat.add_right_cancel
            ((Finset.card_erase_add_one hu).trans (hX.trans (Nat.sub_add_cancel hk).symm))
        obtain ⟨c, hcs, hc⟩ := (isNKTGraph_iff.mp hpred).2 (X.erase u) hcard_erase
        exact ⟨c, hcs.trans (Finset.erase_subset _ _),
          hc_sub hc fun hcu ↦ (Finset.mem_erase.mp (hcs hcu)).1 rfl⟩
      · obtain ⟨c, hcs, hc⟩ := (isNKTGraph_iff.mp hmin.isNKTGraph).2 X hX
        exact ⟨c, hcs, hc_sub hc fun hcu ↦ hu (hcs hcu)⟩
    have hG'indep : G'.indepNum ≤ a :=
      (indepNum_deleteEdges_singleton_le G u v).trans
        ((Nat.add_le_add_right hle_ind 1).trans_eq (Nat.sub_add_cancel ha1))
    have hle : #G.edgeFinset ≤ #G'.edgeFinset :=
      hmin.card_edgeFinset_le_of_isNKTGraph hG'NKT hG'indep
    have hlt_edge : #G'.edgeFinset < #G.edgeFinset :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (edgeFinset_mono (deleteEdges_le _))).mpr
        ⟨s(u, v), he, by simp [G', mem_edgeFinset]⟩)
    lia

/-- If `t < k`, `1 ≤ a ≤ n`, and `G` is a minimum `(n, k, t)`-graph with independence number at
most `a` satisfying `G.indepNum < a`, then `G` is not an `(n, k - 1, t)`-graph. -/
theorem not_isNKTGraph_pred_of_isMinNKTLeIndepGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k t a : ℕ} (hk : t < k) (ha1 : 1 ≤ a) (han : a ≤ n)
    (hmin : IsMinNKTLeIndepGraph G n k t a) (hlt : G.indepNum < a) :
    ¬ IsNKTGraph G n (k - 1) t :=
  not_isNKTGraph_pred_of_indepNum_lt_card (Nat.zero_lt_of_lt hk) ha1 hmin
    (Nat.le_sub_one_of_lt hlt) (hlt.trans_le han)

/-- If `2 ≤ t < k ≤ n` and `G` is a minimum `(n, k, t)`-graph with independence number at most `a`
satisfying `G.indepNum < a`, then `G` is not an `(n, k - 1, t)`-graph. -/
theorem not_isNKTGraph_pred_of_isMinNKTLeIndepGraph_of_two_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k t a : ℕ} (ht : 2 ≤ t) (hk : t < k) (hkn : k ≤ n)
    (hmin : IsMinNKTLeIndepGraph G n k t a) (hlt : G.indepNum < a) :
    ¬ IsNKTGraph G n (k - 1) t := by
  have hltn : G.indepNum < n := by
    have hle := hmin.isNKTGraph.indepNum_le_of_two_le ht hk.le hkn
    lia
  exact not_isNKTGraph_pred_of_indepNum_lt_card (Nat.zero_lt_of_lt hk)
    (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
    hmin (Nat.le_sub_one_of_lt hlt) hltn

end NotKMinus1

section IndepSetEdges

variable {V : Type*}

/-- For any independent set `S` in `G`, the number of edges of `G` equals the number of edges in
`G - S` plus the sum over `v ∉ S` of the number of neighbors of `v` in `S`. -/
theorem card_edgeFinset_eq_induce_compl_add_sum [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    [Fintype ↑(S : Set V)ᶜ] [DecidableRel (G.induce (S : Set V)ᶜ).Adj]
    (hS : G.IsIndepSet (S : Set V)) :
    #G.edgeFinset =
      #(G.induce (S : Set V)ᶜ).edgeFinset +
        ∑ v : ↑(S : Set V)ᶜ, #{s ∈ S | G.Adj v.1 s} := by
  classical
  let W := ↑(S : Set V)ᶜ
  let GS := G.induce (S : Set V)ᶜ
  let liftFn : Sym2 V → Option (GS.edgeSet ⊕ (Σ v : W, {s : S // G.Adj v.1 s.1})) :=
    Sym2.lift
      ⟨fun x y ↦
        if hx : x ∈ S then
          if hy : y ∈ S then none
          else if hadj : G.Adj y x then some (.inr ⟨⟨y, hy⟩, ⟨⟨x, hx⟩, hadj⟩⟩) else none
        else
          if hy : y ∈ S then
            if hadj : G.Adj x y then some (.inr ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, hadj⟩⟩) else none
          else
            if hadj : G.Adj x y then some (.inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj⟩) else none,
      by
        intro x y
        dsimp only
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp only [hx, hy, ↓reduceDIte]
        · simp only [hx, hy, ↓reduceDIte]
        · simp only [hx, hy, ↓reduceDIte]
        · simp only [hx, hy, ↓reduceDIte]
          by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj y x
          · simp only [h1, h2, ↓reduceDIte]
            congr 2; ext1; exact Sym2.eq_swap
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · simp only [h1, h2, ↓reduceDIte]⟩
  have hlift_some : ∀ {ed : Sym2 V}, ed ∈ G.edgeSet → (liftFn ed).isSome := by
    intro ed hed
    induction ed using Sym2.ind with
    | _ x y =>
      dsimp only [liftFn, Sym2.lift_mk]
      have hadj : G.Adj x y := hed
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact False.elim (hS hx hy (G.ne_of_adj hadj) hadj)
      · simp only [hx, hy, ↓reduceDIte, hadj.symm]; rfl
      · simp only [hx, hy, ↓reduceDIte, hadj]; rfl
      · simp only [hx, hy, ↓reduceDIte, hadj]; rfl
  let eEdge : GS.edgeSet ⊕ (Σ v : W, {s : S // G.Adj v.1 s.1}) ≃ G.edgeSet :=
    { toFun := fun
        | .inl ⟨ed, hed⟩ =>
          ⟨Sym2.map Subtype.val ed, by
            induction ed using Sym2.ind with
            | _ u v => exact hed⟩
        | .inr ⟨v, ⟨s, hadj⟩⟩ => ⟨s(v.1, s.1), hadj⟩
      invFun := fun ⟨ed, hed⟩ => (liftFn ed).get (hlift_some hed)
      left_inv := fun
        | .inl ⟨ed, hed⟩ => by
          induction ed using Sym2.ind with
          | _ u v =>
            have hu : u.1 ∉ S := u.2
            have hv : v.1 ∉ S := v.2
            change (liftFn s(u.1, v.1)).get _ = _
            dsimp only [liftFn, Sym2.lift_mk]
            simp only [hu, hv, ↓reduceDIte]
            by_cases hadj : G.Adj u.1 v.1
            · simp only [hadj, ↓reduceDIte, Option.get_some]
            · exact absurd (hed : G.Adj u.1 v.1) hadj
        | .inr ⟨v, ⟨s, hadj⟩⟩ => by
          have hv : v.1 ∉ S := v.2
          have hs : s.1 ∈ S := s.2
          dsimp only [liftFn, Sym2.lift_mk]
          simp only [hv, hs, ↓reduceDIte, hadj, Option.get_some]
      right_inv := fun ⟨ed, hed⟩ => by
        induction ed using Sym2.ind with
        | _ x y =>
          dsimp only [liftFn, Sym2.lift_mk]
          have hadj : G.Adj x y := hed
          by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
          · exact False.elim (hS hx hy (G.ne_of_adj hadj) hadj)
          · simp only [hx, hy, ↓reduceDIte, hadj.symm, Option.get_some]
            ext1; exact Sym2.eq_swap
          · simp only [hx, hy, ↓reduceDIte, hadj, Option.get_some]
          · simp only [hx, hy, ↓reduceDIte, hadj, Option.get_some]; rfl }
  rw [edgeFinset_card, Fintype.card_congr eEdge.symm, Fintype.card_sum, edgeFinset_card,
    Fintype.card_sigma]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcard : Fintype.card {s : S // G.Adj v.1 s.1} = #{s ∈ S | G.Adj v.1 s} := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun (s : S) _ ↦ s.1) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨s.2, hs⟩
    · obtain ⟨hxS, hadj⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, hxS⟩, by simpa using hadj, rfl⟩
  exact hcard

/-- Every vertex outside a maximum independent set `S` has at least one neighbor in `S`. -/
theorem one_le_card_neighbors_in_maxIndep [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS : G.IsNIndepSet G.indepNum S) (v : ↑(S : Set V)ᶜ) :
    1 ≤ #{s ∈ S | G.Adj v.1 s} := by
  classical
  by_contra! h0
  have hemp : {s ∈ S | G.Adj v.1 s} = ∅ := Finset.card_eq_zero.mp (by lia)
  have hind : G.IsIndepSet (insert v.1 S : Finset V) := by
    intro a ha b hb hab hadj
    rcases Finset.mem_insert.mp ha with rfl | haS <;>
      rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact hab rfl
    · have hmem : b ∈ ({s ∈ S | G.Adj v.1 s} : Finset V) :=
        Finset.mem_filter.mpr ⟨hbS, hadj⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    · have hmem : a ∈ ({s ∈ S | G.Adj v.1 s} : Finset V) :=
        Finset.mem_filter.mpr ⟨haS, hadj.symm⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    · exact hS.isIndepSet haS hbS hab hadj
  have hle : #(insert v.1 S) ≤ G.indepNum := hind.card_le_indepNum
  have hvS : v.1 ∉ S := v.2
  rw [Finset.card_insert_of_notMem hvS, hS.card_eq] at hle
  lia

end IndepSetEdges

end Papers.arxiv_2210_08370

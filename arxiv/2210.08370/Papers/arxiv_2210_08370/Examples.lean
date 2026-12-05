module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.MainTheorem

/-!
# Concrete Examples and Statement-Necessity Counterexamples

Concrete graph constructions, sharpness witnesses, and counterexamples accompanying Baumann and
Briggs, *A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`, `main.tex`).

## Main declarations

- **Non-uniqueness of minimum $(n, k, t)$-graphs (`\label{multmin}`, Example 2.3)**:
  `example2_3_b1`, `example2_3_b2`, `example2_3_b3`, `example2_3_b2_isMinNKTGraph`,
  `example2_3_b3_isMinNKTGraph`, `example2_3_b2_not_iso_b3`, `exists_nonunique_isMinNKTGraph`.
- **Sharpness of `\label{notkminus1}` at $\alpha(H) = a$**:
  `sharpness3_4_graph`, `sharpness3_4_isMinNKTLeIndepGraph`, `sharpness3_4_isNKTGraph_pred`.
- **Non-uniqueness of minimum $(n, k, t, r)$-graphs (Observation 3.7)**:
  `obs3_7_graph1`, `obs3_7_graph2`, `obs3_7_graph1_isMinNKTRGraph`,
  `obs3_7_graph2_isMinNKTRGraph`, `obs3_7_graph1_not_iso_graph2`,
  `exists_nonunique_isMinNKTRGraph`, `obs3_7_globalMin_isMinNKTGraph`.
- **Inclusion-minimal non-cluster $(n, k, t)$-graph (Section 4)**:
  `sec4_cycle5_isInclusionMinimalNKTGraph`, `sec4_cycle5_not_isClusterGraph`,
  `sec4_k2_add_k3_isInclusionMinimalNKTGraph`, `sec4_k1_add_k4_isInclusionMinimalNKTGraph`,
  `sec4_k2_add_k3_not_isContained_cycle5`, `sec4_k1_add_k4_not_isContained_cycle5`,
  `sec4_cycle5_lt_cluster_edges`.
- **Statement-necessity counterexamples**:
  `erratum_maxalpha_counterexample`, `erratum_uniqueindnum_counterexample`.

## Source correspondence

Corresponds to `main.tex`:
- Example 2.3 (`\label{multmin}`, lines 238--252) ↔ `example2_3_*` and
  `exists_nonunique_isMinNKTGraph`.
- Sharpness remark after Lemma 3.4 (lines 383--385) ↔ `sharpness3_4_*`.
- Observation 3.7 (lines 730--738) ↔ `obs3_7_*` and `exists_nonunique_isMinNKTRGraph`.
- Section 4 $C_5$ saturation comparison (lines 802, 811) ↔ `sec4_*`.
- Omitted hypothesis `2 ≤ t` in Lemma 3.3 (`\label{maxalpha}`, lines 326--329) and necessity of
  `IsEmpty (G₁ ≃g G₂)` in Observation 2.5 (`\label{uniqueindnum}`, lines 265--268) ↔
  `erratum_maxalpha_counterexample` and `erratum_uniqueindnum_counterexample`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_08370

/-! ### 1. Example 2.3 (`\label{multmin}`): Non-Uniqueness of Minimum $(10, 8, 3)$-Graphs -/

section Example23

/-- Candidate cluster graph $5K_1 + \overline{T_1(5)} = 5K_1 + K_5$ for $(10, 8, 3)$. -/
abbrev example2_3_b1 : SimpleGraph (Fin 5 ⊕ Fin 5) :=
  (⊥ : SimpleGraph (Fin 5)) ⊕g (turanGraph 5 1)ᶜ

/-- Candidate cluster graph $3K_1 + \overline{T_2(7)} = 3K_1 + K_3 + K_4$ for $(10, 8, 3)$. -/
abbrev example2_3_b2 : SimpleGraph (Fin 3 ⊕ Fin 7) :=
  (⊥ : SimpleGraph (Fin 3)) ⊕g (turanGraph 7 2)ᶜ

/-- Candidate cluster graph $K_1 + \overline{T_3(9)} = K_1 + 3K_3$ for $(10, 8, 3)$. -/
abbrev example2_3_b3 : SimpleGraph (Fin 1 ⊕ Fin 9) :=
  (⊥ : SimpleGraph (Fin 1)) ⊕g (turanGraph 9 3)ᶜ

/-- `5K_1 + K_5` is a `(10, 8, 3)`-graph. -/
theorem example2_3_b1_isNKTGraph : IsNKTGraph example2_3_b1 10 8 3 :=
  isNKTGraph_bot_sum_compl_turanGraph (n := 10) (k := 8) (t := 3) (a := 5) (b := 1)
    (by omega) (by omega) (by omega) (by omega)

/-- `3K_1 + K_3 + K_4` is a `(10, 8, 3)`-graph. -/
theorem example2_3_b2_isNKTGraph : IsNKTGraph example2_3_b2 10 8 3 :=
  isNKTGraph_bot_sum_compl_turanGraph (n := 10) (k := 8) (t := 3) (a := 3) (b := 2)
    (by omega) (by omega) (by omega) (by omega)

/-- `K_1 + 3K_3` is a `(10, 8, 3)`-graph. -/
theorem example2_3_b3_isNKTGraph : IsNKTGraph example2_3_b3 10 8 3 :=
  isNKTGraph_bot_sum_compl_turanGraph (n := 10) (k := 8) (t := 3) (a := 1) (b := 3)
    (by omega) (by omega) (by omega) (by omega)

/-- `5K_1 + K_5` has `10` edges. -/
theorem example2_3_b1_card_edgeFinset : #example2_3_b1.edgeFinset = 10 := by decide

/-- `3K_1 + K_3 + K_4` has `9` edges. -/
theorem example2_3_b2_card_edgeFinset : #example2_3_b2.edgeFinset = 9 := by decide

/-- `K_1 + 3K_3` has `9` edges. -/
theorem example2_3_b3_card_edgeFinset : #example2_3_b3.edgeFinset = 9 := by decide

/-- `5K_1 + K_5` has independence number `6`. -/
theorem example2_3_b1_indepNum : example2_3_b1.indepNum = 6 :=
  indepNum_bot_sum_compl_turanGraph (n := 10) (k := 8) (t := 3) (a := 5) (b := 1)
    (by omega) (by omega) (by omega) (by omega)

/-- `3K_1 + K_3 + K_4` has independence number `5`. -/
theorem example2_3_b2_indepNum : example2_3_b2.indepNum = 5 :=
  indepNum_bot_sum_compl_turanGraph (n := 10) (k := 8) (t := 3) (a := 3) (b := 2)
    (by omega) (by omega) (by omega) (by omega)

/-- `K_1 + 3K_3` has independence number `4`. -/
theorem example2_3_b3_indepNum : example2_3_b3.indepNum = 4 :=
  indepNum_bot_sum_compl_turanGraph (n := 10) (k := 8) (t := 3) (a := 1) (b := 3)
    (by omega) (by omega) (by omega) (by omega)

private lemma ten_eight_three_edge_ge_nine {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsNKTGraph G 10 8 3) : 9 ≤ #G.edgeFinset := by
  classical
  obtain ⟨G₀, hdec₀, hmin₀⟩ := exists_isMinNKTGraph_of_exists ⟨G, hG⟩
  have hclust₀ : G₀.IsClusterGraph := isClusterGraph_of_isMinNKTGraph hmin₀
  obtain ⟨a, b, hab, hb1, hble, _, ⟨e⟩⟩ :=
    exists_iso_bot_sum_compl_turanGraph_of_min_cluster_isNKTGraph
      (by omega : 2 ≤ 3) (by omega : 3 ≤ 8) (by omega : 8 ≤ 10)
      hclust₀ hmin₀.isNKTGraph (fun _ _ _ hG' ↦ hmin₀.card_edgeFinset_le_of_isNKTGraph hG')
  have hle_G : #G₀.edgeFinset ≤ #G.edgeFinset := hmin₀.card_edgeFinset_le_of_isNKTGraph hG
  rw [e.card_edgeFinset_eq] at hle_G
  have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hb_cases with rfl | rfl | rfl
  · have ha : a = 5 := by omega
    subst ha
    have hcard : #((⊥ : SimpleGraph (Fin 5)) ⊕g (turanGraph (10 - 5) 1)ᶜ).edgeFinset = 10 :=
      example2_3_b1_card_edgeFinset
    omega
  · have ha : a = 3 := by omega
    subst ha
    have hcard : #((⊥ : SimpleGraph (Fin 3)) ⊕g (turanGraph (10 - 3) 2)ᶜ).edgeFinset = 9 :=
      example2_3_b2_card_edgeFinset
    omega
  · have ha : a = 1 := by omega
    subst ha
    have hcard : #((⊥ : SimpleGraph (Fin 1)) ⊕g (turanGraph (10 - 1) 3)ᶜ).edgeFinset = 9 :=
      example2_3_b3_card_edgeFinset
    omega

/-- `3K_1 + K_3 + K_4` is a minimum `(10, 8, 3)`-graph. -/
theorem example2_3_b2_isMinNKTGraph : IsMinNKTGraph example2_3_b2 10 8 3 :=
  isMinNKTGraph_iff.mpr ⟨example2_3_b2_isNKTGraph, fun _ _ hG' ↦
    example2_3_b2_card_edgeFinset.le.trans (ten_eight_three_edge_ge_nine hG')⟩

/-- `K_1 + 3K_3` is also a minimum `(10, 8, 3)`-graph. -/
theorem example2_3_b3_isMinNKTGraph : IsMinNKTGraph example2_3_b3 10 8 3 :=
  isMinNKTGraph_iff.mpr ⟨example2_3_b3_isNKTGraph, fun _ _ hG' ↦
    example2_3_b3_card_edgeFinset.le.trans (ten_eight_three_edge_ge_nine hG')⟩

/-- The two minimum `(10, 8, 3)`-graphs `3K_1 + K_3 + K_4` and `K_1 + 3K_3` are non-isomorphic. -/
theorem example2_3_b2_not_iso_b3 : IsEmpty (example2_3_b2 ≃g example2_3_b3) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨S, hS⟩ := example2_3_b2.exists_isNIndepSet_indepNum
  have hS' : example2_3_b3.IsIndepSet (S.map e.toEquiv.toEmbedding : Set (Fin 1 ⊕ Fin 9)) := by
    rintro _ hx _ hy hne hadj
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact hS.isIndepSet hu hv (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  have hle := hS'.card_le_indepNum
  rw [Finset.card_map, hS.card_eq, example2_3_b2_indepNum, example2_3_b3_indepNum] at hle
  omega

/-- There exist two non-isomorphic minimum `(10, 8, 3)`-graphs on `Fin 10`. -/
theorem exists_nonunique_isMinNKTGraph :
    ∃ (G₁ G₂ : SimpleGraph (Fin 10)) (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      IsMinNKTGraph G₁ 10 8 3 ∧ IsMinNKTGraph G₂ 10 8 3 ∧ IsEmpty (G₁ ≃g G₂) := by
  classical
  let e₁ : Fin 10 ≃ Fin 3 ⊕ Fin 7 := Fintype.equivOfCardEq (by decide)
  let e₂ : Fin 10 ≃ Fin 1 ⊕ Fin 9 := Fintype.equivOfCardEq (by decide)
  let G₁ := example2_3_b2.comap e₁
  let G₂ := example2_3_b3.comap e₂
  have iso₁ : G₁ ≃g example2_3_b2 := Iso.comap e₁ example2_3_b2
  have iso₂ : G₂ ≃g example2_3_b3 := Iso.comap e₂ example2_3_b3
  refine ⟨G₁, G₂, inferInstance, inferInstance,
    (Iso.isMinNKTGraph_iff iso₁).mpr example2_3_b2_isMinNKTGraph,
    (Iso.isMinNKTGraph_iff iso₂).mpr example2_3_b3_isMinNKTGraph, ⟨fun e ↦ ?_⟩⟩
  exact example2_3_b2_not_iso_b3.false ((iso₁.symm.trans e).trans iso₂)

end Example23

/-! ### 2. Sharpness of `\label{notkminus1}` at $\alpha(H) = a$ -/

section Sharpness34

/-- The cluster graph $K_4 + K_4 = \overline{T_2(8)}$ on `Fin 8`. -/
abbrev sharpness3_4_graph : SimpleGraph (Fin 8) :=
  (turanGraph 8 2)ᶜ

/-- `K_4 + K_4` has independence number `2`. -/
theorem sharpness3_4_indepNum : sharpness3_4_graph.indepNum = 2 :=
  compl_turanGraph_indepNum (n := 8) (r := 2) (by omega) (by omega)

/-- `K_4 + K_4` has the minimum number of edges among `(8, 8, 4)`-graphs with independence number
at most `2`. -/
theorem sharpness3_4_isMinNKTLeIndepGraph :
    IsMinNKTLeIndepGraph sharpness3_4_graph 8 8 4 2 := by
  refine isMinNKTLeIndepGraph_iff.mpr
    ⟨⟨(compl_turanGraph_isNKTRGraph (n := 8) (k := 8) (t := 4) (r := 2)
        (by omega) (by omega) (by omega)).isNKTGraph,
      sharpness3_4_indepNum.le⟩, fun G' _ _ hG'_indep ↦ ?_⟩
  have hfree : G'.IndepSetFree 3 := (indepNum_le_iff_indepSetFree G' 2).mp hG'_indep
  exact ((isMinEdge_indepSetFree_iff_iso_compl_turanGraph (Fintype.card_fin 8)
    (by omega : 1 ≤ 2)).mpr ⟨Iso.refl⟩).2 hfree

/-- Despite being a minimum `(8, 8, 4)`-graph with independence number at most `2`, `K_4 + K_4` is
also an `(8, 7, 4)`-graph because its independence number equals `2`. -/
theorem sharpness3_4_isNKTGraph_pred : IsNKTGraph sharpness3_4_graph 8 7 4 :=
  compl_turanGraph_isNKTGraph (n := 8) (k := 7) (t := 4) (r := 2) (by omega) (by omega)

end Sharpness34

/-! ### 3. Observation 3.7: Non-Uniqueness of Minimum $(n, k, t, r)$-Graphs -/

section Observation37

/-- The cluster graph $2K_2 + K_5$ as a candidate `(9, 8, 4, 3)`-graph. -/
abbrev obs3_7_graph1 : SimpleGraph (Fin 4 ⊕ Fin 5) :=
  (turanGraph 4 2)ᶜ ⊕g (⊤ : SimpleGraph (Fin 5))

/-- The cluster graph $K_1 + 2K_4$ as a candidate `(9, 8, 4, 3)`-graph. -/
abbrev obs3_7_graph2 : SimpleGraph (Fin 1 ⊕ Fin 8) :=
  (⊥ : SimpleGraph (Fin 1)) ⊕g (turanGraph 8 2)ᶜ

/-- The cluster graph $4K_1 + K_5$ as a minimum `(9, 8, 4)`-graph. -/
abbrev obs3_7_globalMin : SimpleGraph (Fin 4 ⊕ Fin 5) :=
  (⊥ : SimpleGraph (Fin 4)) ⊕g (turanGraph 5 1)ᶜ

/-- `2K_2 + K_5` is a `(9, 8, 4, 3)`-graph. -/
theorem obs3_7_graph1_isNKTRGraph : IsNKTRGraph obs3_7_graph1 9 8 4 3 := by
  refine isNKTRGraph_iff.mpr ⟨isNKTGraph_iff.mpr ⟨by decide, fun s hs ↦ ?_⟩, ?_⟩
  · let sL : Finset (Fin 4) := s.preimage Sum.inl Sum.inl_injective.injOn
    let sR : Finset (Fin 5) := s.preimage Sum.inr Sum.inr_injective.injOn
    have hsplit : s = sL.disjSum sR := by
      ext (v | w) <;> simp [sL, sR]
    have hsL : #sL ≤ 4 := by simpa using sL.card_le_univ
    have hsR : 4 ≤ #sR := by
      have : #sL + #sR = 8 := by rw [← Finset.card_disjSum, ← hsplit, hs]
      omega
    obtain ⟨c, hcsR, hccard⟩ := Finset.exists_subset_card_eq hsR
    refine ⟨c.map ⟨Sum.inr, Sum.inr_injective⟩, ?_, ⟨?_, by simp [hccard]⟩⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨w, hw, rfl⟩
      rw [hsplit]
      exact Finset.mem_disjSum.mpr (.inr ⟨w, hcsR hw, rfl⟩)
    · rintro _ hx _ hy hne
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, _, rfl⟩
      simp only [Function.Embedding.coeFn_mk, sum_adj_inr, top_adj, ne_eq, Sum.inr.injEq] at hne ⊢
      exact hne
  · rw [indepNum_sum_eq_add, compl_turanGraph_indepNum (n := 4) (r := 2) (by omega) (by omega),
      indepNum_top_of_nonempty]

/-- `K_1 + 2K_4` is a `(9, 8, 4, 3)`-graph. -/
theorem obs3_7_graph2_isNKTRGraph : IsNKTRGraph obs3_7_graph2 9 8 4 3 := by
  refine isNKTRGraph_iff.mpr
    ⟨isNKTGraph_bot_sum_compl_turanGraph (n := 9) (k := 8) (t := 4) (a := 1) (b := 2)
      (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [indepNum_bot_sum_compl_turanGraph (n := 9) (k := 8) (t := 4) (a := 1) (b := 2)
    (by omega) (by omega) (by omega) (by omega)]

/-- `2K_2 + K_5` has `12` edges. -/
theorem obs3_7_graph1_card_edgeFinset : #obs3_7_graph1.edgeFinset = 12 := by decide

/-- `K_1 + 2K_4` has `12` edges. -/
theorem obs3_7_graph2_card_edgeFinset : #obs3_7_graph2.edgeFinset = 12 := by decide

private lemma nine_eight_four_three_edge_ge_twelve {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsNKTRGraph G 9 8 4 3) : 12 ≤ #G.edgeFinset := by
  classical
  obtain ⟨G₀, hdec₀, hmin₀⟩ := exists_isMinNKTRGraph_of_exists ⟨G, hG⟩
  have hclust₀ : G₀.IsClusterGraph := isClusterGraph_of_isMinNKTRGraph hmin₀
  have := Fintype.ofFinite G₀.ConnectedComponent
  have hc_card : Fintype.card G₀.ConnectedComponent = 3 := by
    rw [← Nat.card_eq_fintype_card, ← indepNum_eq_natCard_connectedComponent hclust₀,
      hmin₀.isNKTRGraph.indepNum_eq]
  have hbound := largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph hclust₀
    hmin₀.isNKTRGraph.isNKTGraph (by omega : 1 ≤ 4) (by omega : 1 ≤ 8)
  have hsum_v : ∑ c : G₀.ConnectedComponent, Nat.card c = 9 := by
    have hcard9 := hmin₀.isNKTRGraph.isNKTGraph.card_eq
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := G₀.connectedComponentMk)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)] at hcard9
    rw [← hcard9]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  let e3 : Fin 3 ≃ G₀.ConnectedComponent := (Fintype.equivFinOfCardEq hc_card).symm
  let s0 := Nat.card (e3 0)
  let s1 := Nat.card (e3 1)
  let s2 := Nat.card (e3 2)
  have hsum3 : s0 + s1 + s2 = 9 := by
    have h := (Equiv.sum_comp e3 (fun c ↦ Nat.card c)).trans hsum_v
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte] at h
    change s0 + s1 + s2 = 9 at h
    exact h
  have hterm_small : ∀ i : Fin 3,
      #{v : V | Nat.card (G₀.connectedComponentMk v) < 4 ∧
        G₀.connectedComponentMk v = e3 i} =
        if Nat.card (e3 i) < 4 then Nat.card (e3 i) else 0 := fun i ↦ by
    by_cases hlt : Nat.card (e3 i) < 4
    · simp only [hlt, ↓reduceIte]
      have heq : Finset.univ.filter (fun v : V ↦ Nat.card (G₀.connectedComponentMk v) < 4 ∧
          G₀.connectedComponentMk v = e3 i) =
          Finset.univ.filter (fun v : V ↦ G₀.connectedComponentMk v = e3 i) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hlt, h⟩⟩
      rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    · simp only [hlt, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ ⟨h1, h2⟩
      rw [h2] at h1; exact hlt h1
  have hsmall_sum :
      clusterSmallVertCount G₀ 4 =
        (if s0 < 4 then s0 else 0) + (if s1 < 4 then s1 else 0) + (if s2 < 4 then s2 else 0) := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun v : V ↦ Nat.card (G₀.connectedComponentMk v) < 4))
      (t := (Finset.univ : Finset G₀.ConnectedComponent))
      (f := G₀.connectedComponentMk) (fun _ _ ↦ Finset.mem_univ _)
    rw [clusterSmallVertCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hfib,
      ← Equiv.sum_comp e3]
    simp only [Finset.filter_filter, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.lt_succ_self, Nat.zero_lt_succ,
      ↓reduceDIte, hterm_small]
    rfl
  have hlarge_sum :
      clusterLargeCompCount G₀ 4 =
        (if 4 ≤ s0 then 1 else 0) + (if 4 ≤ s1 then 1 else 0) + (if 4 ≤ s2 then 1 else 0) := by
    have hcard_eq : #{c : G₀.ConnectedComponent | 4 ≤ Nat.card c} =
        ∑ i : Fin 3, if 4 ≤ Nat.card (e3 i) then 1 else 0 := by
      rw [Finset.card_filter, ← Equiv.sum_comp e3]
    rw [clusterLargeCompCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hcard_eq]
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte]
    rfl
  have hs0 : 1 ≤ s0 := by
    obtain ⟨v, hv⟩ := (e3 0).exists_rep
    dsimp only [s0]; rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have hs1 : 1 ≤ s1 := by
    obtain ⟨v, hv⟩ := (e3 1).exists_rep
    dsimp only [s1]; rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have hs2 : 1 ≤ s2 := by
    obtain ⟨v, hv⟩ := (e3 2).exists_rep
    dsimp only [s2]; rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have hchoose_ge12 : 12 ≤ s0.choose 2 + s1.choose 2 + s2.choose 2 := by
    have hcases0 : s0 = 1 ∨ s0 = 2 ∨ s0 = 3 ∨ s0 = 4 ∨ s0 = 5 ∨ s0 = 6 ∨ s0 = 7 := by omega
    have hcases1 : s1 = 1 ∨ s1 = 2 ∨ s1 = 3 ∨ s1 = 4 ∨ s1 = 5 ∨ s1 = 6 ∨ s1 = 7 := by omega
    have hcases2 : s2 = 1 ∨ s2 = 2 ∨ s2 = 3 ∨ s2 = 4 ∨ s2 = 5 ∨ s2 = 6 ∨ s2 = 7 := by omega
    rcases hcases0 with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
      rcases hcases1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hcases2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
      simp only [h0, h1, h2, Nat.choose_two_right] at * <;>
      simp at hsmall_sum hlarge_sum ⊢ <;>
      omega
  have hG₀_edges : #G₀.edgeFinset = s0.choose 2 + s1.choose 2 + s2.choose 2 := by
    rw [card_edgeFinset_eq_sum_choose_two hclust₀,
      ← Equiv.sum_comp e3 (fun c ↦ (Nat.card c).choose 2)]
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte]
    rfl
  have hle_G := hmin₀.card_edgeFinset_le_of_isNKTRGraph hG
  omega

/-- $2K_2 + K_5$ is a minimum $(9, 8, 4, 3)$-graph. -/
theorem obs3_7_graph1_isMinNKTRGraph : IsMinNKTRGraph obs3_7_graph1 9 8 4 3 :=
  isMinNKTRGraph_iff.mpr ⟨obs3_7_graph1_isNKTRGraph, fun _ _ hG' ↦
    obs3_7_graph1_card_edgeFinset.le.trans (nine_eight_four_three_edge_ge_twelve hG')⟩

/-- $K_1 + 2K_4$ is also a minimum $(9, 8, 4, 3)$-graph. -/
theorem obs3_7_graph2_isMinNKTRGraph : IsMinNKTRGraph obs3_7_graph2 9 8 4 3 :=
  isMinNKTRGraph_iff.mpr ⟨obs3_7_graph2_isNKTRGraph, fun _ _ hG' ↦
    obs3_7_graph2_card_edgeFinset.le.trans (nine_eight_four_three_edge_ge_twelve hG')⟩

/-- $2K_2 + K_5$ and $K_1 + 2K_4$ are non-isomorphic (the former has a vertex of degree `4`, while
every vertex of the latter has degree `0` or `3`). -/
theorem obs3_7_graph1_not_iso_graph2 : IsEmpty (obs3_7_graph1 ≃g obs3_7_graph2) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg1 : #{v : Fin 4 ⊕ Fin 5 | obs3_7_graph1.Adj (.inr 0) v} = 4 := by decide
  have hdeg2 : ∀ w : Fin 1 ⊕ Fin 8, #{v : Fin 1 ⊕ Fin 8 | obs3_7_graph2.Adj w v} ≠ 4 := by decide
  have hbij : #{v : Fin 4 ⊕ Fin 5 | obs3_7_graph1.Adj (.inr 0) v} =
      #{v : Fin 1 ⊕ Fin 8 | obs3_7_graph2.Adj (e (.inr 0)) v} := by
    refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (e.map_rel_iff).mpr hv
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      exact (e.map_rel_iff).mp (by simpa using hw)
  exact hdeg2 (e (.inr 0)) (hbij.symm.trans hdeg1)

/-- There exist two non-isomorphic minimum `(9, 8, 4, 3)`-graphs on `Fin 9`. -/
theorem exists_nonunique_isMinNKTRGraph :
    ∃ (G₁ G₂ : SimpleGraph (Fin 9)) (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      IsMinNKTRGraph G₁ 9 8 4 3 ∧ IsMinNKTRGraph G₂ 9 8 4 3 ∧ IsEmpty (G₁ ≃g G₂) := by
  classical
  let e₁ : Fin 9 ≃ Fin 4 ⊕ Fin 5 := Fintype.equivOfCardEq (by decide)
  let e₂ : Fin 9 ≃ Fin 1 ⊕ Fin 8 := Fintype.equivOfCardEq (by decide)
  let G₁ := obs3_7_graph1.comap e₁
  let G₂ := obs3_7_graph2.comap e₂
  have iso₁ : G₁ ≃g obs3_7_graph1 := Iso.comap e₁ obs3_7_graph1
  have iso₂ : G₂ ≃g obs3_7_graph2 := Iso.comap e₂ obs3_7_graph2
  refine ⟨G₁, G₂, inferInstance, inferInstance,
    (Iso.isMinNKTRGraph_iff iso₁).mpr obs3_7_graph1_isMinNKTRGraph,
    (Iso.isMinNKTRGraph_iff iso₂).mpr obs3_7_graph2_isMinNKTRGraph, ⟨fun e ↦ ?_⟩⟩
  exact obs3_7_graph1_not_iso_graph2.false ((iso₁.symm.trans e).trans iso₂)

/-- `4K_1 + K_5` is a `(9, 8, 4)`-graph. -/
theorem obs3_7_globalMin_isNKTGraph : IsNKTGraph obs3_7_globalMin 9 8 4 :=
  isNKTGraph_bot_sum_compl_turanGraph (n := 9) (k := 8) (t := 4) (a := 4) (b := 1)
    (by omega) (by omega) (by omega) (by omega)

/-- `4K_1 + K_5` has `10` edges. -/
theorem obs3_7_globalMin_card_edgeFinset : #obs3_7_globalMin.edgeFinset = 10 := by decide

/-- `4K_1 + K_5` has independence number `5`. -/
theorem obs3_7_globalMin_indepNum : obs3_7_globalMin.indepNum = 5 :=
  indepNum_bot_sum_compl_turanGraph (n := 9) (k := 8) (t := 4) (a := 4) (b := 1)
    (by omega) (by omega) (by omega) (by omega)

/-- $4K_1 + K_5$ is a minimum $(9, 8, 4)$-graph. -/
theorem obs3_7_globalMin_isMinNKTGraph : IsMinNKTGraph obs3_7_globalMin 9 8 4 := by
  classical
  refine isMinNKTGraph_iff.mpr ⟨obs3_7_globalMin_isNKTGraph, fun G' _ hG' ↦ ?_⟩
  obtain ⟨G₀, hdec₀, hmin₀⟩ := exists_isMinNKTGraph_of_exists ⟨G', hG'⟩
  have hclust₀ : G₀.IsClusterGraph := isClusterGraph_of_isMinNKTGraph hmin₀
  obtain ⟨a, b, hab, hb1, hble, _, ⟨e⟩⟩ :=
    exists_iso_bot_sum_compl_turanGraph_of_min_cluster_isNKTGraph
      (by omega : 2 ≤ 4) (by omega : 4 ≤ 8) (by omega : 8 ≤ 9)
      hclust₀ hmin₀.isNKTGraph (fun _ _ _ hG'' ↦ hmin₀.card_edgeFinset_le_of_isNKTGraph hG'')
  have hle_G' : #G₀.edgeFinset ≤ #G'.edgeFinset := hmin₀.card_edgeFinset_le_of_isNKTGraph hG'
  rw [e.card_edgeFinset_eq] at hle_G'
  have h10 := obs3_7_globalMin_card_edgeFinset
  have hb_cases : b = 1 ∨ b = 2 := by omega
  rcases hb_cases with rfl | rfl
  · have ha : a = 4 := by omega
    subst ha
    have hcard : #((⊥ : SimpleGraph (Fin 4)) ⊕g (turanGraph (9 - 4) 1)ᶜ).edgeFinset = 10 :=
      obs3_7_globalMin_card_edgeFinset
    omega
  · have ha : a = 1 := by omega
    subst ha
    have hcard : #((⊥ : SimpleGraph (Fin 1)) ⊕g (turanGraph (9 - 1) 2)ᶜ).edgeFinset = 12 :=
      obs3_7_graph2_card_edgeFinset
    omega

end Observation37

/-! ### 4. Section 4: Inclusion-Minimal Non-Cluster $(n, k, t)$-Graph -/

section Section4Examples

/-- $C_5$ is an inclusion-minimal $(5, 3, 2)$-graph. -/
theorem sec4_cycle5_isInclusionMinimalNKTGraph :
    IsInclusionMinimalNKTGraph (cycleGraph 5) 5 3 2 := by
  refine isInclusionMinimalNKTGraph_iff.mpr
    ⟨isNKTGraph_iff.mpr ⟨Fintype.card_fin 5, by decide⟩, ?_⟩
  intro ed hed
  rw [isNKTGraph_iff]
  revert ed hed
  decide

/-- $C_5$ is not a cluster graph (since `0 ~ 1` and `1 ~ 2`, yet `0` and `2` are not adjacent). -/
theorem sec4_cycle5_not_isClusterGraph : ¬ (cycleGraph 5).IsClusterGraph := by
  intro h
  have hadj : (cycleGraph 5).Adj 0 2 :=
    (SimpleGraph.isClusterGraph_iff.mp h) (u := 0) (v := 1) (w := 2)
      (by decide) (by decide) (by decide)
  revert hadj
  decide

/-- $K_2 + K_3$ is an inclusion-minimal $(5, 3, 2)$-graph. -/
theorem sec4_k2_add_k3_isInclusionMinimalNKTGraph :
    IsInclusionMinimalNKTGraph ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))) 5 3 2 := by
  refine isInclusionMinimalNKTGraph_iff.mpr
    ⟨isNKTGraph_iff.mpr ⟨by decide, by decide⟩, ?_⟩
  intro ed hed
  rw [isNKTGraph_iff]
  revert ed hed
  decide

/-- $K_1 + K_4$ is an inclusion-minimal $(5, 3, 2)$-graph. -/
theorem sec4_k1_add_k4_isInclusionMinimalNKTGraph :
    IsInclusionMinimalNKTGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 4))) 5 3 2 := by
  refine isInclusionMinimalNKTGraph_iff.mpr
    ⟨isNKTGraph_iff.mpr ⟨by decide, by decide⟩, ?_⟩
  intro ed hed
  rw [isNKTGraph_iff]
  revert ed hed
  decide

/-- $C_5$ contains no subgraph isomorphic to $K_2 + K_3$. -/
theorem sec4_k2_add_k3_not_isContained_cycle5 :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3)) ⊑ cycleGraph 5) := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 5).Adj (f (.inr 0)) (f (.inr 1)) := f.toHom.map_adj (by decide)
  have h12 : (cycleGraph 5).Adj (f (.inr 1)) (f (.inr 2)) := f.toHom.map_adj (by decide)
  have h02 : (cycleGraph 5).Adj (f (.inr 0)) (f (.inr 2)) := f.toHom.map_adj (by decide)
  have htri : ∀ a b c : Fin 5, ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b c ∧
      (cycleGraph 5).Adj a c) := by decide
  exact htri _ _ _ ⟨h01, h12, h02⟩

/-- $C_5$ contains no subgraph isomorphic to $K_1 + K_4$. -/
theorem sec4_k1_add_k4_not_isContained_cycle5 :
    ¬ ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 4)) ⊑ cycleGraph 5) := by
  rintro ⟨f⟩
  have hle : #(((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 4))).edgeFinset) ≤
      #(cycleGraph 5).edgeFinset := by
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_le_of_injective (fun e ↦ ⟨e.1.map f, by
      rcases e with ⟨ed, hed⟩
      induction ed using Sym2.ind with
      | _ u v => exact f.toHom.map_adj hed⟩) (fun e₁ e₂ h ↦ by
        ext1
        exact Sym2.map.injective f.injective (congrArg Subtype.val h))
  have hc5 : #(cycleGraph 5).edgeFinset = 5 := by decide
  have hk14 : #(((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 4))).edgeFinset) = 6 := by
    decide
  omega

/-- $C_5$ is an inclusion-minimal $(5, 3, 2)$-graph with strictly fewer edges (`5`) than the
cluster inclusion-minimal $(5, 3, 2)$-graph $K_1 + K_4$ (`6`). -/
theorem sec4_cycle5_lt_cluster_edges :
    IsInclusionMinimalNKTGraph (cycleGraph 5) 5 3 2 ∧
      IsInclusionMinimalNKTGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 4))) 5 3 2 ∧
      #(cycleGraph 5).edgeFinset <
        #(((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 4))).edgeFinset) :=
  ⟨sec4_cycle5_isInclusionMinimalNKTGraph, sec4_k1_add_k4_isInclusionMinimalNKTGraph, by decide⟩

end Section4Examples

/-! ### 5. Statement-Necessity Counterexamples -/

section ErrataCounterexamples

/-- Counterexample showing the upper bound `G.indepNum < k - t + 2` for `(n, k, t)`-graphs fails
when `2 ≤ t` is omitted: for `n = 2`, `k = 1`, `t = 1`, the edgeless graph on `Fin 2` is a
`(2, 1, 1)`-graph with independence number `2 = 1 - 1 + 2`. -/
theorem erratum_maxalpha_counterexample :
    ∃ G : SimpleGraph (Fin 2), IsNKTGraph G 2 1 1 ∧ ¬ (G.indepNum < 1 - 1 + 2) := by
  refine ⟨⊥, isNKTGraph_one_right.mpr ⟨Fintype.card_fin 2, by omega⟩, ?_⟩
  rw [indepNum_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Counterexample illustrating the necessity of the non-isomorphism hypothesis
`IsEmpty (G₁ ≃g G₂)` in Observation 2.5: two distinct labelings of $K_1 + K_3$ on `Fin 4` are
minimum `(4, 4, 3)`-cluster-graphs with equal independence number `2`. -/
theorem erratum_uniqueindnum_counterexample :
    ∃ (G₁ G₂ : SimpleGraph (Fin 4)) (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      G₁ ≠ G₂ ∧ G₁.IsClusterGraph ∧ G₂.IsClusterGraph ∧
      IsMinNKTGraph G₁ 4 4 3 ∧ IsMinNKTGraph G₂ 4 4 3 ∧
      ¬ (G₁.indepNum ≠ G₂.indepNum) := by
  let G₁ : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ u ≠ 0 ∧ v ≠ 0
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let G₂ : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ u ≠ 1 ∧ v ≠ 1
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hne : G₁ ≠ G₂ := by
    intro h
    have hadj : G₁.Adj 1 2 := by decide
    rw [h] at hadj
    exact absurd hadj (by decide)
  have hclust₁ : G₁.IsClusterGraph :=
    SimpleGraph.isClusterGraph_iff.mpr fun _ _ _ h1 h2 h13 ↦ ⟨h13, h1.2.1, h2.2.2⟩
  have hclust₂ : G₂.IsClusterGraph :=
    SimpleGraph.isClusterGraph_iff.mpr fun _ _ _ h1 h2 h13 ↦ ⟨h13, h1.2.1, h2.2.2⟩
  let e₁ : G₁ ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun
        | 0 => .inl 0
        | 1 => .inr 0
        | 2 => .inr 1
        | 3 => .inr 2
      invFun := fun
        | .inl 0 => 0
        | .inr 0 => 1
        | .inr 1 => 2
        | .inr 2 => 3
      left_inv := fun
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
      right_inv := fun
        | .inl 0 => rfl
        | .inr 0 => rfl
        | .inr 1 => rfl
        | .inr 2 => rfl
      map_rel_iff' := by decide }
  let e₂ : G₂ ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun
        | 1 => .inl 0
        | 0 => .inr 0
        | 2 => .inr 1
        | 3 => .inr 2
      invFun := fun
        | .inl 0 => 1
        | .inr 0 => 0
        | .inr 1 => 2
        | .inr 2 => 3
      left_inv := fun
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
      right_inv := fun
        | .inl 0 => rfl
        | .inr 0 => rfl
        | .inr 1 => rfl
        | .inr 2 => rfl
      map_rel_iff' := by decide }
  have hmin₁ : IsMinNKTGraph G₁ 4 4 3 :=
    (isMinNKTGraph_card_iff (by omega : 3 ≤ 4)).mpr ⟨Fintype.card_fin 4, ⟨e₁⟩⟩
  have hmin₂ : IsMinNKTGraph G₂ 4 4 3 :=
    (isMinNKTGraph_card_iff (by omega : 3 ≤ 4)).mpr ⟨Fintype.card_fin 4, ⟨e₂⟩⟩
  have hα : G₁.indepNum = G₂.indepNum := (indepNum_eq_of_iso e₁).trans (indepNum_eq_of_iso e₂).symm
  exact ⟨G₁, G₂, inferInstance, inferInstance, hne, hclust₁, hclust₂, hmin₁, hmin₂, not_not.mpr hα⟩

end ErrataCounterexamples

end Papers.arxiv_2210_08370

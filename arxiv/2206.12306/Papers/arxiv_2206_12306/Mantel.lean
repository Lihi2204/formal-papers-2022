module

/- Source paper attribution (adapted work):
   Adapted from: Hossein Teimoori Faal, "Maximum Independent Set of Cliques and The Generalized
   Mantel's Theorem", arXiv:2206.12306 (2022-06-24), https://arxiv.org/abs/2206.12306.
   Copyright (c) 2022 Hossein Teimoori Faal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Papers.arxiv_2206_12306.CliqueValue

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening

/-!
# Mantel, Edge Mantel, and Clique Mantel Theorems

Formalization of Section 3 of Hossein Teimoori Faal, *Maximum Independent Set of Cliques and
The Generalized Mantel's Theorem*
(`MaximumIndepCliqueMantelJune2022.tex`, `arXiv:2206.12306v1`),
covering Mantel's theorem via maximum independent sets, the Edge Mantel theorem (together with the
valid matching inequalities, an explicit counterexample on `SimpleGraph.bookGraph 3` to the source
bound comparing edge value to matching size, repaired edge-value bounds, and an unconditional
proof via single-vertex deletion), and the Clique Mantel theorem in
`namespace Papers.arxiv_2206_12306`.

## Main declarations

- **Mantel's Theorem**:
  `Papers.arxiv_2206_12306.degree_le_card_of_isMaximumIndepSet`,
  `Papers.arxiv_2206_12306.card_edgeFinset_le_sum_degree_compl_of_isIndepSet`,
  `Papers.arxiv_2206_12306.four_mul_card_edgeFinset_le_sq`,
  `Papers.arxiv_2206_12306.mantel_card_edgeFinset_le'`,
  `Papers.arxiv_2206_12306.mantel_of_cliqueFree_three`.
- **Edge Mantel matching steps, counterexample, and repaired bounds**:
  `Papers.arxiv_2206_12306.sum_edgeValue_mem_matching_le_triangles`,
  `Papers.arxiv_2206_12306.two_mul_triangles_le_sum_edgeValue_compl`,
  `Papers.arxiv_2206_12306.bookGraph_three_cliqueFree_four`,
  `Papers.arxiv_2206_12306.bookGraph_three_spine_mem_edgeFinset`,
  `Papers.arxiv_2206_12306.bookGraph_three_edgeValue_spine`,
  `Papers.arxiv_2206_12306.card_le_two_of_isMatchingSet_bookGraph_three`,
  `Papers.arxiv_2206_12306.bookGraph_three_maxMatchingSize_eq_two`,
  `Papers.arxiv_2206_12306.not_bookGraph_three_edgeValue_le_matching_card`,
  `Papers.arxiv_2206_12306.isIndepSet_commonNeighbors_of_cliqueFree_four`,
  `Papers.arxiv_2206_12306.edgeValue_le_indepNum_of_cliqueFree_four`,
  `Papers.arxiv_2206_12306.two_mul_edgeValue_add_one_le_card_edgeFinset`.
- **Edge Mantel's Theorem**:
  `Papers.arxiv_2206_12306.eight_mul_card_cliqueFinset_three_le_sq`,
  `Papers.arxiv_2206_12306.card_cliqueFinset_three_le_sq_div_eight`,
  `Papers.arxiv_2206_12306.edge_mantel`.
- **Clique Mantel's Theorem**:
  `Papers.arxiv_2206_12306.mul_cliqueValue_le_card_cliqueFinset_sub_one`,
  `Papers.arxiv_2206_12306.mul_card_cliqueFinset_succ_le_sq`,
  `Papers.arxiv_2206_12306.clique_mantel_nat_of_three_le`,
  `Papers.arxiv_2206_12306.clique_mantel_of_three_le`,
  `Papers.arxiv_2206_12306.clique_mantel_nat`,
  `Papers.arxiv_2206_12306.clique_mantel`,
  `Papers.arxiv_2206_12306.clique_mantel_cliqueNum`.

## Source correspondence

Corresponds to Section 3 (lines 331–593) of
`MaximumIndepCliqueMantelJune2022.tex`:
- **Theorem 3.1** (Mantel's Theorem, lines 340–410):
  `Papers.arxiv_2206_12306.degree_le_card_of_isMaximumIndepSet`,
  `Papers.arxiv_2206_12306.card_edgeFinset_le_sum_degree_compl_of_isIndepSet`,
  `Papers.arxiv_2206_12306.four_mul_card_edgeFinset_le_sq`,
  `Papers.arxiv_2206_12306.mantel_card_edgeFinset_le'`,
  `Papers.arxiv_2206_12306.mantel_of_cliqueFree_three`.
- **Theorem 3.3** (Edge Mantel's Theorem, lines 438–559):
  `Papers.arxiv_2206_12306.sum_edgeValue_mem_matching_le_triangles`,
  `Papers.arxiv_2206_12306.two_mul_triangles_le_sum_edgeValue_compl`,
  `Papers.arxiv_2206_12306.eight_mul_card_cliqueFinset_three_le_sq`,
  `Papers.arxiv_2206_12306.card_cliqueFinset_three_le_sq_div_eight`, and
  `Papers.arxiv_2206_12306.edge_mantel` (which generalizes the source statement by omitting the
  unused $K_4$-freeness assumption; see `README.md` for details on the intermediate matching bound
  in the proof of Theorem 3.3 and the `SimpleGraph.bookGraph 3` counterexample).
- **Theorem 3.4** (Clique Mantel's Theorem, lines 567–591):
  `Papers.arxiv_2206_12306.mul_cliqueValue_le_card_cliqueFinset_sub_one`,
  `Papers.arxiv_2206_12306.mul_card_cliqueFinset_succ_le_sq`,
  `Papers.arxiv_2206_12306.clique_mantel_nat_of_three_le`,
  `Papers.arxiv_2206_12306.clique_mantel_of_three_le`,
  `Papers.arxiv_2206_12306.clique_mantel_nat`,
  `Papers.arxiv_2206_12306.clique_mantel`, and
  `Papers.arxiv_2206_12306.clique_mantel_cliqueNum` (guarding $\omega(G) \ge 2$).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2206_12306

section Mantel

variable {V : Type*}

/-- In a finite triangle-free simple graph `G`, the degree of any vertex is at most the
cardinality of any maximum independent set `A`. -/
theorem degree_le_card_of_isMaximumIndepSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} (hG : G.CliqueFree 3) (hA : G.IsMaximumIndepSet A)
    (v : V) :
    G.degree v ≤ #A := by
  have hind : G.IsIndepSet (G.neighborFinset v : Set V) := by
    rw [G.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hG v
  rw [← G.card_neighborFinset_eq_degree]
  exact hA.maximum (G.neighborFinset v) hind

/-- For any independent vertex finset `A` in a finite simple graph `G`, the number of edges of
`G` is at most the sum of vertex degrees over the complement `Finset.univ \ A`. -/
theorem card_edgeFinset_le_sum_degree_compl_of_isIndepSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) :
    #G.edgeFinset ≤ ∑ v ∈ Finset.univ \ A, G.degree v := by
  have hsumA : ∑ v ∈ A, G.degree v ≤ #G.edgeFinset := hA.sum_degree_le_card_edgeFinset
  have hpart : ∑ v ∈ Finset.univ \ A, G.degree v + ∑ v ∈ A, G.degree v =
      ∑ v : V, G.degree v :=
    Finset.sum_sdiff (Finset.subset_univ A)
  have hhand : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  omega

/-- Natural-number form of Mantel's inequality: in any finite triangle-free simple graph `G`,
four times the number of edges is at most `(Fintype.card V) ^ 2`. -/
theorem four_mul_card_edgeFinset_le_sq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨A, hA⟩ := G.maximumIndepSet_exists
  have hedge : #G.edgeFinset ≤ ∑ v ∈ Finset.univ \ A, G.degree v :=
    card_edgeFinset_le_sum_degree_compl_of_isIndepSet hA.isIndepSet
  have hdeg : ∑ v ∈ Finset.univ \ A, G.degree v ≤ ∑ _v ∈ Finset.univ \ A, #A :=
    Finset.sum_le_sum fun v _ ↦ degree_le_card_of_isMaximumIndepSet hG hA v
  have hconst : ∑ _v ∈ Finset.univ \ A, #A = #(Finset.univ \ A) * #A := by
    rw [Finset.sum_const, smul_eq_mul]
  have hcard : #(Finset.univ \ A) + #A = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_univ]
  have hamgm : 4 * (#(Finset.univ \ A) * #A) ≤ Fintype.card V ^ 2 := by
    zify
    nlinarith [sq_nonneg ((#(Finset.univ \ A) : ℤ) - (#A : ℤ))]
  omega

/-- Natural-number division form of Mantel's theorem: in any finite triangle-free simple graph
`G`, `#G.edgeFinset ≤ Fintype.card V ^ 2 / 4`. -/
theorem mantel_card_edgeFinset_le' [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
  refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
  rw [mul_comm]
  exact four_mul_card_edgeFinset_le_sq G hG

/-- Real-valued Mantel's theorem: in any finite triangle-free simple graph `G`,
`(#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4`. -/
theorem mantel_of_cliqueFree_three [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
  have hnat : (4 * #G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast four_mul_card_edgeFinset_le_sq G hG
  linarith

end Mantel

section EdgeMantel

variable {V : Type*}

/-- The sum of edge values over any matching `A` in a finite simple graph `G` is at most the
number of triangles of `G`, because no triangle contains two vertex-disjoint edges. -/
theorem sum_edgeValue_mem_matching_le_triangles [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset (Sym2 V)}
    (hA : G.IsMatchingSet (A : Set (Sym2 V))) :
    ∑ e ∈ A, edgeValue G e ≤ #(G.cliqueFinset 3) := by
  have hsum : ∑ e ∈ A, edgeValue G e =
      #(A.sigma fun e ↦ commonNeighborsFinset G e.toFinset) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeValue_def]
  rw [hsum]
  refine Finset.card_le_card_of_injOn (fun p ↦ insert p.2 p.1.toFinset) ?_ ?_
  · rintro ⟨e, w⟩ hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    rcases hp with ⟨heA, hw⟩
    induction e using Sym2.ind with | _ a b =>
    have heG : G.Adj a b := G.mem_edgeSet.mp (hA.1 (Finset.mem_coe.mpr heA))
    have hcl_e : G.IsNClique 2 s(a, b).toFinset := by
      rw [Sym2.toFinset_mk_eq]
      refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair heG.ne⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact heG
      · exact heG.symm
      · exact (hxy rfl).elim
    have hadj : ∀ u ∈ s(a, b).toFinset, G.Adj w u := fun u hu ↦
      (mem_commonNeighborsFinset.mp hw u hu).symm
    exact Finset.mem_coe.mpr (mem_cliqueFinset_iff.mpr (hcl_e.insert hadj))
  · rintro ⟨e₁, w₁⟩ hp₁ ⟨e₂, w₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
    rcases hp₁ with ⟨he₁A, hw₁⟩
    rcases hp₂ with ⟨he₂A, hw₂⟩
    dsimp only at heq
    have hw₁not : w₁ ∉ e₁.toFinset := fun h ↦
      G.loopless.irrefl w₁ (mem_commonNeighborsFinset.mp hw₁ w₁ h)
    have hw₂not : w₂ ∉ e₂.toFinset := fun h ↦
      G.loopless.irrefl w₂ (mem_commonNeighborsFinset.mp hw₂ w₂ h)
    have hcard₁ : #e₁.toFinset = 2 :=
      Sym2.card_toFinset_of_not_isDiag e₁
        (G.not_isDiag_of_mem_edgeSet (hA.1 (Finset.mem_coe.mpr he₁A)))
    have hcard₂ : #e₂.toFinset = 2 :=
      Sym2.card_toFinset_of_not_isDiag e₂
        (G.not_isDiag_of_mem_edgeSet (hA.1 (Finset.mem_coe.mpr he₂A)))
    have hcard_ins : #(insert w₁ e₁.toFinset) = 3 := by
      rw [Finset.card_insert_of_notMem hw₁not, hcard₁]
    have hsub₁ : e₁.toFinset ⊆ insert w₁ e₁.toFinset := Finset.subset_insert w₁ _
    have hsub₂ : e₂.toFinset ⊆ insert w₁ e₁.toFinset :=
      heq ▸ Finset.subset_insert w₂ _
    have hunion : #(e₁.toFinset ∪ e₂.toFinset) ≤ 3 :=
      hcard_ins ▸ Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
    have hinter_pos : 0 < #(e₁.toFinset ∩ e₂.toFinset) := by
      have hinc := Finset.card_inter_add_card_union e₁.toFinset e₂.toFinset
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hinter_pos
    rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_toFinset] at hx
    have he_eq : e₁ = e₂ :=
      hA.eq_of_mem (Finset.mem_coe.mpr he₁A) (Finset.mem_coe.mpr he₂A) hx.1 hx.2
    subst he_eq
    have hw_eq : w₁ = w₂ := by
      have hmem : w₁ ∈ insert w₂ e₁.toFinset := heq ▸ Finset.mem_insert_self w₁ _
      exact (Finset.mem_insert.mp hmem).resolve_right hw₁not
    subst hw_eq
    rfl

/-- For any matching `A` in a finite simple graph `G`, twice the number of triangles of `G` is
at most the sum of edge values over the non-matching edges `G.edgeFinset \ A`. -/
theorem two_mul_triangles_le_sum_edgeValue_compl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset (Sym2 V)}
    (hA : G.IsMatchingSet (A : Set (Sym2 V))) :
    2 * #(G.cliqueFinset 3) ≤ ∑ e ∈ G.edgeFinset \ A, edgeValue G e := by
  have hsub : A ⊆ G.edgeFinset := fun e he ↦ G.mem_edgeFinset.mpr (hA.1 (Finset.mem_coe.mpr he))
  have hsplit : ∑ e ∈ G.edgeFinset \ A, edgeValue G e + ∑ e ∈ A, edgeValue G e =
      ∑ e ∈ G.edgeFinset, edgeValue G e :=
    Finset.sum_sdiff hsub
  have hhand : ∑ e ∈ G.edgeFinset, edgeValue G e = 3 * #(G.cliqueFinset 3) :=
    sum_edgeValue_eq_three_mul_card_cliqueFinset_three G
  have hmatch : ∑ e ∈ A, edgeValue G e ≤ #(G.cliqueFinset 3) :=
    sum_edgeValue_mem_matching_le_triangles hA
  omega

/-- The `3`-page book graph `SimpleGraph.bookGraph 3` is `K_4`-free. -/
theorem bookGraph_three_cliqueFree_four : (bookGraph 3).CliqueFree 4 := by
  intro t ht
  let tL := t.filter fun x : Fin 2 ⊕ Fin 3 ↦ x.isLeft
  let tR := t.filter fun x : Fin 2 ⊕ Fin 3 ↦ x.isRight
  have htL_sub : tL ⊆ {Sum.inl 0, Sum.inl 1} := by
    rintro (u | u) hu
    · rw [Finset.mem_filter] at hu
      fin_cases u <;> simp
    · rw [Finset.mem_filter] at hu
      simp at hu
  have htL_le : #tL ≤ 2 := (Finset.card_le_card htL_sub).trans (Finset.card_le_two)
  have hsplit : #tL + #tR = #t := by
    have htr : tR = t.filter (fun x : Fin 2 ⊕ Fin 3 ↦ ¬ x.isLeft) := by
      ext (u | u) <;> simp [tR]
    rw [htr]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun x : Fin 2 ⊕ Fin 3 ↦ x.isLeft)
  have htR_ge : 2 ≤ #tR := by
    rw [ht.card_eq] at hsplit
    omega
  obtain ⟨x, hxR, y, hyR, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #tR)
  rw [Finset.mem_filter] at hxR hyR
  rcases x with a | a <;> rcases y with b | b
  · simp at hxR
  · simp at hxR
  · simp at hyR
  · have hadj := ht.isClique hxR.1 hyR.1 hxy
    simp at hadj

/-- The spine pair `s(Sum.inl 0, Sum.inl 1)` is an edge of `SimpleGraph.bookGraph 3`. -/
theorem bookGraph_three_spine_mem_edgeFinset :
    s(Sum.inl 0, Sum.inl 1) ∈ (bookGraph 3).edgeFinset :=
  (bookGraph 3).mem_edgeFinset.mpr ((bookGraph_adj_inl (k := 3)).mpr (by decide))

/-- The spine edge `s(Sum.inl 0, Sum.inl 1)` of `SimpleGraph.bookGraph 3` has edge value `3`. -/
theorem bookGraph_three_edgeValue_spine :
    edgeValue (bookGraph 3) s(Sum.inl 0, Sum.inl 1) = 3 := by
  rw [edgeValue_mk]
  have hcommon :
      (bookGraph 3).neighborFinset (.inl 0) ∩ (bookGraph 3).neighborFinset (.inl 1) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (u | u)
    · fin_cases u <;> simp
    · simp
  rw [hcommon, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every matching of `SimpleGraph.bookGraph 3` has cardinality at most `2`. -/
theorem card_le_two_of_isMatchingSet_bookGraph_three
    {A : Finset (Sym2 (Fin 2 ⊕ Fin 3))}
    (hA : (bookGraph 3).IsMatchingSet (A : Set (Sym2 (Fin 2 ⊕ Fin 3)))) :
    A.card ≤ 2 := by
  let f : Sym2 (Fin 2 ⊕ Fin 3) → Fin 2 := fun e ↦ if Sum.inl 0 ∈ e then 0 else 1
  have hmem_spine : ∀ e ∈ A, Sum.inl (f e) ∈ e := by
    intro e he
    have heG : e ∈ (bookGraph 3).edgeSet := hA.1 (Finset.mem_coe.mpr he)
    induction e using Sym2.ind with | _ x y =>
    have hadj : (bookGraph 3).Adj x y := (bookGraph 3).mem_edgeSet.mp heG
    dsimp only [f]
    split_ifs with h0
    · exact h0
    · rcases x with a | a <;> rcases y with b | b
      · fin_cases a
        · exact False.elim (h0 (Sym2.mem_mk_left _ _))
        · exact Sym2.mem_mk_left _ _
      · fin_cases a
        · exact False.elim (h0 (Sym2.mem_mk_left _ _))
        · exact Sym2.mem_mk_left _ _
      · fin_cases b
        · exact False.elim (h0 (Sym2.mem_mk_right _ _))
        · exact Sym2.mem_mk_right _ _
      · exact False.elim (bookGraph_adj_inr.mp hadj)
  have hcard := Finset.card_le_card_of_injOn f (fun e _ ↦ Finset.mem_univ (f e))
    (fun e₁ he₁ e₂ he₂ heq ↦ by
      have h1 : Sum.inl (f e₁) ∈ e₁ := hmem_spine e₁ (Finset.mem_coe.mp he₁)
      have h2 : Sum.inl (f e₁) ∈ e₂ := heq ▸ hmem_spine e₂ (Finset.mem_coe.mp he₂)
      exact hA.eq_of_mem (Finset.mem_coe.mp he₁) (Finset.mem_coe.mp he₂) h1 h2)
  simpa using hcard

/-- The maximum matching size of `SimpleGraph.bookGraph 3` is `2`. -/
theorem bookGraph_three_maxMatchingSize_eq_two : (bookGraph 3).maxMatchingSize = 2 := by
  refine le_antisymm ?_ ?_
  · exact maxMatchingSize_le_iff.mpr fun M hM ↦ card_le_two_of_isMatchingSet_bookGraph_three hM
  · let M : Finset (Sym2 (Fin 2 ⊕ Fin 3)) :=
      {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 1)}
    have hM : (bookGraph 3).IsMatchingSet (M : Set (Sym2 (Fin 2 ⊕ Fin 3))) := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl
        · exact bookGraph_adj_inl_inr (0 : Fin 2) (0 : Fin 3)
        · exact bookGraph_adj_inl_inr (1 : Fin 2) (1 : Fin 3)
      · intro e₁ he₁ e₂ he₂ hne
        simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact hne rfl
        · simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> simp at h
        · simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> simp at h
        · exact hne rfl
    have hcard : M.card = 2 := by
      refine Finset.card_pair ?_
      intro h
      have hmem : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ∈ s(Sum.inl 1, Sum.inr 1) := by
        rw [← h]
        exact Sym2.mem_mk_left _ _
      simp at hmem
    calc 2 = M.card := hcard.symm
      _ ≤ (bookGraph 3).maxMatchingSize := hM.card_le_maxMatchingSize

/-- Counterexample refuting the source inequality `val_G(e) ≤ |A|` on `SimpleGraph.bookGraph 3`:
for every matching `A` of `SimpleGraph.bookGraph 3`, the spine edge value `3` exceeds `A.card`. -/
theorem not_bookGraph_three_edgeValue_le_matching_card
    {A : Finset (Sym2 (Fin 2 ⊕ Fin 3))}
    (hA : (bookGraph 3).IsMatchingSet (A : Set (Sym2 (Fin 2 ⊕ Fin 3)))) :
    ¬ (edgeValue (bookGraph 3) s(Sum.inl 0, Sum.inl 1) ≤ A.card) := by
  rw [bookGraph_three_edgeValue_spine]
  have hle : A.card ≤ 2 := card_le_two_of_isMatchingSet_bookGraph_three hA
  omega

/-- In a `K_4`-free graph `G`, the common neighborhood `G.commonNeighbors u v` of any two adjacent
vertices `u` and `v` is an independent set of vertices. -/
theorem isIndepSet_commonNeighbors_of_cliqueFree_four {G : SimpleGraph V}
    (hG : G.CliqueFree 4) {u v : V} (huv : G.Adj u v) :
    G.IsIndepSet (G.commonNeighbors u v) := by
  classical
  intro x hx y hy hxy hadj
  rw [mem_commonNeighbors] at hx hy
  have h1 : G.IsNClique 2 {x, y} := by
    rw [isNClique_iff, Finset.coe_pair, isClique_pair, Finset.card_pair hxy]
    exact ⟨fun _ ↦ hadj, rfl⟩
  have h2 : G.IsNClique 3 (insert v {x, y}) :=
    h1.insert fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx.2
      · rw [Finset.mem_singleton.mp hz]
        exact hy.2
  have h3 : G.IsNClique 4 (insert u (insert v {x, y})) :=
    h2.insert fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact huv
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx.1
        · rw [Finset.mem_singleton.mp hz]
          exact hy.1
  exact hG _ h3

/-- Repaired upper bound for the edge value in a finite `K_4`-free graph `G`: for any edge
`G.Adj u v`, `edgeValue G s(u, v) ≤ G.indepNum`. -/
theorem edgeValue_le_indepNum_of_cliqueFree_four [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    {u v : V} (huv : G.Adj u v) :
    edgeValue G s(u, v) ≤ G.indepNum := by
  rw [edgeValue_mk]
  have hind : G.IsIndepSet ((G.neighborFinset u ∩ G.neighborFinset v : Finset V) : Set V) := by
    have hcoe : ((G.neighborFinset u ∩ G.neighborFinset v : Finset V) : Set V) =
        G.commonNeighbors u v := by
      ext w
      simp [mem_commonNeighbors]
    rw [hcoe]
    exact isIndepSet_commonNeighbors_of_cliqueFree_four hG huv
  exact hind.card_le_indepNum

/-- In any finite simple graph `G`, every edge `e ∈ G.edgeFinset` satisfies
`2 * edgeValue G e + 1 ≤ #G.edgeFinset`. -/
theorem two_mul_edgeValue_add_one_le_card_edgeFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    2 * edgeValue G e + 1 ≤ #G.edgeFinset := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeFinset.mp he
  have hne : u ≠ v := huv.ne
  let S := (G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (Finset.univ : Finset Bool)
  have hcardS : #S = 2 * edgeValue G s(u, v) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, edgeValue_mk, mul_comm]
  let f : V × Bool → Sym2 V := fun ⟨w, b⟩ ↦ if b then s(u, w) else s(v, w)
  have hle : #S ≤ #(G.edgeFinset.erase s(u, v)) := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨w, b⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter, G.mem_neighborFinset,
        G.mem_neighborFinset] at hp
      rcases hp with ⟨⟨huw, hvw⟩, -⟩
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, ?_⟩)
      · cases b
        · simp only [f]
          intro h
          rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hw⟩
          · exact hne hvu.symm
          · exact huw.ne hw.symm
        · simp only [f]
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨huv', _⟩
          · exact hvw.ne hw.symm
          · exact hne huv'
      · cases b
        · dsimp only [f]
          simpa only [Bool.false_eq_true, ↓reduceIte, G.mem_edgeFinset, G.mem_edgeSet] using hvw
        · dsimp only [f]
          simpa only [↓reduceIte, G.mem_edgeFinset, G.mem_edgeSet] using huw
    · rintro ⟨w₁, b₁⟩ hp₁ ⟨w₂, b₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter, G.mem_neighborFinset,
        G.mem_neighborFinset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨huw₁, hvw₁⟩, -⟩
      rcases hp₂ with ⟨⟨huw₂, hvw₂⟩, -⟩
      dsimp only [f] at heq
      cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hwv⟩
        · rfl
        · exact (hvw₁.ne hwv.symm).elim
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hvw', _⟩
        · exact (hne hvu.symm).elim
        · exact (hvw₂.ne hvw').elim
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨huv', _⟩ | ⟨huw', _⟩
        · exact (hne huv').elim
        · exact (huw₂.ne huw').elim
      · simp only [↓reduceIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hwu⟩
        · rfl
        · exact (huw₁.ne hwu.symm).elim
  rw [Finset.card_erase_of_mem he] at hle
  have hpos : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨s(u, v), he⟩
  omega

private lemma card_edgeFinset_induce_erase_add_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #((G.induce (Finset.univ.erase v : Set V)).edgeFinset) + G.degree v = #G.edgeFinset := by
  have hpart : #{e ∈ G.edgeFinset | v ∈ e} + #{e ∈ G.edgeFinset | v ∉ e} = #G.edgeFinset :=
    Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (fun e : Sym2 V ↦ v ∈ e)
  have hnot : #{e ∈ G.edgeFinset | v ∉ e} =
      #((G.induce (Finset.univ.erase v : Set V)).edgeFinset) := by
    rw [← G.card_filter_edgeFinset_toFinset_subset (Finset.univ.erase v)]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.subset_iff, Sym2.mem_toFinset, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun ⟨he, hv⟩ ↦ ⟨he, fun x hx hxv ↦ hv (hxv ▸ hx)⟩,
      fun ⟨he, hsub⟩ ↦ ⟨he, fun hv ↦ hsub hv rfl⟩⟩
  have hmem : #{e ∈ G.edgeFinset | v ∈ e} = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_
    · intro w hw
      rw [G.mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hw, Sym2.mem_mk_left v w⟩
    · intro w₁ hw₁ _ _ heq
      rw [G.mem_neighborFinset] at hw₁
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hwv⟩
      · rfl
      · exact (hw₁.ne hwv.symm).elim
    · intro e he
      rw [Finset.mem_filter, G.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset v b).mpr he.1, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset v a).mpr he.1.symm, Sym2.eq_swap⟩
  omega

private lemma card_cliqueFinset_three_induce_erase_add_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #((G.induce (Finset.univ.erase v : Set V)).cliqueFinset 3) +
        #((G.cliqueFinset 3).filter fun T ↦ v ∈ T) =
      #(G.cliqueFinset 3) := by
  have hpart : #((G.cliqueFinset 3).filter fun T ↦ v ∈ T) +
      #((G.cliqueFinset 3).filter fun T ↦ v ∉ T) = #(G.cliqueFinset 3) :=
    Finset.card_filter_add_card_filter_not (s := G.cliqueFinset 3) (fun T : Finset V ↦ v ∈ T)
  have hbij : #((G.induce (Finset.univ.erase v : Set V)).cliqueFinset 3) =
      #((G.cliqueFinset 3).filter fun T ↦ v ∉ T) := by
    refine Finset.card_bij (fun T _ ↦ T.map (.subtype (· ∈ (Finset.univ.erase v : Set V))))
      ?_ ?_ ?_
    · intro T hT
      rw [mem_cliqueFinset_iff, isNClique_induce_iff] at hT
      refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hT, ?_⟩
      intro hmem
      obtain ⟨x, -, hxv⟩ := Finset.mem_map.mp hmem
      have hne := (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1
      exact hne hxv
    · intro T₁ _ T₂ _ h
      exact Finset.map_injective (.subtype (· ∈ (Finset.univ.erase v : Set V))) h
    · intro T hT
      rw [Finset.mem_filter, mem_cliqueFinset_iff] at hT
      have hsub : ∀ x ∈ T, x ∈ (Finset.univ.erase v : Set V) := fun x hx ↦
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hxv ↦ hT.2 (hxv ▸ hx), Finset.mem_univ x⟩)
      let T' : Finset (Finset.univ.erase v : Set V) :=
        T.subtype (· ∈ (Finset.univ.erase v : Set V))
      have hmap : T'.map (.subtype (· ∈ (Finset.univ.erase v : Set V))) = T := by
        rw [Finset.subtype_map]
        exact Finset.filter_eq_self.mpr hsub
      refine ⟨T', mem_cliqueFinset_iff.mpr ((isNClique_induce_iff _ T' 3).mpr ?_), hmap⟩
      rw [hmap]
      exact hT.1
  omega

private lemma card_filter_cliqueFinset_three_le_edgeFinset_erase [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #((G.cliqueFinset 3).filter fun T ↦ v ∈ T) ≤
      #((G.induce (Finset.univ.erase v : Set V)).edgeFinset) := by
  let G' := G.induce (Finset.univ.erase v : Set V)
  rw [← card_cliqueFinset_two_eq_card_edgeFinset G']
  refine Finset.card_le_card_of_injOn
    (fun T ↦ (T.erase v).subtype (· ∈ (Finset.univ.erase v : Set V))) ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter, mem_cliqueFinset_iff] at hT
    have her : G.IsNClique 2 (T.erase v) := by
      simpa using hT.1.erase_of_mem hT.2
    have hsub : ∀ x ∈ T.erase v, x ∈ (Finset.univ.erase v : Set V) := fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩)
    have hmap :
        ((T.erase v).subtype (· ∈ (Finset.univ.erase v : Set V))).map
          (.subtype (· ∈ (Finset.univ.erase v : Set V))) = T.erase v := by
      rw [Finset.subtype_map]
      exact Finset.filter_eq_self.mpr hsub
    refine Finset.mem_coe.mpr (mem_cliqueFinset_iff.mpr ((isNClique_induce_iff _ _ 2).mpr ?_))
    rw [hmap]
    exact her
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
    have hsub₁ : ∀ x ∈ T₁.erase v, x ∈ (Finset.univ.erase v : Set V) := fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩)
    have hsub₂ : ∀ x ∈ T₂.erase v, x ∈ (Finset.univ.erase v : Set V) := fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩)
    have hmap := congrArg (Finset.map (.subtype (· ∈ (Finset.univ.erase v : Set V)))) heq
    rw [Finset.subtype_map, Finset.filter_eq_self.mpr hsub₁,
      Finset.subtype_map, Finset.filter_eq_self.mpr hsub₂] at hmap
    rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, hmap]

private lemma card_filter_cliqueFinset_three_le_degree_choose_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #((G.cliqueFinset 3).filter fun T ↦ v ∈ T) ≤ (G.degree v).choose 2 := by
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_powersetCard 2 (G.neighborFinset v)]
  refine Finset.card_le_card_of_injOn (fun T ↦ T.erase v) ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter, mem_cliqueFinset_iff] at hT
    refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
    · intro w hw
      rw [G.mem_neighborFinset]
      exact hT.1.isClique hT.2 (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    · rw [Finset.card_erase_of_mem hT.2, hT.1.card_eq]
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
    dsimp only at heq
    rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]

private lemma eight_mul_card_cliqueFinset_three_le_sq_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 8 * #(G.cliqueFinset 3) ≤ #G.edgeFinset ^ 2 := by
  induction n with
  | zero =>
    intro V _ _ G _ hcard
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hempty : G.cliqueFinset 3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      have hne : T.Nonempty :=
        Finset.card_pos.mp (by rw [(mem_cliqueFinset_iff.mp hT).card_eq]; omega)
      obtain ⟨x, _⟩ := hne
      exact hV.false x
    rw [hempty, Finset.card_empty]
    simp
  | succ n ih =>
    intro V _ _ G _ hcard
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    let s : Finset V := Finset.univ.erase v
    let G' := G.induce (s : Set V)
    have hcard' : Fintype.card (s : Set V) = n := by
      simp [s, hcard]
    have hIH : 8 * #(G'.cliqueFinset 3) ≤ #G'.edgeFinset ^ 2 := ih G' hcard'
    have hm : #G'.edgeFinset + G.degree v = #G.edgeFinset :=
      card_edgeFinset_induce_erase_add_degree G v
    have ht : #(G'.cliqueFinset 3) + #((G.cliqueFinset 3).filter fun T ↦ v ∈ T) =
        #(G.cliqueFinset 3) :=
      card_cliqueFinset_three_induce_erase_add_filter G v
    have htv1 : #((G.cliqueFinset 3).filter fun T ↦ v ∈ T) ≤ #G'.edgeFinset :=
      card_filter_cliqueFinset_three_le_edgeFinset_erase G v
    have htv2 : #((G.cliqueFinset 3).filter fun T ↦ v ∈ T) ≤ (G.degree v).choose 2 :=
      card_filter_cliqueFinset_three_le_degree_choose_two G v
    set tv := #((G.cliqueFinset 3).filter fun T ↦ v ∈ T)
    set d := G.degree v
    set m' := #G'.edgeFinset
    have hstep : 8 * tv ≤ 2 * d * m' + d ^ 2 := by
      by_cases hd4 : 4 ≤ d
      · nlinarith
      · have h0 : (0 : ℕ).choose 2 = 0 := rfl
        have h1 : (1 : ℕ).choose 2 = 0 := rfl
        have h2 : (2 : ℕ).choose 2 = 1 := rfl
        have h3 : (3 : ℕ).choose 2 = 3 := rfl
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with hd | hd | hd | hd
        · rw [hd, h0] at htv2; rw [hd]; nlinarith
        · rw [hd, h1] at htv2; rw [hd]; nlinarith
        · rw [hd, h2] at htv2; rw [hd]; nlinarith
        · rw [hd, h3] at htv2; rw [hd]; nlinarith
    nlinarith

/-- Unconditional Edge Mantel inequality in natural numbers: in any finite simple graph `G`,
eight times the number of triangles is at most `#G.edgeFinset ^ 2`. -/
theorem eight_mul_card_cliqueFinset_three_le_sq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * #(G.cliqueFinset 3) ≤ #G.edgeFinset ^ 2 :=
  eight_mul_card_cliqueFinset_three_le_sq_aux (Fintype.card V) G rfl

/-- Natural-number division form of Edge Mantel's theorem: in any finite simple graph `G`,
`#(G.cliqueFinset 3) ≤ #G.edgeFinset ^ 2 / 8`. -/
theorem card_cliqueFinset_three_le_sq_div_eight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 3) ≤ #G.edgeFinset ^ 2 / 8 := by
  refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
  rw [mul_comm]
  exact eight_mul_card_cliqueFinset_three_le_sq G

/-- Edge Mantel's theorem (valid unconditionally for all finite simple graphs `G` without needing
`K_4`-freeness): `(#(G.cliqueFinset 3) : ℝ) ≤ (#G.edgeFinset : ℝ) ^ 2 / 8`. -/
theorem edge_mantel [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#(G.cliqueFinset 3) : ℝ) ≤ (#G.edgeFinset : ℝ) ^ 2 / 8 := by
  have hnat : (8 * #(G.cliqueFinset 3) : ℝ) ≤ (#G.edgeFinset : ℝ) ^ 2 := by
    exact_mod_cast eight_mul_card_cliqueFinset_three_le_sq G
  linarith

end EdgeMantel

section CliqueMantel

variable {V : Type*}

private lemma card_cliqueFinset_one_eq_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 1) = Fintype.card V := by
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun v _ ↦ ({v} : Finset V))
    (fun v _ ↦ mem_cliqueFinset_iff.mpr (isNClique_singleton.mpr rfl))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun q hq ↦ ?_)
  obtain ⟨v, rfl⟩ := isNClique_one.mp (mem_cliqueFinset_iff.mp hq)
  exact ⟨v, Finset.mem_univ v, rfl⟩

/-- In any finite simple graph `G`, for `1 ≤ k` and any `k`-clique `q ∈ G.cliqueFinset k`,
`k * cliqueValue G q + 1 ≤ #(G.cliqueFinset k)`. -/
theorem mul_cliqueValue_le_card_cliqueFinset_sub_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {q : Finset V} (hq : q ∈ G.cliqueFinset k) :
    k * cliqueValue G q + 1 ≤ #(G.cliqueFinset k) := by
  have hqn : G.IsNClique k q := mem_cliqueFinset_iff.mp hq
  have hprod : #(q ×ˢ commonNeighborsFinset G q) = k * cliqueValue G q := by
    rw [Finset.card_product, hqn.card_eq, cliqueValue_def]
  have hle : #(q ×ˢ commonNeighborsFinset G q) ≤ #((G.cliqueFinset k).erase q) := by
    refine Finset.card_le_card_of_injOn (fun p ↦ insert p.2 (q.erase p.1)) ?_ ?_
    · rintro ⟨v, w⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, mem_commonNeighborsFinset] at hp
      rcases hp with ⟨hvq, hw⟩
      have hw_not_q : w ∉ q := fun hwq ↦ G.loopless.irrefl w (hw w hwq)
      have her : G.IsNClique (k - 1) (q.erase v) := hqn.erase_of_mem hvq
      have hins : G.IsNClique k (insert w (q.erase v)) := by
        simpa only [Nat.sub_add_cancel hk] using
          her.insert fun u hu ↦ (hw u (Finset.mem_of_mem_erase hu)).symm
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, mem_cliqueFinset_iff.mpr hins⟩)
      intro heq
      have hw_mem : w ∈ q := heq ▸ Finset.mem_insert_self w (q.erase v)
      exact hw_not_q hw_mem
    · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, mem_commonNeighborsFinset] at hp₁ hp₂
      rcases hp₁ with ⟨hv₁q, hw₁⟩
      rcases hp₂ with ⟨hv₂q, hw₂⟩
      dsimp only at heq
      have hw₁_not_q : w₁ ∉ q := fun h ↦ G.loopless.irrefl w₁ (hw₁ w₁ h)
      have hw₁_not_er₂ : w₁ ∉ q.erase v₂ := fun h ↦ hw₁_not_q (Finset.mem_of_mem_erase h)
      have hw_eq : w₁ = w₂ := by
        have hmem : w₁ ∈ insert w₂ (q.erase v₂) := heq ▸ Finset.mem_insert_self w₁ (q.erase v₁)
        exact (Finset.mem_insert.mp hmem).resolve_right hw₁_not_er₂
      subst hw_eq
      have hw₁_not_er₁ : w₁ ∉ q.erase v₁ := fun h ↦ hw₁_not_q (Finset.mem_of_mem_erase h)
      have her_eq : q.erase v₁ = q.erase v₂ := by
        have h := congrArg (fun s : Finset V ↦ s.erase w₁) heq
        simpa only [Finset.erase_insert hw₁_not_er₁, Finset.erase_insert hw₁_not_er₂] using h
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        have hmem : v₁ ∈ q.erase v₁ := her_eq.symm ▸ Finset.mem_erase.mpr ⟨hne, hv₁q⟩
        exact Finset.notMem_erase v₁ q hmem
      subst hv_eq
      rfl
  rw [Finset.card_erase_of_mem hq] at hle
  have hpos : 1 ≤ #(G.cliqueFinset k) := Finset.card_pos.mpr ⟨q, hq⟩
  omega

/-- For any finite simple graph `G` and `1 ≤ k`,
`k * (k + 1) * #(G.cliqueFinset (k + 1)) ≤ #(G.cliqueFinset k) ^ 2`. -/
theorem mul_card_cliqueFinset_succ_le_sq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    k * (k + 1) * #(G.cliqueFinset (k + 1)) ≤ #(G.cliqueFinset k) ^ 2 := by
  have hhand := sum_cliqueValue_eq_mul_card_cliqueFinset G k
  calc
    k * (k + 1) * #(G.cliqueFinset (k + 1))
        = k * ((k + 1) * #(G.cliqueFinset (k + 1))) := by ring
    _ = k * ∑ q ∈ G.cliqueFinset k, cliqueValue G q := by rw [hhand]
    _ = ∑ q ∈ G.cliqueFinset k, k * cliqueValue G q := Finset.mul_sum _ _ _
    _ ≤ ∑ _q ∈ G.cliqueFinset k, #(G.cliqueFinset k) :=
        Finset.sum_le_sum fun q hq ↦ by
          have := mul_cliqueValue_le_card_cliqueFinset_sub_one G hk hq
          omega
    _ = #(G.cliqueFinset k) ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul, sq]

/-- Unconditional Clique Mantel inequality in natural numbers for `3 ≤ ω`:
`4 * (ω - 1) * #(G.cliqueFinset ω) ≤ #(G.cliqueFinset (ω - 1)) ^ 2`. -/
theorem clique_mantel_nat_of_three_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℕ} (hω : 3 ≤ ω) :
    4 * (ω - 1) * #(G.cliqueFinset ω) ≤ #(G.cliqueFinset (ω - 1)) ^ 2 := by
  rcases eq_or_lt_of_le hω with rfl | h4
  · simpa [card_cliqueFinset_two_eq_card_edgeFinset] using
      eight_mul_card_cliqueFinset_three_le_sq G
  · have hsucc := mul_card_cliqueFinset_succ_le_sq G (by omega : 1 ≤ ω - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ ω)] at hsucc
    have hle : 4 * (ω - 1) ≤ (ω - 1) * ω := by
      rw [mul_comm 4 (ω - 1)]
      exact Nat.mul_le_mul_left (ω - 1) (by omega : 4 ≤ ω)
    exact (Nat.mul_le_mul_right #(G.cliqueFinset ω) hle).trans hsucc

/-- Unconditional real-valued Clique Mantel inequality for `3 ≤ ω`:
`(#(G.cliqueFinset ω) : ℝ) ≤ (1 / ((ω : ℝ) - 1)) * ((#(G.cliqueFinset (ω - 1)) : ℝ) ^ 2 / 4)`. -/
theorem clique_mantel_of_three_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℕ} (hω : 3 ≤ ω) :
    (#(G.cliqueFinset ω) : ℝ) ≤
      (1 / ((ω : ℝ) - 1)) * ((#(G.cliqueFinset (ω - 1)) : ℝ) ^ 2 / 4) := by
  have hnat : ((4 * (ω - 1) * #(G.cliqueFinset ω) : ℕ) : ℝ) ≤
      ((#(G.cliqueFinset (ω - 1)) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast clique_mantel_nat_of_three_le G hω
  push_cast at hnat
  rw [Nat.cast_sub (by omega : 1 ≤ ω), Nat.cast_one] at hnat
  have hωR : (3 : ℝ) ≤ ω := by exact_mod_cast hω
  have hpos : (0 : ℝ) < (ω : ℝ) - 1 := by linarith
  rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Natural-number Clique Mantel inequality for `2 ≤ ω` in a `K_{ω + 1}`-free graph `G`:
`4 * (ω - 1) * #(G.cliqueFinset ω) ≤ #(G.cliqueFinset (ω - 1)) ^ 2`. -/
theorem clique_mantel_nat [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℕ} (hω : 2 ≤ ω)
    (hG : G.CliqueFree (ω + 1)) :
    4 * (ω - 1) * #(G.cliqueFinset ω) ≤ #(G.cliqueFinset (ω - 1)) ^ 2 := by
  rcases eq_or_lt_of_le hω with rfl | h3
  · have h4 := four_mul_card_edgeFinset_le_sq G hG
    simpa [card_cliqueFinset_one_eq_card, card_cliqueFinset_two_eq_card_edgeFinset] using h4
  · exact clique_mantel_nat_of_three_le G h3

/-- Clique Mantel's theorem: for `2 ≤ ω` and any finite `K_{ω + 1}`-free simple graph `G`,
`(#(G.cliqueFinset ω) : ℝ) ≤ (1 / ((ω : ℝ) - 1)) * ((#(G.cliqueFinset (ω - 1)) : ℝ) ^ 2 / 4)`. -/
theorem clique_mantel [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℕ} (hω : 2 ≤ ω)
    (hG : G.CliqueFree (ω + 1)) :
    (#(G.cliqueFinset ω) : ℝ) ≤
      (1 / ((ω : ℝ) - 1)) * ((#(G.cliqueFinset (ω - 1)) : ℝ) ^ 2 / 4) := by
  have hnat : ((4 * (ω - 1) * #(G.cliqueFinset ω) : ℕ) : ℝ) ≤
      ((#(G.cliqueFinset (ω - 1)) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast clique_mantel_nat G hω hG
  push_cast at hnat
  rw [Nat.cast_sub (by omega : 1 ≤ ω), Nat.cast_one] at hnat
  have hωR : (2 : ℝ) ≤ ω := by exact_mod_cast hω
  have hpos : (0 : ℝ) < (ω : ℝ) - 1 := by linarith
  rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- Specialization of Clique Mantel's theorem at `ω = G.cliqueNum` (for `2 ≤ G.cliqueNum`):
`(#(G.cliqueFinset G.cliqueNum) : ℝ) ≤
  (1 / ((G.cliqueNum : ℝ) - 1)) * ((#(G.cliqueFinset (G.cliqueNum - 1)) : ℝ) ^ 2 / 4)`. -/
theorem clique_mantel_cliqueNum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hω : 2 ≤ G.cliqueNum) :
    (#(G.cliqueFinset G.cliqueNum) : ℝ) ≤
      (1 / ((G.cliqueNum : ℝ) - 1)) * ((#(G.cliqueFinset (G.cliqueNum - 1)) : ℝ) ^ 2 / 4) := by
  have hcf : G.CliqueFree (G.cliqueNum + 1) := fun t ht ↦ by
    have hle := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq] at hle
    omega
  exact clique_mantel G hω hcf

end CliqueMantel

end Papers.arxiv_2206_12306

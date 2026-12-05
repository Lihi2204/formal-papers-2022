module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.PreviousResults

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability

/-!
# Future Directions: Complemented Füredi Stability and Clique/Saturation Constructions

Formalization of the theorem and structural constructions in Section 4 (Future Directions) of
Baumann and Briggs, *A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`, `main.tex`).

## Main declarations

- **Complemented Füredi stability theorem (`\label{furedi}`)**:
  `furedi_edgeAdd_cluster`, `furedi_edgeAdd_cluster_of_indepNum_le`.
- **Extremal $s$-clique construction `(k - t)K_1 + K_{n - k + t}`**:
  `isNKTGraph_bot_sum_top_of_sub`, `card_cliqueFinset_bot_sum_top`.
- **Saturation construction `(k - 2)K_1 + K_{n - k + 2}`**:
  `isInclusionMinimalNKTGraph_bot_sum_top_two`, `card_edgeFinset_bot_sum_top`.

## Source correspondence

Corresponds to `main.tex` Section 4 (lines 740--812):
- `furedi_edgeAdd_cluster` and `furedi_edgeAdd_cluster_of_indepNum_le` ↔ Theorem 4.3
  (`\label{furedi}`, lines 789--791).
- `isNKTGraph_bot_sum_top_of_sub` and `card_cliqueFinset_bot_sum_top` ↔ the construction
  `(k - t)K_1 + K_{n - k + t}` and its `s`-clique count $\binom{n - k + t}{s}$ (lines 761--762).
- `isInclusionMinimalNKTGraph_bot_sum_top_two` and `card_edgeFinset_bot_sum_top` ↔ the
  inclusion-minimal `(n, k, 2)`-graph `(k - 2)K_1 + K_{n - k + 2}` (line 809).
-/

public section

open Finset

namespace Papers.arxiv_2210_08370

open SimpleGraph

/-! ### 1. Complemented Füredi Stability Theorem (`\label{furedi}`) -/

section FurediStability

/-- **Complemented Füredi stability**: if `G` is an `n`-vertex graph without an independent set of
size `r + 1` and `#G.edgeFinset ≤ #(turanGraph n r)ᶜ.edgeFinset + q`, then upon adding at most `q`
additional edges one obtains a supergraph `G'` containing a spanning cluster graph `K` with at most
`r` connected components (cliques). -/
theorem furedi_edgeAdd_cluster {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n r q : ℕ} (hn : Fintype.card V = n)
    (hfree : G.IndepSetFree (r + 1))
    (hedges : #G.edgeFinset ≤ #(turanGraph n r)ᶜ.edgeFinset + q) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj) (K : SimpleGraph V),
      G ≤ G' ∧ #G'.edgeFinset ≤ #G.edgeFinset + q ∧
      K ≤ G' ∧ K.IsClusterGraph ∧ Nat.card K.ConnectedComponent ≤ r := by
  classical
  have hcf : Gᶜ.CliqueFree (r + 1) := (cliqueFree_compl G).mpr hfree
  have hG_compl := card_edgeFinset_compl G
  have hT_compl := card_edgeFinset_compl (turanGraph n r)
  rw [Fintype.card_fin] at hT_compl
  have hG_sum : #Gᶜ.edgeFinset + #G.edgeFinset = n.choose 2 := by
    rw [← hn]; convert hG_compl
  have hT_sum : #(turanGraph n r)ᶜ.edgeFinset + #(turanGraph n r).edgeFinset = n.choose 2 := by
    convert hT_compl
  have hT_le : #(turanGraph (Fintype.card V) r).edgeFinset - q ≤ #Gᶜ.edgeFinset := by
    rw [hn]; omega
  obtain ⟨s, hs_sub, hs_card, ⟨col⟩⟩ :=
    SimpleGraph.exists_deleteEdges_colorable_of_cliqueFree Gᶜ r q hcf hT_le
  let G' : SimpleGraph V := (Gᶜ.deleteEdges (s : Set (Sym2 V)))ᶜ
  have hG_le : G ≤ G' := by
    intro u v huv
    rw [compl_adj]
    refine ⟨G.ne_of_adj huv, fun hdel ↦ ?_⟩
    exact ((deleteEdges_adj.mp hdel).1).2 huv
  have hG'_edges : #G'.edgeFinset ≤ #G.edgeFinset + q := by
    have hsub_compl : Gᶜ.edgeFinset ⊆ (Gᶜ.deleteEdges (s : Set (Sym2 V))).edgeFinset ∪ s := by
      intro e he
      by_cases hes : e ∈ s
      · exact Finset.mem_union_right _ hes
      · refine Finset.mem_union_left _ ?_
        rw [mem_edgeFinset, edgeSet_deleteEdges]
        exact ⟨mem_edgeFinset.mp he, hes⟩
    have hcard_compl :
        #Gᶜ.edgeFinset ≤ #(Gᶜ.deleteEdges (s : Set (Sym2 V))).edgeFinset + #s :=
      (Finset.card_le_card hsub_compl).trans (Finset.card_union_le _ _)
    have hG'_compl := card_edgeFinset_compl G'
    have hG'_eq : G'ᶜ = Gᶜ.deleteEdges (s : Set (Sym2 V)) := compl_compl _
    have hG'_card_eq :
        #(Gᶜ.deleteEdges (s : Set (Sym2 V))).edgeFinset = #G'ᶜ.edgeFinset := by
      simp only [edgeFinset_card, Fintype.card_eq_nat_card, hG'_eq]
    have hG'_sum : #(Gᶜ.deleteEdges (s : Set (Sym2 V))).edgeFinset + #G'.edgeFinset =
        n.choose 2 := by
      rw [hG'_card_eq, ← hn]; convert hG'_compl
    omega
  let K : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ col u = col v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hK_le : K ≤ G' := by
    intro u v ⟨hne, heq⟩
    refine ⟨hne, fun hdel ↦ ?_⟩
    exact col.valid hdel heq
  have hK_clust : K.IsClusterGraph :=
    SimpleGraph.isClusterGraph_iff.mpr fun _ _ _ h1 h2 h13 ↦ ⟨h13, h1.2.trans h2.2⟩
  have hK_comp : Nat.card K.ConnectedComponent ≤ r := by
    let f : K.ConnectedComponent → Fin r :=
      Quot.lift col (by
        intro u v huv
        obtain ⟨p⟩ := huv
        induction p with
        | nil => rfl
        | @cons a b c hab _ ih => exact hab.2.trans ih)
    have hf : Function.Injective f := by
      intro c₁ c₂ heq
      obtain ⟨u, rfl⟩ := c₁.exists_rep
      obtain ⟨v, rfl⟩ := c₂.exists_rep
      change col u = col v at heq
      obtain rfl | huv := eq_or_ne u v
      · rfl
      · exact ConnectedComponent.connectedComponentMk_eq_of_adj ⟨huv, heq⟩
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Nat.card_le_card_of_injective f hf
  exact ⟨G', inferInstance, K, hG_le, hG'_edges, hK_le, hK_clust, hK_comp⟩

/-- Independence-number form of complemented Füredi stability: every `n`-vertex graph `G` with
`G.indepNum ≤ r` and `#G.edgeFinset ≤ #(turanGraph n r)ᶜ.edgeFinset + q` extends by at most `q`
edges to a supergraph containing a spanning cluster graph with at most `r` components. -/
theorem furedi_edgeAdd_cluster_of_indepNum_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n r q : ℕ} (hn : Fintype.card V = n) (hr : G.indepNum ≤ r)
    (hedges : #G.edgeFinset ≤ #(turanGraph n r)ᶜ.edgeFinset + q) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj) (K : SimpleGraph V),
      G ≤ G' ∧ #G'.edgeFinset ≤ #G.edgeFinset + q ∧
      K ≤ G' ∧ K.IsClusterGraph ∧ Nat.card K.ConnectedComponent ≤ r :=
  furedi_edgeAdd_cluster hn ((indepNum_le_iff_indepSetFree G r).mp hr) hedges

end FurediStability

/-! ### 2. Section 4 Constructions: Clique Count and `(n, k, 2)` Saturation -/

section Section4Constructions

/-- For `t ≤ k ≤ n`, the cluster graph `(k - t)K_1 + K_{n - k + t}` is an `(n, k, t)`-graph. -/
theorem isNKTGraph_bot_sum_top_of_sub {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    IsNKTGraph ((⊥ : SimpleGraph (Fin (k - t))) ⊕g (⊤ : SimpleGraph (Fin (n - k + t))))
      n k t := by
  let H := (⊥ : SimpleGraph (Fin (k - t))) ⊕g (⊤ : SimpleGraph (Fin (n - k + t)))
  have hcard : Fintype.card (Fin (k - t) ⊕ Fin (n - k + t)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  refine isNKTGraph_iff.mpr ⟨hcard, fun s hs ↦ ?_⟩
  let sL : Finset (Fin (k - t)) := s.preimage Sum.inl Sum.inl_injective.injOn
  let sR : Finset (Fin (n - k + t)) := s.preimage Sum.inr Sum.inr_injective.injOn
  have hsplit : s = sL.disjSum sR := by ext (v | w) <;> simp [sL, sR]
  have hsL : #sL ≤ k - t := by simpa using sL.card_le_univ
  have hsR : t ≤ #sR := by
    have : #sL + #sR = k := by rw [← Finset.card_disjSum, ← hsplit, hs]
    omega
  obtain ⟨c, hcsR, hccard⟩ := Finset.exists_subset_card_eq hsR
  refine ⟨c.map ⟨Sum.inr, Sum.inr_injective⟩, fun x hx ↦ ?_, ⟨?_, by simp [hccard]⟩⟩
  · rcases Finset.mem_map.mp hx with ⟨w, hw, rfl⟩
    exact Finset.mem_preimage.mp (hcsR hw)
  · rintro _ hx _ hy hne
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, _, rfl⟩
    exact sum_adj_inr.mpr (fun h ↦ hne (congrArg Sum.inr h))

/-- For `2 ≤ s`, the number of `s`-cliques in `aK_1 + K_b` equals `b.choose s`. -/
theorem card_cliqueFinset_bot_sum_top {a b s : ℕ} (hs : 2 ≤ s) :
    #(((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))).cliqueFinset s) = b.choose s := by
  classical
  let G := (⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))
  let f : Finset (Fin b) → Finset (Fin a ⊕ Fin b) :=
    fun c ↦ c.map ⟨Sum.inr, Sum.inr_injective⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    ext x
    have := Finset.ext_iff.mp heq (.inr x)
    simpa [f] using this
  have hrange :
      G.cliqueFinset s = (Finset.powersetCard s (Finset.univ : Finset (Fin b))).image f := by
    ext c
    simp only [mem_cliqueFinset_iff, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · intro hc
      have hnoL : ∀ i : Fin a, Sum.inl i ∉ c := by
        intro i hi
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hc.card_eq ▸ (by omega : 1 < s))
        obtain ⟨x, hx, hne⟩ : ∃ x ∈ c, x ≠ Sum.inl i :=
          if h : u = Sum.inl i then ⟨v, hv, fun h' ↦ huv (h.trans h'.symm)⟩ else ⟨u, hu, h⟩
        have hadj := hc.isClique hi hx hne.symm
        rcases x with j | j
        · simp [G] at hadj
        · simp [G] at hadj
      let cR : Finset (Fin b) := c.preimage Sum.inr Sum.inr_injective.injOn
      refine ⟨cR, ?_, ?_⟩
      · have hmap : cR.map ⟨Sum.inr, Sum.inr_injective⟩ = c := by
          ext (i | j)
          · simp [cR, hnoL i]
          · simp [cR]
        rw [← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩, hmap, hc.card_eq]
      · ext (i | j)
        · simp [f, hnoL i]
        · simp [f, cR]
    · rintro ⟨cR, hcR, rfl⟩
      refine ⟨?_, by simp [f, hcR]⟩
      rintro _ hx _ hy hne
      rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, -, rfl⟩
      exact sum_adj_inr.mpr (fun h ↦ hne (congrArg Sum.inr h))
  rw [hrange, Finset.card_image_of_injective _ hf_inj, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- The edge count of `aK_1 + K_b` equals `b.choose 2`. -/
theorem card_edgeFinset_bot_sum_top (a b : ℕ) :
    #(((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))).edgeFinset) = b.choose 2 := by
  rw [card_edgeFinset_sum, edgeFinset_bot, Finset.card_empty, zero_add,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- For `2 ≤ k ≤ n`, the graph `(k - 2)K_1 + K_{n - k + 2}` is an inclusion-minimal
`(n, k, 2)`-graph. -/
theorem isInclusionMinimalNKTGraph_bot_sum_top_two {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    IsInclusionMinimalNKTGraph
      ((⊥ : SimpleGraph (Fin (k - 2))) ⊕g (⊤ : SimpleGraph (Fin (n - k + 2)))) n k 2 := by
  classical
  let G := (⊥ : SimpleGraph (Fin (k - 2))) ⊕g (⊤ : SimpleGraph (Fin (n - k + 2)))
  refine isInclusionMinimalNKTGraph_iff.mpr ⟨isNKTGraph_bot_sum_top_of_sub hk hkn, ?_⟩
  intro ed hed hdel
  induction ed using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := mem_edgeFinset.mp hed
    rcases x with i | u <;> rcases y with j | v
    · simp [G] at hadj
    · simp [G] at hadj
    · simp [G] at hadj
    · have huv : u ≠ v := (sum_adj_inr.mp hadj).ne
      let S : Finset (Fin (k - 2) ⊕ Fin (n - k + 2)) :=
        (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ {Sum.inr u, Sum.inr v}
      have hdisj : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
          ({Sum.inr u, Sum.inr v} : Finset (Fin (k - 2) ⊕ Fin (n - k + 2))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_map.mp hz1 with ⟨a, -, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq] at hz2
        exact hz2.elim id id
      have hS_card : #S = k := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
          Fintype.card_fin, Finset.card_pair (Sum.inr_injective.ne huv)]
        omega
      have hS_indep : (G.deleteEdges {s(Sum.inr u, Sum.inr v)}).IsIndepSet (S : Set _) := by
        intro a ha b hb hab hadj'
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj'
        simp only [S, Finset.coe_union, Finset.coe_map, Finset.coe_univ, Set.image_univ,
          Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_range,
          Function.Embedding.coeFn_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with ⟨i, rfl⟩ | rfl | rfl <;> rcases hb with ⟨j, rfl⟩ | rfl | rfl
        · exact hab (by simp [G] at hadj')
        · simp [G] at hadj'
        · simp [G] at hadj'
        · simp [G] at hadj'
        · exact hab rfl
        · exact hadj'.2 rfl
        · simp [G] at hadj'
        · exact hadj'.2 Sym2.eq_swap
        · exact hab rfl
      obtain ⟨c, hcs, hc⟩ := (isNKTGraph_iff.mp hdel).2 S hS_card
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (hc.card_eq ▸ (by omega : 1 < 2))
      exact hS_indep (hcs ha) (hcs hb) hab (hc.isClique ha hb hab)

end Section4Constructions

end Papers.arxiv_2210_08370

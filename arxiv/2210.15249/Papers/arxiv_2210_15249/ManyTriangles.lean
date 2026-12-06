module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ademir Hujdurović, Đorđe Mitrović, "Some
   conditions implying stability of graphs", arXiv:2210.15249v1, https://arxiv.org/abs/2210.15249,
   DOI: https://doi.org/10.1002/jgt.23018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Papers.arxiv_2210_15249.Preliminaries
public import Papers.arxiv_2210_15249.TriangleFree

/-!
# Common-Neighbor Stability Criteria, Strongly Regular Graphs, and Johnson Graphs

This module formalizes the common-neighbor stability criterion for graphs whose every edge lies on
a triangle, Surowski's stability theorem and the nontrivial-instability parameter constraint for
strongly regular graphs, and the common-neighbor, bipartiteness, twin, trivial-instability, and
analytic stability theory of Johnson graphs from Ademir Hujdurović and Đorđe Mitrović, *Some
conditions implying stability of graphs* (`arXiv:2210.15249v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_15249.stabilizer_inl_eq_stabilizer_inr_of_isStable`,
  `Papers.arxiv_2210_15249.isStable_of_commonNeighbors_adj_ne_dist_two`,
  `Papers.arxiv_2210_15249.isStable_of_card_commonNeighbors_adj_ne_dist_two`,
  `Papers.arxiv_2210_15249.isStable_of_card_inter_neighborFinset_adj_ne_dist_two`: coincidence
  of vertex stabilizers in `Aut(X.bipartiteDoubleCover)` for stable graphs, and stability of
  finite nontrivial connected twin-free graphs in which every edge lies on a triangle and no pair
  of adjacent vertices has the same number of common neighbors as any pair of vertices at distance
  `2`.
* `Papers.arxiv_2210_15249.isStable_of_isStronglyRegularGraph`,
  `Papers.arxiv_2210_15249.isStable_of_isSRGWith_pos_mu`: Surowski's stability theorem for
  `(n, k, lam, mu)`-strongly regular graphs with `k > mu`, `mu ≠ lam`, and `1 ≤ lam`.
* `Papers.arxiv_2210_15249.lam_eq_mu_and_pos_of_isStronglyRegularGraph_nontriviallyUnstable`,
  `Papers.arxiv_2210_15249.not_isGraphNontriviallyUnstable_of_isStronglyRegularGraph`,
  `Papers.arxiv_2210_15249.lam_eq_mu_and_pos_of_isSRGWith_nontriviallyUnstable`: every
  nontrivially unstable `(n, k, lam, mu)`-strongly regular graph satisfies `lam = mu` and `0 < mu`.
* `Papers.arxiv_2210_15249.johnsonGraphFinComplIso`,
  `Papers.arxiv_2210_15249.connected_johnsonGraph_fin`,
  `Papers.arxiv_2210_15249.diam_johnsonGraph_fin`,
  `Papers.arxiv_2210_15249.johnsonGraph_adj_iff_card_inter_eq_sub`,
  `Papers.arxiv_2210_15249.degree_johnsonGraph`,
  `Papers.arxiv_2210_15249.ncard_commonNeighbors_johnsonGraph_of_adj`,
  `Papers.arxiv_2210_15249.ncard_commonNeighbors_johnsonGraph_fin_of_adj`,
  `Papers.arxiv_2210_15249.ncard_commonNeighbors_johnsonGraph_of_dist_two`,
  `Papers.arxiv_2210_15249.ncard_commonNeighbors_johnsonGraph_fin_of_dist_two`: complement
  isomorphism, connectedness, diameter, intersection-cardinality adjacency criterion, valency, and
  exact common-neighbor counts (`n - 2` for adjacent vertices and `4` for vertices at distance `2`)
  in Johnson graphs.
* `Papers.arxiv_2210_15249.isBipartite_johnsonGraph_iff`,
  `Papers.arxiv_2210_15249.isBipartite_johnsonGraph_of_lt_iff`,
  `Papers.arxiv_2210_15249.isTwinFree_johnsonGraph_iff`,
  `Papers.arxiv_2210_15249.isGraphTriviallyUnstable_johnsonGraph_two_one`,
  `Papers.arxiv_2210_15249.isGraphTriviallyUnstable_johnsonGraph_four_two`,
  `Papers.arxiv_2210_15249.isStable_johnsonGraph_of_not_exceptional`,
  `Papers.arxiv_2210_15249.isStable_johnsonGraph_of_ne_six`: complete characterizations of
  bipartite and twin-admitting Johnson graphs, trivial instability of $J(2, 1)$ and $J(4, 2)$, and
  stability of all Johnson graphs $J(n, k)$ (`1 ≤ k ≤ n`) outside the exceptional parameters
  `(2, 1)`, `(4, 2)`, `(6, 2)`, `(6, 3)`, and `(6, 4)` (including $J(6, 1)$ and $J(6, 5)$).
* `Papers.arxiv_2210_15249.isSRGWith_johnsonGraph_fin_five_two`,
  `Papers.arxiv_2210_15249.isStronglyRegularGraph_johnsonGraph_fin_five_two`,
  `Papers.arxiv_2210_15249.johnsonGraph_fin_five_two_witness`: concrete verification that the
  triangular graph $J(5, 2)$ (`SimpleGraph.johnsonGraph (Fin 5) 2`) is a `(10, 6, 3, 4)`-strongly
  regular graph jointly satisfying every hypothesis of both the common-neighbor stability criterion
  and Surowski's strongly regular stability criterion.

## Source correspondence

* `StabilityConditions2.tex`:
  * Proposition 3.4 (lines 328–330 and 373–380):
    `isStable_of_isStronglyRegularGraph`, `isStable_of_isSRGWith_pos_mu`.
  * Stabilizer coincidence remark (line 332):
    `stabilizer_inl_eq_stabilizer_inr_of_isStable`.
  * Proposition 3.5 (lines 343–369):
    `isStable_of_commonNeighbors_adj_ne_dist_two`,
    `isStable_of_card_commonNeighbors_adj_ne_dist_two`,
    `isStable_of_card_inter_neighborFinset_adj_ne_dist_two`.
  * Definition 3.6 and recall paragraph (lines 385–390):
    `SimpleGraph.johnsonGraph`, `johnsonGraphFinComplIso`, `connected_johnsonGraph_fin`,
    `diam_johnsonGraph_fin`, `johnsonGraph_adj_iff_card_inter_eq_sub`.
  * Theorem 3.7 (lines 391–407, analytic stability and trivial instability parts):
    `ncard_commonNeighbors_johnsonGraph_fin_of_adj`,
    `ncard_commonNeighbors_johnsonGraph_fin_of_dist_two`,
    `isBipartite_johnsonGraph_iff`, `isBipartite_johnsonGraph_of_lt_iff`,
    `isTwinFree_johnsonGraph_iff`, `isGraphTriviallyUnstable_johnsonGraph_two_one`,
    `isGraphTriviallyUnstable_johnsonGraph_four_two`,
    `isStable_johnsonGraph_of_ne_six`, `isStable_johnsonGraph_six_one`,
    `isStable_johnsonGraph_six_five`, `isStable_johnsonGraph_of_not_exceptional`.
  * Proposition 4.3 (lines 464–470):
    `lam_eq_mu_and_pos_of_isStronglyRegularGraph_nontriviallyUnstable`,
    `not_isGraphNontriviallyUnstable_of_isStronglyRegularGraph`,
    `lam_eq_mu_and_pos_of_isSRGWith_nontriviallyUnstable`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2210_15249

/-! ### 1. Common-Neighbor Stability Criterion for Graphs with Many Triangles -/

section CommonNeighborCriterion

private lemma commonNeighbors_pairAut_image {V : Type*} {X : SimpleGraph V}
    {g₁ g₂ : Equiv.Perm V} (hpair : X.IsDoubleCoverPairAut g₁ g₂) (x y : V) :
    X.commonNeighbors (g₁ x) (g₁ y) = g₂ '' X.commonNeighbors x y := by
  have hp := X.isDoubleCoverPairAut_iff.mp hpair
  ext t
  simp only [SimpleGraph.mem_commonNeighbors, Set.mem_image]
  constructor
  · rintro ⟨hxt, hyt⟩
    refine ⟨g₂.symm t, ⟨?_, ?_⟩, g₂.apply_symm_apply t⟩
    · exact (hp x (g₂.symm t)).mp (by rwa [g₂.apply_symm_apply])
    · exact (hp y (g₂.symm t)).mp (by rwa [g₂.apply_symm_apply])
  · rintro ⟨s, ⟨hxs, hys⟩, rfl⟩
    exact ⟨(hp x s).mpr hxs, (hp y s).mpr hys⟩

/-- Every finite nontrivial connected twin-free graph in which every edge lies on a triangle and
no pair of adjacent vertices has the same number of common neighbors as any pair of vertices at
distance `2` is stable. -/
theorem isStable_of_commonNeighbors_adj_ne_dist_two {V : Type*} [Finite V] [Nontrivial V]
    {X : SimpleGraph V} (hconn : X.Connected) (htf : X.IsTwinFree)
    (htri : EveryEdgeInTriangle X)
    (hcn : ∀ ⦃x y z w : V⦄, X.Adj x y → X.dist z w = 2 →
      (X.commonNeighbors x y).ncard ≠ (X.commonNeighbors z w).ncard) :
    X.IsStable := by
  have hnb : ¬ X.IsBipartite := htri.not_isBipartite hconn
  by_contra hns
  obtain ⟨g₁, g₂, hne, hpair⟩ := (X.not_isStable_iff_exists_pairAut hconn hnb).mp hns
  have hp := X.isDoubleCoverPairAut_iff.mp hpair
  refine hne (Equiv.ext fun x ↦ ?_)
  have hsub : g₁ '' X.neighborSet x ⊆ X.neighborSet (g₁ x) := by
    rintro _ ⟨y, hxy, rfl⟩
    rw [SimpleGraph.mem_neighborSet] at hxy ⊢
    obtain ⟨u, hxu, hyu⟩ := everyEdgeInTriangle_iff.mp htri hxy
    have hzu : X.Adj (g₁ x) (g₂ u) := (hp x u).mpr hxu
    have hwu : X.Adj (g₁ y) (g₂ u) := (hp y u).mpr hyu
    have hle2 : X.dist (g₁ x) (g₁ y) ≤ 2 :=
      X.dist_le (.cons hzu (.cons hwu.symm .nil))
    have hne_zw : g₁ x ≠ g₁ y := g₁.injective.ne hxy.ne
    have hne0 : X.dist (g₁ x) (g₁ y) ≠ 0 := fun h0 ↦ hne_zw (hconn.dist_eq_zero_iff.mp h0)
    have hncard_eq : (X.commonNeighbors x y).ncard =
        (X.commonNeighbors (g₁ x) (g₁ y)).ncard := by
      rw [commonNeighbors_pairAut_image hpair x y, Set.ncard_image_of_injective _ g₂.injective]
    have hne2 : X.dist (g₁ x) (g₁ y) ≠ 2 := fun hd2 ↦ hcn hxy hd2 hncard_eq
    exact X.dist_eq_one_iff_adj.mp (by omega)
  have hN₂ : X.neighborSet (g₂ x) = g₁ '' X.neighborSet x := hpair.neighborSet_apply_right x
  have hN₁ : X.neighborSet (g₁ x) = g₂ '' X.neighborSet x := hpair.neighborSet_apply_left x
  have hcard_le : (X.neighborSet (g₁ x)).ncard ≤ (X.neighborSet (g₂ x)).ncard := by
    rw [hN₁, hN₂, Set.ncard_image_of_injective _ g₂.injective,
      Set.ncard_image_of_injective _ g₁.injective]
  have hN_eq : X.neighborSet (g₂ x) = X.neighborSet (g₁ x) :=
    Set.eq_of_subset_of_ncard_le (hN₂ ▸ hsub) hcard_le
  exact (X.isTwinFree_iff.mp htf hN_eq).symm

/-- `Fintype.card` formulation of `isStable_of_commonNeighbors_adj_ne_dist_two` for finite graphs
with decidable adjacency. -/
theorem isStable_of_card_commonNeighbors_adj_ne_dist_two {V : Type*} [Fintype V] [Nontrivial V]
    {X : SimpleGraph V} [DecidableRel X.Adj] (hconn : X.Connected) (htf : X.IsTwinFree)
    (htri : EveryEdgeInTriangle X)
    (hcn : ∀ ⦃x y z w : V⦄, X.Adj x y → X.dist z w = 2 →
      Fintype.card (X.commonNeighbors x y) ≠ Fintype.card (X.commonNeighbors z w)) :
    X.IsStable := by
  refine isStable_of_commonNeighbors_adj_ne_dist_two hconn htf htri fun x y z w hxy hzw ↦ ?_
  simpa only [Set.fintypeCard_eq_ncard] using hcn hxy hzw

/-- `Finset.card` formulation of `isStable_of_commonNeighbors_adj_ne_dist_two` in terms of
`(X.neighborFinset x ∩ X.neighborFinset y).card`. -/
theorem isStable_of_card_inter_neighborFinset_adj_ne_dist_two {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {X : SimpleGraph V} [DecidableRel X.Adj]
    (hconn : X.Connected) (htf : X.IsTwinFree) (htri : EveryEdgeInTriangle X)
    (hcn : ∀ ⦃x y z w : V⦄, X.Adj x y → X.dist z w = 2 →
      (X.neighborFinset x ∩ X.neighborFinset y).card ≠
        (X.neighborFinset z ∩ X.neighborFinset w).card) :
    X.IsStable := by
  have hcoe : ∀ a b : V,
      ((X.neighborFinset a ∩ X.neighborFinset b : Finset V) : Set V) = X.commonNeighbors a b := by
    intro a b
    ext u
    simp [SimpleGraph.mem_commonNeighbors]
  refine isStable_of_commonNeighbors_adj_ne_dist_two hconn htf htri fun x y z w hxy hzw ↦ ?_
  rw [← hcoe x y, ← hcoe z w, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hcn hxy hzw

/-- If `X` is stable, then for every `x : V`, the vertex stabilizers of `.inl x` and `.inr x`
in `Aut(X.bipartiteDoubleCover)` coincide. -/
theorem stabilizer_inl_eq_stabilizer_inr_of_isStable {V : Type*} {X : SimpleGraph V}
    (hstab : X.IsStable) (x : V) (α : X.bipartiteDoubleCover ≃g X.bipartiteDoubleCover) :
    α (.inl x) = .inl x ↔ α (.inr x) = .inr x := by
  obtain ⟨ψ, rfl | rfl⟩ := (X.mem_canonicalDoubleCoverAut_iff α).mp (X.isStable_iff.mp hstab α)
  · change Sum.inl (ψ x) = Sum.inl x ↔ Sum.inr (ψ x) = Sum.inr x
    simp
  · change Sum.inr (ψ x) = Sum.inl x ↔ Sum.inl (ψ x) = Sum.inr x
    simp

end CommonNeighborCriterion

/-! ### 2. Stability and Nontrivial Instability of Strongly Regular Graphs -/

section StronglyRegularStability

private lemma isStable_of_isEmpty {V : Type*} [IsEmpty V] (X : SimpleGraph V) : X.IsStable := by
  refine X.isStable_iff.mpr fun φ ↦ ?_
  have hφ : φ = 1 := RelIso.ext fun x ↦ isEmptyElim x
  exact hφ ▸ one_mem _

/-- **Surowski's stability theorem for strongly regular graphs**: every `(n, k, lam, mu)`-strongly
regular graph satisfying `mu < k`, `mu ≠ lam`, and `1 ≤ lam` is stable. -/
theorem isStable_of_isStronglyRegularGraph {V : Type*} [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] {n k lam mu : ℕ} (hSRG : IsStronglyRegularGraph X n k lam mu)
    (hkm : mu < k) (hml : mu ≠ lam) (hl : 1 ≤ lam) : X.IsStable := by
  obtain ⟨u₀⟩ := hSRG.connected.nonempty
  have hdeg_pos : 0 < (X.neighborFinset u₀).card := by
    rw [X.card_neighborFinset_eq_degree, hSRG.isSRGWith.regular u₀]
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdeg_pos
  have : Nontrivial V := ⟨⟨u₀, v₀, ((X.mem_neighborFinset u₀ v₀).mp hv₀).ne⟩⟩
  have htri : EveryEdgeInTriangle X := by
    rw [everyEdgeInTriangle_iff]
    intro u v huv
    have hpos : 0 < Fintype.card (X.commonNeighbors u v) := by
      rw [hSRG.isSRGWith.of_adj u v huv]
      omega
    obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨w, X.mem_commonNeighbors.mp hw⟩
  refine isStable_of_card_commonNeighbors_adj_ne_dist_two hSRG.connected
    (hSRG.isTwinFree_iff.mpr hkm) htri fun x y z w hxy hzw ↦ ?_
  have hzw_ne : z ≠ w := fun heq ↦ by
    rw [heq, SimpleGraph.dist_self] at hzw
    omega
  have hzw_nadj : ¬ X.Adj z w := fun hadj ↦ by
    have h1 : X.dist z w = 1 := X.dist_eq_one_iff_adj.mpr hadj
    omega
  rw [hSRG.isSRGWith.of_adj x y hxy, hSRG.isSRGWith.of_not_adj hzw_ne hzw_nadj]
  exact hml.symm

/-- Every `SimpleGraph.IsSRGWith X n k lam mu` satisfying `0 < mu`, `mu < k`, `mu ≠ lam`, and
`1 ≤ lam` is stable (deducing connectedness and handling the complete-graph case directly from
`0 < mu`). -/
theorem isStable_of_isSRGWith_pos_mu {V : Type*} [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] {n k lam mu : ℕ} (h : X.IsSRGWith n k lam mu) (hmu : 0 < mu)
    (hkm : mu < k) (hml : mu ≠ lam) (hl : 1 ≤ lam) : X.IsStable := by
  classical
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · exact isStable_of_isEmpty X
  · have hdeg_lt : k < n := by
      rw [← h.regular v₀, ← h.card]
      exact X.degree_lt_card_verts v₀
    by_cases hk_lt : k + 1 < n
    · exact isStable_of_isStronglyRegularGraph
        (isStronglyRegularGraph_of_isSRGWith h hmu hk_lt) hkm hml hl
    · have hk_eq : k + 1 = n := by omega
      have hn3 : 3 ≤ n := by omega
      have htop : X = completeGraph V := by
        ext u v
        constructor
        · exact Adj.ne
        · intro huv
          have hsub : X.neighborFinset u ⊆ ({u}ᶜ : Finset V) := fun w hw ↦
            Finset.mem_compl.mpr <| Finset.notMem_singleton.mpr
              ((X.mem_neighborFinset u w).mp hw).ne'
          have hcard_c : ({u}ᶜ : Finset V).card ≤ (X.neighborFinset u).card := by
            rw [Finset.card_compl, Finset.card_singleton, h.card, X.card_neighborFinset_eq_degree,
              h.regular u]
            omega
          have heq := Finset.eq_of_subset_of_card_le hsub hcard_c
          have hv_mem : v ∈ ({u}ᶜ : Finset V) :=
            Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv.symm)
          exact (X.mem_neighborFinset u v).mp (heq.symm ▸ hv_mem)
      rw [htop]
      by_contra hns
      have hcard2 := not_isStable_completeGraph_iff.mp hns
      rw [h.card] at hcard2
      omega

/-- If an `(n, k, lam, mu)`-strongly regular graph is nontrivially unstable, then
`lam = mu` and `0 < mu`. -/
theorem lam_eq_mu_and_pos_of_isStronglyRegularGraph_nontriviallyUnstable {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {n k lam mu : ℕ}
    (hSRG : IsStronglyRegularGraph X n k lam mu) (hntu : X.IsGraphNontriviallyUnstable) :
    lam = mu ∧ 0 < mu := by
  obtain ⟨hns, _, htf, _⟩ := X.isGraphNontriviallyUnstable_iff.mp hntu
  have hkm : mu < k := hSRG.isTwinFree_iff.mp htf
  rcases Nat.eq_zero_or_pos lam with rfl | hlam
  · exact (hns (isStable_of_isStronglyRegularGraph_zero hSRG hkm)).elim
  · refine ⟨by_contra fun hne ↦ hns ?_, hSRG.mu_pos⟩
    exact isStable_of_isStronglyRegularGraph hSRG hkm (Ne.symm hne) hlam

/-- Any `(n, k, lam, mu)`-strongly regular graph with `lam ≠ mu` is not nontrivially unstable. -/
theorem not_isGraphNontriviallyUnstable_of_isStronglyRegularGraph {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {n k lam mu : ℕ}
    (hSRG : IsStronglyRegularGraph X n k lam mu) (hne : lam ≠ mu) :
    ¬ X.IsGraphNontriviallyUnstable := fun hntu ↦
  hne (lam_eq_mu_and_pos_of_isStronglyRegularGraph_nontriviallyUnstable hSRG hntu).1

/-- Every non-trivially unstable graph satisfying `SimpleGraph.IsSRGWith X n k lam mu` has
`lam = mu` and `0 < mu`. -/
theorem lam_eq_mu_and_pos_of_isSRGWith_nontriviallyUnstable {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {n k lam mu : ℕ}
    (h : X.IsSRGWith n k lam mu) (hntu : X.IsGraphNontriviallyUnstable) :
    lam = mu ∧ 0 < mu := by
  classical
  obtain ⟨hns, hconn, _, hnb⟩ := X.isGraphNontriviallyUnstable_iff.mp hntu
  have hntop : X ≠ ⊤ := by
    intro htop
    by_cases h2 : Fintype.card V = 2
    · let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
      let iso : X ≃g completeGraph (Fin 2) :=
        { toEquiv := e
          map_rel_iff' := fun {a b} ↦ by
            rw [htop, SimpleGraph.top_adj]
            exact e.injective.ne_iff }
      obtain ⟨c⟩ : (completeGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id fun hadj ↦ hadj⟩
      exact hnb ⟨c.comp iso.toHom⟩
    · have hstab : (completeGraph V).IsStable :=
        by_contra fun hns_top ↦ h2 (not_isStable_completeGraph_iff.mp hns_top)
      rw [← SimpleGraph.completeGraph_eq_top] at htop
      exact hns (htop ▸ hstab)
  obtain ⟨u, v, huv_ne, hnadj⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hntop
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hmu : 0 < mu := by
    cases p with
    | nil => exact (huv_ne rfl).elim
    | cons huw q =>
      rename_i w
      cases q with
      | nil => exact (hnadj huw).elim
      | cons hwz q' =>
        rename_i z
        have huz_ne : u ≠ z := by
          rintro rfl
          have hle : X.dist u v ≤ q'.length := X.dist_le q'
          simp only [Walk.length_cons] at hp
          omega
        have hnuz : ¬ X.Adj u z := by
          intro huz
          have hle : X.dist u v ≤ (Walk.cons huz q').length := X.dist_le (Walk.cons huz q')
          simp only [Walk.length_cons] at hp hle
          omega
        have hpos : 0 < Fintype.card (X.commonNeighbors u z) :=
          Fintype.card_pos_iff.mpr ⟨⟨w, X.mem_commonNeighbors.mpr ⟨huw, hwz.symm⟩⟩⟩
        rwa [h.of_not_adj huz_ne hnuz] at hpos
  have hk_lt : k + 1 < n := by
    have hsub : insert u (insert v (X.neighborFinset u)) ⊆ Finset.univ := Finset.subset_univ _
    have hu_nmem : u ∉ insert v (X.neighborFinset u) := by
      simp [huv_ne]
    have hv_nmem : v ∉ X.neighborFinset u := fun hv ↦ hnadj ((X.mem_neighborFinset u v).mp hv)
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_insert_of_notMem hv_nmem,
      X.card_neighborFinset_eq_degree, h.regular u, Finset.card_univ, h.card] at hcard_le
    omega
  exact lam_eq_mu_and_pos_of_isStronglyRegularGraph_nontriviallyUnstable
    (isStronglyRegularGraph_of_isSRGWith h hmu hk_lt) hntu

end StronglyRegularStability

/-! ### 3. Johnson Graph Common-Neighbor Counts, Twins, Bipartiteness, and Stability -/

section JohnsonGraphs

/-- Complement graph isomorphism `johnsonGraph (Fin n) k ≃g johnsonGraph (Fin n) (n - k)` for
`k ≤ n`. -/
def johnsonGraphFinComplIso {n k : ℕ} (hk : k ≤ n) :
    johnsonGraph (Fin n) k ≃g johnsonGraph (Fin n) (n - k) where
  toFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
  invFun t := ⟨t.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.2]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv t := Subtype.ext (compl_compl t.1)
  map_rel_iff' {s t} := by
    have hk' : k ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
    have h := (johnsonGraphComplIso hk').map_rel_iff (a := s) (b := t)
    change (s.1ᶜ ∩ t.1ᶜ).card + 1 = Fintype.card (Fin n) - k ↔ (s.1 ∩ t.1).card + 1 = k at h
    rwa [Fintype.card_fin] at h

/-- Underlying subset of the image under `johnsonGraphFinComplIso`. -/
@[simp, grind =]
theorem johnsonGraphFinComplIso_apply_val {n k : ℕ} (hk : k ≤ n)
    (s : {s : Finset (Fin n) // s.card = k}) :
    (johnsonGraphFinComplIso hk s).1 = s.1ᶜ := by rfl

/-- Underlying subset of the inverse image under `johnsonGraphFinComplIso`. -/
@[simp, grind =]
theorem johnsonGraphFinComplIso_symm_apply_val {n k : ℕ} (hk : k ≤ n)
    (t : {t : Finset (Fin n) // t.card = n - k}) :
    ((johnsonGraphFinComplIso hk).symm t).1 = t.1ᶜ := by rfl

/-- For `k ≤ n`, the Johnson graph `johnsonGraph (Fin n) k` is connected. -/
theorem connected_johnsonGraph_fin {n k : ℕ} (hk : k ≤ n) :
    (johnsonGraph (Fin n) k).Connected :=
  connected_johnsonGraph (by rwa [Fintype.card_fin])

/-- For `k ≤ n`, the Johnson graph `johnsonGraph (Fin n) k` has diameter `min k (n - k)`. -/
theorem diam_johnsonGraph_fin {n k : ℕ} (hk : k ≤ n) :
    (johnsonGraph (Fin n) k).diam = min k (n - k) := by
  rw [diam_johnsonGraph (by rwa [Fintype.card_fin]), Fintype.card_fin]

/-- For `1 ≤ k`, two `k`-subsets in `johnsonGraph V k` are adjacent if and only if their
intersection has cardinality `k - 1`. -/
theorem johnsonGraph_adj_iff_card_inter_eq_sub {V : Type*} [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (s t : {u : Finset V // u.card = k}) :
    (johnsonGraph V k).Adj s t ↔ (s.1 ∩ t.1).card = k - 1 := by
  rw [johnsonGraph_adj]
  omega

/-- Every vertex of `johnsonGraph V k` has degree `k * (Fintype.card V - k)`. -/
theorem degree_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : {u : Finset V // u.card = k}) :
    (johnsonGraph V k).degree s = k * (Fintype.card V - k) := by
  rw [← (johnsonGraph V k).card_neighborFinset_eq_degree]
  have hs_le : k ≤ Fintype.card V := s.2 ▸ s.1.card_le_univ
  let P : Finset (V × V) := s.1 ×ˢ s.1ᶜ
  have hP_card : P.card = k * (Fintype.card V - k) := by
    rw [Finset.card_product, Finset.card_compl, s.2]
  rw [← hP_card]
  symm
  refine Finset.card_bij (fun p hp ↦ ⟨insert p.2 (s.1.erase p.1), ?_⟩) ?_ ?_ ?_
  · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have hy_not : p.2 ∉ s.1.erase p.1 :=
      fun h ↦ (Finset.mem_compl.mp hy) (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_add_one hx, s.2]
  · intro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have hy' : y ∉ s.1 := Finset.mem_compl.mp hy
    rw [SimpleGraph.mem_neighborFinset, johnsonGraph_adj]
    have hinter : s.1 ∩ insert y (s.1.erase x) = s.1.erase x := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨by rintro ⟨hzs, rfl | ⟨hne, _⟩⟩; exacts [(hy' hzs).elim, ⟨hne, hzs⟩],
        fun ⟨hne, hzs⟩ ↦ ⟨hzs, Or.inr ⟨hne, hzs⟩⟩⟩
    dsimp only
    rw [hinter, Finset.card_erase_add_one hx, s.2]
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp hp₂
    have hy₁' : y₁ ∉ s.1 := Finset.mem_compl.mp hy₁
    have hy₂' : y₂ ∉ s.1 := Finset.mem_compl.mp hy₂
    have hset : insert y₁ (s.1.erase x₁) = insert y₂ (s.1.erase x₂) := congrArg Subtype.val heq
    have hy : y₁ = y₂ := by
      have hm : y₁ ∈ insert y₂ (s.1.erase x₂) := hset ▸ Finset.mem_insert_self y₁ _
      rcases Finset.mem_insert.mp hm with rfl | hmem
      · rfl
      · exact (hy₁' (Finset.mem_of_mem_erase hmem)).elim
    subst hy
    have hx : x₁ = x₂ := by
      by_contra hne
      have hx2_in : x₂ ∈ insert y₁ (s.1.erase x₁) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂⟩)
      rw [hset] at hx2_in
      rcases Finset.mem_insert.mp hx2_in with rfl | hmem
      · exact hy₁' hx₂
      · exact (Finset.mem_erase.mp hmem).1 rfl
    exact Prod.ext hx rfl
  · intro t ht
    rw [SimpleGraph.mem_neighborFinset, johnsonGraph_adj] at ht
    have hs_diff : (s.1 \ t.1).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter s.1 t.1
      rw [s.2] at h; omega
    have ht_diff : (t.1 \ s.1).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter t.1 s.1
      rw [t.2, Finset.inter_comm] at h; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs_diff
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp ht_diff
    obtain ⟨hxs, hxt⟩ := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
    obtain ⟨hyt, hys⟩ := Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)
    refine ⟨(x, y), Finset.mem_product.mpr ⟨hxs, Finset.mem_compl.mpr hys⟩, Subtype.ext ?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hzx, hzs⟩)
      · exact hyt
      · by_contra hzt
        have hz_d : z ∈ s.1 \ t.1 := Finset.mem_sdiff.mpr ⟨hzs, hzt⟩
        rw [hx, Finset.mem_singleton] at hz_d
        exact hzx hz_d
    · intro hzt
      by_cases hzs : z ∈ s.1
      · exact Or.inr ⟨fun hzx ↦ hxt (hzx ▸ hzt), hzs⟩
      · have hz_d : z ∈ t.1 \ s.1 := Finset.mem_sdiff.mpr ⟨hzt, hzs⟩
        rw [hy, Finset.mem_singleton] at hz_d
        exact Or.inl hz_d

/-- The open neighborhood of any vertex in `johnsonGraph V k` has cardinality
`k * (Fintype.card V - k)`. -/
theorem ncard_neighborSet_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : {u : Finset V // u.card = k}) :
    ((johnsonGraph V k).neighborSet s).ncard = k * (Fintype.card V - k) := by
  have hcoe : (((johnsonGraph V k).neighborFinset s : Finset _) : Set _) =
      (johnsonGraph V k).neighborSet s := by
    ext t; simp
  rw [← hcoe, Set.ncard_coe_finset, (johnsonGraph V k).card_neighborFinset_eq_degree,
    degree_johnsonGraph]

private lemma ncard_commonNeighbors_eq_card_inter_neighborFinset {α : Type*} [Fintype α]
    [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) :
    (G.commonNeighbors u v).ncard = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have hcoe : ((G.neighborFinset u ∩ G.neighborFinset v : Finset α) : Set α) =
      G.commonNeighbors u v := by
    ext w; simp [SimpleGraph.mem_commonNeighbors]
  rw [← hcoe, Set.ncard_coe_finset]

private def adjCommonNeighborSet {V : Type*} [DecidableEq V] (a b : V) (I : Finset V) :
    V ⊕ V → Finset V
  | .inl c => insert c I
  | .inr d => insert a (insert b (I.erase d))

private lemma exists_adjCommonNeighborSet_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {u v w : {s : Finset V // s.card = k}} {a b : V} {I C : Finset V}
    (hC : C = (u.1 ∪ v.1)ᶜ) (hinter_card : I.card + 1 = k)
    (hu_eq : u.1 = insert a I) (hv_eq : v.1 = insert b I)
    (hmk_card : ∀ x ∈ C.disjSum I, (adjCommonNeighborSet a b I x).card = k)
    (hw : w ∈ (johnsonGraph V k).neighborFinset u ∩ (johnsonGraph V k).neighborFinset v) :
    ∃ x, ∃ (hx : x ∈ C.disjSum I),
      (⟨adjCommonNeighborSet a b I x, hmk_card x hx⟩ :
        {s : Finset V // s.card = k}) = w := by
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
    johnsonGraph_adj, johnsonGraph_adj] at hw
  obtain ⟨huw, hvw⟩ := hw
  by_cases hIw : I ⊆ w.1
  · have hw_diff : (w.1 \ I).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter w.1 I
      rw [w.2, Finset.inter_eq_right.mpr hIw] at h
      omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hw_diff
    obtain ⟨_, hc_nI⟩ := Finset.mem_sdiff.mp (hc_eq ▸ Finset.mem_singleton_self c)
    have hw_eq : w.1 = insert c I := by
      rw [← Finset.sdiff_union_of_subset hIw, hc_eq, Finset.singleton_union]
    have hc_C : c ∈ C := by
      rw [hC]
      refine Finset.mem_compl.mpr fun hc_un ↦ ?_
      rcases Finset.mem_union.mp hc_un with hcu | hcv
      · rw [hu_eq, Finset.mem_insert] at hcu
        rcases hcu with rfl | hI'
        · rw [hw_eq, ← hu_eq, Finset.inter_self, u.2] at huw; omega
        · exact hc_nI hI'
      · rw [hv_eq, Finset.mem_insert] at hcv
        rcases hcv with rfl | hI'
        · rw [hw_eq, ← hv_eq, Finset.inter_self, v.2] at hvw; omega
        · exact hc_nI hI'
    exact ⟨.inl c, Finset.inl_mem_disjSum.mpr hc_C, Subtype.ext hw_eq.symm⟩
  · have hIw_lt : (I ∩ w.1).card < I.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq ↦ hIw (heq ▸ Finset.inter_subset_right)⟩)
    have huw_sub : u.1 ∩ w.1 ⊆ insert a (I ∩ w.1) := fun z hz ↦ by
      obtain ⟨hzu, hzw⟩ := Finset.mem_inter.mp hz
      rw [hu_eq, Finset.mem_insert] at hzu
      exact Finset.mem_insert.mpr (hzu.imp_right fun hzI ↦ Finset.mem_inter.mpr ⟨hzI, hzw⟩)
    have hcard_le_u : (u.1 ∩ w.1).card ≤ (I ∩ w.1).card + 1 :=
      (Finset.card_le_card huw_sub).trans (Finset.card_insert_le _ _)
    have hIw_card : (I ∩ w.1).card + 2 = k := by omega
    have ha_w : a ∈ w.1 := by
      by_contra hna
      have heq_u : u.1 ∩ w.1 = I ∩ w.1 := by
        ext z; simp only [hu_eq, Finset.mem_inter, Finset.mem_insert]
        exact ⟨by rintro ⟨rfl | hzI, hzw⟩; exacts [(hna hzw).elim, ⟨hzI, hzw⟩],
          fun ⟨hzI, hzw⟩ ↦ ⟨Or.inr hzI, hzw⟩⟩
      rw [heq_u] at huw; omega
    have hb_w : b ∈ w.1 := by
      by_contra hnb
      have heq_v : v.1 ∩ w.1 = I ∩ w.1 := by
        ext z; simp only [hv_eq, Finset.mem_inter, Finset.mem_insert]
        exact ⟨by rintro ⟨rfl | hzI, hzw⟩; exacts [(hnb hzw).elim, ⟨hzI, hzw⟩],
          fun ⟨hzI, hzw⟩ ↦ ⟨Or.inr hzI, hzw⟩⟩
      rw [heq_v] at hvw; omega
    have hI_diff : (I \ w.1).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter I w.1
      omega
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hI_diff
    obtain ⟨hd_I, _⟩ := Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)
    have herase_sub : I.erase d ⊆ w.1 := fun z hz ↦ by
      obtain ⟨hzd, hzI⟩ := Finset.mem_erase.mp hz
      by_contra hzw
      have hm : z ∈ I \ w.1 := Finset.mem_sdiff.mpr ⟨hzI, hzw⟩
      rw [hd_eq, Finset.mem_singleton] at hm
      exact hzd hm
    have hsub_w : adjCommonNeighborSet a b I (.inr d) ⊆ w.1 :=
      Finset.insert_subset_iff.mpr ⟨ha_w, Finset.insert_subset_iff.mpr ⟨hb_w, herase_sub⟩⟩
    have hx_mem : (Sum.inr d : V ⊕ V) ∈ C.disjSum I := Finset.inr_mem_disjSum.mpr hd_I
    have hw_eq := Finset.eq_of_subset_of_card_le hsub_w (by rw [hmk_card _ hx_mem, w.2])
    exact ⟨.inr d, hx_mem, Subtype.ext hw_eq⟩

private lemma adjCommonNeighborSet_injOn {V : Type*} [Fintype V] [DecidableEq V]
    {u v : Finset V} {a b : V} (ha_u : a ∈ u) (hb_v : b ∈ v)
    (ha_nI : a ∉ u ∩ v) (hb_nI : b ∉ u ∩ v) :
    ∀ x₁ ∈ ((u ∪ v)ᶜ).disjSum (u ∩ v), ∀ x₂ ∈ ((u ∪ v)ᶜ).disjSum (u ∩ v),
      adjCommonNeighborSet a b (u ∩ v) x₁ = adjCommonNeighborSet a b (u ∩ v) x₂ → x₁ = x₂ := by
  let I : Finset V := u ∩ v
  rintro (c₁ | d₁) hx₁ (c₂ | d₂) hx₂ hset <;> dsimp only [adjCommonNeighborSet] at hset
  · have hc₁ := Finset.mem_compl.mp (Finset.inl_mem_disjSum.mp hx₁)
    have hc₁_nI : c₁ ∉ I := fun h ↦ hc₁ (Finset.mem_union_left _ (Finset.inter_subset_left h))
    have hm : c₁ ∈ insert c₂ I := by
      have hm₀ : c₁ ∈ insert c₁ I := Finset.mem_insert_self c₁ I
      rwa [hset] at hm₀
    rcases Finset.mem_insert.mp hm with rfl | hI
    · rfl
    · exact (hc₁_nI hI).elim
  · exfalso
    have hc₁ := Finset.mem_compl.mp (Finset.inl_mem_disjSum.mp hx₁)
    have hm : c₁ ∈ insert a (insert b (I.erase d₂)) := by
      have hm₀ : c₁ ∈ insert c₁ I := Finset.mem_insert_self c₁ I
      rwa [hset] at hm₀
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hc₁ (Finset.mem_union_left _ ha_u)
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · exact hc₁ (Finset.mem_union_right _ hb_v)
      · exact hc₁ (Finset.mem_union_left _
          (Finset.inter_subset_left (Finset.mem_of_mem_erase hm'')))
  · exfalso
    have hc₂ := Finset.mem_compl.mp (Finset.inl_mem_disjSum.mp hx₂)
    have hm : c₂ ∈ insert a (insert b (I.erase d₁)) := by
      have hm₀ : c₂ ∈ insert c₂ I := Finset.mem_insert_self c₂ I
      rwa [← hset] at hm₀
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hc₂ (Finset.mem_union_left _ ha_u)
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · exact hc₂ (Finset.mem_union_right _ hb_v)
      · exact hc₂ (Finset.mem_union_left _
          (Finset.inter_subset_left (Finset.mem_of_mem_erase hm'')))
  · have hd₂ : d₂ ∈ I := Finset.inr_mem_disjSum.mp hx₂
    refine congrArg Sum.inr (by_contra fun hne ↦ ?_)
    have hm : d₂ ∈ insert a (insert b (I.erase d₁)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm hne, hd₂⟩))
    rw [hset] at hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact ha_nI hd₂
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · exact hb_nI hd₂
      · exact (Finset.mem_erase.mp hm'').1 rfl

/-- Any two adjacent vertices in `johnsonGraph V k` have `Fintype.card V - 2` common neighbors. -/
theorem ncard_commonNeighbors_johnsonGraph_of_adj {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {u v : {s : Finset V // s.card = k}} (hadj : (johnsonGraph V k).Adj u v) :
    ((johnsonGraph V k).commonNeighbors u v).ncard = Fintype.card V - 2 := by
  rw [ncard_commonNeighbors_eq_card_inter_neighborFinset]
  have hinter_card : (u.1 ∩ v.1).card + 1 = k := (johnsonGraph_adj k u v).mp hadj
  have hunion_card : (u.1 ∪ v.1).card = k + 1 := (johnsonGraph_adj_iff_card_union k u v).mp hadj
  have hk1_le : k + 1 ≤ Fintype.card V := hunion_card ▸ (u.1 ∪ v.1).card_le_univ
  let I : Finset V := u.1 ∩ v.1
  let C : Finset V := (u.1 ∪ v.1)ᶜ
  have hu_diff : (u.1 \ v.1).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1
    rw [u.2] at h; omega
  have hv_diff : (v.1 \ u.1).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter v.1 u.1
    rw [v.2, Finset.inter_comm] at h; omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hu_diff
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hv_diff
  obtain ⟨ha_u, ha_nv⟩ := Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)
  obtain ⟨hb_v, hb_nu⟩ := Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)
  have hab : a ≠ b := fun h ↦ hb_nu (h ▸ ha_u)
  have ha_nI : a ∉ I := fun h ↦ ha_nv (Finset.mem_inter.mp h).2
  have hb_nI : b ∉ I := fun h ↦ hb_nu (Finset.mem_inter.mp h).1
  have hu_eq : u.1 = insert a I := by
    rw [← Finset.sdiff_union_inter u.1 v.1, ha_eq, Finset.singleton_union]
  have hv_eq : v.1 = insert b I := by
    have hvu : v.1 ∩ u.1 = I := Finset.inter_comm v.1 u.1
    rw [← Finset.sdiff_union_inter v.1 u.1, hb_eq, hvu, Finset.singleton_union]
  have hsum_card : (C.disjSum I).card = Fintype.card V - 2 := by
    rw [Finset.card_disjSum, Finset.card_compl, hunion_card]
    change Fintype.card V - (k + 1) + (u.1 ∩ v.1).card = Fintype.card V - 2
    omega
  rw [← hsum_card]
  symm
  have hmk_card : ∀ x ∈ C.disjSum I, (adjCommonNeighborSet a b I x).card = k := by
    rintro (c | d) hx
    · have hc : c ∈ C := Finset.inl_mem_disjSum.mp hx
      have hc_nI : c ∉ I := fun h ↦
        (Finset.mem_compl.mp hc) (Finset.mem_union_left _ (Finset.inter_subset_left h))
      dsimp only [adjCommonNeighborSet]
      rw [Finset.card_insert_of_notMem hc_nI]
      exact hinter_card
    · have hd : d ∈ I := Finset.inr_mem_disjSum.mp hx
      have hb_ne : b ∉ I.erase d := fun h ↦ hb_nI (Finset.mem_of_mem_erase h)
      have ha_ne : a ∉ insert b (I.erase d) := fun h ↦
        (Finset.mem_insert.mp h).elim hab fun h' ↦ ha_nI (Finset.mem_of_mem_erase h')
      dsimp only [adjCommonNeighborSet]
      rw [Finset.card_insert_of_notMem ha_ne, Finset.card_insert_of_notMem hb_ne,
        Finset.card_erase_add_one hd]
      exact hinter_card
  refine Finset.card_bij (fun x hx ↦ ⟨adjCommonNeighborSet a b I x, hmk_card x hx⟩) ?_
    (fun x₁ hx₁ x₂ hx₂ heq ↦ adjCommonNeighborSet_injOn ha_u hb_v ha_nI hb_nI
      x₁ hx₁ x₂ hx₂ (congrArg Subtype.val heq))
    (fun _ hw ↦ exists_adjCommonNeighborSet_johnsonGraph rfl hinter_card
      hu_eq hv_eq hmk_card hw)
  rintro (c | d) hx
  · have hc := Finset.mem_compl.mp (Finset.inl_mem_disjSum.mp hx)
    have hcu : c ∉ u.1 := fun h ↦ hc (Finset.mem_union_left _ h)
    have hcv : c ∉ v.1 := fun h ↦ hc (Finset.mem_union_right _ h)
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      johnsonGraph_adj, johnsonGraph_adj]
    have hiu : u.1 ∩ insert c I = I := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨by rintro ⟨hzu, rfl | hzI⟩; exacts [(hcu hzu).elim, hzI],
        fun hzI ↦ ⟨Finset.inter_subset_left hzI, Or.inr hzI⟩⟩
    have hiv : v.1 ∩ insert c I = I := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨by rintro ⟨hzv, rfl | hzI⟩; exacts [(hcv hzv).elim, hzI],
        fun hzI ↦ ⟨Finset.inter_subset_right hzI, Or.inr hzI⟩⟩
    exact ⟨by dsimp [adjCommonNeighborSet]; rw [hiu]; exact hinter_card,
      by dsimp [adjCommonNeighborSet]; rw [hiv]; exact hinter_card⟩
  · have hd : d ∈ I := Finset.inr_mem_disjSum.mp hx
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      johnsonGraph_adj, johnsonGraph_adj]
    have hiu : u.1 ∩ insert a (insert b (I.erase d)) = insert a (I.erase d) := by
      ext z
      simp only [hu_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hza | hzI, hza' | hzb' | ⟨hne, _⟩⟩
        · exact Or.inl hza
        · exact (hab (hza.symm.trans hzb')).elim
        · exact Or.inl hza
        · exact Or.inl hza'
        · exact (hb_nI (hzb' ▸ hzI)).elim
        · exact Or.inr ⟨hne, hzI⟩
      · rintro (rfl | ⟨hne, hzI⟩)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr hzI, Or.inr (Or.inr ⟨hne, hzI⟩)⟩
    have hiv : v.1 ∩ insert a (insert b (I.erase d)) = insert b (I.erase d) := by
      ext z
      simp only [hv_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzb | hzI, hza' | hzb' | ⟨hne, _⟩⟩
        · exact (hab (hza'.symm.trans hzb)).elim
        · exact Or.inl hzb
        · exact Or.inl hzb
        · exact (ha_nI (hza' ▸ hzI)).elim
        · exact Or.inl hzb'
        · exact Or.inr ⟨hne, hzI⟩
      · rintro (rfl | ⟨hne, hzI⟩)
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr hzI, Or.inr (Or.inr ⟨hne, hzI⟩)⟩
    have ha_ne : a ∉ I.erase d := fun h ↦ ha_nI (Finset.mem_of_mem_erase h)
    have hb_ne : b ∉ I.erase d := fun h ↦ hb_nI (Finset.mem_of_mem_erase h)
    refine ⟨?_, ?_⟩
    · dsimp only [adjCommonNeighborSet]
      rw [hiu, Finset.card_insert_of_notMem ha_ne, Finset.card_erase_add_one hd]
      exact hinter_card
    · dsimp only [adjCommonNeighborSet]
      rw [hiv, Finset.card_insert_of_notMem hb_ne, Finset.card_erase_add_one hd]
      exact hinter_card

/-- Any two adjacent vertices in `johnsonGraph (Fin n) k` have `n - 2` common neighbors. -/
theorem ncard_commonNeighbors_johnsonGraph_fin_of_adj {n k : ℕ}
    {u v : {s : Finset (Fin n) // s.card = k}} (hadj : (johnsonGraph (Fin n) k).Adj u v) :
    ((johnsonGraph (Fin n) k).commonNeighbors u v).ncard = n - 2 := by
  rw [ncard_commonNeighbors_johnsonGraph_of_adj hadj, Fintype.card_fin]

/-- Any two vertices at distance `2` in `johnsonGraph V k` have `4` common neighbors. -/
theorem ncard_commonNeighbors_johnsonGraph_of_dist_two {V : Type*} [Finite V] [DecidableEq V]
    {k : ℕ} {u v : {s : Finset V // s.card = k}} (hdist : (johnsonGraph V k).dist u v = 2) :
    ((johnsonGraph V k).commonNeighbors u v).ncard = 4 := by
  let _ := Fintype.ofFinite V
  rw [ncard_commonNeighbors_eq_card_inter_neighborFinset]
  rw [dist_johnsonGraph] at hdist
  have hinter_le : (u.1 ∩ v.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
  have hk2 : 2 ≤ k := by omega
  let I : Finset V := u.1 ∩ v.1
  let A : Finset V := u.1 \ v.1
  let B : Finset V := v.1 \ u.1
  have hI_card : I.card = k - 2 := by dsimp [I]; omega
  have hA_card : A.card = 2 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1
    rw [u.2] at h; dsimp [A]; omega
  have hB_card : B.card = 2 := by
    have h := Finset.card_sdiff_add_card_inter v.1 u.1
    rw [v.2, Finset.inter_comm] at h; dsimp [B]; omega
  have hdisj_AI : Disjoint A I := Finset.disjoint_sdiff_inter u.1 v.1
  have hdisj_BI : Disjoint B I := by
    rw [show I = v.1 ∩ u.1 from Finset.inter_comm _ _]
    exact Finset.disjoint_sdiff_inter v.1 u.1
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun _ hxA hxB ↦
    (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxB).1
  have hu_eq : u.1 = A ∪ I := (Finset.sdiff_union_inter u.1 v.1).symm
  have hv_eq : v.1 = B ∪ I := by
    rw [show I = v.1 ∩ u.1 from Finset.inter_comm _ _]
    exact (Finset.sdiff_union_inter v.1 u.1).symm
  have hprod_card : (A ×ˢ B).card = 4 := by rw [Finset.card_product, hA_card, hB_card]
  rw [← hprod_card]
  symm
  have hcard_ab : ∀ p ∈ A ×ˢ B, (insert p.1 (insert p.2 I)).card = k := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have hb_nI : b ∉ I := Finset.disjoint_left.mp hdisj_BI hb
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj_AB ha (h ▸ hb)
    have ha_n : a ∉ insert b I := fun h ↦
      (Finset.mem_insert.mp h).elim hab (Finset.disjoint_left.mp hdisj_AI ha)
    rw [Finset.card_insert_of_notMem ha_n, Finset.card_insert_of_notMem hb_nI, hI_card]
    omega
  refine Finset.card_bij (fun p hp ↦ ⟨insert p.1 (insert p.2 I), hcard_ab p hp⟩) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have ha_u : a ∈ u.1 ∧ a ∉ v.1 := Finset.mem_sdiff.mp ha
    have hb_v : b ∈ v.1 ∧ b ∉ u.1 := Finset.mem_sdiff.mp hb
    have ha_nI : a ∉ I := Finset.disjoint_left.mp hdisj_AI ha
    have hb_nI : b ∉ I := Finset.disjoint_left.mp hdisj_BI hb
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      johnsonGraph_adj, johnsonGraph_adj]
    have hiu : u.1 ∩ insert a (insert b I) = insert a I := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzu, rfl | rfl | hzI⟩
        · exact Or.inl rfl
        · exact (hb_v.2 hzu).elim
        · exact Or.inr hzI
      · rintro (rfl | hzI)
        · exact ⟨ha_u.1, Or.inl rfl⟩
        · exact ⟨Finset.inter_subset_left hzI, Or.inr (Or.inr hzI)⟩
    have hiv : v.1 ∩ insert a (insert b I) = insert b I := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzv, rfl | rfl | hzI⟩
        · exact (ha_u.2 hzv).elim
        · exact Or.inl rfl
        · exact Or.inr hzI
      · rintro (rfl | hzI)
        · exact ⟨hb_v.1, Or.inr (Or.inl rfl)⟩
        · exact ⟨Finset.inter_subset_right hzI, Or.inr (Or.inr hzI)⟩
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hiu, Finset.card_insert_of_notMem ha_nI, hI_card]; omega
    · dsimp only
      rw [hiv, Finset.card_insert_of_notMem hb_nI, hI_card]; omega
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hp₂
    have hset : insert a₁ (insert b₁ I) = insert a₂ (insert b₂ I) := congrArg Subtype.val heq
    have ha_eq : a₁ = a₂ := by
      have hm : a₁ ∈ insert a₂ (insert b₂ I) := hset ▸ Finset.mem_insert_self a₁ _
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rfl
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · exact (Finset.disjoint_left.mp hdisj_AB ha₁ hb₂).elim
        · exact (Finset.disjoint_left.mp hdisj_AI ha₁ hm'').elim
    have hb_eq : b₁ = b₂ := by
      have hm : b₁ ∈ insert a₂ (insert b₂ I) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b₁ I)
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact (Finset.disjoint_left.mp hdisj_AB ha₂ hb₁).elim
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · rfl
        · exact (Finset.disjoint_left.mp hdisj_BI hb₁ hm'').elim
    exact Prod.ext ha_eq hb_eq
  · intro w hw
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      johnsonGraph_adj, johnsonGraph_adj] at hw
    obtain ⟨huw, hvw⟩ := hw
    have hu_split : u.1 ∩ w.1 = (A ∩ w.1) ∪ (I ∩ w.1) := by
      rw [hu_eq, Finset.union_inter_distrib_right]
    have hv_split : v.1 ∩ w.1 = (B ∩ w.1) ∪ (I ∩ w.1) := by
      rw [hv_eq, Finset.union_inter_distrib_right]
    have hAI_w : Disjoint (A ∩ w.1) (I ∩ w.1) :=
      hdisj_AI.mono Finset.inter_subset_left Finset.inter_subset_left
    have hBI_w : Disjoint (B ∩ w.1) (I ∩ w.1) :=
      hdisj_BI.mono Finset.inter_subset_left Finset.inter_subset_left
    have hAB_w : Disjoint (A ∩ w.1) (B ∩ w.1) :=
      hdisj_AB.mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard_u : (A ∩ w.1).card + (I ∩ w.1).card + 1 = k := by
      rw [← Finset.card_union_of_disjoint hAI_w, ← hu_split]; exact huw
    have hcard_v : (B ∩ w.1).card + (I ∩ w.1).card + 1 = k := by
      rw [← Finset.card_union_of_disjoint hBI_w, ← hv_split]; exact hvw
    have hABI_sub : (A ∩ w.1) ∪ (B ∩ w.1) ∪ (I ∩ w.1) ⊆ w.1 :=
      Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        Finset.inter_subset_right
    have hAB_I_w : Disjoint ((A ∩ w.1) ∪ (B ∩ w.1)) (I ∩ w.1) :=
      Finset.disjoint_union_left.mpr ⟨hAI_w, hBI_w⟩
    have hsum_le : (A ∩ w.1).card + (B ∩ w.1).card + (I ∩ w.1).card ≤ k := by
      rw [← Finset.card_union_of_disjoint hAB_w, ← Finset.card_union_of_disjoint hAB_I_w]
      exact (Finset.card_le_card hABI_sub).trans_eq w.2
    have hIw_le : (I ∩ w.1).card ≤ k - 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hI_card
    have hIw_eq : (I ∩ w.1).card = k - 2 := by omega
    have hAw_card : (A ∩ w.1).card = 1 := by omega
    have hBw_card : (B ∩ w.1).card = 1 := by omega
    have hI_sub : I ⊆ w.1 := by
      have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := I) (s₂ := w.1))
        (by rw [hIw_eq, hI_card])
      exact heq ▸ Finset.inter_subset_right
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hAw_card
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hBw_card
    obtain ⟨ha_A, ha_w⟩ := Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)
    obtain ⟨hb_B, hb_w⟩ := Finset.mem_inter.mp (hb_eq ▸ Finset.mem_singleton_self b)
    have hp_mem : (a, b) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha_A, hb_B⟩
    have hsub_w : insert a (insert b I) ⊆ w.1 :=
      Finset.insert_subset_iff.mpr ⟨ha_w, Finset.insert_subset_iff.mpr ⟨hb_w, hI_sub⟩⟩
    have hw_eq := Finset.eq_of_subset_of_card_le hsub_w (by rw [hcard_ab _ hp_mem, w.2])
    exact ⟨(a, b), hp_mem, Subtype.ext hw_eq⟩

/-- Any two vertices at distance `2` in `johnsonGraph (Fin n) k` have `4` common neighbors. -/
theorem ncard_commonNeighbors_johnsonGraph_fin_of_dist_two {n k : ℕ}
    {u v : {s : Finset (Fin n) // s.card = k}}
    (hdist : (johnsonGraph (Fin n) k).dist u v = 2) :
    ((johnsonGraph (Fin n) k).commonNeighbors u v).ncard = 4 :=
  ncard_commonNeighbors_johnsonGraph_of_dist_two hdist

/-- Whenever `3 ≤ n`, every edge of `johnsonGraph (Fin n) k` lies on a triangle. -/
theorem everyEdgeInTriangle_johnsonGraph {n k : ℕ} (hn : 3 ≤ n) :
    EveryEdgeInTriangle (johnsonGraph (Fin n) k) := by
  rw [everyEdgeInTriangle_iff]
  intro u v huv
  have hpos : ((johnsonGraph (Fin n) k).commonNeighbors u v).ncard ≠ 0 := by
    rw [ncard_commonNeighbors_johnsonGraph_fin_of_adj huv]
    omega
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero hpos
  exact ⟨w, (johnsonGraph (Fin n) k).mem_commonNeighbors.mp hw⟩

/-- For `1 ≤ k` and `k ≤ n`, `johnsonGraph (Fin n) k` is bipartite if and only if `k = n`
(the single-vertex graph $J(n, n) \cong K_1$) or `n = 2 ∧ k = 1` ($J(2, 1) \cong K_2$). -/
theorem isBipartite_johnsonGraph_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (johnsonGraph (Fin n) k).IsBipartite ↔ k = n ∨ (n = 2 ∧ k = 1) := by
  constructor
  · intro hbip
    by_cases hkeq : k = n
    · exact Or.inl hkeq
    · right
      by_contra hne21
      have hn3 : 3 ≤ n := by omega
      obtain ⟨s₀⟩ := (connected_johnsonGraph_fin hkn).nonempty
      have hdeg_pos : 0 < ((johnsonGraph (Fin n) k).neighborFinset s₀).card := by
        rw [(johnsonGraph (Fin n) k).card_neighborFinset_eq_degree, degree_johnsonGraph,
          Fintype.card_fin]
        exact Nat.mul_pos (by omega) (by omega)
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hdeg_pos
      have hadj : (johnsonGraph (Fin n) k).Adj s₀ t₀ :=
        ((johnsonGraph (Fin n) k).mem_neighborFinset s₀ t₀).mp ht₀
      exact (everyEdgeInTriangle_johnsonGraph hn3).not_isBipartite_of_adj hadj hbip
  · rintro (rfl | ⟨rfl, rfl⟩)
    · have hcard : Fintype.card {s : Finset (Fin k) // s.card = k} ≤ 1 := by
        rw [card_finset_card_eq, Fintype.card_fin, Nat.choose_self]
      have : Subsingleton {s : Finset (Fin k) // s.card = k} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard
      exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {u v} hadj ↦
        (hadj.ne (Subsingleton.elim u v)).elim⟩
    · have hb : (completeGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id fun h ↦ h⟩
      obtain ⟨c⟩ := hb
      exact ⟨c.comp (johnsonGraphOneIsoTop (Fin 2)).toHom⟩

/-- Among nontrivial Johnson graphs (`1 ≤ k` and `k < n`), the unique bipartite Johnson graph is
`J(2, 1)`. -/
theorem isBipartite_johnsonGraph_of_lt_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (johnsonGraph (Fin n) k).IsBipartite ↔ n = 2 ∧ k = 1 := by
  rw [isBipartite_johnsonGraph_iff hk1 hkn.le]
  omega

/-- The octahedral graph `johnsonGraph (Fin 4) 2` has twins (each `2`-subset of `Fin 4` shares its
open neighborhood with its complement). -/
theorem hasTwins_johnsonGraph_four_two : (johnsonGraph (Fin 4) 2).HasTwins := by
  rw [SimpleGraph.hasTwins_iff]
  let u : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let v : {s : Finset (Fin 4) // s.card = 2} := ⟨u.1ᶜ, by rw [Finset.card_compl, u.2]; decide⟩
  have huv : u ≠ v := by decide
  refine ⟨u, v, huv, ?_⟩
  ext w
  simp only [SimpleGraph.mem_neighborSet, johnsonGraph_adj]
  have hsum : (u.1 ∩ w.1).card + (v.1 ∩ w.1).card = 2 := by
    have h1 : w.1 ∩ u.1 = u.1 ∩ w.1 := Finset.inter_comm _ _
    have h2 : w.1 \ u.1 = v.1 ∩ w.1 := by
      ext x; simp [v, Finset.mem_sdiff, Finset.mem_inter, and_comm]
    have h := Finset.card_sdiff_add_card_inter w.1 u.1
    rw [h1, h2, w.2] at h
    omega
  omega

/-- The octahedral graph `johnsonGraph (Fin 4) 2` is not twin-free. -/
theorem not_isTwinFree_johnsonGraph_four_two : ¬ (johnsonGraph (Fin 4) 2).IsTwinFree :=
  ((johnsonGraph (Fin 4) 2).hasTwins_iff_not_isTwinFree).mp hasTwins_johnsonGraph_four_two

/-- For `1 ≤ k` and `k ≤ n`, `johnsonGraph (Fin n) k` is twin-free if and only if
`¬ (n = 4 ∧ k = 2)`. -/
theorem isTwinFree_johnsonGraph_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (johnsonGraph (Fin n) k).IsTwinFree ↔ ¬ (n = 4 ∧ k = 2) := by
  refine ⟨?_, fun hne42 ↦ ?_⟩
  · rintro htf ⟨rfl, rfl⟩
    exact not_isTwinFree_johnsonGraph_four_two htf
  · rw [SimpleGraph.isTwinFree_iff]
    intro u v hN
    by_contra huv_ne
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · have hcard : Fintype.card {s : Finset (Fin k) // s.card = k} ≤ 1 := by
        rw [card_finset_card_eq, Fintype.card_fin, Nat.choose_self]
      have : Subsingleton {s : Finset (Fin k) // s.card = k} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard
      exact huv_ne (Subsingleton.elim u v)
    · have hcn_eq : (johnsonGraph (Fin n) k).commonNeighbors u v =
          (johnsonGraph (Fin n) k).neighborSet u := by
        ext w
        simp only [SimpleGraph.mem_commonNeighbors, ← SimpleGraph.mem_neighborSet, ← hN, and_self]
      have hdeg_pos : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega)
      have hcn_card : ((johnsonGraph (Fin n) k).commonNeighbors u v).ncard = k * (n - k) := by
        rw [hcn_eq, ncard_neighborSet_johnsonGraph, Fintype.card_fin]
      obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hcn_card]; omega)
      obtain ⟨huw, hvw⟩ := (johnsonGraph (Fin n) k).mem_commonNeighbors.mp hw
      have hle2 : (johnsonGraph (Fin n) k).dist u v ≤ 2 :=
        (johnsonGraph (Fin n) k).dist_le (.cons huw (.cons hvw.symm .nil))
      have hne0 : (johnsonGraph (Fin n) k).dist u v ≠ 0 :=
        fun h0 ↦ huv_ne ((connected_johnsonGraph_fin hkn).dist_eq_zero_iff.mp h0)
      have hnadj : ¬ (johnsonGraph (Fin n) k).Adj u v := SimpleGraph.not_adj_of_neighborSet_eq hN
      have hne1 : (johnsonGraph (Fin n) k).dist u v ≠ 1 :=
        fun h1 ↦ hnadj ((johnsonGraph (Fin n) k).dist_eq_one_iff_adj.mp h1)
      have hdist2 : (johnsonGraph (Fin n) k).dist u v = 2 := by omega
      have hcn4 := ncard_commonNeighbors_johnsonGraph_fin_of_dist_two hdist2
      have hmul4 : k * (n - k) = 4 := hcn_card.symm.trans hcn4
      have hk_ge2 : 2 ≤ k := by
        rw [dist_johnsonGraph] at hdist2; omega
      have hnk_ge2 : 2 ≤ n - k := by
        rw [dist_johnsonGraph] at hdist2
        have hunion := Finset.card_union_add_card_inter u.1 v.1
        have huniv : (u.1 ∪ v.1).card ≤ n :=
          (u.1 ∪ v.1).card_le_univ.trans_eq (Fintype.card_fin n)
        rw [u.2, v.2] at hunion
        omega
      have hk_le2 : k ≤ 2 := by
        by_contra hgt
        have h6 : 3 * 2 ≤ k * (n - k) := Nat.mul_le_mul (by omega) hnk_ge2
        omega
      have hnk_le2 : n - k ≤ 2 := by
        by_contra hgt
        have h6 : 2 * 3 ≤ k * (n - k) := Nat.mul_le_mul hk_ge2 (by omega)
        omega
      exact hne42 ⟨by omega, by omega⟩

/-- The Johnson graph `johnsonGraph (Fin 2) 1` is bipartite. -/
theorem isBipartite_johnsonGraph_two_one : (johnsonGraph (Fin 2) 1).IsBipartite :=
  (isBipartite_johnsonGraph_iff (by decide) (by decide)).mpr (Or.inr ⟨rfl, rfl⟩)

/-- The Johnson graph `johnsonGraph (Fin 2) 1` is trivially unstable. -/
theorem isGraphTriviallyUnstable_johnsonGraph_two_one :
    (johnsonGraph (Fin 2) 1).IsGraphTriviallyUnstable := by
  rw [SimpleGraph.isGraphTriviallyUnstable_iff, SimpleGraph.isGraphNontriviallyUnstable_iff]
  have hns : ¬ (johnsonGraph (Fin 2) 1).IsStable := by
    rw [(johnsonGraphOneIsoTop (Fin 2)).isStable_iff]
    exact (not_isStable_completeGraph_fin_iff 2).mpr rfl
  exact ⟨hns, fun ⟨_, _, _, hnb⟩ ↦ hnb isBipartite_johnsonGraph_two_one⟩

/-- The octahedral Johnson graph `johnsonGraph (Fin 4) 2` is trivially unstable. -/
theorem isGraphTriviallyUnstable_johnsonGraph_four_two :
    (johnsonGraph (Fin 4) 2).IsGraphTriviallyUnstable := by
  rw [SimpleGraph.isGraphTriviallyUnstable_iff, SimpleGraph.isGraphNontriviallyUnstable_iff]
  exact ⟨not_isStable_of_hasTwins hasTwins_johnsonGraph_four_two,
    fun ⟨_, _, htf, _⟩ ↦ not_isTwinFree_johnsonGraph_four_two htf⟩

private lemma isStable_of_subsingleton {V : Type*} [Subsingleton V] (X : SimpleGraph V) :
    X.IsStable := by
  refine isStable_of_zpowers_swap_eq_top (eq_top_iff.mpr fun α _ ↦ ?_)
  rw [mem_zpowers_bipartiteDoubleCoverSwap_iff]
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · left; ext x; exact isEmptyElim x
  · rcases hα0 : α (.inl v₀) with u | u
    · left
      obtain rfl : u = v₀ := Subsingleton.elim u v₀
      have hinr : α (.inr u) = .inr u := by
        rcases hα1 : α (.inr u) with w | w
        · obtain rfl : w = u := Subsingleton.elim w u
          exact (Sum.inl_ne_inr (α.injective (hα0.trans hα1.symm))).elim
        · exact congrArg Sum.inr (Subsingleton.elim w u)
      ext (v | v) <;> rw [Subsingleton.elim v u]
      · exact hα0
      · exact hinr
    · right
      obtain rfl : u = v₀ := Subsingleton.elim u v₀
      have hinr : α (.inr u) = .inl u := by
        rcases hα1 : α (.inr u) with w | w
        · exact congrArg Sum.inl (Subsingleton.elim w u)
        · obtain rfl : w = u := Subsingleton.elim w u
          exact (Sum.inr_ne_inl (α.injective (hα1.trans hα0.symm))).elim
      ext (v | v) <;> rw [Subsingleton.elim v u]
      · exact hα0
      · exact hinr

/-- For `1 ≤ k` and `k ≤ n`, every Johnson graph `johnsonGraph (Fin n) k` outside the five
exceptional parameter pairs `(2, 1)`, `(4, 2)`, `(6, 2)`, `(6, 3)`, and `(6, 4)` is stable. -/
theorem isStable_johnsonGraph_of_not_exceptional {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hne21 : ¬ (n = 2 ∧ k = 1)) (hne42 : ¬ (n = 4 ∧ k = 2))
    (hne62 : ¬ (n = 6 ∧ k = 2)) (hne63 : ¬ (n = 6 ∧ k = 3)) (hne64 : ¬ (n = 6 ∧ k = 4)) :
    (johnsonGraph (Fin n) k).IsStable := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hcard : Fintype.card {s : Finset (Fin k) // s.card = k} ≤ 1 := by
      rw [card_finset_card_eq, Fintype.card_fin, Nat.choose_self]
    have : Subsingleton {s : Finset (Fin k) // s.card = k} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    exact isStable_of_subsingleton _
  · by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hn_ne2 : n ≠ 2 := fun h2 ↦ hne21 ⟨h2, rfl⟩
      rw [(johnsonGraphOneIsoTop (Fin n)).isStable_iff]
      exact by_contra fun hns ↦ hn_ne2 ((not_isStable_completeGraph_fin_iff n).mp hns)
    · by_cases hnk_eq1 : n - k = 1
      · have hn_ne2 : n ≠ 2 := by omega
        rw [(johnsonGraphFinComplIso hkn).isStable_iff, hnk_eq1,
          (johnsonGraphOneIsoTop (Fin n)).isStable_iff]
        exact by_contra fun hns ↦ hn_ne2 ((not_isStable_completeGraph_fin_iff n).mp hns)
      · have hk2 : 2 ≤ k := by omega
        have hnk2 : 2 ≤ n - k := by omega
        have hn5 : 5 ≤ n := by omega
        have hn_ne6 : n ≠ 6 := by omega
        have hconn := connected_johnsonGraph_fin hkn
        obtain ⟨s₀⟩ := hconn.nonempty
        have hdeg_pos : 0 < ((johnsonGraph (Fin n) k).neighborFinset s₀).card := by
          rw [(johnsonGraph (Fin n) k).card_neighborFinset_eq_degree, degree_johnsonGraph,
            Fintype.card_fin]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hdeg_pos
        have : Nontrivial {s : Finset (Fin n) // s.card = k} :=
          ⟨⟨s₀, t₀, (((johnsonGraph (Fin n) k).mem_neighborFinset s₀ t₀).mp ht₀).ne⟩⟩
        refine isStable_of_commonNeighbors_adj_ne_dist_two hconn
          ((isTwinFree_johnsonGraph_iff hk1 hkn).mpr hne42)
          (everyEdgeInTriangle_johnsonGraph (by omega)) fun x y z w hxy hzw ↦ ?_
        rw [ncard_commonNeighbors_johnsonGraph_fin_of_adj hxy,
          ncard_commonNeighbors_johnsonGraph_fin_of_dist_two hzw]
        omega

/-- For `1 ≤ k`, `k ≤ n`, and `n ≠ 6`, `johnsonGraph (Fin n) k` is stable whenever
`(n, k) ≠ (2, 1)` and `(n, k) ≠ (4, 2)`. -/
theorem isStable_johnsonGraph_of_ne_six {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hne21 : ¬ (n = 2 ∧ k = 1)) (hne42 : ¬ (n = 4 ∧ k = 2)) (hne6 : n ≠ 6) :
    (johnsonGraph (Fin n) k).IsStable :=
  isStable_johnsonGraph_of_not_exceptional hk1 hkn hne21 hne42
    (fun h ↦ hne6 h.1) (fun h ↦ hne6 h.1) (fun h ↦ hne6 h.1)

/-- The Johnson graph `johnsonGraph (Fin 6) 1` ($J(6, 1) \cong K_6$) is stable. -/
theorem isStable_johnsonGraph_six_one : (johnsonGraph (Fin 6) 1).IsStable :=
  isStable_johnsonGraph_of_not_exceptional (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The Johnson graph `johnsonGraph (Fin 6) 5` ($J(6, 5) \cong K_6$) is stable. -/
theorem isStable_johnsonGraph_six_five : (johnsonGraph (Fin 6) 5).IsStable :=
  isStable_johnsonGraph_of_not_exceptional (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end JohnsonGraphs

/-! ### 4. Concrete Intended-Domain Witness: The Triangular Graph `J(5, 2)` -/

section TriangularGraphWitness

/-- The triangular graph `johnsonGraph (Fin 5) 2` ($J(5, 2)$) satisfies `IsSRGWith 10 6 3 4`. -/
theorem isSRGWith_johnsonGraph_fin_five_two :
    (johnsonGraph (Fin 5) 2).IsSRGWith 10 6 3 4 where
  card := by rw [card_finset_card_eq, Fintype.card_fin]; decide
  regular s := by rw [degree_johnsonGraph, Fintype.card_fin]
  of_adj u v hadj := by
    rw [Set.fintypeCard_eq_ncard, ncard_commonNeighbors_johnsonGraph_fin_of_adj hadj]
  of_not_adj u v hne hnadj := by
    rw [Set.fintypeCard_eq_ncard]
    have hconn := connected_johnsonGraph_fin (n := 5) (k := 2) (by decide)
    have hle2 : (johnsonGraph (Fin 5) 2).dist u v ≤ 2 := by
      rw [dist_johnsonGraph]
      exact Nat.sub_le _ _
    have hne0 : (johnsonGraph (Fin 5) 2).dist u v ≠ 0 :=
      fun h0 ↦ hne (hconn.dist_eq_zero_iff.mp h0)
    have hne1 : (johnsonGraph (Fin 5) 2).dist u v ≠ 1 :=
      fun h1 ↦ hnadj ((johnsonGraph (Fin 5) 2).dist_eq_one_iff_adj.mp h1)
    exact ncard_commonNeighbors_johnsonGraph_fin_of_dist_two (by omega)

/-- The triangular graph `johnsonGraph (Fin 5) 2` ($J(5, 2)$) is a `(10, 6, 3, 4)`-strongly
regular graph (connected of diameter `2`). -/
theorem isStronglyRegularGraph_johnsonGraph_fin_five_two :
    IsStronglyRegularGraph (johnsonGraph (Fin 5) 2) 10 6 3 4 :=
  isStronglyRegularGraph_of_isSRGWith isSRGWith_johnsonGraph_fin_five_two (by decide) (by decide)

/-- Joint intended-domain non-vacuity witness on the triangular graph `johnsonGraph (Fin 5) 2`
($J(5, 2)$ on `10` vertices): it is nontrivial, connected, twin-free, has every edge on `3`
triangles and every distance-`2` pair sharing `4` common neighbors, is `(10, 6, 3, 4)`-strongly
regular with `4 < 6`, `4 ≠ 3`, and `1 ≤ 3`, and is stable. -/
theorem johnsonGraph_fin_five_two_witness :
    Nontrivial {s : Finset (Fin 5) // s.card = 2} ∧
      (johnsonGraph (Fin 5) 2).Connected ∧
      (johnsonGraph (Fin 5) 2).IsTwinFree ∧
      EveryEdgeInTriangle (johnsonGraph (Fin 5) 2) ∧
      (∀ ⦃x y z w : {s : Finset (Fin 5) // s.card = 2}⦄,
        (johnsonGraph (Fin 5) 2).Adj x y → (johnsonGraph (Fin 5) 2).dist z w = 2 →
          ((johnsonGraph (Fin 5) 2).commonNeighbors x y).ncard ≠
            ((johnsonGraph (Fin 5) 2).commonNeighbors z w).ncard) ∧
      IsStronglyRegularGraph (johnsonGraph (Fin 5) 2) 10 6 3 4 ∧
      (johnsonGraph (Fin 5) 2).IsStable := by
  have h1 : 1 < Fintype.card {s : Finset (Fin 5) // s.card = 2} := by
    rw [card_finset_card_eq, Fintype.card_fin]; decide
  have : Nontrivial {s : Finset (Fin 5) // s.card = 2} :=
    Fintype.one_lt_card_iff_nontrivial.mp h1
  have hSRG := isStronglyRegularGraph_johnsonGraph_fin_five_two
  refine ⟨inferInstance, hSRG.connected,
    (isTwinFree_johnsonGraph_iff (by decide) (by decide)).mpr (by decide),
    everyEdgeInTriangle_johnsonGraph (by decide), fun x y z w hxy hzw ↦ ?_,
    hSRG, isStable_of_isStronglyRegularGraph hSRG (by decide) (by decide) (by decide)⟩
  rw [ncard_commonNeighbors_johnsonGraph_fin_of_adj hxy,
    ncard_commonNeighbors_johnsonGraph_fin_of_dist_two hzw]
  decide

end TriangularGraphWitness

end Papers.arxiv_2210_15249

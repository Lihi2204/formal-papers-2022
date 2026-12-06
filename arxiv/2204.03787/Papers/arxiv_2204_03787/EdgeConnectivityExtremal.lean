module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03787.VertexConnectivityExtremal

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Extremal Graphs for Generalized Reciprocal Distance Spectral Radius with Fixed Edge Connectivity

This module defines the cardinality of a vertex-subset edge cut $|[S, \overline{S}]|$, proves
West's minimum-degree bound for small edge cuts, and proves that the split clique-union graph
$K_r \vee (K_1 \cup K_{n - r - 1})$ uniquely maximizes the generalized reciprocal distance
spectral radius $\rho(RD_\alpha(G))$ for $0 \le \alpha < 1$ among all graphs of order $n$ with
fixed edge connectivity $r$ ($1 \le r \le n - 2$), under standard Lean axioms.

## Main declarations

- **Edge-cut cardinality and minimum-degree bound**:
  `edgeCutCard`, `edgeCutCard_def`, `edgeCutCard_eq_sum`, `edgeCutCard_univ_sdiff`,
  `edgeConnectivity_le_edgeCutCard`, `minDegree_lt_card_of_edgeCutCard_lt`.
- **Extremal theorem for fixed edge connectivity**:
  `max_spectralRadius_of_edgeConnectivity_eq`,
  `genReciprocalDistSpectralRadius_le_of_edgeConnectivity_eq`,
  `genReciprocalDistSpectralRadius_eq_of_edgeConnectivity_eq_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 4
(Lines 681–768):
- Lemma 4.2 (Lines 681–682, West 2001): `edgeCutCard`, `minDegree_lt_card_of_edgeCutCard_lt`.
- Theorem 4.3 (Lines 684–767): `max_spectralRadius_of_edgeConnectivity_eq`,
  `genReciprocalDistSpectralRadius_le_of_edgeConnectivity_eq`,
  `genReciprocalDistSpectralRadius_eq_of_edgeConnectivity_eq_iff`.

## Formalization Notes

None in Lines 681–768.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_03787

/-! ### 1. Edge-Cut Cardinality and Minimum-Degree Bound -/

section EdgeCutMinDegree

/-- The cardinality $|[S, \overline{S}]|$ of the edge cut between `S` and `Sᶜ` in `G`. -/
@[nolint defsWithUnderscore]
def edgeCutCard {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)).card

theorem edgeCutCard_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    edgeCutCard G S = (G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)).card := by rfl

/-- Sum-over-cut-vertices formula: `edgeCutCard G S = ∑ u ∈ S, (G.neighborFinset u \ S).card`. -/
theorem edgeCutCard_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    edgeCutCard G S = ∑ u ∈ S, (G.neighborFinset u \ S).card := by
  rw [edgeCutCard_def, ← Finset.card_sigma, eq_comm]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rw [Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hp
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2.1, u, hp.1, v, hp.2.2, rfl⟩
  · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    rw [Finset.mem_sigma, Finset.mem_sdiff] at h1 h2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.1 h2.2.2
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨hadj, u, hu, v, hv, rfl⟩ := he
    exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨hu, Finset.mem_sdiff.mpr
      ⟨by rwa [SimpleGraph.mem_neighborFinset], hv⟩⟩, rfl⟩

/-- Symmetry of edge-cut cardinality with respect to taking the complement `Finset.univ \ S`. -/
theorem edgeCutCard_univ_sdiff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    edgeCutCard G (Finset.univ \ S) = edgeCutCard G S := by
  rw [edgeCutCard_def, edgeCutCard_def]; congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩; push Not at hv; exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩; exact ⟨he, v, hv, u, fun h ↦ h hu, Sym2.eq_swap⟩

/-- The edge connectivity of `G` is at most the cardinality of any nontrivial edge cut
`[S, Sᶜ]`. -/
theorem edgeConnectivity_le_edgeCutCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty)
    (hSc : (Finset.univ \ S).Nonempty) :
    G.edgeConnectivity ≤ (edgeCutCard G S : ℕ∞) := by
  let C : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)
  have hnot : ¬ G.IsEdgeConnected (C.card + 1 : ℕ) := by
    rw [SimpleGraph.isEdgeConnected_iff]; push Not
    refine ⟨(C : Set (Sym2 V)), ?_, ?_⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast Nat.lt_succ_self C.card
    · rw [SimpleGraph.Preconnected]; push Not
      obtain ⟨u₀, hu₀⟩ := hS; obtain ⟨v₀, hv₀⟩ := hSc
      refine ⟨u₀, v₀, fun ⟨p⟩ ↦ ?_⟩
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set V) hu₀
        (Finset.mem_sdiff.mp hv₀).2
      exact (SimpleGraph.deleteEdges_adj.mp d.adj).2 (Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.deleteEdges_adj.mp d.adj).1,
          d.fst, hd1, d.snd, hd2, rfl⟩)
  rw [SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity] at hnot
  exact ENat.lt_natCast_add_one_iff.mp (by simpa [edgeCutCard_def, C] using lt_of_not_ge hnot)

/-- If a nonempty subset `S` has fewer than `G.minDegree` edges leaving `S`, then
`G.minDegree < S.card`. -/
theorem minDegree_lt_card_of_edgeCutCard_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty)
    (hcut : edgeCutCard G S < G.minDegree) : G.minDegree < S.card := by
  by_contra hle; push Not at hle
  have hterm : ∀ u ∈ S, G.minDegree + 1 - S.card ≤ (G.neighborFinset u \ S).card := fun u hu ↦ by
    have hdeg : G.minDegree ≤ (G.neighborFinset u).card := G.minDegree_le_degree u
    have hsplit : (G.neighborFinset u).card =
        (G.neighborFinset u \ S).card + (G.neighborFinset u ∩ S).card :=
      (Finset.card_sdiff_add_card_inter _ _).symm
    have hinter : (G.neighborFinset u ∩ S).card ≤ S.card - 1 := by
      have hsub : G.neighborFinset u ∩ S ⊆ S.erase u := fun w hw ↦ by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨fun hwu ↦ G.ne_of_adj hw.1 hwu.symm, hw.2⟩
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu)
    have hSc_pos : 1 ≤ S.card := hS.card_pos
    omega
  have hsum : S.card * (G.minDegree + 1 - S.card) ≤ edgeCutCard G S := by
    rw [edgeCutCard_eq_sum]
    calc S.card * (G.minDegree + 1 - S.card) = ∑ _u ∈ S, (G.minDegree + 1 - S.card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S, (G.neighborFinset u \ S).card := Finset.sum_le_sum hterm
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have h1 : 1 ≤ S.card := hS.card_pos
  have hmul : G.minDegree ≤ S.card * (G.minDegree + 1 - S.card) := by
    rw [hm, show S.card + m + 1 - S.card = m + 1 by omega]; nlinarith
  omega

end EdgeCutMinDegree

/-! ### 2. Extremal Graph for Fixed Edge Connectivity -/

section EdgeConnectivityExtremal

private lemma dotProduct_genReciprocalDistMatrix_sub_pos_of_pair_bound
    {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    {v₁ b₀ : V} (hbv : b₀ ≠ v₁) (hx_min : ∀ v, x v₁ ≤ x v)
    {A : Finset V} (hvA : v₁ ∉ A) (hbA : b₀ ∉ A)
    (hneg_loc : ∀ u v : V,
      reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v < 0 →
        (u = v₁ ∧ v ∈ A) ∨ (v = v₁ ∧ u ∈ A))
    (hneg_lb : ∀ a ∈ A,
      -(1 / 2 : ℝ) ≤ reciprocalDistMatrix G' v₁ a - reciprocalDistMatrix G v₁ a)
    (hpos_match : ∀ a ∈ A,
      (1 / 2 : ℝ) ≤ reciprocalDistMatrix G' b₀ a - reciprocalDistMatrix G b₀ a)
    {u₀ w₀ : V} (hu₀v : u₀ ≠ v₁) (hw₀v : w₀ ≠ v₁)
    (hnot_match : ¬ ((u₀ = b₀ ∧ w₀ ∈ A) ∨ (w₀ = b₀ ∧ u₀ ∈ A)))
    (hpos_extra : 0 < reciprocalDistMatrix G' u₀ w₀ - reciprocalDistMatrix G u₀ w₀) :
    0 < x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) -
      x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) := by
  let d : V → V → ℝ := fun u v ↦ reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v
  let Q : V → V → ℝ := fun u v ↦ α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * x u * x v
  let f : V × V → ℝ := fun p ↦ d p.1 p.2 * Q p.1 p.2
  have hf_sym : ∀ u v : V, f (v, u) = f (u, v) := fun u v ↦ by
    simp only [f, d, Q, reciprocalDistMatrix_apply, G'.dist_comm, G.dist_comm]; ring
  have hQ_pos : ∀ u v : V, 0 < Q u v := fun u v ↦ by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have := hx_pos u; have := hx_pos v
    have h1 : 0 < 2 * (1 - α) * x u * x v := by positivity
    have h2 : 0 ≤ α * (x u ^ 2 + x v ^ 2) := by positivity
    dsimp [Q]; linarith
  have hQ_le : ∀ a : V, Q v₁ a ≤ Q b₀ a := fun a ↦ by
    have hsq : x v₁ ^ 2 ≤ x b₀ ^ 2 := by nlinarith [hx_pos v₁, hx_min b₀]
    have h1 : α * (x v₁ ^ 2 + x a ^ 2) ≤ α * (x b₀ ^ 2 + x a ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
    have h2 : 2 * (1 - α) * x v₁ * x a ≤ 2 * (1 - α) * x b₀ * x a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx_min b₀) (by positivity))
        (hx_pos a).le
    dsimp [Q]; linarith
  let N₁ : Finset (V × V) := A.image fun a ↦ (v₁, a)
  let N₂ : Finset (V × V) := A.image fun a ↦ (a, v₁)
  let M₁ : Finset (V × V) := A.image fun a ↦ (b₀, a)
  let M₂ : Finset (V × V) := A.image fun a ↦ (a, b₀)
  have hN₁₂ : Disjoint N₁ N₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, heq⟩
    exact hvA ((Prod.mk.inj heq).1.symm ▸ ha₂)
  have hM₁₂ : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, heq⟩
    exact hbA ((Prod.mk.inj heq).1.symm ▸ ha₂)
  have hNM : Disjoint (N₁ ∪ N₂) (M₁ ∪ M₂) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_, Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_⟩,
      ⟨Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_, Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_⟩⟩
    · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact hbv (Prod.mk.inj heq).1
    · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, heq⟩; exact hvA ((Prod.mk.inj heq).1 ▸ ha₂)
    · rcases Finset.mem_image.mp h1 with ⟨_, ha₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact hbA ((Prod.mk.inj heq).1.symm ▸ ha₁)
    · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact hbv (Prod.mk.inj heq).2
  have hsum_N₁ : -(1 / 2 : ℝ) * ∑ a ∈ A, Q v₁ a ≤ ∑ p ∈ N₁, f p := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hneg_lb a ha) (hQ_pos v₁ a).le
  have hsum_N₂ : -(1 / 2 : ℝ) * ∑ a ∈ A, Q v₁ a ≤ ∑ p ∈ N₂, f p := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1), Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha ↦ by
      rw [hf_sym v₁ a]; exact mul_le_mul_of_nonneg_right (hneg_lb a ha) (hQ_pos v₁ a).le
  have hsum_M₁ : (1 / 2 : ℝ) * ∑ a ∈ A, Q b₀ a ≤ ∑ p ∈ M₁, f p := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hpos_match a ha) (hQ_pos b₀ a).le
  have hsum_M₂ : (1 / 2 : ℝ) * ∑ a ∈ A, Q b₀ a ≤ ∑ p ∈ M₂, f p := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1), Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha ↦ by
      rw [hf_sym b₀ a]; exact mul_le_mul_of_nonneg_right (hpos_match a ha) (hQ_pos b₀ a).le
  have hpair_nn : 0 ≤ ∑ p ∈ (N₁ ∪ N₂) ∪ (M₁ ∪ M₂), f p := by
    rw [Finset.sum_union hNM, Finset.sum_union hN₁₂, Finset.sum_union hM₁₂]
    have hle_sums : ∑ a ∈ A, Q v₁ a ≤ ∑ a ∈ A, Q b₀ a := Finset.sum_le_sum fun a _ ↦ hQ_le a
    linarith
  let P_rest : Finset (V × V) := Finset.univ \ ((N₁ ∪ N₂) ∪ (M₁ ∪ M₂))
  have hrest_nn : ∀ p ∈ P_rest, 0 ≤ f p := fun ⟨u, v⟩ hp ↦ by
    have hnotN : (u, v) ∉ N₁ ∪ N₂ := fun h ↦
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left _ h)
    have hd_nn : 0 ≤ d u v := by
      by_contra hlt; push Not at hlt
      rcases hneg_loc u v hlt with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · exact hnotN (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
      · exact hnotN (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
    exact mul_nonneg hd_nn (hQ_pos u v).le
  have hp₀_mem : (u₀, w₀) ∈ P_rest := by
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, Finset.mem_union]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro ((h | h) | (h | h)) <;> rw [Finset.mem_image] at h <;> obtain ⟨a, ha, heq⟩ := h <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    · exact hu₀v h1.symm
    · exact hw₀v h2.symm
    · exact hnot_match (Or.inl ⟨h1.symm, h2 ▸ ha⟩)
    · exact hnot_match (Or.inr ⟨h2.symm, h1 ▸ ha⟩)
  have hrest_pos : 0 < ∑ p ∈ P_rest, f p :=
    Finset.sum_pos' hrest_nn ⟨(u₀, w₀), hp₀_mem, mul_pos hpos_extra (hQ_pos u₀ w₀)⟩
  rw [dotProduct_genReciprocalDistMatrix_sub_eq_half_double_sum]
  change 0 < (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f (u, v)
  rw [← Fintype.sum_prod_type f,
    ← Finset.union_sdiff_of_subset (Finset.subset_univ ((N₁ ∪ N₂) ∪ (M₁ ∪ M₂))),
    Finset.sum_union Finset.disjoint_sdiff]
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hpair_nn hrest_pos)

private lemma three_le_dist_of_not_adj_of_no_common {V : Type*} {G : SimpleGraph V}
    {u v : V} (hreach : G.Reachable u v) (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hno : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v)) : 3 ≤ G.dist u v := by
  have h1 : 1 < G.dist u v := hreach.one_lt_dist_of_ne_of_not_adj hne hnadj
  have hne2 : G.dist u v ≠ 2 := by
    intro h2
    obtain ⟨p, hlen⟩ := hreach.exists_walk_length_eq_dist
    rw [h2] at hlen
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ huw rest =>
      cases rest with
      | nil => simp at hlen
      | @cons _ z _ hwz rest' =>
        cases rest' with
        | nil => exact hno w ⟨huw, hwz⟩
        | cons _ _ => simp at hlen
  omega

private lemma reciprocalDistMatrix_le_one {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) : reciprocalDistMatrix G u v ≤ 1 := by
  rw [reciprocalDistMatrix_apply]
  rcases eq_or_ne u v with rfl | huv
  · simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hG.pos_dist_of_ne huv)

private lemma reciprocalDistMatrix_le_half_of_not_adj {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    reciprocalDistMatrix G u v ≤ 1 / 2 := by
  rw [reciprocalDistMatrix_apply]
  simpa using inv_anti₀ two_pos (by exact_mod_cast hG.one_lt_dist_of_ne_of_not_adj hne hnadj)

private lemma partition_singleton_iso_and_neg_loc {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.Connected)
    {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    {S A' : Finset V} {v₁ : V} (hv₁ : v₁ ∈ S) (hA'_sub : A' ⊆ S.erase v₁)
    (hclique : ∀ u v : V, u ≠ v → (u ∈ S ↔ v ∈ S) → H.Adj u v)
    (hK₁_card : ((S.erase v₁ \ A') ∪ (H.neighborFinset v₁ ∩ (Finset.univ \ S))).card = r) :
    let Sc := Finset.univ \ S
    let B := H.neighborFinset v₁ ∩ Sc
    let K₃ := A' ∪ (Sc \ B)
    let H' := partitionCliqueUnionGraph {v₁} K₃
    Nonempty (H' ≃g extremalConnectivityGraph n r) ∧
      (∀ u v : V,
        reciprocalDistMatrix H' u v - reciprocalDistMatrix H u v < 0 →
          (u = v₁ ∧ v ∈ A') ∨ (v = v₁ ∧ u ∈ A')) ∧
      (∀ a ∈ A', -(1 / 2 : ℝ) ≤ reciprocalDistMatrix H' v₁ a - reciprocalDistMatrix H v₁ a) ∧
      (∀ u v : V, u ≠ v → ¬ ((u = v₁ ∧ v ∈ K₃) ∨ (v = v₁ ∧ u ∈ K₃)) → H'.Adj u v) := by
  intro Sc B K₃ H'
  let K₁ := (S.erase v₁ \ A') ∪ B
  have h12 : Disjoint K₁ ({v₁} : Finset V) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union]
    rintro (h1 | h2)
    · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h1).1).1 rfl
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 hv₁
  have h13 : Disjoint K₁ K₃ := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨Finset.disjoint_sdiff.symm, ?_⟩, ⟨?_, Finset.disjoint_sdiff⟩⟩
    · exact Finset.disjoint_left.mpr fun x hx hxSc ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxSc).1).2
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
    · exact Finset.disjoint_left.mpr fun x hx hxA' ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
          (Finset.mem_erase.mp (hA'_sub hxA')).2
  have h23 : Disjoint ({v₁} : Finset V) K₃ := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union]
    rintro (h1 | h2)
    · exact (Finset.mem_erase.mp (hA'_sub h1)).1 rfl
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 hv₁
  have hcov : K₁ ∪ {v₁} ∪ K₃ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true, K₁, K₃, Sc]
    by_cases hxS : x ∈ S
    · by_cases hxv : x = v₁
      · exact Or.inl (Or.inr hxv)
      · by_cases hxA : x ∈ A'
        · exact Or.inr (Or.inl hxA)
        · exact Or.inl (Or.inl (Or.inl
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxS⟩, hxA⟩)))
    · by_cases hxB : x ∈ B
      · exact Or.inl (Or.inl (Or.inr hxB))
      · exact Or.inr (Or.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩, hxB⟩))
  have hsum_card : K₁.card + ({v₁} : Finset V).card + K₃.card = n := by
    rw [← Finset.card_union_of_disjoint h12,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      hcov, Finset.card_univ, hcard]
  have hK₁_eq : K₁.card = r := hK₁_card
  have hK₃_card : K₃.card = n - r - 1 := by
    rw [hK₁_eq, Finset.card_singleton] at hsum_card; omega
  obtain ⟨iso⟩ := nonempty_iso_splitCliqueUnionGraph_partitionCliqueUnionGraph h12 h13 h23 hcov
    hK₁_eq (Finset.card_singleton v₁) hK₃_card
  rw [← extremalConnectivityGraph_def] at iso
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < K₁.card)
  have hk0 : ∃ k : V, k ∉ ({v₁} : Finset V) ∧ k ∉ K₃ :=
    ⟨w₀, Finset.disjoint_left.mp h12 hw₀, Finset.disjoint_left.mp h13 hw₀⟩
  have hdistH' : ∀ u v : V, H'.dist u v =
      if u = v then 0 else if (u = v₁ ∧ v ∈ K₃) ∨ (u ∈ K₃ ∧ v = v₁) then 2 else 1 := fun u v ↦ by
    simpa only [Finset.mem_singleton] using dist_partitionCliqueUnionGraph hk0 u v
  have hH'_dist_v₁ : ∀ w ∈ K₃, H'.dist v₁ w = 2 := fun w hw ↦ by
    have hne : v₁ ≠ w := fun h ↦ (Finset.disjoint_left.mp h23 (Finset.mem_singleton_self v₁))
      (h ▸ hw)
    rw [hdistH']; simp [hne, hw]
  have hH'_adj_of_ne : ∀ u v : V, u ≠ v →
      ¬ ((u = v₁ ∧ v ∈ K₃) ∨ (v = v₁ ∧ u ∈ K₃)) → H'.Adj u v := fun u v huv hnot ↦ by
    rw [partitionCliqueUnionGraph_adj]; refine ⟨huv, ?_⟩
    simp only [Finset.mem_singleton]
    rintro (⟨rfl, hv⟩ | ⟨hu, rfl⟩); exacts [hnot (Or.inl ⟨rfl, hv⟩), hnot (Or.inr ⟨rfl, hu⟩)]
  have hneg_loc : ∀ u v : V,
      reciprocalDistMatrix H' u v - reciprocalDistMatrix H u v < 0 →
        (u = v₁ ∧ v ∈ A') ∨ (v = v₁ ∧ u ∈ A') := fun u v hlt ↦ by
    by_contra hnot_A
    rcases eq_or_ne u v with rfl | huv
    · simp at hlt
    · by_cases hpair : (u = v₁ ∧ v ∈ K₃) ∨ (v = v₁ ∧ u ∈ K₃)
      · have hd' : reciprocalDistMatrix H' u v = (1 / 2 : ℝ) := by
          rw [reciprocalDistMatrix_apply]
          rcases hpair with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
          · rw [hH'_dist_v₁ v hv]; norm_num
          · rw [H'.dist_comm, hH'_dist_v₁ u hu]; norm_num
        have hnadj_H : ¬ H.Adj u v := by
          rcases hpair with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
          · rcases Finset.mem_union.mp hv with hvA | hvC
            · exact absurd (Or.inl ⟨rfl, hvA⟩) hnot_A
            · exact fun hadj ↦ (Finset.mem_sdiff.mp hvC).2 (Finset.mem_inter.mpr
                ⟨by rwa [SimpleGraph.mem_neighborFinset], (Finset.mem_sdiff.mp hvC).1⟩)
          · rcases Finset.mem_union.mp hu with huA | huC
            · exact absurd (Or.inr ⟨rfl, huA⟩) hnot_A
            · exact fun hadj ↦ (Finset.mem_sdiff.mp huC).2 (Finset.mem_inter.mpr
                ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm,
                  (Finset.mem_sdiff.mp huC).1⟩)
        linarith [reciprocalDistMatrix_le_half_of_not_adj hH huv hnadj_H]
      · have hd' : reciprocalDistMatrix H' u v = 1 :=
          reciprocalDistMatrix_apply_of_adj (hH'_adj_of_ne u v huv hpair)
        linarith [reciprocalDistMatrix_le_one hH u v]
  have hneg_lb : ∀ a ∈ A',
      -(1 / 2 : ℝ) ≤ reciprocalDistMatrix H' v₁ a - reciprocalDistMatrix H v₁ a := fun a ha ↦ by
    have ha_e := hA'_sub ha
    have hH'_d : reciprocalDistMatrix H' v₁ a = (1 / 2 : ℝ) := by
      rw [reciprocalDistMatrix_apply, hH'_dist_v₁ a (Finset.mem_union_left _ ha)]; norm_num
    have hH_d : reciprocalDistMatrix H v₁ a = 1 := reciprocalDistMatrix_apply_of_adj
      (hclique v₁ a (Finset.mem_erase.mp ha_e).1.symm
        ⟨fun _ ↦ (Finset.mem_erase.mp ha_e).2, fun _ ↦ hv₁⟩)
    linarith
  exact ⟨⟨iso⟩, hneg_loc, hneg_lb, hH'_adj_of_ne⟩

private lemma case1_strict_lt_of_min_perron_full_cut {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.Connected)
    {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    {S : Finset V} {v₁ : V} (hv₁ : v₁ ∈ S) (hS_card : r + 2 ≤ S.card)
    (hSc_card : r + 2 ≤ (Finset.univ \ S).card)
    (hno_other : ∀ u ∈ S.erase v₁, ∀ w ∈ Finset.univ \ S, ¬ H.Adj u w)
    (hclique : ∀ u v : V, u ≠ v → (u ∈ S ↔ v ∈ S) → H.Adj u v)
    (hB_card : (H.neighborFinset v₁ ∩ (Finset.univ \ S)).card = r)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx_min : ∀ v : V,
      Connected.genReciprocalDistPerronVec hH hα0 hα1 v₁ ≤
        Connected.genReciprocalDistPerronVec hH hα0 hα1 v) :
    genReciprocalDistSpectralRadius α H <
      genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) := by
  let Sc := Finset.univ \ S
  let A := S.erase v₁
  let B := H.neighborFinset v₁ ∩ Sc
  let C := Sc \ B
  have hK₁_eq : (S.erase v₁ \ A) ∪ B = B := by rw [Finset.sdiff_self, Finset.empty_union]
  have hK₁_card : ((S.erase v₁ \ A) ∪ B).card = r := by rw [hK₁_eq]; exact hB_card
  obtain ⟨⟨iso⟩, hneg_loc, hneg_lb, hH'_adj_of_ne⟩ :=
    partition_singleton_iso_and_neg_loc hH hcard hr1 hv₁ Finset.Subset.rfl hclique hK₁_card
  let H' := partitionCliqueUnionGraph {v₁} (A ∪ C)
  have hS_ge : r + 2 ≤ S.card := hS_card
  have hSc_ge : r + 2 ≤ Sc.card := hSc_card
  have hB_eq : B.card = r := hB_card
  have hA_eq : A.card = S.card - 1 := Finset.card_erase_of_mem hv₁
  have hC_eq : C.card = Sc.card - B.card := Finset.card_sdiff_of_subset Finset.inter_subset_right
  have hB_le : B.card ≤ Sc.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hb₀_Sc : b₀ ∈ Sc := (Finset.mem_inter.mp hb₀).2
  have hb₀_nS : b₀ ∉ S := (Finset.mem_sdiff.mp hb₀_Sc).2
  have hb₀_nv₁ : b₀ ≠ v₁ := fun h ↦ by subst h; exact hb₀_nS hv₁
  have hc₀_Sc : c₀ ∈ Sc := (Finset.mem_sdiff.mp hc₀).1
  have hc₀_nS : c₀ ∉ S := (Finset.mem_sdiff.mp hc₀_Sc).2
  have hc₀_nv₁ : c₀ ≠ v₁ := fun h ↦ by subst h; exact hc₀_nS hv₁
  have ha₀_S : a₀ ∈ S := (Finset.mem_erase.mp ha₀).2
  have ha₀_nv₁ : a₀ ≠ v₁ := (Finset.mem_erase.mp ha₀).1
  have hpos_match : ∀ a ∈ A,
      (1 / 2 : ℝ) ≤ reciprocalDistMatrix H' b₀ a - reciprocalDistMatrix H b₀ a := fun a ha ↦ by
    have hba_ne : b₀ ≠ a := fun h ↦ hb₀_nS (h ▸ (Finset.mem_erase.mp ha).2)
    have hH'_adj : H'.Adj b₀ a := by
      refine hH'_adj_of_ne b₀ a hba_ne ?_
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hb₀_nv₁ h
      · exact hb₀_nS ((Finset.mem_erase.mp ((Finset.mem_union.mp h).resolve_right
          fun hc ↦ (Finset.mem_sdiff.mp hc).2 hb₀)).2)
    have hH'_d : reciprocalDistMatrix H' b₀ a = 1 := reciprocalDistMatrix_apply_of_adj hH'_adj
    linarith [reciprocalDistMatrix_le_half_of_not_adj hH hba_ne
      (fun h ↦ hno_other a ha b₀ hb₀_Sc h.symm)]
  have hac_ne : a₀ ≠ c₀ := fun h ↦ hc₀_nS (h ▸ ha₀_S)
  have hpos_extra : 0 < reciprocalDistMatrix H' a₀ c₀ - reciprocalDistMatrix H a₀ c₀ := by
    have hH'_ac : H'.Adj a₀ c₀ := by
      refine hH'_adj_of_ne a₀ c₀ hac_ne ?_
      rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [ha₀_nv₁ h, hc₀_nv₁ h]
    have hH'_d : reciprocalDistMatrix H' a₀ c₀ = 1 := reciprocalDistMatrix_apply_of_adj hH'_ac
    have hno_common : ∀ w : V, ¬ (H.Adj a₀ w ∧ H.Adj w c₀) := fun w ⟨haw, hwc⟩ ↦ by
      by_cases hwS : w ∈ S
      · by_cases hwv : w = v₁
        · subst hwv
          exact (Finset.mem_sdiff.mp hc₀).2 (Finset.mem_inter.mpr
            ⟨by rwa [SimpleGraph.mem_neighborFinset], hc₀_Sc⟩)
        · exact hno_other w (Finset.mem_erase.mpr ⟨hwv, hwS⟩) c₀ hc₀_Sc hwc
      · exact hno_other a₀ ha₀ w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩) haw
    have h3 : 3 ≤ H.dist a₀ c₀ :=
      three_le_dist_of_not_adj_of_no_common (hH a₀ c₀) hac_ne
        (hno_other a₀ ha₀ c₀ hc₀_Sc) hno_common
    have hH_d : reciprocalDistMatrix H a₀ c₀ ≤ (1 / 3 : ℝ) := by
      rw [reciprocalDistMatrix_apply]
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast h3)
    linarith
  have hdot_pos := dotProduct_genReciprocalDistMatrix_sub_pos_of_pair_bound hα0 hα1
    (Connected.genReciprocalDistPerronVec_pos hH hα0 hα1) hb₀_nv₁ hx_min
    (Finset.notMem_erase v₁ S) (fun h ↦ hb₀_nS (Finset.mem_erase.mp h).2)
    hneg_loc hneg_lb hpos_match ha₀_nv₁ hc₀_nv₁
    (by
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hb₀_nS (h1 ▸ ha₀_S)
      · exact (Finset.mem_sdiff.mp hc₀).2 (h1 ▸ hb₀))
    hpos_extra
  have hlt := genReciprocalDistSpectralRadius_lt_of_dotProduct_sub_pos hα0 hα1.le
    (Connected.genReciprocalDistPerronVec_dotProduct_self hH hα0 hα1)
    (Connected.genReciprocalDistMatrix_mulVec_perronVec hH hα0 hα1) hdot_pos
  rwa [Iso.genReciprocalDistSpectralRadius_eq iso α] at hlt

private lemma case2_strict_lt_of_min_perron_partial_cut {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.Connected)
    {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    {S : Finset V} {v₁ : V} (hv₁ : v₁ ∈ S) (hS_card : r + 2 ≤ S.card)
    (hSc_card : r + 2 ≤ (Finset.univ \ S).card)
    (hclique : ∀ u v : V, u ≠ v → (u ∈ S ↔ v ∈ S) → H.Adj u v)
    (hcut : edgeCutCard H S = r)
    (ht_lt : (H.neighborFinset v₁ ∩ (Finset.univ \ S)).card < r)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx_min : ∀ v : V,
      Connected.genReciprocalDistPerronVec hH hα0 hα1 v₁ ≤
        Connected.genReciprocalDistPerronVec hH hα0 hα1 v) :
    genReciprocalDistSpectralRadius α H <
      genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) := by
  let Sc := Finset.univ \ S
  let B := H.neighborFinset v₁ ∩ Sc
  let t := B.card
  have hsum_split :
      edgeCutCard H S = t + ∑ u ∈ S.erase v₁, (H.neighborFinset u ∩ Sc).card := by
    rw [edgeCutCard_eq_sum]
    have hterm : ∀ u ∈ S, (H.neighborFinset u \ S).card = (H.neighborFinset u ∩ Sc).card :=
      fun u _ ↦ by congr 1; ext w; simp [Sc, Finset.mem_sdiff, Finset.mem_inter]
    rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hv₁]
  have hrem_sum : ∑ u ∈ S.erase v₁, (H.neighborFinset u ∩ Sc).card = r - t := by omega
  let hasNbr := (S.erase v₁).filter fun u ↦ (H.neighborFinset u ∩ Sc).Nonempty
  let noNbr := (S.erase v₁).filter fun u ↦ ¬ (H.neighborFinset u ∩ Sc).Nonempty
  have hhasNbr_le : hasNbr.card ≤ r - t := by
    calc hasNbr.card = ∑ _u ∈ hasNbr, 1 := by simp
      _ ≤ ∑ u ∈ hasNbr, (H.neighborFinset u ∩ Sc).card :=
        Finset.sum_le_sum fun u hu ↦ Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u ∈ S.erase v₁, (H.neighborFinset u ∩ Sc).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = r - t := hrem_sum
  have hpart_erase : hasNbr.card + noNbr.card = (S.erase v₁).card :=
    Finset.card_filter_add_card_filter_not _
  have hS_erase_card : (S.erase v₁).card = S.card - 1 := Finset.card_erase_of_mem hv₁
  have hnoNbr_ge : S.card - 1 - (r - t) ≤ noNbr.card := by omega
  obtain ⟨VF, hVF_sub, hVF_card⟩ := Finset.exists_subset_card_eq hnoNbr_ge
  have hVF_sub_erase : VF ⊆ S.erase v₁ := hVF_sub.trans (Finset.filter_subset _ _)
  let VF' := (S.erase v₁) \ VF
  have hVF'_card : VF'.card = r - t := by
    rw [Finset.card_sdiff_of_subset hVF_sub_erase, hS_erase_card, hVF_card]; omega
  have hVF_pos : 1 ≤ VF.card := by omega
  have hdisj_VF'_B : Disjoint VF' B := Finset.disjoint_left.mpr fun x hx hB ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hB).2).2
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
  have hK₁_card : (VF' ∪ B).card = r := by
    rw [Finset.card_union_of_disjoint hdisj_VF'_B, hVF'_card]
    change (r - t) + t = r; omega
  obtain ⟨⟨iso⟩, hneg_loc, hneg_lb, hH'_adj_of_ne⟩ :=
    partition_singleton_iso_and_neg_loc hH hcard hr1 hv₁ hVF_sub_erase hclique hK₁_card
  let H'' := partitionCliqueUnionGraph {v₁} (VF ∪ (Sc \ B))
  have hVF_nadj_Sc : ∀ f ∈ VF, ∀ j ∈ Sc, ¬ H.Adj j f := fun f hf j hj hadj ↦
    (Finset.mem_filter.mp (hVF_sub hf)).2 ⟨j, Finset.mem_inter.mpr
      ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm, hj⟩⟩
  have hpos_Sc_VF : ∀ j ∈ Sc, ∀ f ∈ VF,
      (1 / 2 : ℝ) ≤ reciprocalDistMatrix H'' j f - reciprocalDistMatrix H j f := fun j hj f hf ↦ by
    have hf_e := hVF_sub_erase hf
    have hj_nS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hjf_ne : j ≠ f := fun h ↦ hj_nS (h ▸ (Finset.mem_erase.mp hf_e).2)
    have hH''_adj : H''.Adj j f := by
      refine hH'_adj_of_ne j f hjf_ne ?_
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hj_nS (h ▸ hv₁)
      · exact (Finset.mem_erase.mp hf_e).1 h
    have hH''_d : reciprocalDistMatrix H'' j f = 1 := reciprocalDistMatrix_apply_of_adj hH''_adj
    linarith [reciprocalDistMatrix_le_half_of_not_adj hH hjf_ne (hVF_nadj_Sc f hf j hj)]
  have hSc_ge : r + 2 ≤ Sc.card := hSc_card
  obtain ⟨b₀, hb₀_Sc⟩ := Finset.card_pos.mp (by omega : 0 < Sc.card)
  obtain ⟨c₀, hc₀_Sc⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hb₀_Sc]; omega : 0 < (Sc.erase b₀).card)
  have hc₀_ne_b₀ : c₀ ≠ b₀ := (Finset.mem_erase.mp hc₀_Sc).1
  have hc₀_Sc' : c₀ ∈ Sc := (Finset.mem_erase.mp hc₀_Sc).2
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp hVF_pos
  have hf₀_nv₁ : f₀ ≠ v₁ := (Finset.mem_erase.mp (hVF_sub_erase hf₀)).1
  have hb₀_nS : b₀ ∉ S := (Finset.mem_sdiff.mp hb₀_Sc).2
  have hc₀_nS : c₀ ∉ S := (Finset.mem_sdiff.mp hc₀_Sc').2
  have hb₀_nv₁ : b₀ ≠ v₁ := fun h ↦ by subst h; exact hb₀_nS hv₁
  have hc₀_nv₁ : c₀ ≠ v₁ := fun h ↦ by subst h; exact hc₀_nS hv₁
  have hdot_pos := dotProduct_genReciprocalDistMatrix_sub_pos_of_pair_bound hα0 hα1
    (Connected.genReciprocalDistPerronVec_pos hH hα0 hα1) hb₀_nv₁ hx_min
    (fun h ↦ Finset.notMem_erase v₁ S (hVF_sub_erase h))
    (fun h ↦ hb₀_nS (Finset.mem_erase.mp (hVF_sub_erase h)).2)
    hneg_loc hneg_lb (hpos_Sc_VF b₀ hb₀_Sc) hc₀_nv₁ hf₀_nv₁
    (by
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hc₀_ne_b₀ h1
      · exact hb₀_nS (h1 ▸ (Finset.mem_erase.mp (hVF_sub_erase hf₀)).2))
    (lt_of_lt_of_le (by norm_num) (hpos_Sc_VF c₀ hc₀_Sc' f₀ hf₀))
  have hlt := genReciprocalDistSpectralRadius_lt_of_dotProduct_sub_pos hα0 hα1.le
    (Connected.genReciprocalDistPerronVec_dotProduct_self hH hα0 hα1)
    (Connected.genReciprocalDistMatrix_mulVec_perronVec hH hα0 hα1) hdot_pos
  rwa [Iso.genReciprocalDistSpectralRadius_eq iso α] at hlt

private lemma exists_edge_cut_of_edgeConnectivity_eq_of_lt_minDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hconn : G.edgeConnectivity = (r : ℕ∞)) (hlt_deg : r < G.minDegree) :
    ∃ S : Finset V, S.Nonempty ∧ (Finset.univ \ S).Nonempty ∧ edgeCutCard G S = r ∧
      r + 2 ≤ S.card ∧ r + 2 ≤ (Finset.univ \ S).card := by
  classical
  have hnot : ¬ G.IsEdgeConnected (r + 1 : ℕ) := by
    rw [SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity, hconn]
    exact_mod_cast (by omega : ¬ r + 1 ≤ r)
  rw [SimpleGraph.isEdgeConnected_iff] at hnot; push Not at hnot
  obtain ⟨E₀, hE₀_lt, hE₀_npre⟩ := hnot
  have hE₀_fin : E₀.Finite := Set.encard_lt_top_iff.mp (hE₀_lt.trans (ENat.natCast_lt_top _))
  let E_fin : Finset (Sym2 V) := hE₀_fin.toFinset
  have hE_card : E_fin.card ≤ r := by
    rw [← Set.Finite.coe_toFinset hE₀_fin, Set.encard_coe_eq_coe_finsetCard] at hE₀_lt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hE₀_lt)
  rw [SimpleGraph.Preconnected] at hE₀_npre; push Not at hE₀_npre
  obtain ⟨u₀, v₀, hnot_reach⟩ := hE₀_npre
  let S : Finset V := Finset.univ.filter fun w ↦ (G.deleteEdges E₀).Reachable u₀ w
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
  have hv₀ : v₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun h ↦ hnot_reach (Finset.mem_filter.mp h).2⟩
  have hcut_le : edgeCutCard G S ≤ E_fin.card := by
    rw [edgeCutCard_def]
    refine Finset.card_le_card fun e he ↦ ?_
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨hadj, u, hu, v, hv, rfl⟩ := he
    rw [Set.Finite.mem_toFinset]
    by_contra hnotin
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2.trans
        (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnotin⟩).reachable⟩)
  have hcut_ge : r ≤ edgeCutCard G S := by
    have hle := edgeConnectivity_le_edgeCutCard G ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩
    rw [hconn] at hle; exact_mod_cast hle
  have hcut_eq : edgeCutCard G S = r := le_antisymm (hcut_le.trans hE_card) hcut_ge
  have hS_gt : G.minDegree < S.card := minDegree_lt_card_of_edgeCutCard_lt ⟨u₀, hu₀⟩ (by omega)
  have hSc_gt : G.minDegree < (Finset.univ \ S).card := by
    apply minDegree_lt_card_of_edgeCutCard_lt ⟨v₀, hv₀⟩; rw [edgeCutCard_univ_sdiff]; omega
  exact ⟨S, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hcut_eq, by omega, by omega⟩

/-- Among all graphs of order `n` and edge connectivity `r` (`1 ≤ r ≤ n - 2`),
`extremalConnectivityGraph n r` is the unique graph maximizing `ρ(RD_α(G))` for `0 ≤ α < 1`. -/
theorem max_spectralRadius_of_edgeConnectivity_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ n)
    (hconn : G.edgeConnectivity = (r : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G ≤
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) ∧
      (genReciprocalDistSpectralRadius α G =
          genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) ↔
        Nonempty (G ≃g extremalConnectivityGraph n r)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hG : G.Connected :=
    ⟨SimpleGraph.isEdgeConnected_one.mp
      ((SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity (k := 1)).mpr
        (by rw [hconn]; exact_mod_cast hr1))⟩
  have hr_le_deg : r ≤ G.minDegree := by
    have hle := G.edgeConnectivity_le_minDegree; rw [hconn] at hle; exact_mod_cast hle
  rcases eq_or_lt_of_le hr_le_deg with hdeg_eq | hdeg_lt
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hdeg_v : G.degree v = r := by rw [← hv, ← hdeg_eq]
    let S₁ := G.neighborFinset v
    let S₂ : Finset V := {v}
    let S₃ := Finset.univ \ insert v S₁
    have h12 : Disjoint S₁ S₂ := Finset.disjoint_singleton_right.mpr
      fun h ↦ G.ne_of_adj (by rwa [SimpleGraph.mem_neighborFinset] at h) rfl
    have h13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun x hx1 hx3 ↦
      (Finset.mem_sdiff.mp hx3).2 (Finset.mem_insert_of_mem hx1)
    have h23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun x hx2 hx3 ↦
      (Finset.mem_sdiff.mp hx3).2 ((Finset.mem_singleton.mp hx2) ▸ Finset.mem_insert_self v S₁)
    have hcov : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
      ext x; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_univ, iff_true]; tauto
    have hsum_card : S₁.card + S₂.card + S₃.card = n := by
      rw [← Finset.card_union_of_disjoint h12,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        hcov, Finset.card_univ, hcard]
    have hS₃_card : S₃.card = n - r - 1 := by
      rw [show S₁.card = r from hdeg_v, Finset.card_singleton] at hsum_card; omega
    let H := partitionCliqueUnionGraph S₂ S₃
    have hGH : G ≤ H := fun {x y} hadj ↦ (partitionCliqueUnionGraph_adj S₂ S₃ x y).mpr ⟨hadj.ne, by
      rintro (⟨hx2, hy3⟩ | ⟨hx3, hy2⟩)
      · obtain rfl := Finset.mem_singleton.mp hx2
        exact (Finset.mem_sdiff.mp hy3).2
          (Finset.mem_insert_of_mem (by rwa [SimpleGraph.mem_neighborFinset]))
      · obtain rfl := Finset.mem_singleton.mp hy2
        exact (Finset.mem_sdiff.mp hx3).2
          (Finset.mem_insert_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm))⟩
    obtain ⟨iso⟩ := nonempty_iso_splitCliqueUnionGraph_partitionCliqueUnionGraph h12 h13 h23 hcov
      hdeg_v (Finset.card_singleton v) hS₃_card
    rw [← extremalConnectivityGraph_def] at iso
    have hle := Connected.genReciprocalDistSpectralRadius_mono_of_le hG hGH hα0 hα1.le
    rw [Iso.genReciprocalDistSpectralRadius_eq iso α] at hle
    refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨isoG⟩ ↦ Iso.genReciprocalDistSpectralRadius_eq isoG α⟩⟩
    rw [← Iso.genReciprocalDistSpectralRadius_eq iso α] at heq
    exact ⟨(Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le hG hGH hα0 hα1).mp heq ▸
      iso⟩
  · obtain ⟨S₀, _, _, hcut₀, hS₀_card, hSc₀_card⟩ :=
      exists_edge_cut_of_edgeConnectivity_eq_of_lt_minDegree hconn hdeg_lt
    let H : SimpleGraph V :=
      { Adj := fun u v ↦ u ≠ v ∧ (G.Adj u v ∨ (u ∈ S₀ ↔ v ∈ S₀))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun ha ↦ Or.inl ha.symm)
          (fun heq ↦ Or.inr heq.symm)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hGH : G ≤ H := fun _ _ hadj ↦ ⟨hadj.ne, Or.inl hadj⟩
    have hH : H.Connected := hG.mono hGH
    have hcut_H : edgeCutCard H S₀ = r := by
      rw [← hcut₀, edgeCutCard_def, edgeCutCard_def]; congr 1; ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.eq_iff]
        constructor
        · rintro ⟨⟨_, hadj⟩, a, ha, b, hb, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;>
            exact ⟨hadj.resolve_right (by simp [ha, hb]), _, ha, _, hb, by tauto⟩
        · rintro ⟨hadj, a, ha, b, hb, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;>
            exact ⟨⟨hadj.ne, Or.inl hadj⟩, _, ha, _, hb, by tauto⟩
    let x := Connected.genReciprocalDistPerronVec hH hα0 hα1
    obtain ⟨v₁, -, hv₁_min⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    have hx_min : ∀ v : V, x v₁ ≤ x v := fun v ↦ hv₁_min v (Finset.mem_univ v)
    let S := if v₁ ∈ S₀ then S₀ else Finset.univ \ S₀
    let Sc := Finset.univ \ S
    have hv₁_mem : v₁ ∈ S := by
      dsimp [S]; split_ifs with h; exacts [h, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩]
    have hS_card : r + 2 ≤ S.card := by dsimp [S]; split_ifs <;> assumption
    have hSc_card : r + 2 ≤ Sc.card := by
      dsimp [Sc, S]; split_ifs with h
      · exact hSc₀_card
      · rw [show Finset.univ \ (Finset.univ \ S₀) = S₀ by ext w; simp]; exact hS₀_card
    have hcut_S : edgeCutCard H S = r := by
      dsimp [S]; split_ifs; exacts [hcut_H, (edgeCutCard_univ_sdiff H S₀).trans hcut_H]
    have hclique : ∀ u v : V, u ≠ v → (u ∈ S ↔ v ∈ S) → H.Adj u v := fun u v hne heq ↦ by
      refine ⟨hne, Or.inr ?_⟩; dsimp [S] at heq; split_ifs at heq
      · exact heq
      · simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not] using heq
    have hsum_split :
        edgeCutCard H S = (H.neighborFinset v₁ ∩ Sc).card +
          ∑ u ∈ S.erase v₁, (H.neighborFinset u ∩ Sc).card := by
      rw [edgeCutCard_eq_sum]
      have hterm : ∀ u ∈ S, (H.neighborFinset u \ S).card =
          (H.neighborFinset u ∩ Sc).card := fun u _ ↦ by
        congr 1; ext w; simp [Sc, Finset.mem_sdiff, Finset.mem_inter]
      rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hv₁_mem]
    have ht_le : (H.neighborFinset v₁ ∩ Sc).card ≤ r := by omega
    have hlt_H : genReciprocalDistSpectralRadius α H <
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) := by
      rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
      · have hno_other : ∀ u ∈ S.erase v₁, ∀ w ∈ Sc, ¬ H.Adj u w := by
          have hsum0 : ∑ u ∈ S.erase v₁, (H.neighborFinset u ∩ Sc).card = 0 := by omega
          intro u hu w hw hadj
          have h0 := Finset.sum_eq_zero_iff.mp hsum0 u hu
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
          exact h0 w (Finset.mem_inter.mpr ⟨by rwa [SimpleGraph.mem_neighborFinset], hw⟩)
        exact case1_strict_lt_of_min_perron_full_cut hH hcard hr1 hv₁_mem hS_card hSc_card
          hno_other hclique ht_eq hα0 hα1 hx_min
      · exact case2_strict_lt_of_min_perron_partial_cut hH hcard hr1 hv₁_mem hS_card hSc_card
          hclique hcut_S ht_lt hα0 hα1 hx_min
    have hlt_G : genReciprocalDistSpectralRadius α G <
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) :=
      lt_of_le_of_lt
        (Connected.genReciprocalDistSpectralRadius_mono_of_le hG hGH hα0 hα1.le) hlt_H
    exact ⟨hlt_G.le, ⟨fun heq ↦ absurd heq hlt_G.ne, fun ⟨iso⟩ ↦
      absurd (Iso.genReciprocalDistSpectralRadius_eq iso α) hlt_G.ne⟩⟩

/-- Upper-bound projection for fixed edge connectivity. -/
theorem genReciprocalDistSpectralRadius_le_of_edgeConnectivity_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    (hr2 : r + 2 ≤ n) (hconn : G.edgeConnectivity = (r : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G ≤
      genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) :=
  (max_spectralRadius_of_edgeConnectivity_eq hcard hr1 hr2 hconn hα0 hα1).1

/-- Equality characterization projection for fixed edge connectivity. -/
theorem genReciprocalDistSpectralRadius_eq_of_edgeConnectivity_eq_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n r : ℕ} (hcard : Fintype.card V = n) (hr1 : 1 ≤ r)
    (hr2 : r + 2 ≤ n) (hconn : G.edgeConnectivity = (r : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G =
        genReciprocalDistSpectralRadius α (extremalConnectivityGraph n r) ↔
      Nonempty (G ≃g extremalConnectivityGraph n r) :=
  (max_spectralRadius_of_edgeConnectivity_eq hcard hr1 hr2 hconn hα0 hα1).2

end EdgeConnectivityExtremal

end Papers.arxiv_2204_03787

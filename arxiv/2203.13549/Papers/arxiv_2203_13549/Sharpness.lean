module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v3), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_13549.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Sharpness Construction for Cycles with Independent Complement

Formalizes the sharpness construction in Section 3 (Claim 6) of Nikolai Karol,
*An existence criterion for a cycle such that the vertex set beyond this cycle is independent*
(`arXiv:2203.13549v3`, `publicationeng21.11.tex`).

For any `n ≥ 8` and `2 < ν` with `3 * ν < n + 2`, the graph
`Papers.arxiv_2203_13549.sharpnessGraph n ν` on `Fin n` partitions the vertices into two
non-adjacent hub vertices `{0, 1}` and three cliques `A₁` (`[2, ν + 1)`), `A₂` (`[ν + 1, 2 * ν)`),
and `A₃` (`[2 * ν, n)`), with all edges between `{0, 1}` and `A₁ ∪ A₂ ∪ A₃` and no edges between
distinct cliques. This graph is `2`-vertex-connected with minimum degree `ν`, yet admits no cycle
whose complement is an independent set.

## Main declarations

- `Papers.arxiv_2203_13549.sharpnessGraph`: the sharpness graph on `Fin n` with parameter `ν`.
- `Papers.arxiv_2203_13549.sharpnessGraph_def`, `Papers.arxiv_2203_13549.sharpnessGraph_adj`,
  `Papers.arxiv_2203_13549.instDecidableRelAdjSharpnessGraph`: defining API and decidable adjacency.
- `Papers.arxiv_2203_13549.sharpnessGraph_isVertexConnected_two`: `sharpnessGraph n ν` is
  `2`-vertex-connected.
- `Papers.arxiv_2203_13549.sharpnessGraph_minDegree`: `sharpnessGraph n ν` has minimum degree `ν`.
- `Papers.arxiv_2203_13549.sharpnessGraph_not_hasIndepComplementCycle`: `sharpnessGraph n ν` admits
  no cycle with independent complement (`¬ HasIndepComplementCycle (sharpnessGraph n ν)`).
- `Papers.arxiv_2203_13549.exists_sharpness_graph`,
  `Papers.arxiv_2203_13549.exists_sharpness_graph_real`: existential sharpness statements
  (Claim 6).
- `Papers.arxiv_2203_13549.sharpnessGraph_eight_three_witness`: concrete witness for `n = 8, ν = 3`.

## Source correspondence

- Claim 6 (`publicationeng21.11.tex`, Section 3): `Papers.arxiv_2203_13549.exists_sharpness_graph`,
  `Papers.arxiv_2203_13549.exists_sharpness_graph_real`, proved via
  `Papers.arxiv_2203_13549.sharpnessGraph`,
  `Papers.arxiv_2203_13549.sharpnessGraph_isVertexConnected_two`,
  `Papers.arxiv_2203_13549.sharpnessGraph_minDegree`, and
  `Papers.arxiv_2203_13549.sharpnessGraph_not_hasIndepComplementCycle`.
- Figure 21 (`publicationeng21.11.tex`, `n = 8, ν = 3`):
  `Papers.arxiv_2203_13549.sharpnessGraph_eight_three_witness`.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2203_13549

/-- The sharpness graph on `Fin n` with parameter `ν`: hub vertices `{0, 1}` are adjacent to all
non-hub vertices (and not to each other), while the remaining vertices are partitioned into three
cliques `[2, ν + 1)`, `[ν + 1, 2 * ν)`, and `[2 * ν, n)` with no edges between distinct cliques. -/
def sharpnessGraph (n ν : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      (((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)) ∨
        ((2 ≤ u.val ∧ u.val < ν + 1) ∧ (2 ≤ v.val ∧ v.val < ν + 1)) ∨
        ((ν + 1 ≤ u.val ∧ u.val < 2 * ν) ∧ (ν + 1 ≤ v.val ∧ v.val < 2 * ν)) ∨
        (2 * ν ≤ u.val ∧ 2 * ν ≤ v.val))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inl (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Unfolding lemma for adjacency in `sharpnessGraph`. -/
theorem sharpnessGraph_def (n ν : ℕ) (u v : Fin n) :
    (sharpnessGraph n ν).Adj u v ↔
      u ≠ v ∧
        (((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)) ∨
          ((2 ≤ u.val ∧ u.val < ν + 1) ∧ (2 ≤ v.val ∧ v.val < ν + 1)) ∨
          ((ν + 1 ≤ u.val ∧ u.val < 2 * ν) ∧ (ν + 1 ≤ v.val ∧ v.val < 2 * ν)) ∨
          (2 * ν ≤ u.val ∧ 2 * ν ≤ v.val)) :=
  Iff.rfl

@[simp, grind =]
theorem sharpnessGraph_adj {n ν : ℕ} {u v : Fin n} :
    (sharpnessGraph n ν).Adj u v ↔
      u ≠ v ∧
        (((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)) ∨
          ((2 ≤ u.val ∧ u.val < ν + 1) ∧ (2 ≤ v.val ∧ v.val < ν + 1)) ∨
          ((ν + 1 ≤ u.val ∧ u.val < 2 * ν) ∧ (ν + 1 ≤ v.val ∧ v.val < 2 * ν)) ∨
          (2 * ν ≤ u.val ∧ 2 * ν ≤ v.val)) :=
  Iff.rfl

/-- Decidable adjacency relation for `sharpnessGraph`. -/
instance instDecidableRelAdjSharpnessGraph (n ν : ℕ) :
    DecidableRel (sharpnessGraph n ν).Adj := fun u v ↦ by
  rw [sharpnessGraph_adj]
  infer_instance

private lemma sharpnessGraph_adj_of_hub_nonhub {n ν : ℕ} {u v : Fin n}
    (hu : u.val < 2) (hv : 2 ≤ v.val) : (sharpnessGraph n ν).Adj u v := by
  refine sharpnessGraph_adj.mpr ⟨?_, Or.inl (Or.inl ⟨hu, hv⟩)⟩
  intro h
  have : u.val = v.val := congrArg Fin.val h
  omega

private lemma sharpnessGraph_adj_of_nonhub_hub {n ν : ℕ} {u v : Fin n}
    (hu : 2 ≤ u.val) (hv : v.val < 2) : (sharpnessGraph n ν).Adj u v :=
  (sharpnessGraph_adj_of_hub_nonhub hv hu).symm

/-- For `n ≥ 8`, `2 < ν`, and `3 * ν < n + 2`, the sharpness graph `sharpnessGraph n ν` is
`2`-vertex-connected. -/
theorem sharpnessGraph_isVertexConnected_two {n ν : ℕ}
    (hn : 8 ≤ n) (hν₁ : 2 < ν) (hν₂ : 3 * ν < n + 2) :
    (sharpnessGraph n ν).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_fin]
    have h3 : 3 ≤ n := by omega
    exact_mod_cast h3
  · intro s hs ⟨u, hu⟩ ⟨v, hv⟩
    have hsle : s.encard ≤ 1 := ENat.lt_two_iff.mp hs
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hsle
    -- Pick a hub vertex `h ∈ {0, 1}` not in `s`, and a non-hub vertex from `A₁` or `A₂` not in `s`.
    let f0 : Fin n := ⟨0, by omega⟩
    let f1 : Fin n := ⟨1, by omega⟩
    let w1 : Fin n := ⟨2, by omega⟩
    let w2 : Fin n := ⟨ν + 1, by omega⟩
    have h_hub : ∃ h : Fin n, h.val < 2 ∧ h ∉ s := by
      by_cases hf0 : f0 ∈ s
      · refine ⟨f1, by simp [f1], fun hf1 ↦ ?_⟩
        have heq : f0 = f1 := hsub hf0 hf1
        have : f0.val = f1.val := congrArg Fin.val heq
        simp [f0, f1] at this
      · exact ⟨f0, by simp [f0], hf0⟩
    have h_nonhub : ∃ w : Fin n, 2 ≤ w.val ∧ w ∉ s := by
      by_cases hw1 : w1 ∈ s
      · refine ⟨w2, by simp [w2]; omega, fun hw2 ↦ ?_⟩
        have heq : w1 = w2 := hsub hw1 hw2
        have : w1.val = w2.val := congrArg Fin.val heq
        simp [w1, w2] at this
        omega
      · exact ⟨w1, by simp [w1], hw1⟩
    obtain ⟨h, hh_lt, hh_not⟩ := h_hub
    obtain ⟨w, hw_ge, hw_not⟩ := h_nonhub
    -- Every vertex `x ∉ s` is reachable from `h` inside `(sharpnessGraph n ν).induce sᶜ`.
    have hreach : ∀ x : ↥(sᶜ), ((sharpnessGraph n ν).induce sᶜ).Reachable ⟨h, hh_not⟩ x := by
      rintro ⟨x, hx⟩
      by_cases hx2 : 2 ≤ x.val
      · exact Adj.reachable (sharpnessGraph_adj_of_hub_nonhub hh_lt hx2)
      · have h1 : ((sharpnessGraph n ν).induce sᶜ).Reachable ⟨h, hh_not⟩ ⟨w, hw_not⟩ :=
          Adj.reachable (sharpnessGraph_adj_of_hub_nonhub hh_lt hw_ge)
        have h2 : ((sharpnessGraph n ν).induce sᶜ).Reachable ⟨w, hw_not⟩ ⟨x, hx⟩ :=
          Adj.reachable (sharpnessGraph_adj_of_nonhub_hub (u := w) (v := x) hw_ge (by omega))
        exact h1.trans h2
    exact (hreach ⟨u, hu⟩).symm.trans (hreach ⟨v, hv⟩)

private lemma card_fin_filter_Ico {n a b : ℕ} (hbn : b ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).card = b - a := by
  have hbij : Finset.card (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b) =
      Finset.card (Finset.Ico a b) := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Ico.mpr hx
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk.1, hk.2], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma card_fin_filter_Ico_erase {n a b : ℕ} {v : Fin n}
    (hv : a ≤ v.val ∧ v.val < b) (hbn : b ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ x ≠ v ∧ a ≤ x.val ∧ x.val < b).card = b - a - 1 := by
  have heq : (Finset.univ.filter fun x : Fin n ↦ x ≠ v ∧ a ≤ x.val ∧ x.val < b) =
      (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).erase v := by
    ext x
    simp
  rw [heq, Finset.card_erase_of_mem (by simp [hv.1, hv.2]), card_fin_filter_Ico hbn]

private lemma card_hub_union_clique {n a b : ℕ} {v : Fin n}
    (ha : 2 ≤ a) (hv : a ≤ v.val ∧ v.val < b) (hbn : b ≤ n) :
    ((Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < 2) ∪
      (Finset.univ.filter fun x : Fin n ↦ x ≠ v ∧ a ≤ x.val ∧ x.val < b)).card =
      2 + (b - a - 1) := by
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < 2)
      (Finset.univ.filter fun x : Fin n ↦ x ≠ v ∧ a ≤ x.val ∧ x.val < b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  rw [Finset.card_union_of_disjoint hdisj, card_fin_filter_Ico (by omega),
    card_fin_filter_Ico_erase hv hbn]

private lemma sharpnessGraph_degree_hub {n ν : ℕ} (hν : 1 ≤ ν)
    {v : Fin n} (hv : v.val < 2) :
    (sharpnessGraph n ν).degree v = n - 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (sharpnessGraph n ν).neighborFinset v =
      Finset.univ.filter fun x : Fin n ↦ 2 ≤ x.val ∧ x.val < n := by
    ext x
    simp only [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨?_, x.isLt⟩
      rcases h with (⟨_, hx⟩ | ⟨hv2, _⟩) | ⟨⟨hv2, _⟩, _⟩ | ⟨⟨hv2, _⟩, _⟩ | ⟨hv2, _⟩ <;> omega
    · rintro ⟨hx, _⟩
      exact ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, Or.inl (Or.inl ⟨hv, hx⟩)⟩
  rw [hset, card_fin_filter_Ico le_rfl]

private lemma sharpnessGraph_degree_group1 {n ν : ℕ} (hν₁ : 2 < ν) (hν₂ : 3 * ν < n + 2)
    {v : Fin n} (hv1 : 2 ≤ v.val) (hv2 : v.val < ν + 1) :
    (sharpnessGraph n ν).degree v = ν := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (sharpnessGraph n ν).neighborFinset v =
      (Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < 2) ∪
      (Finset.univ.filter fun x : Fin n ↦ x ≠ v ∧ 2 ≤ x.val ∧ x.val < ν + 1) := by
    ext x
    simp only [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with (⟨hv', _⟩ | ⟨_, hx'⟩) | ⟨_, ⟨hx1, hx2⟩⟩ | ⟨⟨hv', _⟩, _⟩ | ⟨hv', _⟩
      · omega
      · exact Or.inl hx'
      · exact Or.inr ⟨hne.symm, hx1, hx2⟩
      · omega
      · omega
    · rintro (hx | ⟨hne, hx1, hx2⟩)
      · exact ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, Or.inl (Or.inr ⟨hv1, hx⟩)⟩
      · exact ⟨hne.symm, Or.inr (Or.inl ⟨⟨hv1, hv2⟩, ⟨hx1, hx2⟩⟩)⟩
  rw [hset, card_hub_union_clique le_rfl ⟨hv1, hv2⟩ (by omega)]
  omega

private lemma sharpnessGraph_degree_group2 {n ν : ℕ} (hν₁ : 2 < ν) (hν₂ : 3 * ν < n + 2)
    {v : Fin n} (hv1 : ν + 1 ≤ v.val) (hv2 : v.val < 2 * ν) :
    (sharpnessGraph n ν).degree v = ν := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (sharpnessGraph n ν).neighborFinset v =
      (Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < 2) ∪
      (Finset.univ.filter fun x : Fin n ↦ x ≠ v ∧ ν + 1 ≤ x.val ∧ x.val < 2 * ν) := by
    ext x
    simp only [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with (⟨hv', _⟩ | ⟨_, hx'⟩) | ⟨⟨_, hv'⟩, _⟩ | ⟨_, ⟨hx1, hx2⟩⟩ | ⟨hv', _⟩
      · omega
      · exact Or.inl hx'
      · omega
      · exact Or.inr ⟨hne.symm, hx1, hx2⟩
      · omega
    · rintro (hx | ⟨hne, hx1, hx2⟩)
      · exact ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, Or.inl (Or.inr ⟨by omega, hx⟩)⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨⟨hv1, hv2⟩, ⟨hx1, hx2⟩⟩))⟩
  rw [hset, card_hub_union_clique (by omega) ⟨hv1, hv2⟩ (by omega)]
  omega

private lemma sharpnessGraph_degree_group3 {n ν : ℕ} (hν₁ : 2 < ν) (hν₂ : 3 * ν < n + 2)
    {v : Fin n} (hv1 : 2 * ν ≤ v.val) :
    (sharpnessGraph n ν).degree v = n - 2 * ν + 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (sharpnessGraph n ν).neighborFinset v =
      (Finset.univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < 2) ∪
      (Finset.univ.filter fun x : Fin n ↦ x ≠ v ∧ 2 * ν ≤ x.val ∧ x.val < n) := by
    ext x
    simp only [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with (⟨hv', _⟩ | ⟨_, hx'⟩) | ⟨⟨_, hv'⟩, _⟩ | ⟨⟨_, hv'⟩, _⟩ | ⟨_, hx'⟩
      · omega
      · exact Or.inl hx'
      · omega
      · omega
      · exact Or.inr ⟨hne.symm, hx', x.isLt⟩
    · rintro (hx | ⟨hne, hx1, _⟩)
      · exact ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, Or.inl (Or.inr ⟨by omega, hx⟩)⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr ⟨hv1, hx1⟩))⟩
  rw [hset, card_hub_union_clique (by omega) ⟨hv1, v.isLt⟩ le_rfl]
  omega

/-- For `n ≥ 8`, `2 < ν`, and `3 * ν < n + 2`, the minimum degree of `sharpnessGraph n ν` is `ν`. -/
theorem sharpnessGraph_minDegree {n ν : ℕ}
    (hn : 8 ≤ n) (hν₁ : 2 < ν) (hν₂ : 3 * ν < n + 2) :
    (sharpnessGraph n ν).minDegree = ν := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · have hle := (sharpnessGraph n ν).minDegree_le_degree ⟨2, by omega⟩
    have hdeg := sharpnessGraph_degree_group1 (n := n) (ν := ν) hν₁ hν₂
      (v := ⟨2, by omega⟩) (by simp) (by simp; omega)
    omega
  · apply le_minDegree_of_forall_le_degree
    intro v
    by_cases h1 : v.val < 2
    · rw [sharpnessGraph_degree_hub (by omega) h1]
      omega
    · by_cases h2 : v.val < ν + 1
      · rw [sharpnessGraph_degree_group1 hν₁ hν₂ (by omega) h2]
      · by_cases h3 : v.val < 2 * ν
        · rw [sharpnessGraph_degree_group2 hν₁ hν₂ (by omega) h3]
        · rw [sharpnessGraph_degree_group3 hν₁ hν₂ (by omega)]
          omega

/-- Helper: on a cyclic sequence indexed by `Fin r` (`r ≥ 1`), if `P` holds at some index and
fails at another, then there exists an index `k : Fin r` where `P k` holds and
`¬ P ⟨(k.val + 1) % r, _⟩`. -/
private lemma exists_cyclic_exit {r : ℕ} (hr : 0 < r) (P : Fin r → Prop)
    (hex : ∃ i, P i) (hnot : ∃ j, ¬ P j) :
    ∃ k : Fin r, P k ∧ ¬ P ⟨(k.val + 1) % r, Nat.mod_lt _ hr⟩ := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨i, hi⟩ := hex
  obtain ⟨j, hj⟩ := hnot
  have hstep : ∀ d : ℕ, P ⟨(i.val + d) % r, Nat.mod_lt _ hr⟩ := by
    intro d
    induction d with
    | zero =>
      have hfin : (⟨(i.val + 0) % r, Nat.mod_lt _ hr⟩ : Fin r) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      rw [hfin]
      exact hi
    | succ d ih =>
      have hnext := hall ⟨(i.val + d) % r, Nat.mod_lt _ hr⟩ ih
      have hfin :
          (⟨((i.val + d) % r + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) =
            ⟨(i.val + (d + 1)) % r, Nat.mod_lt _ hr⟩ := by
        apply Fin.ext
        simp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [← hfin]
      exact hnext
  let d : ℕ := (j.val + r - i.val) % r
  have hfinj : (⟨(i.val + d) % r, Nat.mod_lt _ hr⟩ : Fin r) = j := by
    apply Fin.ext
    simp only [d]
    have h1 : (i.val + (j.val + r - i.val)) % r = j.val := by
      have h2 : i.val + (j.val + r - i.val) = j.val + r := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
  have hpj : P j := hfinj ▸ hstep d
  exact hj hpj

/-- Helper: if two adjacent vertices exist and the complement of `c.support` is independent, then
at least one of the two vertices lies on `c.support`. -/
private lemma exists_mem_support_of_adj {n ν : ℕ} {u : Fin n}
    {c : (sharpnessGraph n ν).Walk u u}
    (hindep : (sharpnessGraph n ν).IsIndepSet {v : Fin n | v ∉ c.support})
    {x y : Fin n} (hadj : (sharpnessGraph n ν).Adj x y) :
    x ∈ c.support ∨ y ∈ c.support := by
  by_contra h
  push Not at h
  exact hindep h.1 h.2 hadj.ne hadj

private lemma sharpnessGraph_hub_of_exit_group1 {n ν : ℕ}
    {x y : Fin n} (hadj : (sharpnessGraph n ν).Adj x y)
    (hx : 2 ≤ x.val ∧ x.val < ν + 1) (hy : ¬ (2 ≤ y.val ∧ y.val < ν + 1)) :
    y.val < 2 := by
  rw [sharpnessGraph_adj] at hadj
  rcases hadj.2 with (⟨h1, _⟩ | ⟨_, h2⟩) | ⟨_, h2⟩ | ⟨⟨h1, _⟩, _⟩ | ⟨h1, _⟩
  · omega
  · exact h2
  · exact (hy h2).elim
  · omega
  · omega

private lemma sharpnessGraph_hub_of_exit_group2 {n ν : ℕ}
    {x y : Fin n} (hadj : (sharpnessGraph n ν).Adj x y)
    (hx : ν + 1 ≤ x.val ∧ x.val < 2 * ν) (hy : ¬ (ν + 1 ≤ y.val ∧ y.val < 2 * ν)) :
    y.val < 2 := by
  rw [sharpnessGraph_adj] at hadj
  rcases hadj.2 with (⟨h1, _⟩ | ⟨_, h2⟩) | ⟨⟨_, h1⟩, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · omega
  · exact h2
  · omega
  · exact (hy h2).elim
  · omega

private lemma sharpnessGraph_hub_of_exit_group3 {n ν : ℕ}
    {x y : Fin n} (hadj : (sharpnessGraph n ν).Adj x y)
    (hx : 2 * ν ≤ x.val) (hy : ¬ (2 * ν ≤ y.val)) :
    y.val < 2 := by
  rw [sharpnessGraph_adj] at hadj
  rcases hadj.2 with (⟨h1, _⟩ | ⟨_, h2⟩) | ⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h1⟩, _⟩ | ⟨_, h2⟩
  · omega
  · exact h2
  · omega
  · omega
  · exact (hy h2).elim

/-- For `n ≥ 8`, `2 < ν`, and `3 * ν < n + 2`, the sharpness graph `sharpnessGraph n ν` admits no
cycle whose complement is an independent set. -/
theorem sharpnessGraph_not_hasIndepComplementCycle {n ν : ℕ}
    (hn : 8 ≤ n) (hν₁ : 2 < ν) (hν₂ : 3 * ν < n + 2) :
    ¬ HasIndepComplementCycle (sharpnessGraph n ν) := by
  rw [hasIndepComplementCycle_iff]
  rintro ⟨u, c, hcyc, hindep⟩
  let r : ℕ := c.length
  have hr3 : 3 ≤ r := hcyc.three_le_length
  have hr0 : 0 < r := by omega
  -- Index the `r` distinct vertices of the cycle via `f (i : Fin r) = c.getVert i.val`.
  let f : Fin r → Fin n := fun i ↦ c.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : i.val ≤ c.length - 1 := by omega
    have hj : j.val ≤ c.length - 1 := by omega
    exact Fin.ext (hcyc.getVert_injOn' hi hj hij)
  have hf_adj : ∀ i : Fin r,
      (sharpnessGraph n ν).Adj (f i) (f ⟨(i.val + 1) % r, Nat.mod_lt _ hr0⟩) := by
    intro i
    by_cases hlt : i.val + 1 < r
    · have hmod : (i.val + 1) % r = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [f, hmod] using c.adj_getVert_succ (i := i.val) i.isLt
    · have hi : i.val + 1 = r := by omega
      have hmod : (i.val + 1) % r = 0 := by rw [hi, Nat.mod_self]
      have hadj : (sharpnessGraph n ν).Adj (c.getVert i.val) (c.getVert r) := by
        simpa [hi] using c.adj_getVert_succ (i := i.val) i.isLt
      have hend : c.getVert r = c.getVert 0 := by
        rw [Walk.getVert_length, Walk.getVert_zero]
      simpa [f, hmod, hend] using hadj
  have hf_of_mem : ∀ {v : Fin n}, v ∈ c.support → ∃ i : Fin r, f i = v := by
    intro v hv
    obtain ⟨k, hkv, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hkr : k < r
    · exact ⟨⟨k, hkr⟩, hkv⟩
    · have hkeq : k = c.length := by omega
      refine ⟨⟨0, hr0⟩, ?_⟩
      change c.getVert 0 = v
      rw [Walk.getVert_zero, ← Walk.getVert_length c, ← hkeq]
      exact hkv
  -- Each of the three cliques `A₁, A₂, A₃` has at least 2 vertices, so `c` must visit each one.
  have hvis1 : ∃ i : Fin r, 2 ≤ (f i).val ∧ (f i).val < ν + 1 := by
    let x : Fin n := ⟨2, by omega⟩
    let y : Fin n := ⟨3, by omega⟩
    have hadj : (sharpnessGraph n ν).Adj x y := by
      refine sharpnessGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [x, y] at this, ?_⟩
      exact Or.inr (Or.inl ⟨⟨by simp [x], by simp [x]; omega⟩, ⟨by simp [y], by simp [y]; omega⟩⟩)
    rcases exists_mem_support_of_adj hindep hadj with hx | hy
    · obtain ⟨i, hi⟩ := hf_of_mem hx
      exact ⟨i, by simp [hi, x], by simp [hi, x]; omega⟩
    · obtain ⟨i, hi⟩ := hf_of_mem hy
      exact ⟨i, by simp [hi, y], by simp [hi, y]; omega⟩
  have hvis2 : ∃ i : Fin r, ν + 1 ≤ (f i).val ∧ (f i).val < 2 * ν := by
    let x : Fin n := ⟨ν + 1, by omega⟩
    let y : Fin n := ⟨ν + 2, by omega⟩
    have hadj : (sharpnessGraph n ν).Adj x y := by
      refine sharpnessGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [x, y] at this, ?_⟩
      exact Or.inr (Or.inr (Or.inl
        ⟨⟨by simp [x], by simp [x]; omega⟩, ⟨by simp [y], by simp [y]; omega⟩⟩))
    rcases exists_mem_support_of_adj hindep hadj with hx | hy
    · obtain ⟨i, hi⟩ := hf_of_mem hx
      exact ⟨i, by simp [hi, x], by simp [hi, x]; omega⟩
    · obtain ⟨i, hi⟩ := hf_of_mem hy
      exact ⟨i, by simp [hi, y], by simp [hi, y]; omega⟩
  have hvis3 : ∃ i : Fin r, 2 * ν ≤ (f i).val := by
    let x : Fin n := ⟨2 * ν, by omega⟩
    let y : Fin n := ⟨2 * ν + 1, by omega⟩
    have hadj : (sharpnessGraph n ν).Adj x y := by
      refine sharpnessGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [x, y] at this, ?_⟩
      exact Or.inr (Or.inr (Or.inr ⟨by simp [x], by simp [y]⟩))
    rcases exists_mem_support_of_adj hindep hadj with hx | hy
    · obtain ⟨i, hi⟩ := hf_of_mem hx
      exact ⟨i, by simp [hi, x]⟩
    · obtain ⟨i, hi⟩ := hf_of_mem hy
      exact ⟨i, by simp [hi, y]⟩
  -- For each group `A_k`, find an index `i_k` where the cycle exits `A_k` into `{0, 1}`.
  obtain ⟨j1, hj1⟩ := hvis1
  obtain ⟨j2, hj2⟩ := hvis2
  obtain ⟨j3, hj3⟩ := hvis3
  obtain ⟨i1, hi1_in, hi1_out⟩ := exists_cyclic_exit hr0
    (fun i : Fin r ↦ 2 ≤ (f i).val ∧ (f i).val < ν + 1)
    ⟨j1, hj1⟩ ⟨j2, by omega⟩
  obtain ⟨i2, hi2_in, hi2_out⟩ := exists_cyclic_exit hr0
    (fun i : Fin r ↦ ν + 1 ≤ (f i).val ∧ (f i).val < 2 * ν)
    ⟨j2, hj2⟩ ⟨j3, by omega⟩
  obtain ⟨i3, hi3_in, hi3_out⟩ := exists_cyclic_exit hr0
    (fun i : Fin r ↦ 2 * ν ≤ (f i).val)
    ⟨j3, hj3⟩ ⟨j1, by omega⟩
  let succMod : Fin r → Fin r := fun i ↦ ⟨(i.val + 1) % r, Nat.mod_lt _ hr0⟩
  have hsucc_inj : Function.Injective succMod := by
    intro a b hab
    have hval : (a.val + 1) % r = (b.val + 1) % r := congrArg Fin.val hab
    apply Fin.ext
    by_cases ha : a.val + 1 < r <;> by_cases hb : b.val + 1 < r
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
    · have hbr : b.val + 1 = r := by omega
      rw [Nat.mod_eq_of_lt ha, hbr, Nat.mod_self] at hval; omega
    · have har : a.val + 1 = r := by omega
      rw [har, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
    · omega
  have hh1 : (f (succMod i1)).val < 2 :=
    sharpnessGraph_hub_of_exit_group1 (hf_adj i1) hi1_in hi1_out
  have hh2 : (f (succMod i2)).val < 2 :=
    sharpnessGraph_hub_of_exit_group2 (hf_adj i2) hi2_in hi2_out
  have hh3 : (f (succMod i3)).val < 2 :=
    sharpnessGraph_hub_of_exit_group3 (hf_adj i3) hi3_in hi3_out
  have h12 : i1 ≠ i2 := fun h ↦ by subst h; omega
  have h13 : i1 ≠ i3 := fun h ↦ by subst h; omega
  have h23 : i2 ≠ i3 := fun h ↦ by subst h; omega
  have hv12 : f (succMod i1) ≠ f (succMod i2) := fun h ↦ h12 (hsucc_inj (hf_inj h))
  have hv13 : f (succMod i1) ≠ f (succMod i3) := fun h ↦ h13 (hsucc_inj (hf_inj h))
  have hv23 : f (succMod i2) ≠ f (succMod i3) := fun h ↦ h23 (hsucc_inj (hf_inj h))
  have hne12 : (f (succMod i1)).val ≠ (f (succMod i2)).val := fun h ↦ hv12 (Fin.ext h)
  have hne13 : (f (succMod i1)).val ≠ (f (succMod i3)).val := fun h ↦ hv13 (Fin.ext h)
  have hne23 : (f (succMod i2)).val ≠ (f (succMod i3)).val := fun h ↦ hv23 (Fin.ext h)
  omega

/-- For any `n ≥ 8` and `2 < ν` with `3 * ν < n + 2`, there exists a `2`-vertex-connected graph on
`Fin n` with minimum degree `ν` that has no cycle whose complement is an independent set. -/
theorem exists_sharpness_graph {n ν : ℕ}
    (hn : 8 ≤ n) (hν₁ : 2 < ν) (hν₂ : 3 * ν < n + 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsVertexConnected 2 ∧ G.minDegree = ν ∧ ¬ HasIndepComplementCycle G :=
  ⟨sharpnessGraph n ν, inferInstance,
    sharpnessGraph_isVertexConnected_two hn hν₁ hν₂,
    sharpnessGraph_minDegree hn hν₁ hν₂,
    sharpnessGraph_not_hasIndepComplementCycle hn hν₁ hν₂⟩

/-- For any `n ≥ 8` and `2 < ν` with `(ν : ℝ) < ((n : ℝ) + 2) / 3`, there exists a
`2`-vertex-connected graph on `Fin n` with minimum degree `ν` that has no cycle whose complement is
an independent set. -/
theorem exists_sharpness_graph_real {n ν : ℕ}
    (hn : 8 ≤ n) (hν₁ : 2 < ν) (hν₂ : (ν : ℝ) < ((n : ℝ) + 2) / 3) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsVertexConnected 2 ∧ G.minDegree = ν ∧ ¬ HasIndepComplementCycle G := by
  have hnat : 3 * ν < n + 2 := by
    have hreal : (3 * ν : ℝ) < (n + 2 : ℝ) := by linarith
    exact_mod_cast hreal
  exact exists_sharpness_graph hn hν₁ hnat

/-- The graph `sharpnessGraph 8 3` on `Fin 8` is `2`-vertex-connected, has minimum degree `3`, and
admits no cycle whose complement is an independent set. -/
theorem sharpnessGraph_eight_three_witness :
    (sharpnessGraph 8 3).IsVertexConnected 2 ∧
      (sharpnessGraph 8 3).minDegree = 3 ∧
      ¬ HasIndepComplementCycle (sharpnessGraph 8 3) :=
  ⟨sharpnessGraph_isVertexConnected_two (by decide) (by decide) (by decide),
    sharpnessGraph_minDegree (by decide) (by decide) (by decide),
    sharpnessGraph_not_hasIndepComplementCycle (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2203_13549

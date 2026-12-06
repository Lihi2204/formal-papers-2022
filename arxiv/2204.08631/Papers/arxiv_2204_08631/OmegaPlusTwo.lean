module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenwei Huang, Yiao Ju, T. Karthick,
   "Coloring ($P_5$, kite)-free graphs", arXiv:2204.08631 (v1), https://arxiv.org/abs/2204.08631v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08631.BipartiteObs
public import PaperLib.Combinatorics.HereditaryGraph.P5KiteReduction

import PaperLib.Combinatorics.HereditaryGraph.TwoK2Coloring

/-!
# Induction on Clique Number (Lemma `lem:omega+2`) and Small-`ω` Colorability

This module formalizes Lemma `\label{lem:omega+2}` (`omega_plus_two_colorable`) of
`arXiv:2204.08631v1` (*Coloring ($P_5$, kite)-free graphs*, Huang–Ju–Karthick), along with its
clique-free specialization for `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs and small-`ω` bounds
(`ω ≤ 2 → χ ≤ 3`, `ω ≤ 3 → χ ≤ 4`, `ω ≤ 4 → χ ≤ 6`).

## Main declarations

- `Papers.arxiv_2204_08631.omega_plus_two_colorable` (Lemma `\label{lem:omega+2}`):
  hereditary class step `ω ≤ m → χ ≤ q` implies `ω ≤ m + 1 → χ ≤ q + 2` when non-neighborhoods
  induce bipartite subgraphs.
- `Papers.arxiv_2204_08631.colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree`
- `Papers.arxiv_2204_08631.colorable_three_of_isReducedP5KiteFree_of_cliqueFree_three`
- `Papers.arxiv_2204_08631.colorable_four_of_isReducedP5KiteFree_of_cliqueFree_four`
- `Papers.arxiv_2204_08631.colorable_six_of_isReducedP5KiteFree_of_cliqueFree_five`
- `Papers.arxiv_2204_08631.colorable_linear_two_omega_minus_two_of_isReducedP5KiteFree`

## Source correspondence

- `main.tex`, Section 1 (p. 3) and Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section OmegaPlusTwo

private lemma neighbor_union_nonNeighbor {V : Type*} (G : SimpleGraph V) (v u : V) :
    u ∈ G.neighborSet v ∨ u ∈ insert v (nonNeighborSet G v) := by
  by_cases huv : u = v
  · subst huv; exact .inr (Set.mem_insert _ _)
  · by_cases hadj : G.Adj v u
    · exact .inl hadj
    · exact .inr (Set.mem_insert_of_mem _ ⟨huv, hadj⟩)

/-- **Lemma**: let `GClass` be a hereditary graph family such that for
every graph `H ∈ GClass` and every vertex `v`, the non-neighborhood `H[N̄(v)]` induces a
bipartite graph. Let `m : ℕ`. If every finite graph in `GClass` with clique number at most `m` is
`q`-colorable, then every finite graph in `GClass` with clique number at most `m + 1` is
`(q + 2)`-colorable. -/
theorem omega_plus_two_colorable
    (GClass : GraphClass)
    (hHer : IsHereditaryGraphClass GClass)
    (hBip : ∀ (W : Type) [Finite W] (H : SimpleGraph W),
      GClass H → ∀ (v : W), (H.induce (nonNeighborSet H v)).IsBipartite)
    {m q : ℕ}
    (hIH : ∀ (W : Type) [Finite W] (H : SimpleGraph W),
      GClass H → H.cliqueNum ≤ m → H.Colorable q)
    {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : GClass G) (hω : G.cliqueNum ≤ m + 1) :
    G.Colorable (q + 2) := by
  classical
  by_cases hEmpty : IsEmpty V
  · exact (Colorable.of_isEmpty (0 : ℕ)).mono (by omega)
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨v⟩ := hEmpty
    let sN := G.neighborSet v
    let sRest := insert v (nonNeighborSet G v)
    have hN_cf : (G.induce sN).CliqueFree (m + 1) := by
      have hG_cf : G.CliqueFree (m + 2) := fun s hs ↦ by
        have hle := hs.isClique.card_le_cliqueNum
        rw [hs.card_eq] at hle
        omega
      exact hG_cf.induce_neighborSet v
    let eN : ↑sN ≃ Fin (Nat.card sN) := Finite.equivFin sN
    let isoN : (G.induce sN).comap eN.symm ≃g G.induce sN := Iso.comap eN.symm (G.induce sN)
    have hN_mem : GClass ((G.induce sN).comap eN.symm) :=
      hHer.1 isoN.symm (hHer.2 G sN hG)
    have hN_ω : ((G.induce sN).comap eN.symm).cliqueNum ≤ m := by
      rw [cliqueNum_congr isoN]
      obtain ⟨s, hs⟩ := (G.induce sN).exists_isNClique_cliqueNum
      by_contra! hgt
      obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by rw [hs.2]; omega : m + 1 ≤ s.card)
      exact hN_cf t ⟨fun a ha b hb hab ↦ hs.1 (hts ha) (hts hb) hab, ht⟩
    have hN_col : (G.induce sN).Colorable q :=
      colorable_of_iso isoN.symm (hIH (Fin (Nat.card sN)) _ hN_mem hN_ω)
    have hRest_col : (G.induce sRest).Colorable 2 := by
      obtain ⟨col⟩ := hBip _ _ hG v
      refine ⟨Coloring.mk (fun u ↦
        if hu : u.1 = v then (0 : Fin 2)
        else col ⟨u.1, u.2.resolve_left hu⟩) ?_⟩
      intro x y hxy heq
      have hadj : G.Adj x.1 y.1 := hxy
      by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
      · exact hxy.ne (Subtype.ext (hx.trans hy.symm))
      · rw [hx] at hadj; exact (y.2.resolve_left hy).2 hadj
      · rw [hy] at hadj; exact (x.2.resolve_left hx).2 hadj.symm
      · simp only [hx, hy, ↓reduceDIte] at heq
        exact col.valid (by exact hadj : (G.induce (nonNeighborSet G v)).Adj
          ⟨x.1, x.2.resolve_left hx⟩ ⟨y.1, y.2.resolve_left hy⟩) heq
    exact colorable_of_union_induce (neighbor_union_nonNeighbor G v) hN_col hRest_col

/-- Direct universe-polymorphic `K_{t+1}` step for `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs:
if every `(2K_2, K_3 + K_1, C_5 + K_1, K_m)`-free graph on type universe `u` is `q`-colorable,
then every `(2K_2, K_3 + K_1, C_5 + K_1, K_{m+1})`-free graph on universe `u` is
`(q + 2)`-colorable. -/
theorem colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree.{u}
    {m q : ℕ} {V : Type u} {G : SimpleGraph V}
    (hIH : ∀ {W : Type u} {H : SimpleGraph W},
      IsReducedP5KiteFree H → H.CliqueFree m → H.Colorable q)
    (hG : IsReducedP5KiteFree G) (hKm1 : G.CliqueFree (m + 1)) :
    G.Colorable (q + 2) := by
  classical
  by_cases hEmpty : IsEmpty V
  · exact (Colorable.of_isEmpty (0 : ℕ)).mono (by omega)
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨v⟩ := hEmpty
    exact colorable_of_union_induce (neighbor_union_nonNeighbor G v)
      (hIH (hG.induce (G.neighborSet v)) (hKm1.induce_neighborSet v))
      (colorable_two_induce_insert_nonNeighborSet hG v)

/-- Finite `K_{t+1}` step for `(2K_2, K_3 + K_1, C_5 + K_1)`-free graphs: if every finite
`(2K_2, K_3 + K_1, C_5 + K_1, K_m)`-free graph on type universe `u` is `q`-colorable, then every
finite `(2K_2, K_3 + K_1, C_5 + K_1, K_{m+1})`-free graph on universe `u` is
`(q + 2)`-colorable. -/
theorem colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree_finite.{u}
    {m q : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      IsReducedP5KiteFree H → H.CliqueFree m → H.Colorable q)
    (hG : IsReducedP5KiteFree G) (hKm1 : G.CliqueFree (m + 1)) :
    G.Colorable (q + 2) := by
  classical
  by_cases hEmpty : IsEmpty V
  · exact (Colorable.of_isEmpty (0 : ℕ)).mono (by omega)
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨v⟩ := hEmpty
    exact colorable_of_union_induce (neighbor_union_nonNeighbor G v)
      (hIH (hG.induce (G.neighborSet v)) (hKm1.induce_neighborSet v))
      (colorable_two_induce_insert_nonNeighborSet hG v)

/-- Every `(2K_2, K_3 + K_1, C_5 + K_1, K_3)`-free graph is `3`-colorable (under standard Lean
axioms). -/
theorem colorable_three_of_isReducedP5KiteFree_of_cliqueFree_three
    {V : Type*} {G : SimpleGraph V}
    (hG : IsReducedP5KiteFree G) (hK3 : G.CliqueFree 3) :
    G.Colorable 3 :=
  colorable_three_of_twoK2_free_of_cliqueFree_three hG.twoK2 hK3

/-- Every finite `(2K_2, K_3 + K_1, C_5 + K_1, K_4)`-free graph is `4`-colorable (via the
Gaspers–Huang theorem `colorable_four_of_twoK2Graph_free_of_cliqueFree_four`). -/
theorem colorable_four_of_isReducedP5KiteFree_of_cliqueFree_four
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsReducedP5KiteFree G) (hK4 : G.CliqueFree 4) :
    G.Colorable 4 :=
  colorable_four_of_twoK2Graph_free_of_cliqueFree_four hG.twoK2 hK4

/-- Every finite `(2K_2, K_3 + K_1, C_5 + K_1, K_5)`-free graph is `6`-colorable (cited
in Section 1 from Brause–Geißer 2021 + Gaspers–Huang 2019 + Lemma `\label{lem:omega+2}`). -/
theorem colorable_six_of_isReducedP5KiteFree_of_cliqueFree_five
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsReducedP5KiteFree G) (hK5 : G.CliqueFree 5) :
    G.Colorable 6 :=
  colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree_finite (m := 4) (q := 4)
    (fun hH hK4 ↦ colorable_four_of_isReducedP5KiteFree_of_cliqueFree_four hH hK4) hG hK5

/-- Baseline linear bound from `lem:omega+2` + Gaspers–Huang (`ω ≥ 3`): every finite
`(2K_2, K_3 + K_1, C_5 + K_1)`-free graph satisfies `χ(G) ≤ 2ω(G) - 2` for `ω(G) ≥ 3`. -/
theorem colorable_linear_two_omega_minus_two_of_isReducedP5KiteFree.{u} :
    ∀ k : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      IsReducedP5KiteFree G → G.CliqueFree (k + 4) → G.Colorable (2 * k + 4) := by
  intro k
  induction k with
  | zero =>
    intro V _ G hG hcf
    exact colorable_four_of_isReducedP5KiteFree_of_cliqueFree_four hG hcf
  | succ k ih =>
    intro V _ G hG hcf
    simpa [show 2 * (k + 1) + 4 = 2 * k + 4 + 2 by omega] using
      colorable_add_two_of_isReducedP5KiteFree_of_cliqueFree_finite (m := k + 4) (q := 2 * k + 4)
        (fun hH hK ↦ ih hH hK) hG hcf

end OmegaPlusTwo

end Papers.arxiv_2204_08631

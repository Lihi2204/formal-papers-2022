module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07149.GarbageChain
public import Papers.arxiv_2202_07149.PairClaims

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# `j`-Far Neighbor Bounds, `(L, 2, 2)` Edges, Low `1`-Flat `2`-Vertex Edges, and Richness

Formalizes the first half of Section 6 (`arXiv:2202.07149`):

1. **Quadratic bound on `j`-far neighbors and `R₈`**:
   `card_jFarNeighbors_le`, `card_garbageR8_le`, and `card_garbageR8_le_twelve_pow_four`.
2. **Elimination of `(L, 2, 2)` edges outside `𝐑₈'`**:
   `subset_bfR8'_of_low_two_two_edge`.
3. **Elimination of `(L, 3⁻, 2)` edges with a `1`-flat `2`-vertex outside `𝐑₈'`**:
   `subset_bfR8'_of_low_edge_oneFlat_two_le_three`.
4. **Richness of `(M, L, 2)` edges containing a `1`-flat `2`-vertex outside `𝐑₈'`**:
   `codegree_ge_three_of_ml2_oneFlat` and `codegree_ge_three_of_hl2_oneFlat`.

## Main declarations

- `Papers.arxiv_2202_07149.card_jFarNeighbors_le`, `card_garbageR8_le`,
  `card_garbageR8_le_twelve_pow_four`
- `Papers.arxiv_2202_07149.subset_bfR8'_of_low_two_two_edge`
- `Papers.arxiv_2202_07149.subset_bfR8'_of_low_edge_oneFlat_two_le_three`
- `Papers.arxiv_2202_07149.codegree_ge_three_of_ml2_oneFlat`,
  `codegree_ge_three_of_hl2_oneFlat`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

-  (lines 828–845): `card_jFarNeighbors_le`, `card_garbageR8_le`,
  `card_garbageR8_le_twelve_pow_four`.
-  (lines 847–864): `subset_bfR8'_of_low_two_two_edge`.
-  (lines 920–942):
  `subset_bfR8'_of_low_edge_oneFlat_two_le_three`.
-  (lines 946–965):
  `codegree_ge_three_of_ml2_oneFlat`, `codegree_ge_three_of_hl2_oneFlat`.

## Formalization Notes

In  (line 854), excluding `a₁, a₂` from `𝐑₁'` yields high
neighbors `h₁, h₂ ∈ H` directly (without requiring `a₁, a₂` to be `1`-flat, since a degree-`2`
vertex outside `R₁` may also lie in `Q`), and in Case 2 (line 863), when `z₁ = z₂`, the loose
triangle is formed by `e₁, e₂, g` rather than `e₁', e₂', g`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Internal Structural and Garbage-Chain Helpers -/

section InternalHelpers

variable {V : Type*}

private lemma triple_132 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by
  ext x; simp; tauto

private lemma triple_213 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {b, a, c} := by
  ext x; simp; tauto

private lemma triple_231 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {b, c, a} := by
  ext x; simp; tauto

private lemma triple_312 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {c, a, b} := by
  ext x; simp; tauto

private lemma triple_321 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {c, b, a} := by
  ext x; simp; tauto

private lemma edge_132 [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : ({a, c, b} : Finset V) ∈ G.edges :=
  triple_132 a b c ▸ he

private lemma edge_213 [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : ({b, a, c} : Finset V) ∈ G.edges :=
  triple_213 a b c ▸ he

private lemma edge_231 [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : ({b, c, a} : Finset V) ∈ G.edges :=
  triple_231 a b c ▸ he

private lemma edge_312 [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : ({c, a, b} : Finset V) ∈ G.edges :=
  triple_312 a b c ▸ he

private lemma edge_321 [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : ({c, b, a} : Finset V) ∈ G.edges :=
  triple_321 a b c ▸ he

private lemma edge_eq_of_mem_three [DecidableEq V] {G : UniformHypergraph 3 V} {e : Finset V}
    {a b c : V} (he : e ∈ G.edges) (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : e = {a, b, c} := by
  rcases exists_third_of_mem_edges he ha hb hab with ⟨w, _, _, rfl⟩
  have hcm : c = w := by simpa [hac.symm, hbc.symm] using hc
  rw [hcm]

private lemma inter_triple_eq_singleton [DecidableEq V] {a b₁ c₁ b₂ c₂ : V}
    (hb1a : b₁ ≠ a) (hb12 : b₁ ≠ b₂) (hb1c2 : b₁ ≠ c₂)
    (hc1a : c₁ ≠ a) (hc1b2 : c₁ ≠ b₂) (hc12 : c₁ ≠ c₂) :
    ({a, b₁, c₁} : Finset V) ∩ {a, b₂, c₂} = {a} := by
  ext x; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hx2⟩
    · rfl
    · simp [hb1a, hb12, hb1c2] at hx2
    · simp [hc1a, hc1b2, hc12] at hx2
  · rintro rfl; simp

private lemma incEdges_of_deg_two [DecidableEq V] {G : UniformHypergraph 3 V} {v : V}
    {e₁ e₂ : Finset V} (hd : G.degree v = 2) (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂) :
    G.incEdges v = {e₁, e₂} := by
  refine incEdges_eq_of_subset_card ?_ (by rw [card_pair h12, hd])
  intro g hg; simp only [mem_insert, mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact mem_incEdges_iff.mpr ⟨he₁, hv₁⟩
  · exact mem_incEdges_iff.mpr ⟨he₂, hv₂⟩

private lemma edges_of_deg_two [DecidableEq V] {G : UniformHypergraph 3 V} {v : V}
    {e₁ e₂ : Finset V} (hd : G.degree v = 2) (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) :
    g = e₁ ∨ g = e₂ := by
  have hm : g ∈ ({e₁, e₂} : Finset (Finset V)) :=
    incEdges_of_deg_two hd h12 he₁ hv₁ he₂ hv₂ ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩
  simpa using hm

private lemma edges_of_deg_three [DecidableEq V] {G : UniformHypergraph 3 V} {v : V}
    {e₁ e₂ e₃ : Finset V} (hd : G.degree v = 3) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    (he₃ : e₃ ∈ G.edges) (hv₃ : v ∈ e₃) {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) :
    g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  have hinc : G.incEdges v = {e₁, e₂, e₃} := by
    refine incEdges_eq_of_subset_card ?_ ?_
    · intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_incEdges_iff.mpr ⟨he₁, hv₁⟩
      · exact mem_incEdges_iff.mpr ⟨he₂, hv₂⟩
      · exact mem_incEdges_iff.mpr ⟨he₃, hv₃⟩
    · rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hd]
  have hm : g ∈ ({e₁, e₂, e₃} : Finset (Finset V)) := hinc ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩
  simpa using hm

private lemma pair_eq_cases [DecidableEq V] {u₁ u₂ a b : V}
    (hpair : ({u₁, u₂} : Finset V) = {a, b}) (hne : u₁ ≠ u₂) :
    (u₁ = a ∧ u₂ = b) ∨ (u₁ = b ∧ u₂ = a) := by
  have h1 : u₁ ∈ ({a, b} : Finset V) := hpair ▸ by simp
  have h2 : u₂ ∈ ({a, b} : Finset V) := hpair ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

private lemma embed_six [DecidableEq V] {G : UniformHypergraph 3 V} {x y z a b c : V}
    (hp : List.Pairwise (· ≠ ·) [x, y, z, a, b, c])
    (h1 : ({x, y, a} : Finset V) ∈ G.edges)
    (h2 : ({y, z, b} : Finset V) ∈ G.edges)
    (h3 : ({z, x, c} : Finset V) ∈ G.edges) :
    (looseCycle 3 3).Embeds G :=
  looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨x, y, z, a, b, c, hp, h1, h2, h3⟩

private lemma no_cross_edge_of_two_triangles [DecidableEq V] {G : UniformHypergraph 3 V}
    (hfree : ¬ (looseCycle 3 3).Embeds G) {a q₁ q₁' r₁ r₂ : V}
    (hqne : q₁ ≠ q₁') (hrne : r₁ ≠ r₂)
    (hq1a : q₁ ≠ a) (hq1'a : q₁' ≠ a) (hr1a : r₁ ≠ a) (hr2a : r₂ ≠ a)
    (hq1r1 : q₁ ≠ r₁) (hq1r2 : q₁ ≠ r₂) (hq1'r1 : q₁' ≠ r₁) (hq1'r2 : q₁' ≠ r₂)
    (he_q : ({q₁, q₁', a} : Finset V) ∈ G.edges)
    (he_r : ({r₁, r₂, a} : Finset V) ∈ G.edges)
    {g : Finset V} (hg : g ∈ G.edges) (hag : a ∉ g)
    (hq1g : q₁ ∈ g) (hq1'g : q₁' ∉ g) (hr1g : r₁ ∈ g) (hr2g : r₂ ∉ g) : False := by
  rcases exists_third_of_mem_edges hg hq1g hr1g hq1r1 with ⟨w, hwq1, hwr1, hgEq⟩
  have hwa : w ≠ a := fun hEq ↦ hag (hgEq ▸ by simp [hEq])
  have hwq1' : w ≠ q₁' := fun hEq ↦ hq1'g (hgEq ▸ by simp [hEq])
  have hwr2 : w ≠ r₂ := fun hEq ↦ hr2g (hgEq ▸ by simp [hEq])
  refine hfree (embed_six (x := q₁) (y := r₁) (z := a) (a := w) (b := r₂) (c := q₁') ?_
    (hgEq ▸ hg) (edge_132 he_r) (edge_312 he_q))
  simp [List.pairwise_cons, hq1r1, hq1a, hwq1.symm, hq1r2, hqne, hr1a, hwr1.symm, hrne,
    hq1'r1.symm, hwa.symm, hr2a.symm, hq1'a.symm, hwr2, hwq1', hq1'r2.symm]

private lemma codegree_le_one_of_unique_edge [DecidableEq V] {G : UniformHypergraph 3 V}
    {u v : V} {e₀ : Finset V}
    (huniq : ∀ g ∈ G.edges, v ∈ g → u ∈ g → g = e₀) :
    G.codegree {u, v} ≤ 1 := by
  rw [codegree_pair_eq_card_filter_incEdges]
  refine card_le_one.mpr fun f hf g hg ↦ ?_
  rcases mem_filter.mp hf with ⟨hfi, huf⟩
  rcases mem_filter.mp hg with ⟨hgi, hug⟩
  rcases mem_incEdges_iff.mp hfi with ⟨hfG, hvf⟩
  rcases mem_incEdges_iff.mp hgi with ⟨hgG, hvg⟩
  exact (huniq f hfG hvf huf).trans (huniq g hgG hvg hug).symm

private lemma three_le_codegree_of_three_edges [DecidableEq V] {G : UniformHypergraph 3 V}
    {u v : V} {e₁ e₂ e₃ : Finset V}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (he₃ : e₃ ∈ G.edges)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂)
    (hu₃ : u ∈ e₃) (hv₃ : v ∈ e₃) :
    3 ≤ G.codegree {u, v} := by
  rw [codegree_def]
  have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ G.edges.filter ({u, v} ⊆ ·) := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨he₁, insert_subset_iff.mpr ⟨hu₁, singleton_subset_iff.mpr hv₁⟩⟩
    · exact mem_filter.mpr ⟨he₂, insert_subset_iff.mpr ⟨hu₂, singleton_subset_iff.mpr hv₂⟩⟩
    · exact mem_filter.mpr ⟨he₃, insert_subset_iff.mpr ⟨hu₃, singleton_subset_iff.mpr hv₃⟩⟩
  have hcard : #({e₁, e₂, e₃} : Finset (Finset V)) = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have hle := card_le_card hsub
  rwa [hcard] at hle

private lemma bfR3'_subset_bfR8 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR3' G l ⊆ bfR8 G l :=
  (bfR3'_subset_bfR4' G l).trans <| (bfR4'_subset_bfR5' G l).trans <|
    (bfR5'_subset_bfR6' G l).trans <| (bfR6'_subset_bfR7' G l).trans (bfR7'_subset_bfR8 G l)

private lemma bfR2'_subset_bfR8 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR2' G l ⊆ bfR8 G l :=
  (bfR2'_subset_bfR3' G l).trans (bfR3'_subset_bfR8 G l)

private lemma bfR1'_subset_bfR8 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR1' G l ⊆ bfR8 G l :=
  (bfR1'_subset_bfR2' G l).trans (bfR2'_subset_bfR8 G l)

private lemma hubSet_subset_highVertices [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    hubSet G l ⊆ highVertices G l := by
  classical
  rw [hubSet_def]
  split_ifs with h
  · exact (isGoodHubSet_iff.mp (Classical.choose_spec h)).2.2.1
  · exact empty_subset _

private lemma exists_high_neighbor_of_notMem_garbageR1 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {u : V}
    (hdu : G.degree u ≤ 8) (huR1 : u ∉ garbageR1 G l) :
    ∃ h ∈ highVertices G l, u ∈ openNhbd G {h} := by
  have hHM := highVertices_subset_nonLowVertices G (by omega) hn
  have huNotH : u ∉ highVertices G l := fun huH ↦ by
    have := mem_nonLowVertices_iff.mp (hHM huH); omega
  by_cases huS : u ∈ singleHighComplement G l
  · have huNhbd : u ∈ openNhbd G (hubSet G l) := by
      by_contra hnot
      exact huR1 (mem_garbageR1_iff.mpr ⟨hdu, huS, hnot⟩)
    rcases mem_openNhbd_iff.mp huNhbd with ⟨huNotHub, e, he, hue, h, hh⟩
    rcases mem_inter.mp hh with ⟨hhe, hhHub⟩
    have hhH : h ∈ highVertices G l := hubSet_subset_highVertices G l hhHub
    have huh : u ≠ h := fun hEq ↦ huNotHub (hEq ▸ hhHub)
    exact ⟨h, hhH, mem_openNhbd_singleton_iff.mpr ⟨huh, e, he, hue, hhe⟩⟩
  · rw [mem_singleHighComplement_iff, not_and_or] at huS
    rcases huS with hcontra | hgt
    · exact absurd huNotH hcontra
    · rcases card_pos.mp (by omega : 0 < #(openNhbd G {u} ∩ highVertices G l)) with ⟨h, hh⟩
      rcases mem_inter.mp hh with ⟨hhNu, hhH⟩
      exact ⟨h, hhH, mem_openNhbd_singleton_comm.mp hhNu⟩

private lemma notMem_bfR8_of_low_edge_not_subset [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (he : ({x, y, z} : Finset V) ∈ G.edges)
    (hx8 : G.degree x ≤ 8) (hyL : y ∈ lowVertices G l) (hzL : z ∈ lowVertices G l)
    (hnot : ¬ ({x, y, z} : Finset V) ⊆ bfR8' G l) :
    x ∉ bfR8 G l := by
  intro hxR8
  apply hnot
  intro w hw
  rw [bfR8'_def]
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact subset_expandGarbage G l _ hxR8
  · exact mem_expandGarbage_of_adj hyL (mem_degAtMost_iff.mpr hx8) hxR8
      (mem_openNhbd_singleton_iff.mpr ⟨hxy, {x, w, z}, he, by simp, by simp⟩)
  · exact mem_expandGarbage_of_adj hzL (mem_degAtMost_iff.mpr hx8) hxR8
      (mem_openNhbd_singleton_iff.mpr ⟨hxz, {x, y, w}, he, by simp, by simp⟩)

private lemma isGoodPair_of_oneFlat_two_notMem_bfR8 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h t : V}
    (hhM : h ∈ nonLowVertices G l) (hht : h ≠ t) (hdt : G.degree t = 2)
    (hother_t : openNhbd G {t} \ {h} ⊆ lowVertices G l) (htR8 : t ∉ bfR8 G l) :
    IsGoodPair G h t := by
  by_contra hnotGood
  have hbad_th : IsBadPair G t h := isBadPair_iff.mpr ⟨hht.symm, fun hg ↦ hnotGood hg.symm⟩
  have htR1' : t ∉ bfR1' G l := fun hm ↦ htR8 (bfR1'_subset_bfR8 G l hm)
  have htR2 : t ∈ garbageR2 G l :=
    mem_garbageR2_iff.mpr ⟨by omega, htR1', h, hhM, hbad_th, hother_t⟩
  exact htR8 (bfR2'_subset_bfR8 G l (bfR2_subset_bfR2' G l (garbageR2_subset_bfR2 G l htR2)))

end InternalHelpers

/-! ### 2. Claim 6.1: Quadratic Bound on `j`-Far Neighbors and `R₈` -/

section FarNeighborBound

variable {V : Type*}

private lemma not_isLink_to_jFarNeighbor [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {j : ℕ} {v u : V} (hu : IsJFarNeighbor G j v u)
    {f₁ f₂ : Finset V} {q : V} (hl : IsLink G v u f₁ f₂ q) : False := by
  have hfar := (isJFarNeighbor_iff.mp hu).2.2.1 f₂ hl.mem_edges_right hl.mem_right
  rcases hfar with hvf₂ | hdisj
  · exact hl.notMem_right hvf₂
  · have hq1 : q ∈ f₁ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).1
    have hq2 : q ∈ f₂ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).2
    have hqu : q ≠ u := fun hEq ↦ hl.notMem_left (hEq ▸ hq1)
    have hqv : q ≠ v := fun hEq ↦ hl.notMem_right (hEq ▸ hq2)
    have hqNv : q ∈ openNhbd G {v} :=
      mem_openNhbd_singleton_iff.mpr ⟨hqv, f₁, hl.mem_edges_left, hq1, hl.mem_left⟩
    exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hqu, hq2⟩) hqNv

private lemma card_jFar_adj_via_nonV_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {j : ℕ} {v u y : V} {e₀ : Finset V}
    (he₀ : e₀ ∈ G.edges) (hve₀ : v ∉ e₀) (hye₀ : y ∈ e₀)
    (hdisj₀ : Disjoint (e₀.erase u) (openNhbd G {v})) (hyNv : y ∉ openNhbd G {v})
    (hdy : G.degree y ≤ j) :
    #((jFarNeighbors G j v \ {u}) ∩ openNhbd G {y}) ≤ j - 1 := by
  have hy_inc : e₀ ∈ G.incEdges y := mem_incEdges_iff.mpr ⟨he₀, hye₀⟩
  have hyv : y ≠ v := fun hEq ↦ hve₀ (hEq ▸ hye₀)
  have hsub : (jFarNeighbors G j v \ {u}) ∩ openNhbd G {y} ⊆
      (G.incEdges y \ {e₀}).biUnion fun f ↦ (jFarNeighbors G j v \ {u}) ∩ f := by
    intro w hw
    rcases mem_inter.mp hw with ⟨hwfar, hwNy⟩
    rcases mem_sdiff.mp hwfar with ⟨hwJ, hwu_s⟩
    have hwu : w ≠ u := by simpa using hwu_s
    have hwNv : w ∈ openNhbd G {v} := (isJFarNeighbor_iff.mp (mem_jFarNeighbors_iff.mp hwJ)).2.1
    rcases mem_openNhbd_singleton_iff.mp hwNy with ⟨_, f, hfG, hwf, hyf⟩
    have hf_ne : f ≠ e₀ := fun hEq ↦
      disjoint_left.mp hdisj₀ (mem_erase.mpr ⟨hwu, hEq ▸ hwf⟩) hwNv
    exact mem_biUnion.mpr ⟨f, mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hfG, hyf⟩,
      by simp [hf_ne]⟩, mem_inter.mpr ⟨hwfar, hwf⟩⟩
  have hpiece : ∀ f ∈ G.incEdges y \ {e₀}, #((jFarNeighbors G j v \ {u}) ∩ f) ≤ 1 := by
    intro f hf
    rcases mem_incEdges_iff.mp (mem_sdiff.mp hf).1 with ⟨hfG, hyf⟩
    have hvf : v ∉ f := fun hvf ↦
      hyNv (mem_openNhbd_singleton_iff.mpr ⟨hyv, f, hfG, hyf, hvf⟩)
    refine card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    by_contra hne
    rcases mem_inter.mp hw₁ with ⟨hw1s, hw1f⟩
    rcases mem_inter.mp hw₂ with ⟨hw2s, hw2f⟩
    have hw1J := isJFarNeighbor_iff.mp (mem_jFarNeighbors_iff.mp (mem_sdiff.mp hw1s).1)
    have hw2J := isJFarNeighbor_iff.mp (mem_jFarNeighbors_iff.mp (mem_sdiff.mp hw2s).1)
    rcases hw1J.2.2.1 f hfG hw1f with hvf' | hdisj_f
    · exact absurd hvf' hvf
    · exact disjoint_left.mp hdisj_f (mem_erase.mpr ⟨Ne.symm hne, hw2f⟩) hw2J.2.1
  calc #((jFarNeighbors G j v \ {u}) ∩ openNhbd G {y})
      ≤ #((G.incEdges y \ {e₀}).biUnion fun f ↦ (jFarNeighbors G j v \ {u}) ∩ f) :=
        card_le_card hsub
    _ ≤ ∑ f ∈ G.incEdges y \ {e₀}, #((jFarNeighbors G j v \ {u}) ∩ f) := card_biUnion_le
    _ ≤ ∑ _f ∈ G.incEdges y \ {e₀}, 1 := sum_le_sum hpiece
    _ = #(G.incEdges y \ {e₀}) := by rw [sum_const, smul_eq_mul, mul_one]
    _ = G.degree y - 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hy_inc), ← degree_def, card_singleton]
    _ ≤ j - 1 := Nat.sub_le_sub_right hdy 1

/-- In a `C_3^{(3)}`-saturated `3`-uniform hypergraph `G`, for every `j ≥ 2`, each vertex `v` has
at most `2 * j ^ 2` `j`-far neighbors. -/
theorem card_jFarNeighbors_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {j : ℕ} (hj : 2 ≤ j) (v : V) :
    #(jFarNeighbors G j v) ≤ 2 * j ^ 2 := by
  by_contra hgt
  push Not at hgt
  rcases card_pos.mp (by omega : 0 < #(jFarNeighbors G j v)) with ⟨u, huJ⟩
  rcases isJFarNeighbor_iff.mp (mem_jFarNeighbors_iff.mp huJ) with ⟨hdu, huNv, hfar1, hfar2⟩
  rcases mem_openNhbd_singleton_iff.mp huNv with ⟨huv, e_init, he_init, hue_init, hve_init⟩
  let Ev := (G.incEdges u).filter (v ∈ ·)
  let Env := G.incEdges u \ Ev
  let k := #Ev
  have hk_pos : 1 ≤ k :=
    card_pos.mpr ⟨e_init, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he_init, hue_init⟩, hve_init⟩⟩
  have hpart : #Env + k = G.degree u := by
    dsimp only [Env, k]; rw [card_sdiff_add_card_eq_card (filter_subset _ _), degree_def]
  have hk_le : k ≤ j := by omega
  have hEnv_le : #Env ≤ j - k := by omega
  let A := Ev.biUnion fun e ↦ (e.erase u).erase v
  let B := Env.biUnion fun e ↦ e.erase u
  let C := B.biUnion fun y ↦ (jFarNeighbors G j v \ {u}) ∩ openNhbd G {y}
  have hA_card : #A ≤ k := by
    calc #A ≤ ∑ e ∈ Ev, #((e.erase u).erase v) := card_biUnion_le
      _ = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he ↦ by
          rcases mem_filter.mp he with ⟨he_inc, hve⟩
          rcases mem_incEdges_iff.mp he_inc with ⟨heG, hue⟩
          rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hve⟩), card_erase_of_mem hue,
            G.edge_card e heG]
      _ = k := by rw [sum_const, smul_eq_mul, mul_one]
  have hB_card : #B ≤ 2 * (j - k) := by
    calc #B ≤ ∑ e ∈ Env, #(e.erase u) := card_biUnion_le
      _ = ∑ _e ∈ Env, 2 := sum_congr rfl fun e he ↦ by
          rcases mem_incEdges_iff.mp (mem_sdiff.mp he).1 with ⟨heG, hue⟩
          rw [card_erase_of_mem hue, G.edge_card e heG]
      _ = 2 * #Env := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (j - k) := Nat.mul_le_mul_left 2 hEnv_le
  have hC_card : #C ≤ 2 * (j - k) * (j - 1) := by
    calc #C ≤ ∑ y ∈ B, #((jFarNeighbors G j v \ {u}) ∩ openNhbd G {y}) := card_biUnion_le
      _ ≤ ∑ _y ∈ B, (j - 1) := sum_le_sum fun y hy ↦ by
          rcases mem_biUnion.mp hy with ⟨e₀, he₀Env, hye₀_er⟩
          rcases mem_sdiff.mp he₀Env with ⟨he₀_inc, he₀NotEv⟩
          have hve₀ : v ∉ e₀ := fun hve ↦ he₀NotEv (mem_filter.mpr ⟨he₀_inc, hve⟩)
          rcases mem_incEdges_iff.mp he₀_inc with ⟨he₀G, hue₀⟩
          have hye₀ : y ∈ e₀ := mem_of_mem_erase hye₀_er
          have hdisj₀ : Disjoint (e₀.erase u) (openNhbd G {v}) := by
            rcases hfar1 e₀ he₀G hue₀ with hcontra | hd
            · exact absurd hcontra hve₀
            · exact hd
          exact card_jFar_adj_via_nonV_le he₀G hve₀ hye₀ hdisj₀
            (disjoint_left.mp hdisj₀ hye₀_er) (hfar2 e₀ he₀G hue₀ hve₀ y hye₀)
      _ = #B * (j - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * (j - k) * (j - 1) := Nat.mul_le_mul_right _ hB_card
  let S := insert u (A ∪ C)
  have hS_lt : #S < #(jFarNeighbors G j v) := by
    have h1 : #S ≤ 1 + #A + #C := by
      have hi := card_insert_le u (A ∪ C)
      have hu := card_union_le A C
      dsimp only [S]; omega
    obtain ⟨k', hk⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, hj_eq⟩ : ∃ m, j = k' + m + 1 := ⟨j - (k' + 1), by omega⟩
    have hm1 : j - k = m := by omega
    have hm2 : j - 1 = k' + m := by omega
    have hkA : #A ≤ k' + 1 := by omega
    have hpow : 2 * (k' + m + 1) ^ 2 = 2 * j ^ 2 := by rw [← hj_eq]
    rw [hm1, hm2] at hC_card
    nlinarith
  have hnot_sub : ¬ jFarNeighbors G j v ⊆ S := fun hsub ↦
    not_le_of_gt hS_lt (card_le_card hsub)
  rcases not_subset.mp hnot_sub with ⟨w, hwJ, hwNotS⟩
  have hwu : w ≠ u := fun hEq ↦ hwNotS (by simp [S, hEq])
  have hwNotA : w ∉ A := fun hm ↦ hwNotS (by simp [S, hm])
  have hwNotC : w ∉ C := fun hm ↦ hwNotS (by simp [S, hm])
  have hwFar := mem_jFarNeighbors_iff.mp hwJ
  have hwv : w ≠ v := (mem_openNhbd_singleton_iff.mp (isJFarNeighbor_iff.mp hwFar).2.1).1
  have hnotEdge : ({v, u, w} : Finset V) ∉ G.edges := fun hm ↦ by
    have hmEv : ({v, u, w} : Finset V) ∈ Ev :=
      mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨hm, by simp⟩, by simp⟩
    have hw_er : w ∈ (({v, u, w} : Finset V).erase u).erase v :=
      mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, by simp⟩⟩
    exact hwNotA (mem_biUnion.mpr ⟨{v, u, w}, hmEv, hw_er⟩)
  rcases exists_isLink_of_notMem hsat huv.symm hwv.symm hwu.symm hnotEdge with
    ⟨f₁, f₂, q, hl, _, _⟩ | ⟨f₁, f₂, q, hl, _, _⟩ | ⟨f₁, f₂, q, hl, hv1, _⟩
  · exact not_isLink_to_jFarNeighbor (mem_jFarNeighbors_iff.mp huJ) hl
  · exact not_isLink_to_jFarNeighbor hwFar hl
  · have hf₁_inc : f₁ ∈ G.incEdges u := mem_incEdges_iff.mpr ⟨hl.mem_edges_left, hl.mem_left⟩
    have hf₁Env : f₁ ∈ Env := mem_sdiff.mpr ⟨hf₁_inc, fun hm ↦ hv1 (mem_filter.mp hm).2⟩
    have hq1 : q ∈ f₁ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).1
    have hq2 : q ∈ f₂ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).2
    have hqu : q ≠ u := fun hEq ↦ hl.notMem_right (hEq ▸ hq2)
    have hqw : w ≠ q := fun hEq ↦ hl.notMem_left (hEq ▸ hq1)
    have hqB : q ∈ B := mem_biUnion.mpr ⟨f₁, hf₁Env, mem_erase.mpr ⟨hqu, hq1⟩⟩
    have hwNq : w ∈ openNhbd G {q} :=
      mem_openNhbd_singleton_iff.mpr ⟨hqw, f₂, hl.mem_edges_right, hl.mem_right, hq2⟩
    exact hwNotC (mem_biUnion.mpr ⟨q, hqB,
      mem_inter.mpr ⟨mem_sdiff.mpr ⟨hwJ, by simp [hwu]⟩, hwNq⟩⟩)

/-- In a `C_3^{(3)}`-saturated `3`-uniform hypergraph `G`, `#(garbageR8 G l) ≤ 2 * l ^ 2 * #H`
whenever `2 ≤ l`. -/
theorem card_garbageR8_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {l : ℕ} (hl : 2 ≤ l) :
    #(garbageR8 G l) ≤ 2 * l ^ 2 * #(highVertices G l) := by
  have hsub : garbageR8 G l ⊆ (highVertices G l).biUnion fun h ↦ jFarNeighbors G l h := by
    intro u hu
    rcases (mem_garbageR8_iff.mp hu).2.2 with ⟨h, hhH, hfar⟩
    exact mem_biUnion.mpr ⟨h, hhH, mem_jFarNeighbors_iff.mpr hfar⟩
  calc #(garbageR8 G l)
      ≤ #((highVertices G l).biUnion fun h ↦ jFarNeighbors G l h) := card_le_card hsub
    _ ≤ ∑ h ∈ highVertices G l, #(jFarNeighbors G l h) := card_biUnion_le
    _ ≤ ∑ _h ∈ highVertices G l, 2 * l ^ 2 :=
        sum_le_sum fun h _ ↦ card_jFarNeighbors_le hsat hl h
    _ = 2 * l ^ 2 * #(highVertices G l) := by rw [sum_const, smul_eq_mul, mul_comm]

/-- In a `C_3^{(3)}`-saturated `3`-uniform hypergraph `G` with `#G.edges ≤ 2 * |V|`, `2 ≤ l`,
and `1 ≤ |V|`, `#(garbageR8 G l) ≤ 12 * l ^ 4`. -/
theorem card_garbageR8_le_twelve_pow_four [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3))
    (hE : #G.edges ≤ 2 * Fintype.card V) {l : ℕ} (hl : 2 ≤ l) (hn : 1 ≤ Fintype.card V) :
    #(garbageR8 G l) ≤ 12 * l ^ 4 := by
  have hH := card_highVertices_le hn hE (by omega : 0 < l)
  calc #(garbageR8 G l)
      ≤ 2 * l ^ 2 * #(highVertices G l) := card_garbageR8_le hsat hl
    _ ≤ 2 * l ^ 2 * (6 * l ^ 2) := Nat.mul_le_mul_left _ hH
    _ = 12 * l ^ 4 := by ring

end FarNeighborBound

/-! ### 3. Lemma 6.2: All Vertices of Every `(L, 2, 2)` Edge Lie in `𝐑₈'` -/

section LowTwoTwoEdges

variable {V : Type*}

private lemma third_edge_of_not_far_deg_two [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {a a' b h z : V}
    (haa' : a ≠ a') (hab : a ≠ b)
    (he : ({a, a', b} : Finset V) ∈ G.edges)
    (hda : G.degree a = 2) (ha'L : a' ∈ lowVertices G l) (hbL : b ∈ lowVertices G l)
    (haR8 : a ∉ bfR8 G l) (hhH : h ∈ highVertices G l)
    (ha'Nh : a' ∉ openNhbd G {h})
    (he₁ : ({a, h, z} : Finset V) ∈ G.edges) (hza : z ≠ a) (hzb : z ≠ b) :
    z ≠ a' ∧ ({h, b, z} : Finset V) ∈ G.edges ∧
      IsLink G b h {a, a', b} {a, h, z} a ∧ IsLink G b z {a, a', b} {a, h, z} a := by
  have hHM := highVertices_subset_nonLowVertices G (by omega) hn
  have hdisjLM := disjoint_lowVertices_nonLowVertices G l
  have haL : a ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
  have hhM : h ∈ nonLowVertices G l := hHM hhH
  have hha : h ≠ a := fun hEq ↦ disjoint_left.mp hdisjLM haL (hEq ▸ hhM)
  have hha' : h ≠ a' := fun hEq ↦ disjoint_left.mp hdisjLM ha'L (hEq ▸ hhM)
  have hhb : h ≠ b := fun hEq ↦ disjoint_left.mp hdisjLM hbL (hEq ▸ hhM)
  have hza' : z ≠ a' := fun hEq ↦ ha'Nh (mem_openNhbd_singleton_iff.mpr
    ⟨hha'.symm, {a, h, z}, he₁, hEq ▸ by simp, by simp⟩)
  have hee₁ : ({a, a', b} : Finset V) ≠ {a, h, z} := fun hEq ↦
    hhb (by
      have hm : h ∈ ({a, a', b} : Finset V) := hEq ▸ by simp
      simpa [hha, hha'] using hm)
  have ha_edges : ∀ g ∈ G.edges, a ∈ g → g = {a, a', b} ∨ g = {a, h, z} :=
    fun g hg hag ↦ edges_of_deg_two hda hee₁ he (by simp) he₁ (by simp) hg hag
  have haNh : a ∈ openNhbd G {h} :=
    mem_openNhbd_singleton_iff.mpr ⟨hha.symm, {a, h, z}, he₁, by simp, by simp⟩
  have hnotFar : ¬ IsJFarNeighbor G l h a := fun hfar ↦
    haR8 (garbageR8_subset_bfR8 G l (mem_garbageR8_iff.mpr
      ⟨haL, fun h7 ↦ haR8 (bfR7'_subset_bfR8 G l h7), h, hhH, hfar⟩))
  have hbNh : b ∈ openNhbd G {h} := by
    by_contra hbNotNh
    apply hnotFar
    refine isJFarNeighbor_iff.mpr ⟨by omega, haNh, ?_, ?_⟩
    · intro g hg hag
      rcases ha_edges g hg hag with rfl | rfl
      · right
        refine disjoint_left.mpr fun w hw hwNh ↦ ?_
        rcases mem_erase.mp hw with ⟨hwa, hwe⟩
        simp only [mem_insert, mem_singleton] at hwe
        rcases hwe with rfl | rfl | rfl
        · exact hwa rfl
        · exact ha'Nh hwNh
        · exact hbNotNh hwNh
      · exact Or.inl (by simp)
    · intro g hg hag hhg w hwg
      rcases ha_edges g hg hag with rfl | rfl
      · simp only [mem_insert, mem_singleton] at hwg
        rcases hwg with rfl | rfl | rfl
        · omega
        · exact (mem_lowVertices_iff.mp ha'L).le
        · exact (mem_lowVertices_iff.mp hbL).le
      · exact absurd (by simp : h ∈ ({a, h, z} : Finset V)) hhg
  have hinter : ({a, a', b} : Finset V) ∩ {a, h, z} = {a} :=
    inter_triple_eq_singleton haa'.symm hha'.symm hza'.symm hab.symm hhb.symm hzb.symm
  have hl_bh : IsLink G b h {a, a', b} {a, h, z} a :=
    isLink_iff.mpr ⟨hhb.symm, he, he₁, by simp, by simp [hab.symm, hhb.symm, hzb.symm],
      by simp, by simp [hha, hha', hhb], hinter⟩
  have hl_bz : IsLink G b z {a, a', b} {a, h, z} a :=
    isLink_iff.mpr ⟨hzb.symm, he, he₁, by simp, by simp [hab.symm, hhb.symm, hzb.symm],
      by simp, by simp [hza, hza', hzb], hinter⟩
  rcases mem_openNhbd_singleton_iff.mp hbNh with ⟨_, e', he', hbe', hhe'⟩
  rcases exists_third_of_mem_edges he' hbe' hhe' hhb.symm with ⟨x, hxb, hxh, rfl⟩
  have hx_mem := hl_bh.mem_union_of_not_embeds hsat.not_embeds he'
  have hx_not_a : x ≠ a := fun hEq ↦ by
    subst hEq
    rcases ha_edges _ he' (by simp) with hEq | hEq
    · have : h ∈ ({x, a', b} : Finset V) := hEq ▸ by simp
      simp [hxh.symm, hha', hhb] at this
    · have : b ∈ ({x, h, z} : Finset V) := hEq ▸ by simp
      simp [hxb.symm, hhb.symm, hzb.symm] at this
  have hxz : x = z := by
    simp only [mem_union, mem_insert, mem_singleton] at hx_mem
    rcases hx_mem with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact absurd rfl hx_not_a
    · exact absurd (mem_openNhbd_singleton_iff.mpr ⟨hha'.symm, {b, h, x}, he', by simp, by simp⟩)
        ha'Nh
    · exact absurd rfl hxb
    · exact absurd rfl hx_not_a
    · exact absurd rfl hxh
    · rfl
  subst x
  exact ⟨hza', edge_213 he', hl_bh, hl_bz⟩

private lemma low_two_two_edge_contra [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {a₁ a₂ b h₁ h₂ : V}
    (ha12 : a₁ ≠ a₂) (ha1b : a₁ ≠ b) (ha2b : a₂ ≠ b)
    (he : ({a₁, a₂, b} : Finset V) ∈ G.edges)
    (hd1 : G.degree a₁ = 2) (hd2 : G.degree a₂ = 2) (hbL : b ∈ lowVertices G l)
    (ha1R8 : a₁ ∉ bfR8 G l) (ha2R8 : a₂ ∉ bfR8 G l)
    (hh1H : h₁ ∈ highVertices G l) (hh2H : h₂ ∈ highVertices G l)
    (ha1Nh1 : a₁ ∈ openNhbd G {h₁}) (ha2Nh2 : a₂ ∈ openNhbd G {h₂})
    (ha2NotNh1 : a₂ ∉ openNhbd G {h₁}) (ha1NotNh2 : a₁ ∉ openNhbd G {h₂})
    (hcod_ba1 : G.codegree {b, a₁} = 1) : False := by
  have hHM := highVertices_subset_nonLowVertices G (by omega) hn
  have hdisjLM := disjoint_lowVertices_nonLowVertices G l
  have ha1L : a₁ ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
  have ha2L : a₂ ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
  have hh1M : h₁ ∈ nonLowVertices G l := hHM hh1H
  have hh2M : h₂ ∈ nonLowVertices G l := hHM hh2H
  have hh1a1 : h₁ ≠ a₁ := fun hEq ↦ disjoint_left.mp hdisjLM ha1L (hEq ▸ hh1M)
  have hh1a2 : h₁ ≠ a₂ := fun hEq ↦ disjoint_left.mp hdisjLM ha2L (hEq ▸ hh1M)
  have hh1b : h₁ ≠ b := fun hEq ↦ disjoint_left.mp hdisjLM hbL (hEq ▸ hh1M)
  have hh2a1 : h₂ ≠ a₁ := fun hEq ↦ disjoint_left.mp hdisjLM ha1L (hEq ▸ hh2M)
  have hh2a2 : h₂ ≠ a₂ := fun hEq ↦ disjoint_left.mp hdisjLM ha2L (hEq ▸ hh2M)
  have hh2b : h₂ ≠ b := fun hEq ↦ disjoint_left.mp hdisjLM hbL (hEq ▸ hh2M)
  have hh12 : h₁ ≠ h₂ := fun hEq ↦ ha2NotNh1 (hEq ▸ ha2Nh2)
  rcases mem_openNhbd_singleton_iff.mp ha1Nh1 with ⟨_, e₁, he₁G, ha1e₁, hh1e₁⟩
  rcases exists_third_of_mem_edges he₁G ha1e₁ hh1e₁ hh1a1.symm with ⟨z₁, hz1a1, hz1h1, rfl⟩
  have hee₁ : ({a₁, a₂, b} : Finset V) ≠ {a₁, h₁, z₁} := fun hEq ↦ by
    have : h₁ ∈ ({a₁, a₂, b} : Finset V) := hEq ▸ by simp
    simp [hh1a1, hh1a2, hh1b] at this
  have hz1b : z₁ ≠ b := fun hEq ↦ by
    subst z₁
    have h2 := two_le_codegree_of_two_edges (u := b) (v := a₁) he he₁G hee₁
      (by simp) (by simp) (by simp) (by simp)
    omega
  have hz1h2 : z₁ ≠ h₂ := fun hEq ↦ ha1NotNh2
    (mem_openNhbd_singleton_iff.mpr ⟨hh2a1.symm, {a₁, h₁, z₁}, he₁G, by simp, hEq ▸ by simp⟩)
  rcases third_edge_of_not_far_deg_two hsat hl hn ha12 ha1b he hd1 ha2L hbL ha1R8 hh1H
      ha2NotNh1 he₁G hz1a1 hz1b with ⟨hz1a2, he₁'G, hl_bh1, hl_bz1⟩
  have ha1_edges : ∀ g ∈ G.edges, a₁ ∈ g → g = {a₁, a₂, b} ∨ g = {a₁, h₁, z₁} :=
    fun g hg hag ↦ edges_of_deg_two hd1 hee₁ he (by simp) he₁G (by simp) hg hag
  have hbad_h1z1 : IsBadPair G h₁ z₁ := by
    refine isBadPair_of_edge_codegree_le_one hsat hz1h1.symm (edge_231 he₁G) ?_ ?_
    · refine codegree_le_one_of_unique_edge (e₀ := {a₁, h₁, z₁}) fun g hg ha1g hh1g ↦ ?_
      rcases ha1_edges g hg ha1g with rfl | rfl
      · simp [hh1a1, hh1a2, hh1b] at hh1g
      · rfl
    · refine codegree_le_one_of_unique_edge (e₀ := {a₁, h₁, z₁}) fun g hg ha1g hz1g ↦ ?_
      rcases ha1_edges g hg ha1g with rfl | rfl
      · simp [hz1a1, hz1a2, hz1b] at hz1g
      · rfl
  rcases mem_openNhbd_singleton_iff.mp ha2Nh2 with ⟨_, e₂, he₂G, ha2e₂, hh2e₂⟩
  rcases exists_third_of_mem_edges he₂G ha2e₂ hh2e₂ hh2a2.symm with ⟨z₂, hz2a2, hz2h2, rfl⟩
  have hee₂ : ({a₁, a₂, b} : Finset V) ≠ {a₂, h₂, z₂} := fun hEq ↦ by
    have : h₂ ∈ ({a₁, a₂, b} : Finset V) := hEq ▸ by simp
    simp [hh2a1, hh2a2, hh2b] at this
  have ha2_edges : ∀ g ∈ G.edges, a₂ ∈ g → g = {a₁, a₂, b} ∨ g = {a₂, h₂, z₂} :=
    fun g hg hag ↦ edges_of_deg_two hd2 hee₂ he (by simp) he₂G (by simp) hg hag
  have hz2a1 : z₂ ≠ a₁ := fun hEq ↦ ha1NotNh2
    (mem_openNhbd_singleton_iff.mpr ⟨hh2a1.symm, {a₂, h₂, z₂}, he₂G, hEq ▸ by simp, by simp⟩)
  have hz2h1 : z₂ ≠ h₁ := fun hEq ↦ ha2NotNh1
    (mem_openNhbd_singleton_iff.mpr ⟨hh1a2.symm, {a₂, h₂, z₂}, he₂G, by simp, hEq ▸ by simp⟩)
  have hf_not : ({h₁, z₁, a₂} : Finset V) ∉ G.edges := fun hm ↦
    ha2NotNh1 (mem_openNhbd_singleton_iff.mpr ⟨hh1a2.symm, {h₁, z₁, a₂}, hm, by simp, by simp⟩)
  have hno_b_one : ∀ g ∈ G.edges, b ∈ g → a₁ ∉ g → a₂ ∉ g →
      ((h₁ ∈ g ∧ z₁ ∉ g) ∨ (z₁ ∈ g ∧ h₁ ∉ g)) → False := by
    intro g hg hbg ha1g ha2g hsplit
    rcases hsplit with ⟨hh1g, hz1g⟩ | ⟨hz1g, hh1g⟩
    · rcases exists_third_of_mem_edges hg hbg hh1g hh1b.symm with ⟨w, hwb, hwh1, rfl⟩
      have hwa1 : w ≠ a₁ := fun hEq ↦ ha1g (by simp [hEq])
      have hwa2 : w ≠ a₂ := fun hEq ↦ ha2g (by simp [hEq])
      have hwz1 : w ≠ z₁ := fun hEq ↦ hz1g (by simp [hEq])
      exact hsat.not_embeds (hl_bh1.embeds_looseCycle_of_edge hg
        (by simp [hwa1, hwa2, hwb, hwh1, hwz1]))
    · rcases exists_third_of_mem_edges hg hbg hz1g hz1b.symm with ⟨w, hwb, hwz1, rfl⟩
      have hwa1 : w ≠ a₁ := fun hEq ↦ ha1g (by simp [hEq])
      have hwa2 : w ≠ a₂ := fun hEq ↦ ha2g (by simp [hEq])
      have hwh1 : w ≠ h₁ := fun hEq ↦ hh1g (by simp [hEq])
      exact hsat.not_embeds (hl_bz1.embeds_looseCycle_of_edge hg
        (by simp [hwa1, hwa2, hwb, hwh1, hwz1]))
  have hhandle_a2_link : ∀ u₁ u₁' : V, ({u₁, u₁'} : Finset V) = {h₁, z₁} → u₁ ≠ u₁' →
      ∀ p₁ p₂ q, IsLink G a₂ u₁ p₁ p₂ q → u₁' ∉ p₁ → u₁' ∉ p₂ → False := by
    intro u₁ u₁' hpair hu1ne p₁ p₂ q hlnk _ hu1'2
    have hu1_cases := pair_eq_cases hpair hu1ne
    have ha2_not_p2 : a₂ ∉ p₂ := hlnk.notMem_right
    have ha1_not_p2 : a₁ ∉ p₂ := fun ha1p2 ↦ by
      rcases ha1_edges p₂ hlnk.mem_edges_right ha1p2 with rfl | rfl
      · exact ha2_not_p2 (by simp)
      · rcases hu1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hu1'2 (by simp)
    have hsplit_p2 : (h₁ ∈ p₂ ∧ z₁ ∉ p₂) ∨ (z₁ ∈ p₂ ∧ h₁ ∉ p₂) := by
      rcases hu1_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hlnk.mem_right, hu1'2⟩
      · exact Or.inr ⟨hlnk.mem_right, hu1'2⟩
    have hq1 : q ∈ p₁ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
    have hq2 : q ∈ p₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
    rcases ha2_edges p₁ hlnk.mem_edges_left hlnk.mem_left with rfl | rfl
    · have hqb : q = b := by
        simp only [mem_insert, mem_singleton] at hq1
        rcases hq1 with rfl | rfl | rfl
        · exact absurd hq2 ha1_not_p2
        · exact absurd hq2 ha2_not_p2
        · rfl
      exact hno_b_one p₂ hlnk.mem_edges_right (hqb ▸ hq2) ha1_not_p2 ha2_not_p2 hsplit_p2
    · have hq_hz : q = h₂ ∨ q = z₂ := by
        simp only [mem_insert, mem_singleton] at hq1
        rcases hq1 with rfl | rfl | rfl
        · exact absurd hq2 ha2_not_p2
        · exact Or.inl rfl
        · exact Or.inr rfl
      by_cases hz2b : z₂ = b
      · subst z₂
        rcases hq_hz with hqEq | hqEq
        · subst q
          have hb_not_p2 : b ∉ p₂ := fun hbp2 ↦ by
            have : b ∈ ({a₂, h₂, b} : Finset V) ∩ p₂ := mem_inter.mpr ⟨by simp, hbp2⟩
            rw [hlnk.inter_eq, mem_singleton] at this
            exact hh2b this.symm
          have hu1_ne_q : u₁ ≠ h₂ := hu1_cases.elim (fun h ↦ h.1 ▸ hh12) (fun h ↦ h.1 ▸ hz1h2)
          rcases exists_third_of_mem_edges hlnk.mem_edges_right hlnk.mem_right hq2 hu1_ne_q with
            ⟨w, hwu1, hwq, hp2Eq⟩
          have hl_u1q : IsLink G u₁ h₂ {h₁, b, z₁} {a₂, h₂, b} b := by
            refine isLink_iff.mpr ⟨hu1_ne_q, he₁'G, he₂G, ?_, ?_, by simp,
              by simp [hh12.symm, hh2b, hz1h2.symm], ?_⟩
            · rcases hu1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
            · rcases hu1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · simp [hh1a2, hh12, hh1b]
              · simp [hz1a2, hz1h2, hz1b]
            · rw [triple_213 h₁ b z₁, triple_312 a₂ h₂ b]
              exact inter_triple_eq_singleton hh1b hh1a2 hh12 hz1b hz1a2 hz1h2
          exact hsat.not_embeds (hl_u1q.embeds_looseCycle_of_edge (hp2Eq ▸ hlnk.mem_edges_right)
            (by
              simp only [mem_union, mem_insert, mem_singleton, not_or]
              have hw_not_u1' : w ≠ u₁' := fun hEq ↦ hu1'2 (hp2Eq ▸ by simp [hEq])
              have hw_not_b : w ≠ b := fun hEq ↦ hb_not_p2 (hp2Eq ▸ by simp [hEq])
              have hw_not_a2 : w ≠ a₂ := fun hEq ↦ ha2_not_p2 (hp2Eq ▸ by simp [hEq])
              rcases hu1_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨⟨hwu1, hw_not_b, hw_not_u1'⟩, ⟨hw_not_a2, hwq, hw_not_b⟩⟩
              · exact ⟨⟨hw_not_u1', hw_not_b, hwu1⟩, ⟨hw_not_a2, hwq, hw_not_b⟩⟩))
        · subst q
          exact hno_b_one p₂ hlnk.mem_edges_right hq2 ha1_not_p2 ha2_not_p2 hsplit_p2
      · -- Case 2: `z₂ ≠ b`
        rcases third_edge_of_not_far_deg_two hsat hl hn ha12.symm ha2b (edge_213 he)
            hd2 ha1L hbL ha2R8 hh2H ha1NotNh2 he₂G hz2a2 hz2b with ⟨_, he₂'G, _, _⟩
        by_cases hz12 : z₁ = z₂
        · subst z₂
          have hu1_eq : u₁ = h₁ ∧ u₁' = z₁ := by
            rcases hu1_cases with h | ⟨hu1z, _⟩
            · exact h
            · exact absurd (hu1z ▸ by simp : u₁ ∈ ({a₂, h₂, z₁} : Finset V)) hlnk.notMem_left
          rcases hu1_eq with ⟨hu1Eq, hu1'Eq⟩
          subst u₁; subst u₁'
          have hq_eq : q = h₂ :=
            hq_hz.elim id fun hqEq ↦ absurd (hqEq ▸ hq2) hu1'2
          subst q
          rcases exists_third_of_mem_edges hlnk.mem_edges_right hlnk.mem_right hq2 hh12 with
            ⟨w, hwh1, hwh2, hp2Eq⟩
          have hl_h12 : IsLink G h₁ h₂ {a₁, h₁, z₁} {a₂, h₂, z₁} z₁ := by
            refine isLink_iff.mpr ⟨hh12, he₁G, he₂G, by simp, by simp [hh1a2, hh12, hz2h1.symm],
              by simp, by simp [hh2a1, hh12.symm, hz1h2.symm], ?_⟩
            rw [triple_312 a₁ h₁ z₁, triple_312 a₂ h₂ z₁]
            exact inter_triple_eq_singleton hz1a1.symm ha12 hh2a1.symm hz1h1.symm hh1a2 hh12
          exact hsat.not_embeds (hl_h12.embeds_looseCycle_of_edge (hp2Eq ▸ hlnk.mem_edges_right)
            (by
              simp only [mem_union, mem_insert, mem_singleton, not_or]
              have hwa1 : w ≠ a₁ := fun hEq ↦ ha1_not_p2 (hp2Eq ▸ by simp [hEq])
              have hwa2 : w ≠ a₂ := fun hEq ↦ ha2_not_p2 (hp2Eq ▸ by simp [hEq])
              have hwz1 : w ≠ z₁ := fun hEq ↦ hu1'2 (hp2Eq ▸ by simp [hEq])
              exact ⟨⟨hwa1, hwh1, hwz1⟩, ⟨hwa2, hwh2, hwz1⟩⟩))
        · have hu1_ne_q : u₁ ≠ q := by
            rcases hu1_cases with ⟨hu1Eq, _⟩ | ⟨hu1Eq, _⟩ <;> rcases hq_hz with hqEq | hqEq <;>
              subst u₁ <;> subst q
            · exact hh12
            · exact hz2h1.symm
            · exact hz1h2
            · exact hz12
          have hl_u1q : IsLink G u₁ q {h₁, b, z₁} {h₂, b, z₂} b := by
            refine isLink_iff.mpr ⟨hu1_ne_q, he₁'G, he₂'G, ?_, ?_, ?_, ?_, ?_⟩
            · rcases hu1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
            · rcases hu1_cases with ⟨hu1Eq, _⟩ | ⟨hu1Eq, _⟩ <;> subst u₁
              · simp [hh12, hh1b, hz2h1.symm]
              · simp [hz1h2, hz1b, hz12]
            · rcases hq_hz with hqEq | hqEq <;> subst q <;> simp
            · rcases hq_hz with hqEq | hqEq <;> subst q
              · simp [hh12.symm, hh2b, hz1h2.symm]
              · simp [hz2h1, hz2b, Ne.symm hz12]
            · rw [triple_213 h₁ b z₁, triple_213 h₂ b z₂]
              exact inter_triple_eq_singleton hh1b hh12 hz2h1.symm hz1b hz1h2 hz12
          rcases exists_third_of_mem_edges hlnk.mem_edges_right hlnk.mem_right hq2 hu1_ne_q with
            ⟨w, hwu1, hwq, hp2Eq⟩
          have hw_mem := hl_u1q.mem_union_of_not_embeds hsat.not_embeds
            (hp2Eq ▸ hlnk.mem_edges_right)
          have hwb : w = b := by
            have hw_not_u1' : w ≠ u₁' := fun hEq ↦ hu1'2 (hp2Eq ▸ by simp [hEq])
            have hw_not_p1 : w ∉ ({a₂, h₂, z₂} : Finset V) := fun hwp1 ↦ by
              have : w ∈ ({a₂, h₂, z₂} : Finset V) ∩ p₂ :=
                mem_inter.mpr ⟨hwp1, hp2Eq ▸ by simp⟩
              rw [hlnk.inter_eq, mem_singleton] at this
              exact hwq this
            simp only [mem_union, mem_insert, mem_singleton] at hw_mem
            rcases hw_mem with (rfl | rfl | rfl) | (rfl | rfl | rfl)
            · rcases hu1_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact absurd h1.symm hwu1
              · exact absurd h2.symm hw_not_u1'
            · rfl
            · rcases hu1_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact absurd h2.symm hw_not_u1'
              · exact absurd h1.symm hwu1
            · exact absurd (by simp : w ∈ ({a₂, w, z₂} : Finset V)) hw_not_p1
            · rfl
            · exact absurd (by simp : w ∈ ({a₂, h₂, w} : Finset V)) hw_not_p1
          exact hno_b_one p₂ hlnk.mem_edges_right (hp2Eq ▸ hwb ▸ by simp) ha1_not_p2 ha2_not_p2
            hsplit_p2
  rcases exists_isLink_of_notMem hsat hz1h1.symm hh1a2 hz1a2 hf_not with
    ⟨p₁, p₂, q, hlnk, _, _⟩ | ⟨p₁, p₂, q, hlnk, hz11, hz12⟩ | ⟨p₁, p₂, q, hlnk, hh11, hh12'⟩
  · exact (isBadPair_iff.mp hbad_h1z1).2 (isGoodPair_iff.mpr ⟨p₁, p₂, q, hlnk⟩)
  · exact hhandle_a2_link h₁ z₁ rfl hz1h1.symm p₂ p₁ q hlnk.symm hz12 hz11
  · exact hhandle_a2_link z₁ h₁ (pair_comm z₁ h₁) hz1h1 p₂ p₁ q hlnk.symm hh12' hh11

/-- All three vertices of every `(L, 2, 2)` edge `{a₁, a₂, b}` (`d(a₁) = d(a₂) = 2`, `b ∈ L`) lie
in `bfR8' G l` whenever `G` is `C_3^{(3)}`-saturated, `9 ≤ l`, and `l ^ 3 ≤ |V|`. -/
theorem subset_bfR8'_of_low_two_two_edge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {a₁ a₂ b : V}
    (ha12 : a₁ ≠ a₂) (ha1b : a₁ ≠ b) (ha2b : a₂ ≠ b)
    (he : ({a₁, a₂, b} : Finset V) ∈ G.edges)
    (hd1 : G.degree a₁ = 2) (hd2 : G.degree a₂ = 2) (hbL : b ∈ lowVertices G l) :
    ({a₁, a₂, b} : Finset V) ⊆ bfR8' G l := by
  by_contra hnot
  have ha1L : a₁ ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
  have ha2L : a₂ ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
  have ha1R8 : a₁ ∉ bfR8 G l :=
    notMem_bfR8_of_low_edge_not_subset ha12 ha1b he (by omega) ha2L hbL hnot
  have he_swap : ({a₂, a₁, b} : Finset V) ∈ G.edges := edge_213 he
  have hnot_swap : ¬ ({a₂, a₁, b} : Finset V) ⊆ bfR8' G l := fun hsub ↦
    hnot (triple_213 a₂ a₁ b ▸ hsub)
  have ha2R8 : a₂ ∉ bfR8 G l :=
    notMem_bfR8_of_low_edge_not_subset ha12.symm ha2b he_swap (by omega) ha1L hbL hnot_swap
  have ha1R1 : a₁ ∉ garbageR1 G l := fun hm ↦
    ha1R8 (bfR1'_subset_bfR8 G l (bfR1_subset_bfR1' G hl (garbageR1_subset_bfR1 G l hm)))
  have ha2R1 : a₂ ∉ garbageR1 G l := fun hm ↦
    ha2R8 (bfR1'_subset_bfR8 G l (bfR1_subset_bfR1' G hl (garbageR1_subset_bfR1 G l hm)))
  rcases exists_high_neighbor_of_notMem_garbageR1 hl hn (by omega : G.degree a₁ ≤ 8) ha1R1 with
    ⟨h₁, hh1H, ha1Nh1⟩
  rcases exists_high_neighbor_of_notMem_garbageR1 hl hn (by omega : G.degree a₂ ≤ 8) ha2R1 with
    ⟨h₂, hh2H, ha2Nh2⟩
  have hHM := highVertices_subset_nonLowVertices G (by omega) hn
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hh1_not_e : h₁ ∉ ({a₁, a₂, b} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ disjoint_left.mp hdisj ha1L (h ▸ hHM hh1H),
      fun h ↦ disjoint_left.mp hdisj ha2L (h ▸ hHM hh1H),
      fun h ↦ disjoint_left.mp hdisj hbL (h ▸ hHM hh1H)⟩
  have hh2_not_e : h₂ ∉ ({a₁, a₂, b} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ disjoint_left.mp hdisj ha1L (h ▸ hHM hh2H),
      fun h ↦ disjoint_left.mp hdisj ha2L (h ▸ hHM hh2H),
      fun h ↦ disjoint_left.mp hdisj hbL (h ▸ hHM hh2H)⟩
  have ha2NotNh1 : a₂ ∉ openNhbd G {h₁} := fun ha2n ↦
    not_two_degree_two_neighbors_in_edge hsat he hh1_not_e (by simp) (by simp) ha12 ha1Nh1 ha2n
      hd1 hd2
  have ha1NotNh2 : a₁ ∉ openNhbd G {h₂} := fun ha1n ↦
    not_two_degree_two_neighbors_in_edge hsat he hh2_not_e (by simp) (by simp) ha12 ha1n ha2Nh2
      hd1 hd2
  have hc1_pos : 1 ≤ G.codegree {b, a₁} := by
    rw [codegree_def]
    exact card_pos.mpr ⟨{a₁, a₂, b}, mem_filter.mpr ⟨he, by simp [insert_subset_iff]⟩⟩
  have hc2_pos : 1 ≤ G.codegree {b, a₂} := by
    rw [codegree_def]
    exact card_pos.mpr ⟨{a₁, a₂, b}, mem_filter.mpr ⟨he, by simp [insert_subset_iff]⟩⟩
  have hc1_le := (codegree_pair_le_degree_right G b a₁).trans hd1.le
  have hc2_le := (codegree_pair_le_degree_right G b a₂).trans hd2.le
  have hcod1_or : G.codegree {b, a₁} = 1 ∨ G.codegree {b, a₂} = 1 := by
    by_contra hboth
    have hc1 : G.codegree {b, a₁} = 2 := by omega
    have hc2 : G.codegree {b, a₂} = 2 := by omega
    exact ha12 (eq_of_degree_two_codegree_two hsat ha1b.symm ha2b.symm hd1 hc1 hd2 hc2)
  rcases hcod1_or with hc1 | hc2
  · exact low_two_two_edge_contra hsat hl hn ha12 ha1b ha2b he hd1 hd2 hbL ha1R8 ha2R8 hh1H hh2H
      ha1Nh1 ha2Nh2 ha2NotNh1 ha1NotNh2 hc1
  · exact low_two_two_edge_contra hsat hl hn ha12.symm ha2b ha1b he_swap hd2 hd1 hbL ha2R8 ha1R8
      hh2H hh1H ha2Nh2 ha1Nh1 ha1NotNh2 ha2NotNh1 hc2

end LowTwoTwoEdges

/-! ### 4. Lemma 6.3: Low Edges with a `1`-Flat `2`-Vertex and Degrees `≤ 3` Lie in `𝐑₈'` -/

section LowOneFlatTwoLeThree

variable {V : Type*}

private lemma first_edge_has_partner_of_link_avoiding_t [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3))
    {z z' a t : V} (hzz' : z ≠ z') (hza : z ≠ a) (hz'a : z' ≠ a)
    (hzt : z ≠ t) (hz't : z' ≠ t) (hat : a ≠ t)
    (he_zza : ({z, z', a} : Finset V) ∈ G.edges)
    (he_zzt : ({z, z', t} : Finset V) ∈ G.edges)
    {m₁ m₂ : Finset V} {w₁ : V} (hl : IsLink G z a m₁ m₂ w₁) (ht1 : t ∉ m₁) :
    z' ∈ m₁ := by
  by_contra hz'1
  have hz'_mem := hl.mem_union_of_not_embeds hsat.not_embeds (edge_132 he_zza)
  have hz'2 : z' ∈ m₂ := (mem_union.mp hz'_mem).resolve_left hz'1
  have hw1_1 : w₁ ∈ m₁ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self w₁)).1
  have hw1_2 : w₁ ∈ m₂ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self w₁)).2
  have hw1z : w₁ ≠ z := fun hEq ↦ hl.notMem_right (hEq ▸ hw1_2)
  have hw1z' : w₁ ≠ z' := fun hEq ↦ hz'1 (hEq ▸ hw1_1)
  have hw1a : w₁ ≠ a := fun hEq ↦ hl.notMem_left (hEq ▸ hw1_1)
  have hw1t : w₁ ≠ t := fun hEq ↦ ht1 (hEq ▸ hw1_1)
  rcases exists_third_of_mem_edges hl.mem_edges_left hl.mem_left hw1_1 hw1z.symm with
    ⟨w₂, hw2z, hw2w1, hm1Eq⟩
  have hw2z' : w₂ ≠ z' := fun hEq ↦ hz'1 (hm1Eq ▸ by simp [hEq])
  have hw2a : w₂ ≠ a := fun hEq ↦ hl.notMem_left (hm1Eq ▸ by simp [hEq])
  have hw2t : w₂ ≠ t := fun hEq ↦ ht1 (hm1Eq ▸ by simp [hEq])
  have hm2Eq : m₂ = {w₁, z', a} :=
    edge_eq_of_mem_three hl.mem_edges_right hw1_2 hz'2 hl.mem_right hw1z' hw1a hz'a
  refine hsat.not_embeds (embed_six (x := w₁) (y := z') (z := z) (a := a) (b := t) (c := w₂) ?_
    (hm2Eq ▸ hl.mem_edges_right) (edge_213 he_zzt) (hm1Eq ▸ hl.mem_edges_left))
  simp [List.pairwise_cons, hw1z', hw1z, hw1a, hw1t, hw2w1.symm, hzz'.symm, hz'a, hz't,
    hw2z'.symm, hza, hzt, hw2z.symm, hat, hw2a.symm, hw2t.symm]

private lemma unpack_sxy_from_link [DecidableEq V] {G : UniformHypergraph 3 V}
    {s h u a t r : V} (hsh : s ≠ h) (hsu : s ≠ u) (hhu : h ≠ u)
    {p₁ : Finset V} {q : V} (hl : IsLink G s r p₁ {h, u, r} q)
    (hap₁ : a ∉ p₁) (htp₁ : t ∉ p₁) :
    ∃ x x' y : V, ({x, x'} : Finset V) = {h, u} ∧ x ≠ x' ∧
      y ≠ s ∧ y ≠ x ∧ y ≠ x' ∧ y ≠ a ∧ y ≠ t ∧ ({s, x, y} : Finset V) ∈ G.edges := by
  have hq1 := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).1
  have hq2 := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).2
  simp only [mem_insert, mem_singleton] at hq2
  rcases hq2 with rfl | rfl | rfl
  · have hu_not : u ∉ p₁ := fun hm ↦
      hhu ((mem_singleton.mp (hl.inter_eq ▸ mem_inter.mpr ⟨hm, by simp⟩)).symm)
    rcases exists_third_of_mem_edges hl.mem_edges_left hl.mem_left hq1 hsh with
      ⟨y, hys, hyh, rfl⟩
    exact ⟨q, u, y, rfl, hhu, hys, hyh, fun hEq ↦ hu_not (by simp [hEq]),
      fun hEq ↦ hap₁ (by simp [hEq]), fun hEq ↦ htp₁ (by simp [hEq]), hl.mem_edges_left⟩
  · have hh_not : h ∉ p₁ := fun hm ↦
      hhu (mem_singleton.mp (hl.inter_eq ▸ mem_inter.mpr ⟨hm, by simp⟩))
    rcases exists_third_of_mem_edges hl.mem_edges_left hl.mem_left hq1 hsu with
      ⟨y, hys, hyu, rfl⟩
    exact ⟨q, h, y, pair_comm q h, hhu.symm, hys, hyu, fun hEq ↦ hh_not (by simp [hEq]),
      fun hEq ↦ hap₁ (by simp [hEq]), fun hEq ↦ htp₁ (by simp [hEq]), hl.mem_edges_left⟩
  · exact absurd hq1 hl.notMem_left

private lemma low_edge_oneFlat_two_three_three_contra [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h u a b t : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l)
    (haL : a ∈ lowVertices G l) (hbL : b ∈ lowVertices G l) (htL : t ∈ lowVertices G l)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (hua : u ≠ a) (hub : u ≠ b) (hut : u ≠ t)
    (he : ({a, b, t} : Finset V) ∈ G.edges)
    (he_hut : ({h, u, t} : Finset V) ∈ G.edges)
    (he_hua : ({h, u, a} : Finset V) ∈ G.edges)
    (hinc_t : G.incEdges t = {{a, b, t}, {h, u, t}})
    (hda : G.degree a = 3) (hdb : G.degree b = 3) : False := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hha : h ≠ a := fun hEq ↦ disjoint_left.mp hdisj haL (hEq ▸ hhM)
  have hhb : h ≠ b := fun hEq ↦ disjoint_left.mp hdisj hbL (hEq ▸ hhM)
  have hht : h ≠ t := fun hEq ↦ disjoint_left.mp hdisj htL (hEq ▸ hhM)
  have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {a, b, t} ∨ g = {h, u, t} := fun g hg htg ↦ by
    have hm : g ∈ ({{a, b, t}, {h, u, t}} : Finset (Finset V)) :=
      hinc_t ▸ mem_incEdges_iff.mpr ⟨hg, htg⟩
    simpa using hm
  have hhat_not : ({h, a, t} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases ht_edges _ hm (by simp) with hEq | hEq
    · have : h ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
      simp [hha, hhb, hht] at this
    · have : a ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
      simp [hha.symm, hua.symm, hat] at this
  have huat_not : ({u, a, t} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases ht_edges _ hm (by simp) with hEq | hEq
    · have : u ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
      simp [hua, hub, hut] at this
    · have : a ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
      simp [hha.symm, hua.symm, hat] at this
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hha hht hat hhat_not
      (fun g hg htg ↦ by
        rcases ht_edges g hg htg with rfl | rfl
        · exact one_lt_card.mpr ⟨a, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, hat⟩
        · exact one_lt_card.mpr ⟨h, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, hht⟩) with ⟨f₁, f₂, s₁, hl_ha, _, ht_f₂⟩
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hua hut hat huat_not
      (fun g hg htg ↦ by
        rcases ht_edges g hg htg with rfl | rfl
        · exact one_lt_card.mpr ⟨a, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, hat⟩
        · exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, hut⟩) with ⟨g₁, g₂, s, hl_ua, ht_g₁, ht_g₂⟩
  have hh_g₁ : h ∈ g₁ :=
    first_edge_has_partner_of_link_avoiding_t hsat hhu.symm hua hha hut hht hat
      (edge_213 he_hua) (edge_213 he_hut) hl_ua ht_g₁
  have hee_hua : ({a, b, t} : Finset V) ≠ {h, u, a} := fun hEq ↦ by
    have : h ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
    simp [hha, hhb, hht] at this
  have hf₂_ne_e : f₂ ≠ {a, b, t} := fun hEq ↦ ht_f₂ (hEq ▸ by simp)
  have hf₂_ne_hua : f₂ ≠ {h, u, a} := fun hEq ↦ hl_ha.notMem_right (hEq ▸ by simp)
  have ha_edges0 : ∀ p ∈ G.edges, a ∈ p → p = {a, b, t} ∨ p = {h, u, a} ∨ p = f₂ :=
    fun p hp hap ↦ edges_of_deg_three hda hee_hua hf₂_ne_e.symm hf₂_ne_hua.symm
      he (by simp) he_hua (by simp) hl_ha.mem_edges_right hl_ha.mem_right hp hap
  have hg₂_eq_f₂ : g₂ = f₂ := by
    rcases ha_edges0 g₂ hl_ua.mem_edges_right hl_ua.mem_right with rfl | rfl | rfl
    · exact absurd (by simp : t ∈ ({a, b, t} : Finset V)) ht_g₂
    · exact absurd (by simp : u ∈ ({h, u, a} : Finset V)) hl_ua.notMem_right
    · rfl
  have hh_not_g₂ : h ∉ g₂ := hg₂_eq_f₂ ▸ hl_ha.notMem_right
  have hu_not_g₂ : u ∉ g₂ := hl_ua.notMem_right
  have hs_g₁ : s ∈ g₁ := (mem_inter.mp (hl_ua.inter_eq ▸ mem_singleton_self s)).1
  have hs_g₂ : s ∈ g₂ := (mem_inter.mp (hl_ua.inter_eq ▸ mem_singleton_self s)).2
  have hsh : s ≠ h := fun hEq ↦ hh_not_g₂ (hEq ▸ hs_g₂)
  have hsu : s ≠ u := fun hEq ↦ hu_not_g₂ (hEq ▸ hs_g₂)
  have hsa : s ≠ a := fun hEq ↦ hl_ua.notMem_left (hEq ▸ hs_g₁)
  have hst : s ≠ t := fun hEq ↦ ht_g₁ (hEq ▸ hs_g₁)
  have hg₁_eq : g₁ = {h, u, s} :=
    edge_eq_of_mem_three hl_ua.mem_edges_left hh_g₁ hl_ua.mem_left hs_g₁ hhu hsh.symm hsu.symm
  have he_hus : ({h, u, s} : Finset V) ∈ G.edges := hg₁_eq ▸ hl_ua.mem_edges_left
  rcases exists_third_of_mem_edges hl_ua.mem_edges_right hs_g₂ hl_ua.mem_right hsa with
    ⟨s', hs's, hs'a, hg₂_eq'⟩
  have hg₂_eq : g₂ = {s, s', a} := hg₂_eq'.trans (triple_132 s a s')
  have he_ssa : ({s, s', a} : Finset V) ∈ G.edges := hg₂_eq ▸ hl_ua.mem_edges_right
  have hs'h : s' ≠ h := fun hEq ↦ hh_not_g₂ (hg₂_eq ▸ by simp [hEq])
  have hs'u : s' ≠ u := fun hEq ↦ hu_not_g₂ (hg₂_eq ▸ by simp [hEq])
  have hs't : s' ≠ t := fun hEq ↦ ht_g₂ (hg₂_eq ▸ by simp [hEq])
  have ha_edges : ∀ p ∈ G.edges, a ∈ p → p = {a, b, t} ∨ p = {h, u, a} ∨ p = {s, s', a} := by
    intro p hp hap
    have hm := ha_edges0 p hp hap
    rwa [← hg₂_eq_f₂, hg₂_eq] at hm
  by_cases hsb : s = b
  · -- Case 1: `s = b`
    subst s
    have he_e_ne3 : ({a, b, t} : Finset V) ≠ {b, s', a} := fun hEq ↦ by
      have : t ∈ ({b, s', a} : Finset V) := hEq ▸ by simp
      simp [hst.symm, hs't.symm, hat.symm] at this
    have he_hub_ne1 : ({h, u, b} : Finset V) ≠ {a, b, t} := fun hEq ↦ by
      have : h ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
      simp [hha, hhb, hht] at this
    have he_hub_ne3 : ({h, u, b} : Finset V) ≠ {b, s', a} := fun hEq ↦ by
      have : h ∈ ({b, s', a} : Finset V) := hEq ▸ by simp
      simp [hsh.symm, hs'h.symm, hha] at this
    have hb_edges : ∀ p ∈ G.edges, b ∈ p → p = {a, b, t} ∨ p = {b, s', a} ∨ p = {h, u, b} :=
      fun p hp hbp ↦ edges_of_deg_three hdb he_e_ne3 he_hub_ne1.symm he_hub_ne3.symm
        he (by simp) he_ssa (by simp) he_hus (by simp) hp hbp
    have hbad_ab : IsBadPair G a b := by
      refine isBadPair_of_edge_codegree_le_one hsat hab he ?_ ?_
      · refine codegree_le_one_of_unique_edge (e₀ := {a, b, t}) fun g hg htg hag ↦ ?_
        rcases ht_edges g hg htg with rfl | rfl
        · rfl
        · simp [hha.symm, hua.symm, hat] at hag
      · refine codegree_le_one_of_unique_edge (e₀ := {a, b, t}) fun g hg htg hbg ↦ ?_
        rcases ht_edges g hg htg with rfl | rfl
        · rfl
        · simp [hhb.symm, hub.symm, hbt] at hbg
    have habh_not : ({a, b, h} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases ha_edges _ hm (by simp) with hEq | hEq | hEq
      · have : h ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
        simp [hha, hhb, hht] at this
      · have : b ∈ ({h, u, a} : Finset V) := hEq ▸ by simp
        simp [hhb.symm, hub.symm, hab.symm] at this
      · have : h ∈ ({b, s', a} : Finset V) := hEq ▸ by simp
        simp [hhb, hs'h.symm, hha] at this
    rcases exists_isLink_of_notMem hsat hab hha.symm hhb.symm habh_not with
      ⟨p₁, p₂, q, hl, _, _⟩ | ⟨p₁, p₂, q, hl, hb1, _⟩ | ⟨p₁, p₂, q, hl, ha1, _⟩
    · exact (isBadPair_iff.mp hbad_ab).2 (isGoodPair_iff.mpr ⟨p₁, p₂, q, hl⟩)
    · rcases ha_edges p₁ hl.mem_edges_left hl.mem_left with rfl | rfl | rfl
      · exact hb1 (by simp)
      · exact hl.notMem_left (by simp)
      · exact hb1 (by simp)
    · rcases hb_edges p₁ hl.mem_edges_left hl.mem_left with rfl | rfl | rfl
      · exact ha1 (by simp)
      · exact ha1 (by simp)
      · exact hl.notMem_left (by simp)
  · -- Case 2: `s ≠ b`
    have hsat_not : ({s, a, t} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases ht_edges _ hm (by simp) with hEq | hEq
      · have : s ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
        simp [hsa, hsb, hst] at this
      · have : a ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
        simp [hha.symm, hua.symm, hat] at this
    have hex_sxy : ∃ x x' y : V, ({x, x'} : Finset V) = {h, u} ∧ x ≠ x' ∧
        y ≠ s ∧ y ≠ x ∧ y ≠ x' ∧ y ≠ a ∧ y ≠ t ∧ ({s, x, y} : Finset V) ∈ G.edges := by
      rcases exists_isLink_of_notMem hsat hsa hst hat hsat_not with
        ⟨p₁, p₂, q, hl, ht1, ht2⟩ | ⟨p₁, p₂, q, hl, ha1, ha2⟩ | ⟨p₁, p₂, q, hl, hs1, _⟩
      · rcases ha_edges p₂ hl.mem_edges_right hl.mem_right with rfl | rfl | rfl
        · exact absurd (by simp : t ∈ ({a, b, t} : Finset V)) ht2
        · exact unpack_sxy_from_link hsh hsu hhu hl hl.notMem_left ht1
        · exact absurd (by simp : s ∈ ({s, s', a} : Finset V)) hl.notMem_right
      · rcases ht_edges p₂ hl.mem_edges_right hl.mem_right with rfl | rfl
        · exact absurd (by simp : a ∈ ({a, b, t} : Finset V)) ha2
        · exact unpack_sxy_from_link hsh hsu hhu hl ha1 hl.notMem_left
      · rcases ha_edges p₁ hl.mem_edges_left hl.mem_left with rfl | rfl | rfl
        · exact absurd (by simp : t ∈ ({a, b, t} : Finset V)) hl.notMem_left
        · rcases ht_edges p₂ hl.mem_edges_right hl.mem_right with rfl | rfl
          · exact absurd (by simp : a ∈ ({a, b, t} : Finset V)) hl.notMem_right
          · have hh_in : h ∈ ({h, u, a} : Finset V) ∩ {h, u, t} := mem_inter.mpr ⟨by simp, by simp⟩
            have hu_in : u ∈ ({h, u, a} : Finset V) ∩ {h, u, t} := mem_inter.mpr ⟨by simp, by simp⟩
            rw [hl.inter_eq, mem_singleton] at hh_in hu_in
            exact absurd (hh_in.trans hu_in.symm) hhu
        · exact absurd (by simp : s ∈ ({s, s', a} : Finset V)) hs1
    rcases hex_sxy with ⟨x, x', y, hxx'Eq, hxx', hys, hyx, hyx', hya, _, he_sxy⟩
    have hx_cases := pair_eq_cases hxx'Eq hxx'
    have hsx : s ≠ x := hx_cases.elim (fun h ↦ h.1 ▸ hsh) (fun h ↦ h.1 ▸ hsu)
    have hsx' : s ≠ x' := hx_cases.elim (fun h ↦ h.2 ▸ hsu) (fun h ↦ h.2 ▸ hsh)
    have hxa : x ≠ a := hx_cases.elim (fun h ↦ h.1 ▸ hha) (fun h ↦ h.1 ▸ hua)
    have hx'a : x' ≠ a := hx_cases.elim (fun h ↦ h.2 ▸ hua) (fun h ↦ h.2 ▸ hha)
    have hys' : y = s' := by
      by_contra hys'_ne
      have hs'x : s' ≠ x := hx_cases.elim (fun h ↦ h.1 ▸ hs'h) (fun h ↦ h.1 ▸ hs'u)
      have hs'x' : s' ≠ x' := hx_cases.elim (fun h ↦ h.2 ▸ hs'u) (fun h ↦ h.2 ▸ hs'h)
      have he_xx'a : ({x, x', a} : Finset V) ∈ G.edges := by
        rcases hx_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_hua
        · exact edge_213 he_hua
      refine hsat.not_embeds (embed_six (x := s) (y := x) (z := a) (a := y) (b := x') (c := s')
        ?_ he_sxy (edge_132 he_xx'a) (edge_312 he_ssa))
      simp [List.pairwise_cons, hsx, hsa, hys.symm, hsx', hs's.symm, hxa, hyx.symm, hxx',
        hs'x.symm, hya.symm, hx'a.symm, hs'a.symm, hyx', hys'_ne, hs'x'.symm]
    subst y
    have hs'b : s' ≠ b := by
      intro hs'b_eq
      subst s'
      have hxt : x ≠ t := hx_cases.elim (fun h ↦ h.1 ▸ hht) (fun h ↦ h.1 ▸ hut)
      have hx't : x' ≠ t := hx_cases.elim (fun h ↦ h.2 ▸ hut) (fun h ↦ h.2 ▸ hht)
      have he_xx't : ({x, x', t} : Finset V) ∈ G.edges := by
        rcases hx_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_hut
        · exact edge_213 he_hut
      refine hsat.not_embeds (embed_six (x := b) (y := x) (z := t) (a := s) (b := x') (c := a)
        ?_ (edge_321 he_sxy) (edge_132 he_xx't) (edge_321 he))
      simp [List.pairwise_cons, hyx, hbt, Ne.symm hsb, hyx', hab.symm, hxt, hxx', hsx.symm, hxa,
        hst.symm, hx't.symm, hat.symm, hsx', hsa, hx'a]
    have hbad_sy : IsBadPair G s s' := by
      refine isBadPair_of_edge_codegree_le_one hsat hs's.symm he_ssa ?_ ?_
      · refine codegree_le_one_of_unique_edge (e₀ := {s, s', a}) fun g hg hag hsg ↦ ?_
        rcases ha_edges g hg hag with rfl | rfl | rfl
        · simp [hsa, hsb, hst] at hsg
        · simp [hsh, hsu, hsa] at hsg
        · rfl
      · refine codegree_le_one_of_unique_edge (e₀ := {s, s', a}) fun g hg hag hyg ↦ ?_
        rcases ha_edges g hg hag with rfl | rfl | rfl
        · simp [hs'a, hs'b, hs't] at hyg
        · simp [hs'h, hs'u, hs'a] at hyg
        · rfl
    have hsyt_not : ({s, s', t} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases ht_edges _ hm (by simp) with hEq | hEq
      · have : s ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
        simp [hsa, hsb, hst] at this
      · have : s ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
        simp [hsh, hsu, hst] at this
    have hhandle_t_link : ∀ q₁ q₁' : V, ({q₁, q₁'} : Finset V) = {s, s'} → q₁ ≠ q₁' →
        ∀ p₁ p₂ c, IsLink G t q₁ p₁ p₂ c → q₁' ∉ p₁ → q₁' ∉ p₂ → False := by
      intro q₁ q₁' hpair hqne p₁ p₂ c hlnk _ hq1'2
      have hq_cases := pair_eq_cases hpair hqne
      have hq1a : q₁ ≠ a := by rcases hq_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hq1'a : q₁' ≠ a := by rcases hq_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hq1b : q₁ ≠ b := hq_cases.elim (fun h ↦ h.1 ▸ hsb) (fun h ↦ h.1 ▸ hs'b)
      have hq1'b : q₁' ≠ b := hq_cases.elim (fun h ↦ h.2 ▸ hs'b) (fun h ↦ h.2 ▸ hsb)
      have hq1t : q₁ ≠ t := by rcases hq_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hq1't : q₁' ≠ t := by rcases hq_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hq1h : q₁ ≠ h := by rcases hq_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hq1'h : q₁' ≠ h := by rcases hq_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hq1u : q₁ ≠ u := by rcases hq_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hq1'u : q₁' ≠ u := by rcases hq_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have he_qq'a : ({q₁, q₁', a} : Finset V) ∈ G.edges := by
        rcases hq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_ssa
        · exact edge_213 he_ssa
      have ha_not_p2 : a ∉ p₂ := fun hap2 ↦ by
        rcases ha_edges p₂ hlnk.mem_edges_right hap2 with rfl | rfl | rfl
        · exact hlnk.notMem_right (by simp)
        · have := hlnk.mem_right; simp [hq1h, hq1u, hq1a] at this
        · rcases hq_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hq1'2 (by simp)
      have hc1 : c ∈ p₁ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self c)).1
      have hc2 : c ∈ p₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self c)).2
      rcases ht_edges p₁ hlnk.mem_edges_left hlnk.mem_left with rfl | rfl
      · have hcb : c = b := by
          simp only [mem_insert, mem_singleton] at hc1
          rcases hc1 with rfl | rfl | rfl
          · exact absurd hc2 ha_not_p2
          · rfl
          · exact absurd hc2 hlnk.notMem_right
        exact no_cross_edge_of_two_triangles hsat.not_embeds hqne hbt hq1a hq1'a hab.symm hat.symm
          hq1b hq1t hq1'b hq1't he_qq'a (edge_231 he) hlnk.mem_edges_right
          ha_not_p2 hlnk.mem_right hq1'2 (hcb ▸ hc2) hlnk.notMem_right
      · simp only [mem_insert, mem_singleton] at hc1
        rcases hc1 with rfl | rfl | rfl
        · have hu_not : u ∉ p₂ := fun hup2 ↦
            hhu ((mem_singleton.mp (hlnk.inter_eq ▸ mem_inter.mpr ⟨by simp, hup2⟩)).symm)
          exact no_cross_edge_of_two_triangles hsat.not_embeds hqne hhu hq1a hq1'a hha hua
            hq1h hq1u hq1'h hq1'u he_qq'a he_hua hlnk.mem_edges_right ha_not_p2 hlnk.mem_right hq1'2
            hc2 hu_not
        · have hh_not : h ∉ p₂ := fun hhp2 ↦
            hhu (mem_singleton.mp (hlnk.inter_eq ▸ mem_inter.mpr ⟨by simp, hhp2⟩))
          exact no_cross_edge_of_two_triangles hsat.not_embeds hqne hhu.symm hq1a hq1'a hua hha
            hq1u hq1h hq1'u hq1'h he_qq'a (edge_213 he_hua) hlnk.mem_edges_right
            ha_not_p2 hlnk.mem_right hq1'2 hc2 hh_not
        · exact absurd hc2 hlnk.notMem_right
    rcases exists_isLink_of_notMem hsat hs's.symm hst hs't hsyt_not with
      ⟨p₁, p₂, c, hlnk, _, _⟩ | ⟨p₁, p₂, c, hlnk, hy1, hy2⟩ | ⟨p₁, p₂, c, hlnk, hs1, hs2⟩
    · exact (isBadPair_iff.mp hbad_sy).2 (isGoodPair_iff.mpr ⟨p₁, p₂, c, hlnk⟩)
    · exact hhandle_t_link s s' rfl hs's.symm p₂ p₁ c hlnk.symm hy2 hy1
    · exact hhandle_t_link s' s (pair_comm s' s) hs's p₂ p₁ c hlnk.symm hs2 hs1

/-- If `{a, b, t} ∈ G.edges` is a low edge containing a `1`-flat `2`-vertex `t` and
`max(d(a), d(b)) ≤ 3`, then `{a, b, t} ⊆ bfR8' G l` whenever `G` is `C_3^{(3)}`-saturated,
`9 ≤ l`, and `l ^ 3 ≤ |V|`. -/
theorem subset_bfR8'_of_low_edge_oneFlat_two_le_three [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {a b t : V}
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (he : ({a, b, t} : Finset V) ∈ G.edges)
    (haL : a ∈ lowVertices G l) (hbL : b ∈ lowVertices G l)
    (hdt : G.degree t = 2) (hft : IsKFlat G l 1 t)
    (hda : G.degree a ≤ 3) (hdb : G.degree b ≤ 3) :
    ({a, b, t} : Finset V) ⊆ bfR8' G l := by
  by_contra hnot
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp hft).1
  have hcard_big : 6 ≤ Fintype.card V := by
    have : 9 ^ 3 ≤ l ^ 3 := Nat.pow_le_pow_left hl 3; omega
  have htR8 : t ∉ bfR8 G l :=
    notMem_bfR8_of_low_edge_not_subset hat.symm hbt.symm (edge_312 he)
      (by omega) haL hbL fun hs ↦ hnot (triple_231 t a b ▸ hs)
  have hdeg_eq3 : ∀ x y : V, x ≠ y → x ≠ t → y ≠ t → ({x, y, t} : Finset V) ∈ G.edges →
      ¬ ({x, y, t} : Finset V) ⊆ bfR8' G l → y ∈ lowVertices G l → G.degree x ≤ 3 →
      G.degree x = 3 := by
    intro x y hxy hxt hyt he_xyt hnot_xy hyL hdx
    have hpos : 1 ≤ G.degree x := by
      rw [degree_def]; exact card_pos.mpr ⟨{x, y, t}, mem_incEdges_iff.mpr ⟨he_xyt, by simp⟩⟩
    have hne1 : G.degree x ≠ 1 := fun hd1 ↦ by
      have hcod_le := (codegree_pair_le_degree_right G t x).trans hd1.le
      have hcod_pos : 1 ≤ G.codegree {t, x} := by
        rw [codegree_def]
        exact card_pos.mpr ⟨{x, y, t}, mem_filter.mpr ⟨he_xyt, by simp [insert_subset_iff]⟩⟩
      have hge := degree_ge_add_two_of_codegree_eq_degree hsat hxt.symm (by omega) (by omega)
      omega
    have hne2 : G.degree x ≠ 2 := fun hd2 ↦ by
      have hsub := subset_bfR8'_of_low_two_two_edge hsat hl hn hxt hxy hyt.symm
        (edge_132 he_xyt) hd2 hdt hyL
      exact hnot_xy (triple_132 x t y ▸ hsub)
    omega
  have hda_eq3 : G.degree a = 3 := hdeg_eq3 a b hab hat hbt he hnot hbL hda
  have hdb_eq3 : G.degree b = 3 := hdeg_eq3 b a hab.symm hbt hat
    (edge_213 he) (fun hs ↦ hnot (triple_213 b a t ▸ hs)) haL hdb
  rcases hft.exists_unique_nonLow_of_one with
    ⟨h, hhM, _, _, _, hother_t, e_t, he_t_inc, u, huL, rfl, _⟩
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hht : h ≠ t := fun hEq ↦ disjoint_left.mp hdisj htL (hEq ▸ hhM)
  have hha : h ≠ a := fun hEq ↦ disjoint_left.mp hdisj haL (hEq ▸ hhM)
  have hhb : h ≠ b := fun hEq ↦ disjoint_left.mp hdisj hbL (hEq ▸ hhM)
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have he_tG : ({h, t, u} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he_t_inc).1
  have hut : u ≠ t := by
    intro hEq
    have hc := G.edge_card {h, t, u} he_tG
    have hsub : ({h, t, u} : Finset V) ⊆ {h, t} := fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw ⊢; rcases hw with rfl | rfl | rfl <;> tauto
    have hle := (card_le_card hsub).trans (card_le_two (a := h) (b := t))
    omega
  have he_hut : ({h, u, t} : Finset V) ∈ G.edges := edge_132 he_tG
  have hee_hut : ({a, b, t} : Finset V) ≠ {h, u, t} := fun hEq ↦ by
    have : h ∈ ({a, b, t} : Finset V) := hEq ▸ by simp
    simp [hha, hhb, hht] at this
  have hinc_t : G.incEdges t = {{a, b, t}, {h, u, t}} :=
    incEdges_of_deg_two hdt hee_hut he (by simp) he_hut (by simp)
  have hua : u ≠ a := fun hEq ↦ by
    subst hEq
    have hc2 := two_le_codegree_of_two_edges (u := u) (v := t) he he_hut hee_hut
      (by simp) (by simp) (by simp) (by simp)
    have hcle := (codegree_pair_le_degree_right G u t).trans hdt.le
    have hge := degree_ge_add_two_of_codegree_eq_degree hsat hat (by omega) (by omega)
    omega
  have hub : u ≠ b := fun hEq ↦ by
    subst hEq
    have hc2 := two_le_codegree_of_two_edges (u := u) (v := t) he he_hut hee_hut
      (by simp) (by simp) (by simp) (by simp)
    have hcle := (codegree_pair_le_degree_right G u t).trans hdt.le
    have hge := degree_ge_add_two_of_codegree_eq_degree hsat hbt (by omega) (by omega)
    omega
  have hgood_ht := isGoodPair_of_oneFlat_two_notMem_bfR8 hhM hht hdt hother_t htR8
  rcases isGoodPair_iff.mp hgood_ht with ⟨p₁, p₂, q, hl_ht⟩
  have hp₂_eq : p₂ = {a, b, t} := by
    have hm : p₂ ∈ ({{a, b, t}, {h, u, t}} : Finset (Finset V)) :=
      hinc_t ▸ mem_incEdges_iff.mpr ⟨hl_ht.mem_edges_right, hl_ht.mem_right⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · rfl
    · exact absurd (by simp : h ∈ ({h, u, t} : Finset V)) hl_ht.notMem_right
  have hu_mem := hl_ht.mem_union_of_not_embeds hsat.not_embeds he_tG
  have hu_p₁ : u ∈ p₁ := by
    rcases mem_union.mp hu_mem with h1 | h2
    · exact h1
    · rw [hp₂_eq] at h2; simp [hua, hub, hut] at h2
  have hq1 : q ∈ p₁ := (mem_inter.mp (hl_ht.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ p₂ := (mem_inter.mp (hl_ht.inter_eq ▸ mem_singleton_self q)).2
  have hq_ab : q = a ∨ q = b := by
    rw [hp₂_eq] at hq2
    simp only [mem_insert, mem_singleton] at hq2
    rcases hq2 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hq1 hl_ht.notMem_left
  rcases hq_ab with rfl | rfl
  · have hp₁_eq : p₁ = {h, u, q} :=
      edge_eq_of_mem_three hl_ht.mem_edges_left hl_ht.mem_left hu_p₁ hq1 hhu hha hua
    exact low_edge_oneFlat_two_three_three_contra hsat hhM huL haL hbL htL hab hat hbt hua hub hut
      he he_hut (hp₁_eq ▸ hl_ht.mem_edges_left) hinc_t hda_eq3 hdb_eq3
  · have hp₁_eq : p₁ = {h, u, q} :=
      edge_eq_of_mem_three hl_ht.mem_edges_left hl_ht.mem_left hu_p₁ hq1 hhu hhb hub
    have hpair_swap : ({q, a, t} : Finset V) = {a, q, t} := triple_213 q a t
    exact low_edge_oneFlat_two_three_three_contra hsat hhM huL hbL haL htL hab.symm hbt hat hub hua
      hut (hpair_swap.symm ▸ he) he_hut (hp₁_eq ▸ hl_ht.mem_edges_left) (hpair_swap ▸ hinc_t)
      hdb_eq3 hda_eq3

end LowOneFlatTwoLeThree

/-! ### 5. Lemma 6.4: `1`-Flat `2`-Vertex in an `(M, L, 2)` Edge Implies Richness -/

section OneFlatTwoImpliesRich

variable {V : Type*}

private lemma codegree_ge_three_of_hw_link [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h u t w : V}
    (hhu : h ≠ u) (hht : h ≠ t) (hhw : h ≠ w) (hut : u ≠ t) (huw : u ≠ w) (hwt : w ≠ t)
    (he_hut : ({h, u, t} : Finset V) ∈ G.edges)
    (he_huw : ({h, u, w} : Finset V) ∈ G.edges)
    (ht_edges : ∀ g ∈ G.edges, t ∈ g → 2 ≤ #(g ∩ {h, w, t}))
    (hhwt_not : ({h, w, t} : Finset V) ∉ G.edges) :
    3 ≤ G.codegree {h, u} := by
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hhw hht hwt hhwt_not ht_edges with
    ⟨q₁, q₂, v, hl, ht1, _⟩
  have hu_mem := hl.mem_union_of_not_embeds hsat.not_embeds (edge_132 he_huw)
  by_cases hu1 : u ∈ q₁
  · have hne12 : ({h, u, t} : Finset V) ≠ {h, u, w} := fun hEq ↦ by
      have : w ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
      simp [hhw.symm, huw.symm, hwt] at this
    have hne13 : ({h, u, t} : Finset V) ≠ q₁ := fun hEq ↦ ht1 (hEq ▸ by simp)
    have hne23 : ({h, u, w} : Finset V) ≠ q₁ := fun hEq ↦ hl.notMem_left (hEq ▸ by simp)
    exact three_le_codegree_of_three_edges he_hut he_huw hl.mem_edges_left hne12 hne13 hne23
      (by simp) (by simp) (by simp) (by simp) hl.mem_left hu1
  · exfalso
    have hu2 : u ∈ q₂ := (mem_union.mp hu_mem).resolve_left hu1
    have hv1 : v ∈ q₁ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self v)).1
    have hv2 : v ∈ q₂ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self v)).2
    have hvh : v ≠ h := fun hEq ↦ hl.notMem_right (hEq ▸ hv2)
    have hvu : v ≠ u := fun hEq ↦ hu1 (hEq ▸ hv1)
    have hvw : v ≠ w := fun hEq ↦ hl.notMem_left (hEq ▸ hv1)
    have hvt : v ≠ t := fun hEq ↦ ht1 (hEq ▸ hv1)
    rcases exists_third_of_mem_edges hl.mem_edges_left hl.mem_left hv1 hvh.symm with
      ⟨v₁, hv1h, hv1v, hq₁Eq⟩
    have hv1u : v₁ ≠ u := fun hEq ↦ hu1 (hq₁Eq ▸ by simp [hEq])
    have hv1w : v₁ ≠ w := fun hEq ↦ hl.notMem_left (hq₁Eq ▸ by simp [hEq])
    have hv1t : v₁ ≠ t := fun hEq ↦ ht1 (hq₁Eq ▸ by simp [hEq])
    have hq₂Eq : q₂ = {u, v, w} :=
      edge_eq_of_mem_three hl.mem_edges_right hu2 hv2 hl.mem_right hvu.symm huw hvw
    refine hsat.not_embeds (embed_six (x := u) (y := v) (z := h) (a := w) (b := v₁) (c := t) ?_
      (hq₂Eq ▸ hl.mem_edges_right) (edge_213 (hq₁Eq ▸ hl.mem_edges_left)) he_hut)
    simp [List.pairwise_cons, hvu.symm, hhu.symm, huw, hv1u.symm, hut, hvh, hvw, hv1v.symm, hvt,
      hhw, hv1h.symm, hht, hv1w.symm, hwt, hv1t]

/-- If `{h, u, t} ∈ G.edges` has `h ∈ nonLowVertices G l`, `u ∈ lowVertices G l`, `u ≠ t`, and a
`1`-flat `2`-vertex `t ∉ bfR8' G l`, then `3 ≤ G.codegree {h, u}`. -/
theorem codegree_ge_three_of_ml2_oneFlat [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {h u t : V}
    (hh : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hut : u ≠ t)
    (he : ({h, u, t} : Finset V) ∈ G.edges)
    (hdt : G.degree t = 2) (hft : IsKFlat G l 1 t) (htR8 : t ∉ bfR8' G l) :
    3 ≤ G.codegree {h, u} := by
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp hft).1
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh)
  have hht : h ≠ t := fun hEq ↦ disjoint_left.mp hdisj htL (hEq ▸ hh)
  rcases hft.exists_unique_nonLow_of_one with
    ⟨h₀, hh₀M, _, huniq_h, hcod_ht, hother_t, _, _, _, _, _, _⟩
  have hh_eq : h = h₀ := huniq_h h hh
    (mem_openNhbd_singleton_iff.mpr ⟨hht, {h, u, t}, he, by simp, by simp⟩)
  subst hh_eq
  have htR8_base : t ∉ bfR8 G l := fun hm ↦ htR8 (bfR8_subset_bfR8' G l hm)
  have hgood_ht := isGoodPair_of_oneFlat_two_notMem_bfR8 hh₀M hht hdt hother_t htR8_base
  have hdiff_t : #(G.incEdges t \ {{h, u, t}}) = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_incEdges_iff.mpr ⟨he, by simp⟩)),
      ← degree_def, hdt, card_singleton]
  rcases card_eq_one.mp hdiff_t with ⟨e₂, he₂Eq⟩
  have he₂_mem : e₂ ∈ G.incEdges t \ {{h, u, t}} := he₂Eq ▸ mem_singleton_self e₂
  rcases mem_sdiff.mp he₂_mem with ⟨he₂_inc, he₂_ne_s⟩
  have he₂_ne : ({h, u, t} : Finset V) ≠ e₂ := fun hEq ↦ he₂_ne_s (by simp [hEq])
  have he₂G : e₂ ∈ G.edges := (mem_incEdges_iff.mp he₂_inc).1
  have hte₂ : t ∈ e₂ := (mem_incEdges_iff.mp he₂_inc).2
  have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = e₂ :=
    fun g hg htg ↦ edges_of_deg_two hdt he₂_ne he (by simp) he₂G hte₂ hg htg
  have hhe₂ : h ∉ e₂ := fun hhm ↦ by
    have h2 := two_le_codegree_of_two_edges (u := h) (v := t) he he₂G he₂_ne
      (by simp) (by simp) hhm hte₂
    omega
  by_cases hue₂ : u ∈ e₂
  · rcases exists_third_of_mem_edges he₂G hue₂ hte₂ hut with ⟨v, hvu, hvt, rfl⟩
    have hcod_hu_ge2 : 2 ≤ G.codegree {h, u} := by
      have hpos : 1 ≤ G.codegree {h, u} := by
        rw [codegree_def]
        exact card_pos.mpr ⟨{h, u, t}, mem_filter.mpr ⟨he, by simp [insert_subset_iff]⟩⟩
      by_contra hlt2
      have htR2' : t ∉ bfR2' G l := fun hm ↦ htR8_base (bfR2'_subset_bfR8 G l hm)
      have htR3 : t ∈ garbageR3 G l := mem_garbageR3_iff.mpr ⟨by omega, htR2', hft, h, hh₀M, u,
        huL, hut.symm, edge_132 he, by omega⟩
      exact htR8_base
        (bfR3'_subset_bfR8 G l (bfR3_subset_bfR3' G l (garbageR3_subset_bfR3 G l htR3)))
    rw [codegree_def] at hcod_hu_ge2
    rcases one_lt_card.mp (by omega : 1 < #(G.edges.filter ({h, u} ⊆ ·))) with
      ⟨g₁, hg₁, g₂, hg₂, hgne⟩
    have hpick : ∃ g ∈ G.edges.filter ({h, u} ⊆ ·), g ≠ {h, u, t} := by
      by_cases h1 : g₁ = {h, u, t}
      · exact ⟨g₂, hg₂, fun h2 ↦ hgne (h1.trans h2.symm)⟩
      · exact ⟨g₁, hg₁, h1⟩
    rcases hpick with ⟨g, hgm, hg_ne⟩
    rcases mem_filter.mp hgm with ⟨hgG, hsub⟩
    rcases exists_third_of_mem_edges hgG (hsub (by simp)) (hsub (by simp)) hhu with
      ⟨z, hzh, hzu, rfl⟩
    have hzt : z ≠ t := fun hEq ↦ hg_ne (by simp [hEq])
    by_cases hzv : z = v
    · subst z
      have hhvt_not : ({h, v, t} : Finset V) ∉ G.edges := fun hm ↦ by
        rcases ht_edges _ hm (by simp) with hEq | hEq
        · have : v ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
          simp [hzh, hzu, hzt] at this
        · exact hhe₂ (hEq ▸ by simp)
      exact codegree_ge_three_of_hw_link hsat hhu hht hzh.symm hut hzu.symm hzt he hgG
        (fun f hf htf ↦ by
          rcases ht_edges f hf htf with rfl | rfl
          · exact one_lt_card.mpr ⟨h, mem_inter.mpr ⟨by simp, by simp⟩,
              t, mem_inter.mpr ⟨by simp, by simp⟩, hht⟩
          · exact one_lt_card.mpr ⟨v, mem_inter.mpr ⟨by simp, by simp⟩,
              t, mem_inter.mpr ⟨by simp, by simp⟩, hzt⟩) hhvt_not
    · have huzt_not : ({u, z, t} : Finset V) ∉ G.edges := fun hm ↦ by
        rcases ht_edges _ hm (by simp) with hEq | hEq
        · have : z ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
          simp [hzh, hzu, hzt] at this
        · have : z ∈ ({u, t, v} : Finset V) := hEq ▸ by simp
          simp [hzu, hzt, hzv] at this
      rw [codegree_comm]
      exact codegree_ge_three_of_hw_link hsat hhu.symm hut hzu.symm hht hzh.symm hzt
        (edge_213 he) (edge_213 hgG)
        (fun f hf htf ↦ by
          rcases ht_edges f hf htf with rfl | rfl <;>
            exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨by simp, by simp⟩,
              t, mem_inter.mpr ⟨by simp, by simp⟩, hut⟩) huzt_not
  · rcases isGoodPair_iff.mp hgood_ht with ⟨p₁, p₂, w, hl_ht⟩
    have hp₂_eq : p₂ = e₂ := by
      rcases ht_edges p₂ hl_ht.mem_edges_right hl_ht.mem_right with hEq | rfl
      · exact absurd (hEq ▸ by simp : h ∈ p₂) hl_ht.notMem_right
      · rfl
    have hu_mem := hl_ht.mem_union_of_not_embeds hsat.not_embeds (edge_132 he)
    have hu_p₁ : u ∈ p₁ := (mem_union.mp hu_mem).resolve_right fun h2 ↦ hue₂ (hp₂_eq ▸ h2)
    have hw1 : w ∈ p₁ := (mem_inter.mp (hl_ht.inter_eq ▸ mem_singleton_self w)).1
    have hw2 : w ∈ e₂ := hp₂_eq ▸ (mem_inter.mp (hl_ht.inter_eq ▸ mem_singleton_self w)).2
    have hwh : w ≠ h := fun hEq ↦ hhe₂ (hEq ▸ hw2)
    have hwu : w ≠ u := fun hEq ↦ hue₂ (hEq ▸ hw2)
    have hwt : w ≠ t := fun hEq ↦ hl_ht.notMem_left (hEq ▸ hw1)
    have hp₁_eq : p₁ = {h, u, w} :=
      edge_eq_of_mem_three hl_ht.mem_edges_left hl_ht.mem_left hu_p₁ hw1 hhu hwh.symm hwu.symm
    have hhwt_not : ({h, w, t} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases ht_edges _ hm (by simp) with hEq | hEq
      · have : w ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
        simp [hwh, hwu, hwt] at this
      · exact hhe₂ (hEq ▸ by simp)
    exact codegree_ge_three_of_hw_link hsat hhu hht hwh.symm hut hwu.symm hwt he
      (hp₁_eq ▸ hl_ht.mem_edges_left)
      (fun g hg htg ↦ by
        rcases ht_edges g hg htg with rfl | rfl
        · exact one_lt_card.mpr ⟨h, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, hht⟩
        · exact one_lt_card.mpr ⟨w, mem_inter.mpr ⟨hw2, by simp⟩,
            t, mem_inter.mpr ⟨hte₂, by simp⟩, hwt⟩) hhwt_not

/-- If `{h, u, t} ∈ G.edges` has `h ∈ highVertices G l`, `u ∈ lowVertices G l`, `u ≠ t`, and a
`1`-flat `2`-vertex `t ∉ bfR8' G l`, then `3 ≤ G.codegree {h, u}` whenever `1 ≤ l` and
`l ^ 3 ≤ |V|`. -/
theorem codegree_ge_three_of_hl2_oneFlat [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h u t : V}
    (hh : h ∈ highVertices G l) (huL : u ∈ lowVertices G l) (hut : u ≠ t)
    (he : ({h, u, t} : Finset V) ∈ G.edges)
    (hdt : G.degree t = 2) (hft : IsKFlat G l 1 t) (htR8 : t ∉ bfR8' G l) :
    3 ≤ G.codegree {h, u} :=
  codegree_ge_three_of_ml2_oneFlat hsat
    (highVertices_subset_nonLowVertices G hl hn hh) huL hut he hdt hft htR8

end OneFlatTwoImpliesRich

end Papers.arxiv_2202_07149

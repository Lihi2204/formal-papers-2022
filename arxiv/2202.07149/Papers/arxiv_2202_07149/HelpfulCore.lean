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

public import Papers.arxiv_2202_07149.EarlyGarbageBounds
public import Papers.arxiv_2202_07149.FarNeighbors

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Helpful Vertices Core: Supported, High-Degree, Codegree-2, and Double-Neighbor Bounds

Formalizes Lemma 6.4 (strengthened `𝐑₄'` form), Lemma 6.5, Lemma 6.7, and Lemma 6.8 of Section 6
(`arXiv:2202.07149`), providing the core structural bounds consumed by `HelpfulVertices`.

## Main declarations

- `Papers.arxiv_2202_07149.codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4'`
- `Papers.arxiv_2202_07149.isHelpful_of_isSupported_or_six_le`
- `Papers.arxiv_2202_07149.subset_bfR5'_of_ml2_codegree_two`,
  `subset_bfR9'_of_ml2_codegree_two`
- `Papers.arxiv_2202_07149.not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4'`,
  `not_degree_four_double_neighbor_oneFlat_two`

## Source correspondence

References to `saturation_for_3uniform_loose_3cycle.tex`
(`arXiv:2202.07149`):
-  (lines 946–965):
  `codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4'`.
-  (lines 967–1016):
  `isHelpful_of_isSupported_or_six_le`.
-  (lines 1162–1216):
  `subset_bfR5'_of_ml2_codegree_two`, `subset_bfR9'_of_ml2_codegree_two`.
-  (lines 1218–1233):
  `not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4'`,
  `not_degree_four_double_neighbor_oneFlat_two`.

## Formalization Notes

-  (line 1002): `d(h'v) ≥ 3` and `{h', v}`
  are intended where `d(uw') ≥ 3` and `{h', u}` are written.
-  Case 3 (lines 1208, 1214): a `u, t`-link avoiding `w` uses `e₇ = {t, z, z'}` with
  `e₁ = {h, u, t}`, and when `w' ≠ h` the `t, w`-link branch uses `g₂, e₈, e₂`.
-  (line 1232): `{u, z, t}` is intended for `{u, a, t}`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Combinatorial, Garbage-Exclusion, and Discharging Helpers -/

section InternalHelpers

section PureHypergraph

variable {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}

private lemma triple_132 (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by ext x; simp; tauto
private lemma triple_213 (a b c : V) : ({a, b, c} : Finset V) = {b, a, c} := by ext x; simp; tauto
private lemma triple_231 (a b c : V) : ({a, b, c} : Finset V) = {b, c, a} := by ext x; simp; tauto
private lemma triple_312 (a b c : V) : ({a, b, c} : Finset V) = {c, a, b} := by ext x; simp; tauto

private lemma edge_132 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({a, c, b} : Finset V) ∈ G.edges := triple_132 a b c ▸ he

private lemma edge_213 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({b, a, c} : Finset V) ∈ G.edges := triple_213 a b c ▸ he

private lemma edge_231 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({b, c, a} : Finset V) ∈ G.edges := triple_231 a b c ▸ he

private lemma edge_312 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({c, a, b} : Finset V) ∈ G.edges := triple_312 a b c ▸ he

private lemma edge_eq_of_mem_three {e : Finset V} {a b c : V} (he : e ∈ G.edges)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    e = {a, b, c} := by
  rcases exists_third_of_mem_edges he ha hb hab with ⟨w, _, _, rfl⟩
  have hcm : c = w := by simpa [hac.symm, hbc.symm] using hc
  rw [hcm]

private lemma two_inter_of_two_mem {g s : Finset V} {a b : V}
    (ha1 : a ∈ g) (ha2 : a ∈ s) (hb1 : b ∈ g) (hb2 : b ∈ s) (hab : a ≠ b) : 2 ≤ #(g ∩ s) :=
  one_lt_card.mpr ⟨a, mem_inter.mpr ⟨ha1, ha2⟩, b, mem_inter.mpr ⟨hb1, hb2⟩, hab⟩

private lemma codegree_pos_of_edge (a b : V) {e : Finset V}
    (he : e ∈ G.edges) (ha : a ∈ e) (hb : b ∈ e) : 1 ≤ G.codegree {a, b} := by
  rw [codegree_def]
  exact card_pos.mpr
    ⟨e, mem_filter.mpr ⟨he, insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩⟩⟩

private lemma exists_other_edge_on_pair {a b : V} (e₀ : Finset V) (hcod : 2 ≤ G.codegree {a, b}) :
    ∃ g ∈ G.edges, g ≠ e₀ ∧ a ∈ g ∧ b ∈ g := by
  rw [codegree_def] at hcod
  rcases one_lt_card.mp (by omega : 1 < #(G.edges.filter ({a, b} ⊆ ·))) with
    ⟨g₁, hg₁, g₂, hg₂, hgne⟩
  have hpick : ∃ g ∈ G.edges.filter ({a, b} ⊆ ·), g ≠ e₀ := by
    by_cases h1 : g₁ = e₀
    · exact ⟨g₂, hg₂, fun h2 ↦ hgne (h1.trans h2.symm)⟩
    · exact ⟨g₁, hg₁, h1⟩
  rcases hpick with ⟨g, hgf, hgne'⟩
  rcases mem_filter.mp hgf with ⟨hgG, hsub⟩
  exact ⟨g, hgG, hgne', hsub (by simp), hsub (by simp)⟩

private lemma exists_second_partner_of_codegree_two {h u t : V} (hhu : h ≠ u)
    (he : ({h, u, t} : Finset V) ∈ G.edges) (hcod : G.codegree {h, u} = 2) :
    ∃ w : V, w ≠ h ∧ w ≠ u ∧ w ≠ t ∧ ({h, u, w} : Finset V) ∈ G.edges ∧
      ∀ g ∈ G.edges, h ∈ g → u ∈ g → g = {h, u, t} ∨ g = {h, u, w} := by
  have he_filt : ({h, u, t} : Finset V) ∈ G.edges.filter ({h, u} ⊆ ·) :=
    mem_filter.mpr ⟨he, by simp [insert_subset_iff]⟩
  have hdiff : #((G.edges.filter ({h, u} ⊆ ·)) \ {{h, u, t}}) = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr he_filt), ← codegree_def, hcod,
      card_singleton]
  rcases card_eq_one.mp hdiff with ⟨e₂, he₂Eq⟩
  rcases mem_sdiff.mp (he₂Eq ▸ mem_singleton_self e₂) with ⟨he₂_filt, he₂_ne_s⟩
  rcases mem_filter.mp he₂_filt with ⟨he₂G, hsub₂⟩
  rcases exists_third_of_mem_edges he₂G (hsub₂ (by simp)) (hsub₂ (by simp)) hhu with
    ⟨w, hwh, hwu, rfl⟩
  refine ⟨w, hwh, hwu, fun hEq ↦ he₂_ne_s (by simp [hEq]), he₂G, fun g hgG hhg hug ↦ ?_⟩
  by_cases hEq : g = {h, u, t}
  · exact Or.inl hEq
  · have hgm : g ∈ (G.edges.filter ({h, u} ⊆ ·)) \ {{h, u, t}} := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hgG, insert_subset_iff.mpr ⟨hhg, singleton_subset_iff.mpr hug⟩⟩,
        by simp [hEq]⟩
    exact Or.inr (mem_singleton.mp (he₂Eq ▸ hgm))

private lemma edges_of_deg_two {v : V} {e₁ e₂ : Finset V} (hd : G.degree v = 2) (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ := by
  have hinc : G.incEdges v = {e₁, e₂} := by
    refine incEdges_eq_of_subset_card (fun p hp ↦ ?_) (by rw [card_pair h12, hd])
    rcases mem_insert.mp hp with rfl | hp'
    · exact mem_incEdges_iff.mpr ⟨he₁, hv₁⟩
    · exact (mem_singleton.mp hp') ▸ mem_incEdges_iff.mpr ⟨he₂, hv₂⟩
  simpa using (hinc ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩ : g ∈ ({e₁, e₂} : Finset (Finset V)))

private lemma incEdges_of_deg_four {v : V} {e₁ e₂ e₃ e₄ : Finset V} (hd : G.degree v = 4)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    (he₃ : e₃ ∈ G.edges) (hv₃ : v ∈ e₃) (he₄ : e₄ ∈ G.edges) (hv₄ : v ∈ e₄) :
    G.incEdges v = {e₁, e₂, e₃, e₄} := by
  refine incEdges_eq_of_subset_card ?_ ?_
  · intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_incEdges_iff.mpr ⟨he₁, hv₁⟩
    · exact mem_incEdges_iff.mpr ⟨he₂, hv₂⟩
    · exact mem_incEdges_iff.mpr ⟨he₃, hv₃⟩
    · exact mem_incEdges_iff.mpr ⟨he₄, hv₄⟩
  · rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]), card_pair h34, hd]

private lemma embed_six {x y z a b c : V} (hp : List.Pairwise (· ≠ ·) [x, y, z, a, b, c])
    (h1 : ({x, y, a} : Finset V) ∈ G.edges) (h2 : ({y, z, b} : Finset V) ∈ G.edges)
    (h3 : ({z, x, c} : Finset V) ∈ G.edges) : (looseCycle 3 3).Embeds G :=
  looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨x, y, z, a, b, c, hp, h1, h2, h3⟩

private lemma eq_of_codegree_eq_one {a b : V} {e₁ e₂ : Finset V} (hcod : G.codegree {a, b} = 1)
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (ha₂ : a ∈ e₂) (hb₂ : b ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  have := two_le_codegree_of_two_edges he₁ he₂ hne ha₁ hb₁ ha₂ hb₂; omega

private lemma three_le_codegree_of_three_edges {u v : V} {e₁ e₂ e₃ : Finset V}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (he₃ : e₃ ∈ G.edges)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂)
    (hu₃ : u ∈ e₃) (hv₃ : v ∈ e₃) : 3 ≤ G.codegree {u, v} := by
  rw [codegree_def]
  have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ G.edges.filter ({u, v} ⊆ ·) := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨he₁, insert_subset_iff.mpr ⟨hu₁, singleton_subset_iff.mpr hv₁⟩⟩
    · exact mem_filter.mpr ⟨he₂, insert_subset_iff.mpr ⟨hu₂, singleton_subset_iff.mpr hv₂⟩⟩
    · exact mem_filter.mpr ⟨he₃, insert_subset_iff.mpr ⟨hu₃, singleton_subset_iff.mpr hv₃⟩⟩
  have hle := card_le_card hsub
  rwa [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at hle

end PureHypergraph

section FiniteHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}

private lemma bfR4'_subset_bfR8' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4' G l ⊆ bfR8' G l :=
  (bfR4'_subset_bfR5' G l).trans <| (bfR5'_subset_bfR6' G l).trans <|
    (bfR6'_subset_bfR7' G l).trans (bfR7'_subset_bfR8' G l)

private lemma bfR5'_subset_bfR9' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR5' G l ⊆ bfR9' G l :=
  (bfR5'_subset_bfR6' G l).trans <| (bfR6'_subset_bfR7' G l).trans <|
    (bfR7'_subset_bfR8' G l).trans (bfR8'_subset_bfR9' G l)

private lemma bfR4'_subset_bfR9' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4' G l ⊆ bfR9' G l :=
  (bfR4'_subset_bfR5' G l).trans (bfR5'_subset_bfR9' G l)

private lemma bfR2_subset_bfR4 (G : UniformHypergraph 3 V) (l : ℕ) : bfR2 G l ⊆ bfR4 G l :=
  (bfR2_subset_bfR2' G l).trans <| (bfR2'_subset_bfR3 G l).trans <|
    (bfR3_subset_bfR3' G l).trans (bfR3'_subset_bfR4 G l)

private lemma bfR3_subset_bfR4 (G : UniformHypergraph 3 V) (l : ℕ) : bfR3 G l ⊆ bfR4 G l :=
  (bfR3_subset_bfR3' G l).trans (bfR3'_subset_bfR4 G l)

private lemma notMem_bfR4_of_adj {u w : V} (huL : u ∈ lowVertices G l) (huR4 : u ∉ bfR4' G l)
    (hw8 : G.degree w ≤ 8) (hadj : w ∈ openNhbd G {u}) : w ∉ bfR4 G l :=
  notMem_of_adj_notMem_expandGarbage huL (bfR4'_def G l ▸ huR4) hw8 hadj

private lemma isGoodPair_of_notMem_bfR4 {h z : V} (hhM : h ∈ nonLowVertices G l) (hhz : h ≠ z)
    (hdz : G.degree z ≤ 8) (hother : openNhbd G {z} \ {h} ⊆ lowVertices G l)
    (hzR4 : z ∉ bfR4 G l) : IsGoodPair G h z := by
  by_contra hng
  have hbad : IsBadPair G z h := isBadPair_iff.mpr ⟨hhz.symm, fun hg ↦ hng hg.symm⟩
  have hzR1' : z ∉ bfR1' G l := fun hm ↦ hzR4 (bfR2_subset_bfR4 G l (bfR1'_subset_bfR2 G l hm))
  exact hzR4 (bfR2_subset_bfR4 G l (garbageR2_subset_bfR2 G l
    (mem_garbageR2_iff.mpr ⟨hdz, hzR1', h, hhM, hbad, hother⟩)))

private lemma codegree_lt_degree_of_notMem_bfR4 {h x : V}
    (hhM : h ∈ nonLowVertices G l) (hdx : G.degree x ≤ 8) (hxR4 : x ∉ bfR4 G l) :
    G.codegree {h, x} < G.degree x := by
  have hle := codegree_pair_le_degree_right G h x
  by_contra hge
  have hxR3' : x ∉ bfR3' G l := fun hm ↦ hxR4 (bfR3'_subset_bfR4 G l hm)
  exact hxR4 (garbageR4_subset_bfR4 G l (mem_garbageR4_iff.mpr ⟨hdx, hxR3', h, hhM, by omega⟩))

private lemma not_isKFlat_one_of_codegree_one_notMem_bfR4' {h u x : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (huR4 : u ∉ bfR4' G l)
    (hux : u ≠ x) (he : ({h, u, x} : Finset V) ∈ G.edges)
    (hcod : G.codegree {h, u} = 1) (hdx : G.degree x ≤ 8) : ¬ IsKFlat G l 1 x := fun hfx ↦ by
  have hxR4 := notMem_bfR4_of_adj huL huR4 hdx
    (mem_openNhbd_singleton_iff.mpr ⟨hux.symm, {h, u, x}, he, by simp, by simp⟩)
  have hxR2' : x ∉ bfR2' G l := fun hm ↦ hxR4 (bfR3_subset_bfR4 G l (bfR2'_subset_bfR3 G l hm))
  exact hxR4 (bfR3_subset_bfR4 G l (garbageR3_subset_bfR3 G l (mem_garbageR3_iff.mpr
    ⟨hdx, hxR2', hfx, h, hhM, u, huL, hux.symm, edge_132 he, hcod⟩)))

private lemma no_oneFlat_two_of_second_uz_edge {h u z : V} {e₂ : Finset V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hzL : z ∈ lowVertices G l)
    (huz : u ≠ z) (he₁ : ({h, u, z} : Finset V) ∈ G.edges)
    (hdz : G.degree z = 2) (hnfz : ¬ IsKFlat G l 1 z)
    (he₂G : e₂ ∈ G.edges) (hne : ({h, u, z} : Finset V) ≠ e₂)
    (hue₂ : u ∈ e₂) (hze₂ : z ∈ e₂) :
    ¬ ∃ t ∈ e₂, t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  rintro ⟨t, hte₂, htu, _, hft⟩
  have htz : t ≠ z := fun hEq ↦ hnfz (hEq ▸ hft)
  have he₂_eq : e₂ = {u, z, t} := edge_eq_of_mem_three he₂G hue₂ hze₂ hte₂ huz htu.symm htz.symm
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hinc_z : G.incEdges z = {{h, u, z}, e₂} := by
    refine incEdges_eq_of_subset_card (fun g hg ↦ ?_) (by rw [card_pair hne, hdz])
    rcases mem_insert.mp hg with rfl | hg'
    · exact mem_incEdges_iff.mpr ⟨he₁, by simp⟩
    · exact (mem_singleton.mp hg') ▸ mem_incEdges_iff.mpr ⟨he₂G, hze₂⟩
  have h1 : ({h, u, z} : Finset V) ∩ nonLowVertices G l = {h} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, hxM⟩ ↦ hx.elim id fun hx' ↦ hx'.elim
      (fun h1 ↦ absurd (h1 ▸ hxM) (disjoint_left.mp hdisj huL))
      (fun h2 ↦ absurd (h2 ▸ hxM) (disjoint_left.mp hdisj hzL)),
      fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hhM⟩⟩
  have h0 : e₂ ∩ nonLowVertices G l = ∅ := by
    rw [he₂_eq]; refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    rcases mem_inter.mp hx with ⟨hxe, hxM⟩
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl | rfl
    · exact disjoint_left.mp hdisj huL hxM
    · exact disjoint_left.mp hdisj hzL hxM
    · exact disjoint_left.mp hdisj (isKFlat_iff.mp hft).1 hxM
  refine hnfz (isKFlat_iff.mpr ⟨hzL, ?_⟩)
  rw [mWeight_def, hinc_z, sum_pair hne, h1, h0, card_singleton, card_empty]

private lemma partner_mem_low_of_isUnsupported {h u w : V}
    (hhM : h ∈ nonLowVertices G l) (huns : IsUnsupported G l u) (hhw : h ≠ w)
    (he : ({h, u, w} : Finset V) ∈ G.edges) : w ∈ lowVertices G l := by
  by_contra hwNotL
  have hwM : w ∈ nonLowVertices G l := by
    rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ w, hwNotL⟩
  have hle := huns.card_inter_nonLowVertices_le_one he (by simp)
  have h2 : 2 ≤ #(({h, u, w} : Finset V) ∩ nonLowVertices G l) :=
    two_inter_of_two_mem (by simp) hhM (by simp) hwM hhw
  omega

private lemma ne_ml_edge_of_ne_nonLow {h' h v u' w : V}
    (hh'M : h' ∈ nonLowVertices G l) (hh'h : h' ≠ h)
    (hvL : v ∈ lowVertices G l) (hwL : w ∈ lowVertices G l) :
    ({h', v, u'} : Finset V) ≠ {h, v, w} := fun hEq ↦ by
  have hm : h' ∈ ({h, v, w} : Finset V) := hEq ▸ by simp
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hh'v : h' ≠ v := fun h1 ↦ disjoint_left.mp hdisj hvL (h1 ▸ hh'M)
  have hh'w : h' ≠ w := fun h1 ↦ disjoint_left.mp hdisj hwL (h1 ▸ hh'M)
  simp [hh'h, hh'v, hh'w] at hm

private lemma exists_two_other_partners_of_three_le_codegree {h u v₁ : V}
    (hhM : h ∈ nonLowVertices G l) (huns : IsUnsupported G l u)
    (he₁ : ({h, u, v₁} : Finset V) ∈ G.edges) (hcod : 3 ≤ G.codegree {h, u}) :
    ∃ v₂ v₃ : V, v₂ ∈ lowVertices G l ∧ v₃ ∈ lowVertices G l ∧
      u ≠ v₂ ∧ u ≠ v₃ ∧ v₂ ≠ v₁ ∧ v₃ ≠ v₁ ∧ v₂ ≠ v₃ ∧
      ({h, u, v₂} : Finset V) ≠ {h, u, v₁} ∧ ({h, u, v₃} : Finset V) ≠ {h, u, v₁} ∧
      ({h, u, v₂} : Finset V) ≠ {h, u, v₃} ∧
      ({h, u, v₂} : Finset V) ∈ G.edges ∧ ({h, u, v₃} : Finset V) ∈ G.edges := by
  have hhu : h ≠ u := fun hEq ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) (isUnsupported_iff.mp huns).1
      (hEq ▸ hhM)
  have he₁_filt : ({h, u, v₁} : Finset V) ∈ G.edges.filter ({h, u} ⊆ ·) :=
    mem_filter.mpr ⟨he₁, by simp [insert_subset_iff]⟩
  have herase_ge : 2 ≤ #((G.edges.filter ({h, u} ⊆ ·)).erase {h, u, v₁}) := by
    rw [card_erase_of_mem he₁_filt, ← codegree_def]; omega
  rcases one_lt_card.mp (by omega : 1 < #((G.edges.filter ({h, u} ⊆ ·)).erase {h, u, v₁})) with
    ⟨e₂, he₂m, e₃, he₃m, he₂₃⟩
  rcases mem_erase.mp he₂m with ⟨he₂_ne₁, he₂f⟩
  rcases mem_erase.mp he₃m with ⟨he₃_ne₁, he₃f⟩
  rcases mem_filter.mp he₂f with ⟨he₂G, hsub₂⟩
  rcases mem_filter.mp he₃f with ⟨he₃G, hsub₃⟩
  rcases exists_third_of_mem_edges he₂G (hsub₂ (by simp)) (hsub₂ (by simp)) hhu with
    ⟨v₂, hv₂h, hv₂u, rfl⟩
  rcases exists_third_of_mem_edges he₃G (hsub₃ (by simp)) (hsub₃ (by simp)) hhu with
    ⟨v₃, hv₃h, hv₃u, rfl⟩
  exact ⟨v₂, v₃, partner_mem_low_of_isUnsupported hhM huns hv₂h.symm he₂G,
    partner_mem_low_of_isUnsupported hhM huns hv₃h.symm he₃G,
    hv₂u.symm, hv₃u.symm, fun hEq ↦ he₂_ne₁ (by simp [hEq]), fun hEq ↦ he₃_ne₁ (by simp [hEq]),
    fun hEq ↦ he₂₃ (by simp [hEq]), he₂_ne₁, he₃_ne₁, he₂₃, he₂G, he₃G⟩

private lemma exists_other_nonLow_edge_of_isBadPair {h u : V}
    (hhM : h ∈ nonLowVertices G l) (huns : IsUnsupported G l u) (hdu : G.degree u ≤ 8)
    (huR4 : u ∉ bfR4' G l) (hbad : IsBadPair G h u) :
    ∃ h' ∈ nonLowVertices G l, h' ≠ h ∧ ∃ z ∈ lowVertices G l,
      u ≠ z ∧ ({h', u, z} : Finset V) ∈ G.edges := by
  have huR4_base : u ∉ bfR4 G l := fun hm ↦ huR4 (bfR4_subset_bfR4' G l hm)
  have hnot_sub : ¬ openNhbd G {u} \ {h} ⊆ lowVertices G l := fun hsub ↦
    (isBadPair_iff.mp hbad).2 (isGoodPair_of_notMem_bfR4 hhM hbad.ne hdu hsub huR4_base)
  have hex : ∃ h' ∈ openNhbd G {u} \ {h}, h' ∉ lowVertices G l := by
    by_contra hall; push Not at hall; exact hnot_sub hall
  rcases hex with ⟨h', hh'sd, hh'NotL⟩
  rcases mem_sdiff.mp hh'sd with ⟨hh'Nu, hh'ne_s⟩
  have hh'M : h' ∈ nonLowVertices G l := by
    rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ h', hh'NotL⟩
  rcases mem_openNhbd_singleton_iff.mp hh'Nu with ⟨hh'u, e, heG, hh'e, hue⟩
  rcases exists_third_of_mem_edges heG hh'e hue hh'u with ⟨z, hzh', hzu, rfl⟩
  exact ⟨h', hh'M, by simpa using hh'ne_s, z,
    partner_mem_low_of_isUnsupported hh'M huns hzh'.symm heG, hzu.symm, heG⟩

private lemma hubSet_subset_highVertices (G : UniformHypergraph 3 V) (l : ℕ) :
    hubSet G l ⊆ highVertices G l := by
  classical
  rw [hubSet_def]; split_ifs with h
  · exact (isGoodHubSet_iff.mp (Classical.choose_spec h)).2.2.1
  · exact empty_subset _

private lemma exists_nonLow_edge_of_notMem_bfR8' (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {v : V} (huns : IsUnsupported G l v) (hdv : G.degree v ≤ 8) (hvR8 : v ∉ bfR8' G l) :
    ∃ h ∈ nonLowVertices G l, ∃ w ∈ lowVertices G l, v ≠ w ∧ ({h, v, w} : Finset V) ∈ G.edges := by
  have hHM := highVertices_subset_nonLowVertices G (by omega) hn
  have hvNotH : v ∉ highVertices G l := fun hvH ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l)
      (isUnsupported_iff.mp huns).1 (hHM hvH)
  have hvR1 : v ∉ garbageR1 G l := fun hm ↦ hvR8 (bfR4'_subset_bfR8' G l (bfR3'_subset_bfR4' G l
    (bfR2'_subset_bfR3' G l (bfR1'_subset_bfR2' G l
      (bfR1_subset_bfR1' G hl (garbageR1_subset_bfR1 G l hm))))))
  have hexH : ∃ h ∈ highVertices G l, v ∈ openNhbd G {h} := by
    by_cases hvS : v ∈ singleHighComplement G l
    · have hvN : v ∈ openNhbd G (hubSet G l) := by
        by_contra hnot; exact hvR1 (mem_garbageR1_iff.mpr ⟨hdv, hvS, hnot⟩)
      rcases mem_openNhbd_iff.mp hvN with ⟨hvNotHub, e, he, hve, h, hh⟩
      rcases mem_inter.mp hh with ⟨hhe, hhHub⟩
      exact ⟨h, hubSet_subset_highVertices G l hhHub, mem_openNhbd_singleton_iff.mpr
        ⟨fun hEq ↦ hvNotHub (hEq ▸ hhHub), e, he, hve, hhe⟩⟩
    · rw [mem_singleHighComplement_iff, not_and_or] at hvS
      rcases hvS with hc | hgt
      · exact absurd hvNotH hc
      · rcases card_pos.mp (by omega : 0 < #(openNhbd G {v} ∩ highVertices G l)) with ⟨h, hh⟩
        exact ⟨h, (mem_inter.mp hh).2, mem_openNhbd_singleton_comm.mp (mem_inter.mp hh).1⟩
  rcases hexH with ⟨h, hhH, hvNh⟩
  have hhM : h ∈ nonLowVertices G l := hHM hhH
  rcases mem_openNhbd_singleton_iff.mp hvNh with ⟨hvh, e, heG, hve, hhe⟩
  rcases exists_third_of_mem_edges heG hhe hve hvh.symm with ⟨w, hwh, hwv, rfl⟩
  exact ⟨h, hhM, w, partner_mem_low_of_isUnsupported hhM huns hwh.symm heG, hwv.symm, heG⟩

private lemma oneFlatTwoCount_le_degree_sub {v : V} {S : Finset (Finset V)}
    (hS : S ⊆ G.incEdges v)
    (hno : ∀ e ∈ S, ¬ ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) :
    oneFlatTwoCount G l v ≤ G.degree v - #S := by
  classical
  rw [oneFlatTwoCount_def]
  have hsub : ((G.incEdges v).filter fun e ↦
      ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) ⊆ G.incEdges v \ S := fun e he ↦
    mem_sdiff.mpr ⟨(mem_filter.mp he).1, fun heS ↦ hno e heS (mem_filter.mp he).2⟩
  have hle := card_le_card hsub
  rwa [card_sdiff_of_subset hS, ← degree_def] at hle

private lemma oneFlatTwoCount_le_degree_sub_two {v : V} {e₁ e₂ : Finset V} (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.incEdges v) (he₂ : e₂ ∈ G.incEdges v)
    (hno₁ : ¬ ∃ t ∈ e₁, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t)
    (hno₂ : ¬ ∃ t ∈ e₂, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) :
    oneFlatTwoCount G l v ≤ G.degree v - 2 := by
  have hle := oneFlatTwoCount_le_degree_sub (S := {e₁, e₂})
    (fun g hg ↦ by
      rcases mem_insert.mp hg with rfl | hg'
      · exact he₁
      · exact (mem_singleton.mp hg') ▸ he₂)
    (fun g hg ↦ by
      rcases mem_insert.mp hg with rfl | hg'
      · exact hno₁
      · exact (mem_singleton.mp hg') ▸ hno₂)
  rwa [card_pair h12] at hle

private lemma has_oneFlat_two_of_notMem_of_le_oneFlatTwoCount {v : V} {S : Finset (Finset V)}
    (hS : S ⊆ G.incEdges v)
    (hno : ∀ e ∈ S, ¬ ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t)
    (hge : G.degree v - #S ≤ oneFlatTwoCount G l v)
    {e : Finset V} (he : e ∈ G.incEdges v) (heS : e ∉ S) :
    ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  classical
  let P : Finset V → Prop := fun g ↦ ∃ t ∈ g, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t
  have hsub : (G.incEdges v).filter P ⊆ G.incEdges v \ S := fun g hg ↦
    mem_sdiff.mpr ⟨(mem_filter.mp hg).1, fun hgS ↦ hno g hgS (mem_filter.mp hg).2⟩
  have hcard : #(G.incEdges v \ S) ≤ #((G.incEdges v).filter P) := by
    rw [card_sdiff_of_subset hS, ← degree_def]; simpa [oneFlatTwoCount_def, P] using hge
  have hEq := eq_of_subset_of_card_le hsub hcard
  have hmem : e ∈ (G.incEdges v).filter P := by rw [hEq]; exact mem_sdiff.mpr ⟨he, heS⟩
  exact (mem_filter.mp hmem).2

private lemma no_oneFlat_two_of_ml_edge {h v w : V}
    (hhM : h ∈ nonLowVertices G l) (hw : ¬ (G.degree w = 2 ∧ IsKFlat G l 1 w)) :
    ¬ ∃ t ∈ ({h, v, w} : Finset V), t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  rintro ⟨t, hte, htv, hdt, hft⟩
  simp only [mem_insert, mem_singleton] at hte
  rcases hte with rfl | rfl | rfl
  · exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) (isKFlat_iff.mp hft).1 hhM
  · exact htv rfl
  · exact hw ⟨hdt, hft⟩

private lemma oneFlat_two_partner_of_ml_edge {h v w : V} (hhM : h ∈ nonLowVertices G l)
    (hex : ∃ t ∈ ({h, v, w} : Finset V), t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) :
    w ≠ v ∧ G.degree w = 2 ∧ IsKFlat G l 1 w := by
  rcases hex with ⟨t, hte, htv, hdt, hft⟩
  simp only [mem_insert, mem_singleton] at hte
  rcases hte with rfl | rfl | rfl
  · exact absurd hhM (disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l)
      (isKFlat_iff.mp hft).1)
  · exact absurd rfl htv
  · exact ⟨htv, hdt, hft⟩

private lemma no_oneFlat_two_of_mml_edge {v : V} {e : Finset V}
    (hvL : v ∈ lowVertices G l) (heG : e ∈ G.edges) (hve : v ∈ e)
    (h2 : 2 ≤ #(e ∩ nonLowVertices G l)) :
    ¬ ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  rintro ⟨t, hte, htv, _, hft⟩
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hsub : ({t, v} : Finset V) ⊆ e \ (e ∩ nonLowVertices G l) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_sdiff.mpr ⟨hte, fun hm ↦
        disjoint_left.mp hdisj (isKFlat_iff.mp hft).1 (mem_inter.mp hm).2⟩
    · exact mem_sdiff.mpr ⟨hve, fun hm ↦ disjoint_left.mp hdisj hvL (mem_inter.mp hm).2⟩
  have hsd := card_le_card hsub
  rw [card_pair htv, card_sdiff_of_subset inter_subset_left, G.edge_card e heG] at hsd; omega

private lemma no_oneFlat_two_of_mll_not_needy {v : V} {e : Finset V}
    (hvL : v ∈ lowVertices G l) (hve : v ∈ e) (hnv : ¬ IsNeedyVertex G l v)
    (hmll : IsMLLEdge G l e) (hnn : ¬ IsNeedyEdge G l e) :
    ¬ ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  rintro ⟨t, hte, htv, hdt, hft⟩
  rcases isMLLEdge_iff.mp hmll with ⟨heG, h, hhM, a, haL, b, hbL, hab, rfl⟩
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hvh : v ≠ h := fun hEq ↦ disjoint_left.mp hdisj hvL (hEq ▸ hhM)
  have hth : t ≠ h := fun hEq ↦ disjoint_left.mp hdisj (isKFlat_iff.mp hft).1 (hEq ▸ hhM)
  have hv_ab : v = a ∨ v = b := by simpa [hvh] using hve
  have ht_ab : t = a ∨ t = b := by simpa [hth] using hte
  rcases hv_ab with rfl | rfl <;> rcases ht_ab with rfl | rfl
  · exact htv rfl
  · exact hnn (isNeedyEdge_iff.mpr ⟨t, isNeedyWithRecipient_iff.mpr
      ⟨heG, h, hhM, v, haL, hbL, hab, rfl, isNeedyVertex_iff.mpr ⟨hbL, Or.inl hdt⟩, hnv⟩⟩)
  · exact hnn (isNeedyEdge_iff.mpr ⟨t, isNeedyWithRecipient_iff.mpr
      ⟨heG, h, hhM, v, hbL, haL, hab.symm, triple_132 h t v,
        isNeedyVertex_iff.mpr ⟨haL, Or.inl hdt⟩, hnv⟩⟩)
  · exact htv rfl

private lemma mll_triple_match {h₁ h₂ u₁ u₂ v₁ v₂ : V}
    (hh1 : h₁ ∈ nonLowVertices G l) (hh2 : h₂ ∈ nonLowVertices G l)
    (hu1 : u₁ ∈ lowVertices G l) (hu2 : u₂ ∈ lowVertices G l)
    (hv1 : v₁ ∈ lowVertices G l) (hv2 : v₂ ∈ lowVertices G l)
    (h1 : u₁ ≠ v₁) (heq : ({h₁, u₁, v₁} : Finset V) = {h₂, u₂, v₂}) :
    h₁ = h₂ ∧ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hmh1 : h₁ ∈ ({h₂, u₂, v₂} : Finset V) := heq ▸ by simp
  have hh12 : h₁ = h₂ := by
    simp only [mem_insert, mem_singleton] at hmh1
    rcases hmh1 with rfl | rfl | rfl
    · rfl
    · exact absurd hh1 (disjoint_left.mp hdisj hu2)
    · exact absurd hh1 (disjoint_left.mp hdisj hv2)
  subst hh12
  have hu1h : u₁ ≠ h₁ := fun hEq ↦ disjoint_left.mp hdisj hu1 (hEq ▸ hh1)
  have hv1h : v₁ ≠ h₁ := fun hEq ↦ disjoint_left.mp hdisj hv1 (hEq ▸ hh1)
  have hmu1 : u₁ ∈ ({h₁, u₂, v₂} : Finset V) := heq ▸ by simp
  have hmv1 : v₁ ∈ ({h₁, u₂, v₂} : Finset V) := heq ▸ by simp
  have hu1_c : u₁ = u₂ ∨ u₁ = v₂ := by simpa [hu1h] using hmu1
  have hv1_c : v₁ = u₂ ∨ v₁ = v₂ := by simpa [hv1h] using hmv1
  refine ⟨rfl, ?_⟩
  rcases hu1_c with rfl | rfl <;> rcases hv1_c with rfl | rfl
  · exact absurd rfl h1
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl h1

private lemma not_isNeedyEdge_of_mll {h u w : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hwL : w ∈ lowVertices G l)
    (huw : u ≠ w) (hnu : ¬ IsNeedyVertex G l u) (hnw : ¬ IsNeedyVertex G l w) :
    ¬ IsNeedyEdge G l {h, u, w} := by
  intro hneedy
  rcases isNeedyEdge_iff.mp hneedy with ⟨r, hrw⟩
  rcases isNeedyWithRecipient_iff.mp hrw with ⟨_, h0, hh0, a, haL, hrL, _, heEq, hnr, _⟩
  rcases mll_triple_match hhM hh0 huL haL hwL hrL huw heEq with ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
  · exact hnw hnr
  · exact hnu hnr

private lemma reasonable_or_richWithRecipient_of_mll {h u w : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hwL : w ∈ lowVertices G l)
    (huw : u ≠ w) (he : ({h, u, w} : Finset V) ∈ G.edges)
    (hnu : ¬ IsNeedyVertex G l u) (hnw : ¬ IsNeedyVertex G l w)
    (hdu : G.degree u ≤ 7) (huns : IsUnsupported G l u) (hnrich : ¬ IsRichPair G l h u) :
    IsReasonableEdge G l {h, u, w} ∨ IsRichWithRecipient G l {h, u, w} u := by
  have hmll : IsMLLEdge G l {h, u, w} := isMLLEdge_iff.mpr ⟨he, h, hhM, u, huL, w, hwL, huw, rfl⟩
  have hnn := not_isNeedyEdge_of_mll hhM huL hwL huw hnu hnw
  rcases (isMLLEdge_tripartition hmll).1 with hneedy | hrichE | hreas
  · exact absurd hneedy hnn
  · right
    rcases isRichEdge_iff.mp hrichE with ⟨r, hrw⟩
    rcases isRichWithRecipient_iff.mp hrw with
      ⟨_, _, _, h0, hh0, a, haL, hrL, _, heEq, _, _, _, hdonor⟩
    rcases mll_triple_match hhM hh0 huL haL hwL hrL huw heEq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases hdonor with hr | ⟨_, hsupp⟩ | hge8
      · exact absurd hr hnrich
      · exact absurd hsupp (isUnsupported_iff.mp huns).2
      · omega
    · exact hrw
  · exact Or.inl hreas

private lemma one_le_two_rich_add_reas_of_or {u : V} {e : Finset V} (he : e ∈ G.incEdges u)
    (hor : IsReasonableEdge G l e ∨ IsRichWithRecipient G l e u) :
    1 ≤ 2 * richCount G l u + reasCount G l u := by
  classical
  rcases hor with hreas | hrich
  · have : 1 ≤ reasCount G l u := by
      rw [reasCount_def]; exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hreas⟩⟩
    omega
  · have : 1 ≤ richCount G l u := by
      rw [richCount_def]; exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hrich⟩⟩
    omega

private lemma exists_nonFlatTwo_of_coneighbors (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h u : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l)
    (huR4 : u ∉ bfR4' G l) (hu8 : G.degree u ≤ 8) (hcod : 2 ≤ G.codegree {h, u}) :
    ∃ w : V, w ≠ h ∧ w ≠ u ∧ ({h, u, w} : Finset V) ∈ G.edges ∧
      ¬ (G.degree w = 2 ∧ IsKFlat G l 1 w) := by
  rcases coneighbors hsat hl hn hhM huL huR4 hu8 hcod with
    ⟨w, hwh, hwu, he, hdeg⟩ | ⟨w₁, _, _, hw1h, hw1u, _, _, he₁, _, hnf1, _⟩
  · refine ⟨w, hwh, hwu, he, fun ⟨hd2, _⟩ ↦ ?_⟩
    rcases hdeg with h4 | ⟨h3, _⟩ <;> omega
  · exact ⟨w₁, hw1h, hw1u, he₁, hnf1⟩

end FiniteHypergraph

end InternalHelpers

/-! ### 2. Strengthened Lemma 6.4: Richness of `(M, L, 2)` Edges Outside `𝐑₄'` -/

section StrengthenedOneFlatTwoImpliesRich

variable {V : Type*}

private lemma codegree_ge_three_of_hw_link [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h u t w : V}
    (hhu : h ≠ u) (hht : h ≠ t) (hhw : h ≠ w) (hut : u ≠ t) (huw : u ≠ w) (hwt : w ≠ t)
    (he_hut : ({h, u, t} : Finset V) ∈ G.edges) (he_huw : ({h, u, w} : Finset V) ∈ G.edges)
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
    exact three_le_codegree_of_three_edges he_hut he_huw hl.mem_edges_left hne12
      (fun hEq ↦ ht1 (hEq ▸ by simp)) (fun hEq ↦ hl.notMem_left (hEq ▸ by simp))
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

/-- If `{h, u, t} ∈ G.edges` has `h ∈ nonLowVertices G l`, `u ∈ lowVertices G l`, `u ≠ t`, `t`
a `1`-flat `2`-vertex, and `u ∉ bfR4' G l`, then `3 ≤ G.codegree {h, u}`. -/
theorem codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h u t : V} (hh : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hut : u ≠ t)
    (he : ({h, u, t} : Finset V) ∈ G.edges)
    (hdt : G.degree t = 2) (hft : IsKFlat G l 1 t)
    (huR4 : u ∉ bfR4' G l) :
    3 ≤ G.codegree {h, u} := by
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp hft).1
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh)
  have hht : h ≠ t := fun hEq ↦ disjoint_left.mp hdisj htL (hEq ▸ hh)
  rcases hft.exists_unique_nonLow_of_one with ⟨h₀, hh₀M, _, huniq_h, _, hother_t, _⟩
  have hh_eq : h = h₀ := huniq_h h hh
    (mem_openNhbd_singleton_iff.mpr ⟨hht, {h, u, t}, he, by simp, by simp⟩)
  subst hh_eq
  have htR4 : t ∉ bfR4 G l := notMem_bfR4_of_adj huL huR4 (by omega)
    (mem_openNhbd_singleton_iff.mpr ⟨hut.symm, {h, u, t}, he, by simp, by simp⟩)
  have hgood_ht := isGoodPair_of_notMem_bfR4 hh₀M hht (by omega) hother_t htR4
  have hdiff_t : #(G.incEdges t \ {{h, u, t}}) = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_incEdges_iff.mpr ⟨he, by simp⟩)),
      ← degree_def, hdt, card_singleton]
  rcases card_eq_one.mp hdiff_t with ⟨e₂, he₂Eq⟩
  rcases mem_sdiff.mp (he₂Eq ▸ mem_singleton_self e₂) with ⟨he₂_inc, he₂_ne_s⟩
  have he₂_ne : ({h, u, t} : Finset V) ≠ e₂ := fun hEq ↦ he₂_ne_s (by simp [hEq])
  have he₂G : e₂ ∈ G.edges := (mem_incEdges_iff.mp he₂_inc).1
  have hte₂ : t ∈ e₂ := (mem_incEdges_iff.mp he₂_inc).2
  have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = e₂ :=
    fun g hg htg ↦ edges_of_deg_two hdt he₂_ne he (by simp) he₂G hte₂ hg htg
  have hhe₂ : h ∉ e₂ := fun hhm ↦ by
    have := two_le_codegree_of_two_edges he he₂G he₂_ne (by simp) (by simp) hhm hte₂
    have := hft.exists_unique_nonLow_of_one; rcases this with ⟨h', _, _, hu', hc1, _⟩
    have hh' : h = h' := hu' h hh₀M
      (mem_openNhbd_singleton_iff.mpr ⟨hht, {h, u, t}, he, by simp, by simp⟩)
    subst hh'; omega
  by_cases hue₂ : u ∈ e₂
  · rcases exists_third_of_mem_edges he₂G hue₂ hte₂ hut with ⟨v, _, _, rfl⟩
    have hcod_hu_ge2 : 2 ≤ G.codegree {h, u} := by
      have hpos := codegree_pos_of_edge h u he (by simp) (by simp)
      by_contra hlt2
      have htR2' : t ∉ bfR2' G l := fun hm ↦
        htR4 (bfR3_subset_bfR4 G l (bfR2'_subset_bfR3 G l hm))
      exact htR4 (bfR3_subset_bfR4 G l (garbageR3_subset_bfR3 G l (mem_garbageR3_iff.mpr
        ⟨by omega, htR2', hft, h, hh₀M, u, huL, hut.symm, edge_132 he, by omega⟩)))
    rcases exists_other_edge_on_pair {h, u, t} hcod_hu_ge2 with ⟨g, hgG, hg_ne, hhg, hug⟩
    rcases exists_third_of_mem_edges hgG hhg hug hhu with ⟨z, hzh, hzu, rfl⟩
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
          · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hht
          · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hzt) hhvt_not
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
            exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hut) huzt_not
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
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hht
        · exact two_inter_of_two_mem hw2 (by simp) hte₂ (by simp) hwt) hhwt_not

end StrengthenedOneFlatTwoImpliesRich

/-! ### 3. Lemma 6.5: Supported or Degree `≥ 6` Implies Helpful -/

section SupportedOrHighDegreeHelpful

variable {V : Type*}

private lemma isBadPair_of_two_oneFlat_two_coneighbors [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h v w₂ w₃ : V} (hhM : h ∈ nonLowVertices G l) (hvL : v ∈ lowVertices G l)
    (hvw₂ : v ≠ w₂) (hvw₃ : v ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (he₂ : ({h, v, w₂} : Finset V) ∈ G.edges) (he₃ : ({h, v, w₃} : Finset V) ∈ G.edges)
    (hfw₂ : IsKFlat G l 1 w₂) (hfw₃ : IsKFlat G l 1 w₃) :
    IsBadPair G h v := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhv : h ≠ v := fun hEq ↦ disjoint_left.mp hdisj hvL (hEq ▸ hhM)
  refine isBadPair_iff.mpr ⟨hhv, fun hgood ↦ ?_⟩
  rcases isGoodPair_iff.mp hgood.symm with ⟨f₁, f₂, c, hlink⟩
  have hmem_f₁ : ∀ u : V, ({h, v, u} : Finset V) ∈ G.edges → IsKFlat G l 1 u →
      u ∈ f₁ ∧ u ∉ f₂ := by
    intro u he_u hfu
    have hu_un := hlink.mem_union_of_not_embeds hsat.not_embeds (edge_213 he_u)
    have hu_not_f₂ : u ∉ f₂ := fun huf₂ ↦ by
      rcases hfu.exists_unique_nonLow_of_one with ⟨h₀, _, _, huniq, _, _, e₀, _, _, _, _, hoth⟩
      have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj (isKFlat_iff.mp hfu).1 (hEq ▸ hhM)
      have hh_eq : h = h₀ := huniq h hhM
        (mem_openNhbd_singleton_iff.mpr ⟨hhu, {h, v, u}, he_u, by simp, by simp⟩)
      subst hh_eq
      have he_eq : ({h, v, u} : Finset V) = e₀ := by
        by_contra hne
        exact disjoint_left.mp hdisj (hoth _ (mem_incEdges_iff.mpr ⟨he_u, by simp⟩) hne (by simp))
          hhM
      have hf₂_eq : f₂ = e₀ := by
        by_contra hne
        exact disjoint_left.mp hdisj
          (hoth _ (mem_incEdges_iff.mpr ⟨hlink.mem_edges_right, huf₂⟩) hne hlink.mem_right) hhM
      exact hlink.notMem_right (hf₂_eq ▸ he_eq ▸ by simp)
    exact ⟨(mem_union.mp hu_un).resolve_right hu_not_f₂, hu_not_f₂⟩
  rcases hmem_f₁ w₂ he₂ hfw₂ with ⟨hw₂_1, hw₂_n2⟩
  rcases hmem_f₁ w₃ he₃ hfw₃ with ⟨hw₃_1, hw₃_n2⟩
  have hf₁_eq : f₁ = {v, w₂, w₃} :=
    edge_eq_of_mem_three hlink.mem_edges_left hlink.mem_left hw₂_1 hw₃_1 hvw₂ hvw₃ hw₂₃
  have hc1 : c ∈ ({v, w₂, w₃} : Finset V) :=
    hf₁_eq ▸ (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self c)).1
  have hc2 : c ∈ f₂ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self c)).2
  simp only [mem_insert, mem_singleton] at hc1
  rcases hc1 with rfl | rfl | rfl
  · exact hlink.notMem_right hc2
  · exact hw₂_n2 hc2
  · exact hw₃_n2 hc2

/-- Every vertex `v ∈ lowVertices G l \ bfR8' G l` with `3 ≤ G.degree v` that is supported or
satisfies `6 ≤ G.degree v` is helpful whenever `G` is `C_3^{(3)}`-saturated, `9 ≤ l`, and
`l ^ 3 ≤ |V|`. -/
theorem isHelpful_of_isSupported_or_six_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {v : V}
    (hvL : v ∈ lowVertices G l) (hvR8 : v ∉ bfR8' G l) (hd3 : 3 ≤ G.degree v)
    (hcond : IsSupported G l v ∨ 6 ≤ G.degree v) :
    IsHelpful G l v := by
  classical
  by_cases hsupp : IsSupported G l v
  · have hsc : 1 ≤ suppCount G l v := (isSupported_iff_one_le_suppCount hvL).mp hsupp
    rcases (isSupported_iff.mp hsupp).2 with ⟨e, heG, hve, hcard2⟩
    have hfl : oneFlatTwoCount G l v ≤ G.degree v - 1 := by
      simpa using oneFlatTwoCount_le_degree_sub (S := {e})
        (singleton_subset_iff.mpr (mem_incEdges_iff.mpr ⟨heG, hve⟩))
        (fun g hg ↦ (mem_singleton.mp hg) ▸ no_oneFlat_two_of_mml_edge hvL heG hve hcard2)
    exact isHelpful_iff_nat.mpr ⟨hvL, hd3, by omega⟩
  · have hdv6 : 6 ≤ G.degree v := hcond.resolve_left hsupp
    by_cases hdv8 : 8 ≤ G.degree v
    · exact degree_ge_eight_isHelpful hvL hdv8
    have hdv7 : G.degree v ≤ 7 := by omega
    have huns : IsUnsupported G l v := isUnsupported_iff.mpr ⟨hvL, hsupp⟩
    have hvR4 : v ∉ bfR4' G l := fun hm ↦ hvR8 (bfR4'_subset_bfR8' G l hm)
    have hnv : ¬ IsNeedyVertex G l v := by
      intro hnv'; rcases (isNeedyVertex_iff.mp hnv').2 with h1 | ⟨h2, _⟩ <;> omega
    by_contra hnotH
    have hrr0 : richCount G l v = 0 ∧ reasCount G l v = 0 := by
      by_contra hpos
      have hex_e : ∃ e ∈ G.incEdges v, IsMLLEdge G l e ∧ ¬ IsNeedyEdge G l e ∧
          1 ≤ 2 * richCount G l v + reasCount G l v := by
        by_cases hr : 0 < richCount G l v
        · rw [richCount_def] at hr; rcases card_pos.mp hr with ⟨e, he⟩
          rcases mem_filter.mp he with ⟨heinc, hrw⟩
          exact ⟨e, heinc, (isRichEdge_iff.mpr ⟨v, hrw⟩).isMLLEdge,
            (isRichWithRecipient_iff.mp hrw).2.1,
            one_le_two_rich_add_reas_of_or heinc (Or.inr hrw)⟩
        · have hre : 0 < reasCount G l v := by omega
          rw [reasCount_def] at hre; rcases card_pos.mp hre with ⟨e, he⟩
          rcases mem_filter.mp he with ⟨heinc, hreas⟩
          exact ⟨e, heinc, (isReasonableEdge_iff.mp hreas).1,
            (isReasonableEdge_iff.mp hreas).2.1,
            one_le_two_rich_add_reas_of_or heinc (Or.inl hreas)⟩
      rcases hex_e with ⟨e, heinc, hmll, hnn, hrr_ge⟩
      have hfl : oneFlatTwoCount G l v ≤ G.degree v - 1 := by
        simpa using oneFlatTwoCount_le_degree_sub (S := {e}) (singleton_subset_iff.mpr heinc)
          (fun g hg ↦ (mem_singleton.mp hg) ▸
            no_oneFlat_two_of_mll_not_needy hvL (mem_incEdges_iff.mp heinc).2 hnv hmll hnn)
      exact hnotH (isHelpful_iff_nat.mpr ⟨hvL, hd3, by omega⟩)
    have hfl_gt : G.degree v - 1 ≤ oneFlatTwoCount G l v := by
      by_contra hlt; exact hnotH (isHelpful_iff_nat.mpr ⟨hvL, hd3, by omega⟩)
    rcases exists_nonLow_edge_of_notMem_bfR8' hl hn huns (by omega) hvR8 with
      ⟨h, hhM, w, hwL, hvw, he₀⟩
    have hhv : h ≠ v := fun hEq ↦
      disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hvL (hEq ▸ hhM)
    have hcod_pos := codegree_pos_of_edge h v he₀ (by simp) (by simp)
    by_cases hcod2 : 2 ≤ G.codegree {h, v}
    · rcases coneighbors hsat hl hn hhM hvL hvR4 (by omega) hcod2 with
        ⟨w₁, hw₁h, hw₁v, he₁, hdeg₁⟩ |
        ⟨w₁, w₂, hw₁₂, hw₁h, hw₁v, _, _, he₁, he₂, hnf₁, hnf₂⟩
      · have hw₁L : w₁ ∈ lowVertices G l :=
          partner_mem_low_of_isUnsupported hhM huns hw₁h.symm he₁
        have hnw₁ : ¬ IsNeedyVertex G l w₁ := by
          intro hnw'; rcases isNeedyVertex_iff.mp hnw' with ⟨_, hd2 | ⟨hd3', hf1⟩⟩
          · rcases hdeg₁ with h4 | ⟨h3, _⟩ <;> omega
          · rcases hdeg₁ with h4 | ⟨_, hnf⟩
            · omega
            · exact hnf hf1
        have hnf₁ : ¬ (G.degree w₁ = 2 ∧ IsKFlat G l 1 w₁) := fun ⟨hd2, _⟩ ↦
          hnw₁ (isNeedyVertex_iff.mpr ⟨hw₁L, Or.inl hd2⟩)
        have he₁_inc : ({h, v, w₁} : Finset V) ∈ G.incEdges v :=
          mem_incEdges_iff.mpr ⟨he₁, by simp⟩
        have hno₁ := no_oneFlat_two_of_ml_edge (v := v) hhM hnf₁
        have hfl_le : oneFlatTwoCount G l v ≤ G.degree v - 1 := by
          simpa using oneFlatTwoCount_le_degree_sub (S := {{h, v, w₁}})
            (singleton_subset_iff.mpr he₁_inc) (fun g hg ↦ (mem_singleton.mp hg) ▸ hno₁)
        have hd6 : G.degree v = 6 := by
          by_contra hne6; exact hnotH (isHelpful_iff_nat.mpr ⟨hvL, hd3, by omega⟩)
        have hall_other : ∀ g ∈ G.incEdges v, g ≠ {h, v, w₁} →
            ∃ t ∈ g, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := fun g hg hgne ↦
          has_oneFlat_two_of_notMem_of_le_oneFlatTwoCount (S := {{h, v, w₁}})
            (singleton_subset_iff.mpr he₁_inc) (fun p hp ↦ (mem_singleton.mp hp) ▸ hno₁)
            (by simpa using hfl_gt) hg (by simp [hgne])
        have hrich_hv : IsRichPair G l h v := by
          by_contra hnrich
          have := one_le_two_rich_add_reas_of_or he₁_inc
            (reasonable_or_richWithRecipient_of_mll hhM hvL hw₁L hw₁v.symm he₁ hnv hnw₁ hdv7 huns
              hnrich)
          omega
        rcases exists_two_other_partners_of_three_le_codegree hhM huns he₁
            (isRichPair_iff.mp hrich_hv).2.2 with
          ⟨w₂, w₃, _, _, hvw₂, hvw₃, _, _, hw₂₃, he₂_ne₁, he₃_ne₁, _, he₂G, he₃G⟩
        have hw₂_fl := oneFlat_two_partner_of_ml_edge hhM
          (hall_other _ (mem_incEdges_iff.mpr ⟨he₂G, by simp⟩) he₂_ne₁)
        have hw₃_fl := oneFlat_two_partner_of_ml_edge hhM
          (hall_other _ (mem_incEdges_iff.mpr ⟨he₃G, by simp⟩) he₃_ne₁)
        have hbad_hv := isBadPair_of_two_oneFlat_two_coneighbors hsat hhM hvL
          hvw₂ hvw₃ hw₂₃ he₂G he₃G hw₂_fl.2.2 hw₃_fl.2.2
        rcases exists_other_nonLow_edge_of_isBadPair hhM huns (by omega) hvR4 hbad_hv with
          ⟨h', hh'M, hh'h, w', _, hvw', he₄⟩
        have hw'_fl := oneFlat_two_partner_of_ml_edge hh'M (hall_other _
          (mem_incEdges_iff.mpr ⟨he₄, by simp⟩) (ne_ml_edge_of_ne_nonLow hh'M hh'h hvL hw₁L))
        have hcod_h'v := codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' hsat hh'M hvL
          hvw' he₄ hw'_fl.2.1 hw'_fl.2.2 hvR4
        rcases exists_nonFlatTwo_of_coneighbors hsat hl hn hh'M hvL hvR4 (by omega)
          (by omega) with ⟨u', _, _, he_u', hnf_u'⟩
        have hu'_fl := oneFlat_two_partner_of_ml_edge hh'M (hall_other _
          (mem_incEdges_iff.mpr ⟨he_u', by simp⟩) (ne_ml_edge_of_ne_nonLow hh'M hh'h hvL hw₁L))
        exact hnf_u' ⟨hu'_fl.2.1, hu'_fl.2.2⟩
      · have hne12 : ({h, v, w₁} : Finset V) ≠ {h, v, w₂} := fun hEq ↦ by
          have : w₁ ∈ ({h, v, w₂} : Finset V) := hEq ▸ by simp
          simp [hw₁h, hw₁v, hw₁₂] at this
        have := oneFlatTwoCount_le_degree_sub_two hne12 (mem_incEdges_iff.mpr ⟨he₁, by simp⟩)
          (mem_incEdges_iff.mpr ⟨he₂, by simp⟩) (no_oneFlat_two_of_ml_edge hhM hnf₁)
          (no_oneFlat_two_of_ml_edge hhM hnf₂)
        omega
    · have hcod1 : G.codegree {h, v} = 1 := by omega
      have he₀_inc : ({h, v, w} : Finset V) ∈ G.incEdges v := mem_incEdges_iff.mpr ⟨he₀, by simp⟩
      have hneedy_w : IsNeedyVertex G l w := by
        by_contra hnw
        have := one_le_two_rich_add_reas_of_or he₀_inc
          (reasonable_or_richWithRecipient_of_mll hhM hvL hwL hvw he₀ hnv hnw hdv7 huns
            (fun hr ↦ by have := (isRichPair_iff.mp hr).2.2; omega))
        omega
      have hdw8 : G.degree w ≤ 8 := by
        rcases (isNeedyVertex_iff.mp hneedy_w).2 with hd2 | ⟨hd3', _⟩ <;> omega
      have hnfw : ¬ IsKFlat G l 1 w :=
        not_isKFlat_one_of_codegree_one_notMem_bfR4' hhM hvL hvR4 hvw he₀ hcod1 hdw8
      have hdw2 : G.degree w = 2 :=
        (isNeedyVertex_iff.mp hneedy_w).2.resolve_right fun ⟨_, hf1⟩ ↦ hnfw hf1
      have hno₀ := no_oneFlat_two_of_ml_edge (v := v) hhM (fun ⟨_, hf1⟩ ↦ hnfw hf1)
      have hwR4 := notMem_bfR4_of_adj hvL hvR4 (by omega)
        (mem_openNhbd_singleton_iff.mpr ⟨hvw.symm, {h, v, w}, he₀, by simp, by simp⟩)
      have hcod_hw1 : G.codegree {h, w} = 1 := by
        have := codegree_pos_of_edge h w he₀ (by simp) (by simp)
        have := codegree_lt_degree_of_notMem_bfR4 hhM (by omega) hwR4; omega
      by_cases hcod_vw2 : 2 ≤ G.codegree {v, w}
      · rcases exists_other_edge_on_pair {h, v, w} hcod_vw2 with ⟨e₂, he₂G, he₂_ne, hve₂, hwe₂⟩
        have := oneFlatTwoCount_le_degree_sub_two he₂_ne.symm he₀_inc
          (mem_incEdges_iff.mpr ⟨he₂G, hve₂⟩) hno₀
          (no_oneFlat_two_of_second_uz_edge hhM hvL hwL hvw he₀ hdw2 hnfw he₂G he₂_ne.symm hve₂
            hwe₂)
        omega
      · have hbad_hv : IsBadPair G h v :=
          isBadPair_of_edge_codegree_le_one hsat hhv he₀ (by omega) (by omega)
        rcases exists_other_nonLow_edge_of_isBadPair hhM huns (by omega) hvR4 hbad_hv with
          ⟨h', hh'M, hh'h, w', _, hvw', he₂⟩
        have hex_nf : ∃ u' : V, ({h', v, u'} : Finset V) ∈ G.edges ∧
            ¬ (G.degree u' = 2 ∧ IsKFlat G l 1 u') := by
          by_cases hw'fl : G.degree w' = 2 ∧ IsKFlat G l 1 w'
          · have hcod3 := codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' hsat hh'M hvL
              hvw' he₂ hw'fl.1 hw'fl.2 hvR4
            rcases exists_nonFlatTwo_of_coneighbors hsat hl hn hh'M hvL hvR4 (by omega)
              (by omega) with ⟨u', _, _, he_u', hnf_u'⟩
            exact ⟨u', he_u', hnf_u'⟩
          · exact ⟨w', he₂, hw'fl⟩
        rcases hex_nf with ⟨u', he_u', hnf_u'⟩
        have := oneFlatTwoCount_le_degree_sub_two
          (ne_ml_edge_of_ne_nonLow (u' := u') hh'M hh'h hvL hwL).symm he₀_inc
          (mem_incEdges_iff.mpr ⟨he_u', by simp⟩) hno₀ (no_oneFlat_two_of_ml_edge hh'M hnf_u')
        omega

end SupportedOrHighDegreeHelpful

/-! ### 4. Lemma 6.7: `(M, L, 2)` Edges of Codegree `2` Lie in `𝐑₅'` and `𝐑₉'` -/

section ML2CodegreeTwo

variable {V : Type*}

private lemma false_of_xw_link_avoiding_t [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {x y t w : V}
    (hxy : x ≠ y) (he₁ : ({x, y, t} : Finset V) ∈ G.edges)
    (he₂ : ({x, y, w} : Finset V) ∈ G.edges)
    (hxy_edges : ∀ g ∈ G.edges, x ∈ g → y ∈ g → g = {x, y, t} ∨ g = {x, y, w})
    {g₁ g₂ : Finset V} {q : V} (hl : IsLink G x w g₁ g₂ q) (ht₁ : t ∉ g₁) (ht₂ : t ∉ g₂) :
    False := by
  have hy_un := hl.mem_union_of_not_embeds hsat.not_embeds (edge_132 he₂)
  have hy_not₁ : y ∉ g₁ := fun hy₁ ↦ by
    rcases hxy_edges g₁ hl.mem_edges_left hl.mem_left hy₁ with rfl | rfl
    · exact ht₁ (by simp)
    · exact hl.notMem_left (by simp)
  have hy₂ : y ∈ g₂ := (mem_union.mp hy_un).resolve_left hy_not₁
  have hl_xy : IsLink G x y g₁ g₂ q := isLink_iff.mpr
    ⟨hxy, hl.mem_edges_left, hl.mem_edges_right, hl.mem_left, hl.notMem_right,
      hy₂, hy_not₁, hl.inter_eq⟩
  exact hsat.not_embeds (hl_xy.embeds_looseCycle_of_edge he₁ (by simp [mem_union, ht₁, ht₂]))

private lemma false_of_ut_link_z_branch [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h u t w z₁ z₂ : V}
    (hhu : h ≠ u) (hht : h ≠ t) (hut : u ≠ t) (hz₁₂ : z₁ ≠ z₂)
    (hz₁_out : z₁ ∉ ({h, u, t} : Finset V)) (hz₂_out : z₂ ∉ ({h, u, t} : Finset V))
    (hwz₁ : w ≠ z₁)
    (he₁ : ({h, u, t} : Finset V) ∈ G.edges) (he₇ : ({t, z₁, z₂} : Finset V) ∈ G.edges)
    (hhu_edges : ∀ g ∈ G.edges, h ∈ g → u ∈ g → g = {h, u, t} ∨ g = {h, u, w})
    {g₁ : Finset V} (hl : IsLink G u t g₁ {t, z₁, z₂} z₁) : False := by
  have hz₁g₁ : z₁ ∈ g₁ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self z₁)).1
  have hz₂_not₁ : z₂ ∉ g₁ := fun hm ↦
    hz₁₂.symm (mem_singleton.mp (hl.inter_eq ▸ mem_inter.mpr ⟨hm, by simp⟩))
  have huz₁ : u ≠ z₁ := fun hEq ↦ hz₁_out (by simp [hEq])
  have htz₁ : t ≠ z₁ := fun hEq ↦ hz₁_out (by simp [hEq])
  have hhz₁ : h ≠ z₁ := fun hEq ↦ hz₁_out (by simp [hEq])
  have huz₂ : u ≠ z₂ := fun hEq ↦ hz₂_out (by simp [hEq])
  have htz₂ : t ≠ z₂ := fun hEq ↦ hz₂_out (by simp [hEq])
  have hhz₂ : h ≠ z₂ := fun hEq ↦ hz₂_out (by simp [hEq])
  rcases exists_third_of_mem_edges hl.mem_edges_left hl.mem_left hz₁g₁ huz₁ with
    ⟨q, hqu, hqz₁, hg₁_eq⟩
  by_cases hqh : q = h
  · subst q
    rcases hhu_edges g₁ hl.mem_edges_left (hg₁_eq ▸ by simp) hl.mem_left with hEq | hEq
    · exact hz₁_out (hEq ▸ hg₁_eq ▸ by simp)
    · have hm : z₁ ∈ ({h, u, w} : Finset V) := hEq ▸ hg₁_eq ▸ by simp
      simp [hhz₁.symm, huz₁.symm, hwz₁.symm] at hm
  · have hqt : q ≠ t := fun hEq ↦ hl.notMem_left (hg₁_eq ▸ by simp [hEq])
    have hqz₂ : q ≠ z₂ := fun hEq ↦ hz₂_not₁ (hg₁_eq ▸ by simp [hEq])
    refine hsat.not_embeds (embed_six (x := u) (y := z₁) (z := t) (a := q) (b := z₂) (c := h) ?_
      (hg₁_eq ▸ hl.mem_edges_left) (edge_213 he₇) (edge_213 (edge_231 he₁)))
    simp [List.pairwise_cons, huz₁, hut, hqu.symm, huz₂, hhu.symm, htz₁.symm, hqz₁.symm, hz₁₂,
      hhz₁.symm, hqt.symm, htz₂, hht.symm, hqz₂, hqh, hhz₂.symm]

private lemma false_of_tw_link_z_branch [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h u t w z₁ z₂ : V}
    (hhu : h ≠ u) (hht : h ≠ t) (hut : u ≠ t) (hhw : h ≠ w) (huw : u ≠ w) (hwt : w ≠ t)
    (hz₁₂ : z₁ ≠ z₂)
    (hz₁_out : z₁ ∉ ({h, u, t} : Finset V)) (hz₂_out : z₂ ∉ ({h, u, t} : Finset V))
    (hwz₁ : w ≠ z₁) (hwz₂ : w ≠ z₂)
    (he₁ : ({h, u, t} : Finset V) ∈ G.edges) (he₂ : ({h, u, w} : Finset V) ∈ G.edges)
    (he₇ : ({t, z₁, z₂} : Finset V) ∈ G.edges) (he₈ : ({u, z₁, z₂} : Finset V) ∈ G.edges)
    {g₂ : Finset V} (hl : IsLink G t w {t, z₁, z₂} g₂ z₁) (hug₂ : u ∉ g₂) : False := by
  have hz₁g₂ : z₁ ∈ g₂ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self z₁)).2
  have hz₂_not₂ : z₂ ∉ g₂ := fun hm ↦
    hz₁₂.symm (mem_singleton.mp (hl.inter_eq ▸ mem_inter.mpr ⟨by simp, hm⟩))
  have huz₁ : u ≠ z₁ := fun hEq ↦ hz₁_out (by simp [hEq])
  have htz₁ : t ≠ z₁ := fun hEq ↦ hz₁_out (by simp [hEq])
  have hhz₁ : h ≠ z₁ := fun hEq ↦ hz₁_out (by simp [hEq])
  have huz₂ : u ≠ z₂ := fun hEq ↦ hz₂_out (by simp [hEq])
  have htz₂ : t ≠ z₂ := fun hEq ↦ hz₂_out (by simp [hEq])
  have hhz₂ : h ≠ z₂ := fun hEq ↦ hz₂_out (by simp [hEq])
  rcases exists_third_of_mem_edges hl.mem_edges_right hl.mem_right hz₁g₂ hwz₁ with
    ⟨w', hw'w, hw'z₁, hg₂_eq⟩
  have hw'u : w' ≠ u := fun hEq ↦ hug₂ (hg₂_eq ▸ by simp [hEq])
  have hw'z₂ : w' ≠ z₂ := fun hEq ↦ hz₂_not₂ (hg₂_eq ▸ by simp [hEq])
  by_cases hw'h : w' = h
  · subst w'
    have hg₂G : ({w, z₁, h} : Finset V) ∈ G.edges := hg₂_eq ▸ hl.mem_edges_right
    refine hsat.not_embeds (embed_six (x := h) (y := z₁) (z := t) (a := w) (b := z₂) (c := u) ?_
      (edge_213 (edge_231 hg₂G)) (edge_213 he₇) (edge_312 he₁))
    simp [List.pairwise_cons, hhz₁, hht, hhw, hhz₂, hhu, htz₁.symm, hwz₁.symm, hz₁₂, huz₁.symm,
      hwt.symm, htz₂, hut.symm, hwz₂, huw.symm, huz₂.symm]
  · refine hsat.not_embeds (embed_six (x := w) (y := z₁) (z := u) (a := w') (b := z₂) (c := h) ?_
      (hg₂_eq ▸ hl.mem_edges_right) (edge_213 he₈) (edge_231 he₂))
    simp [List.pairwise_cons, hwz₁, huw.symm, hw'w.symm, hwz₂, hhw.symm, huz₁.symm, hw'z₁.symm,
      hz₁₂, hhz₁.symm, hw'u.symm, huz₂, hhu.symm, hw'z₂, hw'h, hhz₂.symm]

/-- Sharp `bfR5'` form: if `{h, u, t} ∈ G.edges` has `h ∈ nonLowVertices G l`,
`u, t ∈ lowVertices G l`, `u ≠ t`, `G.degree t = 2`, `G.degree u ≤ 8`, and `G.codegree {h, u} = 2`,
then `{u, t} ⊆ bfR5' G l` (unsupportedness assumptions on `u` and `t` are not needed). -/
theorem subset_bfR5'_of_ml2_codegree_two [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h u t : V} (hh : h ∈ nonLowVertices G l)
    (huL : u ∈ lowVertices G l) (htL : t ∈ lowVertices G l) (hut : u ≠ t)
    (he : ({h, u, t} : Finset V) ∈ G.edges)
    (hdt : G.degree t = 2) (hdu : G.degree u ≤ 8) (hcod : G.codegree {h, u} = 2) :
    ({u, t} : Finset V) ⊆ bfR5' G l := by
  by_cases huR5 : u ∈ bfR5 G l
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact bfR5_subset_bfR5' G l huR5
    · rw [bfR5'_def]
      exact mem_expandGarbage_of_adj htL (mem_degAtMost_iff.mpr hdu) huR5
        (mem_openNhbd_singleton_iff.mpr ⟨hut, {h, u, x}, he, by simp, by simp⟩)
  exfalso
  have huR4' : u ∉ bfR4' G l := fun hm ↦ huR5 (bfR4'_subset_bfR5 G l hm)
  have hu_not_gR5 : u ∉ garbageR5 G l := fun hm ↦ huR5 (garbageR5_subset_bfR5 G l hm)
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh)
  have hht : h ≠ t := fun hEq ↦ disjoint_left.mp hdisj htL (hEq ▸ hh)
  have htR4 : t ∉ bfR4 G l := notMem_bfR4_of_adj huL huR4' (by omega)
    (mem_openNhbd_singleton_iff.mpr ⟨hut.symm, {h, u, t}, he, by simp, by simp⟩)
  have hcod_ht : G.codegree {h, t} = 1 := by
    have := codegree_pos_of_edge h t he (by simp) (by simp)
    have := codegree_lt_degree_of_notMem_bfR4 hh (by omega) htR4; omega
  rcases exists_second_partner_of_codegree_two hhu he hcod with
    ⟨w, hwh, hwu, hwt, he₂G, hhu_edges⟩
  by_cases htw_adj : ∃ e₃ ∈ G.edges, t ∈ e₃ ∧ w ∈ e₃
  · rcases htw_adj with ⟨e₃, he₃G, hte₃, hwe₃⟩
    have he₁₃_ne : ({h, u, t} : Finset V) ≠ e₃ := fun hEq ↦ by
      have : w ∈ ({h, u, t} : Finset V) := hEq ▸ hwe₃
      simp [hwh, hwu, hwt] at this
    have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = e₃ :=
      fun g hg htg ↦ edges_of_deg_two hdt he₁₃_ne he (by simp) he₃G hte₃ hg htg
    have hhwt_not : ({h, w, t} : Finset V) ∉ G.edges := fun hm ↦ by
      have hEq := eq_of_codegree_eq_one hcod_ht hm he (by simp) (by simp) (by simp) (by simp)
      have : w ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
      simp [hwh, hwu, hwt] at this
    rcases exists_isLink_avoiding_of_two_inter_incident hsat hwh.symm hht hwt hhwt_not
        (fun g hg htg ↦ by
          rcases ht_edges g hg htg with rfl | rfl
          · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hht
          · exact two_inter_of_two_mem hwe₃ (by simp) hte₃ (by simp) hwt) with
      ⟨g₁, g₂, q, hl, ht₁, ht₂⟩
    exact false_of_xw_link_avoiding_t hsat hhu he he₂G hhu_edges hl ht₁ ht₂
  by_cases hcod_ut2 : 2 ≤ G.codegree {u, t}
  · rcases exists_other_edge_on_pair {h, u, t} hcod_ut2 with ⟨e₅, he₅G, he₅_ne, hue₅, hte₅⟩
    have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = e₅ :=
      fun g hg htg ↦ edges_of_deg_two hdt he₅_ne.symm he (by simp) he₅G hte₅ hg htg
    have huwt_not : ({u, w, t} : Finset V) ∉ G.edges := fun hm ↦
      htw_adj ⟨{u, w, t}, hm, by simp, by simp⟩
    rcases exists_isLink_avoiding_of_two_inter_incident hsat hwu.symm hut hwt huwt_not
        (fun g hg htg ↦ by
          rcases ht_edges g hg htg with rfl | rfl
          · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hut
          · exact two_inter_of_two_mem hue₅ (by simp) hte₅ (by simp) hut) with
      ⟨g₁, g₂, q, hl, ht₁, ht₂⟩
    exact false_of_xw_link_avoiding_t hsat hhu.symm (edge_213 he) (edge_213 he₂G)
      (fun g hg hug hhg ↦ by
        rcases hhu_edges g hg hhg hug with rfl | rfl
        · exact Or.inl (triple_213 h u t)
        · exact Or.inr (triple_213 h u w)) hl ht₁ ht₂
  have hcod_ut1 : G.codegree {u, t} = 1 := by
    have := codegree_pos_of_edge u t he (by simp) (by simp); omega
  have hbad_hu : IsBadPair G h u :=
    isBadPair_of_edge_codegree_le_one hsat hhu he (by omega) (by omega)
  have hbad_ht : IsBadPair G h t := by
    refine isBadPair_iff.mpr ⟨hht, fun hgood ↦ ?_⟩
    rcases isGoodPair_iff.mp hgood.symm with ⟨g₁, g₂, q, hl⟩
    have hu_un := hl.mem_union_of_not_embeds hsat.not_embeds (edge_312 he)
    have hu_not₁ : u ∉ g₁ := fun hu₁ ↦ by
      have hEq := eq_of_codegree_eq_one hcod_ut1 hl.mem_edges_left he hu₁ hl.mem_left
        (by simp) (by simp)
      exact hl.notMem_left (hEq ▸ by simp)
    have hu₂ : u ∈ g₂ := (mem_union.mp hu_un).resolve_left hu_not₁
    have hg₂_eq : g₂ = {h, u, w} := by
      rcases hhu_edges g₂ hl.mem_edges_right hl.mem_right hu₂ with hEq | rfl
      · exact absurd (hEq ▸ by simp : t ∈ g₂) hl.notMem_right
      · rfl
    have hq₁ : q ∈ g₁ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).1
    have hq₂ : q ∈ ({h, u, w} : Finset V) :=
      hg₂_eq ▸ (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).2
    simp only [mem_insert, mem_singleton] at hq₂
    rcases hq₂ with rfl | rfl | rfl
    · exact hl.notMem_left hq₁
    · exact hu_not₁ hq₁
    · exact htw_adj ⟨g₁, hl.mem_edges_left, hl.mem_left, hq₁⟩
  have hex_zz : ∃ z z' : V, z ≠ z' ∧ z ∉ ({h, u, t} : Finset V) ∧ z' ∉ ({h, u, t} : Finset V) ∧
      ({u, z, z'} : Finset V) ∈ G.edges ∧ ({t, z, z'} : Finset V) ∈ G.edges := by
    by_contra hno
    exact hu_not_gR5 (mem_garbageR5_iff.mpr
      ⟨hdu, huR4', h, hh, t, hut, he, hdt, hcod_ut1, hbad_hu, hbad_ht, hno⟩)
  rcases hex_zz with ⟨z, z', hzz', hz_out, hz'_out, he₈, he₇⟩
  have he₁₇_ne : ({h, u, t} : Finset V) ≠ {t, z, z'} := fun hEq ↦ hz_out (hEq ▸ by simp)
  have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = {t, z, z'} :=
    fun g hg htg ↦ edges_of_deg_two hdt he₁₇_ne he (by simp) he₇ (by simp) hg htg
  have hwz : w ≠ z := fun hEq ↦ htw_adj ⟨{t, z, z'}, he₇, by simp, hEq ▸ by simp⟩
  have hwz' : w ≠ z' := fun hEq ↦ htw_adj ⟨{t, z, z'}, he₇, by simp, hEq ▸ by simp⟩
  have he₆_not : ({u, w, t} : Finset V) ∉ G.edges := fun hm ↦
    htw_adj ⟨{u, w, t}, hm, by simp, by simp⟩
  rcases exists_isLink_of_notMem hsat hwu.symm hut hwt he₆_not with
    ⟨g₁, g₂, c, hl, ht₁, ht₂⟩ | ⟨g₁, g₂, c, hl, _, _⟩ | ⟨g₁, g₂, c, hl, hu₁, hu₂⟩
  · exact false_of_xw_link_avoiding_t hsat hhu.symm (edge_213 he) (edge_213 he₂G)
      (fun g hg hug hhg ↦ by
        rcases hhu_edges g hg hhg hug with rfl | rfl
        · exact Or.inl (triple_213 h u t)
        · exact Or.inr (triple_213 h u w)) hl ht₁ ht₂
  · have hg₂_eq : g₂ = {t, z, z'} := by
      rcases ht_edges g₂ hl.mem_edges_right hl.mem_right with hEq | rfl
      · exact absurd (hEq ▸ by simp : u ∈ g₂) hl.notMem_right
      · rfl
    have hl' : IsLink G u t g₁ {t, z, z'} c := hg₂_eq ▸ hl
    have hc₂ : c ∈ ({t, z, z'} : Finset V) :=
      (mem_inter.mp (hl'.inter_eq ▸ mem_singleton_self c)).2
    have hc₁ : c ∈ g₁ := (mem_inter.mp (hl'.inter_eq ▸ mem_singleton_self c)).1
    simp only [mem_insert, mem_singleton] at hc₂
    rcases hc₂ with hct | hcz | hcz'
    · exact hl'.notMem_left (hct ▸ hc₁)
    · exact false_of_ut_link_z_branch hsat hhu hht hut hzz' hz_out hz'_out hwz he he₇ hhu_edges
        (hcz ▸ hl')
    · exact false_of_ut_link_z_branch hsat hhu hht hut hzz'.symm hz'_out hz_out hwz' he
        (edge_132 he₇) hhu_edges (triple_132 t z z' ▸ hcz' ▸ hl')
  · have hl_tw := hl.symm
    have hg₁_eq : g₂ = {t, z, z'} := by
      rcases ht_edges g₂ hl_tw.mem_edges_left hl_tw.mem_left with hEq | rfl
      · exact absurd (hEq ▸ by simp : u ∈ g₂) hu₂
      · rfl
    have hl' : IsLink G t w {t, z, z'} g₁ c := hg₁_eq ▸ hl_tw
    have hc₁ : c ∈ ({t, z, z'} : Finset V) :=
      (mem_inter.mp (hl'.inter_eq ▸ mem_singleton_self c)).1
    have hc₂ : c ∈ g₁ := (mem_inter.mp (hl'.inter_eq ▸ mem_singleton_self c)).2
    simp only [mem_insert, mem_singleton] at hc₁
    rcases hc₁ with hct | hcz | hcz'
    · exact hl'.notMem_right (hct ▸ hc₂)
    · exact false_of_tw_link_z_branch hsat hhu hht hut hwh.symm hwu.symm hwt hzz' hz_out hz'_out
        hwz hwz' he he₂G he₇ he₈ (hcz ▸ hl') hu₁
    · exact false_of_tw_link_z_branch hsat hhu hht hut hwh.symm hwu.symm hwt hzz'.symm
        hz'_out hz_out hwz' hwz he he₂G (edge_132 he₇) (edge_132 he₈)
        (triple_132 t z z' ▸ hcz' ▸ hl') hu₁

/-- If `{h, u, t} ∈ G.edges` has `h ∈ nonLowVertices G l`, `u, t ∈ lowVertices G l`, `u ≠ t`,
`G.degree t = 2`, `G.degree u ≤ 8`, and `G.codegree {h, u} = 2`, then `{u, t} ⊆ bfR9' G l`. -/
theorem subset_bfR9'_of_ml2_codegree_two [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h u t : V} (hh : h ∈ nonLowVertices G l)
    (huL : u ∈ lowVertices G l) (htL : t ∈ lowVertices G l) (hut : u ≠ t)
    (he : ({h, u, t} : Finset V) ∈ G.edges)
    (hdt : G.degree t = 2) (hdu : G.degree u ≤ 8) (hcod : G.codegree {h, u} = 2) :
    ({u, t} : Finset V) ⊆ bfR9' G l :=
  (subset_bfR5'_of_ml2_codegree_two hsat hh huL htL hut he hdt hdu hcod).trans
    (bfR5'_subset_bfR9' G l)

end ML2CodegreeTwo

/-! ### 5. Lemma 6.8: Unsupported `4`-Vertices Have No `1`-Flat `2`-Vertex Double Neighbors -/

section DegreeFourDoubleNeighbors

variable {V : Type*}

private lemma false_of_deg_four_double_neighbor_branch [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h u t z w : V}
    (hhu : h ≠ u) (hht : h ≠ t) (hhz : h ≠ z) (hhw : h ≠ w)
    (hut : u ≠ t) (huz : u ≠ z) (huw : u ≠ w) (htz : t ≠ z) (htw : t ≠ w) (hzw : z ≠ w)
    (he_utz : ({u, t, z} : Finset V) ∈ G.edges) (he_huz : ({h, u, z} : Finset V) ∈ G.edges)
    (he_huw : ({h, u, w} : Finset V) ∈ G.edges)
    (ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = {u, t, z})
    (hu_inc : G.incEdges u = {{h, u, t}, {h, u, z}, {h, u, w}, {u, t, z}}) : False := by
  have hhzt_not : ({h, z, t} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases ht_edges _ hm (by simp) with hEq | hEq
    · have : z ∈ ({h, u, t} : Finset V) := hEq ▸ by simp
      simp [hhz.symm, huz.symm, htz.symm] at this
    · have : h ∈ ({u, t, z} : Finset V) := hEq ▸ by simp
      simp [hhu, hht, hhz] at this
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hhz hht htz.symm hhzt_not
      (fun g hg htg ↦ by
        rcases ht_edges g hg htg with rfl | rfl
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hht
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) htz) with
    ⟨g₁, g₂, q, hl, ht₁, ht₂⟩
  have hu_un := hl.mem_union_of_not_embeds hsat.not_embeds (edge_132 he_huz)
  have hu_not₂ : u ∉ g₂ := fun hu₂ ↦ by
    have hm : g₂ ∈ ({{h, u, t}, {h, u, z}, {h, u, w}, {u, t, z}} : Finset (Finset V)) :=
      hu_inc ▸ mem_incEdges_iff.mpr ⟨hl.mem_edges_right, hu₂⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hl.notMem_right (by simp)
    · exact hl.notMem_right (by simp)
    · exact hl.notMem_right (by simp)
    · exact ht₂ (by simp)
  have hu₁ : u ∈ g₁ := (mem_union.mp hu_un).resolve_right hu_not₂
  have hg₁_eq : g₁ = {h, u, w} := by
    have hm : g₁ ∈ ({{h, u, t}, {h, u, z}, {h, u, w}, {u, t, z}} : Finset (Finset V)) :=
      hu_inc ▸ mem_incEdges_iff.mpr ⟨hl.mem_edges_left, hu₁⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd (by simp : t ∈ ({h, u, t} : Finset V)) ht₁
    · exact absurd (by simp : z ∈ ({h, u, z} : Finset V)) hl.notMem_left
    · rfl
    · exact absurd (by simp : t ∈ ({u, t, z} : Finset V)) ht₁
  have hq₁ : q ∈ ({h, u, w} : Finset V) :=
    hg₁_eq ▸ (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).1
  have hq₂ : q ∈ g₂ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self q)).2
  have hqw : q = w := by
    simp only [mem_insert, mem_singleton] at hq₁
    rcases hq₁ with rfl | rfl | rfl
    · exact absurd hq₂ hl.notMem_right
    · exact absurd hq₂ hu_not₂
    · rfl
  subst q
  rcases exists_third_of_mem_edges hl.mem_edges_right hq₂ hl.mem_right hzw.symm with
    ⟨a, haw, haz, hg₂_eq⟩
  have hah : a ≠ h := fun hEq ↦ hl.notMem_right (hg₂_eq ▸ by simp [hEq])
  have hau : a ≠ u := fun hEq ↦ hu_not₂ (hg₂_eq ▸ by simp [hEq])
  have hat : a ≠ t := fun hEq ↦ ht₂ (hg₂_eq ▸ by simp [hEq])
  refine hsat.not_embeds (embed_six (x := u) (y := w) (z := z) (a := h) (b := a) (c := t) ?_
    (edge_231 he_huw) (hg₂_eq ▸ hl.mem_edges_right) (edge_312 he_utz))
  simp [List.pairwise_cons, huw, huz, hhu.symm, hau.symm, hut, hzw.symm, hhw.symm, haw.symm,
    htw.symm, hhz.symm, haz.symm, htz.symm, hah.symm, hht, hat]

/-- Sharp `bfR4'` form: no unsupported `4`-vertex `u ∉ bfR4' G l` is a double neighbor of a
`1`-flat `2`-vertex `t ≠ u`. -/
theorem not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4' [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {u t : V}
    (hdu : G.degree u = 4) (huns : IsUnsupported G l u)
    (htd : G.degree t = 2) (htf : IsKFlat G l 1 t) (hut : u ≠ t)
    (huR4 : u ∉ bfR4' G l) :
    G.codegree {u, t} ≤ 1 := by
  by_contra hgt
  have hcod_ut : G.codegree {u, t} = 2 := by have := codegree_pair_le_degree_right G u t; omega
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp htf).1
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  rcases htf.exists_unique_nonLow_of_one with
    ⟨h, hhM, _, _, hcod_ht, _, e₁, he₁_inc, w₀, _, rfl, hoth_t⟩
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hht : h ≠ t := fun hEq ↦ disjoint_left.mp hdisj htL (hEq ▸ hhM)
  have he₁G : ({h, t, w₀} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he₁_inc).1
  have hu_in_e₁ := mem_of_codegree_eq_degree (hcod_ut.trans htd.symm) he₁G (by simp)
  have hw₀ : u = w₀ := by simpa [hhu.symm, hut] using hu_in_e₁
  subst hw₀
  have he_hut : ({h, u, t} : Finset V) ∈ G.edges := edge_132 he₁G
  rcases exists_other_edge_on_pair {h, u, t} (by omega : 2 ≤ G.codegree {u, t}) with
    ⟨e₂, he₂G, he₂_ne, hue₂, hte₂⟩
  rcases exists_third_of_mem_edges he₂G hue₂ hte₂ hut with ⟨z, hzu, hzt, rfl⟩
  have hzL : z ∈ lowVertices G l :=
    hoth_t {u, t, z} (mem_incEdges_iff.mpr ⟨he₂G, by simp⟩) (triple_132 h u t ▸ he₂_ne) (by simp)
  have hhz : h ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hhM)
  have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = {u, t, z} :=
    fun g hg htg ↦ edges_of_deg_two htd he₂_ne.symm he_hut (by simp) he₂G (by simp) hg htg
  have hcod3 :=
    codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' hsat hhM huL hut he_hut htd htf huR4
  rcases exists_two_other_partners_of_three_le_codegree hhM huns he_hut hcod3 with
    ⟨v₁, v₂, hv₁L, hv₂L, huv₁, huv₂, hv₁t, hv₂t, hv₁₂, he_v₁_ne, he_v₂_ne, he_v₁₂_ne, he_v₁, he_v₂⟩
  have hhv₁ : h ≠ v₁ := fun hEq ↦ disjoint_left.mp hdisj hv₁L (hEq ▸ hhM)
  have hhv₂ : h ≠ v₂ := fun hEq ↦ disjoint_left.mp hdisj hv₂L (hEq ▸ hhM)
  have hh_not_utz : h ∉ ({u, t, z} : Finset V) := by simp [hhu, hht, hhz]
  have hu_inc : G.incEdges u = {{h, u, t}, {h, u, v₁}, {h, u, v₂}, {u, t, z}} :=
    incEdges_of_deg_four hdu he_v₁_ne.symm he_v₂_ne.symm (fun hEq ↦ hh_not_utz (hEq ▸ by simp))
      he_v₁₂_ne (fun hEq ↦ hh_not_utz (hEq ▸ by simp)) (fun hEq ↦ hh_not_utz (hEq ▸ by simp))
      he_hut (by simp) he_v₁ (by simp) he_v₂ (by simp) he₂G (by simp)
  have hother_u : openNhbd G {u} \ {h} ⊆ lowVertices G l := by
    intro x hx; rcases mem_sdiff.mp hx with ⟨hxN, hxh⟩
    rcases mem_openNhbd_singleton_iff.mp hxN with ⟨_, g, hgG, hxg, hug⟩
    have hm : g ∈ ({{h, u, t}, {h, u, v₁}, {h, u, v₂}, {u, t, z}} : Finset (Finset V)) :=
      hu_inc ▸ mem_incEdges_iff.mpr ⟨hgG, hug⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      { simp only [mem_insert, mem_singleton] at hxg
        rcases hxg with rfl | rfl | rfl <;>
          first | exact absurd (mem_singleton_self _) hxh | assumption }
  have hgood_hu := isGoodPair_of_notMem_bfR4 hhM hhu (by omega) hother_u
    (fun hm ↦ huR4 (bfR4_subset_bfR4' G l hm))
  rcases isGoodPair_iff.mp hgood_hu.symm with ⟨f₁, f₂, c, hl⟩
  have hf₁_eq : f₁ = {u, t, z} := by
    have hm : f₁ ∈ ({{h, u, t}, {h, u, v₁}, {h, u, v₂}, {u, t, z}} : Finset (Finset V)) :=
      hu_inc ▸ mem_incEdges_iff.mpr ⟨hl.mem_edges_left, hl.mem_left⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd (by simp : h ∈ ({h, u, t} : Finset V)) hl.notMem_left
    · exact absurd (by simp : h ∈ ({h, u, v₁} : Finset V)) hl.notMem_left
    · exact absurd (by simp : h ∈ ({h, u, v₂} : Finset V)) hl.notMem_left
    · rfl
  have hzv : z = v₁ ∨ z = v₂ := by
    by_contra hnot; push Not at hnot
    have hv₁_un := hl.mem_union_of_not_embeds hsat.not_embeds (edge_213 he_v₁)
    have hv₂_un := hl.mem_union_of_not_embeds hsat.not_embeds (edge_213 he_v₂)
    have hv₁_f₂ : v₁ ∈ f₂ := (mem_union.mp hv₁_un).resolve_left
      (by rw [hf₁_eq]; simp [huv₁.symm, hv₁t, Ne.symm hnot.1])
    have hv₂_f₂ : v₂ ∈ f₂ := (mem_union.mp hv₂_un).resolve_left
      (by rw [hf₁_eq]; simp [huv₂.symm, hv₂t, Ne.symm hnot.2])
    have ht_not_f₂ : t ∉ f₂ := fun htf₂ ↦ hl.notMem_right
      ((eq_of_codegree_eq_one hcod_ht he_hut hl.mem_edges_right (by simp)
          (by simp) hl.mem_right htf₂) ▸ by simp)
    have hc₁ : c ∈ ({u, t, z} : Finset V) :=
      hf₁_eq ▸ (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self c)).1
    have hc₂ : c ∈ f₂ := (mem_inter.mp (hl.inter_eq ▸ mem_singleton_self c)).2
    have hzf₂ : z ∈ f₂ := by
      simp only [mem_insert, mem_singleton] at hc₁
      rcases hc₁ with rfl | rfl | rfl
      · exact absurd hc₂ hl.notMem_right
      · exact absurd hc₂ ht_not_f₂
      · exact hc₂
    have hsub : ({h, z, v₁, v₂} : Finset V) ⊆ f₂ := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hl.mem_right
      · exact hzf₂
      · exact hv₁_f₂
      · exact hv₂_f₂
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hhz, hhv₁, hhv₂]),
      card_insert_of_notMem (by simp [hnot.1, hnot.2]), card_pair hv₁₂,
      G.edge_card f₂ hl.mem_edges_right] at hle
    omega
  rcases hzv with rfl | rfl
  · exact false_of_deg_four_double_neighbor_branch hsat hhu hht hhz hhv₂ hut hzu.symm huv₂
      hzt.symm hv₂t.symm hv₁₂ he₂G he_v₁ he_v₂ ht_edges hu_inc
  · have hswap : ({{h, u, t}, {h, u, v₁}, {h, u, z}, {u, t, z}} : Finset (Finset V)) =
        {{h, u, t}, {h, u, z}, {h, u, v₁}, {u, t, z}} :=
      congrArg (insert {h, u, t}) (insert_comm {h, u, v₁} {h, u, z} _)
    exact false_of_deg_four_double_neighbor_branch hsat hhu hht hhz hhv₁ hut hzu.symm huv₁
      hzt.symm hv₁t.symm hv₁₂.symm he₂G he_v₂ he_v₁ ht_edges (hswap ▸ hu_inc)

/-- No unsupported `4`-vertex `u ∉ bfR9' G l` is a double neighbor of a `1`-flat `2`-vertex
`t ≠ u`. -/
theorem not_degree_four_double_neighbor_oneFlat_two [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {u t : V}
    (hdu : G.degree u = 4) (huns : IsUnsupported G l u)
    (htd : G.degree t = 2) (htf : IsKFlat G l 1 t) (hut : u ≠ t)
    (huR9 : u ∉ bfR9' G l) :
    G.codegree {u, t} ≤ 1 :=
  not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4' hsat hdu huns htd htf hut
    (fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm))

end DegreeFourDoubleNeighbors

end Papers.arxiv_2202_07149

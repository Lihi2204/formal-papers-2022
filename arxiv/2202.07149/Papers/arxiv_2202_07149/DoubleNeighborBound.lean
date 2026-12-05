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

public import Papers.arxiv_2202_07149.FarNeighbors

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Cubic Bound on `1`-Flat `2`-Vertices Double-Neighboring Unsupported `5`-Vertices

Formalizes Lemma 6.6 of Section 6
(`arXiv:2202.07149`), establishing `#(garbageR9 G l) ≤ 60 * l ^ 3` whenever `G` is
`C_3^{(3)}`-saturated, `hubSet G l` is a good hub set, `9 ≤ l`, and `l ^ 3 ≤ |V|`.

## Main declarations

- `Papers.arxiv_2202_07149.card_garbageR9_le`: `#(garbageR9 G l) ≤ 60 * l ^ 3`.

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

-  (lines 1019–1159): `card_garbageR9_le`.

## Formalization Notes

Minor typographical slips in the proof of Lemma 6.6 (`arXiv:2202.07149`) corrected in the
formal proof:

- Line 1038: with `h ∈ g₁` and `v₁ ∈ g₂`, `u ∈ g₁ ∩ g₂` gives `g₁ = e₄ = {h, u, v₂}` and
  `g₂ = {v₁, u, a}` (rather than `g₂ = {h, u, a}`).
- Lines 1085–1091 (Case 2): using `3 ≤ d(hu)` directly yields a partner `vᵢ ∈ {v₁, v₂} \ {z'}` so
  that `{z, u, t}`, `{u, h, vᵢ}`, and `{h, z, z'}` form a loose `3`-cycle immediately, avoiding
  the `G₃` step (where line 1090 wrote `e₁₀` in place of `g₁`).
- Lines 1117 and 1131: `f₂ = {u, u₁, v₁}` should read `f₂ = {w, u₁, v₁}` (and `u₂ ∈ f₂ - f₁` at
  line 1129 should read `u₁ ∈ f₂ - f₁`).
- Lines 1138 and 1145: `e₁₀` in `e₁₄, e₁, e₁₀` should read `e₁₁ = {u, w, u₁}`, and `e₁` in
  `j₂, e₁, e₁₁` should read `e₂ = {z, u, t}`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Combinatorial, Neighborhood, and Saturation Helpers -/

section Helpers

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

private lemma not_six_cycle [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {x y z a b c : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hyz : y ≠ z) (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he1 : ({x, y, a} : Finset V) ∈ G.edges)
    (he2 : ({y, z, b} : Finset V) ∈ G.edges)
    (he3 : ({z, x, c} : Finset V) ∈ G.edges) : False := by
  refine hsat.not_embeds (looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨x, y, z, a, b, c, ?_,
    he1, he2, he3⟩)
  simp [List.pairwise_cons, hxy, hxz, hxa, hxb, hxc, hyz, hya, hyb, hyc, hza, hzb, hzc,
    hab, hac, hbc]

private def nhbdUnion [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (A : Finset V) :
    Finset V :=
  A.biUnion fun v ↦ openNhbd G {v}

private lemma mem_nhbdUnion_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {A : Finset V} {u : V} :
    u ∈ nhbdUnion G A ↔ ∃ v ∈ A, u ∈ openNhbd G {v} := by
  simp [nhbdUnion]

private lemma card_nhbdUnion_low_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) {A : Finset V} (hA : A ⊆ lowVertices G l) :
    #(nhbdUnion G A) ≤ 2 * l * #A := by
  calc #(A.biUnion fun v ↦ openNhbd G {v})
      ≤ ∑ v ∈ A, #(openNhbd G {v}) := card_biUnion_le
    _ ≤ ∑ v ∈ A, 2 * G.degree v := sum_le_sum fun v _ ↦ card_openNhbd_singleton_le G v
    _ ≤ ∑ _v ∈ A, 2 * l := sum_le_sum fun v hv ↦ by
        have hlt := mem_lowVertices_iff.mp (hA hv)
        omega
    _ = 2 * l * #A := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_filter_image_mem_le [DecidableEq V] {A S : Finset V} {f : V → V}
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    #(A.filter fun x ↦ f x ∈ S) ≤ #S := by
  have hinj' : Set.InjOn f (A.filter fun x ↦ f x ∈ S) := fun x hx y hy hxy ↦
    hinj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
  rw [← card_image_of_injOn hinj']
  refine card_le_card fun z hz ↦ ?_
  rcases mem_image.mp hz with ⟨x, hx, rfl⟩
  exact (mem_filter.mp hx).2

private lemma ne_of_low_nonLow [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {x h : V} (hxL : x ∈ lowVertices G l) (hhM : h ∈ nonLowVertices G l) : x ≠ h := fun hEq ↦
  disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hxL (hEq ▸ hhM)

private lemma mem_low_or_nonLow [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (x : V) : x ∈ lowVertices G l ∨ x ∈ nonLowVertices G l := by
  by_cases hx : G.degree x < l
  · exact Or.inl (mem_lowVertices_iff.mpr hx)
  · exact Or.inr (mem_nonLowVertices_iff.mpr (by omega))

private lemma mem_lowVertices_of_unsupported_edge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u h x : V} (hunu : IsUnsupported G l u)
    (hhM : h ∈ nonLowVertices G l) (hxh : x ≠ h) (he : ({h, u, x} : Finset V) ∈ G.edges) :
    x ∈ lowVertices G l := by
  refine (mem_low_or_nonLow G l x).resolve_right fun hxM ↦ ?_
  have hle := hunu.card_inter_nonLowVertices_le_one he (by simp)
  have h2 : 1 < #(insert h (insert u ({x} : Finset V)) ∩ nonLowVertices G l) :=
    one_lt_card.mpr ⟨x, mem_inter.mpr ⟨by simp, hxM⟩, h, mem_inter.mpr ⟨by simp, hhM⟩, hxh⟩
  omega

private lemma exists_two_other_hu_partners [DecidableEq V]
    {G : UniformHypergraph 3 V} {h u t : V}
    (hhu : h ≠ u) (he₁ : ({h, u, t} : Finset V) ∈ G.edges)
    (hcod : 3 ≤ G.codegree {h, u}) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ v₁ ≠ h ∧ v₁ ≠ u ∧ v₁ ≠ t ∧
      v₂ ≠ h ∧ v₂ ≠ u ∧ v₂ ≠ t ∧
      ({h, u, v₁} : Finset V) ∈ G.edges ∧ ({h, u, v₂} : Finset V) ∈ G.edges := by
  rw [codegree_def] at hcod
  have he₁_mem : ({h, u, t} : Finset V) ∈ G.edges.filter ({h, u} ⊆ ·) :=
    mem_filter.mpr ⟨he₁, by simp [insert_subset_iff]⟩
  have hcard : 1 < #((G.edges.filter ({h, u} ⊆ ·)).erase {h, u, t}) := by
    rw [card_erase_of_mem he₁_mem]
    omega
  rcases one_lt_card.mp hcard with ⟨g₁, hg₁, g₂, hg₂, hgne⟩
  rcases mem_erase.mp hg₁ with ⟨hg₁_ne, hg₁_f⟩
  rcases mem_erase.mp hg₂ with ⟨hg₂_ne, hg₂_f⟩
  rcases mem_filter.mp hg₁_f with ⟨hg₁G, hg₁_sub⟩
  rcases mem_filter.mp hg₂_f with ⟨hg₂G, hg₂_sub⟩
  rcases exists_third_of_mem_edges hg₁G (hg₁_sub (by simp)) (hg₁_sub (by simp)) hhu with
    ⟨v₁, hv₁h, hv₁u, rfl⟩
  rcases exists_third_of_mem_edges hg₂G (hg₂_sub (by simp)) (hg₂_sub (by simp)) hhu with
    ⟨v₂, hv₂h, hv₂u, rfl⟩
  have hv₁t : v₁ ≠ t := fun hEq ↦ hg₁_ne (by simp [hEq])
  have hv₂t : v₂ ≠ t := fun hEq ↦ hg₂_ne (by simp [hEq])
  have hv₁₂ : v₁ ≠ v₂ := fun hEq ↦ hgne (by simp [hEq])
  exact ⟨v₁, v₂, hv₁₂, hv₁h, hv₁u, hv₁t, hv₂h, hv₂u, hv₂t, hg₁G, hg₂G⟩

private lemma card_triple_le [DecidableEq V] (a b c : V) : #({a, b, c} : Finset V) ≤ 3 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)

private lemma card_quad_le [DecidableEq V] (a b c d : V) : #({a, b, c, d} : Finset V) ≤ 4 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_triple_le b c d) 1)

private lemma ne_triple_of_notMem_first [DecidableEq V] (a b c x y z : V)
    (ha : a ∉ ({x, y, z} : Finset V)) : ({a, b, c} : Finset V) ≠ {x, y, z} :=
  fun hEq ↦ ha (hEq ▸ by simp)

private lemma ne_triple_third [DecidableEq V] (a b c d : V)
    (hd : d ∉ ({a, b, c} : Finset V)) : ({a, b, c} : Finset V) ≠ {a, b, d} :=
  fun hEq ↦ hd (hEq.symm ▸ by simp)

private lemma exists_common_non_h_neighbor_of_badPairs [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3)) {h u₀ u' : V}
    (hbad₀ : IsBadPair G u₀ h) (hbad' : IsBadPair G u' h)
    (hnot_closed : u' ∉ closedNhbd G {u₀}) :
    ∃ c : V, (∃ f₁ ∈ G.edges, u₀ ∈ f₁ ∧ c ∈ f₁ ∧ h ∉ f₁ ∧ c ≠ u₀) ∧
      (∃ f₂ ∈ G.edges, u' ∈ f₂ ∧ c ∈ f₂ ∧ h ∉ f₂ ∧ c ≠ u') := by
  have hne : u₀ ≠ u' := fun hEq ↦
    hnot_closed (mem_closedNhbd_iff.mpr (Or.inl (mem_singleton.mpr hEq.symm)))
  have hu₀h : u₀ ≠ h := (isBadPair_iff.mp hbad₀).1
  have hu'h : u' ≠ h := (isBadPair_iff.mp hbad').1
  have hnot_edge : ({u₀, u', h} : Finset V) ∉ G.edges := fun hm ↦
    hnot_closed (mem_closedNhbd_iff.mpr
      (Or.inr ⟨{u₀, u', h}, hm, by simp, u₀, mem_inter.mpr ⟨by simp, by simp⟩⟩))
  rcases exists_isLink_of_notMem hsat hne hu₀h hu'h hnot_edge with
    ⟨f₁, f₂, c, hlnk, hh1, hh2⟩ | ⟨f₁, f₂, c, hlnk, _, _⟩ | ⟨f₁, f₂, c, hlnk, _, _⟩
  · have hc1 : c ∈ f₁ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self c)).1
    have hc2 : c ∈ f₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self c)).2
    have hcu₀ : c ≠ u₀ := fun hEq ↦ hlnk.notMem_right (hEq ▸ hc2)
    have hcu' : c ≠ u' := fun hEq ↦ hlnk.notMem_left (hEq ▸ hc1)
    exact ⟨c, ⟨f₁, hlnk.mem_edges_left, hlnk.mem_left, hc1, hh1, hcu₀⟩,
      ⟨f₂, hlnk.mem_edges_right, hlnk.mem_right, hc2, hh2, hcu'⟩⟩
  · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, c, hlnk⟩) (isBadPair_iff.mp hbad₀).2
  · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, c, hlnk⟩) (isBadPair_iff.mp hbad').2

end Helpers

/-! ### 2. Canonical Unpacking of `R₉` Configurations Attached to a Hub `h` -/

section R9Configurations

variable {V : Type*}

private structure R9Config [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (h t u z : V) : Prop where
  hhM : h ∈ nonLowVertices G l
  htL : t ∈ lowVertices G l
  huL : u ∈ lowVertices G l
  hzL : z ∈ lowVertices G l
  htR8 : t ∉ bfR8' G l
  hdt : G.degree t = 2
  hft : IsKFlat G l 1 t
  hdu : G.degree u = 5
  hunu : IsUnsupported G l u
  hht : h ≠ t
  hhu : h ≠ u
  hhz : h ≠ z
  hut : u ≠ t
  huz : u ≠ z
  hzt : z ≠ t
  he₁ : ({h, u, t} : Finset V) ∈ G.edges
  he₂ : ({z, u, t} : Finset V) ∈ G.edges
  ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = {z, u, t}
  hcod_hu : 3 ≤ G.codegree {h, u}

private lemma bfR1'_subset_bfR8'_chain [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : bfR1' G l ⊆ bfR8' G l :=
  (bfR1'_subset_bfR2' G l).trans <| (bfR2'_subset_bfR3' G l).trans <|
    (bfR3'_subset_bfR4' G l).trans <| (bfR4'_subset_bfR5' G l).trans <|
    (bfR5'_subset_bfR6' G l).trans <| (bfR6'_subset_bfR7' G l).trans (bfR7'_subset_bfR8' G l)

private lemma exists_r9Config_of_mem_garbageR9 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {t : V} (ht : t ∈ garbageR9 G l) :
    ∃ h ∈ hubSet G l, h ∈ openNhbd G {t} ∧
      (∀ h' ∈ nonLowVertices G l, h' ∈ openNhbd G {t} → h' = h) ∧
      ∃ u z : V, R9Config G l h t u z := by
  rcases mem_garbageR9_iff.mp ht with
    ⟨htL, htR8, hdt, hft, u, huL, _, hut, hdu, hunu, hcod_tu⟩
  have hcod_ut : G.codegree {u, t} = G.degree t := by
    have hle := codegree_pair_le_degree_right G u t
    rw [codegree_comm] at hcod_tu
    omega
  have hu_in_all : ∀ g ∈ G.edges, t ∈ g → u ∈ g :=
    fun g hg htg ↦ mem_of_codegree_eq_degree hcod_ut hg htg
  rcases hft.exists_unique_nonLow_of_one with
    ⟨h, hhM, hhNt, huniq, _, hotherL, e₁, he₁_inc, w, _, he₁_eq, hother_sub⟩
  have htR1 : t ∉ garbageR1 G l := fun hm ↦
    htR8 (bfR1'_subset_bfR8'_chain G l (bfR1_subset_bfR1' G hl (garbageR1_subset_bfR1 G l hm)))
  have hhHub : h ∈ hubSet G l :=
    mem_hubSet_of_notMem_garbageR1 hhub hl hn (by omega) htR1 hotherL
  have hht : h ≠ t := (ne_of_low_nonLow htL hhM).symm
  have hhu : h ≠ u := (ne_of_low_nonLow huL hhM).symm
  rcases mem_incEdges_iff.mp he₁_inc with ⟨he₁G, hte₁⟩
  have hue₁ : u ∈ e₁ := hu_in_all e₁ he₁G hte₁
  have huw : u = w := by
    rw [he₁_eq] at hue₁
    simpa [hhu.symm, hut] using hue₁
  subst w
  have he₁_hut : ({h, u, t} : Finset V) ∈ G.edges := edge_132 (he₁_eq ▸ he₁G)
  have he₁_hut_eq : e₁ = {h, u, t} := he₁_eq.trans (triple_132 h t u)
  have hcard_sdiff : #(G.incEdges t \ {{h, u, t}}) = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (he₁_hut_eq ▸ he₁_inc)),
      ← degree_def, hdt, card_singleton]
  rcases card_eq_one.mp hcard_sdiff with ⟨e₂, he₂_s⟩
  have he₂_mem : e₂ ∈ G.incEdges t \ {{h, u, t}} := he₂_s ▸ mem_singleton_self e₂
  rcases mem_sdiff.mp he₂_mem with ⟨he₂_inc, he₂_ne_s⟩
  have he₂_ne : e₂ ≠ {h, u, t} := mem_singleton.not.mp he₂_ne_s
  rcases mem_incEdges_iff.mp he₂_inc with ⟨he₂G, hte₂⟩
  have hue₂ : u ∈ e₂ := hu_in_all e₂ he₂G hte₂
  rcases exists_third_of_mem_edges he₂G hue₂ hte₂ hut with ⟨z, hzu, hzt, rfl⟩
  have he₂_subL : ({u, t, z} : Finset V) ⊆ lowVertices G l :=
    hother_sub _ he₂_inc (he₁_hut_eq ▸ he₂_ne)
  have hzL : z ∈ lowVertices G l := he₂_subL (by simp)
  have hhz : h ≠ z := (ne_of_low_nonLow hzL hhM).symm
  have he₂_zut : ({z, u, t} : Finset V) ∈ G.edges := edge_312 he₂G
  have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {h, u, t} ∨ g = {z, u, t} := by
    intro g hg htg
    by_cases hg1 : g = {h, u, t}
    · exact Or.inl hg1
    · have hgm : g ∈ G.incEdges t \ {{h, u, t}} :=
        mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hg, htg⟩, mem_singleton.not.mpr hg1⟩
      rw [he₂_s, mem_singleton] at hgm
      exact Or.inr (hgm.trans (triple_312 u t z))
  have hcod_hu : 3 ≤ G.codegree {h, u} :=
    codegree_ge_three_of_ml2_oneFlat hsat hhM huL hut he₁_hut hdt hft htR8
  exact ⟨h, hhHub, hhNt, huniq, u, z,
    ⟨hhM, htL, huL, hzL, htR8, hdt, hft, hdu, hunu, hht, hhu, hhz, hut, hzu.symm, hzt,
      he₁_hut, he₂_zut, ht_edges, hcod_hu⟩⟩

private lemma r9Config_eq_t_of_eq_u [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {h₁ t₁ u₁ z₁ h₂ t₂ u₂ z₂ : V}
    (cfg₁ : R9Config G l h₁ t₁ u₁ z₁) (cfg₂ : R9Config G l h₂ t₂ u₂ z₂) (hu : u₁ = u₂) :
    t₁ = t₂ := by
  subst u₂
  have hcod₁ : G.codegree {u₁, t₁} = 2 := by
    have hle := codegree_pair_le_degree_right G u₁ t₁
    have hdt₁ := cfg₁.hdt
    have hge := two_le_codegree_of_two_edges (u := u₁) (v := t₁) cfg₁.he₁ cfg₁.he₂
      (ne_triple_of_notMem_first h₁ u₁ t₁ z₁ u₁ t₁ (by simp [cfg₁.hhz, cfg₁.hhu, cfg₁.hht]))
      (by simp) (by simp) (by simp) (by simp)
    omega
  have hcod₂ : G.codegree {u₁, t₂} = 2 := by
    have hle := codegree_pair_le_degree_right G u₁ t₂
    have hdt₂ := cfg₂.hdt
    have hge := two_le_codegree_of_two_edges (u := u₁) (v := t₂) cfg₂.he₁ cfg₂.he₂
      (ne_triple_of_notMem_first h₂ u₁ t₂ z₂ u₁ t₂ (by simp [cfg₂.hhz, cfg₂.hhu, cfg₂.hht]))
      (by simp) (by simp) (by simp) (by simp)
    omega
  exact eq_of_degree_two_codegree_two hsat cfg₁.hut cfg₂.hut cfg₁.hdt hcod₁ cfg₂.hdt hcod₂

private noncomputable def r9ForHub [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (h : V) : Finset V :=
  (garbageR9 G l).filter (h ∈ openNhbd G {·})

private lemma exists_r9Config_of_mem_r9ForHub [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h t : V} (hhM : h ∈ nonLowVertices G l) (ht : t ∈ r9ForHub G l h) :
    ∃ u z : V, R9Config G l h t u z := by
  rcases mem_filter.mp ht with ⟨htR9, hhNt⟩
  rcases exists_r9Config_of_mem_garbageR9 hsat hhub hl hn htR9 with
    ⟨h₀, _, _, huniq, u, z, cfg⟩
  have hh_eq : h = h₀ := huniq h hhM hhNt
  subst h₀
  exact ⟨u, z, cfg⟩

private noncomputable def uOf [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (h t : V) : V := by
  classical
  exact if hex : ∃ u z : V, R9Config G l h t u z then Classical.choose hex else t

private noncomputable def zOf [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (h t : V) : V := by
  classical
  exact if hex : ∃ u z : V, R9Config G l h t u z then
    Classical.choose (Classical.choose_spec hex) else t

private lemma r9Config_of_mem_r9ForHub [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h t : V} (hhM : h ∈ nonLowVertices G l) (ht : t ∈ r9ForHub G l h) :
    R9Config G l h t (uOf G l h t) (zOf G l h t) := by
  classical
  have hex := exists_r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht
  simp only [uOf, zOf, hex, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec hex)

end R9Configurations

/-! ### 3. Case 2 (`{h, u, z} ∉ G.edges` and `z ∈ N(h)`) Is Empty -/

section Case2

variable {V : Type*}

private lemma case2_impossible [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h t u z : V} (cfg : R9Config G l h t u z)
    (hnot_huz : ({h, u, z} : Finset V) ∉ G.edges) (hzNh : z ∈ openNhbd G {h}) : False := by
  rcases mem_openNhbd_singleton_iff.mp hzNh with ⟨_, e₉, he₉G, hze₉, hhe₉⟩
  rcases exists_third_of_mem_edges he₉G hhe₉ hze₉ cfg.hhz with ⟨z', hz'h, hz'z, rfl⟩
  have hz'u : z' ≠ u := fun hEq ↦ hnot_huz (edge_132 (hEq ▸ he₉G))
  have hz't : z' ≠ t := fun hEq ↦ by
    rcases cfg.ht_edges _ (hEq ▸ he₉G) (by simp) with hEq1 | hEq2
    · have hz_in : z ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
      simp [cfg.hhz.symm, cfg.huz.symm, cfg.hzt] at hz_in
    · have hh_in : h ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
      simp [cfg.hhz, cfg.hhu, cfg.hht] at hh_in
  rcases exists_two_other_hu_partners cfg.hhu cfg.he₁ cfg.hcod_hu with
    ⟨v₁, v₂, hv₁₂, hv₁h, hv₁u, hv₁t, hv₂h, hv₂u, hv₂t, he₃, he₄⟩
  have hv₁z : v₁ ≠ z := fun hEq ↦ hnot_huz (hEq ▸ he₃)
  have hv₂z : v₂ ≠ z := fun hEq ↦ hnot_huz (hEq ▸ he₄)
  by_cases hv₁z' : v₁ = z'
  · subst z'
    exact not_six_cycle hsat cfg.huz.symm cfg.hhz.symm cfg.hzt hv₂z.symm hv₁z.symm
      cfg.hhu.symm cfg.hut hv₂u.symm hv₁u.symm cfg.hht hv₂h.symm hv₁h.symm
      hv₂t.symm hv₁t.symm hv₁₂.symm cfg.he₂ (edge_213 he₄) he₉G
  · exact not_six_cycle hsat cfg.huz.symm cfg.hhz.symm cfg.hzt hv₁z.symm hz'z.symm
      cfg.hhu.symm cfg.hut hv₁u.symm hz'u.symm cfg.hht hv₁h.symm hz'h.symm
      hv₁t.symm hz't.symm hv₁z' cfg.he₂ (edge_213 he₃) he₉G

end Case2

/-! ### 4. Case 1 (`{h, u, z} ∈ G.edges`): Linear Bound `#C₁ ≤ 8 * l + 13` -/

section Case1

variable {V : Type*}

private structure C1Config [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (h t u z a b : V) : Prop where
  cfg : R9Config G l h t u z
  he₃ : ({h, u, z} : Finset V) ∈ G.edges
  haL : a ∈ lowVertices G l
  hah : a ≠ h
  hau : a ≠ u
  hat : a ≠ t
  haz : a ≠ z
  hbh : b ≠ h
  hbu : b ≠ u
  hbt : b ≠ t
  hbz : b ≠ z
  hab : a ≠ b
  hg₁ : ({h, u, a} : Finset V) ∈ G.edges
  hg₂ : ({z, u, b} : Finset V) ∈ G.edges
  hu_edges : ∀ f ∈ G.edges, u ∈ f →
    f = {h, u, t} ∨ f = {z, u, t} ∨ f = {h, u, z} ∨ f = {h, u, a} ∨ f = {z, u, b}

private lemma exists_c1Config [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h t u z : V} (cfg : R9Config G l h t u z)
    (he₃ : ({h, u, z} : Finset V) ∈ G.edges) :
    ∃ a b : V, C1Config G l h t u z a b := by
  have hnot_hzt : ({h, z, t} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases cfg.ht_edges _ hm (by simp) with hEq1 | hEq2
    · have hz_in : z ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
      simp [cfg.hhz.symm, cfg.huz.symm, cfg.hzt] at hz_in
    · have hh_in : h ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
      simp [cfg.hhz, cfg.hhu, cfg.hht] at hh_in
  rcases exists_isLink_avoiding_of_two_inter_incident hsat cfg.hhz cfg.hht cfg.hzt hnot_hzt
      (fun g hg htg ↦ by
        rcases cfg.ht_edges g hg htg with rfl | rfl
        · exact one_lt_card.mpr ⟨h, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, cfg.hht⟩
        · exact one_lt_card.mpr ⟨z, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, cfg.hzt⟩) with
    ⟨g₁, g₂, c, hlnk, ht1, ht2⟩
  have hu_mem := hlnk.mem_union_of_not_embeds hsat.not_embeds (edge_132 he₃)
  have hug₂ : u ∈ g₂ := by
    by_contra hu_not2
    have hug₁ : u ∈ g₁ := (mem_union.mp hu_mem).resolve_right hu_not2
    have hlnk_uz : IsLink G u z g₁ g₂ c :=
      isLink_iff.mpr ⟨cfg.huz, hlnk.mem_edges_left, hlnk.mem_edges_right, hug₁, hu_not2,
        hlnk.mem_right, hlnk.notMem_left, hlnk.inter_eq⟩
    exact hsat.not_embeds (hlnk_uz.embeds_looseCycle_of_edge (edge_213 cfg.he₂)
      (by simp [mem_union, ht1, ht2]))
  have hug₁ : u ∈ g₁ := by
    by_contra hu_not1
    have hlnk_hu : IsLink G h u g₁ g₂ c :=
      isLink_iff.mpr ⟨cfg.hhu, hlnk.mem_edges_left, hlnk.mem_edges_right, hlnk.mem_left,
        hlnk.notMem_right, hug₂, hu_not1, hlnk.inter_eq⟩
    exact hsat.not_embeds (hlnk_hu.embeds_looseCycle_of_edge cfg.he₁
      (by simp [mem_union, ht1, ht2]))
  have huc : u = c := mem_singleton.mp (hlnk.inter_eq ▸ mem_inter.mpr ⟨hug₁, hug₂⟩)
  subst c
  rcases exists_third_of_mem_edges hlnk.mem_edges_left hlnk.mem_left hug₁ cfg.hhu with
    ⟨a, hah, hau, hg₁_eq⟩
  rcases exists_third_of_mem_edges hlnk.mem_edges_right hlnk.mem_right hug₂ cfg.huz.symm with
    ⟨b, hbz, hbu, hg₂_eq⟩
  have hat : a ≠ t := fun hEq ↦ ht1 (hg₁_eq ▸ by simp [hEq])
  have haz : a ≠ z := fun hEq ↦ hlnk.notMem_left (hg₁_eq ▸ by simp [hEq])
  have hbt : b ≠ t := fun hEq ↦ ht2 (hg₂_eq ▸ by simp [hEq])
  have hbh : b ≠ h := fun hEq ↦ hlnk.notMem_right (hg₂_eq ▸ by simp [hEq])
  have hab : a ≠ b := fun hEq ↦ hau <| mem_singleton.mp <| hlnk.inter_eq ▸
    mem_inter.mpr ⟨hg₁_eq ▸ by simp, hg₂_eq ▸ by simp [hEq]⟩
  have hg₁G : ({h, u, a} : Finset V) ∈ G.edges := hg₁_eq ▸ hlnk.mem_edges_left
  have hg₂G : ({z, u, b} : Finset V) ∈ G.edges := hg₂_eq ▸ hlnk.mem_edges_right
  have haL : a ∈ lowVertices G l :=
    mem_lowVertices_of_unsupported_edge cfg.hunu cfg.hhM hah hg₁G
  let S : Finset (Finset V) := {{h, u, t}, {z, u, t}, {h, u, z}, {h, u, a}, {z, u, b}}
  have hS_sub : S ⊆ G.incEdges u := by
    intro f hf
    simp only [S, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact mem_incEdges_iff.mpr ⟨cfg.he₁, by simp⟩
    · exact mem_incEdges_iff.mpr ⟨cfg.he₂, by simp⟩
    · exact mem_incEdges_iff.mpr ⟨he₃, by simp⟩
    · exact mem_incEdges_iff.mpr ⟨hg₁G, by simp⟩
    · exact mem_incEdges_iff.mpr ⟨hg₂G, by simp⟩
  have he12 := ne_triple_of_notMem_first h u t z u t (by simp [cfg.hhz, cfg.hhu, cfg.hht])
  have he13 := ne_triple_third h u t z (by simp [cfg.hhz.symm, cfg.huz.symm, cfg.hzt])
  have he14 := ne_triple_third h u t a (by simp [hah, hau, hat])
  have he15 := ne_triple_of_notMem_first h u t z u b (by simp [cfg.hhz, cfg.hhu, hbh.symm])
  have he23 := (ne_triple_of_notMem_first h u z z u t (by simp [cfg.hhz, cfg.hhu, cfg.hht])).symm
  have he24 := (ne_triple_of_notMem_first h u a z u t (by simp [cfg.hhz, cfg.hhu, cfg.hht])).symm
  have he25 := ne_triple_third z u t b (by simp [hbz, hbu, hbt])
  have he34 := ne_triple_third h u z a (by simp [hah, hau, haz])
  have he35 := ne_triple_of_notMem_first h u z z u b (by simp [cfg.hhz, cfg.hhu, hbh.symm])
  have he45 := ne_triple_of_notMem_first h u a z u b (by simp [cfg.hhz, cfg.hhu, hbh.symm])
  have hS_card : #S = G.degree u := by
    dsimp only [S]
    rw [card_insert_of_notMem (by simp [he12, he13, he14, he15]),
      card_insert_of_notMem (by simp [he23, he24, he25]),
      card_insert_of_notMem (by simp [he34, he35]),
      card_pair he45, cfg.hdu]
  have hinc_eq := incEdges_eq_of_subset_card hS_sub hS_card
  exact ⟨a, b, ⟨cfg, he₃, haL, hah, hau, hat, haz, hbh, hbu, hbt, hbz, hab, hg₁G, hg₂G,
    fun f hfG huf ↦ by
      have hfm : f ∈ S := hinc_eq ▸ mem_incEdges_iff.mpr ⟨hfG, huf⟩
      simpa [S] using hfm⟩⟩

private lemma c1Config_isBadPair [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h t u z a b : V} (c1 : C1Config G l h t u z a b) :
    IsBadPair G u h := by
  refine isBadPair_iff.mpr ⟨c1.cfg.hhu.symm, fun hgood ↦ ?_⟩
  rcases isGoodPair_iff.mp hgood with ⟨f₁, f₂, q, hlnk⟩
  have ht_mem := hlnk.mem_union_of_not_embeds hsat.not_embeds (edge_213 c1.cfg.he₁)
  have ha_mem := hlnk.mem_union_of_not_embeds hsat.not_embeds (edge_213 c1.hg₁)
  have ht_not2 : t ∉ f₂ := fun ht2 ↦ by
    rcases c1.cfg.ht_edges f₂ hlnk.mem_edges_right ht2 with hEq1 | hEq2
    · exact hlnk.notMem_right (hEq1 ▸ by simp)
    · have hh_in : h ∈ ({z, u, t} : Finset V) := hEq2 ▸ hlnk.mem_right
      simp [c1.cfg.hhz, c1.cfg.hhu, c1.cfg.hht] at hh_in
  have htf₁ : t ∈ f₁ := (mem_union.mp ht_mem).resolve_right ht_not2
  have hf₁_eq : f₁ = {z, u, t} := by
    rcases c1.hu_edges f₁ hlnk.mem_edges_left hlnk.mem_left with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp : h ∈ ({h, u, t} : Finset V)) hlnk.notMem_left
    · rfl
    · exact absurd (by simp : h ∈ ({h, u, z} : Finset V)) hlnk.notMem_left
    · exact absurd (by simp : h ∈ ({h, u, a} : Finset V)) hlnk.notMem_left
    · exfalso
      simp [c1.cfg.hzt.symm, c1.cfg.hut.symm, c1.hbt.symm] at htf₁
  have haf₂ : a ∈ f₂ := (mem_union.mp ha_mem).resolve_left fun ha1 ↦ by
    rw [hf₁_eq] at ha1
    simp [c1.haz, c1.hau, c1.hat] at ha1
  have hq1 : q ∈ ({z, u, t} : Finset V) :=
    hf₁_eq ▸ (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ f₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
  have hqu : q ≠ u := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
  have hqt : q ≠ t := fun hEq ↦ ht_not2 (hEq ▸ hq2)
  have hqz : q = z := by simpa [hqu, hqt] using hq1
  subst q
  have hf₂_eq : f₂ = {h, z, a} :=
    edge_eq_of_mem_three hlnk.mem_edges_right hlnk.mem_right hq2 haf₂
      c1.cfg.hhz c1.hah.symm c1.haz.symm
  exact not_six_cycle hsat c1.cfg.huz.symm c1.cfg.hhz.symm c1.hbz.symm c1.cfg.hzt c1.haz.symm
    c1.cfg.hhu.symm c1.hbu.symm c1.cfg.hut c1.hau.symm c1.hbh.symm c1.cfg.hht c1.hah.symm
    c1.hbt c1.hab.symm c1.hat.symm c1.hg₂ (edge_213 c1.cfg.he₁) (hf₂_eq ▸ hlnk.mem_edges_right)

private lemma c1Config_b_mem_openNhbd [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {h t u z a b : V}
    (c1 : C1Config G l h t u z a b) : b ∈ openNhbd G {h} := by
  by_contra hbNh
  have hza_contra : ∀ f₂ ∈ G.edges, z ∈ f₂ → a ∈ f₂ → h ∉ f₂ → u ∉ f₂ → t ∉ f₂ → False := by
    intro f₂ hf₂ hzf₂ haf₂ hhf₂ huf₂ htf₂
    rcases exists_third_of_mem_edges hf₂ hzf₂ haf₂ c1.haz.symm with ⟨v₅, hv₅z, hv₅a, rfl⟩
    have hv₅h : v₅ ≠ h := fun hEq ↦ hhf₂ (by simp [hEq])
    have hv₅u : v₅ ≠ u := fun hEq ↦ huf₂ (by simp [hEq])
    have hv₅t : v₅ ≠ t := fun hEq ↦ htf₂ (by simp [hEq])
    exact not_six_cycle hsat c1.haz.symm c1.cfg.huz.symm hv₅z.symm c1.cfg.hhz.symm c1.cfg.hzt
      c1.hau hv₅a.symm c1.hah c1.hat hv₅u.symm c1.cfg.hhu.symm c1.cfg.hut
      hv₅h hv₅t c1.cfg.hht hf₂ (edge_321 c1.hg₁) (edge_213 c1.cfg.he₂)
  have hnot_tha : ({t, h, a} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases c1.cfg.ht_edges _ hm (by simp) with hEq1 | hEq2
    · have ha_in : a ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
      simp [c1.hah, c1.hau, c1.hat] at ha_in
    · have hh_in : h ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
      simp [c1.cfg.hhz, c1.cfg.hhu, c1.cfg.hht] at hh_in
  rcases exists_isLink_of_notMem hsat c1.cfg.hht.symm c1.hat.symm c1.hah.symm hnot_tha with
    ⟨f₁, f₂, q, hlnk, ha1, ha2⟩ | ⟨f₁, f₂, q, hlnk, hh1, hh2⟩ | ⟨f₁, f₂, q, hlnk, ht1, ht2⟩
  · have hf₁_eq : f₁ = {z, u, t} :=
      (c1.cfg.ht_edges f₁ hlnk.mem_edges_left hlnk.mem_left).resolve_left fun hEq ↦
        hlnk.notMem_left (hEq ▸ by simp)
    have hq1 : q ∈ ({z, u, t} : Finset V) :=
      hf₁_eq ▸ (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
    have hq2 : q ∈ f₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
    have hqt : q ≠ t := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
    have hqu : q ≠ u := fun hEq ↦ by
      have huf₂ : u ∈ f₂ := hEq ▸ hq2
      rcases c1.hu_edges f₂ hlnk.mem_edges_right huf₂ with hE | hE | hE | hE | hE
      · exact hlnk.notMem_right (hE ▸ by simp)
      · have hh_in : h ∈ ({z, u, t} : Finset V) := hE ▸ hlnk.mem_right
        simp [c1.cfg.hhz, c1.cfg.hhu, c1.cfg.hht] at hh_in
      · have hz_int : z ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hf₁_eq ▸ by simp, hE ▸ by simp⟩
        rw [hlnk.inter_eq, hEq, mem_singleton] at hz_int
        exact c1.cfg.huz.symm hz_int
      · exact ha2 (hE ▸ by simp)
      · have hh_in : h ∈ ({z, u, b} : Finset V) := hE ▸ hlnk.mem_right
        simp [c1.cfg.hhz, c1.cfg.hhu, c1.hbh.symm] at hh_in
    have hqz : q = z := by simpa [hqu, hqt] using hq1
    subst q
    have hu_not2 : u ∉ f₂ := fun hu2 ↦ c1.cfg.huz <| mem_singleton.mp <|
      hlnk.inter_eq ▸ mem_inter.mpr ⟨hf₁_eq ▸ by simp, hu2⟩
    rcases exists_third_of_mem_edges hlnk.mem_edges_right hlnk.mem_right hq2 c1.cfg.hhz with
      ⟨v₅, hv₅h, hv₅z, hf₂_eq⟩
    have hv₅u : v₅ ≠ u := fun hEq ↦ hu_not2 (hf₂_eq ▸ by simp [hEq])
    have hv₅t : v₅ ≠ t := fun hEq ↦ hlnk.notMem_right (hf₂_eq ▸ by simp [hEq])
    have hv₅b : v₅ ≠ b := fun hEq ↦ hbNh <| mem_openNhbd_singleton_iff.mpr
      ⟨c1.hbh, f₂, hlnk.mem_edges_right, hf₂_eq ▸ by simp [hEq], hlnk.mem_right⟩
    exact not_six_cycle hsat c1.cfg.huz.symm c1.cfg.hhz.symm c1.hbz.symm c1.cfg.hzt hv₅z.symm
      c1.cfg.hhu.symm c1.hbu.symm c1.cfg.hut hv₅u.symm c1.hbh.symm c1.cfg.hht hv₅h.symm
      c1.hbt hv₅b.symm hv₅t.symm c1.hg₂ (edge_213 c1.cfg.he₁) (hf₂_eq ▸ hlnk.mem_edges_right)
  · have hf₁_eq : f₁ = {z, u, t} :=
      (c1.cfg.ht_edges f₁ hlnk.mem_edges_left hlnk.mem_left).resolve_left fun hEq ↦
        hh1 (hEq ▸ by simp)
    have hq1 : q ∈ ({z, u, t} : Finset V) :=
      hf₁_eq ▸ (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
    have hq2 : q ∈ f₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
    have hqt : q ≠ t := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
    have hqu : q ≠ u := fun hEq ↦ by
      have huf₂ : u ∈ f₂ := hEq ▸ hq2
      rcases c1.hu_edges f₂ hlnk.mem_edges_right huf₂ with hE | hE | hE | hE | hE
      · exact hh2 (hE ▸ by simp)
      · exact hlnk.notMem_right (hE ▸ by simp)
      · exact hh2 (hE ▸ by simp)
      · exact hh2 (hE ▸ by simp)
      · have ha_in : a ∈ ({z, u, b} : Finset V) := hE ▸ hlnk.mem_right
        simp [c1.haz, c1.hau, c1.hab] at ha_in
    have hqz : q = z := by simpa [hqu, hqt] using hq1
    subst q
    have hu_not2 : u ∉ f₂ := fun hu2 ↦ c1.cfg.huz <| mem_singleton.mp <|
      hlnk.inter_eq ▸ mem_inter.mpr ⟨hf₁_eq ▸ by simp, hu2⟩
    exact hza_contra f₂ hlnk.mem_edges_right hq2 hlnk.mem_right hh2 hu_not2 hlnk.notMem_right
  · have hu_mem := hlnk.mem_union_of_not_embeds hsat.not_embeds (edge_132 c1.hg₁)
    have hu_not2 : u ∉ f₂ := fun hu2 ↦ by
      rcases c1.hu_edges f₂ hlnk.mem_edges_right hu2 with hE | hE | hE | hE | hE
      · exact hlnk.notMem_right (hE ▸ by simp)
      · have ha_in : a ∈ ({z, u, t} : Finset V) := hE ▸ hlnk.mem_right
        simp [c1.haz, c1.hau, c1.hat] at ha_in
      · exact hlnk.notMem_right (hE ▸ by simp)
      · exact hlnk.notMem_right (hE ▸ by simp)
      · have ha_in : a ∈ ({z, u, b} : Finset V) := hE ▸ hlnk.mem_right
        simp [c1.haz, c1.hau, c1.hab] at ha_in
    have huf₁ : u ∈ f₁ := (mem_union.mp hu_mem).resolve_right hu_not2
    have hf₁_eq : f₁ = {h, u, z} := by
      rcases c1.hu_edges f₁ hlnk.mem_edges_left huf₁ with hE | hE | hE | hE | hE
      · exact absurd (hE ▸ by simp : t ∈ f₁) ht1
      · have hh_in : h ∈ ({z, u, t} : Finset V) := hE ▸ hlnk.mem_left
        simp [c1.cfg.hhz, c1.cfg.hhu, c1.cfg.hht] at hh_in
      · exact hE
      · exact absurd (hE ▸ by simp : a ∈ f₁) hlnk.notMem_left
      · have hh_in : h ∈ ({z, u, b} : Finset V) := hE ▸ hlnk.mem_left
        simp [c1.cfg.hhz, c1.cfg.hhu, c1.hbh.symm] at hh_in
    have hq1 : q ∈ ({h, u, z} : Finset V) :=
      hf₁_eq ▸ (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
    have hq2 : q ∈ f₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
    have hqh : q ≠ h := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
    have hqu : q ≠ u := fun hEq ↦ hu_not2 (hEq ▸ hq2)
    have hqz : q = z := by simpa [hqh, hqu] using hq1
    subst q
    exact hza_contra f₂ hlnk.mem_edges_right hq2 hlnk.mem_right hlnk.notMem_right hu_not2 ht2

private noncomputable def c1Set [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (h : V) : Finset V :=
  (r9ForHub G l h).filter fun t ↦ ({h, uOf G l h t, zOf G l h t} : Finset V) ∈ G.edges

private lemma card_c1Set_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h : V} (hhM : h ∈ nonLowVertices G l) :
    #(c1Set G l h) ≤ 8 * l + 13 := by
  by_cases hne : (c1Set G l h).Nonempty
  · rcases hne with ⟨t₀, ht₀_mem⟩
    rcases mem_filter.mp ht₀_mem with ⟨ht₀_hub, he₃₀⟩
    have cfg₀ := r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht₀_hub
    set u₀ := uOf G l h t₀
    set z₀ := zOf G l h t₀
    rcases exists_c1Config hsat cfg₀ he₃₀ with ⟨a₀, b₀, c1₀⟩
    have hb₀Nh := c1Config_b_mem_openNhbd hsat c1₀
    rcases mem_openNhbd_singleton_iff.mp hb₀Nh with ⟨_, e₇, he₇G, hb₀e₇, hhe₇⟩
    rcases exists_third_of_mem_edges he₇G hhe₇ hb₀e₇ c1₀.hbh.symm with ⟨v₄, hv₄h, hv₄b₀, rfl⟩
    let A₀ : Finset V := ({z₀, t₀, b₀} : Finset V) ∩ lowVertices G l
    let U_bad : Finset V := closedNhbd G {u₀} ∪ nhbdUnion G A₀ ∪ {v₄}
    let T_bad : Finset V := {v₄} ∪ nhbdUnion G ({v₄} ∩ lowVertices G l)
    have hcov : c1Set G l h ⊆
        (c1Set G l h).filter (fun t ↦ uOf G l h t ∈ U_bad) ∪ T_bad := by
      intro t' ht'_mem
      rcases mem_filter.mp ht'_mem with ⟨ht'_hub, he₃'⟩
      have cfg' := r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht'_hub
      set u' := uOf G l h t'
      set z' := zOf G l h t'
      rcases exists_c1Config hsat cfg' he₃' with ⟨a', b', c1'⟩
      by_cases hu'_cl : u' ∈ closedNhbd G {u₀}
      · exact mem_union_left _ (mem_filter.mpr ⟨ht'_mem,
          mem_union_left _ (mem_union_left _ hu'_cl)⟩)
      · rcases exists_common_non_h_neighbor_of_badPairs hsat (c1Config_isBadPair hsat c1₀)
            (c1Config_isBadPair hsat c1') hu'_cl with
          ⟨c, ⟨f₁, hf₁G, hu₀f₁, hcf₁, hhf₁, hcu₀⟩, ⟨f₂, hf₂G, hu'f₂, hcf₂, hhf₂, hcu'⟩⟩
        have hc_mem : c ∈ ({z₀, t₀, b₀} : Finset V) := by
          rcases c1₀.hu_edges f₁ hf₁G hu₀f₁ with hE | hE | hE | hE | hE
          · exact absurd (hE ▸ by simp : h ∈ f₁) hhf₁
          · rw [hE] at hcf₁; simp only [mem_insert, mem_singleton] at hcf₁ ⊢; tauto
          · exact absurd (hE ▸ by simp : h ∈ f₁) hhf₁
          · exact absurd (hE ▸ by simp : h ∈ f₁) hhf₁
          · rw [hE] at hcf₁; simp only [mem_insert, mem_singleton] at hcf₁ ⊢; tauto
        by_cases hcL : c ∈ lowVertices G l
        · have hcA₀ : c ∈ A₀ := mem_inter.mpr ⟨hc_mem, hcL⟩
          have hu'_nhbd : u' ∈ nhbdUnion G A₀ := mem_nhbdUnion_iff.mpr
            ⟨c, hcA₀, mem_openNhbd_singleton_iff.mpr ⟨hcu'.symm, f₂, hf₂G, hu'f₂, hcf₂⟩⟩
          exact mem_union_left _ (mem_filter.mpr ⟨ht'_mem,
            mem_union_left _ (mem_union_right _ hu'_nhbd)⟩)
        · have hcM : c ∈ nonLowVertices G l := (mem_low_or_nonLow G l c).resolve_left hcL
          have hcz₀ : c ≠ z₀ := (ne_of_low_nonLow cfg₀.hzL hcM).symm
          have hct₀ : c ≠ t₀ := (ne_of_low_nonLow cfg₀.htL hcM).symm
          have hcb₀ : c = b₀ := by simpa [hcz₀, hct₀] using hc_mem
          subst c
          have hb₀z' : b₀ ≠ z' := (ne_of_low_nonLow cfg'.hzL hcM).symm
          have hb₀u' : b₀ ≠ u' := (ne_of_low_nonLow cfg'.huL hcM).symm
          have hb₀t' : b₀ ≠ t' := (ne_of_low_nonLow cfg'.htL hcM).symm
          have hb₀_eq_b' : b₀ = b' := by
            rcases c1'.hu_edges f₂ hf₂G hu'f₂ with hE | hE | hE | hE | hE
            · exact absurd (hE ▸ by simp : h ∈ f₂) hhf₂
            · exfalso; rw [hE] at hcf₂; simp [hb₀z', hb₀u', hb₀t'] at hcf₂
            · exact absurd (hE ▸ by simp : h ∈ f₂) hhf₂
            · exact absurd (hE ▸ by simp : h ∈ f₂) hhf₂
            · rw [hE] at hcf₂; simpa [hb₀z', hb₀u'] using hcf₂
          have hg₂' : ({z', u', b₀} : Finset V) ∈ G.edges := hb₀_eq_b'.symm ▸ c1'.hg₂
          by_cases hv₄u' : v₄ = u'
          · exact mem_union_left _ (mem_filter.mpr ⟨ht'_mem,
              mem_union_right _ (mem_singleton.mpr hv₄u'.symm)⟩)
          · by_cases hv₄t' : v₄ = t'
            · exact mem_union_right _ (mem_union_left _ (mem_singleton.mpr hv₄t'.symm))
            · by_cases hv₄z' : v₄ = z'
              · have hv₄_in : v₄ ∈ ({v₄} : Finset V) ∩ lowVertices G l :=
                  mem_inter.mpr ⟨mem_singleton_self v₄, hv₄z' ▸ cfg'.hzL⟩
                have ht'_nhbd : t' ∈ nhbdUnion G (({v₄} : Finset V) ∩ lowVertices G l) :=
                  mem_nhbdUnion_iff.mpr ⟨v₄, hv₄_in, mem_openNhbd_singleton_iff.mpr
                    ⟨Ne.symm hv₄t', {z', u', t'}, cfg'.he₂, by simp, hv₄z' ▸ by simp⟩⟩
                exact mem_union_right _ (mem_union_right _ ht'_nhbd)
              · exfalso
                exact not_six_cycle hsat hb₀u' c1₀.hbh hb₀z' hb₀t' hv₄b₀.symm
                  cfg'.hhu.symm cfg'.huz cfg'.hut (Ne.symm hv₄u')
                  cfg'.hhz cfg'.hht hv₄h.symm cfg'.hzt (Ne.symm hv₄z') (Ne.symm hv₄t')
                  (edge_321 hg₂') (edge_213 cfg'.he₁) he₇G
    have hinj : ∀ x ∈ c1Set G l h, ∀ y ∈ c1Set G l h,
        uOf G l h x = uOf G l h y → x = y := fun x hx y hy hxy ↦
      r9Config_eq_t_of_eq_u hsat
        (r9Config_of_mem_r9ForHub hsat hhub hl hn hhM (mem_filter.mp hx).1)
        (r9Config_of_mem_r9ForHub hsat hhub hl hn hhM (mem_filter.mp hy).1) hxy
    have hcard_filt : #((c1Set G l h).filter fun t ↦ uOf G l h t ∈ U_bad) ≤ #U_bad :=
      card_filter_image_mem_le hinj
    have hcard_cl : #(closedNhbd G {u₀}) ≤ 11 := by
      have hle := card_closedNhbd_singleton_le G u₀
      have hdu₀ : G.degree u₀ = 5 := cfg₀.hdu
      omega
    have hcard_A₀ : #A₀ ≤ 3 :=
      (card_le_card inter_subset_left).trans (card_triple_le z₀ t₀ b₀)
    have hcard_nhA₀ : #(nhbdUnion G A₀) ≤ 6 * l := by
      calc #(nhbdUnion G A₀) ≤ 2 * l * #A₀ := card_nhbdUnion_low_le G l inter_subset_right
        _ ≤ 2 * l * 3 := Nat.mul_le_mul_left _ hcard_A₀
        _ = 6 * l := by ring
    have hcard_U : #U_bad ≤ 6 * l + 12 := by
      have h1 := card_union_le (closedNhbd G {u₀} ∪ nhbdUnion G A₀) {v₄}
      have h2 := card_union_le (closedNhbd G {u₀}) (nhbdUnion G A₀)
      dsimp only [U_bad]
      rw [card_singleton] at h1
      omega
    have hcard_T : #T_bad ≤ 2 * l + 1 := by
      have h1 := card_union_le ({v₄} : Finset V) (nhbdUnion G ({v₄} ∩ lowVertices G l))
      have h2 := card_nhbdUnion_low_le G l
        (inter_subset_right : ({v₄} : Finset V) ∩ lowVertices G l ⊆ lowVertices G l)
      have h3 : #(({v₄} : Finset V) ∩ lowVertices G l) ≤ 1 :=
        (card_le_card inter_subset_left).trans (by simp)
      have h4 : #(nhbdUnion G ({v₄} ∩ lowVertices G l)) ≤ 2 * l :=
        h2.trans ((Nat.mul_le_mul_left _ h3).trans (by simp))
      dsimp only [T_bad]
      rw [card_singleton] at h1
      omega
    have htot := (card_le_card hcov).trans (card_union_le _ _)
    omega
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

end Case1

/-! ### 5. Case 3 (`z ∉ N(h)`): Quadratic Bound `#C₃ ≤ 16 * l ^ 2 + 20 * l + 11` -/

section Case3

variable {V : Type*}

private lemma c3_isBadPair [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h t u z : V} (cfg : R9Config G l h t u z)
    (hzNh : z ∉ openNhbd G {h}) : IsBadPair G u h := by
  refine isBadPair_iff.mpr ⟨cfg.hhu.symm, fun hgood ↦ ?_⟩
  rcases isGoodPair_iff.mp hgood with ⟨f₁, f₂, q, hlnk⟩
  have ht_mem := hlnk.mem_union_of_not_embeds hsat.not_embeds (edge_213 cfg.he₁)
  have ht_not2 : t ∉ f₂ := fun ht2 ↦ by
    rcases cfg.ht_edges f₂ hlnk.mem_edges_right ht2 with hEq1 | hEq2
    · exact hlnk.notMem_right (hEq1 ▸ by simp)
    · have hh_in : h ∈ ({z, u, t} : Finset V) := hEq2 ▸ hlnk.mem_right
      simp [cfg.hhz, cfg.hhu, cfg.hht] at hh_in
  have htf₁ : t ∈ f₁ := (mem_union.mp ht_mem).resolve_right ht_not2
  have hf₁_eq : f₁ = {z, u, t} :=
    (cfg.ht_edges f₁ hlnk.mem_edges_left htf₁).resolve_left fun hEq ↦
      hlnk.notMem_left (hEq ▸ by simp)
  have hq1 : q ∈ ({z, u, t} : Finset V) :=
    hf₁_eq ▸ (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ f₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
  have hqu : q ≠ u := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
  have hqt : q ≠ t := fun hEq ↦ ht_not2 (hEq ▸ hq2)
  have hqz : q = z := by simpa [hqu, hqt] using hq1
  subst q
  exact hzNh (mem_openNhbd_singleton_iff.mpr
    ⟨cfg.hhz.symm, f₂, hlnk.mem_edges_right, hq2, hlnk.mem_right⟩)

private lemma exists_c3_fifth_edge [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {h t u z : V} (cfg : R9Config G l h t u z) (hzNh : z ∉ openNhbd G {h}) :
    ∃ v₁ v₂ : V, ∃ e₅ : Finset V,
      v₁ ≠ v₂ ∧ v₁ ∈ lowVertices G l ∧ v₂ ∈ lowVertices G l ∧
      v₁ ≠ h ∧ v₁ ≠ u ∧ v₁ ≠ t ∧ v₁ ≠ z ∧
      v₂ ≠ h ∧ v₂ ≠ u ∧ v₂ ≠ t ∧ v₂ ≠ z ∧
      ({h, u, v₁} : Finset V) ∈ G.edges ∧ ({h, u, v₂} : Finset V) ∈ G.edges ∧
      e₅ ∈ G.edges ∧ u ∈ e₅ ∧
      (∀ f ∈ G.edges, u ∈ f →
        f = {h, u, t} ∨ f = {z, u, t} ∨ f = {h, u, v₁} ∨ f = {h, u, v₂} ∨ f = e₅) := by
  have hnot_huz : ({h, u, z} : Finset V) ∉ G.edges := fun hm ↦
    hzNh (mem_openNhbd_singleton_iff.mpr ⟨cfg.hhz.symm, {h, u, z}, hm, by simp, by simp⟩)
  rcases exists_two_other_hu_partners cfg.hhu cfg.he₁ cfg.hcod_hu with
    ⟨v₁, v₂, hv₁₂, hv₁h, hv₁u, hv₁t, hv₂h, hv₂u, hv₂t, he₃, he₄⟩
  have hv₁z : v₁ ≠ z := fun hEq ↦ hnot_huz (hEq ▸ he₃)
  have hv₂z : v₂ ≠ z := fun hEq ↦ hnot_huz (hEq ▸ he₄)
  have hv₁L : v₁ ∈ lowVertices G l :=
    mem_lowVertices_of_unsupported_edge cfg.hunu cfg.hhM hv₁h he₃
  have hv₂L : v₂ ∈ lowVertices G l :=
    mem_lowVertices_of_unsupported_edge cfg.hunu cfg.hhM hv₂h he₄
  let S₄ : Finset (Finset V) := {{h, u, t}, {z, u, t}, {h, u, v₁}, {h, u, v₂}}
  have hS₄_sub : S₄ ⊆ G.incEdges u := by
    intro f hf
    simp only [S₄, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact mem_incEdges_iff.mpr ⟨cfg.he₁, by simp⟩
    · exact mem_incEdges_iff.mpr ⟨cfg.he₂, by simp⟩
    · exact mem_incEdges_iff.mpr ⟨he₃, by simp⟩
    · exact mem_incEdges_iff.mpr ⟨he₄, by simp⟩
  have he12 := ne_triple_of_notMem_first h u t z u t (by simp [cfg.hhz, cfg.hhu, cfg.hht])
  have he13 := ne_triple_third h u t v₁ (by simp [hv₁h, hv₁u, hv₁t])
  have he14 := ne_triple_third h u t v₂ (by simp [hv₂h, hv₂u, hv₂t])
  have he23 := (ne_triple_of_notMem_first h u v₁ z u t (by simp [cfg.hhz, cfg.hhu, cfg.hht])).symm
  have he24 := (ne_triple_of_notMem_first h u v₂ z u t (by simp [cfg.hhz, cfg.hhu, cfg.hht])).symm
  have he34 := ne_triple_third h u v₁ v₂ (by simp [hv₂h, hv₂u, hv₁₂.symm])
  have hS₄_card : #S₄ = 4 := by
    dsimp only [S₄]
    rw [card_insert_of_notMem (by simp [he12, he13, he14]),
      card_insert_of_notMem (by simp [he23, he24]),
      card_pair he34]
  have hsdiff : #(G.incEdges u \ S₄) = 1 := by
    rw [card_sdiff_of_subset hS₄_sub, ← degree_def, cfg.hdu, hS₄_card]
  rcases card_eq_one.mp hsdiff with ⟨e₅, he₅_eq⟩
  have he₅_mem : e₅ ∈ G.incEdges u \ S₄ := he₅_eq ▸ mem_singleton_self e₅
  rcases mem_sdiff.mp he₅_mem with ⟨he₅_inc, _⟩
  rcases mem_incEdges_iff.mp he₅_inc with ⟨he₅G, hue₅⟩
  refine ⟨v₁, v₂, e₅, hv₁₂, hv₁L, hv₂L, hv₁h, hv₁u, hv₁t, hv₁z, hv₂h, hv₂u, hv₂t, hv₂z,
    he₃, he₄, he₅G, hue₅, fun f hfG huf ↦ ?_⟩
  by_cases hfS : f ∈ S₄
  · simp only [S₄, mem_insert, mem_singleton] at hfS
    rcases hfS with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have hfm : f ∈ G.incEdges u \ S₄ := mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hfG, huf⟩, hfS⟩
    rw [he₅_eq, mem_singleton] at hfm
    exact Or.inr (Or.inr (Or.inr (Or.inr hfm)))

private structure C3WConfig [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (h w t u z v₁ v₂ u₁ : V) : Prop where
  cfg : R9Config G l h t u z
  hzNh : z ∉ openNhbd G {h}
  hwM : w ∈ nonLowVertices G l
  hwh : w ≠ h
  hv₁L : v₁ ∈ lowVertices G l
  hv₂L : v₂ ∈ lowVertices G l
  hu₁L : u₁ ∈ lowVertices G l
  hv₁₂ : v₁ ≠ v₂
  hv₁h : v₁ ≠ h
  hv₁u : v₁ ≠ u
  hv₁t : v₁ ≠ t
  hv₁z : v₁ ≠ z
  hv₂h : v₂ ≠ h
  hv₂u : v₂ ≠ u
  hv₂t : v₂ ≠ t
  hv₂z : v₂ ≠ z
  hu₁u : u₁ ≠ u
  hu₁t : u₁ ≠ t
  he₃ : ({h, u, v₁} : Finset V) ∈ G.edges
  he₄ : ({h, u, v₂} : Finset V) ∈ G.edges
  he₁₁ : ({u, w, u₁} : Finset V) ∈ G.edges
  hu_edges : ∀ f ∈ G.edges, u ∈ f →
    f = {h, u, t} ∨ f = {z, u, t} ∨ f = {h, u, v₁} ∨ f = {h, u, v₂} ∨ f = {u, w, u₁}

private lemma exists_c3wConfig [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {h w t u z : V} (cfg : R9Config G l h t u z) (hzNh : z ∉ openNhbd G {h})
    (hwM : w ∈ nonLowVertices G l) (hwh : w ≠ h)
    {f₂ : Finset V} (hf₂G : f₂ ∈ G.edges) (huf₂ : u ∈ f₂) (hwf₂ : w ∈ f₂) (hhf₂ : h ∉ f₂) :
    ∃ v₁ v₂ u₁ : V, C3WConfig G l h w t u z v₁ v₂ u₁ := by
  rcases exists_c3_fifth_edge cfg hzNh with
    ⟨v₁, v₂, e₅, hv₁₂, hv₁L, hv₂L, hv₁h, hv₁u, hv₁t, hv₁z, hv₂h, hv₂u, hv₂t, hv₂z,
      he₃, he₄, _, _, hu_edges⟩
  have hwu : w ≠ u := (ne_of_low_nonLow cfg.huL hwM).symm
  have hwt : w ≠ t := (ne_of_low_nonLow cfg.htL hwM).symm
  have hwz : w ≠ z := (ne_of_low_nonLow cfg.hzL hwM).symm
  have hf₂_eq_e₅ : f₂ = e₅ := by
    rcases hu_edges f₂ hf₂G huf₂ with hE | hE | hE | hE | hE
    · exact absurd (hE ▸ by simp : h ∈ f₂) hhf₂
    · exfalso; rw [hE] at hwf₂; simp [hwz, hwu, hwt] at hwf₂
    · exact absurd (hE ▸ by simp : h ∈ f₂) hhf₂
    · exact absurd (hE ▸ by simp : h ∈ f₂) hhf₂
    · exact hE
  rcases exists_third_of_mem_edges hf₂G huf₂ hwf₂ hwu.symm with ⟨u₁, hu₁u, hu₁w, hf₂_eq⟩
  have he₁₁ : ({u, w, u₁} : Finset V) ∈ G.edges := hf₂_eq ▸ hf₂G
  have hu₁L : u₁ ∈ lowVertices G l :=
    mem_lowVertices_of_unsupported_edge cfg.hunu hwM hu₁w (edge_213 he₁₁)
  have hu₁t : u₁ ≠ t := fun hEq ↦ by
    rcases cfg.ht_edges _ (hEq ▸ he₁₁) (by simp) with hEq1 | hEq2
    · have hw_in : w ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
      simp [hwh, hwu, hwt] at hw_in
    · have hw_in : w ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
      simp [hwz, hwu, hwt] at hw_in
  have he₅_eq : e₅ = {u, w, u₁} := hf₂_eq_e₅.symm.trans hf₂_eq
  exact ⟨v₁, v₂, u₁, ⟨cfg, hzNh, hwM, hwh, hv₁L, hv₂L, hu₁L, hv₁₂, hv₁h, hv₁u, hv₁t, hv₁z,
    hv₂h, hv₂u, hv₂t, hv₂z, hu₁u, hu₁t, he₃, he₄, he₁₁,
    fun f hfG huf ↦ he₅_eq ▸ hu_edges f hfG huf⟩⟩

private lemma c3w_u1_ne_z [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h w t u z v₁ v₂ u₁ : V}
    (c3 : C3WConfig G l h w t u z v₁ v₂ u₁) (hwNh : w ∉ openNhbd G {h}) : u₁ ≠ z := by
  intro hu₁z
  have hwu : w ≠ u := (ne_of_low_nonLow c3.cfg.huL c3.hwM).symm
  have hwt : w ≠ t := (ne_of_low_nonLow c3.cfg.htL c3.hwM).symm
  have hwz : w ≠ z := (ne_of_low_nonLow c3.cfg.hzL c3.hwM).symm
  have hnot_uwt : ({u, w, t} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases c3.cfg.ht_edges _ hm (by simp) with hEq1 | hEq2
    · have hw_in : w ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
      simp [c3.hwh, hwu, hwt] at hw_in
    · have hw_in : w ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
      simp [hwz, hwu, hwt] at hw_in
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hwu.symm c3.cfg.hut hwt hnot_uwt
      (fun g hg htg ↦ by
        rcases c3.cfg.ht_edges g hg htg with rfl | rfl <;>
          exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨by simp, by simp⟩,
            t, mem_inter.mpr ⟨by simp, by simp⟩, c3.cfg.hut⟩) with
    ⟨f₁, f₂, q, hlnk, ht1, _⟩
  have hf₁_va : ∃ va : V, va ∈ lowVertices G l ∧ va ≠ h ∧ va ≠ u ∧ va ≠ t ∧ va ≠ z ∧
      ({h, u, va} : Finset V) ∈ G.edges ∧ f₁ = {h, u, va} := by
    rcases c3.hu_edges f₁ hlnk.mem_edges_left hlnk.mem_left with hE | hE | hE | hE | hE
    · exact absurd (hE ▸ by simp : t ∈ f₁) ht1
    · exact absurd (hE ▸ by simp : t ∈ f₁) ht1
    · exact ⟨v₁, c3.hv₁L, c3.hv₁h, c3.hv₁u, c3.hv₁t, c3.hv₁z, c3.he₃, hE⟩
    · exact ⟨v₂, c3.hv₂L, c3.hv₂h, c3.hv₂u, c3.hv₂t, c3.hv₂z, c3.he₄, hE⟩
    · exact absurd (hE ▸ by simp : w ∈ f₁) hlnk.notMem_left
  rcases hf₁_va with ⟨va, hvaL, hvah, hvau, hvat, hvaz, he_va, hf₁_eq⟩
  have hq1 : q ∈ ({h, u, va} : Finset V) :=
    hf₁_eq ▸ (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ f₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
  have hqu : q ≠ u := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
  have hqh : q ≠ h := fun hEq ↦ hwNh <| mem_openNhbd_singleton_iff.mpr
    ⟨c3.hwh, f₂, hlnk.mem_edges_right, hlnk.mem_right, hEq ▸ hq2⟩
  have hqva : q = va := by simpa [hqh, hqu] using hq1
  subst q
  have hz_mem := hlnk.mem_union_of_not_embeds hsat.not_embeds (hu₁z ▸ c3.he₁₁)
  have hzf₂ : z ∈ f₂ := (mem_union.mp hz_mem).resolve_left fun hz1 ↦ by
    rw [hf₁_eq] at hz1
    simp [c3.cfg.hhz.symm, c3.cfg.huz.symm, hvaz.symm] at hz1
  have hvaw : va ≠ w := ne_of_low_nonLow hvaL c3.hwM
  have hf₂_eq : f₂ = {va, z, w} :=
    edge_eq_of_mem_three hlnk.mem_edges_right hq2 hzf₂ hlnk.mem_right hvaz hvaw hwz.symm
  exact not_six_cycle hsat c3.cfg.huz.symm hvaz.symm c3.cfg.hzt c3.cfg.hhz.symm hwz.symm
    hvau.symm c3.cfg.hut c3.cfg.hhu.symm hwu.symm hvat hvah hvaw
    c3.cfg.hht.symm hwt.symm c3.hwh.symm
    c3.cfg.he₂ (edge_231 he_va) (hf₂_eq ▸ hlnk.mem_edges_right)

private lemma case32_not_t_link [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h t u z x x' : V}
    (cfg : R9Config G l h t u z)
    (hx_not_h : x ≠ h) (hx_not_Nh : x ∉ openNhbd G {h})
    (hxx' : x ≠ x') (hxt : x ≠ t) (hx't : x' ≠ t)
    (hxz : x ≠ z) (hx'z : x' ≠ z) (hxu : x ≠ u) (hx'u : x' ≠ u)
    (he_uxx' : ({u, x, x'} : Finset V) ∈ G.edges)
    (honly : ∀ f ∈ G.edges, u ∈ f → x ∈ f → f = {u, x, x'})
    {j₁ j₂ : Finset V} {q : V} (hlnk : IsLink G t x j₁ j₂ q) (hx'_not2 : x' ∉ j₂) : False := by
  have hq1 : q ∈ j₁ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ j₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
  have hqt : q ≠ t := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
  have hqu : q ≠ u := fun hEq ↦ by
    have hj₂_eq := honly j₂ hlnk.mem_edges_right (hEq ▸ hq2) hlnk.mem_right
    exact hx'_not2 (hj₂_eq ▸ by simp)
  have hqh : q ≠ h := fun hEq ↦ hx_not_Nh <| mem_openNhbd_singleton_iff.mpr
    ⟨hx_not_h, j₂, hlnk.mem_edges_right, hlnk.mem_right, hEq ▸ hq2⟩
  have hj₁_eq : j₁ = {z, u, t} :=
    (cfg.ht_edges j₁ hlnk.mem_edges_left hlnk.mem_left).resolve_left fun hEq ↦ by
      rw [hEq] at hq1
      simp [hqh, hqu, hqt] at hq1
  have hqz : q = z := by
    rw [hj₁_eq] at hq1
    simpa [hqu, hqt] using hq1
  subst q
  have hu_not2 : u ∉ j₂ := fun hu2 ↦ cfg.huz <| mem_singleton.mp <|
    hlnk.inter_eq ▸ mem_inter.mpr ⟨hj₁_eq ▸ by simp, hu2⟩
  rcases exists_third_of_mem_edges hlnk.mem_edges_right hq2 hlnk.mem_right hxz.symm with
    ⟨r, hrz, hrx, hj₂_eq⟩
  have hrx' : r ≠ x' := fun hEq ↦ hx'_not2 (hj₂_eq ▸ by simp [hEq])
  have hru : r ≠ u := fun hEq ↦ hu_not2 (hj₂_eq ▸ by simp [hEq])
  have hrt : r ≠ t := fun hEq ↦ hlnk.notMem_right (hj₂_eq ▸ by simp [hEq])
  exact not_six_cycle hsat hxz.symm cfg.huz.symm hrz.symm hx'z.symm cfg.hzt
    hxu hrx.symm hxx' hxt hru.symm hx'u.symm cfg.hut
    hrx' hrt hx't (hj₂_eq ▸ hlnk.mem_edges_right) (edge_213 he_uxx') (edge_213 cfg.he₂)

private lemma c3w_z_notMem_openNhbd_w [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {h w t u z v₁ v₂ u₁ : V}
    (c3 : C3WConfig G l h w t u z v₁ v₂ u₁) (hwNh : w ∉ openNhbd G {h}) :
    z ∉ openNhbd G {w} := by
  have hu₁z := c3w_u1_ne_z hsat c3 hwNh
  have hwu : w ≠ u := (ne_of_low_nonLow c3.cfg.huL c3.hwM).symm
  have hwt : w ≠ t := (ne_of_low_nonLow c3.cfg.htL c3.hwM).symm
  have hwz : w ≠ z := (ne_of_low_nonLow c3.cfg.hzL c3.hwM).symm
  have hwu₁ : w ≠ u₁ := (ne_of_low_nonLow c3.hu₁L c3.hwM).symm
  have hu₁h : u₁ ≠ h := ne_of_low_nonLow c3.hu₁L c3.cfg.hhM
  intro hzNw
  rcases mem_openNhbd_singleton_iff.mp hzNw with ⟨_, e₁₃, he₁₃G, hze₁₃, hwe₁₃⟩
  rcases exists_third_of_mem_edges he₁₃G hwe₁₃ hze₁₃ hwz with ⟨z₁, hz₁w, hz₁z, rfl⟩
  have hz₁u : z₁ ≠ u := fun hEq ↦ by
    have huzw : ({u, w, z} : Finset V) ∈ G.edges := edge_312 (hEq ▸ he₁₃G)
    rcases c3.hu_edges _ huzw (by simp) with hE | hE | hE | hE | hE
    · have hw_in : w ∈ ({h, u, t} : Finset V) := hE.symm ▸ by simp
      simp [c3.hwh, hwu, hwt] at hw_in
    · have hw_in : w ∈ ({z, u, t} : Finset V) := hE.symm ▸ by simp
      simp [hwz, hwu, hwt] at hw_in
    · have hw_in : w ∈ ({h, u, v₁} : Finset V) := hE.symm ▸ by simp
      simp [c3.hwh, hwu, (ne_of_low_nonLow c3.hv₁L c3.hwM).symm] at hw_in
    · have hw_in : w ∈ ({h, u, v₂} : Finset V) := hE.symm ▸ by simp
      simp [c3.hwh, hwu, (ne_of_low_nonLow c3.hv₂L c3.hwM).symm] at hw_in
    · have hz_in : z ∈ ({u, w, u₁} : Finset V) := hE.symm ▸ by simp
      simp [c3.cfg.huz.symm, hwz.symm, hu₁z.symm] at hz_in
  have hz₁t : z₁ ≠ t := fun hEq ↦ by
    rcases c3.cfg.ht_edges _ (hEq ▸ he₁₃G) (by simp) with hEq1 | hEq2
    · have hw_in : w ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
      simp [c3.hwh, hwu, hwt] at hw_in
    · have hw_in : w ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
      simp [hwz, hwu, hwt] at hw_in
  have hz₁u₁ : z₁ = u₁ := by
    by_contra hz₁_ne
    exact not_six_cycle hsat hwz hwu hz₁w.symm hwt hwu₁
      c3.cfg.huz.symm hz₁z.symm c3.cfg.hzt hu₁z.symm
      hz₁u.symm c3.cfg.hut c3.hu₁u.symm hz₁t hz₁_ne c3.hu₁t.symm
      he₁₃G c3.cfg.he₂ c3.he₁₁
  subst z₁
  have hu₁_not_va : ∀ va : V, ({h, u, va} : Finset V) ∈ G.edges → u₁ ≠ va := by
    intro va he_va hEq
    exact not_six_cycle hsat hu₁z c3.hu₁u hwu₁.symm c3.hu₁t hu₁h
      c3.cfg.huz.symm hwz.symm c3.cfg.hzt c3.cfg.hhz.symm
      hwu.symm c3.cfg.hut c3.cfg.hhu.symm hwt c3.hwh c3.cfg.hht.symm
      (edge_321 he₁₃G) c3.cfg.he₂ (edge_231 (hEq ▸ he_va))
  have hu₁v₁ : u₁ ≠ v₁ := hu₁_not_va v₁ c3.he₃
  have hu₁v₂ : u₁ ≠ v₂ := hu₁_not_va v₂ c3.he₄
  have honly_u_wu₁ : ∀ f ∈ G.edges, u ∈ f → (w ∈ f ∨ u₁ ∈ f) → f = {u, w, u₁} := by
    intro f hfG huf hw_or
    rcases c3.hu_edges f hfG huf with rfl | rfl | rfl | rfl | rfl
    · exfalso
      rcases hw_or with hw_in | hu₁_in
      · simp [c3.hwh, hwu, hwt] at hw_in
      · simp [hu₁h, c3.hu₁u, c3.hu₁t] at hu₁_in
    · exfalso
      rcases hw_or with hw_in | hu₁_in
      · simp [hwz, hwu, hwt] at hw_in
      · simp [hu₁z, c3.hu₁u, c3.hu₁t] at hu₁_in
    · exfalso
      rcases hw_or with hw_in | hu₁_in
      · simp [c3.hwh, hwu, (ne_of_low_nonLow c3.hv₁L c3.hwM).symm] at hw_in
      · simp [hu₁h, c3.hu₁u, hu₁v₁] at hu₁_in
    · exfalso
      rcases hw_or with hw_in | hu₁_in
      · simp [c3.hwh, hwu, (ne_of_low_nonLow c3.hv₂L c3.hwM).symm] at hw_in
      · simp [hu₁h, c3.hu₁u, hu₁v₂] at hu₁_in
    · rfl
  have hu₁Nh : u₁ ∉ openNhbd G {h} := by
    intro hu₁_in
    rcases mem_openNhbd_singleton_iff.mp hu₁_in with ⟨_, e₁₄, he₁₄G, hu₁e₁₄, hhe₁₄⟩
    rcases exists_third_of_mem_edges he₁₄G hhe₁₄ hu₁e₁₄ hu₁h.symm with ⟨u₂, hu₂h, hu₂u₁, rfl⟩
    have hu₂w : u₂ ≠ w := fun hEq ↦ hwNh <| mem_openNhbd_singleton_iff.mpr
      ⟨c3.hwh, {h, u₁, u₂}, he₁₄G, by simp [hEq], by simp⟩
    have hu₂u : u₂ ≠ u := fun hEq ↦ by
      have hEq11 := honly_u_wu₁ _ (hEq ▸ he₁₄G) (by simp) (Or.inr (by simp))
      have hh_in : h ∈ ({u, w, u₁} : Finset V) := hEq11 ▸ by simp
      simp [c3.cfg.hhu, c3.hwh.symm, hu₁h.symm] at hh_in
    have hu₂t : u₂ ≠ t := fun hEq ↦ by
      rcases c3.cfg.ht_edges _ (hEq ▸ he₁₄G) (by simp) with hEq1 | hEq2
      · have hu₁_in' : u₁ ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
        simp [hu₁h, c3.hu₁u, c3.hu₁t] at hu₁_in'
      · have hh_in : h ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
        simp [c3.cfg.hhz, c3.cfg.hhu, c3.cfg.hht] at hh_in
    exact not_six_cycle hsat hu₁h.symm c3.cfg.hhu hu₂h.symm c3.hwh.symm c3.cfg.hht
      c3.hu₁u hu₂u₁.symm hwu₁.symm c3.hu₁t hu₂u.symm hwu.symm c3.cfg.hut
      hu₂w hu₂t hwt he₁₄G (edge_312 c3.he₁₁) (edge_213 c3.cfg.he₁)
  have hnot_twu₁ : ({t, w, u₁} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases c3.cfg.ht_edges _ hm (by simp) with hEq1 | hEq2
    · have hw_in : w ∈ ({h, u, t} : Finset V) := hEq1 ▸ by simp
      simp [c3.hwh, hwu, hwt] at hw_in
    · have hw_in : w ∈ ({z, u, t} : Finset V) := hEq2 ▸ by simp
      simp [hwz, hwu, hwt] at hw_in
  rcases exists_isLink_of_notMem hsat hwt.symm c3.hu₁t.symm hwu₁ hnot_twu₁ with
    ⟨j₁, j₂, q, hlnk, _, hu₁_not2⟩ | ⟨j₁, j₂, q, hlnk, _, hw_not2⟩ | ⟨j₁, j₂, q, hlnk, _, _⟩
  · exact case32_not_t_link hsat c3.cfg c3.hwh hwNh hwu₁ hwt c3.hu₁t hwz hu₁z hwu c3.hu₁u
      c3.he₁₁ (fun f hfG huf hwf ↦ honly_u_wu₁ f hfG huf (Or.inl hwf)) hlnk hu₁_not2
  · exact case32_not_t_link hsat c3.cfg hu₁h hu₁Nh hwu₁.symm c3.hu₁t hwt hu₁z hwz c3.hu₁u hwu
      (edge_132 c3.he₁₁)
      (fun f hfG huf hu₁f ↦ (honly_u_wu₁ f hfG huf (Or.inr hu₁f)).trans (triple_132 u w u₁))
      hlnk hw_not2
  · have hu_mem := hlnk.mem_union_of_not_embeds hsat.not_embeds (edge_231 c3.he₁₁)
    refine (mem_union.mp hu_mem).elim (fun hu1 ↦ ?_) (fun hu2 ↦ ?_)
    · have hj₁_eq := honly_u_wu₁ j₁ hlnk.mem_edges_left hu1 (Or.inl hlnk.mem_left)
      exact hlnk.notMem_left (hj₁_eq ▸ by simp)
    · have hj₂_eq := honly_u_wu₁ j₂ hlnk.mem_edges_right hu2 (Or.inr hlnk.mem_right)
      exact hlnk.notMem_right (hj₂_eq ▸ by simp)

private lemma c3w_z'_mem_cover [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h w t₀ u₀ z₀ v₁ v₂ u₁ z' : V}
    (c3₀ : C3WConfig G l h w t₀ u₀ z₀ v₁ v₂ u₁)
    (hz'L : z' ∈ lowVertices G l) (hz'Nh : z' ∉ openNhbd G {h}) (hz'Nw : z' ∉ openNhbd G {w}) :
    z' ∈ ({t₀, u₀, z₀, v₁, v₂, u₁} : Finset V) ∪ nhbdUnion G ({z₀, v₁, v₂, u₁} : Finset V) := by
  let B₀ : Finset V := {z₀, v₁, v₂, u₁}
  let D : Finset V := ({t₀, u₀, z₀, v₁, v₂, u₁} : Finset V) ∪ nhbdUnion G B₀
  change z' ∈ D
  by_contra hz'D
  have hz't₀ : z' ≠ t₀ := fun hEq ↦ hz'D (mem_union_left _ (by simp [hEq]))
  have hz'u₀ : z' ≠ u₀ := fun hEq ↦ hz'D (mem_union_left _ (by simp [hEq]))
  have hz'z₀ : z' ≠ z₀ := fun hEq ↦ hz'D (mem_union_left _ (by simp [hEq]))
  have hz'h : z' ≠ h := ne_of_low_nonLow hz'L c3₀.cfg.hhM
  have hz'w : z' ≠ w := ne_of_low_nonLow hz'L c3₀.hwM
  have hnot_u₀z't₀ : ({u₀, z', t₀} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases c3₀.cfg.ht_edges _ hm (by simp) with hEq1 | hEq2
    · have hz'_in : z' ∈ ({h, u₀, t₀} : Finset V) := hEq1 ▸ by simp
      simp [hz'h, hz'u₀, hz't₀] at hz'_in
    · have hz'_in : z' ∈ ({z₀, u₀, t₀} : Finset V) := hEq2 ▸ by simp
      simp [hz'z₀, hz'u₀, hz't₀] at hz'_in
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hz'u₀.symm c3₀.cfg.hut hz't₀
      hnot_u₀z't₀
      (fun g hg htg ↦ by
        rcases c3₀.cfg.ht_edges g hg htg with rfl | rfl <;>
          exact one_lt_card.mpr ⟨u₀, mem_inter.mpr ⟨by simp, by simp⟩,
            t₀, mem_inter.mpr ⟨by simp, by simp⟩, c3₀.cfg.hut⟩) with
    ⟨m₁, m₂, q, hlnk, ht₀1, _⟩
  have hq1 : q ∈ m₁ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ m₂ := (mem_inter.mp (hlnk.inter_eq ▸ mem_singleton_self q)).2
  have hqu₀ : q ≠ u₀ := fun hEq ↦ hlnk.notMem_right (hEq ▸ hq2)
  have hqh : q ≠ h := fun hEq ↦ hz'Nh <| mem_openNhbd_singleton_iff.mpr
    ⟨hz'h, m₂, hlnk.mem_edges_right, hlnk.mem_right, hEq ▸ hq2⟩
  have hqw : q ≠ w := fun hEq ↦ hz'Nw <| mem_openNhbd_singleton_iff.mpr
    ⟨hz'w, m₂, hlnk.mem_edges_right, hlnk.mem_right, hEq ▸ hq2⟩
  have hqB₀ : q ∈ B₀ := by
    rcases c3₀.hu_edges m₁ hlnk.mem_edges_left hlnk.mem_left with hE | hE | hE | hE | hE
    · exact absurd (hE ▸ by simp : t₀ ∈ m₁) ht₀1
    · exact absurd (hE ▸ by simp : t₀ ∈ m₁) ht₀1
    · rw [hE] at hq1
      have hqv₁ : q = v₁ := by simpa [hqh, hqu₀] using hq1
      simp [B₀, hqv₁]
    · rw [hE] at hq1
      have hqv₂ : q = v₂ := by simpa [hqh, hqu₀] using hq1
      simp [B₀, hqv₂]
    · rw [hE] at hq1
      have hqu₁ : q = u₁ := by simpa [hqu₀, hqw] using hq1
      simp [B₀, hqu₁]
  have hz'q : z' ≠ q := fun hEq ↦ by
    have hz'B : z' ∈ B₀ := hEq ▸ hqB₀
    simp only [B₀, mem_insert, mem_singleton] at hz'B
    rcases hz'B with rfl | rfl | rfl | rfl <;>
      exact hz'D (mem_union_left _ (by simp))
  exact hz'D (mem_union_right _ (mem_nhbdUnion_iff.mpr
    ⟨q, hqB₀, mem_openNhbd_singleton_iff.mpr
      ⟨hz'q, m₂, hlnk.mem_edges_right, hlnk.mem_right, hq2⟩⟩))

private noncomputable def c3Set [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (h : V) : Finset V :=
  (r9ForHub G l h).filter fun t ↦ zOf G l h t ∉ openNhbd G {h}

private lemma card_c3_wSet_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h w : V}
    (hhM : h ∈ nonLowVertices G l) (hwM : w ∈ nonLowVertices G l) (hwh : w ≠ h)
    {W : Finset V} (hW_sub : W ⊆ c3Set G l h)
    (hW_edge : ∀ t ∈ W, ∃ f₂ ∈ G.edges, uOf G l h t ∈ f₂ ∧ w ∈ f₂ ∧ h ∉ f₂) :
    #W ≤ 16 * l ^ 2 + 12 * l := by
  have hinjW : ∀ x ∈ W, ∀ y ∈ W, uOf G l h x = uOf G l h y → x = y := fun x hx y hy hxy ↦
    r9Config_eq_t_of_eq_u hsat
      (r9Config_of_mem_r9ForHub hsat hhub hl hn hhM (mem_filter.mp (hW_sub hx)).1)
      (r9Config_of_mem_r9ForHub hsat hhub hl hn hhM (mem_filter.mp (hW_sub hy)).1) hxy
  by_cases hwNh : w ∈ openNhbd G {h}
  · rcases mem_openNhbd_singleton_iff.mp hwNh with ⟨_, e₇, he₇G, hwe₇, hhe₇⟩
    rcases exists_third_of_mem_edges he₇G hhe₇ hwe₇ hwh.symm with ⟨v₄, hv₄h, hv₄w, rfl⟩
    let U₄ : Finset V := {v₄} ∪ nhbdUnion G ({v₄} ∩ lowVertices G l)
    have hcov : W ⊆ W.filter (fun t ↦ uOf G l h t ∈ U₄) ∪ {v₄} := by
      intro t' ht'W
      rcases mem_filter.mp (hW_sub ht'W) with ⟨ht'_hub, hz'Nh⟩
      have cfg' := r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht'_hub
      rcases hW_edge t' ht'W with ⟨f₂, hf₂G, hu'f₂, hwf₂, hhf₂⟩
      rcases exists_c3wConfig cfg' hz'Nh hwM hwh hf₂G hu'f₂ hwf₂ hhf₂ with
        ⟨v₁', v₂', u₁', c3'⟩
      let u' := uOf G l h t'
      by_cases hv₄u' : v₄ = u'
      · exact mem_union_left _ (mem_filter.mpr ⟨ht'W,
          mem_union_left _ (mem_singleton.mpr hv₄u'.symm)⟩)
      · by_cases hv₄t' : v₄ = t'
        · exact mem_union_right _ (mem_singleton.mpr hv₄t'.symm)
        · by_cases hv₄u₁' : v₄ = u₁'
          · have hv₄_in : v₄ ∈ ({v₄} : Finset V) ∩ lowVertices G l :=
              mem_inter.mpr ⟨mem_singleton_self v₄, hv₄u₁' ▸ c3'.hu₁L⟩
            have hu'_nhbd : u' ∈ nhbdUnion G (({v₄} : Finset V) ∩ lowVertices G l) :=
              mem_nhbdUnion_iff.mpr ⟨v₄, hv₄_in, mem_openNhbd_singleton_iff.mpr
                ⟨Ne.symm hv₄u', {u', w, u₁'}, c3'.he₁₁, by simp, hv₄u₁' ▸ by simp⟩⟩
            exact mem_union_left _ (mem_filter.mpr ⟨ht'W, mem_union_right _ hu'_nhbd⟩)
          · exfalso
            have hwu' : w ≠ u' := (ne_of_low_nonLow cfg'.huL hwM).symm
            have hwt' : w ≠ t' := (ne_of_low_nonLow cfg'.htL hwM).symm
            have hwu₁' : w ≠ u₁' := (ne_of_low_nonLow c3'.hu₁L hwM).symm
            have hu₁'h : u₁' ≠ h := ne_of_low_nonLow c3'.hu₁L hhM
            exact not_six_cycle hsat hwu' hwh hwu₁' hwt' hv₄w.symm
              cfg'.hhu.symm c3'.hu₁u.symm cfg'.hut (Ne.symm hv₄u')
              hu₁'h.symm cfg'.hht hv₄h.symm c3'.hu₁t (Ne.symm hv₄u₁') (Ne.symm hv₄t')
              (edge_213 c3'.he₁₁) (edge_213 cfg'.he₁) he₇G
    have hcard_filt : #(W.filter fun t ↦ uOf G l h t ∈ U₄) ≤ #U₄ :=
      card_filter_image_mem_le hinjW
    have hcard_U₄ : #U₄ ≤ 2 * l + 1 := by
      have h1 := card_union_le ({v₄} : Finset V) (nhbdUnion G ({v₄} ∩ lowVertices G l))
      have h2 := card_nhbdUnion_low_le G l
        (inter_subset_right : ({v₄} : Finset V) ∩ lowVertices G l ⊆ lowVertices G l)
      have h3 : #(({v₄} : Finset V) ∩ lowVertices G l) ≤ 1 :=
        (card_le_card inter_subset_left).trans (by simp)
      have h4 : #(nhbdUnion G ({v₄} ∩ lowVertices G l)) ≤ 2 * l :=
        h2.trans ((Nat.mul_le_mul_left _ h3).trans (by simp))
      dsimp only [U₄]
      rw [card_singleton] at h1
      omega
    have htot := (card_le_card hcov).trans (card_union_le _ _)
    rw [card_singleton] at htot
    have hl2 : 81 ≤ l ^ 2 := by nlinarith
    omega
  · by_cases hWne : W.Nonempty
    · rcases hWne with ⟨t₀, ht₀W⟩
      rcases mem_filter.mp (hW_sub ht₀W) with ⟨ht₀_hub, hz₀Nh⟩
      have cfg₀ := r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht₀_hub
      set u₀ := uOf G l h t₀
      set z₀ := zOf G l h t₀
      rcases hW_edge t₀ ht₀W with ⟨f₂₀, hf₂₀G, hu₀f₂₀, hwf₂₀, hhf₂₀⟩
      rcases exists_c3wConfig cfg₀ hz₀Nh hwM hwh hf₂₀G hu₀f₂₀ hwf₂₀ hhf₂₀ with
        ⟨v₁, v₂, u₁, c3₀⟩
      let B₀ : Finset V := {z₀, v₁, v₂, u₁}
      let D : Finset V := ({t₀, u₀, z₀, v₁, v₂, u₁} : Finset V) ∪ nhbdUnion G B₀
      have hcov : W ⊆ nhbdUnion G (D ∩ lowVertices G l) := by
        intro t' ht'W
        rcases mem_filter.mp (hW_sub ht'W) with ⟨ht'_hub, hz'Nh⟩
        have cfg' := r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht'_hub
        rcases hW_edge t' ht'W with ⟨f₂, hf₂G, hu'f₂, hwf₂, hhf₂⟩
        rcases exists_c3wConfig cfg' hz'Nh hwM hwh hf₂G hu'f₂ hwf₂ hhf₂ with
          ⟨v₁', v₂', u₁', c3'⟩
        have hz'Nw := c3w_z_notMem_openNhbd_w hsat c3' hwNh
        have hz'D : zOf G l h t' ∈ D := c3w_z'_mem_cover hsat c3₀ cfg'.hzL hz'Nh hz'Nw
        exact mem_nhbdUnion_iff.mpr ⟨zOf G l h t', mem_inter.mpr ⟨hz'D, cfg'.hzL⟩,
          mem_openNhbd_singleton_iff.mpr ⟨cfg'.hzt.symm, {zOf G l h t', uOf G l h t', t'},
            cfg'.he₂, by simp, by simp⟩⟩
      have hB₀L : B₀ ⊆ lowVertices G l := by
        intro x hx
        simp only [B₀, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact cfg₀.hzL
        · exact c3₀.hv₁L
        · exact c3₀.hv₂L
        · exact c3₀.hu₁L
      have hcard_B₀ : #B₀ ≤ 4 := card_quad_le z₀ v₁ v₂ u₁
      have hcard_nhB₀ : #(nhbdUnion G B₀) ≤ 8 * l := by
        calc #(nhbdUnion G B₀) ≤ 2 * l * #B₀ := card_nhbdUnion_low_le G l hB₀L
          _ ≤ 2 * l * 4 := Nat.mul_le_mul_left _ hcard_B₀
          _ = 8 * l := by ring
      have hcard_six : #({t₀, u₀, z₀, v₁, v₂, u₁} : Finset V) ≤ 6 := by
        have c1 := card_insert_le t₀ ({u₀, z₀, v₁, v₂, u₁} : Finset V)
        have c2 := card_insert_le u₀ ({z₀, v₁, v₂, u₁} : Finset V)
        have c3 := card_quad_le z₀ v₁ v₂ u₁
        omega
      have hcard_D : #D ≤ 8 * l + 6 :=
        (card_union_le _ _).trans (by omega)
      have hcard_DL : #(D ∩ lowVertices G l) ≤ 8 * l + 6 :=
        (card_le_card inter_subset_left).trans hcard_D
      calc #W ≤ #(nhbdUnion G (D ∩ lowVertices G l)) := card_le_card hcov
        _ ≤ 2 * l * #(D ∩ lowVertices G l) := card_nhbdUnion_low_le G l inter_subset_right
        _ ≤ 2 * l * (8 * l + 6) := Nat.mul_le_mul_left _ hcard_DL
        _ = 16 * l ^ 2 + 12 * l := by ring
    · rw [not_nonempty_iff_eq_empty.mp hWne]
      simp

private lemma card_c3Set_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h : V} (hhM : h ∈ nonLowVertices G l) :
    #(c3Set G l h) ≤ 16 * l ^ 2 + 20 * l + 11 := by
  by_cases hne : (c3Set G l h).Nonempty
  · rcases hne with ⟨t₀, ht₀_mem⟩
    rcases mem_filter.mp ht₀_mem with ⟨ht₀_hub, hz₀Nh⟩
    have cfg₀ := r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht₀_hub
    set u₀ := uOf G l h t₀
    set z₀ := zOf G l h t₀
    rcases exists_c3_fifth_edge cfg₀ hz₀Nh with
      ⟨v₁₀, v₂₀, e₅₀, _, _, _, _, _, _, _, _, _, _, _, _, _, he₅₀G, hu₀e₅₀, hu₀_edges⟩
    let S₀ : Finset V := ({z₀, t₀} : Finset V) ∪ e₅₀.erase u₀
    let U_low : Finset V := closedNhbd G {u₀} ∪ nhbdUnion G (S₀ ∩ lowVertices G l)
    let W : Finset V := (c3Set G l h).filter fun t ↦ uOf G l h t ∉ U_low
    have hcard_er : #(e₅₀.erase u₀) = 2 := by
      rw [card_erase_of_mem hu₀e₅₀, G.edge_card e₅₀ he₅₀G]
    have hcard_S₀ : #S₀ ≤ 4 := by
      have h1 := card_union_le ({z₀, t₀} : Finset V) (e₅₀.erase u₀)
      have h2 := card_insert_le z₀ ({t₀} : Finset V)
      rw [card_singleton] at h2
      dsimp only [S₀]
      omega
    have hcard_nhS₀ : #(nhbdUnion G (S₀ ∩ lowVertices G l)) ≤ 8 * l := by
      have h2 : #(S₀ ∩ lowVertices G l) ≤ 4 :=
        (card_le_card inter_subset_left).trans hcard_S₀
      calc #(nhbdUnion G (S₀ ∩ lowVertices G l))
          ≤ 2 * l * #(S₀ ∩ lowVertices G l) := card_nhbdUnion_low_le G l inter_subset_right
        _ ≤ 2 * l * 4 := Nat.mul_le_mul_left _ h2
        _ = 8 * l := by ring
    have hcard_cl : #(closedNhbd G {u₀}) ≤ 11 := by
      have hle := card_closedNhbd_singleton_le G u₀
      have hdu₀ : G.degree u₀ = 5 := cfg₀.hdu
      omega
    have hcard_Ulow : #U_low ≤ 8 * l + 11 :=
      (card_union_le _ _).trans (by omega)
    have hinj : ∀ x ∈ c3Set G l h, ∀ y ∈ c3Set G l h,
        uOf G l h x = uOf G l h y → x = y := fun x hx y hy hxy ↦
      r9Config_eq_t_of_eq_u hsat
        (r9Config_of_mem_r9ForHub hsat hhub hl hn hhM (mem_filter.mp hx).1)
        (r9Config_of_mem_r9ForHub hsat hhub hl hn hhM (mem_filter.mp hy).1) hxy
    have hcard_filt_in : #((c3Set G l h).filter fun t ↦ uOf G l h t ∈ U_low) ≤ #U_low :=
      card_filter_image_mem_le hinj
    have hcov_c3 : c3Set G l h ⊆ ((c3Set G l h).filter fun t ↦ uOf G l h t ∈ U_low) ∪ W := by
      intro t ht
      by_cases hU : uOf G l h t ∈ U_low
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, hU⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, hU⟩)
    have hsplit_le : #(c3Set G l h) ≤
        #((c3Set G l h).filter fun t ↦ uOf G l h t ∈ U_low) + #W :=
      (card_le_card hcov_c3).trans (card_union_le _ _)
    have hW_common : ∀ t' ∈ W, ∃ w ∈ S₀ ∩ nonLowVertices G l, w ≠ h ∧
        ∃ f₂ ∈ G.edges, uOf G l h t' ∈ f₂ ∧ w ∈ f₂ ∧ h ∉ f₂ := by
      intro t' ht'W
      rcases mem_filter.mp ht'W with ⟨ht'_c3, hu'_notU⟩
      rcases mem_filter.mp ht'_c3 with ⟨ht'_hub, hz'Nh⟩
      have cfg' := r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht'_hub
      have hu'_not_cl : uOf G l h t' ∉ closedNhbd G {u₀} := fun hm ↦
        hu'_notU (mem_union_left _ hm)
      rcases exists_common_non_h_neighbor_of_badPairs hsat (c3_isBadPair hsat cfg₀ hz₀Nh)
          (c3_isBadPair hsat cfg' hz'Nh) hu'_not_cl with
        ⟨w, ⟨f₁, hf₁G, hu₀f₁, hwf₁, hhf₁, hwu₀⟩, ⟨f₂, hf₂G, hu'f₂, hwf₂, hhf₂, hwu'⟩⟩
      have hwS₀ : w ∈ S₀ := by
        rcases hu₀_edges f₁ hf₁G hu₀f₁ with hE | hE | hE | hE | hE
        · exact absurd (hE ▸ by simp : h ∈ f₁) hhf₁
        · rw [hE] at hwf₁
          have hwzt : w ∈ ({z₀, t₀} : Finset V) := by simpa [hwu₀] using hwf₁
          exact mem_union_left _ hwzt
        · exact absurd (hE ▸ by simp : h ∈ f₁) hhf₁
        · exact absurd (hE ▸ by simp : h ∈ f₁) hhf₁
        · exact mem_union_right _ (mem_erase.mpr ⟨hwu₀, hE ▸ hwf₁⟩)
      have hwNotL : w ∉ lowVertices G l := fun hwL ↦
        hu'_notU (mem_union_right _ (mem_nhbdUnion_iff.mpr
          ⟨w, mem_inter.mpr ⟨hwS₀, hwL⟩,
            mem_openNhbd_singleton_iff.mpr ⟨hwu'.symm, f₂, hf₂G, hu'f₂, hwf₂⟩⟩))
      have hwM : w ∈ nonLowVertices G l := (mem_low_or_nonLow G l w).resolve_left hwNotL
      exact ⟨w, mem_inter.mpr ⟨hwS₀, hwM⟩, fun hEq ↦ hhf₁ (hEq ▸ hwf₁),
        f₂, hf₂G, hu'f₂, hwf₂, hhf₂⟩
    have hS₀M_le : #(S₀ ∩ nonLowVertices G l) ≤ 1 := by
      have hsub : S₀ ∩ nonLowVertices G l ⊆ e₅₀ ∩ nonLowVertices G l := by
        intro x hx
        rcases mem_inter.mp hx with ⟨hxS₀, hxM⟩
        rcases mem_union.mp hxS₀ with hxzt | hxer
        · exfalso
          simp only [mem_insert, mem_singleton] at hxzt
          rcases hxzt with rfl | rfl
          · exact ne_of_low_nonLow cfg₀.hzL hxM rfl
          · exact ne_of_low_nonLow cfg₀.htL hxM rfl
        · exact mem_inter.mpr ⟨mem_of_mem_erase hxer, hxM⟩
      exact (card_le_card hsub).trans (cfg₀.hunu.card_inter_nonLowVertices_le_one he₅₀G hu₀e₅₀)
    have hcard_W : #W ≤ 16 * l ^ 2 + 12 * l := by
      by_cases hWne : W.Nonempty
      · rcases hWne with ⟨t₁, ht₁W⟩
        rcases hW_common t₁ ht₁W with ⟨w₀, hw₀_mem, hw₀h, _⟩
        have hw₀M : w₀ ∈ nonLowVertices G l := (mem_inter.mp hw₀_mem).2
        have hw_uniq : ∀ w ∈ S₀ ∩ nonLowVertices G l, w = w₀ :=
          fun w hw ↦ card_le_one.mp hS₀M_le w hw w₀ hw₀_mem
        refine card_c3_wSet_le hsat hhub hl hn hhM hw₀M hw₀h (filter_subset _ _) fun t' ht'W ↦ ?_
        rcases hW_common t' ht'W with ⟨w, hw_mem, _, f₂, hf₂G, hu'f₂, hwf₂, hhf₂⟩
        exact ⟨f₂, hf₂G, hu'f₂, hw_uniq w hw_mem ▸ hwf₂, hhf₂⟩
      · rw [not_nonempty_iff_eq_empty.mp hWne]
        simp
    omega
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

end Case3

/-! ### 6. Lemma 6.6: `#(garbageR9 G l) ≤ 60 * l ^ 3` -/

section MainBound

variable {V : Type*}

private lemma card_r9ForHub_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h : V} (hhM : h ∈ nonLowVertices G l) :
    #(r9ForHub G l h) ≤ 30 * l ^ 3 := by
  have hcov : r9ForHub G l h ⊆ c1Set G l h ∪ c3Set G l h := by
    intro t ht
    by_cases hzNh : zOf G l h t ∈ openNhbd G {h}
    · by_cases he₃ : ({h, uOf G l h t, zOf G l h t} : Finset V) ∈ G.edges
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, he₃⟩)
      · exfalso
        exact case2_impossible hsat (r9Config_of_mem_r9ForHub hsat hhub hl hn hhM ht) he₃ hzNh
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hzNh⟩)
  have hc1 := card_c1Set_le hsat hhub hl hn hhM
  have hc3 := card_c3Set_le hsat hhub hl hn hhM
  have htot : #(r9ForHub G l h) ≤ #(c1Set G l h) + #(c3Set G l h) :=
    (card_le_card hcov).trans (card_union_le _ _)
  have hl2 : 81 ≤ l ^ 2 := by nlinarith
  have hl3 : 9 * l ^ 2 ≤ l ^ 3 := by nlinarith
  nlinarith

/-- In any `C_3^{(3)}`-saturated `3`-uniform hypergraph `G` with a good hub set `hubSet G l`,
`9 ≤ l`, and `l ^ 3 ≤ |V|`, the set `garbageR9 G l` of `1`-flat `2`-vertices outside `bfR8' G l`
that are double neighbors with an unsupported `5`-vertex outside `bfR8' G l` has cardinality at
most `60 * l ^ 3`. -/
theorem card_garbageR9_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    #(garbageR9 G l) ≤ 60 * l ^ 3 := by
  rcases exists_pair_eq_hubSet hhub with ⟨x, hxH, y, hyH, hhub_eq⟩
  have hHM := highVertices_subset_nonLowVertices G (by omega) hn
  have hxM : x ∈ nonLowVertices G l := hHM hxH
  have hyM : y ∈ nonLowVertices G l := hHM hyH
  have hcov : garbageR9 G l ⊆ r9ForHub G l x ∪ r9ForHub G l y := by
    intro t ht
    rcases exists_r9Config_of_mem_garbageR9 hsat hhub hl hn ht with ⟨h, hhHub, hhNt, _, _⟩
    rw [hhub_eq] at hhHub
    rcases mem_insert.mp hhHub with rfl | hh_y
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hhNt⟩)
    · rw [mem_singleton.mp hh_y] at hhNt
      exact mem_union_right _ (mem_filter.mpr ⟨ht, hhNt⟩)
  have hx_le := card_r9ForHub_le hsat hhub hl hn hxM
  have hy_le := card_r9ForHub_le hsat hhub hl hn hyM
  have htot := (card_le_card hcov).trans (card_union_le _ _)
  omega

end MainBound

end Papers.arxiv_2202_07149

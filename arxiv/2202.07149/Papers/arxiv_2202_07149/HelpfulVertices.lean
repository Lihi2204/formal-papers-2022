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

public import Papers.arxiv_2202_07149.HelpfulCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Helpful Vertices: Rich Pairs and Exceptional Edges

Formalizes Lemma 6.9 (`isHelpful_of_isRichPair`) and Claim 6.10
(`isHelpful_of_isExceptionalWithException`) of Section 6 (`arXiv:2202.07149`), building on
`HelpfulCore`.

## Main declarations

- `Papers.arxiv_2202_07149.isHelpful_of_isRichPair`
- `Papers.arxiv_2202_07149.isHelpful_of_isExceptionalWithException`

## Source correspondence

References to `saturation_for_3uniform_loose_3cycle.tex`
(`arXiv:2202.07149`):
-  (lines 1236–1291): `isHelpful_of_isRichPair`.
-  (lines 1293–1306):
  `isHelpful_of_isExceptionalWithException`.

## Formalization Notes

-  (lines 1266, 1274): `a ≠ h` follows from
  `IsBadPair G h u` in Case 2.2; in Case 3.1 when `d(u, z) = 1`, `h'z, h'u` (not `uz`) are the bad
  pairs used with `u ∉ R₅`, and when `2 ≤ d(u, z)` the `1`-flat `2`-neighbor link contradiction
  shows `u` is directly helpful without invoking `R₅`.
-  (lines 1298–1305): `G.degree z ≠ 2` follows from
  , and `d(vz) = d(z) = 3` gives `d(v) ≥ 5` via .
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Local Hypergraph, Garbage-Exclusion, and Discharging Helpers -/

section LocalHelpers

section PureHypergraph

variable {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}

private lemma triple_132 (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by ext x; simp; tauto
private lemma triple_213 (a b c : V) : ({a, b, c} : Finset V) = {b, a, c} := by ext x; simp; tauto
private lemma edge_132 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({a, c, b} : Finset V) ∈ G.edges := triple_132 a b c ▸ he
private lemma edge_213 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({b, a, c} : Finset V) ∈ G.edges := triple_213 a b c ▸ he
private lemma edge_231 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({b, c, a} : Finset V) ∈ G.edges :=
  (by ext x; simp; tauto : ({a, b, c} : Finset V) = {b, c, a}) ▸ he
private lemma edge_312 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({c, a, b} : Finset V) ∈ G.edges :=
  (by ext x; simp; tauto : ({a, b, c} : Finset V) = {c, a, b}) ▸ he

private lemma edge_eq_of_mem_three {e : Finset V} {a b c : V} (he : e ∈ G.edges)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    e = {a, b, c} := by
  rcases exists_third_of_mem_edges he ha hb hab with ⟨w, _, _, rfl⟩
  rw [show c = w by simpa [hac.symm, hbc.symm] using hc]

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
  rcases one_lt_card.mp (by omega : 1 < #(G.edges.filter ({a, b} ⊆ ·))) with ⟨g₁, hg₁, g₂, hg₂, hn⟩
  have ⟨g, hgf, hne⟩ : ∃ g ∈ G.edges.filter ({a, b} ⊆ ·), g ≠ e₀ :=
    if h1 : g₁ = e₀ then ⟨g₂, hg₂, fun h2 ↦ hn (h1.trans h2.symm)⟩ else ⟨g₁, hg₁, h1⟩
  rcases mem_filter.mp hgf with ⟨hgG, hsub⟩
  exact ⟨g, hgG, hne, hsub (by simp), hsub (by simp)⟩

private lemma exists_second_partner_of_codegree_two {h u t : V} (hhu : h ≠ u)
    (he : ({h, u, t} : Finset V) ∈ G.edges) (hcod : G.codegree {h, u} = 2) :
    ∃ w : V, w ≠ h ∧ w ≠ u ∧ w ≠ t ∧ ({h, u, w} : Finset V) ∈ G.edges ∧
      ∀ g ∈ G.edges, h ∈ g → u ∈ g → g = {h, u, t} ∨ g = {h, u, w} := by
  have he_f : ({h, u, t} : Finset V) ∈ G.edges.filter ({h, u} ⊆ ·) :=
    mem_filter.mpr ⟨he, by simp [insert_subset_iff]⟩
  have hdiff : #((G.edges.filter ({h, u} ⊆ ·)) \ {{h, u, t}}) = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr he_f), ← codegree_def, hcod, card_singleton]
  rcases card_eq_one.mp hdiff with ⟨e₂, he₂Eq⟩
  rcases mem_sdiff.mp (he₂Eq ▸ mem_singleton_self e₂) with ⟨he₂_filt, he₂_ne_s⟩
  rcases mem_filter.mp he₂_filt with ⟨he₂G, hsub₂⟩
  rcases exists_third_of_mem_edges he₂G (hsub₂ (by simp)) (hsub₂ (by simp)) hhu with
    ⟨w, hwh, hwu, rfl⟩
  refine ⟨w, hwh, hwu, fun hEq ↦ he₂_ne_s (by simp [hEq]), he₂G, fun g hgG hhg hug ↦ ?_⟩
  by_cases hEq : g = {h, u, t}
  · exact Or.inl hEq
  · exact Or.inr <| mem_singleton.mp <| he₂Eq ▸ mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hgG, insert_subset_iff.mpr ⟨hhg, singleton_subset_iff.mpr hug⟩⟩,
        by simp [hEq]⟩

private lemma edges_of_deg_two {v : V} {e₁ e₂ : Finset V} (hd : G.degree v = 2) (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ := by
  have hinc : G.incEdges v = {e₁, e₂} := incEdges_eq_of_subset_card
    (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ mem_incEdges_iff.mpr ⟨he₁, hv₁⟩)
      fun hp' ↦ (mem_singleton.mp hp') ▸ mem_incEdges_iff.mpr ⟨he₂, hv₂⟩)
    (by rw [card_pair h12, hd])
  simpa using (hinc ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩ : g ∈ ({e₁, e₂} : Finset (Finset V)))

private lemma incEdges_of_deg_four {v : V} {e₁ e₂ e₃ e₄ : Finset V} (hd : G.degree v = 4)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄) (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄)
    (h34 : e₃ ≠ e₄) (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    (he₃ : e₃ ∈ G.edges) (hv₃ : v ∈ e₃) (he₄ : e₄ ∈ G.edges) (hv₄ : v ∈ e₄) :
    G.incEdges v = {e₁, e₂, e₃, e₄} :=
  incEdges_eq_of_subset_card
    (fun p hp ↦ by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl
      exacts [mem_incEdges_iff.mpr ⟨he₁, hv₁⟩, mem_incEdges_iff.mpr ⟨he₂, hv₂⟩,
        mem_incEdges_iff.mpr ⟨he₃, hv₃⟩, mem_incEdges_iff.mpr ⟨he₄, hv₄⟩])
    (by rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]), card_pair h34, hd])

private lemma eq_of_codegree_eq_one {a b : V} {e₁ e₂ : Finset V} (hcod : G.codegree {a, b} = 1)
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (ha₂ : a ∈ e₂) (hb₂ : b ∈ e₂) : e₁ = e₂ := by
  by_contra hne; have := two_le_codegree_of_two_edges he₁ he₂ hne ha₁ hb₁ ha₂ hb₂; omega

private lemma three_le_codegree_of_three_edges (u v : V) {e₁ e₂ e₃ : Finset V}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (he₃ : e₃ ∈ G.edges)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁)
    (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) (hu₃ : u ∈ e₃) (hv₃ : v ∈ e₃) : 3 ≤ G.codegree {u, v} := by
  rw [codegree_def]
  have hle := card_le_card (show ({e₁, e₂, e₃} : Finset _) ⊆ G.edges.filter ({u, v} ⊆ ·) from
    fun e he ↦ by
      simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl
      exacts [mem_filter.mpr ⟨he₁, insert_subset_iff.mpr ⟨hu₁, singleton_subset_iff.mpr hv₁⟩⟩,
        mem_filter.mpr ⟨he₂, insert_subset_iff.mpr ⟨hu₂, singleton_subset_iff.mpr hv₂⟩⟩,
        mem_filter.mpr ⟨he₃, insert_subset_iff.mpr ⟨hu₃, singleton_subset_iff.mpr hv₃⟩⟩])
  rwa [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at hle

private lemma four_le_degree_of_four_edges {v : V} {e₁ e₂ e₃ e₄ : Finset V}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (he₃ : e₃ ∈ G.edges) (he₄ : e₄ ∈ G.edges)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄) (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄)
    (h34 : e₃ ≠ e₄) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) (hv₃ : v ∈ e₃) (hv₄ : v ∈ e₄) :
    4 ≤ G.degree v := by
  rw [degree_def]
  have hle := card_le_card (show ({e₁, e₂, e₃, e₄} : Finset _) ⊆ G.incEdges v from fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl
    exacts [mem_incEdges_iff.mpr ⟨he₁, hv₁⟩, mem_incEdges_iff.mpr ⟨he₂, hv₂⟩,
      mem_incEdges_iff.mpr ⟨he₃, hv₃⟩, mem_incEdges_iff.mpr ⟨he₄, hv₄⟩])
  rwa [card_insert_of_notMem (by simp [h12, h13, h14]),
    card_insert_of_notMem (by simp [h23, h24]), card_pair h34] at hle

end PureHypergraph

section FiniteHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}

private lemma bfR4'_subset_bfR9' (G : UniformHypergraph 3 V) (l : ℕ) : bfR4' G l ⊆ bfR9' G l :=
  (bfR4'_subset_bfR5' G l).trans <| (bfR5'_subset_bfR6' G l).trans <|
    (bfR6'_subset_bfR7' G l).trans <| (bfR7'_subset_bfR8' G l).trans (bfR8'_subset_bfR9' G l)

private lemma notMem_bfR4_of_adj {u w : V} (huL : u ∈ lowVertices G l) (huR4 : u ∉ bfR4' G l)
    (hw8 : G.degree w ≤ 8) (hadj : w ∈ openNhbd G {u}) : w ∉ bfR4 G l :=
  notMem_of_adj_notMem_expandGarbage huL (bfR4'_def G l ▸ huR4) hw8 hadj

private lemma isGoodPair_of_notMem_bfR4 {h z : V} (hhM : h ∈ nonLowVertices G l) (hhz : h ≠ z)
    (hdz : G.degree z ≤ 8) (hother : openNhbd G {z} \ {h} ⊆ lowVertices G l)
    (hzR4 : z ∉ bfR4 G l) : IsGoodPair G h z := by
  by_contra hng
  have hbad : IsBadPair G z h := isBadPair_iff.mpr ⟨hhz.symm, fun hg ↦ hng hg.symm⟩
  have h24 : bfR2 G l ⊆ bfR4 G l := (bfR2_subset_bfR2' G l).trans <|
    (bfR2'_subset_bfR3 G l).trans <| (bfR3_subset_bfR3' G l).trans (bfR3'_subset_bfR4 G l)
  exact hzR4 <| h24 <| garbageR2_subset_bfR2 G l <| mem_garbageR2_iff.mpr
    ⟨hdz, fun hm ↦ hzR4 (h24 (bfR1'_subset_bfR2 G l hm)), h, hhM, hbad, hother⟩

private lemma codegree_lt_degree_of_notMem_bfR4 {h x : V}
    (hhM : h ∈ nonLowVertices G l) (hdx : G.degree x ≤ 8) (hxR4 : x ∉ bfR4 G l) :
    G.codegree {h, x} < G.degree x := by
  have hle := codegree_pair_le_degree_right G h x; by_contra hge
  exact hxR4 <| garbageR4_subset_bfR4 G l <| mem_garbageR4_iff.mpr
    ⟨hdx, fun hm ↦ hxR4 (bfR3'_subset_bfR4 G l hm), h, hhM, by omega⟩

private lemma not_isKFlat_one_of_two_le_codegree {h x : V}
    (hhM : h ∈ nonLowVertices G l) (hcod : 2 ≤ G.codegree {h, x}) : ¬ IsKFlat G l 1 x := fun hf ↦ by
  have hm : G.codegree {h, x} ≤ mWeight G l x := by
    rw [mWeight_eq_sum_codegree]
    exact single_le_sum (f := fun m ↦ G.codegree {m, x}) (fun _ _ ↦ Nat.zero_le _) hhM
  have := (isKFlat_iff.mp hf).2; omega

private lemma not_isKFlat_one_of_codegree_one_notMem_bfR4' {h u x : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (huR4 : u ∉ bfR4' G l)
    (hux : u ≠ x) (he : ({h, u, x} : Finset V) ∈ G.edges)
    (hcod : G.codegree {h, u} = 1) (hdx : G.degree x ≤ 8) : ¬ IsKFlat G l 1 x := fun hfx ↦ by
  have hxR4 := notMem_bfR4_of_adj huL huR4 hdx
    (mem_openNhbd_singleton_iff.mpr ⟨hux.symm, {h, u, x}, he, by simp, by simp⟩)
  have h34 : bfR3 G l ⊆ bfR4 G l := (bfR3_subset_bfR3' G l).trans (bfR3'_subset_bfR4 G l)
  exact hxR4 <| h34 <| garbageR3_subset_bfR3 G l <| mem_garbageR3_iff.mpr
    ⟨hdx, fun hm ↦ hxR4 (h34 (bfR2'_subset_bfR3 G l hm)), hfx, h, hhM, u, huL, hux.symm,
      edge_132 he, hcod⟩

private lemma isKFlat_one_of_deg_two_ml_low {h u z a b : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hzL : z ∈ lowVertices G l)
    (haL : a ∈ lowVertices G l) (hbL : b ∈ lowVertices G l)
    (he₁ : ({h, u, z} : Finset V) ∈ G.edges) (he₂ : ({z, a, b} : Finset V) ∈ G.edges)
    (hne : ({h, u, z} : Finset V) ≠ {z, a, b}) (hdz : G.degree z = 2) : IsKFlat G l 1 z := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hinc_z : G.incEdges z = {{h, u, z}, {z, a, b}} := incEdges_eq_of_subset_card
    (fun g hg ↦ (mem_insert.mp hg).elim (· ▸ mem_incEdges_iff.mpr ⟨he₁, by simp⟩)
      fun hg' ↦ (mem_singleton.mp hg') ▸ mem_incEdges_iff.mpr ⟨he₂, by simp⟩)
    (by rw [card_pair hne, hdz])
  have h1 : ({h, u, z} : Finset V) ∩ nonLowVertices G l = {h} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, hxM⟩ ↦ hx.elim id fun hx' ↦ hx'.elim
      (fun h1 ↦ absurd (h1 ▸ hxM) (disjoint_left.mp hdisj huL))
      (fun h2 ↦ absurd (h2 ▸ hxM) (disjoint_left.mp hdisj hzL)),
      fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hhM⟩⟩
  have h0 : ({z, a, b} : Finset V) ∩ nonLowVertices G l = ∅ := eq_empty_iff_forall_notMem.mpr
    fun x hx ↦ by
      rcases mem_inter.mp hx with ⟨hxe, hxM⟩; simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hxM
  refine isKFlat_iff.mpr ⟨hzL, ?_⟩
  rw [mWeight_def, hinc_z, sum_pair hne, h1, h0, card_singleton, card_empty]

private lemma partner_mem_low_of_isUnsupported {h u w : V}
    (hhM : h ∈ nonLowVertices G l) (huns : IsUnsupported G l u) (hhw : h ≠ w)
    (he : ({h, u, w} : Finset V) ∈ G.edges) : w ∈ lowVertices G l := by
  by_contra hwNotL
  have hwM : w ∈ nonLowVertices G l := by
    rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ w, hwNotL⟩
  have := huns.card_inter_nonLowVertices_le_one he (by simp)
  have := two_inter_of_two_mem (s := nonLowVertices G l)
    (g := {h, u, w}) (by simp) hhM (by simp) hwM hhw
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
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l)
    (isUnsupported_iff.mp huns).1 (hEq ▸ hhM)
  have he₁_f : ({h, u, v₁} : Finset V) ∈ G.edges.filter ({h, u} ⊆ ·) :=
    mem_filter.mpr ⟨he₁, by simp [insert_subset_iff]⟩
  have herase_ge : 2 ≤ #((G.edges.filter ({h, u} ⊆ ·)).erase {h, u, v₁}) := by
    rw [card_erase_of_mem he₁_f, ← codegree_def]; omega
  rcases one_lt_card.mp (by omega : 1 < #((G.edges.filter ({h, u} ⊆ ·)).erase {h, u, v₁})) with
    ⟨e₂, he₂m, e₃, he₃m, he₂₃⟩
  rcases mem_erase.mp he₂m with ⟨he₂_ne₁, he₂f⟩; rcases mem_erase.mp he₃m with ⟨he₃_ne₁, he₃f⟩
  rcases mem_filter.mp he₂f with ⟨he₂G, hsub₂⟩; rcases mem_filter.mp he₃f with ⟨he₃G, hsub₃⟩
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
  have hnot_sub : ¬ openNhbd G {u} \ {h} ⊆ lowVertices G l := fun hsub ↦
    (isBadPair_iff.mp hbad).2 (isGoodPair_of_notMem_bfR4 hhM hbad.ne hdu hsub
      fun hm ↦ huR4 (bfR4_subset_bfR4' G l hm))
  have ⟨h', hh'sd, hh'NotL⟩ : ∃ h' ∈ openNhbd G {u} \ {h}, h' ∉ lowVertices G l := by
    by_contra hall; push Not at hall; exact hnot_sub hall
  rcases mem_sdiff.mp hh'sd with ⟨hh'Nu, hh'ne_s⟩
  have hh'M : h' ∈ nonLowVertices G l := by
    rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ h', hh'NotL⟩
  rcases mem_openNhbd_singleton_iff.mp hh'Nu with ⟨hh'u, e, heG, hh'e, hue⟩
  rcases exists_third_of_mem_edges heG hh'e hue hh'u with ⟨z, hzh', hzu, rfl⟩
  exact ⟨h', hh'M, by simpa using hh'ne_s, z,
    partner_mem_low_of_isUnsupported hh'M huns hzh'.symm heG, hzu.symm, heG⟩

private lemma oneFlatTwoCount_le_degree_sub {v : V} {S : Finset (Finset V)}
    (hS : S ⊆ G.incEdges v)
    (hno : ∀ e ∈ S, ¬ ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) :
    oneFlatTwoCount G l v ≤ G.degree v - #S := by
  classical
  rw [oneFlatTwoCount_def]
  have hle := card_le_card (show ((G.incEdges v).filter fun e ↦
      ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) ⊆ G.incEdges v \ S from fun e he ↦
    mem_sdiff.mpr ⟨(mem_filter.mp he).1, fun heS ↦ hno e heS (mem_filter.mp he).2⟩)
  rwa [card_sdiff_of_subset hS, ← degree_def] at hle

private lemma oneFlatTwoCount_le_degree_sub_two {v : V} {e₁ e₂ : Finset V} (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.incEdges v) (he₂ : e₂ ∈ G.incEdges v)
    (hno₁ : ¬ ∃ t ∈ e₁, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t)
    (hno₂ : ¬ ∃ t ∈ e₂, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) :
    oneFlatTwoCount G l v ≤ G.degree v - 2 := by
  have hle := oneFlatTwoCount_le_degree_sub (S := {e₁, e₂})
    (fun g hg ↦ (mem_insert.mp hg).elim (· ▸ he₁) fun h ↦ (mem_singleton.mp h) ▸ he₂)
    (fun g hg ↦ (mem_insert.mp hg).elim (· ▸ hno₁) fun h ↦ (mem_singleton.mp h) ▸ hno₂)
  rwa [card_pair h12] at hle

private lemma oneFlatTwoCount_le_degree_sub_three {v : V} {e₁ e₂ e₃ : Finset V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : e₁ ∈ G.incEdges v) (he₂ : e₂ ∈ G.incEdges v) (he₃ : e₃ ∈ G.incEdges v)
    (hno₁ : ¬ ∃ t ∈ e₁, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t)
    (hno₂ : ¬ ∃ t ∈ e₂, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t)
    (hno₃ : ¬ ∃ t ∈ e₃, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) :
    oneFlatTwoCount G l v ≤ G.degree v - 3 := by
  have hle := oneFlatTwoCount_le_degree_sub (S := {e₁, e₂, e₃})
    (fun g hg ↦ by
      simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl <;> assumption)
    (fun g hg ↦ by
      simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl <;> assumption)
  rwa [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at hle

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
  have hEq := eq_of_subset_of_card_le hsub (by
    rw [card_sdiff_of_subset hS, ← degree_def]; simpa [oneFlatTwoCount_def, P] using hge)
  have hem : e ∈ (G.incEdges v).filter P := hEq.symm ▸ mem_sdiff.mpr ⟨he, heS⟩
  exact (mem_filter.mp hem).2

private lemma no_oneFlat_two_of_ml_edge {h v w : V}
    (hhM : h ∈ nonLowVertices G l) (hw : ¬ (G.degree w = 2 ∧ IsKFlat G l 1 w)) :
    ¬ ∃ t ∈ ({h, v, w} : Finset V), t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  rintro ⟨t, hte, htv, hdt, hft⟩; simp only [mem_insert, mem_singleton] at hte
  rcases hte with rfl | rfl | rfl
  · exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) (isKFlat_iff.mp hft).1 hhM
  · exact htv rfl
  · exact hw ⟨hdt, hft⟩

private lemma mll_triple_match {h₁ h₂ u₁ u₂ v₁ v₂ : V}
    (hh1 : h₁ ∈ nonLowVertices G l) (hh2 : h₂ ∈ nonLowVertices G l)
    (hu1 : u₁ ∈ lowVertices G l) (hu2 : u₂ ∈ lowVertices G l)
    (hv1 : v₁ ∈ lowVertices G l) (hv2 : v₂ ∈ lowVertices G l)
    (h1 : u₁ ≠ v₁) (heq : ({h₁, u₁, v₁} : Finset V) = {h₂, u₂, v₂}) :
    h₁ = h₂ ∧ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hmh1 : h₁ ∈ ({h₂, u₂, v₂} : Finset V) := heq ▸ by simp
  have hh12 : h₁ = h₂ := by
    simp only [mem_insert, mem_singleton] at hmh1; rcases hmh1 with rfl | rfl | rfl
    exacts [rfl, absurd hh1 (disjoint_left.mp hdisj hu2), absurd hh1 (disjoint_left.mp hdisj hv2)]
  subst hh12
  have hu1h : u₁ ≠ h₁ := fun hEq ↦ disjoint_left.mp hdisj hu1 (hEq ▸ hh1)
  have hv1h : v₁ ≠ h₁ := fun hEq ↦ disjoint_left.mp hdisj hv1 (hEq ▸ hh1)
  have hu1_c : u₁ = u₂ ∨ u₁ = v₂ := by
    simpa [hu1h] using (heq ▸ by simp : u₁ ∈ ({h₁, u₂, v₂} : Finset V))
  have hv1_c : v₁ = u₂ ∨ v₁ = v₂ := by
    simpa [hv1h] using (heq ▸ by simp : v₁ ∈ ({h₁, u₂, v₂} : Finset V))
  refine ⟨rfl, ?_⟩; rcases hu1_c with rfl | rfl <;> rcases hv1_c with rfl | rfl
  exacts [absurd rfl h1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl h1]

private lemma not_isNeedyEdge_of_mll {h u w : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hwL : w ∈ lowVertices G l)
    (huw : u ≠ w) (hnu : ¬ IsNeedyVertex G l u) (hnw : ¬ IsNeedyVertex G l w) :
    ¬ IsNeedyEdge G l {h, u, w} := by
  intro hneedy; rcases isNeedyEdge_iff.mp hneedy with ⟨r, hrw⟩
  rcases isNeedyWithRecipient_iff.mp hrw with ⟨_, h0, hh0, a, haL, hrL, _, heEq, hnr, _⟩
  rcases mll_triple_match hhM hh0 huL haL hwL hrL huw heEq with ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
  exacts [hnw hnr, hnu hnr]

private lemma reasonable_or_richWithRecipient_of_mll {h u w : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hwL : w ∈ lowVertices G l)
    (huw : u ≠ w) (he : ({h, u, w} : Finset V) ∈ G.edges)
    (hnu : ¬ IsNeedyVertex G l u) (hnw : ¬ IsNeedyVertex G l w)
    (hdu : G.degree u ≤ 7) (huns : IsUnsupported G l u) (hnrich : ¬ IsRichPair G l h u) :
    IsReasonableEdge G l {h, u, w} ∨ IsRichWithRecipient G l {h, u, w} u := by
  have hmll : IsMLLEdge G l {h, u, w} := isMLLEdge_iff.mpr ⟨he, h, hhM, u, huL, w, hwL, huw, rfl⟩
  rcases (isMLLEdge_tripartition hmll).1 with hneedy | hrichE | hreas
  · exact absurd hneedy (not_isNeedyEdge_of_mll hhM huL hwL huw hnu hnw)
  · right; rcases isRichEdge_iff.mp hrichE with ⟨r, hrw⟩
    rcases isRichWithRecipient_iff.mp hrw with ⟨_, _, _, h0, hh0, a, haL, hrL, _, heEq, _, _, _, hd⟩
    rcases mll_triple_match hhM hh0 huL haL hwL hrL huw heEq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases hd with hr | ⟨_, hsupp⟩ | hge8
      · exact absurd hr hnrich
      · exact absurd hsupp (isUnsupported_iff.mp huns).2
      · omega
    · exact hrw
  · exact Or.inl hreas

private lemma isReasonableEdge_of_isExceptionalWithException {e : Finset V} {v : V}
    (hexc : IsExceptionalWithException G l e v) : IsReasonableEdge G l e := by
  rcases isExceptionalWithException_iff.mp hexc with
    ⟨heG, h, hhM, u, huL, hvL, hvu, rfl, hdu, _, hdv, _, _⟩
  have hnv : ¬ IsNeedyVertex G l v := fun h' ↦ by
    rcases (isNeedyVertex_iff.mp h').2 with _ | ⟨_, _⟩ <;> omega
  have hnu : ¬ IsNeedyVertex G l u := fun h' ↦ by
    rcases (isNeedyVertex_iff.mp h').2 with _ | ⟨_, _⟩ <;> omega
  refine isReasonableEdge_iff.mpr ⟨isMLLEdge_iff.mpr ⟨heG, h, hhM, v, hvL, u, huL, hvu, rfl⟩,
    not_isNeedyEdge_of_mll hhM hvL huL hvu hnv hnu, fun hrichE ↦ ?_⟩
  rcases isRichEdge_iff.mp hrichE with ⟨r, hrw⟩
  exact (isRichWithRecipient_iff.mp hrw).2.2.1 (isExceptionalEdge_iff.mpr ⟨v, hexc⟩)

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

private lemma two_le_two_rich_add_reas_of_two_or {u : V} {e₁ e₂ : Finset V}
    (he₁ : e₁ ∈ G.incEdges u) (he₂ : e₂ ∈ G.incEdges u) (hne : e₁ ≠ e₂)
    (hreas₁ : IsReasonableEdge G l e₁)
    (hor₂ : IsReasonableEdge G l e₂ ∨ IsRichWithRecipient G l e₂ u) :
    2 ≤ 2 * richCount G l u + reasCount G l u := by
  classical
  rcases hor₂ with hreas₂ | hrich₂
  · have : 2 ≤ reasCount G l u := by
      rw [reasCount_def]
      exact one_lt_card.mpr
        ⟨e₁, mem_filter.mpr ⟨he₁, hreas₁⟩, e₂, mem_filter.mpr ⟨he₂, hreas₂⟩, hne⟩
    omega
  · have : 1 ≤ richCount G l u := by
      rw [richCount_def]; exact card_pos.mpr ⟨e₂, mem_filter.mpr ⟨he₂, hrich₂⟩⟩
    omega

end FiniteHypergraph

end LocalHelpers

/-! ### 2. Lemma 6.9: Rich Vertices Outside `𝐑₉'` Are Helpful -/

section RichVerticesHelpful

variable {V : Type*}

/-- Subcase when `2 ≤ G.codegree {u, z}` (so `z` is a `2`-flat `2`-vertex incident to `{h, u, z}`
and `{h', u, z}`): neither `v₂` nor `v₃` can be a `1`-flat `2`-vertex, so
`oneFlatTwoCount G l u = 0` and `u` is helpful without invoking `garbageR5`. -/
private lemma helpful_of_rich_deg_four_bad_needy_double [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h h' u z a b : V}
    (hhM : h ∈ nonLowVertices G l) (hh'M : h' ∈ nonLowVertices G l) (hh'h : h' ≠ h)
    (huns : IsUnsupported G l u) (hdu4 : G.degree u = 4) (huR4 : u ∉ bfR4' G l)
    (hzL : z ∈ lowVertices G l) (haL : a ∈ lowVertices G l) (hbL : b ∈ lowVertices G l)
    (hua : u ≠ a) (hub : u ≠ b) (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b)
    (he_z : ({h, u, z} : Finset V) ∈ G.edges) (he_a : ({h, u, a} : Finset V) ∈ G.edges)
    (he_b : ({h, u, b} : Finset V) ∈ G.edges) (he_h' : ({h', u, z} : Finset V) ∈ G.edges)
    (hdz2 : G.degree z = 2) (hnfz : ¬ IsKFlat G l 1 z)
    (hu_inc : G.incEdges u = {{h, u, z}, {h, u, a}, {h, u, b}, {h', u, z}}) :
    IsHelpful G l u := by
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hhz : h ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hhM)
  have hha : h ≠ a := fun hEq ↦ disjoint_left.mp hdisj haL (hEq ▸ hhM)
  have hhb : h ≠ b := fun hEq ↦ disjoint_left.mp hdisj hbL (hEq ▸ hhM)
  have hz_edges : ∀ g ∈ G.edges, z ∈ g → g = {h, u, z} ∨ g = {h', u, z} :=
    fun g hg hzg ↦ edges_of_deg_two hdz2 (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hzL).symm
      he_z (by simp) he_h' (by simp) hg hzg
  have hno_flat : ∀ x y : V, y ∈ lowVertices G l →
      u ≠ x → u ≠ y → z ≠ y → x ≠ y → h ≠ x → h ≠ y →
      ({h, u, x} : Finset V) ∈ G.edges → ({h, u, y} : Finset V) ∈ G.edges →
      (∀ g ∈ G.incEdges u, g = {h, u, z} ∨ g = {h, u, x} ∨ g = {h, u, y} ∨ g = {h', u, z}) →
      ¬ (G.degree x = 2 ∧ IsKFlat G l 1 x) := by
    rintro x y hyL hux huy hzy hxy hhx hhy he_x he_y hu_mem ⟨hdx2, hfx1⟩
    have hcod_ux1 : G.codegree {u, x} = 1 := by
      have := codegree_pos_of_edge u x he_x (by simp) (by simp)
      have := not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4' hsat hdu4 huns
        hdx2 hfx1 hux huR4
      omega
    rcases hfx1.exists_unique_nonLow_of_one with
      ⟨h₀, _, _, huniq, _, hoth_x, _, _, _, _, _, _⟩
    have hh₀ : h = h₀ := huniq h hhM
      (mem_openNhbd_singleton_iff.mpr ⟨hhx, {h, u, x}, he_x, by simp, by simp⟩)
    subst hh₀
    have hxR4 := notMem_bfR4_of_adj huL huR4 (by omega)
      (mem_openNhbd_singleton_iff.mpr ⟨hux.symm, {h, u, x}, he_x, by simp, by simp⟩)
    rcases isGoodPair_iff.mp (isGoodPair_of_notMem_bfR4 hhM hhx (by omega) hoth_x hxR4) with
      ⟨f₁, f₂, c, hl_hx⟩
    have hu_un := hl_hx.mem_union_of_not_embeds hsat.not_embeds (edge_132 he_x)
    have hu_not₂ : u ∉ f₂ := fun hu₂ ↦ hl_hx.notMem_right
      ((eq_of_codegree_eq_one hcod_ux1 he_x hl_hx.mem_edges_right (by simp) (by simp)
          hu₂ hl_hx.mem_right) ▸ by simp)
    have hu₁ : u ∈ f₁ := (mem_union.mp hu_un).resolve_right hu_not₂
    have hc₁ := (mem_inter.mp (hl_hx.inter_eq ▸ mem_singleton_self c)).1
    have hc₂ := (mem_inter.mp (hl_hx.inter_eq ▸ mem_singleton_self c)).2
    have hf₁_eq : f₁ = {h, u, y} := by
      rcases hu_mem f₁ (mem_incEdges_iff.mpr ⟨hl_hx.mem_edges_left, hu₁⟩) with
        rfl | rfl | rfl | rfl
      · exfalso; simp only [mem_insert, mem_singleton] at hc₁
        rcases hc₁ with hch | hcu | hcz
        · exact hl_hx.notMem_right (hch ▸ hc₂)
        · exact hu_not₂ (hcu ▸ hc₂)
        · rcases hz_edges f₂ hl_hx.mem_edges_right (hcz ▸ hc₂) with hEq | hEq <;>
            exact hu_not₂ (hEq ▸ by simp)
      · exact absurd (by simp : x ∈ ({h, u, x} : Finset V)) hl_hx.notMem_left
      · rfl
      · exfalso; have := hl_hx.mem_left; simp [hh'h.symm, hhu, hhz] at this
    have hcy : c = y := by
      rw [hf₁_eq] at hc₁; simp only [mem_insert, mem_singleton] at hc₁
      rcases hc₁ with hch | hcu | hcy'
      exacts [absurd (hch ▸ hc₂) hl_hx.notMem_right, absurd (hcu ▸ hc₂) hu_not₂, hcy']
    have hy₂ : y ∈ f₂ := hcy ▸ hc₂
    have hx_edges : ∀ g ∈ G.edges, x ∈ g → g = {h, u, x} ∨ g = f₂ :=
      fun g hg hxg ↦ edges_of_deg_two hdx2
        (fun hEq : ({h, u, x} : Finset V) = f₂ ↦ hl_hx.notMem_right (hEq ▸ by simp))
        he_x (by simp) hl_hx.mem_edges_right hl_hx.mem_right hg hxg
    have hhxy_not : ({h, y, x} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hx_edges _ hm (by simp) with hEq | hEq
      · have : y ∈ ({h, u, x} : Finset V) := hEq ▸ by simp
        simp [hhy.symm, huy.symm, hxy.symm] at this
      · exact hl_hx.notMem_right (hEq ▸ by simp)
    rcases exists_isLink_avoiding_of_two_inter_incident hsat hhy hhx hxy.symm hhxy_not
        (fun g hg hxg ↦ by
          rcases hx_edges g hg hxg with rfl | rfl
          · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hhx
          · exact two_inter_of_two_mem hy₂ (by simp) hl_hx.mem_right (by simp) hxy.symm) with
      ⟨m₁, m₂, q, hl_hy, hx₁, _⟩
    have hu_un' := hl_hy.mem_union_of_not_embeds hsat.not_embeds (edge_132 he_y)
    have hu_not_m₂ : u ∉ m₂ := fun hu₂ ↦ by
      rcases hu_mem m₂ (mem_incEdges_iff.mpr ⟨hl_hy.mem_edges_right, hu₂⟩) with
        rfl | rfl | rfl | rfl
      · exact hl_hy.notMem_right (by simp)
      · exact hl_hy.notMem_right (by simp)
      · exact hl_hy.notMem_right (by simp)
      · have hy_in := hl_hy.mem_right
        have hh'y : h' ≠ y := fun hEq ↦ disjoint_left.mp hdisj hyL (hEq ▸ hh'M)
        simp [hh'y.symm, huy.symm, hzy.symm] at hy_in
    have hu_m₁ : u ∈ m₁ := (mem_union.mp hu_un').resolve_right hu_not_m₂
    have hm₁_eq : m₁ = {h, u, z} := by
      rcases hu_mem m₁ (mem_incEdges_iff.mpr ⟨hl_hy.mem_edges_left, hu_m₁⟩) with
        rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp : x ∈ ({h, u, x} : Finset V)) hx₁
      · exact absurd (by simp : y ∈ ({h, u, y} : Finset V)) hl_hy.notMem_left
      · exfalso; have := hl_hy.mem_left; simp [hh'h.symm, hhu, hhz] at this
    have hq₁ : q ∈ ({h, u, z} : Finset V) :=
      hm₁_eq ▸ (mem_inter.mp (hl_hy.inter_eq ▸ mem_singleton_self q)).1
    have hq₂ : q ∈ m₂ := (mem_inter.mp (hl_hy.inter_eq ▸ mem_singleton_self q)).2
    simp only [mem_insert, mem_singleton] at hq₁; rcases hq₁ with hqh | hqu | hqz
    · exact hl_hy.notMem_right (hqh ▸ hq₂)
    · exact hu_not_m₂ (hqu ▸ hq₂)
    · rcases hz_edges m₂ hl_hy.mem_edges_right (hqz ▸ hq₂) with hEq | hEq <;>
        exact hu_not_m₂ (hEq ▸ by simp)
  have hu_mem : ∀ g ∈ G.incEdges u,
      g = {h, u, z} ∨ g = {h, u, a} ∨ g = {h, u, b} ∨ g = {h', u, z} := fun g hg ↦ by
    simpa using (hu_inc ▸ hg : g ∈ ({{h, u, z}, {h, u, a}, {h, u, b}, {h', u, z}} : Finset _))
  have hnf_a := hno_flat a b hbL hua hub hzb hab hha hhb he_a he_b hu_mem
  have hnf_b := hno_flat b a haL hub hua hza hab.symm hhb hha he_b he_a
    (fun g hg ↦ by rcases hu_mem g hg with h1 | h2 | h3 | h4 <;> tauto)
  have hfl0 : oneFlatTwoCount G l u ≤ G.degree u - G.degree u := by
    have hle := oneFlatTwoCount_le_degree_sub (S := G.incEdges u) Subset.rfl fun g hg ↦ by
      rcases hu_mem g hg with rfl | rfl | rfl | rfl
      exacts [no_oneFlat_two_of_ml_edge hhM (fun ⟨_, hf1⟩ ↦ hnfz hf1),
        no_oneFlat_two_of_ml_edge hhM hnf_a, no_oneFlat_two_of_ml_edge hhM hnf_b,
        no_oneFlat_two_of_ml_edge hh'M (fun ⟨_, hf1⟩ ↦ hnfz hf1)]
    rwa [← degree_def] at hle
  exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩

private lemma helpful_of_rich_deg_four_bad_needy [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h h' u v₁ v₂ v₃ z : V}
    (hhM : h ∈ nonLowVertices G l) (hh'M : h' ∈ nonLowVertices G l) (hh'h : h' ≠ h)
    (huns : IsUnsupported G l u) (hdu4 : G.degree u = 4)
    (huR4 : u ∉ bfR4' G l) (hu_not_gR5 : u ∉ garbageR5 G l) (hbad_hu : IsBadPair G h u)
    (hv₁L : v₁ ∈ lowVertices G l) (hv₂L : v₂ ∈ lowVertices G l) (hv₃L : v₃ ∈ lowVertices G l)
    (huv₁ : u ≠ v₁) (huv₂ : u ≠ v₂) (huv₃ : u ≠ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (he₁ : ({h, u, v₁} : Finset V) ∈ G.edges) (he₂ : ({h, u, v₂} : Finset V) ∈ G.edges)
    (he₃ : ({h, u, v₃} : Finset V) ∈ G.edges)
    (hzL : z ∈ lowVertices G l) (huz : u ≠ z) (he_h' : ({h', u, z} : Finset V) ∈ G.edges)
    (hcod_h'u1 : G.codegree {h', u} = 1) (hnz : IsNeedyVertex G l z)
    (hu_inc : G.incEdges u = {{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, {h', u, z}}) :
    IsHelpful G l u := by
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hhz : h ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hhM)
  have hh'u : h' ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh'M)
  have hh'z : h' ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hh'M)
  have hdz8 : G.degree z ≤ 8 := by rcases (isNeedyVertex_iff.mp hnz).2 with _ | ⟨_, _⟩ <;> omega
  have hnfz := not_isKFlat_one_of_codegree_one_notMem_bfR4' hh'M huL huR4 huz he_h' hcod_h'u1 hdz8
  have hdz2 : G.degree z = 2 := (isNeedyVertex_iff.mp hnz).2.resolve_right fun ⟨_, hf1⟩ ↦ hnfz hf1
  have hzR4 := notMem_bfR4_of_adj huL huR4 (by omega)
    (mem_openNhbd_singleton_iff.mpr ⟨huz.symm, {h', u, z}, he_h', by simp, by simp⟩)
  have hcod_h'z1 : G.codegree {h', z} = 1 := by
    have := codegree_pos_of_edge h' z he_h' (by simp) (by simp)
    have := codegree_lt_degree_of_notMem_bfR4 hh'M (by omega) hzR4; omega
  by_cases hcod_uz2 : 2 ≤ G.codegree {u, z}
  · rcases exists_other_edge_on_pair {h', u, z} hcod_uz2 with
      ⟨e_uz, he_uzG, he_uz_ne, hue_uz, hze_uz⟩
    have hm : e_uz ∈ ({{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, {h', u, z}} : Finset _) :=
      hu_inc ▸ mem_incEdges_iff.mpr ⟨he_uzG, hue_uz⟩
    simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl | rfl
    · have hzv₁ : z = v₁ := by simpa [hhz.symm, huz.symm] using hze_uz
      subst v₁; exact helpful_of_rich_deg_four_bad_needy_double hsat hhM hh'M hh'h huns hdu4 huR4
        hzL hv₂L hv₃L huv₂ huv₃ hv₁₂ hv₁₃ hv₂₃ he₁ he₂ he₃ he_h' hdz2 hnfz hu_inc
    · have hzv₂ : z = v₂ := by simpa [hhz.symm, huz.symm] using hze_uz
      subst v₂
      have hperm : ({{h, u, v₁}, {h, u, z}, {h, u, v₃}, {h', u, z}} : Finset (Finset V)) =
          {{h, u, z}, {h, u, v₁}, {h, u, v₃}, {h', u, z}} := insert_comm {h, u, v₁} {h, u, z} _
      exact helpful_of_rich_deg_four_bad_needy_double hsat hhM hh'M hh'h huns hdu4 huR4
        hzL hv₁L hv₃L huv₁ huv₃ hv₁₂.symm hv₂₃ hv₁₃ he₂ he₁ he₃ he_h' hdz2 hnfz (hperm ▸ hu_inc)
    · have hzv₃ : z = v₃ := by simpa [hhz.symm, huz.symm] using hze_uz
      subst v₃
      have hperm : ({{h, u, v₁}, {h, u, v₂}, {h, u, z}, {h', u, z}} : Finset (Finset V)) =
          {{h, u, z}, {h, u, v₁}, {h, u, v₂}, {h', u, z}} :=
        (congrArg (insert {h, u, v₁}) (insert_comm {h, u, v₂} {h, u, z} _)).trans
          (insert_comm {h, u, v₁} {h, u, z} _)
      exact helpful_of_rich_deg_four_bad_needy_double hsat hhM hh'M hh'h huns hdu4 huR4
        hzL hv₁L hv₂L huv₁ huv₂ hv₁₃.symm hv₂₃.symm hv₁₂ he₃ he₁ he₂ he_h' hdz2 hnfz
        (hperm ▸ hu_inc)
    · exact absurd rfl he_uz_ne
  · exfalso
    have hcod_uz1 : G.codegree {u, z} = 1 := by
      have := codegree_pos_of_edge u z he_h' (by simp) (by simp); omega
    have hbad_h'u := isBadPair_of_edge_codegree_le_one hsat hh'u he_h' (by omega) (by omega)
    have hbad_h'z := isBadPair_of_edge_codegree_le_one hsat hh'z (edge_132 he_h') (by omega)
      (by rw [codegree_comm]; omega)
    have ⟨a, b, _, ha_out, hb_out, he_uab, he_zab⟩ :
        ∃ a b : V, a ≠ b ∧ a ∉ ({h', u, z} : Finset V) ∧ b ∉ ({h', u, z} : Finset V) ∧
          ({u, a, b} : Finset V) ∈ G.edges ∧ ({z, a, b} : Finset V) ∈ G.edges := by
      by_contra hno; exact hu_not_gR5 (mem_garbageR5_iff.mpr
        ⟨by omega, huR4, h', hh'M, z, huz, he_h', hdz2, hcod_uz1, hbad_h'u, hbad_h'z, hno⟩)
    have hh_in_ab : h ∈ ({a, b} : Finset V) := by
      have hm : ({u, a, b} : Finset V) ∈
          ({{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, {h', u, z}} : Finset _) :=
        hu_inc ▸ mem_incEdges_iff.mpr ⟨he_uab, by simp⟩
      have hh_uab : h ∈ ({u, a, b} : Finset V) := by
        simp only [mem_insert, mem_singleton] at hm; rcases hm with hEq | hEq | hEq | hEq
        exacts [hEq.symm ▸ by simp, hEq.symm ▸ by simp, hEq.symm ▸ by simp, by
          exfalso; have hh'_in : h' ∈ ({u, a, b} : Finset V) := hEq.symm ▸ by simp
          simp only [mem_insert, mem_singleton] at hh'_in; rcases hh'_in with rfl | rfl | rfl
          exacts [hh'u rfl, ha_out (by simp), hb_out (by simp)]]
      simpa [hhu] using hh_uab
    have hua : u ≠ a := fun hEq ↦ ha_out (by simp [hEq])
    have hub : u ≠ b := fun hEq ↦ hb_out (by simp [hEq])
    have hu_not_zab : u ∉ ({z, a, b} : Finset V) := by simp [huz, hua, hub]
    have hz_edges : ∀ g ∈ G.edges, z ∈ g → g = {h', u, z} ∨ g = {z, a, b} :=
      fun g hg hzg ↦ edges_of_deg_two hdz2
        (fun hEq : ({h', u, z} : Finset V) = {z, a, b} ↦ hu_not_zab (hEq ▸ by simp))
        he_h' (by simp) he_zab (by simp) hg hzg
    have hhuz_not : ({h, u, z} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hz_edges _ hm (by simp) with hEq | hEq
      · have : h ∈ ({h', u, z} : Finset V) := hEq ▸ by simp
        simp [hh'h.symm, hhu, hhz] at this
      · exact hu_not_zab (hEq ▸ by simp)
    rcases exists_isLink_avoiding_of_two_inter_incident hsat hhu hhz huz hhuz_not
        (fun g hg hzg ↦ by
          rcases hz_edges g hg hzg with rfl | rfl
          · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huz
          · exact two_inter_of_two_mem (by simp [hh_in_ab]) (by simp) (by simp) (by simp) hhz) with
      ⟨p₁, p₂, q, hl, _, _⟩
    exact (isBadPair_iff.mp hbad_hu).2 (isGoodPair_iff.mpr ⟨p₁, p₂, q, hl⟩)

private lemma helpful_of_rich_deg_four_bad_case32 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h h' u w₁ w₂ w₃ z : V}
    (hhM : h ∈ nonLowVertices G l) (hh'M : h' ∈ nonLowVertices G l) (hh'h : h' ≠ h)
    (hrich : IsRichPair G l h u) (huns : IsUnsupported G l u) (hdu4 : G.degree u = 4)
    (huR9 : u ∉ bfR9' G l)
    (hw₁L : w₁ ∈ lowVertices G l) (hw₂L : w₂ ∈ lowVertices G l) (hw₃L : w₃ ∈ lowVertices G l)
    (huw₁ : u ≠ w₁) (huw₂ : u ≠ w₂) (huw₃ : u ≠ w₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (he₁ : ({h, u, w₁} : Finset V) ∈ G.edges) (he₂ : ({h, u, w₂} : Finset V) ∈ G.edges)
    (he₃ : ({h, u, w₃} : Finset V) ∈ G.edges)
    (hzL : z ∈ lowVertices G l) (he_h' : ({h', u, z} : Finset V) ∈ G.edges)
    (hu_inc : G.incEdges u = {{h, u, w₁}, {h, u, w₂}, {h, u, w₃}, {h', u, z}})
    (hnf₁ : ¬ (G.degree w₁ = 2 ∧ IsKFlat G l 1 w₁))
    (hnfz : ¬ (G.degree z = 2 ∧ IsKFlat G l 1 z))
    (hor_h' : IsReasonableEdge G l {h', u, z} ∨ IsRichWithRecipient G l {h', u, z} u) :
    IsHelpful G l u := by
  classical
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hhw₁ : h ≠ w₁ := fun hEq ↦ disjoint_left.mp hdisj hw₁L (hEq ▸ hhM)
  have hhw₂ : h ≠ w₂ := fun hEq ↦ disjoint_left.mp hdisj hw₂L (hEq ▸ hhM)
  have hhw₃ : h ≠ w₃ := fun hEq ↦ disjoint_left.mp hdisj hw₃L (hEq ▸ hhM)
  have hh'u : h' ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh'M)
  have he₁_inc : ({h, u, w₁} : Finset V) ∈ G.incEdges u := mem_incEdges_iff.mpr ⟨he₁, by simp⟩
  have he_h'_inc : ({h', u, z} : Finset V) ∈ G.incEdges u := mem_incEdges_iff.mpr ⟨he_h', by simp⟩
  have he₁_ne_h' := (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL hw₁L).symm
  have hno₁ := no_oneFlat_two_of_ml_edge (v := u) hhM hnf₁
  have hno_h' := no_oneFlat_two_of_ml_edge (v := u) hh'M hnfz
  have hfl2 := oneFlatTwoCount_le_degree_sub_two he₁_ne_h' he₁_inc he_h'_inc hno₁ hno_h'
  have hrr1 := one_le_two_rich_add_reas_of_or he_h'_inc hor_h'
  by_cases hboth_fl : G.degree w₂ = 2 ∧ IsKFlat G l 1 w₂ ∧ G.degree w₃ = 2 ∧ IsKFlat G l 1 w₃
  · rcases hboth_fl with ⟨hdw₂, hfw₂, hdw₃, hfw₃⟩
    have he₂₃_ne : ({h, u, w₂} : Finset V) ≠ {h, u, w₃} := fun hEq ↦ by
      have : w₃ ∈ ({h, u, w₂} : Finset V) := hEq ▸ by simp
      simp [hhw₃.symm, huw₃.symm, hw₂₃.symm] at this
    have hfl_ge2 : 2 ≤ oneFlatTwoCount G l u := by
      rw [oneFlatTwoCount_def]; exact one_lt_card.mpr
        ⟨{h, u, w₂}, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he₂, by simp⟩,
          w₂, by simp, huw₂.symm, hdw₂, hfw₂⟩,
         {h, u, w₃}, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he₃, by simp⟩,
          w₃, by simp, huw₃.symm, hdw₃, hfw₃⟩, he₂₃_ne⟩
    have hfl_eq2 : oneFlatTwoCount G l u = 2 := by omega
    have hno_low23 : ∀ g ∈ G.edges, g ⊆ lowVertices G l → ¬ (w₂ ∈ g ∧ w₃ ∈ g) := by
      rintro g hg hgL ⟨hw₂g, hw₃g⟩
      rcases exists_third_of_mem_edges hg hw₂g hw₃g hw₂₃ with ⟨r, hrw₂, hrw₃, rfl⟩
      refine huR9 ?_; rw [bfR9'_def]
      exact mem_expandGarbage_of_adj huL (mem_degAtMost_iff.mpr (by omega))
        (bfR8'_subset_bfR9 G l (subset_bfR8'_of_low_two_two_edge hsat hl hn hw₂₃ hrw₂.symm
          hrw₃.symm hg hdw₂ hdw₃ (hgL (by simp)) (by simp)))
        (mem_openNhbd_singleton_iff.mpr ⟨huw₂.symm, {h, u, w₂}, he₂, by simp, by simp⟩)
    have hsec : ∀ a b : V, a ∈ lowVertices G l → u ≠ a → w₁ ≠ a → a ≠ b →
        ({h, u, a} : Finset V) ∈ G.edges → G.degree a = 2 → IsKFlat G l 1 a →
        (∀ g ∈ G.edges, g ⊆ lowVertices G l → ¬ (a ∈ g ∧ b ∈ g)) →
        (∀ p ∈ G.edges, h ∈ p → u ∈ p → p ≠ {h, u, a} → p = {h, u, w₁} ∨ p = {h, u, b}) →
        ∃ q ∈ lowVertices G l, q ≠ w₁ ∧ q ≠ a ∧ q ≠ b ∧ q ≠ u ∧
          ({w₁, a, q} : Finset V) ∈ G.edges ∧
          ∀ g ∈ G.edges, a ∈ g → g = {h, u, a} ∨ g = {w₁, a, q} := by
      intro a b haL hua hw₁a _ he_a hda2 hfa1 hno_ab hhu_oth
      have hha : h ≠ a := fun hEq ↦ disjoint_left.mp hdisj haL (hEq ▸ hhM)
      have hcod_ua1 : G.codegree {u, a} = 1 := by
        have := codegree_pos_of_edge u a he_a (by simp) (by simp)
        have := not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4' hsat hdu4 huns
          hda2 hfa1 hua huR4
        omega
      rcases hfa1.exists_unique_nonLow_of_one with
        ⟨h₀, _, _, huniq, _, hoth_nhbd, e₀, _, _, _, _, hoth_sub⟩
      have hh₀ : h = h₀ := huniq h hhM
        (mem_openNhbd_singleton_iff.mpr ⟨hha, {h, u, a}, he_a, by simp, by simp⟩)
      subst hh₀
      have he₀_eq : ({h, u, a} : Finset V) = e₀ := by
        by_contra hne; exact disjoint_left.mp hdisj
          (hoth_sub _ (mem_incEdges_iff.mpr ⟨he_a, by simp⟩) hne (by simp)) hhM
      have haR4 := notMem_bfR4_of_adj huL huR4 (by omega)
        (mem_openNhbd_singleton_iff.mpr ⟨hua.symm, {h, u, a}, he_a, by simp, by simp⟩)
      rcases isGoodPair_iff.mp (isGoodPair_of_notMem_bfR4 hhM hha (by omega) hoth_nhbd haR4) with
        ⟨p₁, p₂, c, hl_ha⟩
      have hu_un := hl_ha.mem_union_of_not_embeds hsat.not_embeds (edge_132 he_a)
      have hu_not₂ : u ∉ p₂ := fun hu₂ ↦ hl_ha.notMem_right
        ((eq_of_codegree_eq_one hcod_ua1 he_a hl_ha.mem_edges_right (by simp) (by simp)
            hu₂ hl_ha.mem_right) ▸ by simp)
      have hu₁ : u ∈ p₁ := (mem_union.mp hu_un).resolve_right hu_not₂
      have hp₂_ne_a : p₂ ≠ {h, u, a} := fun hEq ↦ hl_ha.notMem_right (hEq ▸ by simp)
      have hp₂_subL : p₂ ⊆ lowVertices G l :=
        hoth_sub p₂ (mem_incEdges_iff.mpr ⟨hl_ha.mem_edges_right, hl_ha.mem_right⟩)
          (he₀_eq ▸ hp₂_ne_a)
      have hc₁ := (mem_inter.mp (hl_ha.inter_eq ▸ mem_singleton_self c)).1
      have hc₂ := (mem_inter.mp (hl_ha.inter_eq ▸ mem_singleton_self c)).2
      have hp₁_eq : p₁ = {h, u, w₁} := by
        rcases hhu_oth p₁ hl_ha.mem_edges_left hl_ha.mem_left hu₁
            (fun hEq ↦ hl_ha.notMem_left (hEq ▸ by simp)) with rfl | hp₁b
        · rfl
        · exfalso; rw [hp₁b] at hc₁; simp only [mem_insert, mem_singleton] at hc₁
          rcases hc₁ with hch | hcu | hcb
          · exact hl_ha.notMem_right (hch ▸ hc₂)
          · exact hu_not₂ (hcu ▸ hc₂)
          · exact hno_ab p₂ hl_ha.mem_edges_right hp₂_subL ⟨hl_ha.mem_right, hcb ▸ hc₂⟩
      have hcw₁ : c = w₁ := by
        rw [hp₁_eq] at hc₁; simp only [mem_insert, mem_singleton] at hc₁
        rcases hc₁ with hch | hcu | hcw
        exacts [absurd (hch ▸ hc₂) hl_ha.notMem_right, absurd (hcu ▸ hc₂) hu_not₂, hcw]
      rcases exists_third_of_mem_edges hl_ha.mem_edges_right (hcw₁ ▸ hc₂) hl_ha.mem_right hw₁a with
        ⟨q, hqw₁, hqa, hp₂_eq⟩
      have hqb : q ≠ b := fun hEq ↦
        hno_ab p₂ hl_ha.mem_edges_right hp₂_subL ⟨hl_ha.mem_right, hp₂_eq ▸ by simp [hEq]⟩
      have hqu : q ≠ u := fun hEq ↦ hu_not₂ (hp₂_eq ▸ by simp [hEq])
      refine ⟨q, hp₂_subL (hp₂_eq ▸ by simp), hqw₁, hqa, hqb, hqu, hp₂_eq ▸ hl_ha.mem_edges_right,
        fun g hg hag ↦ edges_of_deg_two hda2 (hp₂_eq ▸ hp₂_ne_a.symm) he_a (by simp)
          (hp₂_eq ▸ hl_ha.mem_edges_right) (by simp) hg hag⟩
    have hhu_all : ∀ p ∈ G.edges, h ∈ p → u ∈ p →
        p = {h, u, w₁} ∨ p = {h, u, w₂} ∨ p = {h, u, w₃} := by
      intro p hpG hhp hup
      have hm : p ∈ ({{h, u, w₁}, {h, u, w₂}, {h, u, w₃}, {h', u, z}} : Finset (Finset V)) :=
        hu_inc ▸ mem_incEdges_iff.mpr ⟨hpG, hup⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso; have hhz : h ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hhM)
        simp [hh'h.symm, hhu, hhz] at hhp
    rcases hsec w₂ w₃ hw₂L huw₂ hw₁₂ hw₂₃ he₂ hdw₂ hfw₂ hno_low23
      (fun p hp hhp hup hne ↦ by
        rcases hhu_all p hp hhp hup with rfl | rfl | rfl
        exacts [Or.inl rfl, absurd rfl hne, Or.inr rfl]) with
      ⟨q₁, hq₁L, hq₁w₁, hq₁w₂, hq₁w₃, hq₁u, he_w₂q, hw₂_edges⟩
    rcases hsec w₃ w₂ hw₃L huw₃ hw₁₃ hw₂₃.symm he₃ hdw₃ hfw₃
      (fun g hg hgL ⟨h3, h2⟩ ↦ hno_low23 g hg hgL ⟨h2, h3⟩)
      (fun p hp hhp hup hne ↦ by
        rcases hhu_all p hp hhp hup with rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl, absurd rfl hne]) with
      ⟨q₂, hq₂L, hq₂w₁, hq₂w₃, hq₂w₂, hq₂u, he_w₃q, hw₃_edges⟩
    have hw123_not : ({w₁, w₂, w₃} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hw₂_edges _ hm (by simp) with hEq | hEq
      · have : h ∈ ({w₁, w₂, w₃} : Finset V) := hEq.symm ▸ by simp
        simp [hhw₁, hhw₂, hhw₃] at this
      · have : w₃ ∈ ({w₁, w₂, q₁} : Finset V) := hEq ▸ by simp
        simp [hw₁₃.symm, hw₂₃.symm, hq₁w₃.symm] at this
    have hex_g₁ : ∃ g₁ ∈ G.edges, h ∈ g₁ ∧ w₁ ∈ g₁ ∧ u ∉ g₁ := by
      have hbranch : ∀ a q : V, a ∈ lowVertices G l → u ≠ a → w₁ ≠ a →
          q ∈ lowVertices G l → q ≠ w₁ → q ≠ a → q ≠ u →
          ({h, u, a} : Finset V) ∈ G.edges → ({w₁, a, q} : Finset V) ∈ G.edges →
          (∀ g ∈ G.edges, a ∈ g → g = {h, u, a} ∨ g = {w₁, a, q}) →
          ∀ g₁ g₂ c, IsLink G w₁ a g₁ g₂ c → ∃ f ∈ G.edges, h ∈ f ∧ w₁ ∈ f ∧ u ∉ f := by
        intro a q haL hua hw₁a hqL hqw₁ hqa hqu he_hua he_waq ha_ed g₁ g₂ c hl_wa
        have hha : h ≠ a := fun hEq ↦ disjoint_left.mp hdisj haL (hEq ▸ hhM)
        have hh'a : h' ≠ a := fun hEq ↦ disjoint_left.mp hdisj haL (hEq ▸ hh'M)
        have hqh : q ≠ h := fun hEq ↦ disjoint_left.mp hdisj hqL (hEq ▸ hhM)
        have hqh' : q ≠ h' := fun hEq ↦ disjoint_left.mp hdisj hqL (hEq ▸ hh'M)
        have hg₂_eq : g₂ = {h, u, a} :=
          (ha_ed g₂ hl_wa.mem_edges_right hl_wa.mem_right).resolve_right
            fun hEq ↦ hl_wa.notMem_right (hEq ▸ by simp)
        have hc₁ := (mem_inter.mp (hl_wa.inter_eq ▸ mem_singleton_self c)).1
        have hc₂ : c ∈ ({h, u, a} : Finset V) :=
          hg₂_eq ▸ (mem_inter.mp (hl_wa.inter_eq ▸ mem_singleton_self c)).2
        simp only [mem_insert, mem_singleton] at hc₂; rcases hc₂ with hch | hcu | hca
        · refine ⟨g₁, hl_wa.mem_edges_left, hch ▸ hc₁, hl_wa.mem_left, fun hu₁ ↦ hhu ?_⟩
          exact ((mem_singleton.mp
            (hl_wa.inter_eq ▸ mem_inter.mpr ⟨hu₁, hg₂_eq ▸ by simp⟩)).trans hch).symm
        · exfalso
          have hu₁ : u ∈ g₁ := hcu ▸ hc₁
          have hh_not₁ : h ∉ g₁ := fun hh₁ ↦ hhu <|
            (mem_singleton.mp (hl_wa.inter_eq ▸ mem_inter.mpr ⟨hh₁, hg₂_eq ▸ by simp⟩)).trans hcu
          have hm : g₁ ∈ ({{h, u, w₁}, {h, u, w₂}, {h, u, w₃}, {h', u, z}} : Finset (Finset V)) :=
            hu_inc ▸ mem_incEdges_iff.mpr ⟨hl_wa.mem_edges_left, hu₁⟩
          have hg₁_eq : g₁ = {h', u, z} := by
            simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl | rfl
            exacts [absurd (by simp) hh_not₁, absurd (by simp) hh_not₁,
              absurd (by simp) hh_not₁, rfl]
          have hw₁_in : w₁ ∈ ({h', u, z} : Finset V) := hg₁_eq ▸ hl_wa.mem_left
          have hh'w₁ : h' ≠ w₁ := fun hEq ↦ disjoint_left.mp hdisj hw₁L (hEq ▸ hh'M)
          have hw₁z : w₁ = z := by simpa [hh'w₁.symm, huw₁.symm] using hw₁_in
          have he_h'uw₁ : ({h', u, w₁} : Finset V) ∈ G.edges :=
            hw₁z.symm ▸ hg₁_eq ▸ hl_wa.mem_edges_left
          refine hsat.not_embeds (looseCycle_three_three_embeds_iff_six_vertices.mpr
            ⟨u, w₁, a, h', q, h, ?_, edge_231 he_h'uw₁, he_waq, edge_132 (edge_312 he_hua)⟩)
          simp [List.pairwise_cons, huw₁, hua, hh'u.symm, hqu.symm, hhu.symm, hw₁a, hh'w₁.symm,
            hqw₁.symm, hhw₁.symm, hh'a.symm, hqa.symm, hha.symm, hqh'.symm, hh'h, hqh]
        · exact absurd (hca ▸ hc₁) hl_wa.notMem_left
      rcases exists_isLink_of_notMem hsat hw₁₂ hw₁₃ hw₂₃ hw123_not with
        ⟨g₁, g₂, c, hl, _, _⟩ | ⟨g₁, g₂, c, hl, _, _⟩ | ⟨g₁, g₂, c, hl, hw₁_1, hw₁_2⟩
      · exact hbranch w₂ q₁ hw₂L huw₂ hw₁₂ hq₁L hq₁w₁ hq₁w₂ hq₁u he₂ he_w₂q hw₂_edges g₁ g₂ c hl
      · exact hbranch w₃ q₂ hw₃L huw₃ hw₁₃ hq₂L hq₂w₁ hq₂w₃ hq₂u he₃ he_w₃q hw₃_edges g₁ g₂ c hl
      · exfalso
        have hg₁_eq : g₁ = {h, u, w₂} := (hw₂_edges g₁ hl.mem_edges_left hl.mem_left).resolve_right
          fun hEq ↦ hw₁_1 (hEq ▸ by simp)
        have hg₂_eq : g₂ = {h, u, w₃} :=
          (hw₃_edges g₂ hl.mem_edges_right hl.mem_right).resolve_right
            fun hEq ↦ hw₁_2 (hEq ▸ by simp)
        have hh_in : h ∈ g₁ ∩ g₂ := mem_inter.mpr ⟨hg₁_eq ▸ by simp, hg₂_eq ▸ by simp⟩
        have hu_in : u ∈ g₁ ∩ g₂ := mem_inter.mpr ⟨hg₁_eq ▸ by simp, hg₂_eq ▸ by simp⟩
        rw [hl.inter_eq, mem_singleton] at hh_in hu_in; exact hhu (hh_in.trans hu_in.symm)
    rcases hex_g₁ with ⟨g₁, hg₁G, hhg₁, hw₁g₁, hug₁⟩
    have hcod_hw₁2 := two_le_codegree_of_two_edges he₁ hg₁G
      (fun hEq ↦ hug₁ (hEq ▸ by simp)) (by simp) (by simp) hhg₁ hw₁g₁
    have hhq₁ : h ≠ q₁ := fun hEq ↦ disjoint_left.mp hdisj hq₁L (hEq ▸ hhM)
    have hhq₂ : h ≠ q₂ := fun hEq ↦ disjoint_left.mp hdisj hq₂L (hEq ▸ hhM)
    have hh_not_w₂q : h ∉ ({w₁, w₂, q₁} : Finset V) := by simp [hhw₁, hhw₂, hhq₁]
    have hh_not_w₃q : h ∉ ({w₁, w₃, q₂} : Finset V) := by simp [hhw₁, hhw₃, hhq₂]
    have hw₂_not_w₃q : w₂ ∉ ({w₁, w₃, q₂} : Finset V) := by simp [hw₁₂.symm, hw₂₃, hq₂w₂.symm]
    have hdw₁_ge4 : 4 ≤ G.degree w₁ := four_le_degree_of_four_edges he₁ hg₁G he_w₂q he_w₃q
      (fun hEq ↦ hug₁ (hEq ▸ by simp))
      (fun hEq ↦ hh_not_w₂q (hEq ▸ by simp)) (fun hEq ↦ hh_not_w₃q (hEq ▸ by simp))
      (fun hEq ↦ hh_not_w₂q (hEq ▸ hhg₁)) (fun hEq ↦ hh_not_w₃q (hEq ▸ hhg₁))
      (fun hEq ↦ hw₂_not_w₃q (hEq ▸ by simp))
      (by simp) hw₁g₁ (by simp) (by simp)
    have hreas_w₁ : IsReasonableEdge G l {h, u, w₁} := by
      by_cases hcod_eq2 : G.codegree {h, w₁} = 2
      · have hexc : IsExceptionalWithException G l {h, w₁, u} w₁ :=
          isExceptionalWithException_iff.mpr ⟨edge_132 he₁, h, hhM, u, huL, hw₁L, huw₁.symm, rfl,
            hdu4, hcod_eq2, hdw₁_ge4, hrich, hfl_eq2⟩
        exact triple_132 h u w₁ ▸ isReasonableEdge_of_isExceptionalWithException hexc
      · have hrich_w₁ : IsRichPair G l h w₁ := isRichPair_iff.mpr ⟨hhM, hw₁L, by omega⟩
        have hnu : ¬ IsNeedyVertex G l u := fun hn' ↦ by
          rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
        have hnw₁ : ¬ IsNeedyVertex G l w₁ := fun hn' ↦ by
          rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
        refine isReasonableEdge_iff.mpr
          ⟨isMLLEdge_iff.mpr ⟨he₁, h, hhM, u, huL, w₁, hw₁L, huw₁, rfl⟩,
            not_isNeedyEdge_of_mll hhM huL hw₁L huw₁ hnu hnw₁, fun hrE ↦ ?_⟩
        rcases isRichEdge_iff.mp hrE with ⟨r, hrw⟩
        rcases isRichWithRecipient_iff.mp hrw with
          ⟨_, _, _, h0, hh0, a, haL, hrL, _, heEq, _, _, hnr_recip, _⟩
        rcases mll_triple_match hhM hh0 huL haL hw₁L hrL huw₁ heEq with
          ⟨hh0_eq, ⟨_, hw1r⟩ | ⟨hur, _⟩⟩
        exacts [hnr_recip (hh0_eq ▸ hw1r ▸ hrich_w₁), hnr_recip (hh0_eq ▸ hur ▸ hrich)]
    have hrr2 := two_le_two_rich_add_reas_of_two_or he₁_inc he_h'_inc he₁_ne_h' hreas_w₁ hor_h'
    exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
  · rcases (by tauto : ¬ (G.degree w₂ = 2 ∧ IsKFlat G l 1 w₂) ∨
        ¬ (G.degree w₃ = 2 ∧ IsKFlat G l 1 w₃)) with hnf₂ | hnf₃
    · have he₁₂_ne : ({h, u, w₁} : Finset V) ≠ {h, u, w₂} := fun hEq ↦ by
        have : w₂ ∈ ({h, u, w₁} : Finset V) := hEq ▸ by simp
        simp [hhw₂.symm, huw₂.symm, hw₁₂.symm] at this
      have hfl1 := oneFlatTwoCount_le_degree_sub_three he₁₂_ne he₁_ne_h'
        (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL hw₂L).symm
        he₁_inc (mem_incEdges_iff.mpr ⟨he₂, by simp⟩) he_h'_inc
        hno₁ (no_oneFlat_two_of_ml_edge hhM hnf₂) hno_h'
      exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
    · have he₁₃_ne : ({h, u, w₁} : Finset V) ≠ {h, u, w₃} := fun hEq ↦ by
        have : w₃ ∈ ({h, u, w₁} : Finset V) := hEq ▸ by simp
        simp [hhw₃.symm, huw₃.symm, hw₁₃.symm] at this
      have hfl1 := oneFlatTwoCount_le_degree_sub_three he₁₃_ne he₁_ne_h'
        (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL hw₃L).symm
        he₁_inc (mem_incEdges_iff.mpr ⟨he₃, by simp⟩) he_h'_inc
        hno₁ (no_oneFlat_two_of_ml_edge hhM hnf₃) hno_h'
      exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩

/-- If `u ∉ bfR9' G l` and `(h, u)` is a rich pair (`h ∈ nonLowVertices G l`,
`u ∈ lowVertices G l`, `3 ≤ G.codegree {h, u}`), then `u` is helpful whenever `G` is
`C_3^{(3)}`-saturated, `9 ≤ l`, and `l ^ 3 ≤ |V|`. -/
theorem isHelpful_of_isRichPair [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h u : V}
    (huR9 : u ∉ bfR9' G l) (hrich : IsRichPair G l h u) :
    IsHelpful G l u := by
  classical
  rcases isRichPair_iff.mp hrich with ⟨hhM, huL, hcod3⟩
  have huR8 : u ∉ bfR8' G l := fun hm ↦ huR9 (bfR8'_subset_bfR9' G l hm)
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hdu_ge3 := (codegree_pair_le_degree_right G h u).trans' hcod3
  by_cases hcond : IsSupported G l u ∨ 6 ≤ G.degree u
  · exact isHelpful_of_isSupported_or_six_le hsat hl hn huL huR8 hdu_ge3 hcond
  push Not at hcond; rcases hcond with ⟨hsupp, hdu_lt6⟩
  have huns : IsUnsupported G l u := isUnsupported_iff.mpr ⟨huL, hsupp⟩
  have hdu_gt3 := codegree_lt_degree_of_notMem_bfR4 hhM (by omega)
    (fun hm ↦ huR4 (bfR4_subset_bfR4' G l hm))
  have hdu45 : G.degree u = 4 ∨ G.degree u = 5 := by omega
  have hnu : ¬ IsNeedyVertex G l u := fun hn' ↦ by
    rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  rcases card_pos.mp (by rw [← codegree_def]; omega : 0 < #(G.edges.filter ({h, u} ⊆ ·))) with
    ⟨e₁_raw, he₁_f⟩
  rcases mem_filter.mp he₁_f with ⟨he₁G_raw, hsub₁_raw⟩
  rcases exists_third_of_mem_edges he₁G_raw (hsub₁_raw (by simp)) (hsub₁_raw (by simp)) hhu with
    ⟨v₁, hv₁h, hv₁u, rfl⟩
  have hv₁L : v₁ ∈ lowVertices G l := partner_mem_low_of_isUnsupported hhM huns hv₁h.symm he₁G_raw
  rcases exists_two_other_partners_of_three_le_codegree hhM huns he₁G_raw hcod3 with
    ⟨v₂, v₃, hv₂L, hv₃L, huv₂, huv₃, hv₂₁, hv₃₁, hv₂₃, he₂₁_ne, he₃₁_ne, he₂₃_ne, he₂G, he₃G⟩
  -- Case 1: `IsGoodPair G h u`
  by_cases hgood_hu : IsGoodPair G h u
  · rcases isGoodPair_iff.mp hgood_hu with ⟨f₁, f₂, c, hl_hu⟩
    have hv_in_un : ∀ x : V, ({h, u, x} : Finset V) ∈ G.edges → x ∈ f₁ ∪ f₂ :=
      fun x hx ↦ hl_hu.mem_union_of_not_embeds hsat.not_embeds hx
    have hnf_link : ∀ x : V, ({h, u, x} : Finset V) ∈ G.edges → u ≠ x →
        ¬ (G.degree x = 2 ∧ IsKFlat G l 1 x) := by
      intro x he_x hux ⟨hdx2, hfx1⟩
      rcases mem_union.mp (hv_in_un x he_x) with hx₁ | hx₂
      · exact not_isKFlat_one_of_two_le_codegree hhM
          (two_le_codegree_of_two_edges he_x hl_hu.mem_edges_left
            (fun hEq ↦ hl_hu.notMem_left (hEq ▸ by simp)) (by simp) (by simp) hl_hu.mem_left hx₁)
          hfx1
      · have hcod_ux2 := two_le_codegree_of_two_edges he_x hl_hu.mem_edges_right
          (fun hEq ↦ hl_hu.notMem_right (hEq ▸ by simp)) (by simp) (by simp) hl_hu.mem_right hx₂
        rcases hdu45 with hd4 | hd5
        · have := not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4' hsat hd4 huns
            hdx2 hfx1 hux huR4
          omega
        · have hxR9 : x ∉ bfR9 G l :=
            notMem_of_adj_notMem_expandGarbage huL (bfR9'_def G l ▸ huR9) (by omega)
              (mem_openNhbd_singleton_iff.mpr ⟨hux.symm, {h, u, x}, he_x, by simp, by simp⟩)
          have hxR8' : x ∉ bfR8' G l := fun hm ↦ hxR9 (bfR8'_subset_bfR9 G l hm)
          exact hxR9 (garbageR9_subset_bfR9 G l (mem_garbageR9_iff.mpr
            ⟨(isKFlat_iff.mp hfx1).1, hxR8', hdx2, hfx1, u, huL, huR8, hux, hd5, huns,
              by rwa [codegree_comm]⟩))
    have hhv₂ : h ≠ v₂ := fun hEq ↦ disjoint_left.mp hdisj hv₂L (hEq ▸ hhM)
    have hhv₃ : h ≠ v₃ := fun hEq ↦ disjoint_left.mp hdisj hv₃L (hEq ▸ hhM)
    have hsub5 : ({h, u, v₁, v₂, v₃} : Finset V) ⊆ f₁ ∪ f₂ := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_union_left _ hl_hu.mem_left, mem_union_right _ hl_hu.mem_right,
        hv_in_un v₁ he₁G_raw, hv_in_un v₂ he₂G, hv_in_un v₃ he₃G⟩
    have hcard_u5 : #(f₁ ∪ f₂) = 5 := by
      have := card_union_add_card_inter f₁ f₂
      rw [G.edge_card f₁ hl_hu.mem_edges_left, G.edge_card f₂ hl_hu.mem_edges_right,
        hl_hu.inter_eq, card_singleton] at this; omega
    have hcard_s5 : #({h, u, v₁, v₂, v₃} : Finset V) = 5 := by
      rw [card_insert_of_notMem (by simp [hhu, hv₁h.symm, hhv₂, hhv₃]),
        card_insert_of_notMem (by simp [hv₁u.symm, huv₂, huv₃]),
        card_insert_of_notMem (by simp [hv₂₁.symm, hv₃₁.symm]), card_pair hv₂₃]
    have hun_eq : f₁ ∪ f₂ = {h, u, v₁, v₂, v₃} :=
      (eq_of_subset_of_card_le hsub5 (by omega)).symm
    have hno_f₂ : ¬ ∃ t ∈ f₂, t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
      rintro ⟨t, htf₂, htu, hdt2, hft1⟩
      have htm : t ∈ ({h, u, v₁, v₂, v₃} : Finset V) := hun_eq ▸ mem_union_right _ htf₂
      simp only [mem_insert, mem_singleton] at htm; rcases htm with hth | htu' | htv₁ | htv₂ | htv₃
      exacts [hl_hu.notMem_right (hth ▸ htf₂), htu htu',
        hnf_link v₁ he₁G_raw hv₁u.symm (htv₁ ▸ ⟨hdt2, hft1⟩),
        hnf_link v₂ he₂G huv₂ (htv₂ ▸ ⟨hdt2, hft1⟩),
        hnf_link v₃ he₃G huv₃ (htv₃ ▸ ⟨hdt2, hft1⟩)]
    let S4 : Finset (Finset V) := {{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, f₂}
    have hS4_sub : S4 ⊆ G.incEdges u := fun g hg ↦ by
      simp only [S4, mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl | rfl
      exacts [mem_incEdges_iff.mpr ⟨he₁G_raw, by simp⟩, mem_incEdges_iff.mpr ⟨he₂G, by simp⟩,
        mem_incEdges_iff.mpr ⟨he₃G, by simp⟩,
        mem_incEdges_iff.mpr ⟨hl_hu.mem_edges_right, hl_hu.mem_right⟩]
    have hS4_card : #S4 = 4 := by
      have hne1 : ({h, u, v₁} : Finset V) ≠ f₂ := fun hEq ↦ hl_hu.notMem_right (hEq ▸ by simp)
      have hne2 : ({h, u, v₂} : Finset V) ≠ f₂ := fun hEq ↦ hl_hu.notMem_right (hEq ▸ by simp)
      have hne3 : ({h, u, v₃} : Finset V) ≠ f₂ := fun hEq ↦ hl_hu.notMem_right (hEq ▸ by simp)
      dsimp only [S4]; rw [card_insert_of_notMem (by simp [he₂₁_ne.symm, he₃₁_ne.symm, hne1]),
        card_insert_of_notMem (by simp [he₂₃_ne, hne2]), card_pair hne3]
    have hfl_le : oneFlatTwoCount G l u ≤ G.degree u - 4 := by
      have hle := oneFlatTwoCount_le_degree_sub hS4_sub fun g hg ↦ by
        simp only [S4, mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl | rfl
        exacts [no_oneFlat_two_of_ml_edge hhM (hnf_link v₁ he₁G_raw hv₁u.symm),
          no_oneFlat_two_of_ml_edge hhM (hnf_link v₂ he₂G huv₂),
          no_oneFlat_two_of_ml_edge hhM (hnf_link v₃ he₃G huv₃), hno_f₂]
      rwa [hS4_card] at hle
    exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
  -- Cases 2 & 3: `IsBadPair G h u`
  have hbad_hu : IsBadPair G h u := isBadPair_iff.mpr ⟨hhu, hgood_hu⟩
  have hu_not_gR5 : u ∉ garbageR5 G l := fun hm ↦ huR9 <|
    (bfR8'_subset_bfR9' G l) <| (bfR7'_subset_bfR8' G l) <| (bfR6'_subset_bfR7' G l) <|
      bfR5'_subset_bfR6' G l (bfR5_subset_bfR5' G l (garbageR5_subset_bfR5 G l hm))
  rcases exists_other_nonLow_edge_of_isBadPair hhM huns (by omega) huR4 hbad_hu with
    ⟨h', hh'M, hh'h, z, hzL, huz, he_h'⟩
  have ⟨w₀, hw₀h, hw₀u, he_w₀, hnf_w₀⟩ :
      ∃ w : V, w ≠ h ∧ w ≠ u ∧ ({h, u, w} : Finset V) ∈ G.edges ∧
        ¬ (G.degree w = 2 ∧ IsKFlat G l 1 w) := by
    rcases coneighbors hsat hl hn hhM huL huR4 (by omega) (by omega) with
      ⟨w, hwh, hwu, he, hdeg⟩ | ⟨w₁, _, _, hw1h, hw1u, _, _, he₁, _, hnf1, _⟩
    exacts [⟨w, hwh, hwu, he, fun ⟨_, _⟩ ↦ by rcases hdeg with _ | ⟨_, _⟩ <;> omega⟩,
      ⟨w₁, hw1h, hw1u, he₁, hnf1⟩]
  have hw₀L : w₀ ∈ lowVertices G l := partner_mem_low_of_isUnsupported hhM huns hw₀h.symm he_w₀
  have he_w₀_inc : ({h, u, w₀} : Finset V) ∈ G.incEdges u := mem_incEdges_iff.mpr ⟨he_w₀, by simp⟩
  have he_h'_inc : ({h', u, z} : Finset V) ∈ G.incEdges u := mem_incEdges_iff.mpr ⟨he_h', by simp⟩
  have hcod_h'u_pos := codegree_pos_of_edge h' u he_h' (by simp) (by simp)
  have hcod_h'u_le : G.codegree {h', u} ≤ G.degree u - 3 := by
    have hsub3 : ({{h, u, v₁}, {h, u, v₂}, {h, u, v₃}} : Finset (Finset V)) ⊆ G.incEdges u := by
      intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl
      exacts [mem_incEdges_iff.mpr ⟨he₁G_raw, by simp⟩,
        mem_incEdges_iff.mpr ⟨he₂G, by simp⟩, mem_incEdges_iff.mpr ⟨he₃G, by simp⟩]
    have hle := card_le_card (show G.edges.filter ({h', u} ⊆ ·) ⊆
        G.incEdges u \ {{h, u, v₁}, {h, u, v₂}, {h, u, v₃}} from fun g hg ↦ by
      rcases mem_filter.mp hg with ⟨hgG, hsubg⟩
      have hh'u : h' ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh'M)
      rcases exists_third_of_mem_edges hgG (hsubg (mem_insert_self h' {u}))
        (hsubg (by simp)) hh'u with ⟨x, _, _, rfl⟩
      exact mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hgG, by simp⟩, by
        simp [ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₁L,
          ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₂L,
          ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₃L]⟩)
    rwa [← codegree_def, card_sdiff_of_subset hsub3,
      card_insert_of_notMem (by simp [he₂₁_ne.symm, he₃₁_ne.symm]), card_pair he₂₃_ne,
      ← degree_def] at hle
  rcases hdu45 with hdu4 | hdu5
  · -- Case 3: `G.degree u = 4`
    have hcod_h'u1 : G.codegree {h', u} = 1 := by omega
    have hu_inc : G.incEdges u = {{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, {h', u, z}} :=
      incEdges_of_deg_four hdu4 he₂₁_ne.symm he₃₁_ne.symm
        (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₁L).symm he₂₃_ne
        (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₂L).symm
        (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₃L).symm
        he₁G_raw (by simp) he₂G (by simp) he₃G (by simp) he_h' (by simp)
    by_cases hnz : IsNeedyVertex G l z
    · exact helpful_of_rich_deg_four_bad_needy hsat hhM hh'M hh'h huns hdu4 huR4
        hu_not_gR5 hbad_hu hv₁L hv₂L hv₃L hv₁u.symm huv₂ huv₃ hv₂₁.symm hv₃₁.symm hv₂₃
        he₁G_raw he₂G he₃G hzL huz he_h' hcod_h'u1 hnz hu_inc
    · have hor_h' := reasonable_or_richWithRecipient_of_mll hh'M huL hzL huz he_h' hnu hnz
        (by omega) huns (fun hr ↦ by have := (isRichPair_iff.mp hr).2.2; omega)
      have hnfz : ¬ (G.degree z = 2 ∧ IsKFlat G l 1 z) :=
        fun ⟨hd2, _⟩ ↦ hnz (isNeedyVertex_iff.mpr ⟨hzL, Or.inl hd2⟩)
      have hw₀_mem : ({h, u, w₀} : Finset V) ∈
          ({{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, {h', u, z}} : Finset _) := hu_inc ▸ he_w₀_inc
      have hw₀_cases : w₀ = v₁ ∨ w₀ = v₂ ∨ w₀ = v₃ := by
        simp only [mem_insert, mem_singleton] at hw₀_mem; rcases hw₀_mem with hEq | hEq | hEq | hEq
        · exact Or.inl ((mll_triple_match hhM hhM huL huL hw₀L hv₁L hw₀u.symm hEq).2.elim
            (·.2) (fun h ↦ absurd h.2 hw₀u))
        · exact Or.inr (Or.inl ((mll_triple_match hhM hhM huL huL hw₀L hv₂L hw₀u.symm hEq).2.elim
            (·.2) (fun h ↦ absurd h.2 hw₀u)))
        · exact Or.inr (Or.inr ((mll_triple_match hhM hhM huL huL hw₀L hv₃L hw₀u.symm hEq).2.elim
            (·.2) (fun h ↦ absurd h.2 hw₀u)))
        · exact absurd hEq.symm (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hw₀L)
      rcases hw₀_cases with rfl | rfl | rfl
      · exact helpful_of_rich_deg_four_bad_case32 hsat hl hn hhM hh'M hh'h hrich huns hdu4 huR9
          hv₁L hv₂L hv₃L hv₁u.symm huv₂ huv₃ hv₂₁.symm hv₃₁.symm hv₂₃ he₁G_raw he₂G he₃G
          hzL he_h' hu_inc hnf_w₀ hnfz hor_h'
      · have hperm : ({{h, u, v₁}, {h, u, w₀}, {h, u, v₃}, {h', u, z}} : Finset (Finset V)) =
            {{h, u, w₀}, {h, u, v₁}, {h, u, v₃}, {h', u, z}} := insert_comm {h, u, v₁} {h, u, w₀} _
        exact helpful_of_rich_deg_four_bad_case32 hsat hl hn hhM hh'M hh'h hrich huns hdu4 huR9
          hv₂L hv₁L hv₃L huv₂ hv₁u.symm huv₃ hv₂₁ hv₂₃ hv₃₁.symm he₂G he₁G_raw he₃G
          hzL he_h' (hperm ▸ hu_inc) hnf_w₀ hnfz hor_h'
      · have hperm : ({{h, u, v₁}, {h, u, v₂}, {h, u, w₀}, {h', u, z}} : Finset (Finset V)) =
            {{h, u, w₀}, {h, u, v₁}, {h, u, v₂}, {h', u, z}} :=
          (congrArg (insert {h, u, v₁}) (insert_comm {h, u, v₂} {h, u, w₀} _)).trans
            (insert_comm {h, u, v₁} {h, u, w₀} _)
        exact helpful_of_rich_deg_four_bad_case32 hsat hl hn hhM hh'M hh'h hrich huns hdu4 huR9
          hv₃L hv₁L hv₂L huv₃ hv₁u.symm huv₂ hv₃₁ hv₂₃.symm hv₂₁.symm he₃G he₁G_raw he₂G
          hzL he_h' (hperm ▸ hu_inc) hnf_w₀ hnfz hor_h'
  · -- Case 2: `G.degree u = 5`
    have hno_w₀ := no_oneFlat_two_of_ml_edge (v := u) hhM hnf_w₀
    by_cases hcod_h'u2 : G.codegree {h', u} = 2
    · rcases coneighbors hsat hl hn hh'M huL huR4 (by omega) (by omega) with
        ⟨y, hyh', hyu, he_y, hdeg_y⟩ |
        ⟨y₁, y₂, hy₁₂, hy₁h', hy₁u, _, _, he_y₁, he_y₂, hnfy₁, hnfy₂⟩
      · have hyL : y ∈ lowVertices G l := partner_mem_low_of_isUnsupported hh'M huns hyh'.symm he_y
        have hny : ¬ IsNeedyVertex G l y := by
          intro hny'; rcases isNeedyVertex_iff.mp hny' with ⟨_, hd2 | ⟨hd3, hf1⟩⟩
          · rcases hdeg_y with _ | ⟨_, _⟩ <;> omega
          · rcases hdeg_y with _ | ⟨_, hnf⟩
            exacts [by omega, hnf hf1]
        have hor_y := reasonable_or_richWithRecipient_of_mll hh'M huL hyL hyu.symm he_y hnu hny
          (by omega) huns (fun hr ↦ by have := (isRichPair_iff.mp hr).2.2; omega)
        have he_y_inc : ({h', u, y} : Finset V) ∈ G.incEdges u :=
          mem_incEdges_iff.mpr ⟨he_y, by simp⟩
        have hfl3 := oneFlatTwoCount_le_degree_sub_two
          (ne_ml_edge_of_ne_nonLow (u' := y) hh'M hh'h huL hw₀L).symm he_w₀_inc he_y_inc hno_w₀
          (no_oneFlat_two_of_ml_edge hh'M (fun ⟨hd2, _⟩ ↦
            hny (isNeedyVertex_iff.mpr ⟨hyL, Or.inl hd2⟩)))
        have hrr1 := one_le_two_rich_add_reas_of_or he_y_inc hor_y
        exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
      · have hy12_ne : ({h', u, y₁} : Finset V) ≠ {h', u, y₂} := fun hEq ↦ by
          have : y₁ ∈ ({h', u, y₂} : Finset V) := hEq ▸ by simp
          simp [hy₁h', hy₁u, hy₁₂] at this
        have hfl2 := oneFlatTwoCount_le_degree_sub_three
          (ne_ml_edge_of_ne_nonLow (u' := y₁) hh'M hh'h huL hw₀L).symm
          (ne_ml_edge_of_ne_nonLow (u' := y₂) hh'M hh'h huL hw₀L).symm hy12_ne
          he_w₀_inc (mem_incEdges_iff.mpr ⟨he_y₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he_y₂, by simp⟩)
          hno_w₀ (no_oneFlat_two_of_ml_edge hh'M hnfy₁) (no_oneFlat_two_of_ml_edge hh'M hnfy₂)
        exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
    · have hcod_h'u1 : G.codegree {h', u} = 1 := by omega
      by_cases hnz : ¬ IsNeedyVertex G l z
      · have hor_h' := reasonable_or_richWithRecipient_of_mll hh'M huL hzL huz he_h' hnu hnz
          (by omega) huns (fun hr ↦ by have := (isRichPair_iff.mp hr).2.2; omega)
        have hfl3 := oneFlatTwoCount_le_degree_sub_two
          (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL hw₀L).symm he_w₀_inc he_h'_inc hno_w₀
          (no_oneFlat_two_of_ml_edge hh'M (fun ⟨hd2, _⟩ ↦
            hnz (isNeedyVertex_iff.mpr ⟨hzL, Or.inl hd2⟩)))
        have hrr1 := one_le_two_rich_add_reas_of_or he_h'_inc hor_h'
        exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
      push Not at hnz
      have hdz8 : G.degree z ≤ 8 := by rcases (isNeedyVertex_iff.mp hnz).2 with _ | ⟨_, _⟩ <;> omega
      have hnfz :=
        not_isKFlat_one_of_codegree_one_notMem_bfR4' hh'M huL huR4 huz he_h' hcod_h'u1 hdz8
      have hdz2 : G.degree z = 2 :=
        (isNeedyVertex_iff.mp hnz).2.resolve_right fun ⟨_, hf1⟩ ↦ hnfz hf1
      have hno_h' := no_oneFlat_two_of_ml_edge (v := u) (w := z) hh'M (fun ⟨_, hf1⟩ ↦ hnfz hf1)
      have hfl3 := oneFlatTwoCount_le_degree_sub_two
        (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL hw₀L).symm he_w₀_inc he_h'_inc hno_w₀
        hno_h'
      by_cases he_huz : ({h, u, z} : Finset V) ∈ G.edges
      · have hhz : h ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hhM)
        rcases coneighbors hsat hl hn hhM huL huR4 (by omega) (by omega) with
          ⟨y, hyh, hyu, he_y, hdeg_y⟩ |
          ⟨y₁, y₂, hy₁₂, hy₁h, hy₁u, hy₂h, _, he_y₁, he_y₂, hnfy₁, hnfy₂⟩
        · have hyz : y ≠ z := by rcases hdeg_y with _ | ⟨_, _⟩ <;> (rintro rfl; omega)
          have he_yz_ne : ({h, u, y} : Finset V) ≠ {h, u, z} := fun hEq ↦ by
            have : y ∈ ({h, u, z} : Finset V) := hEq ▸ by simp
            simp [hyh, hyu, hyz] at this
          have hnf_y : ¬ (G.degree y = 2 ∧ IsKFlat G l 1 y) := by
            rintro ⟨_, _⟩; rcases hdeg_y with _ | ⟨_, _⟩ <;> omega
          have hfl2 := oneFlatTwoCount_le_degree_sub_three he_yz_ne
            (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL
              (partner_mem_low_of_isUnsupported hhM huns hyh.symm he_y)).symm
            (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL hzL).symm
            (mem_incEdges_iff.mpr ⟨he_y, by simp⟩) (mem_incEdges_iff.mpr ⟨he_huz, by simp⟩)
            he_h'_inc (no_oneFlat_two_of_ml_edge hhM hnf_y)
            (no_oneFlat_two_of_ml_edge hhM (fun ⟨_, hf1⟩ ↦ hnfz hf1)) hno_h'
          exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
        · have hy12_ne : ({h, u, y₁} : Finset V) ≠ {h, u, y₂} := fun hEq ↦ by
            have : y₁ ∈ ({h, u, y₂} : Finset V) := hEq ▸ by simp
            simp [hy₁h, hy₁u, hy₁₂] at this
          have hfl2 := oneFlatTwoCount_le_degree_sub_three hy12_ne
            (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL
              (partner_mem_low_of_isUnsupported hhM huns hy₁h.symm he_y₁)).symm
            (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL
              (partner_mem_low_of_isUnsupported hhM huns hy₂h.symm he_y₂)).symm
            (mem_incEdges_iff.mpr ⟨he_y₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he_y₂, by simp⟩)
            he_h'_inc (no_oneFlat_two_of_ml_edge hhM hnfy₁)
            (no_oneFlat_two_of_ml_edge hhM hnfy₂) hno_h'
          exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
      · by_cases hcod_uz2 : 2 ≤ G.codegree {u, z}
        · rcases exists_other_edge_on_pair {h', u, z} hcod_uz2 with
            ⟨e₂_uz, he₂_uzG, he₂_uz_ne, hue₂_uz, hze₂_uz⟩
          have he₂_ne_w₀ : ({h, u, w₀} : Finset V) ≠ e₂_uz := fun hEq ↦ by
            have hz_in : z ∈ ({h, u, w₀} : Finset V) := hEq.symm ▸ hze₂_uz
            have hhz : z ≠ h := fun h1 ↦ disjoint_left.mp hdisj hzL (h1 ▸ hhM)
            exact he_huz ((by simpa [hhz, huz.symm] using hz_in : z = w₀) ▸ he_w₀)
          have hno_e₂ : ¬ ∃ t ∈ e₂_uz, t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
            rintro ⟨t, hte₂, htu, _, hft⟩
            have he₂_eq : e₂_uz = {z, u, t} := edge_eq_of_mem_three he₂_uzG hze₂_uz hue₂_uz hte₂
              huz.symm (fun hEq ↦ hnfz (hEq.symm ▸ hft)) htu.symm
            exact hnfz (isKFlat_one_of_deg_two_ml_low hh'M huL hzL huL (isKFlat_iff.mp hft).1
              he_h' (he₂_eq ▸ he₂_uzG) (he₂_eq ▸ he₂_uz_ne.symm) hdz2)
          have hfl2 := oneFlatTwoCount_le_degree_sub_three
            (ne_ml_edge_of_ne_nonLow (u' := z) hh'M hh'h huL hw₀L).symm
            he₂_ne_w₀ he₂_uz_ne.symm he_w₀_inc he_h'_inc
            (mem_incEdges_iff.mpr ⟨he₂_uzG, hue₂_uz⟩) hno_w₀ hno_h' hno_e₂
          exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩
        · have hzR4 := notMem_bfR4_of_adj huL huR4 (by omega)
            (mem_openNhbd_singleton_iff.mpr ⟨huz.symm, {h', u, z}, he_h', by simp, by simp⟩)
          have hcod_h'z1 : G.codegree {h', z} = 1 := by
            have := codegree_pos_of_edge h' z he_h' (by simp) (by simp)
            have := codegree_lt_degree_of_notMem_bfR4 hh'M (by omega) hzR4; omega
          have hh'u : h' ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh'M)
          have hh'z : h' ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hh'M)
          have hbad_h'u := isBadPair_of_edge_codegree_le_one hsat hh'u he_h' (by omega) (by omega)
          have hbad_h'z := isBadPair_of_edge_codegree_le_one hsat hh'z (edge_132 he_h')
            (by omega) (by rw [codegree_comm]; omega)
          have hcod_uz1 : G.codegree {u, z} = 1 := by
            have := codegree_pos_of_edge u z he_h' (by simp) (by simp); omega
          have ⟨a₀, b₀, ha₀b₀, ha₀_out, hb₀_out, he_uab₀, he_zab₀⟩ :
              ∃ a b : V, a ≠ b ∧ a ∉ ({h', u, z} : Finset V) ∧ b ∉ ({h', u, z} : Finset V) ∧
                ({u, a, b} : Finset V) ∈ G.edges ∧ ({z, a, b} : Finset V) ∈ G.edges := by
            by_contra hno; exact hu_not_gR5 (mem_garbageR5_iff.mpr
              ⟨by omega, huR4, h', hh'M, z, huz, he_h', hdz2, hcod_uz1, hbad_h'u, hbad_h'z, hno⟩)
          have hua₀ : u ≠ a₀ := fun hEq ↦ ha₀_out (by simp [hEq])
          have hub₀ : u ≠ b₀ := fun hEq ↦ hb₀_out (by simp [hEq])
          have hu_not_zab₀ : u ∉ ({z, a₀, b₀} : Finset V) := by simp [huz, hua₀, hub₀]
          have he_zab_ne : ({h', u, z} : Finset V) ≠ {z, a₀, b₀} :=
            fun hEq ↦ hu_not_zab₀ (hEq ▸ by simp)
          have hM_ab : a₀ ∈ nonLowVertices G l ∨ b₀ ∈ nonLowVertices G l := by
            by_contra hnotM; push Not at hnotM
            have haL : a₀ ∈ lowVertices G l := by
              by_contra hnL
              exact hnotM.1 (by rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ _, hnL⟩)
            have hbL : b₀ ∈ lowVertices G l := by
              by_contra hnL
              exact hnotM.2 (by rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ _, hnL⟩)
            exact hnfz (isKFlat_one_of_deg_two_ml_low hh'M huL hzL haL hbL
              he_h' he_zab₀ he_zab_ne hdz2)
          have ⟨a, b, haM, hab, ha_out, hb_out, he_aub, he_zab⟩ :
              ∃ a b : V, a ∈ nonLowVertices G l ∧ a ≠ b ∧ a ∉ ({h', u, z} : Finset V) ∧
                b ∉ ({h', u, z} : Finset V) ∧ ({a, u, b} : Finset V) ∈ G.edges ∧
                ({z, a, b} : Finset V) ∈ G.edges :=
            hM_ab.elim
              (fun haM ↦ ⟨a₀, b₀, haM, ha₀b₀, ha₀_out, hb₀_out, edge_213 he_uab₀, he_zab₀⟩)
              fun hbM ↦ ⟨b₀, a₀, hbM, ha₀b₀.symm, hb₀_out, ha₀_out,
                edge_213 (edge_132 he_uab₀), edge_132 he_zab₀⟩
          have hbL : b ∈ lowVertices G l := partner_mem_low_of_isUnsupported haM huns hab he_aub
          have hua : u ≠ a := fun hEq ↦ ha_out (by simp [hEq])
          have hub : u ≠ b := fun hEq ↦ hb_out (by simp [hEq])
          have hu_not_zab : u ∉ ({z, a, b} : Finset V) := by simp [huz, hua, hub]
          have hcod_ab2 : 2 ≤ G.codegree {a, b} := two_le_codegree_of_two_edges he_aub he_zab
            (fun hEq ↦ hu_not_zab (hEq ▸ by simp)) (by simp) (by simp) (by simp) (by simp)
          have hnb : ¬ IsNeedyVertex G l b := by
            rintro hnb'; rcases isNeedyVertex_iff.mp hnb' with ⟨_, hd2 | ⟨_, hf1⟩⟩
            · have := codegree_lt_degree_of_notMem_bfR4 haM (by omega)
                (notMem_bfR4_of_adj huL huR4 (by omega)
                  (mem_openNhbd_singleton_iff.mpr ⟨hub.symm, {a, u, b}, he_aub, by simp, by simp⟩))
              omega
            · exact not_isKFlat_one_of_two_le_codegree haM hcod_ab2 hf1
          have hah : a ≠ h := fun hEq ↦ by
            have he_zhb : ({z, h, b} : Finset V) ∈ G.edges := hEq ▸ he_zab
            have hu_not_zhb : u ∉ ({z, h, b} : Finset V) := hEq ▸ hu_not_zab
            have hz_ed : ∀ g ∈ G.edges, z ∈ g → g = {h', u, z} ∨ g = {z, h, b} := fun g hg hzg ↦
              edges_of_deg_two hdz2
                (fun h1 : ({h', u, z} : Finset V) = {z, h, b} ↦ hu_not_zhb (h1 ▸ by simp))
                he_h' (by simp) he_zhb (by simp) hg hzg
            have hhz : h ≠ z := fun h1 ↦ disjoint_left.mp hdisj hzL (h1 ▸ hhM)
            rcases exists_isLink_avoiding_of_two_inter_incident hsat hhu hhz huz he_huz
                (fun g hg hzg ↦ (hz_ed g hg hzg).elim
                  (fun h1 ↦ h1 ▸ two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huz)
                  (fun h2 ↦ h2 ▸ two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hhz))
              with ⟨p₁, p₂, q, hl, _, _⟩
            exact (isBadPair_iff.mp hbad_hu).2 (isGoodPair_iff.mpr ⟨p₁, p₂, q, hl⟩)
          have hah' : a ≠ h' := fun hEq ↦ ha_out (by simp [hEq])
          have hnrich_au : ¬ IsRichPair G l a u := fun hr ↦ by
            have hcod_au3 := (isRichPair_iff.mp hr).2.2
            have hsub4 : ({{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, {h', u, z}} : Finset _) ⊆
                G.incEdges u := fun g hg ↦ by
              simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl | rfl
              exacts [mem_incEdges_iff.mpr ⟨he₁G_raw, by simp⟩,
                mem_incEdges_iff.mpr ⟨he₂G, by simp⟩,
                mem_incEdges_iff.mpr ⟨he₃G, by simp⟩, he_h'_inc]
            have hle := card_le_card (show G.edges.filter ({a, u} ⊆ ·) ⊆
                G.incEdges u \ {{h, u, v₁}, {h, u, v₂}, {h, u, v₃}, {h', u, z}} from fun g hg ↦ by
              rcases mem_filter.mp hg with ⟨hgG, hsubg⟩
              rcases exists_third_of_mem_edges hgG (hsubg (mem_insert_self a {u}))
                (hsubg (by simp)) hua.symm with ⟨x, _, _, rfl⟩
              exact mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hgG, by simp⟩, by
                simp [ne_ml_edge_of_ne_nonLow haM hah huL hv₁L,
                  ne_ml_edge_of_ne_nonLow haM hah huL hv₂L,
                  ne_ml_edge_of_ne_nonLow haM hah huL hv₃L,
                  ne_ml_edge_of_ne_nonLow haM hah' huL hzL]⟩)
            rw [← codegree_def, card_sdiff_of_subset hsub4,
              card_insert_of_notMem (by simp [he₂₁_ne.symm, he₃₁_ne.symm,
                (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₁L).symm]),
              card_insert_of_notMem (by simp [he₂₃_ne,
                (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₂L).symm]),
              card_pair (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₃L).symm, ← degree_def] at hle
            omega
          have hor_a := reasonable_or_richWithRecipient_of_mll haM huL hbL hub he_aub hnu hnb
            (by omega) huns hnrich_au
          have hrr1 := one_le_two_rich_add_reas_of_or (mem_incEdges_iff.mpr ⟨he_aub, by simp⟩) hor_a
          exact isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩

end RichVerticesHelpful

/-! ### 3. Claim 6.10: Exceptions of Exceptional Edges Outside `𝐑₉'` Are Helpful -/

section ExceptionalHelpful

variable {V : Type*}

/-- If `e` is an exceptional edge with exception `v ∉ bfR9' G l`, then `v` is helpful whenever
`G` is `C_3^{(3)}`-saturated, `9 ≤ l`, and `l ^ 3 ≤ |V|`. -/
theorem isHelpful_of_isExceptionalWithException [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {e : Finset V} {v : V}
    (hvR9 : v ∉ bfR9' G l) (hexc : IsExceptionalWithException G l e v) :
    IsHelpful G l v := by
  rcases isExceptionalWithException_iff.mp hexc with
    ⟨heG, h, hhM, u, huL, hvL, hvu, rfl, hdu, hcod_hv, hdv4, _, _⟩
  have hvR8 : v ∉ bfR8' G l := fun hm ↦ hvR9 (bfR8'_subset_bfR9' G l hm)
  by_cases hcond : IsSupported G l v ∨ 6 ≤ G.degree v
  · exact isHelpful_of_isSupported_or_six_le hsat hl hn hvL hvR8 (by omega) hcond
  push Not at hcond; rcases hcond with ⟨hsupp, hdv5⟩
  have huns : IsUnsupported G l v := isUnsupported_iff.mpr ⟨hvL, hsupp⟩
  have hvR4 : v ∉ bfR4' G l := fun hm ↦ hvR9 (bfR4'_subset_bfR9' G l hm)
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhv : h ≠ v := fun hEq ↦ disjoint_left.mp hdisj hvL (hEq ▸ hhM)
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hreas_e := isReasonableEdge_of_isExceptionalWithException hexc
  have he_inc : ({h, v, u} : Finset V) ∈ G.incEdges v := mem_incEdges_iff.mpr ⟨heG, by simp⟩
  have hrr1 := one_le_two_rich_add_reas_of_or he_inc (Or.inl hreas_e)
  rcases exists_second_partner_of_codegree_two hhv heG (by omega) with
    ⟨z, hzh, hzv, hzu, he₂, hhv_edges⟩
  have hzL : z ∈ lowVertices G l := partner_mem_low_of_isUnsupported hhM huns hzh.symm he₂
  have hdz_ne2 : G.degree z ≠ 2 := fun hdz2 ↦ hvR9
    (subset_bfR9'_of_ml2_codegree_two hsat hhM hvL hzL hzv.symm he₂ hdz2 (by omega) hcod_hv
      (by simp))
  have hdz_ge2 : 2 ≤ G.degree z := by
    by_contra hlt; exact notMem_bfR4_of_adj hvL hvR4 (by omega)
      (mem_openNhbd_singleton_iff.mpr ⟨hzv, {h, v, z}, he₂, by simp, by simp⟩)
      (mem_bfR4_of_degree_le_one hl hn (by omega))
  have he₂_ne : ({h, v, u} : Finset V) ≠ {h, v, z} := fun hEq ↦ by
    have : z ∈ ({h, v, u} : Finset V) := hEq.symm ▸ (by simp); simp [hzh, hzv, hzu] at this
  have he₂_inc : ({h, v, z} : Finset V) ∈ G.incEdges v := mem_incEdges_iff.mpr ⟨he₂, by simp⟩
  have hno₁ := no_oneFlat_two_of_ml_edge (v := v) (w := u) hhM (fun ⟨_, _⟩ ↦ by omega)
  have hno₂ := no_oneFlat_two_of_ml_edge (v := v) (w := z) hhM (fun ⟨_, _⟩ ↦ by omega)
  have hfl2 := oneFlatTwoCount_le_degree_sub_two he₂_ne he_inc he₂_inc hno₁ hno₂
  by_cases hdv_gt4 : G.degree v = 5 ∨ oneFlatTwoCount G l v ≤ 1
  · exact isHelpful_iff_nat.mpr ⟨hvL, by omega, by omega⟩
  push Not at hdv_gt4
  have hnv : ¬ IsNeedyVertex G l v := fun h' ↦ by
    rcases (isNeedyVertex_iff.mp h').2 with _ | ⟨_, _⟩ <;> omega
  by_cases hnz : ¬ IsNeedyVertex G l z
  · have hor₂ := reasonable_or_richWithRecipient_of_mll hhM hvL hzL hzv.symm he₂ hnv hnz
      (by omega) huns (fun hr ↦ by have := (isRichPair_iff.mp hr).2.2; omega)
    have hrr2 := two_le_two_rich_add_reas_of_two_or he_inc he₂_inc he₂_ne hreas_e hor₂
    exact isHelpful_iff_nat.mpr ⟨hvL, by omega, by omega⟩
  exfalso; push Not at hnz
  rcases (isNeedyVertex_iff.mp hnz).2 with _ | ⟨hdz_eq3, hfz1⟩
  · omega
  have hcod_hz1 : G.codegree {h, z} = 1 := by
    have := codegree_pos_of_edge h z he₂ (by simp) (by simp)
    by_contra hne1; exact not_isKFlat_one_of_two_le_codegree hhM (by omega) hfz1
  have hall_other : ∀ g ∈ G.incEdges v, g ≠ {h, v, u} → g ≠ {h, v, z} →
      ∃ t ∈ g, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := fun g hg hg1 hg2 ↦
    has_oneFlat_two_of_notMem_of_le_oneFlatTwoCount (S := {{h, v, u}, {h, v, z}})
      (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ he_inc) fun h ↦ (mem_singleton.mp h) ▸ he₂_inc)
      (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ hno₁) fun h ↦ (mem_singleton.mp h) ▸ hno₂)
      (by rw [card_pair he₂_ne]; omega) hg (by simp [hg1, hg2])
  have hother_subL : openNhbd G {v} \ {h} ⊆ lowVertices G l := by
    intro m hm; rcases mem_sdiff.mp hm with ⟨hmN, hmh_s⟩
    have hmh : m ≠ h := by simpa using hmh_s
    by_contra hmNotL
    have hmM : m ∈ nonLowVertices G l := by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ m, hmNotL⟩
    have hmv : m ≠ v := fun h1 ↦ disjoint_left.mp hdisj hvL (h1 ▸ hmM)
    have hmu : m ≠ u := fun h1 ↦ disjoint_left.mp hdisj huL (h1 ▸ hmM)
    have hmz : m ≠ z := fun h1 ↦ disjoint_left.mp hdisj hzL (h1 ▸ hmM)
    have hm_not1 : m ∉ ({h, v, u} : Finset V) := by simp [hmh, hmv, hmu]
    have hm_not2 : m ∉ ({h, v, z} : Finset V) := by simp [hmh, hmv, hmz]
    rcases mem_openNhbd_singleton_iff.mp hmN with ⟨_, g, hgG, hmg, hvg⟩
    rcases hall_other g (mem_incEdges_iff.mpr ⟨hgG, hvg⟩)
      (fun hEq ↦ hm_not1 (hEq ▸ hmg)) (fun hEq ↦ hm_not2 (hEq ▸ hmg)) with ⟨t, htg, htv, hdt, hft⟩
    have htm : t ≠ m := fun hEq ↦ disjoint_left.mp hdisj (isKFlat_iff.mp hft).1 (hEq ▸ hmM)
    have hg_eq : g = {m, v, t} := edge_eq_of_mem_three hgG hmg hvg htg hmv htm.symm htv.symm
    have hcod3 := codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' hsat hmM hvL htv.symm
      (hg_eq ▸ hgG) hdt hft hvR4
    have hsub_sd : G.edges.filter ({m, v} ⊆ ·) ⊆ G.incEdges v \ {{h, v, u}, {h, v, z}} := by
      intro f hf; rcases mem_filter.mp hf with ⟨hfG, hsubf⟩
      have hmf : m ∈ f := hsubf (mem_insert_self m {v})
      refine mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hfG, hsubf (by simp)⟩, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun hEq ↦ hm_not1 (hEq ▸ hmf), fun hEq ↦ hm_not2 (hEq ▸ hmf)⟩
    have hle := card_le_card hsub_sd
    rw [← codegree_def, card_sdiff_of_subset
      (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ he_inc) fun h ↦ (mem_singleton.mp h) ▸ he₂_inc),
      card_pair he₂_ne, ← degree_def] at hle; omega
  have hlink_shape : ∀ p₁ p₂ y, IsLink G h v p₁ p₂ y →
      y ≠ u ∧ y ≠ z ∧ y ≠ h ∧ y ≠ v ∧ G.degree y = 2 ∧ p₁ = {h, u, y} ∧ p₂ = {v, z, y} := by
    intro p₁ p₂ y hl_hv
    have hu_un := hl_hv.mem_union_of_not_embeds hsat.not_embeds heG
    have hz_un := hl_hv.mem_union_of_not_embeds hsat.not_embeds he₂
    have hz_not₁ : z ∉ p₁ := fun hz₁ ↦ hl_hv.notMem_left
      ((eq_of_codegree_eq_one hcod_hz1 he₂ hl_hv.mem_edges_left (by simp) (by simp)
          hl_hv.mem_left hz₁) ▸ by simp)
    have hz₂ : z ∈ p₂ := (mem_union.mp hz_un).resolve_left hz_not₁
    rcases hall_other p₂ (mem_incEdges_iff.mpr ⟨hl_hv.mem_edges_right, hl_hv.mem_right⟩)
      (fun hEq ↦ hl_hv.notMem_right (hEq ▸ by simp)) (fun hEq ↦ hl_hv.notMem_right (hEq ▸ by simp))
      with ⟨t₀, ht₀, ht₀v, hdt₀, _⟩
    have hu_not₂ : u ∉ p₂ := fun hu₂ ↦ by
      rw [edge_eq_of_mem_three hl_hv.mem_edges_right hl_hv.mem_right hu₂ hz₂
        hvu hzv.symm hzu.symm] at ht₀
      simp only [mem_insert, mem_singleton] at ht₀; rcases ht₀ with ht1 | ht2 | ht3
      exacts [ht₀v ht1, by subst ht2; omega, by subst ht3; omega]
    have hu₁ : u ∈ p₁ := (mem_union.mp hu_un).resolve_right hu_not₂
    have hy₁ : y ∈ p₁ := (mem_inter.mp (hl_hv.inter_eq ▸ mem_singleton_self y)).1
    have hy₂ : y ∈ p₂ := (mem_inter.mp (hl_hv.inter_eq ▸ mem_singleton_self y)).2
    have hyh : y ≠ h := fun hEq ↦ hl_hv.notMem_right (hEq ▸ hy₂)
    have hyv : y ≠ v := fun hEq ↦ hl_hv.notMem_left (hEq ▸ hy₁)
    have hyu : y ≠ u := fun hEq ↦ hu_not₂ (hEq ▸ hy₂)
    have hyz : y ≠ z := fun hEq ↦ hz_not₁ (hEq ▸ hy₁)
    have hp₁_eq := edge_eq_of_mem_three hl_hv.mem_edges_left hl_hv.mem_left hu₁ hy₁
      hhu hyh.symm hyu.symm
    have hp₂_eq := edge_eq_of_mem_three hl_hv.mem_edges_right hl_hv.mem_right hz₂ hy₂
      hzv.symm hyv.symm hyz.symm
    have ht₀y : t₀ = y := by
      rw [hp₂_eq] at ht₀; simp only [mem_insert, mem_singleton] at ht₀
      rcases ht₀ with ht1 | ht2 | ht3; exacts [absurd ht1 ht₀v, by subst ht2; omega, ht3]
    exact ⟨hyu, hyz, hyh, hyv, ht₀y ▸ hdt₀, hp₁_eq, hp₂_eq⟩
  rcases isGoodPair_iff.mp (isGoodPair_of_notMem_bfR4 hhM hhv (by omega) hother_subL
    (fun hm ↦ hvR4 (bfR4_subset_bfR4' G l hm))) with ⟨p₁, p₂, y, hl₁⟩
  rcases hlink_shape p₁ p₂ y hl₁ with ⟨hyu, hyz, hyh, hyv, hdy2, hp₁_eq, hp₂_eq⟩
  have hp₁G : ({h, u, y} : Finset V) ∈ G.edges := hp₁_eq ▸ hl₁.mem_edges_left
  have hp₂G : ({v, z, y} : Finset V) ∈ G.edges := hp₂_eq ▸ hl₁.mem_edges_right
  have hp₁₂_ne : ({h, u, y} : Finset V) ≠ {v, z, y} := fun hEq ↦
    hl₁.notMem_right (hp₂_eq.symm ▸ hEq ▸ by simp)
  have hy_edges : ∀ g ∈ G.edges, y ∈ g → g = {h, u, y} ∨ g = {v, z, y} := fun g hg hyg ↦
    edges_of_deg_two hdy2 hp₁₂_ne hp₁G (by simp) hp₂G (by simp) hg hyg
  have hhvy_not : ({h, v, y} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases hhv_edges _ hm (by simp) (by simp) with hEq | hEq
    · have : y ∈ ({h, v, u} : Finset V) := hEq ▸ (by simp); simp [hyh, hyv, hyu] at this
    · have : y ∈ ({h, v, z} : Finset V) := hEq ▸ (by simp); simp [hyh, hyv, hyz] at this
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hhv hyh.symm hyv.symm hhvy_not
      (fun g hg hyg ↦ (hy_edges g hg hyg).elim
        (fun h1 ↦ h1 ▸ two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hyh.symm)
        (fun h2 ↦ h2 ▸ two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hyv.symm)) with
    ⟨q₁, q₂, y', hl₂, _, hy_not_q₂⟩
  rcases hlink_shape q₁ q₂ y' hl₂ with ⟨_, _, _, _, _, _, hq₂_eq⟩
  have hq₂G : ({v, z, y'} : Finset V) ∈ G.edges := hq₂_eq ▸ hl₂.mem_edges_right
  have hh_not_p₂ : h ∉ ({v, z, y} : Finset V) := by simp [hhv, hzh.symm, hyh.symm]
  have hh_not_q₂ : h ∉ ({v, z, y'} : Finset V) := fun hm ↦ hl₂.notMem_right (hq₂_eq ▸ hm)
  have hcod_vz3 := three_le_codegree_of_three_edges v z he₂ hp₂G hq₂G
    (fun hEq ↦ hh_not_p₂ (hEq ▸ by simp)) (fun hEq ↦ hh_not_q₂ (hEq ▸ by simp))
    (fun hEq ↦ hy_not_q₂ (hq₂_eq ▸ hEq ▸ by simp))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have := codegree_pair_le_degree_right G v z
  have hcardV : G.degree z + 3 ≤ Fintype.card V := by have := Nat.pow_le_pow_left hl 3; omega
  have := degree_ge_add_two_of_codegree_eq_degree hsat hzv.symm (by omega) hcardV; omega

end ExceptionalHelpful

end Papers.arxiv_2202_07149

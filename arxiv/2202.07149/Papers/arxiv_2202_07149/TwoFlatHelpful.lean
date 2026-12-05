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

public import Papers.arxiv_2202_07149.TwoFlatFive

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Helpful Vertices: `2^+`-Flat `4`-Vertices Outside `𝐑₉'`

Formalizes Lemma 6.12 (`isHelpful_of_atLeastTwoFlat_degree_four`) of Section 6
(`arXiv:2202.07149`) and re-exports Lemma 6.11 (`isHelpful_of_atLeastTwoFlat_degree_five`) from
`TwoFlatFive`, completing the proof that all `2^+`-flat vertices of degree `5` or `4` in
`lowVertices G l \ bfR9' G l` are helpful.

## Main declarations

- `Papers.arxiv_2202_07149.isHelpful_of_atLeastTwoFlat_degree_four`

## Source correspondence

References to `saturation_for_3uniform_loose_3cycle.tex`
(`arXiv:2202.07149`):
-  (lines 1337–1393):
  `isHelpful_of_atLeastTwoFlat_degree_four`.

## Formalization Notes

-  Case 2 (lines 1348, 1350): when `mWeight G l u = 3`
  with all `d(m, u) ≤ 2`, at least one `h' ∈ M` satisfies `d(h'u) = 1`; excluding `2 ≤ d(uz)` uses
  Lemma 6.7 when `u` has an `M`-neighbor of codegree `2`, and saturation link
  analysis on `{u, t, z}` and `{z, t, w}` when `u` has three `M`-neighbors of codegree `1`.
-  Case 3.2 (lines 1365, 1373): `d(uv_i) < d(v_i) = 3`
  follows from Claim 4.3 since `d(u) = 4 < 3 + 2`.
-  Case 4.2 (line 1392): `{u, a, b} = {h', u, z'}` gives
  `{h', z, z'} ∈ E(G)` and `2 ≤ d(h'z')` (`z'` is intended where `z` is written); if `z'` is
  supported (`3 ≤ d(z')`), `d(h'z') ≥ 3`, or `d(z') ≥ 8`, `{h', u, z'}` is rich with recipient `u`,
  and otherwise Lemma 6.7 on `{h', z', z}` gives `z ∈ R_5' ⊆ R_9` and `u ∈ R_9'`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Local Hypergraph, `M`-Weight Decomposition, and Discharging Helpers -/

section LocalHelpers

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

private lemma edges_of_deg_two {v : V} {e₁ e₂ : Finset V} (hd : G.degree v = 2) (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ := by
  have hinc : G.incEdges v = {e₁, e₂} := incEdges_eq_of_subset_card
    (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ mem_incEdges_iff.mpr ⟨he₁, hv₁⟩)
      fun hp' ↦ (mem_singleton.mp hp') ▸ mem_incEdges_iff.mpr ⟨he₂, hv₂⟩)
    (by rw [card_pair h12, hd])
  simpa using (hinc ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩ : g ∈ ({e₁, e₂} : Finset (Finset V)))

private lemma edges_of_deg_three {v : V} {e₁ e₂ e₃ : Finset V} (hd : G.degree v = 3)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    (he₃ : e₃ ∈ G.edges) (hv₃ : v ∈ e₃)
    {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  have hinc : G.incEdges v = {e₁, e₂, e₃} := incEdges_eq_of_subset_card
    (fun p hp ↦ by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl
      exacts [mem_incEdges_iff.mpr ⟨he₁, hv₁⟩, mem_incEdges_iff.mpr ⟨he₂, hv₂⟩,
        mem_incEdges_iff.mpr ⟨he₃, hv₃⟩])
    (by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hd])
  simpa using (hinc ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩ : g ∈ ({e₁, e₂, e₃} : Finset (Finset V)))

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

private lemma embed_six {x y z a b c : V} (hp : List.Pairwise (· ≠ ·) [x, y, z, a, b, c])
    (h1 : ({x, y, a} : Finset V) ∈ G.edges) (h2 : ({y, z, b} : Finset V) ∈ G.edges)
    (h3 : ({z, x, c} : Finset V) ∈ G.edges) : (looseCycle 3 3).Embeds G :=
  looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨x, y, z, a, b, c, hp, h1, h2, h3⟩

end PureHypergraph

section FiniteHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}

private lemma bfR4'_subset_bfR9' (G : UniformHypergraph 3 V) (l : ℕ) : bfR4' G l ⊆ bfR9' G l :=
  (bfR4'_subset_bfR5' G l).trans <| (bfR5'_subset_bfR6' G l).trans <|
    (bfR6'_subset_bfR7' G l).trans <| (bfR7'_subset_bfR8' G l).trans (bfR8'_subset_bfR9' G l)

private lemma bfR5'_subset_bfR9 (G : UniformHypergraph 3 V) (l : ℕ) : bfR5' G l ⊆ bfR9 G l :=
  (bfR5'_subset_bfR6' G l).trans <| (bfR6'_subset_bfR7' G l).trans <|
    (bfR7'_subset_bfR8' G l).trans (bfR8'_subset_bfR9 G l)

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

private lemma isKFlat_one_of_deg_two_ml_low {h u z : V} {e₂ : Finset V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hzL : z ∈ lowVertices G l)
    (he₁ : ({h, u, z} : Finset V) ∈ G.edges) (he₂ : e₂ ∈ G.edges) (hze₂ : z ∈ e₂)
    (he₂L : e₂ ⊆ lowVertices G l) (hne : ({h, u, z} : Finset V) ≠ e₂)
    (hdz : G.degree z = 2) : IsKFlat G l 1 z := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hinc_z : G.incEdges z = {{h, u, z}, e₂} := incEdges_eq_of_subset_card
    (fun g hg ↦ (mem_insert.mp hg).elim (· ▸ mem_incEdges_iff.mpr ⟨he₁, by simp⟩)
      fun hg' ↦ (mem_singleton.mp hg') ▸ mem_incEdges_iff.mpr ⟨he₂, hze₂⟩)
    (by rw [card_pair hne, hdz])
  have h1 : ({h, u, z} : Finset V) ∩ nonLowVertices G l = {h} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, hxM⟩ ↦ hx.elim id fun hx' ↦ hx'.elim
      (fun h1 ↦ absurd (h1 ▸ hxM) (disjoint_left.mp hdisj huL))
      (fun h2 ↦ absurd (h2 ▸ hxM) (disjoint_left.mp hdisj hzL)),
      fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hhM⟩⟩
  have h0 : e₂ ∩ nonLowVertices G l = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    disjoint_left.mp hdisj (he₂L (mem_inter.mp hx).1) (mem_inter.mp hx).2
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

private lemma not_isExceptionalEdge_of_not_rich_not_exc {h u w : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hwL : w ∈ lowVertices G l)
    (huw : u ≠ w) (hnrich : ¬ IsRichPair G l h u)
    (hnexc : ¬ IsExceptionalWithException G l {h, u, w} u) :
    ¬ IsExceptionalEdge G l {h, u, w} := by
  intro hexcE; rcases isExceptionalEdge_iff.mp hexcE with ⟨r, hexc⟩
  rcases isExceptionalWithException_iff.mp hexc with
    ⟨_, h0, hh0, a, haL, hrL, _, heEq, _, _, _, hrich_a, _⟩
  rcases mll_triple_match hhM hh0 huL hrL hwL haL huw heEq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [hnexc hexc, hnrich hrich_a]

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

private lemma two_le_two_rich_add_reas_of_both_or {u : V} {e₁ e₂ : Finset V}
    (he₁ : e₁ ∈ G.incEdges u) (he₂ : e₂ ∈ G.incEdges u) (hne : e₁ ≠ e₂)
    (hor₁ : IsReasonableEdge G l e₁ ∨ IsRichWithRecipient G l e₁ u)
    (hor₂ : IsReasonableEdge G l e₂ ∨ IsRichWithRecipient G l e₂ u) :
    2 ≤ 2 * richCount G l u + reasCount G l u := by
  classical
  rcases hor₁ with hreas₁ | hrich₁
  · rcases hor₂ with hreas₂ | hrich₂
    · have : 2 ≤ reasCount G l u := by
        rw [reasCount_def]
        exact one_lt_card.mpr
          ⟨e₁, mem_filter.mpr ⟨he₁, hreas₁⟩, e₂, mem_filter.mpr ⟨he₂, hreas₂⟩, hne⟩
      omega
    · have : 1 ≤ richCount G l u := by
        rw [richCount_def]; exact card_pos.mpr ⟨e₂, mem_filter.mpr ⟨he₂, hrich₂⟩⟩
      omega
  · have : 1 ≤ richCount G l u := by
      rw [richCount_def]; exact card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he₁, hrich₁⟩⟩
    omega

private lemma unpack_nonLow_incEdge {u : V} (huns : IsUnsupported G l u) {e : Finset V}
    (he_inc : e ∈ G.incEdges u) (hne : (e ∩ nonLowVertices G l).Nonempty) :
    ∃ h ∈ nonLowVertices G l, ∃ w ∈ lowVertices G l, u ≠ w ∧ e = {h, u, w} := by
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  rcases mem_incEdges_iff.mp he_inc with ⟨heG, hue⟩
  rcases hne with ⟨h, hhm⟩
  rcases mem_inter.mp hhm with ⟨hhe, hhM⟩
  have hhu : h ≠ u := fun hEq ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) huL (hEq ▸ hhM)
  rcases exists_third_of_mem_edges heG hhe hue hhu with ⟨w, hwh, hwu, rfl⟩
  exact ⟨h, hhM, w, partner_mem_low_of_isUnsupported hhM huns hwh.symm heG, hwu.symm, rfl⟩

private lemma mWeight_eq_card_nonLow_incEdges {u : V} (huns : IsUnsupported G l u) :
    mWeight G l u = #((G.incEdges u).filter fun e ↦ (e ∩ nonLowVertices G l).Nonempty) := by
  rw [mWeight_def, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun e he ↦ ?_
  rcases mem_incEdges_iff.mp he with ⟨heG, hue⟩
  have hle1 := huns.card_inter_nonLowVertices_le_one heG hue
  by_cases hne : (e ∩ nonLowVertices G l).Nonempty
  · have hge1 : 1 ≤ #(e ∩ nonLowVertices G l) := card_pos.mpr hne
    simp [hne]; omega
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma no_oneFlat_two_of_nonLow_incEdge (hsat : G.IsSaturated (looseCycle 3 3))
    {u : V} (huns : IsUnsupported G l u) (huR4 : u ∉ bfR4' G l)
    (hnrich : ∀ h, ¬ IsRichPair G l h u) {e : Finset V}
    (he_inc : e ∈ G.incEdges u) (hne : (e ∩ nonLowVertices G l).Nonempty) :
    ¬ ∃ t ∈ e, t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  rcases unpack_nonLow_incEdge huns he_inc hne with ⟨h, hhM, w, _, huw, rfl⟩
  refine no_oneFlat_two_of_ml_edge hhM fun ⟨hdw2, hfw1⟩ ↦ hnrich h (isRichPair_iff.mpr
    ⟨hhM, (isUnsupported_iff.mp huns).1,
      codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' hsat hhM
        (isUnsupported_iff.mp huns).1 huw (mem_incEdges_iff.mp he_inc).1 hdw2 hfw1 huR4⟩)

private lemma oneFlatTwoCount_le_degree_sub_mWeight (hsat : G.IsSaturated (looseCycle 3 3))
    {u : V} (huns : IsUnsupported G l u) (huR4 : u ∉ bfR4' G l)
    (hnrich : ∀ h, ¬ IsRichPair G l h u) :
    oneFlatTwoCount G l u ≤ G.degree u - mWeight G l u := by
  rw [mWeight_eq_card_nonLow_incEdges huns]
  exact oneFlatTwoCount_le_degree_sub (filter_subset _ _) fun e he ↦
    no_oneFlat_two_of_nonLow_incEdge hsat huns huR4 hnrich (mem_filter.mp he).1 (mem_filter.mp he).2

private lemma mWeight_two_split {u : V} (huns : IsUnsupported G l u) (hmw : mWeight G l u = 2) :
    (∃ h ∈ nonLowVertices G l, G.codegree {h, u} = 2 ∧
      openNhbd G {u} \ {h} ⊆ lowVertices G l ∧
      ∃ v₁ v₂ : V, v₁ ∈ lowVertices G l ∧ v₂ ∈ lowVertices G l ∧
        u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧
        ({h, u, v₁} : Finset V) ∈ G.edges ∧ ({h, u, v₂} : Finset V) ∈ G.edges ∧
        ({h, u, v₁} : Finset V) ≠ {h, u, v₂} ∧
        ∀ g ∈ G.incEdges u, g ≠ {h, u, v₁} → g ≠ {h, u, v₂} → g ⊆ lowVertices G l) ∨
    (∃ h ∈ nonLowVertices G l, ∃ h' ∈ nonLowVertices G l, h ≠ h' ∧
      G.codegree {h, u} = 1 ∧ G.codegree {h', u} = 1 ∧
      ∃ v₁ v₂ : V, v₁ ∈ lowVertices G l ∧ v₂ ∈ lowVertices G l ∧ u ≠ v₁ ∧ u ≠ v₂ ∧
        ({h, u, v₁} : Finset V) ∈ G.edges ∧ ({h', u, v₂} : Finset V) ∈ G.edges ∧
        ({h, u, v₁} : Finset V) ≠ {h', u, v₂} ∧
        ∀ g ∈ G.incEdges u, g ≠ {h, u, v₁} → g ≠ {h', u, v₂} → g ⊆ lowVertices G l) := by
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  let M_ed := (G.incEdges u).filter fun e ↦ (e ∩ nonLowVertices G l).Nonempty
  have hcard2 : #M_ed = 2 := by rw [← mWeight_eq_card_nonLow_incEdges huns, hmw]
  rcases card_eq_two.mp hcard2 with ⟨e₁, e₂, he₁₂, hMed_eq⟩
  have he₁_m : e₁ ∈ M_ed := hMed_eq ▸ by simp
  have he₂_m : e₂ ∈ M_ed := hMed_eq ▸ by simp
  rcases unpack_nonLow_incEdge huns (mem_filter.mp he₁_m).1 (mem_filter.mp he₁_m).2 with
    ⟨h₁, hh₁M, v₁, hv₁L, huv₁, rfl⟩
  rcases unpack_nonLow_incEdge huns (mem_filter.mp he₂_m).1 (mem_filter.mp he₂_m).2 with
    ⟨h₂, hh₂M, v₂, hv₂L, huv₂, rfl⟩
  have he₁G : ({h₁, u, v₁} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp (mem_filter.mp he₁_m).1).1
  have he₂G : ({h₂, u, v₂} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp (mem_filter.mp he₂_m).1).1
  have hlow_oth : ∀ g ∈ G.incEdges u, g ≠ {h₁, u, v₁} → g ≠ {h₂, u, v₂} → g ⊆ lowVertices G l := by
    intro g hg hg₁ hg₂ x hxg
    by_contra hxNotL
    have hxM : x ∈ nonLowVertices G l := by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ x, hxNotL⟩
    have hgm : g ∈ M_ed := mem_filter.mpr ⟨hg, ⟨x, mem_inter.mpr ⟨hxg, hxM⟩⟩⟩
    rw [hMed_eq] at hgm; simp [hg₁, hg₂] at hgm
  by_cases hh₁₂ : h₁ = h₂
  · subst h₂; left
    have hv₁₂ : v₁ ≠ v₂ := fun hEq ↦ he₁₂ (by simp [hEq])
    have hfilt : G.edges.filter ({h₁, u} ⊆ ·) = {{h₁, u, v₁}, {h₁, u, v₂}} := by
      ext g; simp only [mem_filter, mem_insert, mem_singleton, insert_subset_iff,
        singleton_subset_iff]
      refine ⟨fun ⟨hgG, hhg, hug⟩ ↦ ?_, fun hEq ↦ ?_⟩
      · have hgm : g ∈ M_ed := mem_filter.mpr
          ⟨mem_incEdges_iff.mpr ⟨hgG, hug⟩, ⟨h₁, mem_inter.mpr ⟨hhg, hh₁M⟩⟩⟩
        simpa [hMed_eq] using hgm
      · rcases hEq with rfl | rfl
        exacts [⟨he₁G, by simp, by simp⟩, ⟨he₂G, by simp, by simp⟩]
    have hcod2 : G.codegree {h₁, u} = 2 := by rw [codegree_def, hfilt, card_pair he₁₂]
    have hother : openNhbd G {u} \ {h₁} ⊆ lowVertices G l := by
      intro x hx; rcases mem_sdiff.mp hx with ⟨hxN, hxh₁⟩
      rcases mem_openNhbd_singleton_iff.mp hxN with ⟨_, g, hgG, hxg, hug⟩
      by_cases hg₁ : g = {h₁, u, v₁}
      · subst g; simp only [mem_insert, mem_singleton] at hxg
        rcases hxg with rfl | rfl | rfl
        exacts [absurd (mem_singleton_self _) hxh₁, huL, hv₁L]
      · by_cases hg₂ : g = {h₁, u, v₂}
        · subst g; simp only [mem_insert, mem_singleton] at hxg
          rcases hxg with rfl | rfl | rfl
          exacts [absurd (mem_singleton_self _) hxh₁, huL, hv₂L]
        · exact hlow_oth g (mem_incEdges_iff.mpr ⟨hgG, hug⟩) hg₁ hg₂ hxg
    exact ⟨h₁, hh₁M, hcod2, hother, v₁, v₂, hv₁L, hv₂L, huv₁, huv₂, hv₁₂, he₁G, he₂G, he₁₂,
      hlow_oth⟩
  · right
    have hcod_one : ∀ m v m' v' : V, m ∈ nonLowVertices G l → m' ∈ nonLowVertices G l → m ≠ m' →
        v ∈ lowVertices G l → v' ∈ lowVertices G l → ({m, u, v} : Finset V) ∈ G.edges →
        (M_ed = {{m, u, v}, {m', u, v'}}) → G.codegree {m, u} = 1 := by
      intro m v m' v' hmM hm'M hmm' hvL hv'L he_mv hMed'
      have hfilt : G.edges.filter ({m, u} ⊆ ·) = {{m, u, v}} := by
        ext g; simp only [mem_filter, mem_singleton, insert_subset_iff, singleton_subset_iff]
        refine ⟨fun ⟨hgG, hmg, hug⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨he_mv, by simp, by simp⟩⟩
        have hgm : g ∈ M_ed := mem_filter.mpr
          ⟨mem_incEdges_iff.mpr ⟨hgG, hug⟩, ⟨m, mem_inter.mpr ⟨hmg, hmM⟩⟩⟩
        rw [hMed'] at hgm; simp only [mem_insert, mem_singleton] at hgm
        rcases hgm with rfl | rfl
        · rfl
        · exfalso
          have hdisj := disjoint_lowVertices_nonLowVertices G l
          have hmu : m ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hmM)
          have hmv' : m ≠ v' := fun hEq ↦ disjoint_left.mp hdisj hv'L (hEq ▸ hmM)
          simp [hmm', hmu, hmv'] at hmg
      rw [codegree_def, hfilt, card_singleton]
    exact ⟨h₁, hh₁M, h₂, hh₂M, hh₁₂,
      hcod_one h₁ v₁ h₂ v₂ hh₁M hh₂M hh₁₂ hv₁L hv₂L he₁G hMed_eq,
      hcod_one h₂ v₂ h₁ v₁ hh₂M hh₁M (Ne.symm hh₁₂) hv₂L hv₁L he₂G
        (hMed_eq.trans (pair_comm _ _)),
      v₁, v₂, hv₁L, hv₂L, huv₁, huv₂, he₁G, he₂G, he₁₂, hlow_oth⟩

private lemma exists_h'z'z_edge_of_codegree_uz_one (hsat : G.IsSaturated (looseCycle 3 3))
    {h h' u z z' : V} (hhM : h ∈ nonLowVertices G l) (hh'M : h' ∈ nonLowVertices G l)
    (huL : u ∈ lowVertices G l) (hu8 : G.degree u ≤ 8)
    (huR4 : u ∉ bfR4' G l) (hu_not_gR5 : u ∉ garbageR5 G l)
    (hzL : z ∈ lowVertices G l) (huz : u ≠ z) (huz' : u ≠ z')
    (he_hz : ({h, u, z} : Finset V) ∈ G.edges) (he_h'z' : ({h', u, z'} : Finset V) ∈ G.edges)
    (hcod_hu1 : G.codegree {h, u} = 1)
    (hdz2 : G.degree z = 2) (hnfz : ¬ IsKFlat G l 1 z) (hcod_uz1 : G.codegree {u, z} = 1)
    (hlow_oth : ∀ g ∈ G.incEdges u, g ≠ {h, u, z} → g ≠ {h', u, z'} → g ⊆ lowVertices G l) :
    z ≠ z' ∧ ({h', z', z} : Finset V) ∈ G.edges ∧ 2 ≤ G.codegree {h', z'} := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hhz : h ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hhM)
  have hh'u : h' ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh'M)
  have hzR4 := notMem_bfR4_of_adj huL huR4 (by omega)
    (mem_openNhbd_singleton_iff.mpr ⟨huz.symm, {h, u, z}, he_hz, by simp, by simp⟩)
  have hcod_hz1 : G.codegree {h, z} = 1 := by
    have := codegree_pos_of_edge h z he_hz (by simp) (by simp)
    have := codegree_lt_degree_of_notMem_bfR4 hhM (by omega) hzR4; omega
  have hbad_hu := isBadPair_of_edge_codegree_le_one hsat hhu he_hz (by omega) (by omega)
  have hbad_hz := isBadPair_of_edge_codegree_le_one hsat hhz (edge_132 he_hz) (by omega)
    (by rw [codegree_comm]; omega)
  have ⟨a, b, _, ha_out, hb_out, he_uab, he_zab⟩ :
      ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, z} : Finset V) ∧ b ∉ ({h, u, z} : Finset V) ∧
        ({u, a, b} : Finset V) ∈ G.edges ∧ ({z, a, b} : Finset V) ∈ G.edges := by
    by_contra hno
    exact hu_not_gR5 (mem_garbageR5_iff.mpr
      ⟨hu8, huR4, h, hhM, z, huz, he_hz, hdz2, hcod_uz1, hbad_hu, hbad_hz, hno⟩)
  have hua : u ≠ a := fun hEq ↦ ha_out (by simp [hEq])
  have hub : u ≠ b := fun hEq ↦ hb_out (by simp [hEq])
  have hza : z ≠ a := fun hEq ↦ ha_out (by simp [hEq])
  have hzb : z ≠ b := fun hEq ↦ hb_out (by simp [hEq])
  have hz_not_uab : z ∉ ({u, a, b} : Finset V) := by simp [huz.symm, hza, hzb]
  have hu_not_zab : u ∉ ({z, a, b} : Finset V) := by simp [huz, hua, hub]
  have huab_ne_hz : ({u, a, b} : Finset V) ≠ {h, u, z} := fun hEq ↦ hz_not_uab (hEq ▸ by simp)
  have huab_eq : ({u, a, b} : Finset V) = {h', u, z'} := by
    by_contra hne
    have huabL := hlow_oth {u, a, b} (mem_incEdges_iff.mpr ⟨he_uab, by simp⟩) huab_ne_hz hne
    have hzabL : ({z, a, b} : Finset V) ⊆ lowVertices G l := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
      exacts [hzL, huabL (by simp), huabL (by simp)]
    exact hnfz (isKFlat_one_of_deg_two_ml_low hhM huL hzL he_hz he_zab (by simp) hzabL
      (fun hEq ↦ hu_not_zab (hEq ▸ by simp)) hdz2)
  have hzz' : z ≠ z' := fun hEq ↦ hz_not_uab (huab_eq ▸ by simp [hEq])
  have hab_eq : ({a, b} : Finset V) = {h', z'} := by
    have h1 : ({u, a, b} : Finset V).erase u = {a, b} := erase_insert (by simp [hua, hub])
    have h2 : ({h', u, z'} : Finset V).erase u = {h', z'} := by
      rw [triple_213 h' u z']; exact erase_insert (by simp [hh'u.symm, huz'])
    rw [← h1, huab_eq, h2]
  have he_zh'z' : ({z, h', z'} : Finset V) ∈ G.edges := by
    simpa [hab_eq] using he_zab
  have he_h'z'z : ({h', z', z} : Finset V) ∈ G.edges := edge_231 he_zh'z'
  have hne_edges : ({h', u, z'} : Finset V) ≠ {h', z', z} := fun hEq ↦ by
    have : u ∈ ({h', z', z} : Finset V) := hEq ▸ by simp
    simp [hh'u.symm, huz', huz] at this
  exact ⟨hzz', he_h'z'z,
    two_le_codegree_of_two_edges he_h'z' he_h'z'z hne_edges (by simp) (by simp) (by simp) (by simp)⟩

private lemma false_of_deg_four_double_uz_and_low_oneFlat (hsat : G.IsSaturated (looseCycle 3 3))
    {h h' u z t w : V} {e_oth : Finset V}
    (hhM : h ∈ nonLowVertices G l) (hh'M : h' ∈ nonLowVertices G l) (hh'h : h' ≠ h)
    (huL : u ∈ lowVertices G l) (hzL : z ∈ lowVertices G l) (huz : u ≠ z) (hdz2 : G.degree z = 2)
    (he_hz : ({h, u, z} : Finset V) ∈ G.edges) (he_h'z : ({h', u, z} : Finset V) ∈ G.edges)
    (htL : t ∈ lowVertices G l) (hwL : w ∈ lowVertices G l)
    (hut : u ≠ t) (huw : u ≠ w) (htw : t ≠ w) (hdt2 : G.degree t = 2)
    (he_utw : ({u, t, w} : Finset V) ∈ G.edges)
    (hu_oth : u ∈ e_oth) (hz_not_oth : z ∉ e_oth) (ht_not_oth : t ∉ e_oth)
    (hu_edges : ∀ g ∈ G.edges, u ∈ g →
      g = {h, u, z} ∨ g = {h', u, z} ∨ g = e_oth ∨ g = {u, t, w}) :
    False := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hz_edges : ∀ g ∈ G.edges, z ∈ g → g = {h, u, z} ∨ g = {h', u, z} :=
    fun g hg hzg ↦ edges_of_deg_two hdz2 (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hzL).symm
      he_hz (by simp) he_h'z (by simp) hg hzg
  have hz_not_utw : z ∉ ({u, t, w} : Finset V) := fun hm ↦ by
    rcases hz_edges _ he_utw hm with hEq | hEq
    · have hh_in : h ∈ ({u, t, w} : Finset V) := hEq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hh_in
      rcases hh_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hhM
    · have hh'_in : h' ∈ ({u, t, w} : Finset V) := hEq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hh'_in
      rcases hh'_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hh'M
  have hzt : z ≠ t := fun hEq ↦ hz_not_utw (by simp [hEq])
  have hzw : z ≠ w := fun hEq ↦ hz_not_utw (by simp [hEq])
  have hutz_not : ({u, t, z} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases hz_edges _ hm (by simp) with hEq | hEq
    · have hh_in : h ∈ ({u, t, z} : Finset V) := hEq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hh_in
      rcases hh_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hhM
    · have hh'_in : h' ∈ ({u, t, z} : Finset V) := hEq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hh'_in
      rcases hh'_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hh'M
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hut huz hzt.symm hutz_not
      (fun g hg hzg ↦ by
        rcases hz_edges g hg hzg with rfl | rfl <;>
          exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huz) with
    ⟨f₁, f₂, c, hl_ut, hz₁, _⟩
  have hf₁_eq : f₁ = e_oth := by
    rcases hu_edges f₁ hl_ut.mem_edges_left hl_ut.mem_left with rfl | rfl | rfl | rfl
    exacts [absurd (by simp) hz₁, absurd (by simp) hz₁, rfl, absurd (by simp) hl_ut.notMem_left]
  have hw_un := hl_ut.mem_union_of_not_embeds hsat.not_embeds he_utw
  by_cases hw_oth : w ∈ e_oth
  · have hzuw_in := mem_edges_of_two_inter_incident hsat huz.symm hzw huw
      (fun g hg hzg ↦ by
        rcases hz_edges g hg hzg with rfl | rfl <;>
          exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huz.symm)
      (fun g hg hug ↦ by
        rcases hu_edges g hg hug with rfl | rfl | rfl | rfl
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huz.symm
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huz.symm
        · exact two_inter_of_two_mem hu_oth (by simp) hw_oth (by simp) huw
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huw)
    rcases hz_edges _ hzuw_in (by simp) with hEq | hEq
    · have hh_in : h ∈ ({z, u, w} : Finset V) := hEq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hh_in
      rcases hh_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hhM
    · have hh'_in : h' ∈ ({z, u, w} : Finset V) := hEq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hh'_in
      rcases hh'_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hh'M
  · have hwf₂ : w ∈ f₂ := (mem_union.mp hw_un).resolve_left (hf₁_eq ▸ hw_oth)
    have hf₂_ne : ({u, t, w} : Finset V) ≠ f₂ := fun hEq ↦ hl_ut.notMem_right (hEq ▸ by simp)
    have ht_edges : ∀ g ∈ G.edges, t ∈ g → g = {u, t, w} ∨ g = f₂ :=
      fun g hg htg ↦ edges_of_deg_two hdt2 hf₂_ne he_utw (by simp) hl_ut.mem_edges_right
        hl_ut.mem_right hg htg
    have hzwt_not : ({z, w, t} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hz_edges _ hm (by simp) with hEq | hEq <;>
        { have : u ∈ ({z, w, t} : Finset V) := hEq.symm ▸ by simp
          simp [huz, huw, hut] at this }
    rcases exists_isLink_avoiding_of_two_inter_incident hsat hzw hzt htw.symm hzwt_not
        (fun g hg htg ↦ by
          rcases ht_edges g hg htg with rfl | rfl
          · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) htw
          · exact two_inter_of_two_mem hl_ut.mem_right (by simp) hwf₂ (by simp) htw) with
      ⟨m₁, m₂, d, hl_zw, _, ht_not_m₂⟩
    have ⟨h₁, hh₁M, hm₁_eq⟩ : ∃ h₁ ∈ nonLowVertices G l, m₁ = {h₁, u, z} := by
      rcases hz_edges m₁ hl_zw.mem_edges_left hl_zw.mem_left with rfl | rfl
      exacts [⟨h, hhM, rfl⟩, ⟨h', hh'M, rfl⟩]
    have hd₁ : d ∈ ({h₁, u, z} : Finset V) :=
      hm₁_eq ▸ (mem_inter.mp (hl_zw.inter_eq ▸ mem_singleton_self d)).1
    have hd₂ : d ∈ m₂ := (mem_inter.mp (hl_zw.inter_eq ▸ mem_singleton_self d)).2
    have hdh₁ : d = h₁ := by
      simp only [mem_insert, mem_singleton] at hd₁; rcases hd₁ with rfl | rfl | rfl
      · rfl
      · exfalso
        rcases hu_edges m₂ hl_zw.mem_edges_right hd₂ with rfl | rfl | rfl | rfl
        exacts [hl_zw.notMem_right (by simp), hl_zw.notMem_right (by simp),
          hw_oth hl_zw.mem_right, ht_not_m₂ (by simp)]
      · exact absurd hd₂ hl_zw.notMem_right
    subst d
    have hh₁u : h₁ ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh₁M)
    have hh₁z : h₁ ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hh₁M)
    have hh₁w : h₁ ≠ w := fun hEq ↦ disjoint_left.mp hdisj hwL (hEq ▸ hh₁M)
    have hh₁t : h₁ ≠ t := fun hEq ↦ disjoint_left.mp hdisj htL (hEq ▸ hh₁M)
    have hu_not_m₂ : u ∉ m₂ := fun hum₂ ↦ hh₁u.symm <| mem_singleton.mp <|
      hl_zw.inter_eq ▸ mem_inter.mpr ⟨hm₁_eq ▸ by simp, hum₂⟩
    rcases exists_third_of_mem_edges hl_zw.mem_edges_right hl_zw.mem_right hd₂ hh₁w.symm with
      ⟨x, hxw, hxh₁, hm₂_eq⟩
    have hxu : x ≠ u := fun hEq ↦ hu_not_m₂ (hm₂_eq ▸ by simp [hEq])
    have hxz : x ≠ z := fun hEq ↦ hl_zw.notMem_right (hm₂_eq ▸ by simp [hEq])
    have hxt : x ≠ t := fun hEq ↦ ht_not_m₂ (hm₂_eq ▸ by simp [hEq])
    refine hsat.not_embeds (embed_six (x := w) (y := h₁) (z := u) (a := x) (b := z) (c := t) ?_
      (hm₂_eq ▸ hl_zw.mem_edges_right) (hm₁_eq ▸ hl_zw.mem_edges_left) (edge_132 he_utw))
    simp [List.pairwise_cons, hh₁w.symm, huw.symm, hxw.symm, hzw.symm, htw.symm, hh₁u, hxh₁.symm,
      hh₁z, hh₁t, hxu.symm, huz, hut, hxz, hxt, hzt]

end FiniteHypergraph

end LocalHelpers

/-! ### 2. Lemma 6.12: `2^+`-Flat `4`-Vertices Outside `𝐑₉'` Are Helpful -/

section DegreeFourHelpful

variable {V : Type*}

private lemma mWeight_three_split [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V}
    (huns : IsUnsupported G l u) (hmw : mWeight G l u = 3)
    (hnrich : ∀ h, ¬ IsRichPair G l h u) :
    ∃ h' h₂ h₃ z z₂ z₃ : V,
      h' ∈ nonLowVertices G l ∧ h₂ ∈ nonLowVertices G l ∧ h₃ ∈ nonLowVertices G l ∧
      h' ≠ h₂ ∧ h' ≠ h₃ ∧
      z ∈ lowVertices G l ∧ z₂ ∈ lowVertices G l ∧ z₃ ∈ lowVertices G l ∧
      u ≠ z ∧ u ≠ z₂ ∧ u ≠ z₃ ∧
      ({h', u, z} : Finset V) ∈ G.edges ∧ ({h₂, u, z₂} : Finset V) ∈ G.edges ∧
      ({h₃, u, z₃} : Finset V) ∈ G.edges ∧
      ({h', u, z} : Finset V) ≠ {h₂, u, z₂} ∧ ({h', u, z} : Finset V) ≠ {h₃, u, z₃} ∧
      ({h₂, u, z₂} : Finset V) ≠ {h₃, u, z₃} ∧
      G.codegree {h', u} = 1 ∧ (h₂ = h₃ → G.codegree {h₂, u} = 2) ∧
      (∀ g ∈ G.incEdges u, g ≠ {h', u, z} → g ≠ {h₂, u, z₂} → g ≠ {h₃, u, z₃} →
        g ⊆ lowVertices G l) := by
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  let M_ed := (G.incEdges u).filter fun e ↦ (e ∩ nonLowVertices G l).Nonempty
  have hcard3 : #M_ed = 3 := by rw [← mWeight_eq_card_nonLow_incEdges huns, hmw]
  rcases card_eq_three.mp hcard3 with ⟨e₁, e₂, e₃, he₁₂, he₁₃, he₂₃, hMed_eq⟩
  have he₁_m : e₁ ∈ M_ed := hMed_eq ▸ by simp
  have he₂_m : e₂ ∈ M_ed := hMed_eq ▸ by simp
  have he₃_m : e₃ ∈ M_ed := hMed_eq ▸ by simp
  rcases unpack_nonLow_incEdge huns (mem_filter.mp he₁_m).1 (mem_filter.mp he₁_m).2 with
    ⟨m₁, hm₁M, v₁, hv₁L, huv₁, rfl⟩
  rcases unpack_nonLow_incEdge huns (mem_filter.mp he₂_m).1 (mem_filter.mp he₂_m).2 with
    ⟨m₂, hm₂M, v₂, hv₂L, huv₂, rfl⟩
  rcases unpack_nonLow_incEdge huns (mem_filter.mp he₃_m).1 (mem_filter.mp he₃_m).2 with
    ⟨m₃, hm₃M, v₃, hv₃L, huv₃, rfl⟩
  have he₁G : ({m₁, u, v₁} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp (mem_filter.mp he₁_m).1).1
  have he₂G : ({m₂, u, v₂} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp (mem_filter.mp he₂_m).1).1
  have he₃G : ({m₃, u, v₃} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp (mem_filter.mp he₃_m).1).1
  have hpack : ∀ a b c x y w : V,
      a ∈ nonLowVertices G l → b ∈ nonLowVertices G l → c ∈ nonLowVertices G l →
      a ≠ b → a ≠ c → x ∈ lowVertices G l → y ∈ lowVertices G l → w ∈ lowVertices G l →
      u ≠ x → u ≠ y → u ≠ w →
      ({a, u, x} : Finset V) ∈ G.edges → ({b, u, y} : Finset V) ∈ G.edges →
      ({c, u, w} : Finset V) ∈ G.edges →
      ({a, u, x} : Finset V) ≠ {b, u, y} → ({a, u, x} : Finset V) ≠ {c, u, w} →
      ({b, u, y} : Finset V) ≠ {c, u, w} →
      M_ed = {{a, u, x}, {b, u, y}, {c, u, w}} →
      G.codegree {a, u} = 1 ∧ (b = c → G.codegree {b, u} = 2) ∧
      (∀ g ∈ G.incEdges u, g ≠ {a, u, x} → g ≠ {b, u, y} → g ≠ {c, u, w} →
        g ⊆ lowVertices G l) := by
    intro a b c x y w haM hbM _ hab hac hxL hyL hwL _ _ _ he_a he_b he_c _ _ hne_bc hMed'
    have hau : a ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ haM)
    have hay : a ≠ y := fun hEq ↦ disjoint_left.mp hdisj hyL (hEq ▸ haM)
    have haw : a ≠ w := fun hEq ↦ disjoint_left.mp hdisj hwL (hEq ▸ haM)
    have hbu : b ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hbM)
    have hbx : b ≠ x := fun hEq ↦ disjoint_left.mp hdisj hxL (hEq ▸ hbM)
    have hfilt_a : G.edges.filter ({a, u} ⊆ ·) = {{a, u, x}} := by
      ext g; simp only [mem_filter, mem_singleton, insert_subset_iff, singleton_subset_iff]
      refine ⟨fun ⟨hgG, hag, hug⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨he_a, by simp, by simp⟩⟩
      have hgm : g ∈ M_ed := mem_filter.mpr
        ⟨mem_incEdges_iff.mpr ⟨hgG, hug⟩, ⟨a, mem_inter.mpr ⟨hag, haM⟩⟩⟩
      rw [hMed'] at hgm; simp only [mem_insert, mem_singleton] at hgm
      rcases hgm with rfl | rfl | rfl
      exacts [rfl, by exfalso; simp [hab, hau, hay] at hag,
        by exfalso; simp [hac, hau, haw] at hag]
    refine ⟨by rw [codegree_def, hfilt_a, card_singleton], fun hbc ↦ ?_,
      fun g hg h1 h2 h3 z₀ hz₀ ↦ ?_⟩
    · subst c
      have hfilt_b : G.edges.filter ({b, u} ⊆ ·) = {{b, u, y}, {b, u, w}} := by
        ext g; simp only [mem_filter, mem_insert, mem_singleton, insert_subset_iff,
          singleton_subset_iff]
        refine ⟨fun ⟨hgG, hbg, hug⟩ ↦ ?_, fun hEq ↦ ?_⟩
        · have hgm : g ∈ M_ed := mem_filter.mpr
            ⟨mem_incEdges_iff.mpr ⟨hgG, hug⟩, ⟨b, mem_inter.mpr ⟨hbg, hbM⟩⟩⟩
          rw [hMed'] at hgm; simp only [mem_insert, mem_singleton] at hgm
          rcases hgm with rfl | rfl | rfl
          exacts [by exfalso; simp [hab.symm, hbu, hbx] at hbg, Or.inl rfl, Or.inr rfl]
        · rcases hEq with rfl | rfl
          exacts [⟨he_b, by simp, by simp⟩, ⟨he_c, by simp, by simp⟩]
      rw [codegree_def, hfilt_b, card_pair hne_bc]
    · by_contra hzNotL
      have hzM : z₀ ∈ nonLowVertices G l := by
        rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ z₀, hzNotL⟩
      have hgm : g ∈ M_ed := mem_filter.mpr ⟨hg, ⟨z₀, mem_inter.mpr ⟨hz₀, hzM⟩⟩⟩
      rw [hMed'] at hgm; simp [h1, h2, h3] at hgm
  by_cases hm₁₂ : m₁ = m₂
  · have hm₃₁ : m₃ ≠ m₁ := fun hEq ↦ hnrich m₁ (isRichPair_iff.mpr ⟨hm₁M, huL,
      three_le_codegree_of_three_edges m₁ u he₁G (hm₁₂ ▸ he₂G) (hEq ▸ he₃G)
        (by rwa [← hm₁₂] at he₁₂) (by rwa [hEq] at he₁₃) (by rw [← hm₁₂] at he₂₃; rwa [hEq] at he₂₃)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩)
    have hperm : M_ed = {{m₃, u, v₃}, {m₁, u, v₁}, {m₂, u, v₂}} := by
      rw [hMed_eq]; ext g; simp; tauto
    rcases hpack m₃ m₁ m₂ v₃ v₁ v₂ hm₃M hm₁M hm₂M hm₃₁ (hm₁₂ ▸ hm₃₁) hv₃L hv₁L hv₂L
      huv₃ huv₁ huv₂ he₃G he₁G he₂G he₁₃.symm he₂₃.symm he₁₂ hperm with ⟨hc1, hc2, hlow⟩
    exact ⟨m₃, m₁, m₂, v₃, v₁, v₂, hm₃M, hm₁M, hm₂M, hm₃₁, hm₁₂ ▸ hm₃₁, hv₃L, hv₁L, hv₂L,
      huv₃, huv₁, huv₂, he₃G, he₁G, he₂G, he₁₃.symm, he₂₃.symm, he₁₂, hc1, hc2, hlow⟩
  · by_cases hm₁₃ : m₁ = m₃
    · have hperm : M_ed = {{m₂, u, v₂}, {m₁, u, v₁}, {m₃, u, v₃}} := by
        rw [hMed_eq]; ext g; simp; tauto
      rcases hpack m₂ m₁ m₃ v₂ v₁ v₃ hm₂M hm₁M hm₃M (Ne.symm hm₁₂) (hm₁₃ ▸ Ne.symm hm₁₂)
        hv₂L hv₁L hv₃L huv₂ huv₁ huv₃ he₂G he₁G he₃G he₁₂.symm he₂₃ he₁₃ hperm with
        ⟨hc1, hc2, hlow⟩
      exact ⟨m₂, m₁, m₃, v₂, v₁, v₃, hm₂M, hm₁M, hm₃M, Ne.symm hm₁₂, hm₁₃ ▸ Ne.symm hm₁₂,
        hv₂L, hv₁L, hv₃L, huv₂, huv₁, huv₃, he₂G, he₁G, he₃G, he₁₂.symm, he₂₃, he₁₃, hc1, hc2,
        hlow⟩
    · rcases hpack m₁ m₂ m₃ v₁ v₂ v₃ hm₁M hm₂M hm₃M hm₁₂ hm₁₃ hv₁L hv₂L hv₃L huv₁ huv₂ huv₃
        he₁G he₂G he₃G he₁₂ he₁₃ he₂₃ hMed_eq with ⟨hc1, hc2, hlow⟩
      exact ⟨m₁, m₂, m₃, v₁, v₂, v₃, hm₁M, hm₂M, hm₃M, hm₁₂, hm₁₃, hv₁L, hv₂L, hv₃L,
        huv₁, huv₂, huv₃, he₁G, he₂G, he₃G, he₁₂, he₁₃, he₂₃, hc1, hc2, hlow⟩

private lemma false_of_deg_four_three_flat [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {u : V} (huns : IsUnsupported G l u) (huR9 : u ∉ bfR9' G l)
    (hdu : G.degree u = 4) (hmw3 : mWeight G l u = 3)
    (hnrich : ∀ h, ¬ IsRichPair G l h u)
    (hfl1 : oneFlatTwoCount G l u = 1) (hrr0 : 2 * richCount G l u + reasCount G l u = 0) :
    False := by
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hu_not_gR5 : u ∉ garbageR5 G l := fun hm ↦ huR9 <|
    bfR8'_subset_bfR9' G l <| bfR7'_subset_bfR8' G l <| bfR6'_subset_bfR7' G l <|
      bfR5'_subset_bfR6' G l (bfR5_subset_bfR5' G l (garbageR5_subset_bfR5 G l hm))
  have hnu : ¬ IsNeedyVertex G l u := fun hn' ↦ by
    rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  rcases mWeight_three_split huns hmw3 hnrich with
    ⟨h', h₂, h₃, z, z₂, z₃, hh'M, hh₂M, hh₃M, hh'₂, hh'₃, hzL, hz₂L, hz₃L, huz, huz₂, huz₃,
      he₁, he₂, he₃, he₁₂, he₁₃, he₂₃, hcod_h'u1, hcod_h₂₃, hlow_oth⟩
  have hnz : IsNeedyVertex G l z := by
    by_contra hnz'
    have := one_le_two_rich_add_reas_of_or (mem_incEdges_iff.mpr ⟨he₁, by simp⟩)
      (reasonable_or_richWithRecipient_of_mll hh'M huL hzL huz he₁ hnu hnz' (by omega) huns
        (hnrich h'))
    omega
  have hdz8 : G.degree z ≤ 8 := by rcases (isNeedyVertex_iff.mp hnz).2 with _ | ⟨_, _⟩ <;> omega
  have hnfz := not_isKFlat_one_of_codegree_one_notMem_bfR4' hh'M huL huR4 huz he₁ hcod_h'u1 hdz8
  have hdz2 : G.degree z = 2 := (isNeedyVertex_iff.mp hnz).2.resolve_right fun ⟨_, hf⟩ ↦ hnfz hf
  have hcod_uz1 : G.codegree {u, z} = 1 := by
    have hpos := codegree_pos_of_edge u z he₁ (by simp) (by simp)
    by_contra hne1
    rcases exists_other_edge_on_pair (G := G) (a := u) (b := z) {h', u, z} (by omega) with
      ⟨f, hfG, hf_ne₁, huf, hzf⟩
    have hbranch : ∀ m_a m_b v_a v_b : V,
        m_a ∈ nonLowVertices G l → m_b ∈ nonLowVertices G l →
        h' ≠ m_a → v_a ∈ lowVertices G l → v_b ∈ lowVertices G l →
        ({m_a, u, v_a} : Finset V) ∈ G.edges → ({m_b, u, v_b} : Finset V) ∈ G.edges →
        ({h', u, z} : Finset V) ≠ {m_a, u, v_a} → ({h', u, z} : Finset V) ≠ {m_b, u, v_b} →
        ({m_a, u, v_a} : Finset V) ≠ {m_b, u, v_b} →
        (m_a = m_b → G.codegree {m_a, u} = 2) →
        (∀ g ∈ G.incEdges u, g ≠ {h', u, z} → g ≠ {m_a, u, v_a} → g ≠ {m_b, u, v_b} →
          g ⊆ lowVertices G l) →
        f = {m_a, u, v_a} → False := by
      intro m_a m_b v_a v_b hm_aM hm_bM hh'a hv_aL hv_bL he_a he_b hne_1a hne_1b hne_ab hcod_eq2
        hlow' hf_eq
      have hzv_a : z = v_a := by
        have hz_in : z ∈ ({m_a, u, v_a} : Finset V) := hf_eq ▸ hzf
        have hm_az : m_a ≠ z := fun h1 ↦ disjoint_left.mp hdisj hzL (h1 ▸ hm_aM)
        simpa [hm_az.symm, huz.symm] using hz_in
      subst v_a
      by_cases hm_ab : m_a = m_b
      · exact huR9 (subset_bfR9'_of_ml2_codegree_two hsat hm_aM huL hzL huz he_a hdz2 (by omega)
          (hcod_eq2 hm_ab) (by simp))
      · let S3 : Finset (Finset V) := {{h', u, z}, {m_a, u, z}, {m_b, u, v_b}}
        have hS3_sub : S3 ⊆ G.incEdges u := fun g hg ↦ by
          simp only [S3, mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl
          exacts [mem_incEdges_iff.mpr ⟨he₁, by simp⟩, mem_incEdges_iff.mpr ⟨he_a, by simp⟩,
            mem_incEdges_iff.mpr ⟨he_b, by simp⟩]
        have hS3_card : #S3 = 3 := by
          dsimp only [S3]; rw [card_insert_of_notMem (by simp [hne_1a, hne_1b]), card_pair hne_ab]
        have hdiff1 : #(G.incEdges u \ S3) = 1 := by
          rw [card_sdiff_of_subset hS3_sub, ← degree_def, hdu, hS3_card]
        rcases card_eq_one.mp hdiff1 with ⟨e₄, he₄_eq⟩
        have he₄_sd : e₄ ∈ G.incEdges u \ S3 := he₄_eq ▸ mem_singleton_self e₄
        rcases mem_sdiff.mp he₄_sd with ⟨he₄_inc, he₄_notS3⟩
        rcases mem_incEdges_iff.mp he₄_inc with ⟨he₄G, hue₄⟩
        have he₄L : e₄ ⊆ lowVertices G l := hlow' e₄ he₄_inc
          (fun h1 ↦ he₄_notS3 (by simp [S3, h1])) (fun h1 ↦ he₄_notS3 (by simp [S3, h1]))
          (fun h1 ↦ he₄_notS3 (by simp [S3, h1]))
        have hS3_no : ∀ g ∈ S3, ¬ ∃ t ∈ g, t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t :=
          fun g hg ↦ by
            simp only [S3, mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl
            exacts [no_oneFlat_two_of_nonLow_incEdge hsat huns huR4 hnrich
                (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) ⟨h', mem_inter.mpr ⟨by simp, hh'M⟩⟩,
              no_oneFlat_two_of_nonLow_incEdge hsat huns huR4 hnrich
                (mem_incEdges_iff.mpr ⟨he_a, by simp⟩) ⟨m_a, mem_inter.mpr ⟨by simp, hm_aM⟩⟩,
              no_oneFlat_two_of_nonLow_incEdge hsat huns huR4 hnrich
                (mem_incEdges_iff.mpr ⟨he_b, by simp⟩) ⟨m_b, mem_inter.mpr ⟨by simp, hm_bM⟩⟩]
        rcases has_oneFlat_two_of_notMem_of_le_oneFlatTwoCount hS3_sub hS3_no
            (by rw [hdu, hS3_card, hfl1]) he₄_inc he₄_notS3 with ⟨t, hte₄, htu, hdt2, hft1⟩
        rcases exists_third_of_mem_edges he₄G hue₄ hte₄ htu.symm with ⟨w, hwu, hwt, he₄_tr⟩
        have hz_not_b : z ∉ ({m_b, u, v_b} : Finset V) := fun hzb ↦ by
          rcases edges_of_deg_two hdz2 hne_1a he₁ (by simp) he_a (by simp) he_b hzb with
            hEq | hEq
          exacts [hne_1b hEq.symm, hne_ab hEq.symm]
        have ht_not_b : t ∉ ({m_b, u, v_b} : Finset V) := fun htb ↦ by
          have hcod_ut_le1 := not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4' hsat hdu
            huns hdt2 hft1 htu.symm huR4
          have hne_b4 : ({m_b, u, v_b} : Finset V) ≠ e₄ := fun hEq ↦ he₄_notS3 (by simp [S3, ← hEq])
          have := two_le_codegree_of_two_edges he_b he₄G hne_b4 (by simp) htb hue₄ hte₄
          omega
        exact false_of_deg_four_double_uz_and_low_oneFlat hsat hh'M hm_aM hh'a.symm huL hzL huz
          hdz2 he₁ he_a (he₄L hte₄) (he₄L (he₄_tr ▸ by simp)) htu.symm hwu.symm hwt.symm hdt2
          (he₄_tr ▸ he₄G) (by simp : u ∈ ({m_b, u, v_b} : Finset V)) hz_not_b ht_not_b
          fun g hgG hug ↦ by
            by_cases hgS : g ∈ S3
            · simp only [S3, mem_insert, mem_singleton] at hgS; rcases hgS with rfl | rfl | rfl
              exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
            · have hgm : g ∈ G.incEdges u \ S3 :=
                mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hgG, hug⟩, hgS⟩
              exact Or.inr (Or.inr (Or.inr ((mem_singleton.mp (he₄_eq ▸ hgm)).trans he₄_tr)))
    by_cases hf₂ : f = {h₂, u, z₂}
    · exact hbranch h₂ h₃ z₂ z₃ hh₂M hh₃M hh'₂ hz₂L hz₃L he₂ he₃ he₁₂ he₁₃ he₂₃ hcod_h₂₃ hlow_oth
        hf₂
    · by_cases hf₃ : f = {h₃, u, z₃}
      · exact hbranch h₃ h₂ z₃ z₂ hh₃M hh₂M hh'₃ hz₃L hz₂L he₃ he₂ he₁₃ he₁₂ he₂₃.symm
          (fun hEq ↦ hEq ▸ hcod_h₂₃ hEq.symm)
          (fun g hg h1 h3 h2 ↦ hlow_oth g hg h1 h2 h3) hf₃
      · exact hnfz (isKFlat_one_of_deg_two_ml_low hh'M huL hzL he₁ hfG hzf
          (hlow_oth f (mem_incEdges_iff.mpr ⟨hfG, huf⟩) hf_ne₁ hf₂ hf₃) hf_ne₁.symm hdz2)
  have hh'u : h' ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hh'M)
  have hh'z : h' ≠ z := fun hEq ↦ disjoint_left.mp hdisj hzL (hEq ▸ hh'M)
  have hzR4 := notMem_bfR4_of_adj huL huR4 (by omega)
    (mem_openNhbd_singleton_iff.mpr ⟨huz.symm, {h', u, z}, he₁, by simp, by simp⟩)
  have hcod_h'z1 : G.codegree {h', z} = 1 := by
    have := codegree_pos_of_edge h' z he₁ (by simp) (by simp)
    have := codegree_lt_degree_of_notMem_bfR4 hh'M (by omega) hzR4; omega
  have hbad_h'u := isBadPair_of_edge_codegree_le_one hsat hh'u he₁ (by omega) (by omega)
  have hbad_h'z := isBadPair_of_edge_codegree_le_one hsat hh'z (edge_132 he₁) (by omega)
    (by rw [codegree_comm]; omega)
  have ⟨a₀, b₀, ha₀b₀, ha₀_out, hb₀_out, he_uab₀, he_zab₀⟩ :
      ∃ a b : V, a ≠ b ∧ a ∉ ({h', u, z} : Finset V) ∧ b ∉ ({h', u, z} : Finset V) ∧
        ({u, a, b} : Finset V) ∈ G.edges ∧ ({z, a, b} : Finset V) ∈ G.edges := by
    by_contra hno
    exact hu_not_gR5 (mem_garbageR5_iff.mpr
      ⟨by omega, huR4, h', hh'M, z, huz, he₁, hdz2, hcod_uz1, hbad_h'u, hbad_h'z, hno⟩)
  have hua₀ : u ≠ a₀ := fun hEq ↦ ha₀_out (by simp [hEq])
  have hub₀ : u ≠ b₀ := fun hEq ↦ hb₀_out (by simp [hEq])
  have hu_not_zab₀ : u ∉ ({z, a₀, b₀} : Finset V) := by simp [huz, hua₀, hub₀]
  have hM_ab : a₀ ∈ nonLowVertices G l ∨ b₀ ∈ nonLowVertices G l := by
    by_contra hnotM; push Not at hnotM
    have haL : a₀ ∈ lowVertices G l := by
      by_contra hnL; exact hnotM.1 (by rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ _, hnL⟩)
    have hbL : b₀ ∈ lowVertices G l := by
      by_contra hnL; exact hnotM.2 (by rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ _, hnL⟩)
    have hzabL : ({z, a₀, b₀} : Finset V) ⊆ lowVertices G l := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    exact hnfz (isKFlat_one_of_deg_two_ml_low hh'M huL hzL he₁ he_zab₀ (by simp) hzabL
      (fun hEq ↦ hu_not_zab₀ (hEq ▸ by simp)) hdz2)
  have ⟨a, b, haM, hab, _, hb_out, he_aub, he_zab⟩ :
      ∃ a b : V, a ∈ nonLowVertices G l ∧ a ≠ b ∧ a ∉ ({h', u, z} : Finset V) ∧
        b ∉ ({h', u, z} : Finset V) ∧ ({a, u, b} : Finset V) ∈ G.edges ∧
        ({z, a, b} : Finset V) ∈ G.edges :=
    hM_ab.elim (fun haM ↦ ⟨a₀, b₀, haM, ha₀b₀, ha₀_out, hb₀_out, edge_213 he_uab₀, he_zab₀⟩)
      fun hbM ↦ ⟨b₀, a₀, hbM, ha₀b₀.symm, hb₀_out, ha₀_out,
        edge_213 (edge_132 he_uab₀), edge_132 he_zab₀⟩
  have hbL : b ∈ lowVertices G l := partner_mem_low_of_isUnsupported haM huns hab he_aub
  have hub : u ≠ b := fun hEq ↦ hb_out (by simp [hEq])
  have hua : u ≠ a := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ haM)
  have hu_not_zab : u ∉ ({z, a, b} : Finset V) := by simp [huz, hua, hub]
  have hcod_ab2 : 2 ≤ G.codegree {a, b} := two_le_codegree_of_two_edges he_aub he_zab
    (fun hEq ↦ hu_not_zab (hEq ▸ by simp)) (by simp) (by simp) (by simp) (by simp)
  have hnb : ¬ IsNeedyVertex G l b := by
    intro hnb'; rcases (isNeedyVertex_iff.mp hnb').2 with hd2 | ⟨_, hf1⟩
    · have hbR4 := notMem_bfR4_of_adj huL huR4 (by omega)
        (mem_openNhbd_singleton_iff.mpr ⟨hub.symm, {a, u, b}, he_aub, by simp, by simp⟩)
      have := codegree_lt_degree_of_notMem_bfR4 haM (by omega) hbR4; omega
    · exact not_isKFlat_one_of_two_le_codegree haM hcod_ab2 hf1
  have := one_le_two_rich_add_reas_of_or (mem_incEdges_iff.mpr ⟨he_aub, by simp⟩)
    (reasonable_or_richWithRecipient_of_mll haM huL hbL hub he_aub hnu hnb (by omega) huns
      (hnrich a))
  omega

private lemma false_of_deg_four_case3 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u v₁ v₂ : V} (hhM : h ∈ nonLowVertices G l) (huns : IsUnsupported G l u)
    (huR9 : u ∉ bfR9' G l) (hdu : G.degree u = 4) (hnotH : ¬ IsHelpful G l u)
    (hnrich : ∀ m, ¬ IsRichPair G l m u)
    (hcod_hu2 : G.codegree {h, u} = 2) (hother_u : openNhbd G {u} \ {h} ⊆ lowVertices G l)
    (hv₁L : v₁ ∈ lowVertices G l) (hv₂L : v₂ ∈ lowVertices G l)
    (huv₁ : u ≠ v₁) (huv₂ : u ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (he₁ : ({h, u, v₁} : Finset V) ∈ G.edges) (he₂ : ({h, u, v₂} : Finset V) ∈ G.edges)
    (he₁₂ : ({h, u, v₁} : Finset V) ≠ {h, u, v₂})
    (hlow_oth : ∀ g ∈ G.incEdges u, g ≠ {h, u, v₁} → g ≠ {h, u, v₂} → g ⊆ lowVertices G l)
    (hfl2 : oneFlatTwoCount G l u ≤ 2) :
    False := by
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hnu : ¬ IsNeedyVertex G l u := fun hn' ↦ by
    rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
  have hhv₁ : h ≠ v₁ := fun hEq ↦ disjoint_left.mp hdisj hv₁L (hEq ▸ hhM)
  have hhv₂ : h ≠ v₂ := fun hEq ↦ disjoint_left.mp hdisj hv₂L (hEq ▸ hhM)
  have hdeg_ge3 : ∀ x : V, x ∈ lowVertices G l → u ≠ x → ({h, u, x} : Finset V) ∈ G.edges →
      3 ≤ G.degree x := by
    intro x hxL hux he_x
    by_contra hlt3
    by_cases hd2 : G.degree x = 2
    · exact huR9 (subset_bfR9'_of_ml2_codegree_two hsat hhM huL hxL hux he_x hd2 (by omega)
        hcod_hu2 (by simp))
    · exact notMem_bfR4_of_adj huL huR4 (by omega)
        (mem_openNhbd_singleton_iff.mpr ⟨hux.symm, {h, u, x}, he_x, by simp, by simp⟩)
        (mem_bfR4_of_degree_le_one hl hn (by omega))
  have hdv₁_ge3 := hdeg_ge3 v₁ hv₁L huv₁ he₁
  have hdv₂_ge3 := hdeg_ge3 v₂ hv₂L huv₂ he₂
  have hnot_both_nonneedy : ¬ (¬ IsNeedyVertex G l v₁ ∧ ¬ IsNeedyVertex G l v₂) := by
    rintro ⟨hnv₁, hnv₂⟩
    have hrr2 := two_le_two_rich_add_reas_of_both_or
      (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he₂, by simp⟩) he₁₂
      (reasonable_or_richWithRecipient_of_mll hhM huL hv₁L huv₁ he₁ hnu hnv₁ (by omega) huns
        (hnrich h))
      (reasonable_or_richWithRecipient_of_mll hhM huL hv₂L huv₂ he₂ hnu hnv₂ (by omega) huns
        (hnrich h))
    exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
  -- Case 3.1: `{h, v₁, v₂} ∈ G.edges`
  by_cases he_hv₁₂ : ({h, v₁, v₂} : Finset V) ∈ G.edges
  · have hu_not_hv : u ∉ ({h, v₁, v₂} : Finset V) := by simp [hhu.symm, huv₁, huv₂]
    have hnf₁ := not_isKFlat_one_of_two_le_codegree hhM
      (two_le_codegree_of_two_edges (u := h) (v := v₁) he₁ he_hv₁₂
        (fun hEq ↦ hu_not_hv (hEq ▸ by simp)) (by simp) (by simp) (by simp) (by simp))
    have hnf₂ := not_isKFlat_one_of_two_le_codegree hhM
      (two_le_codegree_of_two_edges (u := h) (v := v₂) he₂ he_hv₁₂
        (fun hEq ↦ hu_not_hv (hEq ▸ by simp)) (by simp) (by simp) (by simp) (by simp))
    exact hnot_both_nonneedy
      ⟨fun hn' ↦ (isNeedyVertex_iff.mp hn').2.elim (by omega) fun ⟨_, hf⟩ ↦ hnf₁ hf,
       fun hn' ↦ (isNeedyVertex_iff.mp hn').2.elim (by omega) fun ⟨_, hf⟩ ↦ hnf₂ hf⟩
  have hh_not_uv₁₂ : h ∉ ({u, v₁, v₂} : Finset V) := by simp [hhu, hhv₁, hhv₂]
  -- Case 3.2a: `{u, v₁, v₂} ∈ G.edges`
  by_cases he_uv₁₂ : ({u, v₁, v₂} : Finset V) ∈ G.edges
  · have hno_uv : ¬ ∃ t ∈ ({u, v₁, v₂} : Finset V), t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
      rintro ⟨t, hte, htu, hdt2, _⟩; simp only [mem_insert, mem_singleton] at hte
      rcases hte with rfl | rfl | rfl <;> omega
    have hfl1 := oneFlatTwoCount_le_degree_sub_three he₁₂
      (fun hEq : ({h, u, v₁} : Finset V) = {u, v₁, v₂} ↦ hh_not_uv₁₂ (hEq ▸ by simp))
      (fun hEq : ({h, u, v₂} : Finset V) = {u, v₁, v₂} ↦ hh_not_uv₁₂ (hEq ▸ by simp))
      (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he₂, by simp⟩)
      (mem_incEdges_iff.mpr ⟨he_uv₁₂, by simp⟩)
      (no_oneFlat_two_of_ml_edge hhM fun ⟨hd2, _⟩ ↦ by omega)
      (no_oneFlat_two_of_ml_edge hhM fun ⟨hd2, _⟩ ↦ by omega) hno_uv
    have hrr0 : 2 * richCount G l u + reasCount G l u = 0 := by
      by_contra hpos; exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
    have hnv₁ : IsNeedyVertex G l v₁ := by
      by_contra hnv₁'
      have := one_le_two_rich_add_reas_of_or (mem_incEdges_iff.mpr ⟨he₁, by simp⟩)
        (reasonable_or_richWithRecipient_of_mll hhM huL hv₁L huv₁ he₁ hnu hnv₁' (by omega) huns
          (hnrich h))
      omega
    have hnv₂ : IsNeedyVertex G l v₂ := by
      by_contra hnv₂'
      have := one_le_two_rich_add_reas_of_or (mem_incEdges_iff.mpr ⟨he₂, by simp⟩)
        (reasonable_or_richWithRecipient_of_mll hhM huL hv₂L huv₂ he₂ hnu hnv₂' (by omega) huns
          (hnrich h))
      omega
    rcases (isNeedyVertex_iff.mp hnv₁).2.resolve_left (by omega) with ⟨hdv₁3, hfv₁1⟩
    rcases (isNeedyVertex_iff.mp hnv₂).2.resolve_left (by omega) with ⟨hdv₂3, hfv₂1⟩
    have hcard_ge6 : 6 ≤ Fintype.card V := by
      have : 9 ^ 3 ≤ Fintype.card V := (Nat.pow_le_pow_left hl 3).trans hn; omega
    have hcod_uv₁_lt3 : G.codegree {u, v₁} < 3 := by
      have hle := codegree_pair_le_degree_right G u v₁
      by_contra hge3
      have := degree_ge_add_two_of_codegree_eq_degree hsat huv₁ (by omega) (by omega)
      omega
    have hne_1_uv : ({h, u, v₁} : Finset V) ≠ {u, v₁, v₂} :=
      fun hEq ↦ hh_not_uv₁₂ (hEq ▸ by simp)
    have hne_2_uv : ({h, u, v₂} : Finset V) ≠ {u, v₁, v₂} :=
      fun hEq ↦ hh_not_uv₁₂ (hEq ▸ by simp)
    have huv₁_edges : ∀ g ∈ G.edges, u ∈ g → v₁ ∈ g → g = {h, u, v₁} ∨ g = {u, v₁, v₂} := by
      intro g hgG hug hv₁g
      by_contra hneither; push Not at hneither
      have := three_le_codegree_of_three_edges u v₁ he₁ he_uv₁₂ hgG hne_1_uv hneither.1.symm
        hneither.2.symm (by simp) (by simp) (by simp) (by simp) hug hv₁g
      omega
    have hhu_edges : ∀ g ∈ G.edges, h ∈ g → u ∈ g → g = {h, u, v₁} ∨ g = {h, u, v₂} := by
      intro g hgG hhg hug
      by_contra hneither; push Not at hneither
      have := three_le_codegree_of_three_edges h u he₁ he₂ hgG he₁₂ hneither.1.symm hneither.2.symm
        (by simp) (by simp) (by simp) (by simp) hhg hug
      omega
    rcases hfv₂1.exists_unique_nonLow_of_one with ⟨h₀, _, _, huniq₂, hcod_hv₂1, _, _⟩
    have hh₀_eq₂ : h = h₀ := huniq₂ h hhM
      (mem_openNhbd_singleton_iff.mpr ⟨hhv₂, {h, u, v₂}, he₂, by simp, by simp⟩)
    subst hh₀_eq₂
    rcases hfv₁1.exists_unique_nonLow_of_one with ⟨h₁, _, _, huniq₁, _, hoth_v₁, _⟩
    have hh₁_eq : h = h₁ := huniq₁ h hhM
      (mem_openNhbd_singleton_iff.mpr ⟨hhv₁, {h, u, v₁}, he₁, by simp, by simp⟩)
    have hv₁R4 := notMem_bfR4_of_adj huL huR4 (by omega)
      (mem_openNhbd_singleton_iff.mpr ⟨huv₁.symm, {h, u, v₁}, he₁, by simp, by simp⟩)
    have hgood_hv₁ := isGoodPair_of_notMem_bfR4 hhM hhv₁ (by omega) (hh₁_eq.symm ▸ hoth_v₁) hv₁R4
    rcases isGoodPair_iff.mp hgood_hv₁ with ⟨f₁, f₂, c, hl_hv₁⟩
    have hu_un := hl_hv₁.mem_union_of_not_embeds hsat.not_embeds (edge_132 he₁)
    have hc₁ := (mem_inter.mp (hl_hv₁.inter_eq ▸ mem_singleton_self c)).1
    have hc₂ := (mem_inter.mp (hl_hv₁.inter_eq ▸ mem_singleton_self c)).2
    have hu_not_f₂ : u ∉ f₂ := fun huf₂ ↦ by
      have hf₂_eq : f₂ = {u, v₁, v₂} :=
        (huv₁_edges f₂ hl_hv₁.mem_edges_right huf₂ hl_hv₁.mem_right).resolve_left
          fun hEq ↦ hl_hv₁.notMem_right (hEq ▸ by simp)
      have hc_mem : c ∈ ({u, v₁, v₂} : Finset V) := hf₂_eq ▸ hc₂
      have hf₁_eq : f₁ = {h, u, v₂} := by
        simp only [mem_insert, mem_singleton] at hc_mem
        rcases hc_mem with hcu | hcv₁ | hcv₂
        · exact (hhu_edges f₁ hl_hv₁.mem_edges_left hl_hv₁.mem_left (hcu ▸ hc₁)).resolve_left
            fun hEq ↦ hl_hv₁.notMem_left (hEq ▸ by simp)
        · exact absurd (hcv₁ ▸ hc₁) hl_hv₁.notMem_left
        · exact eq_of_codegree_eq_one hcod_hv₂1 hl_hv₁.mem_edges_left he₂
            hl_hv₁.mem_left (hcv₂ ▸ hc₁) (by simp) (by simp)
      have huv₂_inter : u ∈ f₁ ∩ f₂ ∧ v₂ ∈ f₁ ∩ f₂ :=
        ⟨mem_inter.mpr ⟨hf₁_eq ▸ by simp, hf₂_eq ▸ by simp⟩,
         mem_inter.mpr ⟨hf₁_eq ▸ by simp, hf₂_eq ▸ by simp⟩⟩
      rw [hl_hv₁.inter_eq, mem_singleton, mem_singleton] at huv₂_inter
      exact huv₂ (huv₂_inter.1.trans huv₂_inter.2.symm)
    have huf₁ : u ∈ f₁ := (mem_union.mp hu_un).resolve_right hu_not_f₂
    have hf₁_eq : f₁ = {h, u, v₂} :=
      (hhu_edges f₁ hl_hv₁.mem_edges_left hl_hv₁.mem_left huf₁).resolve_left
        fun hEq ↦ hl_hv₁.notMem_left (hEq ▸ by simp)
    have hcv₂ : c = v₂ := by
      rw [hf₁_eq] at hc₁; simp only [mem_insert, mem_singleton] at hc₁
      rcases hc₁ with hch | hcu | hcv₂'
      exacts [absurd (hch ▸ hc₂) hl_hv₁.notMem_right, absurd (hcu ▸ hc₂) hu_not_f₂, hcv₂']
    have hv₂f₂ : v₂ ∈ f₂ := hcv₂ ▸ hc₂
    have hv₁_ed : ∀ g ∈ G.edges, v₁ ∈ g → g = {h, u, v₁} ∨ g = {u, v₁, v₂} ∨ g = f₂ :=
      fun g hg hvg ↦ edges_of_deg_three (e₃ := f₂) hdv₁3 hne_1_uv
        (fun hEq ↦ hl_hv₁.notMem_right (hEq ▸ by simp)) (fun hEq ↦ hu_not_f₂ (hEq ▸ by simp))
        he₁ (by simp) he_uv₁₂ (by simp) hl_hv₁.mem_edges_right hl_hv₁.mem_right hg hvg
    have hv₂_ed : ∀ g ∈ G.edges, v₂ ∈ g → g = {h, u, v₂} ∨ g = {u, v₁, v₂} ∨ g = f₂ :=
      fun g hg hvg ↦ edges_of_deg_three (e₃ := f₂) hdv₂3 hne_2_uv
        (fun hEq ↦ hl_hv₁.notMem_right (hEq ▸ by simp)) (fun hEq ↦ hu_not_f₂ (hEq ▸ by simp))
        he₂ (by simp) he_uv₁₂ (by simp) hl_hv₁.mem_edges_right hv₂f₂ hg hvg
    have hv₁₂h_in := mem_edges_of_two_inter_incident hsat hv₁₂ hhv₁.symm hhv₂.symm
      (fun g hg hvg ↦ by
        rcases hv₁_ed g hg hvg with rfl | rfl | rfl
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hhv₁
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hv₁₂
        · exact two_inter_of_two_mem hl_hv₁.mem_right (by simp) hv₂f₂ (by simp) hv₁₂)
      (fun g hg hvg ↦ by
        rcases hv₂_ed g hg hvg with rfl | rfl | rfl
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hhv₂
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hv₁₂
        · exact two_inter_of_two_mem hl_hv₁.mem_right (by simp) hv₂f₂ (by simp) hv₁₂)
    exact he_hv₁₂ (edge_312 hv₁₂h_in)
  -- Case 3.2b: `{h, v₁, v₂} ∉ G.edges` and `{u, v₁, v₂} ∉ G.edges`
  have hsplit_hu_link : ∀ p₁ p₂ : Finset V, ∀ q : V, IsLink G h u p₁ p₂ q →
      q ≠ h ∧ q ≠ u ∧ q ≠ v₁ ∧ q ≠ v₂ ∧
        ((p₁ = {h, v₁, q} ∧ p₂ = {u, v₂, q}) ∨ (p₁ = {h, v₂, q} ∧ p₂ = {u, v₁, q})) := by
    intro p₁ p₂ q hl_p
    have hv₁_un := hl_p.mem_union_of_not_embeds hsat.not_embeds he₁
    have hv₂_un := hl_p.mem_union_of_not_embeds hsat.not_embeds he₂
    have hnot_both₁ : ¬ (v₁ ∈ p₁ ∧ v₂ ∈ p₁) := fun ⟨h1, h2⟩ ↦ he_hv₁₂
      (edge_eq_of_mem_three hl_p.mem_edges_left hl_p.mem_left h1 h2 hhv₁ hhv₂ hv₁₂ ▸
        hl_p.mem_edges_left)
    have hnot_both₂ : ¬ (v₁ ∈ p₂ ∧ v₂ ∈ p₂) := fun ⟨h1, h2⟩ ↦ he_uv₁₂
      (edge_eq_of_mem_three hl_p.mem_edges_right hl_p.mem_right h1 h2 huv₁ huv₂ hv₁₂ ▸
        hl_p.mem_edges_right)
    have hq₁ := (mem_inter.mp (hl_p.inter_eq ▸ mem_singleton_self q)).1
    have hq₂ := (mem_inter.mp (hl_p.inter_eq ▸ mem_singleton_self q)).2
    have hqh : q ≠ h := fun hEq ↦ hl_p.notMem_right (hEq ▸ hq₂)
    have hqu : q ≠ u := fun hEq ↦ hl_p.notMem_left (hEq ▸ hq₁)
    have hqv₁ : q ≠ v₁ := fun hEq ↦ by
      rcases mem_union.mp hv₂_un with h2₁ | h2₂
      exacts [hnot_both₁ ⟨hEq ▸ hq₁, h2₁⟩, hnot_both₂ ⟨hEq ▸ hq₂, h2₂⟩]
    have hqv₂ : q ≠ v₂ := fun hEq ↦ by
      rcases mem_union.mp hv₁_un with h1₁ | h1₂
      exacts [hnot_both₁ ⟨h1₁, hEq ▸ hq₁⟩, hnot_both₂ ⟨h1₂, hEq ▸ hq₂⟩]
    refine ⟨hqh, hqu, hqv₁, hqv₂, ?_⟩
    rcases mem_union.mp hv₁_un with h1₁ | h1₂ <;> rcases mem_union.mp hv₂_un with h2₁ | h2₂
    · exact absurd ⟨h1₁, h2₁⟩ hnot_both₁
    · exact Or.inl ⟨edge_eq_of_mem_three hl_p.mem_edges_left hl_p.mem_left h1₁ hq₁
        hhv₁ hqh.symm hqv₁.symm,
        edge_eq_of_mem_three hl_p.mem_edges_right hl_p.mem_right h2₂ hq₂ huv₂ hqu.symm hqv₂.symm⟩
    · exact Or.inr ⟨edge_eq_of_mem_three hl_p.mem_edges_left hl_p.mem_left h2₁ hq₁
        hhv₂ hqh.symm hqv₂.symm,
        edge_eq_of_mem_three hl_p.mem_edges_right hl_p.mem_right h1₂ hq₂ huv₁ hqu.symm hqv₁.symm⟩
    · exact absurd ⟨h1₂, h2₂⟩ hnot_both₂
  have hbranch_32b : ∀ x y z : V,
      x ∈ lowVertices G l → y ∈ lowVertices G l → u ≠ x → u ≠ y → x ≠ y →
      3 ≤ G.degree x → 3 ≤ G.degree y →
      ({h, u, x} : Finset V) ∈ G.edges → ({h, u, y} : Finset V) ∈ G.edges →
      ({h, u, x} : Finset V) ≠ {h, u, y} →
      ¬ (¬ IsNeedyVertex G l x ∧ ¬ IsNeedyVertex G l y) →
      z ≠ h → z ≠ u → z ≠ x → z ≠ y →
      ({h, x, z} : Finset V) ∈ G.edges → ({u, y, z} : Finset V) ∈ G.edges →
      (∀ f₁ f₂ z', IsLink G h u f₁ f₂ z' →
        z' ≠ h ∧ z' ≠ u ∧ z' ≠ x ∧ z' ≠ y ∧
          ((f₁ = {h, x, z'} ∧ f₂ = {u, y, z'}) ∨ (f₁ = {h, y, z'} ∧ f₂ = {u, x, z'}))) →
      False := by
    intro x y z hxL hyL hux huy hxy hdx3 hdy3 he_x he_y he_xy hnot_both hzh hzu hzx hzy
      he_hxz he_uyz hsplit_xy
    have hhx : h ≠ x := fun hEq ↦ disjoint_left.mp hdisj hxL (hEq ▸ hhM)
    have hhy : h ≠ y := fun hEq ↦ disjoint_left.mp hdisj hyL (hEq ▸ hhM)
    have hcod_hx2 := two_le_codegree_of_two_edges (u := h) (v := x) he_x he_hxz
      (fun hEq ↦ by
        have : u ∈ ({h, x, z} : Finset V) := hEq ▸ by simp
        simp [hhu.symm, hux, hzu.symm] at this)
      (by simp) (by simp) (by simp) (by simp)
    have hnfx := not_isKFlat_one_of_two_le_codegree hhM hcod_hx2
    have hnx : ¬ IsNeedyVertex G l x :=
      fun hn' ↦ (isNeedyVertex_iff.mp hn').2.elim (by omega) fun ⟨_, hf⟩ ↦ hnfx hf
    have hrr1 := one_le_two_rich_add_reas_of_or (mem_incEdges_iff.mpr ⟨he_x, by simp⟩)
      (reasonable_or_richWithRecipient_of_mll hhM huL hxL hux he_x hnu hnx (by omega) huns
        (hnrich h))
    have hh_not_uyz : h ∉ ({u, y, z} : Finset V) := by simp [hhu, hhy, hzh.symm]
    by_cases hfz : G.degree z = 2 ∧ IsKFlat G l 1 z
    · rcases hfz with ⟨hdz2, _⟩
      have hz_edges : ∀ g ∈ G.edges, z ∈ g → g = {h, x, z} ∨ g = {u, y, z} :=
        fun g hg hzg ↦ edges_of_deg_two (e₁ := {h, x, z}) (e₂ := {u, y, z}) hdz2
          (fun hEq ↦ hh_not_uyz (hEq ▸ by simp)) he_hxz (by simp) he_uyz (by simp) hg hzg
      have hhuz_not : ({h, u, z} : Finset V) ∉ G.edges := fun hm ↦ by
        rcases hz_edges _ hm (by simp) with hEq | hEq
        · have : u ∈ ({h, x, z} : Finset V) := hEq ▸ by simp
          simp [hhu.symm, hux, hzu.symm] at this
        · exact hh_not_uyz (hEq ▸ by simp)
      rcases exists_isLink_avoiding_of_two_inter_incident hsat hhu hzh.symm hzu.symm hhuz_not
          (fun g hg hzg ↦ by
            rcases hz_edges g hg hzg with rfl | rfl
            · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hzh.symm
            · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hzu.symm) with
        ⟨f₁, f₂, z', hl_z', hz_not_f₁, _⟩
      have hz'z : z' ≠ z := fun hEq ↦
        hz_not_f₁ (hEq ▸ (mem_inter.mp (hl_z'.inter_eq ▸ mem_singleton_self z')).1)
      rcases hsplit_xy f₁ f₂ z' hl_z' with
        ⟨hz'h, hz'u, hz'x, hz'y, ⟨hf₁_eq, hf₂_eq⟩ | ⟨hf₁_eq, _⟩⟩
      · have hcod_uy3 := three_le_codegree_of_three_edges u y he_y he_uyz
          (hf₂_eq ▸ hl_z'.mem_edges_right)
          (fun hEq ↦ hh_not_uyz (hEq ▸ by simp))
          (fun hEq ↦ by
            have : h ∈ ({u, y, z'} : Finset V) := hEq ▸ by simp
            simp [hhu, hhy, hz'h.symm] at this)
          (fun hEq ↦ by
            have : z' ∈ ({u, y, z} : Finset V) := hEq.symm ▸ by simp
            simp [hz'u, hz'y, hz'z] at this)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        have hcard_ge6 : 6 ≤ Fintype.card V := by
          have : 9 ^ 3 ≤ Fintype.card V := (Nat.pow_le_pow_left hl 3).trans hn; omega
        have hdy4 : 4 ≤ G.degree y := by
          by_contra hlt4
          have hdy_eq3 : G.degree y = 3 := by omega
          have hle := codegree_pair_le_degree_right G u y
          have := degree_ge_add_two_of_codegree_eq_degree hsat huy (by omega) (by omega)
          omega
        exact hnot_both ⟨hnx, fun hn' ↦
          (isNeedyVertex_iff.mp hn').2.elim (by omega) fun ⟨_, _⟩ ↦ by omega⟩
      · have hcod_hy2 := two_le_codegree_of_two_edges (u := h) (v := y) he_y
          (hf₁_eq ▸ hl_z'.mem_edges_left)
          (fun hEq ↦ by
            have : u ∈ ({h, y, z'} : Finset V) := hEq ▸ by simp
            simp [hhu.symm, huy, hz'u.symm] at this)
          (by simp) (by simp) (by simp) (by simp)
        have hnfy := not_isKFlat_one_of_two_le_codegree hhM hcod_hy2
        exact hnot_both ⟨hnx, fun hn' ↦
          (isNeedyVertex_iff.mp hn').2.elim (by omega) fun ⟨_, hf⟩ ↦ hnfy hf⟩
    · have hno_uyz : ¬ ∃ t ∈ ({u, y, z} : Finset V), t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
        rintro ⟨t, hte, htu, hdt2, hft1⟩; simp only [mem_insert, mem_singleton] at hte
        rcases hte with rfl | rfl | rfl
        exacts [htu rfl, by omega, hfz ⟨hdt2, hft1⟩]
      have hfl1 := oneFlatTwoCount_le_degree_sub_three he_xy
        (fun hEq : ({h, u, x} : Finset V) = {u, y, z} ↦ hh_not_uyz (hEq ▸ by simp))
        (fun hEq : ({h, u, y} : Finset V) = {u, y, z} ↦ hh_not_uyz (hEq ▸ by simp))
        (mem_incEdges_iff.mpr ⟨he_x, by simp⟩) (mem_incEdges_iff.mpr ⟨he_y, by simp⟩)
        (mem_incEdges_iff.mpr ⟨he_uyz, by simp⟩)
        (no_oneFlat_two_of_ml_edge hhM fun ⟨hd2, _⟩ ↦ by omega)
        (no_oneFlat_two_of_ml_edge hhM fun ⟨hd2, _⟩ ↦ by omega) hno_uyz
      exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
  have hgood_hu := isGoodPair_of_notMem_bfR4 hhM hhu (by omega) hother_u
    (fun hm ↦ huR4 (bfR4_subset_bfR4' G l hm))
  rcases isGoodPair_iff.mp hgood_hu with ⟨e₁, e₂, z, hl_hu⟩
  rcases hsplit_hu_link e₁ e₂ z hl_hu with
    ⟨hzh, hzu, hzv₁, hzv₂, ⟨he₁_eq, he₂_eq⟩ | ⟨he₁_eq, he₂_eq⟩⟩
  · exact hbranch_32b v₁ v₂ z hv₁L hv₂L huv₁ huv₂ hv₁₂ hdv₁_ge3 hdv₂_ge3 he₁ he₂ he₁₂
      hnot_both_nonneedy hzh hzu hzv₁ hzv₂ (he₁_eq ▸ hl_hu.mem_edges_left)
      (he₂_eq ▸ hl_hu.mem_edges_right) hsplit_hu_link
  · exact hbranch_32b v₂ v₁ z hv₂L hv₁L huv₂ huv₁ hv₁₂.symm hdv₂_ge3 hdv₁_ge3 he₂ he₁ he₁₂.symm
      (fun ⟨h2, h1⟩ ↦ hnot_both_nonneedy ⟨h1, h2⟩) hzh hzu hzv₂ hzv₁
      (he₁_eq ▸ hl_hu.mem_edges_left) (he₂_eq ▸ hl_hu.mem_edges_right)
      fun f₁ f₂ z' hl' ↦ by
        rcases hsplit_hu_link f₁ f₂ z' hl' with ⟨a, b, c, d, h12⟩
        exact ⟨a, b, d, c, h12.symm⟩

private lemma false_of_deg_four_case4_branch [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h h' u z z' : V} (hhM : h ∈ nonLowVertices G l) (hh'M : h' ∈ nonLowVertices G l)
    (hh'h : h' ≠ h)
    (huns : IsUnsupported G l u) (huR9 : u ∉ bfR9' G l) (hdu : G.degree u = 4)
    (hnotH : ¬ IsHelpful G l u) (hnrich : ∀ m, ¬ IsRichPair G l m u)
    (hnexc : ∀ e, ¬ IsExceptionalWithException G l e u)
    (hcod_hu1 : G.codegree {h, u} = 1)
    (hzL : z ∈ lowVertices G l) (hz'L : z' ∈ lowVertices G l)
    (huz : u ≠ z) (huz' : u ≠ z')
    (he₁ : ({h, u, z} : Finset V) ∈ G.edges) (he₂ : ({h', u, z'} : Finset V) ∈ G.edges)
    (hnz : IsNeedyVertex G l z)
    (hlow_oth : ∀ g ∈ G.incEdges u, g ≠ {h, u, z} → g ≠ {h', u, z'} → g ⊆ lowVertices G l)
    (hfl2 : oneFlatTwoCount G l u ≤ 2) :
    False := by
  classical
  have huL : u ∈ lowVertices G l := (isUnsupported_iff.mp huns).1
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hu_not_gR5 : u ∉ garbageR5 G l := fun hm ↦ huR9 <|
    bfR8'_subset_bfR9' G l <| bfR7'_subset_bfR8' G l <| bfR6'_subset_bfR7' G l <|
      bfR5'_subset_bfR6' G l (bfR5_subset_bfR5' G l (garbageR5_subset_bfR5 G l hm))
  have hnu : ¬ IsNeedyVertex G l u := fun hn' ↦ by
    rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hdz8 : G.degree z ≤ 8 := by rcases (isNeedyVertex_iff.mp hnz).2 with _ | ⟨_, _⟩ <;> omega
  have hnfz := not_isKFlat_one_of_codegree_one_notMem_bfR4' hhM huL huR4 huz he₁ hcod_hu1 hdz8
  have hdz2 : G.degree z = 2 := (isNeedyVertex_iff.mp hnz).2.resolve_right fun ⟨_, hf⟩ ↦ hnfz hf
  by_cases hcod_uz2 : 2 ≤ G.codegree {u, z}
  · -- Case 4.1: `2 ≤ G.codegree {u, z}`
    rcases exists_other_edge_on_pair (a := u) (b := z) {h, u, z} hcod_uz2 with
      ⟨g_uz, hg_uzG, hg_uz_ne, hug_uz, hzg_uz⟩
    have hg_uz_eq : g_uz = {h', u, z'} := by
      by_contra hne2
      exact hnfz (isKFlat_one_of_deg_two_ml_low hhM huL hzL he₁ hg_uzG hzg_uz
        (hlow_oth g_uz (mem_incEdges_iff.mpr ⟨hg_uzG, hug_uz⟩) hg_uz_ne hne2)
        hg_uz_ne.symm hdz2)
    have hzz' : z = z' := by
      have hz_in : z ∈ ({h', u, z'} : Finset V) := hg_uz_eq ▸ hzg_uz
      have hh'z : h' ≠ z := fun h1 ↦ disjoint_left.mp hdisj hzL (h1 ▸ hh'M)
      simpa [hh'z.symm, huz.symm] using hz_in
    subst z'
    have he₁₂_ne : ({h, u, z} : Finset V) ≠ {h', u, z} :=
      (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hzL).symm
    have hfl_pos : 0 < oneFlatTwoCount G l u := by
      by_contra h0; exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
    rw [oneFlatTwoCount_def] at hfl_pos
    rcases card_pos.mp hfl_pos with ⟨e_tw, he_tw_f⟩
    rcases mem_filter.mp he_tw_f with ⟨he_tw_inc, t, hte_tw, htu, hdt2, hft1⟩
    rcases mem_incEdges_iff.mp he_tw_inc with ⟨he_twG, hue_tw⟩
    have he_tw_ne₁ : e_tw ≠ {h, u, z} := fun hEq ↦ no_oneFlat_two_of_ml_edge (v := u) (w := z)
      hhM (fun ⟨_, hf⟩ ↦ hnfz hf) (hEq ▸ ⟨t, hte_tw, htu, hdt2, hft1⟩)
    have he_tw_ne₂ : e_tw ≠ {h', u, z} := fun hEq ↦ no_oneFlat_two_of_ml_edge (v := u) (w := z)
      hh'M (fun ⟨_, hf⟩ ↦ hnfz hf) (hEq ▸ ⟨t, hte_tw, htu, hdt2, hft1⟩)
    have he_twL := hlow_oth e_tw he_tw_inc he_tw_ne₁ he_tw_ne₂
    rcases exists_third_of_mem_edges he_twG hue_tw hte_tw htu.symm with ⟨w, hwu, hwt, he_tw_eq⟩
    let S3 : Finset (Finset V) := {{h, u, z}, {h', u, z}, e_tw}
    have hS3_sub : S3 ⊆ G.incEdges u := fun g hg ↦ by
      simp only [S3, mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl
      exacts [mem_incEdges_iff.mpr ⟨he₁, by simp⟩, mem_incEdges_iff.mpr ⟨he₂, by simp⟩, he_tw_inc]
    have hS3_card : #S3 = 3 := by
      dsimp only [S3]
      rw [card_insert_of_notMem (by simp [he₁₂_ne, he_tw_ne₁.symm]), card_pair he_tw_ne₂.symm]
    have hdiff1 : #(G.incEdges u \ S3) = 1 := by
      rw [card_sdiff_of_subset hS3_sub, ← degree_def, hdu, hS3_card]
    rcases card_eq_one.mp hdiff1 with ⟨e_oth, he_oth_eq⟩
    have he_oth_sd : e_oth ∈ G.incEdges u \ S3 := he_oth_eq ▸ mem_singleton_self e_oth
    rcases mem_sdiff.mp he_oth_sd with ⟨he_oth_inc, he_oth_notS3⟩
    rcases mem_incEdges_iff.mp he_oth_inc with ⟨he_othG, hue_oth⟩
    have hz_not_oth : z ∉ e_oth := fun hzo ↦ by
      rcases edges_of_deg_two hdz2 he₁₂_ne he₁ (by simp) he₂ (by simp) he_othG hzo with rfl | rfl
      exacts [he_oth_notS3 (by simp [S3]), he_oth_notS3 (by simp [S3])]
    have ht_not_oth : t ∉ e_oth := fun hto ↦ by
      have hcod_ut_le1 := not_degree_four_double_neighbor_oneFlat_two_of_notMem_bfR4' hsat hdu huns
        hdt2 hft1 htu.symm huR4
      have hne_oth_tw : e_oth ≠ e_tw := fun hEq ↦ he_oth_notS3 (by simp [S3, hEq])
      have := two_le_codegree_of_two_edges he_othG he_twG hne_oth_tw hue_oth hto hue_tw hte_tw
      omega
    exact false_of_deg_four_double_uz_and_low_oneFlat hsat hhM hh'M hh'h huL hzL huz hdz2 he₁ he₂
      (he_twL hte_tw) (he_twL (he_tw_eq ▸ by simp)) htu.symm hwu.symm hwt.symm hdt2
      (he_tw_eq ▸ he_twG) hue_oth hz_not_oth ht_not_oth fun g hgG hug ↦ by
        by_cases hgS : g ∈ S3
        · simp only [S3, mem_insert, mem_singleton] at hgS; rcases hgS with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr he_tw_eq))]
        · have hgm : g ∈ G.incEdges u \ S3 :=
            mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hgG, hug⟩, hgS⟩
          exact Or.inr (Or.inr (Or.inl (mem_singleton.mp (he_oth_eq ▸ hgm))))
  · -- Case 4.2: `G.codegree {u, z} = 1`
    have hcod_uz1 : G.codegree {u, z} = 1 := by
      have := codegree_pos_of_edge u z he₁ (by simp) (by simp); omega
    rcases exists_h'z'z_edge_of_codegree_uz_one hsat hhM hh'M huL (by omega) huR4 hu_not_gR5
        hzL huz huz' he₁ he₂ hcod_hu1 hdz2 hnfz hcod_uz1 hlow_oth with
      ⟨hzz', he_h'z'z, hcod_h'z'2⟩
    have hnfz' := not_isKFlat_one_of_two_le_codegree hh'M hcod_h'z'2
    have hdz'3 : 3 ≤ G.degree z' := by
      by_contra hlt3
      have hz'R4 := notMem_bfR4_of_adj huL huR4 (by omega)
        (mem_openNhbd_singleton_iff.mpr ⟨huz'.symm, {h', u, z'}, he₂, by simp, by simp⟩)
      have := codegree_lt_degree_of_notMem_bfR4 hh'M (by omega) hz'R4; omega
    have hnz' : ¬ IsNeedyVertex G l z' :=
      fun hn' ↦ (isNeedyVertex_iff.mp hn').2.elim (by omega) fun ⟨_, hf⟩ ↦ hnfz' hf
    by_cases hrich_cond : IsRichPair G l h' z' ∨ (3 ≤ G.degree z' ∧ IsSupported G l z') ∨
        8 ≤ G.degree z'
    · have hrw : IsRichWithRecipient G l {h', u, z'} u := isRichWithRecipient_iff.mpr
        ⟨he₂, not_isNeedyEdge_of_mll hh'M huL hz'L huz' hnu hnz',
         not_isExceptionalEdge_of_not_rich_not_exc hh'M huL hz'L huz' (hnrich h')
           (hnexc {h', u, z'}),
         h', hh'M, z', hz'L, huL, huz'.symm, triple_132 h' u z', by omega, huns, hnrich h',
         hrich_cond⟩
      have hrr2 : 1 ≤ richCount G l u := by
        rw [richCount_def]
        exact card_pos.mpr ⟨{h', u, z'}, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he₂, by simp⟩, hrw⟩⟩
      exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
    · push Not at hrich_cond
      rcases hrich_cond with ⟨hnrich_z', _, hdz'_lt8⟩
      have hcod_h'z'_eq2 : G.codegree {h', z'} = 2 := by
        by_contra hne2
        exact hnrich_z' (isRichPair_iff.mpr ⟨hh'M, hz'L, by omega⟩)
      have hz_bfR5' : z ∈ bfR5' G l :=
        subset_bfR5'_of_ml2_codegree_two hsat hh'M hz'L hzL hzz'.symm he_h'z'z hdz2 (by omega)
          hcod_h'z'_eq2 (by simp)
      refine huR9 ?_; rw [bfR9'_def]
      exact mem_expandGarbage_of_adj huL (mem_degAtMost_iff.mpr (by omega))
        (bfR5'_subset_bfR9 G l hz_bfR5')
        (mem_openNhbd_singleton_iff.mpr ⟨huz.symm, {h, u, z}, he₁, by simp, by simp⟩)

/-- Every `2^+`-flat `4`-vertex `u ∈ lowVertices G l \ bfR9' G l` is helpful whenever `G` is
`C_3^{(3)}`-saturated, `9 ≤ l`, and `l ^ 3 ≤ |V|`. -/
theorem isHelpful_of_atLeastTwoFlat_degree_four [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {u : V}
    (huL : u ∈ lowVertices G l) (huR9 : u ∉ bfR9' G l)
    (hdu : G.degree u = 4) (hflat : IsAtLeastKFlat G l 2 u) :
    IsHelpful G l u := by
  classical
  by_contra hnotH
  have huR8 : u ∉ bfR8' G l := fun hm ↦ huR9 (bfR8'_subset_bfR9' G l hm)
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have huns : IsUnsupported G l u := isUnsupported_iff.mpr ⟨huL, fun hsupp ↦
    hnotH (isHelpful_of_isSupported_or_six_le hsat hl hn huL huR8 (by omega) (Or.inl hsupp))⟩
  have hnrich : ∀ h, ¬ IsRichPair G l h u := fun h hr ↦
    hnotH (isHelpful_of_isRichPair hsat hl hn huR9 hr)
  have hnexc : ∀ e, ¬ IsExceptionalWithException G l e u := fun e hexc ↦
    hnotH (isHelpful_of_isExceptionalWithException hsat hl hn huR9 hexc)
  have hnu : ¬ IsNeedyVertex G l u := fun hn' ↦ by
    rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
  have hfl_sub := oneFlatTwoCount_le_degree_sub_mWeight hsat huns huR4 hnrich
  have hmw_ge2 : 2 ≤ mWeight G l u := (isAtLeastKFlat_iff.mp hflat).2
  have hmw_le4 : mWeight G l u ≤ 4 := hdu ▸ huns.mWeight_le_degree
  -- Case 1: `mWeight G l u = 4`
  by_cases hmw4 : mWeight G l u = 4
  · exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
  -- Case 2: `mWeight G l u = 3`
  by_cases hmw3 : mWeight G l u = 3
  · have hfl1_rr0 : oneFlatTwoCount G l u = 1 ∧ 2 * richCount G l u + reasCount G l u = 0 := by
      by_contra hnot; exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
    exact false_of_deg_four_three_flat hsat huns huR9 hdu hmw3 hnrich hfl1_rr0.1 hfl1_rr0.2
  -- Cases 3 & 4: `mWeight G l u = 2`
  have hmw2 : mWeight G l u = 2 := by omega
  have hfl2 : oneFlatTwoCount G l u ≤ 2 := by omega
  rcases mWeight_two_split huns hmw2 with
    ⟨h, hhM, hcod_hu2, hother_u, v₁, v₂, hv₁L, hv₂L, huv₁, huv₂, hv₁₂, he₁, he₂, he₁₂, hlow_oth⟩ |
    ⟨h, hhM, h', hh'M, hh'h, hcod_hu1, hcod_h'u1, z, z', hzL, hz'L, huz, huz', he₁, he₂, he₁₂,
      hlow_oth⟩
  · -- Case 3: `G.codegree {h, u} = 2`
    exact false_of_deg_four_case3 hsat hl hn hhM huns huR9 hdu hnotH hnrich hcod_hu2 hother_u
      hv₁L hv₂L huv₁ huv₂ hv₁₂ he₁ he₂ he₁₂ hlow_oth hfl2
  · -- Case 4: `G.codegree {h, u} = 1` and `G.codegree {h', u} = 1`
    by_cases hnz : IsNeedyVertex G l z
    · exact false_of_deg_four_case4_branch hsat hhM hh'M hh'h.symm huns huR9 hdu hnotH
        hnrich hnexc hcod_hu1 hzL hz'L huz huz' he₁ he₂ hnz hlow_oth hfl2
    · by_cases hnz' : IsNeedyVertex G l z'
      · exact false_of_deg_four_case4_branch hsat hh'M hhM hh'h huns huR9 hdu hnotH
          hnrich hnexc hcod_h'u1 hz'L hzL huz' huz he₂ he₁ hnz'
          (fun g hg h2 h1 ↦ hlow_oth g hg h1 h2) hfl2
      · have hrr2 := two_le_two_rich_add_reas_of_both_or
          (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he₂, by simp⟩) he₁₂
          (reasonable_or_richWithRecipient_of_mll hhM huL hzL huz he₁ hnu hnz (by omega) huns
            (hnrich h))
          (reasonable_or_richWithRecipient_of_mll hh'M huL hz'L huz' he₂ hnu hnz' (by omega) huns
            (hnrich h'))
        exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)

end DegreeFourHelpful

end Papers.arxiv_2202_07149

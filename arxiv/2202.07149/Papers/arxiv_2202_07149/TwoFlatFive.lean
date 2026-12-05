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

public import Papers.arxiv_2202_07149.HelpfulVertices

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Helpful Vertices: `2^+`-Flat `5`-Vertices Outside `𝐑₉'`

Formalizes Lemma 6.11 (`isHelpful_of_atLeastTwoFlat_degree_five`) of Section 6
(`arXiv:2202.07149`), establishing that every `2^+`-flat vertex of degree `5` in
`lowVertices G l \ bfR9' G l` is helpful.

## Main declarations

- `Papers.arxiv_2202_07149.isHelpful_of_atLeastTwoFlat_degree_five`

## Source correspondence

References to `saturation_for_3uniform_loose_3cycle.tex`
(`arXiv:2202.07149`):
-  (lines 1308–1335):
  `isHelpful_of_atLeastTwoFlat_degree_five`.

## Formalization Notes

-  Case 2.1 (line 1324): non-adjacency of `t_i` and
  `t_{i'}` in an edge avoiding `u` follows directly from Claim 4.4.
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
private lemma edge_132 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({a, c, b} : Finset V) ∈ G.edges := triple_132 a b c ▸ he
private lemma edge_231 {a b c : V} (he : ({a, b, c} : Finset V) ∈ G.edges) :
    ({b, c, a} : Finset V) ∈ G.edges := triple_231 a b c ▸ he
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

end FiniteHypergraph

end LocalHelpers

/-! ### 2. Lemma 6.11: `2^+`-Flat `5`-Vertices Outside `𝐑₉'` Are Helpful -/

section DegreeFiveHelpful

variable {V : Type*}

private lemma false_of_deg_five_case21 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h h' u v₁ : V} (hhM : h ∈ nonLowVertices G l) (hh'M : h' ∈ nonLowVertices G l) (hh'h : h' ≠ h)
    (huL : u ∈ lowVertices G l) (hv₁L : v₁ ∈ lowVertices G l) (huv₁ : u ≠ v₁)
    (hdu : G.degree u = 5) (hdv₁ : G.degree v₁ = 2) (hnfv₁ : ¬ IsKFlat G l 1 v₁)
    (he₁ : ({h, u, v₁} : Finset V) ∈ G.edges) (he₂ : ({h', u, v₁} : Finset V) ∈ G.edges)
    (hfl3 : oneFlatTwoCount G l u = 3)
    (hlow_oth : ∀ g ∈ G.incEdges u, g ≠ {h, u, v₁} → g ≠ {h', u, v₁} → g ⊆ lowVertices G l) :
    False := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have he₁₂_ne : ({h, u, v₁} : Finset V) ≠ {h', u, v₁} :=
    (ne_ml_edge_of_ne_nonLow hh'M hh'h huL hv₁L).symm
  have hv₁_edges : ∀ g ∈ G.edges, v₁ ∈ g → g = {h, u, v₁} ∨ g = {h', u, v₁} :=
    fun g hg hvg ↦ edges_of_deg_two hdv₁ he₁₂_ne he₁ (by simp) he₂ (by simp) hg hvg
  let M_ed : Finset (Finset V) := {{h, u, v₁}, {h', u, v₁}}
  have hM_sub : M_ed ⊆ G.incEdges u := fun g hg ↦ by
    rcases mem_insert.mp hg with rfl | hg'
    · exact mem_incEdges_iff.mpr ⟨he₁, by simp⟩
    · exact (mem_singleton.mp hg') ▸ mem_incEdges_iff.mpr ⟨he₂, by simp⟩
  have hM_card : #M_ed = 2 := card_pair he₁₂_ne
  let L_ed : Finset (Finset V) := G.incEdges u \ M_ed
  have hL_card : #L_ed = 3 := by rw [card_sdiff_of_subset hM_sub, ← degree_def, hdu, hM_card]
  have hM_no : ∀ g ∈ M_ed, ¬ ∃ t ∈ g, t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
    intro g hg; rcases mem_insert.mp hg with rfl | hg'
    · exact no_oneFlat_two_of_ml_edge hhM fun ⟨_, hf⟩ ↦ hnfv₁ hf
    · exact (mem_singleton.mp hg') ▸ no_oneFlat_two_of_ml_edge hh'M fun ⟨_, hf⟩ ↦ hnfv₁ hf
  have hL_props : ∀ e ∈ L_ed, e ∈ G.edges ∧ u ∈ e ∧ e ⊆ lowVertices G l ∧ v₁ ∉ e ∧
      ∃ t ∈ e, t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
    intro e he; rcases mem_sdiff.mp he with ⟨he_inc, he_notM⟩
    rcases mem_incEdges_iff.mp he_inc with ⟨heG, hue⟩
    have heL : e ⊆ lowVertices G l := hlow_oth e he_inc
      (fun hEq ↦ he_notM (by simp [M_ed, hEq])) (fun hEq ↦ he_notM (by simp [M_ed, hEq]))
    have hv₁_not : v₁ ∉ e := fun hv₁e ↦ by
      rcases hv₁_edges e heG hv₁e with rfl | rfl <;> exact he_notM (by simp [M_ed])
    exact ⟨heG, hue, heL, hv₁_not,
      has_oneFlat_two_of_notMem_of_le_oneFlatTwoCount hM_sub hM_no
        (by rw [hdu, hM_card, hfl3]) he_inc he_notM⟩
  have huniq_t : ∀ e ∈ L_ed, ∀ t ∈ e, t ≠ u → G.degree t = 2 → IsKFlat G l 1 t →
      ∀ g ∈ G.incEdges u, t ∈ g → g = e := by
    intro e he t hte htu hdt2 hft1 g hg_inc htg
    by_contra hne
    rcases hL_props e he with ⟨heG, _, heL, _, _⟩
    rcases mem_incEdges_iff.mp hg_inc with ⟨hgG, _⟩
    have hg_notM : g ∉ M_ed := fun hgM ↦ by
      have htL : t ∈ lowVertices G l := heL hte
      rcases mem_insert.mp hgM with rfl | hg'
      · simp only [mem_insert, mem_singleton] at htg
        rcases htg with rfl | rfl | rfl
        exacts [disjoint_left.mp hdisj htL hhM, htu rfl, hnfv₁ hft1]
      · rw [mem_singleton.mp hg'] at htg; simp only [mem_insert, mem_singleton] at htg
        rcases htg with rfl | rfl | rfl
        exacts [disjoint_left.mp hdisj htL hh'M, htu rfl, hnfv₁ hft1]
    have hgL : g ⊆ lowVertices G l := (hL_props g (mem_sdiff.mpr ⟨hg_inc, hg_notM⟩)).2.2.1
    have hinc_t : G.incEdges t = {e, g} := incEdges_eq_of_subset_card
      (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ mem_incEdges_iff.mpr ⟨heG, hte⟩)
        fun hp' ↦ (mem_singleton.mp hp') ▸ mem_incEdges_iff.mpr ⟨hgG, htg⟩)
      (by rw [card_pair (Ne.symm hne), hdt2])
    have he0 : e ∩ nonLowVertices G l = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      disjoint_left.mp hdisj (heL (mem_inter.mp hx).1) (mem_inter.mp hx).2
    have hg0 : g ∩ nonLowVertices G l = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      disjoint_left.mp hdisj (hgL (mem_inter.mp hx).1) (mem_inter.mp hx).2
    have hmw0 : mWeight G l t = 0 := by
      rw [mWeight_def, hinc_t, sum_pair (Ne.symm hne), he0, hg0, card_empty]
    have := (isKFlat_iff.mp hft1).2; omega
  have hex_w_other : ∀ e ∈ L_ed, ∀ t w : V, t ≠ u → w ≠ u → w ≠ t → e = {u, t, w} →
      G.degree t = 2 → IsKFlat G l 1 t → ∃ e' ∈ L_ed, e' ≠ e ∧ w ∈ e' := by
    intro e he t w htu hwu hwt he_eq hdt2 hft1
    by_contra hno; push Not at hno
    rcases hL_props e he with ⟨heG, _, heL, hv₁_not_e, _⟩
    have htv₁ : t ≠ v₁ := fun hEq ↦ hv₁_not_e (hEq ▸ he_eq ▸ by simp)
    have hwv₁ : w ≠ v₁ := fun hEq ↦ hv₁_not_e (hEq ▸ he_eq ▸ by simp)
    have htL : t ∈ lowVertices G l := heL (he_eq ▸ by simp)
    have hwL : w ∈ lowVertices G l := heL (he_eq ▸ by simp)
    have hutv₁_not : ({u, t, v₁} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hv₁_edges _ hm (by simp) with hEq | hEq
      · have hh_in : h ∈ ({u, t, v₁} : Finset V) := hEq.symm ▸ by simp
        simp only [mem_insert, mem_singleton] at hh_in
        rcases hh_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hhM
      · have hh'_in : h' ∈ ({u, t, v₁} : Finset V) := hEq.symm ▸ by simp
        simp only [mem_insert, mem_singleton] at hh'_in
        rcases hh'_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hh'M
    rcases exists_isLink_avoiding_of_two_inter_incident hsat htu.symm huv₁ htv₁ hutv₁_not
        (fun g hg hvg ↦ by
          rcases hv₁_edges g hg hvg with rfl | rfl <;>
            exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huv₁) with
      ⟨f₁, f₂, c, hl_ut, hv₁_not_f₁, _⟩
    have hf₁_notM : f₁ ∉ M_ed := fun hm ↦ by
      rcases mem_insert.mp hm with rfl | hm'
      · exact hv₁_not_f₁ (by simp)
      · exact hv₁_not_f₁ ((mem_singleton.mp hm') ▸ by simp)
    have hf₁_L : f₁ ∈ L_ed :=
      mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hl_ut.mem_edges_left, hl_ut.mem_left⟩, hf₁_notM⟩
    have hf₁_ne_e : f₁ ≠ e := fun hEq ↦ hl_ut.notMem_left (hEq ▸ he_eq ▸ by simp)
    rcases hL_props f₁ hf₁_L with ⟨hf₁G, huf₁, hf₁_subL, _, t', ht'f₁, ht'u, hdt'2, _⟩
    rcases exists_third_of_mem_edges hf₁G huf₁ ht'f₁ ht'u.symm with ⟨w', hw'u, hw't', hf₁_eq⟩
    have hc₁ : c ∈ ({u, t', w'} : Finset V) :=
      hf₁_eq ▸ (mem_inter.mp (hl_ut.inter_eq ▸ mem_singleton_self c)).1
    have hc₂ : c ∈ f₂ := (mem_inter.mp (hl_ut.inter_eq ▸ mem_singleton_self c)).2
    have hcw' : c = w' := by
      simp only [mem_insert, mem_singleton] at hc₁; rcases hc₁ with rfl | hct' | rfl
      · exact absurd hc₂ hl_ut.notMem_right
      · exfalso
        have htt' : t ≠ t' := fun hEq ↦ hl_ut.notMem_left (hEq ▸ ht'f₁)
        exact not_two_degree_two_neighbors_in_edge hsat hl_ut.mem_edges_right hl_ut.notMem_right
          hl_ut.mem_right (hct' ▸ hc₂) htt'
          (mem_openNhbd_singleton_iff.mpr ⟨htu, e, heG, he_eq ▸ by simp, he_eq ▸ by simp⟩)
          (mem_openNhbd_singleton_iff.mpr ⟨ht'u, f₁, hf₁G, ht'f₁, huf₁⟩) hdt2 hdt'2
      · rfl
    have hw'_f₂ : w' ∈ f₂ := hcw' ▸ hc₂
    have hw_not_f₁ : w ∉ f₁ := hno f₁ hf₁_L hf₁_ne_e
    have hw_un := hl_ut.mem_union_of_not_embeds hsat.not_embeds (he_eq ▸ heG)
    have hwf₂ : w ∈ f₂ := (mem_union.mp hw_un).resolve_left hw_not_f₁
    have htw' : t ≠ w' := fun hEq ↦ hl_ut.notMem_left (hEq ▸ hf₁_eq ▸ by simp)
    have hww' : w ≠ w' := fun hEq ↦ hw_not_f₁ (hEq ▸ hf₁_eq ▸ by simp)
    have hf₂_eq : f₂ = {t, w', w} :=
      edge_eq_of_mem_three hl_ut.mem_edges_right hl_ut.mem_right hw'_f₂ hwf₂ htw' hwt.symm hww'.symm
    have hf₂_subL : f₂ ⊆ lowVertices G l := fun x hx ↦ by
      rw [hf₂_eq] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [htL, hf₁_subL (hf₁_eq ▸ by simp), hwL]
    have he_ne_f₂ : e ≠ f₂ := fun hEq ↦ hl_ut.notMem_right (hEq ▸ he_eq ▸ by simp)
    have hinc_t : G.incEdges t = {e, f₂} := incEdges_eq_of_subset_card
      (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ mem_incEdges_iff.mpr ⟨heG, he_eq ▸ by simp⟩)
        fun hp' ↦ (mem_singleton.mp hp') ▸
          mem_incEdges_iff.mpr ⟨hl_ut.mem_edges_right, hl_ut.mem_right⟩)
      (by rw [card_pair he_ne_f₂, hdt2])
    have he0 : e ∩ nonLowVertices G l = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      disjoint_left.mp hdisj (heL (mem_inter.mp hx).1) (mem_inter.mp hx).2
    have hf₂0 : f₂ ∩ nonLowVertices G l = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      disjoint_left.mp hdisj (hf₂_subL (mem_inter.mp hx).1) (mem_inter.mp hx).2
    have hmw0 : mWeight G l t = 0 := by
      rw [mWeight_def, hinc_t, sum_pair he_ne_f₂, he0, hf₂0, card_empty]
    have := (isKFlat_iff.mp hft1).2; omega
  rcases card_eq_three.mp hL_card with ⟨g₁, g₂, g₃, hg₁₂, hg₁₃, hg₂₃, hL_eq⟩
  have hg₁_m : g₁ ∈ L_ed := hL_eq ▸ by simp
  have hg₂_m : g₂ ∈ L_ed := hL_eq ▸ by simp
  have hg₃_m : g₃ ∈ L_ed := hL_eq ▸ by simp
  rcases hL_props g₁ hg₁_m with ⟨hg₁G, hug₁, hg₁L, hv₁_ng₁, t₁, ht₁g₁, ht₁u, hdt₁, hft₁⟩
  rcases hL_props g₂ hg₂_m with ⟨hg₂G, hug₂, _, _, t₂, ht₂g₂, ht₂u, hdt₂, hft₂⟩
  rcases hL_props g₃ hg₃_m with ⟨hg₃G, hug₃, _, _, t₃, ht₃g₃, ht₃u, hdt₃, hft₃⟩
  rcases exists_third_of_mem_edges hg₁G hug₁ ht₁g₁ ht₁u.symm with ⟨w₁, hw₁u, hw₁t₁, hg₁_eq⟩
  rcases exists_third_of_mem_edges hg₂G hug₂ ht₂g₂ ht₂u.symm with ⟨w₂, hw₂u, hw₂t₂, hg₂_eq⟩
  rcases exists_third_of_mem_edges hg₃G hug₃ ht₃g₃ ht₃u.symm with ⟨w₃, hw₃u, hw₃t₃, hg₃_eq⟩
  have hw_in_g₂_g₃ : w₁ ∈ g₂ ∧ w₁ ∈ g₃ := by
    rcases hex_w_other g₁ hg₁_m t₁ w₁ ht₁u hw₁u hw₁t₁ hg₁_eq hdt₁ hft₁ with ⟨e', he'm, he'ne, hw₁e'⟩
    have he'_23 : e' = g₂ ∨ e' = g₃ := by
      rw [hL_eq] at he'm; simp only [mem_insert, mem_singleton] at he'm
      rcases he'm with rfl | hEq | hEq
      exacts [absurd rfl he'ne, Or.inl hEq, Or.inr hEq]
    rcases he'_23 with he'Eq | he'Eq <;> subst e'
    · have hw₁w₂ : w₁ = w₂ := by
        have ht₂_not₁ : t₂ ∉ g₁ := fun hm ↦ hg₁₂ (huniq_t g₂ hg₂_m t₂ ht₂g₂ ht₂u hdt₂ hft₂ g₁
          (mem_sdiff.mp hg₁_m).1 hm)
        have hw₁_ne_t₂ : w₁ ≠ t₂ := fun hEq ↦ ht₂_not₁ (hg₁_eq ▸ by simp [hEq])
        rw [hg₂_eq] at hw₁e'; simpa [hw₁u, hw₁_ne_t₂] using hw₁e'
      rcases hex_w_other g₃ hg₃_m t₃ w₃ ht₃u hw₃u hw₃t₃ hg₃_eq hdt₃ hft₃ with
        ⟨e'', he''m, he''ne, hw₃e''⟩
      have hw₃_eq : w₃ = w₁ := by
        rw [hL_eq] at he''m; simp only [mem_insert, mem_singleton] at he''m
        rcases he''m with he''Eq | he''Eq | he''Eq <;> subst e''
        · have ht₁_not₃ : t₁ ∉ g₃ := fun hm ↦ hg₁₃.symm (huniq_t g₁ hg₁_m t₁ ht₁g₁ ht₁u hdt₁ hft₁
            g₃ (mem_sdiff.mp hg₃_m).1 hm)
          have hw₃_ne_t₁ : w₃ ≠ t₁ := fun hEq ↦ ht₁_not₃ (hg₃_eq ▸ by simp [hEq])
          rw [hg₁_eq] at hw₃e''; simpa [hw₃u, hw₃_ne_t₁] using hw₃e''
        · have ht₂_not₃ : t₂ ∉ g₃ := fun hm ↦ hg₂₃.symm (huniq_t g₂ hg₂_m t₂ ht₂g₂ ht₂u hdt₂ hft₂
            g₃ (mem_sdiff.mp hg₃_m).1 hm)
          have hw₃_ne_t₂ : w₃ ≠ t₂ := fun hEq ↦ ht₂_not₃ (hg₃_eq ▸ by simp [hEq])
          rw [hg₂_eq] at hw₃e''
          exact (show w₃ = w₂ by simpa [hw₃u, hw₃_ne_t₂] using hw₃e'').trans hw₁w₂.symm
        · exact absurd rfl he''ne
      exact ⟨hw₁e', hg₃_eq ▸ hw₃_eq ▸ by simp⟩
    · have hw₁w₃ : w₁ = w₃ := by
        have ht₃_not₁ : t₃ ∉ g₁ := fun hm ↦ hg₁₃ (huniq_t g₃ hg₃_m t₃ ht₃g₃ ht₃u hdt₃ hft₃ g₁
          (mem_sdiff.mp hg₁_m).1 hm)
        have hw₁_ne_t₃ : w₁ ≠ t₃ := fun hEq ↦ ht₃_not₁ (hg₁_eq ▸ by simp [hEq])
        rw [hg₃_eq] at hw₁e'; simpa [hw₁u, hw₁_ne_t₃] using hw₁e'
      rcases hex_w_other g₂ hg₂_m t₂ w₂ ht₂u hw₂u hw₂t₂ hg₂_eq hdt₂ hft₂ with
        ⟨e'', he''m, he''ne, hw₂e''⟩
      have hw₂_eq : w₂ = w₁ := by
        rw [hL_eq] at he''m; simp only [mem_insert, mem_singleton] at he''m
        rcases he''m with he''Eq | he''Eq | he''Eq <;> subst e''
        · have ht₁_not₂ : t₁ ∉ g₂ := fun hm ↦ hg₁₂.symm (huniq_t g₁ hg₁_m t₁ ht₁g₁ ht₁u hdt₁ hft₁
            g₂ (mem_sdiff.mp hg₂_m).1 hm)
          have hw₂_ne_t₁ : w₂ ≠ t₁ := fun hEq ↦ ht₁_not₂ (hg₂_eq ▸ by simp [hEq])
          rw [hg₁_eq] at hw₂e''; simpa [hw₂u, hw₂_ne_t₁] using hw₂e''
        · exact absurd rfl he''ne
        · have ht₃_not₂ : t₃ ∉ g₂ := fun hm ↦ hg₂₃ (huniq_t g₃ hg₃_m t₃ ht₃g₃ ht₃u hdt₃ hft₃
            g₂ (mem_sdiff.mp hg₂_m).1 hm)
          have hw₂_ne_t₃ : w₂ ≠ t₃ := fun hEq ↦ ht₃_not₂ (hg₂_eq ▸ by simp [hEq])
          rw [hg₃_eq] at hw₂e''
          exact (show w₂ = w₃ by simpa [hw₂u, hw₂_ne_t₃] using hw₂e'').trans hw₁w₃.symm
      exact ⟨hg₂_eq ▸ hw₂_eq ▸ by simp, hw₁e'⟩
  have hv₁w₁ : v₁ ≠ w₁ := fun hEq ↦ hv₁_ng₁ (hEq ▸ hg₁_eq ▸ by simp)
  have hw₁L : w₁ ∈ lowVertices G l := hg₁L (hg₁_eq ▸ by simp)
  have hv₁uw₁_in := mem_edges_of_two_inter_incident hsat huv₁.symm hv₁w₁ hw₁u.symm
    (fun g hg hvg ↦ by
      rcases hv₁_edges g hg hvg with rfl | rfl <;>
        exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huv₁.symm)
    (fun g hg hug ↦ by
      by_cases hgM : g ∈ M_ed
      · rcases mem_insert.mp hgM with rfl | hg'
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huv₁.symm
        · rw [mem_singleton.mp hg']
          exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) huv₁.symm
      · have hgL_m : g ∈ L_ed := mem_sdiff.mpr ⟨mem_incEdges_iff.mpr ⟨hg, hug⟩, hgM⟩
        rw [hL_eq] at hgL_m; simp only [mem_insert, mem_singleton] at hgL_m
        rcases hgL_m with rfl | rfl | rfl
        · exact two_inter_of_two_mem hug₁ (by simp) (hg₁_eq ▸ by simp) (by simp) hw₁u.symm
        · exact two_inter_of_two_mem hug₂ (by simp) hw_in_g₂_g₃.1 (by simp) hw₁u.symm
        · exact two_inter_of_two_mem hug₃ (by simp) hw_in_g₂_g₃.2 (by simp) hw₁u.symm)
  rcases hv₁_edges _ hv₁uw₁_in (by simp) with hEq | hEq
  · have hh_in : h ∈ ({v₁, u, w₁} : Finset V) := hEq.symm ▸ by simp
    simp only [mem_insert, mem_singleton] at hh_in
    rcases hh_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hhM
  · have hh'_in : h' ∈ ({v₁, u, w₁} : Finset V) := hEq.symm ▸ by simp
    simp only [mem_insert, mem_singleton] at hh'_in
    rcases hh'_in with rfl | rfl | rfl <;> exact disjoint_left.mp hdisj ‹_› hh'M

/-- Every `2^+`-flat `5`-vertex `u ∈ lowVertices G l \ bfR9' G l` is helpful whenever `G` is
`C_3^{(3)}`-saturated, `9 ≤ l`, and `l ^ 3 ≤ |V|`. -/
theorem isHelpful_of_atLeastTwoFlat_degree_five [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {u : V}
    (huL : u ∈ lowVertices G l) (huR9 : u ∉ bfR9' G l)
    (hdu : G.degree u = 5) (hflat : IsAtLeastKFlat G l 2 u) :
    IsHelpful G l u := by
  classical
  by_contra hnotH
  have huR8 : u ∉ bfR8' G l := fun hm ↦ huR9 (bfR8'_subset_bfR9' G l hm)
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hu_not_gR5 : u ∉ garbageR5 G l := fun hm ↦ huR9 <|
    bfR8'_subset_bfR9' G l <| bfR7'_subset_bfR8' G l <| bfR6'_subset_bfR7' G l <|
      bfR5'_subset_bfR6' G l (bfR5_subset_bfR5' G l (garbageR5_subset_bfR5 G l hm))
  have huns : IsUnsupported G l u := isUnsupported_iff.mpr ⟨huL, fun hsupp ↦
    hnotH (isHelpful_of_isSupported_or_six_le hsat hl hn huL huR8 (by omega) (Or.inl hsupp))⟩
  have hnrich : ∀ h, ¬ IsRichPair G l h u := fun h hr ↦
    hnotH (isHelpful_of_isRichPair hsat hl hn huR9 hr)
  have hnu : ¬ IsNeedyVertex G l u := fun hn' ↦ by
    rcases (isNeedyVertex_iff.mp hn').2 with _ | ⟨_, _⟩ <;> omega
  have hfl_sub := oneFlatTwoCount_le_degree_sub_mWeight hsat huns huR4 hnrich
  have hmw_ge2 : 2 ≤ mWeight G l u := (isAtLeastKFlat_iff.mp hflat).2
  have hmw2 : mWeight G l u = 2 := by
    by_contra hne2
    exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
  have hfl3_and_rr0 : oneFlatTwoCount G l u = 3 ∧ 2 * richCount G l u + reasCount G l u = 0 := by
    by_contra hnot; exact hnotH (isHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
  rcases hfl3_and_rr0 with ⟨hfl3, hrr0⟩
  have hneedy_partner : ∀ m w : V, m ∈ nonLowVertices G l → w ∈ lowVertices G l → u ≠ w →
      ({m, u, w} : Finset V) ∈ G.edges → IsNeedyVertex G l w := by
    intro m w hmM hwL huw he_mw
    by_contra hnw
    have := one_le_two_rich_add_reas_of_or (mem_incEdges_iff.mpr ⟨he_mw, by simp⟩)
      (reasonable_or_richWithRecipient_of_mll hmM huL hwL huw he_mw hnu hnw (by omega) huns
        (hnrich m))
    omega
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  rcases mWeight_two_split huns hmw2 with
    ⟨h, hhM, hcod_hu2, hother_u, v₁, v₂, hv₁L, hv₂L, huv₁, huv₂, hv₁₂, he₁, he₂, he₁₂, _⟩ |
    ⟨h, hhM, h', hh'M, hh'h, hcod_hu1, hcod_h'u1, v₁, v₂, hv₁L, hv₂L, huv₁, huv₂, he₁, he₂, _,
      hlow_oth⟩
  · -- Case 1: `G.codegree {h, u} = 2`
    have hnv₁ := hneedy_partner h v₁ hhM hv₁L huv₁ he₁
    have hnv₂ := hneedy_partner h v₂ hhM hv₂L huv₂ he₂
    have hdv₁_ne2 : G.degree v₁ ≠ 2 := fun hd2 ↦ huR9
      (subset_bfR9'_of_ml2_codegree_two hsat hhM huL hv₁L huv₁ he₁ hd2 (by omega) hcod_hu2
        (by simp))
    have hdv₂_ne2 : G.degree v₂ ≠ 2 := fun hd2 ↦ huR9
      (subset_bfR9'_of_ml2_codegree_two hsat hhM huL hv₂L huv₂ he₂ hd2 (by omega) hcod_hu2
        (by simp))
    rcases (isNeedyVertex_iff.mp hnv₁).2.resolve_left hdv₁_ne2 with ⟨hdv₁3, hfv₁1⟩
    rcases (isNeedyVertex_iff.mp hnv₂).2.resolve_left hdv₂_ne2 with ⟨hdv₂3, hfv₂1⟩
    have hhu : h ≠ u := fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM)
    have hhv₁ : h ≠ v₁ := fun hEq ↦ disjoint_left.mp hdisj hv₁L (hEq ▸ hhM)
    have hhv₂ : h ≠ v₂ := fun hEq ↦ disjoint_left.mp hdisj hv₂L (hEq ▸ hhM)
    have hh_not_uv : h ∉ ({u, v₁, v₂} : Finset V) := by simp [hhu, hhv₁, hhv₂]
    have huv₁₂_not : ({u, v₁, v₂} : Finset V) ∉ G.edges := fun hm ↦ by
      have hno_uv : ¬ ∃ t ∈ ({u, v₁, v₂} : Finset V), t ≠ u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
        rintro ⟨t, hte, htu, hdt2, _⟩; simp only [mem_insert, mem_singleton] at hte
        rcases hte with rfl | rfl | rfl <;> omega
      have hle2 := oneFlatTwoCount_le_degree_sub_three he₁₂
        (fun hEq : ({h, u, v₁} : Finset V) = {u, v₁, v₂} ↦ hh_not_uv (hEq ▸ by simp))
        (fun hEq : ({h, u, v₂} : Finset V) = {u, v₁, v₂} ↦ hh_not_uv (hEq ▸ by simp))
        (mem_incEdges_iff.mpr ⟨he₁, by simp⟩) (mem_incEdges_iff.mpr ⟨he₂, by simp⟩)
        (mem_incEdges_iff.mpr ⟨hm, by simp⟩)
        (no_oneFlat_two_of_ml_edge hhM fun ⟨hd2, _⟩ ↦ by omega)
        (no_oneFlat_two_of_ml_edge hhM fun ⟨hd2, _⟩ ↦ by omega) hno_uv
      omega
    have hgood_hu := isGoodPair_of_notMem_bfR4 hhM hhu (by omega) hother_u
      (fun hm ↦ huR4 (bfR4_subset_bfR4' G l hm))
    rcases isGoodPair_iff.mp hgood_hu with ⟨f₁, f₂, c, hl_hu⟩
    have hv₁_un := hl_hu.mem_union_of_not_embeds hsat.not_embeds he₁
    have hv₂_un := hl_hu.mem_union_of_not_embeds hsat.not_embeds he₂
    have hv₁_not₁ : v₁ ∉ f₁ := fun hv₁₁ ↦ not_isKFlat_one_of_two_le_codegree hhM
      (two_le_codegree_of_two_edges he₁ hl_hu.mem_edges_left
        (fun hEq ↦ hl_hu.notMem_left (hEq ▸ by simp)) (by simp) (by simp) hl_hu.mem_left hv₁₁) hfv₁1
    have hv₂_not₁ : v₂ ∉ f₁ := fun hv₂₁ ↦ not_isKFlat_one_of_two_le_codegree hhM
      (two_le_codegree_of_two_edges he₂ hl_hu.mem_edges_left
        (fun hEq ↦ hl_hu.notMem_left (hEq ▸ by simp)) (by simp) (by simp) hl_hu.mem_left hv₂₁) hfv₂1
    have hf₂_eq : f₂ = {u, v₁, v₂} := edge_eq_of_mem_three hl_hu.mem_edges_right hl_hu.mem_right
      ((mem_union.mp hv₁_un).resolve_left hv₁_not₁) ((mem_union.mp hv₂_un).resolve_left hv₂_not₁)
      huv₁ huv₂ hv₁₂
    exact huv₁₂_not (hf₂_eq ▸ hl_hu.mem_edges_right)
  · -- Case 2: `G.codegree {h, u} = 1` and `G.codegree {h', u} = 1`
    have hnv₁ := hneedy_partner h v₁ hhM hv₁L huv₁ he₁
    have hnv₂ := hneedy_partner h' v₂ hh'M hv₂L huv₂ he₂
    have hdv₁8 : G.degree v₁ ≤ 8 := by
      rcases (isNeedyVertex_iff.mp hnv₁).2 with _ | ⟨_, _⟩ <;> omega
    have hdv₂8 : G.degree v₂ ≤ 8 := by
      rcases (isNeedyVertex_iff.mp hnv₂).2 with _ | ⟨_, _⟩ <;> omega
    have hnfv₁ := not_isKFlat_one_of_codegree_one_notMem_bfR4' hhM huL huR4 huv₁ he₁ hcod_hu1 hdv₁8
    have hnfv₂ :=
      not_isKFlat_one_of_codegree_one_notMem_bfR4' hh'M huL huR4 huv₂ he₂ hcod_h'u1 hdv₂8
    have hdv₁2 : G.degree v₁ = 2 :=
      (isNeedyVertex_iff.mp hnv₁).2.resolve_right fun ⟨_, hf⟩ ↦ hnfv₁ hf
    have hdv₂2 : G.degree v₂ = 2 :=
      (isNeedyVertex_iff.mp hnv₂).2.resolve_right fun ⟨_, hf⟩ ↦ hnfv₂ hf
    by_cases hv₁₂ : v₁ = v₂
    · -- Case 2.1: `v₁ = v₂`
      subst v₂
      exact false_of_deg_five_case21 hsat hhM hh'M hh'h.symm huL hv₁L huv₁ hdu hdv₁2 hnfv₁
        he₁ he₂ hfl3 hlow_oth
    · -- Case 2.2: `v₁ ≠ v₂`
      have hcod_uv₁1 : G.codegree {u, v₁} = 1 := by
        have hpos := codegree_pos_of_edge u v₁ he₁ (by simp) (by simp)
        by_contra hne1
        rcases exists_other_edge_on_pair (G := G) (a := u) (b := v₁) {h, u, v₁} (by omega) with
          ⟨g, hgG, hg_ne₁, hug, hv₁g⟩
        have hg_ne₂ : g ≠ {h', u, v₂} := fun hEq ↦ by
          have hv₁_in : v₁ ∈ ({h', u, v₂} : Finset V) := hEq ▸ hv₁g
          have hh'v₁ : h' ≠ v₁ := fun h1 ↦ disjoint_left.mp hdisj hv₁L (h1 ▸ hh'M)
          simp [hh'v₁.symm, huv₁.symm, hv₁₂] at hv₁_in
        have hgL := hlow_oth g (mem_incEdges_iff.mpr ⟨hgG, hug⟩) hg_ne₁ hg_ne₂
        exact hnfv₁ (isKFlat_one_of_deg_two_ml_low hhM huL hv₁L he₁ hgG hv₁g hgL hg_ne₁.symm hdv₁2)
      rcases exists_h'z'z_edge_of_codegree_uz_one hsat hhM hh'M huL (by omega) huR4 hu_not_gR5
          hv₁L huv₁ huv₂ he₁ he₂ hcod_hu1 hdv₁2 hnfv₁ hcod_uv₁1 hlow_oth with
        ⟨_, _, hcod_h'v₂⟩
      have hv₂R4 := notMem_bfR4_of_adj huL huR4 (by omega)
        (mem_openNhbd_singleton_iff.mpr ⟨huv₂.symm, {h', u, v₂}, he₂, by simp, by simp⟩)
      have := codegree_lt_degree_of_notMem_bfR4 hh'M (by omega) hv₂R4
      omega

end DegreeFiveHelpful


end Papers.arxiv_2202_07149

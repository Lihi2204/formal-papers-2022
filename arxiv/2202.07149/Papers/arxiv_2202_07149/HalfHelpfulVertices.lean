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

public import Papers.arxiv_2202_07149.FinalGarbageBounds
public import Papers.arxiv_2202_07149.TwoFlatHelpful

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Half-Helpful `1`-Flat `4`- and `5`-Vertices Outside `𝐑`

Formalizes Lemma 6.15 of Section 6
(`arXiv:2202.07149`), establishing that every `1`-flat vertex of degree `4` or `5` in
`lowVertices G l \ bfR G l` is half-helpful, together with the `0`-flat exclusion helper
`one_le_mWeight_of_notMem_garbageR1` and the combined degree-`≥ 4` classification
`isHelpful_or_isHalfHelpful_of_four_le_degree` used in Cases 2 and 4 of Section 7.

## Main declarations

- `Papers.arxiv_2202_07149.one_le_mWeight_of_notMem_garbageR1`
- `Papers.arxiv_2202_07149.isHalfHelpful_of_oneFlat_four_or_five`
- `Papers.arxiv_2202_07149.isHelpful_or_isHalfHelpful_of_four_le_degree`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

-  (lines 1462–1479):
  `isHalfHelpful_of_oneFlat_four_or_five`.
- Section 7 Cases 2 and 4 (lines 1511, 1515):
  `one_le_mWeight_of_notMem_garbageR1`, `isHelpful_or_isHalfHelpful_of_four_le_degree`.

## Formalization Notes

Minor prose clarifications in the proof of Lemma 6.15 (`arXiv:2202.07149`):

- Line 1469: `{u, w, t}` is intended where `{h, w, t}` is written (`z = u` contradicts `u` being
  `1`-flat since `d(hz) ≥ 3`, while `z = w` makes `w` helpful by Lemma 6.9).
- Line 1475: excluding `w' = z` when avoiding a `C_3^{(3)}` on `{h, u, z}`, `{h, t', z'}`, and
  `{u, w', t'}` uses that `z ∈ openNhbd G {u}` is helpful (by `degree_ge_eight_isHelpful` when
  `8 ≤ d(z)` or Lemma 6.9 when `d(z) ≤ 7`, as `z ∉ bfR9' G l`), whereas `w'` is not helpful; the
  same helpfulness of `z` yields the final contradiction at the end of Case 1.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Combinatorial and Garbage-Exclusion Helpers -/

section Helpers

variable {V : Type*}

private lemma triple_132 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by
  ext x; simp; tauto

private lemma triple_213 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {b, a, c} := by
  ext x; simp; tauto

private lemma triple_231 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {b, c, a} := by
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

private lemma ne_of_triple_edge [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hc := G.edge_card _ he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [insert_idem] at hc; have h1 := card_insert_le a {c}; simp at h1; omega
  · subst h; rw [triple_132, insert_idem] at hc; have h1 := card_insert_le a {b}
    simp at h1; omega
  · subst h; rw [triple_231, insert_idem] at hc; have h1 := card_insert_le b {a}
    simp at h1; omega

private lemma edge_eq_of_mem_three [DecidableEq V] {G : UniformHypergraph 3 V} {e : Finset V}
    {a b c : V} (he : e ∈ G.edges) (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : e = {a, b, c} := by
  rcases exists_third_of_mem_edges he ha hb hab with ⟨w, _, _, rfl⟩
  rw [show c = w by simpa [hac.symm, hbc.symm] using hc]

private lemma two_inter_of_two_mem [DecidableEq V] {g s : Finset V} {a b : V}
    (ha1 : a ∈ g) (ha2 : a ∈ s) (hb1 : b ∈ g) (hb2 : b ∈ s) (hab : a ≠ b) : 2 ≤ #(g ∩ s) :=
  one_lt_card.mpr ⟨a, mem_inter.mpr ⟨ha1, ha2⟩, b, mem_inter.mpr ⟨hb1, hb2⟩, hab⟩

private lemma codegree_pos_of_edge [DecidableEq V] {G : UniformHypergraph 3 V} (a b : V)
    {e : Finset V} (he : e ∈ G.edges) (ha : a ∈ e) (hb : b ∈ e) : 1 ≤ G.codegree {a, b} := by
  rw [codegree_def]
  exact card_pos.mpr
    ⟨e, mem_filter.mpr ⟨he, insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩⟩⟩

private lemma exists_other_edge_on_pair [DecidableEq V] {G : UniformHypergraph 3 V} {a b : V}
    (e₀ : Finset V) (hcod : 2 ≤ G.codegree {a, b}) :
    ∃ g ∈ G.edges, g ≠ e₀ ∧ a ∈ g ∧ b ∈ g := by
  rw [codegree_def] at hcod
  rcases one_lt_card.mp (by omega : 1 < #(G.edges.filter ({a, b} ⊆ ·))) with ⟨g₁, hg₁, g₂, hg₂, hn⟩
  have ⟨g, hgf, hne⟩ : ∃ g ∈ G.edges.filter ({a, b} ⊆ ·), g ≠ e₀ :=
    if h1 : g₁ = e₀ then ⟨g₂, hg₂, fun h2 ↦ hn (h1.trans h2.symm)⟩ else ⟨g₁, hg₁, h1⟩
  rcases mem_filter.mp hgf with ⟨hgG, hsub⟩
  exact ⟨g, hgG, hne, hsub (by simp), hsub (by simp)⟩

private lemma eq_of_codegree_eq_one [DecidableEq V] {G : UniformHypergraph 3 V} {a b : V}
    {e₁ e₂ : Finset V} (hcod : G.codegree {a, b} = 1)
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (ha₂ : a ∈ e₂) (hb₂ : b ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  have := two_le_codegree_of_two_edges he₁ he₂ hne ha₁ hb₁ ha₂ hb₂; omega

private lemma edges_of_deg_two [DecidableEq V] {G : UniformHypergraph 3 V} {v : V}
    {e₁ e₂ : Finset V} (hd : G.degree v = 2) (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ := by
  have hinc : G.incEdges v = {e₁, e₂} := incEdges_eq_of_subset_card
    (fun p hp ↦ (mem_insert.mp hp).elim (· ▸ mem_incEdges_iff.mpr ⟨he₁, hv₁⟩)
      fun hp' ↦ (mem_singleton.mp hp') ▸ mem_incEdges_iff.mpr ⟨he₂, hv₂⟩)
    (by rw [card_pair h12, hd])
  simpa using (hinc ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩ : g ∈ ({e₁, e₂} : Finset (Finset V)))

private lemma edges_of_deg_three [DecidableEq V] {G : UniformHypergraph 3 V} {v : V}
    {e₁ e₂ e₃ : Finset V} (hd : G.degree v = 3)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    (he₃ : e₃ ∈ G.edges) (hv₃ : v ∈ e₃)
    {g : Finset V} (hg : g ∈ G.edges) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  have hinc : G.incEdges v = {e₁, e₂, e₃} := incEdges_eq_of_subset_card
    (fun p hp ↦ by
      rcases mem_insert.mp hp with rfl | hp'
      · exact mem_incEdges_iff.mpr ⟨he₁, hv₁⟩
      · rcases mem_insert.mp hp' with rfl | hp''
        · exact mem_incEdges_iff.mpr ⟨he₂, hv₂⟩
        · exact (mem_singleton.mp hp'') ▸ mem_incEdges_iff.mpr ⟨he₃, hv₃⟩)
    (by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hd])
  simpa using (hinc ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩ : g ∈ ({e₁, e₂, e₃} : Finset (Finset V)))

private lemma not_six_cycle [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {x y z a b c : V}
    (hp : List.Pairwise (· ≠ ·) [x, y, z, a, b, c])
    (he1 : ({x, y, a} : Finset V) ∈ G.edges)
    (he2 : ({y, z, b} : Finset V) ∈ G.edges)
    (he3 : ({z, x, c} : Finset V) ∈ G.edges) : False :=
  hsat.not_embeds (looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨x, y, z, a, b, c, hp,
    he1, he2, he3⟩)

private lemma bfR2'_subset_bfR9' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR2' G l ⊆ bfR9' G l :=
  (bfR2'_subset_bfR3' G l).trans <| (bfR3'_subset_bfR4' G l).trans <|
    (bfR4'_subset_bfR5' G l).trans <| (bfR5'_subset_bfR6' G l).trans <|
      (bfR6'_subset_bfR7' G l).trans <| (bfR7'_subset_bfR8' G l).trans (bfR8'_subset_bfR9' G l)

private lemma bfR4'_subset_bfR9' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4' G l ⊆ bfR9' G l :=
  (bfR4'_subset_bfR5' G l).trans <| (bfR5'_subset_bfR6' G l).trans <|
    (bfR6'_subset_bfR7' G l).trans <| (bfR7'_subset_bfR8' G l).trans (bfR8'_subset_bfR9' G l)

private lemma garbageR1_subset_bfR9' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    {l : ℕ} (hl : 9 ≤ l) : garbageR1 G l ⊆ bfR9' G l :=
  (garbageR1_subset_bfR1 G l).trans <| (bfR1_subset_bfR1' G hl).trans <|
    (bfR1'_subset_bfR2' G l).trans (bfR2'_subset_bfR9' G l)

private lemma notMem_bfR10_of_adj_notMem_bfR [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u p : V}
    (huL : u ∈ lowVertices G l) (huR : u ∉ bfR G l)
    (hp8 : G.degree p ≤ 8) (hadj : p ∈ openNhbd G {u}) :
    p ∉ garbageR10 G l ∧ p ∉ bfR9' G l := by
  have hp10 : p ∉ bfR10 G l :=
    notMem_of_adj_notMem_expandGarbage huL (bfR_def G l ▸ huR) hp8 hadj
  exact ⟨fun hm ↦ hp10 (garbageR10_subset_bfR10 G l hm),
    fun hm ↦ hp10 (bfR9'_subset_bfR10 G l hm)⟩

private lemma codegree_le_mWeight [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {h v : V} (hhM : h ∈ nonLowVertices G l) :
    G.codegree {h, v} ≤ mWeight G l v := by
  rw [mWeight_eq_sum_codegree]
  exact single_le_sum (f := fun x ↦ G.codegree {x, v}) (fun _ _ ↦ Nat.zero_le _) hhM

/-- Every vertex `u` of degree at most `8` outside `garbageR1 G l` has `1 ≤ mWeight G l u`
(in particular cannot be `0`-flat) whenever `hubSet G l` is a good hub set, `9 ≤ l`, and
`l ^ 3 ≤ |V|`. -/
theorem one_le_mWeight_of_notMem_garbageR1 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {u : V} (hu8 : G.degree u ≤ 8) (huR1 : u ∉ garbageR1 G l) :
    1 ≤ mWeight G l u := by
  by_contra hlt
  have hmw0 : mWeight G l u = 0 := by omega
  have hsubL : openNhbd G {u} ⊆ lowVertices G l := by
    intro x hx
    rcases mem_openNhbd_singleton_iff.mp hx with ⟨_, e, heG, hxe, hue⟩
    have hle : #(e ∩ nonLowVertices G l) ≤ mWeight G l u := by
      rw [mWeight_def]
      exact single_le_sum (f := fun e' ↦ #(e' ∩ nonLowVertices G l))
        (fun _ _ ↦ Nat.zero_le _) (mem_incEdges_iff.mpr ⟨heG, hue⟩)
    by_contra hxNotL
    have hxM : x ∈ nonLowVertices G l := by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ x, hxNotL⟩
    have hpos : 1 ≤ #(e ∩ nonLowVertices G l) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxe, hxM⟩⟩
    omega
  have huHub : u ∈ hubSet G l :=
    mem_hubSet_of_notMem_garbageR1 hhub hl hn hu8 huR1 (sdiff_subset.trans hsubL)
  have huH : u ∈ highVertices G l := (isGoodHubSet_iff.mp hhub).2.2.1 huHub
  have huM : u ∈ nonLowVertices G l := highVertices_subset_nonLowVertices G (by omega) hn huH
  have hdeg := mem_nonLowVertices_iff.mp huM
  omega

end Helpers

/-! ### 2. Donor-Edge Unpacking and Case Analysis for Lemma 6.15 -/

section OneFlatHalfHelpful

variable {V : Type*}

private noncomputable def donorEdges [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (v : V) : Finset (Finset V) := by
  classical
  exact (G.incEdges v).filter fun e ↦
    ∃ t ∈ e, ∃ w ∈ e, t ≠ v ∧ w ≠ v ∧ t ≠ w ∧ G.degree t = 2 ∧ IsKFlat G l 1 t ∧
      (w ∈ nonLowVertices G l ∨ (w ∈ lowVertices G l ∧ ¬ IsHelpful G l w))

private lemma card_donorEdges_eq_donorCount [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    #(donorEdges G l v) = donorCount G l v := by
  classical rw [donorEdges, donorCount_def]

private lemma mem_donorEdges_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} {e : Finset V} :
    e ∈ donorEdges G l v ↔
      e ∈ G.incEdges v ∧
        ∃ t ∈ e, ∃ w ∈ e, t ≠ v ∧ w ≠ v ∧ t ≠ w ∧ G.degree t = 2 ∧ IsKFlat G l 1 t ∧
          (w ∈ nonLowVertices G l ∨ (w ∈ lowVertices G l ∧ ¬ IsHelpful G l w)) := by
  classical rw [donorEdges, mem_filter]

private lemma mEdge_not_oneFlat_two_and_donorEdges_subset [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h u a : V} (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l)
    (hcod_hu : G.codegree {h, u} = 1) (he_u : ({h, u, a} : Finset V) ∈ G.edges)
    (huR4 : u ∉ bfR4' G l) :
    ¬ (G.degree a = 2 ∧ IsKFlat G l 1 a) ∧
      donorEdges G l u ⊆ (G.incEdges u).erase {h, u, a} := by
  have hne := ne_of_triple_edge he_u
  have hnot_a : ¬ (G.degree a = 2 ∧ IsKFlat G l 1 a) := by
    rintro ⟨hda, hfa⟩
    have hcod3 := codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' hsat hhM huL hne.2.2
      he_u hda hfa huR4
    omega
  refine ⟨hnot_a, fun e he ↦ ?_⟩
  rcases mem_donorEdges_iff.mp he with ⟨he_inc, t, hte, _, _, htu, _, _, hdt, hft, _⟩
  refine mem_erase.mpr ⟨fun hEq ↦ ?_, he_inc⟩
  rw [hEq] at hte
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp hft).1
  have hth : t ≠ h := fun hEq' ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) htL (hEq' ▸ hhM)
  have hta : t = a := by
    simp only [mem_insert, mem_singleton] at hte
    rcases hte with rfl | rfl | rfl
    · exact absurd rfl hth
    · exact absurd rfl htu
    · rfl
  exact hnot_a (hta ▸ ⟨hdt, hft⟩)

private lemma unpack_donorEdge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u a : V} (hhH : h ∈ highVertices G l) (hhM : h ∈ nonLowVertices G l)
    (huL : u ∈ lowVertices G l) (huR : u ∉ bfR G l)
    (hfu : IsKFlat G l 1 u) (hdu : G.degree u = 4 ∨ G.degree u = 5)
    (hcod_hu : G.codegree {h, u} = 1) (he_u : ({h, u, a} : Finset V) ∈ G.edges)
    (hother_edges : ∀ e' ∈ G.incEdges u, e' ≠ {h, u, a} → e' ⊆ lowVertices G l)
    {e : Finset V} (heD : e ∈ donorEdges G l u) :
    ∃ w t z : V,
      e = {u, w, t} ∧ ({u, w, t} : Finset V) ∈ G.edges ∧
      u ≠ w ∧ u ≠ t ∧ w ≠ t ∧
      w ∈ lowVertices G l ∧ ¬ IsHelpful G l w ∧ w ∉ bfR9' G l ∧
      G.degree t = 2 ∧ IsKFlat G l 1 t ∧ t ∉ bfR9' G l ∧ G.codegree {h, t} = 1 ∧
      z ∈ lowVertices G l ∧ z ≠ u ∧ z ≠ w ∧ ({h, t, z} : Finset V) ∈ G.edges ∧
      IsRichPair G l h z ∧ (a = z ∨ a = w) := by
  have huR9 : u ∉ bfR9' G l := fun hm ↦ huR (bfR9'_subset_bfR G l hm)
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hsubD := mEdge_not_oneFlat_two_and_donorEdges_subset hsat hhM huL hcod_hu he_u huR4
  have he_ne : e ≠ {h, u, a} := (mem_erase.mp (hsubD.2 heD)).1
  rcases mem_donorEdges_iff.mp heD with ⟨he_inc, t, hte, w, hwe, htu, hwu, htw, hdt, hft, hw_or⟩
  rcases mem_incEdges_iff.mp he_inc with ⟨heG, hue⟩
  have he_eq : e = {u, w, t} := edge_eq_of_mem_three heG hue hwe hte hwu.symm htu.symm htw.symm
  have he_low : e ⊆ lowVertices G l := hother_edges e he_inc he_ne
  have hwL : w ∈ lowVertices G l := he_low hwe
  have htL : t ∈ lowVertices G l := he_low hte
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hnhelp_w : ¬ IsHelpful G l w :=
    (hw_or.resolve_left (disjoint_left.mp hdisj hwL)).2
  have hdw7 : G.degree w ≤ 7 := by
    by_contra hgt; exact hnhelp_w (degree_ge_eight_isHelpful hwL (by omega))
  have he_uwt : ({u, w, t} : Finset V) ∈ G.edges := he_eq ▸ heG
  have htNu : t ∈ openNhbd G {u} :=
    mem_openNhbd_singleton_iff.mpr ⟨htu, {u, w, t}, he_uwt, by simp, by simp⟩
  -- unpack neighbor garbage exclusions for `t` and `w`
  rcases notMem_bfR10_of_adj_notMem_bfR huL huR (by omega) htNu with ⟨ht_notR10, htR9⟩
  have hwR9 : w ∉ bfR9' G l := (notMem_bfR10_of_adj_notMem_bfR huL huR (by omega)
    (mem_openNhbd_singleton_iff.mpr ⟨hwu, {u, w, t}, he_uwt, by simp, by simp⟩)).2
  -- unpack `t`'s unique `M`-neighbor `h_t` and prove `h_t = h` via `t ∉ garbageR10`
  rcases hft.exists_unique_nonLow_of_one with
    ⟨h_t, _, hh_tNt, _, hcod_ht, hother_t, e_t, he_t_inc, z, hzL, he_t_eq, _⟩
  have htR1 : t ∉ garbageR1 G l := fun hm ↦ htR9 (garbageR1_subset_bfR9' G hl hm)
  have hh_tHub : h_t ∈ hubSet G l :=
    mem_hubSet_of_notMem_garbageR1 hhub hl hn (by omega) htR1 hother_t
  have hh_tH : h_t ∈ highVertices G l := (isGoodHubSet_iff.mp hhub).2.2.1 hh_tHub
  have hne_hua := ne_of_triple_edge he_u
  have hhNu : h ∈ openNhbd G {u} :=
    mem_openNhbd_singleton_iff.mpr ⟨hne_hua.1, {h, u, a}, he_u, by simp, by simp⟩
  have hh_t_eq : h_t = h := by
    by_contra hne_h
    exact ht_notR10 (mem_garbageR10_iff.mpr ⟨htL, htR9, hdt, hft, u, huL, huR9, w, hwL, hwR9,
      hwu.symm, htu.symm, htw.symm, he_uwt, hdu, hfu, hfu.isUnsupported_of_le_one (le_refl 1),
      hnhelp_w, h_t, hh_tH, h, hhH, hne_h, hh_tNt, hhNu⟩)
  subst h_t
  have he_htz : ({h, t, z} : Finset V) ∈ G.edges := he_t_eq ▸ (mem_incEdges_iff.mp he_t_inc).1
  have hne_htz := ne_of_triple_edge he_htz
  have htR8 : t ∉ bfR8' G l := fun hm ↦ htR9 (bfR8'_subset_bfR9' G l hm)
  have hcod_hz : 3 ≤ G.codegree {h, z} :=
    codegree_ge_three_of_ml2_oneFlat hsat hhM hzL hne_htz.2.2.symm (edge_132 he_htz) hdt hft htR8
  have hrich_hz : IsRichPair G l h z := isRichPair_iff.mpr ⟨hhM, hzL, hcod_hz⟩
  have hzu : z ≠ u := fun hEq ↦ by rw [hEq] at hcod_hz; omega
  have hzw : z ≠ w := fun hEq ↦
    hnhelp_w (isHelpful_of_isRichPair hsat hl hn hwR9 (hEq ▸ hrich_hz))
  have hat : a ≠ t := fun hEq ↦ hsubD.1 (hEq ▸ ⟨hdt, hft⟩)
  have hhw : h ≠ w := fun hEq ↦ disjoint_left.mp hdisj hwL (hEq ▸ hhM)
  have ha_mem : a = z ∨ a = w := by
    by_contra hnot
    push Not at hnot
    refine not_six_cycle hsat (x := u) (y := t) (z := h) (a := w) (b := z) (c := a) ?_
      (edge_132 he_uwt) (edge_213 he_htz) he_u
    simp [List.pairwise_cons, htu.symm, hne_hua.1.symm, hwu.symm, hzu.symm, hne_hua.2.2,
      hne_htz.1.symm, htw, hne_htz.2.2, hat.symm, hhw, hne_htz.2.1, hne_hua.2.1,
      hzw.symm, hnot.2.symm, hnot.1.symm]
  exact ⟨w, t, z, he_eq, he_uwt, hwu.symm, htu.symm, htw.symm, hwL, hnhelp_w, hwR9, hdt, hft,
    htR9, hcod_ht, hzL, hzu, hzw, he_htz, hrich_hz, ha_mem⟩

private lemma isRichWithRecipient_and_isHelpful_of_case1 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u z : V} (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l)
    (huR : u ∉ bfR G l) (hfu : IsKFlat G l 1 u) (hdu : G.degree u = 4 ∨ G.degree u = 5)
    (hcod_hu : G.codegree {h, u} = 1) (he_huz : ({h, u, z} : Finset V) ∈ G.edges)
    (hrich_hz : IsRichPair G l h z) :
    1 ≤ richCount G l u ∧ IsHelpful G l z := by
  have hne := ne_of_triple_edge he_huz
  have hzL : z ∈ lowVertices G l := (isRichPair_iff.mp hrich_hz).2.1
  have hcod_hz3 : 3 ≤ G.codegree {h, z} := (isRichPair_iff.mp hrich_hz).2.2
  have hdz3 : 3 ≤ G.degree z := hcod_hz3.trans (codegree_pair_le_degree_right G h z)
  have hmw_z3 : 3 ≤ mWeight G l z := hcod_hz3.trans (codegree_le_mWeight hhM)
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hhelp_z : IsHelpful G l z := by
    by_cases hdz8 : 8 ≤ G.degree z
    · exact degree_ge_eight_isHelpful hzL hdz8
    · have hzNu : z ∈ openNhbd G {u} :=
        mem_openNhbd_singleton_iff.mpr ⟨hne.2.2.symm, {h, u, z}, he_huz, by simp, by simp⟩
      have hzR9 : z ∉ bfR9' G l :=
        (notMem_bfR10_of_adj_notMem_bfR huL huR (by omega) hzNu).2
      exact isHelpful_of_isRichPair hsat hl hn hzR9 hrich_hz
  have hnu : ¬ IsNeedyVertex G l u := fun hnv ↦ by
    rcases (isNeedyVertex_iff.mp hnv).2 with _ | ⟨_, _⟩ <;> omega
  have hnz : ¬ IsNeedyVertex G l z := fun hnv ↦ by
    rcases (isNeedyVertex_iff.mp hnv).2 with _ | ⟨_, hfz⟩
    · omega
    · have := (isKFlat_iff.mp hfz).2; omega
  have hnot_needy : ¬ IsNeedyEdge G l {h, u, z} := fun hne_edge ↦ by
    rcases isNeedyEdge_iff.mp hne_edge with ⟨v, hnv_rec⟩
    rcases isNeedyWithRecipient_iff.mp hnv_rec with ⟨_, h', hh'M, u', hu'L, hvL, _, heq, hnv, _⟩
    have hv_mem : v ∈ ({h, u, z} : Finset V) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · exact disjoint_left.mp hdisj hvL hhM
    · exact hnu hnv
    · exact hnz hnv
  have hnot_exc : ¬ IsExceptionalEdge G l {h, u, z} := fun hexc ↦ by
    rcases isExceptionalEdge_iff.mp hexc with ⟨v, hv_exc⟩
    rcases isExceptionalWithException_iff.mp hv_exc with
      ⟨_, h', hh'M, u', hu'L, hvL, _, heq, _, hcod2, _, _, _⟩
    have hh'_mem : h' ∈ ({h, u, z} : Finset V) := heq ▸ by simp
    have hh'_eq : h' = h := by
      simp only [mem_insert, mem_singleton] at hh'_mem
      rcases hh'_mem with rfl | rfl | rfl
      · rfl
      · exact absurd hh'M (disjoint_left.mp hdisj huL)
      · exact absurd hh'M (disjoint_left.mp hdisj hzL)
    subst h'
    have hv_mem : v ∈ ({h, u, z} : Finset V) := heq ▸ by simp
    simp only [mem_insert, mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · exact disjoint_left.mp hdisj hvL hh'M
    · omega
    · omega
  have hrich_rec : IsRichWithRecipient G l {h, u, z} u :=
    isRichWithRecipient_iff.mpr ⟨he_huz, hnot_needy, hnot_exc, h, hhM, z, hzL, huL,
      hne.2.2.symm, triple_132 h u z, by omega, hfu.isUnsupported_of_le_one (le_refl 1),
      fun hr ↦ by have := (isRichPair_iff.mp hr).2.2; omega, Or.inl hrich_hz⟩
  have hrc1 : 1 ≤ richCount G l u := by
    classical
    rw [richCount_def]
    exact card_pos.mpr ⟨{h, u, z},
      mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he_huz, by simp⟩, hrich_rec⟩⟩
  exact ⟨hrc1, hhelp_z⟩

private lemma false_of_ut_link_case1 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    {h u z t₀ w₀ : V} {f₁ f₂ : Finset V} {q : V}
    (hhM : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l) (hw₀L : w₀ ∈ lowVertices G l)
    (ht₀L : t₀ ∈ lowVertices G l) (hzL : z ∈ lowVertices G l) (hdt₀ : G.degree t₀ = 2)
    (hcod_hu : G.codegree {h, u} = 1) (he_huz : ({h, u, z} : Finset V) ∈ G.edges)
    (he_htz : ({h, t₀, z} : Finset V) ∈ G.edges) (he_uwt : ({u, w₀, t₀} : Finset V) ∈ G.edges)
    (hrich_hz : IsRichPair G l h z) (hhelp_z : IsHelpful G l z)
    (hD_eq : donorEdges G l u = (G.incEdges u).erase {h, u, z})
    (hlink : IsLink G u t₀ f₁ f₂ q) : False := by
  rcases isLink_iff.mp hlink with ⟨_, hf₁G, hf₂G, hu₁, hu₂, ht₀₂, ht₀₁, hinter⟩
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hne_t : ({h, t₀, z} : Finset V) ≠ {u, w₀, t₀} := fun hEq ↦ by
    have hm : h ∈ ({u, w₀, t₀} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact disjoint_left.mp hdisj huL hhM
    · exact disjoint_left.mp hdisj hw₀L hhM
    · exact disjoint_left.mp hdisj ht₀L hhM
  have hf₂_eq : f₂ = {h, t₀, z} :=
    (edges_of_deg_two hdt₀ hne_t he_htz (by simp) he_uwt (by simp) hf₂G ht₀₂).resolve_right
      fun hEq ↦ hu₂ (hEq ▸ by simp)
  have hq_inter : q ∈ f₁ ∩ f₂ := hinter ▸ mem_singleton_self q
  rcases mem_inter.mp hq_inter with ⟨hq₁, hq₂⟩
  have hqt₀ : q ≠ t₀ := fun hEq ↦ ht₀₁ (hEq ▸ hq₁)
  have hne_huz := ne_of_triple_edge he_huz
  have hqz : q = z := by
    rw [hf₂_eq] at hq₂
    simp only [mem_insert, mem_singleton] at hq₂
    rcases hq₂ with hqh | hqt | hqz'
    · exfalso
      have hf₁_eq : f₁ = {h, u, z} :=
        eq_of_codegree_eq_one hcod_hu hf₁G he_huz (hqh ▸ hq₁) hu₁ (by simp) (by simp)
      have hz_in : z ∈ f₁ ∩ f₂ :=
        mem_inter.mpr ⟨hf₁_eq ▸ by simp, hf₂_eq ▸ by simp⟩
      rw [hinter, mem_singleton] at hz_in
      exact hne_huz.2.1 (hqh.symm.trans hz_in.symm)
    · exact absurd hqt hqt₀
    · exact hqz'
  subst q
  have hh_not₁ : h ∉ f₁ := fun hh₁ ↦ by
    have hh_in : h ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hh₁, hf₂_eq ▸ by simp⟩
    rw [hinter, mem_singleton] at hh_in
    exact hne_huz.2.1 hh_in
  have hf₁_memD : f₁ ∈ donorEdges G l u := by
    rw [hD_eq]
    exact mem_erase.mpr ⟨fun hEq ↦ hh_not₁ (hEq ▸ by simp), mem_incEdges_iff.mpr ⟨hf₁G, hu₁⟩⟩
  rcases mem_donorEdges_iff.mp hf₁_memD with
    ⟨_, t'', ht''f, w'', hw''f, ht''u, hw''u, ht''w'', hdt'', _, hw''_or⟩
  have hf₁_eq : f₁ = {u, t'', w''} :=
    edge_eq_of_mem_three hf₁G hu₁ ht''f hw''f ht''u.symm hw''u.symm ht''w''
  have hz_mem : z ∈ ({u, t'', w''} : Finset V) := hf₁_eq ▸ hq₁
  simp only [mem_insert, mem_singleton] at hz_mem
  rcases hz_mem with rfl | rfl | rfl
  · exact hne_huz.2.2 rfl
  · have hdz3 : 3 ≤ G.degree z :=
      (isRichPair_iff.mp hrich_hz).2.2.trans (codegree_pair_le_degree_right G h z)
    omega
  · exact (hw''_or.resolve_left (disjoint_left.mp hdisj hzL)).2 hhelp_z

private lemma false_of_case1 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u w t z : V} {e₁ : Finset V}
    (hhH : h ∈ highVertices G l) (hhM : h ∈ nonLowVertices G l)
    (huL : u ∈ lowVertices G l) (huR : u ∉ bfR G l)
    (hfu : IsKFlat G l 1 u) (hdu : G.degree u = 4 ∨ G.degree u = 5)
    (hnot_hh : ¬ IsHalfHelpful G l u)
    (hcod_hu : G.codegree {h, u} = 1) (he_huz : ({h, u, z} : Finset V) ∈ G.edges)
    (hother_edges : ∀ e' ∈ G.incEdges u, e' ≠ {h, u, z} → e' ⊆ lowVertices G l)
    (he₁D : e₁ ∈ donorEdges G l u) (he₁_eq : e₁ = {u, w, t})
    (he_uwt : ({u, w, t} : Finset V) ∈ G.edges)
    (hut : u ≠ t) (hwL : w ∈ lowVertices G l)
    (hdt : G.degree t = 2) (hft : IsKFlat G l 1 t)
    (hzL : z ∈ lowVertices G l) (he_htz : ({h, t, z} : Finset V) ∈ G.edges)
    (hrich_hz : IsRichPair G l h z) : False := by
  have huR9 : u ∉ bfR9' G l := fun hm ↦ huR (bfR9'_subset_bfR G l hm)
  have huR4 : u ∉ bfR4' G l := fun hm ↦ huR9 (bfR4'_subset_bfR9' G l hm)
  have hsubD :=
    (mEdge_not_oneFlat_two_and_donorEdges_subset hsat hhM huL hcod_hu he_huz huR4).2
  rcases isRichWithRecipient_and_isHelpful_of_case1 hsat hl hn hhM huL huR hfu hdu hcod_hu
    he_huz hrich_hz with ⟨hrc1, hhelp_z⟩
  have hcard_erase : #((G.incEdges u).erase {h, u, z}) = G.degree u - 1 := by
    rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he_huz, by simp⟩), ← degree_def]
  have hdon_le : donorCount G l u ≤ G.degree u - 1 := by
    rw [← card_donorEdges_eq_donorCount, ← hcard_erase]
    exact card_le_card hsubD
  have hd4_don3 : G.degree u = 4 ∧ donorCount G l u = 3 := by
    by_contra hnot
    exact hnot_hh (isHalfHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
  have hD_eq : donorEdges G l u = (G.incEdges u).erase {h, u, z} :=
    eq_of_subset_of_card_le hsubD
      (by rw [hcard_erase, card_donorEdges_eq_donorCount, hd4_don3.1, hd4_don3.2])
  have hcard_er1 : 2 ≤ #((donorEdges G l u).erase e₁) := by
    rw [card_erase_of_mem he₁D, card_donorEdges_eq_donorCount, hd4_don3.2]
  rcases card_pos.mp (by omega : 0 < #((donorEdges G l u).erase e₁)) with ⟨e₂, he₂_er⟩
  rcases mem_erase.mp he₂_er with ⟨he₂_ne₁, he₂D⟩
  rcases unpack_donorEdge hsat hhub hl hn hhH hhM huL huR hfu hdu hcod_hu he_huz hother_edges
    he₂D with ⟨w', t', z', he₂_eq, he_uwt', _, hut', _, hw'L, hnhelp_w', _, hdt', hft', _, _,
      _, _, _, he_ht'z', _, hz'_mem⟩
  have hz'_eq : z = z' := hz'_mem.resolve_right fun hEq ↦ hnhelp_w' (hEq ▸ hhelp_z)
  subst z'
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp hft).1
  have ht'L : t' ∈ lowVertices G l := (isKFlat_iff.mp hft').1
  have htt' : t ≠ t' := by
    rintro rfl
    have hne_htz_uwt : ({h, t, z} : Finset V) ≠ {u, w, t} := fun hEq ↦ by
      have hm : h ∈ ({u, w, t} : Finset V) := hEq ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact disjoint_left.mp hdisj huL hhM
      · exact disjoint_left.mp hdisj hwL hhM
      · exact disjoint_left.mp hdisj htL hhM
    rcases edges_of_deg_two hdt hne_htz_uwt he_htz (by simp) he_uwt (by simp) he_uwt' (by simp)
      with hEq | hEq
    · have hm : h ∈ ({u, w', t} : Finset V) := hEq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact disjoint_left.mp hdisj huL hhM
      · exact disjoint_left.mp hdisj hw'L hhM
      · exact disjoint_left.mp hdisj htL hhM
    · exact he₂_ne₁ (he₂_eq.trans (hEq.trans he₁_eq.symm))
  have hne_htz := ne_of_triple_edge he_htz
  have hne_ht'z := ne_of_triple_edge he_ht'z'
  have hnot_utt' : ({u, t, t'} : Finset V) ∉ G.edges := fun hm ↦ by
    have hh_not : h ∉ ({u, t, t'} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun hEq ↦ disjoint_left.mp hdisj huL (hEq ▸ hhM), hne_htz.1, hne_ht'z.1⟩
    exact not_two_degree_two_neighbors_in_edge hsat hm hh_not (by simp) (by simp) htt'
      (mem_openNhbd_singleton_iff.mpr ⟨hne_htz.1.symm, {h, t, z}, he_htz, by simp, by simp⟩)
      (mem_openNhbd_singleton_iff.mpr ⟨hne_ht'z.1.symm, {h, t', z}, he_ht'z', by simp, by simp⟩)
      hdt hdt'
  rcases exists_isLink_of_notMem hsat hut hut' htt' hnot_utt' with
    ⟨f₁, f₂, q, hlink, _, _⟩ | ⟨f₁, f₂, q, hlink, _, _⟩ | ⟨f₁, f₂, q, hlink, hu₁, hu₂⟩
  · exact false_of_ut_link_case1 hhM huL hwL htL hzL hdt hcod_hu he_huz he_htz he_uwt
      hrich_hz hhelp_z hD_eq hlink
  · exact false_of_ut_link_case1 hhM huL hw'L ht'L hzL hdt' hcod_hu he_huz he_ht'z' he_uwt'
      hrich_hz hhelp_z hD_eq hlink
  · rcases isLink_iff.mp hlink with ⟨_, hf₁G, hf₂G, ht₁, _, ht'₂, _, hinter⟩
    have hne_t : ({h, t, z} : Finset V) ≠ {u, w, t} := fun hEq ↦ by
      have hm : h ∈ ({u, w, t} : Finset V) := hEq ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact disjoint_left.mp hdisj huL hhM
      · exact disjoint_left.mp hdisj hwL hhM
      · exact disjoint_left.mp hdisj htL hhM
    have hne_t' : ({h, t', z} : Finset V) ≠ {u, w', t'} := fun hEq ↦ by
      have hm : h ∈ ({u, w', t'} : Finset V) := hEq ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact disjoint_left.mp hdisj huL hhM
      · exact disjoint_left.mp hdisj hw'L hhM
      · exact disjoint_left.mp hdisj ht'L hhM
    have hf₁_eq : f₁ = {h, t, z} :=
      (edges_of_deg_two hdt hne_t he_htz (by simp) he_uwt (by simp) hf₁G ht₁).resolve_right
        fun hEq ↦ hu₁ (hEq ▸ by simp)
    have hf₂_eq : f₂ = {h, t', z} :=
      (edges_of_deg_two hdt' hne_t' he_ht'z' (by simp) he_uwt' (by simp) hf₂G ht'₂).resolve_right
        fun hEq ↦ hu₂ (hEq ▸ by simp)
    have hh_in : h ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hf₁_eq ▸ by simp, hf₂_eq ▸ by simp⟩
    have hz_in : z ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hf₁_eq ▸ by simp, hf₂_eq ▸ by simp⟩
    rw [hinter, mem_singleton] at hh_in hz_in
    exact hne_htz.2.1 (hh_in.trans hz_in.symm)

private lemma false_of_case2 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u w t z : V} (hhM : h ∈ nonLowVertices G l)
    (huL : u ∈ lowVertices G l) (huR : u ∉ bfR G l)
    (hfu : IsKFlat G l 1 u) (hdu : G.degree u = 4 ∨ G.degree u = 5)
    (he_huw : ({h, u, w} : Finset V) ∈ G.edges) (he_uwt : ({u, w, t} : Finset V) ∈ G.edges)
    (huw : u ≠ w) (hwt : w ≠ t)
    (hwL : w ∈ lowVertices G l) (hnhelp_w : ¬ IsHelpful G l w) (hwR9 : w ∉ bfR9' G l)
    (hdt : G.degree t = 2) (hft : IsKFlat G l 1 t) (hcod_ht : G.codegree {h, t} = 1)
    (hzu : z ≠ u) (hzw : z ≠ w) (he_htz : ({h, t, z} : Finset V) ∈ G.edges) : False := by
  have huR9 : u ∉ bfR9' G l := fun hm ↦ huR (bfR9'_subset_bfR G l hm)
  have huR2' : u ∉ bfR2' G l := fun hm ↦ huR9 (bfR2'_subset_bfR9' G l hm)
  have hcod_hw2 : 2 ≤ G.codegree {h, w} := by
    have hpos := codegree_pos_of_edge h w he_huw (by simp) (by simp)
    by_contra hlt
    have huR3 : u ∈ garbageR3 G l :=
      mem_garbageR3_iff.mpr ⟨by omega, huR2', hfu, h, hhM, w, hwL, huw, he_huw, by omega⟩
    exact huR9 <| (bfR3'_subset_bfR4' G l).trans (bfR4'_subset_bfR9' G l) <|
      bfR3_subset_bfR3' G l (garbageR3_subset_bfR3 G l huR3)
  rcases exists_other_edge_on_pair {h, u, w} hcod_hw2 with ⟨g, hgG, hg_ne, hhg, hwg⟩
  have hne_huw := ne_of_triple_edge he_huw
  have hne_htz := ne_of_triple_edge he_htz
  have hne_uwt := ne_of_triple_edge he_uwt
  rcases exists_third_of_mem_edges hgG hhg hwg hne_huw.2.1 with ⟨b, hbh, hbw, rfl⟩
  have hbu : b ≠ u := fun hEq ↦ hg_ne (by subst hEq; exact triple_132 h w b)
  have hbt : b ≠ t := fun hEq ↦ by
    subst hEq
    have hne_ht : ({h, w, b} : Finset V) ≠ {h, b, z} := fun hEq' ↦ by
      have hm : w ∈ ({h, b, z} : Finset V) := hEq' ▸ by simp
      simp [hne_huw.2.1.symm, hwt, hzw.symm] at hm
    have h2 := two_le_codegree_of_two_edges (u := h) (v := b) hgG he_htz hne_ht
      (by simp) (by simp) (by simp) (by simp)
    omega
  have hbz : b = z := by
    by_contra hne_bz
    refine not_six_cycle hsat (x := w) (y := t) (z := h) (a := u) (b := z) (c := b) ?_
      (edge_231 he_uwt) (edge_213 he_htz) hgG
    simp [List.pairwise_cons, hwt, hne_huw.2.1.symm, huw.symm, hzw.symm, hbw.symm,
      hne_htz.1.symm, hne_uwt.2.1.symm, hne_htz.2.2, hbt.symm, hne_huw.1, hne_htz.2.1,
      hbh.symm, hzu.symm, hbu.symm, Ne.symm hne_bz]
  subst b
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp hft).1
  have hne12 : ({h, u, w} : Finset V) ≠ {h, w, z} := hg_ne.symm
  have hne13 : ({h, u, w} : Finset V) ≠ {u, w, t} := fun hEq ↦ by
    have hm : h ∈ ({u, w, t} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact disjoint_left.mp hdisj huL hhM
    · exact disjoint_left.mp hdisj hwL hhM
    · exact disjoint_left.mp hdisj htL hhM
  have hne23 : ({h, w, z} : Finset V) ≠ {u, w, t} := fun hEq ↦ by
    have hm : h ∈ ({u, w, t} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact disjoint_left.mp hdisj huL hhM
    · exact disjoint_left.mp hdisj hwL hhM
    · exact disjoint_left.mp hdisj htL hhM
  have hdw3_ge : 3 ≤ G.degree w := by
    have hsub : ({{h, u, w}, {h, w, z}, {u, w, t}} : Finset (Finset V)) ⊆ G.incEdges w := by
      intro f hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact mem_incEdges_iff.mpr ⟨he_huw, by simp⟩
      · exact mem_incEdges_iff.mpr ⟨hgG, by simp⟩
      · exact mem_incEdges_iff.mpr ⟨he_uwt, by simp⟩
    have hc3 : #({{h, u, w}, {h, w, z}, {u, w, t}} : Finset (Finset V)) = 3 := by
      rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
    have hle := card_le_card hsub
    rw [degree_def]
    omega
  have hflat2_w : IsAtLeastKFlat G l 2 w :=
    isAtLeastKFlat_iff.mpr ⟨hwL, hcod_hw2.trans (codegree_le_mWeight hhM)⟩
  have hwR8 : w ∉ bfR8' G l := fun hm ↦ hwR9 (bfR8'_subset_bfR9' G l hm)
  have hdw3 : G.degree w = 3 := by
    by_cases hd6 : 6 ≤ G.degree w
    · exact absurd (isHelpful_of_isSupported_or_six_le hsat hl hn hwL hwR8 hdw3_ge (Or.inr hd6))
        hnhelp_w
    · by_cases hd5 : G.degree w = 5
      · exact absurd (isHelpful_of_atLeastTwoFlat_degree_five hsat hl hn hwL hwR9 hd5 hflat2_w)
          hnhelp_w
      · by_cases hd4 : G.degree w = 4
        · exact absurd (isHelpful_of_atLeastTwoFlat_degree_four hsat hl hn hwL hwR9 hd4 hflat2_w)
            hnhelp_w
        · omega
  have hne_t : ({h, t, z} : Finset V) ≠ {u, w, t} := fun hEq ↦ by
    have hm : h ∈ ({u, w, t} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact disjoint_left.mp hdisj huL hhM
    · exact disjoint_left.mp hdisj hwL hhM
    · exact disjoint_left.mp hdisj htL hhM
  have hhwt_mem : ({w, t, h} : Finset V) ∈ G.edges :=
    mem_edges_of_two_inter_incident hsat hwt hne_huw.2.1.symm hne_htz.1.symm
      (fun f hf hwf ↦ by
        rcases edges_of_deg_three hdw3 hne12 hne13 hne23 he_huw (by simp) hgG (by simp)
          he_uwt (by simp) hf hwf with rfl | rfl | rfl
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hne_huw.2.1
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hne_huw.2.1
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hwt)
      (fun f hf htf ↦ by
        rcases edges_of_deg_two hdt hne_t he_htz (by simp) he_uwt (by simp) hf htf with rfl | rfl
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hne_htz.1
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) hwt)
  rcases edges_of_deg_two hdt hne_t he_htz (by simp) he_uwt (by simp) hhwt_mem (by simp) with
    hEq | hEq
  · have hm : w ∈ ({h, t, z} : Finset V) := hEq ▸ by simp
    simp [hne_huw.2.1.symm, hwt, hzw.symm] at hm
  · have hm : h ∈ ({u, w, t} : Finset V) := hEq ▸ by simp
    simp [hne_huw.1, hne_huw.2.1, hne_htz.1] at hm

/-- Every `1`-flat vertex `u ∉ bfR G l` of degree `4` or `5` is half-helpful whenever `G` is
`C_3^{(3)}`-saturated, `hubSet G l` is a good hub set, `9 ≤ l`, and `l ^ 3 ≤ |V|`. -/
theorem isHalfHelpful_of_oneFlat_four_or_five [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {u : V} (huL : u ∈ lowVertices G l) (huR : u ∉ bfR G l)
    (hfu : IsKFlat G l 1 u) (hdu : G.degree u = 4 ∨ G.degree u = 5) :
    IsHalfHelpful G l u := by
  by_contra hnot_hh
  have hdon_pos : 1 ≤ donorCount G l u := by
    by_contra hzero
    exact hnot_hh (isHalfHelpful_iff_nat.mpr ⟨huL, by omega, by omega⟩)
  rcases card_pos.mp (by rwa [card_donorEdges_eq_donorCount] : 0 < #(donorEdges G l u)) with
    ⟨e₁, he₁D⟩
  rcases hfu.exists_unique_nonLow_of_one with
    ⟨h, hhM, _, _, hcod_hu, hother_u, e_u, he_u_inc, a, _, he_u_eq, hother_edges⟩
  have huR9 : u ∉ bfR9' G l := fun hm ↦ huR (bfR9'_subset_bfR G l hm)
  have huR1 : u ∉ garbageR1 G l := fun hm ↦ huR9 (garbageR1_subset_bfR9' G hl hm)
  have hhHub : h ∈ hubSet G l :=
    mem_hubSet_of_notMem_garbageR1 hhub hl hn (by omega) huR1 hother_u
  have hhH : h ∈ highVertices G l := (isGoodHubSet_iff.mp hhub).2.2.1 hhHub
  have he_hua : ({h, u, a} : Finset V) ∈ G.edges := he_u_eq ▸ (mem_incEdges_iff.mp he_u_inc).1
  have hother_hua : ∀ e' ∈ G.incEdges u, e' ≠ {h, u, a} → e' ⊆ lowVertices G l :=
    fun e' he' hne ↦ hother_edges e' he' (he_u_eq ▸ hne)
  rcases unpack_donorEdge hsat hhub hl hn hhH hhM huL huR hfu hdu hcod_hu he_hua hother_hua
    he₁D with ⟨w, t, z, he₁_eq, he_uwt, huw, hut, hwt, hwL, hnhelp_w, hwR9, hdt, hft, _,
      hcod_ht, hzL, hzu, hzw, he_htz, hrich_hz, ha_eq | ha_eq⟩
  · subst a
    exact false_of_case1 hsat hhub hl hn hhH hhM huL huR hfu hdu hnot_hh hcod_hu he_hua
      hother_hua he₁D he₁_eq he_uwt hut hwL hdt hft hzL he_htz hrich_hz
  · subst a
    exact false_of_case2 hsat hl hn hhM huL huR hfu hdu he_hua he_uwt huw hwt hwL hnhelp_w hwR9
      hdt hft hcod_ht hzu hzw he_htz

/-- Combined classification of degree-`≥ 4` low vertices outside `bfR G l`: every
`u ∈ lowVertices G l` with `u ∉ bfR G l` and `4 ≤ G.degree u` is either helpful or half-helpful
whenever `G` is `C_3^{(3)}`-saturated, `hubSet G l` is a good hub set, `9 ≤ l`, and
`l ^ 3 ≤ |V|`. -/
theorem isHelpful_or_isHalfHelpful_of_four_le_degree [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {u : V} (huL : u ∈ lowVertices G l) (huR : u ∉ bfR G l) (hdu : 4 ≤ G.degree u) :
    IsHelpful G l u ∨ IsHalfHelpful G l u := by
  have huR9 : u ∉ bfR9' G l := fun hm ↦ huR (bfR9'_subset_bfR G l hm)
  have huR8 : u ∉ bfR8' G l := fun hm ↦ huR9 (bfR8'_subset_bfR9' G l hm)
  by_cases hd6 : 6 ≤ G.degree u
  · exact Or.inl (isHelpful_of_isSupported_or_six_le hsat hl hn huL huR8 (by omega) (Or.inr hd6))
  · have huR1 : u ∉ garbageR1 G l := fun hm ↦ huR9 (garbageR1_subset_bfR9' G hl hm)
    have hmw1 : 1 ≤ mWeight G l u :=
      one_le_mWeight_of_notMem_garbageR1 hhub hl hn (by omega) huR1
    have hdu45 : G.degree u = 4 ∨ G.degree u = 5 := by omega
    by_cases hmw_eq1 : mWeight G l u = 1
    · exact Or.inr (isHalfHelpful_of_oneFlat_four_or_five hsat hhub hl hn huL huR
        (isKFlat_iff.mpr ⟨huL, hmw_eq1⟩) hdu45)
    · have hflat2 : IsAtLeastKFlat G l 2 u := isAtLeastKFlat_iff.mpr ⟨huL, by omega⟩
      rcases hdu45 with hd4 | hd5
      · exact Or.inl (isHelpful_of_atLeastTwoFlat_degree_four hsat hl hn huL huR9 hd4 hflat2)
      · exact Or.inl (isHelpful_of_atLeastTwoFlat_degree_five hsat hl hn huL huR9 hd5 hflat2)

end OneFlatHalfHelpful

end Papers.arxiv_2202_07149

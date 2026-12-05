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

/-!
# Garbage Bounds for `1`-Flat, `2`-Flat, and `3`-Flat `3`-Vertices

Establishes the Section 5 upper bounds on the garbage sets `garbageR6` (`R₆`) and `garbageR7`
(`R₇`) in a `C_3^{(3)}`-saturated `3`-uniform hypergraph `G`:

1. **Few `(M, 3, 3)` edges with a `1`-flat and a `2`-flat `3`-vertex**:
   `#(garbageR6 G l) ≤ 32 * l ^ 2` (`card_garbageR6_le`).
2. **Few unsupported `3`-flat `3`-vertices adjacent to two `1`-flat `3`-vertices**:
   `#(garbageR7 G l) * l ≤ 2 * Fintype.card V` (`card_garbageR7_mul_le`) and its real-valued
   division corollary `(#(garbageR7 G l) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (l : ℝ)`
   (`card_garbageR7_le_real`).

## Main declarations

- `Papers.arxiv_2202_07149.card_garbageR6_le`
- `Papers.arxiv_2202_07149.card_garbageR7_mul_le`
- `Papers.arxiv_2202_07149.card_garbageR7_le_real`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 5,  (lines 661–711):
  `card_garbageR6_le`.
- Section 5,  (lines 713–800):
  `card_garbageR7_mul_le`, `card_garbageR7_le_real`.

## Formalization Notes

In the proof of :
- Line 748 writes `e'_1, e'_3` and `g = {x, v_3, w}` for a distinct `u'`, whereas `e_1, e_3` and
  `g` for the same vertex `u` directly form a `C_3^{(3)}`.
- Line 762 writes `e_5 = {x, v_1, v_3}` as a typographical slip for `e_5 = {x, v_1, v_2}`, matching
  the subsequent core-vertex case analysis on `(x, v_1)`, `(x, v_2)`, and `(v_1, v_2)`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Shared `3`-Vertex and Low-Neighborhood Helpers -/

section SharedHelpers

variable {V : Type*}

private lemma ne_of_mem_low_mem_nonLow [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u h : V}
    (hu : u ∈ lowVertices G l) (hh : h ∈ nonLowVertices G l) : u ≠ h := fun hEq ↦
  disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hu (hEq ▸ hh)
private lemma eq_of_codegree_eq_one [DecidableEq V] {G : UniformHypergraph 3 V}
    {a b : V} {e₁ e₂ : Finset V} (hcod : G.codegree {a, b} = 1)
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (ha₂ : a ∈ e₂) (hb₂ : b ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  have := two_le_codegree_of_two_edges he₁ he₂ hne ha₁ hb₁ ha₂ hb₂; omega
private lemma triple_perm₁₃₂ [DecidableEq V] (a b c : V) :
    ({a, c, b} : Finset V) = {a, b, c} := by ext x; simp; tauto
private lemma triple_perm₂₁₃ [DecidableEq V] (a b c : V) :
    ({b, a, c} : Finset V) = {a, b, c} := by ext x; simp; tauto
private lemma triple_perm₂₃₁ [DecidableEq V] (a b c : V) :
    ({b, c, a} : Finset V) = {a, b, c} := by ext x; simp; tauto
private lemma triple_perm₃₁₂ [DecidableEq V] (a b c : V) :
    ({c, a, b} : Finset V) = {a, b, c} := by ext x; simp; tauto
private lemma ne_of_triple_edge [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hc := G.edge_card _ he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [insert_idem] at hc; have := card_insert_le a {c}; simp at this; omega
  · subst h; rw [triple_perm₁₃₂, insert_idem] at hc; have h1 := card_insert_le a {b}
    simp at h1; omega
  · subst h; rw [triple_perm₃₁₂, insert_idem] at hc; have h1 := card_insert_le b {a}
    simp at h1; omega

private lemma triple_ne_of_notMem [DecidableEq V] {a b c x : V} {e : Finset V}
    (h : x ∈ e) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : e ≠ {a, b, c} := fun hEq ↦ by
  have hm : x ∈ ({a, b, c} : Finset V) := hEq ▸ h; simp [ha, hb, hc] at hm

private lemma isLink_triples [DecidableEq V] {G : UniformHypergraph 3 V}
    {a b c p q : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haq : a ≠ q) (hbp : b ≠ p) (hpq : p ≠ q)
    (he₁ : ({a, c, p} : Finset V) ∈ G.edges) (he₂ : ({b, c, q} : Finset V) ∈ G.edges) :
    IsLink G a b {a, c, p} {b, c, q} c := by
  refine isLink_iff.mpr ⟨hab, he₁, he₂, by simp, by simp [hab, hac, haq], by simp,
    by simp [hab.symm, hbc, hbp], ?_⟩
  ext z; simp only [mem_inter, mem_singleton]
  refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun hz ↦ hz ▸ by simp⟩
  simp only [mem_insert, mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl | rfl
  · simp [hab, hac, haq] at hz2
  · rfl
  · simpa [hbp.symm, hpq] using hz2

private lemma exists_mem_sdiff_of_card_lt {A B : Finset V} (h : #B < #A) :
    ∃ x ∈ A, x ∉ B := by
  classical
  have h1 : #(A ∩ B) ≤ #B := card_le_card inter_subset_right
  have h2 := card_sdiff_add_card_inter A B
  rcases card_pos.mp (by omega : 0 < #(A \ B)) with ⟨x, hx⟩
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

private lemma mem_closedNhbd_of_edge [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {S e : Finset V} {x y : V} (he : e ∈ G.edges) (hx : x ∈ e) (hy : y ∈ e) (hyS : y ∈ S) :
    x ∈ closedNhbd G S :=
  mem_closedNhbd_iff.mpr (Or.inr ⟨e, he, hx, y, mem_inter.mpr ⟨hy, hyS⟩⟩)

private lemma exists_third_edge_of_degree_three [DecidableEq V] {G : UniformHypergraph 3 V}
    {v : V} (hd : G.degree v = 3) {e₁ e₂ : Finset V}
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂) (hne : e₁ ≠ e₂) :
    ∃ e₃ ∈ G.edges, v ∈ e₃ ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧
      ∀ g ∈ G.edges, v ∈ g → g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ G.incEdges v := by
    intro g hg; simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl <;> exact mem_incEdges_iff.mpr ⟨‹_›, ‹_›⟩
  have hdiff : #(G.incEdges v \ {e₁, e₂}) = 1 := by
    rw [card_sdiff_of_subset hsub, ← degree_def, hd, card_pair hne]
  rcases card_eq_one.mp hdiff with ⟨e₃, he₃Eq⟩
  rcases mem_sdiff.mp (he₃Eq ▸ mem_singleton_self e₃) with ⟨he₃inc, he₃not⟩
  rcases mem_incEdges_iff.mp he₃inc with ⟨he₃G, hv₃⟩
  simp only [mem_insert, mem_singleton, not_or] at he₃not
  refine ⟨e₃, he₃G, hv₃, he₃not.1, he₃not.2, fun g hg hvg ↦ ?_⟩
  by_cases hg1 : g = e₁
  · exact Or.inl hg1
  · by_cases hg2 : g = e₂
    · exact Or.inr (Or.inl hg2)
    · exact Or.inr (Or.inr (mem_singleton.mp (he₃Eq ▸ mem_sdiff.mpr
        ⟨mem_incEdges_iff.mpr ⟨hg, hvg⟩, by simp [hg1, hg2]⟩)))

private lemma edges_of_degree_three_known [DecidableEq V] {G : UniformHypergraph 3 V}
    {v : V} (hd : G.degree v = 3) {e₁ e₂ e₃ : Finset V}
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂)
    (he₃ : e₃ ∈ G.edges) (hv₃ : v ∈ e₃) (h12 : e₁ ≠ e₂) (h31 : e₃ ≠ e₁) (h32 : e₃ ≠ e₂) :
    ∀ g ∈ G.edges, v ∈ g → g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  rcases exists_third_edge_of_degree_three hd he₁ hv₁ he₂ hv₂ h12 with ⟨e', _, _, _, _, hall⟩
  have : e' = e₃ := by
    rcases hall e₃ he₃ hv₃ with h | h | h
    · exact absurd h h31
    · exact absurd h h32
    · exact h.symm
  subst this; exact hall

private def twoStepLowNhbd [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (w : V) : Finset V :=
  closedNhbd G (insert w (openNhbd G {w} ∩ lowVertices G l))

private lemma card_twoStepLowNhbd_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {w : V}
    (hw : w ∈ lowVertices G l) (hl : 1 ≤ l) : #(twoStepLowNhbd G l w) ≤ 4 * l ^ 2 := by
  let A := insert w (openNhbd G {w} ∩ lowVertices G l)
  have hdw := mem_lowVertices_iff.mp hw
  have hA_card : #A ≤ 2 * l - 1 := by
    have h1 : #(openNhbd G {w} ∩ lowVertices G l) ≤ #(openNhbd G {w}) :=
      card_le_card inter_subset_left
    have h2 := card_openNhbd_singleton_le G w
    have h3 := card_insert_le w (openNhbd G {w} ∩ lowVertices G l)
    dsimp only [A]; omega
  have hA_low : ∀ x ∈ A, G.degree x ≤ l - 1 := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx'
    · omega
    · have := mem_lowVertices_iff.mp (mem_inter.mp hx').2; omega
  have hstep1 : #A + #A * (2 * (l - 1)) = #A * (2 * l - 1) := by
    have hrew : 2 * l - 1 = 1 + 2 * (l - 1) := by omega
    rw [hrew, Nat.mul_add, Nat.mul_one]
  calc #(twoStepLowNhbd G l w)
      ≤ #A + ∑ x ∈ A, 2 * G.degree x := card_closedNhbd_le G A
    _ ≤ #A + ∑ _x ∈ A, 2 * (l - 1) :=
        Nat.add_le_add_left (sum_le_sum fun x hx ↦ Nat.mul_le_mul_left 2 (hA_low x hx)) _
    _ = #A * (2 * l - 1) := by rw [sum_const, smul_eq_mul, hstep1]
    _ ≤ (2 * l - 1) * (2 * l - 1) := Nat.mul_le_mul_right _ hA_card
    _ ≤ (2 * l) * (2 * l) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = 4 * l ^ 2 := by ring

end SharedHelpers

/-! ### 2. Bound on `garbageR6` (`R₆`) -/

section GarbageR6Bound

variable {V : Type*}

private noncomputable def r6HubFiber [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (h : V) : Finset V := by
  classical
  exact (garbageR6 G l).filter fun u ↦
    ∃ v : V, u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.degree v = 3 ∧ IsKFlat G l 1 v

private lemma mem_r6HubFiber_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u : V} :
    u ∈ r6HubFiber G l h ↔ u ∈ garbageR6 G l ∧
      ∃ v : V, u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.degree v = 3 ∧ IsKFlat G l 1 v := by
  classical rw [r6HubFiber, mem_filter]

private lemma garbageR6_subset_biUnion_hubSet [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    garbageR6 G l ⊆ (hubSet G l).biUnion (r6HubFiber G l) := by
  intro u hu
  rcases mem_garbageR6_iff.mp hu with ⟨huL, huNotR5', _, _, h, hhM, v, huv, he, hdv, hfv⟩
  have hadj : v ∈ openNhbd G {u} :=
    mem_openNhbd_singleton_iff.mpr ⟨huv.symm, _, he, by simp, by simp⟩
  have hvNotR5 : v ∉ bfR5 G l := by
    rw [bfR5'_def] at huNotR5'
    exact notMem_of_adj_notMem_expandGarbage huL huNotR5' (by omega) hadj
  have hvNotR1 : v ∉ garbageR1 G l := fun hvR1 ↦ hvNotR5 ((bfR4'_subset_bfR5 G l)
    ((bfR3'_subset_bfR4' G l) ((bfR2'_subset_bfR3' G l) ((bfR1'_subset_bfR2' G l)
      ((bfR1_subset_bfR1' G hl) ((garbageR1_subset_bfR1 G l) hvR1))))))
  rcases hfv.exists_unique_nonLow_of_one with ⟨h₀, _, _, huniq, _, hother, _⟩
  have hhv : h ≠ v := (ne_of_mem_low_mem_nonLow (isKFlat_iff.mp hfv).1 hhM).symm
  have hh_eq := huniq h hhM (mem_openNhbd_singleton_iff.mpr ⟨hhv, _, he, by simp, by simp⟩)
  subst hh_eq
  exact mem_biUnion.mpr ⟨h, mem_hubSet_of_notMem_garbageR1 hhub hl hn (by omega) hvNotR1 hother,
    mem_r6HubFiber_iff.mpr ⟨hu, v, huv, he, hdv, hfv⟩⟩

private lemma r6HubFiber_twoFlat_props [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u v : V}
    (hhM : h ∈ nonLowVertices G l) (hu : u ∈ garbageR6 G l) (huv : u ≠ v)
    (he : ({h, u, v} : Finset V) ∈ G.edges) (hdv : G.degree v = 3) (hfv : IsKFlat G l 1 v) :
    G.codegree {h, v} = 1 ∧ (∀ g ∈ G.edges, v ∈ g → g ≠ {h, u, v} → g ⊆ lowVertices G l) ∧
      openNhbd G {u} \ {h} ⊆ lowVertices G l ∧ #(openNhbd G {u} \ {h}) ≤ 4 ∧
      ∃ a ∈ lowVertices G l, a ≠ u ∧ a ≠ v ∧ ({h, u, a} : Finset V) ∈ G.edges := by
  rcases mem_garbageR6_iff.mp hu with ⟨huL, huNotR5', hdu, hfu, _⟩
  have hvNotR5 : v ∉ bfR5 G l := by
    rw [bfR5'_def] at huNotR5'
    exact notMem_of_adj_notMem_expandGarbage huL huNotR5' (by omega)
      (mem_openNhbd_singleton_iff.mpr ⟨huv.symm, _, he, by simp, by simp⟩)
  have hvNotR3 : v ∉ bfR3 G l := fun hv3 ↦
    hvNotR5 ((bfR4'_subset_bfR5 G l) ((bfR3'_subset_bfR4' G l) ((bfR3_subset_bfR3' G l) hv3)))
  rcases hfv.exists_unique_nonLow_of_one with
    ⟨h₀, _, _, huniq, hcod_hv, _, e₀, _, _, _, _, hother_edges⟩
  have hhv : h ≠ v := (ne_of_mem_low_mem_nonLow (isKFlat_iff.mp hfv).1 hhM).symm
  have hhu : h ≠ u := (ne_of_mem_low_mem_nonLow huL hhM).symm
  have hh_eq := huniq h hhM (mem_openNhbd_singleton_iff.mpr ⟨hhv, _, he, by simp, by simp⟩)
  subst hh_eq
  have he_eq_e₀ : ({h, u, v} : Finset V) = e₀ := by
    by_contra hne
    exact ne_of_mem_low_mem_nonLow
      (hother_edges _ (mem_incEdges_iff.mpr ⟨he, by simp⟩) hne (by simp)) hhM rfl
  have hv_other : ∀ g ∈ G.edges, v ∈ g → g ≠ {h, u, v} → g ⊆ lowVertices G l := fun g hg hvg hne ↦
    hother_edges g (mem_incEdges_iff.mpr ⟨hg, hvg⟩) (he_eq_e₀ ▸ hne)
  have hcod_hu_ne_one : G.codegree {h, u} ≠ 1 := fun hcod1 ↦
    hvNotR3 ((garbageR3_subset_bfR3 G l) (mem_garbageR3_iff.mpr
      ⟨by omega, fun h2' ↦ hvNotR3 ((bfR2'_subset_bfR3 G l) h2'), hfv, h, hhM, u, huL, huv.symm,
       by rwa [triple_perm₁₃₂], hcod1⟩))
  have hcod_hu_pos : 1 ≤ G.codegree {h, u} := by
    rw [codegree_def]
    exact card_pos.mpr ⟨{h, u, v}, mem_filter.mpr ⟨he, by simp [insert_subset_iff]⟩⟩
  have hmw : ∑ h' ∈ nonLowVertices G l, G.codegree {h', u} = 2 := by
    rw [← mWeight_eq_sum_codegree]; exact (isKFlat_iff.mp hfu).2
  have hcod_hu_le2 : G.codegree {h, u} ≤ 2 := by
    have := single_le_sum (f := fun h' ↦ G.codegree {h', u}) (fun _ _ ↦ Nat.zero_le _) hhM; omega
  have hcod_hu : G.codegree {h, u} = 2 := by omega
  have hu_nhbd_low : openNhbd G {u} \ {h} ⊆ lowVertices G l := by
    intro x hx; rcases mem_sdiff.mp hx with ⟨hxN, hxh⟩
    by_contra hxNotL
    have hxM : x ∈ nonLowVertices G l := by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ x, hxNotL⟩
    rcases mem_openNhbd_singleton_iff.mp hxN with ⟨_, g, hg, hxg, hug⟩
    have hpos : 0 < G.codegree {x, u} := by
      rw [codegree_def]
      exact card_pos.mpr ⟨g, mem_filter.mpr ⟨hg, insert_subset_iff.mpr
        ⟨hxg, singleton_subset_iff.mpr hug⟩⟩⟩
    have := add_le_sum (f := fun y ↦ G.codegree {y, u}) (fun _ _ ↦ Nat.zero_le _) hhM hxM
      (by simpa [eq_comm] using hxh)
    omega
  have hdiff_filt : #(((G.incEdges u).filter (h ∈ ·)) \ {{h, u, v}}) = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he, by simp⟩, by simp⟩)),
      ← codegree_pair_eq_card_filter_incEdges, hcod_hu, card_singleton]
  rcases card_eq_one.mp hdiff_filt with ⟨e₂, he₂Eq⟩
  rcases mem_sdiff.mp (he₂Eq ▸ mem_singleton_self e₂) with ⟨he₂f, he₂ne⟩
  rcases mem_filter.mp he₂f with ⟨he₂inc, hhe₂⟩
  rcases mem_incEdges_iff.mp he₂inc with ⟨he₂G, hue₂⟩
  rcases exists_third_of_mem_edges he₂G hhe₂ hue₂ hhu with ⟨a, hah, hau, rfl⟩
  have hav : a ≠ v := fun hEq ↦ by simp [hEq] at he₂ne
  have haL : a ∈ lowVertices G l := hu_nhbd_low (mem_sdiff.mpr
    ⟨mem_openNhbd_singleton_iff.mpr ⟨hau, _, he₂G, by simp, by simp⟩, by simp [hah]⟩)
  have hcard_nhbd_le4 : #(openNhbd G {u} \ {h}) ≤ 4 := by
    rcases exists_third_edge_of_degree_three hdu he (by simp) he₂G (by simp)
        (fun hEq ↦ by simp [hEq] at he₂ne) with ⟨e₃, he₃G, hue₃, _, _, hu_all⟩
    have hsub4 : openNhbd G {u} \ {h} ⊆ {v, a} ∪ e₃.erase u := by
      intro x hx; rcases mem_sdiff.mp hx with ⟨hxN, hxh⟩
      rcases mem_openNhbd_singleton_iff.mp hxN with ⟨hxu, g, hg, hxg, hug⟩
      simp only [mem_singleton] at hxh
      rcases hu_all g hg hug with rfl | rfl | rfl
      · simp only [mem_insert, mem_singleton] at hxg; rcases hxg with rfl | rfl | rfl
        exacts [absurd rfl hxh, absurd rfl hxu, by simp]
      · simp only [mem_insert, mem_singleton] at hxg; rcases hxg with rfl | rfl | rfl
        exacts [absurd rfl hxh, absurd rfl hxu, by simp]
      · exact mem_union_right _ (mem_erase.mpr ⟨hxu, hxg⟩)
    have h1 : #{v, a} = 2 := card_pair hav.symm
    have h2 : #(e₃.erase u) = 2 := by rw [card_erase_of_mem hue₃, G.edge_card e₃ he₃G]
    exact (card_le_card hsub4).trans ((card_union_le _ _).trans (by omega))
  exact ⟨hcod_hv, hv_other, hu_nhbd_low, hcard_nhbd_le4, a, haL, hau, hav, he₂G⟩

private noncomputable def r6BadFiber [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (h : V) : Finset V := by
  classical exact (r6HubFiber G l h).filter (IsBadPair G h ·)
private noncomputable def r6GoodFiber [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (h : V) : Finset V := by
  classical exact (r6HubFiber G l h).filter (IsGoodPair G h ·)
private lemma mem_r6BadFiber_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u : V} :
    u ∈ r6BadFiber G l h ↔ u ∈ r6HubFiber G l h ∧ IsBadPair G h u := by
  classical rw [r6BadFiber, mem_filter]
private lemma mem_r6GoodFiber_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u : V} :
    u ∈ r6GoodFiber G l h ↔ u ∈ r6HubFiber G l h ∧ IsGoodPair G h u := by
  classical rw [r6GoodFiber, mem_filter]

private lemma card_r6BadFiber_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhM : h ∈ nonLowVertices G l) (hl : 9 ≤ l) :
    #(r6BadFiber G l h) ≤ 8 * l := by
  let Fbad := r6BadFiber G l h; by_contra hgt
  have hgt' : 8 * l < #Fbad := by dsimp only [Fbad]; omega
  rcases card_pos.mp (by omega : 0 < #Fbad) with ⟨u₀, hu₀⟩
  rcases mem_r6BadFiber_iff.mp hu₀ with ⟨hu₀F, hbad₀⟩
  rcases mem_r6HubFiber_iff.mp hu₀F with ⟨hu₀R6, v₀, huv₀, he₀, hdv₀, hfv₀⟩
  rcases r6HubFiber_twoFlat_props hhM hu₀R6 huv₀ he₀ hdv₀ hfv₀ with
    ⟨_, _, hu₀_low_nhbd, hu₀_card4, _⟩
  let A₀ := openNhbd G {u₀} \ {h}
  let B₀ := insert u₀ (A₀ ∪ openNhbd G A₀)
  have hB₀_card : #B₀ ≤ 8 * l := by
    have hopen : #(openNhbd G A₀) ≤ 4 * (2 * (l - 1)) := by
      calc #(openNhbd G A₀) ≤ ∑ x ∈ A₀, 2 * G.degree x := card_openNhbd_le G A₀
        _ ≤ ∑ _x ∈ A₀, 2 * (l - 1) := sum_le_sum fun x hx ↦ by
            have := mem_lowVertices_iff.mp (hu₀_low_nhbd hx); omega
        _ = #A₀ * (2 * (l - 1)) := by rw [sum_const, smul_eq_mul]
        _ ≤ 4 * (2 * (l - 1)) := Nat.mul_le_mul_right _ hu₀_card4
    have h1 : #B₀ ≤ #(A₀ ∪ openNhbd G A₀) + 1 := card_insert_le u₀ (A₀ ∪ openNhbd G A₀)
    have h2 := card_union_le A₀ (openNhbd G A₀); have hA4 : #A₀ ≤ 4 := hu₀_card4; omega
  rcases exists_mem_sdiff_of_card_lt (by omega : #B₀ < #Fbad) with ⟨u', hu'Fbad, hu'NotB₀⟩
  rcases mem_r6BadFiber_iff.mp hu'Fbad with ⟨_, hbad'⟩
  have hu'u₀ : u' ≠ u₀ := fun hEq ↦ hu'NotB₀ (by simp [B₀, hEq])
  have hnot_edge : ({h, u₀, u'} : Finset V) ∉ G.edges := fun hmem ↦ hu'NotB₀ (by
    have hu'A₀ : u' ∈ A₀ := mem_sdiff.mpr ⟨mem_openNhbd_singleton_iff.mpr
      ⟨hu'u₀, _, hmem, by simp, by simp⟩, by simp [hbad'.ne.symm]⟩
    simp [B₀, hu'A₀])
  rcases exists_isLink_of_notMem hsat hbad₀.ne hbad'.ne hu'u₀.symm hnot_edge with
    ⟨f₁, f₂, q, hlink, _, _⟩ | ⟨f₁, f₂, q, hlink, _, _⟩ | ⟨f₁, f₂, q, hlink, hh1, _⟩
  · exact (isBadPair_iff.mp hbad₀).2 (isGoodPair_iff.mpr ⟨f₁, f₂, q, hlink⟩)
  · exact (isBadPair_iff.mp hbad').2 (isGoodPair_iff.mpr ⟨f₁, f₂, q, hlink⟩)
  · have hqf₁ : q ∈ f₁ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self q)).1
    have hqf₂ : q ∈ f₂ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self q)).2
    have hqh : q ≠ h := fun hEq ↦ hh1 (hEq ▸ hqf₁)
    have hqA₀ : q ∈ A₀ := mem_sdiff.mpr ⟨mem_openNhbd_singleton_iff.mpr
      ⟨fun hEq ↦ hlink.notMem_right (hEq ▸ hqf₂), f₁, hlink.mem_edges_left, hqf₁, hlink.mem_left⟩,
      by simp [hqh]⟩
    by_cases hu'A₀ : u' ∈ A₀
    · exact hu'NotB₀ (by simp [B₀, hu'A₀])
    · exact hu'NotB₀ (by simp [B₀, mem_openNhbd_iff.mpr
        ⟨hu'A₀, f₂, hlink.mem_edges_right, hlink.mem_right, q, mem_inter.mpr ⟨hqf₂, hqA₀⟩⟩])

private structure R6GoodConfig [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (h u : V) where
  v : V
  a : V
  b : V
  s : V
  s' : V
  pairwise_ne : List.Pairwise (· ≠ ·) [h, u, v, a, b, s, s']
  u_low : u ∈ lowVertices G l
  v_low : v ∈ lowVertices G l
  a_low : a ∈ lowVertices G l
  b_low : b ∈ lowVertices G l
  s_low : s ∈ lowVertices G l
  s'_low : s' ∈ lowVertices G l
  v_flat : IsKFlat G l 1 v
  cod_hv : G.codegree {h, v} = 1
  edge_huv : ({h, u, v} : Finset V) ∈ G.edges
  edge_hua : ({h, u, a} : Finset V) ∈ G.edges
  edge_hab : ({h, a, b} : Finset V) ∈ G.edges
  edge_uvb : ({u, v, b} : Finset V) ∈ G.edges
  edge_vss' : ({v, s, s'} : Finset V) ∈ G.edges
  u_edges : ∀ g ∈ G.edges, u ∈ g → g = {h, u, v} ∨ g = {h, u, a} ∨ g = {u, v, b}
  v_edges : ∀ g ∈ G.edges, v ∈ g → g = {h, u, v} ∨ g = {u, v, b} ∨ g = {v, s, s'}
  bad_uv : IsBadPair G u v

private def R6GoodConfig.verts [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u : V} (C : R6GoodConfig G l h u) : Finset V :=
  {u, C.v, C.a, C.b, C.s, C.s'}

private lemma nonempty_r6GoodConfig [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhM : h ∈ nonLowVertices G l)
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (huF : u ∈ r6HubFiber G l h) (hgood : IsGoodPair G h u) :
    Nonempty (R6GoodConfig G l h u) := by
  rcases mem_r6HubFiber_iff.mp huF with ⟨huR6, v, huv, he_huv, hdv, hfv⟩
  rcases mem_garbageR6_iff.mp huR6 with ⟨huL, _, hdu, _, _⟩
  rcases r6HubFiber_twoFlat_props hhM huR6 huv he_huv hdv hfv with
    ⟨hcod_hv, hv_other_low, hu_nhbd_low, _, a, haL, hau, hav, he_hua⟩
  have hhu : h ≠ u := (ne_of_mem_low_mem_nonLow huL hhM).symm
  have hhv : h ≠ v := (ne_of_mem_low_mem_nonLow (isKFlat_iff.mp hfv).1 hhM).symm
  have hha : h ≠ a := (ne_of_mem_low_mem_nonLow haL hhM).symm
  rcases isGoodPair_iff.mp hgood.symm with ⟨f₁, f₂, b, hlink⟩
  rcases hlink.five_vertices with ⟨w₁, w₃, hp5, hf₁_eq, hf₂_eq⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hp5
  rcases hp5 with ⟨⟨_, hub, _, _⟩, ⟨hhb, _, _⟩, ⟨hbw₁, _⟩, _⟩
  have hv_mem := hlink.mem_union_of_not_embeds hsat.not_embeds
    (show ({u, h, v} : Finset V) ∈ G.edges by rwa [triple_perm₂₁₃])
  have ha_mem := hlink.mem_union_of_not_embeds hsat.not_embeds
    (show ({u, h, a} : Finset V) ∈ G.edges by rwa [triple_perm₂₁₃])
  have hv_not_f₂ : v ∉ f₂ := fun hvf₂ ↦ hlink.notMem_right
    (eq_of_codegree_eq_one hcod_hv hlink.mem_edges_right he_huv hlink.mem_right hvf₂
      (by simp) (by simp) ▸ by simp)
  have hvw₁ : v = w₁ := by
    have hvf₁ := (mem_union.mp hv_mem).resolve_right hv_not_f₂
    rw [hf₁_eq] at hvf₁; simp only [mem_insert, mem_singleton] at hvf₁
    rcases hvf₁ with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact absurd (hf₂_eq ▸ by simp) hv_not_f₂
    · rfl
  subst hvw₁
  have he_hua_ne : ({h, u, a} : Finset V) ≠ {h, u, v} :=
    triple_ne_of_notMem (by simp) hha.symm hau hav
  have ha_ne_b : a ≠ b := by
    rintro rfl
    have he_uva : ({u, v, a} : Finset V) ∈ G.edges := by
      rw [triple_perm₁₃₂]; exact hf₁_eq ▸ hlink.mem_edges_left
    have hu_all3 := edges_of_degree_three_known hdu he_huv (by simp) he_hua (by simp)
      he_uva (by simp) he_hua_ne.symm (triple_ne_of_notMem (by simp) hhu hhv hha).symm
      (triple_ne_of_notMem (by simp) hhu hhv hha).symm
    have hhva_not : ({h, v, a} : Finset V) ∉ G.edges := fun hm ↦ by
      have hu_in : u ∈ ({h, v, a} : Finset V) :=
        eq_of_codegree_eq_one hcod_hv hm he_huv (by simp) (by simp) (by simp) (by simp) ▸ by simp
      simp [hhu.symm, huv, hau.symm] at hu_in
    have hno_edge_u : ∀ z₁ z₂ z₃ : V, ({z₁, z₂, z₃} : Finset V) = {h, v, a} →
        ∀ g ∈ G.edges, z₂ ∉ g → z₃ ∉ g → u ∉ g := fun z₁ z₂ z₃ hzEq g hg hz2 hz3 hug ↦ by
      have hsub : g ∩ {h, v, a} ⊆ {z₁} := by
        rw [← hzEq]; intro x hx; rcases mem_inter.mp hx with ⟨hxg, hxz⟩
        simp only [mem_insert, mem_singleton] at hxz; rcases hxz with rfl | rfl | rfl
        exacts [by simp, absurd hxg hz2, absurd hxg hz3]
      have hcard1 : #(g ∩ {h, v, a}) ≤ 1 := (card_le_card hsub).trans (by simp)
      have h2 : 2 ≤ #(g ∩ {h, v, a}) := by
        rcases hu_all3 g hg hug with rfl | rfl | rfl
        exacts [one_lt_card.mpr ⟨h, by simp, v, by simp, hhv⟩,
          one_lt_card.mpr ⟨h, by simp, a, by simp, hha⟩,
          one_lt_card.mpr ⟨v, by simp, a, by simp, hav.symm⟩]
      omega
    have hno_link : ∀ z₁ z₂ z₃ : V, ({z₁, z₂, z₃} : Finset V) = {h, v, a} →
        ({z₁, z₂, u} : Finset V) ∈ G.edges →
        ∀ g₁ g₂ q, IsLink G z₁ z₂ g₁ g₂ q → z₃ ∉ g₁ → z₃ ∉ g₂ → False :=
      fun z₁ z₂ z₃ hzEq huz g₁ g₂ q hlz hz31 hz32 ↦ hsat.not_embeds
        (hlz.embeds_looseCycle_of_edge huz (by
          rw [mem_union, not_or]
          exact ⟨hno_edge_u z₁ z₂ z₃ hzEq g₁ hlz.mem_edges_left hlz.notMem_left hz31,
            hno_edge_u z₂ z₁ z₃ (by rwa [triple_perm₂₁₃]) g₂ hlz.mem_edges_right
              hlz.notMem_right hz32⟩))
    rcases exists_isLink_of_notMem hsat hhv hha hav.symm hhva_not with
      ⟨g₁, g₂, q, hlz, hz1, hz2⟩ | ⟨g₁, g₂, q, hlz, hz1, hz2⟩ | ⟨g₁, g₂, q, hlz, hz1, hz2⟩
    · exact hno_link h v a rfl (by rwa [triple_perm₁₃₂]) g₁ g₂ q hlz hz1 hz2
    · exact hno_link h a v (triple_perm₁₃₂ h v a) (by rwa [triple_perm₁₃₂]) g₁ g₂ q hlz hz1 hz2
    · exact hno_link v a h (triple_perm₂₃₁ h v a) (by rw [triple_perm₂₃₁]; exact he_uva)
        g₁ g₂ q hlz hz1 hz2
  have haw₃ : a = w₃ := by
    rcases mem_union.mp ha_mem with haf₁ | haf₂
    · rw [hf₁_eq] at haf₁; simp [hau, ha_ne_b, hav] at haf₁
    · rw [hf₂_eq] at haf₂; simpa [hha.symm, ha_ne_b] using haf₂
  subst haw₃
  have he_uvb : ({u, v, b} : Finset V) ∈ G.edges := by
    rw [triple_perm₁₃₂]; exact hf₁_eq ▸ hlink.mem_edges_left
  have he_hab : ({h, a, b} : Finset V) ∈ G.edges := by
    rw [triple_perm₁₃₂]; exact hf₂_eq ▸ hlink.mem_edges_right
  have hbL : b ∈ lowVertices G l := hu_nhbd_low (mem_sdiff.mpr
    ⟨mem_openNhbd_singleton_iff.mpr ⟨hub.symm, _, he_uvb, by simp, by simp⟩, by simp [hhb.symm]⟩)
  have hhuv_ne_uvb : ({h, u, v} : Finset V) ≠ {u, v, b} :=
    triple_ne_of_notMem (by simp) hhu hhv hhb
  have hu_edges := edges_of_degree_three_known hdu he_huv (by simp) he_hua (by simp)
    he_uvb (by simp) he_hua_ne.symm hhuv_ne_uvb.symm
    (triple_ne_of_notMem (by simp) hhu hhv hhb).symm
  rcases exists_third_edge_of_degree_three hdv he_huv (by simp) he_uvb (by simp) hhuv_ne_uvb with
    ⟨e₃v, he₃vG, hve₃v, he₃v1, he₃v2, hv_all⟩
  have he₃v_low := hv_other_low e₃v he₃vG hve₃v he₃v1
  rcases card_eq_two.mp (by rw [card_erase_of_mem hve₃v, G.edge_card e₃v he₃vG] :
      #(e₃v.erase v) = 2) with ⟨s, s', hss', hss'_eq⟩
  rcases mem_erase.mp (hss'_eq ▸ by simp : s ∈ e₃v.erase v) with ⟨hsv, hse₃v⟩
  rcases mem_erase.mp (hss'_eq ▸ by simp : s' ∈ e₃v.erase v) with ⟨hs'v, hs'e₃v⟩
  have he₃v_eq : e₃v = {v, s, s'} := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxv : x = v
      · simp [hxv]
      · have hxer : x ∈ e₃v.erase v := mem_erase.mpr ⟨hxv, hx⟩
        rw [hss'_eq] at hxer; simp only [mem_insert, mem_singleton] at hxer ⊢; tauto
    · simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  subst he₃v_eq
  have hsL : s ∈ lowVertices G l := he₃v_low (by simp)
  have hs'L : s' ∈ lowVertices G l := he₃v_low (by simp)
  have hsh : s ≠ h := ne_of_mem_low_mem_nonLow hsL hhM
  have hs'h : s' ≠ h := ne_of_mem_low_mem_nonLow hs'L hhM
  have hu_not_vss' : u ∉ ({v, s, s'} : Finset V) := fun hu_in ↦ by
    have hcod3 : G.codegree {u, v} = G.degree v := by
      refine le_antisymm (codegree_pair_le_degree_right G u v) ?_
      rw [codegree_def, hdv]
      have hsub3 : ({{h, u, v}, {u, v, b}, {v, s, s'}} : Finset (Finset V)) ⊆
          G.edges.filter ({u, v} ⊆ ·) := by
        intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl
        exacts [mem_filter.mpr ⟨he_huv, by simp⟩, mem_filter.mpr ⟨he_uvb, by simp⟩,
          mem_filter.mpr ⟨he₃vG, insert_subset_iff.mpr ⟨hu_in, singleton_subset_iff.mpr (by simp)⟩⟩]
      have hc3 : #({{h, u, v}, {u, v, b}, {v, s, s'}} : Finset (Finset V)) = 3 := by
        rw [card_insert_of_notMem (by simp [hhuv_ne_uvb, he₃v1.symm]), card_pair he₃v2.symm]
      exact hc3.symm.trans_le (card_le_card hsub3)
    have h9 : 6 ≤ l ^ 3 := (by decide : 6 ≤ 9 ^ 3).trans (Nat.pow_le_pow_left hl 3)
    have := degree_ge_add_two_of_codegree_eq_degree hsat huv hcod3 (by omega); omega
  have ha_not_vss' : a ∉ ({v, s, s'} : Finset V) := fun ha_in ↦ by
    have huva_not : ({u, v, a} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hu_edges _ hm (by simp) with h1 | h2 | h3
      exacts [triple_ne_of_notMem (by simp) hha.symm hau hav h1,
        triple_ne_of_notMem (by simp) hhv.symm huv.symm hav.symm h2,
        triple_ne_of_notMem (by simp) hau hav ha_ne_b h3]
    exact huva_not (mem_edges_of_two_inter_incident hsat huv hau.symm hav.symm
      (fun g hg hug ↦ by
        rcases hu_edges g hg hug with rfl | rfl | rfl
        exacts [one_lt_card.mpr ⟨u, by simp, v, by simp, huv⟩,
          one_lt_card.mpr ⟨u, by simp, a, by simp, hau.symm⟩,
          one_lt_card.mpr ⟨u, by simp, v, by simp, huv⟩])
      (fun g hg hvg ↦ by
        rcases hv_all g hg hvg with rfl | rfl | rfl
        exacts [one_lt_card.mpr ⟨u, by simp, v, by simp, huv⟩,
          one_lt_card.mpr ⟨u, by simp, v, by simp, huv⟩,
          one_lt_card.mpr ⟨v, by simp, a, mem_inter.mpr ⟨ha_in, by simp⟩, hav.symm⟩]))
  have hb_not_vss' : b ∉ ({v, s, s'} : Finset V) := fun hb_in ↦ by
    have hlink_vh : IsLink G v h {v, s, s'} {h, a, b} b := by
      refine isLink_iff.mpr ⟨hhv.symm, he₃vG, he_hab, by simp,
        by simp [hhv.symm, hav.symm, hbw₁.symm], by simp, by simp [hhv, hsh.symm, hs'h.symm], ?_⟩
      ext x; simp only [mem_inter, mem_singleton]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, by rintro rfl; exact ⟨hb_in, by simp⟩⟩
      simp only [mem_insert, mem_singleton] at hx2; rcases hx2 with rfl | rfl | rfl
      exacts [by exfalso; simp [hhv, hsh.symm, hs'h.symm] at hx1, absurd hx1 ha_not_vss', rfl]
    exact hsat.not_embeds (hlink_vh.embeds_looseCycle_of_edge
      (show ({v, h, u} : Finset V) ∈ G.edges by rw [triple_perm₂₁₃, triple_perm₁₃₂]; exact he_huv)
      (by rw [mem_union, not_or]; exact ⟨hu_not_vss', by simp [hhu.symm, hau.symm, hub]⟩))
  have hbad_uv : IsBadPair G u v := by
    refine isBadPair_iff.mpr ⟨huv, fun hg_uv ↦ ?_⟩
    rcases isGoodPair_iff.mp hg_uv with ⟨p₁, p₂, q, hl_uv⟩
    have hp₁_eq : p₁ = {h, u, a} := by
      rcases hu_edges p₁ hl_uv.mem_edges_left hl_uv.mem_left with h1 | h2 | h3
      exacts [absurd (h1 ▸ by simp) hl_uv.notMem_left, h2, absurd (h3 ▸ by simp) hl_uv.notMem_left]
    have hp₂_eq : p₂ = {v, s, s'} := by
      rcases hv_all p₂ hl_uv.mem_edges_right hl_uv.mem_right with h1 | h2 | h3
      exacts [absurd (h1 ▸ by simp) hl_uv.notMem_right,
        absurd (h2 ▸ by simp) hl_uv.notMem_right, h3]
    rcases mem_inter.mp (show q ∈ ({h, u, a} : Finset V) ∩ {v, s, s'} by
      rw [← hp₁_eq, ← hp₂_eq, hl_uv.inter_eq]; simp) with ⟨hq1, hq2⟩
    simp only [mem_insert, mem_singleton] at hq1; rcases hq1 with rfl | rfl | rfl
    exacts [by simp [hhv, hsh.symm, hs'h.symm] at hq2, hu_not_vss' hq2, ha_not_vss' hq2]
  refine ⟨⟨v, a, b, s, s', ?_, huL, (isKFlat_iff.mp hfv).1, haL, hbL, hsL, hs'L, hfv, hcod_hv,
    he_huv, he_hua, he_hab, he_uvb, he₃vG, hu_edges, hv_all, hbad_uv⟩⟩
  simp [List.pairwise_cons, hhu, hhv, hha, hhb, hsh.symm, hs'h.symm, huv, hau.symm, hub,
    hav.symm, hbw₁.symm, hsv.symm, hs'v.symm, ha_ne_b, hss',
    show u ≠ s from fun h ↦ hu_not_vss' (by simp [h]),
    show u ≠ s' from fun h ↦ hu_not_vss' (by simp [h]),
    show a ≠ s from fun h ↦ ha_not_vss' (by simp [h]),
    show a ≠ s' from fun h ↦ ha_not_vss' (by simp [h]),
    show b ≠ s from fun h ↦ hb_not_vss' (by simp [h]),
    show b ≠ s' from fun h ↦ hb_not_vss' (by simp [h])]

private lemma card_r6Good_hit_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h : V} {Fgood : Finset V}
    (hl : 1 ≤ l) (huF : ∀ u ∈ Fgood, u ∈ garbageR6 G l)
    (cfg : ∀ u : Fgood, R6GoodConfig G l h u.1) {w : V} (hw : w ∈ lowVertices G l) :
    #(Fgood.attach.filter fun u ↦ ¬ Disjoint (closedNhbd G {w}) (cfg u).verts) ≤ 4 * l ^ 2 := by
  let S := Fgood.attach.filter fun u ↦ ¬ Disjoint (closedNhbd G {w}) (cfg u).verts
  have hhit : ∀ u ∈ S, ∃ z ∈ twoStepLowNhbd G l w, z = u.1 ∨ z = (cfg u).v := by
    intro u hu; rcases not_disjoint_iff.mp (mem_filter.mp hu).2 with ⟨x, hxw, hxC⟩
    have hxL : x ∈ lowVertices G l := by
      simp only [R6GoodConfig.verts, mem_insert, mem_singleton] at hxC
      rcases hxC with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(cfg u).u_low, (cfg u).v_low, (cfg u).a_low, (cfg u).b_low, (cfg u).s_low,
        (cfg u).s'_low]
    have hxA : x ∈ insert w (openNhbd G {w} ∩ lowVertices G l) := by
      rw [closedNhbd_def, mem_union, mem_singleton] at hxw; rcases hxw with rfl | hxN
      exacts [by simp, mem_insert_of_mem (mem_inter.mpr ⟨hxN, hxL⟩)]
    simp only [R6GoodConfig.verts, mem_insert, mem_singleton] at hxC
    rcases hxC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨u.1, subset_closedNhbd G _ hxA, Or.inl rfl⟩,
      ⟨(cfg u).v, subset_closedNhbd G _ hxA, Or.inr rfl⟩,
      ⟨u.1, mem_closedNhbd_of_edge (cfg u).edge_hua (by simp) (by simp) hxA, Or.inl rfl⟩,
      ⟨u.1, mem_closedNhbd_of_edge (cfg u).edge_uvb (by simp) (by simp) hxA, Or.inl rfl⟩,
      ⟨(cfg u).v, mem_closedNhbd_of_edge (cfg u).edge_vss' (by simp) (by simp) hxA, Or.inr rfl⟩,
      ⟨(cfg u).v, mem_closedNhbd_of_edge (cfg u).edge_vss' (by simp) (by simp) hxA, Or.inr rfl⟩]
  classical
  let f : Fgood → V := fun u ↦ if hu : u ∈ S then Classical.choose (hhit u hu) else u.1
  have hf_eq : ∀ u (hu : u ∈ S), f u = Classical.choose (hhit u hu) := fun u hu ↦ by
    dsimp only [f]; split_ifs; rfl
  have hf_inj : Set.InjOn f S := by
    intro u₁ hu₁ u₂ hu₂ hfeq
    have hs₁ := hf_eq u₁ hu₁ ▸ (Classical.choose_spec (hhit u₁ hu₁)).2
    have hs₂ := hf_eq u₂ hu₂ ▸ (Classical.choose_spec (hhit u₂ hu₂)).2
    have hu₁_flat := (mem_garbageR6_iff.mp (huF u₁.1 u₁.2)).2.2.2.1
    have hu₂_flat := (mem_garbageR6_iff.mp (huF u₂.1 u₂.2)).2.2.2.1
    rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
    · exact Subtype.ext (h1.symm.trans (hfeq.trans h2))
    · exfalso; have hEq := h1.symm.trans (hfeq.trans h2)
      have hm1 := (isKFlat_iff.mp hu₁_flat).2; have hm2 := (isKFlat_iff.mp (cfg u₂).v_flat).2
      rw [hEq] at hm1; omega
    · exfalso; have hEq := h1.symm.trans (hfeq.trans h2)
      have hm1 := (isKFlat_iff.mp (cfg u₁).v_flat).2; have hm2 := (isKFlat_iff.mp hu₂_flat).2
      rw [hEq] at hm1; omega
    · have hvEq : (cfg u₁).v = (cfg u₂).v := h1.symm.trans (hfeq.trans h2)
      have heEq := eq_of_codegree_eq_one (cfg u₁).cod_hv (cfg u₁).edge_huv
        (hvEq ▸ (cfg u₂).edge_huv) (by simp) (by simp) (by simp) (by simp)
      have hu₁_in : u₁.1 ∈ ({h, u₂.1, (cfg u₁).v} : Finset V) := heEq ▸ by simp
      have hp1 := (cfg u₁).pairwise_ne; simp only [List.pairwise_cons, List.mem_cons] at hp1
      exact Subtype.ext
        (by simpa [(hp1.1 u₁.1 (by simp)).symm, hp1.2.1 (cfg u₁).v (by simp)] using hu₁_in)
  exact (card_le_card_of_injOn f (fun u hu ↦ hf_eq u hu ▸ (Classical.choose_spec (hhit u hu)).1)
    hf_inj).trans (card_twoStepLowNhbd_le hw hl)

private lemma r6_not_mem_verts_of_disj_link [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u' x y : V}
    {C : R6GoodConfig G l h u'} (hdisj : Disjoint (closedNhbd G {x}) C.verts)
    {g₁ g₂ : Finset V} {q : V} (hlx : IsLink G x y g₁ g₂ q)
    (h1 : q ∈ g₂ → q = h ∨ q ∈ C.verts) : q = h := by
  have hqg₁ : q ∈ g₁ := (mem_inter.mp (hlx.inter_eq ▸ mem_singleton_self q)).1
  have hqg₂ : q ∈ g₂ := (mem_inter.mp (hlx.inter_eq ▸ mem_singleton_self q)).2
  rcases h1 hqg₂ with rfl | hqC
  · rfl
  · exact absurd
      (mem_closedNhbd_of_edge hlx.mem_edges_left hqg₁ hlx.mem_left (mem_singleton_self x))
      (disjoint_right.mp hdisj hqC)

private lemma R6GoodConfig.mem_u_edge_eq_h_or_verts [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u : V} (C : R6GoodConfig G l h u)
    {g : Finset V} (hg : g ∈ G.edges) (hu : u ∈ g) {q : V} (hq : q ∈ g) :
    q = h ∨ q ∈ C.verts := by
  rcases C.u_edges g hg hu with rfl | rfl | rfl <;>
  · simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [R6GoodConfig.verts]

private lemma R6GoodConfig.mem_v_edge_eq_h_or_verts [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u : V} (C : R6GoodConfig G l h u)
    {g : Finset V} (hg : g ∈ G.edges) (hv : C.v ∈ g) {q : V} (hq : q ∈ g) :
    q = h ∨ q ∈ C.verts := by
  rcases C.v_edges g hg hv with rfl | rfl | rfl <;>
  · simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [R6GoodConfig.verts]

private lemma r6Good_h_s_unique_edge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h : V} {Fgood : Finset V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhM : h ∈ nonLowVertices G l) (hl : 9 ≤ l)
    (hcard : 8 * l ^ 2 < #Fgood) (huF : ∀ u ∈ Fgood, u ∈ garbageR6 G l)
    (cfg : ∀ u : Fgood, R6GoodConfig G l h u.1) (u : Fgood) :
    ({h, (cfg u).s, (cfg u).s'} : Finset V) ∈ G.edges ∧
      (∀ z : V, ({h, (cfg u).s, z} : Finset V) ∈ G.edges → z = (cfg u).s') ∧
      (∀ z : V, ({h, (cfg u).s', z} : Finset V) ∈ G.edges → z = (cfg u).s) := by
  have h_one_side : ∀ x y : V, x ≠ y → x ∈ lowVertices G l →
      ({(cfg u).v, x, y} : Finset V) ∈ G.edges →
      x ≠ u.1 → y ≠ u.1 → x ≠ (cfg u).v → y ≠ (cfg u).v → y ≠ h →
      ({h, x, y} : Finset V) ∈ G.edges ∧
        ∀ z : V, ({h, x, z} : Finset V) ∈ G.edges → z = y := by
    intro x y hxy hxL he_vxy hxu hyu hxv hyv hyh
    have hxh : x ≠ h := ne_of_mem_low_mem_nonLow hxL hhM
    have hx_nhbd_h : x ∈ openNhbd G {h} := by
      by_contra hx_not_h
      let Shit := Fgood.attach.filter fun u' ↦ ¬ Disjoint (closedNhbd G {x}) (cfg u').verts
      have hShit_le : #Shit ≤ 4 * l ^ 2 := card_r6Good_hit_le (by omega) huF cfg hxL
      have hFatt : #Fgood.attach = #Fgood := card_attach
      rcases exists_mem_sdiff_of_card_lt (by omega : #Shit < #Fgood.attach) with ⟨u', _, hu'not⟩
      have hdisj : Disjoint (closedNhbd G {x}) (cfg u').verts := by
        by_contra hnd; exact hu'not (mem_filter.mpr ⟨mem_attach _ _, hnd⟩)
      have hxu' : x ≠ u'.1 := fun hEq ↦ disjoint_left.mp hdisj
        (subset_closedNhbd G _ (mem_singleton_self x)) (by simp [R6GoodConfig.verts, hEq])
      have hxv' : x ≠ (cfg u').v := fun hEq ↦ disjoint_left.mp hdisj
        (subset_closedNhbd G _ (mem_singleton_self x)) (by simp [R6GoodConfig.verts, hEq])
      have hnot_edge : ({x, u'.1, (cfg u').v} : Finset V) ∉ G.edges := fun hm ↦
        disjoint_left.mp hdisj (mem_closedNhbd_of_edge hm (x := u'.1) (y := x)
          (by simp) (by simp) (mem_singleton_self x)) (by simp [R6GoodConfig.verts])
      rcases exists_isLink_of_notMem hsat hxu' hxv' (cfg u').bad_uv.ne hnot_edge with
        ⟨g₁, g₂, q, hlx, _, _⟩ | ⟨g₁, g₂, q, hlx, _, _⟩ | ⟨g₁, g₂, q, hlx, _, _⟩
      · have hqh := r6_not_mem_verts_of_disj_link hdisj hlx fun hq ↦
          (cfg u').mem_u_edge_eq_h_or_verts hlx.mem_edges_right hlx.mem_right hq
        exact hx_not_h (mem_openNhbd_singleton_iff.mpr ⟨hxh, g₁, hlx.mem_edges_left, hlx.mem_left,
          hqh ▸ (mem_inter.mp (hlx.inter_eq ▸ mem_singleton_self q)).1⟩)
      · have hqh := r6_not_mem_verts_of_disj_link hdisj hlx fun hq ↦
          (cfg u').mem_v_edge_eq_h_or_verts hlx.mem_edges_right hlx.mem_right hq
        exact hx_not_h (mem_openNhbd_singleton_iff.mpr ⟨hxh, g₁, hlx.mem_edges_left, hlx.mem_left,
          hqh ▸ (mem_inter.mp (hlx.inter_eq ▸ mem_singleton_self q)).1⟩)
      · exact (isBadPair_iff.mp (cfg u').bad_uv).2 (isGoodPair_iff.mpr ⟨g₁, g₂, q, hlx⟩)
    have huniq_z : ∀ z : V, ({h, x, z} : Finset V) ∈ G.edges → z = y := by
      intro z hxz; by_contra hzy
      have hhp := (cfg u).pairwise_ne
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hhp
      rcases hhp with ⟨⟨hhu, hhv, _, hhb, _, _⟩, ⟨huv, _, _, _, _⟩,
        ⟨hva, _, _, _⟩, ⟨_, has, has'⟩, _, _⟩
      have hx_ne_a : x ≠ (cfg u).a := fun hEq ↦ by
        have hEq_v : ({(cfg u).v, x, y} : Finset V) = {(cfg u).v, (cfg u).s, (cfg u).s'} := by
          rcases (cfg u).v_edges _ he_vxy (by simp) with ha1 | ha2 | ha3
          · exact absurd ha1.symm (triple_ne_of_notMem (by simp) hhv hxh.symm hyh.symm)
          · exact absurd ha2.symm (triple_ne_of_notMem (by simp) huv hxu.symm hyu.symm)
          · exact ha3
        have ha_ss' : (cfg u).a ∈ ({(cfg u).v, (cfg u).s, (cfg u).s'} : Finset V) :=
          hEq_v ▸ by simp [hEq]
        simp [hva.symm, has, has'] at ha_ss'
      have hzu : z ≠ u.1 := fun hEq ↦ by
        subst hEq
        rcases (cfg u).u_edges _ hxz (by simp) with h1 | h2 | h3
        · exact triple_ne_of_notMem (by simp) hxh hxu hxv h1
        · exact triple_ne_of_notMem (by simp) hxh hxu hx_ne_a h2
        · exact triple_ne_of_notMem (by simp) hhu hhv hhb h3
      have hzv : z ≠ (cfg u).v := fun hEq ↦ by
        subst hEq
        exact triple_ne_of_notMem (by simp) hxh hxu hxv
          (eq_of_codegree_eq_one (cfg u).cod_hv hxz (cfg u).edge_huv
            (by simp) (by simp) (by simp) (by simp))
      have hlink_hv := isLink_triples hhv hxh.symm hxv.symm hyh.symm hzv.symm hzy hxz he_vxy
      exact hsat.not_embeds (hlink_hv.embeds_looseCycle_of_edge
        (by rw [triple_perm₁₃₂]; exact (cfg u).edge_huv) (by
          rw [mem_union, not_or]
          exact ⟨by simp [hhu.symm, hxu.symm, hzu.symm], by simp [huv, hxu.symm, hyu.symm]⟩))
    rcases mem_openNhbd_singleton_iff.mp hx_nhbd_h with ⟨_, e, heG, hxe, hhe⟩
    rcases exists_third_of_mem_edges heG hhe hxe hxh.symm with ⟨z, _, _, rfl⟩
    exact ⟨huniq_z z heG ▸ heG, huniq_z⟩
  have hhp := (cfg u).pairwise_ne
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hhp
  rcases hhp with ⟨⟨_, _, _, _, hhs, hhs'⟩, ⟨_, _, _, hus, hus'⟩, ⟨_, _, hvs, hvs'⟩, _, _, hss'⟩
  have hs_side := h_one_side (cfg u).s (cfg u).s' hss'.1 (cfg u).s_low (cfg u).edge_vss'
    hus.symm hus'.symm hvs.symm hvs'.symm hhs'.symm
  have hs'_side := h_one_side (cfg u).s' (cfg u).s hss'.1.symm (cfg u).s'_low
    (by rw [triple_perm₁₃₂]; exact (cfg u).edge_vss')
    hus'.symm hus.symm hvs'.symm hvs.symm hhs.symm
  exact ⟨hs_side.1, hs_side.2, hs'_side.2⟩

private lemma card_r6GoodFiber_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhM : h ∈ nonLowVertices G l)
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    #(r6GoodFiber G l h) ≤ 8 * l ^ 2 := by
  let Fgood := r6GoodFiber G l h; by_contra hgt
  have hcard : 8 * l ^ 2 < #Fgood := by dsimp only [Fgood]; omega
  have huF : ∀ u ∈ Fgood, u ∈ garbageR6 G l := fun u hu ↦
    (mem_r6HubFiber_iff.mp (mem_r6GoodFiber_iff.mp hu).1).1
  let cfg : ∀ u : Fgood, R6GoodConfig G l h u.1 := fun u ↦
    Classical.choice (nonempty_r6GoodConfig hsat hhM hl hn
      (mem_r6GoodFiber_iff.mp u.2).1 (mem_r6GoodFiber_iff.mp u.2).2)
  rcases card_pos.mp (by omega : 0 < #Fgood) with ⟨u₀, hu₀⟩
  let u : Fgood := ⟨u₀, hu₀⟩
  rcases r6Good_h_s_unique_edge hsat hhM hl hcard huF cfg u with ⟨he_hss', huniq_s, huniq_s'⟩
  let s := (cfg u).s; let s' := (cfg u).s'
  let Shit₁ := Fgood.attach.filter fun u' ↦ ¬ Disjoint (closedNhbd G {s}) (cfg u').verts
  let Shit₂ := Fgood.attach.filter fun u' ↦ ¬ Disjoint (closedNhbd G {s'}) (cfg u').verts
  have h1 : #Shit₁ ≤ 4 * l ^ 2 := card_r6Good_hit_le (by omega) huF cfg (cfg u).s_low
  have h2 : #Shit₂ ≤ 4 * l ^ 2 := card_r6Good_hit_le (by omega) huF cfg (cfg u).s'_low
  have hunion_le : #(Shit₁ ∪ Shit₂) ≤ 8 * l ^ 2 := (card_union_le Shit₁ Shit₂).trans (by omega)
  have hFatt : #Fgood.attach = #Fgood := card_attach
  rcases exists_mem_sdiff_of_card_lt (by omega : #(Shit₁ ∪ Shit₂) < #Fgood.attach) with
    ⟨u', _, hu'not⟩
  rw [mem_union, not_or] at hu'not
  have hdisj₁ : Disjoint (closedNhbd G {s}) (cfg u').verts := by
    by_contra hnd; exact hu'not.1 (mem_filter.mpr ⟨mem_attach _ _, hnd⟩)
  have hdisj₂ : Disjoint (closedNhbd G {s'}) (cfg u').verts := by
    by_contra hnd; exact hu'not.2 (mem_filter.mpr ⟨mem_attach _ _, hnd⟩)
  have hhp := (cfg u).pairwise_ne
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hhp
  rcases hhp with ⟨⟨_, _, _, _, hhs, hhs'⟩, _, _, _, _, hss'⟩
  have hsu' : s ≠ u'.1 := fun hEq ↦ disjoint_left.mp hdisj₁
    (subset_closedNhbd G _ (mem_singleton_self s)) (by simp [R6GoodConfig.verts, hEq])
  have hs'u' : s' ≠ u'.1 := fun hEq ↦ disjoint_left.mp hdisj₂
    (subset_closedNhbd G _ (mem_singleton_self s')) (by simp [R6GoodConfig.verts, hEq])
  have hnot_edge : ({s, s', u'.1} : Finset V) ∉ G.edges := fun hm ↦
    disjoint_left.mp hdisj₁ (mem_closedNhbd_of_edge hm (x := u'.1) (y := s)
      (by simp) (by simp) (mem_singleton_self s)) (by simp [R6GoodConfig.verts])
  have hno_u'_link : ∀ x y : V, (∀ z : V, ({h, x, z} : Finset V) ∈ G.edges → z = y) →
      Disjoint (closedNhbd G {x}) (cfg u').verts →
      ∀ g₁ g₂ q, IsLink G x u'.1 g₁ g₂ q → y ∉ g₁ → False := by
    intro x y huniq_x hdisj_x g₁ g₂ q hlx hy1
    have hqh := r6_not_mem_verts_of_disj_link hdisj_x hlx fun hq ↦
      (cfg u').mem_u_edge_eq_h_or_verts hlx.mem_edges_right hlx.mem_right hq
    have hhg₁ : h ∈ g₁ := hqh ▸ (mem_inter.mp (hlx.inter_eq ▸ mem_singleton_self q)).1
    have hhg₂ : h ∈ g₂ := hqh ▸ (mem_inter.mp (hlx.inter_eq ▸ mem_singleton_self q)).2
    rcases exists_third_of_mem_edges hlx.mem_edges_left hhg₁ hlx.mem_left
        (fun hEq ↦ hlx.notMem_right (hEq.symm ▸ hhg₂)) with ⟨z, _, _, hg₁_eq⟩
    exact hy1 (hg₁_eq ▸ huniq_x z (hg₁_eq ▸ hlx.mem_edges_left) ▸ by simp)
  rcases exists_isLink_of_notMem hsat hss'.1 hsu' hs'u' hnot_edge with
    ⟨g₁, g₂, q, hlss', _, _⟩ | ⟨g₁, g₂, q, hls, hs'1, _⟩ | ⟨g₁, g₂, q, hls', hs1, _⟩
  · have hh_not_g₁ : h ∉ g₁ := fun hhg₁ ↦ by
      rcases exists_third_of_mem_edges hlss'.mem_edges_left hhg₁ hlss'.mem_left hhs with
        ⟨z, _, _, hEq⟩
      exact hlss'.notMem_left (hEq ▸ huniq_s z (hEq ▸ hlss'.mem_edges_left) ▸ by simp)
    have hh_not_g₂ : h ∉ g₂ := fun hhg₂ ↦ by
      rcases exists_third_of_mem_edges hlss'.mem_edges_right hhg₂ hlss'.mem_right hhs' with
        ⟨z, _, _, hEq⟩
      exact hlss'.notMem_right (hEq ▸ huniq_s' z (hEq ▸ hlss'.mem_edges_right) ▸ by simp)
    exact hsat.not_embeds (hlss'.embeds_looseCycle_of_edge (by rwa [triple_perm₂₃₁])
      (by rw [mem_union, not_or]; exact ⟨hh_not_g₁, hh_not_g₂⟩))
  · exact hno_u'_link s s' huniq_s hdisj₁ g₁ g₂ q hls hs'1
  · exact hno_u'_link s' s huniq_s' hdisj₂ g₁ g₂ q hls' hs1

/-- **Upper bound on `garbageR6`**: in a `C_3^{(3)}`-saturated `3`-uniform hypergraph with good
hub set `hubSet G l`, `9 ≤ l`, and `l ^ 3 ≤ |V|`, the number of `2`-flat `3`-vertices outside
`bfR5'` sharing an `(M, 3, 3)` edge with a `1`-flat `3`-vertex is at most `32 * l ^ 2`. -/
theorem card_garbageR6_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    #(garbageR6 G l) ≤ 32 * l ^ 2 := by
  have hhub_le2 : #(hubSet G l) ≤ 2 := (isGoodHubSet_iff.mp hhub).2.1
  have hhub_subM : hubSet G l ⊆ nonLowVertices G l :=
    (isGoodHubSet_iff.mp hhub).2.2.1.trans (highVertices_subset_nonLowVertices G (by omega) hn)
  have hfiber_le : ∀ h ∈ hubSet G l, #(r6HubFiber G l h) ≤ 16 * l ^ 2 := by
    intro h hh; have hhM := hhub_subM hh
    have hsub_u : r6HubFiber G l h ⊆ r6BadFiber G l h ∪ r6GoodFiber G l h := fun u hu ↦ by
      have hhu : h ≠ u :=
        (ne_of_mem_low_mem_nonLow (mem_garbageR6_iff.mp (mem_r6HubFiber_iff.mp hu).1).1 hhM).symm
      by_cases hg : IsGoodPair G h u
      · exact mem_union_right _ (mem_r6GoodFiber_iff.mpr ⟨hu, hg⟩)
      · exact mem_union_left _ (mem_r6BadFiber_iff.mpr ⟨hu, isBadPair_iff.mpr ⟨hhu, hg⟩⟩)
    have hbad := card_r6BadFiber_le hsat hhM hl
    have hgood := card_r6GoodFiber_le hsat hhM hl hn
    have : 8 * l ≤ 8 * l ^ 2 := by nlinarith
    exact (card_le_card hsub_u).trans ((card_union_le _ _).trans (by omega))
  calc #(garbageR6 G l)
      ≤ #((hubSet G l).biUnion (r6HubFiber G l)) :=
        card_le_card (garbageR6_subset_biUnion_hubSet hhub hl hn)
    _ ≤ ∑ h ∈ hubSet G l, #(r6HubFiber G l h) := card_biUnion_le
    _ ≤ ∑ _h ∈ hubSet G l, 16 * l ^ 2 := sum_le_sum hfiber_le
    _ = #(hubSet G l) * (16 * l ^ 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * (16 * l ^ 2) := Nat.mul_le_mul_right _ hhub_le2
    _ = 32 * l ^ 2 := by ring

end GarbageR6Bound

/-! ### 3. Bound on `garbageR7` (`R₇`) -/

section GarbageR7Bound

variable {V : Type*}

private structure R7Config [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (u : V) where
  x : V
  h₃ : V
  v₁ : V
  v₂ : V
  v₃ : V
  x_hub : x ∈ hubSet G l
  x_nonLow : x ∈ nonLowVertices G l
  h₃_nonLow : h₃ ∈ nonLowVertices G l
  u_low : u ∈ lowVertices G l
  v₁_low : v₁ ∈ lowVertices G l
  v₂_low : v₂ ∈ lowVertices G l
  v₃_low : v₃ ∈ lowVertices G l
  v₁_deg : G.degree v₁ = 3
  v₂_deg : G.degree v₂ = 3
  cod_xv₁ : G.codegree {x, v₁} = 1
  cod_xv₂ : G.codegree {x, v₂} = 1
  cod_v₁u : G.codegree {v₁, u} = 1
  cod_v₂u : G.codegree {v₂, u} = 1
  good_xv₁ : IsGoodPair G x v₁
  bad_ux : IsBadPair G u x
  xh₃_ne : x ≠ h₃
  v₁v₂_ne : v₁ ≠ v₂
  uv₁_ne : u ≠ v₁
  uv₂_ne : u ≠ v₂
  edge₁ : ({u, v₁, x} : Finset V) ∈ G.edges
  edge₂ : ({u, v₂, x} : Finset V) ∈ G.edges
  edge₃ : ({u, v₃, h₃} : Finset V) ∈ G.edges
  u_edges : ∀ g ∈ G.edges, u ∈ g → g = {u, v₁, x} ∨ g = {u, v₂, x} ∨ g = {u, v₃, h₃}
  v₁_other_low : ∀ g ∈ G.edges, v₁ ∈ g → g ≠ {u, v₁, x} → g ⊆ lowVertices G l
  v₂_other_low : ∀ g ∈ G.edges, v₂ ∈ g → g ≠ {u, v₂, x} → g ⊆ lowVertices G l

private lemma r7_oneFlat_edge_of_adj [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u v : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (huL : u ∈ lowVertices G l) (huNotR6' : u ∉ bfR6' G l)
    (hu_eachM : ∀ e ∈ G.edges, u ∈ e → #(e ∩ nonLowVertices G l) = 1)
    (hvN : v ∈ openNhbd G {u}) (hdv : G.degree v = 3) (hfv : IsKFlat G l 1 v) :
    ∃ h ∈ hubSet G l, h ∈ nonLowVertices G l ∧ ({u, v, h} : Finset V) ∈ G.edges ∧
      G.codegree {h, v} = 1 ∧ G.codegree {v, u} = 1 ∧ 2 ≤ G.codegree {h, u} ∧
      IsGoodPair G h v ∧ (∀ g ∈ G.edges, v ∈ g → g ≠ {u, v, h} → g ⊆ lowVertices G l) := by
  have hvNotR6 : v ∉ bfR6 G l := by
    rw [bfR6'_def] at huNotR6'; exact notMem_of_adj_notMem_expandGarbage huL huNotR6' (by omega) hvN
  have hvNotR2 : v ∉ bfR2 G l := fun hv2 ↦ hvNotR6 ((bfR5'_subset_bfR6 G l)
    ((bfR4'_subset_bfR5' G l) ((bfR3'_subset_bfR4' G l) ((bfR2'_subset_bfR3' G l)
      ((bfR2_subset_bfR2' G l) hv2)))))
  have hvNotR1' : v ∉ bfR1' G l := fun h ↦ hvNotR2 ((bfR1'_subset_bfR2 G l) h)
  have hvNotG1 : v ∉ garbageR1 G l := fun h ↦
    hvNotR1' ((bfR1_subset_bfR1' G hl) ((garbageR1_subset_bfR1 G l) h))
  rcases hfv.exists_unique_nonLow_of_one with
    ⟨h, hhM, _, _, hcod_hv, hother_nhbd, e₀, he₀inc, w₀, _, he₀Eq, hother_edges⟩
  have hhHub := mem_hubSet_of_notMem_garbageR1 hhub hl hn (by omega) hvNotG1 hother_nhbd
  rcases mem_openNhbd_singleton_iff.mp hvN with ⟨hvu, e, heG, hve, hue⟩
  have he_eq_e₀ : e = e₀ := by
    by_contra hne
    rcases card_pos.mp (by rw [hu_eachM e heG hue]; decide : 0 < #(e ∩ nonLowVertices G l)) with
      ⟨m, hm⟩
    exact ne_of_mem_low_mem_nonLow
      (hother_edges e (mem_incEdges_iff.mpr ⟨heG, hve⟩) hne (mem_inter.mp hm).1)
      (mem_inter.mp hm).2 rfl
  subst he_eq_e₀
  have hhv : h ≠ v := (ne_of_mem_low_mem_nonLow (isKFlat_iff.mp hfv).1 hhM).symm
  have hhu : h ≠ u := (ne_of_mem_low_mem_nonLow huL hhM).symm
  have hu_eq_w₀ : u = w₀ := by rw [he₀Eq] at hue; simpa [hhu.symm, hvu.symm] using hue
  subst hu_eq_w₀
  have he_uvh : ({u, v, h} : Finset V) ∈ G.edges := by
    rw [triple_perm₂₃₁, triple_perm₁₃₂, ← he₀Eq]; exact (mem_incEdges_iff.mp he₀inc).1
  have hv_other : ∀ g ∈ G.edges, v ∈ g → g ≠ {u, v, h} → g ⊆ lowVertices G l := fun g hg hvg hne ↦
    hother_edges g (mem_incEdges_iff.mpr ⟨hg, hvg⟩) fun hEq ↦
      hne (by rw [hEq, he₀Eq, triple_perm₃₁₂, triple_perm₂₁₃])
  have hcod_vu : G.codegree {v, u} = 1 := by
    rw [codegree_def]; refine card_eq_one.mpr ⟨{u, v, h}, ?_⟩
    ext g; simp only [mem_filter, mem_singleton, insert_subset_iff, singleton_subset_iff]
    refine ⟨fun ⟨hg, hvg, hug⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨he_uvh, by simp, by simp⟩⟩
    by_contra hne
    rcases card_pos.mp (by rw [hu_eachM g hg hug]; decide : 0 < #(g ∩ nonLowVertices G l)) with
      ⟨m, hm⟩
    exact ne_of_mem_low_mem_nonLow (hv_other g hg hvg hne (mem_inter.mp hm).1)
      (mem_inter.mp hm).2 rfl
  have hgood_hv : IsGoodPair G h v := by
    by_contra hnot
    exact hvNotR2 ((garbageR2_subset_bfR2 G l) (mem_garbageR2_iff.mpr ⟨by omega, hvNotR1', h, hhM,
      (isBadPair_iff.mpr ⟨hhv, hnot⟩).symm, hother_nhbd⟩))
  have hcod_hu_ge2 : 2 ≤ G.codegree {h, u} := by
    have he_hvu : ({h, v, u} : Finset V) ∈ G.edges := by
      rw [triple_perm₂₃₁, triple_perm₁₃₂]; exact he_uvh
    rcases codegree_ge_two_of_edge_isGoodPair hsat he_hvu hgood_hv with h1 | h2 <;> omega
  exact ⟨h, hhHub, hhM, he_uvh, hcod_hv, hcod_vu, hcod_hu_ge2, hgood_hv, hv_other⟩

private lemma nonempty_r7Config [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) (hu : u ∈ garbageR7 G l) :
    Nonempty (R7Config G l u) := by
  rcases mem_garbageR7_iff.mp hu with
    ⟨huL, huNotR6', hdu, hfu, hu_unsupp, v₁, hv₁N, v₂, hv₂N, hv₁₂, hdv₁, hfv₁, hdv₂, hfv₂⟩
  have hu_eachM : ∀ e ∈ G.edges, u ∈ e → #(e ∩ nonLowVertices G l) = 1 := by
    intro e he hue
    have hle1 : ∀ f ∈ G.incEdges u, #(f ∩ nonLowVertices G l) ≤ 1 := fun f hf ↦
      hu_unsupp.card_inter_nonLowVertices_le_one (mem_incEdges_iff.mp hf).1
        (mem_incEdges_iff.mp hf).2
    have hsum : ∑ f ∈ G.incEdges u, #(f ∩ nonLowVertices G l) = #(G.incEdges u) := by
      rw [← mWeight_def, ← degree_def, (isKFlat_iff.mp hfu).2, hdu]
    by_contra hne1
    have heinc : e ∈ G.incEdges u := mem_incEdges_iff.mpr ⟨he, hue⟩
    have h0 : #(e ∩ nonLowVertices G l) = 0 := by have := hle1 e heinc; omega
    have hle_er : ∑ f ∈ (G.incEdges u).erase e, #(f ∩ nonLowVertices G l) ≤
        #((G.incEdges u).erase e) := by
      rw [card_eq_sum_ones]; exact sum_le_sum fun f hf ↦ hle1 f (mem_of_mem_erase hf)
    rw [← add_sum_erase _ _ heinc, h0, zero_add] at hsum
    have := card_erase_of_mem heinc; have : 0 < #(G.incEdges u) := card_pos.mpr ⟨e, heinc⟩; omega
  rcases r7_oneFlat_edge_of_adj hsat hhub hl hn huL huNotR6' hu_eachM hv₁N hdv₁ hfv₁ with
    ⟨h₁, hh₁Hub, hh₁M, he₁, hcod_h1v1, hcod_v1u, hcod_h1u, hgood_h1v1, hv₁_other⟩
  rcases r7_oneFlat_edge_of_adj hsat hhub hl hn huL huNotR6' hu_eachM hv₂N hdv₂ hfv₂ with
    ⟨h₂, _, hh₂M, he₂, hcod_h2v2, hcod_v2u, hcod_h2u, _, hv₂_other⟩
  have hh₁₂ : h₁ = h₂ := by
    by_contra hne
    have hsum := mWeight_eq_sum_codegree G l u; rw [(isKFlat_iff.mp hfu).2] at hsum
    have := add_le_sum (f := fun h' ↦ G.codegree {h', u}) (fun _ _ ↦ Nat.zero_le _) hh₁M hh₂M hne
    omega
  subst hh₁₂
  have hcod_h1u_lt3 : G.codegree {h₁, u} < 3 := by
    by_contra hge; have := codegree_pair_le_degree_right G h₁ u
    exact huNotR6' ((bfR5'_subset_bfR6' G l) ((bfR4'_subset_bfR5' G l) ((bfR4_subset_bfR4' G l)
      ((garbageR4_subset_bfR4 G l) (mem_garbageR4_iff.mpr ⟨by omega, fun h3' ↦
        huNotR6' ((bfR5'_subset_bfR6' G l) ((bfR4'_subset_bfR5' G l)
          ((bfR3'_subset_bfR4' G l) h3'))), h₁, hh₁M, by omega⟩)))))
  have huv₁ : u ≠ v₁ := (mem_openNhbd_singleton_iff.mp hv₁N).1.symm
  have huv₂ : u ≠ v₂ := (mem_openNhbd_singleton_iff.mp hv₂N).1.symm
  have hh₁u : h₁ ≠ u := (ne_of_mem_low_mem_nonLow huL hh₁M).symm
  have hh₁v₁ : h₁ ≠ v₁ := (ne_of_mem_low_mem_nonLow (isKFlat_iff.mp hfv₁).1 hh₁M).symm
  have he₁₂_ne : ({u, v₁, h₁} : Finset V) ≠ {u, v₂, h₁} :=
    triple_ne_of_notMem (by simp) huv₁.symm hv₁₂ hh₁v₁.symm
  rcases exists_third_edge_of_degree_three hdu he₁ (by simp) he₂ (by simp) he₁₂_ne with
    ⟨e₃, he₃G, hue₃, he₃1, he₃2, hu_all⟩
  rcases card_eq_one.mp (hu_eachM e₃ he₃G hue₃) with ⟨h₃, he₃_M⟩
  rcases mem_inter.mp (he₃_M ▸ mem_singleton_self h₃) with ⟨hh₃e₃, hh₃M⟩
  have hh₃u : h₃ ≠ u := (ne_of_mem_low_mem_nonLow huL hh₃M).symm
  rcases exists_third_of_mem_edges he₃G hue₃ hh₃e₃ hh₃u.symm with ⟨v₃, _, hv₃h₃, he₃Eq⟩
  have hv₃L : v₃ ∈ lowVertices G l := by
    by_contra hnotL
    have hm : v₃ ∈ e₃ ∩ nonLowVertices G l := mem_inter.mpr ⟨he₃Eq ▸ by simp, by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ v₃, hnotL⟩⟩
    rw [he₃_M, mem_singleton] at hm; exact hv₃h₃ hm
  have hh₁h₃ : h₁ ≠ h₃ := by
    rintro rfl
    have hsub3 : ({{u, v₁, h₁}, {u, v₂, h₁}, e₃} : Finset (Finset V)) ⊆
        G.edges.filter ({h₁, u} ⊆ ·) := by
      intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl
      exacts [mem_filter.mpr ⟨he₁, by simp [insert_subset_iff]⟩,
        mem_filter.mpr ⟨he₂, by simp [insert_subset_iff]⟩,
        mem_filter.mpr ⟨he₃G, insert_subset_iff.mpr ⟨hh₃e₃, singleton_subset_iff.mpr hue₃⟩⟩]
    have hc3 : #({{u, v₁, h₁}, {u, v₂, h₁}, e₃} : Finset (Finset V)) = 3 := by
      rw [card_insert_of_notMem (by simp [he₁₂_ne, he₃1.symm]), card_pair he₃2.symm]
    have hge3 : 3 ≤ G.codegree {h₁, u} := by
      rw [codegree_def]; exact hc3.symm.trans_le (card_le_card hsub3)
    omega
  have he₃Eq' : e₃ = {u, v₃, h₃} := by rw [he₃Eq, triple_perm₁₃₂]
  subst he₃Eq'
  have hv₁v₃ : v₁ ≠ v₃ := fun hEq ↦ by
    subst hEq; exact ne_of_mem_low_mem_nonLow (hv₁_other _ he₃G (by simp) he₃1 (by simp)) hh₃M rfl
  have hbad_ux : IsBadPair G u h₁ := by
    refine isBadPair_iff.mpr ⟨hh₁u.symm, fun hg_uh ↦ ?_⟩
    rcases isGoodPair_iff.mp hg_uh with ⟨p₁, p₂, q, hlp⟩
    have hp₁_eq : p₁ = {u, v₃, h₃} := by
      rcases hu_all p₁ hlp.mem_edges_left hlp.mem_left with h1 | h2 | h3
      · exact absurd (h1 ▸ by simp) hlp.notMem_left
      · exact absurd (h2 ▸ by simp) hlp.notMem_left
      · exact h3
    have hv₁_mem := hlp.mem_union_of_not_embeds hsat.not_embeds
      (show ({u, h₁, v₁} : Finset V) ∈ G.edges by rwa [triple_perm₁₃₂])
    have hv₁_p₂ : v₁ ∈ p₂ := (mem_union.mp hv₁_mem).resolve_left fun h1 ↦ by
      rw [hp₁_eq] at h1
      simp [huv₁.symm, hv₁v₃, ne_of_mem_low_mem_nonLow (isKFlat_iff.mp hfv₁).1 hh₃M] at h1
    exact hlp.notMem_right (eq_of_codegree_eq_one hcod_h1v1 hlp.mem_edges_right he₁
      hlp.mem_right hv₁_p₂ (by simp) (by simp) ▸ by simp)
  exact ⟨⟨h₁, h₃, v₁, v₂, v₃, hh₁Hub, hh₁M, hh₃M, huL, (isKFlat_iff.mp hfv₁).1,
    (isKFlat_iff.mp hfv₂).1, hv₃L, hdv₁, hdv₂, hcod_h1v1, hcod_h2v2, hcod_v1u, hcod_v2u,
    hgood_h1v1, hbad_ux, hh₁h₃, hv₁₂, huv₁, huv₂, he₁, he₂, he₃G, hu_all, hv₁_other, hv₂_other⟩⟩

private lemma r7_v1_inj_and_large [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x : V} {X : Finset V}
    (hl : 9 ≤ l) (hn : 10 * l ^ 3 ≤ Fintype.card V) (hcard : Fintype.card V < #X * l)
    (cfg : ∀ u : X, R7Config G l u.1) (hx_eq : ∀ u : X, (cfg u).x = x) :
    8 * l ^ 2 < #X.attach ∧ Set.InjOn (fun u : X ↦ (cfg u).v₁) X.attach := by
  have hX_gt : 10 * l ^ 2 < #X := by nlinarith
  have hFatt : #X.attach = #X := card_attach
  refine ⟨by nlinarith, fun u₁ _ u₂ _ hvEq ↦ ?_⟩
  dsimp only at hvEq
  have hxM0 : x ∈ nonLowVertices G l := hx_eq u₁ ▸ (cfg u₁).x_nonLow
  have heEq := eq_of_codegree_eq_one (hx_eq u₁ ▸ (cfg u₁).cod_xv₁)
    (hx_eq u₁ ▸ (cfg u₁).edge₁) (hvEq ▸ hx_eq u₂ ▸ (cfg u₂).edge₁)
    (by simp) (by simp) (by simp) (by simp)
  have hm : u₁.1 ∈ ({u₂.1, (cfg u₁).v₁, x} : Finset V) := heEq ▸ by simp
  exact Subtype.ext
    (by simpa [(cfg u₁).uv₁_ne, ne_of_mem_low_mem_nonLow (cfg u₁).u_low hxM0] using hm)

private lemma r7_find_v1v2_link [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (C : R7Config G l u) :
    ∃ w ∈ lowVertices G l, ({C.v₁, C.v₂, w} : Finset V) ∈ G.edges ∧ w ∉ openNhbd G {C.x} ∧
      ∃ f₁ f₂ q, IsLink G C.v₁ C.v₂ f₁ f₂ q ∧ C.x ∉ f₁ ∧ C.x ∉ f₂ ∧ w ∈ f₁ ∪ f₂ := by
  rcases C with ⟨x, h₃, v₁, v₂, v₃, _, hxM, hh₃M, huL, hv₁L, hv₂L, hv₃L, _, _,
    hcod_xv₁, hcod_xv₂, hcod_v₁u, hcod_v₂u, hgood_xv₁, _, hxh₃, hv₁₂, huv₁, huv₂,
    he₁, he₂, _, hu_all, hv₁_other, _⟩
  have hxu : x ≠ u := (ne_of_mem_low_mem_nonLow huL hxM).symm
  have hxv₁ : x ≠ v₁ := (ne_of_mem_low_mem_nonLow hv₁L hxM).symm
  have hxv₂ : x ≠ v₂ := (ne_of_mem_low_mem_nonLow hv₂L hxM).symm
  have hxv₃ : x ≠ v₃ := (ne_of_mem_low_mem_nonLow hv₃L hxM).symm
  rcases isGoodPair_iff.mp hgood_xv₁.symm with ⟨g₁, g₂, c, hlg⟩
  have hu_mem_g := hlg.mem_union_of_not_embeds hsat.not_embeds
    (show ({v₁, x, u} : Finset V) ∈ G.edges by rw [triple_perm₂₃₁]; exact he₁)
  have hu_not_g₁ : u ∉ g₁ := fun hu1 ↦ hlg.notMem_left
    (eq_of_codegree_eq_one hcod_v₁u hlg.mem_edges_left he₁ hlg.mem_left hu1 (by simp) (by simp)
      ▸ by simp)
  have hg₂_eq : g₂ = {u, v₂, x} := by
    rcases hu_all g₂ hlg.mem_edges_right ((mem_union.mp hu_mem_g).resolve_left hu_not_g₁) with
      h1 | h2 | h3
    · exact absurd (h1 ▸ by simp) hlg.notMem_right
    · exact h2
    · exact absurd h3 (triple_ne_of_notMem hlg.mem_right hxu hxv₃ hxh₃)
  have hc_eq : c = v₂ := by
    have hcg₂ : c ∈ ({u, v₂, x} : Finset V) :=
      hg₂_eq ▸ (mem_inter.mp (hlg.inter_eq ▸ mem_singleton_self c)).2
    have hcg₁ : c ∈ g₁ := (mem_inter.mp (hlg.inter_eq ▸ mem_singleton_self c)).1
    simp only [mem_insert, mem_singleton] at hcg₂
    rcases hcg₂ with rfl | rfl | rfl
    · exact absurd hcg₁ hu_not_g₁
    · rfl
    · exact absurd hcg₁ hlg.notMem_left
  rw [hc_eq] at hlg
  have hv₂_g₁ : v₂ ∈ g₁ := (mem_inter.mp (hlg.inter_eq ▸ mem_singleton_self v₂)).1
  rcases exists_third_of_mem_edges hlg.mem_edges_left hlg.mem_left hv₂_g₁ hv₁₂ with
    ⟨w, hwv₁, hwv₂, hg₁_eq⟩
  have he_g₁ : ({v₁, v₂, w} : Finset V) ∈ G.edges := hg₁_eq ▸ hlg.mem_edges_left
  have hwu : w ≠ u := fun hEq ↦ hu_not_g₁ (hg₁_eq ▸ hEq ▸ by simp)
  have hwx : w ≠ x := fun hEq ↦ hlg.notMem_left (hg₁_eq ▸ hEq ▸ by simp)
  have hwL : w ∈ lowVertices G l := hv₁_other {v₁, v₂, w} he_g₁ (by simp)
    (triple_ne_of_notMem (by simp) huv₁ huv₂ hwu.symm).symm (by simp)
  have hw_not_Nx : w ∉ openNhbd G {x} := by
    intro hwNx
    rcases mem_openNhbd_singleton_iff.mp hwNx with ⟨_, e₄, he₄G, hwe₄, hxe₄⟩
    rcases exists_third_of_mem_edges he₄G hxe₄ hwe₄ hwx.symm with ⟨w₁, hw₁x, hw₁w, rfl⟩
    have hw₁v₁ : w₁ ≠ v₁ := fun hEq ↦ triple_ne_of_notMem (by simp) hwu hwv₁ hwx
      (eq_of_codegree_eq_one hcod_xv₁ he₄G he₁ (by simp) (by simp [hEq]) (by simp) (by simp))
    have hw₁v₂ : w₁ ≠ v₂ := fun hEq ↦ triple_ne_of_notMem (by simp) hwu hwv₂ hwx
      (eq_of_codegree_eq_one hcod_xv₂ he₄G he₂ (by simp) (by simp [hEq]) (by simp) (by simp))
    have hw₁u : w₁ ≠ u := fun hEq ↦ by
      rcases hu_all _ he₄G (by simp [hEq]) with h1 | h2 | h3
      · exact triple_ne_of_notMem (by simp) hwu hwv₁ hwx h1
      · exact triple_ne_of_notMem (by simp) hwu hwv₂ hwx h2
      · exact triple_ne_of_notMem (by simp) hxu hxv₃ hxh₃ h3
    have hlink_xv₁ := isLink_triples hxv₁ hwx.symm hwv₁.symm hxv₂ hw₁v₁.symm hw₁v₂ he₄G
      (by rw [triple_perm₁₃₂]; exact he_g₁)
    exact hsat.not_embeds (hlink_xv₁.embeds_looseCycle_of_edge
      (show ({x, v₁, u} : Finset V) ∈ G.edges by rw [triple_perm₂₃₁, triple_perm₁₃₂]; exact he₁)
      (by rw [mem_union, not_or]
          exact ⟨by simp [hxu.symm, hwu.symm, hw₁u.symm], by simp [huv₁, huv₂, hwu.symm]⟩))
  have he₅_not : ({x, v₁, v₂} : Finset V) ∉ G.edges := fun hm ↦
    triple_ne_of_notMem (by simp) hxu.symm huv₁ huv₂
      (eq_of_codegree_eq_one hcod_xv₁ hm he₁ (by simp) (by simp) (by simp) (by simp)).symm
  have hno_xv : ∀ v v' : V, ({u, v, x} : Finset V) ∈ G.edges → G.codegree {v, u} = 1 →
      (∀ g ∈ G.edges, u ∈ g → g = {u, v, x} ∨ g = {u, v', x} ∨ g = {u, v₃, h₃}) →
      ∀ f₁ f₂ q, IsLink G x v f₁ f₂ q → v' ∉ f₁ → False :=
    fun v v' he_v hcod_vu hu_all' f₁ f₂ q hlf hv'1 ↦ by
      have hu_mem := hlf.mem_union_of_not_embeds hsat.not_embeds
        (show ({x, v, u} : Finset V) ∈ G.edges by rw [triple_perm₂₃₁, triple_perm₁₃₂]; exact he_v)
      have hu_not_f₂ : u ∉ f₂ := fun hu2 ↦ hlf.notMem_right
        (eq_of_codegree_eq_one hcod_vu hlf.mem_edges_right he_v hlf.mem_right hu2
          (by simp) (by simp) ▸ by simp)
      rcases hu_all' f₁ hlf.mem_edges_left ((mem_union.mp hu_mem).resolve_right hu_not_f₂) with
        h1 | h2 | h3
      · exact hlf.notMem_left (h1 ▸ by simp)
      · exact hv'1 (h2 ▸ by simp)
      · exact triple_ne_of_notMem hlf.mem_left hxu hxv₃ hxh₃ h3
  rcases exists_isLink_of_notMem hsat hxv₁ hxv₂ hv₁₂ he₅_not with
    ⟨f₁, f₂, q, hlf, hv21, _⟩ | ⟨f₁, f₂, q, hlf, hv11, _⟩ | ⟨f₁, f₂, q, hlf, hx1, hx2⟩
  · exact absurd (hno_xv v₁ v₂ he₁ hcod_v₁u hu_all f₁ f₂ q hlf hv21) id
  · exact absurd (hno_xv v₂ v₁ he₂ hcod_v₂u (fun g hg hu ↦ by
      rcases hu_all g hg hu with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)) f₁ f₂ q hlf hv11) id
  · exact ⟨w, hwL, he_g₁, hw_not_Nx, f₁, f₂, q, hlf, hx1, hx2,
      hlf.mem_union_of_not_embeds hsat.not_embeds he_g₁⟩

private lemma r7_case_center_w_absurd [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x u₀ a b w w₁ : V} {fa fb : Finset V}
    {X : Finset V} {X₁ : Finset X}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l)
    (cfg : ∀ u : X, R7Config G l u.1) (hx_eq : ∀ u : X, (cfg u).x = x)
    (hX₁_card : 8 * l ^ 2 < #X₁) (hv₁_inj : Set.InjOn (fun u : X ↦ (cfg u).v₁) X₁)
    (hwL : w ∈ lowVertices G l) (hw₁L : w₁ ∈ lowVertices G l)
    (hw_not_Nx : w ∉ openNhbd G {x}) (hw₁_not_Nx : w₁ ∉ openNhbd G {x})
    (hwa : w ≠ a) (hwx : w ≠ x) (hwu : w ≠ u₀)
    (hw₁a : w₁ ≠ a) (hw₁b : w₁ ≠ b) (hw₁x : w₁ ≠ x) (hw₁u : w₁ ≠ u₀) (hw₁w : w₁ ≠ w)
    (hlab : IsLink G a b fa fb w) (hfa_eq : fa = {a, w, w₁})
    (ha_edges : ∀ g ∈ G.edges, a ∈ g → g = {u₀, a, x} ∨ g = {a, b, w} ∨ g = fa)
    (hb_edges : ∀ g ∈ G.edges, b ∈ g → g = {u₀, b, x} ∨ g = {a, b, w} ∨ g = fb) : False := by
  have hw₁_not_fb : w₁ ∉ fb := fun hw₁fb ↦ by
    have hm : w₁ ∈ fa ∩ fb := mem_inter.mpr ⟨hfa_eq ▸ by simp, hw₁fb⟩
    rw [hlab.inter_eq, mem_singleton] at hm; exact hw₁w hm
  let BadW := X₁.filter fun u' ↦ (cfg u').v₁ ∈ twoStepLowNhbd G l w ∪ twoStepLowNhbd G l w₁
  have hBadW_le : #BadW ≤ 8 * l ^ 2 := by
    have h1 : #BadW ≤ #(twoStepLowNhbd G l w ∪ twoStepLowNhbd G l w₁) :=
      card_le_card_of_injOn (fun u' : X ↦ (cfg u').v₁) (fun _ hu ↦ (mem_filter.mp hu).2)
        (fun u₁ hu₁ u₂ hu₂ hEq ↦ hv₁_inj (mem_filter.mp hu₁).1 (mem_filter.mp hu₂).1 hEq)
    have h2 := card_union_le (twoStepLowNhbd G l w) (twoStepLowNhbd G l w₁)
    have h3 := card_twoStepLowNhbd_le hwL (by omega)
    have h4 := card_twoStepLowNhbd_le hw₁L (by omega); omega
  rcases exists_mem_sdiff_of_card_lt (by omega : #BadW < #X₁) with ⟨u', hu'1, hu'not⟩
  have hv₁'_not2 : (cfg u').v₁ ∉ twoStepLowNhbd G l w ∧ (cfg u').v₁ ∉ twoStepLowNhbd G l w₁ := by
    have hnot : (cfg u').v₁ ∉ twoStepLowNhbd G l w ∪ twoStepLowNhbd G l w₁ := fun hm ↦
      hu'not (mem_filter.mpr ⟨hu'1, hm⟩)
    rwa [mem_union, not_or] at hnot
  have hno_z_v₁' : ∀ z : V, (cfg u').v₁ ∉ twoStepLowNhbd G l z → z ∉ openNhbd G {x} →
      z ≠ (cfg u').v₁ ∧ ∀ j₁ j₂ q', IsLink G z (cfg u').v₁ j₁ j₂ q' → False :=
    fun z hzNot hzNotNx ↦
      ⟨fun hEq ↦ hzNot (subset_closedNhbd G _ (by simp [hEq])), fun j₁ j₂ q' hlj ↦ by
        have hqj₁ : q' ∈ j₁ := (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).1
        have hqj₂ : q' ∈ j₂ := (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).2
        have hq'z : q' ≠ z := fun hEq ↦ hlj.notMem_right (hEq ▸ hqj₂)
        by_cases hq'L : q' ∈ lowVertices G l
        · exact hzNot (mem_closedNhbd_of_edge hlj.mem_edges_right hlj.mem_right hqj₂
            (mem_insert_of_mem (mem_inter.mpr ⟨mem_openNhbd_singleton_iff.mpr
              ⟨hq'z, j₁, hlj.mem_edges_left, hqj₁, hlj.mem_left⟩, hq'L⟩)))
        · have hq'M : q' ∈ nonLowVertices G l := by
            rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ q', hq'L⟩
          have hq'x : q' = x := by
            by_contra hne
            have hsub := (cfg u').v₁_other_low j₂ hlj.mem_edges_right hlj.mem_right (fun hEq ↦ by
              have hm : q' ∈ ({u'.1, (cfg u').v₁, x} : Finset V) := hx_eq u' ▸ hEq ▸ hqj₂
              simp [(ne_of_mem_low_mem_nonLow (cfg u').u_low hq'M).symm,
                (ne_of_mem_low_mem_nonLow (cfg u').v₁_low hq'M).symm, hne] at hm)
            exact ne_of_mem_low_mem_nonLow (hsub hqj₂) hq'M rfl
          exact hzNotNx (mem_openNhbd_singleton_iff.mpr ⟨hq'x ▸ hq'z.symm, j₁,
            hlj.mem_edges_left, hlj.mem_left, hq'x ▸ hqj₁⟩)⟩
  have hvw := hno_z_v₁' w hv₁'_not2.1 hw_not_Nx
  have hvw₁ := hno_z_v₁' w₁ hv₁'_not2.2 hw₁_not_Nx
  have hnot_e7 : ({w, w₁, (cfg u').v₁} : Finset V) ∉ G.edges := fun hm ↦
    hv₁'_not2.1 (mem_closedNhbd_of_edge hm (x := (cfg u').v₁) (y := w) (by simp) (by simp)
      (by simp))
  rcases exists_isLink_of_notMem hsat hw₁w.symm hvw.1 hvw₁.1 hnot_e7 with
    ⟨j₁, j₂, q', hlj, _, _⟩ | ⟨j₁, j₂, q', hlj, _, _⟩ | ⟨j₁, j₂, q', hlj, _, _⟩
  · have ha_mem := hlj.mem_union_of_not_embeds hsat.not_embeds
      (show ({w, w₁, a} : Finset V) ∈ G.edges by
        rw [triple_perm₂₃₁, ← hfa_eq]; exact hlab.mem_edges_left)
    have ha_not_j₂ : a ∉ j₂ := fun haj₂ ↦ by
      rcases ha_edges j₂ hlj.mem_edges_right haj₂ with h1 | h2 | h3
      · exact triple_ne_of_notMem hlj.mem_right hw₁u hw₁a hw₁x h1
      · exact triple_ne_of_notMem hlj.mem_right hw₁a hw₁b hw₁w h2
      · exact hlj.notMem_right (h3 ▸ hfa_eq ▸ by simp)
    have hj₁_eq : j₁ = {a, b, w} := by
      rcases ha_edges j₁ hlj.mem_edges_left ((mem_union.mp ha_mem).resolve_right ha_not_j₂) with
        h1 | h2 | h3
      · exact absurd h1 (triple_ne_of_notMem hlj.mem_left hwu hwa hwx)
      · exact h2
      · exact absurd (h3 ▸ hfa_eq ▸ by simp) hlj.notMem_left
    have hq'_eq_b : q' = b := by
      have hq'j₁ : q' ∈ ({a, b, w} : Finset V) :=
        hj₁_eq ▸ (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).1
      have hq'j₂ : q' ∈ j₂ := (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).2
      simp only [mem_insert, mem_singleton] at hq'j₁
      rcases hq'j₁ with rfl | rfl | rfl
      · exact absurd hq'j₂ ha_not_j₂
      · rfl
      · exact absurd hq'j₂ hlj.notMem_right
    have hbj₂ : b ∈ j₂ := hq'_eq_b ▸ (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).2
    rcases hb_edges j₂ hlj.mem_edges_right hbj₂ with h1 | h2 | h3
    · exact triple_ne_of_notMem hlj.mem_right hw₁u hw₁b hw₁x h1
    · exact triple_ne_of_notMem hlj.mem_right hw₁a hw₁b hw₁w h2
    · exact hw₁_not_fb (h3 ▸ hlj.mem_right)
  · exact hvw.2 j₁ j₂ q' hlj
  · exact hvw₁.2 j₁ j₂ q' hlj

private lemma r7_case_center_w1_absurd [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x h₃ u₀ v₃ a b w w₁ : V} {fa fb : Finset V}
    (hsat : G.IsSaturated (looseCycle 3 3))
    (hh₃M : h₃ ∈ nonLowVertices G l) (hbL : b ∈ lowVertices G l)
    (hwL : w ∈ lowVertices G l) (hw₁L : w₁ ∈ lowVertices G l)
    (hw_not_Nx : w ∉ openNhbd G {x}) (hw₁_not_Nx : w₁ ∉ openNhbd G {x})
    (hab : a ≠ b) (hxu : x ≠ u₀) (hxb : x ≠ b) (hub : u₀ ≠ b)
    (hwa : w ≠ a) (hwx : w ≠ x) (hwu : w ≠ u₀)
    (hw₁a : w₁ ≠ a) (hw₁b : w₁ ≠ b) (hw₁x : w₁ ≠ x) (hw₁u : w₁ ≠ u₀) (hw₁w : w₁ ≠ w)
    (hlab : IsLink G a b fa fb w₁) (hfa_eq : fa = {a, w, w₁})
    (ha_edges : ∀ g ∈ G.edges, a ∈ g → g = {u₀, a, x} ∨ g = {a, b, w} ∨ g = fa)
    (hb_edges : ∀ g ∈ G.edges, b ∈ g → g = {u₀, b, x} ∨ g = {a, b, w} ∨ g = fb)
    (hb_other : ∀ g ∈ G.edges, b ∈ g → g ≠ {u₀, b, x} → g ⊆ lowVertices G l)
    (hu_all : ∀ g ∈ G.edges, u₀ ∈ g → g = {u₀, a, x} ∨ g = {u₀, b, x} ∨ g = {u₀, v₃, h₃}) :
    False := by
  have hw₁_fb : w₁ ∈ fb := (mem_inter.mp (hlab.inter_eq ▸ mem_singleton_self w₁)).2
  rcases exists_third_of_mem_edges hlab.mem_edges_right hw₁_fb hlab.mem_right hw₁b with
    ⟨w₃, hw₃w₁, hw₃b, hfb_eq⟩
  have hw₃x : w₃ ≠ x := fun hEq ↦ hw₁_not_Nx (mem_openNhbd_singleton_iff.mpr
    ⟨hw₁x, fb, hlab.mem_edges_right, hw₁_fb, hfb_eq ▸ hEq ▸ by simp⟩)
  have he₈_not : ({a, w₁, b} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases ha_edges _ hm (by simp) with h1 | h2 | h3
    · exact triple_ne_of_notMem (by simp) hw₁u hw₁a hw₁x h1
    · exact triple_ne_of_notMem (by simp) hw₁a hw₁b hw₁w h2
    · exact hlab.notMem_left (h3 ▸ by simp)
  rcases exists_isLink_of_notMem hsat hw₁a.symm hab hw₁b he₈_not with
    ⟨j₁, j₂, q', hlj, hb1, hb2⟩ | ⟨j₁, j₂, q', hlj, hw₁1, hw₁2⟩ | ⟨j₁, j₂, q', hlj, ha1, ha2⟩
  · have hj₁_eq : j₁ = {u₀, a, x} := by
      rcases ha_edges j₁ hlj.mem_edges_left hlj.mem_left with h1 | h2 | h3
      exacts [h1, absurd (h2 ▸ by simp) hb1, absurd (h3 ▸ hfa_eq ▸ by simp) hlj.notMem_left]
    have hw_mem := hlj.mem_union_of_not_embeds hsat.not_embeds
      (show ({a, w₁, w} : Finset V) ∈ G.edges by
        rw [triple_perm₁₃₂, ← hfa_eq]; exact hlab.mem_edges_left)
    have hw_j₂ : w ∈ j₂ := (mem_union.mp hw_mem).resolve_left fun h1 ↦ by
      rw [hj₁_eq] at h1; simp [hwu, hwa, hwx] at h1
    have hq'j₁ : q' ∈ ({u₀, a, x} : Finset V) :=
      hj₁_eq ▸ (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).1
    have hq'j₂ : q' ∈ j₂ := (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).2
    simp only [mem_insert, mem_singleton] at hq'j₁
    rcases hq'j₁ with hq | hq | hq
    · rcases hu_all j₂ hlj.mem_edges_right (hq ▸ hq'j₂) with h1 | h2 | h3
      · exact absurd (h1 ▸ by simp) hlj.notMem_right
      · exact absurd (h2 ▸ by simp) hb2
      · have hm1 : w₁ ∈ ({u₀, v₃, h₃} : Finset V) := h3 ▸ hlj.mem_right
        have hm2 : w ∈ ({u₀, v₃, h₃} : Finset V) := h3 ▸ hw_j₂
        have he1 : w₁ = v₃ := by simpa [hw₁u, ne_of_mem_low_mem_nonLow hw₁L hh₃M] using hm1
        have he2 : w = v₃ := by simpa [hwu, ne_of_mem_low_mem_nonLow hwL hh₃M] using hm2
        exact hw₁w (he1.trans he2.symm)
    · exact hlj.notMem_right (hq ▸ hq'j₂)
    · exact hw_not_Nx (mem_openNhbd_singleton_iff.mpr
        ⟨hwx, j₂, hlj.mem_edges_right, hw_j₂, hq ▸ hq'j₂⟩)
  · have hj₁_eq : j₁ = {u₀, a, x} := by
      rcases ha_edges j₁ hlj.mem_edges_left hlj.mem_left with h1 | h2 | h3
      exacts [h1, absurd (h2 ▸ by simp) hlj.notMem_left, absurd (h3 ▸ hfa_eq ▸ by simp) hw₁1]
    have hj₂_eq : j₂ = {u₀, b, x} := by
      rcases hb_edges j₂ hlj.mem_edges_right hlj.mem_right with h1 | h2 | h3
      exacts [h1, absurd (h2 ▸ by simp) hlj.notMem_right, absurd (h3 ▸ hfb_eq ▸ by simp) hw₁2]
    have h2in : u₀ ∈ j₁ ∩ j₂ ∧ x ∈ j₁ ∩ j₂ :=
      ⟨mem_inter.mpr ⟨hj₁_eq ▸ by simp, hj₂_eq ▸ by simp⟩,
       mem_inter.mpr ⟨hj₁_eq ▸ by simp, hj₂_eq ▸ by simp⟩⟩
    rw [hlj.inter_eq, mem_singleton, mem_singleton] at h2in; exact hxu (h2in.2.trans h2in.1.symm)
  · have hj₂_eq : j₂ = {u₀, b, x} := by
      rcases hb_edges j₂ hlj.mem_edges_right hlj.mem_right with h1 | h2 | h3
      exacts [h1, absurd (h2 ▸ by simp) ha2, absurd (h3 ▸ hfb_eq ▸ by simp) hlj.notMem_right]
    have hq'j₁ : q' ∈ j₁ := (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).1
    have hq'j₂ : q' ∈ ({u₀, b, x} : Finset V) :=
      hj₂_eq ▸ (mem_inter.mp (hlj.inter_eq ▸ mem_singleton_self q')).2
    simp only [mem_insert, mem_singleton] at hq'j₂
    rcases hq'j₂ with hq | hq | hq
    · rcases hu_all j₁ hlj.mem_edges_left (hq ▸ hq'j₁) with h1 | h2 | h3
      · exact absurd (h1 ▸ by simp) ha1
      · exact absurd (h2 ▸ by simp) hlj.notMem_left
      · have hm : w₁ ∈ ({u₀, v₃, h₃} : Finset V) := h3 ▸ hlj.mem_left
        have hw₁_eq_v₃ : w₁ = v₃ := by simpa [hw₁u, ne_of_mem_low_mem_nonLow hw₁L hh₃M] using hm
        have hw₃_mem := hlj.mem_union_of_not_embeds hsat.not_embeds
          (by rw [← hfb_eq]; exact hlab.mem_edges_right)
        have hw₃_j₁ : w₃ ∈ j₁ := by
          rcases mem_union.mp hw₃_mem with h_in | h_in
          · exact h_in
          · rw [hj₂_eq] at h_in
            have hw3u : w₃ = u₀ := by simpa [hw₃b, hw₃x] using h_in
            exact hw3u ▸ hq ▸ hq'j₁
        have hm2 : w₃ ∈ ({u₀, v₃, h₃} : Finset V) := h3 ▸ hw₃_j₁
        simp only [mem_insert, mem_singleton] at hm2
        rcases hm2 with hw3eq | hw3eq | hw3eq
        · rcases hu_all _ (hfb_eq ▸ hlab.mem_edges_right) (by simp [hw3eq]) with ha' | ha' | ha'
          · exact triple_ne_of_notMem (by simp) hub.symm hab.symm hxb.symm ha'
          · exact triple_ne_of_notMem (by simp) hw₁u hw₁b hw₁x ha'
          · exact triple_ne_of_notMem (by simp) hub.symm (hw₁_eq_v₃ ▸ hw₁b.symm)
              (ne_of_mem_low_mem_nonLow hbL hh₃M) ha'
        · exact hw₃w₁ (hw3eq.trans hw₁_eq_v₃.symm)
        · exact ne_of_mem_low_mem_nonLow (hb_other _ (hfb_eq ▸ hlab.mem_edges_right) (by simp)
            (triple_ne_of_notMem (by simp) hw₁x.symm hxb hw₃x.symm).symm (by simp [hw3eq])) hh₃M rfl
    · exact hlj.notMem_left (hq ▸ hq'j₁)
    · exact hw₁_not_Nx (mem_openNhbd_singleton_iff.mpr ⟨hw₁x, j₁, hlj.mem_edges_left,
        hlj.mem_left, hq ▸ hq'j₁⟩)

private lemma r7_w_in_left_absurd [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x h₃ u₀ v₃ a b w : V} {fa fb : Finset V} {c' : V}
    {X : Finset V} {X₁ : Finset X}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l)
    (hxM : x ∈ nonLowVertices G l) (hh₃M : h₃ ∈ nonLowVertices G l)
    (cfg : ∀ u : X, R7Config G l u.1) (hx_eq : ∀ u : X, (cfg u).x = x)
    (hX₁_card : 8 * l ^ 2 < #X₁) (hv₁_inj : Set.InjOn (fun u : X ↦ (cfg u).v₁) X₁)
    (huL : u₀ ∈ lowVertices G l) (haL : a ∈ lowVertices G l) (hbL : b ∈ lowVertices G l)
    (hv₃L : v₃ ∈ lowVertices G l) (hwL : w ∈ lowVertices G l) (hw_not_Nx : w ∉ openNhbd G {x})
    (hxh₃ : x ≠ h₃) (hab : a ≠ b) (hda : G.degree a = 3) (hdb : G.degree b = 3)
    (hcod_xa : G.codegree {x, a} = 1) (hcod_au : G.codegree {a, u₀} = 1)
    (he_a : ({u₀, a, x} : Finset V) ∈ G.edges) (he_b : ({u₀, b, x} : Finset V) ∈ G.edges)
    (he_abw : ({a, b, w} : Finset V) ∈ G.edges)
    (ha_other : ∀ g ∈ G.edges, a ∈ g → g ≠ {u₀, a, x} → g ⊆ lowVertices G l)
    (hb_other : ∀ g ∈ G.edges, b ∈ g → g ≠ {u₀, b, x} → g ⊆ lowVertices G l)
    (hu_all : ∀ g ∈ G.edges, u₀ ∈ g → g = {u₀, a, x} ∨ g = {u₀, b, x} ∨ g = {u₀, v₃, h₃})
    (hlab : IsLink G a b fa fb c') (hxa_not : x ∉ fa) (hxb_not : x ∉ fb) (hw_fa : w ∈ fa) :
    False := by
  have hxu : x ≠ u₀ := (ne_of_mem_low_mem_nonLow huL hxM).symm
  have hxa : x ≠ a := (ne_of_mem_low_mem_nonLow haL hxM).symm
  have hxb : x ≠ b := (ne_of_mem_low_mem_nonLow hbL hxM).symm
  have hxv₃ : x ≠ v₃ := (ne_of_mem_low_mem_nonLow hv₃L hxM).symm
  have hwx : w ≠ x := ne_of_mem_low_mem_nonLow hwL hxM
  have hua : u₀ ≠ a := (ne_of_triple_edge he_a).1
  have hub : u₀ ≠ b := (ne_of_triple_edge he_b).1
  have hwa : w ≠ a := (ne_of_triple_edge he_abw).2.1.symm
  have hwu : w ≠ u₀ := fun hEq ↦ triple_ne_of_notMem (by simp) hxa hxb hwx.symm
    (eq_of_codegree_eq_one hcod_au he_abw he_a (by simp) (by simp [hEq]) (by simp) (by simp)).symm
  rcases exists_third_of_mem_edges hlab.mem_edges_left hlab.mem_left hw_fa hwa.symm with
    ⟨w₁, hw₁a, hw₁w, hfa_eq⟩
  have hw₁b : w₁ ≠ b := fun hEq ↦ hlab.notMem_left (hfa_eq ▸ hEq ▸ by simp)
  have hw₁x : w₁ ≠ x := fun hEq ↦ hxa_not (hfa_eq ▸ hEq ▸ by simp)
  have hw₁u : w₁ ≠ u₀ := fun hEq ↦ hxa_not
    (eq_of_codegree_eq_one hcod_au hlab.mem_edges_left he_a hlab.mem_left
      (hfa_eq ▸ hEq ▸ by simp) (by simp) (by simp) ▸ by simp)
  have hfa_ne_hea : fa ≠ {u₀, a, x} := fun hEq ↦ hxa_not (hEq ▸ by simp)
  have ha_edges := edges_of_degree_three_known hda he_a (by simp) he_abw (by simp)
    hlab.mem_edges_left hlab.mem_left (triple_ne_of_notMem (by simp) hxa hxb hwx.symm)
    hfa_ne_hea (fun hEq ↦ hlab.notMem_left (hEq ▸ by simp))
  have hb_edges := edges_of_degree_three_known hdb he_b (by simp) he_abw (by simp)
    hlab.mem_edges_right hlab.mem_right (triple_ne_of_notMem (by simp) hxa hxb hwx.symm)
    (fun hEq ↦ hxb_not (hEq ▸ by simp)) (fun hEq ↦ hlab.notMem_right (hEq ▸ by simp))
  have hw₁L : w₁ ∈ lowVertices G l :=
    ha_other fa hlab.mem_edges_left hlab.mem_left hfa_ne_hea (hfa_eq ▸ by simp)
  have hw₁_not_Nx : w₁ ∉ openNhbd G {x} := by
    intro hw₁Nx
    rcases mem_openNhbd_singleton_iff.mp hw₁Nx with ⟨_, e₆, he₆G, hw₁e₆, hxe₆⟩
    rcases exists_third_of_mem_edges he₆G hxe₆ hw₁e₆ hw₁x.symm with ⟨w₂, _, hw₂w₁, rfl⟩
    have hw₂w : w₂ ≠ w := fun hEq ↦ hw_not_Nx (mem_openNhbd_singleton_iff.mpr
      ⟨hwx, _, he₆G, by simp [hEq], by simp⟩)
    have hw₂a : w₂ ≠ a := fun hEq ↦ triple_ne_of_notMem (by simp) hw₁u hw₁a hw₁x
      (eq_of_codegree_eq_one hcod_xa he₆G he_a (by simp) (by simp [hEq]) (by simp) (by simp))
    have hw₂u : w₂ ≠ u₀ := fun hEq ↦ by
      rcases hu_all _ he₆G (by simp [hEq]) with h1 | h2 | h3
      · exact triple_ne_of_notMem (by simp) hw₁u hw₁a hw₁x h1
      · exact triple_ne_of_notMem (by simp) hw₁u hw₁b hw₁x h2
      · exact triple_ne_of_notMem (by simp) hxu hxv₃ hxh₃ h3
    have hlink_xa := isLink_triples hxa hw₁x.symm hw₁a.symm hwx.symm hw₂a.symm hw₂w he₆G
      (by rw [triple_perm₁₃₂, ← hfa_eq]; exact hlab.mem_edges_left)
    exact hsat.not_embeds (hlink_xa.embeds_looseCycle_of_edge
      (show ({x, a, u₀} : Finset V) ∈ G.edges by rw [triple_perm₂₃₁, triple_perm₁₃₂]; exact he_a)
      (by rw [mem_union, not_or]
          exact ⟨by simp [hxu.symm, hw₁u.symm, hw₂u.symm], by simp [hua, hw₁u.symm, hwu.symm]⟩))
  have hc'_mem : c' ∈ ({a, w, w₁} : Finset V) :=
    hfa_eq ▸ (mem_inter.mp (hlab.inter_eq ▸ mem_singleton_self c')).1
  simp only [mem_insert, mem_singleton] at hc'_mem
  rcases hc'_mem with hc | hc | hc
  · exact hlab.notMem_right (hc ▸ (mem_inter.mp (hlab.inter_eq ▸ mem_singleton_self c')).2)
  · exact r7_case_center_w_absurd hsat hl cfg hx_eq hX₁_card hv₁_inj hwL hw₁L hw_not_Nx hw₁_not_Nx
      hwa hwx hwu hw₁a hw₁b hw₁x hw₁u hw₁w (hc ▸ hlab) hfa_eq ha_edges hb_edges
  · exact r7_case_center_w1_absurd hsat hh₃M hbL hwL hw₁L hw_not_Nx hw₁_not_Nx hab hxu hxb
      hub hwa hwx hwu hw₁a hw₁b hw₁x hw₁u hw₁w (hc ▸ hlab) hfa_eq ha_edges hb_edges hb_other hu_all

private lemma r7_large_hub_fiber_absurd [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x : V} {X : Finset V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : 10 * l ^ 3 ≤ Fintype.card V)
    (hcard : Fintype.card V < #X * l)
    (cfg : ∀ u : X, R7Config G l u.1) (hx_eq : ∀ u : X, (cfg u).x = x) : False := by
  have hXpos : 0 < #X := by
    by_contra h0; have h0' : #X = 0 := by omega
    rw [h0', zero_mul] at hcard; omega
  rcases card_pos.mp hXpos with ⟨u₀_v, hu₀_m⟩
  let u₀ : X := ⟨u₀_v, hu₀_m⟩
  rcases r7_v1_inj_and_large hl hn hcard cfg hx_eq with ⟨hX₁_card, hv₁_inj⟩
  rcases r7_find_v1v2_link hsat (cfg u₀) with
    ⟨w, hwL, he_g₁, hw_not_Nx, f₁, f₂, q, hlf, hx1, hx2, hw_in_f⟩
  rw [hx_eq u₀] at hw_not_Nx hx1 hx2
  have he₁ : ({u₀.1, (cfg u₀).v₁, x} : Finset V) ∈ G.edges := hx_eq u₀ ▸ (cfg u₀).edge₁
  have he₂ : ({u₀.1, (cfg u₀).v₂, x} : Finset V) ∈ G.edges := hx_eq u₀ ▸ (cfg u₀).edge₂
  have hu_all : ∀ g ∈ G.edges, u₀.1 ∈ g → g = {u₀.1, (cfg u₀).v₁, x} ∨
      g = {u₀.1, (cfg u₀).v₂, x} ∨ g = {u₀.1, (cfg u₀).v₃, (cfg u₀).h₃} :=
    fun g hg hu ↦ by have h := (cfg u₀).u_edges g hg hu; rwa [hx_eq u₀] at h
  rcases mem_union.mp hw_in_f with hw1 | hw2
  · exact r7_w_in_left_absurd hsat hl (hx_eq u₀ ▸ (cfg u₀).x_nonLow) (cfg u₀).h₃_nonLow
      cfg hx_eq hX₁_card hv₁_inj (cfg u₀).u_low (cfg u₀).v₁_low (cfg u₀).v₂_low (cfg u₀).v₃_low
      hwL hw_not_Nx (hx_eq u₀ ▸ (cfg u₀).xh₃_ne) (cfg u₀).v₁v₂_ne (cfg u₀).v₁_deg (cfg u₀).v₂_deg
      (hx_eq u₀ ▸ (cfg u₀).cod_xv₁) (cfg u₀).cod_v₁u he₁ he₂ he_g₁
      (fun g hg hv hne ↦ (cfg u₀).v₁_other_low g hg hv (by rwa [hx_eq u₀]))
      (fun g hg hv hne ↦ (cfg u₀).v₂_other_low g hg hv (by rwa [hx_eq u₀]))
      hu_all hlf hx1 hx2 hw1
  · exact r7_w_in_left_absurd hsat hl (hx_eq u₀ ▸ (cfg u₀).x_nonLow) (cfg u₀).h₃_nonLow
      cfg hx_eq hX₁_card hv₁_inj (cfg u₀).u_low (cfg u₀).v₂_low (cfg u₀).v₁_low (cfg u₀).v₃_low
      hwL hw_not_Nx (hx_eq u₀ ▸ (cfg u₀).xh₃_ne) (cfg u₀).v₁v₂_ne.symm (cfg u₀).v₂_deg
      (cfg u₀).v₁_deg (hx_eq u₀ ▸ (cfg u₀).cod_xv₂) (cfg u₀).cod_v₂u he₂ he₁
      (by rwa [triple_perm₂₁₃])
      (fun g hg hv hne ↦ (cfg u₀).v₂_other_low g hg hv (by rwa [hx_eq u₀]))
      (fun g hg hv hne ↦ (cfg u₀).v₁_other_low g hg hv (by rwa [hx_eq u₀]))
      (fun g hg hu ↦ by
        rcases hu_all g hg hu with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3))
      hlf.symm hx2 hx1 hw2

/-- **Upper bound on `garbageR7`** (natural-number product form): in a `C_3^{(3)}`-saturated
`3`-uniform hypergraph with good hub set `hubSet G l`, `9 ≤ l`, and `10 * l ^ 3 ≤ |V|`, the
number of unsupported `3`-flat `3`-vertices outside `bfR6'` adjacent to at least two `1`-flat
`3`-vertices satisfies `#(garbageR7 G l) * l ≤ 2 * Fintype.card V`. -/
theorem card_garbageR7_mul_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : 10 * l ^ 3 ≤ Fintype.card V) :
    #(garbageR7 G l) * l ≤ 2 * Fintype.card V := by
  have hn3 : l ^ 3 ≤ Fintype.card V := by nlinarith
  let cfg : ∀ u : garbageR7 G l, R7Config G l u.1 := fun u ↦
    Classical.choice (nonempty_r7Config hsat hhub hl hn3 u.2)
  let fiber : V → Finset V := fun x ↦
    ((garbageR7 G l).attach.filter fun u ↦ (cfg u).x = x).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : garbageR7 G l ⊆ (hubSet G l).biUnion fiber := fun u hu ↦
    mem_biUnion.mpr ⟨(cfg ⟨u, hu⟩).x, (cfg ⟨u, hu⟩).x_hub,
      mem_map.mpr ⟨⟨u, hu⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩
  have hfiber_le : ∀ x ∈ hubSet G l, #(fiber x) * l ≤ Fintype.card V := by
    intro x _; by_contra hgt
    have hf_sub : fiber x ⊆ garbageR7 G l := fun u hu ↦ by
      rcases mem_map.mp hu with ⟨u', _, rfl⟩; exact u'.2
    refine r7_large_hub_fiber_absurd (x := x) (X := fiber x) hsat hl hn (by omega)
      (fun u ↦ cfg ⟨u.1, hf_sub u.2⟩) (fun u ↦ ?_)
    rcases mem_map.mp u.2 with ⟨u', hu'f, hval⟩
    exact (congrArg (fun a ↦ (cfg a).x)
      (Subtype.ext hval.symm : (⟨u.1, hf_sub u.2⟩ : _) = u')).trans (mem_filter.mp hu'f).2
  have hhub_le2 : #(hubSet G l) ≤ 2 := (isGoodHubSet_iff.mp hhub).2.1
  calc #(garbageR7 G l) * l
      ≤ #((hubSet G l).biUnion fiber) * l := Nat.mul_le_mul_right l (card_le_card hsub)
    _ ≤ (∑ x ∈ hubSet G l, #(fiber x)) * l := Nat.mul_le_mul_right l card_biUnion_le
    _ = ∑ x ∈ hubSet G l, #(fiber x) * l := sum_mul _ _ _
    _ ≤ ∑ _x ∈ hubSet G l, Fintype.card V := sum_le_sum hfiber_le
    _ = #(hubSet G l) * Fintype.card V := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * Fintype.card V := Nat.mul_le_mul_right _ hhub_le2

/-- **Upper bound on `garbageR7`** (real-valued division form): under the hypotheses of
`card_garbageR7_mul_le`, `(#(garbageR7 G l) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (l : ℝ)`. -/
theorem card_garbageR7_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : 10 * l ^ 3 ≤ Fintype.card V) :
    (#(garbageR7 G l) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (l : ℝ) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  rw [le_div_iff₀ hlR]
  exact_mod_cast card_garbageR7_mul_le hsat hhub hl hn
end GarbageR7Bound
end Papers.arxiv_2202_07149

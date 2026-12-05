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
# Edges of Type `(M, L, 2)`: Garbage Set `R₅`, `(h, 2, 2)` and `(h, 3, 2)` Exclusion

Formalizes Section 4.2 (`Edges of type (M, L, 2)`) of `arXiv:2202.07149`:

1. **Structural bound on `R₅` with `G.codegree {u, t} = 1`**:
   `garbageR5CodegOne`, `card_garbageR5CodegOne_mul_le`, and `card_garbageR5CodegOne_le_real`.
2. **Bad pairs in `(h, 2, 2)` and `(h, 3, 2)` edges**:
   `isBadPair_of_h22_or_h23`.
3. **Absence of tight `2`-path ("house") extensions on `(h, 2, 2)` and `(h, 3, 2)` edges**:
   `not_house_of_h22_or_h23`.
4. **Membership of `(h, 2, 2)` and `(h, 3, 2)` low endpoints in `bfR5'`**:
   `mem_bfR5'_of_h22_or_h23`.

## Main declarations

- `Papers.arxiv_2202_07149.garbageR5CodegOne`, `mem_garbageR5CodegOne_iff`
- `Papers.arxiv_2202_07149.card_garbageR5CodegOne_mul_le`,
  `Papers.arxiv_2202_07149.card_garbageR5CodegOne_le_real`
- `Papers.arxiv_2202_07149.isBadPair_of_h22_or_h23`
- `Papers.arxiv_2202_07149.not_house_of_h22_or_h23`
- `Papers.arxiv_2202_07149.mem_bfR5'_of_h22_or_h23`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 4.2,  (lines 590–620): `garbageR5CodegOne`,
  `card_garbageR5CodegOne_mul_le`, `card_garbageR5CodegOne_le_real`.
- Section 4.2,  (lines 624–636): `isBadPair_of_h22_or_h23`.
- Section 4.2,  (lines 638–651): `not_house_of_h22_or_h23`.
- Section 4.2,  (lines 653–657): `mem_bfR5'_of_h22_or_h23`.

## Formalization Notes

1. In the definition of `R_5` (lines 590–596) and the proof of Lemma 4.10 (, line
   612), the authors implicitly require `G.codegree {u, t} = 1` (so the second edge
   `e'_1 = {t_1, a_1, b_1}` of `t_1` avoids `u_1`, ensuring `{{h, u_1, t_1}, {u_1, a_1, z},
   {t_1, a_1, b_1}}` is a loose `3`-cycle when `z ≠ b_1`). Without `G.codegree {u, t} = 1`, taking
   `V = {h, a, x_0, x_1} ∪ {u_i, t_i : 1 ≤ i ≤ K}` (`K = l ^ 3`) with edges `{a, x_0, x_1}`,
   `{h, u_i, t_i}`, `{a, u_i, t_i}`, `{a, u_i, x_0}`, `{a, u_i, x_1}` gives a `C_3^{(3)}`-saturated
   `3`-graph with `|E| = 4K + 1 ≤ 2|V|`, `bfR4' = ∅`, and `|R_5| = K > 2000 |V| / l`. Every
   downstream invocation of `R_5` (,  Case 3,  Case 2.2,  Case 2.2, and
    Cases 2 and 4.2; plus Case 3.1 of  where `d(u z) = 2` is already contradictory before
    invoking `R_5`)
   independently establishes `d(u t) = 1`.
2. In the proof of Lemma 4.12 (, line 646), `{h, v_1, v_2}`,
   `{v_1, a, b}`, `{h, a, w}` is a typographical slip for `{h, v_2, z}`, `{v_2, a, b}`, `{z, a, w}`,
   which forms the loose `3`-cycle in `G`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Private Combinatorial Helpers -/

section Helpers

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
  · subst h; rw [insert_idem] at hc; have h1 := card_insert_le a {c}; simp at h1; omega
  · subst h; rw [triple_perm₁₃₂, insert_idem] at hc; have h1 := card_insert_le a {b}
    simp at h1; omega
  · subst h; rw [triple_perm₃₁₂, insert_idem] at hc; have h1 := card_insert_le b {a}
    simp at h1; omega

private lemma triple_ne_of_notMem [DecidableEq V] {a b c x : V} {e : Finset V}
    (h : x ∈ e) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : e ≠ {a, b, c} := fun hEq ↦ by
  have hm : x ∈ ({a, b, c} : Finset V) := hEq ▸ h; simp [ha, hb, hc] at hm

private lemma degree_two_edges [DecidableEq V] {G : UniformHypergraph 3 V} {v : V}
    (hd : G.degree v = 2) {e₁ e₂ : Finset V}
    (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ G.edges) (hv₂ : v ∈ e₂) (hne : e₁ ≠ e₂) :
    ∀ g ∈ G.edges, v ∈ g → g = e₁ ∨ g = e₂ := by
  have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ G.incEdges v := by
    intro g hg; simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl <;> exact mem_incEdges_iff.mpr ⟨‹_›, ‹_›⟩
  have hEq := incEdges_eq_of_subset_card hsub (by rw [card_pair hne, hd])
  intro g hg hvg
  have hm : g ∈ ({e₁, e₂} : Finset (Finset V)) := hEq ▸ mem_incEdges_iff.mpr ⟨hg, hvg⟩
  simpa using hm

private lemma exists_second_edge_of_degree_two [DecidableEq V] {G : UniformHypergraph 3 V}
    {v : V} (hd : G.degree v = 2) {e₁ : Finset V} (he₁ : e₁ ∈ G.edges) (hv₁ : v ∈ e₁) :
    ∃ e₂ ∈ G.edges, v ∈ e₂ ∧ e₂ ≠ e₁ ∧ ∀ g ∈ G.edges, v ∈ g → g = e₁ ∨ g = e₂ := by
  have hdiff : #(G.incEdges v \ {e₁}) = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_incEdges_iff.mpr ⟨he₁, hv₁⟩)),
      ← degree_def, hd, card_singleton]
  rcases card_eq_one.mp hdiff with ⟨e₂, he₂Eq⟩
  rcases mem_sdiff.mp (he₂Eq ▸ mem_singleton_self e₂) with ⟨he₂inc, he₂ne⟩
  rcases mem_incEdges_iff.mp he₂inc with ⟨he₂G, hv₂⟩
  have hne : e₂ ≠ e₁ := by simpa using he₂ne
  exact ⟨e₂, he₂G, hv₂, hne, degree_two_edges hd he₁ hv₁ he₂G hv₂ hne.symm⟩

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

private lemma codegree_lt_degree_of_notMem_bfR4 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h v : V}
    (hh : h ∈ nonLowVertices G l) (hv8 : G.degree v ≤ 8) (hvNot4 : v ∉ bfR4 G l) :
    G.codegree {h, v} < G.degree v ∨ G.degree v = 0 := by
  by_cases hd0 : G.degree v = 0
  · exact Or.inr hd0
  · left
    have hle := codegree_pair_le_degree_right G h v
    by_contra hge
    have heq : G.codegree {h, v} = G.degree v := by omega
    have hvNot3' : v ∉ bfR3' G l := fun h3 ↦ hvNot4 ((bfR3'_subset_bfR4 G l) h3)
    exact hvNot4 ((garbageR4_subset_bfR4 G l) (mem_garbageR4_iff.mpr ⟨hv8, hvNot3', h, hh, heq⟩))

end Helpers

/-! ### 2. Lemmas 4.11, 4.12, and Corollary 4.13: `(h, 2, 2)` and `(h, 3, 2)` Edges -/

section LowDegreeEdgesLemmas

variable {V : Type*}

private lemma codegree_v1_v2_eq_one [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hsat : G.IsSaturated (looseCycle 3 3))
    (hn6 : 6 ≤ Fintype.card V) {h v₁ v₂ : V} (hv12 : v₁ ≠ v₂)
    (he : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hdeg : (G.degree v₁ = 2 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 3 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 2 ∧ G.degree v₂ = 3)) :
    G.codegree {v₁, v₂} = 1 := by
  have hpos : 1 ≤ G.codegree {v₁, v₂} := by
    rw [codegree_def]
    exact card_pos.mpr ⟨{h, v₁, v₂}, mem_filter.mpr ⟨he, by simp⟩⟩
  by_contra hne1
  have hge2 : 2 ≤ G.codegree {v₁, v₂} := by omega
  rcases hdeg with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · have hle := codegree_pair_le_degree_right G v₁ v₂
    have h4 := degree_ge_add_two_of_codegree_eq_degree hsat hv12 (by omega) (by omega); omega
  · have hle := codegree_pair_le_degree_right G v₁ v₂
    have h4 := degree_ge_add_two_of_codegree_eq_degree hsat hv12 (by omega) (by omega); omega
  · rw [codegree_comm] at hge2
    have hle := codegree_pair_le_degree_right G v₂ v₁
    have h4 := degree_ge_add_two_of_codegree_eq_degree hsat hv12.symm (by omega) (by omega); omega

private lemma not_isGoodPair_h_endpoint [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hn6 : 6 ≤ Fintype.card V) {h v₁ v₂ : V} (hh : h ∈ nonLowVertices G l)
    (hv12 : v₁ ≠ v₂) (he : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hd1 : G.degree v₁ ≤ 3) (hd2 : G.degree v₂ ≤ 3)
    (hsum : G.degree v₁ + G.degree v₂ ≤ 5) (hmin : G.degree v₁ = 2 ∨ G.degree v₂ = 2)
    (hv2_not4 : v₂ ∉ bfR4 G l) (hgood : IsGoodPair G h v₁) : False := by
  have hdeg3 : (G.degree v₁ = 2 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 3 ∧ G.degree v₂ = 2) ∨ (G.degree v₁ = 2 ∧ G.degree v₂ = 3) := by
    rcases hmin with h1 | h2
    · have : G.degree v₂ = 2 ∨ G.degree v₂ = 3 := by
        have hpos : 1 ≤ G.degree v₂ := by
          rw [degree_def]; exact card_pos.mpr ⟨{h, v₁, v₂}, mem_incEdges_iff.mpr ⟨he, by simp⟩⟩
        by_cases h22 : G.degree v₂ = 1
        · exfalso
          have hcod : G.codegree {h, v₂} = G.degree v₂ := by
            have hle := codegree_pair_le_degree_right G h v₂
            have hp : 1 ≤ G.codegree {h, v₂} := by
              rw [codegree_def]; exact card_pos.mpr ⟨{h, v₁, v₂}, mem_filter.mpr ⟨he, by simp⟩⟩
            omega
          rcases codegree_lt_degree_of_notMem_bfR4 hh (by omega) hv2_not4 with hlt | hd0 <;> omega
        · omega
      rcases this with h2 | h3
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1, h3⟩)
    · have hpos : 1 ≤ G.degree v₁ := by
        rw [degree_def]; exact card_pos.mpr ⟨{h, v₁, v₂}, mem_incEdges_iff.mpr ⟨he, by simp⟩⟩
      have : G.degree v₁ = 1 ∨ G.degree v₁ = 2 ∨ G.degree v₁ = 3 := by omega
      rcases this with h1 | h2' | h3
      · exfalso
        rcases isGoodPair_iff.mp hgood with ⟨f₁, f₂, q, hl⟩
        have hf₂_eq : f₂ = {h, v₁, v₂} := by
          have hsub : ({{h, v₁, v₂}} : Finset (Finset V)) ⊆ G.incEdges v₁ :=
            singleton_subset_iff.mpr (mem_incEdges_iff.mpr ⟨he, by simp⟩)
          have hinc := incEdges_eq_of_subset_card hsub (by rw [card_singleton, h1])
          exact mem_singleton.mp (hinc ▸ mem_incEdges_iff.mpr ⟨hl.mem_edges_right, hl.mem_right⟩)
        exact hl.notMem_right (hf₂_eq ▸ by simp)
      · exact Or.inl ⟨h2', h2⟩
      · exact Or.inr (Or.inl ⟨h3, h2⟩)
  have hcod_v12 := codegree_v1_v2_eq_one hsat hn6 hv12 he hdeg3
  have htri := ne_of_triple_edge he
  rcases isGoodPair_iff.mp hgood with ⟨f₁, f₂, w, hlink⟩
  have hv₂_mem := hlink.mem_union_of_not_embeds hsat.not_embeds he
  have hv₂_not_f₂ : v₂ ∉ f₂ := fun hv₂2 ↦ hlink.notMem_right
    (eq_of_codegree_eq_one hcod_v12 hlink.mem_edges_right he hlink.mem_right hv₂2
      (by simp) (by simp) ▸ by simp)
  have hv₂_f₁ : v₂ ∈ f₁ := (mem_union.mp hv₂_mem).resolve_right hv₂_not_f₂
  have hf₁_ne_he : f₁ ≠ {h, v₁, v₂} := fun hEq ↦ hlink.notMem_left (hEq ▸ by simp)
  have hcod_hv₂_ge2 : 2 ≤ G.codegree {h, v₂} :=
    two_le_codegree_of_two_edges hlink.mem_edges_left he hf₁_ne_he
      hlink.mem_left hv₂_f₁ (by simp) (by simp)
  have hcod_hv₂_lt : G.codegree {h, v₂} < G.degree v₂ := by
    rcases codegree_lt_degree_of_notMem_bfR4 hh (by omega) hv2_not4 with hlt | hd0 <;> omega
  have hdv₂3 : G.degree v₂ = 3 := by omega
  have hdv₁2 : G.degree v₁ = 2 := by omega
  rcases exists_third_of_mem_edges hlink.mem_edges_left hlink.mem_left hv₂_f₁ htri.2.1 with
    ⟨w', hw'h, hw'v₂, hf₁_eq⟩
  have hw_f₁ : w ∈ ({h, v₂, w'} : Finset V) :=
    hf₁_eq ▸ (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self w)).1
  have hw_f₂ : w ∈ f₂ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self w)).2
  have hw_eq_w' : w = w' := by
    simp only [mem_insert, mem_singleton] at hw_f₁
    rcases hw_f₁ with rfl | rfl | rfl
    · exact absurd hw_f₂ hlink.notMem_right
    · exact absurd hw_f₂ hv₂_not_f₂
    · rfl
  subst hw_eq_w'
  have he_hvw : ({h, v₂, w} : Finset V) ∈ G.edges := hf₁_eq ▸ hlink.mem_edges_left
  have hwv₁ : w ≠ v₁ := fun hEq ↦ hlink.notMem_left (hf₁_eq ▸ hEq ▸ by simp)
  rcases exists_third_of_mem_edges hlink.mem_edges_right hlink.mem_right hw_f₂ hwv₁.symm with
    ⟨z, hzv₁, hzw, hf₂_eq⟩
  have he_v₁wz : ({v₁, w, z} : Finset V) ∈ G.edges := hf₂_eq ▸ hlink.mem_edges_right
  have hf₂_ne_he : f₂ ≠ {h, v₁, v₂} := fun hEq ↦ hv₂_not_f₂ (hEq ▸ by simp)
  have hv₁_edges := degree_two_edges hdv₁2 he (by simp) he_v₁wz (by simp) (hf₂_eq ▸ hf₂_ne_he.symm)
  have hv₁v₂w_not : ({v₁, v₂, w} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases hv₁_edges _ hm (by simp) with h1 | h2
    · exact triple_ne_of_notMem (by simp) hw'h hwv₁ hw'v₂ h1
    · exact hv₂_not_f₂ (hf₂_eq.symm ▸ h2 ▸ by simp)
  have hv₁_inter2 : ∀ g ∈ G.edges, v₁ ∈ g → 2 ≤ #(g ∩ {v₁, v₂, w}) := fun g hg hvg ↦ by
    rcases hv₁_edges g hg hvg with rfl | rfl
    · exact one_lt_card.mpr ⟨v₁, by simp, v₂, by simp, hv12⟩
    · exact one_lt_card.mpr ⟨v₁, by simp, w, by simp, hwv₁.symm⟩
  have hcod_v₂w : G.codegree {v₂, w} = 1 := by
    have hpos : 1 ≤ G.codegree {v₂, w} := by
      rw [codegree_def]
      exact card_pos.mpr ⟨{h, v₂, w}, mem_filter.mpr ⟨he_hvw, by simp⟩⟩
    by_contra hne1
    have hge2 : 2 ≤ G.codegree {v₂, w} := by omega
    have hcod_wv₂ : 2 ≤ G.codegree {w, v₂} := by rwa [codegree_comm]
    have hdiff_vw : 0 < #(((G.incEdges v₂).filter (w ∈ ·)) \ {{h, v₂, w}}) := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he_hvw, by simp⟩, by simp⟩)),
        ← codegree_pair_eq_card_filter_incEdges, card_singleton]; omega
    rcases card_pos.mp hdiff_vw with ⟨e₃, he₃m⟩
    rcases mem_sdiff.mp he₃m with ⟨he₃f, he₃ne⟩
    rcases mem_filter.mp he₃f with ⟨he₃inc, hwe₃⟩
    rcases mem_incEdges_iff.mp he₃inc with ⟨he₃G, hv₂e₃⟩
    have he₃_ne1 : e₃ ≠ {h, v₁, v₂} := fun hEq ↦ hw'h (by
      have hm : w ∈ ({h, v₁, v₂} : Finset V) := hEq ▸ hwe₃
      simpa [hwv₁, hw'v₂] using hm)
    have he₃_ne2 : e₃ ≠ {h, v₂, w} := by simpa using he₃ne
    rcases exists_third_edge_of_degree_three hdv₂3 he (by simp) he_hvw (by simp)
        (hf₁_eq ▸ hf₁_ne_he.symm) with ⟨e₃', _, _, _, _, hv₂_all⟩
    have hv₂_inter2 : ∀ g ∈ G.edges, v₂ ∈ g → 2 ≤ #(g ∩ {v₁, v₂, w}) := fun g hg hvg ↦ by
      have he₃_eq : e₃' = e₃ := by
        rcases hv₂_all e₃ he₃G hv₂e₃ with h1 | h2 | h3
        exacts [absurd h1 he₃_ne1, absurd h2 he₃_ne2, h3.symm]
      subst he₃_eq
      rcases hv₂_all g hg hvg with rfl | rfl | rfl
      · exact one_lt_card.mpr ⟨v₁, by simp, v₂, by simp, hv12⟩
      · exact one_lt_card.mpr ⟨v₂, by simp, w, by simp, hw'v₂.symm⟩
      · exact one_lt_card.mpr ⟨v₂, mem_inter.mpr ⟨hv₂e₃, by simp⟩,
          w, mem_inter.mpr ⟨hwe₃, by simp⟩, hw'v₂.symm⟩
    exact hv₁v₂w_not (mem_edges_of_two_inter_incident hsat hv12 hwv₁.symm hw'v₂.symm
      hv₁_inter2 hv₂_inter2)
  have hv₂w_rot : ({v₂, w, v₁} : Finset V) ∉ G.edges := by rwa [triple_perm₂₃₁]
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hw'v₂.symm hv12.symm hwv₁ hv₂w_rot
      (fun g hg hvg ↦ by rw [triple_perm₂₃₁]; exact hv₁_inter2 g hg hvg) with
    ⟨g₁, g₂, a, hlg, hv₁_not_g₁, hv₁_not_g₂⟩
  have hh_mem := hlg.mem_union_of_not_embeds hsat.not_embeds
    (show ({v₂, w, h} : Finset V) ∈ G.edges by rw [triple_perm₂₃₁]; exact he_hvw)
  have hh_not_g₁ : h ∉ g₁ := fun hh1 ↦ by
    have hcod_hv₂_eq : G.codegree {h, v₂} = 2 := by omega
    have hg₁_ne1 : g₁ ≠ {h, v₁, v₂} := fun hEq ↦ hv₁_not_g₁ (hEq ▸ by simp)
    have hg₁_ne2 : g₁ ≠ {h, v₂, w} := fun hEq ↦ hlg.notMem_left (hEq ▸ by simp)
    have hsub3 : ({{h, v₁, v₂}, {h, v₂, w}, g₁} : Finset (Finset V)) ⊆
        G.edges.filter ({h, v₂} ⊆ ·) := by
      intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl
      exacts [mem_filter.mpr ⟨he, by simp [insert_subset_iff]⟩,
        mem_filter.mpr ⟨he_hvw, by simp [insert_subset_iff]⟩,
        mem_filter.mpr ⟨hlg.mem_edges_left, insert_subset_iff.mpr
          ⟨hh1, singleton_subset_iff.mpr hlg.mem_left⟩⟩]
    have hc3 : #({{h, v₁, v₂}, {h, v₂, w}, g₁} : Finset (Finset V)) = 3 := by
      rw [card_insert_of_notMem (by simp [hf₁_eq ▸ hf₁_ne_he.symm, hg₁_ne1.symm]),
        card_pair hg₁_ne2.symm]
    have hge3 : 3 ≤ G.codegree {h, v₂} := by
      rw [codegree_def]; exact hc3.symm.trans_le (card_le_card hsub3)
    omega
  have hh_g₂ : h ∈ g₂ := (mem_union.mp hh_mem).resolve_left hh_not_g₁
  have hlink_v₂h : IsLink G v₂ h g₁ g₂ a := isLink_iff.mpr
    ⟨htri.2.1.symm, hlg.mem_edges_left, hlg.mem_edges_right, hlg.mem_left, hlg.notMem_right,
      hh_g₂, hh_not_g₁, hlg.inter_eq⟩
  exact hsat.not_embeds (hlink_v₂h.embeds_looseCycle_of_edge
    (show ({v₂, h, v₁} : Finset V) ∈ G.edges by rw [triple_perm₂₁₃, triple_perm₁₃₂]; exact he)
    (by rw [mem_union, not_or]; exact ⟨hv₁_not_g₁, hv₁_not_g₂⟩))

private lemma isBadPair_of_h22_or_h23_notMem_bfR4 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h v₁ v₂ : V} (hh : h ∈ nonLowVertices G l) (hv12 : v₁ ≠ v₂)
    (he : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hdeg : (G.degree v₁ = 2 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 3 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 2 ∧ G.degree v₂ = 3))
    (hv₁_not4 : v₁ ∉ bfR4 G l) (hv₂_not4 : v₂ ∉ bfR4 G l) :
    IsBadPair G h v₁ ∧ IsBadPair G h v₂ := by
  have hn6 : 6 ≤ Fintype.card V := by
    rcases hdeg with ⟨hd1, _⟩ | ⟨_, hd2⟩ | ⟨hd1, _⟩
    · exact six_le_card_of_isSaturated_degree_two hsat hd1
    · exact six_le_card_of_isSaturated_degree_two hsat hd2
    · exact six_le_card_of_isSaturated_degree_two hsat hd1
  have htri := ne_of_triple_edge he
  have hd_bounds : G.degree v₁ ≤ 3 ∧ G.degree v₂ ≤ 3 ∧ G.degree v₁ + G.degree v₂ ≤ 5 ∧
      (G.degree v₁ = 2 ∨ G.degree v₂ = 2) := by
    rcases hdeg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  refine ⟨isBadPair_iff.mpr ⟨htri.1, fun hg1 ↦
      not_isGoodPair_h_endpoint hsat hn6 hh hv12 he hd_bounds.1 hd_bounds.2.1
        hd_bounds.2.2.1 hd_bounds.2.2.2 hv₂_not4 hg1⟩,
    isBadPair_iff.mpr ⟨htri.2.1, fun hg2 ↦
      not_isGoodPair_h_endpoint hsat hn6 hh hv12.symm (by rwa [triple_perm₁₃₂])
        hd_bounds.2.1 hd_bounds.1 (by omega) hd_bounds.2.2.2.symm hv₁_not4 hg2⟩⟩

/-- For any `(h, 2, 2)` or `(h, 3, 2)` edge `{h, v₁, v₂}` with `h ∈ nonLowVertices G l` and
`v₁, v₂ ∉ bfR5' G l`, both `(h, v₁)` and `(h, v₂)` are bad pairs in `G`. -/
theorem isBadPair_of_h22_or_h23 [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {h v₁ v₂ : V}
    (hh : h ∈ nonLowVertices G l) (hv12 : v₁ ≠ v₂)
    (he : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hdeg : (G.degree v₁ = 2 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 3 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 2 ∧ G.degree v₂ = 3))
    (hv₁ : v₁ ∉ bfR5' G l) (hv₂ : v₂ ∉ bfR5' G l) :
    IsBadPair G h v₁ ∧ IsBadPair G h v₂ :=
  isBadPair_of_h22_or_h23_notMem_bfR4 hsat hh hv12 he hdeg
    (fun h4 ↦ hv₁ ((bfR4'_subset_bfR5' G l) ((bfR4_subset_bfR4' G l) h4)))
    (fun h4 ↦ hv₂ ((bfR4'_subset_bfR5' G l) ((bfR4_subset_bfR4' G l) h4)))

private lemma not_house_of_h23_ordered [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h v₁ v₂ a b : V} (hh : h ∈ nonLowVertices G l) (hv12 : v₁ ≠ v₂)
    (he₁ : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hd1 : G.degree v₁ = 2) (hd2 : G.degree v₂ = 3)
    (hv₁_not4 : v₁ ∉ bfR4 G l) (hv₂_not4 : v₂ ∉ bfR4 G l)
    (hab : a ≠ b) (ha_out : a ∉ ({h, v₁, v₂} : Finset V)) (hb_out : b ∉ ({h, v₁, v₂} : Finset V))
    (he₂ : ({v₁, a, b} : Finset V) ∈ G.edges) (he₃ : ({v₂, a, b} : Finset V) ∈ G.edges) :
    False := by
  have hbad := isBadPair_of_h22_or_h23_notMem_bfR4 hsat hh hv12 he₁
    (Or.inr (Or.inr ⟨hd1, hd2⟩)) hv₁_not4 hv₂_not4
  have htri := ne_of_triple_edge he₁
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at ha_out hb_out
  rcases ha_out with ⟨hah, hav₁, hav₂⟩
  rcases hb_out with ⟨hbh, hbv₁, hbv₂⟩
  have he₁_ne_e₂ : ({h, v₁, v₂} : Finset V) ≠ {v₁, a, b} :=
    triple_ne_of_notMem (by simp) htri.1 hah.symm hbh.symm
  have he₁_ne_e₃ : ({h, v₁, v₂} : Finset V) ≠ {v₂, a, b} :=
    triple_ne_of_notMem (by simp) htri.2.1 hah.symm hbh.symm
  have hv₁_edges := degree_two_edges hd1 he₁ (by simp) he₂ (by simp) he₁_ne_e₂
  rcases exists_third_edge_of_degree_three hd2 he₁ (by simp) he₃ (by simp) he₁_ne_e₃ with
    ⟨e₄, he₄G, hv₂e₄, he₄_ne1, he₄_ne3, hv₂_edges⟩
  have hcod_v₂x_eq_one : ∀ x y : V, ({v₂, x, y} : Finset V) = {v₂, a, b} →
      x ≠ h → x ≠ v₁ → x ≠ v₂ → y ≠ v₂ → G.codegree {v₂, x} = 1 := by
    intro x y hxyEq hxh hxv₁ hxv₂ hyv₂
    have hpos : 1 ≤ G.codegree {v₂, x} := by
      rw [codegree_def]
      exact card_pos.mpr ⟨{v₂, a, b}, mem_filter.mpr ⟨he₃, hxyEq ▸ by simp⟩⟩
    by_contra hne1
    have hxe₄ : x ∈ e₄ := by
      have hcod_xv₂ : 2 ≤ G.codegree {x, v₂} := by rw [codegree_comm]; omega
      have hge2 : 2 ≤ #((G.incEdges v₂).filter (x ∈ ·)) := by
        rw [← codegree_pair_eq_card_filter_incEdges]; omega
      rcases one_lt_card.mp hge2 with ⟨g₁, hg₁, g₂, hg₂, hgne⟩
      rcases mem_filter.mp hg₁ with ⟨hg₁i, hxg₁⟩
      rcases mem_filter.mp hg₂ with ⟨hg₂i, hxg₂⟩
      rcases hv₂_edges g₁ (mem_incEdges_iff.mp hg₁i).1 (mem_incEdges_iff.mp hg₁i).2 with
        rfl | rfl | rfl
      · exfalso; simp [hxh, hxv₁, hxv₂] at hxg₁
      · rcases hv₂_edges g₂ (mem_incEdges_iff.mp hg₂i).1 (mem_incEdges_iff.mp hg₂i).2 with
          rfl | rfl | rfl
        · exfalso; simp [hxh, hxv₁, hxv₂] at hxg₂
        · exact absurd rfl hgne
        · exact hxg₂
      · exact hxg₁
    have hv₁v₂x_not : ({v₁, v₂, x} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hv₁_edges _ hm (by simp) with h1 | h2
      · exact triple_ne_of_notMem (by simp) hxh hxv₁ hxv₂ h1
      · have hv₂_in : v₂ ∈ ({v₁, a, b} : Finset V) := h2 ▸ by simp
        simp [hv12.symm, hav₂.symm, hbv₂.symm] at hv₂_in
    exact hv₁v₂x_not (mem_edges_of_two_inter_incident hsat hv12 hxv₁.symm hxv₂.symm
      (fun g hg hvg ↦ by
        rcases hv₁_edges g hg hvg with rfl | rfl
        · exact one_lt_card.mpr ⟨v₁, by simp, v₂, by simp, hv12⟩
        · have hx_ab : x ∈ ({v₁, a, b} : Finset V) := by
            have hx_vab : x ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hx_vab
            rcases hx_vab with rfl | rfl | rfl
            exacts [absurd rfl hxv₂, by simp, by simp]
          exact one_lt_card.mpr ⟨v₁, by simp, x, mem_inter.mpr ⟨hx_ab, by simp⟩, hxv₁.symm⟩)
      (fun g hg hvg ↦ by
        rcases hv₂_edges g hg hvg with rfl | rfl | rfl
        · exact one_lt_card.mpr ⟨v₁, by simp, v₂, by simp, hv12⟩
        · have hx_vab : x ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ by simp
          exact one_lt_card.mpr ⟨v₂, by simp, x, mem_inter.mpr ⟨hx_vab, by simp⟩, hxv₂.symm⟩
        · exact one_lt_card.mpr ⟨v₂, mem_inter.mpr ⟨hv₂e₄, by simp⟩,
            x, mem_inter.mpr ⟨hxe₄, by simp⟩, hxv₂.symm⟩))
  have hcod_v₂a := hcod_v₂x_eq_one a b rfl hah hav₁ hav₂ hbv₂
  have hcod_v₂b := hcod_v₂x_eq_one b a (triple_perm₁₃₂ v₂ a b) hbh hbv₁ hbv₂ hav₂
  have ha_not_e₄ : a ∉ e₄ := fun ha4 ↦ he₄_ne3
    (eq_of_codegree_eq_one hcod_v₂a he₄G he₃ hv₂e₄ ha4 (by simp) (by simp))
  have hb_not_e₄ : b ∉ e₄ := fun hb4 ↦ he₄_ne3
    (eq_of_codegree_eq_one hcod_v₂b he₄G he₃ hv₂e₄ hb4 (by simp) (by simp))
  have hh_not_e₄ : h ∉ e₄ := fun hh4 ↦ by
    rcases exists_third_of_mem_edges he₄G hh4 hv₂e₄ htri.2.1 with ⟨z, hzh, hzv₂, he₄_eq⟩
    subst he₄_eq
    have hzv₁ : z ≠ v₁ := fun hEq ↦ he₄_ne1 (by rw [hEq]; exact triple_perm₁₃₂ h v₁ v₂)
    have hza : z ≠ a := fun hEq ↦ ha_not_e₄ (by simp [hEq])
    have hzb : z ≠ b := fun hEq ↦ hb_not_e₄ (by simp [hEq])
    have hhv₁z_not : ({h, v₁, z} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hv₁_edges _ hm (by simp) with h1 | h2
      · exact triple_ne_of_notMem (by simp) hzh hzv₁ hzv₂ h1
      · exact triple_ne_of_notMem (by simp) htri.1 hah.symm hbh.symm h2
    rcases exists_isLink_of_notMem hsat htri.1 hzh.symm hzv₁.symm hhv₁z_not with
      ⟨f₁, f₂, q, hlf, _, _⟩ | ⟨f₁, f₂, q, hlf, hv₁_not1, hv₁_not2⟩ |
      ⟨f₁, f₂, q, hlf, hh_not1, hh_not2⟩
    · exact (isBadPair_iff.mp hbad.1).2 (isGoodPair_iff.mpr ⟨f₁, f₂, q, hlf⟩)
    · have hv₂_mem := hlf.mem_union_of_not_embeds hsat.not_embeds
        (show ({h, z, v₂} : Finset V) ∈ G.edges by rw [triple_perm₁₃₂]; exact he₄G)
      rcases mem_union.mp hv₂_mem with hv₂1 | hv₂2
      · rcases hv₂_edges f₁ hlf.mem_edges_left hv₂1 with h1 | h2 | h3
        · exact hv₁_not1 (h1 ▸ by simp)
        · exact triple_ne_of_notMem hlf.mem_left htri.2.1 hah.symm hbh.symm h2
        · exact hlf.notMem_left (h3 ▸ by simp)
      · rcases hv₂_edges f₂ hlf.mem_edges_right hv₂2 with h1 | h2 | h3
        · exact hv₁_not2 (h1 ▸ by simp)
        · exact triple_ne_of_notMem hlf.mem_right hzv₂ hza hzb h2
        · exact hlf.notMem_right (h3 ▸ by simp)
    · have hf₁_eq : f₁ = {v₁, a, b} := by
        rcases hv₁_edges f₁ hlf.mem_edges_left hlf.mem_left with h1 | h2
        · exact absurd (h1 ▸ by simp) hh_not1
        · exact h2
      have hqf₁ : q ∈ ({v₁, a, b} : Finset V) :=
        hf₁_eq ▸ (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self q)).1
      have hqf₂ : q ∈ f₂ := (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self q)).2
      have hv₂_not_f₂ : v₂ ∉ f₂ := fun hv₂2 ↦ by
        rcases hv₂_edges f₂ hlf.mem_edges_right hv₂2 with h1 | h2 | h3
        · exact hh_not2 (h1 ▸ by simp)
        · exact triple_ne_of_notMem hlf.mem_right hzv₂ hza hzb h2
        · exact hh_not2 (h3 ▸ by simp)
      have hcycle_case : ∀ x y : V, ({v₂, x, y} : Finset V) = {v₂, a, b} →
          x ≠ y → x ≠ z → y ≠ v₂ → q = x → False := by
        intro x y hxyEq hxy hxz hyv₂ hqx
        have hxf₂ : x ∈ f₂ := hqx ▸ hqf₂
        have hy_not_f₂ : y ∉ f₂ := fun hy2 ↦ by
          have hy_in : y ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hf₁_eq ▸ by
            have hy_vab : y ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hy_vab
            rcases hy_vab with rfl | rfl | rfl
            exacts [absurd rfl hyv₂, by simp, by simp], hy2⟩
          rw [hlf.inter_eq, mem_singleton] at hy_in; exact hxy (hqx ▸ hy_in.symm)
        have hlink_zv₂ : IsLink G z v₂ f₂ {v₂, x, y} x := by
          refine isLink_iff.mpr ⟨hzv₂, hlf.mem_edges_right, hxyEq.symm ▸ he₃, hlf.mem_right,
            by simp [hzv₂, hxz.symm, show z ≠ y from fun hEq ↦ by
              have : z ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ by simp [hEq]
              simp [hzv₂, hza, hzb] at this],
            by simp, hv₂_not_f₂, ?_⟩
          ext u; simp only [mem_inter, mem_singleton]
          refine ⟨fun ⟨hu1, hu2⟩ ↦ ?_, by rintro rfl; exact ⟨hxf₂, by simp⟩⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hu2 with rfl | rfl | rfl
          exacts [absurd hu1 hv₂_not_f₂, rfl, absurd hu1 hy_not_f₂]
        exact hsat.not_embeds (hlink_zv₂.embeds_looseCycle_of_edge
          (show ({z, v₂, h} : Finset V) ∈ G.edges by
            rw [triple_perm₂₃₁, triple_perm₁₃₂]; exact he₄G)
          (by rw [mem_union, not_or]; exact ⟨hh_not2, by
            intro hh_in
            have : h ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ hh_in
            simp [htri.2.1, hah.symm, hbh.symm] at this⟩))
      simp only [mem_insert, mem_singleton] at hqf₁
      rcases hqf₁ with hq | hq | hq
      · exact hlf.notMem_right (hq ▸ hqf₂)
      · exact hcycle_case a b rfl hab hza.symm hbv₂ hq
      · exact hcycle_case b a (triple_perm₁₃₂ v₂ a b) hab.symm hzb.symm hav₂ hq
  rcases card_eq_two.mp (by rw [card_erase_of_mem hv₂e₄, G.edge_card e₄ he₄G] :
      #(e₄.erase v₂) = 2) with ⟨u₁, u₂, hu12, huEq⟩
  rcases mem_erase.mp (huEq ▸ by simp : u₁ ∈ e₄.erase v₂) with ⟨hu₁v₂, hu₁e₄⟩
  rcases mem_erase.mp (huEq ▸ by simp : u₂ ∈ e₄.erase v₂) with ⟨hu₂v₂, hu₂e₄⟩
  have he₄_eq : e₄ = {v₂, u₁, u₂} := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxv : x = v₂
      · simp [hxv]
      · have hxer : x ∈ e₄.erase v₂ := mem_erase.mpr ⟨hxv, hx⟩
        rw [huEq] at hxer; simp only [mem_insert, mem_singleton] at hxer ⊢; tauto
    · simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  subst he₄_eq
  have hv₁_not_e₄ : v₁ ∉ ({v₂, u₁, u₂} : Finset V) := fun hv₁4 ↦ by
    rcases hv₁_edges _ he₄G hv₁4 with h1 | h2
    · exact he₄_ne1 h1
    · exact ha_not_e₄ (h2 ▸ by simp)
  have hu₁v₁ : u₁ ≠ v₁ := fun hEq ↦ hv₁_not_e₄ (by simp [hEq])
  have hu₂v₁ : u₂ ≠ v₁ := fun hEq ↦ hv₁_not_e₄ (by simp [hEq])
  have hcod_u_v₂ : ∀ u : V, u ∈ ({v₂, u₁, u₂} : Finset V) → u ≠ v₂ → G.codegree {u, v₂} = 1 := by
    intro u hu4 huv₂
    have hpos : 1 ≤ G.codegree {u, v₂} := by
      rw [codegree_def]
      exact card_pos.mpr ⟨{v₂, u₁, u₂}, mem_filter.mpr ⟨he₄G, insert_subset_iff.mpr
        ⟨hu4, singleton_subset_iff.mpr (by simp)⟩⟩⟩
    by_contra hne1
    have hge2 : 2 ≤ #((G.incEdges v₂).filter (u ∈ ·)) := by
      rw [← codegree_pair_eq_card_filter_incEdges]; omega
    rcases one_lt_card.mp hge2 with ⟨g₁, hg₁, g₂, hg₂, hgne⟩
    rcases mem_filter.mp hg₁ with ⟨hg₁i, hug₁⟩
    rcases mem_filter.mp hg₂ with ⟨hg₂i, hug₂⟩
    have h_only : ∀ g ∈ G.edges, v₂ ∈ g → u ∈ g → g = {v₂, u₁, u₂} := fun g hg hvg hug ↦ by
      rcases hv₂_edges g hg hvg with rfl | rfl | rfl
      · simp only [mem_insert, mem_singleton] at hug
        rcases hug with rfl | rfl | rfl
        exacts [absurd hu4 hh_not_e₄, absurd hu4 hv₁_not_e₄, absurd rfl huv₂]
      · simp only [mem_insert, mem_singleton] at hug
        rcases hug with rfl | rfl | rfl
        exacts [absurd rfl huv₂, absurd hu4 ha_not_e₄, absurd hu4 hb_not_e₄]
      · rfl
    exact hgne ((h_only g₁ (mem_incEdges_iff.mp hg₁i).1 (mem_incEdges_iff.mp hg₁i).2 hug₁).trans
      (h_only g₂ (mem_incEdges_iff.mp hg₂i).1 (mem_incEdges_iff.mp hg₂i).2 hug₂).symm)
  have hbad_u₁₂ : IsBadPair G u₁ u₂ := isBadPair_of_edge_codegree_le_one hsat hu12
    (show ({u₁, u₂, v₂} : Finset V) ∈ G.edges by rw [triple_perm₂₃₁]; exact he₄G)
    (by have := hcod_u_v₂ u₁ (by simp) hu₁v₂; omega)
    (by have := hcod_u_v₂ u₂ (by simp) hu₂v₂; omega)
  have hv₁u₁₂_not : ({v₁, u₁, u₂} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases hv₁_edges _ hm (by simp) with h1 | h2
    · exact hh_not_e₄ (by
        have hh_in : h ∈ ({v₁, u₁, u₂} : Finset V) := h1 ▸ by simp
        simp only [mem_insert, mem_singleton] at hh_in
        rcases hh_in with rfl | rfl | rfl
        exacts [absurd rfl htri.1, by simp, by simp])
    · exact ha_not_e₄ (by
        have ha_in : a ∈ ({v₁, u₁, u₂} : Finset V) := h2 ▸ by simp
        simp only [mem_insert, mem_singleton] at ha_in
        rcases ha_in with rfl | rfl | rfl
        exacts [absurd rfl hav₁, by simp, by simp])
  have hv₁u_absurd : ∀ u u' : V, ({v₂, u, u'} : Finset V) = {v₂, u₁, u₂} →
      u ≠ u' → u ≠ v₂ → u' ≠ v₂ → G.codegree {u, v₂} = 1 →
      ∀ f₁ f₂ q, IsLink G v₁ u f₁ f₂ q → u' ∉ f₁ → u' ∉ f₂ → False := by
    intro u u' huEq huu' huv₂ hu'v₂ hcod_uv₂ f₁ f₂ q hlf hu'1 hu'2
    have hu_in4 : u ∈ ({v₂, u₁, u₂} : Finset V) := huEq ▸ by simp
    have hu'_in4 : u' ∈ ({v₂, u₁, u₂} : Finset V) := huEq ▸ by simp
    have hqf₁ : q ∈ f₁ := (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self q)).1
    have hqf₂ : q ∈ f₂ := (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self q)).2
    rcases hv₁_edges f₁ hlf.mem_edges_left hlf.mem_left with hf₁_eq | hf₁_eq
    · have hq_in1 : q ∈ ({h, v₁, v₂} : Finset V) := hf₁_eq ▸ hqf₁
      simp only [mem_insert, mem_singleton] at hq_in1
      rcases hq_in1 with hq | hq | hq
      · have hhf₂ : h ∈ f₂ := hq ▸ hqf₂
        have hv₂_not_f₂ : v₂ ∉ f₂ := fun hv₂2 ↦ by
          have hv₂_in : v₂ ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hf₁_eq ▸ by simp, hv₂2⟩
          rw [hlf.inter_eq, mem_singleton] at hv₂_in; exact htri.2.1 (hq ▸ hv₂_in.symm)
        have hlink_uv₂ : IsLink G u v₂ f₂ {h, v₁, v₂} h := by
          refine isLink_iff.mpr ⟨huv₂, hlf.mem_edges_right, he₁, hlf.mem_right,
            fun hu1 ↦ hlf.notMem_left (hf₁_eq ▸ hu1), by simp, hv₂_not_f₂, ?_⟩
          ext x; simp only [mem_inter, mem_singleton]
          refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, by rintro rfl; exact ⟨hhf₂, by simp⟩⟩
          have hx_q : x ∈ ({q} : Finset V) := hlf.inter_eq ▸ mem_inter.mpr ⟨hf₁_eq ▸ hx2, hx1⟩
          exact (mem_singleton.mp hx_q).trans hq
        exact hsat.not_embeds (hlink_uv₂.embeds_looseCycle_of_edge
          (show ({u, v₂, u'} : Finset V) ∈ G.edges by
            rw [triple_perm₂₁₃, huEq]; exact he₄G)
          (by rw [mem_union, not_or]; exact ⟨hu'2, fun hu'1_in ↦ hu'1 (hf₁_eq ▸ hu'1_in)⟩))
      · exact hlf.notMem_right (hq ▸ hqf₂)
      · exact hu'2 (eq_of_codegree_eq_one hcod_uv₂ hlf.mem_edges_right he₄G
          hlf.mem_right (hq ▸ hqf₂) hu_in4 (by simp) ▸ hu'_in4)
    · have hq_in2 : q ∈ ({v₁, a, b} : Finset V) := hf₁_eq ▸ hqf₁
      have hv₂_not_f₂ : v₂ ∉ f₂ := fun hv₂2 ↦
        hu'2 (eq_of_codegree_eq_one hcod_uv₂ hlf.mem_edges_right he₄G
          hlf.mem_right hv₂2 hu_in4 (by simp) ▸ hu'_in4)
      have hab_case : ∀ x y : V, ({v₂, x, y} : Finset V) = {v₂, a, b} →
          x ≠ y → y ≠ v₂ → x ∉ ({v₂, u₁, u₂} : Finset V) → y ∉ ({v₂, u₁, u₂} : Finset V) →
          q = x → False := by
        intro x y hxyEq hxy hyv₂ hx_not4 hy_not4 hqx
        have hxf₂ : x ∈ f₂ := hqx ▸ hqf₂
        have hy_not_f₂ : y ∉ f₂ := fun hy2 ↦ by
          have hy_in : y ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hf₁_eq ▸ by
            have hy_vab : y ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hy_vab
            rcases hy_vab with rfl | rfl | rfl
            exacts [absurd rfl hyv₂, by simp, by simp], hy2⟩
          rw [hlf.inter_eq, mem_singleton] at hy_in; exact hxy (hqx ▸ hy_in.symm)
        have hlink_uv₂ : IsLink G u v₂ f₂ {v₂, x, y} x := by
          refine isLink_iff.mpr ⟨huv₂, hlf.mem_edges_right, hxyEq.symm ▸ he₃, hlf.mem_right,
            fun hu_in ↦ by
              have hu_vab : u ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ hu_in
              simp only [mem_insert, mem_singleton] at hu_vab
              rcases hu_vab with rfl | rfl | rfl
              exacts [huv₂ rfl, ha_not_e₄ hu_in4, hb_not_e₄ hu_in4],
            by simp, hv₂_not_f₂, ?_⟩
          ext z; simp only [mem_inter, mem_singleton]
          refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, by rintro rfl; exact ⟨hxf₂, by simp⟩⟩
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl | rfl
          exacts [absurd hz1 hv₂_not_f₂, rfl, absurd hz1 hy_not_f₂]
        exact hsat.not_embeds (hlink_uv₂.embeds_looseCycle_of_edge
          (show ({u, v₂, u'} : Finset V) ∈ G.edges by rw [triple_perm₂₁₃, huEq]; exact he₄G)
          (by rw [mem_union, not_or]; exact ⟨hu'2, fun hu'_in ↦ by
            have hu'_vab : u' ∈ ({v₂, a, b} : Finset V) := hxyEq ▸ hu'_in
            simp only [mem_insert, mem_singleton] at hu'_vab
            rcases hu'_vab with rfl | rfl | rfl
            exacts [hu'v₂ rfl, ha_not_e₄ hu'_in4, hb_not_e₄ hu'_in4]⟩))
      simp only [mem_insert, mem_singleton] at hq_in2
      rcases hq_in2 with hq | hq | hq
      · exact hlf.notMem_right (hq ▸ hqf₂)
      · exact hab_case a b rfl hab hbv₂ ha_not_e₄ hb_not_e₄ hq
      · exact hab_case b a (triple_perm₁₃₂ v₂ a b) hab.symm hav₂ hb_not_e₄ ha_not_e₄ hq
  rcases exists_isLink_of_notMem hsat hu₁v₁.symm hu₂v₁.symm hu12 hv₁u₁₂_not with
    ⟨f₁, f₂, q, hlf, hu₂1, hu₂2⟩ | ⟨f₁, f₂, q, hlf, hu₁1, hu₁2⟩ | ⟨f₁, f₂, q, hlf, _, _⟩
  · exact hv₁u_absurd u₁ u₂ rfl hu12 hu₁v₂ hu₂v₂ (hcod_u_v₂ u₁ (by simp) hu₁v₂)
      f₁ f₂ q hlf hu₂1 hu₂2
  · exact hv₁u_absurd u₂ u₁ (triple_perm₁₃₂ v₂ u₁ u₂) hu12.symm hu₂v₂ hu₁v₂
      (hcod_u_v₂ u₂ (by simp) hu₂v₂) f₁ f₂ q hlf hu₁1 hu₁2
  · exact (isBadPair_iff.mp hbad_u₁₂).2 (isGoodPair_iff.mpr ⟨f₁, f₂, q, hlf⟩)

private lemma not_house_of_h22_or_h23_notMem_bfR4 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    {h v₁ v₂ a b : V} (hh : h ∈ nonLowVertices G l) (hv12 : v₁ ≠ v₂)
    (he₁ : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hdeg : (G.degree v₁ = 2 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 3 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 2 ∧ G.degree v₂ = 3))
    (hv₁_not4 : v₁ ∉ bfR4 G l) (hv₂_not4 : v₂ ∉ bfR4 G l)
    (hab : a ≠ b) (ha_out : a ∉ ({h, v₁, v₂} : Finset V)) (hb_out : b ∉ ({h, v₁, v₂} : Finset V))
    (he₂ : ({v₁, a, b} : Finset V) ∈ G.edges) (he₃ : ({v₂, a, b} : Finset V) ∈ G.edges) :
    False := by
  rcases hdeg with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · have htri := ne_of_triple_edge he₁
    simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at ha_out hb_out
    have hv₁_edges := degree_two_edges hd1 he₁ (by simp) he₂ (by simp)
      (triple_ne_of_notMem (by simp) htri.1 ha_out.1.symm hb_out.1.symm)
    have hv₂_edges := degree_two_edges hd2 he₁ (by simp) he₃ (by simp)
      (triple_ne_of_notMem (by simp) htri.2.1 ha_out.1.symm hb_out.1.symm)
    have hv₁v₂a_not : ({v₁, v₂, a} : Finset V) ∉ G.edges := fun hm ↦ by
      rcases hv₁_edges _ hm (by simp) with h1 | h2
      · exact triple_ne_of_notMem (by simp) ha_out.1 ha_out.2.1 ha_out.2.2 h1
      · exact triple_ne_of_notMem (by simp) hv12.symm ha_out.2.2.symm hb_out.2.2.symm h2
    exact hv₁v₂a_not (mem_edges_of_two_inter_incident hsat hv12 ha_out.2.1.symm ha_out.2.2.symm
      (fun g hg hvg ↦ by
        rcases hv₁_edges g hg hvg with rfl | rfl
        exacts [one_lt_card.mpr ⟨v₁, by simp, v₂, by simp, hv12⟩,
          one_lt_card.mpr ⟨v₁, by simp, a, by simp, ha_out.2.1.symm⟩])
      (fun g hg hvg ↦ by
        rcases hv₂_edges g hg hvg with rfl | rfl
        exacts [one_lt_card.mpr ⟨v₁, by simp, v₂, by simp, hv12⟩,
          one_lt_card.mpr ⟨v₂, by simp, a, by simp, ha_out.2.2.symm⟩]))
  · exact not_house_of_h23_ordered hsat hh hv12.symm (by rwa [triple_perm₁₃₂]) hd2 hd1
      hv₂_not4 hv₁_not4 hab (by rwa [triple_perm₁₃₂]) (by rwa [triple_perm₁₃₂]) he₃ he₂
  · exact not_house_of_h23_ordered hsat hh hv12 he₁ hd1 hd2 hv₁_not4 hv₂_not4
      hab ha_out hb_out he₂ he₃

/-- For any `(h, 2, 2)` or `(h, 3, 2)` edge `{h, v₁, v₂}` with `h ∈ nonLowVertices G l` and
`v₁, v₂ ∉ bfR5' G l`, and any distinct vertices `a, b ∉ {h, v₁, v₂}`, the hyperedges `{v₁, a, b}`
and `{v₂, a, b}` cannot both belong to `G`. -/
theorem not_house_of_h22_or_h23 [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) {h v₁ v₂ a b : V}
    (hh : h ∈ nonLowVertices G l) (hv12 : v₁ ≠ v₂)
    (he : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hdeg : (G.degree v₁ = 2 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 3 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 2 ∧ G.degree v₂ = 3))
    (hv₁ : v₁ ∉ bfR5' G l) (hv₂ : v₂ ∉ bfR5' G l)
    (hab : a ≠ b) (ha : a ∉ ({h, v₁, v₂} : Finset V)) (hb : b ∉ ({h, v₁, v₂} : Finset V))
    (he₂ : ({v₁, a, b} : Finset V) ∈ G.edges) (he₃ : ({v₂, a, b} : Finset V) ∈ G.edges) :
    False :=
  not_house_of_h22_or_h23_notMem_bfR4 hsat hh hv12 he hdeg
    (fun h4 ↦ hv₁ ((bfR4'_subset_bfR5' G l) ((bfR4_subset_bfR4' G l) h4)))
    (fun h4 ↦ hv₂ ((bfR4'_subset_bfR5' G l) ((bfR4_subset_bfR4' G l) h4)))
    hab ha hb he₂ he₃

/-- For every `(h, 2, 2)` or `(h, 3, 2)` edge `{h, v₁, v₂}` with `h ∈ nonLowVertices G l`
(`9 ≤ l`), both `v₁` and `v₂` lie in `bfR5' G l`. -/
theorem mem_bfR5'_of_h22_or_h23 [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l)
    {h v₁ v₂ : V} (hh : h ∈ nonLowVertices G l)
    (hv12 : v₁ ≠ v₂) (he : ({h, v₁, v₂} : Finset V) ∈ G.edges)
    (hdeg : (G.degree v₁ = 2 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 3 ∧ G.degree v₂ = 2) ∨
      (G.degree v₁ = 2 ∧ G.degree v₂ = 3)) :
    v₁ ∈ bfR5' G l ∧ v₂ ∈ bfR5' G l := by
  have hd_le8 : G.degree v₁ ≤ 8 ∧ G.degree v₂ ≤ 8 := by
    rcases hdeg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hv₁L : v₁ ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
  have hv₂L : v₂ ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
  have hadj₁₂ : v₂ ∈ openNhbd G {v₁} :=
    mem_openNhbd_singleton_iff.mpr ⟨hv12.symm, _, he, by simp, by simp⟩
  have hadj₂₁ : v₁ ∈ openNhbd G {v₂} :=
    mem_openNhbd_singleton_iff.mpr ⟨hv12, _, he, by simp, by simp⟩
  by_cases hv₁5 : v₁ ∈ bfR5 G l
  · refine ⟨(bfR5_subset_bfR5' G l) hv₁5, ?_⟩
    rw [bfR5'_def]
    exact mem_expandGarbage_of_adj hv₂L (mem_degAtMost_iff.mpr hd_le8.1) hv₁5 hadj₂₁
  · by_cases hv₂5 : v₂ ∈ bfR5 G l
    · refine ⟨?_, (bfR5_subset_bfR5' G l) hv₂5⟩
      rw [bfR5'_def]
      exact mem_expandGarbage_of_adj hv₁L (mem_degAtMost_iff.mpr hd_le8.2) hv₂5 hadj₁₂
    · exfalso
      have hv₁_not4' : v₁ ∉ bfR4' G l := fun h4' ↦ hv₁5 ((bfR4'_subset_bfR5 G l) h4')
      have hv₂_not4' : v₂ ∉ bfR4' G l := fun h4' ↦ hv₂5 ((bfR4'_subset_bfR5 G l) h4')
      have hv₁_not4 : v₁ ∉ bfR4 G l := fun h4 ↦ hv₁_not4' ((bfR4_subset_bfR4' G l) h4)
      have hv₂_not4 : v₂ ∉ bfR4 G l := fun h4 ↦ hv₂_not4' ((bfR4_subset_bfR4' G l) h4)
      have hbad := isBadPair_of_h22_or_h23_notMem_bfR4 hsat hh hv12 he hdeg hv₁_not4 hv₂_not4
      rcases hdeg with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · have hn6 := six_le_card_of_isSaturated_degree_two hsat hd2
        have hcod := codegree_v1_v2_eq_one hsat hn6 hv12 he (Or.inl ⟨hd1, hd2⟩)
        exact hv₁5 ((garbageR5_subset_bfR5 G l) (mem_garbageR5_iff.mpr
          ⟨by omega, hv₁_not4', h, hh, v₂, hv12, he, hd2, hcod, hbad.1, hbad.2,
            fun ⟨a, b, hab, ha, hb, he₂, he₃⟩ ↦ not_house_of_h22_or_h23_notMem_bfR4 hsat hh hv12
              he (Or.inl ⟨hd1, hd2⟩) hv₁_not4 hv₂_not4 hab ha hb he₂ he₃⟩))
      · have hn6 := six_le_card_of_isSaturated_degree_two hsat hd2
        have hcod := codegree_v1_v2_eq_one hsat hn6 hv12 he (Or.inr (Or.inl ⟨hd1, hd2⟩))
        exact hv₁5 ((garbageR5_subset_bfR5 G l) (mem_garbageR5_iff.mpr
          ⟨by omega, hv₁_not4', h, hh, v₂, hv12, he, hd2, hcod, hbad.1, hbad.2,
            fun ⟨a, b, hab, ha, hb, he₂, he₃⟩ ↦ not_house_of_h22_or_h23_notMem_bfR4 hsat hh hv12
              he (Or.inr (Or.inl ⟨hd1, hd2⟩)) hv₁_not4 hv₂_not4 hab ha hb he₂ he₃⟩))
      · have hn6 := six_le_card_of_isSaturated_degree_two hsat hd1
        have hcod : G.codegree {v₂, v₁} = 1 := by
          rw [codegree_comm]
          exact codegree_v1_v2_eq_one hsat hn6 hv12 he (Or.inr (Or.inr ⟨hd1, hd2⟩))
        exact hv₂5 ((garbageR5_subset_bfR5 G l) (mem_garbageR5_iff.mpr
          ⟨by omega, hv₂_not4', h, hh, v₁, hv12.symm, by rwa [triple_perm₁₃₂], hd1, hcod,
            hbad.2, hbad.1,
            fun ⟨a, b, hab, ha, hb, he₃, he₂⟩ ↦ not_house_of_h22_or_h23_notMem_bfR4 hsat hh hv12
              he (Or.inr (Or.inr ⟨hd1, hd2⟩)) hv₁_not4 hv₂_not4 hab
              (by rw [triple_perm₁₃₂]; exact ha) (by rw [triple_perm₁₃₂]; exact hb) he₂ he₃⟩))

end LowDegreeEdgesLemmas

/-! ### 3. Lemma 4.10: Bound on `R₅` -/

section GarbageR5Bound

variable {V : Type*}

/-- The codegree-`1` slice `garbageR5CodegOne` coincides with `garbageR5`. -/
noncomputable def garbageR5CodegOne [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) : Finset V := by
  classical
  exact (degAtMost G 8 \ bfR4' G l).filter fun u ↦
    ∃ h ∈ nonLowVertices G l, ∃ t : V,
      u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧ G.codegree {u, t} = 1 ∧
        IsBadPair G h u ∧ IsBadPair G h t ∧
        ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
          ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges

/-- Membership characterization for `garbageR5CodegOne G l`. -/
@[simp, grind =] lemma mem_garbageR5CodegOne_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR5CodegOne G l ↔
      G.degree u ≤ 8 ∧ u ∉ bfR4' G l ∧
        ∃ h ∈ nonLowVertices G l, ∃ t : V,
          u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧ G.codegree {u, t} = 1 ∧
            IsBadPair G h u ∧ IsBadPair G h t ∧
            ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
              ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges := by
  classical rw [garbageR5CodegOne, mem_filter, mem_sdiff, mem_degAtMost_iff, and_assoc]

/-- `garbageR5 G l = garbageR5CodegOne G l`. -/
lemma garbageR5_eq_garbageR5CodegOne [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) : garbageR5 G l = garbageR5CodegOne G l := by
  ext u; rw [mem_garbageR5_iff, mem_garbageR5CodegOne_iff]

/-- Every vertex in `garbageR5CodegOne G l` belongs to `garbageR5 G l`. -/
lemma garbageR5CodegOne_subset_garbageR5 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) : garbageR5CodegOne G l ⊆ garbageR5 G l := by
  rw [garbageR5_eq_garbageR5CodegOne]

private structure R5Witness [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (u : V) where
  h : V
  t : V
  deg_u : G.degree u ≤ 8
  notMem_bfR4' : u ∉ bfR4' G l
  h_nonLow : h ∈ nonLowVertices G l
  ut_ne : u ≠ t
  edge_hut : ({h, u, t} : Finset V) ∈ G.edges
  deg_t : G.degree t = 2
  cod_ut : G.codegree {u, t} = 1
  bad_hu : IsBadPair G h u
  bad_ht : IsBadPair G h t
  no_house : ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
    ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges

private lemma nonempty_r5Witness [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} (hu : u ∈ garbageR5CodegOne G l) :
    Nonempty (R5Witness G l u) := by
  rcases mem_garbageR5CodegOne_iff.mp hu with
    ⟨hdu, hu4, h, hh, t, hut, he, hdt, hcod, hbu, hbt, hno⟩
  exact ⟨⟨h, t, hdu, hu4, hh, hut, he, hdt, hcod, hbu, hbt, hno⟩⟩

private lemma R5Witness.cod_ht [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) {u : V} (W : R5Witness G l u) :
    G.codegree {W.h, W.t} = 1 := by
  have huL : u ∈ lowVertices G l := mem_lowVertices_iff.mpr (by have := W.deg_u; omega)
  have hadj : W.t ∈ openNhbd G {u} :=
    mem_openNhbd_singleton_iff.mpr ⟨W.ut_ne.symm, _, W.edge_hut, by simp, by simp⟩
  have htNot4 : W.t ∉ bfR4 G l := by
    have huNot := W.notMem_bfR4'
    rw [bfR4'_def] at huNot
    exact notMem_of_adj_notMem_expandGarbage huL huNot (by rw [W.deg_t]; omega) hadj
  have hpos : 1 ≤ G.codegree {W.h, W.t} := by
    rw [codegree_def]
    exact card_pos.mpr ⟨{W.h, u, W.t}, mem_filter.mpr ⟨W.edge_hut, by simp⟩⟩
  rcases codegree_lt_degree_of_notMem_bfR4 W.h_nonLow (by rw [W.deg_t]; omega) htNot4 with
    hlt | hd0
  · have hdt := W.deg_t; omega
  · have hdt := W.deg_t; omega

private lemma R5Witness.cod_hu_le_seven [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} (W : R5Witness G l u) :
    G.codegree {W.h, u} ≤ 7 := by
  have huNot4 : u ∉ bfR4 G l := fun h4 ↦ W.notMem_bfR4' ((bfR4_subset_bfR4' G l) h4)
  rcases codegree_lt_degree_of_notMem_bfR4 W.h_nonLow W.deg_u huNot4 with hlt | hd0
  · have hdu := W.deg_u; omega
  · have := codegree_pair_le_degree_right G W.h u; omega

private lemma r5_second_edge_of_t [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) {u : V} (W : R5Witness G l u) :
    ∃ a b : V, a ≠ b ∧ a ∉ ({W.h, u, W.t} : Finset V) ∧ b ∉ ({W.h, u, W.t} : Finset V) ∧
      ({W.t, a, b} : Finset V) ∈ G.edges ∧
      ∀ g ∈ G.edges, W.t ∈ g → g = {W.h, u, W.t} ∨ g = {W.t, a, b} := by
  rcases exists_second_edge_of_degree_two W.deg_t W.edge_hut (by simp) with
    ⟨e', he'G, hte', he'ne, ht_all⟩
  have hh_not : W.h ∉ e' := fun hh' ↦ he'ne
    (eq_of_codegree_eq_one (W.cod_ht hl) he'G W.edge_hut hh' hte' (by simp) (by simp))
  have hu_not : u ∉ e' := fun hu' ↦ he'ne
    (eq_of_codegree_eq_one W.cod_ut he'G W.edge_hut hu' hte' (by simp) (by simp))
  rcases card_eq_two.mp (by rw [card_erase_of_mem hte', G.edge_card e' he'G] :
      #(e'.erase W.t) = 2) with ⟨a, b, hab, habEq⟩
  rcases mem_erase.mp (habEq ▸ by simp : a ∈ e'.erase W.t) with ⟨hat, hae'⟩
  rcases mem_erase.mp (habEq ▸ by simp : b ∈ e'.erase W.t) with ⟨hbt, hbe'⟩
  have he'_eq : e' = {W.t, a, b} := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxt : x = W.t
      · simp [hxt]
      · have hxer : x ∈ e'.erase W.t := mem_erase.mpr ⟨hxt, hx⟩
        rw [habEq] at hxer; simp only [mem_insert, mem_singleton] at hxer ⊢; tauto
    · simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  subst he'_eq
  refine ⟨a, b, hab, ?_, ?_, he'G, ht_all⟩
  · simp [show a ≠ W.h from fun hEq ↦ hh_not (by simp [hEq]),
      show a ≠ u from fun hEq ↦ hu_not (by simp [hEq]), hat]
  · simp [show b ≠ W.h from fun hEq ↦ hh_not (by simp [hEq]),
      show b ≠ u from fun hEq ↦ hu_not (by simp [hEq]), hbt]

private lemma r5_cover_neighborhood_le_eight [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) {h : V} {F : Finset V}
    (W : ∀ u : F, R5Witness G l u.1) (hh_eq : ∀ u : F, (W u).h = h) (u₀ : F) :
    #(F.attach.filter fun u ↦ ¬ Disjoint ({u.1, (W u).t} : Finset V) {u₀.1, (W u₀).t}) ≤ 8 := by
  let S := F.attach.filter fun u ↦ ¬ Disjoint ({u.1, (W u).t} : Finset V) {u₀.1, (W u₀).t}
  let Nh := ((G.incEdges u₀.1).filter (h ∈ ·)).biUnion fun e ↦ e.erase h
  have hNh_card : #(insert u₀.1 Nh) ≤ 8 := by
    have hsub_u₀ : ∀ e ∈ (G.incEdges u₀.1).filter (h ∈ ·), #(e.erase h \ {u₀.1}) ≤ 1 := by
      intro e he
      rcases mem_filter.mp he with ⟨hei, hhe⟩
      rcases mem_incEdges_iff.mp hei with ⟨heG, hu₀e⟩
      have hhu₀ : h ≠ u₀.1 := hh_eq u₀ ▸ (W u₀).bad_hu.ne
      rcases exists_third_of_mem_edges heG hhe hu₀e hhu₀ with ⟨w, _, _, rfl⟩
      have hsub1 : ({h, u₀.1, w} : Finset V).erase h \ {u₀.1} ⊆ {w} := by
        intro x hx; simp only [mem_sdiff, mem_erase, mem_insert, mem_singleton] at hx ⊢; tauto
      exact (card_le_card hsub1).trans (by simp)
    have hbi_sub : insert u₀.1 Nh ⊆ insert u₀.1
        (((G.incEdges u₀.1).filter (h ∈ ·)).biUnion fun e ↦ e.erase h \ {u₀.1}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxN
      · simp
      · by_cases hxu₀ : x = u₀.1
        · simp [hxu₀]
        · rcases mem_biUnion.mp hxN with ⟨e, hef, hxe⟩
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨e, hef, mem_sdiff.mpr ⟨hxe, by simp [hxu₀]⟩⟩)
    have hcard_bi : #(((G.incEdges u₀.1).filter (h ∈ ·)).biUnion fun e ↦ e.erase h \ {u₀.1}) ≤ 7 :=
      calc #(((G.incEdges u₀.1).filter (h ∈ ·)).biUnion fun e ↦ e.erase h \ {u₀.1})
          ≤ ∑ e ∈ (G.incEdges u₀.1).filter (h ∈ ·), #(e.erase h \ {u₀.1}) := card_biUnion_le
        _ ≤ ∑ _e ∈ (G.incEdges u₀.1).filter (h ∈ ·), 1 := sum_le_sum hsub_u₀
        _ = G.codegree {h, u₀.1} := by
            rw [sum_const, smul_eq_mul, mul_one, ← codegree_pair_eq_card_filter_incEdges]
        _ ≤ 7 := hh_eq u₀ ▸ (W u₀).cod_hu_le_seven
    exact (card_le_card hbi_sub).trans ((card_insert_le _ _).trans (by omega))
  have hval_mem : ∀ u ∈ S, u.1 ∈ insert u₀.1 Nh := by
    intro u hu
    rcases not_disjoint_iff.mp (mem_filter.mp hu).2 with ⟨x, hxu, hxu₀⟩
    have he_u : ({h, u.1, (W u).t} : Finset V) ∈ G.edges := hh_eq u ▸ (W u).edge_hut
    have he_u₀ : ({h, u₀.1, (W u₀).t} : Finset V) ∈ G.edges := hh_eq u₀ ▸ (W u₀).edge_hut
    have hcod_ht : G.codegree {h, (W u).t} = 1 := hh_eq u ▸ (W u).cod_ht hl
    have hcod_ht₀ : G.codegree {h, (W u₀).t} = 1 := hh_eq u₀ ▸ (W u₀).cod_ht hl
    have hhu : h ≠ u.1 := hh_eq u ▸ (W u).bad_hu.ne
    simp only [mem_insert, mem_singleton] at hxu hxu₀
    rcases hxu with h2 | h2 <;> rcases hxu₀ with h1 | h1
    · simp [h2.symm.trans h1]
    · have hu_eq : u.1 = (W u₀).t := h2.symm.trans h1
      have he_u' : ({h, (W u₀).t, (W u).t} : Finset V) ∈ G.edges := hu_eq ▸ he_u
      have heEq := eq_of_codegree_eq_one hcod_ht₀ he_u' he_u₀
        (by simp) (by simp) (by simp) (by simp)
      have hm : (W u).t ∈ ({h, u₀.1, (W u₀).t} : Finset V) := heEq ▸ by simp
      rcases mem_insert.mp hm with hh' | hm'
      · exact absurd hh'.symm (hh_eq u ▸ (W u).bad_ht.ne)
      · rcases mem_insert.mp hm' with hu₀' | ht₀'
        · have he_u'' : ({h, u.1, u₀.1} : Finset V) ∈ G.edges := hu₀' ▸ he_u
          exact mem_insert_of_mem (mem_biUnion.mpr
            ⟨{h, u.1, u₀.1}, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he_u'', by simp⟩, by simp⟩,
              mem_erase.mpr ⟨hhu.symm, by simp⟩⟩)
        · exact absurd (hu_eq.trans (mem_singleton.mp ht₀').symm) (W u).ut_ne
    · have ht_eq : (W u).t = u₀.1 := h2.symm.trans h1
      have he_u' : ({h, u.1, u₀.1} : Finset V) ∈ G.edges := ht_eq ▸ he_u
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨{h, u.1, u₀.1}, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨he_u', by simp⟩, by simp⟩,
          mem_erase.mpr ⟨hhu.symm, by simp⟩⟩)
    · have ht_eq : (W u).t = (W u₀).t := h2.symm.trans h1
      have he_u' : ({h, u.1, (W u₀).t} : Finset V) ∈ G.edges := ht_eq ▸ he_u
      have heEq := eq_of_codegree_eq_one hcod_ht₀ he_u' he_u₀
        (by simp) (by simp) (by simp) (by simp)
      have hm : u.1 ∈ ({h, u₀.1, (W u₀).t} : Finset V) := heEq ▸ by simp
      rcases mem_insert.mp hm with hh' | hm'
      · exact absurd hh'.symm hhu
      · rcases mem_insert.mp hm' with hEq | hm''
        · simp [hEq]
        · exact absurd ((mem_singleton.mp hm'').trans ht_eq.symm) (W u).ut_ne
  exact (card_le_card_of_injOn Subtype.val hval_mem
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq)).trans hNh_card

private lemma exists_pairwise_disjoint_subfamily {α β : Type*} [DecidableEq β]
    (S : Finset α) (P : α → Finset β) (k m : ℕ)
    (hne : ∀ x ∈ S, (P x).Nonempty)
    (hdeg : ∀ x ∈ S, #(S.filter fun y ↦ ¬ Disjoint (P y) (P x)) ≤ m)
    (hcard : k * m < #S) :
    ∃ I ⊆ S, #I = k + 1 ∧ (I : Set α).PairwiseDisjoint P := by
  classical
  induction k generalizing S with
  | zero =>
    rcases card_pos.mp (by omega : 0 < #S) with ⟨x, hx⟩
    exact ⟨{x}, singleton_subset_iff.mpr hx, card_singleton x, by
      rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton x P⟩
  | succ k ih =>
    rcases card_pos.mp (by omega : 0 < #S) with ⟨x, hx⟩
    let B := S.filter fun y ↦ ¬ Disjoint (P y) (P x)
    have hB_le : #B ≤ m := hdeg x hx
    let S' := S \ B
    have hS'_card : k * m < #S' := by
      have h1 : #(S ∩ B) ≤ #B := card_le_card inter_subset_right
      have h2 := card_sdiff_add_card_inter S B
      have h3 : (k + 1) * m = k * m + m := by ring
      dsimp only [S']; omega
    have hne' : ∀ z ∈ S', (P z).Nonempty := fun z hz ↦ hne z (mem_sdiff.mp hz).1
    have hdeg' : ∀ z ∈ S', #(S'.filter fun y ↦ ¬ Disjoint (P y) (P z)) ≤ m := fun z hz ↦
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg z (mem_sdiff.mp hz).1)
    rcases ih S' hne' hdeg' hS'_card with ⟨I', hI'sub, hI'card, hI'disj⟩
    have hx_not_I' : x ∉ I' := fun hxI' ↦ by
      rcases hne x hx with ⟨b, hb⟩
      exact (mem_sdiff.mp (hI'sub hxI')).2 (mem_filter.mpr ⟨hx, not_disjoint_iff.mpr ⟨b, hb, hb⟩⟩)
    refine ⟨insert x I', insert_subset_iff.mpr ⟨hx, hI'sub.trans sdiff_subset⟩,
      by rw [card_insert_of_notMem hx_not_I', hI'card], ?_⟩
    rw [coe_insert]
    refine hI'disj.insert fun y hy _ ↦ ?_
    have hyNotB := (mem_sdiff.mp (hI'sub hy)).2
    have hd : Disjoint (P y) (P x) := by
      by_contra hnd; exact hyNotB (mem_filter.mpr ⟨(mem_sdiff.mp (hI'sub hy)).1, hnd⟩)
    exact hd.symm

private lemma r5_disjoint_thirtyFive_absurd [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l)
    {h : V} {F : Finset V} (W : ∀ u : F, R5Witness G l u.1) (hh_eq : ∀ u : F, (W u).h = h)
    {I : Finset F} (hIcard : #I = 35)
    (hIdisj : (I : Set F).PairwiseDisjoint fun u ↦ ({u.1, (W u).t} : Finset V)) : False := by
  rcases card_pos.mp (by omega : 0 < #I) with ⟨u₁, hu₁I⟩
  let J := I.erase u₁
  have hJcard : #J = 34 := by rw [card_erase_of_mem hu₁I, hIcard]
  have hdisj_u₁ : ∀ u ∈ J, Disjoint ({u.1, (W u).t} : Finset V) {u₁.1, (W u₁).t} := fun u hu ↦
    hIdisj (mem_of_mem_erase hu) hu₁I (mem_erase.mp hu).1
  have hdisj_J : ∀ u ∈ J, ∀ v ∈ J, u ≠ v →
      Disjoint ({u.1, (W u).t} : Finset V) {v.1, (W v).t} := fun u hu v hv huv ↦
    hIdisj (mem_of_mem_erase hu) (mem_of_mem_erase hv) huv
  rcases r5_second_edge_of_t hl (W u₁) with ⟨a₁, b₁, ha₁b₁, ha₁_out, hb₁_out, he'₁, ht₁_all⟩
  rw [hh_eq u₁] at ha₁_out hb₁_out ht₁_all
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at ha₁_out hb₁_out
  have hsecond : ∀ u : F, ∃ e' ∈ G.edges, (W u).t ∈ e' ∧ h ∉ e' ∧ u.1 ∉ e' ∧
      ∀ g ∈ G.edges, (W u).t ∈ g → g = {h, u.1, (W u).t} ∨ g = e' := fun u ↦ by
    rcases r5_second_edge_of_t hl (W u) with ⟨a, b, _, ha_o, hb_o, he', ht_a⟩
    rw [hh_eq u] at ha_o hb_o ht_a
    simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at ha_o hb_o
    exact ⟨{((W u).t), a, b}, he', by simp,
      by simp [(hh_eq u ▸ (W u).bad_ht.ne), ha_o.1.symm, hb_o.1.symm],
      by simp [(W u).ut_ne, ha_o.2.1.symm, hb_o.2.1.symm], ht_a⟩
  let e' : F → Finset V := fun u ↦ Classical.choose (hsecond u)
  have he'_spec : ∀ u : F, e' u ∈ G.edges ∧ (W u).t ∈ e' u ∧ h ∉ e' u ∧ u.1 ∉ e' u ∧
      ∀ g ∈ G.edges, (W u).t ∈ g → g = {h, u.1, (W u).t} ∨ g = e' u := fun u ↦
    Classical.choose_spec (hsecond u)
  have ht_link : ∀ u ∈ J, ∃ c : V, IsLink G (W u₁).t (W u).t {((W u₁).t), a₁, b₁} (e' u) c ∧
      (c = a₁ ∨ c = b₁) := by
    intro u huJ
    have hdu := hdisj_u₁ u huJ
    have ht_ne : (W u₁).t ≠ (W u).t := fun hEq ↦
      disjoint_left.mp hdu (by simp : (W u).t ∈ ({u.1, (W u).t} : Finset V)) (by simp [hEq])
    have htu₁_ne : (W u).t ≠ u₁.1 := fun hEq ↦
      disjoint_left.mp hdu (by simp : (W u).t ∈ ({u.1, (W u).t} : Finset V)) (by simp [hEq])
    have hht₁ : h ≠ (W u₁).t := hh_eq u₁ ▸ (W u₁).bad_ht.ne
    have hhtu : h ≠ (W u).t := hh_eq u ▸ (W u).bad_ht.ne
    have hnot_htt : ({h, (W u₁).t, (W u).t} : Finset V) ∉ G.edges := fun hm ↦
      triple_ne_of_notMem (by simp : (W u).t ∈ {h, (W u₁).t, (W u).t}) hhtu.symm htu₁_ne ht_ne.symm
        (eq_of_codegree_eq_one (hh_eq u₁ ▸ (W u₁).cod_ht hl) hm (hh_eq u₁ ▸ (W u₁).edge_hut)
          (by simp) (by simp) (by simp) (by simp))
    rcases exists_isLink_of_notMem hsat hht₁ hhtu ht_ne hnot_htt with
      ⟨f₁, f₂, c, hlf, _, _⟩ | ⟨f₁, f₂, c, hlf, _, _⟩ | ⟨f₁, f₂, c, hlf, hh1, hh2⟩
    · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, c, hlf⟩)
        (isBadPair_iff.mp (hh_eq u₁ ▸ (W u₁).bad_ht)).2
    · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, c, hlf⟩)
        (isBadPair_iff.mp (hh_eq u ▸ (W u).bad_ht)).2
    · have hf₁_eq : f₁ = {(W u₁).t, a₁, b₁} := by
        rcases ht₁_all f₁ hlf.mem_edges_left hlf.mem_left with h1 | h2
        exacts [absurd (h1 ▸ by simp) hh1, h2]
      have hf₂_eq : f₂ = e' u := by
        rcases (he'_spec u).2.2.2.2 f₂ hlf.mem_edges_right hlf.mem_right with h1 | h2
        exacts [absurd (h1 ▸ by simp) hh2, h2]
      subst hf₁_eq hf₂_eq
      have hcf₁ : c ∈ ({(W u₁).t, a₁, b₁} : Finset V) :=
        (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self c)).1
      have hcf₂ : c ∈ e' u := (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self c)).2
      simp only [mem_insert, mem_singleton] at hcf₁
      rcases hcf₁ with hc | hc | hc
      · exact absurd (hc ▸ hcf₂) hlf.notMem_right
      · exact ⟨c, hlf, Or.inl hc⟩
      · exact ⟨c, hlf, Or.inr hc⟩
  have htt'_link : ∀ u ∈ J, ∀ v ∈ J, u ≠ v →
      ∃ c : V, (e' u) ∩ (e' v) = {c} := by
    intro u huJ v hvJ huv
    have hduv := hdisj_J u huJ v hvJ huv
    have ht_ne : (W u).t ≠ (W v).t := fun hEq ↦
      disjoint_left.mp hduv (by simp : (W u).t ∈ ({u.1, (W u).t} : Finset V)) (by simp [hEq])
    have htv_u : (W v).t ≠ u.1 := fun hEq ↦
      disjoint_left.mp hduv (by simp : u.1 ∈ ({u.1, (W u).t} : Finset V)) (by simp [hEq.symm])
    have hhtu : h ≠ (W u).t := hh_eq u ▸ (W u).bad_ht.ne
    have hhtv : h ≠ (W v).t := hh_eq v ▸ (W v).bad_ht.ne
    have hnot_htt : ({h, (W u).t, (W v).t} : Finset V) ∉ G.edges := fun hm ↦
      triple_ne_of_notMem (by simp : (W v).t ∈ {h, (W u).t, (W v).t}) hhtv.symm htv_u ht_ne.symm
        (eq_of_codegree_eq_one (hh_eq u ▸ (W u).cod_ht hl) hm (hh_eq u ▸ (W u).edge_hut)
          (by simp) (by simp) (by simp) (by simp))
    rcases exists_isLink_of_notMem hsat hhtu hhtv ht_ne hnot_htt with
      ⟨f₁, f₂, c, hlf, _, _⟩ | ⟨f₁, f₂, c, hlf, _, _⟩ | ⟨f₁, f₂, c, hlf, hh1, hh2⟩
    · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, c, hlf⟩)
        (isBadPair_iff.mp (hh_eq u ▸ (W u).bad_ht)).2
    · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, c, hlf⟩)
        (isBadPair_iff.mp (hh_eq v ▸ (W v).bad_ht)).2
    · have hf₁_eq : f₁ = e' u := by
        rcases (he'_spec u).2.2.2.2 f₁ hlf.mem_edges_left hlf.mem_left with h1 | h2
        exacts [absurd (h1 ▸ by simp) hh1, h2]
      have hf₂_eq : f₂ = e' v := by
        rcases (he'_spec v).2.2.2.2 f₂ hlf.mem_edges_right hlf.mem_right with h1 | h2
        exacts [absurd (h1 ▸ by simp) hh2, h2]
      exact ⟨c, hf₁_eq ▸ hf₂_eq ▸ hlf.inter_eq⟩
  classical
  let Ja := J.filter fun u ↦ e' u ∩ {(W u₁).t, a₁, b₁} = {a₁}
  let Jb := J.filter fun u ↦ e' u ∩ {(W u₁).t, a₁, b₁} = {b₁}
  have hJ_sub : J ⊆ Ja ∪ Jb := fun u huJ ↦ by
    rcases ht_link u huJ with ⟨c, hlf, rfl | rfl⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨huJ, by rw [inter_comm]; exact hlf.inter_eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨huJ, by rw [inter_comm]; exact hlf.inter_eq⟩)
  have h17_or : 17 ≤ #Ja ∨ 17 ≤ #Jb := by
    have := (card_le_card hJ_sub).trans (card_union_le Ja Jb); omega
  have hpigeon_absurd : ∀ x y : V, ({(W u₁).t, x, y} : Finset V) = {(W u₁).t, a₁, b₁} →
      x ≠ y → x ∉ ({h, u₁.1, (W u₁).t} : Finset V) → y ∉ ({h, u₁.1, (W u₁).t} : Finset V) →
      ∀ Jx ⊆ J, 17 ≤ #Jx → (∀ u ∈ Jx, e' u ∩ {(W u₁).t, a₁, b₁} = {x}) → False := by
    intro x y hxyEq hxy hx_out hy_out Jx hJx_sub hJx17 hJx_inter
    simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hx_out hy_out
    have hb_third : ∀ u ∈ Jx, ∃ b : V, b ≠ (W u).t ∧ b ≠ x ∧ e' u = {(W u).t, x, b} ∧
        b ∈ openNhbd G {u₁.1} := by
      intro u huJx
      have huJ := hJx_sub huJx
      rcases ht_link u huJ with ⟨_, hlf_t, _⟩
      have hx_in_eu : x ∈ e' u :=
        (mem_inter.mp ((hJx_inter u huJx).symm ▸ mem_singleton_self x)).1
      have hxtu : (W u).t ≠ x := fun hEq ↦ hlf_t.notMem_left (hxyEq ▸ hEq ▸ by simp)
      rcases exists_third_of_mem_edges (he'_spec u).1 (he'_spec u).2.1 hx_in_eu hxtu with
        ⟨b, hbtu, hbx, heu_eq⟩
      refine ⟨b, hbtu, hbx, heu_eq, ?_⟩
      have hdu := hdisj_u₁ u huJ
      have hu₁_ne_tu : u₁.1 ≠ (W u).t := fun hEq ↦
        disjoint_left.mp hdu (by simp : (W u).t ∈ ({u.1, (W u).t} : Finset V)) (by simp [hEq])
      have hu₁_ne_u : u₁.1 ≠ u.1 := fun hEq ↦
        disjoint_left.mp hdu (by simp : u.1 ∈ ({u.1, (W u).t} : Finset V)) (by simp [hEq])
      have hhu₁ : h ≠ u₁.1 := hh_eq u₁ ▸ (W u₁).bad_hu.ne
      have hhtu : h ≠ (W u).t := hh_eq u ▸ (W u).bad_ht.ne
      have hnot_hut : ({h, u₁.1, (W u).t} : Finset V) ∉ G.edges := fun hm ↦
        triple_ne_of_notMem (by simp : u₁.1 ∈ {h, u₁.1, (W u).t}) hhu₁.symm hu₁_ne_u hu₁_ne_tu
          (eq_of_codegree_eq_one (hh_eq u ▸ (W u).cod_ht hl) hm (hh_eq u ▸ (W u).edge_hut)
            (by simp) (by simp) (by simp) (by simp))
      rcases exists_isLink_of_notMem hsat hhu₁ hhtu hu₁_ne_tu hnot_hut with
        ⟨f₁, f₂, q, hlf, _, _⟩ | ⟨f₁, f₂, q, hlf, _, _⟩ | ⟨f₁, f₂, q, hlf, hh1, hh2⟩
      · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, q, hlf⟩)
          (isBadPair_iff.mp (hh_eq u₁ ▸ (W u₁).bad_hu)).2
      · exact absurd (isGoodPair_iff.mpr ⟨f₁, f₂, q, hlf⟩)
          (isBadPair_iff.mp (hh_eq u ▸ (W u).bad_ht)).2
      · have hf₂_eq : f₂ = {(W u).t, x, b} := by
          rcases (he'_spec u).2.2.2.2 f₂ hlf.mem_edges_right hlf.mem_right with h1 | h2
          exacts [absurd (h1 ▸ by simp) hh2, h2.trans heu_eq]
        have hqf₁ : q ∈ f₁ := (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self q)).1
        have hqf₂ : q ∈ ({(W u).t, x, b} : Finset V) :=
          hf₂_eq ▸ (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self q)).2
        have hq_ne_x : q ≠ x := fun hqx ↦ by
          have hxf₁ : x ∈ f₁ := hqx ▸ hqf₁
          rcases exists_third_of_mem_edges hlf.mem_edges_left hlf.mem_left hxf₁ hx_out.2.1.symm
            with ⟨z, hzu₁, hzx, hf₁_eq⟩
          have he_uxz : ({u₁.1, x, z} : Finset V) ∈ G.edges := hf₁_eq ▸ hlf.mem_edges_left
          have he₁_hut : ({h, u₁.1, (W u₁).t} : Finset V) ∈ G.edges :=
            hh_eq u₁ ▸ (W u₁).edge_hut
          by_cases hzy : z = y
          · have he_uxy : ({u₁.1, x, y} : Finset V) ∈ G.edges := hzy ▸ he_uxz
            exact (W u₁).no_house ⟨x, y, hxy,
              hh_eq u₁ ▸ by simp [hx_out.1, hx_out.2.1, hx_out.2.2],
              hh_eq u₁ ▸ by simp [hy_out.1, hy_out.2.1, hy_out.2.2],
              he_uxy, hxyEq.symm ▸ he'₁⟩
          · have hzh : z ≠ h := fun hEq ↦ hh1 (hf₁_eq ▸ by simp [hEq])
            have hzt₁ : z ≠ (W u₁).t := fun hEq ↦ by
              have htri_ht₁ : h ≠ (W u₁).t := hh_eq u₁ ▸ (W u₁).bad_ht.ne
              have he_uxt₁ : ({u₁.1, x, (W u₁).t} : Finset V) ∈ G.edges := hEq ▸ he_uxz
              exact triple_ne_of_notMem (by simp : h ∈ {h, u₁.1, (W u₁).t}) hhu₁
                hx_out.1.symm htri_ht₁
                (eq_of_codegree_eq_one (W u₁).cod_ut he₁_hut he_uxt₁
                  (by simp) (by simp) (by simp) (by simp))
            have hlink_u₁t₁ : IsLink G u₁.1 (W u₁).t {u₁.1, x, z} {(W u₁).t, x, y} x := by
              refine isLink_iff.mpr ⟨(W u₁).ut_ne, he_uxz, hxyEq.symm ▸ he'₁, by simp,
                by simp [(W u₁).ut_ne, hx_out.2.1.symm, hy_out.2.1.symm], by simp,
                by simp [(W u₁).ut_ne.symm, hx_out.2.2.symm, hzt₁.symm], ?_⟩
              ext w; simp only [mem_inter, mem_singleton]
              refine ⟨fun ⟨hw1, hw2⟩ ↦ ?_, by rintro rfl; simp⟩
              simp only [mem_insert, mem_singleton] at hw1 hw2
              rcases hw1 with rfl | rfl | rfl
              · exfalso; simp [(W u₁).ut_ne, hx_out.2.1.symm, hy_out.2.1.symm] at hw2
              · rfl
              · exfalso; simp [hzt₁, hzx, hzy] at hw2
            exact hsat.not_embeds (hlink_u₁t₁.embeds_looseCycle_of_edge
              (show ({u₁.1, (W u₁).t, h} : Finset V) ∈ G.edges by
                rw [triple_perm₂₃₁]; exact he₁_hut)
              (by rw [mem_union, not_or]; exact ⟨by simp [hhu₁, hx_out.1.symm, hzh.symm],
                by simp [(hh_eq u₁ ▸ (W u₁).bad_ht.ne), hx_out.1.symm, hy_out.1.symm]⟩))
        have hqb : q = b := by
          simp only [mem_insert, mem_singleton] at hqf₂
          rcases hqf₂ with rfl | rfl | rfl
          exacts [absurd hqf₁ hlf.notMem_left, absurd rfl hq_ne_x, rfl]
        subst hqb
        exact mem_openNhbd_singleton_iff.mpr
          ⟨fun hEq ↦ hlf.notMem_right (hf₂_eq ▸ by simp [hEq]),
            f₁, hlf.mem_edges_left, hqf₁, hlf.mem_left⟩
    let bfn : F → V := fun u ↦ if hu : u ∈ Jx then Classical.choose (hb_third u hu) else x
    have hbfn_eq : ∀ u (hu : u ∈ Jx), bfn u = Classical.choose (hb_third u hu) := fun u hu ↦ by
      dsimp only [bfn]; split_ifs; rfl
    have hbfn_mem : ∀ u ∈ Jx, bfn u ∈ openNhbd G {u₁.1} := fun u hu ↦
      hbfn_eq u hu ▸ (Classical.choose_spec (hb_third u hu)).2.2.2
    have hbfn_inj : Set.InjOn bfn Jx := by
      intro u hu v hv hbeq
      by_contra huv
      have hsu : bfn u ≠ (W u).t ∧ bfn u ≠ x ∧ e' u = {(W u).t, x, bfn u} := by
        have hs := Classical.choose_spec (hb_third u hu)
        have hd := hbfn_eq u hu
        exact ⟨hd ▸ hs.1, hd ▸ hs.2.1, hd ▸ hs.2.2.1⟩
      have hsv : bfn v ≠ (W v).t ∧ bfn v ≠ x ∧ e' v = {(W v).t, x, bfn v} := by
        have hs := Classical.choose_spec (hb_third v hv)
        have hd := hbfn_eq v hv
        exact ⟨hd ▸ hs.1, hd ▸ hs.2.1, hd ▸ hs.2.2.1⟩
      rcases htt'_link u (hJx_sub hu) v (hJx_sub hv) huv with ⟨c, hceqv⟩
      have hx_both : x ∈ e' u ∩ e' v := mem_inter.mpr ⟨hsu.2.2 ▸ by simp, hsv.2.2 ▸ by simp⟩
      have hb_both : bfn u ∈ e' u ∩ e' v :=
        mem_inter.mpr ⟨hsu.2.2 ▸ by simp, hsv.2.2 ▸ hbeq ▸ by simp⟩
      rw [hceqv, mem_singleton] at hx_both hb_both
      exact hsu.2.1 (hb_both.trans hx_both.symm)
    have hcard_le : #Jx ≤ #(openNhbd G {u₁.1}) := card_le_card_of_injOn bfn hbfn_mem hbfn_inj
    have hnhbd_le := card_openNhbd_singleton_le G u₁.1
    have hdu₁ := (W u₁).deg_u
    omega
  rcases h17_or with hJa | hJb
  · exact hpigeon_absurd a₁ b₁ rfl ha₁b₁
      (by simp [ha₁_out.1, ha₁_out.2.1, ha₁_out.2.2])
      (by simp [hb₁_out.1, hb₁_out.2.1, hb₁_out.2.2]) Ja (filter_subset _ J) hJa
      (fun u hu ↦ (mem_filter.mp hu).2)
  · exact hpigeon_absurd b₁ a₁ (triple_perm₁₃₂ (W u₁).t a₁ b₁) ha₁b₁.symm
      (by simp [hb₁_out.1, hb₁_out.2.1, hb₁_out.2.2])
      (by simp [ha₁_out.1, ha₁_out.2.1, ha₁_out.2.2]) Jb (filter_subset _ J) hJb
      (fun u hu ↦ (mem_filter.mp hu).2)

/-- Natural-number product bound on the codegree-`1` slice `garbageR5CodegOne G l`: in a
`C_3^{(3)}`-saturated `3`-uniform hypergraph with `#G.edges ≤ 2 * Fintype.card V` and `9 ≤ l`,
`#(garbageR5CodegOne G l) * l ≤ 2000 * Fintype.card V` (in fact `≤ 1632 * Fintype.card V`). -/
theorem card_garbageR5CodegOne_mul_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 9 ≤ l) :
    #(garbageR5CodegOne G l) * l ≤ 2000 * Fintype.card V := by
  let R5c := garbageR5CodegOne G l
  let W₀ : ∀ u : R5c, R5Witness G l u.1 := fun u ↦
    Classical.choice (nonempty_r5Witness u.2)
  let fiber : V → Finset V := fun h ↦
    (R5c.attach.filter fun u ↦ (W₀ u).h = h).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : R5c ⊆ (nonLowVertices G l).biUnion fiber := fun u hu ↦
    mem_biUnion.mpr ⟨(W₀ ⟨u, hu⟩).h, (W₀ ⟨u, hu⟩).h_nonLow,
      mem_map.mpr ⟨⟨u, hu⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩
  have hfiber_le : ∀ h ∈ nonLowVertices G l, #(fiber h) ≤ 272 := by
    intro h _; by_contra hgt
    have hf_sub : fiber h ⊆ R5c := fun u hu ↦ by
      rcases mem_map.mp hu with ⟨u', _, rfl⟩; exact u'.2
    let F := fiber h
    let W : ∀ u : F, R5Witness G l u.1 := fun u ↦ W₀ ⟨u.1, hf_sub u.2⟩
    have hh_eq : ∀ u : F, (W u).h = h := fun u ↦ by
      rcases mem_map.mp u.2 with ⟨u', hu'f, hval⟩
      exact (congrArg (fun a ↦ (W₀ a).h)
        (Subtype.ext hval.symm : (⟨u.1, hf_sub u.2⟩ : _) = u')).trans (mem_filter.mp hu'f).2
    have hFatt : #F.attach = #(fiber h) := card_attach
    rcases exists_pairwise_disjoint_subfamily F.attach
        (fun u : F ↦ ({u.1, (W u).t} : Finset V)) 34 8
        (fun u _ ↦ ⟨u.1, by simp⟩)
        (fun u _ ↦ r5_cover_neighborhood_le_eight hl W hh_eq u)
        (by omega) with
      ⟨I, _, hIcard, hIdisj⟩
    exact r5_disjoint_thirtyFive_absurd hsat hl W hh_eq hIcard hIdisj
  calc #R5c * l
      ≤ #((nonLowVertices G l).biUnion fiber) * l := Nat.mul_le_mul_right l (card_le_card hsub)
    _ ≤ (∑ h ∈ nonLowVertices G l, #(fiber h)) * l := Nat.mul_le_mul_right l card_biUnion_le
    _ ≤ (∑ _h ∈ nonLowVertices G l, 272) * l :=
        Nat.mul_le_mul_right l (sum_le_sum hfiber_le)
    _ = 272 * (#(nonLowVertices G l) * l) := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ 272 * (6 * Fintype.card V) :=
        Nat.mul_le_mul_left 272 (card_nonLowVertices_mul_le_six_mul hE l)
    _ ≤ 2000 * Fintype.card V := by omega

/-- Real-valued division form on `garbageR5CodegOne G l`:
`(#(garbageR5CodegOne G l) : ℝ) ≤ 2000 * (Fintype.card V : ℝ) / (l : ℝ)`. -/
theorem card_garbageR5CodegOne_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 9 ≤ l) :
    (#(garbageR5CodegOne G l) : ℝ) ≤ 2000 * (Fintype.card V : ℝ) / (l : ℝ) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  rw [le_div_iff₀ hlR]
  exact_mod_cast card_garbageR5CodegOne_mul_le hsat hE hl

/-- Natural-number product bound on `garbageR5`:
`#(garbageR5 G l) * l ≤ 2000 * Fintype.card V`. -/
theorem card_garbageR5_mul_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 9 ≤ l) :
    #(garbageR5 G l) * l ≤ 2000 * Fintype.card V := by
  rw [garbageR5_eq_garbageR5CodegOne]
  exact card_garbageR5CodegOne_mul_le hsat hE hl

/-- Real-valued division bound on `garbageR5`:
`(#(garbageR5 G l) : ℝ) ≤ 2000 * (Fintype.card V : ℝ) / (l : ℝ)`. -/
theorem card_garbageR5_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 9 ≤ l) :
    (#(garbageR5 G l) : ℝ) ≤ 2000 * (Fintype.card V : ℝ) / (l : ℝ) := by
  rw [garbageR5_eq_garbageR5CodegOne]
  exact card_garbageR5CodegOne_le_real hsat hE hl

end GarbageR5Bound

end Papers.arxiv_2202_07149

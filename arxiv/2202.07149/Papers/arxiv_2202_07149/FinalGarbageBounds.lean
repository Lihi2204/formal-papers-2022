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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2202_07149.DoubleNeighborBound
public import Papers.arxiv_2202_07149.EarlyGarbageBounds
public import Papers.arxiv_2202_07149.HelpfulVertices
public import Papers.arxiv_2202_07149.HubCover
public import Papers.arxiv_2202_07149.LowDegreeEdges
public import Papers.arxiv_2202_07149.ThreeVertices

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# Final Garbage Bounds: `R₁₀` (`Lemma 6.13`), `𝐑`, `bfRFinal`, and `o(n)` Size (`Lemma 6.14`)

Formalizes Lemma 6.13 and Lemma 6.14 of Section 6 (`arXiv:2202.07149`), completing the
quantitative and asymptotic
control of all garbage sets `R₁`–`R₁₀`, `𝐑`, and `bfRFinal = expandGarbage G l (bfR G l)`:

1. **Linear and `O(|V| / l)` bounds on `garbageR10`**:
   `card_garbageR10_le_linear` (`#(garbageR10 G l) ≤ 300 * l`), `card_garbageR10_mul_le`, and
   `card_garbageR10_le_real` (`(#(garbageR10 G l) : ℝ) ≤ |V| / l`).
2. **One-step final expansion `bfRFinal` and quantitative `O(|V| / l)` bounds on `bfR` and
   `bfRFinal`**:
   `bfRFinal`, `bfRFinal_def`, `mem_bfRFinal_iff`, `bfR_subset_bfRFinal`, `card_bfR_le_real`, and
   `card_bfRFinal_le_real`.
3. **Asymptotics of `ell` and `o(n)` garbage bounds**:
   `tendsto_ell_atTop`, `eventually_pow_five_ell_le`, `isLittleO_card_bfR`, and
   `isLittleO_card_bfRFinal`.

## Main declarations

- `Papers.arxiv_2202_07149.card_garbageR10_le_linear`, `card_garbageR10_mul_le`,
  `card_garbageR10_le_real`
- `Papers.arxiv_2202_07149.bfRFinal`, `bfRFinal_def`, `bfR_subset_bfRFinal`,
  `card_bfR_le_real`, `card_bfRFinal_le_real`
- `Papers.arxiv_2202_07149.tendsto_ell_atTop`, `eventually_pow_five_ell_le`,
  `isLittleO_card_bfR`, `isLittleO_card_bfRFinal`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

-  (lines 1411–1444):
  `card_garbageR10_le_linear`, `card_garbageR10_mul_le`, `card_garbageR10_le_real`.
-  (lines 1448–1461): `bfRFinal`, `card_bfR_le_real`, `card_bfRFinal_le_real`,
  `tendsto_ell_atTop`, `eventually_pow_five_ell_le`, `isLittleO_card_bfR`,
  `isLittleO_card_bfRFinal`.

## Formalization Notes

In the proof of Lemma 6.13 (, line 1429),
for a `t, v`-link `(f₁, f₂)` with `f₁ = {x, t, v₁}` and `u ∈ f₁ ∪ f₂`, `u ∉ N(x)` implies `u ∈ f₂`
and `x ∉ f₂` (center `v₁`), yielding `f₂ = {u, v, v₁}` rather than `f₂ = {x, v, v₁}`; since
`d(u) ≥ 4` and `d(v₁) ≥ 3`, `f₂` and `g₂ = {x, v, v₁}` are distinct edges on `v` avoiding `1`-flat
`2`-vertices, and inserting `e₅ = {u, t, v₁}` still forces a fourth edge on `v`, preserving
`d(v) ≥ 4`, `flat(v) ≤ d(v) - 2`, and `rich(v) ≥ 1`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset Asymptotics TauCeti TauCeti.UniformHypergraph

/-! ### 1. Combinatorial, Garbage-Exclusion, and Discharging Helpers -/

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

private lemma not_six_cycle [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {x y z a b c : V}
    (hp : List.Pairwise (· ≠ ·) [x, y, z, a, b, c])
    (he1 : ({x, y, a} : Finset V) ∈ G.edges)
    (he2 : ({y, z, b} : Finset V) ∈ G.edges)
    (he3 : ({z, x, c} : Finset V) ∈ G.edges) : False :=
  hsat.not_embeds (looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨x, y, z, a, b, c, hp,
    he1, he2, he3⟩)

private lemma edges_of_deg_two [DecidableEq V] {G : UniformHypergraph 3 V} {t : V}
    {e₁ e₂ : Finset V} (hdt : G.degree t = 2) (hne : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.edges) (ht₁ : t ∈ e₁) (he₂ : e₂ ∈ G.edges) (ht₂ : t ∈ e₂)
    {g : Finset V} (hg : g ∈ G.edges) (htg : t ∈ g) : g = e₁ ∨ g = e₂ := by
  have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ G.incEdges t := fun f hf ↦ by
    rcases mem_insert.mp hf with rfl | hf'
    · exact mem_incEdges_iff.mpr ⟨he₁, ht₁⟩
    · exact (mem_singleton.mp hf') ▸ mem_incEdges_iff.mpr ⟨he₂, ht₂⟩
  have hinc := incEdges_eq_of_subset_card hsub (by rw [card_pair hne, hdt])
  have hm : g ∈ ({e₁, e₂} : Finset (Finset V)) := hinc ▸ mem_incEdges_iff.mpr ⟨hg, htg⟩
  simpa using hm

private lemma ne_of_mem_low_mem_nonLow [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u h : V}
    (hu : u ∈ lowVertices G l) (hh : h ∈ nonLowVertices G l) : u ≠ h := fun hEq ↦
  disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hu (hEq ▸ hh)

private lemma notMem_bfR4'_of_notMem_bfR9' [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {z : V} (hz : z ∉ bfR9' G l) : z ∉ bfR4' G l :=
  fun hm ↦ hz <| bfR8'_subset_bfR9' G l <| bfR7'_subset_bfR8' G l <|
    bfR6'_subset_bfR7' G l <| bfR5'_subset_bfR6' G l <| bfR4'_subset_bfR5' G l hm

private lemma notMem_bfR2_of_notMem_bfR9' [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {z : V} (hz : z ∉ bfR9' G l) : z ∉ bfR2 G l :=
  fun hm ↦ notMem_bfR4'_of_notMem_bfR9' hz <| bfR3'_subset_bfR4' G l <|
    bfR2'_subset_bfR3' G l <| bfR2_subset_bfR2' G l hm

private lemma notMem_garbageR1_of_notMem_bfR9' [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) {z : V} (hz : z ∉ bfR9' G l) :
    z ∉ garbageR1 G l :=
  fun hm ↦ notMem_bfR2_of_notMem_bfR9' hz <| bfR1'_subset_bfR2 G l <|
    bfR1_subset_bfR1' G hl <| garbageR1_subset_bfR1 G l hm

private lemma oneFlatTwoCount_le_degree_sub_two [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} {e₁ e₂ : Finset V} (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ G.incEdges v) (he₂ : e₂ ∈ G.incEdges v)
    (hno₁ : ¬ ∃ t ∈ e₁, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t)
    (hno₂ : ¬ ∃ t ∈ e₂, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) :
    oneFlatTwoCount G l v ≤ G.degree v - 2 := by
  classical
  rw [oneFlatTwoCount_def]
  have hS : ({e₁, e₂} : Finset (Finset V)) ⊆ G.incEdges v := fun g hg ↦ by
    rcases mem_insert.mp hg with rfl | hg'
    · exact he₁
    · exact (mem_singleton.mp hg') ▸ he₂
  have hsub : ((G.incEdges v).filter fun e ↦
      ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) ⊆ G.incEdges v \ {e₁, e₂} := by
    intro g hg
    refine mem_sdiff.mpr ⟨(mem_filter.mp hg).1, fun hgS ↦ ?_⟩
    rcases mem_insert.mp hgS with rfl | hg'
    · exact hno₁ (mem_filter.mp hg).2
    · exact hno₂ ((mem_singleton.mp hg') ▸ (mem_filter.mp hg).2)
  have hle := card_le_card hsub
  rwa [card_sdiff_of_subset hS, card_pair h12, ← degree_def] at hle

private lemma no_oneFlat_two_of_two_other [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {a v b : V}
    (ha : a ∈ nonLowVertices G l ∨ 3 ≤ G.degree a) (hb : 3 ≤ G.degree b) :
    ¬ ∃ t ∈ ({a, v, b} : Finset V), t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t := by
  rintro ⟨t, hte, htv, hdt, hft⟩
  simp only [mem_insert, mem_singleton] at hte
  rcases hte with rfl | rfl | rfl
  · rcases ha with haM | ha3
    · exact ne_of_mem_low_mem_nonLow (isKFlat_iff.mp hft).1 haM rfl
    · omega
  · exact htv rfl
  · omega

private lemma mll_triple_match [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {h₁ h₂ u₁ u₂ v₁ v₂ : V}
    (hh1 : h₁ ∈ nonLowVertices G l) (hh2 : h₂ ∈ nonLowVertices G l)
    (hu1 : u₁ ∈ lowVertices G l) (hu2 : u₂ ∈ lowVertices G l)
    (hv1 : v₁ ∈ lowVertices G l) (hv2 : v₂ ∈ lowVertices G l)
    (h1 : u₁ ≠ v₁) (heq : ({h₁, u₁, v₁} : Finset V) = {h₂, u₂, v₂}) :
    h₁ = h₂ ∧ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) := by
  have hmh1 : h₁ ∈ ({h₂, u₂, v₂} : Finset V) := heq ▸ by simp
  have hh12 : h₁ = h₂ := by
    simp only [mem_insert, mem_singleton] at hmh1
    rcases hmh1 with rfl | rfl | rfl
    · rfl
    · exact absurd rfl (ne_of_mem_low_mem_nonLow hu2 hh1).symm
    · exact absurd rfl (ne_of_mem_low_mem_nonLow hv2 hh1).symm
  subst hh12
  have hmu1 : u₁ ∈ ({h₁, u₂, v₂} : Finset V) := heq ▸ by simp
  have hmv1 : v₁ ∈ ({h₁, u₂, v₂} : Finset V) := heq ▸ by simp
  have hu1_c : u₁ = u₂ ∨ u₁ = v₂ := by simpa [ne_of_mem_low_mem_nonLow hu1 hh1] using hmu1
  have hv1_c : v₁ = u₂ ∨ v₁ = v₂ := by simpa [ne_of_mem_low_mem_nonLow hv1 hh1] using hmv1
  refine ⟨rfl, ?_⟩
  rcases hu1_c with rfl | rfl <;> rcases hv1_c with rfl | rfl
  · exact absurd rfl h1
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl h1

private lemma isRichWithRecipient_g2_of_not_needy [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {x v v₁ : V}
    (hxM : x ∈ nonLowVertices G l) (hvL : v ∈ lowVertices G l) (hv₁L : v₁ ∈ lowVertices G l)
    (hvv₁ : v ≠ v₁) (hg₂ : ({x, v, v₁} : Finset V) ∈ G.edges)
    (hvR9 : v ∉ bfR9' G l) (hnotH : ¬ IsHelpful G l v)
    (huns : IsUnsupported G l v) (hdv7 : G.degree v ≤ 7)
    (hrich_xv₁ : IsRichPair G l x v₁) (hnv : ¬ IsNeedyVertex G l v) :
    IsRichWithRecipient G l {x, v, v₁} v ∧ 1 ≤ richCount G l v := by
  classical
  have hcod3 : 3 ≤ G.codegree {x, v₁} := (isRichPair_iff.mp hrich_xv₁).2.2
  have hdv₁3 : 3 ≤ G.degree v₁ := hcod3.trans (codegree_pair_le_degree_right G x v₁)
  have hnf_v₁ : ¬ IsKFlat G l 1 v₁ := by
    intro hfv₁
    have hle : G.codegree {x, v₁} ≤ mWeight G l v₁ := by
      rw [mWeight_eq_sum_codegree]
      exact single_le_sum (f := fun h ↦ G.codegree {h, v₁}) (fun _ _ ↦ Nat.zero_le _) hxM
    have hmw := (isKFlat_iff.mp hfv₁).2
    omega
  have hnv₁ : ¬ IsNeedyVertex G l v₁ := by
    intro hn'
    rcases (isNeedyVertex_iff.mp hn').2 with hd2 | ⟨_, hf1⟩
    · omega
    · exact hnf_v₁ hf1
  have hnn : ¬ IsNeedyEdge G l {x, v, v₁} := by
    intro hneedy
    rcases isNeedyEdge_iff.mp hneedy with ⟨r, hrw⟩
    rcases isNeedyWithRecipient_iff.mp hrw with ⟨_, h0, hh0, a, haL, hrL, _, heEq, hnr, _⟩
    rcases mll_triple_match hxM hh0 hvL haL hv₁L hrL hvv₁ heEq with ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
    · exact hnv₁ hnr
    · exact hnv hnr
  have hnrich_xv : ¬ IsRichPair G l x v := fun hr ↦
    hnotH (isHelpful_of_isRichPair hsat hl hn hvR9 hr)
  have hnexc : ¬ IsExceptionalEdge G l {x, v, v₁} := by
    intro hexEdge
    rcases isExceptionalEdge_iff.mp hexEdge with ⟨r, hexc⟩
    have hexc' := hexc
    rcases isExceptionalWithException_iff.mp hexc with
      ⟨_, h0, hh0, a, haL, hrL, _, heEq, _, hcod2, _, _⟩
    rcases mll_triple_match hxM hh0 hvL hrL hv₁L haL hvv₁ heEq with ⟨hh, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · rw [← h1] at hexc'
      exact hnotH (isHelpful_of_isExceptionalWithException hsat hl hn hvR9 hexc')
    · rw [← hh, ← h2] at hcod2; omega
  have hrw : IsRichWithRecipient G l {x, v, v₁} v := isRichWithRecipient_iff.mpr
    ⟨hg₂, hnn, hnexc, x, hxM, v₁, hv₁L, hvL, hvv₁.symm, triple_132 x v v₁,
      hdv7, huns, hnrich_xv, Or.inl hrich_xv₁⟩
  have hrc : 1 ≤ richCount G l v := by
    rw [richCount_def]
    exact card_pos.mpr ⟨{x, v, v₁}, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨hg₂, by simp⟩, hrw⟩⟩
  exact ⟨hrw, hrc⟩

private lemma helpful_contradiction_of_second_mll [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {x y v v₁ z : V}
    (hxM : x ∈ nonLowVertices G l) (hyM : y ∈ nonLowVertices G l) (hxy : x ≠ y)
    (hvL : v ∈ lowVertices G l) (hv₁L : v₁ ∈ lowVertices G l) (hzL : z ∈ lowVertices G l)
    (hvv₁ : v ≠ v₁) (hvz : v ≠ z)
    (hg₂ : ({x, v, v₁} : Finset V) ∈ G.edges) (he' : ({y, v, z} : Finset V) ∈ G.edges)
    (hvR9 : v ∉ bfR9' G l) (hnotH : ¬ IsHelpful G l v)
    (huns : IsUnsupported G l v) (hdv3 : 3 ≤ G.degree v) (hdv5 : G.degree v ≤ 5)
    (hrich_xv₁ : IsRichPair G l x v₁) (hdz3 : 3 ≤ G.degree z) (hnz : ¬ IsNeedyVertex G l z) :
    False := by
  classical
  have hg₂_ne : ({x, v, v₁} : Finset V) ≠ {y, v, z} := fun hEq ↦ by
    have hm : x ∈ ({y, v, z} : Finset V) := hEq ▸ by simp
    simp [hxy, (ne_of_mem_low_mem_nonLow hvL hxM).symm,
      (ne_of_mem_low_mem_nonLow hzL hxM).symm] at hm
  have hg₂_inc : ({x, v, v₁} : Finset V) ∈ G.incEdges v := mem_incEdges_iff.mpr ⟨hg₂, by simp⟩
  have he'_inc : ({y, v, z} : Finset V) ∈ G.incEdges v := mem_incEdges_iff.mpr ⟨he', by simp⟩
  have hnf_v : ¬ IsKFlat G l 1 v := by
    intro hfv
    have hx1 : 1 ≤ #(({x, v, v₁} : Finset V) ∩ nonLowVertices G l) :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨by simp, hxM⟩⟩
    have hy1 : 1 ≤ #(({y, v, z} : Finset V) ∩ nonLowVertices G l) :=
      card_pos.mpr ⟨y, mem_inter.mpr ⟨by simp, hyM⟩⟩
    have hsum : 2 ≤ mWeight G l v := by
      rw [mWeight_def]
      exact (Nat.add_le_add hx1 hy1).trans
        (add_le_sum (f := fun e ↦ #(e ∩ nonLowVertices G l))
          (fun _ _ ↦ Nat.zero_le _) hg₂_inc he'_inc hg₂_ne)
    have hmw := (isKFlat_iff.mp hfv).2
    omega
  have hnv : ¬ IsNeedyVertex G l v := by
    intro hn'
    rcases (isNeedyVertex_iff.mp hn').2 with hd2 | ⟨_, hf1⟩
    · omega
    · exact hnf_v hf1
  rcases isRichWithRecipient_g2_of_not_needy hsat hl hn hxM hvL hv₁L hvv₁ hg₂ hvR9 hnotH huns
      (by omega) hrich_xv₁ hnv with ⟨hrw_g₂, hrc1⟩
  have hdv₁3 : 3 ≤ G.degree v₁ :=
    (isRichPair_iff.mp hrich_xv₁).2.2.trans (codegree_pair_le_degree_right G x v₁)
  have hfl2 := oneFlatTwoCount_le_degree_sub_two hg₂_ne hg₂_inc he'_inc
    (no_oneFlat_two_of_two_other (Or.inl hxM) hdv₁3)
    (no_oneFlat_two_of_two_other (Or.inl hyM) hdz3)
  by_cases hdv4 : 4 ≤ G.degree v
  · exact hnotH (isHelpful_iff_nat.mpr ⟨hvL, hdv3, by omega⟩)
  · have hdv_eq3 : G.degree v = 3 := by omega
    have hmll : IsMLLEdge G l {y, v, z} :=
      isMLLEdge_iff.mpr ⟨he', y, hyM, v, hvL, z, hzL, hvz, rfl⟩
    have hnn' : ¬ IsNeedyEdge G l {y, v, z} := by
      intro hneedy
      rcases isNeedyEdge_iff.mp hneedy with ⟨r, hrw⟩
      rcases isNeedyWithRecipient_iff.mp hrw with ⟨_, h0, hh0, a, haL, hrL, _, heEq, hnr, _⟩
      rcases mll_triple_match hyM hh0 hvL haL hzL hrL hvz heEq with ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
      · exact hnz hnr
      · exact hnv hnr
    have hnrich_yv : ¬ IsRichPair G l y v := fun hr ↦
      hnotH (isHelpful_of_isRichPair hsat hl hn hvR9 hr)
    rcases (isMLLEdge_tripartition hmll).1 with hneedy | hrichE | hreas
    · exact hnn' hneedy
    · rcases isRichEdge_iff.mp hrichE with ⟨r, hrw⟩
      have hrw_v : IsRichWithRecipient G l {y, v, z} v := by
        have hrw' := hrw
        rcases isRichWithRecipient_iff.mp hrw with
          ⟨_, _, _, h0, hh0, a, haL, hrL, _, heEq, _, _, _, hdonor⟩
        rcases mll_triple_match hyM hh0 hvL haL hzL hrL hvz heEq with ⟨hh, ⟨ha, _⟩ | ⟨hr, _⟩⟩
        · rcases hdonor with hrp | ⟨_, hsupp⟩ | hge8
          · rw [← hh, ← ha] at hrp; exact absurd hrp hnrich_yv
          · rw [← ha] at hsupp; exact absurd hsupp (isUnsupported_iff.mp huns).2
          · rw [← ha] at hge8; omega
        · rw [← hr] at hrw'; exact hrw'
      have hrc2 : 2 ≤ richCount G l v := by
        rw [richCount_def]
        exact one_lt_card.mpr ⟨{x, v, v₁}, mem_filter.mpr ⟨hg₂_inc, hrw_g₂⟩,
          {y, v, z}, mem_filter.mpr ⟨he'_inc, hrw_v⟩, hg₂_ne⟩
      exact hnotH (isHelpful_iff_nat.mpr ⟨hvL, hdv3, by omega⟩)
    · have hreas1 : 1 ≤ reasCount G l v := by
        rw [reasCount_def]
        exact card_pos.mpr ⟨{y, v, z}, mem_filter.mpr ⟨he'_inc, hreas⟩⟩
      exact hnotH (isHelpful_iff_nat.mpr ⟨hvL, hdv3, by omega⟩)

end Helpers

/-! ### 2. Lemma 6.13: Linear and `O(|V| / l)` Bounds on `garbageR10` -/

section GarbageR10Bound

variable {V : Type*}

private noncomputable def r10PairFiber [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (x y : V) : Finset V := by
  classical
  exact (garbageR10 G l).filter fun t ↦
    ∃ u ∈ lowVertices G l \ bfR9' G l, ∃ v ∈ lowVertices G l \ bfR9' G l,
      u ≠ v ∧ u ≠ t ∧ v ≠ t ∧ ({u, v, t} : Finset V) ∈ G.edges ∧
      (G.degree u = 4 ∨ G.degree u = 5) ∧ IsKFlat G l 1 u ∧ IsUnsupported G l u ∧
      ¬ IsHelpful G l v ∧ x ∈ openNhbd G {t} ∧ y ∈ openNhbd G {u}

private structure R10Config [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (x y t : V) where
  u : V
  v : V
  v₁ : V
  u₁ : V
  t_low : t ∈ lowVertices G l
  u_low : u ∈ lowVertices G l
  v_low : v ∈ lowVertices G l
  v₁_low : v₁ ∈ lowVertices G l
  u₁_low : u₁ ∈ lowVertices G l
  t_notR9 : t ∉ bfR9' G l
  u_notR9 : u ∉ bfR9' G l
  v_notR9 : v ∉ bfR9' G l
  t_deg : G.degree t = 2
  t_flat : IsKFlat G l 1 t
  u_deg : G.degree u = 4 ∨ G.degree u = 5
  u_flat : IsKFlat G l 1 u
  u_unsupp : IsUnsupported G l u
  v_not_helpful : ¬ IsHelpful G l v
  uv_ne : u ≠ v
  ut_ne : u ≠ t
  vt_ne : v ≠ t
  edge₁ : ({u, v, t} : Finset V) ∈ G.edges
  edge₂ : ({x, t, v₁} : Finset V) ∈ G.edges
  edge₃ : ({y, u, u₁} : Finset V) ∈ G.edges
  cod_xt : G.codegree {x, t} = 1
  cod_yu : G.codegree {y, u} = 1
  x_nhbd_t : x ∈ openNhbd G {t}
  y_nhbd_u : y ∈ openNhbd G {u}
  t_nhbd_sub : openNhbd G {t} \ {x} ⊆ lowVertices G l
  u_nhbd_sub : openNhbd G {u} \ {y} ⊆ lowVertices G l
  x_not_nhbd_u : x ∉ openNhbd G {u}
  y_not_nhbd_t : y ∉ openNhbd G {t}
  t_edges : ∀ g ∈ G.edges, t ∈ g → g = {u, v, t} ∨ g = {x, t, v₁}

private lemma nonempty_r10Config [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y t : V}
    (hxM : x ∈ nonLowVertices G l) (hyM : y ∈ nonLowVertices G l) (hxy : x ≠ y)
    (ht : t ∈ r10PairFiber G l x y) : Nonempty (R10Config G l x y t) := by
  classical
  rcases mem_filter.mp ht with
    ⟨htR10, u, hu_sd, v, hv_sd, huv, hut, hvt, he₁, hdu, hfu, hu_uns, hnotH_v, hxNt, hyNu⟩
  rcases mem_garbageR10_iff.mp htR10 with ⟨htL, htR9, hdt, hft, _⟩
  rcases mem_sdiff.mp hu_sd with ⟨huL, huR9⟩
  rcases mem_sdiff.mp hv_sd with ⟨hvL, hvR9⟩
  rcases hft.exists_unique_nonLow_of_one with
    ⟨ht0, _, _, huniq_t, hcod_t, hnhbd_t, et, het_inc, v₁, hv₁L, hetEq, _⟩
  have hxt0 : x = ht0 := huniq_t x hxM hxNt
  subst hxt0
  rcases hfu.exists_unique_nonLow_of_one with
    ⟨hu0, _, _, huniq_u, hcod_u, hnhbd_u, eu, heu_inc, u₁, hu₁L, heuEq, _⟩
  have hyu0 : y = hu0 := huniq_u y hyM hyNu
  subst hyu0
  have he₂ : ({x, t, v₁} : Finset V) ∈ G.edges := hetEq ▸ (mem_incEdges_iff.mp het_inc).1
  have he₃ : ({y, u, u₁} : Finset V) ∈ G.edges := heuEq ▸ (mem_incEdges_iff.mp heu_inc).1
  have hx_not_Nu : x ∉ openNhbd G {u} := fun hm ↦ hxy (huniq_u x hxM hm)
  have hy_not_Nt : y ∉ openNhbd G {t} := fun hm ↦ hxy.symm (huniq_t y hyM hm)
  have he₁₂_ne : ({u, v, t} : Finset V) ≠ {x, t, v₁} := fun hEq ↦ by
    have hm : x ∈ ({u, v, t} : Finset V) := hEq.symm ▸ by simp
    simp [(ne_of_mem_low_mem_nonLow huL hxM).symm,
      (ne_of_mem_low_mem_nonLow hvL hxM).symm,
      (ne_of_mem_low_mem_nonLow htL hxM).symm] at hm
  exact ⟨⟨u, v, v₁, u₁, htL, huL, hvL, hv₁L, hu₁L, htR9, huR9, hvR9, hdt, hft, hdu, hfu,
    hu_uns, hnotH_v, huv, hut, hvt, he₁, he₂, he₃, hcod_t, hcod_u, hxNt, hyNu, hnhbd_t, hnhbd_u,
    hx_not_Nu, hy_not_Nt, fun g hg htg ↦ edges_of_deg_two hdt he₁₂_ne he₁ (by simp) he₂ (by simp)
      hg htg⟩⟩

private lemma r10Config_v_props [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y t : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (C : R10Config G l x y t) :
    3 ≤ G.degree C.v ∧ G.degree C.v ≤ 5 ∧ IsUnsupported G l C.v := by
  have hvR8 : C.v ∉ bfR8' G l := fun hm ↦ C.v_notR9 (bfR8'_subset_bfR9' G l hm)
  have htR8 : t ∉ bfR8' G l := fun hm ↦ C.t_notR9 (bfR8'_subset_bfR9' G l hm)
  have hvR4 : C.v ∉ bfR4' G l := notMem_bfR4'_of_notMem_bfR9' C.v_notR9
  have hdv_ge2 : 2 ≤ G.degree C.v := by
    by_contra hlt2
    exact hvR4 (mem_bfR4'_of_degree_le_one hl hn (by omega))
  have hdv_ne2 : G.degree C.v ≠ 2 := fun hd2 ↦ by
    have hsub := subset_bfR8'_of_low_two_two_edge hsat hl hn C.vt_ne C.uv_ne.symm C.ut_ne.symm
      (edge_231 C.edge₁) hd2 C.t_deg C.u_low
    exact htR8 (hsub (by simp))
  have hdv3 : 3 ≤ G.degree C.v := by omega
  have hnot_cond : ¬ (IsSupported G l C.v ∨ 6 ≤ G.degree C.v) := fun hcond ↦
    C.v_not_helpful (isHelpful_of_isSupported_or_six_le hsat hl hn C.v_low hvR8 hdv3 hcond)
  rw [not_or] at hnot_cond
  exact ⟨hdv3, by omega, isUnsupported_iff.mpr ⟨C.v_low, hnot_cond.1⟩⟩

private lemma r10Config_v1_and_g2 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y t : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (hxM : x ∈ nonLowVertices G l) (hyM : y ∈ nonLowVertices G l) (hxy : x ≠ y)
    (C : R10Config G l x y t) :
    IsRichPair G l x C.v₁ ∧ 3 ≤ G.degree C.v₁ ∧
      C.v₁ ≠ C.v ∧ C.v₁ ≠ C.u ∧ C.v₁ ≠ C.u₁ ∧ ({x, C.v, C.v₁} : Finset V) ∈ G.edges := by
  have htv₁ : t ≠ C.v₁ := (ne_of_triple_edge C.edge₂).2.2
  have htR8 : t ∉ bfR8' G l := fun hm ↦ C.t_notR9 (bfR8'_subset_bfR9' G l hm)
  have hcod3 : 3 ≤ G.codegree {x, C.v₁} :=
    codegree_ge_three_of_ml2_oneFlat hsat hxM C.v₁_low htv₁.symm (edge_132 C.edge₂)
      C.t_deg C.t_flat htR8
  have hrich_xv₁ : IsRichPair G l x C.v₁ := isRichPair_iff.mpr ⟨hxM, C.v₁_low, hcod3⟩
  have hdv₁3 : 3 ≤ G.degree C.v₁ := hcod3.trans (codegree_pair_le_degree_right G x C.v₁)
  have hv₁_ne_v : C.v₁ ≠ C.v := fun hEq ↦
    C.v_not_helpful (isHelpful_of_isRichPair hsat hl hn C.v_notR9 (hEq ▸ hrich_xv₁))
  have hxv₁ : x ≠ C.v₁ := (ne_of_triple_edge C.edge₂).2.1
  have hv₁_ne_u : C.v₁ ≠ C.u := fun hEq ↦ C.x_not_nhbd_u
    (mem_openNhbd_singleton_iff.mpr ⟨(ne_of_mem_low_mem_nonLow C.u_low hxM).symm,
      {x, t, C.v₁}, C.edge₂, by simp, by simp [hEq]⟩)
  have hv₁_ne_u₁ : C.v₁ ≠ C.u₁ := by
    intro hEq
    refine not_six_cycle hsat (x := t) (y := C.u) (z := C.v₁) (a := C.v) (b := y) (c := x) ?_
      (edge_312 C.edge₁)
      (edge_231 (hEq ▸ C.edge₃))
      (edge_231 (edge_132 C.edge₂))
    simp [List.pairwise_cons, C.ut_ne.symm, htv₁, C.vt_ne.symm,
      ne_of_mem_low_mem_nonLow C.t_low hyM, ne_of_mem_low_mem_nonLow C.t_low hxM,
      hv₁_ne_u.symm, C.uv_ne, ne_of_mem_low_mem_nonLow C.u_low hyM,
      ne_of_mem_low_mem_nonLow C.u_low hxM, hv₁_ne_v,
      ne_of_mem_low_mem_nonLow C.v₁_low hyM, hxv₁.symm,
      ne_of_mem_low_mem_nonLow C.v_low hyM, ne_of_mem_low_mem_nonLow C.v_low hxM, hxy.symm]
  have htR2 : t ∉ garbageR2 G l := fun hm ↦
    notMem_bfR2_of_notMem_bfR9' C.t_notR9 (garbageR2_subset_bfR2 G l hm)
  have htR1' : t ∉ bfR1' G l := fun hm ↦
    notMem_bfR2_of_notMem_bfR9' C.t_notR9 (bfR1'_subset_bfR2 G l hm)
  have htx : t ≠ x := ne_of_mem_low_mem_nonLow C.t_low hxM
  have hgood_tx : IsGoodPair G t x := by
    by_contra hnot
    have hdt2 := C.t_deg
    exact htR2 (mem_garbageR2_iff.mpr
      ⟨by omega, htR1', x, hxM, isBadPair_iff.mpr ⟨htx, hnot⟩, C.t_nhbd_sub⟩)
  rcases isGoodPair_iff.mp hgood_tx with ⟨g₁, g₂, c, hlg⟩
  have hg₁_eq : g₁ = {C.u, C.v, t} :=
    (C.t_edges g₁ hlg.mem_edges_left hlg.mem_left).resolve_right
      fun hEq ↦ hlg.notMem_left (hEq ▸ by simp)
  have hc₁ : c ∈ ({C.u, C.v, t} : Finset V) :=
    hg₁_eq ▸ (mem_inter.mp (hlg.inter_eq ▸ mem_singleton_self c)).1
  have hc₂ : c ∈ g₂ := (mem_inter.mp (hlg.inter_eq ▸ mem_singleton_self c)).2
  have hc_eq_v : c = C.v := by
    simp only [mem_insert, mem_singleton] at hc₁
    rcases hc₁ with rfl | rfl | rfl
    · exfalso
      exact C.x_not_nhbd_u (mem_openNhbd_singleton_iff.mpr
        ⟨(ne_of_mem_low_mem_nonLow C.u_low hxM).symm, g₂, hlg.mem_edges_right,
          hlg.mem_right, hc₂⟩)
    · rfl
    · exact absurd hc₂ hlg.notMem_right
  have hv₁_mem := hlg.mem_union_of_not_embeds hsat.not_embeds (edge_213 C.edge₂)
  have hv₁_g₂ : C.v₁ ∈ g₂ := (mem_union.mp hv₁_mem).resolve_left fun hm ↦ by
    rw [hg₁_eq] at hm; simp [hv₁_ne_u, hv₁_ne_v, htv₁.symm] at hm
  have hg₂_eq : g₂ = {x, C.v, C.v₁} := edge_eq_of_mem_three hlg.mem_edges_right hlg.mem_right
    (hc_eq_v ▸ hc₂) hv₁_g₂ (ne_of_mem_low_mem_nonLow C.v_low hxM).symm hxv₁ hv₁_ne_v.symm
  exact ⟨hrich_xv₁, hdv₁3, hv₁_ne_v, hv₁_ne_u, hv₁_ne_u₁, hg₂_eq ▸ hlg.mem_edges_right⟩

private lemma r10Config_v_ne_u1 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y t : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (hxM : x ∈ nonLowVertices G l) (hyM : y ∈ nonLowVertices G l) (hxy : x ≠ y)
    (C : R10Config G l x y t) : C.v ≠ C.u₁ := by
  intro hEq
  rcases r10Config_v_props hsat hl hn C with ⟨hdv3, hdv5, hv_uns⟩
  rcases r10Config_v1_and_g2 hsat hl hn hxM hyM hxy C with
    ⟨hrich_xv₁, _, hv₁_ne_v, _, _, hg₂⟩
  have hdu3 : 3 ≤ G.degree C.u := by rcases C.u_deg with h4 | h5 <;> omega
  have hnu : ¬ IsNeedyVertex G l C.u := by
    intro hn'
    rcases (isNeedyVertex_iff.mp hn').2 with hd2 | ⟨hd3, _⟩ <;>
      rcases C.u_deg with h4 | h5 <;> omega
  exact helpful_contradiction_of_second_mll hsat hl hn hxM hyM hxy C.v_low C.v₁_low C.u_low
    hv₁_ne_v.symm C.uv_ne.symm hg₂ (edge_132 (hEq ▸ C.edge₃)) C.v_notR9 C.v_not_helpful
    hv_uns hdv3 hdv5 hrich_xv₁ hdu3 hnu

private lemma r10Config_isBadPair_vt [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y t : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (hxM : x ∈ nonLowVertices G l) (hyM : y ∈ nonLowVertices G l) (hxy : x ≠ y)
    (C : R10Config G l x y t) : IsBadPair G C.v t := by
  refine isBadPair_iff.mpr ⟨C.vt_ne, fun hgood_vt ↦ ?_⟩
  rcases r10Config_v_props hsat hl hn C with ⟨hdv3, hdv5, hv_uns⟩
  rcases r10Config_v1_and_g2 hsat hl hn hxM hyM hxy C with
    ⟨hrich_xv₁, hdv₁3, hv₁_ne_v, hv₁_ne_u, _, hg₂⟩
  have htv₁ : t ≠ C.v₁ := (ne_of_triple_edge C.edge₂).2.2
  rcases isGoodPair_iff.mp hgood_vt.symm with ⟨f₁, f₂, c, hlf⟩
  have hf₁_eq : f₁ = {x, t, C.v₁} :=
    (C.t_edges f₁ hlf.mem_edges_left hlf.mem_left).resolve_left
      fun hEq ↦ hlf.notMem_left (hEq ▸ by simp)
  have hu_mem_f := hlf.mem_union_of_not_embeds hsat.not_embeds (edge_231 (edge_132 C.edge₁))
  have hu_f₂ : C.u ∈ f₂ := (mem_union.mp hu_mem_f).resolve_left fun hm ↦ by
    rw [hf₁_eq] at hm
    simp [ne_of_mem_low_mem_nonLow C.u_low hxM, C.ut_ne, hv₁_ne_u.symm] at hm
  have hc₁ : c ∈ ({x, t, C.v₁} : Finset V) :=
    hf₁_eq ▸ (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self c)).1
  have hc₂ : c ∈ f₂ := (mem_inter.mp (hlf.inter_eq ▸ mem_singleton_self c)).2
  have hc_eq_v₁ : c = C.v₁ := by
    simp only [mem_insert, mem_singleton] at hc₁
    rcases hc₁ with rfl | rfl | rfl
    · exfalso
      exact C.x_not_nhbd_u (mem_openNhbd_singleton_iff.mpr
        ⟨(ne_of_mem_low_mem_nonLow C.u_low hxM).symm, f₂, hlf.mem_edges_right, hc₂, hu_f₂⟩)
    · exact absurd hc₂ hlf.notMem_right
    · rfl
  have hf₂_eq : f₂ = {C.u, C.v, C.v₁} := edge_eq_of_mem_three hlf.mem_edges_right
    hu_f₂ hlf.mem_right (hc_eq_v₁ ▸ hc₂) C.uv_ne hv₁_ne_u.symm hv₁_ne_v.symm
  have hf₂G : ({C.u, C.v, C.v₁} : Finset V) ∈ G.edges := hf₂_eq ▸ hlf.mem_edges_right
  have he₅_not : ({C.u, C.v₁, t} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases C.t_edges _ hm (by simp) with hEq | hEq
    · have : C.v₁ ∈ ({C.u, C.v, t} : Finset V) := hEq ▸ by simp
      simp [hv₁_ne_u, hv₁_ne_v, htv₁.symm] at this
    · have : C.u ∈ ({x, t, C.v₁} : Finset V) := hEq ▸ by simp
      simp [ne_of_mem_low_mem_nonLow C.u_low hxM, C.ut_ne, hv₁_ne_u.symm] at this
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hv₁_ne_u.symm C.ut_ne htv₁.symm he₅_not
      (fun g hg htg ↦ by
        rcases C.t_edges g hg htg with rfl | rfl
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) C.ut_ne
        · exact two_inter_of_two_mem (by simp) (by simp) (by simp) (by simp) htv₁.symm) with
    ⟨f₃, f₄, q, hlf₃₄, ht₃, ht₄⟩
  have hv_mem₃₄ := hlf₃₄.mem_union_of_not_embeds hsat.not_embeds (edge_132 hf₂G)
  have hex_fourth : ∃ h₄ ∈ G.incEdges C.v,
      h₄ ≠ {C.u, C.v, t} ∧ h₄ ≠ {C.u, C.v, C.v₁} ∧ h₄ ≠ {x, C.v, C.v₁} := by
    by_cases hv₃ : C.v ∈ f₃
    · refine ⟨f₃, mem_incEdges_iff.mpr ⟨hlf₃₄.mem_edges_left, hv₃⟩,
        fun hEq ↦ ht₃ (hEq ▸ by simp),
        fun hEq ↦ hlf₃₄.notMem_left (hEq ▸ by simp),
        fun hEq ↦ hlf₃₄.notMem_left (hEq ▸ by simp)⟩
    · have hv₄ : C.v ∈ f₄ := (mem_union.mp hv_mem₃₄).resolve_left hv₃
      by_cases hf₄_eq : f₄ = {x, C.v, C.v₁}
      · exfalso
        have hq₃ : q ∈ f₃ := (mem_inter.mp (hlf₃₄.inter_eq ▸ mem_singleton_self q)).1
        have hq₄ : q ∈ ({x, C.v, C.v₁} : Finset V) :=
          hf₄_eq ▸ (mem_inter.mp (hlf₃₄.inter_eq ▸ mem_singleton_self q)).2
        simp only [mem_insert, mem_singleton] at hq₄
        rcases hq₄ with rfl | rfl | rfl
        · exact C.x_not_nhbd_u (mem_openNhbd_singleton_iff.mpr
            ⟨(ne_of_mem_low_mem_nonLow C.u_low hxM).symm, f₃, hlf₃₄.mem_edges_left,
              hq₃, hlf₃₄.mem_left⟩)
        · exact hv₃ hq₃
        · exact hlf₃₄.notMem_left hq₃
      · exact ⟨f₄, mem_incEdges_iff.mpr ⟨hlf₃₄.mem_edges_right, hv₄⟩,
          fun hEq ↦ ht₄ (hEq ▸ by simp),
          fun hEq ↦ hlf₃₄.notMem_right (hEq ▸ by simp), hf₄_eq⟩
  rcases hex_fourth with ⟨h₄, hh₄_inc, hh₄_ne1, hh₄_ne2, hh₄_ne3⟩
  have he₁_ne_f₂ : ({C.u, C.v, t} : Finset V) ≠ {C.u, C.v, C.v₁} := fun hEq ↦ by
    have : t ∈ ({C.u, C.v, C.v₁} : Finset V) := hEq ▸ by simp
    simp [C.ut_ne.symm, C.vt_ne.symm, htv₁] at this
  have he₁_ne_g₂ : ({C.u, C.v, t} : Finset V) ≠ {x, C.v, C.v₁} := fun hEq ↦ by
    have : x ∈ ({C.u, C.v, t} : Finset V) := hEq.symm ▸ by simp
    simp [(ne_of_mem_low_mem_nonLow C.u_low hxM).symm,
      (ne_of_mem_low_mem_nonLow C.v_low hxM).symm,
      (ne_of_mem_low_mem_nonLow C.t_low hxM).symm] at this
  have hf₂_ne_g₂ : ({C.u, C.v, C.v₁} : Finset V) ≠ {x, C.v, C.v₁} := fun hEq ↦ by
    have : x ∈ ({C.u, C.v, C.v₁} : Finset V) := hEq.symm ▸ by simp
    simp [(ne_of_mem_low_mem_nonLow C.u_low hxM).symm,
      (ne_of_mem_low_mem_nonLow C.v_low hxM).symm,
      (ne_of_mem_low_mem_nonLow C.v₁_low hxM).symm] at this
  have hsub4 : ({{C.u, C.v, t}, {C.u, C.v, C.v₁}, {x, C.v, C.v₁}, h₄} : Finset (Finset V)) ⊆
      G.incEdges C.v := by
    intro g hg; simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    exacts [mem_incEdges_iff.mpr ⟨C.edge₁, by simp⟩,
      mem_incEdges_iff.mpr ⟨hf₂G, by simp⟩,
      mem_incEdges_iff.mpr ⟨hg₂, by simp⟩, hh₄_inc]
  have hdv4 : 4 ≤ G.degree C.v := by
    have hle := card_le_card hsub4
    rw [card_insert_of_notMem (by simp [he₁_ne_f₂, he₁_ne_g₂, hh₄_ne1.symm]),
      card_insert_of_notMem (by simp [hf₂_ne_g₂, hh₄_ne2.symm]),
      card_pair hh₄_ne3.symm, ← degree_def] at hle
    exact hle
  have hnv : ¬ IsNeedyVertex G l C.v := by
    intro hn'
    rcases (isNeedyVertex_iff.mp hn').2 with hd2 | ⟨hd3, _⟩ <;> omega
  rcases isRichWithRecipient_g2_of_not_needy hsat hl hn hxM C.v_low C.v₁_low hv₁_ne_v.symm
      hg₂ C.v_notR9 C.v_not_helpful hv_uns (by omega) hrich_xv₁ hnv with ⟨_, hrc1⟩
  have hdu3 : 3 ≤ G.degree C.u := by rcases C.u_deg with h4 | h5 <;> omega
  have hfl2 := oneFlatTwoCount_le_degree_sub_two hf₂_ne_g₂
    (mem_incEdges_iff.mpr ⟨hf₂G, by simp⟩) (mem_incEdges_iff.mpr ⟨hg₂, by simp⟩)
    (no_oneFlat_two_of_two_other (Or.inr hdu3) hdv₁3)
    (no_oneFlat_two_of_two_other (Or.inl hxM) hdv₁3)
  exact C.v_not_helpful (isHelpful_iff_nat.mpr ⟨C.v_low, hdv3, by omega⟩)

private lemma r10Config_y_not_nhbd_v [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y t : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (hxM : x ∈ nonLowVertices G l) (hyM : y ∈ nonLowVertices G l) (hxy : x ≠ y)
    (C : R10Config G l x y t) : y ∉ openNhbd G {C.v} := by
  intro hyNv
  rcases r10Config_v_props hsat hl hn C with ⟨hdv3, hdv5, hv_uns⟩
  rcases r10Config_v1_and_g2 hsat hl hn hxM hyM hxy C with
    ⟨hrich_xv₁, _, hv₁_ne_v, _, _, hg₂⟩
  have hv_ne_u₁ := r10Config_v_ne_u1 hsat hl hn hxM hyM hxy C
  have htu₁ : t ≠ C.u₁ := fun hEq ↦ C.y_not_nhbd_t
    (mem_openNhbd_singleton_iff.mpr ⟨(ne_of_mem_low_mem_nonLow C.t_low hyM).symm,
      {y, C.u, C.u₁}, C.edge₃, by simp, by simp [hEq]⟩)
  have huu₁ : C.u ≠ C.u₁ := (ne_of_triple_edge C.edge₃).2.2
  have hyv : y ≠ C.v := (ne_of_mem_low_mem_nonLow C.v_low hyM).symm
  rcases mem_openNhbd_singleton_iff.mp hyNv with ⟨_, e₆, he₆G, hye₆, hve₆⟩
  rcases exists_third_of_mem_edges he₆G hye₆ hve₆ hyv with ⟨w₂, hw₂y, hw₂v, rfl⟩
  have hw₂_eq_u₁ : w₂ = C.u₁ := by
    by_contra hw₂_ne_u₁
    have hw₂_ne_t : w₂ ≠ t := fun hEq ↦ C.y_not_nhbd_t
      (mem_openNhbd_singleton_iff.mpr ⟨(ne_of_mem_low_mem_nonLow C.t_low hyM).symm,
        {y, C.v, w₂}, he₆G, by simp, by simp [hEq]⟩)
    have hw₂_ne_u : w₂ ≠ C.u := fun hEq ↦ by
      have he_eq : ({y, C.v, w₂} : Finset V) = {y, C.u, C.u₁} := by
        by_contra hne
        have h2 := two_le_codegree_of_two_edges (u := y) (v := C.u) he₆G C.edge₃ hne
          (by simp) (by simp [hEq]) (by simp) (by simp)
        have h1 := C.cod_yu
        omega
      have hm : C.v ∈ ({y, C.u, C.u₁} : Finset V) := he_eq ▸ by simp
      simp [hyv.symm, C.uv_ne.symm, hv_ne_u₁] at hm
    refine not_six_cycle hsat (x := C.u) (y := C.v) (z := y) (a := t) (b := w₂) (c := C.u₁) ?_
      C.edge₁ (edge_213 he₆G) C.edge₃
    simp [List.pairwise_cons, C.uv_ne, ne_of_mem_low_mem_nonLow C.u_low hyM, C.ut_ne,
      hw₂_ne_u.symm, huu₁, hyv.symm, C.vt_ne, hw₂v.symm, hv_ne_u₁,
      (ne_of_mem_low_mem_nonLow C.t_low hyM).symm, hw₂y.symm,
      (ne_of_mem_low_mem_nonLow C.u₁_low hyM).symm, hw₂_ne_t.symm, htu₁, hw₂_ne_u₁]
  subst hw₂_eq_u₁
  have he₃₆_ne : ({y, C.u, C.u₁} : Finset V) ≠ {y, C.v, C.u₁} := fun hEq ↦ by
    have hm : C.v ∈ ({y, C.u, C.u₁} : Finset V) := hEq.symm ▸ by simp
    simp [hyv.symm, C.uv_ne.symm, hv_ne_u₁] at hm
  have hcod_yu₁ : 2 ≤ G.codegree {y, C.u₁} :=
    two_le_codegree_of_two_edges C.edge₃ he₆G he₃₆_ne (by simp) (by simp) (by simp) (by simp)
  have hdu₁_ge2 : 2 ≤ G.degree C.u₁ := hcod_yu₁.trans (codegree_pair_le_degree_right G y C.u₁)
  have hdu₁_ne2 : G.degree C.u₁ ≠ 2 := fun hd2 ↦ by
    have huR4' : C.u ∉ bfR4' G l := notMem_bfR4'_of_notMem_bfR9' C.u_notR9
    have hu₁R4 : C.u₁ ∉ bfR4 G l :=
      notMem_of_adj_notMem_expandGarbage C.u_low (bfR4'_def G l ▸ huR4') (by omega)
        (mem_openNhbd_singleton_iff.mpr ⟨huu₁.symm, {y, C.u, C.u₁}, C.edge₃, by simp, by simp⟩)
    have hu₁R3' : C.u₁ ∉ bfR3' G l := fun hm ↦ hu₁R4 (bfR3'_subset_bfR4 G l hm)
    have hle := codegree_pair_le_degree_right G y C.u₁
    exact hu₁R4 (garbageR4_subset_bfR4 G l
      (mem_garbageR4_iff.mpr ⟨by omega, hu₁R3', y, hyM, by omega⟩))
  have hdu₁3 : 3 ≤ G.degree C.u₁ := by omega
  have hnf_u₁ : ¬ IsKFlat G l 1 C.u₁ := by
    intro hfu₁
    have hle : G.codegree {y, C.u₁} ≤ mWeight G l C.u₁ := by
      rw [mWeight_eq_sum_codegree]
      exact single_le_sum (f := fun h ↦ G.codegree {h, C.u₁}) (fun _ _ ↦ Nat.zero_le _) hyM
    have hmw := (isKFlat_iff.mp hfu₁).2
    omega
  have hnu₁ : ¬ IsNeedyVertex G l C.u₁ := by
    intro hn'
    rcases (isNeedyVertex_iff.mp hn').2 with hd2 | ⟨_, hf1⟩
    · omega
    · exact hnf_u₁ hf1
  exact helpful_contradiction_of_second_mll hsat hl hn hxM hyM hxy C.v_low C.v₁_low C.u₁_low
    hv₁_ne_v.symm hv_ne_u₁ hg₂ he₆G C.v_notR9 C.v_not_helpful hv_uns hdv3 hdv5 hrich_xv₁
    hdu₁3 hnu₁

private lemma card_r10PairFiber_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x y : V}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (hxM : x ∈ nonLowVertices G l) (hyM : y ∈ nonLowVertices G l) (hxy : x ≠ y) :
    #(r10PairFiber G l x y) ≤ 120 * l := by
  classical
  let F := r10PairFiber G l x y
  change #F ≤ 120 * l
  by_cases hF : F.Nonempty
  · rcases hF with ⟨t₀_val, ht₀⟩
    let cfg : ∀ t' : F, R10Config G l x y t'.1 := fun t' ↦
      Classical.choice (nonempty_r10Config hxM hyM hxy t'.2)
    let C₀ := cfg ⟨t₀_val, ht₀⟩
    let u₀ := C₀.u
    let A := openNhbd G {u₀} \ {y}
    let B := insert u₀ A
    let K := closedNhbd G B
    have hB_low : B ⊆ lowVertices G l := fun b hb ↦ by
      rcases mem_insert.mp hb with rfl | hbA
      · exact C₀.u_low
      · exact C₀.u_nhbd_sub hbA
    have hdu₀_le5 : G.degree u₀ ≤ 5 := by
      dsimp only [u₀]; rcases C₀.u_deg with h4 | h5 <;> omega
    have hA_card : #A ≤ 9 := by
      have hsub_y : ({y} : Finset V) ⊆ openNhbd G {u₀} := singleton_subset_iff.mpr C₀.y_nhbd_u
      have hsd := card_sdiff_of_subset hsub_y
      have hnh := card_openNhbd_singleton_le G u₀
      dsimp only [A]; rw [card_singleton] at hsd; omega
    have hB_card : #B ≤ 10 := (card_insert_le u₀ A).trans (by omega)
    have hK_card : #K ≤ 20 * l := by
      have h1 : #(closedNhbd G B) ≤ #B + ∑ b ∈ B, 2 * G.degree b := card_closedNhbd_le G B
      have h2 : ∑ b ∈ B, 2 * G.degree b ≤ ∑ _b ∈ B, 2 * (l - 1) := sum_le_sum fun b hb ↦ by
        have hbL := mem_lowVertices_iff.mp (hB_low hb); omega
      rw [sum_const, smul_eq_mul] at h2
      have h3 : #B + #B * (2 * (l - 1)) = #B * (2 * l - 1) := by
        have : 1 + 2 * (l - 1) = 2 * l - 1 := by omega
        calc #B + #B * (2 * (l - 1)) = #B * (1 + 2 * (l - 1)) := by ring
          _ = #B * (2 * l - 1) := by rw [this]
      calc #K ≤ #B * (2 * l - 1) := by dsimp only [K]; omega
        _ ≤ 10 * (2 * l) := Nat.mul_le_mul hB_card (by omega)
        _ = 20 * l := by ring
    have hhit : ∀ t' : F, t'.1 ∈ K ∨ (cfg t').v ∈ K := by
      intro t'
      by_contra hnone
      rw [not_or] at hnone
      rcases hnone with ⟨ht'NotK, hv'NotK⟩
      have hu₀_in_K : u₀ ∈ K := subset_closedNhbd G B (mem_insert_self u₀ A)
      have hv'u₀ : (cfg t').v ≠ u₀ := fun hEq ↦ hv'NotK (hEq ▸ hu₀_in_K)
      have ht'u₀ : t'.1 ≠ u₀ := fun hEq ↦ ht'NotK (hEq ▸ hu₀_in_K)
      have hnot_edge : ({(cfg t').v, t'.1, u₀} : Finset V) ∉ G.edges := fun hm ↦
        ht'NotK (mem_closedNhbd_iff.mpr
          (Or.inr ⟨{(cfg t').v, t'.1, u₀}, hm, by simp, u₀,
            mem_inter.mpr ⟨by simp, mem_insert_self u₀ A⟩⟩))
      have hbad_vt' := r10Config_isBadPair_vt hsat hl hn hxM hyM hxy (cfg t')
      have hy_not_Nv' := r10Config_y_not_nhbd_v hsat hl hn hxM hyM hxy (cfg t')
      have hno_link_u₀ : ∀ z : V, (z = (cfg t').v ∨ z = t'.1) → z ∉ K → y ∉ openNhbd G {z} →
          ∀ p₁ p₂ q, IsLink G z u₀ p₁ p₂ q → False := by
        intro z _ hzNotK hyNotNz p₁ p₂ q hlz
        have hq₁ : q ∈ p₁ := (mem_inter.mp (hlz.inter_eq ▸ mem_singleton_self q)).1
        have hq₂ : q ∈ p₂ := (mem_inter.mp (hlz.inter_eq ▸ mem_singleton_self q)).2
        have hqu₀ : q ≠ u₀ := fun hEq ↦ hlz.notMem_left (hEq ▸ hq₁)
        have hqz : q ≠ z := fun hEq ↦ hlz.notMem_right (hEq ▸ hq₂)
        have hqNu₀ : q ∈ openNhbd G {u₀} :=
          mem_openNhbd_singleton_iff.mpr ⟨hqu₀, p₂, hlz.mem_edges_right, hq₂, hlz.mem_right⟩
        have hqy : q ≠ y := fun hEq ↦ hyNotNz (mem_openNhbd_singleton_iff.mpr
          ⟨hEq ▸ hqz, p₁, hlz.mem_edges_left, hEq ▸ hq₁, hlz.mem_left⟩)
        have hqB : q ∈ B := mem_insert_of_mem (mem_sdiff.mpr ⟨hqNu₀, by simp [hqy]⟩)
        exact hzNotK (mem_closedNhbd_iff.mpr
          (Or.inr ⟨p₁, hlz.mem_edges_left, hlz.mem_left, q, mem_inter.mpr ⟨hq₁, hqB⟩⟩))
      rcases exists_isLink_of_notMem hsat (cfg t').vt_ne hv'u₀ ht'u₀ hnot_edge with
        ⟨p₁, p₂, q, hlp, _, _⟩ | ⟨p₁, p₂, q, hlp, _, _⟩ | ⟨p₁, p₂, q, hlp, _, _⟩
      · exact (isBadPair_iff.mp hbad_vt').2 (isGoodPair_iff.mpr ⟨p₁, p₂, q, hlp⟩)
      · exact hno_link_u₀ (cfg t').v (Or.inl rfl) hv'NotK hy_not_Nv' p₁ p₂ q hlp
      · exact hno_link_u₀ t'.1 (Or.inr rfl) ht'NotK (cfg t').y_not_nhbd_t p₁ p₂ q hlp
    let fib (q : V) : Finset F := F.attach.filter fun t' ↦ t'.1 = q ∨ (cfg t').v = q
    have hsub_fib : F.attach ⊆ K.biUnion fib := fun t' _ ↦ by
      rcases hhit t' with h1 | h2
      · exact mem_biUnion.mpr ⟨t'.1, h1, mem_filter.mpr ⟨mem_attach _ _, Or.inl rfl⟩⟩
      · exact mem_biUnion.mpr ⟨(cfg t').v, h2, mem_filter.mpr ⟨mem_attach _ _, Or.inr rfl⟩⟩
    have hfib_le : ∀ q ∈ K, #(fib q) ≤ 6 := by
      intro q _
      let fibT : Finset F := F.attach.filter fun t' ↦ t'.1 = q
      let fibV : Finset F := F.attach.filter fun t' ↦ (cfg t').v = q
      have hsub_tv : fib q ⊆ fibT ∪ fibV := fun t' ht' ↦ by
        rcases (mem_filter.mp ht').2 with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_attach _ _, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_attach _ _, h2⟩)
      have hfibT_le : #fibT ≤ 1 := card_le_one.mpr fun a ha b hb ↦
        Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hfibV_le : #fibV ≤ 5 := by
        by_cases hneV : fibV.Nonempty
        · rcases hneV with ⟨t_q, ht_q⟩
          have hv_eq_q : (cfg t_q).v = q := (mem_filter.mp ht_q).2
          have hdq5 : G.degree q ≤ 5 :=
            hv_eq_q ▸ (r10Config_v_props hsat hl hn (cfg t_q)).2.1
          have hinj_le : #fibV ≤ #(G.incEdges q) :=
            card_le_card_of_injOn (fun t' : F ↦ ({(cfg t').u, (cfg t').v, t'.1} : Finset V))
              (fun t' ht' ↦ mem_incEdges_iff.mpr
                ⟨(cfg t').edge₁, (mem_filter.mp ht').2 ▸ by simp⟩)
              (fun t₁ _ t₂ _ heEq ↦ by
                dsimp only at heEq
                have ht₁_in : t₁.1 ∈ ({(cfg t₂).u, (cfg t₂).v, t₂.1} : Finset V) :=
                  heEq ▸ by simp
                have hdt₁ : G.degree t₁.1 = 2 := (cfg t₁).t_deg
                have hdu₂ : 4 ≤ G.degree (cfg t₂).u := by
                  rcases (cfg t₂).u_deg with h4 | h5 <;> omega
                have hdv₂ : 3 ≤ G.degree (cfg t₂).v :=
                  (r10Config_v_props hsat hl hn (cfg t₂)).1
                simp only [mem_insert, mem_singleton] at ht₁_in
                rcases ht₁_in with h1 | h2 | h3
                · rw [h1] at hdt₁; omega
                · rw [h2] at hdt₁; omega
                · exact Subtype.ext h3)
          rw [← degree_def] at hinj_le; omega
        · rw [not_nonempty_iff_eq_empty.mp hneV, card_empty]; omega
      exact (card_le_card hsub_tv).trans ((card_union_le _ _).trans (by omega))
    have hFatt : #F.attach = #F := card_attach
    calc #F = #F.attach := hFatt.symm
      _ ≤ #(K.biUnion fib) := card_le_card hsub_fib
      _ ≤ ∑ q ∈ K, #(fib q) := card_biUnion_le
      _ ≤ ∑ _q ∈ K, 6 := sum_le_sum hfib_le
      _ = 6 * #K := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 6 * (20 * l) := Nat.mul_le_mul_left 6 hK_card
      _ = 120 * l := by ring
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    exact Nat.zero_le _

/-- Explicit linear upper bound on `garbageR10`: in any `C_3^{(3)}`-saturated `3`-uniform
hypergraph `G` with a good hub set `hubSet G l`, `9 ≤ l`, and `l ^ 3 ≤ |V|`,
`#(garbageR10 G l) ≤ 300 * l`. -/
theorem card_garbageR10_le_linear [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    #(garbageR10 G l) ≤ 300 * l := by
  classical
  rcases exists_pair_eq_hubSet hhub with ⟨x, hxH, y, hyH, hhub_eq⟩
  have hHM := highVertices_subset_nonLowVertices G (by omega) hn
  have hxM : x ∈ nonLowVertices G l := hHM hxH
  have hyM : y ∈ nonLowVertices G l := hHM hyH
  have hmem_hub_pair : ∀ t ∈ garbageR10 G l, x ≠ y ∧
      (t ∈ r10PairFiber G l x y ∨ t ∈ r10PairFiber G l y x) := by
    intro t ht
    rcases mem_garbageR10_iff.mp ht with
      ⟨_, htR9, hdt, hft, u, huL, huR9, v, hvL, hvR9, huv, hut, hvt, he₁, hdu, hfu, hu_uns,
        hnotH_v, h₁, hh₁H, h₂, hh₂H, hh₁₂, hh₁Nt, hh₂Nu⟩
    have hh₁M : h₁ ∈ nonLowVertices G l := hHM hh₁H
    have hh₂M : h₂ ∈ nonLowVertices G l := hHM hh₂H
    rcases hft.exists_unique_nonLow_of_one with ⟨ht0, _, _, huniq_t, _, hnhbd_t, _⟩
    have hh₁_eq : h₁ = ht0 := huniq_t h₁ hh₁M hh₁Nt
    subst hh₁_eq
    rcases hfu.exists_unique_nonLow_of_one with ⟨hu0, _, _, huniq_u, _, hnhbd_u, _⟩
    have hh₂_eq : h₂ = hu0 := huniq_u h₂ hh₂M hh₂Nu
    subst hh₂_eq
    have hh₁Hub : h₁ ∈ hubSet G l := mem_hubSet_of_notMem_garbageR1 hhub hl hn
      (by omega) (notMem_garbageR1_of_notMem_bfR9' hl htR9) hnhbd_t
    have hh₂Hub : h₂ ∈ hubSet G l := mem_hubSet_of_notMem_garbageR1 hhub hl hn
      (by rcases hdu with h4 | h5 <;> omega) (notMem_garbageR1_of_notMem_bfR9' hl huR9) hnhbd_u
    rw [hhub_eq] at hh₁Hub hh₂Hub
    simp only [mem_insert, mem_singleton] at hh₁Hub hh₂Hub
    rcases hh₁Hub with rfl | rfl <;> rcases hh₂Hub with rfl | rfl
    · exact absurd rfl hh₁₂
    · exact ⟨hh₁₂, Or.inl (mem_filter.mpr ⟨ht, u, mem_sdiff.mpr ⟨huL, huR9⟩,
        v, mem_sdiff.mpr ⟨hvL, hvR9⟩, huv, hut, hvt, he₁, hdu, hfu, hu_uns, hnotH_v,
        hh₁Nt, hh₂Nu⟩)⟩
    · exact ⟨hh₁₂.symm, Or.inr (mem_filter.mpr ⟨ht, u, mem_sdiff.mpr ⟨huL, huR9⟩,
        v, mem_sdiff.mpr ⟨hvL, hvR9⟩, huv, hut, hvt, he₁, hdu, hfu, hu_uns, hnotH_v,
        hh₁Nt, hh₂Nu⟩)⟩
    · exact absurd rfl hh₁₂
  by_cases hxy : x = y
  · have hempty : garbageR10 G l = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦
      (hmem_hub_pair t ht).1 hxy
    rw [hempty, card_empty]; exact Nat.zero_le _
  · have hsub : garbageR10 G l ⊆ r10PairFiber G l x y ∪ r10PairFiber G l y x := fun t ht ↦ by
      rcases (hmem_hub_pair t ht).2 with h1 | h2
      · exact mem_union_left _ h1
      · exact mem_union_right _ h2
    have h1 := card_r10PairFiber_le hsat hl hn hxM hyM hxy
    have h2 := card_r10PairFiber_le hsat hl hn hyM hxM (Ne.symm hxy)
    have htot := (card_le_card hsub).trans (card_union_le _ _)
    omega

/-- Natural-number product upper bound on `garbageR10`: when `9 ≤ l` and `35 * l ^ 3 ≤ |V|`,
`#(garbageR10 G l) * l ≤ |V|`. -/
theorem card_garbageR10_mul_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : 35 * l ^ 3 ≤ Fintype.card V) :
    #(garbageR10 G l) * l ≤ Fintype.card V := by
  have hlin := card_garbageR10_le_linear hsat hhub hl (by nlinarith)
  calc #(garbageR10 G l) * l
      ≤ (300 * l) * l := Nat.mul_le_mul_right l hlin
    _ ≤ (35 * 9 * l) * l := by nlinarith
    _ ≤ (35 * l * l) * l :=
        Nat.mul_le_mul_right l (Nat.mul_le_mul_right l (Nat.mul_le_mul_left 35 hl))
    _ = 35 * l ^ 3 := by ring
    _ ≤ Fintype.card V := hn

/-- Real-valued upper bound on `garbageR10`: when `9 ≤ l` and `35 * l ^ 3 ≤ |V|`,
`(#(garbageR10 G l) : ℝ) ≤ |V| / l`. -/
theorem card_garbageR10_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : 35 * l ^ 3 ≤ Fintype.card V) :
    (#(garbageR10 G l) : ℝ) ≤ (Fintype.card V : ℝ) / (l : ℝ) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  rw [le_div_iff₀ hlR]
  exact_mod_cast card_garbageR10_mul_le hsat hhub hl hn

end GarbageR10Bound

/-! ### 3. `bfRFinal`, Quantitative `O(|V| / l)` Bounds, and Lemma 6.14 (`o(n)`) -/

section FinalGarbageSize

variable {V : Type*}

/-- One additional degree-`≤ 8` low-neighbor expansion `expandGarbage G l (bfR G l)` of `bfR G l`,
ensuring that degree-`≤ 8` neighbors of low vertices outside `bfRFinal G l` lie outside
`bfR G l`. -/
noncomputable def bfRFinal [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR G l)

/-- Definitional unfolding of `bfRFinal G l`. -/
lemma bfRFinal_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfRFinal G l = expandGarbage G l (bfR G l) := by rfl

/-- Membership characterization for `bfRFinal G l`. -/
@[simp, grind =] lemma mem_bfRFinal_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfRFinal G l ↔
      v ∈ bfR G l ∨ (v ∈ lowVertices G l ∧ v ∈ openNhbd G (degAtMost G 8 ∩ bfR G l)) := by
  rw [bfRFinal_def, mem_expandGarbage_iff]

/-- Inclusion `bfR G l ⊆ bfRFinal G l`. -/
lemma bfR_subset_bfRFinal [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR G l ⊆ bfRFinal G l := by
  rw [bfRFinal_def]; exact subset_expandGarbage G l _

private lemma card_expand_union_le_real [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {A B : Finset V} {cA cB x : ℝ}
    (hA : (#A : ℝ) ≤ cA * x) (hB : (#B : ℝ) ≤ cB * x) :
    (#(expandGarbage G l (A ∪ B)) : ℝ) ≤ (17 * (cA + cB)) * x := by
  have hexp : #(expandGarbage G l (A ∪ B)) ≤ 17 * (#A + #B) :=
    (card_expandGarbage_le G l (A ∪ B)).trans (Nat.mul_le_mul_left 17 (card_union_le A B))
  have hexpR : (#(expandGarbage G l (A ∪ B)) : ℝ) ≤ 17 * ((#A : ℝ) + (#B : ℝ)) := by
    exact_mod_cast hexp
  linarith

private lemma card_step_le_real [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {R' A B : Finset V} {cA cB x : ℝ}
    (hdef : R' = expandGarbage G l (A ∪ B))
    (hA : (#A : ℝ) ≤ cA * x) (hB : (#B : ℝ) ≤ cB * x) :
    (#R' : ℝ) ≤ (17 * (cA + cB)) * x := by
  rw [hdef]; exact card_expand_union_le_real hA hB

private lemma nat_le_div_real {k c n l : ℕ} (hl : 0 < l) (hmul : k * l ≤ c * n) :
    (k : ℝ) ≤ (c : ℝ) * ((n : ℝ) / (l : ℝ)) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  rw [← mul_div_assoc, le_div_iff₀ hlR]
  exact_mod_cast hmul

/-- Quantitative `O(|V| / l)` bound on `bfR G l`: whenever `G` is `C_3^{(3)}`-saturated with
`#G.edges ≤ 2 * |V|`, `21 ≤ l`, and `l ^ 5 ≤ |V|`,
`(#(bfR G l) : ℝ) ≤ (3000 * 17 ^ 10) * |V| / l`. -/
theorem card_bfR_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 21 ≤ l) (hn : l ^ 5 ≤ Fintype.card V) :
    (#(bfR G l) : ℝ) ≤ (3000 * 17 ^ 10 : ℝ) * (Fintype.card V : ℝ) / (l : ℝ) := by
  have hl0 : 0 < l := by omega
  have hl9 : 9 ≤ l := by omega
  have hl2 : 441 ≤ l ^ 2 := by nlinarith
  have hn3_35 : 35 * l ^ 3 ≤ Fintype.card V := by
    calc 35 * l ^ 3 ≤ 441 * l ^ 3 := by omega
      _ ≤ l ^ 2 * l ^ 3 := Nat.mul_le_mul_right _ hl2
      _ = l ^ 5 := by ring
      _ ≤ Fintype.card V := hn
  have hn3 : l ^ 3 ≤ Fintype.card V := by nlinarith
  have hn1 : 1 ≤ Fintype.card V := by
    have : 1 ≤ l ^ 3 := Nat.one_le_pow 3 l hl0
    omega
  have hhub := isGoodHubSet_hubSet hsat hE hl hn3
  set x : ℝ := (Fintype.card V : ℝ) / (l : ℝ)
  have hx_nonneg : 0 ≤ x := by positivity
  have h1' : (#(bfR1' G l) : ℝ) ≤ 340 * x := by
    simpa [x, mul_div_assoc] using card_bfR1'_le_real hhub
  have hR2 : (#(garbageR2 G l) : ℝ) ≤ 1 * x := by
    simpa [x] using nat_le_div_real (c := 1) hl0 (by
      calc #(garbageR2 G l) * l ≤ (12 * l ^ 2) * l :=
            Nat.mul_le_mul_right l (card_garbageR2_le hsat hhub hl9 hn3)
        _ = 12 * l ^ 3 := by ring
        _ ≤ 1 * Fintype.card V := by omega)
  have hR3 : (#(garbageR3 G l) : ℝ) ≤ 1 * x := by
    simpa [x] using nat_le_div_real (c := 1) hl0 (by
      calc #(garbageR3 G l) * l ≤ (16 * l ^ 2) * l :=
            Nat.mul_le_mul_right l (card_garbageR3_le hsat hhub hl9 hn3)
        _ = 16 * l ^ 3 := by ring
        _ ≤ 1 * Fintype.card V := by omega)
  have hR4 : (#(garbageR4 G l) : ℝ) ≤ 54 * x := by
    simpa [x, mul_div_assoc] using card_garbageR4_le_real hsat hE hl9
  have hR5 : (#(garbageR5 G l) : ℝ) ≤ 2000 * x := by
    simpa [x, mul_div_assoc] using card_garbageR5_le_real hsat hE hl9
  have hR6 : (#(garbageR6 G l) : ℝ) ≤ 1 * x := by
    simpa [x] using nat_le_div_real (c := 1) hl0 (by
      calc #(garbageR6 G l) * l ≤ (32 * l ^ 2) * l :=
            Nat.mul_le_mul_right l (card_garbageR6_le hsat hhub hl9 hn3)
        _ = 32 * l ^ 3 := by ring
        _ ≤ 1 * Fintype.card V := by omega)
  have hR7 : (#(garbageR7 G l) : ℝ) ≤ 2 * x := by
    simpa [x, mul_div_assoc] using card_garbageR7_le_real hsat hhub hl9 (by omega)
  have hR8 : (#(garbageR8 G l) : ℝ) ≤ 12 * x := by
    simpa [x] using nat_le_div_real (c := 12) hl0 (by
      calc #(garbageR8 G l) * l ≤ (12 * l ^ 4) * l :=
            Nat.mul_le_mul_right l (card_garbageR8_le_twelve_pow_four hsat hE (by omega) hn1)
        _ = 12 * l ^ 5 := by ring
        _ ≤ 12 * Fintype.card V := Nat.mul_le_mul_left 12 hn)
  have hR9 : (#(garbageR9 G l) : ℝ) ≤ 3 * x := by
    simpa [x] using nat_le_div_real (c := 3) hl0 (by
      calc #(garbageR9 G l) * l ≤ (60 * l ^ 3) * l :=
            Nat.mul_le_mul_right l (card_garbageR9_le hsat hhub hl9 hn3)
        _ ≤ (3 * 21 * l ^ 3) * l := by nlinarith
        _ ≤ (3 * l * l ^ 3) * l :=
            Nat.mul_le_mul_right l (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hl))
        _ = 3 * l ^ 5 := by ring
        _ ≤ 3 * Fintype.card V := Nat.mul_le_mul_left 3 hn)
  have hR10 : (#(garbageR10 G l) : ℝ) ≤ 1 * x := by
    simpa [x, one_mul] using card_garbageR10_le_real hsat hhub hl9 hn3_35
  have h2' := card_step_le_real ((bfR2'_def G l).trans (congrArg _ (bfR2_def G l))) hR2 h1'
  have h3' := card_step_le_real ((bfR3'_def G l).trans (congrArg _ (bfR3_def G l))) hR3 h2'
  have h4' := card_step_le_real ((bfR4'_def G l).trans (congrArg _ (bfR4_def G l))) hR4 h3'
  have h5' := card_step_le_real ((bfR5'_def G l).trans (congrArg _ (bfR5_def G l))) hR5 h4'
  have h6' := card_step_le_real ((bfR6'_def G l).trans (congrArg _ (bfR6_def G l))) hR6 h5'
  have h7' := card_step_le_real ((bfR7'_def G l).trans (congrArg _ (bfR7_def G l))) hR7 h6'
  have h8' := card_step_le_real ((bfR8'_def G l).trans (congrArg _ (bfR8_def G l))) hR8 h7'
  have h9' := card_step_le_real ((bfR9'_def G l).trans (congrArg _ (bfR9_def G l))) hR9 h8'
  have h10' := card_step_le_real ((bfR_def G l).trans (congrArg _ (bfR10_def G l))) hR10 h9'
  have hfinal : (#(bfR G l) : ℝ) ≤ (3000 * 17 ^ 10 : ℝ) * x := by linarith
  simpa [x, mul_div_assoc] using hfinal

/-- Quantitative `O(|V| / l)` bound on `bfRFinal G l`: whenever `G` is `C_3^{(3)}`-saturated with
`#G.edges ≤ 2 * |V|`, `21 ≤ l`, and `l ^ 5 ≤ |V|`,
`(#(bfRFinal G l) : ℝ) ≤ (3000 * 17 ^ 11) * |V| / l`. -/
theorem card_bfRFinal_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 21 ≤ l) (hn : l ^ 5 ≤ Fintype.card V) :
    (#(bfRFinal G l) : ℝ) ≤ (3000 * 17 ^ 11 : ℝ) * (Fintype.card V : ℝ) / (l : ℝ) := by
  have h17 : (#(bfRFinal G l) : ℝ) ≤ 17 * (#(bfR G l) : ℝ) := by
    rw [bfRFinal_def]; exact_mod_cast card_expandGarbage_le G l (bfR G l)
  have hbfR := card_bfR_le_real hsat hE hl hn
  calc (#(bfRFinal G l) : ℝ)
      ≤ 17 * (#(bfR G l) : ℝ) := h17
    _ ≤ 17 * ((3000 * 17 ^ 10 : ℝ) * (Fintype.card V : ℝ) / (l : ℝ)) :=
        mul_le_mul_of_nonneg_left hbfR (by positivity)
    _ = (3000 * 17 ^ 11 : ℝ) * (Fintype.card V : ℝ) / (l : ℝ) := by ring

private lemma le_ell_of_two_pow_sq_le {M n : ℕ} (h : 2 ^ (M ^ 2) ≤ n) : M ≤ ell n := by
  rw [ell_def, Nat.le_sqrt, ← sq]
  exact Nat.le_log_of_pow_le (by omega : 1 < 2) h

/-- The slow scale `ell n = ⌊√(⌊log₂ n⌋)⌋` tends to `+∞` as `n → ∞`. -/
theorem tendsto_ell_atTop : Filter.Tendsto ell Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨2 ^ (M ^ 2), fun _ hn ↦ le_ell_of_two_pow_sq_le hn⟩

private lemma thirtyFive_mul_pow_five_le_two_pow_sq {m : ℕ} (hm : 6 ≤ m) :
    35 * m ^ 5 ≤ 2 ^ (m ^ 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : (m + 1) ^ 5 ≤ (2 * m) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    calc 35 * (m + 1) ^ 5
        ≤ 35 * (2 * m) ^ 5 := Nat.mul_le_mul_left 35 hpow
      _ = 2 ^ 5 * (35 * m ^ 5) := by ring
      _ ≤ 2 ^ 5 * 2 ^ (m ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (5 + m ^ 2) := (Nat.pow_add 2 5 (m ^ 2)).symm
      _ ≤ 2 ^ ((m + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

private lemma thirtyFive_mul_pow_five_ell_le_of_six_le {n : ℕ} (hm : 6 ≤ ell n) :
    35 * (ell n) ^ 5 ≤ n := by
  have hn0 : n ≠ 0 := by
    rintro rfl; simp [ell_def] at hm
  have hsq : (ell n) ^ 2 ≤ Nat.log 2 n := by
    rw [sq, ell_def]; exact Nat.sqrt_le (Nat.log 2 n)
  calc 35 * (ell n) ^ 5
      ≤ 2 ^ ((ell n) ^ 2) := thirtyFive_mul_pow_five_le_two_pow_sq hm
    _ ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by omega) hsq
    _ ≤ n := Nat.pow_log_le_self 2 hn0

/-- Eventually for large `n`, `35 * (ell n) ^ 5 ≤ n`. -/
theorem eventually_pow_five_ell_le : ∀ᶠ n in Filter.atTop, 35 * (ell n) ^ 5 ≤ n :=
  (tendsto_ell_atTop.eventually_ge_atTop 6).mono fun _ hm ↦
    thirtyFive_mul_pow_five_ell_le_of_six_le hm

private noncomputable def garbageEnvelope (C : ℝ) (n : ℕ) : ℝ :=
  if ell n < 21 then (n : ℝ) else C * (n : ℝ) / (ell n : ℝ)

private lemma isLittleO_garbageEnvelope {C : ℝ} (hC : 0 ≤ C) :
    garbageEnvelope C =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  rcases exists_nat_gt (C / c) with ⟨M, hM⟩
  rcases Filter.eventually_atTop.mp (tendsto_ell_atTop.eventually_ge_atTop (max 21 M)) with
    ⟨N₁, hN₁⟩
  refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
  have hell_ge : max 21 M ≤ ell n := hN₁ n hn
  have h21 : 21 ≤ ell n := (le_max_left 21 M).trans hell_ge
  have hnot_lt : ¬ ell n < 21 := not_lt.mpr h21
  have hell_pos : (0 : ℝ) < (ell n : ℝ) := by
    exact_mod_cast (by omega : 0 < ell n)
  have hM_le : (M : ℝ) ≤ (ell n : ℝ) := by
    exact_mod_cast ((le_max_right 21 M).trans hell_ge)
  have hC_le : C ≤ (ell n : ℝ) * c := ((div_lt_iff₀ hc).mp (hM.trans_le hM_le)).le
  have hdiv_le : C / (ell n : ℝ) ≤ c := (div_le_iff₀ hell_pos).mpr (by linarith)
  have hval : garbageEnvelope C n = C * (n : ℝ) / (ell n : ℝ) := by
    simp [garbageEnvelope, hnot_lt]
  have hnn : 0 ≤ C * (n : ℝ) / (ell n : ℝ) := by positivity
  rw [hval, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  calc C * (n : ℝ) / (ell n : ℝ)
      = (C / (ell n : ℝ)) * (n : ℝ) := by ring
    _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg n)

/-- Asymptotic bound for `bfR`: the number of vertices in `bfR G (ell |V|)` is `o(|V|)` uniformly
over all `C_3^{(3)}`-saturated `3`-uniform hypergraphs `G` with `#G.edges ≤ 2 * |V|`. -/
theorem isLittleO_card_bfR :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V),
        G.IsSaturated (looseCycle 3 3) → #G.edges ≤ 2 * Fintype.card V →
          (#(bfR G (ell (Fintype.card V))) : ℝ) ≤ g (Fintype.card V) := by
  refine ⟨garbageEnvelope (3000 * 17 ^ 10), isLittleO_garbageEnvelope (by positivity),
    fun V _ _ G hsat hE ↦ ?_⟩
  set n := Fintype.card V
  by_cases h_small : ell n < 21
  · simp only [garbageEnvelope, h_small, ↓reduceIte]
    exact_mod_cast card_le_univ (bfR G (ell n))
  · simp only [garbageEnvelope, h_small, ↓reduceIte]
    have h21 : 21 ≤ ell n := not_lt.mp h_small
    have hn5 : (ell n) ^ 5 ≤ n := by
      have h35 := thirtyFive_mul_pow_five_ell_le_of_six_le (by omega : 6 ≤ ell n)
      omega
    exact card_bfR_le_real hsat hE h21 hn5

/-- Asymptotic bound for `bfRFinal`: the number of vertices in `bfRFinal G (ell |V|)` is `o(|V|)`
uniformly over all `C_3^{(3)}`-saturated `3`-uniform hypergraphs `G` with `#G.edges ≤ 2 * |V|`. -/
theorem isLittleO_card_bfRFinal :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V),
        G.IsSaturated (looseCycle 3 3) → #G.edges ≤ 2 * Fintype.card V →
          (#(bfRFinal G (ell (Fintype.card V))) : ℝ) ≤ g (Fintype.card V) := by
  refine ⟨garbageEnvelope (3000 * 17 ^ 11), isLittleO_garbageEnvelope (by positivity),
    fun V _ _ G hsat hE ↦ ?_⟩
  set n := Fintype.card V
  by_cases h_small : ell n < 21
  · simp only [garbageEnvelope, h_small, ↓reduceIte]
    exact_mod_cast card_le_univ (bfRFinal G (ell n))
  · simp only [garbageEnvelope, h_small, ↓reduceIte]
    have h21 : 21 ≤ ell n := not_lt.mp h_small
    have hn5 : (ell n) ^ 5 ≤ n := by
      have h35 := thirtyFive_mul_pow_five_ell_le_of_six_le (by omega : 6 ≤ ell n)
      omega
    exact card_bfRFinal_le_real hsat hE h21 hn5

end FinalGarbageSize

end Papers.arxiv_2202_07149

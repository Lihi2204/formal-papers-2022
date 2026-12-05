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

/-!
# Early Garbage Set Bounds (`R₂`–`R₄`) and the Coneighbor Alternative

Proves the polynomial-in-`l` cardinality bounds on `garbageR2` (`≤ 12 * l ^ 2`) and `garbageR3`
(`≤ 16 * l ^ 2`), the `O(|V| / l)` bound on `garbageR4` (`#R₄ * l ≤ 54 * |V|`), membership of all
degree-`0` and degree-`1` vertices in `bfR4` / `bfR4'`, and the structural coneighbor alternative
for pairs `(h, u)` with `h ∈ M`, `u ∈ L_8 \ 𝐑₄'`, and `2 ≤ d(hu)`.

## Main declarations

- `Papers.arxiv_2202_07149.card_garbageR2_le`: `#(garbageR2 G l) ≤ 12 * l ^ 2`.
- `Papers.arxiv_2202_07149.card_garbageR3_le`: `#(garbageR3 G l) ≤ 16 * l ^ 2`.
- `Papers.arxiv_2202_07149.mem_bfR4_of_degree_le_one`,
  `Papers.arxiv_2202_07149.mem_bfR4'_of_degree_le_one`: vertices of degree at most `1` lie in
  `bfR4 G l` and `bfR4' G l` when `9 ≤ l` and `l ^ 3 ≤ |V|`.
- `Papers.arxiv_2202_07149.card_garbageR4_mul_le`,
  `Papers.arxiv_2202_07149.card_garbageR4_le_real`: `#(garbageR4 G l) * l ≤ 54 * |V|` and
  `(#(garbageR4 G l) : ℝ) ≤ 54 * |V| / l`.
- `Papers.arxiv_2202_07149.coneighbors`: structural alternative on third vertices of `{h, u, w}`
  when `h ∈ M`, `u ∈ L \ 𝐑₄'`, `G.degree u ≤ 8`, and `2 ≤ G.codegree {h, u}`.

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Lemma 4.6 (, lines 449–467):
  `card_garbageR2_le`.
- Lemma 4.7 (, lines 478–500): `card_garbageR3_le`.
- Lemma 4.8 (, lines 510–528):
  `card_garbageR4_mul_le`, `card_garbageR4_le_real`, `mem_bfR4_of_degree_le_one`,
  `mem_bfR4'_of_degree_le_one`.
- Lemma 4.9 (, lines 530–583): `coneighbors`.

## Formalization Notes

In the proof of Lemma 4.9:
- Line 551 writes `{h, z, z'}` a second time where `e₂ = {h, u, w₂}` is intended (`f₁, f₂`, and
  `e₂` form a loose `3`-cycle when `w₂ ∉ f₁ ∪ f₂`).
- Lines 575 and 581 write `v` in place of `h` ("share `u` and `h`"; "`h ∈ g₁ \ g₂`").
- In Case 3 (lines 581–582), `w₃` is placed in the role of `w₁` when `w₃` is a `1`-flat `2`-vertex;
  when `w₃` is not a `1`-flat `2`-vertex, either `w₂` is a `1`-flat `2`-vertex (so `(g₂, g₁)`
  reduces to Case 2 with `w₂` in the role of `w₁`) or `{w₂, w₃}` witnesses conclusion (b) directly.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

section EarlyGarbageBounds

variable {V : Type*}

/-! ### 1. Finite Triple Permutations, Incident-Edge Enumeration, and Degree-`≤ 1` Vertices -/

private lemma triple_swap₁₂ [DecidableEq V] (a b c : V) :
    ({b, a, c} : Finset V) = {a, b, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap₂₃ [DecidableEq V] (a b c : V) :
    ({a, c, b} : Finset V) = {a, b, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot [DecidableEq V] (a b c : V) :
    ({b, c, a} : Finset V) = {a, b, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

/-- If `e ∈ G.edges` contains three pairwise distinct vertices `a, b, c`, then `e = {a, b, c}`. -/
private lemma eq_triple_of_mem_edges [DecidableEq V] {G : UniformHypergraph 3 V}
    {e : Finset V} {a b c : V} (he : e ∈ G.edges) (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    e = {a, b, c} := by
  rcases exists_third_of_mem_edges he ha hb hab with ⟨x, _, _, rfl⟩
  have hcin : c ∈ ({a, b, x} : Finset V) := hc
  simp only [mem_insert, mem_singleton] at hcin
  rcases hcin with rfl | rfl | rfl
  · exact absurd rfl hca
  · exact absurd rfl hcb
  · rfl

/-- Two distinct vertices in `g ∩ s` witness `2 ≤ #(g ∩ s)`. -/
private lemma two_le_card_inter [DecidableEq V] {g s : Finset V} {x y : V}
    (hxg : x ∈ g) (hyg : y ∈ g) (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y) :
    2 ≤ #(g ∩ s) :=
  one_lt_card.mpr ⟨x, mem_inter.mpr ⟨hxg, hxs⟩, y, mem_inter.mpr ⟨hyg, hys⟩, hxy⟩

/-- Exhaustion of incident edges for a vertex `w` of degree `2`. -/
private lemma degree_two_edges [DecidableEq V] {G : UniformHypergraph 3 V} {w : V}
    {e₁ e₂ : Finset V} (hdw : G.degree w = 2) (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂) (hne : e₁ ≠ e₂) :
    ∀ g ∈ G.edges, w ∈ g → g = e₁ ∨ g = e₂ := by
  have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ G.incEdges w := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg'
    · exact mem_incEdges_iff.mpr ⟨he₁, hw₁⟩
    · rw [mem_singleton.mp hg']
      exact mem_incEdges_iff.mpr ⟨he₂, hw₂⟩
  have hEq := incEdges_eq_of_subset_card hsub (by rw [card_pair hne, hdw])
  intro g hgG hwg
  have hm : g ∈ ({e₁, e₂} : Finset (Finset V)) := hEq ▸ mem_incEdges_iff.mpr ⟨hgG, hwg⟩
  rcases mem_insert.mp hm with rfl | hm'
  · exact Or.inl rfl
  · exact Or.inr (mem_singleton.mp hm')

/-- Exhaustion of incident edges for a vertex `w` of degree `3`. -/
private lemma degree_three_edges [DecidableEq V] {G : UniformHypergraph 3 V} {w : V}
    {e₁ e₂ e₃ : Finset V} (hdw : G.degree w = 3)
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (he₃ : e₃ ∈ G.edges)
    (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂) (hw₃ : w ∈ e₃)
    (hne₁₂ : e₁ ≠ e₂) (hne₁₃ : e₁ ≠ e₃) (hne₂₃ : e₂ ≠ e₃) :
    ∀ g ∈ G.edges, w ∈ g → g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ G.incEdges w := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg'
    · exact mem_incEdges_iff.mpr ⟨he₁, hw₁⟩
    · rcases mem_insert.mp hg' with rfl | hg''
      · exact mem_incEdges_iff.mpr ⟨he₂, hw₂⟩
      · rw [mem_singleton.mp hg'']
        exact mem_incEdges_iff.mpr ⟨he₃, hw₃⟩
  have hnot1 : e₁ ∉ ({e₂, e₃} : Finset (Finset V)) := fun hm ↦ by
    rcases mem_insert.mp hm with h | h
    · exact hne₁₂ h
    · exact hne₁₃ (mem_singleton.mp h)
  have hcard3 : #({e₁, e₂, e₃} : Finset (Finset V)) = 3 := by
    rw [card_insert_of_notMem hnot1, card_pair hne₂₃]
  have hEq := incEdges_eq_of_subset_card hsub (by rw [hcard3, hdw])
  intro g hgG hwg
  have hm : g ∈ ({e₁, e₂, e₃} : Finset (Finset V)) := hEq ▸ mem_incEdges_iff.mpr ⟨hgG, hwg⟩
  rcases mem_insert.mp hm with rfl | hm'
  · exact Or.inl rfl
  · rcases mem_insert.mp hm' with rfl | hm''
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (mem_singleton.mp hm''))

/-- `hubSet G l` is unconditionally contained in `highVertices G l`. -/
private lemma hubSet_subset_highVertices [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    hubSet G l ⊆ highVertices G l := by
  classical
  rw [hubSet_def]
  split_ifs with h
  · exact (isGoodHubSet_iff.mp (Classical.choose_spec h)).2.2.1
  · exact empty_subset _

/-- Whenever `9 ≤ l` and `l ^ 3 ≤ |V|`, every vertex `u` with `G.degree u ≤ 1` belongs to
`bfR4 G l`. -/
theorem mem_bfR4_of_degree_le_one [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {u : V} (hdu : G.degree u ≤ 1) :
    u ∈ bfR4 G l := by
  by_cases hM : ∃ h ∈ nonLowVertices G l, h ∈ openNhbd G {u}
  · rcases hM with ⟨h, hhM, hhN⟩
    by_cases huR3' : u ∈ bfR3' G l
    · exact bfR3'_subset_bfR4 G l huR3'
    · rcases mem_openNhbd_singleton_iff.mp hhN with ⟨_, e, he, hhe, hue⟩
      have hpos : 1 ≤ G.codegree {h, u} := by
        rw [codegree_def]
        exact card_pos.mpr ⟨e, mem_filter.mpr
          ⟨he, insert_subset_iff.mpr ⟨hhe, singleton_subset_iff.mpr hue⟩⟩⟩
      have hle : G.codegree {h, u} ≤ G.degree u := codegree_pair_le_degree_right G h u
      have hcod : G.codegree {h, u} = G.degree u := by omega
      exact garbageR4_subset_bfR4 G l
        (mem_garbageR4_iff.mpr ⟨by omega, huR3', h, hhM, hcod⟩)
  · push Not at hM
    have hHsubM : highVertices G l ⊆ nonLowVertices G l :=
      highVertices_subset_nonLowVertices G (by omega) hn
    have hHubSubM : hubSet G l ⊆ nonLowVertices G l :=
      (hubSet_subset_highVertices G l).trans hHsubM
    have huNotH : u ∉ highVertices G l := fun huH ↦ by
      have := mem_nonLowVertices_iff.mp (hHsubM huH)
      omega
    have hcardH : #(openNhbd G {u} ∩ highVertices G l) ≤ 1 := by
      have hempty : openNhbd G {u} ∩ highVertices G l = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun h hh ↦ ?_
        rcases mem_inter.mp hh with ⟨hhN, hhH⟩
        exact hM h (hHsubM hhH) hhN
      rw [hempty]; simp
    have huNotHubN : u ∉ openNhbd G (hubSet G l) := by
      intro huN
      rcases mem_openNhbd_iff.mp huN with ⟨_, e, he, hue, h, hhInter⟩
      rcases mem_inter.mp hhInter with ⟨hhe, hhHub⟩
      have hhM : h ∈ nonLowVertices G l := hHubSubM hhHub
      have hhu : h ≠ u := fun hEq ↦ by
        have := mem_nonLowVertices_iff.mp (hEq ▸ hhM)
        omega
      exact hM h hhM (mem_openNhbd_singleton_iff.mpr ⟨hhu, e, he, hhe, hue⟩)
    have huR1 : u ∈ garbageR1 G l :=
      mem_garbageR1_iff.mpr ⟨by omega, mem_singleHighComplement_iff.mpr ⟨huNotH, hcardH⟩,
        huNotHubN⟩
    exact bfR3'_subset_bfR4 G l (bfR2'_subset_bfR3' G l (bfR1'_subset_bfR2' G l
      (bfR1_subset_bfR1' G hl (garbageR1_subset_bfR1 G l huR1))))

/-- Whenever `9 ≤ l` and `l ^ 3 ≤ |V|`, every vertex `u` with `G.degree u ≤ 1` belongs to
`bfR4' G l`. -/
theorem mem_bfR4'_of_degree_le_one [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {u : V} (hdu : G.degree u ≤ 1) :
    u ∈ bfR4' G l :=
  bfR4_subset_bfR4' G l (mem_bfR4_of_degree_le_one hl hn hdu)

/-! ### 2. Cardinality Bound on `garbageR2` -/

/-- Fiber bound for `garbageR2`: for a fixed hub `h`, at most `6 * l ^ 2` vertices `z ∈ garbageR2`
have `IsBadPair G z h` and `openNhbd G {z} \ {h} ⊆ lowVertices G l`. -/
private lemma card_garbageR2_fiber_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (h : V) :
    by classical exact
      #((garbageR2 G l).filter fun z ↦
        IsBadPair G z h ∧ openNhbd G {z} \ {h} ⊆ lowVertices G l) ≤ 6 * l ^ 2 := by
  classical
  let F : Finset V := (garbageR2 G l).filter fun z ↦
    IsBadPair G z h ∧ openNhbd G {z} \ {h} ⊆ lowVertices G l
  change #F ≤ 6 * l ^ 2
  by_cases hF : F.Nonempty
  · rcases hF with ⟨z, hzF⟩
    rcases mem_filter.mp hzF with ⟨hzR2, hbad_z, hother_z⟩
    have hz8 : G.degree z ≤ 8 := (mem_garbageR2_iff.mp hzR2).1
    let A₁ : Finset V := openNhbd G {z} \ {h}
    let B : Finset V := {z} ∪ A₁ ∪ openNhbd G A₁
    have hFsubB : F ⊆ B := by
      intro z' hz'F
      by_contra hz'NotB
      rcases mem_filter.mp hz'F with ⟨_, hbad_z', _⟩
      have hzz' : z ≠ z' := fun hEq ↦ hz'NotB (by simp [B, hEq])
      have hhz : h ≠ z := hbad_z.symm.ne
      have hhz' : h ≠ z' := hbad_z'.symm.ne
      have hnotE : ({h, z, z'} : Finset V) ∉ G.edges := by
        intro he
        have hz'N : z' ∈ openNhbd G {z} :=
          mem_openNhbd_singleton_iff.mpr ⟨hzz'.symm, {h, z, z'}, he, by simp, by simp⟩
        have hz'A1 : z' ∈ A₁ := mem_sdiff.mpr ⟨hz'N, by simp [hhz'.symm]⟩
        exact hz'NotB (by simp [B, hz'A1])
      rcases exists_isLink_of_notMem hsat hhz hhz' hzz' hnotE with
        ⟨e₁, e₂, q, hl1, _, _⟩ | ⟨e₁, e₂, q, hl2, _, _⟩ | ⟨e₁, e₂, q, hl3, hh1, _⟩
      · exact (isBadPair_iff.mp hbad_z).2 (isGoodPair_iff.mpr ⟨e₂, e₁, q, hl1.symm⟩)
      · exact (isBadPair_iff.mp hbad_z').2 (isGoodPair_iff.mpr ⟨e₂, e₁, q, hl2.symm⟩)
      · have hq1 : q ∈ e₁ := (mem_inter.mp (hl3.inter_eq ▸ mem_singleton_self q)).1
        have hq2 : q ∈ e₂ := (mem_inter.mp (hl3.inter_eq ▸ mem_singleton_self q)).2
        have hqz : q ≠ z := fun hEq ↦ hl3.notMem_right (hEq ▸ hq2)
        have hqh : q ≠ h := fun hEq ↦ hh1 (hEq ▸ hq1)
        have hqA1 : q ∈ A₁ := mem_sdiff.mpr
          ⟨mem_openNhbd_singleton_iff.mpr ⟨hqz, e₁, hl3.mem_edges_left, hq1, hl3.mem_left⟩,
            by simp [hqh]⟩
        have hz'NotA1 : z' ∉ A₁ := fun hm ↦ hz'NotB (by simp [B, hm])
        have hz'NA1 : z' ∈ openNhbd G A₁ := mem_openNhbd_iff.mpr
          ⟨hz'NotA1, e₂, hl3.mem_edges_right, hl3.mem_right, q, mem_inter.mpr ⟨hq2, hqA1⟩⟩
        exact hz'NotB (by simp [B, hz'NA1])
    have hA1_card : #A₁ ≤ 16 := by
      calc #A₁ ≤ #(openNhbd G {z}) := card_le_card sdiff_subset
        _ ≤ 2 * G.degree z := card_openNhbd_singleton_le G z
        _ ≤ 16 := by omega
    have hNA1_card : #(openNhbd G A₁) ≤ 32 * (l - 1) := by
      calc #(openNhbd G A₁)
          ≤ ∑ a ∈ A₁, 2 * G.degree a := card_openNhbd_le G A₁
        _ ≤ ∑ _a ∈ A₁, 2 * (l - 1) := sum_le_sum fun a ha ↦ by
            have haL : G.degree a < l := mem_lowVertices_iff.mp (hother_z ha)
            omega
        _ = #A₁ * (2 * (l - 1)) := by rw [sum_const, smul_eq_mul]
        _ ≤ 16 * (2 * (l - 1)) := Nat.mul_le_mul_right _ hA1_card
        _ = 32 * (l - 1) := by ring
    have hB_card : #B ≤ 1 + 16 + 32 * (l - 1) := by
      dsimp only [B]
      calc #({z} ∪ A₁ ∪ openNhbd G A₁)
          ≤ #({z} ∪ A₁) + #(openNhbd G A₁) := card_union_le _ _
        _ ≤ (#{z} + #A₁) + #(openNhbd G A₁) := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ (1 + 16) + 32 * (l - 1) := by
            rw [card_singleton]
            exact Nat.add_le_add (Nat.add_le_add_left hA1_card 1) hNA1_card
    have hpoly : 1 + 16 + 32 * (l - 1) ≤ 6 * l ^ 2 := by
      have h1 : 32 * (l - 1) ≤ 4 * l * l := by
        calc 32 * (l - 1) ≤ 32 * l := Nat.mul_le_mul_left 32 (Nat.sub_le l 1)
          _ ≤ (4 * l) * l := Nat.mul_le_mul_right l (by omega : 32 ≤ 4 * l)
      have h2 : 17 ≤ 2 * l * l := by
        calc 17 ≤ 2 * (9 * 9) := by omega
          _ ≤ 2 * (l * l) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hl)
          _ = 2 * l * l := by ring
      calc 1 + 16 + 32 * (l - 1)
          ≤ 17 + 4 * l * l := by omega
        _ ≤ 2 * l * l + 4 * l * l := Nat.add_le_add_right h2 _
        _ = 6 * l ^ 2 := by ring
    exact (card_le_card hFsubB).trans (hB_card.trans hpoly)
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    exact Nat.zero_le _

/-- In any `C_3^{(3)}`-saturated `3`-uniform hypergraph `G` with a good hub set `hubSet G l`,
`9 ≤ l`, and `l ^ 3 ≤ |V|`, the second garbage set satisfies `#(garbageR2 G l) ≤ 12 * l ^ 2`. -/
theorem card_garbageR2_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    #(garbageR2 G l) ≤ 12 * l ^ 2 := by
  classical
  let F (h : V) : Finset V := (garbageR2 G l).filter fun z ↦
    IsBadPair G z h ∧ openNhbd G {z} \ {h} ⊆ lowVertices G l
  have hsub : garbageR2 G l ⊆ (hubSet G l).biUnion F := by
    intro z hz
    rcases mem_garbageR2_iff.mp hz with ⟨hz8, hzNotR1', h, _, hbad, hother⟩
    have hzNotR1 : z ∉ garbageR1 G l := fun hzR1 ↦
      hzNotR1' (bfR1_subset_bfR1' G hl (garbageR1_subset_bfR1 G l hzR1))
    have hhHub : h ∈ hubSet G l :=
      mem_hubSet_of_notMem_garbageR1 hhub hl hn hz8 hzNotR1 hother
    exact mem_biUnion.mpr ⟨h, hhHub, mem_filter.mpr ⟨hz, hbad, hother⟩⟩
  have hhubCard : #(hubSet G l) ≤ 2 := (isGoodHubSet_iff.mp hhub).2.1
  calc #(garbageR2 G l)
      ≤ #((hubSet G l).biUnion F) := card_le_card hsub
    _ ≤ ∑ h ∈ hubSet G l, #(F h) := card_biUnion_le
    _ ≤ ∑ _h ∈ hubSet G l, 6 * l ^ 2 := sum_le_sum fun h _ ↦ card_garbageR2_fiber_le hsat hl h
    _ = #(hubSet G l) * (6 * l ^ 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * (6 * l ^ 2) := Nat.mul_le_mul_right _ hhubCard
    _ = 12 * l ^ 2 := by ring

/-! ### 3. Cardinality Bound on `garbageR3` -/

/-- Unpack the unique `M`-edge property of a `1`-flat vertex `u` lying in `{h, u, v} ∈ G.edges`
with `h ∈ nonLowVertices G l`: `G.codegree {h, u} = 1`, `openNhbd G {u} \ {h} ⊆ lowVertices G l`,
and every incident edge on `u` avoiding `h` is contained in `lowVertices G l`. -/
private lemma oneFlat_edge_props [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h u v : V}
    (hhM : h ∈ nonLowVertices G l) (huFlat : IsKFlat G l 1 u)
    (he : ({h, u, v} : Finset V) ∈ G.edges) :
    G.codegree {h, u} = 1 ∧
      openNhbd G {u} \ {h} ⊆ lowVertices G l ∧
      (∀ g ∈ G.edges, u ∈ g → h ∉ g → g ⊆ lowVertices G l) ∧
      (∀ g ∈ G.edges, u ∈ g → h ∈ g → g = {h, u, v}) := by
  rcases huFlat.exists_unique_nonLow_of_one with
    ⟨h₀, _, _, huniq, hcod₀, hother₀, e₀, _, _, _, _, he_other⟩
  have huL : u ∈ lowVertices G l := (isKFlat_iff.mp huFlat).1
  have hhu : h ≠ u := fun hEq ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) huL (hEq ▸ hhM)
  have hhN : h ∈ openNhbd G {u} :=
    mem_openNhbd_singleton_iff.mpr ⟨hhu, {h, u, v}, he, by simp, by simp⟩
  have hhEq : h = h₀ := huniq h hhM hhN
  subst hhEq
  have he_eq_e₀ : ({h, u, v} : Finset V) = e₀ := by
    by_contra hne
    have hsubL := he_other {h, u, v} (mem_incEdges_iff.mpr ⟨he, by simp⟩) hne
    exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) (hsubL (by simp)) hhM
  refine ⟨hcod₀, hother₀, fun g hg hug hhg ↦ ?_, fun g hg hug hhg ↦ ?_⟩
  · refine he_other g (mem_incEdges_iff.mpr ⟨hg, hug⟩) ?_
    intro hEq
    exact hhg (hEq ▸ he_eq_e₀ ▸ by simp)
  · by_contra hne
    have hsubL := he_other g (mem_incEdges_iff.mpr ⟨hg, hug⟩) (he_eq_e₀ ▸ hne)
    exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) (hsubL hhg) hhM

/-- Link exclusion step: a `u', w`-link `(f₁, f₂)` avoiding `w_other` (with
`{u, v} = {w, w_other}`) forces `u'` into `closedNhbd G (L ∩ closedNhbd G {u, v}) \ {h}`. -/
private lemma link_to_pair_contradiction [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3))
    {h u v w w_other u' v' : V}
    (hhM : h ∈ nonLowVertices G l)
    (hw_mem : w ∈ ({u, v} : Finset V))
    (hwL : w ∈ lowVertices G l)
    (he_hw : ({h, w, w_other} : Finset V) ∈ G.edges)
    (hcod_hw : G.codegree {h, w} = 1)
    (hu'L : u' ∈ lowVertices G l) (hv'L : v' ∈ lowVertices G l)
    (hu'_low : ∀ g ∈ G.edges, u' ∈ g → h ∉ g → g ⊆ lowVertices G l)
    (hu'_h : ∀ g ∈ G.edges, u' ∈ g → h ∈ g → g = {h, u', v'})
    (hu'NotA2 : u' ∉ closedNhbd G (lowVertices G l ∩ closedNhbd G {u, v}) \ {h})
    {f₁ f₂ : Finset V} {c : V}
    (hlink : IsLink G u' w f₁ f₂ c) (hwo1 : w_other ∉ f₁) (hwo2 : w_other ∉ f₂) :
    False := by
  have hc1 : c ∈ f₁ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self c)).1
  have hc2 : c ∈ f₂ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self c)).2
  have hu'h : u' ≠ h := fun hEq ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hu'L (hEq ▸ hhM)
  by_cases hh1 : h ∈ f₁
  · have hf1_eq : f₁ = {h, u', v'} := hu'_h f₁ hlink.mem_edges_left hlink.mem_left hh1
    have hcu' : c ≠ u' := fun hEq ↦ hlink.notMem_right (hEq ▸ hc2)
    have hc_in : c ∈ ({h, u', v'} : Finset V) := hf1_eq ▸ hc1
    simp only [mem_insert, mem_singleton] at hc_in
    rcases hc_in with hch | hcu_eq | hcv'
    · have hh2 : h ∈ f₂ := hch ▸ hc2
      have hf2_eq : f₂ = {h, w, w_other} := by
        by_contra hne
        have h2 := two_le_codegree_of_two_edges hlink.mem_edges_right he_hw hne
          hh2 hlink.mem_right (by simp) (by simp)
        omega
      exact hwo2 (hf2_eq ▸ by simp)
    · exact hcu' hcu_eq
    · have hhw : h ≠ w := fun hEq ↦
        disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hwL (hEq ▸ hhM)
      have hch_ne : c ≠ h := fun hEq ↦
        disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) (hcv' ▸ hv'L) (hEq ▸ hhM)
      have hh2 : h ∉ f₂ := fun hh_in2 ↦ by
        have hm : h ∈ f₁ ∩ f₂ := mem_inter.mpr ⟨hh1, hh_in2⟩
        rw [hlink.inter_eq, mem_singleton] at hm
        exact hch_ne hm.symm
      have hlink_hw : IsLink G h w f₁ f₂ c := isLink_iff.mpr
        ⟨hhw, hlink.mem_edges_left, hlink.mem_edges_right, hh1, hh2,
          hlink.mem_right, hlink.notMem_left, hlink.inter_eq⟩
      exact hsat.not_embeds (hlink_hw.embeds_looseCycle_of_edge he_hw
        (by simp [mem_union, hwo1, hwo2]))
  · have hf1L : f₁ ⊆ lowVertices G l := hu'_low f₁ hlink.mem_edges_left hlink.mem_left hh1
    have hcL : c ∈ lowVertices G l := hf1L hc1
    have hcN : c ∈ closedNhbd G {u, v} := mem_closedNhbd_iff.mpr
      (Or.inr ⟨f₂, hlink.mem_edges_right, hc2, w, mem_inter.mpr ⟨hlink.mem_right, hw_mem⟩⟩)
    have hcA1 : c ∈ lowVertices G l ∩ closedNhbd G {u, v} := mem_inter.mpr ⟨hcL, hcN⟩
    have hu'N : u' ∈ closedNhbd G (lowVertices G l ∩ closedNhbd G {u, v}) :=
      mem_closedNhbd_iff.mpr (Or.inr ⟨f₁, hlink.mem_edges_left, hlink.mem_left,
        c, mem_inter.mpr ⟨hc1, hcA1⟩⟩)
    exact hu'NotA2 (mem_sdiff.mpr ⟨hu'N, by simp [hu'h]⟩)

/-- Fiber bound for `garbageR3`: for fixed `h ∈ nonLowVertices G l`, at most `8 * l ^ 2` vertices
`u ∈ garbageR3 G l` lie in an edge `{h, u, v}` with `v ∈ lowVertices G l` and
`G.codegree {h, v} = 1`. -/
private lemma card_garbageR3_fiber_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 1 ≤ l) {h : V}
    (hhM : h ∈ nonLowVertices G l) :
    by classical exact
      #((garbageR3 G l).filter fun u ↦
        ∃ v ∈ lowVertices G l, u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧
          G.codegree {h, v} = 1) ≤ 8 * l ^ 2 := by
  classical
  let F : Finset V := (garbageR3 G l).filter fun u ↦
    ∃ v ∈ lowVertices G l, u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.codegree {h, v} = 1
  change #F ≤ 8 * l ^ 2
  by_cases hF : F.Nonempty
  · rcases hF with ⟨u, huF⟩
    rcases mem_filter.mp huF with ⟨huR3, v, hvL, huv, he_huv, hcod_hv⟩
    have huFlat : IsKFlat G l 1 u := (mem_garbageR3_iff.mp huR3).2.2.1
    have huL : u ∈ lowVertices G l := (isKFlat_iff.mp huFlat).1
    rcases oneFlat_edge_props hhM huFlat he_huv with ⟨hcod_hu, _, _, _⟩
    have he_uvh : ({u, v, h} : Finset V) ∈ G.edges := (triple_rot h u v) ▸ he_huv
    have hbad_uv : IsBadPair G u v := isBadPair_of_edge_codegree_le_one hsat huv he_uvh
      (by rw [codegree_comm]; omega) (by rw [codegree_comm]; omega)
    let A₁ : Finset V := lowVertices G l ∩ closedNhbd G {u, v}
    let A₂ : Finset V := closedNhbd G A₁ \ {h}
    have hFsubA2 : F ⊆ A₂ := by
      intro u' hu'F
      by_contra hu'NotA2
      rcases mem_filter.mp hu'F with ⟨hu'R3, v', hv'L, _, he_hu'v', _⟩
      have hu'Flat : IsKFlat G l 1 u' := (mem_garbageR3_iff.mp hu'R3).2.2.1
      have hu'L : u' ∈ lowVertices G l := (isKFlat_iff.mp hu'Flat).1
      have hu'h : u' ≠ h := fun hEq ↦
        disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hu'L (hEq ▸ hhM)
      rcases oneFlat_edge_props hhM hu'Flat he_hu'v' with ⟨_, _, hu'_low, hu'_h⟩
      have hu'NotA1 : u' ∉ A₁ := fun hm ↦
        hu'NotA2 (mem_sdiff.mpr ⟨subset_closedNhbd G A₁ hm, by simp [hu'h]⟩)
      have hu'NotNuv : u' ∉ closedNhbd G {u, v} := fun hm ↦
        hu'NotA1 (mem_inter.mpr ⟨hu'L, hm⟩)
      have hu'u : u ≠ u' := fun hEq ↦
        hu'NotNuv (subset_closedNhbd G {u, v} (by simp [hEq]))
      have hu'v : v ≠ u' := fun hEq ↦
        hu'NotNuv (subset_closedNhbd G {u, v} (by simp [hEq]))
      have hnotE : ({u, v, u'} : Finset V) ∉ G.edges := fun he ↦
        hu'NotNuv (mem_closedNhbd_iff.mpr
          (Or.inr ⟨{u, v, u'}, he, by simp, u, mem_inter.mpr ⟨by simp, by simp⟩⟩))
      rcases exists_isLink_of_notMem hsat huv hu'u hu'v hnotE with
        ⟨e₁, e₂, c, hl1, _, _⟩ | ⟨e₁, e₂, c, hl2, hv1, hv2⟩ | ⟨e₁, e₂, c, hl3, hu1, hu2⟩
      · exact (isBadPair_iff.mp hbad_uv).2 (isGoodPair_iff.mpr ⟨e₁, e₂, c, hl1⟩)
      · exact link_to_pair_contradiction hsat hhM (by simp) huL he_huv hcod_hu
          hu'L hv'L hu'_low hu'_h hu'NotA2 hl2.symm hv2 hv1
      · have he_hvu : ({h, v, u} : Finset V) ∈ G.edges := (triple_swap₂₃ h u v) ▸ he_huv
        exact link_to_pair_contradiction hsat hhM (by simp) hvL he_hvu hcod_hv
          hu'L hv'L hu'_low hu'_h hu'NotA2 hl3.symm hu2 hu1
    have hA1_card : #A₁ ≤ 4 * l := by
      have hdu : G.degree u < l := mem_lowVertices_iff.mp huL
      have hdv : G.degree v < l := mem_lowVertices_iff.mp hvL
      calc #A₁ ≤ #(closedNhbd G {u, v}) := card_le_card inter_subset_right
        _ ≤ #{u, v} + ∑ x ∈ ({u, v} : Finset V), 2 * G.degree x := card_closedNhbd_le G {u, v}
        _ = 2 + (2 * G.degree u + 2 * G.degree v) := by
            rw [card_pair huv, sum_pair huv]
        _ ≤ 4 * l := by omega
    have hA2_card : #A₂ ≤ 8 * l ^ 2 := by
      have h1 : #(closedNhbd G A₁) ≤ #A₁ * (2 * l) := by
        calc #(closedNhbd G A₁)
            ≤ #A₁ + ∑ a ∈ A₁, 2 * G.degree a := card_closedNhbd_le G A₁
          _ ≤ #A₁ + ∑ _a ∈ A₁, (2 * l - 1) := Nat.add_le_add_left (sum_le_sum fun a ha ↦ by
              have haL : G.degree a < l := mem_lowVertices_iff.mp (mem_inter.mp ha).1
              omega) _
          _ = #A₁ + #A₁ * (2 * l - 1) := by rw [sum_const, smul_eq_mul]
          _ = #A₁ * (1 + (2 * l - 1)) := by ring
          _ = #A₁ * (2 * l) := by congr 1; omega
      calc #A₂ ≤ #(closedNhbd G A₁) := card_le_card sdiff_subset
        _ ≤ #A₁ * (2 * l) := h1
        _ ≤ (4 * l) * (2 * l) := Nat.mul_le_mul_right _ hA1_card
        _ = 8 * l ^ 2 := by ring
    exact (card_le_card hFsubA2).trans hA2_card
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    exact Nat.zero_le _

/-- In any `C_3^{(3)}`-saturated `3`-uniform hypergraph `G` with a good hub set `hubSet G l`,
`9 ≤ l`, and `l ^ 3 ≤ |V|`, the third garbage set satisfies `#(garbageR3 G l) ≤ 16 * l ^ 2`. -/
theorem card_garbageR3_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hhub : IsGoodHubSet G l (hubSet G l))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    #(garbageR3 G l) ≤ 16 * l ^ 2 := by
  classical
  let F (h : V) : Finset V := (garbageR3 G l).filter fun u ↦
    ∃ v ∈ lowVertices G l, u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.codegree {h, v} = 1
  have hHsubM : highVertices G l ⊆ nonLowVertices G l :=
    highVertices_subset_nonLowVertices G (by omega) hn
  have hsub : garbageR3 G l ⊆ (hubSet G l).biUnion F := by
    intro u hu
    rcases mem_garbageR3_iff.mp hu with ⟨hu8, huNotR2', huFlat, h, hhM, v, hvL, huv, he, hcod⟩
    rcases oneFlat_edge_props hhM huFlat he with ⟨_, hother, _, _⟩
    have huNotR1 : u ∉ garbageR1 G l := fun huR1 ↦
      huNotR2' (bfR1'_subset_bfR2' G l (bfR1_subset_bfR1' G hl (garbageR1_subset_bfR1 G l huR1)))
    have hhHub : h ∈ hubSet G l :=
      mem_hubSet_of_notMem_garbageR1 hhub hl hn hu8 huNotR1 hother
    exact mem_biUnion.mpr ⟨h, hhHub, mem_filter.mpr ⟨hu, v, hvL, huv, he, hcod⟩⟩
  have hhubCard : #(hubSet G l) ≤ 2 := (isGoodHubSet_iff.mp hhub).2.1
  calc #(garbageR3 G l)
      ≤ #((hubSet G l).biUnion F) := card_le_card hsub
    _ ≤ ∑ h ∈ hubSet G l, #(F h) := card_biUnion_le
    _ ≤ ∑ _h ∈ hubSet G l, 8 * l ^ 2 := sum_le_sum fun h hh ↦
        card_garbageR3_fiber_le hsat (by omega) (hHsubM ((isGoodHubSet_iff.mp hhub).2.2.1 hh))
    _ = #(hubSet G l) * (8 * l ^ 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * (8 * l ^ 2) := Nat.mul_le_mul_right _ hhubCard
    _ = 16 * l ^ 2 := by ring

/-! ### 4. Cardinality Bound on `garbageR4` -/

/-- Fiber bound for `garbageR4`: for fixed `h ∈ nonLowVertices G l`, at most `9` vertices
`u ∈ garbageR4 G l` satisfy `G.codegree {h, u} = G.degree u`. -/
private lemma card_garbageR4_fiber_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l)
    {h : V} (hhM : h ∈ nonLowVertices G l) :
    by classical exact
      #((garbageR4 G l).filter fun u ↦ G.codegree {h, u} = G.degree u) ≤ 9 := by
  classical
  let F : Finset V := (garbageR4 G l).filter fun u ↦ G.codegree {h, u} = G.degree u
  change #F ≤ 9
  by_contra hgt
  have hge10 : 10 ≤ #F := by omega
  have hne_h : ∀ u ∈ F, u ≠ h := by
    intro u hu
    have hu8 : G.degree u ≤ 8 := (mem_garbageR4_iff.mp (mem_filter.mp hu).1).1
    have huL : u ∈ lowVertices G l := mem_lowVertices_iff.mpr (by omega)
    exact fun hEq ↦ disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) huL (hEq ▸ hhM)
  have hedge : ∀ {u₁ u₂ : V}, u₁ ∈ F → u₂ ∈ F → u₁ ≠ u₂ → ({h, u₁, u₂} : Finset V) ∈ G.edges := by
    intro u₁ u₂ hu₁ hu₂ h12
    have hcod1 : G.codegree {h, u₁} = G.degree u₁ := (mem_filter.mp hu₁).2
    have hcod2 : G.codegree {h, u₂} = G.degree u₂ := (mem_filter.mp hu₂).2
    rw [← triple_rot h u₁ u₂]
    refine mem_edges_of_two_inter_incident hsat h12 (hne_h u₁ hu₁) (hne_h u₂ hu₂) ?_ ?_
    · intro e he hu1e
      exact two_le_card_inter hu1e (mem_of_codegree_eq_degree hcod1 he hu1e)
        (by simp) (by simp) (hne_h u₁ hu₁)
    · intro e he hu2e
      exact two_le_card_inter hu2e (mem_of_codegree_eq_degree hcod2 he hu2e)
        (by simp) (by simp) (hne_h u₂ hu₂)
  rcases card_pos.mp (by omega : 0 < #F) with ⟨u₀, hu₀⟩
  have hu₀8 : G.degree u₀ ≤ 8 := (mem_garbageR4_iff.mp (mem_filter.mp hu₀).1).1
  have herase_ge : 9 ≤ #(F.erase u₀) := by
    rw [card_erase_of_mem hu₀]; omega
  have hinj_le : #(F.erase u₀) ≤ G.degree u₀ := by
    rw [degree_def]
    refine card_le_card_of_injOn (fun u' ↦ ({h, u₀, u'} : Finset V))
      (fun u' hu' ↦ ?_) (fun u₁ hu₁ u₂ _ heq ↦ ?_)
    · rcases mem_erase.mp hu' with ⟨hne, hu'F⟩
      exact mem_incEdges_iff.mpr ⟨hedge hu₀ hu'F hne.symm, by simp⟩
    · dsimp only at heq
      rcases mem_erase.mp hu₁ with ⟨hne1, hu1F⟩
      have hu1_in : u₁ ∈ ({h, u₀, u₂} : Finset V) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hu1_in
      rcases hu1_in with rfl | rfl | rfl
      · exact absurd rfl (hne_h u₁ hu1F)
      · exact absurd rfl hne1
      · rfl
  omega

/-- Under saturation, `#G.edges ≤ 2 * |V|`, and `9 ≤ l`, the fourth garbage set satisfies
`#(garbageR4 G l) * l ≤ 54 * |V|`. -/
theorem card_garbageR4_mul_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 9 ≤ l) :
    #(garbageR4 G l) * l ≤ 54 * Fintype.card V := by
  classical
  let F (h : V) : Finset V := (garbageR4 G l).filter fun u ↦ G.codegree {h, u} = G.degree u
  have hsub : garbageR4 G l ⊆ (nonLowVertices G l).biUnion F := by
    intro u hu
    rcases (mem_garbageR4_iff.mp hu).2.2 with ⟨h, hhM, hcod⟩
    exact mem_biUnion.mpr ⟨h, hhM, mem_filter.mpr ⟨hu, hcod⟩⟩
  have hle_M : #(garbageR4 G l) ≤ 9 * #(nonLowVertices G l) := by
    calc #(garbageR4 G l)
        ≤ #((nonLowVertices G l).biUnion F) := card_le_card hsub
      _ ≤ ∑ h ∈ nonLowVertices G l, #(F h) := card_biUnion_le
      _ ≤ ∑ _h ∈ nonLowVertices G l, 9 := sum_le_sum fun h hh ↦
          card_garbageR4_fiber_le hsat hl hh
      _ = 9 * #(nonLowVertices G l) := by rw [sum_const, smul_eq_mul, mul_comm]
  calc #(garbageR4 G l) * l
      ≤ (9 * #(nonLowVertices G l)) * l := Nat.mul_le_mul_right l hle_M
    _ = 9 * (#(nonLowVertices G l) * l) := by ring
    _ ≤ 9 * (6 * Fintype.card V) :=
        Nat.mul_le_mul_left 9 (card_nonLowVertices_mul_le_six_mul hE l)
    _ = 54 * Fintype.card V := by ring

/-- Real-valued form of the fourth garbage set bound: `(#(garbageR4 G l) : ℝ) ≤ 54 * |V| / l`. -/
theorem card_garbageR4_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 9 ≤ l) :
    (#(garbageR4 G l) : ℝ) ≤ 54 * (Fintype.card V : ℝ) / (l : ℝ) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  rw [le_div_iff₀ hlR]
  exact_mod_cast card_garbageR4_mul_le hsat hE hl

/-! ### 5. Structural Coneighbor Alternative -/

/-- Under the negation of alternative (a) in `coneighbors`, every partner `w` in `{h, u, w} ∈ G`
(`u ∈ L \ 𝐑₄'`) has `G.degree w = 2 ∨ (G.degree w = 3 ∧ IsKFlat G l 1 w)`, `w ∉ bfR4 G l`, and
`G.codegree {h, w} = 1` (so `{h, u, w}` is the unique edge of `G` containing `{h, w}`). -/
private lemma coneighbor_partner_props [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u w : V} (hh : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l)
    (huR4 : u ∉ bfR4' G l)
    (hnot_a : ¬ ∃ w : V, w ≠ h ∧ w ≠ u ∧ ({h, u, w} : Finset V) ∈ G.edges ∧
      (4 ≤ G.degree w ∨ (3 ≤ G.degree w ∧ ¬ IsKFlat G l 1 w)))
    (hwh : w ≠ h) (hwu : w ≠ u) (he : ({h, u, w} : Finset V) ∈ G.edges) :
    (G.degree w = 2 ∨ (G.degree w = 3 ∧ IsKFlat G l 1 w)) ∧
      w ∉ bfR4 G l ∧
      G.codegree {h, w} = 1 ∧
      ∀ g ∈ G.edges, h ∈ g → w ∈ g → g = {h, u, w} := by
  classical
  have hdeg_or : G.degree w ≤ 2 ∨ (G.degree w = 3 ∧ IsKFlat G l 1 w) := by
    by_cases hd4 : 4 ≤ G.degree w
    · exact absurd ⟨w, hwh, hwu, he, Or.inl hd4⟩ hnot_a
    · by_cases hd3 : 3 ≤ G.degree w
      · have hd_eq3 : G.degree w = 3 := by omega
        by_cases hflat : IsKFlat G l 1 w
        · exact Or.inr ⟨hd_eq3, hflat⟩
        · exact absurd ⟨w, hwh, hwu, he, Or.inr ⟨hd3, hflat⟩⟩ hnot_a
      · exact Or.inl (by omega)
  have hw8 : G.degree w ≤ 8 := by
    rcases hdeg_or with hle2 | ⟨heq3, _⟩ <;> omega
  have hwNu : w ∈ openNhbd G {u} :=
    mem_openNhbd_singleton_iff.mpr ⟨hwu, {h, u, w}, he, by simp, by simp⟩
  have hwNotR4 : w ∉ bfR4 G l := by
    rw [bfR4'_def] at huR4
    exact notMem_of_adj_notMem_expandGarbage huL huR4 hw8 hwNu
  have hw_ge2 : 2 ≤ G.degree w := by
    by_contra hlt2
    exact hwNotR4 (mem_bfR4_of_degree_le_one hl hn (by omega))
  have hw_cases : G.degree w = 2 ∨ (G.degree w = 3 ∧ IsKFlat G l 1 w) := by
    rcases hdeg_or with hle2 | h3
    · exact Or.inl (by omega)
    · exact Or.inr h3
  have hcod1 : G.codegree {h, w} = 1 := by
    rcases hw_cases with hd2 | ⟨_, hflat1⟩
    · have hpos : 1 ≤ G.codegree {h, w} := by
        rw [codegree_def]
        exact card_pos.mpr ⟨{h, u, w}, mem_filter.mpr
          ⟨he, insert_subset_iff.mpr ⟨by simp, singleton_subset_iff.mpr (by simp)⟩⟩⟩
      have hle : G.codegree {h, w} ≤ G.degree w := codegree_pair_le_degree_right G h w
      by_contra hne1
      have hcod_eq : G.codegree {h, w} = G.degree w := by omega
      have hwNotR3' : w ∉ bfR3' G l := fun hm ↦ hwNotR4 (bfR3'_subset_bfR4 G l hm)
      exact hwNotR4 (garbageR4_subset_bfR4 G l
        (mem_garbageR4_iff.mpr ⟨hw8, hwNotR3', h, hh, hcod_eq⟩))
    · have he_hwu : ({h, w, u} : Finset V) ∈ G.edges := (triple_swap₂₃ h u w) ▸ he
      exact (oneFlat_edge_props hh hflat1 he_hwu).1
  refine ⟨hw_cases, hwNotR4, hcod1, fun g hg hhg hwg ↦ ?_⟩
  by_contra hne
  have hge2 := two_le_codegree_of_two_edges hg he hne hhg hwg (by simp) (by simp)
  omega

/-- Any `1`-flat `2`-vertex `w` outside `bfR4 G l` in `{h, u, w} ∈ G.edges` (`h ∈ M`) satisfies
`IsGoodPair G w h`. -/
private lemma isGoodPair_of_flatTwo_partner [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    {h u w : V} (hh : h ∈ nonLowVertices G l) (hwh : w ≠ h)
    (he : ({h, u, w} : Finset V) ∈ G.edges)
    (hdw : G.degree w = 2) (hfw : IsKFlat G l 1 w) (hwNotR4 : w ∉ bfR4 G l) :
    IsGoodPair G w h := by
  have he' : ({h, w, u} : Finset V) ∈ G.edges := (triple_swap₂₃ h u w) ▸ he
  rcases oneFlat_edge_props hh hfw he' with ⟨_, hother, _, _⟩
  have hwNotR2 : w ∉ garbageR2 G l := fun hm ↦
    hwNotR4 (bfR3'_subset_bfR4 G l (bfR2'_subset_bfR3' G l
      (bfR2_subset_bfR2' G l (garbageR2_subset_bfR2 G l hm))))
  have hwNotR1' : w ∉ bfR1' G l := fun hm ↦
    hwNotR4 (bfR3'_subset_bfR4 G l (bfR2'_subset_bfR3' G l (bfR1'_subset_bfR2' G l hm)))
  by_contra hnotGood
  exact hwNotR2 (mem_garbageR2_iff.mpr
    ⟨by omega, hwNotR1', h, hh, isBadPair_iff.mpr ⟨hwh, hnotGood⟩, hother⟩)

/-- From a `u, w₂`-link `(g₁, g₂)` with center `w₃` and `{h, u, w₂} ∈ G.edges` (where `{h, u, w₂}`
is the unique edge on `{h, w₂}`), deduce `h ∈ g₁ \ g₂` and `g₁ = {h, u, w₃}` with
`w₃ ≠ h, u, w₂`. -/
private lemma unpack_uw2_link [DecidableEq V] {G : UniformHypergraph 3 V}
    (hsat : G.IsSaturated (looseCycle 3 3)) {h u w₂ w₃ : V} {g₁ g₂ : Finset V}
    (hhu : h ≠ u) (he₂ : ({h, u, w₂} : Finset V) ∈ G.edges)
    (hw2_h_uniq : ∀ g ∈ G.edges, h ∈ g → w₂ ∈ g → g = {h, u, w₂})
    (hg : IsLink G u w₂ g₁ g₂ w₃) :
    h ∈ g₁ ∧ h ∉ g₂ ∧ w₃ ∈ g₁ ∧ w₃ ∈ g₂ ∧
      w₃ ≠ h ∧ w₃ ≠ u ∧ w₃ ≠ w₂ ∧ g₁ = {h, u, w₃} ∧ ({h, u, w₃} : Finset V) ∈ G.edges := by
  have he2_perm : ({u, w₂, h} : Finset V) ∈ G.edges := (triple_rot h u w₂) ▸ he₂
  have hh_g12 := hg.mem_union_of_not_embeds hsat.not_embeds he2_perm
  have hh_not_g2 : h ∉ g₂ := fun hhg2 ↦
    hg.notMem_right ((hw2_h_uniq g₂ hg.mem_edges_right hhg2 hg.mem_right) ▸ by simp)
  have hh_g1 : h ∈ g₁ := by
    rcases mem_union.mp hh_g12 with h1 | h2
    · exact h1
    · exact absurd h2 hh_not_g2
  have hw3_g1 : w₃ ∈ g₁ := (mem_inter.mp (hg.inter_eq ▸ mem_singleton_self w₃)).1
  have hw3_g2 : w₃ ∈ g₂ := (mem_inter.mp (hg.inter_eq ▸ mem_singleton_self w₃)).2
  have hw3h : w₃ ≠ h := fun hEq ↦ hh_not_g2 (hEq ▸ hw3_g2)
  have hw3u : w₃ ≠ u := fun hEq ↦ hg.notMem_right (hEq ▸ hw3_g2)
  have hw3_w2 : w₃ ≠ w₂ := fun hEq ↦ hg.notMem_left (hEq ▸ hw3_g1)
  have hg1_eq : g₁ = {h, u, w₃} :=
    eq_triple_of_mem_edges hg.mem_edges_left hh_g1 hg.mem_left hw3_g1 hhu hw3h hw3u
  exact ⟨hh_g1, hh_not_g2, hw3_g1, hw3_g2, hw3h, hw3u, hw3_w2, hg1_eq,
    hg1_eq ▸ hg.mem_edges_left⟩

/-- If both coneighbor alternatives fail, there cannot exist a `1`-flat `2`-vertex partner `wa`
(`{h, u, wa} ∈ G.edges`) and a `wa, h`-link `(p₁, p₂)` with `u ∈ p₂ \ p₁`. -/
private lemma false_of_flatTwo_link_u_mem_right [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u wa : V} (hh : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l)
    (huR4 : u ∉ bfR4' G l)
    (hnot_a : ¬ ∃ w : V, w ≠ h ∧ w ≠ u ∧ ({h, u, w} : Finset V) ∈ G.edges ∧
      (4 ≤ G.degree w ∨ (3 ≤ G.degree w ∧ ¬ IsKFlat G l 1 w)))
    (hnot_b : ¬ ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ w₁ ≠ h ∧ w₁ ≠ u ∧ w₂ ≠ h ∧ w₂ ≠ u ∧
      ({h, u, w₁} : Finset V) ∈ G.edges ∧ ({h, u, w₂} : Finset V) ∈ G.edges ∧
      ¬ (G.degree w₁ = 2 ∧ IsKFlat G l 1 w₁) ∧
      ¬ (G.degree w₂ = 2 ∧ IsKFlat G l 1 w₂))
    (hwah : wa ≠ h) (hwau : wa ≠ u) (he₁ : ({h, u, wa} : Finset V) ∈ G.edges)
    (hdwa : G.degree wa = 2)
    {p₁ p₂ : Finset V} {w₂ : V} (hp : IsLink G wa h p₁ p₂ w₂)
    (hu_p2 : u ∈ p₂) (hu_not_p1 : u ∉ p₁) : False := by
  classical
  have hhu : h ≠ u := fun hEq ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) huL (hEq ▸ hh)
  have hw2_p1 : w₂ ∈ p₁ := (mem_inter.mp (hp.inter_eq ▸ mem_singleton_self w₂)).1
  have hw2_p2 : w₂ ∈ p₂ := (mem_inter.mp (hp.inter_eq ▸ mem_singleton_self w₂)).2
  have hw2h : w₂ ≠ h := fun hEq ↦ hp.notMem_left (hEq ▸ hw2_p1)
  have hw2u : w₂ ≠ u := fun hEq ↦ hu_not_p1 (hEq ▸ hw2_p1)
  have hw2_wa : w₂ ≠ wa := fun hEq ↦ hp.notMem_right (hEq ▸ hw2_p2)
  have hp2_eq : p₂ = {h, u, w₂} :=
    eq_triple_of_mem_edges hp.mem_edges_right hp.mem_right hu_p2 hw2_p2 hhu hw2h hw2u
  have he₂ : ({h, u, w₂} : Finset V) ∈ G.edges := hp2_eq ▸ hp.mem_edges_right
  rcases coneighbor_partner_props hl hn hh huL huR4 hnot_a hw2h hw2u he₂ with
    ⟨hw2_cases, _, _, hw2_h_uniq⟩
  have hwa_edges : ∀ g ∈ G.edges, wa ∈ g → g = {h, u, wa} ∨ g = p₁ :=
    degree_two_edges hdwa he₁ hp.mem_edges_left (by simp) hp.mem_left
      (fun hEq ↦ hp.notMem_left (hEq ▸ by simp))
  have hdw2_3 : G.degree w₂ = 3 := by
    rcases hw2_cases with hdw2 | ⟨h3, _⟩
    · exfalso
      have hw2_edges2 := degree_two_edges hdw2 he₂ hp.mem_edges_left (by simp) hw2_p1
        (fun hEq ↦ hp.notMem_left (hEq ▸ by simp))
      have hf_not : ({wa, w₂, h} : Finset V) ∉ G.edges := fun hfm ↦ by
        rcases hwa_edges _ hfm (by simp) with hEq | hEq
        · have hw2_in : w₂ ∈ ({h, u, wa} : Finset V) := hEq ▸ by simp
          simp [hw2h, hw2u, hw2_wa] at hw2_in
        · exact hp.notMem_left (hEq ▸ by simp)
      exact hf_not (mem_edges_of_two_inter_incident hsat hw2_wa.symm hwah hw2h
        (fun g hg hwag ↦ by
          rcases hwa_edges g hg hwag with rfl | rfl
          · exact two_le_card_inter (by simp) (by simp) (by simp) (by simp) hwah
          · exact two_le_card_inter hp.mem_left hw2_p1 (by simp) (by simp) hw2_wa.symm)
        (fun g hg hw2g ↦ by
          rcases hw2_edges2 g hg hw2g with rfl | rfl
          · exact two_le_card_inter (by simp) (by simp) (by simp) (by simp) hw2h
          · exact two_le_card_inter hp.mem_left hw2_p1 (by simp) (by simp) hw2_wa.symm))
    · exact h3
  have he3_not : ({u, w₂, wa} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases hwa_edges _ hm (by simp) with hEq | hEq
    · have hw2_in : w₂ ∈ ({h, u, wa} : Finset V) := hEq ▸ by simp
      simp [hw2h, hw2u, hw2_wa] at hw2_in
    · exact hu_not_p1 (hEq ▸ by simp)
  rcases exists_isLink_avoiding_of_two_inter_incident hsat hw2u.symm hwau.symm hw2_wa he3_not
      (fun g hg hwag ↦ by
        rcases hwa_edges g hg hwag with rfl | rfl
        · exact two_le_card_inter (by simp) (by simp) (by simp) (by simp) hwau.symm
        · exact two_le_card_inter hw2_p1 hp.mem_left (by simp) (by simp) hw2_wa) with
    ⟨g₁, g₂, w₃, hg, hwa_not_g1, hwa_not_g2⟩
  rcases unpack_uw2_link hsat hhu he₂ hw2_h_uniq hg with
    ⟨_, hh_not_g2, hw3_g1, hw3_g2, hw3h, hw3u, hw3_w2, _, he_w3⟩
  have hw3_wa : w₃ ≠ wa := fun hEq ↦ hwa_not_g1 (hEq ▸ hw3_g1)
  have hw3_flat2 : G.degree w₃ = 2 ∧ IsKFlat G l 1 w₃ := by
    by_contra hnot3
    exact hnot_b ⟨w₂, w₃, hw3_w2.symm, hw2h, hw2u, hw3h, hw3u, he₂, he_w3,
      fun ⟨hd2, _⟩ ↦ by omega, hnot3⟩
  have hw2_edges := degree_three_edges hdw2_3 he₂ hp.mem_edges_left hg.mem_edges_right
    (by simp) hw2_p1 hg.mem_right
    (fun hEq ↦ hp.notMem_left (hEq ▸ by simp))
    (fun hEq ↦ hh_not_g2 (hEq ▸ by simp))
    (fun hEq ↦ hwa_not_g2 (hEq ▸ hp.mem_left))
  have hw3_edges := degree_two_edges hw3_flat2.1 he_w3 hg.mem_edges_right
    (by simp) hw3_g2 (fun hEq ↦ hh_not_g2 (hEq ▸ by simp))
  have he4_card : #({wa, w₂, w₃} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [hw2_wa.symm, hw3_wa.symm]), card_pair hw3_w2.symm]
  have he4_not : ({wa, w₂, w₃} : Finset V) ∉ G.edges := fun hm ↦ by
    rcases hw3_edges _ hm (by simp) with hEq | hEq
    · have hwa_in : wa ∈ ({h, u, w₃} : Finset V) := hEq ▸ by simp
      simp [hwah, hwau, hw3_wa.symm] at hwa_in
    · exact hwa_not_g2 (hEq ▸ by simp)
  have hhu_in_single : ∀ {k : Finset V} {x : V}, k ∈ G.edges →
      x ∈ ({wa, w₂, w₃} : Finset V) → x ∈ k →
      (∀ w ∈ ({wa, w₂, w₃} : Finset V), w ≠ x → w ∉ k) → h ∈ k ∧ u ∈ k := by
    intro k x hk hxe hxk honly
    have hnot_p1 : k ≠ p₁ := fun hEq ↦ by
      subst hEq
      by_cases hxa : x = wa
      · exact honly w₂ (by simp) (hxa ▸ hw2_wa) hw2_p1
      · exact honly wa (by simp) (Ne.symm hxa) hp.mem_left
    have hnot_g2 : k ≠ g₂ := fun hEq ↦ by
      subst hEq
      by_cases hx2 : x = w₂
      · exact honly w₃ (by simp) (hx2 ▸ hw3_w2) hw3_g2
      · exact honly w₂ (by simp) (Ne.symm hx2) hg.mem_right
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl | rfl
    · rcases hwa_edges k hk hxk with rfl | rfl
      · exact ⟨by simp, by simp⟩
      · exact absurd rfl hnot_p1
    · rcases hw2_edges k hk hxk with rfl | rfl | rfl
      · exact ⟨by simp, by simp⟩
      · exact absurd rfl hnot_p1
      · exact absurd rfl hnot_g2
    · rcases hw3_edges k hk hxk with rfl | rfl
      · exact ⟨by simp, by simp⟩
      · exact absurd rfl hnot_g2
  rcases exists_isLink_of_card_three_notMem hsat he4_card he4_not with
    ⟨x, hxe, y, hye, k₁, k₂, r, hlk, honly1, honly2⟩
  rcases hhu_in_single hlk.mem_edges_left hxe hlk.mem_left honly1 with ⟨hhk1, huk1⟩
  rcases hhu_in_single hlk.mem_edges_right hye hlk.mem_right honly2 with ⟨hhk2, huk2⟩
  have hhr : h = r := mem_singleton.mp (hlk.inter_eq ▸ mem_inter.mpr ⟨hhk1, hhk2⟩)
  have hur : u = r := mem_singleton.mp (hlk.inter_eq ▸ mem_inter.mpr ⟨huk1, huk2⟩)
  exact hhu (hhr.trans hur.symm)

/-- For any `h ∈ nonLowVertices G l` and `u ∈ lowVertices G l \ bfR4' G l` with `G.degree u ≤ 8`
and `2 ≤ G.codegree {h, u}` in a `C_3^{(3)}`-saturated hypergraph (`9 ≤ l`, `l ^ 3 ≤ |V|`), either:
(a) some edge `{h, u, w} ∈ G.edges` has `4 ≤ G.degree w` or (`3 ≤ G.degree w` and `w` not
`1`-flat), or
(b) two distinct edges `{h, u, w₁}, {h, u, w₂} ∈ G.edges` avoid `1`-flat `2`-vertices at `w₁, w₂`.
-/
theorem coneighbors [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {h u : V} (hh : h ∈ nonLowVertices G l) (huL : u ∈ lowVertices G l)
    (huR4 : u ∉ bfR4' G l) (hu8 : G.degree u ≤ 8) (hcod : 2 ≤ G.codegree {h, u}) :
    (∃ w : V, w ≠ h ∧ w ≠ u ∧ ({h, u, w} : Finset V) ∈ G.edges ∧
      (4 ≤ G.degree w ∨ (3 ≤ G.degree w ∧ ¬ IsKFlat G l 1 w))) ∨
    (∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ w₁ ≠ h ∧ w₁ ≠ u ∧ w₂ ≠ h ∧ w₂ ≠ u ∧
      ({h, u, w₁} : Finset V) ∈ G.edges ∧ ({h, u, w₂} : Finset V) ∈ G.edges ∧
      ¬ (G.degree w₁ = 2 ∧ IsKFlat G l 1 w₁) ∧
      ¬ (G.degree w₂ = 2 ∧ IsKFlat G l 1 w₂)) := by
  classical
  by_contra hnot_ab
  rcases not_or.mp hnot_ab with ⟨hnot_a, hnot_b⟩
  have hhu : h ≠ u := fun hEq ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) huL (hEq ▸ hh)
  have huL8 : u ∈ lowVertices G l := mem_lowVertices_iff.mpr (Nat.lt_of_le_of_lt hu8 (by omega))
  have hcod_gt1 : 1 < #(G.edges.filter ({h, u} ⊆ ·)) := by
    rw [← codegree_def]; omega
  rcases one_lt_card.mp hcod_gt1 with ⟨e_a, he_a, e_b, he_b, hne_ab⟩
  rcases mem_filter.mp he_a with ⟨he_aG, hsub_a⟩
  rcases mem_filter.mp he_b with ⟨he_bG, hsub_b⟩
  rcases exists_third_of_mem_edges he_aG (hsub_a (by simp)) (hsub_a (by simp)) hhu with
    ⟨a₁, ha1h, ha1u, rfl⟩
  rcases exists_third_of_mem_edges he_bG (hsub_b (by simp)) (hsub_b (by simp)) hhu with
    ⟨a₂, ha2h, ha2u, rfl⟩
  have ha12 : a₁ ≠ a₂ := fun hEq ↦ hne_ab (by simp [hEq])
  have hex_w1 : ∃ w₁ w₀ : V, w₁ ≠ w₀ ∧ w₁ ≠ h ∧ w₁ ≠ u ∧ w₀ ≠ h ∧ w₀ ≠ u ∧
      ({h, u, w₁} : Finset V) ∈ G.edges ∧ ({h, u, w₀} : Finset V) ∈ G.edges ∧
      G.degree w₁ = 2 ∧ IsKFlat G l 1 w₁ := by
    by_cases hf1 : G.degree a₁ = 2 ∧ IsKFlat G l 1 a₁
    · exact ⟨a₁, a₂, ha12, ha1h, ha1u, ha2h, ha2u, he_aG, he_bG, hf1.1, hf1.2⟩
    · by_cases hf2 : G.degree a₂ = 2 ∧ IsKFlat G l 1 a₂
      · exact ⟨a₂, a₁, ha12.symm, ha2h, ha2u, ha1h, ha1u, he_bG, he_aG, hf2.1, hf2.2⟩
      · exact absurd ⟨a₁, a₂, ha12, ha1h, ha1u, ha2h, ha2u, he_aG, he_bG, hf1, hf2⟩ hnot_b
  rcases hex_w1 with ⟨w₁, w₀, hw10, hw1h, hw1u, hw0h, hw0u, he₁, he₀, hdw1, hfw1⟩
  rcases coneighbor_partner_props hl hn hh huL8 huR4 hnot_a hw1h hw1u he₁ with
    ⟨_, hw1NotR4, _, _⟩
  rcases coneighbor_partner_props hl hn hh huL huR4 hnot_a hw0h hw0u he₀ with
    ⟨_, _, _, hw0_h_uniq⟩
  rcases isGoodPair_iff.mp (isGoodPair_of_flatTwo_partner hh hw1h he₁ hdw1 hfw1 hw1NotR4) with
    ⟨f₁, f₂, c, hf⟩
  have he1_perm : ({w₁, h, u} : Finset V) ∈ G.edges := (triple_rot w₁ h u) ▸ he₁
  have hu_f12 := hf.mem_union_of_not_embeds hsat.not_embeds he1_perm
  by_cases hu_f2 : u ∈ f₂
  · by_cases hu_f1 : u ∈ f₁
    · -- Case 3 (`u ∈ f₁ ∩ f₂`): `c = u`, `f₂ = {h, u, w₂}`, insert `{u, w₂, w₁}`.
      have huc : u = c := mem_singleton.mp (hf.inter_eq ▸ mem_inter.mpr ⟨hu_f1, hu_f2⟩)
      rcases exists_third_of_mem_edges hf.mem_edges_right hf.mem_right hu_f2 hhu with
        ⟨w₂, hw2h, hw2u, hf2_eq⟩
      have he₂ : ({h, u, w₂} : Finset V) ∈ G.edges := hf2_eq ▸ hf.mem_edges_right
      have hw2_f2 : w₂ ∈ f₂ := hf2_eq ▸ by simp
      have hw2_w1 : w₂ ≠ w₁ := fun hEq ↦ hf.notMem_right (hEq ▸ hw2_f2)
      have hw2_not_f1 : w₂ ∉ f₁ := fun hm ↦
        hw2u ((mem_singleton.mp (hf.inter_eq ▸ mem_inter.mpr ⟨hm, hw2_f2⟩)).trans huc.symm)
      rcases coneighbor_partner_props hl hn hh huL huR4 hnot_a hw2h hw2u he₂ with
        ⟨_, _, _, hw2_h_uniq⟩
      have hw1_edges := degree_two_edges hdw1 he₁ hf.mem_edges_left (by simp) hf.mem_left
        (fun hEq ↦ hf.notMem_left (hEq ▸ by simp))
      have he3_not : ({u, w₂, w₁} : Finset V) ∉ G.edges := fun hm ↦ by
        rcases hw1_edges _ hm (by simp) with hEq | hEq
        · have hw2_in : w₂ ∈ ({h, u, w₁} : Finset V) := hEq ▸ by simp
          simp [hw2h, hw2u, hw2_w1] at hw2_in
        · exact hw2_not_f1 (hEq ▸ by simp)
      rcases exists_isLink_avoiding_of_two_inter_incident hsat hw2u.symm hw1u.symm hw2_w1 he3_not
          (fun g hg hw1g ↦ by
            rcases hw1_edges g hg hw1g with rfl | rfl
            · exact two_le_card_inter (by simp) (by simp) (by simp) (by simp) hw1u.symm
            · exact two_le_card_inter hu_f1 hf.mem_left (by simp) (by simp) hw1u.symm) with
        ⟨g₁, g₂, w₃, hg, _, _⟩
      rcases unpack_uw2_link hsat hhu he₂ hw2_h_uniq hg with
        ⟨hh_g1, hh_not_g2, _, hw3_g2, hw3h, hw3u, hw3_w2, _, he_w3⟩
      by_cases hw3_flat2 : G.degree w₃ = 2 ∧ IsKFlat G l 1 w₃
      · have hw3_not_f2 : w₃ ∉ f₂ := by rw [hf2_eq]; simp [hw3h, hw3u, hw3_w2]
        have hinter_gf : g₂ ∩ f₂ = {w₂} := by
          rw [hf2_eq]
          ext x
          simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hxg2, hx⟩ ↦ hx.elim (fun h1 ↦ absurd (h1 ▸ hxg2) hh_not_g2)
            (fun hx' ↦ hx'.elim (fun h2 ↦ absurd (h2 ▸ hxg2) hg.notMem_right) id),
            fun hEq ↦ ⟨hEq ▸ hg.mem_right, Or.inr (Or.inr hEq)⟩⟩
        have hlink_w3 : IsLink G w₃ h g₂ f₂ w₂ := isLink_iff.mpr
          ⟨hw3h, hg.mem_edges_right, hf.mem_edges_right, hw3_g2, hw3_not_f2,
            hf.mem_right, hh_not_g2, hinter_gf⟩
        exact false_of_flatTwo_link_u_mem_right hsat hl hn hh huL huR4 hnot_a hnot_b
          hw3h hw3u he_w3 hw3_flat2.1 hlink_w3 hu_f2 hg.notMem_right
      · by_cases hw2_flat2 : G.degree w₂ = 2 ∧ IsKFlat G l 1 w₂
        · have hlink_w2 : IsLink G w₂ h g₂ g₁ w₃ := isLink_iff.mpr
            ⟨hw2h, hg.mem_edges_right, hg.mem_edges_left, hg.mem_right, hg.notMem_left,
              hh_g1, hh_not_g2, by rw [inter_comm]; exact hg.inter_eq⟩
          exact false_of_flatTwo_link_u_mem_right hsat hl hn hh huL huR4 hnot_a hnot_b
            hw2h hw2u he₂ hw2_flat2.1 hlink_w2 hg.mem_left hg.notMem_right
        · exact hnot_b ⟨w₂, w₃, hw3_w2.symm, hw2h, hw2u, hw3h, hw3u, he₂, he_w3,
            hw2_flat2, hw3_flat2⟩
    · -- Case 2 (`u ∈ f₂ \ f₁`)
      exact false_of_flatTwo_link_u_mem_right hsat hl hn hh huL huR4 hnot_a hnot_b
        hw1h hw1u he₁ hdw1 hf hu_f2 hu_f1
  · -- Case 1 (`u ∈ f₁ \ f₂`): `(f₁, f₂)` is a `u, h`-link, forcing `w₀ ∈ f₁ ∪ f₂`.
    have hu_f1 : u ∈ f₁ := by
      rcases mem_union.mp hu_f12 with h1 | h2
      · exact h1
      · exact absurd h2 hu_f2
    have hlink_uh : IsLink G u h f₁ f₂ c := isLink_iff.mpr
      ⟨hhu.symm, hf.mem_edges_left, hf.mem_edges_right, hu_f1, hu_f2,
        hf.mem_right, hf.notMem_left, hf.inter_eq⟩
    have he0_perm : ({u, h, w₀} : Finset V) ∈ G.edges := (triple_swap₁₂ h u w₀) ▸ he₀
    have hw0_f12 := hlink_uh.mem_union_of_not_embeds hsat.not_embeds he0_perm
    have hw0_not_f2 : w₀ ∉ f₂ := fun hw0f2 ↦
      hu_f2 ((hw0_h_uniq f₂ hf.mem_edges_right hf.mem_right hw0f2) ▸ by simp)
    have hw0_f1 : w₀ ∈ f₁ := by
      rcases mem_union.mp hw0_f12 with h1 | h2
      · exact h1
      · exact absurd h2 hw0_not_f2
    have hc1 : c ∈ f₁ := (mem_inter.mp (hf.inter_eq ▸ mem_singleton_self c)).1
    have hc2 : c ∈ f₂ := (mem_inter.mp (hf.inter_eq ▸ mem_singleton_self c)).2
    have hw0c : w₀ ≠ c := fun hEq ↦ hw0_not_f2 (hEq ▸ hc2)
    have hcw1 : c ≠ w₁ := fun hEq ↦ hf.notMem_right (hEq ▸ hc2)
    have hcu : c ≠ u := fun hEq ↦ hu_f2 (hEq ▸ hc2)
    have hf1_eq : f₁ = {w₁, u, c} :=
      eq_triple_of_mem_edges hf.mem_edges_left hf.mem_left hu_f1 hc1 hw1u hcw1 hcu
    have hw0_in : w₀ ∈ ({w₁, u, c} : Finset V) := hf1_eq ▸ hw0_f1
    simp only [mem_insert, mem_singleton] at hw0_in
    rcases hw0_in with rfl | rfl | rfl
    · exact hw10 rfl
    · exact hw0u rfl
    · exact hw0c rfl

end EarlyGarbageBounds

end Papers.arxiv_2202_07149

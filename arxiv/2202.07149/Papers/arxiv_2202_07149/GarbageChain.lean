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

public import Papers.arxiv_2202_07149.Helpfulness

/-!
# `j`-Far Neighbors, Garbage Sets `R₈`–`R₁₀`, Inclusion Chain, and Hub Membership

Defines `j`-far neighbors (`IsJFarNeighbor`, `jFarNeighbors`), garbage sets
`garbageR8`–`garbageR10`,
`bfR8`–`bfR10`, `bfR8'`, `bfR9'`, and `bfR`, proves the full monotone inclusion chain across
`R₁`–`R₁₀`, neighbor-exclusion lemmas across `expandGarbage`, and the hub-membership criterion
`mem_hubSet_of_notMem_garbageR1`.

## Main declarations

- `Papers.arxiv_2202_07149.IsJFarNeighbor`, `jFarNeighbors`, `garbageR8`, `bfR8`, `bfR8'`,
  `garbageR9`, `bfR9`, `bfR9'`, `garbageR10`, `bfR10`, `bfR`
- `Papers.arxiv_2202_07149.notMem_of_adj_notMem_expandGarbage`, `notMem_bfR1_of_adj_notMem_bfR1'`,
  `mem_hubSet_of_notMem_garbageR1`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 6 (lines 816–824, 1019–1021, 1396–1406): `IsJFarNeighbor`, `jFarNeighbors`,
  `garbageR8`..`garbageR10`, `bfR8`..`bfR10`, `bfR8'`, `bfR9'`, `bfR`.
- Section 4: `mem_hubSet_of_notMem_garbageR1`.

## Formalization Notes

In line 1446, a transitional remark writes `\mathbf{R} = \mathbf{R}_{10}` after line 1406
already defined `\mathbf{R} = \mathbf{R}_{10} \cup (L \cap N(L_8 \cap \mathbf{R}_{10}))`;
both Lemma 6.14 and Lemma 6.15
use the expanded definition from line 1406 (`bfR`).
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. `j`-Far Neighbors, Garbage Sets `R₈`–`R₁₀`, Inclusion Chain, and Hub Membership -/

section GarbageEightToTenAndHubs

variable {V : Type*}

/-- A vertex `u` is a **`j`-far neighbor** of `v` if `G.degree u ≤ j`, `u ∈ N(v)`, every edge
containing `u` either contains `v` or has `(e \ {u}) ∩ N(v) = ∅`, and every edge `e` containing
`u` and avoiding `v` has `G.degree w ≤ j` for all `w ∈ e`. -/
def IsJFarNeighbor [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (j : ℕ) (v u : V) :
    Prop :=
  G.degree u ≤ j ∧ u ∈ openNhbd G {v} ∧
    (∀ e ∈ G.edges, u ∈ e → v ∈ e ∨ Disjoint (e.erase u) (openNhbd G {v})) ∧
    (∀ e ∈ G.edges, u ∈ e → v ∉ e → ∀ w ∈ e, G.degree w ≤ j)

/-- Definitional unfolding of `IsJFarNeighbor G j v u`. -/
lemma isJFarNeighbor_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (j : ℕ)
    (v u : V) :
    IsJFarNeighbor G j v u =
      (G.degree u ≤ j ∧ u ∈ openNhbd G {v} ∧
        (∀ e ∈ G.edges, u ∈ e → v ∈ e ∨ Disjoint (e.erase u) (openNhbd G {v})) ∧
        (∀ e ∈ G.edges, u ∈ e → v ∉ e → ∀ w ∈ e, G.degree w ≤ j)) := by
  rfl

/-- Logical characterization of `IsJFarNeighbor G j v u`. -/
@[simp, grind =] lemma isJFarNeighbor_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {j : ℕ} {v u : V} :
    IsJFarNeighbor G j v u ↔
      G.degree u ≤ j ∧ u ∈ openNhbd G {v} ∧
        (∀ e ∈ G.edges, u ∈ e → v ∈ e ∨ Disjoint (e.erase u) (openNhbd G {v})) ∧
        (∀ e ∈ G.edges, u ∈ e → v ∉ e → ∀ w ∈ e, G.degree w ≤ j) :=
  Iff.rfl

/-- The finset of all `j`-far neighbors of `v` in `G`. -/
noncomputable def jFarNeighbors [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (j : ℕ)
    (v : V) : Finset V := by
  classical
  exact univ.filter fun u ↦ IsJFarNeighbor G j v u

/-- Definitional unfolding of `jFarNeighbors G j v`. -/
lemma jFarNeighbors_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (j : ℕ) (v : V) :
    jFarNeighbors G j v = by
      classical
      exact univ.filter fun u ↦ IsJFarNeighbor G j v u := by
  rfl

/-- Membership characterization for `jFarNeighbors G j v`. -/
@[simp, grind =] lemma mem_jFarNeighbors_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {j : ℕ} {v u : V} :
    u ∈ jFarNeighbors G j v ↔ IsJFarNeighbor G j v u := by
  classical rw [jFarNeighbors_def, mem_filter]; simp

/-- Garbage set `R₈`: vertices `u ∈ L \ 𝐑₇'` that are `l`-far neighbors of some vertex in `H`. -/
noncomputable def garbageR8 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (lowVertices G l \ bfR7' G l).filter fun u ↦
    ∃ h ∈ highVertices G l, IsJFarNeighbor G l h u

/-- Definitional unfolding of `garbageR8 G l`. -/
lemma garbageR8_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR8 G l = by
      classical
      exact (lowVertices G l \ bfR7' G l).filter fun u ↦
        ∃ h ∈ highVertices G l, IsJFarNeighbor G l h u := by
  rfl

/-- Membership characterization for `garbageR8 G l`. -/
@[simp, grind =] lemma mem_garbageR8_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR8 G l ↔
      u ∈ lowVertices G l ∧ u ∉ bfR7' G l ∧ ∃ h ∈ highVertices G l, IsJFarNeighbor G l h u := by
  classical rw [garbageR8_def, mem_filter, mem_sdiff, and_assoc]

/-- Cumulative garbage set `𝐑₈ = R₈ ∪ 𝐑₇'`. -/
noncomputable def bfR8 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR8 G l ∪ bfR7' G l

/-- Definitional unfolding of `bfR8 G l`. -/
lemma bfR8_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR8 G l = garbageR8 G l ∪ bfR7' G l := by rfl

/-- Membership characterization for `bfR8 G l`. -/
@[simp, grind =] lemma mem_bfR8_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR8 G l ↔ v ∈ garbageR8 G l ∨ v ∈ bfR7' G l := by
  rw [bfR8_def, mem_union]

/-- Expanded garbage set `𝐑₈' = expandGarbage l 𝐑₈`. -/
noncomputable def bfR8' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR8 G l)

/-- Definitional unfolding of `bfR8' G l`. -/
lemma bfR8'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR8' G l = expandGarbage G l (bfR8 G l) := by rfl

/-- Garbage set `R₉`: `1`-flat `2`-vertices `u ∈ L \ 𝐑₈'` that are double neighbors with an
unsupported `5`-vertex not in `𝐑₈'`. -/
noncomputable def garbageR9 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (lowVertices G l \ bfR8' G l).filter fun u ↦
    G.degree u = 2 ∧ IsKFlat G l 1 u ∧
      ∃ w ∈ lowVertices G l \ bfR8' G l,
        w ≠ u ∧ G.degree w = 5 ∧ IsUnsupported G l w ∧ 2 ≤ G.codegree {u, w}

/-- Definitional unfolding of `garbageR9 G l`. -/
lemma garbageR9_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR9 G l = by
      classical
      exact (lowVertices G l \ bfR8' G l).filter fun u ↦
        G.degree u = 2 ∧ IsKFlat G l 1 u ∧
          ∃ w ∈ lowVertices G l \ bfR8' G l,
            w ≠ u ∧ G.degree w = 5 ∧ IsUnsupported G l w ∧ 2 ≤ G.codegree {u, w} := by
  rfl

/-- Membership characterization for `garbageR9 G l`. -/
@[simp, grind =] lemma mem_garbageR9_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR9 G l ↔
      u ∈ lowVertices G l ∧ u ∉ bfR8' G l ∧ G.degree u = 2 ∧ IsKFlat G l 1 u ∧
        ∃ w : V, w ∈ lowVertices G l ∧ w ∉ bfR8' G l ∧
          w ≠ u ∧ G.degree w = 5 ∧ IsUnsupported G l w ∧ 2 ≤ G.codegree {u, w} := by
  classical
  rw [garbageR9_def, mem_filter, mem_sdiff]
  simp only [mem_sdiff, and_assoc]

/-- Cumulative garbage set `𝐑₉ = R₉ ∪ 𝐑₈'`. -/
noncomputable def bfR9 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR9 G l ∪ bfR8' G l

/-- Definitional unfolding of `bfR9 G l`. -/
lemma bfR9_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR9 G l = garbageR9 G l ∪ bfR8' G l := by rfl

/-- Membership characterization for `bfR9 G l`. -/
@[simp, grind =] lemma mem_bfR9_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR9 G l ↔ v ∈ garbageR9 G l ∨ v ∈ bfR8' G l := by
  rw [bfR9_def, mem_union]

/-- Expanded garbage set `𝐑₉' = expandGarbage l 𝐑₉`. -/
noncomputable def bfR9' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR9 G l)

/-- Definitional unfolding of `bfR9' G l`. -/
lemma bfR9'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR9' G l = expandGarbage G l (bfR9 G l) := by rfl

/-- Garbage set `R₁₀`: `1`-flat `2`-vertices `t` lying in a low edge `{u, v, t}` where `u, v, t`
are pairwise distinct outside `𝐑₉'`, `u` is a `1`-flat unsupported `4`- or `5`-vertex, `v` is not
helpful, and `t` and `u` are adjacent to distinct high vertices `h₁ ≠ h₂`. -/
noncomputable def garbageR10 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (lowVertices G l \ bfR9' G l).filter fun t ↦
    G.degree t = 2 ∧ IsKFlat G l 1 t ∧
      ∃ u ∈ lowVertices G l \ bfR9' G l, ∃ v ∈ lowVertices G l \ bfR9' G l,
        u ≠ v ∧ u ≠ t ∧ v ≠ t ∧ ({u, v, t} : Finset V) ∈ G.edges ∧
        (G.degree u = 4 ∨ G.degree u = 5) ∧ IsKFlat G l 1 u ∧ IsUnsupported G l u ∧
        ¬ IsHelpful G l v ∧
        ∃ h₁ ∈ highVertices G l, ∃ h₂ ∈ highVertices G l,
          h₁ ≠ h₂ ∧ h₁ ∈ openNhbd G {t} ∧ h₂ ∈ openNhbd G {u}

/-- Definitional unfolding of `garbageR10 G l`. -/
lemma garbageR10_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR10 G l = by
      classical
      exact (lowVertices G l \ bfR9' G l).filter fun t ↦
        G.degree t = 2 ∧ IsKFlat G l 1 t ∧
          ∃ u ∈ lowVertices G l \ bfR9' G l, ∃ v ∈ lowVertices G l \ bfR9' G l,
            u ≠ v ∧ u ≠ t ∧ v ≠ t ∧ ({u, v, t} : Finset V) ∈ G.edges ∧
            (G.degree u = 4 ∨ G.degree u = 5) ∧ IsKFlat G l 1 u ∧ IsUnsupported G l u ∧
            ¬ IsHelpful G l v ∧
            ∃ h₁ ∈ highVertices G l, ∃ h₂ ∈ highVertices G l,
              h₁ ≠ h₂ ∧ h₁ ∈ openNhbd G {t} ∧ h₂ ∈ openNhbd G {u} := by
  rfl

/-- Membership characterization for `garbageR10 G l`. -/
@[simp, grind =] lemma mem_garbageR10_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {t : V} :
    t ∈ garbageR10 G l ↔
      t ∈ lowVertices G l ∧ t ∉ bfR9' G l ∧ G.degree t = 2 ∧ IsKFlat G l 1 t ∧
        ∃ u : V, u ∈ lowVertices G l ∧ u ∉ bfR9' G l ∧
          ∃ v : V, v ∈ lowVertices G l ∧ v ∉ bfR9' G l ∧
            u ≠ v ∧ u ≠ t ∧ v ≠ t ∧ ({u, v, t} : Finset V) ∈ G.edges ∧
            (G.degree u = 4 ∨ G.degree u = 5) ∧ IsKFlat G l 1 u ∧ IsUnsupported G l u ∧
            ¬ IsHelpful G l v ∧
            ∃ h₁ ∈ highVertices G l, ∃ h₂ ∈ highVertices G l,
              h₁ ≠ h₂ ∧ h₁ ∈ openNhbd G {t} ∧ h₂ ∈ openNhbd G {u} := by
  classical
  rw [garbageR10_def, mem_filter, mem_sdiff]
  simp only [mem_sdiff, and_assoc]

/-- Cumulative garbage set `𝐑₁₀ = R₁₀ ∪ 𝐑₉'`. -/
noncomputable def bfR10 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR10 G l ∪ bfR9' G l

/-- Definitional unfolding of `bfR10 G l`. -/
lemma bfR10_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR10 G l = garbageR10 G l ∪ bfR9' G l := by rfl

/-- Membership characterization for `bfR10 G l`. -/
@[simp, grind =] lemma mem_bfR10_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR10 G l ↔ v ∈ garbageR10 G l ∨ v ∈ bfR9' G l := by
  rw [bfR10_def, mem_union]

/-- Final expanded garbage set `𝐑 = expandGarbage l 𝐑₁₀`. -/
noncomputable def bfR [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR10 G l)

/-- Definitional unfolding of `bfR G l`. -/
lemma bfR_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR G l = expandGarbage G l (bfR10 G l) := by rfl

variable [Fintype V] [DecidableEq V]

/-- `R₁ ⊆ 𝐑₁`. -/
lemma garbageR1_subset_bfR1 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR1 G l ⊆ bfR1 G l := by rw [bfR1_def]

/-- Whenever `9 ≤ l`, `𝐑₁ ⊆ 𝐑₁'`. -/
lemma bfR1_subset_bfR1' (G : UniformHypergraph 3 V) {l : ℕ} (hl : 9 ≤ l) :
    bfR1 G l ⊆ bfR1' G l := by
  rw [bfR1'_eq_expandGarbage G hl]
  exact subset_expandGarbage G l _

/-- `R₂ ⊆ 𝐑₂`. -/
lemma garbageR2_subset_bfR2 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR2 G l ⊆ bfR2 G l := by rw [bfR2_def]; exact subset_union_left

/-- `𝐑₁' ⊆ 𝐑₂`. -/
lemma bfR1'_subset_bfR2 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR1' G l ⊆ bfR2 G l := by rw [bfR2_def]; exact subset_union_right

/-- `𝐑₂ ⊆ 𝐑₂'`. -/
lemma bfR2_subset_bfR2' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR2 G l ⊆ bfR2' G l := by rw [bfR2'_def]; exact subset_expandGarbage G l _

/-- `R₃ ⊆ 𝐑₃`. -/
lemma garbageR3_subset_bfR3 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR3 G l ⊆ bfR3 G l := by rw [bfR3_def]; exact subset_union_left

/-- `𝐑₂' ⊆ 𝐑₃`. -/
lemma bfR2'_subset_bfR3 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR2' G l ⊆ bfR3 G l := by rw [bfR3_def]; exact subset_union_right

/-- `𝐑₃ ⊆ 𝐑₃'`. -/
lemma bfR3_subset_bfR3' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR3 G l ⊆ bfR3' G l := by rw [bfR3'_def]; exact subset_expandGarbage G l _

/-- `R₄ ⊆ 𝐑₄`. -/
lemma garbageR4_subset_bfR4 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR4 G l ⊆ bfR4 G l := by rw [bfR4_def]; exact subset_union_left

/-- `𝐑₃' ⊆ 𝐑₄`. -/
lemma bfR3'_subset_bfR4 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR3' G l ⊆ bfR4 G l := by rw [bfR4_def]; exact subset_union_right

/-- `𝐑₄ ⊆ 𝐑₄'`. -/
lemma bfR4_subset_bfR4' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4 G l ⊆ bfR4' G l := by rw [bfR4'_def]; exact subset_expandGarbage G l _

/-- `R₅ ⊆ 𝐑₅`. -/
lemma garbageR5_subset_bfR5 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR5 G l ⊆ bfR5 G l := by rw [bfR5_def]; exact subset_union_left

/-- `𝐑₄' ⊆ 𝐑₅`. -/
lemma bfR4'_subset_bfR5 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4' G l ⊆ bfR5 G l := by rw [bfR5_def]; exact subset_union_right

/-- `𝐑₅ ⊆ 𝐑₅'`. -/
lemma bfR5_subset_bfR5' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR5 G l ⊆ bfR5' G l := by rw [bfR5'_def]; exact subset_expandGarbage G l _

/-- `R₆ ⊆ 𝐑₆`. -/
lemma garbageR6_subset_bfR6 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR6 G l ⊆ bfR6 G l := by rw [bfR6_def]; exact subset_union_left

/-- `𝐑₅' ⊆ 𝐑₆`. -/
lemma bfR5'_subset_bfR6 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR5' G l ⊆ bfR6 G l := by rw [bfR6_def]; exact subset_union_right

/-- `𝐑₆ ⊆ 𝐑₆'`. -/
lemma bfR6_subset_bfR6' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR6 G l ⊆ bfR6' G l := by rw [bfR6'_def]; exact subset_expandGarbage G l _

/-- `R₇ ⊆ 𝐑₇`. -/
lemma garbageR7_subset_bfR7 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR7 G l ⊆ bfR7 G l := by rw [bfR7_def]; exact subset_union_left

/-- `𝐑₆' ⊆ 𝐑₇`. -/
lemma bfR6'_subset_bfR7 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR6' G l ⊆ bfR7 G l := by rw [bfR7_def]; exact subset_union_right

/-- `𝐑₇ ⊆ 𝐑₇'`. -/
lemma bfR7_subset_bfR7' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR7 G l ⊆ bfR7' G l := by rw [bfR7'_def]; exact subset_expandGarbage G l _

/-- `R₈ ⊆ 𝐑₈`. -/
lemma garbageR8_subset_bfR8 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR8 G l ⊆ bfR8 G l := by rw [bfR8_def]; exact subset_union_left

/-- `𝐑₇' ⊆ 𝐑₈`. -/
lemma bfR7'_subset_bfR8 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR7' G l ⊆ bfR8 G l := by rw [bfR8_def]; exact subset_union_right

/-- `𝐑₈ ⊆ 𝐑₈'`. -/
lemma bfR8_subset_bfR8' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR8 G l ⊆ bfR8' G l := by rw [bfR8'_def]; exact subset_expandGarbage G l _

/-- `R₉ ⊆ 𝐑₉`. -/
lemma garbageR9_subset_bfR9 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR9 G l ⊆ bfR9 G l := by rw [bfR9_def]; exact subset_union_left

/-- `𝐑₈' ⊆ 𝐑₉`. -/
lemma bfR8'_subset_bfR9 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR8' G l ⊆ bfR9 G l := by rw [bfR9_def]; exact subset_union_right

/-- `𝐑₉ ⊆ 𝐑₉'`. -/
lemma bfR9_subset_bfR9' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR9 G l ⊆ bfR9' G l := by rw [bfR9'_def]; exact subset_expandGarbage G l _

/-- `R₁₀ ⊆ 𝐑₁₀`. -/
lemma garbageR10_subset_bfR10 (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR10 G l ⊆ bfR10 G l := by rw [bfR10_def]; exact subset_union_left

/-- `𝐑₉' ⊆ 𝐑₁₀`. -/
lemma bfR9'_subset_bfR10 (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR9' G l ⊆ bfR10 G l := by rw [bfR10_def]; exact subset_union_right

/-- `𝐑₁₀ ⊆ 𝐑`. -/
lemma bfR10_subset_bfR (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR10 G l ⊆ bfR G l := by rw [bfR_def]; exact subset_expandGarbage G l _

/-- Monotonicity step `𝐑₁' ⊆ 𝐑₂'`. -/
lemma bfR1'_subset_bfR2' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR1' G l ⊆ bfR2' G l := (bfR1'_subset_bfR2 G l).trans (bfR2_subset_bfR2' G l)

/-- Monotonicity step `𝐑₂' ⊆ 𝐑₃'`. -/
lemma bfR2'_subset_bfR3' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR2' G l ⊆ bfR3' G l := (bfR2'_subset_bfR3 G l).trans (bfR3_subset_bfR3' G l)

/-- Monotonicity step `𝐑₃' ⊆ 𝐑₄'`. -/
lemma bfR3'_subset_bfR4' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR3' G l ⊆ bfR4' G l := (bfR3'_subset_bfR4 G l).trans (bfR4_subset_bfR4' G l)

/-- Monotonicity step `𝐑₄' ⊆ 𝐑₅'`. -/
lemma bfR4'_subset_bfR5' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4' G l ⊆ bfR5' G l := (bfR4'_subset_bfR5 G l).trans (bfR5_subset_bfR5' G l)

/-- Monotonicity step `𝐑₅' ⊆ 𝐑₆'`. -/
lemma bfR5'_subset_bfR6' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR5' G l ⊆ bfR6' G l := (bfR5'_subset_bfR6 G l).trans (bfR6_subset_bfR6' G l)

/-- Monotonicity step `𝐑₆' ⊆ 𝐑₇'`. -/
lemma bfR6'_subset_bfR7' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR6' G l ⊆ bfR7' G l := (bfR6'_subset_bfR7 G l).trans (bfR7_subset_bfR7' G l)

/-- Monotonicity step `𝐑₇' ⊆ 𝐑₈'`. -/
lemma bfR7'_subset_bfR8' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR7' G l ⊆ bfR8' G l := (bfR7'_subset_bfR8 G l).trans (bfR8_subset_bfR8' G l)

/-- Monotonicity step `𝐑₈' ⊆ 𝐑₉'`. -/
lemma bfR8'_subset_bfR9' (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR8' G l ⊆ bfR9' G l := (bfR8'_subset_bfR9 G l).trans (bfR9_subset_bfR9' G l)

/-- Monotonicity step `𝐑₉' ⊆ 𝐑`. -/
lemma bfR9'_subset_bfR (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR9' G l ⊆ bfR G l := (bfR9'_subset_bfR10 G l).trans (bfR10_subset_bfR G l)

/-- Neighbor exclusion across any garbage expansion: if `u ∈ L \ expandGarbage l X`, then no
degree-`≤ 8` neighbor of `u` lies in `X`. -/
lemma notMem_of_adj_notMem_expandGarbage {G : UniformHypergraph 3 V} {l : ℕ} {X : Finset V}
    {u w : V} (huL : u ∈ lowVertices G l) (hu : u ∉ expandGarbage G l X)
    (hw8 : G.degree w ≤ 8) (hadj : w ∈ openNhbd G {u}) : w ∉ X := fun hwX ↦
  hu (mem_expandGarbage_of_adj huL (mem_degAtMost_iff.mpr hw8) hwX hadj)

/-- Neighbor exclusion across `𝐑₁'`: if `u ∈ L \ 𝐑₁'`, then no neighbor of `u` lies in `𝐑₁`. -/
lemma notMem_bfR1_of_adj_notMem_bfR1' {G : UniformHypergraph 3 V} {l : ℕ} {u w : V}
    (huL : u ∈ lowVertices G l) (hu : u ∉ bfR1' G l) (hadj : w ∈ openNhbd G {u}) :
    w ∉ bfR1 G l := by
  intro hw
  rcases mem_openNhbd_singleton_iff.mp hadj with ⟨_, e, he, hwe, hue⟩
  exact hu (mem_bfR1'_iff.mpr ⟨huL, mem_closedNhbd_iff.mpr
    (Or.inr ⟨e, he, hue, w, mem_inter.mpr ⟨hwe, hw⟩⟩)⟩)

/-- **Hub-membership lemma**: if `hubSet G l` is a good hub set, `9 ≤ l`, `l ^ 3 ≤ |V|`,
`G.degree z ≤ 8`, `z ∉ garbageR1 G l`, and `N(z) \ {h} ⊆ L`, then `h ∈ hubSet G l`. -/
theorem mem_hubSet_of_notMem_garbageR1 {G : UniformHypergraph 3 V} {l : ℕ}
    (hhub : IsGoodHubSet G l (hubSet G l)) (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {z h : V} (hz8 : G.degree z ≤ 8) (hzR1 : z ∉ garbageR1 G l)
    (hother : openNhbd G {z} \ {h} ⊆ lowVertices G l) :
    h ∈ hubSet G l := by
  have hHsubM : highVertices G l ⊆ nonLowVertices G l :=
    highVertices_subset_nonLowVertices G (by omega) hn
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hzNotH : z ∉ highVertices G l := fun hzH ↦ by
    have hzM := mem_nonLowVertices_iff.mp (hHsubM hzH)
    omega
  have hcardH : #(openNhbd G {z} ∩ highVertices G l) ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb ↦ ?_
    rcases mem_inter.mp ha with ⟨haN, haH⟩
    rcases mem_inter.mp hb with ⟨hbN, hbH⟩
    have hah : a = h := by
      by_contra hne
      have haL := hother (mem_sdiff.mpr ⟨haN, by simp [hne]⟩)
      exact disjoint_left.mp hdisj haL (hHsubM haH)
    have hbh : b = h := by
      by_contra hne
      have hbL := hother (mem_sdiff.mpr ⟨hbN, by simp [hne]⟩)
      exact disjoint_left.mp hdisj hbL (hHsubM hbH)
    exact hah.trans hbh.symm
  have hzS : z ∈ singleHighComplement G l := mem_singleHighComplement_iff.mpr ⟨hzNotH, hcardH⟩
  have hzNhbd : z ∈ openNhbd G (hubSet G l) := by
    by_contra hnot
    exact hzR1 (mem_garbageR1_iff.mpr ⟨hz8, hzS, hnot⟩)
  rcases mem_openNhbd_iff.mp hzNhbd with ⟨hzNotHub, e, he, hze, a, ha⟩
  rcases mem_inter.mp ha with ⟨hae, haHub⟩
  have haH : a ∈ highVertices G l := (isGoodHubSet_iff.mp hhub).2.2.1 haHub
  have haz : a ≠ z := fun hEq ↦ hzNotHub (hEq ▸ haHub)
  have haN : a ∈ openNhbd G {z} := mem_openNhbd_singleton_iff.mpr ⟨haz, e, he, hae, hze⟩
  have hah : a = h := by
    by_contra hne
    have haL := hother (mem_sdiff.mpr ⟨haN, by simp [hne]⟩)
    exact disjoint_left.mp hdisj haL (hHsubM haH)
  exact hah ▸ haHub

end GarbageEightToTenAndHubs

end Papers.arxiv_2202_07149

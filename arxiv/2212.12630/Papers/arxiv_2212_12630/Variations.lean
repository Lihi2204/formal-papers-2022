module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, "Study of Exoo's lower bound
for Ramsey number R(5,5)", arXiv:2212.12630 (2022), https://arxiv.org/abs/2212.12630. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_12630.Defs

import Papers.arxiv_2212_12630.BlueCyclic
import Papers.arxiv_2212_12630.BlueExoo
import Papers.arxiv_2212_12630.CyclicStructure
import Papers.arxiv_2212_12630.RedCheck

/-!
# Further Investigations: Monochromatic $K_5$'s on 43 Vertices

This module formalizes Section 6 of `arXiv:2212.12630`, classifying all monochromatic 5-cliques on
`ZMod 43` when vertex `0` is retained after Exoo's 16 colour changes (`exoo43Red`, `exoo43Blue`),
as well as when the edge `s(21, 22)` is additionally recoloured from red to blue
(`exoo43Flip2122Red`, `exoo43Flip2122Blue`).

## Main declarations

- **Monochromatic $K_5$'s in `exoo43Red` and `exoo43Blue`**:
  - `Papers.«arxiv-2212.12630».exoo43RedK5s`,
    `Papers.«arxiv-2212.12630».exoo43Red_isNClique_five_iff`,
    `Papers.«arxiv-2212.12630».exoo43Red_cliqueFinset_five`, and
    `Papers.«arxiv-2212.12630».card_exoo43Red_cliqueFinset_five`: the 4 red 5-cliques on `ZMod 43`
    remaining after the 16 colour changes without deleting vertex `0`.
  - `Papers.«arxiv-2212.12630».exoo43BlueK5s`,
    `Papers.«arxiv-2212.12630».exoo43Blue_isNClique_five_iff`,
    `Papers.«arxiv-2212.12630».exoo43Blue_cliqueFinset_five`, and
    `Papers.«arxiv-2212.12630».card_exoo43Blue_cliqueFinset_five`: the 9 blue 5-cliques on `ZMod 43`
    after the 16 colour changes without deleting vertex `0`.
  - `Papers.«arxiv-2212.12630».card_monochromatic_k5_exoo43`: there are `4 + 9 = 13` monochromatic
    5-cliques in `(exoo43Red, exoo43Blue)`.
- **Additional flip of `s(21, 22)` from red to blue**:
  - `Papers.«arxiv-2212.12630».exoo43Flip2122Red`, `Papers.«arxiv-2212.12630».exoo43Flip2122Blue`,
    `Papers.«arxiv-2212.12630».exoo43Flip2122Red_adj_iff`,
    `Papers.«arxiv-2212.12630».exoo43Flip2122Blue_adj_iff`,
    `Papers.«arxiv-2212.12630».exoo43Flip2122Blue_eq_compl`,
    `Papers.«arxiv-2212.12630».exoo43Flip2122Red_eq_compl`, and
    `Papers.«arxiv-2212.12630».exoo43Blue_le_exoo43Flip2122Blue`.
  - `Papers.«arxiv-2212.12630».exoo43Flip2122Red_isNClique_five_iff`,
    `Papers.«arxiv-2212.12630».exoo43Flip2122Red_cliqueFinset_five`, and
    `Papers.«arxiv-2212.12630».card_exoo43Flip2122Red_cliqueFinset_five`: `{0, 1, 2, 22, 23}` is the
    unique red 5-clique in `exoo43Flip2122Red`.
  - `Papers.«arxiv-2212.12630».exoo43Flip2122BlueK5s`,
    `Papers.«arxiv-2212.12630».exoo43Flip2122Blue_isNClique_five_iff`,
    `Papers.«arxiv-2212.12630».exoo43Flip2122Blue_cliqueFinset_five`,
    `Papers.«arxiv-2212.12630».card_exoo43Flip2122Blue_cliqueFinset_five`,
    `Papers.«arxiv-2212.12630».card_exoo43Flip2122Blue_cliqueFinset_five_ne_eight`,
    `Papers.«arxiv-2212.12630».nine_le_card_exoo43Flip2122Blue_cliqueFinset_five`,
    `Papers.«arxiv-2212.12630».isNClique_exoo43Flip2122Blue_extra`, and
    `Papers.«arxiv-2212.12630».card_monochromatic_k5_exoo43Flip2122`: `exoo43Flip2122Blue` has 11
    blue 5-cliques (12 monochromatic 5-cliques in total).

## Source correspondence

Corresponds to Section 6 of `main.tex` (lines 1099–1182):
- Example 6.1 (lines 1109–1164): `exoo43RedK5s`, `exoo43Red_isNClique_five_iff`,
  `exoo43Red_cliqueFinset_five`, `card_exoo43Red_cliqueFinset_five`, `exoo43BlueK5s`,
  `exoo43Blue_isNClique_five_iff`, `exoo43Blue_cliqueFinset_five`,
  `card_exoo43Blue_cliqueFinset_five`, `card_monochromatic_k5_exoo43`.
- Example 6.2 (lines 1166–1167): `exoo43Flip2122Red`, `exoo43Flip2122Blue`,
  `exoo43Flip2122Red_isNClique_five_iff`, `exoo43Flip2122Red_cliqueFinset_five`,
  `card_exoo43Flip2122Red_cliqueFinset_five`, `exoo43Flip2122BlueK5s`,
  `exoo43Flip2122Blue_isNClique_five_iff`, `exoo43Flip2122Blue_cliqueFinset_five`,
  `card_exoo43Flip2122Blue_cliqueFinset_five`,
  `card_exoo43Flip2122Blue_cliqueFinset_five_ne_eight`,
  `nine_le_card_exoo43Flip2122Blue_cliqueFinset_five`, `isNClique_exoo43Flip2122Blue_extra`,
  `card_monochromatic_k5_exoo43Flip2122`.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### 1. Monochromatic $K_5$'s in `Exoo(43)` Without Deleting Vertex `0` -/

section Exoo43Cliques

private lemma isNClique_five_of_adj {G : SimpleGraph (ZMod 43)} {s : Finset (ZMod 43)}
    (hcard : s.card = 5) (hadj : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) : G.IsNClique 5 s :=
  ⟨fun x hx y hy hne ↦ hadj x hx y hy hne, hcard⟩

/-- The four red 5-cliques in `exoo43Red` on `ZMod 43` (retaining vertex `0` after the 16 colour
changes). -/
@[expose] def exoo43RedK5s : Finset (Finset (ZMod 43)) :=
  {{0, 1, 2, 22, 23}, {0, 1, 21, 22, 42}, {0, 1, 21, 22, 23}, {0, 20, 21, 22, 42}}

lemma exoo43RedK5s_def :
    exoo43RedK5s =
      {{0, 1, 2, 22, 23}, {0, 1, 21, 22, 42}, {0, 1, 21, 22, 23}, {0, 20, 21, 22, 42}} :=
  rfl

/-- The nine blue 5-cliques in `exoo43Blue` on `ZMod 43` (retaining vertex `0` after the 16 colour
changes). -/
@[expose] def exoo43BlueK5s : Finset (Finset (ZMod 43)) :=
  {{0, 6, 11, 15, 32}, {0, 6, 11, 17, 32}, {0, 8, 11, 17, 32},
   {0, 11, 28, 32, 37}, {0, 11, 26, 32, 37}, {0, 11, 26, 32, 35},
   {0, 11, 15, 26, 32}, {0, 11, 17, 26, 32}, {0, 11, 17, 28, 32}}

lemma exoo43BlueK5s_def :
    exoo43BlueK5s =
      {{0, 6, 11, 15, 32}, {0, 6, 11, 17, 32}, {0, 8, 11, 17, 32},
       {0, 11, 28, 32, 37}, {0, 11, 26, 32, 37}, {0, 11, 26, 32, 35},
       {0, 11, 15, 26, 32}, {0, 11, 17, 26, 32}, {0, 11, 17, 28, 32}} :=
  rfl

/-- A vertex subset of `ZMod 43` is a 5-clique in `exoo43Red` iff it belongs to `exoo43RedK5s`. -/
theorem exoo43Red_isNClique_five_iff (s : Finset (ZMod 43)) :
    exoo43Red.IsNClique 5 s ↔ s ∈ exoo43RedK5s := by
  constructor
  · intro hs
    have hcyc : cyclic43Red.IsNClique 5 s := by
      refine ⟨?_, hs.2⟩
      intro u hu v hv huv
      exact ((exoo43Red_adj_iff u v).mp (hs.1 hu hv huv)).1
    obtain ⟨i, rfl⟩ := cyclic43Red_isNClique_five_iff.mp hcyc
    have h0 : (0 : ZMod 43) ∈ cyclicRedK5 i := by
      by_contra h0
      exact not_isNClique_exoo43Red_cyclicRedK5_of_zero_notMem h0 hs
    have hi : i ∈ ({0, 20, 21, 41, 42} : Finset (ZMod 43)) :=
      (zero_mem_cyclicRedK5_iff i).mp h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exfalso
      have h41 : (41 : ZMod 43) ∈ cyclicRedK5 41 := by decide
      have h42 : (42 : ZMod 43) ∈ cyclicRedK5 41 := by decide
      exact (by decide : ¬ exoo43Red.Adj 41 42) (hs.1 h41 h42 (by decide))
    · decide
  · intro hs
    rw [exoo43RedK5s_def] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      exact isNClique_five_of_adj (by decide) (by decide)

/-- The finset of 5-cliques of `exoo43Red` is `exoo43RedK5s`. -/
theorem exoo43Red_cliqueFinset_five : exoo43Red.cliqueFinset 5 = exoo43RedK5s := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff, exoo43Red_isNClique_five_iff]

/-- There are exactly 4 red 5-cliques in `exoo43Red`. -/
theorem card_exoo43Red_cliqueFinset_five : (exoo43Red.cliqueFinset 5).card = 4 := by
  rw [exoo43Red_cliqueFinset_five]
  decide

/-- A vertex subset of `ZMod 43` is a 5-clique in `exoo43Blue` iff it belongs to
`exoo43BlueK5s`. -/
theorem exoo43Blue_isNClique_five_iff (s : Finset (ZMod 43)) :
    exoo43Blue.IsNClique 5 s ↔ s ∈ exoo43BlueK5s := by
  constructor
  · intro hs
    rcases isNClique_exoo43Blue_imp_cyclic_or_zero_11_32 hs with hcyc | ⟨h0, h11, h32⟩
    · exact False.elim (cyclic43Blue_cliqueFree_five s hcyc)
    · let t : Finset (ZMod 43) := ((s.erase 0).erase 11).erase 32
      have h11_er0 : (11 : ZMod 43) ∈ s.erase 0 := Finset.mem_erase.mpr ⟨by decide, h11⟩
      have h32_er11 : (32 : ZMod 43) ∈ (s.erase 0).erase 11 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h32⟩⟩
      have hs_eq : s = insert 0 (insert 11 (insert 32 t)) := by
        dsimp [t]
        rw [Finset.insert_erase h32_er11, Finset.insert_erase h11_er0, Finset.insert_erase h0]
      have ht_card : t.card = 2 := by
        dsimp [t]
        rw [Finset.card_erase_of_mem h32_er11, Finset.card_erase_of_mem h11_er0,
          Finset.card_erase_of_mem h0, hs.2]
      have ht_sub : t ⊆ commonBlueNeighbors1132 := by
        intro u hu
        have hu1 : u ∈ (s.erase 0).erase 11 := (Finset.mem_erase.mp hu).2
        have hu32 : u ≠ 32 := (Finset.mem_erase.mp hu).1
        have hu2 : u ∈ s.erase 0 := (Finset.mem_erase.mp hu1).2
        have hu11 : u ≠ 11 := (Finset.mem_erase.mp hu1).1
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu2).1
        have hus : u ∈ s := (Finset.mem_erase.mp hu2).2
        have hmem := (Finset.ext_iff.mp filter_exoo43Blue_11_32 u).mp
          (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, hs.1 h11 hus hu11.symm, hs.1 h32 hus hu32.symm⟩)
        exact Finset.mem_of_mem_insert_of_ne hmem hu0
      obtain ⟨x, y, hxy, ht_pair⟩ := Finset.card_eq_two.mp ht_card
      have hx_t : x ∈ t := ht_pair ▸ by simp
      have hy_t : y ∈ t := ht_pair ▸ by simp
      have hx_s : x ∈ s := hs_eq ▸ by simp [hx_t]
      have hy_s : y ∈ s := hs_eq ▸ by simp [hy_t]
      have hpair :
          ∀ u ∈ commonBlueNeighbors1132, ∀ v ∈ commonBlueNeighbors1132,
            u ≠ v → exoo43Blue.Adj u v →
              insert 0 (insert 11 (insert 32 ({u, v} : Finset (ZMod 43)))) ∈ exoo43BlueK5s := by
        decide
      rw [hs_eq, ht_pair]
      exact hpair x (ht_sub hx_t) y (ht_sub hy_t) hxy (hs.1 hx_s hy_s hxy)
  · intro hs
    rw [exoo43BlueK5s_def] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isNClique_five_of_adj (by decide) (by decide)

/-- The finset of 5-cliques of `exoo43Blue` is `exoo43BlueK5s`. -/
theorem exoo43Blue_cliqueFinset_five : exoo43Blue.cliqueFinset 5 = exoo43BlueK5s := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff, exoo43Blue_isNClique_five_iff]

/-- There are exactly 9 blue 5-cliques in `exoo43Blue`. -/
theorem card_exoo43Blue_cliqueFinset_five : (exoo43Blue.cliqueFinset 5).card = 9 := by
  rw [exoo43Blue_cliqueFinset_five]
  decide

/-- Retaining vertex `0` in `Exoo(43)` yields `4 + 9 = 13` monochromatic 5-cliques in total. -/
theorem card_monochromatic_k5_exoo43 :
    (exoo43Red.cliqueFinset 5).card + (exoo43Blue.cliqueFinset 5).card = 13 := by
  rw [card_exoo43Red_cliqueFinset_five, card_exoo43Blue_cliqueFinset_five]

end Exoo43Cliques

/-! ### 2. Additionally Flipping `s(21, 22)` from Red to Blue -/

section Exoo43Flip2122

/-- The red graph on `ZMod 43` obtained from `exoo43Red` by additionally deleting the edge
`s(21, 22)`. -/
@[expose] def exoo43Flip2122Red : SimpleGraph (ZMod 43) :=
  exoo43Red.deleteEdges {s(21, 22)}

lemma exoo43Flip2122Red_def : exoo43Flip2122Red = exoo43Red.deleteEdges {s(21, 22)} :=
  rfl

/-- The blue graph on `ZMod 43` obtained from `exoo43Blue` by additionally adding the edge
`s(21, 22)`. -/
@[expose] def exoo43Flip2122Blue : SimpleGraph (ZMod 43) :=
  exoo43Blue ⊔ SimpleGraph.fromEdgeSet {s(21, 22)}

lemma exoo43Flip2122Blue_def :
    exoo43Flip2122Blue = exoo43Blue ⊔ SimpleGraph.fromEdgeSet {s(21, 22)} :=
  rfl

/-- Adjacency characterization for `exoo43Flip2122Red`. -/
theorem exoo43Flip2122Red_adj_iff (a b : ZMod 43) :
    exoo43Flip2122Red.Adj a b ↔ exoo43Red.Adj a b ∧ s(a, b) ≠ s(21, 22) := by
  rw [exoo43Flip2122Red_def, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

/-- Adjacency characterization for `exoo43Flip2122Blue`. -/
theorem exoo43Flip2122Blue_adj_iff (a b : ZMod 43) :
    exoo43Flip2122Blue.Adj a b ↔ exoo43Blue.Adj a b ∨ s(a, b) = s(21, 22) := by
  rw [exoo43Flip2122Blue_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff]
  refine or_congr_right ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Decidable adjacency instance for `exoo43Flip2122Red`. -/
instance instDecidableRelExoo43Flip2122RedAdj : DecidableRel exoo43Flip2122Red.Adj :=
  fun a b ↦
    decidable_of_iff (exoo43Red.Adj a b ∧ s(a, b) ≠ s(21, 22))
      (exoo43Flip2122Red_adj_iff a b).symm

/-- Decidable adjacency instance for `exoo43Flip2122Blue`. -/
instance instDecidableRelExoo43Flip2122BlueAdj : DecidableRel exoo43Flip2122Blue.Adj :=
  fun a b ↦
    decidable_of_iff (exoo43Blue.Adj a b ∨ s(a, b) = s(21, 22))
      (exoo43Flip2122Blue_adj_iff a b).symm

/-- The blue graph `exoo43Flip2122Blue` is the graph complement of `exoo43Flip2122Red`. -/
theorem exoo43Flip2122Blue_eq_compl : exoo43Flip2122Blue = exoo43Flip2122Redᶜ := by
  ext a b
  rw [exoo43Flip2122Blue_adj_iff, SimpleGraph.compl_adj, exoo43Flip2122Red_adj_iff,
    exoo43Blue_eq_compl, SimpleGraph.compl_adj]
  constructor
  · rintro (⟨hne, hnr⟩ | heq)
    · exact ⟨hne, fun h ↦ hnr h.1⟩
    · have hne : a ≠ b := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact ⟨hne, fun h ↦ h.2 heq⟩
  · rintro ⟨hne, h⟩
    by_cases heq : s(a, b) = s(21, 22)
    · exact Or.inr heq
    · exact Or.inl ⟨hne, fun hr ↦ h ⟨hr, heq⟩⟩

/-- The red graph `exoo43Flip2122Red` is the graph complement of `exoo43Flip2122Blue`. -/
theorem exoo43Flip2122Red_eq_compl : exoo43Flip2122Red = exoo43Flip2122Blueᶜ := by
  rw [exoo43Flip2122Blue_eq_compl, compl_compl]

/-- Flipping `s(21, 22)` to blue enlarges `exoo43Blue` as a spanning subgraph. -/
theorem exoo43Blue_le_exoo43Flip2122Blue : exoo43Blue ≤ exoo43Flip2122Blue := by
  rw [exoo43Flip2122Blue_def]
  exact le_sup_left

/-- A vertex subset of `ZMod 43` is a 5-clique in `exoo43Flip2122Red` iff it equals
`{0, 1, 2, 22, 23}`. -/
theorem exoo43Flip2122Red_isNClique_five_iff (s : Finset (ZMod 43)) :
    exoo43Flip2122Red.IsNClique 5 s ↔ s = {0, 1, 2, 22, 23} := by
  constructor
  · intro hs
    have hred : exoo43Red.IsNClique 5 s := by
      refine ⟨?_, hs.2⟩
      intro u hu v hv huv
      exact ((exoo43Flip2122Red_adj_iff u v).mp (hs.1 hu hv huv)).1
    have hmem : s ∈ exoo43RedK5s := (exoo43Red_isNClique_five_iff s).mp hred
    rw [exoo43RedK5s_def] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hno : ¬ exoo43Flip2122Red.Adj 21 22 := by decide
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (hno (hs.1 (by decide) (by decide) (by decide)))
    · exact False.elim (hno (hs.1 (by decide) (by decide) (by decide)))
    · exact False.elim (hno (hs.1 (by decide) (by decide) (by decide)))
  · rintro rfl
    exact isNClique_five_of_adj (by decide) (by decide)

/-- The finset of 5-cliques of `exoo43Flip2122Red` is the singleton `{{0, 1, 2, 22, 23}}`. -/
theorem exoo43Flip2122Red_cliqueFinset_five :
    exoo43Flip2122Red.cliqueFinset 5 = {{0, 1, 2, 22, 23}} := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff, exoo43Flip2122Red_isNClique_five_iff, Finset.mem_singleton]

/-- There is exactly 1 red 5-clique in `exoo43Flip2122Red`. -/
theorem card_exoo43Flip2122Red_cliqueFinset_five :
    (exoo43Flip2122Red.cliqueFinset 5).card = 1 := by
  rw [exoo43Flip2122Red_cliqueFinset_five]
  decide

/-- The 11 blue 5-cliques in `exoo43Flip2122Blue`: the 9 blue 5-cliques of `exoo43Blue` together
with `{13, 16, 17, 21, 22}` and `{16, 17, 21, 22, 25}`. -/
@[expose] def exoo43Flip2122BlueK5s : Finset (Finset (ZMod 43)) :=
  insert {13, 16, 17, 21, 22} (insert {16, 17, 21, 22, 25} exoo43BlueK5s)

lemma exoo43Flip2122BlueK5s_def :
    exoo43Flip2122BlueK5s =
      insert {13, 16, 17, 21, 22} (insert {16, 17, 21, 22, 25} exoo43BlueK5s) :=
  rfl

private lemma not_isNClique_cyclic43Blue_three_of_subset_consec21
    {t : Finset (ZMod 43)} (ht_sub : t ⊆ commonBlueNeighborsConsec 21)
    (ht : cyclic43Blue.IsNClique 3 t) : False := by
  let u : Finset (ZMod 43) := t.image (· - 17)
  let s4 : Finset (ZMod 43) := insert 4 (insert 5 u)
  have hshift :
      ∀ x ∈ commonBlueNeighborsConsec 21,
        x - 17 ≠ 4 ∧ x - 17 ≠ 5 ∧
          exoo43Blue.Adj 4 (x - 17) ∧ exoo43Blue.Adj 5 (x - 17) := by
    decide
  have hu_card : u.card = 3 := by
    dsimp [u]
    rw [Finset.card_image_of_injective _ (fun x y h ↦ sub_left_inj.mp h), ht.2]
  have h4_not : (4 : ZMod 43) ∉ u := by
    rw [Finset.mem_image]
    rintro ⟨x, hx, heq⟩
    exact (hshift x (ht_sub hx)).1 heq
  have h5_not : (5 : ZMod 43) ∉ u := by
    rw [Finset.mem_image]
    rintro ⟨x, hx, heq⟩
    exact (hshift x (ht_sub hx)).2.1 heq
  have h4_not_ins : (4 : ZMod 43) ∉ insert (5 : ZMod 43) u := by
    rw [Finset.mem_insert]
    rintro (h45 | h4u)
    · exact absurd h45 (by decide)
    · exact h4_not h4u
  have hs4_card : s4.card = 5 := by
    dsimp [s4]
    rw [Finset.card_insert_of_notMem h4_not_ins, Finset.card_insert_of_notMem h5_not, hu_card]
  have hu_adj : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → exoo43Blue.Adj a b := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg (· - 17) h)
    have hcyc : cyclic43Blue.Adj (x - 17) (y - 17) := by
      simpa [sub_eq_add_neg] using (cyclic43Blue_adj_add_right x y (-17)).mpr (ht.1 hx hy hxy)
    exact (exoo43Blue_adj_iff (x - 17) (y - 17)).mpr (Or.inl hcyc)
  have hs4_clique : exoo43Blue.IsNClique 5 s4 := by
    refine ⟨?_, hs4_card⟩
    intro a ha b hb hab
    simp only [s4, Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | rfl | hau <;> rcases hb with rfl | rfl | hbu
    · exact absurd rfl hab
    · decide
    · rcases Finset.mem_image.mp hbu with ⟨y, hy, rfl⟩
      exact (hshift y (ht_sub hy)).2.2.1
    · decide
    · exact absurd rfl hab
    · rcases Finset.mem_image.mp hbu with ⟨y, hy, rfl⟩
      exact (hshift y (ht_sub hy)).2.2.2
    · rcases Finset.mem_image.mp hau with ⟨x, hx, rfl⟩
      exact (hshift x (ht_sub hx)).2.2.1.symm
    · rcases Finset.mem_image.mp hau with ⟨x, hx, rfl⟩
      exact (hshift x (ht_sub hx)).2.2.2.symm
    · exact hu_adj a hau b hbu hab
  have h41 : (4 : ZMod 43) + 1 = 5 := by decide
  exact not_isNClique_exoo43Blue_of_consecFlip (a := 4) (by decide) hs4_clique
    (by simp [s4]) (by simp [s4, h41])

/-- Both `{13, 16, 17, 21, 22}` and `{16, 17, 21, 22, 25}` are blue 5-cliques in
`exoo43Flip2122Blue`. -/
theorem isNClique_exoo43Flip2122Blue_extra :
    exoo43Flip2122Blue.IsNClique 5 ({13, 16, 17, 21, 22} : Finset (ZMod 43)) ∧
      exoo43Flip2122Blue.IsNClique 5 ({16, 17, 21, 22, 25} : Finset (ZMod 43)) :=
  ⟨isNClique_five_of_adj (by decide) (by decide),
    isNClique_five_of_adj (by decide) (by decide)⟩

/-- A vertex subset of `ZMod 43` is a 5-clique in `exoo43Flip2122Blue` iff it belongs to
`exoo43Flip2122BlueK5s`. -/
theorem exoo43Flip2122Blue_isNClique_five_iff (s : Finset (ZMod 43)) :
    exoo43Flip2122Blue.IsNClique 5 s ↔ s ∈ exoo43Flip2122BlueK5s := by
  constructor
  · intro hs
    by_cases h2122 : (21 : ZMod 43) ∈ s ∧ (22 : ZMod 43) ∈ s
    · obtain ⟨h21, h22⟩ := h2122
      let t : Finset (ZMod 43) := (s.erase 21).erase 22
      have h22_er21 : (22 : ZMod 43) ∈ s.erase 21 := Finset.mem_erase.mpr ⟨by decide, h22⟩
      have hs_eq : s = insert 21 (insert 22 t) := by
        dsimp [t]
        rw [Finset.insert_erase h22_er21, Finset.insert_erase h21]
      have ht_card : t.card = 3 := by
        dsimp [t]
        rw [Finset.card_erase_of_mem h22_er21, Finset.card_erase_of_mem h21, hs.2]
      have hnb :
          ∀ x : ZMod 43,
            exoo43Flip2122Blue.Adj 21 x → exoo43Flip2122Blue.Adj 22 x →
              x ∈ commonBlueNeighborsConsec 21 := by
        decide
      have ht_sub : t ⊆ commonBlueNeighborsConsec 21 := by
        intro x hx
        have hx1 : x ∈ s.erase 21 := (Finset.mem_erase.mp hx).2
        have hx22 : x ≠ 22 := (Finset.mem_erase.mp hx).1
        have hx21 : x ≠ 21 := (Finset.mem_erase.mp hx1).1
        have hxs : x ∈ s := (Finset.mem_erase.mp hx1).2
        exact hnb x (hs.1 h21 hxs hx21.symm) (hs.1 h22 hxs hx22.symm)
      have hadj_consec21 :
          ∀ u ∈ commonBlueNeighborsConsec 21, ∀ v ∈ commonBlueNeighborsConsec 21,
            exoo43Flip2122Blue.Adj u v → cyclic43Blue.Adj u v ∨ s(u, v) = s(16, 17) := by
        decide
      have h1617 : (16 : ZMod 43) ∈ t ∧ (17 : ZMod 43) ∈ t := by
        by_contra hnot
        have ht_cyc : cyclic43Blue.IsNClique 3 t := by
          refine ⟨?_, ht_card⟩
          intro u hu v hv huv
          have hus : u ∈ s :=
            hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hu))
          have hvs : v ∈ s :=
            hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hv))
          rcases hadj_consec21 u (ht_sub hu) v (ht_sub hv) (hs.1 hus hvs huv) with hcyc | heq
          · exact hcyc
          · exfalso
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot ⟨hu, hv⟩
            · exact hnot ⟨hv, hu⟩
        exact not_isNClique_cyclic43Blue_three_of_subset_consec21 ht_sub ht_cyc
      obtain ⟨h16, h17⟩ := h1617
      let r : Finset (ZMod 43) := (t.erase 16).erase 17
      have h17_er16 : (17 : ZMod 43) ∈ t.erase 16 := Finset.mem_erase.mpr ⟨by decide, h17⟩
      have ht_eq : t = insert 16 (insert 17 r) := by
        dsimp [r]
        rw [Finset.insert_erase h17_er16, Finset.insert_erase h16]
      have hr_card : r.card = 1 := by
        dsimp [r]
        rw [Finset.card_erase_of_mem h17_er16, Finset.card_erase_of_mem h16, ht_card]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hr_card
      have hz_r : z ∈ r := hz_eq ▸ by simp
      have hz1 : z ∈ t.erase 16 := (Finset.mem_erase.mp hz_r).2
      have hz17 : z ≠ 17 := (Finset.mem_erase.mp hz_r).1
      have hz16 : z ≠ 16 := (Finset.mem_erase.mp hz1).1
      have hzt : z ∈ t := (Finset.mem_erase.mp hz1).2
      have hzs : z ∈ s := hs_eq ▸ by simp [hzt]
      have h16s : (16 : ZMod 43) ∈ s := hs_eq ▸ by simp [h16]
      have h17s : (17 : ZMod 43) ∈ s := hs_eq ▸ by simp [h17]
      have hz_cases :
          ∀ w ∈ commonBlueNeighborsConsec 21,
            exoo43Flip2122Blue.Adj 16 w → exoo43Flip2122Blue.Adj 17 w →
              w = 13 ∨ w = 25 := by
        decide
      rcases hz_cases z (ht_sub hzt) (hs.1 h16s hzs hz16.symm) (hs.1 h17s hzs hz17.symm) with
        rfl | rfl
      · rw [hs_eq, ht_eq, hz_eq]
        decide
      · rw [hs_eq, ht_eq, hz_eq]
        decide
    · have hexoo : exoo43Blue.IsNClique 5 s := by
        refine ⟨?_, hs.2⟩
        intro u hu v hv huv
        rcases (exoo43Flip2122Blue_adj_iff u v).mp (hs.1 hu hv huv) with h | heq
        · exact h
        · exfalso
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2122 ⟨hu, hv⟩
          · exact h2122 ⟨hv, hu⟩
      rw [exoo43Flip2122BlueK5s_def]
      exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem ((exoo43Blue_isNClique_five_iff s).mp hexoo))
  · intro hs
    rw [exoo43Flip2122BlueK5s_def, Finset.mem_insert, Finset.mem_insert] at hs
    rcases hs with rfl | rfl | hs_old
    · exact isNClique_exoo43Flip2122Blue_extra.1
    · exact isNClique_exoo43Flip2122Blue_extra.2
    · have hexoo : exoo43Blue.IsNClique 5 s := (exoo43Blue_isNClique_five_iff s).mpr hs_old
      exact ⟨fun u hu v hv huv ↦ exoo43Blue_le_exoo43Flip2122Blue (hexoo.1 hu hv huv), hexoo.2⟩

/-- The finset of 5-cliques of `exoo43Flip2122Blue` is `exoo43Flip2122BlueK5s`. -/
theorem exoo43Flip2122Blue_cliqueFinset_five :
    exoo43Flip2122Blue.cliqueFinset 5 = exoo43Flip2122BlueK5s := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff, exoo43Flip2122Blue_isNClique_five_iff]

/-- Flipping `s(21, 22)` to blue preserves all 9 blue 5-cliques of `exoo43Blue`, so
`exoo43Flip2122Blue` has at least 9 blue 5-cliques. -/
theorem nine_le_card_exoo43Flip2122Blue_cliqueFinset_five :
    9 ≤ (exoo43Flip2122Blue.cliqueFinset 5).card := by
  have hsub : exoo43Blue.cliqueFinset 5 ⊆ exoo43Flip2122Blue.cliqueFinset 5 := by
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs ⊢
    exact ⟨fun u hu v hv huv ↦ exoo43Blue_le_exoo43Flip2122Blue (hs.1 hu hv huv), hs.2⟩
  rw [← card_exoo43Blue_cliqueFinset_five]
  exact Finset.card_le_card hsub

/-- There are exactly 11 blue 5-cliques in `exoo43Flip2122Blue`. -/
theorem card_exoo43Flip2122Blue_cliqueFinset_five :
    (exoo43Flip2122Blue.cliqueFinset 5).card = 11 := by
  rw [exoo43Flip2122Blue_cliqueFinset_five]
  decide

/-- The number of blue 5-cliques in `exoo43Flip2122Blue` is not 8 (it equals 11). -/
theorem card_exoo43Flip2122Blue_cliqueFinset_five_ne_eight :
    (exoo43Flip2122Blue.cliqueFinset 5).card ≠ 8 := by
  rw [card_exoo43Flip2122Blue_cliqueFinset_five]
  decide

/-- Flipping `s(21, 22)` to blue in `Exoo(43)` yields `1 + 11 = 12` monochromatic 5-cliques in
total. -/
theorem card_monochromatic_k5_exoo43Flip2122 :
    (exoo43Flip2122Red.cliqueFinset 5).card + (exoo43Flip2122Blue.cliqueFinset 5).card = 12 := by
  rw [card_exoo43Flip2122Red_cliqueFinset_five, card_exoo43Flip2122Blue_cliqueFinset_five]

end Exoo43Flip2122

end Papers.arxiv_2212_12630

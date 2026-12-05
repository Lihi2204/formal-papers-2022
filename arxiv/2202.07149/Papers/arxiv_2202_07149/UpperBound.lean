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

public import PaperLib.Combinatorics.Hypergraph.Saturation
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Upper Bound Construction for Loose `3`-Cycle Saturation

Explicit `C_3^{(3)}`-saturated `3`-uniform hypergraph constructions and saturation-number upper
bounds for the `3`-uniform loose `3`-cycle `looseCycle 3 3`:

1. **Nine-vertex grid transport (`gridNine`)**: transports `gridThreeThree` to `Fin 9` with `6`
   edges and `gridNine.IsSaturated (looseCycle 3 3)`.
2. **Brick-union construction (`UpperBoundVert`, `brickATemplate`, `brickBTemplate`,
   `brickUnionHypergraph`)**: embeds `aCount` `6`-edge `A`-bricks and `bCount` `9`-edge `B`-bricks
   sharing two hubs `hubX, hubY` into `UpperBoundVert aCount bCount` (`2 + 4 * aCount + 5 * bCount`
   vertices and `6 * aCount + 9 * bCount` hyperedges).
3. **Saturation (`brickUnionHypergraph_isSaturated`)**: proves `C_3^{(3)}`-freeness unconditionally
   and `C_3^{(3)}`-saturation whenever `2 ≤ aCount + bCount`.
4. **Transport to `Fin n` (`upperBoundGraph`)**: for `14 ≤ n`, transports the brick union to `Fin n`
   and derives the exact mod-`4` edge counts in `ℕ` and `ℝ`, the `O(1)` residual bound, and
   `2 * (looseCycle 3 3).saturationNumber n ≤ 3 * n + 3`.

## Main declarations

- `Papers.arxiv_2202_07149.gridNine`, `card_edges_gridNine`, `gridNine_isSaturated`
- `Papers.arxiv_2202_07149.UpperBoundVert`, `upperBoundVertEquiv`, `card_upperBoundVert`,
  `upperBoundVertEquivFin`
- `Papers.arxiv_2202_07149.brickATemplate`, `brickBTemplate`, `brickAEmb`, `brickBEmb`,
  `brickAHypergraph`, `brickBHypergraph`, `brickUnionHypergraph`, `card_edges_brickUnionHypergraph`
- `Papers.arxiv_2202_07149.not_embeds_looseCycle_brickUnionHypergraph`,
  `brickUnionHypergraph_isSaturated`
- `Papers.arxiv_2202_07149.upperBoundModOffset`, `upperBoundBrickTotal`, `upperBoundACount`,
  `upperBoundBCount`, `upperBoundGraph`, `card_edges_upperBoundGraph`,
  `card_edges_upperBoundGraph_mod_zero`, `card_edges_upperBoundGraph_mod_one`,
  `card_edges_upperBoundGraph_mod_two`, `card_edges_upperBoundGraph_mod_three`,
  `cast_card_edges_upperBoundGraph_mod_zero`, `cast_card_edges_upperBoundGraph_mod_one`,
  `cast_card_edges_upperBoundGraph_mod_two`, `cast_card_edges_upperBoundGraph_mod_three`,
  `card_edges_upperBoundGraph_sub_isBigO`
- `Papers.arxiv_2202_07149.upperBoundGraph_isSaturated`,
  `two_mul_saturationNumber_looseCycle_three_three_le`,
  `saturationNumber_looseCycle_three_three_le_three_halves_add`,
  `saturationNumber_looseCycle_three_three_le_two_mul`,
  `exists_const_saturationNumber_looseCycle_three_three_le`,
  `exists_isBigO_saturationNumber_looseCycle_three_three_le`

## Source correspondence

All labels below refer to
`saturation_for_3uniform_loose_3cycle.tex`:

- : `gridNine`, `card_edges_gridNine`, `gridNine_isSaturated`
  (transporting `gridThreeThree`, `card_edges_gridThreeThree`, `gridThreeThree_isSaturated`, and
  `saturationNumber_looseCycle_three_three_nine_le_six` from
  `PaperLib.Combinatorics.Hypergraph.Saturation`).
-  and : `UpperBoundVert`,
  `brickATemplate`, `brickBTemplate`, `brickAHypergraph`, `brickBHypergraph`,
  `brickUnionHypergraph`, `card_edges_brickUnionHypergraph`, `upperBoundModOffset`,
  `upperBoundBrickTotal`, `upperBoundACount`, `upperBoundBCount`, `upperBoundGraph`,
  `card_edges_upperBoundGraph`, `card_edges_upperBoundGraph_mod_zero`,
  `card_edges_upperBoundGraph_mod_one`, `card_edges_upperBoundGraph_mod_two`,
  `card_edges_upperBoundGraph_mod_three`, `cast_card_edges_upperBoundGraph_mod_zero`,
  `cast_card_edges_upperBoundGraph_mod_one`, `cast_card_edges_upperBoundGraph_mod_two`,
  `cast_card_edges_upperBoundGraph_mod_three`, `card_edges_upperBoundGraph_sub_isBigO`.
- : `not_embeds_looseCycle_brickUnionHypergraph`,
  `brickUnionHypergraph_isSaturated`, `upperBoundGraph_isSaturated`,
  `two_mul_saturationNumber_looseCycle_three_three_le`,
  `saturationNumber_looseCycle_three_three_le_three_halves_add`,
  `saturationNumber_looseCycle_three_three_le_two_mul`,
  `exists_const_saturationNumber_looseCycle_three_three_le`,
  `exists_isBigO_saturationNumber_looseCycle_three_three_le`.

## Formalization Notes

In  (line 189), the intermediate edge-count expression is
written `6(m - 2 + c) + 9(c - 2)`, transposing signs in the number `m + 2 - c` of `A_i` bricks
defined in line 174 and counted in `|V(G_n)| = 2 + 4(m + 2 - c) + 5(c - 2)` in line 185. All four
piecewise mod-`4` expressions in lines 190–193 (`3n/2`, `3n/2 + 3/2`, `3n/2 - 3`, `3n/2 - 3/2`)
equal the true count `6(m + 2 - c) + 9(c - 2)`, so no theorem statement is affected.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset Asymptotics TauCeti TauCeti.UniformHypergraph

/-! ### 1. Nine-Vertex `3 × 3` Grid Witness on `Fin 9` -/

section GridNine

/-- The `6`-edge `3 × 3` grid hypergraph transported along `finProdFinEquiv` to `Fin 9`. -/
def gridNine : UniformHypergraph 3 (Fin 9) :=
  gridThreeThree.mapEquiv (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9)

/-- Definitional unfolding of `gridNine`. -/
lemma gridNine_def :
    gridNine = gridThreeThree.mapEquiv (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9) := by rfl

/-- Membership characterization for `gridNine.edges`. -/
@[simp, grind =] lemma mem_gridNine_edges_iff {e : Finset (Fin 9)} :
    e ∈ gridNine.edges ↔
      e.map (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm.toEmbedding ∈ gridThreeThree.edges := by
  rw [gridNine_def, mem_mapEquiv_edges_iff]

/-- The transported `3 × 3` grid `gridNine` on `Fin 9` has `6` hyperedges. -/
theorem card_edges_gridNine : #gridNine.edges = 6 := by
  rw [gridNine_def, card_edges_mapEquiv, card_edges_gridThreeThree]

/-- The `6`-edge hypergraph `gridNine` on `Fin 9` is `C_3^{(3)}`-saturated. -/
theorem gridNine_isSaturated : gridNine.IsSaturated (looseCycle 3 3) := by
  rw [gridNine_def]
  exact (gridThreeThree.isoMapEquiv (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9)).isSaturated_iff.mp
    gridThreeThree_isSaturated

end GridNine

/-! ### 2. Brick Vertex Carrier and Brick Templates -/

section BrickConstruction

/-- Vertex carrier of the brick-union construction with two shared hub vertices `hubX` and `hubY`,
`aCount` four-slot `A`-bricks, and `bCount` five-slot `B`-bricks. -/
inductive UpperBoundVert (aCount bCount : ℕ) : Type
  /-- First shared hub vertex `x`. -/
  | hubX : UpperBoundVert aCount bCount
  /-- Second shared hub vertex `y`. -/
  | hubY : UpperBoundVert aCount bCount
  /-- Non-hub vertex `slot` (`a_x, a_y, a_1, a_2`) of the `i`-th `A`-brick. -/
  | brickA (i : Fin aCount) (slot : Fin 4) : UpperBoundVert aCount bCount
  /-- Non-hub vertex `slot` (`b_x, b_y, b_1, b_2, b_3`) of the `j`-th `B`-brick. -/
  | brickB (j : Fin bCount) (slot : Fin 5) : UpperBoundVert aCount bCount
  deriving DecidableEq

private lemma hubX_ne_hubY {aCount bCount : ℕ} :
    (.hubX : UpperBoundVert aCount bCount) ≠ .hubY := by rintro ⟨⟩

/-- Canonical equivalence between `UpperBoundVert aCount bCount` and
`(Bool ⊕ (Fin aCount × Fin 4)) ⊕ (Fin bCount × Fin 5)`. -/
def upperBoundVertEquiv (aCount bCount : ℕ) :
    UpperBoundVert aCount bCount ≃ (Bool ⊕ (Fin aCount × Fin 4)) ⊕ (Fin bCount × Fin 5) where
  toFun
    | .hubX => .inl (.inl false)
    | .hubY => .inl (.inl true)
    | .brickA i s => .inl (.inr (i, s))
    | .brickB j s => .inr (j, s)
  invFun
    | .inl (.inl false) => .hubX
    | .inl (.inl true) => .hubY
    | .inl (.inr (i, s)) => .brickA i s
    | .inr (j, s) => .brickB j s
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ((_ | _) | ⟨_, _⟩) | ⟨_, _⟩ <;> rfl

/-- Finite vertex type instance on `UpperBoundVert aCount bCount`. -/
instance instFintypeUpperBoundVert (aCount bCount : ℕ) :
    Fintype (UpperBoundVert aCount bCount) :=
  Fintype.ofEquiv _ (upperBoundVertEquiv aCount bCount).symm

/-- Exact vertex count of `UpperBoundVert aCount bCount`: `2 + 4 * aCount + 5 * bCount`. -/
@[simp] theorem card_upperBoundVert (aCount bCount : ℕ) :
    Fintype.card (UpperBoundVert aCount bCount) = 2 + 4 * aCount + 5 * bCount := by
  rw [Fintype.card_congr (upperBoundVertEquiv aCount bCount)]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
  ring

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := cond b 1 0
  invFun i := i.1 != 0
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit computable equivalence from `UpperBoundVert aCount bCount` to
`Fin (2 + 4 * aCount + 5 * bCount)`. -/
def upperBoundVertEquivFin (aCount bCount : ℕ) :
    UpperBoundVert aCount bCount ≃ Fin (2 + 4 * aCount + 5 * bCount) :=
  (upperBoundVertEquiv aCount bCount).trans <|
    (((Equiv.sumCongr boolEquivFinTwo finProdFinEquiv).trans finSumFinEquiv).sumCongr
      finProdFinEquiv).trans <|
      finSumFinEquiv.trans (finCongr (by ring))

private lemma pair_subset_iff {V : Type*} [DecidableEq V] {a b : V} {e : Finset V} :
    ({a, b} : Finset V) ⊆ e ↔ a ∈ e ∧ b ∈ e := by
  rw [insert_subset_iff, singleton_subset_iff]

private lemma triple_subset_iff {V : Type*} [DecidableEq V] {a b c : V} {e : Finset V} :
    ({a, b, c} : Finset V) ⊆ e ↔ a ∈ e ∧ b ∈ e ∧ c ∈ e := by
  rw [insert_subset_iff, pair_subset_iff]

private lemma card_three_unpack {V : Type*} [DecidableEq V] {e : Finset V} (he : #e = 3)
    {x y : V} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    ∃ z ∈ e, z ≠ x ∧ z ≠ y ∧ e = {x, y, z} := by
  have hsub : {x, y} ⊆ e := pair_subset_iff.mpr ⟨hx, hy⟩
  rcases card_eq_one.mp (by rw [card_sdiff_of_subset hsub, he, card_pair hxy] : #(e \ {x, y}) = 1)
    with ⟨z, hz⟩
  rcases mem_sdiff.mp (hz ▸ mem_singleton_self z) with ⟨hze, hzn⟩
  refine ⟨z, hze, fun h ↦ hzn (by simp [h]), fun h ↦ hzn (by simp [h]), ?_⟩
  ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · by_cases hwx : w = x
    · simp [hwx]
    · by_cases hwy : w = y
      · simp [hwy]
      · have hw' : w ∈ e \ {x, y} := mem_sdiff.mpr ⟨hw, by simp [hwx, hwy]⟩
        rw [hz, mem_singleton] at hw'; simp [hw']
  · rcases mem_insert.mp hw with rfl | hw'
    · exact hx
    · rcases mem_insert.mp hw' with rfl | hw''
      · exact hy
      · rw [mem_singleton.mp hw'']; exact hze

private def brickAPred (e : Finset (Fin 6)) : Prop :=
  ((0 : Fin 6) ∈ e ∧ (2 : Fin 6) ∈ e ∧ (1 : Fin 6) ∉ e) ∨
    ((1 : Fin 6) ∈ e ∧ (3 : Fin 6) ∈ e ∧ (0 : Fin 6) ∉ e)

private instance instDecidablePredBrickAPred : DecidablePred brickAPred :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The `6`-vertex, `6`-edge `A`-brick template on `Fin 6`, where `0, 1` represent the hubs `x, y`
and `2, 3, 4, 5` represent `a_x, a_y, a_1, a_2`, consisting of `{0, 2, 3}`, `{1, 2, 3}`,
`{0, 2, 4}`, `{0, 2, 5}`, `{1, 3, 4}`, `{1, 3, 5}`. -/
def brickATemplate : UniformHypergraph 3 (Fin 6) where
  edges := ((univ : Finset (Fin 6)).powersetCard 3).filter brickAPred
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Membership characterization for `brickATemplate.edges`. -/
@[simp, grind =] lemma mem_brickATemplate_edges_iff {e : Finset (Fin 6)} :
    e ∈ brickATemplate.edges ↔
      #e = 3 ∧ (((0 : Fin 6) ∈ e ∧ (2 : Fin 6) ∈ e ∧ (1 : Fin 6) ∉ e) ∨
        ((1 : Fin 6) ∈ e ∧ (3 : Fin 6) ∈ e ∧ (0 : Fin 6) ∉ e)) := by
  simp only [brickATemplate, brickAPred, mem_filter, mem_powersetCard, subset_univ, true_and]

/-- Explicit six-edge characterization of `brickATemplate.edges`. -/
theorem mem_brickATemplate_edges_explicit {e : Finset (Fin 6)} :
    e ∈ brickATemplate.edges ↔
      e = {0, 2, 3} ∨ e = {1, 2, 3} ∨ e = {0, 2, 4} ∨ e = {0, 2, 5} ∨
        e = {1, 3, 4} ∨ e = {1, 3, 5} := by
  constructor
  · intro he
    have hmem : e ∈ (univ : Finset (Fin 6)).powersetCard 3 := (mem_filter.mp he).1
    revert e; decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [mem_brickATemplate_edges_iff] <;> decide

/-- The `A`-brick template has `6` hyperedges. -/
@[simp] theorem card_edges_brickATemplate : #brickATemplate.edges = 6 := by decide

private def brickBPred (e : Finset (Fin 7)) : Prop :=
  ((0 : Fin 7) ∈ e ∧ (2 : Fin 7) ∈ e ∧ (1 : Fin 7) ∉ e) ∨
    ((1 : Fin 7) ∈ e ∧ (3 : Fin 7) ∈ e ∧ (0 : Fin 7) ∉ e) ∨
    ((4 : Fin 7) ∈ e ∧ (5 : Fin 7) ∈ e ∧ (6 : Fin 7) ∈ e)

private instance instDecidablePredBrickBPred : DecidablePred brickBPred :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The `7`-vertex, `9`-edge `B`-brick template on `Fin 7`, where `0, 1` represent the hubs `x, y`
and `2, 3, 4, 5, 6` represent `b_x, b_y, b_1, b_2, b_3`, consisting of `{0, 2, 3}`, `{1, 2, 3}`,
`{4, 5, 6}`, `{0, 2, 4}`, `{0, 2, 5}`, `{0, 2, 6}`, `{1, 3, 4}`, `{1, 3, 5}`, `{1, 3, 6}`. -/
def brickBTemplate : UniformHypergraph 3 (Fin 7) where
  edges := ((univ : Finset (Fin 7)).powersetCard 3).filter brickBPred
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Membership characterization for `brickBTemplate.edges`. -/
@[simp, grind =] lemma mem_brickBTemplate_edges_iff {e : Finset (Fin 7)} :
    e ∈ brickBTemplate.edges ↔
      #e = 3 ∧ (((0 : Fin 7) ∈ e ∧ (2 : Fin 7) ∈ e ∧ (1 : Fin 7) ∉ e) ∨
        ((1 : Fin 7) ∈ e ∧ (3 : Fin 7) ∈ e ∧ (0 : Fin 7) ∉ e) ∨
        ((4 : Fin 7) ∈ e ∧ (5 : Fin 7) ∈ e ∧ (6 : Fin 7) ∈ e)) := by
  simp only [brickBTemplate, brickBPred, mem_filter, mem_powersetCard, subset_univ, true_and]

/-- Explicit nine-edge characterization of `brickBTemplate.edges`. -/
theorem mem_brickBTemplate_edges_explicit {e : Finset (Fin 7)} :
    e ∈ brickBTemplate.edges ↔
      e = {0, 2, 3} ∨ e = {1, 2, 3} ∨ e = {4, 5, 6} ∨
        e = {0, 2, 4} ∨ e = {0, 2, 5} ∨ e = {0, 2, 6} ∨
        e = {1, 3, 4} ∨ e = {1, 3, 5} ∨ e = {1, 3, 6} := by
  rw [mem_brickBTemplate_edges_iff]
  constructor
  · rintro ⟨hc, ⟨h0, h2, h1⟩ | ⟨h1, h3, h0⟩ | ⟨h4, h5, h6⟩⟩
    · rcases card_three_unpack hc h0 h2 (by decide) with ⟨s, _, hs0, hs2, rfl⟩
      have hs1 : s ≠ 1 := fun h ↦ h1 (by simp [h])
      fin_cases s <;> simp_all
    · rcases card_three_unpack hc h1 h3 (by decide) with ⟨s, _, hs1, hs3, rfl⟩
      have hs0 : s ≠ 0 := fun h ↦ h0 (by simp [h])
      fin_cases s <;> first | contradiction | (left; ext x; simp; tauto) |
        (right; left; ext x; simp; tauto) | simp_all
    · exact Or.inr (Or.inr (Or.inl (eq_of_subset_of_card_le
        (triple_subset_iff.mpr ⟨h4, h5, h6⟩) (by rw [hc]; decide)).symm))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- The `B`-brick template has `9` hyperedges. -/
@[simp] theorem card_edges_brickBTemplate : #brickBTemplate.edges = 9 := by decide

/-- Vertex embedding of `Fin 6` as the `i`-th `A`-brick inside `UpperBoundVert aCount bCount`,
sending `0, 1` to `hubX, hubY` and `2, 3, 4, 5` to `brickA i 0, ..., brickA i 3`. -/
def brickAEmb {aCount bCount : ℕ} (i : Fin aCount) : Fin 6 ↪ UpperBoundVert aCount bCount where
  toFun s := match s with | 0 => .hubX | 1 => .hubY | ⟨k + 2, hk⟩ => .brickA i ⟨k, by omega⟩
  inj' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [UpperBoundVert.brickA.injEq, Fin.ext_iff]

/-- Vertex embedding of `Fin 7` as the `j`-th `B`-brick inside `UpperBoundVert aCount bCount`,
sending `0, 1` to `hubX, hubY` and `2, 3, 4, 5, 6` to `brickB j 0, ..., brickB j 4`. -/
def brickBEmb {aCount bCount : ℕ} (j : Fin bCount) : Fin 7 ↪ UpperBoundVert aCount bCount where
  toFun s := match s with | 0 => .hubX | 1 => .hubY | ⟨k + 2, hk⟩ => .brickB j ⟨k, by omega⟩
  inj' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [UpperBoundVert.brickB.injEq, Fin.ext_iff]

/-- The `i`-th `A`-brick subhypergraph on `UpperBoundVert aCount bCount`. -/
def brickAHypergraph {aCount bCount : ℕ} (i : Fin aCount) :
    UniformHypergraph 3 (UpperBoundVert aCount bCount) :=
  brickATemplate.mapEmb (brickAEmb i)

/-- Definitional unfolding of `brickAHypergraph i`. -/
lemma brickAHypergraph_def {aCount bCount : ℕ} (i : Fin aCount) :
    brickAHypergraph (bCount := bCount) i = brickATemplate.mapEmb (brickAEmb i) := by rfl

/-- Each embedded `A`-brick has `6` hyperedges. -/
@[simp] theorem card_edges_brickAHypergraph {aCount bCount : ℕ} (i : Fin aCount) :
    #(brickAHypergraph (bCount := bCount) i).edges = 6 := by
  rw [brickAHypergraph_def, card_edges_mapEmb, card_edges_brickATemplate]

/-- The `j`-th `B`-brick subhypergraph on `UpperBoundVert aCount bCount`. -/
def brickBHypergraph {aCount bCount : ℕ} (j : Fin bCount) :
    UniformHypergraph 3 (UpperBoundVert aCount bCount) :=
  brickBTemplate.mapEmb (brickBEmb j)

/-- Definitional unfolding of `brickBHypergraph j`. -/
lemma brickBHypergraph_def {aCount bCount : ℕ} (j : Fin bCount) :
    brickBHypergraph (aCount := aCount) j = brickBTemplate.mapEmb (brickBEmb j) := by rfl

/-- Each embedded `B`-brick has `9` hyperedges. -/
@[simp] theorem card_edges_brickBHypergraph {aCount bCount : ℕ} (j : Fin bCount) :
    #(brickBHypergraph (aCount := aCount) j).edges = 9 := by
  rw [brickBHypergraph_def, card_edges_mapEmb, card_edges_brickBTemplate]

/-- Union of all `aCount` `A`-bricks and `bCount` `B`-bricks on `UpperBoundVert aCount bCount`. -/
def brickUnionHypergraph (aCount bCount : ℕ) :
    UniformHypergraph 3 (UpperBoundVert aCount bCount) where
  edges :=
    (univ.biUnion fun i : Fin aCount ↦ (brickAHypergraph i).edges) ∪
      (univ.biUnion fun j : Fin bCount ↦ (brickBHypergraph j).edges)
  edge_card e he := by
    rcases mem_union.mp he with hA | hB
    · rcases mem_biUnion.mp hA with ⟨i, _, hi⟩; exact (brickAHypergraph i).edge_card e hi
    · rcases mem_biUnion.mp hB with ⟨j, _, hj⟩; exact (brickBHypergraph j).edge_card e hj

/-- Definitional unfolding of `brickUnionHypergraph aCount bCount`. -/
lemma brickUnionHypergraph_def (aCount bCount : ℕ) :
    brickUnionHypergraph aCount bCount =
      ⟨(univ.biUnion fun i : Fin aCount ↦ (brickAHypergraph i).edges) ∪
        (univ.biUnion fun j : Fin bCount ↦ (brickBHypergraph j).edges),
        fun e he ↦ by
          rcases mem_union.mp he with hA | hB
          · rcases mem_biUnion.mp hA with ⟨i, _, hi⟩; exact (brickAHypergraph i).edge_card e hi
          · rcases mem_biUnion.mp hB with ⟨j, _, hj⟩; exact (brickBHypergraph j).edge_card e hj⟩ :=
  by rfl

/-- Membership characterization for `(brickUnionHypergraph aCount bCount).edges`. -/
@[simp, grind =] lemma mem_brickUnionHypergraph_edges_iff {aCount bCount : ℕ}
    {e : Finset (UpperBoundVert aCount bCount)} :
    e ∈ (brickUnionHypergraph aCount bCount).edges ↔
      (∃ i : Fin aCount, e ∈ (brickAHypergraph i).edges) ∨
        (∃ j : Fin bCount, e ∈ (brickBHypergraph j).edges) := by
  rw [brickUnionHypergraph_def, mem_union, mem_biUnion, mem_biUnion]
  simp only [mem_univ, true_and]

/-! ### 3. Brick Index Partition and Exact Edge Count -/

private abbrev BrickIdx (aCount bCount : ℕ) := Fin aCount ⊕ Fin bCount

private def brickOf {aCount bCount : ℕ} :
    UpperBoundVert aCount bCount → Option (BrickIdx aCount bCount)
  | .hubX => none
  | .hubY => none
  | .brickA i _ => some (.inl i)
  | .brickB j _ => some (.inr j)

private abbrev brickArity {aCount bCount : ℕ} : BrickIdx aCount bCount → ℕ
  | .inl _ => 6
  | .inr _ => 7

private lemma five_le_brickArity {aCount bCount : ℕ} (k : BrickIdx aCount bCount) :
    5 ≤ brickArity k := by cases k <;> simp [brickArity]

private def bIdx {aCount bCount : ℕ} (k : BrickIdx aCount bCount) (m : ℕ) (hm : m < 5) :
    Fin (brickArity k) :=
  ⟨m, lt_of_lt_of_le hm (five_le_brickArity k)⟩

private def brickTemplate {aCount bCount : ℕ} :
    (k : BrickIdx aCount bCount) → UniformHypergraph 3 (Fin (brickArity k))
  | .inl _ => brickATemplate
  | .inr _ => brickBTemplate

private def brickEmb {aCount bCount : ℕ} :
    (k : BrickIdx aCount bCount) → Fin (brickArity k) ↪ UpperBoundVert aCount bCount
  | .inl i => brickAEmb i
  | .inr j => brickBEmb j

private def brickHypergraph {aCount bCount : ℕ} (k : BrickIdx aCount bCount) :
    UniformHypergraph 3 (UpperBoundVert aCount bCount) :=
  (brickTemplate k).mapEmb (brickEmb k)

private lemma mem_brickUnionHypergraph_iff_exists_brickIdx {aCount bCount : ℕ}
    {e : Finset (UpperBoundVert aCount bCount)} :
    e ∈ (brickUnionHypergraph aCount bCount).edges ↔
      ∃ k : BrickIdx aCount bCount, e ∈ (brickHypergraph k).edges := by
  rw [mem_brickUnionHypergraph_edges_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨.inl i, hi⟩) (fun ⟨j, hj⟩ ↦ ⟨.inr j, hj⟩),
    fun ⟨k, hk⟩ ↦ match k with | .inl i => Or.inl ⟨i, hk⟩ | .inr j => Or.inr ⟨j, hk⟩⟩

private lemma brickOf_eq_none_iff {aCount bCount : ℕ} {v : UpperBoundVert aCount bCount} :
    brickOf v = none ↔ v = .hubX ∨ v = .hubY := by cases v <;> simp [brickOf]

private lemma ne_hubX_of_brickOf_eq_some {aCount bCount : ℕ} {v : UpperBoundVert aCount bCount}
    {k : BrickIdx aCount bCount} (h : brickOf v = some k) : v ≠ .hubX := by
  rintro rfl; simp [brickOf] at h

private lemma ne_hubY_of_brickOf_eq_some {aCount bCount : ℕ} {v : UpperBoundVert aCount bCount}
    {k : BrickIdx aCount bCount} (h : brickOf v = some k) : v ≠ .hubY := by
  rintro rfl; simp [brickOf] at h

@[simp] private lemma brickAEmb_zero {aCount bCount : ℕ} (i : Fin aCount) :
    brickAEmb (bCount := bCount) i 0 = .hubX := rfl

@[simp] private lemma brickAEmb_one {aCount bCount : ℕ} (i : Fin aCount) :
    brickAEmb (bCount := bCount) i 1 = .hubY := rfl

@[simp] private lemma brickBEmb_zero {aCount bCount : ℕ} (j : Fin bCount) :
    brickBEmb (aCount := aCount) j 0 = .hubX := rfl

@[simp] private lemma brickBEmb_one {aCount bCount : ℕ} (j : Fin bCount) :
    brickBEmb (aCount := aCount) j 1 = .hubY := rfl

private lemma brickEmb_zero {aCount bCount : ℕ} (k : BrickIdx aCount bCount) :
    brickEmb k (bIdx k 0 (by decide)) = .hubX := by cases k <;> rfl

private lemma brickEmb_one {aCount bCount : ℕ} (k : BrickIdx aCount bCount) :
    brickEmb k (bIdx k 1 (by decide)) = .hubY := by cases k <;> rfl

private lemma brickOf_brickEmb_of_ne {aCount bCount : ℕ} (k : BrickIdx aCount bCount)
    {s : Fin (brickArity k)} (hs0 : s.1 ≠ 0) (hs1 : s.1 ≠ 1) :
    brickOf (brickEmb k s) = some k := by
  rcases k with i | j <;> fin_cases s <;> first | exact absurd rfl hs0 | exact absurd rfl hs1 | rfl

private lemma mem_brickHypergraph_vert {aCount bCount : ℕ} {k : BrickIdx aCount bCount}
    {e : Finset (UpperBoundVert aCount bCount)} (he : e ∈ (brickHypergraph k).edges)
    {v : UpperBoundVert aCount bCount} (hv : v ∈ e) :
    v = .hubX ∨ v = .hubY ∨ brickOf v = some k := by
  rcases mem_mapEmb_edges_iff.mp he with ⟨e₀, _, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨s, _, rfl⟩
  rcases k with i | j <;> fin_cases s <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private lemma exists_brickOf_eq_some_of_mem_brickHypergraph {aCount bCount : ℕ}
    {k : BrickIdx aCount bCount} {e : Finset (UpperBoundVert aCount bCount)}
    (he : e ∈ (brickHypergraph k).edges) :
    ∃ v ∈ e, brickOf v = some k := by
  have hcard : #e = 3 := (brickHypergraph k).edge_card e he
  by_contra! hno
  have hsub : e ⊆ ({.hubX, .hubY} : Finset (UpperBoundVert aCount bCount)) := fun v hv ↦ by
    rcases mem_brickHypergraph_vert he hv with rfl | rfl | hvk
    · simp
    · simp
    · exact absurd hvk (hno v hv)
  have hle := card_le_card hsub
  have hpair : #({.hubX, .hubY} : Finset (UpperBoundVert aCount bCount)) = 2 :=
    card_pair hubX_ne_hubY
  omega

private lemma brickIdx_eq_of_mem_edges {aCount bCount : ℕ} {k₁ k₂ : BrickIdx aCount bCount}
    {e : Finset (UpperBoundVert aCount bCount)}
    (he₁ : e ∈ (brickHypergraph k₁).edges) (he₂ : e ∈ (brickHypergraph k₂).edges) :
    k₁ = k₂ := by
  rcases exists_brickOf_eq_some_of_mem_brickHypergraph he₁ with ⟨v, hve, hvk₁⟩
  rcases mem_brickHypergraph_vert he₂ hve with rfl | rfl | hvk₂
  · simp [brickOf] at hvk₁
  · simp [brickOf] at hvk₁
  · exact Option.some.inj (hvk₁.symm.trans hvk₂)

/-- Exact edge count of the brick union:
`#(brickUnionHypergraph aCount bCount).edges = 6 * aCount + 9 * bCount`. -/
@[simp] theorem card_edges_brickUnionHypergraph (aCount bCount : ℕ) :
    #(brickUnionHypergraph aCount bCount).edges = 6 * aCount + 9 * bCount := by
  have hdisjAB : Disjoint
      (univ.biUnion fun i : Fin aCount ↦ (brickAHypergraph (bCount := bCount) i).edges)
      (univ.biUnion fun j : Fin bCount ↦ (brickBHypergraph (aCount := aCount) j).edges) :=
    Finset.disjoint_left.mpr fun e hA hB ↦ by
      rcases mem_biUnion.mp hA with ⟨i, _, hi⟩
      rcases mem_biUnion.mp hB with ⟨j, _, hj⟩
      exact Sum.inl_ne_inr (brickIdx_eq_of_mem_edges (k₁ := .inl i) (k₂ := .inr j) hi hj)
  have hdisjA : Set.PairwiseDisjoint ↑(univ : Finset (Fin aCount))
      (fun i : Fin aCount ↦ (brickAHypergraph (bCount := bCount) i).edges) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun e h₁ h₂ ↦
      hne (Sum.inl.inj (brickIdx_eq_of_mem_edges (k₁ := .inl i₁) (k₂ := .inl i₂) h₁ h₂))
  have hdisjB : Set.PairwiseDisjoint ↑(univ : Finset (Fin bCount))
      (fun j : Fin bCount ↦ (brickBHypergraph (aCount := aCount) j).edges) :=
    fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun e h₁ h₂ ↦
      hne (Sum.inr.inj (brickIdx_eq_of_mem_edges (k₁ := .inr j₁) (k₂ := .inr j₂) h₁ h₂))
  rw [brickUnionHypergraph_def, card_union_of_disjoint hdisjAB,
    card_biUnion hdisjA, card_biUnion hdisjB]
  simp only [card_edges_brickAHypergraph, card_edges_brickBHypergraph, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

end BrickConstruction

/-! ### 4. `C_3^{(3)}`-Freeness and Saturation of `brickUnionHypergraph` -/

section BrickSaturation

private lemma not_hubs_subset_brickATemplate {e : Finset (Fin 6)} (he : e ∈ brickATemplate.edges) :
    ¬ ({0, 1} : Finset (Fin 6)) ⊆ e := by
  intro hsub
  rcases (mem_brickATemplate_edges_iff.mp he).2 with ⟨_, _, hn1⟩ | ⟨_, _, hn0⟩
  · exact hn1 (pair_subset_iff.mp hsub).2
  · exact hn0 (pair_subset_iff.mp hsub).1

private lemma not_hubs_subset_brickBTemplate {e : Finset (Fin 7)} (he : e ∈ brickBTemplate.edges) :
    ¬ ({0, 1} : Finset (Fin 7)) ⊆ e := by
  intro hsub
  rcases pair_subset_iff.mp hsub with ⟨h0, h1⟩
  rcases mem_brickBTemplate_edges_iff.mp he with ⟨hc, ⟨_, _, hn1⟩ | ⟨_, _, hn0⟩ | ⟨h4, h5, _⟩⟩
  · exact hn1 h1
  · exact hn0 h0
  · have h4sub : ({0, 1, 4, 5} : Finset (Fin 7)) ⊆ e := fun s hs ↦ by
      rcases mem_insert.mp hs with rfl | hs'
      · exact h0
      · rcases mem_insert.mp hs' with rfl | hs''
        · exact h1
        · rcases mem_insert.mp hs'' with rfl | hs'''
          · exact h4
          · rw [mem_singleton.mp hs''']; exact h5
    have hle : 4 ≤ #e := by simpa using card_le_card h4sub
    omega

private lemma not_hubs_subset_of_mem_brickUnionHypergraph {aCount bCount : ℕ}
    {e : Finset (UpperBoundVert aCount bCount)}
    (he : e ∈ (brickUnionHypergraph aCount bCount).edges) :
    ¬ ({.hubX, .hubY} : Finset (UpperBoundVert aCount bCount)) ⊆ e := by
  rcases mem_brickUnionHypergraph_iff_exists_brickIdx.mp he with ⟨k, hk⟩
  rcases mem_mapEmb_edges_iff.mp hk with ⟨e₀, he₀, rfl⟩
  intro hsub
  have h0 : bIdx k 0 (by decide) ∈ e₀ :=
    (mem_map' (brickEmb k)).mp (by simpa [brickEmb_zero k] using (pair_subset_iff.mp hsub).1)
  have h1 : bIdx k 1 (by decide) ∈ e₀ :=
    (mem_map' (brickEmb k)).mp (by simpa [brickEmb_one k] using (pair_subset_iff.mp hsub).2)
  cases k with
  | inl _ => exact not_hubs_subset_brickATemplate he₀ (pair_subset_iff.mpr ⟨h0, h1⟩)
  | inr _ => exact not_hubs_subset_brickBTemplate he₀ (pair_subset_iff.mpr ⟨h0, h1⟩)

private lemma card_inter_ne_one_of_pair_subset {V : Type*} [DecidableEq V] {a b : V} (hab : a ≠ b)
    {e₁ e₂ : Finset V} (h₁ : ({a, b} : Finset V) ⊆ e₁) (h₂ : ({a, b} : Finset V) ⊆ e₂) :
    #(e₁ ∩ e₂) ≠ 1 := by
  have hle : 2 ≤ #(e₁ ∩ e₂) := by
    rw [← card_pair hab]; exact card_le_card (subset_inter h₁ h₂)
  omega

private lemma brickATemplate_edge_cases {e : Finset (Fin 6)} (he : e ∈ brickATemplate.edges) :
    ({0, 2} : Finset (Fin 6)) ⊆ e ∨ ({1, 3} : Finset (Fin 6)) ⊆ e := by
  rcases (mem_brickATemplate_edges_iff.mp he).2 with ⟨h0, h2, _⟩ | ⟨h1, h3, _⟩
  · exact Or.inl (pair_subset_iff.mpr ⟨h0, h2⟩)
  · exact Or.inr (pair_subset_iff.mpr ⟨h1, h3⟩)

private lemma not_embeds_looseCycle_brickATemplate :
    ¬ (looseCycle 3 3).Embeds brickATemplate := by
  rw [looseCycle_three_three_embeds_iff_three_edges]
  rintro ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h23, h31, -⟩
  rcases brickATemplate_edge_cases he₁ with h₁ | h₁ <;>
    rcases brickATemplate_edge_cases he₂ with h₂ | h₂ <;>
    rcases brickATemplate_edge_cases he₃ with h₃ | h₃ <;>
    first
    | exact card_inter_ne_one_of_pair_subset (by decide) h₁ h₂ h12
    | exact card_inter_ne_one_of_pair_subset (by decide) h₂ h₃ h23
    | exact card_inter_ne_one_of_pair_subset (by decide) h₃ h₁ h31

private lemma brickBTemplate_edge_cases {e : Finset (Fin 7)} (he : e ∈ brickBTemplate.edges) :
    ({0, 2} : Finset (Fin 7)) ⊆ e ∨ ({1, 3} : Finset (Fin 7)) ⊆ e ∨
      e = ({4, 5, 6} : Finset (Fin 7)) := by
  rcases mem_brickBTemplate_edges_iff.mp he with ⟨hc, ⟨h0, h2, _⟩ | ⟨h1, h3, _⟩ | ⟨h4, h5, h6⟩⟩
  · exact Or.inl (pair_subset_iff.mpr ⟨h0, h2⟩)
  · exact Or.inr (Or.inl (pair_subset_iff.mpr ⟨h1, h3⟩))
  · exact Or.inr (Or.inr (eq_of_subset_of_card_le
      (triple_subset_iff.mpr ⟨h4, h5, h6⟩) (by rw [hc]; decide)).symm)

private lemma mem_456_ne {s : Fin 7} (hs : s ∈ ({4, 5, 6} : Finset (Fin 7))) :
    s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 3 := by
  revert s; decide

private lemma not_brickB_xy_z_cycle {eX eY : Finset (Fin 7)}
    (heX : eX ∈ brickBTemplate.edges) (heY : eY ∈ brickBTemplate.edges)
    (hX : ({0, 2} : Finset (Fin 7)) ⊆ eX) (hY : ({1, 3} : Finset (Fin 7)) ⊆ eY)
    (hxy : #(eX ∩ eY) = 1) (hyz : #(eY ∩ {4, 5, 6}) = 1)
    (hzx : #(({4, 5, 6} : Finset (Fin 7)) ∩ eX) = 1)
    (hemp : eX ∩ eY ∩ {4, 5, 6} = ∅) : False := by
  rcases card_eq_one.mp hzx with ⟨x, hx⟩
  rcases mem_inter.mp (hx ▸ mem_singleton_self x) with ⟨hxZ, hxX⟩
  rcases card_eq_one.mp hyz with ⟨y, hy⟩
  rcases mem_inter.mp (hy ▸ mem_singleton_self y) with ⟨hyY, hyZ⟩
  rcases card_eq_one.mp hxy with ⟨z, hz⟩
  rcases mem_inter.mp (hz ▸ mem_singleton_self z) with ⟨hzX, hzY⟩
  have hxne := mem_456_ne hxZ
  have hyne := mem_456_ne hyZ
  have heX_eq : eX = {0, 2, x} :=
    (eq_of_subset_of_card_le (triple_subset_iff.mpr ⟨(pair_subset_iff.mp hX).1,
      (pair_subset_iff.mp hX).2, hxX⟩) (by
        rw [(mem_brickBTemplate_edges_iff.mp heX).1,
          card_insert_of_notMem (by simp [hxne.1.symm]), card_pair hxne.2.2.1.symm])).symm
  have heY_eq : eY = {1, 3, y} :=
    (eq_of_subset_of_card_le (triple_subset_iff.mpr ⟨(pair_subset_iff.mp hY).1,
      (pair_subset_iff.mp hY).2, hyY⟩) (by
        rw [(mem_brickBTemplate_edges_iff.mp heY).1,
          card_insert_of_notMem (by simp [hyne.2.1.symm]), card_pair hyne.2.2.2.symm])).symm
  have hzx_eq : z = x := by
    have hzX' : z = 0 ∨ z = 2 ∨ z = x := by simpa [heX_eq] using hzX
    have hzY' : z = 1 ∨ z = 3 ∨ z = y := by simpa [heY_eq] using hzY
    rcases hzX' with rfl | rfl | rfl
    · rcases hzY' with h | h | h <;> [exact absurd h (by decide); exact absurd h (by decide);
        exact absurd h.symm hyne.1]
    · rcases hzY' with h | h | h <;> [exact absurd h (by decide); exact absurd h (by decide);
        exact absurd h.symm hyne.2.2.1]
    · rfl
  exact notMem_empty x (hemp ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨hxX, hzx_eq ▸ hzY⟩, hxZ⟩)

private lemma not_embeds_looseCycle_brickBTemplate :
    ¬ (looseCycle 3 3).Embeds brickBTemplate := by
  rw [looseCycle_three_three_embeds_iff_three_edges]
  rintro ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h23, h31, hemp⟩
  have hnotZ : ∀ {a b : Finset (Fin 7)}, a = {4, 5, 6} → b = {4, 5, 6} → #(a ∩ b) ≠ 1 := by
    rintro _ _ rfl rfl; decide
  have hXY : ∀ {eX eY eZ : Finset (Fin 7)},
      eX ∈ brickBTemplate.edges → eY ∈ brickBTemplate.edges →
      ({0, 2} : Finset (Fin 7)) ⊆ eX → ({1, 3} : Finset (Fin 7)) ⊆ eY → eZ = {4, 5, 6} →
      #(eX ∩ eY) = 1 → #(eY ∩ eZ) = 1 → #(eZ ∩ eX) = 1 → eX ∩ eY ∩ eZ = ∅ → False := by
    rintro eX eY _ heX heY hX hY rfl hxy hyz hzx h0
    exact not_brickB_xy_z_cycle heX heY hX hY hxy hyz hzx h0
  have hYX : ∀ {eY eX eZ : Finset (Fin 7)},
      eY ∈ brickBTemplate.edges → eX ∈ brickBTemplate.edges →
      ({1, 3} : Finset (Fin 7)) ⊆ eY → ({0, 2} : Finset (Fin 7)) ⊆ eX → eZ = {4, 5, 6} →
      #(eY ∩ eX) = 1 → #(eX ∩ eZ) = 1 → #(eZ ∩ eY) = 1 → eY ∩ eX ∩ eZ = ∅ → False := by
    rintro eY eX _ heY heX hY hX rfl hyx hxz hzy h0
    exact hXY heX heY hX hY rfl (by rwa [inter_comm]) (by rwa [inter_comm])
      (by rwa [inter_comm]) (by rwa [inter_comm eX eY])
  have hrot1 : e₃ ∩ e₁ ∩ e₂ = ∅ := by
    ext x; simp only [mem_inter, notMem_empty, iff_false]; rintro ⟨⟨h3, h1⟩, h2⟩
    exact notMem_empty x (hemp ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩)
  have hrot2 : e₂ ∩ e₃ ∩ e₁ = ∅ := by
    ext x; simp only [mem_inter, notMem_empty, iff_false]; rintro ⟨⟨h2, h3⟩, h1⟩
    exact notMem_empty x (hemp ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩)
  rcases brickBTemplate_edge_cases he₁ with h₁ | h₁ | h₁ <;>
    rcases brickBTemplate_edge_cases he₂ with h₂ | h₂ | h₂ <;>
    rcases brickBTemplate_edge_cases he₃ with h₃ | h₃ | h₃ <;>
    first
    | exact card_inter_ne_one_of_pair_subset (by decide) h₁ h₂ h12
    | exact card_inter_ne_one_of_pair_subset (by decide) h₂ h₃ h23
    | exact card_inter_ne_one_of_pair_subset (by decide) h₃ h₁ h31
    | exact hnotZ h₁ h₂ h12 | exact hnotZ h₂ h₃ h23 | exact hnotZ h₃ h₁ h31
    | exact hXY he₁ he₂ h₁ h₂ h₃ h12 h23 h31 hemp | exact hYX he₁ he₂ h₁ h₂ h₃ h12 h23 h31 hemp
    | exact hXY he₃ he₁ h₃ h₁ h₂ h31 h12 h23 hrot1 | exact hYX he₃ he₁ h₃ h₁ h₂ h31 h12 h23 hrot1
    | exact hXY he₂ he₃ h₂ h₃ h₁ h23 h31 h12 hrot2 | exact hYX he₂ he₃ h₂ h₃ h₁ h23 h31 h12 hrot2

private lemma embeds_looseCycle_mapEmb_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    {B : UniformHypergraph 3 U} {f : U ↪ V} :
    (looseCycle 3 3).Embeds (B.mapEmb f) ↔ (looseCycle 3 3).Embeds B := by
  rw [looseCycle_three_three_embeds_iff_three_edges, looseCycle_three_three_embeds_iff_three_edges]
  constructor
  · rintro ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h23, h31, hemp⟩
    rcases mem_mapEmb_edges_iff.mp he₁ with ⟨s₁, hs₁, rfl⟩
    rcases mem_mapEmb_edges_iff.mp he₂ with ⟨s₂, hs₂, rfl⟩
    rcases mem_mapEmb_edges_iff.mp he₃ with ⟨s₃, hs₃, rfl⟩
    rw [← map_inter, card_map] at h12 h23 h31
    rw [← map_inter, ← map_inter, map_eq_empty] at hemp
    exact ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h23, h31, hemp⟩
  · rintro ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h23, h31, hemp⟩
    refine ⟨s₁.map f, mem_mapEmb_edges_iff.mpr ⟨s₁, hs₁, rfl⟩,
      s₂.map f, mem_mapEmb_edges_iff.mpr ⟨s₂, hs₂, rfl⟩,
      s₃.map f, mem_mapEmb_edges_iff.mpr ⟨s₃, hs₃, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [← map_inter, card_map, h12, h23, h31, hemp, map_empty]

private lemma not_embeds_looseCycle_brickHypergraph {aCount bCount : ℕ}
    (k : BrickIdx aCount bCount) : ¬ (looseCycle 3 3).Embeds (brickHypergraph k) := by
  rw [brickHypergraph, embeds_looseCycle_mapEmb_iff]
  cases k
  · exact not_embeds_looseCycle_brickATemplate
  · exact not_embeds_looseCycle_brickBTemplate

private lemma hub_pair_subset_of_both_eq_none {aCount bCount : ℕ}
    {u v : UpperBoundVert aCount bCount} (huv : u ≠ v)
    (hu : brickOf u = none) (hv : brickOf v = none)
    {e : Finset (UpperBoundVert aCount bCount)} (hue : u ∈ e) (hve : v ∈ e) :
    ({.hubX, .hubY} : Finset (UpperBoundVert aCount bCount)) ⊆ e := by
  rcases brickOf_eq_none_iff.mp hu with rfl | rfl <;>
    rcases brickOf_eq_none_iff.mp hv with rfl | rfl <;>
    first | exact absurd rfl huv | exact pair_subset_iff.mpr ⟨hue, hve⟩ |
      exact pair_subset_iff.mpr ⟨hve, hue⟩

private lemma brickIdx_eq_of_shared_nonhub {aCount bCount : ℕ}
    {k₁ k₂ : BrickIdx aCount bCount} {e₁ e₂ : Finset (UpperBoundVert aCount bCount)}
    (he₁ : e₁ ∈ (brickHypergraph k₁).edges) (he₂ : e₂ ∈ (brickHypergraph k₂).edges)
    {v : UpperBoundVert aCount bCount} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) (hvn : brickOf v ≠ none) :
    k₁ = k₂ := by
  rcases mem_brickHypergraph_vert he₁ hv₁ with rfl | rfl | hk₁ <;> try exact absurd rfl hvn
  rcases mem_brickHypergraph_vert he₂ hv₂ with rfl | rfl | hk₂ <;> try exact absurd rfl hvn
  exact Option.some.inj (hk₁.symm.trans hk₂)

/-- For all `aCount, bCount : ℕ`, the brick union `brickUnionHypergraph aCount bCount` does not
embed `looseCycle 3 3`. -/
theorem not_embeds_looseCycle_brickUnionHypergraph (aCount bCount : ℕ) :
    ¬ (looseCycle 3 3).Embeds (brickUnionHypergraph aCount bCount) := by
  rw [looseCycle_three_three_embeds_iff_six_vertices]
  rintro ⟨x₀, y₀, z₀, a₀, b₀, c₀, hp, h1, h2, h3⟩
  have hp' := hp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hp'
  rcases hp' with ⟨⟨hxy, hxz, -⟩, ⟨hyz, -⟩, -⟩
  rcases mem_brickUnionHypergraph_iff_exists_brickIdx.mp h1 with ⟨k₁, hk₁⟩
  rcases mem_brickUnionHypergraph_iff_exists_brickIdx.mp h2 with ⟨k₂, hk₂⟩
  rcases mem_brickUnionHypergraph_iff_exists_brickIdx.mp h3 with ⟨k₃, hk₃⟩
  have hnot_xy : ¬ (brickOf x₀ = none ∧ brickOf y₀ = none) := fun ⟨hx, hy⟩ ↦
    not_hubs_subset_of_mem_brickUnionHypergraph h1
      (hub_pair_subset_of_both_eq_none hxy hx hy (by simp) (by simp))
  have hnot_yz : ¬ (brickOf y₀ = none ∧ brickOf z₀ = none) := fun ⟨hy, hz⟩ ↦
    not_hubs_subset_of_mem_brickUnionHypergraph h2
      (hub_pair_subset_of_both_eq_none hyz hy hz (by simp) (by simp))
  have hnot_zx : ¬ (brickOf z₀ = none ∧ brickOf x₀ = none) := fun ⟨hz, hx⟩ ↦
    not_hubs_subset_of_mem_brickUnionHypergraph h3
      (hub_pair_subset_of_both_eq_none hxz.symm hz hx (by simp) (by simp))
  have hk_all : k₁ = k₂ ∧ k₁ = k₃ := by
    by_cases hx : brickOf x₀ = none
    · have hy : brickOf y₀ ≠ none := fun hy ↦ hnot_xy ⟨hx, hy⟩
      have hz : brickOf z₀ ≠ none := fun hz ↦ hnot_zx ⟨hz, hx⟩
      have h12 := brickIdx_eq_of_shared_nonhub hk₁ hk₂ (by simp) (by simp) hy
      exact ⟨h12, h12.trans (brickIdx_eq_of_shared_nonhub hk₂ hk₃ (by simp) (by simp) hz)⟩
    · by_cases hy : brickOf y₀ = none
      · have hz : brickOf z₀ ≠ none := fun hz ↦ hnot_yz ⟨hy, hz⟩
        have h31 := brickIdx_eq_of_shared_nonhub hk₃ hk₁ (by simp) (by simp) hx
        exact ⟨h31.symm.trans (brickIdx_eq_of_shared_nonhub hk₂ hk₃ (by simp) (by simp) hz).symm,
          h31.symm⟩
      · exact ⟨brickIdx_eq_of_shared_nonhub hk₁ hk₂ (by simp) (by simp) hy,
          (brickIdx_eq_of_shared_nonhub hk₃ hk₁ (by simp) (by simp) hx).symm⟩
  rcases hk_all with ⟨rfl, rfl⟩
  exact not_embeds_looseCycle_brickHypergraph k₁
    (looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨x₀, y₀, z₀, a₀, b₀, c₀, hp, hk₁, hk₂, hk₃⟩)

/-! #### Internal and Hub Link Witnesses on Brick Templates -/

private lemma brickATemplate_embeds_insertEdge {e₀ : Finset (Fin 6)} (he₀ : #e₀ = 3)
    (h01 : ¬ ({0, 1} : Finset (Fin 6)) ⊆ e₀) (hnot : e₀ ∉ brickATemplate.edges) :
    (looseCycle 3 3).Embeds (brickATemplate.insertEdge e₀ he₀) := by
  have h3 : ∀ s ∈ (univ : Finset (Fin 6)).powersetCard 3,
      ¬ ({0, 1} : Finset (Fin 6)) ⊆ s → s ∉ brickATemplate.edges →
        ∃ e₁ ∈ brickATemplate.edges, ∃ e₂ ∈ brickATemplate.edges,
          #(e₁ ∩ e₂) = 1 ∧ #(e₂ ∩ s) = 1 ∧ #(s ∩ e₁) = 1 ∧ e₁ ∩ e₂ ∩ s = ∅ := by decide
  rcases h3 e₀ (mem_powersetCard.mpr ⟨subset_univ _, he₀⟩) h01 hnot with
    ⟨e₁, he₁, e₂, he₂, h12, h20, h01', hemp⟩
  exact looseCycle_three_three_embeds_iff_three_edges.mpr
    ⟨e₁, mem_insertEdge_edges_iff.mpr (Or.inr he₁),
     e₂, mem_insertEdge_edges_iff.mpr (Or.inr he₂),
     e₀, mem_insertEdge_edges_iff.mpr (Or.inl rfl), h12, h20, h01', hemp⟩

private lemma brickB_edge_02_perm {a b c s : Fin 7} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hs2 : s ≠ 2)
    (hEq : ({a, b, c} : Finset (Fin 7)) = {0, s, 2}) :
    ({a, b, c} : Finset (Fin 7)) ∈ brickBTemplate.edges := by
  rw [hEq]
  fin_cases s <;>
    first | exact absurd rfl hs0 | exact absurd rfl hs1 | exact absurd rfl hs2 |
      (rw [mem_brickBTemplate_edges_iff]; decide)

private lemma brickB_edge_13_perm {a b c s : Fin 7} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hs3 : s ≠ 3)
    (hEq : ({a, b, c} : Finset (Fin 7)) = {1, s, 3}) :
    ({a, b, c} : Finset (Fin 7)) ∈ brickBTemplate.edges := by
  rw [hEq]
  fin_cases s <;>
    first | exact absurd rfl hs0 | exact absurd rfl hs1 | exact absurd rfl hs3 |
      (rw [mem_brickBTemplate_edges_iff]; decide)

private lemma exists_four_or_five_notMem {e₀ : Finset (Fin 7)} (he₀ : #e₀ = 3)
    {a b : Fin 7} (ha : a ∈ e₀) (hb : b ∈ e₀) (hab : a ≠ b)
    (ha4 : a ≠ 4) (ha5 : a ≠ 5) (hb4 : b ≠ 4) (hb5 : b ≠ 5) :
    ∃ c : Fin 7, (c = 4 ∨ c = 5) ∧ c ∉ e₀ := by
  by_contra! hall
  have hsub : ({a, b, 4, 5} : Finset (Fin 7)) ⊆ e₀ := fun s hs ↦ by
    rcases mem_insert.mp hs with rfl | hs'
    · exact ha
    · rcases mem_insert.mp hs' with rfl | hs''
      · exact hb
      · rcases mem_insert.mp hs'' with rfl | hs'''
        · exact hall 4 (Or.inl rfl)
        · rw [mem_singleton.mp hs''']; exact hall 5 (Or.inr rfl)
  have hcard : #({a, b, 4, 5} : Finset (Fin 7)) = 4 := by
    rw [card_insert_of_notMem (by simp [hab, ha4, ha5]),
      card_insert_of_notMem (by simp [hb4, hb5]), card_pair (by decide)]
  have hle := card_le_card hsub
  omega

private lemma exists_mem_ne_single {e₀ : Finset (Fin 7)} (he₀ : #e₀ = 3) (a : Fin 7) :
    ∃ j ∈ e₀, j ≠ a := by
  rcases one_lt_card.mp (by omega : 1 < #e₀) with ⟨x, hx, y, hy, hxy⟩
  by_cases hxa : x = a
  · exact ⟨y, hy, hxa ▸ hxy.symm⟩
  · exact ⟨x, hx, hxa⟩

private lemma brickBTemplate_embeds_insertEdge {e₀ : Finset (Fin 7)} (he₀ : #e₀ = 3)
    (h01 : ¬ ({0, 1} : Finset (Fin 7)) ⊆ e₀) (hnot : e₀ ∉ brickBTemplate.edges) :
    (looseCycle 3 3).Embeds (brickBTemplate.insertEdge e₀ he₀) := by
  rw [looseCycle_three_three_embeds_insertEdge_iff not_embeds_looseCycle_brickBTemplate he₀]
  by_cases h0 : (0 : Fin 7) ∈ e₀
  · have h1 : (1 : Fin 7) ∉ e₀ := fun h1 ↦ h01 (pair_subset_iff.mpr ⟨h0, h1⟩)
    have h2 : (2 : Fin 7) ∉ e₀ := fun h2 ↦
      hnot (mem_brickBTemplate_edges_iff.mpr ⟨he₀, Or.inl ⟨h0, h2, h1⟩⟩)
    by_cases h3 : (3 : Fin 7) ∈ e₀
    · rcases exists_four_or_five_notMem he₀ h0 h3 (by decide) (by decide) (by decide)
        (by decide) (by decide) with ⟨c, hc45, hce⟩
      have hcne : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 := by rcases hc45 with rfl | rfl <;> decide
      exact ⟨0, h0, 3, h3, by decide, c, 2, 1, hce, h2, h1, by decide, hcne.2.2.1, hcne.2.1,
        brickB_edge_02_perm hcne.1 hcne.2.1 hcne.2.2.1 rfl,
        brickB_edge_13_perm hcne.1 hcne.2.1 hcne.2.2.2 (by ext x; simp; tauto)⟩
    · rcases exists_mem_ne_single he₀ 0 with ⟨j, hj, hj0⟩
      exact ⟨0, h0, j, hj, hj0.symm, 3, 2, 1, h3, h2, h1, by decide, by decide, by decide,
        brickB_edge_02_perm (by decide) (by decide) (by decide) rfl,
        brickB_edge_13_perm hj0 (fun h ↦ h1 (h ▸ hj)) (fun h ↦ h3 (h ▸ hj))
          (by ext x; simp; tauto)⟩
  · by_cases h1 : (1 : Fin 7) ∈ e₀
    · have h3 : (3 : Fin 7) ∉ e₀ := fun h3 ↦
        hnot (mem_brickBTemplate_edges_iff.mpr ⟨he₀, Or.inr (Or.inl ⟨h1, h3, h0⟩)⟩)
      by_cases h2 : (2 : Fin 7) ∈ e₀
      · rcases exists_four_or_five_notMem he₀ h1 h2 (by decide) (by decide) (by decide)
          (by decide) (by decide) with ⟨c, hc45, hce⟩
        have hcne : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 := by rcases hc45 with rfl | rfl <;> decide
        exact ⟨1, h1, 2, h2, by decide, c, 3, 0, hce, h3, h0, by decide, hcne.2.2.2, hcne.1,
          brickB_edge_13_perm hcne.1 hcne.2.1 hcne.2.2.2 rfl,
          brickB_edge_02_perm hcne.1 hcne.2.1 hcne.2.2.1 (by ext x; simp; tauto)⟩
      · rcases exists_mem_ne_single he₀ 1 with ⟨j, hj, hj1⟩
        exact ⟨1, h1, j, hj, hj1.symm, 2, 3, 0, h2, h3, h0, by decide, by decide, by decide,
          brickB_edge_13_perm (by decide) (by decide) (by decide) rfl,
          brickB_edge_02_perm (fun h ↦ h0 (h ▸ hj)) hj1 (fun h ↦ h2 (h ▸ hj))
            (by ext x; simp; tauto)⟩
    · have h23 : (2 : Fin 7) ∈ e₀ ∨ (3 : Fin 7) ∈ e₀ := by
        by_contra! hn23
        have hsub : e₀ ⊆ {4, 5, 6} := fun s hs ↦ by
          fin_cases s <;> first | exact absurd hs h0 | exact absurd hs h1 |
            exact absurd hs hn23.1 | exact absurd hs hn23.2 | simp
        have hEq : e₀ = {4, 5, 6} := eq_of_subset_of_card_le hsub (by rw [he₀]; decide)
        exact hnot (mem_brickBTemplate_edges_iff.mpr ⟨he₀, Or.inr (Or.inr (by simp [hEq]))⟩)
      by_cases h2 : (2 : Fin 7) ∈ e₀
      · by_cases h3 : (3 : Fin 7) ∈ e₀
        · rcases exists_four_or_five_notMem he₀ h2 h3 (by decide) (by decide) (by decide)
            (by decide) (by decide) with ⟨c, hc45, hce⟩
          have hcne : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 := by rcases hc45 with rfl | rfl <;> decide
          exact ⟨2, h2, 3, h3, by decide, c, 0, 1, hce, h0, h1, by decide, hcne.1, hcne.2.1,
            brickB_edge_02_perm hcne.1 hcne.2.1 hcne.2.2.1 (by ext x; simp; tauto),
            brickB_edge_13_perm hcne.1 hcne.2.1 hcne.2.2.2 (by ext x; simp; tauto)⟩
        · rcases exists_mem_ne_single he₀ 2 with ⟨j, hj, hj2⟩
          exact ⟨2, h2, j, hj, hj2.symm, 3, 0, 1, h3, h0, h1, by decide, by decide, by decide,
            brickB_edge_02_perm (s := 3) (by decide) (by decide) (by decide)
              (by ext x; simp; tauto),
            brickB_edge_13_perm (fun h ↦ h0 (h ▸ hj)) (fun h ↦ h1 (h ▸ hj)) (fun h ↦ h3 (h ▸ hj))
              (by ext x; simp; tauto)⟩
      · have h3 : (3 : Fin 7) ∈ e₀ := h23.resolve_left h2
        rcases exists_mem_ne_single he₀ 3 with ⟨j, hj, hj3⟩
        exact ⟨3, h3, j, hj, hj3.symm, 2, 1, 0, h2, h1, h0, by decide, by decide, by decide,
          brickB_edge_13_perm (s := 2) (by decide) (by decide) (by decide) (by ext x; simp; tauto),
          brickB_edge_02_perm (fun h ↦ h0 (h ▸ hj)) (fun h ↦ h1 (h ▸ hj)) (fun h ↦ h2 (h ▸ hj))
            (by ext x; simp; tauto)⟩

private lemma brickATemplate_hub_link_edges :
    ({0, 4, 2} : Finset (Fin 6)) ∈ brickATemplate.edges ∧
      ({1, 4, 3} : Finset (Fin 6)) ∈ brickATemplate.edges := by decide

private lemma brickBTemplate_hub_link_edges :
    ({0, 4, 2} : Finset (Fin 7)) ∈ brickBTemplate.edges ∧
      ({1, 4, 3} : Finset (Fin 7)) ∈ brickBTemplate.edges := by decide

private lemma brickATemplate_exists_hubX : ∀ u : Fin 6, u ≠ 0 → u ≠ 1 →
    ∃ w : Fin 6, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ u ∧ ({u, 0, w} : Finset (Fin 6)) ∈ brickATemplate.edges := by
  decide

private lemma brickATemplate_exists_hubY : ∀ u : Fin 6, u ≠ 0 → u ≠ 1 →
    ∃ w : Fin 6, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ u ∧ ({u, 1, w} : Finset (Fin 6)) ∈ brickATemplate.edges := by
  decide

private lemma brickBTemplate_exists_hubX : ∀ u : Fin 7, u ≠ 0 → u ≠ 1 →
    ∃ w : Fin 7, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ u ∧ ({u, 0, w} : Finset (Fin 7)) ∈ brickBTemplate.edges := by
  decide

private lemma brickBTemplate_exists_hubY : ∀ u : Fin 7, u ≠ 0 → u ≠ 1 →
    ∃ w : Fin 7, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ u ∧ ({u, 1, w} : Finset (Fin 7)) ∈ brickBTemplate.edges := by
  decide

private lemma brickATemplate_pair_hubX :
    ∀ a b : Fin 6, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → a ≠ b → ∃ u' ∈ ({a, b} : Finset (Fin 6)),
      ∃ w : Fin 6, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ a ∧ w ≠ b ∧
        ({u', 0, w} : Finset (Fin 6)) ∈ brickATemplate.edges := by decide

private lemma brickBTemplate_pair_hubX :
    ∀ a b : Fin 7, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → a ≠ b → ∃ u' ∈ ({a, b} : Finset (Fin 7)),
      ∃ w : Fin 7, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ a ∧ w ≠ b ∧
        ({u', 0, w} : Finset (Fin 7)) ∈ brickBTemplate.edges := by decide

/-! #### Lifted Link Helpers on `UpperBoundVert` -/

private lemma brickHypergraph_subset_union {aCount bCount : ℕ} (k : BrickIdx aCount bCount) :
    (brickHypergraph k).edges ⊆ (brickUnionHypergraph aCount bCount).edges :=
  fun _ he ↦ mem_brickUnionHypergraph_iff_exists_brickIdx.mpr ⟨k, he⟩

private lemma exists_hub_link_in_brick {aCount bCount : ℕ} (k : BrickIdx aCount bCount) :
    ∃ c w₁ w₂ : UpperBoundVert aCount bCount,
      brickOf c = some k ∧ brickOf w₁ = some k ∧ brickOf w₂ = some k ∧
      w₁ ≠ w₂ ∧ c ≠ w₁ ∧ c ≠ w₂ ∧
      ({.hubX, c, w₁} : Finset (UpperBoundVert aCount bCount)) ∈
        (brickUnionHypergraph aCount bCount).edges ∧
      ({.hubY, c, w₂} : Finset (UpperBoundVert aCount bCount)) ∈
        (brickUnionHypergraph aCount bCount).edges := by
  rcases k with i | j
  · refine ⟨brickAEmb i 4, brickAEmb i 2, brickAEmb i 3, rfl, rfl, rfl,
      (brickAEmb i).injective.ne (by decide), (brickAEmb i).injective.ne (by decide),
      (brickAEmb i).injective.ne (by decide),
      brickHypergraph_subset_union (.inl i) (mem_mapEmb_edges_iff.mpr
        ⟨{0, 4, 2}, brickATemplate_hub_link_edges.1,
          by simp only [brickEmb, map_insert, map_singleton, brickAEmb_zero]⟩),
      brickHypergraph_subset_union (.inl i) (mem_mapEmb_edges_iff.mpr
        ⟨{1, 4, 3}, brickATemplate_hub_link_edges.2,
          by simp only [brickEmb, map_insert, map_singleton, brickAEmb_one]⟩)⟩
  · refine ⟨brickBEmb j 4, brickBEmb j 2, brickBEmb j 3, rfl, rfl, rfl,
      (brickBEmb j).injective.ne (by decide), (brickBEmb j).injective.ne (by decide),
      (brickBEmb j).injective.ne (by decide),
      brickHypergraph_subset_union (.inr j) (mem_mapEmb_edges_iff.mpr
        ⟨{0, 4, 2}, brickBTemplate_hub_link_edges.1,
          by simp only [brickEmb, map_insert, map_singleton, brickBEmb_zero]⟩),
      brickHypergraph_subset_union (.inr j) (mem_mapEmb_edges_iff.mpr
        ⟨{1, 4, 3}, brickBTemplate_hub_link_edges.2,
          by simp only [brickEmb, map_insert, map_singleton, brickBEmb_one]⟩)⟩

private lemma mem_range_brickEmb_of_vert {aCount bCount : ℕ} {k : BrickIdx aCount bCount}
    {v : UpperBoundVert aCount bCount} (hv : v = .hubX ∨ v = .hubY ∨ brickOf v = some k) :
    ∃ s : Fin (brickArity k), brickEmb k s = v := by
  rcases hv with rfl | rfl | hvk
  · exact ⟨bIdx k 0 (by decide), brickEmb_zero k⟩
  · exact ⟨bIdx k 1 (by decide), brickEmb_one k⟩
  · rcases k with i | j <;> cases v
    · cases hvk
    · cases hvk
    · rename_i i' s
      obtain rfl : i' = i := Sum.inl.inj (Option.some.inj hvk)
      exact ⟨⟨s.1 + 2, by change s.1 + 2 < 6; omega⟩, rfl⟩
    · cases hvk
    · cases hvk
    · cases hvk
    · cases hvk
    · rename_i j' s
      obtain rfl : j' = j := Sum.inr.inj (Option.some.inj hvk)
      exact ⟨⟨s.1 + 2, by change s.1 + 2 < 7; omega⟩, rfl⟩

private lemma pullback_finset_of_range {U V : Type*} [Finite U] (f : U ↪ V)
    {e : Finset V} (hrange : ∀ v ∈ e, ∃ s : U, f s = v) :
    ∃ e₀ : Finset U, e₀.map f = e := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  refine ⟨univ.filter (fun s ↦ f s ∈ e), ?_⟩
  ext v; simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨s, hs, hsv⟩ ↦ hsv ▸ hs, fun hv ↦ let ⟨s, hs⟩ := hrange v hv; ⟨s, hs.symm ▸ hv, hs⟩⟩

private lemma embeds_insertEdge_mapEmb {U V : Type*} [DecidableEq U] [DecidableEq V]
    {B : UniformHypergraph 3 U} {H : UniformHypergraph 3 V} (f : U ↪ V)
    (hsubB : (B.mapEmb f).edges ⊆ H.edges) {e₀ : Finset U} (he₀ : #e₀ = 3)
    (hemb : (looseCycle 3 3).Embeds (B.insertEdge e₀ he₀)) :
    (looseCycle 3 3).Embeds (H.insertEdge (e₀.map f) (by simpa using he₀)) := by
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  refine embeds_iff.mpr ⟨f ∘ g, isEmbed_iff.mpr ⟨f.injective.comp hginj,
    isHom_iff.mpr fun s hs ↦ ?_⟩⟩
  have himg : s.image (f ∘ g) = (s.image g).map f := by
    ext v; simp only [mem_image, Finset.mem_map, Function.comp_apply]
    exact ⟨fun ⟨a, ha, hv⟩ ↦ ⟨g a, ⟨a, ha, rfl⟩, hv⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, hv⟩ ↦ ⟨a, ha, hv⟩⟩
  rw [himg, mem_insertEdge_edges_iff]
  rcases mem_insertEdge_edges_iff.mp ((isHom_iff.mp hghom) s hs) with hEq | hmem
  · exact Or.inl (congrArg (Finset.map f) hEq)
  · exact Or.inr (hsubB (mem_mapEmb_edges_iff.mpr ⟨s.image g, hmem, rfl⟩))

private lemma embeds_insertEdge_of_single_brick {aCount bCount : ℕ} (k : BrickIdx aCount bCount)
    {e : Finset (UpperBoundVert aCount bCount)} (he : #e = 3)
    (hnot : e ∉ (brickUnionHypergraph aCount bCount).edges)
    (hnohubs : ¬ ({.hubX, .hubY} : Finset (UpperBoundVert aCount bCount)) ⊆ e)
    (hsub : ∀ v ∈ e, v = .hubX ∨ v = .hubY ∨ brickOf v = some k) :
    (looseCycle 3 3).Embeds ((brickUnionHypergraph aCount bCount).insertEdge e he) := by
  rcases pullback_finset_of_range (brickEmb k)
    (fun v hv ↦ mem_range_brickEmb_of_vert (hsub v hv)) with ⟨e₀, rfl⟩
  have he₀ : #e₀ = 3 := by simpa using he
  have hnot₀ : e₀ ∉ (brickTemplate k).edges := fun hmem ↦
    hnot (brickHypergraph_subset_union k (mem_mapEmb_edges_iff.mpr ⟨e₀, hmem, rfl⟩))
  refine embeds_insertEdge_mapEmb (brickEmb k) (brickHypergraph_subset_union k) he₀ ?_
  cases k with
  | inl i =>
      refine brickATemplate_embeds_insertEdge he₀ (fun h01 ↦ hnohubs ?_) hnot₀
      exact pair_subset_iff.mpr ⟨Finset.mem_map.mpr ⟨0, (pair_subset_iff.mp h01).1, rfl⟩,
        Finset.mem_map.mpr ⟨1, (pair_subset_iff.mp h01).2, rfl⟩⟩
  | inr j =>
      refine brickBTemplate_embeds_insertEdge he₀ (fun h01 ↦ hnohubs ?_) hnot₀
      exact pair_subset_iff.mpr ⟨Finset.mem_map.mpr ⟨0, (pair_subset_iff.mp h01).1, rfl⟩,
        Finset.mem_map.mpr ⟨1, (pair_subset_iff.mp h01).2, rfl⟩⟩

private lemma slot_ne_zero_one {aCount bCount : ℕ} {k : BrickIdx aCount bCount}
    {s : Fin (brickArity k)} (h : brickOf (brickEmb k s) = some k) :
    s.1 ≠ 0 ∧ s.1 ≠ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hs : s = bIdx k 0 (by decide) := Fin.ext h0
    rw [hs, brickEmb_zero] at h; simp [brickOf] at h
  · have hs : s = bIdx k 1 (by decide) := Fin.ext h1
    rw [hs, brickEmb_one] at h; simp [brickOf] at h

private lemma exists_hub_edge_of_brickOf {aCount bCount : ℕ}
    {u : UpperBoundVert aCount bCount} {k : BrickIdx aCount bCount} (hu : brickOf u = some k)
    (useY : Bool) :
    ∃ w : UpperBoundVert aCount bCount,
      brickOf w = some k ∧ w ≠ u ∧
      ({u, cond useY .hubY .hubX, w} : Finset (UpperBoundVert aCount bCount)) ∈
        (brickUnionHypergraph aCount bCount).edges := by
  rcases mem_range_brickEmb_of_vert (Or.inr (Or.inr hu)) with ⟨s, rfl⟩
  rcases slot_ne_zero_one hu with ⟨hs0, hs1⟩
  rcases k with i | j <;> cases useY
  · rcases brickATemplate_exists_hubX s (Fin.ne_of_val_ne hs0) (Fin.ne_of_val_ne hs1) with
      ⟨w₀, hw0, hw1, hws, hmem⟩
    exact ⟨brickAEmb i w₀, brickOf_brickEmb_of_ne (.inl i) (Fin.val_ne_of_ne hw0)
      (Fin.val_ne_of_ne hw1), (brickAEmb i).injective.ne hws,
      brickHypergraph_subset_union (.inl i) (mem_mapEmb_edges_iff.mpr
        ⟨{s, 0, w₀}, hmem, by simp [brickEmb, map_insert, map_singleton]⟩)⟩
  · rcases brickATemplate_exists_hubY s (Fin.ne_of_val_ne hs0) (Fin.ne_of_val_ne hs1) with
      ⟨w₀, hw0, hw1, hws, hmem⟩
    exact ⟨brickAEmb i w₀, brickOf_brickEmb_of_ne (.inl i) (Fin.val_ne_of_ne hw0)
      (Fin.val_ne_of_ne hw1), (brickAEmb i).injective.ne hws,
      brickHypergraph_subset_union (.inl i) (mem_mapEmb_edges_iff.mpr
        ⟨{s, 1, w₀}, hmem, by simp [brickEmb, map_insert, map_singleton]⟩)⟩
  · rcases brickBTemplate_exists_hubX s (Fin.ne_of_val_ne hs0) (Fin.ne_of_val_ne hs1) with
      ⟨w₀, hw0, hw1, hws, hmem⟩
    exact ⟨brickBEmb j w₀, brickOf_brickEmb_of_ne (.inr j) (Fin.val_ne_of_ne hw0)
      (Fin.val_ne_of_ne hw1), (brickBEmb j).injective.ne hws,
      brickHypergraph_subset_union (.inr j) (mem_mapEmb_edges_iff.mpr
        ⟨{s, 0, w₀}, hmem, by simp [brickEmb, map_insert, map_singleton]⟩)⟩
  · rcases brickBTemplate_exists_hubY s (Fin.ne_of_val_ne hs0) (Fin.ne_of_val_ne hs1) with
      ⟨w₀, hw0, hw1, hws, hmem⟩
    exact ⟨brickBEmb j w₀, brickOf_brickEmb_of_ne (.inr j) (Fin.val_ne_of_ne hw0)
      (Fin.val_ne_of_ne hw1), (brickBEmb j).injective.ne hws,
      brickHypergraph_subset_union (.inr j) (mem_mapEmb_edges_iff.mpr
        ⟨{s, 1, w₀}, hmem, by simp [brickEmb, map_insert, map_singleton]⟩)⟩

private lemma exists_hubX_edge_of_pair_brickOf {aCount bCount : ℕ}
    {a b : UpperBoundVert aCount bCount} {k : BrickIdx aCount bCount}
    (ha : brickOf a = some k) (hb : brickOf b = some k) (hab : a ≠ b) :
    ∃ u' ∈ ({a, b} : Finset (UpperBoundVert aCount bCount)), ∃ w : UpperBoundVert aCount bCount,
      brickOf w = some k ∧ w ≠ a ∧ w ≠ b ∧
      ({u', .hubX, w} : Finset (UpperBoundVert aCount bCount)) ∈
        (brickUnionHypergraph aCount bCount).edges := by
  rcases mem_range_brickEmb_of_vert (Or.inr (Or.inr ha)) with ⟨sa, rfl⟩
  rcases mem_range_brickEmb_of_vert (Or.inr (Or.inr hb)) with ⟨sb, rfl⟩
  rcases slot_ne_zero_one ha with ⟨hsa0, hsa1⟩
  rcases slot_ne_zero_one hb with ⟨hsb0, hsb1⟩
  have hsab : sa ≠ sb := fun h ↦ hab (congrArg (brickEmb k) h)
  rcases k with i | j
  · rcases brickATemplate_pair_hubX sa sb (Fin.ne_of_val_ne hsa0) (Fin.ne_of_val_ne hsa1)
      (Fin.ne_of_val_ne hsb0) (Fin.ne_of_val_ne hsb1) hsab with
      ⟨u₀, hu₀, w₀, hw0, hw1, hwa, hwb, hmem⟩
    refine ⟨brickAEmb i u₀, ?_, brickAEmb i w₀,
      brickOf_brickEmb_of_ne (.inl i) (Fin.val_ne_of_ne hw0) (Fin.val_ne_of_ne hw1),
      (brickAEmb i).injective.ne hwa, (brickAEmb i).injective.ne hwb,
      brickHypergraph_subset_union (.inl i) (mem_mapEmb_edges_iff.mpr
        ⟨{u₀, 0, w₀}, hmem, by simp [brickEmb, map_insert, map_singleton]⟩)⟩
    rcases mem_insert.mp hu₀ with rfl | hu₀'
    · exact mem_insert_self _ _
    · rw [mem_singleton.mp hu₀']; exact mem_insert_of_mem (mem_singleton_self _)
  · rcases brickBTemplate_pair_hubX sa sb (Fin.ne_of_val_ne hsa0) (Fin.ne_of_val_ne hsa1)
      (Fin.ne_of_val_ne hsb0) (Fin.ne_of_val_ne hsb1) hsab with
      ⟨u₀, hu₀, w₀, hw0, hw1, hwa, hwb, hmem⟩
    refine ⟨brickBEmb j u₀, ?_, brickBEmb j w₀,
      brickOf_brickEmb_of_ne (.inr j) (Fin.val_ne_of_ne hw0) (Fin.val_ne_of_ne hw1),
      (brickBEmb j).injective.ne hwa, (brickBEmb j).injective.ne hwb,
      brickHypergraph_subset_union (.inr j) (mem_mapEmb_edges_iff.mpr
        ⟨{u₀, 0, w₀}, hmem, by simp [brickEmb, map_insert, map_singleton]⟩)⟩
    rcases mem_insert.mp hu₀ with rfl | hu₀'
    · exact mem_insert_self _ _
    · rw [mem_singleton.mp hu₀']; exact mem_insert_of_mem (mem_singleton_self _)

private lemma exists_brickIdx_ne_option {aCount bCount : ℕ} (h : 2 ≤ aCount + bCount)
    (o : Option (BrickIdx aCount bCount)) :
    ∃ k : BrickIdx aCount bCount, o ≠ some k := by
  have hcard : 2 ≤ Fintype.card (BrickIdx aCount bCount) := by
    simpa [Fintype.card_sum, Fintype.card_fin] using h
  rcases Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (BrickIdx aCount bCount))
    with ⟨k₁, k₂, hne⟩
  by_cases ho : o = some k₁
  · exact ⟨k₂, fun h₂ ↦ hne (Option.some.inj (ho.symm.trans h₂))⟩
  · exact ⟨k₁, ho⟩

private lemma exists_unique_brick_among_three {α : Type*} {p q r : α}
    (hnotall : ¬ (p = q ∧ p = r)) :
    (r ≠ p ∧ r ≠ q) ∨ (q ≠ p ∧ q ≠ r) ∨ (p ≠ q ∧ p ≠ r) := by
  classical
  by_cases hpq : p = q
  · exact Or.inl ⟨fun hrp ↦ hnotall ⟨hpq, hrp.symm⟩,
      fun hrq ↦ hnotall ⟨hpq, hpq.trans hrq.symm⟩⟩
  · by_cases hpr : p = r
    · exact Or.inr (Or.inl ⟨Ne.symm hpq, fun hqr ↦ hpq (hpr.trans hqr.symm)⟩)
    · by_cases hqr : q = r
      · exact Or.inr (Or.inr ⟨hpq, hpr⟩)
      · exact Or.inl ⟨Ne.symm hpr, Ne.symm hqr⟩

private lemma one_hub_cross_brick_link {aCount bCount : ℕ}
    {e : Finset (UpperBoundVert aCount bCount)} (he : #e = 3)
    (hsingle : ∀ k : BrickIdx aCount bCount, ∃ v ∈ e,
      v ≠ .hubX ∧ v ≠ .hubY ∧ brickOf v ≠ some k)
    (useY : Bool)
    (hhub_in : cond useY (.hubX : UpperBoundVert aCount bCount) .hubY ∈ e)
    (hhub_out : cond useY (.hubY : UpperBoundVert aCount bCount) .hubX ∉ e) :
    ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ ∃ c w₁ w₂ : UpperBoundVert aCount bCount,
      c ∉ e ∧ w₁ ∉ e ∧ w₂ ∉ e ∧ w₁ ≠ w₂ ∧ c ≠ w₁ ∧ c ≠ w₂ ∧
      ({u, c, w₁} : Finset (UpperBoundVert aCount bCount)) ∈
        (brickUnionHypergraph aCount bCount).edges ∧
      ({v, c, w₂} : Finset (UpperBoundVert aCount bCount)) ∈
        (brickUnionHypergraph aCount bCount).edges := by
  have hhub_none : ∀ {w : UpperBoundVert aCount bCount},
      w ≠ cond useY .hubX .hubY → w ≠ cond useY .hubY .hubX → brickOf w ≠ none := by
    intro w h1 h2 hn
    cases useY <;> rcases brickOf_eq_none_iff.mp hn with rfl | rfl <;> contradiction
  have hne_hubIn : ∀ {w : UpperBoundVert aCount bCount} {k : BrickIdx aCount bCount},
      brickOf w = some k → w ≠ cond useY .hubX .hubY := by
    intro w k hwk; cases useY
    · exact ne_hubY_of_brickOf_eq_some hwk
    · exact ne_hubX_of_brickOf_eq_some hwk
  have hne_hubOut : ∀ {w : UpperBoundVert aCount bCount} {k : BrickIdx aCount bCount},
      brickOf w = some k → w ≠ cond useY .hubY .hubX := by
    intro w k hwk; cases useY
    · exact ne_hubX_of_brickOf_eq_some hwk
    · exact ne_hubY_of_brickOf_eq_some hwk
  obtain ⟨u, hue, huIn⟩ : ∃ u ∈ e, u ≠ cond useY .hubX .hubY := by
    rcases one_lt_card.mp (by omega : 1 < #e) with ⟨a, ha, b, hb, hab⟩
    by_cases haIn : a = cond useY .hubX .hubY
    · exact ⟨b, hb, haIn ▸ hab.symm⟩
    · exact ⟨a, ha, haIn⟩
  rcases card_three_unpack he hhub_in hue huIn.symm with ⟨v, hve, hvIn, hvu, heeq⟩
  rcases Option.ne_none_iff_exists'.mp
    (hhub_none huIn (fun h ↦ hhub_out (by rw [← h]; exact hue))) with ⟨ku, hku⟩
  rcases Option.ne_none_iff_exists'.mp
    (hhub_none hvIn (fun h ↦ hhub_out (by rw [← h]; exact hve))) with ⟨kv, hkv⟩
  have hkuv : ku ≠ kv := fun hEq ↦ by
    rcases hsingle ku with ⟨w, hwe, hwx, hwy, hwku⟩
    rw [heeq] at hwe
    rcases mem_insert.mp hwe with rfl | hwe'
    · cases useY <;> contradiction
    · rcases mem_insert.mp hwe' with rfl | hwe''
      · exact hwku hku
      · exact hwku ((mem_singleton.mp hwe'') ▸ hEq ▸ hkv)
  rcases exists_hub_edge_of_brickOf hku useY with ⟨w₁, hw₁k, hw₁u, hw₁edge⟩
  rcases exists_hub_edge_of_brickOf hkv useY with ⟨w₂, hw₂k, hw₂v, hw₂edge⟩
  have hw₁e : w₁ ∉ e := by
    rw [heeq]; simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne_hubIn hw₁k, hw₁u, fun h ↦ hkuv (Option.some.inj (hw₁k.symm.trans (h ▸ hkv)))⟩
  have hw₂e : w₂ ∉ e := by
    rw [heeq]; simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne_hubIn hw₂k, fun h ↦ hkuv (Option.some.inj (hku.symm.trans (h ▸ hw₂k))), hw₂v⟩
  exact ⟨u, hue, v, hve, hvu.symm, cond useY .hubY .hubX, w₁, w₂, hhub_out, hw₁e, hw₂e,
    fun h ↦ hkuv (Option.some.inj (hw₁k.symm.trans (h ▸ hw₂k))),
    (hne_hubOut hw₁k).symm, (hne_hubOut hw₂k).symm, hw₁edge, hw₂edge⟩

private lemma no_hub_cross_brick_link {aCount bCount : ℕ}
    {a b z : UpperBoundVert aCount bCount} {ka kb kz : BrickIdx aCount bCount}
    (hab : a ≠ b) (ha : brickOf a = some ka) (hb : brickOf b = some kb) (hz : brickOf z = some kz)
    (hkza : kz ≠ ka) (hkzb : kz ≠ kb) :
    ∃ u ∈ ({a, b, z} : Finset (UpperBoundVert aCount bCount)),
      ∃ v ∈ ({a, b, z} : Finset (UpperBoundVert aCount bCount)), u ≠ v ∧
        ∃ c w₁ w₂ : UpperBoundVert aCount bCount,
          c ∉ ({a, b, z} : Finset (UpperBoundVert aCount bCount)) ∧
          w₁ ∉ ({a, b, z} : Finset (UpperBoundVert aCount bCount)) ∧
          w₂ ∉ ({a, b, z} : Finset (UpperBoundVert aCount bCount)) ∧
          w₁ ≠ w₂ ∧ c ≠ w₁ ∧ c ≠ w₂ ∧
          ({u, c, w₁} : Finset (UpperBoundVert aCount bCount)) ∈
            (brickUnionHypergraph aCount bCount).edges ∧
          ({v, c, w₂} : Finset (UpperBoundVert aCount bCount)) ∈
            (brickUnionHypergraph aCount bCount).edges := by
  have hce : (.hubX : UpperBoundVert aCount bCount) ∉ ({a, b, z} : Finset _) := by
    simp [ne_hubX_of_brickOf_eq_some ha, ne_hubX_of_brickOf_eq_some hb,
      ne_hubX_of_brickOf_eq_some hz, eq_comm]
  rcases exists_hub_edge_of_brickOf hz false with ⟨w₂, hw₂k, hw₂z, hw₂edge⟩
  have hw₂e : w₂ ∉ ({a, b, z} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hkza (Option.some.inj (hw₂k.symm.trans (h ▸ ha))),
      fun h ↦ hkzb (Option.some.inj (hw₂k.symm.trans (h ▸ hb))), hw₂z⟩
  obtain ⟨u', hu'e, hu'k, w₁, hw₁k, hw₁e, hw₁edge⟩ :
      ∃ u' ∈ ({a, b, z} : Finset _), brickOf u' = some ka ∧
        ∃ w₁, brickOf w₁ = some ka ∧ w₁ ∉ ({a, b, z} : Finset _) ∧
          ({u', .hubX, w₁} : Finset _) ∈ (brickUnionHypergraph aCount bCount).edges := by
    by_cases hkab : ka = kb
    · subst hkab
      rcases exists_hubX_edge_of_pair_brickOf ha hb hab with
        ⟨u', hu'ab, w₁, hw₁k, hw₁a, hw₁b, hw₁edge⟩
      refine ⟨u', ?_, ?_, w₁, hw₁k, ?_, hw₁edge⟩
      · rcases mem_insert.mp hu'ab with rfl | hu'b <;> [simp; (rw [mem_singleton.mp hu'b]; simp)]
      · rcases mem_insert.mp hu'ab with rfl | hu'b
        · exact ha
        · rw [mem_singleton.mp hu'b]; exact hb
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hw₁a, hw₁b, fun h ↦ hkza (Option.some.inj (hz.symm.trans (h ▸ hw₁k)))⟩
    · rcases exists_hub_edge_of_brickOf ha false with ⟨w₁, hw₁k, hw₁a, hw₁edge⟩
      refine ⟨a, by simp, ha, w₁, hw₁k, ?_, hw₁edge⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hw₁a, fun h ↦ hkab (Option.some.inj (hw₁k.symm.trans (h ▸ hb))),
        fun h ↦ hkza (Option.some.inj (hz.symm.trans (h ▸ hw₁k)))⟩
  exact ⟨u', hu'e, z, by simp, fun h ↦ hkza (Option.some.inj (hz.symm.trans (h ▸ hu'k))),
    .hubX, w₁, w₂, hce, hw₁e, hw₂e,
    fun h ↦ hkza (Option.some.inj (hw₂k.symm.trans (h ▸ hw₁k))),
    (ne_hubX_of_brickOf_eq_some hw₁k).symm, (ne_hubX_of_brickOf_eq_some hw₂k).symm,
    hw₁edge, hw₂edge⟩

/-- Whenever `2 ≤ aCount + bCount`, the brick union `brickUnionHypergraph aCount bCount` is
`C_3^{(3)}`-saturated. -/
theorem brickUnionHypergraph_isSaturated {aCount bCount : ℕ} (h : 2 ≤ aCount + bCount) :
    (brickUnionHypergraph aCount bCount).IsSaturated (looseCycle 3 3) := by
  have hfree := not_embeds_looseCycle_brickUnionHypergraph aCount bCount
  rw [isSaturated_iff]
  refine ⟨hfree, fun e he hnot ↦ ?_⟩
  by_cases hhubs : ({.hubX, .hubY} : Finset (UpperBoundVert aCount bCount)) ⊆ e
  · rcases card_three_unpack he (pair_subset_iff.mp hhubs).1 (pair_subset_iff.mp hhubs).2
      hubX_ne_hubY with ⟨z, _, _, _, rfl⟩
    rcases exists_brickIdx_ne_option h (brickOf z) with ⟨k, hzk⟩
    rcases exists_hub_link_in_brick k with ⟨c, w₁, w₂, hck, hw₁k, hw₂k, hw₁₂, hcw₁, hcw₂, h1, h2⟩
    have hnotmem : ∀ {v : UpperBoundVert aCount bCount}, brickOf v = some k →
        v ∉ ({.hubX, .hubY, z} : Finset (UpperBoundVert aCount bCount)) := fun hvk ↦ by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ne_hubX_of_brickOf_eq_some hvk, ne_hubY_of_brickOf_eq_some hvk,
        fun hvz ↦ hzk (hvz ▸ hvk)⟩
    exact (looseCycle_three_three_embeds_insertEdge_iff hfree he).mpr
      ⟨.hubX, by simp, .hubY, by simp, hubX_ne_hubY, c, w₁, w₂,
        hnotmem hck, hnotmem hw₁k, hnotmem hw₂k, hw₁₂, hcw₁, hcw₂, h1, h2⟩
  · by_cases hsingle : ∃ k : BrickIdx aCount bCount,
        ∀ v ∈ e, v = .hubX ∨ v = .hubY ∨ brickOf v = some k
    · rcases hsingle with ⟨k, hk⟩
      exact embeds_insertEdge_of_single_brick k he hnot hhubs hk
    · push Not at hsingle
      rw [looseCycle_three_three_embeds_insertEdge_iff hfree he]
      by_cases hx : (.hubX : UpperBoundVert aCount bCount) ∈ e
      · exact one_hub_cross_brick_link he hsingle true hx
          (fun hy ↦ hhubs (pair_subset_iff.mpr ⟨hx, hy⟩))
      · by_cases hy : (.hubY : UpperBoundVert aCount bCount) ∈ e
        · exact one_hub_cross_brick_link he hsingle false hy hx
        · have hnh : ∀ {v : UpperBoundVert aCount bCount}, v ∈ e → ∃ kv, brickOf v = some kv :=
            fun hve ↦ Option.ne_none_iff_exists'.mp fun hn ↦
              (brickOf_eq_none_iff.mp hn).elim (fun h ↦ hx (h ▸ hve)) (fun h ↦ hy (h ▸ hve))
          rcases one_lt_card.mp (by omega : 1 < #e) with ⟨p, hp, q, hq, hpq⟩
          rcases card_three_unpack he hp hq hpq with ⟨r, hr, hrp, hrq, heeq⟩
          rcases hnh hp, hnh hq, hnh hr with ⟨⟨kp, hkp⟩, ⟨kq, hkq⟩, ⟨kr, hkr⟩⟩
          have hnotall : ¬ (kp = kq ∧ kp = kr) := fun ⟨h12, h13⟩ ↦ by
            rcases hsingle kp with ⟨w, hwe, _, _, hwkp⟩
            rw [heeq] at hwe
            rcases mem_insert.mp hwe with rfl | hwe'
            · exact hwkp hkp
            · rcases mem_insert.mp hwe' with rfl | hwe''
              · exact hwkp (h12 ▸ hkq)
              · exact hwkp ((mem_singleton.mp hwe'') ▸ h13 ▸ hkr)
          rcases exists_unique_brick_among_three hnotall with ⟨hr1, hr2⟩ | ⟨hq1, hq2⟩ | ⟨hp1, hp2⟩
          · rw [heeq]; exact no_hub_cross_brick_link hpq hkp hkq hkr hr1 hr2
          · rw [show e = {p, r, q} by rw [heeq]; ext w; simp; tauto]
            exact no_hub_cross_brick_link hrp.symm hkp hkr hkq hq1 hq2
          · rw [show e = {q, r, p} by rw [heeq]; ext w; simp; tauto]
            exact no_hub_cross_brick_link hrq.symm hkq hkr hkp hp1 hp2

end BrickSaturation

/-! ### 5. Transport to `Fin n`, Mod-`4` Edge Counts, and Saturation Upper Bounds -/

section UpperBoundGraph

/-- Mod-`4` offset `c = (n - 2) % 4 + 2 ∈ {2, 3, 4, 5}` in the decomposition `n = 4 * m + c`. -/
def upperBoundModOffset (n : ℕ) : ℕ := (n - 2) % 4 + 2

/-- Definitional unfolding of `upperBoundModOffset n`. -/
lemma upperBoundModOffset_def (n : ℕ) : upperBoundModOffset n = (n - 2) % 4 + 2 := by rfl

/-- Total brick count `m = (n - 2) / 4` in the decomposition `n = 4 * m + c`. -/
def upperBoundBrickTotal (n : ℕ) : ℕ := (n - 2) / 4

/-- Definitional unfolding of `upperBoundBrickTotal n`. -/
lemma upperBoundBrickTotal_def (n : ℕ) : upperBoundBrickTotal n = (n - 2) / 4 := by rfl

/-- Number `m + 2 - c` of `A`-bricks in the `n`-vertex upper-bound construction. -/
def upperBoundACount (n : ℕ) : ℕ := upperBoundBrickTotal n + 2 - upperBoundModOffset n

/-- Definitional unfolding of `upperBoundACount n`. -/
lemma upperBoundACount_def (n : ℕ) :
    upperBoundACount n = upperBoundBrickTotal n + 2 - upperBoundModOffset n := by rfl

/-- Number `c - 2` of `B`-bricks in the `n`-vertex upper-bound construction. -/
def upperBoundBCount (n : ℕ) : ℕ := upperBoundModOffset n - 2

/-- Definitional unfolding of `upperBoundBCount n`. -/
lemma upperBoundBCount_def (n : ℕ) : upperBoundBCount n = upperBoundModOffset n - 2 := by rfl

/-- For `14 ≤ n`, `2 + 4 * upperBoundACount n + 5 * upperBoundBCount n = n`. -/
theorem card_upperBoundParams {n : ℕ} (hn : 14 ≤ n) :
    2 + 4 * upperBoundACount n + 5 * upperBoundBCount n = n := by
  rw [upperBoundACount_def, upperBoundBCount_def, upperBoundBrickTotal_def, upperBoundModOffset_def]
  omega

/-- For `14 ≤ n`, the total number of bricks `upperBoundACount n + upperBoundBCount n` equals
`upperBoundBrickTotal n` and is at least `3`. -/
theorem three_le_upperBoundACount_add_upperBoundBCount {n : ℕ} (hn : 14 ≤ n) :
    3 ≤ upperBoundACount n + upperBoundBCount n := by
  rw [upperBoundACount_def, upperBoundBCount_def, upperBoundBrickTotal_def, upperBoundModOffset_def]
  omega

/-- The `n`-vertex `3`-uniform hypergraph `upperBoundGraph n` on `Fin n`, transporting
`brickUnionHypergraph (upperBoundACount n) (upperBoundBCount n)` to `Fin n` for `14 ≤ n` (and
taking `empty 3 (Fin n)` for `n < 14`). -/
def upperBoundGraph (n : ℕ) : UniformHypergraph 3 (Fin n) :=
  if hn : 14 ≤ n then
    (brickUnionHypergraph (upperBoundACount n) (upperBoundBCount n)).mapEquiv
      ((upperBoundVertEquivFin (upperBoundACount n) (upperBoundBCount n)).trans
        (finCongr (card_upperBoundParams hn)))
  else
    empty 3 (Fin n)

/-- Definitional unfolding of `upperBoundGraph n`. -/
lemma upperBoundGraph_def (n : ℕ) :
    upperBoundGraph n =
      if hn : 14 ≤ n then
        (brickUnionHypergraph (upperBoundACount n) (upperBoundBCount n)).mapEquiv
          ((upperBoundVertEquivFin (upperBoundACount n) (upperBoundBCount n)).trans
            (finCongr (card_upperBoundParams hn)))
      else
        empty 3 (Fin n) := by rfl

/-- For `14 ≤ n`, `#(upperBoundGraph n).edges = 6 * upperBoundACount n + 9 * upperBoundBCount n`. -/
theorem card_edges_upperBoundGraph {n : ℕ} (hn : 14 ≤ n) :
    #(upperBoundGraph n).edges = 6 * upperBoundACount n + 9 * upperBoundBCount n := by
  rw [upperBoundGraph_def]
  simp only [hn, ↓reduceDIte, card_edges_mapEquiv, card_edges_brickUnionHypergraph]

/-- Exact `ℕ` edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 0`. -/
theorem card_edges_upperBoundGraph_mod_zero {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 0) :
    2 * #(upperBoundGraph n).edges = 3 * n ∧ #(upperBoundGraph n).edges = 3 * n / 2 := by
  rw [card_edges_upperBoundGraph hn, upperBoundACount_def, upperBoundBCount_def,
    upperBoundBrickTotal_def, upperBoundModOffset_def]; omega

/-- Exact `ℕ` edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 1`. -/
theorem card_edges_upperBoundGraph_mod_one {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 1) :
    2 * #(upperBoundGraph n).edges = 3 * n + 3 ∧ #(upperBoundGraph n).edges = (3 * n + 3) / 2 := by
  rw [card_edges_upperBoundGraph hn, upperBoundACount_def, upperBoundBCount_def,
    upperBoundBrickTotal_def, upperBoundModOffset_def]; omega

/-- Exact `ℕ` edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 2`. -/
theorem card_edges_upperBoundGraph_mod_two {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 2) :
    2 * #(upperBoundGraph n).edges + 6 = 3 * n ∧ #(upperBoundGraph n).edges = 3 * n / 2 - 3 := by
  rw [card_edges_upperBoundGraph hn, upperBoundACount_def, upperBoundBCount_def,
    upperBoundBrickTotal_def, upperBoundModOffset_def]; omega

/-- Exact `ℕ` edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 3`. -/
theorem card_edges_upperBoundGraph_mod_three {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 3) :
    2 * #(upperBoundGraph n).edges + 3 = 3 * n ∧ #(upperBoundGraph n).edges = (3 * n - 3) / 2 := by
  rw [card_edges_upperBoundGraph hn, upperBoundACount_def, upperBoundBCount_def,
    upperBoundBrickTotal_def, upperBoundModOffset_def]; omega

/-- Real-cast edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 0`. -/
theorem cast_card_edges_upperBoundGraph_mod_zero {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 0) :
    (#(upperBoundGraph n).edges : ℝ) = (3 / 2 : ℝ) * n := by
  have h2 : (2 : ℝ) * #(upperBoundGraph n).edges = 3 * n := by
    exact_mod_cast (card_edges_upperBoundGraph_mod_zero hn hm).1
  linarith

/-- Real-cast edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 1`. -/
theorem cast_card_edges_upperBoundGraph_mod_one {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 1) :
    (#(upperBoundGraph n).edges : ℝ) = (3 / 2 : ℝ) * n + 3 / 2 := by
  have h2 : (2 : ℝ) * #(upperBoundGraph n).edges = 3 * n + 3 := by
    exact_mod_cast (card_edges_upperBoundGraph_mod_one hn hm).1
  linarith

/-- Real-cast edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 2`. -/
theorem cast_card_edges_upperBoundGraph_mod_two {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 2) :
    (#(upperBoundGraph n).edges : ℝ) = (3 / 2 : ℝ) * n - 3 := by
  have h2 : (2 : ℝ) * #(upperBoundGraph n).edges + 6 = 3 * n := by
    exact_mod_cast (card_edges_upperBoundGraph_mod_two hn hm).1
  linarith

/-- Real-cast edge count of `upperBoundGraph n` when `14 ≤ n` and `n % 4 = 3`. -/
theorem cast_card_edges_upperBoundGraph_mod_three {n : ℕ} (hn : 14 ≤ n) (hm : n % 4 = 3) :
    (#(upperBoundGraph n).edges : ℝ) = (3 / 2 : ℝ) * n - 3 / 2 := by
  have h2 : (2 : ℝ) * #(upperBoundGraph n).edges + 3 = 3 * n := by
    exact_mod_cast (card_edges_upperBoundGraph_mod_three hn hm).1
  linarith

private lemma two_mul_card_edges_upperBoundGraph_le {n : ℕ} (hn : 14 ≤ n) :
    2 * #(upperBoundGraph n).edges ≤ 3 * n + 3 := by
  rw [card_edges_upperBoundGraph hn, upperBoundACount_def, upperBoundBCount_def,
    upperBoundBrickTotal_def, upperBoundModOffset_def]; omega

private lemma three_mul_le_two_mul_card_edges_upperBoundGraph {n : ℕ} (hn : 14 ≤ n) :
    3 * n ≤ 2 * #(upperBoundGraph n).edges + 6 := by
  rw [card_edges_upperBoundGraph hn, upperBoundACount_def, upperBoundBCount_def,
    upperBoundBrickTotal_def, upperBoundModOffset_def]; omega

/-- The edge count of `upperBoundGraph n` satisfies
`(#(upperBoundGraph n).edges : ℝ) - (3 / 2 : ℝ) * n = O(1)` as `n → ∞`. -/
theorem card_edges_upperBoundGraph_sub_isBigO :
    (fun n : ℕ ↦ (#(upperBoundGraph n).edges : ℝ) - (3 / 2 : ℝ) * n) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨14, fun n hn ↦ ?_⟩)
  have hhi : (2 : ℝ) * #(upperBoundGraph n).edges ≤ 3 * n + 3 := by
    exact_mod_cast two_mul_card_edges_upperBoundGraph_le hn
  have hlo : 3 * (n : ℝ) ≤ (2 : ℝ) * #(upperBoundGraph n).edges + 6 := by
    exact_mod_cast three_mul_le_two_mul_card_edges_upperBoundGraph hn
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]; constructor <;> linarith

/-- For every `n ≥ 14`, `upperBoundGraph n` is `C_3^{(3)}`-saturated on `Fin n`. -/
theorem upperBoundGraph_isSaturated {n : ℕ} (hn : 14 ≤ n) :
    (upperBoundGraph n).IsSaturated (looseCycle 3 3) := by
  rw [upperBoundGraph_def]
  simp only [hn, ↓reduceDIte]
  have h2 : 2 ≤ upperBoundACount n + upperBoundBCount n :=
    le_trans (by decide : 2 ≤ 3) (three_le_upperBoundACount_add_upperBoundBCount hn)
  exact ((brickUnionHypergraph (upperBoundACount n) (upperBoundBCount n)).isoMapEquiv _
    ).isSaturated_iff.mp (brickUnionHypergraph_isSaturated h2)

/-- For every `n ≥ 14`, `2 * (looseCycle 3 3).saturationNumber n ≤ 3 * n + 3`. -/
theorem two_mul_saturationNumber_looseCycle_three_three_le {n : ℕ} (hn : 14 ≤ n) :
    2 * (looseCycle 3 3).saturationNumber n ≤ 3 * n + 3 :=
  (Nat.mul_le_mul_left 2 (saturationNumber_le_of_isSaturated (upperBoundGraph_isSaturated hn))
    ).trans (two_mul_card_edges_upperBoundGraph_le hn)

/-- For every `n ≥ 14`,
`((looseCycle 3 3).saturationNumber n : ℝ) ≤ (3 / 2 : ℝ) * n + 3 / 2`. -/
theorem saturationNumber_looseCycle_three_three_le_three_halves_add {n : ℕ} (hn : 14 ≤ n) :
    ((looseCycle 3 3).saturationNumber n : ℝ) ≤ (3 / 2 : ℝ) * n + 3 / 2 := by
  have h2 : (2 : ℝ) * ((looseCycle 3 3).saturationNumber n : ℝ) ≤ 3 * (n : ℝ) + 3 := by
    exact_mod_cast two_mul_saturationNumber_looseCycle_three_three_le hn
  linarith

/-- Crude linear upper bound used in the discharging lower-bound setup: for every `n ≥ 14`,
`(looseCycle 3 3).saturationNumber n ≤ 2 * n`. -/
theorem saturationNumber_looseCycle_three_three_le_two_mul {n : ℕ} (hn : 14 ≤ n) :
    (looseCycle 3 3).saturationNumber n ≤ 2 * n := by
  have h2 := two_mul_saturationNumber_looseCycle_three_three_le hn
  omega

/-- Uniform linear upper bound across all `n : ℕ`: there exists `C : ℝ` such that
`((looseCycle 3 3).saturationNumber n : ℝ) ≤ (3 / 2 : ℝ) * n + C` for every `n : ℕ`. -/
theorem exists_const_saturationNumber_looseCycle_three_three_le :
    ∃ C : ℝ, ∀ n : ℕ, ((looseCycle 3 3).saturationNumber n : ℝ) ≤ (3 / 2 : ℝ) * n + C := by
  refine ⟨((13 : ℕ).choose 3 : ℝ), fun n ↦ ?_⟩
  by_cases hn : 14 ≤ n
  · have h14 := saturationNumber_looseCycle_three_three_le_three_halves_add hn
    have hc : (3 / 2 : ℝ) ≤ ((13 : ℕ).choose 3 : ℝ) := by
      rw [show (13 : ℕ).choose 3 = 286 by decide]; linarith
    linarith
  · have hsat : (looseCycle 3 3).saturationNumber n ≤ (13 : ℕ).choose 3 :=
      (saturationNumber_le_choose edges_looseCycle_three_three_nonempty n).trans
        (Nat.choose_le_choose 3 (by omega))
    have hsatR : ((looseCycle 3 3).saturationNumber n : ℝ) ≤ ((13 : ℕ).choose 3 : ℝ) := by
      exact_mod_cast hsat
    have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) * n := by positivity
    linarith

/-- Asymptotic `O(1)` upper bound formulation: there exists `g : ℕ → ℝ` with
`g =O[Filter.atTop] 1` such that
`((looseCycle 3 3).saturationNumber n : ℝ) ≤ (3 / 2 : ℝ) * n + g n` for every `n : ℕ`. -/
theorem exists_isBigO_saturationNumber_looseCycle_three_three_le :
    ∃ g : ℕ → ℝ, g =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, ((looseCycle 3 3).saturationNumber n : ℝ) ≤ (3 / 2 : ℝ) * n + g n := by
  rcases exists_const_saturationNumber_looseCycle_three_three_le with ⟨C, hC⟩
  refine ⟨fun _ ↦ C, isBigO_const_const C one_ne_zero Filter.atTop, hC⟩

end UpperBoundGraph

end Papers.arxiv_2202_07149

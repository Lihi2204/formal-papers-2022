module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Witczak, "Some remarks on
anti-topological spaces", arXiv:2202.10013 (v2), https://arxiv.org/abs/2202.10013v2.
Original paper copyright (c) 2022 Tomasz Witczak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2202_10013.Defs

import Mathlib.Tactic.FinCases

/-!
# Examples of Anti-Topological Spaces

This module formalizes the remaining ten concrete and parametric examples of anti-topological
spaces from Section 2, Example 2.2 (`main.tex`, items (2)–(11), lines 152–173) of Tomasz Witczak,
*Some remarks on anti-topological spaces* (`arXiv:2202.10013v2`), complementing the four-element
chain `Papers.arxiv_2202_10013.finFourChainSets` (item (1)) in `Papers.arxiv_2202_10013.Defs`.

Each example is modeled on its canonical carrier (`Fin 2`, `Fin 5`, infinite types including `ℕ+`
and `ℕ`, arbitrary universes `X`, `ℝ`, and the Euclidean plane `EuclideanSpace ℝ (Fin 2)`),
together with its anti-closed family or associated topological space where discussed in the source
and sharp parameter characterizations where boundary exclusions are needed.

## Main declarations

* `Papers.arxiv_2202_10013.finTwoSingletonSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinTwoSingletonSets`,
  `Papers.arxiv_2202_10013.antiCloseds_finTwoSingletonSets`: the singleton anti-topology
  `{{0}, {1}}` on `Fin 2` coinciding with its own family of anti-closed sets.
* `Papers.arxiv_2202_10013.finFivePartSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinFivePartSets`,
  `Papers.arxiv_2202_10013.pairwiseDisjoint_finFivePartSets`,
  `Papers.arxiv_2202_10013.antiCloseds_finFivePartSets`,
  `Papers.arxiv_2202_10013.isOpen_associatedTopology_finFivePartSets_iff`: the three-block partition
  `{{0, 1}, {2, 3}, {4}}` on `Fin 5`, its anti-closed sets, and the eight open sets of its
  associated topology.
* `Papers.arxiv_2202_10013.finiteCardSets`,
  `Papers.arxiv_2202_10013.isAntiTopology_finiteCardSets_of_infinite`,
  `Papers.arxiv_2202_10013.isAntiTopology_finiteCardSets_pnat`,
  `Papers.arxiv_2202_10013.isAntiTopology_finiteCardSets_nat`,
  `Papers.arxiv_2202_10013.ncard_inter_lt_of_mem_finiteCardSets`,
  `Papers.arxiv_2202_10013.lt_ncard_union_of_mem_finiteCardSets`: finite subsets of fixed positive
  cardinality `k` on an infinite universe, with intersection and union cardinality bounds.
* `Papers.arxiv_2202_10013.pnatSingletonSets`,
  `Papers.arxiv_2202_10013.pnatSingletonSets_eq_finiteCardSets_one`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyPNatSingletonSets`: singletons in `ℕ+` as the `k = 1`
  specialization of `Papers.arxiv_2202_10013.finiteCardSets`.
* `Papers.arxiv_2202_10013.singletonSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologySingletonSets`,
  `Papers.arxiv_2202_10013.isAntiTopology_singletonSets_iff`: all singletons on `X`, forming an
  anti-topology if and only if `Nontrivial X`.
* `Papers.arxiv_2202_10013.closedIntervalSets`,
  `Papers.arxiv_2202_10013.mem_closedIntervalSets_iff`,
  `Papers.arxiv_2202_10013.isAntiTopology_closedIntervalSets`: closed intervals in `ℝ` of fixed
  positive length `y`.
* `Papers.arxiv_2202_10013.closedBallSets`,
  `Papers.arxiv_2202_10013.isAntiTopology_closedBallSets`: closed Euclidean balls in
  `EuclideanSpace ℝ (Fin 2)` of fixed positive radius `r`.
* `Papers.arxiv_2202_10013.pnatConsecutiveSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyPNatConsecutiveSets`: consecutive two-element subsets
  `{n, n + 1}` of `ℕ+`.
* `Papers.arxiv_2202_10013.realSignSets`, `Papers.arxiv_2202_10013.instIsAntiTopologyRealSignSets`,
  `Papers.arxiv_2202_10013.iio_inter_ioi_eq_empty_and_notMem_realSignSets`,
  `Papers.arxiv_2202_10013.iio_union_ioi_eq_compl_zero_and_notMem_realSignSets`: the negative and
  positive open rays `{(-∞, 0), (0, ∞)}` in `ℝ`.
* `Papers.arxiv_2202_10013.pairComplSets`,
  `Papers.arxiv_2202_10013.isAntiTopology_pairComplSets`,
  `Papers.arxiv_2202_10013.isAntiTopology_pairComplSets_iff`: the complementary pair `{A, Aᶜ}`,
  forming an anti-topology if and only if `A` is nonempty and proper (`A ≠ Set.univ`).

## Source correspondence

* Section 2, Example 2.2(2) (`main.tex`, line 152):
  `Papers.arxiv_2202_10013.finTwoSingletonSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinTwoSingletonSets`,
  `Papers.arxiv_2202_10013.antiCloseds_finTwoSingletonSets`,
  `Papers.arxiv_2202_10013.singleton_zero_inter_singleton_one_finTwo`, and
  `Papers.arxiv_2202_10013.singleton_zero_union_singleton_one_finTwo`.
* Section 2, Example 2.2(3) (`main.tex`, lines 154–156):
  `Papers.arxiv_2202_10013.finFivePartSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinFivePartSets`,
  `Papers.arxiv_2202_10013.pairwiseDisjoint_finFivePartSets`,
  `Papers.arxiv_2202_10013.inter_eq_empty_of_mem_finFivePartSets`,
  `Papers.arxiv_2202_10013.antiCloseds_finFivePartSets`, and
  `Papers.arxiv_2202_10013.isOpen_associatedTopology_finFivePartSets_iff`.
* Section 2, Example 2.2(4) (`main.tex`, lines 158–159):
  `Papers.arxiv_2202_10013.finiteCardSets`,
  `Papers.arxiv_2202_10013.ncard_inter_lt_of_mem_finiteCardSets`,
  `Papers.arxiv_2202_10013.lt_ncard_union_of_mem_finiteCardSets`,
  `Papers.arxiv_2202_10013.isAntiTopology_finiteCardSets_of_infinite`,
  `Papers.arxiv_2202_10013.isAntiTopology_finiteCardSets_pnat`, and
  `Papers.arxiv_2202_10013.isAntiTopology_finiteCardSets_nat`.
* Section 2, Example 2.2(5) (`main.tex`, lines 160–161):
  `Papers.arxiv_2202_10013.pnatSingletonSets`,
  `Papers.arxiv_2202_10013.pnatSingletonSets_eq_finiteCardSets_one`, and
  `Papers.arxiv_2202_10013.instIsAntiTopologyPNatSingletonSets`.
* Section 2, Example 2.2(6) (`main.tex`, lines 162–163):
  `Papers.arxiv_2202_10013.singletonSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologySingletonSets`, and
  `Papers.arxiv_2202_10013.isAntiTopology_singletonSets_iff`.
* Section 2, Example 2.2(7) (`main.tex`, lines 164–165):
  `Papers.arxiv_2202_10013.closedIntervalSets`,
  `Papers.arxiv_2202_10013.mem_closedIntervalSets_iff`, and
  `Papers.arxiv_2202_10013.isAntiTopology_closedIntervalSets`.
* Section 2, Example 2.2(8) (`main.tex`, lines 166–167):
  `Papers.arxiv_2202_10013.closedBallSets` and
  `Papers.arxiv_2202_10013.isAntiTopology_closedBallSets`.
* Section 2, Example 2.2(9) (`main.tex`, lines 168–169):
  `Papers.arxiv_2202_10013.pnatConsecutiveSets` and
  `Papers.arxiv_2202_10013.instIsAntiTopologyPNatConsecutiveSets`.
* Section 2, Example 2.2(10) (`main.tex`, lines 170–171):
  `Papers.arxiv_2202_10013.realSignSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyRealSignSets`,
  `Papers.arxiv_2202_10013.iio_inter_ioi_eq_empty_and_notMem_realSignSets`, and
  `Papers.arxiv_2202_10013.iio_union_ioi_eq_compl_zero_and_notMem_realSignSets`.
* Section 2, Example 2.2(11) (`main.tex`, lines 172–173):
  `Papers.arxiv_2202_10013.pairComplSets`, `Papers.arxiv_2202_10013.isAntiTopology_pairComplSets`,
  `Papers.arxiv_2202_10013.isAntiTopology_pairComplSets_iff`, and
  `Papers.arxiv_2202_10013.antiCloseds_pairComplSets`.
-/

public section

namespace Papers.arxiv_2202_10013

universe u

/-! ### Two-element singleton anti-topology (`finTwoSingletonSets`) -/

/-- The anti-topology `{{0}, {1}}` of singletons on `Fin 2`. -/
@[expose, nolint defsWithUnderscore]
def finTwoSingletonSets : Set (Set (Fin 2)) :=
  {{0}, {1}}

/-- Unfolding equation for `finTwoSingletonSets`. -/
theorem finTwoSingletonSets_def :
    finTwoSingletonSets = ({{0}, {1}} : Set (Set (Fin 2))) :=
  rfl

@[simp, grind =]
theorem mem_finTwoSingletonSets_iff {U : Set (Fin 2)} :
    U ∈ finTwoSingletonSets ↔ U = {0} ∨ U = {1} := by
  simp [finTwoSingletonSets]

/-- `finTwoSingletonSets` is an anti-topology on `Fin 2`. -/
instance instIsAntiTopologyFinTwoSingletonSets : IsAntiTopology finTwoSingletonSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_finTwoSingletonSets_iff]
    rintro (h | h)
    · have h0 := Set.ext_iff.mp h 0; simp at h0
    · have h1 := Set.ext_iff.mp h 1; simp at h1
  · rw [mem_finTwoSingletonSets_iff]
    rintro (h | h)
    · have h1 := Set.ext_iff.mp h 1; simp at h1
    · have h0 := Set.ext_iff.mp h 0; simp at h0
  · rintro A hA B hB hAB hsub
    rw [mem_finTwoSingletonSets_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hAB rfl
    · have h0 := hsub (Set.mem_singleton (0 : Fin 2)); simp at h0
    · have h1 := hsub (Set.mem_singleton (1 : Fin 2)); simp at h1
    · exact hAB rfl

/-- The family of anti-closed sets of `finTwoSingletonSets` coincides with `finTwoSingletonSets`
itself. -/
theorem antiCloseds_finTwoSingletonSets :
    antiCloseds finTwoSingletonSets = finTwoSingletonSets := by
  have hc0 : ({0} : Set (Fin 2))ᶜ = {1} := by ext x; fin_cases x <;> simp
  have hc1 : ({1} : Set (Fin 2))ᶜ = {0} := by ext x; fin_cases x <;> simp
  ext F
  simp only [mem_antiCloseds_iff, mem_finTwoSingletonSets_iff]
  constructor
  · rintro (h | h)
    · right; rw [← compl_compl F, h, hc0]
    · left; rw [← compl_compl F, h, hc1]
  · rintro (rfl | rfl)
    · right; exact hc0
    · left; exact hc1

/-- On `Fin 2`, the intersection `{0} ∩ {1}` is `∅` and lies outside `finTwoSingletonSets`. -/
theorem singleton_zero_inter_singleton_one_finTwo :
    ({0} : Set (Fin 2)) ∩ {1} = ∅ ∧ (∅ : Set (Fin 2)) ∉ finTwoSingletonSets :=
  ⟨by ext x; fin_cases x <;> simp, IsAntiTopology.empty_notMem⟩

/-- On `Fin 2`, the union `{0} ∪ {1}` is `Set.univ` and lies outside `finTwoSingletonSets`. -/
theorem singleton_zero_union_singleton_one_finTwo :
    ({0} : Set (Fin 2)) ∪ {1} = Set.univ ∧ (Set.univ : Set (Fin 2)) ∉ finTwoSingletonSets :=
  ⟨by ext x; fin_cases x <;> simp, IsAntiTopology.univ_notMem⟩

/-! ### Five-element three-block partition anti-topology (`finFivePartSets`) -/

/-- The anti-topology `{{0, 1}, {2, 3}, {4}}` partitioning `Fin 5` into three nonempty blocks. -/
@[expose, nolint defsWithUnderscore]
def finFivePartSets : Set (Set (Fin 5)) :=
  {{0, 1}, {2, 3}, {4}}

/-- Unfolding equation for `finFivePartSets`. -/
theorem finFivePartSets_def :
    finFivePartSets = ({{0, 1}, {2, 3}, {4}} : Set (Set (Fin 5))) :=
  rfl

@[simp, grind =]
theorem mem_finFivePartSets_iff {U : Set (Fin 5)} :
    U ∈ finFivePartSets ↔ U = {0, 1} ∨ U = {2, 3} ∨ U = {4} := by
  simp [finFivePartSets]

/-- Distinct members of `finFivePartSets` are pairwise disjoint. -/
theorem pairwiseDisjoint_finFivePartSets : finFivePartSets.PairwiseDisjoint id := by
  intro A hA B hB hAB
  rw [mem_finFivePartSets_iff] at hA hB
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    first | exact absurd rfl hAB | (ext x; fin_cases x <;> simp)

/-- Every intersection of two distinct sets in `finFivePartSets` is empty. -/
theorem inter_eq_empty_of_mem_finFivePartSets {A B : Set (Fin 5)}
    (hA : A ∈ finFivePartSets) (hB : B ∈ finFivePartSets) (hAB : A ≠ B) :
    A ∩ B = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (pairwiseDisjoint_finFivePartSets hA hB hAB)

/-- `finFivePartSets` is an anti-topology on `Fin 5`. -/
instance instIsAntiTopologyFinFivePartSets : IsAntiTopology finFivePartSets := by
  have hempty : (∅ : Set (Fin 5)) ∉ finFivePartSets := by
    rw [mem_finFivePartSets_iff]
    rintro (h | h | h)
    · have h0 := Set.ext_iff.mp h 0; simp at h0
    · have h2 := Set.ext_iff.mp h 2; simp at h2
    · have h4 := Set.ext_iff.mp h 4; simp at h4
  have huniv : (Set.univ : Set (Fin 5)) ∉ finFivePartSets := by
    rw [mem_finFivePartSets_iff]
    rintro (h | h | h)
    · have h4 := Set.ext_iff.mp h 4; simp at h4
    · have h4 := Set.ext_iff.mp h 4; simp at h4
    · have h0 := Set.ext_iff.mp h 0; simp at h0
  refine IsAntiTopology.of_isAntichain hempty huniv ?_
  intro A hA B hB hAB hsub
  have hAempty : A = ∅ := by
    rw [← Set.inter_eq_left.mpr hsub]
    exact inter_eq_empty_of_mem_finFivePartSets hA hB hAB
  exact hempty (hAempty ▸ hA)

/-- Explicit computation of the anti-closed sets of `finFivePartSets`:
`antiCloseds finFivePartSets = {{2, 3, 4}, {0, 1, 4}, {0, 1, 2, 3}}`. -/
theorem antiCloseds_finFivePartSets :
    antiCloseds finFivePartSets = {{2, 3, 4}, {0, 1, 4}, {0, 1, 2, 3}} := by
  have hc01 : ({0, 1} : Set (Fin 5))ᶜ = {2, 3, 4} := by ext x; fin_cases x <;> simp
  have hc23 : ({2, 3} : Set (Fin 5))ᶜ = {0, 1, 4} := by ext x; fin_cases x <;> simp
  have hc4 : ({4} : Set (Fin 5))ᶜ = {0, 1, 2, 3} := by ext x; fin_cases x <;> simp
  ext F
  simp only [mem_antiCloseds_iff, mem_finFivePartSets_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · left; rw [← compl_compl F, h, hc01]
    · right; left; rw [← compl_compl F, h, hc23]
    · right; right; rw [← compl_compl F, h, hc4]
  · rintro (rfl | rfl | rfl)
    · left; exact hc01.symm ▸ compl_compl ({0, 1} : Set (Fin 5))
    · right; left; exact hc23.symm ▸ compl_compl ({2, 3} : Set (Fin 5))
    · right; right; exact hc4.symm ▸ compl_compl ({4} : Set (Fin 5))

/-- Exact description of the eight open sets in the topological space generated by
`finFivePartSets` on `Fin 5`. -/
theorem isOpen_associatedTopology_finFivePartSets_iff {U : Set (Fin 5)} :
    @IsOpen (Fin 5) (associatedTopology finFivePartSets) U ↔
      U = ∅ ∨ U = Set.univ ∨ U = {0, 1} ∨ U = {2, 3} ∨ U = {4} ∨
        U = {0, 1, 2, 3} ∨ U = {0, 1, 4} ∨ U = {2, 3, 4} := by
  constructor
  · intro hU
    rw [associatedTopology_def] at hU
    have hspec : ((0 : Fin 5) ∈ U ↔ (1 : Fin 5) ∈ U) ∧ ((2 : Fin 5) ∈ U ↔ (3 : Fin 5) ∈ U) := by
      induction hU with
      | basic V hV =>
        rw [mem_finFivePartSets_iff] at hV
        rcases hV with rfl | rfl | rfl <;> simp
      | univ => simp
      | inter V W _ _ ihV ihW =>
        exact ⟨and_congr ihV.1 ihW.1, and_congr ihV.2 ihW.2⟩
      | sUnion S _ ihS =>
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rintro ⟨V, hVS, h0⟩; exact ⟨V, hVS, (ihS V hVS).1.mp h0⟩
        · rintro ⟨V, hVS, h1⟩; exact ⟨V, hVS, (ihS V hVS).1.mpr h1⟩
        · rintro ⟨V, hVS, h2⟩; exact ⟨V, hVS, (ihS V hVS).2.mp h2⟩
        · rintro ⟨V, hVS, h3⟩; exact ⟨V, hVS, (ihS V hVS).2.mpr h3⟩
    rcases hspec with ⟨h01, h23⟩
    by_cases h0 : (0 : Fin 5) ∈ U <;> by_cases h2 : (2 : Fin 5) ∈ U <;>
      by_cases h4 : (4 : Fin 5) ∈ U
    · have h1 : (1 : Fin 5) ∈ U := h01.mp h0
      have h3 : (3 : Fin 5) ∈ U := h23.mp h2
      right; left; ext x; fin_cases x <;> simp [*]
    · have h1 : (1 : Fin 5) ∈ U := h01.mp h0
      have h3 : (3 : Fin 5) ∈ U := h23.mp h2
      right; right; right; right; right; left; ext x; fin_cases x <;> simp [*]
    · have h1 : (1 : Fin 5) ∈ U := h01.mp h0
      have h3 : (3 : Fin 5) ∉ U := mt h23.mpr h2
      right; right; right; right; right; right; left; ext x; fin_cases x <;> simp [*]
    · have h1 : (1 : Fin 5) ∈ U := h01.mp h0
      have h3 : (3 : Fin 5) ∉ U := mt h23.mpr h2
      right; right; left; ext x; fin_cases x <;> simp [*]
    · have h1 : (1 : Fin 5) ∉ U := mt h01.mpr h0
      have h3 : (3 : Fin 5) ∈ U := h23.mp h2
      right; right; right; right; right; right; right; ext x; fin_cases x <;> simp [*]
    · have h1 : (1 : Fin 5) ∉ U := mt h01.mpr h0
      have h3 : (3 : Fin 5) ∈ U := h23.mp h2
      right; right; right; left; ext x; fin_cases x <;> simp [*]
    · have h1 : (1 : Fin 5) ∉ U := mt h01.mpr h0
      have h3 : (3 : Fin 5) ∉ U := mt h23.mpr h2
      right; right; right; right; left; ext x; fin_cases x <;> simp [*]
    · have h1 : (1 : Fin 5) ∉ U := mt h01.mpr h0
      have h3 : (3 : Fin 5) ∉ U := mt h23.mpr h2
      left; ext x; fin_cases x <;> simp [*]
  · have h01 : @IsOpen (Fin 5) (associatedTopology finFivePartSets) {0, 1} :=
      isOpen_associatedTopology_of_mem (by simp)
    have h23 : @IsOpen (Fin 5) (associatedTopology finFivePartSets) {2, 3} :=
      isOpen_associatedTopology_of_mem (by simp)
    have h4 : @IsOpen (Fin 5) (associatedTopology finFivePartSets) {4} :=
      isOpen_associatedTopology_of_mem (by simp)
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isOpen_associatedTopology_empty _
    · exact isOpen_associatedTopology_univ _
    · exact h01
    · exact h23
    · exact h4
    · have heq : ({0, 1, 2, 3} : Set (Fin 5)) = {0, 1} ∪ {2, 3} := by
        ext x; fin_cases x <;> simp
      exact heq ▸ isOpen_associatedTopology_union h01 h23
    · have heq : ({0, 1, 4} : Set (Fin 5)) = {0, 1} ∪ {4} := by ext x; fin_cases x <;> simp
      exact heq ▸ isOpen_associatedTopology_union h01 h4
    · have heq : ({2, 3, 4} : Set (Fin 5)) = {2, 3} ∪ {4} := by ext x; fin_cases x <;> simp
      exact heq ▸ isOpen_associatedTopology_union h23 h4

/-! ### Finite subsets of fixed cardinality (`finiteCardSets`) -/

/-- The family of all finite subsets of `X` whose cardinality equals `k`. -/
@[expose, nolint defsWithUnderscore]
def finiteCardSets (X : Type u) (k : ℕ) : Set (Set X) :=
  {A : Set X | A.Finite ∧ A.ncard = k}

/-- Unfolding equation for `finiteCardSets`. -/
theorem finiteCardSets_def (X : Type u) (k : ℕ) :
    finiteCardSets X k = {A : Set X | A.Finite ∧ A.ncard = k} :=
  rfl

@[simp, grind =]
theorem mem_finiteCardSets_iff {X : Type u} {k : ℕ} {A : Set X} :
    A ∈ finiteCardSets X k ↔ A.Finite ∧ A.ncard = k :=
  Iff.rfl

/-- For two distinct sets `A, B ∈ finiteCardSets X k`, their intersection is finite and has
cardinality strictly less than `k`. -/
theorem ncard_inter_lt_of_mem_finiteCardSets {X : Type u} {k : ℕ} {A B : Set X}
    (hA : A ∈ finiteCardSets X k) (hB : B ∈ finiteCardSets X k) (hAB : A ≠ B) :
    (A ∩ B).ncard < k := by
  rcases hA with ⟨hAfin, hAk⟩
  rcases hB with ⟨hBfin, hBk⟩
  have hle : (A ∩ B).ncard ≤ k := hAk ▸ Set.ncard_le_ncard Set.inter_subset_left hAfin
  refine lt_of_le_of_ne hle fun heq ↦ hAB ?_
  have hInterEq : A ∩ B = A :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega) hAfin
  have hsub : A ⊆ B := Set.inter_eq_left.mp hInterEq
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) hBfin

/-- For two distinct sets `A, B ∈ finiteCardSets X k`, their union is finite and has cardinality
strictly greater than `k`. -/
theorem lt_ncard_union_of_mem_finiteCardSets {X : Type u} {k : ℕ} {A B : Set X}
    (hA : A ∈ finiteCardSets X k) (hB : B ∈ finiteCardSets X k) (hAB : A ≠ B) :
    k < (A ∪ B).ncard := by
  rcases hA with ⟨hAfin, hAk⟩
  rcases hB with ⟨hBfin, hBk⟩
  have hUfin : (A ∪ B).Finite := hAfin.union hBfin
  have hle : k ≤ (A ∪ B).ncard := hAk ▸ Set.ncard_le_ncard Set.subset_union_left hUfin
  refine lt_of_le_of_ne hle fun heq ↦ hAB ?_
  have hUnionEq : A = A ∪ B :=
    Set.eq_of_subset_of_ncard_le Set.subset_union_left (by omega) hUfin
  have hsub : B ⊆ A := Set.subset_union_right.trans hUnionEq.symm.subset
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hAfin).symm

/-- On any infinite universe `X`, the family `finiteCardSets X k` of finite subsets of positive
cardinality `k` forms an anti-topology. -/
theorem isAntiTopology_finiteCardSets_of_infinite {X : Type u} [Infinite X] {k : ℕ}
    (hk : 0 < k) : IsAntiTopology (finiteCardSets X k) := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · simp [hk.ne]
  · rintro ⟨hfin, -⟩
    exact Set.infinite_univ hfin
  · rintro A ⟨-, hAk⟩ B ⟨hBfin, hBk⟩ hAB hsub
    exact hAB (Set.eq_of_subset_of_ncard_le hsub (by omega) hBfin)

/-- For every positive natural number `k : ℕ+`, the family `finiteCardSets ℕ+ k` of finite subsets
of `ℕ+` of cardinality `k` forms an anti-topology. -/
theorem isAntiTopology_finiteCardSets_pnat (k : ℕ+) :
    IsAntiTopology (finiteCardSets ℕ+ k) :=
  isAntiTopology_finiteCardSets_of_infinite k.pos

/-- For every positive `k : ℕ`, the family `finiteCardSets ℕ k` of finite subsets of `ℕ` of
cardinality `k` forms an anti-topology. -/
theorem isAntiTopology_finiteCardSets_nat {k : ℕ} (hk : 0 < k) :
    IsAntiTopology (finiteCardSets ℕ k) :=
  isAntiTopology_finiteCardSets_of_infinite hk

/-! ### Singletons of positive natural numbers (`pnatSingletonSets`) -/

/-- The family `{{n} | n : ℕ+}` of all singleton subsets of `ℕ+`. -/
@[expose, nolint defsWithUnderscore]
def pnatSingletonSets : Set (Set ℕ+) :=
  Set.range singleton

/-- Unfolding equation for `pnatSingletonSets`. -/
theorem pnatSingletonSets_def :
    pnatSingletonSets = Set.range (singleton : ℕ+ → Set ℕ+) :=
  rfl

@[simp, grind =]
theorem mem_pnatSingletonSets_iff {U : Set ℕ+} :
    U ∈ pnatSingletonSets ↔ ∃ n : ℕ+, U = {n} := by
  simp [pnatSingletonSets, eq_comm]

/-- The family `pnatSingletonSets` coincides with the `k = 1` specialization of `finiteCardSets`
on `ℕ+`. -/
theorem pnatSingletonSets_eq_finiteCardSets_one :
    pnatSingletonSets = finiteCardSets ℕ+ 1 := by
  ext U
  simp only [mem_pnatSingletonSets_iff, mem_finiteCardSets_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨Set.finite_singleton n, Set.ncard_singleton n⟩
  · rintro ⟨-, hcard⟩
    exact Set.ncard_eq_one.mp hcard

/-- `pnatSingletonSets` is an anti-topology on `ℕ+`. -/
instance instIsAntiTopologyPNatSingletonSets : IsAntiTopology pnatSingletonSets := by
  rw [pnatSingletonSets_eq_finiteCardSets_one]
  exact isAntiTopology_finiteCardSets_pnat 1

/-! ### Singletons on an arbitrary universe (`singletonSets`) -/

/-- The family `{{x} | x : X}` of all singleton subsets of `X`. -/
@[expose, nolint defsWithUnderscore]
def singletonSets (X : Type u) : Set (Set X) :=
  Set.range singleton

/-- Unfolding equation for `singletonSets`. -/
theorem singletonSets_def (X : Type u) :
    singletonSets X = Set.range (singleton : X → Set X) :=
  rfl

@[simp, grind =]
theorem mem_singletonSets_iff {X : Type u} {U : Set X} :
    U ∈ singletonSets X ↔ ∃ x : X, U = {x} := by
  simp [singletonSets, eq_comm]

/-- On any universe `X` with at least two distinct elements, `singletonSets X` forms an
anti-topology. -/
instance instIsAntiTopologySingletonSets (X : Type u) [Nontrivial X] :
    IsAntiTopology (singletonSets X) := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_singletonSets_iff]
    rintro ⟨x, hx⟩
    exact Set.singleton_ne_empty x hx.symm
  · rw [mem_singletonSets_iff]
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := exists_ne x
    have hyu : y ∈ (Set.univ : Set X) := trivial
    rw [hx] at hyu
    exact hy (Set.mem_singleton_iff.mp hyu)
  · rintro A ⟨x, rfl⟩ B ⟨y, rfl⟩ hAB hsub
    exact hAB (congrArg singleton (Set.singleton_subset_singleton.mp hsub))

/-- The family `singletonSets X` of all singletons in `X` forms an anti-topology if and only if
`X` has at least two distinct elements (`Nontrivial X`). -/
theorem isAntiTopology_singletonSets_iff {X : Type u} :
    IsAntiTopology (singletonSets X) ↔ Nontrivial X := by
  constructor
  · intro h
    obtain ⟨x⟩ := h.nonempty_univ
    exact nontrivial_of_isAntiTopology (𝒯 := singletonSets X) ⟨{x}, by simp⟩
  · intro hX
    exact @instIsAntiTopologySingletonSets X hX

/-- On any subsingleton universe `X`, `singletonSets X` fails to be an anti-topology. -/
theorem not_isAntiTopology_singletonSets_of_subsingleton {X : Type u} [Subsingleton X] :
    ¬ IsAntiTopology (singletonSets X) := by
  rw [isAntiTopology_singletonSets_iff]
  exact not_nontrivial X

/-- On the one-element universe `Unit`, `singletonSets Unit` is not an anti-topology because
`{()} = Set.univ`. -/
theorem not_isAntiTopology_singletonSets_unit :
    ¬ IsAntiTopology (singletonSets Unit) :=
  not_isAntiTopology_singletonSets_of_subsingleton

/-! ### Closed real intervals of fixed length (`closedIntervalSets`) -/

/-- The family of closed intervals `[a, b]` in `ℝ` (`a ≤ b`) having length `b - a = y`. -/
@[expose, nolint defsWithUnderscore]
def closedIntervalSets (y : ℝ) : Set (Set ℝ) :=
  {I : Set ℝ | ∃ a b : ℝ, a ≤ b ∧ b - a = y ∧ I = Set.Icc a b}

/-- Unfolding equation for `closedIntervalSets`. -/
theorem closedIntervalSets_def (y : ℝ) :
    closedIntervalSets y = {I : Set ℝ | ∃ a b : ℝ, a ≤ b ∧ b - a = y ∧ I = Set.Icc a b} :=
  rfl

/-- For `0 ≤ y`, a set `I : Set ℝ` belongs to `closedIntervalSets y` if and only if
`I = Set.Icc a (a + y)` for some `a : ℝ`. -/
theorem mem_closedIntervalSets_iff {y : ℝ} (hy : 0 ≤ y) {I : Set ℝ} :
    I ∈ closedIntervalSets y ↔ ∃ a : ℝ, I = Set.Icc a (a + y) := by
  rw [closedIntervalSets_def, Set.mem_ofPred]
  constructor
  · rintro ⟨a, b, -, hba, rfl⟩
    refine ⟨a, ?_⟩
    congr 1
    linarith
  · rintro ⟨a, rfl⟩
    exact ⟨a, a + y, by linarith, by ring, rfl⟩

/-- For every positive length `y > 0`, the family `closedIntervalSets y` of closed intervals of
length `y` in `ℝ` forms an anti-topology. -/
theorem isAntiTopology_closedIntervalSets {y : ℝ} (hy : 0 < y) :
    IsAntiTopology (closedIntervalSets y) := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_closedIntervalSets_iff hy.le]
    rintro ⟨a, ha⟩
    have hmem : a ∈ (∅ : Set ℝ) := ha.symm ▸ Set.left_mem_Icc.mpr (by linarith)
    exact Set.notMem_empty a hmem
  · rw [mem_closedIntervalSets_iff hy.le]
    rintro ⟨a, ha⟩
    have hmem : a - 1 ∈ (Set.univ : Set ℝ) := trivial
    rw [ha, Set.mem_Icc] at hmem
    linarith
  · intro A hA B hB hAB hsub
    rw [mem_closedIntervalSets_iff hy.le] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨c, rfl⟩
    have hleft : c ≤ a := (Set.mem_Icc.mp (hsub (Set.left_mem_Icc.mpr (by linarith)))).1
    have hright : a + y ≤ c + y :=
      (Set.mem_Icc.mp (hsub (Set.right_mem_Icc.mpr (by linarith)))).2
    have hac : a = c := by linarith
    exact hAB (by rw [hac])

/-! ### Closed Euclidean balls of fixed radius (`closedBallSets`) -/

/-- The family of closed Euclidean balls of radius `r` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
def closedBallSets (r : ℝ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {B | ∃ x : EuclideanSpace ℝ (Fin 2), B = Metric.closedBall x r}

/-- Unfolding equation for `closedBallSets`. -/
theorem closedBallSets_def (r : ℝ) :
    closedBallSets r = {B | ∃ x : EuclideanSpace ℝ (Fin 2), B = Metric.closedBall x r} :=
  rfl

@[simp, grind =]
theorem mem_closedBallSets_iff {r : ℝ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ closedBallSets r ↔ ∃ x : EuclideanSpace ℝ (Fin 2), B = Metric.closedBall x r :=
  Iff.rfl

/-- For every positive radius `r > 0`, the family `closedBallSets r` of closed balls of radius `r`
in `EuclideanSpace ℝ (Fin 2)` forms an anti-topology. -/
theorem isAntiTopology_closedBallSets {r : ℝ} (hr : 0 < r) :
    IsAntiTopology (closedBallSets r) := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_closedBallSets_iff]
    rintro ⟨x, hx⟩
    have hmem : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
      hx.symm ▸ Metric.mem_closedBall_self hr.le
    exact Set.notMem_empty x hmem
  · rw [mem_closedBallSets_iff]
    rintro ⟨x, hx⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have hcoord : e₀ 0 = 0 := by rw [h0]; rfl
      simp [e₀] at hcoord
    have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
    let z : EuclideanSpace ℝ (Fin 2) := x + ((2 * r) / ‖e₀‖) • e₀
    have hmem : z ∈ Metric.closedBall x r := by
      rw [← hx]
      exact trivial
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hsub_eq : z - x = ((2 * r) / ‖e₀‖) • e₀ := add_sub_cancel_left x _
    have hscale_pos : 0 < (2 * r) / ‖e₀‖ := div_pos (by linarith) he₀_pos
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos,
      div_mul_cancel₀ (2 * r) he₀_pos.ne'] at hmem
    linarith
  · rintro A ⟨x, rfl⟩ B ⟨y, rfl⟩ hAB hsub
    have hxy : x ≠ y := fun h ↦ hAB (by rw [h])
    let u : EuclideanSpace ℝ (Fin 2) := x - y
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let z : EuclideanSpace ℝ (Fin 2) := x + (r / ‖u‖) • u
    have hscale_pos : 0 < r / ‖u‖ := div_pos hr hu_pos
    have hz_in_x : z ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hzx : z - x = (r / ‖u‖) • u := add_sub_cancel_left x _
      rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos,
        div_mul_cancel₀ r hu_pos.ne']
    have hz_in_y : z ∈ Metric.closedBall y r := hsub hz_in_x
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_in_y
    have hzy : z - y = (1 + r / ‖u‖) • u := by
      dsimp only [z, u]
      rw [add_smul, one_smul, add_sub_right_comm]
    have h1_pos : 0 < 1 + r / ‖u‖ := by linarith
    have hnorm_zy : ‖z - y‖ = ‖u‖ + r := by
      rw [hzy, norm_smul, Real.norm_eq_abs, abs_of_pos h1_pos, add_mul, one_mul,
        div_mul_cancel₀ r hu_pos.ne']
    linarith

/-! ### Consecutive two-element subsets of positive naturals (`pnatConsecutiveSets`) -/

/-- The family `{{n, n + 1} | n : ℕ+}` of consecutive two-element subsets of `ℕ+`. -/
@[expose, nolint defsWithUnderscore]
def pnatConsecutiveSets : Set (Set ℕ+) :=
  {A | ∃ n : ℕ+, A = {n, n + 1}}

/-- Unfolding equation for `pnatConsecutiveSets`. -/
theorem pnatConsecutiveSets_def :
    pnatConsecutiveSets = {A : Set ℕ+ | ∃ n : ℕ+, A = {n, n + 1}} :=
  rfl

@[simp, grind =]
theorem mem_pnatConsecutiveSets_iff {A : Set ℕ+} :
    A ∈ pnatConsecutiveSets ↔ ∃ n : ℕ+, A = {n, n + 1} :=
  Iff.rfl

/-- `pnatConsecutiveSets` is an anti-topology on `ℕ+`. -/
instance instIsAntiTopologyPNatConsecutiveSets : IsAntiTopology pnatConsecutiveSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_pnatConsecutiveSets_iff]
    rintro ⟨n, hn⟩
    have hmem : n ∈ (∅ : Set ℕ+) := hn.symm ▸ Set.mem_insert n {n + 1}
    exact Set.notMem_empty n hmem
  · rw [mem_pnatConsecutiveSets_iff]
    rintro ⟨n, hn⟩
    have hmem : n + 2 ∈ (Set.univ : Set ℕ+) := trivial
    rw [hn, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · have hc := congrArg (fun k : ℕ+ ↦ (k : ℕ)) h1
      simp only [PNat.add_coe, PNat.val_ofNat] at hc
      omega
    · have hc := congrArg (fun k : ℕ+ ↦ (k : ℕ)) h2
      simp only [PNat.add_coe, PNat.val_ofNat] at hc
      omega
  · rintro A ⟨n, rfl⟩ B ⟨m, rfl⟩ hAB hsub
    have hn_mem : n ∈ ({m, m + 1} : Set ℕ+) := hsub (Set.mem_insert n {n + 1})
    have hn1_mem : n + 1 ∈ ({m, m + 1} : Set ℕ+) :=
      hsub (Set.mem_insert_of_mem n (Set.mem_singleton (n + 1)))
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn_mem hn1_mem
    have hnm : (n : ℕ) = m := by
      rcases hn_mem with h1 | h1 <;> rcases hn1_mem with h2 | h2
      · exact congrArg PNat.val h1
      · exact congrArg PNat.val h1
      · have hc1 := congrArg PNat.val h1
        have hc2 := congrArg PNat.val h2
        simp only [PNat.add_coe, PNat.one_coe] at hc1 hc2
        omega
      · have hc2 := congrArg PNat.val h2
        simp only [PNat.add_coe, PNat.one_coe] at hc2
        omega
    exact hAB (by rw [Subtype.ext hnm])

/-! ### Negative and positive open rays in `ℝ` (`realSignSets`) -/

/-- The family `{Set.Iio 0, Set.Ioi 0}` consisting of the strict negative and strict positive rays
in `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def realSignSets : Set (Set ℝ) :=
  {Set.Iio 0, Set.Ioi 0}

/-- Unfolding equation for `realSignSets`. -/
theorem realSignSets_def :
    realSignSets = ({Set.Iio 0, Set.Ioi 0} : Set (Set ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_realSignSets_iff {U : Set ℝ} :
    U ∈ realSignSets ↔ U = Set.Iio 0 ∨ U = Set.Ioi 0 := by
  simp [realSignSets]

/-- `realSignSets` is an anti-topology on `ℝ`. -/
instance instIsAntiTopologyRealSignSets : IsAntiTopology realSignSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_realSignSets_iff]
    rintro (h | h)
    · have hm1 : (-1 : ℝ) ∈ (∅ : Set ℝ) := h.symm ▸ (by norm_num : (-1 : ℝ) < 0)
      exact Set.notMem_empty (-1) hm1
    · have hp1 : (1 : ℝ) ∈ (∅ : Set ℝ) := h.symm ▸ (by norm_num : (0 : ℝ) < 1)
      exact Set.notMem_empty 1 hp1
  · rw [mem_realSignSets_iff]
    rintro (h | h)
    · have h0 : (0 : ℝ) ∈ Set.Iio (0 : ℝ) := h ▸ trivial
      exact lt_irrefl (0 : ℝ) h0
    · have h0 : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := h ▸ trivial
      exact lt_irrefl (0 : ℝ) h0
  · rintro A hA B hB hAB hsub
    rw [mem_realSignSets_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hAB rfl
    · have hm1 : (0 : ℝ) < -1 := hsub (by norm_num : (-1 : ℝ) < 0)
      linarith
    · have hp1 : (1 : ℝ) < 0 := hsub (by norm_num : (0 : ℝ) < 1)
      linarith
    · exact hAB rfl

/-- The intersection `(-∞, 0) ∩ (0, ∞)` is `∅` and does not belong to `realSignSets`. -/
theorem iio_inter_ioi_eq_empty_and_notMem_realSignSets :
    Set.Iio (0 : ℝ) ∩ Set.Ioi 0 = ∅ ∧ (∅ : Set ℝ) ∉ realSignSets := by
  refine ⟨?_, IsAntiTopology.empty_notMem⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hxneg hxpos
  linarith

/-- The union `(-∞, 0) ∪ (0, ∞)` equals `{0}ᶜ` (`ℝ \ {0}`) and does not belong to
`realSignSets`. -/
theorem iio_union_ioi_eq_compl_zero_and_notMem_realSignSets :
    Set.Iio (0 : ℝ) ∪ Set.Ioi 0 = ({0} : Set ℝ)ᶜ ∧ ({0} : Set ℝ)ᶜ ∉ realSignSets := by
  have hunion : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  refine ⟨hunion, ?_⟩
  rw [← hunion]
  refine union_notMem_of_isAntiTopology (by simp) (by simp) ?_
  intro heq
  have hm1 : (-1 : ℝ) ∈ Set.Ioi (0 : ℝ) := heq ▸ (by norm_num : (-1 : ℝ) < 0)
  norm_num [Set.mem_Ioi] at hm1

/-! ### Complementary subset pair (`pairComplSets`) -/

/-- The two-set family `{A, Aᶜ}` generated by a subset `A : Set X` and its complement. -/
@[expose, nolint defsWithUnderscore]
def pairComplSets {X : Type u} (A : Set X) : Set (Set X) :=
  {A, Aᶜ}

/-- Unfolding equation for `pairComplSets`. -/
theorem pairComplSets_def {X : Type u} (A : Set X) :
    pairComplSets A = {A, Aᶜ} :=
  rfl

@[simp, grind =]
theorem mem_pairComplSets_iff {X : Type u} {A U : Set X} :
    U ∈ pairComplSets A ↔ U = A ∨ U = Aᶜ := by
  simp [pairComplSets]

/-- The family `pairComplSets A` is self-dual under `antiCloseds`. -/
theorem antiCloseds_pairComplSets {X : Type u} (A : Set X) :
    antiCloseds (pairComplSets A) = pairComplSets A := by
  ext F
  simp only [mem_antiCloseds_iff, mem_pairComplSets_iff]
  constructor
  · rintro (h | h)
    · right; rw [← compl_compl F, h]
    · left; rw [← compl_compl F, h, compl_compl]
  · rintro (h | h)
    · right; rw [h]
    · left; rw [h, compl_compl]

/-- For any nonempty proper subset `A` of `X` (`A.Nonempty` and `A ≠ Set.univ`), the complementary
pair `pairComplSets A = {A, Aᶜ}` forms an anti-topology on `X`. -/
theorem isAntiTopology_pairComplSets {X : Type u} {A : Set X}
    (hA : A.Nonempty) (hAc : A ≠ Set.univ) : IsAntiTopology (pairComplSets A) := by
  have hAne : A ≠ ∅ := hA.ne_empty
  obtain ⟨x₀, hx₀⟩ := hA
  have : Nonempty X := ⟨x₀⟩
  have hAc_ne : Aᶜ.Nonempty := Set.nonempty_compl.mpr hAc
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_pairComplSets_iff]
    rintro (h | h)
    · exact hAne h.symm
    · exact hAc_ne.ne_empty h.symm
  · rw [mem_pairComplSets_iff]
    rintro (h | h)
    · exact hAc h.symm
    · have hAempty : A = ∅ := by rw [← compl_compl A, ← h, Set.compl_univ]
      exact hAne hAempty
  · intro U hU V hV hUV hsub
    rw [mem_pairComplSets_iff] at hU hV
    rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
    · exact hUV rfl
    · exact hsub hx₀ hx₀
    · obtain ⟨y₀, hy₀⟩ := hAc_ne
      exact hy₀ (hsub hy₀)
    · exact hUV rfl

/-- The family `pairComplSets A = {A, Aᶜ}` forms an anti-topology on `X` if and only if `A` is
nonempty and distinct from `Set.univ`. -/
theorem isAntiTopology_pairComplSets_iff {X : Type u} {A : Set X} :
    IsAntiTopology (pairComplSets A) ↔ A.Nonempty ∧ A ≠ Set.univ := by
  constructor
  · intro h
    have hmem : A ∈ pairComplSets A := by simp
    exact ⟨@nonempty_of_mem_antiTopology X _ h A hmem,
      @ne_univ_of_mem_antiTopology X _ h A hmem⟩
  · rintro ⟨hA, hAc⟩
    exact isAntiTopology_pairComplSets hA hAc

/-- When `A = Set.univ`, `pairComplSets Set.univ = {Set.univ, ∅}` is never an anti-topology. -/
theorem pairComplSets_univ_not_isAntiTopology {X : Type u} :
    ¬ IsAntiTopology (pairComplSets (Set.univ : Set X)) := by
  rw [isAntiTopology_pairComplSets_iff]
  intro h
  exact h.2 rfl

/-- On `Fin 2`, `Set.univ` satisfies `Set.univ.Nonempty` yet `pairComplSets Set.univ` is not an
anti-topology, showing that `A ≠ Set.univ` cannot be omitted. -/
theorem univ_nonempty_and_not_isAntiTopology_pairComplSets_finTwo :
    (Set.univ : Set (Fin 2)).Nonempty ∧
      ¬ IsAntiTopology (pairComplSets (Set.univ : Set (Fin 2))) :=
  ⟨Set.univ_nonempty, pairComplSets_univ_not_isAntiTopology⟩

end Papers.arxiv_2202_10013

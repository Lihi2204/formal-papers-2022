module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Witczak, "Some remarks on
anti-topological spaces", arXiv:2202.10013 (v2), https://arxiv.org/abs/2202.10013v2.
Original paper copyright (c) 2022 Tomasz Witczak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_10013.Defs

import Mathlib.Tactic.FinCases

/-!
# Anti-Interior, Anti-Closure, Pseudo-Anti-Open, Anti-Genuine, and Semi-Open Sets

This module formalizes Section 3 (lines 241–380) of Tomasz Witczak, *Some remarks on
anti-topological spaces* (`arXiv:2202.10013v2`), covering the anti-interior and anti-closure
operators, their fundamental algebraic and order-theoretic properties, their behavior under
intersections and unions, and the resulting classes of pseudo-anti-open, anti-genuine, and
semi-open sets.

Following the paper's explicit observation (Section 3, lines 294, 306, 308–318, and 375–379) that
the basic interior/closure laws apply to any generalized weak structure `𝒯 : Set (Set X)`, we
define `Papers.arxiv_2202_10013.antiInterior`, `Papers.arxiv_2202_10013.antiClosure`,
`Papers.arxiv_2202_10013.IsPseudoAntiOpen`, `Papers.arxiv_2202_10013.IsAntiGenuine`, and
`Papers.arxiv_2202_10013.IsSemiAntiOpen` for an arbitrary family `𝒯 : Set (Set X)` and impose
`[Papers.arxiv_2202_10013.IsAntiTopology 𝒯]` specifically on results whose proofs rely on the
anti-topology axioms.

## Main declarations

* `Papers.arxiv_2202_10013.antiInterior`, `Papers.arxiv_2202_10013.antiClosure`: anti-interior
  `⋃₀ {U | U ⊆ A ∧ U ∈ 𝒯}` and anti-closure `⋂₀ {F | A ⊆ F ∧ F ∈ antiCloseds 𝒯}` with respect to
  a family `𝒯 : Set (Set X)`.
* `Papers.arxiv_2202_10013.antiInterior_subset`,
  `antiInterior_eq_self_of_mem`, `antiInterior_mono`,
  `Papers.arxiv_2202_10013.antiInterior_antiInterior`,
  `Papers.arxiv_2202_10013.subset_antiClosure`,
  `Papers.arxiv_2202_10013.antiClosure_eq_self_of_compl_mem`,
  `Papers.arxiv_2202_10013.antiClosure_mono`, `Papers.arxiv_2202_10013.antiClosure_antiClosure`,
  `Papers.arxiv_2202_10013.compl_antiInterior`, `Papers.arxiv_2202_10013.antiInterior_compl`,
  `Papers.arxiv_2202_10013.mem_antiInterior_iff`, `Papers.arxiv_2202_10013.mem_antiClosure_iff`:
  the twelve fundamental properties of anti-interior and anti-closure.
* `Papers.arxiv_2202_10013.antiInterior_finFourChainSets_zero_one_two`,
  `Papers.arxiv_2202_10013.antiClosure_finFourChainSets_zero_one_two`,
  `Papers.arxiv_2202_10013.sUnion_antiClosedSupersets_finFourChainSets_counterexample`: computation
  of anti-interior and anti-closure on `Papers.arxiv_2202_10013.finFourChainSets` and witness for
  the intersection formulation of anti-closure.
* `Papers.arxiv_2202_10013.antiInterior_inter_subset`,
  `Papers.arxiv_2202_10013.interConverseCounterSets`,
  `Papers.arxiv_2202_10013.not_antiInterior_inter_supseteq_counterexample`: inclusion for the
  anti-interior of a binary intersection and five-point anti-topological counterexample to the
  reverse inclusion.
* `Papers.arxiv_2202_10013.antiInterior_inter_eq_of_inter_closed`,
  `Papers.arxiv_2202_10013.antiInterior_inter_eq_of_isInfraTopology`,
  `Papers.arxiv_2202_10013.antiInterior_iInter_subset`,
  `Papers.arxiv_2202_10013.antiInterior_union_subset`: behavior of anti-interior under intersections
  (including in infra-topologies) and binary unions.
* `Papers.arxiv_2202_10013.IsPseudoAntiOpen`, `Papers.arxiv_2202_10013.IsAntiGenuine`:
  pseudo-anti-open (`antiInterior 𝒯 A = A`) and anti-genuine (`antiInterior 𝒯 A ∈ 𝒯`) sets, together
  with their closure and obstruction properties
  (`Papers.arxiv_2202_10013.antiInterior_notMem_of_sUnion_nontrivial`,
  `Papers.arxiv_2202_10013.not_isAntiGenuine_of_nontrivial_subopens`,
  `Papers.arxiv_2202_10013.isPseudoAntiOpen_of_mem`, `Papers.arxiv_2202_10013.isAntiGenuine_of_mem`,
  `Papers.arxiv_2202_10013.isPseudoAntiOpen_iUnion`,
  `Papers.arxiv_2202_10013.not_isAntiGenuine_inter_of_ne_left`,
  `Papers.arxiv_2202_10013.not_isAntiGenuine_inter_of_ne_right`).
* `Papers.arxiv_2202_10013.IsSemiAntiOpen`, `Papers.arxiv_2202_10013.semiOpenWeakSets`,
  `Papers.arxiv_2202_10013.semiOpenAntiSets`: semi-open sets
  (`A ⊆ antiClosure 𝒯 (antiInterior 𝒯 A)`) and three-point weak-structure and anti-topological
  examples of nonempty semi-open sets with empty interior.

## Source correspondence

* Section 3, Definition 3.1 (lines 245–255): `Papers.arxiv_2202_10013.antiInterior` and
  `Papers.arxiv_2202_10013.antiClosure`.
* Section 3, Example 3.2(1) (`main.tex`, lines 261–263):
  `Papers.arxiv_2202_10013.antiInterior_finFourChainSets_zero_one_two`,
  `Papers.arxiv_2202_10013.antiInterior_finFourChainSets_zero_one_two_notMem`, and
  `Papers.arxiv_2202_10013.antiClosure_finFourChainSets_zero_one_two` (items (2) and (3) of
  Example 3.2, which use the five-point partition and fixed-cardinality families from
  `Examples.lean`, are formalized in `Density.lean`).
* Section 3, Theorem 3.3 (`main.tex`, lines 273–295):
  (1) `Papers.arxiv_2202_10013.antiInterior_subset`,
  (2) `Papers.arxiv_2202_10013.antiInterior_eq_self_of_mem`,
  (3) `Papers.arxiv_2202_10013.antiInterior_mono`,
  (4) `Papers.arxiv_2202_10013.antiInterior_antiInterior`,
  (5) `Papers.arxiv_2202_10013.subset_antiClosure`,
  (6) `Papers.arxiv_2202_10013.antiClosure_eq_self_of_compl_mem` and
  `Papers.arxiv_2202_10013.antiClosure_eq_self_of_mem_antiCloseds`,
  (7) `Papers.arxiv_2202_10013.antiClosure_mono`,
  (8) `Papers.arxiv_2202_10013.antiClosure_antiClosure`,
  (9) `Papers.arxiv_2202_10013.compl_antiInterior`,
  (10) `Papers.arxiv_2202_10013.antiInterior_compl` and `Papers.arxiv_2202_10013.compl_antiClosure`,
  (11) `Papers.arxiv_2202_10013.mem_antiInterior_iff`,
  (12) `Papers.arxiv_2202_10013.mem_antiClosure_iff`.
* Section 3, Lemma 3.4 (`main.tex`, lines 297–304) and line 306 counterexample:
  `Papers.arxiv_2202_10013.antiInterior_inter_subset`,
  `Papers.arxiv_2202_10013.interConverseCounterSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyInterConverseCounterSets`, and
  `Papers.arxiv_2202_10013.not_antiInterior_inter_supseteq_counterexample`.
* Section 3, Remark 3.5 (lines 308–313):
  `Papers.arxiv_2202_10013.antiInterior_inter_eq_of_inter_closed` and
  `Papers.arxiv_2202_10013.antiInterior_inter_eq_of_isInfraTopology`.
* Section 3, Remark 3.6 (lines 315–319): `Papers.arxiv_2202_10013.antiInterior_iInter_subset`.
* Section 3, Lemma 3.7 (lines 321–327): `Papers.arxiv_2202_10013.antiInterior_union_subset`.
* Section 3, Definition 3.8 (lines 331–333): `Papers.arxiv_2202_10013.IsPseudoAntiOpen` and
  `Papers.arxiv_2202_10013.IsAntiGenuine`.
* Section 3, Lemma 3.9 and line 339 (lines 335–339):
  `Papers.arxiv_2202_10013.antiInterior_notMem_of_sUnion_nontrivial`,
  `Papers.arxiv_2202_10013.not_isAntiGenuine_of_nontrivial_subopens`,
  `Papers.arxiv_2202_10013.isPseudoAntiOpen_finFourChainSets_zero_one_two`, and
  `Papers.arxiv_2202_10013.not_isAntiGenuine_finFourChainSets_zero_one_two`.
* Section 3, Lemma 3.10 (lines 343–345): `Papers.arxiv_2202_10013.isPseudoAntiOpen_of_mem`,
  `Papers.arxiv_2202_10013.isAntiGenuine_of_mem`, and
  `Papers.arxiv_2202_10013.isPseudoAntiOpen_and_isAntiGenuine_of_mem`.
* Section 3, Lemma 3.11 (lines 347–353): `Papers.arxiv_2202_10013.isPseudoAntiOpen_iUnion` and
  `Papers.arxiv_2202_10013.isPseudoAntiOpen_sUnion`.
* Section 3, Lemma 3.12 (lines 355–361): `not_isAntiGenuine_inter_of_ne_left`
  and `Papers.arxiv_2202_10013.not_isAntiGenuine_inter_of_ne_right` (the source proof uses only
  `IsAntiGenuine 𝒯 A` and `antiInterior 𝒯 (A ∩ B) ≠ antiInterior 𝒯 A`, so both symmetric
  single-sided strengthenings are formalized).
* Section 3, Definition 3.13 (lines 371–373): `Papers.arxiv_2202_10013.IsSemiAntiOpen`.
* Section 3, Remark 3.14 (lines 375–379): `Papers.arxiv_2202_10013.semiOpenWeakSets`,
  `Papers.arxiv_2202_10013.semiOpenWeakSets_counterexample`,
  `Papers.arxiv_2202_10013.semiOpenAntiSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologySemiOpenAntiSets`, and
  `Papers.arxiv_2202_10013.semiOpenAntiSets_counterexample`.
-/

public section

namespace Papers.arxiv_2202_10013

universe u v

/-! ### Anti-interior, anti-closure, and fundamental properties -/

section AntiInteriorClosure

variable {X : Type u}

/-- The anti-interior of `A` with respect to a set family `𝒯`, defined as the union of all members
of `𝒯` contained in `A`. -/
@[expose, nolint defsWithUnderscore]
def antiInterior (𝒯 : Set (Set X)) (A : Set X) : Set X :=
  ⋃₀ {U : Set X | U ⊆ A ∧ U ∈ 𝒯}

/-- Unfolding equation for `antiInterior`. -/
theorem antiInterior_def (𝒯 : Set (Set X)) (A : Set X) :
    antiInterior 𝒯 A = ⋃₀ {U : Set X | U ⊆ A ∧ U ∈ 𝒯} :=
  rfl

/-- Membership characterization for `antiInterior`: `x ∈ antiInterior 𝒯 A` if and only if there
exists `U ∈ 𝒯` with `x ∈ U` and `U ⊆ A`. -/
theorem mem_antiInterior_iff {𝒯 : Set (Set X)} {A : Set X} {x : X} :
    x ∈ antiInterior 𝒯 A ↔ ∃ U ∈ 𝒯, x ∈ U ∧ U ⊆ A := by
  rw [antiInterior_def, Set.mem_sUnion]
  exact ⟨fun ⟨U, ⟨hUA, hU⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩,
    fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hUA, hU⟩, hxU⟩⟩

/-- The anti-closure of `A` with respect to a set family `𝒯`, defined as the intersection of all
anti-closed sets containing `A`. -/
@[expose, nolint defsWithUnderscore]
def antiClosure (𝒯 : Set (Set X)) (A : Set X) : Set X :=
  ⋂₀ {F : Set X | A ⊆ F ∧ F ∈ antiCloseds 𝒯}

/-- Unfolding equation for `antiClosure`. -/
theorem antiClosure_def (𝒯 : Set (Set X)) (A : Set X) :
    antiClosure 𝒯 A = ⋂₀ {F : Set X | A ⊆ F ∧ F ∈ antiCloseds 𝒯} :=
  rfl

/-- Intersection-membership characterization for `antiClosure`: `x ∈ antiClosure 𝒯 A` if and only
if `x` belongs to every anti-closed set containing `A`. -/
theorem mem_antiClosure_sInter_iff {𝒯 : Set (Set X)} {A : Set X} {x : X} :
    x ∈ antiClosure 𝒯 A ↔ ∀ F ∈ antiCloseds 𝒯, A ⊆ F → x ∈ F := by
  rw [antiClosure_def, Set.mem_sInter]
  exact ⟨fun h F hF hAF ↦ h F ⟨hAF, hF⟩, fun h F ⟨hAF, hF⟩ ↦ h F hF hAF⟩

/-- The anti-interior of `∅` is `∅` for every set family `𝒯`. -/
@[simp]
theorem antiInterior_empty (𝒯 : Set (Set X)) : antiInterior 𝒯 ∅ = ∅ := by
  ext x
  simp only [mem_antiInterior_iff, Set.subset_empty_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro U _ hxU rfl
  exact hxU

/-- The anti-interior of `Set.univ` equals `⋃₀ 𝒯`. -/
theorem antiInterior_univ (𝒯 : Set (Set X)) : antiInterior 𝒯 Set.univ = ⋃₀ 𝒯 := by
  ext x
  simp [mem_antiInterior_iff, Set.mem_sUnion]

/-- The anti-closure of `∅` equals `⋂₀ (antiCloseds 𝒯)`. -/
theorem antiClosure_empty (𝒯 : Set (Set X)) : antiClosure 𝒯 ∅ = ⋂₀ (antiCloseds 𝒯) := by
  ext x
  simp [mem_antiClosure_sInter_iff, Set.mem_sInter]

/-- The anti-closure of `Set.univ` is `Set.univ` for every set family `𝒯`. -/
@[simp]
theorem antiClosure_univ (𝒯 : Set (Set X)) : antiClosure 𝒯 Set.univ = Set.univ := by
  ext x
  simp only [mem_antiClosure_sInter_iff, Set.univ_subset_iff, Set.mem_univ, iff_true]
  rintro F _ rfl
  trivial

/-- The anti-interior of `A` is contained in `A`. -/
theorem antiInterior_subset (𝒯 : Set (Set X)) (A : Set X) : antiInterior 𝒯 A ⊆ A :=
  Set.sUnion_subset fun _ hU ↦ hU.1

/-- Any set `U ∈ 𝒯` contained in `A` is contained in `antiInterior 𝒯 A`. -/
theorem subset_antiInterior_of_mem {𝒯 : Set (Set X)} {U A : Set X}
    (hU : U ∈ 𝒯) (hUA : U ⊆ A) : U ⊆ antiInterior 𝒯 A :=
  Set.subset_sUnion_of_mem ⟨hUA, hU⟩

/-- If `A ∈ 𝒯`, then `antiInterior 𝒯 A = A`. -/
theorem antiInterior_eq_self_of_mem {𝒯 : Set (Set X)} {A : Set X} (hA : A ∈ 𝒯) :
    antiInterior 𝒯 A = A :=
  Set.Subset.antisymm (antiInterior_subset 𝒯 A) (subset_antiInterior_of_mem hA Set.Subset.rfl)

/-- Monotonicity of `antiInterior`: if `A ⊆ B`, then `antiInterior 𝒯 A ⊆ antiInterior 𝒯 B`. -/
theorem antiInterior_mono {𝒯 : Set (Set X)} {A B : Set X} (hAB : A ⊆ B) :
    antiInterior 𝒯 A ⊆ antiInterior 𝒯 B :=
  Set.sUnion_mono fun _ hU ↦ ⟨hU.1.trans hAB, hU.2⟩

/-- Idempotence of `antiInterior`: `antiInterior 𝒯 (antiInterior 𝒯 A) = antiInterior 𝒯 A`. -/
@[simp]
theorem antiInterior_antiInterior (𝒯 : Set (Set X)) (A : Set X) :
    antiInterior 𝒯 (antiInterior 𝒯 A) = antiInterior 𝒯 A := by
  refine Set.Subset.antisymm (antiInterior_subset 𝒯 _) ?_
  rw [antiInterior_def]
  exact Set.sUnion_subset fun U ⟨hUA, hU⟩ ↦
    subset_antiInterior_of_mem hU (subset_antiInterior_of_mem hU hUA)

/-- Every set `A` is contained in its anti-closure `antiClosure 𝒯 A`. -/
theorem subset_antiClosure (𝒯 : Set (Set X)) (A : Set X) : A ⊆ antiClosure 𝒯 A :=
  Set.subset_sInter fun _ hF ↦ hF.1

/-- If `F` is anti-closed and contains `A`, then `antiClosure 𝒯 A ⊆ F`. -/
theorem antiClosure_subset_of_mem_antiCloseds {𝒯 : Set (Set X)} {A F : Set X}
    (hF : F ∈ antiCloseds 𝒯) (hAF : A ⊆ F) : antiClosure 𝒯 A ⊆ F :=
  Set.sInter_subset_of_mem ⟨hAF, hF⟩

/-- If `A` is anti-closed, then `antiClosure 𝒯 A = A`. -/
theorem antiClosure_eq_self_of_mem_antiCloseds {𝒯 : Set (Set X)} {A : Set X}
    (hA : A ∈ antiCloseds 𝒯) : antiClosure 𝒯 A = A :=
  Set.Subset.antisymm (antiClosure_subset_of_mem_antiCloseds hA Set.Subset.rfl)
    (subset_antiClosure 𝒯 A)

/-- If `Aᶜ ∈ 𝒯`, then `antiClosure 𝒯 A = A`. -/
theorem antiClosure_eq_self_of_compl_mem {𝒯 : Set (Set X)} {A : Set X} (hA : Aᶜ ∈ 𝒯) :
    antiClosure 𝒯 A = A :=
  antiClosure_eq_self_of_mem_antiCloseds (mem_antiCloseds_iff.mpr hA)

/-- Monotonicity of `antiClosure`: if `A ⊆ B`, then `antiClosure 𝒯 A ⊆ antiClosure 𝒯 B`. -/
theorem antiClosure_mono {𝒯 : Set (Set X)} {A B : Set X} (hAB : A ⊆ B) :
    antiClosure 𝒯 A ⊆ antiClosure 𝒯 B :=
  Set.sInter_subset_sInter fun _ hF ↦ ⟨hAB.trans hF.1, hF.2⟩

/-- Idempotence of `antiClosure`: `antiClosure 𝒯 (antiClosure 𝒯 A) = antiClosure 𝒯 A`. -/
@[simp]
theorem antiClosure_antiClosure (𝒯 : Set (Set X)) (A : Set X) :
    antiClosure 𝒯 (antiClosure 𝒯 A) = antiClosure 𝒯 A := by
  refine Set.Subset.antisymm ?_ (subset_antiClosure 𝒯 _)
  refine Set.subset_sInter ?_
  rintro F ⟨hAF, hF⟩
  exact antiClosure_subset_of_mem_antiCloseds hF (antiClosure_subset_of_mem_antiCloseds hF hAF)

/-- Complement duality between `antiInterior` and `antiClosure`:
`(antiInterior 𝒯 A)ᶜ = antiClosure 𝒯 Aᶜ`. -/
theorem compl_antiInterior (𝒯 : Set (Set X)) (A : Set X) :
    (antiInterior 𝒯 A)ᶜ = antiClosure 𝒯 Aᶜ := by
  ext x
  rw [Set.mem_compl_iff, mem_antiInterior_iff, mem_antiClosure_sInter_iff]
  constructor
  · intro hx F hF hAcF
    by_contra hxF
    have hFc : Fᶜ ∈ 𝒯 := mem_antiCloseds_iff.mp hF
    have hFcA : Fᶜ ⊆ A := Set.compl_subset_comm.mp hAcF
    exact hx ⟨Fᶜ, hFc, hxF, hFcA⟩
  · rintro hx ⟨U, hU, hxU, hUA⟩
    have hUc : Uᶜ ∈ antiCloseds 𝒯 := compl_mem_antiCloseds_iff.mpr hU
    have hAcUc : Aᶜ ⊆ Uᶜ := Set.compl_subset_compl.mpr hUA
    exact hx Uᶜ hUc hAcUc hxU

/-- The anti-interior of `Aᶜ` equals the complement of `antiClosure 𝒯 A`. -/
theorem antiInterior_compl (𝒯 : Set (Set X)) (A : Set X) :
    antiInterior 𝒯 Aᶜ = (antiClosure 𝒯 A)ᶜ := by
  apply compl_injective
  rw [compl_antiInterior, compl_compl, compl_compl]

/-- The complement of `antiClosure 𝒯 A` equals `antiInterior 𝒯 Aᶜ`. -/
theorem compl_antiClosure (𝒯 : Set (Set X)) (A : Set X) :
    (antiClosure 𝒯 A)ᶜ = antiInterior 𝒯 Aᶜ :=
  (antiInterior_compl 𝒯 A).symm

/-- The anti-closure of `Aᶜ` equals the complement of `antiInterior 𝒯 A`. -/
theorem antiClosure_compl (𝒯 : Set (Set X)) (A : Set X) :
    antiClosure 𝒯 Aᶜ = (antiInterior 𝒯 A)ᶜ :=
  (compl_antiInterior 𝒯 A).symm

/-- Neighborhood characterization of `antiClosure`: `x ∈ antiClosure 𝒯 A` if and only if every
`U ∈ 𝒯` containing `x` has nonempty intersection with `A`. -/
theorem mem_antiClosure_iff {𝒯 : Set (Set X)} {A : Set X} {x : X} :
    x ∈ antiClosure 𝒯 A ↔ ∀ U ∈ 𝒯, x ∈ U → (U ∩ A).Nonempty := by
  rw [← Set.notMem_compl_iff, compl_antiClosure, mem_antiInterior_iff]
  constructor
  · intro hx U hU hxU
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    exact hx ⟨U, hU, hxU, Set.subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hempty)⟩
  · rintro h ⟨U, hU, hxU, hUAc⟩
    rcases h U hU hxU with ⟨y, hyU, hyA⟩
    exact hUAc hyU hyA

end AntiInteriorClosure

/-! ### Four-element chain computations and anti-closure intersection witness -/

/-- The subset `{0, 1, 2}` does not belong to `finFourChainSets`. -/
theorem zero_one_two_notMem_finFourChainSets :
    ({0, 1, 2} : Set (Fin 4)) ∉ finFourChainSets := by
  rw [mem_finFourChainSets_iff]
  rintro (h | h | h)
  · have := Set.ext_iff.mp h 2; simp at this
  · have := Set.ext_iff.mp h 0; simp at this
  · have := Set.ext_iff.mp h 0; simp at this

/-- In `finFourChainSets`, the anti-interior of `{0, 1, 2}` equals `{0, 1, 2}` (`{0, 1} ∪ {1, 2}`).
-/
theorem antiInterior_finFourChainSets_zero_one_two :
    antiInterior finFourChainSets ({0, 1, 2} : Set (Fin 4)) = {0, 1, 2} := by
  refine Set.Subset.antisymm (antiInterior_subset _ _) ?_
  have h01 : ({0, 1} : Set (Fin 4)) ⊆
      antiInterior finFourChainSets ({0, 1, 2} : Set (Fin 4)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have h12 : ({1, 2} : Set (Fin 4)) ⊆
      antiInterior finFourChainSets ({0, 1, 2} : Set (Fin 4)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact h01 (by simp)
  · exact h01 (by simp)
  · exact h12 (by simp)

/-- In `finFourChainSets`, `antiInterior finFourChainSets {0, 1, 2}` is not anti-open, showing that
the anti-interior of a set need not belong to the anti-topology. -/
theorem antiInterior_finFourChainSets_zero_one_two_notMem :
    antiInterior finFourChainSets ({0, 1, 2} : Set (Fin 4)) ∉ finFourChainSets := by
  rw [antiInterior_finFourChainSets_zero_one_two]
  exact zero_one_two_notMem_finFourChainSets

/-- No anti-closed set of `finFourChainSets` contains `{0, 1, 2}`. -/
theorem antiClosedSupersets_finFourChainSets_zero_one_two_eq_empty :
    {F : Set (Fin 4) |
        ({0, 1, 2} : Set (Fin 4)) ⊆ F ∧ F ∈ antiCloseds finFourChainSets} = ∅ := by
  ext F
  simp only [Set.mem_ofPred_eq, mem_antiCloseds_finFourChainSets_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro hsub (rfl | rfl | rfl)
  · have := hsub (by simp : (2 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))); simp at this
  · have := hsub (by simp : (1 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))); simp at this
  · have := hsub (by simp : (0 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))); simp at this

/-- In `finFourChainSets`, the anti-closure of `{0, 1, 2}` is `Set.univ` (`⋂₀ ∅`). -/
theorem antiClosure_finFourChainSets_zero_one_two :
    antiClosure finFourChainSets ({0, 1, 2} : Set (Fin 4)) = Set.univ := by
  rw [antiClosure_def, antiClosedSupersets_finFourChainSets_zero_one_two_eq_empty, Set.sInter_empty]

/-- Witness for the intersection definition of anti-closure: on `finFourChainSets` with
`A = {0, 1, 2}`, taking the union `⋃₀` of anti-closed supersets gives `∅` (violating `A ⊆ ...`),
whereas `antiClosure` (using `⋂₀`) gives `Set.univ`. -/
theorem sUnion_antiClosedSupersets_finFourChainSets_counterexample :
    ⋃₀ {F : Set (Fin 4) |
        ({0, 1, 2} : Set (Fin 4)) ⊆ F ∧ F ∈ antiCloseds finFourChainSets} = ∅ ∧
      ¬ (({0, 1, 2} : Set (Fin 4)) ⊆
        ⋃₀ {F : Set (Fin 4) |
          ({0, 1, 2} : Set (Fin 4)) ⊆ F ∧ F ∈ antiCloseds finFourChainSets}) ∧
      antiClosure finFourChainSets ({0, 1, 2} : Set (Fin 4)) = Set.univ := by
  refine ⟨?_, ?_, antiClosure_finFourChainSets_zero_one_two⟩
  · rw [antiClosedSupersets_finFourChainSets_zero_one_two_eq_empty, Set.sUnion_empty]
  · rw [antiClosedSupersets_finFourChainSets_zero_one_two_eq_empty, Set.sUnion_empty]
    intro h
    exact h (by simp : (0 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)))

/-! ### Intersections and unions of anti-interiors and anti-closures -/

section IntersectionsAndUnions

variable {X : Type u}

/-- For any family `𝒯` and subsets `A, B`,
`antiInterior 𝒯 (A ∩ B) ⊆ antiInterior 𝒯 A ∩ antiInterior 𝒯 B`. -/
theorem antiInterior_inter_subset (𝒯 : Set (Set X)) (A B : Set X) :
    antiInterior 𝒯 (A ∩ B) ⊆ antiInterior 𝒯 A ∩ antiInterior 𝒯 B :=
  Set.subset_inter (antiInterior_mono Set.inter_subset_left)
    (antiInterior_mono Set.inter_subset_right)

/-- Dual inclusion for `antiClosure`:
`antiClosure 𝒯 A ∪ antiClosure 𝒯 B ⊆ antiClosure 𝒯 (A ∪ B)`. -/
theorem antiClosure_union_supseteq (𝒯 : Set (Set X)) (A B : Set X) :
    antiClosure 𝒯 A ∪ antiClosure 𝒯 B ⊆ antiClosure 𝒯 (A ∪ B) :=
  Set.union_subset (antiClosure_mono Set.subset_union_left)
    (antiClosure_mono Set.subset_union_right)

/-- If `ℐ` is closed under binary intersections, `antiInterior ℐ` distributes over binary
intersections: `antiInterior ℐ (A ∩ B) = antiInterior ℐ A ∩ antiInterior ℐ B`. -/
theorem antiInterior_inter_eq_of_inter_closed {ℐ : Set (Set X)}
    (hinter : ∀ C ∈ ℐ, ∀ D ∈ ℐ, C ∩ D ∈ ℐ) (A B : Set X) :
    antiInterior ℐ (A ∩ B) = antiInterior ℐ A ∩ antiInterior ℐ B := by
  refine Set.Subset.antisymm (antiInterior_inter_subset ℐ A B) ?_
  intro x ⟨hxA, hxB⟩
  rw [mem_antiInterior_iff] at hxA hxB ⊢
  rcases hxA with ⟨C, hC, hxC, hCA⟩
  rcases hxB with ⟨D, hD, hxD, hDB⟩
  exact ⟨C ∩ D, hinter C hC D hD, ⟨hxC, hxD⟩, Set.inter_subset_inter hCA hDB⟩

/-- In any infra-topology `ℐ`, `antiInterior ℐ (A ∩ B) = antiInterior ℐ A ∩ antiInterior ℐ B`. -/
theorem antiInterior_inter_eq_of_isInfraTopology {ℐ : Set (Set X)} (hℐ : IsInfraTopology ℐ)
    (A B : Set X) :
    antiInterior ℐ (A ∩ B) = antiInterior ℐ A ∩ antiInterior ℐ B := by
  rw [isInfraTopology_iff] at hℐ
  exact antiInterior_inter_eq_of_inter_closed hℐ.2.2 A B

/-- Indexed-intersection inclusion for `antiInterior`:
`antiInterior 𝒯 (⋂ i, A i) ⊆ ⋂ i, antiInterior 𝒯 (A i)`. -/
theorem antiInterior_iInter_subset (𝒯 : Set (Set X)) {J : Type v} (A : J → Set X) :
    antiInterior 𝒯 (⋂ i, A i) ⊆ ⋂ i, antiInterior 𝒯 (A i) :=
  Set.subset_iInter fun i ↦ antiInterior_mono (Set.iInter_subset A i)

/-- Dual indexed-union inclusion for `antiClosure`:
`(⋃ i, antiClosure 𝒯 (A i)) ⊆ antiClosure 𝒯 (⋃ i, A i)`. -/
theorem iUnion_antiClosure_subset (𝒯 : Set (Set X)) {J : Type v} (A : J → Set X) :
    (⋃ i, antiClosure 𝒯 (A i)) ⊆ antiClosure 𝒯 (⋃ i, A i) :=
  Set.iUnion_subset fun i ↦ antiClosure_mono (Set.subset_iUnion A i)

/-- Binary-union inclusion for `antiInterior`:
`antiInterior 𝒯 A ∪ antiInterior 𝒯 B ⊆ antiInterior 𝒯 (A ∪ B)`. -/
theorem antiInterior_union_subset (𝒯 : Set (Set X)) (A B : Set X) :
    antiInterior 𝒯 A ∪ antiInterior 𝒯 B ⊆ antiInterior 𝒯 (A ∪ B) :=
  Set.union_subset (antiInterior_mono Set.subset_union_left)
    (antiInterior_mono Set.subset_union_right)

/-- Dual binary-intersection inclusion for `antiClosure`:
`antiClosure 𝒯 (A ∩ B) ⊆ antiClosure 𝒯 A ∩ antiClosure 𝒯 B`. -/
theorem antiClosure_inter_subset (𝒯 : Set (Set X)) (A B : Set X) :
    antiClosure 𝒯 (A ∩ B) ⊆ antiClosure 𝒯 A ∩ antiClosure 𝒯 B :=
  Set.subset_inter (antiClosure_mono Set.inter_subset_left)
    (antiClosure_mono Set.inter_subset_right)

end IntersectionsAndUnions

/-- Five-point anti-topology `{{0, 2}, {1}, {2, 3}}` on `Fin 5` witnessing that `antiInterior` does
not distribute over binary intersections in general. -/
@[expose, nolint defsWithUnderscore]
def interConverseCounterSets : Set (Set (Fin 5)) :=
  {{0, 2}, {1}, {2, 3}}

/-- Unfolding equation for `interConverseCounterSets`. -/
theorem interConverseCounterSets_def :
    interConverseCounterSets = ({{0, 2}, {1}, {2, 3}} : Set (Set (Fin 5))) :=
  rfl

@[simp, grind =]
theorem mem_interConverseCounterSets_iff {U : Set (Fin 5)} :
    U ∈ interConverseCounterSets ↔ U = {0, 2} ∨ U = {1} ∨ U = {2, 3} := by
  simp [interConverseCounterSets]

/-- `interConverseCounterSets` is an anti-topology on `Fin 5`. -/
instance instIsAntiTopologyInterConverseCounterSets :
    IsAntiTopology interConverseCounterSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_interConverseCounterSets_iff]
    rintro (h | h | h)
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 1; simp at this
    · have := Set.ext_iff.mp h 2; simp at this
  · rw [mem_interConverseCounterSets_iff]
    rintro (h | h | h) <;>
      { have := Set.ext_iff.mp h 4; simp at this }
  · rintro A hA B hB hAB hsub
    rw [mem_interConverseCounterSets_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact hAB rfl
    · have := hsub (by simp : (0 : Fin 5) ∈ ({0, 2} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (0 : Fin 5) ∈ ({0, 2} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (1 : Fin 5) ∈ ({1} : Set (Fin 5))); simp at this
    · exact hAB rfl
    · have := hsub (by simp : (1 : Fin 5) ∈ ({1} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (3 : Fin 5) ∈ ({2, 3} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (3 : Fin 5) ∈ ({2, 3} : Set (Fin 5))); simp at this
    · exact hAB rfl

/-- In `interConverseCounterSets`, `antiInterior` of `{0, 1, 2}` equals `{0, 1, 2}`. -/
theorem antiInterior_interConverseCounterSets_left :
    antiInterior interConverseCounterSets ({0, 1, 2} : Set (Fin 5)) = {0, 1, 2} := by
  refine Set.Subset.antisymm (antiInterior_subset _ _) ?_
  have h02 : ({0, 2} : Set (Fin 5)) ⊆
      antiInterior interConverseCounterSets ({0, 1, 2} : Set (Fin 5)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have h1 : ({1} : Set (Fin 5)) ⊆
      antiInterior interConverseCounterSets ({0, 1, 2} : Set (Fin 5)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact h02 (by simp)
  · exact h1 (by simp)
  · exact h02 (by simp)

/-- In `interConverseCounterSets`, `antiInterior` of `{1, 2, 3}` equals `{1, 2, 3}`. -/
theorem antiInterior_interConverseCounterSets_right :
    antiInterior interConverseCounterSets ({1, 2, 3} : Set (Fin 5)) = {1, 2, 3} := by
  refine Set.Subset.antisymm (antiInterior_subset _ _) ?_
  have h1 : ({1} : Set (Fin 5)) ⊆
      antiInterior interConverseCounterSets ({1, 2, 3} : Set (Fin 5)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have h23 : ({2, 3} : Set (Fin 5)) ⊆
      antiInterior interConverseCounterSets ({1, 2, 3} : Set (Fin 5)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact h1 (by simp)
  · exact h23 (by simp)
  · exact h23 (by simp)

/-- In `interConverseCounterSets`, `antiInterior` of `{0, 1, 2} ∩ {1, 2, 3}` equals `{1}`. -/
theorem antiInterior_interConverseCounterSets_inter :
    antiInterior interConverseCounterSets (({0, 1, 2} : Set (Fin 5)) ∩ {1, 2, 3}) = {1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [antiInterior_def]
    rintro x ⟨U, ⟨hUsub, hU⟩, hxU⟩
    rw [mem_interConverseCounterSets_iff] at hU
    rcases hU with rfl | rfl | rfl
    · exfalso
      have h0 := (hUsub (by simp : (0 : Fin 5) ∈ ({0, 2} : Set (Fin 5)))).2
      simp at h0
    · exact hxU
    · exfalso
      have h3 := (hUsub (by simp : (3 : Fin 5) ∈ ({2, 3} : Set (Fin 5)))).1
      simp at h3
  · refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    simp

/-- Counterexample showing that `antiInterior 𝒯 A ∩ antiInterior 𝒯 B ⊆ antiInterior 𝒯 (A ∩ B)`
need not hold in an anti-topological space: for `A = {0, 1, 2}` and `B = {1, 2, 3}` under
`interConverseCounterSets`, `antiInterior` of `A` and `B` are `A` and `B` respectively, whereas
`antiInterior` of `A ∩ B` is `{1}`. -/
theorem not_antiInterior_inter_supseteq_counterexample :
    antiInterior interConverseCounterSets ({0, 1, 2} : Set (Fin 5)) = {0, 1, 2} ∧
      antiInterior interConverseCounterSets ({1, 2, 3} : Set (Fin 5)) = {1, 2, 3} ∧
      antiInterior interConverseCounterSets (({0, 1, 2} : Set (Fin 5)) ∩ {1, 2, 3}) = {1} ∧
      ¬ (antiInterior interConverseCounterSets ({0, 1, 2} : Set (Fin 5)) ∩
          antiInterior interConverseCounterSets ({1, 2, 3} : Set (Fin 5)) ⊆
        antiInterior interConverseCounterSets (({0, 1, 2} : Set (Fin 5)) ∩ {1, 2, 3})) := by
  refine ⟨antiInterior_interConverseCounterSets_left,
    antiInterior_interConverseCounterSets_right,
    antiInterior_interConverseCounterSets_inter, ?_⟩
  rw [antiInterior_interConverseCounterSets_left, antiInterior_interConverseCounterSets_right,
    antiInterior_interConverseCounterSets_inter]
  intro hsub
  have h2 : (2 : Fin 5) ∈ ({1} : Set (Fin 5)) := hsub ⟨by simp, by simp⟩
  simp at h2

/-! ### Pseudo-anti-open and anti-genuine sets -/

section PseudoAntiOpenAndAntiGenuine

variable {X : Type u}

/-- A set `A` is pseudo-anti-open with respect to `𝒯` if `antiInterior 𝒯 A = A`. -/
@[expose, nolint defsWithUnderscore]
def IsPseudoAntiOpen (𝒯 : Set (Set X)) (A : Set X) : Prop :=
  antiInterior 𝒯 A = A

/-- Unfolding equation for `IsPseudoAntiOpen`. -/
theorem isPseudoAntiOpen_def (𝒯 : Set (Set X)) (A : Set X) :
    IsPseudoAntiOpen 𝒯 A = (antiInterior 𝒯 A = A) :=
  rfl

@[simp, grind =]
theorem isPseudoAntiOpen_iff {𝒯 : Set (Set X)} {A : Set X} :
    IsPseudoAntiOpen 𝒯 A ↔ antiInterior 𝒯 A = A :=
  Iff.rfl

/-- Since `antiInterior 𝒯 A ⊆ A` always holds, `A` is pseudo-anti-open if and only if
`A ⊆ antiInterior 𝒯 A`. -/
theorem isPseudoAntiOpen_iff_subset {𝒯 : Set (Set X)} {A : Set X} :
    IsPseudoAntiOpen 𝒯 A ↔ A ⊆ antiInterior 𝒯 A :=
  ⟨fun h ↦ (isPseudoAntiOpen_iff.mp h).symm.subset,
    fun h ↦ isPseudoAntiOpen_iff.mpr (Set.Subset.antisymm (antiInterior_subset 𝒯 A) h)⟩

/-- A set `A` is anti-genuine with respect to `𝒯` if its anti-interior belongs to `𝒯`. -/
@[expose, nolint defsWithUnderscore]
def IsAntiGenuine (𝒯 : Set (Set X)) (A : Set X) : Prop :=
  antiInterior 𝒯 A ∈ 𝒯

/-- Unfolding equation for `IsAntiGenuine`. -/
theorem isAntiGenuine_def (𝒯 : Set (Set X)) (A : Set X) :
    IsAntiGenuine 𝒯 A = (antiInterior 𝒯 A ∈ 𝒯) :=
  rfl

@[simp, grind =]
theorem isAntiGenuine_iff {𝒯 : Set (Set X)} {A : Set X} :
    IsAntiGenuine 𝒯 A ↔ antiInterior 𝒯 A ∈ 𝒯 :=
  Iff.rfl

/-- In an anti-topological space, if `antiInterior 𝒯 A` can be written as the union of a nontrivial
subfamily `𝒰 ⊆ 𝒯`, then `antiInterior 𝒯 A ∉ 𝒯`. -/
theorem antiInterior_notMem_of_sUnion_nontrivial {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A : Set X} {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ⊆ 𝒯) (hnt : 𝒰.Nontrivial)
    (hEq : ⋃₀ 𝒰 = antiInterior 𝒯 A) :
    antiInterior 𝒯 A ∉ 𝒯 := by
  rw [← hEq]
  exact sUnion_notMem_of_isAntiTopology h𝒰 hnt

/-- If `antiInterior 𝒯 A` equals the union of a nontrivial subfamily of `𝒯`, then `A` is not
anti-genuine. -/
theorem not_isAntiGenuine_of_sUnion_nontrivial {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A : Set X} {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ⊆ 𝒯) (hnt : 𝒰.Nontrivial)
    (hEq : ⋃₀ 𝒰 = antiInterior 𝒯 A) :
    ¬ IsAntiGenuine 𝒯 A := by
  rw [isAntiGenuine_iff]
  exact antiInterior_notMem_of_sUnion_nontrivial h𝒰 hnt hEq

/-- In an anti-topological space, any set `A` containing two distinct anti-open sets `U` and `V` is
not anti-genuine. -/
theorem not_isAntiGenuine_of_nontrivial_subopens {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A U V : Set X} (hU : U ∈ 𝒯) (hV : V ∈ 𝒯) (hUV : U ≠ V) (hUA : U ⊆ A) (hVA : V ⊆ A) :
    ¬ IsAntiGenuine 𝒯 A :=
  not_isAntiGenuine_of_sUnion_nontrivial (𝒰 := {W : Set X | W ⊆ A ∧ W ∈ 𝒯})
    (fun _ hW ↦ hW.2) ⟨U, ⟨hUA, hU⟩, V, ⟨hVA, hV⟩, hUV⟩ rfl

/-- Every member of `𝒯` is pseudo-anti-open. -/
theorem isPseudoAntiOpen_of_mem {𝒯 : Set (Set X)} {A : Set X} (hA : A ∈ 𝒯) :
    IsPseudoAntiOpen 𝒯 A :=
  antiInterior_eq_self_of_mem hA

/-- Every member of `𝒯` is anti-genuine. -/
theorem isAntiGenuine_of_mem {𝒯 : Set (Set X)} {A : Set X} (hA : A ∈ 𝒯) :
    IsAntiGenuine 𝒯 A := by
  rw [isAntiGenuine_iff, antiInterior_eq_self_of_mem hA]
  exact hA

/-- Every member of `𝒯` is both pseudo-anti-open and anti-genuine. -/
theorem isPseudoAntiOpen_and_isAntiGenuine_of_mem {𝒯 : Set (Set X)} {A : Set X} (hA : A ∈ 𝒯) :
    IsPseudoAntiOpen 𝒯 A ∧ IsAntiGenuine 𝒯 A :=
  ⟨isPseudoAntiOpen_of_mem hA, isAntiGenuine_of_mem hA⟩

/-- A set belongs to `𝒯` if and only if it is both pseudo-anti-open and anti-genuine. -/
theorem mem_iff_isPseudoAntiOpen_and_isAntiGenuine {𝒯 : Set (Set X)} {A : Set X} :
    A ∈ 𝒯 ↔ IsPseudoAntiOpen 𝒯 A ∧ IsAntiGenuine 𝒯 A := by
  refine ⟨isPseudoAntiOpen_and_isAntiGenuine_of_mem, ?_⟩
  rintro ⟨hpseudo, hgen⟩
  rw [isPseudoAntiOpen_iff] at hpseudo
  rw [isAntiGenuine_iff, hpseudo] at hgen
  exact hgen

/-- The empty set is pseudo-anti-open with respect to any family `𝒯`. -/
theorem isPseudoAntiOpen_empty (𝒯 : Set (Set X)) : IsPseudoAntiOpen 𝒯 ∅ :=
  antiInterior_empty 𝒯

/-- For every set `A`, `antiInterior 𝒯 A` is pseudo-anti-open. -/
theorem isPseudoAntiOpen_antiInterior (𝒯 : Set (Set X)) (A : Set X) :
    IsPseudoAntiOpen 𝒯 (antiInterior 𝒯 A) :=
  antiInterior_antiInterior 𝒯 A

/-- Any indexed union of pseudo-anti-open sets is pseudo-anti-open. -/
theorem isPseudoAntiOpen_iUnion {𝒯 : Set (Set X)} {J : Type v} {A : J → Set X}
    (hA : ∀ i, IsPseudoAntiOpen 𝒯 (A i)) :
    IsPseudoAntiOpen 𝒯 (⋃ i, A i) := by
  rw [isPseudoAntiOpen_iff_subset]
  exact Set.iUnion_subset fun i ↦
    (isPseudoAntiOpen_iff.mp (hA i)).symm.subset.trans
      (antiInterior_mono (Set.subset_iUnion A i))

/-- Any set union of pseudo-anti-open sets is pseudo-anti-open. -/
theorem isPseudoAntiOpen_sUnion {𝒯 : Set (Set X)} {𝒜 : Set (Set X)}
    (h𝒜 : ∀ A ∈ 𝒜, IsPseudoAntiOpen 𝒯 A) :
    IsPseudoAntiOpen 𝒯 (⋃₀ 𝒜) := by
  rw [Set.sUnion_eq_iUnion]
  exact isPseudoAntiOpen_iUnion fun A ↦ h𝒜 A.1 A.2

/-- The union of two pseudo-anti-open sets is pseudo-anti-open. -/
theorem isPseudoAntiOpen_union {𝒯 : Set (Set X)} {A B : Set X}
    (hA : IsPseudoAntiOpen 𝒯 A) (hB : IsPseudoAntiOpen 𝒯 B) :
    IsPseudoAntiOpen 𝒯 (A ∪ B) := by
  rw [isPseudoAntiOpen_iff_subset]
  exact Set.union_subset
    ((isPseudoAntiOpen_iff.mp hA).symm.subset.trans (antiInterior_mono Set.subset_union_left))
    ((isPseudoAntiOpen_iff.mp hB).symm.subset.trans (antiInterior_mono Set.subset_union_right))

/-- In an anti-topological space, if `A` is anti-genuine and
`antiInterior 𝒯 (A ∩ B) ≠ antiInterior 𝒯 A`, then `A ∩ B` is not anti-genuine. -/
theorem not_isAntiGenuine_inter_of_ne_left {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A B : Set X} (hA : IsAntiGenuine 𝒯 A)
    (hneA : antiInterior 𝒯 (A ∩ B) ≠ antiInterior 𝒯 A) :
    ¬ IsAntiGenuine 𝒯 (A ∩ B) := by
  rw [isAntiGenuine_iff] at hA ⊢
  have hssub : antiInterior 𝒯 (A ∩ B) ⊂ antiInterior 𝒯 A :=
    ssubset_of_subset_of_ne (antiInterior_mono Set.inter_subset_left) hneA
  exact notMem_of_ssubset hA hssub

/-- Symmetric form: in an anti-topological space, if `B` is anti-genuine and
`antiInterior 𝒯 (A ∩ B) ≠ antiInterior 𝒯 B`, then `A ∩ B` is not anti-genuine. -/
theorem not_isAntiGenuine_inter_of_ne_right {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A B : Set X} (hB : IsAntiGenuine 𝒯 B)
    (hneB : antiInterior 𝒯 (A ∩ B) ≠ antiInterior 𝒯 B) :
    ¬ IsAntiGenuine 𝒯 (A ∩ B) := by
  rw [Set.inter_comm] at hneB ⊢
  exact not_isAntiGenuine_inter_of_ne_left hB hneB

end PseudoAntiOpenAndAntiGenuine

/-- In `finFourChainSets`, `{0, 1, 2}` is pseudo-anti-open. -/
theorem isPseudoAntiOpen_finFourChainSets_zero_one_two :
    IsPseudoAntiOpen finFourChainSets ({0, 1, 2} : Set (Fin 4)) :=
  antiInterior_finFourChainSets_zero_one_two

/-- In `finFourChainSets`, `{0, 1, 2}` is not anti-genuine. -/
theorem not_isAntiGenuine_finFourChainSets_zero_one_two :
    ¬ IsAntiGenuine finFourChainSets ({0, 1, 2} : Set (Fin 4)) :=
  antiInterior_finFourChainSets_zero_one_two_notMem

/-! ### Semi-open sets and nonempty semi-open examples with empty interior -/

section SemiAntiOpen

variable {X : Type u}

/-- A set `A` is semi-open with respect to `𝒯` if `A ⊆ antiClosure 𝒯 (antiInterior 𝒯 A)`. -/
@[expose, nolint defsWithUnderscore]
def IsSemiAntiOpen (𝒯 : Set (Set X)) (A : Set X) : Prop :=
  A ⊆ antiClosure 𝒯 (antiInterior 𝒯 A)

/-- Unfolding equation for `IsSemiAntiOpen`. -/
theorem isSemiAntiOpen_def (𝒯 : Set (Set X)) (A : Set X) :
    IsSemiAntiOpen 𝒯 A = (A ⊆ antiClosure 𝒯 (antiInterior 𝒯 A)) :=
  rfl

@[simp, grind =]
theorem isSemiAntiOpen_iff {𝒯 : Set (Set X)} {A : Set X} :
    IsSemiAntiOpen 𝒯 A ↔ A ⊆ antiClosure 𝒯 (antiInterior 𝒯 A) :=
  Iff.rfl

/-- Every pseudo-anti-open set is semi-open. -/
theorem isSemiAntiOpen_of_isPseudoAntiOpen {𝒯 : Set (Set X)} {A : Set X}
    (hA : IsPseudoAntiOpen 𝒯 A) : IsSemiAntiOpen 𝒯 A := by
  rw [isSemiAntiOpen_iff, isPseudoAntiOpen_iff.mp hA]
  exact subset_antiClosure 𝒯 A

/-- Every member of `𝒯` is semi-open. -/
theorem isSemiAntiOpen_of_mem {𝒯 : Set (Set X)} {A : Set X} (hA : A ∈ 𝒯) :
    IsSemiAntiOpen 𝒯 A :=
  isSemiAntiOpen_of_isPseudoAntiOpen (isPseudoAntiOpen_of_mem hA)

/-- The empty set is semi-open with respect to any family `𝒯`. -/
theorem isSemiAntiOpen_empty (𝒯 : Set (Set X)) : IsSemiAntiOpen 𝒯 ∅ :=
  Set.empty_subset _

/-- Any indexed union of semi-open sets is semi-open. -/
theorem isSemiAntiOpen_iUnion {𝒯 : Set (Set X)} {J : Type v} {A : J → Set X}
    (hA : ∀ i, IsSemiAntiOpen 𝒯 (A i)) :
    IsSemiAntiOpen 𝒯 (⋃ i, A i) := by
  rw [isSemiAntiOpen_iff]
  exact Set.iUnion_subset fun i ↦
    (isSemiAntiOpen_iff.mp (hA i)).trans
      (antiClosure_mono (antiInterior_mono (Set.subset_iUnion A i)))

end SemiAntiOpen

/-- Weak structure `{∅, {0}}` on `Fin 3` used to exhibit a nonempty semi-open set with empty
interior. -/
@[expose, nolint defsWithUnderscore]
def semiOpenWeakSets : Set (Set (Fin 3)) :=
  {∅, {0}}

/-- Unfolding equation for `semiOpenWeakSets`. -/
theorem semiOpenWeakSets_def :
    semiOpenWeakSets = ({∅, {0}} : Set (Set (Fin 3))) :=
  rfl

@[simp, grind =]
theorem mem_semiOpenWeakSets_iff {U : Set (Fin 3)} :
    U ∈ semiOpenWeakSets ↔ U = ∅ ∨ U = {0} := by
  simp [semiOpenWeakSets]

/-- `semiOpenWeakSets` is a weak structure on `Fin 3`. -/
theorem isWeakStructure_semiOpenWeakSets : IsWeakStructure semiOpenWeakSets := by
  rw [isWeakStructure_iff]
  simp

/-- In `semiOpenWeakSets`, the interior of `{1, 2}` is `∅`. -/
theorem antiInterior_semiOpenWeakSets_one_two :
    antiInterior semiOpenWeakSets ({1, 2} : Set (Fin 3)) = ∅ := by
  ext x
  simp only [mem_antiInterior_iff, mem_semiOpenWeakSets_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro U (rfl | rfl) hxU hsub
  · exact hxU
  · have h0 := hsub (Set.mem_singleton (0 : Fin 3))
    simp at h0

/-- In `semiOpenWeakSets`, the closure of `∅` equals `{1, 2}` (`Set.univ ∩ {1, 2}`). -/
theorem antiClosure_semiOpenWeakSets_empty :
    antiClosure semiOpenWeakSets (∅ : Set (Fin 3)) = {1, 2} := by
  have hc0 : ({1, 2} : Set (Fin 3))ᶜ = {0} := by ext x; fin_cases x <;> simp
  ext x
  rw [mem_antiClosure_sInter_iff]
  constructor
  · intro hx
    exact hx {1, 2} (mem_antiCloseds_iff.mpr (by simp [hc0])) (Set.empty_subset _)
  · intro hx F hF _
    rw [mem_antiCloseds_iff, mem_semiOpenWeakSets_iff] at hF
    rcases hF with hFc | hFc
    · have hFuniv : F = Set.univ := Set.compl_empty_iff.mp hFc
      simp [hFuniv]
    · have hF12 : F = {1, 2} := compl_injective (hFc.trans hc0.symm)
      rwa [hF12]

/-- In `semiOpenWeakSets`, `{1, 2}` is semi-open despite having empty interior. -/
theorem isSemiAntiOpen_semiOpenWeakSets_one_two :
    IsSemiAntiOpen semiOpenWeakSets ({1, 2} : Set (Fin 3)) := by
  rw [isSemiAntiOpen_iff, antiInterior_semiOpenWeakSets_one_two,
    antiClosure_semiOpenWeakSets_empty]

/-- Summary of the weak-structure counterexample on `Fin 3`: `semiOpenWeakSets` is a weak structure
in which `{1, 2}` is nonempty and semi-open even though its interior is `∅` (with closure `{1, 2}`).
-/
theorem semiOpenWeakSets_counterexample :
    IsWeakStructure semiOpenWeakSets ∧
      IsSemiAntiOpen semiOpenWeakSets ({1, 2} : Set (Fin 3)) ∧
      ({1, 2} : Set (Fin 3)).Nonempty ∧
      antiInterior semiOpenWeakSets ({1, 2} : Set (Fin 3)) = ∅ ∧
      antiClosure semiOpenWeakSets ∅ = {1, 2} :=
  ⟨isWeakStructure_semiOpenWeakSets, isSemiAntiOpen_semiOpenWeakSets_one_two,
    ⟨1, by simp⟩, antiInterior_semiOpenWeakSets_one_two, antiClosure_semiOpenWeakSets_empty⟩

/-- Anti-topology `{{0}}` on `Fin 3` exhibiting a nonempty semi-open set `{1, 2}` whose
anti-interior is `∅`. -/
@[expose, nolint defsWithUnderscore]
def semiOpenAntiSets : Set (Set (Fin 3)) :=
  {{0}}

/-- Unfolding equation for `semiOpenAntiSets`. -/
theorem semiOpenAntiSets_def :
    semiOpenAntiSets = ({{0}} : Set (Set (Fin 3))) :=
  rfl

@[simp, grind =]
theorem mem_semiOpenAntiSets_iff {U : Set (Fin 3)} :
    U ∈ semiOpenAntiSets ↔ U = {0} := by
  simp [semiOpenAntiSets]

/-- `semiOpenAntiSets` is an anti-topology on `Fin 3`. -/
instance instIsAntiTopologySemiOpenAntiSets : IsAntiTopology semiOpenAntiSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ (Set.subsingleton_singleton.isAntichain _)
  · rw [mem_semiOpenAntiSets_iff]
    intro h
    have := Set.ext_iff.mp h 0
    simp at this
  · rw [mem_semiOpenAntiSets_iff]
    intro h
    have := Set.ext_iff.mp h 1
    simp at this

/-- In `semiOpenAntiSets`, the anti-interior of `{1, 2}` is `∅`. -/
theorem antiInterior_semiOpenAntiSets_one_two :
    antiInterior semiOpenAntiSets ({1, 2} : Set (Fin 3)) = ∅ := by
  ext x
  simp only [mem_antiInterior_iff, mem_semiOpenAntiSets_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro U rfl _ hsub
  have h0 := hsub (Set.mem_singleton (0 : Fin 3))
  simp at h0

/-- In `semiOpenAntiSets`, the anti-closure of `∅` equals `{1, 2}`. -/
theorem antiClosure_semiOpenAntiSets_empty :
    antiClosure semiOpenAntiSets (∅ : Set (Fin 3)) = {1, 2} := by
  have hc0 : ({1, 2} : Set (Fin 3))ᶜ = {0} := by ext x; fin_cases x <;> simp
  ext x
  rw [mem_antiClosure_sInter_iff]
  constructor
  · intro hx
    exact hx {1, 2} (mem_antiCloseds_iff.mpr (by simp [hc0])) (Set.empty_subset _)
  · intro hx F hF _
    rw [mem_antiCloseds_iff, mem_semiOpenAntiSets_iff] at hF
    have hF12 : F = {1, 2} := compl_injective (hF.trans hc0.symm)
    rwa [hF12]

/-- In `semiOpenAntiSets`, `{1, 2}` is semi-open despite having empty anti-interior. -/
theorem isSemiAntiOpen_semiOpenAntiSets_one_two :
    IsSemiAntiOpen semiOpenAntiSets ({1, 2} : Set (Fin 3)) := by
  rw [isSemiAntiOpen_iff, antiInterior_semiOpenAntiSets_one_two,
    antiClosure_semiOpenAntiSets_empty]

/-- Summary of the anti-topological example on `Fin 3`: in `semiOpenAntiSets`, `{1, 2}` is nonempty
and semi-open while `antiInterior semiOpenAntiSets {1, 2} = ∅` and
`antiClosure semiOpenAntiSets ∅ = {1, 2}`. -/
theorem semiOpenAntiSets_counterexample :
    IsSemiAntiOpen semiOpenAntiSets ({1, 2} : Set (Fin 3)) ∧
      ({1, 2} : Set (Fin 3)).Nonempty ∧
      antiInterior semiOpenAntiSets ({1, 2} : Set (Fin 3)) = ∅ ∧
      antiClosure semiOpenAntiSets ∅ = {1, 2} :=
  ⟨isSemiAntiOpen_semiOpenAntiSets_one_two, ⟨1, by simp⟩,
    antiInterior_semiOpenAntiSets_one_two, antiClosure_semiOpenAntiSets_empty⟩

end Papers.arxiv_2202_10013

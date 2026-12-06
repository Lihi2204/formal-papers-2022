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
# Door Anti-Topological Spaces

This module formalizes Section 4 (*Door anti-topologies*) of Tomasz Witczak, *Some remarks on
anti-topological spaces* (`arXiv:2202.10013v2`, lines 381–414).

Because neither `∅` nor `Set.univ` is ever anti-open or anti-closed in an anti-topological space,
an anti-topological space `(X, 𝒯)` is defined to be a *door anti-topological space*
(`Papers.arxiv_2202_10013.IsDoorAntiTopology`) if every proper nonempty subset `A ⊆ X` (`A ≠ ∅` and
`A ≠ Set.univ`) is either anti-open (`A ∈ 𝒯`) or anti-closed (`A ∈ antiCloseds 𝒯`).

We establish complementation duality for door anti-topologies, transfer across bijections, the
distinction between the vacuous empty door anti-topology on one-point spaces and nonemptiness of
door anti-topologies on nontrivial spaces, the three concrete finite examples on two- and
three-element universes, and the cardinality bound proving that no door anti-topological space can
have `#X > 3` (hence non-empty door anti-topologies exist on `X` if and only if `2 ≤ #X ≤ 3`).

## Main declarations

* `Papers.arxiv_2202_10013.IsDoorAntiTopology`: typeclass characterizing door anti-topologies on
  `X`.
* `Papers.arxiv_2202_10013.isDoorAntiTopology_iff`: characterization of `IsDoorAntiTopology` in
  terms of `IsAntiTopology` and membership in `𝒯` or `antiCloseds 𝒯`.
* `Papers.arxiv_2202_10013.IsDoorAntiTopology.mem_or_compl_mem`: every proper nonempty subset
  belongs to `𝒯` or has its complement in `𝒯`.
* `Papers.arxiv_2202_10013.instIsDoorAntiTopologyAntiCloseds`: `antiCloseds 𝒯` is a door
  anti-topology whenever `𝒯` is.
* `Papers.arxiv_2202_10013.IsDoorAntiTopology.nonempty`: every door anti-topology on a nontrivial
  type is nonempty (whereas on a nonempty subsingleton type, `∅` vacuously forms a door
  anti-topology via `Papers.arxiv_2202_10013.instIsDoorAntiTopologyEmpty`).
* `Papers.arxiv_2202_10013.isDoorAntiTopology_preimage_iff`: invariance of door anti-topologies
  under pullback along an equivalence `X ≃ Y`.
* `Papers.arxiv_2202_10013.finTwoDoorSets`: the door anti-topology `{{0}, {1}}` on `Fin 2`.
* `Papers.arxiv_2202_10013.finThreeSingletonDoorSets`: the singleton door anti-topology
  `{{0}, {1}, {2}}` on `Fin 3`.
* `Papers.arxiv_2202_10013.finThreePairDoorSets`: the pair door anti-topology
  `{{0, 1}, {0, 2}, {1, 2}}` on `Fin 3`, equal to `antiCloseds finThreeSingletonDoorSets`.
* `Papers.arxiv_2202_10013.not_isDoorAntiTopology_of_three_lt_card`: no anti-topology on a type
  `X` with `#X > 3` is a door anti-topology.
* `Papers.arxiv_2202_10013.card_le_three_of_isDoorAntiTopology`: any type admitting a door
  anti-topology satisfies `#X ≤ 3`.
* `Papers.arxiv_2202_10013.not_isDoorAntiTopology_of_infinite`: no infinite type admits a door
  anti-topology.
* `Papers.arxiv_2202_10013.exists_nonempty_isDoorAntiTopology_iff`,
  `Papers.arxiv_2202_10013.exists_isDoorAntiTopology_iff`: complete cardinality characterizations of
  types admitting a nonempty (respectively, arbitrary) door anti-topology.

## Source correspondence

* Section 4, Definition 4.1 (lines 385–387): `Papers.arxiv_2202_10013.IsDoorAntiTopology`,
  `Papers.arxiv_2202_10013.isDoorAntiTopology_iff`,
  `Papers.arxiv_2202_10013.IsDoorAntiTopology.mem_or_compl_mem`, and
  `Papers.arxiv_2202_10013.instIsDoorAntiTopologyAntiCloseds`.
* Section 4, Example 4.2(1) (line 394): `Papers.arxiv_2202_10013.finTwoDoorSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinTwoDoorSets`, and
  `Papers.arxiv_2202_10013.instIsDoorAntiTopologyFinTwoDoorSets`.
* Section 4, Example 4.2(2) (line 396): `Papers.arxiv_2202_10013.finThreeSingletonDoorSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinThreeSingletonDoorSets`, and
  `Papers.arxiv_2202_10013.instIsDoorAntiTopologyFinThreeSingletonDoorSets`.
* Section 4, Example 4.2(3) (line 398): `Papers.arxiv_2202_10013.finThreePairDoorSets`,
  `Papers.arxiv_2202_10013.finThreePairDoorSets_eq_antiCloseds`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinThreePairDoorSets`, and
  `Papers.arxiv_2202_10013.instIsDoorAntiTopologyFinThreePairDoorSets`.
* Section 4, Theorem 4.3 (lines 405–413):
  `Papers.arxiv_2202_10013.not_isDoorAntiTopology_of_three_lt_card`,
  `Papers.arxiv_2202_10013.card_le_three_of_isDoorAntiTopology`,
  `Papers.arxiv_2202_10013.not_isDoorAntiTopology_of_infinite`,
  `Papers.arxiv_2202_10013.exists_nonempty_isDoorAntiTopology_iff`, and
  `Papers.arxiv_2202_10013.exists_isDoorAntiTopology_iff`.
-/

public section

namespace Papers.arxiv_2202_10013

open Cardinal

universe u v

/-! ### Door anti-topological spaces and basic properties -/

/-- A collection `𝒯` of subsets of `X` is a door anti-topology if `(X, 𝒯)` is an anti-topological
space in which every subset distinct from `∅` and `Set.univ` is either anti-open or anti-closed. -/
class IsDoorAntiTopology {X : Type u} (𝒯 : Set (Set X)) : Prop extends IsAntiTopology 𝒯 where
  /-- Every proper nonempty subset of `X` belongs to `𝒯` or to `antiCloseds 𝒯`. -/
  mem_or_mem_antiCloseds : ∀ A : Set X, A ≠ ∅ → A ≠ Set.univ → A ∈ 𝒯 ∨ A ∈ antiCloseds 𝒯

section DoorBasic

variable {X : Type u} {Y : Type v}

/-- Characterization of `IsDoorAntiTopology` in terms of `IsAntiTopology` and the door condition
on proper nonempty subsets. -/
theorem isDoorAntiTopology_iff {𝒯 : Set (Set X)} :
    IsDoorAntiTopology 𝒯 ↔
      IsAntiTopology 𝒯 ∧
        ∀ A : Set X, A ≠ ∅ → A ≠ Set.univ → A ∈ 𝒯 ∨ A ∈ antiCloseds 𝒯 :=
  ⟨fun h ↦ ⟨h.toIsAntiTopology, h.mem_or_mem_antiCloseds⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsDoorAntiTopology.mk _ 𝒯 h₁ h₂⟩

/-- In a door anti-topological space, every subset distinct from `∅` and `Set.univ` either belongs
to `𝒯` or has its complement in `𝒯`. -/
theorem IsDoorAntiTopology.mem_or_compl_mem {𝒯 : Set (Set X)} [IsDoorAntiTopology 𝒯]
    {A : Set X} (hA₀ : A ≠ ∅) (hA₁ : A ≠ Set.univ) : A ∈ 𝒯 ∨ Aᶜ ∈ 𝒯 := by
  simpa only [mem_antiCloseds_iff] using IsDoorAntiTopology.mem_or_mem_antiCloseds A hA₀ hA₁

/-- The family of anti-closed sets of a door anti-topological space is itself a door
anti-topology. -/
instance instIsDoorAntiTopologyAntiCloseds (𝒯 : Set (Set X)) [IsDoorAntiTopology 𝒯] :
    IsDoorAntiTopology (antiCloseds 𝒯) where
  mem_or_mem_antiCloseds A hA₀ hA₁ := by
    rw [antiCloseds_antiCloseds]
    exact (IsDoorAntiTopology.mem_or_mem_antiCloseds A hA₀ hA₁).symm

/-- On a nonempty subsingleton type, no proper nonempty subsets exist, so the empty family `∅`
vacuously forms a door anti-topology. -/
instance instIsDoorAntiTopologyEmpty [Nonempty X] [Subsingleton X] :
    IsDoorAntiTopology (∅ : Set (Set X)) where
  mem_or_mem_antiCloseds A hA₀ hA₁ := by
    rcases Set.nonempty_iff_ne_empty.mpr hA₀ with ⟨x, hx⟩
    refine False.elim (hA₁ (Set.eq_univ_of_forall fun y ↦ ?_))
    exact Subsingleton.elim x y ▸ hx

/-- Every anti-topology on a subsingleton type is vacuously a door anti-topology. -/
theorem isDoorAntiTopology_of_subsingleton [Subsingleton X] {𝒯 : Set (Set X)}
    [IsAntiTopology 𝒯] : IsDoorAntiTopology 𝒯 := by
  have : Nonempty X := IsAntiTopology.nonempty_univ (𝒯 := 𝒯)
  rw [eq_empty_of_isAntiTopology_of_subsingleton (𝒯 := 𝒯)]
  infer_instance

/-- Every door anti-topology on a nontrivial type contains at least one anti-open set. -/
theorem IsDoorAntiTopology.nonempty {𝒯 : Set (Set X)} [IsDoorAntiTopology 𝒯]
    (hX : Nontrivial X) : 𝒯.Nonempty := by
  rcases hX with ⟨x, y, hxy⟩
  have h₀ : ({x} : Set X) ≠ ∅ := Set.singleton_ne_empty x
  have h₁ : ({x} : Set X) ≠ Set.univ := by
    intro huniv
    have hy : y ∈ ({x} : Set X) := huniv ▸ Set.mem_univ y
    exact hxy (Set.mem_singleton_iff.mp hy).symm
  rcases IsDoorAntiTopology.mem_or_compl_mem (𝒯 := 𝒯) h₀ h₁ with hx | hxc
  · exact ⟨{x}, hx⟩
  · exact ⟨{x}ᶜ, hxc⟩

private theorem isAntiTopology_preimage_iff (e : X ≃ Y) {𝒯 : Set (Set Y)} :
    IsAntiTopology ((Set.preimage e) '' 𝒯) ↔ IsAntiTopology 𝒯 := by
  rw [isAntiTopology_iff_isAntichain, isAntiTopology_iff_isAntichain]
  have hmem : ∀ U : Set Y, e ⁻¹' U ∈ (Set.preimage e) '' 𝒯 ↔ U ∈ 𝒯 :=
    fun U ↦ (Set.preimage_injective.mpr e.surjective).mem_set_image
  constructor
  · rintro ⟨hne, hempty, huniv, hanti⟩
    refine ⟨hne.map e, ?_, ?_, ?_⟩
    · intro h
      exact hempty ⟨∅, h, Set.preimage_empty⟩
    · intro h
      exact huniv ⟨Set.univ, h, Set.preimage_univ⟩
    · intro A hA B hB hAB hsub
      refine hanti ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ ?_ (Set.preimage_mono hsub)
      exact (Set.preimage_injective.mpr e.surjective).ne hAB
  · rintro ⟨hne, hempty, huniv, hanti⟩
    refine ⟨hne.map e.symm, ?_, ?_, ?_⟩
    · rintro ⟨U, hU, hUeq⟩
      have : U = ∅ := (Set.preimage_injective.mpr e.surjective) (hUeq.trans Set.preimage_empty.symm)
      exact hempty (this ▸ hU)
    · rintro ⟨U, hU, hUeq⟩
      have : U = Set.univ :=
        (Set.preimage_injective.mpr e.surjective) (hUeq.trans Set.preimage_univ.symm)
      exact huniv (this ▸ hU)
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne' hsub
      have hAB : A ≠ B := fun h ↦ hne' (congrArg (Set.preimage e) h)
      have hsub' : A ⊆ B := by
        intro y hy
        obtain ⟨x, rfl⟩ := e.surjective y
        exact hsub hy
      exact hanti hA hB hAB hsub'

/-- Pulling back a set family along an equivalence `e : X ≃ Y` preserves and reflects the door
anti-topology property. -/
theorem isDoorAntiTopology_preimage_iff (e : X ≃ Y) {𝒯 : Set (Set Y)} :
    IsDoorAntiTopology ((Set.preimage e) '' 𝒯) ↔ IsDoorAntiTopology 𝒯 := by
  rw [isDoorAntiTopology_iff, isDoorAntiTopology_iff, isAntiTopology_preimage_iff e]
  have hinj : Function.Injective (Set.preimage e) := Set.preimage_injective.mpr e.surjective
  constructor
  · rintro ⟨hanti, hdoor⟩
    refine ⟨hanti, fun B hB₀ hB₁ ↦ ?_⟩
    have hpre₀ : e ⁻¹' B ≠ ∅ := fun h ↦ hB₀ (hinj (h.trans Set.preimage_empty.symm))
    have hpre₁ : e ⁻¹' B ≠ Set.univ := fun h ↦ hB₁ (hinj (h.trans Set.preimage_univ.symm))
    rcases hdoor (e ⁻¹' B) hpre₀ hpre₁ with hmem | hclosed
    · exact Or.inl (hinj.mem_set_image.mp hmem)
    · rw [mem_antiCloseds_iff, ← Set.preimage_compl] at hclosed
      exact Or.inr (mem_antiCloseds_iff.mpr (hinj.mem_set_image.mp hclosed))
  · rintro ⟨hanti, hdoor⟩
    refine ⟨hanti, fun A hA₀ hA₁ ↦ ?_⟩
    let B : Set Y := e.symm ⁻¹' A
    have hAB : e ⁻¹' B = A := by
      ext x
      simp [B]
    have hB₀ : B ≠ ∅ := fun h ↦ hA₀ (by rw [← hAB, h, Set.preimage_empty])
    have hB₁ : B ≠ Set.univ := fun h ↦ hA₁ (by rw [← hAB, h, Set.preimage_univ])
    rcases hdoor B hB₀ hB₁ with hB | hBc
    · exact Or.inl ⟨B, hB, hAB⟩
    · rw [mem_antiCloseds_iff] at hBc ⊢
      exact Or.inr ⟨Bᶜ, hBc, by rw [Set.preimage_compl, hAB]⟩

end DoorBasic

/-! ### Concrete finite examples of door anti-topologies -/

/-- The door anti-topology `{{0}, {1}}` on `Fin 2`. -/
@[expose, nolint defsWithUnderscore]
def finTwoDoorSets : Set (Set (Fin 2)) :=
  {{0}, {1}}

/-- Unfolding equation for `finTwoDoorSets`. -/
theorem finTwoDoorSets_def :
    finTwoDoorSets = ({{0}, {1}} : Set (Set (Fin 2))) :=
  rfl

@[simp, grind =]
theorem mem_finTwoDoorSets_iff {U : Set (Fin 2)} :
    U ∈ finTwoDoorSets ↔ U = {0} ∨ U = {1} := by
  simp [finTwoDoorSets]

/-- The family `finTwoDoorSets` is self-dual under complementation: its anti-closed sets coincide
with `finTwoDoorSets`. -/
theorem antiCloseds_finTwoDoorSets :
    antiCloseds finTwoDoorSets = finTwoDoorSets := by
  have hc0 : ({0} : Set (Fin 2))ᶜ = {1} := by ext x; fin_cases x <;> simp
  have hc1 : ({1} : Set (Fin 2))ᶜ = {0} := by ext x; fin_cases x <;> simp
  ext F
  simp only [mem_antiCloseds_iff, mem_finTwoDoorSets_iff]
  constructor
  · rintro (h | h)
    · right; rw [← compl_compl F, h, hc0]
    · left; rw [← compl_compl F, h, hc1]
  · rintro (rfl | rfl)
    · right; exact hc0
    · left; exact hc1

/-- `finTwoDoorSets` is an anti-topology on `Fin 2`. -/
instance instIsAntiTopologyFinTwoDoorSets : IsAntiTopology finTwoDoorSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_finTwoDoorSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 1; simp at this
  · rw [mem_finTwoDoorSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 1; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
  · intro A hA B hB hAB hsub
    rw [mem_finTwoDoorSets_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hAB rfl
    · have := hsub (by simp : (0 : Fin 2) ∈ ({0} : Set (Fin 2))); simp at this
    · have := hsub (by simp : (1 : Fin 2) ∈ ({1} : Set (Fin 2))); simp at this
    · exact hAB rfl

/-- `finTwoDoorSets` is a door anti-topology on `Fin 2`. -/
instance instIsDoorAntiTopologyFinTwoDoorSets : IsDoorAntiTopology finTwoDoorSets where
  mem_or_mem_antiCloseds A hA₀ hA₁ := by
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
    · refine False.elim (hA₁ ?_)
      ext x; fin_cases x <;> simp [*]
    · left
      rw [mem_finTwoDoorSets_iff]
      left
      ext x; fin_cases x <;> simp [*]
    · left
      rw [mem_finTwoDoorSets_iff]
      right
      ext x; fin_cases x <;> simp [*]
    · refine False.elim (hA₀ ?_)
      ext x; fin_cases x <;> simp [*]

/-- The singleton door anti-topology `{{0}, {1}, {2}}` on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def finThreeSingletonDoorSets : Set (Set (Fin 3)) :=
  {{0}, {1}, {2}}

/-- Unfolding equation for `finThreeSingletonDoorSets`. -/
theorem finThreeSingletonDoorSets_def :
    finThreeSingletonDoorSets = ({{0}, {1}, {2}} : Set (Set (Fin 3))) :=
  rfl

@[simp, grind =]
theorem mem_finThreeSingletonDoorSets_iff {U : Set (Fin 3)} :
    U ∈ finThreeSingletonDoorSets ↔ U = {0} ∨ U = {1} ∨ U = {2} := by
  simp [finThreeSingletonDoorSets]

/-- `finThreeSingletonDoorSets` is an anti-topology on `Fin 3`. -/
instance instIsAntiTopologyFinThreeSingletonDoorSets :
    IsAntiTopology finThreeSingletonDoorSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_finThreeSingletonDoorSets_iff]
    rintro (h | h | h)
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 1; simp at this
    · have := Set.ext_iff.mp h 2; simp at this
  · rw [mem_finThreeSingletonDoorSets_iff]
    rintro (h | h | h)
    · have := Set.ext_iff.mp h 1; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
  · intro A hA B hB hAB hsub
    have hAsing : ∃ a : Fin 3, A = {a} := by
      rw [mem_finThreeSingletonDoorSets_iff] at hA
      rcases hA with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hBsing : ∃ b : Fin 3, B = {b} := by
      rw [mem_finThreeSingletonDoorSets_iff] at hB
      rcases hB with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rcases hAsing with ⟨a, rfl⟩
    rcases hBsing with ⟨b, rfl⟩
    have hab : a = b := Set.mem_singleton_iff.mp (hsub (Set.mem_singleton a))
    exact hAB (hab ▸ rfl)

/-- `finThreeSingletonDoorSets` is a door anti-topology on `Fin 3`. -/
instance instIsDoorAntiTopologyFinThreeSingletonDoorSets :
    IsDoorAntiTopology finThreeSingletonDoorSets where
  mem_or_mem_antiCloseds A hA₀ hA₁ := by
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      by_cases h2 : (2 : Fin 3) ∈ A
    · refine False.elim (hA₁ ?_)
      ext x; fin_cases x <;> simp [*]
    · right
      rw [mem_antiCloseds_iff, mem_finThreeSingletonDoorSets_iff]
      right; right
      ext x; fin_cases x <;> simp [*]
    · right
      rw [mem_antiCloseds_iff, mem_finThreeSingletonDoorSets_iff]
      right; left
      ext x; fin_cases x <;> simp [*]
    · left
      rw [mem_finThreeSingletonDoorSets_iff]
      left
      ext x; fin_cases x <;> simp [*]
    · right
      rw [mem_antiCloseds_iff, mem_finThreeSingletonDoorSets_iff]
      left
      ext x; fin_cases x <;> simp [*]
    · left
      rw [mem_finThreeSingletonDoorSets_iff]
      right; left
      ext x; fin_cases x <;> simp [*]
    · left
      rw [mem_finThreeSingletonDoorSets_iff]
      right; right
      ext x; fin_cases x <;> simp [*]
    · refine False.elim (hA₀ ?_)
      ext x; fin_cases x <;> simp [*]

/-- The pair door anti-topology `{{0, 1}, {0, 2}, {1, 2}}` on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def finThreePairDoorSets : Set (Set (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}}

/-- Unfolding equation for `finThreePairDoorSets`. -/
theorem finThreePairDoorSets_def :
    finThreePairDoorSets = ({{0, 1}, {0, 2}, {1, 2}} : Set (Set (Fin 3))) :=
  rfl

@[simp, grind =]
theorem mem_finThreePairDoorSets_iff {U : Set (Fin 3)} :
    U ∈ finThreePairDoorSets ↔ U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2} := by
  simp [finThreePairDoorSets]

/-- The pair family `finThreePairDoorSets` equals the family of anti-closed sets of
`finThreeSingletonDoorSets`. -/
theorem finThreePairDoorSets_eq_antiCloseds :
    finThreePairDoorSets = antiCloseds finThreeSingletonDoorSets := by
  have hc01 : ({0, 1} : Set (Fin 3))ᶜ = {2} := by ext x; fin_cases x <;> simp
  have hc02 : ({0, 2} : Set (Fin 3))ᶜ = {1} := by ext x; fin_cases x <;> simp
  have hc12 : ({1, 2} : Set (Fin 3))ᶜ = {0} := by ext x; fin_cases x <;> simp
  ext F
  simp only [mem_finThreePairDoorSets_iff, mem_antiCloseds_iff, mem_finThreeSingletonDoorSets_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · right; right; exact hc01
    · right; left; exact hc02
    · left; exact hc12
  · rintro (h | h | h)
    · right; right; rw [← compl_compl F, h, ← hc12, compl_compl]
    · right; left; rw [← compl_compl F, h, ← hc02, compl_compl]
    · left; rw [← compl_compl F, h, ← hc01, compl_compl]

/-- The anti-closed sets of `finThreePairDoorSets` are precisely `finThreeSingletonDoorSets`. -/
theorem antiCloseds_finThreePairDoorSets :
    antiCloseds finThreePairDoorSets = finThreeSingletonDoorSets := by
  rw [finThreePairDoorSets_eq_antiCloseds, antiCloseds_antiCloseds]

/-- `finThreePairDoorSets` is an anti-topology on `Fin 3`. -/
instance instIsAntiTopologyFinThreePairDoorSets : IsAntiTopology finThreePairDoorSets := by
  rw [finThreePairDoorSets_eq_antiCloseds]
  infer_instance

/-- `finThreePairDoorSets` is a door anti-topology on `Fin 3`. -/
instance instIsDoorAntiTopologyFinThreePairDoorSets :
    IsDoorAntiTopology finThreePairDoorSets := by
  rw [finThreePairDoorSets_eq_antiCloseds]
  infer_instance

/-! ### Cardinality obstruction and classification of door anti-topologies -/

section CardinalityBound

variable {X : Type u}

private theorem false_of_singleton_mem_of_embedding {𝒯 : Set (Set X)} [IsDoorAntiTopology 𝒯]
    (f : Fin 4 ↪ X) (hx : {f 0} ∈ 𝒯) : False := by
  let x : X := f 0
  let y : X := f 1
  let z : X := f 2
  let w : X := f 3
  have hxy : x ≠ y := fun h ↦ by have := f.injective h; omega
  have hxz : x ≠ z := fun h ↦ by have := f.injective h; omega
  have hyz : y ≠ z := fun h ↦ by have := f.injective h; omega
  have hxw : x ≠ w := fun h ↦ by have := f.injective h; omega
  have hyw : y ≠ w := fun h ↦ by have := f.injective h; omega
  have hzw : z ≠ w := fun h ↦ by have := f.injective h; omega
  have hxy_ne_empty : ({x, y} : Set X) ≠ ∅ := (Set.insert_nonempty x {y}).ne_empty
  have hxy_ne_univ : ({x, y} : Set X) ≠ Set.univ := by
    intro huniv
    have hz : z ∈ ({x, y} : Set X) := huniv ▸ Set.mem_univ z
    rcases hz with hzx | hzy
    · exact hxz hzx.symm
    · exact hyz (Set.mem_singleton_iff.mp hzy).symm
  have hxyz_ne_empty : ({x, y, z} : Set X) ≠ ∅ := (Set.insert_nonempty x {y, z}).ne_empty
  have hxyz_ne_univ : ({x, y, z} : Set X) ≠ Set.univ := by
    intro huniv
    have hw : w ∈ ({x, y, z} : Set X) := huniv ▸ Set.mem_univ w
    rcases hw with hwx | hwyz
    · exact hxw hwx.symm
    · rcases hwyz with hwy | hwz
      · exact hyw hwy.symm
      · exact hzw (Set.mem_singleton_iff.mp hwz).symm
  have hx_ssub_xy : ({x} : Set X) ⊂ {x, y} := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact Set.mem_insert x {y}
    · intro heq
      have hy : y ∈ ({x} : Set X) := heq ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
      exact hxy (Set.mem_singleton_iff.mp hy).symm
  have hx_ssub_xyz : ({x} : Set X) ⊂ {x, y, z} := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact Set.mem_insert x {y, z}
    · intro heq
      have hy : y ∈ ({x} : Set X) :=
        heq ▸ Set.mem_insert_of_mem x (Set.mem_insert y {z})
      exact hxy (Set.mem_singleton_iff.mp hy).symm
  have hxy_closed : ({x, y} : Set X) ∈ antiCloseds 𝒯 :=
    (IsDoorAntiTopology.mem_or_mem_antiCloseds {x, y} hxy_ne_empty hxy_ne_univ).resolve_left
      (notMem_of_ssubset_right hx hx_ssub_xy)
  have hxyz_closed : ({x, y, z} : Set X) ∈ antiCloseds 𝒯 :=
    (IsDoorAntiTopology.mem_or_mem_antiCloseds {x, y, z} hxyz_ne_empty hxyz_ne_univ).resolve_left
      (notMem_of_ssubset_right hx hx_ssub_xyz)
  have hxyz_ne_xy : ({x, y, z} : Set X) ≠ {x, y} := by
    intro heq
    have hz : z ∈ ({x, y} : Set X) :=
      heq ▸ Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z))
    rcases hz with hzx | hzy
    · exact hxz hzx.symm
    · exact hyz (Set.mem_singleton_iff.mp hzy).symm
  have hinter_eq : ({x, y, z} : Set X) ∩ {x, y} = {x, y} := by
    refine Set.inter_eq_right.mpr ?_
    intro a ha
    rcases ha with hax | hay
    · rw [hax]
      exact Set.mem_insert x {y, z}
    · rw [Set.mem_singleton_iff.mp hay]
      exact Set.mem_insert_of_mem x (Set.mem_insert y {z})
  refine inter_notMem_antiCloseds hxyz_closed hxy_closed hxyz_ne_xy ?_
  rwa [hinter_eq]

private theorem exists_fin_four_embedding_of_three_lt_card (hX : (3 : Cardinal.{u}) < #X) :
    Nonempty (Fin 4 ↪ X) := by
  by_cases hfin : Finite X
  · let _ : Fintype X := Fintype.ofFinite X
    have hcard : 3 < Fintype.card X := by
      have hcast : ((3 : ℕ) : Cardinal.{u}) < (Fintype.card X : Cardinal.{u}) := by
        simpa [Cardinal.mk_fintype] using hX
      exact Nat.cast_lt.mp hcast
    have hle : 4 ≤ Fintype.card X := by omega
    exact ⟨(Fin.castLEEmb hle).trans (Fintype.equivFin X).symm.toEmbedding⟩
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    exact ⟨⟨fun i : Fin 4 ↦ Infinite.natEmbedding X i.1,
      fun i j h ↦ Fin.ext ((Infinite.natEmbedding X).injective h)⟩⟩

/-- No anti-topology on a universe `X` with `#X > 3` can be a door anti-topology. -/
theorem not_isDoorAntiTopology_of_three_lt_card (𝒯 : Set (Set X))
    (hX : (3 : Cardinal.{u}) < #X) : ¬ IsDoorAntiTopology 𝒯 := by
  intro hdoor
  obtain ⟨f⟩ := exists_fin_four_embedding_of_three_lt_card hX
  have hf₀_ne_empty : ({f 0} : Set X) ≠ ∅ := Set.singleton_ne_empty (f 0)
  have hf₀_ne_univ : ({f 0} : Set X) ≠ Set.univ := by
    intro huniv
    have h1 : f 1 ∈ ({f 0} : Set X) := huniv ▸ Set.mem_univ (f 1)
    have heq : (1 : Fin 4) = 0 := f.injective (Set.mem_singleton_iff.mp h1)
    omega
  rcases IsDoorAntiTopology.mem_or_mem_antiCloseds (𝒯 := 𝒯) {f 0} hf₀_ne_empty hf₀_ne_univ
    with hx | hxc
  · exact false_of_singleton_mem_of_embedding f hx
  · exact false_of_singleton_mem_of_embedding (𝒯 := antiCloseds 𝒯) f hxc

/-- If `X` carries a door anti-topology, then `#X ≤ 3`. -/
theorem card_le_three_of_isDoorAntiTopology {𝒯 : Set (Set X)} [IsDoorAntiTopology 𝒯] :
    #X ≤ (3 : Cardinal.{u}) := by
  by_contra! h
  exact not_isDoorAntiTopology_of_three_lt_card 𝒯 h inferInstance

/-- No infinite type admits a door anti-topology. -/
theorem not_isDoorAntiTopology_of_infinite [Infinite X] (𝒯 : Set (Set X)) :
    ¬ IsDoorAntiTopology 𝒯 := by
  refine not_isDoorAntiTopology_of_three_lt_card 𝒯 ?_
  exact lt_of_lt_of_le Cardinal.ofNat_lt_aleph0 (Cardinal.aleph0_le_mk X)

/-- The canonical four-element chain anti-topology `finFourChainSets` on `Fin 4` is not a door
anti-topology. -/
theorem not_isDoorAntiTopology_finFourChainSets :
    ¬ IsDoorAntiTopology finFourChainSets :=
  not_isDoorAntiTopology_of_three_lt_card finFourChainSets
    (by rw [Cardinal.mk_fin]; exact Nat.cast_lt.mpr (by decide))

/-- A type `X` admits a nonempty door anti-topology if and only if `2 ≤ #X` and `#X ≤ 3`. -/
theorem exists_nonempty_isDoorAntiTopology_iff :
    (∃ 𝒯 : Set (Set X), 𝒯.Nonempty ∧ IsDoorAntiTopology 𝒯) ↔
      (2 : Cardinal.{u}) ≤ #X ∧ #X ≤ (3 : Cardinal.{u}) := by
  constructor
  · rintro ⟨𝒯, hne, hdoor⟩
    exact ⟨Cardinal.two_le_iff_one_lt.mpr
      (@one_lt_card_of_isAntiTopology X 𝒯 hdoor.toIsAntiTopology hne),
      @card_le_three_of_isDoorAntiTopology X 𝒯 hdoor⟩
  · rintro ⟨h2, h3⟩
    have hfin : Finite X := Cardinal.lt_aleph0_iff_finite.mp
      (lt_of_le_of_lt h3 Cardinal.ofNat_lt_aleph0)
    let _ : Fintype X := Fintype.ofFinite X
    have h2' : 2 ≤ Fintype.card X := by
      have hcast : ((2 : ℕ) : Cardinal.{u}) ≤ (Fintype.card X : Cardinal.{u}) := by
        simpa [Cardinal.mk_fintype] using h2
      exact Nat.cast_le.mp hcast
    have h3' : Fintype.card X ≤ 3 := by
      have hcast : (Fintype.card X : Cardinal.{u}) ≤ ((3 : ℕ) : Cardinal.{u}) := by
        simpa [Cardinal.mk_fintype] using h3
      exact Nat.cast_le.mp hcast
    have hcases : Fintype.card X = 2 ∨ Fintype.card X = 3 := by omega
    rcases hcases with hcard2 | hcard3
    · let e : X ≃ Fin 2 := Fintype.equivFinOfCardEq hcard2
      refine ⟨(Set.preimage e) '' finTwoDoorSets, ?_, ?_⟩
      · exact Set.Nonempty.image _ ⟨{0}, by simp⟩
      · exact (isDoorAntiTopology_preimage_iff e).mpr inferInstance
    · let e : X ≃ Fin 3 := Fintype.equivFinOfCardEq hcard3
      refine ⟨(Set.preimage e) '' finThreeSingletonDoorSets, ?_, ?_⟩
      · exact Set.Nonempty.image _ ⟨{0}, by simp⟩
      · exact (isDoorAntiTopology_preimage_iff e).mpr inferInstance

/-- A type `X` admits a door anti-topology (possibly empty when `#X = 1`) if and only if
`1 ≤ #X` and `#X ≤ 3`. -/
theorem exists_isDoorAntiTopology_iff :
    (∃ 𝒯 : Set (Set X), IsDoorAntiTopology 𝒯) ↔
      (1 : Cardinal.{u}) ≤ #X ∧ #X ≤ (3 : Cardinal.{u}) := by
  constructor
  · rintro ⟨𝒯, hdoor⟩
    have hne : Nonempty X := @IsAntiTopology.nonempty_univ X 𝒯 hdoor.toIsAntiTopology
    exact ⟨Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hne),
      @card_le_three_of_isDoorAntiTopology X 𝒯 hdoor⟩
  · rintro ⟨h1, h3⟩
    by_cases hsub : Subsingleton X
    · have hne : Nonempty X :=
        Cardinal.mk_ne_zero_iff.mp (Cardinal.one_le_iff_ne_zero.mp h1)
      exact ⟨∅, inferInstance⟩
    · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
      have h2 : (2 : Cardinal.{u}) ≤ #X :=
        Cardinal.two_le_iff_one_lt.mpr (Cardinal.one_lt_iff_nontrivial.mpr hnt)
      obtain ⟨𝒯, -, hdoor⟩ := exists_nonempty_isDoorAntiTopology_iff.mpr ⟨h2, h3⟩
      exact ⟨𝒯, hdoor⟩

end CardinalityBound

end Papers.arxiv_2202_10013

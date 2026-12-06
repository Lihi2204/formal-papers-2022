module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Witczak, "Some remarks on
anti-topological spaces", arXiv:2202.10013 (v2), https://arxiv.org/abs/2202.10013v2.
Original paper copyright (c) 2022 Tomasz Witczak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2202_10013.Defs

import Mathlib.Tactic.FinCases

/-!
# Anti-Continuity and Point-Anti-Continuity

This module formalizes Section 5 (*Continuity*) of Tomasz Witczak, *Some remarks on
anti-topological spaces* (`arXiv:2202.10013v2`, lines 415–457).

Given set families `𝒯 : Set (Set X)` and `𝒮 : Set (Set Y)`, a map `f : X → Y` is
*anti-continuous* (`Papers.arxiv_2202_10013.IsAntiContinuous`) if the preimage of every member of
`𝒮` belongs to `𝒯`, and *point-anti-continuous*
(`Papers.arxiv_2202_10013.IsPointAntiContinuous`) if whenever `f x ∈ V` with `V ∈ 𝒮`, there
exists `U ∈ 𝒯` with `x ∈ U` and `f '' U ⊆ V`. We establish identity and composition laws for both
notions, the anti-closed preimage characterization of anti-continuity, continuity between the
associated topological spaces (`Papers.arxiv_2202_10013.associatedTopology`), the implication from
anti-continuity to point-anti-continuity, and all concrete finite and infinite examples from
Section 5—including the strict non-converse witness on `ℕ` and `Set.Ici (0 : ℝ)`.

## Main declarations

* `Papers.arxiv_2202_10013.IsAntiContinuous`: anti-continuity of a function `f : X → Y` with respect
  to `𝒯` and `𝒮`.
* `Papers.arxiv_2202_10013.isAntiContinuous_id`, `Papers.arxiv_2202_10013.IsAntiContinuous.comp`:
  identity and composition laws for anti-continuity.
* `Papers.arxiv_2202_10013.isAntiContinuous_iff_antiCloseds`: equivalence between anti-continuity
  and preservation of anti-closed sets under preimages.
* `Papers.arxiv_2202_10013.IsAntiContinuous.continuous_associatedTopology`: an anti-continuous map
  is continuous with respect to the associated topologies `associatedTopology 𝒯` and
  `associatedTopology 𝒮`.
* `Papers.arxiv_2202_10013.IsPointAntiContinuous`: point-anti-continuity of a function `f : X → Y`
  with respect to `𝒯` and `𝒮`.
* `Papers.arxiv_2202_10013.isPointAntiContinuous_id`,
  `Papers.arxiv_2202_10013.IsPointAntiContinuous.comp`: identity and composition laws for
  point-anti-continuity.
* `Papers.arxiv_2202_10013.IsAntiContinuous.isPointAntiContinuous`: every anti-continuous map is
  point-anti-continuous.
* `Papers.arxiv_2202_10013.contExOneSets`: five-element partition anti-topology
  `{{0, 1}, {2, 3}, {4}}` on `Fin 5`.
* `Papers.arxiv_2202_10013.contExTwoDomFourSets`, `Papers.arxiv_2202_10013.contExTwoDomThreeSets`,
  `Papers.arxiv_2202_10013.contExTwoCodSets`, `Papers.arxiv_2202_10013.contExTwoMap`: finite domain
  and codomain families illustrating both the obstruction on `Fin 4`
  (`Papers.arxiv_2202_10013.not_exists_isAntiContinuous_contExTwoFinFour`) and the anti-continuous
  map on `Fin 3` (`Papers.arxiv_2202_10013.isAntiContinuous_contExTwoMap`).
* `Papers.arxiv_2202_10013.nonnegUnitIntervalSets`, `Papers.arxiv_2202_10013.natConsecutiveSets`,
  `Papers.arxiv_2202_10013.natToNonneg`: unit-length natural-endpoint closed intervals in
  `Set.Ici (0 : ℝ)`, consecutive pairs in `ℕ`, and the anti-continuous inclusion
  `ℕ → Set.Ici (0 : ℝ)`.
* `Papers.arxiv_2202_10013.natSingletons`: the anti-topology of singletons on `ℕ`, yielding the
  strict non-converse witness
  (`Papers.arxiv_2202_10013.isPointAntiContinuous_natToNonneg_singletons`,
  `Papers.arxiv_2202_10013.not_isAntiContinuous_natToNonneg_singletons`, and
  `Papers.arxiv_2202_10013.exists_isPointAntiContinuous_not_isAntiContinuous`).

## Source correspondence

* Section 5, Definition 5.1 (lines 419–421): `Papers.arxiv_2202_10013.IsAntiContinuous`,
  `Papers.arxiv_2202_10013.isAntiContinuous_def`, `Papers.arxiv_2202_10013.isAntiContinuous_iff`,
  `Papers.arxiv_2202_10013.isAntiContinuous_id`, `Papers.arxiv_2202_10013.IsAntiContinuous.comp`,
  `Papers.arxiv_2202_10013.isAntiContinuous_iff_antiCloseds`, and
  `Papers.arxiv_2202_10013.IsAntiContinuous.continuous_associatedTopology`.
* Section 5, Example 5.2(1) (lines 427–429): `Papers.arxiv_2202_10013.contExOneSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyContExOneSets`,
  `Papers.arxiv_2202_10013.isAntiContinuous_id_contExOneSets`,
  `Papers.arxiv_2202_10013.isAntiContinuous_of_mapsTo_contExOneSets`, and
  `Papers.arxiv_2202_10013.isAntiContinuous_equiv_contExOneSets`.
* Section 5, Example 5.2(2) (lines 431–433): `Papers.arxiv_2202_10013.contExTwoDomFourSets`,
  `Papers.arxiv_2202_10013.contExTwoCodSets`,
  `Papers.arxiv_2202_10013.not_exists_isAntiContinuous_contExTwoFinFour`,
  `Papers.arxiv_2202_10013.contExTwoDomThreeSets`, `Papers.arxiv_2202_10013.contExTwoMap`,
  `Papers.arxiv_2202_10013.contExTwoMap_preimage_zero_one_two_three`,
  `Papers.arxiv_2202_10013.contExTwoMap_preimage_four`, and
  `Papers.arxiv_2202_10013.isAntiContinuous_contExTwoMap`.
* Section 5, Example 5.2(3) (lines 435–436): `Papers.arxiv_2202_10013.nonnegUnitIntervalSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyNonnegUnitIntervalSets`,
  `Papers.arxiv_2202_10013.natConsecutiveSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyNatConsecutiveSets`,
  `Papers.arxiv_2202_10013.natToNonneg`,
  `Papers.arxiv_2202_10013.natToNonneg_preimage_unitInterval`, and
  `Papers.arxiv_2202_10013.isAntiContinuous_natToNonneg_consecutive`.
* Section 5, Definition 5.3 (lines 443–446): `Papers.arxiv_2202_10013.IsPointAntiContinuous`,
  `Papers.arxiv_2202_10013.isPointAntiContinuous_def`,
  `Papers.arxiv_2202_10013.isPointAntiContinuous_iff`,
  `Papers.arxiv_2202_10013.isPointAntiContinuous_id`, and
  `Papers.arxiv_2202_10013.IsPointAntiContinuous.comp`.
* Section 5, Theorem 5.4 (lines 448–454):
  `Papers.arxiv_2202_10013.IsAntiContinuous.isPointAntiContinuous`.
* Section 5, non-converse counterexample (line 456): `Papers.arxiv_2202_10013.natSingletons`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyNatSingletons`,
  `Papers.arxiv_2202_10013.isPointAntiContinuous_natToNonneg_singletons`,
  `Papers.arxiv_2202_10013.not_isAntiContinuous_natToNonneg_singletons`, and
  `Papers.arxiv_2202_10013.exists_isPointAntiContinuous_not_isAntiContinuous`.
-/

public section

namespace Papers.arxiv_2202_10013

universe u v w

/-! ### Anti-continuity and point-anti-continuity -/

section ContinuityDefs

variable {X : Type u} {Y : Type v}

/-- A function `f : X → Y` is anti-continuous with respect to set families `𝒯` on `X` and `𝒮` on
`Y` if the preimage of every member of `𝒮` belongs to `𝒯`. -/
@[expose, nolint defsWithUnderscore]
def IsAntiContinuous (𝒯 : Set (Set X)) (𝒮 : Set (Set Y)) (f : X → Y) : Prop :=
  ∀ A ∈ 𝒮, f ⁻¹' A ∈ 𝒯

/-- Unfolding equation for `IsAntiContinuous`. -/
theorem isAntiContinuous_def (𝒯 : Set (Set X)) (𝒮 : Set (Set Y)) (f : X → Y) :
    IsAntiContinuous 𝒯 𝒮 f = ∀ A ∈ 𝒮, f ⁻¹' A ∈ 𝒯 :=
  rfl

@[simp, grind =]
theorem isAntiContinuous_iff {𝒯 : Set (Set X)} {𝒮 : Set (Set Y)} {f : X → Y} :
    IsAntiContinuous 𝒯 𝒮 f ↔ ∀ A ∈ 𝒮, f ⁻¹' A ∈ 𝒯 :=
  Iff.rfl

/-- A function `f : X → Y` is point-anti-continuous with respect to set families `𝒯` on `X` and `𝒮`
on `Y` if for every `x : X` and `V ∈ 𝒮` with `f x ∈ V`, there exists `U ∈ 𝒯` with `x ∈ U` and
`f '' U ⊆ V`. -/
@[expose, nolint defsWithUnderscore]
def IsPointAntiContinuous (𝒯 : Set (Set X)) (𝒮 : Set (Set Y)) (f : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), V ∈ 𝒮 → f x ∈ V → ∃ U ∈ 𝒯, x ∈ U ∧ f '' U ⊆ V

/-- Unfolding equation for `IsPointAntiContinuous`. -/
theorem isPointAntiContinuous_def (𝒯 : Set (Set X)) (𝒮 : Set (Set Y)) (f : X → Y) :
    IsPointAntiContinuous 𝒯 𝒮 f =
      ∀ (x : X) (V : Set Y), V ∈ 𝒮 → f x ∈ V → ∃ U ∈ 𝒯, x ∈ U ∧ f '' U ⊆ V :=
  rfl

@[simp, grind =]
theorem isPointAntiContinuous_iff {𝒯 : Set (Set X)} {𝒮 : Set (Set Y)} {f : X → Y} :
    IsPointAntiContinuous 𝒯 𝒮 f ↔
      ∀ (x : X) (V : Set Y), V ∈ 𝒮 → f x ∈ V → ∃ U ∈ 𝒯, x ∈ U ∧ f '' U ⊆ V :=
  Iff.rfl

end ContinuityDefs

section ContinuityId

variable {X : Type u}

/-- The identity map on `X` is anti-continuous with respect to any set family `𝒯` on `X`. -/
theorem isAntiContinuous_id (𝒯 : Set (Set X)) : IsAntiContinuous 𝒯 𝒯 id :=
  fun _ hA ↦ hA

/-- The identity map on `X` is point-anti-continuous with respect to any set family `𝒯` on `X`. -/
theorem isPointAntiContinuous_id (𝒯 : Set (Set X)) : IsPointAntiContinuous 𝒯 𝒯 id :=
  fun _ V hV hx ↦ ⟨V, hV, hx, (Set.image_id V).subset⟩

end ContinuityId

section ContinuityComp

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Composition of anti-continuous maps is anti-continuous. -/
theorem IsAntiContinuous.comp {𝒯 : Set (Set X)} {𝒮 : Set (Set Y)} {ℛ : Set (Set Z)}
    {g : Y → Z} {f : X → Y} (hg : IsAntiContinuous 𝒮 ℛ g) (hf : IsAntiContinuous 𝒯 𝒮 f) :
    IsAntiContinuous 𝒯 ℛ (g ∘ f) :=
  fun A hA ↦ hf (g ⁻¹' A) (hg A hA)

/-- Composition of point-anti-continuous maps is point-anti-continuous. -/
theorem IsPointAntiContinuous.comp {𝒯 : Set (Set X)} {𝒮 : Set (Set Y)} {ℛ : Set (Set Z)}
    {g : Y → Z} {f : X → Y} (hg : IsPointAntiContinuous 𝒮 ℛ g)
    (hf : IsPointAntiContinuous 𝒯 𝒮 f) : IsPointAntiContinuous 𝒯 ℛ (g ∘ f) := by
  intro x W hW hxW
  rcases hg (f x) W hW hxW with ⟨V, hV, hfxV, hVgW⟩
  rcases hf x V hV hfxV with ⟨U, hU, hxU, hUfV⟩
  refine ⟨U, hU, hxU, ?_⟩
  rw [Set.image_comp]
  exact (Set.image_mono hUfV).trans hVgW

end ContinuityComp

section ContinuityProps

variable {X : Type u} {Y : Type v}

/-- A map `f : X → Y` is anti-continuous with respect to `𝒯` and `𝒮` if and only if the preimage
of every set in `antiCloseds 𝒮` belongs to `antiCloseds 𝒯`. -/
theorem isAntiContinuous_iff_antiCloseds {𝒯 : Set (Set X)} {𝒮 : Set (Set Y)} {f : X → Y} :
    IsAntiContinuous 𝒯 𝒮 f ↔ ∀ F ∈ antiCloseds 𝒮, f ⁻¹' F ∈ antiCloseds 𝒯 := by
  constructor
  · intro hf F hF
    rw [mem_antiCloseds_iff] at hF ⊢
    rw [← Set.preimage_compl]
    exact hf Fᶜ hF
  · intro hf A hA
    have hAc : Aᶜ ∈ antiCloseds 𝒮 := compl_mem_antiCloseds_iff.mpr hA
    have hpre := hf Aᶜ hAc
    rw [mem_antiCloseds_iff, ← Set.preimage_compl, compl_compl] at hpre
    exact hpre

/-- Any anti-continuous map between `(X, 𝒯)` and `(Y, 𝒮)` is continuous with respect to the
associated topological spaces `associatedTopology 𝒯` and `associatedTopology 𝒮`. -/
theorem IsAntiContinuous.continuous_associatedTopology {𝒯 : Set (Set X)} {𝒮 : Set (Set Y)}
    {f : X → Y} (hf : IsAntiContinuous 𝒯 𝒮 f) :
    @Continuous X Y (associatedTopology 𝒯) (associatedTopology 𝒮) f := by
  rw [associatedTopology_def 𝒮, continuous_generateFrom_iff]
  intro A hA
  exact isOpen_associatedTopology_of_mem (hf A hA)

/-- Every anti-continuous map is point-anti-continuous. -/
theorem IsAntiContinuous.isPointAntiContinuous {𝒯 : Set (Set X)} {𝒮 : Set (Set Y)} {f : X → Y}
    (hf : IsAntiContinuous 𝒯 𝒮 f) : IsPointAntiContinuous 𝒯 𝒮 f :=
  fun _ V hV hfxV ↦ ⟨f ⁻¹' V, hf V hV, hfxV, Set.image_preimage_subset f V⟩

end ContinuityProps

/-! ### Finite examples of anti-continuity -/

/-- The five-element partition anti-topology `{{0, 1}, {2, 3}, {4}}` on `Fin 5`. -/
@[expose, nolint defsWithUnderscore]
def contExOneSets : Set (Set (Fin 5)) :=
  {{0, 1}, {2, 3}, {4}}

/-- Unfolding equation for `contExOneSets`. -/
theorem contExOneSets_def :
    contExOneSets = ({{0, 1}, {2, 3}, {4}} : Set (Set (Fin 5))) :=
  rfl

@[simp, grind =]
theorem mem_contExOneSets_iff {U : Set (Fin 5)} :
    U ∈ contExOneSets ↔ U = {0, 1} ∨ U = {2, 3} ∨ U = {4} := by
  simp [contExOneSets]

/-- `contExOneSets` is an anti-topology on `Fin 5`. -/
instance instIsAntiTopologyContExOneSets : IsAntiTopology contExOneSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_contExOneSets_iff]
    rintro (h | h | h)
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 2; simp at this
    · have := Set.ext_iff.mp h 4; simp at this
  · rw [mem_contExOneSets_iff]
    rintro (h | h | h)
    · have := Set.ext_iff.mp h 2; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
  · rintro A hA B hB hAB hsub
    rw [mem_contExOneSets_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact hAB rfl
    · have := hsub (by simp : (0 : Fin 5) ∈ ({0, 1} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (0 : Fin 5) ∈ ({0, 1} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (2 : Fin 5) ∈ ({2, 3} : Set (Fin 5))); simp at this
    · exact hAB rfl
    · have := hsub (by simp : (2 : Fin 5) ∈ ({2, 3} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (4 : Fin 5) ∈ ({4} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (4 : Fin 5) ∈ ({4} : Set (Fin 5))); simp at this
    · exact hAB rfl

/-- The identity map on `Fin 5` is anti-continuous with respect to `contExOneSets`. -/
theorem isAntiContinuous_id_contExOneSets :
    IsAntiContinuous contExOneSets contExOneSets id :=
  isAntiContinuous_id contExOneSets

/-- Any self-map on `Fin 5` mapping each block of `contExOneSets` into itself is anti-continuous
with respect to `contExOneSets`. -/
theorem isAntiContinuous_of_mapsTo_contExOneSets {f : Fin 5 → Fin 5}
    (hf : ∀ U ∈ contExOneSets, Set.MapsTo f U U) :
    IsAntiContinuous contExOneSets contExOneSets f := by
  have h01 : Set.MapsTo f {0, 1} {0, 1} := hf {0, 1} (by simp)
  have h23 : Set.MapsTo f {2, 3} {2, 3} := hf {2, 3} (by simp)
  have h4 : Set.MapsTo f {4} {4} := hf {4} (by simp)
  have hf0 : f 0 = 0 ∨ f 0 = 1 := h01 (by simp)
  have hf1 : f 1 = 0 ∨ f 1 = 1 := h01 (by simp)
  have hf2 : f 2 = 2 ∨ f 2 = 3 := h23 (by simp)
  have hf3 : f 3 = 2 ∨ f 3 = 3 := h23 (by simp)
  have hf4 : f 4 = 4 := Set.mem_singleton_iff.mp (h4 (Set.mem_singleton 4))
  intro A hA
  rw [mem_contExOneSets_iff] at hA
  have hpre : f ⁻¹' A = A := by
    ext x
    fin_cases x
    · rcases hf0 with h | h <;> rcases hA with rfl | rfl | rfl <;> simp [h]
    · rcases hf1 with h | h <;> rcases hA with rfl | rfl | rfl <;> simp [h]
    · rcases hf2 with h | h <;> rcases hA with rfl | rfl | rfl <;> simp [h]
    · rcases hf3 with h | h <;> rcases hA with rfl | rfl | rfl <;> simp [h]
    · rcases hA with rfl | rfl | rfl <;> simp [hf4]
  rw [hpre]
  rcases hA with rfl | rfl | rfl <;> simp

/-- Any bijection `e : Fin 5 ≃ Fin 5` preserving the partition blocks of `contExOneSets` as a
family is anti-continuous with respect to `contExOneSets`. -/
theorem isAntiContinuous_equiv_contExOneSets (e : Fin 5 ≃ Fin 5)
    (he : ∀ U ∈ contExOneSets, e '' U ∈ contExOneSets) :
    IsAntiContinuous contExOneSets contExOneSets e := by
  have himg4 : e '' ({4} : Set (Fin 5)) = {4} := by
    rcases mem_contExOneSets_iff.mp (he {4} (by simp)) with h | h | h
    · have h0' : (0 : Fin 5) ∈ e '' ({4} : Set (Fin 5)) := h ▸ by simp
      have h1' : (1 : Fin 5) ∈ e '' ({4} : Set (Fin 5)) := h ▸ by simp
      rcases h0' with ⟨a, ha, ha0⟩
      rcases h1' with ⟨b, hb, hb1⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact False.elim (by rw [ha0] at hb1; simp at hb1)
    · have h2' : (2 : Fin 5) ∈ e '' ({4} : Set (Fin 5)) := h ▸ by simp
      have h3' : (3 : Fin 5) ∈ e '' ({4} : Set (Fin 5)) := h ▸ by simp
      rcases h2' with ⟨a, ha, ha2⟩
      rcases h3' with ⟨b, hb, hb3⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact False.elim (by rw [ha2] at hb3; simp at hb3)
    · exact h
  have hne4_01 : e '' ({0, 1} : Set (Fin 5)) ≠ {4} := by
    intro h
    have h0 : e 0 ∈ ({4} : Set (Fin 5)) := h ▸ Set.mem_image_of_mem e (by simp)
    have h1 : e 1 ∈ ({4} : Set (Fin 5)) := h ▸ Set.mem_image_of_mem e (by simp)
    rw [Set.mem_singleton_iff] at h0 h1
    have h01 : (0 : Fin 5) = 1 := e.injective (h0.trans h1.symm)
    simp at h01
  have hne4_23 : e '' ({2, 3} : Set (Fin 5)) ≠ {4} := by
    intro h
    have h2 : e 2 ∈ ({4} : Set (Fin 5)) := h ▸ Set.mem_image_of_mem e (by simp)
    have h3 : e 3 ∈ ({4} : Set (Fin 5)) := h ▸ Set.mem_image_of_mem e (by simp)
    rw [Set.mem_singleton_iff] at h2 h3
    have h23 : (2 : Fin 5) = 3 := e.injective (h2.trans h3.symm)
    simp at h23
  have hdisj : e '' ({0, 1} : Set (Fin 5)) ≠ e '' ({2, 3} : Set (Fin 5)) := by
    intro h
    have hmem : e 0 ∈ e '' ({2, 3} : Set (Fin 5)) := h ▸ Set.mem_image_of_mem e (by simp)
    rcases hmem with ⟨x, hx, hxe⟩
    have hx0 : x = 0 := e.injective hxe
    rw [hx0] at hx
    simp at hx
  have himg01 : e '' ({0, 1} : Set (Fin 5)) = {0, 1} ∨
      e '' ({0, 1} : Set (Fin 5)) = {2, 3} := by
    rcases mem_contExOneSets_iff.mp (he {0, 1} (by simp)) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hne4_01 h)
  have himg23 : e '' ({2, 3} : Set (Fin 5)) = {0, 1} ∨
      e '' ({2, 3} : Set (Fin 5)) = {2, 3} := by
    rcases mem_contExOneSets_iff.mp (he {2, 3} (by simp)) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hne4_23 h)
  intro A hA
  rw [mem_contExOneSets_iff] at hA
  rcases hA with rfl | rfl | rfl
  · rcases himg01 with h1 | h1
    · rw [← h1, Set.preimage_image_eq _ e.injective]
      simp
    · rcases himg23 with h2 | h2
      · rw [← h2, Set.preimage_image_eq _ e.injective]
        simp
      · exact False.elim (hdisj (h1.trans h2.symm))
  · rcases himg01 with h1 | h1
    · rcases himg23 with h2 | h2
      · exact False.elim (hdisj (h1.trans h2.symm))
      · rw [← h2, Set.preimage_image_eq _ e.injective]
        simp
    · rw [← h1, Set.preimage_image_eq _ e.injective]
      simp
  · rw [← himg4, Set.preimage_image_eq _ e.injective]
    simp

/-- The four-element domain family `{{0, 1}, {2}}` on `Fin 4`. -/
@[expose, nolint defsWithUnderscore]
def contExTwoDomFourSets : Set (Set (Fin 4)) :=
  {{0, 1}, {2}}

/-- Unfolding equation for `contExTwoDomFourSets`. -/
theorem contExTwoDomFourSets_def :
    contExTwoDomFourSets = ({{0, 1}, {2}} : Set (Set (Fin 4))) :=
  rfl

@[simp, grind =]
theorem mem_contExTwoDomFourSets_iff {U : Set (Fin 4)} :
    U ∈ contExTwoDomFourSets ↔ U = {0, 1} ∨ U = {2} := by
  simp [contExTwoDomFourSets]

/-- `contExTwoDomFourSets` is an anti-topology on `Fin 4`. -/
instance instIsAntiTopologyContExTwoDomFourSets : IsAntiTopology contExTwoDomFourSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_contExTwoDomFourSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 2; simp at this
  · rw [mem_contExTwoDomFourSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 2; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
  · rintro A hA B hB hAB hsub
    rw [mem_contExTwoDomFourSets_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hAB rfl
    · have := hsub (by simp : (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4))); simp at this
    · have := hsub (by simp : (2 : Fin 4) ∈ ({2} : Set (Fin 4))); simp at this
    · exact hAB rfl

/-- The five-element codomain family `{{0, 1, 2, 3}, {4}}` on `Fin 5`. -/
@[expose, nolint defsWithUnderscore]
def contExTwoCodSets : Set (Set (Fin 5)) :=
  {{0, 1, 2, 3}, {4}}

/-- Unfolding equation for `contExTwoCodSets`. -/
theorem contExTwoCodSets_def :
    contExTwoCodSets = ({{0, 1, 2, 3}, {4}} : Set (Set (Fin 5))) :=
  rfl

@[simp, grind =]
theorem mem_contExTwoCodSets_iff {V : Set (Fin 5)} :
    V ∈ contExTwoCodSets ↔ V = {0, 1, 2, 3} ∨ V = {4} := by
  simp [contExTwoCodSets]

/-- `contExTwoCodSets` is an anti-topology on `Fin 5`. -/
instance instIsAntiTopologyContExTwoCodSets : IsAntiTopology contExTwoCodSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_contExTwoCodSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 4; simp at this
  · rw [mem_contExTwoCodSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 4; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
  · rintro A hA B hB hAB hsub
    rw [mem_contExTwoCodSets_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hAB rfl
    · have := hsub (by simp : (0 : Fin 5) ∈ ({0, 1, 2, 3} : Set (Fin 5))); simp at this
    · have := hsub (by simp : (4 : Fin 5) ∈ ({4} : Set (Fin 5))); simp at this
    · exact hAB rfl

/-- No total function `Fin 4 → Fin 5` is anti-continuous from `contExTwoDomFourSets` to
`contExTwoCodSets`, because `{0, 1, 2, 3} ∪ {4} = Set.univ` forces `3 : Fin 4` into one of the
two preimages while every member of `contExTwoDomFourSets` omits `3`. -/
theorem not_exists_isAntiContinuous_contExTwoFinFour :
    ¬ ∃ f : Fin 4 → Fin 5, IsAntiContinuous contExTwoDomFourSets contExTwoCodSets f := by
  rintro ⟨f, hf⟩
  have hcover : f 3 ∈ ({0, 1, 2, 3} : Set (Fin 5)) ∨ f 3 ∈ ({4} : Set (Fin 5)) := by
    generalize f 3 = y
    fin_cases y <;> simp
  rcases hcover with h | h
  · have hpre : f ⁻¹' ({0, 1, 2, 3} : Set (Fin 5)) ∈ contExTwoDomFourSets :=
      hf {0, 1, 2, 3} (by simp)
    rw [mem_contExTwoDomFourSets_iff] at hpre
    have h3 : (3 : Fin 4) ∈ f ⁻¹' ({0, 1, 2, 3} : Set (Fin 5)) := h
    rcases hpre with hpre | hpre <;> rw [hpre] at h3 <;> simp at h3
  · have hpre : f ⁻¹' ({4} : Set (Fin 5)) ∈ contExTwoDomFourSets :=
      hf {4} (by simp)
    rw [mem_contExTwoDomFourSets_iff] at hpre
    have h3 : (3 : Fin 4) ∈ f ⁻¹' ({4} : Set (Fin 5)) := h
    rcases hpre with hpre | hpre <;> rw [hpre] at h3 <;> simp at h3

/-- The three-element domain family `{{0, 1}, {2}}` on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def contExTwoDomThreeSets : Set (Set (Fin 3)) :=
  {{0, 1}, {2}}

/-- Unfolding equation for `contExTwoDomThreeSets`. -/
theorem contExTwoDomThreeSets_def :
    contExTwoDomThreeSets = ({{0, 1}, {2}} : Set (Set (Fin 3))) :=
  rfl

@[simp, grind =]
theorem mem_contExTwoDomThreeSets_iff {U : Set (Fin 3)} :
    U ∈ contExTwoDomThreeSets ↔ U = {0, 1} ∨ U = {2} := by
  simp [contExTwoDomThreeSets]

/-- `contExTwoDomThreeSets` is an anti-topology on `Fin 3`. -/
instance instIsAntiTopologyContExTwoDomThreeSets : IsAntiTopology contExTwoDomThreeSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_contExTwoDomThreeSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 0; simp at this
    · have := Set.ext_iff.mp h 2; simp at this
  · rw [mem_contExTwoDomThreeSets_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 2; simp at this
    · have := Set.ext_iff.mp h 0; simp at this
  · rintro A hA B hB hAB hsub
    rw [mem_contExTwoDomThreeSets_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hAB rfl
    · have := hsub (by simp : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3))); simp at this
    · have := hsub (by simp : (2 : Fin 3) ∈ ({2} : Set (Fin 3))); simp at this
    · exact hAB rfl

/-- The map `Fin 3 → Fin 5` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 4`. -/
@[expose, nolint defsWithUnderscore]
def contExTwoMap : Fin 3 → Fin 5 :=
  ![0, 1, 4]

/-- Unfolding equation for `contExTwoMap`. -/
theorem contExTwoMap_def : contExTwoMap = ![0, 1, 4] :=
  rfl

@[simp]
theorem contExTwoMap_zero : contExTwoMap 0 = 0 :=
  rfl

@[simp]
theorem contExTwoMap_one : contExTwoMap 1 = 1 :=
  rfl

@[simp]
theorem contExTwoMap_two : contExTwoMap 2 = 4 :=
  rfl

/-- The preimage of `{0, 1, 2, 3}` under `contExTwoMap` is `{0, 1}`. -/
theorem contExTwoMap_preimage_zero_one_two_three :
    contExTwoMap ⁻¹' ({0, 1, 2, 3} : Set (Fin 5)) = {0, 1} := by
  ext x
  fin_cases x <;> simp

/-- The preimage of `{4}` under `contExTwoMap` is `{2}`. -/
theorem contExTwoMap_preimage_four :
    contExTwoMap ⁻¹' ({4} : Set (Fin 5)) = {2} := by
  ext x
  fin_cases x <;> simp

/-- `contExTwoMap` is anti-continuous from `(Fin 3, contExTwoDomThreeSets)` to
`(Fin 5, contExTwoCodSets)`. -/
theorem isAntiContinuous_contExTwoMap :
    IsAntiContinuous contExTwoDomThreeSets contExTwoCodSets contExTwoMap := by
  intro A hA
  rw [mem_contExTwoCodSets_iff] at hA
  rcases hA with rfl | rfl
  · rw [contExTwoMap_preimage_zero_one_two_three]
    simp
  · rw [contExTwoMap_preimage_four]
    simp

/-! ### Infinite anti-continuous example and point-anti-continuous non-converse -/

/-- The family of unit-length closed intervals `[n, n + 1]` with natural-number endpoints in
`Set.Ici (0 : ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def nonnegUnitIntervalSets : Set (Set ↥(Set.Ici (0 : ℝ))) :=
  {V | ∃ n : ℕ, V = {y : ↥(Set.Ici (0 : ℝ)) | (n : ℝ) ≤ y.1 ∧ y.1 ≤ (n : ℝ) + 1}}

/-- Unfolding equation for `nonnegUnitIntervalSets`. -/
theorem nonnegUnitIntervalSets_def :
    nonnegUnitIntervalSets =
      {V | ∃ n : ℕ, V = {y : ↥(Set.Ici (0 : ℝ)) | (n : ℝ) ≤ y.1 ∧ y.1 ≤ (n : ℝ) + 1}} :=
  rfl

@[simp, grind =]
theorem mem_nonnegUnitIntervalSets_iff {V : Set ↥(Set.Ici (0 : ℝ))} :
    V ∈ nonnegUnitIntervalSets ↔
      ∃ n : ℕ, V = {y : ↥(Set.Ici (0 : ℝ)) | (n : ℝ) ≤ y.1 ∧ y.1 ≤ (n : ℝ) + 1} :=
  Iff.rfl

/-- `nonnegUnitIntervalSets` is an anti-topology on `Set.Ici (0 : ℝ)`. -/
instance instIsAntiTopologyNonnegUnitIntervalSets :
    IsAntiTopology nonnegUnitIntervalSets := by
  have : Nonempty ↥(Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rintro ⟨n, hn⟩
    let y : ↥(Set.Ici (0 : ℝ)) := ⟨(n : ℝ), Nat.cast_nonneg n⟩
    have hy : y ∈ (∅ : Set ↥(Set.Ici (0 : ℝ))) := by
      rw [hn]
      exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
    exact hy
  · rintro ⟨n, hn⟩
    let y : ↥(Set.Ici (0 : ℝ)) := ⟨(n : ℝ) + 2, add_nonneg (Nat.cast_nonneg n) zero_le_two⟩
    have hy : y ∈ {z : ↥(Set.Ici (0 : ℝ)) | (n : ℝ) ≤ z.1 ∧ z.1 ≤ (n : ℝ) + 1} := by
      rw [← hn]
      exact Set.mem_univ y
    have h21 : (2 : ℝ) ≤ 1 := (add_le_add_iff_left (n : ℝ)).mp hy.2
    exact not_le_of_gt one_lt_two h21
  · rintro A hA B hB hAB hsub
    rw [mem_nonnegUnitIntervalSets_iff] at hA hB
    rcases hA with ⟨m, rfl⟩
    rcases hB with ⟨n, rfl⟩
    let y₀ : ↥(Set.Ici (0 : ℝ)) := ⟨(m : ℝ), Nat.cast_nonneg m⟩
    let y₁ : ↥(Set.Ici (0 : ℝ)) := ⟨(m : ℝ) + 1, add_nonneg (Nat.cast_nonneg m) zero_le_one⟩
    have hy₀ : y₀ ∈ {z : ↥(Set.Ici (0 : ℝ)) | (n : ℝ) ≤ z.1 ∧ z.1 ≤ (n : ℝ) + 1} :=
      hsub ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
    have hy₁ : y₁ ∈ {z : ↥(Set.Ici (0 : ℝ)) | (n : ℝ) ≤ z.1 ∧ z.1 ≤ (n : ℝ) + 1} :=
      hsub ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩
    have hmn_le : (m : ℝ) ≤ (n : ℝ) := (add_le_add_iff_right (1 : ℝ)).mp hy₁.2
    have hnm_le : (n : ℝ) ≤ (m : ℝ) := hy₀.1
    have hm : m = n := Nat.cast_inj.mp (le_antisymm hmn_le hnm_le)
    exact hAB (hm ▸ rfl)

/-- The family of consecutive pairs `{n, n + 1}` on `ℕ`. -/
@[expose, nolint defsWithUnderscore]
def natConsecutiveSets : Set (Set ℕ) :=
  {U | ∃ n : ℕ, U = {n, n + 1}}

/-- Unfolding equation for `natConsecutiveSets`. -/
theorem natConsecutiveSets_def :
    natConsecutiveSets = {U | ∃ n : ℕ, U = {n, n + 1}} :=
  rfl

@[simp, grind =]
theorem mem_natConsecutiveSets_iff {U : Set ℕ} :
    U ∈ natConsecutiveSets ↔ ∃ n : ℕ, U = {n, n + 1} :=
  Iff.rfl

/-- `natConsecutiveSets` is an anti-topology on `ℕ`. -/
instance instIsAntiTopologyNatConsecutiveSets : IsAntiTopology natConsecutiveSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rintro ⟨n, hn⟩
    have hmem : n ∈ (∅ : Set ℕ) := by
      rw [hn]
      exact Set.mem_insert n {n + 1}
    exact hmem
  · rintro ⟨n, hn⟩
    have hmem : n + 2 ∈ ({n, n + 1} : Set ℕ) := by
      rw [← hn]
      exact Set.mem_univ (n + 2)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega
  · rintro A hA B hB hAB hsub
    rw [mem_natConsecutiveSets_iff] at hA hB
    rcases hA with ⟨m, rfl⟩
    rcases hB with ⟨n, rfl⟩
    have hm : m ∈ ({n, n + 1} : Set ℕ) := hsub (Set.mem_insert m {m + 1})
    have hm1 : m + 1 ∈ ({n, n + 1} : Set ℕ) :=
      hsub (Set.mem_insert_of_mem m (Set.mem_singleton (m + 1)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm hm1
    have hmn : m = n := by omega
    exact hAB (hmn ▸ rfl)

/-- The canonical inclusion `ℕ → Set.Ici (0 : ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def natToNonneg (n : ℕ) : ↥(Set.Ici (0 : ℝ)) :=
  ⟨(n : ℝ), Nat.cast_nonneg n⟩

/-- Unfolding equation for `natToNonneg`. -/
theorem natToNonneg_def (n : ℕ) :
    natToNonneg n = ⟨(n : ℝ), Nat.cast_nonneg n⟩ :=
  rfl

@[simp, grind =]
theorem natToNonneg_coe (n : ℕ) : (natToNonneg n : ℝ) = (n : ℝ) :=
  rfl

/-- The preimage under `natToNonneg` of the unit interval `[n, n + 1]` in `Set.Ici (0 : ℝ)` is
`{n, n + 1}`. -/
theorem natToNonneg_preimage_unitInterval (n : ℕ) :
    natToNonneg ⁻¹' {y : ↥(Set.Ici (0 : ℝ)) | (n : ℝ) ≤ y.1 ∧ y.1 ≤ (n : ℝ) + 1} = {n, n + 1} := by
  ext k
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, natToNonneg_coe, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have h1 : (n : ℝ) ≤ (k : ℝ) ↔ n ≤ k := Nat.cast_le
  have h2 : (k : ℝ) ≤ (n : ℝ) + 1 ↔ k ≤ n + 1 := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_le
  rw [h1, h2]
  omega

/-- The inclusion `natToNonneg : ℕ → Set.Ici (0 : ℝ)` is anti-continuous from
`natConsecutiveSets` to `nonnegUnitIntervalSets`. -/
theorem isAntiContinuous_natToNonneg_consecutive :
    IsAntiContinuous natConsecutiveSets nonnegUnitIntervalSets natToNonneg := by
  intro V hV
  rw [mem_nonnegUnitIntervalSets_iff] at hV
  rcases hV with ⟨n, rfl⟩
  rw [natToNonneg_preimage_unitInterval n]
  exact ⟨n, rfl⟩

/-- The family of all singletons `{n}` on `ℕ`. -/
@[expose, nolint defsWithUnderscore]
def natSingletons : Set (Set ℕ) :=
  Set.range singleton

/-- Unfolding equation for `natSingletons`. -/
theorem natSingletons_def :
    natSingletons = Set.range (singleton : ℕ → Set ℕ) :=
  rfl

@[simp, grind =]
theorem mem_natSingletons_iff {U : Set ℕ} :
    U ∈ natSingletons ↔ ∃ n : ℕ, U = {n} := by
  simp only [natSingletons, Set.mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

/-- `natSingletons` is an anti-topology on `ℕ`. -/
instance instIsAntiTopologyNatSingletons : IsAntiTopology natSingletons := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_natSingletons_iff]
    rintro ⟨n, hn⟩
    exact Set.singleton_ne_empty n hn.symm
  · rw [mem_natSingletons_iff]
    rintro ⟨n, hn⟩
    have hmem : n + 1 ∈ ({n} : Set ℕ) := by
      rw [← hn]
      exact Set.mem_univ (n + 1)
    rw [Set.mem_singleton_iff] at hmem
    omega
  · rintro A hA B hB hAB hsub
    rw [mem_natSingletons_iff] at hA hB
    rcases hA with ⟨m, rfl⟩
    rcases hB with ⟨n, rfl⟩
    have hmn : m = n := Set.mem_singleton_iff.mp (hsub (Set.mem_singleton m))
    exact hAB (hmn ▸ rfl)

/-- The inclusion `natToNonneg : ℕ → Set.Ici (0 : ℝ)` is point-anti-continuous from
`natSingletons` to `nonnegUnitIntervalSets`. -/
theorem isPointAntiContinuous_natToNonneg_singletons :
    IsPointAntiContinuous natSingletons nonnegUnitIntervalSets natToNonneg := by
  intro k V _ hkV
  refine ⟨{k}, ⟨k, rfl⟩, Set.mem_singleton k, ?_⟩
  rw [Set.image_singleton]
  exact Set.singleton_subset_iff.mpr hkV

/-- The inclusion `natToNonneg : ℕ → Set.Ici (0 : ℝ)` is not anti-continuous from
`natSingletons` to `nonnegUnitIntervalSets`. -/
theorem not_isAntiContinuous_natToNonneg_singletons :
    ¬ IsAntiContinuous natSingletons nonnegUnitIntervalSets natToNonneg := by
  intro hf
  let V : Set ↥(Set.Ici (0 : ℝ)) :=
    {y : ↥(Set.Ici (0 : ℝ)) | (0 : ℝ) ≤ y.1 ∧ y.1 ≤ (0 : ℝ) + 1}
  have hV : V ∈ nonnegUnitIntervalSets := ⟨0, by simp [V]⟩
  have hpre : natToNonneg ⁻¹' V ∈ natSingletons := hf V hV
  rw [mem_natSingletons_iff] at hpre
  rcases hpre with ⟨m, hm⟩
  have hpre_eq : natToNonneg ⁻¹' V = {0, 1} := by
    simpa [V] using natToNonneg_preimage_unitInterval 0
  rw [hpre_eq] at hm
  have h0 : (0 : ℕ) ∈ ({m} : Set ℕ) := hm ▸ Set.mem_insert 0 {1}
  have h1 : (1 : ℕ) ∈ ({m} : Set ℕ) := hm ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
  rw [Set.mem_singleton_iff] at h0 h1
  omega

/-- Point-anti-continuity does not imply anti-continuity between anti-topological spaces. -/
theorem exists_isPointAntiContinuous_not_isAntiContinuous :
    ∃ (X Y : Type) (𝒯 : Set (Set X)) (𝒮 : Set (Set Y))
      (_ : IsAntiTopology 𝒯) (_ : IsAntiTopology 𝒮) (f : X → Y),
      IsPointAntiContinuous 𝒯 𝒮 f ∧ ¬ IsAntiContinuous 𝒯 𝒮 f :=
  ⟨ℕ, ↥(Set.Ici (0 : ℝ)), natSingletons, nonnegUnitIntervalSets,
    inferInstance, inferInstance, natToNonneg,
    isPointAntiContinuous_natToNonneg_singletons,
    not_isAntiContinuous_natToNonneg_singletons⟩

end Papers.arxiv_2202_10013

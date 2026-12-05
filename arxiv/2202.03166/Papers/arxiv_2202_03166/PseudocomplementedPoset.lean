module

/-
Source paper attribution (adapted work):
- Title: Filters and ideals in pseudocomplemented posets
- Authors: Ivan Chajda and Helmut Länger
- Source: arXiv:2202.03166 (v1), https://arxiv.org/abs/2202.03166
- Copyright: Copyright © 2022 Ivan Chajda and Helmut Länger (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint.
- Non-endorsement: Nothing in this adaptation implies endorsement by the original authors or
  licensors.
-/

public import Papers.arxiv_2202_03166.PosetIdealsFilters

/-!
# Pseudocomplemented Posets, Boolean and Dense Elements, and `*`-Ideals

This module formalizes pseudocomplemented posets, Boolean and dense elements, the complement
preimage and image operators on subsets, `*`-ideals, and the `*`-condition predicate from
`arXiv:2202.03166v1` (lines 272–501) under standard Lean axioms, building directly on
`Papers.arxiv_2202_03166.PosetIdealsFilters`:

1. **Pseudocomplements and pseudocomplemented posets**: `IsPseudocomplement a c` expressing that `c`
   is the greatest element `x` with `lowerCone a x = {⊥}`, uniqueness of pseudocomplements, the
   `Prop` mixin class `IsPseudocomplementedPoset P`, and the bridge instance showing every
   `HeytingAlgebra` is a pseudocomplemented poset.
2. **Boolean and dense elements**: `IsBooleanElem` ($a^{**} = a$), `booleanSet` ($B(\mathbf{P})$),
   `IsDenseElem` ($a^* = 0$), and `denseSet` ($D(\mathbf{P})$).
3. **Fundamental identities on pseudocomplemented posets**: antitonicity of pseudocomplementation,
   `a ≤ aᶜᶜ`, `aᶜᶜᶜ = aᶜ`, `lowerCone a aᶜ = {⊥}`, symmetry `a ≤ bᶜ ↔ b ≤ aᶜ` and the six-way
   `List.TFAE` characterization of `lowerCone a b = {⊥}`, the greatest element `topElem P`
   ($1 := 0^*$) and its interaction with filters and proper ideals, range and intersection laws
   `booleanSet P = Set.range (·ᶜ)` and `booleanSet P ∩ denseSet P = {topElem P}`, and upward
   closure of `denseSet P`.
4. **Complement preimage and image operators**: `complPreimage` ($A_*$) and `complImage` ($A^*$),
   together with preservation of `Set.univ`, disjointness of proper filters from their complement
   preimages, double-complement invariance of membership in `complPreimage A`, monotonicity, and
   compatibility with indexed unions and intersections.
5. **`*`-Ideals and their characterizations**: `Ideal.IsStarIdeal`, the sufficient and necessary
   conditions via `complImage (complImage I) ⊆ I` and contraposition, the canonical `*`-ideal
   `PFilter.starIdeal F` ($F_*$) associated with any filter `F`, principal identities
   `complPreimage (Set.Ici a) = Set.Iic aᶜ` and `PFilter.starIdeal (Order.PFilter.principal a) =
   Order.Ideal.principal aᶜ`, disjointness of proper `*`-ideals from `denseSet P`, the three-way
   `List.TFAE` characterization of Boolean elements via principal `*`-ideals, and the equivalence
   between `denseSet P = {topElem P}` and disjointness of all proper ideals from `denseSet P`.
6. **The `*`-condition predicate**: `IsStarPartition S` expressing that for every `x : P`, exactly
   one of `x` and `xᶜ` belongs to `S`, together with set-complementation invariance and transfer
   across `Order.Ideal.primeComplEquiv`.

## Main declarations

- `Papers.arxiv_2202_03166.IsPseudocomplement`,
  `Papers.arxiv_2202_03166.IsPseudocomplementedPoset`,
  `Papers.arxiv_2202_03166.instIsPseudocomplementedPosetOfHeytingAlgebra`: elementwise
  pseudocomplement predicate, pseudocomplemented poset `Prop` class, and Heyting algebra instance.
- `Papers.arxiv_2202_03166.IsBooleanElem`, `Papers.arxiv_2202_03166.booleanSet`,
  `Papers.arxiv_2202_03166.IsDenseElem`, `Papers.arxiv_2202_03166.denseSet`: Boolean and dense
  elements and their carrier sets.
- `Papers.arxiv_2202_03166.compl_anti`, `Papers.arxiv_2202_03166.le_compl_compl`,
  `Papers.arxiv_2202_03166.compl_compl_compl`, `Papers.arxiv_2202_03166.le_compl_comm`,
  `Papers.arxiv_2202_03166.lowerCone_eq_singleton_bot_tfae`, `Papers.arxiv_2202_03166.topElem`,
  `Papers.arxiv_2202_03166.booleanSet_eq_range_compl`,
  `Papers.arxiv_2202_03166.booleanSet_inter_denseSet`,
  `Papers.arxiv_2202_03166.isUpperSet_denseSet`: elementary laws of pseudocomplemented posets.
- `Papers.arxiv_2202_03166.complPreimage`, `Papers.arxiv_2202_03166.complImage`: subset
  operators $A_*$ and $A^*$ and their algebraic and lattice-theoretic properties.
- `Papers.arxiv_2202_03166.Ideal.IsStarIdeal`, `Papers.arxiv_2202_03166.PFilter.starIdeal`,
  `Papers.arxiv_2202_03166.Ideal.isStarIdeal_of_complImage_complImage_subset`,
  `Papers.arxiv_2202_03166.PFilter.starIdeal_principal`,
  `Papers.arxiv_2202_03166.Ideal.IsStarIdeal.disjoint_denseSet_of_isProper`,
  `Papers.arxiv_2202_03166.isBooleanElem_tfae`,
  `Papers.arxiv_2202_03166.denseSet_eq_singleton_topElem_iff`: theory of `*`-ideals and their
  interaction with Boolean and dense elements.
- `Papers.arxiv_2202_03166.IsStarPartition`,
  `Papers.arxiv_2202_03166.isStarPartition_compl_iff`,
  `Papers.arxiv_2202_03166.Ideal.isStarPartition_compl_iff`,
  `Papers.arxiv_2202_03166.PFilter.isStarPartition_compl_iff`: the `*`-condition predicate and its
  invariance under complementation of prime ideals and filters.

## Source correspondence

From `arXiv:2202.03166v1` (`main.tex`, lines 272–501):

- Lines 272–278 (pseudocomplements, pseudocomplemented posets, Boolean and dense elements):
  `IsPseudocomplement`, `isPseudocomplement_def`, `isPseudocomplement_iff_forall_le`,
  `IsPseudocomplement.unique`, `IsPseudocomplementedPoset`,
  `le_compl_iff_lowerCone_eq_singleton_bot`, `lowerCone_eq_singleton_bot_iff_le_compl`,
  `isPseudocomplement_compl`, `instIsPseudocomplementedPosetOfHeytingAlgebra`, `IsBooleanElem`,
  `isBooleanElem_def`, `isBooleanElem_iff`, `booleanSet`, `booleanSet_def`, `mem_booleanSet`,
  `IsDenseElem`, `isDenseElem_def`, `isDenseElem_iff`, `denseSet`, `denseSet_def`, `mem_denseSet`.
- Lines 381–389 (fundamental facts on pseudocomplemented posets, bullets 1–6): `compl_anti`,
  `le_compl_compl`, `compl_compl_compl`, `lowerCone_self_compl`, `lowerCone_compl_self`,
  `le_compl_comm`, `lowerCone_eq_singleton_bot_tfae`, `topElem`, `topElem_def`, `le_topElem`,
  `isGreatest_univ_topElem`, `topElem_compl`, `topElem_eq_top`, `PFilter.topElem_mem`,
  `Ideal.topElem_mem_iff_eq_univ`, `Ideal.isProper_iff_topElem_notMem`, `isBooleanElem_bot`,
  `isBooleanElem_topElem`, `isBooleanElem_compl`, `booleanSet_eq_range_compl`,
  `isDenseElem_topElem`, `booleanSet_inter_denseSet`, `IsDenseElem.mono`, `isUpperSet_denseSet`.
- Line 390 and Lemma 13 (`\label{lem4}`, lines 392–412): `complPreimage`, `complPreimage_def`,
  `mem_complPreimage`, `complImage`, `complImage_def`, `mem_complImage`,
  `Ideal.coe_eq_univ_iff_complPreimage_eq_univ`, `PFilter.coe_eq_univ_iff_complPreimage_eq_univ`,
  `Ideal.isProper_iff_complPreimage_ne_univ`, `PFilter.isProper_iff_complPreimage_ne_univ`,
  `PFilter.IsProper.disjoint_complPreimage`, `PFilter.IsProper.inter_complPreimage_eq_empty`,
  `mem_complPreimage_compl_compl_iff`, `mem_complPreimage_iff_compl_compl_mem`,
  `complPreimage_mono`, `complPreimage_iUnion`, `complPreimage_iInter`.
- Lines 416–436 (`*`-ideals and Theorem 14): `Ideal.IsStarIdeal`, `Ideal.isStarIdeal_iff`,
  `Ideal.IsStarIdeal.compl_compl_mem`, `Ideal.IsStarIdeal.complImage_complImage_subset`,
  `Ideal.isPFilter_complPreimage_of_complImage_complImage_subset`,
  `Ideal.isStarIdeal_of_complImage_complImage_subset`.
- Lemma 15 (`\label{lem3}`, lines 440–454): `isIdeal_complPreimage_pfilter`, `PFilter.starIdeal`,
  `PFilter.coe_starIdeal`, `PFilter.mem_starIdeal`, `PFilter.isStarIdeal_starIdeal`,
  `complPreimage_Ici`, `PFilter.starIdeal_principal`, `Ideal.isStarIdeal_principal_compl`.
- Lemma 17 (`\label{lem2}`, lines 462–468): `Ideal.IsStarIdeal.disjoint_denseSet_of_isProper`,
  `Ideal.IsStarIdeal.not_isDenseElem_of_mem_of_isProper`.
- Theorem 18 (`\label{th1}`, lines 472–498): `isBooleanElem_tfae`,
  `Ideal.isStarIdeal_principal_iff_isBooleanElem`, `denseSet_eq_singleton_topElem_iff`.
- Line 500 (`*`-condition and prime complement invariance): `IsStarPartition`,
  `isStarPartition_def`, `isStarPartition_iff_mem_iff_compl_notMem`, `isStarPartition_compl_iff`,
  `Ideal.isStarPartition_compl_iff`, `PFilter.isStarPartition_compl_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2202_03166

/-! ### Pseudocomplements and Pseudocomplemented Posets -/

section PseudocomplementDefs

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- An element `c : P` is the pseudocomplement of `a : P` in a poset with bottom `⊥` if `c` is the
greatest element `x : P` satisfying `lowerCone a x = {⊥}`. -/
def IsPseudocomplement (a c : P) : Prop :=
  IsGreatest {x : P | lowerCone a x = {⊥}} c

/-- Definitional unfolding of `IsPseudocomplement`. -/
lemma isPseudocomplement_def (a c : P) :
    IsPseudocomplement a c ↔ IsGreatest {x : P | lowerCone a x = {⊥}} c :=
  Iff.rfl

/-- An element `c` is the pseudocomplement of `a` if and only if for every `x : P`,
`lowerCone a x = {⊥}` is equivalent to `x ≤ c`. -/
theorem isPseudocomplement_iff_forall_le {a c : P} :
    IsPseudocomplement a c ↔ ∀ x : P, lowerCone a x = {⊥} ↔ x ≤ c := by
  rw [isPseudocomplement_def]
  refine ⟨fun ⟨hc, hmax⟩ x ↦ ⟨fun hx ↦ hmax hx, fun hxc ↦ ?_⟩, fun h ↦ ⟨(h c).mpr le_rfl, ?_⟩⟩
  · refine Set.Subset.antisymm (fun z hz ↦ ?_)
      (Set.singleton_subset_iff.mpr (bot_mem_lowerCone a x))
    rw [mem_lowerCone] at hz
    have hzc : z ∈ lowerCone a c := mem_lowerCone.mpr ⟨hz.1, hz.2.trans hxc⟩
    rwa [hc] at hzc
  · intro x hx
    exact (h x).mp hx

/-- Uniqueness of the pseudocomplement of an element in a poset with bottom. -/
theorem IsPseudocomplement.unique {a c₁ c₂ : P}
    (h₁ : IsPseudocomplement a c₁) (h₂ : IsPseudocomplement a c₂) : c₁ = c₂ :=
  IsGreatest.unique h₁ h₂

end PseudocomplementDefs

/-- A poset `P` with bottom `⊥` and unary operation `ᶜ` (`Compl P`) is a pseudocomplemented poset
if for all `a, x : P`, `x ≤ aᶜ` holds if and only if `lowerCone a x = {⊥}`. -/
class IsPseudocomplementedPoset (P : Type*) [PartialOrder P] [OrderBot P] [Compl P] : Prop where
  /-- An element `x` lies below the pseudocomplement `aᶜ` if and only if `lowerCone a x = {⊥}`. -/
  le_compl_iff_lowerCone_eq_singleton_bot (a x : P) : x ≤ aᶜ ↔ lowerCone a x = {⊥}

section PseudocomplementedBasic

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]

/-- In a pseudocomplemented poset, `x ≤ aᶜ` holds if and only if `lowerCone a x = {⊥}`. -/
theorem le_compl_iff_lowerCone_eq_singleton_bot {a x : P} :
    x ≤ aᶜ ↔ lowerCone a x = {⊥} :=
  IsPseudocomplementedPoset.le_compl_iff_lowerCone_eq_singleton_bot a x

/-- In a pseudocomplemented poset, `lowerCone a x = {⊥}` holds if and only if `x ≤ aᶜ`. -/
theorem lowerCone_eq_singleton_bot_iff_le_compl {a x : P} :
    lowerCone a x = {⊥} ↔ x ≤ aᶜ :=
  (IsPseudocomplementedPoset.le_compl_iff_lowerCone_eq_singleton_bot a x).symm

/-- In a pseudocomplemented poset, `aᶜ` is the pseudocomplement of `a`. -/
theorem isPseudocomplement_compl (a : P) : IsPseudocomplement a aᶜ :=
  isPseudocomplement_iff_forall_le.mpr fun _ ↦ lowerCone_eq_singleton_bot_iff_le_compl

end PseudocomplementedBasic

/-- Every Heyting algebra is a pseudocomplemented poset under its Heyting negation `ᶜ`. -/
instance (priority := 100) instIsPseudocomplementedPosetOfHeytingAlgebra
    {P : Type*} [HeytingAlgebra P] : IsPseudocomplementedPoset P where
  le_compl_iff_lowerCone_eq_singleton_bot a x := by
    rw [le_compl_iff_disjoint_left, disjoint_iff_inf_le]
    refine ⟨fun h ↦ Set.Subset.antisymm (fun z hz ↦ ?_)
        (Set.singleton_subset_iff.mpr (bot_mem_lowerCone a x)),
      fun h ↦ ?_⟩
    · rw [mem_lowerCone] at hz
      exact Set.mem_singleton_iff.mpr (le_bot_iff.mp ((le_inf hz.1 hz.2).trans h))
    · have hmem : a ⊓ x ∈ lowerCone a x := mem_lowerCone.mpr ⟨inf_le_left, inf_le_right⟩
      rw [h, Set.mem_singleton_iff] at hmem
      exact hmem.le

/-! ### Boolean and Dense Elements -/

section BooleanAndDenseDefs

/-- An element `a` of a type with `Compl` is Boolean if `aᶜᶜ = a`. -/
def IsBooleanElem {P : Type*} [Compl P] (a : P) : Prop :=
  aᶜᶜ = a

/-- Definitional unfolding of `IsBooleanElem`. -/
lemma isBooleanElem_def {P : Type*} [Compl P] (a : P) :
    IsBooleanElem a ↔ aᶜᶜ = a :=
  Iff.rfl

/-- Characterization of `IsBooleanElem a` as `aᶜᶜ = a`. -/
@[simp, grind =]
lemma isBooleanElem_iff {P : Type*} [Compl P] {a : P} :
    IsBooleanElem a ↔ aᶜᶜ = a :=
  Iff.rfl

/-- The set $B(\mathbf{P}) = \{a \in P \mid a^{**} = a\}$ of Boolean elements of `P`. -/
def booleanSet (P : Type*) [Compl P] : Set P :=
  {a : P | IsBooleanElem a}

/-- Definitional unfolding of `booleanSet`. -/
lemma booleanSet_def (P : Type*) [Compl P] :
    booleanSet P = {a : P | IsBooleanElem a} :=
  rfl

/-- Membership in `booleanSet P` holds if and only if the element is Boolean. -/
@[simp, grind =]
lemma mem_booleanSet {P : Type*} [Compl P] {a : P} :
    a ∈ booleanSet P ↔ IsBooleanElem a :=
  Iff.rfl

/-- An element `a` of a type with `Bot` and `Compl` is dense if `aᶜ = ⊥`. -/
def IsDenseElem {P : Type*} [Bot P] [Compl P] (a : P) : Prop :=
  aᶜ = ⊥

/-- Definitional unfolding of `IsDenseElem`. -/
lemma isDenseElem_def {P : Type*} [Bot P] [Compl P] (a : P) :
    IsDenseElem a ↔ aᶜ = ⊥ :=
  Iff.rfl

/-- Characterization of `IsDenseElem a` as `aᶜ = ⊥`. -/
@[simp, grind =]
lemma isDenseElem_iff {P : Type*} [Bot P] [Compl P] {a : P} :
    IsDenseElem a ↔ aᶜ = ⊥ :=
  Iff.rfl

/-- The set $D(\mathbf{P}) = \{a \in P \mid a^* = 0\}$ of dense elements of `P`. -/
def denseSet (P : Type*) [Bot P] [Compl P] : Set P :=
  {a : P | IsDenseElem a}

/-- Definitional unfolding of `denseSet`. -/
lemma denseSet_def (P : Type*) [Bot P] [Compl P] :
    denseSet P = {a : P | IsDenseElem a} :=
  rfl

/-- Membership in `denseSet P` holds if and only if the element is dense. -/
@[simp, grind =]
lemma mem_denseSet {P : Type*} [Bot P] [Compl P] {a : P} :
    a ∈ denseSet P ↔ IsDenseElem a :=
  Iff.rfl

/-- The greatest element $1 := 0^*$ (`(⊥ : P)ᶜ`) of a poset with bottom and pseudocomplementation,
defined without registering a global `OrderTop P` instance so existing `OrderTop` structures remain
diamond-free. -/
def topElem (P : Type*) [Bot P] [Compl P] : P :=
  (⊥ : P)ᶜ

/-- Definitional unfolding of `topElem`. -/
lemma topElem_def (P : Type*) [Bot P] [Compl P] :
    topElem P = (⊥ : P)ᶜ :=
  rfl

end BooleanAndDenseDefs

/-! ### Fundamental Properties of Pseudocomplemented Posets -/

section FundamentalProperties

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]

/-- In a pseudocomplemented poset, the lower cone of `a` and `aᶜ` is `{⊥}`. -/
@[simp]
theorem lowerCone_self_compl (a : P) : lowerCone a aᶜ = {⊥} :=
  le_compl_iff_lowerCone_eq_singleton_bot.mp le_rfl

/-- In a pseudocomplemented poset, the lower cone of `aᶜ` and `a` is `{⊥}`. -/
@[simp]
theorem lowerCone_compl_self (a : P) : lowerCone aᶜ a = {⊥} := by
  rw [lowerCone_comm, lowerCone_self_compl]

/-- Galois-style symmetry of pseudocomplementation: `a ≤ bᶜ` holds if and only if `b ≤ aᶜ`. -/
theorem le_compl_comm {a b : P} : a ≤ bᶜ ↔ b ≤ aᶜ := by
  rw [le_compl_iff_lowerCone_eq_singleton_bot, lowerCone_comm,
    ← le_compl_iff_lowerCone_eq_singleton_bot]

/-- Every element of a pseudocomplemented poset lies below its double pseudocomplement `aᶜᶜ`. -/
theorem le_compl_compl (a : P) : a ≤ aᶜᶜ :=
  le_compl_comm.mp le_rfl

/-- Pseudocomplementation on a pseudocomplemented poset is antitone: `a ≤ b` implies `bᶜ ≤ aᶜ`. -/
theorem compl_anti {a b : P} (h : a ≤ b) : bᶜ ≤ aᶜ :=
  le_compl_comm.mp (h.trans (le_compl_compl b))

/-- Triple pseudocomplementation collapses to single pseudocomplementation: `aᶜᶜᶜ = aᶜ`. -/
@[simp, grind =]
theorem compl_compl_compl (a : P) : aᶜᶜᶜ = aᶜ :=
  le_antisymm (compl_anti (le_compl_compl a)) (le_compl_compl aᶜ)

/-- Six-way equivalence for `lowerCone a b = {⊥}` in a pseudocomplemented poset:
`lowerCone a b = {⊥}`, `a ≤ bᶜ`, `aᶜᶜ ≤ bᶜ`, `b ≤ aᶜ`, `bᶜᶜ ≤ aᶜ`, and
`lowerCone aᶜᶜ b = {⊥}`. -/
theorem lowerCone_eq_singleton_bot_tfae (a b : P) :
    List.TFAE
      [lowerCone a b = {⊥},
       a ≤ bᶜ,
       aᶜᶜ ≤ bᶜ,
       b ≤ aᶜ,
       bᶜᶜ ≤ aᶜ,
       lowerCone aᶜᶜ b = {⊥}] := by
  tfae_have 1 → 2
  | h => by
    rw [lowerCone_comm] at h
    exact lowerCone_eq_singleton_bot_iff_le_compl.mp h
  tfae_have 2 → 3
  | h => (compl_anti (compl_anti h)).trans_eq (compl_compl_compl b)
  tfae_have 3 → 4
  | h => le_compl_comm.mp ((le_compl_compl a).trans h)
  tfae_have 4 → 5
  | h => (compl_anti (compl_anti h)).trans_eq (compl_compl_compl a)
  tfae_have 5 → 6
  | h => by
    have hba : b ≤ aᶜᶜᶜ := (le_compl_compl b).trans (h.trans_eq (compl_compl_compl a).symm)
    exact le_compl_iff_lowerCone_eq_singleton_bot.mp hba
  tfae_have 6 → 1
  | h => by
    have hb : b ≤ aᶜᶜᶜ := le_compl_iff_lowerCone_eq_singleton_bot.mpr h
    rw [compl_compl_compl] at hb
    exact le_compl_iff_lowerCone_eq_singleton_bot.mp hb
  tfae_finish

/-- Every element `a` of a pseudocomplemented poset lies below `topElem P = (⊥ : P)ᶜ`. -/
theorem le_topElem (a : P) : a ≤ topElem P := by
  rw [topElem_def, le_compl_iff_lowerCone_eq_singleton_bot]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr (bot_mem_lowerCone ⊥ a))
  exact Set.mem_singleton_iff.mpr (le_bot_iff.mp (mem_lowerCone.mp hx).1)

/-- In a pseudocomplemented poset, `topElem P` is the greatest element of `Set.univ`. -/
theorem isGreatest_univ_topElem : IsGreatest (Set.univ : Set P) (topElem P) :=
  ⟨trivial, fun a _ ↦ le_topElem a⟩

/-- The pseudocomplement of `topElem P` is `⊥`. -/
@[simp, grind =]
theorem topElem_compl : (topElem P)ᶜ = ⊥ := by
  refine le_bot_iff.mp ?_
  have hmem : (topElem P)ᶜ ∈ lowerCone (topElem P) (topElem P)ᶜ :=
    mem_lowerCone.mpr ⟨le_topElem _, le_rfl⟩
  rw [lowerCone_self_compl, Set.mem_singleton_iff] at hmem
  exact hmem.le

/-- When `P` carries an `OrderTop P` instance, `topElem P` coincides with `⊤`. -/
@[simp]
theorem topElem_eq_top [OrderTop P] : topElem P = ⊤ :=
  le_antisymm le_top (le_topElem ⊤)

/-- Every filter of a pseudocomplemented poset contains `topElem P`. -/
@[simp]
theorem PFilter.topElem_mem (F : Order.PFilter P) : topElem P ∈ F := by
  obtain ⟨x, hx⟩ := F.nonempty
  exact F.mem_of_le (le_topElem x) hx

/-- An ideal `I` of a pseudocomplemented poset contains `topElem P` if and only if its carrier is
`Set.univ`. -/
theorem Ideal.topElem_mem_iff_eq_univ (I : Order.Ideal P) :
    topElem P ∈ I ↔ (I : Set P) = Set.univ :=
  ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ I.lower (le_topElem x) h,
   fun h ↦ by rw [← SetLike.mem_coe, h]; trivial⟩

/-- An ideal `I` of a pseudocomplemented poset is proper if and only if `topElem P ∉ I`. -/
theorem Ideal.isProper_iff_topElem_notMem (I : Order.Ideal P) :
    I.IsProper ↔ topElem P ∉ I := by
  rw [Order.Ideal.isProper_iff, ne_eq, Ideal.topElem_mem_iff_eq_univ]

/-- Double pseudocomplement of `⊥` in a pseudocomplemented poset equals `⊥`. -/
@[simp, grind =]
theorem bot_compl_compl : (⊥ : P)ᶜᶜ = ⊥ := by
  rw [← topElem_def, topElem_compl]

/-- The bottom element `⊥` of a pseudocomplemented poset is Boolean. -/
theorem isBooleanElem_bot : IsBooleanElem (⊥ : P) :=
  bot_compl_compl

/-- The greatest element `topElem P` of a pseudocomplemented poset is Boolean. -/
theorem isBooleanElem_topElem : IsBooleanElem (topElem P) := by
  rw [isBooleanElem_iff, topElem_def, compl_compl_compl]

/-- Every pseudocomplement `aᶜ` in a pseudocomplemented poset is a Boolean element. -/
theorem isBooleanElem_compl (a : P) : IsBooleanElem aᶜ :=
  compl_compl_compl a

/-- The set `booleanSet P` of Boolean elements equals the range of `(·ᶜ : P → P)`. -/
theorem booleanSet_eq_range_compl : booleanSet P = Set.range (·ᶜ : P → P) := by
  ext a
  simp only [mem_booleanSet, isBooleanElem_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨aᶜ, h⟩, fun ⟨x, hx⟩ ↦ hx ▸ compl_compl_compl x⟩

/-- The greatest element `topElem P` of a pseudocomplemented poset is dense. -/
theorem isDenseElem_topElem : IsDenseElem (topElem P) :=
  topElem_compl

/-- In a pseudocomplemented poset, the only element that is both Boolean and dense is
`topElem P`. -/
@[simp]
theorem booleanSet_inter_denseSet : booleanSet P ∩ denseSet P = {topElem P} := by
  ext a
  simp only [Set.mem_inter_iff, mem_booleanSet, isBooleanElem_iff, mem_denseSet, isDenseElem_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hbool, hdense⟩ ↦ ?_, fun ha ↦ ?_⟩
  · rw [← hbool, hdense, ← topElem_def]
  · subst ha
    exact ⟨isBooleanElem_topElem, isDenseElem_topElem⟩

/-- Dense elements in a pseudocomplemented poset are upward closed: if `a` is dense and `a ≤ b`,
then `b` is dense. -/
theorem IsDenseElem.mono {a b : P} (ha : IsDenseElem a) (hab : a ≤ b) : IsDenseElem b := by
  rw [isDenseElem_iff] at ha ⊢
  exact le_bot_iff.mp ((compl_anti hab).trans_eq ha)

/-- The set `denseSet P` of dense elements of a pseudocomplemented poset is an upper set. -/
theorem isUpperSet_denseSet : IsUpperSet (denseSet P) :=
  fun _ _ hab ha ↦ ha.mono hab

end FundamentalProperties

/-! ### Complement Preimage and Image Operators ($A_*$ and $A^*$) -/

section ComplPreimageImageDefs

variable {P : Type*} [Compl P]

/-- The complement preimage operator $A_* = \{x \in P \mid x^* \in A\}$ on subsets of a type with
`Compl`. -/
def complPreimage (A : Set P) : Set P :=
  {x : P | xᶜ ∈ A}

/-- Definitional unfolding of `complPreimage`. -/
lemma complPreimage_def (A : Set P) : complPreimage A = {x : P | xᶜ ∈ A} :=
  rfl

/-- Membership in `complPreimage A` holds if and only if `xᶜ ∈ A`. -/
@[simp, grind =]
lemma mem_complPreimage {A : Set P} {x : P} : x ∈ complPreimage A ↔ xᶜ ∈ A :=
  Iff.rfl

/-- The complement image operator $A^* = \{x^* \mid x \in A\}$ on subsets of a type with
`Compl`. -/
def complImage (A : Set P) : Set P :=
  (·ᶜ) '' A

/-- Definitional unfolding of `complImage`. -/
lemma complImage_def (A : Set P) : complImage A = (·ᶜ) '' A :=
  rfl

/-- Membership in `complImage A` holds if and only if `y = xᶜ` for some `x ∈ A`. -/
@[simp, grind =]
lemma mem_complImage {A : Set P} {y : P} : y ∈ complImage A ↔ ∃ x ∈ A, xᶜ = y :=
  Set.mem_image _ _ _

/-- Monotonicity of `complPreimage` with respect to subset inclusion. -/
theorem complPreimage_mono {A B : Set P} (h : A ⊆ B) : complPreimage A ⊆ complPreimage B :=
  fun _ hx ↦ h hx

/-- `complPreimage` commutes with arbitrary indexed unions. -/
@[simp]
theorem complPreimage_iUnion {ι : Sort*} (A : ι → Set P) :
    complPreimage (⋃ i, A i) = ⋃ i, complPreimage (A i) := by
  ext x
  simp

/-- `complPreimage` commutes with arbitrary indexed intersections. -/
@[simp]
theorem complPreimage_iInter {ι : Sort*} (A : ι → Set P) :
    complPreimage (⋂ i, A i) = ⋂ i, complPreimage (A i) := by
  ext x
  simp

end ComplPreimageImageDefs

section ComplPreimageLemmas

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]

/-- For an ideal `I` of a pseudocomplemented poset, `(I : Set P) = Set.univ` if and only if
`complPreimage (I : Set P) = Set.univ`. -/
theorem Ideal.coe_eq_univ_iff_complPreimage_eq_univ (I : Order.Ideal P) :
    (I : Set P) = Set.univ ↔ complPreimage (I : Set P) = Set.univ := by
  rw [← Ideal.topElem_mem_iff_eq_univ, topElem_def]
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun h ↦ ?_⟩
  · exact I.lower (compl_anti (bot_le : (⊥ : P) ≤ x)) h
  · have hmem : (⊥ : P) ∈ complPreimage (I : Set P) := by
      rw [h]
      trivial
    exact hmem

/-- An ideal `I` of a pseudocomplemented poset is proper if and only if
`complPreimage (I : Set P) ≠ Set.univ`. -/
theorem Ideal.isProper_iff_complPreimage_ne_univ (I : Order.Ideal P) :
    I.IsProper ↔ complPreimage (I : Set P) ≠ Set.univ := by
  rw [Order.Ideal.isProper_iff, ne_eq, Ideal.coe_eq_univ_iff_complPreimage_eq_univ]

/-- For a filter `F` of a pseudocomplemented poset, `(F : Set P) = Set.univ` if and only if
`complPreimage (F : Set P) = Set.univ`. -/
theorem PFilter.coe_eq_univ_iff_complPreimage_eq_univ (F : Order.PFilter P) :
    (F : Set P) = Set.univ ↔ complPreimage (F : Set P) = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun h ↦ ?_⟩
  · change xᶜ ∈ (F : Set P)
    rw [h]
    trivial
  · have hmem : topElem P ∈ complPreimage (F : Set P) := by
      rw [h]
      trivial
    rw [mem_complPreimage, topElem_compl] at hmem
    exact Set.eq_univ_of_forall fun x ↦ F.mem_of_le bot_le hmem

/-- A filter `F` of a pseudocomplemented poset is proper if and only if
`complPreimage (F : Set P) ≠ Set.univ`. -/
theorem PFilter.isProper_iff_complPreimage_ne_univ (F : Order.PFilter P) :
    F.IsProper ↔ complPreimage (F : Set P) ≠ Set.univ := by
  rw [Order.PFilter.isProper_iff, ne_eq, PFilter.coe_eq_univ_iff_complPreimage_eq_univ]

/-- Any proper filter `F` of a pseudocomplemented poset is disjoint from
`complPreimage (F : Set P)`. -/
theorem PFilter.IsProper.disjoint_complPreimage {F : Order.PFilter P} (hF : F.IsProper) :
    Disjoint (F : Set P) (complPreimage (F : Set P)) := by
  rw [Set.disjoint_left]
  intro b hbF hbPre
  rw [mem_complPreimage] at hbPre
  obtain ⟨z, hzF, hzb, hzb'⟩ := F.directed b hbF bᶜ hbPre
  have hzCone : z ∈ lowerCone b bᶜ := mem_lowerCone.mpr ⟨hzb, hzb'⟩
  rw [lowerCone_self_compl, Set.mem_singleton_iff] at hzCone
  subst hzCone
  exact Order.PFilter.isProper_iff_bot_notMem.mp hF hzF

/-- Intersection form of `PFilter.IsProper.disjoint_complPreimage`: for a proper filter `F`,
`(F : Set P) ∩ complPreimage (F : Set P) = ∅`. -/
theorem PFilter.IsProper.inter_complPreimage_eq_empty {F : Order.PFilter P} (hF : F.IsProper) :
    (F : Set P) ∩ complPreimage (F : Set P) = ∅ :=
  (PFilter.IsProper.disjoint_complPreimage hF).eq_bot

/-- Double pseudocomplementation preserves membership in `complPreimage A`:
`aᶜᶜ ∈ complPreimage A ↔ a ∈ complPreimage A`. -/
@[grind =]
theorem mem_complPreimage_compl_compl_iff {A : Set P} {a : P} :
    aᶜᶜ ∈ complPreimage A ↔ a ∈ complPreimage A := by
  rw [mem_complPreimage, compl_compl_compl, mem_complPreimage]

/-- Symmetry form of `mem_complPreimage_compl_compl_iff`: `a ∈ complPreimage A` holds if and only
if `aᶜᶜ ∈ complPreimage A`. -/
theorem mem_complPreimage_iff_compl_compl_mem {A : Set P} {a : P} :
    a ∈ complPreimage A ↔ aᶜᶜ ∈ complPreimage A :=
  mem_complPreimage_compl_compl_iff.symm

end ComplPreimageLemmas

/-! ### `*`-Ideals and Their Characterizations -/

namespace Ideal

/-- An ideal `I : Order.Ideal P` of a preorder with `Compl` is a `*`-ideal if its carrier equals
`complPreimage (F : Set P)` for some filter `F : Order.PFilter P`. -/
def IsStarIdeal {P : Type*} [Preorder P] [Compl P] (I : Order.Ideal P) : Prop :=
  ∃ F : Order.PFilter P, complPreimage (F : Set P) = (I : Set P)

/-- Definitional characterization of `Ideal.IsStarIdeal`. -/
@[grind =]
lemma isStarIdeal_iff {P : Type*} [Preorder P] [Compl P] {I : Order.Ideal P} :
    IsStarIdeal I ↔ ∃ F : Order.PFilter P, complPreimage (F : Set P) = (I : Set P) :=
  Iff.rfl

end Ideal

section StarIdealCharacterizations

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]

/-- Every `*`-ideal `I` of a pseudocomplemented poset is closed under double pseudocomplementation:
`a ∈ I` implies `aᶜᶜ ∈ I`. -/
theorem Ideal.IsStarIdeal.compl_compl_mem {I : Order.Ideal P} (hI : Ideal.IsStarIdeal I)
    {a : P} (ha : a ∈ I) : aᶜᶜ ∈ I := by
  obtain ⟨F, hF⟩ := hI
  have haF : a ∈ complPreimage (F : Set P) := by
    rw [hF]
    exact ha
  have haF' : aᶜᶜ ∈ complPreimage (F : Set P) := mem_complPreimage_compl_compl_iff.mpr haF
  rwa [hF] at haF'

/-- If `I` is a `*`-ideal of a pseudocomplemented poset, then `I^{**} ⊆ I`
(`complImage (complImage (I : Set P)) ⊆ (I : Set P)`). -/
theorem Ideal.IsStarIdeal.complImage_complImage_subset {I : Order.Ideal P}
    (hI : Ideal.IsStarIdeal I) :
    complImage (complImage (I : Set P)) ⊆ (I : Set P) := by
  rintro z ⟨y, ⟨a, haI, rfl⟩, rfl⟩
  exact hI.compl_compl_mem haI

/-- For an ideal `I` of a pseudocomplemented poset satisfying
`complImage (complImage (I : Set P)) ⊆ (I : Set P)` and
`∀ x y : P, y ∈ I → xᶜ ≤ y → yᶜ ≤ x`, the set `complPreimage (I : Set P)` is an order filter
(`Order.IsPFilter`). -/
theorem Ideal.isPFilter_complPreimage_of_complImage_complImage_subset {I : Order.Ideal P}
    (hii : complImage (complImage (I : Set P)) ⊆ (I : Set P))
    (hiii : ∀ x y : P, y ∈ I → xᶜ ≤ y → yᶜ ≤ x) :
    Order.IsPFilter (complPreimage (I : Set P)) := by
  rw [isPFilter_iff_lowerCone_and_Ici]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := I.nonempty
    refine ⟨topElem P, ?_⟩
    rw [mem_complPreimage, topElem_compl]
    exact I.lower bot_le hy₀
  · intro a ha b hb
    rw [mem_complPreimage] at ha hb
    obtain ⟨c, hcI, hac, hbc⟩ := I.directed aᶜ ha bᶜ hb
    have hca : cᶜ ≤ a := hiii a c hcI hac
    have hcb : cᶜ ≤ b := hiii b c hcI hbc
    have hccI : cᶜᶜ ∈ I := hii ⟨cᶜ, ⟨c, hcI, rfl⟩, rfl⟩
    exact ⟨cᶜ, mem_lowerCone.mpr ⟨hca, hcb⟩, hccI⟩
  · intro a ha b hab
    rw [mem_complPreimage] at ha ⊢
    exact I.lower (compl_anti hab) ha

/-- Sufficient criterion for an ideal `I` of a pseudocomplemented poset to be a `*`-ideal: if
`complImage (complImage (I : Set P)) ⊆ (I : Set P)` and
`∀ x y : P, y ∈ I → xᶜ ≤ y → yᶜ ≤ x`, then `Ideal.IsStarIdeal I`. -/
theorem Ideal.isStarIdeal_of_complImage_complImage_subset {I : Order.Ideal P}
    (hii : complImage (complImage (I : Set P)) ⊆ (I : Set P))
    (hiii : ∀ x y : P, y ∈ I → xᶜ ≤ y → yᶜ ≤ x) :
    Ideal.IsStarIdeal I := by
  let hF := Ideal.isPFilter_complPreimage_of_complImage_complImage_subset hii hiii
  refine ⟨hF.toPFilter, ?_⟩
  ext a
  have hcoe : (hF.toPFilter : Set P) = complPreimage (I : Set P) := rfl
  rw [hcoe, mem_complPreimage, mem_complPreimage]
  refine ⟨fun ha ↦ I.lower (le_compl_compl a) ha, fun ha ↦ ?_⟩
  exact hii ⟨aᶜ, ⟨a, ha, rfl⟩, rfl⟩

/-- For any filter `F` of a pseudocomplemented poset, `complPreimage (F : Set P)` is an order
ideal (`Order.IsIdeal`). -/
theorem isIdeal_complPreimage_pfilter (F : Order.PFilter P) :
    Order.IsIdeal (complPreimage (F : Set P)) := by
  rw [isIdeal_iff_upperCone_and_Iic]
  refine ⟨⟨⊥, ?_⟩, ?_, ?_⟩
  · rw [mem_complPreimage, ← topElem_def]
    exact PFilter.topElem_mem F
  · intro b hb c hc
    rw [mem_complPreimage] at hb hc
    obtain ⟨d, hdF, hdb, hdc⟩ := F.directed bᶜ hb cᶜ hc
    have hddF : dᶜᶜ ∈ F := F.mem_of_le (le_compl_compl d) hdF
    refine ⟨dᶜ, mem_upperCone.mpr ⟨le_compl_comm.mp hdb, le_compl_comm.mp hdc⟩, hddF⟩
  · intro f hf e hef
    rw [mem_complPreimage] at hf ⊢
    exact F.mem_of_le (compl_anti hef) hf

/-- The `*`-ideal $F_*$ (`Order.Ideal P`) associated with a filter `F : Order.PFilter P` of a
pseudocomplemented poset. -/
def PFilter.starIdeal (F : Order.PFilter P) : Order.Ideal P :=
  (isIdeal_complPreimage_pfilter F).toIdeal

/-- Carrier set of `PFilter.starIdeal F` as `complPreimage (F : Set P)`. -/
@[simp, grind =]
lemma PFilter.coe_starIdeal (F : Order.PFilter P) :
    (PFilter.starIdeal F : Set P) = complPreimage (F : Set P) :=
  rfl

/-- Membership in `PFilter.starIdeal F` holds if and only if `xᶜ ∈ F`. -/
@[simp, grind =]
lemma PFilter.mem_starIdeal {F : Order.PFilter P} {x : P} :
    x ∈ PFilter.starIdeal F ↔ xᶜ ∈ F :=
  Iff.rfl

/-- For every filter `F` of a pseudocomplemented poset, `PFilter.starIdeal F` is a `*`-ideal. -/
theorem PFilter.isStarIdeal_starIdeal (F : Order.PFilter P) :
    Ideal.IsStarIdeal (PFilter.starIdeal F) :=
  ⟨F, rfl⟩

/-- On a pseudocomplemented poset, the complement preimage of the principal upper ray `Set.Ici a`
is the principal lower ray `Set.Iic aᶜ` ($[a)_* = (a^*]$). -/
theorem complPreimage_Ici (a : P) : complPreimage (Set.Ici a) = Set.Iic aᶜ := by
  ext b
  simp only [mem_complPreimage, Set.mem_Ici, Set.mem_Iic]
  exact le_compl_comm

/-- The `*`-ideal associated with the principal filter `Order.PFilter.principal a` is the principal
ideal `Order.Ideal.principal aᶜ`. -/
@[simp, grind =]
theorem PFilter.starIdeal_principal (a : P) :
    PFilter.starIdeal (Order.PFilter.principal a) = Order.Ideal.principal aᶜ := by
  refine Order.Ideal.ext ?_
  ext b
  simp only [SetLike.mem_coe, PFilter.mem_starIdeal, Order.PFilter.mem_principal,
    Order.Ideal.mem_principal]
  exact le_compl_comm

/-- Every principal ideal of the form `Order.Ideal.principal aᶜ` in a pseudocomplemented poset is a
`*`-ideal. -/
theorem Ideal.isStarIdeal_principal_compl (a : P) :
    Ideal.IsStarIdeal (Order.Ideal.principal aᶜ) := by
  rw [← PFilter.starIdeal_principal]
  exact PFilter.isStarIdeal_starIdeal (Order.PFilter.principal a)

/-- No proper `*`-ideal of a pseudocomplemented poset contains a dense element:
`Disjoint (I : Set P) (denseSet P)`. -/
theorem Ideal.IsStarIdeal.disjoint_denseSet_of_isProper {I : Order.Ideal P}
    (hstar : Ideal.IsStarIdeal I) (hprop : I.IsProper) :
    Disjoint (I : Set P) (denseSet P) := by
  rw [Set.disjoint_left]
  intro a haI haDense
  obtain ⟨F, hF⟩ := hstar
  have haF : a ∈ complPreimage (F : Set P) := by
    rw [hF]
    exact haI
  rw [mem_complPreimage, mem_denseSet.mp haDense] at haF
  have hFuniv : (F : Set P) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ F.mem_of_le bot_le haF
  have hIuniv : (I : Set P) = Set.univ := by
    rw [← hF, ← PFilter.coe_eq_univ_iff_complPreimage_eq_univ]
    exact hFuniv
  exact hprop.ne_univ hIuniv

/-- Elementwise form of `Ideal.IsStarIdeal.disjoint_denseSet_of_isProper`: no element of a proper
`*`-ideal is dense. -/
theorem Ideal.IsStarIdeal.not_isDenseElem_of_mem_of_isProper {I : Order.Ideal P}
    (hstar : Ideal.IsStarIdeal I) (hprop : I.IsProper) {a : P} (ha : a ∈ I) :
    ¬ IsDenseElem a :=
  Set.disjoint_left.mp (hstar.disjoint_denseSet_of_isProper hprop) ha

/-- Three-way characterization of Boolean elements in a pseudocomplemented poset:
1. `a` is Boolean (`IsBooleanElem a`);
2. the principal ideal `Order.Ideal.principal a` is a `*`-ideal;
3. every ideal `I : Order.Ideal P` containing `a` also contains `aᶜᶜ`. -/
theorem isBooleanElem_tfae (a : P) :
    List.TFAE
      [IsBooleanElem a,
       Ideal.IsStarIdeal (Order.Ideal.principal a),
       ∀ I : Order.Ideal P, a ∈ I → aᶜᶜ ∈ I] := by
  tfae_have 1 → 2
  | h => by
    rw [isBooleanElem_iff] at h
    rw [← h]
    exact Ideal.isStarIdeal_principal_compl aᶜ
  tfae_have 2 → 3
  | h => fun I haI ↦ by
    have hacc : aᶜᶜ ∈ Order.Ideal.principal a :=
      h.compl_compl_mem Order.Ideal.mem_principal_self
    exact I.lower (Order.Ideal.mem_principal.mp hacc) haI
  tfae_have 3 → 1
  | h => by
    have hacc : aᶜᶜ ∈ Order.Ideal.principal a :=
      h (Order.Ideal.principal a) Order.Ideal.mem_principal_self
    exact isBooleanElem_iff.mpr (le_antisymm (Order.Ideal.mem_principal.mp hacc) (le_compl_compl a))
  tfae_finish

/-- The principal ideal `Order.Ideal.principal a` in a pseudocomplemented poset is a `*`-ideal if
and only if `a` is a Boolean element. -/
@[simp, grind =]
theorem Ideal.isStarIdeal_principal_iff_isBooleanElem {a : P} :
    Ideal.IsStarIdeal (Order.Ideal.principal a) ↔ IsBooleanElem a :=
  ((isBooleanElem_tfae a).out 2 1)

/-- In a pseudocomplemented poset, `topElem P` is the unique dense element
(`denseSet P = {topElem P}`) if and only if no proper ideal of `P` contains a dense element. -/
theorem denseSet_eq_singleton_topElem_iff :
    denseSet P = {topElem P} ↔
      ∀ I : Order.Ideal P, I.IsProper → Disjoint (I : Set P) (denseSet P) := by
  refine ⟨fun h I hI ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Set.disjoint_singleton_right]
    exact (Ideal.isProper_iff_topElem_notMem I).mp hI
  · refine Set.Subset.antisymm (fun a ha ↦ ?_) (Set.singleton_subset_iff.mpr isDenseElem_topElem)
    by_cases hprop : (Order.Ideal.principal a).IsProper
    · exfalso
      exact Set.disjoint_left.mp (h (Order.Ideal.principal a) hprop)
        Order.Ideal.mem_principal_self ha
    · rw [Ideal.isProper_iff_topElem_notMem, not_not, Order.Ideal.mem_principal] at hprop
      exact Set.mem_singleton_iff.mpr (le_antisymm (le_topElem a) hprop)

end StarIdealCharacterizations

/-! ### The `*`-Condition Predicate and Prime Complement Invariance -/

section StarPartition

/-- A subset `S : Set P` of a type with `Compl` satisfies the `*`-condition (`IsStarPartition`)
if for every `x : P`, exactly one of `x` and `xᶜ` belongs to `S`. -/
def IsStarPartition {P : Type*} [Compl P] (S : Set P) : Prop :=
  ∀ x : P, Xor (x ∈ S) (xᶜ ∈ S)

/-- Definitional unfolding of `IsStarPartition`. -/
lemma isStarPartition_def {P : Type*} [Compl P] (S : Set P) :
    IsStarPartition S ↔ ∀ x : P, Xor (x ∈ S) (xᶜ ∈ S) :=
  Iff.rfl

/-- Characterization of `IsStarPartition S`: for every `x : P`, `x ∈ S` holds if and only if
`xᶜ ∉ S`. -/
theorem isStarPartition_iff_mem_iff_compl_notMem {P : Type*} [Compl P] {S : Set P} :
    IsStarPartition S ↔ ∀ x : P, (x ∈ S ↔ xᶜ ∉ S) :=
  forall_congr' fun _ ↦ xor_iff_iff_not

/-- A subset `S` satisfies the `*`-condition if and only if its set complement `Sᶜ` satisfies the
`*`-condition. -/
@[simp, grind =]
theorem isStarPartition_compl_iff {P : Type*} [Compl P] {S : Set P} :
    IsStarPartition Sᶜ ↔ IsStarPartition S := by
  simp only [isStarPartition_iff_mem_iff_compl_notMem, Set.mem_compl_iff, not_not]
  exact forall_congr' fun _ ↦ not_iff_comm.trans Iff.comm

/-- A prime ideal `I` of a preorder with `Compl` satisfies the `*`-condition if and only if its
complementary prime filter `Order.Ideal.primeComplEquiv P ⟨I, hI⟩` satisfies the `*`-condition. -/
theorem Ideal.isStarPartition_compl_iff {P : Type*} [Preorder P] [Compl P]
    {I : Order.Ideal P} (hI : I.IsPrime) :
    IsStarPartition ((Order.Ideal.primeComplEquiv P ⟨I, hI⟩).1 : Set P) ↔
      IsStarPartition (I : Set P) := by
  rw [Order.Ideal.coe_primeComplEquiv_apply]
  exact Papers.arxiv_2202_03166.isStarPartition_compl_iff

/-- A prime filter `F` of a preorder with `Compl` satisfies the `*`-condition if and only if its
complementary prime ideal `(Order.Ideal.primeComplEquiv P).symm ⟨F, hF⟩` satisfies the
`*`-condition. -/
theorem PFilter.isStarPartition_compl_iff {P : Type*} [Preorder P] [Compl P]
    {F : Order.PFilter P} (hF : F.IsPrime) :
    IsStarPartition (((Order.Ideal.primeComplEquiv P).symm ⟨F, hF⟩).1 : Set P) ↔
      IsStarPartition (F : Set P) := by
  rw [Order.Ideal.coe_primeComplEquiv_symm_apply]
  exact Papers.arxiv_2202_03166.isStarPartition_compl_iff

end StarPartition

end Papers.arxiv_2202_03166

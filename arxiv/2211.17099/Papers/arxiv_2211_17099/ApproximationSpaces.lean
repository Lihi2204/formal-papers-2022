module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojun Wu, Luoshan Xu, "Representations of
   Domains via CF-approximation Spaces", arXiv:2211.17099, https://arxiv.org/abs/2211.17099,
   DOI: https://doi.org/10.46298/entics.10420. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17099.DomainPosets
public import Mathlib.Topology.AlexandrovDiscrete

/-!
# Generalized Approximation Spaces, Approximation Operators, and Induced Topologies

This module formalizes generalized approximation spaces (*GA-spaces*), lower and upper rough-set
approximation operators, `R`-open and `R`-closed subsets, topological GA-spaces, and the induced
Alexandrov topology in Section 2 (*Preliminaries*, lines 267–373) of Wu and Xu, *Representations of
Domains via CF-approximation Spaces* (`arXiv:2211.17099v2`), proved under standard Lean axioms.

## Main declarations

- `GASpace`, `relSucc`, `relPred`, `gaLowerApprox`, `gaUpperApprox`: generalized approximation
  spaces, successor/predecessor neighborhoods, and lower/upper approximation operators.
- `gaLowerApprox_compl`, `gaUpperApprox_compl`, `gaLowerApprox_iInter`, `gaUpperApprox_iUnion`,
  `reflexive_iff_subset_gaUpperApprox`, `transitive_iff_gaUpperApprox_idem_subset`: duality,
  complete intersection/union preservation, and relational characterizations of reflexivity and
  transitivity.
- `IsRelOpen`, `IsRelClosed`, `IsTopologicalGASpace`, `relTopology`,
  `alexandrovDiscrete_relTopology`: `R`-open/`R`-closed subsets, topological GA-spaces, and the
  Alexandrov topology $\tau_R$ induced by a binary relation.

## Source correspondence

Cites `Wu-Xu-repDomain-final.tex`, Section 2 (lines 267–373):

- Lines 267–274 and `\label{dn-app}` (Definition 2.7, line 276): `GASpace`, `relSucc`,
  `relSucc_def`, `mem_relSucc_iff`, `relPred`, `relPred_def`, `mem_relPred_iff`,
  `relPred_wayBelow_eq_wayBelowLower`, `gaLowerApprox`, `gaLowerApprox_def`,
  `mem_gaLowerApprox_iff`, `gaUpperApprox`, `gaUpperApprox_def`, `mem_gaUpperApprox_iff`.
- `\label{lm-ula}` (Lemma 2.8, line 292): `gaLowerApprox_compl`, `gaUpperApprox_compl`,
  `gaLowerApprox_univ`, `gaUpperApprox_empty`, `gaLowerApprox_iInter`, `gaUpperApprox_iUnion`,
  `gaLowerApprox_sInter`, `gaUpperApprox_sUnion`, `gaLowerApprox_inter`, `gaUpperApprox_union`,
  `gaLowerApprox_mono`, `gaUpperApprox_mono`, `gaUpperApprox_singleton`,
  `gaUpperApprox_eq_biUnion_relPred`.
- `\label{lm-ref}` (Lemma 2.9, line 313): `reflexive_iff_subset_gaUpperApprox`.
- `\label{lm-tra}` (Lemma 2.10, line 320): `transitive_iff_gaUpperApprox_idem_subset`.
- Lines 326–334 (Definitions 2.11–2.12): `IsRelOpen`, `isRelOpen_def`, `isRelOpen_iff`,
  `isRelOpen_iff_forall`, `IsRelClosed`, `isRelClosed_def`, `isRelClosed_iff`,
  `isRelClosed_iff_forall`, `isRelClosed_iff_isRelOpen_compl`, `IsTopologicalGASpace`,
  `isTopologicalGASpace_def`, `isTopologicalGASpace_iff`, `isTopologicalGASpace_iff_isPreorder`.
- `\label{pn-tp}` (Proposition 2.13, lines 363–373): `isRelOpen_empty`, `isRelOpen_univ`,
  `IsRelOpen.inter`, `isRelOpen_sInter`, `isRelOpen_iInter`, `isRelOpen_sUnion`,
  `isRelOpen_iUnion`, `relTopology`, `isOpen_relTopology_iff`, `alexandrovDiscrete_relTopology`,
  `isClosed_relTopology_iff_isRelClosed`.
-/

@[expose] public section

universe u

open Set

namespace Papers.arxiv_2211_17099

/-- A *generalized approximation space* (*GA-space*) on a universe `U` is a type `U` equipped with
a binary relation `rel : U → U → Prop`. -/
@[ext]
structure GASpace (U : Type u) where
  /-- The underlying binary relation $R$ on `U`. -/
  rel : U → U → Prop

/-- The *successor neighborhood* $R_s(x) = \{y \in U \mid x R y\}$ of `x : U`. -/
def relSucc {U : Type*} (R : U → U → Prop) (x : U) : Set U := {y : U | R x y}
/-- Unfolding equation for `relSucc`. -/
theorem relSucc_def {U : Type*} (R : U → U → Prop) (x : U) : relSucc R x = {y : U | R x y} := rfl
/-- Membership in `relSucc R x`. -/
@[simp, grind =] theorem mem_relSucc_iff {U : Type*} {R : U → U → Prop} {x y : U} :
    y ∈ relSucc R x ↔ R x y := Iff.rfl

/-- The *predecessor neighborhood* $R_p(x) = \{y \in U \mid y R x\}$ of `x : U`. -/
def relPred {U : Type*} (R : U → U → Prop) (x : U) : Set U := {y : U | R y x}
/-- Unfolding equation for `relPred`. -/
theorem relPred_def {U : Type*} (R : U → U → Prop) (x : U) : relPred R x = {y : U | R y x} := rfl
/-- Membership in `relPred R x`. -/
@[simp, grind =] theorem mem_relPred_iff {U : Type*} {R : U → U → Prop} {x y : U} :
    y ∈ relPred R x ↔ R y x := Iff.rfl
/-- For `Order.WayBelow`, `relPred` coincides with `wayBelowLower`. -/
@[simp] theorem relPred_wayBelow_eq_wayBelowLower {P : Type*} [Preorder P] (x : P) :
    relPred (Order.WayBelow : P → P → Prop) x = wayBelowLower x := rfl

/-- The *lower approximation operator* $\underline{R}(A) = \{x \in U \mid R_s(x) \subseteq A\}$. -/
def gaLowerApprox {U : Type*} (R : U → U → Prop) (A : Set U) : Set U := {x : U | relSucc R x ⊆ A}
/-- Unfolding equation for `gaLowerApprox`. -/
theorem gaLowerApprox_def {U : Type*} (R : U → U → Prop) (A : Set U) :
    gaLowerApprox R A = {x : U | relSucc R x ⊆ A} := rfl
/-- Membership in `gaLowerApprox R A`. -/
@[simp, grind =] theorem mem_gaLowerApprox_iff {U : Type*} {R : U → U → Prop} {A : Set U}
    {x : U} : x ∈ gaLowerApprox R A ↔ ∀ y, R x y → y ∈ A := Iff.rfl

/-- The *upper approximation operator* $\overline{R}(A) = \{x \in U \mid R_s(x) \cap A \neq
\emptyset\}$. -/
def gaUpperApprox {U : Type*} (R : U → U → Prop) (A : Set U) : Set U :=
  {x : U | (relSucc R x ∩ A).Nonempty}
/-- Unfolding equation for `gaUpperApprox`. -/
theorem gaUpperApprox_def {U : Type*} (R : U → U → Prop) (A : Set U) :
    gaUpperApprox R A = {x : U | (relSucc R x ∩ A).Nonempty} := rfl
/-- Membership in `gaUpperApprox R A`. -/
@[simp, grind =] theorem mem_gaUpperApprox_iff {U : Type*} {R : U → U → Prop} {A : Set U}
    {x : U} : x ∈ gaUpperApprox R A ↔ ∃ y ∈ A, R x y := by
  simp only [gaUpperApprox, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_relSucc_iff]
  exact ⟨fun ⟨y, hxy, hyA⟩ ↦ ⟨y, hyA, hxy⟩, fun ⟨y, hyA, hxy⟩ ↦ ⟨y, hxy, hyA⟩⟩

/-- Complement duality: $\underline{R}(A^c) = (\overline{R}(A))^c$. -/
theorem gaLowerApprox_compl {U : Type*} (R : U → U → Prop) (A : Set U) :
    gaLowerApprox R Aᶜ = (gaUpperApprox R A)ᶜ := by
  ext x
  simp only [mem_gaLowerApprox_iff, mem_compl_iff, mem_gaUpperApprox_iff, not_exists, not_and]
  exact ⟨fun h y hyA hxy ↦ h y hxy hyA, fun h y hxy hyA ↦ h y hyA hxy⟩

/-- Complement duality: $\overline{R}(A^c) = (\underline{R}(A))^c$. -/
theorem gaUpperApprox_compl {U : Type*} (R : U → U → Prop) (A : Set U) :
    gaUpperApprox R Aᶜ = (gaLowerApprox R A)ᶜ := by
  rw [← compl_compl (gaUpperApprox R Aᶜ), ← gaLowerApprox_compl, compl_compl]

/-- Normalization of `gaLowerApprox` on `Set.univ`: $\underline{R}(U) = U$. -/
@[simp] theorem gaLowerApprox_univ {U : Type*} (R : U → U → Prop) :
    gaLowerApprox R Set.univ = Set.univ := by ext; simp
/-- Normalization of `gaUpperApprox` on `∅`: $\overline{R}(\emptyset) = \emptyset$. -/
@[simp] theorem gaUpperApprox_empty {U : Type*} (R : U → U → Prop) :
    gaUpperApprox R ∅ = ∅ := by ext; simp

/-- Arbitrary indexed intersection preservation for `gaLowerApprox`. -/
theorem gaLowerApprox_iInter {U : Type*} {ι : Sort*} (R : U → U → Prop) (A : ι → Set U) :
    gaLowerApprox R (⋂ i, A i) = ⋂ i, gaLowerApprox R (A i) := by
  ext x; simp only [mem_gaLowerApprox_iff, mem_iInter]
  exact ⟨fun h i y hxy ↦ h y hxy i, fun h y hxy i ↦ h i y hxy⟩

/-- Arbitrary indexed union preservation for `gaUpperApprox`. -/
theorem gaUpperApprox_iUnion {U : Type*} {ι : Sort*} (R : U → U → Prop) (A : ι → Set U) :
    gaUpperApprox R (⋃ i, A i) = ⋃ i, gaUpperApprox R (A i) := by
  ext x; simp only [mem_gaUpperApprox_iff, mem_iUnion]
  exact ⟨fun ⟨y, ⟨i, hy⟩, hxy⟩ ↦ ⟨i, y, hy, hxy⟩, fun ⟨i, y, hy, hxy⟩ ↦ ⟨y, ⟨i, hy⟩, hxy⟩⟩

/-- Set-family intersection preservation for `gaLowerApprox`. -/
theorem gaLowerApprox_sInter {U : Type*} (R : U → U → Prop) (𝒮 : Set (Set U)) :
    gaLowerApprox R (⋂₀ 𝒮) = ⋂ A ∈ 𝒮, gaLowerApprox R A := by
  simp_rw [sInter_eq_biInter, gaLowerApprox_iInter]
/-- Set-family union preservation for `gaUpperApprox`. -/
theorem gaUpperApprox_sUnion {U : Type*} (R : U → U → Prop) (𝒮 : Set (Set U)) :
    gaUpperApprox R (⋃₀ 𝒮) = ⋃ A ∈ 𝒮, gaUpperApprox R A := by
  simp_rw [sUnion_eq_biUnion, gaUpperApprox_iUnion]

/-- Binary intersection preservation for `gaLowerApprox`. -/
theorem gaLowerApprox_inter {U : Type*} (R : U → U → Prop) (A B : Set U) :
    gaLowerApprox R (A ∩ B) = gaLowerApprox R A ∩ gaLowerApprox R B := by
  ext x; simp only [mem_gaLowerApprox_iff, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hxy ↦ (h y hxy).1, fun y hxy ↦ (h y hxy).2⟩,
    fun ⟨h₁, h₂⟩ y hxy ↦ ⟨h₁ y hxy, h₂ y hxy⟩⟩

/-- Binary union preservation for `gaUpperApprox`. -/
theorem gaUpperApprox_union {U : Type*} (R : U → U → Prop) (A B : Set U) :
    gaUpperApprox R (A ∪ B) = gaUpperApprox R A ∪ gaUpperApprox R B := by
  ext x; simp only [mem_gaUpperApprox_iff, mem_union]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, h, hxy⟩) (fun h ↦ Or.inr ⟨y, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨y, hy, hxy⟩ ↦ ⟨y, Or.inl hy, hxy⟩)
      (fun ⟨y, hy, hxy⟩ ↦ ⟨y, Or.inr hy, hxy⟩)⟩

/-- Monotonicity of `gaLowerApprox R`. -/
theorem gaLowerApprox_mono {U : Type*} (R : U → U → Prop) : Monotone (gaLowerApprox R) :=
  fun _ _ hAB _ hx _ hxy ↦ hAB (hx hxy)
/-- Monotonicity of `gaUpperApprox R`. -/
theorem gaUpperApprox_mono {U : Type*} (R : U → U → Prop) : Monotone (gaUpperApprox R) :=
  fun _ _ hAB _ hx ↦
    let ⟨y, hyA, hxy⟩ := mem_gaUpperApprox_iff.mp hx; mem_gaUpperApprox_iff.mpr ⟨y, hAB hyA, hxy⟩

/-- Upper approximation of a singleton equals its predecessor neighborhood. -/
@[simp] theorem gaUpperApprox_singleton {U : Type*} (R : U → U → Prop) (x : U) :
    gaUpperApprox R {x} = relPred R x := by ext; simp
/-- Representation of `gaUpperApprox R A` as the union of predecessor neighborhoods over `A`. -/
theorem gaUpperApprox_eq_biUnion_relPred {U : Type*} (R : U → U → Prop) (A : Set U) :
    gaUpperApprox R A = ⋃ x ∈ A, relPred R x := by ext; simp [mem_gaUpperApprox_iff]

/-- A relation `R` on `U` is reflexive if and only if `X ⊆ gaUpperApprox R X` for all `X ⊆ U`. -/
theorem reflexive_iff_subset_gaUpperApprox {U : Type*} {R : U → U → Prop} :
    Reflexive R ↔ ∀ X : Set U, X ⊆ gaUpperApprox R X := by
  refine ⟨fun href X x hx ↦ mem_gaUpperApprox_iff.mpr ⟨x, hx, href x⟩, fun h x ↦ ?_⟩
  have hx := h {x} (mem_singleton x); rwa [gaUpperApprox_singleton, mem_relPred_iff] at hx

/-- A relation `R` on `U` is transitive if and only if
`gaUpperApprox R (gaUpperApprox R X) ⊆ gaUpperApprox R X` for all `X ⊆ U`. -/
theorem transitive_iff_gaUpperApprox_idem_subset {U : Type*} {R : U → U → Prop} :
    Transitive R ↔ ∀ X : Set U, gaUpperApprox R (gaUpperApprox R X) ⊆ gaUpperApprox R X := by
  refine ⟨fun htr X x hx ↦ ?_, fun h x y z hxy hyz ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_gaUpperApprox_iff.mp hx
    obtain ⟨z, hz, hyz⟩ := mem_gaUpperApprox_iff.mp hy
    exact mem_gaUpperApprox_iff.mpr ⟨z, hz, htr hxy hyz⟩
  · have hx : x ∈ gaUpperApprox R (gaUpperApprox R {z}) :=
      mem_gaUpperApprox_iff.mpr ⟨y, by simpa using hyz, hxy⟩
    have hx' := h {z} hx; rwa [gaUpperApprox_singleton, mem_relPred_iff] at hx'

/-- A subset `A` of `U` is *`R`-open* in `(U, R)` if `A ⊆ gaLowerApprox R A`. -/
def IsRelOpen {U : Type*} (R : U → U → Prop) (A : Set U) : Prop := A ⊆ gaLowerApprox R A
/-- Unfolding equation for `IsRelOpen`. -/
theorem isRelOpen_def {U : Type*} (R : U → U → Prop) (A : Set U) :
    IsRelOpen R A = (A ⊆ gaLowerApprox R A) := rfl
/-- Characterization of `IsRelOpen`. -/
@[grind =] theorem isRelOpen_iff {U : Type*} {R : U → U → Prop} {A : Set U} :
    IsRelOpen R A ↔ A ⊆ gaLowerApprox R A := Iff.rfl
/-- Elementwise characterization of `IsRelOpen R A`: `A` is upward-closed under `R`. -/
theorem isRelOpen_iff_forall {U : Type*} {R : U → U → Prop} {A : Set U} :
    IsRelOpen R A ↔ ∀ ⦃x y : U⦄, x ∈ A → R x y → y ∈ A :=
  ⟨fun h _ _ hxA hxy ↦ h hxA hxy, fun h _ hxA _ hxy ↦ h hxA hxy⟩

/-- A subset `A` of `U` is *`R`-closed* in `(U, R)` if `gaUpperApprox R A ⊆ A`. -/
def IsRelClosed {U : Type*} (R : U → U → Prop) (A : Set U) : Prop := gaUpperApprox R A ⊆ A
/-- Unfolding equation for `IsRelClosed`. -/
theorem isRelClosed_def {U : Type*} (R : U → U → Prop) (A : Set U) :
    IsRelClosed R A = (gaUpperApprox R A ⊆ A) := rfl
/-- Characterization of `IsRelClosed`. -/
@[grind =] theorem isRelClosed_iff {U : Type*} {R : U → U → Prop} {A : Set U} :
    IsRelClosed R A ↔ gaUpperApprox R A ⊆ A := Iff.rfl
/-- Elementwise characterization of `IsRelClosed R A`: `A` is downward-closed under `R`. -/
theorem isRelClosed_iff_forall {U : Type*} {R : U → U → Prop} {A : Set U} :
    IsRelClosed R A ↔ ∀ ⦃x y : U⦄, y ∈ A → R x y → x ∈ A := by
  simp only [isRelClosed_iff, subset_def, mem_gaUpperApprox_iff]
  exact ⟨fun h x y hyA hxy ↦ h x ⟨y, hyA, hxy⟩, fun h x ⟨y, hyA, hxy⟩ ↦ h hyA hxy⟩

/-- Complement duality between `R`-closed and `R`-open sets: `IsRelClosed R A ↔ IsRelOpen R Aᶜ`. -/
theorem isRelClosed_iff_isRelOpen_compl {U : Type*} {R : U → U → Prop} {A : Set U} :
    IsRelClosed R A ↔ IsRelOpen R Aᶜ := by
  rw [isRelClosed_iff, isRelOpen_iff, gaLowerApprox_compl, compl_subset_compl]

/-- A GA-space `(U, R)` is a *topological GA-space* if `R` is a preorder (`Reflexive` and
`Transitive`). -/
def IsTopologicalGASpace {U : Type*} (R : U → U → Prop) : Prop := Reflexive R ∧ Transitive R
/-- Unfolding equation for `IsTopologicalGASpace`. -/
theorem isTopologicalGASpace_def {U : Type*} (R : U → U → Prop) :
    IsTopologicalGASpace R = (Reflexive R ∧ Transitive R) := rfl
/-- Characterization of `IsTopologicalGASpace`. -/
@[grind =] theorem isTopologicalGASpace_iff {U : Type*} {R : U → U → Prop} :
    IsTopologicalGASpace R ↔ Reflexive R ∧ Transitive R := Iff.rfl
/-- Equivalence between `IsTopologicalGASpace R` and Mathlib's `IsPreorder U R`. -/
theorem isTopologicalGASpace_iff_isPreorder {U : Type*} {R : U → U → Prop} :
    IsTopologicalGASpace R ↔ IsPreorder U R := by
  rw [isTopologicalGASpace_iff, reflexive_iff_stdRefl, transitive_iff_isTrans]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ { toRefl := h₁, toIsTrans := h₂ }, fun h ↦ ⟨h.toRefl, h.toIsTrans⟩⟩

/-- The empty set is `R`-open. -/
theorem isRelOpen_empty {U : Type*} (R : U → U → Prop) : IsRelOpen R ∅ := empty_subset _
/-- The whole universe `Set.univ` is `R`-open. -/
theorem isRelOpen_univ {U : Type*} (R : U → U → Prop) : IsRelOpen R Set.univ := by
  rw [isRelOpen_iff, gaLowerApprox_univ]
/-- Binary intersections of `R`-open sets are `R`-open. -/
theorem IsRelOpen.inter {U : Type*} {R : U → U → Prop} {A B : Set U} (hA : IsRelOpen R A)
    (hB : IsRelOpen R B) : IsRelOpen R (A ∩ B) := by
  rw [isRelOpen_iff, gaLowerApprox_inter]; exact inter_subset_inter hA hB
/-- Arbitrary set-family intersections of `R`-open sets are `R`-open. -/
theorem isRelOpen_sInter {U : Type*} (R : U → U → Prop) {𝒮 : Set (Set U)}
    (h𝒮 : ∀ A ∈ 𝒮, IsRelOpen R A) : IsRelOpen R (⋂₀ 𝒮) := by
  rw [isRelOpen_iff, gaLowerApprox_sInter]
  exact subset_iInter₂ fun A hA ↦ (sInter_subset_of_mem hA).trans (h𝒮 A hA)
/-- Arbitrary indexed intersections of `R`-open sets are `R`-open. -/
theorem isRelOpen_iInter {U : Type*} {ι : Sort*} (R : U → U → Prop) {A : ι → Set U}
    (hA : ∀ i, IsRelOpen R (A i)) : IsRelOpen R (⋂ i, A i) := by
  rw [isRelOpen_iff, gaLowerApprox_iInter]; exact iInter_mono hA
/-- Arbitrary set-family unions of `R`-open sets are `R`-open. -/
theorem isRelOpen_sUnion {U : Type*} (R : U → U → Prop) {𝒮 : Set (Set U)}
    (h𝒮 : ∀ A ∈ 𝒮, IsRelOpen R A) : IsRelOpen R (⋃₀ 𝒮) := by
  rw [isRelOpen_iff]
  exact sUnion_subset fun A hA ↦ (h𝒮 A hA).trans (gaLowerApprox_mono R (subset_sUnion_of_mem hA))
/-- Arbitrary indexed unions of `R`-open sets are `R`-open. -/
theorem isRelOpen_iUnion {U : Type*} {ι : Sort*} (R : U → U → Prop) {A : ι → Set U}
    (hA : ∀ i, IsRelOpen R (A i)) : IsRelOpen R (⋃ i, A i) :=
  sUnion_range A ▸ isRelOpen_sUnion R (forall_mem_range.mpr hA)

/-- The *topology induced by a relation* `R` on `U`, whose open sets are `{A | IsRelOpen R A}`. -/
@[instance_reducible]
def relTopology {U : Type*} (R : U → U → Prop) : TopologicalSpace U where
  IsOpen := IsRelOpen R
  isOpen_univ := by exact isRelOpen_univ R
  isOpen_inter _ _ hA hB := by exact hA.inter hB
  isOpen_sUnion _ h𝒮 := by exact isRelOpen_sUnion R h𝒮

/-- Open sets in `relTopology R` are precisely the `R`-open sets. -/
@[simp] theorem isOpen_relTopology_iff {U : Type*} {R : U → U → Prop} {A : Set U} :
    @IsOpen U (relTopology R) A ↔ IsRelOpen R A := Iff.rfl

/-- For any GA-space `(U, R)`, the induced topology `relTopology R` is Alexandrov-discrete. -/
theorem alexandrovDiscrete_relTopology {U : Type*} (R : U → U → Prop) :
    @AlexandrovDiscrete U (relTopology R) := by
  let _ : TopologicalSpace U := relTopology R
  exact ⟨fun 𝒮 h𝒮 ↦ isRelOpen_sInter R h𝒮⟩

/-- Closed sets in `relTopology R` are precisely the `R`-closed sets of `(U, R)`. -/
theorem isClosed_relTopology_iff_isRelClosed {U : Type*} {R : U → U → Prop} {A : Set U} :
    @IsClosed U (relTopology R) A ↔ IsRelClosed R A := by
  let _ : TopologicalSpace U := relTopology R
  rw [← isOpen_compl_iff, isOpen_relTopology_iff, isRelClosed_iff_isRelOpen_compl]

end Papers.arxiv_2211_17099

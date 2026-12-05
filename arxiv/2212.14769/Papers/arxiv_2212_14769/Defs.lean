module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Is\'{e}ki spaces of
   semirings", arXiv:2212.14769, https://arxiv.org/abs/2212.14769. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.ZIdeal
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Topology.Basic

/-!
# Core Definitions for Iséki Spaces of Semirings (`arXiv:2212.14769`)

This module defines the paper-specific predicates, distinguished proper ideal spectra,
`IsekiSpace` carrier with its coarse lower (ideal) topology, strong disconnectivity, and
contracting homomorphism pullback `comap` for Amartya Goswami's *Iséki spaces of semirings*
(`arXiv:2212.14769`).
-/

public section

namespace Papers.arxiv_2212_14769

section AlgebraicDefs

variable {S : Type*} [CommSemiring S]

/-- An ideal `I` of a commutative semiring `S` is *irreducible* if it is proper (`I ≠ ⊤`) and
cannot be written as the intersection of two strictly larger ideals: `A ⊓ B = I → A = I ∨ B = I`.
-/
@[expose]
def IsIrreducibleIdeal (I : Ideal S) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃A B : Ideal S⦄, A ⊓ B = I → A = I ∨ B = I

/-- Definitional unfolding of `IsIrreducibleIdeal`. -/
lemma isIrreducibleIdeal_def (I : Ideal S) :
    IsIrreducibleIdeal I ↔ I ≠ ⊤ ∧ ∀ ⦃A B : Ideal S⦄, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Membership-style characterization of `IsIrreducibleIdeal`. -/
@[simp]
theorem isIrreducibleIdeal_iff {I : Ideal S} :
    IsIrreducibleIdeal I ↔ I ≠ ⊤ ∧ ∀ ⦃A B : Ideal S⦄, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

variable (S) in
/-- The *Jacobson radical* of a commutative semiring `S`, defined as the intersection of all
maximal ideals of `S`. -/
@[expose]
def semiringJacobson : Ideal S :=
  sInf {m : Ideal S | m.IsMaximal}

variable (S) in
/-- Definitional unfolding of `semiringJacobson`. -/
lemma semiringJacobson_def :
    semiringJacobson S = sInf {m : Ideal S | m.IsMaximal} :=
  rfl

/-- An element belongs to `semiringJacobson S` if and only if it belongs to every maximal ideal of
`S`. -/
@[simp]
theorem mem_semiringJacobson_iff {x : S} :
    x ∈ semiringJacobson S ↔ ∀ ⦃m : Ideal S⦄, m.IsMaximal → x ∈ m := by
  simp only [semiringJacobson_def, Submodule.mem_sInf, Set.mem_ofPred_eq]

variable (S)

/-- The spectrum of all proper ideals of `S`. -/
@[expose]
def properSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I ≠ ⊤}

/-- The spectrum of all prime ideals of `S`. -/
@[expose]
def primeSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I.IsPrime}

/-- The spectrum of all maximal ideals of `S`. -/
@[expose]
def maximalSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I.IsMaximal}

/-- The spectrum of all primary ideals of `S`. -/
@[expose]
def primarySpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I.IsPrimary}

/-- The spectrum of all strongly irreducible ideals of `S`. -/
@[expose]
def stronglyIrreducibleSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I.IsStronglyIrreducible}

/-- The spectrum of all irreducible ideals of `S`. -/
@[expose]
def irreducibleSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | IsIrreducibleIdeal I}

/-- The spectrum of all proper radical ideals of `S`. -/
@[expose]
def radicalSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I.IsRadical ∧ I ≠ ⊤}

/-- The spectrum of all finitely generated proper ideals of `S`. -/
@[expose]
def fgProperSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I.FG ∧ I ≠ ⊤}

/-- The spectrum of all principal proper ideals of `S`. -/
@[expose]
def principalProperSpectrumSet : Set (Ideal S) :=
  {I : Ideal S | I.IsPrincipal ∧ I ≠ ⊤}

/-- Definitional unfolding of `properSpectrumSet`. -/
lemma properSpectrumSet_def : properSpectrumSet S = {I : Ideal S | I ≠ ⊤} := rfl

/-- Definitional unfolding of `primeSpectrumSet`. -/
lemma primeSpectrumSet_def : primeSpectrumSet S = {I : Ideal S | I.IsPrime} := rfl

/-- Definitional unfolding of `maximalSpectrumSet`. -/
lemma maximalSpectrumSet_def : maximalSpectrumSet S = {I : Ideal S | I.IsMaximal} := rfl

/-- Definitional unfolding of `primarySpectrumSet`. -/
lemma primarySpectrumSet_def : primarySpectrumSet S = {I : Ideal S | I.IsPrimary} := rfl

/-- Definitional unfolding of `stronglyIrreducibleSpectrumSet`. -/
lemma stronglyIrreducibleSpectrumSet_def :
    stronglyIrreducibleSpectrumSet S = {I : Ideal S | I.IsStronglyIrreducible} := rfl

/-- Definitional unfolding of `irreducibleSpectrumSet`. -/
lemma irreducibleSpectrumSet_def :
    irreducibleSpectrumSet S = {I : Ideal S | IsIrreducibleIdeal I} := rfl

/-- Definitional unfolding of `radicalSpectrumSet`. -/
lemma radicalSpectrumSet_def :
    radicalSpectrumSet S = {I : Ideal S | I.IsRadical ∧ I ≠ ⊤} := rfl

/-- Definitional unfolding of `fgProperSpectrumSet`. -/
lemma fgProperSpectrumSet_def :
    fgProperSpectrumSet S = {I : Ideal S | I.FG ∧ I ≠ ⊤} := rfl

/-- Definitional unfolding of `principalProperSpectrumSet`. -/
lemma principalProperSpectrumSet_def :
    principalProperSpectrumSet S = {I : Ideal S | I.IsPrincipal ∧ I ≠ ⊤} := rfl

variable {S}

/-- Membership characterization for `properSpectrumSet`. -/
@[simp]
theorem mem_properSpectrumSet_iff {I : Ideal S} :
    I ∈ properSpectrumSet S ↔ I ≠ ⊤ := Iff.rfl

/-- Membership characterization for `primeSpectrumSet`. -/
@[simp]
theorem mem_primeSpectrumSet_iff {I : Ideal S} :
    I ∈ primeSpectrumSet S ↔ I.IsPrime := Iff.rfl

/-- Membership characterization for `maximalSpectrumSet`. -/
@[simp]
theorem mem_maximalSpectrumSet_iff {I : Ideal S} :
    I ∈ maximalSpectrumSet S ↔ I.IsMaximal := Iff.rfl

/-- Membership characterization for `primarySpectrumSet`. -/
@[simp]
theorem mem_primarySpectrumSet_iff {I : Ideal S} :
    I ∈ primarySpectrumSet S ↔ I.IsPrimary := Iff.rfl

/-- Membership characterization for `stronglyIrreducibleSpectrumSet`. -/
@[simp]
theorem mem_stronglyIrreducibleSpectrumSet_iff {I : Ideal S} :
    I ∈ stronglyIrreducibleSpectrumSet S ↔ I.IsStronglyIrreducible := Iff.rfl

/-- Membership characterization for `irreducibleSpectrumSet`. -/
@[simp]
theorem mem_irreducibleSpectrumSet_iff {I : Ideal S} :
    I ∈ irreducibleSpectrumSet S ↔ IsIrreducibleIdeal I := Iff.rfl

/-- Membership characterization for `radicalSpectrumSet`. -/
@[simp]
theorem mem_radicalSpectrumSet_iff {I : Ideal S} :
    I ∈ radicalSpectrumSet S ↔ I.IsRadical ∧ I ≠ ⊤ := Iff.rfl

/-- Membership characterization for `fgProperSpectrumSet`. -/
@[simp]
theorem mem_fgProperSpectrumSet_iff {I : Ideal S} :
    I ∈ fgProperSpectrumSet S ↔ I.FG ∧ I ≠ ⊤ := Iff.rfl

/-- Membership characterization for `principalProperSpectrumSet`. -/
@[simp]
theorem mem_principalProperSpectrumSet_iff {I : Ideal S} :
    I ∈ principalProperSpectrumSet S ↔ I.IsPrincipal ∧ I ≠ ⊤ := Iff.rfl

end AlgebraicDefs

section TopologicalAndMapDefs

/-- An *Iséki space* `IsekiSpace S σ` associated to a spectrum `σ : Set (Ideal S)` of ideals of a
commutative semiring `S` is the type of ideals belonging to `σ`, endowed with the coarse lower
(ideal) topology generated by complements of principal upper cones `upCone σ a`. -/
@[ext]
structure IsekiSpace (S : Type*) [CommSemiring S] (σ : Set (Ideal S)) where
  /-- The underlying ideal of a point in `IsekiSpace S σ`. -/
  asIdeal : Ideal S
  /-- Proof that `asIdeal` belongs to the spectrum `σ`. -/
  mem_spectrum : asIdeal ∈ σ

variable {S S' : Type*} [CommSemiring S] [CommSemiring S']

/-- The subbasic closed *upper cone* $\mathfrak{a}^{\uparrow} = \{x \in \sigma \mid \mathfrak{a}
\subseteq x\}$ in `IsekiSpace S σ` determined by an ideal `a : Ideal S`. -/
@[expose]
def upCone (σ : Set (Ideal S)) (a : Ideal S) : Set (IsekiSpace S σ) :=
  {x | a ≤ x.asIdeal}

/-- Definitional unfolding of `upCone`. -/
lemma upCone_def (σ : Set (Ideal S)) (a : Ideal S) :
    upCone σ a = {x | a ≤ x.asIdeal} :=
  rfl

/-- Membership characterization for `upCone`. -/
@[simp]
theorem mem_upCone_iff {σ : Set (Ideal S)} {a : Ideal S} {x : IsekiSpace S σ} :
    x ∈ upCone σ a ↔ a ≤ x.asIdeal :=
  Iff.rfl

/-- The canonical closed subbasis `{upCone σ a | a : Ideal S}` of `IsekiSpace S σ`. -/
@[expose]
def closedSubbasis (σ : Set (Ideal S)) : Set (Set (IsekiSpace S σ)) :=
  Set.range (upCone σ)

/-- Definitional unfolding of `closedSubbasis`. -/
lemma closedSubbasis_def (σ : Set (Ideal S)) :
    closedSubbasis σ = Set.range (upCone σ) :=
  rfl

/-- Membership characterization for `closedSubbasis`. -/
@[simp]
theorem mem_closedSubbasis_iff {σ : Set (Ideal S)} {B : Set (IsekiSpace S σ)} :
    B ∈ closedSubbasis σ ↔ ∃ a : Ideal S, upCone σ a = B :=
  Iff.rfl

/-- The *ideal topology* (coarse lower topology) on `IsekiSpace S σ`, generated by the open
complements `(upCone σ a)ᶜ` of all subbasic upper cones. -/
instance instTopologicalSpaceIsekiSpace (σ : Set (Ideal S)) :
    TopologicalSpace (IsekiSpace S σ) :=
  TopologicalSpace.generateFrom {U : Set (IsekiSpace S σ) | ∃ a : Ideal S, (upCone σ a)ᶜ = U}

/-- A collection `𝒮 : Set (Set X)` *strongly disconnects* `X` if there exist two nonempty members
`A, B ∈ 𝒮` that cover `X` and are disjoint. -/
@[expose]
def StronglyDisconnects {X : Type*} (𝒮 : Set (Set X)) : Prop :=
  ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅

/-- Definitional unfolding of `StronglyDisconnects`. -/
lemma stronglyDisconnects_def {X : Type*} (𝒮 : Set (Set X)) :
    StronglyDisconnects 𝒮 ↔
      ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅ :=
  Iff.rfl

/-- Equivalence characterization of `StronglyDisconnects`. -/
@[simp]
theorem stronglyDisconnects_iff {X : Type*} {𝒮 : Set (Set X)} :
    StronglyDisconnects 𝒮 ↔
      ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅ :=
  Iff.rfl

/-- A semiring homomorphism `φ : S →+* S'` satisfies the *contraction property* with respect to
spectra `σ` of `S` and `σ'` of `S'` if `I'.comap φ ∈ σ` for every `I' ∈ σ'`. -/
@[expose]
def IsContractingHom (σ : Set (Ideal S)) (σ' : Set (Ideal S')) (φ : S →+* S') : Prop :=
  ∀ ⦃I' : Ideal S'⦄, I' ∈ σ' → I'.comap φ ∈ σ

/-- Definitional unfolding of `IsContractingHom`. -/
lemma isContractingHom_def (σ : Set (Ideal S)) (σ' : Set (Ideal S')) (φ : S →+* S') :
    IsContractingHom σ σ' φ ↔ ∀ ⦃I' : Ideal S'⦄, I' ∈ σ' → I'.comap φ ∈ σ :=
  Iff.rfl

/-- Equivalence characterization of `IsContractingHom`. -/
@[simp]
theorem isContractingHom_iff {σ : Set (Ideal S)} {σ' : Set (Ideal S')} {φ : S →+* S'} :
    IsContractingHom σ σ' φ ↔ ∀ ⦃I' : Ideal S'⦄, I' ∈ σ' → I'.comap φ ∈ σ :=
  Iff.rfl

/-- The contravariant pullback map `IsekiSpace S' σ' → IsekiSpace S σ` induced by a contracting
semiring homomorphism `φ : S →+* S'`. -/
@[expose]
def comap {σ : Set (Ideal S)} {σ' : Set (Ideal S')} (φ : S →+* S')
    (hφ : IsContractingHom σ σ' φ) : IsekiSpace S' σ' → IsekiSpace S σ :=
  fun x' ↦ ⟨x'.asIdeal.comap φ, hφ x'.mem_spectrum⟩

/-- Definitional unfolding of `comap`. -/
lemma comap_def {σ : Set (Ideal S)} {σ' : Set (Ideal S')} (φ : S →+* S')
    (hφ : IsContractingHom σ σ' φ) (x' : IsekiSpace S' σ') :
    comap φ hφ x' = ⟨x'.asIdeal.comap φ, hφ x'.mem_spectrum⟩ :=
  rfl

/-- The underlying ideal of `comap φ hφ x'` is `x'.asIdeal.comap φ`. -/
@[simp]
theorem comap_asIdeal {σ : Set (Ideal S)} {σ' : Set (Ideal S')} (φ : S →+* S')
    (hφ : IsContractingHom σ σ' φ) (x' : IsekiSpace S' σ') :
    (comap φ hφ x').asIdeal = x'.asIdeal.comap φ :=
  rfl

end TopologicalAndMapDefs

end Papers.arxiv_2212_14769

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.ComplementedSubset

/-!
# Families of Subsets

This module formalizes Section 4 of Petrakis and Zeuner, *Pre-measure spaces and
pre-integration spaces in predicative Bishop-Cheng measure theory*: set-indexed families and
sets of subsets, together with their interior unions and intersections.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.DepOpEquiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.depOpSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.subsetEmbedding_unique`
- `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.Hom`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.Equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.constFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.pairFamily`
- `Papers.arxiv_2207_08684.BishopMeasure.detachablePosFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.detachableNegFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.IsSubsetSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.subsetIndexSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.reindexedSet`
- `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.interiorUnion`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.sigmaSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.sigmaSubset`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.PairwiseDisjoint`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.IsCovering`
- `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.interiorInter`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetFamily.IsPiSection`

## Source correspondence

`PetrakisZeuner.tex` (Section 4, lines 1337–1679):
- Definition 4.1 (lines 1359–1369): `DepOpEquiv`, `depOpSetoid`.
- Definition 4.2 (lines 1371–1421): `SubsetFamily`, `SubsetFamily.elem_equiv_of_equiv`,
  `SubsetFamily.trans_trans`, `SubsetFamily.Hom`, `SubsetFamily.Equiv`,
  `SubsetFamily.constFamily`, `SubsetFamily.pairFamily`.
- Example 4.3 (lines 1427–1442): `detachablePosFamily`, `detachableNegFamily`,
  `detachablePosFamily_isSubsetSet`, `detachableNegFamily_isSubsetSet`.
- Definition 4.4 (lines 1444–1479): `SubsetFamily.IsSubsetSet`, `subsetIndexSetoid`,
  `SubsetFamily.reindexedSet`, `SubsetFamily.reindexedSet_isSubsetSet`.
- Definition 4.5 (lines 1509–1532): `SubsetFamily.interiorUnion`,
  `SubsetFamily.interiorUnion_isDiscrete`, `SubsetFamily.interiorUnion_isTight`,
  `SubsetFamily.PairwiseDisjoint`, `SubsetFamily.IsCovering`,
  `SubsetFamily.isCovering_iff_univ_le`.
- Remark 4.6 (lines 1597–1607): `SubsetFamily.sigmaSetoid`,
  `SubsetFamily.sigma_eq_of_equiv_sigma`, `SubsetFamily.sigmaSubset`,
  `SubsetFamily.sigmaSubset_equiv_interiorUnion`,
  `SubsetFamily.interiorUnion_embedding_of_pairwiseDisjoint`.
- Remark 4.7 (lines 1610–1615): `SubsetFamily.interiorUnion_constFamily`.
- Remark 4.8 (lines 1620–1623): `SubsetFamily.interiorUnion_pairFamily`.
- Definition 4.9 (lines 1627–1644): `SubsetFamily.interiorInter`.
- Remark 4.10 (lines 1650–1658): `SubsetFamily.IsPiSection`,
  `SubsetFamily.interiorInter_equiv_iff_depOpEquiv`,
  `SubsetFamily.interiorInter_isPiSection`, `SubsetFamily.interiorInter_isDiscrete`,
  `SubsetFamily.interiorInter_isTight`.
- Remark 4.11 (lines 1663–1668): `SubsetFamily.interiorInter_constFamily`.
- Remark 4.12 (lines 1676–1679): `SubsetFamily.interiorInter_pairFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v v₁ v₂ v₃ w

/-! ### 1. Dependent Operations and Subset Embedding Uniqueness -/

/-- Pointwise equivalence of two dependent operations `Φ Ψ : ∀ i, C i`. -/
@[expose] def DepOpEquiv {I : Type uᵢ} {C : I → Type v} [∀ i, Setoid (C i)]
    (Φ Ψ : ∀ i, C i) : Prop :=
  ∀ i, Φ i ≈ Ψ i

section DepOpLemmas
variable {I : Type uᵢ} {C : I → Type v} [∀ i, Setoid (C i)]

/-- Definitional unfolding of `DepOpEquiv`. -/
@[grind =] lemma depOpEquiv_def (Φ Ψ : ∀ i, C i) :
    DepOpEquiv Φ Ψ ↔ ∀ i, Φ i ≈ Ψ i := Iff.rfl

/-- Reflexivity of `DepOpEquiv`. -/
lemma depOpEquiv_refl (Φ : ∀ i, C i) : DepOpEquiv Φ Φ := fun i ↦ Setoid.refl (Φ i)

/-- Symmetry of `DepOpEquiv`. -/
lemma depOpEquiv_symm {Φ Ψ : ∀ i, C i} (h : DepOpEquiv Φ Ψ) : DepOpEquiv Ψ Φ :=
  fun i ↦ Setoid.symm (h i)

/-- Transitivity of `DepOpEquiv`. -/
lemma depOpEquiv_trans {Φ Ψ Θ : ∀ i, C i} (h₁ : DepOpEquiv Φ Ψ) (h₂ : DepOpEquiv Ψ Θ) :
    DepOpEquiv Φ Θ := fun i ↦ Setoid.trans (h₁ i) (h₂ i)

/-- Setoid structure on dependent operations `∀ i, C i` given by pointwise equivalence. -/
@[expose, instance_reducible]
def depOpSetoid {I : Type uᵢ} (C : I → Type v) [∀ i, Setoid (C i)] : Setoid (∀ i, C i) where
  r := DepOpEquiv
  iseqv := ⟨depOpEquiv_refl, depOpEquiv_symm, depOpEquiv_trans⟩

/-- Characterization of equivalence in `depOpSetoid C`. -/
lemma depOpSetoid_r (C : I → Type v) [∀ i, Setoid (C i)] (Φ Ψ : ∀ i, C i) :
    (depOpSetoid C).r Φ Ψ ↔ DepOpEquiv Φ Ψ := Iff.rfl

end DepOpLemmas

/-- Any two subset embeddings `A ⊆ B` agree pointwise up to equivalence on `B.Carrier`. -/
lemma subsetEmbedding_unique {X : Type u} [Setoid X]
    {A : BishopSubset.{u, v₁} X} {B : BishopSubset.{u, v₂} X}
    (e₁ e₂ : SubsetEmbedding A B) (a : A.Carrier) : e₁ a ≈ e₂ a :=
  B.inj_of_equiv (Setoid.trans (e₁.comm a) (Setoid.symm (e₂.comm a)))

/-! ### 2. Set-Indexed Families of Subsets -/

/-- An `I`-indexed family of Bishop subsets of `X`, consisting of `i ↦ subset i` together with
coherent transport embeddings along index equivalence `i ≈ j`. -/
structure SubsetFamily.{uᵢ₀, u₀, v₀} (I : Type uᵢ₀) (X : Type u₀) [Setoid I] [Setoid X] where
  /-- The subset associated to each index `i : I`. -/
  subset : I → BishopSubset.{u₀, v₀} X
  /-- Transport embedding `λ_{ij} : subset i ⊆ subset j` whenever `i ≈ j`. -/
  trans : ∀ {i j : I}, i ≈ j → SubsetEmbedding (subset i) (subset j)
  /-- Identity transport law: `λ_{ii}` agrees pointwise with the identity up to equivalence. -/
  trans_refl : ∀ (i : I) (a : (subset i).Carrier), trans (Setoid.refl i) a ≈ a

namespace SubsetFamily

private lemma fin2_false {n : Nat} (h : n + 2 < 2) : False :=
  Nat.not_lt.mpr (Nat.le_add_left 2 n) h

section Basic
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]

/-- Equivalent indices yield equivalent subsets in a `SubsetFamily`. -/
lemma elem_equiv_of_equiv (Λ : SubsetFamily.{uᵢ, u, v} I X) {i j : I} (h : i ≈ j) :
    SubsetEquiv (Λ.subset i) (Λ.subset j) :=
  ⟨⟨Λ.trans h⟩, ⟨Λ.trans (Setoid.symm h)⟩⟩

/-- Transport along any self-equivalence `h : i ≈ i` agrees with the identity. -/
lemma trans_self (Λ : SubsetFamily.{uᵢ, u, v} I X) {i : I} (h : i ≈ i)
    (a : (Λ.subset i).Carrier) : Λ.trans h a ≈ a :=
  subsetEmbedding_unique (Λ.trans h) (SubsetEmbedding.id (Λ.subset i)) a

/-- Composition of transport embeddings agrees with transport along the composite equivalence. -/
lemma trans_trans (Λ : SubsetFamily.{uᵢ, u, v} I X) {i j k : I} (hij : i ≈ j) (hjk : j ≈ k)
    (a : (Λ.subset i).Carrier) :
    Λ.trans hjk (Λ.trans hij a) ≈ Λ.trans (Setoid.trans hij hjk) a :=
  subsetEmbedding_unique ((Λ.trans hjk).comp (Λ.trans hij))
    (Λ.trans (Setoid.trans hij hjk)) a

/-- Transport embeddings are independent of the chosen equivalence proof `i ≈ j`. -/
lemma trans_congr (Λ : SubsetFamily.{uᵢ, u, v} I X) {i j : I} (h₁ h₂ : i ≈ j)
    (a : (Λ.subset i).Carrier) : Λ.trans h₁ a ≈ Λ.trans h₂ a :=
  subsetEmbedding_unique (Λ.trans h₁) (Λ.trans h₂) a

/-- Transport along `i ≈ j` followed by transport along `j ≈ i` returns an equivalent element. -/
lemma trans_symm (Λ : SubsetFamily.{uᵢ, u, v} I X) {i j : I} (hij : i ≈ j) (hji : j ≈ i)
    (a : (Λ.subset i).Carrier) : Λ.trans hji (Λ.trans hij a) ≈ a :=
  Setoid.trans (Λ.trans_trans hij hji a) (Λ.trans_self (Setoid.trans hij hji) a)

end Basic

/-- A morphism `Λ ⟹ M` between `I`-families of subsets of `X` is a dependent assignment of
subset embeddings `Λ.subset i ⊆ M.subset i`. -/
@[ext]
structure Hom {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v₁} I X) (M : SubsetFamily.{uᵢ, u, v₂} I X) where
  /-- Componentwise subset embedding `Λ.subset i ⊆ M.subset i` for each `i : I`. -/
  app : ∀ i : I, SubsetEmbedding (Λ.subset i) (M.subset i)

namespace Hom
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
  {Λ : SubsetFamily.{uᵢ, u, v₁} I X} {M : SubsetFamily.{uᵢ, u, v₂} I X}
  {N : SubsetFamily.{uᵢ, u, v₃} I X}

/-- Identity morphism on a `SubsetFamily`. -/
@[expose] protected def id (Λ : SubsetFamily.{uᵢ, u, v} I X) : Λ.Hom Λ :=
  ⟨fun i ↦ SubsetEmbedding.id (Λ.subset i)⟩

/-- Componentwise evaluation of `SubsetFamily.Hom.id`. -/
@[simp, grind =] lemma id_app (Λ : SubsetFamily.{uᵢ, u, v} I X) (i : I) :
    (Hom.id Λ).app i = SubsetEmbedding.id (Λ.subset i) := rfl

/-- Composition of morphisms of subset families. -/
@[expose] protected def comp (Ξ : M.Hom N) (Ψ : Λ.Hom M) : Λ.Hom N :=
  ⟨fun i ↦ (Ξ.app i).comp (Ψ.app i)⟩

/-- Componentwise evaluation of `SubsetFamily.Hom.comp`. -/
@[simp, grind =] lemma comp_app (Ξ : M.Hom N) (Ψ : Λ.Hom M) (i : I) :
    (Ξ.comp Ψ).app i = (Ξ.app i).comp (Ψ.app i) := rfl

/-- Pointwise equivalence of two morphisms of subset families. -/
@[expose] protected def Equiv (Ψ Φ : Λ.Hom M) : Prop :=
  ∀ (i : I) (a : (Λ.subset i).Carrier), Ψ.app i a ≈ Φ.app i a

/-- Unfolding lemma for `SubsetFamily.Hom.Equiv`. -/
lemma equiv_def (Ψ Φ : Λ.Hom M) :
    Hom.Equiv Ψ Φ ↔ ∀ (i : I) (a : (Λ.subset i).Carrier), Ψ.app i a ≈ Φ.app i a := Iff.rfl

/-- Reflexivity of `SubsetFamily.Hom.Equiv`. -/
lemma equiv_refl (Ψ : Λ.Hom M) : Hom.Equiv Ψ Ψ := fun _ a ↦ Setoid.refl (Ψ.app _ a)

/-- Symmetry of `SubsetFamily.Hom.Equiv`. -/
lemma equiv_symm {Ψ Φ : Λ.Hom M} (h : Hom.Equiv Ψ Φ) : Hom.Equiv Φ Ψ :=
  fun i a ↦ Setoid.symm (h i a)

/-- Transitivity of `SubsetFamily.Hom.Equiv`. -/
lemma equiv_trans {Ψ Φ Θ : Λ.Hom M} (h₁ : Hom.Equiv Ψ Φ) (h₂ : Hom.Equiv Φ Θ) :
    Hom.Equiv Ψ Θ := fun i a ↦ Setoid.trans (h₁ i a) (h₂ i a)

/-- Setoid structure on `Λ.Hom M` given by pointwise equivalence. -/
instance instSetoidHom : Setoid (Λ.Hom M) where
  r := Hom.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Equivalence on `SubsetFamily.Hom` coincides with `Hom.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (Ψ Φ : Λ.Hom M) : (Ψ ≈ Φ) ↔ Hom.Equiv Ψ Φ := Iff.rfl

/-- Any morphism of subset families automatically commutes with transport embeddings. -/
lemma natural (Ψ : Λ.Hom M) {i j : I} (h : i ≈ j) (a : (Λ.subset i).Carrier) :
    Ψ.app j (Λ.trans h a) ≈ M.trans h (Ψ.app i a) :=
  subsetEmbedding_unique ((Ψ.app j).comp (Λ.trans h)) ((M.trans h).comp (Ψ.app i)) a

/-- Any two morphisms `Λ.Hom M` between subset families are pointwise equivalent. -/
lemma equiv_all (Ψ Φ : Λ.Hom M) : Hom.Equiv Ψ Φ :=
  fun i a ↦ subsetEmbedding_unique (Ψ.app i) (Φ.app i) a

end Hom

section FamilyEquiv
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
  {Λ : SubsetFamily.{uᵢ, u, v₁} I X} {M : SubsetFamily.{uᵢ, u, v₂} I X}
  {N : SubsetFamily.{uᵢ, u, v₃} I X}

/-- Equivalence `Λ =_{Fam(I, X)} M` of `I`-families of subsets of `X` via mutually inverse
morphisms. -/
@[expose] protected def Equiv (Λ : SubsetFamily.{uᵢ, u, v₁} I X)
    (M : SubsetFamily.{uᵢ, u, v₂} I X) : Prop :=
  ∃ (Ψ : Λ.Hom M) (Ξ : M.Hom Λ),
    Hom.Equiv (Ψ.comp Ξ) (Hom.id M) ∧ Hom.Equiv (Ξ.comp Ψ) (Hom.id Λ)

/-- Unfolding lemma for `SubsetFamily.Equiv`. -/
lemma equiv_def :
    SubsetFamily.Equiv Λ M ↔
      ∃ (Ψ : Λ.Hom M) (Ξ : M.Hom Λ),
        Hom.Equiv (Ψ.comp Ξ) (Hom.id M) ∧ Hom.Equiv (Ξ.comp Ψ) (Hom.id Λ) := Iff.rfl

/-- Two subset families are equivalent iff their components are equivalent at every index. -/
lemma equiv_iff_forall_subsetEquiv :
    SubsetFamily.Equiv Λ M ↔ ∀ i : I, SubsetEquiv (Λ.subset i) (M.subset i) := by
  constructor
  · rintro ⟨Ψ, Ξ, _⟩ i; exact ⟨⟨Ψ.app i⟩, ⟨Ξ.app i⟩⟩
  · intro h; classical
    refine ⟨⟨fun i ↦ Classical.choice (h i).1⟩, ⟨fun i ↦ Classical.choice (h i).2⟩, ?_, ?_⟩
    · exact Hom.equiv_all _ _
    · exact Hom.equiv_all _ _

/-- Reflexivity of `SubsetFamily.Equiv`. -/
lemma equiv_refl (Λ : SubsetFamily.{uᵢ, u, v₁} I X) : SubsetFamily.Equiv Λ Λ :=
  ⟨Hom.id Λ, Hom.id Λ, fun _ a ↦ Setoid.refl a, fun _ a ↦ Setoid.refl a⟩

/-- Symmetry of `SubsetFamily.Equiv`. -/
lemma equiv_symm (h : SubsetFamily.Equiv Λ M) : SubsetFamily.Equiv M Λ :=
  let ⟨Ψ, Ξ, h₁, h₂⟩ := h; ⟨Ξ, Ψ, h₂, h₁⟩

/-- Transitivity of `SubsetFamily.Equiv`. -/
lemma equiv_trans (h₁ : SubsetFamily.Equiv Λ M) (h₂ : SubsetFamily.Equiv M N) :
    SubsetFamily.Equiv Λ N :=
  equiv_iff_forall_subsetEquiv.mpr fun i ↦
    subsetEquiv_trans (equiv_iff_forall_subsetEquiv.mp h₁ i)
      (equiv_iff_forall_subsetEquiv.mp h₂ i)

/-- Setoid instance on `SubsetFamily.{uᵢ, u, v} I X`. -/
instance instSetoidSubsetFamily : Setoid (SubsetFamily.{uᵢ, u, v} I X) where
  r := SubsetFamily.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Equivalence on `SubsetFamily` coincides with `SubsetFamily.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (Λ₁ Λ₂ : SubsetFamily.{uᵢ, u, v} I X) :
    (Λ₁ ≈ Λ₂) ↔ SubsetFamily.Equiv Λ₁ Λ₂ := Iff.rfl

end FamilyEquiv

section StandardFamilies

/-- The constant `I`-indexed family of subsets with constant value `A`. -/
@[expose] def constFamily (I : Type uᵢ) (X : Type u) [Setoid I] [Setoid X]
    (A : BishopSubset.{u, v} X) : SubsetFamily.{uᵢ, u, v} I X where
  subset _ := A
  trans _ := SubsetEmbedding.id A
  trans_refl _ a := Setoid.refl a

/-- Every component of `constFamily I X A` is `A`. -/
@[simp, grind =] lemma constFamily_subset (I : Type uᵢ) (X : Type u) [Setoid I] [Setoid X]
    (A : BishopSubset.{u, v} X) (i : I) : (constFamily I X A).subset i = A := rfl

/-- Transport in `constFamily I X A` is the identity embedding on `A`. -/
lemma constFamily_trans (I : Type uᵢ) (X : Type u) [Setoid I] [Setoid X]
    (A : BishopSubset.{u, v} X) {i j : I} (h : i ≈ j) :
    (constFamily I X A).trans h = SubsetEmbedding.id A := rfl

/-- The `Fin 2`-indexed family picking `A` at `0` and `B` at `1`. -/
@[expose] def pairFamily (X : Type u) [Setoid X] (A B : BishopSubset.{u, v} X) :
    @SubsetFamily (Fin 2) X (eqSetoid (Fin 2)) _ :=
  @SubsetFamily.mk (Fin 2) X (eqSetoid (Fin 2)) _
    (fun i ↦ if i = 0 then A else B)
    (fun h ↦ h ▸ SubsetEmbedding.id _)
    (fun _ a ↦ Setoid.refl a)

/-- The `0`-component of `pairFamily X A B` is `A`. -/
@[simp] lemma pairFamily_subset_zero (X : Type u) [Setoid X]
    (A B : BishopSubset.{u, v} X) :
    (@SubsetFamily.subset (Fin 2) X (eqSetoid (Fin 2)) _ (pairFamily X A B) 0) = A := rfl

/-- The `1`-component of `pairFamily X A B` is `B`. -/
@[simp] lemma pairFamily_subset_one (X : Type u) [Setoid X]
    (A B : BishopSubset.{u, v} X) :
    (@SubsetFamily.subset (Fin 2) X (eqSetoid (Fin 2)) _ (pairFamily X A B) 1) = B := rfl

/-- Characterization of `(pairFamily X A B).subset i` via `if i = 0 then A else B`. -/
lemma pairFamily_subset_eq_ite (X : Type u) [Setoid X]
    (A B : BishopSubset.{u, v} X) (i : Fin 2) :
    (@SubsetFamily.subset (Fin 2) X (eqSetoid (Fin 2)) _ (pairFamily X A B) i) =
      if i = 0 then A else B := rfl

/-- Pointwise intersection of two `I`-families of subsets of `X`. -/
@[expose] def inter {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v₁} I X) (M : SubsetFamily.{uᵢ, u, v₂} I X) :
    SubsetFamily.{uᵢ, u, max v₁ v₂} I X where
  subset i := (Λ.subset i).inter (M.subset i)
  trans {i j} h :=
    ⟨fun p ↦ ⟨(Λ.trans h p.1.1, M.trans h p.1.2),
      Setoid.trans ((Λ.trans h).comm p.1.1)
        (Setoid.trans p.2 (Setoid.symm ((M.trans h).comm p.1.2)))⟩,
     fun p ↦ by simp only [BishopSubset.inter_toFun]; exact (Λ.trans h).comm p.1.1⟩
  trans_refl i p := by
    rw [BishopSubset.equiv_iff, BishopSubset.inter_toFun, BishopSubset.inter_toFun]
    exact (Λ.subset i).map_equiv (Λ.trans_refl i p.1.1)

/-- Component evaluation of `SubsetFamily.inter`. -/
@[simp, grind =] lemma inter_subset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v₁} I X) (M : SubsetFamily.{uᵢ, u, v₂} I X) (i : I) :
    (Λ.inter M).subset i = (Λ.subset i).inter (M.subset i) := rfl

/-- Pointwise union of two `I`-families of subsets of `X`. -/
@[expose] def union {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v₁} I X) (M : SubsetFamily.{uᵢ, u, v₂} I X) :
    SubsetFamily.{uᵢ, u, max v₁ v₂} I X where
  subset i := (Λ.subset i).union (M.subset i)
  trans {i j} h :=
    ⟨fun z ↦ match z with
      | Sum.inl a => Sum.inl (Λ.trans h a)
      | Sum.inr b => Sum.inr (M.trans h b),
     fun z ↦ by
      cases z with
      | inl a =>
        simp only [BishopSubset.union_toFun_inl]
        exact (Λ.trans h).comm a
      | inr b =>
        simp only [BishopSubset.union_toFun_inr]
        exact (M.trans h).comm b⟩
  trans_refl i z := by
    rw [BishopSubset.equiv_iff]
    cases z with
    | inl a =>
      simp only [BishopSubset.union_toFun_inl]
      exact (Λ.subset i).map_equiv (Λ.trans_refl i a)
    | inr b =>
      simp only [BishopSubset.union_toFun_inr]
      exact (M.subset i).map_equiv (M.trans_refl i b)

/-- Component evaluation of `SubsetFamily.union`. -/
@[simp, grind =] lemma union_subset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v₁} I X) (M : SubsetFamily.{uᵢ, u, v₂} I X) (i : I) :
    (Λ.union M).subset i = (Λ.subset i).union (M.subset i) := rfl

end StandardFamilies

end SubsetFamily

/-! ### 3. Detachable Families and Sets of Subsets -/

/-- Equivalence in `eqSetoid (SetoidHom X Bool)` coincides with pointwise equality. -/
lemma eqSetoid_setoidHom_bool_r {X : Type u} [Setoid X] (f g : SetoidHom X Bool) :
    (eqSetoid (SetoidHom X Bool)).r f g ↔ ∀ x : X, f x = g x :=
  ⟨fun h _ ↦ (eqSetoid_r f g).mp h ▸ rfl, fun h ↦ (eqSetoid_r f g).mpr (SetoidHom.ext h)⟩

/-- The `SetoidHom X Bool`-indexed family `f ↦ δ₀¹(f)` of positive detachable subsets of `X`. -/
@[expose] def detachablePosFamily (X : Type u) [Setoid X] :
    @SubsetFamily (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _ :=
  @SubsetFamily.mk (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _
    delta0Pos
    (fun h ↦ (eqSetoid_r _ _).mp h ▸ SubsetEmbedding.id _)
    (fun _ a ↦ Setoid.refl a)

/-- The `SetoidHom X Bool`-indexed family `f ↦ δ₀⁰(f)` of negative detachable subsets of `X`. -/
@[expose] def detachableNegFamily (X : Type u) [Setoid X] :
    @SubsetFamily (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _ :=
  @SubsetFamily.mk (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _
    delta0Neg
    (fun h ↦ (eqSetoid_r _ _).mp h ▸ SubsetEmbedding.id _)
    (fun _ a ↦ Setoid.refl a)

/-- Component evaluation of `detachablePosFamily X`. -/
@[simp] lemma detachablePosFamily_subset (X : Type u) [Setoid X]
    (f : SetoidHom X Bool) :
    (@SubsetFamily.subset (SetoidHom X Bool) X (eqSetoid _) _ (detachablePosFamily X) f) =
      delta0Pos f := rfl

/-- Component evaluation of `detachableNegFamily X`. -/
@[simp] lemma detachableNegFamily_subset (X : Type u) [Setoid X]
    (f : SetoidHom X Bool) :
    (@SubsetFamily.subset (SetoidHom X Bool) X (eqSetoid _) _ (detachableNegFamily X) f) =
      delta0Neg f := rfl

namespace SubsetFamily

/-- A `SubsetFamily` is a *set* of subsets when subset equivalence implies index equivalence. -/
class IsSubsetSet {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) : Prop where
  /-- Injectivity of `i ↦ Λ.subset i` up to `SubsetEquiv` and `≈`. -/
  inj_equiv : ∀ {i j : I}, SubsetEquiv (Λ.subset i) (Λ.subset j) → i ≈ j

/-- Unfolding characterization of `SubsetFamily.IsSubsetSet`. -/
lemma isSubsetSet_iff {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) :
    Λ.IsSubsetSet ↔ ∀ {i j : I}, SubsetEquiv (Λ.subset i) (Λ.subset j) → i ≈ j :=
  ⟨fun h ↦ h.inj_equiv, fun h ↦ ⟨h⟩⟩

end SubsetFamily

/-- `detachablePosFamily X` is a set of subsets of `X`. -/
theorem detachablePosFamily_isSubsetSet (X : Type u) [Setoid X] :
    @SubsetFamily.IsSubsetSet (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _
      (detachablePosFamily X) := by
  refine @SubsetFamily.IsSubsetSet.mk (SetoidHom X Bool) X (eqSetoid _) _ _ fun {f g} h ↦ ?_
  refine (eqSetoid_setoidHom_bool_r f g).mpr fun x ↦ ?_
  cases hfx : f x <;> cases hgx : g x
  · rfl
  · rcases h.2 with ⟨e⟩
    let b : (delta0Pos g).Carrier := ⟨x, hgx⟩
    have hax : (e b).1 ≈ x := e.comm b
    have hfx' : f x = true := (f.map_equiv hax).symm.trans (e b).2
    rw [hfx] at hfx'; exact Bool.noConfusion hfx'
  · rcases h.1 with ⟨e⟩
    let a : (delta0Pos f).Carrier := ⟨x, hfx⟩
    have hbx : (e a).1 ≈ x := e.comm a
    have hgx' : g x = true := (g.map_equiv hbx).symm.trans (e a).2
    rw [hgx] at hgx'; exact Bool.noConfusion hgx'
  · rfl

/-- `detachableNegFamily X` is a set of subsets of `X`. -/
theorem detachableNegFamily_isSubsetSet (X : Type u) [Setoid X] :
    @SubsetFamily.IsSubsetSet (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _
      (detachableNegFamily X) := by
  refine @SubsetFamily.IsSubsetSet.mk (SetoidHom X Bool) X (eqSetoid _) _ _ fun {f g} h ↦ ?_
  refine (eqSetoid_setoidHom_bool_r f g).mpr fun x ↦ ?_
  cases hfx : f x <;> cases hgx : g x
  · rfl
  · rcases h.1 with ⟨e⟩
    let a : (delta0Neg f).Carrier := ⟨x, hfx⟩
    have hbx : (e a).1 ≈ x := e.comm a
    have hgx' : g x = false := (g.map_equiv hbx).symm.trans (e a).2
    rw [hgx] at hgx'; exact Bool.noConfusion hgx'
  · rcases h.2 with ⟨e⟩
    let b : (delta0Neg g).Carrier := ⟨x, hgx⟩
    have hax : (e b).1 ≈ x := e.comm b
    have hfx' : f x = false := (f.map_equiv hax).symm.trans (e b).2
    rw [hfx] at hfx'; exact Bool.noConfusion hfx'
  · rfl

/-- The reindexed setoid on `I` identifying indices whose subsets in `Λ` are `SubsetEquiv`. -/
@[expose, instance_reducible]
def subsetIndexSetoid {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) : Setoid I where
  r i j := SubsetEquiv (Λ.subset i) (Λ.subset j)
  iseqv := ⟨fun i ↦ subsetEquiv_refl (Λ.subset i), fun h ↦ subsetEquiv_symm h,
    fun h₁ h₂ ↦ subsetEquiv_trans h₁ h₂⟩

/-- Characterization of equivalence in `subsetIndexSetoid Λ`. -/
lemma subsetIndexSetoid_r {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) (i j : I) :
    (subsetIndexSetoid Λ).r i j ↔ SubsetEquiv (Λ.subset i) (Λ.subset j) := Iff.rfl

namespace SubsetFamily

/-- Reindex a `SubsetFamily` over `subsetIndexSetoid Λ` using unique choice on embeddings,
turning any subset family into a set of subsets. -/
@[expose] noncomputable def reindexedSet {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) : @SubsetFamily I X (subsetIndexSetoid Λ) _ :=
  @SubsetFamily.mk I X (subsetIndexSetoid Λ) _
    Λ.subset
    (fun h ↦ by classical exact Classical.choice ((subsetIndexSetoid_r Λ _ _).mp h).1)
    (fun i a ↦ subsetEmbedding_unique _ (SubsetEmbedding.id (Λ.subset i)) a)

/-- Component evaluation of `SubsetFamily.reindexedSet`. -/
@[simp] lemma reindexedSet_subset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) (i : I) :
    (@SubsetFamily.subset I X (subsetIndexSetoid Λ) _ Λ.reindexedSet i) = Λ.subset i := rfl

/-- The reindexed family `Λ.reindexedSet` is a set of subsets. -/
theorem reindexedSet_isSubsetSet {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) :
    @SubsetFamily.IsSubsetSet I X (subsetIndexSetoid Λ) _ Λ.reindexedSet :=
  @SubsetFamily.IsSubsetSet.mk I X (subsetIndexSetoid Λ) _ _ fun {_ _} h ↦ h

/-! ### 4. Interior Union -/

section InteriorUnion
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]

/-- The interior union `⋃_{i ∈ I} λ₀(i)` of an `I`-family of subsets of `X`. -/
@[expose] def interiorUnion (Λ : SubsetFamily.{uᵢ, u, v} I X) : BishopSubset.{u, max uᵢ v} X where
  Carrier := Σ i : I, (Λ.subset i).Carrier
  setoid := Setoid.comap (fun p : Σ i : I, (Λ.subset i).Carrier ↦ (Λ.subset p.1).toFun p.2)
    inferInstance
  toFun p := (Λ.subset p.1).toFun p.2
  map_equiv h := h
  inj_of_equiv h := h

/-- Evaluation of `(Λ.interiorUnion).toFun`. -/
@[simp, grind =] lemma interiorUnion_toFun (Λ : SubsetFamily.{uᵢ, u, v} I X)
    (p : Λ.interiorUnion.Carrier) :
    Λ.interiorUnion.toFun p = (Λ.subset p.1).toFun p.2 := rfl

/-- If `X` is discrete, then the interior union `Λ.interiorUnion` is discrete. -/
theorem interiorUnion_isDiscrete [Inequality X] [IsDiscrete X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) : IsDiscrete Λ.interiorUnion.Carrier where
  discrete' p q := by
    simpa only [BishopSubset.equiv_iff, BishopSubset.neq_iff] using
      equiv_or_neq (Λ.interiorUnion.toFun p) (Λ.interiorUnion.toFun q)

/-- If `X` has a tight inequality, then the canonical inequality on `Λ.interiorUnion` is tight. -/
theorem interiorUnion_isTight [Inequality X] [IsTight X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) : IsTight Λ.interiorUnion.Carrier where
  tight' p q h :=
    (BishopSubset.equiv_iff Λ.interiorUnion p q).mpr
      (equiv_of_not_neq ((BishopSubset.neq_iff Λ.interiorUnion p q).not.mp h))

/-- The dependent-sum setoid on `Σ i : I, (Λ.subset i).Carrier` induced by the transport maps
`Λ.trans`. -/
@[expose, instance_reducible]
def sigmaSetoid (Λ : SubsetFamily.{uᵢ, u, v} I X) :
    Setoid (Σ i : I, (Λ.subset i).Carrier) where
  r p q := ∃ h : p.1 ≈ q.1, Λ.trans h p.2 ≈ q.2
  iseqv := by
    refine ⟨fun p ↦ ⟨Setoid.refl p.1, Λ.trans_refl p.1 p.2⟩, ?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hij, hxy⟩
      refine ⟨Setoid.symm hij, ?_⟩
      exact Setoid.trans ((Λ.trans (Setoid.symm hij)).map_equiv (Setoid.symm hxy))
        (Λ.trans_symm hij (Setoid.symm hij) x)
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨hij, hxy⟩ ⟨hjk, hyz⟩
      refine ⟨Setoid.trans hij hjk, ?_⟩
      exact Setoid.trans (Setoid.symm (Λ.trans_trans hij hjk x))
        (Setoid.trans ((Λ.trans hjk).map_equiv hxy) hyz)

/-- Characterization of equivalence in `Λ.sigmaSetoid`. -/
@[grind =] lemma sigmaSetoid_r (Λ : SubsetFamily.{uᵢ, u, v} I X)
    (p q : Σ i : I, (Λ.subset i).Carrier) :
    Λ.sigmaSetoid.r p q ↔ ∃ h : p.1 ≈ q.1, Λ.trans h p.2 ≈ q.2 := Iff.rfl

/-- Equivalence in the `Σ`-set implies equivalence in the interior union. -/
theorem sigma_eq_of_equiv_sigma (Λ : SubsetFamily.{uᵢ, u, v} I X)
    {p q : Λ.interiorUnion.Carrier} (h : Λ.sigmaSetoid.r p q) : p ≈ q := by
  rw [BishopSubset.equiv_iff, interiorUnion_toFun, interiorUnion_toFun]
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩; rcases h with ⟨hij, hxy⟩
  exact Setoid.trans (Setoid.symm ((Λ.trans hij).comm x))
    ((Λ.subset j).map_equiv hxy)

/-- When `p ↦ (Λ.subset p.1).toFun p.2` reflects `≈` into `Λ.sigmaSetoid`, the `Σ`-set itself
forms a `BishopSubset` of `X`. -/
@[expose] def sigmaSubset (Λ : SubsetFamily.{uᵢ, u, v} I X)
    (hinj : ∀ {p q : Σ i : I, (Λ.subset i).Carrier},
      (Λ.subset p.1).toFun p.2 ≈ (Λ.subset q.1).toFun q.2 → Λ.sigmaSetoid.r p q) :
    BishopSubset.{u, max uᵢ v} X where
  Carrier := Σ i : I, (Λ.subset i).Carrier
  setoid := Λ.sigmaSetoid
  toFun p := (Λ.subset p.1).toFun p.2
  map_equiv h := (BishopSubset.equiv_iff Λ.interiorUnion _ _).mp (Λ.sigma_eq_of_equiv_sigma h)
  inj_of_equiv h := hinj h

/-- Evaluation of `(Λ.sigmaSubset hinj).toFun`. -/
@[simp, grind =] lemma sigmaSubset_toFun (Λ : SubsetFamily.{uᵢ, u, v} I X)
    (hinj : ∀ {p q : Σ i : I, (Λ.subset i).Carrier},
      (Λ.subset p.1).toFun p.2 ≈ (Λ.subset q.1).toFun q.2 → Λ.sigmaSetoid.r p q)
    (p : (Λ.sigmaSubset hinj).Carrier) :
    (Λ.sigmaSubset hinj).toFun p = (Λ.subset p.1).toFun p.2 := rfl

/-- When the `Σ`-set embeds into `X`, it is subset-equivalent to `Λ.interiorUnion`. -/
theorem sigmaSubset_equiv_interiorUnion (Λ : SubsetFamily.{uᵢ, u, v} I X)
    (hinj : ∀ {p q : Σ i : I, (Λ.subset i).Carrier},
      (Λ.subset p.1).toFun p.2 ≈ (Λ.subset q.1).toFun q.2 → Λ.sigmaSetoid.r p q) :
    SubsetEquiv (Λ.sigmaSubset hinj) Λ.interiorUnion :=
  ⟨⟨⟨fun p ↦ p, fun _ ↦ Setoid.refl _⟩⟩, ⟨⟨fun p ↦ p, fun _ ↦ Setoid.refl _⟩⟩⟩

/-- Pairwise positive disjointness of a family `Λ` with respect to `[Inequality I]`. -/
@[expose]
def PairwiseDisjoint [Inequality I] [Inequality X] (Λ : SubsetFamily.{uᵢ, u, v} I X) : Prop :=
  ∀ ⦃i j : I⦄, i ≢ j → Apart (Λ.subset i) (Λ.subset j)

/-- Unfolding lemma for `SubsetFamily.PairwiseDisjoint`. -/
lemma pairwiseDisjoint_iff [Inequality I] [Inequality X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) :
    Λ.PairwiseDisjoint ↔ ∀ ⦃i j : I⦄, i ≢ j → Apart (Λ.subset i) (Λ.subset j) := Iff.rfl

/-- If `I` has a tight inequality and `Λ` is pairwise disjoint, the `Σ`-map into `X` is an
embedding with respect to `Λ.sigmaSetoid`. -/
theorem interiorUnion_embedding_of_pairwiseDisjoint [Inequality I] [IsTight I] [Inequality X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) (hdisj : Λ.PairwiseDisjoint)
    {p q : Σ i : I, (Λ.subset i).Carrier}
    (hpq : (Λ.subset p.1).toFun p.2 ≈ (Λ.subset q.1).toFun q.2) :
    Λ.sigmaSetoid.r p q := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  have hij : i ≈ j :=
    equiv_of_not_neq fun hne ↦ not_neq_of_equiv hpq (hdisj hne x y)
  refine ⟨hij, (Λ.subset j).inj_of_equiv ?_⟩
  exact Setoid.trans ((Λ.trans hij).comm x) hpq

/-- A family `Λ` *covers* `X` if `Λ.interiorUnion` is subset-equivalent to `BishopSubset.univ X`. -/
@[expose] def IsCovering (Λ : SubsetFamily.{uᵢ, u, v} I X) : Prop :=
  SubsetEquiv Λ.interiorUnion (BishopSubset.univ X)

/-- `Λ.IsCovering` holds iff `BishopSubset.univ X ⊆ Λ.interiorUnion`. -/
theorem isCovering_iff_univ_le (Λ : SubsetFamily.{uᵢ, u, v} I X) :
    Λ.IsCovering ↔ SubsetLE (BishopSubset.univ X) Λ.interiorUnion :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨subsetLE_univ Λ.interiorUnion, h⟩⟩

end InteriorUnion

/-- For an inhabited index set (`i₀ : I`), the interior union of `constFamily I X A` equals `A`. -/
theorem interiorUnion_constFamily (I : Type uᵢ) (X : Type u) [Setoid I] [Setoid X]
    (A : BishopSubset.{u, v} X) (i₀ : I) :
    SubsetEquiv (constFamily I X A).interiorUnion A :=
  ⟨⟨⟨fun p ↦ p.2, fun _ ↦ Setoid.refl _⟩⟩,
   ⟨⟨fun a ↦ ⟨i₀, a⟩, fun _ ↦ Setoid.refl _⟩⟩⟩

/-- The interior union of `pairFamily X A B` equals `A.union B`. -/
theorem interiorUnion_pairFamily (X : Type u) [Setoid X] (A B : BishopSubset.{u, v} X) :
    SubsetEquiv
      (@SubsetFamily.interiorUnion (Fin 2) X (eqSetoid (Fin 2)) _ (pairFamily X A B))
      (A.union B) :=
  ⟨⟨⟨fun p ↦ match p with
      | ⟨⟨0, _⟩, a⟩ => Sum.inl a
      | ⟨⟨1, _⟩, b⟩ => Sum.inr b
      | ⟨⟨_ + 2, hn⟩, _⟩ => (fin2_false hn).elim,
     fun p ↦ match p with
      | ⟨⟨0, _⟩, _⟩ => Setoid.refl _
      | ⟨⟨1, _⟩, _⟩ => Setoid.refl _
      | ⟨⟨_ + 2, hn⟩, _⟩ => (fin2_false hn).elim⟩⟩,
   ⟨⟨fun z ↦ match z with | Sum.inl a => ⟨0, a⟩ | Sum.inr b => ⟨1, b⟩,
     fun z ↦ match z with | Sum.inl _ => Setoid.refl _ | Sum.inr _ => Setoid.refl _⟩⟩⟩

/-! ### 5. Intersection of a Family of Subsets -/

section InteriorInter
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]

/-- The intersection `⋂_{i ∈ I} λ₀(i)` of an `I`-family of subsets of `X`, anchored at
`i₀ : I`. -/
@[expose]
def interiorInter (Λ : SubsetFamily.{uᵢ, u, v} I X) (i₀ : I) : BishopSubset.{u, max uᵢ v} X where
  Carrier := { Φ : ∀ i, (Λ.subset i).Carrier //
    ∀ i j, (Λ.subset i).toFun (Φ i) ≈ (Λ.subset j).toFun (Φ j) }
  setoid := Setoid.comap (fun Φ ↦ (Λ.subset i₀).toFun (Φ.1 i₀)) inferInstance
  toFun Φ := (Λ.subset i₀).toFun (Φ.1 i₀)
  map_equiv h := h
  inj_of_equiv h := h

/-- Evaluation of `(Λ.interiorInter i₀).toFun`. -/
@[simp, grind =] lemma interiorInter_toFun (Λ : SubsetFamily.{uᵢ, u, v} I X) (i₀ : I)
    (Φ : (Λ.interiorInter i₀).Carrier) :
    (Λ.interiorInter i₀).toFun Φ = (Λ.subset i₀).toFun (Φ.1 i₀) := rfl

/-- The interior intersection `Λ.interiorInter i₀` is independent of the choice of `i₀ : I`. -/
theorem interiorInter_equiv_of_index (Λ : SubsetFamily.{uᵢ, u, v} I X) (i₀ i₁ : I) :
    SubsetEquiv (Λ.interiorInter i₀) (Λ.interiorInter i₁) :=
  ⟨⟨⟨fun Φ ↦ Φ, fun Φ ↦ Φ.2 i₁ i₀⟩⟩, ⟨⟨fun Φ ↦ Φ, fun Φ ↦ Φ.2 i₀ i₁⟩⟩⟩

/-- Predicate stating that a dependent operation `Φ` is a `Π`-section of `Λ`, i.e. respects
all transport embeddings `Λ.trans h`. -/
@[expose]
def IsPiSection (Λ : SubsetFamily.{uᵢ, u, v} I X) (Φ : ∀ i, (Λ.subset i).Carrier) : Prop :=
  ∀ {i j : I} (h : i ≈ j), Λ.trans h (Φ i) ≈ Φ j

/-- Unfolding lemma for `SubsetFamily.IsPiSection`. -/
lemma isPiSection_iff (Λ : SubsetFamily.{uᵢ, u, v} I X) (Φ : ∀ i, (Λ.subset i).Carrier) :
    Λ.IsPiSection Φ ↔ ∀ {i j : I} (h : i ≈ j), Λ.trans h (Φ i) ≈ Φ j := Iff.rfl

/-- Equivalence in `Λ.interiorInter i₀` coincides with pointwise equivalence of dependent
operations `DepOpEquiv Φ.1 Θ.1`. -/
theorem interiorInter_equiv_iff_depOpEquiv (Λ : SubsetFamily.{uᵢ, u, v} I X) (i₀ : I)
    (Φ Θ : (Λ.interiorInter i₀).Carrier) : Φ ≈ Θ ↔ DepOpEquiv Φ.1 Θ.1 := by
  constructor
  · intro h i
    rw [BishopSubset.equiv_iff, interiorInter_toFun, interiorInter_toFun] at h
    exact (Λ.subset i).inj_of_equiv
      (Setoid.trans (Φ.2 i i₀) (Setoid.trans h (Θ.2 i₀ i)))
  · intro h
    rw [BishopSubset.equiv_iff, interiorInter_toFun, interiorInter_toFun]
    exact (Λ.subset i₀).map_equiv (h i₀)

/-- Every element of `Λ.interiorInter i₀` is a `Π`-section of `Λ`. -/
theorem interiorInter_isPiSection (Λ : SubsetFamily.{uᵢ, u, v} I X) (i₀ : I)
    (Φ : (Λ.interiorInter i₀).Carrier) : Λ.IsPiSection Φ.1 := fun {_ j} h ↦
  (Λ.subset j).inj_of_equiv (Setoid.trans ((Λ.trans h).comm (Φ.1 _)) (Φ.2 _ j))

/-- If `X` is discrete, then `Λ.interiorInter i₀` is discrete. -/
theorem interiorInter_isDiscrete [Inequality X] [IsDiscrete X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) (i₀ : I) : IsDiscrete (Λ.interiorInter i₀).Carrier where
  discrete' Φ Θ := by
    simpa only [BishopSubset.equiv_iff, BishopSubset.neq_iff] using
      equiv_or_neq ((Λ.interiorInter i₀).toFun Φ) ((Λ.interiorInter i₀).toFun Θ)

/-- If `X` has a tight inequality, then the canonical inequality on `Λ.interiorInter i₀` is
tight. -/
theorem interiorInter_isTight [Inequality X] [IsTight X]
    (Λ : SubsetFamily.{uᵢ, u, v} I X) (i₀ : I) : IsTight (Λ.interiorInter i₀).Carrier where
  tight' Φ Θ h :=
    (BishopSubset.equiv_iff (Λ.interiorInter i₀) Φ Θ).mpr
      (equiv_of_not_neq ((BishopSubset.neq_iff (Λ.interiorInter i₀) Φ Θ).not.mp h))

end InteriorInter

/-- The interior intersection of `constFamily I X A` equals `A`. -/
theorem interiorInter_constFamily (I : Type uᵢ) (X : Type u) [Setoid I] [Setoid X]
    (A : BishopSubset.{u, v} X) (i₀ : I) :
    SubsetEquiv ((constFamily I X A).interiorInter i₀) A :=
  ⟨⟨⟨fun Φ ↦ Φ.1 i₀, fun _ ↦ Setoid.refl _⟩⟩,
   ⟨⟨fun a ↦ ⟨fun _ ↦ a, fun _ _ ↦ Setoid.refl _⟩, fun _ ↦ Setoid.refl _⟩⟩⟩

/-- The interior intersection of `pairFamily X A B` equals `A.inter B`. -/
theorem interiorInter_pairFamily (X : Type u) [Setoid X] (A B : BishopSubset.{u, v} X) :
    SubsetEquiv
      (@SubsetFamily.interiorInter (Fin 2) X (eqSetoid (Fin 2)) _ (pairFamily X A B) 0)
      (A.inter B) :=
  ⟨⟨⟨fun Φ ↦ ⟨(Φ.1 0, Φ.1 1), Φ.2 0 1⟩, fun _ ↦ Setoid.refl _⟩⟩,
   ⟨⟨fun p ↦ ⟨fun i ↦ match i with
        | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨_ + 2, hi⟩ => (fin2_false hi).elim,
      fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => Setoid.refl _
        | ⟨0, _⟩, ⟨1, _⟩ => p.2
        | ⟨1, _⟩, ⟨0, _⟩ => Setoid.symm p.2
        | ⟨1, _⟩, ⟨1, _⟩ => Setoid.refl _
        | ⟨_ + 2, hi⟩, _ => (fin2_false hi).elim
        | _, ⟨_ + 2, hj⟩ => (fin2_false hj).elim⟩,
     fun _ ↦ Setoid.refl _⟩⟩⟩

end SubsetFamily

end Papers.arxiv_2207_08684.BishopMeasure

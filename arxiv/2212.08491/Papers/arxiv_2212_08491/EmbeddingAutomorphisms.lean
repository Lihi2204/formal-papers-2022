module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Lorenzo Mella, "A class of
   highly symmetric Archdeacon embeddings", arXiv:2212.08491, https://arxiv.org/abs/2212.08491.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import PaperLib.Combinatorics.HeffterArray.ArchdeaconEmbedding
public import PaperLib.Combinatorics.HeffterArray.Basic
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Embeddings, Archdeacon Biembeddings, and Automorphism Groups

Formalizes Sections 1–2 and the general automorphism analysis of Section 3 (`def:H`,
`DefEmbeddings`, `Compatible`, `ArchdeaconEmbedding`, `HeffterBiemb`, `DefEmbeddingsIs`,
`rem:group`, `lem:fixzero`, `lem:only_plus`, and `uppersize`) of Costa and Mella's paper on
highly symmetric Archdeacon embeddings, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_08491

/-! ### 1. Classical Heffter arrays (`def:H`) -/

section ClassicalHeffter

/-- A partially filled `m × n` array with entries in `ZMod (2 * n * k + 1)`. -/
abbrev ClassicalHeffterArray (m n k : ℕ) : Type :=
  HeffterArray.PartiallyFilledArray m n (ZMod (2 * n * k + 1))

/-- Predicate expressing that `A` is a classical Heffter array `H(m, n; h, k)`. -/
@[expose] def IsClassicalHeffterArray {m n k : ℕ}
    (A : ClassicalHeffterArray m n k) (h : ℕ) : Prop :=
  HeffterArray.IsHeffterArray A h k

/-- Definitional unfolding of `IsClassicalHeffterArray`. -/
lemma isClassicalHeffterArray_def {m n k : ℕ} (A : ClassicalHeffterArray m n k) (h : ℕ) :
    IsClassicalHeffterArray A h = HeffterArray.IsHeffterArray A h k := rfl

/-- Characterization of `IsClassicalHeffterArray`. -/
@[simp] lemma isClassicalHeffterArray_iff {m n k : ℕ} {A : ClassicalHeffterArray m n k} {h : ℕ} :
    IsClassicalHeffterArray A h ↔ HeffterArray.IsHeffterArray A h k := Iff.rfl

end ClassicalHeffter

/-! ### 2. Embedding isomorphisms and automorphism groups (`DefEmbeddingsIs`) -/

section EmbeddingIsomorphisms

variable {V W U : Type*} {H : SimpleGraph V} {H' : SimpleGraph W} {H'' : SimpleGraph U}

/-- Every edge of `(H, ρ)` lies on one face of degree `m` and one face of degree `n`. -/
@[expose] def HasBiembeddingFaceDegrees [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Equiv.Perm H.Dart) (m n : ℕ) : Prop :=
  ∀ d : H.Dart,
    (SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) = m ∧
      SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d.symm) = n) ∨
    (SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) = n ∧
      SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d.symm) = m)

/-- Definitional unfolding of `HasBiembeddingFaceDegrees`. -/
lemma hasBiembeddingFaceDegrees_def [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Equiv.Perm H.Dart) (m n : ℕ) :
    HasBiembeddingFaceDegrees H ρ m n = ∀ d : H.Dart,
      (SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) = m ∧
        SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d.symm) = n) ∨
      (SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) = n ∧
        SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d.symm) = m) := rfl

/-- Characterization of `HasBiembeddingFaceDegrees`. -/
@[simp] lemma hasBiembeddingFaceDegrees_iff [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Equiv.Perm H.Dart} {m n : ℕ} :
    HasBiembeddingFaceDegrees H ρ m n ↔ ∀ d : H.Dart,
      (SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) = m ∧
        SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d.symm) = n) ∨
      (SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) = n ∧
        SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d.symm) = m) := Iff.rfl

/-- Orientation-preserving embedding isomorphism (`σ ∘ ρ = ρ' ∘ σ` on darts). -/
@[expose] def IsPreservingEmbeddingIso (ρ : Equiv.Perm H.Dart) (ρ' : Equiv.Perm H'.Dart)
    (σ : H ≃g H') : Prop :=
  ∀ d : H.Dart, σ.toHom.mapDart (ρ d) = ρ' (σ.toHom.mapDart d)

/-- Definitional unfolding of `IsPreservingEmbeddingIso`. -/
lemma isPreservingEmbeddingIso_def (ρ : Equiv.Perm H.Dart) (ρ' : Equiv.Perm H'.Dart)
    (σ : H ≃g H') :
    IsPreservingEmbeddingIso ρ ρ' σ =
      (∀ d : H.Dart, σ.toHom.mapDart (ρ d) = ρ' (σ.toHom.mapDart d)) := rfl

/-- Characterization of `IsPreservingEmbeddingIso`. -/
@[simp] lemma isPreservingEmbeddingIso_iff {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {σ : H ≃g H'} :
    IsPreservingEmbeddingIso ρ ρ' σ ↔
      ∀ d : H.Dart, σ.toHom.mapDart (ρ d) = ρ' (σ.toHom.mapDart d) := Iff.rfl

/-- Orientation-reversing embedding isomorphism (`σ ∘ ρ = (ρ')⁻¹ ∘ σ` on darts). -/
@[expose] def IsReversingEmbeddingIso (ρ : Equiv.Perm H.Dart) (ρ' : Equiv.Perm H'.Dart)
    (σ : H ≃g H') : Prop :=
  ∀ d : H.Dart, σ.toHom.mapDart (ρ d) = ρ'⁻¹ (σ.toHom.mapDart d)

/-- Definitional unfolding of `IsReversingEmbeddingIso`. -/
lemma isReversingEmbeddingIso_def (ρ : Equiv.Perm H.Dart) (ρ' : Equiv.Perm H'.Dart)
    (σ : H ≃g H') :
    IsReversingEmbeddingIso ρ ρ' σ =
      (∀ d : H.Dart, σ.toHom.mapDart (ρ d) = ρ'⁻¹ (σ.toHom.mapDart d)) := rfl

/-- Characterization of `IsReversingEmbeddingIso`. -/
@[simp] lemma isReversingEmbeddingIso_iff {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {σ : H ≃g H'} :
    IsReversingEmbeddingIso ρ ρ' σ ↔
      ∀ d : H.Dart, σ.toHom.mapDart (ρ d) = ρ'⁻¹ (σ.toHom.mapDart d) := Iff.rfl

/-- Combinatorial embedding isomorphism: orientation-preserving or orientation-reversing. -/
@[expose] def IsEmbeddingIso (ρ : Equiv.Perm H.Dart) (ρ' : Equiv.Perm H'.Dart)
    (σ : H ≃g H') : Prop :=
  IsPreservingEmbeddingIso ρ ρ' σ ∨ IsReversingEmbeddingIso ρ ρ' σ

/-- Definitional unfolding of `IsEmbeddingIso`. -/
lemma isEmbeddingIso_def (ρ : Equiv.Perm H.Dart) (ρ' : Equiv.Perm H'.Dart) (σ : H ≃g H') :
    IsEmbeddingIso ρ ρ' σ =
      (IsPreservingEmbeddingIso ρ ρ' σ ∨ IsReversingEmbeddingIso ρ ρ' σ) := rfl

/-- Characterization of `IsEmbeddingIso`. -/
@[simp] lemma isEmbeddingIso_iff {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {σ : H ≃g H'} :
    IsEmbeddingIso ρ ρ' σ ↔
      IsPreservingEmbeddingIso ρ ρ' σ ∨ IsReversingEmbeddingIso ρ ρ' σ := Iff.rfl

private lemma mapDart_trans (σ₁ : H ≃g H') (σ₂ : H' ≃g H'') (d : H.Dart) :
    (SimpleGraph.Iso.toHom (σ₁.trans σ₂)).mapDart d = σ₂.toHom.mapDart (σ₁.toHom.mapDart d) := by
  ext <;> rfl

private lemma mapDart_symm_apply (σ : H ≃g H') (d : H.Dart) :
    σ.symm.toHom.mapDart (σ.toHom.mapDart d) = d := by ext <;> simp

private lemma mapDart_apply_symm (σ : H ≃g H') (d : H'.Dart) :
    σ.toHom.mapDart (σ.symm.toHom.mapDart d) = d := by ext <;> simp

private lemma mapDart_symm_dart (σ : H ≃g H') (d : H.Dart) :
    σ.toHom.mapDart d.symm = (σ.toHom.mapDart d).symm := by ext <;> rfl

private lemma perm_apply_inv {α : Type*} (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (e : Equiv.Perm α) (x : α) : e⁻¹ (e x) = x :=
  e.symm_apply_apply x

lemma isPreservingEmbeddingIso_refl (ρ : Equiv.Perm H.Dart) :
    IsPreservingEmbeddingIso ρ ρ SimpleGraph.Iso.refl := fun d ↦ by
  have h : ∀ e : H.Dart, (SimpleGraph.Iso.refl : H ≃g H).toHom.mapDart e = e := fun _ ↦ by
    ext <;> rfl
  rw [h, h]

lemma IsPreservingEmbeddingIso.mapDart_inv {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {σ : H ≃g H'} (h : IsPreservingEmbeddingIso ρ ρ' σ) (d : H.Dart) :
    σ.toHom.mapDart (ρ⁻¹ d) = ρ'⁻¹ (σ.toHom.mapDart d) := by
  have h1 := h (ρ⁻¹ d); rw [perm_apply_inv] at h1; exact Equiv.Perm.eq_inv_iff_eq.mpr h1.symm

lemma IsReversingEmbeddingIso.mapDart_inv {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {σ : H ≃g H'} (h : IsReversingEmbeddingIso ρ ρ' σ) (d : H.Dart) :
    σ.toHom.mapDart (ρ⁻¹ d) = ρ' (σ.toHom.mapDart d) := by
  have h1 := h (ρ⁻¹ d); rw [perm_apply_inv] at h1
  have h2 := congrArg ρ' h1; rw [perm_apply_inv] at h2; exact h2.symm

lemma IsPreservingEmbeddingIso.symm {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {σ : H ≃g H'} (h : IsPreservingEmbeddingIso ρ ρ' σ) :
    IsPreservingEmbeddingIso ρ' ρ σ.symm := fun d ↦ by
  have h1 := h (σ.symm.toHom.mapDart d); rw [mapDart_apply_symm] at h1
  exact (congrArg σ.symm.toHom.mapDart h1).symm.trans (mapDart_symm_apply σ _)

lemma IsReversingEmbeddingIso.symm {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {σ : H ≃g H'} (h : IsReversingEmbeddingIso ρ ρ' σ) :
    IsReversingEmbeddingIso ρ' ρ σ.symm := fun d ↦ by
  have h1 := h.mapDart_inv (σ.symm.toHom.mapDart d); rw [mapDart_apply_symm] at h1
  exact (congrArg σ.symm.toHom.mapDart h1).symm.trans (mapDart_symm_apply σ _)

lemma IsPreservingEmbeddingIso.trans {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {ρ'' : Equiv.Perm H''.Dart} {σ₁ : H ≃g H'} {σ₂ : H' ≃g H''}
    (h₁ : IsPreservingEmbeddingIso ρ ρ' σ₁) (h₂ : IsPreservingEmbeddingIso ρ' ρ'' σ₂) :
    IsPreservingEmbeddingIso ρ ρ'' (σ₁.trans σ₂) := fun d ↦ by
  rw [mapDart_trans, mapDart_trans, h₁ d, h₂]

lemma IsPreservingEmbeddingIso.trans_reversing {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {ρ'' : Equiv.Perm H''.Dart} {σ₁ : H ≃g H'} {σ₂ : H' ≃g H''}
    (h₁ : IsPreservingEmbeddingIso ρ ρ' σ₁) (h₂ : IsReversingEmbeddingIso ρ' ρ'' σ₂) :
    IsReversingEmbeddingIso ρ ρ'' (σ₁.trans σ₂) := fun d ↦ by
  rw [mapDart_trans, mapDart_trans, h₁ d, h₂]

lemma IsReversingEmbeddingIso.trans_preserving {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {ρ'' : Equiv.Perm H''.Dart} {σ₁ : H ≃g H'} {σ₂ : H' ≃g H''}
    (h₁ : IsReversingEmbeddingIso ρ ρ' σ₁) (h₂ : IsPreservingEmbeddingIso ρ' ρ'' σ₂) :
    IsReversingEmbeddingIso ρ ρ'' (σ₁.trans σ₂) := fun d ↦ by
  rw [mapDart_trans, mapDart_trans, h₁ d, h₂.mapDart_inv]

lemma IsReversingEmbeddingIso.trans_reversing {ρ : Equiv.Perm H.Dart} {ρ' : Equiv.Perm H'.Dart}
    {ρ'' : Equiv.Perm H''.Dart} {σ₁ : H ≃g H'} {σ₂ : H' ≃g H''}
    (h₁ : IsReversingEmbeddingIso ρ ρ' σ₁) (h₂ : IsReversingEmbeddingIso ρ' ρ'' σ₂) :
    IsPreservingEmbeddingIso ρ ρ'' (σ₁.trans σ₂) := fun d ↦ by
  rw [mapDart_trans, mapDart_trans, h₁ d, h₂.mapDart_inv]

/-- When `ρ' ≠ ρ'⁻¹`, preserving and reversing embedding isomorphisms are disjoint. -/
theorem not_isPreserving_and_isReversing_of_exists_ne_inv {ρ : Equiv.Perm H.Dart}
    {ρ' : Equiv.Perm H'.Dart} {σ : H ≃g H'} (hρ' : ∃ d : H'.Dart, ρ' d ≠ ρ'⁻¹ d) :
    ¬ (IsPreservingEmbeddingIso ρ ρ' σ ∧ IsReversingEmbeddingIso ρ ρ' σ) := by
  rintro ⟨hp, hr⟩; obtain ⟨d, hd⟩ := hρ'
  have h1 := hp (σ.symm.toHom.mapDart d); have h2 := hr (σ.symm.toHom.mapDart d)
  rw [mapDart_apply_symm] at h1 h2; exact hd (h1.symm.trans h2)

/-- The group `Aut(Π)` of combinatorial embedding automorphisms of `(H, ρ)`. -/
@[ext] structure EmbeddingAut (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) where
  /-- The underlying graph automorphism of `H`. -/
  toIso : H ≃g H
  /-- Compatibility with `ρ` up to orientation reversal. -/
  isEmbeddingIso : IsEmbeddingIso ρ ρ toIso

instance instFunLikeEmbeddingAut (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    FunLike (EmbeddingAut H ρ) V V where
  coe σ := σ.toIso
  coe_injective _ _ h := EmbeddingAut.ext (DFunLike.coe_injective h)

/-- Applying an `EmbeddingAut` agrees with its underlying graph isomorphism. -/
@[simp] lemma EmbeddingAut.coe_toIso {ρ : Equiv.Perm H.Dart} (σ : EmbeddingAut H ρ) (v : V) :
    σ.toIso v = σ v := rfl

instance instGroupEmbeddingAut (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    Group (EmbeddingAut H ρ) where
  one := ⟨SimpleGraph.Iso.refl, Or.inl (isPreservingEmbeddingIso_refl ρ)⟩
  mul σ₁ σ₂ := ⟨σ₂.toIso.trans σ₁.toIso, by
    rcases σ₁.isEmbeddingIso with h₁ | h₁ <;> rcases σ₂.isEmbeddingIso with h₂ | h₂
    · exact Or.inl (h₂.trans h₁)
    · exact Or.inr (h₂.trans_preserving h₁)
    · exact Or.inr (h₂.trans_reversing h₁)
    · exact Or.inl (h₂.trans_reversing h₁)⟩
  inv σ := ⟨σ.toIso.symm, σ.isEmbeddingIso.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
  mul_assoc _ _ _ := by ext v; rfl
  one_mul _ := by ext v; rfl
  mul_one _ := by ext v; rfl
  inv_mul_cancel a := by ext v; exact a.toIso.symm_apply_apply v

/-- Vertex action of `1 : EmbeddingAut H ρ`. -/
@[simp] lemma EmbeddingAut.one_apply {ρ : Equiv.Perm H.Dart} (v : V) :
    (1 : EmbeddingAut H ρ) v = v := rfl

/-- Vertex action of `σ₁ * σ₂ : EmbeddingAut H ρ`. -/
@[simp] lemma EmbeddingAut.mul_apply {ρ : Equiv.Perm H.Dart} (σ₁ σ₂ : EmbeddingAut H ρ) (v : V) :
    (σ₁ * σ₂) v = σ₁ (σ₂ v) := rfl

/-- Vertex action of `σ⁻¹ : EmbeddingAut H ρ`. -/
@[simp] lemma EmbeddingAut.inv_apply {ρ : Equiv.Perm H.Dart} (σ : EmbeddingAut H ρ) (v : V) :
    σ⁻¹ v = σ.toIso.symm v := rfl

/-- Underlying graph isomorphism of `1`. -/
@[simp] lemma EmbeddingAut.toIso_one {ρ : Equiv.Perm H.Dart} :
    (1 : EmbeddingAut H ρ).toIso = SimpleGraph.Iso.refl := rfl

/-- Underlying graph isomorphism of `σ₁ * σ₂`. -/
@[simp] lemma EmbeddingAut.toIso_mul {ρ : Equiv.Perm H.Dart} (σ₁ σ₂ : EmbeddingAut H ρ) :
    (σ₁ * σ₂).toIso = σ₂.toIso.trans σ₁.toIso := rfl

/-- Underlying graph isomorphism of `σ⁻¹`. -/
@[simp] lemma EmbeddingAut.toIso_inv {ρ : Equiv.Perm H.Dart} (σ : EmbeddingAut H ρ) :
    σ⁻¹.toIso = σ.toIso.symm := rfl

instance instFiniteEmbeddingAut [Finite V] (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    Finite (EmbeddingAut H ρ) :=
  Finite.of_injective (fun σ : EmbeddingAut H ρ ↦ (σ : V → V)) DFunLike.coe_injective

private lemma index_eq_one_or_two_of_mul_notMem {G : Type*} [Group G] (K : Subgroup G)
    (hmul : ∀ a b : G, a ∉ K → b ∉ K → a * b ∈ K) : K.index = 1 ∨ K.index = 2 := by
  classical
  by_cases htop : K = ⊤
  · exact Or.inl (Subgroup.index_eq_one.mpr htop)
  · right
    obtain ⟨a, ha⟩ : ∃ a : G, a ∉ K := by
      by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
    rw [Subgroup.index_eq_two_iff_exists_notMem_and']
    exact ⟨a, ha, fun b ↦ by_cases (fun hb : b ∈ K ↦ Or.inr hb) (fun hb ↦ Or.inl (hmul a b ha hb))⟩

/-- The subgroup `Aut⁺(Π)` of orientation-preserving embedding automorphisms. -/
@[expose] def embeddingAutPlus (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    Subgroup (EmbeddingAut H ρ) where
  carrier := {σ | IsPreservingEmbeddingIso ρ ρ σ.toIso}
  one_mem' := isPreservingEmbeddingIso_refl ρ
  mul_mem' h₁ h₂ := h₂.trans h₁
  inv_mem' h := h.symm

/-- Membership characterization for `embeddingAutPlus`. -/
@[simp] lemma mem_embeddingAutPlus_iff {ρ : Equiv.Perm H.Dart} {σ : EmbeddingAut H ρ} :
    σ ∈ embeddingAutPlus H ρ ↔ IsPreservingEmbeddingIso ρ ρ σ.toIso := Iff.rfl

/-- `Aut⁺(Π)` is a normal subgroup of `Aut(Π)`. -/
theorem normal_embeddingAutPlus (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    (embeddingAutPlus H ρ).Normal where
  conj_mem _ hτ σ := by
    rw [mem_embeddingAutPlus_iff, EmbeddingAut.toIso_mul, EmbeddingAut.toIso_mul,
      EmbeddingAut.toIso_inv]
    exact σ.isEmbeddingIso.elim (fun hσ ↦ hσ.symm.trans (hτ.trans hσ))
      (fun hσ ↦ hσ.symm.trans_reversing (hτ.trans_reversing hσ))

/-- The index of `Aut⁺(Π)` in `Aut(Π)` is either `1` or `2`. -/
theorem index_embeddingAutPlus_eq_one_or_two (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    (embeddingAutPlus H ρ).index = 1 ∨ (embeddingAutPlus H ρ).index = 2 :=
  index_eq_one_or_two_of_mul_notMem _ fun a b ha hb ↦
    (b.isEmbeddingIso.resolve_left hb).trans_reversing (a.isEmbeddingIso.resolve_left ha)

/-- The stabilizer `Aut₀(Π)` of `0` inside `Aut(Π)`. -/
@[expose] def embeddingAutZero (H : SimpleGraph V) [Zero V] (ρ : Equiv.Perm H.Dart) :
    Subgroup (EmbeddingAut H ρ) where
  carrier := {σ | σ 0 = 0}
  one_mem' := rfl
  mul_mem' {σ₁ σ₂} h₁ h₂ := by change σ₁ (σ₂ 0) = 0; rw [h₂, h₁]
  inv_mem' {σ} h := σ.toIso.injective (by change σ.toIso (σ.toIso.symm 0) = _; simpa using h.symm)

/-- Membership characterization for `embeddingAutZero`. -/
@[simp] lemma mem_embeddingAutZero_iff [Zero V] {ρ : Equiv.Perm H.Dart} {σ : EmbeddingAut H ρ} :
    σ ∈ embeddingAutZero H ρ ↔ σ 0 = 0 := Iff.rfl

/-- The subgroup `Aut₀⁺(Π)` of orientation-preserving automorphisms fixing `0`. -/
@[expose] def embeddingAutPlusZero (H : SimpleGraph V) [Zero V] (ρ : Equiv.Perm H.Dart) :
    Subgroup (EmbeddingAut H ρ) :=
  embeddingAutPlus H ρ ⊓ embeddingAutZero H ρ

/-- Definitional unfolding of `embeddingAutPlusZero`. -/
lemma embeddingAutPlusZero_def (H : SimpleGraph V) [Zero V] (ρ : Equiv.Perm H.Dart) :
    embeddingAutPlusZero H ρ = embeddingAutPlus H ρ ⊓ embeddingAutZero H ρ := rfl

/-- Membership characterization for `embeddingAutPlusZero`. -/
@[simp] lemma mem_embeddingAutPlusZero_iff [Zero V] {ρ : Equiv.Perm H.Dart}
    {σ : EmbeddingAut H ρ} :
    σ ∈ embeddingAutPlusZero H ρ ↔ IsPreservingEmbeddingIso ρ ρ σ.toIso ∧ σ 0 = 0 := Iff.rfl

/-- `Aut₀⁺(Π)` viewed as a subgroup of `Aut₀(Π)`. -/
@[expose] def embeddingAutPlusZeroSub (H : SimpleGraph V) [Zero V] (ρ : Equiv.Perm H.Dart) :
    Subgroup (embeddingAutZero H ρ) :=
  (embeddingAutPlus H ρ).subgroupOf (embeddingAutZero H ρ)

/-- Membership characterization for `embeddingAutPlusZeroSub`. -/
@[simp] lemma mem_embeddingAutPlusZeroSub_iff [Zero V] {ρ : Equiv.Perm H.Dart}
    {σ : embeddingAutZero H ρ} :
    σ ∈ embeddingAutPlusZeroSub H ρ ↔ IsPreservingEmbeddingIso ρ ρ σ.1.toIso := Iff.rfl

/-- `Aut₀⁺(Π)` is a normal subgroup of `Aut₀(Π)`. -/
theorem normal_embeddingAutPlusZeroSub (H : SimpleGraph V) [Zero V] (ρ : Equiv.Perm H.Dart) :
    (embeddingAutPlusZeroSub H ρ).Normal := by
  have := normal_embeddingAutPlus H ρ; exact Subgroup.normal_subgroupOf

/-- The index of `Aut₀⁺(Π)` in `Aut₀(Π)` is either `1` or `2`. -/
theorem index_embeddingAutPlusZeroSub_eq_one_or_two (H : SimpleGraph V) [Zero V]
    (ρ : Equiv.Perm H.Dart) :
    (embeddingAutPlusZeroSub H ρ).index = 1 ∨ (embeddingAutPlusZeroSub H ρ).index = 2 :=
  index_eq_one_or_two_of_mul_notMem _ fun a b ha hb ↦
    (b.1.isEmbeddingIso.resolve_left hb).trans_reversing (a.1.isEmbeddingIso.resolve_left ha)

/-- The subtype `Aut₀⁻(Π)` of orientation-reversing automorphisms fixing `0`. -/
@[expose] def EmbeddingAutMinusZero (H : SimpleGraph V) [Zero V] (ρ : Equiv.Perm H.Dart) :
    Type _ :=
  {σ : EmbeddingAut H ρ // σ 0 = 0 ∧ IsReversingEmbeddingIso ρ ρ σ.toIso}

/-- Definitional unfolding of `EmbeddingAutMinusZero`. -/
lemma embeddingAutMinusZero_def (H : SimpleGraph V) [Zero V] (ρ : Equiv.Perm H.Dart) :
    EmbeddingAutMinusZero H ρ =
      {σ : EmbeddingAut H ρ // σ 0 = 0 ∧ IsReversingEmbeddingIso ρ ρ σ.toIso} := rfl

/-- If `Aut₀⁻(Π)` is empty, then `Aut₀(Π) = Aut₀⁺(Π)`. -/
theorem embeddingAutZero_eq_embeddingAutPlusZero_of_isEmpty [Zero V] {ρ : Equiv.Perm H.Dart}
    (hempty : IsEmpty (EmbeddingAutMinusZero H ρ)) :
    embeddingAutZero H ρ = embeddingAutPlusZero H ρ := by
  ext σ; simp only [mem_embeddingAutZero_iff, mem_embeddingAutPlusZero_iff]
  exact ⟨fun h0 ↦ ⟨σ.isEmbeddingIso.elim id (fun hr ↦ False.elim (hempty.false ⟨σ, h0, hr⟩)), h0⟩,
    fun h ↦ h.2⟩

/-- If `Aut₀⁻(Π)` is empty, `Aut₀⁺(Π)` is isomorphic to `Aut₀(Π)`. -/
@[expose] def embeddingAutPlusZeroEquivZero [Zero V] {ρ : Equiv.Perm H.Dart}
    (hempty : IsEmpty (EmbeddingAutMinusZero H ρ)) :
    embeddingAutPlusZero H ρ ≃* embeddingAutZero H ρ :=
  MulEquiv.subgroupCongr (embeddingAutZero_eq_embeddingAutPlusZero_of_isEmpty hempty).symm

/-- Applying `embeddingAutPlusZeroEquivZero` preserves the underlying automorphism. -/
@[simp] lemma embeddingAutPlusZeroEquivZero_apply [Zero V] {ρ : Equiv.Perm H.Dart}
    (hempty : IsEmpty (EmbeddingAutMinusZero H ρ)) (σ : embeddingAutPlusZero H ρ) :
    (embeddingAutPlusZeroEquivZero hempty σ).1 = σ.1 := rfl

end EmbeddingIsomorphisms

/-! ### 3. Translations, orbit-stabilizer counting, and Archdeacon biembeddings -/

section TranslationsAndBiemb

variable {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : HeffterArray.PartiallyFilledArray m n G}

/-- Translation `x ↦ x + g` as an orientation-preserving automorphism of an Archdeacon embedding. -/
@[expose] def translationAut (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) (g : G) :
    EmbeddingAut (⊤ : SimpleGraph G) (HeffterArray.archdeaconRot hA ωr ωc) where
  toIso := HeffterArray.translationGraphIso g
  isEmbeddingIso := Or.inl (HeffterArray.translationGraphIso_comm_archdeaconRot hA ωr ωc g)

/-- Vertex action of `translationAut`. -/
@[simp] lemma translationAut_apply (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) (g x : G) :
    translationAut hA ωr ωc g x = x + g :=
  HeffterArray.translationGraphIso_apply g x

/-- Every translation belongs to `Aut⁺(Π)`. -/
theorem translationAut_mem_plus (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) (g : G) :
    translationAut hA ωr ωc g ∈
      embeddingAutPlus (⊤ : SimpleGraph G) (HeffterArray.archdeaconRot hA ωr ωc) :=
  HeffterArray.translationGraphIso_comm_archdeaconRot hA ωr ωc g

/-- The translation homomorphism `Multiplicative G →* Aut(Π)`. -/
@[expose] def translationAutHom (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) :
    Multiplicative G →*
      EmbeddingAut (⊤ : SimpleGraph G) (HeffterArray.archdeaconRot hA ωr ωc) where
  toFun g := translationAut hA ωr ωc (Multiplicative.toAdd g)
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp [add_left_comm, add_comm]

/-- Evaluation of `translationAutHom`. -/
@[simp] lemma translationAutHom_apply (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) (g : Multiplicative G) :
    translationAutHom hA ωr ωc g = translationAut hA ωr ωc (Multiplicative.toAdd g) := rfl

/-- `translationAutHom` is injective. -/
theorem translationAutHom_injective (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) :
    Function.Injective (translationAutHom hA ωr ωc) := fun _ _ hEq ↦ by
  have h0 := congrArg (fun σ ↦ σ 0) hEq
  simp only [translationAutHom_apply, translationAut_apply, zero_add] at h0
  exact Multiplicative.toAdd.injective h0

/-- The translation family acts sharply transitively on `G`. -/
theorem translationAut_sharplyTransitive (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) :
    ∀ x y : G, ∃! g : G, translationAut hA ωr ωc g x = y :=
  HeffterArray.translationGraphIso_sharplyTransitive

/-- Explicit bijection `V × Aut₀(Π) ≃ Aut(Π)` under a vertex-transitive section `τ`. -/
def embeddingAutEquivProdZero {V : Type*} [Zero V] {H : SimpleGraph V} {ρ : Equiv.Perm H.Dart}
    (τ : V → EmbeddingAut H ρ) (hτ : ∀ v : V, τ v 0 = v) :
    V × embeddingAutZero H ρ ≃ EmbeddingAut H ρ where
  toFun p := τ p.1 * p.2.1
  invFun σ := (σ 0, ⟨(τ (σ 0))⁻¹ * σ, by
    rw [mem_embeddingAutZero_iff, EmbeddingAut.mul_apply, EmbeddingAut.inv_apply]
    exact (τ (σ 0)).toIso.injective (by simp [hτ])⟩)
  left_inv p := by
    have hp0 : (τ p.1 * p.2.1) 0 = p.1 := by simp [hτ, mem_embeddingAutZero_iff.mp p.2.2]
    exact Prod.ext hp0 (Subtype.ext (by simp [hp0]))
  right_inv σ := by simp

/-- Orbit-stabilizer cardinality formula `|Aut(Π)| = |V| * |Aut₀(Π)|`. -/
theorem card_embeddingAut_eq_card_mul_card_zero {V : Type*} [Fintype V] [Zero V]
    {H : SimpleGraph V} {ρ : Equiv.Perm H.Dart}
    (τ : V → EmbeddingAut H ρ) (hτ : ∀ v : V, τ v 0 = v) :
    Nat.card (EmbeddingAut H ρ) = Fintype.card V * Nat.card (embeddingAutZero H ρ) := by
  rw [← Nat.card_congr (embeddingAutEquivProdZero τ hτ), Nat.card_prod, Nat.card_eq_fintype_card]

/-- Cardinality decomposition `|Aut(Π)| = |G| * |Aut₀(Π)|` for an Archdeacon embedding. -/
theorem card_embeddingAut_archdeaconRot_eq (hA : HeffterArray.IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (HeffterArray.entrySet A)) :
    Nat.card (EmbeddingAut (⊤ : SimpleGraph G) (HeffterArray.archdeaconRot hA ωr ωc)) =
      Fintype.card G *
        Nat.card (embeddingAutZero (⊤ : SimpleGraph G) (HeffterArray.archdeaconRot hA ωr ωc)) :=
  card_embeddingAut_eq_card_mul_card_zero (translationAut hA ωr ωc) (fun _ ↦ by simp)

/-- Archdeacon's biembedding theorem (`HeffterBiemb`): `archdeaconRot` is a rotation of `K_{2nk+1}`
whose edges lie on `h`- and `k`-faces, with `G` acting sharply transitively in `Aut⁺(Π)`. -/
theorem heffterBiemb (hA : HeffterArray.IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, HeffterArray.SetOrdering (HeffterArray.rowEntrySet A i))
    (ωC : ∀ j : Fin n, HeffterArray.SetOrdering (HeffterArray.colEntrySet A j))
    (hcompat : HeffterArray.IsCompatibleOrdering
      (HeffterArray.rowPerm hA.1 ωR) (HeffterArray.colPerm hA.1 ωC)) :
    let ωr := HeffterArray.rowPerm hA.1 ωR
    let ωc := HeffterArray.colPerm hA.1 ωC
    let ρ := HeffterArray.archdeaconRot hA.1 ωr ωc
    (⊤ : SimpleGraph G).IsGraphRotation ρ ∧ Fintype.card G = 2 * n * k + 1 ∧
      HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ h k ∧
      (∀ g : G, translationAut hA.1 ωr ωc g ∈ embeddingAutPlus (⊤ : SimpleGraph G) ρ) ∧
      (∀ x y : G, ∃! g : G, translationAut hA.1 ωr ωc g x = y) :=
  ⟨HeffterArray.isGraphRotation_archdeaconRot hA.1 hcompat, hA.1.card_group_eq,
    fun d ↦ HeffterArray.exists_faceDegree_eq_h_and_k hA ωR ωC d.adj,
    fun g ↦ translationAut_mem_plus hA.1 _ _ g, translationAut_sharplyTransitive hA.1 _ _⟩

/-- Archdeacon's simple-cycle biembedding theorem when `ωR` and `ωC` are additionally simple. -/
theorem heffterBiemb_simple (hA : HeffterArray.IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, HeffterArray.SetOrdering (HeffterArray.rowEntrySet A i))
    (ωC : ∀ j : Fin n, HeffterArray.SetOrdering (HeffterArray.colEntrySet A j))
    (hcompat : HeffterArray.IsCompatibleOrdering
      (HeffterArray.rowPerm hA.1 ωR) (HeffterArray.colPerm hA.1 ωC))
    (hR : ∀ i : Fin m, HeffterArray.IsSimpleOrdering (ωR i))
    (hC : ∀ j : Fin n, HeffterArray.IsSimpleOrdering (ωC j)) :
    let ωr := HeffterArray.rowPerm hA.1 ωR
    let ωc := HeffterArray.colPerm hA.1 ωC
    let ρ := HeffterArray.archdeaconRot hA.1 ωr ωc
    let hρ := HeffterArray.isGraphRotation_archdeaconRot hA.1 hcompat
    (⊤ : SimpleGraph G).IsGraphRotation ρ ∧ Fintype.card G = 2 * n * k + 1 ∧
      (∀ d : (⊤ : SimpleGraph G).Dart,
        (HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d).IsCycle ∧
          (((HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d).length = h ∧
            (HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d.symm).length = k) ∨
          ((HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d).length = k ∧
            (HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d.symm).length = h))) ∧
      (∀ g : G, translationAut hA.1 ωr ωc g ∈ embeddingAutPlus (⊤ : SimpleGraph G) ρ) ∧
      (∀ x y : G, ∃! g : G, translationAut hA.1 ωr ωc g x = y) := by
  intro ωr ωc ρ hρ
  refine ⟨hρ, hA.1.card_group_eq, fun d ↦ ?_,
    fun g ↦ translationAut_mem_plus hA.1 _ _ g, translationAut_sharplyTransitive hA.1 _ _⟩
  refine ⟨HeffterArray.isCycle_faceBoundaryWalk_archdeaconRot hA ωR ωC hcompat hR hC d, ?_⟩
  rw [HeffterArray.length_faceBoundaryWalk, HeffterArray.length_faceBoundaryWalk]
  exact HeffterArray.exists_faceDegree_eq_h_and_k hA ωR ωC d.adj

end TranslationsAndBiemb

/-! ### 4. Local rotation at `0` and dihedral/cyclic actions (`rem:group`) -/

section LocalActionAndRemGroup

/-- Local rotation on `G \ {0}` induced by a graph rotation `ρ` of `(⊤ : SimpleGraph G)` at `0`. -/
@[expose] def localRotAtZero {G : Type*} [Zero G] {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart}
    (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ) : Equiv.Perm {x : G // x ≠ 0} where
  toFun x := ⟨(ρ ⟨(0, x.1), x.2.symm⟩).snd,
    (hρ.fst_apply ⟨(0, x.1), x.2.symm⟩ ▸ (ρ ⟨(0, x.1), x.2.symm⟩).adj).symm⟩
  invFun x := ⟨(ρ⁻¹ ⟨(0, x.1), x.2.symm⟩).snd,
    (hρ.fst_inv_apply ⟨(0, x.1), x.2.symm⟩ ▸ (ρ⁻¹ ⟨(0, x.1), x.2.symm⟩).adj).symm⟩
  left_inv x := Subtype.ext <| by
    have h1 : (⟨(0, (ρ ⟨(0, x.1), x.2.symm⟩).snd),
        hρ.fst_apply ⟨(0, x.1), x.2.symm⟩ ▸ (ρ ⟨(0, x.1), x.2.symm⟩).adj⟩ :
        (⊤ : SimpleGraph G).Dart) = ρ ⟨(0, x.1), x.2.symm⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (hρ.fst_apply ⟨(0, x.1), x.2.symm⟩).symm rfl)
    change (ρ⁻¹ _).snd = x.1; rw [h1, perm_inv_apply]
  right_inv x := Subtype.ext <| by
    have h1 : (⟨(0, (ρ⁻¹ ⟨(0, x.1), x.2.symm⟩).snd),
        hρ.fst_inv_apply ⟨(0, x.1), x.2.symm⟩ ▸ (ρ⁻¹ ⟨(0, x.1), x.2.symm⟩).adj⟩ :
        (⊤ : SimpleGraph G).Dart) = ρ⁻¹ ⟨(0, x.1), x.2.symm⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (hρ.fst_inv_apply ⟨(0, x.1), x.2.symm⟩).symm rfl)
    change (ρ _).snd = x.1; rw [h1, perm_apply_inv]

/-- Applying `localRotAtZero` gives the second endpoint of `ρ (0, x)`. -/
@[simp] lemma coe_localRotAtZero {G : Type*} [Zero G] {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart}
    (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ) (x : {y : G // y ≠ 0}) :
    (localRotAtZero hρ x).1 = (ρ ⟨(0, x.1), x.2.symm⟩).snd := rfl

/-- Applying `(localRotAtZero hρ)⁻¹` gives the second endpoint of `ρ⁻¹ (0, x)`. -/
lemma coe_localRotAtZero_symm {G : Type*} [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    (x : {y : G // y ≠ 0}) :
    ((localRotAtZero hρ)⁻¹ x).1 = (ρ⁻¹ ⟨(0, x.1), x.2.symm⟩).snd := rfl

private def dartAtZero {G : Type*} [Zero G] (x : {y : G // y ≠ 0}) :
    (⊤ : SimpleGraph G).Dart := ⟨(0, x.1), x.2.symm⟩

private lemma dartAtZero_localRotAtZero_zpow {G : Type*} [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    (x : {y : G // y ≠ 0}) (k : ℤ) :
    dartAtZero ((localRotAtZero hρ ^ k) x) = (ρ ^ k) (dartAtZero x) := by
  have h1 : ∀ y : {z : G // z ≠ 0}, dartAtZero (localRotAtZero hρ y) = ρ (dartAtZero y) :=
    fun y ↦ SimpleGraph.Dart.ext _ _ (Prod.ext (hρ.fst_apply (dartAtZero y)).symm rfl)
  have h2 : ∀ y : {z : G // z ≠ 0}, dartAtZero ((localRotAtZero hρ)⁻¹ y) = ρ⁻¹ (dartAtZero y) :=
    fun y ↦ SimpleGraph.Dart.ext _ _ (Prod.ext (hρ.fst_inv_apply (dartAtZero y)).symm rfl)
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, zpow_one_add,
      Equiv.Perm.mul_apply, h1, ih]
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply, h2, ih]

/-- `localRotAtZero hρ` is a single cycle on `G \ {0}`. -/
theorem isSingleCycle_localRotAtZero {G : Type*} [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ) :
    HeffterArray.IsSingleCycle (localRotAtZero hρ) := fun a b ↦ by
  obtain ⟨k, hk⟩ := ((SimpleGraph.isGraphRotation_iff (H := (⊤ : SimpleGraph G)) ρ).mp hρ
    (dartAtZero a) (dartAtZero b)).mpr rfl
  refine ⟨k, Subtype.ext ?_⟩
  have h1 := congrArg (fun d : (⊤ : SimpleGraph G).Dart ↦ d.snd)
    (dartAtZero_localRotAtZero_zpow hρ a k)
  rw [hk] at h1; exact h1

/-- For an Archdeacon embedding, `localRotAtZero` equals `HeffterArray.archdeaconLocalRot`. -/
lemma localRotAtZero_archdeaconRot {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : HeffterArray.PartiallyFilledArray m n G}
    (hA : HeffterArray.IsQuasiHeffterArray A h k)
    {ωr ωc : Equiv.Perm (HeffterArray.entrySet A)}
    (hcompat : HeffterArray.IsCompatibleOrdering ωr ωc) :
    localRotAtZero (HeffterArray.isGraphRotation_archdeaconRot hA hcompat) =
      HeffterArray.archdeaconLocalRot hA ωr ωc := by
  ext x; simp [coe_localRotAtZero, HeffterArray.archdeaconRot_snd]

private lemma card_neZero_eq {G : Type*} [Fintype G] [DecidableEq G] [Zero G] {N : ℕ}
    (hcard : Fintype.card G = N + 1) : Fintype.card {x : G // x ≠ 0} = N := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega

private lemma localRotAtZero_pow_card {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} (hcard : Fintype.card G = N + 1) : localRotAtZero hρ ^ N = 1 := by
  classical
  ext x
  have hper : Function.minimalPeriod (localRotAtZero hρ) x = N := by
    rw [(isSingleCycle_localRotAtZero hρ).minimalPeriod_eq_card x, card_neZero_eq hcard]
  simpa [Equiv.Perm.coe_pow, hper] using congrArg Subtype.val
    (Function.iterate_minimalPeriod (f := ⇑(localRotAtZero hρ)) (x := x))

/-- The bijection `ZMod N ≃ {x : G // x ≠ 0}` sending `j ↦ (ρ₀ ^ j.val) x₀`. -/
noncomputable def localRotOrbitEquiv {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) :
    ZMod N ≃ {x : G // x ≠ 0} := by
  classical
  refine Equiv.ofBijective (fun j : ZMod N ↦ (localRotAtZero hρ ^ j.val) x₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [ZMod.card, card_neZero_eq hcard]⟩)
  intro i j hij
  have hper : Function.minimalPeriod (localRotAtZero hρ) x₀ = N := by
    rw [(isSingleCycle_localRotAtZero hρ).minimalPeriod_eq_card x₀, card_neZero_eq hcard]
  have hi : i.val < Function.minimalPeriod (localRotAtZero hρ) x₀ := hper.symm ▸ i.val_lt
  have hj : j.val < Function.minimalPeriod (localRotAtZero hρ) x₀ := hper.symm ▸ j.val_lt
  exact ZMod.val_injective N (Function.iterate_injOn_Iio_minimalPeriod hi hj
    (by simpa [Equiv.Perm.coe_pow] using hij))

/-- Evaluation of `localRotOrbitEquiv`. -/
@[simp] lemma localRotOrbitEquiv_apply {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) (j : ZMod N) :
    localRotOrbitEquiv hρ hcard x₀ j = (localRotAtZero hρ ^ j.val) x₀ := by
  simp [localRotOrbitEquiv]

/-- `localRotOrbitEquiv` maps `0` to `x₀`. -/
lemma localRotOrbitEquiv_zero {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) :
    localRotOrbitEquiv hρ hcard x₀ 0 = x₀ := by simp

private lemma localRotAtZero_pow_val_add {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (i j : ZMod N) :
    localRotAtZero hρ ^ (i + j).val = localRotAtZero hρ ^ i.val * localRotAtZero hρ ^ j.val := by
  rw [ZMod.val_add]
  have hmod : ∀ r : ℕ, localRotAtZero hρ ^ (r % N) = localRotAtZero hρ ^ r := fun r ↦ by
    conv_rhs => rw [← Nat.div_add_mod r N]
    rw [pow_add, pow_mul, localRotAtZero_pow_card hρ hcard, one_pow, one_mul]
  rw [hmod, pow_add]

/-- `localRotAtZero` acts on `localRotOrbitEquiv` by adding `1` modulo `N`. -/
lemma localRotAtZero_localRotOrbitEquiv {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) (j : ZMod N) :
    localRotAtZero hρ (localRotOrbitEquiv hρ hcard x₀ j) =
      localRotOrbitEquiv hρ hcard x₀ (j + 1) := by
  simp only [localRotOrbitEquiv_apply]
  rw [← Equiv.Perm.mul_apply, ← pow_succ', localRotAtZero_pow_val_add hρ hcard, ← pow_add]
  by_cases hN1 : N = 1
  · subst hN1
    have h1 : localRotAtZero hρ = 1 := by simpa using localRotAtZero_pow_card hρ hcard
    simp [h1]
  · have : Fact (1 < N) := ⟨by have := NeZero.pos N; omega⟩
    rw [ZMod.val_one]

private def restrictToNeZero {G : Type*} [Zero G] {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart}
    (σ : embeddingAutZero (⊤ : SimpleGraph G) ρ) : Equiv.Perm {x : G // x ≠ 0} where
  toFun x := ⟨σ.1 x.1, fun h0 ↦ x.2 (σ.1.toIso.injective (h0.trans σ.2.symm))⟩
  invFun x := ⟨σ.1⁻¹ x.1, fun h0 ↦ x.2 (σ.1⁻¹.toIso.injective (h0.trans (inv_mem σ.2).symm))⟩
  left_inv x := Subtype.ext (σ.1.toIso.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.1.toIso.apply_symm_apply x.1)

private lemma restrictToNeZero_preserving_formula {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0})
    (σ : embeddingAutZero (⊤ : SimpleGraph G) ρ)
    (hp : IsPreservingEmbeddingIso ρ ρ σ.1.toIso) (j : ZMod N) :
    restrictToNeZero σ (localRotOrbitEquiv hρ hcard x₀ j) =
      localRotOrbitEquiv hρ hcard x₀
        (j + (localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero σ x₀)) := by
  set ℓ := (localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero σ x₀)
  have hcomm : ∀ x : {y : G // y ≠ 0},
      restrictToNeZero σ (localRotAtZero hρ x) = localRotAtZero hρ (restrictToNeZero σ x) :=
    fun x ↦ Subtype.ext <| by
      have hd : σ.1.toIso.toHom.mapDart (dartAtZero x) = dartAtZero (restrictToNeZero σ x) :=
        SimpleGraph.Dart.ext _ _ (Prod.ext σ.2 rfl)
      have h1 := congrArg (fun d : (⊤ : SimpleGraph G).Dart ↦ d.snd) (hp (dartAtZero x))
      rw [hd] at h1; exact h1
  have hpow : ∀ t : ℕ, restrictToNeZero σ ((localRotAtZero hρ ^ t) x₀) =
      (localRotAtZero hρ ^ t) (restrictToNeZero σ x₀) := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, hcomm, ih, Equiv.Perm.mul_apply]
  have hℓ : restrictToNeZero σ x₀ = (localRotAtZero hρ ^ ℓ.val) x₀ := by
    rw [← localRotOrbitEquiv_apply hρ hcard x₀, Equiv.apply_symm_apply]
  simp only [localRotOrbitEquiv_apply]
  rw [hpow j.val, hℓ, ← Equiv.Perm.mul_apply, ← localRotAtZero_pow_val_add hρ hcard]

private lemma restrictToNeZero_reversing_formula {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0})
    (σ : embeddingAutZero (⊤ : SimpleGraph G) ρ)
    (hr : IsReversingEmbeddingIso ρ ρ σ.1.toIso) (j : ZMod N) :
    restrictToNeZero σ (localRotOrbitEquiv hρ hcard x₀ j) =
      localRotOrbitEquiv hρ hcard x₀
        ((localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero σ x₀) - j) := by
  set ℓ := (localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero σ x₀)
  have hanti : ∀ x : {y : G // y ≠ 0},
      restrictToNeZero σ (localRotAtZero hρ x) = (localRotAtZero hρ)⁻¹ (restrictToNeZero σ x) :=
    fun x ↦ Subtype.ext <| by
      have hd : σ.1.toIso.toHom.mapDart (dartAtZero x) = dartAtZero (restrictToNeZero σ x) :=
        SimpleGraph.Dart.ext _ _ (Prod.ext σ.2 rfl)
      have h1 := congrArg (fun d : (⊤ : SimpleGraph G).Dart ↦ d.snd) (hr (dartAtZero x))
      rw [hd] at h1
      change σ.1 (localRotAtZero hρ x).1 = ((localRotAtZero hρ)⁻¹ (restrictToNeZero σ x)).1
      rw [coe_localRotAtZero, coe_localRotAtZero_symm]; exact h1
  have hpow : ∀ t : ℕ, restrictToNeZero σ ((localRotAtZero hρ ^ t) x₀) =
      ((localRotAtZero hρ ^ t)⁻¹) (restrictToNeZero σ x₀) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hanti, ih, ← Equiv.Perm.mul_apply, ← mul_inv_rev,
        ← pow_succ, pow_succ']
  have hsub : localRotAtZero hρ ^ (ℓ - j).val =
      (localRotAtZero hρ ^ j.val)⁻¹ * localRotAtZero hρ ^ ℓ.val := by
    apply eq_inv_mul_of_mul_eq; rw [← localRotAtZero_pow_val_add hρ hcard, add_sub_cancel]
  have hℓ : restrictToNeZero σ x₀ = (localRotAtZero hρ ^ ℓ.val) x₀ := by
    rw [← localRotOrbitEquiv_apply hρ hcard x₀, Equiv.apply_symm_apply]
  simp only [localRotOrbitEquiv_apply]
  rw [hpow j.val, hℓ, ← Equiv.Perm.mul_apply, ← hsub]

/-- Every `σ ∈ Aut₀⁺(Π)` acts on `G \ {0}` as `(localRotAtZero hρ) ^ ℓ.val` (`rem:group`). -/
theorem embeddingAutPlusZero_eq_pow_localRot {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0})
    (σ : embeddingAutPlusZero (⊤ : SimpleGraph G) ρ) :
    ∃ ℓ : ZMod N, ∀ x : {y : G // y ≠ 0},
      σ.1 x.1 = ((localRotAtZero hρ ^ ℓ.val) x).1 := by
  have hσ := mem_embeddingAutPlusZero_iff.mp σ.2
  let σ₀ : embeddingAutZero (⊤ : SimpleGraph G) ρ := ⟨σ.1, hσ.2⟩
  refine ⟨(localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero σ₀ x₀), fun x ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (localRotOrbitEquiv hρ hcard x₀).surjective x
  have h1 := congrArg Subtype.val (restrictToNeZero_preserving_formula hρ hcard x₀ σ₀ hσ.1 j)
  rw [add_comm] at h1
  simpa [restrictToNeZero, σ₀, localRotOrbitEquiv_apply, localRotAtZero_pow_val_add hρ hcard,
    Equiv.Perm.mul_apply] using h1

/-- Every `σ ∈ Aut₀⁻(Π)` acts on the `ρ₀`-orbit `(x_j)` by `σ(x_j) = x_{ℓ - j}` (`rem:group`). -/
theorem embeddingAutMinusZero_apply_orbit {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0})
    (σ : EmbeddingAutMinusZero (⊤ : SimpleGraph G) ρ) :
    ∃ ℓ : ZMod N, ∀ j : ZMod N,
      σ.1 (localRotOrbitEquiv hρ hcard x₀ j).1 = (localRotOrbitEquiv hρ hcard x₀ (ℓ - j)).1 :=
  ⟨(localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero ⟨σ.1, σ.2.1⟩ x₀), fun j ↦
    congrArg Subtype.val (restrictToNeZero_reversing_formula hρ hcard x₀ ⟨σ.1, σ.2.1⟩ σ.2.2 j)⟩

/-- Faithful homomorphism `Aut₀⁺(Π) →* Multiplicative (ZMod N)` (`rem:group`). -/
noncomputable def embeddingAutPlusZeroHomZMod {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) :
    embeddingAutPlusZero (⊤ : SimpleGraph G) ρ →* Multiplicative (ZMod N) where
  toFun σ := Multiplicative.ofAdd
    ((localRotOrbitEquiv hρ hcard x₀).symm
      (restrictToNeZero ⟨σ.1, (mem_embeddingAutPlusZero_iff.mp σ.2).2⟩ x₀))
  map_one' := by
    have h0 : (localRotOrbitEquiv hρ hcard x₀).symm x₀ = 0 :=
      (Equiv.symm_apply_eq _).mpr (localRotOrbitEquiv_zero _ _ _).symm
    change Multiplicative.ofAdd ((localRotOrbitEquiv hρ hcard x₀).symm x₀) = 1; rw [h0]; rfl
  map_mul' σ₁ σ₂ := by
    have h₁ := mem_embeddingAutPlusZero_iff.mp σ₁.2
    have h₂ := mem_embeddingAutPlusZero_iff.mp σ₂.2
    apply Multiplicative.toAdd.injective; simp only [toAdd_mul, toAdd_ofAdd]
    apply (localRotOrbitEquiv hρ hcard x₀).injective; rw [Equiv.apply_symm_apply]
    set ℓ₂ := (localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero ⟨σ₂.1, h₂.2⟩ x₀)
    have h2 : restrictToNeZero ⟨σ₂.1, h₂.2⟩ x₀ = localRotOrbitEquiv hρ hcard x₀ ℓ₂ :=
      ((localRotOrbitEquiv hρ hcard x₀).apply_symm_apply _).symm
    change restrictToNeZero ⟨σ₁.1, h₁.2⟩ (restrictToNeZero ⟨σ₂.1, h₂.2⟩ x₀) = _
    rw [h2, restrictToNeZero_preserving_formula hρ hcard x₀ ⟨σ₁.1, h₁.2⟩ h₁.1 ℓ₂, add_comm]

/-- `embeddingAutPlusZeroHomZMod` is injective. -/
theorem embeddingAutPlusZeroHomZMod_injective {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) :
    Function.Injective (embeddingAutPlusZeroHomZMod hρ hcard x₀) := fun σ₁ σ₂ hEq ↦ by
  have h₁ := mem_embeddingAutPlusZero_iff.mp σ₁.2
  have h₂ := mem_embeddingAutPlusZero_iff.mp σ₂.2
  have hℓ := Multiplicative.ofAdd.injective hEq
  apply Subtype.ext; ext v; by_cases hv : v = 0
  · subst hv; exact h₁.2.trans h₂.2.symm
  · obtain ⟨j, hj⟩ := (localRotOrbitEquiv hρ hcard x₀).surjective ⟨v, hv⟩
    exact congrArg Subtype.val (show restrictToNeZero ⟨σ₁.1, h₁.2⟩ ⟨v, hv⟩ =
      restrictToNeZero ⟨σ₂.1, h₂.2⟩ ⟨v, hv⟩ by
        rw [← hj, restrictToNeZero_preserving_formula hρ hcard x₀ ⟨σ₁.1, h₁.2⟩ h₁.1 j,
          restrictToNeZero_preserving_formula hρ hcard x₀ ⟨σ₂.1, h₂.2⟩ h₂.1 j, hℓ])

/-- Faithful homomorphism `Aut₀(Π) →* DihedralGroup N` (`rem:group`). -/
noncomputable def embeddingAutZeroHomDihedral {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) :
    embeddingAutZero (⊤ : SimpleGraph G) ρ →* DihedralGroup N where
  toFun σ :=
    let ℓ := (localRotOrbitEquiv hρ hcard x₀).symm (restrictToNeZero σ x₀)
    by classical
       exact if IsPreservingEmbeddingIso ρ ρ σ.1.toIso then DihedralGroup.r ℓ
         else DihedralGroup.sr (-ℓ)
  map_one' := by
    classical
    change (if IsPreservingEmbeddingIso ρ ρ (1 : EmbeddingAut (⊤ : SimpleGraph G) ρ).toIso then _
      else _) = DihedralGroup.r 0
    rw [EmbeddingAut.toIso_one,
      ite_eq_left_iff.mpr fun h ↦ absurd (isPreservingEmbeddingIso_refl ρ) h]
    have h0 : restrictToNeZero (1 : embeddingAutZero (⊤ : SimpleGraph G) ρ) x₀ =
        localRotOrbitEquiv hρ hcard x₀ 0 := by ext; simp [restrictToNeZero]
    rw [h0, Equiv.symm_apply_apply]
  map_mul' σ₁ σ₂ := by
    classical
    let E := localRotOrbitEquiv hρ hcard x₀
    set ℓ₁ := E.symm (restrictToNeZero σ₁ x₀); set ℓ₂ := E.symm (restrictToNeZero σ₂ x₀)
    have h2 : restrictToNeZero σ₂ x₀ = E ℓ₂ := (E.apply_symm_apply _).symm
    have hcomp : restrictToNeZero (σ₁ * σ₂) x₀ = restrictToNeZero σ₁ (restrictToNeZero σ₂ x₀) := rfl
    change (if IsPreservingEmbeddingIso ρ ρ (σ₁ * σ₂).1.toIso then _ else _) =
      (if IsPreservingEmbeddingIso ρ ρ σ₁.1.toIso then _ else _) *
      (if IsPreservingEmbeddingIso ρ ρ σ₂.1.toIso then _ else _)
    by_cases h₁ : IsPreservingEmbeddingIso ρ ρ σ₁.1.toIso <;>
      by_cases h₂ : IsPreservingEmbeddingIso ρ ρ σ₂.1.toIso
    · have h12 : IsPreservingEmbeddingIso ρ ρ (σ₁ * σ₂).1.toIso := h₂.trans h₁
      have hℓ : E.symm (restrictToNeZero (σ₁ * σ₂) x₀) = ℓ₁ + ℓ₂ := E.injective (by
        rw [E.apply_symm_apply, hcomp, h2,
          restrictToNeZero_preserving_formula hρ hcard x₀ σ₁ h₁ ℓ₂, add_comm])
      split_ifs; rw [hℓ, DihedralGroup.r_mul_r]
    · have h12 : ¬ IsPreservingEmbeddingIso ρ ρ (σ₁ * σ₂).1.toIso := fun hp ↦ h₂ (by
        have : (σ₁⁻¹ * (σ₁ * σ₂)).1.toIso = σ₂.1.toIso := by simp
        rw [← this]; exact hp.trans h₁.symm)
      have hℓ : E.symm (restrictToNeZero (σ₁ * σ₂) x₀) = ℓ₂ + ℓ₁ := E.injective (by
        rw [E.apply_symm_apply, hcomp, h2,
          restrictToNeZero_preserving_formula hρ hcard x₀ σ₁ h₁ ℓ₂])
      split_ifs; rw [hℓ, DihedralGroup.r_mul_sr]; congr 1; ring
    · have hr₁ := σ₁.1.isEmbeddingIso.resolve_left h₁
      have h12 : ¬ IsPreservingEmbeddingIso ρ ρ (σ₁ * σ₂).1.toIso := fun hp ↦ h₁ (by
        have : ((σ₁ * σ₂) * σ₂⁻¹).1.toIso = σ₁.1.toIso := by simp
        rw [← this]; exact h₂.symm.trans hp)
      have hℓ : E.symm (restrictToNeZero (σ₁ * σ₂) x₀) = ℓ₁ - ℓ₂ := E.injective (by
        rw [E.apply_symm_apply, hcomp, h2,
          restrictToNeZero_reversing_formula hρ hcard x₀ σ₁ hr₁ ℓ₂])
      split_ifs; rw [hℓ, DihedralGroup.sr_mul_r]; congr 1; ring
    · have hr₁ := σ₁.1.isEmbeddingIso.resolve_left h₁
      have h12 : IsPreservingEmbeddingIso ρ ρ (σ₁ * σ₂).1.toIso :=
        (σ₂.1.isEmbeddingIso.resolve_left h₂).trans_reversing hr₁
      have hℓ : E.symm (restrictToNeZero (σ₁ * σ₂) x₀) = ℓ₁ - ℓ₂ := E.injective (by
        rw [E.apply_symm_apply, hcomp, h2,
          restrictToNeZero_reversing_formula hρ hcard x₀ σ₁ hr₁ ℓ₂])
      split_ifs; rw [hℓ, DihedralGroup.sr_mul_sr]; congr 1; ring

/-- `embeddingAutZeroHomDihedral` is injective. -/
theorem embeddingAutZeroHomDihedral_injective {G : Type*} [Fintype G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0}) :
    Function.Injective (embeddingAutZeroHomDihedral hρ hcard x₀) := by
  classical
  intro σ₁ σ₂ hEq
  change (if IsPreservingEmbeddingIso ρ ρ σ₁.1.toIso then _ else _) =
    (if IsPreservingEmbeddingIso ρ ρ σ₂.1.toIso then _ else _) at hEq
  by_cases h₁ : IsPreservingEmbeddingIso ρ ρ σ₁.1.toIso <;>
    by_cases h₂ : IsPreservingEmbeddingIso ρ ρ σ₂.1.toIso
  · split_ifs at hEq; have hℓ := DihedralGroup.r.inj hEq
    apply Subtype.ext; ext v; by_cases hv : v = 0
    · subst hv; exact σ₁.2.trans σ₂.2.symm
    · obtain ⟨j, hj⟩ := (localRotOrbitEquiv hρ hcard x₀).surjective ⟨v, hv⟩
      exact congrArg Subtype.val (show restrictToNeZero σ₁ ⟨v, hv⟩ =
        restrictToNeZero σ₂ ⟨v, hv⟩ by
          rw [← hj, restrictToNeZero_preserving_formula hρ hcard x₀ σ₁ h₁ j,
            restrictToNeZero_preserving_formula hρ hcard x₀ σ₂ h₂ j, hℓ])
  · split_ifs at hEq
  · split_ifs at hEq
  · split_ifs at hEq; have hℓ := neg_inj.mp (DihedralGroup.sr.inj hEq)
    have hr₁ := σ₁.1.isEmbeddingIso.resolve_left h₁; have hr₂ := σ₂.1.isEmbeddingIso.resolve_left h₂
    apply Subtype.ext; ext v; by_cases hv : v = 0
    · subst hv; exact σ₁.2.trans σ₂.2.symm
    · obtain ⟨j, hj⟩ := (localRotOrbitEquiv hρ hcard x₀).surjective ⟨v, hv⟩
      exact congrArg Subtype.val (show restrictToNeZero σ₁ ⟨v, hv⟩ =
        restrictToNeZero σ₂ ⟨v, hv⟩ by
          rw [← hj, restrictToNeZero_reversing_formula hρ hcard x₀ σ₁ hr₁ j,
            restrictToNeZero_reversing_formula hρ hcard x₀ σ₂ hr₂ j, hℓ])

end LocalActionAndRemGroup

/-! ### 5. Face action, `lem:fixzero`, `lem:only_plus`, and `uppersize` -/

section FaceActionAndUpperBounds

private lemma minimalPeriod_eq_of_isPeriodicPt_iff {α β : Type*} {g : α → α} {h : β → β}
    {x : α} {y : β} (hper : ∀ k : ℕ, Function.IsPeriodicPt g k x ↔ Function.IsPeriodicPt h k y) :
    Function.minimalPeriod g x = Function.minimalPeriod h y := by
  classical
  have hmem : x ∈ Function.periodicPts g ↔ y ∈ Function.periodicPts h := by
    simp [Function.mem_periodicPts, hper]
  simp only [Function.minimalPeriod]; split_ifs with hx hy hy
  · exact Nat.find_congr' (by simp [hper])
  · exact absurd (hmem.mp hx) hy
  · exact absurd (hmem.mpr hy) hx
  · rfl

private lemma minimalPeriod_eq_of_semiconj_inj {α β : Type*} {f : α → β} {g : α → α} {h : β → β}
    (hf : Function.Injective f) (hsem : ∀ x, f (g x) = h (f x)) (x : α) :
    Function.minimalPeriod g x = Function.minimalPeriod h (f x) :=
  minimalPeriod_eq_of_isPeriodicPt_iff fun k ↦ by
    have hiter : f (g^[k] x) = h^[k] (f x) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsem, ih]
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter] using hf.eq_iff.symm

/-- Orientation-preserving automorphisms preserve face degrees. -/
theorem rotationFaceDegree_mapDart_of_isPreserving {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Equiv.Perm H.Dart} {σ : H ≃g H}
    (hp : IsPreservingEmbeddingIso ρ ρ σ) (d : H.Dart) :
    SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ (σ.toHom.mapDart d)) =
      SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) := by
  rw [SimpleGraph.rotationFaceDegree_eq_minimalPeriod,
    SimpleGraph.rotationFaceDegree_eq_minimalPeriod]
  have hinj : Function.Injective σ.toHom.mapDart := fun _ _ h ↦ by
    have h1 := congrArg σ.symm.toHom.mapDart h; rwa [mapDart_symm_apply, mapDart_symm_apply] at h1
  have hsem : ∀ e : H.Dart, σ.toHom.mapDart (SimpleGraph.rotationFacePerm H ρ e) =
      SimpleGraph.rotationFacePerm H ρ (σ.toHom.mapDart e) := fun e ↦ by
    rw [SimpleGraph.rotationFacePerm_apply, SimpleGraph.rotationFacePerm_apply, hp.mapDart_inv,
      mapDart_symm_dart]
  exact (minimalPeriod_eq_of_semiconj_inj hinj hsem d).symm

private lemma mapDart_rotationFacePerm_of_reversing {V : Type*} {H : SimpleGraph V}
    {ρ : Equiv.Perm H.Dart} {σ : H ≃g H} (hr : IsReversingEmbeddingIso ρ ρ σ) (d : H.Dart) :
    (σ.toHom.mapDart (SimpleGraph.rotationFacePerm H ρ d)).symm =
      (SimpleGraph.rotationFacePerm H ρ)⁻¹ (σ.toHom.mapDart d).symm := by
  have hinv : (SimpleGraph.rotationFacePerm H ρ)⁻¹ (σ.toHom.mapDart d).symm =
      (ρ (σ.toHom.mapDart d).symm).symm := (SimpleGraph.rotationFacePerm H ρ).injective (by
    rw [perm_apply_inv, SimpleGraph.rotationFacePerm_rot_symm])
  rw [hinv, SimpleGraph.rotationFacePerm_apply, hr.mapDart_inv, mapDart_symm_dart]

/-- Orientation-reversing automorphisms map the face of `d` to the face of `(σ d).symm`. -/
theorem rotationFaceDegree_mapDart_symm_of_isReversing {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Equiv.Perm H.Dart} {σ : H ≃g H}
    (hr : IsReversingEmbeddingIso ρ ρ σ) (d : H.Dart) :
    SimpleGraph.rotationFaceDegree H ρ
        (SimpleGraph.rotationFaceOf H ρ (σ.toHom.mapDart d).symm) =
      SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) := by
  rw [SimpleGraph.rotationFaceDegree_eq_minimalPeriod,
    SimpleGraph.rotationFaceDegree_eq_minimalPeriod]
  let f : H.Dart → H.Dart := fun e ↦ (σ.toHom.mapDart e).symm
  have hinj : Function.Injective f := fun _ _ h ↦ by
    have h1 := congrArg SimpleGraph.Dart.symm h; simp only [f, SimpleGraph.Dart.symm_symm] at h1
    have h2 := congrArg σ.symm.toHom.mapDart h1; rwa [mapDart_symm_apply, mapDart_symm_apply] at h2
  have h1 := minimalPeriod_eq_of_semiconj_inj hinj (mapDart_rotationFacePerm_of_reversing hr) d
  have h2 : Function.minimalPeriod (⇑(SimpleGraph.rotationFacePerm H ρ)⁻¹) (f d) =
      Function.minimalPeriod (⇑(SimpleGraph.rotationFacePerm H ρ)) (f d) :=
    minimalPeriod_eq_of_isPeriodicPt_iff fun k ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, inv_pow]
      exact ⟨fun h ↦ by simpa using (congrArg (⇑(SimpleGraph.rotationFacePerm H ρ ^ k)) h).symm,
        fun h ↦ by simpa using (congrArg (⇑(SimpleGraph.rotationFacePerm H ρ ^ k)⁻¹) h).symm⟩
  exact (h1.trans h2).symm

/-- Lemma `lem:fixzero`: when adjacent faces have distinct degrees `m' ≠ n'`, any `σ ∈ Aut₀⁻(Π)`
fixes only `0`. -/
theorem embeddingAutMinusZero_fix_eq_zero {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} {m' n' : ℕ} (hmne : m' ≠ n')
    (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n')
    (σ : EmbeddingAutMinusZero (⊤ : SimpleGraph G) ρ) {x : G} (hfix : σ.1 x = x) :
    x = 0 := by
  by_contra hx
  let d : (⊤ : SimpleGraph G).Dart := ⟨(0, x), Ne.symm hx⟩
  have hd_fix : σ.1.toIso.toHom.mapDart d = d := SimpleGraph.Dart.ext _ _ (Prod.ext σ.2.1 hfix)
  have heq := rotationFaceDegree_mapDart_symm_of_isReversing σ.2.2 d
  rw [hd_fix] at heq
  rcases hdeg d with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hmne (h1.symm.trans (heq.symm.trans h2))
  · exact hmne (h2.symm.trans (heq.trans h1))

private lemma support_faceWalkAux_eq {V : Type*} {H : SimpleGraph V} {ρ : Equiv.Perm H.Dart}
    (hρ : H.IsGraphRotation ρ) (d : H.Dart) (a b : ℕ) :
    (HeffterArray.faceWalkAux H ρ hρ d a b).support =
      (List.range (b + 1)).map fun i ↦ ((SimpleGraph.rotationFacePerm H ρ ^ (a + i)) d).fst := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    change ((SimpleGraph.rotationFacePerm H ρ ^ a) d).fst ::
        ((HeffterArray.faceWalkAux H ρ hρ d (a + 1) b).copy _ _).support = _
    rw [SimpleGraph.Walk.support_copy, ih (a + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, add_zero, List.map_map]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    change ((SimpleGraph.rotationFacePerm H ρ ^ (a + 1 + i)) d).fst =
      ((SimpleGraph.rotationFacePerm H ρ ^ (a + (i + 1))) d).fst
    rw [Nat.add_assoc, Nat.add_comm 1 i]

private lemma faceVertices_injOn_of_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Equiv.Perm H.Dart}
    (hρ : H.IsGraphRotation ρ) {d : H.Dart}
    (hcyc : (HeffterArray.faceBoundaryWalk H ρ hρ d).IsCycle) :
    let L := SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d)
    ∀ i j : ℕ, i < L → j < L →
      ((SimpleGraph.rotationFacePerm H ρ ^ i) d).fst =
        ((SimpleGraph.rotationFacePerm H ρ ^ j) d).fst → i = j := by
  intro L i j hi hj hij
  have hsupp : (HeffterArray.faceBoundaryWalk H ρ hρ d).support =
      (List.range (L + 1)).map fun t ↦ ((SimpleGraph.rotationFacePerm H ρ ^ t) d).fst := by
    change ((HeffterArray.faceWalkAux H ρ hρ d 0 L).copy _ _).support = _
    rw [SimpleGraph.Walk.support_copy, support_faceWalkAux_eq]; simp
  have hper : (SimpleGraph.rotationFacePerm H ρ ^ L) d = d := by
    change (SimpleGraph.rotationFacePerm H ρ ^
      SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d)) d = d
    rw [SimpleGraph.rotationFaceDegree_eq_minimalPeriod, Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have htail : ((List.range L).map
      fun t ↦ ((SimpleGraph.rotationFacePerm H ρ ^ (t + 1)) d).fst).Nodup := by
    have h1 := hcyc.support_nodup
    rw [hsupp, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map] at h1
    simpa [Function.comp_def, Nat.add_comm] using h1
  rw [List.nodup_iff_injective_getElem] at htail
  have hidx : ∀ a b : ℕ, a < L → b < L →
      ((SimpleGraph.rotationFacePerm H ρ ^ (a + 1)) d).fst =
        ((SimpleGraph.rotationFacePerm H ρ ^ (b + 1)) d).fst → a = b := fun a b ha hb hab ↦
    congrArg Fin.val (@htail ⟨a, by simp [ha]⟩ ⟨b, by simp [hb]⟩ (by simpa using hab))
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · exact hi0.trans hj0.symm
  · have := hidx (L - 1) (j - 1) (by omega) (by omega) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L), hper, Nat.sub_add_cancel (by omega : 1 ≤ j)]
      simpa [hi0] using hij); omega
  · have := hidx (i - 1) (L - 1) (by omega) (by omega) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel (by omega : 1 ≤ L), hper]
      simpa [hj0] using hij); omega
  · have := hidx (i - 1) (j - 1) (by omega) (by omega) (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact hij)
    omega

private lemma odd_face_swap_zero_dart {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {N : ℕ} [NeZero N] (hcard : Fintype.card G = N + 1) (x₀ : {x : G // x ≠ 0})
    {m' n' : ℕ} (hmne : m' ≠ n') (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n')
    (σ : EmbeddingAutMinusZero (⊤ : SimpleGraph G) ρ) {ℓ : ZMod N}
    (hσ : ∀ j : ZMod N,
      σ.1 (localRotOrbitEquiv hρ hcard x₀ j).1 = (localRotOrbitEquiv hρ hcard x₀ (ℓ - j)).1)
    {e : (⊤ : SimpleGraph G).Dart} (he_swap : σ.1.toIso.toHom.mapDart e = e.symm)
    (hcyc : (HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ e).IsCycle)
    (hL_odd : Odd (SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
      (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ e))) :
    let L := SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
      (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ e)
    ∃ i : ZMod N, ℓ - i = i + 1 ∧
      SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
        (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ
          (dartAtZero (localRotOrbitEquiv hρ hcard x₀ i))) = L ∧
      (3 < L → (localRotOrbitEquiv hρ hcard x₀ i).1 ≠ e.fst ∧
        (localRotOrbitEquiv hρ hcard x₀ i).1 ≠ e.snd) ∧
      (L = 3 → (localRotOrbitEquiv hρ hcard x₀ i).1 = e.fst) := by
  intro L; set φ := SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) ρ
  have hL3 : 3 ≤ L := by
    have := hcyc.three_le_length; rwa [HeffterArray.length_faceBoundaryWalk] at this
  have hper : (φ ^ L) e = e := by
    change (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) ρ ^
      SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
        (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ e)) e = e
    rw [SimpleGraph.rotationFaceDegree_eq_minimalPeriod, Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hrev_pow : ∀ t : ℕ, (σ.1.toIso.toHom.mapDart ((φ ^ t) e)).symm = (φ⁻¹ ^ t) e := fun t ↦ by
    induction t with
    | zero => simpa using congrArg SimpleGraph.Dart.symm he_swap
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, mapDart_rotationFacePerm_of_reversing σ.2.2, ih,
        pow_succ', Equiv.Perm.mul_apply]
  have hrev_fst : ∀ t ≤ L, σ.1 ((φ ^ t) e).fst = ((φ ^ (L - t + 1)) e).fst := fun t ht ↦ by
    have hinv : (φ⁻¹ ^ t) e = (φ ^ (L - t)) e := (φ ^ t).injective (by
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply,
        ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' ht, hper])
    have h1 := hrev_pow t; rw [hinv] at h1
    have hfst : ((φ ^ (L - t + 1)) e).fst = ((φ ^ (L - t)) e).snd := by
      rw [pow_succ', Equiv.Perm.mul_apply]; exact SimpleGraph.rotationFacePerm_fst hρ _
    simpa [hfst] using congrArg (fun d : (⊤ : SimpleGraph G).Dart ↦ d.snd) h1
  obtain ⟨r, hrL⟩ := hL_odd; have hr1 : 1 ≤ r := by omega
  set d_in := (φ ^ r) e; set d_out := (φ ^ (r + 1)) e
  have hmid_zero : d_out.fst = 0 := embeddingAutMinusZero_fix_eq_zero hmne hdeg σ (by
    have h1 := hrev_fst (r + 1) (by omega); rwa [show L - (r + 1) + 1 = r + 1 by omega] at h1)
  have hd_in_snd : d_in.snd = 0 := by
    have h1 : d_out.fst = d_in.snd := by
      change ((φ ^ (r + 1)) e).fst = ((φ ^ r) e).snd
      rw [pow_succ', Equiv.Perm.mul_apply]; exact SimpleGraph.rotationFacePerm_fst hρ d_in
    exact h1.symm.trans hmid_zero
  let b : {x : G // x ≠ 0} := ⟨d_out.snd, (hmid_zero ▸ d_out.adj).symm⟩
  let a : {x : G // x ≠ 0} := ⟨d_in.fst, hd_in_snd ▸ d_in.adj⟩
  have hd_out_eq : dartAtZero b = d_out := SimpleGraph.Dart.ext _ _ (Prod.ext hmid_zero.symm rfl)
  have hρb : localRotAtZero hρ b = a := Subtype.ext <| by
    rw [coe_localRotAtZero]; change (ρ (dartAtZero b)).snd = d_in.fst; rw [hd_out_eq]
    have h1 : d_out = φ d_in := by
      change (φ ^ (r + 1)) e = φ ((φ ^ r) e); rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h1, SimpleGraph.rotationFacePerm_apply, perm_apply_inv]; rfl
  have hfst2 : ((φ ^ (r + 2)) e).fst = d_out.snd := by
    rw [show r + 2 = (r + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    exact SimpleGraph.rotationFacePerm_fst hρ d_out
  have hσb : σ.1 b.1 = a.1 := by
    have h1 := hrev_fst (r + 2) (by omega); rwa [hfst2, show L - (r + 2) + 1 = r by omega] at h1
  let i := (localRotOrbitEquiv hρ hcard x₀).symm b
  have hi_eq : localRotOrbitEquiv hρ hcard x₀ i = b :=
    (localRotOrbitEquiv hρ hcard x₀).apply_symm_apply b
  have hi1_eq : localRotOrbitEquiv hρ hcard x₀ (i + 1) = a := by
    rw [← localRotAtZero_localRotOrbitEquiv hρ hcard x₀ i, hi_eq, hρb]
  have hℓi : ℓ - i = i + 1 := (localRotOrbitEquiv hρ hcard x₀).injective
    (Subtype.ext (by rw [← hσ i, hi_eq, hσb, hi1_eq]))
  have hdeg_i : SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
      (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ
        (dartAtZero (localRotOrbitEquiv hρ hcard x₀ i))) = L := by
    rw [hi_eq, hd_out_eq]
    have hface : SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ d_out =
        SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ e := by
      rw [SimpleGraph.rotationFaceOf_eq_iff]
      exact ⟨-((r + 1 : ℕ) : ℤ), by
        change (φ ^ (-((r + 1 : ℕ) : ℤ))) ((φ ^ (r + 1)) e) = e
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Equiv.Perm.one_apply]⟩
    rw [hface]
  refine ⟨i, hℓi, hdeg_i, fun hLgt ↦ ?_, fun hL3_eq ↦ ?_⟩
  · have hinj := faceVertices_injOn_of_isCycle hρ hcyc
    have he1 : e.snd = ((φ ^ 1) e).fst := by
      rw [pow_one]; exact (SimpleGraph.rotationFacePerm_fst hρ e).symm
    rw [hi_eq]; change d_out.snd ≠ e.fst ∧ d_out.snd ≠ e.snd; rw [← hfst2]
    exact ⟨fun hEq ↦ by
      have := hinj (r + 2) 0 (by omega) (by omega) (by simpa [φ] using hEq); omega,
      fun hEq ↦ by have := hinj (r + 2) 1 (by omega) (by omega) (hEq.trans he1); omega⟩
  · rw [hi_eq]; change d_out.snd = e.fst; rw [← hfst2, show r + 2 = L by omega, hper]

private lemma isEmpty_embeddingAutMinusZero_aux {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {M m' n' : ℕ} (hM : 0 < M) (hcard : Fintype.card G = 2 * M + 1)
    (hm_odd : Odd m') (hn_odd : Odd n') (hnm : n' < m')
    (hcyc : ∀ d : (⊤ : SimpleGraph G).Dart,
      (HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d).IsCycle)
    (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n') :
    IsEmpty (EmbeddingAutMinusZero (⊤ : SimpleGraph G) ρ) := by
  refine ⟨fun σ ↦ ?_⟩
  have : NeZero (2 * M) := ⟨by omega⟩
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by rw [card_neZero_eq hcard]; omega)
  let x := localRotOrbitEquiv hρ hcard x₀
  let deg : (⊤ : SimpleGraph G).Dart → ℕ := fun d ↦
    SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
      (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ d)
  obtain ⟨ℓ, hσ⟩ := embeddingAutMinusZero_apply_orbit hρ hcard x₀ σ
  have h3n : 3 ≤ n' := by
    rcases hdeg (dartAtZero x₀) with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := (hcyc (dartAtZero x₀).symm).three_le_length
      rwa [HeffterArray.length_faceBoundaryWalk, h2] at this
    · have := (hcyc (dartAtZero x₀)).three_le_length
      rwa [HeffterArray.length_faceBoundaryWalk, h1] at this
  have h5m : 5 ≤ m' := by obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := hn_odd; omega
  have hM2 : 2 ≤ M := by
    have hcard_m : ∀ d : (⊤ : SimpleGraph G).Dart, deg d = m' → m' ≤ Fintype.card G := fun d hd ↦ by
      dsimp only [deg] at hd
      have hinj := faceVertices_injOn_of_isCycle hρ (hcyc d)
      let f : Fin m' → G :=
        fun t ↦ ((SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) ρ ^ t.1) d).fst
      simpa using Fintype.card_le_of_injective f
        (fun a b hab ↦ Fin.ext (hinj a.1 b.1 (by omega) (by omega) hab))
    rcases hdeg (dartAtZero x₀) with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := hcard_m (dartAtZero x₀) h1; omega
    · have := hcard_m (dartAtZero x₀).symm h2; omega
  have hℓ_odd : ℓ.val % 2 = 1 := by
    by_contra heven
    let j : ZMod (2 * M) := ((ℓ.val / 2 : ℕ) : ZMod (2 * M))
    have hjj : ℓ - j = j := by
      rw [sub_eq_iff_eq_add]
      have h2 : j + j = ((2 * (ℓ.val / 2) : ℕ) : ZMod (2 * M)) := by push_cast; ring
      rw [h2, show 2 * (ℓ.val / 2) = ℓ.val by omega, ZMod.natCast_zmod_val]
    exact (x j).2 (embeddingAutMinusZero_fix_eq_zero hnm.ne' hdeg σ (by rw [hσ j, hjj]))
  set q := (ℓ.val - 1) / 2
  let j₀ : ZMod (2 * M) := (q : ZMod (2 * M)); let k₀ : ZMod (2 * M) := ((q + M : ℕ) : ZMod (2 * M))
  have hjk_ne : j₀ ≠ k₀ := fun hEq ↦ by
    have hM0 : (M : ZMod (2 * M)) = 0 := add_left_cancel (by simpa [j₀, k₀] using hEq.symm :
      (q : ZMod (2 * M)) + (M : ZMod (2 * M)) = (q : ZMod (2 * M)) + 0)
    have hval := congrArg ZMod.val hM0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : M < 2 * M), ZMod.val_zero] at hval; omega
  have hj₀_sol : ℓ - j₀ = j₀ + 1 := by
    rw [sub_eq_iff_eq_add]
    have h1 : j₀ + 1 + j₀ = ((2 * q + 1 : ℕ) : ZMod (2 * M)) := by push_cast [j₀]; ring
    rw [h1, show 2 * q + 1 = ℓ.val by omega, ZMod.natCast_zmod_val]
  have hk₀_sol : ℓ - k₀ = k₀ + 1 := by
    rw [sub_eq_iff_eq_add]
    have h1 : k₀ + 1 + k₀ = ((2 * q + 1 + 2 * M : ℕ) : ZMod (2 * M)) := by push_cast [k₀]; ring
    rw [h1, Nat.cast_add, ZMod.natCast_self, add_zero, show 2 * q + 1 = ℓ.val by omega,
      ZMod.natCast_zmod_val]
  have hsol_only : ∀ i : ZMod (2 * M), ℓ - i = i + 1 → i = j₀ ∨ i = k₀ := fun i hi ↦ by
    let t : ZMod (2 * M) := i - j₀
    have ht2 : t + t = 0 := by
      have hi' : ℓ = i + i + 1 := by rw [sub_eq_iff_eq_add] at hi; rw [hi]; ring
      have hj' : ℓ = j₀ + j₀ + 1 := by rw [sub_eq_iff_eq_add] at hj₀_sol; rw [hj₀_sol]; ring
      have h2eq : i + i = j₀ + j₀ := add_right_cancel (hi'.symm.trans hj')
      calc t + t = (i + i) - (j₀ + j₀) := by ring
        _ = 0 := by rw [h2eq, sub_self]
    have hdvd : (2 * M) ∣ 2 * t.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hcast : ((2 * t.val : ℕ) : ZMod (2 * M)) = t + t := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hcast, ht2]
    obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
    have hc_cases : c = 0 ∨ c = 1 := by
      have : M * c < M * 2 := by have := t.val_lt; omega
      have := Nat.lt_of_mul_lt_mul_left this; omega
    rcases hc_cases with rfl | rfl
    · have ht0 : t = 0 := by rw [← ZMod.natCast_zmod_val t, hc, mul_zero, Nat.cast_zero]
      exact Or.inl (sub_eq_zero.mp ht0)
    · have htM : t = (M : ZMod (2 * M)) := by rw [← ZMod.natCast_zmod_val t, hc, mul_one]
      exact Or.inr (by simpa [j₀, k₀] using eq_add_of_sub_eq' htM)
  have h1ne0 : (1 : ZMod (2 * M)) ≠ 0 := fun hEq ↦ by
    have : Fact (1 < 2 * M) := ⟨by omega⟩
    have hval := congrArg ZMod.val hEq; rw [ZMod.val_one, ZMod.val_zero] at hval; omega
  let makeDart : ZMod (2 * M) → (⊤ : SimpleGraph G).Dart := fun i ↦
    ⟨((x i).1, (x (i + 1)).1), fun hEq ↦ h1ne0 (by
      have h := x.injective (Subtype.ext hEq)
      exact (add_left_cancel (by simpa using h : i + 0 = i + 1)).symm)⟩
  have hswap : ∀ i : ZMod (2 * M), ℓ - i = i + 1 →
      σ.1.toIso.toHom.mapDart (makeDart i) = (makeDart i).symm ∧
      σ.1.toIso.toHom.mapDart (makeDart i).symm = makeDart i := fun i hi ↦ by
    have hi1 : ℓ - (i + 1) = i := by rw [sub_eq_iff_eq_add] at hi ⊢; rw [hi]; ring
    have h1 : σ.1.toIso.toHom.mapDart (makeDart i) = (makeDart i).symm := by
      ext
      · exact (hσ i).trans (by rw [hi]; rfl)
      · exact (hσ (i + 1)).trans (by rw [hi1]; rfl)
    exact ⟨h1, by rw [mapDart_symm_dart, h1, SimpleGraph.Dart.symm_symm]⟩
  have hgt_from_j : ∀ L' : ℕ, Odd L' → 3 < L' → ∀ e : (⊤ : SimpleGraph G).Dart,
      σ.1.toIso.toHom.mapDart e = e.symm → deg e = L' →
      e.fst = (x j₀).1 ∨ e.snd = (x j₀).1 → deg (dartAtZero (x k₀)) = L' := by
    intro L' hL'odd hL'gt e he_swap hdeg_e hej₀
    dsimp only [deg] at hdeg_e ⊢
    obtain ⟨i, hi_sol, hdeg_i, hgt, _⟩ := odd_face_swap_zero_dart hρ hcard x₀ hnm.ne' hdeg σ hσ
      he_swap (hcyc e) (hdeg_e.symm ▸ hL'odd)
    have hne := hgt (hdeg_e.symm ▸ hL'gt)
    have hij₀ : i ≠ j₀ := by
      rintro rfl; exact hej₀.elim (fun h1 ↦ hne.1 h1.symm) (fun h1 ↦ hne.2 h1.symm)
    have hik₀ := (hsol_only i hi_sol).resolve_left hij₀
    rwa [hik₀, hdeg_e] at hdeg_i
  have hdj := hswap j₀ hj₀_sol
  have hdeg_k₀_m : deg (dartAtZero (x k₀)) = m' := by
    rcases hdeg (makeDart j₀) with ⟨hm1, _⟩ | ⟨_, hm2⟩
    · exact hgt_from_j m' hm_odd (by omega) (makeDart j₀) hdj.1 hm1 (Or.inl rfl)
    · exact hgt_from_j m' hm_odd (by omega) (makeDart j₀).symm hdj.2 hm2 (Or.inr rfl)
  have hdeg_k₀_n : deg (dartAtZero (x k₀)) = n' := by
    by_cases hn3 : 3 < n'
    · rcases hdeg (makeDart j₀) with ⟨_, hn2⟩ | ⟨hn1, _⟩
      · exact hgt_from_j n' hn_odd hn3 (makeDart j₀).symm hdj.2 hn2 (Or.inr rfl)
      · exact hgt_from_j n' hn_odd hn3 (makeDart j₀) hdj.1 hn1 (Or.inl rfl)
    · have hj_ne_k1 : j₀ ≠ k₀ + 1 := fun hEq ↦ by
        have hM1 : ((M + 1 : ℕ) : ZMod (2 * M)) = 0 := add_left_cancel (by
          have h' : (q : ZMod (2 * M)) + 0 = (q : ZMod (2 * M)) + ((M + 1 : ℕ) : ZMod (2 * M)) := by
            simpa [j₀, k₀, add_assoc] using hEq
          exact h'.symm)
        have hval := congrArg ZMod.val hM1
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : M + 1 < 2 * M), ZMod.val_zero] at hval
        omega
      have h3_from_k : ∀ e : (⊤ : SimpleGraph G).Dart, σ.1.toIso.toHom.mapDart e = e.symm →
          deg e = n' → e.fst = (x k₀).1 ∨ e.fst = (x (k₀ + 1)).1 →
          deg (dartAtZero (x k₀)) = n' := by
        intro e he_swap hdeg_e hek
        dsimp only [deg] at hdeg_e ⊢
        obtain ⟨i, hi_sol, hdeg_i, _, heq3⟩ := odd_face_swap_zero_dart hρ hcard x₀ hnm.ne' hdeg σ
          hσ he_swap (hcyc e) (hdeg_e.symm ▸ hn_odd)
        have hfst := heq3 (by omega)
        have hij₀ : i ≠ j₀ := by
          rintro rfl; rcases hek with h1 | h1
          · exact hjk_ne (x.injective (Subtype.ext (hfst.trans h1)))
          · exact hj_ne_k1 (x.injective (Subtype.ext (hfst.trans h1)))
        have hik₀ := (hsol_only i hi_sol).resolve_left hij₀
        rwa [hik₀, hdeg_e] at hdeg_i
      have hdk := hswap k₀ hk₀_sol
      rcases hdeg (makeDart k₀) with ⟨_, hn2⟩ | ⟨hn1, _⟩
      · exact h3_from_k (makeDart k₀).symm hdk.2 hn2 (Or.inr rfl)
      · exact h3_from_k (makeDart k₀) hdk.1 hn1 (Or.inl rfl)
  omega

/-- Proposition `lem:only_plus`: if `(⊤, ρ)` is a combinatorial embedding of `K_{2M+1}` (`0 < M`)
whose edges lie on simple `m'`-cycle and `n'`-cycle faces with distinct odd `m', n'`, then
`Aut₀⁻(Π)` is empty. -/
theorem isEmpty_embeddingAutMinusZero {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {M m' n' : ℕ} (hM : 0 < M) (hcard : Fintype.card G = 2 * M + 1)
    (hm_odd : Odd m') (hn_odd : Odd n') (hmne : m' ≠ n')
    (hcyc : ∀ d : (⊤ : SimpleGraph G).Dart,
      (HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d).IsCycle)
    (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n') :
    IsEmpty (EmbeddingAutMinusZero (⊤ : SimpleGraph G) ρ) :=
  (lt_or_gt_of_ne hmne).elim
    (fun hlt ↦ isEmpty_embeddingAutMinusZero_aux hρ hM hcard hn_odd hm_odd hlt hcyc
      (fun d ↦ (hdeg d).symm))
    (fun hgt ↦ isEmpty_embeddingAutMinusZero_aux hρ hM hcard hm_odd hn_odd hgt hcyc hdeg)

private lemma faceDegree_rot_pow_eq_iff_even {G : Type*} [Fintype G] [DecidableEq G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} {m' n' : ℕ} (hmne : m' ≠ n')
    (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n')
    (d : (⊤ : SimpleGraph G).Dart) (t : ℕ) :
    SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
        (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ ((ρ ^ t) d)) =
      SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
        (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ d) ↔ Even t := by
  let deg : (⊤ : SimpleGraph G).Dart → ℕ := fun e ↦
    SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
      (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ e)
  have hstep : ∀ e : (⊤ : SimpleGraph G).Dart,
      deg (ρ e) = if deg e = m' then n' else m' := fun e ↦ by
    have hrot : deg (ρ e).symm = deg e := by simp [deg, SimpleGraph.rotationFaceOf_rot_symm]
    rcases hdeg (ρ e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change deg (ρ e) = m' at h1; change deg (ρ e).symm = n' at h2
      rw [hrot] at h2; simp [h1, h2, hmne.symm]
    · change deg (ρ e) = n' at h1; change deg (ρ e).symm = m' at h2
      rw [hrot] at h2; simp [h1, h2]
  have hval : ∀ s : ℕ, deg ((ρ ^ s) d) = if Even s then deg d else
      (if deg d = m' then n' else m') := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
      rcases hdeg d with ⟨hm, _⟩ | ⟨hn, _⟩
      · change deg d = m' at hm
        by_cases hs : Even s
        · have hodd : ¬ Even (s + 1) := by simpa [Nat.even_add_one] using hs
          simp [hs, hodd, hm]
        · have hev : Even (s + 1) := by simpa [Nat.even_add_one] using hs
          simp [hs, hev, hm, hmne.symm]
      · change deg d = n' at hn
        by_cases hs : Even s
        · have hodd : ¬ Even (s + 1) := by simpa [Nat.even_add_one] using hs
          simp [hs, hodd, hn, hmne.symm]
        · have hev : Even (s + 1) := by simpa [Nat.even_add_one] using hs
          simp [hs, hev, hn, hmne.symm]
  change deg ((ρ ^ t) d) = deg d ↔ Even t
  rw [hval t]
  rcases hdeg d with ⟨hm, _⟩ | ⟨hn, _⟩
  · change deg d = m' at hm; by_cases ht : Even t <;> simp [ht, hm, hmne.symm]
  · change deg d = n' at hn; by_cases ht : Even t <;> simp [ht, hn, hmne, hmne.symm]

/-- Every `σ ∈ Aut₀⁺(Π)` acts on `G \ {0}` as `(localRotAtZero hρ) ^ (2 * ℓ)` (`ℓ < M`) whenever
every edge lies on two faces of distinct degrees `m' ≠ n'`. -/
theorem embeddingAutPlusZero_even_pow {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {M m' n' : ℕ} (hM : 0 < M) (hcard : Fintype.card G = 2 * M + 1) (hmne : m' ≠ n')
    (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n')
    (σ : embeddingAutPlusZero (⊤ : SimpleGraph G) ρ) :
    ∃ ℓ : ℕ, ℓ < M ∧ ∀ x : {y : G // y ≠ 0},
      σ.1 x.1 = ((localRotAtZero hρ ^ (2 * ℓ)) x).1 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by rw [card_neZero_eq hcard]; omega)
  obtain ⟨t, ht⟩ := embeddingAutPlusZero_eq_pow_localRot hρ hcard x₀ σ
  have hσ := mem_embeddingAutPlusZero_iff.mp σ.2
  have hd_map : σ.1.toIso.toHom.mapDart (dartAtZero x₀) = (ρ ^ t.val) (dartAtZero x₀) := by
    have hpow : dartAtZero ((localRotAtZero hρ ^ t.val) x₀) = (ρ ^ t.val) (dartAtZero x₀) := by
      have h := dartAtZero_localRotAtZero_zpow hρ x₀ (t.val : ℤ)
      rwa [zpow_natCast, zpow_natCast] at h
    rw [← hpow]; exact SimpleGraph.Dart.ext _ _ (Prod.ext hσ.2 (ht x₀))
  have hdeg_eq : SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
      (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ ((ρ ^ t.val) (dartAtZero x₀))) =
    SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G) ρ
      (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph G) ρ (dartAtZero x₀)) := by
    rw [← hd_map]; exact rotationFaceDegree_mapDart_of_isPreserving hσ.1 (dartAtZero x₀)
  obtain ⟨ℓ, hℓ⟩ := (faceDegree_rot_pow_eq_iff_even hmne hdeg (dartAtZero x₀) t.val).mp hdeg_eq
  have hlt := t.val_lt
  exact ⟨ℓ, by omega, fun x ↦ by simpa [show t.val = 2 * ℓ by omega] using ht x⟩

/-- Cardinality upper bound `|Aut₀⁺(Π)| ≤ M` whenever `|G| = 2 * M + 1` and every edge lies on
two faces of distinct degrees `m' ≠ n'`. -/
theorem card_embeddingAutPlusZero_le {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {M m' n' : ℕ} (hM : 0 < M) (hcard : Fintype.card G = 2 * M + 1) (hmne : m' ≠ n')
    (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n') :
    Nat.card (embeddingAutPlusZero (⊤ : SimpleGraph G) ρ) ≤ M := by
  classical
  let f : embeddingAutPlusZero (⊤ : SimpleGraph G) ρ → Fin M := fun σ ↦
    ⟨Classical.choose (embeddingAutPlusZero_even_pow hρ hM hcard hmne hdeg σ),
      (Classical.choose_spec (embeddingAutPlusZero_even_pow hρ hM hcard hmne hdeg σ)).1⟩
  have hf : Function.Injective f := fun σ₁ σ₂ hEq ↦ by
    have hℓ : (f σ₁).1 = (f σ₂).1 := congrArg Fin.val hEq
    have h1 := (Classical.choose_spec (embeddingAutPlusZero_even_pow hρ hM hcard hmne hdeg σ₁)).2
    have h2 := (Classical.choose_spec (embeddingAutPlusZero_even_pow hρ hM hcard hmne hdeg σ₂)).2
    apply Subtype.ext; ext v; change σ₁.1 v = σ₂.1 v
    by_cases hv : v = 0
    · subst hv
      exact (mem_embeddingAutPlusZero_iff.mp σ₁.2).2.trans
        (mem_embeddingAutPlusZero_iff.mp σ₂.2).2.symm
    · rw [h1 ⟨v, hv⟩, h2 ⟨v, hv⟩]
      change ((localRotAtZero hρ ^ (2 * (f σ₁).1)) ⟨v, hv⟩).1 =
        ((localRotAtZero hρ ^ (2 * (f σ₂).1)) ⟨v, hv⟩).1
      rw [hℓ]
  simpa using Nat.card_le_card_of_injective f hf

/-- Remark `uppersize`: under the hypotheses of `lem:only_plus` with `|G| = 2 * m' * n' + 1`,
`|Aut₀(Π)| = |Aut₀⁺(Π)| ≤ m' * n'`. -/
theorem card_embeddingAutZero_eq_and_le {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart} (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ)
    {m' n' : ℕ} (hcard : Fintype.card G = 2 * m' * n' + 1)
    (hm_odd : Odd m') (hn_odd : Odd n') (hmne : m' ≠ n')
    (hcyc : ∀ d : (⊤ : SimpleGraph G).Dart,
      (HeffterArray.faceBoundaryWalk (⊤ : SimpleGraph G) ρ hρ d).IsCycle)
    (hdeg : HasBiembeddingFaceDegrees (⊤ : SimpleGraph G) ρ m' n') :
    Nat.card (embeddingAutZero (⊤ : SimpleGraph G) ρ) =
        Nat.card (embeddingAutPlusZero (⊤ : SimpleGraph G) ρ) ∧
      Nat.card (embeddingAutZero (⊤ : SimpleGraph G) ρ) ≤ m' * n' := by
  have hM : 0 < m' * n' := by
    obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := hn_odd; exact Nat.mul_pos (by omega) (by omega)
  have hcard' : Fintype.card G = 2 * (m' * n') + 1 := by simpa [mul_assoc] using hcard
  have hempty := isEmpty_embeddingAutMinusZero hρ hM hcard' hm_odd hn_odd hmne hcyc hdeg
  have heq : Nat.card (embeddingAutZero (⊤ : SimpleGraph G) ρ) =
      Nat.card (embeddingAutPlusZero (⊤ : SimpleGraph G) ρ) := by
    rw [embeddingAutZero_eq_embeddingAutPlusZero_of_isEmpty hempty]
  exact ⟨heq, heq ▸ card_embeddingAutPlusZero_le hρ hM hcard' hmne hdeg⟩

end FaceActionAndUpperBounds

end Papers.arxiv_2212_08491

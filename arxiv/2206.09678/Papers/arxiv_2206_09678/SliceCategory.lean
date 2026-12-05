module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hefford, Aleks Kissinger, "On the
   Pre- and Promonoidal Structure of Spacetime", arXiv:2206.09678v1,
   https://arxiv.org/abs/2206.09678, DOI: https://doi.org/10.4204/EPTCS.380.17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Data.Set.SymmDiff
public import Papers.arxiv_2206_09678.Spacetime

/-!
# The Categories `Slice` and `Space` of Spacetime Regions and Causal Curves

This module formalizes Section 3.2 (and Appendix Proof `proof:sliceprocopro`) of Hefford and
Kissinger, *On the Pre- and Promonoidal Structure of Spacetime* (`arXiv:2206.09678v1`):

* The categories `SliceObj τ` (`Slice`) of spacelike slices and `SpaceObj τ` (`Space`) of
  arbitrary spacetime regions, with morphisms given by sets of causal curves and composition by
  intersection, together with the full and faithful embedding `sliceToSpace`.
* Commutativity of endomorphism composition (`SliceHom.comp_comm`, `SpaceHom.comp_comm`).
* Weak equalizers and weak coequalizers via the complement of the symmetric difference in
  `C[A]` / `C[B]`, together with concrete 2D Minkowski counterexamples showing that genuine
  equalizers and coequalizers do not exist in general in either `Slice` or `Space`, and that
  the formula `C[A, B] \ (f Δ g)` fails to be a weak equalizer.
* Binary products and binary coproducts of disjoint jointly spacelike slices given by set-theoretic
  union (`prop:sliceprocopro`).
* Non-monoidality of `Slice` and `Space` under union (failure of slice closure and failure of
  bifunctoriality / interchange) and under intersection (failure of identity preservation),
  proved for arbitrary nonempty complete boundaryless time-oriented spacetimes (assuming `T1` for
  `Slice`) as well as witnessed concretely in 2D Minkowski space.
-/

public section

namespace Papers.arxiv_2206_09678

open CategoryTheory CategoryTheory.Limits Set TauCeti.Manifold
open scoped ContDiff Manifold symmDiff

section Categories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-! ### 1. The Categories `Slice` (`SliceObj`) and `Space` (`SpaceObj`) -/

/-- An object of the category `Slice`: a spacelike slice (closed spacelike subset) of spacetime. -/
@[ext]
structure SliceObj (τ : TimeOrientation g) where
  /-- The underlying subset of spacetime. -/
  carrier : Set X
  /-- Proof that the subset is a closed spacelike set. -/
  isSlice : IsSlice τ carrier

/-- An object of the category `Space`: an arbitrary region (subset) of spacetime. -/
@[ext]
structure SpaceObj (τ : TimeOrientation g) where
  /-- The underlying subset of spacetime. -/
  carrier : Set X

/-- A morphism `A ⟶ B` in `Slice`: a subset of `C[A, B]`. -/
@[ext]
structure SliceHom {τ : TimeOrientation g} (A B : SliceObj τ) where
  /-- The set of future-directed causal curves forming the morphism. -/
  curves : Set (CausalCurve τ)
  /-- Every curve in the morphism passes through `A` and then `B`. -/
  subset : curves ⊆ curvesThroughThen τ A.carrier B.carrier

/-- A morphism `A ⟶ B` in `Space`: a subset of `C[A, B]`. -/
@[ext]
structure SpaceHom {τ : TimeOrientation g} (A B : SpaceObj τ) where
  /-- The set of future-directed causal curves forming the morphism. -/
  curves : Set (CausalCurve τ)
  /-- Every curve in the morphism passes through `A` and then `B`. -/
  subset : curves ⊆ curvesThroughThen τ A.carrier B.carrier

/-- Category structure on `SliceObj τ`. -/
instance instCategorySliceObj {τ : TimeOrientation g} : Category (SliceObj τ) where
  Hom A B := SliceHom A B
  id A := ⟨curvesThrough τ A.carrier, curvesThrough_subset_curvesThroughThen_self τ A.carrier⟩
  comp {A B C} f k :=
    ⟨f.curves ∩ k.curves,
      (inter_subset_inter f.subset k.subset).trans
        (curvesThroughThen_trans τ A.carrier B.carrier C.carrier)⟩
  id_comp {A B} f := SliceHom.ext (inter_eq_right.mpr
    (f.subset.trans (curvesThroughThen_subset_left τ A.carrier B.carrier)))
  comp_id {A B} f := SliceHom.ext (inter_eq_left.mpr
    (f.subset.trans (curvesThroughThen_subset_right τ A.carrier B.carrier)))
  assoc _ _ _ := SliceHom.ext (inter_assoc _ _ _)

/-- Category structure on `SpaceObj τ`. -/
instance instCategorySpaceObj {τ : TimeOrientation g} : Category (SpaceObj τ) where
  Hom A B := SpaceHom A B
  id A := ⟨curvesThrough τ A.carrier, curvesThrough_subset_curvesThroughThen_self τ A.carrier⟩
  comp {A B C} f k :=
    ⟨f.curves ∩ k.curves,
      (inter_subset_inter f.subset k.subset).trans
        (curvesThroughThen_trans τ A.carrier B.carrier C.carrier)⟩
  id_comp {A B} f := SpaceHom.ext (inter_eq_right.mpr
    (f.subset.trans (curvesThroughThen_subset_left τ A.carrier B.carrier)))
  comp_id {A B} f := SpaceHom.ext (inter_eq_left.mpr
    (f.subset.trans (curvesThroughThen_subset_right τ A.carrier B.carrier)))
  assoc _ _ _ := SpaceHom.ext (inter_assoc _ _ _)

variable {τ : TimeOrientation g}

@[ext] theorem SliceObj.hom_ext {A B : SliceObj τ} {f k : A ⟶ B} (h : f.curves = k.curves) :
    f = k := SliceHom.ext h

@[ext] theorem SpaceObj.hom_ext {A B : SpaceObj τ} {f k : A ⟶ B} (h : f.curves = k.curves) :
    f = k := SpaceHom.ext h

@[simp] theorem SliceHom.id_curves (A : SliceObj τ) :
    (𝟙 A : A ⟶ A).curves = curvesThrough τ A.carrier := rfl

@[simp] theorem SliceHom.comp_curves {A B C : SliceObj τ} (f : A ⟶ B) (k : B ⟶ C) :
    (f ≫ k).curves = f.curves ∩ k.curves := rfl

@[simp] theorem SpaceHom.id_curves (A : SpaceObj τ) :
    (𝟙 A : A ⟶ A).curves = curvesThrough τ A.carrier := rfl

@[simp] theorem SpaceHom.comp_curves {A B C : SpaceObj τ} (f : A ⟶ B) (k : B ⟶ C) :
    (f ≫ k).curves = f.curves ∩ k.curves := rfl

/-- The empty slice `∅` as an object of `SliceObj τ`. -/
@[expose] def SliceObj.empty (τ : TimeOrientation g) : SliceObj τ := ⟨∅, isSlice_empty τ⟩

@[simp] theorem SliceObj.empty_carrier (τ : TimeOrientation g) :
    (SliceObj.empty τ).carrier = ∅ := rfl

/-- The empty region `∅` as an object of `SpaceObj τ`. -/
@[expose] def SpaceObj.empty (τ : TimeOrientation g) : SpaceObj τ := ⟨∅⟩

@[simp] theorem SpaceObj.empty_carrier (τ : TimeOrientation g) :
    (SpaceObj.empty τ).carrier = ∅ := rfl

/-- The empty morphism `∅ : A ⟶ B` in `SliceObj τ`. -/
@[expose] def SliceHom.empty (A B : SliceObj τ) : A ⟶ B := ⟨∅, empty_subset _⟩

@[simp] theorem SliceHom.empty_curves (A B : SliceObj τ) : (SliceHom.empty A B).curves = ∅ := rfl

/-- The empty morphism `∅ : A ⟶ B` in `SpaceObj τ`. -/
@[expose] def SpaceHom.empty (A B : SpaceObj τ) : A ⟶ B := ⟨∅, empty_subset _⟩

@[simp] theorem SpaceHom.empty_curves (A B : SpaceObj τ) : (SpaceHom.empty A B).curves = ∅ := rfl

/-- Composition of endomorphisms in `SliceObj τ` is commutative. -/
theorem SliceHom.comp_comm {A : SliceObj τ} (f k : A ⟶ A) : f ≫ k = k ≫ f :=
  SliceObj.hom_ext (inter_comm f.curves k.curves)

/-- Composition of endomorphisms in `SpaceObj τ` is commutative. -/
theorem SpaceHom.comp_comm {A : SpaceObj τ} (f k : A ⟶ A) : f ≫ k = k ≫ f :=
  SpaceObj.hom_ext (inter_comm f.curves k.curves)

/-- The full and faithful inclusion functor `SliceObj τ ⥤ SpaceObj τ`. -/
@[expose] def sliceToSpace (τ : TimeOrientation g) : SliceObj τ ⥤ SpaceObj τ where
  obj A := ⟨A.carrier⟩
  map f := ⟨f.curves, f.subset⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem sliceToSpace_obj_carrier (A : SliceObj τ) :
    ((sliceToSpace τ).obj A).carrier = A.carrier := rfl

@[simp] theorem sliceToSpace_map_curves {A B : SliceObj τ} (f : A ⟶ B) :
    ((sliceToSpace τ).map f).curves = f.curves := rfl

/-- `sliceToSpace τ` is fully faithful. -/
def sliceToSpaceFullyFaithful (τ : TimeOrientation g) : (sliceToSpace τ).FullyFaithful where
  preimage f := ⟨f.curves, f.subset⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance instFullSliceToSpace (τ : TimeOrientation g) : (sliceToSpace τ).Full :=
  (sliceToSpaceFullyFaithful τ).full

instance instFaithfulSliceToSpace (τ : TimeOrientation g) : (sliceToSpace τ).Faithful :=
  (sliceToSpaceFullyFaithful τ).faithful

/-! ### 2. Weak Equalizers and Weak Coequalizers -/

/-- The weak equalizer `C[A] \ (f Δ g) : A ⟶ A` in `SliceObj τ`. -/
@[expose] def weakEqualizerHom {A B : SliceObj τ} (f k : A ⟶ B) : A ⟶ A :=
  ⟨curvesThrough τ A.carrier \ (f.curves ∆ k.curves),
    sdiff_subset.trans (curvesThrough_subset_curvesThroughThen_self τ A.carrier)⟩

@[simp] theorem weakEqualizerHom_curves {A B : SliceObj τ} (f k : A ⟶ B) :
    (weakEqualizerHom f k).curves = curvesThrough τ A.carrier \ (f.curves ∆ k.curves) := rfl

/-- `weakEqualizerHom f k` equalizes `f` and `k` in `SliceObj τ`. -/
theorem weakEqualizerHom_condition {A B : SliceObj τ} (f k : A ⟶ B) :
    weakEqualizerHom f k ≫ f = weakEqualizerHom f k ≫ k := by
  ext γ; simp only [SliceHom.comp_curves, weakEqualizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff]; tauto

/-- Every morphism `h : C ⟶ A` equalizing `f` and `k` factors through `weakEqualizerHom f k`
in `SliceObj τ` (via `h` itself). -/
theorem weakEqualizerHom_fac {A B C : SliceObj τ} {f k : A ⟶ B} {h : C ⟶ A}
    (hh : h ≫ f = h ≫ k) : h ≫ weakEqualizerHom f k = h := by
  ext γ; simp only [SliceHom.comp_curves, weakEqualizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff, and_iff_left_iff_imp]; intro hγ
  have heq : γ ∈ h.curves ∩ f.curves ↔ γ ∈ h.curves ∩ k.curves := by
    simpa only [SliceHom.comp_curves, eq_iff_iff] using congrArg (fun m ↦ γ ∈ m.curves) hh
  refine ⟨curvesThroughThen_subset_right τ C.carrier A.carrier (h.subset hγ), ?_⟩
  rintro (⟨hf, hnk⟩ | ⟨hk, hnf⟩)
  · exact hnk (heq.mp ⟨hγ, hf⟩).2
  · exact hnf (heq.mpr ⟨hγ, hk⟩).2

/-- The weak coequalizer `C[B] \ (f Δ g) : B ⟶ B` in `SliceObj τ`. -/
@[expose] def weakCoequalizerHom {A B : SliceObj τ} (f k : A ⟶ B) : B ⟶ B :=
  ⟨curvesThrough τ B.carrier \ (f.curves ∆ k.curves),
    sdiff_subset.trans (curvesThrough_subset_curvesThroughThen_self τ B.carrier)⟩

@[simp] theorem weakCoequalizerHom_curves {A B : SliceObj τ} (f k : A ⟶ B) :
    (weakCoequalizerHom f k).curves = curvesThrough τ B.carrier \ (f.curves ∆ k.curves) := rfl

/-- `weakCoequalizerHom f k` coequalizes `f` and `k` in `SliceObj τ`. -/
theorem weakCoequalizerHom_condition {A B : SliceObj τ} (f k : A ⟶ B) :
    f ≫ weakCoequalizerHom f k = k ≫ weakCoequalizerHom f k := by
  ext γ; simp only [SliceHom.comp_curves, weakCoequalizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff]; tauto

/-- Every morphism `h : B ⟶ C` coequalizing `f` and `k` factors through `weakCoequalizerHom f k`
in `SliceObj τ` (via `h` itself). -/
theorem weakCoequalizerHom_fac {A B C : SliceObj τ} {f k : A ⟶ B} {h : B ⟶ C}
    (hh : f ≫ h = k ≫ h) : weakCoequalizerHom f k ≫ h = h := by
  ext γ; simp only [SliceHom.comp_curves, weakCoequalizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff, and_iff_right_iff_imp]; intro hγ
  have heq : γ ∈ f.curves ∩ h.curves ↔ γ ∈ k.curves ∩ h.curves := by
    simpa only [SliceHom.comp_curves, eq_iff_iff] using congrArg (fun m ↦ γ ∈ m.curves) hh
  refine ⟨curvesThroughThen_subset_left τ B.carrier C.carrier (h.subset hγ), ?_⟩
  rintro (⟨hf, hnk⟩ | ⟨hk, hnf⟩)
  · exact hnk (heq.mp ⟨hf, hγ⟩).1
  · exact hnf (heq.mpr ⟨hk, hγ⟩).1

/-- The weak equalizer `C[A] \ (f Δ g) : A ⟶ A` in `SpaceObj τ`. -/
@[expose] def spaceWeakEqualizerHom {A B : SpaceObj τ} (f k : A ⟶ B) : A ⟶ A :=
  ⟨curvesThrough τ A.carrier \ (f.curves ∆ k.curves),
    sdiff_subset.trans (curvesThrough_subset_curvesThroughThen_self τ A.carrier)⟩

@[simp] theorem spaceWeakEqualizerHom_curves {A B : SpaceObj τ} (f k : A ⟶ B) :
    (spaceWeakEqualizerHom f k).curves =
      curvesThrough τ A.carrier \ (f.curves ∆ k.curves) := rfl

/-- `spaceWeakEqualizerHom f k` equalizes `f` and `k` in `SpaceObj τ`. -/
theorem spaceWeakEqualizerHom_condition {A B : SpaceObj τ} (f k : A ⟶ B) :
    spaceWeakEqualizerHom f k ≫ f = spaceWeakEqualizerHom f k ≫ k := by
  ext γ; simp only [SpaceHom.comp_curves, spaceWeakEqualizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff]; tauto

/-- Every morphism `h : C ⟶ A` equalizing `f` and `k` factors through `spaceWeakEqualizerHom f k`
in `SpaceObj τ`. -/
theorem spaceWeakEqualizerHom_fac {A B C : SpaceObj τ} {f k : A ⟶ B} {h : C ⟶ A}
    (hh : h ≫ f = h ≫ k) : h ≫ spaceWeakEqualizerHom f k = h := by
  ext γ; simp only [SpaceHom.comp_curves, spaceWeakEqualizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff, and_iff_left_iff_imp]; intro hγ
  have heq : γ ∈ h.curves ∩ f.curves ↔ γ ∈ h.curves ∩ k.curves := by
    simpa only [SpaceHom.comp_curves, eq_iff_iff] using congrArg (fun m ↦ γ ∈ m.curves) hh
  refine ⟨curvesThroughThen_subset_right τ C.carrier A.carrier (h.subset hγ), ?_⟩
  rintro (⟨hf, hnk⟩ | ⟨hk, hnf⟩)
  · exact hnk (heq.mp ⟨hγ, hf⟩).2
  · exact hnf (heq.mpr ⟨hγ, hk⟩).2

/-- The weak coequalizer `C[B] \ (f Δ g) : B ⟶ B` in `SpaceObj τ`. -/
@[expose] def spaceWeakCoequalizerHom {A B : SpaceObj τ} (f k : A ⟶ B) : B ⟶ B :=
  ⟨curvesThrough τ B.carrier \ (f.curves ∆ k.curves),
    sdiff_subset.trans (curvesThrough_subset_curvesThroughThen_self τ B.carrier)⟩

@[simp] theorem spaceWeakCoequalizerHom_curves {A B : SpaceObj τ} (f k : A ⟶ B) :
    (spaceWeakCoequalizerHom f k).curves =
      curvesThrough τ B.carrier \ (f.curves ∆ k.curves) := rfl

/-- `spaceWeakCoequalizerHom f k` coequalizes `f` and `k` in `SpaceObj τ`. -/
theorem spaceWeakCoequalizerHom_condition {A B : SpaceObj τ} (f k : A ⟶ B) :
    f ≫ spaceWeakCoequalizerHom f k = k ≫ spaceWeakCoequalizerHom f k := by
  ext γ; simp only [SpaceHom.comp_curves, spaceWeakCoequalizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff]; tauto

/-- Every morphism `h : B ⟶ C` coequalizing `f` and `k` factors through
`spaceWeakCoequalizerHom f k` in `SpaceObj τ`. -/
theorem spaceWeakCoequalizerHom_fac {A B C : SpaceObj τ} {f k : A ⟶ B} {h : B ⟶ C}
    (hh : f ≫ h = k ≫ h) : spaceWeakCoequalizerHom f k ≫ h = h := by
  ext γ; simp only [SpaceHom.comp_curves, spaceWeakCoequalizerHom_curves, mem_inter_iff, mem_sdiff,
    mem_symmDiff, and_iff_right_iff_imp]; intro hγ
  have heq : γ ∈ f.curves ∩ h.curves ↔ γ ∈ k.curves ∩ h.curves := by
    simpa only [SpaceHom.comp_curves, eq_iff_iff] using congrArg (fun m ↦ γ ∈ m.curves) hh
  refine ⟨curvesThroughThen_subset_left τ B.carrier C.carrier (h.subset hγ), ?_⟩
  rintro (⟨hf, hnk⟩ | ⟨hk, hnf⟩)
  · exact hnk (heq.mp ⟨hf, hγ⟩).1
  · exact hnf (heq.mpr ⟨hk, hγ⟩).1

/-! ### 3. Binary (Co)products of Disjoint Jointly Spacelike Slices -/

/-- The union of two jointly spacelike slices as an object of `SliceObj τ`. -/
@[expose] def SliceObj.union (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) : SliceObj τ :=
  ⟨A.carrier ∪ B.carrier, isSlice_union_of_isJointlySpacelike A.isSlice B.isSlice hjoint⟩

@[simp] theorem SliceObj.union_carrier (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (SliceObj.union A B hjoint).carrier = A.carrier ∪ B.carrier := rfl

/-- The first projection `π₀ = C[A] : A ∪ B ⟶ A` for jointly spacelike slices. -/
@[expose] def sliceUnionFst (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    SliceObj.union A B hjoint ⟶ A :=
  ⟨curvesThrough τ A.carrier,
    curvesThrough_subset_curvesThroughThen_union_left τ A.carrier B.carrier⟩

/-- The second projection `π₁ = C[B] : A ∪ B ⟶ B` for jointly spacelike slices. -/
@[expose] def sliceUnionSnd (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    SliceObj.union A B hjoint ⟶ B :=
  ⟨curvesThrough τ B.carrier, by
    simpa only [SliceObj.union_carrier, union_comm] using
      curvesThrough_subset_curvesThroughThen_union_left τ B.carrier A.carrier⟩

/-- The first coprojection `i₀ = C[A] : A ⟶ A ∪ B` for jointly spacelike slices. -/
@[expose] def sliceUnionInl (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    A ⟶ SliceObj.union A B hjoint :=
  ⟨curvesThrough τ A.carrier, curvesThrough_subset_curvesThroughThen_union_right hjoint⟩

/-- The second coprojection `i₁ = C[B] : B ⟶ A ∪ B` for jointly spacelike slices. -/
@[expose] def sliceUnionInr (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    B ⟶ SliceObj.union A B hjoint :=
  ⟨curvesThrough τ B.carrier, by
    simpa only [SliceObj.union_carrier, union_comm] using
      curvesThrough_subset_curvesThroughThen_union_right (isJointlySpacelike_symm hjoint)⟩

@[simp] theorem sliceUnionFst_curves (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (sliceUnionFst A B hjoint).curves = curvesThrough τ A.carrier := rfl

@[simp] theorem sliceUnionSnd_curves (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (sliceUnionSnd A B hjoint).curves = curvesThrough τ B.carrier := rfl

@[simp] theorem sliceUnionInl_curves (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (sliceUnionInl A B hjoint).curves = curvesThrough τ A.carrier := rfl

@[simp] theorem sliceUnionInr_curves (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (sliceUnionInr A B hjoint).curves = curvesThrough τ B.carrier := rfl

/-- The binary product fan with vertex `A ∪ B` for jointly spacelike slices `A` and `B`. -/
@[expose] def sliceUnionBinaryFan (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    BinaryFan A B := BinaryFan.mk (sliceUnionFst A B hjoint) (sliceUnionSnd A B hjoint)

/-- The binary coproduct cofan with vertex `A ∪ B` for jointly spacelike slices `A` and `B`. -/
@[expose] def sliceUnionBinaryCofan (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    BinaryCofan A B := BinaryCofan.mk (sliceUnionInl A B hjoint) (sliceUnionInr A B hjoint)

@[simp] theorem sliceUnionBinaryFan_pt (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (sliceUnionBinaryFan A B hjoint).pt = SliceObj.union A B hjoint := rfl

@[simp] theorem sliceUnionBinaryCofan_pt (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (sliceUnionBinaryCofan A B hjoint).pt = SliceObj.union A B hjoint := rfl

/-- If `A` and `B` are disjoint jointly spacelike slices, then `A ∪ B` is their binary product in
`SliceObj τ`. -/
def sliceUnionBinaryFanIsLimit (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) (hdisj : Disjoint A.carrier B.carrier) :
    IsLimit (sliceUnionBinaryFan A B hjoint) := by
  have hCdisj := curvesThrough_inter_eq_empty_of_isJointlySpacelike_disjoint hjoint hdisj
  refine BinaryFan.IsLimit.mk (sliceUnionBinaryFan A B hjoint)
    (fun {Z} f₁ f₂ ↦ ⟨f₁.curves ∪ f₂.curves, by
      rw [sliceUnionBinaryFan_pt, SliceObj.union_carrier,
        curvesThroughThen_union_right_eq_of_isJointlySpacelike hjoint]
      exact union_subset_union f₁.subset f₂.subset⟩)
    (fun {Z} f₁ f₂ ↦ by
      ext γ; simp only [sliceUnionBinaryFan, BinaryFan.mk_fst, SliceHom.comp_curves,
        sliceUnionFst_curves, mem_inter_iff, mem_union]
      refine ⟨fun ⟨h12, hA⟩ ↦ h12.elim id fun h₂ ↦ ?_, fun h₁ ↦
        ⟨Or.inl h₁, curvesThroughThen_subset_right τ Z.carrier A.carrier (f₁.subset h₁)⟩⟩
      exact (show γ ∈ (∅ : Set (CausalCurve τ)) from hCdisj ▸
        ⟨hA, curvesThroughThen_subset_right τ Z.carrier B.carrier (f₂.subset h₂)⟩).elim)
    (fun {Z} f₁ f₂ ↦ by
      ext γ; simp only [sliceUnionBinaryFan, BinaryFan.mk_snd, SliceHom.comp_curves,
        sliceUnionSnd_curves, mem_inter_iff, mem_union]
      refine ⟨fun ⟨h12, hB⟩ ↦ h12.elim (fun h₁ ↦ ?_) id, fun h₂ ↦
        ⟨Or.inr h₂, curvesThroughThen_subset_right τ Z.carrier B.carrier (f₂.subset h₂)⟩⟩
      exact (show γ ∈ (∅ : Set (CausalCurve τ)) from hCdisj ▸
        ⟨curvesThroughThen_subset_right τ Z.carrier A.carrier (f₁.subset h₁), hB⟩).elim)
    (fun {Z} f₁ f₂ m hm₁ hm₂ ↦ by
      apply SliceObj.hom_ext; ext γ
      have h₁ : m.curves ∩ curvesThrough τ A.carrier = f₁.curves := congrArg SliceHom.curves hm₁
      have h₂ : m.curves ∩ curvesThrough τ B.carrier = f₂.curves := congrArg SliceHom.curves hm₂
      simp only [mem_union]
      refine ⟨fun hm ↦ ?_, fun h12 ↦ h12.elim (fun hf₁ ↦ (h₁.symm ▸ hf₁).1)
        (fun hf₂ ↦ (h₂.symm ▸ hf₂).1)⟩
      have hAB := curvesThroughThen_subset_right τ Z.carrier (A.carrier ∪ B.carrier) (m.subset hm)
      rw [curvesThrough_union] at hAB
      exact hAB.imp (fun hA ↦ h₁ ▸ ⟨hm, hA⟩) (fun hB ↦ h₂ ▸ ⟨hm, hB⟩))

/-- Disjoint jointly spacelike slices admit a binary product in `SliceObj τ`. -/
theorem hasBinaryProduct_of_isJointlySpacelike_disjoint (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) (hdisj : Disjoint A.carrier B.carrier) :
    HasBinaryProduct A B :=
  ⟨⟨⟨sliceUnionBinaryFan A B hjoint, sliceUnionBinaryFanIsLimit A B hjoint hdisj⟩⟩⟩

/-- If `A` and `B` are disjoint jointly spacelike slices, then `A ∪ B` is their binary coproduct
in `SliceObj τ`. -/
def sliceUnionBinaryCofanIsColimit (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) (hdisj : Disjoint A.carrier B.carrier) :
    IsColimit (sliceUnionBinaryCofan A B hjoint) := by
  have hCdisj := curvesThrough_inter_eq_empty_of_isJointlySpacelike_disjoint hjoint hdisj
  refine BinaryCofan.IsColimit.mk (sliceUnionBinaryCofan A B hjoint)
    (fun {Z} g₁ g₂ ↦ ⟨g₁.curves ∪ g₂.curves, by
      rw [sliceUnionBinaryCofan_pt, SliceObj.union_carrier]
      exact union_subset
        (g₁.subset.trans (curvesThroughThen_union_left_of_left τ A.carrier B.carrier Z.carrier))
        (g₂.subset.trans
          (curvesThroughThen_union_left_of_right τ A.carrier B.carrier Z.carrier))⟩)
    (fun {Z} g₁ g₂ ↦ by
      ext γ; simp only [sliceUnionBinaryCofan, BinaryCofan.mk_inl, SliceHom.comp_curves,
        sliceUnionInl_curves, mem_inter_iff, mem_union]
      refine ⟨fun ⟨hA, h12⟩ ↦ h12.elim id fun h₂ ↦ ?_, fun h₁ ↦
        ⟨curvesThroughThen_subset_left τ A.carrier Z.carrier (g₁.subset h₁), Or.inl h₁⟩⟩
      exact (show γ ∈ (∅ : Set (CausalCurve τ)) from hCdisj ▸
        ⟨hA, curvesThroughThen_subset_left τ B.carrier Z.carrier (g₂.subset h₂)⟩).elim)
    (fun {Z} g₁ g₂ ↦ by
      ext γ; simp only [sliceUnionBinaryCofan, BinaryCofan.mk_inr, SliceHom.comp_curves,
        sliceUnionInr_curves, mem_inter_iff, mem_union]
      refine ⟨fun ⟨hB, h12⟩ ↦ h12.elim (fun h₁ ↦ ?_) id, fun h₂ ↦
        ⟨curvesThroughThen_subset_left τ B.carrier Z.carrier (g₂.subset h₂), Or.inr h₂⟩⟩
      exact (show γ ∈ (∅ : Set (CausalCurve τ)) from hCdisj ▸
        ⟨curvesThroughThen_subset_left τ A.carrier Z.carrier (g₁.subset h₁), hB⟩).elim)
    (fun {Z} g₁ g₂ m hm₁ hm₂ ↦ by
      apply SliceObj.hom_ext; ext γ
      have h₁ : curvesThrough τ A.carrier ∩ m.curves = g₁.curves := congrArg SliceHom.curves hm₁
      have h₂ : curvesThrough τ B.carrier ∩ m.curves = g₂.curves := congrArg SliceHom.curves hm₂
      simp only [mem_union]
      refine ⟨fun hm ↦ ?_, fun h12 ↦ h12.elim (fun hg₁ ↦ (h₁.symm ▸ hg₁).2)
        (fun hg₂ ↦ (h₂.symm ▸ hg₂).2)⟩
      have hAB := curvesThroughThen_subset_left τ (A.carrier ∪ B.carrier) Z.carrier (m.subset hm)
      rw [curvesThrough_union] at hAB
      exact hAB.imp (fun hA ↦ h₁ ▸ ⟨hA, hm⟩) (fun hB ↦ h₂ ▸ ⟨hB, hm⟩))

/-- Disjoint jointly spacelike slices admit a binary coproduct in `SliceObj τ`. -/
theorem hasBinaryCoproduct_of_isJointlySpacelike_disjoint (A B : SliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) (hdisj : Disjoint A.carrier B.carrier) :
    HasBinaryCoproduct A B :=
  ⟨⟨⟨sliceUnionBinaryCofan A B hjoint, sliceUnionBinaryCofanIsColimit A B hjoint hdisj⟩⟩⟩

private theorem slice_mono_curves_eq {E A : SliceObj τ} (ι : E ⟶ A) [Mono ι] :
    ι.curves = curvesThrough τ E.carrier := by
  have hsub := ι.subset.trans (curvesThroughThen_subset_left τ E.carrier A.carrier)
  let m₁ : E ⟶ E := ⟨ι.curves, hsub.trans (curvesThrough_subset_curvesThroughThen_self τ E.carrier)⟩
  have heq : m₁ ≫ ι = 𝟙 E ≫ ι := by
    ext γ; simp only [m₁, SliceHom.comp_curves, SliceHom.id_curves, mem_inter_iff]
    exact ⟨fun h ↦ ⟨hsub h.1, h.2⟩, fun h ↦ ⟨h.2, h.2⟩⟩
  exact congrArg SliceHom.curves ((cancel_mono ι).mp heq)

private theorem space_mono_curves_eq {E A : SpaceObj τ} (ι : E ⟶ A) [Mono ι] :
    ι.curves = curvesThrough τ E.carrier := by
  have hsub := ι.subset.trans (curvesThroughThen_subset_left τ E.carrier A.carrier)
  let m₁ : E ⟶ E := ⟨ι.curves, hsub.trans (curvesThrough_subset_curvesThroughThen_self τ E.carrier)⟩
  have heq : m₁ ≫ ι = 𝟙 E ≫ ι := by
    ext γ; simp only [m₁, SpaceHom.comp_curves, SpaceHom.id_curves, mem_inter_iff]
    exact ⟨fun h ↦ ⟨hsub h.1, h.2⟩, fun h ↦ ⟨h.2, h.2⟩⟩
  exact congrArg SpaceHom.curves ((cancel_mono ι).mp heq)

private theorem slice_epi_curves_eq {B Q : SliceObj τ} (π : B ⟶ Q) [Epi π] :
    π.curves = curvesThrough τ Q.carrier := by
  have hsub := π.subset.trans (curvesThroughThen_subset_right τ B.carrier Q.carrier)
  let m₁ : Q ⟶ Q := ⟨π.curves, hsub.trans (curvesThrough_subset_curvesThroughThen_self τ Q.carrier)⟩
  have heq : π ≫ m₁ = π ≫ 𝟙 Q := by
    ext γ; simp only [m₁, SliceHom.comp_curves, SliceHom.id_curves, mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.1, hsub h.2⟩, fun h ↦ ⟨h.1, h.1⟩⟩
  exact congrArg SliceHom.curves ((cancel_epi π).mp heq)

private theorem space_epi_curves_eq {B Q : SpaceObj τ} (π : B ⟶ Q) [Epi π] :
    π.curves = curvesThrough τ Q.carrier := by
  have hsub := π.subset.trans (curvesThroughThen_subset_right τ B.carrier Q.carrier)
  let m₁ : Q ⟶ Q := ⟨π.curves, hsub.trans (curvesThrough_subset_curvesThroughThen_self τ Q.carrier)⟩
  have heq : π ≫ m₁ = π ≫ 𝟙 Q := by
    ext γ; simp only [m₁, SpaceHom.comp_curves, SpaceHom.id_curves, mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.1, hsub h.2⟩, fun h ↦ ⟨h.1, h.1⟩⟩
  exact congrArg SpaceHom.curves ((cancel_epi π).mp heq)

/-! ### 4. General Non-Monoidality Under Union and Intersection -/

/-- On any nonempty complete boundaryless time-oriented spacetime, there exist two distinct
causally related points and a causal curve passing through the first and then the second. -/
private theorem exists_causalCurve_distinct_endpoints
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] (τ : TimeOrientation g) :
    ∃ (a b : X) (γ : CausalCurve τ),
      a ≠ b ∧ CausalPrecedes τ a b ∧ γ ∈ curvesThroughThen τ {a} {b} := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨γ₀, hγ₀, -⟩ := exists_causalCurve_mem_not_mem τ isClosed_empty (notMem_empty x₀)
  induction γ₀ using CausalCurve.ind with
  | h μ =>
    obtain ⟨p, hp, -⟩ := mem_curvesThrough_mk.mp hγ₀
    have hq_exists : ∃ q ∈ μ.domain, μ.toFun q ≠ μ.toFun p := by
      by_contra hconst
      push Not at hconst
      have hzero : curveVelocityWithin I μ.toFun μ.domain p = 0 := by
        have hc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ μ.toFun p) μ.domain p 0 :=
          hasMFDerivWithinAt_const (μ.toFun p) μ.domain p
        have hcongr : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I μ.toFun μ.domain p 0 :=
          hc.congr_of_eventuallyEq
            (Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨μ.domain, self_mem_nhdsWithin, fun q hq ↦ hconst q hq⟩) rfl
        rw [curveVelocityWithin_apply,
          hcongr.mfderivWithin (μ.uniqueDiffOn_domain p hp).uniqueMDiffWithinAt]
        rfl
      exact μ.velocity_ne_zero hp hzero
    obtain ⟨q, hq, hqp_ne⟩ := hq_exists
    have hrestrict : ∀ {s t : ℝ} (hs : s ∈ μ.domain) (ht : t ∈ μ.domain) (hst : s < t),
        μ.toFun s ≠ μ.toFun t →
          ∃ (a b : X) (γ : CausalCurve τ),
            a ≠ b ∧ CausalPrecedes τ a b ∧ γ ∈ curvesThroughThen τ {a} {b} := by
      intro s t hs ht hst hne
      let μ' := μ.restrictIcc hs ht hst
      refine ⟨μ.toFun s, μ.toFun t, CausalCurve.mk μ', hne,
        (causalPrecedes_def τ (μ.toFun s) (μ.toFun t)).mpr
          (Or.inr ⟨μ, s, t, hs, ht, hst.le, rfl, rfl⟩), ?_⟩
      rw [mem_curvesThroughThen_mk, pathPassesThroughThen_def]
      simp only [μ', CausalPath.restrictIcc_domain, CausalPath.restrictIcc_toFun]
      exact ⟨⟨t, right_mem_Icc.mpr hst.le, rfl⟩,
        fun r hr _ ↦ ⟨s, left_mem_Icc.mpr hst.le, hr.1, rfl⟩⟩
    rcases lt_or_gt_of_ne (fun h ↦ hqp_ne (congrArg μ.toFun h)) with hqp | hpq
    · exact hrestrict hq hp hqp hqp_ne
    · exact hrestrict hp hq hpq hqp_ne.symm

/-- For arbitrary morphisms in `Slice`, `(S' ∩ S) ∪ (T' ∩ T) ⊆ (S' ∪ T') ∩ (S ∪ T)`. -/
theorem slice_union_interchange_subset {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SliceObj τ}
    (S : X₁ ⟶ Y₁) (S' : Y₁ ⟶ Z₁) (T : X₂ ⟶ Y₂) (T' : Y₂ ⟶ Z₂) :
    (S'.curves ∩ S.curves) ∪ (T'.curves ∩ T.curves) ⊆
      (S'.curves ∪ T'.curves) ∩ (S.curves ∪ T.curves) := by
  rintro γ (⟨hS', hS⟩ | ⟨hT', hT⟩)
  · exact ⟨Or.inl hS', Or.inl hS⟩
  · exact ⟨Or.inr hT', Or.inr hT⟩

/-- For arbitrary morphisms in `Space`, `(S' ∩ S) ∪ (T' ∩ T) ⊆ (S' ∪ T') ∩ (S ∪ T)`. -/
theorem space_union_interchange_subset {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SpaceObj τ}
    (S : X₁ ⟶ Y₁) (S' : Y₁ ⟶ Z₁) (T : X₂ ⟶ Y₂) (T' : Y₂ ⟶ Z₂) :
    (S'.curves ∩ S.curves) ∪ (T'.curves ∩ T.curves) ⊆
      (S'.curves ∪ T'.curves) ∩ (S.curves ∪ T.curves) := by
  rintro γ (⟨hS', hS⟩ | ⟨hT', hT⟩)
  · exact ⟨Or.inl hS', Or.inl hS⟩
  · exact ⟨Or.inr hT', Or.inr hT⟩

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, the union of two slices
need not be a slice. -/
theorem exists_slices_not_isSlice_union
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ∃ A B : SliceObj τ, ¬ IsSlice τ (A.carrier ∪ B.carrier) := by
  obtain ⟨a, b, -, hab, hprec, -⟩ := exists_causalCurve_distinct_endpoints τ
  refine ⟨⟨{a}, (isSlice_def τ {a}).mpr ⟨isClosed_singleton, isSpacelike_singleton τ a⟩⟩,
    ⟨{b}, (isSlice_def τ {b}).mpr ⟨isClosed_singleton, isSpacelike_singleton τ b⟩⟩, fun h ↦ ?_⟩
  exact (isSpacelike_def τ _).mp h.isSpacelike a (Or.inl rfl) b (Or.inr rfl) hab hprec

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, union of morphisms fails the
interchange law on endomorphisms in `Slice`. -/
theorem exists_slice_union_interchange_failure
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ∃ (A : SliceObj τ) (S S' T T' : A ⟶ A),
      (S'.curves ∪ T'.curves) ∩ (S.curves ∪ T.curves) ≠
        (S'.curves ∩ S.curves) ∪ (T'.curves ∩ T.curves) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨γ, hγ, -⟩ := exists_causalCurve_mem_not_mem τ isClosed_empty (notMem_empty x₀)
  let A : SliceObj τ :=
    ⟨{x₀}, (isSlice_def τ {x₀}).mpr ⟨isClosed_singleton, isSpacelike_singleton τ x₀⟩⟩
  let S : A ⟶ A :=
    ⟨{γ}, singleton_subset_iff.mpr (curvesThrough_subset_curvesThroughThen_self τ {x₀} hγ)⟩
  refine ⟨A, S, SliceHom.empty A A, SliceHom.empty A A, S, fun heq ↦ ?_⟩
  have hmem : γ ∈ ((SliceHom.empty A A).curves ∪ S.curves) ∩
      (S.curves ∪ (SliceHom.empty A A).curves) := ⟨Or.inr rfl, Or.inl rfl⟩
  rw [heq] at hmem
  simp only [SliceHom.empty_curves, inter_empty, empty_inter, union_empty,
    mem_empty_iff_false] at hmem

/-- On any nonempty complete boundaryless time-oriented spacetime, union of morphisms fails the
interchange law on endomorphisms in `Space`. -/
theorem exists_space_union_interchange_failure
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) :
    ∃ (A : SpaceObj τ) (S S' T T' : A ⟶ A),
      (S'.curves ∪ T'.curves) ∩ (S.curves ∪ T.curves) ≠
        (S'.curves ∩ S.curves) ∪ (T'.curves ∩ T.curves) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨γ, hγ, -⟩ := exists_causalCurve_mem_not_mem τ isClosed_empty (notMem_empty x₀)
  let A : SpaceObj τ := ⟨{x₀}⟩
  let S : A ⟶ A :=
    ⟨{γ}, singleton_subset_iff.mpr (curvesThrough_subset_curvesThroughThen_self τ {x₀} hγ)⟩
  refine ⟨A, S, SpaceHom.empty A A, SpaceHom.empty A A, S, fun heq ↦ ?_⟩
  have hmem : γ ∈ ((SpaceHom.empty A A).curves ∪ S.curves) ∩
      (S.curves ∪ (SpaceHom.empty A A).curves) := ⟨Or.inr rfl, Or.inl rfl⟩
  rw [heq] at hmem
  simp only [SpaceHom.empty_curves, inter_empty, empty_inter, union_empty,
    mem_empty_iff_false] at hmem

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, no bifunctor
`Slice × Slice ⥤ Slice` can act on morphisms by set-theoretic union. -/
theorem not_exists_union_bifunctor_slice
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ¬ ∃ F : SliceObj τ × SliceObj τ ⥤ SliceObj τ,
      ∀ {X₁ X₂ Y₁ Y₂ : SliceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (F.map ((S, T) : (X₁, Y₁) ⟶ (X₂, Y₂))).curves = S.curves ∪ T.curves := by
  rintro ⟨F, hF⟩
  obtain ⟨A, S, S', T, T', hne⟩ := exists_slice_union_interchange_failure τ
  have hcomp := congrArg SliceHom.curves
    (F.map_comp ((S', T') : (A, A) ⟶ (A, A)) ((S, T) : (A, A) ⟶ (A, A)))
  change (F.map (((S' ≫ S, T' ≫ T) : (A, A) ⟶ (A, A)))).curves =
    (F.map ((S', T') : (A, A) ⟶ (A, A)) ≫ F.map ((S, T) : (A, A) ⟶ (A, A))).curves at hcomp
  rw [hF (S' ≫ S) (T' ≫ T), SliceHom.comp_curves, SliceHom.comp_curves,
    SliceHom.comp_curves, hF S' T', hF S T] at hcomp
  exact hne hcomp.symm

/-- On any nonempty complete boundaryless time-oriented spacetime, no bifunctor
`Space × Space ⥤ Space` can act on morphisms by set-theoretic union. -/
theorem not_exists_union_bifunctor_space
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) :
    ¬ ∃ F : SpaceObj τ × SpaceObj τ ⥤ SpaceObj τ,
      ∀ {X₁ X₂ Y₁ Y₂ : SpaceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (F.map ((S, T) : (X₁, Y₁) ⟶ (X₂, Y₂))).curves = S.curves ∪ T.curves := by
  rintro ⟨F, hF⟩
  obtain ⟨A, S, S', T, T', hne⟩ := exists_space_union_interchange_failure τ
  have hcomp := congrArg SpaceHom.curves
    (F.map_comp ((S', T') : (A, A) ⟶ (A, A)) ((S, T) : (A, A) ⟶ (A, A)))
  change (F.map (((S' ≫ S, T' ≫ T) : (A, A) ⟶ (A, A)))).curves =
    (F.map ((S', T') : (A, A) ⟶ (A, A)) ≫ F.map ((S, T) : (A, A) ⟶ (A, A))).curves at hcomp
  rw [hF (S' ≫ S) (T' ≫ T), SpaceHom.comp_curves, SpaceHom.comp_curves,
    SpaceHom.comp_curves, hF S' T', hF S T] at hcomp
  exact hne hcomp.symm

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, there exist disjoint
causally connected slices `A` and `B` for which `1_A ∩ 1_B ≠ 1_{A ∩ B}` in `Slice`. -/
theorem exists_slices_inter_identity_failure
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ∃ A B : SliceObj τ,
      let AB : SliceObj τ := ⟨A.carrier ∩ B.carrier, isSlice_inter A.isSlice B.isSlice⟩
      A.carrier ∩ B.carrier = ∅ ∧
      (curvesThroughThen τ A.carrier B.carrier).Nonempty ∧
      ((𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves).Nonempty ∧
      (𝟙 AB : AB ⟶ AB).curves = ∅ ∧
      (𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves ≠ (𝟙 AB : AB ⟶ AB).curves := by
  obtain ⟨a, b, γ, hab, -, hγ⟩ := exists_causalCurve_distinct_endpoints τ
  let A : SliceObj τ :=
    ⟨{a}, (isSlice_def τ {a}).mpr ⟨isClosed_singleton, isSpacelike_singleton τ a⟩⟩
  let B : SliceObj τ :=
    ⟨{b}, (isSlice_def τ {b}).mpr ⟨isClosed_singleton, isSpacelike_singleton τ b⟩⟩
  let AB : SliceObj τ := ⟨A.carrier ∩ B.carrier, isSlice_inter A.isSlice B.isSlice⟩
  have hinter : A.carrier ∩ B.carrier = ∅ := by
    ext x
    simp only [A, B, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact hab
  have hnonempty : ((𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves).Nonempty :=
    ⟨γ, curvesThroughThen_subset_left τ {a} {b} hγ,
      curvesThroughThen_subset_right τ {a} {b} hγ⟩
  have hid_empty : (𝟙 AB : AB ⟶ AB).curves = ∅ := by
    simp only [SliceHom.id_curves, AB, hinter, curvesThrough_empty]
  refine ⟨A, B, hinter, ⟨γ, hγ⟩, hnonempty, hid_empty, fun heq ↦ ?_⟩
  rw [heq, hid_empty] at hnonempty
  exact not_nonempty_empty hnonempty

/-- On any nonempty complete boundaryless time-oriented spacetime, there exist disjoint causally
connected regions `A` and `B` for which `1_A ∩ 1_B ≠ 1_{A ∩ B}` in `Space`. -/
theorem exists_spaces_inter_identity_failure
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) :
    ∃ A B : SpaceObj τ,
      let AB : SpaceObj τ := ⟨A.carrier ∩ B.carrier⟩
      A.carrier ∩ B.carrier = ∅ ∧
      (curvesThroughThen τ A.carrier B.carrier).Nonempty ∧
      ((𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves).Nonempty ∧
      (𝟙 AB : AB ⟶ AB).curves = ∅ ∧
      (𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves ≠ (𝟙 AB : AB ⟶ AB).curves := by
  obtain ⟨a, b, γ, hab, -, hγ⟩ := exists_causalCurve_distinct_endpoints τ
  let A : SpaceObj τ := ⟨{a}⟩
  let B : SpaceObj τ := ⟨{b}⟩
  let AB : SpaceObj τ := ⟨A.carrier ∩ B.carrier⟩
  have hinter : A.carrier ∩ B.carrier = ∅ := by
    ext x
    simp only [A, B, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact hab
  have hnonempty : ((𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves).Nonempty :=
    ⟨γ, curvesThroughThen_subset_left τ {a} {b} hγ,
      curvesThroughThen_subset_right τ {a} {b} hγ⟩
  have hid_empty : (𝟙 AB : AB ⟶ AB).curves = ∅ := by
    simp only [SpaceHom.id_curves, AB, hinter, curvesThrough_empty]
  refine ⟨A, B, hinter, ⟨γ, hγ⟩, hnonempty, hid_empty, fun heq ↦ ?_⟩
  rw [heq, hid_empty] at hnonempty
  exact not_nonempty_empty hnonempty

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, no bifunctor
`Slice × Slice ⥤ Slice` can act on objects and morphisms by intersection. -/
theorem not_exists_inter_bifunctor_slice
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ¬ ∃ F : SliceObj τ × SliceObj τ ⥤ SliceObj τ,
      (∀ A B : SliceObj τ, (F.obj (A, B)).carrier = A.carrier ∩ B.carrier) ∧
      (∀ {X₁ X₂ Y₁ Y₂ : SliceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (F.map ((S, T) : (X₁, Y₁) ⟶ (X₂, Y₂))).curves = S.curves ∩ T.curves) := by
  rintro ⟨F, hobj, hmap⟩
  obtain ⟨A, B, hinter, -, -, hid_empty, hne⟩ := exists_slices_inter_identity_failure τ
  have hid := congrArg SliceHom.curves (F.map_id (A, B))
  change (F.map (((𝟙 A : A ⟶ A), (𝟙 B : B ⟶ B)) : (A, B) ⟶ (A, B))).curves =
    (𝟙 (F.obj (A, B)) : F.obj (A, B) ⟶ F.obj (A, B)).curves at hid
  rw [hmap (𝟙 A) (𝟙 B), SliceHom.id_curves (F.obj (A, B)), hobj A B, hinter,
    curvesThrough_empty] at hid
  exact hne (hid.trans hid_empty.symm)

/-- On any nonempty complete boundaryless time-oriented spacetime, no bifunctor
`Space × Space ⥤ Space` can act on objects and morphisms by intersection. -/
theorem not_exists_inter_bifunctor_space
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) :
    ¬ ∃ F : SpaceObj τ × SpaceObj τ ⥤ SpaceObj τ,
      (∀ A B : SpaceObj τ, (F.obj (A, B)).carrier = A.carrier ∩ B.carrier) ∧
      (∀ {X₁ X₂ Y₁ Y₂ : SpaceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (F.map ((S, T) : (X₁, Y₁) ⟶ (X₂, Y₂))).curves = S.curves ∩ T.curves) := by
  rintro ⟨F, hobj, hmap⟩
  obtain ⟨A, B, hinter, -, -, hid_empty, hne⟩ := exists_spaces_inter_identity_failure τ
  have hid := congrArg SpaceHom.curves (F.map_id (A, B))
  change (F.map (((𝟙 A : A ⟶ A), (𝟙 B : B ⟶ B)) : (A, B) ⟶ (A, B))).curves =
    (𝟙 (F.obj (A, B)) : F.obj (A, B) ⟶ F.obj (A, B)).curves at hid
  rw [hmap (𝟙 A) (𝟙 B), SpaceHom.id_curves (F.obj (A, B)), hobj A B, hinter,
    curvesThrough_empty] at hid
  exact hne (hid.trans hid_empty.symm)

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, `Slice` admits no
`MonoidalCategory` structure whose object tensor is set-theoretic union. -/
theorem not_exists_monoidal_union_slice_obj
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ¬ ∃ M : MonoidalCategory (SliceObj τ),
      ∀ A B : SliceObj τ, (M.tensorObj A B).carrier = A.carrier ∪ B.carrier := by
  rintro ⟨M, hobj⟩
  obtain ⟨A, B, hnot⟩ := exists_slices_not_isSlice_union τ
  exact hnot (hobj A B ▸ (M.tensorObj A B).isSlice)

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, `Slice` admits no
`MonoidalCategory` structure whose morphism tensor acts by set-theoretic union. -/
theorem not_exists_monoidal_union_slice_hom
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ¬ ∃ M : MonoidalCategory (SliceObj τ),
      ∀ {X₁ X₂ Y₁ Y₂ : SliceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (M.tensorHom S T).curves = S.curves ∪ T.curves := by
  rintro ⟨M, hmap⟩
  obtain ⟨A, S, S', T, T', hne⟩ := exists_slice_union_interchange_failure τ
  have hcomp := congrArg SliceHom.curves (M.tensorHom_comp_tensorHom S' T' S T)
  change (M.tensorHom S' T' ≫ M.tensorHom S T).curves =
    (M.tensorHom (S' ≫ S) (T' ≫ T)).curves at hcomp
  rw [SliceHom.comp_curves, hmap S' T', hmap S T, hmap (S' ≫ S) (T' ≫ T),
    SliceHom.comp_curves, SliceHom.comp_curves] at hcomp
  exact hne hcomp

/-- On any nonempty complete boundaryless time-oriented spacetime, `Space` admits no
`MonoidalCategory` structure whose morphism tensor acts by set-theoretic union. -/
theorem not_exists_monoidal_union_space
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) :
    ¬ ∃ M : MonoidalCategory (SpaceObj τ),
      ∀ {X₁ X₂ Y₁ Y₂ : SpaceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (M.tensorHom S T).curves = S.curves ∪ T.curves := by
  rintro ⟨M, hmap⟩
  obtain ⟨A, S, S', T, T', hne⟩ := exists_space_union_interchange_failure τ
  have hcomp := congrArg SpaceHom.curves (M.tensorHom_comp_tensorHom S' T' S T)
  change (M.tensorHom S' T' ≫ M.tensorHom S T).curves =
    (M.tensorHom (S' ≫ S) (T' ≫ T)).curves at hcomp
  rw [SpaceHom.comp_curves, hmap S' T', hmap S T, hmap (S' ≫ S) (T' ≫ T),
    SpaceHom.comp_curves, SpaceHom.comp_curves] at hcomp
  exact hne hcomp

/-- On any nonempty complete boundaryless `T1` time-oriented spacetime, `Slice` admits no
`MonoidalCategory` structure whose object and morphism tensors act by set-theoretic
intersection. -/
theorem not_exists_monoidal_inter_slice
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X] [T1Space X]
    (τ : TimeOrientation g) :
    ¬ ∃ M : MonoidalCategory (SliceObj τ),
      (∀ A B : SliceObj τ, (M.tensorObj A B).carrier = A.carrier ∩ B.carrier) ∧
      (∀ {X₁ X₂ Y₁ Y₂ : SliceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (M.tensorHom S T).curves = S.curves ∩ T.curves) := by
  rintro ⟨M, hobj, hmap⟩
  obtain ⟨A, B, hinter, -, -, hid_empty, hne⟩ := exists_slices_inter_identity_failure τ
  have hid := congrArg SliceHom.curves (M.id_tensorHom_id A B)
  change (M.tensorHom (𝟙 A) (𝟙 B)).curves =
    (𝟙 (M.tensorObj A B) : M.tensorObj A B ⟶ M.tensorObj A B).curves at hid
  rw [hmap (𝟙 A) (𝟙 B), SliceHom.id_curves (M.tensorObj A B), hobj A B, hinter,
    curvesThrough_empty] at hid
  exact hne (hid.trans hid_empty.symm)

/-- On any nonempty complete boundaryless time-oriented spacetime, `Space` admits no
`MonoidalCategory` structure whose object and morphism tensors act by set-theoretic
intersection. -/
theorem not_exists_monoidal_inter_space
    [Nonempty X] [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) :
    ¬ ∃ M : MonoidalCategory (SpaceObj τ),
      (∀ A B : SpaceObj τ, (M.tensorObj A B).carrier = A.carrier ∩ B.carrier) ∧
      (∀ {X₁ X₂ Y₁ Y₂ : SpaceObj τ} (S : X₁ ⟶ X₂) (T : Y₁ ⟶ Y₂),
        (M.tensorHom S T).curves = S.curves ∩ T.curves) := by
  rintro ⟨M, hobj, hmap⟩
  obtain ⟨A, B, hinter, -, -, hid_empty, hne⟩ := exists_spaces_inter_identity_failure τ
  have hid := congrArg SpaceHom.curves (M.id_tensorHom_id A B)
  change (M.tensorHom (𝟙 A) (𝟙 B)).curves =
    (𝟙 (M.tensorObj A B) : M.tensorObj A B ⟶ M.tensorObj A B).curves at hid
  rw [hmap (𝟙 A) (𝟙 B), SpaceHom.id_curves (M.tensorObj A B), hobj A B, hinter,
    curvesThrough_empty] at hid
  exact hne (hid.trans hid_empty.symm)

end Categories

/-! ### 5. 2D Minkowski Counterexamples: Equalizers, Coequalizers, and Non-Monoidality -/

noncomputable section MinkowskiCounterexamples

/-- The singleton slice `{(0, 0)}` in 2D Minkowski space. -/
@[expose] def minkowskiOriginSlice : SliceObj minkowskiTimeOrientation2 :=
  ⟨{((0 : ℝ), (0 : ℝ))}, isSlice_minkowski_singleton (0, 0)⟩

/-- The singleton slice `{(0, 1)}` in 2D Minkowski space. -/
@[expose] def minkowskiUnitTimeSlice : SliceObj minkowskiTimeOrientation2 :=
  ⟨{((0 : ℝ), (1 : ℝ))}, isSlice_minkowski_singleton (0, 1)⟩

/-- The vertical curve `t ↦ (0, t)` on `[0, 1]` passing through `(0, 0)` and then `(0, 1)`. -/
@[expose] def minkowskiCurve01 : CausalCurve minkowskiTimeOrientation2 :=
  minkowskiVerticalCurve 0 0 1 zero_lt_one

/-- The vertical curve `t ↦ (0, t)` on `[0, 1/2]` passing through `(0, 0)` but not `(0, 1)`. -/
@[expose] def minkowskiCurve0Half : CausalCurve minkowskiTimeOrientation2 :=
  minkowskiVerticalCurve 0 0 (1 / 2) (by norm_num)

/-- The vertical curve `t ↦ (0, t)` on `[1/2, 1]` passing through `(0, 1)` but not `(0, 0)`. -/
@[expose] def minkowskiCurveHalf1 : CausalCurve minkowskiTimeOrientation2 :=
  minkowskiVerticalCurve 0 (1 / 2) 1 (by norm_num)

theorem minkowskiCurve01_mem_curvesThroughThen :
    minkowskiCurve01 ∈ curvesThroughThen minkowskiTimeOrientation2
      {((0 : ℝ), (0 : ℝ))} {((0 : ℝ), (1 : ℝ))} := by
  rw [minkowskiCurve01, minkowskiVerticalCurve_mem_curvesThroughThen]
  exact ⟨⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩,
    fun q hq _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one, hq.1, rfl⟩⟩

theorem minkowskiCurve0Half_mem_origin :
    minkowskiCurve0Half ∈ curvesThrough minkowskiTimeOrientation2 {((0 : ℝ), (0 : ℝ))} := by
  rw [minkowskiCurve0Half, minkowskiVerticalCurve_mem_curvesThrough]
  exact ⟨0, left_mem_Icc.mpr (by norm_num), rfl⟩

theorem minkowskiCurve0Half_not_mem_unitTime :
    minkowskiCurve0Half ∉ curvesThrough minkowskiTimeOrientation2 {((0 : ℝ), (1 : ℝ))} := by
  rw [minkowskiCurve0Half, minkowskiVerticalCurve_mem_curvesThrough]
  rintro ⟨q, hq, hq1⟩; have h2 : q = 1 := congrArg Prod.snd hq1; linarith [hq.2]

theorem minkowskiCurveHalf1_mem_unitTime :
    minkowskiCurveHalf1 ∈ curvesThrough minkowskiTimeOrientation2 {((0 : ℝ), (1 : ℝ))} := by
  rw [minkowskiCurveHalf1, minkowskiVerticalCurve_mem_curvesThrough]
  exact ⟨1, right_mem_Icc.mpr (by norm_num), rfl⟩

theorem minkowskiCurveHalf1_not_mem_origin :
    minkowskiCurveHalf1 ∉ curvesThrough minkowskiTimeOrientation2 {((0 : ℝ), (0 : ℝ))} := by
  rw [minkowskiCurveHalf1, minkowskiVerticalCurve_mem_curvesThrough]
  rintro ⟨q, hq, hq0⟩; have h2 : q = 0 := congrArg Prod.snd hq0; linarith [hq.1]

theorem minkowskiCurve01_ne_minkowskiCurve0Half : minkowskiCurve01 ≠ minkowskiCurve0Half :=
  minkowskiVerticalCurve_ne_of_snd_ne zero_lt_one (by norm_num) (by norm_num)

/-- The singleton morphism `{minkowskiCurve01} : {(0, 0)} ⟶ {(0, 1)}` in `SliceObj`. -/
@[expose] def minkowskiVerticalSingletonHom : minkowskiOriginSlice ⟶ minkowskiUnitTimeSlice :=
  ⟨{minkowskiCurve01}, singleton_subset_iff.mpr minkowskiCurve01_mem_curvesThroughThen⟩

@[simp] theorem minkowskiVerticalSingletonHom_curves :
    minkowskiVerticalSingletonHom.curves = {minkowskiCurve01} := rfl

private theorem minkowskiCurve0Half_mem_selfThen :
    minkowskiCurve0Half ∈ curvesThroughThen minkowskiTimeOrientation2
      minkowskiOriginSlice.carrier minkowskiOriginSlice.carrier :=
  curvesThrough_subset_curvesThroughThen_self _ _ minkowskiCurve0Half_mem_origin

private theorem minkowskiCurveHalf1_mem_selfThen :
    minkowskiCurveHalf1 ∈ curvesThroughThen minkowskiTimeOrientation2
      minkowskiUnitTimeSlice.carrier minkowskiUnitTimeSlice.carrier :=
  curvesThrough_subset_curvesThroughThen_self _ _ minkowskiCurveHalf1_mem_unitTime

/-- The candidate formula `C[A, B] \ (f Δ g)` is not a weak equalizer on
`minkowskiVerticalSingletonHom` and `∅`, because `{minkowskiCurve0Half}` equalizes them while
`minkowskiCurve0Half ∉ C[{(0, 0)}, {(0, 1)}]`. -/
theorem paperEqualizerFormula_not_weakEqualizer :
    ∃ h : minkowskiOriginSlice ⟶ minkowskiOriginSlice,
      h ≫ minkowskiVerticalSingletonHom = h ≫ SliceHom.empty _ _ ∧
      ¬ (h.curves ⊆ curvesThroughThen minkowskiTimeOrientation2
          minkowskiOriginSlice.carrier minkowskiUnitTimeSlice.carrier \
            (minkowskiVerticalSingletonHom.curves ∆
              (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice).curves)) := by
  let h : minkowskiOriginSlice ⟶ minkowskiOriginSlice :=
    ⟨{minkowskiCurve0Half}, singleton_subset_iff.mpr minkowskiCurve0Half_mem_selfThen⟩
  refine ⟨h, ?_, fun hsub ↦ ?_⟩
  · ext γ
    simp only [h, SliceHom.comp_curves, minkowskiVerticalSingletonHom_curves,
      SliceHom.empty_curves, mem_inter_iff, mem_singleton_iff, inter_empty, mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl heq; exact minkowskiCurve01_ne_minkowskiCurve0Half heq.symm
  · exact minkowskiCurve0Half_not_mem_unitTime
      (curvesThroughThen_subset_right minkowskiTimeOrientation2
        minkowskiOriginSlice.carrier minkowskiUnitTimeSlice.carrier
        (hsub (mem_singleton minkowskiCurve0Half)).1)

private theorem minkowskiCurve01_mem_of_curve0Half {E : Set (ℝ × ℝ)}
    (h : minkowskiCurve0Half ∈ curvesThrough minkowskiTimeOrientation2 E) :
    minkowskiCurve01 ∈ curvesThrough minkowskiTimeOrientation2 E := by
  rw [minkowskiCurve0Half, minkowskiVerticalCurve_mem_curvesThrough] at h; obtain ⟨t, ht, htE⟩ := h
  rw [minkowskiCurve01, minkowskiVerticalCurve_mem_curvesThrough]
  exact ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, htE⟩

private theorem minkowskiCurve01_mem_of_curveHalf1 {Q : Set (ℝ × ℝ)}
    (h : minkowskiCurveHalf1 ∈ curvesThrough minkowskiTimeOrientation2 Q) :
    minkowskiCurve01 ∈ curvesThrough minkowskiTimeOrientation2 Q := by
  rw [minkowskiCurveHalf1, minkowskiVerticalCurve_mem_curvesThrough] at h; obtain ⟨t, ht, htQ⟩ := h
  rw [minkowskiCurve01, minkowskiVerticalCurve_mem_curvesThrough]
  exact ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩, htQ⟩

private theorem minkowskiCurve0Half_comp_eq_empty :
    ({minkowskiCurve0Half} ∩ ({minkowskiCurve01} : Set (CausalCurve minkowskiTimeOrientation2))) =
      {minkowskiCurve0Half} ∩ ∅ := by
  ext γ; simp only [mem_inter_iff, mem_singleton_iff, inter_empty, mem_empty_iff_false, iff_false,
    not_and]; rintro rfl heq; exact minkowskiCurve01_ne_minkowskiCurve0Half heq.symm

private theorem minkowskiCurveHalf1_comp_eq_empty :
    ({minkowskiCurve01} : Set (CausalCurve minkowskiTimeOrientation2)) ∩ {minkowskiCurveHalf1} =
      ∅ ∩ {minkowskiCurveHalf1} := by
  ext γ; simp only [mem_inter_iff, mem_singleton_iff, empty_inter, mem_empty_iff_false, iff_false,
    not_and]; rintro rfl heq
  exact minkowskiCurveHalf1_not_mem_origin
    (heq ▸ curvesThroughThen_subset_left minkowskiTimeOrientation2 _ _
      minkowskiCurve01_mem_curvesThroughThen)

/-- The parallel pair `f = {minkowskiCurve01}`, `g = ∅ : {(0, 0)} ⟶ {(0, 1)}` has no equalizer
in `SliceObj minkowskiTimeOrientation2`. -/
theorem not_hasEqualizer_slice_minkowski :
    ¬ HasEqualizer minkowskiVerticalSingletonHom
        (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice) := by
  intro hEq
  let ι := equalizer.ι minkowskiVerticalSingletonHom
    (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice)
  have hnot01 : minkowskiCurve01 ∉ ι.curves := fun h01 ↦ by
    have hcond := congrArg (fun m ↦ minkowskiCurve01 ∈ m.curves) (equalizer.condition
      minkowskiVerticalSingletonHom (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice))
    simp only [SliceHom.comp_curves, minkowskiVerticalSingletonHom_curves,
      SliceHom.empty_curves, mem_inter_iff, mem_singleton_iff, inter_empty,
      mem_empty_iff_false, eq_iff_iff] at hcond
    exact hcond.mp ⟨h01, trivial⟩
  let h0 : minkowskiOriginSlice ⟶ minkowskiOriginSlice :=
    ⟨{minkowskiCurve0Half}, singleton_subset_iff.mpr minkowskiCurve0Half_mem_selfThen⟩
  have hh0 : h0 ≫ minkowskiVerticalSingletonHom =
      h0 ≫ SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice :=
    SliceObj.hom_ext minkowskiCurve0Half_comp_eq_empty
  have hmem_half : minkowskiCurve0Half ∈ ι.curves := by
    have h1 := congrArg (fun m ↦ minkowskiCurve0Half ∈ m.curves) (equalizer.lift_ι h0 hh0)
    simp only [SliceHom.comp_curves, mem_inter_iff, h0, mem_singleton_iff, eq_iff_iff] at h1
    exact (h1.mpr trivial).2
  rw [slice_mono_curves_eq ι] at hmem_half hnot01
  exact hnot01 (minkowskiCurve01_mem_of_curve0Half hmem_half)

/-- The parallel pair `f = {minkowskiCurve01}`, `g = ∅ : {(0, 0)} ⟶ {(0, 1)}` has no coequalizer
in `SliceObj minkowskiTimeOrientation2`. -/
theorem not_hasCoequalizer_slice_minkowski :
    ¬ HasCoequalizer minkowskiVerticalSingletonHom
        (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice) := by
  intro hCoeq
  let π := coequalizer.π minkowskiVerticalSingletonHom
    (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice)
  have hnot01 : minkowskiCurve01 ∉ π.curves := fun h01 ↦ by
    have hcond := congrArg (fun m ↦ minkowskiCurve01 ∈ m.curves) (coequalizer.condition
      minkowskiVerticalSingletonHom (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice))
    simp only [SliceHom.comp_curves, minkowskiVerticalSingletonHom_curves,
      SliceHom.empty_curves, mem_inter_iff, mem_singleton_iff, empty_inter,
      mem_empty_iff_false, eq_iff_iff] at hcond
    exact hcond.mp ⟨trivial, h01⟩
  let h1 : minkowskiUnitTimeSlice ⟶ minkowskiUnitTimeSlice :=
    ⟨{minkowskiCurveHalf1}, singleton_subset_iff.mpr minkowskiCurveHalf1_mem_selfThen⟩
  have hh1 : minkowskiVerticalSingletonHom ≫ h1 =
      SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice ≫ h1 :=
    SliceObj.hom_ext minkowskiCurveHalf1_comp_eq_empty
  have hmem_half : minkowskiCurveHalf1 ∈ π.curves := by
    have h2 := congrArg (fun m ↦ minkowskiCurveHalf1 ∈ m.curves) (coequalizer.π_desc h1 hh1)
    simp only [SliceHom.comp_curves, mem_inter_iff, h1, mem_singleton_iff, eq_iff_iff] at h2
    exact (h2.mpr trivial).1
  rw [slice_epi_curves_eq π] at hmem_half hnot01
  exact hnot01 (minkowskiCurve01_mem_of_curveHalf1 hmem_half)

/-- The parallel pair `f = {minkowskiCurve01}`, `g = ∅ : {(0, 0)} ⟶ {(0, 1)}` has no equalizer
in `SpaceObj minkowskiTimeOrientation2`. -/
theorem not_hasEqualizer_space_minkowski :
    ¬ HasEqualizer
        ((sliceToSpace minkowskiTimeOrientation2).map minkowskiVerticalSingletonHom)
        ((sliceToSpace minkowskiTimeOrientation2).map
          (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice)) := by
  intro hEq
  let fS := (sliceToSpace minkowskiTimeOrientation2).map minkowskiVerticalSingletonHom
  let gS := (sliceToSpace minkowskiTimeOrientation2).map
    (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice)
  let ι := equalizer.ι fS gS
  have hnot01 : minkowskiCurve01 ∉ ι.curves := fun h01 ↦ by
    have hcond := congrArg (fun m ↦ minkowskiCurve01 ∈ m.curves) (equalizer.condition fS gS)
    simp only [fS, gS, SpaceHom.comp_curves, sliceToSpace_map_curves,
      minkowskiVerticalSingletonHom_curves, SliceHom.empty_curves, mem_inter_iff,
      mem_singleton_iff, inter_empty, mem_empty_iff_false, eq_iff_iff] at hcond
    exact hcond.mp ⟨h01, trivial⟩
  let h0 : (sliceToSpace minkowskiTimeOrientation2).obj minkowskiOriginSlice ⟶
      (sliceToSpace minkowskiTimeOrientation2).obj minkowskiOriginSlice :=
    ⟨{minkowskiCurve0Half}, singleton_subset_iff.mpr minkowskiCurve0Half_mem_selfThen⟩
  have hh0 : h0 ≫ fS = h0 ≫ gS := SpaceObj.hom_ext minkowskiCurve0Half_comp_eq_empty
  have hmem_half : minkowskiCurve0Half ∈ ι.curves := by
    have h1 := congrArg (fun m ↦ minkowskiCurve0Half ∈ m.curves) (equalizer.lift_ι h0 hh0)
    simp only [SpaceHom.comp_curves, mem_inter_iff, h0, mem_singleton_iff, eq_iff_iff] at h1
    exact (h1.mpr trivial).2
  rw [space_mono_curves_eq ι] at hmem_half hnot01
  exact hnot01 (minkowskiCurve01_mem_of_curve0Half hmem_half)

/-- The parallel pair `f = {minkowskiCurve01}`, `g = ∅ : {(0, 0)} ⟶ {(0, 1)}` has no coequalizer
in `SpaceObj minkowskiTimeOrientation2`. -/
theorem not_hasCoequalizer_space_minkowski :
    ¬ HasCoequalizer
        ((sliceToSpace minkowskiTimeOrientation2).map minkowskiVerticalSingletonHom)
        ((sliceToSpace minkowskiTimeOrientation2).map
          (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice)) := by
  intro hCoeq
  let fS := (sliceToSpace minkowskiTimeOrientation2).map minkowskiVerticalSingletonHom
  let gS := (sliceToSpace minkowskiTimeOrientation2).map
    (SliceHom.empty minkowskiOriginSlice minkowskiUnitTimeSlice)
  let π := coequalizer.π fS gS
  have hnot01 : minkowskiCurve01 ∉ π.curves := fun h01 ↦ by
    have hcond := congrArg (fun m ↦ minkowskiCurve01 ∈ m.curves) (coequalizer.condition fS gS)
    simp only [fS, gS, SpaceHom.comp_curves, sliceToSpace_map_curves,
      minkowskiVerticalSingletonHom_curves, SliceHom.empty_curves, mem_inter_iff,
      mem_singleton_iff, empty_inter, mem_empty_iff_false, eq_iff_iff] at hcond
    exact hcond.mp ⟨trivial, h01⟩
  let h1 : (sliceToSpace minkowskiTimeOrientation2).obj minkowskiUnitTimeSlice ⟶
      (sliceToSpace minkowskiTimeOrientation2).obj minkowskiUnitTimeSlice :=
    ⟨{minkowskiCurveHalf1}, singleton_subset_iff.mpr minkowskiCurveHalf1_mem_selfThen⟩
  have hh1 : fS ≫ h1 = gS ≫ h1 := SpaceObj.hom_ext minkowskiCurveHalf1_comp_eq_empty
  have hmem_half : minkowskiCurveHalf1 ∈ π.curves := by
    have h2 := congrArg (fun m ↦ minkowskiCurveHalf1 ∈ m.curves) (coequalizer.π_desc h1 hh1)
    simp only [SpaceHom.comp_curves, mem_inter_iff, h1, mem_singleton_iff, eq_iff_iff] at h2
    exact (h2.mpr trivial).1
  rw [space_epi_curves_eq π] at hmem_half hnot01
  exact hnot01 (minkowskiCurve01_mem_of_curveHalf1 hmem_half)

/-! ### 6. Non-Monoidality Under Union and Intersection -/

/-- In 2D Minkowski space, the union of two slices need not be a slice. -/
theorem exists_slices_not_isSlice_union_minkowski :
    ∃ A B : SliceObj minkowskiTimeOrientation2,
      ¬ IsSlice minkowskiTimeOrientation2 (A.carrier ∪ B.carrier) :=
  ⟨minkowskiOriginSlice, minkowskiUnitTimeSlice,
    fun h ↦ not_isJointlySpacelike_minkowski_vertical
      ((isJointlySpacelike_def _ _ _).mpr h.isSpacelike)⟩

/-- Union of morphisms fails bifunctoriality (interchange law) even on endomorphisms of
`{(0, 0)}` in 2D Minkowski space, ruling out a union monoidal structure on `Slice`. -/
theorem exists_slice_union_interchange_failure_minkowski :
    ∃ (A : SliceObj minkowskiTimeOrientation2) (S S' T T' : A ⟶ A),
      (S'.curves ∪ T'.curves) ∩ (S.curves ∪ T.curves) ≠
        (S'.curves ∩ S.curves) ∪ (T'.curves ∩ T.curves) := by
  let S : minkowskiOriginSlice ⟶ minkowskiOriginSlice :=
    ⟨{minkowskiCurve01}, singleton_subset_iff.mpr
      (curvesThrough_subset_curvesThroughThen_self _ _
        (curvesThroughThen_subset_left minkowskiTimeOrientation2 _ _
          minkowskiCurve01_mem_curvesThroughThen))⟩
  refine ⟨minkowskiOriginSlice, S, SliceHom.empty _ _, SliceHom.empty _ _, S, fun heq ↦ ?_⟩
  have hmem : minkowskiCurve01 ∈
      ((SliceHom.empty minkowskiOriginSlice minkowskiOriginSlice).curves ∪ S.curves) ∩
        (S.curves ∪ (SliceHom.empty minkowskiOriginSlice minkowskiOriginSlice).curves) :=
    ⟨Or.inr rfl, Or.inl rfl⟩
  rw [heq] at hmem; simp [S] at hmem

/-- Union of morphisms also fails the interchange law in `SpaceObj minkowskiTimeOrientation2`. -/
theorem exists_space_union_interchange_failure_minkowski :
    ∃ (A : SpaceObj minkowskiTimeOrientation2) (S S' T T' : A ⟶ A),
      (S'.curves ∪ T'.curves) ∩ (S.curves ∪ T.curves) ≠
        (S'.curves ∩ S.curves) ∪ (T'.curves ∩ T.curves) := by
  obtain ⟨A, S, S', T, T', hne⟩ := exists_slice_union_interchange_failure_minkowski
  exact ⟨(sliceToSpace _).obj A, (sliceToSpace _).map S, (sliceToSpace _).map S',
    (sliceToSpace _).map T, (sliceToSpace _).map T', hne⟩

/-- Intersection fails to preserve identities on `Slice` in 2D Minkowski space: for `A = {(0, 0)}`
and `B = {(0, 1)}`, `1_A ∩ 1_B ≠ 1_{A ∩ B}`. -/
theorem slice_inter_identity_failure_minkowski :
    let A := minkowskiOriginSlice
    let B := minkowskiUnitTimeSlice
    let AB : SliceObj minkowskiTimeOrientation2 :=
      ⟨A.carrier ∩ B.carrier, isSlice_inter A.isSlice B.isSlice⟩
    (𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves ≠ (𝟙 AB : AB ⟶ AB).curves := by
  intro A B AB heq
  have hA : minkowskiCurve01 ∈ (𝟙 A : A ⟶ A).curves :=
    curvesThroughThen_subset_left minkowskiTimeOrientation2 _ _
      minkowskiCurve01_mem_curvesThroughThen
  have hB : minkowskiCurve01 ∈ (𝟙 B : B ⟶ B).curves :=
    curvesThroughThen_subset_right minkowskiTimeOrientation2 _ _
      minkowskiCurve01_mem_curvesThroughThen
  have hmem : minkowskiCurve01 ∈ (𝟙 AB : AB ⟶ AB).curves := heq ▸ ⟨hA, hB⟩
  have hAB_empty : AB.carrier = ∅ := by
    ext p; simp only [AB, A, B, minkowskiOriginSlice, minkowskiUnitTimeSlice, mem_inter_iff,
      mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl h1; have := congrArg Prod.snd h1; norm_num at this
  rw [SliceHom.id_curves, hAB_empty, curvesThrough_empty] at hmem
  exact hmem

/-- Intersection fails to preserve identities in `SpaceObj minkowskiTimeOrientation2`. -/
theorem space_inter_identity_failure_minkowski :
    let A := (sliceToSpace minkowskiTimeOrientation2).obj minkowskiOriginSlice
    let B := (sliceToSpace minkowskiTimeOrientation2).obj minkowskiUnitTimeSlice
    let AB : SpaceObj minkowskiTimeOrientation2 := ⟨A.carrier ∩ B.carrier⟩
    (𝟙 A : A ⟶ A).curves ∩ (𝟙 B : B ⟶ B).curves ≠ (𝟙 AB : AB ⟶ AB).curves :=
  slice_inter_identity_failure_minkowski

end MinkowskiCounterexamples

end Papers.arxiv_2206_09678

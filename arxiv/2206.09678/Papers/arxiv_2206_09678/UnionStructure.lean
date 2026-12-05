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

public import PaperLib.CategoryTheory.Monoidal.Premonoidal
public import Papers.arxiv_2206_09678.PromonoidalSlice

/-!
# Union Structure, Disjunction Presheaves, and Undirected Spacetime Categories

This module formalizes the first part of Section 5 of Hefford and Kissinger, *On the Pre- and
Promonoidal Structure of Spacetime* (`arXiv:2206.09678v1`):

* The directed disjunction presheaf `disjPresheaf X Y` (`(X ∨ Y)(Z) = 𝒫(C[Z, X] ∪ C[Z, Y])`,
  Lemma `prop:or1`) on `SliceObj τ`.
* Complete representability characterization of `disjPresheaf X Y` in directed `Slice`:
  `disjPresheaf X Y` is representable (by `SliceObj.union X Y`) if and only if `X` and `Y` are
  jointly spacelike (`disjPresheaf_isRepresentable_iff_isJointlySpacelike`).
* Concrete 2D Minkowski counterexamples under standard Lean axioms showing that the union-based
  whiskering formulas (`C[X] ∪ T`, `S ∪ C[Y]`), disjunction naturality maps (`C ∩ (S ∪ C[Y])`,
  `C ∩ (C[X] ∪ T)`), and multiplicative-kernel cowedge (`S ∩ (T ∪ C[A])`) fail to preserve the
  directed ordering condition `C[A, B]` in `Space` and `Slice`, and that the diagonal inverse
  formula `S ↦ (S, S)` in `proof:kernel` fails to land in `(X ∧ Y)(W)`.
* The repaired undirected categories `UndirSpaceObj τ` and `UndirSliceObj τ` (with morphisms
  consisting of sets of causal curves passing through both source and target), the full and
  faithful inclusion `undirSliceToSpace`, the strict premonoidal structure on `UndirSpaceObj τ`
  under union (`instStrictPremonoidalCategoryUndirSpaceObj`), and a 2D Minkowski counterexample
  showing failure of the interchange law (`exists_undirSpace_interchange_failure_minkowski`).
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_2206_09678

open CategoryTheory CategoryTheory.BinoidalCategory Opposite Set TauCeti.Manifold TypeCat
open scoped BinoidalCategory ContDiff Manifold

section DirectedDisjunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
  {τ : TimeOrientation g}

/-! ### 1. The Directed Disjunction Presheaf -/

/-- The directed disjunction presheaf `(X ∨ Y)(-) : Sliceᵒᵖ ⥤ Type u` sending a slice `Z` to
`𝒫(C[Z, X] ∪ C[Z, Y])` and acting on morphisms `S : Z' ⟶ Z` by intersection `C ↦ C ∩ S`. -/
@[expose] def disjPresheaf (X Y : SliceObj τ) : (SliceObj τ)ᵒᵖ ⥤ Type u :=
  curveSubsetPresheaf
    (fun Z ↦ curvesThroughThen τ Z.carrier X.carrier ∪ curvesThroughThen τ Z.carrier Y.carrier)
    (fun Z ↦ union_subset
      (curvesThroughThen_subset_left τ Z.carrier X.carrier)
      (curvesThroughThen_subset_left τ Z.carrier Y.carrier))
    (fun {Z' Z} S _ hC _ ⟨h1, h2⟩ ↦
      (hC h1).imp
        (fun hX ↦ curvesThroughThen_trans τ Z'.carrier Z.carrier X.carrier ⟨S.subset h2, hX⟩)
        (fun hY ↦ curvesThroughThen_trans τ Z'.carrier Z.carrier Y.carrier ⟨S.subset h2, hY⟩))

/-- Object formula for `disjPresheaf X Y`. -/
theorem disjPresheaf_obj (X Y : SliceObj τ) (Z : (SliceObj τ)ᵒᵖ) :
    (disjPresheaf X Y).obj Z =
      { C : Set (CausalCurve τ) //
        C ⊆ curvesThroughThen τ Z.unop.carrier X.carrier ∪
          curvesThroughThen τ Z.unop.carrier Y.carrier } := rfl

/-- Morphism action of `disjPresheaf X Y` on underlying sets of causal curves. -/
@[simp] theorem disjPresheaf_map_val {X Y : SliceObj τ} {Z Z' : (SliceObj τ)ᵒᵖ}
    (S : Z ⟶ Z') (C : (disjPresheaf X Y).obj Z) :
    ((disjPresheaf X Y).map S C).1 = C.1 ∩ S.unop.curves := rfl

/-! ### 2. Representability of the Directed Disjunction Presheaf -/

/-- When `X` and `Y` are jointly spacelike slices, `disjPresheaf X Y` is naturally isomorphic to
`yoneda.obj (SliceObj.union X Y hjoint)`. -/
def disjPresheafIsoYonedaUnion (X Y : SliceObj τ)
    (hjoint : IsJointlySpacelike τ X.carrier Y.carrier) :
    disjPresheaf X Y ≅ yoneda.obj (SliceObj.union X Y hjoint) :=
  NatIso.ofComponents
    (fun Z ↦ {
      hom := ↾fun C ↦
        ⟨C.1, by
          rw [SliceObj.union_carrier,
            curvesThroughThen_union_right_eq_of_isJointlySpacelike hjoint Z.unop.carrier]
          exact C.2⟩
      inv := ↾fun S ↦
        ⟨S.curves, by
          have h := S.subset
          rw [SliceObj.union_carrier,
            curvesThroughThen_union_right_eq_of_isJointlySpacelike hjoint Z.unop.carrier] at h
          exact h⟩
      hom_inv_id := ConcreteCategory.ext_apply fun _ ↦ rfl
      inv_hom_id := ConcreteCategory.ext_apply fun _ ↦ rfl })
    fun {_ _} _ ↦ ConcreteCategory.ext_apply fun _ ↦ SliceObj.hom_ext (inter_comm _ _)

/-- When `X` and `Y` are jointly spacelike slices, `disjPresheaf X Y` is representable. -/
theorem disjPresheaf_isRepresentable_of_isJointlySpacelike (X Y : SliceObj τ)
    (hjoint : IsJointlySpacelike τ X.carrier Y.carrier) :
    (disjPresheaf X Y).IsRepresentable :=
  Functor.IsRepresentable.mk' (disjPresheafIsoYonedaUnion X Y hjoint).symm

/-- If `disjPresheaf A B` is represented by a slice `Z` on a complete boundaryless spacetime, then
the carrier of `Z` coincides with `A.carrier ∪ B.carrier`. -/
theorem carrier_eq_union_of_disjPresheaf_representableBy
    [CompleteSpace E] [BoundarylessManifold I X]
    {A B Z : SliceObj τ} (e : (disjPresheaf A B).RepresentableBy Z) :
    Z.carrier = A.carrier ∪ B.carrier := by
  have hZ : ∀ W : SliceObj τ,
      curvesThroughThen τ W.carrier A.carrier ∪ curvesThroughThen τ W.carrier B.carrier =
        curvesThroughThen τ W.carrier Z.carrier :=
    curves_eq_curvesThroughThen_of_representableBy
      (fun W ↦ union_subset
        (curvesThroughThen_subset_left τ W.carrier A.carrier)
        (curvesThroughThen_subset_left τ W.carrier B.carrier))
      (fun {W' W} S _ hC _ ⟨h1, h2⟩ ↦
        (hC h1).imp
          (fun hA ↦ curvesThroughThen_trans τ W'.carrier W.carrier A.carrier ⟨S.subset h2, hA⟩)
          (fun hB ↦ curvesThroughThen_trans τ W'.carrier W.carrier B.carrier ⟨S.subset h2, hB⟩))
      e
  apply subset_antisymm
  · intro z hz
    by_contra hzAB
    obtain ⟨γ, hγz, hγnAB⟩ := exists_causalCurve_mem_not_mem τ
      (A.isSlice.isClosed.union B.isSlice.isClosed) hzAB
    have hγZ : γ ∈ curvesThroughThen τ Z.carrier Z.carrier :=
      curvesThrough_subset_curvesThroughThen_self τ Z.carrier
        (curvesThrough_mono (singleton_subset_iff.mpr hz) hγz)
    rw [← hZ Z] at hγZ
    rcases hγZ with hγA | hγB
    · exact hγnAB (curvesThrough_mono subset_union_left
        (curvesThroughThen_subset_right τ Z.carrier A.carrier hγA))
    · exact hγnAB (curvesThrough_mono subset_union_right
        (curvesThroughThen_subset_right τ Z.carrier B.carrier hγB))
  · rintro p (hpA | hpB)
    · by_contra hpZ
      obtain ⟨γ, hγp, hγnZ⟩ := exists_causalCurve_mem_not_mem τ Z.isSlice.isClosed hpZ
      have hγAA : γ ∈ curvesThroughThen τ A.carrier A.carrier :=
        curvesThrough_subset_curvesThroughThen_self τ A.carrier
          (curvesThrough_mono (singleton_subset_iff.mpr hpA) hγp)
      have hγAZ : γ ∈ curvesThroughThen τ A.carrier Z.carrier := (hZ A) ▸ Or.inl hγAA
      exact hγnZ (curvesThroughThen_subset_right τ A.carrier Z.carrier hγAZ)
    · by_contra hpZ
      obtain ⟨γ, hγp, hγnZ⟩ := exists_causalCurve_mem_not_mem τ Z.isSlice.isClosed hpZ
      have hγBB : γ ∈ curvesThroughThen τ B.carrier B.carrier :=
        curvesThrough_subset_curvesThroughThen_self τ B.carrier
          (curvesThrough_mono (singleton_subset_iff.mpr hpB) hγp)
      have hγBZ : γ ∈ curvesThroughThen τ B.carrier Z.carrier := (hZ B) ▸ Or.inr hγBB
      exact hγnZ (curvesThroughThen_subset_right τ B.carrier Z.carrier hγBZ)

/-- When `A` and `B` are not jointly spacelike slices on a complete boundaryless spacetime,
`disjPresheaf A B` is not representable. -/
theorem not_disjPresheaf_isRepresentable_of_not_isJointlySpacelike
    [CompleteSpace E] [BoundarylessManifold I X]
    (A B : SliceObj τ) (hnot : ¬ IsJointlySpacelike τ A.carrier B.carrier) :
    ¬ (disjPresheaf A B).IsRepresentable := by
  intro hrep
  obtain ⟨Z, ⟨e⟩⟩ := hrep.has_representation
  have hZeq := carrier_eq_union_of_disjPresheaf_representableBy e
  exact hnot ((isJointlySpacelike_def τ A.carrier B.carrier).mpr (hZeq ▸ Z.isSlice.isSpacelike))

/-- On a complete boundaryless spacetime, the directed disjunction presheaf `(A ∨ B)(-)` is
representable if and only if `A` and `B` are jointly spacelike slices. -/
theorem disjPresheaf_isRepresentable_iff_isJointlySpacelike
    [CompleteSpace E] [BoundarylessManifold I X] (A B : SliceObj τ) :
    (disjPresheaf A B).IsRepresentable ↔ IsJointlySpacelike τ A.carrier B.carrier :=
  ⟨fun hrep ↦ by_contra fun hnot ↦
      not_disjPresheaf_isRepresentable_of_not_isJointlySpacelike A B hnot hrep,
    disjPresheaf_isRepresentable_of_isJointlySpacelike A B⟩

end DirectedDisjunction

/-! ### 3. Directed Union and Kernel Counterexamples in 2D Minkowski Space -/

section DirectedCounterexamples

private theorem minkowskiCurve01_mem_unitTime :
    minkowskiCurve01 ∈ curvesThrough minkowskiTimeOrientation2 {((0 : ℝ), (1 : ℝ))} :=
  curvesThroughThen_subset_right minkowskiTimeOrientation2 _ _
    minkowskiCurve01_mem_curvesThroughThen

private theorem minkowskiCurve01_not_mem_unitTime_to_pair :
    minkowskiCurve01 ∉ curvesThroughThen minkowskiTimeOrientation2
      {((0 : ℝ), (1 : ℝ))} ({((0 : ℝ), (1 : ℝ))} ∪ {((0 : ℝ), (0 : ℝ))}) := by
  change minkowskiVerticalCurve 0 0 1 zero_lt_one ∉ _
  rw [minkowskiVerticalCurve_mem_curvesThroughThen]
  rintro ⟨-, hall⟩
  obtain ⟨p, -, hp0, hp1⟩ := hall 0 (left_mem_Icc.mpr zero_le_one) (Or.inr rfl)
  have hp_eq : p = 1 := congrArg Prod.snd hp1
  linarith

private theorem minkowskiCurve02_mem_t1_to_t2 :
    minkowskiVerticalCurve 0 0 2 (by norm_num) ∈
      curvesThroughThen minkowskiTimeOrientation2 {((0 : ℝ), (1 : ℝ))} {((0 : ℝ), (2 : ℝ))} := by
  rw [minkowskiVerticalCurve_mem_curvesThroughThen]
  refine ⟨⟨2, right_mem_Icc.mpr (by norm_num), rfl⟩, fun q _ hq ↦ ?_⟩
  have hq2 : q = 2 := congrArg Prod.snd hq
  exact ⟨1, ⟨by norm_num, by norm_num⟩, by linarith, rfl⟩

private theorem minkowskiCurve02_mem_origin :
    minkowskiVerticalCurve 0 0 2 (by norm_num) ∈
      curvesThrough minkowskiTimeOrientation2 {((0 : ℝ), (0 : ℝ))} := by
  rw [minkowskiVerticalCurve_mem_curvesThrough]
  exact ⟨0, left_mem_Icc.mpr (by norm_num), rfl⟩

private theorem minkowskiCurve02_not_mem_t1_to_origin :
    minkowskiVerticalCurve 0 0 2 (by norm_num) ∉
      curvesThroughThen minkowskiTimeOrientation2 {((0 : ℝ), (1 : ℝ))} {((0 : ℝ), (0 : ℝ))} := by
  rw [minkowskiVerticalCurve_mem_curvesThroughThen]
  rintro ⟨-, hall⟩
  obtain ⟨p, -, hp0, hp1⟩ := hall 0 (left_mem_Icc.mpr (by norm_num)) rfl
  have hp_eq : p = 1 := congrArg Prod.snd hp1
  linarith

private theorem minkowskiCurve02_not_mem_t1_to_t3 :
    minkowskiVerticalCurve 0 0 2 (by norm_num) ∉
      curvesThroughThen minkowskiTimeOrientation2 {((0 : ℝ), (1 : ℝ))} {((0 : ℝ), (3 : ℝ))} := by
  rw [minkowskiVerticalCurve_mem_curvesThroughThen]
  rintro ⟨⟨q, hq, hq3⟩, -⟩
  have hq_eq : q = 3 := congrArg Prod.snd hq3
  linarith [hq.2]

/-- In directed `SpaceObj minkowskiTimeOrientation2`, the left whiskering formula
`C[X] ∪ T` does not generally land in `C[X ∪ Y, X ∪ Y']`: for `X = {(0, 1)}`, `Y = ∅`,
`Y' = {(0, 0)}`, and `T = ∅ : Y ⟶ Y'`, `minkowskiCurve01 ∈ C[X] ∪ T` while
`minkowskiCurve01 ∉ C[X ∪ Y, X ∪ Y']`. -/
theorem not_directedSpace_whiskerLeft_subset_minkowski :
    let X : SpaceObj minkowskiTimeOrientation2 := ⟨{((0 : ℝ), (1 : ℝ))}⟩
    let Y : SpaceObj minkowskiTimeOrientation2 := SpaceObj.empty minkowskiTimeOrientation2
    let Y' : SpaceObj minkowskiTimeOrientation2 := ⟨{((0 : ℝ), (0 : ℝ))}⟩
    let T : Y ⟶ Y' := SpaceHom.empty Y Y'
    minkowskiCurve01 ∈ curvesThrough minkowskiTimeOrientation2 X.carrier ∪ T.curves ∧
      minkowskiCurve01 ∉ curvesThroughThen minkowskiTimeOrientation2
        (X.carrier ∪ Y.carrier) (X.carrier ∪ Y'.carrier) := by
  refine ⟨Or.inl minkowskiCurve01_mem_unitTime, ?_⟩
  simpa only [SpaceObj.empty_carrier, union_empty] using minkowskiCurve01_not_mem_unitTime_to_pair

/-- Symmetric counterexample in directed `SpaceObj minkowskiTimeOrientation2`: the right whiskering
formula `S ∪ C[Y]` does not generally land in `C[X ∪ Y, X' ∪ Y]`. -/
theorem not_directedSpace_whiskerRight_subset_minkowski :
    let X : SpaceObj minkowskiTimeOrientation2 := SpaceObj.empty minkowskiTimeOrientation2
    let X' : SpaceObj minkowskiTimeOrientation2 := ⟨{((0 : ℝ), (0 : ℝ))}⟩
    let Y : SpaceObj minkowskiTimeOrientation2 := ⟨{((0 : ℝ), (1 : ℝ))}⟩
    let S : X ⟶ X' := SpaceHom.empty X X'
    minkowskiCurve01 ∈ S.curves ∪ curvesThrough minkowskiTimeOrientation2 Y.carrier ∧
      minkowskiCurve01 ∉ curvesThroughThen minkowskiTimeOrientation2
        (X.carrier ∪ Y.carrier) (X'.carrier ∪ Y.carrier) := by
  refine ⟨Or.inr minkowskiCurve01_mem_unitTime, ?_⟩
  simpa only [SpaceObj.empty_carrier, empty_union, union_comm] using
    minkowskiCurve01_not_mem_unitTime_to_pair

/-- In directed `SliceObj minkowskiTimeOrientation2`, the left disjunction map formula
`C ↦ C ∩ (S ∪ C[Y])` does not generally land in `(X' ∨ Y)(Z)`: for `Z = {(0, 1)}`,
`X = {(0, 2)}`, `X' = {(0, 3)}`, `Y = {(0, 0)}`, `S = ∅ : X ⟶ X'`, and the vertical curve `γ` on
`[0, 2]`, `{γ} ⊆ C[Z, X] ∪ C[Z, Y]` and `γ ∈ C[Y]`, yet `γ ∉ C[Z, X'] ∪ C[Z, Y]`. -/
theorem not_directedDisj_mapLeft_subset_minkowski :
    let Z : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (1 : ℝ))}, isSlice_minkowski_singleton (0, 1)⟩
    let X : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (2 : ℝ))}, isSlice_minkowski_singleton (0, 2)⟩
    let X' : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (3 : ℝ))}, isSlice_minkowski_singleton (0, 3)⟩
    let Y : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (0 : ℝ))}, isSlice_minkowski_singleton (0, 0)⟩
    let S : X ⟶ X' := SliceHom.empty X X'
    let γ : CausalCurve minkowskiTimeOrientation2 := minkowskiVerticalCurve 0 0 2 (by norm_num)
    ({γ} ⊆ curvesThroughThen minkowskiTimeOrientation2 Z.carrier X.carrier ∪
        curvesThroughThen minkowskiTimeOrientation2 Z.carrier Y.carrier) ∧
      γ ∈ ({γ} ∩ (S.curves ∪ curvesThrough minkowskiTimeOrientation2 Y.carrier)) ∧
      γ ∉ curvesThroughThen minkowskiTimeOrientation2 Z.carrier X'.carrier ∪
        curvesThroughThen minkowskiTimeOrientation2 Z.carrier Y.carrier := by
  refine ⟨singleton_subset_iff.mpr (Or.inl minkowskiCurve02_mem_t1_to_t2),
    ⟨mem_singleton _, Or.inr minkowskiCurve02_mem_origin⟩, ?_⟩
  rintro (hX' | hY)
  · exact minkowskiCurve02_not_mem_t1_to_t3 hX'
  · exact minkowskiCurve02_not_mem_t1_to_origin hY

/-- Symmetric counterexample in directed `SliceObj minkowskiTimeOrientation2`: the right
disjunction map formula `C ↦ C ∩ (C[X] ∪ T)` does not generally land in `(X ∨ Y')(Z)`. -/
theorem not_directedDisj_mapRight_subset_minkowski :
    let Z : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (1 : ℝ))}, isSlice_minkowski_singleton (0, 1)⟩
    let X : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (0 : ℝ))}, isSlice_minkowski_singleton (0, 0)⟩
    let Y : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (2 : ℝ))}, isSlice_minkowski_singleton (0, 2)⟩
    let Y' : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (3 : ℝ))}, isSlice_minkowski_singleton (0, 3)⟩
    let T : Y ⟶ Y' := SliceHom.empty Y Y'
    let γ : CausalCurve minkowskiTimeOrientation2 := minkowskiVerticalCurve 0 0 2 (by norm_num)
    ({γ} ⊆ curvesThroughThen minkowskiTimeOrientation2 Z.carrier X.carrier ∪
        curvesThroughThen minkowskiTimeOrientation2 Z.carrier Y.carrier) ∧
      γ ∈ ({γ} ∩ (curvesThrough minkowskiTimeOrientation2 X.carrier ∪ T.curves)) ∧
      γ ∉ curvesThroughThen minkowskiTimeOrientation2 Z.carrier X.carrier ∪
        curvesThroughThen minkowskiTimeOrientation2 Z.carrier Y'.carrier := by
  refine ⟨singleton_subset_iff.mpr (Or.inr minkowskiCurve02_mem_t1_to_t2),
    ⟨mem_singleton _, Or.inl minkowskiCurve02_mem_origin⟩, ?_⟩
  rintro (hX | hY')
  · exact minkowskiCurve02_not_mem_t1_to_origin hX
  · exact minkowskiCurve02_not_mem_t1_to_t3 hY'

/-- In directed `SliceObj minkowskiTimeOrientation2`, the multiplicative-kernel cowedge formula
`(S, T) ↦ S ∩ (T ∪ C[A])` does not generally land in `C[W, A] ∪ (C[W, X] ∩ C[W, Y])`: for
`A = {(0, 0)}`, `W = {(0, 1)}`, `Z = {(0, 2)}`, `X = Y = {(0, 3)}`, `S = {γ}`, and `T = ∅`,
we have `S ⊆ C[W, A] ∪ C[W, Z]` and `T ⊆ C[Z, X] ∩ C[Z, Y]`, yet
`S ∩ (T ∪ C[A]) ⊈ C[W, A] ∪ (C[W, X] ∩ C[W, Y])`. -/
theorem not_directedKernel_cowedge_subset_minkowski :
    let A : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (0 : ℝ))}, isSlice_minkowski_singleton (0, 0)⟩
    let W : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (1 : ℝ))}, isSlice_minkowski_singleton (0, 1)⟩
    let Z : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (2 : ℝ))}, isSlice_minkowski_singleton (0, 2)⟩
    let X : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (3 : ℝ))}, isSlice_minkowski_singleton (0, 3)⟩
    let Y : SliceObj minkowskiTimeOrientation2 :=
      ⟨{((0 : ℝ), (3 : ℝ))}, isSlice_minkowski_singleton (0, 3)⟩
    let γ : CausalCurve minkowskiTimeOrientation2 := minkowskiVerticalCurve 0 0 2 (by norm_num)
    let S : Set (CausalCurve minkowskiTimeOrientation2) := {γ}
    let T : Set (CausalCurve minkowskiTimeOrientation2) := ∅
    (S ⊆ curvesThroughThen minkowskiTimeOrientation2 W.carrier A.carrier ∪
        curvesThroughThen minkowskiTimeOrientation2 W.carrier Z.carrier) ∧
      (T ⊆ curvesThroughThen minkowskiTimeOrientation2 Z.carrier X.carrier ∩
        curvesThroughThen minkowskiTimeOrientation2 Z.carrier Y.carrier) ∧
      ¬ (S ∩ (T ∪ curvesThrough minkowskiTimeOrientation2 A.carrier) ⊆
        curvesThroughThen minkowskiTimeOrientation2 W.carrier A.carrier ∪
          (curvesThroughThen minkowskiTimeOrientation2 W.carrier X.carrier ∩
            curvesThroughThen minkowskiTimeOrientation2 W.carrier Y.carrier)) := by
  refine ⟨singleton_subset_iff.mpr (Or.inr minkowskiCurve02_mem_t1_to_t2), empty_subset _,
    fun hsub ↦ ?_⟩
  have hmem := hsub ⟨mem_singleton _, Or.inr minkowskiCurve02_mem_origin⟩
  rcases hmem with hWA | ⟨hWX, -⟩
  · exact minkowskiCurve02_not_mem_t1_to_origin hWA
  · exact minkowskiCurve02_not_mem_t1_to_t3 hWX

/-- For `A = W = {(0, 0)}` and `X = Y = {(0, 1)}` in 2D Minkowski space, the singleton
`{minkowskiCurve0Half}` lies in `C[W] ∩ (C[A] ∪ (C[X] ∩ C[Y]))` yet fails to lie in
`C[W] ∩ C[X] ∩ C[Y]`, showing that the diagonal inverse formula `S ↦ (S, S)` is ill-typed. -/
theorem not_kernel_diag_inverse_subset_minkowski :
    let A : SliceObj minkowskiTimeOrientation2 := minkowskiOriginSlice
    let W : SliceObj minkowskiTimeOrientation2 := minkowskiOriginSlice
    let X : SliceObj minkowskiTimeOrientation2 := minkowskiUnitTimeSlice
    let Y : SliceObj minkowskiTimeOrientation2 := minkowskiUnitTimeSlice
    ({minkowskiCurve0Half} ⊆ curvesThrough minkowskiTimeOrientation2 W.carrier ∩
        (curvesThrough minkowskiTimeOrientation2 A.carrier ∪
          (curvesThrough minkowskiTimeOrientation2 X.carrier ∩
            curvesThrough minkowskiTimeOrientation2 Y.carrier))) ∧
      ¬ ({minkowskiCurve0Half} ⊆ curvesThrough minkowskiTimeOrientation2 W.carrier ∩
        curvesThrough minkowskiTimeOrientation2 X.carrier ∩
        curvesThrough minkowskiTimeOrientation2 Y.carrier) := by
  refine ⟨singleton_subset_iff.mpr ⟨minkowskiCurve0Half_mem_origin,
    Or.inl minkowskiCurve0Half_mem_origin⟩, fun hsub ↦ ?_⟩
  exact minkowskiCurve0Half_not_mem_unitTime (hsub (mem_singleton _)).1.2

end DirectedCounterexamples

/-! ### 4. Undirected Categories `UndirSpace` and `UndirSlice` and Strict Premonoidal Structure -/

section UndirectedCategories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- An object of the undirected category `UndirSpace`: an arbitrary subset of spacetime. -/
@[ext]
structure UndirSpaceObj (τ : TimeOrientation g) where
  /-- The underlying subset of spacetime. -/
  carrier : Set X

/-- A morphism `A ⟶ B` in `UndirSpace`: a set of causal curves passing through both `A` and `B`
in either order. -/
@[ext]
structure UndirSpaceHom {τ : TimeOrientation g} (A B : UndirSpaceObj τ) where
  /-- The set of future-directed causal curves forming the morphism. -/
  curves : Set (CausalCurve τ)
  /-- Every curve in the morphism passes through both `A` and `B`. -/
  subset : curves ⊆ curvesThrough τ A.carrier ∩ curvesThrough τ B.carrier

/-- Category structure on `UndirSpaceObj τ` with composition by intersection. -/
instance instCategoryUndirSpaceObj {τ : TimeOrientation g} :
    Category (UndirSpaceObj τ) where
  Hom A B := UndirSpaceHom A B
  id A := ⟨curvesThrough τ A.carrier, subset_inter Subset.rfl Subset.rfl⟩
  comp f k := ⟨f.curves ∩ k.curves, fun _ ⟨hf, hk⟩ ↦ ⟨(f.subset hf).1, (k.subset hk).2⟩⟩
  id_comp f := UndirSpaceHom.ext (inter_eq_right.mpr (f.subset.trans inter_subset_left))
  comp_id f := UndirSpaceHom.ext (inter_eq_left.mpr (f.subset.trans inter_subset_right))
  assoc _ _ _ := UndirSpaceHom.ext (inter_assoc _ _ _)

/-- An object of the undirected category `UndirSlice`: a spacelike slice (closed spacelike subset)
of spacetime. -/
@[ext]
structure UndirSliceObj (τ : TimeOrientation g) where
  /-- The underlying subset of spacetime. -/
  carrier : Set X
  /-- Proof that the subset is a closed spacelike set. -/
  isSlice : IsSlice τ carrier

/-- A morphism `A ⟶ B` in `UndirSlice`: a set of causal curves passing through both `A` and `B`
in either order. -/
@[ext]
structure UndirSliceHom {τ : TimeOrientation g} (A B : UndirSliceObj τ) where
  /-- The set of future-directed causal curves forming the morphism. -/
  curves : Set (CausalCurve τ)
  /-- Every curve in the morphism passes through both `A` and `B`. -/
  subset : curves ⊆ curvesThrough τ A.carrier ∩ curvesThrough τ B.carrier

/-- Category structure on `UndirSliceObj τ` with composition by intersection. -/
instance instCategoryUndirSliceObj {τ : TimeOrientation g} :
    Category (UndirSliceObj τ) where
  Hom A B := UndirSliceHom A B
  id A := ⟨curvesThrough τ A.carrier, subset_inter Subset.rfl Subset.rfl⟩
  comp f k := ⟨f.curves ∩ k.curves, fun _ ⟨hf, hk⟩ ↦ ⟨(f.subset hf).1, (k.subset hk).2⟩⟩
  id_comp f := UndirSliceHom.ext (inter_eq_right.mpr (f.subset.trans inter_subset_left))
  comp_id f := UndirSliceHom.ext (inter_eq_left.mpr (f.subset.trans inter_subset_right))
  assoc _ _ _ := UndirSliceHom.ext (inter_assoc _ _ _)

variable {τ : TimeOrientation g}

/-- Extensionality for morphisms in `UndirSpaceObj τ`. -/
@[ext] theorem UndirSpaceObj.hom_ext {A B : UndirSpaceObj τ} {f k : A ⟶ B}
    (h : f.curves = k.curves) : f = k := UndirSpaceHom.ext h

/-- Extensionality for morphisms in `UndirSliceObj τ`. -/
@[ext] theorem UndirSliceObj.hom_ext {A B : UndirSliceObj τ} {f k : A ⟶ B}
    (h : f.curves = k.curves) : f = k := UndirSliceHom.ext h

@[simp] theorem UndirSpaceHom.id_curves (A : UndirSpaceObj τ) :
    (𝟙 A : A ⟶ A).curves = curvesThrough τ A.carrier := rfl

@[simp] theorem UndirSpaceHom.comp_curves {A B C : UndirSpaceObj τ} (f : A ⟶ B) (k : B ⟶ C) :
    (f ≫ k).curves = f.curves ∩ k.curves := rfl

@[simp] theorem UndirSpaceHom.eqToHom_curves {A B : UndirSpaceObj τ} (h : A = B) :
    (eqToHom h).curves = curvesThrough τ A.carrier := by
  subst h; rfl

/-- Every curve in an `UndirSpaceObj` morphism passes through the source region. -/
theorem UndirSpaceHom.subset_left {A B : UndirSpaceObj τ} (f : A ⟶ B) :
    f.curves ⊆ curvesThrough τ A.carrier :=
  f.subset.trans inter_subset_left

/-- Every curve in an `UndirSpaceObj` morphism passes through the target region. -/
theorem UndirSpaceHom.subset_right {A B : UndirSpaceObj τ} (f : A ⟶ B) :
    f.curves ⊆ curvesThrough τ B.carrier :=
  f.subset.trans inter_subset_right

@[simp] theorem UndirSliceHom.id_curves (A : UndirSliceObj τ) :
    (𝟙 A : A ⟶ A).curves = curvesThrough τ A.carrier := rfl

@[simp] theorem UndirSliceHom.comp_curves {A B C : UndirSliceObj τ} (f : A ⟶ B) (k : B ⟶ C) :
    (f ≫ k).curves = f.curves ∩ k.curves := rfl

/-- Every curve in an `UndirSliceObj` morphism passes through the source slice. -/
theorem UndirSliceHom.subset_left {A B : UndirSliceObj τ} (f : A ⟶ B) :
    f.curves ⊆ curvesThrough τ A.carrier :=
  f.subset.trans inter_subset_left

/-- Every curve in an `UndirSliceObj` morphism passes through the target slice. -/
theorem UndirSliceHom.subset_right {A B : UndirSliceObj τ} (f : A ⟶ B) :
    f.curves ⊆ curvesThrough τ B.carrier :=
  f.subset.trans inter_subset_right

/-- The empty region `∅` as an object of `UndirSpaceObj τ`. -/
@[expose] def UndirSpaceObj.empty (τ : TimeOrientation g) : UndirSpaceObj τ := ⟨∅⟩

@[simp] theorem UndirSpaceObj.empty_carrier (τ : TimeOrientation g) :
    (UndirSpaceObj.empty τ).carrier = ∅ := rfl

/-- The union of two regions as an object of `UndirSpaceObj τ`. -/
@[expose] def UndirSpaceObj.union (A B : UndirSpaceObj τ) : UndirSpaceObj τ :=
  ⟨A.carrier ∪ B.carrier⟩

@[simp] theorem UndirSpaceObj.union_carrier (A B : UndirSpaceObj τ) :
    (UndirSpaceObj.union A B).carrier = A.carrier ∪ B.carrier := rfl

/-- The empty morphism `∅ : A ⟶ B` in `UndirSpaceObj τ`. -/
@[expose] def UndirSpaceHom.empty (A B : UndirSpaceObj τ) : A ⟶ B := ⟨∅, empty_subset _⟩

@[simp] theorem UndirSpaceHom.empty_curves (A B : UndirSpaceObj τ) :
    (UndirSpaceHom.empty A B).curves = ∅ := rfl

/-- Composition of endomorphisms in `UndirSpaceObj τ` is commutative. -/
theorem UndirSpaceHom.comp_comm {A : UndirSpaceObj τ} (f k : A ⟶ A) : f ≫ k = k ≫ f :=
  UndirSpaceObj.hom_ext (inter_comm f.curves k.curves)

/-- The empty slice `∅` as an object of `UndirSliceObj τ`. -/
@[expose] def UndirSliceObj.empty (τ : TimeOrientation g) : UndirSliceObj τ :=
  ⟨∅, isSlice_empty τ⟩

@[simp] theorem UndirSliceObj.empty_carrier (τ : TimeOrientation g) :
    (UndirSliceObj.empty τ).carrier = ∅ := rfl

/-- The union of two jointly spacelike slices as an object of `UndirSliceObj τ`. -/
@[expose] def UndirSliceObj.union (A B : UndirSliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) : UndirSliceObj τ :=
  ⟨A.carrier ∪ B.carrier, isSlice_union_of_isJointlySpacelike A.isSlice B.isSlice hjoint⟩

@[simp] theorem UndirSliceObj.union_carrier (A B : UndirSliceObj τ)
    (hjoint : IsJointlySpacelike τ A.carrier B.carrier) :
    (UndirSliceObj.union A B hjoint).carrier = A.carrier ∪ B.carrier := rfl

/-- The intersection of two slices as an object of `UndirSliceObj τ`. -/
@[expose] def UndirSliceObj.inter (A B : UndirSliceObj τ) : UndirSliceObj τ :=
  ⟨A.carrier ∩ B.carrier, isSlice_inter A.isSlice B.isSlice⟩

@[simp] theorem UndirSliceObj.inter_carrier (A B : UndirSliceObj τ) :
    (UndirSliceObj.inter A B).carrier = A.carrier ∩ B.carrier := rfl

/-- The empty morphism `∅ : A ⟶ B` in `UndirSliceObj τ`. -/
@[expose] def UndirSliceHom.empty (A B : UndirSliceObj τ) : A ⟶ B := ⟨∅, empty_subset _⟩

@[simp] theorem UndirSliceHom.empty_curves (A B : UndirSliceObj τ) :
    (UndirSliceHom.empty A B).curves = ∅ := rfl

/-- Composition of endomorphisms in `UndirSliceObj τ` is commutative. -/
theorem UndirSliceHom.comp_comm {A : UndirSliceObj τ} (f k : A ⟶ A) : f ≫ k = k ≫ f :=
  UndirSliceObj.hom_ext (inter_comm f.curves k.curves)

/-- The full and faithful inclusion functor `UndirSliceObj τ ⥤ UndirSpaceObj τ`. -/
@[expose] def undirSliceToSpace (τ : TimeOrientation g) : UndirSliceObj τ ⥤ UndirSpaceObj τ where
  obj A := ⟨A.carrier⟩
  map f := ⟨f.curves, f.subset⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem undirSliceToSpace_obj_carrier (A : UndirSliceObj τ) :
    ((undirSliceToSpace τ).obj A).carrier = A.carrier := rfl

@[simp] theorem undirSliceToSpace_map_curves {A B : UndirSliceObj τ} (f : A ⟶ B) :
    ((undirSliceToSpace τ).map f).curves = f.curves := rfl

/-- `undirSliceToSpace τ` is fully faithful. -/
def undirSliceToSpaceFullyFaithful (τ : TimeOrientation g) :
    (undirSliceToSpace τ).FullyFaithful where
  preimage f := ⟨f.curves, f.subset⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance instFullUndirSliceToSpace (τ : TimeOrientation g) : (undirSliceToSpace τ).Full :=
  (undirSliceToSpaceFullyFaithful τ).full

instance instFaithfulUndirSliceToSpace (τ : TimeOrientation g) : (undirSliceToSpace τ).Faithful :=
  (undirSliceToSpaceFullyFaithful τ).faithful

/-! ### 5. Strict Premonoidal Structure on `UndirSpace` Under Union -/

/-- Binoidal category structure on `UndirSpaceObj τ` given by union of regions and union of
curve sets with identity curves. -/
instance instBinoidalCategoryUndirSpaceObj :
    BinoidalCategory (UndirSpaceObj τ) where
  tensorObj A B := UndirSpaceObj.union A B
  whiskerLeft A := {
    obj := fun B ↦ UndirSpaceObj.union A B
    map := fun T ↦ ⟨curvesThrough τ A.carrier ∪ T.curves, by
      rw [UndirSpaceObj.union_carrier, UndirSpaceObj.union_carrier,
        curvesThrough_union, curvesThrough_union]
      exact subset_inter
        (union_subset_union_right _ T.subset_left)
        (union_subset_union_right _ T.subset_right)⟩
    map_id := fun B ↦ UndirSpaceObj.hom_ext (curvesThrough_union τ A.carrier B.carrier).symm
    map_comp := fun f k ↦ UndirSpaceObj.hom_ext (union_inter_distrib_left _ _ _) }
  whiskerRight B := {
    obj := fun A ↦ UndirSpaceObj.union A B
    map := fun S ↦ ⟨S.curves ∪ curvesThrough τ B.carrier, by
      rw [UndirSpaceObj.union_carrier, UndirSpaceObj.union_carrier,
        curvesThrough_union, curvesThrough_union]
      exact subset_inter
        (union_subset_union_left _ S.subset_left)
        (union_subset_union_left _ S.subset_right)⟩
    map_id := fun A ↦ UndirSpaceObj.hom_ext (curvesThrough_union τ A.carrier B.carrier).symm
    map_comp := fun f k ↦ UndirSpaceObj.hom_ext (inter_union_distrib_right _ _ _) }
  whiskerLeft_obj _ _ := rfl
  whiskerRight_obj _ _ := rfl

@[simp] theorem undirSpace_tensorObj_carrier (A B : UndirSpaceObj τ) :
    (A ⊗ₚ B).carrier = A.carrier ∪ B.carrier := rfl

@[simp] theorem undirSpace_whiskerL_curves (A : UndirSpaceObj τ) {B₁ B₂ : UndirSpaceObj τ}
    (T : B₁ ⟶ B₂) :
    (A ⋉ T).curves = curvesThrough τ A.carrier ∪ T.curves := by
  change (eqToHom rfl ≫ (BinoidalCategory.whiskerLeft A).map T ≫ eqToHom rfl).curves = _
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem undirSpace_whiskerR_curves {A₁ A₂ : UndirSpaceObj τ} (S : A₁ ⟶ A₂)
    (B : UndirSpaceObj τ) :
    (S ⋊ B).curves = S.curves ∪ curvesThrough τ B.carrier := by
  change (eqToHom rfl ≫ (BinoidalCategory.whiskerRight B).map S ≫ eqToHom rfl).curves = _
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- `UndirSpaceObj τ` is a strict premonoidal category under set-theoretic union of regions,
with unit object `∅` and whiskerings `A ⋉ T = C[A] ∪ T` and `S ⋊ B = S ∪ C[B]`. -/
instance instStrictPremonoidalCategoryUndirSpaceObj :
    StrictPremonoidalCategory (UndirSpaceObj τ) :=
  StrictPremonoidalCategory.mk'
    (UndirSpaceObj.empty τ)
    (fun A B C ↦ UndirSpaceObj.ext (union_assoc A.carrier B.carrier C.carrier))
    (fun A ↦ UndirSpaceObj.ext (empty_union A.carrier))
    (fun A ↦ UndirSpaceObj.ext (union_empty A.carrier))
    (fun {X₁ X₂} f Y Z ↦ by
      apply UndirSpaceObj.hom_ext
      simp only [UndirSpaceHom.comp_curves, undirSpace_whiskerR_curves,
        UndirSpaceHom.eqToHom_curves, undirSpace_tensorObj_carrier, curvesThrough_union]
      rw [inter_eq_left.mpr (union_subset_union_left _ (union_subset_union_left _ f.subset_right)),
        inter_eq_right.mpr (by
          rw [union_assoc]
          exact union_subset_union_left _ f.subset_left),
        union_assoc])
    (fun X {Y₁ Y₂} g Z ↦ by
      apply UndirSpaceObj.hom_ext
      simp only [UndirSpaceHom.comp_curves, undirSpace_whiskerL_curves, undirSpace_whiskerR_curves,
        UndirSpaceHom.eqToHom_curves, undirSpace_tensorObj_carrier, curvesThrough_union]
      rw [inter_eq_left.mpr (union_subset_union_left _ (union_subset_union_right _ g.subset_right)),
        inter_eq_right.mpr (by
          rw [union_assoc]
          exact union_subset_union_right _ (union_subset_union_left _ g.subset_left)),
        union_assoc])
    (fun X Y {Z₁ Z₂} h ↦ by
      apply UndirSpaceObj.hom_ext
      simp only [UndirSpaceHom.comp_curves, undirSpace_whiskerL_curves,
        UndirSpaceHom.eqToHom_curves, undirSpace_tensorObj_carrier, curvesThrough_union]
      rw [inter_eq_left.mpr (union_subset_union_right _ h.subset_right),
        inter_eq_right.mpr (by
          rw [union_assoc]
          exact union_subset_union_right _ (union_subset_union_right _ h.subset_left)),
        union_assoc])
    (fun {X₁ X₂} f ↦ by
      apply UndirSpaceObj.hom_ext
      simp only [UndirSpaceHom.comp_curves, undirSpace_whiskerL_curves,
        UndirSpaceHom.eqToHom_curves, undirSpace_tensorObj_carrier, UndirSpaceObj.empty_carrier,
        curvesThrough_empty, empty_union]
      rw [inter_eq_left.mpr f.subset_right, inter_eq_right.mpr f.subset_left])
    (fun {X₁ X₂} f ↦ by
      apply UndirSpaceObj.hom_ext
      simp only [UndirSpaceHom.comp_curves, undirSpace_whiskerR_curves,
        UndirSpaceHom.eqToHom_curves, undirSpace_tensorObj_carrier, UndirSpaceObj.empty_carrier,
        curvesThrough_empty, union_empty]
      rw [inter_eq_left.mpr f.subset_right, inter_eq_right.mpr f.subset_left])

@[simp] theorem undirSpace_tensorUnit_carrier (τ : TimeOrientation g) :
    (PremonoidalCategory.tensorUnit : UndirSpaceObj τ).carrier = ∅ := rfl

end UndirectedCategories

section UndirInterchangeCounterexample

/-- In 2D Minkowski space, the strict premonoidal category `UndirSpaceObj minkowskiTimeOrientation2`
fails the interchange law: `(f ⋊ Y₁) ≫ (X₂ ⋉ g) ≠ (X₁ ⋉ g) ≫ (f ⋊ Y₂)` for
`X₁ = Y₂ = {(0, 0)}`, `X₂ = Y₁ = ∅`, and `f = g = ∅`. -/
theorem exists_undirSpace_interchange_failure_minkowski :
    ∃ (X₁ X₂ Y₁ Y₂ : UndirSpaceObj minkowskiTimeOrientation2) (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      (f ⋊ Y₁) ≫ (X₂ ⋉ g) ≠ (X₁ ⋉ g) ≫ (f ⋊ Y₂) := by
  let X₁ : UndirSpaceObj minkowskiTimeOrientation2 := ⟨{((0 : ℝ), (0 : ℝ))}⟩
  let X₂ : UndirSpaceObj minkowskiTimeOrientation2 := UndirSpaceObj.empty minkowskiTimeOrientation2
  let Y₁ : UndirSpaceObj minkowskiTimeOrientation2 := UndirSpaceObj.empty minkowskiTimeOrientation2
  let Y₂ : UndirSpaceObj minkowskiTimeOrientation2 := ⟨{((0 : ℝ), (0 : ℝ))}⟩
  refine ⟨X₁, X₂, Y₁, Y₂, UndirSpaceHom.empty X₁ X₂, UndirSpaceHom.empty Y₁ Y₂, fun heq ↦ ?_⟩
  have hmem := congrArg (fun m ↦ minkowskiCurve0Half ∈ m.curves) heq
  simp only [UndirSpaceHom.comp_curves, undirSpace_whiskerR_curves, undirSpace_whiskerL_curves,
    UndirSpaceHom.empty_curves, X₁, X₂, Y₁, Y₂, UndirSpaceObj.empty_carrier, curvesThrough_empty,
    empty_union, union_empty, inter_self, mem_empty_iff_false, eq_iff_iff, false_iff] at hmem
  exact hmem minkowskiCurve0Half_mem_origin

/-- Consequently, `UndirSpaceObj minkowskiTimeOrientation2` has non-central morphisms and is
genuinely premonoidal rather than monoidal. -/
theorem exists_not_isCentral_undirSpace_minkowski :
    ∃ (X₁ X₂ : UndirSpaceObj minkowskiTimeOrientation2) (f : X₁ ⟶ X₂),
      ¬ BinoidalCategory.IsCentral f := by
  obtain ⟨X₁, X₂, _, _, f, g, hne⟩ := exists_undirSpace_interchange_failure_minkowski
  exact ⟨X₁, X₂, f, fun hf ↦ hne (hf.left_comm g)⟩

end UndirInterchangeCounterexample

end Papers.arxiv_2206_09678

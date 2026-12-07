module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v3,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06038.SurfaceArea

/-!
# Brick Packings, Configurations, Remainder Partitions, Simple Solids, and Snugness

This module defines positioned brick packings, perfect packings, unpositioned brick configurations,
brick remainder partitions, simple solids, and `ε`-snug packings, together with their measure,
symmetry, and invariance lemmas.

## Main declarations

* Positioned packings: `IsBrickPacking`, `IsBrickPackingIn`, `IsPerfectBrickPackingIn`,
  `IsBrickPackingIn.ofReal_brickFamilyVol_le_volume`,
  `tsum_ofReal_vol_eq_volume_of_isPerfectBrickPackingIn`,
  `summable_vol_and_brickTSumVol_eq_of_isPerfectBrickPackingIn`, and
  `isPerfectBrickPackingIn_of_tsum_ofReal_vol_eq_volume`.
* Configurations and existential packings: `IsConfigurationOf`, `HasBrickPackingIn`, and
  `HasPerfectBrickPackingIn`.
* Remainder partitions, simple solids, and snugness: `IsBrickRemainderPartition`,
  `IsBrickRemainderPartition.vol_eq_add`, `IsBrickRemainderPartition.iUnion_right_eq_closure_diff`,
  `IsSimpleSolid`, `IsSnugPacking`, `IsSnugPacking.mono`, `IsSnugPacking.of_const_mul`, and
  `IsSnugPacking.permuteAxes`.

## Source correspondence

* `main.tex` Section 1 (packings, packings in `Ω`, and perfect
  packings) and Section 2 (`\label{s-lemmas}`: simple solids and `ε`-snug packings).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Positioned brick packings and volume bounds -/

section Packings

variable {d : ℕ} {ι κ : Type*}

/-- A family of positioned bricks `P` is a packing if their open interiors are pairwise
disjoint. -/
def IsBrickPacking (P : ι → Brick d) : Prop :=
  Pairwise fun i j ↦ Disjoint (interior (P i).toSet) (interior (P j).toSet)
theorem isBrickPacking_def (P : ι → Brick d) : IsBrickPacking P =
    (Pairwise fun i j ↦ Disjoint (interior (P i).toSet) (interior (P j).toSet)) := rfl
@[simp, grind =] theorem isBrickPacking_iff {P : ι → Brick d} : IsBrickPacking P ↔
    Pairwise fun i j ↦ Disjoint (interior (P i).toSet) (interior (P j).toSet) := Iff.rfl

/-- A family of positioned bricks `P` packs into `Ω` if it is a packing and every brick lies
inside `Ω`. -/
def IsBrickPackingIn (P : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsBrickPacking P ∧ ∀ i, (P i).toSet ⊆ Ω
theorem isBrickPackingIn_def (P : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsBrickPackingIn P Ω = (IsBrickPacking P ∧ ∀ i, (P i).toSet ⊆ Ω) := rfl
@[simp, grind =] theorem isBrickPackingIn_iff {P : ι → Brick d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsBrickPackingIn P Ω ↔ IsBrickPacking P ∧ ∀ i, (P i).toSet ⊆ Ω := Iff.rfl

/-- A packing `P` in `Ω` is perfect if `Ω \ ⋃ i, (P i).toSet` has Lebesgue measure zero. -/
def IsPerfectBrickPackingIn (P : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsBrickPackingIn P Ω ∧ MeasureTheory.volume (Ω \ ⋃ i, (P i).toSet) = 0
theorem isPerfectBrickPackingIn_def (P : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsPerfectBrickPackingIn P Ω =
      (IsBrickPackingIn P Ω ∧ MeasureTheory.volume (Ω \ ⋃ i, (P i).toSet) = 0) := rfl
@[simp, grind =] theorem isPerfectBrickPackingIn_iff {P : ι → Brick d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} : IsPerfectBrickPackingIn P Ω ↔
      IsBrickPackingIn P Ω ∧ MeasureTheory.volume (Ω \ ⋃ i, (P i).toSet) = 0 := Iff.rfl

section PackingLemmas

variable {P : ι → Brick d} {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem IsBrickPacking.disjoint (h : IsBrickPacking P) {i j : ι} (hij : i ≠ j) :
    Disjoint (interior (P i).toSet) (interior (P j).toSet) := h hij
theorem IsBrickPacking.disjoint_toSet_interior (h : IsBrickPacking P) {i j : ι} (hij : i ≠ j) :
    Disjoint (P i).toSet (interior (P j).toSet) :=
  Brick.disjoint_toSet_interior_of_disjoint_interior (h hij)
theorem IsBrickPacking.comp_equiv (e : κ ≃ ι) : IsBrickPacking (P ∘ e) ↔ IsBrickPacking P :=
  ⟨fun h _ _ hij ↦ by simpa using h (e.symm.injective.ne hij),
   fun h _ _ hij ↦ h (e.injective.ne hij)⟩
theorem IsBrickPacking.permuteAxes (h : IsBrickPacking P) (σ : Equiv.Perm (Fin d)) :
    IsBrickPacking (fun i ↦ (P i).permuteAxes σ) := by
  intro i j hij
  have himg (r : ι) : ((P r).permuteAxes σ).toSet = permuteSpace σ.symm '' (P r).toSet := by
    simpa using ((P r).permuteSpace_image_toSet σ.symm).symm
  have hint (r : ι) : interior (permuteSpace σ.symm '' (P r).toSet) =
      permuteSpace σ.symm '' interior (P r).toSet :=
    ((permuteSpace σ.symm).toHomeomorph.image_interior (P r).toSet).symm
  rw [himg i, himg j, hint i, hint j]
  exact (Set.disjoint_image_iff (permuteSpace σ.symm).injective).mpr (h hij)
theorem IsBrickPackingIn.isBrickPacking (h : IsBrickPackingIn P Ω) : IsBrickPacking P := h.1
theorem IsBrickPackingIn.subset (h : IsBrickPackingIn P Ω) (i : ι) : (P i).toSet ⊆ Ω := h.2 i
theorem IsBrickPackingIn.comp_equiv (e : κ ≃ ι) :
    IsBrickPackingIn (P ∘ e) Ω ↔ IsBrickPackingIn P Ω := by
  simp only [isBrickPackingIn_iff, IsBrickPacking.comp_equiv, Function.comp_apply]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa using h (e.symm i), fun h k ↦ h (e k)⟩
theorem IsBrickPackingIn.permuteAxes (h : IsBrickPackingIn P Ω) (σ : Equiv.Perm (Fin d)) :
    IsBrickPackingIn (fun i ↦ (P i).permuteAxes σ) (permuteSpace σ.symm '' Ω) := by
  refine ⟨h.1.permuteAxes σ, fun i ↦ ?_⟩
  have himg : ((P i).permuteAxes σ).toSet = permuteSpace σ.symm '' (P i).toSet := by
    simpa using ((P i).permuteSpace_image_toSet σ.symm).symm
  rw [himg]; exact Set.image_mono (h.2 i)
theorem IsPerfectBrickPackingIn.isBrickPackingIn (h : IsPerfectBrickPackingIn P Ω) :
    IsBrickPackingIn P Ω := h.1
theorem IsPerfectBrickPackingIn.volume_diff_eq_zero (h : IsPerfectBrickPackingIn P Ω) :
    MeasureTheory.volume (Ω \ ⋃ i, (P i).toSet) = 0 := h.2
theorem IsPerfectBrickPackingIn.comp_equiv (e : κ ≃ ι) :
    IsPerfectBrickPackingIn (P ∘ e) Ω ↔ IsPerfectBrickPackingIn P Ω := by
  simp only [isPerfectBrickPackingIn_iff, IsBrickPackingIn.comp_equiv, Function.comp_apply]
  rw [Function.Surjective.iUnion_comp e.surjective (fun i ↦ (P i).toSet)]
theorem IsPerfectBrickPackingIn.permuteAxes (h : IsPerfectBrickPackingIn P Ω)
    (σ : Equiv.Perm (Fin d)) :
    IsPerfectBrickPackingIn (fun i ↦ (P i).permuteAxes σ) (permuteSpace σ.symm '' Ω) := by
  refine ⟨h.1.permuteAxes σ, ?_⟩
  have himg : (⋃ i, ((P i).permuteAxes σ).toSet) = permuteSpace σ.symm '' ⋃ i, (P i).toSet := by
    rw [Set.image_iUnion]
    exact Set.iUnion_congr (fun i ↦ by simpa using ((P i).permuteSpace_image_toSet σ.symm).symm)
  rw [himg, ← Set.image_sdiff (permuteSpace σ.symm).injective, volume_image_permuteSpace, h.2]

private theorem volume_iUnion_toSet_eq_tsum_ofReal [Countable ι] (hP : IsBrickPacking P) :
    MeasureTheory.volume (⋃ i, (P i).toSet) = ∑' i, ENNReal.ofReal (P i).vol := by
  have hdisj : Pairwise fun i j ↦ Disjoint (P i).openSet (P j).openSet := fun i j hij ↦ by
    simpa only [Brick.interior_toSet_eq_openSet] using hP hij
  have hopen_vol : MeasureTheory.volume (⋃ i, (P i).openSet) = ∑' i, ENNReal.ofReal (P i).vol := by
    rw [measure_iUnion hdisj (fun i ↦ (P i).measurableSet_openSet)]; simp_rw [Brick.volume_openSet]
  have hdiff_null : MeasureTheory.volume ((⋃ i, (P i).toSet) \ ⋃ i, (P i).openSet) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null fun i ↦ (P i).volume_frontier_toSet)
    intro x ⟨hx₁, hx₂⟩; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx₁
    exact Set.mem_iUnion.mpr ⟨i, (P i).frontier_toSet_eq ▸
      ⟨hi, fun ho ↦ hx₂ (Set.mem_iUnion.mpr ⟨i, ho⟩)⟩⟩
  refine le_antisymm ?_
    (hopen_vol ▸ measure_mono (Set.iUnion_mono fun i ↦ (P i).openSet_subset_toSet))
  calc
    MeasureTheory.volume (⋃ i, (P i).toSet)
        ≤ MeasureTheory.volume ((⋃ i, (P i).toSet) ∩ ⋃ i, (P i).openSet) +
            MeasureTheory.volume ((⋃ i, (P i).toSet) \ ⋃ i, (P i).openSet) :=
          measure_le_inter_add_sdiff _ _ _
    _ ≤ MeasureTheory.volume (⋃ i, (P i).openSet) + 0 := by
          gcongr
          · exact Set.inter_subset_right
          · exact hdiff_null.le
    _ = ∑' i, ENNReal.ofReal (P i).vol := by rw [add_zero, hopen_vol]
/-- For a finite packing in `Ω`, the sum of the brick volumes is at most `volume Ω`. -/
theorem IsBrickPackingIn.ofReal_brickFamilyVol_le_volume [Fintype ι] (h : IsBrickPackingIn P Ω) :
    ENNReal.ofReal (brickFamilyVol P) ≤ MeasureTheory.volume Ω := by
  calc
    ENNReal.ofReal (brickFamilyVol P)
        = ∑ i : ι, ENNReal.ofReal (P i).vol :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (P i).vol_nonneg)
    _ = ∑' i : ι, ENNReal.ofReal (P i).vol := (tsum_fintype _).symm
    _ = MeasureTheory.volume (⋃ i, (P i).toSet) := (volume_iUnion_toSet_eq_tsum_ofReal h.1).symm
    _ ≤ MeasureTheory.volume Ω := measure_mono (Set.iUnion_subset h.2)
/-- For a finite packing in a finite-measure set `Ω`, `brickFamilyVol P ≤ (volume Ω).toReal`. -/
theorem IsBrickPackingIn.brickFamilyVol_le_volume_toReal [Fintype ι] (h : IsBrickPackingIn P Ω)
    (hΩ : MeasureTheory.volume Ω ≠ ⊤) : brickFamilyVol P ≤ (MeasureTheory.volume Ω).toReal := by
  have hle := ENNReal.toReal_mono hΩ h.ofReal_brickFamilyVol_le_volume
  rwa [ENNReal.toReal_ofReal (brickFamilyVol_nonneg P)] at hle
/-- In a countable perfect packing of `Ω`, the extended-real sum of brick volumes equals
`volume Ω`. -/
theorem tsum_ofReal_vol_eq_volume_of_isPerfectBrickPackingIn [Countable ι]
    (h : IsPerfectBrickPackingIn P Ω) :
    ∑' i, ENNReal.ofReal (P i).vol = MeasureTheory.volume Ω := by
  rw [← volume_iUnion_toSet_eq_tsum_ofReal h.1.1]
  refine le_antisymm (measure_mono (Set.iUnion_subset h.1.2)) ?_
  calc
    MeasureTheory.volume Ω
        ≤ MeasureTheory.volume (Ω ∩ ⋃ i, (P i).toSet) +
            MeasureTheory.volume (Ω \ ⋃ i, (P i).toSet) := measure_le_inter_add_sdiff _ _ _
    _ ≤ MeasureTheory.volume (⋃ i, (P i).toSet) + 0 := by
          gcongr
          · exact Set.inter_subset_right
          · exact h.2.le
    _ = MeasureTheory.volume (⋃ i, (P i).toSet) := add_zero _
/-- In a countable perfect packing of a finite-measure set `Ω`, the brick volumes are summable
with `brickTSumVol P = (volume Ω).toReal`. -/
theorem summable_vol_and_brickTSumVol_eq_of_isPerfectBrickPackingIn [Countable ι]
    (h : IsPerfectBrickPackingIn P Ω) (hΩ : MeasureTheory.volume Ω ≠ ⊤) :
    Summable (fun i ↦ (P i).vol) ∧ brickTSumVol P = (MeasureTheory.volume Ω).toReal := by
  have htsum := tsum_ofReal_vol_eq_volume_of_isPerfectBrickPackingIn h
  have hne : ∑' i, (((P i).vol.toNNReal : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
    simpa [ENNReal.ofReal] using htsum.trans_ne hΩ
  have hsum : Summable (fun i ↦ (P i).vol) := by
    simpa [Real.coe_toNNReal, (P _).vol_nonneg] using
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)
  refine ⟨hsum, ?_⟩
  have heq := ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (P i).vol_nonneg) hsum
  rw [← brickTSumVol_def, htsum] at heq
  simpa [ENNReal.toReal_ofReal (brickTSumVol_nonneg P)] using congrArg ENNReal.toReal heq
/-- Conversely, a countable packing in a finite-measure set `Ω` whose volumes sum to `volume Ω`
is a perfect packing. -/
theorem isPerfectBrickPackingIn_of_tsum_ofReal_vol_eq_volume [Countable ι]
    (hP : IsBrickPackingIn P Ω) (hΩ : MeasureTheory.volume Ω ≠ ⊤)
    (hvol : ∑' i, ENNReal.ofReal (P i).vol = MeasureTheory.volume Ω) :
    IsPerfectBrickPackingIn P Ω := by
  refine ⟨hP, ?_⟩
  have hadd := measure_inter_add_sdiff Ω (MeasurableSet.iUnion fun i ↦ (P i).measurableSet_toSet)
    (μ := MeasureTheory.volume)
  have hinter : Ω ∩ ⋃ i, (P i).toSet = ⋃ i, (P i).toSet :=
    Set.inter_eq_right.mpr (Set.iUnion_subset hP.2)
  have hU_vol : MeasureTheory.volume (⋃ i, (P i).toSet) = MeasureTheory.volume Ω := by
    rw [volume_iUnion_toSet_eq_tsum_ofReal hP.1, hvol]
  rw [hinter, hU_vol] at hadd
  exact WithTop.add_left_cancel hΩ (hadd.trans (add_zero _).symm)

end PackingLemmas

/-! ### Configurations of unpositioned brick families -/

/-- `P` is a configuration of `B` if each brick `P i` has the same sorted sidelengths as `B i`
(i.e., `P i` is obtained from `B i` by translation and axis permutation). -/
def IsConfigurationOf (B P : ι → Brick d) : Prop :=
  ∀ i, (P i).sortedSide = (B i).sortedSide

theorem isConfigurationOf_def (B P : ι → Brick d) :
    IsConfigurationOf B P = (∀ i, (P i).sortedSide = (B i).sortedSide) := rfl
@[simp, grind =] theorem isConfigurationOf_iff {B P : ι → Brick d} :
    IsConfigurationOf B P ↔ ∀ i, (P i).sortedSide = (B i).sortedSide := Iff.rfl

section ConfigurationLemmas

variable {B P B₁ B₂ B₃ : ι → Brick d}

theorem IsConfigurationOf.refl (B : ι → Brick d) : IsConfigurationOf B B := fun _ ↦ rfl
theorem IsConfigurationOf.symm (h : IsConfigurationOf B P) : IsConfigurationOf P B :=
  fun i ↦ (h i).symm
theorem IsConfigurationOf.trans (h₁₂ : IsConfigurationOf B₁ B₂) (h₂₃ : IsConfigurationOf B₂ B₃) :
    IsConfigurationOf B₁ B₃ := fun i ↦ (h₂₃ i).trans (h₁₂ i)
theorem IsConfigurationOf.comp (h : IsConfigurationOf B P) (f : κ → ι) :
    IsConfigurationOf (B ∘ f) (P ∘ f) := fun k ↦ h (f k)
theorem IsConfigurationOf.width_eq (h : IsConfigurationOf B P) (i : ι) :
    (P i).width = (B i).width := by simp [Brick.width_def, h i]
theorem IsConfigurationOf.height_eq (h : IsConfigurationOf B P) (i : ι) :
    (P i).height = (B i).height := by simp [Brick.height_def, h i]
theorem IsConfigurationOf.vol_eq (h : IsConfigurationOf B P) (i : ι) : (P i).vol = (B i).vol := by
  simp [Brick.vol_def, h i]
theorem IsConfigurationOf.ecc_eq (h : IsConfigurationOf B P) (i : ι) : (P i).ecc = (B i).ecc := by
  simp [Brick.ecc_def, h.vol_eq i, h.width_eq i]
theorem IsConfigurationOf.isCube_iff (h : IsConfigurationOf B P) (i : ι) :
    (P i).IsCube ↔ (B i).IsCube := by simp [Brick.isCube_def, h i]
theorem IsConfigurationOf.surf_eq (h : IsConfigurationOf B P) (i : ι) : (P i).surf = (B i).surf :=
  by simp [Brick.surf_def, h i]
theorem IsConfigurationOf.weightedSurf_eq (h : IsConfigurationOf B P) (δ : ℝ) (i : ι) :
    (P i).weightedSurf δ = (B i).weightedSurf δ := by simp [Brick.weightedSurf_def, h i]
theorem IsConfigurationOf.brickFamilyVol_eq [Fintype ι] (h : IsConfigurationOf B P) :
    brickFamilyVol P = brickFamilyVol B := Finset.sum_congr rfl (fun i _ ↦ h.vol_eq i)
theorem IsConfigurationOf.brickTSumVol_eq (h : IsConfigurationOf B P) :
    brickTSumVol P = brickTSumVol B := by simp_rw [brickTSumVol_def, h.vol_eq]
theorem IsConfigurationOf.brickFamilySurf_eq [Fintype ι] (h : IsConfigurationOf B P) :
    brickFamilySurf P = brickFamilySurf B := Finset.sum_congr rfl (fun i _ ↦ h.surf_eq i)
theorem IsConfigurationOf.brickFamilyWeightedSurf_eq [Fintype ι] (h : IsConfigurationOf B P)
    (δ : ℝ) : brickFamilyWeightedSurf δ P = brickFamilyWeightedSurf δ B :=
  Finset.sum_congr rfl (fun i _ ↦ h.weightedSurf_eq δ i)
theorem IsConfigurationOf.brickMaxWidth_eq [Fintype ι] [Nonempty ι] (h : IsConfigurationOf B P) :
    brickMaxWidth P = brickMaxWidth B := by simp [brickMaxWidth_def, h.width_eq]
theorem IsConfigurationOf.brickMinWidth_eq [Fintype ι] [Nonempty ι] (h : IsConfigurationOf B P) :
    brickMinWidth P = brickMinWidth B := by simp [brickMinWidth_def, h.width_eq]
theorem IsConfigurationOf.brickSizeDiscrepancy_eq [Fintype ι] [Nonempty ι]
    (h : IsConfigurationOf B P) : brickSizeDiscrepancy P = brickSizeDiscrepancy B := by
  simp [brickSizeDiscrepancy_def, h.brickMaxWidth_eq, h.brickMinWidth_eq]

end ConfigurationLemmas

/-- When `0 < d` and `B` is a cube, `P.sortedSide = B.sortedSide` iff `P` is a cube of the
same width as `B`. -/
theorem sortedSide_eq_iff_isCube_and_width_eq (hd : 0 < d) {P B : Brick d} (hB : B.IsCube) :
    P.sortedSide = B.sortedSide ↔ P.IsCube ∧ P.width = B.width := by
  refine ⟨fun h ↦ ⟨by simpa [Brick.isCube_def, h] using hB, ?_⟩, fun ⟨hP, hw⟩ ↦ ?_⟩
  · rw [P.width_eq_sortedSide_zero hd, B.width_eq_sortedSide_zero hd, h]
  · ext i; rw [hP.sortedSide_eq_width i, hw, hB.sortedSide_eq_width i]

theorem isConfigurationOf_iff_forall_isCube_and_width_eq (hd : 0 < d) {B P : ι → Brick d}
    (hB : ∀ i, (B i).IsCube) :
    IsConfigurationOf B P ↔ ∀ i, (P i).IsCube ∧ (P i).width = (B i).width :=
  forall_congr' (fun i ↦ sortedSide_eq_iff_isCube_and_width_eq hd (hB i))

/-- A brick family `B` can pack into `Ω` if some configuration of `B` packs into `Ω`. -/
def HasBrickPackingIn (B : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ P : ι → Brick d, IsConfigurationOf B P ∧ IsBrickPackingIn P Ω
theorem hasBrickPackingIn_def (B : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasBrickPackingIn B Ω = (∃ P : ι → Brick d, IsConfigurationOf B P ∧ IsBrickPackingIn P Ω) := rfl
@[simp, grind =] theorem hasBrickPackingIn_iff {B : ι → Brick d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    HasBrickPackingIn B Ω ↔ ∃ P : ι → Brick d, IsConfigurationOf B P ∧ IsBrickPackingIn P Ω :=
  Iff.rfl

/-- A brick family `B` can perfectly pack into `Ω` if some configuration of `B` is a perfect
packing in `Ω`. -/
def HasPerfectBrickPackingIn (B : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ P : ι → Brick d, IsConfigurationOf B P ∧ IsPerfectBrickPackingIn P Ω
theorem hasPerfectBrickPackingIn_def (B : ι → Brick d) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasPerfectBrickPackingIn B Ω =
      (∃ P : ι → Brick d, IsConfigurationOf B P ∧ IsPerfectBrickPackingIn P Ω) := rfl
@[simp, grind =] theorem hasPerfectBrickPackingIn_iff {B : ι → Brick d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} : HasPerfectBrickPackingIn B Ω ↔
      ∃ P : ι → Brick d, IsConfigurationOf B P ∧ IsPerfectBrickPackingIn P Ω := Iff.rfl

section HasPackingLemmas

variable {B : ι → Brick d} {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem HasPerfectBrickPackingIn.hasBrickPackingIn (h : HasPerfectBrickPackingIn B Ω) :
    HasBrickPackingIn B Ω := let ⟨P, hconf, hpack⟩ := h; ⟨P, hconf, hpack.isBrickPackingIn⟩
theorem HasBrickPackingIn.ofReal_brickFamilyVol_le_volume [Fintype ι] (h : HasBrickPackingIn B Ω) :
    ENNReal.ofReal (brickFamilyVol B) ≤ MeasureTheory.volume Ω := by
  obtain ⟨P, hconf, hpack⟩ := h
  rw [← hconf.brickFamilyVol_eq]; exact hpack.ofReal_brickFamilyVol_le_volume
theorem HasPerfectBrickPackingIn.tsum_ofReal_vol_eq_volume [Countable ι]
    (h : HasPerfectBrickPackingIn B Ω) :
    ∑' i, ENNReal.ofReal (B i).vol = MeasureTheory.volume Ω := by
  obtain ⟨P, hconf, hpack⟩ := h
  simp_rw [← hconf.vol_eq]; exact tsum_ofReal_vol_eq_volume_of_isPerfectBrickPackingIn hpack

end HasPackingLemmas

/-! ### Brick remainder partitions -/

/-- `C` and `B` form a brick remainder partition of `S` if their combined family `Sum.elim C B`
is a packing in `S` whose union equals `S`. -/
def IsBrickRemainderPartition (S : Set (EuclideanSpace ℝ (Fin d))) (C : ι → Brick d)
    (B : κ → Brick d) : Prop :=
  IsBrickPackingIn (Sum.elim C B) S ∧ S = (⋃ i, (C i).toSet) ∪ (⋃ j, (B j).toSet)

theorem isBrickRemainderPartition_def (S : Set (EuclideanSpace ℝ (Fin d))) (C : ι → Brick d)
    (B : κ → Brick d) : IsBrickRemainderPartition S C B =
      (IsBrickPackingIn (Sum.elim C B) S ∧ S = (⋃ i, (C i).toSet) ∪ (⋃ j, (B j).toSet)) := rfl
@[simp, grind =] theorem isBrickRemainderPartition_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    {C : ι → Brick d} {B : κ → Brick d} : IsBrickRemainderPartition S C B ↔
      IsBrickPackingIn (Sum.elim C B) S ∧ S = (⋃ i, (C i).toSet) ∪ (⋃ j, (B j).toSet) := Iff.rfl

section RemainderPartition

variable {S : Set (EuclideanSpace ℝ (Fin d))} {C : ι → Brick d} {B : κ → Brick d}

theorem IsBrickRemainderPartition.isBrickPackingIn_left (h : IsBrickRemainderPartition S C B) :
    IsBrickPackingIn C S :=
  ⟨fun _ _ hij ↦ h.1.1 (Sum.inl_injective.ne hij), fun i ↦ h.1.2 (Sum.inl i)⟩
theorem IsBrickRemainderPartition.isBrickPackingIn_right (h : IsBrickRemainderPartition S C B) :
    IsBrickPackingIn B S :=
  ⟨fun _ _ hij ↦ h.1.1 (Sum.inr_injective.ne hij), fun j ↦ h.1.2 (Sum.inr j)⟩
theorem IsBrickRemainderPartition.isPerfectBrickPackingIn_sum
    (h : IsBrickRemainderPartition S C B) : IsPerfectBrickPackingIn (Sum.elim C B) S := by
  refine ⟨h.1, ?_⟩
  have hunion : (⋃ x, (Sum.elim C B x).toSet) = (⋃ i, (C i).toSet) ∪ (⋃ j, (B j).toSet) := by
    ext x; simp [Sum.exists]
  rw [hunion, ← h.2, sdiff_self, measure_empty]
theorem IsBrickRemainderPartition.vol_eq_add [Fintype ι] [Fintype κ] {S₀ : Brick d}
    (h : IsBrickRemainderPartition S₀.toSet C B) :
    S₀.vol = brickFamilyVol C + brickFamilyVol B := by
  have htsum := tsum_ofReal_vol_eq_volume_of_isPerfectBrickPackingIn h.isPerfectBrickPackingIn_sum
  rw [S₀.volume_toSet, tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (Sum.elim C B x).vol_nonneg),
    ← brickFamilyVol_def, brickFamilyVol_sumElim] at htsum
  have hreal := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_ofReal (add_nonneg (brickFamilyVol_nonneg C) (brickFamilyVol_nonneg B)),
    ENNReal.toReal_ofReal S₀.vol_nonneg] at hreal
  exact hreal.symm
theorem IsBrickRemainderPartition.iUnion_right_eq_closure_diff [Finite κ]
    (h : IsBrickRemainderPartition S C B) :
    (⋃ j, (B j).toSet) = closure (S \ ⋃ i, (C i).toSet) := by
  refine le_antisymm (Set.iUnion_subset fun j ↦ ?_)
    (closure_minimal (fun x ⟨hxS, hxC⟩ ↦ (h.2 ▸ hxS).resolve_left hxC)
      (isClosed_iUnion_of_finite fun j ↦ (B j).isClosed_toSet))
  rw [← (B j).closure_interior_toSet]
  refine closure_mono fun x hx ↦ ⟨h.1.2 (Sum.inr j) ((B j).openSet_subset_toSet ?_), ?_⟩
  · simpa [Brick.interior_toSet_eq_openSet] using hx
  · rw [Set.mem_iUnion]; rintro ⟨i, hi⟩
    have hdisj := h.1.1 (show (Sum.inl i : ι ⊕ κ) ≠ Sum.inr j by simp)
    exact Set.disjoint_left.mp (Brick.disjoint_toSet_interior_of_disjoint_interior hdisj) hi hx

end RemainderPartition

/-! ### Simple solids and `ε`-snug packings -/

/-- A subset `S` of `EuclideanSpace ℝ (Fin d)` is a simple solid if it is connected and equals
a finite union of bricks. -/
def IsSimpleSolid (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsConnected S ∧ ∃ (n : ℕ) (D : Fin n → Brick d), S = ⋃ r, (D r).toSet
theorem isSimpleSolid_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSimpleSolid S = (IsConnected S ∧ ∃ (n : ℕ) (D : Fin n → Brick d), S = ⋃ r, (D r).toSet) :=
  rfl
@[simp, grind =] theorem isSimpleSolid_iff {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsSimpleSolid S ↔ IsConnected S ∧ ∃ (n : ℕ) (D : Fin n → Brick d), S = ⋃ r, (D r).toSet :=
  Iff.rfl

section SimpleSolid

variable {S : Set (EuclideanSpace ℝ (Fin d))}

theorem IsSimpleSolid.isConnected (h : IsSimpleSolid S) : IsConnected S := h.1
theorem IsSimpleSolid.isClosed (h : IsSimpleSolid S) : IsClosed S := by
  obtain ⟨_, _, D, rfl⟩ := h; exact isClosed_iUnion_of_finite fun r ↦ (D r).isClosed_toSet
theorem IsSimpleSolid.isCompact (h : IsSimpleSolid S) : IsCompact S := by
  obtain ⟨_, _, D, rfl⟩ := h; exact isCompact_iUnion fun r ↦ (D r).isCompact_toSet
theorem IsSimpleSolid.measurableSet (h : IsSimpleSolid S) : MeasurableSet S :=
  h.isClosed.measurableSet
theorem Brick.isSimpleSolid_toSet (B : Brick d) : IsSimpleSolid B.toSet :=
  ⟨B.convex_toSet.isConnected B.toSet_nonempty, 1, fun _ ↦ B, by ext x; simp⟩
theorem IsSimpleSolid.image_permuteSpace (h : IsSimpleSolid S) (σ : Equiv.Perm (Fin d)) :
    IsSimpleSolid (permuteSpace σ '' S) := by
  obtain ⟨hconn, n, D, rfl⟩ := h
  refine ⟨hconn.image _ (permuteSpace σ).continuous.continuousOn, n,
    fun r ↦ (D r).permuteAxes σ.symm, ?_⟩
  rw [Set.image_iUnion]; exact Set.iUnion_congr (fun r ↦ (D r).permuteSpace_image_toSet σ)

end SimpleSolid

section Snug

variable [Fintype ι] [Nonempty ι]

/-- A packing of a finite nonempty brick family `P` in a simple solid `S` is `ε`-snug if `ε > 0`
and the unshared portion of `frontier (P i).toSet` and of `frontier S` each have
`(d - 1)`-dimensional Euclidean Hausdorff measure at most
`ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1))`. -/
noncomputable def IsSnugPacking (ε : ℝ) (P : ι → Brick d)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < ε ∧ IsSimpleSolid S ∧ IsBrickPackingIn P S ∧
    (∀ i : ι, μHE[d - 1]
      (frontier (P i).toSet \ (frontier S ∪ ⋃ (j : ι) (_ : j ≠ i), frontier (P j).toSet)) ≤
        ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1))) ∧
    μHE[d - 1] (frontier S \ ⋃ i : ι, frontier (P i).toSet) ≤
      ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1))
theorem isSnugPacking_def (ε : ℝ) (P : ι → Brick d) (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSnugPacking ε P S = (0 < ε ∧ IsSimpleSolid S ∧ IsBrickPackingIn P S ∧
      (∀ i : ι, μHE[d - 1]
        (frontier (P i).toSet \ (frontier S ∪ ⋃ (j : ι) (_ : j ≠ i), frontier (P j).toSet)) ≤
          ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1))) ∧
      μHE[d - 1] (frontier S \ ⋃ i : ι, frontier (P i).toSet) ≤
        ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1))) := rfl
@[simp, grind =] theorem isSnugPacking_iff {ε : ℝ} {P : ι → Brick d}
    {S : Set (EuclideanSpace ℝ (Fin d))} : IsSnugPacking ε P S ↔
      0 < ε ∧ IsSimpleSolid S ∧ IsBrickPackingIn P S ∧
        (∀ i : ι, μHE[d - 1]
          (frontier (P i).toSet \ (frontier S ∪ ⋃ (j : ι) (_ : j ≠ i), frontier (P j).toSet)) ≤
            ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1))) ∧
        μHE[d - 1] (frontier S \ ⋃ i : ι, frontier (P i).toSet) ≤
          ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1)) := Iff.rfl

section SnugLemmas

variable {ε ε₁ ε₂ K : ℝ} {P : ι → Brick d} {S : Set (EuclideanSpace ℝ (Fin d))}

theorem IsSnugPacking.pos (h : IsSnugPacking ε P S) : 0 < ε := h.1
theorem IsSnugPacking.isSimpleSolid (h : IsSnugPacking ε P S) : IsSimpleSolid S := h.2.1
theorem IsSnugPacking.isBrickPackingIn (h : IsSnugPacking ε P S) : IsBrickPackingIn P S := h.2.2.1
theorem IsSnugPacking.brick_boundary_le (h : IsSnugPacking ε P S) (i : ι) :
    μHE[d - 1]
      (frontier (P i).toSet \ (frontier S ∪ ⋃ (j : ι) (_ : j ≠ i), frontier (P j).toSet)) ≤
        ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1)) := h.2.2.2.1 i
theorem IsSnugPacking.solid_boundary_le (h : IsSnugPacking ε P S) :
    μHE[d - 1] (frontier S \ ⋃ i : ι, frontier (P i).toSet) ≤
      ENNReal.ofReal ((brickMaxWidth P * ε) ^ (d - 1)) := h.2.2.2.2

/-- Increasing the snugness parameter `ε` preserves `IsSnugPacking`. -/
theorem IsSnugPacking.mono (hε : ε₁ ≤ ε₂) (h : IsSnugPacking ε₁ P S) :
    IsSnugPacking ε₂ P S := by
  have hof := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (brickMaxWidth_nonneg P) h.pos.le)
    (mul_le_mul_of_nonneg_left hε (brickMaxWidth_nonneg P)) (d - 1))
  exact ⟨h.pos.trans_le hε, h.isSimpleSolid, h.isBrickPackingIn,
    fun i ↦ (h.brick_boundary_le i).trans hof, h.solid_boundary_le.trans hof⟩

/-- Rescaling helper: a constant multiple `K * (brickMaxWidth P * ε) ^ (d - 1)` in the boundary
measure estimates yields an `ε'`-snug packing with `ε' = K ^ (1 / (d - 1)) * ε`. -/
theorem IsSnugPacking.of_const_mul (hd : 1 < d) (hε : 0 < ε) (hK : 0 < K)
    (hS : IsSimpleSolid S) (hP : IsBrickPackingIn P S)
    (hbrick : ∀ i : ι, μHE[d - 1]
      (frontier (P i).toSet \ (frontier S ∪ ⋃ (j : ι) (_ : j ≠ i), frontier (P j).toSet)) ≤
        ENNReal.ofReal (K * (brickMaxWidth P * ε) ^ (d - 1)))
    (hsolid : μHE[d - 1] (frontier S \ ⋃ i : ι, frontier (P i).toSet) ≤
      ENNReal.ofReal (K * (brickMaxWidth P * ε) ^ (d - 1))) :
    IsSnugPacking (K ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * ε) P S := by
  have hm0 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (brickMaxWidth P * (K ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * ε)) ^ (d - 1) =
      K * (brickMaxWidth P * ε) ^ (d - 1) := by
    rw [mul_left_comm, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hK.le,
      one_div_mul_cancel hm0, Real.rpow_one]
  refine ⟨mul_pos (Real.rpow_pos_of_pos hK _) hε, hS, hP, fun i ↦ ?_, ?_⟩ <;> rw [hpow]
  · exact hbrick i
  · exact hsolid

theorem IsSnugPacking.permuteAxes (h : IsSnugPacking ε P S) (σ : Equiv.Perm (Fin d)) :
    IsSnugPacking ε (fun i ↦ (P i).permuteAxes σ) (permuteSpace σ.symm '' S) := by
  have hmax : brickMaxWidth (fun i ↦ (P i).permuteAxes σ) = brickMaxWidth P := by
    simp [brickMaxWidth_def]
  have himg_S : frontier (permuteSpace σ.symm '' S) = permuteSpace σ.symm '' frontier S :=
    ((permuteSpace σ.symm).toHomeomorph.image_frontier S).symm
  have himg_i (r : ι) : frontier ((P r).permuteAxes σ).toSet =
      permuteSpace σ.symm '' frontier (P r).toSet := by
    simpa using ((P r).permuteSpace_image_frontier_toSet σ.symm).symm
  refine ⟨h.pos, h.isSimpleSolid.image_permuteSpace σ.symm, h.isBrickPackingIn.permuteAxes σ,
    fun i ↦ ?_, ?_⟩
  · have himg_j : (⋃ (j : ι) (_ : j ≠ i), frontier ((P j).permuteAxes σ).toSet) =
        permuteSpace σ.symm '' ⋃ (j : ι) (_ : j ≠ i), frontier (P j).toSet := by
      simp_rw [Set.image_iUnion, himg_i]
    rw [himg_i i, himg_S, himg_j, ← Set.image_union,
      ← Set.image_sdiff (permuteSpace σ.symm).injective,
      euclideanHausdorffMeasure_image_permuteSpace, hmax]; exact h.brick_boundary_le i
  · have himg_P : (⋃ i : ι, frontier ((P i).permuteAxes σ).toSet) =
        permuteSpace σ.symm '' ⋃ i : ι, frontier (P i).toSet := by
      simp_rw [Set.image_iUnion, himg_i]
    rw [himg_S, himg_P, ← Set.image_sdiff (permuteSpace σ.symm).injective,
      euclideanHausdorffMeasure_image_permuteSpace, hmax]; exact h.solid_boundary_le

end SnugLemmas
end Snug
end Packings

end Papers.arxiv_2204_06038

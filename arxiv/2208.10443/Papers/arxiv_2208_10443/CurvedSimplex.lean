module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Curved Simplex Geometry and Gordon–Hall Blending

Formalization of the curved-triangle geometry, Gordon–Hall transfinite blending map,
reference-simplex bounding disk, quarter-disk bijectivity, and Section 5.1 curved circular sector
for planar Newtonian potential evaluation (`test225.tex`,
`arXiv:2208.10443v4`). All declarations live in `namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Unit reference simplex**: `unitRefSimplex`, `mem_unitRefSimplex_iff`, `isClosed_unitRefSimplex`,
  `isCompact_unitRefSimplex`, `convex_unitRefSimplex`, `unitRefSimplex_eq_convexHull`,
  `volume_unitRefSimplex`.
* **Gordon–Hall blending map**: `gordonHallTriangle`, `gordonHallTriangle_eq_convex_decomp`,
  `gordonHallTriangle_eq_chord_segment`, vertex/edge trace lemmas, `gordonHallTriangle_of_straight`,
  `continuousOn_gordonHallTriangle`.
* **Containment, bijectivity, and star-shaped counterexample**:
  `gordonHallTriangle_mapsTo_of_convex`, `gordonHallTriangle_straight_injOn`,
  `gordonHallTriangle_straight_surjOn`, `gordonHallTriangle_straight_bijOn`, `quarterArc`,
  `gordonHallTriangle_quarterDisk_mem`, `gordonHallTriangle_quarterDisk_injOn`,
  `gordonHallTriangle_quarterDisk_surjOn`, `gordonHallTriangle_quarterDisk_bijOn`,
  `nonConvexStarCurve`, `nonConvexStarCurve_starShaped`,
  `not_injOn_gordonHallTriangle_nonConvexStarCurve`, `nonConvexStarTriangle`,
  `starConvex_nonConvexStarTriangle`, `nonConvexStarCurve_subset_nonConvexStarTriangle`,
  `not_mapsTo_gordonHallTriangle_nonConvexStarCurve`.
* **Bounding disk, quarter-disk, and v4 curved circular sector**:
  `unitRefSimplex_subset_boundingCircle`, `simplexBoundingDiskMap`,
  `simplexBoundingDiskMap_mapsTo_closedBall`, `quarterDisk`, `quarterDisk_eq_polar_image`,
  `volume_quarterDisk`, `curvedSectorV4`, `curvedSectorV4Arc`, `curvedSectorV4_eq_halfspace_inter`,
  `isClosed_curvedSectorV4`, `convex_curvedSectorV4`, `gordonHallTriangle_curvedSectorV4_bijOn`.

## Source correspondence

* `test225.tex` (Section 3 `\label{sec:mono}`,
  lines 586–599; bounding circle & disk rescaling / Gordon–Hall quarter-disk domain):
  `unitRefSimplex`, `unitRefSimplex_eq_convexHull`, `volume_unitRefSimplex`, `gordonHallTriangle`,
  `gordonHallTriangle_eq_convex_decomp`, `gordonHallTriangle_eq_chord_segment`,
  vertex/edge trace lemmas, `continuousOn_gordonHallTriangle`,
  `gordonHallTriangle_mapsTo_of_convex`, `gordonHallTriangle_straight_injOn`,
  `gordonHallTriangle_straight_surjOn`, `gordonHallTriangle_straight_bijOn`,
  `unitRefSimplex_subset_boundingCircle`, `simplexBoundingDiskMap`,
  `simplexBoundingDiskMap_mapsTo_closedBall`, `quarterDisk`, `quarterDisk_eq_polar_image`,
  `volume_quarterDisk`, `quarterArc`, `gordonHallTriangle_quarterDisk_mem`,
  `gordonHallTriangle_quarterDisk_injOn`, `gordonHallTriangle_quarterDisk_surjOn`,
  `gordonHallTriangle_quarterDisk_bijOn`, `not_injOn_gordonHallTriangle_nonConvexStarCurve`,
  `nonConvexStarTriangle`, `starConvex_nonConvexStarTriangle`,
  `not_mapsTo_gordonHallTriangle_nonConvexStarCurve`.
* `test225.tex` (Section 5.1 `\label{sec:bimo}`, lines 1064–1157): `curvedSectorV4`,
  `curvedSectorV4Arc`,
  `curvedSectorV4_eq_halfspace_inter`, `isClosed_curvedSectorV4`, `convex_curvedSectorV4`,
  `gordonHallTriangle_curvedSectorV4_bijOn`.

## Formalization notes

1. **Gordon–Hall blending star-shapedness (`test225.tex:586-599`, `\label{for:blend}` in
   `arXiv:2208.10443v4`)**: Star-shapedness of the curved side from the opposite vertex `O` alone
   guarantees neither injectivity (`nonConvexStarCurve_starShaped`,
   `not_injOn_gordonHallTriangle_nonConvexStarCurve`) nor containment inside the star-shaped
   curved triangle `nonConvexStarTriangle` (`starConvex_nonConvexStarTriangle`,
   `not_mapsTo_gordonHallTriangle_nonConvexStarCurve`), because `ρ(ξ, η)` interpolates along
   chords from `γ(L(1 - ξ))` to `ξ γ(0) + (1 - ξ) O` (`gordonHallTriangle_eq_chord_segment`)
   rather than radially from `O`. On convex or suitably aligned domains such as `quarterDisk` and
   the Section 5.1 circular sector `curvedSectorV4`, `ρ` is a bijection
   (`gordonHallTriangle_quarterDisk_bijOn`, `gordonHallTriangle_curvedSectorV4_bijOn`).
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set
open scoped Topology

private lemma euclid2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma euclid2_ext_iff {p q : EuclideanSpace ℝ (Fin 2)} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ ?_⟩; ext i; fin_cases i <;> assumption

private lemma volume_coord_eq_zero (i : Fin 2) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p i = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  refine Measure.addHaar_submodule volume S fun htop ↦ ?_
  have hmem : EuclideanSpace.single i (1 : ℝ) ∈ S := by rw [htop]; trivial
  have hzero : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i = 0 := hmem
  simp at hzero

private lemma volume_sum_eq_one : volume {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 1} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap + (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker L
  have hne : S ≠ ⊤ := fun htop ↦ by
    have hmem : !₂[(1 : ℝ), 0] ∈ S := by rw [htop]; trivial
    have hzero : L !₂[(1 : ℝ), 0] = 0 := hmem; simp [L, EuclideanSpace.proj] at hzero
  have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + !₂[(1 : ℝ), 0]) ⁻¹'
      {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 1} = (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe, S, LinearMap.mem_ker, L,
      LinearMap.add_apply, ContinuousLinearMap.coe_coe, EuclideanSpace.proj, PiLp.proj_apply,
      PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> intro h <;> linarith
  have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 1} :=
    (isClosed_eq ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
      (EuclideanSpace.proj (1 : Fin 2)).continuous) continuous_const).measurableSet
  rw [← (measurePreserving_add_right volume !₂[(1 : ℝ), 0]).measure_preimage
    hmeas.nullMeasurableSet, hpre]
  exact Measure.addHaar_submodule volume S hne

private noncomputable def coordSignEquiv (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[a * p 0, b * p 1]
  invFun p := !₂[a * p 0, b * p 1]
  left_inv p := by rw [euclid2_ext_iff]; simp [← mul_assoc, ← sq, ha, hb]
  right_inv p := by rw [euclid2_ext_iff]; simp [← mul_assoc, ← sq, ha, hb]
  map_add' p q := by rw [euclid2_ext_iff]; simp [mul_add]
  map_smul' c p := by rw [euclid2_ext_iff]; simp [mul_left_comm]
  norm_map' p := by
    change ‖!₂[a * p 0, b * p 1]‖ = ‖p‖
    have hsq : ‖!₂[a * p 0, b * p 1]‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [euclid2_norm_sq, euclid2_norm_sq]; simp [mul_pow, ha, hb]
    nlinarith [norm_nonneg !₂[a * p 0, b * p 1], norm_nonneg p]

/-! ### Section 1: Unit Reference Simplex -/

section UnitRefSimplex

/-- The standard closed right-angled unit simplex `{(x, y) ∈ ℝ² | 0 ≤ x ≤ 1, 0 ≤ y ≤ 1 - x}`. -/
def unitRefSimplex : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 - p 0}

lemma unitRefSimplex_def :
    unitRefSimplex = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 - p 0} :=
  rfl

@[simp, grind =]
theorem mem_unitRefSimplex_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitRefSimplex ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 - p 0 := Iff.rfl

/-- The origin `(0, 0)` belongs to `unitRefSimplex`. -/
theorem origin_mem_unitRefSimplex : !₂[(0 : ℝ), 0] ∈ unitRefSimplex := by
  simp [mem_unitRefSimplex_iff]

/-- The vertex `(1, 0)` belongs to `unitRefSimplex`. -/
theorem e0_mem_unitRefSimplex : !₂[(1 : ℝ), 0] ∈ unitRefSimplex := by
  simp [mem_unitRefSimplex_iff]

/-- The vertex `(0, 1)` belongs to `unitRefSimplex`. -/
theorem e1_mem_unitRefSimplex : !₂[(0 : ℝ), 1] ∈ unitRefSimplex := by
  simp [mem_unitRefSimplex_iff]

/-- The point `(1, 1)` does not belong to `unitRefSimplex`. -/
theorem not_mem_unitRefSimplex_one_one : !₂[(1 : ℝ), 1] ∉ unitRefSimplex := by
  simp [mem_unitRefSimplex_iff]

/-- The unit reference simplex is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitRefSimplex : IsClosed unitRefSimplex := by
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have heq : unitRefSimplex =
      ({p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ p 0} ∩ {p | p 0 ≤ 1}) ∩
        ({p | (0 : ℝ) ≤ p 1} ∩ {p | p 1 ≤ 1 - p 0}) := by
    ext p; simp [mem_unitRefSimplex_iff, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 (continuous_const.sub hc0)))

/-- The unit reference simplex is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitRefSimplex : IsCompact unitRefSimplex := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    isClosed_unitRefSimplex fun p hp ↦ ?_
  rw [mem_unitRefSimplex_iff] at hp; rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by rw [euclid2_norm_sq]; nlinarith
  nlinarith [norm_nonneg p]

/-- The unit reference simplex is convex. -/
theorem convex_unitRefSimplex : Convex ℝ unitRefSimplex := by
  intro p hp q hq a b ha hb hab
  rw [mem_unitRefSimplex_iff] at hp hq ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The unit reference simplex equals the convex hull of its three vertices `(0, 0)`, `(1, 0)`,
and `(0, 1)`. -/
theorem unitRefSimplex_eq_convexHull :
    unitRefSimplex =
      convexHull ℝ ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]}
  refine Set.Subset.antisymm (fun p hp ↦ ?_) (convexHull_min ?_ convex_unitRefSimplex)
  · rw [mem_unitRefSimplex_iff] at hp
    have hv0 : !₂[(0 : ℝ), 0] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hv1 : !₂[(1 : ℝ), 0] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hv2 : !₂[(0 : ℝ), 1] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    by_cases hs : p 0 + p 1 = 0
    · have hp_eq : p = !₂[(0 : ℝ), 0] := by
        rw [euclid2_ext_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by linarith, by linarith⟩
      simpa [hp_eq] using hv0
    · have hs_pos : 0 < p 0 + p 1 := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      let w : EuclideanSpace ℝ (Fin 2) :=
        (p 0 / (p 0 + p 1)) • !₂[(1 : ℝ), 0] + (p 1 / (p 0 + p 1)) • !₂[(0 : ℝ), 1]
      have hw : w ∈ convexHull ℝ S := convex_convexHull ℝ S hv1 hv2
        (div_nonneg hp.1 hs_pos.le) (div_nonneg hp.2.2.1 hs_pos.le) (by field_simp [hs])
      have hcomb : (1 - (p 0 + p 1)) • !₂[(0 : ℝ), 0] + (p 0 + p 1) • w ∈ convexHull ℝ S :=
        convex_convexHull ℝ S hv0 hw (by linarith) hs_pos.le (by ring)
      have hp_eq : (1 - (p 0 + p 1)) • !₂[(0 : ℝ), 0] + (p 0 + p 1) • w = p := by
        rw [euclid2_ext_iff]
        simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by field_simp [hs]; ring, by field_simp [hs]; ring⟩
      rwa [hp_eq] at hcomb
  · rintro p (rfl | rfl | rfl)
    · exact origin_mem_unitRefSimplex
    · exact e0_mem_unitRefSimplex
    · exact e1_mem_unitRefSimplex

/-- The two-dimensional Lebesgue measure (area) of `unitRefSimplex` equals `1 / 2`. -/
theorem volume_unitRefSimplex : volume unitRefSimplex = ENNReal.ofReal (1 / 2) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[(1 : ℝ), 1] - p
  let U : Set (EuclideanSpace ℝ (Fin 2)) := T ⁻¹' unitRefSimplex
  have hS_vol : volume S = 1 := by
    have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) = S := by
      ext p; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, S, Set.mem_ofPred_eq,
        MeasurableEquiv.toLp_symm_apply]
      refine ⟨fun h ↦ ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩, fun ⟨h0, h0', h1, h1'⟩ i ↦ ?_⟩
      fin_cases i
      · exact ⟨h0, h0'⟩
      · exact ⟨h1, h1'⟩
    have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi_pi]; simp [Real.volume_Icc]
  have hU_vol : volume U = volume unitRefSimplex :=
    (volume.measurePreserving_sub_left !₂[(1 : ℝ), 1]).measure_preimage
      isClosed_unitRefSimplex.measurableSet.nullMeasurableSet
  have hU_meas : MeasurableSet U :=
    isClosed_unitRefSimplex.measurableSet.preimage (continuous_const.sub continuous_id).measurable
  have hunion : unitRefSimplex ∪ U = S := by
    ext p; simp only [Set.mem_union, mem_unitRefSimplex_iff, U, Set.mem_preimage, T, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, S, Set.mem_ofPred_eq]
    refine ⟨by rintro (⟨h0, h0', h1, h1'⟩ | ⟨h0, h0', h1, h1'⟩) <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩, fun ⟨h0, h0', h1, h1'⟩ ↦ ?_⟩
    by_cases hsum : p 1 ≤ 1 - p 0
    · exact Or.inl ⟨h0, h0', h1, hsum⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hinter : volume (unitRefSimplex ∩ U) = 0 := by
    refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_) volume_sum_eq_one
    simp only [mem_unitRefSimplex_iff, U, Set.mem_preimage, T, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp1 hp2
    change p 0 + p 1 = 1; linarith
  have hadd := measure_union_add_inter unitRefSimplex hU_meas (μ := volume)
  rw [hunion, hS_vol, hinter, add_zero, hU_vol, ← two_mul] at hadd
  have hhalf : volume unitRefSimplex = 1 / 2 :=
    (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr (by simpa [mul_comm] using hadd.symm)
  rw [hhalf, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; simp

end UnitRefSimplex

/-! ### Section 2: Gordon–Hall Blending Map on Curved Triangles -/

section GordonHall

/-- The Gordon–Hall transfinite blending map `ρ` mapping the unit reference simplex onto a
curved triangle with opposite vertex `O` and curved bottom boundary `γ : [0, L] → ℝ²`,
continuously extended along `p 0 = 1` by `γ 0 + p 1 • (O - γ 0)`. -/
noncomputable def gordonHallTriangle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if p 0 = 1 then γ 0 + p 1 • (O - γ 0)
  else (1 - p 0 - p 1) • γ L + p 0 • γ 0 + p 1 • O +
    ((1 - p 0 - p 1) / (1 - p 0)) • (γ (L * (1 - p 0)) - (1 - p 0) • γ L - p 0 • γ 0)

lemma gordonHallTriangle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O p : EuclideanSpace ℝ (Fin 2)) :
    gordonHallTriangle γ L O p =
      if p 0 = 1 then γ 0 + p 1 • (O - γ 0)
      else (1 - p 0 - p 1) • γ L + p 0 • γ 0 + p 1 • O +
        ((1 - p 0 - p 1) / (1 - p 0)) • (γ (L * (1 - p 0)) - (1 - p 0) • γ L - p 0 • γ 0) := rfl

/-- Evaluation of `gordonHallTriangle` along the removable-singularity line `p 0 = 1`. -/
theorem gordonHallTriangle_apply_one (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O p : EuclideanSpace ℝ (Fin 2)) (hp : p 0 = 1) :
    gordonHallTriangle γ L O p = γ 0 + p 1 • (O - γ 0) := by simp [gordonHallTriangle_def, hp]

/-- Evaluation of `gordonHallTriangle` away from the removable-singularity line `p 0 = 1`. -/
theorem gordonHallTriangle_apply_ne_one (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O p : EuclideanSpace ℝ (Fin 2)) (hp : p 0 ≠ 1) :
    gordonHallTriangle γ L O p =
      (1 - p 0 - p 1) • γ L + p 0 • γ 0 + p 1 • O +
        ((1 - p 0 - p 1) / (1 - p 0)) • (γ (L * (1 - p 0)) - (1 - p 0) • γ L - p 0 • γ 0) := by
  simp [gordonHallTriangle_def, hp]

/-- Simplified relative-displacement identity for `gordonHallTriangle` away from `p 0 = 1`. -/
theorem gordonHallTriangle_eq_convex_decomp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O p : EuclideanSpace ℝ (Fin 2)) (hp : p 0 ≠ 1) :
    gordonHallTriangle γ L O p =
      γ 0 + ((1 - p 0 - p 1) / (1 - p 0)) • (γ (L * (1 - p 0)) - γ 0) + p 1 • (O - γ 0) := by
  rw [gordonHallTriangle_apply_ne_one γ L O p hp]
  have hne : 1 - p 0 ≠ 0 := sub_ne_zero.mpr hp.symm
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hne]; ring

/-- Chord-segment decomposition of `gordonHallTriangle`: for fixed `ξ = p 0 ≠ 1`, the map
interpolates linearly with parameter `t = p 1 / (1 - p 0)` from `γ (L * (1 - p 0))` to
`p 0 • γ 0 + (1 - p 0) • O`. -/
theorem gordonHallTriangle_eq_chord_segment (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O p : EuclideanSpace ℝ (Fin 2)) (hp : p 0 ≠ 1) :
    gordonHallTriangle γ L O p =
      (1 - p 1 / (1 - p 0)) • γ (L * (1 - p 0)) +
        (p 1 / (1 - p 0)) • (p 0 • γ 0 + (1 - p 0) • O) := by
  rw [gordonHallTriangle_eq_convex_decomp γ L O p hp]
  have hne : 1 - p 0 ≠ 0 := sub_ne_zero.mpr hp.symm
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hne]; ring

@[simp, grind =]
theorem gordonHallTriangle_zero_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) : gordonHallTriangle γ L O !₂[(0 : ℝ), 0] = γ L := by
  rw [gordonHallTriangle_eq_convex_decomp γ L O !₂[(0 : ℝ), 0] (by simp)]; simp

@[simp, grind =]
theorem gordonHallTriangle_one_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) : gordonHallTriangle γ L O !₂[(1 : ℝ), 0] = γ 0 := by
  rw [gordonHallTriangle_apply_one γ L O !₂[(1 : ℝ), 0] (by simp)]; simp

@[simp, grind =]
theorem gordonHallTriangle_zero_one (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) : gordonHallTriangle γ L O !₂[(0 : ℝ), 1] = O := by
  rw [gordonHallTriangle_eq_convex_decomp γ L O !₂[(0 : ℝ), 1] (by simp)]; simp

/-- Bottom curved-edge trace: `(ξ, 0) ↦ γ (L * (1 - ξ))` for all `ξ : ℝ`. -/
theorem gordonHallTriangle_bottom_edge (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    gordonHallTriangle γ L O !₂[ξ, 0] = γ (L * (1 - ξ)) := by
  by_cases hξ : ξ = 1
  · subst hξ; simp
  · rw [gordonHallTriangle_eq_convex_decomp γ L O !₂[ξ, 0] (by simpa)]
    simp [div_self (sub_ne_zero.mpr (Ne.symm hξ))]

/-- Left straight-edge trace: `(0, η) ↦ (1 - η) • γ L + η • O` for all `η : ℝ`. -/
theorem gordonHallTriangle_left_edge (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    gordonHallTriangle γ L O !₂[0, η] = (1 - η) • γ L + η • O := by
  rw [gordonHallTriangle_eq_convex_decomp γ L O !₂[0, η] (by simp)]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, mul_one, div_one]
  ring

/-- Hypotenuse straight-edge trace: `(ξ, 1 - ξ) ↦ ξ • γ 0 + (1 - ξ) • O` for all `ξ : ℝ`. -/
theorem gordonHallTriangle_hypotenuse_edge (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    gordonHallTriangle γ L O !₂[ξ, 1 - ξ] = ξ • γ 0 + (1 - ξ) • O := by
  by_cases hξ : ξ = 1
  · subst hξ; rw [gordonHallTriangle_apply_one γ L O !₂[1, 1 - 1] (by simp)]; simp
  · rw [gordonHallTriangle_eq_convex_decomp γ L O !₂[ξ, 1 - ξ] (by simpa)]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [sub_self, zero_div]; ring

/-- Straight-triangle reduction: when `γ` parameterizes the straight segment from `γ 0` to `γ L`
linearly on `[0, L]`, `gordonHallTriangle γ L O` reduces to the affine barycentric map on
`unitRefSimplex`. -/
theorem gordonHallTriangle_of_straight {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (O : EuclideanSpace ℝ (Fin 2))
    (hstraight : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ (L * u) = (1 - u) • γ 0 + u • γ L)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitRefSimplex) :
    gordonHallTriangle γ L O p = (1 - p 0 - p 1) • γ L + p 0 • γ 0 + p 1 • O := by
  rw [mem_unitRefSimplex_iff] at hp
  by_cases h1 : p 0 = 1
  · rw [gordonHallTriangle_apply_one γ L O p h1, h1, show p 1 = 0 by linarith]; simp
  · rw [gordonHallTriangle_apply_ne_one γ L O p h1, hstraight (1 - p 0) ⟨by linarith, by linarith⟩]
    have hcancel : (1 - (1 - p 0)) • γ 0 + (1 - p 0) • γ L - (1 - p 0) • γ L - p 0 • γ 0 = 0 := by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul]; ring
    rw [hcancel, smul_zero, add_zero]

/-- Continuity of the Gordon–Hall blending map on the entire closed unit reference simplex,
including the removable-singularity corner `(1, 0)`. -/
theorem continuousOn_gordonHallTriangle {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (O : EuclideanSpace ℝ (Fin 2)) (hL : 0 ≤ L) (hγ : ContinuousOn γ (Set.Icc 0 L)) :
    ContinuousOn (gordonHallTriangle γ L O) unitRefSimplex := by
  intro p hp
  have hp' := (mem_unitRefSimplex_iff p).mp hp
  have hmaps : Set.MapsTo (fun q : EuclideanSpace ℝ (Fin 2) ↦ L * (1 - q 0))
      unitRefSimplex (Set.Icc 0 L) := fun q hq ↦ by
    rw [mem_unitRefSimplex_iff] at hq; exact ⟨mul_nonneg hL (by linarith), by nlinarith⟩
  have hγcomp : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) ↦ γ (L * (1 - q 0)))
      unitRefSimplex := hγ.comp (continuous_const.mul
      (continuous_const.sub (EuclideanSpace.proj (0 : Fin 2)).continuous)).continuousOn hmaps
  by_cases h1 : p 0 = 1
  · have hp1 : p 1 = 0 := by linarith
    rw [ContinuousWithinAt, gordonHallTriangle_apply_one γ L O p h1, hp1, zero_smul, add_zero,
      tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun q ↦ ‖γ (L * (1 - q 0)) - γ 0‖ + |q 1| * ‖O - γ 0‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [mem_unitRefSimplex_iff] at hq; rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hq1 : q 0 = 1
      · rw [gordonHallTriangle_apply_one γ L O q hq1, show q 1 = 0 by linarith, zero_smul,
          add_zero, sub_self, norm_zero]; positivity
      · rw [gordonHallTriangle_eq_convex_decomp γ L O q hq1, show
          γ 0 + ((1 - q 0 - q 1) / (1 - q 0)) • (γ (L * (1 - q 0)) - γ 0) + q 1 • (O - γ 0) - γ 0 =
          ((1 - q 0 - q 1) / (1 - q 0)) • (γ (L * (1 - q 0)) - γ 0) + q 1 • (O - γ 0) by abel]
        have hpos : 0 < 1 - q 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hq1)).symm
        have hfrac0 : 0 ≤ (1 - q 0 - q 1) / (1 - q 0) := div_nonneg (by linarith) hpos.le
        have hfrac1 : (1 - q 0 - q 1) / (1 - q 0) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        calc ‖((1 - q 0 - q 1) / (1 - q 0)) • (γ (L * (1 - q 0)) - γ 0) + q 1 • (O - γ 0)‖
            ≤ ‖((1 - q 0 - q 1) / (1 - q 0)) • (γ (L * (1 - q 0)) - γ 0)‖ + ‖q 1 • (O - γ 0)‖ :=
              norm_add_le _ _
          _ = ((1 - q 0 - q 1) / (1 - q 0)) * ‖γ (L * (1 - q 0)) - γ 0‖ + |q 1| * ‖O - γ 0‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hfrac0, Real.norm_eq_abs]
          _ ≤ 1 * ‖γ (L * (1 - q 0)) - γ 0‖ + |q 1| * ‖O - γ 0‖ := by gcongr
          _ = ‖γ (L * (1 - q 0)) - γ 0‖ + |q 1| * ‖O - γ 0‖ := by rw [one_mul]
    · have hcont : Filter.Tendsto (fun q : EuclideanSpace ℝ (Fin 2) ↦ γ (L * (1 - q 0)))
          (𝓝[unitRefSimplex] p) (𝓝 (γ (L * (1 - p 0)))) := hγcomp p hp
      rw [h1, sub_self, mul_zero] at hcont
      have hq1 : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ |q 1| * ‖O - γ 0‖)
          unitRefSimplex p :=
        (((EuclideanSpace.proj (1 : Fin 2)).continuous.abs).mul continuous_const).continuousWithinAt
      have h2tend : Filter.Tendsto (fun q : EuclideanSpace ℝ (Fin 2) ↦ |q 1| * ‖O - γ 0‖)
          (𝓝[unitRefSimplex] p) (𝓝 0) := by simpa [hp1] using hq1.tendsto
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hcont).add h2tend
  · let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦
      γ 0 + ((1 - q 0 - q 1) / (1 - q 0)) • (γ (L * (1 - q 0)) - γ 0) + q 1 • (O - γ 0)
    have hopen : {q : EuclideanSpace ℝ (Fin 2) | q 0 ≠ 1} ∈ 𝓝 p :=
      (isOpen_ne.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).mem_nhds h1
    have heq : gordonHallTriangle γ L O =ᶠ[𝓝[unitRefSimplex] p] g := by
      filter_upwards [nhdsWithin_le_nhds hopen] with q hq
      exact gordonHallTriangle_eq_convex_decomp γ L O q hq
    have hc0 : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) unitRefSimplex p :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousWithinAt
    have hc1 : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) unitRefSimplex p :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousWithinAt
    have hfrac : ContinuousWithinAt
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 - q 0 - q 1) / (1 - q 0)) unitRefSimplex p :=
      ((continuousWithinAt_const.sub hc0).sub hc1).div (continuousWithinAt_const.sub hc0)
        (sub_ne_zero.mpr (Ne.symm h1))
    have hg : ContinuousWithinAt g unitRefSimplex p :=
      (continuousWithinAt_const.add
        (hfrac.smul ((hγcomp p hp).sub continuousWithinAt_const))).add
        (hc1.smul continuousWithinAt_const)
    exact hg.congr_of_eventuallyEq heq (gordonHallTriangle_eq_convex_decomp γ L O p h1)

/-- Convexity containment: if `S` is convex, contains `O`, and contains `γ '' [0, L]`, then
`gordonHallTriangle γ L O` maps `unitRefSimplex` into `S`. -/
theorem gordonHallTriangle_mapsTo_of_convex {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    {O : EuclideanSpace ℝ (Fin 2)} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : 0 ≤ L) (hS : Convex ℝ S) (hγ : γ '' Set.Icc 0 L ⊆ S) (hO : O ∈ S) :
    Set.MapsTo (gordonHallTriangle γ L O) unitRefSimplex S := by
  intro p hp; rw [mem_unitRefSimplex_iff] at hp
  have hγ0 : γ 0 ∈ S := hγ ⟨0, ⟨le_rfl, hL⟩, rfl⟩
  by_cases h1 : p 0 = 1
  · rw [gordonHallTriangle_apply_one γ L O p h1, show p 1 = 0 by linarith, zero_smul, add_zero]
    exact hγ0
  · rw [gordonHallTriangle_eq_chord_segment γ L O p h1]
    have hpos : 0 < 1 - p 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm h1)).symm
    exact hS (hγ ⟨L * (1 - p 0), ⟨mul_nonneg hL hpos.le, by nlinarith⟩, rfl⟩)
      (hS hγ0 hO hp.1 hpos.le (by ring))
      (sub_nonneg.mpr ((div_le_one hpos).mpr hp.2.2.2)) (div_nonneg hp.2.2.1 hpos.le) (by ring)

/-- Injectivity of `gordonHallTriangle` on `unitRefSimplex` for straight non-degenerate
triangles. -/
theorem gordonHallTriangle_straight_injOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (O : EuclideanSpace ℝ (Fin 2))
    (hstraight : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ (L * u) = (1 - u) • γ 0 + u • γ L)
    (hind : LinearIndependent ℝ ![γ 0 - γ L, O - γ L]) :
    Set.InjOn (gordonHallTriangle γ L O) unitRefSimplex := by
  intro p hp q hq heq
  rw [gordonHallTriangle_of_straight O hstraight hp,
    gordonHallTriangle_of_straight O hstraight hq] at heq
  have hcomb : (p 0 - q 0) • (γ 0 - γ L) + (p 1 - q 1) • (O - γ L) = 0 := by
    rw [← sub_eq_zero.mpr heq]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcoeff := Fintype.linearIndependent_iff.mp hind ![p 0 - q 0, p 1 - q 1]
    (by simpa [Fin.sum_univ_two] using hcomb)
  exact euclid2_ext_iff.mpr ⟨sub_eq_zero.mp (hcoeff 0), sub_eq_zero.mp (hcoeff 1)⟩

/-- Surjectivity of `gordonHallTriangle` onto the convex hull of `{γ 0, γ L, O}` when `γ`
parameterizes the straight edge linearly on `[0, L]`. -/
theorem gordonHallTriangle_straight_surjOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (O : EuclideanSpace ℝ (Fin 2))
    (hstraight : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ (L * u) = (1 - u) • γ 0 + u • γ L) :
    Set.SurjOn (gordonHallTriangle γ L O) unitRefSimplex (convexHull ℝ {γ 0, γ L, O}) := by
  let Lf : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ v 0 • (γ 0 - γ L) + v 1 • (O - γ L)
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let F : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ (1 - p 0 - p 1) • γ L + p 0 • γ 0 + p 1 • O
      linear := Lf
      map_vadd' := fun p v ↦ by
        ext i
        simp only [vadd_eq_add, Lf, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring }
  have himg_pts :
      F '' ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2))) =
        {γ 0, γ L, O} := by
    ext q; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl (by simp [F]))
      · exact Or.inl (by simp [F])
      · exact Or.inr (Or.inr (by simp [F]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨!₂[(1 : ℝ), 0], Or.inr (Or.inl rfl), by simp [F]⟩
      · exact ⟨!₂[(0 : ℝ), 0], Or.inl rfl, by simp [F]⟩
      · exact ⟨!₂[(0 : ℝ), 1], Or.inr (Or.inr rfl), by simp [F]⟩
  have himg : convexHull ℝ {γ 0, γ L, O} = F '' unitRefSimplex := by
    rw [unitRefSimplex_eq_convexHull, AffineMap.image_convexHull, himg_pts]
  intro q hq
  rw [himg] at hq
  rcases hq with ⟨p, hp, rfl⟩
  exact ⟨p, hp, gordonHallTriangle_of_straight O hstraight hp⟩

/-- Bijectivity of `gordonHallTriangle` from `unitRefSimplex` onto `convexHull ℝ {γ 0, γ L, O}`
for straight non-degenerate triangles. -/
theorem gordonHallTriangle_straight_bijOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (O : EuclideanSpace ℝ (Fin 2))
    (hstraight : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ (L * u) = (1 - u) • γ 0 + u • γ L)
    (hind : LinearIndependent ℝ ![γ 0 - γ L, O - γ L]) :
    Set.BijOn (gordonHallTriangle γ L O) unitRefSimplex (convexHull ℝ {γ 0, γ L, O}) := by
  refine ⟨fun p hp ↦ ?_, gordonHallTriangle_straight_injOn O hstraight hind,
    gordonHallTriangle_straight_surjOn O hstraight⟩
  rw [gordonHallTriangle_of_straight O hstraight hp]
  have hv0 : γ L ∈ convexHull ℝ ({γ 0, γ L, O} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hv1 : γ 0 ∈ convexHull ℝ ({γ 0, γ L, O} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hv2 : O ∈ convexHull ℝ ({γ 0, γ L, O} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  rw [mem_unitRefSimplex_iff] at hp
  by_cases hs : p 0 + p 1 = 0
  · have hp0 : p 0 = 0 := by linarith
    have hp1 : p 1 = 0 := by linarith
    simpa [hp0, hp1] using hv0
  · have hs_pos : 0 < p 0 + p 1 := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    have hw : (p 0 / (p 0 + p 1)) • γ 0 + (p 1 / (p 0 + p 1)) • O ∈
        convexHull ℝ ({γ 0, γ L, O} : Set (EuclideanSpace ℝ (Fin 2))) :=
      convex_convexHull ℝ _ hv1 hv2 (div_nonneg hp.1 hs_pos.le)
        (div_nonneg hp.2.2.1 hs_pos.le) (by field_simp [hs])
    have hcomb : (1 - (p 0 + p 1)) • γ L +
        (p 0 + p 1) • ((p 0 / (p 0 + p 1)) • γ 0 + (p 1 / (p 0 + p 1)) • O) ∈
        convexHull ℝ ({γ 0, γ L, O} : Set (EuclideanSpace ℝ (Fin 2))) :=
      convex_convexHull ℝ _ hv0 hw (by linarith) hs_pos.le (by ring)
    have heq : (1 - (p 0 + p 1)) • γ L +
        (p 0 + p 1) • ((p 0 / (p 0 + p 1)) • γ 0 + (p 1 / (p 0 + p 1)) • O) =
        (1 - p 0 - p 1) • γ L + p 0 • γ 0 + p 1 • O := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hs]; ring
    rwa [heq] at hcomb

end GordonHall

/-! ### Section 3: Bounding Disk and Quarter-Disk Area -/

section BoundingDiskAndQuarterDisk

/-- Every point of `unitRefSimplex` lies inside the closed disk centered at `(1/3, 1/3)` of
squared radius `5/9`. -/
theorem unitRefSimplex_subset_boundingCircle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitRefSimplex) : (p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2 ≤ 5 / 9 := by
  rw [mem_unitRefSimplex_iff] at hp; nlinarith

/-- The bounding circle inequality is attained with equality at `(1, 0)`. -/
theorem boundingCircle_eq_at_e0 :
    ((!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 - 1 / 3) ^ 2 +
      ((!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 - 1 / 3) ^ 2 = 5 / 9 := by norm_num

/-- The bounding circle inequality is attained with equality at `(0, 1)`. -/
theorem boundingCircle_eq_at_e1 :
    ((!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 - 1 / 3) ^ 2 +
      ((!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 - 1 / 3) ^ 2 = 5 / 9 := by norm_num

/-- The origin `(0, 0)` lies strictly inside the bounding circle, at squared distance `2 / 9`. -/
theorem boundingCircle_lt_at_origin :
    ((!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 - 1 / 3) ^ 2 +
      ((!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 - 1 / 3) ^ 2 < 5 / 9 := by norm_num

/-- Affine rescaling mapping the bounding disk centered at `(1/3, 1/3)` of radius `√5 / 3`
onto the closed unit disk centered at the origin. -/
noncomputable def simplexBoundingDiskMap (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (3 / Real.sqrt 5) • (p - !₂[(1 : ℝ) / 3, 1 / 3])

lemma simplexBoundingDiskMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    simplexBoundingDiskMap p = (3 / Real.sqrt 5) • (p - !₂[(1 : ℝ) / 3, 1 / 3]) := rfl

@[simp, grind =]
theorem simplexBoundingDiskMap_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    simplexBoundingDiskMap p 0 = (3 / Real.sqrt 5) * (p 0 - 1 / 3) := by
  simp [simplexBoundingDiskMap_def]

@[simp, grind =]
theorem simplexBoundingDiskMap_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    simplexBoundingDiskMap p 1 = (3 / Real.sqrt 5) * (p 1 - 1 / 3) := by
  simp [simplexBoundingDiskMap_def]

private lemma norm_sq_simplexBoundingDiskMap (p : EuclideanSpace ℝ (Fin 2)) :
    ‖simplexBoundingDiskMap p‖ ^ 2 = (9 / 5) * ((p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2) := by
  rw [euclid2_norm_sq, simplexBoundingDiskMap_apply_zero, simplexBoundingDiskMap_apply_one]
  have hmul : (3 / Real.sqrt 5) ^ 2 = 9 / 5 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc ((3 / Real.sqrt 5) * (p 0 - 1 / 3)) ^ 2 + ((3 / Real.sqrt 5) * (p 1 - 1 / 3)) ^ 2
      = (3 / Real.sqrt 5) ^ 2 * ((p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2) := by ring
    _ = (9 / 5) * ((p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2) := by rw [hmul]

/-- `simplexBoundingDiskMap` maps `unitRefSimplex` into `Metric.closedBall 0 1`. -/
theorem simplexBoundingDiskMap_mapsTo_closedBall :
    Set.MapsTo simplexBoundingDiskMap unitRefSimplex (Metric.closedBall 0 1) := fun p hp ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖simplexBoundingDiskMap p‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_simplexBoundingDiskMap]; nlinarith [unitRefSimplex_subset_boundingCircle hp]
  nlinarith [norm_nonneg (simplexBoundingDiskMap p)]

/-- The vertex `(1, 0)` maps onto `Metric.sphere 0 1`. -/
theorem simplexBoundingDiskMap_e0_mem_sphere :
    simplexBoundingDiskMap !₂[(1 : ℝ), 0] ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖simplexBoundingDiskMap !₂[(1 : ℝ), 0]‖ ^ 2 = 1 := by
    rw [norm_sq_simplexBoundingDiskMap]; norm_num
  nlinarith [norm_nonneg (simplexBoundingDiskMap !₂[(1 : ℝ), 0])]

/-- The vertex `(0, 1)` maps onto `Metric.sphere 0 1`. -/
theorem simplexBoundingDiskMap_e1_mem_sphere :
    simplexBoundingDiskMap !₂[(0 : ℝ), 1] ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖simplexBoundingDiskMap !₂[(0 : ℝ), 1]‖ ^ 2 = 1 := by
    rw [norm_sq_simplexBoundingDiskMap]; norm_num
  nlinarith [norm_nonneg (simplexBoundingDiskMap !₂[(0 : ℝ), 1])]

/-- The origin `(0, 0)` maps into `Metric.ball 0 1`. -/
theorem simplexBoundingDiskMap_origin_mem_ball :
    simplexBoundingDiskMap !₂[(0 : ℝ), 0] ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖simplexBoundingDiskMap !₂[(0 : ℝ), 0]‖ ^ 2 < 1 := by
    rw [norm_sq_simplexBoundingDiskMap]; norm_num
  nlinarith [norm_nonneg (simplexBoundingDiskMap !₂[(0 : ℝ), 0])]

/-- The closed first-quadrant quarter-disk of radius `R` centered at the origin. -/
def quarterDisk (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ ‖p‖ ≤ R}

lemma quarterDisk_def (R : ℝ) :
    quarterDisk R = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ ‖p‖ ≤ R} := rfl

@[simp, grind =]
theorem mem_quarterDisk_iff (R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ quarterDisk R ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ ‖p‖ ≤ R := Iff.rfl

/-- The origin belongs to `quarterDisk R` whenever `0 ≤ R`. -/
theorem origin_mem_quarterDisk {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ quarterDisk R := by simp [mem_quarterDisk_iff, hR]

/-- The point `(-1, 0)` does not belong to `quarterDisk R` for any radius `R`. -/
theorem neg_e0_not_mem_quarterDisk (R : ℝ) : !₂[(-1 : ℝ), 0] ∉ quarterDisk R := by
  simp [mem_quarterDisk_iff]

/-- Every quarter-disk is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_quarterDisk (R : ℝ) : IsClosed (quarterDisk R) := by
  have heq : quarterDisk R =
      ({p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ p 0} ∩ {p | (0 : ℝ) ≤ p 1}) ∩ {p | ‖p‖ ≤ R} := by
    ext p; simp [mem_quarterDisk_iff, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)).inter
    (isClosed_le (continuous_norm (E := EuclideanSpace ℝ (Fin 2))) continuous_const)

private def sectorDisk (α R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 1 ∧ p 1 * Real.cos α ≤ p 0 * Real.sin α ∧ ‖p‖ ≤ R}

private lemma sectorDisk_pi_div_two (R : ℝ) : sectorDisk (Real.pi / 2) R = quarterDisk R := by
  ext p
  simp only [sectorDisk, Set.mem_ofPred_eq, mem_quarterDisk_iff, Real.cos_pi_div_two, mul_zero,
    Real.sin_pi_div_two, mul_one]
  tauto

private lemma sectorDisk_eq_polar_image {α R : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hR : 0 ≤ R) :
    sectorDisk α R = {p | ∃ r ∈ Set.Icc (0 : ℝ) R, ∃ θ ∈ Set.Icc (0 : ℝ) α,
      p = !₂[r * Real.cos θ, r * Real.sin θ]} := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcosα : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  ext p; constructor
  · rintro ⟨hp1, hsec, hnorm⟩
    have hp0 : 0 ≤ p 0 := by nlinarith [mul_nonneg hp1 hcosα]
    by_cases h0 : ‖p‖ = 0
    · refine ⟨0, ⟨le_rfl, hR⟩, 0, ⟨le_rfl, hα0.le⟩, ?_⟩
      rw [norm_eq_zero.mp h0, euclid2_ext_iff]; simp
    · have hpos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm h0)
      have hp0_le : p 0 ≤ ‖p‖ := by
        have hsq : p 0 ^ 2 ≤ ‖p‖ ^ 2 := by rw [euclid2_norm_sq]; nlinarith [sq_nonneg (p 1)]
        nlinarith [norm_nonneg p]
      have hcos_le : Real.cos α ≤ p 0 / ‖p‖ := by
        have hsq1 : (p 1 * Real.cos α) ^ 2 ≤ (p 0 * Real.sin α) ^ 2 := by
          nlinarith [mul_nonneg hp1 hcosα]
        have hsq2 : (‖p‖ * Real.cos α) ^ 2 ≤ p 0 ^ 2 := by
          calc (‖p‖ * Real.cos α) ^ 2
              = (p 0 ^ 2 + p 1 ^ 2) * Real.cos α ^ 2 := by rw [mul_pow, euclid2_norm_sq]
            _ = p 0 ^ 2 * Real.cos α ^ 2 + (p 1 * Real.cos α) ^ 2 := by ring
            _ ≤ p 0 ^ 2 * Real.cos α ^ 2 + (p 0 * Real.sin α) ^ 2 := by linarith
            _ = p 0 ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
            _ = p 0 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        have hle : ‖p‖ * Real.cos α ≤ p 0 := by nlinarith [mul_nonneg hpos.le hcosα]
        exact (le_div_iff₀ hpos).mpr (by linarith)
      refine ⟨‖p‖, ⟨hpos.le, hnorm⟩, Real.arccos (p 0 / ‖p‖), ⟨Real.arccos_nonneg _,
        (Real.arccos_le_arccos hcos_le).trans_eq (Real.arccos_cos hα0.le (by linarith))⟩, ?_⟩
      rw [euclid2_ext_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      refine ⟨by rw [Real.cos_arccos (by linarith [div_nonneg hp0 hpos.le])
        ((div_le_one hpos).mpr hp0_le), mul_div_cancel₀ _ h0], ?_⟩
      rw [Real.sin_arccos]
      have hrad : 1 - (p 0 / ‖p‖) ^ 2 = (p 1 / ‖p‖) ^ 2 := by
        have hsq := euclid2_norm_sq p; field_simp [h0]; linarith
      rw [hrad, Real.sqrt_sq (div_nonneg hp1 hpos.le), mul_div_cancel₀ _ h0]
  · rintro ⟨r, ⟨hr0, hrR⟩, θ, ⟨hθ0, hθa⟩, rfl⟩
    refine ⟨mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)), ?_, ?_⟩
    · have hsub : 0 ≤ Real.sin (α - θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθa) (by linarith)
      rw [Real.sin_sub] at hsub
      have hmul := mul_nonneg hr0 hsub
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · have hsq : ‖!₂[r * Real.cos θ, r * Real.sin θ]‖ ^ 2 = r ^ 2 := by
        rw [euclid2_norm_sq]
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      nlinarith [norm_nonneg !₂[r * Real.cos θ, r * Real.sin θ]]

private lemma convex_sectorDisk (α R : ℝ) : Convex ℝ (sectorDisk α R) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hpsec, hpnorm⟩; rcases hq with ⟨hq1, hqsec, hqnorm⟩
  refine ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (a * p 1 + b * q 1) * Real.cos α
        = a * (p 1 * Real.cos α) + b * (q 1 * Real.cos α) := by ring
      _ ≤ a * (p 0 * Real.sin α) + b * (q 0 * Real.sin α) := by gcongr
      _ = (a * p 0 + b * q 0) * Real.sin α := by ring
  · calc ‖a • p + b • q‖ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
      _ = a * ‖p‖ + b * ‖q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R + b * R := by nlinarith
      _ = R := by rw [← add_mul, hab, one_mul]

/-- Every quarter-disk is convex. -/
theorem convex_quarterDisk (R : ℝ) : Convex ℝ (quarterDisk R) := by
  rw [← sectorDisk_pi_div_two]; exact convex_sectorDisk _ _

/-- Polar-coordinate characterization of `quarterDisk R` for `0 ≤ R`. -/
theorem quarterDisk_eq_polar_image {R : ℝ} (hR : 0 ≤ R) :
    quarterDisk R = {p | ∃ r ∈ Set.Icc (0 : ℝ) R, ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      p = !₂[r * Real.cos θ, r * Real.sin θ]} := by
  rw [← sectorDisk_pi_div_two]; exact sectorDisk_eq_polar_image (by positivity) le_rfl hR

/-- Exact Lebesgue area of `quarterDisk R` for `R ≥ 0`: `π R² / 4`. -/
theorem volume_quarterDisk {R : ℝ} (hR : 0 ≤ R) :
    volume (quarterDisk R) = ENNReal.ofReal (Real.pi * R ^ 2 / 4) := by
  let sX := coordSignEquiv (-1) 1 (by norm_num) (by norm_num)
  let sY := coordSignEquiv 1 (-1) (by norm_num) (by norm_num)
  let Q₁ : Set (EuclideanSpace ℝ (Fin 2)) := quarterDisk R; let Q₂ := sX ⁻¹' Q₁
  let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1 ∧ ‖p‖ ≤ R}; let H₂ := sY ⁻¹' H₁
  have hQ₁_meas : MeasurableSet Q₁ := (isClosed_quarterDisk R).measurableSet
  have hQ₂_meas : MeasurableSet Q₂ := hQ₁_meas.preimage sX.continuous.measurable
  have hH₁_closed : IsClosed H₁ := by
    rw [show H₁ = {p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ p 1} ∩ {p | ‖p‖ ≤ R} from rfl]
    exact (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isClosed_le (continuous_norm (E := EuclideanSpace ℝ (Fin 2))) continuous_const)
  have hH₂_meas : MeasurableSet H₂ := hH₁_closed.measurableSet.preimage sY.continuous.measurable
  have hQ₂_vol : volume Q₂ = volume Q₁ :=
    sX.measurePreserving.measure_preimage hQ₁_meas.nullMeasurableSet
  have hH₂_vol : volume H₂ = volume H₁ :=
    sY.measurePreserving.measure_preimage hH₁_closed.measurableSet.nullMeasurableSet
  have hQ_union : Q₁ ∪ Q₂ = H₁ := by
    ext p; have hnorm : ‖sX p‖ = ‖p‖ := sX.norm_map p
    have hx0 : sX p 0 = -p 0 := by simp [sX, coordSignEquiv]
    have hx1 : sX p 1 = p 1 := by simp [sX, coordSignEquiv]
    simp only [Set.mem_union, Q₁, Q₂, H₁, Set.mem_preimage, mem_quarterDisk_iff, Set.mem_ofPred_eq,
      hnorm, hx0, hx1, Left.nonneg_neg_iff]
    exact ⟨by rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
      (le_total 0 (p 0)).imp (fun h0 ↦ ⟨h0, h1, h2⟩) (fun h0 ↦ ⟨h0, h1, h2⟩)⟩
  have hQ_inter : volume (Q₁ ∩ Q₂) = 0 := by
    refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_) (volume_coord_eq_zero 0)
    have hx0 : sX p 0 = -p 0 := by simp [sX, coordSignEquiv]
    rw [Set.mem_preimage, mem_quarterDisk_iff, hx0, Left.nonneg_neg_iff] at hp2
    exact le_antisymm hp2.1 hp1.1
  have hH_union : H₁ ∪ H₂ = Metric.closedBall 0 R := by
    ext p; have hnorm : ‖sY p‖ = ‖p‖ := sY.norm_map p
    have hy1 : sY p 1 = -p 1 := by simp [sY, coordSignEquiv]
    simp only [Set.mem_union, H₁, H₂, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right, hnorm, hy1, Left.nonneg_neg_iff]
    exact ⟨by rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2, fun h2 ↦
      (le_total 0 (p 1)).imp (fun h1 ↦ ⟨h1, h2⟩) (fun h1 ↦ ⟨h1, h2⟩)⟩
  have hH_inter : volume (H₁ ∩ H₂) = 0 := by
    refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_) (volume_coord_eq_zero 1)
    have hy1 : sY p 1 = -p 1 := by simp [sY, coordSignEquiv]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, hy1, Left.nonneg_neg_iff] at hp2
    exact le_antisymm hp2.1 hp1.1
  have hH₁_eq : volume H₁ = 2 * volume Q₁ := by
    have h := measure_union_add_inter Q₁ hQ₂_meas (μ := volume)
    rw [hQ_union, hQ_inter, add_zero, hQ₂_vol, ← two_mul] at h; exact h
  have hball_eq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) = 4 * volume Q₁ := by
    have h := measure_union_add_inter H₁ hH₂_meas (μ := volume)
    rw [hH_union, hH_inter, add_zero, hH₂_vol, hH₁_eq, ← two_mul, ← mul_assoc] at h
    simpa [show (2 : ENNReal) * 2 = 4 by norm_num] using h
  have hball_vol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 := by simp
    rw [InnerProductSpace.volume_closedBall_of_dim_even hdim, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (sq_nonneg R)]; simp [mul_comm]
  have hQ₁_div : volume Q₁ = ENNReal.ofReal (Real.pi * R ^ 2) / 4 :=
    (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr
      (by simpa [mul_comm] using hball_eq.symm.trans hball_vol)
  rw [show quarterDisk R = Q₁ from rfl, hQ₁_div,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]; simp

end BoundingDiskAndQuarterDisk

/-! ### Section 4: Quarter-Disk Injectivity and Star-Shaped Non-Injectivity Witness -/

section QuarterDiskAndCounterexample

/-- Circular-arc parametrization `θ ↦ (R cos θ, R sin θ)` of radius `R`. -/
noncomputable def quarterArc (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * Real.cos θ, R * Real.sin θ]

lemma quarterArc_def (R θ : ℝ) : quarterArc R θ = !₂[R * Real.cos θ, R * Real.sin θ] := rfl

@[simp, grind =]
theorem quarterArc_apply_zero (R θ : ℝ) : quarterArc R θ 0 = R * Real.cos θ := by
  simp [quarterArc_def]

@[simp, grind =]
theorem quarterArc_apply_one (R θ : ℝ) : quarterArc R θ 1 = R * Real.sin θ := by
  simp [quarterArc_def]

private lemma one_sub_le_cos_pi_div_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u ≤ Real.cos (Real.pi / 2 * u) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin := Real.mul_le_sin (show 0 ≤ Real.pi / 2 * (1 - u) by nlinarith)
    (show Real.pi / 2 * (1 - u) ≤ Real.pi / 2 by nlinarith)
  have htrig : Real.sin (Real.pi / 2 * (1 - u)) = Real.cos (Real.pi / 2 * u) := by
    rw [show Real.pi / 2 * (1 - u) = Real.pi / 2 - Real.pi / 2 * u by ring, Real.sin_pi_div_two_sub]
  have halg : 2 / Real.pi * (Real.pi / 2 * (1 - u)) = 1 - u := by field_simp [hpi.ne']
  linarith

private lemma one_sub_le_cos_mul {α u : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 1 - u ≤ Real.cos (α * u) :=
  (one_sub_le_cos_pi_div_two_mul hu0 hu1).trans (Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith))

private lemma gordonHallTriangle_sector_mem {α R : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hR : 0 ≤ R) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitRefSimplex) :
    gordonHallTriangle (quarterArc R) α 0 p ∈ sectorDisk α R := by
  refine gordonHallTriangle_mapsTo_of_convex hα0.le (convex_sectorDisk α R) ?_
    ⟨le_rfl, by simp, by simpa using hR⟩ hp
  rintro _ ⟨θ, hθ, rfl⟩
  rw [sectorDisk_eq_polar_image hα0 hα hR]; exact ⟨R, ⟨hR, le_rfl⟩, θ, hθ, rfl⟩

private lemma gordonHallTriangle_sector_x_lt {α R : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hR : 0 < R) {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitRefSimplex)
    (hq : q ∈ unitRefSimplex) (hp1 : p 0 ≠ 1) (hq1 : q 0 ≠ 1) (hu : 1 - p 0 < 1 - q 0)
    (hy : gordonHallTriangle (quarterArc R) α 0 p 1 =
      gordonHallTriangle (quarterArc R) α 0 q 1) :
    gordonHallTriangle (quarterArc R) α 0 q 0 < gordonHallTriangle (quarterArc R) α 0 p 0 := by
  rw [mem_unitRefSimplex_iff] at hp hq; set u₁ := 1 - p 0; set u₂ := 1 - q 0
  have hu₁_pos : 0 < u₁ := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hp1)).symm
  have hu₂_pos : 0 < u₂ := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hq1)).symm
  set t₁ := p 1 / u₁; set t₂ := q 1 / u₂
  have ht₁0 : 0 ≤ t₁ := div_nonneg hp.2.2.1 hu₁_pos.le
  have ht₁1 : t₁ ≤ 1 := (div_le_one hu₁_pos).mpr hp.2.2.2
  have ht₂1 : t₂ ≤ 1 := (div_le_one hu₂_pos).mpr hq.2.2.2
  rw [gordonHallTriangle_eq_chord_segment _ _ _ p hp1,
    gordonHallTriangle_eq_chord_segment _ _ _ q hq1] at hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, add_zero,
    quarterArc_apply_zero, quarterArc_apply_one, Real.cos_zero, mul_one, Real.sin_zero] at hy ⊢
  have hpi : 0 < Real.pi := Real.pi_pos; have ha_lt : α * u₁ < α * u₂ := by nlinarith
  have hs₁_pos : 0 < Real.sin (α * u₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hs_lt : Real.sin (α * u₁) < Real.sin (α * u₂) :=
    Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ha_lt
  have hc_lt : Real.cos (α * u₂) < Real.cos (α * u₁) :=
    Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ha_lt
  have hle_cos := one_sub_le_cos_mul hα0.le hα hu₂_pos.le (by linarith)
  have ht_le : t₁ ≤ t₂ := by
    have hhy : (1 - t₁) * (R * Real.sin (α * u₁)) = (1 - t₂) * (R * Real.sin (α * u₂)) := hy
    nlinarith [show (1 - t₁) * Real.sin (α * u₁) = (1 - t₂) * Real.sin (α * u₂) by nlinarith]
  have hstep1 : (1 - t₂) * Real.cos (α * u₂) + t₂ * (1 - u₂) ≤
      (1 - t₁) * Real.cos (α * u₂) + t₁ * (1 - u₂) := by nlinarith
  have hstep2 : (1 - t₁) * Real.cos (α * u₂) + t₁ * (1 - u₂) <
      (1 - t₁) * Real.cos (α * u₁) + t₁ * (1 - u₁) := by
    by_cases ht1 : t₁ = 0
    · rw [ht1]; linarith
    · nlinarith [mul_nonneg (show 0 ≤ 1 - t₁ by linarith)
        (show 0 ≤ Real.cos (α * u₁) - Real.cos (α * u₂) by linarith),
        mul_pos (lt_of_le_of_ne ht₁0 (Ne.symm ht1)) (show 0 < u₂ - u₁ by linarith)]
  have hcomb := lt_of_le_of_lt hstep1 hstep2
  change (1 - t₂) * (R * Real.cos (α * u₂)) + t₂ * (q 0 * R) <
    (1 - t₁) * (R * Real.cos (α * u₁)) + t₁ * (p 0 * R)
  rw [show q 0 = 1 - u₂ by ring, show p 0 = 1 - u₁ by ring]; nlinarith

private lemma gordonHallTriangle_sector_injOn {α R : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hR : 0 < R) : Set.InjOn (gordonHallTriangle (quarterArc R) α 0) unitRefSimplex := by
  intro p hp q hq heq
  have hp' := (mem_unitRefSimplex_iff p).mp hp; have hq' := (mem_unitRefSimplex_iff q).mp hq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcorner : ∀ a ∈ unitRefSimplex,
      gordonHallTriangle (quarterArc R) α 0 a = quarterArc R 0 → a 0 = 1 := by
    intro a ha hval; rw [mem_unitRefSimplex_iff] at ha; by_contra ha1
    have hu_pos : 0 < 1 - a 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm ha1)).symm
    have hval0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hval
    have hval1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hval
    rw [gordonHallTriangle_eq_chord_segment _ _ _ a ha1] at hval0 hval1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, add_zero,
      quarterArc_apply_zero, quarterArc_apply_one, Real.cos_zero, mul_one, Real.sin_zero]
      at hval0 hval1
    have hsin_pos : 0 < Real.sin (α * (1 - a 0)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have ht1 : 1 - a 1 / (1 - a 0) = 0 :=
      (mul_eq_zero.mp hval1).resolve_right (mul_pos hR hsin_pos).ne'
    rw [ht1, show a 1 / (1 - a 0) = 1 by linarith, zero_mul, zero_add, one_mul] at hval0
    exact ha1 (by nlinarith)
  by_cases hp1 : p 0 = 1
  · have hp_val : gordonHallTriangle (quarterArc R) α 0 p = quarterArc R 0 := by
      rw [gordonHallTriangle_apply_one _ _ _ p hp1, show p 1 = 0 by linarith, zero_smul, add_zero]
    have hq1 : q 0 = 1 := hcorner q hq (heq.symm.trans hp_val)
    exact euclid2_ext_iff.mpr ⟨by linarith, by linarith⟩
  · by_cases hq1 : q 0 = 1
    · have hq_val : gordonHallTriangle (quarterArc R) α 0 q = quarterArc R 0 := by
        rw [gordonHallTriangle_apply_one _ _ _ q hq1, show q 1 = 0 by linarith, zero_smul, add_zero]
      exact absurd (hcorner p hp (heq.trans hq_val)) hp1
    · rcases lt_trichotomy (1 - p 0) (1 - q 0) with hlt | hequ | hgt
      · exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq) (ne_of_gt
          (gordonHallTriangle_sector_x_lt hα0 hα hR hp hq hp1 hq1 hlt
            (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)))
      · have hx_eq : p 0 = q 0 := by linarith
        have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
        rw [gordonHallTriangle_eq_chord_segment _ _ _ p hp1,
          gordonHallTriangle_eq_chord_segment _ _ _ q hq1] at hy
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
          add_zero, quarterArc_apply_one, Real.sin_zero, ← hx_eq] at hy
        have hu_pos : 0 < 1 - p 0 :=
          lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hp1)).symm
        have hsin_pos : 0 < Real.sin (α * (1 - p 0)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
        have h1eq := mul_right_cancel₀ (mul_pos hR hsin_pos).ne' hy
        exact euclid2_ext_iff.mpr ⟨hx_eq, (div_left_inj₀ hu_pos.ne').mp (by linarith)⟩
      · exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq) (ne_of_lt
          (gordonHallTriangle_sector_x_lt hα0 hα hR hq hp hq1 hp1 hgt
            (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq.symm)))

private lemma sector_ivt_param {α R x y : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hR : 0 < R) (hy_pos : 0 < y) (hsec : y * Real.cos α ≤ x * Real.sin α)
    (hsq : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, 0 < u ∧ 0 < Real.sin (α * u) ∧ y ≤ R * Real.sin (α * u) ∧
      y * Real.cos (α * u) + (R * Real.sin (α * u) - y) * (1 - u) = x * Real.sin (α * u) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcosα_nonneg : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  have hyR : y ≤ R := by nlinarith only [hsq, sq_nonneg x, hy_pos.le, hR.le]
  have hy_le_sinα : y ≤ R * Real.sin α := by
    have h1 : (y * Real.cos α) ^ 2 ≤ (x * Real.sin α) ^ 2 := by
      nlinarith only [hsec, mul_nonneg hy_pos.le hcosα_nonneg]
    have h2 : y ^ 2 ≤ (R * Real.sin α) ^ 2 := by
      calc y ^ 2 = y ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (y * Real.cos α) ^ 2 + y ^ 2 * Real.sin α ^ 2 := by ring
        _ ≤ (x * Real.sin α) ^ 2 + y ^ 2 * Real.sin α ^ 2 := by linarith
        _ = (x ^ 2 + y ^ 2) * Real.sin α ^ 2 := by ring
        _ ≤ R ^ 2 * Real.sin α ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (R * Real.sin α) ^ 2 := by ring
    nlinarith only [h2, mul_nonneg hR.le hsinα_pos.le, hy_pos.le]
  let u₀ : ℝ := (1 / α) * Real.arcsin (y / R)
  have hyR_pos : 0 < y / R := div_pos hy_pos hR
  have hyR_le : y / R ≤ 1 := (div_le_one hR).mpr hyR
  have hyR_sin : y / R ≤ Real.sin α := (div_le_iff₀ hR).mpr (by linarith)
  have hasin_le : Real.arcsin (y / R) ≤ α :=
    (Real.arcsin_le_arcsin hyR_sin).trans_eq (Real.arcsin_sin (by linarith) hα)
  have hu₀_pos : 0 < u₀ := mul_pos (one_div_pos.mpr hα0) (Real.arcsin_pos.mpr hyR_pos)
  have hu₀_le : u₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hasin_le (by positivity)).trans_eq (one_div_mul_cancel hα0.ne')
  have harg₀ : α * u₀ = Real.arcsin (y / R) := by dsimp [u₀]; field_simp [hα0.ne']
  have hsin₀ : Real.sin (α * u₀) = y / R := by
    rw [harg₀]; exact Real.sin_arcsin (by linarith) hyR_le
  have hcos₀_nonneg : 0 ≤ Real.cos (α * u₀) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith only [hα0.le, hu₀_pos.le, hpi], by nlinarith only [hα0.le, hu₀_le, hα]⟩
  have hx_le_cos : x ≤ R * Real.cos (α * u₀) := by
    have htrig : (R * Real.cos (α * u₀)) ^ 2 + (R * Real.sin (α * u₀)) ^ 2 = R ^ 2 := by
      calc (R * Real.cos (α * u₀)) ^ 2 + (R * Real.sin (α * u₀)) ^ 2
          = R ^ 2 * (Real.cos (α * u₀) ^ 2 + Real.sin (α * u₀) ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsin₀, mul_div_cancel₀ y hR.ne'] at htrig
    have hsqx : x ^ 2 ≤ (R * Real.cos (α * u₀)) ^ 2 := by linarith
    nlinarith only [hsqx, mul_nonneg hR.le hcos₀_nonneg]
  let g : ℝ → ℝ := fun u ↦
    y * Real.cos (α * u) + (R * Real.sin (α * u) - y) * (1 - u) - x * Real.sin (α * u)
  have hgu₀ : 0 ≤ g u₀ := by
    dsimp [g]; rw [hsin₀, mul_div_cancel₀ y hR.ne', sub_self, zero_mul, add_zero]
    have hdiff : y * Real.cos (α * u₀) - x * (y / R) =
        (y / R) * (R * Real.cos (α * u₀) - x) := by field_simp [hR.ne']
    rw [hdiff]; exact mul_nonneg hyR_pos.le (sub_nonneg.mpr hx_le_cos)
  have hg1 : g 1 ≤ 0 := by dsimp [g]; rw [mul_one, sub_self, mul_zero, add_zero]; linarith
  obtain ⟨u, ⟨hu₀_u, hu_1⟩, hgu⟩ :=
    intermediate_value_Icc' hu₀_le (by fun_prop : ContinuousOn g (Set.Icc u₀ 1)) ⟨hg1, hgu₀⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu₀_u
  have hsin_le : Real.sin (α * u₀) ≤ Real.sin (α * u) := Real.strictMonoOn_sin.monotoneOn
    ⟨by nlinarith only [hα0.le, hu₀_pos.le, hpi], by nlinarith only [hα0.le, hu₀_le, hα]⟩
    ⟨by nlinarith only [hα0.le, hu_pos.le, hpi], by nlinarith only [hα0.le, hu_1, hα]⟩
    (mul_le_mul_of_nonneg_left hu₀_u hα0.le)
  have hsin_pos : 0 < Real.sin (α * u) := by
    rw [hsin₀] at hsin_le; exact lt_of_lt_of_le hyR_pos hsin_le
  have hy_le_Rsin : y ≤ R * Real.sin (α * u) := by
    calc y = R * (y / R) := (mul_div_cancel₀ y hR.ne').symm
      _ = R * Real.sin (α * u₀) := by rw [hsin₀]
      _ ≤ R * Real.sin (α * u) := mul_le_mul_of_nonneg_left hsin_le hR.le
  refine ⟨u, ⟨hu_pos.le, hu_1⟩, hu_pos, hsin_pos, hy_le_Rsin, ?_⟩
  dsimp [g] at hgu; linarith

private lemma gordonHallTriangle_sector_surjOn {α R : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hR : 0 < R) :
    Set.SurjOn (gordonHallTriangle (quarterArc R) α 0) unitRefSimplex (sectorDisk α R) := by
  intro q ⟨hy0, hsec, hnorm⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosα_nonneg : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hx0 : 0 ≤ q 0 := by nlinarith only [hsec, mul_nonneg hy0 hcosα_nonneg, hsinα_pos]
  set x := q 0; set y := q 1
  have hsq : x ^ 2 + y ^ 2 ≤ R ^ 2 := by
    rw [← euclid2_norm_sq q]; exact pow_le_pow_left₀ (norm_nonneg q) hnorm 2
  by_cases hy : y = 0
  · have hxR : x ≤ R := by nlinarith only [hsq, sq_nonneg y, hx0, hR.le]
    refine ⟨!₂[x / R, 1 - x / R], ?_, ?_⟩
    · rw [mem_unitRefSimplex_iff]
      exact ⟨div_nonneg hx0 hR.le, (div_le_one hR).mpr hxR,
        sub_nonneg.mpr ((div_le_one hR).mpr hxR), le_rfl⟩
    · rw [gordonHallTriangle_hypotenuse_edge, euclid2_ext_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero, quarterArc_apply_zero, quarterArc_apply_one, Real.cos_zero, mul_one,
        Real.sin_zero]
      exact ⟨div_mul_cancel₀ x hR.ne', hy.symm⟩
  · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    obtain ⟨u, ⟨_, hu1⟩, hu_pos, hsin_pos, hy_le_Rsin, hgu⟩ :=
      sector_ivt_param hα0 hα hR hy_pos hsec hsq
    have hRsin_pos : 0 < R * Real.sin (α * u) := mul_pos hR hsin_pos
    let t : ℝ := 1 - y / (R * Real.sin (α * u))
    have ht0 : 0 ≤ t := sub_nonneg.mpr ((div_le_one hRsin_pos).mpr hy_le_Rsin)
    have ht1 : t ≤ 1 := sub_le_self 1 (div_nonneg hy_pos.le hRsin_pos.le)
    refine ⟨!₂[1 - u, t * u], ?_, ?_⟩
    · rw [mem_unitRefSimplex_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨sub_nonneg.mpr hu1, by linarith, mul_nonneg ht0 hu_pos.le,
        by nlinarith only [ht1, hu_pos.le]⟩
    · have hp1 : (!₂[1 - u, t * u] : EuclideanSpace ℝ (Fin 2)) 0 ≠ 1 := by
        simp only [Matrix.cons_val_zero, ne_eq, sub_eq_self]; exact hu_pos.ne'
      rw [gordonHallTriangle_eq_chord_segment _ _ _ _ hp1, euclid2_ext_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero, quarterArc_apply_zero, quarterArc_apply_one, Real.cos_zero, mul_one,
        Real.sin_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1u : 1 - (1 - u) = u := by ring
      have htu : t * u / u = t := mul_div_cancel_right₀ t hu_pos.ne'
      have h1t : 1 - t = y / (R * Real.sin (α * u)) := by dsimp [t]; ring
      rw [h1u, htu, h1t]
      refine ⟨?_, div_mul_cancel₀ y hRsin_pos.ne'⟩
      set s := Real.sin (α * u); set c := Real.cos (α * u); have hs : s ≠ 0 := hsin_pos.ne'
      have hcalc : (y / (R * s)) * (R * c) + (1 - y / (R * s)) * ((1 - u) * R) =
          (y * c + (R * s - y) * (1 - u)) / s := by field_simp [hR.ne', hs]
      rw [hcalc, hgu, mul_div_cancel_right₀ x hs]

private lemma gordonHallTriangle_sector_bijOn {α R : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hR : 0 < R) :
    Set.BijOn (gordonHallTriangle (quarterArc R) α 0) unitRefSimplex (sectorDisk α R) :=
  ⟨fun _ hp ↦ gordonHallTriangle_sector_mem hα0 hα hR.le hp,
    gordonHallTriangle_sector_injOn hα0 hα hR,
    gordonHallTriangle_sector_surjOn hα0 hα hR⟩

/-- The Gordon–Hall map for `quarterArc R` maps `unitRefSimplex` into `quarterDisk R`. -/
theorem gordonHallTriangle_quarterDisk_mem {R : ℝ} (hR : 0 ≤ R)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitRefSimplex) :
    gordonHallTriangle (quarterArc R) (Real.pi / 2) 0 p ∈ quarterDisk R := by
  rw [← sectorDisk_pi_div_two]
  exact gordonHallTriangle_sector_mem (by positivity) le_rfl hR hp

/-- The Gordon–Hall blending map for `quarterArc R` (`R > 0`) is injective on `unitRefSimplex`. -/
theorem gordonHallTriangle_quarterDisk_injOn {R : ℝ} (hR : 0 < R) :
    Set.InjOn (gordonHallTriangle (quarterArc R) (Real.pi / 2) 0) unitRefSimplex :=
  gordonHallTriangle_sector_injOn (by positivity) le_rfl hR

/-- The Gordon–Hall blending map for `quarterArc R` (`R > 0`) is surjective onto
`quarterDisk R`. -/
theorem gordonHallTriangle_quarterDisk_surjOn {R : ℝ} (hR : 0 < R) :
    Set.SurjOn (gordonHallTriangle (quarterArc R) (Real.pi / 2) 0) unitRefSimplex
      (quarterDisk R) := by
  rw [← sectorDisk_pi_div_two]
  exact gordonHallTriangle_sector_surjOn (by positivity) le_rfl hR

/-- The Gordon–Hall blending map for `quarterArc R` (`R > 0`) is a bijection from
`unitRefSimplex` onto `quarterDisk R`. -/
theorem gordonHallTriangle_quarterDisk_bijOn {R : ℝ} (hR : 0 < R) :
    Set.BijOn (gordonHallTriangle (quarterArc R) (Real.pi / 2) 0) unitRefSimplex
      (quarterDisk R) :=
  ⟨fun _ hp ↦ gordonHallTriangle_quarterDisk_mem hR.le hp,
    gordonHallTriangle_quarterDisk_injOn hR,
    gordonHallTriangle_quarterDisk_surjOn hR⟩

/-- Piecewise-linear curve on `[0, 1]` from `(1, 0)` through `(1/8, 1/8)` and `(1/2, 1)` to
`(0, 1)`: strictly star-shaped from `0`, yet its Gordon–Hall blending map is non-injective. -/
noncomputable def nonConvexStarCurve (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if u ≤ 1 / 2 then (1 - 2 * u) • !₂[(1 : ℝ), 0] + (2 * u) • !₂[(1 : ℝ) / 8, 1 / 8]
  else if u ≤ 3 / 4 then (3 - 4 * u) • !₂[(1 : ℝ) / 8, 1 / 8] + (4 * u - 2) • !₂[(1 : ℝ) / 2, 1]
  else (4 - 4 * u) • !₂[(1 : ℝ) / 2, 1] + (4 * u - 3) • !₂[(0 : ℝ), 1]

lemma nonConvexStarCurve_def (u : ℝ) :
    nonConvexStarCurve u =
      if u ≤ 1 / 2 then (1 - 2 * u) • !₂[(1 : ℝ), 0] + (2 * u) • !₂[(1 : ℝ) / 8, 1 / 8]
      else if u ≤ 3 / 4 then
        (3 - 4 * u) • !₂[(1 : ℝ) / 8, 1 / 8] + (4 * u - 2) • !₂[(1 : ℝ) / 2, 1]
      else (4 - 4 * u) • !₂[(1 : ℝ) / 2, 1] + (4 * u - 3) • !₂[(0 : ℝ), 1] := rfl

@[simp, grind =]
theorem nonConvexStarCurve_zero : nonConvexStarCurve 0 = !₂[(1 : ℝ), 0] := by
  rw [nonConvexStarCurve_def, ite_eq_left (by norm_num)]; ext i; fin_cases i <;> norm_num

@[simp, grind =]
theorem nonConvexStarCurve_half : nonConvexStarCurve 2⁻¹ = !₂[(1 : ℝ) / 8, 1 / 8] := by
  rw [nonConvexStarCurve_def, ite_eq_left (by norm_num)]; ext i; fin_cases i <;> norm_num

@[simp, grind =]
theorem nonConvexStarCurve_three_quarters : nonConvexStarCurve (3 / 4) = !₂[(1 : ℝ) / 2, 1] := by
  rw [nonConvexStarCurve_def, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
  ext i; fin_cases i <;> norm_num

@[simp, grind =]
theorem nonConvexStarCurve_one : nonConvexStarCurve 1 = !₂[(0 : ℝ), 1] := by
  rw [nonConvexStarCurve_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  ext i; fin_cases i <;> norm_num

/-- `nonConvexStarCurve` is continuous on `ℝ`. -/
theorem continuous_nonConvexStarCurve : Continuous nonConvexStarCurve := by
  have h1 : Continuous (fun u : ℝ ↦
      (1 - 2 * u) • !₂[(1 : ℝ), 0] + (2 * u) • !₂[(1 : ℝ) / 8, 1 / 8]) := by fun_prop
  have h2 : Continuous (fun u : ℝ ↦
      (3 - 4 * u) • !₂[(1 : ℝ) / 8, 1 / 8] + (4 * u - 2) • !₂[(1 : ℝ) / 2, 1]) := by fun_prop
  have h3 : Continuous (fun u : ℝ ↦
      (4 - 4 * u) • !₂[(1 : ℝ) / 2, 1] + (4 * u - 3) • !₂[(0 : ℝ), 1]) := by fun_prop
  have h23 : Continuous (fun u : ℝ ↦
      if u ≤ 3 / 4 then (3 - 4 * u) • !₂[(1 : ℝ) / 8, 1 / 8] + (4 * u - 2) • !₂[(1 : ℝ) / 2, 1]
      else (4 - 4 * u) • !₂[(1 : ℝ) / 2, 1] + (4 * u - 3) • !₂[(0 : ℝ), 1]) :=
    Continuous.if_le h2 h3 continuous_id continuous_const fun u hu ↦ by
      rw [hu]; ext i; fin_cases i <;> norm_num
  refine Continuous.if_le h1 h23 continuous_id continuous_const fun u hu ↦ ?_
  rw [hu, ite_eq_left (by norm_num)]; ext i; fin_cases i <;> norm_num

private lemma nonConvexStarCurve_cross_pos {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : u₂ ≤ 1)
    (hlt : u₁ < u₂) : 0 < nonConvexStarCurve u₁ 0 * nonConvexStarCurve u₂ 1 -
      nonConvexStarCurve u₁ 1 * nonConvexStarCurve u₂ 0 := by
  simp only [nonConvexStarCurve_def]; split_ifs <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> nlinarith

/-- Strict star-shapedness from `0`: every ray through `0` meets `nonConvexStarCurve '' [0, 1]`
in at most one parameter value. -/
theorem nonConvexStarCurve_starShaped {u₁ u₂ c : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1)
    (hray : nonConvexStarCurve u₂ = c • nonConvexStarCurve u₁) : u₁ = u₂ := by
  have hcross : nonConvexStarCurve u₁ 0 * nonConvexStarCurve u₂ 1 -
      nonConvexStarCurve u₁ 1 * nonConvexStarCurve u₂ 0 = 0 := by
    rw [hray]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
  · exact absurd hcross (ne_of_gt (nonConvexStarCurve_cross_pos hu₁.1 hu₂.2 hlt))
  · exact heq
  · linarith [nonConvexStarCurve_cross_pos hu₂.1 hu₁.2 hgt]

/-- Negative witness: `gordonHallTriangle nonConvexStarCurve 1 0` fails injectivity on
`unitRefSimplex`, colliding at `(1/2, 5/26)` and `(1/4, 9/13)`. -/
theorem not_injOn_gordonHallTriangle_nonConvexStarCurve :
    ¬ Set.InjOn (gordonHallTriangle nonConvexStarCurve 1 0) unitRefSimplex := by
  intro hinj
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ) / 2, 5 / 26]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ) / 4, 9 / 13]
  have hp : p ∈ unitRefSimplex := by simp [p, mem_unitRefSimplex_iff]; norm_num
  have hq : q ∈ unitRefSimplex := by simp [q, mem_unitRefSimplex_iff]; norm_num
  have heq : gordonHallTriangle nonConvexStarCurve 1 0 p =
      gordonHallTriangle nonConvexStarCurve 1 0 q := by
    rw [gordonHallTriangle_eq_chord_segment _ _ _ p (by simp [p]),
      gordonHallTriangle_eq_chord_segment _ _ _ q (by simp [q]),
      show (1 : ℝ) * (1 - p 0) = 2⁻¹ by simp [p]; norm_num,
      show (1 : ℝ) * (1 - q 0) = 3 / 4 by simp [q]; norm_num,
      nonConvexStarCurve_half, nonConvexStarCurve_three_quarters, nonConvexStarCurve_zero,
      euclid2_ext_iff]
    simp only [p, q, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hinj hp hq heq)
  simp only [p, q, Matrix.cons_val_zero] at h0; norm_num at h0

/-- The curved star-shaped triangle `{t • nonConvexStarCurve u | t, u ∈ [0, 1]}` formed by all
radial segments from the opposite vertex `0` to `nonConvexStarCurve '' [0, 1]`. -/
def nonConvexStarTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1, p = t • nonConvexStarCurve u}

lemma nonConvexStarTriangle_def : nonConvexStarTriangle = {p : EuclideanSpace ℝ (Fin 2) |
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1, p = t • nonConvexStarCurve u} := rfl

@[simp, grind =]
theorem mem_nonConvexStarTriangle_iff (p : EuclideanSpace ℝ (Fin 2)) : p ∈ nonConvexStarTriangle ↔
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1, p = t • nonConvexStarCurve u := Iff.rfl

/-- `nonConvexStarTriangle` is star-shaped from the opposite vertex `0`. -/
theorem starConvex_nonConvexStarTriangle : StarConvex ℝ 0 nonConvexStarTriangle := by
  rintro _ ⟨t, ⟨ht0, ht1⟩, u, hu, rfl⟩ a b ha hb hab
  refine ⟨b * t, ⟨mul_nonneg hb ht0, by nlinarith⟩, u, hu, ?_⟩
  rw [smul_zero, zero_add, smul_smul]

/-- The curved boundary `nonConvexStarCurve '' [0, 1]` is contained in `nonConvexStarTriangle`. -/
theorem nonConvexStarCurve_subset_nonConvexStarTriangle :
    nonConvexStarCurve '' Set.Icc 0 1 ⊆ nonConvexStarTriangle := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨1, ⟨by norm_num, le_rfl⟩, u, hu, (one_smul _ _).symm⟩

/-- Negative containment witness: even though `nonConvexStarTriangle` is star-shaped from `0`,
`gordonHallTriangle nonConvexStarCurve 1 0` maps `(1/4, 1/2) ∈ unitRefSimplex` to `(1/3, 1/3)`,
which lies outside `nonConvexStarTriangle`. -/
theorem not_mapsTo_gordonHallTriangle_nonConvexStarCurve :
    ¬ Set.MapsTo (gordonHallTriangle nonConvexStarCurve 1 0) unitRefSimplex
      nonConvexStarTriangle := by
  intro hmaps
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ) / 4, 1 / 2]
  have hp : p ∈ unitRefSimplex := by simp [p, mem_unitRefSimplex_iff]; norm_num
  have himg : gordonHallTriangle nonConvexStarCurve 1 0 p = !₂[(1 : ℝ) / 3, 1 / 3] := by
    rw [gordonHallTriangle_eq_chord_segment _ _ _ p (by simp [p]),
      show (1 : ℝ) * (1 - p 0) = 3 / 4 by simp [p]; norm_num,
      nonConvexStarCurve_three_quarters, nonConvexStarCurve_zero, euclid2_ext_iff]
    simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hmem := hmaps hp; rw [himg, mem_nonConvexStarTriangle_iff] at hmem
  rcases hmem with ⟨t, ⟨ht0, ht1⟩, u, hu, hpt⟩
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpt; simp [h0] at hc
  have hray : nonConvexStarCurve u = (8 / (3 * t)) • nonConvexStarCurve 2⁻¹ := by
    rw [nonConvexStarCurve_half]
    have hsm : !₂[(1 : ℝ) / 3, 1 / 3] = (8 / 3 : ℝ) • !₂[(1 : ℝ) / 8, 1 / 8] := by
      rw [euclid2_ext_iff]; norm_num
    have hinv := congrArg (t⁻¹ • ·) (hpt.symm.trans hsm)
    simp only [smul_smul, inv_mul_cancel₀ ht_ne, one_smul] at hinv
    rw [hinv]; congr 1; field_simp [ht_ne]
  have hu_eq := nonConvexStarCurve_starShaped ⟨by norm_num, by norm_num⟩ hu hray
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpt
  rw [← hu_eq, nonConvexStarCurve_half] at hc
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hc; linarith

end QuarterDiskAndCounterexample

/-! ### Section 5: Section 5.1 Curved Circular Sector -/

section CurvedSectorV4

/-- The curved circular sector from Section 5.1:
`{(r cos θ - 1, r sin θ) | 0 ≤ r ≤ 2, 0 ≤ θ ≤ π / 3}`. -/
noncomputable def curvedSectorV4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r ∈ Set.Icc (0 : ℝ) 2, ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3),
    p = !₂[r * Real.cos θ - 1, r * Real.sin θ]}

lemma curvedSectorV4_def : curvedSectorV4 = {p : EuclideanSpace ℝ (Fin 2) |
    ∃ r ∈ Set.Icc (0 : ℝ) 2, ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3),
      p = !₂[r * Real.cos θ - 1, r * Real.sin θ]} := rfl

@[simp, grind =]
theorem mem_curvedSectorV4_iff (p : EuclideanSpace ℝ (Fin 2)) : p ∈ curvedSectorV4 ↔
    ∃ r ∈ Set.Icc (0 : ℝ) 2, ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3),
      p = !₂[r * Real.cos θ - 1, r * Real.sin θ] := Iff.rfl

/-- Circular-arc parametrization `θ ↦ (2 cos θ - 1, 2 sin θ)` of the outer curved boundary of
`curvedSectorV4`. -/
noncomputable def curvedSectorV4Arc (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.cos θ - 1, 2 * Real.sin θ]

lemma curvedSectorV4Arc_def (θ : ℝ) :
    curvedSectorV4Arc θ = !₂[2 * Real.cos θ - 1, 2 * Real.sin θ] := rfl

@[simp, grind =]
theorem curvedSectorV4Arc_apply_zero (θ : ℝ) :
    curvedSectorV4Arc θ 0 = 2 * Real.cos θ - 1 := by simp [curvedSectorV4Arc_def]

@[simp, grind =]
theorem curvedSectorV4Arc_apply_one (θ : ℝ) :
    curvedSectorV4Arc θ 1 = 2 * Real.sin θ := by simp [curvedSectorV4Arc_def]

private lemma curvedSectorV4_eq_translate_sector :
    curvedSectorV4 = (fun w : EuclideanSpace ℝ (Fin 2) ↦ w + !₂[(-1 : ℝ), 0]) ''
      sectorDisk (Real.pi / 3) 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [sectorDisk_eq_polar_image (by positivity) (by linarith) (by norm_num)]
  ext p; constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    refine ⟨!₂[r * Real.cos θ, r * Real.sin θ], ⟨r, hr, θ, hθ, rfl⟩, ?_⟩
    rw [euclid2_ext_iff]; simp; ring
  · rintro ⟨w, ⟨r, hr, θ, hθ, rfl⟩, rfl⟩
    refine ⟨r, hr, θ, hθ, ?_⟩; rw [euclid2_ext_iff]; simp; ring

/-- Half-space and closed-disk intersection characterization of `curvedSectorV4`. -/
theorem curvedSectorV4_eq_halfspace_inter :
    curvedSectorV4 = {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * (p 0 + 1) ∧ ‖p - !₂[(-1 : ℝ), 0]‖ ≤ 2} := by
  rw [curvedSectorV4_eq_translate_sector]; ext p; constructor
  · rintro ⟨w, ⟨hw1, hwsec, hwnorm⟩, rfl⟩
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at hwsec
    refine ⟨by simpa, by simp; linarith, by simpa using hwnorm⟩
  · rintro ⟨hp1, hpsec, hpnorm⟩
    refine ⟨p - !₂[(-1 : ℝ), 0], ⟨by simpa using hp1, ?_, hpnorm⟩, sub_add_cancel p _⟩
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_neg_eq_add, sub_zero]
    linarith

/-- `curvedSectorV4` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_curvedSectorV4 : IsClosed curvedSectorV4 := by
  rw [curvedSectorV4_eq_halfspace_inter]
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  rw [show {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * (p 0 + 1) ∧
      ‖p - !₂[(-1 : ℝ), 0]‖ ≤ 2} = ({p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ p 1} ∩
      {p | p 1 ≤ Real.sqrt 3 * (p 0 + 1)}) ∩ {p | ‖p - !₂[(-1 : ℝ), 0]‖ ≤ 2} by
    ext p; simp [and_assoc]]
  exact ((isClosed_le continuous_const hc1).inter
    (isClosed_le hc1 (continuous_const.mul (hc0.add continuous_const)))).inter
    (isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const)

/-- `curvedSectorV4` is convex. -/
theorem convex_curvedSectorV4 : Convex ℝ curvedSectorV4 := by
  rw [curvedSectorV4_eq_halfspace_inter]
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hpsec, hpnorm⟩; rcases hq with ⟨hq1, hqsec, hqnorm⟩
  refine ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * p 1 + b * q 1
        ≤ a * (Real.sqrt 3 * (p 0 + 1)) + b * (Real.sqrt 3 * (q 0 + 1)) := by gcongr
      _ = Real.sqrt 3 * (a * p 0 + b * q 0 + (a + b)) := by ring
      _ = Real.sqrt 3 * (a * p 0 + b * q 0 + 1) := by rw [hab]
  · have hsub : a • p + b • q - !₂[(-1 : ℝ), 0] =
        a • (p - !₂[(-1 : ℝ), 0]) + b • (q - !₂[(-1 : ℝ), 0]) := by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * p i + b * q i - !₂[(-1 : ℝ), 0] i
          = a * p i + b * q i - (a + b) * !₂[(-1 : ℝ), 0] i := by rw [hab, one_mul]
        _ = a * (p i - !₂[(-1 : ℝ), 0] i) + b * (q i - !₂[(-1 : ℝ), 0] i) := by ring
    rw [hsub]
    calc ‖a • (p - !₂[(-1 : ℝ), 0]) + b • (q - !₂[(-1 : ℝ), 0])‖
        ≤ ‖a • (p - !₂[(-1 : ℝ), 0])‖ + ‖b • (q - !₂[(-1 : ℝ), 0])‖ := norm_add_le _ _
      _ = a * ‖p - !₂[(-1 : ℝ), 0]‖ + b * ‖q - !₂[(-1 : ℝ), 0]‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 2 + b * 2 := by nlinarith
      _ = 2 := by rw [← add_mul, hab, one_mul]

private lemma gordonHallTriangle_add_const (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (O v p : EuclideanSpace ℝ (Fin 2)) :
    gordonHallTriangle (fun θ ↦ γ θ + v) L (O + v) p = gordonHallTriangle γ L O p + v := by
  by_cases hp : p 0 = 1
  · simp [gordonHallTriangle_apply_one _ _ _ p hp]; abel
  · simp only [gordonHallTriangle_eq_convex_decomp _ _ _ p hp]; abel_nf

/-- The Gordon–Hall blending map for `curvedSectorV4Arc` is a bijection from `unitRefSimplex`
onto `curvedSectorV4`. -/
theorem gordonHallTriangle_curvedSectorV4_bijOn :
    Set.BijOn (gordonHallTriangle curvedSectorV4Arc (Real.pi / 3) !₂[(-1 : ℝ), 0])
      unitRefSimplex curvedSectorV4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbij := gordonHallTriangle_sector_bijOn (by positivity : 0 < Real.pi / 3) (by linarith)
    (by norm_num : (0 : ℝ) < 2)
  let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ w + !₂[(-1 : ℝ), 0]
  have hmap : gordonHallTriangle curvedSectorV4Arc (Real.pi / 3) !₂[(-1 : ℝ), 0] =
      τ ∘ gordonHallTriangle (quarterArc 2) (Real.pi / 3) 0 := by
    ext p i
    have harc : curvedSectorV4Arc = fun θ ↦ quarterArc 2 θ + !₂[(-1 : ℝ), 0] := by
      ext θ j; fin_cases j <;> simp [sub_eq_add_neg]
    simpa [τ, harc] using
      congrArg (· i) (gordonHallTriangle_add_const (quarterArc 2) (Real.pi / 3) 0 !₂[(-1 : ℝ), 0] p)
  rw [hmap, curvedSectorV4_eq_translate_sector]
  refine ⟨fun p hp ↦ ⟨_, hbij.mapsTo hp, rfl⟩, fun p hp q hq heq ↦
    hbij.injOn hp hq (add_right_cancel heq), ?_⟩
  rintro _ ⟨w, hw, rfl⟩; obtain ⟨p, hp, rfl⟩ := hbij.surjOn hw; exact ⟨p, hp, rfl⟩

end CurvedSectorV4

end Papers.arxiv_2208_10443

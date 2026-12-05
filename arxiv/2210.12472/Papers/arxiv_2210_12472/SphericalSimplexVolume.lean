module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Optimal Antipodal
   Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering", arXiv:2210.12472,
   https://arxiv.org/abs/2210.12472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12472.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Simplex Volume, Regularity, Monotonicity, and Maximizer Existence

Volume and regularity machinery for radial projections of $(d-1)$-simplices inscribed in a
hyperplane slice $H \cap S^{d-1}$ of the unit sphere, used in the proof of Lemma `\ref{p}` and
Theorem `\ref{covering}` in Sergiy Borodachov's paper
*Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
(`arXiv:2210.12472v1`).

## Main declarations

* `Papers.«arxiv-2210.12472».sliceHyperplane`, `coordHyperplane`: hyperplane slices orthogonal
  to a unit vector.
* `Papers.«arxiv-2210.12472».isCompact_radialProjImage`, `isCompact_coneBall`, `convex_coneBall`:
  compactness and convexity of spherical radial projections and truncated cones.
* `Papers.«arxiv-2210.12472».toSphere_radialProjImage_eq_mul_volume_coneBall`,
  `euclideanHausdorffMeasure_radialProjImage_eq_toSphere`, `volume_coneBall_pos_of_simplex`:
  cone-volume identity $\mathrm{Vol}_{d-1}(r(K)) = d\,\mathrm{Vol}_d(\Omega(K))$ and positivity.
* `Papers.«arxiv-2210.12472».toSphere_radialProjImage_linearIsometryEquiv`,
  `volume_coneBall_linearIsometryEquiv`, `exists_linearIsometryEquiv_map_unit`:
  orthogonal invariance and transitivity on $S^{d-1}$.
* `Papers.«arxiv-2210.12472».exists_isRegularSimplex_inscribed`,
  `toSphere_radialProjImage_eq_of_isRegularSimplex`: existence of inscribed regular
  $(d-1)$-simplices and uniqueness of their projected spherical volume.
* `Papers.«arxiv-2210.12472».toSphere_radialProjImage_strictAnti_height`: strict decrease of
  the projected spherical volume of inscribed regular simplices with hyperplane height.
* `Papers.«arxiv-2210.12472».continuousOn_volume_coneBall_convexHull`,
  `exists_maximizer_inscribed_simplex`: continuity of cone volume on vertex tuples and
  existence of a volume-maximizing inscribed $(d-1)$-simplex.
* `Papers.«arxiv-2210.12472».isRegularSimplex_of_dim_two`,
  `toSphere_radialProjImage_eq_of_dim_two`: base case $d = 2$ of Lemma `\ref{p}`.

## Source correspondence

* Section 4 & Appendix (`main.tex:215, 276-277, 363-364, 381`): cone-volume formula, height
  monotonicity, existence of a maximizing inscribed simplex, regularity uniqueness, and $d = 2$
  base case.
-/

public section

namespace Papers.arxiv_2210_12472

open scoped InnerProductSpace MeasureTheory Pointwise
open Metric Set Filter Topology MeasureTheory

section HyperplaneAndCone

/-- The affine hyperplane $\{x \in \mathbb{R}^d : \langle z, x \rangle = a\}$. -/
def sliceHyperplane {d : ℕ} (z : UnitSphere d) (a : ℝ) : Set (Euc d) :=
  {x : Euc d | ⟪(z : Euc d), x⟫_ℝ = a}

/-- Unfolding equality for `sliceHyperplane`. -/
theorem sliceHyperplane_def {d : ℕ} (z : UnitSphere d) (a : ℝ) :
    sliceHyperplane z a = {x : Euc d | ⟪(z : Euc d), x⟫_ℝ = a} := by
  rfl

/-- Characterization of membership in `sliceHyperplane`. -/
@[simp, grind =]
theorem mem_sliceHyperplane_iff {d : ℕ} {z : UnitSphere d} {a : ℝ} {x : Euc d} :
    x ∈ sliceHyperplane z a ↔ ⟪(z : Euc d), x⟫_ℝ = a := by
  rfl

/-- The coordinate hyperplane $\{x \in \mathbb{R}^d : x_d = a\}$ (`main.tex:215`). -/
noncomputable def coordHyperplane {d : ℕ} (hd : 1 ≤ d) (a : ℝ) : Set (Euc d) :=
  sliceHyperplane ⟨EuclideanSpace.single ⟨d - 1, by omega⟩ 1, by simp⟩ a

/-- Unfolding equality for `coordHyperplane`. -/
theorem coordHyperplane_def {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    coordHyperplane hd a =
      sliceHyperplane ⟨EuclideanSpace.single ⟨d - 1, by omega⟩ 1, by simp⟩ a := by
  rfl

/-- Characterization of membership in `coordHyperplane`. -/
@[simp]
theorem mem_coordHyperplane_iff {d : ℕ} (hd : 1 ≤ d) {a : ℝ} {x : Euc d} :
    x ∈ coordHyperplane hd a ↔ x ⟨d - 1, by omega⟩ = a := by
  simp [coordHyperplane_def, EuclideanSpace.inner_single_left]

private theorem norm_unitSphere {d : ℕ} (z : UnitSphere d) : ‖(z : Euc d)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

private theorem nontrivial_euc {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Euc d) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun u : Euc d ↦ u ⟨0, hd⟩) h
  simp at h0

private theorem coe_image_radialProjImage_of_notMem {d : ℕ} {K : Set (Euc d)}
    (h0 : (0 : Euc d) ∉ K) :
    (Subtype.val : UnitSphere d → Euc d) '' radialProjImage K = radialProj '' K := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases mem_radialProjImage_iff.mp hu with ⟨x, hx, _, hux⟩
    exact ⟨x, hx, hux⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    refine ⟨⟨radialProj x, mem_sphere_zero_iff_norm.mpr (norm_radialProj_of_ne_zero hx0)⟩,
      mem_radialProjImage_iff.mpr ⟨x, hx, hx0, rfl⟩, rfl⟩

/-- The radial projection image of a compact set avoiding the origin is compact. -/
theorem isCompact_radialProjImage {d : ℕ} {K : Set (Euc d)}
    (hK : IsCompact K) (h0 : (0 : Euc d) ∉ K) : IsCompact (radialProjImage K) := by
  rw [Subtype.isCompact_iff, coe_image_radialProjImage_of_notMem h0]
  have hcont : ContinuousOn radialProj K := by
    rw [show radialProj = fun x : Euc d ↦ ‖x‖⁻¹ • x from funext radialProj_def]
    exact (continuous_norm.continuousOn.inv₀ fun x hx ↦
      norm_ne_zero_iff.mpr fun hx0 ↦ h0 (hx0 ▸ hx)).smul continuousOn_id
  exact hK.image_of_continuousOn hcont

/-- The radial projection image of a compact set avoiding the origin is measurable. -/
theorem measurableSet_radialProjImage {d : ℕ} {K : Set (Euc d)}
    (hK : IsCompact K) (h0 : (0 : Euc d) ∉ K) : MeasurableSet (radialProjImage K) :=
  (isCompact_radialProjImage hK h0).isClosed.measurableSet

/-- The truncated cone $\Omega(K)$ over a compact set avoiding the origin is compact. -/
theorem isCompact_coneBall {d : ℕ} {K : Set (Euc d)}
    (hK : IsCompact K) (h0 : (0 : Euc d) ∉ K) : IsCompact (coneBall K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [show coneBall (∅ : Set (Euc d)) = ∅ by ext x; simp [mem_coneBall_iff, mem_coneHull_iff]]
    exact isCompact_empty
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
    have hm_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h ↦ h0 (h ▸ hy₀)
    have hEq : coneBall K =
        ((fun p : ℝ × Euc d ↦ p.1 • p.2) '' (Set.Icc 0 (‖y₀‖⁻¹) ×ˢ K)) ∩
          Metric.closedBall 0 1 := by
      ext x
      simp only [mem_coneBall_iff, mem_coneHull_iff, mem_inter_iff, mem_image, mem_prod,
        mem_Icc, mem_closedBall, dist_zero_right, Prod.exists]
      refine ⟨fun ⟨⟨t, y, ht, hy, hx⟩, hnorm⟩ ↦ ⟨⟨t, y, ⟨⟨ht, ?_⟩, hy⟩, hx.symm⟩, hnorm⟩,
        fun ⟨⟨t, y, ⟨⟨ht, _⟩, hy⟩, hx⟩, hnorm⟩ ↦ ⟨⟨t, y, ht, hy, hx.symm⟩, hnorm⟩⟩
      rw [inv_eq_one_div, le_div_iff₀ hm_pos]
      calc
        t * ‖y₀‖ ≤ t * ‖y‖ := mul_le_mul_of_nonneg_left (hmin hy) ht
        _ = ‖t • y‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
        _ ≤ 1 := hx ▸ hnorm
    rw [hEq]
    exact ((isCompact_Icc.prod hK).image continuous_smul).inter_right isClosed_closedBall

/-- The truncated cone $\Omega(K)$ over a compact set avoiding the origin is measurable. -/
theorem measurableSet_coneBall {d : ℕ} {K : Set (Euc d)}
    (hK : IsCompact K) (h0 : (0 : Euc d) ∉ K) : MeasurableSet (coneBall K) :=
  (isCompact_coneBall hK h0).isClosed.measurableSet

/-- The truncated cone $\Omega(K)$ over a compact set avoiding the origin has finite volume. -/
theorem volume_coneBall_ne_top {d : ℕ} {K : Set (Euc d)}
    (hK : IsCompact K) (h0 : (0 : Euc d) ∉ K) : volume (coneBall K) ≠ ⊤ :=
  (isCompact_coneBall hK h0).measure_lt_top.ne

/-- The truncated cone $\Omega(K)$ of a convex set is convex. -/
theorem convex_coneBall {d : ℕ} {K : Set (Euc d)} (hK : Convex ℝ K) : Convex ℝ (coneBall K) := by
  rw [coneBall_def]
  refine Convex.inter (fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_) (convex_closedBall (0 : Euc d) 1)
  rcases mem_coneHull_iff.mp hx₁ with ⟨t₁, y₁, ht₁, hy₁, rfl⟩
  rcases mem_coneHull_iff.mp hx₂ with ⟨t₂, y₂, ht₂, hy₂, rfl⟩
  rw [mem_coneHull_iff]
  set s : ℝ := a * t₁ + b * t₂
  have hs0 : 0 ≤ s := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
  rcases hs0.eq_or_lt with hs_eq | hs_pos
  · have h1 : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    have h2 : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    exact ⟨0, y₁, le_rfl, hy₁, by simp [smul_smul, h1, h2]⟩
  · refine ⟨s, (a * t₁ / s) • y₁ + (b * t₂ / s) • y₂, hs0,
      hK hy₁ hy₂ (by positivity) (by positivity) (by rw [← add_div, div_self hs_pos.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']

/-- Cone-volume identity (`main.tex:364`):
$\mathrm{Vol}_{d-1}(r(K)) = d \cdot \mathrm{Vol}_d(\Omega(K))$ for compact $K$ avoiding $0$. -/
theorem toSphere_radialProjImage_eq_mul_volume_coneBall {d : ℕ} (hd : 1 ≤ d) {K : Set (Euc d)}
    (hK : IsCompact K) (h0 : (0 : Euc d) ∉ K) :
    (volume : Measure (Euc d)).toSphere (radialProjImage K) =
      (d : ENNReal) * volume (coneBall K) := by
  have : Nontrivial (Euc d) := nontrivial_euc hd
  rw [(volume : Measure (Euc d)).toSphere_apply' (measurableSet_radialProjImage hK h0),
    finrank_euclideanSpace_fin]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : UnitSphere d → Euc d) '' radialProjImage K) =
      coneBall K ∩ (Metric.ball (0 : Euc d) 1 \ {0}) := by
    ext x
    constructor
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, rfl⟩
      dsimp only
      rcases mem_radialProjImage_iff.mp hu with ⟨y, hy, _, huy⟩
      have hnr : ‖r • (u : Euc d)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_unitSphere u, mul_one]
      refine ⟨mem_coneBall_iff.mpr ⟨mem_coneHull_iff.mpr ⟨r * ‖y‖⁻¹, y,
          mul_nonneg hr.1.le (inv_nonneg.mpr (norm_nonneg y)), hy, by
            rw [← huy, radialProj_def, smul_smul]⟩, hnr.le.trans hr.2.le⟩,
        mem_ball_zero_iff.mpr (by rw [hnr]; exact hr.2),
        fun h0x ↦ by
          rw [mem_singleton_iff] at h0x
          rw [h0x, norm_zero] at hnr
          linarith [hr.1]⟩
    · rintro ⟨hxK, hxball, hx0⟩
      rcases mem_coneHull_iff.mp (mem_coneBall_iff.mp hxK).1 with ⟨t, y, ht, hy, rfl⟩
      have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
      have ht0 : 0 < t := lt_of_le_of_ne ht fun h ↦ hx0 (by simp [← h])
      refine ⟨‖t • y‖, ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hxball⟩, radialProj y,
        (coe_image_radialProjImage_of_notMem h0).symm ▸ ⟨y, hy, rfl⟩, ?_⟩
      dsimp only
      rw [radialProj_def, smul_smul, norm_smul, Real.norm_of_nonneg ht0.le, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), mul_one]
  rw [hset]
  have hdiff : coneBall K \ (coneBall K ∩ (Metric.ball (0 : Euc d) 1 \ {0})) ⊆
      ({0} : Set (Euc d)) ∪ Metric.sphere (0 : Euc d) 1 := by
    intro x ⟨hxK, hxnot⟩
    by_cases hxeq0 : x = 0
    · exact Or.inl hxeq0
    · refine Or.inr (mem_sphere_zero_iff_norm.mpr (by_contra fun hne ↦ hxnot ⟨hxK, ?_, hxeq0⟩))
      exact mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_coneBall_iff.mp hxK).2 hne)
  have hnull : volume (coneBall K \ (coneBall K ∩ (Metric.ball (0 : Euc d) 1 \ {0}))) = 0 :=
    measure_mono_null hdiff (measure_union_null_iff.mpr
      ⟨measure_singleton 0, Measure.addHaar_sphere volume 0 1⟩)
  have hmeas : MeasurableSet (coneBall K ∩ (Metric.ball (0 : Euc d) 1 \ {0})) :=
    (measurableSet_coneBall hK h0).inter
      (isOpen_ball.measurableSet.diff (measurableSet_singleton 0))
  rw [← measure_inter_add_sdiff (coneBall K) hmeas,
    inter_eq_right.mpr inter_subset_left, hnull, add_zero]

/-- The spherical Haar measure `volume.toSphere` agrees with the $(d-1)$-dimensional Euclidean
Hausdorff measure `μHE[d - 1]` on measurable subsets of $S^{d-1}$. -/
theorem euclideanHausdorffMeasure_radialProjImage_eq_toSphere {d : ℕ} (hd : 1 ≤ d)
    {s : Set (UnitSphere d)} (hs : MeasurableSet s) :
    μHE[d - 1] ((Subtype.val : UnitSphere d → Euc d) '' s) =
      (volume : Measure (Euc d)).toSphere s := by
  have : Nontrivial (Euc d) := nontrivial_euc hd
  have hcomap : (volume : Measure (Euc d)).toSphere =
      (μHE[d - 1] : Measure (Euc d)).comap (Subtype.val : UnitSphere d → Euc d) := by
    simpa [finrank_euclideanSpace_fin] using
      (TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure (E := Euc d))
  have himg : ∀ t, MeasurableSet t →
      MeasurableSet ((Subtype.val : UnitSphere d → Euc d) '' t) := fun t ht ↦
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr ht
  rw [hcomap, Measure.comap_apply _ Subtype.val_injective himg _ hs]

private theorem inner_z_of_mem_closedSimplex {d n : ℕ} (z : UnitSphere d) {a : ℝ}
    {Y : Affine.Simplex ℝ (Euc d) n} (hY : ∀ i, Y.points i ∈ sliceHyperplane z a)
    {p : Euc d} (hp : p ∈ Y.closedSimplex) : ⟪(z : Euc d), p⟫_ℝ = a := by
  rcases Y.mem_closedSimplex_iff.mp hp with ⟨α, _, hα1, rfl⟩
  rw [inner_sum]
  calc
    ∑ i, ⟪(z : Euc d), α i • Y.points i⟫_ℝ = ∑ i, α i * a :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, mem_sliceHyperplane_iff.mp (hY i)]
    _ = (∑ i, α i) * a := (Finset.sum_mul _ _ _).symm
    _ = a := by rw [hα1, one_mul]

private theorem zero_notMem_closedSimplex_of_slice {d n : ℕ} (z : UnitSphere d) {a : ℝ}
    (ha : 0 < a) {Y : Affine.Simplex ℝ (Euc d) n}
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) : (0 : Euc d) ∉ Y.closedSimplex := fun h0 ↦ by
  have h := inner_z_of_mem_closedSimplex z hY h0
  rw [inner_zero_right] at h
  linarith

private theorem linearIndependent_of_simplex_slice {d : ℕ} (z : UnitSphere d)
    {a : ℝ} (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    LinearIndependent ℝ Y.points := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ i, g i = 0 := by
    have h0 : ⟪(z : Euc d), ∑ i, g i • Y.points i⟫_ℝ = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum] at h0
    have h0' : (∑ i, g i) * a = 0 := by
      calc
        (∑ i, g i) * a = ∑ i, g i * a := Finset.sum_mul _ _ _
        _ = ∑ i, ⟪(z : Euc d), g i • Y.points i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [inner_smul_right, mem_sliceHyperplane_iff.mp (hY i)]
        _ = 0 := h0
    exact (mul_eq_zero.mp h0').resolve_right ha
  have hw := (affineIndependent_iff_of_fintype ℝ Y.points).mp Y.independent g hsum
  refine hw ?_
  rw [Finset.univ.weightedVSub_eq_linear_combination hsum]
  exact hg

private noncomputable def simplexBasis {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    Module.Basis (Fin ((d - 1) + 1)) ℝ (Euc d) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_simplex_slice z ha Y hY) (by simp; omega)

private theorem simplexBasis_apply {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) (i : Fin ((d - 1) + 1)) :
    simplexBasis hd z ha Y hY i = Y.points i := by
  simp [simplexBasis]

private theorem openCone_subset_coneBall {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    {x : Euc d | (∀ i, 0 < (simplexBasis hd z ha Y hY).equivFun x i) ∧ ‖x‖ < 1} ⊆
      coneBall Y.closedSimplex := by
  intro x ⟨hpos, hnorm⟩
  set b := simplexBasis hd z ha Y hY
  set t : ℝ := ∑ i, b.equivFun x i
  have ht_pos : 0 < t := Finset.sum_pos (fun i _ ↦ hpos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine mem_coneBall_iff.mpr ⟨mem_coneHull_iff.mpr
    ⟨t, t⁻¹ • x, ht_pos.le, Y.mem_closedSimplex_iff.mpr
      ⟨fun i ↦ b.equivFun x i / t, fun i ↦ div_nonneg (hpos i).le ht_pos.le,
        by rw [← Finset.sum_div, div_self ht_pos.ne'], ?_⟩,
      by rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩, hnorm.le⟩
  have hsum : ∑ i, b.equivFun x i • Y.points i = x := by
    simp_rw [← simplexBasis_apply hd z ha Y hY]
    exact b.sum_equivFun x
  calc
    ∑ i, (b.equivFun x i / t) • Y.points i = ∑ i, t⁻¹ • (b.equivFun x i • Y.points i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul, mul_smul]
    _ = t⁻¹ • ∑ i, b.equivFun x i • Y.points i := Finset.smul_sum.symm
    _ = t⁻¹ • x := by rw [hsum]

private theorem isOpen_openCone {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    IsOpen {x : Euc d | (∀ i, 0 < (simplexBasis hd z ha Y hY).equivFun x i) ∧ ‖x‖ < 1} := by
  set b := simplexBasis hd z ha Y hY
  have h1 : IsOpen {x : Euc d | ∀ i, 0 < b.equivFun x i} := by
    rw [show {x : Euc d | ∀ i, 0 < b.equivFun x i} = ⋂ i, {x : Euc d | 0 < b.equivFun x i} by
      ext x; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact ((LinearMap.proj i).comp b.equivFun.toLinearMap).continuous_of_finiteDimensional
  have h2 : IsOpen {x : Euc d | ‖x‖ < 1} := by
    simpa [Metric.ball, dist_zero_right] using isOpen_ball (x := (0 : Euc d)) (ε := 1)
  exact h1.inter h2

private theorem simplexBasis_equivFun_centroid {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) (i : Fin ((d - 1) + 1)) :
    (simplexBasis hd z ha Y hY).equivFun Y.centroid i = (((d - 1 : ℕ) + 1 : ℝ))⁻¹ := by
  set b := simplexBasis hd z ha Y hY
  rw [Y.centroid_eq_smul_sum, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hbasis : ∀ j, b.equivFun (Y.points j) i = if j = i then 1 else 0 := fun j ↦ by
    rw [← simplexBasis_apply hd z ha Y hY j, b.equivFun_self]
  simp [hbasis]

/-- Any $(d-1)$-simplex lying in a hyperplane $\langle z, x \rangle = a$ ($a > 0$) has strictly
positive truncated-cone volume $\mathrm{Vol}_d(\Omega(Y)) > 0$. -/
theorem volume_coneBall_pos_of_simplex {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d) {a : ℝ}
    (ha : 0 < a) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    0 < volume (coneBall Y.closedSimplex) := by
  have hd1 : 1 ≤ d := by omega
  set b := simplexBasis hd1 z ha.ne' Y hY
  set U := {x : Euc d | (∀ i, 0 < b.equivFun x i) ∧ ‖x‖ < 1}
  have hcent_ne : Y.centroid ≠ 0 := fun h0 ↦
    zero_notMem_closedSimplex_of_slice z ha hY (h0 ▸ Y.centroid_mem_closedSimplex)
  have hnorm_pos : 0 < ‖Y.centroid‖ := norm_pos_iff.mpr hcent_ne
  let x₀ : Euc d := (2 * ‖Y.centroid‖)⁻¹ • Y.centroid
  have hx₀ : x₀ ∈ U := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [show b.equivFun x₀ i = (2 * ‖Y.centroid‖)⁻¹ * b.equivFun Y.centroid i by
        simp [x₀], simplexBasis_equivFun_centroid]
      positivity
    · rw [show ‖x₀‖ = 2⁻¹ by
        have hnn : 0 ≤ 2 * ‖Y.centroid‖ := by positivity
        simp only [x₀, norm_smul, norm_inv, Real.norm_of_nonneg hnn]
        field_simp]
      norm_num
  exact lt_of_lt_of_le ((isOpen_openCone hd1 z ha.ne' Y hY).measure_pos volume ⟨x₀, hx₀⟩)
    (measure_mono (openCone_subset_coneBall hd1 z ha.ne' Y hY))

end HyperplaneAndCone

section OrthogonalInvariance

/-- A linear isometry equivalence commutes with `coneBall`. -/
theorem coneBall_image_linearIsometryEquiv {d : ℕ} (U : Euc d ≃ₗᵢ[ℝ] Euc d) (K : Set (Euc d)) :
    coneBall (U '' K) = U '' coneBall K := by
  ext x
  simp only [mem_coneBall_iff, mem_coneHull_iff, mem_image]
  constructor
  · rintro ⟨⟨t, y, ht, ⟨y₀, hy₀, rfl⟩, rfl⟩, hnorm⟩
    refine ⟨t • y₀, ⟨⟨t, y₀, ht, hy₀, rfl⟩, ?_⟩, map_smul U t y₀⟩
    rwa [← map_smul, U.norm_map] at hnorm
  · rintro ⟨x₀, ⟨⟨t, y₀, ht, hy₀, rfl⟩, hnorm⟩, rfl⟩
    refine ⟨⟨t, U y₀, ht, ⟨y₀, hy₀, rfl⟩, map_smul U t y₀⟩, ?_⟩
    rwa [U.norm_map]

/-- Orthogonal invariance of the truncated-cone volume $\mathrm{Vol}_d(\Omega(K))$. -/
theorem volume_coneBall_linearIsometryEquiv {d : ℕ} (U : Euc d ≃ₗᵢ[ℝ] Euc d) (K : Set (Euc d)) :
    volume (coneBall (U '' K)) = volume (coneBall K) := by
  rw [coneBall_image_linearIsometryEquiv]
  let e : Euc d ≃ᵐ Euc d := U.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := U.measurePreserving
  have hpre : e ⁻¹' (U '' coneBall K) = coneBall K := by ext x; simp [e, U.injective.eq_iff]
  rw [← hmp.measure_preimage_equiv (U '' coneBall K), hpre]

/-- Orthogonal invariance of the spherical projection measure
`volume.toSphere (radialProjImage K)`. -/
theorem toSphere_radialProjImage_linearIsometryEquiv {d : ℕ} (U : Euc d ≃ₗᵢ[ℝ] Euc d)
    (K : Set (Euc d)) :
    (volume : Measure (Euc d)).toSphere (radialProjImage (U '' K)) =
      (volume : Measure (Euc d)).toSphere (radialProjImage K) := by
  let f : UnitSphere d → UnitSphere d := Subtype.map U fun x hx ↦ by
    simpa [mem_sphere_zero_iff_norm, U.norm_map] using hx
  let finv : UnitSphere d → UnitSphere d := Subtype.map U.symm fun x hx ↦ by
    simpa [mem_sphere_zero_iff_norm, U.symm.norm_map] using hx
  let e : UnitSphere d ≃ᵐ UnitSphere d :=
    { toFun := f, invFun := finv
      left_inv := fun u ↦ by apply Subtype.ext; simp [f, finv]
      right_inv := fun u ↦ by apply Subtype.ext; simp [f, finv]
      measurable_toFun := (U.continuous.comp continuous_subtype_val).measurable.subtype_mk
      measurable_invFun := (U.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk }
  have hmap : (volume : Measure (Euc d)).toSphere.map e = (volume : Measure (Euc d)).toSphere := by
    change (volume : Measure (Euc d)).toSphere.map
        (Subtype.map U fun x hx ↦ by simpa [mem_sphere_zero_iff_norm, U.norm_map] using hx) = _
    rw [LinearIsometryEquiv.map_toSphere U volume, U.measurePreserving.map_eq]
  have him : radialProjImage (U '' K) = e '' radialProjImage K := by
    ext u
    simp only [mem_radialProjImage_iff, mem_image]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, hx0, hrx⟩
      have hy0 : y ≠ 0 := fun h ↦ hx0 (by simp [h])
      refine ⟨⟨radialProj y, mem_sphere_zero_iff_norm.mpr (norm_radialProj_of_ne_zero hy0)⟩,
        ⟨y, hy, hy0, rfl⟩, Subtype.ext ?_⟩
      change U (radialProj y) = (u : Euc d)
      rw [← hrx, radialProj_def, radialProj_def, map_smul, U.norm_map]
    · rintro ⟨v, ⟨y, hy, hy0, hvy⟩, rfl⟩
      refine ⟨U y, ⟨y, hy, rfl⟩, fun h ↦ hy0 (U.injective (by simpa using h)), ?_⟩
      change radialProj (U y) = U (v : Euc d)
      rw [← hvy, radialProj_def, radialProj_def, map_smul, U.norm_map]
  calc
    (volume : Measure (Euc d)).toSphere (radialProjImage (U '' K))
        = ((volume : Measure (Euc d)).toSphere.map e) (e '' radialProjImage K) := by rw [him, hmap]
    _ = (volume : Measure (Euc d)).toSphere (e ⁻¹' (e '' radialProjImage K)) :=
        MeasurableEquiv.map_apply e _
    _ = (volume : Measure (Euc d)).toSphere (radialProjImage K) := by
        rw [e.injective.preimage_image]

/-- Transitivity of orthogonal transformations on the unit sphere $S^{d-1}$. -/
theorem exists_linearIsometryEquiv_map_unit {d : ℕ} (u v : UnitSphere d) :
    ∃ U : Euc d ≃ₗᵢ[ℝ] Euc d, U (u : Euc d) = (v : Euc d) :=
  ⟨Submodule.reflection (ℝ ∙ ((u : Euc d) - (v : Euc d)))ᗮ,
    Submodule.reflection_sub (by rw [norm_unitSphere u, norm_unitSphere v])⟩

end OrthogonalInvariance

section RegularSimplex

private noncomputable def diagUnitVec {d : ℕ} (hd : 1 ≤ d) : UnitSphere d :=
  ⟨(Real.sqrt d)⁻¹ • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnorm : ‖∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)‖ = Real.sqrt d := by
      rw [EuclideanSpace.norm_eq]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hd_pos)]⟩

private noncomputable def alignedOrthFrame {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d) :
    Fin ((d - 1) + 1) → Euc d :=
  let u₀ : UnitSphere d := diagUnitVec (by omega)
  let U : Euc d ≃ₗᵢ[ℝ] Euc d := Classical.choose (exists_linearIsometryEquiv_map_unit u₀ z)
  fun i ↦ Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) •
    U (EuclideanSpace.single (i.cast (by omega)) (1 : ℝ) - (Real.sqrt d)⁻¹ • (u₀ : Euc d))

private theorem diagUnitVec_inner_single {d : ℕ} (hd : 1 ≤ d) (k : Fin d) :
    ⟪(diagUnitVec hd : Euc d), EuclideanSpace.single k (1 : ℝ)⟫_ℝ = (Real.sqrt d)⁻¹ := by
  simp [diagUnitVec, inner_smul_left, EuclideanSpace.inner_single_right, Finset.sum_apply]

private theorem alignedOrthFrame_inner_z {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    (i : Fin ((d - 1) + 1)) :
    ⟪(z : Euc d), alignedOrthFrame hd z i⟫_ℝ = 0 := by
  have hd1 : 1 ≤ d := by omega
  let u₀ : UnitSphere d := diagUnitVec hd1
  let U : Euc d ≃ₗᵢ[ℝ] Euc d := Classical.choose (exists_linearIsometryEquiv_map_unit u₀ z)
  have hU : U (u₀ : Euc d) = (z : Euc d) :=
    Classical.choose_spec (exists_linearIsometryEquiv_map_unit u₀ z)
  change ⟪(z : Euc d), Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) •
    U (EuclideanSpace.single (i.cast (by omega)) (1 : ℝ) - (Real.sqrt d)⁻¹ • (u₀ : Euc d))⟫_ℝ = 0
  rw [inner_smul_right, ← hU, U.inner_map_map, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unitSphere u₀, one_pow, mul_one,
    diagUnitVec_inner_single hd1 _, sub_self, mul_zero]

private theorem alignedOrthFrame_inner {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    (i j : Fin ((d - 1) + 1)) :
    ⟪alignedOrthFrame hd z i, alignedOrthFrame hd z j⟫_ℝ =
      if i = j then 1 else -((d : ℝ) - 1)⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let u₀ : UnitSphere d := diagUnitVec hd1
  let U : Euc d ≃ₗᵢ[ℝ] Euc d := Classical.choose (exists_linearIsometryEquiv_map_unit u₀ z)
  let ei : Euc d := EuclideanSpace.single (i.cast (by omega)) (1 : ℝ)
  let ej : Euc d := EuclideanSpace.single (j.cast (by omega)) (1 : ℝ)
  change ⟪Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) • U (ei - (Real.sqrt d)⁻¹ • (u₀ : Euc d)),
    Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) • U (ej - (Real.sqrt d)⁻¹ • (u₀ : Euc d))⟫_ℝ = _
  rw [inner_smul_left, inner_smul_right, U.inner_map_map, conj_trivial, ← mul_assoc,
    Real.mul_self_sqrt (by positivity)]
  have hij : ⟪ei, ej⟫_ℝ = if i = j then 1 else 0 := by
    dsimp only [ei, ej]
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases h : i = j <;> simp [h]
  have hsub : ⟪ei - (Real.sqrt d)⁻¹ • (u₀ : Euc d), ej - (Real.sqrt d)⁻¹ • (u₀ : Euc d)⟫_ℝ =
      (if i = j then (1 : ℝ) else 0) - (d : ℝ)⁻¹ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm (u₀ : Euc d) ei, diagUnitVec_inner_single hd1, diagUnitVec_inner_single hd1,
      real_inner_self_eq_norm_sq, norm_unitSphere u₀, one_pow, mul_one, hij]
    have hss : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
    linarith [hss]
  rw [hsub]
  split_ifs
  · field_simp [hd_pos.ne', hdm1_pos.ne']
  · field_simp [hd_pos.ne', hdm1_pos.ne']; ring

private theorem alignedOrthFrame_sum {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d) :
    ∑ i : Fin ((d - 1) + 1), alignedOrthFrame hd z i = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let u₀ : UnitSphere d := diagUnitVec hd1
  let U : Euc d ≃ₗᵢ[ℝ] Euc d := Classical.choose (exists_linearIsometryEquiv_map_unit u₀ z)
  have hsum : ∑ i : Fin ((d - 1) + 1),
      (EuclideanSpace.single (i.cast (by omega)) (1 : ℝ) - (Real.sqrt d)⁻¹ • (u₀ : Euc d)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have heq : ∑ i : Fin ((d - 1) + 1), EuclideanSpace.single (i.cast (by omega)) (1 : ℝ) =
        ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ) :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
    have hcard : (((d - 1) + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd1
    rw [heq, hcard]
    simp only [u₀, diagUnitVec, smul_smul]
    have hmul : (d : ℝ) * ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hd_pos.le, mul_inv_cancel₀ hd_pos.ne']
    rw [hmul, one_smul, sub_self]
  change ∑ i : Fin ((d - 1) + 1), Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) •
    U (EuclideanSpace.single (i.cast (by omega)) (1 : ℝ) - (Real.sqrt d)⁻¹ • (u₀ : Euc d)) = 0
  rw [← Finset.smul_sum, ← map_sum, hsum, map_zero, smul_zero]

private noncomputable def canonicalRegularSimplex {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : Affine.Simplex ℝ (Euc d) (d - 1) :=
  let pts : Fin ((d - 1) + 1) → Euc d :=
    fun i ↦ a • (z : Euc d) + Real.sqrt (1 - a ^ 2) • alignedOrthFrame hd z i
  ⟨pts, by
    have h1a : 0 < 1 - a ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr h1a
    have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum
    have hsum' : ∑ i, w i • pts i = 0 := by
      rwa [Finset.univ.weightedVSub_eq_linear_combination hw] at hsum
    have h0 : ∑ i, w i • alignedOrthFrame hd z i = 0 := by
      have hcalc : ∑ i, w i • pts i =
          (∑ i, w i) • (a • (z : Euc d)) +
            Real.sqrt (1 - a ^ 2) • ∑ i, w i • alignedOrthFrame hd z i := by
        simp only [pts, smul_add, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      rw [hw, zero_smul, zero_add, hsum'] at hcalc
      exact (smul_eq_zero.mp hcalc.symm).resolve_left hsqrt_pos.ne'
    intro k
    have hk : ⟪∑ i, w i • alignedOrthFrame hd z i, alignedOrthFrame hd z k⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [sum_inner] at hk
    have hterm : ∀ i, ⟪w i • alignedOrthFrame hd z i, alignedOrthFrame hd z k⟫_ℝ =
        (if i = k then (1 + ((d : ℝ) - 1)⁻¹) * w i else 0) - ((d : ℝ) - 1)⁻¹ * w i := fun i ↦ by
      rw [inner_smul_left, alignedOrthFrame_inner hd z i k, conj_trivial]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hw, mul_zero, sub_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left (by positivity)⟩

private theorem canonicalRegularSimplex_points {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (i : Fin ((d - 1) + 1)) :
    (canonicalRegularSimplex hd z ha0 ha1).points i =
      a • (z : Euc d) + Real.sqrt (1 - a ^ 2) • alignedOrthFrame hd z i := rfl

private theorem canonicalRegularSimplex_inscribed {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (i : Fin ((d - 1) + 1)) :
    (canonicalRegularSimplex hd z ha0 ha1).points i ∈
      sliceHyperplane z a ∩ Metric.sphere 0 1 := by
  have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
  rw [canonicalRegularSimplex_points]
  refine ⟨?_, mem_sphere_zero_iff_norm.mpr ?_⟩
  · rw [mem_sliceHyperplane_iff, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_unitSphere z, alignedOrthFrame_inner_z]
    ring
  · have hnu1 : ‖alignedOrthFrame hd z i‖ = 1 := by
      have hsq : ‖alignedOrthFrame hd z i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, alignedOrthFrame_inner]; simp
      nlinarith [norm_nonneg (alignedOrthFrame hd z i)]
    have hsq : ‖a • (z : Euc d) + Real.sqrt (1 - a ^ 2) • alignedOrthFrame hd z i‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_unitSphere z, hnu1, inner_smul_left,
        inner_smul_right, alignedOrthFrame_inner_z, conj_trivial, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simp only [mul_one, mul_zero, sq_abs]
      rw [Real.sq_sqrt h1a]
      ring
    nlinarith [norm_nonneg (a • (z : Euc d) + Real.sqrt (1 - a ^ 2) • alignedOrthFrame hd z i)]

private theorem canonicalRegularSimplex_isRegular {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsRegularSimplex (canonicalRegularSimplex hd z ha0 ha1) := by
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [isRegularSimplex_iff]
  refine ⟨Real.sqrt (2 * (1 - a ^ 2) * (1 + ((d : ℝ) - 1)⁻¹)), by positivity, fun i j hij ↦ ?_⟩
  rw [canonicalRegularSimplex_points, canonicalRegularSimplex_points, dist_eq_norm,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : ‖alignedOrthFrame hd z i - alignedOrthFrame hd z j‖ ^ 2 =
      2 * (1 + ((d : ℝ) - 1)⁻¹) := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      alignedOrthFrame_inner, alignedOrthFrame_inner, alignedOrthFrame_inner]
    simp [hij]
    ring
  rw [show ‖alignedOrthFrame hd z i - alignedOrthFrame hd z j‖ =
      Real.sqrt (2 * (1 + ((d : ℝ) - 1)⁻¹)) by rw [← hsq, Real.sqrt_sq (norm_nonneg _)],
    ← Real.sqrt_mul h1a.le]
  congr 1; ring

private theorem canonicalRegularSimplex_centroid {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (canonicalRegularSimplex hd z ha0 ha1).centroid = a • (z : Euc d) := by
  rw [(canonicalRegularSimplex hd z ha0 ha1).centroid_eq_smul_sum]
  simp only [canonicalRegularSimplex_points, Finset.sum_add_distrib, ← Finset.smul_sum,
    alignedOrthFrame_sum, smul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  have hne : (((d - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [show (((d - 1 : ℕ) : ℝ) + 1)⁻¹ * a * (((d - 1 : ℕ) : ℝ) + 1) = a by
    rw [mul_comm _ a, mul_assoc, inv_mul_cancel₀ hne, mul_one]]

/-- Existence of a regular $(d-1)$-simplex inscribed in $H \cap S^{d-1}$ for $d \ge 2$ and
$0 < a < 1$ (`main.tex:381`). -/
theorem exists_isRegularSimplex_inscribed {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ Y : Affine.Simplex ℝ (Euc d) (d - 1),
      IsRegularSimplex Y ∧ ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1 :=
  ⟨canonicalRegularSimplex hd z ha0 ha1, canonicalRegularSimplex_isRegular hd z ha0 ha1,
    canonicalRegularSimplex_inscribed hd z ha0 ha1⟩

private theorem regularSimplex_inner_eq {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d) {a : ℝ}
    {Y : Affine.Simplex ℝ (Euc d) (d - 1)} (hreg : IsRegularSimplex Y)
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (i j : Fin ((d - 1) + 1)) :
    ⟪Y.points i, Y.points j⟫_ℝ =
      if i = j then 1 else a ^ 2 - (1 - a ^ 2) / ((d : ℝ) - 1) := by
  rcases (isRegularSimplex_iff Y).mp hreg with ⟨c, hc_pos, hdist⟩
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let w : Fin ((d - 1) + 1) → Euc d := fun k ↦ Y.points k - a • (z : Euc d)
  have hw_orth : ∀ k, w k ∈ (ℝ ∙ (z : Euc d))ᗮ := fun k ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [w]
    rw [inner_sub_right, mem_sliceHyperplane_iff.mp (hY k).1, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_unitSphere z]
    ring
  have hw_norm_sq : ∀ k, ⟪w k, w k⟫_ℝ = 1 - a ^ 2 := fun k ↦ by
    rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (hY k).2,
      norm_smul, norm_unitSphere z, inner_smul_right, real_inner_comm (z : Euc d) (Y.points k),
      mem_sliceHyperplane_iff.mp (hY k).1, Real.norm_eq_abs]
    simp only [mul_one, sq_abs]; ring
  have hw_inner_ne : ∀ k l, k ≠ l → ⟪w k, w l⟫_ℝ = (1 - a ^ 2) - c ^ 2 / 2 := fun k l hkl ↦ by
    have h1 : ‖w k - w l‖ ^ 2 = c ^ 2 := by
      rw [show w k - w l = Y.points k - Y.points l by simp [w], ← dist_eq_norm, hdist k l hkl]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hw_norm_sq k, hw_norm_sq l] at h1
    linarith
  have hnot_li : ¬ LinearIndependent ℝ (fun k ↦ (⟨w k, hw_orth k⟩ : (ℝ ∙ (z : Euc d))ᗮ)) := by
    intro hli
    have hz_ne : (z : Euc d) ≠ 0 := fun h0 ↦ by
      have := norm_unitSphere z; rw [h0, norm_zero] at this; norm_num at this
    have hspan_dim : Module.finrank ℝ (ℝ ∙ (z : Euc d)) = 1 :=
      finrank_span_singleton hz_ne
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (z : Euc d))
    rw [hspan_dim, finrank_euclideanSpace_fin] at hsum
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  rcases hnot_li with ⟨t, ht_sum, k₀, hk₀⟩
  have ht_sum_euc : ∑ k, t k • w k = 0 := by simpa using congrArg Subtype.val ht_sum
  have ht_const : ∀ k l, t k = t l := fun k l ↦ by
    by_cases hkl : k = l
    · exact congrArg t hkl
    · have h0 : ⟪∑ m, t m • w m, w k - w l⟫_ℝ = 0 := by rw [ht_sum_euc, inner_zero_left]
      rw [sum_inner] at h0
      have hterm : ∀ m, ⟪t m • w m, w k - w l⟫_ℝ =
          (if m = k then t m * (c ^ 2 / 2) else 0) - (if m = l then t m * (c ^ 2 / 2) else 0) :=
        fun m ↦ by
          rw [inner_smul_left, inner_sub_right, conj_trivial]
          by_cases hmk : m = k
          · subst hmk
            simp only [ite_true, hkl, ite_false]
            rw [hw_norm_sq m, hw_inner_ne m l hkl]; ring
          · by_cases hml : m = l
            · subst hml
              simp only [hmk, ite_false, ite_true]
              rw [hw_inner_ne m k hmk, hw_norm_sq m]; ring
            · simp only [hmk, hml, ite_false]
              rw [hw_inner_ne m k hmk, hw_inner_ne m l hml]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      have hdiff : (t k - t l) * (c ^ 2 / 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hdiff).resolve_right (by positivity)]
  have hw_sum_zero : ∑ k, w k = 0 := by
    have hsmul : t k₀ • ∑ k, w k = 0 := by
      rw [Finset.smul_sum, Finset.sum_congr rfl fun k _ ↦ by rw [← ht_const k k₀]]
      exact ht_sum_euc
    exact (smul_eq_zero.mp hsmul).resolve_left hk₀
  have hc_sq : c ^ 2 / 2 = (1 - a ^ 2) * (d : ℝ) / ((d : ℝ) - 1) := by
    have h0 : ⟪∑ k, w k, w k₀⟫_ℝ = 0 := by rw [hw_sum_zero, inner_zero_left]
    rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hw_norm_sq k₀] at h0
    have herase : ∑ k ∈ Finset.univ.erase k₀, ⟪w k, w k₀⟫_ℝ =
        ((d : ℝ) - 1) * ((1 - a ^ 2) - c ^ 2 / 2) := by
      rw [Finset.sum_congr rfl fun k hk ↦ hw_inner_ne k k₀ (Finset.ne_of_mem_erase hk),
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k₀),
        Finset.card_univ, Fintype.card_fin]
      have hd1 : 1 ≤ d := by omega
      simp [Nat.cast_sub hd1]
    rw [herase] at h0
    field_simp [hdm1_pos.ne']
    linarith
  have hrecon : ∀ k, Y.points k = w k + a • (z : Euc d) := fun k ↦ by simp [w]
  rw [hrecon i, hrecon j, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_comm (z : Euc d) (w i),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hw_orth i),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hw_orth j),
    real_inner_self_eq_norm_sq, norm_unitSphere z]
  split_ifs with hij
  · subst hij; rw [hw_norm_sq i]; ring
  · rw [hw_inner_ne i j hij, hc_sq]; field_simp [hdm1_pos.ne']; ring

/-- All regular $(d-1)$-simplices inscribed in $H \cap S^{d-1}$ have the same projected
spherical volume (`main.tex:381`). -/
theorem toSphere_radialProjImage_eq_of_isRegularSimplex {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (_ha1 : a < 1) {Y₁ Y₂ : Affine.Simplex ℝ (Euc d) (d - 1)}
    (hreg₁ : IsRegularSimplex Y₁)
    (hY₁ : ∀ i, Y₁.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (hreg₂ : IsRegularSimplex Y₂)
    (hY₂ : ∀ i, Y₂.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) :
    (volume : Measure (Euc d)).toSphere (radialProjImage Y₁.closedSimplex) =
      (volume : Measure (Euc d)).toSphere (radialProjImage Y₂.closedSimplex) := by
  have hd1 : 1 ≤ d := by omega
  let b₁ := simplexBasis hd1 z ha0.ne' Y₁ (fun i ↦ (hY₁ i).1)
  let b₂ := simplexBasis hd1 z ha0.ne' Y₂ (fun i ↦ (hY₂ i).1)
  let e : Euc d ≃ₗ[ℝ] Euc d := b₁.equiv b₂ (Equiv.refl _)
  have he_pts : ∀ i, e (Y₁.points i) = Y₂.points i := fun i ↦ by
    change b₁.equiv b₂ (Equiv.refl _) (Y₁.points i) = Y₂.points i
    rw [← simplexBasis_apply hd1 z ha0.ne' Y₁ (fun i ↦ (hY₁ i).1) i, Module.Basis.equiv_apply]
    simp [b₂, simplexBasis_apply]
  have he_inner : ∀ x y : Euc d, ⟪e x, e y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    rw [← b₁.sum_repr x, ← b₁.sum_repr y, map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    congr 2
    rw [simplexBasis_apply, simplexBasis_apply, he_pts i, he_pts j,
      regularSimplex_inner_eq hd z hreg₂ hY₂ i j,
      regularSimplex_inner_eq hd z hreg₁ hY₁ i j]
  let U : Euc d ≃ₗᵢ[ℝ] Euc d :=
    { e with
      norm_map' := fun x ↦ by
        have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, he_inner]
        nlinarith [norm_nonneg (e x), norm_nonneg x] }
  have him : U '' Y₁.closedSimplex = Y₂.closedSimplex := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases Y₁.mem_closedSimplex_iff.mp hx with ⟨α, hα0, hα1, rfl⟩
      refine Y₂.mem_closedSimplex_iff.mpr ⟨α, hα0, hα1, ?_⟩
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show U (Y₁.points i) = Y₂.points i from he_pts i]
    · intro hy
      rcases Y₂.mem_closedSimplex_iff.mp hy with ⟨α, hα0, hα1, rfl⟩
      refine ⟨∑ i, α i • Y₁.points i, Y₁.mem_closedSimplex_iff.mpr ⟨α, hα0, hα1, rfl⟩, ?_⟩
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show U (Y₁.points i) = Y₂.points i from he_pts i]
  rw [← him, toSphere_radialProjImage_linearIsometryEquiv U Y₁.closedSimplex]

end RegularSimplex

section HeightMonotonicity

/-- Strict height monotonicity (`main.tex:276-277`): a regular $(d-1)$-simplex inscribed at
strictly greater height $a_2 > a_1$ has strictly smaller projected spherical volume. -/
theorem toSphere_radialProjImage_strictAnti_height {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (h12 : a₁ < a₂) (ha₂ : a₂ < 1)
    {W V : Affine.Simplex ℝ (Euc d) (d - 1)}
    (hWreg : IsRegularSimplex W)
    (hW : ∀ i, W.points i ∈ sliceHyperplane z a₁ ∩ Metric.sphere 0 1)
    (hVreg : IsRegularSimplex V)
    (hV : ∀ i, V.points i ∈ sliceHyperplane z a₂ ∩ Metric.sphere 0 1) :
    (volume : Measure (Euc d)).toSphere (radialProjImage V.closedSimplex) <
      (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) := by
  have hd1 : 1 ≤ d := by omega
  have ha₁1 : a₁ < 1 := h12.trans ha₂
  have ha₂0 : 0 < a₂ := ha₁.trans h12
  let W₀ := canonicalRegularSimplex hd z ha₁ ha₁1
  let V₀ := canonicalRegularSimplex hd z ha₂0 ha₂
  have hW₀_in := canonicalRegularSimplex_inscribed hd z ha₁ ha₁1
  have hV₀_in := canonicalRegularSimplex_inscribed hd z ha₂0 ha₂
  have h0W : (0 : Euc d) ∉ W₀.closedSimplex :=
    zero_notMem_closedSimplex_of_slice z ha₁ fun i ↦ (hW₀_in i).1
  have h0V : (0 : Euc d) ∉ V₀.closedSimplex :=
    zero_notMem_closedSimplex_of_slice z ha₂0 fun i ↦ (hV₀_in i).1
  rw [toSphere_radialProjImage_eq_of_isRegularSimplex hd z ha₂0 ha₂ hVreg hV
      (canonicalRegularSimplex_isRegular hd z ha₂0 ha₂) hV₀_in,
    toSphere_radialProjImage_eq_of_isRegularSimplex hd z ha₁ ha₁1 hWreg hW
      (canonicalRegularSimplex_isRegular hd z ha₁ ha₁1) hW₀_in,
    toSphere_radialProjImage_eq_mul_volume_coneBall hd1 V₀.isCompact_closedSimplex h0V,
    toSphere_radialProjImage_eq_mul_volume_coneBall hd1 W₀.isCompact_closedSimplex h0W,
    mul_comm (d : ENNReal), mul_comm (d : ENNReal)]
  refine ENNReal.mul_lt_mul_left (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d) ?_
  have h1a₁ : 0 < 1 - a₁ ^ 2 := by nlinarith
  have h1a₂ : 0 < 1 - a₂ ^ 2 := by nlinarith
  let lam : ℝ := (a₁ / a₂) * Real.sqrt ((1 - a₂ ^ 2) / (1 - a₁ ^ 2))
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 := by
    have hq1 : a₁ / a₂ < 1 := (div_lt_one ha₂0).mpr h12
    have hq2 : Real.sqrt ((1 - a₂ ^ 2) / (1 - a₁ ^ 2)) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one h1a₁]; nlinarith
    calc
      lam < 1 * 1 := mul_lt_mul'' hq1 hq2 (by positivity) (Real.sqrt_nonneg _)
      _ = 1 := one_mul 1
  have hscale_pt : ∀ i, (a₁ / a₂) • V₀.points i ∈ W₀.closedSimplex := fun i ↦ by
    have hEq : (a₁ / a₂) • V₀.points i = (1 - lam) • W₀.centroid + lam • W₀.points i := by
      rw [canonicalRegularSimplex_centroid, canonicalRegularSimplex_points,
        canonicalRegularSimplex_points, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have hcz : (a₁ / a₂) * a₂ = (1 - lam) * a₁ + lam * a₁ := by field_simp [ha₂0.ne']; ring
      have hcu : (a₁ / a₂) * Real.sqrt (1 - a₂ ^ 2) = lam * Real.sqrt (1 - a₁ ^ 2) := by
        dsimp only [lam]
        rw [mul_assoc, Real.sqrt_div h1a₂.le, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr h1a₁)]
      rw [hcz, hcu, mul_smul]
    rw [hEq]
    exact W₀.convex_closedSimplex W₀.centroid_mem_closedSimplex (W₀.point_mem_closedSimplex i)
      (by linarith) hlam_pos.le (by ring)
  have hsub : coneBall V₀.closedSimplex ⊆ coneBall W₀.closedSimplex := fun x hx ↦ by
    rcases mem_coneHull_iff.mp (mem_coneBall_iff.mp hx).1 with ⟨t, y, ht, hy, rfl⟩
    refine mem_coneBall_iff.mpr ⟨mem_coneHull_iff.mpr
      ⟨t * (a₂ / a₁), (a₁ / a₂) • y, mul_nonneg ht (by positivity), ?_,
        by rw [smul_smul]; congr 1; field_simp [ha₁.ne', ha₂0.ne']⟩, (mem_coneBall_iff.mp hx).2⟩
    rcases V₀.mem_closedSimplex_iff.mp hy with ⟨α, hα0, hα1, rfl⟩
    rw [Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _]
    exact W₀.convex_closedSimplex.sum_mem (fun i _ ↦ hα0 i) hα1 fun i _ ↦ hscale_pt i
  have hV_ineq : ∀ x ∈ coneBall V₀.closedSimplex, a₂ * ‖x‖ ≤ ⟪(z : Euc d), x⟫_ℝ := fun x hx ↦ by
    rcases mem_coneHull_iff.mp (mem_coneBall_iff.mp hx).1 with ⟨t, y, ht, hy, rfl⟩
    have hy_norm : ‖y‖ ≤ 1 := by
      rcases V₀.mem_closedSimplex_iff.mp hy with ⟨α, hα0, hα1, rfl⟩
      calc
        ‖∑ i, α i • V₀.points i‖ ≤ ∑ i, ‖α i • V₀.points i‖ := norm_sum_le _ _
        _ = ∑ i, α i := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hα0 i),
              mem_sphere_zero_iff_norm.mp (hV₀_in i).2, mul_one]
        _ = 1 := hα1
    rw [norm_smul, Real.norm_of_nonneg ht, inner_smul_right,
      inner_z_of_mem_closedSimplex z (fun i ↦ (hV₀_in i).1) hy]
    nlinarith [mul_nonneg ha₂0.le ht]
  set bW := simplexBasis hd1 z ha₁.ne' W₀ (fun i ↦ (hW₀_in i).1)
  set U := {x : Euc d | (∀ i, 0 < bW.equivFun x i) ∧ ‖x‖ < 1} ∩
    {x : Euc d | ⟪(z : Euc d), x⟫_ℝ < a₂ * ‖x‖}
  have hU_open : IsOpen U :=
    (isOpen_openCone hd1 z ha₁.ne' W₀ (fun i ↦ (hW₀_in i).1)).inter
      (isOpen_lt (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm))
  have hU_sub : U ⊆ coneBall W₀.closedSimplex \ coneBall V₀.closedSimplex := fun x ⟨hx1, hx2⟩ ↦
    ⟨openCone_subset_coneBall hd1 z ha₁.ne' W₀ (fun i ↦ (hW₀_in i).1) hx1,
      fun hxV ↦ by
        have hx2' : ⟪(z : Euc d), x⟫_ℝ < a₂ * ‖x‖ := hx2
        linarith [hV_ineq x hxV]⟩
  have hU_ne : U.Nonempty := by
    let i₀ : Fin ((d - 1) + 1) := ⟨0, by omega⟩
    let δ : ℝ := min (1 / 2) ((a₂ - a₁) / (4 * a₂))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : Euc d := (1 - δ) • W₀.points i₀ + δ • W₀.centroid
    let p : Euc d := (1 / 2 : ℝ) • y
    have hcent_norm : ‖W₀.centroid‖ = a₁ := by
      rw [canonicalRegularSimplex_centroid, norm_smul, Real.norm_of_nonneg ha₁.le,
        norm_unitSphere z, mul_one]
    refine ⟨p, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · have hrepr_i₀ : 0 ≤ bW.equivFun (W₀.points i₀) i := by
        rw [← simplexBasis_apply hd1 z ha₁.ne' W₀ (fun k ↦ (hW₀_in k).1) i₀, bW.equivFun_self]
        split_ifs <;> norm_num
      have hrepr_p : bW.equivFun p i =
          (1 / 2 : ℝ) * ((1 - δ) * bW.equivFun (W₀.points i₀) i +
            δ * (((d - 1 : ℕ) + 1 : ℝ))⁻¹) := by
        simp only [p, y, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [simplexBasis_equivFun_centroid]
      rw [hrepr_p]
      have h1 : 0 ≤ (1 - δ) * bW.equivFun (W₀.points i₀) i := mul_nonneg (by linarith) hrepr_i₀
      have h2 : 0 < δ * (((d - 1 : ℕ) + 1 : ℝ))⁻¹ := by positivity
      linarith
    · have hy_le : ‖y‖ ≤ 1 := by
        calc
          ‖y‖ ≤ ‖(1 - δ) • W₀.points i₀‖ + ‖δ • W₀.centroid‖ := norm_add_le _ _
          _ = (1 - δ) * 1 + δ * a₁ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hδ_pos.le, mem_sphere_zero_iff_norm.mp (hW₀_in i₀).2,
                hcent_norm]
          _ ≤ 1 := by nlinarith
      rw [show ‖p‖ = (1 / 2 : ℝ) * ‖y‖ by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]]
      linarith
    · have hy_ge : 1 - 2 * δ ≤ ‖y‖ := by
        have htri := norm_sub_norm_le ((1 - δ) • W₀.points i₀) (-(δ • W₀.centroid))
        have h1d : 0 ≤ 1 - δ := by linarith
        rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg h1d,
          Real.norm_of_nonneg hδ_pos.le, mem_sphere_zero_iff_norm.mp (hW₀_in i₀).2,
          hcent_norm, mul_one] at htri
        change 1 - δ - δ * a₁ ≤ ‖y‖ at htri
        nlinarith
      have hy_inner : ⟪(z : Euc d), y⟫_ℝ = a₁ := by
        rw [inner_add_right, inner_smul_right, inner_smul_right,
          mem_sliceHyperplane_iff.mp (hW₀_in i₀).1, canonicalRegularSimplex_centroid,
          inner_smul_right, real_inner_self_eq_norm_sq, norm_unitSphere z]
        ring
      have h2δa : 2 * δ * a₂ ≤ (a₂ - a₁) / 2 := by
        calc
          2 * δ * a₂ = δ * (2 * a₂) := by ring
          _ ≤ (a₂ - a₁) / (4 * a₂) * (2 * a₂) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (a₂ - a₁) / 2 := by field_simp [ha₂0.ne']; ring
      change ⟪(z : Euc d), p⟫_ℝ < a₂ * ‖p‖
      rw [show ⟪(z : Euc d), p⟫_ℝ = (1 / 2 : ℝ) * a₁ by rw [inner_smul_right, hy_inner],
        show ‖p‖ = (1 / 2 : ℝ) * ‖y‖ by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]]
      nlinarith
  have hdiff_pos : 0 < volume (coneBall W₀.closedSimplex \ coneBall V₀.closedSimplex) :=
    lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)
  have hdecomp := measure_inter_add_sdiff (μ := volume) (coneBall W₀.closedSimplex)
    (measurableSet_coneBall V₀.isCompact_closedSimplex h0V)
  rw [inter_eq_right.mpr hsub] at hdecomp
  rw [← hdecomp]
  exact ENNReal.lt_add_right (volume_coneBall_ne_top V₀.isCompact_closedSimplex h0V) hdiff_pos.ne'

end HeightMonotonicity

section ContinuityAndMaximizer

private theorem mem_convexHull_range_iff {d : ℕ} (y : Fin d → Euc d) (p : Euc d) :
    p ∈ convexHull ℝ (Set.range y) ↔
      ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • y i = p := by
  constructor
  · intro hp
    rw [convexHull_range_eq_exists_affineCombination] at hp
    rcases hp with ⟨s, w, hw0, hw1, hsum⟩
    classical
    refine ⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ by
        dsimp only; split_ifs with h <;> [exact hw0 i h; exact le_rfl],
      by simp [hw1], ?_⟩
    rw [← hsum, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp [ite_smul]
  · rintro ⟨α, hα0, hα1, rfl⟩
    exact (convex_convexHull ℝ (Set.range y)).sum_mem (fun i _ ↦ hα0 i) hα1
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

private theorem convexHull_range_subset_sliceHyperplane {d : ℕ} (z : UnitSphere d) {a : ℝ}
    {y : Fin d → Euc d} (hy : ∀ i, y i ∈ sliceHyperplane z a) :
    convexHull ℝ (Set.range y) ⊆ sliceHyperplane z a := fun p hp ↦ by
  rcases (mem_convexHull_range_iff y p).mp hp with ⟨α, _, hα1, rfl⟩
  rw [mem_sliceHyperplane_iff, inner_sum]
  calc
    ∑ i, ⟪(z : Euc d), α i • y i⟫_ℝ = ∑ i, α i * a :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, mem_sliceHyperplane_iff.mp (hy i)]
    _ = (∑ i, α i) * a := (Finset.sum_mul _ _ _).symm
    _ = a := by rw [hα1, one_mul]

private theorem zero_notMem_convexHull_range {d : ℕ} (z : UnitSphere d) {a : ℝ} (ha : 0 < a)
    {y : Fin d → Euc d} (hy : ∀ i, y i ∈ sliceHyperplane z a) :
    (0 : Euc d) ∉ convexHull ℝ (Set.range y) := fun h0 ↦ by
  have h := mem_sliceHyperplane_iff.mp (convexHull_range_subset_sliceHyperplane z hy h0)
  rw [inner_zero_right] at h
  linarith

private theorem coneBall_convexHull_subset_span {d : ℕ} (y : Fin d → Euc d) :
    coneBall (convexHull ℝ (Set.range y)) ⊆ (Submodule.span ℝ (Set.range y) : Set (Euc d)) := by
  intro p hp
  rcases mem_coneHull_iff.mp (mem_coneBall_iff.mp hp).1 with ⟨t, q, _, hq, rfl⟩
  rcases (mem_convexHull_range_iff y q).mp hq with ⟨α, _, _, rfl⟩
  exact Submodule.smul_mem _ t (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (α i) (Submodule.subset_span ⟨i, rfl⟩))

private theorem eventually_mem_coneBall_of_interior {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → Fin d → Euc d} {y : Fin d → Euc d} (hu : Tendsto u atTop (𝓝 y))
    {x : Euc d} (hx_int : x ∈ interior (coneBall (convexHull ℝ (Set.range y)))) :
    ∀ᶠ n in atTop, x ∈ coneBall (convexHull ℝ (Set.range (u n))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let K : (Fin d → Euc d) → Set (Euc d) := fun w ↦ coneBall (convexHull ℝ (Set.range w))
  have hxK : x ∈ K y := interior_subset hx_int
  have hspan_top : Submodule.span ℝ (Set.range y) = ⊤ := by
    by_contra hne
    have hpos : 0 < volume (interior (K y)) := isOpen_interior.measure_pos volume ⟨x, hx_int⟩
    have hle : volume (interior (K y)) ≤ volume (Submodule.span ℝ (Set.range y) : Set (Euc d)) :=
      measure_mono (interior_subset.trans (coneBall_convexHull_subset_span y))
    rw [Measure.addHaar_submodule volume _ hne] at hle
    exact not_lt_of_ge hle hpos
  let b : Module.Basis (Fin d) ℝ (Euc d) :=
    basisOfTopLeSpanOfCardEqFinrank y (le_of_eq hspan_top.symm) (by simp)
  have hb_apply : ∀ i, b i = y i := fun i ↦
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank y (le_of_eq hspan_top.symm) (by simp)) i
  have hcoord_nonneg : ∀ p ∈ K y, ∀ i, 0 ≤ b.equivFun p i := fun p hp i ↦ by
    rcases mem_coneHull_iff.mp (mem_coneBall_iff.mp hp).1 with ⟨t, q, ht, hq, rfl⟩
    rcases (mem_convexHull_range_iff y q).mp hq with ⟨α, hα0, _, rfl⟩
    have hsum : t • ∑ j, α j • y j = ∑ j, (t * α j) • b j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, hb_apply j]
    rw [hsum, map_sum, Finset.sum_apply]
    have hterm : ∀ j, b.equivFun ((t * α j) • b j) i = if j = i then t * α j else 0 := fun j ↦ by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, b.equivFun_self]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_nonneg ht (hα0 i)
  have hcoord_pos : ∀ i, 0 < b.equivFun x i := fun i ↦ by
    have hcont : Continuous (fun t : ℝ ↦ x - t • y i) := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 0, x - t • y i ∈ K y :=
      (by simpa using hcont.tendsto 0 : Tendsto (fun t : ℝ ↦ x - t • y i) (𝓝 0) (𝓝 x)).eventually
        (mem_interior_iff_mem_nhds.mp hx_int)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    have hmem : x - (r / 2) • y i ∈ K y :=
      hr (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith)
    have h0le := hcoord_nonneg _ hmem i
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hb_apply i,
      b.equivFun_self] at h0le
    simp only [↓reduceIte, mul_one] at h0le
    linarith
  let M : (Fin d → Euc d) → Matrix (Fin d) (Fin d) ℝ := fun w ↦ Matrix.of fun j i ↦ w i j
  have hM_cont : Continuous M :=
    continuous_matrix fun j i ↦ (EuclideanSpace.proj j).continuous.comp (continuous_apply i)
  have hMy_det : (M y).det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum0 : ∑ i, v i • b i = 0 := by
      ext j
      simpa [M, Matrix.mulVec, dotProduct, mul_comm, hb_apply] using congrFun hMv j
    exact hv_ne (funext ((Fintype.linearIndependent_iff.mp b.linearIndependent) v hsum0))
  have hdet_tend : Tendsto (fun n ↦ (M (u n)).det) atTop (𝓝 (M y).det) :=
    (hM_cont.matrix_det.tendsto y).comp hu
  have hadj_tend : Tendsto (fun n ↦ (M (u n)).adjugate) atTop (𝓝 (M y).adjugate) :=
    (hM_cont.matrix_adjugate.tendsto y).comp hu
  let c_seq : ℕ → Fin d → ℝ := fun n ↦ ((M (u n)).det⁻¹ • (M (u n)).adjugate).mulVec x.ofLp
  let c_lim : Fin d → ℝ := ((M y).det⁻¹ • (M y).adjugate).mulVec x.ofLp
  have hc_lim_eq : c_lim = b.equivFun x := by
    have hmul : (M y).mulVec c_lim = x.ofLp := by
      simp only [c_lim, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.one_mulVec]
      ext j; simp [inv_mul_cancel_left₀ hMy_det]
    have hsum_lim : ∑ i, c_lim i • b i = x := by
      ext j; simpa [M, Matrix.mulVec, dotProduct, mul_comm, hb_apply] using congrFun hmul j
    funext i
    have hdiff : ∑ j, (c_lim j - b.equivFun x j) • b j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hsum_lim, b.sum_equivFun x, sub_self]
    linarith [(Fintype.linearIndependent_iff.mp b.linearIndependent) _ hdiff i]
  have hc_tend : Tendsto c_seq atTop (𝓝 c_lim) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp
      ((hdet_tend.inv₀ hMy_det).smul hadj_tend)
  have hev_pos : ∀ᶠ n in atTop, ∀ i, 0 < c_seq n i :=
    eventually_all.mpr fun i ↦
      ((tendsto_pi_nhds.mp hc_tend) i).eventually (isOpen_Ioi.mem_nhds (hc_lim_eq ▸ hcoord_pos i))
  filter_upwards [hdet_tend.eventually (isOpen_ne.mem_nhds hMy_det), hev_pos] with n hdetn hposn
  have hmul : (M (u n)).mulVec (c_seq n) = x.ofLp := by
    simp only [c_seq, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.one_mulVec]
    ext j; simp [inv_mul_cancel_left₀ hdetn]
  have hsum_n : ∑ i, c_seq n i • u n i = x := by
    ext j; simpa [M, Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul j
  set tn : ℝ := ∑ i, c_seq n i
  have htn_pos : 0 < tn := Finset.sum_pos (fun i _ ↦ hposn i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine mem_coneBall_iff.mpr ⟨mem_coneHull_iff.mpr
    ⟨tn, tn⁻¹ • x, htn_pos.le, (mem_convexHull_range_iff _ _).mpr
      ⟨fun i ↦ c_seq n i / tn, fun i ↦ div_nonneg (hposn i).le htn_pos.le,
        by rw [← Finset.sum_div, div_self htn_pos.ne'], ?_⟩,
      by rw [smul_smul, mul_inv_cancel₀ htn_pos.ne', one_smul]⟩, (mem_coneBall_iff.mp hxK).2⟩
  calc
    ∑ i, (c_seq n i / tn) • u n i = ∑ i, tn⁻¹ • (c_seq n i • u n i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul, mul_smul]
    _ = tn⁻¹ • ∑ i, c_seq n i • u n i := Finset.smul_sum.symm
    _ = tn⁻¹ • x := by rw [hsum_n]

private theorem eventually_notMem_coneBall_of_notMem {d : ℕ} (z : UnitSphere d) {a : ℝ}
    (ha0 : 0 < a) {u : ℕ → Fin d → Euc d}
    (hu_slice : ∀ n i, u n i ∈ sliceHyperplane z a)
    {y : Fin d → Euc d} (hu : Tendsto u atTop (𝓝 y))
    {x : Euc d} (hxK : x ∉ coneBall (convexHull ℝ (Set.range y))) :
    ∀ᶠ n in atTop, x ∉ coneBall (convexHull ℝ (Set.range (u n))) := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, x ∈ coneBall (convexHull ℝ (Set.range (u n))) := by
    simpa only [not_not] using Filter.not_eventually.mp hnot
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
  let Δ : Set (Fin d → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := fun α ⟨hα0, hα1⟩ i _ ↦
      ⟨hα0 i, by linarith [Finset.single_le_sum (fun j _ ↦ hα0 j) (Finset.mem_univ i)]⟩
    have hclosed1 : IsClosed {α : Fin d → ℝ | ∀ i, 0 ≤ α i} := by
      rw [show {α : Fin d → ℝ | ∀ i, 0 ≤ α i} = ⋂ i, {α | 0 ≤ α i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have hclosed : IsClosed Δ :=
      hclosed1.inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  have hP : ∀ k, ∃ p : ℝ × (Fin d → ℝ),
      p ∈ Set.Icc (0 : ℝ) a⁻¹ ×ˢ Δ ∧ x = p.1 • ∑ i, p.2 i • u (φ k) i := fun k ↦ by
    rcases mem_coneBall_iff.mp (hφ_mem k) with ⟨hxcone, hnormx⟩
    rcases mem_coneHull_iff.mp hxcone with ⟨t, q, ht, hq, hxq⟩
    have hq_norm : a ≤ ‖q‖ := by
      have hcs := abs_real_inner_le_norm (z : Euc d) q
      rw [norm_unitSphere z, one_mul,
        mem_sliceHyperplane_iff.mp (convexHull_range_subset_sliceHyperplane z (hu_slice (φ k)) hq)]
        at hcs
      exact (le_abs_self a).trans hcs
    have ht_le : t ≤ a⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ ha0]
      calc
        t * a ≤ t * ‖q‖ := mul_le_mul_of_nonneg_left hq_norm ht
        _ = ‖t • q‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
        _ ≤ 1 := hxq ▸ hnormx
    rcases (mem_convexHull_range_iff _ _).mp hq with ⟨α, hα0, hα1, rfl⟩
    exact ⟨(t, α), ⟨⟨ht, ht_le⟩, ⟨hα0, hα1⟩⟩, hxq⟩
  choose p hp_mem hp_eq using hP
  obtain ⟨⟨t, α⟩, ⟨⟨ht0, _⟩, ⟨hα0, hα1⟩⟩, ψ, hψ_mono, hp_tend⟩ :=
    (isCompact_Icc.prod hΔ_compact).tendsto_subseq hp_mem
  have hu_sub : Tendsto (fun k ↦ u (φ (ψ k))) atTop (𝓝 y) :=
    hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hsum_tend : Tendsto (fun k ↦ (p (ψ k)).1 • ∑ i, (p (ψ k)).2 i • u (φ (ψ k)) i)
      atTop (𝓝 (t • ∑ i, α i • y i)) :=
    ((continuous_fst.tendsto _).comp hp_tend).smul (tendsto_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp continuous_snd).tendsto _ |>.comp hp_tend).smul
        ((continuous_apply i).tendsto _ |>.comp hu_sub))
  have hconst_tend : Tendsto (fun k ↦ (p (ψ k)).1 • ∑ i, (p (ψ k)).2 i • u (φ (ψ k)) i)
      atTop (𝓝 x) := by
    simp only [← hp_eq]
    exact tendsto_const_nhds
  have hx_eq : x = t • ∑ i, α i • y i := tendsto_nhds_unique hconst_tend hsum_tend
  exact hxK (mem_coneBall_iff.mpr ⟨mem_coneHull_iff.mpr
    ⟨t, ∑ i, α i • y i, ht0, (mem_convexHull_range_iff _ _).mpr ⟨α, hα0, hα1, rfl⟩, hx_eq⟩,
    (mem_coneBall_iff.mp (hφ_mem 0)).2⟩)

/-- Continuity of the truncated-cone volume
`(volume (coneBall (convexHull ℝ (Set.range y)))).toReal` as a function of vertex tuples in
$(H \cap S^{d-1})^d$ (`main.tex:364`). -/
theorem continuousOn_volume_coneBall_convexHull {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn
      (fun y : Fin d → Euc d ↦ (volume (coneBall (convexHull ℝ (Set.range y)))).toReal)
      {y : Fin d → Euc d | ∀ i, y i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1} := by
  let S : Set (Fin d → Euc d) :=
    {y : Fin d → Euc d | ∀ i, y i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1}
  let K : (Fin d → Euc d) → Set (Euc d) := fun w ↦ coneBall (convexHull ℝ (Set.range w))
  have hK_compact : ∀ w ∈ S, IsCompact (K w) := fun w hw ↦
    isCompact_coneBall ((Set.finite_range w).isCompact_convexHull (𝕜 := ℝ))
      (zero_notMem_convexHull_range z ha0 fun i ↦ (hw i).1)
  have hK_meas : ∀ w ∈ S, MeasurableSet (K w) := fun w hw ↦ (hK_compact w hw).isClosed.measurableSet
  have hvol_eq : ∀ w ∈ S, (volume (K w)).toReal = ∫ x, (K w).indicator (fun _ ↦ (1 : ℝ)) x :=
    fun w hw ↦ by rw [integral_indicator_const _ (hK_meas w hw), smul_eq_mul, mul_one, Measure.real]
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u y hu ↦ ?_
  have hu_tend : Tendsto (fun n ↦ (u n : Fin d → Euc d)) atTop (𝓝 (y : Fin d → Euc d)) :=
    tendsto_subtype_rng.mp hu
  change Tendsto (fun n ↦ (volume (K (u n))).toReal) atTop (𝓝 (volume (K y)).toReal)
  simp_rw [hvol_eq _ (u _).2, hvol_eq _ y.2]
  have hbound_int :
      Integrable ((Metric.closedBall (0 : Euc d) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const
      (hs := (isCompact_closedBall (0 : Euc d) 1).measure_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  refine tendsto_integral_of_dominated_convergence
    (bound := (Metric.closedBall (0 : Euc d) 1).indicator (fun _ ↦ (1 : ℝ)))
    (fun n ↦ aestronglyMeasurable_const.indicator (hK_meas _ (u n).2))
    hbound_int
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ K (u n)
      · have hball : x ∈ Metric.closedBall (0 : Euc d) 1 :=
          mem_closedBall_zero_iff.mpr (mem_coneBall_iff.mp hx).2
        simp [hx, hball]
      · simp only [Set.indicator_of_notMem hx, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) ?_
  have hae : ∀ᵐ x : Euc d ∂volume, x ∉ frontier (K y) := by
    rw [ae_iff]
    have hconv : Convex ℝ (K y) :=
      convex_coneBall (convex_convexHull ℝ (Set.range (y : Fin d → Euc d)))
    simpa using hconv.addHaar_frontier volume
  filter_upwards [hae] with x hx_nfr
  by_cases hxK : x ∈ K y
  · have hx_int : x ∈ interior (K y) := by
      rw [frontier, (hK_compact y y.2).isClosed.closure_eq] at hx_nfr
      exact by_contra fun hni ↦ hx_nfr ⟨hxK, hni⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_coneBall_of_interior hd hu_tend hx_int] with n hn
    simp [K, hn, hxK]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_notMem_coneBall_of_notMem z ha0 (fun n i ↦ ((u n).2 i).1)
      hu_tend hxK] with n hn
    simp [K, hn, hxK]

/-- Existence of a volume-maximizing $(d-1)$-simplex inscribed in $H \cap S^{d-1}$
(`main.tex:364`). -/
theorem exists_maximizer_inscribed_simplex {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ Ymax : Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ i, Ymax.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) ∧
      ∀ Y : Affine.Simplex ℝ (Euc d) (d - 1),
        (∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) →
        (volume : Measure (Euc d)).toSphere (radialProjImage Y.closedSimplex) ≤
          (volume : Measure (Euc d)).toSphere (radialProjImage Ymax.closedSimplex) := by
  have hd1 : 1 ≤ d := by omega
  let S : Set (Fin d → Euc d) :=
    {y : Fin d → Euc d | ∀ i, y i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1}
  have hS_compact : IsCompact S := by
    have hslice : IsCompact (sliceHyperplane z a ∩ Metric.sphere 0 1) :=
      (isCompact_sphere (0 : Euc d) 1).inter_left
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    rw [show S = Set.univ.pi fun _ : Fin d ↦ sliceHyperplane z a ∩ Metric.sphere 0 1 by
      ext y; simp [S]]
    exact isCompact_univ_pi fun _ ↦ hslice
  obtain ⟨Y₀, _, hY₀⟩ := exists_isRegularSimplex_inscribed hd z ha0 ha1
  let y₀ : Fin d → Euc d := fun i ↦ Y₀.points (i.cast (by omega))
  have hy₀_mem : y₀ ∈ S := fun i ↦ hY₀ (i.cast (by omega))
  obtain ⟨ymax, hymax_mem, hymax_max⟩ :=
    hS_compact.exists_isMaxOn ⟨y₀, hy₀_mem⟩ (continuousOn_volume_coneBall_convexHull hd z ha0)
  have hrange_Y₀ : Set.range y₀ = Set.range Y₀.points := by
    ext x; exact ⟨fun ⟨i, h⟩ ↦ ⟨i.cast (by omega), h⟩, fun ⟨i, h⟩ ↦ ⟨i.cast (by omega), h⟩⟩
  have hvol₀_pos : 0 < volume (coneBall (convexHull ℝ (Set.range y₀))) := by
    rw [hrange_Y₀, ← Y₀.closedSimplex_def]
    exact volume_coneBall_pos_of_simplex hd z ha0 Y₀ fun i ↦ (hY₀ i).1
  have hvol₀_ne_top : volume (coneBall (convexHull ℝ (Set.range y₀))) ≠ ⊤ :=
    volume_coneBall_ne_top ((Set.finite_range y₀).isCompact_convexHull (𝕜 := ℝ))
      (zero_notMem_convexHull_range z ha0 fun i ↦ (hy₀_mem i).1)
  have hvol_max_pos : 0 < volume (coneBall (convexHull ℝ (Set.range ymax))) := by
    have hreal : 0 < (volume (coneBall (convexHull ℝ (Set.range ymax)))).toReal :=
      lt_of_lt_of_le (ENNReal.toReal_pos hvol₀_pos.ne' hvol₀_ne_top) (hymax_max hy₀_mem)
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hreal
  have hspan_top : Submodule.span ℝ (Set.range ymax) = ⊤ := by
    by_contra hne
    have hle : volume (coneBall (convexHull ℝ (Set.range ymax))) ≤
        volume (Submodule.span ℝ (Set.range ymax) : Set (Euc d)) :=
      measure_mono (coneBall_convexHull_subset_span ymax)
    rw [Measure.addHaar_submodule volume _ hne] at hle
    exact not_lt_of_ge hle hvol_max_pos
  have hli : LinearIndependent ℝ ymax := by
    have h := (basisOfTopLeSpanOfCardEqFinrank ymax (le_of_eq hspan_top.symm)
      (by simp)).linearIndependent
    rwa [coe_basisOfTopLeSpanOfCardEqFinrank] at h
  have hymax'_li : LinearIndependent ℝ (fun i : Fin ((d - 1) + 1) ↦ ymax (i.cast (by omega))) :=
    hli.comp (fun i : Fin ((d - 1) + 1) ↦ i.cast (by omega)) fun i j hij ↦ by
      ext; simpa using congrArg Fin.val hij
  obtain ⟨Ymax, hYmax_pts⟩ : ∃ Ymax : Affine.Simplex ℝ (Euc d) (d - 1),
      Ymax.points = fun i ↦ ymax (i.cast (by omega)) :=
    ⟨⟨fun i ↦ ymax (i.cast (by omega)), hymax'_li.affineIndependent⟩, rfl⟩
  have hYmax_mem : ∀ i, Ymax.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1 := fun i ↦ by
    rw [hYmax_pts]; exact hymax_mem (i.cast (by omega))
  have hrange_max : Set.range ymax = Set.range Ymax.points := by
    rw [hYmax_pts]
    ext x; exact ⟨fun ⟨i, h⟩ ↦ ⟨i.cast (by omega), h⟩, fun ⟨i, h⟩ ↦ ⟨i.cast (by omega), h⟩⟩
  refine ⟨Ymax, hYmax_mem, fun Y hY ↦ ?_⟩
  let y : Fin d → Euc d := fun i ↦ Y.points (i.cast (by omega))
  have hy_mem : y ∈ S := fun i ↦ hY (i.cast (by omega))
  have hrange_Y : Set.range y = Set.range Y.points := by
    ext x; exact ⟨fun ⟨i, h⟩ ↦ ⟨i.cast (by omega), h⟩, fun ⟨i, h⟩ ↦ ⟨i.cast (by omega), h⟩⟩
  have h0Y : (0 : Euc d) ∉ Y.closedSimplex :=
    zero_notMem_closedSimplex_of_slice z ha0 fun i ↦ (hY i).1
  have h0M : (0 : Euc d) ∉ Ymax.closedSimplex :=
    zero_notMem_closedSimplex_of_slice z ha0 fun i ↦ (hYmax_mem i).1
  rw [toSphere_radialProjImage_eq_mul_volume_coneBall hd1 Y.isCompact_closedSimplex h0Y,
    toSphere_radialProjImage_eq_mul_volume_coneBall hd1 Ymax.isCompact_closedSimplex h0M]
  have hle_real : (volume (coneBall Y.closedSimplex)).toReal ≤
      (volume (coneBall Ymax.closedSimplex)).toReal := by
    rw [Y.closedSimplex_def, ← hrange_Y, Ymax.closedSimplex_def, ← hrange_max]
    exact hymax_max hy_mem
  have hle_vol : volume (coneBall Y.closedSimplex) ≤ volume (coneBall Ymax.closedSimplex) :=
    (ENNReal.toReal_le_toReal
      (volume_coneBall_ne_top Y.isCompact_closedSimplex h0Y)
      (volume_coneBall_ne_top Ymax.isCompact_closedSimplex h0M)).mp hle_real
  exact mul_le_mul_of_nonneg_left hle_vol zero_le

end ContinuityAndMaximizer

section DimTwoBaseCase

/-- Base case $d = 2$ of Lemma `\ref{p}` (`main.tex:363`): every $1$-simplex in $\mathbb{R}^2$
is trivially regular. -/
theorem isRegularSimplex_of_dim_two (Y : Affine.Simplex ℝ (Euc 2) 1) :
    IsRegularSimplex Y := by
  have hne : Y.points 0 ≠ Y.points 1 := fun h ↦ absurd (Y.independent.injective h) (by decide)
  rw [isRegularSimplex_iff]
  refine ⟨dist (Y.points 0) (Y.points 1), dist_pos.mpr hne, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rfl
  · exact dist_comm _ _
  · exact absurd rfl hij

/-- In dimension $d = 2$, all $1$-simplices inscribed in $H \cap S^1$ have the same projected
spherical volume (`main.tex:363`). -/
theorem toSphere_radialProjImage_eq_of_dim_two (z : UnitSphere 2) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {Y₁ Y₂ : Affine.Simplex ℝ (Euc 2) 1}
    (hY₁ : ∀ i, Y₁.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (hY₂ : ∀ i, Y₂.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) :
    (volume : Measure (Euc 2)).toSphere (radialProjImage Y₁.closedSimplex) =
      (volume : Measure (Euc 2)).toSphere (radialProjImage Y₂.closedSimplex) :=
  toSphere_radialProjImage_eq_of_isRegularSimplex (by omega) z ha0 ha1
    (isRegularSimplex_of_dim_two Y₁) hY₁ (isRegularSimplex_of_dim_two Y₂) hY₂

end DimTwoBaseCase

end Papers.arxiv_2210_12472

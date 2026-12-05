module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.HausdorffSymmDiff
public import PaperLib.Geometry.Convex.SmoothBody
public import TauCeti.Topology.JordanCurve.Basic

import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Topology.JordanCurve.Length

/-!
# Admissible Planar Convex Sets and Penalized Average-Distance Energy

Foundational definitions, geometric finiteness and positivity bounds, positive and negative
admissibility witnesses, energy functionals, the symmetric-difference metric, and minimization
predicates for the planar average-distance problem with perimeter-to-area ratio penalization
(`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `planarAdmissibleSet`, `mem_planarAdmissibleSet_iff_isConvexBody`, `toPlanarConvexBody`,
  `isJordanCurve_frontier_of_mem_planarAdmissibleSet`, `area_pos_of_mem_planarAdmissibleSet`,
  `perimeter_pos_of_mem_planarAdmissibleSet`, `two_mul_diam_le_perimeter_of_mem_planarAdmissibleSet`
- `closedBall_mem_planarAdmissibleSet`, `unitSquare_mem_planarAdmissibleSet`,
  `singleton_notMem_planarAdmissibleSet`, `segment_zero_single_notMem_planarAdmissibleSet`,
  `ball_notMem_planarAdmissibleSet`, `annulus_notMem_planarAdmissibleSet`
- `averageDistTerm`, `integrableOn_infDist_frontier_rpow`, `perimeterAreaRatio`,
  `penalizedAvgDistEnergy`, `generalizedPenalizedEnergy`, `symmDiffDist`, `symmDiffDist_triangle`
- `minPenalizedAvgDistEnergy`, `IsEnergyMinimizer`, `IsMinimizingSeq`, `exists_isMinimizingSeq`

## Source correspondence

- Section 1 (`F_p(\Omega)`, `\eqref{func}`, admissible family `\mathcal{A}`, lines 270–295)
- Section 3 (symmetric-difference metric `\eqref{d}`, lines 624–628)
- Section 4 (generalized energy `\eqref{generalized energy}`, lines 1314–1319)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

section
variable {Ω Ω' Ω₁ Ω₂ Ω₃ : Set (EuclideanSpace ℝ (Fin 2))}

/-! ### 1. Admissible Planar Convex Sets (`\mathcal{A}`) -/

/-- The class $\mathcal{A}$ of admissible planar sets: compact, convex subsets of
`EuclideanSpace ℝ (Fin 2)` with Hausdorff dimension $2$. -/
def planarAdmissibleSet : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {Ω | IsCompact Ω ∧ Convex ℝ Ω ∧ dimH Ω = 2}

/-- Definitional unfolding of `planarAdmissibleSet`. -/
theorem planarAdmissibleSet_def :
    planarAdmissibleSet =
      {Ω : Set (EuclideanSpace ℝ (Fin 2)) | IsCompact Ω ∧ Convex ℝ Ω ∧ dimH Ω = 2} := (rfl)

@[simp, grind =]
theorem mem_planarAdmissibleSet :
    Ω ∈ planarAdmissibleSet ↔ IsCompact Ω ∧ Convex ℝ Ω ∧ dimH Ω = 2 := Iff.rfl

/-- A planar subset belongs to `planarAdmissibleSet` if and only if it is a full-dimensional
convex body (`Convex.IsConvexBody`). -/
theorem mem_planarAdmissibleSet_iff_isConvexBody :
    Ω ∈ planarAdmissibleSet ↔ IsConvexBody Ω := by
  rw [isConvexBody_iff_isCompact_convex_dimH_eq_finrank, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, mem_planarAdmissibleSet]

/-- Every set in `planarAdmissibleSet` is compact. -/
theorem isCompact_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : IsCompact Ω := hΩ.1

/-- Every set in `planarAdmissibleSet` is convex over `ℝ`. -/
theorem convex_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : Convex ℝ Ω := hΩ.2.1

/-- Every set in `planarAdmissibleSet` has Hausdorff dimension `2`. -/
theorem dimH_eq_two_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : dimH Ω = 2 := hΩ.2.2

/-- Every set in `planarAdmissibleSet` is a full-dimensional convex body. -/
theorem isConvexBody_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : IsConvexBody Ω :=
  mem_planarAdmissibleSet_iff_isConvexBody.mp hΩ

/-- Every set in `planarAdmissibleSet` has nonempty interior. -/
theorem nonempty_interior_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    (interior Ω).Nonempty := (isConvexBody_of_mem_planarAdmissibleSet hΩ).nonempty_interior

/-- Every set in `planarAdmissibleSet` is nonempty. -/
theorem nonempty_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : Ω.Nonempty :=
  (isConvexBody_of_mem_planarAdmissibleSet hΩ).nonempty

/-- Every set in `planarAdmissibleSet` is closed. -/
theorem isClosed_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : IsClosed Ω :=
  (isConvexBody_of_mem_planarAdmissibleSet hΩ).isClosed

/-- Every set in `planarAdmissibleSet` is bounded. -/
theorem isBounded_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    Bornology.IsBounded Ω := (isConvexBody_of_mem_planarAdmissibleSet hΩ).isBounded

/-- Every set in `planarAdmissibleSet` is Borel measurable. -/
theorem measurableSet_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    MeasurableSet Ω := (isConvexBody_of_mem_planarAdmissibleSet hΩ).measurableSet

/-- Every set in `planarAdmissibleSet` has nonempty topological boundary. -/
theorem frontier_nonempty_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    (frontier Ω).Nonempty := (isConvexBody_of_mem_planarAdmissibleSet hΩ).frontier_nonempty

/-- The topological boundary of any set in `planarAdmissibleSet` is compact. -/
theorem isCompact_frontier_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    IsCompact (frontier Ω) := (isConvexBody_of_mem_planarAdmissibleSet hΩ).isCompact_frontier

/-- Every set in `planarAdmissibleSet` equals the convex hull of its boundary. -/
theorem convexHull_frontier_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    convexHull ℝ (frontier Ω) = Ω :=
  (isConvexBody_of_mem_planarAdmissibleSet hΩ).convexHull_frontier

/-- Bundle an admissible planar set `Ω ∈ planarAdmissibleSet` as a `ConvexBody` in
`EuclideanSpace ℝ (Fin 2)`. -/
def toPlanarConvexBody (hΩ : Ω ∈ planarAdmissibleSet) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  (isConvexBody_of_mem_planarAdmissibleSet hΩ).toConvexBody

/-- Definitional unfolding of `toPlanarConvexBody`. -/
theorem toPlanarConvexBody_def (hΩ : Ω ∈ planarAdmissibleSet) :
    toPlanarConvexBody hΩ = (isConvexBody_of_mem_planarAdmissibleSet hΩ).toConvexBody := (rfl)

@[simp, grind =]
theorem coe_toPlanarConvexBody (hΩ : Ω ∈ planarAdmissibleSet) :
    (toPlanarConvexBody hΩ : Set (EuclideanSpace ℝ (Fin 2))) = Ω := (rfl)

@[simp, grind =]
theorem mem_toPlanarConvexBody (hΩ : Ω ∈ planarAdmissibleSet) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toPlanarConvexBody hΩ ↔ x ∈ Ω := Iff.rfl

private noncomputable def euclideanFinTwoEquivComplex :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  ({ toFun := fun x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
     map_add' := fun x y ↦ by simp only [PiLp.add_apply]; push_cast; ring
     map_smul' := fun r x ↦ by
       simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
       push_cast; ring
     invFun := fun z ↦ z.re • EuclideanSpace.single 0 1 + z.im • EuclideanSpace.single 1 1
     left_inv := fun x ↦ by ext i; fin_cases i <;> simp
     right_inv := fun z ↦ by apply Complex.ext <;> simp } :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv

/-- The boundary `frontier Ω` of every admissible set `Ω ∈ planarAdmissibleSet` is a Jordan
curve. -/
theorem isJordanCurve_frontier_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    TauCeti.IsJordanCurve (frontier Ω) := by
  let e := euclideanFinTwoEquivComplex
  have hconv : Convex ℝ (e.toHomeomorph '' Ω) :=
    (convex_of_mem_planarAdmissibleSet hΩ).linear_image e.toLinearMap
  have hint : (interior (e.toHomeomorph '' Ω)).Nonempty := by
    rw [← e.toHomeomorph.image_interior]
    exact (nonempty_interior_of_mem_planarAdmissibleSet hΩ).image e.toHomeomorph
  have hbd : Bornology.IsBounded (e.toHomeomorph '' Ω) :=
    ((isCompact_of_mem_planarAdmissibleSet hΩ).image e.continuous).isBounded
  have hJ := TauCeti.isJordanCurve_frontier_of_convex hconv hint hbd
  rw [← e.toHomeomorph.image_frontier] at hJ
  exact (TauCeti.isJordanCurve_image_homeomorph_iff e.toHomeomorph).mp hJ

private lemma euclideanHausdorffMeasure_two_eq_volume (s : Set (EuclideanSpace ℝ (Fin 2))) :
    μHE[2] s = volume s := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- Every set in `planarAdmissibleSet` has finite two-dimensional Hausdorff measure. -/
theorem area_ne_top_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : μHE[2] Ω ≠ ⊤ := by
  rw [euclideanHausdorffMeasure_two_eq_volume]
  exact (isConvexBody_of_mem_planarAdmissibleSet hΩ).volume_ne_top

/-- Every set in `planarAdmissibleSet` has strictly positive real area. -/
theorem area_pos_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    0 < (μHE[2] Ω).toReal := by
  rw [euclideanHausdorffMeasure_two_eq_volume]
  exact (isConvexBody_of_mem_planarAdmissibleSet hΩ).volumeReal_pos

/-- Every set in `planarAdmissibleSet` has finite boundary length `μHE[1] (frontier Ω)`. -/
theorem perimeter_lt_top_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    μHE[1] (frontier Ω) < ⊤ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [← hfin, ← (convex_of_mem_planarAdmissibleSet
    hΩ).perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior
    (nonempty_interior_of_mem_planarAdmissibleSet hΩ)]
  exact (convex_of_mem_planarAdmissibleSet hΩ).perimeter_lt_top
    (isBounded_of_mem_planarAdmissibleSet hΩ)

/-- Every set in `planarAdmissibleSet` has strictly positive real perimeter. -/
theorem perimeter_pos_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    0 < (μHE[1] (frontier Ω)).toReal := by
  have hpos : 0 < μHE[1] (frontier Ω) := by
    rw [Measure.euclideanHausdorffMeasure_one]
    exact (isJordanCurve_frontier_of_mem_planarAdmissibleSet hΩ).hausdorffMeasure_pos
  exact ENNReal.toReal_pos hpos.ne' (perimeter_lt_top_of_mem_planarAdmissibleSet hΩ).ne

/-- For any admissible planar convex set `Ω`, twice the diameter of `Ω` is at most its perimeter
`(μHE[1] (frontier Ω)).toReal`. -/
theorem two_mul_diam_le_perimeter_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    2 * Metric.diam Ω ≤ (μHE[1] (frontier Ω)).toReal := by
  have hJ := isJordanCurve_frontier_of_mem_planarAdmissibleSet hΩ
  have hediam : 2 * Metric.ediam Ω ≤ μHE[1] (frontier Ω) := by
    calc 2 * Metric.ediam Ω
        = 2 * Metric.ediam (convexHull ℝ (frontier Ω)) := by
          rw [convexHull_frontier_of_mem_planarAdmissibleSet hΩ]
      _ = 2 * Metric.ediam (frontier Ω) := by rw [convexHull_ediam]
      _ ≤ μH[1] (frontier Ω) := hJ.two_mul_ediam_le_hausdorffMeasure
      _ = μHE[1] (frontier Ω) := by rw [Measure.euclideanHausdorffMeasure_one]
  have hle := ENNReal.toReal_mono (perimeter_lt_top_of_mem_planarAdmissibleSet hΩ).ne hediam
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← Metric.diam] at hle

/-- Every admissible planar convex set `Ω` has strictly positive diameter. -/
theorem diam_pos_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) : 0 < Metric.diam Ω := by
  have hJ := isJordanCurve_frontier_of_mem_planarAdmissibleSet hΩ
  have hsub : frontier Ω ⊆ Ω := (isClosed_of_mem_planarAdmissibleSet hΩ).frontier_subset
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hJ.not_subsingleton
  exact lt_of_lt_of_le (dist_pos.mpr hxy)
    (Metric.dist_le_diam_of_mem (isBounded_of_mem_planarAdmissibleSet hΩ) (hsub hx) (hsub hy))

/-- Positive witness: every closed ball of positive radius in `EuclideanSpace ℝ (Fin 2)` belongs to
`planarAdmissibleSet`. -/
theorem closedBall_mem_planarAdmissibleSet (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall c r ∈ planarAdmissibleSet :=
  mem_planarAdmissibleSet_iff_isConvexBody.mpr (isConvexBody_closedBall c hr)

/-- Positive witness: the closed unit square `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)` belongs to
`planarAdmissibleSet`. -/
theorem unitSquare_mem_planarAdmissibleSet :
    (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∈
      planarAdmissibleSet := by
  rw [mem_planarAdmissibleSet_iff_isConvexBody, isConvexBody_iff]
  refine ⟨ConvexBody.unitSquareEuclideanFinTwo.convex,
    ConvexBody.unitSquareEuclideanFinTwo.isCompact, ⟨0, ?_⟩⟩
  rw [mem_interior_iff_mem_nhds]
  refine Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [ConvexBody.coe_unitSquareEuclideanFinTwo, Set.mem_ofPred_eq]
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  rw [abs_le] at h0 h1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Negative witness (dimension $0$): no singleton belongs to `planarAdmissibleSet`. -/
theorem singleton_notMem_planarAdmissibleSet (x : EuclideanSpace ℝ (Fin 2)) :
    ({x} : Set (EuclideanSpace ℝ (Fin 2))) ∉ planarAdmissibleSet :=
  mem_planarAdmissibleSet_iff_isConvexBody.not.mpr (not_isConvexBody_singleton x)

/-- Negative witness: `{0}` does not belong to `planarAdmissibleSet`. -/
theorem singleton_zero_notMem_planarAdmissibleSet :
    ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∉ planarAdmissibleSet :=
  singleton_notMem_planarAdmissibleSet 0

/-- Negative witness (dimension $1$): the closed unit segment from `0` to `e_0` is compact and
convex, yet does not belong to `planarAdmissibleSet` because its interior is empty. -/
theorem segment_zero_single_notMem_planarAdmissibleSet :
    segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) ∉ planarAdmissibleSet := by
  rw [mem_planarAdmissibleSet_iff_isConvexBody, isConvexBody_iff]
  rintro ⟨-, -, x, hx⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : x + (r / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    linarith
  have hcoord1 : ∀ z ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1),
      z 1 = 0 := by rintro z ⟨a, b, -, -, -, rfl⟩; simp
  have h1 := hcoord1 _ hmem
  have h2 := hcoord1 x (interior_subset hx)
  simp [h2] at h1
  linarith

/-- Negative witness (non-compactness): no open ball of positive radius belongs to
`planarAdmissibleSet`, despite being convex and having Hausdorff dimension `2`. -/
theorem ball_notMem_planarAdmissibleSet (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    Metric.ball c r ∉ planarAdmissibleSet := by
  intro hmem
  have hclosed : IsClosed (Metric.ball c r) := (isCompact_of_mem_planarAdmissibleSet hmem).isClosed
  have heq : Metric.closedBall c r = Metric.ball c r := by
    rw [← closure_ball c hr.ne', hclosed.closure_eq]
  have hp_cl : c + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, PiLp.norm_single, norm_one, mul_one]
  have hp_ball : c + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Metric.ball c r := heq ▸ hp_cl
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le, PiLp.norm_single, norm_one, mul_one] at hp_ball
  exact lt_irrefl r hp_ball

/-- Negative witness: the open unit ball `Metric.ball 0 1` does not belong to
`planarAdmissibleSet`. -/
theorem ball_zero_one_notMem_planarAdmissibleSet :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∉ planarAdmissibleSet :=
  ball_notMem_planarAdmissibleSet 0 zero_lt_one

/-- Negative witness (non-convexity, finite): the two-point set `{0, e_0}` is compact, yet does not
belong to `planarAdmissibleSet` because it is not convex. -/
theorem pair_zero_single_notMem_planarAdmissibleSet :
    ({0, EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin 2))) ∉ planarAdmissibleSet := by
  intro hmem
  have hmid := (convex_of_mem_planarAdmissibleSet hmem)
    (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ _ by simp)
    (show EuclideanSpace.single 0 1 ∈ _ by simp)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with h0 | h1
  · have hc := congrFun (congrArg (⇑) h0) 0; simp at hc
  · have hc := congrFun (congrArg (⇑) h1) 0; simp at hc

/-- Negative witness (non-convexity, Hausdorff dimension `2`): the compact annulus
`closedBall 0 2 \ ball 0 1` has nonempty interior (hence Hausdorff dimension `2`) and is compact,
yet does not belong to `planarAdmissibleSet` because it is not convex. -/
theorem annulus_notMem_planarAdmissibleSet :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 1 ∉ planarAdmissibleSet := by
  intro hmem
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hp : (3 / 2 : ℝ) • e₀ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 1 := by
    simp [e₀, Metric.mem_closedBall, Metric.mem_ball, norm_smul, PiLp.norm_single]; norm_num
  have hq : -(3 / 2 : ℝ) • e₀ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 1 := by
    simp [e₀, Metric.mem_closedBall, Metric.mem_ball, norm_smul, PiLp.norm_single]; norm_num
  have hmid := (convex_of_mem_planarAdmissibleSet hmem) hp hq
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • ((3 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • (-(3 / 2 : ℝ) • e₀) = 0 := by
    module
  rw [hzero] at hmid
  exact hmid.2 (Metric.mem_ball_self zero_lt_one)

/-! ### 2. Energy Functionals & Symmetric-Difference Metric -/

/-- The average boundary-distance functional
$F_p(\Omega) = \int_\Omega \mathrm{dist}(x, \partial\Omega)^p \, dx$ on subsets of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def averageDistTerm (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ x in Ω, Metric.infDist x (frontier Ω) ^ p

/-- Definitional unfolding of `averageDistTerm`. -/
theorem averageDistTerm_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    averageDistTerm p Ω = ∫ x in Ω, Metric.infDist x (frontier Ω) ^ p := (rfl)

/-- For `0 ≤ p` and any compact subset `Ω` of `EuclideanSpace ℝ (Fin 2)`, the integrand
`x ↦ Metric.infDist x (frontier Ω) ^ p` is Lebesgue integrable on `Ω`. -/
theorem integrableOn_infDist_frontier_rpow {p : ℝ} (hp : 0 ≤ p) (hΩ : IsCompact Ω) :
    IntegrableOn (fun x ↦ Metric.infDist x (frontier Ω) ^ p) Ω volume :=
  ((Metric.continuous_infDist_pt (frontier Ω)).rpow_const fun _ ↦ Or.inr hp).continuousOn
    |>.integrableOn_compact hΩ

/-- The average boundary-distance term `averageDistTerm p Ω` is nonnegative. -/
theorem averageDistTerm_nonneg (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ averageDistTerm p Ω :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg p

/-- For `0 ≤ p` and any admissible planar convex set `Ω ∈ planarAdmissibleSet`, the average
boundary-distance term `averageDistTerm p Ω` is strictly positive. -/
theorem averageDistTerm_pos_of_mem_planarAdmissibleSet {p : ℝ} (hp : 0 ≤ p)
    (hΩ : Ω ∈ planarAdmissibleSet) : 0 < averageDistTerm p Ω := by
  obtain ⟨x₀, hx₀⟩ := nonempty_interior_of_mem_planarAdmissibleSet hΩ
  obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  set r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have h2r : 2 * r = R := by dsimp [r]; ring
  have hsub : Metric.closedBall x₀ r ⊆ Ω :=
    ((Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hball).trans interior_subset
  have hbound : ∀ x ∈ Metric.closedBall x₀ r, r ^ p ≤ Metric.infDist x (frontier Ω) ^ p := by
    intro x hx
    refine Real.rpow_le_rpow hr_pos.le
      ((Metric.le_infDist (frontier_nonempty_of_mem_planarAdmissibleSet hΩ)).mpr fun y hy ↦ ?_) hp
    have hy_not_ball : y ∉ Metric.ball x₀ R := fun hyb ↦ hy.2 (hball hyb)
    rw [Metric.mem_ball, dist_comm, not_lt] at hy_not_ball
    rw [Metric.mem_closedBall, dist_comm] at hx
    linarith [dist_triangle x₀ x y]
  have hint_Ω := integrableOn_infDist_frontier_rpow hp (isCompact_of_mem_planarAdmissibleSet hΩ)
  have hint_B : IntegrableOn (fun _ ↦ r ^ p) (Metric.closedBall x₀ r) volume :=
    integrableOn_const (hs := (isCompact_closedBall x₀ r).measure_lt_top.ne)
  calc 0 < volume.real (Metric.closedBall x₀ r) * r ^ p :=
        mul_pos (isConvexBody_closedBall x₀ hr_pos).volumeReal_pos (Real.rpow_pos_of_pos hr_pos p)
    _ = ∫ _ in Metric.closedBall x₀ r, r ^ p := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Metric.closedBall x₀ r, Metric.infDist x (frontier Ω) ^ p :=
        setIntegral_mono_on hint_B (hint_Ω.mono_set hsub) measurableSet_closedBall hbound
    _ ≤ ∫ x in Ω, Metric.infDist x (frontier Ω) ^ p :=
        setIntegral_mono_set hint_Ω
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg p)
          (Eventually.of_forall hsub)
    _ = averageDistTerm p Ω := (rfl)

/-- The perimeter-to-area ratio $\mathcal{H}^1(\partial\Omega) / \mathcal{H}^2(\Omega)$. -/
noncomputable def perimeterAreaRatio (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (μHE[1] (frontier Ω)).toReal / (μHE[2] Ω).toReal

/-- Definitional unfolding of `perimeterAreaRatio`. -/
theorem perimeterAreaRatio_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    perimeterAreaRatio Ω = (μHE[1] (frontier Ω)).toReal / (μHE[2] Ω).toReal := (rfl)

/-- The perimeter-to-area ratio is nonnegative. -/
theorem perimeterAreaRatio_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ perimeterAreaRatio Ω := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For every `Ω ∈ planarAdmissibleSet`, `perimeterAreaRatio Ω` is strictly positive. -/
theorem perimeterAreaRatio_pos_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    0 < perimeterAreaRatio Ω :=
  div_pos (perimeter_pos_of_mem_planarAdmissibleSet hΩ) (area_pos_of_mem_planarAdmissibleSet hΩ)

/-- The penalized average-distance energy functional $E_{p,\lambda}(\Omega) =
\int_\Omega \mathrm{dist}(x, \partial\Omega)^p \, dx + \lambda P(\Omega)/|\Omega|$. -/
noncomputable def penalizedAvgDistEnergy (p lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  averageDistTerm p Ω + lam * perimeterAreaRatio Ω

/-- Definitional unfolding of `penalizedAvgDistEnergy`. -/
theorem penalizedAvgDistEnergy_def (p lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    penalizedAvgDistEnergy p lam Ω = averageDistTerm p Ω + lam * perimeterAreaRatio Ω := (rfl)

/-- When `0 ≤ lam`, `penalizedAvgDistEnergy p lam Ω` is nonnegative. -/
theorem penalizedAvgDistEnergy_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (p : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ penalizedAvgDistEnergy p lam Ω :=
  add_nonneg (averageDistTerm_nonneg p Ω) (mul_nonneg hlam (perimeterAreaRatio_nonneg Ω))

/-- For `0 ≤ p`, `0 < lam`, and `Ω ∈ planarAdmissibleSet`, `penalizedAvgDistEnergy p lam Ω > 0`. -/
theorem penalizedAvgDistEnergy_pos_of_mem_planarAdmissibleSet {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 < lam) (hΩ : Ω ∈ planarAdmissibleSet) : 0 < penalizedAvgDistEnergy p lam Ω :=
  add_pos (averageDistTerm_pos_of_mem_planarAdmissibleSet hp hΩ)
    (mul_pos hlam (perimeterAreaRatio_pos_of_mem_planarAdmissibleSet hΩ))

/-- The generalized penalized energy $E_{p,\lambda}^{\alpha,\beta}(\Omega)$. -/
noncomputable def generalizedPenalizedEnergy (p lam α β : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  averageDistTerm p Ω + lam * (μHE[1] (frontier Ω)).toReal ^ α / (μHE[2] Ω).toReal ^ β

/-- Definitional unfolding of `generalizedPenalizedEnergy`. -/
theorem generalizedPenalizedEnergy_def (p lam α β : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    generalizedPenalizedEnergy p lam α β Ω =
      averageDistTerm p Ω + lam * (μHE[1] (frontier Ω)).toReal ^ α / (μHE[2] Ω).toReal ^ β := (rfl)

/-- At `α = 1` and `β = 1`, `generalizedPenalizedEnergy` reduces to `penalizedAvgDistEnergy`. -/
@[simp, grind =]
theorem generalizedPenalizedEnergy_one_one (p lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    generalizedPenalizedEnergy p lam 1 1 Ω = penalizedAvgDistEnergy p lam Ω := by
  rw [generalizedPenalizedEnergy_def, penalizedAvgDistEnergy_def, perimeterAreaRatio_def,
    Real.rpow_one, Real.rpow_one, mul_div_assoc]

/-- The symmetric-difference pseudometric $d(\Omega_1, \Omega_2) = \mathcal{H}^2(\Omega_1 \triangle
\Omega_2)$ on planar sets. -/
noncomputable def symmDiffDist (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (μHE[2] (symmDiff Ω₁ Ω₂)).toReal

/-- Definitional unfolding of `symmDiffDist`. -/
theorem symmDiffDist_def (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    symmDiffDist Ω₁ Ω₂ = (μHE[2] (symmDiff Ω₁ Ω₂)).toReal := (rfl)

/-- `symmDiffDist Ω₁ Ω₂` equals the real Lebesgue measure `volume.real (symmDiff Ω₁ Ω₂)`. -/
theorem symmDiffDist_eq_volume_real (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    symmDiffDist Ω₁ Ω₂ = volume.real (symmDiff Ω₁ Ω₂) := by
  rw [symmDiffDist_def, euclideanHausdorffMeasure_two_eq_volume, Measure.real]

@[simp, grind =]
theorem symmDiffDist_self (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    symmDiffDist Ω Ω = 0 := by simp [symmDiffDist_def]

/-- Symmetry of `symmDiffDist`. -/
theorem symmDiffDist_comm (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    symmDiffDist Ω₁ Ω₂ = symmDiffDist Ω₂ Ω₁ := by
  rw [symmDiffDist_def, symmDiffDist_def, symmDiff_comm]

/-- Nonnegativity of `symmDiffDist`. -/
theorem symmDiffDist_nonneg (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ symmDiffDist Ω₁ Ω₂ := ENNReal.toReal_nonneg

/-- Triangle inequality for `symmDiffDist` under finite symmetric-difference measures. -/
theorem symmDiffDist_triangle (h₁₂ : μHE[2] (symmDiff Ω₁ Ω₂) ≠ ⊤)
    (h₂₃ : μHE[2] (symmDiff Ω₂ Ω₃) ≠ ⊤) :
    symmDiffDist Ω₁ Ω₃ ≤ symmDiffDist Ω₁ Ω₂ + symmDiffDist Ω₂ Ω₃ := by
  rw [symmDiffDist_def, symmDiffDist_def, symmDiffDist_def, ← ENNReal.toReal_add h₁₂ h₂₃]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁₂, h₂₃⟩)
    ((measure_mono (symmDiff_triangle Ω₁ Ω₂ Ω₃)).trans (measure_union_le _ _))

/-- Bounded sets have finite symmetric-difference measure. -/
theorem symmDiff_measure_ne_top_of_isBounded (h₁ : Bornology.IsBounded Ω₁)
    (h₂ : Bornology.IsBounded Ω₂) : μHE[2] (symmDiff Ω₁ Ω₂) ≠ ⊤ := by
  rw [euclideanHausdorffMeasure_two_eq_volume]
  exact ((measure_mono symmDiff_subset_union).trans_lt (h₁.union h₂).measure_lt_top).ne

/-- Triangle inequality for `symmDiffDist` on bounded planar sets. -/
theorem symmDiffDist_triangle_of_isBounded (h₁ : Bornology.IsBounded Ω₁)
    (h₂ : Bornology.IsBounded Ω₂) (h₃ : Bornology.IsBounded Ω₃) :
    symmDiffDist Ω₁ Ω₃ ≤ symmDiffDist Ω₁ Ω₂ + symmDiffDist Ω₂ Ω₃ :=
  symmDiffDist_triangle (symmDiff_measure_ne_top_of_isBounded h₁ h₂)
    (symmDiff_measure_ne_top_of_isBounded h₂ h₃)

/-- Triangle inequality for `symmDiffDist` on `planarAdmissibleSet`. -/
theorem symmDiffDist_triangle_of_mem_planarAdmissibleSet (h₁ : Ω₁ ∈ planarAdmissibleSet)
    (h₂ : Ω₂ ∈ planarAdmissibleSet) (h₃ : Ω₃ ∈ planarAdmissibleSet) :
    symmDiffDist Ω₁ Ω₃ ≤ symmDiffDist Ω₁ Ω₂ + symmDiffDist Ω₂ Ω₃ :=
  symmDiffDist_triangle_of_isBounded (isBounded_of_mem_planarAdmissibleSet h₁)
    (isBounded_of_mem_planarAdmissibleSet h₂) (isBounded_of_mem_planarAdmissibleSet h₃)

/-! ### 3. Minimizers, Infimum & Minimizing Sequences -/

/-- The infimum $\inf_{\Omega \in \mathcal{A}} E_{p,\lambda}(\Omega)$ over `planarAdmissibleSet`. -/
noncomputable def minPenalizedAvgDistEnergy (p lam : ℝ) : ℝ :=
  sInf (penalizedAvgDistEnergy p lam '' planarAdmissibleSet)

/-- Definitional unfolding of `minPenalizedAvgDistEnergy`. -/
theorem minPenalizedAvgDistEnergy_def (p lam : ℝ) :
    minPenalizedAvgDistEnergy p lam =
      sInf (penalizedAvgDistEnergy p lam '' planarAdmissibleSet) := (rfl)

/-- `planarAdmissibleSet` is nonempty (witnessed by the closed unit disk). -/
theorem planarAdmissibleSet_nonempty : planarAdmissibleSet.Nonempty :=
  ⟨Metric.closedBall 0 1, closedBall_mem_planarAdmissibleSet 0 zero_lt_one⟩

/-- For `0 ≤ p` and `0 ≤ lam`, the image of `planarAdmissibleSet` under
`penalizedAvgDistEnergy p lam` is bounded below (by `0`). -/
theorem bddBelow_image_penalizedAvgDistEnergy {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    BddBelow (penalizedAvgDistEnergy p lam '' planarAdmissibleSet) := by
  refine ⟨0, ?_⟩; rintro _ ⟨Ω, hΩ, rfl⟩
  exact add_nonneg (averageDistTerm_pos_of_mem_planarAdmissibleSet hp hΩ).le
    (mul_nonneg hlam (perimeterAreaRatio_pos_of_mem_planarAdmissibleSet hΩ).le)

/-- For `0 ≤ p` and `0 ≤ lam`, `minPenalizedAvgDistEnergy p lam` is nonnegative. -/
theorem minPenalizedAvgDistEnergy_nonneg {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    0 ≤ minPenalizedAvgDistEnergy p lam := by
  refine le_csInf (planarAdmissibleSet_nonempty.image _) ?_; rintro _ ⟨Ω, hΩ, rfl⟩
  exact add_nonneg (averageDistTerm_pos_of_mem_planarAdmissibleSet hp hΩ).le
    (mul_nonneg hlam (perimeterAreaRatio_pos_of_mem_planarAdmissibleSet hΩ).le)

/-- For `0 ≤ p`, `0 ≤ lam`, and any admissible set `Ω ∈ planarAdmissibleSet`,
`minPenalizedAvgDistEnergy p lam ≤ penalizedAvgDistEnergy p lam Ω`. -/
theorem minPenalizedAvgDistEnergy_le_of_mem {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam)
    (hΩ : Ω ∈ planarAdmissibleSet) :
    minPenalizedAvgDistEnergy p lam ≤ penalizedAvgDistEnergy p lam Ω :=
  csInf_le (bddBelow_image_penalizedAvgDistEnergy hp hlam) ⟨Ω, hΩ, rfl⟩

/-- A planar set `Ω` is a minimizer of $E_{p,\lambda}$ over `planarAdmissibleSet`. -/
def IsEnergyMinimizer (p lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Ω ∈ planarAdmissibleSet ∧ IsMinOn (penalizedAvgDistEnergy p lam) planarAdmissibleSet Ω

/-- Definitional unfolding of `IsEnergyMinimizer`. -/
theorem isEnergyMinimizer_def (p lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsEnergyMinimizer p lam Ω ↔
      Ω ∈ planarAdmissibleSet ∧
        IsMinOn (penalizedAvgDistEnergy p lam) planarAdmissibleSet Ω := Iff.rfl

@[simp, grind =]
theorem isEnergyMinimizer_iff {p lam : ℝ} :
    IsEnergyMinimizer p lam Ω ↔
      Ω ∈ planarAdmissibleSet ∧
        IsMinOn (penalizedAvgDistEnergy p lam) planarAdmissibleSet Ω := Iff.rfl

/-- Every energy minimizer belongs to `planarAdmissibleSet`. -/
theorem IsEnergyMinimizer.mem_planarAdmissibleSet {p lam : ℝ}
    (hmin : IsEnergyMinimizer p lam Ω) : Ω ∈ planarAdmissibleSet := hmin.1

/-- Every energy minimizer satisfies `IsMinOn` on `planarAdmissibleSet`. -/
theorem IsEnergyMinimizer.isMinOn {p lam : ℝ} (hmin : IsEnergyMinimizer p lam Ω) :
    IsMinOn (penalizedAvgDistEnergy p lam) planarAdmissibleSet Ω := hmin.2

/-- An energy minimizer has energy at most that of any competitor in `planarAdmissibleSet`. -/
theorem IsEnergyMinimizer.le_of_mem {p lam : ℝ} (hmin : IsEnergyMinimizer p lam Ω)
    (hΩ' : Ω' ∈ planarAdmissibleSet) :
    penalizedAvgDistEnergy p lam Ω ≤ penalizedAvgDistEnergy p lam Ω' :=
  isMinOn_iff.mp hmin.2 Ω' hΩ'

/-- For `0 ≤ p` and `0 ≤ lam`, the energy of any minimizer equals `minPenalizedAvgDistEnergy`. -/
theorem IsEnergyMinimizer.energy_eq_min {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam)
    (hmin : IsEnergyMinimizer p lam Ω) :
    penalizedAvgDistEnergy p lam Ω = minPenalizedAvgDistEnergy p lam := by
  refine le_antisymm (le_csInf (planarAdmissibleSet_nonempty.image _) ?_)
    (minPenalizedAvgDistEnergy_le_of_mem hp hlam hmin.1)
  rintro _ ⟨_, hΩ', rfl⟩; exact hmin.le_of_mem hΩ'

/-- Characterization of `IsEnergyMinimizer` by attaining `minPenalizedAvgDistEnergy`. -/
theorem isEnergyMinimizer_iff_energy_eq_min {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    IsEnergyMinimizer p lam Ω ↔
      Ω ∈ planarAdmissibleSet ∧
        penalizedAvgDistEnergy p lam Ω = minPenalizedAvgDistEnergy p lam :=
  ⟨fun h ↦ ⟨h.1, h.energy_eq_min hp hlam⟩, fun ⟨hΩ, heq⟩ ↦ ⟨hΩ, isMinOn_iff.mpr fun _ hΩ' ↦
    heq.trans_le (minPenalizedAvgDistEnergy_le_of_mem hp hlam hΩ')⟩⟩

/-- Minimizing sequence predicate for `penalizedAvgDistEnergy p lam` on `planarAdmissibleSet`. -/
def IsMinimizingSeq (p lam : ℝ) (Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ n, Ωseq n ∈ planarAdmissibleSet) ∧
    Filter.Tendsto (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) Filter.atTop
      (𝓝 (minPenalizedAvgDistEnergy p lam))

/-- Definitional unfolding of `IsMinimizingSeq`. -/
theorem isMinimizingSeq_def (p lam : ℝ) (Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))) :
    IsMinimizingSeq p lam Ωseq ↔
      (∀ n, Ωseq n ∈ planarAdmissibleSet) ∧
        Filter.Tendsto (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) Filter.atTop
          (𝓝 (minPenalizedAvgDistEnergy p lam)) := Iff.rfl

@[simp, grind =]
theorem isMinimizingSeq_iff {p lam : ℝ} {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} :
    IsMinimizingSeq p lam Ωseq ↔
      (∀ n, Ωseq n ∈ planarAdmissibleSet) ∧
        Filter.Tendsto (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) Filter.atTop
          (𝓝 (minPenalizedAvgDistEnergy p lam)) := Iff.rfl

/-- Every term of a minimizing sequence belongs to `planarAdmissibleSet`. -/
theorem IsMinimizingSeq.mem_planarAdmissibleSet {p lam : ℝ}
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : IsMinimizingSeq p lam Ωseq) (n : ℕ) :
    Ωseq n ∈ planarAdmissibleSet := hseq.1 n

/-- The energies along a minimizing sequence converge to `minPenalizedAvgDistEnergy p lam`. -/
theorem IsMinimizingSeq.tendsto_energy {p lam : ℝ}
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : IsMinimizingSeq p lam Ωseq) :
    Filter.Tendsto (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) Filter.atTop
      (𝓝 (minPenalizedAvgDistEnergy p lam)) := hseq.2

/-- Existence of a minimizing sequence in `planarAdmissibleSet` for `0 ≤ p` and `0 ≤ lam`. -/
theorem exists_isMinimizingSeq {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    ∃ Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)), IsMinimizingSeq p lam Ωseq := by
  have hstep : ∀ n : ℕ, ∃ Ω ∈ planarAdmissibleSet,
      penalizedAvgDistEnergy p lam Ω < minPenalizedAvgDistEnergy p lam + 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      have hlt : sInf (penalizedAvgDistEnergy p lam '' planarAdmissibleSet) <
          minPenalizedAvgDistEnergy p lam + 1 / ((n : ℝ) + 1) :=
        lt_add_of_pos_right (minPenalizedAvgDistEnergy p lam) (by positivity)
      obtain ⟨_, ⟨Ω, hΩ, rfl⟩, hΩ_lt⟩ :=
        exists_lt_of_csInf_lt (planarAdmissibleSet_nonempty.image _) hlt
      exact ⟨Ω, hΩ, hΩ_lt⟩
  choose Ωseq hΩ_mem hΩ_lt using hstep
  refine ⟨Ωseq, hΩ_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ minPenalizedAvgDistEnergy_le_of_mem hp hlam (hΩ_mem n)) (fun n ↦ (hΩ_lt n).le)⟩
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end

end Papers.arxiv_2201_10100

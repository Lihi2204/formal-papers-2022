/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Resistance Curvature of Euclidean Random Graphs (`arXiv:2201.06385v3`)

Formalization of the Euclidean random graph (ERG) resistance curvature model and boundary-layer
expectation analysis from Karel Devriendt and Renaud Lambiotte, *Discrete curvature on graphs from
the effective resistance* (`main_arXiv.tex`, `arXiv:2201.06385v3`),
independent of `Papers.arxiv_2201_06385.Basic`.

## Main declarations

- **Circular segment & planar overlap geometry (`EuclideanSpace ℝ (Fin 2)`)**:
  `circleSegmentArea`, `circleChordLength`, `boundaryOverlapArea`, `circleSegmentArea_neg_self`,
  `circleSegmentArea_self`, `circleSegmentArea_zero`, `circleSegmentArea_add_neg`,
  `circleSegmentArea_pos`, `hasDerivAt_circleSegmentArea`, `integral_circleChordLength`,
  `diskOverlapArea`, `upperHalfPlane`, `diskOverlapArea_upperHalfPlane_eq`.
- **ERG model & Slivnyak–Mecke expected degree**:
  `ergGraph`, `isGeometricGraphRealization_ergGraph`, `isUnitDiskGraph_ergGraph`,
  `plantedErgDegree`, `integral_ncard_pts_windowPoissonConfigMeasure`,
  `integral_plantedErgDegree_windowPoissonConfigMeasure`.
- **Heuristic resistance, sample curvature & Poisson expectation**:
  `heuristicResistance`, `sampleHeuristicCurvature`, `expectedHeuristicCurvatureFormula`,
  `integral_sampleHeuristicCurvature_poissonConfigMeasure`,
  `integral_sampleHeuristicCurvature_windowPoissonConfigMeasure_upperHalfPlane`.
- **Three curvature regimes, `D = 0` evaluation & non-vacuity witnesses**:
  `expectedHeuristicCurvatureFormula_bulk`, `expectedHeuristicCurvatureFormula_nearBoundary`,
  `expectedHeuristicCurvatureFormula_nearBoundary_neg`,
  `expectedHeuristicCurvatureFormula_boundary`, `expectedHeuristicCurvatureFormula_zero`,
  `expectedHeuristicCurvatureFormula_zero_pos`, `exists_erg_three_regimes_witness`,
  `exists_finiteWindow_geometricGraph_witness`.

## Source correspondence

* `main_arXiv.tex`:
  - Section 4.3 (`Resistance curvature for Euclidean random graphs`, lines 428–466):
    ERG ensemble on `𝔻`, heuristic effective resistance Equation (11),
    and boundary curvature expectation Equation (12).
  - Appendix E (`Resistance curvature in Euclidean random graphs`, lines 863–938):
    local flat-boundary overlap area Equation (25), circular segment identities,
    sample curvature Equation (26), expected curvature Equation (27),
    and the bulk, near-boundary, and boundary regimes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open Bornology EuclideanGeometry MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Circular Segment and Planar Half-Plane Overlap Geometry -/

section CircularSegment

/-- Area $A(t) = r^2 \arccos(t / r) - t \sqrt{r^2 - t^2}$ of the circular segment of a radius-$r$
disk cut off at signed height $t$. -/
noncomputable def circleSegmentArea (r t : ℝ) : ℝ :=
  r ^ 2 * Real.arccos (t / r) - t * Real.sqrt (r ^ 2 - t ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2201_06385.circleSegmentArea`. -/
lemma circleSegmentArea_def (r t : ℝ) :
    circleSegmentArea r t = r ^ 2 * Real.arccos (t / r) - t * Real.sqrt (r ^ 2 - t ^ 2) := by
  rfl

/-- Chord length $\lvert dA(t) \rvert = 2 \sqrt{r^2 - t^2}$ of a radius-$r$ disk at signed height
$t$. -/
noncomputable def circleChordLength (r t : ℝ) : ℝ :=
  2 * Real.sqrt (r ^ 2 - t ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2201_06385.circleChordLength`. -/
lemma circleChordLength_def (r t : ℝ) :
    circleChordLength r t = 2 * Real.sqrt (r ^ 2 - t ^ 2) := by
  rfl

/-- Local half-plane overlap area $S(D) = A(\max\{-r, -D\})$ for a radius-$r$ disk at distance
$D \ge 0$ from a flat boundary. -/
noncomputable def boundaryOverlapArea (r D : ℝ) : ℝ :=
  circleSegmentArea r (max (-r) (-D))

/-- Definitional unfolding of `Papers.arxiv_2201_06385.boundaryOverlapArea`. -/
lemma boundaryOverlapArea_def (r D : ℝ) :
    boundaryOverlapArea r D = circleSegmentArea r (max (-r) (-D)) := by
  rfl

/-- Continuity of `Papers.arxiv_2201_06385.circleSegmentArea r` on `ℝ`. -/
lemma continuous_circleSegmentArea (r : ℝ) : Continuous (circleSegmentArea r) := by
  unfold circleSegmentArea
  fun_prop

/-- Continuity of `Papers.arxiv_2201_06385.circleChordLength r` on `ℝ`. -/
lemma continuous_circleChordLength (r : ℝ) : Continuous (circleChordLength r) := by
  unfold circleChordLength
  fun_prop

/-- Nonnegativity of `Papers.arxiv_2201_06385.circleChordLength r t`. -/
lemma circleChordLength_nonneg (r t : ℝ) : 0 ≤ circleChordLength r t := by
  rw [circleChordLength_def]
  positivity

/-- For $0 < r$ and $t \le -r$, `circleSegmentArea r t` equals the full disk area $\pi r^2$. -/
lemma circleSegmentArea_of_le_neg {r t : ℝ} (hr : 0 < r) (ht : t ≤ -r) :
    circleSegmentArea r t = Real.pi * r ^ 2 := by
  have hdiv : t / r ≤ -1 := (div_le_iff₀ hr).mpr (by linarith)
  have hsq : r ^ 2 - t ^ 2 ≤ 0 := by nlinarith
  rw [circleSegmentArea_def, Real.arccos_of_le_neg_one hdiv, Real.sqrt_eq_zero_of_nonpos hsq]
  ring

/-- For $0 < r$ and $r \le t$, `circleSegmentArea r t` equals $0$. -/
lemma circleSegmentArea_of_le {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    circleSegmentArea r t = 0 := by
  have hdiv : 1 ≤ t / r := (one_le_div hr).mpr ht
  have hsq : r ^ 2 - t ^ 2 ≤ 0 := by nlinarith
  rw [circleSegmentArea_def, Real.arccos_of_one_le hdiv, Real.sqrt_eq_zero_of_nonpos hsq]
  ring

/-- At $t = -r$ (with $0 < r$), `circleSegmentArea r (-r) = \pi r^2`. -/
theorem circleSegmentArea_neg_self {r : ℝ} (hr : 0 < r) :
    circleSegmentArea r (-r) = Real.pi * r ^ 2 :=
  circleSegmentArea_of_le_neg hr le_rfl

/-- At $t = r$ (with $0 < r$), `circleSegmentArea r r = 0`. -/
theorem circleSegmentArea_self {r : ℝ} (hr : 0 < r) :
    circleSegmentArea r r = 0 :=
  circleSegmentArea_of_le hr le_rfl

/-- At $t = 0$, `circleSegmentArea r 0 = \pi r^2 / 2`. -/
theorem circleSegmentArea_zero (r : ℝ) :
    circleSegmentArea r 0 = Real.pi * r ^ 2 / 2 := by
  rw [circleSegmentArea_def, zero_div, Real.arccos_zero, zero_mul, sub_zero]
  ring

/-- Symmetry identity $A(t) + A(-t) = \pi r^2$ for all $t \in [-r, r]$ (indeed all
$t \in \mathbb{R}$). -/
theorem circleSegmentArea_add_neg (r t : ℝ) :
    circleSegmentArea r t + circleSegmentArea r (-t) = Real.pi * r ^ 2 := by
  rw [circleSegmentArea_def, circleSegmentArea_def, neg_div, Real.arccos_neg, neg_sq]
  ring

/-- For $0 < r$ and $t \le 0$, `circleSegmentArea r t \ge \pi r^2 / 2`. -/
lemma circleSegmentArea_ge_half_of_nonpos {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0) :
    Real.pi * r ^ 2 / 2 ≤ circleSegmentArea r t := by
  have hdiv : t / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hr.le
  have harc : Real.pi / 2 ≤ Real.arccos (t / r) := Real.pi_div_two_le_arccos.mpr hdiv
  have hmul : 0 ≤ -t * Real.sqrt (r ^ 2 - t ^ 2) :=
    mul_nonneg (neg_nonneg.mpr ht) (Real.sqrt_nonneg _)
  rw [circleSegmentArea_def]
  have h1 : Real.pi * r ^ 2 / 2 ≤ r ^ 2 * Real.arccos (t / r) := by
    nlinarith [sq_nonneg r]
  linarith

/-- Derivative $\frac{d}{dt} A(t) = -2\sqrt{r^2 - t^2}$ on $(-r, r)$ for $0 < r$. -/
theorem hasDerivAt_circleSegmentArea {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-r) r) :
    HasDerivAt (circleSegmentArea r) (-circleChordLength r t) t := by
  have hne1 : t / r ≠ -1 := by
    intro h
    have : t = -r := by
      have := congrArg (· * r) h
      field_simp [hr.ne'] at this
      linarith
    linarith [ht.1]
  have hne2 : t / r ≠ 1 := by
    intro h
    have : t = r := by
      have := congrArg (· * r) h
      field_simp [hr.ne'] at this
      linarith
    linarith [ht.2]
  have hsub_pos : 0 < r ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have harc : HasDerivAt (fun s ↦ Real.arccos (s / r))
      (-(1 / Real.sqrt (1 - (t / r) ^ 2)) * (1 / r)) t := by
    change HasDerivAt (Real.arccos ∘ fun s : ℝ ↦ id s / r) _ t
    exact (Real.hasDerivAt_arccos hne1 hne2).comp t ((hasDerivAt_id t).div_const r)
  have hsq_deriv : HasDerivAt (fun s ↦ r ^ 2 - s ^ 2) (-2 * t) t :=
    ((hasDerivAt_const t (r ^ 2)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (r ^ 2 - s ^ 2))
      ((-2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2))) t :=
    hsq_deriv.sqrt hsub_pos.ne'
  have hterm2 : HasDerivAt (fun s ↦ s * Real.sqrt (r ^ 2 - s ^ 2))
      (1 * Real.sqrt (r ^ 2 - t ^ 2) + t * ((-2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2)))) t :=
    (hasDerivAt_id t).mul hsqrt
  have hcomb : HasDerivAt (circleSegmentArea r)
      (r ^ 2 * (-(1 / Real.sqrt (1 - (t / r) ^ 2)) * (1 / r)) -
        (1 * Real.sqrt (r ^ 2 - t ^ 2) + t * ((-2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2))))) t := by
    have heq : circleSegmentArea r =
        fun s ↦ r ^ 2 * Real.arccos (s / r) - s * Real.sqrt (r ^ 2 - s ^ 2) :=
      funext (circleSegmentArea_def r)
    rw [heq]
    exact (harc.const_mul (r ^ 2)).fun_sub hterm2
  refine hcomb.congr_deriv ?_
  have hsqrt_div : Real.sqrt (1 - (t / r) ^ 2) = Real.sqrt (r ^ 2 - t ^ 2) / r := by
    have h1 : 1 - (t / r) ^ 2 = (r ^ 2 - t ^ 2) / r ^ 2 := by
      field_simp [hr.ne']
    rw [h1, Real.sqrt_div hsub_pos.le, Real.sqrt_sq hr.le]
  have hsq_sqrt : Real.sqrt (r ^ 2 - t ^ 2) ^ 2 = r ^ 2 - t ^ 2 := Real.sq_sqrt hsub_pos.le
  have hpos_sqrt : Real.sqrt (r ^ 2 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  rw [hsqrt_div, circleChordLength_def]
  field_simp [hr.ne', hpos_sqrt]
  linarith [hsq_sqrt]

/-- Fundamental theorem of calculus for `circleChordLength`: for $0 < r$ and
$-r \le a \le b \le r$, $\int_a^b 2\sqrt{r^2 - t^2}\,dt = A(a) - A(b)$. -/
theorem integral_circleChordLength {r a b : ℝ} (hr : 0 < r) (ha : -r ≤ a) (hab : a ≤ b)
    (hb : b ≤ r) :
    ∫ t in a..b, circleChordLength r t = circleSegmentArea r a - circleSegmentArea r b := by
  have hcont : ContinuousOn (fun t ↦ -circleSegmentArea r t) (Icc a b) :=
    (continuous_circleSegmentArea r).neg.continuousOn
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t ↦ -circleSegmentArea r t)
      (circleChordLength r t) t := by
    intro t ht
    simpa only [neg_neg] using
      (hasDerivAt_circleSegmentArea hr ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).fun_neg
  have hint : IntervalIntegrable (circleChordLength r) volume a b :=
    (continuous_circleChordLength r).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  ring

/-- Strict anti-monotonicity of `circleSegmentArea r` on $[-r, r]$ for $0 < r$. -/
lemma strictAntiOn_circleSegmentArea {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (circleSegmentArea r) (Icc (-r) r) := by
  intro a ha b hb hab
  have hdiff : circleSegmentArea r a - circleSegmentArea r b =
      ∫ t in a..b, circleChordLength r t :=
    (integral_circleChordLength hr ha.1 hab.le hb.2).symm
  have hpos : 0 < ∫ t in a..b, circleChordLength r t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_circleChordLength r).intervalIntegrable a b) (fun t ht ↦ ?_) hab
    rw [circleChordLength_def]
    have hsub : 0 < r ^ 2 - t ^ 2 := by nlinarith [ha.1, hb.2, ht.1, ht.2]
    positivity
  linarith

/-- Strict positivity $A(t) > 0$ for all $t < r$ when $0 < r$. -/
theorem circleSegmentArea_pos {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    0 < circleSegmentArea r t := by
  by_cases hle : t ≤ -r
  · rw [circleSegmentArea_of_le_neg hr hle]
    positivity
  · push Not at hle
    have hlt := strictAntiOn_circleSegmentArea hr ⟨hle.le, ht.le⟩ ⟨by linarith, le_rfl⟩ ht
    rwa [circleSegmentArea_self hr] at hlt

/-- For $0 < r$ and $r \le D$, `boundaryOverlapArea r D = \pi r^2`. -/
lemma boundaryOverlapArea_of_le {r D : ℝ} (hr : 0 < r) (hD : r ≤ D) :
    boundaryOverlapArea r D = Real.pi * r ^ 2 := by
  rw [boundaryOverlapArea_def, max_eq_left (by linarith), circleSegmentArea_neg_self hr]

/-- For $0 \le D \le r$, `boundaryOverlapArea r D = A(-D)`. -/
lemma boundaryOverlapArea_of_le_radius {r D : ℝ} (hDr : D ≤ r) :
    boundaryOverlapArea r D = circleSegmentArea r (-D) := by
  rw [boundaryOverlapArea_def, max_eq_right (by linarith)]

/-- For $0 < r$ and $0 \le D$, `boundaryOverlapArea r D \ge \pi r^2 / 2`. -/
lemma boundaryOverlapArea_ge_half {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    Real.pi * r ^ 2 / 2 ≤ boundaryOverlapArea r D := by
  rw [boundaryOverlapArea_def]
  exact circleSegmentArea_ge_half_of_nonpos hr (max_le (by linarith) (by linarith))

/-- Area $\mathrm{Area}(\mathbb{D} \cap B(x, r))$ of the overlap between a domain $\mathbb{D}$ and
the closed radius-$r$ disk centered at $x$. -/
noncomputable def diskOverlapArea (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  MeasureTheory.volume.real (𝔻 ∩ Metric.closedBall x r)

/-- Definitional unfolding of `Papers.arxiv_2201_06385.diskOverlapArea`. -/
lemma diskOverlapArea_def (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diskOverlapArea 𝔻 r x = MeasureTheory.volume.real (𝔻 ∩ Metric.closedBall x r) := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2201_06385.diskOverlapArea`. -/
lemma diskOverlapArea_nonneg (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ diskOverlapArea 𝔻 r x :=
  measureReal_nonneg

/-- Measurability of `x ↦ diskOverlapArea 𝔻 r x` whenever `𝔻` is Borel measurable. -/
theorem measurable_diskOverlapArea {𝔻 : Set (EuclideanSpace ℝ (Fin 2))}
    (h𝔻 : MeasurableSet 𝔻) (r : ℝ) : Measurable (diskOverlapArea 𝔻 r) := by
  let S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {q | q.2 ∈ 𝔻 ∧ dist q.2 q.1 ≤ r}
  have hS : MeasurableSet S :=
    (h𝔻.preimage measurable_snd).inter
      (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have heq : diskOverlapArea 𝔻 r = fun x ↦
      (∫⁻ y, S.indicator (1 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
        (x, y) ∂volume).toReal := by
    ext x
    rw [diskOverlapArea_def, measureReal_def]
    congr 1
    have hind : (fun y ↦ S.indicator
          (1 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (x, y)) =
        (𝔻 ∩ Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) := by
      ext y
      by_cases hy : y ∈ 𝔻 ∧ dist y x ≤ r
      · have h1 : (x, y) ∈ S := hy
        have h2 : y ∈ 𝔻 ∩ Metric.closedBall x r := ⟨hy.1, Metric.mem_closedBall.mpr hy.2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, Pi.one_apply]
      · have h1 : (x, y) ∉ S := hy
        have h2 : y ∉ 𝔻 ∩ Metric.closedBall x r :=
          fun h ↦ hy ⟨h.1, Metric.mem_closedBall.mp h.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hind, lintegral_indicator_one (h𝔻.inter measurableSet_closedBall)]
  rw [heq]
  exact (Measurable.lintegral_prod_right' (measurable_const.indicator hS)).ennreal_toReal

/-- Upper half-plane $\{p \in \mathbb{R}^2 : p_1 \ge 0\}$, serving as the local flat-boundary domain
model for a domain of reach at least $2r$. -/
def upperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 1}

/-- Definitional unfolding of `Papers.arxiv_2201_06385.upperHalfPlane`. -/
lemma upperHalfPlane_def :
    upperHalfPlane = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2201_06385.upperHalfPlane`. -/
@[simp, grind =]
lemma mem_upperHalfPlane_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ upperHalfPlane ↔ 0 ≤ p 1 := by
  rfl

/-- `Papers.arxiv_2201_06385.upperHalfPlane` is Borel measurable. -/
lemma measurableSet_upperHalfPlane : MeasurableSet upperHalfPlane :=
  (isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurableSet

/-- Exact 2D Lebesgue overlap area for `upperHalfPlane`: if $0 < r$, $0 \le D$, and $x_1 = D$,
then `diskOverlapArea upperHalfPlane r x = boundaryOverlapArea r D`. -/
theorem diskOverlapArea_upperHalfPlane_eq {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = D) :
    diskOverlapArea upperHalfPlane r x = boundaryOverlapArea r D := by
  let T : Set (ℝ × ℝ) := {q | -D ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}
  have hT_meas : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
        measurable_const)
  have hpre_tr : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + x) ⁻¹'
      (upperHalfPlane ∩ Metric.closedBall x r) = planarMeasurableEquiv ⁻¹' T := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_upperHalfPlane_iff, Metric.mem_closedBall,
      PiLp.add_apply, hx, planarMeasurableEquiv_apply, T, mem_ofPred_eq]
    rw [dist_eq_norm, add_sub_cancel_right, ← sq_le_sq₀ (norm_nonneg p) hr.le,
      ← dist_zero_right p, dist_sq_eq]
    simp only [PiLp.zero_apply, sub_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have hm_uhp : MeasurableSet (upperHalfPlane ∩ Metric.closedBall x r) :=
    measurableSet_upperHalfPlane.inter measurableSet_closedBall
  have hvol : volume (upperHalfPlane ∩ Metric.closedBall x r) = (volume.prod volume) T := by
    rw [← (measurePreserving_add_right volume x).measure_preimage hm_uhp.nullMeasurableSet,
      hpre_tr, volume_preserving_planarMeasurableEquiv.measure_preimage hT_meas.nullMeasurableSet]
  rw [diskOverlapArea_def, measureReal_def, hvol, Measure.prod_apply_symm hT_meas]
  let a : ℝ := max (-r) (-D)
  have ha_le_r : a ≤ r := max_le (by linarith) (by linarith)
  have hsec : ∀ s : ℝ, volume ((fun u : ℝ ↦ (u, s)) ⁻¹' T) =
      (Icc a r).indicator (fun s ↦ ENNReal.ofReal (circleChordLength r s)) s := by
    intro s
    by_cases hs : s ∈ Icc a r
    · rw [Set.indicator_of_mem hs]
      have hs_ge_D : -D ≤ s := (le_max_right (-r) (-D)).trans hs.1
      have hs_ge_nr : -r ≤ s := (le_max_left (-r) (-D)).trans hs.1
      have hs_sq : 0 ≤ r ^ 2 - s ^ 2 := by nlinarith [hs.2]
      have heq : (fun u : ℝ ↦ (u, s)) ⁻¹' T =
          Icc (-Real.sqrt (r ^ 2 - s ^ 2)) (Real.sqrt (r ^ 2 - s ^ 2)) := by
        ext u
        simp only [mem_preimage, T, mem_ofPred_eq, hs_ge_D, true_and, mem_Icc]
        rw [show u ^ 2 + s ^ 2 ≤ r ^ 2 ↔ u ^ 2 ≤ r ^ 2 - s ^ 2 by
          constructor <;> intro h <;> linarith]
        rw [← sq_abs u]
        conv_lhs => rw [← Real.sq_sqrt hs_sq]
        rw [sq_le_sq₀ (abs_nonneg u) (Real.sqrt_nonneg _), abs_le]
      rw [heq, Real.volume_Icc, circleChordLength_def]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hs]
      have hemp : (fun u : ℝ ↦ (u, s)) ⁻¹' T = ∅ := by
        ext u
        simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro hsD
        by_contra hle
        exact hs ⟨max_le (by nlinarith) (by linarith), by nlinarith⟩
      rw [hemp, measure_empty]
  rw [lintegral_congr hsec, lintegral_indicator measurableSet_Icc]
  have hint_cc : IntegrableOn (circleChordLength r) (Icc a r) volume :=
    (continuous_circleChordLength r).integrableOn_Icc
  have hnn : ∀ᵐ s ∂volume.restrict (Icc a r), 0 ≤ circleChordLength r s :=
    ae_of_all _ fun s ↦ circleChordLength_nonneg r s
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cc hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun s _ ↦
      circleChordLength_nonneg r s),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le_r,
    integral_circleChordLength hr (le_max_left (-r) (-D)) ha_le_r le_rfl,
    circleSegmentArea_self hr, sub_zero, boundaryOverlapArea_def]

/-- Bulk-regime disk overlap area for `upperHalfPlane`: if $0 < r \le D$ and $x_1 = D$, then
`diskOverlapArea upperHalfPlane r x = \pi r^2`. -/
lemma diskOverlapArea_upperHalfPlane_of_le {r D : ℝ} (hr : 0 < r) (hD : r ≤ D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = D) :
    diskOverlapArea upperHalfPlane r x = Real.pi * r ^ 2 := by
  rw [diskOverlapArea_upperHalfPlane_eq hr (hr.le.trans hD) hx,
    boundaryOverlapArea_of_le hr hD]

/-- Boundary-regime disk overlap area for `upperHalfPlane`: if $0 < r$, $0 \le D \le r$, and
$x_1 = D$, then `diskOverlapArea upperHalfPlane r x = A(-D)`. -/
lemma diskOverlapArea_upperHalfPlane_of_le_radius {r D : ℝ} (hr : 0 < r) (hD0 : 0 ≤ D)
    (hDr : D ≤ r) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = D) :
    diskOverlapArea upperHalfPlane r x = circleSegmentArea r (-D) := by
  rw [diskOverlapArea_upperHalfPlane_eq hr hD0 hx, boundaryOverlapArea_of_le_radius hDr]

end CircularSegment

/-! ### 2. Euclidean Random Graph Model and Slivnyak–Mecke Expected Degree -/

section ERGModel

/-- Planar Euclidean random graph on a locally finite point configuration `ω` at connection
radius `r`. -/
noncomputable def ergGraph (r : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) : SimpleGraph ω.pts :=
  SimpleGraph.geometricGraph (Subtype.val : ω.pts → EuclideanSpace ℝ (Fin 2)) r

/-- Definitional unfolding of `Papers.arxiv_2201_06385.ergGraph`. -/
lemma ergGraph_def (r : ℝ) (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    ergGraph r ω =
      SimpleGraph.geometricGraph (Subtype.val : ω.pts → EuclideanSpace ℝ (Fin 2)) r := by
  rfl

/-- Adjacency characterization for `Papers.arxiv_2201_06385.ergGraph`. -/
@[simp, grind =]
lemma ergGraph_adj_iff (r : ℝ) (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) (u v : ω.pts) :
    (ergGraph r ω).Adj u v ↔ u ≠ v ∧ dist u.1 v.1 ≤ r :=
  SimpleGraph.geometricGraph_adj Subtype.val r u v

/-- For $0 < r$, `ergGraph r ω` is a geometric graph realization at radius $r$. -/
theorem isGeometricGraphRealization_ergGraph {r : ℝ} (hr : 0 < r)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    (ergGraph r ω).IsGeometricGraphRealization Subtype.val r := by
  rw [SimpleGraph.isGeometricGraphRealization_iff]
  exact ⟨hr, ergGraph_def r ω⟩

/-- For $0 < r$, `ergGraph r ω` is a unit-disk graph in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitDiskGraph_ergGraph {r : ℝ} (hr : 0 < r)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    (ergGraph r ω).IsUnitDiskGraph := by
  rw [SimpleGraph.isUnitDiskGraph_iff_exists_realization]
  exact ⟨Subtype.val, r, isGeometricGraphRealization_ergGraph hr ω⟩

/-- Degree of a planted node `x` in `ergGraph r (ω.insertPt x)`. -/
noncomputable def plantedErgDegree (r : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((ergGraph r (ω.insertPt x)).neighborSet ⟨x, by simp⟩).ncard

/-- Definitional unfolding of `Papers.arxiv_2201_06385.plantedErgDegree`. -/
lemma plantedErgDegree_def (r : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    plantedErgDegree r x ω =
      ((ergGraph r (ω.insertPt x)).neighborSet ⟨x, by simp⟩).ncard := by
  rfl

/-- Whenever `x ∉ ω.pts`, the planted degree of `x` in `ergGraph r (ω.insertPt x)` equals the
number of configuration points in `Metric.closedBall x r`. -/
lemma plantedErgDegree_eq_ncard_of_notMem {r : ℝ} (x : EuclideanSpace ℝ (Fin 2))
    {ω : PointConfig (EuclideanSpace ℝ (Fin 2))} (hx : x ∉ ω.pts) :
    plantedErgDegree r x ω = (ω.pts ∩ Metric.closedBall x r).ncard := by
  rw [plantedErgDegree_def, Set.ncard_def, Set.ncard_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun y ↦ ⟨y.1.1, ?_⟩
      invFun := fun y ↦ ⟨⟨y.1, by simp [y.2.1]⟩, ?_⟩
      left_inv := fun y ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl }
  · have hadj := (ergGraph_adj_iff r (ω.insertPt x) ⟨x, by simp⟩ y.1).mp y.2
    have hne : y.1.1 ≠ x := fun h ↦ hadj.1 (Subtype.ext h.symm)
    have hypts : y.1.1 = x ∨ y.1.1 ∈ ω.pts := by
      simpa only [PointConfig.pts_insertPt, mem_insert_iff] using y.1.2
    exact ⟨hypts.resolve_left hne, Metric.mem_closedBall.mpr (by simpa [dist_comm] using hadj.2)⟩
  · have hne : x ≠ y.1 := fun h ↦ hx (h ▸ y.2.1)
    exact (ergGraph_adj_iff r (ω.insertPt x) ⟨x, by simp⟩ ⟨y.1, by simp [y.2.1]⟩).mpr
      ⟨fun h ↦ hne (congrArg Subtype.val h),
        by simpa [dist_comm] using Metric.mem_closedBall.mp y.2.2⟩

private lemma nontrivial_eucl_two : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⟨planarPoint 0 0, planarPoint 1 0, fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp at h0⟩⟩

/-- Almost surely under `windowPoissonConfigMeasure lam volume 𝔻`, a configuration restricted to a
bounded measurable domain `𝔻` has a finite vertex set. -/
theorem ae_window_pts_finite_of_isBounded (lam : ℝ≥0) {𝔻 : Set (EuclideanSpace ℝ (Fin 2))}
    (h𝔻b : IsBounded 𝔻) (h𝔻m : MeasurableSet 𝔻) :
    ∀ᵐ ω ∂windowPoissonConfigMeasure lam volume 𝔻, ω.pts.Finite := by
  have := nontrivial_eucl_two
  have hprob : windowPoissonConfigMeasure lam volume 𝔻 {ω | ω.window 𝔻 = ω} = 1 :=
    windowPoissonConfigMeasure_window_eq_self lam volume h𝔻m
  have hmeas : MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | ω.window 𝔻 = ω} :=
    measurableSet_eq_fun (measurable_window_of_measurableSet h𝔻m) measurable_id
  have hae : ∀ᵐ ω ∂windowPoissonConfigMeasure lam volume 𝔻, ω.window 𝔻 = ω := by
    rw [ae_iff]
    change windowPoissonConfigMeasure lam volume 𝔻
      {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | ω.window 𝔻 = ω}ᶜ = 0
    rw [prob_compl_eq_zero_iff hmeas, hprob]
  filter_upwards [hae] with ω hω
  rw [← hω, PointConfig.pts_window]
  exact ω.finite_inter h𝔻b

private lemma tsum_indicator_eq_finset_sum {S M : Type*} [Bornology S] [AddCommMonoid M]
    [TopologicalSpace M] (ω : PointConfig S) {B : Set S} (hBb : IsBounded B) (g : S → M) :
    (∑' y : ω.pts, B.indicator g y.1) = ∑ y ∈ (ω.finite_inter hBb).toFinset, g y := by
  classical
  let s : Finset S := (ω.finite_inter hBb).toFinset
  let f_emb : ↥s ↪ ω.pts :=
    ⟨fun y ↦ ⟨y.1, ((ω.finite_inter hBb).mem_toFinset.mp y.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ω.pts → S) h)⟩
  let t : Finset ω.pts := s.attach.map f_emb
  have hsupp : ∀ y : ω.pts, y ∉ t → B.indicator g y.1 = 0 := by
    intro y hy
    refine Set.indicator_of_notMem (fun hyB ↦ hy ?_) _
    have hmem : y.1 ∈ s := (ω.finite_inter hBb).mem_toFinset.mpr ⟨y.2, hyB⟩
    exact Finset.mem_map.mpr ⟨⟨y.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  rw [tsum_eq_sum hsupp, Finset.sum_map]
  have hfe : ∀ y : ↥s, (f_emb y).1 = y.1 := fun _ ↦ rfl
  simp_rw [hfe]
  have h1 : ∀ y ∈ s.attach, B.indicator g y.1 = g y.1 := fun y _ ↦
    Set.indicator_of_mem ((ω.finite_inter hBb).mem_toFinset.mp y.2).2 _
  rw [Finset.sum_congr rfl h1, Finset.sum_attach s g]

private lemma integral_ncard_inter_poissonConfigMeasure (lam : ℝ≥0)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hBb : IsBounded B) (hBm : MeasurableSet B) :
    ∫ ω, ((ω.pts ∩ B).ncard : ℝ) ∂poissonConfigMeasure lam volume =
      (lam : ℝ) * volume.real B := by
  have := nontrivial_eucl_two
  let P := poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let F : EuclideanSpace ℝ (Fin 2) × PointConfig (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun q ↦ B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) q.1
  have hF : Measurable F := (measurable_one.indicator hBm).comp measurable_fst
  have hsliv := lintegral_tsum_poissonConfigMeasure lam volume hF
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∫⁻ ω : PointConfig (EuclideanSpace ℝ (Fin 2)), F (y, PointConfig.insertPt y ω) ∂P =
        B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) y := fun y ↦ by
    dsimp only [F]
    rw [lintegral_const, measure_univ, mul_one]
  have hlhs : ∫⁻ ω, (∑' y : ω.pts, F (y.1, ω)) ∂P =
      ∫⁻ ω, ((ω.pts ∩ B).ncard : ℝ≥0∞) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    change (∑' y : ω.pts, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) y.1) = _
    rw [tsum_indicator_eq_finset_sum ω hBb]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card _ (ω.finite_inter hBb)]
  have hrhs : (∫⁻ y : EuclideanSpace ℝ (Fin 2),
      ∫⁻ ω : PointConfig (EuclideanSpace ℝ (Fin 2)), F (y, PointConfig.insertPt y ω) ∂P) =
      ∫⁻ y : EuclideanSpace ℝ (Fin 2),
        B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) y :=
    lintegral_congr hinner
  change ∫⁻ ω, (∑' y : ω.pts, F (y.1, ω)) ∂P =
      (lam : ℝ≥0∞) * ∫⁻ y, ∫⁻ ω, F (y, PointConfig.insertPt y ω) ∂P at hsliv
  rw [hlhs, hrhs, lintegral_indicator_one hBm] at hsliv
  have hB_lt : volume B < ⊤ := hBb.measure_lt_top
  have hlt : ∫⁻ ω, ‖((ω.pts ∩ B).ncard : ℝ)‖ₑ ∂P < ⊤ := by
    have hnorm : (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
        ‖((ω.pts ∩ B).ncard : ℝ)‖ₑ) = fun ω ↦ ((ω.pts ∩ B).ncard : ℝ≥0∞) := by
      ext ω
      rw [Real.eNorm_natCast]
    rw [hnorm, hsliv]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hB_lt
  have hmeas : Measurable (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
      ((ω.pts ∩ B).ncard : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_ncard_inter_of_isBounded hBb hBm)
  have hint : Integrable (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
      ((ω.pts ∩ B).ncard : ℝ)) P :=
    ⟨hmeas.aestronglyMeasurable, hlt⟩
  have hof : ENNReal.ofReal (∫ ω, ((ω.pts ∩ B).ncard : ℝ) ∂P) =
      (lam : ℝ≥0∞) * volume B := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _),
      ← hsliv]
    exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_natCast]
  have hreal := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at hreal
  exact hreal

/-- Expected number of vertices $N = \lambda\,\mathrm{Area}(\mathbb{D})$ in a bounded
measurable domain $\mathbb{D}$ under `windowPoissonConfigMeasure`. -/
theorem integral_ncard_pts_windowPoissonConfigMeasure (lam : ℝ≥0)
    {𝔻 : Set (EuclideanSpace ℝ (Fin 2))} (h𝔻b : IsBounded 𝔻) (h𝔻m : MeasurableSet 𝔻) :
    ∫ ω, ((ω.pts ∩ 𝔻).ncard : ℝ) ∂windowPoissonConfigMeasure lam volume 𝔻 =
      (lam : ℝ) * volume.real 𝔻 := by
  have := nontrivial_eucl_two
  rw [windowPoissonConfigMeasure_of_measurableSet lam volume h𝔻m]
  have hmeas : Measurable (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
      ((ω.pts ∩ 𝔻).ncard : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_ncard_inter_of_isBounded h𝔻b h𝔻m)
  rw [integral_map (measurable_window_of_measurableSet h𝔻m).aemeasurable hmeas.aestronglyMeasurable]
  have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
      (((ω.window 𝔻).pts ∩ 𝔻).ncard : ℝ)) =
      fun ω ↦ ((ω.pts ∩ 𝔻).ncard : ℝ) := by
    ext ω
    simp [PointConfig.pts_window]
  rw [heq]
  exact integral_ncard_inter_poissonConfigMeasure lam h𝔻b h𝔻m

/-- Expected degree $\mathbb{E}(d_x) = \lambda\,\mathrm{Area}(\mathbb{D} \cap B(x, r))$ of a
planted node `x` under `windowPoissonConfigMeasure lam volume 𝔻`, proved via
`lintegral_tsum_poissonConfigMeasure`. -/
theorem integral_plantedErgDegree_windowPoissonConfigMeasure (lam : ℝ≥0)
    {𝔻 : Set (EuclideanSpace ℝ (Fin 2))} (h𝔻 : MeasurableSet 𝔻) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, (plantedErgDegree r x ω : ℝ) ∂windowPoissonConfigMeasure lam volume 𝔻 =
      (lam : ℝ) * diskOverlapArea 𝔻 r x := by
  have := nontrivial_eucl_two
  let W := windowPoissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin 2))) 𝔻
  have hx_ae_W : ∀ᵐ ω ∂W, x ∉ ω.pts := by
    dsimp only [W]
    have hmem_meas : MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | x ∈ ω.pts} :=
      measurableSet_mem_pts.preimage (measurable_const.prodMk measurable_id)
    have hnot_eq : {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | ¬x ∉ ω.pts} =
        {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | x ∈ ω.pts} := by
      ext ω; simp
    rw [ae_iff, hnot_eq, windowPoissonConfigMeasure_of_measurableSet lam volume h𝔻,
      Measure.map_apply (measurable_window_of_measurableSet h𝔻) hmem_meas]
    have hsub : PointConfig.window 𝔻 ⁻¹' {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | x ∈ ω.pts} ⊆
        {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | x ∈ ω.pts} := by
      intro ω hω
      rw [mem_preimage, mem_ofPred_eq, PointConfig.pts_window] at hω
      exact hω.1
    exact measure_mono_null hsub (poissonConfigMeasure_mem_pts lam volume x)
  have hae_deg : (fun ω ↦ (plantedErgDegree r x ω : ℝ)) =ᵐ[W]
      fun ω ↦ ((ω.pts ∩ Metric.closedBall x r).ncard : ℝ) :=
    hx_ae_W.mono fun ω hnot ↦ by
      dsimp only
      rw [plantedErgDegree_eq_ncard_of_notMem x hnot]
  rw [integral_congr_ae hae_deg]
  have hmeas_ncard : Measurable (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
      ((ω.pts ∩ Metric.closedBall x r).ncard : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_ncard_inter_of_isBounded Metric.isBounded_closedBall measurableSet_closedBall)
  dsimp only [W]
  rw [windowPoissonConfigMeasure_of_measurableSet lam volume h𝔻,
    integral_map (measurable_window_of_measurableSet h𝔻).aemeasurable
      hmeas_ncard.aestronglyMeasurable]
  have heq_win : (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
      (((ω.window 𝔻).pts ∩ Metric.closedBall x r).ncard : ℝ)) =
      fun ω ↦ ((ω.pts ∩ (𝔻 ∩ Metric.closedBall x r)).ncard : ℝ) := by
    ext ω
    rw [PointConfig.pts_window, inter_assoc]
  rw [heq_win, diskOverlapArea_def]
  exact integral_ncard_inter_poissonConfigMeasure lam
    (Metric.isBounded_closedBall.subset inter_subset_right)
    (h𝔻.inter measurableSet_closedBall)

end ERGModel

/-! ### 3. Heuristic Effective Resistance, Sample Curvature, and Poisson Expectation -/

section HeuristicCurvature

/-- Heuristic effective resistance
$\hat{\omega}_{xy} = (\lambda S(x))^{-1} + (\lambda S(y))^{-1}$ between nodes $x$ and $y$ in
domain $\mathbb{D}$ at intensity $\lambda$ and connection radius $r$. -/
noncomputable def heuristicResistance (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (lam : ℝ≥0) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((lam : ℝ) * diskOverlapArea 𝔻 r x)⁻¹ + ((lam : ℝ) * diskOverlapArea 𝔻 r y)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2201_06385.heuristicResistance`. -/
lemma heuristicResistance_def (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (lam : ℝ≥0) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    heuristicResistance 𝔻 lam r x y =
      ((lam : ℝ) * diskOverlapArea 𝔻 r x)⁻¹ + ((lam : ℝ) * diskOverlapArea 𝔻 r y)⁻¹ := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2201_06385.heuristicResistance`. -/
lemma heuristicResistance_nonneg (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (lam : ℝ≥0) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ heuristicResistance 𝔻 lam r x y := by
  rw [heuristicResistance_def]
  have hx := diskOverlapArea_nonneg 𝔻 r x
  have hy := diskOverlapArea_nonneg 𝔻 r y
  positivity

/-- Sample heuristic node resistance curvature $\hat{p}_x(\omega) = 1 - \frac{1}{2}
\sum_{y \in \omega \cap \mathbb{D} \cap B(x, r),\, y \neq x} \hat{\omega}_{xy}$ at a planted
node $x$. -/
noncomputable def sampleHeuristicCurvature (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (lam : ℝ≥0)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) : ℝ := by
  classical
  exact 1 - (1 / 2 : ℝ) * ∑' y : ω.pts,
    if y.1 ∈ (𝔻 ∩ Metric.closedBall x r) \ {x} then heuristicResistance 𝔻 lam r x y.1 else 0

/-- Definitional unfolding of `Papers.arxiv_2201_06385.sampleHeuristicCurvature`. -/
lemma sampleHeuristicCurvature_def (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (lam : ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    sampleHeuristicCurvature 𝔻 lam r x ω =
      1 - (1 / 2 : ℝ) * ∑' y : ω.pts,
        ((𝔻 ∩ Metric.closedBall x r) \ {x}).indicator
          (heuristicResistance 𝔻 lam r x) y.1 := by
  classical
  unfold sampleHeuristicCurvature
  refine congrArg (1 - (1 / 2 : ℝ) * ·) (tsum_congr fun y ↦ ?_)
  by_cases hy : y.1 ∈ (𝔻 ∩ Metric.closedBall x r) \ {x}
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), Set.indicator_of_mem hy]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), Set.indicator_of_notMem hy]

/-- Window restriction invariance of `sampleHeuristicCurvature`: restricting `ω` to `𝔻` leaves
`sampleHeuristicCurvature 𝔻 lam r x ω` unchanged. -/
lemma sampleHeuristicCurvature_window_eq (𝔻 : Set (EuclideanSpace ℝ (Fin 2))) (lam : ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    sampleHeuristicCurvature 𝔻 lam r x (ω.window 𝔻) = sampleHeuristicCurvature 𝔻 lam r x ω := by
  have hB : IsBounded ((𝔻 ∩ Metric.closedBall x r) \ {x}) :=
    Metric.isBounded_closedBall.subset (sdiff_subset.trans inter_subset_right)
  rw [sampleHeuristicCurvature_def, sampleHeuristicCurvature_def,
    tsum_indicator_eq_finset_sum (ω.window 𝔻) hB (heuristicResistance 𝔻 lam r x),
    tsum_indicator_eq_finset_sum ω hB (heuristicResistance 𝔻 lam r x)]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y
  simp only [Set.Finite.mem_toFinset, mem_inter_iff, PointConfig.pts_window, mem_sdiff]
  tauto

/-- On any configuration `ω` supported in `𝔻` with `x ∉ ω.pts`, `sampleHeuristicCurvature` equals
$1 - \frac{1}{2} \sum_{y \sim x} \hat{\omega}_{xy}$ over the neighbors of `x` in
`ergGraph r (ω.insertPt x)`. -/
theorem sampleHeuristicCurvature_eq_sum_neighborSet {𝔻 : Set (EuclideanSpace ℝ (Fin 2))}
    (lam : ℝ≥0) (r : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    {ω : PointConfig (EuclideanSpace ℝ (Fin 2))} (hω : ω.pts ⊆ 𝔻) (_hx : x ∉ ω.pts) :
    sampleHeuristicCurvature 𝔻 lam r x ω =
      1 - (1 / 2 : ℝ) *
        ∑' y : (ergGraph r (ω.insertPt x)).neighborSet ⟨x, by simp⟩,
          heuristicResistance 𝔻 lam r x y.1.1 := by
  have hB : IsBounded ((𝔻 ∩ Metric.closedBall x r) \ {x}) :=
    Metric.isBounded_closedBall.subset (sdiff_subset.trans inter_subset_right)
  rw [sampleHeuristicCurvature_def, tsum_indicator_eq_finset_sum ω hB]
  congr 2
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := (ω.finite_inter hB).toFinset
  let e : ↥s ≃ ↥((ergGraph r (ω.insertPt x)).neighborSet ⟨x, by simp⟩) :=
    { toFun := fun y ↦
        ⟨⟨y.1, by simp [((ω.finite_inter hB).mem_toFinset.mp y.2).1]⟩, by
          have hy := (ω.finite_inter hB).mem_toFinset.mp y.2
          have hne : x ≠ y.1 := fun h ↦ hy.2.2 h.symm
          exact (ergGraph_adj_iff r (ω.insertPt x) ⟨x, by simp⟩ ⟨y.1, by simp [hy.1]⟩).mpr
            ⟨fun h ↦ hne (congrArg Subtype.val h),
              by simpa [dist_comm] using Metric.mem_closedBall.mp hy.2.1.2⟩⟩
      invFun := fun y ↦
        ⟨y.1.1, by
          have hadj := (ergGraph_adj_iff r (ω.insertPt x) ⟨x, by simp⟩ y.1).mp y.2
          have hne : y.1.1 ≠ x := fun h ↦ hadj.1 (Subtype.ext h.symm)
          have hypts : y.1.1 = x ∨ y.1.1 ∈ ω.pts := by
            simpa only [PointConfig.pts_insertPt, mem_insert_iff] using y.1.2
          have hyω : y.1.1 ∈ ω.pts := hypts.resolve_left hne
          exact (ω.finite_inter hB).mem_toFinset.mpr
            ⟨hyω, ⟨hω hyω, Metric.mem_closedBall.mpr (by simpa [dist_comm] using hadj.2)⟩, hne⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  rw [← e.tsum_eq (fun y ↦ heuristicResistance 𝔻 lam r x y.1.1)]
  symm
  rw [tsum_fintype]
  exact Finset.sum_coe_sort s (fun y ↦ heuristicResistance 𝔻 lam r x y)

/-- Expected heuristic node resistance curvature formula
$\mathbb{E}(\hat{p}(D)) = \frac{1}{2}\left(1 - \int_{-r}^{\min(D, r)}
\frac{2\sqrt{r^2 - t^2}}{A(\max\{-r, t - D\})}\,dt\right)$. -/
noncomputable def expectedHeuristicCurvatureFormula (r D : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - ∫ t in (-r)..min D r,
    circleChordLength r t / circleSegmentArea r (max (-r) (t - D)))

/-- Definitional unfolding of `Papers.arxiv_2201_06385.expectedHeuristicCurvatureFormula`. -/
lemma expectedHeuristicCurvatureFormula_def (r D : ℝ) :
    expectedHeuristicCurvatureFormula r D =
      (1 / 2 : ℝ) * (1 - ∫ t in (-r)..min D r,
        circleChordLength r t / circleSegmentArea r (max (-r) (t - D))) := by
  rfl

private lemma integrableOn_inv_diskOverlapArea_upperHalfPlane {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun y ↦ (diskOverlapArea upperHalfPlane r y)⁻¹)
      (upperHalfPlane ∩ Metric.closedBall x r) volume := by
  let U := upperHalfPlane ∩ Metric.closedBall x r
  have hUm : MeasurableSet U := measurableSet_upperHalfPlane.inter measurableSet_closedBall
  have hvol_lt : volume U < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa [U] using hvol_lt⟩
  have hmeas : Measurable (fun y ↦ (diskOverlapArea upperHalfPlane r y)⁻¹) :=
    (measurable_diskOverlapArea measurableSet_upperHalfPlane r).inv
  refine (integrable_const ((Real.pi * r ^ 2 / 2)⁻¹)).mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' hUm]
  refine ae_of_all _ fun y hy ↦ ?_
  have hy1 : 0 ≤ y 1 := mem_upperHalfPlane_iff.mp hy.1
  have hge : Real.pi * r ^ 2 / 2 ≤ diskOverlapArea upperHalfPlane r y := by
    rw [diskOverlapArea_upperHalfPlane_eq hr hy1 rfl]
    exact boundaryOverlapArea_ge_half hr hy1
  have hpos : 0 < Real.pi * r ^ 2 / 2 := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (diskOverlapArea_nonneg _ _ _))]
  exact inv_anti₀ hpos hge

private lemma setIntegral_inv_diskOverlapArea_upperHalfPlane {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = D) :
    ∫ y in upperHalfPlane ∩ Metric.closedBall x r, (diskOverlapArea upperHalfPlane r y)⁻¹ =
      ∫ t in (-r)..min D r, circleChordLength r t / circleSegmentArea r (max (-r) (t - D)) := by
  let U := upperHalfPlane ∩ Metric.closedBall x r
  have hUm : MeasurableSet U := measurableSet_upperHalfPlane.inter measurableSet_closedBall
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    U.indicator (fun y ↦ (diskOverlapArea upperHalfPlane r y)⁻¹)
  have hg_int : Integrable g volume :=
    (integrableOn_inv_diskOverlapArea_upperHalfPlane hr x).integrable_indicator hUm
  have hchg : ∫ y in U, (diskOverlapArea upperHalfPlane r y)⁻¹ =
      ∫ q : ℝ × ℝ, g (planarPoint q.1 q.2) ∂(volume.prod volume) := by
    rw [← integral_indicator hUm]
    have hcomp := volume_preserving_planarMeasurableEquiv.symm.integral_comp
      planarMeasurableEquiv.symm.measurableEmbedding g
    simpa only [Function.comp_def, planarMeasurableEquiv_symm_apply] using hcomp.symm
  have hg_prod_int : Integrable (fun q : ℝ × ℝ ↦ g (planarPoint q.1 q.2)) (volume.prod volume) := by
    have h1 := (volume_preserving_planarMeasurableEquiv.symm.integrable_comp_emb
      planarMeasurableEquiv.symm.measurableEmbedding).mpr hg_int
    simpa only [Function.comp_def, planarMeasurableEquiv_symm_apply] using h1
  rw [hchg, integral_prod_symm _ hg_prod_int]
  let a : ℝ := max 0 (D - r)
  let b : ℝ := D + r
  have hab : a ≤ b := max_le (by linarith) (by linarith)
  have hinner : ∀ s : ℝ, ∫ u : ℝ, g (planarPoint u s) =
      (Icc a b).indicator
        (fun s ↦ circleChordLength r (D - s) / circleSegmentArea r (max (-r) (-s))) s := by
    intro s
    by_cases hs : s ∈ Icc a b
    · rw [Set.indicator_of_mem hs]
      have hs0 : 0 ≤ s := (le_max_left 0 (D - r)).trans hs.1
      have hsDr : D - r ≤ s := (le_max_right 0 (D - r)).trans hs.1
      have hs_sq : 0 ≤ r ^ 2 - (s - D) ^ 2 := by nlinarith [hs.2]
      let L : ℝ := Real.sqrt (r ^ 2 - (s - D) ^ 2)
      let c : ℝ := (circleSegmentArea r (max (-r) (-s)))⁻¹
      have hu_eq : ∀ u : ℝ, g (planarPoint u s) =
          (Icc (x 0 - L) (x 0 + L)).indicator (fun _ ↦ c) u := fun u ↦ by
        have hmem : planarPoint u s ∈ U ↔ u ∈ Icc (x 0 - L) (x 0 + L) := by
          simp only [U, mem_inter_iff, mem_upperHalfPlane_iff, planarPoint_apply_one,
            Metric.mem_closedBall, mem_Icc]
          rw [← sq_le_sq₀ dist_nonneg hr.le, dist_sq_eq, planarPoint_apply_zero,
            planarPoint_apply_one, hx]
          have h1 : (u - x 0) ^ 2 + (s - D) ^ 2 ≤ r ^ 2 ↔
              (u - x 0) ^ 2 ≤ r ^ 2 - (s - D) ^ 2 := by
            constructor <;> intro h <;> linarith
          rw [h1, ← sq_abs (u - x 0)]
          conv_lhs => rw [← Real.sq_sqrt hs_sq]
          rw [sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), abs_le]
          constructor
          · rintro ⟨_, h2⟩; exact ⟨by linarith, by linarith⟩
          · rintro ⟨h2a, h2b⟩; exact ⟨hs0, ⟨by linarith, by linarith⟩⟩
        by_cases hu : u ∈ Icc (x 0 - L) (x 0 + L)
        · have hp : planarPoint u s ∈ U := hmem.mpr hu
          dsimp only [g]
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hp,
            diskOverlapArea_upperHalfPlane_eq hr hs0 (planarPoint_apply_one u s),
            boundaryOverlapArea_def]
        · have hp : planarPoint u s ∉ U := fun h ↦ hu (hmem.mp h)
          dsimp only [g]
          rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hp]
      simp_rw [hu_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc,
        max_eq_left (by linarith [Real.sqrt_nonneg (r ^ 2 - (s - D) ^ 2)] :
          0 ≤ x 0 + L - (x 0 - L))]
      dsimp only [L, c]
      rw [circleChordLength_def, show (D - s) ^ 2 = (s - D) ^ 2 by ring, div_eq_mul_inv]
      ring
    · rw [Set.indicator_of_notMem hs]
      have hzero : ∀ u : ℝ, g (planarPoint u s) = 0 := fun u ↦ by
        refine Set.indicator_of_notMem (fun hp ↦ hs ?_) _
        have hs0 : 0 ≤ s := by simpa [U] using hp.1
        have hdist : (u - x 0) ^ 2 + (s - D) ^ 2 ≤ r ^ 2 := by
          have hle := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp hp.2) 2
          rwa [dist_sq_eq, planarPoint_apply_zero, planarPoint_apply_one, hx] at hle
        exact ⟨max_le hs0 (by nlinarith), by nlinarith⟩
      simp [hzero]
  simp_rw [hinner, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have hsub_arg : ∀ s : ℝ,
      circleChordLength r (D - s) / circleSegmentArea r (max (-r) (-s)) =
        (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D))) (D - s) :=
    fun s ↦ by ring_nf
  simp_rw [hsub_arg]
  rw [intervalIntegral.integral_comp_sub_left
    (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D))) D]
  congr 1
  · ring
  · rcases le_or_gt D r with hDr | hDr
    · simp [a, max_eq_left (by linarith : D - r ≤ 0), min_eq_left hDr]
    · simp [a, max_eq_right (by linarith : 0 ≤ D - r), min_eq_right hDr.le]

private lemma integrable_sum_heuristicResistance {r D : ℝ} (hr : 0 < r) {lam : ℝ≥0}
    (hlam : 0 < lam) (hD : 0 ≤ D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = D) :
    let P := poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      ((upperHalfPlane ∩ Metric.closedBall x r) \ {x}).indicator
        (heuristicResistance upperHalfPlane lam r x)
    let S : PointConfig (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ω ↦ ∑' y : ω.pts, f y.1
    Measurable S ∧ Integrable S P ∧
      ∫ ω, S ω ∂P = (lam : ℝ) * ∫ y, f y ∂volume := by
  have := nontrivial_eucl_two
  intro P f S
  let U := (upperHalfPlane ∩ Metric.closedBall x r) \ {x}
  have hUm : MeasurableSet U :=
    (measurableSet_upperHalfPlane.inter measurableSet_closedBall).diff (measurableSet_singleton x)
  have hf_meas : Measurable f := by
    have hres : Measurable (heuristicResistance upperHalfPlane lam r x) := by
      unfold heuristicResistance
      exact measurable_const.add
        ((measurable_const.mul (measurable_diskOverlapArea measurableSet_upperHalfPlane r)).inv)
    exact hres.indicator hUm
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦
    Set.indicator_nonneg (fun y _ ↦ heuristicResistance_nonneg _ _ _ _ _) y
  let C : ℝ := 4 / ((lam : ℝ) * Real.pi * r ^ 2)
  have hlam_pos : (0 : ℝ) < lam := hlam
  have hf_bdd : ∀ y, f y ≤ C := fun y ↦ by
    by_cases hy : y ∈ U
    · dsimp only [f]
      rw [Set.indicator_of_mem hy]
      have hy1 : 0 ≤ y 1 := mem_upperHalfPlane_iff.mp hy.1.1
      have hSx : Real.pi * r ^ 2 / 2 ≤ diskOverlapArea upperHalfPlane r x := by
        rw [diskOverlapArea_upperHalfPlane_eq hr hD hx]
        exact boundaryOverlapArea_ge_half hr hD
      have hSy : Real.pi * r ^ 2 / 2 ≤ diskOverlapArea upperHalfPlane r y := by
        rw [diskOverlapArea_upperHalfPlane_eq hr hy1 rfl]
        exact boundaryOverlapArea_ge_half hr hy1
      have hhalf_pos : 0 < (lam : ℝ) * (Real.pi * r ^ 2 / 2) := by positivity
      have hx_inv : ((lam : ℝ) * diskOverlapArea upperHalfPlane r x)⁻¹ ≤
          ((lam : ℝ) * (Real.pi * r ^ 2 / 2))⁻¹ :=
        inv_anti₀ hhalf_pos (mul_le_mul_of_nonneg_left hSx hlam_pos.le)
      have hy_inv : ((lam : ℝ) * diskOverlapArea upperHalfPlane r y)⁻¹ ≤
          ((lam : ℝ) * (Real.pi * r ^ 2 / 2))⁻¹ :=
        inv_anti₀ hhalf_pos (mul_le_mul_of_nonneg_left hSy hlam_pos.le)
      rw [heuristicResistance_def]
      calc ((lam : ℝ) * diskOverlapArea upperHalfPlane r x)⁻¹ +
            ((lam : ℝ) * diskOverlapArea upperHalfPlane r y)⁻¹
          ≤ 2 * ((lam : ℝ) * (Real.pi * r ^ 2 / 2))⁻¹ := by linarith
        _ = C := by dsimp only [C]; field_simp [hlam_pos.ne', Real.pi_ne_zero, hr.ne']; ring
    · dsimp only [f, C]
      rw [Set.indicator_of_notMem hy]
      positivity
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ by
    have hUb : IsBounded U :=
      Metric.isBounded_closedBall.subset (sdiff_subset.trans inter_subset_right)
    have heq : S ω = ∑ y ∈ (ω.finite_inter hUb).toFinset,
        heuristicResistance upperHalfPlane lam r x y :=
      tsum_indicator_eq_finset_sum ω hUb _
    rw [heq]
    exact Finset.sum_nonneg fun y _ ↦ heuristicResistance_nonneg _ _ _ _ _
  have hS_ofReal : ∀ ω, ENNReal.ofReal (S ω) = ∑' y : ω.pts, ENNReal.ofReal (f y.1) := fun ω ↦ by
    have hUb : IsBounded U :=
      Metric.isBounded_closedBall.subset (sdiff_subset.trans inter_subset_right)
    have heq1 : S ω = ∑ y ∈ (ω.finite_inter hUb).toFinset,
        heuristicResistance upperHalfPlane lam r x y :=
      tsum_indicator_eq_finset_sum ω hUb _
    have hind : (fun y : ω.pts ↦ ENNReal.ofReal (f y.1)) =
        fun y ↦ U.indicator (fun z ↦ ENNReal.ofReal (heuristicResistance upperHalfPlane lam r x z))
          y.1 := by
      ext y
      by_cases hy : y.1 ∈ U
      · dsimp only [f]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · dsimp only [f]
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
    have heq2 : (∑' y : ω.pts, ENNReal.ofReal (f y.1)) =
        ∑ y ∈ (ω.finite_inter hUb).toFinset,
          ENNReal.ofReal (heuristicResistance upperHalfPlane lam r x y) := by
      rw [tsum_congr (congrFun hind), tsum_indicator_eq_finset_sum ω hUb]
    rw [heq1, heq2, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ heuristicResistance_nonneg _ _ _ _ _]
  have hS_meas : Measurable S := by
    have hwin_meas : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
        ∑' y : ↑(ω.pts ∩ Metric.closedBall x r), ENNReal.ofReal (f y.1) := by
      have hg : Measurable (fun q : Unit × EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (f q.2)) :=
        ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_snd)
      exact (measurable_tsum_window_prod Metric.isBounded_closedBall
        measurableSet_closedBall hg).comp ((measurable_const (a := ())).prodMk measurable_id)
    have hpts_eq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦ ENNReal.ofReal (S ω)) =
        fun ω ↦ ∑' y : ↑(ω.pts ∩ Metric.closedBall x r), ENNReal.ofReal (f y.1) := by
      ext ω
      rw [hS_ofReal]
      let e : ↑(ω.pts ∩ Metric.closedBall x r) ≃ {y : ω.pts // y.1 ∈ Metric.closedBall x r} :=
        { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      rw [← tsum_subtype_eq_of_support_subset (s := {y : ω.pts | y.1 ∈ Metric.closedBall x r})
        (fun y hy ↦ by
          by_contra hyB
          exact hy (by
            dsimp only [f]
            rw [Set.indicator_of_notMem
              (fun (hmem : y.1 ∈ (upperHalfPlane ∩ Metric.closedBall x r) \ {x}) ↦
                hyB hmem.1.2),
              ENNReal.ofReal_zero]))]
      exact (e.tsum_eq (fun y : {y : ω.pts // y.1 ∈ Metric.closedBall x r} ↦
        ENNReal.ofReal (f y.1.1))).symm
    have htoReal : S = fun ω ↦ (ENNReal.ofReal (S ω)).toReal := by
      ext ω
      exact (ENNReal.toReal_ofReal (hS_nn ω)).symm
    rw [htoReal]
    exact ENNReal.measurable_toReal.comp (hpts_eq ▸ hwin_meas)
  let F : EuclideanSpace ℝ (Fin 2) × PointConfig (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (f q.1)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_fst)
  have hsliv := lintegral_tsum_poissonConfigMeasure lam volume hF
  have hlhs : ∫⁻ ω, (∑' y : ω.pts, F (y.1, ω)) ∂P = ∫⁻ ω, ENNReal.ofReal (S ω) ∂P :=
    lintegral_congr fun ω ↦ (hS_ofReal ω).symm
  have hinner : ∀ y, ∫⁻ ω : PointConfig (EuclideanSpace ℝ (Fin 2)),
      F (y, PointConfig.insertPt y ω) ∂P = ENNReal.ofReal (f y) := fun y ↦ by
    dsimp only [F]
    rw [lintegral_const, measure_univ, mul_one]
  have hrhs : (∫⁻ y : EuclideanSpace ℝ (Fin 2),
      ∫⁻ ω : PointConfig (EuclideanSpace ℝ (Fin 2)), F (y, PointConfig.insertPt y ω) ∂P) =
      ∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (f y) :=
    lintegral_congr hinner
  change ∫⁻ ω, (∑' y : ω.pts, F (y.1, ω)) ∂P =
      (lam : ℝ≥0∞) * ∫⁻ y, ∫⁻ ω, F (y, PointConfig.insertPt y ω) ∂P at hsliv
  rw [hlhs, hrhs] at hsliv
  have hf_le_ind : ∀ y, ENNReal.ofReal (f y) ≤
      (Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal C) y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall x r
    · rw [Set.indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (hf_bdd y)
    · rw [Set.indicator_of_notMem hy]
      have h0 : f y = 0 := by
        dsimp only [f]
        exact Set.indicator_of_notMem
          (fun (hmem : y ∈ (upperHalfPlane ∩ Metric.closedBall x r) \ {x}) ↦ hy hmem.1.2) _
      simp [h0]
  have hf_lint_lt : ∫⁻ y, ENNReal.ofReal (f y) ∂volume < ⊤ := by
    calc ∫⁻ y, ENNReal.ofReal (f y) ∂volume
        ≤ ∫⁻ y, (Metric.closedBall x r).indicator (fun _ ↦ ENNReal.ofReal C) y ∂volume :=
          lintegral_mono hf_le_ind
      _ = ENNReal.ofReal C * volume (Metric.closedBall x r) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have hS_int : Integrable S P := by
    refine ⟨hS_meas.aestronglyMeasurable, ?_⟩
    have hnorm : (fun ω ↦ ‖S ω‖ₑ) = fun ω ↦ ENNReal.ofReal (S ω) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hS_nn ω)]
    change ∫⁻ ω, ‖S ω‖ₑ ∂P < ⊤
    rw [hnorm, hsliv]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf_lint_lt
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hnorm : (fun y ↦ ‖f y‖ₑ) = fun y ↦ ENNReal.ofReal (f y) := by
      ext y
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn y)]
    change ∫⁻ y, ‖f y‖ₑ ∂volume < ⊤
    rwa [hnorm]
  refine ⟨hS_meas, hS_int, ?_⟩
  have hreal := congrArg ENNReal.toReal hsliv
  rw [← ofReal_integral_eq_lintegral_ofReal hS_int (ae_of_all _ hS_nn),
    ENNReal.toReal_ofReal (integral_nonneg hS_nn), ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg hf_nn)] at hreal
  exact hreal

/-- **Exact Poisson expectation theorem** for the heuristic node resistance curvature on the
half-plane model: for $0 < r$, $\lambda > 0$, $D \ge 0$, and $x$ at distance $D$ from the boundary
($x_1 = D$),
$\mathbb{E}[\hat{p}_x] = \frac{1}{2}\left(1 - \int_{-r}^{\min(D, r)}
\frac{2\sqrt{r^2 - t^2}}{A(\max\{-r, t - D\})}\,dt\right)$. -/
theorem integral_sampleHeuristicCurvature_poissonConfigMeasure {r D : ℝ} (hr : 0 < r)
    {lam : ℝ≥0} (hlam : 0 < lam) (hD : 0 ≤ D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = D) :
    ∫ ω, sampleHeuristicCurvature upperHalfPlane lam r x ω ∂poissonConfigMeasure lam volume =
      expectedHeuristicCurvatureFormula r D := by
  have := nontrivial_eucl_two
  let P := poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let U₀ := upperHalfPlane ∩ Metric.closedBall x r
  let U := U₀ \ {x}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    U.indicator (heuristicResistance upperHalfPlane lam r x)
  let S : PointConfig (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ω ↦ ∑' y : ω.pts, f y.1
  obtain ⟨_, hS_int, hS_eq⟩ := integrable_sum_heuristicResistance hr hlam hD hx
  have hP_sub : ∫ ω, sampleHeuristicCurvature upperHalfPlane lam r x ω ∂P =
      1 - (1 / 2 : ℝ) * ∫ ω, S ω ∂P := by
    have hfun : (fun ω ↦ sampleHeuristicCurvature upperHalfPlane lam r x ω) =
        fun ω ↦ 1 - (1 / 2 : ℝ) * S ω :=
      funext fun ω ↦ sampleHeuristicCurvature_def _ _ _ _ _
    rw [hfun, integral_sub (integrable_const _) (hS_int.const_mul _), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]
  rw [hP_sub, hS_eq]
  have hUm : MeasurableSet U :=
    (measurableSet_upperHalfPlane.inter measurableSet_closedBall).diff (measurableSet_singleton x)
  have hvol_lt : volume U < ⊤ :=
    (measure_mono (sdiff_subset.trans inter_subset_right)).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa [U] using hvol_lt⟩
  have hU_ae : (U : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] U₀ :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton x))
  have hS_x_pos : 0 < diskOverlapArea upperHalfPlane r x := by
    rw [diskOverlapArea_upperHalfPlane_eq hr hD hx]
    have hhalf : 0 < Real.pi * r ^ 2 / 2 := by positivity
    exact hhalf.trans_le (boundaryOverlapArea_ge_half hr hD)
  have hf_split : (lam : ℝ) * ∫ y, f y ∂volume =
      (∫ y in U, (diskOverlapArea upperHalfPlane r x)⁻¹) +
        (∫ y in U, (diskOverlapArea upperHalfPlane r y)⁻¹) := by
    have hlam_ne : (lam : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam.ne'
    have hf_rew : (fun y ↦ (lam : ℝ) * f y) =
        U.indicator (fun y ↦ (diskOverlapArea upperHalfPlane r x)⁻¹ +
          (diskOverlapArea upperHalfPlane r y)⁻¹) := by
      ext y
      by_cases hy : y ∈ U
      · dsimp only [f]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, heuristicResistance_def]
        field_simp [hlam_ne]
      · dsimp only [f]
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    rw [← integral_const_mul, hf_rew, integral_indicator hUm,
      integral_add (integrable_const _)
        ((integrableOn_inv_diskOverlapArea_upperHalfPlane hr x).mono_set sdiff_subset)]
  have hfirst : ∫ _ in U, (diskOverlapArea upperHalfPlane r x)⁻¹ = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, measure_congr hU_ae, ← measureReal_def,
      ← diskOverlapArea_def, mul_inv_cancel₀ hS_x_pos.ne']
  have hsecond : ∫ y in U, (diskOverlapArea upperHalfPlane r y)⁻¹ =
      ∫ y in U₀, (diskOverlapArea upperHalfPlane r y)⁻¹ :=
    setIntegral_congr_set hU_ae
  rw [hf_split, hfirst, hsecond, setIntegral_inv_diskOverlapArea_upperHalfPlane hr hD hx,
    expectedHeuristicCurvatureFormula_def]
  ring

/-- Specialization of `integral_sampleHeuristicCurvature_poissonConfigMeasure` to
$x = \mathrm{planarPoint}\;0\;D$. -/
theorem integral_sampleHeuristicCurvature_poissonConfigMeasure_planarPoint {r D : ℝ} (hr : 0 < r)
    {lam : ℝ≥0} (hlam : 0 < lam) (hD : 0 ≤ D) :
    ∫ ω, sampleHeuristicCurvature upperHalfPlane lam r (planarPoint 0 D) ω
        ∂poissonConfigMeasure lam volume =
      expectedHeuristicCurvatureFormula r D :=
  integral_sampleHeuristicCurvature_poissonConfigMeasure hr hlam hD
    (planarPoint_apply_one 0 D)

/-- Equivalence between `windowPoissonConfigMeasure lam volume upperHalfPlane` and
`poissonConfigMeasure lam volume` for the expected heuristic curvature. -/
theorem integral_sampleHeuristicCurvature_windowPoissonConfigMeasure_upperHalfPlane
    {r D : ℝ} (hr : 0 < r) {lam : ℝ≥0} (hlam : 0 < lam) (hD : 0 ≤ D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = D) :
    ∫ ω, sampleHeuristicCurvature upperHalfPlane lam r x ω
        ∂windowPoissonConfigMeasure lam volume upperHalfPlane =
      expectedHeuristicCurvatureFormula r D := by
  have := nontrivial_eucl_two
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    ((upperHalfPlane ∩ Metric.closedBall x r) \ {x}).indicator
      (heuristicResistance upperHalfPlane lam r x)
  let S : PointConfig (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ω ↦ ∑' y : ω.pts, f y.1
  obtain ⟨hS_meas, _, _⟩ := integrable_sum_heuristicResistance hr hlam hD hx
  have hmeas_sample : Measurable (sampleHeuristicCurvature upperHalfPlane lam r x) := by
    have heq : sampleHeuristicCurvature upperHalfPlane lam r x = fun ω ↦ 1 - (1 / 2 : ℝ) * S ω :=
      funext fun ω ↦ sampleHeuristicCurvature_def _ _ _ _ _
    rw [heq]
    exact measurable_const.sub (measurable_const.mul hS_meas)
  rw [windowPoissonConfigMeasure_of_measurableSet lam volume measurableSet_upperHalfPlane,
    integral_map (measurable_window_of_measurableSet measurableSet_upperHalfPlane).aemeasurable
      hmeas_sample.aestronglyMeasurable]
  simp_rw [sampleHeuristicCurvature_window_eq]
  exact integral_sampleHeuristicCurvature_poissonConfigMeasure hr hlam hD hx

end HeuristicCurvature

/-! ### 4. Three Curvature Regimes, Boundary Value at `D = 0`, and Non-Vacuity Witnesses -/

section RegimesAndWitnesses

private lemma integral_chord_div_seg_left {r D : ℝ} (hr : 0 < r) (hD0 : 0 ≤ D) (hD2r : D ≤ 2 * r) :
    ∫ t in (-r)..(D - r),
      circleChordLength r t / circleSegmentArea r (max (-r) (t - D)) =
      1 - circleSegmentArea r (D - r) / (Real.pi * r ^ 2) := by
  have hle : -r ≤ D - r := by linarith
  have hDr : D - r ≤ r := by linarith
  have hcongr : EqOn (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D)))
      (fun t ↦ circleChordLength r t / (Real.pi * r ^ 2)) (uIcc (-r) (D - r)) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le hle] at ht
    have hmax : max (-r) (t - D) = -r := max_eq_left (by linarith [ht.2])
    rw [hmax, circleSegmentArea_neg_self hr]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
    integral_circleChordLength hr le_rfl hle hDr, circleSegmentArea_neg_self hr]
  have hpi : Real.pi * r ^ 2 ≠ 0 := by positivity
  field_simp [hpi]

private lemma integrable_chord_div_seg {r D : ℝ} (hr : 0 < r) :
    ContinuousOn (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D)))
      (Iic D) := by
  refine ContinuousOn.div (continuous_circleChordLength r).continuousOn
    ((continuous_circleSegmentArea r).comp
      (continuous_const.max (continuous_id.sub continuous_const))).continuousOn ?_
  intro t ht
  have hlt : max (-r) (t - D) < r := max_lt (by linarith) (by linarith [mem_Iic.mp ht])
  exact (circleSegmentArea_pos hr hlt).ne'

/-- **Bulk regime** ($2r \le D$): $\mathbb{E}(\hat{p}(D)) = 0$. -/
theorem expectedHeuristicCurvatureFormula_bulk {r D : ℝ} (hr : 0 < r) (hD : 2 * r ≤ D) :
    expectedHeuristicCurvatureFormula r D = 0 := by
  rw [expectedHeuristicCurvatureFormula_def, min_eq_right (by linarith)]
  have hcongr : EqOn (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D)))
      (fun t ↦ circleChordLength r t / (Real.pi * r ^ 2)) (uIcc (-r) r) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le (by linarith)] at ht
    rw [max_eq_left (by linarith [ht.2]), circleSegmentArea_neg_self hr]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
    integral_circleChordLength hr le_rfl (by linarith) le_rfl,
    circleSegmentArea_neg_self hr, circleSegmentArea_self hr, sub_zero,
    div_self (by positivity), sub_self, mul_zero]

/-- **Near-boundary regime** ($r \le D \le 2r$):
$\mathbb{E}(\hat{p}(D)) = \frac{A(D - r)}{2\pi r^2} - \frac{1}{2} \int_{D - r}^{r}
\frac{\lvert dA(t) \rvert}{A(t - D)}$. -/
theorem expectedHeuristicCurvatureFormula_nearBoundary {r D : ℝ} (hr : 0 < r) (hrD : r ≤ D)
    (hD2r : D ≤ 2 * r) :
    expectedHeuristicCurvatureFormula r D =
      circleSegmentArea r (D - r) / (2 * Real.pi * r ^ 2) -
        (1 / 2 : ℝ) * ∫ t in (D - r)..r,
          circleChordLength r t / circleSegmentArea r (t - D) := by
  have hD0 : 0 ≤ D := hr.le.trans hrD
  rw [expectedHeuristicCurvatureFormula_def, min_eq_right hrD]
  have hcont := integrable_chord_div_seg hr (D := D)
  have hsub1 : uIcc (-r) (D - r) ⊆ Iic D := by
    rw [uIcc_of_le (by linarith)]
    exact fun t ht ↦ mem_Iic.mpr (by linarith [ht.2, hr])
  have hsub2 : uIcc (D - r) r ⊆ Iic D := by
    rw [uIcc_of_le (by linarith)]
    exact fun t ht ↦ mem_Iic.mpr (by linarith [ht.2, hrD])
  have hint1 : IntervalIntegrable
      (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D))) volume
      (-r) (D - r) :=
    (hcont.mono hsub1).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D))) volume
      (D - r) r :=
    (hcont.mono hsub2).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    integral_chord_div_seg_left hr hD0 hD2r]
  have hcongr2 : EqOn (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D)))
      (fun t ↦ circleChordLength r t / circleSegmentArea r (t - D)) (uIcc (D - r) r) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le (by linarith)] at ht
    rw [max_eq_right (by linarith [ht.1])]
  rw [intervalIntegral.integral_congr hcongr2]
  ring

/-- Strict negativity $\mathbb{E}(\hat{p}(D)) < 0$ throughout the interior near-boundary regime
$r \le D < 2r$. -/
theorem expectedHeuristicCurvatureFormula_nearBoundary_neg {r D : ℝ} (hr : 0 < r) (hrD : r ≤ D)
    (hD2r : D < 2 * r) :
    expectedHeuristicCurvatureFormula r D < 0 := by
  rw [expectedHeuristicCurvatureFormula_nearBoundary hr hrD hD2r.le]
  have hle : D - r ≤ r := by linarith
  have hlt : D - r < r := by linarith
  have hI1 : circleSegmentArea r (D - r) / (Real.pi * r ^ 2) =
      ∫ t in (D - r)..r, circleChordLength r t / (Real.pi * r ^ 2) := by
    rw [intervalIntegral.integral_div, integral_circleChordLength hr (by linarith) hle le_rfl,
      circleSegmentArea_self hr, sub_zero]
  have hsub_eq : circleSegmentArea r (D - r) / (2 * Real.pi * r ^ 2) -
      (1 / 2 : ℝ) * (∫ t in (D - r)..r, circleChordLength r t / circleSegmentArea r (t - D)) =
      (1 / 2 : ℝ) * ((∫ t in (D - r)..r, circleChordLength r t / (Real.pi * r ^ 2)) -
        (∫ t in (D - r)..r, circleChordLength r t / circleSegmentArea r (t - D))) := by
    rw [show circleSegmentArea r (D - r) / (2 * Real.pi * r ^ 2) =
        (1 / 2 : ℝ) * (circleSegmentArea r (D - r) / (Real.pi * r ^ 2)) by ring, hI1]
    ring
  have hint_const : IntervalIntegrable (fun t ↦ circleChordLength r t / (Real.pi * r ^ 2))
      volume (D - r) r :=
    ((continuous_circleChordLength r).div_const _).intervalIntegrable _ _
  have hint_var : IntervalIntegrable (fun t ↦ circleChordLength r t / circleSegmentArea r (t - D))
      volume (D - r) r := by
    have hcont : ContinuousOn (fun t ↦ circleChordLength r t / circleSegmentArea r (t - D))
        (uIcc (D - r) r) := by
      refine ContinuousOn.div (continuous_circleChordLength r).continuousOn
        ((continuous_circleSegmentArea r).comp (continuous_id.sub continuous_const)).continuousOn
        fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      exact (circleSegmentArea_pos hr (by linarith [ht.2])).ne'
    exact hcont.intervalIntegrable
  rw [hsub_eq, ← intervalIntegral.integral_sub hint_const hint_var]
  have hneg_diff : 0 < ∫ t in (D - r)..r,
      (circleChordLength r t / circleSegmentArea r (t - D) -
        circleChordLength r t / (Real.pi * r ^ 2)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint_var.sub hint_const)
      (fun t ht ↦ ?_) hlt
    have hch_pos : 0 < circleChordLength r t := by
      rw [circleChordLength_def]
      have hsq : 0 < r ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2, hr]
      positivity
    have hseg_pos : 0 < circleSegmentArea r (t - D) := circleSegmentArea_pos hr (by linarith [ht.2])
    have hseg_lt : circleSegmentArea r (t - D) < Real.pi * r ^ 2 := by
      have hmem1 : (-r : ℝ) ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
      have hmem2 : t - D ∈ Icc (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hanti := strictAntiOn_circleSegmentArea hr hmem1 hmem2 (by linarith [ht.1])
      rwa [circleSegmentArea_neg_self hr] at hanti
    have hpi_pos : 0 < Real.pi * r ^ 2 := by positivity
    rw [sub_pos]
    exact div_lt_div_of_pos_left hch_pos hseg_pos hseg_lt
  have hneg_eq : (∫ t in (D - r)..r,
      (circleChordLength r t / (Real.pi * r ^ 2) -
        circleChordLength r t / circleSegmentArea r (t - D))) =
      -(∫ t in (D - r)..r,
        (circleChordLength r t / circleSegmentArea r (t - D) -
          circleChordLength r t / (Real.pi * r ^ 2))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hneg_eq]
  linarith

/-- **Boundary regime** ($0 \le D \le r$):
$\mathbb{E}(\hat{p}(D)) = \frac{A(D - r)}{2\pi r^2} - \frac{1}{2} \int_{D - r}^{D}
\frac{\lvert dA(t) \rvert}{A(t - D)}$. -/
theorem expectedHeuristicCurvatureFormula_boundary {r D : ℝ} (hr : 0 < r) (hD0 : 0 ≤ D)
    (hDr : D ≤ r) :
    expectedHeuristicCurvatureFormula r D =
      circleSegmentArea r (D - r) / (2 * Real.pi * r ^ 2) -
        (1 / 2 : ℝ) * ∫ t in (D - r)..D,
          circleChordLength r t / circleSegmentArea r (t - D) := by
  rw [expectedHeuristicCurvatureFormula_def, min_eq_left hDr]
  have hcont := integrable_chord_div_seg hr (D := D)
  have hsub1 : uIcc (-r) (D - r) ⊆ Iic D := by
    rw [uIcc_of_le (by linarith)]
    exact fun t ht ↦ mem_Iic.mpr (by linarith [ht.2, hr])
  have hsub2 : uIcc (D - r) D ⊆ Iic D := by
    rw [uIcc_of_le (by linarith)]
    exact fun t ht ↦ ht.2
  have hint1 : IntervalIntegrable
      (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D))) volume
      (-r) (D - r) :=
    (hcont.mono hsub1).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D))) volume
      (D - r) D :=
    (hcont.mono hsub2).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    integral_chord_div_seg_left hr hD0 (by linarith)]
  have hcongr2 : EqOn (fun t ↦ circleChordLength r t / circleSegmentArea r (max (-r) (t - D)))
      (fun t ↦ circleChordLength r t / circleSegmentArea r (t - D)) (uIcc (D - r) D) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le (by linarith)] at ht
    rw [max_eq_right (by linarith [ht.1])]
  rw [intervalIntegral.integral_congr hcongr2]
  ring

/-- **Exact boundary value at $D = 0$**: for $0 < r$,
$\mathbb{E}(\hat{p}(0)) = \frac{1 - \ln 2}{2}$. -/
theorem expectedHeuristicCurvatureFormula_zero {r : ℝ} (hr : 0 < r) :
    expectedHeuristicCurvatureFormula r 0 = (1 - Real.log 2) / 2 := by
  rw [expectedHeuristicCurvatureFormula_boundary hr le_rfl hr.le, zero_sub,
    circleSegmentArea_neg_self hr]
  have hdiv : Real.pi * r ^ 2 / (2 * Real.pi * r ^ 2) = 1 / 2 := by
    have hpi : Real.pi * r ^ 2 ≠ 0 := by positivity
    field_simp [hpi]
  have hint : ∫ t in (-r)..0, circleChordLength r t / circleSegmentArea r t = Real.log 2 := by
    let F : ℝ → ℝ := fun t ↦ -Real.log (circleSegmentArea r t)
    have hcont : ContinuousOn F (Icc (-r) 0) := by
      refine ContinuousOn.neg (ContinuousOn.log (continuous_circleSegmentArea r).continuousOn
        fun t ht ↦ ?_)
      exact (circleSegmentArea_pos hr (lt_of_le_of_lt ht.2 hr)).ne'
    have hderiv : ∀ t ∈ Ioo (-r) 0,
        HasDerivAt F (circleChordLength r t / circleSegmentArea r t) t := by
      intro t ht
      have hA_deriv := hasDerivAt_circleSegmentArea hr ⟨ht.1, ht.2.trans hr⟩
      have hA_ne : circleSegmentArea r t ≠ 0 :=
        (circleSegmentArea_pos hr (ht.2.trans hr)).ne'
      exact ((hA_deriv.log hA_ne).fun_neg).congr_deriv (by ring)
    have hint_f : IntervalIntegrable (fun t ↦ circleChordLength r t / circleSegmentArea r t)
        volume (-r) 0 := by
      have hc : ContinuousOn (fun t ↦ circleChordLength r t / circleSegmentArea r t)
          (Icc (-r) 0) :=
        ContinuousOn.div (continuous_circleChordLength r).continuousOn
          (continuous_circleSegmentArea r).continuousOn
          fun t ht ↦ (circleSegmentArea_pos hr (lt_of_le_of_lt ht.2 hr)).ne'
      exact (uIcc_of_le (by linarith : -r ≤ 0) ▸ hc).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint_f]
    simp only [F, circleSegmentArea_neg_self hr, circleSegmentArea_zero r]
    have hpi_pos : 0 < Real.pi * r ^ 2 := by positivity
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
      ← Real.log_div hpi_pos.ne' (by positivity)]
    congr 1
    field_simp [hpi_pos.ne']
  simp_rw [sub_zero]
  rw [hdiv, hint]
  ring

/-- Positivity at the domain boundary $D = 0$: for $0 < r$, $\mathbb{E}(\hat{p}(0)) > 0$. -/
theorem expectedHeuristicCurvatureFormula_zero_pos {r : ℝ} (hr : 0 < r) :
    0 < expectedHeuristicCurvatureFormula r 0 := by
  rw [expectedHeuristicCurvatureFormula_zero hr]
  have hlt : Real.log 2 < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have := Real.log_lt_log (by norm_num) hexp
    rwa [Real.log_exp] at this
  linarith

/-- Non-vacuity witness at `(r = 1, lam = 1)` across all three regimes on `upperHalfPlane`:
zero expected curvature in the bulk (`D = 3`), strictly negative expected curvature in the
near-boundary regime (`D = 3 / 2`), and strictly positive exact value `(1 - Real.log 2) / 2` at
the boundary (`D = 0`). -/
theorem exists_erg_three_regimes_witness :
    (∫ ω, sampleHeuristicCurvature upperHalfPlane 1 1 (planarPoint 0 3) ω
        ∂poissonConfigMeasure 1 volume = 0) ∧
      (∫ ω, sampleHeuristicCurvature upperHalfPlane 1 1 (planarPoint 0 (3 / 2)) ω
        ∂poissonConfigMeasure 1 volume < 0) ∧
      (∫ ω, sampleHeuristicCurvature upperHalfPlane 1 1 (planarPoint 0 0) ω
        ∂poissonConfigMeasure 1 volume = (1 - Real.log 2) / 2 ∧
        0 < ∫ ω, sampleHeuristicCurvature upperHalfPlane 1 1 (planarPoint 0 0) ω
          ∂poissonConfigMeasure 1 volume) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_sampleHeuristicCurvature_poissonConfigMeasure_planarPoint one_pos one_pos
      (by norm_num), expectedHeuristicCurvatureFormula_bulk one_pos (by norm_num)]
  · rw [integral_sampleHeuristicCurvature_poissonConfigMeasure_planarPoint one_pos one_pos
      (by norm_num)]
    exact expectedHeuristicCurvatureFormula_nearBoundary_neg one_pos (by norm_num) (by norm_num)
  · rw [integral_sampleHeuristicCurvature_poissonConfigMeasure_planarPoint one_pos one_pos le_rfl,
      expectedHeuristicCurvatureFormula_zero one_pos]
  · rw [integral_sampleHeuristicCurvature_poissonConfigMeasure_planarPoint one_pos one_pos le_rfl]
    exact expectedHeuristicCurvatureFormula_zero_pos one_pos

/-- Non-vacuity witness for finite-window `SimpleGraph.geometricGraph` ERGs on `centeredSquare 10`
with `lam = 1`, `r = 1`: almost surely finite vertex sets, unit-disk graph realization, expected
vertex count `100`, expected planted degree `π` at the center `planarPoint 0 0`, and explicit
adjacent vs. non-adjacent finite configuration realization. -/
theorem exists_finiteWindow_geometricGraph_witness :
    (∀ᵐ ω ∂windowPoissonConfigMeasure 1 volume (centeredSquare 10), ω.pts.Finite) ∧
      (∫ ω, ((ω.pts ∩ centeredSquare 10).ncard : ℝ)
        ∂windowPoissonConfigMeasure 1 volume (centeredSquare 10) = 100) ∧
      (∫ ω, (plantedErgDegree 1 (planarPoint 0 0) ω : ℝ)
        ∂windowPoissonConfigMeasure 1 volume (centeredSquare 10) = Real.pi) ∧
      (∃ ω : PointConfig (EuclideanSpace ℝ (Fin 2)),
        (ergGraph 1 (ω.insertPt (planarPoint 0 0))).IsGeometricGraphRealization Subtype.val 1 ∧
        (ergGraph 1 (ω.insertPt (planarPoint 0 0))).IsUnitDiskGraph ∧
        plantedErgDegree 1 (planarPoint 0 0) ω = 1) := by
  have hsq_b : IsBounded (centeredSquare 10) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 10)).subset
      fun p hp ↦ by
        have ⟨hp0, hp1⟩ := mem_centeredSquare_iff.mp hp
        rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 10), dist_sq_eq]
        simp only [PiLp.zero_apply, sub_zero, mem_Icc] at hp0 hp1 ⊢
        nlinarith [hp0.1, hp0.2, hp1.1, hp1.2]
  refine ⟨ae_window_pts_finite_of_isBounded 1 hsq_b (measurableSet_centeredSquare 10), ?_, ?_, ?_⟩
  · rw [integral_ncard_pts_windowPoissonConfigMeasure 1 hsq_b (measurableSet_centeredSquare 10),
      volume_real_centeredSquare (by norm_num)]; norm_num
  · rw [integral_plantedErgDegree_windowPoissonConfigMeasure 1 (measurableSet_centeredSquare 10) 1
      (planarPoint 0 0), diskOverlapArea_def, inter_comm, ← diskSquareArea_def,
      diskSquareArea_eq_pi_mul_sq zero_le_one (by norm_num) (by norm_num)]; norm_num
  · let p₁ : EuclideanSpace ℝ (Fin 2) := planarPoint (1 / 2) 0
    let p₂ : EuclideanSpace ℝ (Fin 2) := planarPoint 2 0
    let ω₀ : PointConfig (EuclideanSpace ℝ (Fin 2)) :=
      (PointConfig.empty.insertPt p₂).insertPt p₁
    have hp0_not : planarPoint 0 0 ∉ ω₀.pts := by
      simp only [ω₀, PointConfig.pts_insertPt, PointConfig.pts_empty, mem_insert_iff,
        mem_empty_iff_false, or_false, p₁, p₂, planarPoint_inj]; norm_num
    have hinter : ω₀.pts ∩ Metric.closedBall (planarPoint 0 0) 1 = {p₁} := by
      ext y
      simp only [ω₀, PointConfig.pts_insertPt, PointConfig.pts_empty, mem_inter_iff,
        mem_insert_iff, mem_empty_iff_false, or_false, mem_singleton_iff, Metric.mem_closedBall]
      constructor
      · rintro ⟨rfl | rfl, hy⟩
        · rfl
        · exfalso; rw [dist_planarPoint] at hy
          have hsq : Real.sqrt ((2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 2 := by
            rw [show (2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
      · rintro rfl
        refine ⟨Or.inl rfl, ?_⟩
        rw [dist_planarPoint,
          show (1 / 2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; norm_num
    refine ⟨ω₀, isGeometricGraphRealization_ergGraph one_pos _, isUnitDiskGraph_ergGraph one_pos _,
      ?_⟩
    rw [plantedErgDegree_eq_ncard_of_notMem _ hp0_not, hinter, ncard_singleton]

end RegimesAndWitnesses
attribute [nolint defsWithUnderscore] circleChordLength circleSegmentArea upperHalfPlane
  diskOverlapArea boundaryOverlapArea plantedErgDegree ergGraph heuristicResistance
  sampleHeuristicCurvature expectedHeuristicCurvatureFormula
end Papers.arxiv_2201_06385

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Probability.Quantization.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2207_14152.Basic

import PaperLib.Probability.Quantization.VoronoiCVT

/-!
# Voronoi Optimality Bridges (`P[|Metric.voronoiCell]` and Compact-Interval Localization)

This module bridges the upstream Graf–Luschgy and centroidal Voronoi theorems from
`PaperLib.Probability.Quantization.Basic` (`ProbabilityTheory.exists_isOptimalNMeans`,
`ProbabilityTheory.IsOptimalNMeans.card_eq_of_infinite_support`) and
`PaperLib.Probability.Quantization.VoronoiCVT`
(`ProbabilityTheory.IsOptimalNMeans.measure_voronoiRegion_pos`,
`ProbabilityTheory.IsOptimalNMeans.measure_frontier_voronoiRegion_eq_zero`,
`ProbabilityTheory.IsOptimalNMeans.eq_setAverage_voronoiRegion`,
`ProbabilityTheory.IsOptimalNMeans.mem_closedConvexHull_support`) to the conditional-measure
`P[|Metric.voronoiCell]` and compact-interval containment forms used in Section 1–3 of
`arXiv:2207.14152v2`.

## Main declarations

- `voronoi_measure_pos`, `voronoi_measure_pos_of_inner`: Proposition 1.1(i) on
  `EuclideanSpace ℝ (Fin d)` and general normed spaces.
- `voronoi_frontier_measure_zero`, `voronoi_frontier_measure_zero_of_inner`: Proposition 1.1(ii)
  on `EuclideanSpace ℝ (Fin d)` and separable real Hilbert spaces.
- `setAverage_eq_integral_cond`: identifies `⨍ x in S, x ∂P` with `∫ x, x ∂(P[|S])`.
- `optimal_quantizer_centroid`, `optimal_quantizer_centroid_of_inner`: Proposition 1.1(iii) on
  `EuclideanSpace ℝ (Fin d)` and separable real Hilbert spaces in terms of
  `P[|Metric.voronoiCell (α : Set E) a]`.
- `card_eq_of_isOptimalQuantizer`, `card_eq_of_isOptimalQuantizer_of_inner`: exact cardinality
  `α.card = n` under infinite support.
- `exists_isOptimalNMeans_of_support_Icc`, `exists_isOptimalQuantizer_of_support_Icc`: existence of
  an optimal set of $n$-means supported in `Icc u v` for any probability measure supported on
  `[u, v]`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Proposition 1.1 (`L247-L255`) and exact cardinality (`L242`): directly supplied by
    `PaperLib.Probability.Quantization.{Basic,VoronoiCVT}`, with conditional-expectation form
    `optimal_quantizer_centroid`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_14152

/-- Every Voronoi cell of an optimal $n$-means for a Borel probability measure with infinite
support and finite second moment has strictly positive measure (Proposition 1.1(i), general
normed-space form). -/
theorem voronoi_measure_pos_of_inner {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) (hsupp : P.support.Infinite)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α)
    {a : E} (ha : a ∈ α) :
    0 < P (Metric.voronoiCell (α : Set E) a) := by
  rw [← voronoiRegion_eq_voronoiCell]
  exact hopt.measure_voronoiRegion_pos hP2.norm.integrable_sq (by simp [hsupp.encard_eq]) ha

/-- Every Voronoi cell of an optimal $n$-means on $\mathbb{R}^d$ has strictly positive measure
(Proposition 1.1(i)). -/
theorem voronoi_measure_pos {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    (hsupp : P.support.Infinite) {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))}
    (hopt : IsOptimalQuantizer P n α) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ α) :
    0 < P (Metric.voronoiCell (α : Set (EuclideanSpace ℝ (Fin d))) a) :=
  voronoi_measure_pos_of_inner hP2 hsupp hopt ha

/-- Any optimal $n$-means ($n \ge 1$) for a Borel probability measure with infinite support and
finite second moment has cardinality exactly $n$ (general normed-space form). -/
theorem card_eq_of_isOptimalQuantizer_of_inner {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) (hsupp : P.support.Infinite)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α) :
    α.card = n :=
  hopt.card_eq_of_infinite_support hP2.norm.integrable_sq hsupp

/-- Any optimal $n$-means ($n \ge 1$) on $\mathbb{R}^d$ for a Borel probability measure with
infinite support and finite second moment has cardinality exactly $n$ (Section 1). -/
theorem card_eq_of_isOptimalQuantizer {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    (hsupp : P.support.Infinite) {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))}
    (hopt : IsOptimalQuantizer P n α) :
    α.card = n :=
  card_eq_of_isOptimalQuantizer_of_inner hP2 hsupp hopt

/-- The boundary (frontier) of any Voronoi cell of an optimal $n$-means for a Borel probability
measure with finite second moment has zero measure (Proposition 1.1(ii), separable Hilbert space
form). -/
theorem voronoi_frontier_measure_zero_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) {n : ℕ} {α : Finset E}
    (hopt : IsOptimalQuantizer P n α) {a : E} (ha : a ∈ α) :
    P (frontier (Metric.voronoiCell (α : Set E) a)) = 0 := by
  rw [← voronoiRegion_eq_voronoiCell]
  exact hopt.measure_frontier_voronoiRegion_eq_zero hP2.norm.integrable_sq ha

/-- The boundary (frontier) of every Voronoi cell of an optimal $n$-means on $\mathbb{R}^d$
has zero measure (Proposition 1.1(ii)). -/
theorem voronoi_frontier_measure_zero {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))} (hopt : IsOptimalQuantizer P n α)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ α) :
    P (frontier (Metric.voronoiCell (α : Set (EuclideanSpace ℝ (Fin d))) a)) = 0 :=
  voronoi_frontier_measure_zero_of_inner hP2 hopt ha

/-- Identification of the Bochner set average `⨍ x in S, x ∂P` with the conditional expectation
`∫ x, x ∂(P[|S])`. -/
theorem setAverage_eq_integral_cond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (S : Set E) :
    ⨍ x in S, x ∂P = ∫ x, x ∂(P[|S]) := by
  rw [setAverage_eq, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
  rfl

/-- Centroid condition (Proposition 1.1(iii), conditional-expectation form): each site
$a \in \alpha$ of an optimal set of $n$-means equals
`∫ x, x ∂(P[|Metric.voronoiCell (α : Set E) a])`, derived from
`ProbabilityTheory.IsOptimalNMeans.eq_setAverage_voronoiRegion`. -/
theorem optimal_quantizer_centroid_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) (hsupp : P.support.Infinite) {n : ℕ} {α : Finset E}
    (hopt : IsOptimalNMeans n P α) {a : E} (ha : a ∈ α) :
    a = ∫ x, x ∂(P[|Metric.voronoiCell (α : Set E) a]) := by
  rw [← voronoiRegion_eq_voronoiCell, ← setAverage_eq_integral_cond]
  exact hopt.eq_setAverage_voronoiRegion hP2.norm.integrable_sq (by simp [hsupp.encard_eq]) ha

/-- Centroid condition (Proposition 1.1(iii), conditional-expectation form on
`EuclideanSpace ℝ (Fin d)`). -/
theorem optimal_quantizer_centroid {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    (hsupp : P.support.Infinite) {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))}
    (hopt : IsOptimalNMeans n P α) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ α) :
    a = ∫ x, x ∂(P[|Metric.voronoiCell (α : Set (EuclideanSpace ℝ (Fin d))) a]) :=
  optimal_quantizer_centroid_of_inner hP2 hsupp hopt ha

private lemma integrable_sq_of_support_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    {u v : ℝ} (hsupp : P (Icc u v)ᶜ = 0) :
    Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P := by
  have hmem : MemLp (id : ℝ → ℝ) 2 P := by
    refine MemLp.of_bound aestronglyMeasurable_id (max |u| |v|) ?_
    filter_upwards [ae_iff.mpr hsupp] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_le_abs u, le_max_left |u| |v|, hx.1],
      by linarith [le_abs_self v, le_max_right |u| |v|, hx.2]⟩
  exact hmem.norm.integrable_sq

/-- Existence of an optimal set of $n$-means contained in $[u, v]$ for any probability measure
supported on a compact interval $[u, v]$ ($u \le v$, $n \ge 1$) with infinite support, derived from
`ProbabilityTheory.exists_isOptimalNMeans` and
`ProbabilityTheory.IsOptimalNMeans.mem_closedConvexHull_support`. -/
theorem exists_isOptimalNMeans_of_support_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    {u v : ℝ} (hsupp : P (Icc u v)ᶜ = 0) (hinf : P.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset ℝ, IsOptimalNMeans n P α ∧ ∀ a ∈ α, a ∈ Icc u v := by
  have hP2 := integrable_sq_of_support_Icc hsupp
  obtain ⟨α, hopt⟩ := ProbabilityTheory.exists_isOptimalNMeans hP2 hn
  refine ⟨α, hopt, fun a ha ↦ ?_⟩
  have hmem_hull := hopt.mem_closedConvexHull_support hP2 (by simp [hinf.encard_eq]) ha
  have hsub : P.support ⊆ Icc u v := Measure.support_subset_of_isClosed isClosed_Icc hsupp
  have hhull : closure (convexHull ℝ P.support) ⊆ Icc u v :=
    isClosed_Icc.closure_subset_iff.mpr (convexHull_min hsub (convex_Icc u v))
  exact hhull hmem_hull

/-- Existence of an optimal set of $n$-means contained in $[u, v]$ for any probability measure
supported on a compact interval $[u, v]$ ($u \le v$, $n \ge 1$). -/
theorem exists_isOptimalQuantizer_of_support_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    {u v : ℝ} (huv : u ≤ v) (hsupp : P (Icc u v)ᶜ = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset ℝ, IsOptimalQuantizer P n α ∧ ∀ a ∈ α, a ∈ Icc u v := by
  have hP2 := integrable_sq_of_support_Icc hsupp
  obtain ⟨α, hopt⟩ := ProbabilityTheory.exists_isOptimalNMeans hP2 hn
  let clamp : ℝ → ℝ := fun a ↦ max u (min v a)
  let α' := α.image clamp
  have hα'_ne : α'.Nonempty := hopt.nonempty.image clamp
  have hα'_card : α'.card ≤ n := Finset.card_image_le.trans hopt.card_le
  have hα'_sub : ∀ a ∈ α', a ∈ Icc u v := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  have hle_clamp : ProbabilityTheory.distortionError P α' ≤
      ProbabilityTheory.distortionError P α := by
    rw [distortionError_eq_integral_minSqDist, distortionError_eq_integral_minSqDist]
    refine integral_mono_ae (integrable_minSqDist_of_integrable_sq hP2 α')
      (integrable_minSqDist_of_integrable_sq hP2 α) ?_
    filter_upwards [ae_iff.mpr hsupp] with x hx
    obtain ⟨a, ha, hmin⟩ := exists_mem_minSqDist_eq hopt.nonempty x
    rw [hmin]
    have hle_a : minSqDist α' x ≤ ‖x - clamp a‖ ^ 2 :=
      minSqDist_le (Finset.mem_image_of_mem clamp ha) x
    have hdist_clamp : |x - clamp a| ≤ |x - a| := by
      dsimp only [clamp]
      rw [abs_le]
      by_cases ha_hi : a ≤ v
      · rw [min_eq_right ha_hi]
        by_cases ha_lo : u ≤ a
        · rw [max_eq_right ha_lo]
          exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [max_eq_left (not_le.mp ha_lo).le]
          exact ⟨by linarith [le_abs_self (x - a), hx.1],
            by linarith [le_abs_self (x - a), not_le.mp ha_lo]⟩
      · rw [min_eq_left (not_le.mp ha_hi).le, max_eq_right huv]
        exact ⟨by linarith [neg_le_abs (x - a), not_le.mp ha_hi],
          by linarith [neg_le_abs (x - a), hx.2]⟩
    calc
      minSqDist α' x ≤ ‖x - clamp a‖ ^ 2 := hle_a
      _ = |x - clamp a| ^ 2 := by rw [Real.norm_eq_abs]
      _ ≤ |x - a| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist_clamp 2
      _ = ‖x - a‖ ^ 2 := by rw [Real.norm_eq_abs]
  have h_eq : ProbabilityTheory.distortionError P α' = ProbabilityTheory.quantizationError n P :=
    le_antisymm (hle_clamp.trans_eq hopt.distortionError_eq_quantizationError)
      (ProbabilityTheory.quantizationError_le_distortionError hα'_ne hα'_card)
  exact ⟨α', isOptimalNMeans_iff_distortionError_eq_quantizationError.mpr
    ⟨hα'_ne, hα'_card, h_eq⟩, hα'_sub⟩

end Papers.arxiv_2207_14152

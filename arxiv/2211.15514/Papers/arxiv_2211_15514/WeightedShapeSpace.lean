module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Basu Bal, Xiaoyang Guo, Tom Needham,
   Anuj Srivastava, "Statistical Shape Analysis of Shape Graphs with Applications to Retinal
   Blood-Vessel Networks", arXiv:2211.15514 (v1), https://arxiv.org/abs/2211.15514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_15514.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.MetricSpace.Length

/-!
# Quotient Metric Spaces and the Geodesic Space of Weighted Shapes

This module formalizes the quotient metric space construction $X / Y$ of Appendix A and the space
of weighted shapes $\mathcal{W} = (\mathcal{S} \times \mathbb{R}_+) / (\mathcal{S} \times \{0\})$
endowed with the one-parameter family of metrics $d_\eta$ and its explicit geodesic segments from
Section 2.3 and Appendix A of `arXiv:2211.15514v1`.

## Main declarations

* `Papers.arxiv_2211_15514.quotientMetricDist`,
  `Papers.arxiv_2211_15514.quotientMetricDist_eq_zero_iff`,
  `Papers.arxiv_2211_15514.propQuotientMetric`: Appendix A, Proposition 1, establishing that
  $d([x], [x']) = \min(\hat{d}(x, x'), \hat{d}(x, Y) + \hat{d}(x', Y))$ is a metric on $X / Y$
  when $Y$ is closed and nonempty.
* `Papers.arxiv_2211_15514.hatWeightedDist`,
  `Papers.arxiv_2211_15514.RawWeightedShapeWith`,
  `Papers.arxiv_2211_15514.isClosed_zeroWeightSlice`,
  `Papers.arxiv_2211_15514.infDist_zeroWeightSlice_eq`: the weighted product metric $\hat{d}_\eta$
  on $\mathcal{S} \times \mathbb{R}_+$, closedness of $\mathcal{S} \times \{0\}$, and the
  closed-form distance $\hat{d}_\eta(([q], w), \mathcal{S} \times \{0\}) = \eta w$.
* `Papers.arxiv_2211_15514.weightedShapeDist`,
  `Papers.arxiv_2211_15514.weightedShapeDist_eq_quotientMetricDist`,
  `Papers.arxiv_2211_15514.weightedShapeMetricSpace`,
  `WeightedShapeWith`: the weighted shape metric $d_\eta$ and its opaque metric-space wrapper.
* `Papers.arxiv_2211_15514.case_a_linear_weight_ineq`,
  `Papers.arxiv_2211_15514.weightedShapeDist_case_a_eq_hat`,
  `Papers.arxiv_2211_15514.isGeodesicSegment_weightedShape_case_a`,
  `Papers.arxiv_2211_15514.isGeodesicSegment_weightedShape_case_b`,
  `Papers.arxiv_2211_15514.isGeodesicSegment_weightedShape_to_zero`,
  `Papers.arxiv_2211_15514.isGeodesicSegment_weightedShape_from_zero`,
  `Papers.arxiv_2211_15514.isGeodesicSegment_weightedShape_zero_zero`: explicit geodesic segments
  in $\mathcal{W}$ across Cases (a), (b), (c), and (d) of Appendix A.
* `Papers.arxiv_2211_15514.instIsGeodesicSpaceWeightedShapeWith`,
  `Papers.arxiv_2211_15514.thm_metric_isGeodesicSpace`,
  `Papers.arxiv_2211_15514.thm_metric_part1_exists`,
  `Papers.arxiv_2211_15514.thm_metric_part1`,
  `Papers.arxiv_2211_15514.thm_metric_part1_of_one_le_weight`,
  `Papers.arxiv_2211_15514.thm_metric_part1_of_max_dist_le`,
  `Papers.arxiv_2211_15514.thm_metric_part1_threshold_counterexample`,
  `Papers.arxiv_2211_15514.thm_metric_part2`,
  `Papers.arxiv_2211_15514.thm_metric_part2_unit_weight`,
  `Papers.arxiv_2211_15514.thm_metric_part2_counterexample_of_ne_one`,
  `Papers.arxiv_2211_15514.thm_metric_part3`,
  `Papers.arxiv_2211_15514.thm_metric_case_b_of_le_threshold`,
  `Papers.arxiv_2211_15514.thm_metric_small_eta_through_zero`: Theorem 1.

## Source correspondence

* Appendix A, Proposition 1 (`main.tex` lines 651–657) ↔
  `quotientMetricDist`, `quotientMetricDist_eq_zero_iff`, `propQuotientMetric`.
* Section 2.3, Equation (4) (`main.tex` lines 304–308) and
  Appendix A (`main.tex` lines 638–671) ↔ `hatWeightedDist`, `isClosed_zeroWeightSlice`,
  `infDist_zeroWeightSlice_eq`, `weightedShapeDist`, `weightedShapeDist_eq_quotientMetricDist`,
  `weightedShapeMetricSpace`, `WeightedShapeWith`.
* Section 2.3, Theorem 1 (`main.tex` lines 311–318) and Appendix A
  (`main.tex` lines 673–728) ↔ `case_a_linear_weight_ineq`, `weightedShapeDist_case_a_eq_hat`,
  `isGeodesicSegment_weightedShape_case_a`, `isGeodesicSegment_weightedShape_case_b`,
  `isGeodesicSegment_weightedShape_to_zero`, `isGeodesicSegment_weightedShape_from_zero`,
  `isGeodesicSegment_weightedShape_zero_zero`, `thm_metric_isGeodesicSpace`,
  `thm_metric_part1_exists`, `thm_metric_part1`, `thm_metric_part1_of_one_le_weight`,
  `thm_metric_part1_of_max_dist_le`, `thm_metric_part2`, `thm_metric_part2_unit_weight`,
  `thm_metric_part3`, `thm_metric_case_b_of_le_threshold`, `thm_metric_small_eta_through_zero`.

## Formalization Notes

* In Theorem 1, item (2) (`main.tex` line 315), the printed formula states
  $d_\eta(([q_0], w_0), ([q_1], 0)) = \eta$ for all $w_0 > 0$. By Equation (4)
  (`main.tex` line 307) and Appendix A (`main.tex` line 661,
  $\hat{d}_\eta(([q], w), \mathcal{S} \times \{0\}) = \eta w$), the exact value is $\eta w_0$
  (`thm_metric_part2`), which equals $\eta$ under the unit-weight convention $w_0 = 1$
  (`thm_metric_part2_unit_weight`), and differs from $\eta$ whenever $w_0 \neq 1$ and $\eta > 0$
  (`thm_metric_part2_counterexample_of_ne_one`).
* In Appendix A, proof of Theorem 1, item (1) (`main.tex` line 722), the threshold for Case (a) is
  written $\eta \ge \frac{1}{2} d_{\mathrm{SRV}}([q_0], [q_1])$. For general positive weights
  $w_0, w_1 > 0$, Case (a) holds if and only if
  $\eta \ge d_{\mathrm{SRV}}([q_0], [q_1]) / (2 \min(w_0, w_1))$ (`thm_metric_part1`), reducing to
  $\eta \ge \frac{1}{2} d_{\mathrm{SRV}}([q_0], [q_1])$ when $w_0, w_1 \ge 1$
  (`thm_metric_part1_of_one_le_weight`), whereas $\eta = \frac{1}{2} d_{\mathrm{SRV}}([q_0], [q_1])$
  fails whenever $\min(w_0, w_1) < 1$ and $d(q_0, q_1) > 0$
  (`thm_metric_part1_threshold_counterexample`).
-/

public section

namespace Papers.arxiv_2211_15514

open Set

private theorem subsetQuotientRel_of_setoid_r {X : Type*} {Y : Set X} {x x' : X}
    (h : (subsetQuotientSetoid Y).r x x') : subsetQuotientRel Y x x' := by
  rw [subsetQuotientRel_def]
  apply toSubsetQuotient_eq_iff.mp
  rw [toSubsetQuotient_def, toSubsetQuotient_def]
  exact Quotient.sound h

private theorem mk_eq_toSubsetQuotient {X : Type*} (Y : Set X) (x : X) :
    Quotient.mk (subsetQuotientSetoid Y) x = toSubsetQuotient Y x :=
  (toSubsetQuotient_def Y x).symm

private theorem mk_eq_mkWeightedShape {S : Type*} (q : S) (w : NNReal) :
    Quotient.mk (subsetQuotientSetoid (zeroWeightSlice S)) (q, w) = mkWeightedShape q w := by
  rw [mkWeightedShape_def, toSubsetQuotient_def]

/-! ### Quotient metric space $X / Y$ -/

section SubsetQuotient

variable {X : Type*} [PseudoMetricSpace X]

/-- Raw distance formula $\min(\hat{d}(x, x'), \hat{d}(x, Y) + \hat{d}(x', Y))$ on `X` prior to
descending to the quotient `X / Y`. -/
noncomputable def rawQuotientDist (Y : Set X) (x x' : X) : ℝ :=
  min (dist x x') (Metric.infDist x Y + Metric.infDist x' Y)

theorem rawQuotientDist_def (Y : Set X) (x x' : X) :
    rawQuotientDist Y x x' = min (dist x x') (Metric.infDist x Y + Metric.infDist x' Y) := by
  rfl

/-- Symmetry of `rawQuotientDist`. -/
theorem rawQuotientDist_comm (Y : Set X) (x x' : X) :
    rawQuotientDist Y x x' = rawQuotientDist Y x' x := by
  simp only [rawQuotientDist_def, dist_comm, add_comm]

/-- When `x ∈ Y`, the raw quotient distance from `x` to `y` simplifies to `Metric.infDist y Y`. -/
theorem rawQuotientDist_of_mem_left {Y : Set X} {x : X} (hx : x ∈ Y) (y : X) :
    rawQuotientDist Y x y = Metric.infDist y Y := by
  rw [rawQuotientDist_def, Metric.infDist_zero_of_mem hx, zero_add, min_eq_right]
  rw [dist_comm]
  exact Metric.infDist_le_dist_of_mem hx

/-- When `y ∈ Y`, the raw quotient distance from `x` to `y` simplifies to `Metric.infDist x Y`. -/
theorem rawQuotientDist_of_mem_right {Y : Set X} (x : X) {y : X} (hy : y ∈ Y) :
    rawQuotientDist Y x y = Metric.infDist x Y := by
  rw [rawQuotientDist_comm, rawQuotientDist_of_mem_left hy]

/-- `rawQuotientDist Y` is invariant under `subsetQuotientRel Y` in both arguments. -/
theorem rawQuotientDist_congr (Y : Set X) {x₁ x₂ y₁ y₂ : X}
    (hx : subsetQuotientRel Y x₁ x₂) (hy : subsetQuotientRel Y y₁ y₂) :
    rawQuotientDist Y x₁ y₁ = rawQuotientDist Y x₂ y₂ := by
  have hleft : ∀ a₁ a₂ b, subsetQuotientRel Y a₁ a₂ →
      rawQuotientDist Y a₁ b = rawQuotientDist Y a₂ b := by
    intro a₁ a₂ b hab
    rw [subsetQuotientRel_def] at hab
    rcases hab with rfl | ⟨ha₁, ha₂⟩
    · rfl
    · rw [rawQuotientDist_of_mem_left ha₁, rawQuotientDist_of_mem_left ha₂]
  refine (hleft x₁ x₂ y₁ hx).trans ?_
  rw [rawQuotientDist_comm Y x₂ y₁, rawQuotientDist_comm Y x₂ y₂]
  exact hleft y₁ y₂ x₂ hy

/-- Quotient distance function $d([x], [x']) = \min(\hat{d}(x, x'), \hat{d}(x, Y) + \hat{d}(x', Y))$
on `SubsetQuotient Y`. -/
noncomputable def quotientMetricDist (Y : Set X) :
    SubsetQuotient Y → SubsetQuotient Y → ℝ :=
  Quotient.lift₂ (rawQuotientDist Y) fun _ _ _ _ hx hy ↦
    rawQuotientDist_congr Y (subsetQuotientRel_of_setoid_r hx) (subsetQuotientRel_of_setoid_r hy)

@[simp]
theorem quotientMetricDist_mk (Y : Set X) (x x' : X) :
    quotientMetricDist Y (toSubsetQuotient Y x) (toSubsetQuotient Y x') =
      min (dist x x') (Metric.infDist x Y + Metric.infDist x' Y) := by
  rw [toSubsetQuotient_def, toSubsetQuotient_def]
  rfl

@[simp]
theorem quotientMetricDist_self (Y : Set X) (q : SubsetQuotient Y) :
    quotientMetricDist Y q q = 0 := by
  refine Quotient.inductionOn q fun x ↦ ?_
  rw [mk_eq_toSubsetQuotient, quotientMetricDist_mk, dist_self,
    min_eq_left (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]

/-- Symmetry of `quotientMetricDist`. -/
theorem quotientMetricDist_comm (Y : Set X) (q₁ q₂ : SubsetQuotient Y) :
    quotientMetricDist Y q₁ q₂ = quotientMetricDist Y q₂ q₁ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  rw [mk_eq_toSubsetQuotient, mk_eq_toSubsetQuotient, quotientMetricDist_mk, quotientMetricDist_mk,
    dist_comm, add_comm]

/-- Nonnegativity of `quotientMetricDist`. -/
theorem quotientMetricDist_nonneg (Y : Set X) (q₁ q₂ : SubsetQuotient Y) :
    0 ≤ quotientMetricDist Y q₁ q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  rw [mk_eq_toSubsetQuotient, mk_eq_toSubsetQuotient, quotientMetricDist_mk]
  exact le_min dist_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)

/-- Triangle inequality for `quotientMetricDist`. -/
theorem quotientMetricDist_triangle (Y : Set X) (q₁ q₂ q₃ : SubsetQuotient Y) :
    quotientMetricDist Y q₁ q₃ ≤
      quotientMetricDist Y q₁ q₂ + quotientMetricDist Y q₂ q₃ := by
  refine Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦ ?_
  rw [mk_eq_toSubsetQuotient, mk_eq_toSubsetQuotient, mk_eq_toSubsetQuotient,
    quotientMetricDist_mk, quotientMetricDist_mk, quotientMetricDist_mk]
  have hxz : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  have hxy : Metric.infDist x Y ≤ Metric.infDist y Y + dist x y :=
    Metric.infDist_le_infDist_add_dist
  have hzy : Metric.infDist z Y ≤ Metric.infDist y Y + dist y z := by
    rw [dist_comm]
    exact Metric.infDist_le_infDist_add_dist
  have hy0 : 0 ≤ Metric.infDist y Y := Metric.infDist_nonneg
  have hl : min (dist x z) (Metric.infDist x Y + Metric.infDist z Y) ≤ dist x z :=
    min_le_left _ _
  have hr : min (dist x z) (Metric.infDist x Y + Metric.infDist z Y) ≤
      Metric.infDist x Y + Metric.infDist z Y :=
    min_le_right _ _
  rcases min_cases (dist x y) (Metric.infDist x Y + Metric.infDist y Y) with
      ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases (dist y z) (Metric.infDist y Y + Metric.infDist z Y) with
      ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    linarith

/-- Pseudometric space structure on the subset quotient `X / Y` endowed with
`quotientMetricDist Y`. -/
@[instance_reducible]
noncomputable def subsetQuotientPseudoMetricSpace (Y : Set X) :
    PseudoMetricSpace (SubsetQuotient Y) where
  dist := quotientMetricDist Y
  dist_self := quotientMetricDist_self Y
  dist_comm := quotientMetricDist_comm Y
  dist_triangle := quotientMetricDist_triangle Y

end SubsetQuotient

section SubsetQuotientMetric

variable {X : Type*} [MetricSpace X] {Y : Set X}

/-- In a metric space `X` with a closed nonempty subset `Y`, `quotientMetricDist Y` vanishes if and
only if the two quotient classes are equal. -/
theorem quotientMetricDist_eq_zero_iff (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty)
    (q₁ q₂ : SubsetQuotient Y) :
    quotientMetricDist Y q₁ q₂ = 0 ↔ q₁ = q₂ := by
  refine ⟨?_, fun h ↦ h ▸ quotientMetricDist_self Y q₁⟩
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ h ↦ ?_
  rw [mk_eq_toSubsetQuotient, mk_eq_toSubsetQuotient] at h ⊢
  rw [quotientMetricDist_mk] at h
  apply toSubsetQuotient_eq_iff.mpr
  rcases min_cases (dist x₁ x₂) (Metric.infDist x₁ Y + Metric.infDist x₂ Y) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩
  · exact Or.inl (dist_eq_zero.mp (hmin.symm.trans h))
  · have hsum : Metric.infDist x₁ Y + Metric.infDist x₂ Y = 0 := hmin.symm.trans h
    have h1 : 0 ≤ Metric.infDist x₁ Y := Metric.infDist_nonneg
    have h2 : 0 ≤ Metric.infDist x₂ Y := Metric.infDist_nonneg
    have hx₁ : Metric.infDist x₁ Y = 0 := by linarith
    have hx₂ : Metric.infDist x₂ Y = 0 := by linarith
    exact Or.inr ⟨(hY_closed.mem_iff_infDist_zero hY_ne).mpr hx₁,
      (hY_closed.mem_iff_infDist_zero hY_ne).mpr hx₂⟩

/-- If $(X, \hat{d})$ is a metric space and $Y \subseteq X$ is a closed nonempty subset, then
$d([x], [x']) = \min(\hat{d}(x, x'), \hat{d}(x, Y) + \hat{d}(x', Y))$ defines a metric space
structure on the quotient $X / Y$. -/
@[instance_reducible]
noncomputable def propQuotientMetric (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty) :
    MetricSpace (SubsetQuotient Y) where
  toPseudoMetricSpace := subsetQuotientPseudoMetricSpace Y
  eq_of_dist_eq_zero h := (quotientMetricDist_eq_zero_iff hY_closed hY_ne _ _).mp h

end SubsetQuotientMetric

/-! ### Weighted product metric $\hat{d}_\eta$ and quotient metric $d_\eta$ -/

section WeightedShapeMetric

/-- The weighted product metric
$\hat{d}_\eta(([q_0], w_0), ([q_1], w_1)) = d_{\mathrm{SRV}}([q_0], [q_1]) + \eta |w_0 - w_1|$
on $\mathcal{S} \times \mathbb{R}_+$. -/
noncomputable def hatWeightedDist {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (p₀ p₁ : RawWeightedShape S) : ℝ :=
  dist p₀.1 p₁.1 + η * |(p₀.2 : ℝ) - (p₁.2 : ℝ)|

theorem hatWeightedDist_def {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (p₀ p₁ : RawWeightedShape S) :
    hatWeightedDist η p₀ p₁ = dist p₀.1 p₁.1 + η * |(p₀.2 : ℝ) - (p₁.2 : ℝ)| := by
  rfl

@[simp]
theorem hatWeightedDist_self {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (p : RawWeightedShape S) :
    hatWeightedDist η p p = 0 := by
  simp [hatWeightedDist_def]

/-- Symmetry of `hatWeightedDist`. -/
theorem hatWeightedDist_comm {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (p₀ p₁ : RawWeightedShape S) :
    hatWeightedDist η p₀ p₁ = hatWeightedDist η p₁ p₀ := by
  simp only [hatWeightedDist_def, dist_comm, abs_sub_comm]

/-- Nonnegativity of `hatWeightedDist` when `0 ≤ η`. -/
theorem hatWeightedDist_nonneg {S : Type*} [PseudoMetricSpace S] {η : ℝ} (hη : 0 ≤ η)
    (p₀ p₁ : RawWeightedShape S) :
    0 ≤ hatWeightedDist η p₀ p₁ :=
  add_nonneg dist_nonneg (mul_nonneg hη (abs_nonneg _))

/-- Triangle inequality for `hatWeightedDist` when `0 ≤ η`. -/
theorem hatWeightedDist_triangle {S : Type*} [PseudoMetricSpace S] {η : ℝ} (hη : 0 ≤ η)
    (p₀ p₁ p₂ : RawWeightedShape S) :
    hatWeightedDist η p₀ p₂ ≤ hatWeightedDist η p₀ p₁ + hatWeightedDist η p₁ p₂ := by
  rw [hatWeightedDist_def, hatWeightedDist_def, hatWeightedDist_def]
  have hd : dist p₀.1 p₂.1 ≤ dist p₀.1 p₁.1 + dist p₁.1 p₂.1 := dist_triangle _ _ _
  have hw : |(p₀.2 : ℝ) - (p₂.2 : ℝ)| ≤
      |(p₀.2 : ℝ) - (p₁.2 : ℝ)| + |(p₁.2 : ℝ) - (p₂.2 : ℝ)| :=
    abs_sub_le (p₀.2 : ℝ) (p₁.2 : ℝ) (p₂.2 : ℝ)
  have hηw := mul_le_mul_of_nonneg_left hw hη
  linarith

/-- For `[MetricSpace S]` and `0 < η`, `hatWeightedDist η p₀ p₁ = 0` if and only if `p₀ = p₁`. -/
theorem hatWeightedDist_eq_zero_iff {S : Type*} [MetricSpace S] {η : ℝ} (hη : 0 < η)
    {p₀ p₁ : RawWeightedShape S} :
    hatWeightedDist η p₀ p₁ = 0 ↔ p₀ = p₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hatWeightedDist_self η p₀⟩
  rw [hatWeightedDist_def] at h
  have hd_nonneg : 0 ≤ dist p₀.1 p₁.1 := dist_nonneg
  have hw_nonneg : 0 ≤ η * |(p₀.2 : ℝ) - (p₁.2 : ℝ)| :=
    mul_nonneg hη.le (abs_nonneg _)
  have hd0 : dist p₀.1 p₁.1 = 0 := by linarith
  have hw0 : η * |(p₀.2 : ℝ) - (p₁.2 : ℝ)| = 0 := by linarith
  have habs0 : |(p₀.2 : ℝ) - (p₁.2 : ℝ)| = 0 :=
    (mul_eq_zero.mp hw0).resolve_left hη.ne'
  ext
  · exact dist_eq_zero.mp hd0
  · exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

/-- Opaque wrapper around `RawWeightedShape S` carrying the weighted product metric
`hatWeightedDist η`. -/
@[ext]
structure RawWeightedShapeWith (_η : ℝ) (S : Type*) where
  /-- Underlying pair `(q, w) : RawWeightedShape S`. -/
  val : RawWeightedShape S

/-- Wrap a pair `(q, w) : RawWeightedShape S` into `RawWeightedShapeWith η S`. -/
def toRawWeightedShapeWith (η : ℝ) {S : Type*} (p : RawWeightedShape S) :
    RawWeightedShapeWith η S :=
  ⟨p⟩

/-- Unwrap an element of `RawWeightedShapeWith η S` to `RawWeightedShape S`. -/
def ofRawWeightedShapeWith {η : ℝ} {S : Type*} (p : RawWeightedShapeWith η S) :
    RawWeightedShape S :=
  p.val

@[simp]
theorem ofRawWeightedShapeWith_toRawWeightedShapeWith (η : ℝ) {S : Type*}
    (p : RawWeightedShape S) :
    ofRawWeightedShapeWith (toRawWeightedShapeWith η p) = p := by
  rfl

@[simp]
theorem toRawWeightedShapeWith_ofRawWeightedShapeWith {η : ℝ} {S : Type*}
    (p : RawWeightedShapeWith η S) :
    toRawWeightedShapeWith η (ofRawWeightedShapeWith p) = p := by
  rfl

/-- `PseudoMetricSpace` instance on `RawWeightedShapeWith η S` with distance `hatWeightedDist η`. -/
noncomputable instance instPseudoMetricSpaceRawWeightedShapeWith {S : Type*}
    [PseudoMetricSpace S] (η : ℝ) [hη : Fact (0 < η)] :
    PseudoMetricSpace (RawWeightedShapeWith η S) where
  dist p₀ p₁ := hatWeightedDist η (ofRawWeightedShapeWith p₀) (ofRawWeightedShapeWith p₁)
  dist_self p := hatWeightedDist_self η (ofRawWeightedShapeWith p)
  dist_comm p₀ p₁ := hatWeightedDist_comm η _ _
  dist_triangle p₀ p₁ p₂ := hatWeightedDist_triangle hη.out.le _ _ _

/-- `MetricSpace` instance on `RawWeightedShapeWith η S` with distance `hatWeightedDist η`. -/
noncomputable instance instMetricSpaceRawWeightedShapeWith {S : Type*}
    [MetricSpace S] (η : ℝ) [hη : Fact (0 < η)] :
    MetricSpace (RawWeightedShapeWith η S) where
  toPseudoMetricSpace := instPseudoMetricSpaceRawWeightedShapeWith η
  eq_of_dist_eq_zero h := by
    apply RawWeightedShapeWith.ext
    exact (hatWeightedDist_eq_zero_iff hη.out).mp h

@[simp]
theorem dist_toRawWeightedShapeWith {S : Type*} [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)]
    (p₀ p₁ : RawWeightedShape S) :
    dist (toRawWeightedShapeWith η p₀) (toRawWeightedShapeWith η p₁) = hatWeightedDist η p₀ p₁ := by
  rfl

/-- The zero-weight slice viewed as a subset of `RawWeightedShapeWith η S`. -/
def zeroWeightSliceWith (η : ℝ) (S : Type*) : Set (RawWeightedShapeWith η S) :=
  {p | (ofRawWeightedShapeWith p).2 = 0}

@[simp]
theorem mem_zeroWeightSliceWith_iff {η : ℝ} {S : Type*} {p : RawWeightedShapeWith η S} :
    p ∈ zeroWeightSliceWith η S ↔ (ofRawWeightedShapeWith p).2 = 0 := by
  rfl

/-- The zero-weight slice $\mathcal{S} \times \{0\}$ is closed with respect to the weighted product
metric $\hat{d}_\eta$ for $\eta > 0$. -/
theorem isClosed_zeroWeightSlice {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    [hη : Fact (0 < η)] :
    IsClosed (zeroWeightSliceWith η S) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  have hw_ne : (ofRawWeightedShapeWith p).2 ≠ 0 := hp
  have hw_pos : 0 < ((ofRawWeightedShapeWith p).2 : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw_ne)
  refine ⟨η * ((ofRawWeightedShapeWith p).2 : ℝ), mul_pos hη.out hw_pos, fun p' hp' hmem ↦ ?_⟩
  rw [Metric.mem_ball] at hp'
  rw [← toRawWeightedShapeWith_ofRawWeightedShapeWith p',
    ← toRawWeightedShapeWith_ofRawWeightedShapeWith p, dist_toRawWeightedShapeWith,
    hatWeightedDist_def, ofRawWeightedShapeWith_toRawWeightedShapeWith] at hp'
  have hp'0 : ((ofRawWeightedShapeWith p').2 : ℝ) = 0 := congrArg NNReal.toReal hmem
  rw [hp'0, zero_sub, abs_neg, abs_of_pos hw_pos] at hp'
  have hd_nonneg : 0 ≤ dist (ofRawWeightedShapeWith p').1 (ofRawWeightedShapeWith p).1 :=
    dist_nonneg
  linarith

/-- Closed-form distance from $([q], w)$ to the zero-weight slice $\mathcal{S} \times \{0\}$ under
$\hat{d}_\eta$: $\hat{d}_\eta(([q], w), \mathcal{S} \times \{0\}) = \eta w$. -/
theorem infDist_zeroWeightSlice_eq {S : Type*} [PseudoMetricSpace S] {η : ℝ}
    [hη : Fact (0 < η)] (q : S) (w : NNReal) :
    Metric.infDist (toRawWeightedShapeWith η (q, w)) (zeroWeightSliceWith η S) =
      η * (w : ℝ) := by
  have hmem0 : toRawWeightedShapeWith η (q, 0) ∈ zeroWeightSliceWith η S := rfl
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hmem0).trans_eq ?_
    rw [dist_toRawWeightedShapeWith, hatWeightedDist_def, dist_self, zero_add, NNReal.coe_zero,
      sub_zero, abs_of_nonneg w.coe_nonneg]
  · rw [Metric.le_infDist ⟨toRawWeightedShapeWith η (q, 0), hmem0⟩]
    intro p hp
    have hp0 : ((ofRawWeightedShapeWith p).2 : ℝ) = 0 := congrArg NNReal.toReal hp
    rw [← toRawWeightedShapeWith_ofRawWeightedShapeWith p, dist_toRawWeightedShapeWith,
      hatWeightedDist_def, hp0, sub_zero, abs_of_nonneg w.coe_nonneg]
    linarith [dist_nonneg (x := q) (y := (ofRawWeightedShapeWith p).1)]

/-- Canonical bijection from `WeightedShape S` to the subset quotient of `RawWeightedShapeWith η S`
modulo `zeroWeightSliceWith η S`. -/
def toWeightedShapeRawQuotient {S : Type*} (η : ℝ) :
    WeightedShape S → SubsetQuotient (zeroWeightSliceWith η S) :=
  Quotient.lift
    (fun p : RawWeightedShape S ↦
      toSubsetQuotient (zeroWeightSliceWith η S) (toRawWeightedShapeWith η p))
    (fun p₁ p₂ h ↦ by
      have hrel := subsetQuotientRel_of_setoid_r h
      rw [subsetQuotientRel_def] at hrel
      apply toSubsetQuotient_eq_iff.mpr
      rcases hrel with rfl | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · exact Or.inr
          ⟨mem_zeroWeightSliceWith_iff.mpr (mem_zeroWeightSlice_iff.mp h₁),
           mem_zeroWeightSliceWith_iff.mpr (mem_zeroWeightSlice_iff.mp h₂)⟩)

@[simp]
theorem toWeightedShapeRawQuotient_mk {S : Type*} (η : ℝ) (q : S) (w : NNReal) :
    toWeightedShapeRawQuotient η (mkWeightedShape q w) =
      toSubsetQuotient (zeroWeightSliceWith η S) (toRawWeightedShapeWith η (q, w)) := by
  rw [mkWeightedShape_def, toSubsetQuotient_def]
  rfl

theorem toWeightedShapeRawQuotient_injective {S : Type*} (η : ℝ) :
    Function.Injective (toWeightedShapeRawQuotient (S := S) η) := by
  intro x y h
  refine Quotient.inductionOn₂ x y (fun ⟨q₀, w₀⟩ ⟨q₁, w₁⟩ h ↦ ?_) h
  rw [mk_eq_mkWeightedShape, mk_eq_mkWeightedShape] at h ⊢
  rw [toWeightedShapeRawQuotient_mk, toWeightedShapeRawQuotient_mk, toSubsetQuotient_eq_iff] at h
  rw [mkWeightedShape_eq_iff]
  rcases h with h | ⟨h₀, h₁⟩
  · have h' := congrArg ofRawWeightedShapeWith h
    exact Or.inl (Prod.mk.injEq _ _ _ _ |>.mp h')
  · exact Or.inr ⟨h₀, h₁⟩

/-- Raw weighted shape distance formula
$\min(d_{\mathrm{SRV}}([q_0], [q_1]) + \eta |w_0 - w_1|, \eta (w_0 + w_1))$ on
`RawWeightedShape S`. -/
noncomputable def rawWeightedShapeDist {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (p₀ p₁ : RawWeightedShape S) : ℝ :=
  min (dist p₀.1 p₁.1 + η * |(p₀.2 : ℝ) - (p₁.2 : ℝ)|) (η * ((p₀.2 : ℝ) + (p₁.2 : ℝ)))

theorem rawWeightedShapeDist_def {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (p₀ p₁ : RawWeightedShape S) :
    rawWeightedShapeDist η p₀ p₁ =
      min (dist p₀.1 p₁.1 + η * |(p₀.2 : ℝ) - (p₁.2 : ℝ)|) (η * ((p₀.2 : ℝ) + (p₁.2 : ℝ))) := by
  rfl

/-- Symmetry of `rawWeightedShapeDist`. -/
theorem rawWeightedShapeDist_comm {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (p₀ p₁ : RawWeightedShape S) :
    rawWeightedShapeDist η p₀ p₁ = rawWeightedShapeDist η p₁ p₀ := by
  simp only [rawWeightedShapeDist_def, dist_comm, abs_sub_comm, add_comm ((p₀.2 : ℝ))]

/-- When `p₀.2 = 0`, `rawWeightedShapeDist η p₀ p₁` simplifies to `η * (p₁.2 : ℝ)`. -/
theorem rawWeightedShapeDist_of_zero_left {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    {p₀ : RawWeightedShape S} (hp₀ : p₀.2 = 0) (p₁ : RawWeightedShape S) :
    rawWeightedShapeDist η p₀ p₁ = η * (p₁.2 : ℝ) := by
  simp only [rawWeightedShapeDist_def, hp₀, NNReal.coe_zero, zero_sub, abs_neg,
    abs_of_nonneg p₁.2.coe_nonneg, zero_add]
  exact min_eq_right (le_add_of_nonneg_left dist_nonneg)

/-- `rawWeightedShapeDist η` respects `subsetQuotientRel (zeroWeightSlice S)` in both arguments. -/
theorem rawWeightedShapeDist_congr {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    {x₁ x₂ y₁ y₂ : RawWeightedShape S}
    (hx : subsetQuotientRel (zeroWeightSlice S) x₁ x₂)
    (hy : subsetQuotientRel (zeroWeightSlice S) y₁ y₂) :
    rawWeightedShapeDist η x₁ y₁ = rawWeightedShapeDist η x₂ y₂ := by
  have hleft : ∀ a₁ a₂ b, subsetQuotientRel (zeroWeightSlice S) a₁ a₂ →
      rawWeightedShapeDist η a₁ b = rawWeightedShapeDist η a₂ b := by
    intro a₁ a₂ b hab
    rw [subsetQuotientRel_def] at hab
    rcases hab with rfl | ⟨ha₁, ha₂⟩
    · rfl
    · rw [rawWeightedShapeDist_of_zero_left η (mem_zeroWeightSlice_iff.mp ha₁),
        rawWeightedShapeDist_of_zero_left η (mem_zeroWeightSlice_iff.mp ha₂)]
  refine (hleft x₁ x₂ y₁ hx).trans ?_
  rw [rawWeightedShapeDist_comm η x₂ y₁, rawWeightedShapeDist_comm η x₂ y₂]
  exact hleft y₁ y₂ x₂ hy

/-- The one-parameter family of distances
$d_\eta(([q_0], w_0), ([q_1], w_1)) = \min(d([q_0], [q_1]) + \eta |w_0 - w_1|, \eta (w_0 + w_1))$
on `WeightedShape S`. -/
noncomputable def weightedShapeDist {S : Type*} [PseudoMetricSpace S] (η : ℝ) :
    WeightedShape S → WeightedShape S → ℝ :=
  Quotient.lift₂ (rawWeightedShapeDist η) fun _ _ _ _ hx hy ↦
    rawWeightedShapeDist_congr η (subsetQuotientRel_of_setoid_r hx)
      (subsetQuotientRel_of_setoid_r hy)

@[simp]
theorem weightedShapeDist_mk {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (q₀ q₁ : S) (w₀ w₁ : NNReal) :
    weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
      min (dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)|) (η * ((w₀ : ℝ) + (w₁ : ℝ))) := by
  rw [mkWeightedShape_def, mkWeightedShape_def, toSubsetQuotient_def, toSubsetQuotient_def]
  rfl

/-- For `0 < η`, `weightedShapeDist η` coincides with the quotient metric `quotientMetricDist`
induced by `hatWeightedDist η` on `RawWeightedShapeWith η S` modulo `zeroWeightSliceWith η S`. -/
theorem weightedShapeDist_eq_quotientMetricDist {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    [hη : Fact (0 < η)] (x y : WeightedShape S) :
    weightedShapeDist η x y =
      quotientMetricDist (X := RawWeightedShapeWith η S) (zeroWeightSliceWith η S)
        (toWeightedShapeRawQuotient η x) (toWeightedShapeRawQuotient η y) := by
  refine Quotient.inductionOn₂ x y fun ⟨q₀, w₀⟩ ⟨q₁, w₁⟩ ↦ ?_
  rw [mk_eq_mkWeightedShape, mk_eq_mkWeightedShape, weightedShapeDist_mk,
    toWeightedShapeRawQuotient_mk, toWeightedShapeRawQuotient_mk, quotientMetricDist_mk,
    dist_toRawWeightedShapeWith, hatWeightedDist_def, infDist_zeroWeightSlice_eq q₀ w₀,
    infDist_zeroWeightSlice_eq q₁ w₁, ← mul_add]

/-- Symmetry of `weightedShapeDist`. -/
theorem weightedShapeDist_comm {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    (x y : WeightedShape S) :
    weightedShapeDist η x y = weightedShapeDist η y x := by
  refine Quotient.inductionOn₂ x y fun ⟨q₀, w₀⟩ ⟨q₁, w₁⟩ ↦ ?_
  rw [mk_eq_mkWeightedShape, mk_eq_mkWeightedShape, weightedShapeDist_mk, weightedShapeDist_mk,
    dist_comm, abs_sub_comm, add_comm (w₀ : ℝ)]

/-- Reflexivity of `weightedShapeDist` when `0 < η`. -/
theorem weightedShapeDist_self {S : Type*} [PseudoMetricSpace S] {η : ℝ} (hη : 0 < η)
    (x : WeightedShape S) :
    weightedShapeDist η x x = 0 := by
  let _ : Fact (0 < η) := ⟨hη⟩
  rw [weightedShapeDist_eq_quotientMetricDist η x x]
  exact quotientMetricDist_self (X := RawWeightedShapeWith η S) (zeroWeightSliceWith η S)
    (toWeightedShapeRawQuotient η x)

/-- Nonnegativity of `weightedShapeDist` when `0 < η`. -/
theorem weightedShapeDist_nonneg {S : Type*} [PseudoMetricSpace S] {η : ℝ} (hη : 0 < η)
    (x y : WeightedShape S) :
    0 ≤ weightedShapeDist η x y := by
  let _ : Fact (0 < η) := ⟨hη⟩
  rw [weightedShapeDist_eq_quotientMetricDist η x y]
  exact quotientMetricDist_nonneg (X := RawWeightedShapeWith η S) (zeroWeightSliceWith η S)
    (toWeightedShapeRawQuotient η x) (toWeightedShapeRawQuotient η y)

/-- Triangle inequality for `weightedShapeDist` when `0 < η`. -/
theorem weightedShapeDist_triangle {S : Type*} [PseudoMetricSpace S] {η : ℝ} (hη : 0 < η)
    (x y z : WeightedShape S) :
    weightedShapeDist η x z ≤ weightedShapeDist η x y + weightedShapeDist η y z := by
  let _ : Fact (0 < η) := ⟨hη⟩
  rw [weightedShapeDist_eq_quotientMetricDist η x z,
    weightedShapeDist_eq_quotientMetricDist η x y,
    weightedShapeDist_eq_quotientMetricDist η y z]
  exact quotientMetricDist_triangle (X := RawWeightedShapeWith η S)
    (zeroWeightSliceWith η S) (toWeightedShapeRawQuotient η x) (toWeightedShapeRawQuotient η y)
    (toWeightedShapeRawQuotient η z)

/-- Pseudometric space structure on `WeightedShape S` endowed with `weightedShapeDist η` for
`0 < η`. -/
@[instance_reducible]
noncomputable def weightedShapePseudoMetricSpace {S : Type*} [PseudoMetricSpace S] {η : ℝ}
    (hη : 0 < η) : PseudoMetricSpace (WeightedShape S) where
  dist := weightedShapeDist η
  dist_self := weightedShapeDist_self hη
  dist_comm := weightedShapeDist_comm η
  dist_triangle := weightedShapeDist_triangle hη

/-- For `[MetricSpace S]` and `0 < η`, `weightedShapeDist η x y = 0` if and only if `x = y`. -/
theorem weightedShapeDist_eq_zero_iff {S : Type*} [MetricSpace S] {η : ℝ} (hη : 0 < η)
    (x y : WeightedShape S) :
    weightedShapeDist η x y = 0 ↔ x = y := by
  let _ : Fact (0 < η) := ⟨hη⟩
  refine ⟨?_, fun h ↦ h ▸ weightedShapeDist_self hη x⟩
  refine Quotient.inductionOn₂ x y fun ⟨q₀, w₀⟩ ⟨q₁, w₁⟩ h ↦ ?_
  have hne : (zeroWeightSliceWith η S).Nonempty := ⟨toRawWeightedShapeWith η (q₀, 0), rfl⟩
  rw [weightedShapeDist_eq_quotientMetricDist η,
    quotientMetricDist_eq_zero_iff (X := RawWeightedShapeWith η S)
      (isClosed_zeroWeightSlice η) hne] at h
  exact toWeightedShapeRawQuotient_injective η h

/-- Metric space structure on `WeightedShape S` endowed with `weightedShapeDist η` for
`[MetricSpace S]` and `0 < η`, derived from `propQuotientMetric`. -/
@[instance_reducible]
noncomputable def weightedShapeMetricSpace {S : Type*} [MetricSpace S] {η : ℝ}
    (hη : 0 < η) : MetricSpace (WeightedShape S) where
  toPseudoMetricSpace := weightedShapePseudoMetricSpace hη
  eq_of_dist_eq_zero h := (weightedShapeDist_eq_zero_iff hη _ _).mp h

/-- Opaque wrapper around `WeightedShape S` carrying the `PseudoMetricSpace` and `MetricSpace`
instances for `weightedShapeDist η` whenever `[Fact (0 < η)]` is in scope. -/
@[ext]
structure WeightedShapeWith (_η : ℝ) (S : Type*) where
  /-- Underlying weighted shape in `WeightedShape S`. -/
  val : WeightedShape S

/-- Wrap a weighted shape `x : WeightedShape S` into `WeightedShapeWith η S`. -/
def toWeightedShapeWith (η : ℝ) {S : Type*} (x : WeightedShape S) :
    WeightedShapeWith η S :=
  ⟨x⟩

/-- Unwrap an element of `WeightedShapeWith η S` to `WeightedShape S`. -/
def ofWeightedShapeWith {η : ℝ} {S : Type*} (x : WeightedShapeWith η S) :
    WeightedShape S :=
  x.val

@[simp]
theorem ofWeightedShapeWith_toWeightedShapeWith (η : ℝ) {S : Type*} (x : WeightedShape S) :
    ofWeightedShapeWith (toWeightedShapeWith η x) = x := by
  rfl

@[simp]
theorem toWeightedShapeWith_ofWeightedShapeWith {η : ℝ} {S : Type*}
    (x : WeightedShapeWith η S) :
    toWeightedShapeWith η (ofWeightedShapeWith x) = x := by
  rfl

theorem toWeightedShapeWith_injective (η : ℝ) {S : Type*} :
    Function.Injective (toWeightedShapeWith η (S := S)) :=
  fun _ _ h ↦ congrArg ofWeightedShapeWith h

/-- The nonnegative weight of an element of `WeightedShapeWith η S`. -/
def WeightedShapeWith.weight {η : ℝ} {S : Type*} (x : WeightedShapeWith η S) : NNReal :=
  (ofWeightedShapeWith x).weight

@[simp]
theorem WeightedShapeWith.weight_toWeightedShapeWith (η : ℝ) {S : Type*} (x : WeightedShape S) :
    (toWeightedShapeWith η x).weight = x.weight := by
  rfl

/-- `PseudoMetricSpace` instance on `WeightedShapeWith η S` for `[Fact (0 < η)]`. -/
noncomputable instance instPseudoMetricSpaceWeightedShapeWith {S : Type*}
    [PseudoMetricSpace S] (η : ℝ) [hη : Fact (0 < η)] :
    PseudoMetricSpace (WeightedShapeWith η S) where
  dist x y := weightedShapeDist η (ofWeightedShapeWith x) (ofWeightedShapeWith y)
  dist_self x := weightedShapeDist_self hη.out (ofWeightedShapeWith x)
  dist_comm x y := weightedShapeDist_comm η (ofWeightedShapeWith x) (ofWeightedShapeWith y)
  dist_triangle x y z :=
    weightedShapeDist_triangle hη.out (ofWeightedShapeWith x) (ofWeightedShapeWith y)
      (ofWeightedShapeWith z)

/-- `MetricSpace` instance on `WeightedShapeWith η S` for `[MetricSpace S]` and
`[Fact (0 < η)]`. -/
noncomputable instance instMetricSpaceWeightedShapeWith {S : Type*}
    [MetricSpace S] (η : ℝ) [hη : Fact (0 < η)] :
    MetricSpace (WeightedShapeWith η S) where
  toPseudoMetricSpace := instPseudoMetricSpaceWeightedShapeWith η
  eq_of_dist_eq_zero h := by
    apply WeightedShapeWith.ext
    exact (weightedShapeDist_eq_zero_iff hη.out _ _).mp h

@[simp]
theorem dist_toWeightedShapeWith {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    [Fact (0 < η)] (x y : WeightedShape S) :
    dist (toWeightedShapeWith η x) (toWeightedShapeWith η y) = weightedShapeDist η x y := by
  rfl

theorem dist_weightedShapeWith_mk {S : Type*} [PseudoMetricSpace S] (η : ℝ)
    [Fact (0 < η)] (q₀ q₁ : S) (w₀ w₁ : NNReal) :
    dist (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
        (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) =
      min (dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)|) (η * ((w₀ : ℝ) + (w₁ : ℝ))) := by
  rw [dist_toWeightedShapeWith, weightedShapeDist_mk]

end WeightedShapeMetric

/-! ### Explicit geodesics in $\mathcal{W}$ and Theorem 1 -/

section Geodesics

/-- Clamp a real parameter `u : ℝ` to the unit interval `[0, 1]` as an element of `ℝ≥0`. -/
def unitClamp (u : ℝ) : NNReal :=
  ⟨max 0 (min 1 u), le_max_left 0 (min 1 u)⟩

theorem unitClamp_def (u : ℝ) :
    unitClamp u = ⟨max 0 (min 1 u), le_max_left 0 (min 1 u)⟩ := by
  rfl

@[simp]
theorem coe_unitClamp_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (unitClamp u : ℝ) = u := by
  rw [unitClamp_def]
  change max 0 (min 1 u) = u
  rw [min_eq_right hu.2, max_eq_right hu.1]

@[simp]
theorem unitClamp_zero : unitClamp 0 = 0 := by
  ext
  exact coe_unitClamp_of_mem_Icc ⟨le_rfl, zero_le_one⟩

@[simp]
theorem unitClamp_one : unitClamp 1 = 1 := by
  ext
  exact coe_unitClamp_of_mem_Icc ⟨zero_le_one, le_rfl⟩

theorem unitClamp_le_one (u : ℝ) : unitClamp u ≤ 1 := by
  rw [unitClamp_def]
  change max 0 (min 1 u) ≤ 1
  exact max_le zero_le_one (min_le_left 1 u)

/-- Linear interpolation `(1 - u) w₀ + u w₁` of two nonnegative weights `w₀, w₁ ∈ ℝ≥0` for `u`
clamped to `[0, 1]`. -/
def interpWeight (w₀ w₁ : NNReal) (u : ℝ) : NNReal :=
  (1 - unitClamp u) * w₀ + unitClamp u * w₁

theorem interpWeight_def (w₀ w₁ : NNReal) (u : ℝ) :
    interpWeight w₀ w₁ u = (1 - unitClamp u) * w₀ + unitClamp u * w₁ := by
  rfl

@[simp]
theorem interpWeight_zero (w₀ w₁ : NNReal) : interpWeight w₀ w₁ 0 = w₀ := by
  simp [interpWeight_def]

@[simp]
theorem interpWeight_one (w₀ w₁ : NNReal) : interpWeight w₀ w₁ 1 = w₁ := by
  simp [interpWeight_def]

theorem coe_interpWeight_of_mem_Icc (w₀ w₁ : NNReal) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (interpWeight w₀ w₁ u : ℝ) = (1 - u) * (w₀ : ℝ) + u * (w₁ : ℝ) := by
  simp only [interpWeight_def, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_sub (unitClamp_le_one u), NNReal.coe_one, coe_unitClamp_of_mem_Icc hu]

/-- Linear interpolation between strictly positive weights stays strictly positive on `[0, 1]`. -/
theorem interpWeight_pos {w₀ w₁ : NNReal} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < interpWeight w₀ w₁ u := by
  rw [← NNReal.coe_pos, coe_interpWeight_of_mem_Icc w₀ w₁ hu]
  have hm : 0 < min (w₀ : ℝ) (w₁ : ℝ) :=
    lt_min (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁)
  have h0 : (1 - u) * min (w₀ : ℝ) (w₁ : ℝ) ≤ (1 - u) * (w₀ : ℝ) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hu.2)
  have h1 : u * min (w₀ : ℝ) (w₁ : ℝ) ≤ u * (w₁ : ℝ) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hu.1
  linarith

/-- Linear weight inequality for the direct product-geodesic branch: for any `s, t ∈ [0, 1]` and
nonnegative weights `0 ≤ w₀`, `0 ≤ w₁`, the sum of the linearly interpolated weights at `s` and `t`
dominates `|t - s| * (w₀ + w₁)`. -/
theorem case_a_linear_weight_ineq {s t w₀ w₁ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    |t - s| * (w₀ + w₁) ≤ ((1 - s) * w₀ + s * w₁) + ((1 - t) * w₀ + t * w₁) := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    have hdiff : ((1 - s) * w₀ + s * w₁) + ((1 - t) * w₀ + t * w₁) - (t - s) * (w₀ + w₁) =
        (2 - 2 * t) * w₀ + 2 * s * w₁ := by ring
    have h1 : 0 ≤ (2 - 2 * t) * w₀ := mul_nonneg (by linarith [ht.2]) hw₀
    have h2 : 0 ≤ 2 * s * w₁ := mul_nonneg (by linarith [hs.1]) hw₁
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    have hdiff : ((1 - s) * w₀ + s * w₁) + ((1 - t) * w₀ + t * w₁) - (s - t) * (w₀ + w₁) =
        (2 - 2 * s) * w₀ + 2 * t * w₁ := by ring
    have h1 : 0 ≤ (2 - 2 * s) * w₀ := mul_nonneg (by linarith [hs.2]) hw₀
    have h2 : 0 ≤ 2 * t * w₁ := mul_nonneg (by linarith [ht.1]) hw₁
    linarith

variable {S : Type*} [PseudoMetricSpace S] {η : ℝ} [hη : Fact (0 < η)]

/-- Along the direct product path in the non-apex regime, `weightedShapeDist η` between any two
points `s, t ∈ [0, 1]` is realized by the weighted product distance `hatWeightedDist η`. -/
theorem weightedShapeDist_case_a_eq_hat {q₀ q₁ : S} {w₀ w₁ : NNReal}
    (hcase : dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| ≤ η * ((w₀ : ℝ) + (w₁ : ℝ)))
    {γq : ℝ → S} (hγq : TauCeti.IsGeodesicSegment γq q₀ q₁)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    weightedShapeDist η (mkWeightedShape (γq s) (interpWeight w₀ w₁ s))
        (mkWeightedShape (γq t) (interpWeight w₀ w₁ t)) =
      hatWeightedDist η (γq s, interpWeight w₀ w₁ s) (γq t, interpWeight w₀ w₁ t) := by
  rw [weightedShapeDist_mk, hatWeightedDist_def, min_eq_left]
  rw [hγq.dist_eq s hs t ht, coe_interpWeight_of_mem_Icc w₀ w₁ hs,
    coe_interpWeight_of_mem_Icc w₀ w₁ ht]
  have hsub : ((1 - s) * (w₀ : ℝ) + s * (w₁ : ℝ)) -
      ((1 - t) * (w₀ : ℝ) + t * (w₁ : ℝ)) = (t - s) * ((w₀ : ℝ) - (w₁ : ℝ)) := by ring
  rw [hsub, abs_mul, abs_sub_comm s t]
  have hprod : |t - s| * dist q₀ q₁ + η * (|t - s| * |(w₀ : ℝ) - (w₁ : ℝ)|) ≤
      |t - s| * (η * ((w₀ : ℝ) + (w₁ : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hcase (abs_nonneg (t - s))
    linarith
  have hineq := mul_le_mul_of_nonneg_left
    (case_a_linear_weight_ineq hs ht w₀.coe_nonneg w₁.coe_nonneg) hη.out.le
  linarith

/-- Direct product-geodesic construction in `WeightedShapeWith η S`: when
$d_\eta(([q_0], w_0), ([q_1], w_1))$ is realized by
$\hat{d}_\eta(([q_0], w_0), ([q_1], w_1)) = d(q_0, q_1) + \eta |w_0 - w_1|$, the product path
pairing a geodesic segment `γq` from `q₀` to `q₁` in `S` with the linear weight interpolation
`interpWeight w₀ w₁` is a geodesic segment in `WeightedShapeWith η S`. -/
theorem isGeodesicSegment_weightedShape_case_a {q₀ q₁ : S} {w₀ w₁ : NNReal}
    (hcase : dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| ≤ η * ((w₀ : ℝ) + (w₁ : ℝ)))
    {γq : ℝ → S} (hγq : TauCeti.IsGeodesicSegment γq q₀ q₁) :
    TauCeti.IsGeodesicSegment
      (fun u : ℝ ↦ toWeightedShapeWith η (mkWeightedShape (γq u) (interpWeight w₀ w₁ u)))
      (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
      (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) where
  source := by simp [hγq.source]
  target := by simp [hγq.target]
  dist_eq s hs t ht := by
    rw [dist_toWeightedShapeWith, weightedShapeDist_case_a_eq_hat hcase hγq hs ht,
      hatWeightedDist_def, dist_weightedShapeWith_mk, min_eq_left hcase,
      hγq.dist_eq s hs t ht, coe_interpWeight_of_mem_Icc w₀ w₁ hs,
      coe_interpWeight_of_mem_Icc w₀ w₁ ht]
    have hsub : ((1 - s) * (w₀ : ℝ) + s * (w₁ : ℝ)) -
        ((1 - t) * (w₀ : ℝ) + t * (w₁ : ℝ)) = (t - s) * ((w₀ : ℝ) - (w₁ : ℝ)) := by ring
    rw [hsub, abs_mul, abs_sub_comm t s]
    ring

/-- Breakpoint $\alpha = w_0 / (w_0 + w_1)$ for the piecewise geodesic through the zero-weight
slice. -/
noncomputable def caseBAlpha (w₀ w₁ : NNReal) : ℝ :=
  (w₀ : ℝ) / ((w₀ : ℝ) + (w₁ : ℝ))

theorem caseBAlpha_def (w₀ w₁ : NNReal) :
    caseBAlpha w₀ w₁ = (w₀ : ℝ) / ((w₀ : ℝ) + (w₁ : ℝ)) := by
  rfl

theorem caseBAlpha_mem_Ioo {w₀ w₁ : NNReal} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    caseBAlpha w₀ w₁ ∈ Ioo (0 : ℝ) 1 := by
  have hw₀' : 0 < (w₀ : ℝ) := NNReal.coe_pos.mpr hw₀
  have hw₁' : 0 < (w₁ : ℝ) := NNReal.coe_pos.mpr hw₁
  have hsum : 0 < (w₀ : ℝ) + (w₁ : ℝ) := add_pos hw₀' hw₁'
  rw [caseBAlpha_def]
  exact ⟨div_pos hw₀' hsum, (div_lt_one hsum).mpr (by linarith)⟩

/-- Piecewise path through the zero-weight slice: for $u \le \alpha$, shape `q₀` with weight
$(1 - u) w_0 - u w_1$; for $u > \alpha$, shape `q₁` with weight $(u - 1) w_0 + u w_1$. -/
noncomputable def caseBPath {S : Type*} (η : ℝ) (q₀ q₁ : S) (w₀ w₁ : NNReal) (u : ℝ) :
    WeightedShapeWith η S :=
  if u ≤ caseBAlpha w₀ w₁ then
    toWeightedShapeWith η
      (mkWeightedShape q₀ (Real.toNNReal ((1 - u) * (w₀ : ℝ) - u * (w₁ : ℝ))))
  else
    toWeightedShapeWith η
      (mkWeightedShape q₁ (Real.toNNReal ((u - 1) * (w₀ : ℝ) + u * (w₁ : ℝ))))

theorem caseBPath_of_le {S : Type*} (η : ℝ) (q₀ q₁ : S) (w₀ w₁ : NNReal) {u : ℝ}
    (hu : u ≤ caseBAlpha w₀ w₁) :
    caseBPath η q₀ q₁ w₀ w₁ u =
      toWeightedShapeWith η
        (mkWeightedShape q₀ (Real.toNNReal ((1 - u) * (w₀ : ℝ) - u * (w₁ : ℝ)))) := by
  rw [caseBPath, ite_eq_left_iff]
  exact fun h ↦ absurd hu h

theorem caseBPath_of_gt {S : Type*} (η : ℝ) (q₀ q₁ : S) (w₀ w₁ : NNReal) {u : ℝ}
    (hu : ¬ u ≤ caseBAlpha w₀ w₁) :
    caseBPath η q₀ q₁ w₀ w₁ u =
      toWeightedShapeWith η
        (mkWeightedShape q₁ (Real.toNNReal ((u - 1) * (w₀ : ℝ) + u * (w₁ : ℝ)))) := by
  rw [caseBPath, ite_eq_right_iff]
  exact fun h ↦ absurd h hu

/-- At the breakpoint $\alpha = w_0 / (w_0 + w_1)$, `caseBPath` passes through the zero-weight
point. -/
theorem caseBPath_weight_alpha {S : Type*} (η : ℝ) (q₀ q₁ : S) {w₀ w₁ : NNReal}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    (caseBPath η q₀ q₁ w₀ w₁ (caseBAlpha w₀ w₁)).weight = 0 := by
  rw [caseBPath_of_le η q₀ q₁ w₀ w₁ le_rfl, WeightedShapeWith.weight_toWeightedShapeWith,
    WeightedShape.weight_mk]
  have hsum : (w₀ : ℝ) + (w₁ : ℝ) ≠ 0 :=
    (add_pos (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁)).ne'
  have hzero : (1 - caseBAlpha w₀ w₁) * (w₀ : ℝ) - caseBAlpha w₀ w₁ * (w₁ : ℝ) = 0 := by
    rw [caseBAlpha_def]
    field_simp [hsum]
    ring
  rw [hzero, Real.toNNReal_zero]

private theorem coe_toNNReal_caseB_left {w₀ w₁ : NNReal} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    {u : ℝ} (hu : u ≤ caseBAlpha w₀ w₁) :
    ((Real.toNNReal ((1 - u) * (w₀ : ℝ) - u * (w₁ : ℝ))) : ℝ) =
      (1 - u) * (w₀ : ℝ) - u * (w₁ : ℝ) := by
  apply Real.coe_toNNReal
  have hsum : 0 < (w₀ : ℝ) + (w₁ : ℝ) :=
    add_pos (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁)
  rw [caseBAlpha_def] at hu
  have hle : u * ((w₀ : ℝ) + (w₁ : ℝ)) ≤ (w₀ : ℝ) := (le_div_iff₀ hsum).mp hu
  linarith

private theorem coe_toNNReal_caseB_right {w₀ w₁ : NNReal} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    {u : ℝ} (hu : caseBAlpha w₀ w₁ ≤ u) :
    ((Real.toNNReal ((u - 1) * (w₀ : ℝ) + u * (w₁ : ℝ))) : ℝ) =
      (u - 1) * (w₀ : ℝ) + u * (w₁ : ℝ) := by
  apply Real.coe_toNNReal
  have hsum : 0 < (w₀ : ℝ) + (w₁ : ℝ) :=
    add_pos (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁)
  rw [caseBAlpha_def] at hu
  have hle : (w₀ : ℝ) ≤ u * ((w₀ : ℝ) + (w₁ : ℝ)) := (div_le_iff₀ hsum).mp hu
  linarith

/-- Apex-branch geodesic construction in `WeightedShapeWith η S`: when $w_0, w_1 > 0$ and
$d_\eta(([q_0], w_0), ([q_1], w_1))$ is realized by $\eta (w_0 + w_1)$, the piecewise linear path
`caseBPath η q₀ q₁ w₀ w₁` passing through $([q_0], 0) = ([q_1], 0)$ at $\alpha = w_0 / (w_0 + w_1)$
is a geodesic segment in `WeightedShapeWith η S`. -/
theorem isGeodesicSegment_weightedShape_case_b {q₀ q₁ : S} {w₀ w₁ : NNReal}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (hcase : η * ((w₀ : ℝ) + (w₁ : ℝ)) ≤ dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)|) :
    TauCeti.IsGeodesicSegment
      (caseBPath η q₀ q₁ w₀ w₁)
      (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
      (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) := by
  have hsum : 0 < (w₀ : ℝ) + (w₁ : ℝ) :=
    add_pos (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁)
  have hα := caseBAlpha_mem_Ioo hw₀ hw₁
  refine TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s _ t _ hst ↦ ?_
  · rw [caseBPath_of_le η q₀ q₁ w₀ w₁ hα.1.le]
    simp
  · rw [caseBPath_of_gt η q₀ q₁ w₀ w₁ (not_le.mpr hα.2)]
    simp
  · rw [dist_weightedShapeWith_mk η q₀ q₁ w₀ w₁, min_eq_right hcase]
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    by_cases htα : t ≤ caseBAlpha w₀ w₁
    · have hsα : s ≤ caseBAlpha w₀ w₁ := hst.trans htα
      rw [caseBPath_of_le η q₀ q₁ w₀ w₁ hsα, caseBPath_of_le η q₀ q₁ w₀ w₁ htα,
        dist_weightedShapeWith_mk]
      refine (min_le_left _ _).trans ?_
      rw [dist_self, zero_add, coe_toNNReal_caseB_left hw₀ hw₁ hsα,
        coe_toNNReal_caseB_left hw₀ hw₁ htα]
      have hsub : ((1 - s) * (w₀ : ℝ) - s * (w₁ : ℝ)) -
          ((1 - t) * (w₀ : ℝ) - t * (w₁ : ℝ)) = (t - s) * ((w₀ : ℝ) + (w₁ : ℝ)) := by ring
      rw [hsub, abs_of_nonneg (mul_nonneg hts hsum.le)]
      linarith
    · by_cases hsα : s ≤ caseBAlpha w₀ w₁
      · rw [caseBPath_of_le η q₀ q₁ w₀ w₁ hsα, caseBPath_of_gt η q₀ q₁ w₀ w₁ htα,
          dist_weightedShapeWith_mk]
        refine (min_le_right _ _).trans ?_
        rw [coe_toNNReal_caseB_left hw₀ hw₁ hsα,
          coe_toNNReal_caseB_right hw₀ hw₁ (le_of_not_ge htα)]
        linarith
      · rw [caseBPath_of_gt η q₀ q₁ w₀ w₁ hsα, caseBPath_of_gt η q₀ q₁ w₀ w₁ htα,
          dist_weightedShapeWith_mk]
        refine (min_le_left _ _).trans ?_
        rw [dist_self, zero_add, coe_toNNReal_caseB_right hw₀ hw₁ (le_of_not_ge hsα),
          coe_toNNReal_caseB_right hw₀ hw₁ (le_of_not_ge htα)]
        have hsub : ((s - 1) * (w₀ : ℝ) + s * (w₁ : ℝ)) -
            ((t - 1) * (w₀ : ℝ) + t * (w₁ : ℝ)) =
            -((t - s) * ((w₀ : ℝ) + (w₁ : ℝ))) := by ring
        rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hts hsum.le)]
        linarith

/-- Geodesic construction from $([q_0], w_0)$ to a zero-weight element $([q_1], 0)$: keeping the
shape constant at `q₀` and linearly interpolating the weight from `w₀` to `0` defines a geodesic
segment in `WeightedShapeWith η S`. -/
theorem isGeodesicSegment_weightedShape_to_zero (q₀ q₁ : S) (w₀ : NNReal) :
    TauCeti.IsGeodesicSegment
      (fun u : ℝ ↦ toWeightedShapeWith η (mkWeightedShape q₀ ((1 - unitClamp u) * w₀)))
      (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
      (toWeightedShapeWith η (mkWeightedShape q₁ 0)) := by
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp)
    (by simp [mkWeightedShape_zero_eq q₀ q₁]) fun s hs t ht hst ↦ ?_
  rw [dist_weightedShapeWith_mk, dist_weightedShapeWith_mk, NNReal.coe_zero, sub_zero, add_zero,
    abs_of_nonneg w₀.coe_nonneg, min_eq_right (le_add_of_nonneg_left dist_nonneg)]
  refine (min_le_left _ _).trans ?_
  rw [dist_self, zero_add]
  simp only [NNReal.coe_mul, NNReal.coe_sub (unitClamp_le_one _), NNReal.coe_one,
    coe_unitClamp_of_mem_Icc hs, coe_unitClamp_of_mem_Icc ht]
  have hsub : (1 - s) * (w₀ : ℝ) - (1 - t) * (w₀ : ℝ) = (t - s) * (w₀ : ℝ) := by ring
  rw [hsub, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hst) w₀.coe_nonneg)]
  linarith

/-- Geodesic construction from a zero-weight element $([q_0], 0)$ to $([q_1], w_1)$: keeping the
shape constant at `q₁` and linearly interpolating the weight from `0` to `w₁` defines a geodesic
segment in `WeightedShapeWith η S`. -/
theorem isGeodesicSegment_weightedShape_from_zero (q₀ q₁ : S) (w₁ : NNReal) :
    TauCeti.IsGeodesicSegment
      (fun u : ℝ ↦ toWeightedShapeWith η (mkWeightedShape q₁ (unitClamp u * w₁)))
      (toWeightedShapeWith η (mkWeightedShape q₀ 0))
      (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) := by
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp [mkWeightedShape_zero_eq q₁ q₀])
    (by simp) fun s hs t ht hst ↦ ?_
  rw [dist_weightedShapeWith_mk, dist_weightedShapeWith_mk, NNReal.coe_zero, zero_sub, abs_neg,
    abs_of_nonneg w₁.coe_nonneg, zero_add, min_eq_right (le_add_of_nonneg_left dist_nonneg)]
  refine (min_le_left _ _).trans ?_
  rw [dist_self, zero_add]
  simp only [NNReal.coe_mul, coe_unitClamp_of_mem_Icc hs, coe_unitClamp_of_mem_Icc ht]
  have hsub : s * (w₁ : ℝ) - t * (w₁ : ℝ) = -((t - s) * (w₁ : ℝ)) := by ring
  rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hst) w₁.coe_nonneg)]
  linarith

/-- Geodesic construction between two zero-weight elements $([q_0], 0)$ and $([q_1], 0)$: since
they are equal in $\mathcal{W}$, the constant curve is a geodesic segment joining them. -/
theorem isGeodesicSegment_weightedShape_zero_zero (q₀ q₁ : S) :
    TauCeti.IsGeodesicSegment
      (fun _ : ℝ ↦ toWeightedShapeWith η (mkWeightedShape q₀ 0))
      (toWeightedShapeWith η (mkWeightedShape q₀ 0))
      (toWeightedShapeWith η (mkWeightedShape q₁ 0)) := by
  have heq :
      toWeightedShapeWith η (mkWeightedShape q₀ 0) =
        toWeightedShapeWith η (mkWeightedShape q₁ 0) :=
    congrArg (toWeightedShapeWith η) (mkWeightedShape_zero_eq q₀ q₁)
  have hconst :
      TauCeti.IsGeodesicSegment
        (fun _ : ℝ ↦ toWeightedShapeWith η (mkWeightedShape q₀ 0))
        (toWeightedShapeWith η (mkWeightedShape q₀ 0))
        (toWeightedShapeWith η (mkWeightedShape q₀ 0)) :=
    TauCeti.isGeodesicSegment_const _
  rw [← heq]
  exact hconst

/-- If `S` is a geodesic space and `0 < η`, then `WeightedShapeWith η S` is a geodesic space. -/
instance instIsGeodesicSpaceWeightedShapeWith [TauCeti.IsGeodesicSpace S] :
    TauCeti.IsGeodesicSpace (WeightedShapeWith η S) where
  exists_isGeodesicSegment x y := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    refine Quotient.inductionOn₂ x y fun ⟨q₀, w₀⟩ ⟨q₁, w₁⟩ ↦ ?_
    change ∃ γ : ℝ → WeightedShapeWith η S,
      TauCeti.IsGeodesicSegment γ
        (toWeightedShapeWith η (Quotient.mk (subsetQuotientSetoid (zeroWeightSlice S)) (q₀, w₀)))
        (toWeightedShapeWith η (Quotient.mk (subsetQuotientSetoid (zeroWeightSlice S)) (q₁, w₁)))
    rw [mk_eq_mkWeightedShape, mk_eq_mkWeightedShape]
    by_cases hw₀ : w₀ = 0
    · subst hw₀
      exact ⟨_, isGeodesicSegment_weightedShape_from_zero q₀ q₁ w₁⟩
    · by_cases hw₁ : w₁ = 0
      · subst hw₁
        exact ⟨_, isGeodesicSegment_weightedShape_to_zero q₀ q₁ w₀⟩
      · rcases le_total (dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)|)
            (η * ((w₀ : ℝ) + (w₁ : ℝ))) with hcase | hcase
        · obtain ⟨γq, hγq⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q₀ q₁
          exact ⟨_, isGeodesicSegment_weightedShape_case_a hcase hγq⟩
        · exact ⟨_, isGeodesicSegment_weightedShape_case_b
            (pos_iff_ne_zero.mpr hw₀) (pos_iff_ne_zero.mpr hw₁) hcase⟩

/-- For any geodesic space `S` and `0 < η`, `WeightedShapeWith η S` is a geodesic space under
$d_\eta$. -/
theorem thm_metric_isGeodesicSpace [TauCeti.IsGeodesicSpace S] :
    TauCeti.IsGeodesicSpace (WeightedShapeWith η S) :=
  inferInstance

private theorem two_mul_min_eq_add_sub_abs (a b : ℝ) :
    2 * min a b = a + b - |a - b| := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- When $w_0, w_1 > 0$ and $\eta \ge d(q_0, q_1) / (2 \min(w_0, w_1))$, the weighted shape distance
equals $d(q_0, q_1) + \eta |w_0 - w_1|$ and a geodesic joining $([q_0], w_0)$ to $([q_1], w_1)$ is
given by pairing a geodesic in `S` from `q₀` to `q₁` with linear weight interpolation. -/
theorem thm_metric_part1 {q₀ q₁ : S} {w₀ w₁ : NNReal} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (hη_ge : dist q₀ q₁ / (2 * min (w₀ : ℝ) (w₁ : ℝ)) ≤ η)
    {γq : ℝ → S} (hγq : TauCeti.IsGeodesicSegment γq q₀ q₁) :
    weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
        dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| ∧
      TauCeti.IsGeodesicSegment
        (fun u : ℝ ↦ toWeightedShapeWith η (mkWeightedShape (γq u) (interpWeight w₀ w₁ u)))
        (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
        (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) := by
  have hmin_pos : 0 < 2 * min (w₀ : ℝ) (w₁ : ℝ) :=
    mul_pos two_pos (lt_min (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁))
  have hdist_le : dist q₀ q₁ ≤ η * (2 * min (w₀ : ℝ) (w₁ : ℝ)) :=
    (div_le_iff₀ hmin_pos).mp hη_ge
  rw [two_mul_min_eq_add_sub_abs] at hdist_le
  have hcase : dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| ≤ η * ((w₀ : ℝ) + (w₁ : ℝ)) := by
    linarith
  exact ⟨by rw [weightedShapeDist_mk, min_eq_left hcase],
    isGeodesicSegment_weightedShape_case_a hcase hγq⟩

omit hη in
/-- Existential form of the large-$\eta$ regime: for any two strictly positive weights
$w_0, w_1 > 0$ in a geodesic space `S`, there exists $\eta_0 > 0$ such that for every
$\eta \ge \eta_0$, $d_\eta(([q_0], w_0), ([q_1], w_1)) = d(q_0, q_1) + \eta |w_0 - w_1|$ and there
is a geodesic segment joining $([q_0], w_0)$ to $([q_1], w_1)$ that avoids the zero-weight point. -/
theorem thm_metric_part1_exists [TauCeti.IsGeodesicSpace S] (q₀ q₁ : S) {w₀ w₁ : NNReal}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) [Fact (0 < η)], η₀ ≤ η →
      weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
        dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| ∧
      ∃ γ : ℝ → WeightedShapeWith η S,
        TauCeti.IsGeodesicSegment γ
          (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
          (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, 0 < (γ u).weight := by
  refine ⟨max 1 (dist q₀ q₁ / (2 * min (w₀ : ℝ) (w₁ : ℝ))),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun η _ hη_ge ↦ ?_⟩
  obtain ⟨γq, hγq⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q₀ q₁
  have hthresh : dist q₀ q₁ / (2 * min (w₀ : ℝ) (w₁ : ℝ)) ≤ η :=
    (le_max_right _ _).trans hη_ge
  obtain ⟨hdist, hgeo⟩ := thm_metric_part1 (η := η) hw₀ hw₁ hthresh hγq
  refine ⟨hdist, _, hgeo, fun u hu ↦ ?_⟩
  simp only [WeightedShapeWith.weight_toWeightedShapeWith, WeightedShape.weight_mk]
  exact interpWeight_pos hw₀ hw₁ hu

/-- Specialization of `thm_metric_part1` to weights $w_0, w_1 \ge 1$ under the threshold
$\eta \ge \frac{1}{2} d(q_0, q_1)$. -/
theorem thm_metric_part1_of_one_le_weight {q₀ q₁ : S} {w₀ w₁ : NNReal}
    (hw₀ : 1 ≤ w₀) (hw₁ : 1 ≤ w₁) (hη_ge : dist q₀ q₁ / 2 ≤ η)
    {γq : ℝ → S} (hγq : TauCeti.IsGeodesicSegment γq q₀ q₁) :
    weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
        dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| ∧
      TauCeti.IsGeodesicSegment
        (fun u : ℝ ↦ toWeightedShapeWith η (mkWeightedShape (γq u) (interpWeight w₀ w₁ u)))
        (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
        (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) := by
  have hw₀_pos : 0 < w₀ := zero_lt_one.trans_le hw₀
  have hw₁_pos : 0 < w₁ := zero_lt_one.trans_le hw₁
  have hmin_ge : (1 : ℝ) ≤ min (w₀ : ℝ) (w₁ : ℝ) :=
    le_min (by exact_mod_cast hw₀) (by exact_mod_cast hw₁)
  refine thm_metric_part1 hw₀_pos hw₁_pos ?_ hγq
  refine (div_le_div_of_nonneg_left dist_nonneg two_pos (by linarith)).trans hη_ge

/-- Specialization of `thm_metric_part1_of_one_le_weight` using a reference null shape `q_null`
and the triangle-inequality bound
$\eta \ge \max(d(q_0, q_{\mathrm{null}}), d(q_1, q_{\mathrm{null}}))$. -/
theorem thm_metric_part1_of_max_dist_le {q₀ q₁ : S} (q_null : S) {w₀ w₁ : NNReal}
    (hw₀ : 1 ≤ w₀) (hw₁ : 1 ≤ w₁)
    (hη_ge : max (dist q₀ q_null) (dist q₁ q_null) ≤ η)
    {γq : ℝ → S} (hγq : TauCeti.IsGeodesicSegment γq q₀ q₁) :
    weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
        dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| ∧
      TauCeti.IsGeodesicSegment
        (fun u : ℝ ↦ toWeightedShapeWith η (mkWeightedShape (γq u) (interpWeight w₀ w₁ u)))
        (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
        (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) := by
  refine thm_metric_part1_of_one_le_weight hw₀ hw₁ ?_ hγq
  have htri : dist q₀ q₁ ≤ dist q₀ q_null + dist q₁ q_null := by
    simpa [dist_comm q_null q₁] using dist_triangle q₀ q_null q₁
  have h0 : dist q₀ q_null ≤ max (dist q₀ q_null) (dist q₁ q_null) := le_max_left _ _
  have h1 : dist q₁ q_null ≤ max (dist q₀ q_null) (dist q₁ q_null) := le_max_right _ _
  linarith

omit hη in
/-- Counterexample to the unscaled threshold $\eta = \frac{1}{2} d(q_0, q_1)$: in any pseudometric
space `S`, for any `q₀, q₁ : S` with `0 < dist q₀ q₁` and any weights with
$\min(w_0, w_1) < 1$, the balance parameter $\eta = \frac{1}{2} d(q_0, q_1)$ strictly realizes the
apex branch $\eta (w_0 + w_1)$ rather than $d(q_0, q_1) + \eta |w_0 - w_1|$. -/
theorem thm_metric_part1_threshold_counterexample {q₀ q₁ : S} (hd : 0 < dist q₀ q₁)
    {w₀ w₁ : NNReal} (hmin : min (w₀ : ℝ) (w₁ : ℝ) < 1) :
    0 < dist q₀ q₁ / 2 ∧
      weightedShapeDist (dist q₀ q₁ / 2) (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
        (dist q₀ q₁ / 2) * ((w₀ : ℝ) + (w₁ : ℝ)) ∧
      weightedShapeDist (dist q₀ q₁ / 2) (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) ≠
        dist q₀ q₁ + (dist q₀ q₁ / 2) * |(w₀ : ℝ) - (w₁ : ℝ)| := by
  have hlt : (dist q₀ q₁ / 2) * ((w₀ : ℝ) + (w₁ : ℝ)) <
      dist q₀ q₁ + (dist q₀ q₁ / 2) * |(w₀ : ℝ) - (w₁ : ℝ)| := by
    have h2min := two_mul_min_eq_add_sub_abs (w₀ : ℝ) (w₁ : ℝ)
    have hprod : 0 < dist q₀ q₁ * (1 - min (w₀ : ℝ) (w₁ : ℝ)) :=
      mul_pos hd (sub_pos.mpr hmin)
    have hdiff : (dist q₀ q₁ + (dist q₀ q₁ / 2) * |(w₀ : ℝ) - (w₁ : ℝ)|) -
        (dist q₀ q₁ / 2) * ((w₀ : ℝ) + (w₁ : ℝ)) =
        dist q₀ q₁ * (1 - min (w₀ : ℝ) (w₁ : ℝ)) := by
      linear_combination (dist q₀ q₁ / 2) * h2min
    linarith
  refine ⟨half_pos hd, ?_, ?_⟩
  · rw [weightedShapeDist_mk, min_eq_right hlt.le]
  · rw [weightedShapeDist_mk, min_eq_right hlt.le]
    exact hlt.ne

/-- Concrete non-vacuity instance of `thm_metric_part1_threshold_counterexample` on `PlanarPoint`
with $q_0 = (0, 0)$, $q_1 = (2, 0)$, $w_0 = w_1 = 1 / 4 > 0$, and
$\eta = \frac{1}{2} d(q_0, q_1) = 1$. -/
theorem thm_metric_part1_threshold_counterexample_planar :
    (0 : NNReal) < 1 / 4 ∧
      dist (planarPt 0 0) (planarPt 2 0) / 2 = 1 ∧
      weightedShapeDist (1 : ℝ) (mkWeightedShape (planarPt 0 0) (1 / 4 : NNReal))
          (mkWeightedShape (planarPt 2 0) (1 / 4 : NNReal)) = (1 / 2 : ℝ) ∧
      weightedShapeDist (1 : ℝ) (mkWeightedShape (planarPt 0 0) (1 / 4 : NNReal))
          (mkWeightedShape (planarPt 2 0) (1 / 4 : NNReal)) ≠
        dist (planarPt 0 0) (planarPt 2 0) + (1 : ℝ) *
          |((1 / 4 : NNReal) : ℝ) - ((1 / 4 : NNReal) : ℝ)| := by
  have hd : dist (planarPt 0 0) (planarPt 2 0) = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [planarPt_def, Real.dist_eq]
  have hce := thm_metric_part1_threshold_counterexample (q₀ := planarPt 0 0) (q₁ := planarPt 2 0)
    (w₀ := (1 / 4 : NNReal)) (w₁ := (1 / 4 : NNReal)) (by linarith) (by norm_num)
  rw [hd] at hce
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1] at hce
  refine ⟨by norm_num, by linarith, ?_, ?_⟩
  · exact hce.2.1.trans (by norm_num)
  · rw [hd]
    exact hce.2.2

/-- The distance between $([q_0], w_0)$ and $([q_1], 0)$ under $d_\eta$ equals $\eta w_0$, and a
geodesic segment joining them is given by keeping the shape constant at `q₀` while linearly
interpolating the weight from `w₀` to `0`. -/
theorem thm_metric_part2 (q₀ q₁ : S) (w₀ : NNReal) :
    weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ 0) = η * (w₀ : ℝ) ∧
      TauCeti.IsGeodesicSegment
        (fun u : ℝ ↦ toWeightedShapeWith η (mkWeightedShape q₀ ((1 - unitClamp u) * w₀)))
        (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
        (toWeightedShapeWith η (mkWeightedShape q₁ 0)) := by
  refine ⟨?_, isGeodesicSegment_weightedShape_to_zero q₀ q₁ w₀⟩
  rw [weightedShapeDist_mk, NNReal.coe_zero, sub_zero, add_zero, abs_of_nonneg w₀.coe_nonneg]
  exact min_eq_right (le_add_of_nonneg_left dist_nonneg)

omit hη in
/-- Under the unit-weight convention $w_0 = 1$, $d_\eta(([q_0], 1), ([q_1], 0)) = \eta$. -/
theorem thm_metric_part2_unit_weight (q₀ q₁ : S) :
    weightedShapeDist η (mkWeightedShape q₀ 1) (mkWeightedShape q₁ 0) = η := by
  rw [weightedShapeDist_mk, NNReal.coe_one, NNReal.coe_zero, sub_zero, add_zero, abs_one, mul_one]
  exact min_eq_right (le_add_of_nonneg_left dist_nonneg)

omit hη in
/-- For any $\eta > 0$, shapes `q₀, q₁ : S`, and weight $w_0 \neq 1$, the exact distance
$d_\eta(([q_0], w_0), ([q_1], 0)) = \eta w_0$ differs from $\eta$. -/
theorem thm_metric_part2_counterexample_of_ne_one (hη_pos : 0 < η) (q₀ q₁ : S) {w₀ : NNReal}
    (hw₀ : w₀ ≠ 1) :
    weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ 0) = η * (w₀ : ℝ) ∧
      weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ 0) ≠ η := by
  have heq : weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ 0) = η * (w₀ : ℝ) := by
    rw [weightedShapeDist_mk, NNReal.coe_zero, sub_zero, add_zero, abs_of_nonneg w₀.coe_nonneg]
    exact min_eq_right (le_add_of_nonneg_left dist_nonneg)
  refine ⟨heq, fun h ↦ hw₀ ?_⟩
  rw [heq] at h
  have h1 : (w₀ : ℝ) = 1 := by
    have : η * (w₀ : ℝ) = η * 1 := by simpa using h
    exact mul_left_cancel₀ hη_pos.ne' this
  exact NNReal.coe_injective h1

/-- Concrete non-vacuity instance of `thm_metric_part2_counterexample_of_ne_one` on `PlanarPoint`
with $w_0 = 2 > 0$ and $\eta = 1 > 0$. -/
theorem thm_metric_part2_counterexample_planar :
    (0 : NNReal) < 2 ∧
      weightedShapeDist (1 : ℝ) (mkWeightedShape (planarPt 0 0) 2)
          (mkWeightedShape (planarPt 1 0) 0) = 2 ∧
      weightedShapeDist (1 : ℝ) (mkWeightedShape (planarPt 0 0) 2)
          (mkWeightedShape (planarPt 1 0) 0) ≠ 1 := by
  have hce := thm_metric_part2_counterexample_of_ne_one (η := (1 : ℝ)) zero_lt_one
    (planarPt 0 0) (planarPt 1 0) (w₀ := (2 : NNReal)) (by norm_num)
  exact ⟨by norm_num, by simp, hce.2⟩

omit hη in
/-- Any two zero-weight elements have distance zero under $d_\eta$. -/
theorem thm_metric_part3 (η : ℝ) (q₀ q₁ : S) :
    weightedShapeDist η (mkWeightedShape q₀ 0) (mkWeightedShape q₁ 0) = 0 := by
  rw [weightedShapeDist_mk, NNReal.coe_zero]
  simp

/-- In the small-$\eta$ regime $0 < \eta \le d(q_0, q_1) / (2 \min(w_0, w_1))$ with
$w_0, w_1 > 0$, $d_\eta(([q_0], w_0), ([q_1], w_1)) = \eta (w_0 + w_1)$ and `caseBPath` is a
geodesic segment passing through the zero-weight point at $\alpha = w_0 / (w_0 + w_1) \in (0, 1)$.
-/
theorem thm_metric_case_b_of_le_threshold {q₀ q₁ : S} {w₀ w₁ : NNReal} (hw₀ : 0 < w₀)
    (hw₁ : 0 < w₁) (hη_le : η ≤ dist q₀ q₁ / (2 * min (w₀ : ℝ) (w₁ : ℝ))) :
    weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
        η * ((w₀ : ℝ) + (w₁ : ℝ)) ∧
      TauCeti.IsGeodesicSegment (caseBPath η q₀ q₁ w₀ w₁)
        (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
        (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) ∧
      caseBAlpha w₀ w₁ ∈ Ioo (0 : ℝ) 1 ∧
      (caseBPath η q₀ q₁ w₀ w₁ (caseBAlpha w₀ w₁)).weight = 0 := by
  have hmin_pos : 0 < 2 * min (w₀ : ℝ) (w₁ : ℝ) :=
    mul_pos two_pos (lt_min (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁))
  have hle : η * (2 * min (w₀ : ℝ) (w₁ : ℝ)) ≤ dist q₀ q₁ :=
    (le_div_iff₀ hmin_pos).mp hη_le
  rw [two_mul_min_eq_add_sub_abs] at hle
  have hcase : η * ((w₀ : ℝ) + (w₁ : ℝ)) ≤ dist q₀ q₁ + η * |(w₀ : ℝ) - (w₁ : ℝ)| := by
    linarith
  exact ⟨by rw [weightedShapeDist_mk, min_eq_right hcase],
    isGeodesicSegment_weightedShape_case_b hw₀ hw₁ hcase,
    caseBAlpha_mem_Ioo hw₀ hw₁,
    caseBPath_weight_alpha η q₀ q₁ hw₀ hw₁⟩

omit hη in
/-- Existential form of the small-$\eta$ regime: whenever `0 < dist q₀ q₁` and $w_0, w_1 > 0$,
there exists $\eta_0 > 0$ such that for every $0 < \eta \le \eta_0$, there is a geodesic segment
joining $([q_0], w_0)$ to $([q_1], w_1)$ that passes through the zero-weight point at an interior
parameter $u \in (0, 1)$. -/
theorem thm_metric_small_eta_through_zero {q₀ q₁ : S} (hd : 0 < dist q₀ q₁)
    {w₀ w₁ : NNReal} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) [Fact (0 < η)], η ≤ η₀ →
      weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ w₁) =
        η * ((w₀ : ℝ) + (w₁ : ℝ)) ∧
      ∃ γ : ℝ → WeightedShapeWith η S,
        TauCeti.IsGeodesicSegment γ
          (toWeightedShapeWith η (mkWeightedShape q₀ w₀))
          (toWeightedShapeWith η (mkWeightedShape q₁ w₁)) ∧
        ∃ u ∈ Ioo (0 : ℝ) 1, (γ u).weight = 0 := by
  have hmin_pos : 0 < 2 * min (w₀ : ℝ) (w₁ : ℝ) :=
    mul_pos two_pos (lt_min (NNReal.coe_pos.mpr hw₀) (NNReal.coe_pos.mpr hw₁))
  refine ⟨dist q₀ q₁ / (2 * min (w₀ : ℝ) (w₁ : ℝ)), div_pos hd hmin_pos, fun η _ hη_le ↦ ?_⟩
  obtain ⟨hdist, hgeo, hα, hwt⟩ := thm_metric_case_b_of_le_threshold (η := η) hw₀ hw₁ hη_le
  exact ⟨hdist, caseBPath η q₀ q₁ w₀ w₁, hgeo, caseBAlpha w₀ w₁, hα, hwt⟩

end Geodesics

end Papers.arxiv_2211_15514

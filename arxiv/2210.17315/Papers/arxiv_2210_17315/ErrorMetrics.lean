module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mozhgan Pourmoradnasseri, Kaveh Khoshkhah,
   Amnir Hadachi, "Real-Time Calibration of Disaggregated Traffic Demand", arXiv:2210.17315,
   https://arxiv.org/abs/2210.17315. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Validation Error Metrics, Stage-Wise Error Propagation, and Synthetic Grid Networks

This module formalizes under standard Lean axioms the validation error metrics, the stage-wise
iteration error propagation across origin-destination (OD) calibration and route-assignment
simulation, and the $4 \times 4$ and $10 \times 10$ synthetic bidirectional rectangular grid road
networks of Pourmoradnasseri, Khoshkhah, and Hadachi (*Real-Time Calibration of Disaggregated
Traffic Demand*, `arXiv:2210.17315`):

1. **Validation error metrics**:
   root-mean-square error `rmse`, sample mean `meanEntry`, normalized root-mean-square error
   `nrmse`, and percentage Euclidean relative error `relativeError`, together with metric
   identities, positive/nonzero homogeneity, squared mean-square representation, and the sharp
   Cauchy--Schwarz comparison `relativeError Y YEst ≤ 100 * nrmse Y YEst` explaining why empirical
   percentage relative errors never exceed percentage NRMSE on positive count vectors.
2. **Stage-wise iteration errors and intrinsic error propagation**:
   `odCalibrationError`, `calibToSimError`, `iterationError`, and `fixedPointError`, together with
   the exact norm-weighted triangle inequality, the intrinsic quadratic stage-error propagation
   bound
   `iterationError cObs cSim ≤ odCalibrationError cObs A XStar +
     (1 + odCalibrationError cObs A XStar / 100) * calibToSimError A XStar cSim`
   (alongside a concrete collinear witness proving tightness and strict exceedance of the naive
   unweighted sum), multi-step travel-time fixed-point error propagation, and zero-error exactness.
3. **Synthetic bidirectional rectangular grid networks**:
   general $m \times n$ bidirectional grid road digraphs `gridNetworkDigraph m n` over
   `Combinatorics.Grid.rectGridGraph m n` with exact vertex outdegree/indegree formulas and directed
   arc count $2(m(n - 1) + (m - 1)n)$, distinct ordered OD pair sets `distinctOdPairs S` of
   cardinality $|S|(|S| - 1)$, the $4 \times 4$ benchmark network (`16` nodes, `48` directed links,
   `240` OD pairs), and the $10 \times 10$ benchmark network with concentric outer-ring and
   inner-ring points of interest (`100` nodes, `360` directed links, `48 = 36 + 12` POI junctions,
   `2256` OD pairs).

## Main declarations

- `Papers.arxiv_2210_17315.rmse`, `Papers.arxiv_2210_17315.meanEntry`,
  `Papers.arxiv_2210_17315.nrmse`, `Papers.arxiv_2210_17315.relativeError`
- `Papers.arxiv_2210_17315.meanEntry_le_norm_div_sqrt`,
  `Papers.arxiv_2210_17315.relativeError_le_hundred_mul_nrmse`,
  `Papers.arxiv_2210_17315.relativeError_eq_hundred_mul_nrmse_of_const`,
  `Papers.arxiv_2210_17315.exists_relativeError_lt_hundred_mul_nrmse`
- `Papers.arxiv_2210_17315.odCalibrationError`, `Papers.arxiv_2210_17315.calibToSimError`,
  `Papers.arxiv_2210_17315.iterationError`, `Papers.arxiv_2210_17315.fixedPointError`
- `Papers.arxiv_2210_17315.iterationError_le_weighted_stage_errors`,
  `Papers.arxiv_2210_17315.iterationError_le_stage_error_propagation`,
  `Papers.arxiv_2210_17315.eq_and_iterationError_eq_zero_of_stage_errors_eq_zero`,
  `Papers.arxiv_2210_17315.exists_stage_error_propagation_tight_and_gt_sum`
- `Papers.arxiv_2210_17315.distinctOdPairs`, `Papers.arxiv_2210_17315.card_distinctOdPairs`,
  `Papers.arxiv_2210_17315.gridNetworkDigraph`,
  `Papers.arxiv_2210_17315.outDegree_gridNetworkDigraph`,
  `Papers.arxiv_2210_17315.arcCount_gridNetworkDigraph`
- `Papers.arxiv_2210_17315.SmallGridNode`, `Papers.arxiv_2210_17315.smallGridDigraph`,
  `Papers.arxiv_2210_17315.smallGridOdPairs`,
  `Papers.arxiv_2210_17315.card_smallGridNode`,
  `Papers.arxiv_2210_17315.smallGridDigraph_arcCount`,
  `Papers.arxiv_2210_17315.smallGridOdPairs_card`
- `Papers.arxiv_2210_17315.LargeGridNode`, `Papers.arxiv_2210_17315.largeGridDigraph`,
  `Papers.arxiv_2210_17315.isLargeGridPoi`, `Papers.arxiv_2210_17315.largeGridPoiFinset`,
  `Papers.arxiv_2210_17315.largeGridOdPairs`,
  `Papers.arxiv_2210_17315.card_largeGridNode`,
  `Papers.arxiv_2210_17315.largeGridDigraph_arcCount`,
  `Papers.arxiv_2210_17315.largeGridPoiFinset_card`,
  `Papers.arxiv_2210_17315.largeGridOdPairs_card`

## Source correspondence

- `main.tex`, Section 5 (*Validation setup*, lines 414--430):
  - Equation (17) (line 419): `rmse`, `rmse_def`, `rmse_self`, `rmse_nonneg`, `rmse_comm`,
    `rmse_eq_zero_iff`, `rmse_triangle`, `rmse_smul`, `rmse_add_right`, `rmse_sq`,
    `rmse_eq_sqrt_mean_sq`.
  - Equation (18) and mean entry $\bar{\mathbf{y}}$ (lines 423, 429): `meanEntry`, `meanEntry_def`,
    `meanEntry_pos`, `meanEntry_le_norm_div_sqrt`, `nrmse`, `nrmse_def`, `nrmse_self`,
    `nrmse_nonneg`, `nrmse_eq_zero_iff`, `nrmse_smul`, `nrmse_smul_of_neg`.
  - Equation (19) (line 427): `relativeError`, `relativeError_def`, `relativeError_self`,
    `relativeError_nonneg`, `relativeError_eq_zero_iff`, `relativeError_smul`,
    `relativeError_le_hundred_mul_nrmse`, `relativeError_eq_hundred_mul_nrmse_of_const`,
    `exists_relativeError_lt_hundred_mul_nrmse`.
- `main.tex`, Section 6.2.2 (, *Large Network
  -- Results*, lines 631--650):
  - Enumerated items 1--4 (lines 638--642): `odCalibrationError`, `calibToSimError`,
    `iterationError`, `fixedPointError`.
  - Compound stage-error propagation across OD calibration and route-assignment simulation
    (lines 645--650): `relativeError_weighted_triangle`, `relativeError_comp_le`,
    `iterationError_le_weighted_stage_errors`, `iterationError_le_stage_error_propagation`,
    `fixedPointError_two_step_le`, `eq_and_iterationError_eq_zero_of_stage_errors_eq_zero`,
    `exists_stage_error_propagation_tight_and_gt_sum`.
- `main.tex`, Sections 6.1.1 and 6.2.1 (,
  , , lines 440--455 and 613--626):
  - Bidirectional rectangular grid road networks and distinct OD pairs: `distinctOdPairs`,
    `card_distinctOdPairs`, `gridNetworkDigraph`, `outDegree_gridNetworkDigraph`,
    `arcCount_gridNetworkDigraph`, `arcCount_gridNetworkDigraph_add_perim`.
  - Small $4 \times 4$ synthetic grid (`16` junctions, `48` directed links, `240` OD pairs,
    lines 443--451): `SmallGridNode`, `smallGridDigraph`, `smallGridOdPairs`,
    `card_smallGridNode`, `smallGridDigraph_arcCount`, `smallGridOdPairs_card`.
  - Large $10 \times 10$ synthetic grid with outer and inner POI rings (`100` junctions, `360`
    directed links, `48` POIs, `2256` OD pairs, lines 616--625): `LargeGridNode`,
    `largeGridDigraph`, `isLargeGridPoi`, `isLargeGridOuterPoi`, `isLargeGridInnerPoi`,
    `largeGridPoiFinset`, `largeGridOdPairs`, `card_largeGridNode`, `largeGridDigraph_arcCount`,
    `largeGridPoiFinset_card`, `largeGridOdPairs_card`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2210_17315

/-! ### Validation Error Metrics -/

section ValidationErrorMetrics

variable {ι : Type*} [Fintype ι]

/-- Root-mean-square error $\frac{1}{\sqrt{N}} \|Y - Y^*\|_2$ between a ground-truth vector `Y` and
an estimated vector `YEst` indexed by a finite type `ι` of cardinality $N$. -/
noncomputable def rmse (Y YEst : ι → ℝ) : ℝ :=
  (1 / Real.sqrt (Fintype.card ι : ℝ)) * ‖WithLp.toLp 2 (Y - YEst)‖

/-- Definitional unfolding of `rmse`. -/
lemma rmse_def (Y YEst : ι → ℝ) :
    rmse Y YEst = (1 / Real.sqrt (Fintype.card ι : ℝ)) * ‖WithLp.toLp 2 (Y - YEst)‖ :=
  rfl

/-- On a nonempty finite index type, the root-mean-square error between a vector and itself is
zero. -/
theorem rmse_self [Nonempty ι] (Y : ι → ℝ) : rmse Y Y = 0 := by
  have hN : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  rw [rmse_def, one_div_mul_eq_div, div_eq_iff hN, zero_mul, sub_self, WithLp.toLp_zero, norm_zero]

/-- Root-mean-square error is always nonnegative. -/
theorem rmse_nonneg (Y YEst : ι → ℝ) : 0 ≤ rmse Y YEst := by
  rw [rmse_def]
  exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)

/-- Root-mean-square error is symmetric in its two arguments. -/
theorem rmse_comm (Y YEst : ι → ℝ) : rmse Y YEst = rmse YEst Y := by
  rw [rmse_def, rmse_def, WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

/-- On a nonempty finite index type, `rmse Y YEst = 0` if and only if `Y = YEst`. -/
theorem rmse_eq_zero_iff [Nonempty ι] {Y YEst : ι → ℝ} :
    rmse Y YEst = 0 ↔ Y = YEst := by
  have hpos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hne : (1 : ℝ) / Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := one_div_ne_zero hpos.ne'
  rw [rmse_def, mul_eq_zero, or_iff_right hne, norm_eq_zero,
    ← WithLp.toLp_zero 2 (V := ι → ℝ), (WithLp.toLp_injective 2).eq_iff, sub_eq_zero]

/-- Triangle inequality for `rmse` on `ι → ℝ`. -/
theorem rmse_triangle (Y X Z : ι → ℝ) : rmse Y Z ≤ rmse Y X + rmse X Z := by
  rw [rmse_def, rmse_def, rmse_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have hsplit : WithLp.toLp 2 (Y - Z) = WithLp.toLp 2 (Y - X) + WithLp.toLp 2 (X - Z) := by
    rw [← WithLp.toLp_add, sub_add_sub_cancel]
  rw [hsplit]
  exact norm_add_le _ _

/-- Absolute homogeneity of `rmse` under scalar multiplication. -/
theorem rmse_smul (c : ℝ) (Y YEst : ι → ℝ) :
    rmse (c • Y) (c • YEst) = |c| * rmse Y YEst := by
  rw [rmse_def, rmse_def, ← smul_sub, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  ring

/-- Translation invariance of `rmse`. -/
@[simp]
theorem rmse_add_right (Y YEst Z : ι → ℝ) :
    rmse (Y + Z) (YEst + Z) = rmse Y YEst := by
  rw [rmse_def, rmse_def, add_sub_add_right_eq_sub]

/-- Explicit mean-square formula: on a nonempty index type `ι`, `(rmse Y YEst)^2` equals the
arithmetic mean of squared coordinatewise residuals. -/
theorem rmse_sq [Nonempty ι] (Y YEst : ι → ℝ) :
    rmse Y YEst ^ 2 = (∑ i : ι, (Y i - YEst i) ^ 2) / (Fintype.card ι : ℝ) := by
  have hN : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : ‖(WithLp.toLp 2 (Y - YEst) : EuclideanSpace ℝ ι)‖ ^ 2 =
      ∑ i : ι, (Y i - YEst i) ^ 2 := by
    simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (Y - YEst))
  rw [rmse_def, mul_pow, div_pow, one_pow, Real.sq_sqrt hN.le, hnorm, one_div_mul_eq_div]

/-- Explicit square-root representation of `rmse` as the square root of the mean squared coordinate
error on a nonempty index type. -/
theorem rmse_eq_sqrt_mean_sq [Nonempty ι] (Y YEst : ι → ℝ) :
    rmse Y YEst = Real.sqrt ((∑ i : ι, (Y i - YEst i) ^ 2) / (Fintype.card ι : ℝ)) := by
  rw [← rmse_sq Y YEst, Real.sqrt_sq (rmse_nonneg Y YEst)]

/-- Arithmetic mean $\bar{y} = \frac{1}{N} \sum_{i} Y_i$ of the entries of a vector `Y : ι → ℝ`. -/
noncomputable def meanEntry (Y : ι → ℝ) : ℝ :=
  (∑ i : ι, Y i) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `meanEntry`. -/
lemma meanEntry_def (Y : ι → ℝ) :
    meanEntry Y = (∑ i : ι, Y i) / (Fintype.card ι : ℝ) :=
  rfl

/-- The mean entry of the zero vector is zero. -/
@[simp, grind =]
theorem meanEntry_zero : meanEntry (0 : ι → ℝ) = 0 := by
  simp [meanEntry_def]

/-- Additivity of `meanEntry`. -/
theorem meanEntry_add (X Y : ι → ℝ) : meanEntry (X + Y) = meanEntry X + meanEntry Y := by
  simp only [meanEntry_def, Pi.add_apply, Finset.sum_add_distrib, add_div]

/-- Homogeneity of `meanEntry` under scalar multiplication. -/
theorem meanEntry_smul (c : ℝ) (Y : ι → ℝ) : meanEntry (c • Y) = c * meanEntry Y := by
  simp only [meanEntry_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- The mean entry of a constant vector on a nonempty finite index type equals that constant. -/
@[simp]
theorem meanEntry_const [Nonempty ι] (c : ℝ) : meanEntry (fun _ : ι ↦ c) = c := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [meanEntry_def, mul_comm, hne]

/-- Entrywise nonnegative vectors have nonnegative `meanEntry`. -/
theorem meanEntry_nonneg {Y : ι → ℝ} (hY : ∀ i, 0 ≤ Y i) : 0 ≤ meanEntry Y :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hY i) (Nat.cast_nonneg _)

/-- Every nonzero entrywise nonnegative vector on a nonempty finite index type has strictly
positive `meanEntry`. -/
theorem meanEntry_pos [Nonempty ι] {Y : ι → ℝ} (hY_nonneg : ∀ i, 0 ≤ Y i) (hY_ne : Y ≠ 0) :
    0 < meanEntry Y := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hY_ne
  have hi₀_pos : 0 < Y i₀ := lt_of_le_of_ne (hY_nonneg i₀) (Ne.symm hi₀)
  have hsum_pos : 0 < ∑ i : ι, Y i :=
    Finset.sum_pos' (fun i _ ↦ hY_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  exact div_pos hsum_pos (Nat.cast_pos.mpr Fintype.card_pos)

/-- **Cauchy--Schwarz bound for `meanEntry`**: on a nonempty finite index type `ι`, the arithmetic
mean of `Y` is at most $\|Y\|_2 / \sqrt{|\iota|}$. -/
theorem meanEntry_le_norm_div_sqrt [Nonempty ι] (Y : ι → ℝ) :
    meanEntry Y ≤ ‖WithLp.toLp 2 Y‖ / Real.sqrt (Fintype.card ι : ℝ) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 Y
  have hu_norm : ‖u‖ = Real.sqrt N := by
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.real_norm_sq_eq]
    simp [u, N]
  have hcs : ∑ i : ι, Y i ≤ Real.sqrt N * ‖y‖ := by
    calc
      ∑ i : ι, Y i = inner ℝ u y := by
        simp [u, y, EuclideanSpace.inner_toLp_toLp, dotProduct]
      _ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
      _ = Real.sqrt N * ‖y‖ := by rw [hu_norm]
  rw [meanEntry_def]
  calc
    (∑ i : ι, Y i) / N ≤ (Real.sqrt N * ‖y‖) / N :=
      div_le_div_of_nonneg_right hcs hN_pos.le
    _ = (Real.sqrt N * ‖y‖) / (Real.sqrt N * Real.sqrt N) := by
      rw [Real.mul_self_sqrt hN_pos.le]
    _ = ‖y‖ / Real.sqrt N := mul_div_mul_left ‖y‖ (Real.sqrt N) hsqrt_pos.ne'

/-- Normalized root-mean-square error $\mathrm{RMSE}(Y, Y^*) / \bar{y}$ relative to the mean entry
of the ground-truth vector `Y`. -/
noncomputable def nrmse (Y YEst : ι → ℝ) : ℝ :=
  rmse Y YEst / meanEntry Y

/-- Definitional unfolding of `nrmse`. -/
lemma nrmse_def (Y YEst : ι → ℝ) : nrmse Y YEst = rmse Y YEst / meanEntry Y :=
  rfl

/-- For any ground-truth vector `Y` with nonzero `meanEntry`, the normalized root-mean-square
error between `Y` and itself is zero. -/
theorem nrmse_self {Y : ι → ℝ} (hY : meanEntry Y ≠ 0) : nrmse Y Y = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp
    (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (div_ne_zero_iff.mp (meanEntry_def Y ▸ hY)).2))
  rw [nrmse_def, div_eq_iff hY, zero_mul, rmse_self]

/-- When `0 < meanEntry Y`, `nrmse Y YEst` is nonnegative. -/
theorem nrmse_nonneg {Y YEst : ι → ℝ} (hmean : 0 < meanEntry Y) :
    0 ≤ nrmse Y YEst :=
  div_nonneg (rmse_nonneg Y YEst) hmean.le

/-- When `ι` is nonempty and `0 < meanEntry Y`, `nrmse Y YEst = 0` if and only if `Y = YEst`. -/
theorem nrmse_eq_zero_iff [Nonempty ι] {Y YEst : ι → ℝ} (hmean : 0 < meanEntry Y) :
    nrmse Y YEst = 0 ↔ Y = YEst := by
  rw [nrmse_def, div_eq_zero_iff, or_iff_left hmean.ne', rmse_eq_zero_iff]

/-- Positive scale invariance of `nrmse`: when `0 < c` and `meanEntry Y ≠ 0`, multiplying both `Y`
and `YEst` by `c` leaves `nrmse` unchanged. -/
theorem nrmse_smul {c : ℝ} (hc : 0 < c) {Y : ι → ℝ} (hY : meanEntry Y ≠ 0) (YEst : ι → ℝ) :
    nrmse (c • Y) (c • YEst) = nrmse Y YEst := by
  have hcY : meanEntry (c • Y) ≠ 0 := by
    rw [meanEntry_smul]
    exact mul_ne_zero hc.ne' hY
  rw [nrmse_def, nrmse_def, div_eq_div_iff hcY hY, rmse_smul, abs_of_pos hc, meanEntry_smul]
  ring

/-- Sign reversal under negative rescaling: when `c < 0` and `meanEntry Y ≠ 0`,
`nrmse (c • Y) (c • YEst)` negates `nrmse Y YEst` because `rmse` scales by `|c| = -c` whereas
`meanEntry` scales by `c`. -/
theorem nrmse_smul_of_neg {c : ℝ} (hc : c < 0) {Y : ι → ℝ} (hY : meanEntry Y ≠ 0)
    (YEst : ι → ℝ) :
    nrmse (c • Y) (c • YEst) = -nrmse Y YEst := by
  have hcY : meanEntry (c • Y) ≠ 0 := by
    rw [meanEntry_smul]
    exact mul_ne_zero hc.ne hY
  rw [nrmse_def, nrmse_def, ← neg_div, div_eq_div_iff hcY hY, rmse_smul, abs_of_neg hc,
    meanEntry_smul]
  ring

/-- Percentage Euclidean relative error $\epsilon(Y, Y^*) = \frac{\|Y - Y^*\|_2}{\|Y\|_2} \times
100$ between a ground-truth vector `Y` and an estimated vector `YEst`. -/
noncomputable def relativeError (Y YEst : ι → ℝ) : ℝ :=
  (‖WithLp.toLp 2 (Y - YEst)‖ / ‖WithLp.toLp 2 Y‖) * 100

/-- Definitional unfolding of `relativeError`. -/
lemma relativeError_def (Y YEst : ι → ℝ) :
    relativeError Y YEst = (‖WithLp.toLp 2 (Y - YEst)‖ / ‖WithLp.toLp 2 Y‖) * 100 :=
  rfl

/-- For a nonzero ground-truth vector `Y`, the percentage relative error between `Y` and itself is
zero. -/
theorem relativeError_self {Y : ι → ℝ} (hY : Y ≠ 0) : relativeError Y Y = 0 := by
  have hnorm : ‖WithLp.toLp 2 Y‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hY)
  rw [relativeError_def, mul_eq_zero_iff_right (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_iff hnorm, zero_mul, sub_self, WithLp.toLp_zero, norm_zero]

/-- Percentage relative error is always nonnegative. -/
theorem relativeError_nonneg (Y YEst : ι → ℝ) : 0 ≤ relativeError Y YEst := by
  rw [relativeError_def]
  exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)

/-- For a nonzero ground-truth vector `Y`, `relativeError Y YEst = 0` if and only if `Y = YEst`. -/
theorem relativeError_eq_zero_iff {Y YEst : ι → ℝ} (hY : Y ≠ 0) :
    relativeError Y YEst = 0 ↔ Y = YEst := by
  have hLp : WithLp.toLp 2 Y ≠ 0 := by
    intro h0
    exact hY ((WithLp.toLp_injective 2) (h0.trans (WithLp.toLp_zero 2).symm))
  have hnorm : ‖WithLp.toLp 2 Y‖ ≠ 0 := norm_ne_zero_iff.mpr hLp
  rw [relativeError_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hnorm, norm_eq_zero, ← WithLp.toLp_zero 2 (V := ι → ℝ),
    (WithLp.toLp_injective 2).eq_iff, sub_eq_zero]

/-- Nonzero scale invariance of `relativeError`: for `c ≠ 0` and a nonzero ground-truth vector `Y`,
multiplying both `Y` and `YEst` by `c` leaves `relativeError` unchanged. -/
theorem relativeError_smul {c : ℝ} (hc : c ≠ 0) {Y : ι → ℝ} (hY : Y ≠ 0) (YEst : ι → ℝ) :
    relativeError (c • Y) (c • YEst) = relativeError Y YEst := by
  have hnorm : ‖WithLp.toLp 2 Y‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hY)
  have hcY : ‖WithLp.toLp 2 (c • Y)‖ ≠ 0 := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    exact mul_ne_zero (abs_ne_zero.mpr hc) hnorm
  rw [relativeError_def, relativeError_def]
  congr 1
  rw [div_eq_div_iff hcY hnorm, ← smul_sub, WithLp.toLp_smul, WithLp.toLp_smul,
    norm_smul, norm_smul, Real.norm_eq_abs]
  ring

/-- **Cauchy--Schwarz comparison between `relativeError` and `nrmse`**: when `ι` is nonempty and
`0 < meanEntry Y`, the percentage relative error never exceeds `100 * nrmse Y YEst`. -/
theorem relativeError_le_hundred_mul_nrmse [Nonempty ι] {Y : ι → ℝ}
    (hmean : 0 < meanEntry Y) (YEst : ι → ℝ) :
    relativeError Y YEst ≤ 100 * nrmse Y YEst := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hprod_pos : 0 < Real.sqrt N * meanEntry Y := mul_pos hsqrt_pos hmean
  have hcs : Real.sqrt N * meanEntry Y ≤ ‖WithLp.toLp 2 Y‖ := by
    rw [mul_comm]
    exact (le_div_iff₀ hsqrt_pos).mp (meanEntry_le_norm_div_sqrt Y)
  have hnrmse_eq : nrmse Y YEst =
      ‖WithLp.toLp 2 (Y - YEst)‖ / (Real.sqrt N * meanEntry Y) := by
    rw [nrmse_def, rmse_def, one_div_mul_eq_div, div_div]
  have hdiv :
      ‖WithLp.toLp 2 (Y - YEst)‖ / ‖WithLp.toLp 2 Y‖ ≤
        ‖WithLp.toLp 2 (Y - YEst)‖ / (Real.sqrt N * meanEntry Y) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hprod_pos hcs
  rw [relativeError_def, hnrmse_eq, mul_comm 100]
  exact mul_le_mul_of_nonneg_right hdiv (by norm_num)

/-- Equality case of the Cauchy--Schwarz comparison: when the ground-truth vector has constant
positive entries `c`, `relativeError` coincides with `100 * nrmse`. -/
theorem relativeError_eq_hundred_mul_nrmse_of_const [Nonempty ι] {c : ℝ} (hc : 0 < c)
    (YEst : ι → ℝ) :
    relativeError (fun _ : ι ↦ c) YEst = 100 * nrmse (fun _ : ι ↦ c) YEst := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hconst_norm : ‖(WithLp.toLp 2 (fun _ : ι ↦ c) : EuclideanSpace ℝ ι)‖ =
      Real.sqrt N * c := by
    have hrhs_nonneg : 0 ≤ Real.sqrt N * c := mul_nonneg hsqrt_pos.le hc.le
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nonneg,
      EuclideanSpace.real_norm_sq_eq]
    congr 1
    simp [N, mul_pow, Real.sq_sqrt hN_pos.le]
  rw [relativeError_def, nrmse_def, meanEntry_const c, rmse_def, hconst_norm,
    one_div_mul_eq_div, div_div]
  ring

/-- Strict separation witness on `Fin 2`: on a non-uniform positive ground-truth vector
`![1, 3]` with imperfect estimate `![1, 1]`, `0 < meanEntry Y` and `relativeError Y YEst` is
strictly smaller than `100 * nrmse Y YEst`. -/
theorem exists_relativeError_lt_hundred_mul_nrmse :
    ∃ Y YEst : Fin 2 → ℝ,
      (∀ i, 0 < Y i) ∧ 0 < meanEntry Y ∧ relativeError Y YEst < 100 * nrmse Y YEst := by
  let Y : Fin 2 → ℝ := ![1, 3]
  let YEst : Fin 2 → ℝ := ![1, 1]
  have hmean : meanEntry Y = 2 := by
    simp [meanEntry_def, Y, Fin.sum_univ_two]
    norm_num
  refine ⟨Y, YEst, ?_, by linarith, ?_⟩
  · intro i
    fin_cases i <;> simp [Y]
  · have hdiff : ‖(WithLp.toLp 2 (Y - YEst) : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      have hsq : ‖(WithLp.toLp 2 (Y - YEst) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [Y, YEst, Fin.sum_univ_two]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hnormY : ‖(WithLp.toLp 2 Y : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 10 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simp [Y, Fin.sum_univ_two]
      norm_num
    have hlt_sqrt : Real.sqrt 8 < Real.sqrt 10 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt8 : Real.sqrt 8 = Real.sqrt 2 * 2 := by
      have : (8 : ℝ) = 2 * 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have htwo_sqrt2_pos : 0 < Real.sqrt 2 * 2 :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    rw [relativeError_def, nrmse_def, rmse_def, hmean, hdiff, hnormY]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    rw [hcard]
    have hrhs : 100 * (1 / Real.sqrt 2 * 2 / 2) = (2 / (Real.sqrt 2 * 2)) * 100 := by ring
    rw [hrhs]
    refine mul_lt_mul_of_pos_right ?_ (by norm_num)
    exact div_lt_div_of_pos_left (by norm_num) htwo_sqrt2_pos (hsqrt8 ▸ hlt_sqrt)

end ValidationErrorMetrics

/-! ### Stage-Wise Iteration Errors and Intrinsic Error Propagation -/

section StageWiseErrorPropagation

/-- Norm-weighted triangle inequality for percentage Euclidean relative error across an
intermediate nonzero state `y`. -/
theorem relativeError_weighted_triangle {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (z : ι → ℝ) :
    relativeError x z ≤
      relativeError x y +
        (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 x‖) * relativeError y z := by
  have hxLp : WithLp.toLp 2 x ≠ 0 := fun h0 ↦
    hx ((WithLp.toLp_injective 2) (h0.trans (WithLp.toLp_zero 2).symm))
  have hyLp : WithLp.toLp 2 y ≠ 0 := fun h0 ↦
    hy ((WithLp.toLp_injective 2) (h0.trans (WithLp.toLp_zero 2).symm))
  have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr hxLp
  have hy_ne : ‖WithLp.toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.mpr hyLp
  have htri : ‖WithLp.toLp 2 (x - z)‖ ≤
      ‖WithLp.toLp 2 (x - y)‖ + ‖WithLp.toLp 2 (y - z)‖ := by
    have hsplit : WithLp.toLp 2 (x - z) =
        WithLp.toLp 2 (x - y) + WithLp.toLp 2 (y - z) := by
      rw [← WithLp.toLp_add, sub_add_sub_cancel]
    rw [hsplit]
    exact norm_add_le _ _
  have hdiv :
      ‖WithLp.toLp 2 (x - z)‖ / ‖WithLp.toLp 2 x‖ ≤
        ‖WithLp.toLp 2 (x - y)‖ / ‖WithLp.toLp 2 x‖ +
          (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 x‖) *
            (‖WithLp.toLp 2 (y - z)‖ / ‖WithLp.toLp 2 y‖) := by
    have hcancel :
        (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 x‖) *
          (‖WithLp.toLp 2 (y - z)‖ / ‖WithLp.toLp 2 y‖) =
            ‖WithLp.toLp 2 (y - z)‖ / ‖WithLp.toLp 2 x‖ := by
      rw [div_mul_div_comm, mul_comm ‖WithLp.toLp 2 y‖,
        mul_div_mul_right _ _ hy_ne]
    rw [hcancel, ← add_div]
    exact div_le_div_of_nonneg_right htri hx_pos.le
  rw [relativeError_def, relativeError_def, relativeError_def]
  calc
    (‖WithLp.toLp 2 (x - z)‖ / ‖WithLp.toLp 2 x‖) * 100
        ≤ (‖WithLp.toLp 2 (x - y)‖ / ‖WithLp.toLp 2 x‖ +
            (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 x‖) *
              (‖WithLp.toLp 2 (y - z)‖ / ‖WithLp.toLp 2 y‖)) * 100 :=
      mul_le_mul_of_nonneg_right hdiv (by norm_num)
    _ = (‖WithLp.toLp 2 (x - y)‖ / ‖WithLp.toLp 2 x‖) * 100 +
          (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 x‖) *
            ((‖WithLp.toLp 2 (y - z)‖ / ‖WithLp.toLp 2 y‖) * 100) := by
      ring

/-- Intrinsic quadratic propagation bound for percentage Euclidean relative error across two
consecutive approximations `x → y → z`. -/
theorem relativeError_comp_le {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (z : ι → ℝ) :
    relativeError x z ≤
      relativeError x y + (1 + relativeError x y / 100) * relativeError y z := by
  have hxLp : WithLp.toLp 2 x ≠ 0 := fun h0 ↦
    hx ((WithLp.toLp_injective 2) (h0.trans (WithLp.toLp_zero 2).symm))
  have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr hxLp
  have hy_bound : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 (x - y)‖ := by
    have hsplit : WithLp.toLp 2 y = WithLp.toLp 2 x - WithLp.toLp 2 (x - y) := by
      rw [← WithLp.toLp_sub, sub_sub_cancel]
    rw [hsplit]
    exact norm_sub_le _ _
  have hratio : ‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 x‖ ≤ 1 + relativeError x y / 100 := by
    calc
      ‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 x‖
          ≤ (‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 (x - y)‖) / ‖WithLp.toLp 2 x‖ :=
        div_le_div_of_nonneg_right hy_bound hx_pos.le
      _ = 1 + ‖WithLp.toLp 2 (x - y)‖ / ‖WithLp.toLp 2 x‖ := by
        rw [add_div, div_self hx_pos.ne']
      _ = 1 + relativeError x y / 100 := by
        rw [relativeError_def, mul_div_cancel_right₀ _ (by norm_num)]
  refine (relativeError_weighted_triangle hx hy z).trans ?_
  gcongr
  exact relativeError_nonneg y z

/-- OD calibration error $\epsilon(\tilde{c}, A X^*)$: percentage relative error between observed
sensor link traffic counts `cObs` and expected calibrated link counts `A *ᵥ XStar`. -/
noncomputable def odCalibrationError {Q W : Type*} [Fintype Q] [Fintype W]
    (cObs : Q → ℝ) (A : Matrix Q W ℝ) (XStar : W → ℝ) : ℝ :=
  relativeError cObs (A *ᵥ XStar)

/-- Definitional unfolding of `odCalibrationError`. -/
lemma odCalibrationError_def {Q W : Type*} [Fintype Q] [Fintype W]
    (cObs : Q → ℝ) (A : Matrix Q W ℝ) (XStar : W → ℝ) :
    odCalibrationError cObs A XStar = relativeError cObs (A *ᵥ XStar) :=
  rfl

/-- `odCalibrationError` is always nonnegative. -/
theorem odCalibrationError_nonneg {Q W : Type*} [Fintype Q] [Fintype W]
    (cObs : Q → ℝ) (A : Matrix Q W ℝ) (XStar : W → ℝ) :
    0 ≤ odCalibrationError cObs A XStar :=
  relativeError_nonneg cObs (A *ᵥ XStar)

/-- For nonzero observed counts `cObs`, `odCalibrationError` vanishes if and only if `A *ᵥ XStar`
matches `cObs` exactly. -/
theorem odCalibrationError_eq_zero_iff {Q W : Type*} [Fintype Q] [Fintype W]
    {cObs : Q → ℝ} (hcObs : cObs ≠ 0) (A : Matrix Q W ℝ) (XStar : W → ℝ) :
    odCalibrationError cObs A XStar = 0 ↔ cObs = A *ᵥ XStar :=
  relativeError_eq_zero_iff hcObs

/-- Calibration-to-simulation error $\epsilon(A X^*, c^*)$: percentage relative error between
expected calibrated link counts `A *ᵥ XStar` and simulated link traffic counts `cSim`. -/
noncomputable def calibToSimError {Q W : Type*} [Fintype Q] [Fintype W]
    (A : Matrix Q W ℝ) (XStar : W → ℝ) (cSim : Q → ℝ) : ℝ :=
  relativeError (A *ᵥ XStar) cSim

/-- Definitional unfolding of `calibToSimError`. -/
lemma calibToSimError_def {Q W : Type*} [Fintype Q] [Fintype W]
    (A : Matrix Q W ℝ) (XStar : W → ℝ) (cSim : Q → ℝ) :
    calibToSimError A XStar cSim = relativeError (A *ᵥ XStar) cSim :=
  rfl

/-- `calibToSimError` is always nonnegative. -/
theorem calibToSimError_nonneg {Q W : Type*} [Fintype Q] [Fintype W]
    (A : Matrix Q W ℝ) (XStar : W → ℝ) (cSim : Q → ℝ) :
    0 ≤ calibToSimError A XStar cSim :=
  relativeError_nonneg (A *ᵥ XStar) cSim

/-- When `A *ᵥ XStar ≠ 0`, `calibToSimError` vanishes if and only if `A *ᵥ XStar = cSim`. -/
theorem calibToSimError_eq_zero_iff {Q W : Type*} [Fintype Q] [Fintype W]
    {A : Matrix Q W ℝ} {XStar : W → ℝ} (hAX : A *ᵥ XStar ≠ 0) (cSim : Q → ℝ) :
    calibToSimError A XStar cSim = 0 ↔ A *ᵥ XStar = cSim :=
  relativeError_eq_zero_iff hAX

/-- Iteration error $\epsilon(\tilde{c}, c^*)$: percentage relative error between observed ground
truth link counts `cObs` and simulated link counts `cSim` at the end of an iteration round. -/
noncomputable def iterationError {Q : Type*} [Fintype Q] (cObs cSim : Q → ℝ) : ℝ :=
  relativeError cObs cSim

/-- Definitional unfolding of `iterationError`. -/
lemma iterationError_def {Q : Type*} [Fintype Q] (cObs cSim : Q → ℝ) :
    iterationError cObs cSim = relativeError cObs cSim :=
  rfl

/-- For nonzero observed counts `cObs`, `iterationError` vanishes when simulated counts equal
observed counts. -/
theorem iterationError_self {Q : Type*} [Fintype Q] {cObs : Q → ℝ} (hc : cObs ≠ 0) :
    iterationError cObs cObs = 0 :=
  relativeError_self hc

/-- `iterationError` is always nonnegative. -/
theorem iterationError_nonneg {Q : Type*} [Fintype Q] (cObs cSim : Q → ℝ) :
    0 ≤ iterationError cObs cSim :=
  relativeError_nonneg cObs cSim

/-- For nonzero observed counts `cObs`, `iterationError` vanishes if and only if `cObs = cSim`. -/
theorem iterationError_eq_zero_iff {Q : Type*} [Fintype Q]
    {cObs cSim : Q → ℝ} (hcObs : cObs ≠ 0) :
    iterationError cObs cSim = 0 ↔ cObs = cSim :=
  relativeError_eq_zero_iff hcObs

/-- Fixed-point error $\epsilon(\tau_t, \tau_{t+1})$: percentage relative error between link
average travel-time vectors in consecutive iterations. -/
noncomputable def fixedPointError {L : Type*} [Fintype L] (τPrev τNext : L → ℝ) : ℝ :=
  relativeError τPrev τNext

/-- Definitional unfolding of `fixedPointError`. -/
lemma fixedPointError_def {L : Type*} [Fintype L] (τPrev τNext : L → ℝ) :
    fixedPointError τPrev τNext = relativeError τPrev τNext :=
  rfl

/-- For a nonzero travel-time vector `τ`, `fixedPointError` vanishes at the travel-time fixed point
(`τNext = τ`). -/
theorem fixedPointError_self {L : Type*} [Fintype L] {τ : L → ℝ} (hτ : τ ≠ 0) :
    fixedPointError τ τ = 0 :=
  relativeError_self hτ

/-- `fixedPointError` is always nonnegative. -/
theorem fixedPointError_nonneg {L : Type*} [Fintype L] (τPrev τNext : L → ℝ) :
    0 ≤ fixedPointError τPrev τNext :=
  relativeError_nonneg τPrev τNext

/-- For a nonzero travel-time vector `τPrev`, `fixedPointError τPrev τNext = 0` if and only if
`τPrev = τNext`. -/
theorem fixedPointError_eq_zero_iff {L : Type*} [Fintype L]
    {τPrev τNext : L → ℝ} (hτ : τPrev ≠ 0) :
    fixedPointError τPrev τNext = 0 ↔ τPrev = τNext :=
  relativeError_eq_zero_iff hτ

/-- Nonzero unit-rescaling invariance of `fixedPointError` on a nonzero travel-time vector `τPrev`
(e.g. converting travel times between seconds, minutes, and hours). -/
theorem fixedPointError_smul {L : Type*} [Fintype L] {c : ℝ} (hc : c ≠ 0)
    {τPrev : L → ℝ} (hτ : τPrev ≠ 0) (τNext : L → ℝ) :
    fixedPointError (c • τPrev) (c • τNext) = fixedPointError τPrev τNext :=
  relativeError_smul hc hτ τNext

/-- Two-step travel-time iterate error propagation across consecutive fixed-point steps
`τ₀ → τ₁ → τ₂`. -/
theorem fixedPointError_two_step_le {L : Type*} [Fintype L] {τ₀ τ₁ : L → ℝ}
    (hτ₀ : τ₀ ≠ 0) (hτ₁ : τ₁ ≠ 0) (τ₂ : L → ℝ) :
    fixedPointError τ₀ τ₂ ≤
      fixedPointError τ₀ τ₁ + (1 + fixedPointError τ₀ τ₁ / 100) * fixedPointError τ₁ τ₂ :=
  relativeError_comp_le hτ₀ hτ₁ τ₂

/-- **Exact norm-weighted stage-error triangle inequality**: for nonzero ground-truth counts `cObs`
and nonzero calibrated expected counts `A *ᵥ XStar`, the end-of-round iteration error is bounded by
the OD calibration error plus `‖A X*‖₂ / ‖cObs‖₂` times the calibration-to-simulation error. -/
theorem iterationError_le_weighted_stage_errors {Q W : Type*} [Fintype Q] [Fintype W]
    {cObs : Q → ℝ} {A : Matrix Q W ℝ} {XStar : W → ℝ}
    (hcObs : cObs ≠ 0) (hAX : A *ᵥ XStar ≠ 0) (cSim : Q → ℝ) :
    iterationError cObs cSim ≤
      odCalibrationError cObs A XStar +
        (‖WithLp.toLp 2 (A *ᵥ XStar)‖ / ‖WithLp.toLp 2 cObs‖) *
          calibToSimError A XStar cSim :=
  relativeError_weighted_triangle hcObs hAX cSim

/-- **Intrinsic stage-error propagation bound**: one iteration round compounds OD calibration and
route-assignment simulation so that `iterationError` is bounded purely in terms of
`odCalibrationError` and `calibToSimError`, with multiplicative amplification factor
`1 + odCalibrationError / 100`. -/
theorem iterationError_le_stage_error_propagation {Q W : Type*} [Fintype Q] [Fintype W]
    {cObs : Q → ℝ} {A : Matrix Q W ℝ} {XStar : W → ℝ}
    (hcObs : cObs ≠ 0) (hAX : A *ᵥ XStar ≠ 0) (cSim : Q → ℝ) :
    iterationError cObs cSim ≤
      odCalibrationError cObs A XStar +
        (1 + odCalibrationError cObs A XStar / 100) *
          calibToSimError A XStar cSim :=
  relativeError_comp_le hcObs hAX cSim

/-- **Zero-error exactness**: if both the OD calibration stage and the calibration-to-simulation
stage incur zero percentage error on nonzero vectors `cObs` and `A *ᵥ XStar`, then simulated link
counts recover ground-truth counts exactly and the end-of-round iteration error vanishes. -/
theorem eq_and_iterationError_eq_zero_of_stage_errors_eq_zero {Q W : Type*} [Fintype Q] [Fintype W]
    {cObs cSim : Q → ℝ} {A : Matrix Q W ℝ} {XStar : W → ℝ}
    (hcObs : cObs ≠ 0) (hAX : A *ᵥ XStar ≠ 0)
    (hCalib : odCalibrationError cObs A XStar = 0)
    (hSim : calibToSimError A XStar cSim = 0) :
    cSim = cObs ∧ iterationError cObs cSim = 0 := by
  have h1 : cObs = A *ᵥ XStar := (odCalibrationError_eq_zero_iff hcObs A XStar).mp hCalib
  have h2 : A *ᵥ XStar = cSim := (calibToSimError_eq_zero_iff hAX cSim).mp hSim
  have heq : cSim = cObs := h2.symm.trans h1.symm
  exact ⟨heq, by rw [heq]; exact iterationError_self hcObs⟩

private lemma norm_fin2_eq {v : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : v 0 ^ 2 + v 1 ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa [Fin.sum_univ_two] using hsq

/-- Sharpness and cross-term necessity witness on `Fin 2`: there exist strictly positive
ground-truth counts `cObs`, a `[0, 1]`-valued assignment matrix `A`, strictly positive OD demand
`XStar`, and strictly positive simulated counts `cSim` (`odCalibrationError = 10`,
`calibToSimError = 20`, `iterationError = 32`) such that `iterationError` strictly exceeds the
unweighted sum `odCalibrationError + calibToSimError = 30` and attains the exact propagation bound
`10 + (1 + 10 / 100) * 20 = 32`. -/
theorem exists_stage_error_propagation_tight_and_gt_sum :
    ∃ (cObs cSim : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (XStar : Fin 2 → ℝ),
      (∀ i, 0 < cObs i) ∧ (∀ j, 0 < XStar j) ∧ (∀ i, 0 < cSim i) ∧
      cObs ≠ 0 ∧ A *ᵥ XStar ≠ 0 ∧
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) ∧
      0 < odCalibrationError cObs A XStar ∧
      0 < calibToSimError A XStar cSim ∧
      odCalibrationError cObs A XStar + calibToSimError A XStar cSim <
        iterationError cObs cSim ∧
      iterationError cObs cSim =
        odCalibrationError cObs A XStar +
          (1 + odCalibrationError cObs A XStar / 100) * calibToSimError A XStar cSim := by
  let cObs : Fin 2 → ℝ := ![60, 80]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let XStar : Fin 2 → ℝ := ![66, 88]
  let cSim : Fin 2 → ℝ := ![(396 : ℝ) / 5, (528 : ℝ) / 5]
  have hAX_eq : A *ᵥ XStar = ![66, 88] := by
    ext i; fin_cases i <;> simp [A, XStar, mulVec, dotProduct, Fin.sum_univ_two]
  have hcObs_pos : ∀ i : Fin 2, 0 < cObs i := fun i ↦ by fin_cases i <;> simp [cObs]
  have hXStar_pos : ∀ j : Fin 2, 0 < XStar j := fun j ↦ by fin_cases j <;> simp [XStar]
  have hcSim_pos : ∀ i : Fin 2, 0 < cSim i := fun i ↦ by fin_cases i <;> simp [cSim]
  have hcObs_ne : cObs ≠ 0 := fun h0 ↦ by simpa [cObs] using congrFun h0 0
  have hAX_ne : A *ᵥ XStar ≠ 0 := by
    rw [hAX_eq]; exact fun h0 ↦ by simpa using congrFun h0 0
  have hA_prob : ∀ i j : Fin 2, 0 ≤ A i j ∧ A i j ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hnorm_cObs : ‖(WithLp.toLp 2 cObs : EuclideanSpace ℝ (Fin 2))‖ = 100 :=
    norm_fin2_eq (by norm_num) (by simp [cObs]; norm_num)
  have hnorm_AX : ‖(WithLp.toLp 2 (A *ᵥ XStar) : EuclideanSpace ℝ (Fin 2))‖ = 110 := by
    rw [hAX_eq]; exact norm_fin2_eq (by norm_num) (by simp; norm_num)
  have hCalib_val : odCalibrationError cObs A XStar = 10 := by
    rw [odCalibrationError_def, relativeError_def, hnorm_cObs, hAX_eq,
      norm_fin2_eq (r := 10) (by norm_num) (by simp [cObs]; norm_num)]
    norm_num
  have hSim_val : calibToSimError A XStar cSim = 20 := by
    rw [calibToSimError_def, relativeError_def, hnorm_AX, hAX_eq,
      norm_fin2_eq (r := 22) (by norm_num) (by simp [cSim]; norm_num)]
    norm_num
  have hIter_val : iterationError cObs cSim = 32 := by
    rw [iterationError_def, relativeError_def, hnorm_cObs,
      norm_fin2_eq (r := 32) (by norm_num) (by simp [cObs, cSim]; norm_num)]
    norm_num
  refine ⟨cObs, cSim, A, XStar, hcObs_pos, hXStar_pos, hcSim_pos, hcObs_ne, hAX_ne, hA_prob,
    by linarith, by linarith, by linarith, ?_⟩
  rw [hCalib_val, hSim_val, hIter_val]; norm_num

end StageWiseErrorPropagation

/-! ### Synthetic Bidirectional Rectangular Grid Networks -/

section SyntheticGridNetworks

/-- The finite set of ordered distinct origin-destination (OD) pairs `(o, d)` with `o ≠ d` formed
from a finite set `S` of points of interest. -/
def distinctOdPairs {α : Type*} [DecidableEq α] (S : Finset α) : Finset (α × α) :=
  (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)

/-- Definitional unfolding of `distinctOdPairs`. -/
lemma distinctOdPairs_def {α : Type*} [DecidableEq α] (S : Finset α) :
    distinctOdPairs S = (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2) :=
  rfl

/-- Membership characterization for `distinctOdPairs S`. -/
@[simp, grind =]
theorem mem_distinctOdPairs {α : Type*} [DecidableEq α] {S : Finset α} {p : α × α} :
    p ∈ distinctOdPairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
  simp [distinctOdPairs_def, and_assoc]

/-- `distinctOdPairs S` coincides with Mathlib's `Finset.offDiag`. -/
theorem distinctOdPairs_eq_offDiag {α : Type*} [DecidableEq α] (S : Finset α) :
    distinctOdPairs S = S.offDiag := by
  ext p
  simp

/-- The empty POI set generates zero distinct OD pairs. -/
@[simp]
theorem distinctOdPairs_empty {α : Type*} [DecidableEq α] :
    distinctOdPairs (∅ : Finset α) = ∅ := by
  simp [distinctOdPairs_def]

/-- A singleton POI set generates zero distinct OD pairs. -/
@[simp]
theorem distinctOdPairs_singleton {α : Type*} [DecidableEq α] (a : α) :
    distinctOdPairs ({a} : Finset α) = ∅ := by
  rw [distinctOdPairs_eq_offDiag, Finset.offDiag_singleton]

/-- Monotonicity of `distinctOdPairs` with respect to POI subset inclusion. -/
@[gcongr, mono]
theorem distinctOdPairs_mono {α : Type*} [DecidableEq α] {S T : Finset α} (h : S ⊆ T) :
    distinctOdPairs S ⊆ distinctOdPairs T := by
  rw [distinctOdPairs_eq_offDiag, distinctOdPairs_eq_offDiag]
  exact Finset.offDiag_mono h

/-- Reversing origin and destination preserves membership in `distinctOdPairs S`. -/
theorem swap_mem_distinctOdPairs_iff {α : Type*} [DecidableEq α] {S : Finset α} {p : α × α} :
    p.swap ∈ distinctOdPairs S ↔ p ∈ distinctOdPairs S := by
  simp [ne_comm, and_left_comm]

/-- **General OD pair count formula**: a set `S` of $|S|$ points of interest yields exactly
$|S|(|S| - 1)$ distinct ordered origin-destination pairs. -/
theorem card_distinctOdPairs {α : Type*} [DecidableEq α] (S : Finset α) :
    (distinctOdPairs S).card = S.card * (S.card - 1) := by
  rw [distinctOdPairs_eq_offDiag, Finset.offDiag_card, Nat.mul_sub_one]

/-- Bidirectional $m \times n$ rectangular grid road network digraph on `Fin m × Fin n`, obtained
by replacing every undirected grid edge of `Combinatorics.Grid.rectGridGraph m n` with a pair of
oppositely directed links. -/
def gridNetworkDigraph (m n : ℕ) : Digraph (Fin m × Fin n) :=
  (Combinatorics.Grid.rectGridGraph m n).toDigraph

/-- Definitional unfolding of `gridNetworkDigraph`. -/
lemma gridNetworkDigraph_def (m n : ℕ) :
    gridNetworkDigraph m n = (Combinatorics.Grid.rectGridGraph m n).toDigraph :=
  rfl

/-- Adjacency in `gridNetworkDigraph m n` coincides with unit-Manhattan-step adjacency in
`Combinatorics.Grid.rectGridGraph m n`. -/
@[simp, grind =]
theorem gridNetworkDigraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (gridNetworkDigraph m n).Adj u v ↔ (Combinatorics.Grid.rectGridGraph m n).Adj u v :=
  Iff.rfl

/-- Decidable adjacency instance on `gridNetworkDigraph m n`. -/
instance instDecidableRelGridNetworkDigraphAdj (m n : ℕ) :
    DecidableRel (gridNetworkDigraph m n).Adj :=
  inferInstanceAs (DecidableRel (Combinatorics.Grid.rectGridGraph m n).Adj)

/-- Every bidirectional grid road network digraph is loopless (no self-loop links). -/
theorem isLoopless_gridNetworkDigraph (m n : ℕ) :
    (gridNetworkDigraph m n).IsLoopless :=
  SimpleGraph.isLoopless_toDigraph _

/-- Every bidirectional grid road network digraph is symmetric (every link has a reverse link). -/
theorem isSymmetric_gridNetworkDigraph (m n : ℕ) :
    (gridNetworkDigraph m n).IsSymmetric :=
  SimpleGraph.isSymmetric_toDigraph _

/-- Reversing all directed links of `gridNetworkDigraph m n` yields the same digraph. -/
@[simp]
theorem reverse_gridNetworkDigraph (m n : ℕ) :
    (gridNetworkDigraph m n).reverse = gridNetworkDigraph m n :=
  SimpleGraph.reverse_toDigraph _

private lemma card_filter_isUpStep {m n : ℕ} (u : Fin m × Fin n) :
    (Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsUpStep u w).card =
      if 0 < u.1.val then 1 else 0 := by
  split_ifs with h
  · have hfilter :
        (Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsUpStep u w) =
          {(⟨u.1.val - 1, by omega⟩, u.2)} := by
      ext ⟨w₁, w₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Combinatorics.Grid.isUpStep_iff,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      omega
    rw [hfilter, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    rw [Combinatorics.Grid.isUpStep_iff]
    omega

private lemma card_filter_isDownStep {m n : ℕ} (u : Fin m × Fin n) :
    (Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsDownStep u w).card =
      if u.1.val + 1 < m then 1 else 0 := by
  split_ifs with h
  · have hfilter :
        (Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsDownStep u w) =
          {(⟨u.1.val + 1, h⟩, u.2)} := by
      ext ⟨w₁, w₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Combinatorics.Grid.isDownStep_iff,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      omega
    rw [hfilter, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    rw [Combinatorics.Grid.isDownStep_iff]
    have hw := w.1.isLt
    omega

private lemma card_filter_isLeftStep {m n : ℕ} (u : Fin m × Fin n) :
    (Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsLeftStep u w).card =
      if 0 < u.2.val then 1 else 0 := by
  have hswap := card_filter_isUpStep (u := u.swap)
  simp only [Prod.fst_swap] at hswap
  rw [← hswap]
  refine Finset.card_bij (fun w _ ↦ w.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Combinatorics.Grid.isUpStep_swap_iff.mpr hw
  · intro w hw
    refine ⟨w.swap, ?_, Prod.swap_swap w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Combinatorics.Grid.isUpStep_swap_iff.mp hw

private lemma card_filter_isRightStep {m n : ℕ} (u : Fin m × Fin n) :
    (Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsRightStep u w).card =
      if u.2.val + 1 < n then 1 else 0 := by
  have hswap := card_filter_isDownStep (u := u.swap)
  simp only [Prod.fst_swap] at hswap
  rw [← hswap]
  refine Finset.card_bij (fun w _ ↦ w.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Combinatorics.Grid.isDownStep_swap_iff.mpr hw
  · intro w hw
    refine ⟨w.swap, ?_, Prod.swap_swap w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Combinatorics.Grid.isDownStep_swap_iff.mp hw

/-- **Exact junction outdegree formula**: the number of outgoing directed links from cell `u` in
`gridNetworkDigraph m n` is the sum of indicators of available upward, downward, leftward, and
rightward steps. -/
theorem outDegree_gridNetworkDigraph {m n : ℕ} (u : Fin m × Fin n) :
    (gridNetworkDigraph m n).outDegree u =
      (if 0 < u.1.val then 1 else 0) + (if u.1.val + 1 < m then 1 else 0) +
        (if 0 < u.2.val then 1 else 0) + (if u.2.val + 1 < n then 1 else 0) := by
  rw [Digraph.outDegree_eq_card_filter]
  let SUp := Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsUpStep u w
  let SDown := Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsDownStep u w
  let SLeft := Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsLeftStep u w
  let SRight := Finset.univ.filter fun w : Fin m × Fin n ↦ Combinatorics.Grid.IsRightStep u w
  have hpart : (Finset.univ.filter fun w ↦ (gridNetworkDigraph m n).Adj u w) =
      ((SUp ∪ SDown) ∪ SLeft) ∪ SRight := by
    ext w
    simp only [SUp, SDown, SLeft, SRight, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, gridNetworkDigraph_adj, Combinatorics.Grid.rectGridGraph_adj_iff_step]
    tauto
  have hd1 : Disjoint SUp SDown :=
    Finset.disjoint_filter.mpr fun _ _ hu hd ↦ hu.not_isDownStep hd
  have hd2 : Disjoint (SUp ∪ SDown) SLeft := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ hu hl ↦ hu.not_isLeftStep hl,
      Finset.disjoint_filter.mpr fun _ _ hd hl ↦ hd.not_isLeftStep hl⟩
  have hd3 : Disjoint ((SUp ∪ SDown) ∪ SLeft) SRight := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨Finset.disjoint_filter.mpr fun _ _ hu hr ↦ hu.not_isRightStep hr,
        Finset.disjoint_filter.mpr fun _ _ hd hr ↦ hd.not_isRightStep hr⟩,
      Finset.disjoint_filter.mpr fun _ _ hl hr ↦ hl.not_isRightStep hr⟩
  rw [hpart, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, card_filter_isUpStep, card_filter_isDownStep,
    card_filter_isLeftStep, card_filter_isRightStep]

/-- At every junction of `gridNetworkDigraph m n`, indegree equals outdegree. -/
theorem inDegree_eq_outDegree_gridNetworkDigraph {m n : ℕ} (u : Fin m × Fin n) :
    (gridNetworkDigraph m n).inDegree u = (gridNetworkDigraph m n).outDegree u := by
  rw [← Digraph.outDegree_reverse, reverse_gridNetworkDigraph]

/-- Exact junction indegree formula on `gridNetworkDigraph m n`. -/
theorem inDegree_gridNetworkDigraph {m n : ℕ} (u : Fin m × Fin n) :
    (gridNetworkDigraph m n).inDegree u =
      (if 0 < u.1.val then 1 else 0) + (if u.1.val + 1 < m then 1 else 0) +
        (if 0 < u.2.val then 1 else 0) + (if u.2.val + 1 < n then 1 else 0) := by
  rw [inDegree_eq_outDegree_gridNetworkDigraph, outDegree_gridNetworkDigraph]

/-- Every junction in `gridNetworkDigraph m n` has at most `4` outgoing directed links. -/
theorem outDegree_gridNetworkDigraph_le_four {m n : ℕ} (u : Fin m × Fin n) :
    (gridNetworkDigraph m n).outDegree u ≤ 4 := by
  rw [outDegree_gridNetworkDigraph]
  split_ifs <;> omega

/-- Strictly interior junctions (`0 < i < m - 1` and `0 < j < n - 1`) have outdegree `4`. -/
theorem outDegree_gridNetworkDigraph_of_interior {m n : ℕ} {u : Fin m × Fin n}
    (hi0 : 0 < u.1.val) (him : u.1.val + 1 < m) (hj0 : 0 < u.2.val) (hjn : u.2.val + 1 < n) :
    (gridNetworkDigraph m n).outDegree u = 4 := by
  rw [outDegree_gridNetworkDigraph]
  simp [hi0, him, hj0, hjn]

/-- In any grid of dimensions $m, n \ge 2$, the top-left corner `(0, 0)` has outdegree `2`. -/
theorem outDegree_gridNetworkDigraph_topLeft {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (gridNetworkDigraph m n).outDegree (⟨0, by omega⟩, ⟨0, by omega⟩) = 2 := by
  have hm1 : 0 + 1 < m := by omega
  have hn1 : 0 + 1 < n := by omega
  rw [outDegree_gridNetworkDigraph]
  simp [hm1, hn1]

private lemma sum_fin_pos_indicator :
    ∀ m : ℕ, (∑ i : Fin m, if 0 < i.val then 1 else 0) = m - 1
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_succ]
    simp

private lemma sum_fin_succ_lt_indicator :
    ∀ m : ℕ, (∑ i : Fin m, if i.val + 1 < m then 1 else 0) = m - 1
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp

/-- **General bidirectional grid arc-count formula**: `gridNetworkDigraph m n` has exactly
$2(m(n - 1) + (m - 1)n)$ directed links, proved algebraically via directed handshaking
`Digraph.sum_outDegree_eq_arcCount`. -/
theorem arcCount_gridNetworkDigraph (m n : ℕ) :
    (gridNetworkDigraph m n).arcCount = 2 * (m * (n - 1) + (m - 1) * n) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp_rw [outDegree_gridNetworkDigraph]
  have h1 : (∑ u : Fin m × Fin n, if 0 < u.1.val then 1 else 0) = (m - 1) * n := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [sum_fin_pos_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm n]
  have h2 : (∑ u : Fin m × Fin n, if u.1.val + 1 < m then 1 else 0) = (m - 1) * n := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [sum_fin_succ_lt_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm n]
  have h3 : (∑ u : Fin m × Fin n, if 0 < u.2.val then 1 else 0) = m * (n - 1) := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_fin_pos_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h4 : (∑ u : Fin m × Fin n, if u.2.val + 1 < n then 1 else 0) = m * (n - 1) := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_fin_succ_lt_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  simp only [Finset.sum_add_distrib, h1, h2, h3, h4]
  ring

/-- Perimeter-deficit form of the bidirectional grid arc count for nonempty dimensions
($1 \le m$, $1 \le n$): total directed links plus the boundary deficit $2(m + n)$ equals $4mn$. -/
theorem arcCount_gridNetworkDigraph_add_perim {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (gridNetworkDigraph m n).arcCount + 2 * (m + n) = 4 * m * n := by
  rw [arcCount_gridNetworkDigraph]
  zify [hm, hn]
  ring

/-! #### Small $4 \times 4$ Synthetic Grid Network -/

/-- Junction vertex type `Fin 4 × Fin 4` of the small $4 \times 4$ synthetic grid network. -/
abbrev SmallGridNode : Type := Fin 4 × Fin 4

/-- Bidirectional road network digraph of the small $4 \times 4$ synthetic grid network. -/
def smallGridDigraph : Digraph SmallGridNode :=
  gridNetworkDigraph 4 4

/-- Definitional unfolding of `smallGridDigraph`. -/
lemma smallGridDigraph_def : smallGridDigraph = gridNetworkDigraph 4 4 :=
  rfl

/-- Decidable adjacency instance on `smallGridDigraph`. -/
instance instDecidableRelSmallGridDigraphAdj : DecidableRel smallGridDigraph.Adj :=
  inferInstanceAs (DecidableRel (gridNetworkDigraph 4 4).Adj)

/-- Full set of distinct ordered OD pairs on `SmallGridNode`, where all $16$ junctions serve as
points of interest. -/
def smallGridOdPairs : Finset (SmallGridNode × SmallGridNode) :=
  distinctOdPairs Finset.univ

/-- Definitional unfolding of `smallGridOdPairs`. -/
lemma smallGridOdPairs_def : smallGridOdPairs = distinctOdPairs Finset.univ :=
  rfl

/-- The small $4 \times 4$ synthetic grid network has `16` junction nodes. -/
theorem card_smallGridNode : Fintype.card SmallGridNode = 16 := by
  simp [SmallGridNode]

/-- The small $4 \times 4$ synthetic grid network has `48` directed road links. -/
@[simp]
theorem smallGridDigraph_arcCount : smallGridDigraph.arcCount = 48 := by
  rw [smallGridDigraph_def, arcCount_gridNetworkDigraph]

/-- With all $16$ junctions selected as points of interest, the small $4 \times 4$ synthetic grid
network has `240` distinct ordered OD pairs ($16 \times 15 = 240$). -/
@[simp]
theorem smallGridOdPairs_card : smallGridOdPairs.card = 240 := by
  rw [smallGridOdPairs_def, card_distinctOdPairs, Finset.card_univ, card_smallGridNode]

/-- `smallGridDigraph` is loopless and symmetric, and its underlying undirected road graph is
connected. -/
theorem smallGridDigraph_properties :
    smallGridDigraph.IsLoopless ∧ smallGridDigraph.IsSymmetric ∧
      (Combinatorics.Grid.rectGridGraph 4 4).Connected :=
  ⟨isLoopless_gridNetworkDigraph 4 4, isSymmetric_gridNetworkDigraph 4 4,
    Combinatorics.Grid.connected_rectGridGraph⟩

/-! #### Large $10 \times 10$ Synthetic Grid Network -/

/-- Junction vertex type `Fin 10 × Fin 10` of the large $10 \times 10$ synthetic grid network. -/
abbrev LargeGridNode : Type := Fin 10 × Fin 10

/-- Bidirectional road network digraph of the large $10 \times 10$ synthetic grid network. -/
def largeGridDigraph : Digraph LargeGridNode :=
  gridNetworkDigraph 10 10

/-- Definitional unfolding of `largeGridDigraph`. -/
lemma largeGridDigraph_def : largeGridDigraph = gridNetworkDigraph 10 10 :=
  rfl

/-- Decidable adjacency instance on `largeGridDigraph`. -/
instance instDecidableRelLargeGridDigraphAdj : DecidableRel largeGridDigraph.Adj :=
  inferInstanceAs (DecidableRel (gridNetworkDigraph 10 10).Adj)

/-- Outer-ring point-of-interest predicate on `LargeGridNode`, selecting the `36` perimeter
junctions (`i ∈ {0, 9}` or `j ∈ {0, 9}`) of the $10 \times 10$ grid. -/
def isLargeGridOuterPoi (u : LargeGridNode) : Prop :=
  u.1.val = 0 ∨ u.1.val = 9 ∨ u.2.val = 0 ∨ u.2.val = 9

/-- Inner-ring point-of-interest predicate on `LargeGridNode`, selecting the `12` boundary
junctions of the concentric $\{3, 4, 5, 6\} \times \{3, 4, 5, 6\}$ square. -/
def isLargeGridInnerPoi (u : LargeGridNode) : Prop :=
  (3 ≤ u.1.val ∧ u.1.val ≤ 6 ∧ 3 ≤ u.2.val ∧ u.2.val ≤ 6) ∧
    (u.1.val = 3 ∨ u.1.val = 6 ∨ u.2.val = 3 ∨ u.2.val = 6)

/-- Point-of-interest (POI) predicate on `LargeGridNode`, selecting the junctions on the outer
perimeter ring together with the junctions on the concentric inner $\{3, \dots, 6\}^2$ ring. -/
def isLargeGridPoi (u : LargeGridNode) : Prop :=
  (u.1.val = 0 ∨ u.1.val = 9 ∨ u.2.val = 0 ∨ u.2.val = 9) ∨
    ((3 ≤ u.1.val ∧ u.1.val ≤ 6 ∧ 3 ≤ u.2.val ∧ u.2.val ≤ 6) ∧
      (u.1.val = 3 ∨ u.1.val = 6 ∨ u.2.val = 3 ∨ u.2.val = 6))

/-- Definitional unfolding of `isLargeGridPoi`. -/
lemma isLargeGridPoi_def (u : LargeGridNode) :
    isLargeGridPoi u =
      ((u.1.val = 0 ∨ u.1.val = 9 ∨ u.2.val = 0 ∨ u.2.val = 9) ∨
        ((3 ≤ u.1.val ∧ u.1.val ≤ 6 ∧ 3 ≤ u.2.val ∧ u.2.val ≤ 6) ∧
          (u.1.val = 3 ∨ u.1.val = 6 ∨ u.2.val = 3 ∨ u.2.val = 6))) :=
  rfl

/-- Equivalence decomposing `isLargeGridPoi` into `isLargeGridOuterPoi ∨ isLargeGridInnerPoi`. -/
theorem isLargeGridPoi_iff_outer_or_inner (u : LargeGridNode) :
    isLargeGridPoi u ↔ isLargeGridOuterPoi u ∨ isLargeGridInnerPoi u :=
  Iff.rfl

/-- Decidability of `isLargeGridOuterPoi`. -/
instance instDecidablePredIsLargeGridOuterPoi : DecidablePred isLargeGridOuterPoi :=
  fun u ↦ inferInstanceAs (Decidable (u.1.val = 0 ∨ u.1.val = 9 ∨ u.2.val = 0 ∨ u.2.val = 9))

/-- Decidability of `isLargeGridInnerPoi`. -/
instance instDecidablePredIsLargeGridInnerPoi : DecidablePred isLargeGridInnerPoi :=
  fun u ↦ inferInstanceAs (Decidable
    ((3 ≤ u.1.val ∧ u.1.val ≤ 6 ∧ 3 ≤ u.2.val ∧ u.2.val ≤ 6) ∧
      (u.1.val = 3 ∨ u.1.val = 6 ∨ u.2.val = 3 ∨ u.2.val = 6)))

/-- Decidability of `isLargeGridPoi`. -/
instance instDecidablePredIsLargeGridPoi : DecidablePred isLargeGridPoi :=
  fun u ↦ inferInstanceAs (Decidable
    ((u.1.val = 0 ∨ u.1.val = 9 ∨ u.2.val = 0 ∨ u.2.val = 9) ∨
      ((3 ≤ u.1.val ∧ u.1.val ≤ 6 ∧ 3 ≤ u.2.val ∧ u.2.val ≤ 6) ∧
        (u.1.val = 3 ∨ u.1.val = 6 ∨ u.2.val = 3 ∨ u.2.val = 6))))

/-- The outer POI ring and the inner `{3..6}²` POI ring are disjoint on `LargeGridNode`. -/
theorem not_isLargeGridOuterPoi_and_inner (u : LargeGridNode) :
    ¬ (isLargeGridOuterPoi u ∧ isLargeGridInnerPoi u) := by
  rw [isLargeGridOuterPoi, isLargeGridInnerPoi]
  omega

/-- Finite set of all `48` point-of-interest junctions in the $10 \times 10$ synthetic grid
network. -/
def largeGridPoiFinset : Finset LargeGridNode :=
  Finset.univ.filter isLargeGridPoi

/-- Definitional unfolding of `largeGridPoiFinset`. -/
lemma largeGridPoiFinset_def : largeGridPoiFinset = Finset.univ.filter isLargeGridPoi :=
  rfl

/-- Membership characterization for `largeGridPoiFinset`. -/
@[simp, grind =]
theorem mem_largeGridPoiFinset {u : LargeGridNode} :
    u ∈ largeGridPoiFinset ↔ isLargeGridPoi u := by
  simp [largeGridPoiFinset_def]

/-- Distinct ordered OD pairs between the point-of-interest junctions of the $10 \times 10$
synthetic grid network. -/
def largeGridOdPairs : Finset (LargeGridNode × LargeGridNode) :=
  distinctOdPairs largeGridPoiFinset

/-- Definitional unfolding of `largeGridOdPairs`. -/
lemma largeGridOdPairs_def : largeGridOdPairs = distinctOdPairs largeGridPoiFinset :=
  rfl

/-- The large $10 \times 10$ synthetic grid network has `100` junction nodes. -/
theorem card_largeGridNode : Fintype.card LargeGridNode = 100 := by
  simp [LargeGridNode]

/-- The large $10 \times 10$ synthetic grid network has `360` directed road links. -/
@[simp]
theorem largeGridDigraph_arcCount : largeGridDigraph.arcCount = 360 := by
  rw [largeGridDigraph_def, arcCount_gridNetworkDigraph]

/-- The outer perimeter ring of the $10 \times 10$ grid contains `36` POI junctions, and the inner
`{3..6}²` ring contains `12` POI junctions. -/
theorem card_largeGridOuter_and_inner_poi :
    (Finset.univ.filter isLargeGridOuterPoi).card = 36 ∧
      (Finset.univ.filter isLargeGridInnerPoi).card = 12 :=
  ⟨by decide, by decide⟩

/-- The large $10 \times 10$ synthetic grid network has exactly `48` POI junctions (`36` on the
outer ring plus `12` on the disjoint inner ring). -/
@[simp]
theorem largeGridPoiFinset_card : largeGridPoiFinset.card = 48 := by
  decide

/-- Non-triviality of POI selection on `LargeGridNode`: interior corridor junctions such as `(1, 1)`
and `(4, 4)` are not POIs. -/
theorem exists_not_isLargeGridPoi :
    ∃ u v : LargeGridNode, u ≠ v ∧ ¬ isLargeGridPoi u ∧ ¬ isLargeGridPoi v :=
  ⟨(1, 1), (4, 4), by decide, by decide, by decide⟩

/-- The large $10 \times 10$ synthetic grid network has `2256` distinct ordered OD pairs
($48 \times 47 = 2256$). -/
@[simp]
theorem largeGridOdPairs_card : largeGridOdPairs.card = 2256 := by
  rw [largeGridOdPairs_def, card_distinctOdPairs, largeGridPoiFinset_card]

/-- `largeGridDigraph` is loopless and symmetric, and its underlying undirected road graph is
connected. -/
theorem largeGridDigraph_properties :
    largeGridDigraph.IsLoopless ∧ largeGridDigraph.IsSymmetric ∧
      (Combinatorics.Grid.rectGridGraph 10 10).Connected :=
  ⟨isLoopless_gridNetworkDigraph 10 10, isSymmetric_gridNetworkDigraph 10 10,
    Combinatorics.Grid.connected_rectGridGraph⟩

end SyntheticGridNetworks

end Papers.arxiv_2210_17315

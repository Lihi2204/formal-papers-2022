module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Ren, "Box dimension of the graphs of
   the generalized Weierstrass-type functions", arXiv:2210.12434,
   https://arxiv.org/abs/2210.12434, DOI: https://doi.org/10.3934/dcds.2023068. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12434.MainTheorem

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Topology.Circle.Degree

/-!
# Intended-Domain Witnesses, Coboundary Example, and Errata Verification

This file supplies concrete, non-degenerate witnesses on canonical spaces for Haojie Ren, *Box
dimension of the graphs of the generalized Weierstrass-type functions* (`arXiv:2210.12434`):

1. **Intended-domain non-vacuity (`unitCircleMap`)**: proves that `unitCircleMap` has range equal to
the unit sphere, separates `Metric.ball 0 1` from infinity, has disconnected complement, and
satisfies explicit numerical bounds `cubicThreshold (2 * Real.pi) 1 < 14` and `quadThreshold (2 *
Real.pi) 1 < 26`, yielding concrete cubic-regime (`b = 30`, `lam = 4 / 5`) and quadratic-regime (`b
= 260`, `lam = 1 / 3`) instantiations of the main theorems. 2. **Coboundary obstruction (`c = 1`
impossibility, Section 1 lines 93–94)**: proves that for every `b > 1` and `0 < lam < 1` with `1 < b
* lam ^ 2`, the coboundary curve `φ(x) = unitCircleMap x - lam • unitCircleMap (b * x)` is
`1`-periodic, Lipschitz, and has disconnected complement (via `Circle.degree`), while
`weierstrassType φ lam b = unitCircleMap` has graph box-counting dimension `1 < 2 < 3 + 2 *
Real.logb b lam`. 3. **Proof-display & definition discrepancy witnesses**: - `\label{3.3.1}`
(Section 3, lines 261 and 264): exhibits a concrete instance on `unitCircleMap` (`b = 30`, `lam = 4
/ 5`, `n = 1`) where replacing `(k + 1) / b ^ n` by `(k - 1) / b ^ n` collapses the slice sum to `0`
while the left-hand covering number is at least `30`, alongside the repaired identity. - Definition
(Section 3, lines 246–247): exhibits an instance on `unitCircleMap` (`b = 30`, `lam = 4 / 5`) where
omitting `n` from the denominator `log N(A, L_n^{b,d}) / log b` causes divergence to `atTop`,
alongside the repaired `n * Real.log b` characterization.

## Main declarations

- `Papers.arxiv_2210_12434.range_unitCircleMap_eq_sphere`,
  `Papers.arxiv_2210_12434.separatesBallFromInfty_unitCircleMap`,
  `Papers.arxiv_2210_12434.not_isConnected_compl_range_unitCircleMap`: planar separation of
  `unitCircleMap`.
- `Papers.arxiv_2210_12434.boxDim_graphOnUnitInterval_unitCircleMap`: exact unit-circle graph box
  dimension `1`.
- `Papers.arxiv_2210_12434.cubicThreshold_unitCircleMap_lt`,
  `Papers.arxiv_2210_12434.quadThreshold_unitCircleMap_lt`,
  `Papers.arxiv_2210_12434.boxDim_weierstrassType_unitCircleMap_cubic`,
  `Papers.arxiv_2210_12434.boxDim_weierstrassType_unitCircleMap_quad`: explicit intended-domain
  instantiations.
- `Papers.arxiv_2210_12434.coboundaryCircleCurve`,
  `Papers.arxiv_2210_12434.coboundaryCircleCurve_periodic`,
  `Papers.arxiv_2210_12434.coboundaryCircleCurve_lipschitzWith`,
  `Papers.arxiv_2210_12434.not_isConnected_compl_range_coboundaryCircleCurve`,
  `Papers.arxiv_2210_12434.coboundaryCircleCurve_counterexample_c_eq_one`: full formalization of
  the Section 1 coboundary remark showing `c` cannot be taken equal to `1`.
- `Papers.arxiv_2210_12434.counterexample_eq_3_3_1_unitCircleMap`,
  `Papers.arxiv_2210_12434.counterexample_boxDim_def_missing_n`: compiling counterexamples for
  `\label{3.3.1}` (lines 261 and 264) and the box-dimension denominator (lines 246–247) together
  with the repaired statements.

## Source correspondence

- Section 1, coboundary remark (lines 93–94): `Papers.arxiv_2210_12434.coboundaryCircleCurve`,
  `Papers.arxiv_2210_12434.not_isConnected_compl_range_coboundaryCircleCurve`,
  `Papers.arxiv_2210_12434.coboundaryCircleCurve_counterexample_c_eq_one`.
- Section 1 & Section 3:
  `Papers.arxiv_2210_12434.boxDim_weierstrassType_unitCircleMap_cubic`,
  `Papers.arxiv_2210_12434.boxDim_weierstrassType_unitCircleMap_quad`.
- Section 3 Definition (lines 246–247) and proof display `\label{3.3.1}` (lines 261 and 264):
  `Papers.arxiv_2210_12434.counterexample_boxDim_def_missing_n`,
  `Papers.arxiv_2210_12434.counterexample_eq_3_3_1_unitCircleMap`.

## Formalization Notes

See `README.md#formalization-notes` for the verified compiled-source discrepancies and their
witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2210_12434

open Bornology Complex Metric Set
open scoped ENNReal NNReal Real unitInterval

/-! ### Complex–Euclidean Bridge and Unit-Circle Separation -/

private lemma repr_complex_eq_unitCircleMap (x : ℝ) :
    Complex.orthonormalBasisOneI.repr (Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) =
      unitCircleMap x := by
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply, unitCircleMap_def]
  fin_cases i
  · dsimp only
    rw [Complex.exp_ofReal_mul_I_re]
    simp
  · dsimp only
    rw [Complex.exp_ofReal_mul_I_im]
    simp

private lemma repr_complex_sub_smul_eq (lam : ℝ) (b : ℕ) (x : ℝ) :
    Complex.orthonormalBasisOneI.repr
        (Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) -
          (lam : ℂ) * Complex.exp ((2 * Real.pi * ((b : ℝ) * x) : ℝ) * Complex.I)) =
      unitCircleMap x - lam • unitCircleMap ((b : ℝ) * x) := by
  have hsmul : (lam : ℂ) * Complex.exp ((2 * Real.pi * ((b : ℝ) * x) : ℝ) * Complex.I) =
      lam • Complex.exp ((2 * Real.pi * ((b : ℝ) * x) : ℝ) * Complex.I) := by
    rw [Complex.real_smul]
  rw [hsmul, map_sub, map_smul, repr_complex_eq_unitCircleMap, repr_complex_eq_unitCircleMap]

/-- The range of `unitCircleMap` is the unit sphere in `EuclideanSpace ℝ (Fin 2)`. -/
theorem range_unitCircleMap_eq_sphere :
    Set.range unitCircleMap = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext y
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← repr_complex_eq_unitCircleMap x, LinearIsometryEquiv.norm_map,
      Complex.norm_exp_ofReal_mul_I]
  · intro hy
    let z : ℂ := Complex.orthonormalBasisOneI.repr.symm y
    have hz_norm : ‖z‖ = 1 :=
      (Complex.orthonormalBasisOneI.repr.symm.norm_map y).trans hy
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    have hmul : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
      field_simp [Real.pi_ne_zero]
    have hcexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
      simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
    rw [← repr_complex_eq_unitCircleMap, hmul, hcexp]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply y

/-- `Set.range unitCircleMap` separates `Metric.ball 0 1` from infinity. -/
theorem separatesBallFromInfty_unitCircleMap :
    SeparatesBallFromInfty (Set.range unitCircleMap) 1 := by
  refine ⟨zero_lt_one, fun y hy ↦ ?_⟩
  rw [range_unitCircleMap_eq_sphere, TauCeti.filledHull_sphere (0 : EuclideanSpace ℝ (Fin 2))
    zero_le_one, mem_sdiff, mem_closedBall, mem_sphere]
  rw [mem_ball] at hy
  exact ⟨hy.le, hy.ne⟩

/-- The complement of `Set.range unitCircleMap` in `EuclideanSpace ℝ (Fin 2)` is disconnected. -/
theorem not_isConnected_compl_range_unitCircleMap :
    ¬ IsConnected (Set.range unitCircleMap)ᶜ := by
  intro hconn
  have hcomp : IsBounded (Set.range unitCircleMap) :=
    isBounded_range_of_continuous_periodic lipschitzWith_unitCircleMap.continuous
      unitCircleMap_periodic
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.filledHull (Set.range unitCircleMap) :=
    (separatesBallFromInfty_unitCircleMap.2 (mem_ball_self zero_lt_one)).1
  have hcompl_unb : ¬ IsBounded (Set.range unitCircleMap)ᶜ := fun hb ↦
    (unboundedComponent_eq_compl_filledHull hcomp).2.1
      (hb.subset (compl_subset_compl.mpr TauCeti.subset_filledHull))
  have hcompl_eq : TauCeti.filledHull (Set.range unitCircleMap) = Set.range unitCircleMap :=
    TauCeti.filledHull_eq_self hconn.isPreconnected hcompl_unb
  rw [hcompl_eq] at hmem
  exact (separatesBallFromInfty_unitCircleMap.2 (mem_ball_self zero_lt_one)).2 hmem

/-! ### Exact Box-Counting Dimension of the Unit-Circle Graph -/

/-- The graph `Metric.graphOnUnitInterval unitCircleMap` in `ℝ³` has lower and upper box-counting
dimension equal to `1`. -/
theorem boxDim_graphOnUnitInterval_unitCircleMap :
    Metric.lowerBoxDim (Metric.graphOnUnitInterval unitCircleMap) = 1 ∧
      Metric.upperBoxDim (Metric.graphOnUnitInterval unitCircleMap) = 1 := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.cons s (unitCircleMap s))
  let K₂ : ℝ≥0 := Real.toNNReal (1 + 2 * Real.pi)
  have hg_bi : BiLipschitzWith 1 K₂ g := by
    refine biLipschitzWith_iff_dist.mpr fun x y ↦ ⟨?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]
      have hcoord := PiLp.dist_apply_le (g x) (g y) 0
      simpa [g] using hcoord
    · have h1 : dist (g x) (g y) ≤ dist x y + dist (unitCircleMap x) (unitCircleMap y) := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        have hx0 : dist ((g x) 0) ((g y) 0) ^ 2 = dist x y ^ 2 := rfl
        have h12 : dist ((g x) 1) ((g y) 1) ^ 2 + dist ((g x) 2) ((g y) 2) ^ 2 =
            dist (unitCircleMap x) (unitCircleMap y) ^ 2 := by
          rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Fin.sum_univ_two]
          rfl
        have hsum : dist ((g x) 0) ((g y) 0) ^ 2 +
            dist ((g x) 1) ((g y) 1) ^ 2 + dist ((g x) 2) ((g y) 2) ^ 2 ≤
            (dist x y + dist (unitCircleMap x) (unitCircleMap y)) ^ 2 := by
          rw [add_assoc, hx0, h12]; nlinarith [dist_nonneg (x := x) (y := y),
            dist_nonneg (x := unitCircleMap x) (y := unitCircleMap y)]
        exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg))
      have hlip := lipschitzWith_unitCircleMap.dist_le_mul x y
      rw [Real.coe_toNNReal _ (by positivity)] at hlip
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith
  have hg_img : g '' Set.Ico (0 : ℝ) 1 = Metric.graphOnUnitInterval unitCircleMap := rfl
  have hclo : closure (Set.Ico (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := closure_Ico zero_lt_one.ne
  have hlow : Metric.lowerBoxDim (Metric.graphOnUnitInterval unitCircleMap) = 1 := by
    rw [← hg_img, (hg_bi.biLipschitzOnWith (s := Set.Ico (0 : ℝ) 1)).lowerBoxDim_image,
      ← Metric.lowerBoxDim_closure, hclo, Metric.lowerBoxDim_Icc_zero_one]
  have hup : Metric.upperBoxDim (Metric.graphOnUnitInterval unitCircleMap) = 1 := by
    rw [← hg_img, (hg_bi.biLipschitzOnWith (s := Set.Ico (0 : ℝ) 1)).upperBoxDim_image,
      ← Metric.upperBoxDim_closure, hclo, Metric.upperBoxDim_Icc_zero_one]
  exact ⟨hlow, hup⟩

/-! ### Explicit Numerical Threshold Bounds and Intended-Domain Witnesses -/

private lemma threshold_lt_of_bound {a q M : ℝ} (hq : 0 < q) (hM : 1 < M)
    (hlt : q * (a + 1 / (M - 1)) < M) :
    1 + ((a * q - 1) + Real.sqrt ((a * q - 1) ^ 2 + 4 * q)) / 2 < M := by
  set t : ℝ := M - 1
  have ht : 0 < t := sub_pos.mpr hM
  have haq_lt : a * q < 1 + t := by
    have h1 : q * (a + 1 / t) = a * q + q / t := by ring
    have hq_div : 0 < q / t := div_pos hq ht
    linarith
  have h2t_pos : 0 < 2 * t - (a * q - 1) := by linarith
  have hquad : 0 < t ^ 2 - (a * q - 1) * t - q := by
    have hmul : q * (a * t + 1) < (1 + t) * t := by
      have := mul_lt_mul_of_pos_right hlt ht
      field_simp [ht.ne'] at this
      linarith
    nlinarith
  have hsq_lt : (a * q - 1) ^ 2 + 4 * q < (2 * t - (a * q - 1)) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt ((a * q - 1) ^ 2 + 4 * q) < 2 * t - (a * q - 1) :=
    (Real.sqrt_lt' h2t_pos).mpr hsq_lt
  linarith

/-- Explicit numerical bound `cubicThreshold (2 * Real.pi) 1 < 14`. -/
theorem cubicThreshold_unitCircleMap_lt : cubicThreshold (2 * Real.pi) 1 < 14 := by
  rw [cubicThreshold_def]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hq : 0 < 2 * Real.pi / 1 := by positivity
  have hlt : (2 * Real.pi / 1) * (2 + 1 / ((14 : ℝ) - 1)) < 14 := by nlinarith
  simpa only [show 2 * (2 * Real.pi) / 1 = 2 * (2 * Real.pi / 1) by ring,
    show 4 * (2 * Real.pi) / 1 = 4 * (2 * Real.pi / 1) by ring] using
    threshold_lt_of_bound hq (by norm_num) hlt

/-- Explicit numerical bound `quadThreshold (2 * Real.pi) 1 < 26`. -/
theorem quadThreshold_unitCircleMap_lt : quadThreshold (2 * Real.pi) 1 < 26 := by
  rw [quadThreshold_def]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hq : 0 < 2 * Real.pi / 1 := by positivity
  have hlt : (2 * Real.pi / 1) * (4 + 1 / ((26 : ℝ) - 1)) < 26 := by nlinarith
  simpa only [show 4 * (2 * Real.pi) / 1 = 4 * (2 * Real.pi / 1) by ring] using
    threshold_lt_of_bound hq (by norm_num) hlt

/-- Concrete intended-domain cubic-regime witness for `unitCircleMap` (`b = 30`, `lam = 4 / 5`),
demonstrating that all hypotheses of `boxDim_weierstrassType_of_cubicThreshold_lt` are jointly
inhabited on a genuine planar curve. -/
theorem boxDim_weierstrassType_unitCircleMap_cubic :
    let W := weierstrassType unitCircleMap (4 / 5 : ℝ) (30 : ℕ)
    Metric.lowerBoxDim (Metric.graphOnUnitInterval W) =
        ENNReal.ofReal (3 + 2 * Real.logb (30 : ℝ) (4 / 5 : ℝ)) ∧
      Metric.upperBoxDim (Metric.graphOnUnitInterval W) =
        ENNReal.ofReal (3 + 2 * Real.logb (30 : ℝ) (4 / 5 : ℝ)) := by
  have hc : cubicThreshold ((Real.toNNReal (2 * Real.pi) : ℝ)) 1 <
      (30 : ℕ) * (4 / 5 : ℝ) ^ 3 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact cubicThreshold_unitCircleMap_lt.trans (by norm_num)
  exact boxDim_weierstrassType_of_cubicThreshold_lt lipschitzWith_unitCircleMap
    unitCircleMap_periodic separatesBallFromInfty_unitCircleMap (by norm_num) (by norm_num)
    (by norm_num) hc

/-- Concrete intended-domain quadratic-regime witness for `unitCircleMap` (`b = 260`,
`lam = 1 / 3`), demonstrating that all hypotheses of `boxDim_weierstrassType_of_quadThreshold_lt`
(`0 < lam < 1 / 2`) are jointly inhabited on a genuine planar curve. -/
theorem boxDim_weierstrassType_unitCircleMap_quad :
    let W := weierstrassType unitCircleMap (1 / 3 : ℝ) (260 : ℕ)
    Metric.lowerBoxDim (Metric.graphOnUnitInterval W) =
        ENNReal.ofReal (3 + 2 * Real.logb (260 : ℝ) (1 / 3 : ℝ)) ∧
      Metric.upperBoxDim (Metric.graphOnUnitInterval W) =
        ENNReal.ofReal (3 + 2 * Real.logb (260 : ℝ) (1 / 3 : ℝ)) := by
  have hc : quadThreshold ((Real.toNNReal (2 * Real.pi) : ℝ)) 1 <
      (260 : ℕ) * (1 / 3 : ℝ) ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact quadThreshold_unitCircleMap_lt.trans (by norm_num)
  exact boxDim_weierstrassType_of_quadThreshold_lt separatesBallFromInfty_unitCircleMap
    lipschitzWith_unitCircleMap unitCircleMap_periodic (by norm_num) (by norm_num) (by norm_num) hc

/-! ### Coboundary Curve and Impossibility of `c = 1` (Section 1, lines 93–94) -/

/-- The coboundary curve `φ(x) = unitCircleMap x - lam • unitCircleMap (b * x)` exhibiting the
`c = 1` lower-threshold obstruction. -/
noncomputable def coboundaryCircleCurve (lam : ℝ) (b : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitCircleMap x - lam • unitCircleMap ((b : ℝ) * x)

/-- Definitional unfolding of `coboundaryCircleCurve`. -/
theorem coboundaryCircleCurve_def (lam : ℝ) (b : ℕ) (x : ℝ) :
    coboundaryCircleCurve lam b x = unitCircleMap x - lam • unitCircleMap ((b : ℝ) * x) :=
  rfl

/-- `coboundaryCircleCurve lam b` is `1`-periodic. -/
theorem coboundaryCircleCurve_periodic (lam : ℝ) (b : ℕ) :
    Function.Periodic (coboundaryCircleCurve lam b) 1 := fun x ↦ by
  simp only [coboundaryCircleCurve_def, unitCircleMap_periodic x, mul_add, mul_one]
  have hb_arg : (b : ℝ) * x + (b : ℝ) = (b : ℝ) * x + (b : ℕ) * (1 : ℝ) := by ring
  rw [hb_arg, unitCircleMap_periodic.nat_mul b]

/-- `coboundaryCircleCurve lam b` is Lipschitz continuous. -/
theorem coboundaryCircleCurve_lipschitzWith (lam : ℝ) (b : ℕ) :
    LipschitzWith (Real.toNNReal (2 * Real.pi) * (1 + Real.toNNReal |lam| * b))
      (coboundaryCircleCurve lam b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := lipschitzWith_unitCircleMap.dist_le_mul x y
  have h2 := lipschitzWith_unitCircleMap.dist_le_mul ((b : ℝ) * x) ((b : ℝ) * y)
  have hdist_mul : dist ((b : ℝ) * x) ((b : ℝ) * y) = (b : ℝ) * dist x y := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg b), ← Real.dist_eq]
  rw [hdist_mul] at h2
  have htri : dist (coboundaryCircleCurve lam b x) (coboundaryCircleCurve lam b y) ≤
      dist (unitCircleMap x) (unitCircleMap y) +
        |lam| * dist (unitCircleMap ((b : ℝ) * x)) (unitCircleMap ((b : ℝ) * y)) := by
    rw [dist_eq_norm, coboundaryCircleCurve_def, coboundaryCircleCurve_def]
    have hsplit : (unitCircleMap x - lam • unitCircleMap ((b : ℝ) * x)) -
        (unitCircleMap y - lam • unitCircleMap ((b : ℝ) * y)) =
        (unitCircleMap x - unitCircleMap y) -
          lam • (unitCircleMap ((b : ℝ) * x) - unitCircleMap ((b : ℝ) * y)) := by
      rw [smul_sub]; abel
    rw [hsplit]
    calc ‖(unitCircleMap x - unitCircleMap y) -
            lam • (unitCircleMap ((b : ℝ) * x) - unitCircleMap ((b : ℝ) * y))‖
        ≤ ‖unitCircleMap x - unitCircleMap y‖ +
            ‖lam • (unitCircleMap ((b : ℝ) * x) - unitCircleMap ((b : ℝ) * y))‖ :=
          norm_sub_le _ _
      _ = dist (unitCircleMap x) (unitCircleMap y) +
            |lam| * dist (unitCircleMap ((b : ℝ) * x)) (unitCircleMap ((b : ℝ) * y)) := by
          rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm]
  have hmul : |lam| * dist (unitCircleMap ((b : ℝ) * x)) (unitCircleMap ((b : ℝ) * y)) ≤
      |lam| * ((Real.toNNReal (2 * Real.pi) : ℝ) * ((b : ℝ) * dist x y)) :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg lam)
  rw [Real.coe_toNNReal _ (by positivity)] at h1 hmul
  push_cast
  rw [Real.coe_toNNReal _ (abs_nonneg lam), Real.coe_toNNReal _ (by positivity)]
  nlinarith

/-- For every `0 ≤ lam < 1` and `b : ℕ`, the complement of the range of
`coboundaryCircleCurve lam b` in `EuclideanSpace ℝ (Fin 2)` is disconnected. -/
theorem not_isConnected_compl_range_coboundaryCircleCurve {lam : ℝ} {b : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ¬ IsConnected (Set.range (coboundaryCircleCurve lam b))ᶜ := by
  intro hconn
  let w : ℝ → ℂ := fun x ↦ Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
  let z : ℝ → ℂ := fun x ↦ w x - (lam : ℂ) * w ((b : ℝ) * x)
  have hw_cont : Continuous w := by fun_prop
  have hz_cont : Continuous z := by fun_prop
  have hz_per : z 1 = z 0 := by
    have h1 : Complex.exp ((2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I) = 1 := by
      simp [Complex.exp_two_pi_mul_I]
    have hb1 : Complex.exp ((2 * Real.pi * ((b : ℝ) * (1 : ℝ)) : ℝ) * Complex.I) = 1 := by
      have heq : ((2 * Real.pi * ((b : ℝ) * (1 : ℝ)) : ℝ) * Complex.I) =
          (b : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp only [z, w, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, h1, hb1]
  have hz_norm_sub : ∀ t : ℝ, ‖z t - w t‖ < ‖w t‖ := fun t ↦ by
    have hw_norm : ‖w t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hsub : z t - w t = -((lam : ℂ) * w ((b : ℝ) * t)) := by simp [z]
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0,
      Complex.norm_exp_ofReal_mul_I, mul_one, hw_norm]
    exact hlam1
  have hz_norm_le : ∀ t : ℝ, ‖z t‖ ≤ 1 + lam := fun t ↦ by
    calc ‖z t‖ ≤ ‖w t‖ + ‖(lam : ℂ) * w ((b : ℝ) * t)‖ := norm_sub_le _ _
      _ = 1 + lam := by
          rw [Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0,
            Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_norm_ge : ∀ t : ℝ, 1 - lam ≤ ‖z t‖ := fun t ↦ by
    have htri := norm_add_le (z t) (w t - z t)
    have hsub : ‖w t - z t‖ = lam := by
      rw [norm_sub_rev]
      have hsub' : z t - w t = -((lam : ℂ) * w ((b : ℝ) * t)) := by simp [z]
      rw [hsub', norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [add_sub_cancel, Complex.norm_exp_ofReal_mul_I, hsub] at htri
    linarith
  have hcompl_eq : (Set.range z)ᶜ =
      Complex.orthonormalBasisOneI.repr ⁻¹' (Set.range (coboundaryCircleCurve lam b))ᶜ := by
    ext p
    simp only [mem_compl_iff, mem_preimage, mem_range, coboundaryCircleCurve_def,
      ← repr_complex_sub_smul_eq]
    constructor <;> intro h ⟨x, hx⟩ <;> apply h
    · exact ⟨x, Complex.orthonormalBasisOneI.repr.injective hx⟩
    · exact ⟨x, congrArg Complex.orthonormalBasisOneI.repr hx⟩
  have hconn_z : IsConnected (Set.range z)ᶜ := by
    rw [hcompl_eq]
    exact Complex.orthonormalBasisOneI.repr.toHomeomorph.isConnected_preimage.mpr hconn
  have hrange_z_eq : Set.range z = z '' Set.Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨x, rfl⟩
    have hper_euc : Function.Periodic (coboundaryCircleCurve lam b) 1 :=
      coboundaryCircleCurve_periodic lam b
    obtain ⟨y, hy, hyx⟩ := hper_euc.exists_mem_Ico₀ zero_lt_one x
    refine ⟨y, Ico_subset_Icc_self hy, Complex.orthonormalBasisOneI.repr.injective ?_⟩
    dsimp only [z, w]
    rw [repr_complex_sub_smul_eq, repr_complex_sub_smul_eq,
      ← coboundaryCircleCurve_def, ← coboundaryCircleCurve_def, hyx]
  have hopen_z : IsOpen (Set.range z)ᶜ := by
    rw [hrange_z_eq]
    exact (isCompact_Icc.image hz_cont).isClosed.isOpen_compl
  have hpath_z : IsPathConnected (Set.range z)ᶜ :=
    hopen_z.isConnected_iff_isPathConnected.mp hconn_z
  have h0_mem : (0 : ℂ) ∈ (Set.range z)ᶜ := by
    rintro ⟨t, ht⟩
    have hge := hz_norm_ge t
    rw [ht, norm_zero] at hge
    linarith
  have h2_mem : (2 : ℂ) ∈ (Set.range z)ᶜ := by
    rintro ⟨t, ht⟩
    have hle := hz_norm_le t
    rw [ht, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg zero_le_two] at hle
    linarith
  obtain ⟨γ, hγ⟩ := hpath_z.joinedIn (0 : ℂ) h0_mem (2 : ℂ) h2_mem
  have hne : ∀ p : I × I, z (p.2 : ℝ) - γ p.1 ≠ 0 := fun p hzero ↦
    hγ p.1 ⟨(p.2 : ℝ), sub_eq_zero.mp hzero⟩
  have hnorm_pos : ∀ p : I × I, 0 < ‖z (p.2 : ℝ) - γ p.1‖ := fun p ↦
    norm_pos_iff.mpr (hne p)
  let F : C(I × I, Circle) :=
    { toFun p := ⟨(z (p.2 : ℝ) - γ p.1) / ‖z (p.2 : ℝ) - γ p.1‖,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (hnorm_pos p).ne'])⟩
      continuous_toFun := Continuous.subtype_mk
        (((hz_cont.comp (continuous_subtype_val.comp continuous_snd)).sub
          (γ.continuous.comp continuous_fst)).div
            (Complex.continuous_ofReal.comp
              (((hz_cont.comp (continuous_subtype_val.comp continuous_snd)).sub
                (γ.continuous.comp continuous_fst)).norm))
            fun p ↦ Complex.ofReal_ne_zero.mpr (hnorm_pos p).ne') _ }
  have hF01 : ∀ s : I, F (s, 0) = F (s, 1) := fun s ↦ by
    apply Circle.ext
    change ((z (0 : ℝ) - γ s) / ‖z (0 : ℝ) - γ s‖ : ℂ) =
      (z (1 : ℝ) - γ s) / ‖z (1 : ℝ) - γ s‖
    rw [hz_per]
  let loop0 : Path (F (0, 0)) (F (0, 0)) :=
    { toFun t := F (0, t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (hF01 0).symm }
  let loop1 : Path (F (1, 0)) (F (1, 0)) :=
    { toFun t := F (1, t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (hF01 1).symm }
  have hdeg_eq : Circle.degree loop0 = Circle.degree loop1 :=
    Circle.degree_eq_of_homotopy loop0 loop1 F (fun _ ↦ rfl) (fun _ ↦ rfl) hF01
  have hdeg0 : Circle.degree loop0 = 1 := by
    have hloop_eq := Circle.degree_eq_of_norm_sub_lt loop0 Circle.expLoop
      (z := fun t : I ↦ z (t : ℝ)) (w := fun t : I ↦ w (t : ℝ))
      (fun t ↦ by
        change ((z (t : ℝ) - γ 0) / ‖z (t : ℝ) - γ 0‖ : ℂ) = z (t : ℝ) / ‖z (t : ℝ)‖
        rw [γ.source, sub_zero])
      (fun t ↦ by
        rw [Circle.expLoop_apply, Circle.coe_exp]
        have hw1 : ‖w (t : ℝ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        rw [hw1, Complex.ofReal_one, div_one])
      (fun t ↦ hz_norm_sub (t : ℝ))
    rwa [Circle.degree_expLoop] at hloop_eq
  have hdeg1 : Circle.degree loop1 = 0 := by
    refine Circle.degree_eq_zero_of_forall_ne loop1 (c := 1) fun t h1 ↦ ?_
    have hre : (loop1 t : ℂ).re < 0 := by
      have hden_pos : 0 < ‖z (t : ℝ) - γ 1‖ := hnorm_pos (1, t)
      have hnum_re : (z (t : ℝ) - γ 1).re < 0 := by
        rw [γ.target, Complex.sub_re, show (2 : ℂ).re = 2 by norm_num]
        have hle_norm : (z (t : ℝ)).re ≤ ‖z (t : ℝ)‖ := Complex.re_le_norm _
        linarith [hz_norm_le (t : ℝ)]
      have hdiv : ((z (t : ℝ) - γ 1) / (‖z (t : ℝ) - γ 1‖ : ℂ)).re =
          (z (t : ℝ) - γ 1).re / ‖z (t : ℝ) - γ 1‖ := by
        rw [Complex.div_ofReal_re]
      change ((z (t : ℝ) - γ 1) / (‖z (t : ℝ) - γ 1‖ : ℂ)).re < 0
      rw [hdiv]
      exact div_neg_of_neg_of_pos hnum_re hden_pos
    have hre1 : (loop1 t : ℂ).re = 1 := by rw [h1]; simp
    linarith
  omega

/-- Full verification of the coboundary obstruction showing `c` cannot be taken equal to `1`: for
every `b > 1` and `0 < lam < 1` with `1 < b * lam ^ 2`, `coboundaryCircleCurve lam b` is
`1`-periodic, Lipschitz, and has disconnected complement, yet the box-counting dimension of the
graph of `weierstrassType (coboundaryCircleCurve lam b) lam b` is `1`, strictly smaller than
`3 + 2 * Real.logb b lam`. -/
theorem coboundaryCircleCurve_counterexample_c_eq_one {b : ℕ} {lam : ℝ}
    (hb : 1 < b) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hblam2 : 1 < (b : ℝ) * lam ^ 2) :
    Function.Periodic (coboundaryCircleCurve lam b) 1 ∧
      (∃ L : ℝ≥0, LipschitzWith L (coboundaryCircleCurve lam b)) ∧
      ¬ IsConnected (Set.range (coboundaryCircleCurve lam b))ᶜ ∧
      Metric.lowerBoxDim
          (Metric.graphOnUnitInterval
            (weierstrassType (coboundaryCircleCurve lam b) lam (b : ℝ))) = 1 ∧
      Metric.upperBoxDim
          (Metric.graphOnUnitInterval
            (weierstrassType (coboundaryCircleCurve lam b) lam (b : ℝ))) = 1 ∧
      (2 : ℝ≥0∞) < ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  have hW_eq : weierstrassType (coboundaryCircleCurve lam b) lam (b : ℝ) = unitCircleMap := by
    rw [show coboundaryCircleCurve lam b =
      fun x ↦ unitCircleMap x - lam • unitCircleMap ((b : ℝ) * x) from
      funext (coboundaryCircleCurve_def lam b)]
    exact weierstrassType_unitCircleMap_coboundary (b := b) (by rwa [abs_of_pos hlam0])
  have hdim := boxDim_graphOnUnitInterval_unitCircleMap
  rw [← hW_eq] at hdim
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlog_pos : 0 < Real.log ((b : ℝ) * lam ^ 2) := Real.log_pos hblam2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_pos
  have hgt_two : 2 < 3 + 2 * Real.logb (b : ℝ) lam := by
    rw [Real.logb, ← mul_div_assoc]
    have hdiv : -1 < 2 * Real.log lam / Real.log (b : ℝ) := by
      rw [lt_div_iff₀ hlogb]; push_cast at hlog_pos; linarith
    linarith
  refine ⟨coboundaryCircleCurve_periodic lam b,
    ⟨_, coboundaryCircleCurve_lipschitzWith lam b⟩,
    not_isConnected_compl_range_coboundaryCircleCurve hlam0.le hlam1,
    hdim.1, hdim.2, ?_⟩
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hgt_two

/-! ### Proof-Display Discrepancy Witness for `\label{3.3.1}` (Section 3, lines 261 and 264) -/

/-- Compiling witness for the typographical interval-endpoint discrepancy replacing
`(k + 1) / b ^ n` by `(k - 1) / b ^ n`: for `φ = unitCircleMap`, `b = 30`, `lam = 4 / 5`, `n = 1`
(which satisfies all cubic-regime hypotheses), every interval `[k / 30, (k - 1) / 30)` is empty so
the literal right-hand sum vanishes, whereas the left-hand covering number is at least `30` and
equals the repaired sum with `(k + 1) / b ^ n`. -/
theorem counterexample_eq_3_3_1_unitCircleMap :
    let W := weierstrassType unitCircleMap (4 / 5 : ℝ) (30 : ℕ)
    (∑ k ∈ Finset.range (30 ^ 1),
      Metric.adicCubeCoveringNumber 30 1
        (W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) - 1) / (30 : ℝ) ^ 1))) = 0 ∧
      30 ≤ Metric.adicCubeCoveringNumber 30 1 (Metric.graphOnUnitInterval W) ∧
      Metric.adicCubeCoveringNumber 30 1 (Metric.graphOnUnitInterval W) =
        ∑ k ∈ Finset.range (30 ^ 1),
          Metric.adicCubeCoveringNumber 30 1
            (W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) + 1) / (30 : ℝ) ^ 1)) := by
  intro W
  have hzero : ∀ k ∈ Finset.range (30 ^ 1),
      Metric.adicCubeCoveringNumber 30 1
        (W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) - 1) / (30 : ℝ) ^ 1)) = 0 := by
    intro k _
    have hempty : Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) - 1) / (30 : ℝ) ^ 1) = ∅ := by
      ext s
      simp only [Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hs
      have : (((k : ℝ) - 1) / (30 : ℝ) ^ 1) < (k : ℝ) / (30 : ℝ) ^ 1 := by
        rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith
      linarith
    rw [hempty, Set.image_empty, Metric.adicCubeCoveringNumber_def, Metric.adicCubeCoverSet_def]
    simp
  have hW_bdd : Bornology.IsBounded (W '' Set.Ico (0 : ℝ) 1) :=
    (isBounded_range_weierstrassType (b := 30) lipschitzWith_unitCircleMap.continuous
      unitCircleMap_periodic (by norm_num)).subset (Set.image_subset_range _ _)
  have hrepaired : Metric.adicCubeCoveringNumber 30 1 (Metric.graphOnUnitInterval W) =
      ∑ k ∈ Finset.range (30 ^ 1),
        Metric.adicCubeCoveringNumber 30 1
          (W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) + 1) / (30 : ℝ) ^ 1)) :=
    Metric.adicCubeCoveringNumber_graphOnUnitInterval (by norm_num) hW_bdd
  have hge30 : 30 ≤ Metric.adicCubeCoveringNumber 30 1 (Metric.graphOnUnitInterval W) := by
    rw [hrepaired]
    have hterm : ∀ k ∈ Finset.range (30 ^ 1),
        1 ≤ Metric.adicCubeCoveringNumber 30 1
          (W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) + 1) / (30 : ℝ) ^ 1)) := by
      intro k hk
      have hk_mem : (k : ℝ) / (30 : ℝ) ^ 1 ∈
          Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) + 1) / (30 : ℝ) ^ 1) :=
        ⟨le_rfl, by rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith⟩
      let pt := W ((k : ℝ) / (30 : ℝ) ^ 1)
      have hpt_sub : ({pt} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ 1) (((k : ℝ) + 1) / (30 : ℝ) ^ 1) := by
        rintro _ rfl
        exact ⟨_, hk_mem, rfl⟩
      have hmono := Metric.adicCubeCoveringNumber_mono (d := 2) (b := 30) (n := 1) (by norm_num)
        (hW_bdd.subset (Set.image_mono (fun s hs ↦ by
          have hk30 : k < 30 := by simpa using Finset.mem_range.mp hk
          have hk1 : (k : ℝ) + 1 ≤ 30 := by exact_mod_cast hk30
          exact ⟨le_trans (by positivity) hs.1, hs.2.trans_le ((div_le_one (by norm_num)).mpr
            (by simpa using hk1))⟩))) hpt_sub
      have hpos : 0 < Metric.adicCubeCoveringNumber 30 1
          ({pt} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [Metric.adicCubeCoveringNumber_def]
        have hfin : (Metric.adicCubeCoverSet 30 1
            ({pt} : Set (EuclideanSpace ℝ (Fin 2)))).Finite :=
          Metric.adicCubeCoverSet_finite 1 (by norm_num) isBounded_singleton
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by
          rw [Metric.iUnion_adicCube (d := 2) (b := 30) (n := 1) (by norm_num)]
          exact Set.mem_univ pt)
        exact (Set.ncard_pos hfin).mpr ⟨j, pt, hj, rfl⟩
      exact hpos.trans_le hmono
    calc 30 = ∑ _k ∈ Finset.range (30 ^ 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  exact ⟨Finset.sum_eq_zero hzero, hge30, hrepaired⟩

/-- Compiling witness for the missing `n` factor in the denominator of the box-dimension display
`log N(A, L_n^{b,d}) / log b`: for `W = weierstrassType unitCircleMap (4 / 5) 30` (which satisfies
all hypotheses of the main box-dimension theorems), `30 ^ n ≤ Metric.adicCubeCoveringNumber 30 n
(Metric.graphOnUnitInterval W)` for every `n`, so omitting `n` from the denominator sends the
ratio to `∞`, whereas with `n * Real.log 30` in the denominator the `liminf` equals
`ENNReal.ofReal (3 + 2 * Real.logb 30 (4 / 5))`. -/
theorem counterexample_boxDim_def_missing_n :
    let W := weierstrassType unitCircleMap (4 / 5 : ℝ) (30 : ℕ)
    Filter.Tendsto
        (fun n : ℕ ↦
          Real.log (Metric.adicCubeCoveringNumber 30 n (Metric.graphOnUnitInterval W) : ℝ) /
            Real.log 30)
        Filter.atTop Filter.atTop ∧
      Metric.lowerBoxDim (Metric.graphOnUnitInterval W) =
        Filter.liminf
          (fun n : ℕ ↦
            ENNReal.ofReal
              (Real.log (Metric.adicCubeCoveringNumber 30 n (Metric.graphOnUnitInterval W) : ℝ) /
                ((n : ℝ) * Real.log 30)))
          Filter.atTop ∧
      Metric.lowerBoxDim (Metric.graphOnUnitInterval W) =
        ENNReal.ofReal (3 + 2 * Real.logb (30 : ℝ) (4 / 5 : ℝ)) := by
  intro W
  have hW_bdd : Bornology.IsBounded (W '' Set.Ico (0 : ℝ) 1) :=
    (isBounded_range_weierstrassType (b := 30) lipschitzWith_unitCircleMap.continuous
      unitCircleMap_periodic (by norm_num)).subset (Set.image_subset_range _ _)
  have hG_bdd : Bornology.IsBounded (Metric.graphOnUnitInterval W) :=
    Metric.isBounded_graphOnUnitInterval hW_bdd
  have hge_pow : ∀ n : ℕ, 30 ^ n ≤ Metric.adicCubeCoveringNumber 30 n
      (Metric.graphOnUnitInterval W) := fun n ↦ by
    rw [Metric.adicCubeCoveringNumber_graphOnUnitInterval (by norm_num) hW_bdd]
    have hterm : ∀ k ∈ Finset.range (30 ^ n),
        1 ≤ Metric.adicCubeCoveringNumber 30 n
          (W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ n) (((k : ℝ) + 1) / (30 : ℝ) ^ n)) := fun k _ ↦ by
      have h30n_pos : (0 : ℝ) < (30 : ℝ) ^ n := by positivity
      have hk_mem : (k : ℝ) / (30 : ℝ) ^ n ∈
          Set.Ico ((k : ℝ) / (30 : ℝ) ^ n) (((k : ℝ) + 1) / (30 : ℝ) ^ n) :=
        ⟨le_rfl, by rw [div_lt_div_iff_of_pos_right h30n_pos]; linarith⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by
        rw [Metric.iUnion_adicCube (d := 2) (b := 30) (n := n) (by norm_num)]
        exact Set.mem_univ (W ((k : ℝ) / (30 : ℝ) ^ n)))
      have hfin : (Metric.adicCubeCoverSet 30 n
          (W '' Set.Ico ((k : ℝ) / (30 : ℝ) ^ n) (((k : ℝ) + 1) / (30 : ℝ) ^ n))).Finite :=
        Metric.adicCubeCoverSet_finite n (by norm_num)
          ((isBounded_range_weierstrassType (b := 30) lipschitzWith_unitCircleMap.continuous
            unitCircleMap_periodic (by norm_num)).subset (Set.image_subset_range _ _))
      exact (Set.ncard_pos hfin).mpr ⟨j, W ((k : ℝ) / (30 : ℝ) ^ n), hj, _, hk_mem, rfl⟩
    calc 30 ^ n = ∑ _k ∈ Finset.range (30 ^ n), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hge_nat : ∀ n : ℕ,
      (n : ℝ) ≤ Real.log (Metric.adicCubeCoveringNumber 30 n (Metric.graphOnUnitInterval W) : ℝ) /
        Real.log 30 := fun n ↦ by
    have hlog30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
    have hle : (30 : ℝ) ^ n ≤
        (Metric.adicCubeCoveringNumber 30 n (Metric.graphOnUnitInterval W) : ℝ) := by
      exact_mod_cast hge_pow n
    rw [le_div_iff₀ hlog30, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hle
  refine ⟨Filter.tendsto_atTop_mono hge_nat tendsto_natCast_atTop_atTop, ?_,
    boxDim_weierstrassType_unitCircleMap_cubic.1⟩
  simpa only [Nat.cast_ofNat] using
    Metric.lowerBoxDim_eq_liminf_adicCube (d := 3) (b := 30) (by norm_num) (by norm_num) hG_bdd

end Papers.arxiv_2210_12434

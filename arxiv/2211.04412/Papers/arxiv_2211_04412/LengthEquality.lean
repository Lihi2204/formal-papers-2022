module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Ascher, Armin Schikorra,
   "Carnot-Caratheodory and Koranyi-Geodesics in the Heisenberg Group", arXiv:2211.04412v1,
   https://arxiv.org/abs/2211.04412v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04412.HorizontalCurves
public import Papers.arxiv_2211_04412.SpiralGeodesics

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Equality of Korányi and Carnot–Carathéodory Curve Lengths and Non-Length-Space Structure

This module formalizes Section 5 (together with Theorem 1.2, Example 1.3, and the non-length-space
conclusions of Section 1) of Josh Ascher and Armin Schikorra,
*"Carnot-Carathéodory and Korányi-Geodesics in the Heisenberg Group"*, `arXiv:2211.04412v1`,
under standard Lean axioms.

Although the Korányi gauge metric $d_K$ and the Carnot–Carathéodory metric $d_{cc}$ on the first
Heisenberg group $\mathbb{H}_1 \cong \mathbb{R}^3$ do not coincide globally, we prove that for
every twice continuously differentiable horizontal curve $\gamma : [0, 1] \to \mathbb{R}^3$, the
metric variational length $\mathcal{L}_K(\gamma)$ induced by $d_K$ is finite and equals the
Carnot–Carathéodory horizontal length
$$\mathcal{L}_{cc}(\gamma) =
  \int_0^1 \sqrt{|\dot{\gamma}^1(t)|^2 + |\dot{\gamma}^2(t)|^2} \, dt.$$
Combining this identity with the global lower bound $d_{cc}(p, q) \le \mathcal{L}_K(\gamma)$ on
continuous curves from `SpiralGeodesics`, we evaluate the exact Korányi length of horizontal
circular spiral geodesics along vertical fibers, verify that they are shortest curves in
$(\mathbb{R}^3, d_K)$, analyze the coordinate-scaling discrepancy in the introductory spiral
example alongside both horizontal repairs, and prove that $(\mathbb{R}^3, d_K)$ is not a length
space.

## Main declarations

* `Papers.arxiv_2211_04412.koranyiDist_le_integral_ccSpeed`: subinterval chord bound
  $d_K(\gamma(b), \gamma(a)) \le \int_a^b \sqrt{|\dot{\gamma}^1|^2 + |\dot{\gamma}^2|^2}$ for
  twice continuously differentiable horizontal curves on $[0, 1]$.
* `Papers.arxiv_2211_04412.koranyiLength_eq_ccLength`,
  `Papers.arxiv_2211_04412.koranyiELength_eq_ccELength`, and
  `Papers.arxiv_2211_04412.koranyiELength_lt_top_and_eq_ccELength`: equality of Korányi and
  Carnot–Carathéodory curve lengths $\mathcal{L}_K(\gamma) = \mathcal{L}_{cc}(\gamma) < \infty$
  for $C^2$ horizontal curves.
* `Papers.arxiv_2211_04412.koranyiLength_horizStepLine`,
  `Papers.arxiv_2211_04412.isShortestCurveOn_horizStepLine`, and
  `Papers.arxiv_2211_04412.koranyiELength_horizontalPolyCurve_eq_ccELength`: concrete horizontal
  affine-step and degree-five polynomial benchmarks.
* `Papers.arxiv_2211_04412.koranyiLength_verticalOriginSpiral`,
  `Papers.arxiv_2211_04412.isShortestCurveOn_verticalOriginSpiral`, and
  `Papers.arxiv_2211_04412.iInf_koranyiELength_origin_vertical`: exact Korányi length
  $\sqrt{\pi z}$ and minimizing-geodesic optimality of `verticalOriginSpiral z` ($z \ge 0$).
* `Papers.arxiv_2211_04412.koranyiELength_example13RawCurve_eq_top`,
  `Papers.arxiv_2211_04412.koranyiELength_example13RawCurve_ne_ccELength`, and
  `Papers.arxiv_2211_04412.not_isShortestCurveOn_example13RawCurve`: counterexample properties
  of the unscaled displayed curve `example13RawCurve` under Equation (1.2).
* `Papers.arxiv_2211_04412.koranyiLength_example13SpiralCurve`,
  `Papers.arxiv_2211_04412.isShortestCurveOn_example13SpiralCurve`,
  `Papers.arxiv_2211_04412.example13SpiralCurve_shortest_and_gt_koranyiDist`, and
  `Papers.arxiv_2211_04412.example13UnscaledSpiralCurve_shortest_and_gt_koranyiDist`: shortest
  curve optimality and strict inequality
  $d_K(p, q) < \mathcal{L}_K(\gamma) = \mathcal{L}_{cc}(\gamma)$ for both repaired horizontal
  spiral geodesics.
* `Papers.arxiv_2211_04412.not_isLengthSpace_heisenbergKoranyi`,
  `Papers.arxiv_2211_04412.not_forall_exists_koranyiELength_eq_koranyiDist`, and
  `Papers.arxiv_2211_04412.not_forall_exists_koranyiLength_eq_koranyiDist`: proof that
  $(\mathbb{R}^3, d_K)$ (`HeisenbergKoranyi`, and isometrically
  `TauCeti.HeisenbergGroup.WithKoranyiMetric`) is not a length space.

## Source correspondence

* Section 1, Theorem 1.2 (`\label{th:lengthsame}`, lines 187–192) and Section 5 proof
  (`\label{s:proofofmainthm}`, lines 1015–1131): `koranyiDist_le_integral_ccSpeed`,
  `koranyiLength_eq_ccLength`, `koranyiELength_eq_ccELength`,
  `koranyiELength_lt_top_and_eq_ccELength`.
* Section 1 non-length-space prose (`main.tex`, lines 194–203):
  `not_isLengthSpace_heisenbergKoranyi`, `not_isGeodesicSpace_heisenbergKoranyi`,
  `not_isLengthSpace_withKoranyiMetric`, `not_forall_exists_koranyiELength_eq_koranyiDist`,
  `not_forall_exists_koranyiLength_eq_koranyiDist`, `exists_koranyiDist_lt_iInf_koranyiELength`.
* Section 1, Example 1.3 (`main.tex`, lines 205–216):
  `koranyiLength_verticalOriginSpiral`, `koranyiELength_verticalOriginSpiral`,
  `isShortestCurveOn_verticalOriginSpiral`, `iInf_koranyiELength_origin_vertical`,
  `koranyiELength_example13RawCurve_eq_top`, `koranyiELength_example13RawCurve_ne_ccELength`,
  `not_isShortestCurveOn_example13RawCurve`, `koranyiELength_example13SpiralCurve_eq_ccELength`,
  `koranyiLength_example13SpiralCurve_eq_ccLength`, `koranyiLength_example13SpiralCurve`,
  `isShortestCurveOn_example13SpiralCurve`, `example13SpiralCurve_shortest_and_gt_koranyiDist`,
  `koranyiLength_example13UnscaledSpiralCurve`, `isShortestCurveOn_example13UnscaledSpiralCurve`,
  `example13UnscaledSpiralCurve_shortest_and_gt_koranyiDist`.

## Formalization notes

* In Example 1.3 (`main.tex`, lines 205–216, `arXiv:2211.04412v1`), the displayed curve
  $\gamma(t) = (1 - \cos(2\pi t), \sin(2\pi t), \frac{1}{4\pi}(t - \frac{\sin(2\pi t)}{2\pi}))^\top$
  is adapted from Hajłasz–Zimmerman [HZ, Theorem 2.1], where the horizontal contact relation uses
  the factor $+\frac{1}{2}$ rather than the factor $-2$ of Equation (1.2),
  $\dot{\gamma}^3 = -2(\gamma^1 \dot{\gamma}^2 - \gamma^2 \dot{\gamma}^1)$. Under Equation (1.2),
  this unscaled curve (`example13RawCurve`) is non-horizontal on $(0, 1)$, so its Korányi length is
  infinite (`koranyiELength_example13RawCurve_eq_top`), differs from its finite horizontal velocity
  integral $2\pi$ (`koranyiELength_example13RawCurve_ne_ccELength`), and does not minimize
  Korányi length (`not_isShortestCurveOn_example13RawCurve`). Rescaling the horizontal coordinates
  by $\frac{1}{4\pi}$ yields `example13SpiralCurve`, a smooth horizontal geodesic from $(0, 0, 0)$
  to $(0, 0, \frac{1}{4\pi})$ satisfying
  $\mathcal{L}_K(\gamma) = \mathcal{L}_{cc}(\gamma) = \frac{1}{2} > \frac{1}{2\sqrt{\pi}} = d_K$
  (`example13SpiralCurve_shortest_and_gt_koranyiDist`); alternatively, keeping the unit-radius
  horizontal circle and scaling the third coordinate to $4\pi(t - \frac{\sin(2\pi t)}{2\pi})$ yields
  `example13UnscaledSpiralCurve` connecting $(0, 0, 0)$ to $(0, 0, 4\pi)$ with
  $\mathcal{L}_K(\gamma) = \mathcal{L}_{cc}(\gamma) = 2\pi > 2\sqrt{\pi} = d_K(p, q)$
  (`example13UnscaledSpiralCurve_shortest_and_gt_koranyiDist`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace Papers.arxiv_2211_04412

/-! ### 1. Stepwise Integral Approximation and Subinterval Korányi Chord Bounds -/

private lemma finset_sum_range_sub (w : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (w (j + 1) - w j) = w n - w 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma koranyiDist_le_sum_subdivision {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (w : ℕ → ℝ) (n : ℕ) :
    koranyiDist (γ (w n)) (γ (w 0)) ≤
      ∑ j ∈ Finset.range n, koranyiDist (γ (w (j + 1))) (γ (w j)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [koranyiDist_triangle (γ (w (m + 1))) (γ (w m)) (γ (w 0)), ih]

/-- Uniform small-step comparison between the Korányi chord `koranyiDist (γ b) (γ a)` and the
horizontal speed integral `∫ u in a..b, ccSpeed γ u` for a `C²` horizontal curve on `[0, 1]`. -/
private lemma exists_koranyiDist_sub_integral_ccSpeed_le {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      a ≤ b → b - a < δ →
        |koranyiDist (γ b) (γ a) - ∫ u in a..b, ccSpeed γ u| ≤ ε * (b - a) := by
  obtain ⟨δ₁, hδ₁, hunif⟩ := uniform_abs_koranyiDist_sub_ccSpeed_mul hγ hhor (ε / 2) (half_pos hε)
  have hc1 : ContDiffOn ℝ 1 γ (Icc 0 1) := hγ.of_le one_le_two
  have hcont : ContinuousOn (ccSpeed γ) (Icc 0 1) := continuousOn_ccSpeed_of_contDiffOn hc1
  obtain ⟨δ₂, hδ₂, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha b hb hab hba ↦ ?_⟩
  have habs : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
  have h1 : |koranyiDist (γ b) (γ a) - ccSpeed γ b * (b - a)| ≤ (ε / 2) * (b - a) := by
    simpa only [habs] using hunif b hb a ha (habs.trans_lt (hba.trans_le (min_le_left _ _)))
  have hint : IntervalIntegrable (ccSpeed γ) volume a b :=
    (hcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hconst : ∫ _u in a..b, ccSpeed γ b = ccSpeed γ b * (b - a) := by simp [mul_comm]
  have hdiff : ccSpeed γ b * (b - a) - ∫ u in a..b, ccSpeed γ u =
      ∫ u in a..b, (ccSpeed γ b - ccSpeed γ u) := by
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint]
  have h2 : |ccSpeed γ b * (b - a) - ∫ u in a..b, ccSpeed γ u| ≤ (ε / 2) * (b - a) := by
    rw [hdiff, ← Real.norm_eq_abs, ← habs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    have hu_ab : u ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ hu)
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu_ab.1, hu_ab.2.trans hb.2⟩
    have hbu : dist (ccSpeed γ b) (ccSpeed γ u) < ε / 2 := by
      refine hosc b hb u hu01 ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ab.2)]
      linarith [hu_ab.1, min_le_right δ₁ δ₂]
    exact (Real.norm_eq_abs _).trans_le (Real.dist_eq (ccSpeed γ b) (ccSpeed γ u) ▸ hbu.le)
  calc |koranyiDist (γ b) (γ a) - ∫ u in a..b, ccSpeed γ u|
      = |(koranyiDist (γ b) (γ a) - ccSpeed γ b * (b - a)) +
          (ccSpeed γ b * (b - a) - ∫ u in a..b, ccSpeed γ u)| := congrArg abs (by ring)
    _ ≤ |koranyiDist (γ b) (γ a) - ccSpeed γ b * (b - a)| +
          |ccSpeed γ b * (b - a) - ∫ u in a..b, ccSpeed γ u| := abs_add_le _ _
    _ ≤ (ε / 2) * (b - a) + (ε / 2) * (b - a) := add_le_add h1 h2
    _ = ε * (b - a) := by ring

/-- Subinterval Korányi chord bound: for any twice continuously differentiable horizontal curve `γ`
on `[0, 1]` and parameter points `a, b ∈ [0, 1]` with `a ≤ b`, the Korányi distance
`koranyiDist (γ b) (γ a)` never exceeds `∫ u in a..b, ccSpeed γ u`. -/
theorem koranyiDist_le_integral_ccSpeed {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    koranyiDist (γ b) (γ a) ≤ ∫ u in a..b, ccSpeed γ u := by
  have hcont : ContinuousOn (ccSpeed γ) (Icc 0 1) :=
    continuousOn_ccSpeed_of_contDiffOn (hγ.of_le one_le_two)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hstep⟩ := exists_koranyiDist_sub_integral_ccSpeed_le hγ hhor hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := (div_pos one_pos hδ).trans hN_gt
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hmesh : 1 / (N : ℝ) < δ := (one_div_lt hN_pos hδ).mpr hN_gt
  let w : ℕ → ℝ := fun j ↦ a + (j : ℝ) / (N : ℝ) * (b - a)
  have hw0 : w 0 = a := by simp [w]
  have hwN : w N = b := by dsimp only [w]; rw [div_self hN_ne]; ring
  have hw_le : ∀ j, w j ≤ w (j + 1) := fun j ↦ by
    dsimp only [w]
    have hdiv : (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hN_pos.le
    linarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab)]
  have hw_mem : ∀ j ≤ N, w j ∈ Icc (0 : ℝ) 1 := fun j hj ↦ by
    dsimp only [w]
    have h0 := div_nonneg (Nat.cast_nonneg j) hN_pos.le
    have h1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj)
    exact ⟨by nlinarith [ha.1, sub_nonneg.mpr hab], by nlinarith [hb.2, sub_nonneg.mpr hab]⟩
  have hw_diff : ∀ j, w (j + 1) - w j = (b - a) / (N : ℝ) := fun j ↦ by
    dsimp only [w]; push_cast; ring
  have hba_le_one : b - a ≤ 1 := by linarith [ha.1, hb.2]
  have hint : ∀ j < N, IntervalIntegrable (ccSpeed γ) volume (w j) (w (j + 1)) := fun j hj ↦
    (hcont.mono (uIcc_subset_Icc (hw_mem j hj.le) (hw_mem (j + 1) (Nat.succ_le_of_lt hj)))
      ).intervalIntegrable
  have hterm : ∀ j ∈ Finset.range N,
      koranyiDist (γ (w (j + 1))) (γ (w j)) ≤
        (∫ u in w j..w (j + 1), ccSpeed γ u) + ε * (w (j + 1) - w j) := fun j hj ↦ by
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hwidth : w (j + 1) - w j < δ := by
      rw [hw_diff]
      exact (div_le_div_of_nonneg_right hba_le_one hN_pos.le).trans_lt hmesh
    have habs := hstep (w j) (hw_mem j hj_lt.le) (w (j + 1))
      (hw_mem (j + 1) (Nat.succ_le_of_lt hj_lt)) (hw_le j) hwidth
    linarith [(abs_le.mp habs).2]
  calc koranyiDist (γ b) (γ a)
      = koranyiDist (γ (w N)) (γ (w 0)) := by rw [hw0, hwN]
    _ ≤ ∑ j ∈ Finset.range N, koranyiDist (γ (w (j + 1))) (γ (w j)) :=
        koranyiDist_le_sum_subdivision w N
    _ ≤ ∑ j ∈ Finset.range N,
          ((∫ u in w j..w (j + 1), ccSpeed γ u) + ε * (w (j + 1) - w j)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range N, ∫ u in w j..w (j + 1), ccSpeed γ u) +
          ε * ∑ j ∈ Finset.range N, (w (j + 1) - w j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∫ u in a..b, ccSpeed γ u) + ε * (b - a) := by
        rw [intervalIntegral.sum_integral_adjacent_intervals hint, finset_sum_range_sub, hw0, hwN]
    _ ≤ (∫ u in a..b, ccSpeed γ u) + ε := by nlinarith

/-! ### 2. Equality of Korányi and Carnot–Carathéodory Curve Lengths -/

private lemma koranyiELength_le_ofReal_ccLength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    koranyiELength γ ≤ ENNReal.ofReal (ccLength γ) := by
  have hcont : ContinuousOn (ccSpeed γ) (Icc 0 1) :=
    continuousOn_ccSpeed_of_contDiffOn (hγ.of_le one_le_two)
  rw [koranyiELength_def, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
  have hint : ∀ i < n, IntervalIntegrable (ccSpeed γ) volume (u i) (u (i + 1)) := fun i hi ↦
    (hcont.mono (uIcc_subset_Icc (hu_mem i hi.le) (hu_mem (i + 1) (Nat.succ_le_of_lt hi)))
      ).intervalIntegrable
  have hterm : ∀ i ∈ Finset.range n,
      edist (toHeisenbergKoranyi (γ (u (i + 1)))) (toHeisenbergKoranyi (γ (u i))) ≤
        ENNReal.ofReal (∫ t in u i..u (i + 1), ccSpeed γ t) := fun i hi ↦ by
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hui : u i ≤ u (i + 1) :=
      hu_strict.monotoneOn hi_lt.le (Nat.succ_le_of_lt hi_lt) (Nat.le_succ i)
    rw [edist_toHeisenbergKoranyi]
    exact ENNReal.ofReal_le_ofReal
      (koranyiDist_le_integral_ccSpeed hγ hhor
        (hu_mem i hi_lt.le) (hu_mem (i + 1) (Nat.succ_le_of_lt hi_lt)) hui)
  have hsum_nn : ∀ i ∈ Finset.range n, 0 ≤ ∫ t in u i..u (i + 1), ccSpeed γ t := fun i hi ↦ by
    have hi_lt : i < n := Finset.mem_range.mp hi
    exact intervalIntegral.integral_nonneg
      (hu_strict.monotoneOn hi_lt.le (Nat.succ_le_of_lt hi_lt) (Nat.le_succ i))
      fun t _ ↦ ccSpeed_nonneg γ t
  have hu0_mem : u 0 ∈ Icc (0 : ℝ) 1 := hu_mem 0 (Nat.zero_le n)
  have hun_mem : u n ∈ Icc (0 : ℝ) 1 := hu_mem n (mem_Iic.mpr le_rfl)
  have h0u0 : IntervalIntegrable (ccSpeed γ) volume 0 (u 0) :=
    (hcont.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hu0_mem)).intervalIntegrable
  have hu0un : IntervalIntegrable (ccSpeed γ) volume (u 0) (u n) :=
    (hcont.mono (uIcc_subset_Icc hu0_mem hun_mem)).intervalIntegrable
  have hun1 : IntervalIntegrable (ccSpeed γ) volume (u n) 1 :=
    (hcont.mono (uIcc_subset_Icc hun_mem ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  have hint_le : ∫ t in u 0..u n, ccSpeed γ t ≤ ccLength γ := by
    rw [ccLength_eq_integral_ccSpeed,
      ← intervalIntegral.integral_add_adjacent_intervals (h0u0.trans hu0un) hun1,
      ← intervalIntegral.integral_add_adjacent_intervals h0u0 hu0un]
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..u 0, ccSpeed γ t :=
      intervalIntegral.integral_nonneg hu0_mem.1 fun t _ ↦ ccSpeed_nonneg γ t
    have hnn2 : 0 ≤ ∫ t in u n..1, ccSpeed γ t :=
      intervalIntegral.integral_nonneg hun_mem.2 fun t _ ↦ ccSpeed_nonneg γ t
    linarith
  calc ∑ i ∈ Finset.range n,
          edist (toHeisenbergKoranyi (γ (u (i + 1)))) (toHeisenbergKoranyi (γ (u i)))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ t in u i..u (i + 1), ccSpeed γ t) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, ∫ t in u i..u (i + 1), ccSpeed γ t) :=
        (ENNReal.ofReal_sum_of_nonneg hsum_nn).symm
    _ = ENNReal.ofReal (∫ t in u 0..u n, ccSpeed γ t) := by
        rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    _ ≤ ENNReal.ofReal (ccLength γ) := ENNReal.ofReal_le_ofReal hint_le

private lemma ccLength_le_koranyiLength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    ccLength γ ≤ koranyiLength γ := by
  have hfin : koranyiELength γ < ⊤ := koranyiELength_lt_top_of_contDiffOn_horizontal hγ hhor
  have hcont : ContinuousOn (ccSpeed γ) (Icc 0 1) :=
    continuousOn_ccSpeed_of_contDiffOn (hγ.of_le one_le_two)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hstep⟩ := exists_koranyiDist_sub_integral_ccSpeed_le hγ hhor hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := (div_pos one_pos hδ).trans hN_gt
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hmesh : 1 / (N : ℝ) < δ := (one_div_lt hN_pos hδ).mpr hN_gt
  let u : ℕ → ℝ := fun k ↦ ((min k N : ℕ) : ℝ) / (N : ℝ)
  have hu0 : u 0 = 0 := by simp [u]
  have huN : u N = 1 := by dsimp only [u]; simp [div_self hN_ne]
  have hu_mono : Monotone u := fun j k hjk ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : min j N ≤ min k N)) hN_pos.le
  have hu_mem : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.min_le_right k N))⟩
  have hsum_var :
      ENNReal.ofReal (∑ k ∈ Finset.range N, koranyiDist (γ (u (k + 1))) (γ (u k))) ≤
        koranyiELength γ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ koranyiDist_nonneg _ _, koranyiELength_def]
    simpa only [Function.comp_apply, edist_toHeisenbergKoranyi] using
      eVariationOn.sum_le (f := toHeisenbergKoranyi ∘ γ) hu_mono hu_mem (n := N)
  have hsum_le_len :
      ∑ k ∈ Finset.range N, koranyiDist (γ (u (k + 1))) (γ (u k)) ≤ koranyiLength γ := by
    rw [koranyiLength_def,
      ← ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ koranyiDist_nonneg _ _)]
    exact ENNReal.toReal_mono hfin.ne hsum_var
  have hint : ∀ k < N, IntervalIntegrable (ccSpeed γ) volume (u k) (u (k + 1)) := fun k _ ↦
    (hcont.mono (uIcc_subset_Icc (hu_mem k) (hu_mem (k + 1)))).intervalIntegrable
  have hterm : ∀ k ∈ Finset.range N,
      (∫ t in u k..u (k + 1), ccSpeed γ t) - ε * (u (k + 1) - u k) ≤
        koranyiDist (γ (u (k + 1))) (γ (u k)) := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hdiff : u (k + 1) - u k = 1 / (N : ℝ) := by
      dsimp only [u]
      rw [Nat.min_eq_left hk_lt.le, Nat.min_eq_left (Nat.succ_le_of_lt hk_lt)]
      push_cast; ring
    have habs := hstep (u k) (hu_mem k) (u (k + 1)) (hu_mem (k + 1))
      (hu_mono (Nat.le_succ k)) (hdiff ▸ hmesh)
    linarith [(abs_le.mp habs).1]
  have hlow : ccLength γ - ε ≤
      ∑ k ∈ Finset.range N, koranyiDist (γ (u (k + 1))) (γ (u k)) := by
    calc ccLength γ - ε
        = (∫ t in u 0..u N, ccSpeed γ t) - ε * (u N - u 0) := by
            rw [hu0, huN, ccLength_eq_integral_ccSpeed]; ring
      _ = (∑ k ∈ Finset.range N, ∫ t in u k..u (k + 1), ccSpeed γ t) -
            ε * ∑ k ∈ Finset.range N, (u (k + 1) - u k) := by
            rw [intervalIntegral.sum_integral_adjacent_intervals hint, finset_sum_range_sub]
      _ = ∑ k ∈ Finset.range N,
            ((∫ t in u k..u (k + 1), ccSpeed γ t) - ε * (u (k + 1) - u k)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ k ∈ Finset.range N, koranyiDist (γ (u (k + 1))) (γ (u k)) :=
            Finset.sum_le_sum hterm
  linarith

/-- Equality of real Korányi and Carnot–Carathéodory curve lengths: for every twice continuously
differentiable horizontal curve `γ` on `[0, 1]`, `koranyiLength γ = ccLength γ`. -/
theorem koranyiLength_eq_ccLength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    koranyiLength γ = ccLength γ := by
  apply le_antisymm
  · rw [koranyiLength_def, ← ENNReal.toReal_ofReal (ccLength_nonneg γ)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (koranyiELength_le_ofReal_ccLength hγ hhor)
  · exact ccLength_le_koranyiLength hγ hhor

/-- Equality of extended Korányi and Carnot–Carathéodory curve lengths: for every twice
continuously differentiable horizontal curve `γ` on `[0, 1]`, `koranyiELength γ = ccELength γ`. -/
theorem koranyiELength_eq_ccELength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    koranyiELength γ = ccELength γ := by
  have hfin : koranyiELength γ < ⊤ := koranyiELength_lt_top_of_contDiffOn_horizontal hγ hhor
  rw [← ENNReal.ofReal_toReal hfin.ne, ← koranyiLength_def, koranyiLength_eq_ccLength hγ hhor,
    ccELength_eq_ofReal_ccLength (hγ.of_le one_le_two)]

/-- Finiteness and equality of extended Korányi and Carnot–Carathéodory curve lengths for any
twice continuously differentiable horizontal curve `γ` on `[0, 1]`: both `ccELength γ` and
`koranyiELength γ` are finite and `koranyiELength γ = ccELength γ`. -/
theorem koranyiELength_lt_top_and_eq_ccELength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) :
    koranyiELength γ < ⊤ ∧ koranyiELength γ = ccELength γ :=
  ⟨koranyiELength_lt_top_of_contDiffOn_horizontal hγ hhor, koranyiELength_eq_ccELength hγ hhor⟩

/-! ### 3. Horizontal Curve Benchmarks and Vertical Circular Spiral Geodesics -/

/-- The Korányi curve length of the horizontal affine segment connecting `p` to
`horizStepPoint p x₁ y₁` equals the planar Euclidean displacement
`√((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2)`. -/
theorem koranyiLength_horizStepLine (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    koranyiLength (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) =
      √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) := by
  have heq : (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) =
      euclideanLine p (horizStepPoint p x₁ y₁) :=
    funext fun t ↦ (euclideanLine_def p (horizStepPoint p x₁ y₁) t).symm
  have hc2 : ContDiffOn ℝ 2 (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) (Icc 0 1) := by
    rw [heq]; exact (contDiff_euclideanLine p (horizStepPoint p x₁ y₁)).contDiffOn
  rw [koranyiLength_eq_ccLength hc2 (isHorizontalOnIoo_horizStepLine p x₁ y₁),
    ccLength_horizStepLine]

/-- Along any horizontal affine step from `p` to `horizStepPoint p x₁ y₁`, the real Korányi length
equals the endpoint Korányi distance `koranyiDist p (horizStepPoint p x₁ y₁)`. -/
theorem koranyiLength_horizStepLine_eq_koranyiDist (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    koranyiLength (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) =
      koranyiDist p (horizStepPoint p x₁ y₁) := by
  rw [koranyiLength_horizStepLine, koranyiDist_horizStepPoint]

/-- Extended Korányi length of the horizontal affine segment connecting `p` to
`horizStepPoint p x₁ y₁`. -/
theorem koranyiELength_horizStepLine (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    koranyiELength (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) =
      ENNReal.ofReal √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) := by
  have heq : (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) =
      euclideanLine p (horizStepPoint p x₁ y₁) :=
    funext fun t ↦ (euclideanLine_def p (horizStepPoint p x₁ y₁) t).symm
  have hc2 : ContDiffOn ℝ 2 (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) (Icc 0 1) := by
    rw [heq]; exact (contDiff_euclideanLine p (horizStepPoint p x₁ y₁)).contDiffOn
  rw [koranyiELength_eq_ccELength hc2 (isHorizontalOnIoo_horizStepLine p x₁ y₁),
    ccELength_eq_ofReal_ccLength (hc2.of_le one_le_two), ccLength_horizStepLine]

/-- Every horizontal affine segment `t ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁` is a shortest
curve in `HeisenbergKoranyi` between `p` and `horizStepPoint p x₁ y₁`. -/
theorem isShortestCurveOn_horizStepLine (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    IsShortestCurveOn
      (toHeisenbergKoranyi ∘ fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) 0 1
      (toHeisenbergKoranyi p) (toHeisenbergKoranyi (horizStepPoint p x₁ y₁)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁
  have heq : γ = euclideanLine p (horizStepPoint p x₁ y₁) :=
    funext fun t ↦ (euclideanLine_def p (horizStepPoint p x₁ y₁) t).symm
  have hmem : γ ∈ ContinuousConnectingSet p (horizStepPoint p x₁ y₁) := by
    rw [heq]; exact euclideanLine_mem_continuousConnectingSet p (horizStepPoint p x₁ y₁)
  rw [isShortestCurveOn_zero_one_iff]
  refine ⟨mem_continuousConnectingSet_iff_isCurveConnectingOn.mp hmem, fun η hη ↦ ?_⟩
  rw [← koranyiELength_eq_curveELengthOn, koranyiELength_horizStepLine,
    ← koranyiDist_horizStepPoint, ← edist_toHeisenbergKoranyi]
  obtain ⟨_, h0, h1⟩ := isCurveConnectingOn_iff.mp hη
  rw [← h0, ← h1]
  exact edist_le_curveELengthOn η zero_le_one

/-- For arbitrary points `p, q ∈ ℝ³`, the smooth degree-five horizontal connecting curve
`horizontalPolyCurve p q` satisfies `koranyiELength = ccELength`. -/
theorem koranyiELength_horizontalPolyCurve_eq_ccELength (p q : EuclideanSpace ℝ (Fin 3)) :
    koranyiELength (horizontalPolyCurve p q) = ccELength (horizontalPolyCurve p q) :=
  koranyiELength_eq_ccELength (contDiff_horizontalPolyCurve p q).contDiffOn
    (isHorizontalOnIoo_horizontalPolyCurve p q)

/-- For arbitrary points `p, q ∈ ℝ³`, the smooth degree-five horizontal connecting curve
`horizontalPolyCurve p q` satisfies `koranyiLength = ccLength`. -/
theorem koranyiLength_horizontalPolyCurve_eq_ccLength (p q : EuclideanSpace ℝ (Fin 3)) :
    koranyiLength (horizontalPolyCurve p q) = ccLength (horizontalPolyCurve p q) :=
  koranyiLength_eq_ccLength (contDiff_horizontalPolyCurve p q).contDiffOn
    (isHorizontalOnIoo_horizontalPolyCurve p q)

/-- For `0 ≤ z`, the circular horizontal spiral `verticalOriginSpiral z` from `0` to `(0, 0, z)`
has real Korányi length `√(π * z)`. -/
theorem koranyiLength_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) :
    koranyiLength (verticalOriginSpiral z) = √(Real.pi * z) := by
  rw [koranyiLength_eq_ccLength (contDiff_verticalOriginSpiral z).contDiffOn
    (isHorizontalOnIoo_verticalOriginSpiral hz), ccLength_verticalOriginSpiral hz]

/-- For `0 ≤ z`, the circular horizontal spiral `verticalOriginSpiral z` from `0` to `(0, 0, z)`
has extended Korányi length `ENNReal.ofReal √(π * z)`. -/
theorem koranyiELength_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) :
    koranyiELength (verticalOriginSpiral z) = ENNReal.ofReal √(Real.pi * z) := by
  rw [koranyiELength_eq_ccELength (contDiff_verticalOriginSpiral z).contDiffOn
    (isHorizontalOnIoo_verticalOriginSpiral hz),
    ccELength_eq_ofReal_ccLength (contDiff_verticalOriginSpiral z).contDiffOn,
    ccLength_verticalOriginSpiral hz]

/-- For every strictly positive height `0 < z`, the Korányi distance from `0` to `(0, 0, z)` is
strictly smaller than `koranyiLength (verticalOriginSpiral z)`. -/
theorem koranyiDist_lt_koranyiLength_verticalOriginSpiral {z : ℝ} (hz : 0 < z) :
    koranyiDist 0 (mkR3 0 0 z) < koranyiLength (verticalOriginSpiral z) := by
  rw [koranyiLength_verticalOriginSpiral hz.le, ← ccLength_verticalOriginSpiral hz.le]
  exact koranyiDist_lt_ccLength_verticalOriginSpiral hz

/-- For `0 ≤ z`, `verticalOriginSpiral z` is a shortest continuous curve (minimizing geodesic) in
`HeisenbergKoranyi` connecting `0` to `(0, 0, z)`. -/
theorem isShortestCurveOn_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) :
    IsShortestCurveOn (toHeisenbergKoranyi ∘ verticalOriginSpiral z) 0 1
      (toHeisenbergKoranyi 0) (toHeisenbergKoranyi (mkR3 0 0 z)) := by
  rw [isShortestCurveOn_zero_one_iff]
  refine ⟨mem_continuousConnectingSet_iff_isCurveConnectingOn.mp
    (verticalOriginSpiral_mem_continuousConnectingSet z), fun η hη ↦ ?_⟩
  rw [← koranyiELength_eq_curveELengthOn, koranyiELength_verticalOriginSpiral hz,
    ← ccDistPaper_origin_vertical hz, ← koranyiELength_ofHeisenbergKoranyi_comp η]
  exact ofReal_ccDistPaper_le_koranyiELength
    (ofHeisenbergKoranyi_comp_mem_continuousConnectingSet hη)

/-- For `0 ≤ z`, the infimum of `koranyiELength` over all continuous curves connecting `0` to
`(0, 0, z)` equals `ENNReal.ofReal √(π * z)` (the Carnot–Carathéodory distance). -/
theorem iInf_koranyiELength_origin_vertical {z : ℝ} (hz : 0 ≤ z) :
    (⨅ γ ∈ ContinuousConnectingSet 0 (mkR3 0 0 z), koranyiELength γ) =
      ENNReal.ofReal √(Real.pi * z) := by
  apply le_antisymm
  · exact iInf₂_le_of_le (verticalOriginSpiral z)
      (verticalOriginSpiral_mem_continuousConnectingSet z)
      (koranyiELength_verticalOriginSpiral hz).le
  · rw [← ccDistPaper_origin_vertical hz]
    exact ofReal_ccDistPaper_le_iInf_koranyiELength 0 (mkR3 0 0 z)

/-! ### 4. Introductory Vertical Spiral Discrepancy and Repaired Horizontal Geodesics -/

/-- `example13RawCurve` is a continuous curve on `[0, 1]` connecting `(0, 0, 0)` to
`(0, 0, 1 / (4π))`. -/
theorem example13RawCurve_mem_continuousConnectingSet :
    example13RawCurve ∈ ContinuousConnectingSet (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi))) :=
  mem_continuousConnectingSet_iff.mpr
    ⟨(contDiff_example13RawCurve (n := 0)).continuous.continuousOn,
      example13RawCurve_zero, example13RawCurve_one⟩

/-- Because `example13RawCurve` is continuously differentiable on `[0, 1]` yet fails the contact
horizontality condition $\dot{\gamma}^3 = -2(\gamma^1 \dot{\gamma}^2 - \gamma^2 \dot{\gamma}^1)$
on `(0, 1)`, its extended Korányi length is `⊤`. -/
theorem koranyiELength_example13RawCurve_eq_top :
    koranyiELength example13RawCurve = ⊤ :=
  koranyiELength_eq_top_of_not_isHorizontalOnIoo
    contDiff_example13RawCurve.contDiffOn not_isHorizontalOnIoo_example13RawCurve

/-- Extended horizontal velocity integral `ccELength example13RawCurve = ENNReal.ofReal (2π)`. -/
theorem ccELength_example13RawCurve :
    ccELength example13RawCurve = ENNReal.ofReal (2 * Real.pi) := by
  rw [ccELength_eq_ofReal_ccLength contDiff_example13RawCurve.contDiffOn,
    ccLength_example13RawCurve]

/-- For the non-horizontal curve `example13RawCurve`, `koranyiELength` (`⊤`) and `ccELength`
(`2π`) are unequal. -/
theorem koranyiELength_example13RawCurve_ne_ccELength :
    koranyiELength example13RawCurve ≠ ccELength example13RawCurve := by
  rw [koranyiELength_example13RawCurve_eq_top]
  exact (ccELength_lt_top contDiff_example13RawCurve.contDiffOn).ne'

/-- `example13RawCurve` is not a shortest curve in `HeisenbergKoranyi` between `(0, 0, 0)` and
`(0, 0, 1 / (4π))` because its Korányi length is `⊤`, whereas horizontal connecting curves have
finite Korányi length. -/
theorem not_isShortestCurveOn_example13RawCurve :
    ¬ IsShortestCurveOn (toHeisenbergKoranyi ∘ example13RawCurve) 0 1
      (toHeisenbergKoranyi (mkR3 0 0 0))
      (toHeisenbergKoranyi (mkR3 0 0 (1 / (4 * Real.pi)))) := by
  intro hshort
  have hSpiral_conn :
      IsCurveConnectingOn (toHeisenbergKoranyi ∘ example13SpiralCurve) 0 1
        (toHeisenbergKoranyi (mkR3 0 0 0))
        (toHeisenbergKoranyi (mkR3 0 0 (1 / (4 * Real.pi)))) := by
    rw [← mem_continuousConnectingSet_iff_isCurveConnectingOn, mem_continuousConnectingSet_iff]
    exact ⟨(contDiff_example13SpiralCurve (n := 0)).continuous.continuousOn,
      example13SpiralCurve_zero, example13SpiralCurve_one⟩
  have hle := (isShortestCurveOn_zero_one_iff.mp hshort).2 hSpiral_conn
  rw [← koranyiELength_eq_curveELengthOn, ← koranyiELength_eq_curveELengthOn,
    koranyiELength_example13RawCurve_eq_top, top_le_iff] at hle
  exact (koranyiELength_lt_top_of_contDiffOn_horizontal
    contDiff_example13SpiralCurve.contDiffOn isHorizontalOnIoo_example13SpiralCurve).ne hle

/-- Extended length equality `koranyiELength = ccELength` for the horizontally rescaled spiral
geodesic `example13SpiralCurve`. -/
theorem koranyiELength_example13SpiralCurve_eq_ccELength :
    koranyiELength example13SpiralCurve = ccELength example13SpiralCurve :=
  koranyiELength_eq_ccELength contDiff_example13SpiralCurve.contDiffOn
    isHorizontalOnIoo_example13SpiralCurve

/-- Real length equality `koranyiLength = ccLength` for the horizontally rescaled spiral geodesic
`example13SpiralCurve`. -/
theorem koranyiLength_example13SpiralCurve_eq_ccLength :
    koranyiLength example13SpiralCurve = ccLength example13SpiralCurve :=
  koranyiLength_eq_ccLength contDiff_example13SpiralCurve.contDiffOn
    isHorizontalOnIoo_example13SpiralCurve

/-- Extended Korányi length of `example13SpiralCurve` equals `ENNReal.ofReal (1 / 2)`. -/
theorem koranyiELength_example13SpiralCurve :
    koranyiELength example13SpiralCurve = ENNReal.ofReal (1 / 2) := by
  rw [koranyiELength_example13SpiralCurve_eq_ccELength,
    ccELength_eq_ofReal_ccLength contDiff_example13SpiralCurve.contDiffOn,
    ccLength_example13SpiralCurve]

/-- Real Korányi length of `example13SpiralCurve` equals `1 / 2`. -/
theorem koranyiLength_example13SpiralCurve :
    koranyiLength example13SpiralCurve = 1 / 2 := by
  rw [koranyiLength_example13SpiralCurve_eq_ccLength, ccLength_example13SpiralCurve]

/-- `example13SpiralCurve` is a shortest continuous curve in `HeisenbergKoranyi` connecting
`(0, 0, 0)` to `(0, 0, 1 / (4π))`. -/
theorem isShortestCurveOn_example13SpiralCurve :
    IsShortestCurveOn (toHeisenbergKoranyi ∘ example13SpiralCurve) 0 1
      (toHeisenbergKoranyi (mkR3 0 0 0))
      (toHeisenbergKoranyi (mkR3 0 0 (1 / (4 * Real.pi)))) := by
  rw [mkR3_zero, example13SpiralCurve_eq_verticalOriginSpiral]
  exact isShortestCurveOn_verticalOriginSpiral (by positivity)

/-- Complete verification of the horizontally rescaled spiral geodesic `example13SpiralCurve`
between `p = (0, 0, 0)` and `q = (0, 0, 1 / (4π))`: it is a shortest continuous curve in
`HeisenbergKoranyi` and satisfies `koranyiDist p q < koranyiLength = ccLength`. -/
theorem example13SpiralCurve_shortest_and_gt_koranyiDist :
    IsShortestCurveOn (toHeisenbergKoranyi ∘ example13SpiralCurve) 0 1
      (toHeisenbergKoranyi (mkR3 0 0 0))
      (toHeisenbergKoranyi (mkR3 0 0 (1 / (4 * Real.pi)))) ∧
    koranyiLength example13SpiralCurve = ccLength example13SpiralCurve ∧
    koranyiDist (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi))) <
      koranyiLength example13SpiralCurve := by
  refine ⟨isShortestCurveOn_example13SpiralCurve, koranyiLength_example13SpiralCurve_eq_ccLength,
    ?_⟩
  rw [koranyiLength_example13SpiralCurve_eq_ccLength]
  exact koranyiDist_lt_ccLength_example13SpiralCurve

/-- Extended length equality `koranyiELength = ccELength` for the unit-radius horizontal spiral
geodesic `example13UnscaledSpiralCurve` connecting `(0, 0, 0)` to `(0, 0, 4π)`. -/
theorem koranyiELength_example13UnscaledSpiralCurve_eq_ccELength :
    koranyiELength example13UnscaledSpiralCurve = ccELength example13UnscaledSpiralCurve :=
  koranyiELength_eq_ccELength contDiff_example13UnscaledSpiralCurve.contDiffOn
    isHorizontalOnIoo_example13UnscaledSpiralCurve

/-- Real length equality `koranyiLength = ccLength` for the unit-radius horizontal spiral geodesic
`example13UnscaledSpiralCurve` connecting `(0, 0, 0)` to `(0, 0, 4π)`. -/
theorem koranyiLength_example13UnscaledSpiralCurve_eq_ccLength :
    koranyiLength example13UnscaledSpiralCurve = ccLength example13UnscaledSpiralCurve :=
  koranyiLength_eq_ccLength contDiff_example13UnscaledSpiralCurve.contDiffOn
    isHorizontalOnIoo_example13UnscaledSpiralCurve

/-- Extended Korányi length of `example13UnscaledSpiralCurve` equals `ENNReal.ofReal (2 * π)`. -/
theorem koranyiELength_example13UnscaledSpiralCurve :
    koranyiELength example13UnscaledSpiralCurve = ENNReal.ofReal (2 * Real.pi) := by
  rw [koranyiELength_example13UnscaledSpiralCurve_eq_ccELength,
    ccELength_eq_ofReal_ccLength contDiff_example13UnscaledSpiralCurve.contDiffOn,
    ccLength_example13UnscaledSpiralCurve]

/-- Real Korányi length of `example13UnscaledSpiralCurve` equals `2 * π`. -/
theorem koranyiLength_example13UnscaledSpiralCurve :
    koranyiLength example13UnscaledSpiralCurve = 2 * Real.pi := by
  rw [koranyiLength_example13UnscaledSpiralCurve_eq_ccLength,
    ccLength_example13UnscaledSpiralCurve]

/-- `example13UnscaledSpiralCurve` is a shortest continuous curve in `HeisenbergKoranyi`
connecting `(0, 0, 0)` to `(0, 0, 4π)`. -/
theorem isShortestCurveOn_example13UnscaledSpiralCurve :
    IsShortestCurveOn (toHeisenbergKoranyi ∘ example13UnscaledSpiralCurve) 0 1
      (toHeisenbergKoranyi (mkR3 0 0 0))
      (toHeisenbergKoranyi (mkR3 0 0 (4 * Real.pi))) := by
  rw [mkR3_zero, example13UnscaledSpiralCurve_eq_verticalOriginSpiral]
  exact isShortestCurveOn_verticalOriginSpiral (by positivity)

/-- Complete verification of the unit-radius horizontal spiral geodesic
`example13UnscaledSpiralCurve` between `p = (0, 0, 0)` and `q = (0, 0, 4π)`: it is a shortest
continuous curve in `HeisenbergKoranyi` and satisfies
`koranyiDist p q < koranyiLength = ccLength`. -/
theorem example13UnscaledSpiralCurve_shortest_and_gt_koranyiDist :
    IsShortestCurveOn (toHeisenbergKoranyi ∘ example13UnscaledSpiralCurve) 0 1
      (toHeisenbergKoranyi (mkR3 0 0 0))
      (toHeisenbergKoranyi (mkR3 0 0 (4 * Real.pi))) ∧
    koranyiLength example13UnscaledSpiralCurve = ccLength example13UnscaledSpiralCurve ∧
    koranyiDist (mkR3 0 0 0) (mkR3 0 0 (4 * Real.pi)) <
      koranyiLength example13UnscaledSpiralCurve := by
  refine ⟨isShortestCurveOn_example13UnscaledSpiralCurve,
    koranyiLength_example13UnscaledSpiralCurve_eq_ccLength, ?_⟩
  rw [koranyiLength_example13UnscaledSpiralCurve_eq_ccLength]
  exact koranyiDist_lt_ccLength_example13UnscaledSpiralCurve

/-! ### 5. Failure of the Length-Space Property for `(ℝ³, d_K)` -/

/-- Strict gap between Korányi distance and the infimum of continuous curve lengths: there exist
points `p, q ∈ ℝ³` such that `ENNReal.ofReal (koranyiDist p q)` is strictly smaller than
`⨅ γ ∈ ContinuousConnectingSet p q, koranyiELength γ`. -/
theorem exists_koranyiDist_lt_iInf_koranyiELength :
    ∃ p q : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (koranyiDist p q) <
        ⨅ γ ∈ ContinuousConnectingSet p q, koranyiELength γ := by
  refine ⟨0, mkR3 0 0 (1 / (4 * Real.pi)), ?_⟩
  rw [iInf_koranyiELength_origin_vertical (by positivity), ← mkR3_zero,
    ← ccDistPaper_origin_vertical (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.pi)),
    mkR3_zero, ← mkR3_zero, ccDistPaper_example13, ← koranyiLength_example13SpiralCurve]
  exact (ENNReal.ofReal_lt_ofReal_iff (by rw [koranyiLength_example13SpiralCurve]; norm_num)).mpr
    example13SpiralCurve_shortest_and_gt_koranyiDist.2.2

/-- The Heisenberg group `(ℝ³, d_K)` (`HeisenbergKoranyi`) equipped with the Korányi gauge metric
is not a length space. -/
theorem not_isLengthSpace_heisenbergKoranyi :
    ¬ TauCeti.IsLengthSpace HeisenbergKoranyi := by
  refine not_isLengthSpace_of_edist_lt_shortestCurve isShortestCurveOn_example13SpiralCurve ?_
  rw [edist_toHeisenbergKoranyi, ← koranyiELength_eq_curveELengthOn,
    koranyiELength_example13SpiralCurve, ← koranyiLength_example13SpiralCurve]
  exact (ENNReal.ofReal_lt_ofReal_iff (by rw [koranyiLength_example13SpiralCurve]; norm_num)).mpr
    example13SpiralCurve_shortest_and_gt_koranyiDist.2.2

/-- Because every geodesic space is a length space, `HeisenbergKoranyi` is not a geodesic space. -/
theorem not_isGeodesicSpace_heisenbergKoranyi :
    ¬ TauCeti.IsGeodesicSpace HeisenbergKoranyi :=
  fun h ↦ not_isLengthSpace_heisenbergKoranyi h.toIsLengthSpace

/-- Transporting `not_isLengthSpace_heisenbergKoranyi` across the isometry `heisenbergKoranyiIso`
shows that `TauCeti.HeisenbergGroup.WithKoranyiMetric` is not a length space. -/
theorem not_isLengthSpace_withKoranyiMetric :
    ¬ TauCeti.IsLengthSpace TauCeti.HeisenbergGroup.WithKoranyiMetric := by
  intro hlen
  refine not_isLengthSpace_heisenbergKoranyi ?_
  refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc ↦ ?_
  have hc' : edist (heisenbergKoranyiIso x) (heisenbergKoranyiIso y) < c := by
    rwa [heisenbergKoranyiIso.isometry.edist_eq]
  obtain ⟨η, hη, hvar⟩ := hlen.exists_eVariationOn_lt hc'
  have hsrc : (heisenbergKoranyiIso.symm ∘ η) 0 = x := by
    change heisenbergKoranyiIso.symm (η 0) = x
    rw [hη.source, heisenbergKoranyiIso.symm_apply_apply]
  have htgt : (heisenbergKoranyiIso.symm ∘ η) 1 = y := by
    change heisenbergKoranyiIso.symm (η 1) = y
    rw [hη.target, heisenbergKoranyiIso.symm_apply_apply]
  refine ⟨heisenbergKoranyiIso.symm ∘ η,
    ⟨heisenbergKoranyiIso.symm.continuous.comp_continuousOn hη.continuousOn, hsrc, htgt⟩, ?_⟩
  rwa [eVariationOn.comp_eq_of_edist_eq fun s _ t _ ↦
    heisenbergKoranyiIso.symm.isometry.edist_eq _ _]

/-- `TauCeti.HeisenbergGroup.WithKoranyiMetric` is not a geodesic space. -/
theorem not_isGeodesicSpace_withKoranyiMetric :
    ¬ TauCeti.IsGeodesicSpace TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  fun h ↦ not_isLengthSpace_withKoranyiMetric h.toIsLengthSpace

/-- Negation of the curve-attainment length-space condition in extended reals: it is not true that
every pair of points `p, q ∈ ℝ³` can be joined by a continuous curve `γ : [0, 1] → ℝ³` satisfying
`koranyiELength γ = ENNReal.ofReal (koranyiDist p q)`. -/
theorem not_forall_exists_koranyiELength_eq_koranyiDist :
    ¬ ∀ p q : EuclideanSpace ℝ (Fin 3),
      ∃ γ ∈ ContinuousConnectingSet p q,
        koranyiELength γ = ENNReal.ofReal (koranyiDist p q) := by
  intro h
  obtain ⟨γ, hγ, heq⟩ := h (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi)))
  exact (heq ▸ koranyiDist_lt_koranyiELength_example13 hγ).false

/-- Negation of the real-valued curve-attainment length-space condition: it is not true that every
pair of points `p, q ∈ ℝ³` can be joined by a rectifiable continuous curve `γ : [0, 1] → ℝ³`
satisfying `koranyiLength γ = koranyiDist p q`. -/
theorem not_forall_exists_koranyiLength_eq_koranyiDist :
    ¬ ∀ p q : EuclideanSpace ℝ (Fin 3),
      ∃ γ ∈ ContinuousConnectingSet p q,
        koranyiELength γ < ⊤ ∧ koranyiLength γ = koranyiDist p q := by
  intro h
  refine not_forall_exists_koranyiELength_eq_koranyiDist fun p q ↦ ?_
  obtain ⟨γ, hγ, hfin, heq⟩ := h p q
  refine ⟨γ, hγ, ?_⟩
  rw [← heq, koranyiLength_def, ENNReal.ofReal_toReal hfin.ne]

end Papers.arxiv_2211_04412

end

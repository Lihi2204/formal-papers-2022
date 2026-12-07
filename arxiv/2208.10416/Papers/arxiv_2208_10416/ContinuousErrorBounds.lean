module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416v1,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Papers.arxiv_2208_10416.WaveletTransform
public import Papers.arxiv_2208_10416.ProbabilityBounds
public import Papers.arxiv_2208_10416.SensingOperators
public import Papers.arxiv_2208_10416.BSplineFrame
public import Papers.arxiv_2208_10416.TVQuantizationAndCovering
public import Papers.arxiv_2208_10416.BSplineApproximation
public import Papers.arxiv_2208_10416.DiscreteRestoration
public import Papers.arxiv_2208_10416.AsymptoticApproximation
public import Papers.arxiv_2208_10416.ContinuousRestoration

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Continuous $L_2([0, 1)^2)$ Restoration Error Bounds and Dense-Mesh Specialization

Periodized Parseval tail bound and exponential wavelet frame decay rate
$\|f - f_J\|_{L_2(\Omega)}^2 \le C_f M (\max_{\boldsymbol{\alpha}}
\|\psi_{\boldsymbol{\alpha}}\|_{L_1(\mathbb{R}^2)}) 2^{-(\beta+1)J}$, asymptotic discrete and
continuous restoration error bounds, the dense-mesh remark, and a joint intended-domain
non-vacuity witness
for Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang, *Approximation Theory of Wavelet Frame Based
Image Restoration* (`arXiv:2208.10416v1`), proved under standard Lean axioms.

## Main declarations

* `mra_approx_error_le_tail_sq`: Parseval tail bound
  $\|f - f_J\|_{L_2(\Omega)}^2 \le \sum_{l \ge J} \sum_{\mathbf{k}} \sum_{\boldsymbol{\alpha}
  \ne \mathbf{0}} |\langle f, \psi_{\boldsymbol{\alpha}, l, \mathbf{k}}^{\mathrm{per}} \rangle|^2$.
* `inner_qaFrameletPer_le`: $L_\infty$-$L_1$ framelet coefficient bound for $l \ge J$.
* `mra_approx_error_le_decay`: quasi-interpolant error rate
  $\|f - f_J\|_{L_2(\Omega)}^2 \le C_f M (\max_{\boldsymbol{\alpha}}
  \|\psi_{\boldsymbol{\alpha}}\|_{L_1(\mathbb{R}^2)}) 2^{-(\beta+1)J}$.
* `theorem3DiscreteConst`, `theorem3Const1`, `theorem3Const2`, `theorem3Const3`: explicit
  resolution-, $L$-, $\rho$-, and $\eta$-independent prefactors.
* `theorem3_asymptotic_approx`: high-probability discrete and continuous $L_2([0, 1)^2)$ restoration
  error bounds.
* `remark_theorem3_dense_mesh`: dense-mesh simplification ($J \ge -2 \log_2 \eta / (\beta + 1)$).
* `theorem3_nonvacuous_witness`: joint intended-domain non-vacuity witness verifying all hypotheses
  of `theorem3_asymptotic_approx` on a non-constant bounded $L_2([0, 1)^2)$ function.
* `waveletDecayNorm_restricted_counterexample`: explicit Haar ($n=1, J=2, L=1, \beta=0$) witness
  showing that restricting the shift sum at scales $l > J$ to $\mathrm{Grid}(2^J)$ can make the
  restricted decay sum vanish while $\|f - f_J\|_{L_2(\Omega)}^2 = 1 / 64 > 0$.

## Source correspondence

* `FrameApproximation_ArXiv.tex` (`arXiv:2208.10416v1`): Section 2.3 and `Theorem 2.5`
  (lines 945–1095).

## Formalization Notes

* For scales $l > J$, the $1$-periodized framelet is $2^{\max\{l, J\}}$-periodic in $\mathbf{k}$,
  so `waveletDecayNorm` and `mra_approx_error_le_tail_sq` sum $\mathbf{k}$ over
  $\mathrm{Grid}(2^{\max\{l, J\}})$ rather than $\mathrm{Grid}(2^J)$
  (`waveletDecayNorm_restricted_counterexample`).
* In `Theorem 2.5`, `1 ≤ L ≤ J` is stated explicitly for `AssumptionA2`, and `(2J)^{3/2}` yields
  the exact constant `2 * √2` in `theorem3DiscreteConst`. See `README.md#formalization-notes`.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Periodized Parseval Tail Bound -/

private lemma integrable_finset_sum_cb {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_cb {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_finset_sum_cb s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma measurableSet_unitSquare_cb : MeasurableSet unitSquare := by
  rw [unitSquare_def]; exact measurableSet_Ico.prod measurableSet_Ico

private lemma qaFrameletPer_zero_eq_scalingPer {n J m : ℕ} (hn : 1 ≤ n) (hm : J ≤ m)
    (k : Grid (2 ^ m)) :
    qaFrameletPer n J (0, 0) (m : ℤ) (k.1.val, k.2.val) = scalingPer n m k := by
  ext x
  rw [qaFrameletPer_apply, periodizeUnit_def, scalingPer_eq_pow_mul_periodizeUnit hn k x,
    periodizeUnit_def, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hJm : (J : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
  rw [qaFramelet_apply, ite_eq_left hJm, framelet2D_zero hn, zpow_natCast]
  rfl

private lemma memLp_interpFunction_cb {n J : ℕ} (hn : 1 ≤ n) (u : Grid (2 ^ J) → ℝ) :
    MemLp (interpFunction n J u) 2 (volume.restrict unitSquare) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  rw [show interpFunction n J u = fun x ↦ ∑ k : Grid (2 ^ J),
      u k * periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x from
    funext (interpFunction_def n J u)]
  have hmeas : Measurable fun x ↦ ∑ k : Grid (2 ^ J),
      u k * periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_periodizeUnit_cardinalBSpline2D hn k)
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (∑ k : Grid (2 ^ J), |u k|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (periodizeUnit_cardinalBSpline2D_le_one hn k x)

private lemma unitSquareL2Inner_interp_sampledImage {n m : ℕ} (hn : 1 ≤ n)
    {f h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (volume.restrict unitSquare)) :
    unitSquareL2Inner (interpFunction n m (sampledImage n m f)) h =
      ∑ k : Grid (2 ^ m),
        unitSquareL2Inner f (scalingPer n m k) * unitSquareL2Inner h (scalingPer n m k) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  rw [unitSquareL2Inner_def]
  have hfun : (fun x ↦ interpFunction n m (sampledImage n m f) x * h x) =
      fun x ↦ ∑ k : Grid (2 ^ m),
        unitSquareL2Inner f (scalingPer n m k) * (h x * scalingPer n m k x) := by
    ext x
    rw [interpFunction_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sampledImage_def, scalingPer_eq_pow_mul_periodizeUnit hn k x]
    ring
  rw [hfun, integral_finset_sum_cb Finset.univ]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← unitSquareL2Inner_def]
  · intro k _
    have hint := integrable_mul_periodizeUnit_cardinalBSpline2D hn (hh.integrable one_le_two) k
    have hscaled : Integrable (fun x ↦ h x * scalingPer n m k x) (volume.restrict unitSquare) := by
      refine (hint.const_mul ((2 : ℝ) ^ m)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [scalingPer_eq_pow_mul_periodizeUnit hn k x]; ring
    exact hscaled.const_mul _

private lemma sum_sq_scalingPer_le_normSq {n m : ℕ} (hn : 1 ≤ n) {h : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict unitSquare)) :
    (∑ k : Grid (2 ^ m), unitSquareL2Inner h (scalingPer n m k) ^ 2) ≤ unitSquareL2NormSq h := by
  have hbes := bessel_sharp (n := n) (J := m) hn hh
  have hrew : (∑ k : Grid (2 ^ m), unitSquareL2Inner h (scalingPer n m k) ^ 2) =
      (2 : ℝ) ^ (2 * m) * ∑ k : Grid (2 ^ m), unitSquareL2Inner h
        (fun x ↦ periodizeUnit (fun y ↦ cardinalBSpline2D n
          ((2 : ℝ) ^ m * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ m * y.2 - (k.2.val : ℝ))) x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [unitSquareL2Inner_def, unitSquareL2Inner_def]
    simp_rw [scalingPer_eq_pow_mul_periodizeUnit hn k, ← mul_assoc,
      mul_comm (h _) ((2 : ℝ) ^ m), mul_assoc, integral_const_mul, mul_pow]
    rw [← pow_mul, mul_comm m 2]
  rw [hrew]
  calc (2 : ℝ) ^ (2 * m) * ∑ k : Grid (2 ^ m), _ ^ 2
      ≤ (2 : ℝ) ^ (2 * m) * ((1 / (2 : ℝ) ^ (2 * m)) * unitSquareL2NormSq h) :=
        mul_le_mul_of_nonneg_left hbes (by positivity)
    _ = unitSquareL2NormSq h := by
        field_simp [pow_ne_zero (2 * m) (two_ne_zero : (2 : ℝ) ≠ 0)]

private lemma mra_telescoping_range {n J : ℕ} (hn : 1 ≤ n) (K : ℕ)
    {g h : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict unitSquare))
    (hh : MemLp h 2 (volume.restrict unitSquare)) :
    (∑ j ∈ Finset.range K, ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
        unitSquareL2Inner g (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) *
        unitSquareL2Inner h (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))) =
      (∑ k : Grid (2 ^ (J + K)),
        unitSquareL2Inner g (scalingPer n (J + K) k) *
        unitSquareL2Inner h (scalingPer n (J + K) k)) -
      (∑ k : Grid (2 ^ J),
        unitSquareL2Inner g (scalingPer n J k) *
        unitSquareL2Inner h (scalingPer n J k)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := mra_two_scale_bilinear_telescoping hn (m := J + K) (Nat.le_add_right J K) hg hh
    have hsplit : ∀ k : Grid (2 ^ (J + K)),
        (∑ α : BandIdx n,
          unitSquareL2Inner g (qaFrameletPer n J α ((J + K : ℕ) : ℤ) (k.1.val, k.2.val)) *
          unitSquareL2Inner h (qaFrameletPer n J α ((J + K : ℕ) : ℤ) (k.1.val, k.2.val))) =
        unitSquareL2Inner g (scalingPer n (J + K) k) *
          unitSquareL2Inner h (scalingPer n (J + K) k) +
        ∑ α : BandIdx n with α ≠ (0, 0),
          unitSquareL2Inner g (qaFrameletPer n J α ((J + K : ℕ) : ℤ) (k.1.val, k.2.val)) *
          unitSquareL2Inner h (qaFrameletPer n J α ((J + K : ℕ) : ℤ) (k.1.val, k.2.val)) := by
      intro k
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0, 0) : BandIdx n)),
        qaFrameletPer_zero_eq_scalingPer hn (Nat.le_add_right J K) k]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext α; simp [Finset.mem_erase]
    simp_rw [hsplit, Finset.sum_add_distrib] at hstep
    have hrhs : (∑ p : Grid (2 ^ (J + K + 1)),
        unitSquareL2Inner g (qaFrameletPer n J (0, 0) ((J + K + 1 : ℕ) : ℤ) (p.1.val, p.2.val)) *
        unitSquareL2Inner h (qaFrameletPer n J (0, 0) ((J + K + 1 : ℕ) : ℤ) (p.1.val, p.2.val))) =
        ∑ p : Grid (2 ^ (J + (K + 1))),
          unitSquareL2Inner g (scalingPer n (J + (K + 1)) p) *
          unitSquareL2Inner h (scalingPer n (J + (K + 1)) p) := by
      have hadd : J + K + 1 = J + (K + 1) := by omega
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [qaFrameletPer_zero_eq_scalingPer hn (by omega : J ≤ J + K + 1) p]
      rfl
    rw [hrhs] at hstep
    linarith

private lemma summable_mra_tail_sq {n J : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare)) :
    Summable fun j : ℕ ↦ ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
      unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 := by
  refine summable_of_sum_range_le (c := unitSquareL2NormSq f)
    (fun j ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun K ↦ ?_
  have htel := mra_telescoping_range (J := J) hn K hf hf
  simp_rw [← sq] at htel
  rw [htel]
  have h0 : 0 ≤ ∑ k : Grid (2 ^ J), unitSquareL2Inner f (scalingPer n J k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sq_scalingPer_le_normSq (m := J + K) hn hf]

private lemma unitSquareL2Inner_sq_le_mul {g h : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict unitSquare))
    (hh : MemLp h 2 (volume.restrict unitSquare)) :
    unitSquareL2Inner g h ^ 2 ≤ unitSquareL2NormSq g * unitSquareL2NormSq h := by
  have hquad : ∀ t : ℝ, 0 ≤ unitSquareL2NormSq g + 2 * t * unitSquareL2Inner g h +
      t ^ 2 * unitSquareL2NormSq h := fun t ↦ by
    have hnonneg : 0 ≤ unitSquareL2NormSq (fun x ↦ g x + t * h x) := unitSquareL2NormSq_nonneg _
    have hexp : unitSquareL2NormSq (fun x ↦ g x + t * h x) =
        unitSquareL2NormSq g + 2 * t * unitSquareL2Inner g h + t ^ 2 * unitSquareL2NormSq h := by
      rw [unitSquareL2NormSq_def, unitSquareL2NormSq_def, unitSquareL2Inner_def,
        unitSquareL2NormSq_def]
      have h1 : Integrable (fun x ↦ g x ^ 2) (volume.restrict unitSquare) := hg.integrable_sq
      have hmul : Integrable (fun x ↦ g x * h x) (volume.restrict unitSquare) := by
        simpa only [Pi.mul_def] using hg.integrable_mul hh
      have h2 : Integrable (fun x ↦ 2 * t * (g x * h x)) (volume.restrict unitSquare) :=
        hmul.const_mul (2 * t)
      have h12 : Integrable (fun x ↦ g x ^ 2 + 2 * t * (g x * h x))
          (volume.restrict unitSquare) := h1.add h2
      have h3 : Integrable (fun x ↦ t ^ 2 * h x ^ 2) (volume.restrict unitSquare) :=
        hh.integrable_sq.const_mul (t ^ 2)
      have hfun : (fun x ↦ (g x + t * h x) ^ 2) =
          fun x ↦ (g x ^ 2 + 2 * t * (g x * h x)) + t ^ 2 * h x ^ 2 := by ext x; ring
      rw [hfun, integral_add h12 h3, integral_add h1 h2,
        integral_const_mul, integral_const_mul]
    linarith
  by_cases h0 : unitSquareL2NormSq h = 0
  · have hb : unitSquareL2Inner g h = 0 := by
      by_contra hne
      have hbad := hquad (-(unitSquareL2NormSq g + 1) / (2 * unitSquareL2Inner g h))
      rw [h0, mul_zero, add_zero] at hbad
      have hcancel : 2 * (-(unitSquareL2NormSq g + 1) / (2 * unitSquareL2Inner g h)) *
          unitSquareL2Inner g h = -(unitSquareL2NormSq g + 1) := by
        field_simp [hne]
      linarith
    rw [hb, h0]; norm_num
  · have hpos : 0 < unitSquareL2NormSq h :=
      lt_of_le_of_ne (unitSquareL2NormSq_nonneg h) (Ne.symm h0)
    have hmin := hquad (-unitSquareL2Inner g h / unitSquareL2NormSq h)
    have hmul := mul_nonneg hmin hpos.le
    have hsimp : (unitSquareL2NormSq g +
        2 * (-unitSquareL2Inner g h / unitSquareL2NormSq h) * unitSquareL2Inner g h +
        (-unitSquareL2Inner g h / unitSquareL2NormSq h) ^ 2 * unitSquareL2NormSq h) *
        unitSquareL2NormSq h =
        unitSquareL2NormSq g * unitSquareL2NormSq h - unitSquareL2Inner g h ^ 2 := by
      field_simp [hpos.ne']; ring
    linarith

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s a b

/-- Periodized Parseval tail bound for the cardinal B-spline quasi-interpolant $f_J$:
$\|f - f_J\|_{L_2(\Omega)}^2 \le \sum_{l = J}^{\infty} \sum_{\mathbf{k} \in \mathrm{Grid}(2^l)}
\sum_{\boldsymbol{\alpha} \ne \mathbf{0}}
|\langle f, \psi_{\boldsymbol{\alpha}, l, \mathbf{k}}^{\mathrm{per}} \rangle_{L_2(\Omega)}|^2$. -/
theorem mra_approx_error_le_tail_sq {n J : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare)) :
    unitSquareL2NormSq (fun x ↦ f x - interpFunction n J (sampledImage n J f) x) ≤
      ∑' j : ℕ, ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
        unitSquareL2Inner f
          (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 := by
  let _ := isFiniteMeasure_restrict_unitSquare
  let h : ℝ × ℝ → ℝ := fun x ↦ f x - interpFunction n J (sampledImage n J f) x
  have hh : MemLp h 2 (volume.restrict unitSquare) :=
    hf.sub (memLp_interpFunction_cb hn (sampledImage n J f))
  set T : ℝ := ∑' j : ℕ, ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
    unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2
  have hT_nonneg : 0 ≤ T :=
    tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ∀ K : ℕ,
      (unitSquareL2Inner
        (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x -
          interpFunction n J (sampledImage n J f) x) h) ^ 2 ≤
        T * unitSquareL2NormSq h := fun K ↦ by
    have hdiff_inner :
        unitSquareL2Inner
          (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x -
            interpFunction n J (sampledImage n J f) x) h =
        unitSquareL2Inner (interpFunction n (J + K) (sampledImage n (J + K) f)) h -
          unitSquareL2Inner (interpFunction n J (sampledImage n J f)) h := by
      rw [unitSquareL2Inner_def, unitSquareL2Inner_def, unitSquareL2Inner_def]
      have h1 : Integrable (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x * h x)
          (volume.restrict unitSquare) := by
        simpa only [Pi.mul_def] using
          (memLp_interpFunction_cb hn (sampledImage n (J + K) f)).integrable_mul hh
      have h2 : Integrable (fun x ↦ interpFunction n J (sampledImage n J f) x * h x)
          (volume.restrict unitSquare) := by
        simpa only [Pi.mul_def] using
          (memLp_interpFunction_cb hn (sampledImage n J f)).integrable_mul hh
      rw [show (fun x ↦ (interpFunction n (J + K) (sampledImage n (J + K) f) x -
          interpFunction n J (sampledImage n J f) x) * h x) =
          fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x * h x -
            interpFunction n J (sampledImage n J f) x * h x from by ext x; ring,
        integral_sub h1 h2]
    rw [hdiff_inner, unitSquareL2Inner_interp_sampledImage hn hh,
      unitSquareL2Inner_interp_sampledImage hn hh, ← mra_telescoping_range hn K hf hh]
    let A : ℕ → ℝ := fun j ↦ Real.sqrt (∑ k : Grid (2 ^ (J + j)),
      ∑ α : BandIdx n with α ≠ (0, 0),
        unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2)
    let B : ℕ → ℝ := fun j ↦ Real.sqrt (∑ k : Grid (2 ^ (J + j)),
      ∑ α : BandIdx n with α ≠ (0, 0),
        unitSquareL2Inner h (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2)
    have hstep_cs : ∀ j : ℕ,
        |∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
          unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) *
          unitSquareL2Inner h (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))| ≤
          A j * B j := fun j ↦ by
      have hprod_cs : (∑ p ∈ (Finset.univ : Finset (Grid (2 ^ (J + j)))) ×ˢ
            (Finset.univ.filter (fun α : BandIdx n ↦ α ≠ (0, 0))),
          unitSquareL2Inner f
            (qaFrameletPer n J p.2 ((J + j : ℕ) : ℤ) (p.1.1.val, p.1.2.val)) *
          unitSquareL2Inner h
            (qaFrameletPer n J p.2 ((J + j : ℕ) : ℤ) (p.1.1.val, p.1.2.val))) ^ 2 ≤
          (∑ p ∈ (Finset.univ : Finset (Grid (2 ^ (J + j)))) ×ˢ
            (Finset.univ.filter (fun α : BandIdx n ↦ α ≠ (0, 0))),
            unitSquareL2Inner f
              (qaFrameletPer n J p.2 ((J + j : ℕ) : ℤ) (p.1.1.val, p.1.2.val)) ^ 2) *
          (∑ p ∈ (Finset.univ : Finset (Grid (2 ^ (J + j)))) ×ˢ
            (Finset.univ.filter (fun α : BandIdx n ↦ α ≠ (0, 0))),
            unitSquareL2Inner h
              (qaFrameletPer n J p.2 ((J + j : ℕ) : ℤ) (p.1.1.val, p.1.2.val)) ^ 2) :=
        sum_mul_le_sqrt_mul_sqrt _ _ _
      simp_rw [Finset.sum_product] at hprod_cs
      have hnonneg1 : 0 ≤ ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
          unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnonneg2 : 0 ≤ ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
          unitSquareL2Inner h (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have habs := Real.sqrt_le_sqrt hprod_cs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hnonneg1] at habs
      exact habs
    have houter : (∑ j ∈ Finset.range K, ∑ k : Grid (2 ^ (J + j)),
        ∑ α : BandIdx n with α ≠ (0, 0),
          unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) *
          unitSquareL2Inner h (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))) ^ 2 ≤
        (∑ j ∈ Finset.range K, A j ^ 2) * (∑ j ∈ Finset.range K, B j ^ 2) := by
      have hle_sum : |∑ j ∈ Finset.range K, ∑ k : Grid (2 ^ (J + j)),
          ∑ α : BandIdx n with α ≠ (0, 0),
            unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) *
            unitSquareL2Inner h (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))| ≤
          ∑ j ∈ Finset.range K, A j * B j :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hstep_cs j)
      calc (∑ j ∈ Finset.range K, _ ) ^ 2
          = |∑ j ∈ Finset.range K, _| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j ∈ Finset.range K, A j * B j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle_sum 2
        _ ≤ (∑ j ∈ Finset.range K, A j ^ 2) * (∑ j ∈ Finset.range K, B j ^ 2) :=
            sum_mul_le_sqrt_mul_sqrt _ A B
    have hA_sq : ∑ j ∈ Finset.range K, A j ^ 2 ≤ T := by
      have hrew : ∀ j : ℕ, A j ^ 2 = ∑ k : Grid (2 ^ (J + j)),
          ∑ α : BandIdx n with α ≠ (0, 0),
            unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 :=
        fun j ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp_rw [hrew]
      exact (summable_mra_tail_sq hn hf).sum_le_tsum (Finset.range K) fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB_sq : ∑ j ∈ Finset.range K, B j ^ 2 ≤ unitSquareL2NormSq h := by
      have hrew : ∀ j : ℕ, B j ^ 2 = ∑ k : Grid (2 ^ (J + j)),
          ∑ α : BandIdx n with α ≠ (0, 0),
            unitSquareL2Inner h (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 :=
        fun j ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp_rw [hrew]
      have htel := mra_telescoping_range (J := J) hn K hh hh
      simp_rw [← sq] at htel
      rw [htel]
      have h0 : 0 ≤ ∑ k : Grid (2 ^ J), unitSquareL2Inner h (scalingPer n J k) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sum_sq_scalingPer_le_normSq (m := J + K) hn hh]
    exact houter.trans (mul_le_mul hA_sq hB_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hT_nonneg)
  have htend : Filter.Tendsto
      (fun K : ℕ ↦ unitSquareL2Inner
        (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x -
          interpFunction n J (sampledImage n J f) x) h)
      Filter.atTop (𝓝 (unitSquareL2NormSq h)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL2 := (tendsto_interpFunction_sampledImage_L2 hn hf).comp
      (Filter.tendsto_add_atTop_nat J)
    rw [Metric.tendsto_atTop] at hL2
    have hδ : 0 < ε ^ 2 / (unitSquareL2NormSq h + 1) := by
      have : 0 ≤ unitSquareL2NormSq h := unitSquareL2NormSq_nonneg h
      positivity
    obtain ⟨K₀, hK₀⟩ := hL2 (ε ^ 2 / (unitSquareL2NormSq h + 1)) hδ
    refine ⟨K₀, fun K hK ↦ ?_⟩
    have hK_lt := hK₀ K hK
    simp only [Function.comp_apply, Real.dist_eq, sub_zero,
      abs_of_nonneg (unitSquareL2NormSq_nonneg _)] at hK_lt
    have hrew_jk : ∀ a b : ℕ, a = b →
        unitSquareL2NormSq (fun x ↦ interpFunction n a (sampledImage n a f) x - f x) =
        unitSquareL2NormSq (fun x ↦ interpFunction n b (sampledImage n b f) x - f x) := by
      rintro a _ rfl; rfl
    have hK_lt' : unitSquareL2NormSq
        (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) <
        ε ^ 2 / (unitSquareL2NormSq h + 1) := by
      rwa [hrew_jk (K + J) (J + K) (Nat.add_comm K J)] at hK_lt
    have hsub_eq : unitSquareL2Inner
        (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x -
          interpFunction n J (sampledImage n J f) x) h - unitSquareL2NormSq h =
        unitSquareL2Inner
          (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) h := by
      rw [unitSquareL2Inner_def, unitSquareL2NormSq_def, unitSquareL2Inner_def]
      have h1 : Integrable
          (fun x ↦ (interpFunction n (J + K) (sampledImage n (J + K) f) x -
            interpFunction n J (sampledImage n J f) x) * h x) (volume.restrict unitSquare) := by
        simpa only [Pi.mul_def, Pi.sub_apply] using
          ((memLp_interpFunction_cb hn (sampledImage n (J + K) f)).sub
            (memLp_interpFunction_cb hn (sampledImage n J f))).integrable_mul hh
      have h2 : Integrable (fun x ↦ h x ^ 2) (volume.restrict unitSquare) := hh.integrable_sq
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [h]; ring
    rw [Real.dist_eq, hsub_eq]
    have hcs := unitSquareL2Inner_sq_le_mul
      ((memLp_interpFunction_cb hn (sampledImage n (J + K) f)).sub hf) hh
    have hsq_lt : unitSquareL2Inner
        (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) h ^ 2 < ε ^ 2 := by
      calc unitSquareL2Inner
            (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) h ^ 2
          ≤ unitSquareL2NormSq
              (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) *
              unitSquareL2NormSq h := hcs
        _ ≤ unitSquareL2NormSq
              (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) *
              (unitSquareL2NormSq h + 1) := by
            have := unitSquareL2NormSq_nonneg
              (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x)
            nlinarith
        _ < (ε ^ 2 / (unitSquareL2NormSq h + 1)) * (unitSquareL2NormSq h + 1) :=
            mul_lt_mul_of_pos_right hK_lt' (by linarith [unitSquareL2NormSq_nonneg h])
        _ = ε ^ 2 := by
            have hne : unitSquareL2NormSq h + 1 ≠ 0 := by linarith [unitSquareL2NormSq_nonneg h]
            field_simp [hne]
    nlinarith [sq_abs (unitSquareL2Inner
      (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) h),
      abs_nonneg (unitSquareL2Inner
        (fun x ↦ interpFunction n (J + K) (sampledImage n (J + K) f) x - f x) h)]
  have hsq_lim : unitSquareL2NormSq h ^ 2 ≤ T * unitSquareL2NormSq h :=
    le_of_tendsto (htend.pow 2) (Filter.Eventually.of_forall hbound)
  by_cases h0 : unitSquareL2NormSq h = 0
  · exact h0.le.trans hT_nonneg
  · have hpos : 0 < unitSquareL2NormSq h :=
      lt_of_le_of_ne (unitSquareL2NormSq_nonneg h) (Ne.symm h0)
    nlinarith

/-! ### 2. $L_\infty$-$L_1$ Framelet Coefficient Bound and Exponential Decay Rate -/

private lemma measurePreserving_add_right_prod (c : ℝ × ℝ) :
    MeasurePreserving (fun x : ℝ × ℝ ↦ (x.1 + c.1, x.2 + c.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right (volume : Measure ℝ) c.1).prod
    (measurePreserving_add_right (volume : Measure ℝ) c.2)

private lemma measurableEmbedding_add_right_prod (c : ℝ × ℝ) :
    MeasurableEmbedding (fun x : ℝ × ℝ ↦ (x.1 + c.1, x.2 + c.2)) :=
  (Homeomorph.addRight c).measurableEmbedding

private lemma map_affine1D_volume {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Measure.map (fun t : ℝ ↦ a * t - b) volume = ENNReal.ofReal |a⁻¹| • volume := by
  have hm : Measurable (fun t : ℝ ↦ a * t - b) :=
    (measurable_const.mul measurable_id).sub measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul]
  have hpre : (fun t : ℝ ↦ a * t - b) ⁻¹' s =
      (fun t : ℝ ↦ a * t) ⁻¹' ((fun y : ℝ ↦ y - b) ⁻¹' s) := rfl
  rw [hpre, Real.volume_preimage_mul_left ha,
    (measurePreserving_sub_right (volume : Measure ℝ) b).measure_preimage hs.nullMeasurableSet]

private lemma measurePreserving_affine2D {a : ℝ} (ha : a ≠ 0) (c : ℝ × ℝ) :
    MeasurePreserving (fun x : ℝ × ℝ ↦ (a * x.1 - c.1, a * x.2 - c.2)) volume
      ((ENNReal.ofReal |a⁻¹| * ENNReal.ofReal |a⁻¹|) • volume) := by
  have hm1 : Measurable (fun t : ℝ ↦ a * t - c.1) :=
    (measurable_const.mul measurable_id).sub measurable_const
  have hm2 : Measurable (fun t : ℝ ↦ a * t - c.2) :=
    (measurable_const.mul measurable_id).sub measurable_const
  refine ⟨hm1.prodMap hm2, ?_⟩
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map (fun t : ℝ ↦ a * t - c.1) (fun t : ℝ ↦ a * t - c.2))
      (volume.prod volume) = _
  rw [← Measure.map_prod_map volume volume hm1 hm2,
    map_affine1D_volume ha c.1, map_affine1D_volume ha c.2,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

private lemma measurableEmbedding_affine2D {a : ℝ} (ha : a ≠ 0) (c : ℝ × ℝ) :
    MeasurableEmbedding (fun x : ℝ × ℝ ↦ (a * x.1 - c.1, a * x.2 - c.2)) := by
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun x ↦ (a * x.1 - c.1, a * x.2 - c.2)
      invFun := fun y ↦ (a⁻¹ * (y.1 + c.1), a⁻¹ * (y.2 + c.2))
      left_inv := fun ⟨x₁, x₂⟩ ↦ by ext <;> dsimp <;> field_simp [ha] <;> ring
      right_inv := fun ⟨y₁, y₂⟩ ↦ by ext <;> dsimp <;> field_simp [ha] <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.measurableEmbedding

private lemma integrable_comp_affine2D {g : ℝ × ℝ → ℝ} (hg : Integrable g volume)
    {a : ℝ} (ha : a ≠ 0) (c : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ g (a * x.1 - c.1, a * x.2 - c.2)) volume := by
  have hmp := measurePreserving_affine2D ha c
  have hemb := measurableEmbedding_affine2D ha c
  exact (hmp.integrable_comp_emb hemb).mpr
    (hg.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

private lemma integral_comp_affine2D {g : ℝ × ℝ → ℝ} {a : ℝ} (ha : 0 < a) (c : ℝ × ℝ) :
    (∫ x : ℝ × ℝ, g (a * x.1 - c.1, a * x.2 - c.2)) = a⁻¹ * a⁻¹ * ∫ z : ℝ × ℝ, g z := by
  have hmp := measurePreserving_affine2D ha.ne' c
  have hemb := measurableEmbedding_affine2D ha.ne' c
  rw [hmp.integral_comp hemb g, integral_smul_measure, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr ha), smul_eq_mul]

private lemma integrable_framelet2D {n : ℕ} (hn : 1 ≤ n) (α : BandIdx n) :
    Integrable (framelet2D n α) volume := by
  rw [framelet2D_def]
  refine (integrable_finset_sum_cb _ fun r _ ↦ ?_).const_mul 4
  exact (integrable_comp_affine2D (integrable_cardinalBSpline2D hn) two_ne_zero
    ((r.1 : ℝ), (r.2 : ℝ))).const_mul (bsplineMask2D n α r)

private lemma exists_finset_support_qaFramelet {n J : ℕ} (hn : 1 ≤ n) (α : BandIdx n)
    {l : ℕ} (hl : J ≤ l) (k : ℤ × ℤ) :
    ∃ S : Finset (ℤ × ℤ), ∀ x ∈ unitSquare, ∀ m ∉ S,
      qaFramelet n J α (l : ℤ) k (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ)) = 0 := by
  let R : ℕ := ((bsplineMask2D n α).support.sup fun r ↦ max r.1.natAbs r.2.natAbs) + n + 1
  let B : ℤ := (R : ℤ) + max k.1.natAbs k.2.natAbs + 2
  refine ⟨Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B, fun x hx m hm ↦ ?_⟩
  have hJl : (J : ℤ) ≤ (l : ℤ) := Int.ofNat_le.mpr hl
  rw [qaFramelet_apply, ite_eq_left hJl, framelet2D_apply]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right 4 (Finset.sum_eq_zero fun r hr ↦ ?_))
  by_contra hne
  have hcb : cardinalBSpline2D n
      (2 * ((2 : ℝ) ^ (l : ℤ) * (x.1 + (m.1 : ℝ)) - (k.1 : ℝ)) - (r.1 : ℝ),
       2 * ((2 : ℝ) ^ (l : ℤ) * (x.2 + (m.2 : ℝ)) - (k.2 : ℝ)) - (r.2 : ℝ)) ≠ 0 :=
    right_ne_zero_of_mul hne
  have hI := mem_Ico_of_cardinalBSpline2D_ne_zero hn hcb
  have h2l_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (l : ℤ) := by
    rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ (l : ℤ) := by positivity
  have hr1 : |(r.1 : ℝ)| ≤ (R : ℝ) - (n : ℝ) - 1 := by
    have hle : r.1.natAbs ≤ (bsplineMask2D n α).support.sup fun r ↦ max r.1.natAbs r.2.natAbs :=
      le_trans (le_max_left _ _) (Finset.le_sup (f := fun r : ℤ × ℤ ↦ max r.1.natAbs r.2.natAbs) hr)
    have hr_cast : |(r.1 : ℝ)| = (r.1.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hr_cast]; dsimp only [R]; push_cast; linarith [Nat.cast_le (α := ℝ).mpr hle]
  have hr2 : |(r.2 : ℝ)| ≤ (R : ℝ) - (n : ℝ) - 1 := by
    have hle : r.2.natAbs ≤ (bsplineMask2D n α).support.sup fun r ↦ max r.1.natAbs r.2.natAbs :=
      le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun r : ℤ × ℤ ↦ max r.1.natAbs r.2.natAbs) hr)
    have hr_cast : |(r.2 : ℝ)| = (r.2.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hr_cast]; dsimp only [R]; push_cast; linarith [Nat.cast_le (α := ℝ).mpr hle]
  have hsn : (((n / 2 : ℕ) : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
  have hs0 : (0 : ℝ) ≤ (((n / 2 : ℕ) : ℤ) : ℝ) := by positivity
  have hbound_coord : ∀ (xi : ℝ) (mi ki ri : ℤ),
      xi ∈ Set.Ico (0 : ℝ) 1 → |(ri : ℝ)| ≤ (R : ℝ) - (n : ℝ) - 1 →
      -(((n / 2 : ℕ) : ℤ) : ℝ) ≤
        2 * ((2 : ℝ) ^ (l : ℤ) * (xi + (mi : ℝ)) - (ki : ℝ)) - (ri : ℝ) →
      2 * ((2 : ℝ) ^ (l : ℤ) * (xi + (mi : ℝ)) - (ki : ℝ)) - (ri : ℝ) <
        (n : ℝ) - (((n / 2 : ℕ) : ℤ) : ℝ) →
      |(ki : ℝ)| ≤ (max k.1.natAbs k.2.natAbs : ℝ) →
      mi ∈ Finset.Icc (-B) B := by
    intro xi mi ki ri hxi hri hlo hhi hki
    have h1 : |2 * ((2 : ℝ) ^ (l : ℤ) * (xi + (mi : ℝ)) - (ki : ℝ)) - (ri : ℝ)| ≤ (n : ℝ) + 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |2 * ((2 : ℝ) ^ (l : ℤ) * (xi + (mi : ℝ)) - (ki : ℝ))| ≤ (R : ℝ) := by
      have := abs_add_le (2 * ((2 : ℝ) ^ (l : ℤ) * (xi + (mi : ℝ)) - (ki : ℝ)) - (ri : ℝ)) (ri : ℝ)
      rw [sub_add_cancel] at this; linarith
    have h3 : (2 : ℝ) ^ (l : ℤ) * |xi + (mi : ℝ)| ≤ (R : ℝ) + |(ki : ℝ)| := by
      have hhalf : |(2 : ℝ) ^ (l : ℤ) * (xi + (mi : ℝ)) - (ki : ℝ)| ≤ (R : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2; linarith
      have htri := abs_add_le ((2 : ℝ) ^ (l : ℤ) * (xi + (mi : ℝ)) - (ki : ℝ)) (ki : ℝ)
      rw [sub_add_cancel, abs_mul, abs_of_pos h2l_pos] at htri
      linarith
    have h4 : |xi + (mi : ℝ)| ≤ (R : ℝ) + |(ki : ℝ)| := by
      nlinarith [abs_nonneg (xi + (mi : ℝ))]
    have h5 : |(mi : ℝ)| ≤ (B : ℝ) := by
      have hmi : |(mi : ℝ)| ≤ |xi + (mi : ℝ)| + |xi| := by
        have h' := abs_add_le (xi + (mi : ℝ)) (-xi)
        rw [add_neg_cancel_comm, abs_neg] at h'
        exact h'
      have hxi_abs : |xi| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      have hB : (B : ℝ) = (R : ℝ) + (max k.1.natAbs k.2.natAbs : ℝ) + 2 := by
        dsimp only [B]
        rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_ofNat]
        norm_cast
      linarith
    rw [Finset.mem_Icc]
    have h5' := abs_le.mp h5
    exact ⟨by exact_mod_cast h5'.1, by exact_mod_cast h5'.2⟩
  rw [unitSquare_def, Set.mem_prod] at hx
  have hk1 : |(k.1 : ℝ)| ≤ (max k.1.natAbs k.2.natAbs : ℝ) := by
    rw [show |(k.1 : ℝ)| = (k.1.natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
    exact_mod_cast le_max_left k.1.natAbs k.2.natAbs
  have hk2 : |(k.2 : ℝ)| ≤ (max k.1.natAbs k.2.natAbs : ℝ) := by
    rw [show |(k.2 : ℝ)| = (k.2.natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
    exact_mod_cast le_max_right k.1.natAbs k.2.natAbs
  exact hm (Finset.mem_product.mpr
    ⟨hbound_coord x.1 m.1 k.1 r.1 hx.1 hr1 hI.1.1 hI.1.2 hk1,
     hbound_coord x.2 m.2 k.2 r.2 hx.2 hr2 hI.2.1 hI.2.2 hk2⟩)

/-- $L_\infty$-$L_1$ framelet coefficient bound at scales $l \ge J$: if $f(\mathbf{x}) \in [0, M]$
a.e. on $\Omega$, then $|\langle f, \psi_{\boldsymbol{\alpha}, l, \mathbf{k}}^{\mathrm{per}}
\rangle_{L_2(\Omega)}| \le 2^{-l} M \|\psi_{\boldsymbol{\alpha}}\|_{L_1(\mathbb{R}^2)}$. -/
theorem inner_qaFrameletPer_le {n J : ℕ} (hn : 1 ≤ n) (α : BandIdx n) {l : ℕ} (hl : J ≤ l)
    (k : ℤ × ℤ) {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hf_bdd : ∀ᵐ x ∂(volume.restrict unitSquare), f x ∈ Set.Icc 0 M) :
    |unitSquareL2Inner f (qaFrameletPer n J α (l : ℤ) k)| ≤
      (2 : ℝ) ^ (-(l : ℤ)) * M * ∫ x : ℝ × ℝ, |framelet2D n α x| := by
  let _ := isFiniteMeasure_restrict_unitSquare
  have hJl : (J : ℤ) ≤ (l : ℤ) := Int.ofNat_le.mpr hl
  let ψ : ℝ × ℝ → ℝ := qaFramelet n J α (l : ℤ) k
  have hψ_eq : ψ = fun y ↦ (2 : ℝ) ^ (l : ℤ) *
      framelet2D n α ((2 : ℝ) ^ (l : ℤ) * y.1 - (k.1 : ℝ),
        (2 : ℝ) ^ (l : ℤ) * y.2 - (k.2 : ℝ)) := by
    ext y; dsimp only [ψ]; rw [qaFramelet_apply, ite_eq_left hJl]
  have hψ_int : Integrable (fun y ↦ |ψ y|) volume := by
    have habs : (fun y ↦ |ψ y|) = fun y ↦ (2 : ℝ) ^ (l : ℤ) *
        |framelet2D n α ((2 : ℝ) ^ (l : ℤ) * y.1 - (k.1 : ℝ),
          (2 : ℝ) ^ (l : ℤ) * y.2 - (k.2 : ℝ))| := by
      ext y; rw [hψ_eq, abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
    rw [habs]
    exact (integrable_comp_affine2D (integrable_framelet2D hn α).abs
      (zpow_ne_zero _ two_ne_zero) ((k.1 : ℝ), (k.2 : ℝ))).const_mul _
  have hψ_L1 : (∫ y : ℝ × ℝ, |ψ y|) =
      (2 : ℝ) ^ (-(l : ℤ)) * ∫ z : ℝ × ℝ, |framelet2D n α z| := by
    have habs : (fun y ↦ |ψ y|) = fun y ↦ (2 : ℝ) ^ (l : ℤ) *
        |framelet2D n α ((2 : ℝ) ^ (l : ℤ) * y.1 - (k.1 : ℝ),
          (2 : ℝ) ^ (l : ℤ) * y.2 - (k.2 : ℝ))| := by
      ext y; rw [hψ_eq, abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
    rw [habs, integral_const_mul,
      integral_comp_affine2D (g := fun z ↦ |framelet2D n α z|) (zpow_pos zero_lt_two _)
        ((k.1 : ℝ), (k.2 : ℝ))]
    rw [zpow_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ two_ne_zero), one_mul]
  obtain ⟨S, hS⟩ := exists_finset_support_qaFramelet hn α hl k
  have hper_le : ∀ x ∈ unitSquare,
      |qaFrameletPer n J α (l : ℤ) k x| ≤ ∑ m ∈ S, |ψ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ))| := by
    intro x hx
    rw [qaFrameletPer_apply, periodizeUnit_def,
      (hasSum_sum_of_ne_finset_zero (hS x hx)).tsum_eq]
    exact Finset.abs_sum_le_sum_abs _ _
  have hper_int : Integrable (fun x ↦ |qaFrameletPer n J α (l : ℤ) k x|)
      (volume.restrict unitSquare) := by
    obtain ⟨B, _, hB⟩ := exists_bound_unitSquare_qaFrameletPer hn α (l : ℤ) k
    refine (integrable_const B).mono'
      (continuous_abs.measurable.comp
        (measurable_qaFrameletPer hn α (l : ℤ) k)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare_cb] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    exact hB x hx
  have hstep1 : |unitSquareL2Inner f (qaFrameletPer n J α (l : ℤ) k)| ≤
      M * ∫ x in unitSquare, |qaFrameletPer n J α (l : ℤ) k x| := by
    rw [unitSquareL2Inner_def, ← integral_const_mul]
    calc |∫ x in unitSquare, f x * qaFrameletPer n J α (l : ℤ) k x|
        = ‖∫ x in unitSquare, f x * qaFrameletPer n J α (l : ℤ) k x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in unitSquare, ‖f x * qaFrameletPer n J α (l : ℤ) k x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in unitSquare, M * |qaFrameletPer n J α (l : ℤ) k x| := by
          refine integral_mono_ae
            (integrable_mul_qaFrameletPer hn hf α (l : ℤ) k).norm
            (hper_int.const_mul M) ?_
          filter_upwards [hf_bdd] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
          exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
  let Q : ℤ × ℤ → Set (ℝ × ℝ) := fun m ↦
    Set.Ico (m.1 : ℝ) ((m.1 : ℝ) + 1) ×ˢ Set.Ico (m.2 : ℝ) ((m.2 : ℝ) + 1)
  have hQ_meas : ∀ m : ℤ × ℤ, MeasurableSet (Q m) :=
    fun _ ↦ measurableSet_Ico.prod measurableSet_Ico
  have hQ_disj : Set.PairwiseDisjoint (S : Set (ℤ × ℤ)) Q := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    have hcoord : ∀ (a b : ℤ) (t : ℝ),
        t ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1) → t ∈ Set.Ico (b : ℝ) ((b : ℝ) + 1) → a = b := by
      intro a b t ha hb
      by_contra hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith [ha.2, hb.1]
      · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith [hb.2, ha.1]
    exact hne (Prod.ext (hcoord m₁.1 m₂.1 x.1 hx1.1 hx2.1) (hcoord m₁.2 m₂.2 x.2 hx1.2 hx2.2))
  have hshift_int : ∀ m : ℤ × ℤ,
      Integrable (fun x : ℝ × ℝ ↦ |ψ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ))|) volume := fun m ↦
    ((measurePreserving_add_right_prod ((m.1 : ℝ), (m.2 : ℝ))).integrable_comp_emb
      (measurableEmbedding_add_right_prod ((m.1 : ℝ), (m.2 : ℝ)))).mpr hψ_int
  have hshift_eq : ∀ m : ℤ × ℤ,
      (∫ x in unitSquare, |ψ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ))|) = ∫ y in Q m, |ψ y| := by
    intro m
    have hpre : (fun x : ℝ × ℝ ↦ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ))) ⁻¹' Q m = unitSquare := by
      ext ⟨x₁, x₂⟩
      simp only [Set.mem_preimage, Q, unitSquare_def, Set.mem_prod, Set.mem_Ico]
      constructor <;> intro h <;> constructor <;> constructor <;>
        linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    have hmp := measurePreserving_add_right_prod ((m.1 : ℝ), (m.2 : ℝ))
    have hset := hmp.setIntegral_preimage_emb
      (measurableEmbedding_add_right_prod ((m.1 : ℝ), (m.2 : ℝ)))
      (fun y ↦ |ψ y|) (Q m)
    rw [hpre] at hset
    exact hset
  have hstep2 : (∫ x in unitSquare, |qaFrameletPer n J α (l : ℤ) k x|) ≤ ∫ y : ℝ × ℝ, |ψ y| := by
    calc (∫ x in unitSquare, |qaFrameletPer n J α (l : ℤ) k x|)
        ≤ ∫ x in unitSquare, ∑ m ∈ S, |ψ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ))| := by
          refine setIntegral_mono_on hper_int
            (integrable_finset_sum_cb S fun m _ ↦ (hshift_int m).integrableOn)
            measurableSet_unitSquare_cb hper_le
      _ = ∑ m ∈ S, ∫ x in unitSquare, |ψ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ))| :=
          integral_finset_sum_cb S fun m _ ↦ (hshift_int m).integrableOn
      _ = ∑ m ∈ S, ∫ y in Q m, |ψ y| := Finset.sum_congr rfl fun m _ ↦ hshift_eq m
      _ = ∫ y in (⋃ m ∈ S, Q m), |ψ y| :=
          (integral_biUnion_finset S (fun m _ ↦ hQ_meas m) hQ_disj
            fun m _ ↦ hψ_int.integrableOn).symm
      _ ≤ ∫ y : ℝ × ℝ, |ψ y| :=
          setIntegral_le_integral hψ_int (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  calc |unitSquareL2Inner f (qaFrameletPer n J α (l : ℤ) k)|
      ≤ M * ∫ x in unitSquare, |qaFrameletPer n J α (l : ℤ) k x| := hstep1
    _ ≤ M * ∫ y : ℝ × ℝ, |ψ y| := mul_le_mul_of_nonneg_left hstep2 hM
    _ = (2 : ℝ) ^ (-(l : ℤ)) * M * ∫ z : ℝ × ℝ, |framelet2D n α z| := by rw [hψ_L1]; ring

/-- Exponential quasi-interpolant approximation rate from the wavelet frame decay condition:
$\|f - f_J\|_{L_2(\Omega)}^2 \le C_f M (\max_{\boldsymbol{\alpha} \in \mathbb{B}}
\|\psi_{\boldsymbol{\alpha}}\|_{L_1(\mathbb{R}^2)}) 2^{-(\beta + 1)J}$. -/
theorem mra_approx_error_le_decay {n J L : ℕ} (hn : 1 ≤ n) {β M : ℝ}
    (hβ : -1 ≤ β) (hM : 0 ≤ M) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hf_bdd : ∀ᵐ x ∂(volume.restrict unitSquare), f x ∈ Set.Icc 0 M)
    (hf_dec : WaveletDecaySummable n J L β f) :
    unitSquareL2NormSq (fun x ↦ f x - interpFunction n J (sampledImage n J f) x) ≤
      waveletDecayNorm n J L β f * M * maxHighPassFrameletL1Norm n *
        (2 : ℝ) ^ (-(β + 1) * (J : ℝ)) := by
  let C : ℝ := M * maxHighPassFrameletL1Norm n * (2 : ℝ) ^ (-(β + 1) * (J : ℝ))
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg hM maxHighPassFrameletL1Norm_nonneg) (by positivity)
  let a : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (β * (((m : ℤ) + (J : ℤ) - (L : ℤ) : ℤ) : ℝ)) *
    ∑ k : Grid (2 ^ (max ((m : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat),
      ∑ α : BandIdx n with α ≠ (0, 0),
        |unitSquareL2Inner f (qaFrameletPer n J α
          ((m : ℤ) + (J : ℤ) - (L : ℤ)) (k.1.val, k.2.val))|
  have ha_nonneg : ∀ m : ℕ, 0 ≤ a m := fun _ ↦
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have ha_shift : ∀ j : ℕ, a (L + j) = (2 : ℝ) ^ (β * ((J + j : ℕ) : ℝ)) *
      ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
        |unitSquareL2Inner f
          (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))| := fun j ↦ by
    dsimp only [a]
    have hidx : ((L + j : ℕ) : ℤ) + (J : ℤ) - (L : ℤ) = ((J + j : ℕ) : ℤ) := by omega
    have hmax : (max (((L + j : ℕ) : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat = J + j := by
      rw [hidx, max_eq_left (by omega : (J : ℤ) ≤ ((J + j : ℕ) : ℤ))]; exact Int.toNat_natCast _
    have hsum_cast : ∀ (K : ℕ), K = J + j →
        (∑ k : Grid (2 ^ K), ∑ α : BandIdx n with α ≠ (0, 0),
          |unitSquareL2Inner f
            (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))|) =
        ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
          |unitSquareL2Inner f
            (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))| := by
      rintro K rfl; rfl
    simp_rw [hidx]
    rw [hsum_cast _ hmax]
    rfl
  have hterm_le : ∀ j : ℕ,
      (∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
        unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2) ≤
      C * a (L + j) := fun j ↦ by
    rw [ha_shift j]
    have hexp : (2 : ℝ) ^ (-((J + j : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-(β + 1) * (J : ℝ)) * (2 : ℝ) ^ (β * ((J + j : ℕ) : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add zero_lt_two]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    calc (∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
            unitSquareL2Inner f (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2)
        ≤ ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
            ((2 : ℝ) ^ (-((J + j : ℕ) : ℤ)) * M * maxHighPassFrameletL1Norm n) *
              |unitSquareL2Inner f
                (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))| := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun α hα ↦ ?_
          have hαne : α ≠ (0, 0) := (Finset.mem_filter.mp hα).2
          have hL1_le : ∫ x : ℝ × ℝ, |framelet2D n α x| ≤ maxHighPassFrameletL1Norm n :=
            le_maxHighPassFrameletL1Norm hn hαne
          have hinner := (inner_qaFrameletPer_le hn α (Nat.le_add_right J j)
            (k.1.val, k.2.val) hM hf hf_bdd).trans
            (mul_le_mul_of_nonneg_left hL1_le (mul_nonneg (by positivity) hM))
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right hinner (abs_nonneg _)
      _ = ((2 : ℝ) ^ (-((J + j : ℕ) : ℤ)) * M * maxHighPassFrameletL1Norm n) *
            ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
              |unitSquareL2Inner f
                (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (C * (2 : ℝ) ^ (β * ((J + j : ℕ) : ℝ))) *
            ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
              |unitSquareL2Inner f
                (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val))| := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          calc (2 : ℝ) ^ (-((J + j : ℕ) : ℤ)) * M * maxHighPassFrameletL1Norm n
              = (2 : ℝ) ^ (-((J + j : ℕ) : ℤ)) * (M * maxHighPassFrameletL1Norm n) := by ring
            _ ≤ ((2 : ℝ) ^ (-(β + 1) * (J : ℝ)) * (2 : ℝ) ^ (β * ((J + j : ℕ) : ℝ))) *
                  (M * maxHighPassFrameletL1Norm n) :=
                mul_le_mul_of_nonneg_right hexp (mul_nonneg hM maxHighPassFrameletL1Norm_nonneg)
            _ = C * (2 : ℝ) ^ (β * ((J + j : ℕ) : ℝ)) := by dsimp only [C]; ring
      _ = C * ((2 : ℝ) ^ (β * ((J + j : ℕ) : ℝ)) * _) := by ring
  have ha_summable : Summable a := (waveletDecaySummable_iff n J L β f).mp hf_dec
  have hsum_shift : Summable fun j : ℕ ↦ a (L + j) := by
    simpa only [add_comm] using (summable_nat_add_iff L).mpr ha_summable
  have htsum_shift_le : (∑' j : ℕ, a (L + j)) ≤ ∑' m : ℕ, a m := by
    have hsplit := ha_summable.sum_add_tsum_nat_add L
    rw [show (∑' j : ℕ, a (L + j)) = ∑' j : ℕ, a (j + L) from tsum_congr fun j ↦ by rw [add_comm]]
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range L) ↦ ha_nonneg m]
  calc unitSquareL2NormSq (fun x ↦ f x - interpFunction n J (sampledImage n J f) x)
      ≤ ∑' j : ℕ, ∑ k : Grid (2 ^ (J + j)), ∑ α : BandIdx n with α ≠ (0, 0),
          unitSquareL2Inner f
            (qaFrameletPer n J α ((J + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 :=
        mra_approx_error_le_tail_sq hn hf
    _ ≤ ∑' j : ℕ, C * a (L + j) :=
        (summable_mra_tail_sq hn hf).tsum_le_tsum hterm_le (hsum_shift.mul_left C)
    _ = C * ∑' j : ℕ, a (L + j) := tsum_mul_left
    _ ≤ C * ∑' m : ℕ, a m := mul_le_mul_of_nonneg_left htsum_shift_le hC_nonneg
    _ = waveletDecayNorm n J L β f * M * maxHighPassFrameletL1Norm n *
          (2 : ℝ) ^ (-(β + 1) * (J : ℝ)) := by
        rw [waveletDecayNorm_def]; dsimp only [C, a]; ring

/-! ### 3. Asymptotic Restoration Error Bounds and Dense-Mesh Remark -/

/-- Resolution-, $L$-, $\rho$-, and $\eta$-independent discrete error constant
$\widetilde{c}$ for the asymptotic restoration bound. -/
noncomputable def theorem3DiscreteConst (n : ℕ) (β Cf M σMin CInf : ℝ) : ℝ :=
  2 * Real.sqrt 2 *
    theorem2Const (theorem2MinExponent M) β (bsplineTVConst n) Cf M σMin CInf

theorem theorem3DiscreteConst_def (n : ℕ) (β Cf M σMin CInf : ℝ) :
    theorem3DiscreteConst n β Cf M σMin CInf = 2 * Real.sqrt 2 *
      theorem2Const (theorem2MinExponent M) β (bsplineTVConst n) Cf M σMin CInf := by rfl

/-- Resolution-, $L$-, $\rho$-, and $\eta$-independent constant $C_1 = 2 n^2 \widetilde{c}$
in the continuous $L_2([0, 1)^2)$ restoration error bound. -/
noncomputable def theorem3Const1 (n : ℕ) (β Cf M σMin CInf : ℝ) : ℝ :=
  2 * (n : ℝ) ^ 2 * theorem3DiscreteConst n β Cf M σMin CInf

theorem theorem3Const1_def (n : ℕ) (β Cf M σMin CInf : ℝ) :
    theorem3Const1 n β Cf M σMin CInf =
      2 * (n : ℝ) ^ 2 * theorem3DiscreteConst n β Cf M σMin CInf := by rfl

/-- Resolution-, $L$-, $\rho$-, and $\eta$-independent noise prefactor
$C_2 = \frac{32}{3} \sigma_{\min}^{-2} n^2$. -/
noncomputable def theorem3Const2 (n : ℕ) (σMin : ℝ) : ℝ :=
  (32 / 3 : ℝ) * σMin ^ (-2 : ℤ) * (n : ℝ) ^ 2

theorem theorem3Const2_def (n : ℕ) (σMin : ℝ) :
    theorem3Const2 n σMin = (32 / 3 : ℝ) * σMin ^ (-2 : ℤ) * (n : ℝ) ^ 2 := by rfl

/-- Resolution-, $L$-, $\rho$-, and $\eta$-independent MRA approximation prefactor
$C_3 = 2 C_f M \max_{\boldsymbol{\alpha} \in \mathbb{B}} \|\psi_{\boldsymbol{\alpha}}
\|_{L_1(\mathbb{R}^2)}$. -/
noncomputable def theorem3Const3 (n : ℕ) (Cf M : ℝ) : ℝ := 2 * Cf * M * maxHighPassFrameletL1Norm n

theorem theorem3Const3_def (n : ℕ) (Cf M : ℝ) :
    theorem3Const3 n Cf M = 2 * Cf * M * maxHighPassFrameletL1Norm n := by rfl

theorem theorem3DiscreteConst_pos (n : ℕ) (β Cf : ℝ) {M σMin CInf : ℝ}
    (hM : 0 < M) (hσ : 0 < σMin) (hCInf : 0 < CInf) :
    0 < theorem3DiscreteConst n β Cf M σMin CInf := by
  rw [theorem3DiscreteConst_def, theorem2Const_def]
  have _ : 0 ≤ Real.sqrt (5 * (4 * theorem2MinExponent M + max (1 - β) 1) *
      max (bsplineTVConst n * Cf) 1 * (1 + max (bsplineTVConst n * Cf) 1)) := Real.sqrt_nonneg _
  positivity

theorem theorem3Const1_pos {n : ℕ} (hn : 1 ≤ n) (β Cf : ℝ) {M σMin CInf : ℝ}
    (hM : 0 < M) (hσ : 0 < σMin) (hCInf : 0 < CInf) :
    0 < theorem3Const1 n β Cf M σMin CInf := by
  rw [theorem3Const1_def]; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hn_pos))
    (theorem3DiscreteConst_pos n β Cf hM hσ hCInf)

theorem theorem3Const2_pos {n : ℕ} (hn : 1 ≤ n) {σMin : ℝ} (hσ : 0 < σMin) :
    0 < theorem3Const2 n σMin := by
  rw [theorem3Const2_def]; have _ : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : (0 : ℝ) < σMin ^ (-2 : ℤ) := zpow_pos hσ _; positivity

theorem theorem3Const3_nonneg (n : ℕ) {Cf M : ℝ} (hCf : 0 ≤ Cf) (hM : 0 ≤ M) :
    0 ≤ theorem3Const3 n Cf M := by
  rw [theorem3Const3_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCf) hM) maxHighPassFrameletL1Norm_nonneg

private lemma unitSquareL2NormSq_add_le_two_mul {u v : ℝ × ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict unitSquare))
    (hv : MemLp v 2 (volume.restrict unitSquare)) :
    unitSquareL2NormSq (fun x ↦ u x + v x) ≤
      2 * unitSquareL2NormSq u + 2 * unitSquareL2NormSq v := by
  rw [unitSquareL2NormSq_def, unitSquareL2NormSq_def, unitSquareL2NormSq_def]
  calc ∫ x in unitSquare, (u x + v x) ^ 2
      ≤ ∫ x in unitSquare, 2 * u x ^ 2 + 2 * v x ^ 2 := integral_mono (hu.add hv).integrable_sq
        ((hu.integrable_sq.const_mul 2).add (hv.integrable_sq.const_mul 2)) fun x ↦ by
          nlinarith [sq_nonneg (u x - v x)]
    _ = 2 * (∫ x in unitSquare, u x ^ 2) + 2 * (∫ x in unitSquare, v x ^ 2) := by
        rw [integral_add (hu.integrable_sq.const_mul 2) (hv.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]

/-- Asymptotic discrete and continuous $L_2([0, 1)^2)$ restoration error bounds:
for a tensor-product B-spline wavelet frame transform of order $n \ge 1$ with $1 \le L \le J$
decomposition levels, weights $\lambda_{l,\boldsymbol{\alpha}}[\mathbf{k}] = 2^{\beta(J-l-1)}$,
and an underlying function $f \in L_2([0, 1)^2)$ with $f(\mathbf{x}) \in [0, M]$ a.e. and
wavelet frame decay norm $C_f = \mathrm{waveletDecayNorm} \le C_{\mathbf{f}}$, both the discrete
error bound and the continuous interpolated $L_2([0, 1)^2)$ error
bound hold with probability at least $1 - 2^{-2J}$ over uniform
$m$-element subsets $\boldsymbol{\Lambda} \subseteq \boldsymbol{\Omega}$. -/
theorem theorem3_asymptotic_approx {n J m L : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J) (hL1 : 1 ≤ L)
    (hLJ : L ≤ J) (hm1 : 1 ≤ m) (hm2 : m ≤ (2 ^ J) ^ 2) {β Cf M σMin CInf η : ℝ}
    (hβ : -1 ≤ β) (hM : 0 < M) {A : Matrix (Grid (2 ^ J)) (Grid (2 ^ J)) ℝ}
    (hA1 : AssumptionA1 A σMin CInf) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hf_bdd : ∀ᵐ x ∂(volume.restrict unitSquare), f x ∈ Set.Icc 0 M)
    (hf_dec : WaveletDecaySummable n J L β f)
    (hCf_le : waveletDecayNorm n J L β f ≤ Cf)
    {g uStar : Finset (Grid (2 ^ J)) → Grid (2 ^ J) → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
      sampledImage n J f ∈ FeasibleSet A Λ (g Λ) M η)
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
      IsWaveletFrameMinimizer (bsplineMask2D n) L (decayWeightLambda (n := n) J β)
        A Λ (g Λ) M η (uStar Λ)) :
    (1 - ((2 : ℝ) ^ (2 * J))⁻¹ ≤ uniformSubsetProb (2 ^ J) m (fun Λ ↦
      gridL2NormSq (uStar Λ - sampledImage n J f) / (2 : ℝ) ^ (2 * J) ≤
        theorem3DiscreteConst n β Cf M σMin CInf *
          ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) +
        (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2)) ∧
    (1 - ((2 : ℝ) ^ (2 * J))⁻¹ ≤ uniformSubsetProb (2 ^ J) m (fun Λ ↦
      unitSquareL2NormSq (fun x ↦ interpFunction n J (uStar Λ) x - f x) ≤
        theorem3Const1 n β Cf M σMin CInf *
          ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) +
        theorem3Const2 n σMin * η ^ 2 +
        theorem3Const3 n Cf M * (2 : ℝ) ^ (-(β + 1) * (J : ℝ)))) := by
  have hN : 2 ≤ 2 ^ J := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) hJ
  have hCf_nonneg : 0 ≤ Cf := (waveletDecayNorm_nonneg n J L β f).trans hCf_le
  have hA2 : AssumptionA2 L β (decayWeightLambda (n := n) J β) (fun l _ _ ↦ J - 1 - l) :=
    assumptionA2_decayWeightLambda hLJ β
  have hf_wav : weightedWaveletL1Norm (bsplineMask2D n) L (decayWeightLambda (n := n) J β)
      (sampledImage n J f) ≤ Cf * ((2 ^ J : ℕ) : ℝ) := by
    have hle := weightedWaveletL1Norm_sampledImage_le hn β hf hf_dec
    have hpow_cast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; rfl
    rw [hpow_cast] at hle ⊢
    exact hle.trans (mul_le_mul_of_nonneg_right hCf_le (pow_nonneg zero_le_two J))
  have hth2 := theorem2_discrete_error hN hm1 hm2 hn hL1 le_rfl hβ hM hCf_nonneg hA1 hA2
    hf_feas hf_wav huStar
  have hpow2 : (((2 ^ J : ℕ) : ℝ) ^ 2) = (2 : ℝ) ^ (2 * J) := by
    push_cast; rw [← pow_mul, mul_comm J 2]
  have hrate_eq :
      theorem2Const (theorem2MinExponent M) β (bsplineTVConst n) Cf M σMin CInf *
        ((m : ℝ) / ((2 ^ J : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) *
        (((2 ^ J : ℕ) : ℝ) ^ 2) ^ (-min (1 + β) 1 / 4) *
        Real.logb 2 (((2 ^ J : ℕ) : ℝ) ^ 2) ^ (3 / 2 : ℝ) =
      theorem3DiscreteConst n β Cf M σMin CInf *
        ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
        (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) := by
    rw [hpow2]
    have hlog : Real.logb 2 ((2 : ℝ) ^ (2 * J)) = 2 * (J : ℝ) := by
      rw [show (2 : ℝ) ^ (2 * J) = (2 : ℝ) ^ ((2 * J : ℕ) : ℝ) from (Real.rpow_natCast 2 _).symm,
        Real.logb_rpow zero_lt_two (by norm_num)]
      push_cast; rfl
    have hlog_rpow : (2 * (J : ℝ)) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 * (J : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg J),
        show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hexp : ((2 : ℝ) ^ (2 * J)) ^ (-min (1 + β) 1 / 4) =
        (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) := by
      rw [← Real.rpow_natCast 2 (2 * J), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; rw [min_div_div_right (by norm_num : (0 : ℝ) ≤ 2) (1 + β) 1]; push_cast; ring
    rw [hlog, hlog_rpow, hexp, theorem3DiscreteConst_def]; ring
  have hpart1 : 1 - ((2 : ℝ) ^ (2 * J))⁻¹ ≤ uniformSubsetProb (2 ^ J) m (fun Λ ↦
      gridL2NormSq (uStar Λ - sampledImage n J f) / (2 : ℝ) ^ (2 * J) ≤
        theorem3DiscreteConst n β Cf M σMin CInf *
          ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) +
        (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) := by
    rw [hpow2] at hth2
    refine hth2.trans (uniformSubsetProb_mono fun Λ _ hΛ ↦ ?_); rwa [← hpow2, hrate_eq, hpow2] at hΛ
  refine ⟨hpart1, hpart1.trans (uniformSubsetProb_mono fun Λ _ hΛ ↦ ?_)⟩
  have hinterp_sub : (fun x ↦ interpFunction n J (uStar Λ) x -
      interpFunction n J (sampledImage n J f) x) =
      interpFunction n J (uStar Λ - sampledImage n J f) := by
    ext x; simp only [interpFunction_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hsplit_L2 : unitSquareL2NormSq (fun x ↦ interpFunction n J (uStar Λ) x - f x) ≤
      2 * unitSquareL2NormSq (interpFunction n J (uStar Λ - sampledImage n J f)) +
      2 * unitSquareL2NormSq (fun x ↦ f x - interpFunction n J (sampledImage n J f) x) := by
    have hfun : (fun x ↦ interpFunction n J (uStar Λ) x - f x) =
        fun x ↦ interpFunction n J (uStar Λ - sampledImage n J f) x +
          (interpFunction n J (sampledImage n J f) x - f x) := by
      ext x; rw [← hinterp_sub]; ring
    have hswap : unitSquareL2NormSq (fun x ↦ interpFunction n J (sampledImage n J f) x - f x) =
        unitSquareL2NormSq (fun x ↦ f x - interpFunction n J (sampledImage n J f) x) := by
      simp only [unitSquareL2NormSq_def]
      exact setIntegral_congr_fun measurableSet_unitSquare_cb fun x _ ↦ by ring
    rw [hfun, ← hswap]
    exact unitSquareL2NormSq_add_le_two_mul
      (memLp_interpFunction_cb hn (uStar Λ - sampledImage n J f))
      ((memLp_interpFunction_cb hn (sampledImage n J f)).sub hf)
  have hadj : unitSquareL2NormSq (interpFunction n J (uStar Λ - sampledImage n J f)) ≤
      (n : ℝ) ^ 2 * (gridL2NormSq (uStar Λ - sampledImage n J f) / (2 : ℝ) ^ (2 * J)) := by
    have h := lemma3_adjoint_bessel (n := n) (J := J) hn (uStar Λ - sampledImage n J f)
    have heq : (fun x ↦ ∑ k : Grid (2 ^ J), (uStar Λ - sampledImage n J f) k *
        periodizeUnit (fun y ↦ cardinalBSpline2D n
          ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x) =
        interpFunction n J (uStar Λ - sampledImage n J f) :=
      (funext (interpFunction_def n J _)).symm
    rw [heq] at h; exact h.trans_eq (by ring)
  have hdec : unitSquareL2NormSq (fun x ↦ f x - interpFunction n J (sampledImage n J f) x) ≤
      Cf * M * maxHighPassFrameletL1Norm n * (2 : ℝ) ^ (-(β + 1) * (J : ℝ)) :=
    (mra_approx_error_le_decay hn hβ hM.le hf hf_bdd hf_dec).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf_le
        hM.le) maxHighPassFrameletL1Norm_nonneg) (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hΛ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)
  rw [theorem3Const1_def, theorem3Const2_def, theorem3Const3_def]; linarith

/-- Dense-mesh simplification of the continuous $L_2([0, 1)^2)$ restoration error bound: when
$-1 < \beta$, $0 < \eta$, and $J \ge -\frac{2 \log_2 \eta}{\beta + 1}$, we have
$2^{-(\beta + 1) J} \le \eta^2$ so the MRA approximation term is absorbed into $(C_2 + C_3)\eta^2$.
-/
theorem remark_theorem3_dense_mesh {n J m L : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J) (hL1 : 1 ≤ L)
    (hLJ : L ≤ J) (hm1 : 1 ≤ m) (hm2 : m ≤ (2 ^ J) ^ 2) {β Cf M σMin CInf η : ℝ}
    (hβ : -1 < β) (hM : 0 < M) (hη : 0 < η)
    (hJ_dense : -(2 * Real.logb 2 η) / (β + 1) ≤ (J : ℝ))
    {A : Matrix (Grid (2 ^ J)) (Grid (2 ^ J)) ℝ}
    (hA1 : AssumptionA1 A σMin CInf) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hf_bdd : ∀ᵐ x ∂(volume.restrict unitSquare), f x ∈ Set.Icc 0 M)
    (hf_dec : WaveletDecaySummable n J L β f)
    (hCf_le : waveletDecayNorm n J L β f ≤ Cf)
    {g uStar : Finset (Grid (2 ^ J)) → Grid (2 ^ J) → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
      sampledImage n J f ∈ FeasibleSet A Λ (g Λ) M η)
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
      IsWaveletFrameMinimizer (bsplineMask2D n) L (decayWeightLambda (n := n) J β)
        A Λ (g Λ) M η (uStar Λ)) :
    1 - ((2 : ℝ) ^ (2 * J))⁻¹ ≤ uniformSubsetProb (2 ^ J) m (fun Λ ↦
      unitSquareL2NormSq (fun x ↦ interpFunction n J (uStar Λ) x - f x) ≤
        theorem3Const1 n β Cf M σMin CInf *
          ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) +
        (theorem3Const2 n σMin + theorem3Const3 n Cf M) * η ^ 2) := by
  have hexp_le : -(β + 1) * (J : ℝ) ≤ 2 * Real.logb 2 η := by
    have hmul := (div_le_iff₀ (by linarith : 0 < β + 1)).mp hJ_dense; linarith
  have hpow_le : (2 : ℝ) ^ (-(β + 1) * (J : ℝ)) ≤ η ^ 2 := by
    calc (2 : ℝ) ^ (-(β + 1) * (J : ℝ)) ≤ (2 : ℝ) ^ (2 * Real.logb 2 η) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ Real.logb 2 η) ^ 2 := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = η ^ 2 := by rw [Real.rpow_logb zero_lt_two (by norm_num) hη]
  have hC3_nonneg : 0 ≤ theorem3Const3 n Cf M :=
    theorem3Const3_nonneg n ((waveletDecayNorm_nonneg n J L β f).trans hCf_le) hM.le
  have hth3 := (theorem3_asymptotic_approx hn hJ hL1 hLJ hm1 hm2 hβ.le hM hA1 hf hf_bdd hf_dec
    hCf_le hf_feas huStar).2
  refine hth3.trans (uniformSubsetProb_mono fun Λ _ hΛ ↦ ?_)
  have hmul := mul_le_mul_of_nonneg_left hpow_le hC3_nonneg; linarith

/-! ### 4. Joint Non-Vacuity Witness for Continuous Asymptotic Restoration -/

private lemma cardinalBSpline1D_one_apply (x : ℝ) :
    cardinalBSpline1D 1 x = if 0 ≤ x ∧ x < 1 then 1 else 0 := by
  rw [cardinalBSpline1D_apply]; simp [BSpline.zBasis_zero]

private lemma bsplinePer1D_one_two_zero {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    bsplinePer1D 1 2 0 t = if t < (1 / 2 : ℝ) then 1 else 0 := by
  rw [bsplinePer1D_def]
  have hzero : ∀ m : ℤ, m ≠ 0 → cardinalBSpline1D 1 (2 * (t + (m : ℝ)) - 0) = 0 := by
    intro m hm; rw [cardinalBSpline1D_one_apply, ite_eq_right]; intro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · linarith [ht.1, ht.2, (by exact_mod_cast Int.le_sub_one_of_lt hlt : (m : ℝ) ≤ -1)]
    · linarith [ht.1, ht.2, (by exact_mod_cast hgt : (1 : ℝ) ≤ (m : ℝ))]
  rw [tsum_eq_single (0 : ℤ) hzero]
  simp only [Int.cast_zero, add_zero, sub_zero, cardinalBSpline1D_one_apply]
  split_ifs with h1 <;> [rfl; linarith; exact absurd ⟨by linarith [ht.1], by linarith⟩ h1; rfl]

/-- Joint intended-domain non-vacuity witness for `theorem3_asymptotic_approx`: constructs a
non-constant bounded function $f \in L_2([0, 1)^2)$ with $f(\mathbf{x}) \in [0, 1]$, Haar B-spline
wavelet frame ($n = 1$), $J = 1$, $L = 1$, $m = 2$, $\beta = 0$, $A = I$, exact noiseless
measurements, and variational minimizers satisfying all hypotheses of `theorem3_asymptotic_approx`
simultaneously. -/
theorem theorem3_nonvacuous_witness :
    ∃ (f : ℝ × ℝ → ℝ) (Cf : ℝ) (g uStar : Finset (Grid (2 ^ 1)) → Grid (2 ^ 1) → ℝ),
      f (3 / 4, 3 / 4) ≠ f (1 / 4, 1 / 4) ∧
      MemLp f 2 (volume.restrict unitSquare) ∧
      (∀ᵐ x ∂(volume.restrict unitSquare), f x ∈ Set.Icc (0 : ℝ) 1) ∧
      WaveletDecaySummable 1 1 1 0 f ∧
      waveletDecayNorm 1 1 1 0 f ≤ Cf ∧
      AssumptionA1 (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ) 1 1 ∧
      (∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ 1))).powersetCard 2,
        sampledImage 1 1 f ∈ FeasibleSet (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ) Λ (g Λ) 1 0) ∧
      (∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ 1))).powersetCard 2,
        IsWaveletFrameMinimizer (bsplineMask2D 1) 1 (decayWeightLambda (n := 1) 1 0)
          (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ) Λ (g Λ) 1 0 (uStar Λ)) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  let f : ℝ × ℝ → ℝ := fun x ↦ periodizeUnit (fun y ↦ cardinalBSpline2D 1
    ((2 : ℝ) ^ 1 * y.1 - ((0 : Fin (2 ^ 1)).val : ℝ),
     (2 : ℝ) ^ 1 * y.2 - ((0 : Fin (2 ^ 1)).val : ℝ))) x
  have hf_eq : ∀ x ∈ unitSquare, f x = if x.1 < (1 / 2 : ℝ) ∧ x.2 < (1 / 2 : ℝ) then 1 else 0 :=
    fun x hx ↦ by
      rw [unitSquare_def, Set.mem_prod] at hx; dsimp only [f]
      simp only [Fin.val_zero, Nat.cast_zero]
      rw [periodizeUnit_cardinalBSpline2D_scale (n := 1) le_rfl (a := (2 : ℝ) ^ 1)
        (by positivity) (0, 0) x]
      simp only [pow_one, bsplinePer1D_one_two_zero hx.1, bsplinePer1D_one_two_zero hx.2]
      by_cases h1 : x.1 < (1 / 2 : ℝ) <;> by_cases h2 : x.2 < (1 / 2 : ℝ)
      · simp only [h1, h2, ↓reduceIte, and_self, mul_one]
      · simp only [h1, h2, ↓reduceIte, and_false, mul_zero]
      · simp only [h1, h2, ↓reduceIte, false_and, zero_mul]
      · simp only [h1, h2, ↓reduceIte, and_self, zero_mul]
  have hne : f (3 / 4, 3 / 4) ≠ f (1 / 4, 1 / 4) := by
    rw [hf_eq _ (by rw [unitSquare_def]; norm_num), hf_eq _ (by rw [unitSquare_def]; norm_num)]
    norm_num
  have hf_mem : MemLp f 2 (volume.restrict unitSquare) := MemLp.of_bound
    (measurable_periodizeUnit_cardinalBSpline2D le_rfl (0, 0)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg le_rfl (0, 0) x)]
      exact periodizeUnit_cardinalBSpline2D_le_one le_rfl (0, 0) x)
  have hf_bdd : ∀ᵐ x ∂(volume.restrict unitSquare), f x ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun x ↦
      ⟨periodizeUnit_cardinalBSpline2D_nonneg le_rfl (0, 0) x,
       periodizeUnit_cardinalBSpline2D_le_one le_rfl (0, 0) x⟩
  have hf_sq : ∀ x ∈ unitSquare, f x ^ 2 = f x := fun x hx ↦ by
    rw [hf_eq x hx]; split_ifs <;> norm_num
  have hint : ∫ x in unitSquare, f x = 1 / 4 := by
    dsimp only [f]; rw [integral_unitSquare_periodizeUnit_cardinalBSpline2D le_rfl (0, 0)]; norm_num
  have hS1_ge : unitSquareL2NormSq f ≤
      ∑ k : Grid (2 ^ 1), unitSquareL2Inner f (scalingPer 1 1 k) ^ 2 := by
    have hnormSq : unitSquareL2NormSq f = 1 / 4 := by
      rw [unitSquareL2NormSq_def, setIntegral_congr_fun measurableSet_unitSquare_cb hf_sq, hint]
    have hinner0 : unitSquareL2Inner f (scalingPer 1 1 (0, 0)) = 1 / 2 := by
      rw [unitSquareL2Inner_def]
      have hfun : ∀ x ∈ unitSquare, f x * scalingPer 1 1 (0, 0) x = 2 * f x := fun x hx ↦ by
        rw [scalingPer_eq_pow_mul_periodizeUnit le_rfl (0, 0) x]
        have hsq := hf_sq x hx; dsimp only [f] at hsq ⊢; have h2 : (2 : ℝ) ^ 1 = 2 := pow_one 2
        nlinarith
      rw [setIntegral_congr_fun measurableSet_unitSquare_cb hfun, integral_const_mul, hint]
      norm_num
    have hle := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ ((0, 0) : Grid (2 ^ 1)))
      (f := fun k : Grid (2 ^ 1) ↦ unitSquareL2Inner f (scalingPer 1 1 k) ^ 2)
    rw [hinner0] at hle; rw [hnormSq]; linarith
  have htail_zero : ∀ j : ℕ,
      (∑ k : Grid (2 ^ (1 + j)), ∑ α : BandIdx 1 with α ≠ (0, 0),
        |unitSquareL2Inner f (qaFrameletPer 1 1 α ((1 + j : ℕ) : ℤ) (k.1.val, k.2.val))|) = 0 :=
    fun j ↦ by
    have htel := mra_telescoping_range (n := 1) (J := 1) le_rfl (j + 1) hf_mem hf_mem
    simp_rw [← sq] at htel
    have hle0 : ∑ i ∈ Finset.range (j + 1), ∑ k : Grid (2 ^ (1 + i)),
        ∑ α : BandIdx 1 with α ≠ (0, 0),
          unitSquareL2Inner f
            (qaFrameletPer 1 1 α ((1 + i : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2 ≤ 0 := by
      rw [htel]; linarith [sum_sq_scalingPer_le_normSq (n := 1) (m := 1 + (j + 1)) le_rfl hf_mem]
    have hterm0 : (∑ k : Grid (2 ^ (1 + j)), ∑ α : BandIdx 1 with α ≠ (0, 0),
        unitSquareL2Inner f (qaFrameletPer 1 1 α ((1 + j : ℕ) : ℤ) (k.1.val, k.2.val)) ^ 2) = 0 :=
      le_antisymm ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
        hle0) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      at hterm0
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    have hk0 := hterm0 k (Finset.mem_univ k)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hk0
    rw [sq_eq_zero_iff.mp (hk0 α hα), abs_zero]
  have hf_dec : WaveletDecaySummable 1 1 1 0 f := by
    rw [waveletDecaySummable_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by simpa using hm)
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = 1 + j := ⟨m - 1, by omega⟩
    have hzero : ∀ (z : ℤ), z = ((1 + j : ℕ) : ℤ) →
        (2 : ℝ) ^ ((0 : ℝ) * (z : ℝ)) * ∑ k : Grid (2 ^ (max z (1 : ℤ)).toNat),
          ∑ α : BandIdx 1 with α ≠ (0, 0),
            |unitSquareL2Inner f (qaFrameletPer 1 1 α z (k.1.val, k.2.val))| = 0 := by
      rintro _ rfl
      have hmax : (max (((1 + j : ℕ) : ℤ)) (1 : ℤ)).toNat = 1 + j := by
        rw [max_eq_left (by omega : (1 : ℤ) ≤ ((1 + j : ℕ) : ℤ))]; exact Int.toNat_natCast _
      have hsum_cast : ∀ K : ℕ, K = 1 + j → (∑ k : Grid (2 ^ K), ∑ α : BandIdx 1 with α ≠ (0, 0),
          |unitSquareL2Inner f (qaFrameletPer 1 1 α ((1 + j : ℕ) : ℤ) (k.1.val, k.2.val))|) =
          ∑ k : Grid (2 ^ (1 + j)), ∑ α : BandIdx 1 with α ≠ (0, 0),
            |unitSquareL2Inner f (qaFrameletPer 1 1 α ((1 + j : ℕ) : ℤ) (k.1.val, k.2.val))| := by
        rintro K rfl; rfl
      rw [hsum_cast _ hmax, htail_zero j, mul_zero]
    exact hzero _ (by omega)
  have hA1 : AssumptionA1 (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ) 1 1 :=
    assumptionA1_identity (N := 2 ^ 1) (by norm_num)
  let g : Finset (Grid (2 ^ 1)) → Grid (2 ^ 1) → ℝ :=
    fun _ ↦ (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ).mulVec (sampledImage 1 1 f)
  have hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ 1))).powersetCard 2,
      sampledImage 1 1 f ∈ FeasibleSet (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ) Λ (g Λ) 1 0 :=
    fun Λ _ ↦ mem_feasibleSet_iff.mpr
      ⟨fun k ↦ sampledImage_mem_Icc le_rfl hf_mem hf_bdd k, by simp [g]⟩
  have hex : ∀ Λ : Finset (Grid (2 ^ 1)), ∃ u : Grid (2 ^ 1) → ℝ,
      Λ ∈ (Finset.univ : Finset (Grid (2 ^ 1))).powersetCard 2 →
      IsWaveletFrameMinimizer (bsplineMask2D 1) 1 (decayWeightLambda (n := 1) 1 0)
        (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ) Λ (g Λ) 1 0 u := fun Λ ↦ by
    by_cases hΛ : Λ ∈ (Finset.univ : Finset (Grid (2 ^ 1))).powersetCard 2
    · obtain ⟨u, hu⟩ := exists_waveletFrameMinimizer (bsplineMask2D 1) 1
        (decayWeightLambda (n := 1) 1 0) (1 : Matrix (Grid (2 ^ 1)) (Grid (2 ^ 1)) ℝ)
        Λ (g Λ) 1 0 ⟨sampledImage 1 1 f, hf_feas Λ hΛ⟩
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨0, fun h ↦ absurd h hΛ⟩
  choose uStar huStar using hex
  exact ⟨f, waveletDecayNorm 1 1 1 0 f, g, uStar, hne, hf_mem, hf_bdd, hf_dec, le_rfl, hA1,
    hf_feas, huStar⟩

/-! ### 5. Shift-Range Counterexample for Scales `l > J` -/

private lemma bsplineMask1D_one_apply (i : Fin 2) (k : ℤ) :
    bsplineMask1D 1 i k = if k = 0 then (1 / 2 : ℝ) else
      if k = 1 then (if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0 := by
  by_cases hi : i = 0
  · subst hi; rw [bsplineMask1D_zero_apply]
    simp only [Nat.reduceDiv, Nat.cast_zero, add_zero, zpow_neg, iterConv1D_succ, iterConv1D_zero,
      conv1D_dirac1D_right, avgFilter1D_apply]
    split_ifs <;> norm_num at * <;> tauto
  · have h1 : i = 1 := by omega
    subst h1; rw [bsplineMask1D_ne_zero_apply 1 (by decide)]
    simp only [Fin.val_one, Nat.reduceDiv, Nat.cast_zero, add_zero, Nat.sub_self, iterConv1D_zero,
      iterConv1D_succ, conv1D_dirac1D_left, conv1D_dirac1D_right, Nat.choose_self, Nat.cast_one,
      Real.sqrt_one, mul_one, zpow_neg, diffFilter1D_apply]
    split_ifs <;> norm_num at *

private lemma bsplineMask2D_one_support_subset (α : BandIdx 1) :
    (bsplineMask2D 1 α).support ⊆ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) := by
  intro r hr; rw [Finsupp.mem_support_iff, bsplineMask2D_apply] at hr
  rcases mul_ne_zero_iff.mp hr with ⟨h1, h2⟩; rw [bsplineMask1D_one_apply] at h1 h2
  refine Finset.mem_product.mpr ⟨?_, ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> split_ifs at * <;> tauto

private lemma bsplineMask2D_one_sum_zero {α : BandIdx 1} (hα : α ≠ (0, 0)) :
    ∑ r ∈ (bsplineMask2D 1 α).support, bsplineMask2D 1 α r = 0 := by
  rw [Finset.sum_subset (bsplineMask2D_one_support_subset α) fun r _ hr ↦
    Finsupp.notMem_support_iff.mp hr, Finset.sum_product]
  simp only [bsplineMask2D_apply, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, bsplineMask1D_one_apply]
  rcases α with ⟨a₁, a₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> [exact absurd rfl hα; norm_num; norm_num; norm_num]

private lemma bsplinePer1D_one_qa_const (m : ℕ) {k : ℤ} (hk0 : 0 ≤ k) (hk3 : k ≤ 3)
    {r : ℤ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {t : ℝ} (ht : t ∈ Set.Ico (1 / 2 : ℝ) (5 / 8)) :
    bsplinePer1D 1 ((2 : ℝ) ^ (((m : ℤ) + 1) + 1))
      (qaShiftScale 2 ((m : ℤ) + 1) * (k : ℝ) + (r : ℝ)) t =
    bsplinePer1D 1 ((2 : ℝ) ^ (((m : ℤ) + 1) + 1))
      (qaShiftScale 2 ((m : ℤ) + 1) * (k : ℝ) + (r : ℝ)) (1 / 2) := by
  have heven : ∀ {k₀ : ℤ} (c : ℤ) {s : ℝ},
      (k₀ : ℝ) ≤ 2 * (k₀ : ℝ) * s → 2 * (k₀ : ℝ) * s < (k₀ : ℝ) + 1 →
      bsplinePer1D 1 (2 * (k₀ : ℝ)) (c : ℝ) s = bsplinePer1D 1 (2 * (k₀ : ℝ)) (c : ℝ) (1 / 2) := by
    intro k₀ c s hs1 hs2
    have hiff : ∀ {q : ℤ} {u : ℝ}, (k₀ : ℝ) ≤ 2 * (k₀ : ℝ) * u → 2 * (k₀ : ℝ) * u < (k₀ : ℝ) + 1 →
        ((0 : ℝ) ≤ 2 * (k₀ : ℝ) * (u + (q : ℝ)) - (c : ℝ) ∧
          2 * (k₀ : ℝ) * (u + (q : ℝ)) - (c : ℝ) < 1 ↔ c - 2 * k₀ * q = k₀) := by
      intro q u hu1 hu2; constructor
      · rintro ⟨ha, hb⟩; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (c : ℝ) - 2 * k₀ * q ≤ k₀ - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · have : (k₀ : ℝ) + 1 ≤ c - 2 * k₀ * q := by exact_mod_cast hgt
          linarith
      · intro hq
        have hcq : (c : ℝ) = k₀ + 2 * k₀ * q := by exact_mod_cast (by omega : c = k₀ + 2 * k₀ * q)
        rw [hcq]; exact ⟨by linarith, by linarith⟩
    rw [bsplinePer1D_def, bsplinePer1D_def]; congr 1; ext q
    simp only [cardinalBSpline1D_one_apply, hiff hs1 hs2,
      hiff (u := 1 / 2) (by ring_nf; linarith) (by ring_nf; linarith)]
  rcases m with _ | _ | m
  · rw [qaShiftScale_def, ite_eq_right_iff.mpr (by intro h; omega)]
    have hpow : (2 : ℝ) ^ ((((0 : ℕ) : ℤ) + 1) + 1) = 2 * ((2 : ℤ) : ℝ) := by norm_num
    have hshift : (2 : ℝ) ^ ((((0 : ℕ) : ℤ) + 1) + 1 - ((2 : ℕ) : ℤ)) * (k : ℝ) + (r : ℝ) =
        ((k + r : ℤ) : ℝ) := by norm_num
    rw [hpow, hshift]
    exact heven (k + r) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2])
  · rw [qaShiftScale_def, ite_eq_left_iff.mpr (by intro h; omega)]
    have hpow : (2 : ℝ) ^ ((((1 : ℕ) : ℤ) + 1) + 1) = 2 * ((4 : ℤ) : ℝ) := by norm_num
    have hshift : (2 : ℝ) * (k : ℝ) + (r : ℝ) = ((2 * k + r : ℤ) : ℝ) := by push_cast; ring
    rw [hpow, hshift]
    exact heven (2 * k + r) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2])
  · rw [qaShiftScale_def, ite_eq_left_iff.mpr (by intro h; omega)]
    have hexp : (4 : ℤ) ≤ (((m + 2 : ℕ) : ℤ) + 1) + 1 := by omega
    have hpow16 : (16 : ℝ) ≤ (2 : ℝ) ^ ((((m + 2 : ℕ) : ℤ) + 1) + 1) := by
      linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp,
        show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]
    have hzero : ∀ s ∈ Set.Ico (1 / 2 : ℝ) (5 / 8), bsplinePer1D 1
        ((2 : ℝ) ^ ((((m + 2 : ℕ) : ℤ) + 1) + 1)) (2 * (k : ℝ) + (r : ℝ)) s = 0 := fun s hs ↦ by
      rw [bsplinePer1D_def]; refine (tsum_congr fun q ↦ ?_).trans tsum_zero
      rw [cardinalBSpline1D_one_apply, ite_eq_right]; rintro ⟨h1, h2⟩
      have hc0 : (0 : ℝ) ≤ 2 * (k : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : 0 ≤ 2 * k + r)
      have hc7 : 2 * (k : ℝ) + (r : ℝ) ≤ 7 := by exact_mod_cast (by omega : 2 * k + r ≤ 7)
      rcases le_or_gt q (-1) with hq | hq
      · have : s + (q : ℝ) ≤ -3 / 8 := by linarith [hs.2, (show (q : ℝ) ≤ -1 by exact_mod_cast hq)]
        nlinarith [hs.1]
      · have : (1 / 2 : ℝ) ≤ s + (q : ℝ) := by
          linarith [hs.1, (show (0 : ℝ) ≤ (q : ℝ) by exact_mod_cast (by omega : 0 ≤ q))]
        nlinarith
    rw [hzero t ht, hzero (1 / 2) ⟨le_rfl, by norm_num⟩]

/-- Counterexample showing why `waveletDecayNorm` and `mra_approx_error_le_tail_sq` sum shifts
$\mathbf{k}$ over $\mathrm{Grid}(2^{\max\{l, J\}})$ rather than $\mathrm{Grid}(2^J)$ at scales
$l > J$: on the Haar system ($n = 1, J = 2, L = 1, \beta = 0$), a bounded $L_2([0, 1)^2)$
function supported inside $[1/2, 5/8) \times [1/2, 1)$ has zero inner product against every
periodized framelet shifted by $\mathrm{Grid}(2^J)$, yet has non-zero quasi-interpolant error
$\|f - f_J\|_{L_2(\Omega)}^2 = 1 / 64$. -/
theorem waveletDecayNorm_restricted_counterexample :
    ∃ (f : ℝ × ℝ → ℝ),
      MemLp f 2 (volume.restrict unitSquare) ∧ (∀ x : ℝ × ℝ, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑' m : ℕ, (2 : ℝ) ^ ((0 : ℝ) * (((m : ℤ) + 2 - 1 : ℤ) : ℝ)) *
        ∑ k : Grid (2 ^ 2), ∑ α : BandIdx 1 with α ≠ (0, 0),
          |unitSquareL2Inner f
            (qaFrameletPer 1 2 α ((m : ℤ) + 2 - 1) (k.1.val, k.2.val))|) = 0 ∧
      unitSquareL2NormSq (fun x ↦ f x - interpFunction 1 2 (sampledImage 1 2 f) x) = 1 / 64 := by
  let _ := isFiniteMeasure_restrict_unitSquare
  let I₁ : Set ℝ := Set.Ico (1 / 2 : ℝ) (9 / 16)
  let I₂ : Set ℝ := Set.Ico (9 / 16 : ℝ) (5 / 8)
  let J₂ : Set ℝ := Set.Ico (1 / 2 : ℝ) 1
  let s₁ : Set (ℝ × ℝ) := I₁ ×ˢ J₂; let s₂ : Set (ℝ × ℝ) := I₂ ×ˢ J₂
  let d : ℝ × ℝ → ℝ := fun x ↦ if x ∈ s₁ then 1 / 2 else if x ∈ s₂ then -(1 / 2) else 0
  let f : ℝ × ℝ → ℝ := fun x ↦ 1 / 2 + d x
  have hs₁m : MeasurableSet s₁ := measurableSet_Ico.prod measurableSet_Ico
  have hs₂m : MeasurableSet s₂ := measurableSet_Ico.prod measurableSet_Ico
  have hdisj : Disjoint s₁ s₂ := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.1.2, h2.1.1]
  have hs_sub : ∀ {I : Set ℝ}, I ⊆ Set.Ico 0 1 → I ×ˢ J₂ ⊆ unitSquare := fun hI _ ⟨h1, h2⟩ ↦ by
    rw [unitSquare_def]; exact ⟨hI h1, ⟨by linarith [h2.1], h2.2⟩⟩
  have hs₁_sub : s₁ ⊆ unitSquare := hs_sub fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
  have hs₂_sub : s₂ ⊆ unitSquare := hs_sub fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
  have hd_meas : Measurable d :=
    Measurable.ite hs₁m measurable_const (Measurable.ite hs₂m measurable_const measurable_const)
  have hf_icc : ∀ x : ℝ × ℝ, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp [f, d]; split_ifs <;> constructor <;> norm_num
  have hd_mem : MemLp d 2 (volume.restrict unitSquare) :=
    MemLp.of_bound hd_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp [d]; split_ifs <;> norm_num)
  have hf_mem : MemLp f 2 (volume.restrict unitSquare) := MemLp.of_bound
    (measurable_const.add hd_meas).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_icc x).1]; exact (hf_icc x).2)
  have hc_mem : MemLp (fun _ : ℝ × ℝ ↦ (1 / 2 : ℝ)) 2 (volume.restrict unitSquare) := memLp_const _
  have hsplit : ∀ g, MemLp g 2 (volume.restrict unitSquare) → unitSquareL2Inner f g =
      unitSquareL2Inner (fun _ ↦ (1 / 2 : ℝ)) g + unitSquareL2Inner d g := fun g hg ↦ by
    rw [unitSquareL2Inner_def, unitSquareL2Inner_def, unitSquareL2Inner_def, ← integral_add
      (by simpa only [Pi.mul_def] using hc_mem.integrable_mul hg)
      (by simpa only [Pi.mul_def] using hd_mem.integrable_mul hg)]
    congr 1; ext x; dsimp [f]; ring
  have hd_qa : ∀ (m : ℕ) (α : BandIdx 1) (k : Grid 4),
      unitSquareL2Inner d (qaFrameletPer 1 2 α ((m : ℤ) + 1) (k.1.val, k.2.val)) = 0 := by
    intro m α k; set g := qaFrameletPer 1 2 α ((m : ℤ) + 1) (k.1.val, k.2.val)
    obtain ⟨B, _, hB⟩ := exists_bound_unitSquare_qaFrameletPer (n := 1) (J := 2) le_rfl α
      ((m : ℤ) + 1) (k.1.val, k.2.val)
    have hg_const : ∀ x₁ ∈ Set.Ico (1 / 2 : ℝ) (5 / 8), ∀ x₂ : ℝ, g (x₁, x₂) = g (1 / 2, x₂) :=
      fun x₁ hx₁ x₂ ↦ by
        dsimp [g]; simp_rw [qaFrameletPer_eq_sum_bsplinePer1D (n := 1) (J := 2) le_rfl]
        refine congr_arg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
        have hr1 : 0 ≤ r.1 ∧ r.1 ≤ 1 := by
          rcases Finset.mem_insert.mp (Finset.mem_product.mp
            (bsplineMask2D_one_support_subset α hr)).1 with h | h
          · rw [h]; exact ⟨le_rfl, zero_le_one⟩
          · rw [Finset.mem_singleton] at h; rw [h]; exact ⟨zero_le_one, le_rfl⟩
        rw [bsplinePer1D_one_qa_const m (Nat.cast_nonneg _) (by omega) hr1.1 hr1.2 hx₁]
    have hg_int : Integrable g (volume.restrict unitSquare) := (integrable_const B).mono'
      (measurable_qaFrameletPer le_rfl α _ _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_unitSquare_cb).mpr (Filter.Eventually.of_forall hB))
    have hprod_eq : ∀ x, d x * g x = s₁.indicator (fun y ↦ (1 / 2 : ℝ) * g y) x +
        s₂.indicator (fun y ↦ -(1 / 2 : ℝ) * g y) x := fun x ↦ by
      by_cases h1 : x ∈ s₁
      · simp [d, h1, Set.disjoint_left.mp hdisj h1]
      · by_cases h2 : x ∈ s₂ <;> simp [d, h1, h2]
    rw [unitSquareL2Inner_def]; simp_rw [hprod_eq]
    rw [integral_add ((hg_int.const_mul _).indicator hs₁m) ((hg_int.const_mul _).indicator hs₂m),
      MeasureTheory.setIntegral_indicator hs₁m, MeasureTheory.setIntegral_indicator hs₂m,
      Set.inter_eq_self_of_subset_right hs₁_sub, Set.inter_eq_self_of_subset_right hs₂_sub,
      integral_const_mul, integral_const_mul,
      setIntegral_congr_fun hs₁m (fun x hx ↦ hg_const x.1 ⟨hx.1.1, by linarith [hx.1.2]⟩ x.2),
      setIntegral_congr_fun hs₂m (fun x hx ↦ hg_const x.1 ⟨by linarith [hx.1.1], hx.1.2⟩ x.2)]
    simp only [s₁, s₂, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict]
    rw [show (fun x : ℝ × ℝ ↦ g (1 / 2, x.2)) = fun x ↦ (1 : ℝ) * g (1 / 2, x.2) from
        funext fun _ ↦ (one_mul _).symm,
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x₂ : ℝ ↦ g (1 / 2, x₂)),
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x₂ : ℝ ↦ g (1 / 2, x₂))]
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, I₁, I₂, Real.volume_real_Ico]
    norm_num
  have hc_qa : ∀ (α : BandIdx 1), α ≠ (0, 0) → ∀ (l : ℤ) (k : ℤ × ℤ),
      unitSquareL2Inner (fun _ ↦ (1 / 2 : ℝ)) (qaFrameletPer 1 2 α l k) = 0 := by
    intro α hα l k; rw [unitSquareL2Inner_def, integral_const_mul]
    simp_rw [qaFrameletPer_eq_sum_bsplinePer1D (n := 1) (J := 2) le_rfl α l k, integral_const_mul]
    have ha : (0 : ℝ) < (2 : ℝ) ^ (l + 1) := zpow_pos zero_lt_two _
    let p : ℤ × ℤ → ℝ × ℝ → ℝ := fun r x ↦
      bsplinePer1D 1 ((2 : ℝ) ^ (l + 1)) (qaShiftScale 2 l * (k.1 : ℝ) + (r.1 : ℝ)) x.1 *
      bsplinePer1D 1 ((2 : ℝ) ^ (l + 1)) (qaShiftScale 2 l * (k.2 : ℝ) + (r.2 : ℝ)) x.2
    have hterm_int : ∀ r ∈ (bsplineMask2D 1 α).support, Integrable (fun x : ℝ × ℝ ↦
        bsplineMask2D 1 α r * p r x) (volume.restrict unitSquare) := fun r _ ↦ by
      obtain ⟨B₁, _, hB₁⟩ := bsplinePer1D_bdd_Ico (n := 1) le_rfl ha (qaShiftScale 2 l * k.1 + r.1)
      obtain ⟨B₂, _, hB₂⟩ := bsplinePer1D_bdd_Ico (n := 1) le_rfl ha (qaShiftScale 2 l * k.2 + r.2)
      refine (integrable_const (|bsplineMask2D 1 α r| * (B₁ * B₂))).mono'
        ((((measurable_bsplinePer1D 1 _ _).comp measurable_fst).mul
          ((measurable_bsplinePer1D 1 _ _).comp measurable_snd)).const_mul _).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_unitSquare_cb).mpr (Filter.Eventually.of_forall
          fun x hx ↦ ?_))
      rw [unitSquare_def, Set.mem_prod] at hx
      simp only [p, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bsplinePer1D_nonneg le_rfl ha _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hB₁ x.1 hx.1) (hB₂ x.2 hx.2)
        (bsplinePer1D_nonneg le_rfl ha _ _)
        ((bsplinePer1D_nonneg le_rfl ha _ _).trans (hB₁ x.1 hx.1))) (abs_nonneg _)
    rw [integral_finset_sum_cb _ hterm_int]
    have hsum : ∑ r ∈ (bsplineMask2D 1 α).support, ∫ x in unitSquare, bsplineMask2D 1 α r * p r x =
        ((1 / (2 : ℝ) ^ (l + 1)) * (1 / (2 : ℝ) ^ (l + 1))) *
          ∑ r ∈ (bsplineMask2D 1 α).support, bsplineMask2D 1 α r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, unitSquare_def,
        show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict,
        integral_prod_mul, integral_Ico_bsplinePer1D le_rfl ha,
        integral_Ico_bsplinePer1D le_rfl ha]; ring
    rw [hsum, bsplineMask2D_one_sum_zero hα, mul_zero, mul_zero, mul_zero]
  have hqa_mem : ∀ α l k, MemLp (qaFrameletPer 1 2 α l k) 2 (volume.restrict unitSquare) :=
    fun α l k ↦ by
      obtain ⟨B, _, hB⟩ := exists_bound_unitSquare_qaFrameletPer (n := 1) (J := 2) le_rfl α l k
      exact MemLp.of_bound (measurable_qaFrameletPer le_rfl α l k).aestronglyMeasurable B
        ((ae_restrict_iff' measurableSet_unitSquare_cb).mpr (Filter.Eventually.of_forall fun x hx ↦
          by rw [Real.norm_eq_abs]; exact hB x hx))
  have hzero_sum : (∑' m : ℕ, (2 : ℝ) ^ ((0 : ℝ) * (((m : ℤ) + 2 - 1 : ℤ) : ℝ)) *
      ∑ k : Grid (2 ^ 2), ∑ α : BandIdx 1 with α ≠ (0, 0),
        |unitSquareL2Inner f (qaFrameletPer 1 2 α ((m : ℤ) + 2 - 1) (k.1.val, k.2.val))|) = 0 :=
    (tsum_congr fun m ↦ by
      rw [Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α hα ↦ ?_, mul_zero]
      rw [show ((m : ℤ) + 2 - 1 : ℤ) = (m : ℤ) + 1 by omega, hsplit _ (hqa_mem _ _ _),
        hc_qa α (Finset.mem_filter.mp hα).2 _ _, hd_qa m α k, add_zero, abs_zero]).trans tsum_zero
  have hsamp : ∀ k : Grid (2 ^ 2), sampledImage 1 2 f k = 1 / 2 := fun k ↦ by
    have h0 := hd_qa 1 (0, 0) k
    rw [show ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl] at h0
    rw [sampledImage_def, hsplit _ (by rw [scalingPer_def]; exact hqa_mem _ _ _),
      scalingPer_def, h0, add_zero, ← scalingPer_def, unitSquareL2Inner_def]
    simp_rw [scalingPer_eq_pow_mul_periodizeUnit (n := 1) (J := 2) le_rfl k, ← mul_assoc]
    rw [integral_const_mul, integral_unitSquare_periodizeUnit_cardinalBSpline2D (n := 1) (J := 2)
      le_rfl k]; norm_num
  have hnorm : unitSquareL2NormSq (fun x ↦ f x - interpFunction 1 2 (sampledImage 1 2 f) x) =
      1 / 64 := by
    have hinterp : ∀ x : ℝ × ℝ, interpFunction 1 2 (sampledImage 1 2 f) x = 1 / 2 := fun x ↦ by
      rw [interpFunction_def]; simp_rw [hsamp, ← Finset.mul_sum]
      rw [sum_periodizeUnit_cardinalBSpline2D_eq_one (n := 1) le_rfl x, mul_one]
    have hd2 : ∀ x, d x ^ 2 = s₁.indicator (fun _ ↦ (1 / 4 : ℝ)) x +
        s₂.indicator (fun _ ↦ (1 / 4 : ℝ)) x := fun x ↦ by
      by_cases h1 : x ∈ s₁
      · simp [d, h1, Set.disjoint_left.mp hdisj h1]; norm_num
      · by_cases h2 : x ∈ s₂ <;> simp [d, h1, h2]; norm_num
    rw [show (fun x ↦ f x - interpFunction 1 2 (sampledImage 1 2 f) x) = d by
        ext x; rw [hinterp x]; dsimp [f]; ring, unitSquareL2NormSq_def]
    simp_rw [hd2]
    rw [integral_add ((integrable_const _).indicator hs₁m) ((integrable_const _).indicator hs₂m),
      MeasureTheory.setIntegral_indicator hs₁m, MeasureTheory.setIntegral_indicator hs₂m,
      Set.inter_eq_self_of_subset_right hs₁_sub, Set.inter_eq_self_of_subset_right hs₂_sub]
    simp [s₁, s₂, I₁, I₂, J₂, Measure.volume_eq_prod, Measure.real_def, Measure.prod_prod]; norm_num
  exact ⟨f, hf_mem, hf_icc, hzero_sum, hnorm⟩

end Papers.arxiv_2208_10416

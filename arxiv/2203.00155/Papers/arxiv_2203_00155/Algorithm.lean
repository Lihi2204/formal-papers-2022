module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilqar Ramazanli, "Performance of
   Distribution Regression with Doubling Measure under the seek of Closest Point",
   arXiv:2203.00155 (v1), https://arxiv.org/abs/2203.00155. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Kernel Estimators and Closest-Point Distribution Regression

Formalization under standard Lean axioms of the multivariate kernel density estimator, the
kernel-kernel distribution regression estimator, and the adaptive closest-point distribution
regression algorithm with deterministic triangle-inequality and Lipschitz error bounds from
Ilqar Ramazanli, *"Performance of Distribution Regression with Doubling Measure under the seek
of Closest Point"* (`arXiv:2203.00155v1`).

## Main declarations

- `Papers.arxiv_2203_00155.multivariateKDE`,
  `Papers.arxiv_2203_00155.multivariateKDE_nonneg`,
  `Papers.arxiv_2203_00155.multivariateKDE_fin_one_eq_parzenRosenblattKDE`,
  `Papers.arxiv_2203_00155.integral_multivariateKDE_eq_one`: multivariate Euclidean kernel
  density estimator, nonnegativity, reduction to `ProbabilityTheory.parzenRosenblattKDE` in
  dimension $1$, and unit total Lebesgue integral on $\mathbb{R}^k$.
- `Papers.arxiv_2203_00155.kernelKernelEstimator`,
  `Papers.arxiv_2203_00155.kernelKernelEstimator_eq_nadarayaWatsonEstimator`,
  `Papers.arxiv_2203_00155.kernelKernelEstimator_mem_Icc`: metric-space kernel-kernel
  regression estimator, equivalence with `ProbabilityTheory.nadarayaWatsonEstimator` for
  nonnegative kernels, and convex range preservation.
- `Papers.arxiv_2203_00155.estimatedClosestPointIndex`,
  `Papers.arxiv_2203_00155.estimatedClosestPointBounded`,
  `Papers.arxiv_2203_00155.estimatedClosestPoint`: bounded-horizon and unbounded adaptive
  closest-point selection rules and their minimality specifications.
- `Papers.arxiv_2203_00155.exists_stopping_index_of_dist_le`,
  `Papers.arxiv_2203_00155.lipschitz_regression_error_le`,
  `Papers.arxiv_2203_00155.estimatedClosestPoint_error_le`,
  `Papers.arxiv_2203_00155.estimatedClosestPointBounded_error_le`: stopping-condition
  existence and $(5/9)\varepsilon \le \varepsilon$ regression error guarantees for Lipschitz
  regression functions.

## Source correspondence

From `main.tex` (`arXiv:2203.00155v1`):

- Section 1 (Introduction): multivariate kernel density estimator (`multivariateKDE`) and
  kernel-kernel regression estimator (`kernelKernelEstimator`).
- Section 3 (Preliminaries): Lipschitz regression condition (`LipschitzWith`).
- Section 4 (Main Results): adaptive closest-point distribution regression procedure
  (`estimatedClosestPointIndex`, `estimatedClosestPointBounded`, `estimatedClosestPoint`),
  stopping-threshold triangle inequality (`exists_stopping_index_of_dist_le`), and Lipschitz
  regression error bounds (`lipschitz_regression_error_le`, `estimatedClosestPoint_error_le`,
  `estimatedClosestPointBounded_error_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Module
open scoped NNReal

namespace Papers.arxiv_2203_00155

/-! ### Multivariate kernel density estimator -/

/-- Multivariate kernel density estimator on $\mathbb{R}^k$ with radial kernel $B : \mathbb{R} \to
\mathbb{R}$, bandwidth $b$, and sample $X_0, \dots, X_{n-1} \in \mathbb{R}^k$:
$$\hat{p}(x) = \frac{1}{n} \sum_{j=0}^{n-1} \frac{1}{b^k} B\!\left(\frac{\|x - X_j\|}{b}\right).$$
-/
def multivariateKDE {k n : ℕ} (B : ℝ → ℝ) (b : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, (1 / b ^ k) * B (‖x - X j‖ / b)

/-- Unfolding lemma for `multivariateKDE`. -/
lemma multivariateKDE_def {k n : ℕ} (B : ℝ → ℝ) (b : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    multivariateKDE B b X =
      fun x ↦ (1 / (n : ℝ)) * ∑ j : Fin n, (1 / b ^ k) * B (‖x - X j‖ / b) := rfl

/-- Pointwise evaluation of `multivariateKDE`. -/
@[simp, grind =]
lemma multivariateKDE_apply {k n : ℕ} (B : ℝ → ℝ) (b : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin k)) :
    multivariateKDE B b X x =
      (1 / (n : ℝ)) * ∑ j : Fin n, (1 / b ^ k) * B (‖x - X j‖ / b) := rfl

/-- Pointwise nonnegativity of `multivariateKDE` whenever $B \ge 0$ and $b \ge 0$. -/
theorem multivariateKDE_nonneg {k n : ℕ} {B : ℝ → ℝ} (hB : ∀ u, 0 ≤ B u) {b : ℝ}
    (hb : 0 ≤ b) (X : Fin n → EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ multivariateKDE B b X x := by
  rw [multivariateKDE_apply]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (one_div_nonneg.mpr (pow_nonneg hb k)) (hB _))

private lemma even_apply_abs {B : ℝ → ℝ} (hB : ∀ u, B (-u) = B u) (r : ℝ) : B |r| = B r := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr, hB]

/-- In dimension $k = 1$, for an even kernel $B$, positive bandwidth $b > 0$, and positive sample
size $n > 0$, `multivariateKDE` coincides with `ProbabilityTheory.parzenRosenblattKDE`. -/
theorem multivariateKDE_fin_one_eq_parzenRosenblattKDE {n : ℕ} (hn : 0 < n)
    {B : ℝ → ℝ} (hB : ∀ u, B (-u) = B u) {b : ℝ} (hb : 0 < b)
    (X : Fin n → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)) :
    multivariateKDE B b X x =
      ProbabilityTheory.parzenRosenblattKDE B b (fun j ↦ X j 0) (x 0) := by
  rw [multivariateKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (1 / (n : ℝ)) = ((n : ℕ) : ℝ)⁻¹ := by field_simp [hn0]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.scaledKernel_apply, pow_one, one_div]
  congr 1
  have hnorm : ‖x - X j‖ = |x 0 - X j 0| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _)]
  rw [hnorm]
  nth_rw 1 [← abs_of_pos hb]
  rw [← abs_div, even_apply_abs hB]

/-- Total Lebesgue integral of `multivariateKDE` over $\mathbb{R}^k$ equals $1$ whenever $n > 0$,
$b > 0$, and $u \mapsto B(\|u\|)$ is Lebesgue integrable on $\mathbb{R}^k$ with integral $1$. -/
theorem integral_multivariateKDE_eq_one {k n : ℕ} (hn : 0 < n) {B : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hInt : Integrable (fun u : EuclideanSpace ℝ (Fin k) ↦ B ‖u‖) volume)
    (hOne : ∫ u : EuclideanSpace ℝ (Fin k), B ‖u‖ = 1)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    ∫ x, multivariateKDE B b X x = 1 := by
  simp only [multivariateKDE_apply]
  have hnorm_smul : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ / b = ‖b⁻¹ • u‖ := fun u ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), div_eq_inv_mul]
  have hScaledInt : Integrable (fun u : EuclideanSpace ℝ (Fin k) ↦ B (‖u‖ / b)) volume := by
    simpa only [hnorm_smul] using hInt.comp_smul (inv_ne_zero hb.ne')
  have hTermInt : ∀ j : Fin n,
      Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ (1 / b ^ k) * B (‖x - X j‖ / b)) volume :=
    fun j ↦ (hScaledInt.comp_sub_right (X j)).const_mul _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hTermInt j]
  have hTermVal : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ∫ x : EuclideanSpace ℝ (Fin k), (1 / b ^ k) * B (‖x - X j‖ / b) = 1 := fun j _ ↦ by
    rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ B (‖u‖ / b)) (X j)]
    simp_rw [hnorm_smul]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume
      (fun u : EuclideanSpace ℝ (Fin k) ↦ B ‖u‖) hb.le,
      finrank_euclideanSpace_fin, smul_eq_mul, hOne, mul_one,
      one_div_mul_cancel (pow_ne_zero k hb.ne')]
  rw [Finset.sum_congr rfl hTermVal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')]

/-! ### Kernel-kernel distribution regression estimator -/

/-- Metric-space kernel-kernel regression estimator with kernel $K : \mathbb{R} \to \mathbb{R}$
and bandwidth $h$:
$$\hat{f}(p) = \begin{cases}
\dfrac{\sum_i Y_i K(d(P_i, p) / h)}{\sum_i K(d(P_i, p) / h)} &
\text{if } \sum_i K(d(P_i, p) / h) > 0, \\
0 & \text{otherwise.}
\end{cases}$$
-/
def kernelKernelEstimator {Ω ι : Type*} [PseudoMetricSpace Ω] [Fintype ι]
    (K : ℝ → ℝ) (h : ℝ) (P : ι → Ω) (Y : ι → ℝ) (p : Ω) : ℝ :=
  if 0 < ∑ i : ι, K (dist (P i) p / h) then
    (∑ i : ι, Y i * K (dist (P i) p / h)) / (∑ i : ι, K (dist (P i) p / h))
  else 0

/-- Unfolding lemma for `kernelKernelEstimator`. -/
lemma kernelKernelEstimator_def {Ω ι : Type*} [PseudoMetricSpace Ω] [Fintype ι]
    (K : ℝ → ℝ) (h : ℝ) (P : ι → Ω) (Y : ι → ℝ) :
    kernelKernelEstimator K h P Y = fun p ↦
      if 0 < ∑ i : ι, K (dist (P i) p / h) then
        (∑ i : ι, Y i * K (dist (P i) p / h)) / (∑ i : ι, K (dist (P i) p / h))
      else 0 := rfl

/-- Evaluation of `kernelKernelEstimator` when the kernel denominator is strictly positive. -/
theorem kernelKernelEstimator_of_denom_pos {Ω ι : Type*} [PseudoMetricSpace Ω] [Fintype ι]
    {K : ℝ → ℝ} {h : ℝ} {P : ι → Ω} (Y : ι → ℝ) {p : Ω}
    (hpos : 0 < ∑ i : ι, K (dist (P i) p / h)) :
    kernelKernelEstimator K h P Y p =
      (∑ i : ι, Y i * K (dist (P i) p / h)) / (∑ i : ι, K (dist (P i) p / h)) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hpos hnot

/-- Evaluation of `kernelKernelEstimator` when the kernel denominator is nonpositive. -/
theorem kernelKernelEstimator_of_denom_nonpos {Ω ι : Type*} [PseudoMetricSpace Ω] [Fintype ι]
    {K : ℝ → ℝ} {h : ℝ} {P : ι → Ω} (Y : ι → ℝ) {p : Ω}
    (hnonpos : ∑ i : ι, K (dist (P i) p / h) ≤ 0) :
    kernelKernelEstimator K h P Y p = 0 :=
  ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr hnonpos)

/-- For a pointwise nonnegative kernel $K \ge 0$, `kernelKernelEstimator` coincides with
`ProbabilityTheory.nadarayaWatsonEstimator`. -/
theorem kernelKernelEstimator_eq_nadarayaWatsonEstimator {Ω ι : Type*} [PseudoMetricSpace Ω]
    [Fintype ι] {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (h : ℝ) (P : ι → Ω) (Y : ι → ℝ) (p : Ω) :
    kernelKernelEstimator K h P Y p =
      ProbabilityTheory.nadarayaWatsonEstimator K h P Y p := by
  have hnonneg : 0 ≤ ∑ i : ι, K (dist (P i) p / h) := Finset.sum_nonneg fun i _ ↦ hK _
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hdenom0 : ProbabilityTheory.nadarayaWatsonDenom K h P p = 0 := by
      rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
      simp_rw [dist_comm p]
      exact hzero.symm
    rw [kernelKernelEstimator_of_denom_nonpos Y hzero.symm.le,
      ProbabilityTheory.nadarayaWatsonEstimator_of_denom_eq_zero Y hdenom0]
  · have hdenom_ne : ProbabilityTheory.nadarayaWatsonDenom K h P p ≠ 0 := by
      rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
      simp_rw [dist_comm p]
      exact hpos.ne'
    rw [kernelKernelEstimator_of_denom_pos Y hpos,
      ProbabilityTheory.nadarayaWatsonEstimator_of_denom_ne_zero Y hdenom_ne,
      ProbabilityTheory.nadarayaWatsonDenom_apply]
    simp_rw [dist_comm p, mul_comm (Y _)]

/-- When $K \ge 0$, the denominator is strictly positive, and every observation $Y_i$ lies in
$[a, b]$, `kernelKernelEstimator K h P Y p` lies in $[a, b]$. -/
theorem kernelKernelEstimator_mem_Icc {Ω ι : Type*} [PseudoMetricSpace Ω] [Fintype ι]
    {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) {h : ℝ} {P : ι → Ω} {Y : ι → ℝ} {p : Ω} {a b : ℝ}
    (hpos : 0 < ∑ i : ι, K (dist (P i) p / h)) (hY : ∀ i, Y i ∈ Set.Icc a b) :
    kernelKernelEstimator K h P Y p ∈ Set.Icc a b := by
  rw [kernelKernelEstimator_eq_nadarayaWatsonEstimator hK]
  have hne : ProbabilityTheory.nadarayaWatsonDenom K h P p ≠ 0 := by
    rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
    simp_rw [dist_comm p]
    exact hpos.ne'
  exact ⟨ProbabilityTheory.le_nadarayaWatsonEstimator hne hK fun i ↦ (hY i).1,
    ProbabilityTheory.nadarayaWatsonEstimator_le hne hK fun i ↦ (hY i).2⟩

/-! ### Adaptive closest-point selection algorithm -/

/-- Bounded-horizon index selection for the closest-point distribution regression algorithm:
returns the smallest index $i \in \{0, \dots, M-1\}$ satisfying $d(\widehat{P}_i, \widehat{P}) \le
\varepsilon / (3L)$, or `none` if no such index exists within the first $M$ steps. -/
def estimatedClosestPointIndex {Ω : Type*} [PseudoMetricSpace Ω]
    (ε L : ℝ) (Phat : Ω) (PhatSeq : ℕ → Ω) (M : ℕ) : Option (Fin M) :=
  if h : ∃ i : Fin M, dist (PhatSeq i) Phat ≤ ε / (3 * L) then
    some (Fin.find (fun i : Fin M ↦ dist (PhatSeq i) Phat ≤ ε / (3 * L)) h)
  else none

/-- Characterization of when `estimatedClosestPointIndex` returns `some i`. -/
theorem estimatedClosestPointIndex_some_iff {Ω : Type*} [PseudoMetricSpace Ω]
    {ε L : ℝ} {Phat : Ω} {PhatSeq : ℕ → Ω} {M : ℕ} {i : Fin M} :
    estimatedClosestPointIndex ε L Phat PhatSeq M = some i ↔
      dist (PhatSeq i) Phat ≤ ε / (3 * L) ∧
        ∀ j : Fin M, j < i → ε / (3 * L) < dist (PhatSeq j) Phat := by
  rw [estimatedClosestPointIndex]
  split_ifs with h
  · rw [Option.some.injEq, Fin.find_eq_iff]
    simp_rw [not_le]
  · refine ⟨fun hnone ↦ False.elim hnone, fun ⟨hi, _⟩ ↦ absurd ⟨i, hi⟩ h⟩

/-- Any index $i$ returned by `estimatedClosestPointIndex` satisfies the stopping condition
$d(\widehat{P}_i, \widehat{P}) \le \varepsilon / (3L)$. -/
theorem estimatedClosestPointIndex_spec {Ω : Type*} [PseudoMetricSpace Ω]
    {ε L : ℝ} {Phat : Ω} {PhatSeq : ℕ → Ω} {M : ℕ} {i : Fin M}
    (h : estimatedClosestPointIndex ε L Phat PhatSeq M = some i) :
    dist (PhatSeq i) Phat ≤ ε / (3 * L) :=
  (estimatedClosestPointIndex_some_iff.mp h).1

/-- Any index $j < i$ strictly preceding the index $i$ returned by `estimatedClosestPointIndex`
violates the stopping condition. -/
theorem estimatedClosestPointIndex_min {Ω : Type*} [PseudoMetricSpace Ω]
    {ε L : ℝ} {Phat : Ω} {PhatSeq : ℕ → Ω} {M : ℕ} {i j : Fin M}
    (h : estimatedClosestPointIndex ε L Phat PhatSeq M = some i) (hj : j < i) :
    ε / (3 * L) < dist (PhatSeq j) Phat :=
  (estimatedClosestPointIndex_some_iff.mp h).2 j hj

/-- Bounded-horizon closest-point distribution regression output: returns `some (Yseq i)` when
`estimatedClosestPointIndex` finds a valid index $i < M$, and `none` otherwise. -/
def estimatedClosestPointBounded {Ω : Type*} [PseudoMetricSpace Ω]
    (ε L : ℝ) (Phat : Ω) (PhatSeq : ℕ → Ω) (Yseq : ℕ → ℝ) (M : ℕ) : Option ℝ :=
  (estimatedClosestPointIndex ε L Phat PhatSeq M).map (fun i ↦ Yseq i)

/-- Unfolding lemma for `estimatedClosestPointBounded`. -/
lemma estimatedClosestPointBounded_def {Ω : Type*} [PseudoMetricSpace Ω]
    (ε L : ℝ) (Phat : Ω) (PhatSeq : ℕ → Ω) (Yseq : ℕ → ℝ) :
    estimatedClosestPointBounded ε L Phat PhatSeq Yseq =
      fun M ↦ (estimatedClosestPointIndex ε L Phat PhatSeq M).map (fun i ↦ Yseq i) := rfl

/-- Pointwise evaluation of `estimatedClosestPointBounded`. -/
@[simp, grind =]
lemma estimatedClosestPointBounded_apply {Ω : Type*} [PseudoMetricSpace Ω]
    (ε L : ℝ) (Phat : Ω) (PhatSeq : ℕ → Ω) (Yseq : ℕ → ℝ) (M : ℕ) :
    estimatedClosestPointBounded ε L Phat PhatSeq Yseq M =
      (estimatedClosestPointIndex ε L Phat PhatSeq M).map (fun i ↦ Yseq i) := rfl

/-- Unbounded closest-point distribution regression output: given existence of a stopping index
$i \in \mathbb{N}$ with $d(\widehat{P}_i, \widehat{P}) \le \varepsilon / (3L)$, returns $Y_i$ at
the minimal such index. -/
def estimatedClosestPoint {Ω : Type*} [PseudoMetricSpace Ω]
    (ε L : ℝ) (Phat : Ω) (PhatSeq : ℕ → Ω) (Yseq : ℕ → ℝ)
    (hex : ∃ i : ℕ, dist (PhatSeq i) Phat ≤ ε / (3 * L)) : ℝ :=
  Yseq (Nat.find hex)

/-- Unfolding lemma for `estimatedClosestPoint`. -/
lemma estimatedClosestPoint_def {Ω : Type*} [PseudoMetricSpace Ω]
    (ε L : ℝ) (Phat : Ω) (PhatSeq : ℕ → Ω) (Yseq : ℕ → ℝ)
    (hex : ∃ i : ℕ, dist (PhatSeq i) Phat ≤ ε / (3 * L)) :
    estimatedClosestPoint ε L Phat PhatSeq Yseq hex = Yseq (Nat.find hex) := rfl

/-- Specification of `estimatedClosestPoint`: the output equals $Y_i$ at the smallest index $i$
satisfying $d(\widehat{P}_i, \widehat{P}) \le \varepsilon / (3L)$. -/
theorem estimatedClosestPoint_spec {Ω : Type*} [PseudoMetricSpace Ω]
    (ε L : ℝ) (Phat : Ω) (PhatSeq : ℕ → Ω) (Yseq : ℕ → ℝ)
    (hex : ∃ i : ℕ, dist (PhatSeq i) Phat ≤ ε / (3 * L)) :
    ∃ i : ℕ, estimatedClosestPoint ε L Phat PhatSeq Yseq hex = Yseq i ∧
      dist (PhatSeq i) Phat ≤ ε / (3 * L) ∧
      ∀ j < i, ε / (3 * L) < dist (PhatSeq j) Phat :=
  ⟨Nat.find hex, rfl, Nat.find_spec hex, fun _ hj ↦ lt_of_not_ge (Nat.find_min hex hj)⟩

/-! ### Stopping-condition existence and Lipschitz error bounds -/

/-- If $L > 0$ and $d(\widehat{P}, P) \le \varepsilon / (9L)$, $d(P, P_i) \le \varepsilon / (9L)$,
and $d(P_i, \widehat{P}_i) \le \varepsilon / (9L)$, then $i$ satisfies the stopping condition
$d(\widehat{P}_i, \widehat{P}) \le \varepsilon / (3L)$. -/
theorem exists_stopping_index_of_dist_le {Ω : Type*} [PseudoMetricSpace Ω]
    {ε L : ℝ} (hL : 0 < L) {P Phat : Ω} {Pseq PhatSeq : ℕ → Ω} {i : ℕ}
    (h1 : dist Phat P ≤ ε / (9 * L)) (h2 : dist P (Pseq i) ≤ ε / (9 * L))
    (h3 : dist (Pseq i) (PhatSeq i) ≤ ε / (9 * L)) :
    dist (PhatSeq i) Phat ≤ ε / (3 * L) := by
  have hL0 : L ≠ 0 := hL.ne'
  rw [dist_comm]
  calc
    dist Phat (PhatSeq i)
      ≤ dist Phat P + dist P (Pseq i) + dist (Pseq i) (PhatSeq i) :=
        dist_triangle4 Phat P (Pseq i) (PhatSeq i)
    _ ≤ ε / (9 * L) + ε / (9 * L) + ε / (9 * L) := add_le_add (add_le_add h1 h2) h3
    _ = ε / (3 * L) := by field_simp [hL0]; ring

/-- If $f$ is $L$-Lipschitz, $d(P, \widehat{P}) \le \varepsilon / (9L)$, index $i$ satisfies the
stopping condition $d(\widehat{P}_i, \widehat{P}) \le \varepsilon / (3L)$, and
$d(\widehat{P}_i, P_i) \le \varepsilon / (9L)$, then
$|f(P) - f(P_i)| \le \frac{5}{9}\varepsilon \le \varepsilon$. -/
theorem lipschitz_regression_error_le {Ω : Type*} [PseudoMetricSpace Ω]
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (Lnn : ℝ≥0) (hLnn : (Lnn : ℝ) = L)
    {f : Ω → ℝ} (hf : LipschitzWith Lnn f) {P Phat : Ω} {Pseq PhatSeq : ℕ → Ω} {i : ℕ}
    (hP : dist P Phat ≤ ε / (9 * L)) (hStop : dist (PhatSeq i) Phat ≤ ε / (3 * L))
    (hSeq : dist (PhatSeq i) (Pseq i) ≤ ε / (9 * L)) :
    |f P - f (Pseq i)| ≤ 5 / 9 * ε ∧ |f P - f (Pseq i)| ≤ ε := by
  have hL0 : L ≠ 0 := hL.ne'
  have hdist : dist P (Pseq i) ≤ 5 / 9 * (ε / L) := by
    calc
      dist P (Pseq i)
        ≤ dist P Phat + dist Phat (PhatSeq i) + dist (PhatSeq i) (Pseq i) :=
          dist_triangle4 P Phat (PhatSeq i) (Pseq i)
      _ ≤ ε / (9 * L) + ε / (3 * L) + ε / (9 * L) := by
          rw [dist_comm Phat (PhatSeq i)]
          exact add_le_add (add_le_add hP hStop) hSeq
      _ = 5 / 9 * (ε / L) := by field_simp [hL0]; ring
  have h59 : |f P - f (Pseq i)| ≤ 5 / 9 * ε := by
    rw [← Real.dist_eq]
    calc
      dist (f P) (f (Pseq i))
        ≤ (Lnn : ℝ) * dist P (Pseq i) := hf.dist_le_mul P (Pseq i)
      _ = L * dist P (Pseq i) := by rw [hLnn]
      _ ≤ L * (5 / 9 * (ε / L)) := mul_le_mul_of_nonneg_left hdist hL.le
      _ = 5 / 9 * ε := by field_simp [hL0]
  exact ⟨h59, h59.trans (by linarith)⟩

/-- End-to-end correctness of `estimatedClosestPoint`: when $f$ is $L$-Lipschitz with
$Y_i = f(P_i)$, $d(P, \widehat{P}) \le \varepsilon / (9L)$, all estimates $\widehat{P}_i$ lie
within $\varepsilon / (9L)$ of $P_i$, and at least one $P_i$ lies within $\varepsilon / (9L)$ of
$P$, the algorithm terminates at a valid stopping index and outputs $y$ with
$|f(P) - y| \le \frac{5}{9}\varepsilon \le \varepsilon$. -/
theorem estimatedClosestPoint_error_le {Ω : Type*} [PseudoMetricSpace Ω]
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (Lnn : ℝ≥0) (hLnn : (Lnn : ℝ) = L)
    {f : Ω → ℝ} (hf : LipschitzWith Lnn f) {P Phat : Ω} {Pseq PhatSeq : ℕ → Ω} {Yseq : ℕ → ℝ}
    (hY : ∀ i, Yseq i = f (Pseq i)) (hP : dist P Phat ≤ ε / (9 * L))
    (hSeq : ∀ i, dist (PhatSeq i) (Pseq i) ≤ ε / (9 * L))
    (hEx : ∃ i : ℕ, dist P (Pseq i) ≤ ε / (9 * L)) :
    ∃ hex : ∃ i : ℕ, dist (PhatSeq i) Phat ≤ ε / (3 * L),
      |f P - estimatedClosestPoint ε L Phat PhatSeq Yseq hex| ≤ 5 / 9 * ε ∧
      |f P - estimatedClosestPoint ε L Phat PhatSeq Yseq hex| ≤ ε := by
  obtain ⟨i₀, hi₀⟩ := hEx
  have hex : ∃ i : ℕ, dist (PhatSeq i) Phat ≤ ε / (3 * L) :=
    ⟨i₀, exists_stopping_index_of_dist_le hL (dist_comm P Phat ▸ hP) hi₀
      (dist_comm (PhatSeq i₀) (Pseq i₀) ▸ hSeq i₀)⟩
  refine ⟨hex, ?_⟩
  obtain ⟨k, hk_eq, hk_stop, _⟩ := estimatedClosestPoint_spec ε L Phat PhatSeq Yseq hex
  rw [hk_eq, hY k]
  exact lipschitz_regression_error_le hε hL Lnn hLnn hf hP hk_stop (hSeq k)

/-- End-to-end correctness of `estimatedClosestPointBounded`: when $f$ is $L$-Lipschitz with
$Y_i = f(P_i)$, $d(P, \widehat{P}) \le \varepsilon / (9L)$, all estimates $\widehat{P}_i$ lie
within $\varepsilon / (9L)$ of $P_i$, and some $P_i$ with $i < M$ lies within $\varepsilon / (9L)$
of $P$, the bounded-horizon algorithm returns `some y` with
$|f(P) - y| \le \frac{5}{9}\varepsilon \le \varepsilon$. -/
theorem estimatedClosestPointBounded_error_le {Ω : Type*} [PseudoMetricSpace Ω]
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (Lnn : ℝ≥0) (hLnn : (Lnn : ℝ) = L)
    {f : Ω → ℝ} (hf : LipschitzWith Lnn f) {P Phat : Ω} {Pseq PhatSeq : ℕ → Ω}
    {Yseq : ℕ → ℝ} {M : ℕ} (hY : ∀ i, Yseq i = f (Pseq i)) (hP : dist P Phat ≤ ε / (9 * L))
    (hSeq : ∀ i, dist (PhatSeq i) (Pseq i) ≤ ε / (9 * L))
    (hEx : ∃ i : Fin M, dist P (Pseq i) ≤ ε / (9 * L)) :
    ∃ y, estimatedClosestPointBounded ε L Phat PhatSeq Yseq M = some y ∧
      |f P - y| ≤ 5 / 9 * ε ∧ |f P - y| ≤ ε := by
  obtain ⟨i₀, hi₀⟩ := hEx
  have hex : ∃ i : Fin M, dist (PhatSeq i) Phat ≤ ε / (3 * L) :=
    ⟨i₀, exists_stopping_index_of_dist_le hL (dist_comm P Phat ▸ hP) hi₀
      (dist_comm (PhatSeq i₀) (Pseq i₀) ▸ hSeq i₀)⟩
  let j : Fin M := Fin.find (fun i : Fin M ↦ dist (PhatSeq i) Phat ≤ ε / (3 * L)) hex
  have hj_idx : estimatedClosestPointIndex ε L Phat PhatSeq M = some j :=
    estimatedClosestPointIndex_some_iff.mpr
      ⟨Fin.find_spec hex, fun _ hk ↦ lt_of_not_ge (Fin.find_min hex hk)⟩
  have hj_stop : dist (PhatSeq j) Phat ≤ ε / (3 * L) :=
    estimatedClosestPointIndex_spec hj_idx
  refine ⟨Yseq j, ?_, ?_⟩
  · simp [hj_idx]
  · rw [hY j]
    exact lipschitz_regression_error_le hε hL Lnn hLnn hf hP hj_stop (hSeq j)

end Papers.arxiv_2203_00155

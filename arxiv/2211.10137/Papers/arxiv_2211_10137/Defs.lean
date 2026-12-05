module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhao Gu, Hao Zhang, "Identifying
   Correlation in Stream of Samples", arXiv:2211.10137, https://arxiv.org/abs/2211.10137.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions and Preliminaries for Correlation Identification in Streams

This module defines the discrete joint probability distributions, independence metrics
($\ell_1$ difference, $\ell_2$ difference, mutual information, and $\chi^2$ statistic),
empirical stream frequency estimators, and compressed counter matrices from Sections 1, 3, and 4
of Zhenhao Gu and Hao Zhang, *"Identifying Correlation in Stream of Samples"* (`arXiv:2211.10137`).

## Main definitions

* `Papers.arxiv_2211_10137.marginalLeft`, `Papers.arxiv_2211_10137.marginalRight`,
  `Papers.arxiv_2211_10137.productDist`, `Papers.arxiv_2211_10137.diffMatrix`:
  marginals $p_i$, $q_j$, product distribution $r_{i,j} = p_i q_j$, and difference matrix
  $\Delta_{i,j} = s_{i,j} - p_i q_j$.
* `Papers.arxiv_2211_10137.l1Diff`, `Papers.arxiv_2211_10137.l2DiffSq`,
  `Papers.arxiv_2211_10137.l2Diff`, `Papers.arxiv_2211_10137.mutualInfo`,
  `Papers.arxiv_2211_10137.chiSqStat`: independence metrics from Sections 1 and 3.
* `Papers.arxiv_2211_10137.pairCount`, `Papers.arxiv_2211_10137.empJoint`,
  `Papers.arxiv_2211_10137.empDiff`: empirical stream counters $n_{i,j}$, joint frequencies
  $\hat{s}_{i,j}$, and empirical difference matrix $\hat{\Delta}$.
* `Papers.arxiv_2211_10137.compressMatrix`, `Papers.arxiv_2211_10137.collisionTerm`,
  `Papers.arxiv_2211_10137.counterMatrixEstimator`: hash-compressed counter matrix,
  collision cross-term $X$, and rescaled squared $\ell_2$ estimator $\Upsilon$.

## Main results

* `Papers.arxiv_2211_10137.l1Diff_eq_zero_iff`,
  `Papers.arxiv_2211_10137.l2Diff_eq_zero_iff`,
  `Papers.arxiv_2211_10137.mutualInfo_nonneg`,
  `Papers.arxiv_2211_10137.mutualInfo_eq_zero_iff`: all three metrics are nonnegative and vanish
  precisely at independent joint distributions (Section 1).
* `Papers.arxiv_2211_10137.sum_diffMatrix_row`,
  `Papers.arxiv_2211_10137.sum_diffMatrix_col`,
  `Papers.arxiv_2211_10137.sum_diffMatrix_all`: every row, every column,
  and the full sum of $\hat{\Delta}$ equal zero.
* `Papers.arxiv_2211_10137.diffMatrix_compressMatrix`,
  `Papers.arxiv_2211_10137.l2DiffSq_compressMatrix_eq_add_collision`: exact compression
  linearity and collision decomposition $\|\tilde{\Delta}\|^2 = \|\hat{\Delta}\|^2 + X$.
* `Papers.arxiv_2211_10137.l1Diff_compress_eq_zero_of_indep`,
  `Papers.arxiv_2211_10137.l2Diff_compress_eq_zero_of_indep`,
  `Papers.arxiv_2211_10137.tendsto_l1Diff_compress_zero_of_indep`,
  `tendsto_l2Diff_compress_zero_of_indep`: exact and asymptotic vanishing of compressed $\ell_1$ and
  $\ell_2$ differences when $X$ and $Y$ are independent.
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2211_10137

/-! ### Joint Distributions, Marginals, and Difference Matrices -/

section Distributions

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Left marginal probability $p_i = \sum_j s_{i,j}$. -/
@[expose] def marginalLeft (s : α → β → ℝ) (i : α) : ℝ :=
  ∑ j, s i j

/-- Right marginal probability $q_j = \sum_i s_{i,j}$. -/
@[expose] def marginalRight (s : α → β → ℝ) (j : β) : ℝ :=
  ∑ i, s i j

/-- Product of marginal probabilities $r_{i,j} = p_i q_j$. -/
@[expose] def productDist (s : α → β → ℝ) (i : α) (j : β) : ℝ :=
  marginalLeft s i * marginalRight s j

/-- Difference between the joint distribution and the product of its marginals,
$\Delta_{i,j} = s_{i,j} - p_i q_j$. -/
@[expose] def diffMatrix (s : α → β → ℝ) (i : α) (j : β) : ℝ :=
  s i j - productDist s i j

/-- A nonnegative matrix whose entries sum to `1`, representing a discrete joint distribution
on `α × β`. -/
@[expose] def IsJointDist (s : α → β → ℝ) : Prop :=
  (∀ i j, 0 ≤ s i j) ∧ ∑ i, ∑ j, s i j = 1

/-- Independence of the two coordinates of a joint distribution: $s_{i,j} = p_i q_j$ for all
`i` and `j`. -/
@[expose] def IsIndependentDist (s : α → β → ℝ) : Prop :=
  ∀ i j, s i j = productDist s i j

/-- The $\ell_1$ independence difference $|\Delta| = \sum_{i,j} |\Delta_{i,j}|$. -/
@[expose] def l1Diff (Δ : α → β → ℝ) : ℝ :=
  ∑ i, ∑ j, |Δ i j|

/-- The squared $\ell_2$ independence difference $\|\Delta\|^2 = \sum_{i,j} \Delta_{i,j}^2$. -/
@[expose] def l2DiffSq (Δ : α → β → ℝ) : ℝ :=
  ∑ i, ∑ j, (Δ i j) ^ 2

/-- The $\ell_2$ independence difference $\|\Delta\| = \sqrt{\sum_{i,j} \Delta_{i,j}^2}$. -/
@[expose] noncomputable def l2Diff (Δ : α → β → ℝ) : ℝ :=
  Real.sqrt (l2DiffSq Δ)

/-- Shannon entropy $H(p) = -\sum_i p_i \log p_i$ (using natural logarithm). -/
@[expose] noncomputable def shannonEntropy (p : α → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- Conditional entropy $H(X \mid Y) = \sum_{i,j} s_{i,j} \log (q_j / s_{i,j})$. -/
@[expose] noncomputable def condEntropy (s : α → β → ℝ) : ℝ :=
  ∑ i, ∑ j, s i j * Real.log (marginalRight s j / s i j)

/-- Mutual information $I(X; Y) = H(X) - H(X \mid Y)$. -/
@[expose] noncomputable def mutualInfo (s : α → β → ℝ) : ℝ :=
  shannonEntropy (marginalLeft s) - condEntropy s

/-- Pearson $\chi^2$-style statistic $\sum_{i,j} (s_{i,j} - p_i q_j)^2 / (p_i q_j)$ from
Equation `(eq:chisq)`. -/
@[expose] noncomputable def chiSqStat (s : α → β → ℝ) : ℝ :=
  ∑ i, ∑ j, (diffMatrix s i j) ^ 2 / productDist s i j

/-- A matrix has all row sums and all column sums equal to zero. -/
@[expose] def HasZeroMarginals (Δ : α → β → ℝ) : Prop :=
  (∀ i, ∑ j, Δ i j = 0) ∧ (∀ j, ∑ i, Δ i j = 0)

theorem marginalLeft_nonneg {s : α → β → ℝ} (hs : IsJointDist s) (i : α) :
    0 ≤ marginalLeft s i :=
  sum_nonneg fun j _ ↦ hs.1 i j

theorem marginalRight_nonneg {s : α → β → ℝ} (hs : IsJointDist s) (j : β) :
    0 ≤ marginalRight s j :=
  sum_nonneg fun i _ ↦ hs.1 i j

theorem sum_marginalLeft {s : α → β → ℝ} (hs : IsJointDist s) :
    ∑ i, marginalLeft s i = 1 :=
  hs.2

theorem sum_marginalRight {s : α → β → ℝ} (hs : IsJointDist s) :
    ∑ j, marginalRight s j = 1 := by
  simp only [marginalRight]
  rw [sum_comm]
  exact hs.2

theorem productDist_nonneg {s : α → β → ℝ} (hs : IsJointDist s) (i : α) (j : β) :
    0 ≤ productDist s i j :=
  mul_nonneg (marginalLeft_nonneg hs i) (marginalRight_nonneg hs j)

theorem sum_productDist {s : α → β → ℝ} (hs : IsJointDist s) :
    ∑ i, ∑ j, productDist s i j = 1 := by
  simp only [productDist, ← mul_sum, sum_marginalRight hs, mul_one, sum_marginalLeft hs]

theorem le_marginalLeft {s : α → β → ℝ} (hs : IsJointDist s) (i : α) (j : β) :
    s i j ≤ marginalLeft s i :=
  single_le_sum (fun j' _ ↦ hs.1 i j') (mem_univ j)

theorem le_marginalRight {s : α → β → ℝ} (hs : IsJointDist s) (i : α) (j : β) :
    s i j ≤ marginalRight s j :=
  single_le_sum (fun i' _ ↦ hs.1 i' j) (mem_univ i)

/-- **Lemma (, row sums)**: Each row of the difference matrix $\Delta$ sums
to zero. -/
theorem sum_diffMatrix_row {s : α → β → ℝ} (hs : ∑ i, ∑ j, s i j = 1) (i : α) :
    ∑ j, diffMatrix s i j = 0 := by
  simp only [diffMatrix, productDist, sum_sub_distrib, ← mul_sum]
  have hq : ∑ j, marginalRight s j = 1 := by
    simp only [marginalRight]
    rw [sum_comm]
    exact hs
  rw [hq, mul_one]
  exact sub_self (marginalLeft s i)

/-- **Lemma (, column sums)**: Each column of the difference matrix $\Delta$
sums to zero. -/
theorem sum_diffMatrix_col {s : α → β → ℝ} (hs : ∑ i, ∑ j, s i j = 1) (j : β) :
    ∑ i, diffMatrix s i j = 0 := by
  simp only [diffMatrix, productDist, sum_sub_distrib, ← sum_mul]
  have hp : ∑ i, marginalLeft s i = 1 := hs
  rw [hp, one_mul]
  exact sub_self (marginalRight s j)

/-- A difference matrix derived from any matrix summing to `1` has zero row and column sums. -/
theorem hasZeroMarginals_diffMatrix {s : α → β → ℝ} (hs : ∑ i, ∑ j, s i j = 1) :
    HasZeroMarginals (diffMatrix s) :=
  ⟨sum_diffMatrix_row hs, sum_diffMatrix_col hs⟩

/-- **Corollary**: The sum of all entries of $\Delta$ is zero. -/
theorem sum_diffMatrix_all {s : α → β → ℝ} (hs : ∑ i, ∑ j, s i j = 1) :
    ∑ i, ∑ j, diffMatrix s i j = 0 := by
  simp only [sum_diffMatrix_row hs, sum_const_zero]

theorem HasZeroMarginals.sum_all {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    ∑ i, ∑ j, Δ i j = 0 := by
  simp only [hΔ.1, sum_const_zero]

theorem l1Diff_nonneg (Δ : α → β → ℝ) : 0 ≤ l1Diff Δ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l2DiffSq_nonneg (Δ : α → β → ℝ) : 0 ≤ l2DiffSq Δ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem l2Diff_nonneg (Δ : α → β → ℝ) : 0 ≤ l2Diff Δ :=
  Real.sqrt_nonneg _

@[simp]
theorem l2Diff_sq (Δ : α → β → ℝ) : (l2Diff Δ) ^ 2 = l2DiffSq Δ :=
  Real.sq_sqrt (l2DiffSq_nonneg Δ)

theorem l1Diff_eq_zero_iff (Δ : α → β → ℝ) : l1Diff Δ = 0 ↔ ∀ i j, Δ i j = 0 := by
  simp only [l1Diff]
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)]
  simp only [mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [mem_univ, forall_true_left, abs_eq_zero]

theorem l2DiffSq_eq_zero_iff (Δ : α → β → ℝ) : l2DiffSq Δ = 0 ↔ ∀ i j, Δ i j = 0 := by
  simp only [l2DiffSq]
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [mem_univ, forall_true_left, sq_eq_zero_iff]

theorem l2Diff_eq_zero_iff (Δ : α → β → ℝ) : l2Diff Δ = 0 ↔ ∀ i j, Δ i j = 0 := by
  rw [l2Diff, Real.sqrt_eq_zero (l2DiffSq_nonneg Δ), l2DiffSq_eq_zero_iff]

theorem l1Diff_diffMatrix_eq_zero_iff (s : α → β → ℝ) :
    l1Diff (diffMatrix s) = 0 ↔ IsIndependentDist s := by
  rw [l1Diff_eq_zero_iff]
  simp only [diffMatrix, sub_eq_zero, IsIndependentDist]

theorem l2Diff_diffMatrix_eq_zero_iff (s : α → β → ℝ) :
    l2Diff (diffMatrix s) = 0 ↔ IsIndependentDist s := by
  rw [l2Diff_eq_zero_iff]
  simp only [diffMatrix, sub_eq_zero, IsIndependentDist]

/-- KL-divergence representation of mutual information:
$I(X; Y) = \sum_{i,j} s_{i,j} \log \frac{s_{i,j}}{p_i q_j}$. -/
theorem mutualInfo_eq_kl {s : α → β → ℝ} (hs : IsJointDist s) :
    mutualInfo s = ∑ i, ∑ j, s i j * Real.log (s i j / productDist s i j) := by
  rw [mutualInfo, shannonEntropy, condEntropy]
  have h1 : -∑ i, marginalLeft s i * Real.log (marginalLeft s i) =
      ∑ i, ∑ j, -(s i j * Real.log (marginalLeft s i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [marginalLeft, sum_mul, ← sum_neg_distrib]
  rw [h1, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_lt_of_le (hs.1 i j) with h0 | hpos
  · simp [← h0]
  · have hp : 0 < marginalLeft s i := lt_of_lt_of_le hpos (le_marginalLeft hs i j)
    have hq : 0 < marginalRight s j := lt_of_lt_of_le hpos (le_marginalRight hs i j)
    rw [productDist, Real.log_div hpos.ne' (mul_pos hp hq).ne',
      Real.log_mul hp.ne' hq.ne', Real.log_div hq.ne' hpos.ne']
    ring

/-- Gibbs' inequality for mutual information: $I(X; Y) \ge 0$ for every joint distribution. -/
theorem mutualInfo_nonneg {s : α → β → ℝ} (hs : IsJointDist s) :
    0 ≤ mutualInfo s := by
  rw [mutualInfo_eq_kl hs]
  have hdiff : ∑ i, ∑ j, (s i j - productDist s i j) = 0 := sum_diffMatrix_all hs.2
  suffices h : ∑ i, ∑ j, (s i j - productDist s i j) ≤
      ∑ i, ∑ j, s i j * Real.log (s i j / productDist s i j) by linarith
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  rcases eq_or_lt_of_le (hs.1 i j) with h0 | hpos
  · rw [← h0, zero_mul, zero_sub]
    exact neg_nonpos.mpr (productDist_nonneg hs i j)
  · have hp : 0 < marginalLeft s i := lt_of_lt_of_le hpos (le_marginalLeft hs i j)
    have hq : 0 < marginalRight s j := lt_of_lt_of_le hpos (le_marginalRight hs i j)
    have hr : 0 < productDist s i j := mul_pos hp hq
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr hpos)
    have hneg : Real.log (productDist s i j / s i j) =
        -Real.log (s i j / productDist s i j) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hcancel : s i j * (productDist s i j / s i j - 1) = productDist s i j - s i j := by
      field_simp [hpos.ne']
    rw [hcancel] at hmul
    linarith

/-- Mutual information vanishes if and only if $X$ and $Y$ are independent (Section 1). -/
theorem mutualInfo_eq_zero_iff {s : α → β → ℝ} (hs : IsJointDist s) :
    mutualInfo s = 0 ↔ IsIndependentDist s := by
  constructor
  · intro hzero i j
    rw [mutualInfo_eq_kl hs] at hzero
    have hterm : ∀ i' j', 0 ≤ s i' j' * Real.log (s i' j' / productDist s i' j') -
        (s i' j' - productDist s i' j') := by
      intro i' j'
      rcases eq_or_lt_of_le (hs.1 i' j') with h0 | hpos
      · rw [← h0, zero_mul]
        linarith [productDist_nonneg hs i' j']
      · have hr : 0 < productDist s i' j' :=
          mul_pos (lt_of_lt_of_le hpos (le_marginalLeft hs i' j'))
            (lt_of_lt_of_le hpos (le_marginalRight hs i' j'))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hr hpos)
        have hneg : Real.log (productDist s i' j' / s i' j') =
            -Real.log (s i' j' / productDist s i' j') := by
          rw [← Real.log_inv, inv_div]
        rw [hneg] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hcancel : s i' j' * (productDist s i' j' / s i' j' - 1) =
            productDist s i' j' - s i' j' := by field_simp [hpos.ne']
        rw [hcancel] at hmul
        linarith
    have hsum : ∑ i', ∑ j', (s i' j' * Real.log (s i' j' / productDist s i' j') -
        (s i' j' - productDist s i' j')) = 0 := by
      simp only [sum_sub_distrib]
      rw [hzero, hs.2, sum_productDist hs, sub_self, sub_zero]
    have hrow := (sum_eq_zero_iff_of_nonneg (fun i' _ ↦
      sum_nonneg fun j' _ ↦ hterm i' j')).mp hsum i (mem_univ i)
    have hij := (sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hterm i j')).mp hrow j (mem_univ j)
    rcases eq_or_lt_of_le (hs.1 i j) with h0 | hpos
    · rw [← h0, zero_mul] at hij
      linarith
    · have hr : 0 < productDist s i j :=
        mul_pos (lt_of_lt_of_le hpos (le_marginalLeft hs i j))
          (lt_of_lt_of_le hpos (le_marginalRight hs i j))
      have hlog_eq : Real.log (productDist s i j / s i j) = productDist s i j / s i j - 1 := by
        have hneg : Real.log (productDist s i j / s i j) =
            -Real.log (s i j / productDist s i j) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        have h1 : s i j * (-Real.log (s i j / productDist s i j)) =
            s i j * (productDist s i j / s i j - 1) := by
          have hcancel : s i j * (productDist s i j / s i j - 1) =
              productDist s i j - s i j := by field_simp [hpos.ne']
          rw [hcancel]
          linarith
        exact mul_left_cancel₀ hpos.ne' h1
      have hratio : productDist s i j / s i j = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos (div_pos hr hpos) hne]
      exact ((div_eq_one_iff_eq hpos.ne').mp hratio).symm
  · intro hind
    rw [mutualInfo_eq_kl hs]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    rw [hind i j]
    by_cases h0 : productDist s i j = 0
    · simp [h0]
    · simp [div_self h0]

end Distributions

/-! ### Empirical Stream Frequencies -/

section Empirical

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Number of occurrences $n_{i,j}$ of the pair `(i, j)` in a stream. -/
@[expose] def pairCount (stream : List (α × β)) (i : α) (j : β) : ℕ :=
  stream.count (i, j)

/-- Empirical joint probability $\hat{s}_{i,j} = n_{i,j} / N$ from a stream of length `N`. -/
@[expose] noncomputable def empJoint (stream : List (α × β)) (i : α) (j : β) : ℝ :=
  (pairCount stream i j : ℝ) / (stream.length : ℝ)

/-- Empirical difference matrix $\hat{\Delta}_{i,j} = \hat{s}_{i,j} - \hat{p}_i \hat{q}_j$. -/
@[expose] noncomputable def empDiff (stream : List (α × β)) : α → β → ℝ :=
  diffMatrix (empJoint stream)

theorem sum_pairCount (stream : List (α × β)) :
    ∑ i, ∑ j, pairCount stream i j = stream.length := by
  induction stream with
  | nil => simp [pairCount]
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [pairCount, List.count_cons, beq_iff_eq, Prod.mk.injEq, List.length_cons]
    have hsplit : ∀ i j,
        (tl.count (i, j) + if a = i ∧ b = j then 1 else 0) =
        tl.count (i, j) + (if a = i then if b = j then 1 else 0 else 0) := by
      intro i j
      by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
    simp_rw [hsplit, sum_add_distrib]
    have h1 : (∑ i : α, ∑ j : β, if a = i then if b = j then 1 else 0 else 0) = 1 := by
      simp [sum_ite_eq]
    rw [h1]
    exact congrArg (· + 1) ih

theorem empJoint_isJointDist {stream : List (α × β)} (hs : stream ≠ []) :
    IsJointDist (empJoint stream) := by
  refine ⟨fun i j ↦ by unfold empJoint; positivity, ?_⟩
  simp only [empJoint, ← sum_div, ← Nat.cast_sum, sum_pairCount]
  have hlen : (stream.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hs).ne'
  exact div_self hlen

omit [Fintype α] [Fintype β] in
theorem empJoint_nil : empJoint ([] : List (α × β)) = fun _ _ ↦ 0 := by
  ext i j
  simp [empJoint, pairCount]

theorem empDiff_nil : empDiff ([] : List (α × β)) = fun _ _ ↦ 0 := by
  ext i j
  simp [empDiff, diffMatrix, productDist, marginalLeft, marginalRight, empJoint_nil]

theorem hasZeroMarginals_empDiff {stream : List (α × β)} (hs : stream ≠ []) :
    HasZeroMarginals (empDiff stream) :=
  hasZeroMarginals_diffMatrix (empJoint_isJointDist hs).2

omit [Fintype α] in
/-- Row-count identity $\sum_j n_{i,j} = \mathrm{count}_i(\mathrm{map}\ \mathrm{fst}\ S)$. -/
theorem sum_pairCount_row (stream : List (α × β)) (i : α) :
    ∑ j, pairCount stream i j = (stream.map Prod.fst).count i := by
  induction stream with
  | nil => simp [pairCount]
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [pairCount, List.count_cons, List.map_cons, beq_iff_eq, Prod.mk.injEq] at ih ⊢
    have hsplit : ∀ j,
        (tl.count (i, j) + if a = i ∧ b = j then 1 else 0) =
        tl.count (i, j) + (if a = i then if b = j then 1 else 0 else 0) := by
      intro j
      by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
    simp_rw [hsplit, sum_add_distrib]
    by_cases hi : a = i
    · simp [hi, ih]
    · simp [hi, ih]

omit [Fintype β] in
/-- Column-count identity $\sum_i n_{i,j} = \mathrm{count}_j(\mathrm{map}\ \mathrm{snd}\ S)$. -/
theorem sum_pairCount_col (stream : List (α × β)) (j : β) :
    ∑ i, pairCount stream i j = (stream.map Prod.snd).count j := by
  induction stream with
  | nil => simp [pairCount]
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [pairCount, List.count_cons, List.map_cons, beq_iff_eq, Prod.mk.injEq] at ih ⊢
    have hsplit : ∀ i,
        (tl.count (i, j) + if a = i ∧ b = j then 1 else 0) =
        tl.count (i, j) + (if b = j then if a = i then 1 else 0 else 0) := by
      intro i
      by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
    simp_rw [hsplit, sum_add_distrib]
    by_cases hj : b = j
    · simp [hj, ih]
    · simp [hj, ih]

end Empirical

/-! ### Compressed Counter Matrix and Independent-Case Theorem -/

section Compression

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Hash-compressed matrix entry
$M^{\mathrm{comp}}_{a,b} = \sum_{h_1(i) = a,\; h_2(j) = b} M_{i,j}$. -/
@[expose] def compressMatrix [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) (M : α → β → ℝ) (a : γ) (b : δ) : ℝ :=
  ∑ i with h₁ i = a, ∑ j with h₂ j = b, M i j

/-- Collision cross-term
$X = \sum_{(i,j) \neq (k,l),\; h_1(i)=h_1(k),\; h_2(j)=h_2(l)} \Delta_{i,j}\Delta_{k,l}$. -/
@[expose] def collisionTerm [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) (Δ : α → β → ℝ) : ℝ :=
  ∑ p : α × β, ∑ q : α × β,
    if h₁ p.1 = h₁ q.1 ∧ h₂ p.2 = h₂ q.2 ∧ p ≠ q then Δ p.1 p.2 * Δ q.1 q.2 else 0

/-- Single-copy rescaled Counter Matrix estimator
$\Upsilon = \|\tilde{\Delta}\|^2 / (1 - 1 / A)^2$ from Algorithm 3. -/
@[expose] noncomputable def counterMatrixEstimator {A : ℕ}
    (h₁ : α → Fin A) (h₂ : β → Fin A) (Δ : α → β → ℝ) : ℝ :=
  l2DiffSq (compressMatrix h₁ h₂ Δ) / (1 - 1 / (A : ℝ)) ^ 2

omit [Fintype γ] in
theorem marginalLeft_compressMatrix [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) (s : α → β → ℝ) (a : γ) :
    marginalLeft (compressMatrix h₁ h₂ s) a = ∑ i with h₁ i = a, marginalLeft s i := by
  simp only [marginalLeft, compressMatrix]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fiberwise_of_maps_to (g := h₂) (fun _ _ ↦ mem_univ _)]

omit [Fintype δ] in
theorem marginalRight_compressMatrix [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) (s : α → β → ℝ) (b : δ) :
    marginalRight (compressMatrix h₁ h₂ s) b = ∑ j with h₂ j = b, marginalRight s j := by
  simp only [marginalRight, compressMatrix]
  have hswap : ∀ a : γ, (∑ i with h₁ i = a, ∑ j with h₂ j = b, s i j) =
      ∑ j with h₂ j = b, ∑ i with h₁ i = a, s i j := fun _ ↦ sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_fiberwise_of_maps_to (g := h₁) (fun _ _ ↦ mem_univ _)]

/-- Compression commutes with taking the difference matrix:
$\tilde{\Delta}_{a,b} = \tilde{s}_{a,b} - \tilde{p}_a \tilde{q}_b =
\sum_{h_1(i)=a,\, h_2(j)=b} \Delta_{i,j}$ (Section 4.1). -/
theorem diffMatrix_compressMatrix [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) (s : α → β → ℝ) :
    diffMatrix (compressMatrix h₁ h₂ s) = compressMatrix h₁ h₂ (diffMatrix s) := by
  ext a b
  simp only [diffMatrix, productDist, marginalLeft_compressMatrix, marginalRight_compressMatrix,
    compressMatrix, sum_mul_sum, ← sum_sub_distrib]

/-- Double-sum expansion of the compressed squared $\ell_2$ norm:
$\|\tilde{\Delta}\|^2 = \sum_{i,j,k,l} \mathbf{1}_{h_1(i)=h_1(k)} \mathbf{1}_{h_2(j)=h_2(l)}
\Delta_{i,j}\Delta_{k,l}$. -/
theorem l2DiffSq_compressMatrix_eq_quad [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) (Δ : α → β → ℝ) :
    l2DiffSq (compressMatrix h₁ h₂ Δ) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (if h₁ i = h₁ k then (1 : ℝ) else 0) * (if h₂ j = h₂ l then (1 : ℝ) else 0) *
          (Δ i j * Δ k l) := by
  simp only [l2DiffSq, compressMatrix, sq]
  have hexp : ∀ a : γ, ∀ b : δ,
      (∑ i with h₁ i = a, ∑ j with h₂ j = b, Δ i j) *
        (∑ k with h₁ k = a, ∑ l with h₂ l = b, Δ k l) =
      ∑ p : (α × β) × (α × β),
        if h₁ p.1.1 = a ∧ h₁ p.2.1 = a ∧ h₂ p.1.2 = b ∧ h₂ p.2.2 = b then
          Δ p.1.1 p.1.2 * Δ p.2.1 p.2.2
        else 0 := by
    intro a b
    simp only [Fintype.sum_prod_type]
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : h₁ i = a
    · simp only [hi, true_and, ↓reduceIte]
      rw [sum_filter, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : h₂ j = b
      · simp only [hj, true_and, ↓reduceIte]
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        by_cases hk : h₁ k = a
        · simp only [hk, true_and, ↓reduceIte]
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          by_cases hl : h₂ l = b <;> simp [hl]
        · simp [hk]
      · simp [hj]
    · simp [hi]
  simp_rw [hexp]
  rw [← Fintype.sum_prod_type', sum_comm]
  have hrhs :
      (∑ i, ∑ j, ∑ k, ∑ l,
        (if h₁ i = h₁ k then (1 : ℝ) else 0) * (if h₂ j = h₂ l then (1 : ℝ) else 0) *
          (Δ i j * Δ k l)) =
      ∑ p : (α × β) × (α × β),
        (if h₁ p.1.1 = h₁ p.2.1 then (1 : ℝ) else 0) *
          (if h₂ p.1.2 = h₂ p.2.2 then (1 : ℝ) else 0) *
          (Δ p.1.1 p.1.2 * Δ p.2.1 p.2.2) := by
    simp only [Fintype.sum_prod_type]
  rw [hrhs]
  refine sum_congr rfl fun ⟨⟨i, j⟩, ⟨k, l⟩⟩ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  by_cases h1 : h₁ i = h₁ k <;> by_cases h2 : h₂ j = h₂ l
  · simp only [h1, h2, ↓reduceIte, mul_one, one_mul]
    rw [sum_eq_single (h₁ k)]
    · rw [sum_eq_single (h₂ l)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro a _ ha
      refine sum_eq_zero fun b _ ↦ ?_
      simp [ha.symm]
    · intro h; exact absurd (mem_univ _) h
  · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
    refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    split_ifs with hc
    · exact absurd (hc.2.2.1.trans hc.2.2.2.symm) h2
    · rfl
  · simp only [h1, h2, ↓reduceIte, zero_mul]
    refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    split_ifs with hc
    · exact absurd (hc.1.trans hc.2.1.symm) h1
    · rfl
  · simp only [h1, h2, ↓reduceIte, zero_mul]
    refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    split_ifs with hc
    · exact absurd (hc.1.trans hc.2.1.symm) h1
    · rfl

/-- Collision decomposition $\|\tilde{\Delta}\|^2 = \|\Delta\|^2 + X$ (Section 4.1). -/
theorem l2DiffSq_compressMatrix_eq_add_collision
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) (Δ : α → β → ℝ) :
    l2DiffSq (compressMatrix h₁ h₂ Δ) = l2DiffSq Δ + collisionTerm h₁ h₂ Δ := by
  rw [l2DiffSq_compressMatrix_eq_quad, l2DiffSq, collisionTerm]
  have hprod :
      (∑ i, ∑ j, ∑ k, ∑ l,
        (if h₁ i = h₁ k then (1 : ℝ) else 0) * (if h₂ j = h₂ l then (1 : ℝ) else 0) *
          (Δ i j * Δ k l)) =
      ∑ p : α × β, ∑ q : α × β,
        (if h₁ p.1 = h₁ q.1 ∧ h₂ p.2 = h₂ q.2 then Δ p.1 p.2 * Δ q.1 q.2 else 0) := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
      sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    by_cases h1 : h₁ i = h₁ k <;> by_cases h2 : h₂ j = h₂ l <;> simp [h1, h2]
  rw [hprod]
  have hdiag : (∑ i : α, ∑ j : β, Δ i j ^ 2) =
      ∑ p : α × β, ∑ q : α × β, if p = q then Δ p.1 p.2 * Δ q.1 q.2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  rw [hdiag, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

/-- **Theorem (, exact population case, $\ell_1$)**:
If $X$ and $Y$ are independent, the compressed $\ell_1$ difference is identically zero for
every pair of hash functions `h₁, h₂`. -/
theorem l1Diff_compress_eq_zero_of_indep [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) {s : α → β → ℝ} (hind : IsIndependentDist s) :
    l1Diff (diffMatrix (compressMatrix h₁ h₂ s)) = 0 := by
  rw [diffMatrix_compressMatrix, l1Diff_eq_zero_iff]
  intro a b
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  simp [diffMatrix, hind i j]

/-- **Theorem (, exact population case, $\ell_2$)**:
If $X$ and $Y$ are independent, the compressed $\ell_2$ difference is identically zero for
every pair of hash functions `h₁, h₂`. -/
theorem l2Diff_compress_eq_zero_of_indep [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) {s : α → β → ℝ} (hind : IsIndependentDist s) :
    l2Diff (diffMatrix (compressMatrix h₁ h₂ s)) = 0 := by
  rw [diffMatrix_compressMatrix, l2Diff_eq_zero_iff]
  intro a b
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  simp [diffMatrix, hind i j]

/-- **Theorem (, asymptotic convergence, $\ell_1$)**:
If empirical frequencies $\hat{s}^{(N)}$ converge entrywise to an independent joint distribution
$s$, then the compressed $\ell_1$ difference $|\tilde{\Delta}^{(N)}|$ converges to `0`. -/
theorem tendsto_l1Diff_compress_zero_of_indep [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) {sHat : ℕ → α → β → ℝ} {s : α → β → ℝ}
    (hlim : ∀ i j, Tendsto (fun N ↦ sHat N i j) atTop (𝓝 (s i j)))
    (hind : IsIndependentDist s) :
    Tendsto (fun N ↦ l1Diff (diffMatrix (compressMatrix h₁ h₂ (sHat N)))) atTop (𝓝 0) := by
  have hcont : Continuous (fun M : α → β → ℝ ↦ l1Diff (diffMatrix (compressMatrix h₁ h₂ M))) := by
    simp only [l1Diff, compressMatrix, diffMatrix, productDist, marginalLeft, marginalRight]
    fun_prop
  have hvec : Tendsto sHat atTop (𝓝 s) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hlim i j
  simpa [Function.comp_def, l1Diff_compress_eq_zero_of_indep h₁ h₂ hind] using
    (hcont.tendsto s).comp hvec

/-- **Theorem (, asymptotic convergence, $\ell_2$)**:
If empirical frequencies $\hat{s}^{(N)}$ converge entrywise to an independent joint distribution
$s$, then the compressed $\ell_2$ difference $\|\tilde{\Delta}^{(N)}\|$ converges to `0`. -/
theorem tendsto_l2Diff_compress_zero_of_indep [DecidableEq γ] [DecidableEq δ]
    (h₁ : α → γ) (h₂ : β → δ) {sHat : ℕ → α → β → ℝ} {s : α → β → ℝ}
    (hlim : ∀ i j, Tendsto (fun N ↦ sHat N i j) atTop (𝓝 (s i j)))
    (hind : IsIndependentDist s) :
    Tendsto (fun N ↦ l2Diff (diffMatrix (compressMatrix h₁ h₂ (sHat N)))) atTop (𝓝 0) := by
  have hcont : Continuous (fun M : α → β → ℝ ↦ l2Diff (diffMatrix (compressMatrix h₁ h₂ M))) := by
    simp only [l2Diff, l2DiffSq, compressMatrix, diffMatrix, productDist, marginalLeft,
      marginalRight]
    fun_prop
  have hvec : Tendsto sHat atTop (𝓝 s) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hlim i j
  simpa [Function.comp_def, l2Diff_compress_eq_zero_of_indep h₁ h₂ hind] using
    (hcont.tendsto s).comp hvec

end Compression

/-! ### Semantic Characterization and Stream-Sum API -/

section SemanticAPI

variable {α β : Type*}

/-- Entrywise expansion of `diffMatrix` in terms of row and column marginals. -/
theorem diffMatrix_eq_sub_marginals [Fintype α] [Fintype β] (s : α → β → ℝ) (i : α) (j : β) :
    diffMatrix s i j = s i j - (∑ j', s i j') * (∑ i', s i' j) := rfl

/-- Sum-of-squares expansion of `l2DiffSq`. -/
theorem l2DiffSq_eq_sum_sq [Fintype α] [Fintype β] (Δ : α → β → ℝ) :
    l2DiffSq Δ = ∑ i, ∑ j, (Δ i j) ^ 2 := rfl

@[simp]
theorem l2DiffSq_zero [Fintype α] [Fintype β] :
    l2DiffSq (fun (_ : α) (_ : β) ↦ (0 : ℝ)) = 0 := by
  simp [l2DiffSq]

/-- Square of `l2DiffSq` expanded as a double sum of row-squared-norm products. -/
theorem l2DiffSq_sq_eq_sum_mul [Fintype α] [Fintype β] (v : α → β → ℝ) :
    (l2DiffSq v) ^ 2 = ∑ i, ∑ k, (∑ j, (v i j) ^ 2) * (∑ j, (v k j) ^ 2) := by
  simp only [l2DiffSq, sq, Fintype.sum_mul_sum]

/-- Pull a constant factor out of the Frobenius squared-norm sum. -/
theorem sum_mul_sq_eq_mul_l2DiffSq [Fintype α] [Fintype β] (c : ℝ) (Δ : α → β → ℝ) :
    ∑ i, ∑ j, c * (Δ i j) ^ 2 = c * l2DiffSq Δ := by
  simp only [l2DiffSq, mul_sum]

@[simp]
theorem pairCount_nil [DecidableEq α] [DecidableEq β] (i : α) (j : β) :
    pairCount ([] : List (α × β)) i j = 0 := rfl

/-- Step recurrence for empirical pair counts on a cons stream. -/
theorem pairCount_cons [DecidableEq α] [DecidableEq β] (p : α × β) (tl : List (α × β))
    (i : α) (j : β) :
    pairCount (p :: tl) i j = pairCount tl i j + if p.1 = i ∧ p.2 = j then 1 else 0 := by
  rcases p with ⟨a, b⟩
  simp only [pairCount, List.count_cons, beq_iff_eq, Prod.mk.injEq]

/-- Entrywise expansion of `empDiff` in terms of `pairCount` and stream length. -/
theorem empDiff_eq_sub_marginals [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (stream : List (α × β)) (i : α) (j : β) :
    empDiff stream i j =
      (pairCount stream i j : ℝ) / (stream.length : ℝ) -
        (∑ j', (pairCount stream i j' : ℝ) / (stream.length : ℝ)) *
          (∑ i', (pairCount stream i' j : ℝ) / (stream.length : ℝ)) := rfl

private theorem sum_map_pair_eq_sum_pairCount_defs [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β → ℝ) (stream : List (α × β)) :
    (stream.map fun p ↦ f p.1 p.2).sum = ∑ i, ∑ j, (pairCount stream i j : ℝ) * f i j := by
  induction stream with
  | nil => simp [pairCount_nil]
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.sum_cons, ih, pairCount_cons, Nat.cast_add]
    have hsplit : ∀ i j,
        ((pairCount tl i j : ℝ) + ((if a = i ∧ b = j then 1 else 0 : ℕ) : ℝ)) * f i j =
        (pairCount tl i j : ℝ) * f i j + (if a = i then if b = j then f i j else 0 else 0) := by
      intro i j
      by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
      ring
    simp_rw [hsplit, sum_add_distrib]
    have h1 : (∑ i : α, ∑ j : β, if a = i then if b = j then f i j else 0 else 0) = f a b := by
      simp
    rw [h1]
    ring

/-- Bilinear stream-accumulator identity shared by Algorithms 1 and 2:
the normalized empirical covariance of `x p.1` and `y p.2` along `stream` equals
$\sum_{i, j} x_i y_j \hat{\Delta}_{i, j}$. -/
theorem empDiff_bilinear_stream_eq [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (x : α → ℝ) (y : β → ℝ) (stream : List (α × β)) :
    (stream.map fun p ↦ x p.1 * y p.2).sum / (stream.length : ℝ) -
      (stream.map fun p ↦ x p.1).sum * (stream.map fun p ↦ y p.2).sum /
        (stream.length : ℝ) ^ 2 =
      ∑ i, ∑ j, x i * y j * empDiff stream i j := by
  have ht1 : (stream.map fun p ↦ x p.1 * y p.2).sum / (stream.length : ℝ) =
      ∑ i, ∑ j, x i * y j * empJoint stream i j := by
    rw [sum_map_pair_eq_sum_pairCount_defs (fun i j ↦ x i * y j), sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [empJoint]
    ring
  have ht2 : (stream.map fun p ↦ x p.1).sum / (stream.length : ℝ) =
      ∑ i, x i * marginalLeft (empJoint stream) i := by
    rw [sum_map_pair_eq_sum_pairCount_defs (fun i (_ : β) ↦ x i), sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [marginalLeft, empJoint, mul_sum, sum_div]
    refine sum_congr rfl fun j _ ↦ by ring
  have ht3 : (stream.map fun p ↦ y p.2).sum / (stream.length : ℝ) =
      ∑ j, y j * marginalRight (empJoint stream) j := by
    rw [sum_map_pair_eq_sum_pairCount_defs (fun (_ : α) j ↦ y j), sum_comm, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [marginalRight, empJoint, mul_sum, sum_div]
    refine sum_congr rfl fun i _ ↦ by ring
  have hprod :
      (stream.map fun p ↦ x p.1).sum * (stream.map fun p ↦ y p.2).sum /
          (stream.length : ℝ) ^ 2 =
        ∑ i, ∑ j, x i * y j * productDist (empJoint stream) i j := by
    have hdiv :
        (stream.map fun p ↦ x p.1).sum * (stream.map fun p ↦ y p.2).sum /
            (stream.length : ℝ) ^ 2 =
          ((stream.map fun p ↦ x p.1).sum / (stream.length : ℝ)) *
            ((stream.map fun p ↦ y p.2).sum / (stream.length : ℝ)) := by ring
    rw [hdiv, ht2, ht3, Fintype.sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [productDist]
    ring
  rw [ht1, hprod, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [empDiff, diffMatrix]
  ring

/-- Compressed empirical joint matrix entry written as a normalized bucket sum of `pairCount`. -/
theorem compressMatrix_empJoint_eq_div [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : ℕ} (h₁ : α → Fin A) (h₂ : β → Fin A) (stream : List (α × β)) (a b : Fin A) :
    compressMatrix h₁ h₂ (empJoint stream) a b =
      (∑ i with h₁ i = a, ∑ j with h₂ j = b, (pairCount stream i j : ℝ)) /
        (stream.length : ℝ) := by
  rw [compressMatrix, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_div]
  rfl

/-- Compressing into `Fin 1 × Fin 1` collapses a matrix to the total sum of all entries. -/
theorem compressMatrix_fin_one [Fintype α] [Fintype β]
    (h₁ : α → Fin 1) (h₂ : β → Fin 1) (Δ : α → β → ℝ) (a b : Fin 1) :
    compressMatrix h₁ h₂ Δ a b = ∑ i, ∑ j, Δ i j := by
  have ha : a = 0 := Subsingleton.elim a 0
  have hb : b = 0 := Subsingleton.elim b 0
  subst ha; subst hb
  simp only [compressMatrix]
  have hf1 : (univ.filter fun i : α ↦ h₁ i = 0) = univ :=
    filter_true_of_mem fun i _ ↦ Subsingleton.elim (h₁ i) 0
  have hf2 : (univ.filter fun j : β ↦ h₂ j = 0) = univ :=
    filter_true_of_mem fun j _ ↦ Subsingleton.elim (h₂ j) 0
  rw [hf1, hf2]

/-- Scaling formula expressing `counterMatrixEstimator` via `l2DiffSq (compressMatrix ...)`. -/
theorem counterMatrixEstimator_eq_div [Fintype α] [Fintype β] {A : ℕ}
    (h₁ : α → Fin A) (h₂ : β → Fin A) (Δ : α → β → ℝ) :
    counterMatrixEstimator h₁ h₂ Δ =
      l2DiffSq (compressMatrix h₁ h₂ Δ) / (1 - 1 / (A : ℝ)) ^ 2 := rfl

/-- The Counter Matrix estimator vanishes identically on the zero matrix. -/
theorem counterMatrixEstimator_eq_zero_of_eq_zero [Fintype α] [Fintype β] {A : ℕ}
    (h₁ : α → Fin A) (h₂ : β → Fin A) {Δ : α → β → ℝ} (hΔ : ∀ i j, Δ i j = 0) :
    counterMatrixEstimator h₁ h₂ Δ = 0 := by
  simp only [counterMatrixEstimator, l2DiffSq, compressMatrix, hΔ, sum_const_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_div]

end SemanticAPI

end Papers.arxiv_2211_10137

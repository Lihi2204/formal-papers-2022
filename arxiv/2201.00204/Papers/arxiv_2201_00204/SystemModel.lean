module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NOMA Low-Density Spreading System Model, Welch Bounds, and Shannon Limit

This module formalizes the synchronous non-orthogonal multiple access (NOMA) low-density
spreading (LDS) system model over an additive white Gaussian noise (AWGN) channel, column
cross-correlation and total squared correlation (TSC) metrics, the Welch lower bounds on
TSC and maximum cross-correlation, the ternary-alphabet maximum cross-correlation lower
bound for overloaded spreading matrices, column Hamming and Euclidean distance formulas,
unique decodability under a constellation alphabet (including 4QAM and BPSK), and the
overload factor, information rate, and unrestricted Shannon limit from
arXiv:2201.00204v1.

## Main declarations

* `Papers.arxiv_2201_00204.amplitudeDiag`: the diagonal user amplitude matrix
  $\mathbf{D} = \mathrm{diag}(d_1, \dots, d_K)$.
* `Papers.arxiv_2201_00204.receivedSignalSum` and
  `Papers.arxiv_2201_00204.receivedSignalMatrix`: the sum and matrix forms of the
  synchronous LDS-NOMA received signal $\mathbf{y} = \sum_{k=1}^K \mathbf{c}_k d_k x_k + \mathbf{n}
  = \mathbf{C}\mathbf{D}\mathbf{x} + \mathbf{n}$ (Eq. (1)).
* `Papers.arxiv_2201_00204.receivedSignalSum_eq_receivedSignalMatrix`: proof of Eq. (1)
  (`systemModelAWGN`).
* `Papers.arxiv_2201_00204.colNormSq`, `Papers.arxiv_2201_00204.colNorm`,
  `Papers.arxiv_2201_00204.IsColumnNormalized`, and
  `Papers.arxiv_2201_00204.IsComplexColumnNormalized`: column norms and unit-norm column
  normalization $\|\mathbf{c}_k\| = 1$.
* `Papers.arxiv_2201_00204.IsOverloaded`: overloaded spreading dimension predicate $K > L$.
* `Papers.arxiv_2201_00204.colCrossCorr`, `Papers.arxiv_2201_00204.maxCrossCorr`,
  `Papers.arxiv_2201_00204.totalSquaredCorr`, and
  `Papers.arxiv_2201_00204.unorderedTotalSquaredCorr`: column cross-correlations, maximum
  off-diagonal cross-correlation, and ordered/unordered total squared correlation (TSC).
* `Papers.arxiv_2201_00204.welch_bound_totalSquaredCorr`,
  `Papers.arxiv_2201_00204.welch_bound_maxCrossCorr_sq`, and
  `Papers.arxiv_2201_00204.welch_bound_maxCrossCorr`: Welch lower bounds on TSC and maximum
  cross-correlation.
* `Papers.arxiv_2201_00204.IsScaledTernaryMatrix` and
  `Papers.arxiv_2201_00204.one_div_le_maxCrossCorr_of_isScaledTernaryMatrix`: alphabet
  optimality lower bound $c_{\max} \ge 1/s$ for overloaded $\{0, \pm 1/\sqrt{s}\}$-valued
  unit-norm spreading matrices.
* `Papers.arxiv_2201_00204.colSupport`, `Papers.arxiv_2201_00204.colSparsity`,
  `Papers.arxiv_2201_00204.colHammingDist`, `Papers.arxiv_2201_00204.colSupportHammingDist`,
  `Papers.arxiv_2201_00204.colEuclideanDistSq`, `Papers.arxiv_2201_00204.colEuclideanDist`,
  and `Papers.arxiv_2201_00204.minColEuclideanDist`: column support, sparsity, Hamming
  distance, Euclidean distance, and minimum pairwise column Euclidean distance.
* `Papers.arxiv_2201_00204.IsUniquelyDecodable`,
  `Papers.arxiv_2201_00204.fourQAMComplex`, `Papers.arxiv_2201_00204.bpskAlphabet`,
  and `Papers.arxiv_2201_00204.bpskIntAlphabet`: unique decodability under a constellation
  alphabet and collision lifting from $\{\pm 1\}$ to 4QAM.
* `Papers.arxiv_2201_00204.overloadFactor`, `Papers.arxiv_2201_00204.infoRateLDS`,
  `Papers.arxiv_2201_00204.shannonLimitEbN0`, `Papers.arxiv_2201_00204.decibels`, and
  `Papers.arxiv_2201_00204.shannonLimitEbN0_le_iff_le_logb`: overload factor $\beta = K/L$,
  information rate $\eta_{\mathrm{LDS}} = c_r b_s (K/L)$, unrestricted Shannon limit
  $E_b/N_0 = (2^{\eta_{\mathrm{LDS}}} - 1)/\eta_{\mathrm{LDS}}$, decibel conversion, and
  verified linear and dB numerical bounds for the $7 \times 9$ and $13 \times 15$ systems.

## Source correspondence

* Section II, Eq. (1) (, lines 575–581):
  `amplitudeDiag`, `receivedSignalSum`, `receivedSignalMatrix`,
  `receivedSignalSum_eq_receivedSignalMatrix`, `IsColumnNormalized`,
  `IsComplexColumnNormalized`.
* Section III.A (lines 618–621) and Section V.B (lines 850–873):
  `IsOverloaded`, `colCrossCorr`, `maxCrossCorr`, `totalSquaredCorr`,
  `unorderedTotalSquaredCorr`, `welch_bound_totalSquaredCorr`,
  `welch_bound_maxCrossCorr`, `IsScaledTernaryMatrix`,
  `one_div_le_maxCrossCorr_of_isScaledTernaryMatrix`, `colHammingDist`,
  `colSupportHammingDist`, `colEuclideanDistSq`, `colEuclideanDist`, `minColEuclideanDist`.
* Section VI (lines 890–900):
  `IsUniquelyDecodable`, `fourQAMComplex`, `overloadFactor`, `infoRateLDS`,
  `shannonLimitEbN0`, `decibels`, `shannonLimitEbN0_le_iff_le_logb`,
  `infoRateLDS_seven_nine`, `infoRateLDS_thirteen_fifteen`,
  `abs_shannonLimitEbN0_seven_nine_sub_lt`, `abs_shannonLimitEbN0_thirteen_fifteen_sub_lt`,
  `abs_decibels_shannonLimitEbN0_seven_nine_sub_lt`,
  `abs_decibels_shannonLimitEbN0_thirteen_fifteen_sub_lt`.

## Formalization Notes

* In Section V.B (line 863), the paper writes the TSC of the $(q^2+q+1)\times(q^2+q+2)$
  Stage-1 spreading matrix as $(q^2+q+2) + \frac{(q^2+q+1)(q^2+q)}{2(q+1)^2} + \frac{1}{q+1}$,
  which counts each unordered off-diagonal column pair $\{v, \lambda\}$ ($v \ne \lambda$)
  once rather than twice (whereas the standard ordered double sum compared against the Welch
  bound $K^2/L$ in line 853 counts both $(v, \lambda)$ and $(\lambda, v)$). Both
  `totalSquaredCorr` (ordered double sum) and `unorderedTotalSquaredCorr` (diagonal plus
  unordered off-diagonal sum) are formalized here along with their exact algebraic relation
  `IsColumnNormalized.totalSquaredCorr_eq_two_mul_unorderedTotalSquaredCorr_sub_card`.
-/

@[expose] public section

namespace Papers.arxiv_2201_00204

open scoped BigOperators Matrix Finset

/-! ### Section II: Synchronous LDS-NOMA System Model -/

/-- The $k$-th column of a spreading matrix $\mathbf{C} \in R^{L \times K}$ as a vector
$\mathbf{c}_k : L \to R$. -/
def spreadingCol {L K R : Type*} (C : Matrix L K R) (k : K) : L → R := fun i ↦ C i k

/-- Unfolding lemma for `spreadingCol`. -/
theorem spreadingCol_def {L K R : Type*} (C : Matrix L K R) (k : K) :
    spreadingCol C k = fun i ↦ C i k := rfl

/-- Component evaluation of `spreadingCol`. -/
@[simp, grind =] theorem spreadingCol_apply {L K R : Type*} (C : Matrix L K R) (k : K) (i : L) :
    spreadingCol C k i = C i k := rfl

/-- The diagonal $K \times K$ matrix $\mathbf{D} = \mathrm{diag}(d_1, \dots, d_K)$ hosting
the users' amplitudes (Section II, line 580). -/
def amplitudeDiag {K : Type*} [DecidableEq K] {R : Type*} [Zero R] (d : K → R) : Matrix K K R :=
  Matrix.diagonal d

/-- Unfolding lemma for `amplitudeDiag`. -/
theorem amplitudeDiag_def {K : Type*} [DecidableEq K] {R : Type*} [Zero R] (d : K → R) :
    amplitudeDiag d = Matrix.diagonal d := rfl

/-- Diagonal entry evaluation of `amplitudeDiag`. -/
@[simp, grind =] theorem amplitudeDiag_apply_self {K : Type*} [DecidableEq K] {R : Type*} [Zero R]
    (d : K → R) (k : K) : amplitudeDiag d k k = d k :=
  Matrix.diagonal_apply_eq d k

/-- Off-diagonal entry evaluation of `amplitudeDiag`. -/
theorem amplitudeDiag_apply_ne {K : Type*} [DecidableEq K] {R : Type*} [Zero R]
    (d : K → R) {k l : K} (h : k ≠ l) : amplitudeDiag d k l = 0 :=
  Matrix.diagonal_apply_ne d h

/-- The received signal vector in summation form
$\mathbf{y} = \sum_{k=1}^K \mathbf{c}_k d_k x_k + \mathbf{n}$ (Section II, Eq. (1), first line). -/
def receivedSignalSum {L K : Type*} [Fintype K] {R : Type*} [CommSemiring R]
    (C : Matrix L K R) (d x : K → R) (n : L → R) : L → R :=
  (∑ k : K, (d k * x k) • spreadingCol C k) + n

/-- Unfolding lemma for `receivedSignalSum`. -/
theorem receivedSignalSum_def {L K : Type*} [Fintype K] {R : Type*} [CommSemiring R]
    (C : Matrix L K R) (d x : K → R) (n : L → R) :
    receivedSignalSum C d x n = (∑ k : K, (d k * x k) • spreadingCol C k) + n := rfl

/-- Component evaluation of `receivedSignalSum`. -/
@[simp, grind =] theorem receivedSignalSum_apply {L K : Type*} [Fintype K] {R : Type*}
    [CommSemiring R] (C : Matrix L K R) (d x : K → R) (n : L → R) (i : L) :
    receivedSignalSum C d x n i = (∑ k : K, C i k * (d k * x k)) + n i := by
  simp [receivedSignalSum, spreadingCol, Finset.sum_apply, smul_eq_mul, mul_comm]

/-- The received signal vector in matrix form
$\mathbf{y} = \mathbf{C}\mathbf{D}\mathbf{x} + \mathbf{n}$ (Section II, Eq. (1), second line). -/
def receivedSignalMatrix {L K : Type*} [Fintype K] [DecidableEq K] {R : Type*} [CommSemiring R]
    (C : Matrix L K R) (d x : K → R) (n : L → R) : L → R :=
  (C * amplitudeDiag d).mulVec x + n

/-- Unfolding lemma for `receivedSignalMatrix`. -/
theorem receivedSignalMatrix_def {L K : Type*} [Fintype K] [DecidableEq K]
    {R : Type*} [CommSemiring R] (C : Matrix L K R) (d x : K → R) (n : L → R) :
    receivedSignalMatrix C d x n = (C * amplitudeDiag d).mulVec x + n := rfl

/-- Component evaluation of `receivedSignalMatrix`. -/
@[simp, grind =] theorem receivedSignalMatrix_apply {L K : Type*} [Fintype K] [DecidableEq K]
    {R : Type*} [CommSemiring R] (C : Matrix L K R) (d x : K → R) (n : L → R) (i : L) :
    receivedSignalMatrix C d x n i = (∑ k : K, C i k * d k * x k) + n i := by
  simp [receivedSignalMatrix, amplitudeDiag, Matrix.mulVec, dotProduct]

/-- **Equation (1)** (, Section II, lines 577–579): the user-by-user
superposition $\sum_{k=1}^K \mathbf{c}_k d_k x_k + \mathbf{n}$ equals the matrix-vector product
$\mathbf{C}\mathbf{D}\mathbf{x} + \mathbf{n}$. -/
theorem receivedSignalSum_eq_receivedSignalMatrix {L K : Type*} [Fintype K] [DecidableEq K]
    {R : Type*} [CommSemiring R] (C : Matrix L K R) (d x : K → R) (n : L → R) :
    receivedSignalSum C d x n = receivedSignalMatrix C d x n := by
  ext i; simp [mul_assoc]

/-- Componentwise form of **Equation (1)**. -/
theorem receivedSignalSum_apply_eq_receivedSignalMatrix_apply
    {L K : Type*} [Fintype K] [DecidableEq K] {R : Type*} [CommSemiring R]
    (C : Matrix L K R) (d x : K → R) (n : L → R) (i : L) :
    receivedSignalSum C d x n i = receivedSignalMatrix C d x n i :=
  congrFun (receivedSignalSum_eq_receivedSignalMatrix C d x n) i

/-! ### Column Norms and Unit-Norm Column Normalization -/

/-- Squared Euclidean norm $\|\mathbf{c}_k\|^2 = \sum_{i \in L} C_{i,k}^2$ of the $k$-th column
of a real spreading matrix $\mathbf{C}$. -/
def colNormSq {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) : ℝ := ∑ i : L, (C i k) ^ 2

/-- Unfolding lemma for `colNormSq`. -/
theorem colNormSq_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colNormSq C k = ∑ i : L, (C i k) ^ 2 := rfl

/-- The squared column norm `colNormSq` is always nonnegative. -/
theorem colNormSq_nonneg {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    0 ≤ colNormSq C k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean norm $\|\mathbf{c}_k\| = \sqrt{\sum_{i \in L} C_{i,k}^2}$ of the $k$-th column
of a real spreading matrix $\mathbf{C}$. -/
noncomputable def colNorm {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) : ℝ :=
  Real.sqrt (colNormSq C k)

/-- Unfolding lemma for `colNorm`. -/
theorem colNorm_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colNorm C k = Real.sqrt (colNormSq C k) := rfl

/-- The column norm `colNorm` is always nonnegative. -/
theorem colNorm_nonneg {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    0 ≤ colNorm C k := Real.sqrt_nonneg _

/-- Squaring `colNorm` recovers `colNormSq`. -/
@[simp, grind =] theorem colNorm_sq {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    (colNorm C k) ^ 2 = colNormSq C k := Real.sq_sqrt (colNormSq_nonneg C k)

/-- A real spreading matrix $\mathbf{C}$ is column-normalized if every column has Euclidean
norm $1$: $\|\mathbf{c}_k\| = 1$ for all $k$ (Section II, line 580). -/
def IsColumnNormalized {L K : Type*} [Fintype L] (C : Matrix L K ℝ) : Prop :=
  ∀ k : K, colNorm C k = 1

/-- Unfolding lemma for `IsColumnNormalized`. -/
theorem isColumnNormalized_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) :
    IsColumnNormalized C = (∀ k : K, colNorm C k = 1) := rfl

/-- Characterization of `IsColumnNormalized`. -/
@[simp, grind =] theorem isColumnNormalized_iff {L K : Type*} [Fintype L] (C : Matrix L K ℝ) :
    IsColumnNormalized C ↔ ∀ k : K, colNorm C k = 1 := Iff.rfl

/-- Every column of a column-normalized spreading matrix has unit norm. -/
theorem IsColumnNormalized.colNorm_eq_one {L K : Type*} [Fintype L] {C : Matrix L K ℝ}
    (hC : IsColumnNormalized C) (k : K) : colNorm C k = 1 := hC k

/-- Every column of a column-normalized spreading matrix has unit squared norm. -/
theorem IsColumnNormalized.colNormSq_eq_one {L K : Type*} [Fintype L] {C : Matrix L K ℝ}
    (hC : IsColumnNormalized C) (k : K) : colNormSq C k = 1 := by
  have h := congrArg (fun x : ℝ ↦ x ^ 2) (hC k); simpa [colNorm_sq] using h

/-- A real spreading matrix is column-normalized if and only if every column has unit squared
Euclidean norm. -/
theorem isColumnNormalized_iff_colNormSq {L K : Type*} [Fintype L] (C : Matrix L K ℝ) :
    IsColumnNormalized C ↔ ∀ k : K, colNormSq C k = 1 :=
  ⟨fun hC k ↦ hC.colNormSq_eq_one k, fun h k ↦ by simp [colNorm, h k]⟩

/-- Sum of squared column norms of a column-normalized spreading matrix equals the number of
columns. -/
theorem IsColumnNormalized.sum_colNormSq {L K : Type*} [Fintype L] [Fintype K]
    {C : Matrix L K ℝ} (hC : IsColumnNormalized C) :
    (∑ k : K, colNormSq C k) = (Fintype.card K : ℝ) := by
  simp [hC.colNormSq_eq_one]

/-- Total sum of squared entries of a column-normalized spreading matrix equals the number of
columns. -/
theorem IsColumnNormalized.sum_sq_entries {L K : Type*} [Fintype L] [Fintype K]
    {C : Matrix L K ℝ} (hC : IsColumnNormalized C) :
    (∑ i : L, ∑ k : K, (C i k) ^ 2) = (Fintype.card K : ℝ) := by
  rw [Finset.sum_comm]; exact hC.sum_colNormSq

/-- A complex spreading matrix $\mathbf{C} \in \mathbb{C}^{L \times K}$ is column-normalized if
$\sum_{i \in L} \|C_{i,k}\|^2 = 1$ for every user $k$ (Section II, line 580). -/
def IsComplexColumnNormalized {L K : Type*} [Fintype L] (C : Matrix L K ℂ) : Prop :=
  ∀ k : K, (∑ i : L, ‖C i k‖ ^ 2) = 1

/-- Unfolding lemma for `IsComplexColumnNormalized`. -/
theorem isComplexColumnNormalized_def {L K : Type*} [Fintype L] (C : Matrix L K ℂ) :
    IsComplexColumnNormalized C = (∀ k : K, (∑ i : L, ‖C i k‖ ^ 2) = 1) := rfl

/-- Characterization of `IsComplexColumnNormalized`. -/
@[simp, grind =] theorem isComplexColumnNormalized_iff {L K : Type*} [Fintype L]
    (C : Matrix L K ℂ) : IsComplexColumnNormalized C ↔ ∀ k : K, (∑ i : L, ‖C i k‖ ^ 2) = 1 :=
  Iff.rfl

/-- Embedding a column-normalized real spreading matrix into $\mathbb{C}^{L \times K}$ produces
a complex column-normalized spreading matrix. -/
theorem IsColumnNormalized.isComplexColumnNormalized_ofReal {L K : Type*} [Fintype L]
    {C : Matrix L K ℝ} (hC : IsColumnNormalized C) :
    IsComplexColumnNormalized (C.map Complex.ofReal) := fun k ↦ by
  simpa [colNormSq, Complex.norm_real, sq_abs] using hC.colNormSq_eq_one k

/-! ### Section III.A: Overloaded Spreading Dimension Predicate -/

/-- A spreading matrix index pair $(L, K)$ is **overloaded** if the number of users (columns)
exceeds the spreading length (rows): $K > L$ (Section III.A, line 621). -/
def IsOverloaded (L K : Type*) [Fintype L] [Fintype K] : Prop :=
  Fintype.card L < Fintype.card K

/-- Unfolding lemma for `IsOverloaded`. -/
theorem isOverloaded_def (L K : Type*) [Fintype L] [Fintype K] :
    IsOverloaded L K = (Fintype.card L < Fintype.card K) := rfl

/-- Characterization of `IsOverloaded`. -/
@[simp, grind =] theorem isOverloaded_iff (L K : Type*) [Fintype L] [Fintype K] :
    IsOverloaded L K ↔ Fintype.card L < Fintype.card K := Iff.rfl

/-- An index pair `(Fin l, Fin k)` is overloaded whenever `l < k`. -/
theorem isOverloaded_fin {l k : ℕ} (h : l < k) : IsOverloaded (Fin l) (Fin k) := by
  simpa [IsOverloaded] using h

/-- An index pair `(ZMod n, Fin (n + m))` is overloaded whenever `0 < m`. -/
theorem isOverloaded_zmod_fin_succ (n : ℕ) [NeZero n] (m : ℕ) (hm : 0 < m) :
    IsOverloaded (ZMod n) (Fin (n + m)) := by
  rw [isOverloaded_iff, ZMod.card, Fintype.card_fin]; exact Nat.lt_add_of_pos_right hm

/-- Adjoining one extra user column `Option (ZMod n)` to row index set `ZMod n` produces an
overloaded spreading matrix of dimensions $n \times (n + 1)$. -/
theorem isOverloaded_zmod_option (n : ℕ) [NeZero n] :
    IsOverloaded (ZMod n) (Option (ZMod n)) := by
  rw [isOverloaded_iff, Fintype.card_option, ZMod.card]; exact Nat.lt_succ_self n

/-- In an overloaded system with a nonempty row index set `L`, the column index set `K` has
cardinality at least $2$, hence is `Nontrivial`. -/
theorem IsOverloaded.nontrivial_right {L K : Type*} [Fintype L] [Nonempty L] [Fintype K]
    (h : IsOverloaded L K) : Nontrivial K := by
  rw [← Fintype.one_lt_card_iff_nontrivial]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt Fintype.card_pos) h

/-! ### Section III.A & Section V.B: Cross-Correlations and Total Squared Correlation (TSC) -/

/-- The cross-correlation $\rho_{v,\lambda} = \mathbf{c}_v \cdot \mathbf{c}_\lambda
= \sum_{i \in L} C_{i,v} C_{i,\lambda}$ between columns $v$ and $l$ of a real spreading matrix
$\mathbf{C}$ (Section V.B, lines 850–863). -/
def colCrossCorr {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) : ℝ :=
  ∑ i : L, C i v * C i l

/-- Unfolding lemma for `colCrossCorr`. -/
theorem colCrossCorr_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colCrossCorr C v l = ∑ i : L, C i v * C i l := rfl

/-- Symmetry of column cross-correlation: $\rho_{v,\lambda} = \rho_{\lambda,v}$. -/
theorem colCrossCorr_comm {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colCrossCorr C v l = colCrossCorr C l v := by simp only [colCrossCorr, mul_comm]

/-- Self cross-correlation of column $k$ equals its squared Euclidean norm `colNormSq C k`. -/
@[simp, grind =] theorem colCrossCorr_self {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colCrossCorr C k k = colNormSq C k := by simp only [colCrossCorr, colNormSq, sq]

/-- For a column-normalized spreading matrix, every column has self cross-correlation $1$. -/
theorem IsColumnNormalized.colCrossCorr_self_eq_one {L K : Type*} [Fintype L]
    {C : Matrix L K ℝ} (hC : IsColumnNormalized C) (k : K) : colCrossCorr C k k = 1 := by
  rw [colCrossCorr_self, hC.colNormSq_eq_one]

/-- The finite set of absolute off-diagonal column cross-correlations
$\{|\rho_{v,\lambda}| : v \ne \lambda\}$ of a real spreading matrix $\mathbf{C}$. -/
noncomputable def offDiagCrossCorrSet {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) : Finset ℝ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : K × K ↦ p.1 ≠ p.2)).image
    (fun p ↦ |colCrossCorr C p.1 p.2|)

/-- Unfolding lemma for `offDiagCrossCorrSet`. -/
theorem offDiagCrossCorrSet_def {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) :
    offDiagCrossCorrSet C =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : K × K ↦ p.1 ≠ p.2)).image
        (fun p ↦ |colCrossCorr C p.1 p.2|) := rfl

/-- Membership characterization for `offDiagCrossCorrSet`. -/
@[simp, grind =] theorem mem_offDiagCrossCorrSet_iff {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) (r : ℝ) :
    r ∈ offDiagCrossCorrSet C ↔ ∃ v l : K, v ≠ l ∧ |colCrossCorr C v l| = r := by
  simp only [offDiagCrossCorrSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]

/-- For any distinct columns $v \ne l$, `|colCrossCorr C v l|` belongs to
`offDiagCrossCorrSet C`. -/
theorem abs_colCrossCorr_mem_offDiagCrossCorrSet {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) {v l : K} (h : v ≠ l) :
    |colCrossCorr C v l| ∈ offDiagCrossCorrSet C :=
  (mem_offDiagCrossCorrSet_iff C _).2 ⟨v, l, h, rfl⟩

/-- When `K` has at least two distinct elements, `offDiagCrossCorrSet C` is nonempty. -/
theorem offDiagCrossCorrSet_nonempty {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    [Nontrivial K] (C : Matrix L K ℝ) : (offDiagCrossCorrSet C).Nonempty := by
  rcases exists_pair_ne K with ⟨v, l, hne⟩
  exact ⟨|colCrossCorr C v l|, abs_colCrossCorr_mem_offDiagCrossCorrSet C hne⟩

/-- The maximum off-diagonal cross-correlation
$c_{\max}(\mathbf{C}) = \max_{v \ne \lambda} |\rho_{v,\lambda}|$ of a real spreading matrix
$\mathbf{C}$ (Section III.A, line 621; Section V.B, line 850), defaulting to $0$ when $K$ has
at most one column. -/
noncomputable def maxCrossCorr {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) : ℝ :=
  if h : (offDiagCrossCorrSet C).Nonempty then (offDiagCrossCorrSet C).max' h else 0

/-- Unfolding lemma for `maxCrossCorr`. -/
theorem maxCrossCorr_def {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) :
    maxCrossCorr C =
      if h : (offDiagCrossCorrSet C).Nonempty then (offDiagCrossCorrSet C).max' h else 0 := rfl

/-- The maximum cross-correlation `maxCrossCorr` is always nonnegative. -/
theorem maxCrossCorr_nonneg {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) : 0 ≤ maxCrossCorr C := by
  unfold maxCrossCorr
  split_ifs with h
  · rcases h with ⟨r, hr⟩
    rcases (mem_offDiagCrossCorrSet_iff C r).mp hr with ⟨v, l, _, rfl⟩
    exact le_trans (abs_nonneg _) (Finset.le_max' _ _ hr)
  · exact le_rfl

/-- Every off-diagonal cross-correlation is bounded in absolute value by `maxCrossCorr C`. -/
theorem abs_colCrossCorr_le_maxCrossCorr {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) {v l : K} (h : v ≠ l) : |colCrossCorr C v l| ≤ maxCrossCorr C := by
  have hmem := abs_colCrossCorr_mem_offDiagCrossCorrSet C h
  have hne : (offDiagCrossCorrSet C).Nonempty := ⟨_, hmem⟩
  simp only [maxCrossCorr, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ hmem

/-- Every squared off-diagonal cross-correlation is bounded by `(maxCrossCorr C) ^ 2`. -/
theorem sq_colCrossCorr_le_sq_maxCrossCorr {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) {v l : K} (h : v ≠ l) :
    (colCrossCorr C v l) ^ 2 ≤ (maxCrossCorr C) ^ 2 := by
  rw [← sq_abs (colCrossCorr C v l)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_colCrossCorr_le_maxCrossCorr C h) 2

/-- Upper-bound characterization of `maxCrossCorr C` when `K` has at least two columns. -/
theorem maxCrossCorr_le_iff {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K] [Nontrivial K]
    (C : Matrix L K ℝ) (B : ℝ) :
    maxCrossCorr C ≤ B ↔ ∀ v l : K, v ≠ l → |colCrossCorr C v l| ≤ B := by
  have hne : (offDiagCrossCorrSet C).Nonempty := offDiagCrossCorrSet_nonempty C
  simp only [maxCrossCorr, hne, ↓reduceDIte, Finset.max'_le_iff, mem_offDiagCrossCorrSet_iff]
  exact ⟨fun h v l hvl ↦ h _ ⟨v, l, hvl, rfl⟩, by rintro h _ ⟨v, l, hvl, rfl⟩; exact h v l hvl⟩

/-- If every off-diagonal cross-correlation is at most $B$ in absolute value and some distinct
pair achieves $B$, then `maxCrossCorr C = B`. -/
theorem maxCrossCorr_eq_of_le_of_exists {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) {B : ℝ} (hle : ∀ v l : K, v ≠ l → |colCrossCorr C v l| ≤ B)
    (hex : ∃ v l : K, v ≠ l ∧ |colCrossCorr C v l| = B) : maxCrossCorr C = B := by
  rcases hex with ⟨v₀, l₀, hne₀, hB₀⟩
  have : Nontrivial K := ⟨⟨v₀, l₀, hne₀⟩⟩
  exact le_antisymm ((maxCrossCorr_le_iff C B).2 hle)
    (hB₀ ▸ abs_colCrossCorr_le_maxCrossCorr C hne₀)

/-- The ordered total squared correlation (TSC)
$\mathsf{TSC}(\mathbf{C}) = \sum_{v \in K} \sum_{\lambda \in K} \rho_{v,\lambda}^2$ of a real
spreading matrix $\mathbf{C}$ (Section V.B, line 853). -/
def totalSquaredCorr {L K : Type*} [Fintype L] [Fintype K] (C : Matrix L K ℝ) : ℝ :=
  ∑ v : K, ∑ l : K, (colCrossCorr C v l) ^ 2

/-- Unfolding lemma for `totalSquaredCorr`. -/
theorem totalSquaredCorr_def {L K : Type*} [Fintype L] [Fintype K] (C : Matrix L K ℝ) :
    totalSquaredCorr C = ∑ v : K, ∑ l : K, (colCrossCorr C v l) ^ 2 := rfl

/-- The total squared correlation `totalSquaredCorr` is always nonnegative. -/
theorem totalSquaredCorr_nonneg {L K : Type*} [Fintype L] [Fintype K] (C : Matrix L K ℝ) :
    0 ≤ totalSquaredCorr C :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem sq_sum_eq_sum_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ x : α, f x) ^ 2 = ∑ x : α, ∑ y : α, f x * f y := by
  rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _

/-- Row-Gram identity for total squared correlation:
$\sum_{v,\lambda \in K} (\sum_{i \in L} C_{i,v} C_{i,\lambda})^2
= \sum_{i,j \in L} (\sum_{k \in K} C_{i,k} C_{j,k})^2$. -/
theorem totalSquaredCorr_eq_sum_gram {L K : Type*} [Fintype L] [Fintype K]
    (C : Matrix L K ℝ) :
    totalSquaredCorr C = ∑ i : L, ∑ j : L, (∑ k : K, C i k * C j k) ^ 2 := by
  simp only [totalSquaredCorr, colCrossCorr, sq_sum_eq_sum_sum]
  have hterm :
      (∑ v : K, ∑ l : K, ∑ i : L, ∑ j : L, (C i v * C i l) * (C j v * C j l)) =
        ∑ v : K, ∑ l : K, ∑ i : L, ∑ j : L, (C i v * C j v) * (C i l * C j l) :=
    Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm]
  trans ∑ v : K, ∑ i : L, ∑ l : K, ∑ j : L, (C i v * C j v) * (C i l * C j l)
  · exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  trans ∑ i : L, ∑ v : K, ∑ j : L, ∑ l : K, (C i v * C j v) * (C i l * C j l)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Decomposition of `totalSquaredCorr` into diagonal self-correlations and ordered off-diagonal
cross-correlations. -/
theorem totalSquaredCorr_eq_diag_add_offDiag {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) :
    totalSquaredCorr C =
      (∑ k : K, (colCrossCorr C k k) ^ 2) +
        ∑ v : K, ∑ l ∈ Finset.univ.erase v, (colCrossCorr C v l) ^ 2 := by
  rw [totalSquaredCorr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦
    (Finset.add_sum_erase Finset.univ (fun l ↦ (colCrossCorr C v l) ^ 2)
      (Finset.mem_univ v)).symm

/-- For a column-normalized spreading matrix, `totalSquaredCorr` equals the number of columns $K$
plus the ordered sum of squared off-diagonal cross-correlations. -/
theorem IsColumnNormalized.totalSquaredCorr_eq_card_add_sum_offDiag {L K : Type*}
    [Fintype L] [Fintype K] [DecidableEq K] {C : Matrix L K ℝ} (hC : IsColumnNormalized C) :
    totalSquaredCorr C =
      (Fintype.card K : ℝ) +
        ∑ v : K, ∑ l ∈ Finset.univ.erase v, (colCrossCorr C v l) ^ 2 := by
  rw [totalSquaredCorr_eq_diag_add_offDiag]
  have hdiag : (∑ k : K, (colCrossCorr C k k) ^ 2) = (Fintype.card K : ℝ) := by
    simp [hC.colNormSq_eq_one]
  rw [hdiag]

/-- The unordered-pair total squared correlation used in Section V.B (line 863), where diagonal
self-correlations contribute $\sum_{k \in K} \rho_{k,k}^2$ and each unordered off-diagonal column
pair $\{v, \lambda\}$ ($v \ne \lambda$) is counted once rather than twice. -/
noncomputable def unorderedTotalSquaredCorr {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) : ℝ :=
  (∑ k : K, (colCrossCorr C k k) ^ 2) +
    (∑ v : K, ∑ l ∈ Finset.univ.erase v, (colCrossCorr C v l) ^ 2) / 2

/-- Unfolding lemma for `unorderedTotalSquaredCorr`. -/
theorem unorderedTotalSquaredCorr_def {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) :
    unorderedTotalSquaredCorr C =
      (∑ k : K, (colCrossCorr C k k) ^ 2) +
        (∑ v : K, ∑ l ∈ Finset.univ.erase v, (colCrossCorr C v l) ^ 2) / 2 := rfl

/-- For a column-normalized spreading matrix, `unorderedTotalSquaredCorr` equals $K$ plus half
the ordered sum of squared off-diagonal cross-correlations. -/
theorem IsColumnNormalized.unorderedTotalSquaredCorr_eq_card_add_half_sum_offDiag
    {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K] {C : Matrix L K ℝ}
    (hC : IsColumnNormalized C) :
    unorderedTotalSquaredCorr C =
      (Fintype.card K : ℝ) +
        (∑ v : K, ∑ l ∈ Finset.univ.erase v, (colCrossCorr C v l) ^ 2) / 2 := by
  rw [unorderedTotalSquaredCorr_def]
  have hdiag : (∑ k : K, (colCrossCorr C k k) ^ 2) = (Fintype.card K : ℝ) := by
    simp [hC.colNormSq_eq_one]
  rw [hdiag]

/-- Exact algebraic relation between the ordered double-sum TSC (`totalSquaredCorr`) and the
unordered-pair TSC (`unorderedTotalSquaredCorr`) for any column-normalized spreading matrix:
$\mathsf{TSC}_{\mathrm{ord}}(\mathbf{C}) = 2\,\mathsf{TSC}_{\mathrm{unord}}(\mathbf{C}) - K$. -/
theorem IsColumnNormalized.totalSquaredCorr_eq_two_mul_unorderedTotalSquaredCorr_sub_card
    {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K] {C : Matrix L K ℝ}
    (hC : IsColumnNormalized C) :
    totalSquaredCorr C = 2 * unorderedTotalSquaredCorr C - (Fintype.card K : ℝ) := by
  have h1 := hC.totalSquaredCorr_eq_card_add_sum_offDiag
  have h2 := hC.unorderedTotalSquaredCorr_eq_card_add_half_sum_offDiag
  linarith

/-! ### Welch Lower Bounds on Total Squared Correlation and Maximum Cross-Correlation -/

/-- **Welch Lower Bound on Total Squared Correlation** (Section III.A & Section V.B, line 853):
for any column-normalized real spreading matrix $\mathbf{C} \in \mathbb{R}^{L \times K}$ with
$L > 0$, $\mathsf{TSC}(\mathbf{C}) \ge K^2 / L$. -/
theorem welch_bound_totalSquaredCorr {L K : Type*} [Fintype L] [Nonempty L] [Fintype K]
    {C : Matrix L K ℝ} (hC : IsColumnNormalized C) :
    (Fintype.card K : ℝ) ^ 2 / (Fintype.card L : ℝ) ≤ totalSquaredCorr C := by
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hLpos]
  have hdiag : (∑ i : L, (∑ k : K, (C i k) ^ 2) ^ 2) ≤ totalSquaredCorr C := by
    rw [totalSquaredCorr_eq_sum_gram]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [sq] using Finset.single_le_sum
      (f := fun j : L ↦ (∑ k : K, C i k * C j k) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hcs :
      (∑ i : L, ∑ k : K, (C i k) ^ 2) ^ 2 ≤
        (Fintype.card L : ℝ) * ∑ i : L, (∑ k : K, (C i k) ^ 2) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset L))
      (f := fun i : L ↦ ∑ k : K, (C i k) ^ 2))
  rw [hC.sum_sq_entries] at hcs
  refine le_trans hcs ?_
  rw [mul_comm (totalSquaredCorr C)]
  exact mul_le_mul_of_nonneg_left hdiag (le_of_lt hLpos)

/-- Upper bound on `totalSquaredCorr C` in terms of `maxCrossCorr C` for a column-normalized
spreading matrix: $\mathsf{TSC}(\mathbf{C}) \le K + K(K-1) c_{\max}(\mathbf{C})^2$. -/
theorem IsColumnNormalized.totalSquaredCorr_le_card_add_card_mul_pred_mul_sq_maxCrossCorr
    {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K] {C : Matrix L K ℝ}
    (hC : IsColumnNormalized C) (hK : 1 < Fintype.card K) :
    totalSquaredCorr C ≤
      (Fintype.card K : ℝ) +
        (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) * (maxCrossCorr C) ^ 2 := by
  rw [hC.totalSquaredCorr_eq_card_add_sum_offDiag]
  have hinner : ∀ v : K, (∑ l ∈ Finset.univ.erase v, (colCrossCorr C v l) ^ 2) ≤
      ((Fintype.card K : ℝ) - 1) * (maxCrossCorr C) ^ 2 := fun v ↦ by
    have hle := Finset.sum_le_sum (s := Finset.univ.erase v) fun l hl ↦
      sq_colCrossCorr_le_sq_maxCrossCorr C (Finset.ne_of_mem_erase hl).symm
    have hcard : ((#(Finset.univ.erase v) : ℕ) : ℝ) = (Fintype.card K : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Nat.cast_sub (le_of_lt hK), Nat.cast_one]
    rwa [Finset.sum_const, nsmul_eq_mul, hcard] at hle
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun v _ ↦ hinner v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at hsum
  linarith

/-- **Squared Welch Lower Bound on Maximum Cross-Correlation** (Section III.A, line 621):
for any column-normalized real spreading matrix $\mathbf{C} \in \mathbb{R}^{L \times K}$ with
$L > 0$ and $K > 1$, $c_{\max}(\mathbf{C})^2 \ge (\frac{K}{L} - 1)/(K - 1)$. -/
theorem welch_bound_maxCrossCorr_sq {L K : Type*} [Fintype L] [Nonempty L] [Fintype K]
    [DecidableEq K] {C : Matrix L K ℝ} (hC : IsColumnNormalized C) (hK : 1 < Fintype.card K) :
    ((Fintype.card K : ℝ) / (Fintype.card L : ℝ) - 1) / ((Fintype.card K : ℝ) - 1) ≤
      (maxCrossCorr C) ^ 2 := by
  have hK1 : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hKsub : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by linarith
  have hwelch := welch_bound_totalSquaredCorr hC
  have hupper := hC.totalSquaredCorr_le_card_add_card_mul_pred_mul_sq_maxCrossCorr hK
  rw [div_le_iff₀ hKsub]
  have hmul :
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) / (Fintype.card L : ℝ) - 1) ≤
        (Fintype.card K : ℝ) * ((maxCrossCorr C) ^ 2 * ((Fintype.card K : ℝ) - 1)) := by
    calc
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) / (Fintype.card L : ℝ) - 1) =
          (Fintype.card K : ℝ) ^ 2 / (Fintype.card L : ℝ) - (Fintype.card K : ℝ) := by ring
      _ ≤ (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) * (maxCrossCorr C) ^ 2 := by linarith
      _ = (Fintype.card K : ℝ) * ((maxCrossCorr C) ^ 2 * ((Fintype.card K : ℝ) - 1)) := by ring
  exact le_of_mul_le_mul_left hmul hKpos

/-- **Welch Lower Bound on Maximum Cross-Correlation** (Section III.A, line 621):
for any column-normalized real spreading matrix $\mathbf{C} \in \mathbb{R}^{L \times K}$ with
$L > 0$ and $K > 1$, $c_{\max}(\mathbf{C}) \ge \sqrt{(\frac{K}{L} - 1)/(K - 1)}$. -/
theorem welch_bound_maxCrossCorr {L K : Type*} [Fintype L] [Nonempty L] [Fintype K]
    [DecidableEq K] {C : Matrix L K ℝ} (hC : IsColumnNormalized C) (hK : 1 < Fintype.card K) :
    Real.sqrt (((Fintype.card K : ℝ) / (Fintype.card L : ℝ) - 1) / ((Fintype.card K : ℝ) - 1)) ≤
      maxCrossCorr C := by
  rw [← Real.sqrt_sq (maxCrossCorr_nonneg C)]
  exact Real.sqrt_le_sqrt (welch_bound_maxCrossCorr_sq hC hK)

/-! ### Section V.B: Scaled Ternary Alphabet Optimality Lower Bound -/

/-- A real spreading matrix $\mathbf{C} \in \mathbb{R}^{L \times K}$ is an $s$-sparse scaled
ternary spreading matrix if $s > 0$ and $\mathbf{C} = \frac{1}{\sqrt{s}} \mathbf{M}$ for an
integer matrix $\mathbf{M} \in \{-1, 0, 1\}^{L \times K}$ whose columns each have squared norm
$\sum_{i \in L} M_{i,k}^2 = s$ (Section V.B, line 850). -/
def IsScaledTernaryMatrix {L K : Type*} [Fintype L] (s : ℕ) (C : Matrix L K ℝ) : Prop :=
  0 < s ∧ ∃ M : Matrix L K ℤ, (∀ i k, M i k ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ k, (∑ i : L, (M i k) ^ 2) = (s : ℤ)) ∧ ∀ i k, C i k = (M i k : ℝ) / Real.sqrt (s : ℝ)

/-- Unfolding lemma for `IsScaledTernaryMatrix`. -/
theorem isScaledTernaryMatrix_def {L K : Type*} [Fintype L] (s : ℕ) (C : Matrix L K ℝ) :
    IsScaledTernaryMatrix s C =
      (0 < s ∧ ∃ M : Matrix L K ℤ, (∀ i k, M i k ∈ ({-1, 0, 1} : Finset ℤ)) ∧
        (∀ k, (∑ i : L, (M i k) ^ 2) = (s : ℤ)) ∧
        ∀ i k, C i k = (M i k : ℝ) / Real.sqrt (s : ℝ)) := rfl

/-- Characterization of `IsScaledTernaryMatrix`. -/
@[simp, grind =] theorem isScaledTernaryMatrix_iff {L K : Type*} [Fintype L] (s : ℕ)
    (C : Matrix L K ℝ) :
    IsScaledTernaryMatrix s C ↔
      0 < s ∧ ∃ M : Matrix L K ℤ, (∀ i k, M i k ∈ ({-1, 0, 1} : Finset ℤ)) ∧
        (∀ k, (∑ i : L, (M i k) ^ 2) = (s : ℤ)) ∧
        ∀ i k, C i k = (M i k : ℝ) / Real.sqrt (s : ℝ) := Iff.rfl

/-- Every scaled ternary spreading matrix is column-normalized. -/
theorem IsScaledTernaryMatrix.isColumnNormalized {L K : Type*} [Fintype L] {s : ℕ}
    {C : Matrix L K ℝ} (hC : IsScaledTernaryMatrix s C) : IsColumnNormalized C := by
  rcases hC with ⟨hs, M, _, hMsum, hCM⟩
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [isColumnNormalized_iff_colNormSq]
  intro k
  have hterm : ∀ i : L, (C i k) ^ 2 = (M i k : ℝ) ^ 2 * (s : ℝ)⁻¹ := fun i ↦ by
    rw [hCM i k, div_pow, Real.sq_sqrt (le_of_lt hsR), div_eq_mul_inv]
  simp only [colNormSq, hterm, ← Finset.sum_mul]
  have hsumR : (∑ i : L, (M i k : ℝ) ^ 2) = (s : ℝ) := by
    simpa using congrArg (Int.cast (R := ℝ)) (hMsum k)
  rw [hsumR, mul_inv_cancel₀ (ne_of_gt hsR)]

/-- **Scaled Ternary Alphabet Maximum Cross-Correlation Lower Bound** (Section V.B, line 850):
for any overloaded ($K > L$) $s$-sparse scaled ternary spreading matrix
$\mathbf{C} \in \{0, \pm 1/\sqrt{s}\}^{L \times K}$ with unit-norm columns,
$c_{\max}(\mathbf{C}) \ge 1 / s$. -/
theorem one_div_le_maxCrossCorr_of_isScaledTernaryMatrix {L K : Type*} [Fintype L]
    [Nonempty L] [Fintype K] [DecidableEq K] {s : ℕ} {C : Matrix L K ℝ}
    (hC : IsScaledTernaryMatrix s C) (hover : IsOverloaded L K) :
    1 / (s : ℝ) ≤ maxCrossCorr C := by
  have hnorm : IsColumnNormalized C := hC.isColumnNormalized
  rcases hC with ⟨hs, M, _, _, hCM⟩
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  refine le_of_not_gt fun hlt ↦ ?_
  have hcorr_zero : ∀ v l : K, v ≠ l → colCrossCorr C v l = 0 := fun v l hne ↦ by
    have hcorr_eq : colCrossCorr C v l = ((∑ i : L, M i v * M i l : ℤ) : ℝ) / (s : ℝ) := by
      have hterm : ∀ i : L, C i v * C i l = ((M i v * M i l : ℤ) : ℝ) * (s : ℝ)⁻¹ := fun i ↦ by
        rw [hCM i v, hCM i l, div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hsR), div_eq_mul_inv]
        push_cast; rfl
      simp only [colCrossCorr, hterm, ← Finset.sum_mul]
      rw [← div_eq_mul_inv]; push_cast; rfl
    have habs_lt : |colCrossCorr C v l| < 1 / (s : ℝ) :=
      lt_of_le_of_lt (abs_colCrossCorr_le_maxCrossCorr C hne) hlt
    rw [hcorr_eq, abs_div, abs_of_pos hsR, div_lt_div_iff_of_pos_right hsR] at habs_lt
    set z : ℤ := ∑ i : L, M i v * M i l
    have hz_bounds : (-1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < (1 : ℝ) := abs_lt.mp habs_lt
    have hz_gt : (-1 : ℤ) < z := by exact_mod_cast hz_bounds.1
    have hz_lt : z < (1 : ℤ) := by exact_mod_cast hz_bounds.2
    have hz0 : z = 0 := by omega
    rw [hcorr_eq, hz0, Int.cast_zero, zero_div]
  have htsc : totalSquaredCorr C = (Fintype.card K : ℝ) := by
    rw [hnorm.totalSquaredCorr_eq_card_add_sum_offDiag]
    have hoff : (∑ v : K, ∑ l ∈ Finset.univ.erase v, (colCrossCorr C v l) ^ 2) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun l hl ↦ by
        simp [hcorr_zero v l (Finset.ne_of_mem_erase hl).symm]
    linarith
  have hwelch := welch_bound_totalSquaredCorr hnorm
  rw [htsc] at hwelch
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hLK : (Fintype.card L : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hover
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := lt_trans hLpos hLK
  rw [div_le_iff₀ hLpos] at hwelch
  nlinarith [mul_lt_mul_of_pos_left hLK hKpos]

/-- If an overloaded $s$-sparse scaled ternary spreading matrix has all off-diagonal
cross-correlations bounded in absolute value by $1/s$, then its maximum cross-correlation
achieves the optimal lower bound $c_{\max}(\mathbf{C}) = 1/s$ (Section V.B, line 850). -/
theorem maxCrossCorr_eq_one_div_of_isScaledTernaryMatrix_of_le {L K : Type*} [Fintype L]
    [Nonempty L] [Fintype K] [DecidableEq K] {s : ℕ} {C : Matrix L K ℝ}
    (hC : IsScaledTernaryMatrix s C) (hover : IsOverloaded L K)
    (hle : ∀ v l : K, v ≠ l → |colCrossCorr C v l| ≤ 1 / (s : ℝ)) :
    maxCrossCorr C = 1 / (s : ℝ) := by
  have : Nontrivial K := hover.nontrivial_right
  exact le_antisymm ((maxCrossCorr_le_iff C (1 / (s : ℝ))).2 hle)
    (one_div_le_maxCrossCorr_of_isScaledTernaryMatrix hC hover)

/-! ### Section V.B: Column Support, Sparsity, Hamming Distance, and Euclidean Distance -/

/-- The support $\mathcal{I}_k = \{i \in L : C_{i,k} \ne 0\}$ of column $k$ of a real spreading
matrix $\mathbf{C}$ (Section V.B, line 850). -/
noncomputable def colSupport {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) : Finset L := by
  classical exact Finset.univ.filter (fun i : L ↦ C i k ≠ 0)

/-- Unfolding lemma for `colSupport`. -/
theorem colSupport_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colSupport C k = by classical exact Finset.univ.filter (fun i : L ↦ C i k ≠ 0) := rfl

/-- Membership characterization for `colSupport`. -/
@[simp, grind =] theorem mem_colSupport {L K : Type*} [Fintype L] (C : Matrix L K ℝ)
    (k : K) (i : L) : i ∈ colSupport C k ↔ C i k ≠ 0 := by
  classical simp [colSupport]

/-- The density/sparsity ratio $|\mathcal{I}_k| / L$ of nonzero entries in column $k$ of a real
spreading matrix $\mathbf{C}$ (Section V.B, line 850). -/
noncomputable def colSparsity {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) : ℝ :=
  (#(colSupport C k) : ℝ) / (Fintype.card L : ℝ)

/-- Unfolding lemma for `colSparsity`. -/
theorem colSparsity_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colSparsity C k = (#(colSupport C k) : ℝ) / (Fintype.card L : ℝ) := rfl

/-- Evaluation of `colSparsity`. -/
@[simp, grind =] theorem colSparsity_apply {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colSparsity C k = (#(colSupport C k) : ℝ) / (Fintype.card L : ℝ) := rfl

/-- The column sparsity ratio `colSparsity` is always nonnegative. -/
theorem colSparsity_nonneg {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    0 ≤ colSparsity C k := by unfold colSparsity; positivity

/-- The column sparsity ratio `colSparsity` is at most $1$. -/
theorem colSparsity_le_one {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colSparsity C k ≤ 1 := by
  unfold colSparsity
  rcases eq_or_ne (Fintype.card L) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast Finset.card_le_univ (colSupport C k)

/-- The entrywise Hamming distance $|\{i \in L : C_{i,v} \ne C_{i,\lambda}\}|$ between columns $v$
and $l$ of a real spreading matrix $\mathbf{C}$ (Section V.B, lines 867–872). -/
noncomputable def colHammingDist {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) : ℕ := by
  classical exact #(Finset.univ.filter (fun i : L ↦ C i v ≠ C i l))

/-- Unfolding lemma for `colHammingDist`. -/
theorem colHammingDist_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colHammingDist C v l =
      by classical exact #(Finset.univ.filter (fun i : L ↦ C i v ≠ C i l)) := rfl

/-- Symmetry of `colHammingDist`. -/
theorem colHammingDist_comm {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colHammingDist C v l = colHammingDist C l v := by
  classical simp only [colHammingDist, ne_comm]

/-- Self Hamming distance of any column is $0$. -/
@[simp, grind =] theorem colHammingDist_self {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (k : K) :
    colHammingDist C k k = 0 := by classical simp [colHammingDist]

/-- The unsigned support Hamming distance
$|\mathcal{I}_v \triangle \mathcal{I}_\lambda|
= |\{i \in L : (C_{i,v} \ne 0) \ne (C_{i,\lambda} \ne 0)\}|$ between the supports of columns $v$
and $l$ (Section V.B, lines 867–872). -/
noncomputable def colSupportHammingDist {L K : Type*} [Fintype L] (C : Matrix L K ℝ)
    (v l : K) : ℕ := by
  classical exact #(Finset.univ.filter (fun i : L ↦ (C i v ≠ 0) ≠ (C i l ≠ 0)))

/-- Unfolding lemma for `colSupportHammingDist`. -/
theorem colSupportHammingDist_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colSupportHammingDist C v l =
      by classical exact #(Finset.univ.filter (fun i : L ↦ (C i v ≠ 0) ≠ (C i l ≠ 0))) := rfl

/-- Symmetry of `colSupportHammingDist`. -/
theorem colSupportHammingDist_comm {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colSupportHammingDist C v l = colSupportHammingDist C l v := by
  classical simp only [colSupportHammingDist, ne_comm]

/-- Self support Hamming distance of any column is $0$. -/
@[simp, grind =] theorem colSupportHammingDist_self {L K : Type*} [Fintype L]
    (C : Matrix L K ℝ) (k : K) : colSupportHammingDist C k k = 0 := by
  classical simp [colSupportHammingDist]

/-- The squared Euclidean distance $\|\mathbf{c}_v - \mathbf{c}_\lambda\|^2
= \sum_{i \in L} (C_{i,v} - C_{i,\lambda})^2$ between columns $v$ and $l$ of a real spreading
matrix $\mathbf{C}$ (Section V.B, lines 867–873). -/
def colEuclideanDistSq {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) : ℝ :=
  ∑ i : L, (C i v - C i l) ^ 2

/-- Unfolding lemma for `colEuclideanDistSq`. -/
theorem colEuclideanDistSq_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colEuclideanDistSq C v l = ∑ i : L, (C i v - C i l) ^ 2 := rfl

/-- The squared column Euclidean distance `colEuclideanDistSq` is always nonnegative. -/
theorem colEuclideanDistSq_nonneg {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    0 ≤ colEuclideanDistSq C v l := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry of `colEuclideanDistSq`. -/
theorem colEuclideanDistSq_comm {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colEuclideanDistSq C v l = colEuclideanDistSq C l v :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Self squared Euclidean distance of any column is $0$. -/
@[simp, grind =] theorem colEuclideanDistSq_self {L K : Type*} [Fintype L]
    (C : Matrix L K ℝ) (k : K) : colEuclideanDistSq C k k = 0 := by simp [colEuclideanDistSq]

/-- General polarization identity relating squared Euclidean distance between columns $v$ and $l$
to their squared norms and cross-correlation:
$\|\mathbf{c}_v - \mathbf{c}_\lambda\|^2
= \|\mathbf{c}_v\|^2 + \|\mathbf{c}_\lambda\|^2 - 2\rho_{v,\lambda}$. -/
theorem colEuclideanDistSq_eq_colNormSq_add_colNormSq_sub_two_mul_colCrossCorr
    {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colEuclideanDistSq C v l =
      colNormSq C v + colNormSq C l - 2 * colCrossCorr C v l := by
  have hterm : (∑ i : L, (C i v - C i l) ^ 2) =
      ∑ i : L, (((C i v) ^ 2 + (C i l) ^ 2) - 2 * (C i v * C i l)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [colEuclideanDistSq, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- For a column-normalized spreading matrix, the squared Euclidean distance between columns $v$
and $l$ is $2 - 2\rho_{v,\lambda}$. -/
theorem IsColumnNormalized.colEuclideanDistSq_eq_two_sub_two_mul_colCrossCorr
    {L K : Type*} [Fintype L] {C : Matrix L K ℝ} (hC : IsColumnNormalized C) (v l : K) :
    colEuclideanDistSq C v l = 2 - 2 * colCrossCorr C v l := by
  rw [colEuclideanDistSq_eq_colNormSq_add_colNormSq_sub_two_mul_colCrossCorr,
    hC.colNormSq_eq_one v, hC.colNormSq_eq_one l]; ring

/-- The Euclidean distance $\|\mathbf{c}_v - \mathbf{c}_\lambda\|
= \sqrt{\sum_{i \in L} (C_{i,v} - C_{i,\lambda})^2}$ between columns $v$ and $l$ of a real
spreading matrix $\mathbf{C}$ (Section V.B, lines 867–873). -/
noncomputable def colEuclideanDist {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) : ℝ :=
  Real.sqrt (colEuclideanDistSq C v l)

/-- Unfolding lemma for `colEuclideanDist`. -/
theorem colEuclideanDist_def {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colEuclideanDist C v l = Real.sqrt (colEuclideanDistSq C v l) := rfl

/-- The column Euclidean distance `colEuclideanDist` is always nonnegative. -/
theorem colEuclideanDist_nonneg {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    0 ≤ colEuclideanDist C v l := Real.sqrt_nonneg _

/-- Symmetry of `colEuclideanDist`. -/
theorem colEuclideanDist_comm {L K : Type*} [Fintype L] (C : Matrix L K ℝ) (v l : K) :
    colEuclideanDist C v l = colEuclideanDist C l v := by
  simp only [colEuclideanDist, colEuclideanDistSq_comm]

/-- Self Euclidean distance of any column is $0$. -/
@[simp, grind =] theorem colEuclideanDist_self {L K : Type*} [Fintype L]
    (C : Matrix L K ℝ) (k : K) : colEuclideanDist C k k = 0 := by simp [colEuclideanDist]

/-- Squaring `colEuclideanDist` recovers `colEuclideanDistSq`. -/
@[simp, grind =] theorem colEuclideanDist_sq {L K : Type*} [Fintype L]
    (C : Matrix L K ℝ) (v l : K) :
    (colEuclideanDist C v l) ^ 2 = colEuclideanDistSq C v l :=
  Real.sq_sqrt (colEuclideanDistSq_nonneg C v l)

/-- For a column-normalized spreading matrix, the Euclidean distance between columns $v$ and $l$
is $\sqrt{2 - 2\rho_{v,\lambda}}$ (Section V.B, lines 867–873). -/
theorem IsColumnNormalized.colEuclideanDist_eq_sqrt_two_sub_two_mul_colCrossCorr
    {L K : Type*} [Fintype L] {C : Matrix L K ℝ} (hC : IsColumnNormalized C) (v l : K) :
    colEuclideanDist C v l = Real.sqrt (2 - 2 * colCrossCorr C v l) := by
  rw [colEuclideanDist_def, hC.colEuclideanDistSq_eq_two_sub_two_mul_colCrossCorr]

/-- The finite set of off-diagonal pairwise column Euclidean distances
$\{\|\mathbf{c}_v - \mathbf{c}_\lambda\| : v \ne \lambda\}$ of a real spreading matrix
$\mathbf{C}$ (Section V.B, line 873). -/
noncomputable def offDiagEuclideanDistSet {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) : Finset ℝ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : K × K ↦ p.1 ≠ p.2)).image
    (fun p ↦ colEuclideanDist C p.1 p.2)

/-- Unfolding lemma for `offDiagEuclideanDistSet`. -/
theorem offDiagEuclideanDistSet_def {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) :
    offDiagEuclideanDistSet C =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : K × K ↦ p.1 ≠ p.2)).image
        (fun p ↦ colEuclideanDist C p.1 p.2) := rfl

/-- Membership characterization for `offDiagEuclideanDistSet`. -/
@[simp, grind =] theorem mem_offDiagEuclideanDistSet_iff {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) (r : ℝ) :
    r ∈ offDiagEuclideanDistSet C ↔ ∃ v l : K, v ≠ l ∧ colEuclideanDist C v l = r := by
  simp only [offDiagEuclideanDistSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]

/-- For any distinct columns $v \ne l$, `colEuclideanDist C v l` belongs to
`offDiagEuclideanDistSet C`. -/
theorem colEuclideanDist_mem_offDiagEuclideanDistSet {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) {v l : K} (h : v ≠ l) :
    colEuclideanDist C v l ∈ offDiagEuclideanDistSet C :=
  (mem_offDiagEuclideanDistSet_iff C _).2 ⟨v, l, h, rfl⟩

/-- When `K` has at least two distinct elements, `offDiagEuclideanDistSet C` is nonempty. -/
theorem offDiagEuclideanDistSet_nonempty {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    [Nontrivial K] (C : Matrix L K ℝ) : (offDiagEuclideanDistSet C).Nonempty := by
  rcases exists_pair_ne K with ⟨v, l, hne⟩
  exact ⟨colEuclideanDist C v l, colEuclideanDist_mem_offDiagEuclideanDistSet C hne⟩

/-- The minimum pairwise column Euclidean distance
$d_{\min}(\mathbf{C}) = \min_{v \ne \lambda} \|\mathbf{c}_v - \mathbf{c}_\lambda\|$ of a real
spreading matrix $\mathbf{C}$ (Section V.B, line 873), defaulting to $0$ when $K$ has at most
one column. -/
noncomputable def minColEuclideanDist {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) : ℝ :=
  if h : (offDiagEuclideanDistSet C).Nonempty then (offDiagEuclideanDistSet C).min' h else 0

/-- Unfolding lemma for `minColEuclideanDist`. -/
theorem minColEuclideanDist_def {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) :
    minColEuclideanDist C =
      if h : (offDiagEuclideanDistSet C).Nonempty then
        (offDiagEuclideanDistSet C).min' h
      else 0 := rfl

/-- The minimum pairwise column Euclidean distance `minColEuclideanDist` is always nonnegative. -/
theorem minColEuclideanDist_nonneg {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    (C : Matrix L K ℝ) : 0 ≤ minColEuclideanDist C := by
  rw [minColEuclideanDist_def]
  split_ifs with h
  · refine Finset.le_min' _ h 0 fun r hr ↦ ?_
    rcases (mem_offDiagEuclideanDistSet_iff C r).mp hr with ⟨v, l, _, rfl⟩
    exact colEuclideanDist_nonneg C v l
  · exact le_rfl

/-- Every off-diagonal column Euclidean distance is at least `minColEuclideanDist C`. -/
theorem minColEuclideanDist_le_colEuclideanDist {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) {v l : K} (h : v ≠ l) :
    minColEuclideanDist C ≤ colEuclideanDist C v l := by
  have hmem := colEuclideanDist_mem_offDiagEuclideanDistSet C h
  have hne : (offDiagEuclideanDistSet C).Nonempty := ⟨_, hmem⟩
  simp only [minColEuclideanDist, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ hmem

/-- Lower-bound characterization of `minColEuclideanDist C` when `K` has at least two columns. -/
theorem le_minColEuclideanDist_iff {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K]
    [Nontrivial K] (C : Matrix L K ℝ) (B : ℝ) :
    B ≤ minColEuclideanDist C ↔ ∀ v l : K, v ≠ l → B ≤ colEuclideanDist C v l := by
  have hne : (offDiagEuclideanDistSet C).Nonempty := offDiagEuclideanDistSet_nonempty C
  simp only [minColEuclideanDist, hne, ↓reduceDIte, Finset.le_min'_iff,
    mem_offDiagEuclideanDistSet_iff]
  exact ⟨fun h v l hvl ↦ h _ ⟨v, l, hvl, rfl⟩, by rintro h _ ⟨v, l, hvl, rfl⟩; exact h v l hvl⟩

/-- If every off-diagonal column Euclidean distance is at least $B$ and some distinct pair
achieves $B$, then `minColEuclideanDist C = B`. -/
theorem minColEuclideanDist_eq_of_le_of_exists {L K : Type*} [Fintype L] [Fintype K]
    [DecidableEq K] (C : Matrix L K ℝ) {B : ℝ}
    (hle : ∀ v l : K, v ≠ l → B ≤ colEuclideanDist C v l)
    (hex : ∃ v l : K, v ≠ l ∧ colEuclideanDist C v l = B) : minColEuclideanDist C = B := by
  rcases hex with ⟨v₀, l₀, hne₀, hB₀⟩
  have : Nontrivial K := ⟨⟨v₀, l₀, hne₀⟩⟩
  exact le_antisymm (hB₀ ▸ minColEuclideanDist_le_colEuclideanDist C hne₀)
    ((le_minColEuclideanDist_iff C B).2 hle)

/-- For a column-normalized spreading matrix with at least two columns, the minimum pairwise
column Euclidean distance is bounded below by $\sqrt{2 - 2 c_{\max}(\mathbf{C})}$
(Section V.B, line 873). -/
theorem IsColumnNormalized.sqrt_two_sub_two_mul_maxCrossCorr_le_minColEuclideanDist
    {L K : Type*} [Fintype L] [Fintype K] [DecidableEq K] [Nontrivial K] {C : Matrix L K ℝ}
    (hC : IsColumnNormalized C) :
    Real.sqrt (2 - 2 * maxCrossCorr C) ≤ minColEuclideanDist C := by
  rw [le_minColEuclideanDist_iff]
  intro v l hvl
  rw [hC.colEuclideanDist_eq_sqrt_two_sub_two_mul_colCrossCorr v l]
  have hle : colCrossCorr C v l ≤ maxCrossCorr C :=
    le_trans (le_abs_self _) (abs_colCrossCorr_le_maxCrossCorr C hvl)
  exact Real.sqrt_le_sqrt (by linarith)

/-! ### Section VI: Unique Decodability, Constellations, Information Rate, and Shannon Limit -/

/-- A spreading matrix $\mathbf{C} \in R^{L \times K}$ is **uniquely decodable (UD)** over a
constellation alphabet $\mathcal{X} \subseteq R$ if the noiseless superposition map
$\mathbf{x} \mapsto \mathbf{C}\mathbf{x}$ is injective on $\mathcal{X}^K$
(Section VI, line 890). -/
def IsUniquelyDecodable {L K R : Type*} [Fintype K] [CommSemiring R]
    (C : Matrix L K R) (X : Set R) : Prop :=
  ∀ x y : K → R, (∀ k, x k ∈ X) → (∀ k, y k ∈ X) → C.mulVec x = C.mulVec y → x = y

/-- Unfolding lemma for `IsUniquelyDecodable`. -/
theorem isUniquelyDecodable_def {L K R : Type*} [Fintype K] [CommSemiring R]
    (C : Matrix L K R) (X : Set R) :
    IsUniquelyDecodable C X =
      (∀ x y : K → R, (∀ k, x k ∈ X) → (∀ k, y k ∈ X) →
        C.mulVec x = C.mulVec y → x = y) := rfl

/-- Characterization of `IsUniquelyDecodable`. -/
@[simp, grind =] theorem isUniquelyDecodable_iff {L K R : Type*} [Fintype K] [CommSemiring R]
    (C : Matrix L K R) (X : Set R) :
    IsUniquelyDecodable C X ↔
      ∀ x y : K → R, (∀ k, x k ∈ X) → (∀ k, y k ∈ X) →
        C.mulVec x = C.mulVec y → x = y := Iff.rfl

/-- Negation characterization of `IsUniquelyDecodable`: a spreading matrix fails unique
decodability over $\mathcal{X}$ if and only if two distinct symbol vectors
$\mathbf{x} \ne \mathbf{y}$ in $\mathcal{X}^K$ produce the same noiseless received vector
$\mathbf{C}\mathbf{x} = \mathbf{C}\mathbf{y}$. -/
theorem not_isUniquelyDecodable_iff {L K R : Type*} [Fintype K] [CommSemiring R]
    (C : Matrix L K R) (X : Set R) :
    ¬ IsUniquelyDecodable C X ↔
      ∃ x y : K → R, (∀ k, x k ∈ X) ∧ (∀ k, y k ∈ X) ∧ C.mulVec x = C.mulVec y ∧ x ≠ y := by
  simp only [IsUniquelyDecodable, not_forall, exists_prop]

/-- Unique decodability is monotone under shrinking the constellation alphabet. -/
theorem IsUniquelyDecodable.mono {L K R : Type*} [Fintype K] [CommSemiring R]
    {C : Matrix L K R} {X Y : Set R} (hXY : X ⊆ Y) (hY : IsUniquelyDecodable C Y) :
    IsUniquelyDecodable C X :=
  fun x y hx hy hmul ↦ hY x y (fun k ↦ hXY (hx k)) (fun k ↦ hXY (hy k)) hmul

/-- The integer BPSK alphabet $\{\pm 1\} \subseteq \mathbb{Z}$. -/
def bpskIntAlphabet : Set ℤ := {-1, 1}

/-- Unfolding lemma for `bpskIntAlphabet`. -/
theorem bpskIntAlphabet_def : bpskIntAlphabet = ({-1, 1} : Set ℤ) := rfl

/-- Membership characterization for `bpskIntAlphabet`. -/
@[simp, grind =] theorem mem_bpskIntAlphabet_iff (z : ℤ) :
    z ∈ bpskIntAlphabet ↔ z = -1 ∨ z = 1 := Set.mem_insert_iff

/-- The real BPSK constellation alphabet $\{\pm 1\} \subseteq \mathbb{R}$. -/
def bpskAlphabet : Set ℝ := {-1, 1}

/-- Unfolding lemma for `bpskAlphabet`. -/
theorem bpskAlphabet_def : bpskAlphabet = ({-1, 1} : Set ℝ) := rfl

/-- Membership characterization for `bpskAlphabet`. -/
@[simp, grind =] theorem mem_bpskAlphabet_iff (r : ℝ) :
    r ∈ bpskAlphabet ↔ r = -1 ∨ r = 1 := Set.mem_insert_iff

/-- The 4QAM complex constellation alphabet $\{\pm 1 \pm i\} \subseteq \mathbb{C}$
(Section VI, lines 890, 899). -/
def fourQAMComplex : Set ℂ :=
  {1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I}

/-- Unfolding lemma for `fourQAMComplex`. -/
theorem fourQAMComplex_def :
    fourQAMComplex =
      ({1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I} : Set ℂ) := rfl

/-- Membership characterization for `fourQAMComplex`. -/
@[simp, grind =] theorem mem_fourQAMComplex_iff (z : ℂ) :
    z ∈ fourQAMComplex ↔
      z = 1 + Complex.I ∨ z = 1 - Complex.I ∨ z = -1 + Complex.I ∨ z = -1 - Complex.I := by
  simp [fourQAMComplex]

/-- Casting an integer BPSK symbol $z \in \{\pm 1\} \subseteq \mathbb{Z}$ to $\mathbb{R}$ lands
in `bpskAlphabet`. -/
theorem intCast_mem_bpskAlphabet {z : ℤ} (hz : z ∈ bpskIntAlphabet) :
    (z : ℝ) ∈ bpskAlphabet := by
  rcases (mem_bpskIntAlphabet_iff z).mp hz with rfl | rfl <;> simp [bpskAlphabet]

/-- Multiplying an integer BPSK symbol $z \in \{\pm 1\} \subseteq \mathbb{Z}$ by $1 + i$ lands in
the 4QAM constellation `fourQAMComplex`. -/
theorem intCast_mul_one_add_I_mem_fourQAMComplex {z : ℤ} (hz : z ∈ bpskIntAlphabet) :
    (z : ℂ) * (1 + Complex.I) ∈ fourQAMComplex := by
  rcases (mem_bpskIntAlphabet_iff z).mp hz with rfl | rfl
  · rw [mem_fourQAMComplex_iff]; right; right; right; push_cast; ring
  · rw [mem_fourQAMComplex_iff]; left; push_cast; ring

/-- Any integer BPSK collision $\mathbf{M}\mathbf{x} = \mathbf{M}\mathbf{y}$ ($\mathbf{x} \ne
\mathbf{y} \in \{\pm 1\}^K$) on an integer matrix $\mathbf{M}$ lifts to a real BPSK collision on
any scalar multiple $c \cdot \mathbf{M}_{\mathbb{R}}$. -/
theorem not_isUniquelyDecodable_bpskAlphabet_of_int_collision {L K : Type*} [Fintype K]
    (M : Matrix L K ℤ) (c : ℝ) {x y : K → ℤ}
    (hx : ∀ k, x k ∈ bpskIntAlphabet) (hy : ∀ k, y k ∈ bpskIntAlphabet)
    (hmul : M.mulVec x = M.mulVec y) (hne : x ≠ y) :
    ¬ IsUniquelyDecodable (c • M.map (Int.cast : ℤ → ℝ)) bpskAlphabet := by
  rw [not_isUniquelyDecodable_iff]
  refine ⟨fun k ↦ (x k : ℝ), fun k ↦ (y k : ℝ),
    fun k ↦ intCast_mem_bpskAlphabet (hx k),
    fun k ↦ intCast_mem_bpskAlphabet (hy k), ?_, ?_⟩
  · ext i
    have hsum : ∀ v : K → ℤ,
        ((c • M.map (Int.cast : ℤ → ℝ)).mulVec (fun k ↦ (v k : ℝ))) i =
          c * ((M.mulVec v i : ℤ) : ℝ) := fun v ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum x, hsum y, congrFun hmul i]
  · intro hEq
    exact hne (funext fun k ↦ by exact_mod_cast congrFun hEq k)

/-- Any integer BPSK collision $\mathbf{M}\mathbf{x} = \mathbf{M}\mathbf{y}$ ($\mathbf{x} \ne
\mathbf{y} \in \{\pm 1\}^K$) on an integer matrix $\mathbf{M}$ lifts via the diagonal 4QAM axis
$\{ \pm(1 + i) \} \subseteq \mathcal{X}_{\mathrm{4QAM}}$ to a 4QAM collision on the complex
spreading matrix $(c \cdot \mathbf{M}_{\mathbb{R}})_{\mathbb{C}}$ (Section VI, line 890). -/
theorem not_isUniquelyDecodable_fourQAMComplex_of_int_collision {L K : Type*} [Fintype K]
    (M : Matrix L K ℤ) (c : ℝ) {x y : K → ℤ}
    (hx : ∀ k, x k ∈ bpskIntAlphabet) (hy : ∀ k, y k ∈ bpskIntAlphabet)
    (hmul : M.mulVec x = M.mulVec y) (hne : x ≠ y) :
    ¬ IsUniquelyDecodable
      ((c • M.map (Int.cast : ℤ → ℝ)).map Complex.ofReal) fourQAMComplex := by
  rw [not_isUniquelyDecodable_iff]
  refine ⟨fun k ↦ (x k : ℂ) * (1 + Complex.I), fun k ↦ (y k : ℂ) * (1 + Complex.I),
    fun k ↦ intCast_mul_one_add_I_mem_fourQAMComplex (hx k),
    fun k ↦ intCast_mul_one_add_I_mem_fourQAMComplex (hy k), ?_, ?_⟩
  · ext i
    have hsum : ∀ v : K → ℤ,
        (((c • M.map (Int.cast : ℤ → ℝ)).map Complex.ofReal).mulVec
          (fun k ↦ (v k : ℂ) * (1 + Complex.I))) i =
          (c : ℂ) * (1 + Complex.I) * ((M.mulVec v i : ℤ) : ℂ) := fun v ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum x, hsum y, congrFun hmul i]
  · intro hEq
    have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; norm_num at hre
    exact hne (funext fun k ↦ by
      exact_mod_cast mul_right_cancel₀ h1I (congrFun hEq k))

/-- The **overload factor** $\beta = K / L$ of an $L \times K$ spreading matrix
(Section VI, line 900). -/
noncomputable def overloadFactor (L K : ℕ) : ℝ := (K : ℝ) / (L : ℝ)

/-- Unfolding lemma for `overloadFactor`. -/
theorem overloadFactor_def (L K : ℕ) : overloadFactor L K = (K : ℝ) / (L : ℝ) := rfl

/-- Evaluation of `overloadFactor`. -/
@[simp, grind =] theorem overloadFactor_apply (L K : ℕ) :
    overloadFactor L K = (K : ℝ) / (L : ℝ) := rfl

/-- An overloaded system ($0 < L < K$) has overload factor $\beta = K / L > 1$. -/
theorem one_lt_overloadFactor {L K : ℕ} (hL : 0 < L) (hLK : L < K) :
    1 < overloadFactor L K := by
  rw [overloadFactor, one_lt_div (Nat.cast_pos.mpr hL)]; exact_mod_cast hLK

/-- The **LDS information rate** $\eta_{\mathrm{LDS}} = c_r \cdot b_s \cdot (K / L)$ in
bits/s/Hz, where $c_r$ is the channel code rate, $b_s$ is the number of bits per modulated symbol,
and $\beta = K / L$ is the overload factor (Section VI, line 899). -/
noncomputable def infoRateLDS (cr bs : ℝ) (L K : ℕ) : ℝ := cr * bs * overloadFactor L K

/-- Unfolding lemma for `infoRateLDS`. -/
theorem infoRateLDS_def (cr bs : ℝ) (L K : ℕ) :
    infoRateLDS cr bs L K = cr * bs * overloadFactor L K := rfl

/-- Evaluation of `infoRateLDS`. -/
@[simp, grind =] theorem infoRateLDS_apply (cr bs : ℝ) (L K : ℕ) :
    infoRateLDS cr bs L K = cr * bs * ((K : ℝ) / (L : ℝ)) := rfl

/-- Exact information rate $\eta_{\mathrm{LDS}} = \frac{1}{3} \cdot 2 \cdot \frac{9}{7}
= \frac{6}{7}$ bits/s/Hz for the $7 \times 9$ LDS spreading matrix with rate-$1/3$ turbo coding
and 4QAM ($b_s = 2$ bits/symbol; Section VI, line 899). -/
theorem infoRateLDS_seven_nine : infoRateLDS (1 / 3) 2 7 9 = 6 / 7 := by
  norm_num [infoRateLDS, overloadFactor]

/-- The rounded two-decimal value $0.86$ reported in Section VI (line 899) for the $7 \times 9$
LDS information rate $6/7 \approx 0.85714$ agrees with the exact value to within $0.003$. -/
theorem abs_infoRateLDS_seven_nine_sub_lt : |infoRateLDS (1 / 3) 2 7 9 - 0.86| < 0.003 := by
  norm_num [infoRateLDS, overloadFactor]

/-- Exact information rate $\eta_{\mathrm{LDS}} = \frac{1}{3} \cdot 2 \cdot \frac{15}{13}
= \frac{10}{13}$ bits/s/Hz for the $13 \times 15$ LDS spreading matrix with rate-$1/3$ turbo
coding and 4QAM ($b_s = 2$ bits/symbol; Section VI, line 899). -/
theorem infoRateLDS_thirteen_fifteen : infoRateLDS (1 / 3) 2 13 15 = 10 / 13 := by
  norm_num [infoRateLDS, overloadFactor]

/-- The rounded two-decimal value $0.77$ reported in Section VI (line 899) for the $13 \times 15$
LDS information rate $10/13 \approx 0.76923$ agrees with the exact value to within $0.001$. -/
theorem abs_infoRateLDS_thirteen_fifteen_sub_lt :
    |infoRateLDS (1 / 3) 2 13 15 - 0.77| < 0.001 := by
  norm_num [infoRateLDS, overloadFactor]

/-- The **unrestricted Shannon limit** minimum bit energy to noise spectral density ratio
$E_b / N_0 = (2^\eta - 1) / \eta$ at spectral efficiency (information rate) $\eta$
(Section VI, line 900). -/
noncomputable def shannonLimitEbN0 (η : ℝ) : ℝ := ((2 : ℝ) ^ η - 1) / η

/-- Unfolding lemma for `shannonLimitEbN0`. -/
theorem shannonLimitEbN0_def (η : ℝ) : shannonLimitEbN0 η = ((2 : ℝ) ^ η - 1) / η := rfl

/-- Evaluation of `shannonLimitEbN0`. -/
@[simp, grind =] theorem shannonLimitEbN0_apply (η : ℝ) :
    shannonLimitEbN0 η = ((2 : ℝ) ^ η - 1) / η := rfl

/-- For any positive spectral efficiency $\eta > 0$, the unrestricted Shannon limit
`shannonLimitEbN0 η` is strictly positive. -/
theorem shannonLimitEbN0_pos {η : ℝ} (hη : 0 < η) : 0 < shannonLimitEbN0 η := by
  rw [shannonLimitEbN0]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
  exact div_pos (by linarith) hη

/-- **Shannon Limit Derivation from Capacity Bound** (Section VI, line 900): for positive
spectral efficiency $\eta > 0$, positive overload factor $\beta > 0$, and nonnegative
$E_b / N_0 \ge 0$ with per-user signal-to-noise ratio $\gamma = \eta (E_b / N_0) / \beta$, the
capacity bound $\eta \le \log_2(1 + \gamma \beta)$ holds if and only if
$E_b / N_0 \ge (2^\eta - 1) / \eta$. -/
theorem shannonLimitEbN0_le_iff_le_logb {η EbN0 β : ℝ}
    (hη : 0 < η) (hβ : 0 < β) (hEb : 0 ≤ EbN0) :
    shannonLimitEbN0 η ≤ EbN0 ↔ η ≤ Real.logb 2 (1 + (η * EbN0 / β) * β) := by
  rw [div_mul_cancel₀ _ (ne_of_gt hβ)]
  have h1pos : 0 < 1 + η * EbN0 := by linarith [mul_nonneg (le_of_lt hη) hEb]
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) h1pos, shannonLimitEbN0,
    div_le_iff₀ hη]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Power-ratio conversion to decibels: $\mathrm{dB}(x) = 10 \log_{10} x$
(Section VI, line 900). -/
noncomputable def decibels (x : ℝ) : ℝ := 10 * Real.logb 10 x

/-- Unfolding lemma for `decibels`. -/
theorem decibels_def (x : ℝ) : decibels x = 10 * Real.logb 10 x := rfl

/-- Evaluation of `decibels`. -/
@[simp, grind =] theorem decibels_apply (x : ℝ) : decibels x = 10 * Real.logb 10 x := rfl

private theorem rpow_div_nat_pow {b : ℝ} {m n : ℕ} (hb : 0 ≤ b) (hn : 0 < n) :
    (b ^ ((m : ℝ) / (n : ℝ))) ^ n = b ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)), Real.rpow_natCast]

private theorem rpow_neg_inv_nat_pow {b : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n) :
    (b ^ (-(1 : ℝ) / (n : ℝ))) ^ n = b⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)), Real.rpow_neg_one]

private theorem lt_rpow_div_nat {a b : ℝ} {m n : ℕ} (hb : 0 ≤ b) (hn : 0 < n)
    (h : a ^ n < b ^ m) : a < b ^ ((m : ℝ) / (n : ℝ)) := by
  have hpow : a ^ n < (b ^ ((m : ℝ) / (n : ℝ))) ^ n := by rwa [rpow_div_nat_pow hb hn]
  exact lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg hb _) hpow

private theorem rpow_div_nat_lt {a b : ℝ} {m n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n)
    (h : b ^ m < a ^ n) : b ^ ((m : ℝ) / (n : ℝ)) < a := by
  have hpow : (b ^ ((m : ℝ) / (n : ℝ))) ^ n < a ^ n := by rwa [rpow_div_nat_pow hb hn]
  exact lt_of_pow_lt_pow_left₀ n ha hpow

private theorem rpow_neg_inv_nat_lt {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 < b) (hn : 0 < n)
    (h : b⁻¹ < a ^ n) : b ^ (-(1 : ℝ) / (n : ℝ)) < a := by
  have hpow : (b ^ (-(1 : ℝ) / (n : ℝ))) ^ n < a ^ n := by rwa [rpow_neg_inv_nat_pow hb hn]
  exact lt_of_pow_lt_pow_left₀ n ha hpow

private theorem lt_rpow_neg_inv_nat {a b : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (h : a ^ n < b⁻¹) : a < b ^ (-(1 : ℝ) / (n : ℝ)) := by
  have hpow : a ^ n < (b ^ (-(1 : ℝ) / (n : ℝ))) ^ n := by rwa [rpow_neg_inv_nat_pow hb hn]
  exact lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg (le_of_lt hb) _) hpow

private theorem shannonLimitEbN0_seven_nine_bounds :
    (0.946 : ℝ) < shannonLimitEbN0 (infoRateLDS (1 / 3) 2 7 9) ∧
      shannonLimitEbN0 (infoRateLDS (1 / 3) 2 7 9) < 0.947 := by
  rw [infoRateLDS_seven_nine, shannonLimitEbN0_apply]
  have hlo : (0.946 : ℝ) * (6 / 7) + 1 < (2 : ℝ) ^ ((6 : ℕ) / (7 : ℕ) : ℝ) :=
    lt_rpow_div_nat (by norm_num) (by norm_num) (by norm_num)
  have hhi : (2 : ℝ) ^ ((6 : ℕ) / (7 : ℕ) : ℝ) < (0.947 : ℝ) * (6 / 7) + 1 :=
    rpow_div_nat_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlo hhi
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 6 / 7)]; linarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 6 / 7)]; linarith

private theorem shannonLimitEbN0_thirteen_fifteen_bounds :
    (0.9155 : ℝ) < shannonLimitEbN0 (infoRateLDS (1 / 3) 2 13 15) ∧
      shannonLimitEbN0 (infoRateLDS (1 / 3) 2 13 15) < 0.916 := by
  rw [infoRateLDS_thirteen_fifteen, shannonLimitEbN0_apply]
  have hlo : (0.9155 : ℝ) * (10 / 13) + 1 < (2 : ℝ) ^ ((10 : ℕ) / (13 : ℕ) : ℝ) :=
    lt_rpow_div_nat (by norm_num) (by norm_num) (by norm_num)
  have hhi : (2 : ℝ) ^ ((10 : ℕ) / (13 : ℕ) : ℝ) < (0.916 : ℝ) * (10 / 13) + 1 :=
    rpow_div_nat_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlo hhi
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 / 13)]; linarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10 / 13)]; linarith

/-- Numerical accuracy of the unrestricted Shannon limit $E_b / N_0 \approx 0.947$ reported in
Section VI (line 900) for the $7 \times 9$ LDS system ($\eta_{\mathrm{LDS}} = 6 / 7$). -/
theorem abs_shannonLimitEbN0_seven_nine_sub_lt :
    |shannonLimitEbN0 (infoRateLDS (1 / 3) 2 7 9) - 0.947| < 0.001 := by
  rcases shannonLimitEbN0_seven_nine_bounds with ⟨hlo, hhi⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Numerical accuracy of the unrestricted Shannon limit $E_b / N_0 \approx 0.916$ reported in
Section VI (line 900) for the $13 \times 15$ LDS system ($\eta_{\mathrm{LDS}} = 10 / 13$). -/
theorem abs_shannonLimitEbN0_thirteen_fifteen_sub_lt :
    |shannonLimitEbN0 (infoRateLDS (1 / 3) 2 13 15) - 0.916| < 0.001 := by
  rcases shannonLimitEbN0_thirteen_fifteen_bounds with ⟨hlo, hhi⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Numerical accuracy of the unrestricted Shannon limit $-0.24\ \mathrm{dB}$ reported in
Section VI (line 900) for the $7 \times 9$ LDS system ($\eta_{\mathrm{LDS}} = 6 / 7$). -/
theorem abs_decibels_shannonLimitEbN0_seven_nine_sub_lt :
    |decibels (shannonLimitEbN0 (infoRateLDS (1 / 3) 2 7 9)) - (-0.24)| < 0.01 := by
  set x := shannonLimitEbN0 (infoRateLDS (1 / 3) 2 7 9)
  rcases shannonLimitEbN0_seven_nine_bounds with ⟨hlo, hhi⟩
  have hxpos : 0 < x := by linarith
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpow_lo : (10 : ℝ) ^ (-(1 : ℝ) / (41 : ℕ)) < 0.946 :=
    rpow_neg_inv_nat_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpow_hi : (0.947 : ℝ) < (10 : ℝ) ^ (-(1 : ℝ) / (43 : ℕ)) :=
    lt_rpow_neg_inv_nat (by norm_num) (by norm_num) (by norm_num)
  have hlog_lo : -(1 : ℝ) / (41 : ℕ) < Real.logb 10 x :=
    (Real.lt_logb_iff_rpow_lt h10 hxpos).2 (lt_trans hpow_lo hlo)
  have hlog_hi : Real.logb 10 x < -(1 : ℝ) / (43 : ℕ) :=
    (Real.logb_lt_iff_lt_rpow h10 hxpos).2 (lt_trans hhi hpow_hi)
  norm_num at hlog_lo hlog_hi
  rw [decibels_apply]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Numerical accuracy of the unrestricted Shannon limit $-0.38\ \mathrm{dB}$ reported in
Section VI (line 900) for the $13 \times 15$ LDS system ($\eta_{\mathrm{LDS}} = 10 / 13$). -/
theorem abs_decibels_shannonLimitEbN0_thirteen_fifteen_sub_lt :
    |decibels (shannonLimitEbN0 (infoRateLDS (1 / 3) 2 13 15)) - (-0.38)| < 0.01 := by
  set x := shannonLimitEbN0 (infoRateLDS (1 / 3) 2 13 15)
  rcases shannonLimitEbN0_thirteen_fifteen_bounds with ⟨hlo, hhi⟩
  have hxpos : 0 < x := by linarith
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpow_lo : (10 : ℝ) ^ (-(1 : ℝ) / (26 : ℕ)) < 0.9155 :=
    rpow_neg_inv_nat_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpow_hi : (0.916 : ℝ) < (10 : ℝ) ^ (-(1 : ℝ) / (27 : ℕ)) :=
    lt_rpow_neg_inv_nat (by norm_num) (by norm_num) (by norm_num)
  have hlog_lo : -(1 : ℝ) / (26 : ℕ) < Real.logb 10 x :=
    (Real.lt_logb_iff_rpow_lt h10 hxpos).2 (lt_trans hpow_lo hlo)
  have hlog_hi : Real.logb 10 x < -(1 : ℝ) / (27 : ℕ) :=
    (Real.logb_lt_iff_lt_rpow h10 hxpos).2 (lt_trans hhi hpow_hi)
  norm_num at hlog_lo hlog_hi
  rw [decibels_apply]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2201_00204

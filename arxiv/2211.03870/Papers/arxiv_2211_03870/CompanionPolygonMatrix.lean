module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Pach, Gábor Tardos, "Where have all
   the grasshoppers gone?", arXiv:2211.03870, https://arxiv.org/abs/2211.03870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Polygon.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular-Polygon Companion Matrices, Partial Sums, and Planar Similarity

Algebraic, geometric, and elementary number-theoretic regular-polygon companion-matrix machinery
for `arXiv:2211.03870`:

* **Companion matrix and characteristic polynomial** (`polygonCompanion`): the $n \times n$ integer
  companion matrix $M$ with $-1$ across row $0$ and $1$ on the subdiagonal, its determinant
  `(-1) ^ n` and unimodularity `|det M| = 1`, its cyclotomic characteristic polynomial
  $\sum_{j = 0}^n t^j$ (`charpoly_polygonCompanion`), and $\sum_{j = 0}^n M^j = 0$
  (`sum_pow_polygonCompanion`).
* **Partial-sum polynomial matrices** (`partialSumPoly`, `polygonPartialSum`): the matrices
  $B_k = \sum_{j = 0}^{k - 1} M^j$, periodicity $B_{n + 1} = 0$, $B_{k(n + 1)} = 0$, and
  $B_{k(n + 1) + 1} = I$, factorization $B_i \sum_{j = 0}^{l - 1} M^{ij} = B_{il}$, unimodularity
  `|(polygonPartialSum n i).det| = 1` for $\gcd(i, n + 1) = 1$, and first-column telescoping
  $B_i e_0 = e_{i - 1}$ for $1 \le i \le n$.
* **Planar rotations, $2 \times 2$ conformal matrices, and origin-shifted regular $(n + 1)$-gons**
  (`planarRotationMatrix`, `conformalSubalgebra`, `originShiftedPolygonMatrix`): orthogonality and
  angle-addition of $S(\theta)$, conformal polar decomposition $f(S) = \lambda T$ ($\lambda \ge 0$,
  $T \in O(2)$) for integer polynomials $f$, intertwining $P M = S(2\pi / N) P$, strict diagonal
  inequality $|p_1| < |p_i|$ ($1 < i < N - 1$), and scaling $P B_i = \lambda T P$ ($\lambda > 1$).
* **Coprime proper-diagonal existence** (`exists_coprime_strict_between`,
  `not_exists_coprime_strict_between_of_mem_three_four_six`, `exists_coprime_strict_between_iff`):
  constructive witnesses $1 < i < N - 1$ coprime to $N$ for $N \ge 5$, $N \ne 6$, and converse on
  $N \in \{3, 4, 6\}$.

## Main declarations

* `Papers.arxiv_2211_03870.polygonCompanion`, `det_polygonCompanion`, `abs_det_polygonCompanion`,
  `charpoly_polygonCompanion`, `sum_pow_polygonCompanion`.
* `Papers.arxiv_2211_03870.partialSumPoly`, `polygonPartialSum`,
  `aeval_polygonCompanion_partialSumPoly`, `polygonPartialSum_succ_self`,
  `polygonPartialSum_mul_succ`, `polygonPartialSum_mul_succ_add_one`,
  `polygonPartialSum_mul_geom_sum`, `abs_det_polygonPartialSum_of_coprime`,
  `polygonPartialSum_mulVec_single_zero`, `mul_map_polygonPartialSum_col_zero`.
* `Papers.arxiv_2211_03870.planarRotationMatrix`, `planarRotationMatrix_mem_orthogonalGroup`,
  `planarRotationMatrix_add`, `exists_nonneg_smul_orthogonalGroup_aeval_planarRotationMatrix`,
  `originShiftedPolygonMatrix`, `originShiftedPolygonMatrix_mul_polygonCompanion`,
  `norm_side_lt_norm_diagonal_of_isPosRegular`,
  `exists_one_lt_smul_orthogonalGroup_originShiftedPolygonMatrix_mul_partialSum`.
* `Papers.arxiv_2211_03870.exists_coprime_strict_between`,
  `not_exists_coprime_strict_between_of_mem_three_four_six`, `exists_coprime_strict_between_iff`,
  `exists_unimodular_matrix_one_lt_smul_orthogonalGroup_of_isPosRegular`,
  `exists_unimodular_matrix_one_lt_smul_orthogonalGroup_of_isRegular`.

## Source correspondence

* Section 4 (, proof of Theorem 1.1 / , lines 197--274 of
  `pentagons050823arXiv.tex`, including Figure 1 on lines 201--220):
  - Lines 224--231, 241, 257: `polygonCompanion`, `det_polygonCompanion`,
    `abs_det_polygonCompanion`, `charpoly_polygonCompanion`, `sum_pow_polygonCompanion`.
  - Lines 232--238 and Figure 1 (lines 201--220): `planarRotationMatrix`,
    `originShiftedPolygonMatrix`, `originShiftedPolygonMatrix_mul_polygonCompanion`.
  - Lines 244--249: `conformalSubalgebra`,
    `exists_nonneg_smul_orthogonalGroup_aeval_planarRotationMatrix`,
    `originShiftedPolygonMatrix_mul_aeval_polygonCompanion`.
  - Lines 255--265: `partialSumPoly`, `polygonPartialSum`, `aeval_polygonCompanion_partialSumPoly`,
    `polygonPartialSum_succ_self`, `polygonPartialSum_mul_succ`,
    `polygonPartialSum_mul_succ_add_one`, `polygonPartialSum_mul_geom_sum`,
    `abs_det_polygonPartialSum_of_coprime`.
  - Lines 268--271: `polygonCompanion_pow_mulVec_single_zero_of_pos`,
    `polygonPartialSum_mulVec_single_zero`, `mul_map_polygonPartialSum_col_zero`,
    `norm_side_lt_norm_diagonal_of_isPosRegular`,
    `exists_one_lt_smul_orthogonalGroup_originShiftedPolygonMatrix_mul_partialSum`.
  - Line 273: `exists_coprime_strict_between`,
    `not_exists_coprime_strict_between_of_mem_three_four_six`, `exists_coprime_strict_between_iff`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry EuclideanSpace Matrix Polynomial

namespace Papers.arxiv_2211_03870

/-! ### Companion matrix of an origin-shifted regular polygon -/

/-- The $n \times n$ integer companion matrix of a regular $(n + 1)$-gon in origin-shifted vertex
coordinates, with $-1$ in row $0$, $1$ on the subdiagonal $k = l + 1$, and $0$ elsewhere. -/
def polygonCompanion (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun k l ↦ if (k : ℕ) = 0 then -1 else if (k : ℕ) = (l : ℕ) + 1 then 1 else 0

/-- Definitional expansion of `polygonCompanion`. -/
theorem polygonCompanion_def (n : ℕ) : polygonCompanion n =
    Matrix.of fun (k l : Fin n) ↦
      if (k : ℕ) = 0 then -1 else if (k : ℕ) = (l : ℕ) + 1 then 1 else 0 := by rfl

/-- Matrix entry evaluation of `polygonCompanion` at `(k, l)`. -/
@[simp, grind =]
theorem polygonCompanion_apply (n : ℕ) (k l : Fin n) : polygonCompanion n k l =
    if (k : ℕ) = 0 then -1 else if (k : ℕ) = (l : ℕ) + 1 then 1 else 0 := by rfl

private lemma polygonCompanion_submatrix_succ_castSucc (m : ℕ) :
    (polygonCompanion (m + 1)).submatrix
      (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last, polygonCompanion_apply,
    Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_right_cancel_iff,
    Matrix.one_apply, Fin.ext_iff]

/-- The determinant of `polygonCompanion n` equals `(-1 : ℤ) ^ n`. -/
theorem det_polygonCompanion (n : ℕ) : (polygonCompanion n).det = (-1 : ℤ) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Matrix.det_succ_column _ (Fin.last m), Finset.sum_eq_single (0 : Fin (m + 1))]
    · rw [polygonCompanion_submatrix_succ_castSucc, Matrix.det_one]
      simp [polygonCompanion_apply, pow_succ]
    · intro i _ hi0
      have hi_pos : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [polygonCompanion_apply, hi_pos, ne_of_lt i.isLt]
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

/-- Every companion matrix `polygonCompanion n` is unimodular (`|det M| = 1`). -/
@[simp] theorem abs_det_polygonCompanion (n : ℕ) : |(polygonCompanion n).det| = 1 := by
  rw [det_polygonCompanion, abs_pow, abs_neg, abs_one, one_pow]

private lemma charmatrix_polygonCompanion_submatrix_castSucc (m : ℕ) :
    (polygonCompanion (m + 1)).charmatrix.submatrix Fin.castSucc Fin.castSucc =
      (polygonCompanion m).charmatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [polygonCompanion_apply]
  · simp [Matrix.charmatrix_apply_ne _ _ _ hij,
      Matrix.charmatrix_apply_ne _ _ _ fun h ↦ hij (Fin.castSucc_injective _ h),
      polygonCompanion_apply]

private lemma det_charmatrix_polygonCompanion_succ_castSucc (m : ℕ) :
    ((polygonCompanion (m + 1)).charmatrix.submatrix Fin.succ Fin.castSucc).det =
      (-1 : ℤ[X]) ^ m := by
  set B := (polygonCompanion (m + 1)).charmatrix.submatrix Fin.succ Fin.castSucc
  have htri : B.IsUpperTriangular := fun i j hij ↦ by
    have hlt : (j : ℕ) < (i : ℕ) := hij
    have hne : i.succ ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hval : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [B, Matrix.charmatrix_apply_ne _ _ _ hne, polygonCompanion_apply, hval]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ i : Fin m, B i i = (-1 : ℤ[X]) := fun i ↦ by
    have hne : i.succ ≠ i.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
    simp [B, Matrix.charmatrix_apply_ne _ _ _ hne, polygonCompanion_apply]
  simp [hdiag]

private lemma charpoly_polygonCompanion_succ (m : ℕ) :
    (polygonCompanion (m + 1)).charpoly = 1 + Polynomial.X * (polygonCompanion m).charpoly := by
  cases m with
  | zero => simp [Matrix.charpoly, polygonCompanion_apply, add_comm]
  | succ k =>
    let d : ℕ := k + 1
    change (polygonCompanion (d + 1)).charmatrix.det =
      1 + Polynomial.X * (polygonCompanion d).charpoly
    rw [Matrix.det_succ_column _ (Fin.last d)]
    have hne0 : (0 : Fin (d + 1)) ≠ Fin.last d := fun h ↦ by
      have hv := congrArg Fin.val h; simp [d] at hv
    have hsum : (Finset.univ : Finset (Fin (d + 1))) =
        insert (0 : Fin (d + 1)) (insert (Fin.last d)
          ((Finset.univ.erase (Fin.last d)).erase 0)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]; tauto
    rw [hsum, Finset.sum_insert (by simp [hne0]), Finset.sum_insert (by simp)]
    have hrest : ∑ i ∈ (Finset.univ.erase (Fin.last d)).erase 0,
        (-1 : ℤ[X]) ^ ((i : ℕ) + (Fin.last d : ℕ)) *
          (polygonCompanion (d + 1)).charmatrix i (Fin.last d) *
          ((polygonCompanion (d + 1)).charmatrix.submatrix i.succAbove
            (Fin.last d).succAbove).det = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have hval0 : (i : ℕ) ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
        simp [Matrix.charmatrix_apply_ne _ _ _ hi.2, polygonCompanion_apply, hval0, ne_of_lt i.isLt]
    have h0_entry : (polygonCompanion (d + 1)).charmatrix 0 (Fin.last d) = 1 := by
      simp [polygonCompanion_apply]
    have hlast_entry :
        (polygonCompanion (d + 1)).charmatrix (Fin.last d) (Fin.last d) = Polynomial.X := by
      simp [polygonCompanion_apply, show d ≠ 0 by omega]
    rw [hrest, add_zero, h0_entry, hlast_entry]
    simp only [Fin.val_zero, zero_add, Fin.val_last, Fin.succAbove_zero, Fin.succAbove_last]
    rw [det_charmatrix_polygonCompanion_succ_castSucc,
      charmatrix_polygonCompanion_submatrix_castSucc,
      show (-1 : ℤ[X]) ^ d * 1 * (-1 : ℤ[X]) ^ d = 1 by
        rw [mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow],
      show (-1 : ℤ[X]) ^ (d + d) = 1 by rw [← two_mul, pow_mul, sq, neg_one_mul, neg_neg, one_pow],
      one_mul]
    rfl

/-- The characteristic polynomial of `polygonCompanion n` is the cyclotomic sum
$\sum_{j = 0}^n X^j$. -/
theorem charpoly_polygonCompanion (n : ℕ) :
    (polygonCompanion n).charpoly = ∑ j ∈ Finset.range (n + 1), Polynomial.X ^ j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [charpoly_polygonCompanion_succ, ih, Finset.sum_range_succ' _ (m + 1), pow_zero,
      Finset.mul_sum, add_comm]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun _ _ ↦ (pow_succ' _ _).symm)

/-- Evaluating $\sum_{j = 0}^n X^j$ at `polygonCompanion n` yields the zero matrix. -/
theorem sum_pow_polygonCompanion (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (polygonCompanion n) ^ j) = 0 := by
  simpa [charpoly_polygonCompanion, map_sum] using Matrix.aeval_self_charpoly (polygonCompanion n)

/-! ### Partial-sum polynomial matrices, unimodularity, and first-column telescoping -/

/-- The integer geometric partial-sum polynomial $\sum_{j = 0}^{k - 1} X^j$. -/
noncomputable def partialSumPoly (k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range k, Polynomial.X ^ j

/-- Definitional expansion of `partialSumPoly`. -/
theorem partialSumPoly_def (k : ℕ) :
    partialSumPoly k = ∑ j ∈ Finset.range k, Polynomial.X ^ j := by rfl

/-- The $k$-th partial-sum companion matrix $B_k = \sum_{j = 0}^{k - 1} M^j$. -/
def polygonPartialSum (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ j ∈ Finset.range k, (polygonCompanion n) ^ j

/-- Definitional expansion of `polygonPartialSum`. -/
theorem polygonPartialSum_def (n k : ℕ) :
    polygonPartialSum n k = ∑ j ∈ Finset.range k, (polygonCompanion n) ^ j := by rfl

/-- Entrywise evaluation of `polygonPartialSum`. -/
@[simp, grind =]
theorem polygonPartialSum_apply (n k : ℕ) (r c : Fin n) :
    polygonPartialSum n k r c = ∑ j ∈ Finset.range k, ((polygonCompanion n) ^ j) r c :=
  Matrix.sum_apply r c (Finset.range k) fun j ↦ (polygonCompanion n) ^ j

/-- At $k = 0$, `polygonPartialSum n 0` is the zero matrix. -/
@[simp] theorem polygonPartialSum_zero (n : ℕ) : polygonPartialSum n 0 = 0 := by
  simp [polygonPartialSum]

/-- At $k = 1$, `polygonPartialSum n 1` is the identity matrix. -/
@[simp] theorem polygonPartialSum_one (n : ℕ) : polygonPartialSum n 1 = 1 := by
  simp [polygonPartialSum]

/-- Evaluating `partialSumPoly k` at `polygonCompanion n` yields `polygonPartialSum n k`. -/
theorem aeval_polygonCompanion_partialSumPoly (n k : ℕ) :
    Polynomial.aeval (polygonCompanion n) (partialSumPoly k) = polygonPartialSum n k := by
  simp [partialSumPoly, polygonPartialSum, map_sum]

/-- Shift recurrence $1 + M B_k = B_{k + 1}$ for `polygonPartialSum`. -/
theorem one_add_polygonCompanion_mul_polygonPartialSum (n k : ℕ) :
    1 + polygonCompanion n * polygonPartialSum n k = polygonPartialSum n (k + 1) := by
  rw [polygonPartialSum_def, polygonPartialSum_def, Finset.mul_sum, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', add_comm]

/-- Append recurrence $B_{k + 1} = B_k + M^k$ for `polygonPartialSum`. -/
theorem polygonPartialSum_succ (n k : ℕ) :
    polygonPartialSum n (k + 1) = polygonPartialSum n k + (polygonCompanion n) ^ k :=
  Finset.sum_range_succ _ k

/-- Vanishing of the full period sum $B_{n + 1} = 0$. -/
@[simp] theorem polygonPartialSum_succ_self (n : ℕ) : polygonPartialSum n (n + 1) = 0 :=
  sum_pow_polygonCompanion n

/-- Geometric block factorization $B_i \sum_{j = 0}^{l - 1} M^{ij} = B_{il}$. -/
theorem polygonPartialSum_mul_geom_sum (n i l : ℕ) :
    polygonPartialSum n i * (∑ j ∈ Finset.range l, (polygonCompanion n) ^ (i * j)) =
      polygonPartialSum n (i * l) := by
  induction l with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, polygonPartialSum_def n i, Finset.sum_mul]
    have hpow : ∑ x ∈ Finset.range i, (polygonCompanion n) ^ x * (polygonCompanion n) ^ (i * m) =
        ∑ x ∈ Finset.range i, (polygonCompanion n) ^ (i * m + x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← pow_add, add_comm]
    rw [hpow, polygonPartialSum_def n (i * m), ← Finset.sum_range_add, ← Nat.mul_succ,
      ← polygonPartialSum_def]

/-- Vanishing at every multiple of the polygon order: $B_{k(n + 1)} = 0$. -/
@[simp] theorem polygonPartialSum_mul_succ (n k : ℕ) : polygonPartialSum n (k * (n + 1)) = 0 := by
  rw [Nat.mul_comm, ← polygonPartialSum_mul_geom_sum, polygonPartialSum_succ_self, zero_mul]

/-- Periodicity at $1 \bmod (n + 1)$: $B_{k(n + 1) + 1} = 1$. -/
@[simp] theorem polygonPartialSum_mul_succ_add_one (n k : ℕ) :
    polygonPartialSum n (k * (n + 1) + 1) = 1 := by
  rw [← one_add_polygonCompanion_mul_polygonPartialSum, polygonPartialSum_mul_succ, mul_zero,
    add_zero]

private lemma exists_mul_eq_mul_add_one_of_coprime {N i : ℕ} (hN : 2 ≤ N)
    (hi : Nat.Coprime i N) : ∃ l k : ℕ, 1 ≤ l ∧ i * l = k * N + 1 := by
  have hi_pos : 1 ≤ i := by
    by_contra! hi0
    have h0 : i = 0 := by omega
    subst h0
    have h1 : N = 1 := by simpa using hi.gcd_eq_one
    omega
  have hbez : (N : ℤ).gcd i = (N : ℤ) * Nat.gcdA N i + (i : ℤ) * Nat.gcdB N i :=
    Nat.gcd_eq_gcd_ab N i
  have hgcd1 : ((N : ℤ).gcd i : ℤ) = 1 := by norm_cast; exact hi.symm.gcd_eq_one
  rw [hgcd1] at hbez
  let b : ℤ := Nat.gcdB N i
  let a : ℤ := Nat.gcdA N i
  let l_int : ℤ := b % (N : ℤ) + (N : ℤ)
  have hl_ge : (2 : ℤ) ≤ l_int := by have := Int.emod_nonneg b (by omega : (N : ℤ) ≠ 0); omega
  let q_int : ℤ := (i : ℤ) * (1 - b / (N : ℤ)) - a
  have hrel : (i : ℤ) * l_int = q_int * (N : ℤ) + 1 := by
    have hdiv : b % (N : ℤ) + (N : ℤ) * (b / (N : ℤ)) = b := Int.emod_add_mul_ediv b (N : ℤ)
    dsimp [l_int, q_int]; linear_combination (i : ℤ) * hdiv - hbez
  have hq_nonneg : 0 ≤ q_int := by
    have hi1 : (1 : ℤ) ≤ (i : ℤ) := by omega
    have hN1 : (0 : ℤ) < (N : ℤ) := by omega
    nlinarith
  refine ⟨l_int.toNat, q_int.toNat, by omega, Int.ofNat.inj ?_⟩
  have hl_cast : (l_int.toNat : ℤ) = l_int := Int.toNat_of_nonneg (by omega)
  have hq_cast : (q_int.toNat : ℤ) = q_int := Int.toNat_of_nonneg hq_nonneg
  calc
    ((i * l_int.toNat : ℕ) : ℤ) = (i : ℤ) * l_int := by simp [hl_cast]
    _ = q_int * (N : ℤ) + 1 := hrel
    _ = ((q_int.toNat * N + 1 : ℕ) : ℤ) := by simp [hq_cast]

private lemma int_abs_eq_one_of_mul_eq_one {a b : ℤ} (h : a * b = 1) : |a| = 1 := by
  have habs : |a| * |b| = 1 := by rw [← abs_mul, h, abs_one]
  have hnea : |a| ≠ 0 := fun ha ↦ by rw [ha, zero_mul] at habs; norm_num at habs
  have hneb : |b| ≠ 0 := fun hb ↦ by rw [hb, mul_zero] at habs; norm_num at habs
  have h1a : 1 ≤ |a| := by have := abs_nonneg a; omega
  have h1b : 1 ≤ |b| := by have := abs_nonneg b; omega
  nlinarith

/-- Whenever $i$ is coprime to $n + 1$ ($n \ge 1$), the partial-sum matrix $B_i$ is unimodular
(`|(polygonPartialSum n i).det| = 1`). -/
theorem abs_det_polygonPartialSum_of_coprime {n i : ℕ} (hn : 1 ≤ n)
    (hi : Nat.Coprime i (n + 1)) :
    |(polygonPartialSum n i).det| = 1 := by
  obtain ⟨l, k, _, hlk⟩ := exists_mul_eq_mul_add_one_of_coprime (by omega : 2 ≤ n + 1) hi
  have hmul :
      polygonPartialSum n i * (∑ j ∈ Finset.range l, (polygonCompanion n) ^ (i * j)) = 1 := by
    rw [polygonPartialSum_mul_geom_sum, hlk, polygonPartialSum_mul_succ_add_one]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact int_abs_eq_one_of_mul_eq_one hdet

/-- Action of `polygonCompanion n` on standard basis vector $e_k$ for $k + 1 < n$:
$M e_k = e_{k + 1} - e_0$. -/
theorem polygonCompanion_mulVec_single_of_add_one_lt {n k : ℕ} (hk : k + 1 < n) :
    polygonCompanion n *ᵥ Pi.single ⟨k, by omega⟩ (1 : ℤ) =
      Pi.single ⟨k + 1, hk⟩ 1 - Pi.single ⟨0, by omega⟩ 1 := by
  have hn_pos : 0 < n := by omega
  have hk_lt : k < n := by omega
  ext r
  rw [Matrix.mulVec_single_one]
  change polygonCompanion n r ⟨k, hk_lt⟩ =
    (Pi.single ⟨k + 1, hk⟩ (1 : ℤ) : Fin n → ℤ) r -
      (Pi.single ⟨0, hn_pos⟩ (1 : ℤ) : Fin n → ℤ) r
  rw [polygonCompanion_apply]
  by_cases hr0 : (r : ℕ) = 0
  · have hr_eq : r = ⟨0, hn_pos⟩ := Fin.ext hr0
    have h0_ne : (⟨0, hn_pos⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [hr_eq]; simp [h0_ne]
  · have hr_ne0 : r ≠ ⟨0, hn_pos⟩ := fun h ↦ hr0 (congrArg Fin.val h)
    by_cases hrk : (r : ℕ) = k + 1
    · have hr_eq : r = ⟨k + 1, hk⟩ := Fin.ext hrk
      have hk_ne0 : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨0, hn_pos⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv
      rw [hr_eq]; simp [hk_ne0]
    · have hr_nek : r ≠ ⟨k + 1, hk⟩ := fun h ↦ hrk (congrArg Fin.val h)
      simp [hr0, hrk, hr_ne0, hr_nek]

/-- Action of `(polygonCompanion n) ^ 0` on the first standard basis vector $e_0$. -/
theorem polygonCompanion_pow_zero_mulVec_single_zero {n : ℕ} (hn : 0 < n) :
    ((polygonCompanion n) ^ 0) *ᵥ Pi.single ⟨0, hn⟩ (1 : ℤ) = Pi.single ⟨0, hn⟩ 1 := by
  rw [pow_zero, Matrix.one_mulVec]

/-- Action of `(polygonCompanion n) ^ j` on the first standard basis vector $e_0$ for
$1 \le j < n$: $M^j e_0 = e_j - e_{j - 1}$. -/
theorem polygonCompanion_pow_mulVec_single_zero_of_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    ((polygonCompanion n) ^ j) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℤ) =
      Pi.single ⟨j, hjn⟩ 1 - Pi.single ⟨j - 1, by omega⟩ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  induction m with
  | zero => simpa using polygonCompanion_mulVec_single_of_add_one_lt (k := 0) hjn
  | succ m ih =>
    have hm_lt : m + 1 < n := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.succ_pos m) hm_lt, Matrix.mulVec_sub]
    have heq2 : (⟨m.succ - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := by ext; simp
    rw [heq2, polygonCompanion_mulVec_single_of_add_one_lt (n := n) (k := m + 1) hjn,
      polygonCompanion_mulVec_single_of_add_one_lt (n := n) (k := m) hm_lt]
    simp

/-- First-column telescoping identity: for $1 \le i \le n$, multiplying the first standard basis
vector $e_0$ by `polygonPartialSum n i` yields $e_{i - 1}$. -/
theorem polygonPartialSum_mulVec_single_zero {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (polygonPartialSum n i) *ᵥ Pi.single ⟨0, by omega⟩ 1 = Pi.single ⟨i - 1, by omega⟩ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  induction m with
  | zero => rw [polygonPartialSum_one, Matrix.one_mulVec]
  | succ m ih =>
    rw [polygonPartialSum_succ, Matrix.add_mulVec, ih (Nat.succ_pos m) (by omega),
      polygonCompanion_pow_mulVec_single_zero_of_pos (Nat.succ_pos m) (by omega)]
    simp

/-- Entrywise first-column identity for `P * (polygonPartialSum n i).map (Int.castRingHom ℝ)`:
for $1 \le i \le n$, column `0` equals column `i - 1` of `P`. -/
theorem mul_map_polygonPartialSum_apply_zero {d n i : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (r : Fin d) :
    (P * (polygonPartialSum n i).map (Int.castRingHom ℝ)) r ⟨0, by omega⟩ =
      P r ⟨i - 1, by omega⟩ := by
  have hcast :
      (polygonPartialSum n i).map (Int.castRingHom ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) =
        Pi.single ⟨i - 1, by omega⟩ (1 : ℝ) := by
    ext k
    have hvec := congrFun (polygonPartialSum_mulVec_single_zero (n := n) hi1 hin) k
    have h0 :
        ((polygonPartialSum n i).map (Int.castRingHom ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ)) k =
          (((polygonPartialSum n i) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℤ)) k : ℝ) := by
      rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]; rfl
    rw [h0, hvec]
    by_cases hk : k = ⟨i - 1, by omega⟩ <;> simp [hk]
  have hmul :
      ((P * (polygonPartialSum n i).map (Int.castRingHom ℝ)) *ᵥ
          Pi.single ⟨0, by omega⟩ (1 : ℝ)) r =
        (P *ᵥ Pi.single ⟨i - 1, by omega⟩ (1 : ℝ)) r := by
    rw [← Matrix.mulVec_mulVec, hcast]
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hmul

/-- Column-vector corollary: for any $d \times n$ real matrix $P$ and $1 \le i \le n$, column `0`
of `P * (polygonPartialSum n i).map (Int.castRingHom ℝ)` equals column `i - 1` of `P`. -/
theorem mul_map_polygonPartialSum_col_zero {d n i : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (fun r ↦ (P * (polygonPartialSum n i).map (Int.castRingHom ℝ)) r ⟨0, by omega⟩) =
      fun r ↦ P r ⟨i - 1, by omega⟩ :=
  funext (mul_map_polygonPartialSum_apply_zero P hi1 hin)

/-! ### Planar rotation matrices and $2 \times 2$ conformal similarity subalgebra -/

/-- Counter-clockwise planar rotation matrix
$\begin{bmatrix} \cos \theta & -\sin \theta \\ \sin \theta & \cos \theta \end{bmatrix}$. -/
noncomputable def planarRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then Real.cos θ else -Real.sin θ)
    else (if c = 0 then Real.sin θ else Real.cos θ)

/-- Definitional expansion of `planarRotationMatrix`. -/
theorem planarRotationMatrix_def (θ : ℝ) : planarRotationMatrix θ =
    Matrix.of fun (r c : Fin 2) ↦
      if r = 0 then (if c = 0 then Real.cos θ else -Real.sin θ)
      else (if c = 0 then Real.sin θ else Real.cos θ) := by rfl

/-- Top-left entry `(0, 0)` of `planarRotationMatrix θ`. -/
@[simp, grind =]
theorem planarRotationMatrix_zero_zero (θ : ℝ) : planarRotationMatrix θ 0 0 = Real.cos θ := by rfl

/-- Top-right entry `(0, 1)` of `planarRotationMatrix θ`. -/
@[simp, grind =]
theorem planarRotationMatrix_zero_one (θ : ℝ) : planarRotationMatrix θ 0 1 = -Real.sin θ := by
  simp [planarRotationMatrix]

/-- Bottom-left entry `(1, 0)` of `planarRotationMatrix θ`. -/
@[simp, grind =]
theorem planarRotationMatrix_one_zero (θ : ℝ) : planarRotationMatrix θ 1 0 = Real.sin θ := by
  simp [planarRotationMatrix]

/-- Bottom-right entry `(1, 1)` of `planarRotationMatrix θ`. -/
@[simp, grind =]
theorem planarRotationMatrix_one_one (θ : ℝ) : planarRotationMatrix θ 1 1 = Real.cos θ := by
  simp [planarRotationMatrix]

/-- Every `planarRotationMatrix θ` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem planarRotationMatrix_mem_orthogonalGroup (θ : ℝ) :
    planarRotationMatrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- The determinant of `planarRotationMatrix θ` equals `1`. -/
@[simp] theorem det_planarRotationMatrix (θ : ℝ) : (planarRotationMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [planarRotationMatrix_zero_zero, planarRotationMatrix_one_one,
    planarRotationMatrix_zero_one, planarRotationMatrix_one_zero]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- At angle `0`, `planarRotationMatrix 0` is the $2 \times 2$ identity matrix. -/
@[simp] theorem planarRotationMatrix_zero : planarRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Angle-addition homomorphism $S(\alpha + \beta) = S(\alpha) S(\beta)$ for
`planarRotationMatrix`. -/
theorem planarRotationMatrix_add (α β : ℝ) :
    planarRotationMatrix (α + β) = planarRotationMatrix α * planarRotationMatrix β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private def conformalMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then a else -b) else (if c = 0 then b else a)

private lemma conformalMat_one_zero : conformalMat 1 0 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [conformalMat]

private lemma conformalMat_zero_zero : conformalMat 0 0 = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [conformalMat]

private lemma conformalMat_add (a₁ b₁ a₂ b₂ : ℝ) :
    conformalMat a₁ b₁ + conformalMat a₂ b₂ = conformalMat (a₁ + a₂) (b₁ + b₂) := by
  ext r c; simp only [Matrix.add_apply, conformalMat, Matrix.of_apply]; split_ifs <;> ring

private lemma conformalMat_smul (c a b : ℝ) :
    c • conformalMat a b = conformalMat (c * a) (c * b) := by
  ext r col; fin_cases r <;> fin_cases col <;> simp [conformalMat]

private lemma conformalMat_mul (a₁ b₁ a₂ b₂ : ℝ) :
    conformalMat a₁ b₁ * conformalMat a₂ b₂ =
      conformalMat (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conformalMat] <;> ring

private lemma conformalMat_transpose (a b : ℝ) :
    (conformalMat a b)ᵀ = conformalMat a (-b) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [conformalMat]

/-- The $\mathbb{R}$-subalgebra of $2 \times 2$ conformal matrices
$\left\{\begin{bmatrix} a & -b \\ b & a \end{bmatrix} \;\middle|\; a, b \in \mathbb{R}\right\}$. -/
def conformalSubalgebra : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := { A : Matrix (Fin 2) (Fin 2) ℝ |
    ∃ a b : ℝ, A = Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then a else -b) else (if c = 0 then b else a) }
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, conformalMat_mul a₁ b₁ a₂ b₂⟩
  one_mem' := ⟨1, 0, conformalMat_one_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, conformalMat_add a₁ b₁ a₂ b₂⟩
  zero_mem' := ⟨0, 0, conformalMat_zero_zero.symm⟩
  algebraMap_mem' r := ⟨r, 0, by
    rw [Algebra.algebraMap_eq_smul_one, ← conformalMat_one_zero, conformalMat_smul,
      mul_one, mul_zero]; rfl⟩

/-- Membership characterization for `conformalSubalgebra`. -/
@[simp, grind =]
theorem mem_conformalSubalgebra_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A ∈ conformalSubalgebra ↔ ∃ a b : ℝ, A = Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then a else -b) else (if c = 0 then b else a) := Iff.rfl

/-- Every `planarRotationMatrix θ` lies in `conformalSubalgebra`. -/
theorem planarRotationMatrix_mem_conformalSubalgebra (θ : ℝ) :
    planarRotationMatrix θ ∈ conformalSubalgebra := ⟨Real.cos θ, Real.sin θ, rfl⟩

/-- Every real polynomial evaluated at a matrix in `conformalSubalgebra` lies in
`conformalSubalgebra`. -/
theorem aeval_mem_conformalSubalgebra {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ conformalSubalgebra) (p : Polynomial ℝ) :
    Polynomial.aeval A p ∈ conformalSubalgebra := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact conformalSubalgebra.add_mem hp hq
  | monomial m c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact conformalSubalgebra.smul_mem (conformalSubalgebra.pow_mem hA m) c

/-- Every matrix in `conformalSubalgebra` factors as `lam • T` with `0 ≤ lam` and
`T ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exists_nonneg_smul_orthogonalGroup_of_mem_conformalSubalgebra
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ conformalSubalgebra) :
    ∃ (lam : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ lam ∧ T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ A = lam • T := by
  rcases hA with ⟨a, b, rfl⟩
  change ∃ (lam : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
    0 ≤ lam ∧ T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ conformalMat a b = lam • T
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb
    exact ⟨0, 1, le_rfl, Submonoid.one_mem _, by rw [zero_smul, conformalMat_zero_zero]⟩
  · have hab_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    let lam : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hab_pos
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have hlam_sq : lam ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab_pos.le
    refine ⟨lam, conformalMat (a / lam) (b / lam), hlam_pos.le, ?_,
      by rw [conformalMat_smul, mul_div_cancel₀ _ hlam_ne, mul_div_cancel₀ _ hlam_ne]⟩
    rw [Matrix.mem_orthogonalGroup_iff, conformalMat_transpose, conformalMat_mul,
      show a / lam * (a / lam) - b / lam * -(b / lam) = 1 by field_simp [hlam_ne]; linarith,
      show a / lam * -(b / lam) + b / lam * (a / lam) = 0 by ring, conformalMat_one_zero]

/-- Every integer polynomial evaluated at `planarRotationMatrix θ` has the conformal polar form
`lam • T` for some `0 ≤ lam` and `T ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exists_nonneg_smul_orthogonalGroup_aeval_planarRotationMatrix
    (f : Polynomial ℤ) (θ : ℝ) :
    ∃ (lam : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ lam ∧ T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        Polynomial.aeval (planarRotationMatrix θ) (f.map (algebraMap ℤ ℝ)) = lam • T :=
  exists_nonneg_smul_orthogonalGroup_of_mem_conformalSubalgebra
    (aeval_mem_conformalSubalgebra (planarRotationMatrix_mem_conformalSubalgebra θ)
      (f.map (algebraMap ℤ ℝ)))

/-! ### Origin-shifted regular $(n + 1)$-gon matrix and Figure 1 intertwining -/

/-- The $2 \times n$ origin-shifted vertex matrix of an $(n + 1)$-gon `C` in
`EuclideanSpace ℝ (Fin 2)`, whose $j$-th column is `C j.succ - C 0`. -/
noncomputable def originShiftedPolygonMatrix {n : ℕ}
    (C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun r j ↦ (C j.succ - C 0) r

/-- Definitional expansion of `originShiftedPolygonMatrix`. -/
theorem originShiftedPolygonMatrix_def {n : ℕ} (C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)) :
    originShiftedPolygonMatrix C = Matrix.of fun r j ↦ (C j.succ - C 0) r := by rfl

/-- Entrywise evaluation of `originShiftedPolygonMatrix`. -/
@[simp, grind =]
theorem originShiftedPolygonMatrix_apply {n : ℕ}
    (C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)) (r : Fin 2) (j : Fin n) :
    originShiftedPolygonMatrix C r j = (C j.succ - C 0) r := by rfl

private lemma regular_sub_center_next {N : ℕ} (c : EuclideanSpace ℝ (Fin 2)) (rad θ₀ : ℝ)
    (k : Fin N) (r : Fin 2) :
    (Polygon.regular N c rad θ₀ (finRotate N k) - c) r =
      if r = 0 then rad * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / N + 2 * Real.pi / N)
      else rad * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / N + 2 * Real.pi / N) := by
  simp only [PiLp.sub_apply, Polygon.regular_apply, add_sub_cancel_left]
  rw [Fin.coe_finRotate_eq_ite]
  by_cases h : (k : ℕ) + 1 = N
  · rw [ite_eq_left h]
    have hk_lt := k.isLt
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkN' : (N : ℝ) = (k : ℝ) + 1 := by exact_mod_cast h.symm
    rw [Nat.cast_zero, mul_zero, zero_div, add_zero,
      show θ₀ + 2 * Real.pi * (k : ℝ) / N + 2 * Real.pi / N = θ₀ + 2 * Real.pi by
        rw [hkN']; field_simp [hN0]; ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [ite_eq_right h, Nat.cast_add, Nat.cast_one,
      show θ₀ + 2 * Real.pi * ((k : ℝ) + 1) / N =
        θ₀ + 2 * Real.pi * (k : ℝ) / N + 2 * Real.pi / N by ring]

private lemma mul_map_polygonCompanion_apply {n : ℕ}
    (C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)) (r : Fin 2) (j : Fin n) :
    (originShiftedPolygonMatrix C * (polygonCompanion n).map (Int.castRingHom ℝ)) r j =
      (C (finRotate (n + 1) j.succ) - C ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt j.isLt)⟩) r := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  let k0 : Fin n := ⟨0, hn_pos⟩
  have hk0_succ : k0.succ = ⟨1, Nat.succ_lt_succ hn_pos⟩ := by ext; simp [k0]
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 < n
  · let k1 : Fin n := ⟨(j : ℕ) + 1, hj⟩
    have hk01 : k0 ≠ k1 := fun h ↦ by have hv := congrArg Fin.val h; simp [k0, k1] at hv
    have huniv : (Finset.univ : Finset (Fin n)) =
        insert k0 (insert k1 ((Finset.univ.erase k1).erase k0)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]; tauto
    rw [huniv, Finset.sum_insert (by simp [hk01]), Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ (Finset.univ.erase k1).erase k0,
        originShiftedPolygonMatrix C r k *
          ((polygonCompanion n).map (Int.castRingHom ℝ)) k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have hv0 : (k : ℕ) ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
        have hv1 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hk.2 (Fin.ext h)
        simp [polygonCompanion_apply, hv0, hv1]
    have hrot : finRotate (n + 1) j.succ = k1.succ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt]; · simp [k1]
      · simp only [Fin.val_succ]; omega
    rw [hrest, add_zero]
    simp only [Matrix.map_apply, polygonCompanion_apply, k0, k1, ↓reduceIte,
      Nat.succ_ne_zero, Int.coe_castRingHom, Int.cast_neg, Int.cast_one,
      originShiftedPolygonMatrix_apply, hrot, hk0_succ, PiLp.sub_apply]
    ring
  · have hj_lt := j.isLt
    have hjeq : (j : ℕ) + 1 = n := by omega
    rw [Finset.sum_eq_single k0]
    · have hrot : finRotate (n + 1) j.succ = 0 := by
        ext; rw [Fin.coe_finRotate_eq_ite]; simp [hjeq]
      simp only [Matrix.map_apply, polygonCompanion_apply, k0, ↓reduceIte,
        Int.coe_castRingHom, Int.cast_neg, Int.cast_one, originShiftedPolygonMatrix_apply,
        hrot, hk0_succ, PiLp.sub_apply]
      ring
    · intro k _ hne0
      have hk_lt := k.isLt
      have hv0 : (k : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have hv1 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [polygonCompanion_apply, hv0, hv1]
    · exact fun hk0 ↦ absurd (Finset.mem_univ _) hk0

/-- Intertwining identity $P M = S(2\pi / (n + 1)) P$ for the origin-shifted vertex matrix of any
positively oriented regular $(n + 1)$-gon. -/
theorem originShiftedPolygonMatrix_mul_polygonCompanion {n : ℕ}
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)}
    (hC : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation) :
    originShiftedPolygonMatrix C * (polygonCompanion n).map (Int.castRingHom ℝ) =
      planarRotationMatrix (2 * Real.pi / (n + 1)) * originShiftedPolygonMatrix C := by
  obtain ⟨c, rad, θ₀, _, rfl⟩ := Polygon.isPosRegular_iff_exists_regular.mp hC
  ext r j
  rw [mul_map_polygonCompanion_apply]
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hrot0 : finRotate (n + 1) 0 = ⟨1, Nat.succ_lt_succ hn_pos⟩ := by
    ext; rw [Fin.coe_finRotate_of_add_one_lt]; · simp
    · simp [hn_pos]
  have hsub :
      (Polygon.regular (n + 1) c rad θ₀ (finRotate (n + 1) j.succ) -
          Polygon.regular (n + 1) c rad θ₀ ⟨1, Nat.succ_lt_succ hn_pos⟩) r =
        (Polygon.regular (n + 1) c rad θ₀ (finRotate (n + 1) j.succ) - c) r -
          (Polygon.regular (n + 1) c rad θ₀ (finRotate (n + 1) 0) - c) r := by
    rw [hrot0]; simp [PiLp.sub_apply]
  rw [hsub, regular_sub_center_next, regular_sub_center_next, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, originShiftedPolygonMatrix_apply, PiLp.sub_apply, Polygon.regular_apply]
  fin_cases r
  · simp only [Fin.zero_eta, ↓reduceIte, Fin.isValue, planarRotationMatrix_zero_zero,
      planarRotationMatrix_zero_one, Real.cos_add, Real.sin_add]
    push_cast; ring
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.isValue, planarRotationMatrix_one_zero,
      planarRotationMatrix_one_one, Real.sin_add, Real.cos_add]
    push_cast; ring

/-- Power intertwining $P M^m = S(2\pi / (n + 1))^m P$ for a positively oriented regular
$(n + 1)$-gon. -/
theorem originShiftedPolygonMatrix_mul_polygonCompanion_pow {n : ℕ}
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)}
    (hC : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation) (m : ℕ) :
    originShiftedPolygonMatrix C * ((polygonCompanion n) ^ m).map (Int.castRingHom ℝ) =
      (planarRotationMatrix (2 * Real.pi / (n + 1))) ^ m * originShiftedPolygonMatrix C := by
  have hpow : ∀ t : ℕ, ((polygonCompanion n) ^ t).map (Int.castRingHom ℝ) =
      ((polygonCompanion n).map (Int.castRingHom ℝ)) ^ t := fun t ↦ by
    simpa [RingHom.mapMatrix_apply] using
      map_pow ((Int.castRingHom ℝ).mapMatrix (m := Fin n)) (polygonCompanion n) t
  rw [hpow m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      originShiftedPolygonMatrix_mul_polygonCompanion hC, ← Matrix.mul_assoc, ← pow_succ]

/-- Polynomial intertwining $P f(M) = f(S(2\pi / (n + 1))) P$ for any integer polynomial $f$ and
positively oriented regular $(n + 1)$-gon `C`. -/
theorem originShiftedPolygonMatrix_mul_aeval_polygonCompanion {n : ℕ}
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)}
    (hC : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation) (f : Polynomial ℤ) :
    originShiftedPolygonMatrix C *
        (Polynomial.aeval (polygonCompanion n) f).map (Int.castRingHom ℝ) =
      Polynomial.aeval (planarRotationMatrix (2 * Real.pi / (n + 1)))
        (f.map (algebraMap ℤ ℝ)) * originShiftedPolygonMatrix C := by
  induction f using Polynomial.induction_on with
  | C a =>
    have hC_int :
        (Polynomial.aeval (polygonCompanion n) (Polynomial.C a)).map (Int.castRingHom ℝ) =
          (a : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have haeval : Polynomial.aeval (polygonCompanion n) (Polynomial.C a) =
          a • (1 : Matrix (Fin n) (Fin n) ℤ) := by
        rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [haeval]; ext r c
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.one_apply, Int.coe_castRingHom]
      by_cases hrc : r = c <;> simp [hrc]
    rw [hC_int, Matrix.mul_smul, Matrix.mul_one, Polynomial.map_C, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]; simp
  | add p q hp hq =>
    have hmap_add : (Polynomial.aeval (polygonCompanion n) (p + q)).map (Int.castRingHom ℝ) =
        (Polynomial.aeval (polygonCompanion n) p).map (Int.castRingHom ℝ) +
          (Polynomial.aeval (polygonCompanion n) q).map (Int.castRingHom ℝ) := by
      rw [map_add]; ext r c; simp
    rw [hmap_add, Matrix.mul_add, hp, hq, Polynomial.map_add, map_add, Matrix.add_mul]
  | monomial m a ih =>
    have hrhs : Polynomial.aeval (planarRotationMatrix (2 * Real.pi / (n + 1)))
          ((Polynomial.C a * Polynomial.X ^ (m + 1)).map (algebraMap ℤ ℝ)) =
        Polynomial.aeval (planarRotationMatrix (2 * Real.pi / (n + 1)))
          ((Polynomial.C a * Polynomial.X ^ m).map (algebraMap ℤ ℝ)) *
          planarRotationMatrix (2 * Real.pi / (n + 1)) := by
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X]
    rw [hrhs, pow_succ, ← mul_assoc, map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ih,
      Polynomial.aeval_X, Matrix.mul_assoc, originShiftedPolygonMatrix_mul_polygonCompanion hC,
      ← Matrix.mul_assoc]

/-! ### Chord-over-side inequality and partial-sum similarity scaling $\lambda > 1$ -/

private lemma euclideanSpace_fin_two_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma orthogonalGroup_fin_two_mulVec_sq {T : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (T *ᵥ x) 0 ^ 2 + (T *ᵥ x) 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have hTT : Tᵀ * T = 1 := (Matrix.mem_orthogonalGroup_iff' (A := T)).mp hT
  have hdot : (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hTT, Matrix.vecMul_one]
  simpa [dotProduct, Fin.sum_univ_two, sq] using hdot

/-- Exact chord-length formula from vertex `0` to vertex `k` of `Polygon.regular (m + 1) c r θ₀`
(`0 ≤ r`). -/
theorem norm_regular_sub_zero {m : ℕ} (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) (k : Fin (m + 1)) :
    ‖Polygon.regular (m + 1) c r θ₀ k - Polygon.regular (m + 1) c r θ₀ 0‖ =
      2 * r * Real.sin ((k : ℝ) * Real.pi / (m + 1)) := by
  let N : ℕ := m + 1
  have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast k.isLt
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsin_nonneg : 0 ≤ Real.sin ((k : ℝ) * Real.pi / N) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le) hN_pos.le)
      ((div_le_iff₀ hN_pos).mpr (by nlinarith [Real.pi_pos]))
  rw [show 2 * r * Real.sin ((k : ℝ) * Real.pi / (m + 1)) =
      2 * r * Real.sin ((k : ℝ) * Real.pi / N) by dsimp [N]; push_cast; rfl]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [euclideanSpace_fin_two_norm_sq]
  simp only [PiLp.sub_apply, Polygon.regular_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl]
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
  set δ : ℝ := 2 * Real.pi * (k : ℝ) / ((m + 1 : ℕ) : ℝ)
  rw [← show δ / 2 = (k : ℝ) * Real.pi / N by dsimp [δ, N]; ring]
  have hcd : Real.cos (θ₀ + δ) * Real.cos θ₀ + Real.sin (θ₀ + δ) * Real.sin θ₀ = Real.cos δ := by
    simpa [add_sub_cancel_left] using (Real.cos_sub (θ₀ + δ) θ₀).symm
  have hc2 : Real.cos δ = Real.cos (δ / 2) ^ 2 - Real.sin (δ / 2) ^ 2 := by
    simpa [show 2 * (δ / 2) = δ by ring] using Real.cos_two_mul' (δ / 2)
  nlinarith [Real.cos_sq_add_sin_sq (θ₀ + δ), Real.cos_sq_add_sin_sq θ₀,
    Real.sin_sq_add_cos_sq (δ / 2), sq_nonneg r]

/-- Every proper diagonal from vertex `0` to vertex `i` (`1 < i < n`) of a nondegenerate positively
oriented regular $(n + 1)$-gon (`4 ≤ n`) is strictly longer than its side from `0` to `1`. -/
theorem norm_side_lt_norm_diagonal_of_isPosRegular {n i : ℕ} (hn : 4 ≤ n)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)}
    (hC : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) (hi1 : 1 < i) (hin : i < n) :
    ‖C ⟨1, by omega⟩ - C 0‖ < ‖C ⟨i, by omega⟩ - C 0‖ := by
  obtain ⟨c, r, θ₀, hr0, rfl⟩ := Polygon.isPosRegular_iff_exists_regular.mp hC
  have hedge_pos : 0 < (Polygon.regular (n + 1) c r θ₀).edgeLength 0 :=
    (Polygon.hasNondegenerateEdges_iff_edgeLength_pos _).mp hnd 0
  rw [Polygon.edgeLength_regular (by omega) c hr0 θ₀ 0] at hedge_pos
  have hr_pos : 0 < r := by
    by_contra! hr_le
    have hr_eq : r = 0 := le_antisymm hr_le hr0
    subst hr_eq; norm_num at hedge_pos
  rw [norm_regular_sub_zero c hr0 θ₀ ⟨1, by omega⟩, norm_regular_sub_zero c hr0 θ₀ ⟨i, by omega⟩]
  simp only [Nat.cast_one, one_mul]
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl]
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsin_step : ∀ m : ℕ, 1 < m → 2 * m ≤ n + 1 →
      Real.sin (Real.pi / ((n + 1 : ℕ) : ℝ)) <
        Real.sin ((m : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) := fun m hm1 hm_half ↦ by
    have hm1' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_half' : 2 * (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm_half
    refine Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [div_pos Real.pi_pos hN_pos, Real.pi_pos]) ?_ ?_
    · rw [div_le_div_iff₀ hN_pos two_pos]; nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff_of_pos_right hN_pos]; nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin (Real.pi / ((n + 1 : ℕ) : ℝ)) <
      Real.sin ((i : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) := by
    by_cases hhalf : 2 * i ≤ n + 1
    · exact hsin_step i hi1 hhalf
    · rw [show Real.sin ((i : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) =
          Real.sin (((n + 1 - i : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) by
        rw [show ((n + 1 - i : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) =
            Real.pi - (i : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega)]; field_simp [hN_pos.ne'], Real.sin_pi_sub]]
      exact hsin_step (n + 1 - i) (by omega) (by omega)
  nlinarith

/-- Multiplying the origin-shifted vertex matrix of a nondegenerate positively oriented regular
$(n + 1)$-gon (`4 ≤ n`) on the right by `polygonPartialSum n i` (`1 < i < n`) produces a strictly
enlarged rotated copy `lam • (T * P)` with `1 < lam` and `T ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exists_one_lt_smul_orthogonalGroup_originShiftedPolygonMatrix_mul_partialSum
    {n i : ℕ} (hn : 4 ≤ n) {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)}
    (hC : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) (hi1 : 1 < i) (hin : i < n) :
    ∃ (lam : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
      1 < lam ∧ T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        originShiftedPolygonMatrix C * (polygonPartialSum n i).map (Int.castRingHom ℝ) =
          lam • (T * originShiftedPolygonMatrix C) := by
  obtain ⟨lam, T, hlam0, hT, haeval⟩ :=
    exists_nonneg_smul_orthogonalGroup_aeval_planarRotationMatrix (partialSumPoly i)
      (2 * Real.pi / (n + 1))
  have hPB : originShiftedPolygonMatrix C * (polygonPartialSum n i).map (Int.castRingHom ℝ) =
      lam • (T * originShiftedPolygonMatrix C) := by
    rw [← aeval_polygonCompanion_partialSumPoly,
      originShiftedPolygonMatrix_mul_aeval_polygonCompanion hC, haeval, Matrix.smul_mul]
  refine ⟨lam, T, ?_, hT, hPB⟩
  let u : EuclideanSpace ℝ (Fin 2) := C ⟨1, by omega⟩ - C 0
  let w : EuclideanSpace ℝ (Fin 2) := C ⟨i, by omega⟩ - C 0
  have hcol : ∀ r : Fin 2, w r = lam * (T *ᵥ fun s ↦ u s) r := fun r ↦ by
    have h0 := mul_map_polygonPartialSum_apply_zero (originShiftedPolygonMatrix C)
      (by omega : 1 ≤ i) (by omega : i ≤ n) r
    rw [hPB] at h0
    have hisucc : (⟨i - 1, by omega⟩ : Fin n).succ = (⟨i, by omega⟩ : Fin (n + 1)) := by
      ext; simp; omega
    have h0succ : (⟨0, by omega⟩ : Fin n).succ = (⟨1, by omega⟩ : Fin (n + 1)) := by ext; simp
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, originShiftedPolygonMatrix_apply,
      hisucc, h0succ] at h0
    simpa [w, u, Matrix.mulVec, dotProduct] using h0.symm
  have hw_sq : ‖w‖ ^ 2 = (lam * ‖u‖) ^ 2 := by
    rw [euclideanSpace_fin_two_norm_sq w, hcol 0, hcol 1]
    calc
      (lam * (T *ᵥ fun s ↦ u s) 0) ^ 2 + (lam * (T *ᵥ fun s ↦ u s) 1) ^ 2 =
          lam ^ 2 * ((T *ᵥ fun s ↦ u s) 0 ^ 2 + (T *ᵥ fun s ↦ u s) 1 ^ 2) := by ring
      _ = lam ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by rw [orthogonalGroup_fin_two_mulVec_sq hT]
      _ = (lam * ‖u‖) ^ 2 := by rw [← euclideanSpace_fin_two_norm_sq u]; ring
  have hw_norm : ‖w‖ = lam * ‖u‖ :=
    (sq_eq_sq₀ (norm_nonneg w) (mul_nonneg hlam0 (norm_nonneg u))).mp hw_sq
  have hlt : ‖u‖ < ‖w‖ := norm_side_lt_norm_diagonal_of_isPosRegular hn hC hnd hi1 hin
  have hu_pos : 0 < ‖u‖ := by
    have hrot0 : finRotate (n + 1) 0 = (⟨1, by omega⟩ : Fin (n + 1)) := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt]; · simp
      · simp; omega
    exact norm_sub_pos_iff.mpr (by simpa [hrot0] using (hnd 0).symm)
  nlinarith

/-! ### Coprime proper-diagonal existence and regular-polygon unimodular similarity -/

private lemma coprime_of_mul_eq_add_one_left {i N a b : ℕ} (h : a * i = b * N + 1) :
    Nat.Coprime i N := by
  rw [Nat.Coprime]
  apply Nat.eq_one_of_dvd_one
  rw [← show a * i - b * N = 1 by omega]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left i N) a)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right i N) b)

private lemma coprime_of_mul_eq_add_one_right {i N a b : ℕ} (h : a * N = b * i + 1) :
    Nat.Coprime i N := (coprime_of_mul_eq_add_one_left h).symm

/-- For every integer $N \ge 5$ with $N \ne 6$, there exists a proper diagonal index
$1 < i < N - 1$ coprime to $N$. -/
theorem exists_coprime_strict_between {N : ℕ} (hN5 : 5 ≤ N) (hN6 : N ≠ 6) :
    ∃ i : ℕ, 1 < i ∧ i < N - 1 ∧ Nat.Coprime i N := by
  by_cases hodd : N % 2 = 1
  · exact ⟨2, by omega, by omega,
      coprime_of_mul_eq_add_one_right (a := 1) (b := N / 2) (by omega)⟩
  · by_cases hmod4 : N % 4 = 0
    · let m : ℕ := N / 4
      have hmN : N = 4 * m := by omega
      refine ⟨2 * m - 1, by omega, by omega,
        coprime_of_mul_eq_add_one_left (a := 2 * m - 1) (b := m - 1) ?_⟩
      let t : ℕ := m - 2
      rw [hmN, show 2 * m - 1 = 2 * t + 3 by omega, show m - 1 = t + 1 by omega,
        show m = t + 2 by omega]; ring
    · let m : ℕ := N / 4
      have hmN : N = 4 * m + 2 := by omega
      refine ⟨2 * m - 1, by omega, by omega, ?_⟩
      by_cases hm_even : m % 2 = 0
      · let k : ℕ := m / 2
        have hmk : m = 2 * k := by omega
        refine coprime_of_mul_eq_add_one_right (a := k) (b := 2 * k + 1) ?_
        let t : ℕ := k - 1
        rw [show 2 * m - 1 = 4 * t + 3 by omega, hmN, hmk, show k = t + 1 by omega]; ring
      · let k : ℕ := m / 2
        have hmk : m = 2 * k + 1 := by omega
        refine coprime_of_mul_eq_add_one_left (a := 2 * k + 1) (b := k) ?_
        rw [show 2 * m - 1 = 4 * k + 1 by omega, hmN, hmk]; ring

/-- For $N \in \{3, 4, 6\}$, there is no integer $i$ satisfying $1 < i < N - 1$ and
$\gcd(i, N) = 1$. -/
theorem not_exists_coprime_strict_between_of_mem_three_four_six {N : ℕ}
    (hN : N ∈ ({3, 4, 6} : Set ℕ)) :
    ¬∃ i : ℕ, 1 < i ∧ i < N - 1 ∧ Nat.Coprime i N := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hN
  rcases hN with rfl | rfl | rfl
  · rintro ⟨i, hi1, hi2, _⟩; omega
  · rintro ⟨i, hi1, hi2, hcop⟩
    have hi : i = 2 := by omega
    subst hi; exact absurd hcop (by decide)
  · rintro ⟨i, hi1, hi2, hcop⟩; interval_cases i <;> exact absurd hcop (by decide)

/-- Complete characterization for $N \ge 3$: a coprime proper-diagonal index $1 < i < N - 1$
exists if and only if $N \notin \{3, 4, 6\}$. -/
theorem exists_coprime_strict_between_iff {N : ℕ} (hN : 3 ≤ N) :
    (∃ i : ℕ, 1 < i ∧ i < N - 1 ∧ Nat.Coprime i N) ↔ N ∉ ({3, 4, 6} : Set ℕ) := by
  refine ⟨fun h hmem ↦ not_exists_coprime_strict_between_of_mem_three_four_six hmem h,
    fun hnot ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
  push Not at hnot
  exact exists_coprime_strict_between (by omega) hnot.2.2

/-- Combined unimodular similarity witness for any nondegenerate positively oriented regular
$(n + 1)$-gon with $4 \le n$ and $n + 1 \ne 6$. -/
theorem exists_unimodular_matrix_one_lt_smul_orthogonalGroup_of_isPosRegular
    {n : ℕ} (hn : 4 ≤ n) (hn6 : n + 1 ≠ 6)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)}
    (hC : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (lam : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
      |A.det| = 1 ∧ 1 < lam ∧ T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        originShiftedPolygonMatrix C * A.map (Int.castRingHom ℝ) =
          lam • (T * originShiftedPolygonMatrix C) := by
  obtain ⟨i, hi1, hin, hcop⟩ := exists_coprime_strict_between (by omega : 5 ≤ n + 1) hn6
  obtain ⟨lam, T, hlam, hT, hPB⟩ :=
    exists_one_lt_smul_orthogonalGroup_originShiftedPolygonMatrix_mul_partialSum hn hC hnd hi1
      (by omega)
  exact ⟨polygonPartialSum n i, lam, T,
    abs_det_polygonPartialSum_of_coprime (by omega) hcop, hlam, hT, hPB⟩

private lemma originShiftedPolygonMatrix_reverse {n : ℕ}
    (C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)) :
    originShiftedPolygonMatrix C.reverse =
      originShiftedPolygonMatrix C *
        ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id Fin.rev).map (Int.castRingHom ℝ) := by
  ext r j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · have hneg : (-j.succ : Fin (n + 1)) = j.rev.succ := by
      ext
      have hj := j.isLt
      rw [Fin.val_neg, ite_eq_right (Fin.succ_ne_zero j)]
      simp only [Fin.val_succ, Fin.val_rev]; omega
    have hone : (1 : Matrix (Fin n) (Fin n) ℤ) (id j.rev) j.rev = 1 := Matrix.one_apply_eq j.rev
    simp [Polygon.reverse_apply, hneg, hone]
  · exact fun _ _ hne ↦ by simp [hne]
  · exact fun hj ↦ absurd (Finset.mem_univ _) hj

private lemma hasNondegenerateEdges_reverse {P : Type*} {N : ℕ} {C : Polygon P N}
    (hnd : C.HasNondegenerateEdges) : C.reverse.HasNondegenerateEdges := fun i ↦ by
  simp only [Polygon.reverse_apply]
  have h := hnd (-finRotate N i)
  rwa [Fin.finRotate_neg_finRotate, ne_comm] at h

/-- Combined unimodular similarity witness for any nondegenerate regular $(n + 1)$-gon
(either orientation) with $4 \le n$ and $n + 1 \ne 6$. -/
theorem exists_unimodular_matrix_one_lt_smul_orthogonalGroup_of_isRegular
    {n : ℕ} (hn : 4 ≤ n) (hn6 : n + 1 ≠ 6)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (lam : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
      |A.det| = 1 ∧ 1 < lam ∧ T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        originShiftedPolygonMatrix C * A.map (Int.castRingHom ℝ) =
          lam • (T * originShiftedPolygonMatrix C) := by
  rw [Polygon.isRegular_iff] at hC
  rcases hC with hpos | hrev
  · exact exists_unimodular_matrix_one_lt_smul_orthogonalGroup_of_isPosRegular hn hn6 hpos hnd
  · obtain ⟨A, lam, T, hdetA, hlam, hT, hPA⟩ :=
      exists_unimodular_matrix_one_lt_smul_orthogonalGroup_of_isPosRegular hn hn6 hrev
        (hasNondegenerateEdges_reverse hnd)
    let Q : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id Fin.rev
    have hQ_sq : Q * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
      · simp [Q, Matrix.one_apply, Fin.rev_eq_iff]
      · intro k _ hne
        have hne' : i ≠ k.rev := fun h ↦ hne (by rw [h, Fin.rev_rev])
        simp [Q, Matrix.one_apply, hne']
      · exact fun hi ↦ absurd (Finset.mem_univ _) hi
    have habsQ : |Q.det| = 1 := int_abs_eq_one_of_mul_eq_one
      (by simpa [Matrix.det_mul] using congrArg Matrix.det hQ_sq)
    let Qℝ : Matrix (Fin n) (Fin n) ℝ := Q.map (Int.castRingHom ℝ)
    have hQℝ_sq : Qℝ * Qℝ = 1 := by
      have hmap : (Q * Q).map (Int.castRingHom ℝ) =
          (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ) :=
        congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.map (Int.castRingHom ℝ)) hQ_sq
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hmap
    refine ⟨Q * A * Q, lam, T,
      by rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, habsQ, hdetA, mul_one, one_mul],
      hlam, hT, ?_⟩
    rw [originShiftedPolygonMatrix_reverse] at hPA
    calc
      originShiftedPolygonMatrix C * (Q * A * Q).map (Int.castRingHom ℝ) =
          (originShiftedPolygonMatrix C * Qℝ * A.map (Int.castRingHom ℝ)) * Qℝ := by
        rw [Matrix.map_mul, Matrix.map_mul]; simp [Qℝ, Matrix.mul_assoc]
      _ = (lam • (T * (originShiftedPolygonMatrix C * Qℝ))) * Qℝ := by rw [hPA]
      _ = lam • (T * originShiftedPolygonMatrix C * (Qℝ * Qℝ)) := by
        simp [Matrix.smul_mul, Matrix.mul_assoc]
      _ = lam • (T * originShiftedPolygonMatrix C) := by rw [hQℝ_sq, Matrix.mul_one]

/-- Non-vacuity benchmark on the canonical unit regular pentagon `Polygon.regular 5 0 1 0`:
its edges are nondegenerate and `polygonPartialSum 4 2` stretches and rotates its origin-shifted
vertex matrix by a strictly enlarging factor `lam > 1`. -/
theorem regular_pentagon_partialSum_two_benchmark :
    (Polygon.regular 5 0 1 0).IsPosRegular EuclideanGeometry.stdPlaneOrientation ∧
      (Polygon.regular 5 0 1 0).HasNondegenerateEdges ∧
      |(polygonPartialSum 4 2).det| = 1 ∧
      ∃ (lam : ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
        1 < lam ∧ T ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
          originShiftedPolygonMatrix (Polygon.regular 5 0 1 0) *
              (polygonPartialSum 4 2).map (Int.castRingHom ℝ) =
            lam • (T * originShiftedPolygonMatrix (Polygon.regular 5 0 1 0)) := by
  have hpos : (Polygon.regular 5 0 1 0).IsPosRegular EuclideanGeometry.stdPlaneOrientation :=
    Polygon.isPosRegular_regular 5 0 zero_le_one 0
  have hnd : (Polygon.regular 5 0 1 0).HasNondegenerateEdges :=
    (Polygon.isStrictlyPosConvex_regular (n := 5) (by omega) 0 zero_lt_one
      0).isWeaklyPosConvex.hasNondegenerateEdges
  exact ⟨hpos, hnd, abs_det_polygonPartialSum_of_coprime (by omega) (by decide),
    exists_one_lt_smul_orthogonalGroup_originShiftedPolygonMatrix_mul_partialSum (by omega) hpos
      hnd (by omega) (by omega)⟩

end Papers.arxiv_2211_03870

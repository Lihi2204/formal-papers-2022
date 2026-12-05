module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v1),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2204_01434.AsymptoticsAndComparison

/-!
# Comparison with the Besselink et al. (2014) Error Bound and Spectral Analysis

Formalization of the Section V balanced-truncation comparison (Figure 5 ,
`paper.tex:580-601`) of Thomas Chaffey and Alberto Padoan,
*"Circuit Model Reduction with Scaled Relative Graphs"* (`arXiv:2204.01434v1`):

- Relative error bound `besselinkErrorBound` $(n - r) / (1 - \gamma)^2$, divergence to $+\infty$,
  tightness for small $n$ (`besselinkErrorBound_lt_latticeSecantGain_of_lt`), eventual strict
  superiority of $\lambda_n$ (`latticeSecantGain_lt_besselinkErrorBound_of_gt`,
  `eventually_latticeSecantGain_lt_besselinkErrorBound`), and concrete Figure 5 small- and
  large-$n$ witness (`besselink_small_n_and_large_n_witness`).
- Section V tridiagonal matrix `besselinkLaplacianMatrix`, symmetry/Hermitian properties,
  Gershgorin bounds, and Rayleigh/eigenvalue bound $|l| \le 4$.
- Spectral discrepancy proof: every eigenvalue of $A_{m+1} = \mathrm{besselinkLaplacianMatrix}\
  (m + 1)$ satisfies $l \le 1$, so `besselinkLaplacianMatrix_maxEigenvalue` cannot converge to $4$
  (`not_tendsto_besselinkLaplacianMatrix_maxEigenvalue_four`), while the largest eigenvalue of
  $-A_{m+1}$ converges to $4$ (`tendsto_negBesselinkLaplacianMatrix_maxEigenvalue`).

## Main declarations
- `besselinkErrorBound`, `tendsto_besselinkErrorBound_atTop`,
  `besselinkErrorBound_lt_latticeSecantGain_of_lt`,
  `latticeSecantGain_lt_besselinkErrorBound_of_gt`,
  `eventually_latticeSecantGain_lt_besselinkErrorBound`, `besselink_small_n_and_large_n_witness`
- `besselinkLaplacianMatrix`, `isSymm_besselinkLaplacianMatrix`,
  `abs_rayleighQuotient_besselinkLaplacianMatrix_le`, `abs_eigenvalue_besselinkLaplacianMatrix_le`
- `quadraticForm_besselinkLaplacianMatrix_eq`, `eigenvalue_besselinkLaplacianMatrix_le_one`,
  `besselinkLaplacianMatrix_maxEigenvalue`, `besselinkLaplacianMatrix_maxEigenvalue_le_one`,
  `not_tendsto_besselinkLaplacianMatrix_maxEigenvalue_four`,
  `negBesselinkLaplacianMatrix_maxEigenvalue`,
  `rayleighQuotient_negBesselinkLaplacianMatrix_altSign`,
  `tendsto_negBesselinkLaplacianMatrix_maxEigenvalue`
- `tendsto_besselinkErrorBound_spectral_atTop`,
  `eventually_latticeSecantGain_lt_besselinkErrorBound_spectral`,
  `besselink_spectral_small_n_and_large_n_witness`

## Source correspondence
- Section V (, lines 580–601 and Figure 5 ) of
  `arXiv:2204.01434v1`.

## Formalization notes
- Section V (`arXiv:2204.01434v1`, lines 586–598) prints
  $A_n = \mathrm{besselinkLaplacianMatrix}\ n$ ($-2$ on the first $n - 1$ diagonal entries, $0$ at
  $(n - 1, n - 1)$, $1$ on super- and sub-diagonals) and writes that its largest eigenvalue $l$
  converges to $4$. In fact every eigenvalue of $A_n$ satisfies $l \le 1$, while
  $l_{\max}(-A_n) \to 4$.
-/

@[expose] public section

namespace Papers.arxiv_2204_01434

open Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Besselink et al. (2014) Relative Error Bound -/

/-- Balanced-truncation relative error bound $(n - r) / (1 - \gamma)^2$ of Besselink et al.
(2014) for an $n$-stage ladder circuit truncated to order $r$ with $\gamma = l \lambda$. -/
noncomputable def besselinkErrorBound (γ : ℝ) (n r : ℕ) : ℝ := ((n : ℝ) - (r : ℝ)) / (1 - γ) ^ 2
/-- Definitional expansion of `besselinkErrorBound`. -/
theorem besselinkErrorBound_def (γ : ℝ) (n r : ℕ) :
    besselinkErrorBound γ n r = ((n : ℝ) - (r : ℝ)) / (1 - γ) ^ 2 := rfl
/-- When $n = r$, the Besselink error bound is $0$. -/
@[simp] theorem besselinkErrorBound_self (γ : ℝ) (r : ℕ) :
    besselinkErrorBound γ r r = 0 := by simp [besselinkErrorBound_def]
/-- For $r \le n$, `besselinkErrorBound γ n r` is nonnegative. -/
theorem besselinkErrorBound_nonneg (γ : ℝ) {n r : ℕ} (hrn : r ≤ n) :
    0 ≤ besselinkErrorBound γ n r := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hrn)) (sq_nonneg _)
/-- For $\gamma \ne 1$ and $r < n$, `besselinkErrorBound γ n r` is strictly positive. -/
theorem besselinkErrorBound_pos {γ : ℝ} (hγ : γ ≠ 1) {n r : ℕ} (hrn : r < n) :
    0 < besselinkErrorBound γ n r :=
  div_pos (sub_pos.mpr (Nat.cast_lt.mpr hrn)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ.symm))
/-- For $\gamma \ne 1$ and fixed $r \in \mathbb{N}$, `besselinkErrorBound γ n r` is strictly
increasing in $n$. -/
theorem strictMono_besselinkErrorBound {γ : ℝ} (hγ : γ ≠ 1) (r : ℕ) :
    StrictMono (fun n : ℕ ↦ besselinkErrorBound γ n r) := fun _ _ hmn ↦
  div_lt_div_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hmn) _)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ.symm))
/-- For fixed $r \in \mathbb{N}$ and $\gamma \ne 1$, `(n - r) / (1 - γ)^2` diverges to $+\infty$
as $n \to \infty$. -/
theorem tendsto_besselinkErrorBound_atTop {γ : ℝ} (hγ : γ ≠ 1) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ besselinkErrorBound γ n r) atTop atTop := by
  rw [show (fun n : ℕ ↦ besselinkErrorBound γ n r) =
      fun n : ℕ ↦ ((1 - γ) ^ 2)⁻¹ * ((n : ℝ) - (r : ℝ)) from
    funext fun n ↦ by rw [besselinkErrorBound_def, inv_mul_eq_div]]
  exact (tendsto_atTop_add_const_right atTop (-(r : ℝ)) tendsto_natCast_atTop_atTop).const_mul_atTop
    (inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ.symm)))
/-- Explicit crossover threshold: whenever $\lambda \ge 0$, $\gamma \ne 1$, and
$(r : \mathbb{R}) + (1 - \gamma)^2 < (n : \mathbb{R})$, the SRG bound is tighter. -/
theorem latticeSecantGain_lt_besselinkErrorBound_of_gt {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : γ ≠ 1)
    {n r : ℕ} (hn : (r : ℝ) + (1 - γ) ^ 2 < (n : ℝ)) :
    latticeSecantGain lam n < besselinkErrorBound γ n r :=
  (latticeSecantGain_le_one hlam n).trans_lt (by
    rw [besselinkErrorBound_def, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ.symm))]
    linarith)
/-- For every $\lambda \ge 0$, $\gamma \ne 1$, and $r \in \mathbb{N}$, the SRG error bound
$\lambda_n$ is eventually strictly tighter than the Besselink bound as $n \to \infty$. -/
theorem eventually_latticeSecantGain_lt_besselinkErrorBound {lam γ : ℝ} (hlam : 0 ≤ lam)
    (hγ : γ ≠ 1) (r : ℕ) :
    ∀ᶠ n in atTop, latticeSecantGain lam n < besselinkErrorBound γ n r := by
  filter_upwards [(tendsto_besselinkErrorBound_atTop hγ r).eventually_gt_atTop 1] with n hn
  exact (latticeSecantGain_le_one hlam n).trans_lt hn
/-- Small-$n$ tightness regime (`paper.tex:599`): whenever $\lambda \ge 0$, $\gamma \ne 1$, and
$(n : \mathbb{R}) - (r : \mathbb{R}) < (1 - \gamma)^2 \cdot \lambda_\infty(\lambda)$, the
Besselink error bound is strictly tighter than $\lambda_n$. -/
theorem besselinkErrorBound_lt_latticeSecantGain_of_lt {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : γ ≠ 1)
    {n r : ℕ} (hn : (n : ℝ) - (r : ℝ) < (1 - γ) ^ 2 * latticeAsymptoticGain lam) :
    besselinkErrorBound γ n r < latticeSecantGain lam n := by
  have hsq : 0 < (1 - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hγ.symm)
  have hlt : besselinkErrorBound γ n r < latticeAsymptoticGain lam := by
    rw [besselinkErrorBound_def, div_lt_iff₀ hsq]
    linarith
  exact hlt.trans_le (latticeAsymptoticGain_le_latticeSecantGain hlam n)
/-- Concrete Figure 5 (, `paper.tex:599`) small-$n$ tightness and large-$n$
divergence witness for $\lambda = 2$, $r = 3$, and $\gamma = 8$: `besselinkErrorBound 8 4 3` is
strictly smaller than `latticeSecantGain 2 4`, whereas at $n = 100$ the Besselink bound exceeds
`latticeSecantGain 2 100`. -/
theorem besselink_small_n_and_large_n_witness :
    besselinkErrorBound 8 4 3 < latticeSecantGain 2 4 ∧
      latticeSecantGain 2 100 < besselinkErrorBound 8 100 3 := by
  have hsqrt : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsmall : besselinkErrorBound 8 4 3 < latticeSecantGain 2 4 := by
    refine besselinkErrorBound_lt_latticeSecantGain_of_lt (by norm_num) (by norm_num) ?_
    rw [latticeAsymptoticGain_two]
    norm_num
    linarith
  have hlarge : latticeSecantGain 2 100 < besselinkErrorBound 8 100 3 :=
    latticeSecantGain_lt_besselinkErrorBound_of_gt (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hsmall, hlarge⟩

/-! ### Besselink Tridiagonal Matrix and Gershgorin Spectral Bounds -/

/-- The $n \times n$ tridiagonal matrix with $-2$ on the first $n - 1$ diagonal entries, $0$ at
$(n - 1, n - 1)$, and $1$ on the first super- and sub-diagonals. -/
def besselinkLaplacianMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
  if i = j then if i.val + 1 < n then -2 else 0
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
/-- Definitional expansion of `besselinkLaplacianMatrix`. -/
theorem besselinkLaplacianMatrix_def (n : ℕ) :
    besselinkLaplacianMatrix n = fun i j : Fin n ↦
      if i = j then if i.val + 1 < n then -2 else 0
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := rfl
/-- Evaluation of `besselinkLaplacianMatrix n` on the main diagonal for $i + 1 < n$. -/
theorem besselinkLaplacianMatrix_diag_of_lt {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    besselinkLaplacianMatrix n i i = -2 := by simp [besselinkLaplacianMatrix_def, hi]
/-- Evaluation of `besselinkLaplacianMatrix n` at the lower-right corner $i + 1 = n$. -/
theorem besselinkLaplacianMatrix_diag_last {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) :
    besselinkLaplacianMatrix n i i = 0 := by
  simp [besselinkLaplacianMatrix_def, show ¬ (i.val + 1 < n) by omega]
/-- Evaluation of `besselinkLaplacianMatrix n` on the super- and sub-diagonals. -/
theorem besselinkLaplacianMatrix_offDiag_adj {n : ℕ} {i j : Fin n}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    besselinkLaplacianMatrix n i j = 1 := by
  simp [besselinkLaplacianMatrix_def, show i ≠ j from fun h ↦ by subst h; omega, hadj]
/-- The tridiagonal matrix `besselinkLaplacianMatrix n` is symmetric. -/
theorem isSymm_besselinkLaplacianMatrix (n : ℕ) : (besselinkLaplacianMatrix n).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, besselinkLaplacianMatrix_def]
  rcases eq_or_ne j i with rfl | hij
  · rfl
  · simp [hij, hij.symm, or_comm]
/-- The tridiagonal matrix `besselinkLaplacianMatrix n` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_besselinkLaplacianMatrix (n : ℕ) : (besselinkLaplacianMatrix n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_besselinkLaplacianMatrix n)
/-- The negated tridiagonal matrix `-besselinkLaplacianMatrix n` is Hermitian over
$\mathbb{R}$. -/
theorem isHermitian_neg_besselinkLaplacianMatrix (n : ℕ) :
    (-besselinkLaplacianMatrix n).IsHermitian := (isHermitian_besselinkLaplacianMatrix n).neg

private lemma abs_besselinkLaplacianMatrix_le (n : ℕ) (i j : Fin n) :
    |besselinkLaplacianMatrix n i j| ≤
      (if j = i then (2 : ℝ) else 0) + (if i.val + 1 = j.val then (1 : ℝ) else 0) +
        (if j.val + 1 = i.val then (1 : ℝ) else 0) := by
  dsimp only [besselinkLaplacianMatrix]
  rcases eq_or_ne i j with rfl | hij
  · by_cases hlt : i.val + 1 < n <;> simp [hlt]
  · by_cases h1 : i.val + 1 = j.val
    · simp [hij, hij.symm, h1, show ¬ (j.val + 1 = i.val) by omega]
    · by_cases h3 : j.val + 1 = i.val <;> simp [hij, hij.symm, h1, h3]

private lemma sum_fin_ite_val_eq_le_one (n m : ℕ) :
    (∑ j : Fin n, if j.val = m then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hm : m < n
  · simp [show ∀ j : Fin n, (j.val = m) ↔ (j = ⟨m, hm⟩) from
      fun j ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩]
  · simp [show ∀ j : Fin n, j.val ≠ m from fun j hj ↦ hm (hj ▸ j.isLt)]

private lemma sum_fin_ite_val_add_one_eq_le_one (n m : ℕ) :
    (∑ j : Fin n, if j.val + 1 = m then (1 : ℝ) else 0) ≤ 1 := by
  rcases m with _ | k
  · simp
  · simp_rw [show ∀ j : Fin n, (j.val + 1 = k + 1) ↔ (j.val = k) from
      fun _ ↦ Nat.add_right_cancel_iff]
    exact sum_fin_ite_val_eq_le_one n k

/-- Gershgorin row-sum bound: the $\ell_1$ norm of every row of `besselinkLaplacianMatrix n` is
at most $4$. -/
theorem row_abs_sum_besselinkLaplacianMatrix_le (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, |besselinkLaplacianMatrix n i j|) ≤ 4 := by
  have heq : (∑ j : Fin n, if i.val + 1 = j.val then (1 : ℝ) else 0) =
      ∑ j : Fin n, if j.val = i.val + 1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [eq_comm]
  calc (∑ j : Fin n, |besselinkLaplacianMatrix n i j|)
      ≤ ∑ j : Fin n, ((if j = i then (2 : ℝ) else 0) + (if i.val + 1 = j.val then (1 : ℝ) else 0) +
          (if j.val + 1 = i.val then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun j _ ↦ abs_besselinkLaplacianMatrix_le n i j
    _ = 2 + (∑ j : Fin n, if j.val = i.val + 1 then (1 : ℝ) else 0) +
          (∑ j : Fin n, if j.val + 1 = i.val then (1 : ℝ) else 0) := by
        simp [Finset.sum_add_distrib, heq]
    _ ≤ 4 := by linarith [sum_fin_ite_val_eq_le_one n (i.val + 1),
        sum_fin_ite_val_add_one_eq_le_one n i.val]
/-- Gershgorin column-sum bound: the $\ell_1$ norm of every column of
`besselinkLaplacianMatrix n` is at most $4$. -/
theorem col_abs_sum_besselinkLaplacianMatrix_le (n : ℕ) (j : Fin n) :
    (∑ i : Fin n, |besselinkLaplacianMatrix n i j|) ≤ 4 := by
  simp_rw [show ∀ i : Fin n, besselinkLaplacianMatrix n i j = besselinkLaplacianMatrix n j i from
    fun i ↦ congrFun (congrFun (isSymm_besselinkLaplacianMatrix n) j) i]
  exact row_abs_sum_besselinkLaplacianMatrix_le n j
/-- Rayleigh quotient magnitude bound: $|\langle x, A_n x \rangle| \le 4 \|x\|_2^2$. -/
theorem abs_rayleighQuotient_besselinkLaplacianMatrix_le (n : ℕ) (x : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, x i * besselinkLaplacianMatrix n i j * x j| ≤
      4 * ∑ i : Fin n, x i ^ 2 := by
  have hterm : ∀ i j : Fin n, |x i * besselinkLaplacianMatrix n i j * x j| ≤
      (1 / 2 : ℝ) * (|besselinkLaplacianMatrix n i j| * x i ^ 2 +
        |besselinkLaplacianMatrix n i j| * x j ^ 2) := fun i j ↦ by
    rw [abs_mul, abs_mul]
    have h2 : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    nlinarith [abs_nonneg (besselinkLaplacianMatrix n i j)]
  have hsum1 : (∑ i : Fin n, ∑ j : Fin n, |besselinkLaplacianMatrix n i j| * x i ^ 2) ≤
      4 * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (row_abs_sum_besselinkLaplacianMatrix_le n i) (sq_nonneg _)
  have hsum2 : (∑ i : Fin n, ∑ j : Fin n, |besselinkLaplacianMatrix n i j| * x j ^ 2) ≤
      4 * ∑ j : Fin n, x j ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (col_abs_sum_besselinkLaplacianMatrix_le n j) (sq_nonneg _)
  calc |∑ i : Fin n, ∑ j : Fin n, x i * besselinkLaplacianMatrix n i j * x j|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |x i * besselinkLaplacianMatrix n i j * x j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (|besselinkLaplacianMatrix n i j| * x i ^ 2 +
          |besselinkLaplacianMatrix n i j| * x j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, |besselinkLaplacianMatrix n i j| * x i ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, |besselinkLaplacianMatrix n i j| * x j ^ 2)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 * ∑ i : Fin n, x i ^ 2 := by linarith

private lemma quadraticForm_eq_eigenvalue_mul_normSq {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {l : ℝ} {x : n → ℝ}
    (heig : ∀ i : n, (∑ j : n, A i j * x j) = l * x i) :
    (∑ i : n, ∑ j : n, x i * A i j * x j) = l * ∑ i : n, x i ^ 2 := by
  calc (∑ i : n, ∑ j : n, x i * A i j * x j)
      = ∑ i : n, x i * (∑ j : n, A i j * x j) := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = l * ∑ i : n, x i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [heig i]; ring

/-- Spectral bound for `besselinkLaplacianMatrix n`: every real eigenvalue $l$ associated with a
nonzero eigenvector satisfies $|l| \le 4$. -/
theorem abs_eigenvalue_besselinkLaplacianMatrix_le {n : ℕ} {l : ℝ} {x : Fin n → ℝ}
    (hx : ∃ i : Fin n, x i ≠ 0)
    (heig : ∀ i : Fin n, (∑ j : Fin n, besselinkLaplacianMatrix n i j * x j) = l * x i) :
    |l| ≤ 4 := by
  obtain ⟨i₀, hi₀⟩ := hx
  have hpos : 0 < ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hray := abs_rayleighQuotient_besselinkLaplacianMatrix_le n x
  rw [quadraticForm_eq_eigenvalue_mul_normSq heig, abs_mul, abs_of_pos hpos] at hray
  exact le_of_mul_le_mul_right hray hpos

/-! ### Spectral Upper Bound on $A_n$ and Convergence of `-A_n` to $4$ -/

private lemma besselinkLaplacianMatrix_term_decomp (m : ℕ) (x : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) : x i * besselinkLaplacianMatrix (m + 1) i j * x j =
      (if i = j then (if i.val + 1 < m + 1 then -2 * x i ^ 2 else 0) else 0) +
        (if i.val + 1 = j.val then x i * x j else 0) +
        (if j.val + 1 = i.val then x i * x j else 0) := by
  rw [besselinkLaplacianMatrix_def]; rcases eq_or_ne i j with rfl | hij
  · by_cases hlt : i.val + 1 < m + 1 <;> simp [hlt]; ring
  · by_cases h1 : i.val + 1 = j.val
    · simp [hij, h1, show ¬ (j.val + 1 = i.val) by omega]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, h1, h2]
/-- Exact quadratic-form identity for `besselinkLaplacianMatrix (m + 1)`:
$\langle x, A_{m+1} x \rangle = x_m^2 - x_0^2 - \sum_{k=0}^{m-1} (x_k - x_{k+1})^2$. -/
theorem quadraticForm_besselinkLaplacianMatrix_eq (m : ℕ) (x : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), x i * besselinkLaplacianMatrix (m + 1) i j * x j) =
      x (Fin.last m) ^ 2 - x 0 ^ 2 - ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 := by
  have hdiag : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i = j then
      (if i.val + 1 < m + 1 then -2 * x i ^ 2 else 0) else 0) =
      -2 * ∑ k : Fin m, x k.castSucc ^ 2 := by
    simp_rw [show ∀ i : Fin (m + 1), (∑ j : Fin (m + 1), if i = j then
      (if i.val + 1 < m + 1 then -2 * x i ^ 2 else 0) else 0) =
      if i.val + 1 < m + 1 then -2 * x i ^ 2 else 0 from fun _ ↦ by simp]
    rw [Fin.sum_univ_castSucc]; simp [← Finset.mul_sum]
  have hsuper : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i.val + 1 = j.val then x i * x j else 0) = ∑ k : Fin m, x k.castSucc * x k.succ := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero
      (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h; omega), add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [show ∀ j : Fin (m + 1),
      ((k : ℕ) + 1 = j.val) ↔ (j = k.succ) from fun j ↦ by simp [Fin.ext_iff, eq_comm]]
  have hsub : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if j.val + 1 = i.val then x i * x j else 0) = ∑ k : Fin m, x k.castSucc * x k.succ := by
    rw [Finset.sum_comm]; simp_rw [show ∀ j i : Fin (m + 1),
      (if j.val + 1 = i.val then x i * x j else 0) =
      if j.val + 1 = i.val then x j * x i else 0 from fun j i ↦ by split_ifs <;> ring]
    exact hsuper
  have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      x i * besselinkLaplacianMatrix (m + 1) i j * x j) =
      -2 * (∑ k : Fin m, x k.castSucc ^ 2) + 2 * (∑ k : Fin m, x k.castSucc * x k.succ) := by
    simp_rw [besselinkLaplacianMatrix_term_decomp, Finset.sum_add_distrib]
    rw [hdiag, hsuper, hsub]; ring
  have htele : (∑ k : Fin m, x k.castSucc ^ 2) + x (Fin.last m) ^ 2 =
      x 0 ^ 2 + ∑ k : Fin m, x k.succ ^ 2 := by
    rw [← Fin.sum_univ_castSucc (fun i ↦ x i ^ 2), Fin.sum_univ_succ (fun i ↦ x i ^ 2)]
  have hdiffsq : (∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2) = (∑ k : Fin m, x k.castSucc ^ 2) -
      2 * (∑ k : Fin m, x k.castSucc * x k.succ) + (∑ k : Fin m, x k.succ ^ 2) := by
    simp_rw [show ∀ k : Fin m, (x k.castSucc - x k.succ) ^ 2 =
      x k.castSucc ^ 2 + (-2 * (x k.castSucc * x k.succ)) + x k.succ ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  linarith
/-- Upper Rayleigh quotient bound: $\langle x, A_{m+1} x \rangle \le \|x\|_2^2$ for all
$x \in \mathbb{R}^{m+1}$. -/
theorem rayleighQuotient_besselinkLaplacianMatrix_le (m : ℕ) (x : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), x i * besselinkLaplacianMatrix (m + 1) i j * x j) ≤
      ∑ i : Fin (m + 1), x i ^ 2 := by
  rw [quadraticForm_besselinkLaplacianMatrix_eq]
  have hsum : 0 ≤ ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sq_nonneg (x 0),
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ (Fin.last m))]
/-- Every real eigenvalue $l$ of `besselinkLaplacianMatrix (m + 1)` satisfies $l \le 1$. -/
theorem eigenvalue_besselinkLaplacianMatrix_le_one {m : ℕ} {l : ℝ} {x : Fin (m + 1) → ℝ}
    (hx : ∃ i, x i ≠ 0)
    (heig : ∀ i, (∑ j, besselinkLaplacianMatrix (m + 1) i j * x j) = l * x i) : l ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := hx
  have hpos : 0 < ∑ i : Fin (m + 1), x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hle := rayleighQuotient_besselinkLaplacianMatrix_le m x
  rw [quadraticForm_eq_eigenvalue_mul_normSq heig] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hpos
/-- Largest real eigenvalue of `besselinkLaplacianMatrix (m + 1)`. -/
noncomputable def besselinkLaplacianMatrix_maxEigenvalue (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (isHermitian_besselinkLaplacianMatrix (m + 1)).eigenvalues
/-- Definitional expansion of `besselinkLaplacianMatrix_maxEigenvalue`. -/
theorem besselinkLaplacianMatrix_maxEigenvalue_def (m : ℕ) :
    besselinkLaplacianMatrix_maxEigenvalue m = Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_besselinkLaplacianMatrix (m + 1)).eigenvalues := rfl

private lemma exists_ne_zero_of_orthonormalBasis {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : n) :
    ∃ i : n, (hA.eigenvectorBasis k) i ≠ 0 := by
  by_contra hzero; push Not at hzero
  exact hA.eigenvectorBasis.orthonormal.ne_zero k (by ext i; exact hzero i)

/-- The largest eigenvalue of `besselinkLaplacianMatrix (m + 1)` is at most $1$ for every $m$. -/
theorem besselinkLaplacianMatrix_maxEigenvalue_le_one (m : ℕ) :
    besselinkLaplacianMatrix_maxEigenvalue m ≤ 1 := by
  rw [besselinkLaplacianMatrix_maxEigenvalue_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  let hA := isHermitian_besselinkLaplacianMatrix (m + 1)
  have heig : ∀ i, (∑ j, besselinkLaplacianMatrix (m + 1) i j * (hA.eigenvectorBasis k) j) =
      hA.eigenvalues k * (hA.eigenvectorBasis k) i := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using congrFun (hA.mulVec_eigenvectorBasis k) i
  exact eigenvalue_besselinkLaplacianMatrix_le_one (exists_ne_zero_of_orthonormalBasis hA k) heig
/-- The largest eigenvalue of `besselinkLaplacianMatrix (m + 1)` does not converge to $4$ as
$m \to \infty$, since it remains bounded above by $1$. -/
theorem not_tendsto_besselinkLaplacianMatrix_maxEigenvalue_four :
    ¬ Tendsto besselinkLaplacianMatrix_maxEigenvalue atTop (𝓝 4) := fun htend ↦ by
  have hle : (4 : ℝ) ≤ 1 :=
    le_of_tendsto htend (Eventually.of_forall besselinkLaplacianMatrix_maxEigenvalue_le_one)
  norm_num at hle
/-- Largest real eigenvalue of `-besselinkLaplacianMatrix (m + 1)` (corresponding to
$|l_{\min}| = l_{\max}(-A_{m+1})$). -/
noncomputable def negBesselinkLaplacianMatrix_maxEigenvalue (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (isHermitian_neg_besselinkLaplacianMatrix (m + 1)).eigenvalues
/-- Definitional expansion of `negBesselinkLaplacianMatrix_maxEigenvalue`. -/
theorem negBesselinkLaplacianMatrix_maxEigenvalue_def (m : ℕ) :
    negBesselinkLaplacianMatrix_maxEigenvalue m = Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_neg_besselinkLaplacianMatrix (m + 1)).eigenvalues := rfl
/-- Exact Rayleigh numerator of `-besselinkLaplacianMatrix (m + 1)` on the alternating-sign
vector $x_i = (-1)^i$: $\langle x, (-A_{m+1}) x \rangle = 4 m$. -/
theorem rayleighQuotient_negBesselinkLaplacianMatrix_altSign (m : ℕ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      ((-1 : ℝ) ^ i.val) * (-besselinkLaplacianMatrix (m + 1)) i j * ((-1 : ℝ) ^ j.val)) =
      4 * (m : ℝ) := by
  let x : Fin (m + 1) → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
  have hsq : ∀ i : Fin (m + 1), x i ^ 2 = 1 := fun i ↦ by
    dsimp [x]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hneg_sum : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      x i * (-besselinkLaplacianMatrix (m + 1)) i j * x j) = -(∑ i : Fin (m + 1),
      ∑ j : Fin (m + 1), x i * besselinkLaplacianMatrix (m + 1) i j * x j) := by
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  have hdiff : ∀ k : Fin m, (x k.castSucc - x k.succ) ^ 2 = 4 := fun k ↦ by
    rw [show x k.succ = -x k.castSucc from by dsimp [x]; simp [pow_succ],
      show (x k.castSucc - -x k.castSucc) ^ 2 = 4 * x k.castSucc ^ 2 by ring,
      hsq k.castSucc, mul_one]
  rw [hneg_sum, quadraticForm_besselinkLaplacianMatrix_eq, hsq (Fin.last m), hsq 0]
  simp_rw [hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-- General Rayleigh-quotient upper bound for a real Hermitian matrix via its spectral
orthonormal basis: $\langle x, A x \rangle \le \lambda_{\max}(A) \|x\|_2^2$. -/
private lemma rayleighQuotient_le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    (∑ i : n, ∑ j : n, x i * A i j * x j) ≤
      Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * ∑ i : n, x i ^ 2 := by
  let b := hA.eigenvectorBasis
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues
  have hlin_u : A.toEuclideanLin u = ∑ k : n, (⟪b k, u⟫_ℝ * hA.eigenvalues k) • b k := by
    calc A.toEuclideanLin u = A.toEuclideanLin (∑ k : n, ⟪b k, u⟫_ℝ • b k) := by rw [b.sum_repr' u]
      _ = ∑ k : n, (⟪b k, u⟫_ℝ * hA.eigenvalues k) • b k := by
          simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis k,
              WithLp.toLp_smul, WithLp.toLp_ofLp, smul_smul]
  have hinner_quad : ⟪u, A.toEuclideanLin u⟫_ℝ = ∑ i : n, ∑ j : n, x i * A i j * x j := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, Matrix.mulVec]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hspec : ⟪u, A.toEuclideanLin u⟫_ℝ = ∑ k : n, ⟪b k, u⟫_ℝ ^ 2 * hA.eigenvalues k := by
    rw [hlin_u, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, real_inner_comm u (b k)]; ring
  have hnorm_sq : (∑ i : n, x i ^ 2) = ∑ k : n, ⟪b k, u⟫_ℝ ^ 2 := by
    simpa [u] using (EuclideanSpace.real_norm_sq_eq u).symm.trans (b.sum_sq_inner_right u).symm
  calc (∑ i : n, ∑ j : n, x i * A i j * x j) = ⟪u, A.toEuclideanLin u⟫_ℝ := hinner_quad.symm
    _ = ∑ k : n, ⟪b k, u⟫_ℝ ^ 2 * hA.eigenvalues k := hspec
    _ ≤ ∑ k : n, ⟪b k, u⟫_ℝ ^ 2 * lmax := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' hA.eigenvalues (Finset.mem_univ k)) (sq_nonneg _)
    _ = lmax * ∑ i : n, x i ^ 2 := by rw [← Finset.sum_mul, mul_comm, ← hnorm_sq]
/-- Lower bound on the largest eigenvalue of `-besselinkLaplacianMatrix (m + 1)`:
$4 - 4 / (m + 1) \le l_{\max}(-A_{m+1})$. -/
theorem four_sub_four_div_le_negBesselinkLaplacianMatrix_maxEigenvalue (m : ℕ) :
    4 - 4 / ((m : ℝ) + 1) ≤ negBesselinkLaplacianMatrix_maxEigenvalue m := by
  let x : Fin (m + 1) → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
  have hnorm : (∑ i : Fin (m + 1), x i ^ 2) = (m : ℝ) + 1 := by
    simp_rw [show ∀ i : Fin (m + 1), x i ^ 2 = 1 from fun i ↦ by
      dsimp [x]; rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hray :=
    rayleighQuotient_le_maxEigenvalue (isHermitian_neg_besselinkLaplacianMatrix (m + 1)) x
  rw [rayleighQuotient_negBesselinkLaplacianMatrix_altSign, hnorm] at hray
  change 4 * (m : ℝ) ≤ negBesselinkLaplacianMatrix_maxEigenvalue m * ((m : ℝ) + 1) at hray
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [show 4 - 4 / ((m : ℝ) + 1) = (4 * (m : ℝ)) / ((m : ℝ) + 1) by
    field_simp [hm_pos.ne']; ring]
  exact (div_le_iff₀ hm_pos).mpr hray
/-- Upper bound on the largest eigenvalue of `-besselinkLaplacianMatrix (m + 1)` derived from
`abs_rayleighQuotient_besselinkLaplacianMatrix_le`: $l_{\max}(-A_{m+1}) \le 4$. -/
theorem negBesselinkLaplacianMatrix_maxEigenvalue_le_four (m : ℕ) :
    negBesselinkLaplacianMatrix_maxEigenvalue m ≤ 4 := by
  rw [negBesselinkLaplacianMatrix_maxEigenvalue_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  let hneg := isHermitian_neg_besselinkLaplacianMatrix (m + 1)
  let x : Fin (m + 1) → ℝ := ⇑(hneg.eigenvectorBasis k)
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_of_orthonormalBasis hneg k
  have hpos : 0 < ∑ i : Fin (m + 1), x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hquad : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      x i * besselinkLaplacianMatrix (m + 1) i j * x j) =
      -(hneg.eigenvalues k * ∑ i : Fin (m + 1), x i ^ 2) := by
    have hneg_eq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        x i * (-besselinkLaplacianMatrix (m + 1)) i j * x j) =
        hneg.eigenvalues k * ∑ i : Fin (m + 1), x i ^ 2 :=
      quadraticForm_eq_eigenvalue_mul_normSq fun i ↦ by
        simpa [x, Matrix.mulVec, dotProduct, smul_eq_mul] using
          congrFun (hneg.mulVec_eigenvectorBasis k) i
    simp_rw [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib] at hneg_eq; linarith
  have hray := abs_rayleighQuotient_besselinkLaplacianMatrix_le (m + 1) x
  rw [hquad, abs_neg, abs_mul, abs_of_pos hpos] at hray
  exact (abs_le.mp (le_of_mul_le_mul_right hray hpos)).2
/-- The largest eigenvalue of `-besselinkLaplacianMatrix (m + 1)` converges to $4$ as
$m \to \infty$. -/
theorem tendsto_negBesselinkLaplacianMatrix_maxEigenvalue :
    Tendsto negBesselinkLaplacianMatrix_maxEigenvalue atTop (𝓝 4) := by
  have hlow_lim : Tendsto (fun m : ℕ ↦ 4 - 4 / ((m : ℝ) + 1)) atTop (𝓝 4) := by
    simpa only [mul_one_div, mul_zero, sub_zero] using tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
    four_sub_four_div_le_negBesselinkLaplacianMatrix_maxEigenvalue
    negBesselinkLaplacianMatrix_maxEigenvalue_le_four

/-- Divergence of the spectral Besselink error bound to $+\infty$ when $\gamma_m =
l_{\max}(-A_{m+1}) \lambda$ and $4 \lambda \ne 1$. -/
theorem tendsto_besselinkErrorBound_spectral_atTop {lam : ℝ} (hlam_ne : 4 * lam ≠ 1) (r : ℕ) :
    Tendsto (fun m : ℕ ↦ besselinkErrorBound (negBesselinkLaplacianMatrix_maxEigenvalue m * lam)
      (m + 1) r) atTop atTop := by
  have hfun : (fun m : ℕ ↦
      besselinkErrorBound (negBesselinkLaplacianMatrix_maxEigenvalue m * lam) (m + 1) r) =
      fun m : ℕ ↦ ((1 - negBesselinkLaplacianMatrix_maxEigenvalue m * lam) ^ 2)⁻¹ *
        (((m + 1 : ℕ) : ℝ) - (r : ℝ)) :=
    funext fun m ↦ by rw [besselinkErrorBound_def, inv_mul_eq_div]
  rw [hfun]
  have hne : (1 - 4 * lam) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hlam_ne.symm)
  have hinv : Tendsto
      (fun m : ℕ ↦ ((1 - negBesselinkLaplacianMatrix_maxEigenvalue m * lam) ^ 2)⁻¹)
      atTop (𝓝 (((1 - 4 * lam) ^ 2)⁻¹)) :=
    ((tendsto_const_nhds.sub
      (tendsto_negBesselinkLaplacianMatrix_maxEigenvalue.mul_const lam)).pow 2).inv₀ hne
  have hpos : 0 < ((1 - 4 * lam) ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hlam_ne.symm))
  have hlin : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) - (r : ℝ))) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-(r : ℝ))
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr
      fun m ↦ (sub_eq_add_neg ((m + 1 : ℕ) : ℝ) (r : ℝ)).symm
  exact hinv.pos_mul_atTop hpos hlin

/-- For every $\lambda \ge 0$ with $4 \lambda \ne 1$ and $r \in \mathbb{N}$, the lattice secant
gain $\lambda_{m+1}$ is eventually strictly smaller than the spectral Besselink error bound with
$\gamma_m = l_{\max}(-A_{m+1}) \lambda$. -/
theorem eventually_latticeSecantGain_lt_besselinkErrorBound_spectral {lam : ℝ} (hlam : 0 ≤ lam)
    (hlam_ne : 4 * lam ≠ 1) (r : ℕ) :
    ∀ᶠ m in atTop, latticeSecantGain lam (m + 1) <
      besselinkErrorBound (negBesselinkLaplacianMatrix_maxEigenvalue m * lam) (m + 1) r := by
  filter_upwards [(tendsto_besselinkErrorBound_spectral_atTop hlam_ne r).eventually_gt_atTop 1]
    with m hm
  exact (latticeSecantGain_le_one hlam (m + 1)).trans_lt hm

/-- Concrete small-$n$ tightness ($m = 3$, $n = 4$) and large-$n$ divergence ($m = 99$, $n = 100$)
witness for the spectral Besselink error bound with $\lambda = 2$, $r = 3$, and
$\gamma_m = 2 l_{\max}(-A_{m+1})$. -/
theorem besselink_spectral_small_n_and_large_n_witness :
    besselinkErrorBound (negBesselinkLaplacianMatrix_maxEigenvalue 3 * 2) 4 3 <
      latticeSecantGain 2 4 ∧
      latticeSecantGain 2 100 <
        besselinkErrorBound (negBesselinkLaplacianMatrix_maxEigenvalue 99 * 2) 100 3 := by
  have hl3 : (3 : ℝ) ≤ negBesselinkLaplacianMatrix_maxEigenvalue 3 := by
    have h := four_sub_four_div_le_negBesselinkLaplacianMatrix_maxEigenvalue 3
    norm_num at h
    exact h
  have hγ3_ne : negBesselinkLaplacianMatrix_maxEigenvalue 3 * 2 ≠ 1 := by linarith
  have hsq3 : (25 : ℝ) ≤ (1 - negBesselinkLaplacianMatrix_maxEigenvalue 3 * 2) ^ 2 := by
    nlinarith
  have hsqrt : (26 / 25 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hasymp : (1 / 25 : ℝ) < latticeAsymptoticGain 2 := by
    rw [latticeAsymptoticGain_two]
    linarith
  have hsmall :
      besselinkErrorBound (negBesselinkLaplacianMatrix_maxEigenvalue 3 * 2) 4 3 <
        latticeSecantGain 2 4 := by
    refine besselinkErrorBound_lt_latticeSecantGain_of_lt (by norm_num) hγ3_ne ?_
    norm_num
    nlinarith
  have hl99_lo : (99 / 25 : ℝ) ≤ negBesselinkLaplacianMatrix_maxEigenvalue 99 := by
    have h := four_sub_four_div_le_negBesselinkLaplacianMatrix_maxEigenvalue 99
    norm_num at h
    exact h
  have hl99_hi : negBesselinkLaplacianMatrix_maxEigenvalue 99 ≤ 4 :=
    negBesselinkLaplacianMatrix_maxEigenvalue_le_four 99
  have hγ99_ne : negBesselinkLaplacianMatrix_maxEigenvalue 99 * 2 ≠ 1 := by linarith
  have hsq99 : (1 - negBesselinkLaplacianMatrix_maxEigenvalue 99 * 2) ^ 2 ≤ 49 := by
    nlinarith
  have hlarge :
      latticeSecantGain 2 100 <
        besselinkErrorBound (negBesselinkLaplacianMatrix_maxEigenvalue 99 * 2) 100 3 := by
    refine latticeSecantGain_lt_besselinkErrorBound_of_gt (by norm_num) hγ99_ne ?_
    norm_num
    linarith
  exact ⟨hsmall, hlarge⟩

end Papers.arxiv_2204_01434

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Merlini, Clément Henry, Davide
   Consoli, Lyes Rahmouni, Alexandre Dély, Francesco P. Andriulli, "Laplacian Filtered Loop-Star
   Decompositions and Quasi-Helmholtz Laplacian Filters: Definitions, Analysis, and Efficient
   Algorithms", arXiv:2211.07704 (v1), https://arxiv.org/abs/2211.07704v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Papers.arxiv_2211_07704.FilteredLoopStar

/-!
# Efficient Filtering Algorithms

This file formalizes Section V of Merlini–Henry–Consoli–
Rahmouni–Dély–Andriulli (`arXiv:2211.07704v1`):

1. **Scalar and matrix Butterworth filters** (`butterworthScalar`, `butterworthMatrix`): scalar
filter $f_{m, x_c}(x) = (1 + (x/x_c)^m)^{-1}$, spectral
   matrix filter $f_{m, x_c}(A) = (I + (A / x_c)^m)^{-1}$ acting eigenvalue-wise on symmetric
   positive semidefinite matrices $A = V \mathrm{diag}(\lambda) V^\top$, pointwise convergence of
   $f_{m, x_c}(\lambda_i)$ to $1$ for $\lambda_i < x_c$ and $0$ for $\lambda_i > x_c$, and the
   repaired Butterworth spectral limit theorem: when $x_c > 0$ separates the trailing $n$
   eigenvalues of $X^\top X$ from the remaining $N_x - n$ eigenvalues,
   $(X^\top X) f_{m, x_c}(X^\top X) \to (X^\top X)_n$ entrywise as $m \to \infty$.
2. **Factorized roots-of-unity Butterworth product** (`butterworthRoot`,
   `butterworthMatrixComplex_gram_eq_prod_inv`, `tendsto_butterworthFactorized_gram`): exact
   complex factorization
   $\prod_{k=1}^m (z - \exp((2k + 1) i \pi / m))^{-1} = (z^m + 1)^{-1}$ for every $m \ge 1$,
   unconditional complex Gram matrix factorization
   $\prod_{k=1}^m ((X^\top X) / x_c - e^{(2k+1) i \pi / m} I)^{-1} = f_{m, x_c}(X^\top X)$ for all
   $x_c > 0$, and entrywise convergence of the factorized product to $(X^\top X)_n$ across a
   spectral gap (with repaired phase denominator $m$ vs. the source typo $N$, plus compiling
   counterexamples on `tetrahedronMesh` and $1 \times 1$ matrices).
3. **Chebyshev matrix polynomial filters** (`chebyshevMatrixTerm`, `chebyshevMatrixFilter`):
matrix evaluation $T_k(A / x_c)$ of the Chebyshev
   polynomials of the first kind (`Polynomial.Chebyshev.T ℝ k`) satisfying the exact three-term
   matrix recurrence $T_0(M) = I$, $T_1(M) = M$, $T_{k+2}(M) = 2 M T_{k+1}(M) - T_k(M)$, plus
   eigenvalue-wise spectral reduction $T_k(V \mathrm{diag}(\lambda) V^\top) =
   V \mathrm{diag}(T_k(\lambda)) V^\top$.

## Main declarations

- `Papers.arxiv_2211_07704.butterworthScalar`,
  `Papers.arxiv_2211_07704.butterworthMatrix`,
  `Papers.arxiv_2211_07704.tendsto_butterworthMatrix_gram`,
  `Papers.arxiv_2211_07704.source_limit_proj_false_octahedronMesh`.
- `Papers.arxiv_2211_07704.butterworthRoot`,
  `Papers.arxiv_2211_07704.prod_sub_butterworthRoot`,
  `Papers.arxiv_2211_07704.butterworthMatrixComplex_eq_prod_inv`,
  `Papers.arxiv_2211_07704.butterworthMatrixComplex_gram_eq_prod_inv`,
  `Papers.arxiv_2211_07704.tendsto_butterworthFactorized_gram`,
  `Papers.arxiv_2211_07704.source_factorized_butterworth_false_tetrahedronMesh`,
  `Papers.arxiv_2211_07704.source_factorized_butterworth_false_when_N_ne_m`.
- `Papers.arxiv_2211_07704.chebyshevMatrixTerm`,
  `Papers.arxiv_2211_07704.chebyshevMatrixTerm_add_two`,
  `Papers.arxiv_2211_07704.chebyshevMatrixFilter`,
  `Papers.arxiv_2211_07704.chebyshevMatrixFilter_gram_eq_spectral`.

## Source correspondence

- `\label{sec:filtering_algos}`, Section V.B (`LapFiltersTAP.tex`, lines 1009–1033):
  `butterworthScalar`, `butterworthMatrix`, `tendsto_butterworthMatrix_gram`,
  `butterworthMatrixComplex_eq_prod_inv`, `butterworthMatrixComplex_gram_eq_prod_inv`,
  `tendsto_butterworthFactorized_gram`.
- `\label{sec:filtering_algos}`, Section V.C (`LapFiltersTAP.tex`, lines 1035–1063):
  `chebyshevMatrixTerm`, `chebyshevMatrixFilter`, `chebyshevMatrixFilter_gram_eq_spectral`.

## Formalization Notes

1. **`LapFiltersTAP.tex`, Section V.B, `\label{eq:limit_proj}` (line 1023)**: setting the
   Butterworth cutoff directly equal to a positive eigenvalue $x_c = \sigma_n(\Sigma^\top \Sigma)$
   evaluates $f_{m, x_c}(x_c) = 1/2$ for all $m \ge 1$ on the $x_c$-eigenspace instead of $1$ or
   $0$ (`source_limit_proj_false_octahedronMesh`); moreover, under nonincreasing singular-value
   order, retaining the trailing $n$ smallest eigenvalues requires a cutoff
   $x_c > 0$ strictly separating $\lambda_{N_x - n - 1} > x_c > \lambda_{N_x - n}$ (0-based).
   `tendsto_butterworthMatrix_gram` proves the sharp entrywise limit for any such separating cutoff.
2. **`LapFiltersTAP.tex`, Section V.B, `\label{eq:factorized_butterworth}` (line 1028)**: the
   root-of-unity phase exponent writes $e^{(2k+1) i \pi / N}$ (dividing by the RWG edge count $N$)
   instead of $e^{(2k+1) i \pi / m}$ (dividing by the Butterworth order $m$). On
   `tetrahedronMesh` ($N = 6$), the $/ N$ product fails already at $m = 1$ for every $x_c > 0$
   (`source_factorized_butterworth_false_tetrahedronMesh`), whereas the repaired $/ m$ product holds
   for every $m \ge 1$ and converges to $(X^\top X)_n$ (`butterworthMatrixComplex_gram_eq_prod_inv`,
   `tendsto_butterworthFactorized_gram`).
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2211_07704

/-! ### 1. Scalar and matrix Butterworth filters -/

section Butterworth

/-- Scalar (squared) Butterworth filter of order `m` and cutoff `x_c > 0`:
`f_{m, x_c}(x) = (1 + (x / x_c) ^ m)⁻¹`. -/
noncomputable def butterworthScalar (m : ℕ) (x_c x : ℝ) : ℝ :=
  (1 + (x / x_c) ^ m)⁻¹

theorem butterworthScalar_def (m : ℕ) (x_c x : ℝ) :
    butterworthScalar m x_c x = (1 + (x / x_c) ^ m)⁻¹ := by rfl

/-- Boundedness `0 ≤ butterworthScalar m x_c x ≤ 1` for `0 ≤ x` and `0 < x_c`. -/
theorem butterworthScalar_nonneg {m : ℕ} {x_c x : ℝ} (hxc : 0 < x_c) (hx : 0 ≤ x) :
    0 ≤ butterworthScalar m x_c x := by
  rw [butterworthScalar_def]
  positivity

theorem butterworthScalar_le_one {m : ℕ} {x_c x : ℝ} (hxc : 0 < x_c) (hx : 0 ≤ x) :
    butterworthScalar m x_c x ≤ 1 := by
  rw [butterworthScalar_def]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (pow_nonneg (div_nonneg hx hxc.le) m))

/-- At `x = x_c` (for `x_c ≠ 0`), `butterworthScalar m x_c x_c = 2⁻¹` for every `m : ℕ`. -/
theorem butterworthScalar_self (m : ℕ) {x_c : ℝ} (hxc : x_c ≠ 0) :
    butterworthScalar m x_c x_c = (2 : ℝ)⁻¹ := by
  rw [butterworthScalar_def, div_self hxc, one_pow]; norm_num

/-- Limit `f_{m, x_c}(x) → 1` as `m → ∞` whenever `0 ≤ x < x_c`. -/
theorem tendsto_butterworthScalar_of_lt {x_c x : ℝ} (hx0 : 0 ≤ x) (hxlt : x < x_c) :
    Filter.Tendsto (fun m ↦ butterworthScalar m x_c x) Filter.atTop (nhds 1) := by
  have hxc : 0 < x_c := lt_of_le_of_lt hx0 hxlt
  have hratio0 : 0 ≤ x / x_c := div_nonneg hx0 hxc.le
  have hratio1 : x / x_c < 1 := (div_lt_one hxc).mpr hxlt
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (x / x_c) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1
  have hden : Filter.Tendsto (fun m : ℕ ↦ 1 + (x / x_c) ^ m) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hpow
  simpa only [butterworthScalar_def, inv_one] using hden.inv₀ one_ne_zero

/-- Limit `f_{m, x_c}(x) → 0` as `m → ∞` whenever `0 < x_c < x`. -/
theorem tendsto_butterworthScalar_of_gt {x_c x : ℝ} (hxc : 0 < x_c) (hxgt : x_c < x) :
    Filter.Tendsto (fun m ↦ butterworthScalar m x_c x) Filter.atTop (nhds 0) := by
  have hratio1 : 1 < x / x_c := (one_lt_div hxc).mpr hxgt
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (x / x_c) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio1
  have hden : Filter.Tendsto (fun m : ℕ ↦ 1 + (x / x_c) ^ m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop 1 hpow
  exact tendsto_inv_atTop_zero.comp hden

/-- Matrix Butterworth filter `f_{m, x_c}(A) := (1 + ((1 / x_c) • A) ^ m)⁻¹` for a square real
matrix `A` and cutoff `x_c > 0`. -/
noncomputable def butterworthMatrix {k : ℕ} (m : ℕ) (x_c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (1 + (x_c⁻¹ • A) ^ m)⁻¹

theorem butterworthMatrix_def {k : ℕ} (m : ℕ) (x_c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    butterworthMatrix m x_c A = (1 + (x_c⁻¹ • A) ^ m)⁻¹ := by rfl

private lemma orthogonal_diag_pow {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1) (d : Fin k → ℝ) (m : ℕ) :
    (V * Matrix.diagonal d * Vᵀ) ^ m = V * Matrix.diagonal (fun i ↦ d i ^ m) * Vᵀ := by
  induction m with
  | zero =>
    rw [pow_zero]
    have hdiag : (fun i : Fin k ↦ d i ^ 0) = fun _ ↦ 1 := by funext i; exact pow_zero _
    rw [hdiag, Matrix.diagonal_one, Matrix.mul_one, hVVt]
  | succ m ih =>
    rw [pow_succ, ih]
    calc (V * Matrix.diagonal (fun i ↦ d i ^ m) * Vᵀ) * (V * Matrix.diagonal d * Vᵀ)
        = V * Matrix.diagonal (fun i ↦ d i ^ m) * (Vᵀ * V) * Matrix.diagonal d * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i ↦ d i ^ m) * Matrix.diagonal d) * Vᵀ := by
            rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ d i ^ (m + 1)) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg (fun f ↦ V * Matrix.diagonal f * Vᵀ) (funext fun i ↦ (pow_succ _ _).symm)

private lemma orthogonal_diag_inv {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    (V * Matrix.diagonal d * Vᵀ)⁻¹ = V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ := by
  apply Matrix.inv_eq_right_inv
  calc (V * Matrix.diagonal d * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ)
      = V * Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Vᵀ := by
          rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun _ ↦ 1) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          exact congrArg (fun f ↦ V * Matrix.diagonal f * Vᵀ)
            (funext fun i ↦ mul_inv_cancel₀ (hd i))
    _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]

private lemma smul_conj_diag {k : ℕ} (c : ℝ) (V : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ) :
    c • (V * Matrix.diagonal d * Vᵀ) = V * Matrix.diagonal (fun i ↦ c * d i) * Vᵀ := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

private lemma inv_smul_spectral_gram {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) (x_c : ℝ) :
    x_c⁻¹ • (gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) *
        (gramEigenUnitary X)ᵀ) =
      gramEigenUnitary X * Matrix.diagonal (fun i ↦ gramEigenvalues X i / x_c) *
        (gramEigenUnitary X)ᵀ := by
  rw [smul_conj_diag]
  exact congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
    (funext fun i ↦ (div_eq_inv_mul (gramEigenvalues X i) x_c).symm)

/-- Spectral form of `butterworthMatrix` on `Xᵀ * X`: for any `x_c > 0`, `m : ℕ`,
`butterworthMatrix m x_c (Xᵀ * X) = V_X * diag (f_{m, x_c}(gramEigenvalues X i)) * V_Xᵀ`. -/
theorem butterworthMatrix_gram_eq_spectral {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (m : ℕ) {x_c : ℝ} (hxc : 0 < x_c) :
    butterworthMatrix m x_c (Xᵀ * X) =
      gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues X i)) *
        (gramEigenUnitary X)ᵀ := by
  rw [butterworthMatrix_def, gram_eq_spectral X]
  have hVtV := gramEigenUnitary_transpose_mul_self X
  have hVVt := gramEigenUnitary_mul_transpose_self X
  rw [inv_smul_spectral_gram, orthogonal_diag_pow hVtV hVVt]
  have hadd : (1 : Matrix (Fin N_x) (Fin N_x) ℝ) +
      gramEigenUnitary X * Matrix.diagonal (fun i ↦ (gramEigenvalues X i / x_c) ^ m) *
        (gramEigenUnitary X)ᵀ =
      gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ 1 + (gramEigenvalues X i / x_c) ^ m) *
        (gramEigenUnitary X)ᵀ := by
    have hone : (1 : Matrix (Fin N_x) (Fin N_x) ℝ) =
        gramEigenUnitary X * Matrix.diagonal (fun _ ↦ 1) * (gramEigenUnitary X)ᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
    conv_lhs => rw [hone]
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  rw [hadd]
  refine orthogonal_diag_inv hVtV hVVt fun i ↦ ?_
  have hnonneg : 0 ≤ (gramEigenvalues X i / x_c) ^ m :=
    pow_nonneg (div_nonneg (gramEigenvalues_nonneg X i) hxc.le) m
  linarith

/-- Entrywise convergence of the matrix Butterworth filter on `Xᵀ * X` to the SVD-truncated
filtered Gram matrix `filteredGram X n`, when `x_c > 0` separates the trailing `n` eigenvalues
`i.val ≥ N_x - n` (strictly `< x_c`)
from the leading `N_x - n` eigenvalues `i.val < N_x - n` (strictly `> x_c`). -/
theorem tendsto_butterworthMatrix_gram {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ)
    {x_c : ℝ} (hxc : 0 < x_c)
    (hbelow : ∀ i : Fin N_x, N_x - n ≤ (i : ℕ) → gramEigenvalues X i < x_c)
    (habove : ∀ i : Fin N_x, (i : ℕ) < N_x - n → x_c < gramEigenvalues X i) :
    ∀ a b : Fin N_x, Filter.Tendsto
      (fun m ↦ ((Xᵀ * X) * butterworthMatrix m x_c (Xᵀ * X)) a b)
      Filter.atTop (nhds (filteredGram X n a b)) := by
  intro a b
  have hprod : ∀ m : ℕ, ((Xᵀ * X) * butterworthMatrix m x_c (Xᵀ * X)) =
      gramEigenUnitary X * Matrix.diagonal (fun i ↦
        gramEigenvalues X i * butterworthScalar m x_c (gramEigenvalues X i)) *
        (gramEigenUnitary X)ᵀ := fun m ↦ by
    rw [butterworthMatrix_gram_eq_spectral X m hxc, gram_eq_spectral X]
    calc (gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) * (gramEigenUnitary X)ᵀ) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues X i)) *
            (gramEigenUnitary X)ᵀ)
        = gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) *
            ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
            Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues X i)) *
            (gramEigenUnitary X)ᵀ := by simp only [Matrix.mul_assoc]
      _ = gramEigenUnitary X *
            (Matrix.diagonal (gramEigenvalues X) *
              Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues X i))) *
            (gramEigenUnitary X)ᵀ := by
            rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = gramEigenUnitary X *
            Matrix.diagonal (fun i ↦
              gramEigenvalues X i * butterworthScalar m x_c (gramEigenvalues X i)) *
            (gramEigenUnitary X)ᵀ := by rw [Matrix.diagonal_mul_diagonal]
  have hspec_lim : ∀ i : Fin N_x, Filter.Tendsto
      (fun m ↦ gramEigenvalues X i * butterworthScalar m x_c (gramEigenvalues X i))
      Filter.atTop (nhds (filteredSingularDiag X n i ^ 2)) := fun i ↦ by
    rw [filteredSingularDiag_sq]
    by_cases h : N_x - n ≤ (i : ℕ)
    · rw [ite_eq_left h]
      simpa only [mul_one] using
        tendsto_const_nhds.mul
          (tendsto_butterworthScalar_of_lt (gramEigenvalues_nonneg X i) (hbelow i h))
    · rw [ite_eq_right h]
      simpa only [mul_zero] using
        tendsto_const_nhds.mul
          (tendsto_butterworthScalar_of_gt hxc (habove i (lt_of_not_ge h)))
  have hsum_eq : ∀ m : ℕ, ((Xᵀ * X) * butterworthMatrix m x_c (Xᵀ * X)) a b =
      ∑ i : Fin N_x, gramEigenUnitary X a i *
        (gramEigenvalues X i * butterworthScalar m x_c (gramEigenvalues X i)) *
        gramEigenUnitary X b i := fun m ↦ by
    rw [hprod m, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Matrix.diagonal_apply_eq]
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hrhs_eq : filteredGram X n a b =
      ∑ i : Fin N_x, gramEigenUnitary X a i * (filteredSingularDiag X n i ^ 2) *
        gramEigenUnitary X b i := by
    rw [filteredGram_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Matrix.diagonal_apply_eq]
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  simp_rw [hsum_eq, hrhs_eq]
  have hsum_tendsto : ∀ s : Finset (Fin N_x), Filter.Tendsto
      (fun m ↦ ∑ i ∈ s, gramEigenUnitary X a i *
        (gramEigenvalues X i * butterworthScalar m x_c (gramEigenvalues X i)) *
        gramEigenUnitary X b i)
      Filter.atTop
      (nhds (∑ i ∈ s, gramEigenUnitary X a i * (filteredSingularDiag X n i ^ 2) *
        gramEigenUnitary X b i)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact ((tendsto_const_nhds.mul (hspec_lim i)).mul tendsto_const_nhds).add ih
  exact hsum_tendsto Finset.univ

/-- Counterexample on the genuine 3D mesh `octahedronMesh` (`\label{eq:limit_proj}`, line 1023):
setting the Butterworth cutoff directly equal to the positive eigenvalue
`x_c = gramEigenvalues octahedronMesh.starMatrix 3` (`= 4`) evaluates `f_{m, 4}(4) = 1/2` on the
3-dimensional `λ = 4` eigenspace, so `trace((Σᵀ * Σ) * f_{m, x_c}(Σᵀ * Σ)) → 12`, whereas
`trace(filteredGram Σ k) ∈ {0, 2, 4, 6, 10, 14, 18, 24}` for every `k : ℕ`. Thus entrywise
convergence to `filteredGram Σ k` fails for every truncation index `k : ℕ`. -/
theorem source_limit_proj_false_octahedronMesh (k : ℕ) :
    let Smat := octahedronMesh.starMatrix
    let x_c := gramEigenvalues Smat 3
    ¬ ∀ a b : Fin 8, Filter.Tendsto
      (fun m ↦ ((Smatᵀ * Smat) * butterworthMatrix m x_c (Smatᵀ * Smat)) a b)
      Filter.atTop (nhds (filteredGram Smat k a b)) := by
  intro Smat x_c hall
  have heig : gramEigenvalues Smat = ![6, 4, 4, 4, 2, 2, 2, 0] :=
    gramEigenvalues_octahedronMesh_starMatrix
  have hxc_val : x_c = 4 := by
    change gramEigenvalues Smat 3 = 4
    rw [heig]; rfl
  have hxc_pos : 0 < x_c := by rw [hxc_val]; norm_num
  have htr_lim1 : Filter.Tendsto
      (fun m ↦ Matrix.trace ((Smatᵀ * Smat) * butterworthMatrix m x_c (Smatᵀ * Smat)))
      Filter.atTop (nhds (Matrix.trace (filteredGram Smat k))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_eight]
    exact (((((((hall 0 0).add (hall 1 1)).add (hall 2 2)).add (hall 3 3)).add (hall 4 4)).add
      (hall 5 5)).add (hall 6 6)).add (hall 7 7)
  have htr_m : ∀ m : ℕ,
      Matrix.trace ((Smatᵀ * Smat) * butterworthMatrix m x_c (Smatᵀ * Smat)) =
        6 * butterworthScalar m 4 6 + 6 + 6 * butterworthScalar m 4 2 := fun m ↦ by
    have hprod : (Smatᵀ * Smat) * butterworthMatrix m x_c (Smatᵀ * Smat) =
        gramEigenUnitary Smat * Matrix.diagonal (fun i ↦
          gramEigenvalues Smat i * butterworthScalar m x_c (gramEigenvalues Smat i)) *
          (gramEigenUnitary Smat)ᵀ := by
      rw [butterworthMatrix_gram_eq_spectral Smat m hxc_pos, gram_eq_spectral Smat]
      calc (gramEigenUnitary Smat * Matrix.diagonal (gramEigenvalues Smat) *
              (gramEigenUnitary Smat)ᵀ) *
            (gramEigenUnitary Smat *
              Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues Smat i)) *
              (gramEigenUnitary Smat)ᵀ)
          = gramEigenUnitary Smat * Matrix.diagonal (gramEigenvalues Smat) *
              ((gramEigenUnitary Smat)ᵀ * gramEigenUnitary Smat) *
              Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues Smat i)) *
              (gramEigenUnitary Smat)ᵀ := by simp only [Matrix.mul_assoc]
        _ = gramEigenUnitary Smat *
              (Matrix.diagonal (gramEigenvalues Smat) *
                Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues Smat i))) *
              (gramEigenUnitary Smat)ᵀ := by
              rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gramEigenUnitary_transpose_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, hxc_val, Fin.sum_univ_eight, heig]
    have h4 : butterworthScalar m 4 4 = (2 : ℝ)⁻¹ := butterworthScalar_self m (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h4]
    ring
  have htr_lim2 : Filter.Tendsto
      (fun m ↦ Matrix.trace ((Smatᵀ * Smat) * butterworthMatrix m x_c (Smatᵀ * Smat)))
      Filter.atTop (nhds 12) := by
    simp_rw [htr_m]
    have h6 : Filter.Tendsto (fun m ↦ butterworthScalar m 4 6) Filter.atTop (nhds 0) :=
      tendsto_butterworthScalar_of_gt (by norm_num) (by norm_num)
    have h2 : Filter.Tendsto (fun m ↦ butterworthScalar m 4 2) Filter.atTop (nhds 1) :=
      tendsto_butterworthScalar_of_lt (by norm_num) (by norm_num)
    have hsum : Filter.Tendsto
        (fun m ↦ 6 * butterworthScalar m 4 6 + 6 + 6 * butterworthScalar m 4 2)
        Filter.atTop (nhds (6 * 0 + 6 + 6 * 1)) :=
      ((tendsto_const_nhds.mul h6).add tendsto_const_nhds).add (tendsto_const_nhds.mul h2)
    norm_num at hsum
    exact hsum
  have htr_eq : Matrix.trace (filteredGram Smat k) = 12 :=
    tendsto_nhds_unique htr_lim1 htr_lim2
  have htr_fg : Matrix.trace (filteredGram Smat k) =
      ∑ i : Fin 8, if 8 - k ≤ (i : ℕ) then gramEigenvalues Smat i else 0 := by
    rw [filteredGram_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      gramEigenUnitary_transpose_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ filteredSingularDiag_sq Smat k i
  rw [htr_fg, heig] at htr_eq
  by_cases hk : 8 ≤ k
  · have hsub : 8 - k = 0 := Nat.sub_eq_zero_of_le hk
    rw [hsub] at htr_eq
    simp [Fin.sum_univ_eight] at htr_eq
    norm_num at htr_eq
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_eight] at htr_eq <;> norm_num at htr_eq

end Butterworth

/-! ### 2. Factorized roots-of-unity Butterworth product -/

section FactorizedButterworth

/-- Complex $m$-th roots of $-1$: $\zeta_{m, k} := \exp((2k + 1) i \pi / m)$ (`k = 1, ..., m`). -/
noncomputable def butterworthRoot (m k : ℕ) : ℂ :=
  Complex.exp (((2 * k + 1 : ℂ) * Real.pi * Complex.I) / m)

theorem butterworthRoot_def (m k : ℕ) :
    butterworthRoot m k = Complex.exp (((2 * k + 1 : ℂ) * Real.pi * Complex.I) / m) := by rfl

/-- Every `butterworthRoot m k` for `m ≥ 1` satisfies `(butterworthRoot m k) ^ m = -1`. -/
theorem butterworthRoot_pow {m : ℕ} (hm : 0 < m) (k : ℕ) : butterworthRoot m k ^ m = -1 := by
  rw [butterworthRoot_def, ← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexp : (m : ℂ) * (((2 * k + 1 : ℂ) * Real.pi * Complex.I) / m) =
      ((2 * k + 1 : ℂ) * Real.pi * Complex.I) := mul_div_cancel₀ _ hm0
  rw [hexp]
  have h1 : Complex.exp ((2 * k + 1 : ℂ) * Real.pi * Complex.I) =
      Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) * Complex.exp (Real.pi * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul, Complex.exp_pi_mul_I]

/-- The roots `butterworthRoot m k` for `k ∈ Finset.Icc 1 m` are pairwise distinct. -/
theorem butterworthRoot_injOn {m : ℕ} (hm : 0 < m) :
    Set.InjOn (fun k ↦ butterworthRoot m k) (Finset.Icc 1 m : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  dsimp only at hab
  rw [butterworthRoot_def, butterworthRoot_def, Complex.exp_eq_exp_iff_exists_int] at hab
  obtain ⟨z, hz⟩ := hab
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz' := congrArg (fun w ↦ w * (m : ℂ)) hz
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have halg : (((2 * (a : ℂ) + 1) - (2 * (b : ℂ) + 1) - 2 * (z : ℂ) * m)) *
      ((Real.pi : ℂ) * Complex.I) = 0 := by
    have hmula : (((2 * (a : ℂ) + 1) * Real.pi * Complex.I) / m) * m =
        (2 * (a : ℂ) + 1) * Real.pi * Complex.I := div_mul_cancel₀ _ hm0
    have hmulb : (((2 * (b : ℂ) + 1) * Real.pi * Complex.I) / m) * m =
        (2 * (b : ℂ) + 1) * Real.pi * Complex.I := div_mul_cancel₀ _ hm0
    linear_combination hz' - hmula + hmulb
  have hzero := (mul_eq_zero.mp halg).resolve_right hpi
  have hint : (((a : ℤ) - (b : ℤ) - z * (m : ℤ) : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
    have h2 : (2 : ℂ) * (((a : ℤ) - (b : ℤ) - z * (m : ℤ) : ℤ) : ℂ) = 0 := by
      push_cast; linear_combination hzero
    simpa only [Int.cast_zero] using (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hint0 : (a : ℤ) - (b : ℤ) = z * (m : ℤ) := by
    have h := Int.cast_injective (α := ℂ) hint
    omega
  have hlt : -(m : ℤ) < (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) < (m : ℤ) := by omega
  rw [hint0] at hlt
  have hz0 : z = 0 := by
    by_contra hne
    have h1 : 1 ≤ |z| := Int.one_le_abs hne
    have h2 : (m : ℤ) ≤ |z * (m : ℤ)| := by
      rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hm)]
      exact le_mul_of_one_le_left (Int.natCast_nonneg m) h1
    rcases abs_cases (z * (m : ℤ)) with ⟨habs, _⟩ | ⟨habs, _⟩
    · rw [habs] at h2; omega
    · rw [habs] at h2; omega
  rw [hz0, zero_mul] at hint0
  omega

private lemma prod_X_sub_butterworthRoot {m : ℕ} (hm : 0 < m) :
    (∏ k ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (butterworthRoot m k))) =
      Polynomial.X ^ m + 1 := by
  let P : Polynomial ℂ := Polynomial.X ^ m + 1
  have hP_deg : P.natDegree = m := by
    have hm1 : (Polynomial.X ^ m : Polynomial ℂ).natDegree = m := Polynomial.natDegree_X_pow m
    have h1 : (1 : Polynomial ℂ).natDegree < (Polynomial.X ^ m : Polynomial ℂ).natDegree := by
      simpa [hm1] using hm
    simp [P, hm1, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1]
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C (1 : ℂ) hm.ne'
  let S : Finset ℂ := (Finset.Icc 1 m).image (butterworthRoot m)
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injOn (butterworthRoot_injOn hm), Nat.card_Icc]; omega
  have hprod_S : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) = P := by
    have hdvd : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ P :=
      Finset.prod_dvd_of_coprime
        (fun r _ s _ hrs ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hrs)
        fun r hr ↦ by
          rw [Finset.mem_image] at hr; obtain ⟨k, _, rfl⟩ := hr
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, butterworthRoot_pow hm k,
            neg_add_cancel]
    have hmonic_lhs : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r
    have hdeg_lhs : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r]
      simp [hcard]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic_lhs hP_monic hdvd
      (by rw [hdeg_lhs, hP_deg])).symm
  have hfin : (∏ k ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (butterworthRoot m k))) =
      ∏ r ∈ S, (Polynomial.X - Polynomial.C r) :=
    (Finset.prod_image (s := Finset.Icc 1 m) (g := butterworthRoot m)
      (f := fun r ↦ Polynomial.X - Polynomial.C r)
      (fun x hx y hy hxy ↦ butterworthRoot_injOn hm hx hy hxy)).symm
  exact hfin.trans hprod_S

/-- Exact scalar factorization of `z ^ m + 1` over the $m$-th roots of $-1$:
`∏ k ∈ Finset.Icc 1 m, (z - butterworthRoot m k) = z ^ m + 1` for every `m ≥ 1` and `z : ℂ`. -/
theorem prod_sub_butterworthRoot {m : ℕ} (hm : 0 < m) (z : ℂ) :
    ∏ k ∈ Finset.Icc 1 m, (z - butterworthRoot m k) = z ^ m + 1 := by
  have heval := congrArg (Polynomial.eval z) (prod_X_sub_butterworthRoot hm)
  simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one] using heval

/-- Exact complex matrix factorization for the Butterworth filter over the $m$-th roots of $-1$:
for any square matrix `A : Matrix (Fin N) (Fin N) ℂ`, scalar parameter `x_c : ℂ`, and positive
order `m ≥ 1`, if every linear factor `x_c⁻¹ • A - butterworthRoot m k • 1` is a unit, then
`((List.range' 1 m).map (fun k ↦ (x_c⁻¹ • A - butterworthRoot m k • 1)⁻¹)).prod =
(1 + (x_c⁻¹ • A) ^ m)⁻¹`. -/
theorem butterworthMatrixComplex_eq_prod_inv {N m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin N) (Fin N) ℂ) (x_c : ℂ)
    (hfac : ∀ k ∈ Finset.Icc 1 m,
      IsUnit (x_c⁻¹ • A - butterworthRoot m k • (1 : Matrix (Fin N) (Fin N) ℂ))) :
    ((List.range' 1 m).map (fun k ↦
        (x_c⁻¹ • A - butterworthRoot m k • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹)).prod =
      ((1 : Matrix (Fin N) (Fin N) ℂ) + (x_c⁻¹ • A) ^ m)⁻¹ := by
  let M : Matrix (Fin N) (Fin N) ℂ := x_c⁻¹ • A
  have hpoly_list : ((List.range' 1 m).map
      (fun k ↦ Polynomial.X - Polynomial.C (butterworthRoot m k))).prod =
      Polynomial.X ^ m + 1 := by
    have hnodup : (List.range' 1 m).Nodup := List.nodup_range'
    have hmem : (List.range' 1 m).toFinset = Finset.Icc 1 m := by
      ext k; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
      omega
    rw [← prod_X_sub_butterworthRoot hm, ← hmem]
    exact (List.prod_toFinset _ hnodup).symm
  have haeval : ((List.range' 1 m).map
      (fun k ↦ M - butterworthRoot m k • (1 : Matrix (Fin N) (Fin N) ℂ))).prod =
      1 + M ^ m := by
    have h := congrArg (Polynomial.aeval M) hpoly_list
    simp only [map_list_prod, List.map_map, Function.comp_def, map_sub, Polynomial.aeval_X,
      map_add, map_pow, map_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h
    rw [h, add_comm]
  let f : ℕ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ M - butterworthRoot m k • 1
  let g : ℕ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ (f k)⁻¹
  have hcomm_ff : ∀ i j : ℕ, Commute (f i) (f j) := fun i j ↦ by
    have hi : f i = Polynomial.aeval M (Polynomial.X - Polynomial.C (butterworthRoot m i)) := by
      simp [f, Algebra.algebraMap_eq_smul_one]
    have hj : f j = Polynomial.aeval M (Polynomial.X - Polynomial.C (butterworthRoot m j)) := by
      simp [f, Algebra.algebraMap_eq_smul_one]
    rw [hi, hj]
    exact Commute.map (Commute.all _ _) (Polynomial.aeval M)
  have hcomm_fg : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, Commute (f i) (g j) := by
    intro i _ j hj
    obtain ⟨uj, huj⟩ := hfac j hj
    have hcomm_u : Commute (f i) (uj : Matrix (Fin N) (Fin N) ℂ) := huj ▸ hcomm_ff i j
    have huinv : ((uj⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = g j := by
      change (↑(uj⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = (f j)⁻¹
      rw [Matrix.coe_units_inv, show (uj : Matrix (Fin N) (Fin N) ℂ) = f j from huj]
    rw [← huinv]
    exact hcomm_u.units_inv_right
  have hprod_mul :
      ((List.range' 1 m).map f).prod * ((List.range' 1 m).map g).prod = 1 := by
    have haux : ∀ l : List ℕ, (∀ k ∈ l, k ∈ Finset.Icc 1 m) →
        (l.map f).prod * (l.map g).prod = 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a ∈ Finset.Icc 1 m := hl a (by simp)
        have ht : ∀ k ∈ t, k ∈ Finset.Icc 1 m := fun k hk ↦ hl k (by simp [hk])
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
        have hfg : f a * g a = 1 := by
          obtain ⟨ua, hua⟩ := hfac a ha
          change f a * (f a)⁻¹ = 1
          exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ⟨ua, hua⟩)
        have hcomm : ∀ l' : List ℕ, (∀ k ∈ l', k ∈ Finset.Icc 1 m) →
            Commute ((l'.map f).prod) (g a) := fun l' hl' ↦ by
          induction l' with
          | nil => simp [Commute.one_left]
          | cons b t' ih' =>
            rw [List.map_cons, List.prod_cons]
            exact (hcomm_fg b (hl' b (by simp)) a ha).mul_left
              (ih' (fun k hk ↦ hl' k (List.mem_cons_of_mem b hk)))
        calc (f a * (t.map f).prod) * (g a * (t.map g).prod)
            = f a * ((t.map f).prod * g a) * (t.map g).prod := by simp only [Matrix.mul_assoc]
          _ = f a * (g a * (t.map f).prod) * (t.map g).prod := by rw [(hcomm t ht).eq]
          _ = (f a * g a) * ((t.map f).prod * (t.map g).prod) := by simp only [Matrix.mul_assoc]
          _ = 1 * 1 := by rw [hfg, ih ht]
          _ = 1 := one_mul 1
    exact haux (List.range' 1 m) fun k hk ↦ by
      rw [List.mem_range'] at hk; rw [Finset.mem_Icc]; omega
  have hinv_eq : ((List.range' 1 m).map f).prod⁻¹ = ((List.range' 1 m).map g).prod :=
    Matrix.inv_eq_right_inv hprod_mul
  exact hinv_eq.symm.trans (congrArg Inv.inv haeval)

private lemma map_ofReal_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    (A ^ m).map Complex.ofReal = (A.map Complex.ofReal) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, map_ofReal_one]
  | succ m ih => rw [pow_succ, map_ofReal_mul, ih, pow_succ]

private lemma map_ofReal_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
  ext i j; rfl

private lemma map_ofReal_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma gramEigenUnitary_complex_orth {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) :
    let Vc : Matrix (Fin N_x) (Fin N_x) ℂ := (gramEigenUnitary X).map Complex.ofReal
    Vcᵀ * Vc = 1 ∧ Vc * Vcᵀ = 1 := by
  intro Vc
  constructor
  · have h := congrArg (Matrix.map · Complex.ofReal) (gramEigenUnitary_transpose_mul_self X)
    rwa [map_ofReal_mul, map_ofReal_transpose, map_ofReal_one] at h
  · have h := congrArg (Matrix.map · Complex.ofReal) (gramEigenUnitary_mul_transpose_self X)
    rwa [map_ofReal_mul, map_ofReal_transpose, map_ofReal_one] at h

private lemma gram_complex_spectral {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) :
    let Vc : Matrix (Fin N_x) (Fin N_x) ℂ := (gramEigenUnitary X).map Complex.ofReal
    (Xᵀ * X).map Complex.ofReal =
      Vc * Matrix.diagonal (fun i ↦ (gramEigenvalues X i : ℂ)) * Vcᵀ := by
  intro Vc
  have h := congrArg (Matrix.map · Complex.ofReal) (gram_eq_spectral X)
  rw [map_ofReal_mul (gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X)),
    map_ofReal_mul (gramEigenUnitary X), map_ofReal_diagonal, map_ofReal_transpose] at h
  exact h

private lemma complex_gram_shift_spectral {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (x_c : ℝ) (z : ℂ) :
    let Vc : Matrix (Fin N_x) (Fin N_x) ℂ := (gramEigenUnitary X).map Complex.ofReal
    (x_c : ℂ)⁻¹ • (Xᵀ * X).map Complex.ofReal - z • (1 : Matrix (Fin N_x) (Fin N_x) ℂ) =
      Vc * Matrix.diagonal (fun i ↦ ((gramEigenvalues X i / x_c : ℝ) : ℂ) - z) * Vcᵀ := by
  intro Vc
  have hVVt := (gramEigenUnitary_complex_orth X).2
  rw [gram_complex_spectral X]
  have h1 : (x_c : ℂ)⁻¹ • (Vc * Matrix.diagonal (fun i ↦ (gramEigenvalues X i : ℂ)) * Vcᵀ) =
      Vc * Matrix.diagonal (fun i ↦ ((gramEigenvalues X i / x_c : ℝ) : ℂ)) * Vcᵀ := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, Complex.ofReal_div]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  have h2 : z • (1 : Matrix (Fin N_x) (Fin N_x) ℂ) =
      Vc * Matrix.diagonal (fun _ ↦ z) * Vcᵀ := by
    have hdiag : Matrix.diagonal (fun _ : Fin N_x ↦ z) =
        z • (1 : Matrix (Fin N_x) (Fin N_x) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt]
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

private lemma complex_orthogonal_diag_mul_inv {k : ℕ} {Vc : Matrix (Fin k) (Fin k) ℂ}
    (hVtV : Vcᵀ * Vc = 1) (hVVt : Vc * Vcᵀ = 1) {d : Fin k → ℂ} (hd : ∀ i, d i ≠ 0) :
    (Vc * Matrix.diagonal d * Vcᵀ) * (Vc * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vcᵀ) = 1 := by
  calc (Vc * Matrix.diagonal d * Vcᵀ) * (Vc * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vcᵀ)
      = Vc * Matrix.diagonal d * (Vcᵀ * Vc) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vcᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Vc * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Vcᵀ := by
          rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Vc * Matrix.diagonal (fun _ ↦ 1) * Vcᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          exact congrArg (fun f ↦ Vc * Matrix.diagonal f * Vcᵀ)
            (funext fun i ↦ mul_inv_cancel₀ (hd i))
    _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]

/-- Every Butterworth root-of-`-1` linear factor `(Xᵀ * X) / x_c - ζ_{m, k} • 1` is nonsingular
for every real matrix `X`, positive order `m ≥ 1`, and cutoff `x_c > 0`. -/
theorem isUnit_gram_sub_butterworthRoot {N N_x m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin N) (Fin N_x) ℝ) {x_c : ℝ} (hxc : 0 < x_c) (k : ℕ) :
    IsUnit ((x_c : ℂ)⁻¹ • (Xᵀ * X).map Complex.ofReal -
      butterworthRoot m k • (1 : Matrix (Fin N_x) (Fin N_x) ℂ)) := by
  obtain ⟨hVtV, hVVt⟩ := gramEigenUnitary_complex_orth X
  have hd : ∀ i : Fin N_x, ((gramEigenvalues X i / x_c : ℝ) : ℂ) - butterworthRoot m k ≠ 0 := by
    intro i h0
    have heq : ((gramEigenvalues X i / x_c : ℝ) : ℂ) = butterworthRoot m k := sub_eq_zero.mp h0
    have hpow := congrArg (· ^ m) heq
    rw [← Complex.ofReal_pow, butterworthRoot_pow hm k] at hpow
    have hre := congrArg Complex.re hpow
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    have hnonneg : 0 ≤ (gramEigenvalues X i / x_c) ^ m :=
      pow_nonneg (div_nonneg (gramEigenvalues_nonneg X i) hxc.le) m
    linarith
  rw [complex_gram_shift_spectral X x_c (butterworthRoot m k)]
  have hmul := complex_orthogonal_diag_mul_inv hVtV hVVt hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩)

/-- Unconditional complex roots-of-`-1` factorization of `butterworthMatrix` on `Xᵀ * X`
(`m ≥ 1`, `x_c > 0`, zero invertibility callbacks):
`∏_{k=1}^m ((Xᵀ * X) / x_c - butterworthRoot m k • 1)⁻¹ = f_{m, x_c}(Xᵀ * X)`. -/
theorem butterworthMatrixComplex_gram_eq_prod_inv {N N_x m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin N) (Fin N_x) ℝ) {x_c : ℝ} (hxc : 0 < x_c) :
    let Ac : Matrix (Fin N_x) (Fin N_x) ℂ := (Xᵀ * X).map Complex.ofReal
    ((List.range' 1 m).map (fun k ↦
        ((x_c : ℂ)⁻¹ • Ac -
          butterworthRoot m k • (1 : Matrix (Fin N_x) (Fin N_x) ℂ))⁻¹)).prod =
      (butterworthMatrix m x_c (Xᵀ * X)).map Complex.ofReal := by
  intro Ac
  rw [butterworthMatrixComplex_eq_prod_inv hm Ac (x_c : ℂ)
    (fun k _ ↦ isUnit_gram_sub_butterworthRoot hm X hxc k)]
  let B : Matrix (Fin N_x) (Fin N_x) ℝ := 1 + (x_c⁻¹ • (Xᵀ * X)) ^ m
  have hB_inv : B * butterworthMatrix m x_c (Xᵀ * X) = 1 := by
    have hVtV := gramEigenUnitary_transpose_mul_self X
    have hVVt := gramEigenUnitary_mul_transpose_self X
    have hB_spec : B = gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ 1 + (gramEigenvalues X i / x_c) ^ m) *
        (gramEigenUnitary X)ᵀ := by
      dsimp [B]
      rw [gram_eq_spectral X, inv_smul_spectral_gram, orthogonal_diag_pow hVtV hVVt]
      have hone : (1 : Matrix (Fin N_x) (Fin N_x) ℝ) =
          gramEigenUnitary X * Matrix.diagonal (fun _ ↦ 1) * (gramEigenUnitary X)ᵀ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
      conv_lhs => rw [hone]
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    rw [hB_spec, butterworthMatrix_gram_eq_spectral X m hxc]
    calc (gramEigenUnitary X * Matrix.diagonal (fun i ↦ 1 + (gramEigenvalues X i / x_c) ^ m) *
            (gramEigenUnitary X)ᵀ) *
          (gramEigenUnitary X *
            Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues X i)) *
            (gramEigenUnitary X)ᵀ)
        = gramEigenUnitary X * Matrix.diagonal (fun i ↦ 1 + (gramEigenvalues X i / x_c) ^ m) *
            ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) *
            Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues X i)) *
            (gramEigenUnitary X)ᵀ := by simp only [Matrix.mul_assoc]
      _ = gramEigenUnitary X *
            (Matrix.diagonal (fun i ↦ 1 + (gramEigenvalues X i / x_c) ^ m) *
              Matrix.diagonal (fun i ↦ butterworthScalar m x_c (gramEigenvalues X i))) *
            (gramEigenUnitary X)ᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = gramEigenUnitary X * Matrix.diagonal (fun _ ↦ 1) * (gramEigenUnitary X)ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            refine congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f *
              (gramEigenUnitary X)ᵀ) (funext fun i ↦ ?_)
            rw [butterworthScalar_def]
            refine mul_inv_cancel₀ ?_
            have hnonneg : 0 ≤ (gramEigenvalues X i / x_c) ^ m :=
              pow_nonneg (div_nonneg (gramEigenvalues_nonneg X i) hxc.le) m
            linarith
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
  have hB_map : B.map Complex.ofReal =
      (1 : Matrix (Fin N_x) (Fin N_x) ℂ) + ((x_c : ℂ)⁻¹ • Ac) ^ m := by
    dsimp [B]
    rw [map_ofReal_add, map_ofReal_one, map_ofReal_pow]
    have hsm : (x_c⁻¹ • (Xᵀ * X)).map Complex.ofReal = (x_c : ℂ)⁻¹ • Ac := by
      ext i j; simp [Ac]
    rw [hsm]
  apply Matrix.inv_eq_right_inv
  rw [← hB_map, ← map_ofReal_mul, hB_inv, map_ofReal_one]

/-- Entrywise limit of the repaired factorized Butterworth product to `filteredGram X n` across
any spectral gap `0 < x_c`. -/
theorem tendsto_butterworthFactorized_gram {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ)
    {x_c : ℝ} (hxc : 0 < x_c)
    (hbelow : ∀ i : Fin N_x, N_x - n ≤ (i : ℕ) → gramEigenvalues X i < x_c)
    (habove : ∀ i : Fin N_x, (i : ℕ) < N_x - n → x_c < gramEigenvalues X i) :
    let Ac : Matrix (Fin N_x) (Fin N_x) ℂ := (Xᵀ * X).map Complex.ofReal
    ∀ a b : Fin N_x, Filter.Tendsto
      (fun m ↦ (Ac * ((List.range' 1 m).map (fun k ↦
        ((x_c : ℂ)⁻¹ • Ac -
          butterworthRoot m k • (1 : Matrix (Fin N_x) (Fin N_x) ℂ))⁻¹)).prod) a b)
      Filter.atTop (nhds ((filteredGram X n a b : ℝ) : ℂ)) := by
  intro Ac a b
  have hreal := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_butterworthMatrix_gram X n hxc hbelow habove a b)
  refine hreal.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with m hm
  rw [butterworthMatrixComplex_gram_eq_prod_inv hm X hxc]
  change (((Xᵀ * X) * butterworthMatrix m x_c (Xᵀ * X)) a b : ℂ) =
    (Ac * (butterworthMatrix m x_c (Xᵀ * X)).map Complex.ofReal) a b
  rw [← map_ofReal_mul]
  rfl

/-- Counterexample on the genuine 3D mesh `tetrahedronMesh` (`N = 6` edges, `N_S = 4` triangles)
for `\label{eq:factorized_butterworth}` (line 1028): at order `m = 1` and any positive cutoff
`x_c > 0`, dividing the root-of-`-1` phase by `N = 6` (`exp(3 i π / 6) = i`) instead of `m = 1`
makes `(Σᵀ Σ) ((Σᵀ Σ) / x_c - exp(3 i π / 6) I)⁻¹ ≠ (Σᵀ Σ) (I + ((Σᵀ Σ) / x_c)^1)⁻¹`. -/
theorem source_factorized_butterworth_false_tetrahedronMesh {x_c : ℝ} (hxc : 0 < x_c) :
    let Smat := tetrahedronMesh.starMatrix
    let Ac : Matrix (Fin 4) (Fin 4) ℂ := (Smatᵀ * Smat).map Complex.ofReal
    Ac * (((List.range' 1 1).map (fun k : ℕ ↦
        ((x_c : ℂ)⁻¹ • Ac -
          Complex.exp (((2 * (k : ℂ) + 1) * Real.pi * Complex.I) / (6 : ℕ)) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ))⁻¹)).prod) ≠
      Ac * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((x_c : ℂ)⁻¹ • Ac) ^ 1)⁻¹ := by
  intro Smat Ac heq
  have heig : gramEigenvalues Smat = ![4, 4, 4, 0] := gramEigenvalues_tetrahedronMesh_starMatrix
  let Vc : Matrix (Fin 4) (Fin 4) ℂ := (gramEigenUnitary Smat).map Complex.ofReal
  obtain ⟨hVtV, hVVt⟩ := gramEigenUnitary_complex_orth Smat
  have hAc : Ac = Vc * Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i : ℂ)) * Vcᵀ :=
    gram_complex_spectral Smat
  have hexp : Complex.exp (((2 * (1 : ℂ) + 1) * Real.pi * Complex.I) / (6 : ℕ)) = Complex.I := by
    have harg : (((2 * (1 : ℂ) + 1) * Real.pi * Complex.I) / (6 : ℕ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hlist : List.range' 1 1 = [1] := by decide
  rw [hlist, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heq
  simp only [Nat.cast_one] at heq
  rw [hexp] at heq
  have hd_lhs : ∀ i : Fin 4, ((gramEigenvalues Smat i / x_c : ℝ) : ℂ) - Complex.I ≠ 0 := by
    intro i h0
    have him := congrArg Complex.im h0
    simp at him
  have hinv_lhs : ((x_c : ℂ)⁻¹ • Ac - Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ))⁻¹ =
      Vc * Matrix.diagonal (fun i ↦ (((gramEigenvalues Smat i / x_c : ℝ) : ℂ) - Complex.I)⁻¹) *
        Vcᵀ := by
    rw [complex_gram_shift_spectral Smat x_c Complex.I]
    exact Matrix.inv_eq_right_inv (complex_orthogonal_diag_mul_inv hVtV hVVt hd_lhs)
  have hd_rhs : ∀ i : Fin 4, ((gramEigenvalues Smat i / x_c : ℝ) : ℂ) - (-1 : ℂ) ≠ 0 := by
    intro i h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re,
      Complex.zero_re] at hre
    have hnonneg : 0 ≤ gramEigenvalues Smat i / x_c :=
      div_nonneg (gramEigenvalues_nonneg Smat i) hxc.le
    linarith
  have hrhs_rew : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((x_c : ℂ)⁻¹ • Ac) ^ 1) =
      (x_c : ℂ)⁻¹ • Ac - (-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [pow_one, neg_one_smul, sub_neg_eq_add, add_comm]
  have hinv_rhs : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((x_c : ℂ)⁻¹ • Ac) ^ 1)⁻¹ =
      Vc * Matrix.diagonal (fun i ↦ (((gramEigenvalues Smat i / x_c : ℝ) : ℂ) - (-1))⁻¹) *
        Vcᵀ := by
    rw [hrhs_rew, complex_gram_shift_spectral Smat x_c (-1)]
    exact Matrix.inv_eq_right_inv (complex_orthogonal_diag_mul_inv hVtV hVVt hd_rhs)
  have hmul_tr : ∀ d : Fin 4 → ℂ,
      Matrix.trace (Ac * (Vc * Matrix.diagonal d * Vcᵀ)) =
        ∑ i : Fin 4, (gramEigenvalues Smat i : ℂ) * d i := fun d ↦ by
    have hprod : Ac * (Vc * Matrix.diagonal d * Vcᵀ) =
        Vc * Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i : ℂ) * d i) * Vcᵀ := by
      rw [hAc]
      calc (Vc * Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i : ℂ)) * Vcᵀ) *
            (Vc * Matrix.diagonal d * Vcᵀ)
          = Vc * Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i : ℂ)) *
              (Vcᵀ * Vc) * Matrix.diagonal d * Vcᵀ := by simp only [Matrix.mul_assoc]
        _ = Vc * (Matrix.diagonal (fun i ↦ (gramEigenvalues Smat i : ℂ)) *
              Matrix.diagonal d) * Vcᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [hinv_lhs, hinv_rhs] at heq
  have htr_eq := congrArg Matrix.trace heq
  rw [hmul_tr, hmul_tr, Fin.sum_univ_four, Fin.sum_univ_four, heig] at htr_eq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.ofReal_zero, zero_mul, add_zero] at htr_eq
  have h12 : (12 : ℂ) * (((4 / x_c : ℝ) : ℂ) - Complex.I)⁻¹ =
      (12 : ℂ) * (((4 / x_c : ℝ) : ℂ) - (-1))⁻¹ := by
    push_cast at htr_eq ⊢
    linear_combination htr_eq
  have hinv_eq : (((4 / x_c : ℝ) : ℂ) - Complex.I)⁻¹ = (((4 / x_c : ℝ) : ℂ) - (-1))⁻¹ :=
    mul_left_cancel₀ (by norm_num : (12 : ℂ) ≠ 0) h12
  have hdenom_eq : ((4 / x_c : ℝ) : ℂ) - Complex.I = ((4 / x_c : ℝ) : ℂ) - (-1) :=
    inv_injective hinv_eq
  have him := congrArg Complex.im hdenom_eq
  simp at him

/-- Explicit counterexample showing that dividing the root-of-`-1` phase by the matrix dimension
`N` rather than the filter order `m` fails when `m ≠ N`: for `N = 1`, `m = 2`, `A = 1`, `x_c = 1`,
the product `∏_{k=1}^2 (1 - exp((2k + 1) i π / 1))⁻¹` equals `2⁻² = 1/4`, whereas
`(1 + 1^2)⁻¹ = 1/2`. -/
theorem source_factorized_butterworth_false_when_N_ne_m :
    ((List.range' 1 2).map (fun k : ℕ ↦
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) -
        Complex.exp (((2 * (k : ℂ) + 1 : ℂ) * Real.pi * Complex.I) / (1 : ℕ)) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹)).prod ≠
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) + (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ 2)⁻¹ := by
  have h1 : Complex.exp (((2 * (1 : ℕ) + 1 : ℂ) * Real.pi * Complex.I) / (1 : ℕ)) = -1 := by
    have hexp : (((2 * (1 : ℕ) + 1 : ℂ) * Real.pi * Complex.I) / (1 : ℕ)) =
        (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by norm_num; ring
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  have h2 : Complex.exp (((2 * (2 : ℕ) + 1 : ℂ) * Real.pi * Complex.I) / (1 : ℕ)) = -1 := by
    have hexp : (((2 * (2 : ℕ) + 1 : ℂ) * Real.pi * Complex.I) / (1 : ℕ)) =
        ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by norm_num; ring
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
      Complex.exp_pi_mul_I, one_mul]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) h
  have hlist : List.range' 1 2 = [1, 2] := by decide
  rw [hlist, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one] at h00
  simp only [Nat.cast_one, Nat.cast_ofNat] at h00
  rw [show (2 * (1 : ℂ) + 1) * Real.pi * Complex.I / 1 =
      (((2 * (1 : ℕ) + 1 : ℂ) * Real.pi * Complex.I) / (1 : ℕ)) by norm_num, h1,
    show (2 * (2 : ℂ) + 1) * Real.pi * Complex.I / 1 =
      (((2 * (2 : ℕ) + 1 : ℂ) * Real.pi * Complex.I) / (1 : ℕ)) by norm_num, h2] at h00
  have hlhs : ((1 - (-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *
      (1 - (-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹) 0 0 = (4 : ℂ)⁻¹ := by
    have hm : (1 - (-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (2 : ℂ) • (1 : Matrix _ _ ℂ) := by
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [hm]
    have hinv : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [hinv]
    simp [Matrix.mul_apply]; norm_num
  have hrhs : (((1 : Matrix (Fin 1) (Fin 1) ℂ) + (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ 2)⁻¹) 0 0 =
      (2 : ℂ)⁻¹ := by
    have hm : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ 2) =
        (2 : ℂ) • (1 : Matrix _ _ ℂ) := by
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [hm]
    have hinv : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [hinv]
    simp
  rw [hlhs, hrhs] at h00
  norm_num at h00

end FactorizedButterworth

/-! ### 3. Chebyshev polynomial matrix filters -/

section ChebyshevFilters

/-- Matrix evaluation `T_k(A / x_c)` of the `k`-th Chebyshev polynomial of the first kind
(`Polynomial.Chebyshev.T ℝ k`) at `x_c⁻¹ • A`. -/
noncomputable def chebyshevMatrixTerm {N : ℕ} (k : ℤ) (x_c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Polynomial.aeval (x_c⁻¹ • A) (Polynomial.Chebyshev.T ℝ k)

theorem chebyshevMatrixTerm_def {N : ℕ} (k : ℤ) (x_c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    chebyshevMatrixTerm k x_c A = Polynomial.aeval (x_c⁻¹ • A) (Polynomial.Chebyshev.T ℝ k) := by
  rfl

/-- Base case `T_0(A / x_c) = I`. -/
@[simp, grind =]
theorem chebyshevMatrixTerm_zero {N : ℕ} (x_c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    chebyshevMatrixTerm 0 x_c A = 1 := by
  rw [chebyshevMatrixTerm_def, Polynomial.Chebyshev.T_zero, map_one]

/-- Base case `T_1(A / x_c) = A / x_c`. -/
@[simp, grind =]
theorem chebyshevMatrixTerm_one {N : ℕ} (x_c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    chebyshevMatrixTerm 1 x_c A = x_c⁻¹ • A := by
  rw [chebyshevMatrixTerm_def, Polynomial.Chebyshev.T_one, Polynomial.aeval_X]

/-- Three-term matrix Chebyshev recurrence
`T_{n + 2}(A / x_c) = 2 * (A / x_c) * T_{n + 1}(A / x_c) - T_n(A / x_c)`. -/
theorem chebyshevMatrixTerm_add_two {N : ℕ} (n : ℤ) (x_c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    chebyshevMatrixTerm (n + 2) x_c A =
      (2 : ℝ) • ((x_c⁻¹ • A) * chebyshevMatrixTerm (n + 1) x_c A) -
        chebyshevMatrixTerm n x_c A := by
  rw [chebyshevMatrixTerm_def, chebyshevMatrixTerm_def, chebyshevMatrixTerm_def,
    Polynomial.Chebyshev.T_add_two, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
  change (2 : Matrix (Fin N) (Fin N) ℝ) * (x_c⁻¹ • A) *
      Polynomial.aeval (x_c⁻¹ • A) (Polynomial.Chebyshev.T ℝ (n + 1)) -
      Polynomial.aeval (x_c⁻¹ • A) (Polynomial.Chebyshev.T ℝ n) =
    (2 : ℝ) • ((x_c⁻¹ • A) * Polynomial.aeval (x_c⁻¹ • A) (Polynomial.Chebyshev.T ℝ (n + 1))) -
      Polynomial.aeval (x_c⁻¹ • A) (Polynomial.Chebyshev.T ℝ n)
  rw [Matrix.mul_assoc, show (2 : Matrix (Fin N) (Fin N) ℝ) = (2 : ℝ) • 1 from by
    ext i j; simp [Matrix.one_apply, Matrix.ofNat_apply], Matrix.smul_mul, Matrix.one_mul]

/-- Spectral evaluation of `chebyshevMatrixTerm k x_c (Xᵀ * X)`:
`T_k((Xᵀ * X) / x_c) = V_X * diagonal (fun i ↦ T_k(gramEigenvalues X i / x_c)) * V_Xᵀ`. -/
theorem chebyshevMatrixTerm_gram_eq_spectral {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (k : ℤ) (x_c : ℝ) :
    chebyshevMatrixTerm k x_c (Xᵀ * X) =
      gramEigenUnitary X *
        Matrix.diagonal (fun i ↦ (Polynomial.Chebyshev.T ℝ k).eval (gramEigenvalues X i / x_c)) *
        (gramEigenUnitary X)ᵀ := by
  rw [chebyshevMatrixTerm_def, gram_eq_spectral X, inv_smul_spectral_gram]
  have hVtV := gramEigenUnitary_transpose_mul_self X
  have hVVt := gramEigenUnitary_mul_transpose_self X
  induction (Polynomial.Chebyshev.T ℝ k) using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    exact congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ (Polynomial.eval_add).symm)
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      orthogonal_diag_pow hVtV hVVt, smul_conj_diag]
    exact congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ by simp [Polynomial.eval_monomial])

/-- Chebyshev polynomial matrix filter of degree `n_c` with expansion coefficients `c`:
`(-c 0 / 2) • I + ∑ k ∈ Finset.Icc 1 n_c, c k • chebyshevMatrixTerm k x_c A`. -/
noncomputable def chebyshevMatrixFilter {N : ℕ} (n_c : ℕ) (c : ℕ → ℝ) (x_c : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (-(c 0 / 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
    ∑ k ∈ Finset.Icc 1 n_c, c k • chebyshevMatrixTerm k x_c A

theorem chebyshevMatrixFilter_def {N : ℕ} (n_c : ℕ) (c : ℕ → ℝ) (x_c : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    chebyshevMatrixFilter n_c c x_c A =
      (-(c 0 / 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        ∑ k ∈ Finset.Icc 1 n_c, c k • chebyshevMatrixTerm k x_c A := by rfl

/-- Exact spectral action of `chebyshevMatrixFilter` on `Xᵀ * X`: it conjugates the scalar
Chebyshev expansion `-(c 0 / 2) + ∑ k=1..n_c c_k T_k(λ_i / x_c)` by `gramEigenUnitary X`. -/
theorem chebyshevMatrixFilter_gram_eq_spectral {N N_x : ℕ} (X : Matrix (Fin N) (Fin N_x) ℝ)
    (n_c : ℕ) (c : ℕ → ℝ) (x_c : ℝ) :
    chebyshevMatrixFilter n_c c x_c (Xᵀ * X) =
      gramEigenUnitary X * Matrix.diagonal (fun i ↦
        -(c 0 / 2) + ∑ k ∈ Finset.Icc 1 n_c,
          c k * (Polynomial.Chebyshev.T ℝ k).eval (gramEigenvalues X i / x_c)) *
        (gramEigenUnitary X)ᵀ := by
  rw [chebyshevMatrixFilter_def]
  have hone : (1 : Matrix (Fin N_x) (Fin N_x) ℝ) =
      gramEigenUnitary X * Matrix.diagonal (fun _ ↦ 1) * (gramEigenUnitary X)ᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, gramEigenUnitary_mul_transpose_self]
  have h0 : (-(c 0 / 2)) • (1 : Matrix (Fin N_x) (Fin N_x) ℝ) =
      gramEigenUnitary X * Matrix.diagonal (fun _ ↦ -(c 0 / 2)) * (gramEigenUnitary X)ᵀ := by
    conv_lhs => rw [hone]
    rw [smul_conj_diag]
    exact congrArg (fun f ↦ gramEigenUnitary X * Matrix.diagonal f * (gramEigenUnitary X)ᵀ)
      (funext fun i ↦ mul_one _)
  have hsum : (∑ k ∈ Finset.Icc 1 n_c, c k • chebyshevMatrixTerm k x_c (Xᵀ * X)) =
      gramEigenUnitary X * Matrix.diagonal (fun i ↦
        ∑ k ∈ Finset.Icc 1 n_c,
          c k * (Polynomial.Chebyshev.T ℝ k).eval (gramEigenvalues X i / x_c)) *
        (gramEigenUnitary X)ᵀ := by
    simp_rw [chebyshevMatrixTerm_gram_eq_spectral, smul_conj_diag]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2; ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    split_ifs with hij <;> simp [hij]
  rw [h0, hsum, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]

private lemma l2_opNorm_orthogonal_le_one {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hVtV : Vᵀ * V = 1) : ‖V‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
    cases k with
    | zero => simp [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℝ) 0]
    | succ k => simp
  have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      hVtV]
    exact h1
  nlinarith [norm_nonneg V]

/-- Quantitative $L^2$-operator-norm error bound for `chebyshevMatrixFilter`
(`\label{eq:cheby_filters_def}`, line 1054): if the scalar Chebyshev expansion approximates
`butterworthScalar m x_c` uniformly within `ε ≥ 0` on the eigenvalues of `Xᵀ * X`, then the matrix
Chebyshev filter approximates `butterworthMatrix m x_c (Xᵀ * X)` within `ε` in $L^2$-operator norm
(and within `‖Xᵀ * X‖ * ε` after left multiplication by `Xᵀ * X`). -/
theorem chebyshevMatrixFilter_gram_opNorm_sub_butterworth_le {N N_x : ℕ}
    (X : Matrix (Fin N) (Fin N_x) ℝ) (n_c m : ℕ) (c : ℕ → ℝ) {x_c : ℝ} (hxc : 0 < x_c)
    {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ i : Fin N_x,
      |-(c 0 / 2) + ∑ k ∈ Finset.Icc 1 n_c,
          c k * (Polynomial.Chebyshev.T ℝ k).eval (gramEigenvalues X i / x_c) -
        butterworthScalar m x_c (gramEigenvalues X i)| ≤ ε) :
    ‖chebyshevMatrixFilter n_c c x_c (Xᵀ * X) - butterworthMatrix m x_c (Xᵀ * X)‖ ≤ ε ∧
      ‖(Xᵀ * X) * chebyshevMatrixFilter n_c c x_c (Xᵀ * X) -
          (Xᵀ * X) * butterworthMatrix m x_c (Xᵀ * X)‖ ≤ ‖Xᵀ * X‖ * ε := by
  let V := gramEigenUnitary X
  let d : Fin N_x → ℝ := fun i ↦
    -(c 0 / 2) + ∑ k ∈ Finset.Icc 1 n_c,
        c k * (Polynomial.Chebyshev.T ℝ k).eval (gramEigenvalues X i / x_c) -
      butterworthScalar m x_c (gramEigenvalues X i)
  have hdiff : chebyshevMatrixFilter n_c c x_c (Xᵀ * X) - butterworthMatrix m x_c (Xᵀ * X) =
      V * Matrix.diagonal d * Vᵀ := by
    rw [chebyshevMatrixFilter_gram_eq_spectral, butterworthMatrix_gram_eq_spectral X m hxc,
      ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hV : ‖V‖ ≤ 1 := l2_opNorm_orthogonal_le_one (gramEigenUnitary_transpose_mul_self X)
  have hVt : ‖Vᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; exact hV
  have hd : ‖Matrix.diagonal d‖ ≤ ε := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hε).mpr fun i ↦ by simpa [Real.norm_eq_abs] using happrox i
  have h1 : ‖chebyshevMatrixFilter n_c c x_c (Xᵀ * X) - butterworthMatrix m x_c (Xᵀ * X)‖ ≤ ε := by
    rw [hdiff]
    calc ‖V * Matrix.diagonal d * Vᵀ‖
        ≤ ‖V * Matrix.diagonal d‖ * ‖Vᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖V‖ * ‖Matrix.diagonal d‖) * ‖Vᵀ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ε) * 1 := by
          gcongr
      _ = ε := by ring
  refine ⟨h1, ?_⟩
  rw [← Matrix.mul_sub]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg (Xᵀ * X)))

end ChebyshevFilters

end Papers.arxiv_2211_07704

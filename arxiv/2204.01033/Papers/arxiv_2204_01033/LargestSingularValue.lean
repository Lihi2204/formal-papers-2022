module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shun Xu, "Two iterative formulas of largest and smallest singular value of nonsingular matrices",
arXiv:2204.01033, https://arxiv.org/abs/2204.01033. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2204_01033.PreliminaryBounds

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Decreasing Iterative Formula for the Largest Singular Value

Formalization of Theorem 2, the Frobenius norm upper bound initialization $a_1 = \|A\|_F$, and
concrete non-degenerate witness verifications for the decreasing iterative sequence converging to
the largest singular value $\sigma_1(A)$ (`singularValues 0`) of a nonsingular $n \times n$
complex matrix (`arXiv:2204.01033`).

## Main declarations

- Step inequality and denominator positivity:
  - `frobenius_norm_sq_le_card_mul_sq_singularValues_zero`: $\|A\|_F^2 \le n\,\sigma_1(A)^2$.
  - `singularValues_zero_sq_le_sub_frobenius_norm_sq` and
    `sub_frobenius_norm_sq_pos_of_singularValues_zero_le`: positivity of $(n + 1)x^2 - \|A\|_F^2$
    for $x \ge \sigma_1(A)$.
  - `singularValues_zero_sq_le_largestSVStep_sq`, `singularValues_zero_le_largestSVStep`, and
    `largestSVStep_le_self`: invariance and monotonicity $\sigma_1(A) \le \mathrm{step}(x) \le x$.
- Convergence of the decreasing iteration:
  - `largestSVIter_mem_Icc`, `largestSVIter_antitone`, `tendsto_largestSVIter`, and `theorem_2`.
- Frobenius norm initialization:
  - `singularValues_zero_lt_frobenius_norm`: $\sigma_1(A) < \|A\|_F$ for $n \ge 2$ and nonsingular
    $A$.
  - `largestSVIter_frobenius_norm`: decreasing convergence from $a_1 = \|A\|_F$ to $\sigma_1(A)$.
- Concrete witnesses:
  - `witnessMatrix2_singularValues_zero_lt_frobenius_norm`, `witnessMatrix2_largestSVIter_one`,
    `witnessMatrix2_largestSVIter_frobenius_norm`,
    `witnessMatrix3_singularValues_zero_lt_frobenius_norm`, and
    `witnessMatrix3_largestSVIter_frobenius_norm`.

## Source correspondence

- `document.tex`, lines 228–295: Theorem 2 and
  Equation (2).
- `document.tex`, lines 296–300: strict Frobenius norm upper bound
  $\sigma_1(A) < \|A\|_F$ and decreasing iteration initialized at $a_1 = \|A\|_F$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_01033

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

section StepBounds

/-- The squared Frobenius norm of an `n × n` complex matrix (`1 ≤ n`) is at most `n` times the
square of its largest singular value `σ_0(A)`. -/
theorem frobenius_norm_sq_le_card_mul_sq_singularValues_zero {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 ≤ (n : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [frobenius_norm_sq_eq_sum_sq_singularValues]
    have hcard : ((m + 1 : ℕ) : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 =
        ∑ _ : Fin (m + 1), A.toEuclideanLin.singularValues 0 ^ 2 := by
      simp
    rw [hcard]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : A.toEuclideanLin.singularValues i ≤ A.toEuclideanLin.singularValues 0 :=
      A.toEuclideanLin.singularValues_antitone (Nat.zero_le i.1)
    have hnn : 0 ≤ A.toEuclideanLin.singularValues i :=
      A.toEuclideanLin.singularValues_nonneg i
    exact sq_le_sq' (by linarith) hle

/-- For `1 ≤ n` and `σ_0(A) ≤ x`, the denominator `((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2` is at least
`σ_0(A) ^ 2`. -/
theorem singularValues_zero_sq_le_sub_frobenius_norm_sq {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    A.toEuclideanLin.singularValues 0 ^ 2 ≤ ((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2 := by
  have hnn : 0 ≤ A.toEuclideanLin.singularValues 0 :=
    A.toEuclideanLin.singularValues_nonneg 0
  have hx_sq : A.toEuclideanLin.singularValues 0 ^ 2 ≤ x ^ 2 :=
    sq_le_sq' (by linarith) hx
  have hfrob : ‖A‖ ^ 2 ≤ (n : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 :=
    frobenius_norm_sq_le_card_mul_sq_singularValues_zero hn A
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * A.toEuclideanLin.singularValues 0 ^ 2 ≤
      ((n : ℝ) + 1) * x ^ 2 :=
    mul_le_mul_of_nonneg_left hx_sq hn1.le
  linarith

/-- For `1 ≤ n`, nonsingular `A`, and `σ_0(A) ≤ x`, the denominator
`((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2` is strictly positive. -/
theorem sub_frobenius_norm_sq_pos_of_singularValues_zero_le {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    0 < ((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2 := by
  have hσ0 : 0 < A.toEuclideanLin.singularValues 0 :=
    singularValues_pos_of_isUnit hA ⟨0, hn⟩
  have hle := singularValues_zero_sq_le_sub_frobenius_norm_sq hn A hx
  exact lt_of_lt_of_le (sq_pos_of_pos hσ0) hle

private lemma norm_det_smul_sq_sub_eq_prod_sub {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ =
      (x ^ 2 - A.toEuclideanLin.singularValues 0 ^ 2) *
        ∏ i : Fin (n - 1), (x ^ 2 - A.toEuclideanLin.singularValues (i.1 + 1) ^ 2) := by
  have hnn0 : 0 ≤ A.toEuclideanLin.singularValues 0 :=
    A.toEuclideanLin.singularValues_nonneg 0
  have hx_sq : A.toEuclideanLin.singularValues 0 ^ 2 ≤ x ^ 2 :=
    sq_le_sq' (by linarith) hx
  rw [norm_det_smul_one_sub_conjTranspose_mul_self A (x ^ 2),
    prod_fin_eq_head_mul_prod_tail (by omega : 1 ≤ n)]
  have hhead :
      |x ^ 2 - A.toEuclideanLin.singularValues ((⟨0, by omega⟩ : Fin n) : ℕ) ^ 2| =
        x ^ 2 - A.toEuclideanLin.singularValues 0 ^ 2 :=
    abs_of_nonneg (sub_nonneg.mpr hx_sq)
  rw [hhead]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle_zero : A.toEuclideanLin.singularValues (i.1 + 1) ≤
      A.toEuclideanLin.singularValues 0 :=
    singularValues_tail_le_zero A i
  have hnn_i : 0 ≤ A.toEuclideanLin.singularValues (i.1 + 1) :=
    A.toEuclideanLin.singularValues_nonneg _
  have hsq_i : A.toEuclideanLin.singularValues (i.1 + 1) ^ 2 ≤ x ^ 2 :=
    le_trans (sq_le_sq' (by linarith) hle_zero) hx_sq
  exact abs_of_nonneg (sub_nonneg.mpr hsq_i)

private lemma prod_tail_sub_sq_le {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    ∏ i : Fin (n - 1), (x ^ 2 - A.toEuclideanLin.singularValues (i.1 + 1) ^ 2) ≤
      ((((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2) / ((n : ℝ) - 1)) ^ (n - 1) := by
  have hm_pos : 0 < n - 1 := by omega
  have hm_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnn0 : 0 ≤ A.toEuclideanLin.singularValues 0 :=
    A.toEuclideanLin.singularValues_nonneg 0
  have hx_sq : A.toEuclideanLin.singularValues 0 ^ 2 ≤ x ^ 2 :=
    sq_le_sq' (by linarith) hx
  have hterm_nn : ∀ i : Fin (n - 1),
      0 ≤ x ^ 2 - A.toEuclideanLin.singularValues (i.1 + 1) ^ 2 := by
    intro i
    have hle_zero : A.toEuclideanLin.singularValues (i.1 + 1) ≤
        A.toEuclideanLin.singularValues 0 :=
      singularValues_tail_le_zero A i
    have hnn_i : 0 ≤ A.toEuclideanLin.singularValues (i.1 + 1) :=
      A.toEuclideanLin.singularValues_nonneg _
    exact sub_nonneg.mpr (le_trans (sq_le_sq' (by linarith) hle_zero) hx_sq)
  have hamgm := prod_le_sum_div_card_pow hm_pos hterm_nn
  rw [hm_real] at hamgm
  have hsum :
      ∑ i : Fin (n - 1), (x ^ 2 - A.toEuclideanLin.singularValues (i.1 + 1) ^ 2) =
        ((n : ℝ) - 1) * x ^ 2 + A.toEuclideanLin.singularValues 0 ^ 2 - ‖A‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm_real]
    have hfrob := frobenius_norm_sq_eq_head_add_tail (by omega : 1 ≤ n) A
    linarith
  have hsum_nn :
      0 ≤ ((n : ℝ) - 1) * x ^ 2 + A.toEuclideanLin.singularValues 0 ^ 2 - ‖A‖ ^ 2 := by
    rw [← hsum]
    exact Finset.sum_nonneg fun i _ ↦ hterm_nn i
  have hnum_le :
      ((n : ℝ) - 1) * x ^ 2 + A.toEuclideanLin.singularValues 0 ^ 2 - ‖A‖ ^ 2 ≤
        ((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2 := by
    have hx_nn : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  have hdiv_le :
      (((n : ℝ) - 1) * x ^ 2 + A.toEuclideanLin.singularValues 0 ^ 2 - ‖A‖ ^ 2) /
          ((n : ℝ) - 1) ≤
        (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2) / ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_right hnum_le hn1_pos.le
  rw [hsum] at hamgm
  exact le_trans hamgm (pow_le_pow_left₀ (div_nonneg hsum_nn hn1_pos.le) hdiv_le (n - 1))

private lemma largestSVStep_sub_term_le {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) ≤
      x ^ 2 - A.toEuclideanLin.singularValues 0 ^ 2 := by
  have hnn0 : 0 ≤ A.toEuclideanLin.singularValues 0 :=
    A.toEuclideanLin.singularValues_nonneg 0
  have hx_sq : A.toEuclideanLin.singularValues 0 ^ 2 ≤ x ^ 2 :=
    sq_le_sq' (by linarith) hx
  have hden_pos : 0 < ((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2 :=
    sub_frobenius_norm_sq_pos_of_singularValues_zero_le (by omega) hA hx
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hratio_nn :
      0 ≤ (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) :=
    pow_nonneg (div_nonneg hn1_pos.le hden_pos.le) _
  have hprod_le := prod_tail_sub_sq_le hn A hx
  rw [norm_det_smul_sq_sub_eq_prod_sub hn A hx]
  calc
    (x ^ 2 - A.toEuclideanLin.singularValues 0 ^ 2) *
          (∏ i : Fin (n - 1), (x ^ 2 - A.toEuclideanLin.singularValues (i.1 + 1) ^ 2)) *
          (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1)
      ≤ (x ^ 2 - A.toEuclideanLin.singularValues 0 ^ 2) *
          ((((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2) / ((n : ℝ) - 1)) ^ (n - 1) *
          (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hratio_nn
        exact mul_le_mul_of_nonneg_left hprod_le (sub_nonneg.mpr hx_sq)
    _ = (x ^ 2 - A.toEuclideanLin.singularValues 0 ^ 2) *
          (((((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2) / ((n : ℝ) - 1)) *
            (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2))) ^ (n - 1) := by
        rw [mul_assoc, ← mul_pow]
    _ = x ^ 2 - A.toEuclideanLin.singularValues 0 ^ 2 := by
        have hcancel :
            ((((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2) / ((n : ℝ) - 1)) *
              (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) = 1 := by
          field_simp [hden_pos.ne', hn1_pos.ne']
        rw [hcancel, one_pow, mul_one]

/-- Squared step lower bound: for `2 ≤ n`, nonsingular `A`, and `σ_0(A) ≤ x`,
`σ_0(A) ^ 2 ≤ largestSVStep A x ^ 2`. -/
theorem singularValues_zero_sq_le_largestSVStep_sq {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    A.toEuclideanLin.singularValues 0 ^ 2 ≤ largestSVStep A x ^ 2 := by
  have hsub := largestSVStep_sub_term_le hn hA hx
  have hrad_nn :
      0 ≤ x ^ 2 -
        ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
          (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) := by
    have hσ_nn : 0 ≤ A.toEuclideanLin.singularValues 0 ^ 2 := sq_nonneg _
    linarith
  rw [largestSVStep_def, Real.sq_sqrt hrad_nn]
  linarith

/-- Step lower bound: for `2 ≤ n`, nonsingular `A`, and `σ_0(A) ≤ x`,
`σ_0(A) ≤ largestSVStep A x`. -/
theorem singularValues_zero_le_largestSVStep {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    A.toEuclideanLin.singularValues 0 ≤ largestSVStep A x := by
  have hsq := singularValues_zero_sq_le_largestSVStep_sq hn hA hx
  exact (abs_le_of_sq_le_sq' hsq (largestSVStep_nonneg A x)).2

/-- Monotonicity of a single step: for `2 ≤ n`, nonsingular `A`, and `σ_0(A) ≤ x`,
`largestSVStep A x ≤ x`. -/
theorem largestSVStep_le_self {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    largestSVStep A x ≤ x := by
  have hx_nn : 0 ≤ x := le_trans (A.toEuclideanLin.singularValues_nonneg 0) hx
  have hden_pos : 0 < ((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2 :=
    sub_frobenius_norm_sq_pos_of_singularValues_zero_le (by omega) hA hx
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hterm_nn :
      0 ≤ ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (div_nonneg hn1_nn hden_pos.le) _)
  rw [largestSVStep_def]
  exact Real.sqrt_le_iff.mpr ⟨hx_nn, by linarith⟩

end StepBounds

section Convergence

/-- Inductive invariant for Theorem 2: for `2 ≤ n`, nonsingular `A`, and `σ_0(A) ≤ a₁`, every
step satisfies `σ_0(A) ≤ largestSVIter A a₁ (k + 1) ≤ largestSVIter A a₁ k`. -/
theorem largestSVIter_mem_Icc {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {a₁ : ℝ}
    (ha₁ : A.toEuclideanLin.singularValues 0 ≤ a₁) (k : ℕ) :
    A.toEuclideanLin.singularValues 0 ≤ largestSVIter A a₁ (k + 1) ∧
      largestSVIter A a₁ (k + 1) ≤ largestSVIter A a₁ k := by
  induction k with
  | zero =>
    rw [largestSVIter_succ, largestSVIter_zero]
    exact ⟨singularValues_zero_le_largestSVStep hn hA ha₁,
      largestSVStep_le_self hn hA ha₁⟩
  | succ m ih =>
    rw [largestSVIter_succ]
    exact ⟨singularValues_zero_le_largestSVStep hn hA ih.1,
      largestSVStep_le_self hn hA ih.1⟩

private lemma singularValues_zero_le_largestSVIter {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {a₁ : ℝ}
    (ha₁ : A.toEuclideanLin.singularValues 0 ≤ a₁) (k : ℕ) :
    A.toEuclideanLin.singularValues 0 ≤ largestSVIter A a₁ k := by
  cases k with
  | zero =>
    rw [largestSVIter_zero]
    exact ha₁
  | succ m => exact (largestSVIter_mem_Icc hn hA ha₁ m).1

/-- For `2 ≤ n`, nonsingular `A`, and `σ_0(A) ≤ a₁`, the sequence `largestSVIter A a₁` is
antitone (monotonically non-increasing). -/
theorem largestSVIter_antitone {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {a₁ : ℝ}
    (ha₁ : A.toEuclideanLin.singularValues 0 ≤ a₁) :
    Antitone (largestSVIter A a₁) :=
  antitone_nat_of_succ_le fun k ↦ (largestSVIter_mem_Icc hn hA ha₁ k).2

private lemma continuousAt_largestSVStep {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x : ℝ}
    (hx : A.toEuclideanLin.singularValues 0 ≤ x) :
    ContinuousAt (largestSVStep A) x := by
  have hden_ne : ((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2 ≠ 0 :=
    (sub_frobenius_norm_sq_pos_of_singularValues_zero_le hn hA hx).ne'
  have hfun : largestSVStep A = fun y : ℝ ↦ Real.sqrt (y ^ 2 -
      ‖(((y ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (((n : ℝ) + 1) * y ^ 2 - ‖A‖ ^ 2)) ^ (n - 1)) :=
    funext (largestSVStep_def A)
  rw [hfun]
  have hmat : Continuous fun y : ℝ ↦
      (((y ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det := by
    refine Continuous.matrix_det ?_
    have hscalar : Continuous fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_id.pow 2)
    exact (hscalar.smul continuous_const).sub continuous_const
  have hden_cont : Continuous fun y : ℝ ↦ ((n : ℝ) + 1) * y ^ 2 - ‖A‖ ^ 2 :=
    (continuous_const.mul (continuous_id.pow 2)).sub continuous_const
  have hquot : ContinuousAt
      (fun y : ℝ ↦ (((n : ℝ) - 1) / (((n : ℝ) + 1) * y ^ 2 - ‖A‖ ^ 2)) ^ (n - 1)) x :=
    (continuousAt_const.div hden_cont.continuousAt hden_ne).pow (n - 1)
  have hrad : ContinuousAt (fun y : ℝ ↦ y ^ 2 -
      ‖(((y ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (((n : ℝ) + 1) * y ^ 2 - ‖A‖ ^ 2)) ^ (n - 1)) x :=
    (continuous_id.pow 2).continuousAt.sub ((hmat.norm).continuousAt.mul hquot)
  exact Real.continuous_sqrt.continuousAt.comp hrad

private lemma eq_singularValues_zero_of_largestSVStep_eq_self {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {σ : ℝ}
    (hσ_ge : A.toEuclideanLin.singularValues 0 ≤ σ)
    (hfix : largestSVStep A σ = σ) :
    σ = A.toEuclideanLin.singularValues 0 := by
  have hsq_ge := singularValues_zero_sq_le_largestSVStep_sq hn hA hσ_ge
  have hrad_nn :
      0 ≤ σ ^ 2 -
        ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
          (((n : ℝ) - 1) / (((n : ℝ) + 1) * σ ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) := by
    rw [largestSVStep_def, Real.sq_sqrt] at hsq_ge
    · exact le_trans (sq_nonneg _) hsq_ge
    · have hsub := largestSVStep_sub_term_le hn hA hσ_ge
      linarith [sq_nonneg (A.toEuclideanLin.singularValues 0)]
  have hsq_eq : largestSVStep A σ ^ 2 = σ ^ 2 := congrArg (fun t : ℝ ↦ t ^ 2) hfix
  rw [largestSVStep_def, Real.sq_sqrt hrad_nn] at hsq_eq
  have hprod_zero :
      ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (((n : ℝ) + 1) * σ ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) = 0 := by
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < ((n : ℝ) + 1) * σ ^ 2 - ‖A‖ ^ 2 :=
    sub_frobenius_norm_sq_pos_of_singularValues_zero_le (by omega) hA hσ_ge
  have hpow_ne :
      (((n : ℝ) - 1) / (((n : ℝ) + 1) * σ ^ 2 - ‖A‖ ^ 2)) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hn1_pos.ne' hden_pos.ne')
  have hnorm_zero :
      ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_right hpow_ne
  have hdet_zero :
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det = 0 :=
    norm_eq_zero.mp hnorm_zero
  have hσ_sq_le : σ ^ 2 ≤ A.toEuclideanLin.singularValues 0 ^ 2 :=
    (singularValues_last_le_of_det_smul_one_sub_eq_zero (by omega : 0 < n) hdet_zero).2
  have hσ_le : σ ≤ A.toEuclideanLin.singularValues 0 :=
    (abs_le_of_sq_le_sq' hσ_sq_le (A.toEuclideanLin.singularValues_nonneg 0)).2
  exact le_antisymm hσ_le hσ_ge

/-- Convergence of the decreasing iteration: for `2 ≤ n`, nonsingular `A`, and `σ_0(A) ≤ a₁`,
`largestSVIter A a₁` converges to `σ_0(A)`. -/
theorem tendsto_largestSVIter {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {a₁ : ℝ}
    (ha₁ : A.toEuclideanLin.singularValues 0 ≤ a₁) :
    Tendsto (largestSVIter A a₁) atTop (nhds (A.toEuclideanLin.singularValues 0)) := by
  have hbdd : BddBelow (Set.range (largestSVIter A a₁)) :=
    ⟨A.toEuclideanLin.singularValues 0, by
      rintro _ ⟨k, rfl⟩
      exact singularValues_zero_le_largestSVIter hn hA ha₁ k⟩
  have htendsto :
      Tendsto (largestSVIter A a₁) atTop (nhds (⨅ k, largestSVIter A a₁ k)) :=
    tendsto_atTop_ciInf (largestSVIter_antitone hn hA ha₁) hbdd
  set σ := ⨅ k, largestSVIter A a₁ k
  have hσ_ge : A.toEuclideanLin.singularValues 0 ≤ σ :=
    le_ciInf fun k ↦ singularValues_zero_le_largestSVIter hn hA ha₁ k
  have hcont : ContinuousAt (largestSVStep A) σ :=
    continuousAt_largestSVStep (by omega) hA hσ_ge
  have htendsto_step :
      Tendsto (fun k ↦ largestSVStep A (largestSVIter A a₁ k)) atTop
        (nhds (largestSVStep A σ)) :=
    hcont.tendsto.comp htendsto
  have htendsto_succ :
      Tendsto (fun k ↦ largestSVStep A (largestSVIter A a₁ k)) atTop (nhds σ) := by
    have hsucc : (fun k ↦ largestSVStep A (largestSVIter A a₁ k)) =
        fun k ↦ largestSVIter A a₁ (k + 1) :=
      funext fun k ↦ (largestSVIter_succ A a₁ k).symm
    rw [hsucc]
    exact (tendsto_add_atTop_iff_nat 1).mpr htendsto
  have hfix : largestSVStep A σ = σ := tendsto_nhds_unique htendsto_step htendsto_succ
  have hσ_eq : σ = A.toEuclideanLin.singularValues 0 :=
    eq_singularValues_zero_of_largestSVStep_eq_self hn hA hσ_ge hfix
  rwa [hσ_eq] at htendsto

/-- Decreasing iterative formula for the largest singular value: for a nonsingular `n × n`
complex matrix `A` (`2 ≤ n`) and `σ_0(A) ≤ a₁`, the sequence `largestSVIter A a₁` satisfies
`σ_0(A) ≤ largestSVIter A a₁ (k + 1) ≤ largestSVIter A a₁ k` for all `k` and converges to
`σ_0(A)`. -/
theorem theorem_2 {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {a₁ : ℝ}
    (ha₁ : A.toEuclideanLin.singularValues 0 ≤ a₁) :
    (∀ k, A.toEuclideanLin.singularValues 0 ≤ largestSVIter A a₁ (k + 1) ∧
      largestSVIter A a₁ (k + 1) ≤ largestSVIter A a₁ k) ∧
    Tendsto (largestSVIter A a₁) atTop (nhds (A.toEuclideanLin.singularValues 0)) :=
  ⟨largestSVIter_mem_Icc hn hA ha₁, tendsto_largestSVIter hn hA ha₁⟩

end Convergence

section FrobeniusInitialization

/-- Strict Frobenius norm upper bound: for a nonsingular `n × n` complex matrix `A` with
`2 ≤ n`, the largest singular value `σ_0(A)` satisfies `σ_0(A) < ‖A‖`. -/
theorem singularValues_zero_lt_frobenius_norm {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    A.toEuclideanLin.singularValues 0 < ‖A‖ := by
  have hm_pos : 0 < n - 1 := by omega
  have hσ1 : 0 < A.toEuclideanLin.singularValues 1 :=
    singularValues_pos_of_isUnit hA ⟨1, by omega⟩
  have hle_tail :
      A.toEuclideanLin.singularValues 1 ^ 2 ≤
        ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues (i.1 + 1) ^ 2 :=
    Finset.single_le_sum
      (f := fun i : Fin (n - 1) ↦ A.toEuclideanLin.singularValues (i.1 + 1) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hm_pos⟩ : Fin (n - 1)))
  have htail_pos :
      0 < ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues (i.1 + 1) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hσ1) hle_tail
  have hsq : A.toEuclideanLin.singularValues 0 ^ 2 < ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_head_add_tail (by omega : 1 ≤ n) A]
    linarith
  exact (abs_lt_of_sq_lt_sq' hsq (norm_nonneg A)).2

/-- Decreasing iterative formula initialized at `a₁ = ‖A‖`: for a nonsingular `n × n` complex
matrix `A` with `2 ≤ n`, `largestSVIter A ‖A‖` decreases monotonically to `σ_0(A)`. -/
theorem largestSVIter_frobenius_norm {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    (∀ k, A.toEuclideanLin.singularValues 0 ≤ largestSVIter A ‖A‖ (k + 1) ∧
      largestSVIter A ‖A‖ (k + 1) ≤ largestSVIter A ‖A‖ k) ∧
    Tendsto (largestSVIter A ‖A‖) atTop (nhds (A.toEuclideanLin.singularValues 0)) :=
  theorem_2 hn hA (singularValues_zero_lt_frobenius_norm hn hA).le

end FrobeniusInitialization

section Witnesses

/-- `witnessMatrix2` satisfies `σ_0(witnessMatrix2) < ‖witnessMatrix2‖`. -/
theorem witnessMatrix2_singularValues_zero_lt_frobenius_norm :
    witnessMatrix2.toEuclideanLin.singularValues 0 < ‖witnessMatrix2‖ :=
  singularValues_zero_lt_frobenius_norm le_rfl witnessMatrix2_det_and_isUnit.2

/-- First iterate `largestSVIter witnessMatrix2 ‖witnessMatrix2‖ 1 = Real.sqrt (17 / 3)`. -/
theorem witnessMatrix2_largestSVIter_one :
    largestSVIter witnessMatrix2 ‖witnessMatrix2‖ 1 = Real.sqrt (17 / 3) := by
  rw [largestSVIter_succ, largestSVIter_zero]
  exact witnessMatrix2_zouBound_linXie_and_largestSVStep.2.2

/-- `witnessMatrix2` satisfies the decreasing convergence theorem from `a₁ = ‖witnessMatrix2‖`. -/
theorem witnessMatrix2_largestSVIter_frobenius_norm :
    (∀ k, witnessMatrix2.toEuclideanLin.singularValues 0 ≤
        largestSVIter witnessMatrix2 ‖witnessMatrix2‖ (k + 1) ∧
      largestSVIter witnessMatrix2 ‖witnessMatrix2‖ (k + 1) ≤
        largestSVIter witnessMatrix2 ‖witnessMatrix2‖ k) ∧
    Tendsto (largestSVIter witnessMatrix2 ‖witnessMatrix2‖) atTop
      (nhds (witnessMatrix2.toEuclideanLin.singularValues 0)) :=
  largestSVIter_frobenius_norm le_rfl witnessMatrix2_det_and_isUnit.2

/-- `witnessMatrix3` satisfies `σ_0(witnessMatrix3) < ‖witnessMatrix3‖`. -/
theorem witnessMatrix3_singularValues_zero_lt_frobenius_norm :
    witnessMatrix3.toEuclideanLin.singularValues 0 < ‖witnessMatrix3‖ :=
  singularValues_zero_lt_frobenius_norm (by omega) witnessMatrix3_det_and_isUnit.2

/-- `witnessMatrix3` satisfies the decreasing convergence theorem from `a₁ = ‖witnessMatrix3‖`. -/
theorem witnessMatrix3_largestSVIter_frobenius_norm :
    (∀ k, witnessMatrix3.toEuclideanLin.singularValues 0 ≤
        largestSVIter witnessMatrix3 ‖witnessMatrix3‖ (k + 1) ∧
      largestSVIter witnessMatrix3 ‖witnessMatrix3‖ (k + 1) ≤
        largestSVIter witnessMatrix3 ‖witnessMatrix3‖ k) ∧
    Tendsto (largestSVIter witnessMatrix3 ‖witnessMatrix3‖) atTop
      (nhds (witnessMatrix3.toEuclideanLin.singularValues 0)) :=
  largestSVIter_frobenius_norm (by omega) witnessMatrix3_det_and_isUnit.2

end Witnesses

end Papers.arxiv_2204_01033

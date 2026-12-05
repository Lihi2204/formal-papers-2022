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
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Equality Characterization and Increasing Iteration for the Smallest Singular Value

Formalization of Proposition 1, Equation (1), Theorem 1, and Corollary 1 from Shun Xu, *Two
iterative formulas of largest and smallest singular value of nonsingular matrices*
(`arXiv:2204.01033`, `document.tex`).

## Main declarations

- Equality characterization of the Lin–Xie lower bound: `proposition_1`,
  `proposition_1_iff_eq_zero`.
- Step upper and lower bounds: `sub_mul_sq_pos_of_le_singularValues_last`,
  `smallestSVStep_sq_le_singularValues_last_sq`, `smallestSVStep_le_singularValues_last`,
  `le_smallestSVStep`.
- Monotone convergence of the iterative sequence:
  `smallestSVIter_mem_Icc`, `smallestSVIter_monotone`, `smallestSVIter_le_singularValues_last`,
  `tendsto_smallestSVIter`, `theorem_1`, `corollary_1`.
- Non-degenerate concrete witnesses: `equalTopWitness3`,
  `equalTopWitness3_isUnit_and_singularValues`, `equalTopWitness3_linXieBound_eq_one`,
  `witnessMatrix3_corollary_1`.

## Source correspondence

- `document.tex`, lines 77–137: Proposition 1.
- `document.tex`, lines 139–202: Equation (1) and
  Theorem 1.
- `document.tex`, lines 206–219: Corollary 1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_01033

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

section Proposition1

/-- For a nonsingular $n \times n$ complex matrix $A$ with $2 \le n$, the Lin–Xie lower bound
`linXieBound A` equals the smallest singular value $\sigma_{n-1}(A)$ if and only if the first
$n - 1$ singular values $\sigma_0(A), \dots, \sigma_{n-2}(A)$ are all equal. -/
theorem proposition_1 {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    linXieBound A = A.toEuclideanLin.singularValues (n - 1) ↔
      ∀ i j : Fin (n - 1),
        A.toEuclideanLin.singularValues i = A.toEuclideanLin.singularValues j := by
  have hσ_last_pos : 0 < A.toEuclideanLin.singularValues (n - 1) :=
    singularValues_pos_of_isUnit hA ⟨n - 1, by omega⟩
  have hm_pos : 0 < n - 1 := by omega
  have hm_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hm_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  constructor
  · intro heq
    have hmem := (isLeast_linXieBound hn hA).1
    rw [heq, mem_linXieSolutionSet_iff] at hmem
    have hsol := hmem.2
    rw [frobenius_norm_sq_eq_init_add_last (by omega) A, add_sub_cancel_right,
      norm_det_sq_eq_init_mul_last (by omega) A] at hsol
    have hσ_sq_ne : A.toEuclideanLin.singularValues (n - 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 hσ_last_pos.ne'
    have hcancel :
        (∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) ^ (n - 1) =
          (∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) *
            ((n : ℝ) - 1) ^ (n - 1) := by
      apply mul_left_cancel₀ hσ_sq_ne
      calc
        A.toEuclideanLin.singularValues (n - 1) ^ 2 *
            (∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) ^ (n - 1)
          = (∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) *
              A.toEuclideanLin.singularValues (n - 1) ^ 2 * ((n : ℝ) - 1) ^ (n - 1) := hsol
        _ = A.toEuclideanLin.singularValues (n - 1) ^ 2 *
              ((∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) *
                ((n : ℝ) - 1) ^ (n - 1)) := by ring
    have hamgm_eq :
        ∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 =
          ((∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) /
            ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
      rw [hm_real, div_pow, hcancel, mul_div_cancel_right₀ _ (pow_ne_zero _ hm_ne)]
    have hsq_eq :=
      (prod_eq_sum_div_card_pow_iff hm_pos (fun _ ↦ sq_nonneg _)).mp hamgm_eq
    intro i j
    exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg _)
      (A.toEuclideanLin.singularValues_nonneg _)).mp (hsq_eq i j)
  · intro hall
    let i₀ : Fin (n - 1) := ⟨0, hm_pos⟩
    set c : ℝ := A.toEuclideanLin.singularValues i₀
    have hsum :
        ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 = ((n : ℝ) - 1) * c ^ 2 := by
      have hterm : ∀ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 = c ^ 2 := fun i ↦ by
        rw [hall i i₀]
      simp [hterm, hm_real]
    have hprod :
        ∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 = (c ^ 2) ^ (n - 1) := by
      have hterm : ∀ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 = c ^ 2 := fun i ↦ by
        rw [hall i i₀]
      simp [hterm]
    have hmem : A.toEuclideanLin.singularValues (n - 1) ∈ linXieSolutionSet A := by
      rw [mem_linXieSolutionSet_iff]
      refine ⟨hσ_last_pos, ?_⟩
      rw [frobenius_norm_sq_eq_init_add_last (by omega) A, add_sub_cancel_right,
        norm_det_sq_eq_init_mul_last (by omega) A, hsum, hprod, mul_pow]
      ring
    exact (eq_linXieBound_of_isLeast hn hA
      (isLeast_of_mem_linXieSolutionSet_le hn hA hmem le_rfl)).symm

/-- Equivalent formulation of Proposition 1 comparing the first $n - 1$ singular values against
the largest singular value $\sigma_0(A)$. -/
theorem proposition_1_iff_eq_zero {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) :
    linXieBound A = A.toEuclideanLin.singularValues (n - 1) ↔
      ∀ i : Fin (n - 1),
        A.toEuclideanLin.singularValues i = A.toEuclideanLin.singularValues 0 := by
  rw [proposition_1 hn hA]
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  exact ⟨fun h i ↦ h i i₀, fun h i j ↦ (h i).trans (h j).symm⟩

end Proposition1

section StepInequalities

/-- For any nonsingular $n \times n$ complex matrix $A$ ($2 \le n$) and any
$\lambda \le \sigma_{n-1}(A)^2$, the iteration denominator $\|A\|_F^2 - (n - 1)\lambda$ is at
least $\sigma_{n-1}(A)^2 > 0$. -/
theorem sub_mul_sq_pos_of_le_singularValues_last {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {lam : ℝ}
    (hlam : lam ≤ A.toEuclideanLin.singularValues (n - 1) ^ 2) :
    0 < ‖A‖ ^ 2 - ((n : ℝ) - 1) * lam := by
  have hm_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hσ_last_pos : 0 < A.toEuclideanLin.singularValues (n - 1) :=
    singularValues_pos_of_isUnit hA ⟨n - 1, by omega⟩
  have hsum_ge :
      ((n : ℝ) - 1) * lam ≤ ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 := by
    have hcard : ((n : ℝ) - 1) * lam = ∑ _ : Fin (n - 1), lam := by
      simp [hm_real]
    rw [hcard]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hge : A.toEuclideanLin.singularValues (n - 1) ≤ A.toEuclideanLin.singularValues i :=
      singularValues_init_ge_last (by omega) A i
    have hsq : A.toEuclideanLin.singularValues (n - 1) ^ 2 ≤
        A.toEuclideanLin.singularValues i ^ 2 :=
      sq_le_sq' (by linarith) hge
    exact le_trans hlam hsq
  rw [frobenius_norm_sq_eq_init_add_last (by omega) A]
  linarith [sq_pos_of_pos hσ_last_pos]

/-- Squared step upper bound: for any nonsingular $n \times n$ complex matrix $A$ ($2 \le n$)
and $\lambda \le \sigma_{n-1}(A)^2$,
$\lambda + |\det(\lambda I_n - A^H A)| \left(\frac{n - 1}{\|A\|_F^2 - (n - 1)\lambda}\right)^{n - 1}
\le \sigma_{n-1}(A)^2$. -/
theorem smallestSVStep_sq_le_singularValues_last_sq {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {lam : ℝ}
    (hlam : lam ≤ A.toEuclideanLin.singularValues (n - 1) ^ 2) :
    lam + ‖((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
      (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * lam)) ^ (n - 1) ≤
      A.toEuclideanLin.singularValues (n - 1) ^ 2 := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · have hdet0 :
        (((A.toEuclideanLin.singularValues (n - 1) ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det = 0 :=
      (det_smul_one_sub_conjTranspose_mul_self_eq_zero_iff A _).mpr ⟨⟨n - 1, by omega⟩, rfl⟩
    simp only [hdet0, norm_zero, zero_mul, add_zero, le_rfl]
  · set σ_last := A.toEuclideanLin.singularValues (n - 1)
    set D := ‖A‖ ^ 2 - ((n : ℝ) - 1) * lam
    have hD_pos : 0 < D := sub_mul_sq_pos_of_le_singularValues_last hn hA hlam
    have hm_pos : 0 < n - 1 := by omega
    have hm_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hterm_pos : ∀ i : Fin (n - 1), 0 < A.toEuclideanLin.singularValues i ^ 2 - lam := by
      intro i
      have hge : σ_last ≤ A.toEuclideanLin.singularValues i :=
        singularValues_init_ge_last (by omega) A i
      have hsq : σ_last ^ 2 ≤ A.toEuclideanLin.singularValues i ^ 2 :=
        sq_le_sq' (by linarith [A.toEuclideanLin.singularValues_nonneg (n - 1)]) hge
      linarith
    have hdet_eq :
        ‖((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ =
          (∏ i : Fin (n - 1), (A.toEuclideanLin.singularValues i ^ 2 - lam)) *
            (σ_last ^ 2 - lam) := by
      rw [norm_det_smul_one_sub_conjTranspose_mul_self A lam,
        prod_fin_eq_prod_init_mul_last (by omega)]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [abs_sub_comm, abs_of_pos (hterm_pos i)]
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    have hamgm := prod_le_sum_div_card_pow hm_pos
      (f := fun i : Fin (n - 1) ↦ A.toEuclideanLin.singularValues i ^ 2 - lam)
      (fun i ↦ (hterm_pos i).le)
    have hsum_le :
        (∑ i : Fin (n - 1), (A.toEuclideanLin.singularValues i ^ 2 - lam)) /
          ((n - 1 : ℕ) : ℝ) ≤ D / ((n : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hm_real]
      have hinit :
          ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 = ‖A‖ ^ 2 - σ_last ^ 2 := by
        rw [frobenius_norm_sq_eq_init_add_last (by omega) A, add_sub_cancel_right]
      rw [hinit]
      exact div_le_div_of_nonneg_right (by dsimp [D]; linarith [sq_nonneg σ_last]) hn1_pos.le
    have hsum_nonneg :
        0 ≤ (∑ i : Fin (n - 1), (A.toEuclideanLin.singularValues i ^ 2 - lam)) /
          ((n - 1 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ (hterm_pos i).le) (by positivity)
    have hprod_le :
        ∏ i : Fin (n - 1), (A.toEuclideanLin.singularValues i ^ 2 - lam) ≤
          (D / ((n : ℝ) - 1)) ^ (n - 1) :=
      le_trans hamgm (pow_le_pow_left₀ hsum_nonneg hsum_le _)
    have hfac_nonneg : 0 ≤ (((n : ℝ) - 1) / D) ^ (n - 1) :=
      pow_nonneg (div_nonneg hn1_pos.le hD_pos.le) _
    have hcancel :
        (D / ((n : ℝ) - 1)) ^ (n - 1) * (((n : ℝ) - 1) / D) ^ (n - 1) = 1 := by
      rw [← mul_pow]
      have h1 : (D / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / D) = 1 := by
        field_simp [hD_pos.ne', hn1_pos.ne']
      rw [h1, one_pow]
    have hbound :
        ‖((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
          (((n : ℝ) - 1) / D) ^ (n - 1) ≤ σ_last ^ 2 - lam := by
      calc
        ‖((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
            (((n : ℝ) - 1) / D) ^ (n - 1)
          = (∏ i : Fin (n - 1), (A.toEuclideanLin.singularValues i ^ 2 - lam)) *
              (σ_last ^ 2 - lam) * (((n : ℝ) - 1) / D) ^ (n - 1) := by rw [hdet_eq]
        _ ≤ (D / ((n : ℝ) - 1)) ^ (n - 1) * (σ_last ^ 2 - lam) *
              (((n : ℝ) - 1) / D) ^ (n - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hprod_le (sub_nonneg.mpr hlt.le)) hfac_nonneg
        _ = ((D / ((n : ℝ) - 1)) ^ (n - 1) * (((n : ℝ) - 1) / D) ^ (n - 1)) *
              (σ_last ^ 2 - lam) := by ring
        _ = σ_last ^ 2 - lam := by rw [hcancel, one_mul]
    linarith

/-- Step upper bound: if $0 \le x \le \sigma_{n-1}(A)$ for a nonsingular $n \times n$ complex
matrix $A$ ($2 \le n$), then `smallestSVStep A x ≤ σ_{n-1}(A)`. -/
theorem smallestSVStep_le_singularValues_last {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ A.toEuclideanLin.singularValues (n - 1)) :
    smallestSVStep A x ≤ A.toEuclideanLin.singularValues (n - 1) := by
  rw [smallestSVStep_def]
  refine Real.sqrt_le_iff.mpr ⟨A.toEuclideanLin.singularValues_nonneg _, ?_⟩
  exact smallestSVStep_sq_le_singularValues_last_sq hn hA (sq_le_sq' (by linarith) hx)

/-- Each iteration step is non-decreasing on `[0, σ_{n-1}(A)]`: if $0 \le x \le \sigma_{n-1}(A)$,
then $x \le \text{smallestSVStep } A\,x$. -/
theorem le_smallestSVStep {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ A.toEuclideanLin.singularValues (n - 1)) :
    x ≤ smallestSVStep A x := by
  rw [smallestSVStep_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hD_pos : 0 < ‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2 :=
    sub_mul_sq_pos_of_le_singularValues_last hn hA (sq_le_sq' (by linarith) hx)
  have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hterm_nonneg :
      0 ≤ ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2)) ^ (n - 1) := by
    positivity
  linarith

end StepInequalities

section Theorem1AndCorollary1

/-- Invariant bounds along the smallest-singular-value iteration: if
$0 < a_1 \le \sigma_{n-1}(A)$, then $0 < a_k \le a_{k+1} \le \sigma_{n-1}(A)$ for every
$k \in \mathbb{N}$. -/
theorem smallestSVIter_mem_Icc {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    {a₁ : ℝ} (ha₁_pos : 0 < a₁) (ha₁_le : a₁ ≤ A.toEuclideanLin.singularValues (n - 1))
    (k : ℕ) :
    0 < smallestSVIter A a₁ k ∧
      smallestSVIter A a₁ k ≤ smallestSVIter A a₁ (k + 1) ∧
      smallestSVIter A a₁ (k + 1) ≤ A.toEuclideanLin.singularValues (n - 1) := by
  induction k with
  | zero =>
    rw [smallestSVIter_zero, smallestSVIter_succ, smallestSVIter_zero]
    exact ⟨ha₁_pos, le_smallestSVStep hn hA ha₁_pos.le ha₁_le,
      smallestSVStep_le_singularValues_last hn hA ha₁_pos.le ha₁_le⟩
  | succ k ih =>
    rcases ih with ⟨hk_pos, hk_le, hk1_le⟩
    have hx_pos : 0 < smallestSVIter A a₁ (k + 1) := lt_of_lt_of_le hk_pos hk_le
    rw [smallestSVIter_succ A a₁ (k + 1)]
    exact ⟨hx_pos, le_smallestSVStep hn hA hx_pos.le hk1_le,
      smallestSVStep_le_singularValues_last hn hA hx_pos.le hk1_le⟩

/-- The smallest-singular-value iteration sequence is monotone increasing when
$0 < a_1 \le \sigma_{n-1}(A)$. -/
theorem smallestSVIter_monotone {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    {a₁ : ℝ} (ha₁_pos : 0 < a₁) (ha₁_le : a₁ ≤ A.toEuclideanLin.singularValues (n - 1)) :
    Monotone (smallestSVIter A a₁) :=
  monotone_nat_of_le_succ fun k ↦ (smallestSVIter_mem_Icc hn hA ha₁_pos ha₁_le k).2.1

/-- Every iterate of `smallestSVIter A a₁` is bounded above by $\sigma_{n-1}(A)$ when
$0 < a_1 \le \sigma_{n-1}(A)$. -/
theorem smallestSVIter_le_singularValues_last {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {a₁ : ℝ} (ha₁_pos : 0 < a₁)
    (ha₁_le : a₁ ≤ A.toEuclideanLin.singularValues (n - 1)) (k : ℕ) :
    smallestSVIter A a₁ k ≤ A.toEuclideanLin.singularValues (n - 1) := by
  cases k with
  | zero =>
    rw [smallestSVIter_zero]
    exact ha₁_le
  | succ k => exact (smallestSVIter_mem_Icc hn hA ha₁_pos ha₁_le k).2.2

private lemma continuousOn_smallestSVStep {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) :
    ContinuousOn (smallestSVStep A)
      (Set.Icc 0 (A.toEuclideanLin.singularValues (n - 1))) := by
  let g : ℝ → ℝ := fun x ↦
    Real.sqrt (x ^ 2 +
      (∏ i : Fin n, |x ^ 2 - A.toEuclideanLin.singularValues i ^ 2|) *
        (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2)) ^ (n - 1))
  have hcongr : Set.EqOn (smallestSVStep A) g
      (Set.Icc 0 (A.toEuclideanLin.singularValues (n - 1))) := by
    intro x _
    rw [smallestSVStep_def, norm_det_smul_one_sub_conjTranspose_mul_self A (x ^ 2)]
  refine ContinuousOn.congr ?_ hcongr
  have hsq : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
  have hprod :
      Continuous (fun x : ℝ ↦ ∏ i : Fin n, |x ^ 2 - A.toEuclideanLin.singularValues i ^ 2|) := by
    refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun a s ha ih ↦ ?_
    simp only [Finset.prod_insert ha]
    exact ((hsq.sub continuous_const).abs).mul ih
  have hden_cont : Continuous (fun x : ℝ ↦ ‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2) :=
    continuous_const.sub (continuous_const.mul hsq)
  have hden_ne : ∀ x ∈ Set.Icc 0 (A.toEuclideanLin.singularValues (n - 1)),
      ‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2 ≠ 0 := by
    intro x hx
    exact (sub_mul_sq_pos_of_le_singularValues_last hn hA
      (sq_le_sq' (by linarith [hx.1, A.toEuclideanLin.singularValues_nonneg (n - 1)]) hx.2)).ne'
  have hquot :
      ContinuousOn (fun x : ℝ ↦ ((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2))
        (Set.Icc 0 (A.toEuclideanLin.singularValues (n - 1))) :=
    ContinuousOn.div continuousOn_const hden_cont.continuousOn hden_ne
  exact (hsq.continuousOn.add (hprod.continuousOn.mul (hquot.pow (n - 1)))).sqrt

/-- Convergence of the increasing iteration: for a nonsingular $n \times n$ complex matrix $A$
($2 \le n$) and any $0 < a_1 \le \sigma_{n-1}(A)$, `smallestSVIter A a₁` converges to the smallest
singular value $\sigma_{n-1}(A)$. -/
theorem tendsto_smallestSVIter {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    {a₁ : ℝ} (ha₁_pos : 0 < a₁) (ha₁_le : a₁ ≤ A.toEuclideanLin.singularValues (n - 1)) :
    Tendsto (smallestSVIter A a₁) atTop
      (nhds (A.toEuclideanLin.singularValues (n - 1))) := by
  set u := smallestSVIter A a₁
  set σ_last := A.toEuclideanLin.singularValues (n - 1)
  have hmono : Monotone u := smallestSVIter_monotone hn hA ha₁_pos ha₁_le
  have hbdd : BddAbove (Set.range u) :=
    ⟨σ_last, Set.forall_mem_range.mpr (smallestSVIter_le_singularValues_last hn hA ha₁_pos ha₁_le)⟩
  set σ := ⨆ k, u k
  have htends : Tendsto u atTop (nhds σ) := tendsto_atTop_ciSup hmono hbdd
  have hσ_ge : a₁ ≤ σ := by
    simpa [u, smallestSVIter_zero] using le_ciSup hbdd 0
  have hσ_le : σ ≤ σ_last :=
    ciSup_le (smallestSVIter_le_singularValues_last hn hA ha₁_pos ha₁_le)
  have hσ_pos : 0 < σ := lt_of_lt_of_le ha₁_pos hσ_ge
  have hσ_mem : σ ∈ Set.Icc 0 σ_last := ⟨hσ_pos.le, hσ_le⟩
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Icc 0 σ_last := fun k ↦
    ⟨(smallestSVIter_nonneg A ha₁_pos.le k),
      smallestSVIter_le_singularValues_last hn hA ha₁_pos ha₁_le k⟩
  have htends_succ : Tendsto (fun k ↦ u (k + 1)) atTop (nhds σ) :=
    (tendsto_add_atTop_iff_nat 1).mpr htends
  have hcont_at : ContinuousWithinAt (smallestSVStep A) (Set.Icc 0 σ_last) σ :=
    continuousOn_smallestSVStep hn hA σ hσ_mem
  have htends_step : Tendsto (fun k ↦ smallestSVStep A (u k)) atTop (nhds (smallestSVStep A σ)) :=
    hcont_at.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htends
        (Eventually.of_forall hu_mem))
  have hstep_eq : smallestSVStep A σ = σ := by
    have hfun : (fun k ↦ u (k + 1)) = (fun k ↦ smallestSVStep A (u k)) :=
      funext fun k ↦ smallestSVIter_succ A a₁ k
    rw [hfun] at htends_succ
    exact tendsto_nhds_unique htends_step htends_succ
  rw [smallestSVStep_def] at hstep_eq
  have hD_pos : 0 < ‖A‖ ^ 2 - ((n : ℝ) - 1) * σ ^ 2 :=
    sub_mul_sq_pos_of_le_singularValues_last hn hA (sq_le_sq' (by linarith) hσ_le)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hfac_pos :
      0 < (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * σ ^ 2)) ^ (n - 1) := by
    positivity
  have hsq_eq :
      σ ^ 2 +
        ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
          (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * σ ^ 2)) ^ (n - 1) = σ ^ 2 := by
    have hnonneg :
        0 ≤ σ ^ 2 +
          ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
            (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * σ ^ 2)) ^ (n - 1) := by
      positivity
    calc
      σ ^ 2 +
          ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
            (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * σ ^ 2)) ^ (n - 1)
        = (Real.sqrt (σ ^ 2 +
            ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
              (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * σ ^ 2)) ^ (n - 1))) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
      _ = σ ^ 2 := by rw [hstep_eq]
  have hprod0 :
      ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * σ ^ 2)) ^ (n - 1) = 0 := by
    linarith
  have hnorm0 :
      ‖(((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ = 0 :=
    (mul_eq_zero.mp hprod0).resolve_right hfac_pos.ne'
  have hdet0 :
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det = 0 :=
    norm_eq_zero.mp hnorm0
  have hlast_sq_le : σ_last ^ 2 ≤ σ ^ 2 :=
    (singularValues_last_le_of_det_smul_one_sub_eq_zero (by omega) hdet0).1
  have hlast_le : σ_last ≤ σ :=
    (abs_le_of_sq_le_sq' hlast_sq_le hσ_pos.le).2
  have hσ_eq : σ = σ_last := le_antisymm hσ_le hlast_le
  rwa [hσ_eq] at htends

/-- Increasing iterative formula for the smallest singular value: let $A \in M_n(\mathbb{C})$
($2 \le n$) be nonsingular and $0 < a_1 \le \sigma_{n-1}(A)$. Then the sequence defined by
$a_{k+1} = \text{smallestSVStep } A\,a_k$ satisfies $\sigma_{n-1}(A) \ge a_{k+1} \ge a_k > 0$
for all $k$ and $\lim_{k \to \infty} a_k = \sigma_{n-1}(A)$. -/
theorem theorem_1 {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    {a₁ : ℝ} (ha₁_pos : 0 < a₁) (ha₁_le : a₁ ≤ A.toEuclideanLin.singularValues (n - 1)) :
    (∀ k : ℕ, 0 < smallestSVIter A a₁ k ∧
        smallestSVIter A a₁ k ≤ smallestSVIter A a₁ (k + 1) ∧
        smallestSVIter A a₁ (k + 1) ≤ A.toEuclideanLin.singularValues (n - 1)) ∧
      Tendsto (smallestSVIter A a₁) atTop
        (nhds (A.toEuclideanLin.singularValues (n - 1))) :=
  ⟨smallestSVIter_mem_Icc hn hA ha₁_pos ha₁_le,
    tendsto_smallestSVIter hn hA ha₁_pos ha₁_le⟩

/-- Initializing the smallest-singular-value iteration at the Lin–Xie lower bound
$a_1 = a$ (`linXieBound A`) yields a monotonically increasing sequence bounded below by $a > 0$
and converging to $\sigma_{n-1}(A)$. -/
theorem corollary_1 {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    (∀ k : ℕ, 0 < linXieBound A ∧
        linXieBound A ≤ smallestSVIter A (linXieBound A) k ∧
        smallestSVIter A (linXieBound A) k ≤ smallestSVIter A (linXieBound A) (k + 1) ∧
        smallestSVIter A (linXieBound A) (k + 1) ≤ A.toEuclideanLin.singularValues (n - 1)) ∧
      Tendsto (smallestSVIter A (linXieBound A)) atTop
        (nhds (A.toEuclideanLin.singularValues (n - 1))) := by
  have ha_pos : 0 < linXieBound A := linXieBound_pos hn hA
  have ha_le : linXieBound A ≤ A.toEuclideanLin.singularValues (n - 1) :=
    linXieBound_le_singularValues_last hn hA
  have hmono := smallestSVIter_monotone hn hA ha_pos ha_le
  obtain ⟨hbounds, htends⟩ := theorem_1 hn hA ha_pos ha_le
  refine ⟨fun k ↦ ?_, htends⟩
  obtain ⟨_, hk_le, hk1_le⟩ := hbounds k
  have h0_le : linXieBound A ≤ smallestSVIter A (linXieBound A) k := by
    simpa [smallestSVIter_zero] using hmono (Nat.zero_le k)
  exact ⟨ha_pos, h0_le, hk_le, hk1_le⟩

end Theorem1AndCorollary1

section Witnesses

/-- Non-scalar `3 × 3` diagonal witness `diag(3, 3, 1)` realizing the equality case
$\sigma_0 = \sigma_1 = 3 > \sigma_2 = 1$ of Proposition 1. -/
def equalTopWitness3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(3 : ℂ), 3, 1]

/-- `equalTopWitness3` is nonsingular and has singular values `3, 3, 1`. -/
theorem equalTopWitness3_isUnit_and_singularValues :
    IsUnit equalTopWitness3 ∧
      equalTopWitness3.toEuclideanLin.singularValues 0 = 3 ∧
      equalTopWitness3.toEuclideanLin.singularValues 1 = 3 ∧
      equalTopWitness3.toEuclideanLin.singularValues 2 = 1 := by
  have hdet : equalTopWitness3.det = 9 := by
    simp [equalTopWitness3, Fin.prod_univ_three]
    norm_num
  have hunit : IsUnit equalTopWitness3 := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    norm_num
  have hsv : ∀ k : Fin 3,
      equalTopWitness3.toEuclideanLin.singularValues k = ‖(![(3 : ℂ), 3, 1] k)‖ := by
    intro k
    let e := EuclideanSpace.basisFun (Fin 3) ℂ
    have hlin : equalTopWitness3.toEuclideanLin =
        Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal ![(3 : ℂ), 3, 1]) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rfl
    rw [hlin]
    refine Matrix.singularValues_toLin_diagonal e ![(3 : ℂ), 3, 1] (Equiv.refl (Fin 3)) ?_ k
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨hunit, ?_, ?_, ?_⟩
  · simpa using hsv 0
  · simpa using hsv 1
  · simpa using hsv 2

/-- By Proposition 1, the Lin–Xie lower bound on `equalTopWitness3` equals its smallest singular
value `1`. -/
theorem equalTopWitness3_linXieBound_eq_one :
    linXieBound equalTopWitness3 = 1 := by
  obtain ⟨hunit, h0, h1, h2⟩ := equalTopWitness3_isUnit_and_singularValues
  have hpro := (proposition_1 (by omega : 2 ≤ 3) hunit).mpr (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1])
  simpa [h2] using hpro

/-- Corollary 1 instantiated on the non-degenerate `3 × 3` benchmark matrix `witnessMatrix3`:
the iteration initialized at `linXieBound witnessMatrix3` converges monotonically to
`witnessMatrix3.toEuclideanLin.singularValues 2`. -/
theorem witnessMatrix3_corollary_1 :
    (∀ k : ℕ, 0 < linXieBound witnessMatrix3 ∧
        linXieBound witnessMatrix3 ≤ smallestSVIter witnessMatrix3 (linXieBound witnessMatrix3) k ∧
        smallestSVIter witnessMatrix3 (linXieBound witnessMatrix3) k ≤
          smallestSVIter witnessMatrix3 (linXieBound witnessMatrix3) (k + 1) ∧
        smallestSVIter witnessMatrix3 (linXieBound witnessMatrix3) (k + 1) ≤
          witnessMatrix3.toEuclideanLin.singularValues 2) ∧
      Tendsto (smallestSVIter witnessMatrix3 (linXieBound witnessMatrix3)) atTop
        (nhds (witnessMatrix3.toEuclideanLin.singularValues 2)) :=
  corollary_1 (by omega : 2 ≤ 3) witnessMatrix3_det_and_isUnit.2

end Witnesses

end Papers.arxiv_2204_01033

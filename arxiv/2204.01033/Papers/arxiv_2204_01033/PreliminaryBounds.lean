module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shun Xu, "Two iterative formulas of largest and smallest singular value of nonsingular matrices",
arXiv:2204.01033, https://arxiv.org/abs/2204.01033. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2204_01033.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Preliminary Bounds for Smallest Singular Value Estimates

Index-splitting identities, AM-GM inequalities on `Fin m`, monotonicity of the Lin–Xie polynomial,
and the classical Yu–Gu (1997), Zou (2012), and Lin–Xie (2021) singular value lower bounds for
nonsingular complex matrices (`arXiv:2204.01033`).

## Main declarations

- `Fin` index splitting and singular value helpers: `sum_fin_eq_sum_init_add_last`,
  `prod_fin_eq_prod_init_mul_last`, `sum_fin_eq_head_add_sum_tail`,
  `prod_fin_eq_head_mul_prod_tail`, `singularValues_init_ge_last`, `singularValues_tail_le_zero`,
  `frobenius_norm_sq_eq_init_add_last`, `frobenius_norm_sq_eq_head_add_tail`,
  `norm_det_sq_eq_init_mul_last`.
- AM-GM inequalities on `Fin m`: `prod_le_sum_div_card_pow`, `prod_eq_sum_div_card_pow_iff`.
- Lin–Xie polynomial and monotonicity: `linXiePoly`, `linXiePoly_def`,
  `frobenius_norm_pos_of_isUnit`, `sq_singularValues_last_le_frobenius_div`,
  `linXiePoly_strictMonoOn`.
- Classical lower bounds and least-solution characterization: `yuGuBound_pos`,
  `yuGuBound_lt_singularValues_last`, `yuGuBound_lt_zouBound`, `zouBound_lt_singularValues_last`,
  `exists_mem_linXieSolutionSet_between`, `isLeast_of_mem_linXieSolutionSet_le`,
  `existsUnique_isLeast_linXieSolutionSet`, `isLeast_linXieBound`, `eq_linXieBound_of_isLeast`,
  `linXieBound_pos`, `zouBound_lt_linXieBound`, `linXieBound_le_singularValues_last`,
  `linXieBound_chain`.

## Source correspondence

- `document.tex`, lines 48–76: Yu–Gu lower bound $l$, Zou lower
  bound $l_0$, Lin–Xie lower bound $a$, and the comparison chain
  $\sigma_n \ge a > l_0 > l > 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_01033

open Matrix
open scoped Matrix.Norms.Frobenius

section FinSplittingAndSingularValues

/-- Splitting a finite sum over `Fin n` (for `1 ≤ n`) into its first `n - 1` terms and its
last term. -/
theorem sum_fin_eq_sum_init_add_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = (∑ i : Fin (n - 1), f ⟨i.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => exact Fin.sum_univ_castSucc f

/-- Splitting a finite product over `Fin n` (for `1 ≤ n`) into its first `n - 1` factors and
its last factor. -/
theorem prod_fin_eq_prod_init_mul_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∏ i : Fin n, f i = (∏ i : Fin (n - 1), f ⟨i.1, by omega⟩) * f ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => exact Fin.prod_univ_castSucc f

/-- Splitting a finite sum over `Fin n` (for `1 ≤ n`) into its leading term and its remaining
`n - 1` terms. -/
theorem sum_fin_eq_head_add_sum_tail {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ i : Fin (n - 1), f ⟨i.1 + 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => exact Fin.sum_univ_succ f

/-- Splitting a finite product over `Fin n` (for `1 ≤ n`) into its leading factor and its
remaining `n - 1` factors. -/
theorem prod_fin_eq_head_mul_prod_tail {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∏ i : Fin n, f i = f ⟨0, by omega⟩ * ∏ i : Fin (n - 1), f ⟨i.1 + 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => exact Fin.prod_univ_succ f

/-- Every singular value among the first `n - 1` indices is at least the smallest singular value
`σ_{n-1}(A)` when `1 ≤ n`. -/
theorem singularValues_init_ge_last {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin (n - 1)) :
    A.toEuclideanLin.singularValues (n - 1) ≤ A.toEuclideanLin.singularValues i := by
  cases n with
  | zero => omega
  | succ m => exact A.toEuclideanLin.singularValues_antitone i.isLt.le

/-- Every singular value at index `i + 1` is at most the largest singular value `σ_0(A)`. -/
theorem singularValues_tail_le_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n - 1)) :
    A.toEuclideanLin.singularValues (i.1 + 1) ≤ A.toEuclideanLin.singularValues 0 :=
  A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)

/-- Squared Frobenius norm of an `n × n` complex matrix (`1 ≤ n`) decomposed into the first
`n - 1` squared singular values plus the smallest squared singular value. -/
theorem frobenius_norm_sq_eq_init_add_last {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = (∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) +
      A.toEuclideanLin.singularValues (n - 1) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_singularValues, sum_fin_eq_sum_init_add_last hn]

/-- Squared Frobenius norm of an `n × n` complex matrix (`1 ≤ n`) decomposed into the largest
squared singular value plus the remaining `n - 1` squared singular values. -/
theorem frobenius_norm_sq_eq_head_add_tail {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = A.toEuclideanLin.singularValues 0 ^ 2 +
      ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues (i.1 + 1) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_singularValues, sum_fin_eq_head_add_sum_tail hn]

/-- Squared modulus of the determinant of an `n × n` complex matrix (`1 ≤ n`) decomposed into
the product of the first `n - 1` squared singular values and the smallest squared singular value.
-/
theorem norm_det_sq_eq_init_mul_last {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ^ 2 = (∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) *
      A.toEuclideanLin.singularValues (n - 1) ^ 2 := by
  rw [← prod_singularValues_eq_norm_det_complex, ← Finset.prod_pow,
    prod_fin_eq_prod_init_mul_last hn]

end FinSplittingAndSingularValues

section AmGm

private lemma prod_rpow_inv_pow {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    (∏ i : Fin m, f i ^ (m : ℝ)⁻¹) ^ m = ∏ i : Fin m, f i := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (hf i), inv_mul_cancel₀ hm_ne,
    Real.rpow_one]

private lemma sum_inv_mul_eq_div {m : ℕ} (f : Fin m → ℝ) :
    ∑ i : Fin m, (m : ℝ)⁻¹ * f i = (∑ i : Fin m, f i) / m := by
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- AM-GM inequality on `Fin m` (`0 < m`): the product of `m` nonnegative real numbers is at
most the `m`-th power of their arithmetic mean. -/
theorem prod_le_sum_div_card_pow {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∏ i : Fin m, f i ≤ ((∑ i : Fin m, f i) / m) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin m ↦ (m : ℝ)⁻¹) f
    (fun _ _ ↦ by positivity)
    (by simp [hm_pos.ne'])
    (fun i _ ↦ hf i)
  rw [sum_inv_mul_eq_div] at hamgm
  have hprod_nn : 0 ≤ ∏ i : Fin m, f i ^ (m : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hf i) _
  calc
    ∏ i : Fin m, f i = (∏ i : Fin m, f i ^ (m : ℝ)⁻¹) ^ m := (prod_rpow_inv_pow hm hf).symm
    _ ≤ ((∑ i : Fin m, f i) / m) ^ m := pow_le_pow_left₀ hprod_nn hamgm m

/-- Equality case of AM-GM on `Fin m` (`0 < m`): equality holds if and only if all `m`
nonnegative numbers are equal. -/
theorem prod_eq_sum_div_card_pow_iff {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∏ i : Fin m, f i = ((∑ i : Fin m, f i) / m) ^ m ↔ ∀ i j : Fin m, f i = f j := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hprod_nn : 0 ≤ ∏ i : Fin m, f i ^ (m : ℝ)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hf i) _
  have hsum_nn : 0 ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * f i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hf i)
  rw [← prod_rpow_inv_pow hm hf, ← sum_inv_mul_eq_div, pow_left_inj₀ hprod_nn hsum_nn hm.ne']
  rw [Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
    (fun _ : Fin m ↦ (m : ℝ)⁻¹) f
    (fun _ _ ↦ by positivity)
    (by simp [hm_pos.ne'])
    (fun i _ ↦ hf i)]
  simp

end AmGm

section LinXiePolynomial

/-- The Lin–Xie auxiliary polynomial $t \mapsto t (\|A\|_F^2 - t)^{n - 1}$. -/
def linXiePoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : ℝ :=
  t * (‖A‖ ^ 2 - t) ^ (n - 1)

/-- Definitional formula for `linXiePoly`. -/
theorem linXiePoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    linXiePoly A t = t * (‖A‖ ^ 2 - t) ^ (n - 1) := by
  rfl

/-- A nonsingular `n × n` complex matrix (`1 ≤ n`) has strictly positive Frobenius norm. -/
theorem frobenius_norm_pos_of_isUnit {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : 0 < ‖A‖ := by
  have hσ0 : 0 < A.toEuclideanLin.singularValues 0 :=
    singularValues_pos_of_isUnit hA ⟨0, hn⟩
  have hsq : 0 < ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq_singularValues]
    have hle : A.toEuclideanLin.singularValues 0 ^ 2 ≤
        ∑ i : Fin n, A.toEuclideanLin.singularValues i ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin n ↦ A.toEuclideanLin.singularValues i ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    exact lt_of_lt_of_le (sq_pos_of_pos hσ0) hle
  by_contra! hle
  have h0 : ‖A‖ = 0 := le_antisymm hle (norm_nonneg A)
  rw [h0] at hsq
  norm_num at hsq

/-- The smallest squared singular value `σ_{n-1}(A)^2` of an `n × n` matrix (`1 ≤ n`) is at
most the mean `‖A‖^2 / n`. -/
theorem sq_singularValues_last_le_frobenius_div {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A.toEuclideanLin.singularValues (n - 1) ^ 2 ≤ ‖A‖ ^ 2 / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (le_div_iff₀ hn_pos).mpr ?_
  rw [frobenius_norm_sq_eq_sum_sq_singularValues, mul_comm]
  have hcard : (n : ℝ) * A.toEuclideanLin.singularValues (n - 1) ^ 2 =
      ∑ _ : Fin n, A.toEuclideanLin.singularValues (n - 1) ^ 2 := by
    simp
  rw [hcard]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle_last : i.1 ≤ n - 1 := by omega
  have hle_sv : A.toEuclideanLin.singularValues (n - 1) ≤
      A.toEuclideanLin.singularValues i :=
    A.toEuclideanLin.singularValues_antitone hle_last
  have hnn : 0 ≤ A.toEuclideanLin.singularValues (n - 1) :=
    A.toEuclideanLin.singularValues_nonneg _
  exact sq_le_sq' (by linarith) hle_sv

private lemma linXiePoly_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (linXiePoly A) := by
  have h : linXiePoly A = fun t ↦ t * (‖A‖ ^ 2 - t) ^ (n - 1) :=
    funext (linXiePoly_def A)
  rw [h]
  exact continuous_id.mul ((continuous_const.sub continuous_id).pow (n - 1))

/-- For a nonsingular `n × n` complex matrix with `2 ≤ n`, `linXiePoly A` is strictly
increasing on `[0, ‖A‖ ^ 2 / n]`. -/
theorem linXiePoly_strictMonoOn {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : StrictMonoOn (linXiePoly A) (Set.Icc 0 (‖A‖ ^ 2 / n)) := by
  let f' : ℝ → ℝ := fun t ↦ (‖A‖ ^ 2 - t) ^ (n - 2) * (‖A‖ ^ 2 - (n : ℝ) * t)
  have hcont : ContinuousOn (linXiePoly A) (Set.Icc 0 (‖A‖ ^ 2 / n)) :=
    (linXiePoly_continuous A).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) (‖A‖ ^ 2 / n)),
      HasDerivWithinAt (linXiePoly A) (f' t) (interior (Set.Icc (0 : ℝ) (‖A‖ ^ 2 / n))) t := by
    intro t _
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have hsub : HasDerivAt (fun x : ℝ ↦ ‖A‖ ^ 2 - x) (-1) t := by
      simpa using (hasDerivAt_const t (‖A‖ ^ 2)).fun_sub hid
    have hpow := hsub.fun_pow (n - 1)
    have hmul := hid.fun_mul hpow
    have hfun : (fun x : ℝ ↦ x * (‖A‖ ^ 2 - x) ^ (n - 1)) = linXiePoly A :=
      (funext (linXiePoly_def A)).symm
    have heq : 1 * (‖A‖ ^ 2 - t) ^ (n - 1) +
        t * (((n - 1 : ℕ) : ℝ) * (‖A‖ ^ 2 - t) ^ (n - 1 - 1) * (-1)) = f' t := by
      have hpow_split : (‖A‖ ^ 2 - t) ^ (n - 1) =
          (‖A‖ ^ 2 - t) ^ (n - 2) * (‖A‖ ^ 2 - t) := by
        rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
      have hsub2 : n - 1 - 1 = n - 2 := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      dsimp only [f']
      rw [hpow_split, hsub2, hcast]
      ring
    rw [hfun, heq] at hmul
    exact hmul.hasDerivWithinAt
  have hpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) (‖A‖ ^ 2 / n)), 0 < f' t := by
    intro t ht
    rw [interior_Icc] at ht
    rcases ht with ⟨_, ht_lt⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnt_lt : (n : ℝ) * t < ‖A‖ ^ 2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hn_pos).mp ht_lt
    have hn_gt_one : (1 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hnorm_sq_pos : 0 < ‖A‖ ^ 2 :=
      sq_pos_of_pos (frobenius_norm_pos_of_isUnit (by omega) hA)
    have hdiv_lt : ‖A‖ ^ 2 / n < ‖A‖ ^ 2 := div_lt_self hnorm_sq_pos hn_gt_one
    have hsub_pos : 0 < ‖A‖ ^ 2 - t := sub_pos.mpr (lt_trans ht_lt hdiv_lt)
    have hlin_pos : 0 < ‖A‖ ^ 2 - (n : ℝ) * t := sub_pos.mpr hnt_lt
    exact mul_pos (pow_pos hsub_pos _) hlin_pos
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont hderiv hpos

end LinXiePolynomial

section ClassicalBounds

private lemma sub_sq_singularValues_last_pos {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    0 < ‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2 := by
  rw [frobenius_norm_sq_eq_init_add_last (by omega) A, add_sub_cancel_right]
  have h0_lt : 0 < n - 1 := by omega
  have hσ0 : 0 < A.toEuclideanLin.singularValues 0 :=
    singularValues_pos_of_isUnit hA ⟨0, by omega⟩
  have hle : A.toEuclideanLin.singularValues 0 ^ 2 ≤
      ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 :=
    Finset.single_le_sum
      (f := fun i : Fin (n - 1) ↦ A.toEuclideanLin.singularValues i ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, h0_lt⟩ : Fin (n - 1)))
  exact lt_of_lt_of_le (sq_pos_of_pos hσ0) hle

private lemma norm_det_sq_mul_sub_pow_le_linXiePoly_sq_last {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) ≤
      linXiePoly A (A.toEuclideanLin.singularValues (n - 1) ^ 2) := by
  have hm_pos : 0 < n - 1 := by omega
  have hm_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hm_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hamgm := prod_le_sum_div_card_pow hm_pos
    (f := fun i : Fin (n - 1) ↦ A.toEuclideanLin.singularValues i ^ 2)
    (fun _ ↦ sq_nonneg _)
  rw [hm_real] at hamgm
  have hmul :
      (∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) * ((n : ℝ) - 1) ^ (n - 1) ≤
        (∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) ^ (n - 1) := by
    calc
      (∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) * ((n : ℝ) - 1) ^ (n - 1)
        ≤ ((∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) / ((n : ℝ) - 1)) ^
              (n - 1) * ((n : ℝ) - 1) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hamgm (pow_nonneg (by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith) _)
      _ = (∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) ^ (n - 1) := by
          rw [← mul_pow, div_mul_cancel₀ _ hm_ne]
  have hsum : ∑ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2 =
      ‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2 := by
    rw [frobenius_norm_sq_eq_init_add_last (by omega) A, add_sub_cancel_right]
  rw [hsum] at hmul
  rw [norm_det_sq_eq_init_mul_last (by omega) A, linXiePoly_def]
  calc
    (∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) *
        A.toEuclideanLin.singularValues (n - 1) ^ 2 * ((n : ℝ) - 1) ^ (n - 1)
      = A.toEuclideanLin.singularValues (n - 1) ^ 2 *
          ((∏ i : Fin (n - 1), A.toEuclideanLin.singularValues i ^ 2) *
            ((n : ℝ) - 1) ^ (n - 1)) := by ring
    _ ≤ A.toEuclideanLin.singularValues (n - 1) ^ 2 *
          (‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hmul (sq_nonneg _)

private lemma norm_det_pos_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : 0 < ‖A.det‖ := by
  exact norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero

/-- The Yu–Gu lower bound is strictly positive for any nonsingular `n × n` complex matrix
with `2 ≤ n`. -/
theorem yuGuBound_pos {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    0 < yuGuBound A := by
  rw [yuGuBound_def]
  have hdet : 0 < ‖A.det‖ := norm_det_pos_of_isUnit hA
  have hnorm : 0 < ‖A‖ := frobenius_norm_pos_of_isUnit (by omega) hA
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_pos hdet (Real.rpow_pos_of_pos (div_pos hn1 (sq_pos_of_pos hnorm)) _)

private lemma lt_singularValues_last_of_sq_eq_div {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {x d : ℝ}
    (hx : x ^ 2 = ‖A.det‖ ^ 2 * (((n : ℝ) - 1) / d) ^ (n - 1))
    (hd_pos : 0 < d)
    (hd_gt : ‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2 < d) :
    x < A.toEuclideanLin.singularValues (n - 1) := by
  have hσ_pos : 0 < A.toEuclideanLin.singularValues (n - 1) :=
    singularValues_pos_of_isUnit hA ⟨n - 1, by omega⟩
  have hsub_pos : 0 < ‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2 :=
    sub_sq_singularValues_last_pos hn hA
  have hratio_lt :
      (‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2) / d < 1 :=
    (div_lt_one hd_pos).mpr hd_gt
  have hpow_lt :
      ((‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2) / d) ^ (n - 1) < 1 :=
    pow_lt_one₀ (div_nonneg hsub_pos.le hd_pos.le) hratio_lt (by omega)
  have hle := norm_det_sq_mul_sub_pow_le_linXiePoly_sq_last hn A
  rw [linXiePoly_def] at hle
  have hx_sq : x ^ 2 < A.toEuclideanLin.singularValues (n - 1) ^ 2 := by
    rw [hx, div_pow, ← mul_div_assoc]
    calc
      ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) / d ^ (n - 1)
        ≤ A.toEuclideanLin.singularValues (n - 1) ^ 2 *
            (‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2) ^ (n - 1) /
            d ^ (n - 1) :=
          div_le_div_of_nonneg_right hle (pow_nonneg hd_pos.le _)
      _ = A.toEuclideanLin.singularValues (n - 1) ^ 2 *
            ((‖A‖ ^ 2 - A.toEuclideanLin.singularValues (n - 1) ^ 2) / d) ^ (n - 1) := by
          rw [mul_div_assoc, div_pow]
      _ < A.toEuclideanLin.singularValues (n - 1) ^ 2 * 1 :=
          mul_lt_mul_of_pos_left hpow_lt (sq_pos_of_pos hσ_pos)
      _ = A.toEuclideanLin.singularValues (n - 1) ^ 2 := mul_one _
  exact (abs_lt_of_sq_lt_sq' hx_sq hσ_pos.le).2

/-- The Yu–Gu lower bound is strictly smaller than the smallest singular value `σ_{n-1}(A)`
for any nonsingular `n × n` complex matrix with `2 ≤ n`. -/
theorem yuGuBound_lt_singularValues_last {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    yuGuBound A < A.toEuclideanLin.singularValues (n - 1) := by
  have hnorm_sq : 0 < ‖A‖ ^ 2 :=
    sq_pos_of_pos (frobenius_norm_pos_of_isUnit (by omega) hA)
  have hσ_pos : 0 < A.toEuclideanLin.singularValues (n - 1) :=
    singularValues_pos_of_isUnit hA ⟨n - 1, by omega⟩
  exact lt_singularValues_last_of_sq_eq_div hn hA (yuGuBound_sq A (by omega)) hnorm_sq
    (sub_lt_self _ (sq_pos_of_pos hσ_pos))

private lemma sub_yuGuBound_sq_pos {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : 0 < ‖A‖ ^ 2 - yuGuBound A ^ 2 := by
  have hyu_lt := yuGuBound_lt_singularValues_last hn hA
  have hyu_pos := yuGuBound_pos hn hA
  have hyu_sq_lt : yuGuBound A ^ 2 < A.toEuclideanLin.singularValues (n - 1) ^ 2 :=
    sq_lt_sq' (by linarith) hyu_lt
  have hsub := sub_sq_singularValues_last_pos hn hA
  linarith

/-- The Zou lower bound strictly improves the Yu–Gu lower bound for any nonsingular
`n × n` complex matrix with `2 ≤ n`. -/
theorem yuGuBound_lt_zouBound {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : yuGuBound A < zouBound A := by
  have hyu_pos := yuGuBound_pos hn hA
  have hsub_pos := sub_yuGuBound_sq_pos hn hA
  have hdet_sq : 0 < ‖A.det‖ ^ 2 := sq_pos_of_pos (norm_det_pos_of_isUnit hA)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_lt : ‖A‖ ^ 2 - yuGuBound A ^ 2 < ‖A‖ ^ 2 :=
    sub_lt_self _ (sq_pos_of_pos hyu_pos)
  have hfrac_lt :
      ((n : ℝ) - 1) / ‖A‖ ^ 2 < ((n : ℝ) - 1) / (‖A‖ ^ 2 - yuGuBound A ^ 2) :=
    div_lt_div_of_pos_left hn1 hsub_pos hden_lt
  have hpow_lt :
      (((n : ℝ) - 1) / ‖A‖ ^ 2) ^ (n - 1) <
        (((n : ℝ) - 1) / (‖A‖ ^ 2 - yuGuBound A ^ 2)) ^ (n - 1) :=
    pow_lt_pow_left₀ hfrac_lt (div_nonneg hn1.le (sq_nonneg _)) (by omega)
  have hsq_lt : yuGuBound A ^ 2 < zouBound A ^ 2 := by
    rw [yuGuBound_sq A (by omega), zouBound_sq A (by omega) hsub_pos.le]
    exact mul_lt_mul_of_pos_left hpow_lt hdet_sq
  exact (abs_lt_of_sq_lt_sq' hsq_lt (zouBound_nonneg A)).2

/-- The Zou lower bound is strictly smaller than the smallest singular value `σ_{n-1}(A)`
for any nonsingular `n × n` complex matrix with `2 ≤ n`. -/
theorem zouBound_lt_singularValues_last {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    zouBound A < A.toEuclideanLin.singularValues (n - 1) := by
  have hyu_pos := yuGuBound_pos hn hA
  have hyu_lt := yuGuBound_lt_singularValues_last hn hA
  have hyu_sq_lt : yuGuBound A ^ 2 < A.toEuclideanLin.singularValues (n - 1) ^ 2 :=
    sq_lt_sq' (by linarith) hyu_lt
  have hsub_pos := sub_yuGuBound_sq_pos hn hA
  exact lt_singularValues_last_of_sq_eq_div hn hA (zouBound_sq A (by omega) hsub_pos.le)
    hsub_pos (sub_lt_sub_left hyu_sq_lt _)

/-- Existence of a solution to the Lin–Xie equation strictly above `zouBound A` and at most
`σ_{n-1}(A)` for any nonsingular `n × n` complex matrix with `2 ≤ n`. -/
theorem exists_mem_linXieSolutionSet_between {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    ∃ a, zouBound A < a ∧ a ≤ A.toEuclideanLin.singularValues (n - 1) ∧
      a ∈ linXieSolutionSet A := by
  have hyu_pos := yuGuBound_pos hn hA
  have hzou_pos : 0 < zouBound A := lt_trans hyu_pos (yuGuBound_lt_zouBound hn hA)
  have hzou_lt := zouBound_lt_singularValues_last hn hA
  have hσ_pos : 0 < A.toEuclideanLin.singularValues (n - 1) :=
    singularValues_pos_of_isUnit hA ⟨n - 1, by omega⟩
  have hzou_sq_lt : zouBound A ^ 2 < A.toEuclideanLin.singularValues (n - 1) ^ 2 :=
    sq_lt_sq' (by linarith) hzou_lt
  have hsub_yu := sub_yuGuBound_sq_pos hn hA
  have hyu_lt_zou_sq : yuGuBound A ^ 2 < zouBound A ^ 2 :=
    sq_lt_sq' (by linarith) (yuGuBound_lt_zouBound hn hA)
  have hsub_zou_lt : ‖A‖ ^ 2 - zouBound A ^ 2 < ‖A‖ ^ 2 - yuGuBound A ^ 2 :=
    sub_lt_sub_left hyu_lt_zou_sq _
  have hsub_zou_pos : 0 < ‖A‖ ^ 2 - zouBound A ^ 2 := by
    have hsub_σ := sub_sq_singularValues_last_pos hn hA
    linarith
  have hratio_lt : (‖A‖ ^ 2 - zouBound A ^ 2) / (‖A‖ ^ 2 - yuGuBound A ^ 2) < 1 :=
    (div_lt_one hsub_yu).mpr hsub_zou_lt
  have hpow_lt :
      ((‖A‖ ^ 2 - zouBound A ^ 2) / (‖A‖ ^ 2 - yuGuBound A ^ 2)) ^ (n - 1) < 1 :=
    pow_lt_one₀ (div_nonneg hsub_zou_pos.le hsub_yu.le) hratio_lt (by omega)
  have hdet_pos : 0 < ‖A.det‖ ^ 2 := sq_pos_of_pos (norm_det_pos_of_isUnit hA)
  have hn1_pos : (0 : ℝ) < ((n : ℝ) - 1) ^ (n - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact pow_pos (by linarith) _
  have hzou_sq :
      zouBound A ^ 2 =
        ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) / (‖A‖ ^ 2 - yuGuBound A ^ 2) ^ (n - 1) := by
    rw [zouBound_sq A (by omega) hsub_yu.le, div_pow, mul_div_assoc]
  have hpoly_zou :
      linXiePoly A (zouBound A ^ 2) < ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) := by
    rw [linXiePoly_def]
    calc
      zouBound A ^ 2 * (‖A‖ ^ 2 - zouBound A ^ 2) ^ (n - 1)
        = (‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) /
              (‖A‖ ^ 2 - yuGuBound A ^ 2) ^ (n - 1)) *
            (‖A‖ ^ 2 - zouBound A ^ 2) ^ (n - 1) := by
          rw [hzou_sq]
      _ = (‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1)) *
            ((‖A‖ ^ 2 - zouBound A ^ 2) / (‖A‖ ^ 2 - yuGuBound A ^ 2)) ^ (n - 1) := by
          rw [div_pow]
          ring
      _ < (‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1)) * 1 :=
          mul_lt_mul_of_pos_left hpow_lt (mul_pos hdet_pos hn1_pos)
      _ = ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) := mul_one _
  have hpoly_last :
      ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) ≤
        linXiePoly A (A.toEuclideanLin.singularValues (n - 1) ^ 2) :=
    norm_det_sq_mul_sub_pow_le_linXiePoly_sq_last hn A
  have hcont : ContinuousOn (linXiePoly A)
      (Set.Icc (zouBound A ^ 2) (A.toEuclideanLin.singularValues (n - 1) ^ 2)) :=
    (linXiePoly_continuous A).continuousOn
  have hivt := intermediate_value_Icc hzou_sq_lt.le hcont
  obtain ⟨t, ht_mem, ht_eq⟩ := hivt ⟨hpoly_zou.le, hpoly_last⟩
  have ht_ne : t ≠ zouBound A ^ 2 := by
    intro h
    rw [← h, ht_eq] at hpoly_zou
    exact lt_irrefl _ hpoly_zou
  have hzou_sq_lt_t : zouBound A ^ 2 < t := lt_of_le_of_ne ht_mem.1 ht_ne.symm
  refine ⟨Real.sqrt t, ?_, ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt hzou_sq_lt_t
  · exact Real.sqrt_le_iff.mpr ⟨hσ_pos.le, ht_mem.2⟩
  · rw [mem_linXieSolutionSet_iff]
    have ht_pos : 0 < t := lt_trans (sq_pos_of_pos hzou_pos) hzou_sq_lt_t
    refine ⟨Real.sqrt_pos.mpr ht_pos, ?_⟩
    rw [Real.sq_sqrt ht_pos.le]
    simpa [linXiePoly_def] using ht_eq

/-- Any element `a ∈ linXieSolutionSet A` satisfying `a ≤ σ_{n-1}(A)` is the least element of
`linXieSolutionSet A` when `2 ≤ n` and `A` is nonsingular. -/
theorem isLeast_of_mem_linXieSolutionSet_le {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) {a : ℝ} (ha : a ∈ linXieSolutionSet A)
    (hle : a ≤ A.toEuclideanLin.singularValues (n - 1)) :
    IsLeast (linXieSolutionSet A) a := by
  refine ⟨ha, fun x hx ↦ ?_⟩
  by_contra! hxa
  have hx_pos : 0 < x := (mem_linXieSolutionSet_iff A x).mp hx |>.1
  have ha_pos : 0 < a := (mem_linXieSolutionSet_iff A a).mp ha |>.1
  have hσ_le : A.toEuclideanLin.singularValues (n - 1) ^ 2 ≤ ‖A‖ ^ 2 / n :=
    sq_singularValues_last_le_frobenius_div (by omega) A
  have ha_sq_le : a ^ 2 ≤ ‖A‖ ^ 2 / n :=
    le_trans (sq_le_sq' (by linarith) hle) hσ_le
  have hx_sq_lt : x ^ 2 < a ^ 2 := sq_lt_sq' (by linarith) hxa
  have hx_mem_Icc : x ^ 2 ∈ Set.Icc 0 (‖A‖ ^ 2 / n) :=
    ⟨sq_nonneg x, le_trans hx_sq_lt.le ha_sq_le⟩
  have ha_mem_Icc : a ^ 2 ∈ Set.Icc 0 (‖A‖ ^ 2 / n) := ⟨sq_nonneg a, ha_sq_le⟩
  have hmono := linXiePoly_strictMonoOn hn hA hx_mem_Icc ha_mem_Icc hx_sq_lt
  rw [linXiePoly_def, linXiePoly_def,
    ((mem_linXieSolutionSet_iff A x).mp hx).2,
    ((mem_linXieSolutionSet_iff A a).mp ha).2] at hmono
  exact lt_irrefl _ hmono

/-- There exists a unique least element of `linXieSolutionSet A` for any nonsingular
`n × n` complex matrix with `2 ≤ n`. -/
theorem existsUnique_isLeast_linXieSolutionSet {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    ∃! a, IsLeast (linXieSolutionSet A) a := by
  obtain ⟨a, _, hle, ha⟩ := exists_mem_linXieSolutionSet_between hn hA
  exact ⟨a, isLeast_of_mem_linXieSolutionSet_le hn hA ha hle, fun b hb ↦
    hb.unique (isLeast_of_mem_linXieSolutionSet_le hn hA ha hle)⟩

/-- `linXieBound A` is the least element of `linXieSolutionSet A` for any
nonsingular `n × n` complex matrix with `2 ≤ n`. -/
theorem isLeast_linXieBound {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : IsLeast (linXieSolutionSet A) (linXieBound A) := by
  obtain ⟨a, ha, _⟩ := existsUnique_isLeast_linXieSolutionSet hn hA
  have heq : linXieBound A = a := by
    rw [linXieBound_def]
    exact ha.csInf_eq
  rwa [heq]

/-- Any least element of `linXieSolutionSet A` equals `linXieBound A` for a
nonsingular `n × n` complex matrix with `2 ≤ n`. -/
theorem eq_linXieBound_of_isLeast {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) {a : ℝ} (ha : IsLeast (linXieSolutionSet A) a) :
    a = linXieBound A :=
  ha.unique (isLeast_linXieBound hn hA)

/-- The Lin–Xie lower bound is strictly positive for any nonsingular `n × n` complex matrix
with `2 ≤ n`. -/
theorem linXieBound_pos {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : 0 < linXieBound A :=
  ((mem_linXieSolutionSet_iff A (linXieBound A)).mp (isLeast_linXieBound hn hA).1).1

/-- The Lin–Xie lower bound strictly improves the Zou lower bound for any nonsingular
`n × n` complex matrix with `2 ≤ n`. -/
theorem zouBound_lt_linXieBound {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) : zouBound A < linXieBound A := by
  obtain ⟨a, hlt, hle, ha⟩ := exists_mem_linXieSolutionSet_between hn hA
  have heq : a = linXieBound A :=
    eq_linXieBound_of_isLeast hn hA (isLeast_of_mem_linXieSolutionSet_le hn hA ha hle)
  rwa [← heq]

/-- The Lin–Xie lower bound is at most the smallest singular value `σ_{n-1}(A)` for any
nonsingular `n × n` complex matrix with `2 ≤ n`. -/
theorem linXieBound_le_singularValues_last {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    linXieBound A ≤ A.toEuclideanLin.singularValues (n - 1) := by
  obtain ⟨a, _, hle, ha⟩ := exists_mem_linXieSolutionSet_between hn hA
  have heq : a = linXieBound A :=
    eq_linXieBound_of_isLeast hn hA (isLeast_of_mem_linXieSolutionSet_le hn hA ha hle)
  rwa [← heq]

/-- Full chain of classical singular value lower bounds
$0 < l < l_0 < a \le \sigma_{n-1}(A)$ for a nonsingular $n \times n$ complex matrix with
$2 \le n$. -/
theorem linXieBound_chain {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) :
    0 < yuGuBound A ∧ yuGuBound A < zouBound A ∧ zouBound A < linXieBound A ∧
      linXieBound A ≤ A.toEuclideanLin.singularValues (n - 1) :=
  ⟨yuGuBound_pos hn hA, yuGuBound_lt_zouBound hn hA, zouBound_lt_linXieBound hn hA,
    linXieBound_le_singularValues_last hn hA⟩

end ClassicalBounds

end Papers.arxiv_2204_01033

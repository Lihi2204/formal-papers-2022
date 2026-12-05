module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_09567.FastDecreasing

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange

/-!
# Fast Polynomial Cauchy Kernels and Coefficient-Wise Polynomial Integration

This module enhances Shirokov's fast-decreasing polynomials by truncated Laplace--Fejér needle
polynomials to obtain polynomial Cauchy kernel approximants (`fastCauchyKernelPoly`,
`fastCauchyKernelQuadPoly`, `fastCauchyKernelQuadSqPoly`) with uniform near-diagonal bounds,
power-law off-diagonal needle decay on $O(1 / m)$-fattened squares, and geometric interior decay,
along with coefficient-wise interval integration of bounded-degree polynomial families.

## Main declarations

* `Papers.«arxiv-2210.09567».laplaceFejerPoly`,
  `Papers.«arxiv-2210.09567».exists_norm_eval_laplaceFejerPoly_le`.
* `Papers.«arxiv-2210.09567».fastKernelPoly`,
  `Papers.«arxiv-2210.09567».exists_norm_eval_fastKernelPoly_fattened_le`,
  `Papers.«arxiv-2210.09567».exists_norm_eval_fastKernelPoly_le_exp_of_re_le`,
  `Papers.«arxiv-2210.09567».fastKernelSqPoly`.
* `Papers.«arxiv-2210.09567».dividedDiffZero`, `Papers.«arxiv-2210.09567».fastCauchyKernelPoly`,
  `Papers.«arxiv-2210.09567».fastCauchyKernelQuadPoly`,
  `Papers.«arxiv-2210.09567».fastCauchyKernelQuadSqPoly`.
* `Papers.«arxiv-2210.09567».polyIntervalIntegral`,
  `Papers.«arxiv-2210.09567».eval_polyIntervalIntegral`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 2, equation `\label{fastPol}` (lines 216--226), Section 3 polynomial Cauchy kernel
  approximants (lines 234--296), Section 4 quadratic pullback kernel (lines 332--346), and
  Section 5 rational-polynomial divided differences (lines 489--497).

-/

public section

namespace Papers.arxiv_2210_09567

open Complex Metric
open scoped Polynomial

private lemma natDegree_C_mul_X_le_one (c : ℂ) :
    (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le c Polynomial.X).trans Polynomial.natDegree_X_le

private lemma natDegree_C_mul_sub_le_one (u ζ : ℂ) :
    (Polynomial.C u * (Polynomial.X - Polynomial.C ζ)).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))

/-! ### 1. Laplace--Fejér Needle Polynomial and Combined Fast Kernel Polynomials -/

/-- Truncated exponential divided-difference polynomial
$\sum_{k=0}^m \frac{(m / 8)^k}{(k + 1)!} X^k$ providing $O(1 / (1 + m \|w\|))$ needle decay on
$\{w \in \mathbb{C} \mid \|w\| \le 1,\; \mathrm{Re}\,w \le B / m\}$. -/
noncomputable def laplaceFejerPoly (m : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C ((((m : ℝ) / 8 : ℂ) ^ k) / ((k + 1).factorial : ℂ)) * Polynomial.X ^ k

/-- Definitional formula for `laplaceFejerPoly`. -/
theorem laplaceFejerPoly_def (m : ℕ) :
    laplaceFejerPoly m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((((m : ℝ) / 8 : ℂ) ^ k) / ((k + 1).factorial : ℂ)) * Polynomial.X ^ k := by
  rfl

/-- Evaluation of `laplaceFejerPoly m` as a finite power series in $((m : \mathbb{R}) / 8) w$. -/
theorem eval_laplaceFejerPoly (m : ℕ) (w : ℂ) :
    (laplaceFejerPoly m).eval w =
      ∑ k ∈ Finset.range (m + 1), (((m : ℝ) / 8 : ℂ) * w) ^ k / ((k + 1).factorial : ℂ) := by
  rw [laplaceFejerPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [div_mul_eq_mul_div, ← mul_pow]

@[simp, grind =]
theorem eval_zero_laplaceFejerPoly (m : ℕ) : (laplaceFejerPoly m).eval 0 = 1 := by
  rw [eval_laplaceFejerPoly, Finset.sum_range_succ']; simp

/-- The polynomial `laplaceFejerPoly m` has degree at most $m$. -/
theorem natDegree_laplaceFejerPoly_le (m : ℕ) : (laplaceFejerPoly m).natDegree ≤ m := by
  rw [laplaceFejerPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

private lemma norm_laplaceFejerPoly_le_exp {m : ℕ} {w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ‖((m : ℝ) / 8 : ℂ) * w‖ ≤ R) : ‖(laplaceFejerPoly m).eval w‖ ≤ Real.exp R := by
  rw [eval_laplaceFejerPoly]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
    (Real.sum_le_exp_of_nonneg hR (m + 1)))
  rw [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast]
  have hf : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
    mod_cast Nat.factorial_le (Nat.le_succ k)
  exact div_le_div₀ (pow_nonneg hR k) (pow_le_pow_left₀ (norm_nonneg _) hx k) (by positivity) hf

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma tail_term_laplaceFejer_bound (m : ℕ) :
    (2 * (2 ^ m : ℝ)) * (((m : ℝ) / 8) ^ (m + 1) / ((m + 1).factorial : ℝ) * 2) ≤ 1 := by
  have hsingle : ((m : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ 2 ^ m := by
    refine (Finset.single_le_sum (f := fun i : ℕ ↦ ((m : ℝ) / 2) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self _))).trans
      ((Real.sum_le_exp_of_nonneg (by positivity) (m + 2)).trans ?_)
    rw [show ((m : ℝ) / 2) = (m : ℝ) * (1 / 2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two m
  have hsplit : ((m : ℝ) / 8) ^ (m + 1) / ((m + 1).factorial : ℝ) =
      (1 / 4 : ℝ) ^ (m + 1) * (((m : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    rw [show ((m : ℝ) / 8) = (1 / 4 : ℝ) * ((m : ℝ) / 2) by ring, mul_pow, mul_div_assoc]
  have hpow_cancel : (2 ^ m : ℝ) * (1 / 4 : ℝ) ^ (m + 1) * 2 ^ m = 1 / 4 := by
    have h1 : (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by
      rw [pow_succ', ← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [h1]
    exact (by ring : (2 ^ m : ℝ) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m)) * 2 ^ m =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m)).trans
      (by rw [h2]; norm_num)
  rw [hsplit]
  exact ((by gcongr : (2 * (2 ^ m : ℝ)) * ((1 / 4 : ℝ) ^ (m + 1) *
      (((m : ℝ) / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) * 2) ≤
      (2 * (2 ^ m : ℝ)) * ((1 / 4 : ℝ) ^ (m + 1) * 2 ^ m * 2))).trans_eq
    ((by ring : _ = 4 * ((2 ^ m : ℝ) * (1 / 4 : ℝ) ^ (m + 1) * 2 ^ m)).trans
      (by rw [hpow_cancel]; norm_num))

/-- Uniform needle decay of `laplaceFejerPoly m` on $\{w \in \mathbb{C} \mid \|w\| \le 1,\;
\mathrm{Re}\,w \le B / m\}$. -/
theorem exists_norm_eval_laplaceFejerPoly_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ w : ℂ, ‖w‖ ≤ 1 → w.re ≤ B / m →
      ‖(laplaceFejerPoly m).eval w‖ ≤ C / (1 + m * ‖w‖) := by
  let C : ℝ := max (2 * Real.exp 1) (32 * Real.exp (B / 8) + 1)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun m hm w hw_norm hw_re ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hden_pos : 0 < 1 + (m : ℝ) * ‖w‖ := by positivity
  rw [le_div_iff₀ hden_pos]
  let x : ℂ := ((m : ℝ) / 8 : ℂ) * w
  have hx_eq : x = (((m : ℝ) / 8 : ℝ) : ℂ) * w := by dsimp [x]; push_cast; rfl
  have hx_norm : ‖x‖ = ((m : ℝ) / 8) * ‖w‖ := by
    rw [hx_eq, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt ((m : ℝ) * ‖w‖) 1 with hsmall | hlarge
  · have hev_le : ‖(laplaceFejerPoly m).eval w‖ ≤ Real.exp 1 :=
      norm_laplaceFejerPoly_le_exp zero_le_one (by change ‖x‖ ≤ 1; linarith)
    exact ((mul_le_mul hev_le (by linarith) (by positivity) (Real.exp_pos 1).le).trans_eq
      (mul_comm _ _)).trans (le_max_left _ _)
  · have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.1 hx_pos.ne'
    have hsum_id : 1 + x * (laplaceFejerPoly m).eval w =
        ∑ j ∈ Finset.range (m + 2), x ^ j / (j.factorial : ℂ) := by
      rw [Finset.sum_range_succ', add_comm]; congr 1
      · rw [eval_laplaceFejerPoly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [x]; rw [pow_succ', mul_div_assoc]
      · simp
    have hsplit_ev : (laplaceFejerPoly m).eval w = (Complex.exp x - 1) / x -
        (Complex.exp x - ∑ j ∈ Finset.range (m + 2), x ^ j / (j.factorial : ℂ)) / x := by
      rw [← hsum_id]; field_simp [hx_ne]; ring
    have hx_re : x.re ≤ B / 8 := by
      rw [hx_eq, re_ofReal_mul]
      exact (mul_le_mul_of_nonneg_left hw_re (by positivity)).trans_eq (by field_simp [hm_pos.ne'])
    have hhead : ‖(Complex.exp x - 1) / x‖ * (1 + (m : ℝ) * ‖w‖) ≤ 32 * Real.exp (B / 8) := by
      have hexp_le : ‖Complex.exp x - 1‖ ≤ 2 * Real.exp (B / 8) := by
        have hB8 : 0 ≤ B / 8 := div_nonneg hB (by norm_num)
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp, norm_one]; linarith [Real.exp_le_exp.2 hx_re, Real.one_le_exp hB8]
      rw [Complex.norm_div]
      exact (mul_le_mul (div_le_div_of_nonneg_right hexp_le hx_pos.le) (by linarith :
        1 + (m : ℝ) * ‖w‖ ≤ 16 * ‖x‖) hden_pos.le (by positivity)).trans_eq
        (by field_simp [hx_pos.ne']; ring)
    have htail :
        ‖(Complex.exp x - ∑ j ∈ Finset.range (m + 2), x ^ j / (j.factorial : ℂ)) / x‖ *
            (1 + (m : ℝ) * ‖w‖) ≤ 1 := by
      have hx_le_m8 : ‖x‖ ≤ (m : ℝ) / 8 := by
        rw [hx_norm]; exact mul_le_of_le_one_right (by positivity) hw_norm
      have hx_half : ‖x‖ / ((m + 2).succ : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 2).succ : ℝ))]
        have hcast : ((m + 2).succ : ℝ) = (m : ℝ) + 3 := by push_cast; ring
        linarith
      have hdiv_x :
          ‖(Complex.exp x - ∑ j ∈ Finset.range (m + 2), x ^ j / (j.factorial : ℂ)) / x‖ ≤
            ((m : ℝ) / 8) ^ (m + 1) / ((m + 1).factorial : ℝ) * 2 := by
        rw [Complex.norm_div]
        have hstep1 :=
          div_le_div_of_nonneg_right (Complex.exp_bound' (n := m + 2) hx_half) hx_pos.le
        have hstep2 : (‖x‖ ^ (m + 2) / ((m + 2).factorial : ℝ) * 2) / ‖x‖ =
            ‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ) * 2 := by
          rw [pow_succ]; field_simp [hx_pos.ne']
        have hfac : ((m + 1).factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ (m + 1))
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hx_le_m8 (m + 1)
        exact hstep1.trans (hstep2.trans_le (by gcongr))
      have h1m_le : 1 + (m : ℝ) * ‖w‖ ≤ 2 * (2 ^ m : ℝ) := by
        have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
        have hm_pow : (m : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast m.lt_two_pow_self.le
        linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (m : ℝ)) hw_norm]
      exact (mul_le_mul hdiv_x h1m_le hden_pos.le (by positivity)).trans
        (by rw [mul_comm]; exact tail_term_laplaceFejer_bound m)
    rw [hsplit_ev]
    exact ((mul_le_mul_of_nonneg_right (norm_sub_le _ _) hden_pos.le).trans
      (by rw [add_mul]; exact add_le_add hhead htail)).trans (le_max_right _ _)

/-- Combined fast kernel polynomial of degree at most $4m$. -/
noncomputable def fastKernelPoly (l : ℝ) (m : ℕ) : ℂ[X] :=
  shirokovPoly l m *
    (laplaceFejerPoly m).comp (Polynomial.C (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * Polynomial.X)

/-- Definitional formula for `fastKernelPoly`. -/
theorem fastKernelPoly_def (l : ℝ) (m : ℕ) :
    fastKernelPoly l m = shirokovPoly l m *
      (laplaceFejerPoly m).comp (Polynomial.C (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * Polynomial.X) := by rfl

/-- Evaluation formula for `fastKernelPoly l m` at `z : ℂ`. -/
theorem eval_fastKernelPoly (l : ℝ) (m : ℕ) (z : ℂ) : (fastKernelPoly l m).eval z =
    (shirokovPoly l m).eval z * (laplaceFejerPoly m).eval ((((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z) := by
  simp [fastKernelPoly, Polynomial.eval_comp]

@[simp, grind =]
theorem eval_zero_fastKernelPoly (l : ℝ) (m : ℕ) : (fastKernelPoly l m).eval 0 = 1 := by
  simp [eval_fastKernelPoly]

/-- For $0 < l$, `fastKernelPoly l m` has degree at most $4m$. -/
theorem natDegree_fastKernelPoly_le {l : ℝ} (hl : 0 < l) (m : ℕ) :
    (fastKernelPoly l m).natDegree ≤ 4 * m := by
  rw [fastKernelPoly_def]; refine Polynomial.natDegree_mul_le.trans ?_
  rw [natDegree_shirokovPoly hl m]
  have hc : ((laplaceFejerPoly m).comp
      (Polynomial.C (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * Polynomial.X)).natDegree ≤ m * 1 :=
    Polynomial.natDegree_comp_le.trans
      (Nat.mul_le_mul (natDegree_laplaceFejerPoly_le m) (natDegree_C_mul_X_le_one _))
  omega

/-- Fattened needle bound for `fastKernelPoly l m` on `shirokovFattenedSquare l (B / m)`. -/
theorem exists_norm_eval_fastKernelPoly_fattened_le {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ z ∈ shirokovFattenedSquare l (B / m),
      ‖(fastKernelPoly l m).eval z‖ ≤ C / (1 + m * (‖z‖ / l)) := by
  obtain ⟨C₁, hC₁_ge1, hC₁⟩ := norm_eval_shirokovPoly_fattened_le hl hB
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_norm_eval_laplaceFejerPoly_le (B := B / (3 * l)) (div_nonneg hB (by positivity))
  let R₀ : ℝ := (5 * B / (8 * l)) * (1 + B / l)
  let C_small : ℝ := (1 + (5 * B / l) * (3 * (1 + B / l))) * (C₁ * Real.exp R₀)
  let C : ℝ := max (3 * C₁ * C₂) C_small
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun m hm z hz ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hinv_pos : 0 < (3 * l)⁻¹ := inv_pos.2 (by positivity)
  let w : ℂ := (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z
  have hw_norm_eq : ‖w‖ = ‖z‖ / (3 * l) := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv_pos.le, inv_mul_eq_div]
  have hsh : ‖(shirokovPoly l m).eval z‖ ≤ C₁ := hC₁ m hm z hz
  rcases mem_shirokovFattenedSquare_iff.mp hz with ⟨hz1, hz2, hz3⟩
  rcases le_or_gt (m : ℝ) (5 * B / l) with hm_small | hm_large
  · have hden_pos : 0 < 1 + (m : ℝ) * (‖z‖ / l) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hBm_le : B / m ≤ B := (div_eq_mul_inv B m).trans_le
      (mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hm)))
    have hz_norm : ‖z‖ ≤ 3 * (l + B) := by
      have hz_re_abs : |z.re| ≤ 2 * l + 2 * B := abs_le.2 ⟨by linarith, by linarith⟩
      rw [← re_add_im z]; refine (norm_add_le _ _).trans ?_
      simpa using (add_le_add hz_re_abs (by linarith : |z.im| ≤ l + B)).trans_eq (by ring)
    have hw_le : ‖w‖ ≤ 1 + B / l := by
      rw [hw_norm_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * l)]
      exact hz_norm.trans_eq (by field_simp [hl.ne'])
    have hx_le : ‖((m : ℝ) / 8 : ℂ) * w‖ ≤ R₀ := by
      rw [show ((m : ℝ) / 8 : ℂ) * w = (((m : ℝ) / 8 : ℝ) : ℂ) * w by push_cast; rfl,
        Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hm8_le : (m : ℝ) / 8 ≤ 5 * B / (8 * l) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [(le_div_iff₀ hl).1 hm_small]
      exact mul_le_mul hm8_le hw_le (norm_nonneg _) (by positivity)
    have hlf := norm_laplaceFejerPoly_le_exp (mul_nonneg (div_nonneg (by positivity)
      (by positivity)) (add_nonneg zero_le_one (div_nonneg hB hl.le))) hx_le
    have hz_div_l : ‖z‖ / l ≤ 3 * (1 + B / l) := by
      rw [div_le_iff₀ hl]; exact hz_norm.trans_eq (by field_simp [hl.ne'])
    have hfk : ‖(fastKernelPoly l m).eval z‖ ≤ C₁ * Real.exp R₀ := by
      rw [eval_fastKernelPoly, Complex.norm_mul]
      exact mul_le_mul hsh hlf (norm_nonneg _) (by linarith)
    exact ((mul_le_mul hfk (by gcongr) hden_pos.le (by positivity)).trans_eq
      (mul_comm _ _)).trans (le_max_right _ _)
  · have hBm_lt : B / m < l / 5 := by
      rw [div_lt_div_iff₀ hm_pos (by norm_num)]; linarith [(div_lt_iff₀ hl).1 hm_large]
    have hz_sq : ‖z‖ ^ 2 ≤ (3 * l) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him_b := abs_le.1 hz3; nlinarith
    have hw_le1 : ‖w‖ ≤ 1 := by
      rw [hw_norm_eq, div_le_one (by positivity : (0 : ℝ) < 3 * l)]; nlinarith [norm_nonneg z]
    have hw_re : w.re ≤ (B / (3 * l)) / m := by
      rw [show w.re = (3 * l)⁻¹ * z.re from re_ofReal_mul _ _]
      exact (mul_le_mul_of_nonneg_left hz2 hinv_pos.le).trans_eq
        (by field_simp [hl.ne', hm_pos.ne'])
    have hden_cmp : C₂ / (1 + (m : ℝ) * ‖w‖) ≤ (3 * C₂) / (1 + (m : ℝ) * (‖z‖ / l)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hw_norm_eq]
      have hid : 3 * (1 + (m : ℝ) * (‖z‖ / (3 * l))) = 3 + (m : ℝ) * (‖z‖ / l) := by
        field_simp [hl.ne']
      nlinarith
    rw [eval_fastKernelPoly, Complex.norm_mul]
    exact ((mul_le_mul hsh ((hC₂ m hm w hw_le1 hw_re).trans hden_cmp) (norm_nonneg _)
      (by linarith)).trans_eq (by ring)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma div_one_add_nonneg_le {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) : C / (1 + x) ≤ C := by
  simpa using div_le_div_of_nonneg_left hC zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + x)

/-- Interior exponential decay of `fastKernelPoly l m` on $\{z \in S_l \mid \mathrm{Re}\,z \le
-\varepsilon l\}$ for $0 < l$ and $0 < \varepsilon < 1$. -/
theorem exists_norm_eval_fastKernelPoly_le_exp_of_re_le {l ε : ℝ} (hl : 0 < l)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ z ∈ shirokovSquare l, z.re ≤ -ε * l →
      ‖(fastKernelPoly l m).eval z‖ ≤ C * Real.exp (-(ε / 12) * m) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_eval_laplaceFejerPoly_le (B := 0) le_rfl
  refine ⟨C₀, hC₀_pos, fun m hm z hz hre ↦ ?_⟩
  let w : ℂ := (((3 * l : ℝ)⁻¹ : ℝ) : ℂ) * z
  have hw := mem_shirokovSquare_iff.mp (scale_mem_shirokovSquare_third hl hz)
  have hw_le1 : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him := abs_le.1 hw.2.2; nlinarith [hw.1, hw.2.1]
    nlinarith [norm_nonneg w]
  have hlf : ‖(laplaceFejerPoly m).eval w‖ ≤ C₀ :=
    (hC₀ m hm w hw_le1 (by simpa [w] using hw.2.1)).trans
      (div_one_add_nonneg_le hC₀_pos.le (by positivity))
  rw [eval_fastKernelPoly, Complex.norm_mul, mul_comm C₀]
  exact mul_le_mul (norm_eval_shirokovPoly_le_exp_of_re_le hl hε0 hε1 m hz hre) hlf
    (norm_nonneg _) (Real.exp_pos _).le

/-- Interior exponential decay of `fastKernelPoly l m` at frontier distance at least
$\varepsilon l$. -/
theorem exists_norm_eval_fastKernelPoly_le_exp_of_infDist_ge {l ε : ℝ} (hl : 0 < l)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ z ∈ shirokovSquare l,
      ε * l ≤ Metric.infDist z (frontier (shirokovSquare l)) →
      ‖(fastKernelPoly l m).eval z‖ ≤ C * Real.exp (-(ε / 12) * m) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_eval_fastKernelPoly_le_exp_of_re_le hl hε0 hε1
  exact ⟨C, hC_pos, fun m hm z hz hdist ↦
    hC m hm z hz (by linarith [re_le_neg_infDist_frontier_shirokovSquare hl hz])⟩

/-- Squared fast kernel polynomial `(fastKernelPoly l m) ^ 2` of degree at most $8m$, providing
quadratic $O((1 + m \|z\| / l)^{-2})$ needle decay. -/
noncomputable def fastKernelSqPoly (l : ℝ) (m : ℕ) : ℂ[X] := (fastKernelPoly l m) ^ 2

/-- Definitional formula for `fastKernelSqPoly`. -/
theorem fastKernelSqPoly_def (l : ℝ) (m : ℕ) :
    fastKernelSqPoly l m = (fastKernelPoly l m) ^ 2 := by rfl

@[simp, grind =]
theorem eval_fastKernelSqPoly (l : ℝ) (m : ℕ) (z : ℂ) :
    (fastKernelSqPoly l m).eval z = ((fastKernelPoly l m).eval z) ^ 2 := by
  simp [fastKernelSqPoly]

/-- Evaluating `fastKernelSqPoly l m` at $0$ gives $1$. -/
theorem eval_zero_fastKernelSqPoly (l : ℝ) (m : ℕ) : (fastKernelSqPoly l m).eval 0 = 1 := by
  simp

/-- For $0 < l$, `fastKernelSqPoly l m` has degree at most $8m$. -/
theorem natDegree_fastKernelSqPoly_le {l : ℝ} (hl : 0 < l) (m : ℕ) :
    (fastKernelSqPoly l m).natDegree ≤ 8 * m := by
  rw [fastKernelSqPoly_def]
  have h := Polynomial.natDegree_pow_le (p := fastKernelPoly l m) (n := 2)
  have hd := natDegree_fastKernelPoly_le hl m; omega

/-! ### 2. Divided-Difference Polynomials and Fast Polynomial Cauchy Kernels -/

/-- Divided-difference polynomial `(1 - P).divX` representing $(1 - P(X)) / X$ for $P(0) = 1$. -/
noncomputable def dividedDiffZero (P : ℂ[X]) : ℂ[X] := (1 - P).divX

/-- Definitional formula for `dividedDiffZero`. -/
theorem dividedDiffZero_def (P : ℂ[X]) : dividedDiffZero P = (1 - P).divX := by rfl

/-- Algebraic factorization `X * dividedDiffZero P = 1 - P` when `P.eval 0 = 1`. -/
theorem X_mul_dividedDiffZero {P : ℂ[X]} (hP : P.eval 0 = 1) :
    Polynomial.X * dividedDiffZero P = 1 - P := by
  have hc0 : (1 - P).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [hP]
  have h := Polynomial.X_mul_divX_add (1 - P)
  rwa [hc0, map_zero, add_zero] at h

/-- Pointwise factorization `w * (dividedDiffZero P).eval w = 1 - P.eval w` when `P.eval 0 = 1`. -/
theorem eval_mul_dividedDiffZero {P : ℂ[X]} (hP : P.eval 0 = 1) (w : ℂ) :
    w * (dividedDiffZero P).eval w = 1 - P.eval w := by
  simpa using congrArg (fun q : ℂ[X] ↦ q.eval w) (X_mul_dividedDiffZero hP)

/-- Degree bound `(dividedDiffZero P).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_dividedDiffZero_le (P : ℂ[X]) :
    (dividedDiffZero P).natDegree ≤ P.natDegree - 1 := by
  rw [dividedDiffZero_def, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  have hsub : (1 - P).natDegree ≤ P.natDegree := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  omega

private lemma natDegree_divX_one_sub_fastKernelPoly_succ_le {l : ℝ} (hl : 0 < l) {m : ℕ}
    (hm : 1 ≤ m) : ((1 - fastKernelPoly l m).divX).natDegree + 1 ≤ 4 * m := by
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  have hsub : (1 - fastKernelPoly l m).natDegree ≤ 4 * m :=
    (Polynomial.natDegree_sub_le _ _).trans (by simpa using natDegree_fastKernelPoly_le hl m)
  omega

/-- Polynomial Cauchy kernel approximant of degree at most $4m - 1$ evaluating to
$(1 - \mathrm{fastKernelPoly}_{l, m}(u(z - \zeta))) / (\zeta - z)$ for $z \neq \zeta$. -/
noncomputable def fastCauchyKernelPoly (l : ℝ) (m : ℕ) (u ζ : ℂ) : ℂ[X] :=
  Polynomial.C (-u) *
    ((1 - fastKernelPoly l m).divX).comp (Polynomial.C u * (Polynomial.X - Polynomial.C ζ))

/-- Definitional formula for `fastCauchyKernelPoly`. -/
theorem fastCauchyKernelPoly_def (l : ℝ) (m : ℕ) (u ζ : ℂ) :
    fastCauchyKernelPoly l m u ζ = Polynomial.C (-u) *
      ((1 - fastKernelPoly l m).divX).comp
        (Polynomial.C u * (Polynomial.X - Polynomial.C ζ)) := by rfl

/-- For $0 < l$ and $1 \le m$, `fastCauchyKernelPoly l m u ζ` has degree at most $4m - 1$. -/
theorem natDegree_fastCauchyKernelPoly_le {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 1 ≤ m)
    (u ζ : ℂ) : (fastCauchyKernelPoly l m u ζ).natDegree ≤ 4 * m - 1 := by
  have hQ := natDegree_divX_one_sub_fastKernelPoly_succ_le hl hm
  have hdeg : (fastCauchyKernelPoly l m u ζ).natDegree ≤
      ((1 - fastKernelPoly l m).divX).natDegree := by
    rw [fastCauchyKernelPoly_def]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ (natDegree_C_mul_sub_le_one u ζ)).trans_eq (mul_one _)))
  omega

/-- Off-diagonal evaluation identity for `fastCauchyKernelPoly` when $z \neq \zeta$. -/
theorem eval_fastCauchyKernelPoly_of_ne (l : ℝ) (m : ℕ) (u : ℂ) {ζ z : ℂ} (hne : z ≠ ζ) :
    (fastCauchyKernelPoly l m u ζ).eval z =
      (1 - (fastKernelPoly l m).eval (u * (z - ζ))) / (ζ - z) := by
  rw [eq_div_iff (sub_ne_zero.2 hne.symm), fastCauchyKernelPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X]
  exact (by rw [dividedDiffZero_def]; ring :
    -u * ((1 - fastKernelPoly l m).divX).eval (u * (z - ζ)) * (ζ - z) =
      (u * (z - ζ)) * (dividedDiffZero (fastKernelPoly l m)).eval (u * (z - ζ))).trans
    (eval_mul_dividedDiffZero (eval_zero_fastKernelPoly l m) _)

/-- Cauchy kernel remainder identity for `fastCauchyKernelPoly` when $z \neq \zeta$. -/
theorem inv_sub_eval_fastCauchyKernelPoly_of_ne (l : ℝ) (m : ℕ) (u : ℂ) {ζ z : ℂ}
    (hne : z ≠ ζ) : (ζ - z)⁻¹ - (fastCauchyKernelPoly l m u ζ).eval z =
      (fastKernelPoly l m).eval (u * (z - ζ)) / (ζ - z) := by
  have hsub_ne : ζ - z ≠ 0 := sub_ne_zero.2 hne.symm
  rw [eval_fastCauchyKernelPoly_of_ne l m u hne]; field_simp [hsub_ne]; ring

private lemma exists_norm_eval_divX_of_fattened_bound {l B : ℝ} (hl : 0 < l)
    {P : ℕ → ℂ[X]} (hP0 : ∀ m, (P m).eval 0 = 1)
    {C₀ C₁ : ℝ} (hC₀_pos : 0 < C₀) (hC₁_pos : 0 < C₁)
    (hC₀ : ∀ m : ℕ, 1 ≤ m → ∀ w ∈ shirokovFattenedSquare l (B / m), ‖(P m).eval w‖ ≤ C₀)
    (hC₁ : ∀ m : ℕ, 1 ≤ m → ∀ w ∈ shirokovFattenedSquare l ((l / 2) / m), ‖(P m).eval w‖ ≤ C₁) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ w ∈ shirokovFattenedSquare l (B / m),
      ‖((1 - P m).divX).eval w‖ ≤ C * (m / l) := by
  let C : ℝ := max (2 * (1 + C₀)) (2 * (1 + C₁))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun m hm w hw ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  let r : ℝ := l / (2 * m); have hr_pos : 0 < r := div_pos hl (by positivity)
  let Q : ℂ[X] := (1 - P m).divX
  have hQ_id : ∀ ξ : ℂ, ξ * Q.eval ξ = 1 - (P m).eval ξ := eval_mul_dividedDiffZero (hP0 m)
  rcases le_or_gt r ‖w‖ with hfar | hnear
  · have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr_pos hfar
    have hprod : ‖w‖ * ‖Q.eval w‖ ≤ 1 + C₀ := by
      rw [← Complex.norm_mul, hQ_id w]; exact (norm_sub_le _ _).trans (by simpa using hC₀ m hm w hw)
    exact (((le_div_iff₀' hw_pos).2 hprod).trans
      ((div_le_div_of_nonneg_left (by positivity) hr_pos hfar).trans_eq
        (by dsimp [r]; field_simp [hl.ne', hm_pos.ne']))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) r) := by
      rw [closure_ball (0 : ℂ) hr_pos.ne']; simpa using hnear.le
    have hfront : ∀ ξ ∈ frontier (Metric.ball (0 : ℂ) r),
        ‖Q.eval ξ‖ ≤ 2 * (1 + C₁) * (m / l) := by
      intro ξ hξ
      rw [frontier_ball (0 : ℂ) hr_pos.ne', Metric.mem_sphere, dist_zero_right] at hξ
      have hξ_mem : ξ ∈ shirokovFattenedSquare l ((l / 2) / m) := by
        have hr_eq : r = (l / 2) / m := by dsimp [r]; ring
        have hre_b := abs_le.1 (by simpa [hξ, hr_eq] using Complex.abs_re_le_norm ξ)
        have him_abs : |ξ.im| ≤ (l / 2) / m := by simpa [hξ, hr_eq] using Complex.abs_im_le_norm ξ
        have hnn : 0 ≤ (l / 2) / m := by positivity
        exact mem_shirokovFattenedSquare_iff.mpr ⟨by linarith, hre_b.2, by linarith⟩
      have hprod : r * ‖Q.eval ξ‖ ≤ 1 + C₁ := by
        rw [← hξ, ← Complex.norm_mul, hQ_id ξ]
        exact (norm_sub_le _ _).trans (by simpa using hC₁ m hm ξ hξ_mem)
      exact ((le_div_iff₀' hr_pos).2 hprod).trans_eq (by dsimp [r]; field_simp [hl.ne', hm_pos.ne'])
    exact (Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      Q.differentiable.diffContOnCl hfront hw_cl).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma exists_norm_eval_divX_fastKernelPoly_le {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ w ∈ shirokovFattenedSquare l (B / m),
      ‖((1 - fastKernelPoly l m).divX).eval w‖ ≤ C * (m / l) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_eval_fastKernelPoly_fattened_le hl hB
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_norm_eval_fastKernelPoly_fattened_le hl (B := l / 2) (by positivity)
  exact exists_norm_eval_divX_of_fattened_bound hl (eval_zero_fastKernelPoly l) hC₀_pos hC₁_pos
    (fun m hm w hw ↦ (hC₀ m hm w hw).trans (div_one_add_nonneg_le hC₀_pos.le (by positivity)))
    (fun m hm w hw ↦ (hC₁ m hm w hw).trans (div_one_add_nonneg_le hC₁_pos.le (by positivity)))

/-- Uniform $O(m / l)$ near-diagonal bound for `fastCauchyKernelPoly`. -/
theorem exists_norm_eval_fastCauchyKernelPoly_le {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ u ζ z : ℂ,
      ‖u‖ = 1 → u * (z - ζ) ∈ shirokovFattenedSquare l (B / m) →
      ‖(fastCauchyKernelPoly l m u ζ).eval z‖ ≤ C * (m / l) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_eval_divX_fastKernelPoly_le hl hB
  refine ⟨C, hC_pos, fun m hm u ζ z hu hw ↦ ?_⟩
  rw [fastCauchyKernelPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Complex.norm_mul, norm_neg, hu, one_mul]
  exact hC m hm (u * (z - ζ)) hw

/-- Quadratic pullback polynomial Cauchy kernel approximant of degree at most $8m - 1$
evaluating to $(1 - \mathrm{fastKernelPoly}_{l, m}(u(z^2 - \zeta^2))) / (\zeta - z)$ for
$z \neq \zeta$. -/
noncomputable def fastCauchyKernelQuadPoly (l : ℝ) (m : ℕ) (u ζ : ℂ) : ℂ[X] :=
  Polynomial.C (-u) * (Polynomial.X + Polynomial.C ζ) *
    ((1 - fastKernelPoly l m).divX).comp
      (Polynomial.C u * (Polynomial.X ^ 2 - Polynomial.C (ζ ^ 2)))

/-- Definitional formula for `fastCauchyKernelQuadPoly`. -/
theorem fastCauchyKernelQuadPoly_def (l : ℝ) (m : ℕ) (u ζ : ℂ) :
    fastCauchyKernelQuadPoly l m u ζ = Polynomial.C (-u) * (Polynomial.X + Polynomial.C ζ) *
      ((1 - fastKernelPoly l m).divX).comp
        (Polynomial.C u * (Polynomial.X ^ 2 - Polynomial.C (ζ ^ 2))) := by rfl

/-- For $0 < l$ and $1 \le m$, `fastCauchyKernelQuadPoly l m u ζ` has degree at most $8m - 1$. -/
theorem natDegree_fastCauchyKernelQuadPoly_le {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 1 ≤ m)
    (u ζ : ℂ) : (fastCauchyKernelQuadPoly l m u ζ).natDegree ≤ 8 * m - 1 := by
  have hQ := natDegree_divX_one_sub_fastKernelPoly_succ_le hl hm
  have hlin : (Polynomial.C (-u) * (Polynomial.X + Polynomial.C ζ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (by simp))
  have hquad : (Polynomial.C u * (Polynomial.X ^ 2 - Polynomial.C (ζ ^ 2))).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  have hdeg : (fastCauchyKernelQuadPoly l m u ζ).natDegree ≤
      1 + ((1 - fastKernelPoly l m).divX).natDegree * 2 := by
    rw [fastCauchyKernelQuadPoly_def]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add hlin (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hquad)))
  omega

/-- Off-diagonal evaluation identity for `fastCauchyKernelQuadPoly` when $z \neq \zeta$. -/
theorem eval_fastCauchyKernelQuadPoly_of_ne (l : ℝ) (m : ℕ) (u : ℂ) {ζ z : ℂ} (hne : z ≠ ζ) :
    (fastCauchyKernelQuadPoly l m u ζ).eval z =
      (1 - (fastKernelPoly l m).eval (u * (z ^ 2 - ζ ^ 2))) / (ζ - z) := by
  rw [eq_div_iff (sub_ne_zero.2 hne.symm), fastCauchyKernelQuadPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow]
  exact (by rw [dividedDiffZero_def]; ring :
    -u * (z + ζ) * ((1 - fastKernelPoly l m).divX).eval (u * (z ^ 2 - ζ ^ 2)) * (ζ - z) =
      (u * (z ^ 2 - ζ ^ 2)) *
        (dividedDiffZero (fastKernelPoly l m)).eval (u * (z ^ 2 - ζ ^ 2))).trans
    (eval_mul_dividedDiffZero (eval_zero_fastKernelPoly l m) _)

/-- Cauchy kernel remainder identity for `fastCauchyKernelQuadPoly` when $z \neq \zeta$. -/
theorem inv_sub_eval_fastCauchyKernelQuadPoly_of_ne (l : ℝ) (m : ℕ) (u : ℂ) {ζ z : ℂ}
    (hne : z ≠ ζ) : (ζ - z)⁻¹ - (fastCauchyKernelQuadPoly l m u ζ).eval z =
      (fastKernelPoly l m).eval (u * (z ^ 2 - ζ ^ 2)) / (ζ - z) := by
  have hsub_ne : ζ - z ≠ 0 := sub_ne_zero.2 hne.symm
  rw [eval_fastCauchyKernelQuadPoly_of_ne l m u hne]; field_simp [hsub_ne]; ring

/-- Uniform $O(\|z + \zeta\| (m / l))$ near-diagonal bound for `fastCauchyKernelQuadPoly`. -/
theorem exists_norm_eval_fastCauchyKernelQuadPoly_le {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ u ζ z : ℂ,
      ‖u‖ = 1 → u * (z ^ 2 - ζ ^ 2) ∈ shirokovFattenedSquare l (B / m) →
      ‖(fastCauchyKernelQuadPoly l m u ζ).eval z‖ ≤ C * ‖z + ζ‖ * (m / l) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_eval_divX_fastKernelPoly_le hl hB
  refine ⟨C, hC_pos, fun m hm u ζ z hu hw ↦ ?_⟩
  rw [fastCauchyKernelQuadPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow, Complex.norm_mul, norm_neg, hu,
    one_mul]
  exact (mul_le_mul_of_nonneg_left (hC m hm _ hw) (norm_nonneg _)).trans_eq (by ring)

/-- Squared-needle quadratic pullback Cauchy kernel polynomial of degree at most $16m - 1$,
evaluating to $(1 - \mathrm{fastKernelSqPoly}_{l, m}(u(z^2 - \zeta^2))) / (\zeta - z)$ for
$z \neq \zeta$. -/
noncomputable def fastCauchyKernelQuadSqPoly (l : ℝ) (m : ℕ) (u ζ : ℂ) : ℂ[X] :=
  Polynomial.C (-u) * (Polynomial.X + Polynomial.C ζ) *
    ((1 - fastKernelSqPoly l m).divX).comp
      (Polynomial.C u * (Polynomial.X ^ 2 - Polynomial.C (ζ ^ 2)))

/-- Definitional formula for `fastCauchyKernelQuadSqPoly`. -/
theorem fastCauchyKernelQuadSqPoly_def (l : ℝ) (m : ℕ) (u ζ : ℂ) :
    fastCauchyKernelQuadSqPoly l m u ζ = Polynomial.C (-u) * (Polynomial.X + Polynomial.C ζ) *
      ((1 - fastKernelSqPoly l m).divX).comp
        (Polynomial.C u * (Polynomial.X ^ 2 - Polynomial.C (ζ ^ 2))) := by rfl

/-- For $0 < l$ and $1 \le m$, `fastCauchyKernelQuadSqPoly l m u ζ` has degree at most $16m - 1$. -/
theorem natDegree_fastCauchyKernelQuadSqPoly_le {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 1 ≤ m)
    (u ζ : ℂ) : (fastCauchyKernelQuadSqPoly l m u ζ).natDegree ≤ 16 * m - 1 := by
  have hQ : ((1 - fastKernelSqPoly l m).divX).natDegree + 1 ≤ 8 * m := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    have hsub : (1 - fastKernelSqPoly l m).natDegree ≤ 8 * m :=
      (Polynomial.natDegree_sub_le _ _).trans (by simpa using natDegree_fastKernelSqPoly_le hl m)
    omega
  have hlin : (Polynomial.C (-u) * (Polynomial.X + Polynomial.C ζ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (by simp))
  have hquad : (Polynomial.C u * (Polynomial.X ^ 2 - Polynomial.C (ζ ^ 2))).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  have hdeg : (fastCauchyKernelQuadSqPoly l m u ζ).natDegree ≤
      1 + ((1 - fastKernelSqPoly l m).divX).natDegree * 2 := by
    rw [fastCauchyKernelQuadSqPoly_def]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add hlin (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hquad)))
  omega

/-- Cauchy kernel remainder identity for `fastCauchyKernelQuadSqPoly` when $z \neq \zeta$. -/
theorem inv_sub_eval_fastCauchyKernelQuadSqPoly_of_ne (l : ℝ) (m : ℕ) (u : ℂ) {ζ z : ℂ}
    (hne : z ≠ ζ) : (ζ - z)⁻¹ - (fastCauchyKernelQuadSqPoly l m u ζ).eval z =
      ((fastKernelPoly l m).eval (u * (z ^ 2 - ζ ^ 2))) ^ 2 / (ζ - z) := by
  have hsub_ne : ζ - z ≠ 0 := sub_ne_zero.2 hne.symm
  have hev : (fastCauchyKernelQuadSqPoly l m u ζ).eval z =
      (1 - (fastKernelSqPoly l m).eval (u * (z ^ 2 - ζ ^ 2))) / (ζ - z) := by
    rw [eq_div_iff hsub_ne, fastCauchyKernelQuadSqPoly_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow]
    exact (by rw [dividedDiffZero_def]; ring :
      -u * (z + ζ) * ((1 - fastKernelSqPoly l m).divX).eval (u * (z ^ 2 - ζ ^ 2)) * (ζ - z) =
        (u * (z ^ 2 - ζ ^ 2)) *
          (dividedDiffZero (fastKernelSqPoly l m)).eval (u * (z ^ 2 - ζ ^ 2))).trans
      (eval_mul_dividedDiffZero (eval_zero_fastKernelSqPoly l m) _)
  rw [hev, eval_fastKernelSqPoly]; field_simp [hsub_ne]; ring

/-- Uniform $O(\|z + \zeta\| (m / l))$ near-diagonal bound for `fastCauchyKernelQuadSqPoly`. -/
theorem exists_norm_eval_fastCauchyKernelQuadSqPoly_le {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ u ζ z : ℂ,
      ‖u‖ = 1 → u * (z ^ 2 - ζ ^ 2) ∈ shirokovFattenedSquare l (B / m) →
      ‖(fastCauchyKernelQuadSqPoly l m u ζ).eval z‖ ≤ C * ‖z + ζ‖ * (m / l) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_eval_fastKernelPoly_fattened_le hl hB
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_norm_eval_fastKernelPoly_fattened_le hl (B := l / 2) (by positivity)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_eval_divX_of_fattened_bound hl
    (eval_zero_fastKernelSqPoly l) (sq_pos_of_pos hC₀_pos) (sq_pos_of_pos hC₁_pos)
    (fun m hm w hw ↦ by
      rw [eval_fastKernelSqPoly, Complex.norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((hC₀ m hm w hw).trans (div_one_add_nonneg_le hC₀_pos.le (by positivity))) 2)
    (fun m hm w hw ↦ by
      rw [eval_fastKernelSqPoly, Complex.norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((hC₁ m hm w hw).trans (div_one_add_nonneg_le hC₁_pos.le (by positivity))) 2)
  refine ⟨C, hC_pos, fun m hm u ζ z hu hw ↦ ?_⟩
  rw [fastCauchyKernelQuadSqPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow, Complex.norm_mul, norm_neg, hu,
    one_mul]
  exact (mul_le_mul_of_nonneg_left (hC m hm _ hw) (norm_nonneg _)).trans_eq (by ring)

/-! ### 3. Coefficient-Wise Polynomial Interval Integration -/

/-- Coefficient-wise interval integral producing a polynomial of degree at most $d$. -/
noncomputable def polyIntervalIntegral (a b : ℝ) (d : ℕ) (F : ℝ → ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (∫ t in a..b, (F t).coeff k) * Polynomial.X ^ k

/-- Definitional formula for `polyIntervalIntegral`. -/
theorem polyIntervalIntegral_def (a b : ℝ) (d : ℕ) (F : ℝ → ℂ[X]) :
    polyIntervalIntegral a b d F = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (∫ t in a..b, (F t).coeff k) * Polynomial.X ^ k := by rfl

/-- `polyIntervalIntegral a b d F` has degree at most $d$. -/
theorem natDegree_polyIntervalIntegral_le (a b : ℝ) (d : ℕ) (F : ℝ → ℂ[X]) :
    (polyIntervalIntegral a b d F).natDegree ≤ d := by
  rw [polyIntervalIntegral_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

/-- Pointwise evaluation continuity of a bounded-degree family implies coefficient continuity. -/
theorem continuousOn_coeff_of_continuousOn_eval {a b : ℝ} {d : ℕ} {F : ℝ → ℂ[X]}
    (hdeg : ∀ t ∈ Set.uIcc a b, (F t).natDegree ≤ d)
    (hcont : ∀ z : ℂ, ContinuousOn (fun t ↦ (F t).eval z) (Set.uIcc a b)) (k : ℕ) :
    ContinuousOn (fun t ↦ (F t).coeff k) (Set.uIcc a b) := by
  let s : Finset ℕ := Finset.range (d + 1)
  have hvs : Set.InjOn (Nat.cast : ℕ → ℂ) s := Nat.cast_injective.injOn
  have heq : Set.EqOn
      (fun t ↦ ∑ j ∈ s, (F t).eval (j : ℂ) * (Lagrange.basis s Nat.cast j).coeff k)
      (fun t ↦ (F t).coeff k) (Set.uIcc a b) := by
    intro t ht; dsimp only
    have hdeg_lt : (F t).degree < (s.card : WithBot ℕ) := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le (hdeg t ht)))
    conv_rhs => rw [Lagrange.eq_interpolate hvs hdeg_lt]
    simp [Lagrange.interpolate_apply, mul_comm]
  exact (continuousOn_finsetSum s fun j _ ↦ (hcont (j : ℂ)).mul continuousOn_const).congr heq.symm

/-- Pointwise evaluation continuity of a bounded-degree family implies interval integrability of
each coefficient on `a..b`. -/
theorem intervalIntegrable_coeff_of_continuousOn {a b : ℝ} {d : ℕ} {F : ℝ → ℂ[X]}
    (hdeg : ∀ t ∈ Set.uIcc a b, (F t).natDegree ≤ d)
    (hcont : ∀ z : ℂ, ContinuousOn (fun t ↦ (F t).eval z) (Set.uIcc a b)) (k : ℕ) :
    IntervalIntegrable (fun t ↦ (F t).coeff k) MeasureTheory.volume a b :=
  (continuousOn_coeff_of_continuousOn_eval hdeg hcont k).intervalIntegrable

/-- Interval integrability of scalar-weighted bounded-degree polynomial coefficients on `a..b`. -/
theorem intervalIntegrable_coeff_C_mul_of_continuousOn {a b : ℝ} {d : ℕ} {g : ℝ → ℂ}
    {F : ℝ → ℂ[X]} (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hdeg : ∀ t ∈ Set.uIcc a b, (F t).natDegree ≤ d)
    (hcont : ∀ z : ℂ, ContinuousOn (fun t ↦ (F t).eval z) (Set.uIcc a b)) (k : ℕ) :
    IntervalIntegrable (fun t ↦ (Polynomial.C (g t) * F t).coeff k) MeasureTheory.volume a b := by
  simpa only [Polynomial.coeff_C_mul] using
    hg.mul_continuousOn (continuousOn_coeff_of_continuousOn_eval hdeg hcont k)

/-- Evaluating `polyIntervalIntegral a b d F` commutes with the interval integral. -/
theorem eval_polyIntervalIntegral {a b : ℝ} {d : ℕ} {F : ℝ → ℂ[X]}
    (hdeg : ∀ t ∈ Set.uIcc a b, (F t).natDegree ≤ d)
    (hint : ∀ k ≤ d, IntervalIntegrable (fun t ↦ (F t).coeff k) MeasureTheory.volume a b)
    (z : ℂ) : (polyIntervalIntegral a b d F).eval z = ∫ t in a..b, (F t).eval z := by
  rw [polyIntervalIntegral_def, Polynomial.eval_finsetSum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (Polynomial.C (∫ t in a..b, (F t).coeff k) * Polynomial.X ^ k).eval z =
        ∫ t in a..b, (F t).coeff k * z ^ k := fun k _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact (intervalIntegral.integral_mul_const (z ^ k) (fun t ↦ (F t).coeff k)).symm
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
  · exact intervalIntegral.integral_congr fun t ht ↦
      (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg t ht)) z).symm
  · exact fun k hk ↦ (hint k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).mul_const (z ^ k)

end Papers.arxiv_2210_09567

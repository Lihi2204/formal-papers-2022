module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Papers.arxiv_2210_07964.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Closed-Frustum Convergence and Divergence of the Frustum Srivastava $F^{(3)}$ Series

This module establishes the closed-form combinatorial term identity, sharp closed-frustum absolute
convergence, and exterior divergence for the specialized Srivastava triple hypergeometric series
`frustumSrivastavaF3` appearing in the closed-form curved surface area of a triaxial hemiellipsoid
frustum, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_07964.srivastavaF3Term_frustum`: exact combinatorial factorization of the
  `(m, n, p)`-term via central half-binomial coefficients and binomial coefficients.
* `Papers.arxiv_2210_07964.summable_norm_srivastavaF3Term_frustum` and
  `summable_srivastavaF3Term_frustum`: absolute and unconditional convergence on the closed domain
  `0 ≤ x < 1`, `0 ≤ y < 1`, `|z| ≤ (1 - x) * (1 - y)`.
* `Papers.arxiv_2210_07964.not_summable_srivastavaF3Term_frustum`: divergence whenever
  `0 ≤ x < 1`, `0 ≤ y < 1`, and `(1 - x) * (1 - y) < |z|`.

## Source correspondence

Formalizes the sharp convergence analysis of the triple series in
`Frustum.tex` (`arXiv:2210.07964v1`):

* Section `\label{IP}`, Eqs. (`E12.20`–`A13.2`, L203–226) and Section `\label{T20.3}`, Theorem 3.1
  (`\label{TH4}`, L360–373): `srivastavaF3Term_frustum`,
  `summable_norm_srivastavaF3Term_frustum`, `summable_srivastavaF3Term_frustum`,
  `not_summable_srivastavaF3Term_frustum`.

## Formalization Notes

Theorem 3.1 (`\label{TH4}`, `Frustum.tex:360–373`) omits the inequality `|z| ≤ (1 - x) * (1 - y)`
(i.e. `c^2 γ^2 ≤ b^2 (1 - γ^2)`); `not_summable_srivastavaF3Term_frustum` proves that the triple
series diverges strictly outside this closed region.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07964

open Filter Finset Hypergeometric Polynomial Set
open scoped Nat Real Topology

private lemma ascPochhammer_nat_add_one_eval (a k : ℕ) :
    (ascPochhammer ℝ k).eval ((a : ℝ) + 1) = (k ! : ℝ) * (((k + a).choose a : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    have hch : (k + a + 1) * (k + a).choose a = (k + 1 + a).choose a * (k + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (k + a) k
      rw [Nat.choose_symm_add] at h1
      rw [show k + a + 1 = (k + 1) + a by omega, Nat.choose_symm_add] at h1
      convert h1 using 2
      omega
    have hchR : ((k + a + 1 : ℕ) : ℝ) * (((k + a).choose a : ℕ) : ℝ) =
        (((k + 1 + a).choose a : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hch
    push_cast at hchR ⊢
    linear_combination (k ! : ℝ) * hchR

private lemma ascPochhammer_two_eval (k : ℕ) :
    (ascPochhammer ℝ k).eval (2 : ℝ) = (k ! : ℝ) * ((k : ℝ) + 1) := by
  have h := ascPochhammer_nat_add_one_eval 1 k
  norm_num at h
  exact h

private lemma factorial_add_one_eq_choose (k p : ℕ) :
    (((k + p + 1)! : ℕ) : ℝ) =
      ((p : ℝ) + 1) * (p ! : ℝ) * (k ! : ℝ) * (((k + p + 1).choose (p + 1) : ℕ) : ℝ) := by
  have h1 : (k + p + 1).choose (p + 1) * (p + 1)! * k ! = (k + p + 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p + 1 ≤ k + p + 1 by omega)
    rwa [show k + p + 1 - (p + 1) = k by omega] at h
  have h1R : (((k + p + 1).choose (p + 1) : ℕ) : ℝ) * ((p + 1)! : ℝ) * (k ! : ℝ) =
      (((k + p + 1)! : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [Nat.factorial_succ] at h1R
  push_cast at h1R ⊢
  linear_combination -h1R

/-- Exact combinatorial factorization of the `(m, n, p)`-term of the frustum Srivastava $F^{(3)}$
series in terms of `Real.centralBinomHalf` and binomial coefficients. -/
theorem srivastavaF3Term_frustum (x y z : ℝ) (m n p : ℕ) :
    srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (m, n, p) =
      (3 / (((n : ℝ) + 1) * ((n : ℝ) + (p : ℝ) + 3))) *
        Real.centralBinomHalf p * Real.centralBinomHalf m *
        ((((m + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ m) *
        ((((n + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ n) * z ^ p := by
  rw [srivastavaF3Term_def, srivastavaLambda_def]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
  have hp1 : (ascPochhammer ℝ (n + p)).eval 2 = (((n + p + 1)! : ℕ) : ℝ) := by
    rw [ascPochhammer_two_eval, Nat.factorial_succ]; push_cast; ring
  have hp2 : (ascPochhammer ℝ (n + p)).eval 3 =
      (((n + p)! : ℕ) : ℝ) * (((n + p + 2).choose 2 : ℕ) : ℝ) := by
    have h := ascPochhammer_nat_add_one_eval 2 (n + p)
    norm_num at h
    exact h
  have hp3 : (ascPochhammer ℝ (m + p)).eval 2 = (((m + p + 1)! : ℕ) : ℝ) := by
    rw [ascPochhammer_two_eval, Nat.factorial_succ]; push_cast; ring
  have hp4 : (ascPochhammer ℝ (n + p)).eval 4 =
      (((n + p)! : ℕ) : ℝ) * (((n + p + 3).choose 3 : ℕ) : ℝ) := by
    have h := ascPochhammer_nat_add_one_eval 3 (n + p)
    norm_num at h
    exact h
  have hp5 : (ascPochhammer ℝ m).eval 1 = (m ! : ℝ) := by
    have h := ascPochhammer_nat_add_one_eval 0 m
    rw [Nat.cast_zero, zero_add, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    exact h
  have hp6 : (ascPochhammer ℝ n).eval 1 = (n ! : ℝ) := by
    have h := ascPochhammer_nat_add_one_eval 0 n
    rw [Nat.cast_zero, zero_add, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    exact h
  have hcb_m : (ascPochhammer ℝ m).eval (1 / 2 : ℝ) = (m ! : ℝ) * Real.centralBinomHalf m := by
    rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial m,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  have hcb_p : (ascPochhammer ℝ p).eval (1 / 2 : ℝ) = (p ! : ℝ) * Real.centralBinomHalf p := by
    rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial p,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.factorial_ne_zero)]
  rw [hp1, hp2, hp3, hp4, hp5, hp6, ascPochhammer_two_eval n, ascPochhammer_two_eval p,
    hcb_m, hcb_p, factorial_add_one_eq_choose m p, factorial_add_one_eq_choose n p]
  have hc3_pos : (0 : ℝ) < (((n + p + 3).choose 3 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h34 : ((n : ℝ) + (p : ℝ) + 3) * (((n + p + 2).choose 2 : ℕ) : ℝ) =
      3 * (((n + p + 3).choose 3 : ℕ) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n + p + 2) 2
    have hR : ((n + p + 3 : ℕ) : ℝ) * (((n + p + 2).choose 2 : ℕ) : ℝ) =
        (((n + p + 3).choose 3 : ℕ) : ℝ) * (3 : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linear_combination hR
  have hfac_np : (0 : ℝ) < (((n + p)! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_m : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_n : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_p : (0 : ℝ) < (p ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  linear_combination
    (Real.centralBinomHalf p * Real.centralBinomHalf m *
      ((((m + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ m) *
      ((((n + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ n) * z ^ p) * h34

private lemma hasSum_choose_add_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (p : ℕ) :
    HasSum (fun k : ℕ ↦ (((k + p + 1).choose (p + 1) : ℕ) : ℝ) * t ^ k * (1 - t) ^ p)
      (1 / (1 - t) ^ 2) := by
  have hball : t ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, eNorm_one, ENNReal.ofReal_lt_one,
      abs_of_nonneg ht0]
    exact ht1
  have hpow := (Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero (p + 1) one_ne_zero).hasSum hball
  rw [zero_add] at hpow
  have hpow' : HasSum (fun k : ℕ ↦ (((k + p + 1).choose (p + 1) : ℕ) : ℝ) * t ^ k)
      (1 / (1 - t) ^ (p + 2)) := by
    refine hpow.congr_fun fun k ↦ ?_
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, Finset.prod_const, Finset.card_fin, smul_eq_mul,
      one_pow, inv_one, one_mul]
    rw [show k + p + 1 = p + 1 + k by omega, mul_comm]
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  convert hpow'.mul_right ((1 - t) ^ p) using 1
  rw [pow_add (1 - t) p 2]
  field_simp

private lemma centralBinomHalf_div_succ_eq (p : ℕ) :
    Real.centralBinomHalf p / ((p : ℝ) + 1) = 2 * |Ring.choose (1 / 2 : ℝ) (p + 1)| := by
  rw [Real.abs_ringChoose_one_half_succ, Real.centralBinomHalf_sub_succ]
  field_simp

private def frustumMajorant (x y : ℝ) (q : ℕ × ℕ × ℕ) : ℝ :=
  6 * |Ring.choose (1 / 2 : ℝ) (q.2.2 + 1)| *
    ((((q.1 + q.2.2 + 1).choose (q.2.2 + 1) : ℕ) : ℝ) * x ^ q.1 * (1 - x) ^ q.2.2) *
    ((((q.2.1 + q.2.2 + 1).choose (q.2.2 + 1) : ℕ) : ℝ) * y ^ q.2.1 * (1 - y) ^ q.2.2)

private lemma summable_frustumMajorant {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (frustumMajorant x y) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1.le
  let e : ℕ × ℕ × ℕ ≃ ℕ × (ℕ × ℕ) :=
    { toFun := fun q ↦ (q.2.2, (q.1, q.2.1))
      invFun := fun r ↦ (r.2.1, (r.2.2, r.1))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← e.symm.summable_iff]
  have hnn : ∀ r : ℕ × (ℕ × ℕ), 0 ≤ frustumMajorant x y (e.symm r) := fun r ↦ by
    dsimp only [e, frustumMajorant]
    positivity
  refine (summable_prod_of_nonneg hnn).2 ⟨fun p ↦ ?_, ?_⟩
  · have hx_sum := (hasSum_choose_add_mul_pow hx0 hx1 p).summable
    have hy_sum := (hasSum_choose_add_mul_pow hy0 hy1 p).summable
    have hprod := (hx_sum.mul_of_nonneg hy_sum
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
      (6 * |Ring.choose (1 / 2 : ℝ) (p + 1)|)
    have heq : (fun q : ℕ × ℕ ↦ frustumMajorant x y (e.symm (p, q))) =
        fun q : ℕ × ℕ ↦ frustumMajorant x y (q.1, q.2, p) := rfl
    rw [heq]
    refine hprod.congr fun q ↦ ?_
    dsimp only [frustumMajorant]
    ring
  · have htsum : ∀ p : ℕ, ∑' q : ℕ × ℕ, frustumMajorant x y (e.symm (p, q)) =
        (6 * ((1 / (1 - x) ^ 2) * (1 / (1 - y) ^ 2))) *
          |Ring.choose (1 / 2 : ℝ) (p + 1)| := fun p ↦ by
      have hx_sum := hasSum_choose_add_mul_pow hx0 hx1 p
      have hy_sum := hasSum_choose_add_mul_pow hy0 hy1 p
      have hcongr : (fun q : ℕ × ℕ ↦ frustumMajorant x y (e.symm (p, q))) =
          fun q : ℕ × ℕ ↦
            (6 * |Ring.choose (1 / 2 : ℝ) (p + 1)|) *
              (((((q.1 + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ q.1 * (1 - x) ^ p) *
               ((((q.2 + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ q.2 * (1 - y) ^ p)) := by
        ext q
        change frustumMajorant x y (q.1, q.2, p) = _
        dsimp only [frustumMajorant]
        ring
      rw [hcongr, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hx_sum.summable.norm
        hy_sum.summable.norm, hx_sum.tsum_eq, hy_sum.tsum_eq]
      ring
    simp_rw [htsum]
    exact Real.hasSum_abs_ringChoose_one_half_succ.summable.mul_left _

/-- Absolute summability of the frustum Srivastava $F^{(3)}$ series on the closed region
`0 ≤ x < 1`, `0 ≤ y < 1`, `|z| ≤ (1 - x) * (1 - y)`. -/
theorem summable_norm_srivastavaF3Term_frustum {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hz : |z| ≤ (1 - x) * (1 - y)) :
    Summable (fun q : ℕ × ℕ × ℕ ↦
      ‖srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z q‖) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  refine summable_norm_srivastavaF3Term_of_dom _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (summable_frustumMajorant hx0 hx1 hy0 hy1) ?_
  rintro ⟨m, n, p⟩
  rw [srivastavaF3Term_frustum]
  have hcb_m_pos : 0 < Real.centralBinomHalf m := Real.centralBinomHalf_pos m
  have hcb_p_pos : 0 < Real.centralBinomHalf p := Real.centralBinomHalf_pos p
  have hpre_nn : 0 ≤ (3 / (((n : ℝ) + 1) * ((n : ℝ) + (p : ℝ) + 3))) *
      Real.centralBinomHalf p * Real.centralBinomHalf m *
      ((((m + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ m) *
      ((((n + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ n) := by
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpre_nn, abs_pow]
  have hz_pow : |z| ^ p ≤ (1 - x) ^ p * (1 - y) ^ p := by
    calc
      |z| ^ p ≤ ((1 - x) * (1 - y)) ^ p := pow_le_pow_left₀ (abs_nonneg z) hz p
      _ = (1 - x) ^ p * (1 - y) ^ p := mul_pow (1 - x) (1 - y) p
  have hrat : 3 / (((n : ℝ) + 1) * ((n : ℝ) + (p : ℝ) + 3)) ≤ 3 / ((p : ℝ) + 1) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (p : ℝ) + 1 ≤ (n : ℝ) + (p : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hcb_m_le : Real.centralBinomHalf m ≤ 1 := Real.centralBinomHalf_le_one m
  have hbm_nn : 0 ≤ (((m + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ m := by positivity
  have hbn_nn : 0 ≤ (((n + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ n := by positivity
  have hstep1 : (3 / (((n : ℝ) + 1) * ((n : ℝ) + (p : ℝ) + 3))) *
      Real.centralBinomHalf p * Real.centralBinomHalf m ≤
      6 * |Ring.choose (1 / 2 : ℝ) (p + 1)| := by
    calc
      (3 / (((n : ℝ) + 1) * ((n : ℝ) + (p : ℝ) + 3))) *
          Real.centralBinomHalf p * Real.centralBinomHalf m
          ≤ (3 / ((p : ℝ) + 1)) * Real.centralBinomHalf p * 1 := by
            gcongr
      _ = 3 * (Real.centralBinomHalf p / ((p : ℝ) + 1)) := by ring
      _ = 6 * |Ring.choose (1 / 2 : ℝ) (p + 1)| := by
            rw [centralBinomHalf_div_succ_eq]; ring
  calc
    (3 / (((n : ℝ) + 1) * ((n : ℝ) + (p : ℝ) + 3))) *
        Real.centralBinomHalf p * Real.centralBinomHalf m *
        ((((m + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ m) *
        ((((n + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ n) * |z| ^ p
        ≤ (6 * |Ring.choose (1 / 2 : ℝ) (p + 1)|) *
            ((((m + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ m) *
            ((((n + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ n) *
            ((1 - x) ^ p * (1 - y) ^ p) := by
          gcongr
    _ = frustumMajorant x y (m, n, p) := by
          dsimp only [frustumMajorant]
          ring

/-- Summability of the frustum Srivastava $F^{(3)}$ series on the closed region
`0 ≤ x < 1`, `0 ≤ y < 1`, `|z| ≤ (1 - x) * (1 - y)`. -/
theorem summable_srivastavaF3Term_frustum {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hz : |z| ≤ (1 - x) * (1 - y)) :
    Summable (srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
      ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z) :=
  (summable_norm_srivastavaF3Term_frustum hx0 hx1 hy0 hy1 hz).of_norm

private lemma binom_adj_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {N k : ℕ} (hkN : k < N) :
    (((k : ℝ) + 1) * (1 - t) ≤ ((N - k : ℕ) : ℝ) * t →
      ((N.choose k : ℕ) : ℝ) * t ^ k * (1 - t) ^ (N - k) ≤
        ((N.choose (k + 1) : ℕ) : ℝ) * t ^ (k + 1) * (1 - t) ^ (N - (k + 1))) ∧
    (((N - k : ℕ) : ℝ) * t ≤ ((k : ℝ) + 1) * (1 - t) →
      ((N.choose (k + 1) : ℕ) : ℝ) * t ^ (k + 1) * (1 - t) ^ (N - (k + 1)) ≤
        ((N.choose k : ℕ) : ℝ) * t ^ k * (1 - t) ^ (N - k)) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hch : ((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
      ((N.choose k : ℕ) : ℝ) * ((N - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N k
  have hpow_eq : (1 - t) ^ (N - k) = (1 - t) * (1 - t) ^ (N - (k + 1)) := by
    rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ']
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  constructor
  · intro hcond
    refine le_of_mul_le_mul_left ?_ hk1_pos
    rw [hpow_eq, pow_succ]
    calc
      ((k : ℝ) + 1) * (((N.choose k : ℕ) : ℝ) * t ^ k * ((1 - t) * (1 - t) ^ (N - (k + 1))))
          = ((N.choose k : ℕ) : ℝ) * (((k : ℝ) + 1) * (1 - t)) *
              (t ^ k * (1 - t) ^ (N - (k + 1))) := by ring
      _ ≤ ((N.choose k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * t) *
              (t ^ k * (1 - t) ^ (N - (k + 1))) := by gcongr
      _ = (((N.choose k : ℕ) : ℝ) * ((N - k : ℕ) : ℝ)) *
              (t ^ k * t * (1 - t) ^ (N - (k + 1))) := by ring
      _ = (((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1)) *
              (t ^ k * t * (1 - t) ^ (N - (k + 1))) := by rw [← hch]
      _ = ((k : ℝ) + 1) *
              (((N.choose (k + 1) : ℕ) : ℝ) * (t ^ k * t) * (1 - t) ^ (N - (k + 1))) := by ring
  · intro hcond
    refine le_of_mul_le_mul_left ?_ hk1_pos
    rw [hpow_eq, pow_succ]
    calc
      ((k : ℝ) + 1) * (((N.choose (k + 1) : ℕ) : ℝ) * (t ^ k * t) * (1 - t) ^ (N - (k + 1)))
          = (((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1)) *
              (t ^ k * t * (1 - t) ^ (N - (k + 1))) := by ring
      _ = (((N.choose k : ℕ) : ℝ) * ((N - k : ℕ) : ℝ)) *
              (t ^ k * t * (1 - t) ^ (N - (k + 1))) := by rw [hch]
      _ = ((N.choose k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * t) *
              (t ^ k * (1 - t) ^ (N - (k + 1))) := by ring
      _ ≤ ((N.choose k : ℕ) : ℝ) * (((k : ℝ) + 1) * (1 - t)) *
              (t ^ k * (1 - t) ^ (N - (k + 1))) := by gcongr
      _ = ((k : ℝ) + 1) * (((N.choose k : ℕ) : ℝ) * t ^ k *
              ((1 - t) * (1 - t) ^ (N - (k + 1)))) := by ring

private lemma binom_mode_lower_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (p : ℕ) :
    1 / ((Nat.floor ((t / (1 - t)) * p) : ℝ) + p + 1) ≤
      (((Nat.floor ((t / (1 - t)) * p) + p).choose p : ℕ) : ℝ) *
        t ^ Nat.floor ((t / (1 - t)) * p) * (1 - t) ^ p := by
  set m := Nat.floor ((t / (1 - t)) * p)
  set N := m + p
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hu_nn : 0 ≤ (t / (1 - t)) * p := by positivity
  have hm_le : (m : ℝ) ≤ (t * p) / (1 - t) := by
    rw [← div_mul_eq_mul_div]
    exact Nat.floor_le hu_nn
  have hlt_m : (t * p) / (1 - t) < (m : ℝ) + 1 := by
    rw [← div_mul_eq_mul_div]
    exact Nat.lt_floor_add_one _
  have hm_le_Nt : (m : ℝ) ≤ (N : ℝ) * t := by
    have h1 : (m : ℝ) * (1 - t) ≤ t * p := (le_div_iff₀ h1t).mp hm_le
    push_cast [N]
    linarith
  have hN1t_lt : ((N : ℝ) + 1) * t < (m : ℝ) + 1 := by
    have h1 : t * p < ((m : ℝ) + 1) * (1 - t) := (div_lt_iff₀ h1t).mp hlt_m
    push_cast [N]
    linarith
  let b : ℕ → ℝ := fun k ↦ ((N.choose k : ℕ) : ℝ) * t ^ k * (1 - t) ^ (N - k)
  have hb_step_up : ∀ k, k < m → b k ≤ b (k + 1) := fun k hkm ↦ by
    have hkN : k < N := by omega
    refine (binom_adj_le ht0 ht1 hkN).1 ?_
    rw [Nat.cast_sub hkN.le]
    have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    have hNt : (m : ℝ) ≤ ((N : ℝ) + 1) * t := hm_le_Nt.trans (by linarith)
    linarith
  have hb_step_down : ∀ k, m ≤ k → k < N → b (k + 1) ≤ b k := fun k hmk hkN ↦ by
    refine (binom_adj_le ht0 ht1 hkN).2 ?_
    rw [Nat.cast_sub hkN.le]
    have hk1 : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmk
    linarith
  have hb_left : ∀ d k, k + d = m → b k ≤ b m := fun d ↦ by
    induction d with
    | zero => intro k hk; rw [add_zero] at hk; rw [hk]
    | succ d ih =>
      intro k hk
      exact (hb_step_up k (by omega)).trans (ih (k + 1) (by omega))
  have hb_right : ∀ d, m + d ≤ N → b (m + d) ≤ b m := fun d ↦ by
    induction d with
    | zero => intro _; rw [add_zero]
    | succ d ih =>
      intro hd
      exact (hb_step_down (m + d) (by omega) (by omega)).trans (ih (by omega))
  have hb_max : ∀ k ∈ range (N + 1), b k ≤ b m := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    obtain hkm | hmk := le_total k m
    · exact hb_left (m - k) k (by omega)
    · simpa [show m + (k - m) = k by omega] using hb_right (k - m) (by omega)
  have hsum : ∑ k ∈ range (N + 1), b k = 1 := by
    have h := (add_pow t (1 - t) N).symm
    simpa [b, add_sub_cancel, one_pow, mul_comm, mul_left_comm, mul_assoc] using h
  have hle : 1 ≤ ((N : ℝ) + 1) * b m := by
    calc
      (1 : ℝ) = ∑ k ∈ range (N + 1), b k := hsum.symm
      _ ≤ ∑ _k ∈ range (N + 1), b m := Finset.sum_le_sum hb_max
      _ = ((N : ℝ) + 1) * b m := by simp [card_range]
  have hbm_eq : b m = (((m + p).choose p : ℕ) : ℝ) * t ^ m * (1 - t) ^ p := by
    dsimp only [b]
    rw [show N.choose m = (m + p).choose p by rw [Nat.choose_symm_add],
      show N - m = p by omega]
  rw [← hbm_eq, div_le_iff₀ (by positivity)]
  push_cast [N] at hle
  linarith

private lemma centralBinomHalf_lower_linear (k : ℕ) :
    1 / (2 * ((k : ℝ) + 1)) ≤ Real.centralBinomHalf k := by
  cases k with
  | zero =>
    rw [Real.centralBinomHalf_zero]
    norm_num
  | succ j =>
    have h1 := Real.inv_two_mul_sqrt_le_centralBinomHalf (Nat.succ_pos j)
    have hsq : Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
      have hj : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    have h2 : 1 / (2 * (((j + 1 : ℕ) : ℝ) + 1)) ≤ 1 / (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact h2.trans h1

private lemma floor_mul_div_add_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (p : ℕ) :
    (Nat.floor ((t / (1 - t)) * p) : ℝ) + p + 1 ≤ ((p : ℝ) + 1) / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hm_le : (Nat.floor ((t / (1 - t)) * p) : ℝ) ≤ (t * p) / (1 - t) := by
    rw [← div_mul_eq_mul_div]
    exact Nat.floor_le (by positivity)
  rw [le_div_iff₀ h1t]
  have hmul : (Nat.floor ((t / (1 - t)) * p) : ℝ) * (1 - t) ≤ t * p :=
    (le_div_iff₀ h1t).mp hm_le
  nlinarith

private lemma tendsto_pow_div_add_one_pow_atTop {r : ℝ} (hr : 1 < r) (k : ℕ) :
    Tendsto (fun p : ℕ ↦ r ^ p / ((p : ℝ) + 1) ^ k) atTop atTop := by
  set δ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  let C : ℝ := δ ^ (k + 1) / ((((k + 1)! : ℕ) : ℝ) * 4 ^ (k + 1))
  have hC : 0 < C := by positivity
  have hlow : ∀ p : ℕ, 2 * (k + 1) ≤ p → C * ((p : ℝ) + 1) ≤ r ^ p / ((p : ℝ) + 1) ^ k := by
    intro p hp
    have hdesc : ∀ m : ℕ, m ≤ k + 1 → (p + 1) ^ m ≤ 4 ^ m * p.descFactorial m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [pow_succ, Nat.descFactorial_succ]
        have hstep : p + 1 ≤ 4 * (p - m) := by omega
        calc
          (p + 1) ^ m * (p + 1) ≤ (4 ^ m * p.descFactorial m) * (4 * (p - m)) :=
            Nat.mul_le_mul (ih (by omega)) hstep
          _ = 4 ^ (m + 1) * ((p - m) * p.descFactorial m) := by ring
    have hnat : (p + 1) ^ (k + 1) ≤ 4 ^ (k + 1) * ((k + 1)! * p.choose (k + 1)) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact hdesc (k + 1) le_rfl
    have hreal : ((p : ℝ) + 1) ^ (k + 1) ≤
        ((((k + 1)! : ℕ) : ℝ) * 4 ^ (k + 1)) * ((p.choose (k + 1) : ℕ) : ℝ) := by
      have hR : (((p + 1) ^ (k + 1) : ℕ) : ℝ) ≤
          ((4 ^ (k + 1) * ((k + 1)! * p.choose (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR
      linarith
    have hbin : ((p.choose (k + 1) : ℕ) : ℝ) * δ ^ (k + 1) ≤ r ^ p := by
      have hr_eq : r = δ + 1 := by ring
      rw [hr_eq, add_pow]
      have hmem : k + 1 ∈ range (p + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun j ↦ δ ^ j * 1 ^ (p - j) * ((p.choose j : ℕ) : ℝ))
        (fun j _ ↦ by positivity) hmem
      simpa [mul_comm, mul_left_comm, mul_assoc] using hle
    have hp1_pos : (0 : ℝ) < ((p : ℝ) + 1) ^ k := by positivity
    rw [le_div_iff₀ hp1_pos]
    calc
      C * ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ k
          = (δ ^ (k + 1) / ((((k + 1)! : ℕ) : ℝ) * 4 ^ (k + 1))) *
              ((p : ℝ) + 1) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ (δ ^ (k + 1) / ((((k + 1)! : ℕ) : ℝ) * 4 ^ (k + 1))) *
              (((((k + 1)! : ℕ) : ℝ) * 4 ^ (k + 1)) * ((p.choose (k + 1) : ℕ) : ℝ)) := by
            gcongr
      _ = ((p.choose (k + 1) : ℕ) : ℝ) * δ ^ (k + 1) := by field_simp
      _ ≤ r ^ p := hbin
  have hlin : Tendsto (fun p : ℕ ↦ C * ((p : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hC
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2 * (k + 1), hlow⟩) hlin

/-- Divergence of the frustum Srivastava $F^{(3)}$ series strictly outside the closed frustum:
whenever `0 ≤ x < 1`, `0 ≤ y < 1`, and `(1 - x) * (1 - y) < |z|`, the triple series is not
summable. -/
theorem not_summable_srivastavaF3Term_frustum {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hz : (1 - x) * (1 - y) < |z|) :
    ¬ Summable (srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
      ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z) := by
  intro hs
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  set r : ℝ := |z| / ((1 - x) * (1 - y))
  have hr : 1 < r := (one_lt_div (mul_pos h1x h1y)).mpr hz
  let mp : ℕ → ℕ := fun p ↦ Nat.floor ((x / (1 - x)) * p)
  let np : ℕ → ℕ := fun p ↦ Nat.floor ((y / (1 - y)) * p)
  let seq : ℕ → ℕ × ℕ × ℕ := fun p ↦ (mp p, np p, p)
  have hseq_inj : Function.Injective seq :=
    fun p₁ p₂ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have hlim_zero : Tendsto (fun p : ℕ ↦
      ‖srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (seq p)‖) atTop (𝓝 0) := by
    have h0 := hs.tendsto_cofinite_zero.norm
    rw [← Nat.cofinite_eq_atTop]
    simpa only [Function.comp_def, norm_zero] using h0.comp hseq_inj.tendsto_cofinite
  set c0 : ℝ := ((1 - x) ^ 2 * (1 - y) ^ 3) / 4
  have hc0 : 0 < c0 := by positivity
  have hlow : ∀ p : ℕ, c0 * (r ^ p / ((p : ℝ) + 1) ^ 6) ≤
      ‖srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (seq p)‖ := by
    intro p
    dsimp only [seq]
    rw [srivastavaF3Term_frustum]
    have hcb_m_pos : 0 < Real.centralBinomHalf (mp p) := Real.centralBinomHalf_pos (mp p)
    have hcb_p_pos : 0 < Real.centralBinomHalf p := Real.centralBinomHalf_pos p
    have hpre_nn : 0 ≤ (3 / (((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3))) *
        Real.centralBinomHalf p * Real.centralBinomHalf (mp p) *
        ((((mp p + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ mp p) *
        ((((np p + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ np p) := by
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpre_nn, abs_pow]
    have hmx_le : (mp p : ℝ) + p + 1 ≤ ((p : ℝ) + 1) / (1 - x) :=
      floor_mul_div_add_one_le hx0 hx1 p
    have hny_le : (np p : ℝ) + p + 1 ≤ ((p : ℝ) + 1) / (1 - y) :=
      floor_mul_div_add_one_le hy0 hy1 p
    have hbm_choose : (((mp p + p).choose p : ℕ) : ℝ) ≤
        (((mp p + p + 1).choose (p + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [Nat.choose_succ_succ]
        exact Nat.le_add_right _ _)
    have hbn_choose : (((np p + p).choose p : ℕ) : ℝ) ≤
        (((np p + p + 1).choose (p + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [Nat.choose_succ_succ]
        exact Nat.le_add_right _ _)
    have hbm_low : (1 - x) / ((p : ℝ) + 1) ≤
        (((mp p + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ mp p * (1 - x) ^ p := by
      have h1 : (1 - x) / ((p : ℝ) + 1) ≤ 1 / ((mp p : ℝ) + p + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        exact (le_div_iff₀ h1x).mp hmx_le
      have h2 : 1 / ((mp p : ℝ) + p + 1) ≤
          (((mp p + p).choose p : ℕ) : ℝ) * x ^ mp p * (1 - x) ^ p :=
        binom_mode_lower_bound hx0 hx1 p
      have h3 : (((mp p + p).choose p : ℕ) : ℝ) * x ^ mp p * (1 - x) ^ p ≤
          (((mp p + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ mp p * (1 - x) ^ p := by
        gcongr
      exact h1.trans (h2.trans h3)
    have hbn_low : (1 - y) / ((p : ℝ) + 1) ≤
        (((np p + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ np p * (1 - y) ^ p := by
      have h1 : (1 - y) / ((p : ℝ) + 1) ≤ 1 / ((np p : ℝ) + p + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        exact (le_div_iff₀ h1y).mp hny_le
      have h2 : 1 / ((np p : ℝ) + p + 1) ≤
          (((np p + p).choose p : ℕ) : ℝ) * y ^ np p * (1 - y) ^ p :=
        binom_mode_lower_bound hy0 hy1 p
      have h3 : (((np p + p).choose p : ℕ) : ℝ) * y ^ np p * (1 - y) ^ p ≤
          (((np p + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ np p * (1 - y) ^ p := by
        gcongr
      exact h1.trans (h2.trans h3)
    have hcb_p_low : 1 / (2 * ((p : ℝ) + 1)) ≤ Real.centralBinomHalf p :=
      centralBinomHalf_lower_linear p
    have hcb_m_low : (1 - x) / (2 * ((p : ℝ) + 1)) ≤ Real.centralBinomHalf (mp p) := by
      have h1 : (1 - x) / (2 * ((p : ℝ) + 1)) ≤ 1 / (2 * ((mp p : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hmp1 : (mp p : ℝ) + 1 ≤ (mp p : ℝ) + p + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) p]
        have hle := (le_div_iff₀ h1x).mp (hmp1.trans hmx_le)
        rw [mul_comm] at hle
        linarith
      exact h1.trans (centralBinomHalf_lower_linear (mp p))
    have hrat_low : (1 - y) ^ 2 / ((p : ℝ) + 1) ^ 2 ≤
        3 / (((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn1 : (np p : ℝ) + 1 ≤ ((p : ℝ) + 1) / (1 - y) := by
        have h : (np p : ℝ) + 1 ≤ (np p : ℝ) + p + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) p]
        exact h.trans hny_le
      have hn2 : (np p : ℝ) + (p : ℝ) + 3 ≤ 3 * (((p : ℝ) + 1) / (1 - y)) := by
        have h : (np p : ℝ) + (p : ℝ) + 3 ≤ 3 * ((np p : ℝ) + p + 1) := by
          linarith [Nat.cast_nonneg (α := ℝ) (np p), Nat.cast_nonneg (α := ℝ) p]
        exact h.trans (by gcongr)
      have hprod : ((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3) ≤
          3 * (((p : ℝ) + 1) / (1 - y)) ^ 2 := by
        calc
          ((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3)
              ≤ (((p : ℝ) + 1) / (1 - y)) * (3 * (((p : ℝ) + 1) / (1 - y))) := by
                gcongr
          _ = 3 * (((p : ℝ) + 1) / (1 - y)) ^ 2 := by ring
      have hmul : (1 - y) ^ 2 * (((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3)) ≤
          3 * ((p : ℝ) + 1) ^ 2 := by
        calc
          (1 - y) ^ 2 * (((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3))
              ≤ (1 - y) ^ 2 * (3 * (((p : ℝ) + 1) / (1 - y)) ^ 2) := by gcongr
          _ = 3 * ((p : ℝ) + 1) ^ 2 := by field_simp
      linarith
    have hz_eq : |z| ^ p = r ^ p * (1 - x) ^ p * (1 - y) ^ p := by
      have hzr : |z| = r * ((1 - x) * (1 - y)) := by
        dsimp only [r]; field_simp
      rw [hzr, mul_pow, mul_pow]; ring
    rw [hz_eq]
    have hprod_low : ((1 - y) ^ 2 / ((p : ℝ) + 1) ^ 2) *
        (1 / (2 * ((p : ℝ) + 1))) * ((1 - x) / (2 * ((p : ℝ) + 1))) *
        ((1 - x) / ((p : ℝ) + 1)) * ((1 - y) / ((p : ℝ) + 1)) * r ^ p ≤
        (3 / (((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3))) *
          Real.centralBinomHalf p * Real.centralBinomHalf (mp p) *
          ((((mp p + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ mp p * (1 - x) ^ p) *
          ((((np p + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ np p * (1 - y) ^ p) * r ^ p := by
      gcongr
    have hlhs_eq : c0 * (r ^ p / ((p : ℝ) + 1) ^ 6) =
        ((1 - y) ^ 2 / ((p : ℝ) + 1) ^ 2) *
          (1 / (2 * ((p : ℝ) + 1))) * ((1 - x) / (2 * ((p : ℝ) + 1))) *
          ((1 - x) / ((p : ℝ) + 1)) * ((1 - y) / ((p : ℝ) + 1)) * r ^ p := by
      dsimp only [c0]
      field_simp
      norm_num
    have hrhs_eq : (3 / (((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3))) *
        Real.centralBinomHalf p * Real.centralBinomHalf (mp p) *
        ((((mp p + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ mp p * (1 - x) ^ p) *
        ((((np p + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ np p * (1 - y) ^ p) * r ^ p =
        (3 / (((np p : ℝ) + 1) * ((np p : ℝ) + (p : ℝ) + 3))) *
          Real.centralBinomHalf p * Real.centralBinomHalf (mp p) *
          ((((mp p + p + 1).choose (p + 1) : ℕ) : ℝ) * x ^ mp p) *
          ((((np p + p + 1).choose (p + 1) : ℕ) : ℝ) * y ^ np p) *
          (r ^ p * (1 - x) ^ p * (1 - y) ^ p) := by
      ring
    linarith
  have hlim_top : Tendsto (fun p : ℕ ↦
      ‖srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (seq p)‖) atTop atTop :=
    tendsto_atTop_mono hlow
      ((tendsto_pow_div_add_one_pow_atTop hr 6).const_mul_atTop hc0)
  exact not_tendsto_nhds_of_tendsto_atTop hlim_top 0 hlim_zero

end Papers.arxiv_2210_07964

end

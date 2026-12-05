module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hamzehnejad, M. M. Hosseini, A. Salemi,
   "An improved bound on Legendre approximation", arXiv:2207.13477,
   https://arxiv.org/abs/2207.13477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Derivative Expansions of Legendre Polynomials

Develops the auxiliary polynomial $\mathcal{L}_n(X) = (1 - X^2) L_n'(X) / (n (n + 1))$, its
Sturm–Liouville derivative identity $\mathcal{L}_n'(X) = -L_n(X)$, the recursive two-term expansion
$\mathcal{L}_n = (2n + 1)^{-1} (\mathcal{L}_{n + 1} - \mathcal{L}_{n - 1})'$, the $r$-fold
iterated expansion with $2^r$ terms (`curlTreePoly`), endpoint vanishing at $\pm 1$ for all
intermediate derivatives, and the algebraic recurrence and closed-form evaluation of the associated
denominator sum `treeSum`.

## Main declarations

* `Papers.arxiv_2207_13477.legendreCurl`, `Papers.arxiv_2207_13477.legendreCurl_def`,
  `Papers.arxiv_2207_13477.legendreCurl_zero`,
  `Papers.arxiv_2207_13477.legendreCurl_eval_one`,
  `Papers.arxiv_2207_13477.legendreCurl_eval_neg_one`,
  `Papers.arxiv_2207_13477.legendreCurl_comp_neg`,
  `Papers.arxiv_2207_13477.derivative_legendreCurl`,
  `Papers.arxiv_2207_13477.one_sub_sq_mul_derivative_legendre`,
  `Papers.arxiv_2207_13477.legendreCurl_eq_deriv_diff`.
* `Papers.arxiv_2207_13477.CurlLeaf`, `Papers.arxiv_2207_13477.curlTreeList`,
  `Papers.arxiv_2207_13477.lambdaLeftEndpoint`,
  `Papers.arxiv_2207_13477.lambdaRightEndpoint`,
  `Papers.arxiv_2207_13477.curlTreeList_length`,
  `Papers.arxiv_2207_13477.curlTreeList_abs_sign`,
  `Papers.arxiv_2207_13477.curlTreeList_denom_pos`,
  `Papers.arxiv_2207_13477.curlTreeList_shift_bounds`,
  `Papers.arxiv_2207_13477.curlTreeList_leftmost`,
  `Papers.arxiv_2207_13477.curlTreeList_rightmost`,
  `Papers.arxiv_2207_13477.curlTreeList_lambda_pair`,
  `Papers.arxiv_2207_13477.curlTreeList_lambda_bounds`,
  `Papers.arxiv_2207_13477.curlTreePoly`, `Papers.arxiv_2207_13477.curlTreePoly_eval_one`,
  `Papers.arxiv_2207_13477.curlTreePoly_eval_neg_one`,
  `Papers.arxiv_2207_13477.derivative_curlTreePoly`,
  `Papers.arxiv_2207_13477.iterate_derivative_curlTreePoly_eq`,
  `Papers.arxiv_2207_13477.legendreCurl_eq_iterate_derivative_curlTreePoly`,
  `Papers.arxiv_2207_13477.iterate_derivative_curlTreePoly_eval_one`,
  `Papers.arxiv_2207_13477.iterate_derivative_curlTreePoly_eval_neg_one`.
* `Papers.arxiv_2207_13477.treeSum`, `Papers.arxiv_2207_13477.treeSum_zero`,
  `Papers.arxiv_2207_13477.treeSum_succ`, `Papers.arxiv_2207_13477.treeSum_eq`,
  `Papers.arxiv_2207_13477.gammaTreeSum`, `Papers.arxiv_2207_13477.gammaTreeSum_zero`,
  `Papers.arxiv_2207_13477.gammaTreeSum_succ`, `Papers.arxiv_2207_13477.gammaTreeSum_eq`.

## Source correspondence

* `Arxive-HS.tex` (`arXiv:2207.13477`, Sections 2–3):
  - `\label{Str}`, `\label{LLL1}`: `Papers.arxiv_2207_13477.derivative_legendreCurl`.
  - `\label{rab}`: `Papers.arxiv_2207_13477.one_sub_sq_mul_derivative_legendre`.
  - `\label{sim}`, `\label{LLL}`: `Papers.arxiv_2207_13477.legendreCurl`,
    `Papers.arxiv_2207_13477.legendreCurl_eq_deriv_diff`.
  - Lemma 1: `Papers.arxiv_2207_13477.curlTreeList`,
    `Papers.arxiv_2207_13477.curlTreeList_leftmost`,
    `Papers.arxiv_2207_13477.curlTreeList_rightmost`,
    `Papers.arxiv_2207_13477.curlTreeList_lambda_pair`,
    `Papers.arxiv_2207_13477.curlTreeList_lambda_bounds`,
    `Papers.arxiv_2207_13477.legendreCurl_eq_iterate_derivative_curlTreePoly`.
  - Lemma 2: `Papers.arxiv_2207_13477.treeSum`,
    `Papers.arxiv_2207_13477.treeSum_zero`, `Papers.arxiv_2207_13477.treeSum_succ`.
  - Lemma 3: `Papers.arxiv_2207_13477.treeSum_eq`.
  - Lemma 5: `Papers.arxiv_2207_13477.gammaTreeSum`,
    `Papers.arxiv_2207_13477.gammaTreeSum_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace Papers.arxiv_2207_13477

section CurlPolynomial

/-- Auxiliary Legendre polynomial $\mathcal{L}_n(X) = \frac{(1 - X^2) L_n'(X)}{n (n + 1)}$ (`0`
at `n = 0`). -/
def legendreCurl (n : ℕ) : ℝ[X] :=
  Polynomial.C ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) *
    ((1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre n))

/-- Definitional unfolding of `Papers.arxiv_2207_13477.legendreCurl`. -/
lemma legendreCurl_def (n : ℕ) :
    legendreCurl n =
      Polynomial.C ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) *
        ((1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre n)) := rfl

@[simp, grind =]
theorem legendreCurl_zero : legendreCurl 0 = 0 := by
  simp [legendreCurl_def]

@[simp, grind =]
theorem legendreCurl_eval_one (n : ℕ) : (legendreCurl n).eval 1 = 0 := by
  simp [legendreCurl_def]

@[simp, grind =]
theorem legendreCurl_eval_neg_one (n : ℕ) : (legendreCurl n).eval (-1) = 0 := by
  simp [legendreCurl_def]

/-- Parity of `legendreCurl`: $\mathcal{L}_n(-X) = (-1)^{n + 1} \mathcal{L}_n(X)$. -/
theorem legendreCurl_comp_neg (n : ℕ) :
    (legendreCurl n).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ (n + 1)) * legendreCurl n := by
  rw [legendreCurl_def]
  have hd := Polynomial.iterate_derivative_legendre_comp_neg n 1
  simp only [Function.iterate_one] at hd
  rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.one_comp, Polynomial.X_comp, neg_sq, hd]
  ring

/-- Derivative of $\mathcal{L}_n(X)$ equals $-L_n(X)$ for $n \ge 1$. -/
theorem derivative_legendreCurl {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (legendreCurl n) = -Polynomial.legendre n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [legendreCurl_def, Polynomial.derivative_C_mul]
  have hode := Polynomial.legendre_ode n
  have hd1 :
      Polynomial.derivative
          ((1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre n)) =
        (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (Polynomial.legendre n) -
          Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative (Polynomial.legendre n) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Function.iterate_succ_apply', Function.iterate_one]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub]
    ring
  rw [hd1]
  have hsturm :
      (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (Polynomial.legendre n) -
          Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative (Polynomial.legendre n) =
        -(Polynomial.C ((n : ℝ) * ((n : ℝ) + 1)) * Polynomial.legendre n) := by
    linear_combination hode
  rw [hsturm, mul_neg, ← mul_assoc, ← Polynomial.C_mul,
    one_div_mul_cancel (mul_ne_zero hn0 hn1), Polynomial.C_1, one_mul]

private lemma eval_sum_C_mul {m : ℕ} (c : ℕ → ℝ) (q : ℕ → ℝ[X]) (t : ℝ) :
    (∑ j ∈ Finset.range m, Polynomial.C (c j) * q j).eval t =
      ∑ j ∈ Finset.range m, c j * (q j).eval t := by
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom t) (fun j ↦ Polynomial.C (c j) * q j) (Finset.range m)

private lemma integral_legendre_mul_eval_eq_zero_of_degree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * q.eval t = 0 := by
  obtain ⟨d, rfl⟩ := Polynomial.exists_eq_sum_legendre hq
  have hfun :
      (fun t : ℝ ↦
          (Polynomial.legendre n).eval t *
            (∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.legendre j).eval t) =
        fun t : ℝ ↦
          ∑ j ∈ Finset.range n,
            d j * ((Polynomial.legendre n).eval t * (Polynomial.legendre j).eval t) := by
    ext t
    rw [eval_sum_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
      ite_eq_right_iff.mpr fun hnj ↦ absurd hnj (Nat.ne_of_gt (Finset.mem_range.mp hj)),
      mul_zero]
  · intro j _
    exact (continuous_const.mul
      ((Polynomial.legendre n).continuous.mul
        (Polynomial.legendre j).continuous)).intervalIntegrable (-1) 1

/-- Algebraic Sturm–Liouville recurrence for $(1 - X^2) L_n'(X)$ when $n \ge 1$:
$(1 - X^2) L_n'(X) = \frac{n(n+1)}{2n+1} (L_{n-1}(X) - L_{n+1}(X))$. -/
theorem one_sub_sq_mul_derivative_legendre {n : ℕ} (hn : 1 ≤ n) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre n) =
      Polynomial.C ((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) *
        (Polynomial.legendre (n - 1) - Polynomial.legendre (n + 1)) := by
  set p : ℝ[X] := (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre n)
  have hp_deg : p.degree < ((n + 2 : ℕ) : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · rw [hp0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hnd : p.natDegree ≤ n + 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        have h2 : (Polynomial.derivative (Polynomial.legendre n)).natDegree ≤ n - 1 := by
          refine (Polynomial.natDegree_derivative_le _).trans ?_
          rw [Polynomial.natDegree_legendre]
        omega
      rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]
      omega
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre hp_deg
  have hc_eval : ∀ k < n + 2,
      c k * (2 / (2 * (k : ℝ) + 1)) =
        ∫ t in (-1 : ℝ)..1, p.eval t * (Polynomial.legendre k).eval t := by
    intro k hk
    have hsum :
        ∫ t in (-1 : ℝ)..1,
            (∑ j ∈ Finset.range (n + 2), Polynomial.C (c j) * Polynomial.legendre j).eval t *
              (Polynomial.legendre k).eval t =
          ∑ j ∈ Finset.range (n + 2),
            c j * ∫ t in (-1 : ℝ)..1,
              (Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t := by
      have hfun :
          (fun t : ℝ ↦
              (∑ j ∈ Finset.range (n + 2), Polynomial.C (c j) * Polynomial.legendre j).eval t *
                (Polynomial.legendre k).eval t) =
            fun t : ℝ ↦
              ∑ j ∈ Finset.range (n + 2),
                c j * ((Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t) := by
        ext t
        rw [eval_sum_C_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
      · intro j _
        exact (continuous_const.mul
          ((Polynomial.legendre j).continuous.mul
            (Polynomial.legendre k).continuous)).intervalIntegrable (-1) 1
    rw [← hc] at hsum
    rw [hsum, Finset.sum_eq_single k]
    · rw [Polynomial.integral_legendre_mul_legendre, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro j _ hjk
      rw [Polynomial.integral_legendre_mul_legendre,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  have hc_zero : ∀ k < n - 1, c k = 0 := by
    intro k hk
    set Q : ℝ[X] := (1 - Polynomial.X ^ 2) * Polynomial.legendre k
    have hQ_deg : (Polynomial.derivative Q).degree < (n : WithBot ℕ) := by
      by_cases hQ0 : Polynomial.derivative Q = 0
      · rw [hQ0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hQ_nd : Q.natDegree ≤ k + 2 := by
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
          rw [Polynomial.natDegree_legendre]
          omega
        have hnd : (Polynomial.derivative Q).natDegree ≤ k + 1 := by
          have := Polynomial.natDegree_derivative_le Q
          omega
        rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]
        omega
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s ↦ (Polynomial.legendre n).eval s * Q.eval s)
          ((Polynomial.derivative (Polynomial.legendre n)).eval t * Q.eval t +
            (Polynomial.legendre n).eval t * (Polynomial.derivative Q).eval t) t := by
      intro t _
      exact ((Polynomial.legendre n).hasDerivAt t).mul (Q.hasDerivAt t)
    have h1 : IntervalIntegrable
        (fun t ↦ (Polynomial.derivative (Polynomial.legendre n)).eval t * Q.eval t)
        MeasureTheory.volume (-1) 1 :=
      ((Polynomial.derivative (Polynomial.legendre n)).continuous.mul
        Q.continuous).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable
        (fun t ↦ (Polynomial.legendre n).eval t * (Polynomial.derivative Q).eval t)
        MeasureTheory.volume (-1) 1 :=
      ((Polynomial.legendre n).continuous.mul
        (Polynomial.derivative Q).continuous).intervalIntegrable (-1) 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1.add h2)
    have hQ1 : Q.eval 1 = 0 := by simp [Q]
    have hQm1 : Q.eval (-1) = 0 := by simp [Q]
    rw [hQ1, hQm1, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add h1 h2,
      integral_legendre_mul_eval_eq_zero_of_degree_lt hQ_deg, add_zero] at hftc
    have hpQ : (fun t : ℝ ↦ p.eval t * (Polynomial.legendre k).eval t) =
        fun t : ℝ ↦ (Polynomial.derivative (Polynomial.legendre n)).eval t * Q.eval t := by
      ext t
      simp only [p, Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hev := hc_eval k (by omega)
    rw [hpQ, hftc] at hev
    exact (mul_eq_zero.mp hev).resolve_right (by positivity)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hp_three : p =
      Polynomial.C (c m) * Polynomial.legendre m +
        Polynomial.C (c (m + 1)) * Polynomial.legendre (m + 1) +
        Polynomial.C (c (m + 2)) * Polynomial.legendre (m + 2) := by
    rw [hc, show m + 1 + 2 = m + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [add_assoc]
    · intro k hk
      rw [hc_zero k (by have := Finset.mem_range.mp hk; omega), map_zero, zero_mul]
  have hev1 : p.eval 1 = 0 := by simp [p]
  have hevm1 : p.eval (-1) = 0 := by simp [p]
  rw [hp_three] at hev1 hevm1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.legendre_eval_one, Polynomial.legendre_eval_neg_one, mul_one] at hev1 hevm1
  have hpow1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ, mul_neg_one]
  have hpow2 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add]; norm_num
  rw [hpow1, hpow2] at hevm1
  have hpow_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hpar : c m - c (m + 1) + c (m + 2) = 0 := by
    have hmul : (c m - c (m + 1) + c (m + 2)) * (-1 : ℝ) ^ m = 0 := by linear_combination hevm1
    exact (mul_eq_zero.mp hmul).resolve_right hpow_ne
  have hc_mid : c (m + 1) = 0 := by linarith
  have hc_top : c (m + 2) = -c m := by linarith
  have hp_diff :
      p = Polynomial.C (c m) * (Polynomial.legendre m - Polynomial.legendre (m + 2)) := by
    rw [hp_three, hc_mid, hc_top, map_zero, zero_mul, add_zero, map_neg, neg_mul,
      ← sub_eq_add_neg, mul_sub]
  have hdp1 : Polynomial.derivative p =
      -Polynomial.C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) *
        Polynomial.legendre (m + 1) := by
    have hode := Polynomial.legendre_ode (m + 1)
    have hd : Polynomial.derivative p =
        (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (Polynomial.legendre (m + 1)) -
          Polynomial.C (2 : ℝ) * Polynomial.X *
            Polynomial.derivative (Polynomial.legendre (m + 1)) := by
      dsimp only [p]
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X_pow, Function.iterate_succ_apply', Function.iterate_one]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub]
      ring
    rw [hd]
    linear_combination hode
  have hdp2 : Polynomial.derivative p =
      Polynomial.C (-c m * (2 * (m : ℝ) + 3)) * Polynomial.legendre (m + 1) := by
    rw [hp_diff, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      show Polynomial.derivative (Polynomial.legendre m) -
          Polynomial.derivative (Polynomial.legendre (m + 2)) =
        -(Polynomial.derivative (Polynomial.legendre (m + 2)) -
          Polynomial.derivative (Polynomial.legendre m)) by abel,
      Polynomial.derivative_legendre_succ_two_sub m, mul_neg, ← mul_assoc, ← Polynomial.C_mul,
      ← neg_mul, ← Polynomial.C_neg, neg_mul]
  have hcoeff_eq : -c m * (2 * (m : ℝ) + 3) =
      -(((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) := by
    have heq : Polynomial.C (-c m * (2 * (m : ℝ) + 3)) * Polynomial.legendre (m + 1) =
        Polynomial.C (-(((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) *
          Polynomial.legendre (m + 1) := by
      rw [← hdp2, hdp1, Polynomial.C_neg]
    have hev := congr_arg (Polynomial.eval (1 : ℝ)) heq
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.legendre_eval_one, mul_one, mul_one] at hev
    exact hev
  have hcm : c m =
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    have h2m3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have hcast : 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 := by push_cast; ring
    rw [hcast, eq_div_iff h2m3]
    linarith
  simpa [Nat.add_sub_cancel, hcm] using hp_diff

/-- Two-term derivative recurrence for `legendreCurl`:
$\mathcal{L}_n(X) = \frac{1}{2n + 1} (-\mathcal{L}_{n - 1}(X) + \mathcal{L}_{n + 1}(X))'$
for $n \ge 2$. -/
theorem legendreCurl_eq_deriv_diff {n : ℕ} (hn : 2 ≤ n) :
    legendreCurl n =
      Polynomial.C ((1 : ℝ) / (2 * (n : ℝ) + 1)) *
        Polynomial.derivative (-legendreCurl (n - 1) + legendreCurl (n + 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Polynomial.derivative_add, Polynomial.derivative_neg, derivative_legendreCurl hnm1,
    derivative_legendreCurl (by omega), neg_neg, ← sub_eq_add_neg, legendreCurl_def,
    one_sub_sq_mul_derivative_legendre hn1, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  field_simp [hn0, hnp1]

end CurlPolynomial

section ExpansionTree

/-- A leaf in the $r$-fold binary expansion tree of `legendreCurl n`, recording the sign,
positive denominator $\lambda^j_{n,r}$, and degree shift $s \in [-r, r]$. -/
@[ext]
structure CurlLeaf where
  /-- Leaf sign $\pm 1$. -/
  sign : ℝ
  /-- Denominator factor $\lambda^j_{n, r}$. -/
  denom : ℝ
  /-- Integer index offset relative to $n$. -/
  shift : ℤ

/-- Explicit ordered list of $2^r$ leaves in the $r$-fold expansion of $\mathcal{L}_n$. -/
def curlTreeList (n : ℕ) : ℕ → List CurlLeaf
  | 0 => [⟨1, 1, 0⟩]
  | r + 1 =>
    (curlTreeList n r).flatMap fun leaf ↦
      let γ : ℝ := 2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1
      [⟨-leaf.sign, leaf.denom * γ, leaf.shift - 1⟩,
       ⟨leaf.sign, leaf.denom * γ, leaf.shift + 1⟩]

/-- Definitional base case of `Papers.arxiv_2207_13477.curlTreeList`. -/
@[simp, grind =]
lemma curlTreeList_zero (n : ℕ) : curlTreeList n 0 = [⟨1, 1, 0⟩] := rfl

/-- Definitional step case of `Papers.arxiv_2207_13477.curlTreeList`. -/
lemma curlTreeList_succ (n r : ℕ) :
    curlTreeList n (r + 1) =
      (curlTreeList n r).flatMap fun leaf ↦
        let γ : ℝ := 2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1
        [⟨-leaf.sign, leaf.denom * γ, leaf.shift - 1⟩,
         ⟨leaf.sign, leaf.denom * γ, leaf.shift + 1⟩] := rfl

/-- Leftmost denominator $\lambda^1_{n, r} = \prod_{i=0}^{r-1} (2n - 2i + 1)$. -/
def lambdaLeftEndpoint (n r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, (2 * (n : ℝ) - 2 * (i : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2207_13477.lambdaLeftEndpoint`. -/
lemma lambdaLeftEndpoint_def (n r : ℕ) :
    lambdaLeftEndpoint n r = ∏ i ∈ Finset.range r, (2 * (n : ℝ) - 2 * (i : ℝ) + 1) := rfl

@[simp, grind =]
theorem lambdaLeftEndpoint_zero (n : ℕ) : lambdaLeftEndpoint n 0 = 1 := by
  simp [lambdaLeftEndpoint_def]

/-- Step evaluation of `Papers.arxiv_2207_13477.lambdaLeftEndpoint`. -/
theorem lambdaLeftEndpoint_succ (n r : ℕ) :
    lambdaLeftEndpoint n (r + 1) = lambdaLeftEndpoint n r * (2 * (n : ℝ) - 2 * (r : ℝ) + 1) := by
  rw [lambdaLeftEndpoint_def, Finset.prod_range_succ, ← lambdaLeftEndpoint_def]

/-- Rightmost denominator $\lambda^{2^r}_{n, r} = \prod_{i=0}^{r-1} (2n + 2i + 1)$. -/
def lambdaRightEndpoint (n r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, (2 * (n : ℝ) + 2 * (i : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2207_13477.lambdaRightEndpoint`. -/
lemma lambdaRightEndpoint_def (n r : ℕ) :
    lambdaRightEndpoint n r = ∏ i ∈ Finset.range r, (2 * (n : ℝ) + 2 * (i : ℝ) + 1) := rfl

@[simp, grind =]
theorem lambdaRightEndpoint_zero (n : ℕ) : lambdaRightEndpoint n 0 = 1 := by
  simp [lambdaRightEndpoint_def]

/-- Step evaluation of `Papers.arxiv_2207_13477.lambdaRightEndpoint`. -/
theorem lambdaRightEndpoint_succ (n r : ℕ) :
    lambdaRightEndpoint n (r + 1) =
      lambdaRightEndpoint n r * (2 * (n : ℝ) + 2 * (r : ℝ) + 1) := by
  rw [lambdaRightEndpoint_def, Finset.prod_range_succ, ← lambdaRightEndpoint_def]

/-- Length of `curlTreeList n r` is $2^r$. -/
@[simp, grind =]
theorem curlTreeList_length (n r : ℕ) : (curlTreeList n r).length = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [curlTreeList_succ, List.length_flatMap, ih, pow_succ, mul_two]

/-- Every leaf in `curlTreeList n r` has sign of unit magnitude $|\ell.\mathrm{sign}| = 1$. -/
theorem curlTreeList_abs_sign (n r : ℕ) {leaf : CurlLeaf} (h : leaf ∈ curlTreeList n r) :
    |leaf.sign| = 1 := by
  induction r generalizing leaf with
  | zero =>
    simp only [curlTreeList_zero, List.mem_singleton] at h
    subst h
    norm_num
  | succ r ih =>
    rw [curlTreeList_succ, List.mem_flatMap] at h
    obtain ⟨p, hp, hchild⟩ := h
    have hp_sign := ih hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
    rcases hchild with rfl | rfl
    · simp [abs_neg, hp_sign]
    · exact hp_sign

/-- Every leaf in `curlTreeList n r` has shift in $[-(r : \mathbb{Z}), (r : \mathbb{Z})]$. -/
theorem curlTreeList_shift_bounds (n r : ℕ) {leaf : CurlLeaf} (h : leaf ∈ curlTreeList n r) :
    -(r : ℤ) ≤ leaf.shift ∧ leaf.shift ≤ (r : ℤ) := by
  induction r generalizing leaf with
  | zero =>
    simp only [curlTreeList_zero, List.mem_singleton] at h
    subst h
    simp
  | succ r ih =>
    rw [curlTreeList_succ, List.mem_flatMap] at h
    obtain ⟨p, hp, hchild⟩ := h
    have ⟨hl, hr⟩ := ih hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
    rcases hchild with rfl | rfl <;> (dsimp only; push_cast; omega)

/-- When $r \le n$, every leaf in `curlTreeList n r` has strictly positive denominator. -/
theorem curlTreeList_denom_pos {n r : ℕ} (hrn : r ≤ n) {leaf : CurlLeaf}
    (h : leaf ∈ curlTreeList n r) : 0 < leaf.denom := by
  induction r generalizing leaf with
  | zero =>
    simp only [curlTreeList_zero, List.mem_singleton] at h
    subst h
    norm_num
  | succ r ih =>
    rw [curlTreeList_succ, List.mem_flatMap] at h
    obtain ⟨p, hp, hchild⟩ := h
    have hp_pos : 0 < p.denom := ih (by omega) hp
    have ⟨hl, _⟩ := curlTreeList_shift_bounds n r hp
    have hγ_pos : 0 < 2 * ((n : ℝ) + (p.shift : ℝ)) + 1 := by
      have hns : (1 : ℤ) ≤ (n : ℤ) + p.shift := by omega
      have hnsR : (1 : ℝ) ≤ (n : ℝ) + (p.shift : ℝ) := by exact_mod_cast hns
      linarith
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
    rcases hchild with rfl | rfl <;> exact mul_pos hp_pos hγ_pos

private lemma getElem_flatMap_two {α β : Type*} (l : List α) (f g : α → β) (k : ℕ)
    (hk : k < 2 * l.length) :
    (l.flatMap fun x ↦ [f x, g x])[k]'(by
        have hlen : (l.flatMap fun x ↦ [f x, g x]).length = l.length * 2 := by
          simp [List.length_flatMap]
        omega) =
      if k % 2 = 0 then f (l[k / 2]'(by omega)) else g (l[k / 2]'(by omega)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rcases k with _ | _ | k
    · simp
    · simp
    · have hk' : k < 2 * tl.length := by simp only [List.length_cons] at hk; omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      have hmod : (k + 2) % 2 = k % 2 := by omega
      simp only [List.getElem_cons_succ, hmod, hdiv]
      exact ih k hk'

private lemma curlTreeList_getElem_succ (n r k : ℕ) (hk : k < 2 ^ (r + 1)) :
    (curlTreeList n (r + 1))[k]'(by rw [curlTreeList_length]; exact hk) =
      let p := (curlTreeList n r)[k / 2]'(by
        rw [curlTreeList_length]; rw [pow_succ] at hk; omega)
      let γ : ℝ := 2 * ((n : ℝ) + (p.shift : ℝ)) + 1
      if k % 2 = 0 then ⟨-p.sign, p.denom * γ, p.shift - 1⟩
      else ⟨p.sign, p.denom * γ, p.shift + 1⟩ := by
  have hk' : k < 2 * (curlTreeList n r).length := by
    rw [curlTreeList_length]
    rw [pow_succ] at hk
    omega
  simpa only [curlTreeList_succ] using
    getElem_flatMap_two (curlTreeList n r)
      (fun leaf : CurlLeaf ↦
        (⟨-leaf.sign, leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1),
          leaf.shift - 1⟩ : CurlLeaf))
      (fun leaf : CurlLeaf ↦
        (⟨leaf.sign, leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1),
          leaf.shift + 1⟩ : CurlLeaf))
      k hk'

/-- Leftmost leaf of `curlTreeList n r` has sign $(-1)^r$, denominator `lambdaLeftEndpoint n r`,
and shift $-r$. -/
theorem curlTreeList_leftmost (n r : ℕ) :
    (curlTreeList n r)[0]'(by rw [curlTreeList_length]; positivity) =
      ⟨(-1 : ℝ) ^ r, lambdaLeftEndpoint n r, -(r : ℤ)⟩ := by
  induction r with
  | zero => simp [curlTreeList_zero]
  | succ r ih =>
    rw [curlTreeList_getElem_succ n r 0 (by positivity)]
    simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte, ih, lambdaLeftEndpoint_succ]
    ext <;> dsimp only
    · rw [pow_succ]; ring
    · push_cast; ring
    · push_cast; omega

/-- Rightmost leaf of `curlTreeList n r` has sign `1`, denominator `lambdaRightEndpoint n r`,
and shift `r`. -/
theorem curlTreeList_rightmost (n r : ℕ) :
    (curlTreeList n r)[2 ^ r - 1]'(by
        rw [curlTreeList_length]; exact Nat.sub_lt (by positivity) zero_lt_one) =
      ⟨1, lambdaRightEndpoint n r, (r : ℤ)⟩ := by
  induction r with
  | zero => simp [curlTreeList_zero]
  | succ r ih =>
    have hpos : 0 < 2 ^ r := by positivity
    have hdiv : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by rw [pow_succ]; omega
    have hmod : (2 ^ (r + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    rw [curlTreeList_getElem_succ n r (2 ^ (r + 1) - 1)
      (Nat.sub_lt (by positivity) zero_lt_one)]
    simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, ih, lambdaRightEndpoint_succ]
    ext <;> dsimp only
    · push_cast; ring
    · push_cast; omega

/-- Sibling leaves `2 * j` and `2 * j + 1` in `curlTreeList n r` (`r ≥ 1`) share the same
denominator $\lambda^{2j-1}_{n, r} = \lambda^{2j}_{n, r}$. -/
theorem curlTreeList_lambda_pair {n r j : ℕ} (hr : 1 ≤ r) (hj : j < 2 ^ (r - 1)) :
    ((curlTreeList n r)[2 * j]'(by
        rw [curlTreeList_length]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
        simp only [Nat.add_sub_cancel, pow_succ] at hj ⊢; omega)).denom =
      ((curlTreeList n r)[2 * j + 1]'(by
        rw [curlTreeList_length]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
        simp only [Nat.add_sub_cancel, pow_succ] at hj ⊢; omega)).denom := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel] at hj
  have h0 : 2 * j < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have h1 : 2 * j + 1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
  rw [curlTreeList_getElem_succ n m (2 * j) h0, curlTreeList_getElem_succ n m (2 * j + 1) h1]
  have hd0 : 2 * j / 2 = j := by omega
  have hd1 : (2 * j + 1) / 2 = j := by omega
  have hm0 : 2 * j % 2 = 0 := by omega
  have hm1 : (2 * j + 1) % 2 = 1 := by omega
  simp only [hd0, hd1, hm0, hm1, one_ne_zero, ↓reduceIte]

/-- All denominators in `curlTreeList n r` lie between `lambdaLeftEndpoint n r` and
`lambdaRightEndpoint n r` when $r \le n$ (Lemma 1). -/
theorem curlTreeList_lambda_bounds {n r : ℕ} (hrn : r ≤ n) {leaf : CurlLeaf}
    (h : leaf ∈ curlTreeList n r) :
    lambdaLeftEndpoint n r ≤ leaf.denom ∧ leaf.denom ≤ lambdaRightEndpoint n r := by
  induction r generalizing leaf with
  | zero =>
    simp only [curlTreeList_zero, List.mem_singleton] at h
    subst h
    simp
  | succ r ih =>
    rw [curlTreeList_succ, List.mem_flatMap] at h
    obtain ⟨p, hp, hchild⟩ := h
    have ⟨hpl, hpr⟩ := ih (by omega) hp
    have ⟨hsl, hsr⟩ := curlTreeList_shift_bounds n r hp
    have hp_nn : 0 ≤ p.denom := (curlTreeList_denom_pos (by omega) hp).le
    have hr_nn : 0 ≤ lambdaRightEndpoint n r := hp_nn.trans hpr
    have hγ_lo : 2 * (n : ℝ) - 2 * (r : ℝ) + 1 ≤ 2 * ((n : ℝ) + (p.shift : ℝ)) + 1 := by
      have : -(r : ℝ) ≤ (p.shift : ℝ) := by exact_mod_cast hsl
      linarith
    have hγ_hi : 2 * ((n : ℝ) + (p.shift : ℝ)) + 1 ≤ 2 * (n : ℝ) + 2 * (r : ℝ) + 1 := by
      have : (p.shift : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
      linarith
    have hγ_lo_nn : 0 ≤ 2 * (n : ℝ) - 2 * (r : ℝ) + 1 := by
      have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
      linarith
    have hγ_nn : 0 ≤ 2 * ((n : ℝ) + (p.shift : ℝ)) + 1 := hγ_lo_nn.trans hγ_lo
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
    rcases hchild with rfl | rfl <;> dsimp only <;>
      exact ⟨by rw [lambdaLeftEndpoint_succ]; exact mul_le_mul hpl hγ_lo hγ_lo_nn hp_nn,
        by rw [lambdaRightEndpoint_succ]; exact mul_le_mul hpr hγ_hi hγ_nn hr_nn⟩

/-- Polynomial formed by summing `(sign / denom) * legendreCurl (n + shift)` over
`curlTreeList n r`. -/
def curlTreePoly (n r : ℕ) : ℝ[X] :=
  ((curlTreeList n r).map fun leaf ↦
    Polynomial.C (leaf.sign / leaf.denom) *
      legendreCurl ((n : ℤ) + leaf.shift).toNat).sum

/-- Definitional unfolding of `Papers.arxiv_2207_13477.curlTreePoly`. -/
lemma curlTreePoly_def (n r : ℕ) :
    curlTreePoly n r =
      ((curlTreeList n r).map fun leaf ↦
        Polynomial.C (leaf.sign / leaf.denom) *
          legendreCurl ((n : ℤ) + leaf.shift).toNat).sum := rfl

@[simp, grind =]
theorem curlTreePoly_zero (n : ℕ) : curlTreePoly n 0 = legendreCurl n := by
  simp [curlTreePoly_def, curlTreeList_zero]

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma eval_list_sum {l : List ℝ[X]} (x : ℝ) :
    l.sum.eval x = (l.map (Polynomial.eval x)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [Polynomial.eval_add, ih]

private lemma derivative_list_sum (l : List ℝ[X]) :
    Polynomial.derivative l.sum = (l.map Polynomial.derivative).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [Polynomial.derivative_add, ih]

@[simp, grind =]
theorem curlTreePoly_eval_one (n r : ℕ) : (curlTreePoly n r).eval 1 = 0 := by
  rw [curlTreePoly_def, eval_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy ↦ ?_
  rw [List.mem_map] at hy
  obtain ⟨leaf, _, rfl⟩ := hy
  simp

@[simp, grind =]
theorem curlTreePoly_eval_neg_one (n r : ℕ) : (curlTreePoly n r).eval (-1) = 0 := by
  rw [curlTreePoly_def, eval_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy ↦ ?_
  rw [List.mem_map] at hy
  obtain ⟨leaf, _, rfl⟩ := hy
  simp

/-- One-step derivative reduction of `curlTreePoly`: differentiating the level-$(r + 1)$ tree
polynomial recovers the level-$r$ tree polynomial whenever $r + 2 \le n$. -/
theorem derivative_curlTreePoly {n r : ℕ} (hrn : r + 2 ≤ n) :
    Polynomial.derivative (curlTreePoly n (r + 1)) = curlTreePoly n r := by
  rw [curlTreePoly_def, curlTreeList_succ, List.map_flatMap, list_sum_flatMap,
    derivative_list_sum, List.map_map, curlTreePoly_def]
  congr 1
  refine List.map_congr_left fun leaf hleaf ↦ ?_
  have ⟨hsl, _⟩ := curlTreeList_shift_bounds n r hleaf
  set m : ℕ := ((n : ℤ) + leaf.shift).toNat
  have hm_cast : (m : ℤ) = (n : ℤ) + leaf.shift := Int.toNat_of_nonneg (by omega)
  have hm2 : 2 ≤ m := by omega
  have hm_sub : ((n : ℤ) + (leaf.shift - 1)).toNat = m - 1 := by omega
  have hm_add : ((n : ℤ) + (leaf.shift + 1)).toNat = m + 1 := by omega
  have hm_real : (n : ℝ) + (leaf.shift : ℝ) = (m : ℝ) := by exact_mod_cast hm_cast.symm
  have hγ_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hd_ne : leaf.denom ≠ 0 := (curlTreeList_denom_pos (by omega) hleaf).ne'
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hm_sub, hm_add, hm_real, Polynomial.derivative_add, Polynomial.derivative_C_mul]
  have hrec := legendreCurl_eq_deriv_diff hm2
  rw [Polynomial.derivative_add, Polynomial.derivative_neg] at hrec
  rw [hrec]
  have h1 : -leaf.sign / (leaf.denom * (2 * (m : ℝ) + 1)) =
      -(leaf.sign / leaf.denom * ((1 : ℝ) / (2 * (m : ℝ) + 1))) := by
    field_simp [hd_ne, hγ_ne]
  have h2 : leaf.sign / (leaf.denom * (2 * (m : ℝ) + 1)) =
      leaf.sign / leaf.denom * ((1 : ℝ) / (2 * (m : ℝ) + 1)) := by
    field_simp [hd_ne, hγ_ne]
  rw [h1, h2, Polynomial.C_neg, Polynomial.C_mul]
  ring

/-- Iterated derivatives of `curlTreePoly n r`: for $j \le r$ and $r + 1 \le n$,
$\frac{d^j}{dX^j} \mathrm{curlTreePoly}(n, r) = \mathrm{curlTreePoly}(n, r - j)$. -/
theorem iterate_derivative_curlTreePoly_eq {n r j : ℕ} (hjr : j ≤ r) (hrn : r + 1 ≤ n) :
    Polynomial.derivative^[j] (curlTreePoly n r) = curlTreePoly n (r - j) := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt (Nat.lt_of_succ_le hjr))
    rw [Function.iterate_succ_apply, derivative_curlTreePoly (by omega),
      ih (by omega) (by omega)]
    congr 1
    omega

/-- Lemma 1: for $r + 1 \le n$, $\mathcal{L}_n$ equals the $r$-th
derivative of the $2^r$-term linear combination `curlTreePoly n r`. -/
theorem legendreCurl_eq_iterate_derivative_curlTreePoly {n r : ℕ} (hrn : r + 1 ≤ n) :
    legendreCurl n = Polynomial.derivative^[r] (curlTreePoly n r) := by
  rw [iterate_derivative_curlTreePoly_eq le_rfl hrn, Nat.sub_self, curlTreePoly_zero]

/-- Endpoint vanishing at $+1$ for all intermediate derivatives $0 \le j \le r$ of
`curlTreePoly n r` when $r + 1 \le n$. -/
theorem iterate_derivative_curlTreePoly_eval_one {n r j : ℕ} (hjr : j ≤ r) (hrn : r + 1 ≤ n) :
    (Polynomial.derivative^[j] (curlTreePoly n r)).eval 1 = 0 := by
  rw [iterate_derivative_curlTreePoly_eq hjr hrn, curlTreePoly_eval_one]

/-- Endpoint vanishing at $-1$ for all intermediate derivatives $0 \le j \le r$ of
`curlTreePoly n r` when $r + 1 \le n$. -/
theorem iterate_derivative_curlTreePoly_eval_neg_one {n r j : ℕ} (hjr : j ≤ r) (hrn : r + 1 ≤ n) :
    (Polynomial.derivative^[j] (curlTreePoly n r)).eval (-1) = 0 := by
  rw [iterate_derivative_curlTreePoly_eq hjr hrn, curlTreePoly_eval_neg_one]

/-- Denominator sum $S_n^r = \sum_{\ell \in \mathrm{curlTreeList}(n, r)}
\frac{2}{\ell.\mathrm{denom} \cdot (2(n + \ell.\mathrm{shift}) + 1)}$. -/
def treeSum (n r : ℕ) : ℝ :=
  ((curlTreeList n r).map fun leaf ↦
    (2 : ℝ) / (leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1))).sum

/-- Definitional unfolding of `Papers.arxiv_2207_13477.treeSum`. -/
lemma treeSum_def (n r : ℕ) :
    treeSum n r =
      ((curlTreeList n r).map fun leaf ↦
        (2 : ℝ) / (leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1))).sum := rfl

/-- Base evaluation $S_n^0 = \frac{2}{2n + 1}$ (Lemma 2). -/
@[simp, grind =]
theorem treeSum_zero (n : ℕ) : treeSum n 0 = 2 / (2 * (n : ℝ) + 1) := by
  simp [treeSum_def, curlTreeList_zero]

private def shiftScaleLeaf (s c : ℝ) (δ : ℤ) (leaf : CurlLeaf) : CurlLeaf :=
  ⟨s * leaf.sign, c * leaf.denom, leaf.shift + δ⟩

private lemma curlTreeList_succ_eq_append {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    curlTreeList n (r + 1) =
      (curlTreeList (n - 1) r).map (shiftScaleLeaf (-1) (2 * (n : ℝ) + 1) (-1)) ++
        (curlTreeList (n + 1) r).map (shiftScaleLeaf 1 (2 * (n : ℝ) + 1) 1) := by
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
  induction r with
  | zero =>
    simp only [curlTreeList_succ, curlTreeList_zero, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      shiftScaleLeaf]
    congr 1
    · ext <;> dsimp only <;> ring
    · congr 1
      ext <;> dsimp only <;> ring
  | succ r ih =>
    rw [curlTreeList_succ n (r + 1), ih, List.flatMap_append, List.flatMap_map,
      List.flatMap_map, curlTreeList_succ (n - 1) r, curlTreeList_succ (n + 1) r,
      List.map_flatMap, List.map_flatMap]
    congr 1
    · refine List.flatMap_congr fun leaf _ ↦ ?_
      simp only [List.map_cons, List.map_nil, shiftScaleLeaf]
      congr 1
      · ext <;> dsimp only
        · ring
        · rw [hn_sub]; push_cast; ring
        · omega
      · congr 1
        ext <;> dsimp only
        · rw [hn_sub]; push_cast; ring
        · omega
    · refine List.flatMap_congr fun leaf _ ↦ ?_
      simp only [List.map_cons, List.map_nil, shiftScaleLeaf]
      congr 1
      · ext <;> dsimp only
        · ring
        · push_cast; ring
        · omega
      · congr 1
        ext <;> dsimp only
        · push_cast; ring

private lemma list_sum_div (l : List ℝ) (c : ℝ) : (l.map fun x ↦ x / c).sum = l.sum / c := by
  induction l with
  | nil => simp
  | cons a tl ihl => rw [List.map_cons, List.sum_cons, List.sum_cons, ihl, add_div]

/-- Lemma 2: recurrence
$S_n^{r + 1} = \frac{1}{2n + 1} (S_{n - 1}^r + S_{n + 1}^r)$ for $1 \le n$. -/
theorem treeSum_succ {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    treeSum n (r + 1) = (treeSum (n - 1) r + treeSum (n + 1) r) / (2 * (n : ℝ) + 1) := by
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
  rw [treeSum_def n (r + 1), curlTreeList_succ_eq_append hn r, List.map_append, List.sum_append,
    List.map_map, List.map_map, treeSum_def (n - 1) r, treeSum_def (n + 1) r, add_div]
  congr 1
  · rw [← list_sum_div, List.map_map]
    congr 1
    refine List.map_congr_left fun leaf _ ↦ ?_
    simp only [Function.comp_apply, shiftScaleLeaf, hn_sub]
    push_cast; rw [div_div]; congr 1; ring
  · rw [← list_sum_div, List.map_map]
    congr 1
    refine List.map_congr_left fun leaf _ ↦ ?_
    simp only [Function.comp_apply, shiftScaleLeaf]
    push_cast; rw [div_div]; congr 1; ring

/-- Lemma 3: closed-form product evaluation
$S_n^r = \frac{2^{r + 1}}{\prod_{j = 0}^r (2n - 2r + 4j + 1)}$ for $r \le n$. -/
theorem treeSum_eq {n r : ℕ} (hrn : r ≤ n) :
    treeSum n r =
      (2 : ℝ) ^ (r + 1) /
        ∏ j ∈ Finset.range (r + 1), (2 * (n : ℝ) - 2 * (r : ℝ) + 4 * (j : ℝ) + 1) := by
  induction r generalizing n with
  | zero => simp [treeSum_zero]
  | succ r ih =>
    have hn1 : 1 ≤ n := by omega
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
    rw [treeSum_succ hn1 r, ih (n := n - 1) (by omega), ih (n := n + 1) (by omega)]
    set P : ℝ := ∏ j ∈ Finset.range r, (2 * (n : ℝ) - 2 * (r : ℝ) + 4 * (j : ℝ) + 3)
    have hprod_left :
        ∏ j ∈ Finset.range (r + 1), (2 * ((n - 1 : ℕ) : ℝ) - 2 * (r : ℝ) + 4 * (j : ℝ) + 1) =
          (2 * (n : ℝ) - 2 * (r : ℝ) - 1) * P := by
      rw [Finset.prod_range_succ']
      simp only [hn_sub, Nat.cast_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [show ∏ k ∈ Finset.range r,
          (2 * ((n : ℝ) - 1) - 2 * (r : ℝ) + 4 * ((k : ℝ) + 1) + 1) = P from
        Finset.prod_congr rfl fun _ _ ↦ by ring]
      ring
    have hprod_right :
        ∏ j ∈ Finset.range (r + 1), (2 * ((n + 1 : ℕ) : ℝ) - 2 * (r : ℝ) + 4 * (j : ℝ) + 1) =
          P * (2 * (n : ℝ) + 2 * (r : ℝ) + 3) := by
      rw [Finset.prod_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show ∏ j ∈ Finset.range r,
          (2 * ((n : ℝ) + 1) - 2 * (r : ℝ) + 4 * (j : ℝ) + 1) = P from
        Finset.prod_congr rfl fun _ _ ↦ by ring]
      ring
    have hprod_full :
        ∏ j ∈ Finset.range (r + 2),
            (2 * (n : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + 4 * (j : ℝ) + 1) =
          (2 * (n : ℝ) - 2 * (r : ℝ) - 1) * P * (2 * (n : ℝ) + 2 * (r : ℝ) + 3) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
      rw [show ∏ k ∈ Finset.range r,
          (2 * (n : ℝ) - 2 * ((r : ℝ) + 1) + 4 * ((k : ℝ) + 1) + 1) = P from
        Finset.prod_congr rfl fun _ _ ↦ by ring]
      ring
    set A : ℝ := 2 * (n : ℝ) - 2 * (r : ℝ) - 1
    set B : ℝ := 2 * (n : ℝ) + 2 * (r : ℝ) + 3
    set C0 : ℝ := 2 * (n : ℝ) + 1
    have hA : A ≠ 0 := by
      have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
      dsimp only [A]; linarith
    have hB : B ≠ 0 := by dsimp only [B]; positivity
    have hC0 : C0 ≠ 0 := by dsimp only [C0]; positivity
    have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ by
      have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hP : P ≠ 0 := hP_pos.ne'
    have hAB : B + A = 2 * C0 := by dsimp only [A, B, C0]; ring
    rw [hprod_left, hprod_right, hprod_full, pow_succ (2 : ℝ) (r + 1)]
    change ((2 : ℝ) ^ (r + 1) / (A * P) + (2 : ℝ) ^ (r + 1) / (P * B)) / C0 =
      (2 : ℝ) ^ (r + 1) * 2 / (A * P * B)
    rw [div_add_div _ _ (mul_ne_zero hA hP) (mul_ne_zero hP hB), div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hA hP) (mul_ne_zero hP hB)) hC0)
        (mul_ne_zero (mul_ne_zero hA hP) hB)]
    linear_combination (2 : ℝ) ^ (r + 1) * A * B * P ^ 2 * hAB

/-- Gamma-weighted leaf sum of Lemma 5:
$\sum_{\ell \in \mathrm{curlTreeList}(n, r)}
\frac{\Gamma((n + \ell.\mathrm{shift})/2)}{\sqrt{\pi}\, \ell.\mathrm{denom}\,
(n + \ell.\mathrm{shift} + 1)\, \Gamma((n + \ell.\mathrm{shift} + 1)/2)}$. -/
def gammaTreeSum (n r : ℕ) : ℝ :=
  ((curlTreeList n r).map fun leaf ↦
    let m : ℝ := (n : ℝ) + (leaf.shift : ℝ)
    Real.Gamma (m / 2) /
      (Real.sqrt Real.pi * leaf.denom * (m + 1) * Real.Gamma ((m + 1) / 2))).sum

/-- Definitional unfolding of `Papers.arxiv_2207_13477.gammaTreeSum`. -/
lemma gammaTreeSum_def (n r : ℕ) :
    gammaTreeSum n r =
      ((curlTreeList n r).map fun leaf ↦
        let m : ℝ := (n : ℝ) + (leaf.shift : ℝ)
        Real.Gamma (m / 2) /
          (Real.sqrt Real.pi * leaf.denom * (m + 1) * Real.Gamma ((m + 1) / 2))).sum := rfl

/-- Base evaluation of `gammaTreeSum` at $r = 0$. -/
@[simp, grind =]
theorem gammaTreeSum_zero (n : ℕ) :
    gammaTreeSum n 0 =
      Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * ((n : ℝ) + 1) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  simp [gammaTreeSum_def, curlTreeList_zero]

/-- Two-term recurrence for `gammaTreeSum` when $1 \le n$. -/
theorem gammaTreeSum_succ {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    gammaTreeSum n (r + 1) =
      (gammaTreeSum (n - 1) r + gammaTreeSum (n + 1) r) / (2 * (n : ℝ) + 1) := by
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
  rw [gammaTreeSum_def n (r + 1), curlTreeList_succ_eq_append hn r, List.map_append,
    List.sum_append, List.map_map, List.map_map, gammaTreeSum_def (n - 1) r,
    gammaTreeSum_def (n + 1) r, add_div]
  congr 1
  · rw [← list_sum_div, List.map_map]
    congr 1
    refine List.map_congr_left fun leaf _ ↦ ?_
    simp only [Function.comp_apply, shiftScaleLeaf, hn_sub]
    push_cast
    rw [show (n : ℝ) + ((leaf.shift : ℝ) + -1) = (n : ℝ) - 1 + (leaf.shift : ℝ) by ring, div_div]
    congr 1; ring
  · rw [← list_sum_div, List.map_map]
    congr 1
    refine List.map_congr_left fun leaf _ ↦ ?_
    simp only [Function.comp_apply, shiftScaleLeaf]
    push_cast
    rw [show (n : ℝ) + ((leaf.shift : ℝ) + 1) = (n : ℝ) + 1 + (leaf.shift : ℝ) by ring, div_div]
    congr 1; ring

/-- Lemma 5: closed-form telescoping evaluation of the Gamma-weighted leaf sum
for $r + 1 \le n$. -/
theorem gammaTreeSum_eq {n r : ℕ} (hrn : r + 1 ≤ n) :
    gammaTreeSum n r =
      Real.Gamma (((n : ℝ) - (r : ℝ)) / 2) /
        ((2 : ℝ) ^ r * Real.sqrt Real.pi * ((n : ℝ) + (r : ℝ) + 1) *
          Real.Gamma (((n : ℝ) + (r : ℝ) + 1) / 2)) := by
  induction r generalizing n with
  | zero =>
    simp [gammaTreeSum_zero]
  | succ r ih =>
    have hn1 : 1 ≤ n := by omega
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
    rw [gammaTreeSum_succ hn1 r, ih (n := n - 1) (by omega), ih (n := n + 1) (by omega)]
    set a : ℝ := ((n : ℝ) - (r : ℝ) - 1) / 2
    set b : ℝ := ((n : ℝ) + (r : ℝ)) / 2
    have ha_pos : 0 < a := by
      have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hrn
      dsimp only [a]; linarith
    have hb_pos : 0 < b := by
      have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hrn
      dsimp only [b]; linarith
    have hGa : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha_pos.ne'
    have hGb : Real.Gamma (b + 1) = b * Real.Gamma b := Real.Gamma_add_one hb_pos.ne'
    have h_arg1 : (((n - 1 : ℕ) : ℝ) - (r : ℝ)) / 2 = a := by rw [hn_sub]; dsimp only [a]; ring
    have h_arg2 : (((n + 1 : ℕ) : ℝ) - (r : ℝ)) / 2 = a + 1 := by
      push_cast; dsimp only [a]; ring
    have h_arg3 : (((n - 1 : ℕ) : ℝ) + (r : ℝ) + 1) / 2 = b := by
      rw [hn_sub]; dsimp only [b]; ring
    have h_arg4 : (((n + 1 : ℕ) : ℝ) + (r : ℝ) + 1) / 2 = b + 1 := by
      push_cast; dsimp only [b]; ring
    have h_arg5 : ((n : ℝ) - ((r + 1 : ℕ) : ℝ)) / 2 = a := by push_cast; dsimp only [a]; ring
    have h_arg6 : ((n : ℝ) + ((r + 1 : ℕ) : ℝ) + 1) / 2 = b + 1 := by
      push_cast; dsimp only [b]; ring
    have h_lin1 : ((n - 1 : ℕ) : ℝ) + (r : ℝ) + 1 = 2 * b := by
      rw [hn_sub]; dsimp only [b]; ring
    have h_lin2 : ((n + 1 : ℕ) : ℝ) + (r : ℝ) + 1 = 2 * b + 2 := by
      push_cast; dsimp only [b]; ring
    have h_lin3 : (n : ℝ) + ((r + 1 : ℕ) : ℝ) + 1 = 2 * b + 2 := by
      push_cast; dsimp only [b]; ring
    rw [h_arg1, h_arg2, h_arg3, h_arg4, h_arg5, h_arg6, h_lin1, h_lin2, h_lin3, hGa, hGb]
    have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    have hGb_ne : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have h2b2_ne : 2 * b + 2 ≠ 0 := by positivity
    have h2n1_ne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hab : b + 1 + a = (2 * (n : ℝ) + 1) / 2 := by dsimp only [a, b]; ring
    rw [pow_succ (2 : ℝ) r]
    field_simp [h2r, hpi, hGb_ne, hb_ne, h2b2_ne, h2n1_ne]
    linear_combination 4 * Real.Gamma a * hab

end ExpansionTree

end Papers.arxiv_2207_13477

end

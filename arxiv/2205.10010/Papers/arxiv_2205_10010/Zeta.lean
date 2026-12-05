module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10010.Hyperharmonic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Degenerate Hurwitz Zeta Function and Degenerate Hyperharmonic Series (Section 3)

Formalization of the degenerate Hurwitz zeta function $\zeta_\lambda(s, \delta)$, the degenerate
zeta function $\zeta_\lambda(s) = \zeta_\lambda(s, 1)$, the finite partial-sum Abel-summation
identity behind Equation `(32)`, and the convergent infinite-series identity under valid
convergence conditions ($\lambda = 1/N$ with $N \ge 1$ and $r = 1$, where $\zeta_{1/N}(s)$
terminates as a finite sum and $\sum_{n=1}^{\infty} H_{n, 1/N}^{(0)} = N$) for Section 3 of
Taekyun Kim and Dae San Kim, *Some identities on degenerate hyperharmonic numbers*
(`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.degHurwitzZeta`, `Papers.arxiv_2205_10010.degHurwitzZeta_def`:
  the degenerate Hurwitz zeta series
  $\zeta_\lambda(s, \delta) = \sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{(n + \delta)^s}$.
- `Papers.arxiv_2205_10010.degZeta`, `Papers.arxiv_2205_10010.degZeta_def`:
  the degenerate zeta function $\zeta_\lambda(s) = \zeta_\lambda(s, 1)$.
- `Papers.arxiv_2205_10010.summable_degHurwitzZeta_of_one_div_nat`,
  `Papers.arxiv_2205_10010.degZeta_one_div_nat_eq_sum`: convergence and finite-sum evaluation of
  $\zeta_{1/N}(s, \delta)$ for $N \ge 1$ (since $(1)_{n, 1/N} = 0$ for $n > N$).
- `Papers.arxiv_2205_10010.summable_degHurwitzZeta_zero_of_one_lt_re`,
  `Papers.arxiv_2205_10010.degZeta_zero_eq_tsum`: convergence at $\lambda = 0$ (classical
  Hurwitz zeta) for $\mathrm{Re}(\delta) > 0$ and $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_2205_10010.sum_Icc_degHyperHarmonic_div_pow_add`,
  `Papers.arxiv_2205_10010.sum_Icc_degHyperHarmonic_div_rpow_add_real`: exact finite partial-sum
  identity for Equation `(32)` valid for all $M \in \mathbb{N}$, $\lambda$, $r \ge 1$, and $s$,
  $$\sum_{n=1}^{M} \left( \frac{H_{n,\lambda}^{(r)}}{n^s} (1)_{n-1,\lambda} +
    H_{n,\lambda}^{(r-1)} \sum_{l=1}^{n-1} \frac{(1)_{l-1,\lambda}}{l^s} \right)
  = \left(\sum_{n=1}^{M} \frac{(1)_{n-1,\lambda}}{n^s}\right)
    \left(\sum_{n=1}^{M} H_{n,\lambda}^{(r-1)}\right).$$
- `Papers.arxiv_2205_10010.summable_degHyperHarmonic_zero_of_pos_le_one`,
  `Papers.arxiv_2205_10010.tsum_degHyperHarmonic_zero_eq_inv`: proof that for $0 < \lambda \le 1$
  and $n \ge 1$, $H_{n,\lambda}^{(0)} \ge 0$ and $\sum_{n=1}^{\infty} H_{n,\lambda}^{(0)}
  = 1 / \lambda$ (in particular $\sum_{n=1}^{\infty} H_{n, 1/N}^{(0)} = N$ for $N \ge 1$).
- `Papers.arxiv_2205_10010.tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta`,
  `Papers.arxiv_2205_10010.tsum_degHyperHarmonic_one_div_rpow_add_eq_degZeta_real`,
  `Papers.arxiv_2205_10010.exists_section3_eq32_witness`: convergent
  infinite-series identity of Section 3 for $r = 1$ and $\lambda = 1 / N$ ($N \ge 1$), showing both
  sides converge and equal $\zeta_{1/N}(s) \cdot \sum_{n=1}^{\infty} H_{n, 1/N}^{(0)}$ (in
  $\mathbb{C}$ for every $s \in \mathbb{C}$, and in $\mathbb{R}$ for every $m \in \mathbb{R}$, in
  particular $\mathrm{Re}(s) > 1$), together with a concrete non-degenerate witness at
  $N = 2$ ($\lambda = 1/2$), $r = 1$, $s = 2$.

## Source correspondence

- `main.tex`, Section 3 (unnumbered definitions of
  $\zeta_\lambda(s, \delta)$ and $\zeta_\lambda(s)$, Equation `(32)`, and the concluding display).

## Formalization Notes

- Section 3 of `main.tex` (lines 312--322) asserts the infinite-series identity `(32)` without
  convergence hypotheses on $r$ or $\lambda$. For every $r \ge 2$ and $\lambda \in \mathbb{R}$,
  $\sum_{n=1}^\infty H_{n,\lambda}^{(r-1)}$ diverges; and for nonzero $\lambda \notin
  \{1/N : N \in \mathbb{N}_+\}$, $\zeta_\lambda(m)$ diverges, while at $\lambda = 0, r = 1$ the
  series $\sum_{n=1}^\infty H_n^{(0)} = \sum_{n=1}^\infty 1/n$ diverges. Also line 314 prints
  $(k+2)^{m+1}$ instead of $(k+2)^m$ in the third sum. See
  `Papers/arxiv_2205_10010/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset Filter
open scoped Topology

section DegenerateZeta

/-- The degenerate Hurwitz zeta function (Section 3 of `arXiv:2205.10010`), defined for
complex parameters $\lambda, s, \delta \in \mathbb{C}$ by the infinite series
$\zeta_\lambda(s, \delta) = \sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{(n + \delta)^s}$
(returning `0` when the series is not summable). -/
noncomputable def degHurwitzZeta (lam s delta : ℂ) : ℂ :=
  ∑' n : ℕ, degenerateDescFactorial lam 1 n / ((n : ℂ) + delta) ^ s

/-- Unfolding identity for `degHurwitzZeta`. -/
theorem degHurwitzZeta_def (lam s delta : ℂ) :
    degHurwitzZeta lam s delta =
      ∑' n : ℕ, degenerateDescFactorial lam 1 n / ((n : ℂ) + delta) ^ s := rfl

/-- The degenerate zeta function $\zeta_\lambda(s) = \zeta_\lambda(s, 1) =
\sum_{n=1}^{\infty} \frac{(1)_{n-1,\lambda}}{n^s}$ (Section 3 of `arXiv:2205.10010`). -/
noncomputable def degZeta (lam s : ℂ) : ℂ :=
  degHurwitzZeta lam s 1

/-- Unfolding identity for `degZeta`. -/
theorem degZeta_def (lam s : ℂ) : degZeta lam s = degHurwitzZeta lam s 1 := rfl

/-- For $\lambda = 1 / N$ with $N \ge 1$ in a commutative $\mathbb{Q}$-algebra,
$(1)_{n, 1/N} = 0$ for every $n > N$. -/
theorem degenerateDescFactorial_one_div_nat_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : N < n) :
    degenerateDescFactorial (algebraMap ℚ A (1 / (N : ℚ))) 1 n = 0 := by
  have hN0 : (N : ℚ) ≠ 0 := by positivity
  induction n with
  | zero => omega
  | succ m ih =>
    rw [degenerateDescFactorial_succ]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
    · rw [ih hlt, zero_mul]
    · have hfac : (1 : A) - (N : A) * algebraMap ℚ A (1 / (N : ℚ)) = 0 := by
        rw [show (N : A) = algebraMap ℚ A (N : ℚ) by simp, ← map_mul, mul_one_div_cancel hN0,
          map_one, sub_self]
      rw [hfac, mul_zero]

/-- Summability of `degHurwitzZeta` at $\lambda = 1 / N$ ($N \ge 1$) for every
$s, \delta \in \mathbb{C}$. -/
theorem summable_degHurwitzZeta_of_one_div_nat {N : ℕ} (hN : 1 ≤ N) (s delta : ℂ) :
    Summable fun n : ℕ ↦
      degenerateDescFactorial ((N : ℂ)⁻¹) 1 n / ((n : ℂ) + delta) ^ s := by
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ ?_
  have hn' : N < n := by
    rw [Finset.mem_range, not_lt] at hn
    exact hn
  have hinv : (N : ℂ)⁻¹ = algebraMap ℚ ℂ (1 / (N : ℚ)) := by simp [one_div]
  rw [hinv, degenerateDescFactorial_one_div_nat_eq_zero hN hn', zero_div]

/-- Finite-sum evaluation of `degZeta ((N : ℂ)⁻¹) s` for $N \ge 1$. -/
theorem degZeta_one_div_nat_eq_sum {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    degZeta ((N : ℂ)⁻¹) s =
      ∑ n ∈ Finset.Icc 1 (N + 1),
        degenerateDescFactorial ((N : ℂ)⁻¹) 1 (n - 1) / (n : ℂ) ^ s := by
  rw [degZeta_def, degHurwitzZeta_def]
  have htsum :
      (∑' n : ℕ, degenerateDescFactorial ((N : ℂ)⁻¹) 1 n / ((n : ℂ) + 1) ^ s) =
        ∑ n ∈ Finset.range (N + 1),
          degenerateDescFactorial ((N : ℂ)⁻¹) 1 n / ((n : ℂ) + 1) ^ s := by
    refine tsum_eq_sum fun n hn ↦ ?_
    have hn' : N < n := by
      rw [Finset.mem_range, not_lt] at hn
      exact hn
    have hinv : (N : ℂ)⁻¹ = algebraMap ℚ ℂ (1 / (N : ℚ)) := by simp [one_div]
    rw [hinv, degenerateDescFactorial_one_div_nat_eq_zero hN hn', zero_div]
  rw [htsum]
  clear htsum
  have hgen : ∀ M : ℕ,
      (∑ n ∈ Finset.range M,
          degenerateDescFactorial ((N : ℂ)⁻¹) 1 n / ((n : ℂ) + 1) ^ s) =
        ∑ k ∈ Finset.Icc 1 M,
          degenerateDescFactorial ((N : ℂ)⁻¹) 1 (k - 1) / (k : ℂ) ^ s := fun M ↦ by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos m), ih,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact hgen (N + 1)

/-- Summability of `degHurwitzZeta 0 s delta` (classical Hurwitz zeta) for $\mathrm{Re}(\delta) > 0$
and $\mathrm{Re}(s) > 1$. -/
theorem summable_degHurwitzZeta_zero_of_one_lt_re {s delta : ℂ} (hdelta : 0 < delta.re)
    (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ degenerateDescFactorial (0 : ℂ) 1 n / ((n : ℂ) + delta) ^ s := by
  simp only [degenerateDescFactorial_zero_left, one_pow]
  have hp : Summable fun n : ℕ ↦ Real.exp (Real.pi * |s.im|) * (n : ℝ) ^ (-s.re) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1))).mul_left _
  refine Summable.of_norm_bounded_eventually hp ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [one_div, ← Complex.cpow_neg]
  have hle_cpow := Complex.norm_cpow_le ((n : ℂ) + delta) (-s)
  have hnorm_ge : (n : ℝ) ≤ ‖(n : ℂ) + delta‖ := by
    have h1 : (n : ℝ) ≤ ((n : ℂ) + delta).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    exact h1.trans (Complex.re_le_norm _)
  have hpow_le : ‖(n : ℂ) + delta‖ ^ (-s).re ≤ (n : ℝ) ^ (-s.re) := by
    rw [Complex.neg_re]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) hnorm_ge (by linarith)
  calc
    ‖((n : ℂ) + delta) ^ (-s)‖
        ≤ ‖(n : ℂ) + delta‖ ^ (-s).re / Real.exp (((n : ℂ) + delta).arg * (-s).im) := hle_cpow
    _ = ‖(n : ℂ) + delta‖ ^ (-s).re * Real.exp (-(((n : ℂ) + delta).arg * (-s).im)) := by
        rw [div_eq_mul_inv, Real.exp_neg]
    _ ≤ (n : ℝ) ^ (-s.re) * Real.exp (Real.pi * |s.im|) := by
        refine mul_le_mul hpow_le ?_ (Real.exp_pos _).le (by positivity)
        rw [Real.exp_le_exp]
        have h2 : |(-(((n : ℂ) + delta).arg * (-s).im))| ≤ Real.pi * |s.im| := by
          rw [abs_neg, abs_mul, Complex.neg_im, abs_neg]
          exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg s.im)
        exact le_trans (le_abs_self _) h2
    _ = Real.exp (Real.pi * |s.im|) * (n : ℝ) ^ (-s.re) := mul_comm _ _

/-- At $\lambda = 0$, `degZeta 0 s` equals $\sum_{n=0}^{\infty} (n + 1)^{-s}$. -/
theorem degZeta_zero_eq_tsum (s : ℂ) :
    degZeta 0 s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s := by
  simp [degZeta_def, degHurwitzZeta_def]

end DegenerateZeta

section FiniteEquationThirtyTwo

/-- General finite Abel-summation / discrete integration-by-parts identity underlying Equation
`(32)` of `arXiv:2205.10010`: for any $M \in \mathbb{N}$, any commutative $\mathbb{Q}$-algebra
$A$, any $\lambda \in A$, any $r \ge 1$, and any weight function $w : \mathbb{N} \to A$,
$$\sum_{n=1}^{M} \left( H_{n,\lambda}^{(r)} w(n) (1)_{n-1,\lambda} +
  H_{n,\lambda}^{(r-1)} \sum_{l=1}^{n-1} w(l) (1)_{l-1,\lambda} \right)
= \left( \sum_{n=1}^{M} w(n) (1)_{n-1,\lambda} \right)
  \left( \sum_{n=1}^{M} H_{n,\lambda}^{(r-1)} \right).$$ -/
theorem sum_Icc_degHyperHarmonic_mul_weight_add {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) {r : ℕ} (hr : 1 ≤ r) (w : ℕ → A) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M,
        (degHyperHarmonic lam n r * w n * degenerateDescFactorial lam 1 (n - 1) +
          degHyperHarmonic lam n (r - 1) *
            ∑ l ∈ Finset.Icc 1 (n - 1), w l * degenerateDescFactorial lam 1 (l - 1))) =
      (∑ n ∈ Finset.Icc 1 M, w n * degenerateDescFactorial lam 1 (n - 1)) *
        ∑ n ∈ Finset.Icc 1 M, degHyperHarmonic lam n (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos m),
      Finset.sum_Icc_succ_top (Nat.succ_pos m), Nat.add_sub_cancel]
    have hH : degHyperHarmonic lam (m + 1) (r' + 1) =
        ∑ k ∈ Finset.Icc 1 (m + 1), degHyperHarmonic lam k r' :=
      degHyperHarmonic_succ_right lam (m + 1) r'
    have hH_split :
        (∑ k ∈ Finset.Icc 1 (m + 1), degHyperHarmonic lam k r') =
          (∑ k ∈ Finset.Icc 1 m, degHyperHarmonic lam k r') +
            degHyperHarmonic lam (m + 1) r' :=
      Finset.sum_Icc_succ_top (Nat.succ_pos m) _
    rw [hH, hH_split]
    ring

/-- Finite partial-sum version of Equation `(32)` in `arXiv:2205.10010` over $\mathbb{C}$ (valid
unconditionally for every truncation $M \in \mathbb{N}$, arbitrary $\lambda, s \in \mathbb{C}$, and
every $r \ge 1$):
$$\sum_{n=1}^{M} \left( \frac{H_{n,\lambda}^{(r)}}{n^s} (1)_{n-1,\lambda} +
  H_{n,\lambda}^{(r-1)} \sum_{l=1}^{n-1} \frac{(1)_{l-1,\lambda}}{l^s} \right)
= \left(\sum_{n=1}^{M} \frac{(1)_{n-1,\lambda}}{n^s}\right)
  \left(\sum_{n=1}^{M} H_{n,\lambda}^{(r-1)}\right).$$ -/
theorem sum_Icc_degHyperHarmonic_div_pow_add (lam s : ℂ) {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M,
        (degHyperHarmonic lam n r / (n : ℂ) ^ s * degenerateDescFactorial lam 1 (n - 1) +
          degHyperHarmonic lam n (r - 1) *
            ∑ l ∈ Finset.Icc 1 (n - 1), degenerateDescFactorial lam 1 (l - 1) / (l : ℂ) ^ s)) =
      (∑ n ∈ Finset.Icc 1 M, degenerateDescFactorial lam 1 (n - 1) / (n : ℂ) ^ s) *
        ∑ n ∈ Finset.Icc 1 M, degHyperHarmonic lam n (r - 1) := by
  have h := sum_Icc_degHyperHarmonic_mul_weight_add lam hr (fun n : ℕ ↦ ((n : ℂ) ^ s)⁻¹) M
  simpa only [div_eq_mul_inv, mul_comm (((_ : ℕ) : ℂ) ^ s)⁻¹] using h

/-- Real-valued finite partial-sum version of Equation `(32)` in `arXiv:2205.10010` for all
$M \in \mathbb{N}$, $\lambda, m \in \mathbb{R}$, and $r \ge 1$. -/
theorem sum_Icc_degHyperHarmonic_div_rpow_add_real (lam m : ℝ) {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M,
        (degHyperHarmonic lam n r / (n : ℝ) ^ m * degenerateDescFactorial lam 1 (n - 1) +
          degHyperHarmonic lam n (r - 1) *
            ∑ l ∈ Finset.Icc 1 (n - 1), degenerateDescFactorial lam 1 (l - 1) / (l : ℝ) ^ m)) =
      (∑ n ∈ Finset.Icc 1 M, degenerateDescFactorial lam 1 (n - 1) / (n : ℝ) ^ m) *
        ∑ n ∈ Finset.Icc 1 M, degHyperHarmonic lam n (r - 1) := by
  have h := sum_Icc_degHyperHarmonic_mul_weight_add lam hr (fun n : ℕ ↦ ((n : ℝ) ^ m)⁻¹) M
  simpa only [div_eq_mul_inv, mul_comm (((_ : ℕ) : ℝ) ^ m)⁻¹] using h

end FiniteEquationThirtyTwo

section ConvergentEquationThirtyTwo

private lemma one_sub_mul_degHarmonic_eq_prod {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) (M : ℕ) :
    1 - lam * degHarmonic lam M =
      ∏ j ∈ Finset.Icc 1 M, (1 - algebraMap ℚ A (1 / (j : ℚ)) * lam) := by
  rw [mul_degHarmonic_eq_one_sub, sub_sub_cancel]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), ← ih, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      pow_succ]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hinv : algebraMap ℚ A (1 / ((m + 1).factorial : ℚ)) =
        algebraMap ℚ A (1 / (m.factorial : ℚ)) *
          algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) := by
      rw [← map_mul]; congr 1
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp
    have hfac : ((m + 1 : ℕ) : A) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) = 1 := by
      rw [show ((m + 1 : ℕ) : A) = algebraMap ℚ A ((m + 1 : ℕ) : ℚ) by simp, ← map_mul,
        mul_one_div_cancel hm1, map_one]
    have hstep : (-1 : A) * (lam - 1 - (m : A)) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) =
        1 - algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) * lam := by
      calc
        (-1 : A) * (lam - 1 - (m : A)) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ))
            = (((m + 1 : ℕ) : A) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ))) -
                algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) * lam := by
              push_cast; ring
        _ = 1 - algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) * lam := by rw [hfac]
    rw [hinv]
    calc
      (-1 : A) ^ m * (-1 : A) *
          (algebraMap ℚ A (1 / (m.factorial : ℚ)) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ)) *
            ((descPochhammer A m).eval (lam - 1) * (lam - 1 - (m : A))))
          = (-1 : A) ^ m * (algebraMap ℚ A (1 / (m.factorial : ℚ)) *
              (descPochhammer A m).eval (lam - 1)) *
              ((-1 : A) * (lam - 1 - (m : A)) * algebraMap ℚ A (1 / ((m + 1 : ℕ) : ℚ))) := by
            ring
      _ = _ := by rw [hstep]

/-- For real $\lambda \le 1$ and $n \ge 1$, the $r = 0$ degenerate hyperharmonic number
$H_{n,\lambda}^{(0)}$ is nonnegative. -/
theorem degHyperHarmonic_zero_nonneg {lam : ℝ} (hlam : lam ≤ 1) (n : ℕ) :
    0 ≤ degHyperHarmonic lam n 0 := by
  rcases n with _ | k
  · simp
  · rw [degHyperHarmonic_succ_zero, coeff_compDegLog_succ_eq_descPochhammer, eq_ratCast]
    have hfac : 0 ≤ (1 / ((k + 1).factorial : ℝ)) := by positivity
    have hdesc : 0 ≤ (-1 : ℝ) ^ k * (descPochhammer ℝ k).eval (lam - 1) := by
      clear hfac
      induction k with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_natCast, pow_succ]
        have hneg : 0 ≤ -(lam - 1 - (m : ℝ)) := by linarith
        calc
          0 ≤ ((-1 : ℝ) ^ m * (descPochhammer ℝ m).eval (lam - 1)) * (-(lam - 1 - (m : ℝ))) :=
              mul_nonneg ih hneg
          _ = (-1 : ℝ) ^ m * (-1 : ℝ) * ((descPochhammer ℝ m).eval (lam - 1) *
                (lam - 1 - (m : ℝ))) := by ring
    push_cast
    calc
      0 ≤ (1 / ((k + 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ k * (descPochhammer ℝ k).eval (lam - 1)) := mul_nonneg hfac hdesc
      _ = (-1 : ℝ) ^ k * ((1 / ((k + 1).factorial : ℝ)) *
            (descPochhammer ℝ k).eval (lam - 1)) := by ring

/-- Telescoping partial sum $\sum_{n=1}^{M} H_{n,\lambda}^{(0)} = H_{M,\lambda}$ in any
commutative $\mathbb{Q}$-algebra $A$. -/
theorem sum_Icc_degHyperHarmonic_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, degHyperHarmonic lam n 0 = degHarmonic lam M := by
  rw [← degHyperHarmonic_one_right, degHyperHarmonic_succ_right]

private lemma bernoulli_prod_one_add_ge {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    calc
      1 + (f a + ∑ i ∈ s, f i) ≤ (1 + f a) * (1 + ∑ i ∈ s, f i) := by nlinarith
      _ ≤ (1 + f a) * ∏ i ∈ s, (1 + f i) := mul_le_mul_of_nonneg_left ih' (by linarith)

/-- For real $0 < \lambda \le 1$, $\prod_{j=1}^M (1 - \lambda / j) \to 0$ as $M \to \infty$,
so $H_{M,\lambda} \to 1 / \lambda$. -/
theorem tendsto_degHarmonic_atTop {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    Tendsto (fun M : ℕ ↦ degHarmonic lam M) atTop (𝓝 lam⁻¹) := by
  have hprod_tendsto :
      Tendsto (fun M : ℕ ↦ ∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ))) atTop (𝓝 0) := by
    have hupper : ∀ M : ℕ, 0 ≤ ∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ)) ∧
        ∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ)) ≤ (1 + lam * (harmonic M : ℝ))⁻¹ := by
      intro M
      have hmem : ∀ j ∈ Finset.Icc 1 M, 0 ≤ lam / (j : ℝ) ∧ lam / (j : ℝ) ≤ 1 := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        exact ⟨by positivity, (div_le_one (by positivity)).mpr (hle.trans hjr)⟩
      have hp0 : 0 ≤ ∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ)) :=
        Finset.prod_nonneg fun j hj ↦ by linarith [(hmem j hj).2]
      have hp_mul : (∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ))) *
          (∏ j ∈ Finset.Icc 1 M, (1 + lam / (j : ℝ))) ≤ 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · have hj0 := (hmem j hj).1
          have hj1 := (hmem j hj).2
          nlinarith
        · have : (1 - lam / (j : ℝ)) * (1 + lam / (j : ℝ)) = 1 - (lam / (j : ℝ)) ^ 2 := by ring
          rw [this]
          linarith [sq_nonneg (lam / (j : ℝ))]
      have hbern : 1 + lam * (harmonic M : ℝ) ≤ ∏ j ∈ Finset.Icc 1 M, (1 + lam / (j : ℝ)) := by
        have hsum_eq : lam * (harmonic M : ℝ) = ∑ j ∈ Finset.Icc 1 M, lam / (j : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [div_eq_mul_inv]
        rw [hsum_eq]
        exact bernoulli_prod_one_add_ge _ fun j hj ↦ (hmem j hj).1
      have hhar_nonneg : (0 : ℝ) ≤ (harmonic M : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        exact Finset.sum_nonneg fun j _ ↦ by positivity
      have hden_pos : 0 < 1 + lam * (harmonic M : ℝ) := by positivity
      have hp_mul' : (∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ))) *
          (1 + lam * (harmonic M : ℝ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hbern hp0).trans hp_mul
      exact ⟨hp0, by simpa only [mul_one] using (le_inv_mul_iff₀' hden_pos).mpr hp_mul'⟩
    have hhar_tendsto : Tendsto (fun M : ℕ ↦ (1 + lam * (harmonic M : ℝ))⁻¹) atTop (𝓝 0) := by
      have hlog : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hhar : Tendsto (fun M : ℕ ↦ (harmonic M : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun M : ℕ ↦ by
          simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic M) hlog
      have hden : Tendsto (fun M : ℕ ↦ 1 + lam * (harmonic M : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop hpos hhar)
      exact tendsto_inv_atTop_zero.comp hden
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhar_tendsto
      (fun M ↦ (hupper M).1) (fun M ↦ (hupper M).2)
  have hprod_eq : (fun M : ℕ ↦ degHarmonic lam M) =
      fun M : ℕ ↦ lam⁻¹ * (1 - ∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ))) := by
    ext M
    have h1 := one_sub_mul_degHarmonic_eq_prod lam M
    simp only [eq_ratCast] at h1
    have h1' : 1 - lam * degHarmonic lam M = ∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ)) := by
      rw [h1]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; rw [one_div, mul_comm, div_eq_mul_inv]
    have h2 : lam * degHarmonic lam M = 1 - ∏ j ∈ Finset.Icc 1 M, (1 - lam / (j : ℝ)) := by
      linear_combination -h1'
    exact (eq_inv_mul_iff_mul_eq₀ hpos.ne').mpr h2
  rw [hprod_eq]
  simpa using (tendsto_const_nhds (x := lam⁻¹)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod_tendsto)

/-- For real $0 < \lambda \le 1$, the series $\sum_{n=0}^{\infty} H_{n+1,\lambda}^{(0)}$ is
summable and equals $\lambda^{-1}$. -/
theorem hasSum_degHyperHarmonic_zero_of_pos_le_one {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    HasSum (fun n : ℕ ↦ degHyperHarmonic lam (n + 1) 0) lam⁻¹ := by
  have hnn : ∀ n : ℕ, 0 ≤ degHyperHarmonic lam (n + 1) 0 := fun n ↦
    degHyperHarmonic_zero_nonneg hle (n + 1)
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, degHyperHarmonic lam (n + 1) 0 =
      degHarmonic lam M := fun M ↦ by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, degHarmonic_succ, degHyperHarmonic_succ_zero]
  have htend : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, degHyperHarmonic lam (n + 1) 0)
      atTop (𝓝 lam⁻¹) := by
    simpa only [hpart] using tendsto_degHarmonic_atTop hpos hle
  exact (hasSum_iff_tendsto_nat_of_nonneg hnn lam⁻¹).mpr htend

/-- Summability of `degHyperHarmonic lam (n + 1) 0` for $0 < \lambda \le 1$. -/
theorem summable_degHyperHarmonic_zero_of_pos_le_one {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    Summable (fun n : ℕ ↦ degHyperHarmonic lam (n + 1) 0) :=
  (hasSum_degHyperHarmonic_zero_of_pos_le_one hpos hle).summable

/-- Exact sum $\sum_{n=0}^{\infty} H_{n+1,\lambda}^{(0)} = \lambda^{-1}$ for $0 < \lambda \le 1$. -/
theorem tsum_degHyperHarmonic_zero_eq_inv {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    ∑' n : ℕ, degHyperHarmonic lam (n + 1) 0 = lam⁻¹ :=
  (hasSum_degHyperHarmonic_zero_of_pos_le_one hpos hle).tsum_eq

/-- For $\lambda = 1 / N$ ($N \ge 1$) and $r = 1$, both sides of the Section 3 identity of
`arXiv:2205.10010` converge unconditionally for every $s \in \mathbb{C}$ (in particular for
$\mathrm{Re}(s) > 1$), and satisfy
$$\sum_{n=0}^{\infty} \left( \frac{H_{n+1, 1/N}^{(1)}}{(n + 1)^s} (1)_{n, 1/N} +
  H_{n+1, 1/N}^{(0)} \sum_{l=1}^{n} \frac{(1)_{l-1, 1/N}}{l^s} \right)
= \zeta_{1/N}(s) \sum_{n=0}^{\infty} H_{n+1, 1/N}^{(0)} = N \cdot \zeta_{1/N}(s).$$ -/
theorem tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    Summable (fun n : ℕ ↦
        degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ s *
          degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
        degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
          ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ s) ∧
      Summable (fun n : ℕ ↦ degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0) ∧
      (∑' n : ℕ,
        (degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ s *
            degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
          degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ s)) =
        degZeta ((N : ℂ)⁻¹) s * ∑' n : ℕ, degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 := by
  have hNr : 0 < ((N : ℝ)⁻¹) := by positivity
  have hNle : ((N : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hreal := hasSum_degHyperHarmonic_zero_of_pos_le_one hNr hNle
  have hmap : ∀ n : ℕ, ((degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 : ℝ) : ℂ) =
      degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 := fun n ↦ by
    have h := map_degHyperHarmonic Complex.ofRealHom ((N : ℝ)⁻¹) (n + 1) 0
    change ((degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 : ℝ) : ℂ) =
      degHyperHarmonic (((N : ℝ)⁻¹ : ℝ) : ℂ) (n + 1) 0 at h
    rw [h, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hcomplex_hasSum : HasSum (fun n : ℕ ↦ degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0) (N : ℂ) := by
    have hsum_c : HasSum (fun n : ℕ ↦ ((degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 : ℝ) : ℂ))
        ((((N : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) := Complex.hasSum_ofReal.mpr hreal
    have hinvN : ((((N : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) = (N : ℂ) := by simp
    rw [hinvN] at hsum_c
    exact hsum_c.congr_fun fun n ↦ (hmap n).symm
  have hsum_0 : Summable (fun n : ℕ ↦ degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0) :=
    hcomplex_hasSum.summable
  have hzero_tail : ∀ n : ℕ, N < n → degenerateDescFactorial ((N : ℂ)⁻¹) 1 n = 0 := by
    intro n hn
    have hinv : (N : ℂ)⁻¹ = algebraMap ℚ ℂ (1 / (N : ℚ)) := by simp [one_div]
    rw [hinv]
    exact degenerateDescFactorial_one_div_nat_eq_zero hN hn
  have hinner_const : ∀ n : ℕ, N + 1 ≤ n →
      (∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ s) =
        degZeta ((N : ℂ)⁻¹) s := by
    intro n hn
    rw [degZeta_one_div_nat_eq_sum hN s]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun l hl hln ↦ ?_
    rw [Finset.mem_Icc] at hl hln
    push Not at hln
    have hl' : N + 1 < l := by omega
    rw [hzero_tail (l - 1) (by omega), zero_div]
  have hterm_eq : ∀ᶠ n : ℕ in atTop,
      (degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ s *
          degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
        degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
          ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ s) =
        degZeta ((N : ℂ)⁻¹) s * degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 := by
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
    rw [hzero_tail n (by omega), mul_zero, zero_add, hinner_const n hn, mul_comm]
  have hsum_lhs : Summable (fun n : ℕ ↦
      degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ s *
        degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
      degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
        ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ s) := by
    refine (hsum_0.mul_left (degZeta ((N : ℂ)⁻¹) s)).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    exact hterm_eq.mono fun _ h ↦ h.symm
  have htend_lhs :
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M,
          (degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ s *
              degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
            degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
              ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ s))
        atTop (𝓝 (degZeta ((N : ℂ)⁻¹) s * ∑' n : ℕ, degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0)) := by
    have hpart_eq : ∀ M : ℕ,
        (∑ n ∈ Finset.range M,
          (degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ s *
              degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
            degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
              ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ s)) =
          (∑ n ∈ Finset.Icc 1 M, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (n - 1) / (n : ℂ) ^ s) *
            ∑ n ∈ Finset.Icc 1 M, degHyperHarmonic ((N : ℂ)⁻¹) n 0 := fun M ↦ by
      have hfin := sum_Icc_degHyperHarmonic_div_pow_add ((N : ℂ)⁻¹) s le_rfl M
      rw [Nat.sub_self] at hfin
      rw [← hfin]
      clear hfin
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos m), ih,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hzeta_ev : ∀ᶠ M : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 M, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (n - 1) / (n : ℂ) ^ s) =
          degZeta ((N : ℂ)⁻¹) s := by
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with M hM
      exact hinner_const M hM
    have hsum0_ev :
        Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, degHyperHarmonic ((N : ℂ)⁻¹) n 0)
          atTop (𝓝 (∑' n : ℕ, degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0)) := by
      have heq_part : ∀ M : ℕ,
          (∑ n ∈ Finset.Icc 1 M, degHyperHarmonic ((N : ℂ)⁻¹) n 0) =
            ∑ n ∈ Finset.range M, degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 := fun M ↦ by
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ, ih]
      simp_rw [heq_part]
      rw [hcomplex_hasSum.tsum_eq]
      exact hcomplex_hasSum.tendsto_sum_nat
    have hzeta_lim :
        Tendsto (fun M : ℕ ↦
            ∑ n ∈ Finset.Icc 1 M, degenerateDescFactorial ((N : ℂ)⁻¹) 1 (n - 1) / (n : ℂ) ^ s)
          atTop (𝓝 (degZeta ((N : ℂ)⁻¹) s)) :=
      tendsto_const_nhds.congr' (hzeta_ev.mono fun _ h ↦ h.symm)
    have hmul_tendsto := hzeta_lim.mul hsum0_ev
    simp_rw [hpart_eq]
    exact hmul_tendsto
  refine ⟨hsum_lhs, hsum_0, ?_⟩
  exact tendsto_nhds_unique hsum_lhs.hasSum.tendsto_sum_nat htend_lhs

/-- Real-valued convergent infinite-series identity for Section 3 of `arXiv:2205.10010` when
$r = 1$ and $\lambda = 1 / N$ ($N \ge 1$). -/
theorem tsum_degHyperHarmonic_one_div_rpow_add_eq_degZeta_real {N : ℕ} (hN : 1 ≤ N) (m : ℝ) :
    Summable (fun n : ℕ ↦
        degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 1 / (n + 1 : ℝ) ^ m *
          degenerateDescFactorial ((N : ℝ)⁻¹) 1 n +
        degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 *
          ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℝ)⁻¹) 1 (l - 1) / (l : ℝ) ^ m) ∧
      Summable (fun n : ℕ ↦ degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0) ∧
      (∑' n : ℕ,
        (degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 1 / (n + 1 : ℝ) ^ m *
            degenerateDescFactorial ((N : ℝ)⁻¹) 1 n +
          degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℝ)⁻¹) 1 (l - 1) / (l : ℝ) ^ m)) =
        (∑' n : ℕ, degenerateDescFactorial ((N : ℝ)⁻¹) 1 n / (n + 1 : ℝ) ^ m) *
          ∑' n : ℕ, degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 := by
  have hc := tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta hN (m : ℂ)
  have hsum_0 := summable_degHyperHarmonic_zero_of_pos_le_one (by positivity : 0 < (N : ℝ)⁻¹)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hN))
  have hd : ∀ r n : ℕ, ((degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) r : ℝ) : ℂ) =
      degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) r := fun r n ↦ by
    have h := map_degHyperHarmonic Complex.ofRealHom ((N : ℝ)⁻¹) (n + 1) r
    change ((degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) r : ℝ) : ℂ) =
      degHyperHarmonic (((N : ℝ)⁻¹ : ℝ) : ℂ) (n + 1) r at h
    rw [h, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hf : ∀ k : ℕ, ((degenerateDescFactorial ((N : ℝ)⁻¹) 1 k : ℝ) : ℂ) =
      degenerateDescFactorial ((N : ℂ)⁻¹) 1 k := fun k ↦ by
    have h := RingHom.map_degenerateDescFactorial Complex.ofRealHom ((N : ℝ)⁻¹) 1 k
    change ((degenerateDescFactorial ((N : ℝ)⁻¹) 1 k : ℝ) : ℂ) =
      degenerateDescFactorial (((N : ℝ)⁻¹ : ℝ) : ℂ) ((1 : ℝ) : ℂ) k at h
    rw [h, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_one]
  have hterm_map : ∀ n : ℕ,
      (((degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 1 / (n + 1 : ℝ) ^ m *
            degenerateDescFactorial ((N : ℝ)⁻¹) 1 n +
          degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n,
              degenerateDescFactorial ((N : ℝ)⁻¹) 1 (l - 1) / (l : ℝ) ^ m : ℝ) : ℂ) =
        degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ (m : ℂ) *
            degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
          degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n,
              degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ (m : ℂ)) := by
    intro n
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum]
    rw [hd 1 n, hd 0 n, hf n, Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ) + 1)]
    congr 1
    · push_cast; rfl
    · congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hf (l - 1), Complex.ofReal_cpow (by positivity : 0 ≤ (l : ℝ)), Complex.ofReal_natCast]
  have hsum_lhs : Summable (fun n : ℕ ↦
      degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 1 / (n + 1 : ℝ) ^ m *
        degenerateDescFactorial ((N : ℝ)⁻¹) 1 n +
      degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 *
        ∑ l ∈ Finset.Icc 1 n, degenerateDescFactorial ((N : ℝ)⁻¹) 1 (l - 1) / (l : ℝ) ^ m) := by
    rw [← Complex.summable_ofReal]
    exact hc.1.congr fun n ↦ (hterm_map n).symm
  refine ⟨hsum_lhs, hsum_0, ?_⟩
  apply Complex.ofReal_injective
  have hc_eq := hc.2.2
  have hlhs_c :
      ((∑' n : ℕ,
        (degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 1 / (n + 1 : ℝ) ^ m *
            degenerateDescFactorial ((N : ℝ)⁻¹) 1 n +
          degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n,
              degenerateDescFactorial ((N : ℝ)⁻¹) 1 (l - 1) / (l : ℝ) ^ m) : ℝ) : ℂ) =
      ∑' n : ℕ,
        (degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ (m : ℂ) *
            degenerateDescFactorial ((N : ℂ)⁻¹) 1 n +
          degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n,
              degenerateDescFactorial ((N : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ (m : ℂ)) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm_map
  have hzeta_c :
      ((∑' n : ℕ, degenerateDescFactorial ((N : ℝ)⁻¹) 1 n / (n + 1 : ℝ) ^ m : ℝ) : ℂ) =
        degZeta ((N : ℂ)⁻¹) (m : ℂ) := by
    rw [degZeta_def, degHurwitzZeta_def, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.ofReal_div, hf n, Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ) + 1)]
    push_cast; rfl
  have h0_c :
      ((∑' n : ℕ, degHyperHarmonic ((N : ℝ)⁻¹) (n + 1) 0 : ℝ) : ℂ) =
        ∑' n : ℕ, degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (hd 0)
  rw [Complex.ofReal_mul, hzeta_c, h0_c, hlhs_c]
  exact hc_eq

/-- Non-degenerate concrete witness for Section 3 Equation `(32)` of `arXiv:2205.10010` at
$N = 2$ ($\lambda = 1/2$), $r = 1$, and $s = 2$ ($\mathrm{Re}(s) = 2 > 1$):
$\zeta_{1/2}(2) = \frac{47}{36} \ne 0$, $\sum_{n=0}^{\infty} H_{n+1, 1/2}^{(0)} = 2 \ne 0$,
and `tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta` applies to give the convergent series sum
$\frac{47}{36} \cdot 2 = \frac{47}{18}$. -/
theorem exists_section3_eq32_witness :
    (1 : ℝ) < (2 : ℂ).re ∧
      degZeta ((2 : ℂ)⁻¹) 2 = 47 / 36 ∧
      degZeta ((2 : ℂ)⁻¹) 2 ≠ 0 ∧
      (∑' n : ℕ, degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0) = 2 ∧
      (∑' n : ℕ, degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0) ≠ 0 ∧
      Summable (fun n : ℕ ↦
        degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ (2 : ℂ) *
          degenerateDescFactorial ((2 : ℂ)⁻¹) 1 n +
        degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0 *
          ∑ l ∈ Finset.Icc 1 n,
            degenerateDescFactorial ((2 : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ (2 : ℂ)) ∧
      Summable (fun n : ℕ ↦ degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0) ∧
      (∑' n : ℕ,
        (degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ (2 : ℂ) *
            degenerateDescFactorial ((2 : ℂ)⁻¹) 1 n +
          degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n,
              degenerateDescFactorial ((2 : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ (2 : ℂ))) =
        degZeta ((2 : ℂ)⁻¹) 2 * ∑' n : ℕ, degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0 ∧
      (∑' n : ℕ,
        (degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 1 / (n + 1 : ℂ) ^ (2 : ℂ) *
            degenerateDescFactorial ((2 : ℂ)⁻¹) 1 n +
          degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0 *
            ∑ l ∈ Finset.Icc 1 n,
              degenerateDescFactorial ((2 : ℂ)⁻¹) 1 (l - 1) / (l : ℂ) ^ (2 : ℂ))) =
        47 / 18 := by
  have hre : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hzeta : degZeta ((2 : ℂ)⁻¹) 2 = 47 / 36 := by
    have hsum := degZeta_one_div_nat_eq_sum (by norm_num : 1 ≤ 2) 2
    simp only [Nat.cast_ofNat] at hsum
    rw [hsum, show 2 + 1 = 3 from rfl,
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
      degenerateDescFactorial_zero, degenerateDescFactorial_one, degenerateDescFactorial_two]
    norm_num
  have htsum0_real : (∑' n : ℕ, degHyperHarmonic ((2 : ℝ)⁻¹) (n + 1) 0) = 2 := by
    rw [tsum_degHyperHarmonic_zero_eq_inv (by norm_num) (by norm_num)]
    norm_num
  have hmap0 : ∀ n : ℕ, ((degHyperHarmonic ((2 : ℝ)⁻¹) (n + 1) 0 : ℝ) : ℂ) =
      degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0 := fun n ↦ by
    have h := map_degHyperHarmonic Complex.ofRealHom ((2 : ℝ)⁻¹) (n + 1) 0
    change ((degHyperHarmonic ((2 : ℝ)⁻¹) (n + 1) 0 : ℝ) : ℂ) =
      degHyperHarmonic (((2 : ℝ)⁻¹ : ℝ) : ℂ) (n + 1) 0 at h
    rw [h, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have htsum0 : (∑' n : ℕ, degHyperHarmonic ((2 : ℂ)⁻¹) (n + 1) 0) = 2 := by
    have h := congrArg ((↑) : ℝ → ℂ) htsum0_real
    rw [Complex.ofReal_tsum] at h
    simpa [hmap0] using h
  have hmain := tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta (by norm_num : 1 ≤ 2) 2
  simp only [Nat.cast_ofNat] at hmain
  refine ⟨hre, hzeta, ?_, htsum0, ?_, hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  · rw [hzeta]; norm_num
  · rw [htsum0]; norm_num
  · rw [hmain.2.2, hzeta, htsum0]; norm_num

end ConvergentEquationThirtyTwo

end Papers.arxiv_2205_10010

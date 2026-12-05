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

public import Papers.arxiv_2205_10010.AnalyticDerivative
public import Papers.arxiv_2205_10010.Explicit
public import Papers.arxiv_2205_10010.Zeta

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Statement Discrepancies, Counterexamples, and Repaired Forms (`arXiv:2205.10010`)

Compiling counterexamples on genuine carriers and sharp repaired theorems for the discrepancies
recorded in `README.md#formalization-notes` for Taekyun Kim and Dae San Kim,
*Some identities on degenerate hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.derivative_degHyperHarmonicSeries_eq21_false`: counterexample inside
  the convergence disk ($|1 / 2| < 1$) showing that the misprinted factor $(1 - r / \lambda)$ in
  intermediate Equation `(21)` (line 190 of `main.tex`) differs from the true derivative of
  $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$ at $\lambda = 2, r = 1, z = 1 / 2$ ($\frac{5}{2}$ vs.
  $\frac{19}{4}$), whereas Equation `(20)` holds (`hasDerivAt_neg_degenerateLog_div_pow_of_pos`).
- `Papers.arxiv_2205_10010.thm3_divided_false_at_one`: counterexample to the unguarded divided
  form of Theorem 3 at $\lambda = 1, k = 1, n = 1$ (where $\binom{\lambda - 1}{k} = 0$ and
  $H_{1, 1}^{(2)} = 1 \ne 0$).
- `Papers.arxiv_2205_10010.thm3_repaired_cleared`,
  `Papers.arxiv_2205_10010.thm3_repaired_guarded`: sharp repaired formulations of Theorem 3.
- `Papers.arxiv_2205_10010.eq32_line314_exponent_typo_false`: counterexample showing that the
  third inner sum printed in line 314 of Equation `(32)` with denominator $(k + 2)^{m + 1}$
  differs from the intended $(k + 2)^m$ sum at $\lambda = 1 / 2, m = 1$ ($\frac{1}{18} \ne
  \frac{1}{6}$).
- `Papers.arxiv_2205_10010.not_summable_degHyperHarmonic_at_one_one`,
  `Papers.arxiv_2205_10010.not_summable_degHyperHarmonic_of_two_le`: proof that for **every**
  $r \ge 2$ and **every** $\lambda \in \mathbb{R}$, the RHS series
  $\sum_{n=0}^{\infty} H_{n+1, \lambda}^{(r - 1)}$ in Section 3 (line 321 of `main.tex`) diverges.
- `Papers.arxiv_2205_10010.not_summable_degHyperHarmonic_zero_at_zero`: divergence of
  $\sum_{n=0}^{\infty} H_{n+1, 0}^{(0)} = \sum_{n=1}^{\infty} \frac{1}{n}$ at $\lambda = 0, r = 1$.
- `Papers.arxiv_2205_10010.not_summable_degZeta_of_ne_zero_ne_one_div`,
  `Papers.arxiv_2205_10010.not_summable_degZeta_at_neg_one`: divergence of the degenerate zeta
  series $\zeta_\lambda(m) = \sum_{n=0}^{\infty} \frac{(1)_{n, \lambda}}{(n + 1)^m}$ for
  **every** $\lambda \ne 0$ outside $\{1/N : N \ge 1\}$ (and in particular at $\lambda = -1$) and
  **every** $m \in \mathbb{R}$.
- `Papers.arxiv_2205_10010.eq32_repaired_finite`,
  `Papers.arxiv_2205_10010.eq32_repaired_infinite_one_div_nat`: sharp repaired finite partial-sum
  and convergent infinite-series formulations for Section 3.

## Source correspondence

- `main.tex`: Equation `(21)` (line 190), Theorem 3 (lines
  290--295), and Section 3 Equation `(32)` / concluding display (lines 312--322).
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset Filter
open scoped Topology
open PaperLib

section EquationTwentyOneTypo

/-- At $\lambda = 2, r = 1, z = 1 / 2$ (strictly inside the $|z| < 1$ disk of convergence), the
true derivative of $-\frac{\log_\lambda(1 - z)}{(1 - z)^r}$ is $\frac{5}{2}$ (matching Equation
`(20)` with factor $1 - \frac{\lambda}{r} = -1$), whereas the misprinted formula in Equation
`(21)` (line 190 of `main.tex`, with $1 - \frac{r}{\lambda} = \frac{1}{2}$) evaluates to
$\frac{19}{4} \ne \frac{5}{2}$. -/
theorem derivative_degHyperHarmonicSeries_eq21_false :
    |(1 / 2 : ℝ)| < 1 ∧
      iteratedDeriv 1 (fun w : ℝ ↦ -degenerateLog 2 (1 - w) / (1 - w) ^ 1) (1 / 2) = 5 / 2 ∧
      ((1 : ℝ) / (1 - (1 / 2 : ℝ)) ^ (1 + 1)) *
          (1 / (1 : ℝ) - degenerateLog 2 (1 - (1 / 2 : ℝ)) * (1 - (1 : ℝ) / 2)) = 19 / 4 ∧
      iteratedDeriv 1 (fun w : ℝ ↦ -degenerateLog 2 (1 - w) / (1 - w) ^ 1) (1 / 2) ≠
        ((1 : ℝ) / (1 - (1 / 2 : ℝ)) ^ (1 + 1)) *
          (1 / (1 : ℝ) - degenerateLog 2 (1 - (1 / 2 : ℝ)) * (1 - (1 : ℝ) / 2)) := by
  have hd := hasDerivAt_neg_degenerateLog_div_pow_of_pos (2 : ℝ) (by decide : 1 ≤ 1)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hlog : degenerateLog 2 (1 - (1 / 2 : ℝ)) = -3 / 8 := by
    rw [degenerateLog_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hd_val :
      iteratedDeriv 1 (fun w : ℝ ↦ -degenerateLog 2 (1 - w) / (1 - w) ^ 1) (1 / 2) = 5 / 2 := by
    rw [iteratedDeriv_one, hd.deriv, hlog]
    norm_num
  have hrhs_val :
      ((1 : ℝ) / (1 - (1 / 2 : ℝ)) ^ (1 + 1)) *
        (1 / (1 : ℝ) - degenerateLog 2 (1 - (1 / 2 : ℝ)) * (1 - (1 : ℝ) / 2)) = 19 / 4 := by
    rw [hlog]
    norm_num
  refine ⟨by norm_num, hd_val, hrhs_val, ?_⟩
  rw [hd_val, hrhs_val]
  norm_num

end EquationTwentyOneTypo

section TheoremThreeCounterexample

/-- At $\lambda = 1, k = 1, n = 1$ ($\lambda \ne 0$, $k, n \in \mathbb{N}_+$), the denominator
$\binom{\lambda - 1}{k} = \binom{0}{1} = 0$ vanishes while $H_{1, 1}^{(2)} = 1 \ne 0$, so the
unguarded divided formula in Theorem 3 of `main.tex` (lines 290--295) does not hold without the
nonvanishing hypothesis $\binom{\lambda - 1}{k} \ne 0$. -/
theorem thm3_divided_false_at_one :
    Ring.choose ((1 : ℝ) - 1) 1 = 0 ∧
      degHyperHarmonic (1 : ℝ) 1 (1 + 1) = 1 ∧
      degHyperHarmonic (1 : ℝ) 1 (1 + 1) ≠
        ((-1 : ℝ) ^ 1 / Ring.choose ((1 : ℝ) - 1) 1) *
          ((1 + 1).choose 1 : ℝ) * (degHarmonic (1 : ℝ) (1 + 1) - degHarmonic (1 : ℝ) 1) := by
  have hch : Ring.choose ((1 : ℝ) - 1) 1 = 0 := by
    rw [sub_self, Ring.choose_zero_succ]
  have hval : degHyperHarmonic (1 : ℝ) 1 (1 + 1) = 1 := by
    rw [degHyperHarmonic_succ_right, Finset.Icc_self, Finset.sum_singleton,
      degHyperHarmonic_one_right, degHarmonic_one_right]
  refine ⟨hch, hval, ?_⟩
  rw [hch, hval, div_zero, zero_mul, zero_mul]
  norm_num

/-- Sharp repaired polynomial-cleared form of Theorem 3, valid unconditionally for every
$\lambda \in A$ and $k, n \in \mathbb{N}$. -/
theorem thm3_repaired_cleared {A : Type*} [CommRing A] [Algebra ℚ A] [BinomialRing A]
    (lam : A) (k n : ℕ) :
    (-1 : A) ^ k * Ring.choose (lam - 1) k * degHyperHarmonic lam n (k + 1) =
      ((n + k).choose n : A) * (degHarmonic lam (n + k) - degHarmonic lam k) :=
  choose_mul_degHyperHarmonic_eq_choose_mul_sub lam k n

/-- Sharp repaired divided form of Theorem 3 over a characteristic-$0$ field $F$, guarded by
`Ring.choose (lam - 1) k ≠ 0`. -/
theorem thm3_repaired_guarded {F : Type*} [Field F] [CharZero F]
    {lam : F} {k : ℕ} (hk : Ring.choose (lam - 1) k ≠ 0) (n : ℕ) :
    degHyperHarmonic lam n (k + 1) =
      ((-1 : F) ^ k / Ring.choose (lam - 1) k) *
        ((n + k).choose n : F) * (degHarmonic lam (n + k) - degHarmonic lam k) :=
  degHyperHarmonic_eq_inv_choose_mul_choose_mul_sub hk n

end TheoremThreeCounterexample

section SectionThreeCounterexamples

/-- At $\lambda = 1 / 2$ and $m = 1$ (where every series in Equation `(32)` converges), the third
inner sum printed in line 314 of `main.tex` with denominator $(k + 2)^{m + 1}$ evaluates to
$\frac{1}{18}$, whereas the intended $(k + 2)^m$ sum evaluates to $\frac{1}{6} \ne \frac{1}{18}$
(and $H_{3, 1/2}^{(0)} = \frac{1}{8} \ne 0$). -/
theorem eq32_line314_exponent_typo_false :
    (∑' k : ℕ, degenerateDescFactorial (1 / 2 : ℝ) 1 (k + 2) / ((k : ℝ) + 3) ^ (1 + 1 : ℝ)) =
        1 / 18 ∧
      (∑' k : ℕ, degenerateDescFactorial (1 / 2 : ℝ) 1 (k + 2) / ((k : ℝ) + 3) ^ (1 : ℝ)) =
        1 / 6 ∧
      (∑' k : ℕ, degenerateDescFactorial (1 / 2 : ℝ) 1 (k + 2) / ((k : ℝ) + 3) ^ (1 + 1 : ℝ)) ≠
        (∑' k : ℕ, degenerateDescFactorial (1 / 2 : ℝ) 1 (k + 2) / ((k : ℝ) + 3) ^ (1 : ℝ)) := by
  have hzero : ∀ k : ℕ, k ≠ 0 → degenerateDescFactorial (1 / 2 : ℝ) 1 (k + 2) = 0 := by
    intro k hk
    have hhalf : (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / (2 : ℕ)) := by simp
    rw [hhalf]
    exact degenerateDescFactorial_one_div_nat_eq_zero (N := 2) (by decide) (by omega)
  have h2 : degenerateDescFactorial (1 / 2 : ℝ) 1 2 = 1 / 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_one]
    norm_num
  have hprinted :
      (∑' k : ℕ, degenerateDescFactorial (1 / 2 : ℝ) 1 (k + 2) / ((k : ℝ) + 3) ^ (1 + 1 : ℝ)) =
        1 / 18 := by
    rw [tsum_eq_single 0]
    · simp only [zero_add, Nat.cast_zero]
      rw [h2, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    · intro k hk
      rw [hzero k hk, zero_div]
  have hintended :
      (∑' k : ℕ, degenerateDescFactorial (1 / 2 : ℝ) 1 (k + 2) / ((k : ℝ) + 3) ^ (1 : ℝ)) =
        1 / 6 := by
    rw [tsum_eq_single 0]
    · simp only [zero_add, Nat.cast_zero, Real.rpow_one]
      rw [h2]
      norm_num
    · intro k hk
      rw [hzero k hk, zero_div]
  refine ⟨hprinted, hintended, ?_⟩
  rw [hprinted, hintended]
  norm_num

/-- Explicit counterexample at $\lambda = 1, r = 2$: $H_{n, 1}^{(1)} = 1$ for every $n \ge 1$, so
$\sum_{n=0}^{\infty} H_{n+1, 1}^{(1)}$ in Section 3 (line 321 of `main.tex`) diverges. -/
theorem not_summable_degHyperHarmonic_at_one_one :
    (∀ n : ℕ, 1 ≤ n → degHyperHarmonic (1 : ℝ) n 1 = 1) ∧
      ¬ Summable (fun n : ℕ ↦ degHyperHarmonic (1 : ℝ) (n + 1) 1) := by
  have hconst : ∀ n : ℕ, 1 ≤ n → degHyperHarmonic (1 : ℝ) n 1 = 1 := by
    intro n hn
    rw [degHyperHarmonic_one_right]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, degHarmonic_succ, ih,
        coeff_compDegLog_succ_eq_descPochhammer]
      simp only [sub_self, eq_ratCast]
      have hz : (descPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 := by
        rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      rw [hz, mul_zero, mul_zero, add_zero]
  refine ⟨hconst, ?_⟩
  intro hsum
  have ht := hsum.tendsto_atTop_zero
  have heq : (fun n : ℕ ↦ degHyperHarmonic (1 : ℝ) (n + 1) 1) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n; exact hconst (n + 1) (Nat.succ_pos n)
  rw [heq] at ht
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at h01

private lemma prod_one_sub_div_eq_one_sub_mul_degHarmonic (lam : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, (1 - lam / (j : ℝ)) = 1 - lam * degHarmonic lam n := by
  have hprod : ∏ j ∈ Finset.Icc 1 n, (1 - lam / (j : ℝ)) =
      (-1 : ℝ) ^ n * ((1 / (n.factorial : ℝ)) * (descPochhammer ℝ n).eval (lam - 1)) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), ih, descPochhammer_succ_right,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
        Nat.factorial_succ, pow_succ]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast
      field_simp [hm1, hmf]
      ring
  have h := mul_degHarmonic_eq_one_sub lam n
  simp only [eq_ratCast] at h
  push_cast at h
  linarith

private lemma one_le_degHarmonic_of_neg {lam : ℝ} (hneg : lam < 0) (n : ℕ) :
    1 ≤ degHarmonic lam (n + 1) := by
  have hprod_ge : 1 + (-lam) ≤ ∏ j ∈ Finset.Icc 1 (n + 1), (1 - lam / (j : ℝ)) := by
    induction n with
    | zero =>
      rw [Finset.Icc_self, Finset.prod_singleton]
      norm_num
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos (m + 1))]
      have hfac : 1 ≤ 1 - lam / ((m + 1 + 1 : ℕ) : ℝ) := by
        have hpos_m : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
        have hdiv : 0 ≤ (-lam) / ((m + 1 + 1 : ℕ) : ℝ) := div_nonneg (by linarith) hpos_m.le
        linarith [show 1 - lam / ((m + 1 + 1 : ℕ) : ℝ) =
          1 + (-lam) / ((m + 1 + 1 : ℕ) : ℝ) by ring]
      calc
        1 + (-lam) ≤ ∏ j ∈ Finset.Icc 1 (m + 1), (1 - lam / (j : ℝ)) := ih
        _ = (∏ j ∈ Finset.Icc 1 (m + 1), (1 - lam / (j : ℝ))) * 1 := (mul_one _).symm
        _ ≤ (∏ j ∈ Finset.Icc 1 (m + 1), (1 - lam / (j : ℝ))) *
              (1 - lam / ((m + 1 + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hfac (by linarith)
  rw [prod_one_sub_div_eq_one_sub_mul_degHarmonic] at hprod_ge
  have hmul : (-lam) ≤ (-lam) * degHarmonic lam (n + 1) := by linarith
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hmul) (by linarith)

private lemma tail_prod_one_sub_div_bound {lam : ℝ} (hpos : 0 < lam) {N : ℕ} (hN : lam < (N : ℝ))
    (n : ℕ) (hn : N ≤ n + 1) :
    |∏ j ∈ Finset.Icc 1 (n + 1), (1 - lam / (j : ℝ))| ≤
      (|∏ j ∈ Finset.Icc 1 N, (1 - lam / (j : ℝ))| * (1 + lam * (harmonic N : ℝ))) *
        (1 + lam * (harmonic (n + 1) : ℝ))⁻¹ := by
  have hhar_N_nonneg : (0 : ℝ) ≤ (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsplit : Finset.Icc 1 (n + 1) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (n + 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (n + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj, abs_mul]
  have htail_mem : ∀ j ∈ Finset.Icc (N + 1) (n + 1),
      0 ≤ lam / (j : ℝ) ∧ lam / (j : ℝ) ≤ 1 := fun j hj ↦ by
    have hjN : N + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : lam ≤ (j : ℝ) := hN.le.trans (by exact_mod_cast (Nat.le_of_succ_le hjN))
    exact ⟨by positivity, (div_le_one (by linarith)).mpr hjr⟩
  have htail_nn : 0 ≤ ∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ)) :=
    Finset.prod_nonneg fun j hj ↦ by linarith [(htail_mem j hj).2]
  rw [abs_of_nonneg htail_nn]
  have hmul_one :
      (∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ))) *
        (∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 + lam / (j : ℝ))) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hj0 := (htail_mem j hj).1; have hj1 := (htail_mem j hj).2; nlinarith
    · have hsq : (1 - lam / (j : ℝ)) * (1 + lam / (j : ℝ)) =
          1 - (lam / (j : ℝ)) ^ 2 := by ring
      rw [hsq]; linarith [sq_nonneg (lam / (j : ℝ))]
  have hbern : 1 + ∑ j ∈ Finset.Icc (N + 1) (n + 1), lam / (j : ℝ) ≤
      ∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 + lam / (j : ℝ)) := by
    classical
    refine Finset.induction_on (Finset.Icc (N + 1) (n + 1)) (by simp) ?_ htail_mem
    intro a s ha ih hs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ lam / (a : ℝ) := (hs a (Finset.mem_insert_self a s)).1
    have ih' := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    have hs0 : 0 ≤ ∑ i ∈ s, lam / (i : ℝ) :=
      Finset.sum_nonneg fun i hi ↦ (hs i (Finset.mem_insert_of_mem hi)).1
    calc
      1 + (lam / (a : ℝ) + ∑ i ∈ s, lam / (i : ℝ))
          ≤ (1 + lam / (a : ℝ)) * (1 + ∑ i ∈ s, lam / (i : ℝ)) := by nlinarith
      _ ≤ (1 + lam / (a : ℝ)) * ∏ i ∈ s, (1 + lam / (i : ℝ)) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
  have hhar_diff : ∑ j ∈ Finset.Icc (N + 1) (n + 1), lam / (j : ℝ) =
      lam * ((harmonic (n + 1) : ℝ) - (harmonic N : ℝ)) := by
    have h1 : (harmonic (n + 1) : ℝ) = ∑ j ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (j : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [one_div]
    have h2 : (harmonic N : ℝ) = ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [one_div]
    rw [h1, h2, hsplit, Finset.sum_union hdisj, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hhar_diff] at hbern
  have hhar_n_ge : (harmonic N : ℝ) ≤ (harmonic (n + 1) : ℝ) := by
    have hsub_sum : ∑ j ∈ Finset.Icc (N + 1) (n + 1), lam / (j : ℝ) ≥ 0 :=
      Finset.sum_nonneg fun j hj ↦ (htail_mem j hj).1
    rw [hhar_diff] at hsub_sum
    nlinarith
  have hhar_n_nonneg : (0 : ℝ) ≤ (harmonic (n + 1) : ℝ) := hhar_N_nonneg.trans hhar_n_ge
  have hden_n_pos : 0 < 1 + lam * (harmonic (n + 1) : ℝ) := by positivity
  have hdenN_pos : 0 < 1 + lam * (harmonic N : ℝ) := by positivity
  have hratio_le : (1 + lam * (harmonic (n + 1) : ℝ)) / (1 + lam * (harmonic N : ℝ)) ≤
      1 + lam * ((harmonic (n + 1) : ℝ) - (harmonic N : ℝ)) := by
    rw [div_le_iff₀ hdenN_pos]
    have hprod_ge0 : 0 ≤ (lam * ((harmonic (n + 1) : ℝ) - (harmonic N : ℝ))) *
        (lam * (harmonic N : ℝ)) := mul_nonneg (by nlinarith) (by positivity)
    nlinarith
  have htail_le : ∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ)) ≤
      (1 + lam * (harmonic N : ℝ)) * (1 + lam * (harmonic (n + 1) : ℝ))⁻¹ := by
    have hp1 : (∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ))) *
        ((1 + lam * (harmonic (n + 1) : ℝ)) / (1 + lam * (harmonic N : ℝ))) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hratio_le.trans hbern) htail_nn).trans hmul_one
    have hp2 : (∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ))) *
        (1 + lam * (harmonic (n + 1) : ℝ)) ≤ 1 + lam * (harmonic N : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hp1 hdenN_pos.le
      have hrew : (∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ))) *
          ((1 + lam * (harmonic (n + 1) : ℝ)) / (1 + lam * (harmonic N : ℝ))) *
          (1 + lam * (harmonic N : ℝ)) =
        (∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ))) *
          (1 + lam * (harmonic (n + 1) : ℝ)) := by
        rw [mul_assoc, div_mul_cancel₀ _ hdenN_pos.ne']
      rw [hrew, one_mul] at h
      exact h
    exact (le_mul_inv_iff₀ hden_n_pos).mpr hp2
  calc
    |∏ j ∈ Finset.Icc 1 N, (1 - lam / (j : ℝ))| *
        ∏ j ∈ Finset.Icc (N + 1) (n + 1), (1 - lam / (j : ℝ))
        ≤ |∏ j ∈ Finset.Icc 1 N, (1 - lam / (j : ℝ))| *
            ((1 + lam * (harmonic N : ℝ)) * (1 + lam * (harmonic (n + 1) : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left htail_le (abs_nonneg _)
    _ = _ := by ring

private lemma tendsto_abs_prod_one_sub_div_zero {lam : ℝ} (hpos : 0 < lam) :
    Tendsto (fun n : ℕ ↦ |∏ j ∈ Finset.Icc 1 (n + 1), (1 - lam / (j : ℝ))|) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt lam
  let C : ℝ := |∏ j ∈ Finset.Icc 1 N, (1 - lam / (j : ℝ))| * (1 + lam * (harmonic N : ℝ))
  have hupper_zero : Tendsto (fun n : ℕ ↦ C * (1 + lam * (harmonic (n + 1) : ℝ))⁻¹)
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (((n + 1 : ℕ) : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
          tendsto_const_nhds)
    have hhar : Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ ↦ by
        simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic (n + 1)) hlog
    have hden : Tendsto (fun n : ℕ ↦ 1 + lam * (harmonic (n + 1) : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop hpos hhar)
    have hinv : Tendsto (fun n : ℕ ↦ (1 + lam * (harmonic (n + 1) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    ((Filter.eventually_ge_atTop N).mono fun n hn ↦
      tail_prod_one_sub_div_bound hpos hN n (by omega))

private lemma not_tendsto_degHarmonic_zero (lam : ℝ) :
    ¬ Tendsto (fun n : ℕ ↦ degHarmonic lam (n + 1)) atTop (𝓝 0) := by
  intro ht
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hlim_ge : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto ht (Filter.Eventually.of_forall (one_le_degHarmonic_of_neg hneg))
    norm_num at hlim_ge
  · have hge : ∀ n : ℕ, (1 : ℝ) ≤ degHarmonic (0 : ℝ) (n + 1) := by
      intro n
      rw [degHarmonic_zero_left, eq_ratCast]
      have h1 : (1 : ℚ) ≤ harmonic (n + 1) := by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [harmonic_succ]
          exact ih.trans (le_add_of_nonneg_right (by positivity))
      exact_mod_cast h1
    have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall hge)
    norm_num at hlim_ge
  · have hprod_lim :
        Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.Icc 1 (n + 1), (1 - lam / (j : ℝ))) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul lam)
      rw [mul_zero, sub_zero] at h1
      exact h1.congr fun n ↦ (prod_one_sub_div_eq_one_sub_mul_degHarmonic lam (n + 1)).symm
    have habs_one :
        Tendsto (fun n : ℕ ↦ |∏ j ∈ Finset.Icc 1 (n + 1), (1 - lam / (j : ℝ))|)
          atTop (𝓝 |(1 : ℝ)|) := hprod_lim.abs
    rw [abs_one] at habs_one
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique (tendsto_abs_prod_one_sub_div_zero hpos) habs_one
    norm_num at h01

/-- Complete non-convergence theorem for $r \ge 2$: for **every** $\lambda \in \mathbb{R}$ and
**every** $r \ge 2$, the RHS series $\sum_{n=0}^{\infty} H_{n+1, \lambda}^{(r - 1)}$ in Section 3
of `arXiv:2205.10010` (line 321 of `main.tex`) is **not** summable. -/
theorem not_summable_degHyperHarmonic_of_two_le (lam : ℝ) {r : ℕ} (hr : 2 ≤ r) :
    ¬ Summable (fun n : ℕ ↦ degHyperHarmonic lam (n + 1) (r - 1)) := by
  intro hsum
  have ht_top : Tendsto (fun n : ℕ ↦ degHyperHarmonic lam (n + 1) (r - 1)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r - 1)
  rw [hm] at ht_top
  have hdescend : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ degHyperHarmonic lam (n + 1) (k + 1)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ ↦ degHyperHarmonic lam (n + 1) 1) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      apply ih
      have hk_succ : Tendsto (fun n : ℕ ↦ degHyperHarmonic lam (n + 2) (k + 2)) atTop (𝓝 0) :=
        hk.comp (tendsto_add_atTop_nat 1)
      have hdiff := hk_succ.sub hk
      rw [sub_zero] at hdiff
      have hstep : ∀ n : ℕ,
          degHyperHarmonic lam (n + 2) (k + 2) - degHyperHarmonic lam (n + 1) (k + 2) =
            degHyperHarmonic lam (n + 2) (k + 1) := fun n ↦ by
        have h := degHyperHarmonic_succ_succ lam (n + 1) (k + 1)
        linarith
      simp_rw [hstep] at hdiff
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hdiff
  have ht1 := hdescend m ht_top
  simp_rw [degHyperHarmonic_one_right] at ht1
  exact not_tendsto_degHarmonic_zero lam ht1

/-- At $\lambda = 0$ and $r = 1$, $\sum_{n=0}^{\infty} H_{n+1, 0}^{(0)} =
\sum_{n=0}^{\infty} \frac{1}{n + 1}$ diverges (classical harmonic series). -/
theorem not_summable_degHyperHarmonic_zero_at_zero :
    ¬ Summable (fun n : ℕ ↦ degHyperHarmonic (0 : ℝ) (n + 1) 0) := by
  intro hsum
  have h1 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    refine hsum.congr fun n ↦ ?_
    rw [degHyperHarmonic_zero_left_eq_hyperHarmonic, Harmonic.hyperharmonic_zero_left]
    simp
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ)) 1).mp h1)

/-- General divergence theorem for $\zeta_\lambda(m)$: for **every** $\lambda \ne 0$ outside
$\{1 / N : N \in \mathbb{N}_+\}$, the degenerate zeta series
$\sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{(n + 1)^m}$ diverges for **every** $m \in \mathbb{R}$
(in particular for every $m > 1$). -/
theorem not_summable_degZeta_of_ne_zero_ne_one_div {lam : ℝ} (hlam : lam ≠ 0)
    (hne : ∀ N : ℕ, 1 ≤ N → lam ≠ (N : ℝ)⁻¹) (m : ℝ) :
    ¬ Summable (fun n : ℕ ↦ degenerateDescFactorial lam 1 n / ((n : ℝ) + 1) ^ m) := by
  have hfac_ne : ∀ n : ℕ, degenerateDescFactorial lam 1 n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [degenerateDescFactorial_succ]
      refine mul_ne_zero ih ?_
      rcases k with _ | j
      · simp
      · intro h0
        have hlam_eq : lam = ((j + 1 : ℕ) : ℝ)⁻¹ := by
          have hj_pos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 : ((j + 1 : ℕ) : ℝ) * lam = 1 := by linarith
          field_simp [hj_pos]
          linarith
        exact hne (j + 1) (Nat.succ_pos j) hlam_eq
  let a : ℕ → ℝ := fun n ↦ |degenerateDescFactorial lam 1 n / ((n : ℝ) + 1) ^ m|
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    dsimp [a]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) m)]
    exact div_pos (abs_pos.mpr (hfac_ne n)) (Real.rpow_pos_of_pos (by positivity) m)
  have hratio_lim :
      Tendsto (fun n : ℕ ↦ |1 - (n : ℝ) * lam| * (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ m)
        atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ |1 - (n : ℝ) * lam|) atTop atTop := by
      have hsub_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * |lam| - 1) atTop atTop :=
        (Filter.Tendsto.atTop_mul_const (abs_pos.mpr hlam) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      refine tendsto_atTop_mono (fun n ↦ ?_) hsub_atTop
      have h1 : |(n : ℝ) * lam| - |(-1 : ℝ)| ≤ |(n : ℝ) * lam + (-1 : ℝ)| :=
        abs_sub_abs_le_abs_add _ _
      rw [abs_neg, abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
        show (n : ℝ) * lam + (-1 : ℝ) = -(1 - (n : ℝ) * lam) by ring, abs_neg] at h1
      exact h1
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - ((n : ℝ) + 2)⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop 0] with n _
        have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
        field_simp [h2]; ring
      refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hrpow : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ m) atTop (𝓝 1) := by
      simpa only [Real.one_rpow] using hbase.rpow_const (Or.inl one_ne_zero)
    exact Filter.Tendsto.atTop_mul_pos zero_lt_one hlin hrpow
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hratio_lim.eventually_ge_atTop 1)
  have ha_mono : ∀ k : ℕ, a N₀ ≤ a (N₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      have hrat := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      have ha_rel : a (N₀ + k + 1) =
          a (N₀ + k) * |1 - ((N₀ + k : ℕ) : ℝ) * lam| *
            ((((N₀ + k : ℕ) : ℝ) + 1) / (((N₀ + k : ℕ) : ℝ) + 2)) ^ m := by
        dsimp [a]
        have h1 : (((N₀ + k : ℕ) : ℝ) + 1) ^ m ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) m).ne'
        have h2 : (((N₀ + k + 1 : ℕ) : ℝ) + 1) = (((N₀ + k : ℕ) : ℝ) + 2) := by
          push_cast; ring
        have h3 : (((N₀ + k : ℕ) : ℝ) + 2) ^ m ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) m).ne'
        rw [degenerateDescFactorial_succ, h2, abs_div, abs_div, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (by positivity) m),
          abs_of_pos (Real.rpow_pos_of_pos (by positivity) m),
          Real.div_rpow (by positivity) (by positivity)]
        field_simp [h1, h3]
      rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, ha_rel, mul_assoc]
      exact le_mul_of_one_le_right (ha_pos (N₀ + k)).le hrat
  intro hsum
  have ht0 : Tendsto (fun k : ℕ ↦ a (N₀ + k)) atTop (𝓝 0) := by
    have hshift : (fun k : ℕ ↦ a (N₀ + k)) = fun k : ℕ ↦ a (k + N₀) := by
      ext k; rw [Nat.add_comm]
    rw [hshift]
    exact hsum.abs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat N₀)
  have hle0 : a N₀ ≤ 0 := ge_of_tendsto ht0 (Filter.Eventually.of_forall ha_mono)
  exact not_lt_of_ge hle0 (ha_pos N₀)

/-- At $\lambda = -1 \ne 0$, $(1)_{n, -1} = n!$, so the degenerate zeta series
$\sum_{n=0}^{\infty} \frac{(1)_{n, -1}}{(n + 1)^m}$ diverges for **every** $m \in \mathbb{R}$
(in particular for every $m > 1$). -/
theorem not_summable_degZeta_at_neg_one (m : ℝ) :
    (∀ n : ℕ, degenerateDescFactorial (-1 : ℝ) 1 n = (n.factorial : ℝ)) ∧
      ¬ Summable (fun n : ℕ ↦ degenerateDescFactorial (-1 : ℝ) 1 n / ((n : ℝ) + 1) ^ m) := by
  have hfac : ∀ n : ℕ, degenerateDescFactorial (-1 : ℝ) 1 n = (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ]
      push_cast; ring
  refine ⟨hfac, not_summable_degZeta_of_ne_zero_ne_one_div (by norm_num) (fun N hN ↦ ?_) m⟩
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
  linarith

/-- Sharp repaired finite partial-sum form of Equation `(32)` in Section 3, valid unconditionally
for all $M \in \mathbb{N}$, $\lambda, s \in \mathbb{C}$, and $r \ge 1$. -/
theorem eq32_repaired_finite (lam s : ℂ) {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M,
        (degHyperHarmonic lam n r / (n : ℂ) ^ s * degenerateDescFactorial lam 1 (n - 1) +
          degHyperHarmonic lam n (r - 1) *
            ∑ l ∈ Finset.Icc 1 (n - 1), degenerateDescFactorial lam 1 (l - 1) / (l : ℂ) ^ s)) =
      (∑ n ∈ Finset.Icc 1 M, degenerateDescFactorial lam 1 (n - 1) / (n : ℂ) ^ s) *
        ∑ n ∈ Finset.Icc 1 M, degHyperHarmonic lam n (r - 1) :=
  sum_Icc_degHyperHarmonic_div_pow_add lam s hr M

/-- Sharp repaired infinite-series form of Equation `(32)` in Section 3 when $r = 1$ and
$\lambda = 1 / N$ ($N \ge 1$), where both infinite series converge unconditionally and satisfy the
claimed identity for all $s \in \mathbb{C}$ (in particular for $\mathrm{Re}(s) > 1$). -/
theorem eq32_repaired_infinite_one_div_nat {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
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
        degZeta ((N : ℂ)⁻¹) s * ∑' n : ℕ, degHyperHarmonic ((N : ℂ)⁻¹) (n + 1) 0 :=
  tsum_degHyperHarmonic_one_div_pow_add_eq_degZeta hN s

end SectionThreeCounterexamples

end Papers.arxiv_2205_10010

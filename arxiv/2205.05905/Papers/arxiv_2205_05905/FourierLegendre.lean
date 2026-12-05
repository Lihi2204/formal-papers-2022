module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2205_05905.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.LegendreMoment
import Mathlib.Analysis.PSeries
import Papers.arxiv_2205_05905.ComplexGammaBinomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fourier–Legendre Proof of the Odd-Harmonic Knuth Sum (`arXiv:2205.05905v1`, Section 4)

Formalizes Section 4 ("A Fourier–Legendre-based approach") and Theorem 1
(Equation `\eqref{oddKnuth}`) of Arjun K. Rathie and John M. Campbell, *Generalizations and
variants of Knuth's old sum* (`arXiv:2205.05905v1`), under standard Lean axioms.

Following the paper's proof, expanding the shifted Legendre polynomial $P_n(2x - 1)$ via its
binomial representation $\sum_{k=0}^n \binom{n}{k}^2 (x - 1)^{n - k} x^k$ and integrating
term-by-term against $x^{-1/2}$ over $[0, 1]$ first evaluates the binomial sum
$\sum_{k=0}^n (-1/4)^k \binom{n}{k}\binom{2k}{k} = 4^{-n}\binom{2n}{n}$. Applying the same
term-by-term Beta–digamma integration to $\int_0^1 x^{-1/2}(\log x)\,P_n(2x - 1)\,dx$ then yields
the odd-harmonic Knuth identity
$$\sum_{k=0}^{n} \left(-\frac{1}{4}\right)^{k} \binom{n}{k} \binom{2k}{k} O_k
  = -\left(\frac{1}{4}\right)^{n} \binom{2n}{n} O_n.$$

## Main declarations

* `Papers.arxiv_2205_05905.summable_catalan_companion_series`,
  `Papers.arxiv_2205_05905.fourFthree_catalan_companion_eq_tsum`: convergence and
  ${}_4F_3(\frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}; 1, \frac{3}{2}, \frac{3}{2}; 1)$
  hypergeometric representation of $\sum_{n=0}^\infty \binom{2n}{n}^2 / (2^{4n}(2n+1)^2)$
  (`main.tex`, lines 396–400).
* `Papers.arxiv_2205_05905.legendre_inv_sqrt_binomial_eval`: exact rational evaluation
  `∑ k ≤ n, (-1 / 4)^k * C(n, k) * C(2k, k) = (1 / 4)^n * C(2n, n)`.
* `Papers.arxiv_2205_05905.theorem1_oddKnuthSum`: Theorem 1 / Equation `\eqref{oddKnuth}` in
  `ℚ` using `oddHarmonicNum`.
* `Papers.arxiv_2205_05905.theorem1_oddKnuthSum_real`: real counterpart using
  `Harmonic.oddHarmonic _ 1`.
* `Papers.arxiv_2205_05905.theorem1_oddKnuthSum_zero`,
  `Papers.arxiv_2205_05905.theorem1_oddKnuthSum_one`,
  `Papers.arxiv_2205_05905.theorem1_oddKnuthSum_two`: concrete rational evaluations at
  `n = 0, 1, 2`.

## Source correspondence

* `main.tex`:
  - Section 4 (`\label{sectionFL}`, lines 396–400):
    `Papers.arxiv_2205_05905.summable_catalan_companion_series`,
    `Papers.arxiv_2205_05905.fourFthree_catalan_companion_eq_tsum`.
  - Section 4 (`\eqref{FLlnsqrt}` and `\eqref{momentLegendre}`, lines 403–418):
    `Real.integral_log_div_sqrt_mul_legendre_two_mul_sub_one`,
    `Real.integral_rpow_mul_legendre_two_mul_sub_one`
    (`PaperLib.Analysis.SpecialFunctions.LegendreMoment`), and
    `Papers.arxiv_2205_05905.legendre_inv_sqrt_binomial_eval`.
  - Theorem 1 & Equation `\eqref{oddKnuth}` (lines 132–135, 419–426):
    `Papers.arxiv_2205_05905.theorem1_oddKnuthSum`,
    `Papers.arxiv_2205_05905.theorem1_oddKnuthSum_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05905

open Harmonic Hypergeometric MeasureTheory Polynomial
open scoped Nat

section Helpers

private lemma aeval_legendre_two_mul_sub_one_real (n : ℕ) (x : ℝ) :
    Polynomial.aeval (2 * x - 1) (PaperLib.Polynomial.legendre n) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2 * x ^ k * (1 - x) ^ (n - k) := by
  rw [Polynomial.aeval_legendre_two_mul_sub_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show x - 1 = -(1 - x) by ring, neg_pow]
  ring

private lemma neg_one_pow_sub_eq {k n : ℕ} (hkn : k ≤ n) :
    (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
  rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul, neg_one_sq, one_pow,
    mul_one]

private lemma choose_sq_mul_beta_one_half {k n : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) ^ 2 * ProbabilityTheory.beta (k + 1 / 2) ((n - k : ℕ) + 1) =
      (2 / (2 * (n : ℝ) + 1)) * ((4 : ℝ) ^ n / ((2 * n).choose n : ℝ)) *
        ((n.choose k : ℝ) * ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k) := by
  rw [ProbabilityTheory.beta]
  have hsum : (k : ℝ) + 1 / 2 + (((n - k : ℕ) : ℝ) + 1) = ((n : ℝ) + 1 / 2) + 1 := by
    rw [Nat.cast_sub hkn]
    ring
  rw [hsum, Real.Gamma_add_one (by positivity : (n : ℝ) + 1 / 2 ≠ 0),
    Real.Gamma_nat_add_half_eq_factorial k, Real.Gamma_nat_add_half_eq_factorial n,
    Real.Gamma_nat_eq_factorial (n - k)]
  have h2k : ((2 * k).choose k : ℝ) * (k ! : ℝ) * (k ! : ℝ) = ((2 * k)! : ℝ) := by
    exact_mod_cast (by
      simpa [show 2 * k - k = k by omega] using
        Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega))
  have h2n : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
    exact_mod_cast (by
      simpa [show 2 * n - n = n by omega] using
        Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega))
  have hnk : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hcn : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← h2k, ← h2n, ← hnk]
  field_simp [hsqrt, h4k, h4n, hk_ne, hn_ne, hnk_ne, h2n1, hcn]

private lemma digamma_nat_add_one_half_eq (m : ℕ) :
    Real.digamma ((m : ℝ) + 1 / 2) = Real.digamma (1 / 2) + 2 * (oddHarmonicNum m : ℝ) := by
  have hreg : ∀ j : ℕ, (1 / 2 : ℝ) ≠ -(j : ℝ) := fun j h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hrec := Real.digamma_apply_add_nat hreg m
  have hsum : ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) + j)⁻¹ = 2 * (oddHarmonicNum m : ℝ) := by
    rw [oddHarmonicNum_def]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hj]
    ring
  rw [add_comm (1 / 2 : ℝ) (m : ℝ), hsum] at hrec
  exact hrec

private lemma digamma_add_one_half_sub_digamma_add_three_halves (k n : ℕ) :
    Real.digamma ((k : ℝ) + 1 / 2) - Real.digamma ((n : ℝ) + 3 / 2) =
      2 * (oddHarmonicNum k : ℝ) - 2 * (oddHarmonicNum n : ℝ) - 2 / (2 * (n : ℝ) + 1) := by
  have hreg : ∀ m : ℕ, (n : ℝ) + 1 / 2 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hrec := Real.digamma_apply_add_one hreg
  rw [show (n : ℝ) + 1 / 2 + 1 = (n : ℝ) + 3 / 2 by ring] at hrec
  rw [hrec, digamma_nat_add_one_half_eq k, digamma_nat_add_one_half_eq n]
  have h2n : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h2n]
  ring

end Helpers

/-- Absolute convergence of the Catalan-companion binomial series
`∑_{n=0}^∞ C(2n, n)^2 / (2^(4n) * (2n + 1)^2)` (`main.tex`, lines 396–400). -/
theorem summable_catalan_companion_series :
    Summable (fun n : ℕ ↦
      ((2 * n).choose n : ℝ) ^ 2 / ((2 : ℝ) ^ (4 * n) * (2 * (n : ℝ) + 1) ^ 2)) := by
  have hdom : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  have hch_nat : (2 * n).choose n ≤ 2 ^ (2 * n) := by
    rw [← Nat.sum_range_choose (2 * n)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hch : ((2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast hch_nat
  have hsq : ((2 * n).choose n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * n) := by
    calc ((2 * n).choose n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 * n)) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (4 * n) := by rw [← pow_mul]; congr 1; omega
  have hden_le : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc ((2 * n).choose n : ℝ) ^ 2 / ((2 : ℝ) ^ (4 * n) * (2 * (n : ℝ) + 1) ^ 2)
      ≤ (2 : ℝ) ^ (4 * n) / ((2 : ℝ) ^ (4 * n) * (2 * (n : ℝ) + 1) ^ 2) := by gcongr
    _ = 1 / (2 * (n : ℝ) + 1) ^ 2 := by
        rw [div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ (4 * n) ≠ 0)]
    _ ≤ 1 / ((n : ℝ) + 1) ^ 2 := one_div_le_one_div_of_le (by positivity) hden_le

/-- Hypergeometric ${}_4F_3(1)$ representation of the Catalan-companion series (`main.tex`, lines
396–400):
`∑' n, C(2n, n)^2 / (2^(4n) * (2n + 1)^2) = ₄F₃(1/2, 1/2, 1/2, 1/2; 1, 3/2, 3/2; 1)`. -/
theorem fourFthree_catalan_companion_eq_tsum :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) ^ 2 / ((2 : ℝ) ^ (4 * n) * (2 * (n : ℝ) + 1) ^ 2)) =
      Hypergeometric.generalized ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] ![(1 : ℝ), 3 / 2, 3 / 2]
        (1 : ℝ) := by
  rw [Hypergeometric.generalized_def]
  refine tsum_congr fun n ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow,
    mul_one, ascPochhammer_eval_one]
  have hfac2n : ((2 * n)! : ℝ) =
      (2 : ℝ) ^ (2 * n) * (ascPochhammer ℝ n).eval (1 / 2) * (n ! : ℝ) := by
    simpa only [mul_zero, zero_add, ascPochhammer_eval_one] using
      ascPochhammer_two_mul_add_one (K := ℝ) n 0
  have hch_nat : (2 * n).choose n * n ! * n ! = (2 * n)! := by
    simpa [show 2 * n - n = n by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hch : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
    exact_mod_cast hch_nat
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2pow : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hhalf : (ascPochhammer ℝ n).eval (1 / 2) =
      ((2 * n).choose n : ℝ) * (n ! : ℝ) / (2 : ℝ) ^ (2 * n) := by
    rw [eq_div_iff h2pow]
    apply mul_right_cancel₀ hn_ne
    calc (ascPochhammer ℝ n).eval (1 / 2) * (2 : ℝ) ^ (2 * n) * (n ! : ℝ)
        = (2 : ℝ) ^ (2 * n) * (ascPochhammer ℝ n).eval (1 / 2) * (n ! : ℝ) := by ring
      _ = ((2 * n)! : ℝ) := hfac2n.symm
      _ = ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) := hch.symm
  have hthree_halves : (ascPochhammer ℝ n).eval (3 / 2) =
      (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2) := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left (R := ℝ) n (1 / 2)
    rw [ascPochhammer_succ_eval, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
    calc (ascPochhammer ℝ n).eval (3 / 2)
        = 2 * ((1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2)) := by ring
      _ = 2 * ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) := by rw [← h1]
      _ = (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2) := by ring
  have hhalf_ne : (ascPochhammer ℝ n).eval (1 / 2) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul
      (hfac2n ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))))
  rw [hthree_halves, show (2 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) by
    rw [← pow_add]; congr 1; omega]
  field_simp [hn_ne, h2n1, hhalf_ne, h2pow]
  rw [hhalf]
  field_simp [hn_ne, h2pow, h2n1]

/-- Inverse-square-root Legendre moment evaluation:
`∑ k ∈ Finset.range (n + 1), (-1 / 4 : ℚ) ^ k * C(n, k) * C(2k, k) = (1 / 4 : ℚ) ^ n * C(2n, n)`.
Proved by term-by-term Euler Beta integration of `x ^ (-1 / 2) * P_n(2x - 1)` over `[0, 1]`. -/
theorem legendre_inv_sqrt_binomial_eval (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 / 4 : ℚ) ^ k * (n.choose k : ℚ) * ((2 * k).choose k : ℚ) =
      (1 / 4 : ℚ) ^ n * ((2 * n).choose n : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  have hint_eq := Real.integral_inv_sqrt_mul_legendre_two_mul_sub_one n
  have h_ae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      x ^ (-1 / 2 : ℝ) * Polynomial.aeval (2 * x - 1) (PaperLib.Polynomial.legendre n) =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (x ^ ((k : ℝ) + 1 / 2 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)) := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [aeval_legendre_two_mul_sub_one_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : x ^ (-1 / 2 : ℝ) * x ^ k = x ^ ((k : ℝ) + 1 / 2 - 1) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_add hx.1]
      congr 1
      ring
    rw [add_sub_cancel_right, Real.rpow_natCast]
    calc x ^ (-1 / 2 : ℝ) * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2 * x ^ k * (1 - x) ^ (n - k))
        = ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            ((x ^ (-1 / 2 : ℝ) * x ^ k) * (1 - x) ^ (n - k)) := by ring
      _ = _ := by rw [hpow]
  have hterm_int : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun x : ℝ ↦
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (x ^ ((k : ℝ) + 1 / 2 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)))
        MeasureTheory.volume 0 1 := fun k _ ↦
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by positivity) (by positivity)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul _
  rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_finsetSum hterm_int]
    at hint_eq
  let C : ℝ := (2 * (-1 : ℝ) ^ n / (2 * n + 1)) * ((4 : ℝ) ^ n / ((2 * n).choose n : ℝ))
  have hterm_eq : ∀ k ∈ Finset.range (n + 1),
      ∫ x in (0 : ℝ)..1,
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (x ^ ((k : ℝ) + 1 / 2 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)) =
        C * ((-1 / 4 : ℝ) ^ k * (n.choose k : ℝ) * ((2 * k).choose k : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul,
      TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity),
      mul_assoc, choose_sq_mul_beta_one_half hkn, neg_one_pow_sub_eq hkn]
    have h4k : (-1 / 4 : ℝ) ^ k = (-1 : ℝ) ^ k / (4 : ℝ) ^ k := by
      rw [show (-1 / 4 : ℝ) = (-1 : ℝ) / 4 by ring, div_pow]
    dsimp only [C]
    rw [h4k]
    ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum] at hint_eq
  have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hcn : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hC_ne : C ≠ 0 := by dsimp only [C]; positivity
  have hdiv := congrArg (· / C) hint_eq
  rw [mul_div_cancel_left₀ _ hC_ne] at hdiv
  rw [hdiv]
  dsimp only [C]
  rw [one_div, inv_pow]
  field_simp [h2n, hpow, hcn, h4n]

/-- **Theorem 1 (Odd-Harmonic Knuth Sum, `arXiv:2205.05905v1`, Equation `\eqref{oddKnuth}`)**:
for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1 / 4 : ℚ)^k * C(n, k) * C(2k, k) * O_k` equals
`-((1 / 4 : ℚ)^n * C(2n, n) * O_n)`.
Proved by term-by-term Beta–digamma integration of `(log x / √x) * P_n(2x - 1)` over `[0, 1]`. -/
theorem theorem1_oddKnuthSum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 / 4 : ℚ) ^ k * (n.choose k : ℚ) * ((2 * k).choose k : ℚ) * oddHarmonicNum k =
      -((1 / 4 : ℚ) ^ n * ((2 * n).choose n : ℚ) * oddHarmonicNum n) := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  have hint_eq := Real.integral_log_div_sqrt_mul_legendre_two_mul_sub_one n
  have hpar : (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) / 2 = (oddHarmonicNum n : ℝ) := by
    have hq : oddHarmonicNum n = harmonic (2 * n) - harmonic n / 2 := oddHarmonicNum_eq_harmonic n
    have hr := congrArg ((↑) : ℚ → ℝ) hq
    push_cast at hr
    exact hr.symm
  have hrhs_eq :
      4 * (-1 : ℝ) ^ n * (harmonic n : ℝ) / (2 * n + 1) -
          8 * (-1 : ℝ) ^ n * (harmonic (2 * n) : ℝ) / (2 * n + 1) -
          4 * (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ 2 =
        (-8 * (-1 : ℝ) ^ n / (2 * n + 1)) * (oddHarmonicNum n : ℝ) -
          4 * (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ 2 := by
    rw [← hpar]
    ring
  rw [hrhs_eq] at hint_eq
  have h_ae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      (Real.log x / Real.sqrt x) * Polynomial.aeval (2 * x - 1) (PaperLib.Polynomial.legendre n) =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (Real.log x * x ^ ((k : ℝ) + 1 / 2 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)) := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [aeval_legendre_two_mul_sub_one_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (Real.sqrt x)⁻¹ * x ^ k = x ^ ((k : ℝ) + 1 / 2 - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.1.le, ← Real.rpow_natCast x k,
        ← Real.rpow_add hx.1]
      congr 1
      ring
    rw [add_sub_cancel_right, Real.rpow_natCast, div_eq_mul_inv]
    calc (Real.log x * (Real.sqrt x)⁻¹) *
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2 * x ^ k * (1 - x) ^ (n - k))
        = ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (Real.log x * ((Real.sqrt x)⁻¹ * x ^ k) * (1 - x) ^ (n - k)) := by ring
      _ = _ := by rw [hpow]
  have hterm_int : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun x : ℝ ↦
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (Real.log x * x ^ ((k : ℝ) + 1 / 2 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)))
        MeasureTheory.volume 0 1 := fun k _ ↦
    (Real.intervalIntegrable_log_mul_rpow_mul_one_sub_rpow (by positivity)
      (by positivity)).const_mul _
  rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_finsetSum hterm_int]
    at hint_eq
  let C : ℝ := (2 * (-1 : ℝ) ^ n / (2 * n + 1)) * ((4 : ℝ) ^ n / ((2 * n).choose n : ℝ))
  let w : ℕ → ℝ := fun k ↦ (-1 / 4 : ℝ) ^ k * (n.choose k : ℝ) * ((2 * k).choose k : ℝ)
  have hterm_eq : ∀ k ∈ Finset.range (n + 1),
      ∫ x in (0 : ℝ)..1,
          ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) ^ 2) *
            (Real.log x * x ^ ((k : ℝ) + 1 / 2 - 1) * (1 - x) ^ (((n - k : ℕ) : ℝ) + 1 - 1)) =
        (2 * C) * (w k * (oddHarmonicNum k : ℝ)) -
          C * (2 * (oddHarmonicNum n : ℝ) + 2 / (2 * (n : ℝ) + 1)) * w k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul,
      Real.integral_log_mul_rpow_mul_one_sub_rpow (by positivity) (by positivity),
      show (k : ℝ) + 1 / 2 + (((n - k : ℕ) : ℝ) + 1) = (n : ℝ) + 3 / 2 by
        rw [Nat.cast_sub hkn]
        ring,
      digamma_add_one_half_sub_digamma_add_three_halves k n,
      ← mul_assoc, mul_assoc ((-1 : ℝ) ^ (n - k)), choose_sq_mul_beta_one_half hkn,
      neg_one_pow_sub_eq hkn]
    have h4k : (-1 / 4 : ℝ) ^ k = (-1 : ℝ) ^ k / (4 : ℝ) ^ k := by
      rw [show (-1 / 4 : ℝ) = (-1 : ℝ) / 4 by ring, div_pow]
    dsimp only [C, w]
    rw [h4k]
    ring
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    at hint_eq
  have hbin : ∑ k ∈ Finset.range (n + 1), w k = (1 / 4 : ℝ) ^ n * ((2 * n).choose n : ℝ) := by
    have hq := congrArg ((↑) : ℚ → ℝ) (legendre_inv_sqrt_binomial_eval n)
    push_cast at hq
    exact hq
  rw [hbin] at hint_eq
  have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hcn : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
  have htail :
      C * (2 * (oddHarmonicNum n : ℝ) + 2 / (2 * (n : ℝ) + 1)) *
          ((1 / 4 : ℝ) ^ n * ((2 * n).choose n : ℝ)) =
        (4 * (-1 : ℝ) ^ n / (2 * n + 1)) * (oddHarmonicNum n : ℝ) +
          4 * (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ 2 := by
    dsimp only [C]
    rw [one_div, inv_pow]
    field_simp [h2n, hcn, h4n]
    ring
  rw [htail] at hint_eq
  have hlin : (2 * C) * ∑ k ∈ Finset.range (n + 1), w k * (oddHarmonicNum k : ℝ) =
      (-4 * (-1 : ℝ) ^ n / (2 * n + 1)) * (oddHarmonicNum n : ℝ) := by
    linear_combination hint_eq
  have h2C : 2 * C ≠ 0 := by dsimp only [C]; positivity
  have hres := congrArg (· / (2 * C)) hlin
  rw [mul_div_cancel_left₀ _ h2C] at hres
  dsimp only [w] at hres
  rw [hres]
  dsimp only [C]
  rw [one_div, inv_pow]
  field_simp [h2n, hpow, hcn, h4n]
  ring

/-- Real-valued version of `theorem1_oddKnuthSum` expressed using `Harmonic.oddHarmonic _ 1`. -/
theorem theorem1_oddKnuthSum_real (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 / 4 : ℝ) ^ k * (n.choose k : ℝ) * ((2 * k).choose k : ℝ) * oddHarmonic k 1 =
      -((1 / 4 : ℝ) ^ n * ((2 * n).choose n : ℝ) * oddHarmonic n 1) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (theorem1_oddKnuthSum n)
  push_cast at hq
  simpa only [cast_oddHarmonicNum_eq_oddHarmonic] using hq

/-- Concrete witness for `theorem1_oddKnuthSum` at `n = 0`. -/
theorem theorem1_oddKnuthSum_zero :
    ∑ k ∈ Finset.range 1,
        (-1 / 4 : ℚ) ^ k * (Nat.choose 0 k : ℚ) * ((2 * k).choose k : ℚ) * oddHarmonicNum k =
      0 := by
  rw [theorem1_oddKnuthSum 0]
  norm_num

/-- Concrete witness for `theorem1_oddKnuthSum` at `n = 1`. -/
theorem theorem1_oddKnuthSum_one :
    ∑ k ∈ Finset.range 2,
        (-1 / 4 : ℚ) ^ k * (Nat.choose 1 k : ℚ) * ((2 * k).choose k : ℚ) * oddHarmonicNum k =
      -1 / 2 := by
  rw [theorem1_oddKnuthSum 1]
  norm_num

/-- Concrete witness for `theorem1_oddKnuthSum` at `n = 2`. -/
theorem theorem1_oddKnuthSum_two :
    ∑ k ∈ Finset.range 3,
        (-1 / 4 : ℚ) ^ k * (Nat.choose 2 k : ℚ) * ((2 * k).choose k : ℚ) * oddHarmonicNum k =
      -1 / 2 := by
  rw [theorem1_oddKnuthSum 2]
  norm_num [oddHarmonicNum_two, show Nat.choose 4 2 = 6 by decide]

end Papers.arxiv_2205_05905

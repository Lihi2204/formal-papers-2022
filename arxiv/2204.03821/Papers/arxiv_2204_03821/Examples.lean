module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "Sum of
   the Hurwitz-Lerch Zeta Function over Prime Numbers: Derivation and Evaluation",
   arXiv:2204.03821 (v1), https://arxiv.org/abs/2204.03821. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import Papers.arxiv_2204_03821.MainTheorem

import Mathlib.FieldTheory.KummerExtension

/-!
# Specializations (Examples 5.3–5.7)

This module formalizes all remaining trigonometric, Catalan-constant, and three-term recurrence
evaluations in Section 5 of Reynolds and Stauffer (`arXiv:2204.03821v1`, `main.tex:219-275`).
Compiling errata counterexamples and non-vacuity witnesses live in
`Papers.arxiv_2204_03821.Counterexamples`.

1. **Odd-prime cosine product formula (`prod_range_cos_prime`)**:
   $$\prod_{p=0}^{n-1} \cos\left(z + \frac{\pi p q}{n}\right)
     = (-1)^{q (n - 1) / 2} 2^{1 - n} \cos(n z).$$
2. **Example 5.3 (`example_cos_cubed_sec_sq_sec_prod`, `main.tex:219-227`)**:
   $$\prod_{p=0}^{n-1} \cos^3\left(\frac{\pi p q}{n} + \frac{x}{2}\right)
     \sec^2\left(\frac{\pi p q}{n} + \frac{x}{4}\right) \sec\left(\frac{\pi p q}{n} + x\right)
     = \cos^3\left(\frac{n x}{2}\right) \sec^2\left(\frac{n x}{4}\right) \sec(n x).$$
3. **Example 5.4 (`example_exp_tan_cpow_prod_of_log_sum_im_mem`,
   `example_exp_tan_cpow_prod_of_abs_lt`, `main.tex:232-240`)**:
   $$\prod_{p=0}^{n-1} e^{4 \tan(\frac{\pi p q}{n} + x) - 4 \tan(\frac{\pi p q}{n} + \frac{x}{2})}
     \left(\cos\left(\frac{\pi p q}{n} + \frac{x}{2}\right)
       \sec\left(\frac{\pi p q}{n} + x\right)\right)^{2 i \pi}
     = \left(\cos\left(\frac{n x}{2}\right) \sec(n x)\right)^{2 i \pi}
       e^{4 n \tan(\frac{n x}{2}) \sec(n x)},$$
   proved both under the principal-branch phase condition `∑ p, (log ...).im ∈ Set.Ioc (-π) π` and
   unconditionally for all real `x` with `|x| < π / (2 * n)`.
4. **Example 5.5 (`example_cos_sec_prod`, `main.tex:245-250`)**:
   $$\prod_{p=0}^{n-1} \cos\left(m + \frac{\pi p q}{n}\right) \sec\left(\frac{\pi p q}{n} + r\right)
     = \cos(m n) \sec(n r),$$
   stated without the spurious `exp (i (n - 1) (m - r))` prefactor printed in `main.tex:247`.
5. **Example 5.6 (`example_catalan_constant_sum`, `main.tex:255-261`)**:
   $$\sum_{p=0}^{n-1} n e^{\frac{2 i (\pi p q + \pi)}{n}}
     \Phi\left(-e^{2 i (\frac{p \pi q}{n} + \frac{\pi}{n})}, 2, 1 - \frac{n}{2}\right) = 4 K,$$
   derived by specializing `sum_range_exp_mul_hurwitzLerchZeta_prime_shift` at
   `k = -2, v = 1 - n / 2, m = π / n` and identifying $\Phi(-1, 2, 1/2) = 4 K$ with
   `DirichletBeta.catalanConstant`.
6. **Example 5.7 (`example_three_step_recurrence`, `main.tex:266-272`)**:
   $$\Phi(z, s, a) = -e^{\frac{2 i \pi q}{3}} \Phi\left(e^{\frac{2 i \pi q}{3}} z, s, a\right)
     - e^{\frac{4 i \pi q}{3}} \Phi\left(e^{\frac{4 i \pi q}{3}} z, s, a\right)
     + 3^{1 - s} z^2 \Phi\left(z^3, s, \frac{a + 2}{3}\right).$$

## Main declarations

- `Papers.arxiv_2204_03821.prod_range_cos_prime`
- `Papers.arxiv_2204_03821.example_cos_cubed_sec_sq_sec_prod`
- `Papers.arxiv_2204_03821.tan_two_mul_sub_tan`
- `Papers.arxiv_2204_03821.example_exp_tan_cpow_prod_of_log_sum_im_mem`
- `Papers.arxiv_2204_03821.example_exp_tan_cpow_prod_of_abs_lt`
- `Papers.arxiv_2204_03821.example_cos_sec_prod`
- `Papers.arxiv_2204_03821.example_catalan_constant_sum`
- `Papers.arxiv_2204_03821.example_three_step_recurrence`

## Source correspondence

- `main.tex` (`arXiv:2204.03821v1`, Section 5):
  - Example 5.3 (`main.tex:219-227`): `example_cos_cubed_sec_sq_sec_prod`.
  - Example 5.4 (`main.tex:232-240`): `example_exp_tan_cpow_prod_of_log_sum_im_mem`,
    `example_exp_tan_cpow_prod_of_abs_lt`.
  - Example 5.5 (`main.tex:245-250`): `example_cos_sec_prod`.
  - Example 5.6 (`main.tex:255-261`): `example_catalan_constant_sum`.
  - Example 5.7 (`main.tex:266-272`): `example_three_step_recurrence`.

## Formalization Notes

Compiling errata counterexamples and non-vacuity witnesses live in
`Papers.arxiv_2204_03821.Counterexamples`. In this module:
- Spurious factor `exp (i (n - 1) (m - r))` in Example 5.5: `example_cos_sec_prod`.
- Principal-branch monodromy in Example 5.4: `example_exp_tan_cpow_prod_of_log_sum_im_mem`,
  `example_exp_tan_cpow_prod_of_abs_lt`.
- Proof prose typos in `main.tex:263` (`a = -n` vs `log a = -i n`) and `main.tex:274`
  (`m = log(z)/(2i)` vs general disk `‖z‖ < 1`).
-/

public section

namespace Papers.arxiv_2204_03821

open Complex Real Filter Set PaperLib
open scoped Topology

/-! ### Odd-Prime Cosine Product Formula and Example 5.3 -/

private lemma isPrimitiveRoot_exp_two_pi_I_mul_div {n q : ℕ} (hn : Nat.Prime n) (hq : ¬ n ∣ q) :
    IsPrimitiveRoot (Complex.exp (2 * (π : ℂ) * Complex.I * (q : ℂ) / (n : ℂ))) n := by
  have hprim1 : IsPrimitiveRoot (Complex.exp (2 * (π : ℂ) * Complex.I / (n : ℂ))) n :=
    Complex.isPrimitiveRoot_exp n hn.ne_zero
  have hcop : Nat.Coprime q n := (hn.coprime_iff_not_dvd.mpr hq).symm
  have hpow : (Complex.exp (2 * (π : ℂ) * Complex.I / (n : ℂ))) ^ q =
      Complex.exp (2 * (π : ℂ) * Complex.I * (q : ℂ) / (n : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [← hpow]
  exact hprim1.pow_of_coprime q hcop

private lemma sum_range_nat_two_mul (n : ℕ) :
    2 * (∑ p ∈ Finset.range n, p) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n <;> simp
    ring

private lemma sum_range_natCast_eq_mul_div_two (n : ℕ) :
    (∑ p ∈ Finset.range n, (p : ℂ)) = (n : ℂ) * ((n - 1 : ℕ) : ℂ) / 2 := by
  have hcast : ((2 * (∑ p ∈ Finset.range n, p) : ℕ) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) :=
    congrArg Nat.cast (sum_range_nat_two_mul n)
  push_cast at hcast
  linear_combination hcast / 2

private lemma I_pow_mul_pred_eq_neg_one_pow {n : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (q : ℕ) :
    Complex.I ^ (q * (n - 1)) = (-1 : ℂ) ^ (q * (n - 1) / 2) := by
  have hodd : Odd n := hn.odd_of_ne_two hn2
  have heven : Even (n - 1) := hodd.tsub_odd odd_one
  obtain ⟨m, hm⟩ := heven
  have hmul : q * (n - 1) = 2 * (q * m) := by
    rw [hm]
    ring
  have hdiv : q * (n - 1) / 2 = q * m := by
    rw [hmul]
    exact Nat.mul_div_right (q * m) zero_lt_two
  rw [hdiv, hmul, pow_mul, Complex.I_sq]

private lemma prod_range_cos_sub_prime {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (hq : ¬ n ∣ q)
    (z : ℂ) :
    (∏ p ∈ Finset.range n, Complex.cos (z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
      (-1 : ℂ) ^ (q * (n - 1) / 2) * (2 : ℂ) ^ (1 - (n : ℤ)) *
        Complex.cos ((n : ℂ) * z) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hodd : Odd n := hn.odd_of_ne_two hn2
  let ζ : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (q : ℂ) / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp_two_pi_I_mul_div hn hq
  have hpoly := X_pow_sub_C_eq_prod hζ hn.pos (hodd.neg_one_pow : (-1 : ℂ) ^ n = -1)
  have heval := congrArg (Polynomial.eval (Complex.exp (2 * Complex.I * z))) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at heval
  have hexp_prod :
      (∏ p ∈ Finset.range n, (Complex.exp (2 * Complex.I * z) + ζ ^ p)) =
        Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1 := by
    have hlhs :
        (∏ p ∈ Finset.range n, (Complex.exp (2 * Complex.I * z) - ζ ^ p * (-1 : ℂ))) =
          ∏ p ∈ Finset.range n, (Complex.exp (2 * Complex.I * z) + ζ ^ p) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      ring
    have hrhs :
        (Complex.exp (2 * Complex.I * z)) ^ n - (-1 : ℂ) =
          Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1 := by
      rw [← Complex.exp_nat_mul]
      ring_nf
    rw [← hlhs, ← hrhs]
    exact heval.symm
  have hfac : ∀ p : ℕ,
      (2 : ℂ) * Complex.cos (z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) =
        Complex.exp (-(z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) * Complex.I) *
          (Complex.exp (2 * Complex.I * z) + ζ ^ p) := by
    intro p
    rw [Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), mul_add, ← Complex.exp_add]
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    · congr 1
      field_simp [hn0]
      ring
    · congr 1
      field_simp [hn0]
      ring
  have hprod_two :
      (2 : ℂ) ^ n *
          (∏ p ∈ Finset.range n, Complex.cos (z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
        (∏ p ∈ Finset.range n,
            Complex.exp (-(z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) * Complex.I)) *
          (Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1) := by
    calc (2 : ℂ) ^ n *
          (∏ p ∈ Finset.range n, Complex.cos (z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))
        = ∏ p ∈ Finset.range n,
            ((2 : ℂ) * Complex.cos (z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = (∏ p ∈ Finset.range n,
            Complex.exp (-(z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) * Complex.I)) *
          (∏ p ∈ Finset.range n, (Complex.exp (2 * Complex.I * z) + ζ ^ p)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ hfac p
      _ = (∏ p ∈ Finset.range n,
            Complex.exp (-(z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) * Complex.I)) *
          (Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1) := by
          rw [hexp_prod]
  have hsum_angles :
      (∑ p ∈ Finset.range n, -(z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) * Complex.I) =
        -((n : ℂ) * z) * Complex.I +
          ((q * (n - 1) : ℕ) : ℂ) * (-((π : ℂ) / 2 * Complex.I)) := by
    simp only [neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_p :
        (∑ p ∈ Finset.range n, (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) * Complex.I) =
          (∑ p ∈ Finset.range n, (p : ℂ)) * ((π : ℂ) * (q : ℂ) / (n : ℂ) * Complex.I) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_p, sum_range_natCast_eq_mul_div_two n]
    push_cast
    field_simp [hn0]
    ring
  have hexp_half_pi : Complex.exp (-((π : ℂ) / 2 * Complex.I)) = -Complex.I := by
    have harg : -((π : ℂ) / 2 * Complex.I) = -(π : ℂ) / 2 * Complex.I := by ring
    rw [harg, Complex.exp_neg_pi_div_two_mul_I]
  have hexp_pref :
      (∏ p ∈ Finset.range n,
          Complex.exp (-(z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) * Complex.I)) =
        Complex.exp (-((n : ℂ) * z) * Complex.I) * (-1 : ℂ) ^ (q * (n - 1) / 2) := by
    rw [← Complex.exp_sum, hsum_angles, Complex.exp_add, Complex.exp_nat_mul, hexp_half_pi]
    congr 1
    rw [neg_pow, (Even.neg_one_pow (by
      obtain ⟨m, hm⟩ := (hn.odd_of_ne_two hn2).tsub_odd odd_one
      exact ⟨q * m, by rw [hm]; ring⟩) : (-1 : ℂ) ^ (q * (n - 1)) = 1), one_mul,
      I_pow_mul_pred_eq_neg_one_pow hn hn2 q]
  have hcos_nz :
      Complex.exp (-((n : ℂ) * z) * Complex.I) * (Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1) =
        (2 : ℂ) * Complex.cos ((n : ℂ) * z) := by
    rw [Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), mul_add, mul_one,
      ← Complex.exp_add]
    congr 1
    congr 1
    ring
  rw [hexp_pref] at hprod_two
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have htwo_zpow : (2 : ℂ) ^ (1 - (n : ℤ)) = (2 : ℂ) * ((2 : ℂ) ^ n)⁻¹ := by
    rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one, zpow_natCast, div_eq_mul_inv]
  calc (∏ p ∈ Finset.range n, Complex.cos (z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))
      = ((2 : ℂ) ^ n)⁻¹ *
          ((2 : ℂ) ^ n *
            (∏ p ∈ Finset.range n, Complex.cos (z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) := by
        rw [inv_mul_cancel_left₀ h2n]
    _ = ((2 : ℂ) ^ n)⁻¹ *
          (Complex.exp (-((n : ℂ) * z) * Complex.I) * (-1 : ℂ) ^ (q * (n - 1) / 2) *
            (Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1)) := by
        rw [hprod_two]
    _ = ((2 : ℂ) ^ n)⁻¹ * (-1 : ℂ) ^ (q * (n - 1) / 2) *
          (Complex.exp (-((n : ℂ) * z) * Complex.I) *
            (Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1)) := by ring
    _ = ((2 : ℂ) ^ n)⁻¹ * (-1 : ℂ) ^ (q * (n - 1) / 2) * ((2 : ℂ) * Complex.cos ((n : ℂ) * z)) := by
        rw [hcos_nz]
    _ = (-1 : ℂ) ^ (q * (n - 1) / 2) * ((2 : ℂ) * ((2 : ℂ) ^ n)⁻¹) *
          Complex.cos ((n : ℂ) * z) := by ring
    _ = (-1 : ℂ) ^ (q * (n - 1) / 2) * (2 : ℂ) ^ (1 - (n : ℤ)) * Complex.cos ((n : ℂ) * z) := by
        rw [← htwo_zpow]

/-- Odd-prime finite cosine product identity: for an odd prime `n` (`n ≠ 2`), `¬ n ∣ q`, and any
`z : ℂ`,
$$\prod_{p=0}^{n-1} \cos\left(z + \frac{\pi p q}{n}\right)
  = (-1)^{q (n - 1) / 2} 2^{1 - n} \cos(n z).$$ -/
theorem prod_range_cos_prime {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (hq : ¬ n ∣ q)
    (z : ℂ) :
    (∏ p ∈ Finset.range n, Complex.cos (z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
      (-1 : ℂ) ^ (q * (n - 1) / 2) * (2 : ℂ) ^ (1 - (n : ℤ)) *
        Complex.cos ((n : ℂ) * z) := by
  have hsub := prod_range_cos_sub_prime hn hn2 hq (-z)
  have hcos_lhs :
      (∏ p ∈ Finset.range n, Complex.cos (-z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
        ∏ p ∈ Finset.range n, Complex.cos (z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have harg : -z - (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) =
        -(z + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) := by ring
    rw [harg, Complex.cos_neg]
  have hcos_rhs : Complex.cos ((n : ℂ) * (-z)) = Complex.cos ((n : ℂ) * z) := by
    rw [mul_neg, Complex.cos_neg]
  rwa [hcos_lhs, hcos_rhs] at hsub

private lemma prod_range_cos_comm_prime {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (hq : ¬ n ∣ q)
    (z : ℂ) :
    (∏ p ∈ Finset.range n, Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + z)) =
      (-1 : ℂ) ^ (q * (n - 1) / 2) * (2 : ℂ) ^ (1 - (n : ℤ)) *
        Complex.cos ((n : ℂ) * z) := by
  simpa only [add_comm] using prod_range_cos_prime hn hn2 hq z

/-- Odd-prime finite product of cubed cosine and secant powers: for every odd prime `n` (`n ≠ 2`),
`¬ n ∣ q`, and `x : ℂ`,
$$\prod_{p=0}^{n-1} \cos^3\left(\frac{\pi p q}{n} + \frac{x}{2}\right)
  \sec^2\left(\frac{\pi p q}{n} + \frac{x}{4}\right) \sec\left(\frac{\pi p q}{n} + x\right)
  = \cos^3\left(\frac{n x}{2}\right) \sec^2\left(\frac{n x}{4}\right) \sec(n x).$$ -/
theorem example_cos_cubed_sec_sq_sec_prod {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) (x : ℂ) :
    (∏ p ∈ Finset.range n,
      (Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2)) ^ 3 *
        (sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 4)) ^ 2 *
        sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x)) =
      (Complex.cos ((n : ℂ) * x / 2)) ^ 3 * (sec ((n : ℂ) * x / 4)) ^ 2 *
        sec ((n : ℂ) * x) := by
  have h1 := prod_range_cos_comm_prime hn hn2 hq (x / 2)
  have h2 := prod_range_cos_comm_prime hn hn2 hq (x / 4)
  have h3 := prod_range_cos_comm_prime hn hn2 hq x
  have h2n : (2 : ℂ) ^ (1 - (n : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hsgn : (-1 : ℂ) ^ (q * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha1 : (n : ℂ) * (x / 2) = (n : ℂ) * x / 2 := by ring
  have ha2 : (n : ℂ) * (x / 4) = (n : ℂ) * x / 4 := by ring
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
  simp only [sec_eq_inv_cos, Finset.prod_inv_distrib]
  rw [h1, h2, h3, ha1, ha2, mul_pow, mul_inv, mul_inv, mul_pow, mul_inv]
  field_simp [hsgn, h2n]

/-! ### Example 5.4: Exponential-Tangent and Complex-Power Product Identity -/

/-- Double-angle tangent difference identity: whenever `Complex.cos u ≠ 0` and
`Complex.cos (2 * u) ≠ 0`, $\tan(2 u) - \tan(u) = \tan(u) \sec(2 u)$. -/
theorem tan_two_mul_sub_tan {u : ℂ} (hu : Complex.cos u ≠ 0) (h2u : Complex.cos (2 * u) ≠ 0) :
    Complex.tan (2 * u) - Complex.tan u = Complex.tan u * sec (2 * u) := by
  rw [Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, sec_eq_inv_cos,
    Complex.sin_two_mul, Complex.cos_two_mul]
  rw [Complex.cos_two_mul] at h2u
  field_simp [hu, h2u]
  ring

private lemma prod_range_cos_mul_sec_prime {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) (x : ℂ) :
    (∏ p ∈ Finset.range n,
      Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2) *
        sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x)) =
      Complex.cos ((n : ℂ) * x / 2) * sec ((n : ℂ) * x) := by
  have h1 := prod_range_cos_comm_prime hn hn2 hq (x / 2)
  have h2 := prod_range_cos_comm_prime hn hn2 hq x
  have h2n : (2 : ℂ) ^ (1 - (n : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hsgn : (-1 : ℂ) ^ (q * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha1 : (n : ℂ) * (x / 2) = (n : ℂ) * x / 2 := by ring
  rw [Finset.prod_mul_distrib]
  simp only [sec_eq_inv_cos, Finset.prod_inv_distrib]
  rw [h1, h2, ha1, mul_inv]
  field_simp [hsgn, h2n]

/-- Exponential-tangent and complex-power finite product identity under principal-branch phase
alignment: for an odd prime `n` (`n ≠ 2`), `¬ n ∣ q`, and `x : ℂ` with nonvanishing cosines such
that `∑ p ∈ Finset.range n, (Complex.log (cos (π p q / n + x / 2) * sec (π p q / n + x))).im` lies
in `Set.Ioc (-π) π`,
$$\prod_{p=0}^{n-1} e^{4 \tan(\frac{\pi p q}{n} + x) - 4 \tan(\frac{\pi p q}{n} + \frac{x}{2})}
  \left(\cos\left(\frac{\pi p q}{n} + \frac{x}{2}\right)
    \sec\left(\frac{\pi p q}{n} + x\right)\right)^{2 i \pi}
  = \left(\cos\left(\frac{n x}{2}\right) \sec(n x)\right)^{2 i \pi}
    e^{4 n \tan(\frac{n x}{2}) \sec(n x)}.$$ -/
theorem example_exp_tan_cpow_prod_of_log_sum_im_mem {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) (x : ℂ)
    (hx_half : ∀ p ∈ Finset.range n,
      Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2) ≠ 0)
    (hx : ∀ p ∈ Finset.range n,
      Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x) ≠ 0)
    (hnx_half : Complex.cos ((n : ℂ) * x / 2) ≠ 0)
    (hnx : Complex.cos ((n : ℂ) * x) ≠ 0)
    (hphase :
      (∑ p ∈ Finset.range n,
          (Complex.log
            (Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2) *
              sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x))).im) ∈
        Set.Ioc (-π) π) :
    (∏ p ∈ Finset.range n,
      Complex.exp
          (4 * Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x) -
            4 * Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2)) *
        (Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2) *
          sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x)) ^ (2 * Complex.I * (π : ℂ))) =
      (Complex.cos ((n : ℂ) * x / 2) * sec ((n : ℂ) * x)) ^ (2 * Complex.I * (π : ℂ)) *
        Complex.exp (4 * (n : ℂ) * Complex.tan ((n : ℂ) * x / 2) * sec ((n : ℂ) * x)) := by
  have htan_x :
      (∑ p ∈ Finset.range n, Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x)) =
        (n : ℂ) * Complex.tan ((n : ℂ) * x) := by
    have h := sum_range_tan_prime hn hn2 hq x
      (fun p hp ↦ by simpa only [add_comm] using hx p hp)
      (by simpa only [mul_comm] using hnx)
    simpa only [add_comm, mul_comm] using h
  have htan_half :
      (∑ p ∈ Finset.range n, Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2)) =
        (n : ℂ) * Complex.tan ((n : ℂ) * x / 2) := by
    have ha : x / 2 * (n : ℂ) = (n : ℂ) * x / 2 := by ring
    have h := sum_range_tan_prime hn hn2 hq (x / 2)
      (fun p hp ↦ by simpa only [add_comm] using hx_half p hp)
      (by rwa [ha])
    simpa only [add_comm, ha] using h
  have hexp_part :
      (∏ p ∈ Finset.range n,
        Complex.exp
          (4 * Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x) -
            4 * Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2))) =
        Complex.exp (4 * (n : ℂ) * Complex.tan ((n : ℂ) * x / 2) * sec ((n : ℂ) * x)) := by
    rw [← Complex.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      htan_x, htan_half]
    have h2u : (n : ℂ) * x = 2 * ((n : ℂ) * x / 2) := by ring
    have h2u_cos : Complex.cos (2 * ((n : ℂ) * x / 2)) ≠ 0 := by rwa [← h2u]
    have harg :
        4 * ((n : ℂ) * Complex.tan ((n : ℂ) * x)) -
          4 * ((n : ℂ) * Complex.tan ((n : ℂ) * x / 2)) =
        4 * (n : ℂ) * Complex.tan ((n : ℂ) * x / 2) * sec ((n : ℂ) * x) := by
      calc 4 * ((n : ℂ) * Complex.tan ((n : ℂ) * x)) -
              4 * ((n : ℂ) * Complex.tan ((n : ℂ) * x / 2))
          = 4 * (n : ℂ) * (Complex.tan ((n : ℂ) * x) -
              Complex.tan ((n : ℂ) * x / 2)) := by ring
        _ = 4 * (n : ℂ) * (Complex.tan (2 * ((n : ℂ) * x / 2)) -
              Complex.tan ((n : ℂ) * x / 2)) := by congr 3
        _ = 4 * (n : ℂ) * (Complex.tan ((n : ℂ) * x / 2) *
              sec (2 * ((n : ℂ) * x / 2))) := by
            rw [tan_two_mul_sub_tan hnx_half h2u_cos]
        _ = 4 * (n : ℂ) * Complex.tan ((n : ℂ) * x / 2) * sec ((n : ℂ) * x) := by
            rw [← h2u]; ring
    rw [harg]
  let w : ℕ → ℂ := fun p ↦
    Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x / 2) *
      sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + x)
  have hw_ne : ∀ p ∈ Finset.range n, w p ≠ 0 := by
    intro p hp
    dsimp only [w]
    rw [sec_eq_inv_cos]
    exact mul_ne_zero (hx_half p hp) (inv_ne_zero (hx p hp))
  have hprod_w : (∏ p ∈ Finset.range n, w p) =
      Complex.cos ((n : ℂ) * x / 2) * sec ((n : ℂ) * x) :=
    prod_range_cos_mul_sec_prime hn hn2 hq x
  have hprod_w_ne : (∏ p ∈ Finset.range n, w p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hw_ne
  have hlog_sum :
      Complex.log (∏ p ∈ Finset.range n, w p) = ∑ p ∈ Finset.range n, Complex.log (w p) := by
    have hsum_im :
        (∑ p ∈ Finset.range n, Complex.log (w p)).im ∈ Set.Ioc (-π) π := by
      simpa only [Complex.im_sum] using hphase
    have hexp_eq : Complex.exp (∑ p ∈ Finset.range n, Complex.log (w p)) =
        ∏ p ∈ Finset.range n, w p := by
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun p hp ↦ Complex.exp_log (hw_ne p hp)
    rw [← hexp_eq]
    exact Complex.log_exp hsum_im.1 hsum_im.2
  have hcpow_part :
      (∏ p ∈ Finset.range n, (w p) ^ (2 * Complex.I * (π : ℂ))) =
        (Complex.cos ((n : ℂ) * x / 2) * sec ((n : ℂ) * x)) ^ (2 * Complex.I * (π : ℂ)) := by
    have hprod_cpow :
        (∏ p ∈ Finset.range n, (w p) ^ (2 * Complex.I * (π : ℂ))) =
          Complex.exp ((∑ p ∈ Finset.range n, Complex.log (w p)) * (2 * Complex.I * (π : ℂ))) := by
      rw [Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Complex.cpow_def_of_ne_zero (hw_ne p hp)]
    rw [hprod_cpow, ← hlog_sum, ← Complex.cpow_def_of_ne_zero hprod_w_ne, hprod_w]
  rw [Finset.prod_mul_distrib, hexp_part]
  change Complex.exp (4 * (n : ℂ) * Complex.tan ((n : ℂ) * x / 2) * sec ((n : ℂ) * x)) *
      (∏ p ∈ Finset.range n, (w p) ^ (2 * Complex.I * (π : ℂ))) =
    (Complex.cos ((n : ℂ) * x / 2) * sec ((n : ℂ) * x)) ^ (2 * Complex.I * (π : ℂ)) *
      Complex.exp (4 * (n : ℂ) * Complex.tan ((n : ℂ) * x / 2) * sec ((n : ℂ) * x))
  rw [hcpow_part, mul_comm]

private lemma real_cos_mul_sec_pos_of_abs_lt {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) {x : ℝ} (hx : |x| < π / (2 * (n : ℝ))) (p : ℕ) :
    0 < Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x / 2) *
      (Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x))⁻¹ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.pos
  have hx_bound : |x| < π / (2 * (n : ℝ)) := hx
  have hpi_n : 0 < π / (2 * (n : ℝ)) := by positivity
  have hx_lt_pi_n : |x| < π / (n : ℝ) := by
    have hlt_half : π / (2 * (n : ℝ)) < π / (n : ℝ) :=
      div_lt_div_of_pos_left Real.pi_pos hnR (by linarith)
    linarith
  -- Decompose `p * q = k * n + r` with `0 ≤ r < n`
  let k : ℕ := (p * q) / n
  let r : ℕ := (p * q) % n
  have hdiv : p * q = k * n + r := by
    rw [mul_comm k n]
    exact (Nat.div_add_mod (p * q) n).symm
  have hr_lt : r < n := Nat.mod_lt (p * q) hn.pos
  have hcast : (p : ℝ) * (q : ℝ) = (k : ℝ) * (n : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
  have hquot : (p : ℝ) * π * (q : ℝ) / (n : ℝ) = (r : ℝ) * π / (n : ℝ) + (k : ℕ) * π := by
    calc (p : ℝ) * π * (q : ℝ) / (n : ℝ)
        = (((k : ℝ) * (n : ℝ) + (r : ℝ)) * π) / (n : ℝ) := by
          rw [mul_right_comm, hcast]
      _ = (r : ℝ) * π / (n : ℝ) + (k : ℝ) * π := by
          rw [add_mul, add_div, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hnR.ne', add_comm]
  have hangle1 :
      (p : ℝ) * π * (q : ℝ) / (n : ℝ) + x / 2 =
        ((r : ℝ) * π / (n : ℝ) + x / 2) + (k : ℕ) * π := by
    rw [hquot]; ring
  have hangle2 :
      (p : ℝ) * π * (q : ℝ) / (n : ℝ) + x =
        ((r : ℝ) * π / (n : ℝ) + x) + (k : ℕ) * π := by
    rw [hquot]; ring
  rw [hangle1, hangle2, Real.cos_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
  have hsgn_sq : ((-1 : ℝ) ^ k * Real.cos ((r : ℝ) * π / (n : ℝ) + x / 2)) *
      ((-1 : ℝ) ^ k * Real.cos ((r : ℝ) * π / (n : ℝ) + x))⁻¹ =
      Real.cos ((r : ℝ) * π / (n : ℝ) + x / 2) *
        (Real.cos ((r : ℝ) * π / (n : ℝ) + x))⁻¹ := by
    have hs : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [mul_inv]
    calc (-1 : ℝ) ^ k * Real.cos ((r : ℝ) * π / (n : ℝ) + x / 2) *
          (((-1 : ℝ) ^ k)⁻¹ * (Real.cos ((r : ℝ) * π / (n : ℝ) + x))⁻¹)
        = ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ k)⁻¹) *
            (Real.cos ((r : ℝ) * π / (n : ℝ) + x / 2) *
              (Real.cos ((r : ℝ) * π / (n : ℝ) + x))⁻¹) := by ring
      _ = Real.cos ((r : ℝ) * π / (n : ℝ) + x / 2) *
            (Real.cos ((r : ℝ) * π / (n : ℝ) + x))⁻¹ := by
          rw [mul_inv_cancel₀ hs, one_mul]
  rw [hsgn_sq]
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · -- Case `r = 0`: both angles lie in `(-π / 2, π / 2)`
    rw [hr0, Nat.cast_zero, zero_mul, zero_div, zero_add, zero_add]
    have h2le : (2 : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show 2 ≤ 2 * n by have := hn.two_le; omega)
    have hdiv_le : π / (2 * (n : ℝ)) ≤ π / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two h2le
    have hx_half_lt : |x / 2| < π / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith
    have hx_lt : |x| < π / 2 := by linarith
    rw [abs_lt] at hx_half_lt hx_lt
    exact mul_pos (Real.cos_pos_of_mem_Ioo hx_half_lt)
      (inv_pos.mpr (Real.cos_pos_of_mem_Ioo hx_lt))
  · -- Case `1 ≤ r ≤ n - 1`: compare `r * π / n` against `π / 2` (note `2 * r ≠ n` as `n` is odd)
    have hodd : Odd n := hn.odd_of_ne_two hn2
    have hne : 2 * r ≠ n := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `2 * r + 1 ≤ n`: both angles lie in `(0, π / 2)`
      have hr_le : (2 * (r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ n by omega)
      have hcenter_pos : π / (n : ℝ) ≤ (r : ℝ) * π / (n : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_pos.le hr1) hnR.le
      have hcenter_hi : (r : ℝ) * π / (n : ℝ) + π / (2 * (n : ℝ)) ≤ π / 2 := by
        have hmul_pi : (2 * (r : ℝ) + 1) * π ≤ (n : ℝ) * π :=
          mul_le_mul_of_nonneg_right hr_le Real.pi_pos.le
        apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 * (n : ℝ))
        have h1 : ((r : ℝ) * π / (n : ℝ) + π / (2 * (n : ℝ))) * (2 * (n : ℝ)) =
            (2 * (r : ℝ) + 1) * π := by
          field_simp [hnR.ne']
        have h2 : (π / 2) * (2 * (n : ℝ)) = (n : ℝ) * π := by ring
        linarith
      rw [abs_lt] at hx_bound hx_lt_pi_n
      have hx2 : -(π / (2 * (n : ℝ))) < x / 2 ∧ x / 2 < π / (2 * (n : ℝ)) := by
        constructor <;> linarith
      have ha1_lo : -(π / 2) < (r : ℝ) * π / (n : ℝ) + x / 2 := by linarith [Real.pi_pos]
      have ha1_hi : (r : ℝ) * π / (n : ℝ) + x / 2 < π / 2 := by linarith
      have ha2_lo : -(π / 2) < (r : ℝ) * π / (n : ℝ) + x := by linarith [Real.pi_pos]
      have ha2_hi : (r : ℝ) * π / (n : ℝ) + x < π / 2 := by linarith
      exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨ha1_lo, ha1_hi⟩)
        (inv_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨ha2_lo, ha2_hi⟩))
    · -- `n + 1 ≤ 2 * r` and `r ≤ n - 1`: both angles lie in `(π / 2, 3 * π / 2)` so both `cos < 0`
      have hr_lo : (n : ℝ) + 1 ≤ 2 * (r : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * r by omega)
      have hr_hi : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
      have hcenter_lo : π / 2 + π / (2 * (n : ℝ)) ≤ (r : ℝ) * π / (n : ℝ) := by
        have hmul_pi : ((n : ℝ) + 1) * π ≤ 2 * (r : ℝ) * π :=
          mul_le_mul_of_nonneg_right hr_lo Real.pi_pos.le
        apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 * (n : ℝ))
        have h1 : (π / 2 + π / (2 * (n : ℝ))) * (2 * (n : ℝ)) = ((n : ℝ) + 1) * π := by
          field_simp [hnR.ne']
        have h2 : ((r : ℝ) * π / (n : ℝ)) * (2 * (n : ℝ)) = 2 * (r : ℝ) * π := by
          field_simp [hnR.ne']
        linarith
      have hcenter_hi : (r : ℝ) * π / (n : ℝ) ≤ π - π / (n : ℝ) := by
        have hmul_pi : ((r : ℝ) + 1) * π ≤ (n : ℝ) * π :=
          mul_le_mul_of_nonneg_right hr_hi Real.pi_pos.le
        rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hnR]
        linarith
      rw [abs_lt] at hx_bound hx_lt_pi_n
      have hx2 : -(π / (2 * (n : ℝ))) < x / 2 ∧ x / 2 < π / (2 * (n : ℝ)) := by
        constructor <;> linarith
      have ha1_lo : π / 2 < (r : ℝ) * π / (n : ℝ) + x / 2 := by linarith
      have ha1_hi : (r : ℝ) * π / (n : ℝ) + x / 2 < 3 * π / 2 := by linarith [Real.pi_pos]
      have ha2_lo : π / 2 < (r : ℝ) * π / (n : ℝ) + x := by linarith
      have ha2_hi : (r : ℝ) * π / (n : ℝ) + x < 3 * π / 2 := by linarith [Real.pi_pos]
      have hc1 : Real.cos ((r : ℝ) * π / (n : ℝ) + x / 2) < 0 := by
        have hshift := Real.cos_sub_pi ((r : ℝ) * π / (n : ℝ) + x / 2)
        have hpos := Real.cos_pos_of_mem_Ioo (⟨by linarith, by linarith⟩ :
          (r : ℝ) * π / (n : ℝ) + x / 2 - π ∈ Ioo (-(π / 2)) (π / 2))
        linarith
      have hc2 : Real.cos ((r : ℝ) * π / (n : ℝ) + x) < 0 := by
        have hshift := Real.cos_sub_pi ((r : ℝ) * π / (n : ℝ) + x)
        have hpos := Real.cos_pos_of_mem_Ioo (⟨by linarith, by linarith⟩ :
          (r : ℝ) * π / (n : ℝ) + x - π ∈ Ioo (-(π / 2)) (π / 2))
        linarith
      exact mul_pos_of_neg_of_neg hc1 (inv_lt_zero.mpr hc2)

/-- Unconditional real-variable specialization of the exponential-tangent and complex-power
product identity on `|x| < π / (2 * n)`, where every cosine-secant factor is strictly positive
and no branch-cut monodromy arises. -/
theorem example_exp_tan_cpow_prod_of_abs_lt {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) {x : ℝ} (hx : |x| < π / (2 * (n : ℝ))) :
    (∏ p ∈ Finset.range n,
      Complex.exp
          (4 * Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ)) -
            4 * Complex.tan ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ) / 2)) *
        (Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ) / 2) *
          sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ))) ^
            (2 * Complex.I * (π : ℂ))) =
      (Complex.cos ((n : ℂ) * (x : ℂ) / 2) * sec ((n : ℂ) * (x : ℂ))) ^
          (2 * Complex.I * (π : ℂ)) *
        Complex.exp
          (4 * (n : ℂ) * Complex.tan ((n : ℂ) * (x : ℂ) / 2) * sec ((n : ℂ) * (x : ℂ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.pos
  have hpos_p : ∀ p : ℕ,
      0 < Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x / 2) *
        (Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x))⁻¹ :=
    real_cos_mul_sec_pos_of_abs_lt hn hn2 hq hx
  have hx_half : ∀ p ∈ Finset.range n,
      Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ) / 2) ≠ 0 := by
    intro p _ h0
    have h := hpos_p p
    have hcast :
        Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ) / 2) =
          (Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x / 2) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_eq_zero] at h0
    rw [h0, zero_mul] at h
    exact lt_irrefl 0 h
  have hx_full : ∀ p ∈ Finset.range n,
      Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ)) ≠ 0 := by
    intro p _ h0
    have h := hpos_p p
    have hcast :
        Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ)) =
          (Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_eq_zero] at h0
    rw [h0, inv_zero, mul_zero] at h
    exact lt_irrefl 0 h
  have hnx_bound : |(n : ℝ) * x| < π / 2 := by
    rw [abs_mul, abs_of_pos hnR, ← lt_div_iff₀' hnR, div_div]
    exact hx
  have hnx_half_bound : |(n : ℝ) * x / 2| < π / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith [Real.pi_pos]
  have hnx_half : Complex.cos ((n : ℂ) * (x : ℂ) / 2) ≠ 0 := by
    have hcast : Complex.cos ((n : ℂ) * (x : ℂ) / 2) = (Real.cos ((n : ℝ) * x / 2) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_ne_zero]
    exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp hnx_half_bound)).ne'
  have hnx : Complex.cos ((n : ℂ) * (x : ℂ)) ≠ 0 := by
    have hcast : Complex.cos ((n : ℂ) * (x : ℂ)) = (Real.cos ((n : ℝ) * x) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_ne_zero]
    exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp hnx_bound)).ne'
  have hphase :
      (∑ p ∈ Finset.range n,
          (Complex.log
            (Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ) / 2) *
              sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ)))).im) ∈
        Set.Ioc (-π) π := by
    have hzero :
        (∑ p ∈ Finset.range n,
          (Complex.log
            (Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ) / 2) *
              sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ)))).im) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hcast :
          Complex.cos ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ) / 2) *
              sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (x : ℂ)) =
            ((Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x / 2) *
              (Real.cos ((p : ℝ) * π * (q : ℝ) / (n : ℝ) + x))⁻¹ : ℝ) : ℂ) := by
        rw [sec_eq_inv_cos]
        push_cast
        rfl
      rw [hcast, ← Complex.ofReal_log (hpos_p p).le, Complex.ofReal_im]
    rw [hzero]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  exact example_exp_tan_cpow_prod_of_log_sum_im_mem hn hn2 hq (x : ℂ)
    hx_half hx_full hnx_half hnx hphase

/-! ### Example 5.5: Two-Parameter Cosine-Secant Product Identity -/

/-- Two-parameter finite cosine-secant product identity: for every odd prime `n` (`n ≠ 2`),
`¬ n ∣ q`, and `m, r : ℂ`,
$$\prod_{p=0}^{n-1} \cos\left(m + \frac{\pi p q}{n}\right) \sec\left(\frac{\pi p q}{n} + r\right)
  = \cos(m n) \sec(n r).$$ -/
theorem example_cos_sec_prod {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (hq : ¬ n ∣ q)
    (m r : ℂ) :
    (∏ p ∈ Finset.range n,
      Complex.cos (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) *
        sec ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + r)) =
      Complex.cos (m * (n : ℂ)) * sec ((n : ℂ) * r) := by
  have hm := prod_range_cos_prime hn hn2 hq m
  have hr := prod_range_cos_comm_prime hn hn2 hq r
  have h2n : (2 : ℂ) ^ (1 - (n : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hsgn : (-1 : ℂ) ^ (q * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Finset.prod_mul_distrib]
  simp only [sec_eq_inv_cos, Finset.prod_inv_distrib]
  rw [hm, hr, mul_comm m (n : ℂ), mul_inv]
  field_simp [hsgn, h2n]

/-! ### Example 5.6: Catalan's Constant Evaluation -/

private lemma hurwitzLerchZeta_neg_one_two_half_eq_four_catalan :
    hurwitzLerchZeta (-1) 2 (1 / 2) = 4 * (DirichletBeta.catalanConstant : ℂ) := by
  have hpos : ∀ y : ℕ, (y : ℂ) + 1 / 2 ≠ 0 := by
    intro y h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [y.cast_nonneg (α := ℝ)]
  rw [hurwitzLerchZeta_of_forall_add_ne_zero (-1) 2 hpos,
    DirichletBeta.catalanConstant_eq_tsum, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [cpow_two]
  have hy_ne : ((2 * y + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * y)
  push_cast
  field_simp [hy_ne]
  ring

/-- Finite prime-indexed Hurwitz–Lerch sum evaluating to four times Catalan's constant:
for every odd prime `n` (`n ≠ 2`) and positive integer `q` with `¬ n ∣ q`,
$$\sum_{p=0}^{n-1} n e^{\frac{2 i (\pi p q + \pi)}{n}}
  \Phi\left(-e^{2 i (\frac{p \pi q}{n} + \frac{\pi}{n})}, 2, 1 - \frac{n}{2}\right)
  = 4 \mathrm{DirichletBeta.catalanConstant}.$$ -/
theorem example_catalan_constant_sum {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) :
    (∑ p ∈ Finset.range n,
      (n : ℂ) * Complex.exp (2 * Complex.I * ((π : ℂ) * (p : ℂ) * (q : ℂ) + (π : ℂ)) / (n : ℂ)) *
        hurwitzLerchZeta
          (-Complex.exp
            (2 * Complex.I * ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (π : ℂ) / (n : ℂ))))
          2 (1 - (n : ℂ) / 2)) =
      4 * (DirichletBeta.catalanConstant : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hodd : Odd n := hn.odd_of_ne_two hn2
  have hv_pole : ∀ y : ℕ, (y : ℂ) + (1 - (n : ℂ) / 2) ≠ 0 := by
    intro y h0
    have hre := congrArg Complex.re h0
    simp only [add_re, natCast_re, sub_re, one_re, div_ofNat_re, zero_re] at hre
    have hint : (2 * y + 2 : ℤ) = (n : ℤ) := by
      have : ((2 * y + 2 : ℤ) : ℝ) = ((n : ℤ) : ℝ) := by
        push_cast
        linarith
      exact Int.cast_injective this
    obtain ⟨c, rfl⟩ := hodd
    omega
  have hm_im : (0 : ℝ) ≤ ((π : ℂ) / (n : ℂ)).im := by
    have hreal : (((π / (n : ℝ) : ℝ) : ℂ)) = (π : ℂ) / (n : ℂ) := by
      push_cast
      rfl
    rw [← hreal, ofReal_im]
  have hred := sum_range_exp_mul_hurwitzLerchZeta_prime_shift hn hn2 hq (-2 : ℂ)
    (1 - (n : ℂ) / 2) ((π : ℂ) / (n : ℂ)) (Or.inr ⟨hm_im, by norm_num⟩) hv_pole
  have hshiftR : (1 - (n : ℂ) / 2 + (n : ℂ) - 1) / (n : ℂ) = 1 / 2 := by
    field_simp [hn0]
    ring
  rw [hshiftR] at hred
  have hexp_mn : Complex.exp (2 * Complex.I * ((π : ℂ) / (n : ℂ)) * (n : ℂ)) = 1 := by
    have harg : 2 * Complex.I * ((π : ℂ) / (n : ℂ)) * (n : ℂ) =
        (1 : ℤ) * (2 * (π : ℂ) * Complex.I) := by
      field_simp [hn0]
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I 1
  have hpow_neg_one : (n : ℂ) ^ ((-2 : ℂ) + 1) = (n : ℂ)⁻¹ := by
    rw [show (-2 : ℂ) + 1 = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
  rw [hexp_mn, hpow_neg_one, neg_neg, mul_one] at hred
  have hsum_eq :
      (∑ p ∈ Finset.range n,
        (n : ℂ) *
          Complex.exp (2 * Complex.I * ((π : ℂ) * (p : ℂ) * (q : ℂ) + (π : ℂ)) / (n : ℂ)) *
          hurwitzLerchZeta
            (-Complex.exp
              (2 * Complex.I * ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (π : ℂ) / (n : ℂ))))
            2 (1 - (n : ℂ) / 2)) =
      (n : ℂ) *
        (∑ p ∈ Finset.range n,
          Complex.exp
              (2 * Complex.I * ((π : ℂ) / (n : ℂ) + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
            hurwitzLerchZeta
              (-Complex.exp
                (2 * Complex.I * ((π : ℂ) / (n : ℂ) + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
              2 (1 - (n : ℂ) / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have harg1 :
        2 * Complex.I * ((π : ℂ) * (p : ℂ) * (q : ℂ) + (π : ℂ)) / (n : ℂ) =
          2 * Complex.I * ((π : ℂ) / (n : ℂ) + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) := by
      field_simp [hn0]
      ring
    have harg2 :
        2 * Complex.I * ((p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) + (π : ℂ) / (n : ℂ)) =
          2 * Complex.I * ((π : ℂ) / (n : ℂ) + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) := by
      ring
    rw [harg1, harg2]
    ring
  rw [hsum_eq, hred, mul_inv_cancel_left₀ hn0, hurwitzLerchZeta_neg_one_two_half_eq_four_catalan]

/-! ### Example 5.7: Three-Term Consecutive-Neighbour Recurrence -/

private lemma example_three_step_recurrence_nat {q : ℕ} (hq : ¬ 3 ∣ q) (z s a : ℂ)
    (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re))
    (ha : ∀ y : ℕ, (y : ℂ) + a ≠ 0) :
    hurwitzLerchZeta z s a =
      -Complex.exp (2 * Complex.I * (π : ℂ) * (q : ℂ) / 3) *
          hurwitzLerchZeta (Complex.exp (2 * Complex.I * (π : ℂ) * (q : ℂ) / 3) * z) s a -
        Complex.exp (4 * Complex.I * (π : ℂ) * (q : ℂ) / 3) *
          hurwitzLerchZeta (Complex.exp (4 * Complex.I * (π : ℂ) * (q : ℂ) / 3) * z) s a +
        (3 : ℂ) ^ (1 - s) * z ^ 2 * hurwitzLerchZeta (z ^ 3) s ((a + 2) / 3) := by
  have hn3 : Nat.Prime 3 := by decide
  let ω : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (q : ℂ) / 3)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [Complex.norm_exp]
    have hre : (2 * (π : ℂ) * Complex.I * (q : ℂ) / 3).re = 0 := by
      have hreal : (((2 * π * (q : ℝ) / 3 : ℝ) : ℂ)) =
          2 * (π : ℂ) * (q : ℂ) / 3 := by push_cast; rfl
      have : 2 * (π : ℂ) * Complex.I * (q : ℂ) / 3 =
          (((2 * π * (q : ℝ) / 3 : ℝ) : ℂ)) * Complex.I := by
        rw [hreal]
        ring
      rw [this, mul_I_re, ofReal_im, neg_zero]
    rw [hre, Real.exp_zero]
  have hconv_p : ∀ p : ℕ,
      ‖ω ^ p * z‖ < 1 ∨ (‖ω ^ p * z‖ ≤ 1 ∧ 1 < s.re) := by
    intro p
    rw [norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    exact hconv
  have hconv_z3 : ‖z ^ 3‖ < 1 ∨ (‖z ^ 3‖ ≤ 1 ∧ 1 < s.re) := by
    rw [norm_pow]
    rcases hconv with hz1 | ⟨hz1, hs1⟩
    · exact Or.inl (pow_lt_one₀ (norm_nonneg z) hz1 (by decide))
    · exact Or.inr ⟨pow_le_one₀ (norm_nonneg z) hz1, hs1⟩
  have ha3 : ∀ r : ℕ, (r : ℂ) + (a + 2) / 3 ≠ 0 := by
    intro r hr
    have h3 : ((3 * r + 2 : ℕ) : ℂ) + a = 0 := by
      push_cast
      linear_combination 3 * hr
    exact ha (3 * r + 2) h3
  have hasSum_of_conv : ∀ {w b : ℂ},
      (∀ y : ℕ, (y : ℂ) + b ≠ 0) →
      (‖w‖ < 1 ∨ (‖w‖ ≤ 1 ∧ 1 < s.re)) →
      HasSum (fun y : ℕ ↦ w ^ y / ((y : ℂ) + b) ^ s) (hurwitzLerchZeta w s b) :=
    fun hb hc ↦ hc.elim (fun hw ↦ hasSum_hurwitzLerchZeta_of_norm_lt_one hw s hb)
      (fun ⟨hw, hs⟩ ↦ hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re hw hs hb)
  have hsum_p : ∀ p : ℕ,
      HasSum
        (fun y : ℕ ↦
          (z ^ y / ((y : ℂ) + a) ^ s) *
            Complex.exp (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / 3))
        (ω ^ p * hurwitzLerchZeta (ω ^ p * z) s a) := by
    intro p
    refine ((hasSum_of_conv ha (hconv_p p)).mul_left (ω ^ p)).congr_fun fun y ↦ ?_
    have hωy : ω ^ p * (ω ^ p) ^ y =
        Complex.exp (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / 3) := by
      dsimp only [ω]
      rw [← pow_succ', ← pow_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc (z ^ y / ((y : ℂ) + a) ^ s) *
            Complex.exp (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / 3)
        = (z ^ y / ((y : ℂ) + a) ^ s) * (ω ^ p * (ω ^ p) ^ y) := by
          rw [hωy]
      _ = ω ^ p * ((ω ^ p * z) ^ y / ((y : ℂ) + a) ^ s) := by
          rw [mul_pow]; ring
  let term3 : ℕ → ℂ := fun y ↦
    if 3 ∣ y + 1 then (z ^ y / ((y : ℂ) + a) ^ s) * 3 else 0
  have hsumL :
      HasSum term3 (∑ p ∈ Finset.range 3, ω ^ p * hurwitzLerchZeta (ω ^ p * z) s a) := by
    refine (hasSum_sum fun p _ ↦ hsum_p p).congr_fun fun y ↦ ?_
    dsimp only [term3]
    rw [← Finset.mul_sum, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      sum_exp_two_pi_I_mul_div_prime hn3 hq y]
    split_ifs <;> ring
  have hsumR_sub :
      HasSum (fun r : ℕ ↦ term3 (3 * (r + 1) - 1))
        ((3 : ℂ) ^ (1 - s) * z ^ 2 * hurwitzLerchZeta (z ^ 3) s ((a + 2) / 3)) := by
    refine ((hasSum_of_conv ha3 hconv_z3).mul_left ((3 : ℂ) ^ (1 - s) * z ^ 2)).congr_fun fun r ↦ ?_
    have hidx : 3 * (r + 1) - 1 = 3 * r + 2 := by omega
    have hdvd : 3 ∣ 3 * (r + 1) - 1 + 1 := ⟨r + 1, by omega⟩
    dsimp only [term3]
    rw [ite_eq_left hdvd, hidx]
    have hden : ((3 * r + 2 : ℕ) : ℂ) + a = ((3 : ℕ) : ℂ) * ((r : ℂ) + (a + 2) / 3) := by
      push_cast
      ring
    rw [hden, natCast_mul_cpow (by decide : 0 < 3) (ha3 r) s]
    push_cast
    rw [← pow_mul, pow_add, Complex.cpow_sub _ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.cpow_one]
    have h3s : (3 : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (3 : ℂ) ≠ 0))
    field_simp [h3s]
  have hsumR :
      HasSum term3 ((3 : ℂ) ^ (1 - s) * z ^ 2 * hurwitzLerchZeta (z ^ 3) s ((a + 2) / 3)) := by
    refine hasSum_reindex_dvd_succ (by decide : 0 < 3) (fun y hy ↦ ?_) hsumR_sub
    dsimp only [term3]
    exact ite_eq_right hy
  have heq := hsumL.unique hsumR
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at heq
  have hω1 : ω = Complex.exp (2 * Complex.I * (π : ℂ) * (q : ℂ) / 3) := by
    dsimp only [ω]
    congr 1
    ring
  have hω2 : ω ^ 2 = Complex.exp (4 * Complex.I * (π : ℂ) * (q : ℂ) / 3) := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [pow_zero, one_mul, pow_one, one_mul, hω2, hω1] at heq
  linear_combination heq

/-- Three-term consecutive-neighbour recurrence for the Hurwitz–Lerch zeta function:
for any integer `q` with `¬ (3 : ℤ) ∣ q`, complex parameters `z, s, a` in the series convergence
region (`‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)`) with `∀ y : ℕ, (y : ℂ) + a ≠ 0`,
$$\Phi(z, s, a) = -e^{\frac{2 i \pi q}{3}} \Phi\left(e^{\frac{2 i \pi q}{3}} z, s, a\right)
  - e^{\frac{4 i \pi q}{3}} \Phi\left(e^{\frac{4 i \pi q}{3}} z, s, a\right)
  + 3^{1 - s} z^2 \Phi\left(z^3, s, \frac{a + 2}{3}\right).$$ -/
theorem example_three_step_recurrence {q : ℤ} (hq : ¬ (3 : ℤ) ∣ q) (z s a : ℂ)
    (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re))
    (ha : ∀ y : ℕ, (y : ℂ) + a ≠ 0) :
    hurwitzLerchZeta z s a =
      -Complex.exp (2 * Complex.I * (π : ℂ) * (q : ℂ) / 3) *
          hurwitzLerchZeta (Complex.exp (2 * Complex.I * (π : ℂ) * (q : ℂ) / 3) * z) s a -
        Complex.exp (4 * Complex.I * (π : ℂ) * (q : ℂ) / 3) *
          hurwitzLerchZeta (Complex.exp (4 * Complex.I * (π : ℂ) * (q : ℂ) / 3) * z) s a +
        (3 : ℂ) ^ (1 - s) * z ^ 2 * hurwitzLerchZeta (z ^ 3) s ((a + 2) / 3) := by
  let q₀ : ℕ := (q % 3).toNat
  have hmod_nonneg : 0 ≤ q % 3 := Int.emod_nonneg q (by decide)
  have hq_eq : q = 3 * (q / 3) + (q₀ : ℤ) := by
    have hdiv : 3 * (q / 3) + q % 3 = q := Int.mul_ediv_add_emod q 3
    have htoNat : ((q % 3).toNat : ℤ) = q % 3 := Int.toNat_of_nonneg hmod_nonneg
    dsimp only [q₀]
    omega
  have hq₀ : ¬ 3 ∣ q₀ := by
    rintro ⟨m, hm⟩
    apply hq
    refine ⟨q / 3 + (m : ℤ), ?_⟩
    omega
  have hq_cast : (q : ℂ) = 3 * ((q / 3 : ℤ) : ℂ) + (q₀ : ℂ) := by
    exact_mod_cast hq_eq
  have hexp1 :
      Complex.exp (2 * Complex.I * (π : ℂ) * (q : ℂ) / 3) =
        Complex.exp (2 * Complex.I * (π : ℂ) * (q₀ : ℂ) / 3) := by
    have harg :
        2 * Complex.I * (π : ℂ) * (q : ℂ) / 3 =
          ((q / 3 : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) +
            2 * Complex.I * (π : ℂ) * (q₀ : ℂ) / 3 := by
      rw [hq_cast]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hexp2 :
      Complex.exp (4 * Complex.I * (π : ℂ) * (q : ℂ) / 3) =
        Complex.exp (4 * Complex.I * (π : ℂ) * (q₀ : ℂ) / 3) := by
    have harg :
        4 * Complex.I * (π : ℂ) * (q : ℂ) / 3 =
          ((2 * (q / 3) : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) +
            4 * Complex.I * (π : ℂ) * (q₀ : ℂ) / 3 := by
      rw [hq_cast]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp1, hexp2]
  exact example_three_step_recurrence_nat hq₀ z s a hconv ha

end Papers.arxiv_2204_03821


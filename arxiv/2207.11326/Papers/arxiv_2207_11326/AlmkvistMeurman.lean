module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "On the Almkvist-Meurman
   theorem for Bernoulli polynomials", arXiv:2207.11326, https://arxiv.org/abs/2207.11326.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11326.HurwitzSeries
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.NumberTheory.Bernoulli

/-!
# The Almkvist--Meurman Theorem and Vandiver's Theorem

This module formalizes the core results on the Almkvist--Meurman polynomials
$M_n(h, k) = k^n (B_n(h/k) - B_n)$ and Vandiver's congruence for Bernoulli polynomials from
`main.tex` (Section 1):

* the polynomial definition $M_n(h, k) = \sum_{i=0}^{n-1} \binom{n}{i} B_i h^{n-i} k^i$,
  special values, and identification with $k^n (B_n(h/k) - B_n)$ for $k \neq 0$;
* the exponential generating function identity
  $\sum_{n=0}^\infty M_n(h, k) \frac{x^n}{n!} = k x \frac{e^{hx} - 1}{e^{kx} - 1}$;
* Gessel's formal Hurwitz series proof of the Almkvist--Meurman integrality theorem via the
  logarithmic expansion of $k x \frac{e^x - 1}{e^{kx} - 1}$ in terms of Stirling generating
  series $(e^x - 1)^j / j!$ and exponential geometric quotients $(e^{kx} - 1) / (e^x - 1)$;
* Vandiver's theorem characterizing the fractional part of $k^n B_n(h/k)$ for even and odd $n$,
  and the deduction of the Almkvist--Meurman theorem from Vandiver's theorem.

## Main declarations

- `almkvistMeurman`, `almkvistMeurman_eq_mul_bernoulli_sub`, `almkvistMeurman_int_div`:
  the Almkvist--Meurman polynomial $M_n(h, k)$ and its Bernoulli polynomial representation
- `almkvistMeurmanSeries`, `almkvistMeurmanSeries_mul_exp_sub_one`:
  the exponential generating series of $M_n(h, k)$ and its functional equation
- `amLogPartialSum`, `isHurwitzSeries_amLogPartialSum`:
  partial sums of Gessel's logarithmic expansion and their Hurwitz integrality
- `isHurwitzSeries_almkvistMeurmanSeries_one`, `isHurwitzSeries_almkvistMeurmanSeries`,
  `almkvistMeurman_mem_range_intCast`, `almkvistMeurman_bernoulli_mem_range_intCast`:
  the Almkvist--Meurman theorem proved via Hurwitz series
- `mem_vandiverPrimes_iff`, `vandiver_bernoulli_even`, `vandiver_bernoulli_even_eq`,
  `vandiver_bernoulli_odd`, `almkvistMeurman_of_vandiver`:
  Vandiver's theorem for Bernoulli polynomials and its deduction of Almkvist--Meurman integrality

## Source correspondence

- `main.tex`, Section 1, Eq. `(2)` (, lines 94–98):
  `almkvistMeurman`, `almkvistMeurman_eq_mul_bernoulli_sub`, `almkvistMeurman_int_div`
- `main.tex`, Section 1, Vandiver's theorem and Eq. `(3)`
  (, lines 107–119):
  `mem_vandiverPrimes_iff`, `vandiver_bernoulli_even`, `vandiver_bernoulli_even_eq`,
  `vandiver_bernoulli_odd_of_ne_one_or_even`, `vandiver_bernoulli_one_of_odd`,
  `vandiver_bernoulli_odd`, `almkvistMeurman_of_vandiver`
- `main.tex`, Section 1, Eq. `(4)` (,
  lines 133–139):
  `almkvistMeurmanSeries`, `almkvistMeurmanSeries_mul_exp_sub_one`
- `main.tex`, Section 1, Theorem 1 (, lines 141–144):
  `almkvistMeurman_mem_range_intCast`, `almkvistMeurman_bernoulli_mem_range_intCast`
- `main.tex`, Section 1, Eq. `(5)` (, lines 163–172):
  `amLogPartialSum`, `isHurwitzSeries_amLogPartialSum`,
  `isHurwitzSeries_almkvistMeurmanSeries_one`, `isHurwitzSeries_almkvistMeurmanSeries`

## Formalization Notes

In `main.tex` (Section 1, introduction), the displayed binomial
expansion of $M_n(h,k)$ swaps the exponents on $h$ and $k$ (`h^i k^{n-i}` instead of
`h^{n-i} k^i`); we formalize the mathematically intended expansion matching $k^n(B_n(h/k) - B_n)$.
-/

@[expose] public section

namespace Papers.arxiv_2207_11326

open Finset PowerSeries

/-! ### The Almkvist--Meurman polynomials -/

/-- The $n$-th Almkvist--Meurman polynomial
$$M_n(h, k) = \sum_{i=0}^{n-1} \binom{n}{i} B_i h^{n-i} k^i \in \mathbb{Q},$$
which agrees with $k^n (B_n(h/k) - B_n)$ for $k \neq 0$ and extends polynomially to $k = 0$. -/
def almkvistMeurman (n : ℕ) (h k : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, (n.choose i : ℚ) * bernoulli i * h ^ (n - i) * k ^ i

/-- Definitional expansion of `almkvistMeurman`. -/
theorem almkvistMeurman_def (n : ℕ) (h k : ℚ) :
    almkvistMeurman n h k =
      ∑ i ∈ Finset.range n, (n.choose i : ℚ) * bernoulli i * h ^ (n - i) * k ^ i :=
  rfl

/-- Base case $M_0(h, k) = 0$. -/
@[simp]
theorem almkvistMeurman_zero (h k : ℚ) : almkvistMeurman 0 h k = 0 := by
  simp [almkvistMeurman]

/-- First-degree value $M_1(h, k) = h$. -/
@[simp]
theorem almkvistMeurman_one (h k : ℚ) : almkvistMeurman 1 h k = h := by
  simp [almkvistMeurman]

/-- For $k \neq 0$, the Almkvist--Meurman polynomial satisfies
$M_n(h, k) = k^n (B_n(h/k) - B_n)$. -/
theorem almkvistMeurman_eq_mul_bernoulli_sub (n : ℕ) {h k : ℚ} (hk : k ≠ 0) :
    almkvistMeurman n h k = k ^ n * ((Polynomial.bernoulli n).eval (h / k) - bernoulli n) := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, Finset.sum_range_succ]
  simp only [Polynomial.eval_monomial, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, add_sub_cancel_right]
  rw [Finset.mul_sum, almkvistMeurman]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
  have hpow : k ^ n = k ^ i * k ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  rw [div_pow, hpow]
  have hkne : k ^ (n - i) ≠ 0 := pow_ne_zero _ hk
  field_simp [hkne]

/-- Integer-argument specialization of `almkvistMeurman_eq_mul_bernoulli_sub`. -/
theorem almkvistMeurman_int_div (n : ℕ) {h k : ℤ} (hk : k ≠ 0) :
    almkvistMeurman n h k =
      (k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n) :=
  almkvistMeurman_eq_mul_bernoulli_sub n (Int.cast_ne_zero.mpr hk)

/-! ### Exponential generating function -/

/-- The exponential generating series
$\sum_{n=0}^\infty M_n(h, k) \frac{X^n}{n!} \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def almkvistMeurmanSeries (h k : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ almkvistMeurman n h k / (n.factorial : ℚ)

/-- Coefficient formula for `almkvistMeurmanSeries`. -/
@[simp]
theorem coeff_almkvistMeurmanSeries (h k : ℚ) (n : ℕ) :
    PowerSeries.coeff n (almkvistMeurmanSeries h k) =
      almkvistMeurman n h k / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Exponential coefficient formula for `almkvistMeurmanSeries`. -/
theorem factorial_mul_coeff_almkvistMeurmanSeries (h k : ℚ) (n : ℕ) :
    PowerSeries.coeff n (almkvistMeurmanSeries h k) * (n.factorial : ℚ) =
      almkvistMeurman n h k := by
  rw [coeff_almkvistMeurmanSeries,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma rescale_X (c : ℚ) :
    PowerSeries.rescale c (PowerSeries.X : PowerSeries ℚ) = c • PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_rescale, map_smul, smul_eq_mul, PowerSeries.coeff_X]
  split_ifs with hn
  · subst hn; simp
  · simp

private lemma rescale_rescale_exp (a b : ℚ) :
    PowerSeries.rescale a (PowerSeries.rescale b (PowerSeries.exp ℚ)) =
      PowerSeries.rescale (a * b) (PowerSeries.exp ℚ) := by
  ext n
  simp only [PowerSeries.coeff_rescale, mul_pow, mul_assoc]

/-- The exponential generating function identity for the Almkvist--Meurman polynomials:
$$\left(\sum_{n=0}^\infty M_n(h, k) \frac{X^n}{n!}\right) (e^{kX} - 1) = k X (e^{hX} - 1).$$ -/
theorem almkvistMeurmanSeries_mul_exp_sub_one (h k : ℚ) :
    almkvistMeurmanSeries h k * (PowerSeries.rescale k (PowerSeries.exp ℚ) - 1) =
      (k • PowerSeries.X) * (PowerSeries.rescale h (PowerSeries.exp ℚ) - 1) := by
  by_cases hk : k = 0
  · subst hk
    simp [PowerSeries.constantCoeff_exp]
  · let B : ℚ → PowerSeries ℚ := fun t ↦
      PowerSeries.mk fun n ↦
        Polynomial.aeval t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)
    have hseries : almkvistMeurmanSeries h k =
        PowerSeries.rescale k (B (h / k)) - PowerSeries.rescale k (B 0) := by
      ext n
      rw [coeff_almkvistMeurmanSeries, almkvistMeurman_eq_mul_bernoulli_sub n hk, map_sub,
        PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
      simp only [B, PowerSeries.coeff_mk, map_smul, Polynomial.coe_aeval_eq_eval,
        Polynomial.bernoulli_eval_zero, smul_eq_mul]
      ring
    have hgf1 := congr_arg (PowerSeries.rescale k)
      (Polynomial.bernoulli_generating_function (A := ℚ) (h / k))
    have hgf0 := congr_arg (PowerSeries.rescale k)
      (Polynomial.bernoulli_generating_function (A := ℚ) (0 : ℚ))
    simp only [map_mul, map_sub, map_one, rescale_X, rescale_rescale_exp,
      mul_div_cancel₀ _ hk, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp] at hgf1 hgf0
    rw [hseries, sub_mul, hgf1, hgf0, mul_one, mul_sub, mul_one]

/-! ### Gessel's generating-function proof of the Almkvist--Meurman theorem -/

/-- The $N$-th partial sum
$$\sum_{j=1}^N (-1)^{j-1} (j - 1)! \, \frac{(e^X - 1)^j}{j!}
  \left(\frac{e^{kX} - 1}{e^X - 1}\right)^{j-1}$$
of Gessel's logarithmic expansion for $k X \frac{e^X - 1}{e^{kX} - 1}$. -/
noncomputable def amLogPartialSum (k : ℤ) (N : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.Icc 1 N,
    ((-1 : ℚ) ^ (j - 1) * ((j - 1).factorial : ℚ)) •
      (PowerSeries.stirlingSecondPow ℚ j * expQuotInt k ^ (j - 1))

/-- Every partial sum `amLogPartialSum k N` is a Hurwitz series. -/
theorem isHurwitzSeries_amLogPartialSum (k : ℤ) (N : ℕ) :
    IsHurwitzSeries (amLogPartialSum k N) := by
  refine IsHurwitzSeries.sum _ fun j _ ↦ ?_
  have hprod : IsHurwitzSeries (PowerSeries.stirlingSecondPow ℚ j * expQuotInt k ^ (j - 1)) :=
    (isHurwitzSeries_stirlingSecondPow j).mul ((isHurwitzSeries_expQuotInt k).pow (j - 1))
  have hsmul := hprod.zsmul ((-1 : ℤ) ^ (j - 1) * ((j - 1).factorial : ℤ))
  simpa using hsmul

private lemma derivative_rescale_exp (c : ℚ) :
    d⁄dX (PowerSeries.rescale c (PowerSeries.exp ℚ)) =
      c • PowerSeries.rescale c (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_smul, smul_eq_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ']
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfac]

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℚ}
    (hf0 : PowerSeries.constantCoeff f = 0) :
    ∀ {N m : ℕ}, m < N → PowerSeries.coeff m (f ^ N) = 0
  | 0, _, hm => by omega
  | N + 1, 0, _ => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hf0, zero_pow (Nat.succ_ne_zero N)]
  | N + 1, m + 1, hm => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with h1 | h1
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul]
    · have hp2 : p.2 < N := by omega
      rw [coeff_pow_eq_zero_of_lt hf0 hp2, mul_zero]

private lemma amLogPartialSum_mul_rescale_exp_sub_one (k : ℤ) (N : ℕ) :
    amLogPartialSum k N * (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) =
      (∑ j ∈ Finset.Icc 1 N,
        ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) •
          (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) ^ j) *
        (PowerSeries.exp ℚ - 1) := by
  set u₁ : PowerSeries ℚ := PowerSeries.exp ℚ - 1
  set uk : PowerSeries ℚ := PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1
  have huk : expQuotInt k * u₁ = uk := expQuotInt_mul_exp_sub_one k
  rw [amLogPartialSum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel]
  rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hfac_eq : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm_fac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hcoeff : ((-1 : ℚ) ^ m * (m.factorial : ℚ)) * (1 / ((m + 1).factorial : ℚ)) =
      (-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ) := by
    rw [hfac_eq]
    field_simp [hm_fac, hm1]
  have hpow_eq : u₁ ^ (m + 1) * expQuotInt k ^ m * uk = uk ^ (m + 1) * u₁ := by
    calc u₁ ^ (m + 1) * expQuotInt k ^ m * uk
        = (u₁ ^ m * u₁) * expQuotInt k ^ m * (expQuotInt k * u₁) := by
          rw [pow_succ, huk]
      _ = ((expQuotInt k * u₁) ^ m * (expQuotInt k * u₁)) * u₁ := by
          rw [mul_pow]; ring
      _ = uk ^ (m + 1) * u₁ := by
          rw [huk, ← pow_succ]
  change ((-1 : ℚ) ^ m * (m.factorial : ℚ)) •
      ((1 / ((m + 1).factorial : ℚ)) • u₁ ^ (m + 1) * expQuotInt k ^ m) * uk =
    ((-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) • uk ^ (m + 1) * u₁
  rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← smul_assoc,
    smul_eq_mul, hcoeff, hpow_eq, smul_mul_assoc]

private lemma coeff_amLogPartialSum_mul_eq (k : ℤ) (N : ℕ) {n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n
        (amLogPartialSum k N * (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1)) =
      PowerSeries.coeff n (((k : ℚ) • PowerSeries.X) * (PowerSeries.exp ℚ - 1)) := by
  set uk : PowerSeries ℚ := PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1
  set L : PowerSeries ℚ := ∑ j ∈ Finset.Icc 1 N, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) • uk ^ j
  have huk0 : PowerSeries.constantCoeff uk = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_exp]
    norm_num
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    simp only [L, map_sum, PowerSeries.constantCoeff_smul, map_pow, huk0, smul_eq_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [zero_pow (by omega), mul_zero]
  have hduk : d⁄dX uk = (k : ℚ) • (uk + 1) := by
    have hsub : uk + 1 = PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) := by
      simp [uk]
    rw [hsub]
    simpa [uk, map_sub] using derivative_rescale_exp (k : ℚ)
  have hdL : d⁄dX L = (k : ℚ) • (1 - (-uk) ^ N) := by
    have hreindex : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) • uk ^ j =
        ∑ m ∈ Finset.range M, ((-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) • uk ^ (m + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 d), Finset.sum_range_succ, ih]
        simp
    rw [show L = ∑ j ∈ Finset.Icc 1 N, ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) • uk ^ j from rfl,
      hreindex N, map_sum]
    have hterm : ∀ m ∈ Finset.range N,
        d⁄dX (((-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) • uk ^ (m + 1)) =
          (k : ℚ) • ((-uk) ^ m - (-uk) ^ (m + 1)) := by
      intro m _
      rw [Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel, hduk]
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hc1 : (((m + 1 : ℕ) : PowerSeries ℚ) * uk ^ m) =
          PowerSeries.C (((m + 1 : ℕ) : ℚ)) * uk ^ m := by
        rw [map_natCast]
      rw [hc1]
      simp only [PowerSeries.smul_eq_C_mul]
      have hcancel : PowerSeries.C ((-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) *
          PowerSeries.C (((m + 1 : ℕ) : ℚ)) = (-1 : PowerSeries ℚ) ^ m := by
        rw [← map_mul, div_mul_cancel₀ _ hm1, map_pow, map_neg, map_one]
      calc PowerSeries.C ((-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) *
              (PowerSeries.C (((m + 1 : ℕ) : ℚ)) * uk ^ m * (PowerSeries.C (k : ℚ) * (uk + 1)))
          = (PowerSeries.C ((-1 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) *
              PowerSeries.C (((m + 1 : ℕ) : ℚ))) *
              (PowerSeries.C (k : ℚ) * (uk ^ m * (uk + 1))) := by ring
        _ = (-1 : PowerSeries ℚ) ^ m * (PowerSeries.C (k : ℚ) * (uk ^ m * (uk + 1))) := by
            rw [hcancel]
        _ = PowerSeries.C (k : ℚ) * ((-uk) ^ m - (-uk) ^ (m + 1)) := by
            rw [neg_eq_neg_one_mul uk, mul_pow, mul_pow, pow_succ]
            ring
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_range_sub' (fun m ↦ (-uk) ^ m) N,
      pow_zero]
  have hdiff_coeff : ∀ r ≤ N, PowerSeries.coeff r (L - (k : ℚ) • PowerSeries.X) = 0 := by
    intro r hr
    cases r with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, hL0, PowerSeries.constantCoeff_smul,
        PowerSeries.constantCoeff_X, smul_zero, sub_zero]
    | succ m =>
      have hmN : m < N := Nat.lt_of_succ_le hr
      have hderiv_m : PowerSeries.coeff m (d⁄dX (L - (k : ℚ) • PowerSeries.X)) = 0 := by
        have hdX : d⁄dX ((k : ℚ) • (PowerSeries.X : PowerSeries ℚ)) = (k : ℚ) • 1 := by
          rw [Derivation.map_smul, PowerSeries.derivative_X]
        rw [map_sub, hdL, hdX, ← smul_sub, sub_sub_cancel_left, map_smul, map_neg,
          coeff_pow_eq_zero_of_lt (by simp [huk0]) hmN, neg_zero, smul_zero]
      rw [PowerSeries.coeff_derivative] at hderiv_m
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hderiv_m).resolve_right hm1
  rw [amLogPartialSum_mul_rescale_exp_sub_one, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≤ N := le_trans (Finset.mem_antidiagonal.mp hp ▸ Nat.le_add_right p.1 p.2) hn
  have hsub0 := hdiff_coeff p.1 hp1
  rw [map_sub] at hsub0
  rw [sub_eq_zero.mp hsub0]

private lemma coeff_eq_zero_of_mul_rescale_exp_sub_one {g : PowerSeries ℚ} {k : ℤ}
    (hk : k ≠ 0) {N : ℕ}
    (h : ∀ m ≤ N + 1,
      PowerSeries.coeff m (g * (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1)) = 0) :
    ∀ m ≤ N, PowerSeries.coeff m g = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hmul : PowerSeries.coeff (m + 1)
        (g * (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1)) = 0 :=
      h (m + 1) (Nat.add_le_add_right hm 1)
    rw [PowerSeries.coeff_mul] at hmul
    have hmem : (m, 1) ∈ Finset.antidiagonal (m + 1) := Finset.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem] at hmul
    have hrest : ∑ p ∈ (Finset.antidiagonal (m + 1)).erase (m, 1),
        PowerSeries.coeff p.1 g *
          PowerSeries.coeff p.2 (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_mem⟩
      have hp_eq : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp_mem
      rcases eq_or_ne p.2 0 with h2 | h2
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one,
          ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
          one_mul, PowerSeries.coeff_exp]
        norm_num
      · have hp2_ne1 : p.2 ≠ 1 := by
          intro h21
          apply hp_ne
          ext
          · omega
          · exact h21
        have hp1_lt : p.1 < m := by omega
        rw [ih p.1 hp1_lt (le_of_lt (lt_of_lt_of_le hp1_lt hm)), zero_mul]
    rw [hrest, add_zero] at hmul
    have hc1 : PowerSeries.coeff 1 (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) =
        (k : ℚ) := by
      simp [PowerSeries.coeff_exp]
    rw [hc1] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (Int.cast_ne_zero.mpr hk)

/-- The specialized series
$\sum_{n=0}^\infty M_n(1, k) \frac{X^n}{n!} = k X \frac{e^X - 1}{e^{kX} - 1}$
is a Hurwitz series for every nonzero integer $k$. -/
theorem isHurwitzSeries_almkvistMeurmanSeries_one (k : ℤ) (hk : k ≠ 0) :
    IsHurwitzSeries (almkvistMeurmanSeries 1 k) := by
  intro n
  have hgf : almkvistMeurmanSeries 1 k *
      (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) =
      ((k : ℚ) • PowerSeries.X) * (PowerSeries.exp ℚ - 1) := by
    simpa [PowerSeries.rescale_one] using almkvistMeurmanSeries_mul_exp_sub_one 1 (k : ℚ)
  have hdiff : ∀ m ≤ n + 1, PowerSeries.coeff m
      ((almkvistMeurmanSeries 1 k - amLogPartialSum k (n + 1)) *
        (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1)) = 0 := by
    intro m hm
    rw [sub_mul, map_sub, hgf, coeff_amLogPartialSum_mul_eq k (n + 1) hm, sub_self]
  have hcoeff := coeff_eq_zero_of_mul_rescale_exp_sub_one hk hdiff n (le_refl n)
  rw [map_sub, sub_eq_zero] at hcoeff
  rw [hcoeff]
  exact isHurwitzSeries_amLogPartialSum k (n + 1) n

/-- For all integers $h, k$ with $k \neq 0$, the Almkvist--Meurman generating series
$\sum_{n=0}^\infty M_n(h, k) \frac{X^n}{n!}$ is a Hurwitz series. -/
theorem isHurwitzSeries_almkvistMeurmanSeries (h k : ℤ) (hk : k ≠ 0) :
    IsHurwitzSeries (almkvistMeurmanSeries h k) := by
  have hgf1 : almkvistMeurmanSeries 1 k *
      (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) =
      ((k : ℚ) • PowerSeries.X) * (PowerSeries.exp ℚ - 1) := by
    simpa [PowerSeries.rescale_one] using almkvistMeurmanSeries_mul_exp_sub_one 1 (k : ℚ)
  have hprod : (almkvistMeurmanSeries h k - almkvistMeurmanSeries 1 k * expQuotInt h) *
      (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) = 0 := by
    calc (almkvistMeurmanSeries h k - almkvistMeurmanSeries 1 k * expQuotInt h) *
          (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1)
        = almkvistMeurmanSeries h k * (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1) -
            (almkvistMeurmanSeries 1 k * (PowerSeries.rescale (k : ℚ) (PowerSeries.exp ℚ) - 1)) *
              expQuotInt h := by ring
      _ = ((k : ℚ) • PowerSeries.X) * (PowerSeries.rescale (h : ℚ) (PowerSeries.exp ℚ) - 1) -
            (((k : ℚ) • PowerSeries.X) * (PowerSeries.exp ℚ - 1)) * expQuotInt h := by
          rw [almkvistMeurmanSeries_mul_exp_sub_one (h : ℚ) (k : ℚ), hgf1]
      _ = ((k : ℚ) • PowerSeries.X) *
            ((PowerSeries.rescale (h : ℚ) (PowerSeries.exp ℚ) - 1) -
              expQuotInt h * (PowerSeries.exp ℚ - 1)) := by ring
      _ = 0 := by rw [expQuotInt_mul_exp_sub_one h, sub_self, mul_zero]
  have heq : almkvistMeurmanSeries h k = almkvistMeurmanSeries 1 k * expQuotInt h := by
    ext n
    have hn := coeff_eq_zero_of_mul_rescale_exp_sub_one hk
      (fun m _ ↦ by rw [hprod, map_zero]) n (le_refl n)
    rw [map_sub, sub_eq_zero] at hn
    exact hn
  rw [heq]
  exact (isHurwitzSeries_almkvistMeurmanSeries_one k hk).mul (isHurwitzSeries_expQuotInt h)

/-- The Almkvist--Meurman theorem: for all integers $h, k$ with $k \neq 0$ and every
$n \in \mathbb{N}$, $M_n(h, k)$ is an integer. -/
theorem almkvistMeurman_mem_range_intCast (n : ℕ) {h k : ℤ} (hk : k ≠ 0) :
    almkvistMeurman n h k ∈ Set.range Int.cast := by
  rcases isHurwitzSeries_almkvistMeurmanSeries h k hk n with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [← hz, factorial_mul_coeff_almkvistMeurmanSeries]

/-- The Almkvist--Meurman theorem stated directly in terms of Bernoulli polynomials:
$k^n (B_n(h/k) - B_n) \in \mathbb{Z}$ for all integers $h, k$ with $k \neq 0$. -/
theorem almkvistMeurman_bernoulli_mem_range_intCast (n : ℕ) (h k : ℤ) (hk : k ≠ 0) :
    (k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n) ∈
      Set.range Int.cast := by
  rw [← almkvistMeurman_int_div n hk]
  exact almkvistMeurman_mem_range_intCast n hk

/-! ### Vandiver's theorem -/

private lemma pow_div_prime_mem_range_intCast_of_dvd {k : ℤ} {p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hpk : (p : ℤ) ∣ k) :
    (k : ℚ) ^ (2 * m) * ((1 : ℚ) / p) ∈ Set.range Int.cast := by
  rcases hpk with ⟨c, rfl⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hm_eq : 2 * m = (2 * m - 1) + 1 := by omega
  refine ⟨(p : ℤ) ^ (2 * m - 1) * c ^ (2 * m), ?_⟩
  have hmul : (((p : ℤ) ^ (2 * m - 1) * c ^ (2 * m) : ℤ) : ℚ) * (p : ℚ) =
      (((p : ℤ) * c : ℤ) : ℚ) ^ (2 * m) := by
    calc (((p : ℤ) ^ (2 * m - 1) * c ^ (2 * m) : ℤ) : ℚ) * (p : ℚ)
        = ((p : ℚ) ^ (2 * m - 1) * (p : ℚ)) * (c : ℚ) ^ (2 * m) := by
          push_cast
          ring
      _ = (p : ℚ) ^ (2 * m) * (c : ℚ) ^ (2 * m) := by
          rw [← pow_succ, ← hm_eq]
      _ = (((p : ℤ) * c : ℤ) : ℚ) ^ (2 * m) := by
          push_cast
          ring
  rw [← hmul]
  field_simp [hp0]

private lemma pow_div_prime_sub_inv_mem_range_intCast_of_not_dvd {k : ℤ} {p m : ℕ}
    (hp : p.Prime) (hpm : p - 1 ∣ 2 * m) (hpk : ¬ ((p : ℤ) ∣ k)) :
    (k : ℚ) ^ (2 * m) * ((1 : ℚ) / p) - (1 : ℚ) / p ∈ Set.range Int.cast := by
  have : Fact p.Prime := ⟨hp⟩
  have hk_zmod : (k : ZMod p) ≠ 0 := by
    intro h0
    exact hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0)
  have hflt : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hk_zmod
  rcases hpm with ⟨q, hq⟩
  have hpow1 : (k : ZMod p) ^ (2 * m) = 1 := by
    rw [hq, pow_mul, hflt, one_pow]
  have hdvd : (p : ℤ) ∣ k ^ (2 * m) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one,
      hpow1, sub_self]
  rcases hdvd with ⟨w, hw⟩
  have hw' : (k : ℚ) ^ (2 * m) - 1 = (p : ℚ) * (w : ℚ) := by exact_mod_cast hw
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨w, ?_⟩
  calc (w : ℚ) = ((p : ℚ) * (w : ℚ)) / (p : ℚ) := by field_simp [hp0]
    _ = ((k : ℚ) ^ (2 * m) - 1) / (p : ℚ) := by rw [← hw']
    _ = (k : ℚ) ^ (2 * m) * ((1 : ℚ) / p) - (1 : ℚ) / p := by ring

/-- Vandiver's theorem for even positive index $n = 2 m$: for all integers $h, k$ with $k \neq 0$
and $m \ge 1$,
$$k^{2m} B_{2m}(h/k) + \sum_{\substack{p \text{ prime} \\ p - 1 \mid 2m,\; p \nmid k}} \frac{1}{p}
  \in \mathbb{Z}.$$ -/
theorem vandiver_bernoulli_even (h k : ℤ) (hk : k ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (k : ℚ) ^ (2 * m) * (Polynomial.bernoulli (2 * m)).eval ((h : ℚ) / k) +
      ∑ p ∈ (Finset.range (2 * m + 2)).filter
        (fun p : ℕ ↦ p.Prime ∧ p - 1 ∣ 2 * m ∧ ¬ ((p : ℤ) ∣ k)), (1 : ℚ) / p ∈
      Set.range Int.cast := by
  set S : Finset ℕ := (Finset.range (2 * m + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * m)
  set S₁ : Finset ℕ := S.filter (fun p ↦ (p : ℤ) ∣ k)
  set S₂ : Finset ℕ := S.filter (fun p ↦ ¬ ((p : ℤ) ∣ k))
  have hS₂_eq : (Finset.range (2 * m + 2)).filter
      (fun p : ℕ ↦ p.Prime ∧ p - 1 ∣ 2 * m ∧ ¬ ((p : ℤ) ∣ k)) = S₂ := by
    ext p
    simp only [S₂, S, Finset.mem_filter]
    tauto
  rw [hS₂_eq]
  rcases Bernoulli.vonStaudt_clausen m with ⟨z₀, hz₀⟩
  have hsplit : ∑ p ∈ S, (1 : ℚ) / p =
      (∑ p ∈ S₁, (1 : ℚ) / p) + (∑ p ∈ S₂, (1 : ℚ) / p) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p ↦ (p : ℤ) ∣ k) (fun p ↦ (1 : ℚ) / p)).symm
  have hsum1 : ∃ z₁ : ℤ,
      ∑ p ∈ S₁, (k : ℚ) ^ (2 * m) * ((1 : ℚ) / p) = (z₁ : ℚ) := by
    have hmem : ∀ p ∈ S₁, (k : ℚ) ^ (2 * m) * ((1 : ℚ) / p) ∈ Set.range Int.cast := by
      intro p hp
      simp only [S₁, S, Finset.mem_filter] at hp
      exact pow_div_prime_mem_range_intCast_of_dvd hp.1.2.1 hm hp.2
    choose c hc using hmem
    refine ⟨∑ p ∈ S₁.attach, c p.1 p.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun p _ ↦ (hc p.1 p.2).symm
  have hsum2 : ∃ z₂ : ℤ,
      ∑ p ∈ S₂, (k : ℚ) ^ (2 * m) * ((1 : ℚ) / p) - ∑ p ∈ S₂, (1 : ℚ) / p = (z₂ : ℚ) := by
    have hmem : ∀ p ∈ S₂,
        (k : ℚ) ^ (2 * m) * ((1 : ℚ) / p) - (1 : ℚ) / p ∈ Set.range Int.cast := by
      intro p hp
      simp only [S₂, S, Finset.mem_filter] at hp
      exact pow_div_prime_sub_inv_mem_range_intCast_of_not_dvd hp.1.2.1 hp.1.2.2 hp.2
    choose c hc using hmem
    refine ⟨∑ p ∈ S₂.attach, c p.1 p.2, ?_⟩
    rw [← Finset.sum_sub_distrib, Int.cast_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun p _ ↦ (hc p.1 p.2).symm
  rcases hsum1 with ⟨z₁, hz₁⟩
  rcases hsum2 with ⟨z₂, hz₂⟩
  rcases almkvistMeurman_bernoulli_mem_range_intCast (2 * m) h k hk with ⟨z₃, hz₃⟩
  have hvs_scaled : (k : ℚ) ^ (2 * m) * bernoulli (2 * m) +
      ∑ p ∈ S₂, (1 : ℚ) / p = ((k ^ (2 * m) * z₀ - z₁ - z₂ : ℤ) : ℚ) := by
    have hmul := congr_arg (fun x : ℚ ↦ (k : ℚ) ^ (2 * m) * x) hz₀
    rw [mul_add, hsplit, mul_add, Finset.mul_sum, Finset.mul_sum, hz₁] at hmul
    push_cast
    linarith
  rw [mul_sub] at hz₃
  push_cast at hvs_scaled
  refine ⟨z₃ + (k ^ (2 * m) * z₀ - z₁ - z₂), ?_⟩
  push_cast
  linarith

/-- The finite filter over `Finset.range (n + 2)` captures all primes $p$ with $p - 1 \mid n$
and $p \nmid k$ whenever $n > 0$. -/
theorem mem_vandiverPrimes_iff {n : ℕ} (hn : 0 < n) (k : ℤ) (p : ℕ) :
    p ∈ (Finset.range (n + 2)).filter
        (fun p : ℕ ↦ p.Prime ∧ p - 1 ∣ n ∧ ¬ ((p : ℤ) ∣ k)) ↔
      p.Prime ∧ p - 1 ∣ n ∧ ¬ ((p : ℤ) ∣ k) := by
  rw [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, hdvd, _⟩
  have hle : p - 1 ≤ n := Nat.le_of_dvd hn hdvd
  omega

/-- Vandiver's congruence for positive even $n$: for all integers $h, k$ with $k \neq 0$ and
every positive even $n \in \mathbb{N}$, there exists $G \in \mathbb{Z}$ such that
$$k^n B_n(h/k) =
  G - \sum_{\substack{p \text{ prime} \\ p - 1 \mid n,\; p \nmid k}} \frac{1}{p}.$$ -/
theorem vandiver_bernoulli_even_eq (h k : ℤ) (hk : k ≠ 0) {n : ℕ} (heven : Even n) (hn : 0 < n) :
    ∃ G : ℤ,
      (k : ℚ) ^ n * (Polynomial.bernoulli n).eval ((h : ℚ) / k) =
        (G : ℚ) -
          ∑ p ∈ (Finset.range (n + 2)).filter
            (fun p : ℕ ↦ p.Prime ∧ p - 1 ∣ n ∧ ¬ ((p : ℤ) ∣ k)), (1 : ℚ) / p := by
  rcases heven with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by omega
  have hn_eq : n = 2 * m := by omega
  subst hn_eq
  rcases vandiver_bernoulli_even h k hk hm1 with ⟨G, hG⟩
  exact ⟨G, eq_sub_of_add_eq hG.symm⟩

/-- Vandiver's theorem for odd index $n$ when $n \neq 1$ or $k$ is even:
$k^n B_n(h/k) \in \mathbb{Z}$. -/
theorem vandiver_bernoulli_odd_of_ne_one_or_even (h k : ℤ) (hk : k ≠ 0) {n : ℕ} (hn : Odd n)
    (hcase : n ≠ 1 ∨ Even k) :
    (k : ℚ) ^ n * (Polynomial.bernoulli n).eval ((h : ℚ) / k) ∈ Set.range Int.cast := by
  rcases hcase with hn1 | hk_even
  · have hn_gt : 1 < n := by
      have hn_pos : 0 < n := hn.pos
      omega
    have hb0 : bernoulli n = 0 := bernoulli_eq_zero_of_odd hn hn_gt
    have ham := almkvistMeurman_bernoulli_mem_range_intCast n h k hk
    simpa [hb0] using ham
  · rcases eq_or_ne n 1 with rfl | hn1
    · rcases hk_even with ⟨r, hr⟩
      have hkne : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hk_rat : (k : ℚ) = 2 * (r : ℚ) := by exact_mod_cast (by omega : k = 2 * r)
      refine ⟨h - r, ?_⟩
      simp only [pow_one, Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, inv_eq_one_div]
      rw [mul_sub, mul_div_cancel₀ _ hkne, hk_rat]
      push_cast
      ring
    · have hn_gt : 1 < n := by
        have hn_pos : 0 < n := hn.pos
        omega
      have hb0 : bernoulli n = 0 := bernoulli_eq_zero_of_odd hn hn_gt
      have ham := almkvistMeurman_bernoulli_mem_range_intCast n h k hk
      simpa [hb0] using ham

/-- Vandiver's theorem for $n = 1$ and odd $k$:
$k B_1(h/k) - \frac{1}{2} \in \mathbb{Z}$. -/
theorem vandiver_bernoulli_one_of_odd (h k : ℤ) (hk : k ≠ 0) (hk_odd : Odd k) :
    (k : ℚ) * (Polynomial.bernoulli 1).eval ((h : ℚ) / k) - (1 / 2 : ℚ) ∈ Set.range Int.cast := by
  rcases hk_odd with ⟨r, rfl⟩
  have hkne : (((2 * r + 1 : ℤ) : ℚ)) ≠ 0 := Int.cast_ne_zero.mpr hk
  refine ⟨h - r - 1, ?_⟩
  simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    inv_eq_one_div]
  rw [mul_sub, mul_div_cancel₀ _ hkne]
  push_cast
  ring

/-- Vandiver's theorem for odd index $n$: for integers $h, k$ with $k \neq 0$ and odd $n$,
$k^n B_n(h/k) \in \mathbb{Z}$ unless $n = 1$ and $k$ is odd, in which case
$k B_1(h/k) - \frac{1}{2} \in \mathbb{Z}$. -/
theorem vandiver_bernoulli_odd (h k : ℤ) (hk : k ≠ 0) {n : ℕ} (hn : Odd n) :
    (n ≠ 1 ∨ Even k →
      (k : ℚ) ^ n * (Polynomial.bernoulli n).eval ((h : ℚ) / k) ∈ Set.range Int.cast) ∧
    (n = 1 ∧ Odd k →
      (k : ℚ) * (Polynomial.bernoulli 1).eval ((h : ℚ) / k) - (1 / 2 : ℚ) ∈ Set.range Int.cast) :=
  ⟨fun hcase ↦ vandiver_bernoulli_odd_of_ne_one_or_even h k hk hn hcase,
   fun ⟨hn1, hk_odd⟩ ↦ hn1 ▸ vandiver_bernoulli_one_of_odd h k hk hk_odd⟩

/-- Deduction of the Almkvist--Meurman theorem from Vandiver's theorem: since Vandiver's
theorem shows that the fractional part of $k^n B_n(h/k)$ is independent of $h$, it agrees
with the fractional part of $k^n B_n(0) = k^n B_n$, so $k^n (B_n(h/k) - B_n) \in \mathbb{Z}$. -/
theorem almkvistMeurman_of_vandiver (n : ℕ) {h k : ℤ} (hk : k ≠ 0) :
    (k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n) ∈
      Set.range Int.cast := by
  rcases n.even_or_odd with heven | hodd
  · cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ d =>
      rcases heven with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      have h_eq : d + 1 = 2 * m := by omega
      rw [h_eq]
      rcases vandiver_bernoulli_even h k hk hm1 with ⟨z₁, hz₁⟩
      rcases vandiver_bernoulli_even 0 k hk hm1 with ⟨z₀, hz₀⟩
      simp only [Int.cast_zero, zero_div, Polynomial.bernoulli_eval_zero] at hz₀
      refine ⟨z₁ - z₀, ?_⟩
      push_cast
      linarith
  · rcases eq_or_ne n 1 with rfl | hn1
    · rcases k.even_or_odd with hk_even | hk_odd
      · rcases (vandiver_bernoulli_odd h k hk hodd).1 (Or.inr hk_even) with ⟨z₁, hz₁⟩
        rcases (vandiver_bernoulli_odd 0 k hk hodd).1 (Or.inr hk_even) with ⟨z₀, hz₀⟩
        simp only [Int.cast_zero, zero_div, Polynomial.bernoulli_eval_zero] at hz₀
        refine ⟨z₁ - z₀, ?_⟩
        push_cast
        linarith
      · rcases (vandiver_bernoulli_odd h k hk hodd).2 ⟨rfl, hk_odd⟩ with ⟨z₁, hz₁⟩
        rcases (vandiver_bernoulli_odd 0 k hk hodd).2 ⟨rfl, hk_odd⟩ with ⟨z₀, hz₀⟩
        simp only [Int.cast_zero, zero_div, Polynomial.bernoulli_eval_zero] at hz₀
        refine ⟨z₁ - z₀, ?_⟩
        simp only [pow_one]
        push_cast
        linarith
    · rcases (vandiver_bernoulli_odd h k hk hodd).1 (Or.inl hn1) with ⟨z₁, hz₁⟩
      rcases (vandiver_bernoulli_odd 0 k hk hodd).1 (Or.inl hn1) with ⟨z₀, hz₀⟩
      simp only [Int.cast_zero, zero_div, Polynomial.bernoulli_eval_zero] at hz₀
      refine ⟨z₁ - z₀, ?_⟩
      push_cast
      linarith

end Papers.arxiv_2207_11326

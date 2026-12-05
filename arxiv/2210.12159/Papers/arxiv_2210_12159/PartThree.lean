module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "New binomial Fibonacci sums", arXiv:2210.12159 (arXiv:2210.12159v1),
   https://arxiv.org/abs/2210.12159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2210_12159.Preliminaries

/-!
# Binomial Summation Identities, Part 3: Alternating Two-Variable Sums

This module formalizes Section 5, Lemma 9 (`\label{eq.ag3ooim}`, `main.tex` lines 611–643) of
Kunle Adegoke, Robert Frontczak, and Taras Goy,
*New binomial Fibonacci sums* (`arXiv:2210.12159v1`), verified under standard Lean axioms.

Using the right-half-plane polar representation of `(x + I * y) ^ n` for `0 < x` and `y : ℝ`, we
establish four general alternating even- and odd-index binomial Fibonacci and Lucas summation
formulas in two real variables `x > 0` and `z` expressed via `Real.cos`, `Real.sin`, and
`Real.arctan`, together with counterexamples refuting both the printed prefactors `φ ^ (j * s)` /
`ψ ^ (j * s)` on the two odd-index sine displays and the omission of the positivity hypothesis
`0 < x` across all four Lemma 9 identities.

## Main declarations

In `namespace Papers.arxiv_2210_12159`:
* `sqrt_five_mul_sum_alt_choose_two_mul_intFib`, `sum_alt_choose_two_mul_intLucas`: two-variable
  alternating even-binomial Fibonacci and Lucas cosine identities for `0 < x`.
* `sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib`,
  `sum_alt_choose_two_mul_sub_one_intLucas`: two-variable alternating odd-binomial Fibonacci and
  Lucas sine identities for `0 < x` with repaired prefactors `φ ^ (j * (r + s))` and
  `ψ ^ (j * (r + s))`.
* `sqrt_five_mul_sum_alt_choose_odd_intFib_printed_counterexample`,
  `sum_alt_choose_odd_intLucas_printed_counterexample`: witnesses at
  `j = 1, r = 1, s = 1, n = 1, x = 1, z = 1` (`0 < x`) refuting the printed `φ ^ (j * s)` and
  `ψ ^ (j * s)` prefactors in the odd-binomial sine identities.
* `sqrt_five_mul_sum_alt_choose_two_mul_intFib_neg_x_counterexample`,
  `sum_alt_choose_two_mul_intLucas_neg_x_counterexample`,
  `sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib_neg_x_counterexample`,
  `sum_alt_choose_two_mul_sub_one_intLucas_neg_x_counterexample`: witnesses at `x = -1` refuting
  the omission of `0 < x` in Lemma 9.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`):
* **Section 5, Lemma 9** (`\label{eq.ag3ooim}`,
  lines 611–643): `sqrt_five_mul_sum_alt_choose_two_mul_intFib`,
  `sum_alt_choose_two_mul_intLucas`, `sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib`, and
  `sum_alt_choose_two_mul_sub_one_intLucas` (with `0 < x` and repaired sine prefactors), plus the
  printed-prefactor and `x < 0` counterexamples.

## Formalization Notes

* **Section 5, Lemma 9, third and fourth identities** (`main.tex`, lines 632–633 and 639–640,
  `arXiv:2210.12159v1`): The two unnumbered odd-binomial sine displays print the prefactors
  `α^{js}` and `β^{js}` instead of `α^{j(r+s)}` and `β^{j(r+s)}`. In the proof (`main.tex`,
  line 653), the authors identify `h(z) = z^{s+r} √((x^2 + z^{2r})^n) sin(n arctan(z^r / x))`,
  whose shifted evaluations `h(α^j z)` and `h(β^j z)` yield `φ ^ (j * (r + s))` and
  `ψ ^ (j * (r + s))`. At `j = 1, r = 1, s = 1, n = 1, x = 1, z = 1`, the printed right-hand
  sides evaluate to `√5` and `3` whereas the left-hand sides equal `2 * √5` and `4`
  (`sqrt_five_mul_sum_alt_choose_odd_intFib_printed_counterexample`,
  `sum_alt_choose_odd_intLucas_printed_counterexample`).
* **Section 5, Lemma 9, omitted domain condition `0 < x`** (`main.tex`, lines 611–643,
  `arXiv:2210.12159v1`): Lemma 9 omits the positivity condition `x > 0` needed for
  `arctan (y / x)` to match the argument of `x + I * y` in the polar expansion of `(x + I * y)^n`.
  At `x = -1, z = 0, n = 1, j = 1, r = 1, s = 1`, the two cosine identities give `-√5 ≠ √5` and
  `-1 ≠ 1` (`sqrt_five_mul_sum_alt_choose_two_mul_intFib_neg_x_counterexample`,
  `sum_alt_choose_two_mul_intLucas_neg_x_counterexample`). At
  `x = -1, z = 1, n = 1, j = 1, r = 1, s = 0`, the two repaired sine identities give `√5 ≠ -√5`
  and `3 ≠ -3` (`sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib_neg_x_counterexample`,
  `sum_alt_choose_two_mul_sub_one_intLucas_neg_x_counterexample`).
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

noncomputable section

/-! ### Polar binomial real and imaginary parts on the open right half-plane -/

private lemma sqrt_one_add_div_sq {x : ℝ} (hx : 0 < x) (y : ℝ) :
    √(1 + (y / x) ^ 2) = √(x ^ 2 + y ^ 2) / x := by
  have hxne : x ≠ 0 := hx.ne'
  have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hxne)]
  rw [h1, sqrt_div (by positivity), sqrt_sq hx.le]

private lemma sqrt_sq_add_sq_mul_cos_arctan {x : ℝ} (hx : 0 < x) (y : ℝ) :
    √(x ^ 2 + y ^ 2) * cos (arctan (y / x)) = x := by
  have hρ : √(x ^ 2 + y ^ 2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [cos_arctan, sqrt_one_add_div_sq hx y, one_div_div]
  exact mul_div_cancel₀ x hρ

private lemma sqrt_sq_add_sq_mul_sin_arctan {x : ℝ} (hx : 0 < x) (y : ℝ) :
    √(x ^ 2 + y ^ 2) * sin (arctan (y / x)) = y := by
  have hxne : x ≠ 0 := hx.ne'
  have hρ : √(x ^ 2 + y ^ 2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [sin_arctan, sqrt_one_add_div_sq hx y, div_div_div_cancel_right₀ hxne,
    mul_div_cancel₀ _ hρ]

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = √a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sqrt_mul (pow_nonneg ha n), ih, pow_succ]

private lemma complex_polar_pow (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ((x : ℂ) + Complex.I * (y : ℂ)) ^ n =
      ((√((x ^ 2 + y ^ 2) ^ n) : ℝ) : ℂ) *
        ((cos ((n : ℝ) * arctan (y / x)) : ℂ) +
          Complex.I * (sin ((n : ℝ) * arctan (y / x)) : ℂ)) := by
  rw [sqrt_pow_eq (by positivity) n, Complex.ofReal_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n, ih, pow_succ _ n]
    have hx' : (x : ℂ) = (√(x ^ 2 + y ^ 2) : ℂ) * (cos (arctan (y / x)) : ℂ) := by
      exact_mod_cast (sqrt_sq_add_sq_mul_cos_arctan hx y).symm
    have hy' : (y : ℂ) = (√(x ^ 2 + y ^ 2) : ℂ) * (sin (arctan (y / x)) : ℂ) := by
      exact_mod_cast (sqrt_sq_add_sq_mul_sin_arctan hx y).symm
    have hangle : ((n + 1 : ℕ) : ℝ) * arctan (y / x) =
        (n : ℝ) * arctan (y / x) + arctan (y / x) := by
      push_cast
      ring
    rw [hangle, cos_add, sin_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    conv_lhs => rhs; rw [hx', hy']
    linear_combination
      (√(x ^ 2 + y ^ 2) : ℂ) ^ n * (√(x ^ 2 + y ^ 2) : ℂ) *
        (sin ((n : ℝ) * arctan (y / x)) : ℂ) * (sin (arctan (y / x)) : ℂ) * Complex.I_sq

private lemma complex_I_pow_two_mul (k : ℕ) :
    (Complex.I ^ (2 * k)).re = (-1 : ℝ) ^ k ∧ (Complex.I ^ (2 * k)).im = 0 := by
  rw [pow_mul, Complex.I_sq]
  exact ⟨by exact_mod_cast Complex.ofReal_re ((-1 : ℝ) ^ k),
    by exact_mod_cast Complex.ofReal_im ((-1 : ℝ) ^ k)⟩

private lemma complex_I_pow_two_mul_add_one (k : ℕ) :
    (Complex.I ^ (2 * k + 1)).re = 0 ∧ (Complex.I ^ (2 * k + 1)).im = (-1 : ℝ) ^ k := by
  rw [pow_succ, pow_mul, Complex.I_sq]
  have h : ((-1 : ℂ) ^ k * Complex.I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by norm_cast
  rw [h, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, neg_zero]
  exact ⟨rfl, rfl⟩

private lemma re_term_binomial (n m : ℕ) (x y : ℝ) :
    (((Complex.I * (y : ℂ)) ^ m * (x : ℂ) ^ (n - m) * (n.choose m : ℂ)).re) =
      (n.choose m : ℝ) * x ^ (n - m) * y ^ m * (Complex.I ^ m).re := by
  have h : (Complex.I * (y : ℂ)) ^ m * (x : ℂ) ^ (n - m) * (n.choose m : ℂ) =
      (((n.choose m : ℝ) * x ^ (n - m) * y ^ m : ℝ) : ℂ) * Complex.I ^ m := by
    push_cast
    rw [mul_pow]
    ring
  rw [h, Complex.re_ofReal_mul]

private lemma im_term_binomial (n m : ℕ) (x y : ℝ) :
    (((Complex.I * (y : ℂ)) ^ m * (x : ℂ) ^ (n - m) * (n.choose m : ℂ)).im) =
      (n.choose m : ℝ) * x ^ (n - m) * y ^ m * (Complex.I ^ m).im := by
  have h : (Complex.I * (y : ℂ)) ^ m * (x : ℂ) ^ (n - m) * (n.choose m : ℂ) =
      (((n.choose m : ℝ) * x ^ (n - m) * y ^ m : ℝ) : ℂ) * Complex.I ^ m := by
    push_cast
    rw [mul_pow]
    ring
  rw [h, Complex.im_ofReal_mul]

private lemma sum_alt_choose_two_mul_eq_cos (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * y ^ (2 * k) =
      √((x ^ 2 + y ^ 2) ^ n) * cos ((n : ℝ) * arctan (y / x)) := by
  have hpol := congrArg Complex.re (complex_polar_pow n hx y)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, add_zero, sub_zero] at hpol
  rw [← hpol, add_comm (x : ℂ), add_pow, Complex.re_sum]
  simp_rw [re_term_binomial]
  have hinj : Set.InjOn (fun k : ℕ ↦ 2 * k) (Finset.Icc 0 (n / 2)) := by
    intro a _ b _ h
    dsimp only at h
    omega
  have hsub : (Finset.Icc 0 (n / 2)).image (fun k : ℕ ↦ 2 * k) ⊆ Finset.range (n + 1) := by
    rw [Finset.image_subset_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(complex_I_pow_two_mul k).1]
    ring
  · intro m hm hnot
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      rw [Finset.mem_range] at hm
      exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, by omega⟩, by omega⟩
    · rw [(complex_I_pow_two_mul_add_one k).1, mul_zero]

private lemma sum_alt_choose_two_mul_sub_one_eq_sin (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
          y ^ (2 * k - 1) =
      √((x ^ 2 + y ^ 2) ^ n) * sin ((n : ℝ) * arctan (y / x)) := by
  have hpol := congrArg Complex.im (complex_polar_pow n hx y)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add, add_zero] at hpol
  rw [← hpol, add_comm (x : ℂ), add_pow, Complex.im_sum]
  simp_rw [im_term_binomial]
  have hinj : Set.InjOn (fun k : ℕ ↦ 2 * k - 1) (Finset.Icc 1 ((n + 1) / 2)) := by
    intro a ha b hb h
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    dsimp only at h
    omega
  have hsub :
      (Finset.Icc 1 ((n + 1) / 2)).image (fun k : ℕ ↦ 2 * k - 1) ⊆ Finset.range (n + 1) := by
    rw [Finset.image_subset_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have hnk : n - (2 * k - 1) = n + 1 - 2 * k := by omega
    rw [hnk, show (Complex.I ^ (2 * k - 1)).im = (-1 : ℝ) ^ (k - 1) by
      rw [hk1, (complex_I_pow_two_mul_add_one (k - 1)).2]]
    ring
  · intro m hm hnot
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, (complex_I_pow_two_mul k).2, mul_zero]
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      rw [Finset.mem_range] at hm
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-! ### Section 5, Lemma 9: Two-variable alternating binomial identities -/

private lemma zpow_two_mul_sq_eq (u : ℝ) (q : ℤ) (z : ℝ) :
    (u ^ q * z) ^ 2 = u ^ (2 * q) * z ^ 2 := by
  rw [mul_pow, ← zpow_natCast, ← zpow_mul, show q * ((2 : ℕ) : ℤ) = 2 * q by push_cast; ring]

private lemma even_pow_golden_shift {u : ℝ} (hu : u ≠ 0) (j r s : ℤ) (k : ℕ) (z : ℝ) :
    z ^ (2 * k) * u ^ (j * (2 * r * (k : ℤ) + s)) =
      u ^ (j * s) * (u ^ (j * r) * z) ^ (2 * k) := by
  have hexp : j * (2 * r * (k : ℤ) + s) = j * s + (j * r) * ((2 * k : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hexp, zpow_add₀ hu, zpow_mul _ (j * r), zpow_natCast, mul_pow]
  ring

private lemma odd_pow_golden_shift {u : ℝ} (hu : u ≠ 0) (j r s : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (z : ℝ) :
    z ^ (2 * k - 1) * u ^ (j * (2 * r * (k : ℤ) + s)) =
      u ^ (j * (r + s)) * (u ^ (j * r) * z) ^ (2 * k - 1) := by
  have hkZ : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  have hexp : j * (2 * r * (k : ℤ) + s) = j * (r + s) + (j * r) * ((2 * k - 1 : ℕ) : ℤ) := by
    rw [hkZ]
    ring
  rw [hexp, zpow_add₀ hu, zpow_mul _ (j * r), zpow_natCast, mul_pow]
  ring

/-- For integers `j`, `r`, `s`, a natural number `n`, a positive real `x`, and any real `z`,
scaling the alternating even-binomial Fibonacci sum
`∑ k ∈ Finset.Icc 0 (n / 2), (-1) ^ k * n.choose (2 * k) * x ^ (n - 2 * k) * z ^ (2 * k) *
  Int.fib (j * (2 * r * k + s))`
by `√5` gives the difference of two right-half-plane polar cosine evaluations at `φ ^ (j * r) * z`
and `ψ ^ (j * r) * z`. -/
theorem sqrt_five_mul_sum_alt_choose_two_mul_intFib (j r s : ℤ) (n : ℕ) {x : ℝ} (hx : 0 < x)
    (z : ℝ) :
    √5 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * s) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
          cos ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) -
        ψ ^ (j * s) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
          cos ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hterm (k : ℕ) :
      √5 * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ)) =
        φ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (φ ^ (j * r) * z) ^ (2 * k)) -
          ψ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (ψ ^ (j * r) * z) ^ (2 * k)) := by
    rw [coe_intFib_eq]
    have hφ := even_pow_golden_shift goldenRatio_ne_zero j r s k z
    have hψ := even_pow_golden_shift goldenConj_ne_zero j r s k z
    calc
      √5 * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          ((φ ^ (j * (2 * r * (k : ℤ) + s)) - ψ ^ (j * (2 * r * (k : ℤ) + s))) / √5))
        = (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
            (√5 * ((φ ^ (j * (2 * r * (k : ℤ) + s)) -
              ψ ^ (j * (2 * r * (k : ℤ) + s))) / √5)) := by ring
      _ = (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (z ^ (2 * k) * φ ^ (j * (2 * r * (k : ℤ) + s)) -
              z ^ (2 * k) * ψ ^ (j * (2 * r * (k : ℤ) + s))) := by
          rw [mul_div_cancel₀ _ h5]
          ring
      _ = φ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (φ ^ (j * r) * z) ^ (2 * k)) -
          ψ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (ψ ^ (j * r) * z) ^ (2 * k)) := by
          rw [hφ, hψ]
          ring
  rw [Finset.mul_sum]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_alt_choose_two_mul_eq_cos n hx (φ ^ (j * r) * z),
    sum_alt_choose_two_mul_eq_cos n hx (ψ ^ (j * r) * z),
    zpow_two_mul_sq_eq φ (j * r) z, zpow_two_mul_sq_eq ψ (j * r) z,
    show 2 * (j * r) = 2 * j * r by ring]
  ring

/-- For integers `j`, `r`, `s`, a natural number `n`, a positive real `x`, and any real `z`, the
alternating even-binomial Lucas sum
`∑ k ∈ Finset.Icc 0 (n / 2), (-1) ^ k * n.choose (2 * k) * x ^ (n - 2 * k) * z ^ (2 * k) *
  Int.lucas (j * (2 * r * k + s))`
equals the sum of two right-half-plane polar cosine evaluations at `φ ^ (j * r) * z` and
`ψ ^ (j * r) * z`. -/
theorem sum_alt_choose_two_mul_intLucas (j r s : ℤ) (n : ℕ) {x : ℝ} (hx : 0 < x) (z : ℝ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * s) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
          cos ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) +
        ψ ^ (j * s) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
          cos ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  have hterm (k : ℕ) :
      (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
        φ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (φ ^ (j * r) * z) ^ (2 * k)) +
          ψ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (ψ ^ (j * r) * z) ^ (2 * k)) := by
    rw [coe_intLucas_eq']
    have hφ := even_pow_golden_shift goldenRatio_ne_zero j r s k z
    have hψ := even_pow_golden_shift goldenConj_ne_zero j r s k z
    calc
      (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
          (φ ^ (j * (2 * r * (k : ℤ) + s)) + ψ ^ (j * (2 * r * (k : ℤ) + s)))
        = (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (z ^ (2 * k) * φ ^ (j * (2 * r * (k : ℤ) + s)) +
              z ^ (2 * k) * ψ ^ (j * (2 * r * (k : ℤ) + s))) := by ring
      _ = φ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (φ ^ (j * r) * z) ^ (2 * k)) +
          ψ ^ (j * s) * ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) *
            (ψ ^ (j * r) * z) ^ (2 * k)) := by
          rw [hφ, hψ]
          ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_alt_choose_two_mul_eq_cos n hx (φ ^ (j * r) * z),
    sum_alt_choose_two_mul_eq_cos n hx (ψ ^ (j * r) * z),
    zpow_two_mul_sq_eq φ (j * r) z, zpow_two_mul_sq_eq ψ (j * r) z,
    show 2 * (j * r) = 2 * j * r by ring]
  ring

/-- For integers `j`, `r`, `s`, a natural number `n`, a positive real `x`, and any real `z`,
scaling the alternating odd-binomial Fibonacci sum
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (-1) ^ (k - 1) * n.choose (2 * k - 1) * x ^ (n + 1 - 2 * k)
  * z ^ (2 * k - 1) * Int.fib (j * (2 * r * k + s))`
by `√5` gives the difference of two right-half-plane polar sine evaluations weighted by
`φ ^ (j * (r + s))` and `ψ ^ (j * (r + s))`. -/
theorem sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib (j r s : ℤ) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (z : ℝ) :
    √5 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
          z ^ (2 * k - 1) * (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * (r + s)) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
          sin ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) -
        ψ ^ (j * (r + s)) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
          sin ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [Finset.mul_sum]
  have hcongr :
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          √5 * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            z ^ (2 * k - 1) * (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (φ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (φ ^ (j * r) * z) ^ (2 * k - 1)) -
            ψ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (ψ ^ (j * r) * z) ^ (2 * k - 1))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [coe_intFib_eq]
    have hφ := odd_pow_golden_shift goldenRatio_ne_zero j r s hk1 z
    have hψ := odd_pow_golden_shift goldenConj_ne_zero j r s hk1 z
    calc
      √5 * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
          z ^ (2 * k - 1) *
          ((φ ^ (j * (2 * r * (k : ℤ) + s)) - ψ ^ (j * (2 * r * (k : ℤ) + s))) / √5))
        = (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            z ^ (2 * k - 1) * (√5 * ((φ ^ (j * (2 * r * (k : ℤ) + s)) -
              ψ ^ (j * (2 * r * (k : ℤ) + s))) / √5)) := by ring
      _ = (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            (z ^ (2 * k - 1) * φ ^ (j * (2 * r * (k : ℤ) + s)) -
              z ^ (2 * k - 1) * ψ ^ (j * (2 * r * (k : ℤ) + s))) := by
          rw [mul_div_cancel₀ _ h5]
          ring
      _ = φ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (φ ^ (j * r) * z) ^ (2 * k - 1)) -
            ψ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (ψ ^ (j * r) * z) ^ (2 * k - 1)) := by
          rw [hφ, hψ]
          ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_alt_choose_two_mul_sub_one_eq_sin n hx (φ ^ (j * r) * z),
    sum_alt_choose_two_mul_sub_one_eq_sin n hx (ψ ^ (j * r) * z),
    zpow_two_mul_sq_eq φ (j * r) z, zpow_two_mul_sq_eq ψ (j * r) z,
    show 2 * (j * r) = 2 * j * r by ring]
  ring

/-- For integers `j`, `r`, `s`, a natural number `n`, a positive real `x`, and any real `z`, the
alternating odd-binomial Lucas sum
`∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (-1) ^ (k - 1) * n.choose (2 * k - 1) * x ^ (n + 1 - 2 * k)
  * z ^ (2 * k - 1) * Int.lucas (j * (2 * r * k + s))`
equals the sum of two right-half-plane polar sine evaluations weighted by `φ ^ (j * (r + s))` and
`ψ ^ (j * (r + s))`. -/
theorem sum_alt_choose_two_mul_sub_one_intLucas (j r s : ℤ) (n : ℕ) {x : ℝ} (hx : 0 < x)
    (z : ℝ) :
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
          z ^ (2 * k - 1) * (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
      φ ^ (j * (r + s)) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
          sin ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) +
        ψ ^ (j * (r + s)) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
          sin ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  have hcongr :
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            z ^ (2 * k - 1) * (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) =
        ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (φ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (φ ^ (j * r) * z) ^ (2 * k - 1)) +
            ψ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (ψ ^ (j * r) * z) ^ (2 * k - 1))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [coe_intLucas_eq']
    have hφ := odd_pow_golden_shift goldenRatio_ne_zero j r s hk1 z
    have hψ := odd_pow_golden_shift goldenConj_ne_zero j r s hk1 z
    calc
      (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) * z ^ (2 * k - 1) *
          (φ ^ (j * (2 * r * (k : ℤ) + s)) + ψ ^ (j * (2 * r * (k : ℤ) + s)))
        = (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            (z ^ (2 * k - 1) * φ ^ (j * (2 * r * (k : ℤ) + s)) +
              z ^ (2 * k - 1) * ψ ^ (j * (2 * r * (k : ℤ) + s))) := by ring
      _ = φ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (φ ^ (j * r) * z) ^ (2 * k - 1)) +
            ψ ^ (j * (r + s)) * ((-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) *
              x ^ (n + 1 - 2 * k) * (ψ ^ (j * r) * z) ^ (2 * k - 1)) := by
          rw [hφ, hψ]
          ring
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_alt_choose_two_mul_sub_one_eq_sin n hx (φ ^ (j * r) * z),
    sum_alt_choose_two_mul_sub_one_eq_sin n hx (ψ ^ (j * r) * z),
    zpow_two_mul_sq_eq φ (j * r) z, zpow_two_mul_sq_eq ψ (j * r) z,
    show 2 * (j * r) = 2 * j * r by ring]
  ring

/-! ### Section 5, Lemma 9: Printed-prefactor and `x < 0` counterexamples -/

/-- Counterexample at `j = 1, r = 1, s = 1, n = 1, x = 1, z = 1` (`0 < x`) refuting the unedited
prefactors `φ ^ (j * s)` and `ψ ^ (j * s)` in the odd-binomial Fibonacci sine identity, where the
left-hand side equals `2 * √5` while the unedited right-hand side equals `√5`. -/
theorem sqrt_five_mul_sum_alt_choose_odd_intFib_printed_counterexample :
    ∃ (j r s : ℤ) (n : ℕ) (x z : ℝ), 0 < x ∧
      √5 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            z ^ (2 * k - 1) * (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) ≠
        φ ^ (j * s) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) -
          ψ ^ (j * s) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  refine ⟨1, 1, 1, 1, 1, 1, zero_lt_one, ?_⟩
  have hlhs :
      √5 * ∑ k ∈ Finset.Icc 1 ((1 + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * ((1 : ℕ).choose (2 * k - 1) : ℝ) * (1 : ℝ) ^ (1 + 1 - 2 * k) *
            (1 : ℝ) ^ (2 * k - 1) * (Int.fib (1 * (2 * 1 * (k : ℤ) + 1)) : ℝ) = 2 * √5 := by
    rw [show (1 + 1) / 2 = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton]
    have hfib3 : (Int.fib (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 1)) : ℝ) = 2 := by
      rw [show (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 1) : ℤ) = ((3 : ℕ) : ℤ) by norm_num,
        Int.fib_natCast]
      norm_num
    rw [hfib3]
    norm_num
    ring
  have hrhs :
      φ ^ ((1 : ℤ) * 1) * √(((1 : ℝ) ^ 2 + φ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (φ ^ ((1 : ℤ) * 1) * (1 : ℝ) / 1)) -
        ψ ^ ((1 : ℤ) * 1) * √(((1 : ℝ) ^ 2 + ψ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (ψ ^ ((1 : ℤ) * 1) * (1 : ℝ) / 1)) = √5 := by
    have hφ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one φ
    have hψ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one ψ
    simp only [one_pow, div_one] at hφ hψ
    simp only [one_mul, mul_one, one_pow, pow_one, zpow_one, zpow_two, ← sq, Nat.cast_one,
      div_one]
    have hφ' : φ * √(1 + φ ^ 2) * sin (arctan φ) = φ ^ 2 := by linear_combination φ * hφ
    have hψ' : ψ * √(1 + ψ ^ 2) * sin (arctan ψ) = ψ ^ 2 := by linear_combination ψ * hψ
    rw [hφ', hψ', goldenRatio_sq, goldenConj_sq,
      show φ + 1 - (ψ + 1) = φ - ψ by ring, goldenRatio_sub_goldenConj]
  rw [hlhs, hrhs]
  have h5 : (0 : ℝ) < √5 := by positivity
  linarith

/-- Counterexample at `j = 1, r = 1, s = 1, n = 1, x = 1, z = 1` (`0 < x`) refuting the unedited
prefactors `φ ^ (j * s)` and `ψ ^ (j * s)` in the odd-binomial Lucas sine identity, where the
left-hand side equals `4` while the unedited right-hand side equals `3`. -/
theorem sum_alt_choose_odd_intLucas_printed_counterexample :
    ∃ (j r s : ℤ) (n : ℕ) (x z : ℝ), 0 < x ∧
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            z ^ (2 * k - 1) * (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) ≠
        φ ^ (j * s) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) +
          ψ ^ (j * s) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  refine ⟨1, 1, 1, 1, 1, 1, zero_lt_one, ?_⟩
  have hlhs :
      ∑ k ∈ Finset.Icc 1 ((1 + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * ((1 : ℕ).choose (2 * k - 1) : ℝ) * (1 : ℝ) ^ (1 + 1 - 2 * k) *
            (1 : ℝ) ^ (2 * k - 1) * (Int.lucas (1 * (2 * 1 * (k : ℤ) + 1)) : ℝ) = 4 := by
    rw [show (1 + 1) / 2 = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton]
    have hluc3 : Int.lucas (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 1)) = 4 := by
      rw [show (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 1) : ℤ) = 1 + 2 by norm_num, Int.lucas_add_two,
        show (1 : ℤ) + 1 = 2 by norm_num, Int.lucas_one, Int.lucas_two]
      norm_num
    rw [hluc3]
    norm_num
  have hrhs :
      φ ^ ((1 : ℤ) * 1) * √(((1 : ℝ) ^ 2 + φ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (φ ^ ((1 : ℤ) * 1) * (1 : ℝ) / 1)) +
        ψ ^ ((1 : ℤ) * 1) * √(((1 : ℝ) ^ 2 + ψ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (ψ ^ ((1 : ℤ) * 1) * (1 : ℝ) / 1)) = 3 := by
    have hφ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one φ
    have hψ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one ψ
    simp only [one_pow, div_one] at hφ hψ
    simp only [one_mul, mul_one, one_pow, pow_one, zpow_one, zpow_two, ← sq, Nat.cast_one,
      div_one]
    have hφ' : φ * √(1 + φ ^ 2) * sin (arctan φ) = φ ^ 2 := by linear_combination φ * hφ
    have hψ' : ψ * √(1 + ψ ^ 2) * sin (arctan ψ) = ψ ^ 2 := by linear_combination ψ * hψ
    rw [hφ', hψ', goldenRatio_sq, goldenConj_sq]
    linarith [goldenRatio_add_goldenConj]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample at `j = 1, r = 1, s = 1, n = 1, x = -1, z = 0` (`x < 0`) refuting the
omission of `0 < x` in the even-binomial Fibonacci cosine identity, where the left-hand side
equals `-√5` while the right-hand side equals `√5`. -/
theorem sqrt_five_mul_sum_alt_choose_two_mul_intFib_neg_x_counterexample :
    ∃ (j r s : ℤ) (n : ℕ) (x z : ℝ), x < 0 ∧
      √5 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
            (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) ≠
        φ ^ (j * s) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
            cos ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) -
          ψ ^ (j * s) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
            cos ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  refine ⟨1, 1, 1, 1, -1, 0, by norm_num, ?_⟩
  have hlhs :
      √5 * ∑ k ∈ Finset.Icc 0 (1 / 2),
          (-1 : ℝ) ^ k * ((1 : ℕ).choose (2 * k) : ℝ) * (-1 : ℝ) ^ (1 - 2 * k) *
            (0 : ℝ) ^ (2 * k) * (Int.fib (1 * (2 * 1 * (k : ℤ) + 1)) : ℝ) = -√5 := by
    rw [show 1 / 2 = 0 by norm_num, Finset.Icc_self, Finset.sum_singleton]
    have hfib1 : (Int.fib (1 * (2 * 1 * ((0 : ℕ) : ℤ) + 1)) : ℝ) = 1 := by
      rw [show (1 * (2 * 1 * ((0 : ℕ) : ℤ) + 1) : ℤ) = ((1 : ℕ) : ℤ) by norm_num,
        Int.fib_natCast]
      norm_num
    rw [hfib1]
    norm_num
  have hrhs :
      φ ^ ((1 : ℤ) * 1) * √(((-1 : ℝ) ^ 2 + φ ^ (2 * (1 : ℤ) * 1) * (0 : ℝ) ^ 2) ^ (1 : ℕ)) *
          cos (((1 : ℕ) : ℝ) * arctan (φ ^ ((1 : ℤ) * 1) * (0 : ℝ) / (-1 : ℝ))) -
        ψ ^ ((1 : ℤ) * 1) * √(((-1 : ℝ) ^ 2 + ψ ^ (2 * (1 : ℤ) * 1) * (0 : ℝ) ^ 2) ^ (1 : ℕ)) *
          cos (((1 : ℕ) : ℝ) * arctan (ψ ^ ((1 : ℤ) * 1) * (0 : ℝ) / (-1 : ℝ))) = √5 := by
    simp only [mul_one, mul_zero, zero_div, arctan_zero, cos_zero, zpow_one, pow_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_sq, one_pow, sqrt_one]
    exact goldenRatio_sub_goldenConj
  rw [hlhs, hrhs]
  have h5 : (0 : ℝ) < √5 := by positivity
  linarith

/-- Counterexample at `j = 1, r = 1, s = 1, n = 1, x = -1, z = 0` (`x < 0`) refuting the
omission of `0 < x` in the even-binomial Lucas cosine identity, where the left-hand side equals
`-1` while the right-hand side equals `1`. -/
theorem sum_alt_choose_two_mul_intLucas_neg_x_counterexample :
    ∃ (j r s : ℤ) (n : ℕ) (x z : ℝ), x < 0 ∧
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * x ^ (n - 2 * k) * z ^ (2 * k) *
            (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) ≠
        φ ^ (j * s) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
            cos ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) +
          ψ ^ (j * s) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
            cos ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  refine ⟨1, 1, 1, 1, -1, 0, by norm_num, ?_⟩
  have hlhs :
      ∑ k ∈ Finset.Icc 0 (1 / 2),
          (-1 : ℝ) ^ k * ((1 : ℕ).choose (2 * k) : ℝ) * (-1 : ℝ) ^ (1 - 2 * k) *
            (0 : ℝ) ^ (2 * k) * (Int.lucas (1 * (2 * 1 * (k : ℤ) + 1)) : ℝ) = -1 := by
    rw [show 1 / 2 = 0 by norm_num, Finset.Icc_self, Finset.sum_singleton,
      show (1 * (2 * 1 * ((0 : ℕ) : ℤ) + 1) : ℤ) = 1 by norm_num, Int.lucas_one]
    norm_num
  have hrhs :
      φ ^ ((1 : ℤ) * 1) * √(((-1 : ℝ) ^ 2 + φ ^ (2 * (1 : ℤ) * 1) * (0 : ℝ) ^ 2) ^ (1 : ℕ)) *
          cos (((1 : ℕ) : ℝ) * arctan (φ ^ ((1 : ℤ) * 1) * (0 : ℝ) / (-1 : ℝ))) +
        ψ ^ ((1 : ℤ) * 1) * √(((-1 : ℝ) ^ 2 + ψ ^ (2 * (1 : ℤ) * 1) * (0 : ℝ) ^ 2) ^ (1 : ℕ)) *
          cos (((1 : ℕ) : ℝ) * arctan (ψ ^ ((1 : ℤ) * 1) * (0 : ℝ) / (-1 : ℝ))) = 1 := by
    simp only [mul_one, mul_zero, zero_div, arctan_zero, cos_zero, zpow_one, pow_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_sq, one_pow, sqrt_one]
    exact goldenRatio_add_goldenConj
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample at `j = 1, r = 1, s = 0, n = 1, x = -1, z = 1` (`x < 0`) refuting the
omission of `0 < x` in the repaired odd-binomial Fibonacci sine identity, where the left-hand side
equals `√5` while the right-hand side equals `-√5`. -/
theorem sqrt_five_mul_sum_alt_choose_two_mul_sub_one_intFib_neg_x_counterexample :
    ∃ (j r s : ℤ) (n : ℕ) (x z : ℝ), x < 0 ∧
      √5 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            z ^ (2 * k - 1) * (Int.fib (j * (2 * r * (k : ℤ) + s)) : ℝ) ≠
        φ ^ (j * (r + s)) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) -
          ψ ^ (j * (r + s)) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  refine ⟨1, 1, 0, 1, -1, 1, by norm_num, ?_⟩
  have hlhs :
      √5 * ∑ k ∈ Finset.Icc 1 ((1 + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * ((1 : ℕ).choose (2 * k - 1) : ℝ) *
            (-1 : ℝ) ^ (1 + 1 - 2 * k) * (1 : ℝ) ^ (2 * k - 1) *
            (Int.fib (1 * (2 * 1 * (k : ℤ) + 0)) : ℝ) = √5 := by
    rw [show (1 + 1) / 2 = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton]
    have hfib2 : (Int.fib (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 0)) : ℝ) = 1 := by
      rw [show (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 0) : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
        Int.fib_natCast]
      norm_num
    rw [hfib2]
    norm_num
  have hrhs :
      φ ^ ((1 : ℤ) * (1 + 0)) *
          √(((-1 : ℝ) ^ 2 + φ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (φ ^ ((1 : ℤ) * 1) * (1 : ℝ) / (-1 : ℝ))) -
        ψ ^ ((1 : ℤ) * (1 + 0)) *
          √(((-1 : ℝ) ^ 2 + ψ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (ψ ^ ((1 : ℤ) * 1) * (1 : ℝ) / (-1 : ℝ))) = -√5 := by
    have hφ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one φ
    have hψ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one ψ
    simp only [one_pow, div_one] at hφ hψ
    simp only [add_zero, mul_one, one_mul, one_pow, pow_one, zpow_one, zpow_two, ← sq,
      Nat.cast_one, neg_sq, div_neg, div_one, arctan_neg, sin_neg]
    have hφ' : φ * √(1 + φ ^ 2) * -sin (arctan φ) = -(φ ^ 2) := by linear_combination -φ * hφ
    have hψ' : ψ * √(1 + ψ ^ 2) * -sin (arctan ψ) = -(ψ ^ 2) := by linear_combination -ψ * hψ
    rw [hφ', hψ', goldenRatio_sq, goldenConj_sq,
      show -(φ + 1) - -(ψ + 1) = -(φ - ψ) by ring, goldenRatio_sub_goldenConj]
  rw [hlhs, hrhs]
  have h5 : (0 : ℝ) < √5 := by positivity
  linarith

/-- Counterexample at `j = 1, r = 1, s = 0, n = 1, x = -1, z = 1` (`x < 0`) refuting the
omission of `0 < x` in the repaired odd-binomial Lucas sine identity, where the left-hand side
equals `3` while the right-hand side equals `-3`. -/
theorem sum_alt_choose_two_mul_sub_one_intLucas_neg_x_counterexample :
    ∃ (j r s : ℤ) (n : ℕ) (x z : ℝ), x < 0 ∧
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * (n.choose (2 * k - 1) : ℝ) * x ^ (n + 1 - 2 * k) *
            z ^ (2 * k - 1) * (Int.lucas (j * (2 * r * (k : ℤ) + s)) : ℝ) ≠
        φ ^ (j * (r + s)) * √((x ^ 2 + φ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (φ ^ (j * r) * z / x)) +
          ψ ^ (j * (r + s)) * √((x ^ 2 + ψ ^ (2 * j * r) * z ^ 2) ^ n) *
            sin ((n : ℝ) * arctan (ψ ^ (j * r) * z / x)) := by
  refine ⟨1, 1, 0, 1, -1, 1, by norm_num, ?_⟩
  have hlhs :
      ∑ k ∈ Finset.Icc 1 ((1 + 1) / 2),
          (-1 : ℝ) ^ (k - 1) * ((1 : ℕ).choose (2 * k - 1) : ℝ) *
            (-1 : ℝ) ^ (1 + 1 - 2 * k) * (1 : ℝ) ^ (2 * k - 1) *
            (Int.lucas (1 * (2 * 1 * (k : ℤ) + 0)) : ℝ) = 3 := by
    rw [show (1 + 1) / 2 = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton]
    have hluc2 : Int.lucas (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 0)) = 3 := by
      rw [show (1 * (2 * 1 * ((1 : ℕ) : ℤ) + 0) : ℤ) = 2 by norm_num, Int.lucas_two]
    rw [hluc2]
    norm_num
  have hrhs :
      φ ^ ((1 : ℤ) * (1 + 0)) *
          √(((-1 : ℝ) ^ 2 + φ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (φ ^ ((1 : ℤ) * 1) * (1 : ℝ) / (-1 : ℝ))) +
        ψ ^ ((1 : ℤ) * (1 + 0)) *
          √(((-1 : ℝ) ^ 2 + ψ ^ (2 * (1 : ℤ) * 1) * (1 : ℝ) ^ 2) ^ (1 : ℕ)) *
          sin (((1 : ℕ) : ℝ) * arctan (ψ ^ ((1 : ℤ) * 1) * (1 : ℝ) / (-1 : ℝ))) = -3 := by
    have hφ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one φ
    have hψ := sqrt_sq_add_sq_mul_sin_arctan zero_lt_one ψ
    simp only [one_pow, div_one] at hφ hψ
    simp only [add_zero, mul_one, one_mul, one_pow, pow_one, zpow_one, zpow_two, ← sq,
      Nat.cast_one, neg_sq, div_neg, div_one, arctan_neg, sin_neg]
    have hφ' : φ * √(1 + φ ^ 2) * -sin (arctan φ) = -(φ ^ 2) := by linear_combination -φ * hφ
    have hψ' : ψ * √(1 + ψ ^ 2) * -sin (arctan ψ) = -(ψ ^ 2) := by linear_combination -ψ * hψ
    rw [hφ', hψ', goldenRatio_sq, goldenConj_sq]
    linarith [goldenRatio_add_goldenConj]
  rw [hlhs, hrhs]
  norm_num

end

end Papers.arxiv_2210_12159

end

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

public import Papers.arxiv_2204_03821.Basic

/-!
# Main Theorem and Degenerate Tangent Sum (`k = 0`)

This module formalizes the main theorem of Reynolds and Stauffer (`arXiv:2204.03821v1`,
Section 5, Theorem 5.1, ) and its degenerate `k = 0` specialization (Example 5.2):

1. **Reduced prime-indexed Hurwitz–Lerch sum (`sum_range_exp_mul_hurwitzLerchZeta_prime`)**:
   For an odd prime `n` (`n ≠ 2`), positive integer `q` with `¬ n ∣ q`, complex parameters
   `k, a, m` in the series convergence region (`0 < m.im` or `0 ≤ m.im ∧ k.re < -1`), and
   `∀ y : ℕ, (y : ℂ) + lerchShiftLeft a ≠ 0`,
   $$\sum_{p=0}^{n-1} e^{2 i (m + \frac{\pi p q}{n})}
     \Phi\left(-e^{2 i (m + \frac{\pi p q}{n})}, -k, 1 - \frac{i}{2}\log a\right)
     = n^{k+1} e^{2 i m n} \Phi\left(-e^{2 i m n}, -k, 1 - \frac{i \log a}{2 n}\right).$$
2. **Main Theorem (`theorem_fslf`, )**:
   $$\sum_{p=0}^{n-1} \left(\log^k(a) - i^k 2^{k+1} e^{\frac{2 i (m n + \pi p q)}{n}}
     \Phi\left(-e^{2 i (m + \frac{p \pi q}{n})}, -k, 1 - \frac{1}{2} i \log(a)\right)\right)$$
   $$= n \left(\log^k(a) - 2^{k+1} (i n)^k e^{2 i m n}
     \Phi\left(-e^{2 i m n}, -k, 1 - \frac{i \log(a)}{2 n}\right)\right).$$
3. **Degenerate `k = 0` specialization (`sum_range_tan_prime_of_im_nonneg`,
   `sum_range_tan_prime`)**:
   Taking the radial limit `r → 1⁻` in `theorem_fslf` at `k = 0, a = 1` (and extending to all
   `m : ℂ` away from cosine zeros) establishes Example 5.2:
   $$\sum_{p=0}^{n-1} \tan\left(m + \frac{\pi p q}{n}\right) = n \tan(m n).$$

## Main declarations

- `Papers.arxiv_2204_03821.sum_range_exp_mul_hurwitzLerchZeta_prime`
- `Papers.arxiv_2204_03821.theorem_fslf`
- `Papers.arxiv_2204_03821.one_sub_two_mul_exp_div_one_add_exp_eq_neg_I_mul_tan`
- `Papers.arxiv_2204_03821.sum_range_tan_prime_of_im_nonneg`
- `Papers.arxiv_2204_03821.sum_range_tan_prime`

## Source correspondence

- `main.tex` (`arXiv:2204.03821v1`, Section 5):
  - Theorem 5.1 (`main.tex:195-204`, ): `theorem_fslf`.
  - Example 5.2 (`main.tex:209-214`): `sum_range_tan_prime_of_im_nonneg`, `sum_range_tan_prime`.

## Formalization Notes

- `main.tex:196` states Theorem 5.1 for "$n$ any prime number and $n \neq q$" and unrestricted
  $k, a, m \in \mathbb{C}$. For $n = 2$ (even prime) or $n \mid q$ (e.g. $q = 2n$), both
  Theorem 5.1 and Example 5.2 fail; see `Examples.lean` (`counterexample_even_prime_two`,
  `counterexample_prime_divides_q`) and `README.md#formalization-notes`. Here we state the exact
  hypotheses
  `Nat.Prime n`, `n ≠ 2`, `¬ n ∣ q`, `0 < m.im ∨ (0 ≤ m.im ∧ k.re < -1)`, and pole avoidance.
-/

public section

namespace Papers.arxiv_2204_03821

open Complex Real Filter Set
open scoped Topology

/-! ### Main Theorem -/

private lemma hasSum_hurwitzLerchZeta_of_im_or_re {z s a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n : ℂ) + a) ^ s) (hurwitzLerchZeta z s a) :=
  hconv.elim (fun hz ↦ hasSum_hurwitzLerchZeta_of_norm_lt_one hz s ha)
    (fun ⟨hz, hs⟩ ↦ hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re hz hs ha)

private lemma angle_im_eq (m : ℂ) (p q n : ℕ) :
    (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)).im = m.im := by
  have hreal : (((p : ℝ) * π * (q : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) := by
    push_cast
    rfl
  rw [← hreal, add_im, ofReal_im, add_zero]

private lemma mul_natCast_im_nonneg {m : ℂ} (hm : 0 ≤ m.im) (n : ℕ) :
    0 ≤ (m * (n : ℂ)).im := by
  rw [← Complex.ofReal_natCast, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  exact mul_nonneg hm (Nat.cast_nonneg n)

private lemma mul_natCast_im_pos {m : ℂ} (hm : 0 < m.im) {n : ℕ} (hn : 0 < n) :
    0 < (m * (n : ℂ)).im := by
  rw [← Complex.ofReal_natCast, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  exact mul_pos hm (Nat.cast_pos.mpr hn)

/-- General prime-indexed Hurwitz–Lerch zeta sum identity with arbitrary third parameter `v : ℂ`:
for an odd prime `n` (`n ≠ 2`), `¬ n ∣ q`, complex `k, v, m` in the series convergence region
(`0 < m.im` or `0 ≤ m.im ∧ k.re < -1`), and `∀ y : ℕ, (y : ℂ) + v ≠ 0`,
$$\sum_{p=0}^{n-1} e^{2 i (m + \frac{\pi p q}{n})}
  \Phi\left(-e^{2 i (m + \frac{\pi p q}{n})}, -k, v\right)
  = n^{k+1} e^{2 i m n} \Phi\left(-e^{2 i m n}, -k, \frac{v + n - 1}{n}\right).$$ -/
theorem sum_range_exp_mul_hurwitzLerchZeta_prime_shift {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) (k v m : ℂ) (hm : 0 < m.im ∨ (0 ≤ m.im ∧ k.re < -1))
    (hv : ∀ y : ℕ, (y : ℂ) + v ≠ 0) :
    (∑ p ∈ Finset.range n,
      Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
        hurwitzLerchZeta
          (-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
          (-k) v) =
      (n : ℂ) ^ (k + 1) * Complex.exp (2 * Complex.I * m * (n : ℂ)) *
        hurwitzLerchZeta (-Complex.exp (2 * Complex.I * m * (n : ℂ)))
          (-k) ((v + (n : ℂ) - 1) / (n : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hscale : ∀ r : ℕ,
      ((n * (r + 1) - 1 : ℕ) : ℂ) + v = (n : ℂ) * ((r : ℂ) + (v + (n : ℂ) - 1) / (n : ℂ)) := by
    intro r
    have h1 : 1 ≤ n * (r + 1) := Nat.mul_pos hn.pos (Nat.succ_pos r)
    rw [Nat.cast_sub h1]
    push_cast
    field_simp [hn0]
    ring
  have hvR : ∀ r : ℕ, (r : ℂ) + (v + (n : ℂ) - 1) / (n : ℂ) ≠ 0 := by
    intro r hr
    have h := hscale r
    rw [hr, mul_zero] at h
    exact hv (n * (r + 1) - 1) h
  have hconv_p : ∀ p : ℕ,
      ‖-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))‖ < 1 ∨
        (‖-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))‖ ≤ 1 ∧
          1 < (-k).re) := by
    intro p
    rcases hm with hm_pos | ⟨hm_nn, hk_lt⟩
    · refine Or.inl (norm_neg_exp_two_mul_I_mul_lt_one ?_)
      rwa [angle_im_eq]
    · refine Or.inr ⟨norm_neg_exp_two_mul_I_mul_le_one ?_, by rw [neg_re]; linarith⟩
      rwa [angle_im_eq]
  have hconv_n :
      ‖-Complex.exp (2 * Complex.I * m * (n : ℂ))‖ < 1 ∨
        (‖-Complex.exp (2 * Complex.I * m * (n : ℂ))‖ ≤ 1 ∧ 1 < (-k).re) := by
    have hassoc : 2 * Complex.I * m * (n : ℂ) = 2 * Complex.I * (m * (n : ℂ)) := by ring
    rw [hassoc]
    rcases hm with hm_pos | ⟨hm_nn, hk_lt⟩
    · exact Or.inl (norm_neg_exp_two_mul_I_mul_lt_one (mul_natCast_im_pos hm_pos hn.pos))
    · exact Or.inr ⟨norm_neg_exp_two_mul_I_mul_le_one (mul_natCast_im_nonneg hm_nn n),
        by rw [neg_re]; linarith⟩
  let termL : ℕ → ℕ → ℂ := fun p y ↦
    (-1 : ℂ) ^ y * Complex.exp (2 * Complex.I * ((y + 1 : ℕ) : ℂ) * m) *
      (((y : ℂ) + v) ^ k) *
      Complex.exp (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / (n : ℂ))
  have hsumL_p : ∀ p : ℕ,
      HasSum (termL p)
        (Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
          hurwitzLerchZeta
            (-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
            (-k) v) := by
    intro p
    refine ((hasSum_hurwitzLerchZeta_of_im_or_re hv (hconv_p p)).mul_left _).congr_fun fun y ↦ ?_
    dsimp only [termL]
    rw [cpow_neg, div_inv_eq_mul]
    conv_rhs => rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    have hexp_combine :
        Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
          ((-1 : ℂ) ^ y *
            Complex.exp
              ((y : ℂ) * (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))) =
        (-1 : ℂ) ^ y * Complex.exp (2 * Complex.I * ((y + 1 : ℕ) : ℂ) * m) *
          Complex.exp
            (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / (n : ℂ)) := by
      calc Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
            ((-1 : ℂ) ^ y *
              Complex.exp
                ((y : ℂ) * (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))))
          = (-1 : ℂ) ^ y *
              (Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
                Complex.exp
                  ((y : ℂ) * (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))) := by
            ring
        _ = (-1 : ℂ) ^ y *
              Complex.exp
                (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) +
                  (y : ℂ) * (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) := by
            rw [← Complex.exp_add]
        _ = (-1 : ℂ) ^ y *
              Complex.exp (2 * Complex.I * ((y + 1 : ℕ) : ℂ) * m +
                2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / (n : ℂ)) := by
            congr 2
            push_cast
            field_simp [hn0]
            ring
        _ = (-1 : ℂ) ^ y * Complex.exp (2 * Complex.I * ((y + 1 : ℕ) : ℂ) * m) *
              Complex.exp
                (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / (n : ℂ)) := by
            rw [Complex.exp_add]
            ring
    symm
    calc Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
          ((-1 : ℂ) ^ y *
            Complex.exp ((y : ℂ) * (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) *
            ((y : ℂ) + v) ^ k)
        = (Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
            ((-1 : ℂ) ^ y *
              Complex.exp
                ((y : ℂ) * (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))))) *
            ((y : ℂ) + v) ^ k := by ring
      _ = (-1 : ℂ) ^ y * Complex.exp (2 * Complex.I * ((y + 1 : ℕ) : ℂ) * m) *
            ((y : ℂ) + v) ^ k *
            Complex.exp
              (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / (n : ℂ)) := by
          rw [hexp_combine]
          ring
  let termFiltered : ℕ → ℂ := fun y ↦
    if n ∣ y + 1 then
      (-1 : ℂ) ^ y * Complex.exp (2 * Complex.I * ((y + 1 : ℕ) : ℂ) * m) *
        (((y : ℂ) + v) ^ k) * (n : ℂ)
    else 0
  have hsumL : HasSum termFiltered
      (∑ p ∈ Finset.range n,
        Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
          hurwitzLerchZeta
            (-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
            (-k) v) := by
    refine (hasSum_sum fun p _ ↦ hsumL_p p).congr_fun fun y ↦ ?_
    dsimp only [termFiltered, termL]
    rw [← Finset.mul_sum, sum_exp_two_pi_I_mul_div_prime hn hq y]
    split_ifs <;> ring
  let rhs : ℂ := (n : ℂ) ^ (k + 1) * Complex.exp (2 * Complex.I * m * (n : ℂ)) *
    hurwitzLerchZeta (-Complex.exp (2 * Complex.I * m * (n : ℂ)))
      (-k) ((v + (n : ℂ) - 1) / (n : ℂ))
  have hsumR_sub : HasSum (fun r : ℕ ↦ termFiltered (n * (r + 1) - 1)) rhs := by
    refine ((hasSum_hurwitzLerchZeta_of_im_or_re hvR hconv_n).mul_left _).congr_fun fun r ↦ ?_
    have hdvd : n ∣ n * (r + 1) - 1 + 1 := by
      rw [Nat.sub_add_cancel (Nat.mul_pos hn.pos (Nat.succ_pos r))]
      exact dvd_mul_right n (r + 1)
    dsimp only [termFiltered]
    rw [ite_eq_left hdvd, neg_one_pow_prime_mul_succ_sub_one hn hn2 r,
      Nat.sub_add_cancel (Nat.mul_pos hn.pos (Nat.succ_pos r)),
      hscale r, natCast_mul_cpow hn.pos (hvR r) k, cpow_neg, div_inv_eq_mul]
    conv_rhs => rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    have hexp_r :
        Complex.exp (2 * Complex.I * ((n * (r + 1) : ℕ) : ℂ) * m) =
          Complex.exp (2 * Complex.I * m * (n : ℂ)) *
            Complex.exp ((r : ℂ) * (2 * Complex.I * m * (n : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hpow_n : (n : ℂ) ^ k * (n : ℂ) = (n : ℂ) ^ (k + 1) := by
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_one]
    rw [hexp_r]
    calc (-1 : ℂ) ^ r *
          (Complex.exp (2 * Complex.I * m * (n : ℂ)) *
            Complex.exp ((r : ℂ) * (2 * Complex.I * m * (n : ℂ)))) *
          ((n : ℂ) ^ k * ((r : ℂ) + (v + (n : ℂ) - 1) / (n : ℂ)) ^ k) * (n : ℂ)
        = ((n : ℂ) ^ k * (n : ℂ)) * Complex.exp (2 * Complex.I * m * (n : ℂ)) *
            ((-1 : ℂ) ^ r * Complex.exp ((r : ℂ) * (2 * Complex.I * m * (n : ℂ))) *
              ((r : ℂ) + (v + (n : ℂ) - 1) / (n : ℂ)) ^ k) := by ring
      _ = (n : ℂ) ^ (k + 1) * Complex.exp (2 * Complex.I * m * (n : ℂ)) *
            ((-1 : ℂ) ^ r * Complex.exp ((r : ℂ) * (2 * Complex.I * m * (n : ℂ))) *
              ((r : ℂ) + (v + (n : ℂ) - 1) / (n : ℂ)) ^ k) := by rw [hpow_n]
  have hsumR : HasSum termFiltered rhs := by
    refine hasSum_reindex_dvd_succ hn.pos (fun y hy ↦ ?_) hsumR_sub
    dsimp only [termFiltered]
    exact ite_eq_right hy
  exact hsumL.unique hsumR

/-- Reduced prime-indexed Hurwitz–Lerch zeta sum identity: for an odd prime `n` (`n ≠ 2`),
`¬ n ∣ q`, complex `k, a, m` in the series convergence region (`0 < m.im` or
`0 ≤ m.im ∧ k.re < -1`), and `∀ y : ℕ, (y : ℂ) + lerchShiftLeft a ≠ 0`,
$$\sum_{p=0}^{n-1} e^{2 i (m + \frac{\pi p q}{n})}
  \Phi\left(-e^{2 i (m + \frac{\pi p q}{n})}, -k, \mathrm{lerchShiftLeft}\; a\right)
  = n^{k+1} e^{2 i m n} \Phi\left(-e^{2 i m n}, -k, \mathrm{lerchShiftRight}\; a\; n\right).$$ -/
theorem sum_range_exp_mul_hurwitzLerchZeta_prime {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) (k a m : ℂ) (hm : 0 < m.im ∨ (0 ≤ m.im ∧ k.re < -1))
    (ha : ∀ y : ℕ, (y : ℂ) + lerchShiftLeft a ≠ 0) :
    (∑ p ∈ Finset.range n,
      Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
        hurwitzLerchZeta
          (-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
          (-k) (lerchShiftLeft a)) =
      (n : ℂ) ^ (k + 1) * Complex.exp (2 * Complex.I * m * (n : ℂ)) *
        hurwitzLerchZeta (-Complex.exp (2 * Complex.I * m * (n : ℂ)))
          (-k) (lerchShiftRight a n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hshift : (lerchShiftLeft a + (n : ℂ) - 1) / (n : ℂ) = lerchShiftRight a n := by
    rw [lerchShiftLeft_apply, lerchShiftRight_apply]
    field_simp [hn0]
    ring
  rw [← hshift]
  exact sum_range_exp_mul_hurwitzLerchZeta_prime_shift hn hn2 hq k (lerchShiftLeft a) m hm ha

/-- Prime-indexed Hurwitz–Lerch zeta sum identity:
for every odd prime `n` (`n ≠ 2`), positive integer `q` with `¬ n ∣ q`, and complex parameters
`k, a, m` in the series convergence region (`0 < m.im` or `0 ≤ m.im ∧ k.re < -1`) avoiding
nonpositive-integer poles (`∀ y : ℕ, (y : ℂ) + lerchShiftLeft a ≠ 0`),
$$\sum_{p=0}^{n-1} \left(\log^k(a) - i^k 2^{k+1} e^{\frac{2 i (m n + \pi p q)}{n}}
  \Phi\left(-e^{2 i (m + \frac{p \pi q}{n})}, -k, 1 - \frac{1}{2} i \log(a)\right)\right)$$
$$= n \left(\log^k(a) - 2^{k+1} (i n)^k e^{2 i m n}
  \Phi\left(-e^{2 i m n}, -k, 1 - \frac{i \log(a)}{2 n}\right)\right).$$ -/
theorem theorem_fslf {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (hq : ¬ n ∣ q)
    (k a m : ℂ) (hm : 0 < m.im ∨ (0 ≤ m.im ∧ k.re < -1))
    (ha : ∀ y : ℕ, (y : ℂ) + lerchShiftLeft a ≠ 0) :
    (∑ p ∈ Finset.range n,
      ((Complex.log a) ^ k -
        Complex.I ^ k * (2 : ℂ) ^ (k + 1) *
          Complex.exp (2 * Complex.I * (m * (n : ℂ) + (π : ℂ) * (p : ℂ) * (q : ℂ)) / (n : ℂ)) *
          hurwitzLerchZeta
            (-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
            (-k) (lerchShiftLeft a))) =
      (n : ℂ) * ((Complex.log a) ^ k -
        (2 : ℂ) ^ (k + 1) * (Complex.I * (n : ℂ)) ^ k * Complex.exp (2 * Complex.I * m * (n : ℂ)) *
          hurwitzLerchZeta (-Complex.exp (2 * Complex.I * m * (n : ℂ)))
            (-k) (lerchShiftRight a n)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hred := sum_range_exp_mul_hurwitzLerchZeta_prime hn hn2 hq k a m hm ha
  have hsum_split :
      (∑ p ∈ Finset.range n,
        ((Complex.log a) ^ k -
          Complex.I ^ k * (2 : ℂ) ^ (k + 1) *
            Complex.exp (2 * Complex.I * (m * (n : ℂ) + (π : ℂ) * (p : ℂ) * (q : ℂ)) / (n : ℂ)) *
            hurwitzLerchZeta
              (-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
              (-k) (lerchShiftLeft a))) =
      (n : ℂ) * (Complex.log a) ^ k -
        Complex.I ^ k * (2 : ℂ) ^ (k + 1) *
          (∑ p ∈ Finset.range n,
            Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) *
              hurwitzLerchZeta
                (-Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
                (-k) (lerchShiftLeft a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp_arg :
        2 * Complex.I * (m * (n : ℂ) + (π : ℂ) * (p : ℂ) * (q : ℂ)) / (n : ℂ) =
          2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) := by
      field_simp [hn0]
    rw [hexp_arg]
    ring
  have hpow_n : (n : ℂ) * (n : ℂ) ^ k = (n : ℂ) ^ (k + 1) := by
    rw [mul_comm, Complex.cpow_add _ _ hn0, Complex.cpow_one]
  rw [hsum_split, hred, I_mul_natCast_cpow hn.pos k]
  calc (n : ℂ) * (Complex.log a) ^ k -
        Complex.I ^ k * (2 : ℂ) ^ (k + 1) *
          ((n : ℂ) ^ (k + 1) * Complex.exp (2 * Complex.I * m * (n : ℂ)) *
            hurwitzLerchZeta (-Complex.exp (2 * Complex.I * m * (n : ℂ)))
              (-k) (lerchShiftRight a n))
      = (n : ℂ) * (Complex.log a) ^ k -
          (2 : ℂ) ^ (k + 1) * (Complex.I ^ k * ((n : ℂ) * (n : ℂ) ^ k)) *
            Complex.exp (2 * Complex.I * m * (n : ℂ)) *
            hurwitzLerchZeta (-Complex.exp (2 * Complex.I * m * (n : ℂ)))
              (-k) (lerchShiftRight a n) := by
        rw [hpow_n]
        ring
    _ = (n : ℂ) * ((Complex.log a) ^ k -
          (2 : ℂ) ^ (k + 1) * (Complex.I ^ k * (n : ℂ) ^ k) *
            Complex.exp (2 * Complex.I * m * (n : ℂ)) *
            hurwitzLerchZeta (-Complex.exp (2 * Complex.I * m * (n : ℂ)))
              (-k) (lerchShiftRight a n)) := by ring

/-! ### Degenerate Case `k = 0`: Tangent Sum Identity (Example 5.2) -/

/-- Algebraic bridge between the `k = 0` Hurwitz–Lerch kernel and complex tangent:
whenever `Complex.cos w ≠ 0`, `1 + Complex.exp (2 * Complex.I * w) ≠ 0` and
`1 - 2 * Complex.exp (2 * Complex.I * w) / (1 + Complex.exp (2 * Complex.I * w)) =
  -Complex.I * Complex.tan w`. -/
theorem one_sub_two_mul_exp_div_one_add_exp_eq_neg_I_mul_tan {w : ℂ} (hw : Complex.cos w ≠ 0) :
    1 + Complex.exp (2 * Complex.I * w) ≠ 0 ∧
      1 - 2 * Complex.exp (2 * Complex.I * w) / (1 + Complex.exp (2 * Complex.I * w)) =
        -Complex.I * Complex.tan w := by
  have hcos_fac :
      Complex.exp (-w * Complex.I) * (1 + Complex.exp (2 * Complex.I * w)) = 2 * Complex.cos w := by
    rw [mul_add, mul_one, ← Complex.exp_add, Complex.cos]
    have harg : -w * Complex.I + 2 * Complex.I * w = w * Complex.I := by ring
    rw [harg]
    ring
  have hsin_fac :
      Complex.exp (-w * Complex.I) * (1 - Complex.exp (2 * Complex.I * w)) =
        -2 * Complex.I * Complex.sin w := by
    rw [mul_sub, mul_one, ← Complex.exp_add, Complex.sin]
    have harg : -w * Complex.I + 2 * Complex.I * w = w * Complex.I := by ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [harg]
    linear_combination (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * hI2
  have hdenom : 1 + Complex.exp (2 * Complex.I * w) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcos_fac
    exact mul_ne_zero (by norm_num) hw hcos_fac.symm
  refine ⟨hdenom, ?_⟩
  have hexp0 : Complex.exp (-w * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.tan_eq_sin_div_cos]
  calc 1 - 2 * Complex.exp (2 * Complex.I * w) / (1 + Complex.exp (2 * Complex.I * w))
      = (1 - Complex.exp (2 * Complex.I * w)) / (1 + Complex.exp (2 * Complex.I * w)) := by
        field_simp [hdenom]
        ring
    _ = (Complex.exp (-w * Complex.I) * (1 - Complex.exp (2 * Complex.I * w))) /
          (Complex.exp (-w * Complex.I) * (1 + Complex.exp (2 * Complex.I * w))) := by
        rw [mul_div_mul_left _ _ hexp0]
    _ = (-2 * Complex.I * Complex.sin w) / (2 * Complex.cos w) := by
        rw [hsin_fac, hcos_fac]
    _ = -Complex.I * (Complex.sin w / Complex.cos w) := by
        field_simp [hw]

private lemma hurwitzLerchZeta_zero_one_eq_inv_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    hurwitzLerchZeta z 0 1 = 1 / (1 - z) := by
  have h1 : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n ↦ by exact_mod_cast Nat.succ_ne_zero n
  have hsum1 := hasSum_hurwitzLerchZeta_of_norm_lt_one hz 0 h1
  have hsum2 : HasSum (fun n : ℕ ↦ z ^ n / ((n : ℂ) + 1) ^ (0 : ℂ)) (1 / (1 - z)) := by
    rw [one_div]
    refine (hasSum_geometric_of_norm_lt_one hz).congr_fun fun n ↦ ?_
    simp
  exact hsum1.unique hsum2

private lemma tendsto_sum_range {α : Type*} {f : ℕ → α → ℂ} {l : Filter α} {s : Finset ℕ}
    {g : ℕ → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Radial Abel limit derivation of the prime-indexed tangent sum identity at `k = 0` for
`0 ≤ m.im`:
$$\sum_{p=0}^{n-1} \tan\left(m + \frac{\pi p q}{n}\right) = n \tan(m n).$$ -/
theorem sum_range_tan_prime_of_im_nonneg {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2)
    (hq : ¬ n ∣ q) {m : ℂ} (hm_im : 0 ≤ m.im)
    (hm : ∀ p ∈ Finset.range n, Complex.cos (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) ≠ 0)
    (hmn : Complex.cos (m * (n : ℂ)) ≠ 0) :
    (∑ p ∈ Finset.range n, Complex.tan (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
      (n : ℂ) * Complex.tan (m * (n : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  let mr : ℝ → ℂ := fun r ↦ m - Complex.I / 2 * (Real.log r : ℂ)
  have hmr_im : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < (mr r).im := by
    intro r hr
    dsimp only [mr]
    have him : (Complex.I / 2 * (Real.log r : ℂ)).im = Real.log r / 2 := by
      simp [div_ofNat_im]
      ring
    rw [sub_im, him]
    have hlog : Real.log r < 0 := Real.log_neg hr.1 hr.2
    linarith
  have ha1 : ∀ y : ℕ, (y : ℂ) + lerchShiftLeft 1 ≠ 0 := fun y ↦ by
    simp only [lerchShiftLeft_apply, Complex.log_one, mul_zero, sub_zero]
    exact_mod_cast Nat.succ_ne_zero y
  have hid_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∑ p ∈ Finset.range n,
        (1 - 2 * ((r : ℂ) *
            Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) /
          (1 + (r : ℂ) *
            Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))))) =
      (n : ℂ) *
        (1 - 2 * ((r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))) /
          (1 + (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ)))) := by
    intro r hr
    have hmain := theorem_fslf hn hn2 hq 0 1 (mr r) (Or.inl (hmr_im r hr)) ha1
    simp only [Complex.log_one, Complex.cpow_zero, zero_add, Complex.cpow_one,
      lerchShiftLeft_apply, lerchShiftRight_apply, mul_zero, sub_zero, one_mul,
      neg_zero, zero_div] at hmain
    have hexp_r : Complex.exp ((Real.log r : ℂ)) = (r : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hr.1]
    have h_lhs : ∀ p : ℕ,
        Complex.exp (2 * Complex.I * (mr r * (n : ℂ) + (π : ℂ) * (p : ℂ) * (q : ℂ)) / (n : ℂ)) *
          hurwitzLerchZeta
            (-Complex.exp (2 * Complex.I * (mr r + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
            0 1 =
        ((r : ℂ) * Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) /
          (1 + (r : ℂ) *
            Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) := by
      intro p
      have harg_eq :
          2 * Complex.I * (mr r * (n : ℂ) + (π : ℂ) * (p : ℂ) * (q : ℂ)) / (n : ℂ) =
            2 * Complex.I * (mr r + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) := by
        field_simp [hn0]
      have hexp_p :
          Complex.exp (2 * Complex.I * (mr r + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
            (r : ℂ) *
              Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) := by
        have harg_p :
            2 * Complex.I * (mr r + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) =
              (Real.log r : ℂ) +
                2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) := by
          dsimp only [mr]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination -(Real.log r : ℂ) * hI2
        rw [harg_p, Complex.exp_add, hexp_r]
      have hnorm_p :
          ‖-Complex.exp
              (2 * Complex.I * (mr r + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))‖ < 1 := by
        refine norm_neg_exp_two_mul_I_mul_lt_one ?_
        rw [angle_im_eq]
        exact hmr_im r hr
      rw [harg_eq, hurwitzLerchZeta_zero_one_eq_inv_one_sub hnorm_p, hexp_p]
      ring
    have h_rhs :
        Complex.exp (2 * Complex.I * mr r * (n : ℂ)) *
          hurwitzLerchZeta (-Complex.exp (2 * Complex.I * mr r * (n : ℂ))) 0 1 =
        ((r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))) /
          (1 + (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))) := by
      have hexp_n :
          Complex.exp (2 * Complex.I * mr r * (n : ℂ)) =
            (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ)) := by
        have harg_n :
            2 * Complex.I * mr r * (n : ℂ) =
              (n : ℂ) * (Real.log r : ℂ) + 2 * Complex.I * m * (n : ℂ) := by
          dsimp only [mr]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination -(n : ℂ) * (Real.log r : ℂ) * hI2
        rw [harg_n, Complex.exp_add, Complex.exp_nat_mul, hexp_r]
      have hnorm_n : ‖-Complex.exp (2 * Complex.I * mr r * (n : ℂ))‖ < 1 := by
        have hassoc : 2 * Complex.I * mr r * (n : ℂ) = 2 * Complex.I * (mr r * (n : ℂ)) := by ring
        rw [hassoc]
        exact norm_neg_exp_two_mul_I_mul_lt_one (mul_natCast_im_pos (hmr_im r hr) hn.pos)
      rw [hurwitzLerchZeta_zero_one_eq_inv_one_sub hnorm_n, hexp_n]
      ring
    have hsum_congr :
        (∑ p ∈ Finset.range n,
          (1 - 2 *
            (Complex.exp
                (2 * Complex.I * (mr r * (n : ℂ) + (π : ℂ) * (p : ℂ) * (q : ℂ)) / (n : ℂ)) *
              hurwitzLerchZeta
                (-Complex.exp (2 * Complex.I * (mr r + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
                0 1))) =
        (∑ p ∈ Finset.range n,
          (1 - 2 *
            ((r : ℂ) *
              Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) /
            (1 + (r : ℂ) *
              Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))))) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [h_lhs p]
      ring
    calc (∑ p ∈ Finset.range n,
          (1 - 2 *
            ((r : ℂ) *
              Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) /
            (1 + (r : ℂ) *
              Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))))
        = (∑ p ∈ Finset.range n,
            (1 - 2 *
              (Complex.exp
                  (2 * Complex.I * (mr r * (n : ℂ) + (π : ℂ) * (p : ℂ) * (q : ℂ)) / (n : ℂ)) *
                hurwitzLerchZeta
                  (-Complex.exp (2 * Complex.I * (mr r + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
                  0 1))) := hsum_congr.symm
      _ = (n : ℂ) * (1 - 2 *
            (Complex.exp (2 * Complex.I * mr r * (n : ℂ)) *
              hurwitzLerchZeta (-Complex.exp (2 * Complex.I * mr r * (n : ℂ))) 0 1)) := by
          simpa only [mul_assoc, one_mul] using hmain
      _ = (n : ℂ) *
            (1 - 2 * ((r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))) /
              (1 + (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ)))) := by
          rw [h_rhs]
          ring
  have hofReal : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlimL :
      Tendsto
        (fun r : ℝ ↦
          ∑ p ∈ Finset.range n,
            (1 - 2 *
              ((r : ℂ) *
                Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) /
              (1 + (r : ℂ) *
                Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (-Complex.I *
          ∑ p ∈ Finset.range n, Complex.tan (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) := by
    rw [Finset.mul_sum]
    refine tendsto_sum_range fun p hp ↦ ?_
    obtain ⟨hden, hval⟩ := one_sub_two_mul_exp_div_one_add_exp_eq_neg_I_mul_tan (hm p hp)
    rw [← hval]
    have hnum :
        Tendsto
          (fun r : ℝ ↦
            2 * ((r : ℂ) *
              Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))))
          (𝓝[<] (1 : ℝ))
          (𝓝 (2 * Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))) := by
      simpa using (tendsto_const_nhds.mul (hofReal.mul tendsto_const_nhds))
    have hden_lim :
        Tendsto
          (fun r : ℝ ↦
            1 + (r : ℂ) *
              Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 + Complex.exp (2 * Complex.I * (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))))) := by
      simpa using (tendsto_const_nhds.add (hofReal.mul tendsto_const_nhds))
    exact tendsto_const_nhds.sub (hnum.div hden_lim hden)
  have hlimR :
      Tendsto
        (fun r : ℝ ↦
          (n : ℂ) *
            (1 - 2 * ((r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))) /
              (1 + (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ)))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (-Complex.I * ((n : ℂ) * Complex.tan (m * (n : ℂ))))) := by
    have hmn_assoc : 2 * Complex.I * m * (n : ℂ) = 2 * Complex.I * (m * (n : ℂ)) := by ring
    obtain ⟨hden0, hval⟩ := one_sub_two_mul_exp_div_one_add_exp_eq_neg_I_mul_tan hmn
    have hden : 1 + Complex.exp (2 * Complex.I * m * (n : ℂ)) ≠ 0 := by rwa [hmn_assoc]
    have hlim_sub :
        Tendsto
          (fun r : ℝ ↦
            1 - 2 * ((r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))) /
              (1 + (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))))
          (𝓝[<] (1 : ℝ))
          (𝓝 (1 - 2 * Complex.exp (2 * Complex.I * m * (n : ℂ)) /
            (1 + Complex.exp (2 * Complex.I * m * (n : ℂ))))) := by
      have hpow : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using hofReal.pow n
      have hnum :
          Tendsto
            (fun r : ℝ ↦ 2 * ((r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))))
            (𝓝[<] (1 : ℝ))
            (𝓝 (2 * Complex.exp (2 * Complex.I * m * (n : ℂ)))) := by
        simpa using (tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds))
      have hden_lim :
          Tendsto
            (fun r : ℝ ↦ 1 + (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ)))
            (𝓝[<] (1 : ℝ))
            (𝓝 (1 + Complex.exp (2 * Complex.I * m * (n : ℂ)))) := by
        simpa using (tendsto_const_nhds.add (hpow.mul tendsto_const_nhds))
      exact tendsto_const_nhds.sub (hnum.div hden_lim hden)
    have hmul := tendsto_const_nhds (x := (n : ℂ)).mul hlim_sub
    have htarget :
        (n : ℂ) *
          (1 - 2 * Complex.exp (2 * Complex.I * m * (n : ℂ)) /
            (1 + Complex.exp (2 * Complex.I * m * (n : ℂ)))) =
        -Complex.I * ((n : ℂ) * Complex.tan (m * (n : ℂ))) := by
      rw [hmn_assoc, hval]
      ring
    rwa [htarget] at hmul
  have hlimL' :
      Tendsto
        (fun r : ℝ ↦
          (n : ℂ) *
            (1 - 2 * ((r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ))) /
              (1 + (r : ℂ) ^ n * Complex.exp (2 * Complex.I * m * (n : ℂ)))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (-Complex.I *
          ∑ p ∈ Finset.range n, Complex.tan (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)))) :=
    hlimL.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one) hid_r)
  have heq := tendsto_nhds_unique hlimL' hlimR
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) heq

private lemma cos_add_natCast_mul_pi (z : ℂ) (q : ℕ) :
    Complex.cos (z + (q : ℂ) * (π : ℂ)) = (-1 : ℂ) ^ q * Complex.cos z := by
  induction q with
  | zero => simp
  | succ q ih =>
    have harg : z + ((q + 1 : ℕ) : ℂ) * (π : ℂ) = (z + (q : ℂ) * (π : ℂ)) + (π : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.cos_add_pi, ih, pow_succ']
    ring

/-- Prime-indexed finite tangent sum identity (degenerate case `k = 0`):
for every odd prime `n` (`n ≠ 2`), positive integer `q` with `¬ n ∣ q`, and complex number `m`
with nonvanishing cosines,
$$\sum_{p=0}^{n-1} \tan\left(m + \frac{\pi p q}{n}\right) = n \tan(m n).$$ -/
theorem sum_range_tan_prime {n q : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (hq : ¬ n ∣ q)
    (m : ℂ)
    (hm : ∀ p ∈ Finset.range n, Complex.cos (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) ≠ 0)
    (hmn : Complex.cos (m * (n : ℂ)) ≠ 0) :
    (∑ p ∈ Finset.range n, Complex.tan (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
      (n : ℂ) * Complex.tan (m * (n : ℂ)) := by
  rcases le_total 0 m.im with hm_pos | hm_neg
  · exact sum_range_tan_prime_of_im_nonneg hn hn2 hq hm_pos hm hmn
  · let m' : ℂ := -(m - (π : ℂ) * (q : ℂ) / (n : ℂ))
    have hm'_im : 0 ≤ m'.im := by
      dsimp only [m']
      have hreal : (((π * (q : ℝ) / (n : ℝ) : ℝ) : ℂ)) = (π : ℂ) * (q : ℂ) / (n : ℂ) := by
        push_cast
        rfl
      rw [neg_im, sub_im, ← hreal, ofReal_im, sub_zero]
      linarith
    have hreflect_shift : ∀ p ∈ Finset.range n,
        m' + ((n - 1 - p : ℕ) : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ) =
          -(m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) + (q : ℂ) * (π : ℂ) := by
      intro p hp
      dsimp only [m']
      have hp_le : p ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hp)
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
      rw [Nat.cast_sub hp_le, Nat.cast_sub hn.pos]
      push_cast
      field_simp [hn0]
      ring
    have hcos_m' : ∀ p ∈ Finset.range n,
        Complex.cos (m' + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ)) ≠ 0 := by
      intro p hp
      have hp_lt : p < n := Finset.mem_range.mp hp
      have hidx : (n - 1 - p) ∈ Finset.range n := by
        rw [Finset.mem_range]
        omega
      have heq_p : p = n - 1 - (n - 1 - p) := by omega
      rw [heq_p, hreflect_shift (n - 1 - p) hidx, cos_add_natCast_mul_pi, Complex.cos_neg]
      exact mul_ne_zero (pow_ne_zero q (by norm_num)) (hm (n - 1 - p) hidx)
    have hcos_m'n : Complex.cos (m' * (n : ℂ)) ≠ 0 := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
      have harg : m' * (n : ℂ) = -(m * (n : ℂ)) + (q : ℂ) * (π : ℂ) := by
        dsimp only [m']
        field_simp [hn0]
        ring
      rw [harg, cos_add_natCast_mul_pi, Complex.cos_neg]
      exact mul_ne_zero (pow_ne_zero q (by norm_num)) hmn
    have hsum_m' := sum_range_tan_prime_of_im_nonneg hn hn2 hq hm'_im hcos_m' hcos_m'n
    have hrefl :
        (∑ p ∈ Finset.range n, Complex.tan (m' + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) =
          -(∑ p ∈ Finset.range n, Complex.tan (m + (p : ℂ) * (π : ℂ) * (q : ℂ) / (n : ℂ))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hreflect_shift p hp, Complex.tan_add_nat_mul_pi, Complex.tan_neg]
    have hmn_tan : Complex.tan (m' * (n : ℂ)) = -Complex.tan (m * (n : ℂ)) := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
      have harg : m' * (n : ℂ) = -(m * (n : ℂ)) + (q : ℂ) * (π : ℂ) := by
        dsimp only [m']
        field_simp [hn0]
        ring
      rw [harg, Complex.tan_add_nat_mul_pi, Complex.tan_neg]
    rw [hrefl, hmn_tan] at hsum_m'
    linear_combination -hsum_m'

end Papers.arxiv_2204_03821

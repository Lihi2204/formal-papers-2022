module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "The q-Binomial
   Coefficient for Negative Arguments and Some q-Binomial Summation Identities",
   arXiv:2211.08256, https://arxiv.org/abs/2211.08256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08256.NegativeArguments
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Some $q$-Binomial Summation Identities

This module formalizes Section 3 ("Some q-Binomial Summation Identities") of M. J. Kronenburg,
*The q-Binomial Coefficient for Negative Arguments and Some q-Binomial Summation Identities*
(`arXiv:2211.08256`), under standard Lean axioms:

1. **Finite and negative-power $q$-binomial theorems and product rules**:
   the finite $q$-binomial expansion $\prod_{k = 0}^{n - 1} (1 + x q^k) = \sum_{k = 0}^n
   q^{\binom{k}{2}} \binom{n}{k}_q x^k$, the analytic negative-power $q$-binomial series
   $\bigl(\prod_{k = 0}^{n - 1} (1 - x q^k)\bigr)^{-1} = \sum_{k = 0}^\infty
   \binom{n + k - 1}{n - 1}_q x^k$ for $\lVert q \rVert < 1$ and $\lVert x \rVert < 1$ across all
   $n \in \mathbb{N}$ (including $n = 0$), and the multiplicative, reciprocal, and quotient
   shifted-product identities.
2. **$q$-Chu--Vandermonde summation identity**:
   the polynomial generating-function product and denominator-free convolution identity over any
   commutative ring, together with the full integer-argument $q$-Chu--Vandermonde identity
   $\sum_{k = 0}^n q^{(a - k)(n - k)} \binom{a}{k}_q \binom{b}{n - k}_q = \binom{a + b}{n}_q$ and
   its dual-exponent form with $q^{(b - n + k) k}$ for all $a, b \in \mathbb{Z}$ and
   $n \in \mathbb{N}$ over any field with $q \ne 0$.
3. **Upper-index $q$-binomial convolution identity**:
   the infinite-series product identity, the integer-argument convolution
   $\sum_{k = 0}^n q^{(b + 1) k} \binom{a + k}{a}_q \binom{b + n - k}{b}_q =
   \binom{n + a + b + 1}{n}_q$ and its dual-exponent and shifted-index forms for all
   $a, b \in \mathbb{Z}$ and $n \in \mathbb{N}$ when $q \ne 0$, and the natural-parameter versions
   over arbitrary commutative rings.
4. **Alternating mixed $q$-binomial summation identity and vanishing specializations**:
   the mixed series-polynomial product identity, the unified and two-branch evaluations of
   $\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{a}{k}_q \binom{b + n - k}{b}_q$ across all
   $a, b \in \mathbb{Z}$ and $n \in \mathbb{N}$ (plus the natural-parameter commutative-ring form),
   and the Kronecker-delta specializations at $b = a - 1$ and at $a = n, b = 0$.

## Main declarations

* `Papers.arxiv_2211_08256.prod_one_add_mul_pow_eq_sum`,
  `Papers.arxiv_2211_08256.prod_one_add_mul_pow_eq_sum_qBinomInt`,
  `Papers.arxiv_2211_08256.hasSum_qBinomInt_neg_pow`,
  `Papers.arxiv_2211_08256.inv_prod_one_sub_eq_tsum_qBinomInt`,
  `Papers.arxiv_2211_08256.prod_one_add_mul_pow_add`,
  `Papers.arxiv_2211_08256.inv_prod_one_sub_mul_inv_prod_eq`,
  `Papers.arxiv_2211_08256.prod_one_add_div_prod_eq`:
  finite and negative-power $q$-binomial expansions and shifted product rules.
* `Papers.arxiv_2211_08256.sum_qBinom_mul_sum_qBinom_pow_eq`,
  `Papers.arxiv_2211_08256.sum_pow_choose_qBinom_mul_eq`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_chuVandermonde`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_chuVandermonde_dual`:
  polynomial convolution identity and primary/dual integer-argument $q$-Chu--Vandermonde theorems.
* `Papers.arxiv_2211_08256.tsum_qBinomInt_mul_tsum_qBinomInt_eq`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_upper_conv`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_upper_conv_dual`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_pred_upper_conv`,
  `Papers.arxiv_2211_08256.sum_qBinom_upper_conv`,
  `Papers.arxiv_2211_08256.sum_qBinom_upper_conv_dual`:
  upper-index $q$-binomial convolution identities for integer and natural parameters.
* `Papers.arxiv_2211_08256.sum_qBinom_mul_tsum_qBinomInt_alt_eq`,
  `Papers.arxiv_2211_08256.sum_alt_qBinomInt_mul_upper_eq`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_mul_pred_upper_alt`,
  `Papers.arxiv_2211_08256.sum_alt_qBinomInt_mul_upper`,
  `Papers.arxiv_2211_08256.sum_alt_qBinom_mul_upper`,
  `Papers.arxiv_2211_08256.sum_alt_qBinomInt_pred`,
  `Papers.arxiv_2211_08256.sum_alt_qBinom_pred`,
  `Papers.arxiv_2211_08256.sum_alt_qBinom_self_zero`,
  `Papers.arxiv_2211_08256.sum_alt_qBinomInt_self_zero`,
  `Papers.arxiv_2211_08256.qBinomInt_summation_witness`:
  alternating mixed $q$-binomial summation identities, Kronecker-delta special cases, and concrete
  negative-argument witness.

## Source correspondence

* `main.tex` (Section 3, lines 235–338):
  -  (lines 242–244): `Papers.arxiv_2211_08256.prod_one_add_mul_pow_eq_sum`,
    `Papers.arxiv_2211_08256.prod_one_add_mul_pow_eq_sum_qBinomInt`.
  -  (lines 245–247): `Papers.arxiv_2211_08256.hasSum_qBinomInt_neg_pow`,
    `Papers.arxiv_2211_08256.inv_prod_one_sub_eq_tsum_qBinomInt`.
  -  and reciprocal/quotient forms (lines 249–251, 288–291, 319–321):
    `Papers.arxiv_2211_08256.prod_one_add_mul_pow_add`,
    `Papers.arxiv_2211_08256.inv_prod_one_sub_mul_inv_prod_eq`,
    `Papers.arxiv_2211_08256.prod_one_add_div_prod_eq`.
  -  and dual-exponent remark (lines 255–280):
    `Papers.arxiv_2211_08256.sum_qBinom_mul_sum_qBinom_pow_eq`,
    `Papers.arxiv_2211_08256.sum_pow_choose_qBinom_mul_eq`,
    `Papers.arxiv_2211_08256.sum_qBinomInt_chuVandermonde`,
    `Papers.arxiv_2211_08256.sum_qBinomInt_chuVandermonde_dual`.
  -  and dual-exponent remark (lines 281–306):
    `Papers.arxiv_2211_08256.tsum_qBinomInt_mul_tsum_qBinomInt_eq`,
    `Papers.arxiv_2211_08256.sum_qBinomInt_pred_upper_conv`,
    `Papers.arxiv_2211_08256.sum_qBinomInt_upper_conv`,
    `Papers.arxiv_2211_08256.sum_qBinomInt_upper_conv_dual`,
    `Papers.arxiv_2211_08256.sum_qBinom_upper_conv`,
    `Papers.arxiv_2211_08256.sum_qBinom_upper_conv_dual`.
  -  (lines 307–336):
    `Papers.arxiv_2211_08256.sum_qBinom_mul_tsum_qBinomInt_alt_eq`,
    `Papers.arxiv_2211_08256.sum_qBinomInt_mul_pred_upper_alt`,
    `Papers.arxiv_2211_08256.sum_alt_qBinomInt_mul_upper_eq`,
    `Papers.arxiv_2211_08256.sum_alt_qBinomInt_mul_upper`,
    `Papers.arxiv_2211_08256.sum_alt_qBinom_mul_upper`.
  - Special cases $b = a - 1$ and $a = n, b = 0$ (line 337):
    `Papers.arxiv_2211_08256.sum_alt_qBinomInt_pred`,
    `Papers.arxiv_2211_08256.sum_alt_qBinom_pred`,
    `Papers.arxiv_2211_08256.sum_alt_qBinom_self_zero`,
    `Papers.arxiv_2211_08256.sum_alt_qBinomInt_self_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08256

section Helpers

open scoped Polynomial

private lemma int_two_dvd_mul_sub_one (x : ℤ) : 2 ∣ x * (x - 1) := by
  rcases Int.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (2 * r - 1), by ring⟩
  · exact ⟨(2 * r + 1) * r, by ring⟩

private lemma int_two_mul_ediv_sub_one (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
  Int.mul_ediv_cancel' (int_two_dvd_mul_sub_one x)

private lemma int_two_mul_ediv_add_one (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) := by
  rw [show x * (x + 1) = (x + 1) * ((x + 1) - 1) by ring]
  exact int_two_mul_ediv_sub_one (x + 1)

private lemma nat_choose_two_cast_int (k : ℕ) :
    ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  cases k with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, Nat.add_sub_cancel, Int.natCast_ediv,
      Nat.cast_mul, Nat.cast_ofNat]

private lemma neg_one_pow_sq {R : Type*} [Ring R] (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma poly_int_X_ne_zero_in_frac :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) Polynomial.X ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ)))).mpr
    Polynomial.X_ne_zero

private lemma eval₂_int_cast_X {R : Type*} [CommRing R] (q : R) :
    (Polynomial.eval₂RingHom (Int.castRingHom R) q) Polynomial.X = q := by
  simp [Polynomial.eval₂_X]

private lemma eval₂_int_cast_qBinom {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (Polynomial.eval₂RingHom (Int.castRingHom R) q)
        (QAnalogue.qBinom (Polynomial.X : Polynomial ℤ) n k) = QAnalogue.qBinom q n k := by
  simpa [Polynomial.eval₂_X] using
    QAnalogue.map_qBinom (Polynomial.eval₂RingHom (Int.castRingHom R) q) Polynomial.X n k

private lemma qBinomInt_shift_neg_upper {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (b : ℤ) {n k : ℕ} (hkn : k ≤ n) :
    qBinomInt q (b + (n : ℤ) - (k : ℤ)) b =
      (-1 : K) ^ (n - k) *
        q ^ ((b + ((n - k : ℕ) : ℤ)) * ((n - k : ℕ) : ℤ) -
          ((n - k : ℕ) : ℤ) * (((n - k : ℕ) : ℤ) - 1) / 2) *
        qBinomInt q (-b - 1) ((n : ℤ) - (k : ℤ)) := by
  have hr_cast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn
  rw [show b + (n : ℤ) - (k : ℤ) = b + ((n - k : ℕ) : ℤ) by rw [hr_cast]; ring,
    qBinomInt_symm q (b + ((n - k : ℕ) : ℤ)) b, add_sub_cancel_left,
    qBinomInt_ofNat_eq_neg_upper hq (b + ((n - k : ℕ) : ℤ)) (n - k),
    show -(b + ((n - k : ℕ) : ℤ)) + ((n - k : ℕ) : ℤ) - 1 = -b - 1 by ring, hr_cast]

end Helpers

/-! ### Finite and negative-power $q$-binomial theorems and product rules -/

section QBinomialTheoremsAndProductRules

/-- Finite $q$-binomial expansion $\prod_{k = 0}^{n - 1} (1 + x q^k) = \sum_{k = 0}^n
q^{\binom{k}{2}} \binom{n}{k}_q x^k$ in any commutative ring `R`. -/
theorem prod_one_add_mul_pow_eq_sum {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + x * q ^ k)) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * x ^ k := by
  have hpoch := QCalculus.qPochhammer_eq_sum_qBinom (-x) q n
  rw [TauCeti.qPochhammer_def] at hpoch
  rw [Finset.prod_congr rfl fun k _ ↦ (by ring : 1 + x * q ^ k = 1 - -x * q ^ k), hpoch]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hxpow : (-x) ^ k = (-1 : R) ^ k * x ^ k := by rw [neg_eq_neg_one_mul x, mul_pow]
  calc (-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k * (-x) ^ k
      = ((-1 : R) ^ k * (-1 : R) ^ k) *
          (q ^ (k.choose 2) * QAnalogue.qBinom q n k * x ^ k) := by rw [hxpow]; ring
    _ = q ^ (k.choose 2) * QAnalogue.qBinom q n k * x ^ k := by rw [neg_one_pow_sq, one_mul]

/-- Finite $q$-binomial expansion $\prod_{k = 0}^{n - 1} (1 + x q^k) = \sum_{k = 0}^n
q^{\binom{k}{2}} \binom{n}{k}_q x^k$ expressed via `qBinomInt` over any field `K`. -/
theorem prod_one_add_mul_pow_eq_sum_qBinomInt {K : Type*} [Field K] (x q : K) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + x * q ^ k)) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * qBinomInt q (n : ℤ) (k : ℤ) * x ^ k := by
  rw [prod_one_add_mul_pow_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [qBinomInt_natCast]

/-- Analytic negative-power $q$-binomial theorem (`HasSum` form): for $\lVert q \rVert < 1$,
$\lVert x \rVert < 1$, and every $n \in \mathbb{N}$ (including $n = 0$),
$\sum_{k = 0}^\infty \binom{n + k - 1}{n - 1}_q x^k =
\bigl(\prod_{k = 0}^{n - 1} (1 - x q^k)\bigr)^{-1}$. -/
theorem hasSum_qBinomInt_neg_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q x : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ qBinomInt q ((n : ℤ) + (k : ℤ) - 1) ((n : ℤ) - 1) * x ^ k)
      ((∏ k ∈ Finset.range n, (1 - x * q ^ k))⁻¹) := by
  cases n with
  | zero =>
    rw [Finset.prod_range_zero, inv_one]
    have h0 : qBinomInt q (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1) (((0 : ℕ) : ℤ) - 1) * x ^ 0 = 1 := by
      rw [show ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1 = -1 by decide,
        show ((0 : ℕ) : ℤ) - 1 = -1 by decide, qBinomInt_self, pow_zero, mul_one]
    rw [← h0]
    refine hasSum_single 0 fun k hk ↦ ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [show ((0 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega,
      show ((0 : ℕ) : ℤ) - 1 = -1 by decide,
      qBinomInt_eq_zero_of_neg q (Int.natCast_nonneg r) (by decide), zero_mul]
  | succ m =>
    have hpow := QCalculus.hasSum_qBinomial_pow (m + 1) hq hx
    rw [one_div, TauCeti.qPochhammer_def] at hpow
    refine hpow.congr_fun fun k ↦ ?_
    have hle : k ≤ m + k := Nat.le_add_left k m
    have hsub : m + k - k = m := Nat.add_sub_cancel_right m k
    have hsymm_nat : QAnalogue.qBinom q (m + k) m = QAnalogue.qBinom q (m + k) k := by
      simpa only [hsub] using QAnalogue.qBinom_sub_self q hle
    have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    rw [show ((m + 1 : ℕ) : ℤ) + (k : ℤ) - 1 = ((m + k : ℕ) : ℤ) by omega,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, qBinomInt_natCast, hsymm_nat,
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hle, hsub,
      TauCeti.qPochhammer_add q q m k, ← pow_succ' q m]
    congr 1; field_simp [hqm, hqk]

/-- Analytic negative-power $q$-binomial theorem (`tsum` form): for $\lVert q \rVert < 1$,
$\lVert x \rVert < 1$, and every $n \in \mathbb{N}$ (including $n = 0$),
$\bigl(\prod_{k = 0}^{n - 1} (1 - x q^k)\bigr)^{-1} =
\sum_{k = 0}^\infty \binom{n + k - 1}{n - 1}_q x^k$. -/
theorem inv_prod_one_sub_eq_tsum_qBinomInt {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 - x * q ^ k))⁻¹ =
      ∑' k : ℕ, qBinomInt q ((n : ℤ) + (k : ℤ) - 1) ((n : ℤ) - 1) * x ^ k :=
  (hasSum_qBinomInt_neg_pow hq hx n).tsum_eq.symm

/-- Multiplicative shifted-product rule
$\bigl(\prod_{k = 0}^{a - 1} (1 + x q^k)\bigr) \bigl(\prod_{k = 0}^{b - 1} (1 + x q^{a + k})\bigr) =
\prod_{k = 0}^{a + b - 1} (1 + x q^k)$ in any commutative semiring `R`. -/
theorem prod_one_add_mul_pow_add {R : Type*} [CommSemiring R] (x q : R) (a b : ℕ) :
    (∏ k ∈ Finset.range a, (1 + x * q ^ k)) * (∏ k ∈ Finset.range b, (1 + x * q ^ (a + k))) =
      ∏ k ∈ Finset.range (a + b), (1 + x * q ^ k) :=
  (Finset.prod_range_add (fun k ↦ 1 + x * q ^ k) a b).symm

/-- Reciprocal shifted-product rule
$\bigl(\prod_{k = 0}^{a - 1} (1 - x q^k)\bigr)^{-1}
\bigl(\prod_{k = 0}^{b - 1} (1 - x q^{a + k})\bigr)^{-1} =
\bigl(\prod_{k = 0}^{a + b - 1} (1 - x q^k)\bigr)^{-1}$ over any field `K`. -/
theorem inv_prod_one_sub_mul_inv_prod_eq {K : Type*} [Field K] (x q : K) (a b : ℕ) :
    (∏ k ∈ Finset.range a, (1 - x * q ^ k))⁻¹ * (∏ k ∈ Finset.range b, (1 - x * q ^ (a + k)))⁻¹ =
      (∏ k ∈ Finset.range (a + b), (1 - x * q ^ k))⁻¹ := by
  rw [← mul_inv, ← Finset.prod_range_add (fun k ↦ 1 - x * q ^ k) a b]

/-- Quotient shifted-product rule
$\frac{\prod_{k = 0}^{a - 1} (1 + x q^k)}{\prod_{k = 0}^{b - 1} (1 - (-x) q^k)} =
\prod_{k = 0}^{a - b - 1} (1 + x q^{b + k})$ for $b \le a$ when the denominator product is
nonzero. -/
theorem prod_one_add_div_prod_eq {K : Type*} [Field K] (x q : K) {a b : ℕ} (hba : b ≤ a)
    (hden : (∏ k ∈ Finset.range b, (1 - (-x) * q ^ k)) ≠ 0) :
    (∏ k ∈ Finset.range a, (1 + x * q ^ k)) / (∏ k ∈ Finset.range b, (1 - (-x) * q ^ k)) =
      ∏ k ∈ Finset.range (a - b), (1 + x * q ^ (b + k)) := by
  rw [div_eq_iff hden, Finset.prod_congr rfl fun k _ ↦ (by ring : 1 - (-x) * q ^ k = 1 + x * q ^ k),
    mul_comm, prod_one_add_mul_pow_add x q b (a - b), Nat.add_sub_of_le hba]

end QBinomialTheoremsAndProductRules

/-! ### $q$-Chu--Vandermonde summation identity -/

section QChuVandermonde

open scoped Polynomial

/-- Polynomial generating-function product identity
$\bigl(\sum_{k = 0}^a q^{\binom{k}{2}} \binom{a}{k}_q x^k\bigr)
\bigl(\sum_{k = 0}^b q^{\binom{k}{2}} \binom{b}{k}_q q^{a k} x^k\bigr) =
\sum_{k = 0}^{a + b} q^{\binom{k}{2}} \binom{a + b}{k}_q x^k$ in any commutative ring `R`. -/
theorem sum_qBinom_mul_sum_qBinom_pow_eq {R : Type*} [CommRing R] (x q : R) (a b : ℕ) :
    (∑ k ∈ Finset.range (a + 1), q ^ (k.choose 2) * QAnalogue.qBinom q a k * x ^ k) *
        (∑ k ∈ Finset.range (b + 1),
          q ^ (k.choose 2) * QAnalogue.qBinom q b k * q ^ (a * k) * x ^ k) =
      ∑ k ∈ Finset.range (a + b + 1), q ^ (k.choose 2) * QAnalogue.qBinom q (a + b) k * x ^ k := by
  have h2 :
      (∏ k ∈ Finset.range b, (1 + x * q ^ (a + k))) =
        ∑ k ∈ Finset.range (b + 1),
          q ^ (k.choose 2) * QAnalogue.qBinom q b k * q ^ (a * k) * x ^ k := by
    rw [Finset.prod_congr rfl fun k _ ↦
        (by rw [pow_add]; ring : 1 + x * q ^ (a + k) = 1 + (x * q ^ a) * q ^ k),
      prod_one_add_mul_pow_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← pow_mul]; ring
  rw [← prod_one_add_mul_pow_eq_sum x q a, ← h2, prod_one_add_mul_pow_add,
    prod_one_add_mul_pow_eq_sum]

private lemma coeff_sum_qBinom_poly {R : Type*} [CommRing R] (c q : R) (m j : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        Polynomial.C (q ^ (k.choose 2) * QAnalogue.qBinom q m k * c ^ k) *
          (Polynomial.X : R[X]) ^ k).coeff j =
      q ^ (j.choose 2) * QAnalogue.qBinom q m j * c ^ j := by
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
          Polynomial.C (q ^ (k.choose 2) * QAnalogue.qBinom q m k * c ^ k) *
            (Polynomial.X : R[X]) ^ k).coeff j =
        ∑ k ∈ Finset.range n,
          (Polynomial.C (q ^ (k.choose 2) * QAnalogue.qBinom q m k * c ^ k) *
            (Polynomial.X : R[X]) ^ k).coeff j := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add, ih]
  rw [hsum, Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro k _ hkj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · exact absurd h.symm hkj
    · rw [mul_zero]
  · intro hj
    have hmj : m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    rw [QAnalogue.qBinom_eq_zero_of_lt q hmj, mul_zero, zero_mul, map_zero, zero_mul,
      Polynomial.coeff_zero]

/-- Denominator-free polynomial-convolution $q$-Chu--Vandermonde identity in any commutative ring
`R`: $\sum_{k = 0}^n q^{\binom{k}{2}} \binom{a}{k}_q q^{\binom{n - k}{2}} \binom{b}{n - k}_q
q^{a(n - k)} = q^{\binom{n}{2}} \binom{a + b}{n}_q$. -/
theorem sum_pow_choose_qBinom_mul_eq {R : Type*} [CommRing R] (q : R) (a b n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ (k.choose 2) * QAnalogue.qBinom q a k *
          (q ^ ((n - k).choose 2) * QAnalogue.qBinom q b (n - k) * q ^ (a * (n - k)))) =
      q ^ (n.choose 2) * QAnalogue.qBinom q (a + b) n := by
  have hpoly := sum_qBinom_mul_sum_qBinom_pow_eq (Polynomial.X : R[X]) (Polynomial.C q) a b
  have hmap : ∀ m k : ℕ,
      QAnalogue.qBinom (Polynomial.C q : R[X]) m k = Polynomial.C (QAnalogue.qBinom q m k) :=
    fun m k ↦ (QAnalogue.map_qBinom Polynomial.C q m k).symm
  have hF (m : ℕ) :
      (∑ k ∈ Finset.range (m + 1),
          (Polynomial.C q : R[X]) ^ (k.choose 2) *
            QAnalogue.qBinom (Polynomial.C q : R[X]) m k * Polynomial.X ^ k) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (q ^ (k.choose 2) * QAnalogue.qBinom q m k * (1 : R) ^ k) *
            Polynomial.X ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hmap, one_pow, mul_one, ← map_pow, ← map_mul]
  have hF2 :
      (∑ k ∈ Finset.range (b + 1),
          (Polynomial.C q : R[X]) ^ (k.choose 2) * QAnalogue.qBinom (Polynomial.C q : R[X]) b k *
            (Polynomial.C q : R[X]) ^ (a * k) * Polynomial.X ^ k) =
        ∑ k ∈ Finset.range (b + 1),
          Polynomial.C (q ^ (k.choose 2) * QAnalogue.qBinom q b k * (q ^ a) ^ k) *
            Polynomial.X ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hmap, ← pow_mul, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  rw [hF a, hF2, hF (a + b)] at hpoly
  have hcoeff := congrArg (fun P : R[X] ↦ P.coeff n) hpoly
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_sum_qBinom_poly 1 q (a + b) n, one_pow, mul_one] at hcoeff
  rw [← hcoeff]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_sum_qBinom_poly 1 q a k, coeff_sum_qBinom_poly (q ^ a) q b (n - k),
      one_pow, mul_one, ← pow_mul]

section IntegerChuVandermonde

variable {K : Type*} [Field K]

private def chuVandermondeSum (q : K) (a b : ℤ) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n + 1),
    q ^ ((a - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) *
      qBinomInt q a (k : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ))

private lemma chuVandermondeSum_def (q : K) (a b : ℤ) (n : ℕ) :
    chuVandermondeSum q a b n =
      ∑ k ∈ Finset.range (n + 1),
        q ^ ((a - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) *
          qBinomInt q a (k : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ)) := rfl

private lemma chuVandermondeSum_zero_left (q : K) (b : ℤ) (n : ℕ) :
    chuVandermondeSum q 0 b n = qBinomInt q b (n : ℤ) := by
  rw [chuVandermondeSum_def, Finset.sum_range_succ' _ n]
  have htail :
      (∑ k ∈ Finset.range n,
          q ^ (((0 : ℤ) - ((k + 1 : ℕ) : ℤ)) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ))) *
            qBinomInt q 0 ((k + 1 : ℕ) : ℤ) *
            qBinomInt q b ((n : ℤ) - ((k + 1 : ℕ) : ℤ))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [qBinomInt_ofNat_right, qBinomUpper_zero_left_succ, mul_zero, zero_mul]
  rw [htail, zero_add]; simp

private lemma chuVandermondeSum_zero_right (q : K) (a b : ℤ) :
    chuVandermondeSum q a b 0 = 1 := by
  rw [chuVandermondeSum_def, Finset.sum_range_one]; simp

private lemma qBinomInt_succ_succ_ofNat {q : K} (hq : q ≠ 0) (u : ℤ) (r : ℕ) :
    qBinomInt q (u + 1) ((r + 1 : ℕ) : ℤ) =
      q ^ (r + 1) * qBinomInt q u ((r + 1 : ℕ) : ℤ) + qBinomInt q u (r : ℤ) := by
  simpa only [qBinomInt_ofNat_right] using qBinomUpper_succ_succ hq u r

private lemma chuVandermondeSum_succ_succ {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    chuVandermondeSum q (a + 1) b (n + 1) =
      q ^ (n + 1) * chuVandermondeSum q a b (n + 1) + chuVandermondeSum q a b n := by
  rw [chuVandermondeSum_def, Finset.sum_range_succ' _ (n + 1)]
  have h0_exp :
      ((a + 1 - ((0 : ℕ) : ℤ)) * (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) =
        ((n + 1 : ℕ) : ℤ) + (a - ((0 : ℕ) : ℤ)) * (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) := by
    push_cast; ring
  have h0_term :
      q ^ ((a + 1 - ((0 : ℕ) : ℤ)) * (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) *
          qBinomInt q (a + 1) ((0 : ℕ) : ℤ) * qBinomInt q b (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) =
        q ^ (n + 1) *
          (q ^ ((a - ((0 : ℕ) : ℤ)) * (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) *
            qBinomInt q a ((0 : ℕ) : ℤ) * qBinomInt q b (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) := by
    rw [h0_exp, zpow_add₀ hq, zpow_natCast]; simp [mul_assoc]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          q ^ ((a + 1 - ((k + 1 : ℕ) : ℤ)) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))) *
            qBinomInt q (a + 1) ((k + 1 : ℕ) : ℤ) *
            qBinomInt q b (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))) =
        (∑ k ∈ Finset.range (n + 1),
            q ^ (n + 1) *
              (q ^ ((a - ((k + 1 : ℕ) : ℤ)) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))) *
                qBinomInt q a ((k + 1 : ℕ) : ℤ) *
                qBinomInt q b (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)))) +
          chuVandermondeSum q a b n := by
    rw [chuVandermondeSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp :
        (a - (k : ℤ)) * ((n : ℤ) - (k : ℤ)) + ((k + 1 : ℕ) : ℤ) =
          ((n + 1 : ℕ) : ℤ) + (a - ((k + 1 : ℕ) : ℤ)) * ((n : ℤ) - (k : ℤ)) := by
      push_cast; ring
    have hpow :
        q ^ ((a - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) * q ^ (k + 1) =
          q ^ (n + 1) * q ^ ((a - ((k + 1 : ℕ) : ℤ)) * ((n : ℤ) - (k : ℤ))) := by
      rw [← zpow_natCast q (k + 1), ← zpow_add₀ hq, hexp, zpow_add₀ hq, zpow_natCast]
    rw [show a + 1 - ((k + 1 : ℕ) : ℤ) = a - (k : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega,
      qBinomInt_succ_succ_ofNat hq a k]
    linear_combination qBinomInt q a ((k + 1 : ℕ) : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ)) * hpow
  rw [hsplit, h0_term, add_right_comm, chuVandermondeSum_def q a b (n + 1),
    Finset.sum_range_succ' _ (n + 1), mul_add, Finset.mul_sum]

/-- Integer-argument $q$-Chu--Vandermonde summation identity: for $q \ne 0$, arbitrary integers
$a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n q^{(a - k)(n - k)} \binom{a}{k}_q \binom{b}{n - k}_q = \binom{a + b}{n}_q$. -/
theorem sum_qBinomInt_chuVandermonde {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((a - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) *
          qBinomInt q a (k : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ))) =
      qBinomInt q (a + b) (n : ℤ) := by
  rw [← chuVandermondeSum_def]
  have hofNat : ∀ m r : ℕ, chuVandermondeSum q (m : ℤ) b r = qBinomInt q ((m : ℤ) + b) (r : ℤ) := by
    intro m; induction m with
    | zero => intro r; rw [Nat.cast_zero, zero_add, chuVandermondeSum_zero_left]
    | succ m ih =>
      intro r; cases r with
      | zero => simp [chuVandermondeSum_zero_right]
      | succ r =>
        rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega,
          chuVandermondeSum_succ_succ hq (m : ℤ) b r, ih (r + 1), ih r,
          show (m : ℤ) + 1 + b = ((m : ℤ) + b) + 1 by ring,
          qBinomInt_succ_succ_ofNat hq ((m : ℤ) + b) r]
  have hstep_down : ∀ (u : ℤ),
      (∀ r : ℕ, chuVandermondeSum q (u + 1) b r = qBinomInt q (u + 1 + b) (r : ℤ)) →
      ∀ r : ℕ, chuVandermondeSum q u b r = qBinomInt q (u + b) (r : ℤ) := by
    intro u hu r; induction r with
    | zero => simp [chuVandermondeSum_zero_right]
    | succ r ih_r =>
      apply mul_left_cancel₀ (pow_ne_zero (r + 1) hq)
      have hstep := chuVandermondeSum_succ_succ hq u b r
      have hpas := qBinomInt_succ_succ_ofNat hq (u + b) r
      rw [hu (r + 1)] at hstep
      rw [show (u + b) + 1 = u + 1 + b by ring] at hpas
      linear_combination -hstep + hpas - ih_r
  cases a with
  | ofNat m => exact hofNat m n
  | negSucc m =>
    induction m generalizing n with
    | zero => exact hstep_down (Int.negSucc 0) (fun r ↦ hofNat 0 r) n
    | succ m ih_m =>
      exact hstep_down (Int.negSucc (m + 1))
        (fun r ↦ by simpa [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega] using ih_m r) n

/-- Dual-exponent $q$-Chu--Vandermonde summation identity: for $q \ne 0$, arbitrary integers
$a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n q^{(b - n + k) k} \binom{a}{k}_q \binom{b}{n - k}_q = \binom{a + b}{n}_q$. -/
theorem sum_qBinomInt_chuVandermonde_dual {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((b - (n : ℤ) + (k : ℤ)) * (k : ℤ)) *
          qBinomInt q a (k : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ))) =
      qBinomInt q (a + b) (n : ℤ) := by
  have hcv := sum_qBinomInt_chuVandermonde hq b a n
  rw [← Finset.sum_range_reflect _ (n + 1), add_comm b a] at hcv
  rw [← hcv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Int.ofNat_sub hkn,
    show (n : ℤ) - ((n : ℤ) - (k : ℤ)) = (k : ℤ) by ring,
    show b - ((n : ℤ) - (k : ℤ)) = b - (n : ℤ) + (k : ℤ) by ring]
  ring

end IntegerChuVandermonde

end QChuVandermonde

/-! ### Upper-index $q$-binomial convolution identity -/

section UpperIndexConvolution

/-- Infinite-series generating-function product identity
$\bigl(\sum_{k = 0}^\infty \binom{a + k - 1}{a - 1}_q x^k\bigr)
\bigl(\sum_{k = 0}^\infty \binom{b + k - 1}{b - 1}_q q^{a k} x^k\bigr) =
\sum_{k = 0}^\infty \binom{a + b + k - 1}{a + b - 1}_q x^k$ for $\lVert q \rVert < 1$,
$\lVert x \rVert < 1$, and $a, b \in \mathbb{N}$. -/
theorem tsum_qBinomInt_mul_tsum_qBinomInt_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (a b : ℕ) :
    (∑' k : ℕ, qBinomInt q ((a : ℤ) + (k : ℤ) - 1) ((a : ℤ) - 1) * x ^ k) *
        (∑' k : ℕ, qBinomInt q ((b : ℤ) + (k : ℤ) - 1) ((b : ℤ) - 1) * q ^ (a * k) * x ^ k) =
      ∑' k : ℕ,
        qBinomInt q (((a + b : ℕ) : ℤ) + (k : ℤ) - 1) (((a + b : ℕ) : ℤ) - 1) * x ^ k := by
  have hxqa : ‖x * q ^ a‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hx
  have h2 :
      (∑' k : ℕ, qBinomInt q ((b : ℤ) + (k : ℤ) - 1) ((b : ℤ) - 1) * q ^ (a * k) * x ^ k) =
        (∏ k ∈ Finset.range b, (1 - x * q ^ (a + k)))⁻¹ := by
    rw [← Finset.prod_congr rfl fun k _ ↦
        (by rw [pow_add]; ring : 1 - x * q ^ a * q ^ k = 1 - x * q ^ (a + k)),
      inv_prod_one_sub_eq_tsum_qBinomInt hq hxqa b]
    exact tsum_congr fun k ↦ by rw [mul_pow, ← pow_mul]; ring
  rw [← inv_prod_one_sub_eq_tsum_qBinomInt hq hx a, h2, inv_prod_one_sub_mul_inv_prod_eq,
    inv_prod_one_sub_eq_tsum_qBinomInt hq hx (a + b)]

section IntegerUpperConv

variable {K : Type*} [Field K]

/-- Integer-argument upper-index $q$-binomial convolution identity: for $q \ne 0$, arbitrary
integers $a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n q^{(b + 1) k} \binom{a + k}{a}_q \binom{b + n - k}{b}_q =
\binom{n + a + b + 1}{n}_q$. -/
theorem sum_qBinomInt_upper_conv {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((b + 1) * (k : ℤ)) *
          qBinomInt q (a + (k : ℤ)) a * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      qBinomInt q ((n : ℤ) + a + b + 1) (n : ℤ) := by
  rw [qBinomInt_ofNat_eq_neg_upper hq ((n : ℤ) + a + b + 1) n,
    show -((n : ℤ) + a + b + 1) + (n : ℤ) - 1 = (-a - 1) + (-b - 1) by ring,
    ← sum_qBinomInt_chuVandermonde hq (-a - 1) (-b - 1) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let r : ℕ := n - k
  have hr_cast : (r : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn
  have hn_eq : (n : ℤ) = (k : ℤ) + (r : ℤ) := by omega
  have ha_term :
      qBinomInt q (a + (k : ℤ)) a =
        (-1 : K) ^ k * q ^ ((a + (k : ℤ)) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
          qBinomInt q (-a - 1) (k : ℤ) := by
    rw [qBinomInt_symm q (a + (k : ℤ)) a, add_sub_cancel_left,
      qBinomInt_ofNat_eq_neg_upper hq (a + (k : ℤ)) k,
      show -(a + (k : ℤ)) + (k : ℤ) - 1 = -a - 1 by ring]
  have hexp :
      (b + 1) * (k : ℤ) +
          ((a + (k : ℤ)) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) +
          ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) =
        (((n : ℤ) + a + b + 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) +
          ((-a - 1) - (k : ℤ)) * ((n : ℤ) - (k : ℤ)) := by
    have h1 := int_two_mul_ediv_sub_one (k : ℤ)
    have h2 := int_two_mul_ediv_sub_one (r : ℤ)
    have h3 := int_two_mul_ediv_sub_one ((k : ℤ) + (r : ℤ))
    rw [← hr_cast, hn_eq]
    have hlin :
        2 * ((b + 1) * (k : ℤ) +
              ((a + (k : ℤ)) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) +
              ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2)) -
          2 * ((((k : ℤ) + (r : ℤ) + a + b + 1) * ((k : ℤ) + (r : ℤ)) -
                ((k : ℤ) + (r : ℤ)) * ((k : ℤ) + (r : ℤ) - 1) / 2) +
              ((-a - 1) - (k : ℤ)) * (r : ℤ)) = 0 := by
      linear_combination -h1 - h2 + h3
    omega
  have hpow :
      q ^ ((b + 1) * (k : ℤ)) *
          q ^ ((a + (k : ℤ)) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
          q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) =
        q ^ (((n : ℤ) + a + b + 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
          q ^ (((-a - 1) - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq, hexp]
  have hsign : (-1 : K) ^ k * (-1 : K) ^ r = (-1 : K) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [ha_term, qBinomInt_shift_neg_upper hq b hkn]
  change q ^ ((b + 1) * (k : ℤ)) *
      ((-1 : K) ^ k * q ^ ((a + (k : ℤ)) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
        qBinomInt q (-a - 1) (k : ℤ)) *
      ((-1 : K) ^ r * q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) *
        qBinomInt q (-b - 1) ((n : ℤ) - (k : ℤ))) = _
  rw [show q ^ ((b + 1) * (k : ℤ)) *
        ((-1 : K) ^ k * q ^ ((a + (k : ℤ)) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
          qBinomInt q (-a - 1) (k : ℤ)) *
        ((-1 : K) ^ r * q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) *
          qBinomInt q (-b - 1) ((n : ℤ) - (k : ℤ))) =
      ((-1 : K) ^ k * (-1 : K) ^ r) *
        (q ^ ((b + 1) * (k : ℤ)) *
          q ^ ((a + (k : ℤ)) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
          q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2)) *
        qBinomInt q (-a - 1) (k : ℤ) * qBinomInt q (-b - 1) ((n : ℤ) - (k : ℤ)) by ring,
    hsign, hpow]
  ring

/-- Dual-exponent upper-index $q$-binomial convolution identity: for $q \ne 0$, arbitrary integers
$a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n q^{(a + 1)(n - k)} \binom{a + k}{a}_q \binom{b + n - k}{b}_q =
\binom{n + a + b + 1}{n}_q$. -/
theorem sum_qBinomInt_upper_conv_dual {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((a + 1) * ((n : ℤ) - (k : ℤ))) *
          qBinomInt q (a + (k : ℤ)) a * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      qBinomInt q ((n : ℤ) + a + b + 1) (n : ℤ) := by
  have huc := sum_qBinomInt_upper_conv hq b a n
  rw [← Finset.sum_range_reflect _ (n + 1),
    show (n : ℤ) + b + a + 1 = (n : ℤ) + a + b + 1 by ring] at huc
  rw [← huc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Int.ofNat_sub hkn,
    show a + (n : ℤ) - ((n : ℤ) - (k : ℤ)) = a + (k : ℤ) by ring,
    show b + ((n : ℤ) - (k : ℤ)) = b + (n : ℤ) - (k : ℤ) by ring]
  ring

/-- Shifted-index upper convolution identity
$\sum_{k = 0}^n \binom{a + k - 1}{a - 1}_q \binom{b + n - k - 1}{b - 1}_q q^{a(n - k)} =
\binom{a + b + n - 1}{a + b - 1}_q = \binom{n + a + b - 1}{n}_q$ for $q \ne 0$, arbitrary integers
$a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$. -/
theorem sum_qBinomInt_pred_upper_conv {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        qBinomInt q (a + (k : ℤ) - 1) (a - 1) *
          qBinomInt q (b + (n : ℤ) - (k : ℤ) - 1) (b - 1) *
          q ^ (a * ((n : ℤ) - (k : ℤ)))) =
      qBinomInt q (a + b + (n : ℤ) - 1) (a + b - 1) ∧
    qBinomInt q (a + b + (n : ℤ) - 1) (a + b - 1) =
      qBinomInt q ((n : ℤ) + a + b - 1) (n : ℤ) := by
  have hsymm :
      qBinomInt q (a + b + (n : ℤ) - 1) (a + b - 1) =
        qBinomInt q ((n : ℤ) + a + b - 1) (n : ℤ) := by
    rw [show a + b + (n : ℤ) - 1 = (n : ℤ) + a + b - 1 by ring,
      qBinomInt_symm q ((n : ℤ) + a + b - 1) (a + b - 1),
      show (n : ℤ) + a + b - 1 - (a + b - 1) = (n : ℤ) by ring]
  refine ⟨?_, hsymm⟩
  rw [hsymm]
  have hdual := sum_qBinomInt_upper_conv_dual hq (a - 1) (b - 1) n
  rw [show (n : ℤ) + (a - 1) + (b - 1) + 1 = (n : ℤ) + a + b - 1 by ring] at hdual
  rw [← hdual]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_add_cancel a 1, show a - 1 + (k : ℤ) = a + (k : ℤ) - 1 by ring,
    show b - 1 + (n : ℤ) - (k : ℤ) = b + (n : ℤ) - (k : ℤ) - 1 by ring]
  ring

end IntegerUpperConv

/-- Natural-parameter upper-index $q$-binomial convolution identity in any commutative ring `R`:
$\sum_{k = 0}^n q^{(b + 1) k} \binom{a + k}{a}_q \binom{b + (n - k)}{b}_q =
\binom{n + a + b + 1}{n}_q$. -/
theorem sum_qBinom_upper_conv {R : Type*} [CommRing R] (q : R) (a b n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((b + 1) * k) * QAnalogue.qBinom q (a + k) a *
          QAnalogue.qBinom q (b + (n - k)) b) =
      QAnalogue.qBinom q (n + a + b + 1) n := by
  let P := Polynomial ℤ
  let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  have hfield := sum_qBinomInt_upper_conv poly_int_X_ne_zero_in_frac (a : ℤ) (b : ℤ) n
  have hpoly :
      (∑ k ∈ Finset.range (n + 1),
          (Polynomial.X : P) ^ ((b + 1) * k) * QAnalogue.qBinom (Polynomial.X : P) (a + k) a *
            QAnalogue.qBinom (Polynomial.X : P) (b + (n - k)) b) =
        QAnalogue.qBinom (Polynomial.X : P) (n + a + b + 1) n := by
    apply IsFractionRing.injective P K
    rw [map_sum, QAnalogue.map_qBinom, ← qBinomInt_natCast (ι Polynomial.X) (n + a + b + 1) n,
      show ((n + a + b + 1 : ℕ) : ℤ) = (n : ℤ) + (a : ℤ) + (b : ℤ) + 1 by omega, ← hfield]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, QAnalogue.map_qBinom, QAnalogue.map_qBinom,
      ← qBinomInt_natCast, ← qBinomInt_natCast, ← zpow_natCast (ι Polynomial.X) ((b + 1) * k),
      show (((b + 1) * k : ℕ) : ℤ) = ((b : ℤ) + 1) * (k : ℤ) by push_cast; ring, Nat.cast_add a k,
      show ((b + (n - k) : ℕ) : ℤ) = (b : ℤ) + (n : ℤ) - (k : ℤ) by omega]
  have hmap := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) hpoly
  rw [map_sum, eval₂_int_cast_qBinom] at hmap
  rw [← hmap]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_mul, map_mul, map_pow, eval₂_int_cast_X, eval₂_int_cast_qBinom, eval₂_int_cast_qBinom]

/-- Natural-parameter dual-exponent upper-index $q$-binomial convolution identity in any
commutative ring `R`:
$\sum_{k = 0}^n q^{(a + 1)(n - k)} \binom{a + k}{a}_q \binom{b + (n - k)}{b}_q =
\binom{n + a + b + 1}{n}_q$. -/
theorem sum_qBinom_upper_conv_dual {R : Type*} [CommRing R] (q : R) (a b n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((a + 1) * (n - k)) * QAnalogue.qBinom q (a + k) a *
          QAnalogue.qBinom q (b + (n - k)) b) =
      QAnalogue.qBinom q (n + a + b + 1) n := by
  have huc := sum_qBinom_upper_conv q b a n
  rw [← Finset.sum_range_reflect _ (n + 1), show n + b + a + 1 = n + a + b + 1 by omega] at huc
  rw [← huc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn]
  ring

end UpperIndexConvolution

/-! ### Alternating mixed $q$-binomial summation identity and special cases -/

section AlternatingMixedSummation

/-- Mixed polynomial-times-series product identity
$\bigl(\sum_{k = 0}^a q^{\binom{k}{2}} \binom{a}{k}_q x^k\bigr)
\bigl(\sum_{k = 0}^\infty \binom{b + k - 1}{b - 1}_q (-1)^k x^k\bigr) =
\sum_{k = 0}^{a - b} q^{\binom{k}{2}} \binom{a - b}{k}_q q^{b k} x^k$ for $\lVert q \rVert < 1$,
$\lVert x \rVert < 1$, and $b \le a$. -/
theorem sum_qBinom_mul_tsum_qBinomInt_alt_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) {a b : ℕ} (hba : b ≤ a) :
    (∑ k ∈ Finset.range (a + 1), q ^ (k.choose 2) * qBinomInt q (a : ℤ) (k : ℤ) * x ^ k) *
      (∑' k : ℕ, qBinomInt q ((b : ℤ) + (k : ℤ) - 1) ((b : ℤ) - 1) * (-1 : 𝕜) ^ k * x ^ k) =
      ∑ k ∈ Finset.range (a - b + 1),
        q ^ (k.choose 2) * qBinomInt q ((a - b : ℕ) : ℤ) (k : ℤ) * q ^ (b * k) * x ^ k := by
  have hnx : ‖-x‖ < 1 := by simpa only [norm_neg] using hx
  have hden : (∏ k ∈ Finset.range b, (1 - (-x) * q ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ hzero ↦ by
      have hlt : ‖(-x) * q ^ k‖ < 1 := by
        rw [norm_mul, norm_neg, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt
          hx
      rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have htsum :
      (∑' k : ℕ, qBinomInt q ((b : ℤ) + (k : ℤ) - 1) ((b : ℤ) - 1) * (-1 : 𝕜) ^ k * x ^ k) =
        (∏ k ∈ Finset.range b, (1 - (-x) * q ^ k))⁻¹ := by
    rw [inv_prod_one_sub_eq_tsum_qBinomInt hq hnx b]
    exact tsum_congr fun k ↦ by rw [neg_eq_neg_one_mul x, mul_pow, ← mul_assoc]
  have hrhs :
      (∏ k ∈ Finset.range (a - b), (1 + x * q ^ (b + k))) =
        ∑ k ∈ Finset.range (a - b + 1),
          q ^ (k.choose 2) * qBinomInt q ((a - b : ℕ) : ℤ) (k : ℤ) * q ^ (b * k) * x ^ k := by
    rw [Finset.prod_congr rfl fun k _ ↦
        (by rw [pow_add]; ring : 1 + x * q ^ (b + k) = 1 + (x * q ^ b) * q ^ k),
      prod_one_add_mul_pow_eq_sum_qBinomInt]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← pow_mul]; ring
  rw [← prod_one_add_mul_pow_eq_sum_qBinomInt x q a, htsum, ← div_eq_mul_inv,
    prod_one_add_div_prod_eq x q hba hden, hrhs]

section IntegerAlternatingSum

variable {K : Type*} [Field K]

/-- Unified integer-argument alternating mixed summation identity: for $q \ne 0$, arbitrary integers
$a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{a}{k}_q \binom{b + n - k}{b}_q =
(-1)^n q^{b n + n(n + 1)/2} \binom{a - b - 1}{n}_q$. -/
theorem sum_alt_qBinomInt_mul_upper_eq {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * q ^ (k.choose 2) *
          qBinomInt q a (k : ℤ) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      (-1 : K) ^ n * q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
        qBinomInt q (a - b - 1) (n : ℤ) := by
  rw [show a - b - 1 = a + (-b - 1) by ring, ← sum_qBinomInt_chuVandermonde_dual hq a (-b - 1) n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let r : ℕ := n - k
  have hexp :
      ((k.choose 2 : ℕ) : ℤ) + ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) =
        (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) +
          ((-b - 1) - (n : ℤ) + (k : ℤ)) * (k : ℤ) := by
    have h1 := int_two_mul_ediv_sub_one (k : ℤ)
    have h2 := int_two_mul_ediv_sub_one (r : ℤ)
    have h3 := int_two_mul_ediv_add_one ((k : ℤ) + (r : ℤ))
    rw [nat_choose_two_cast_int, show (n : ℤ) = (k : ℤ) + (r : ℤ) by omega]
    have hlin :
        2 * ((k : ℤ) * ((k : ℤ) - 1) / 2 +
              ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2)) -
          2 * ((b * ((k : ℤ) + (r : ℤ)) +
                ((k : ℤ) + (r : ℤ)) * (((k : ℤ) + (r : ℤ)) + 1) / 2) +
              ((-b - 1) - ((k : ℤ) + (r : ℤ)) + (k : ℤ)) * (k : ℤ)) = 0 := by
      linear_combination h1 - h2 - h3
    omega
  have hpow :
      q ^ (k.choose 2) * q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) =
        q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
          q ^ (((-b - 1) - (n : ℤ) + (k : ℤ)) * (k : ℤ)) := by
    rw [← zpow_natCast q (k.choose 2), ← zpow_add₀ hq, ← zpow_add₀ hq, hexp]
  have hsign : (-1 : K) ^ k * (-1 : K) ^ r = (-1 : K) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [qBinomInt_shift_neg_upper hq b hkn]
  change (-1 : K) ^ k * q ^ (k.choose 2) * qBinomInt q a (k : ℤ) *
      ((-1 : K) ^ r * q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) *
        qBinomInt q (-b - 1) ((n : ℤ) - (k : ℤ))) = _
  rw [show (-1 : K) ^ k * q ^ (k.choose 2) * qBinomInt q a (k : ℤ) *
        ((-1 : K) ^ r * q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) *
          qBinomInt q (-b - 1) ((n : ℤ) - (k : ℤ))) =
      ((-1 : K) ^ k * (-1 : K) ^ r) *
        (q ^ (k.choose 2) * q ^ ((b + (r : ℤ)) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2)) *
        qBinomInt q a (k : ℤ) * qBinomInt q (-b - 1) ((n : ℤ) - (k : ℤ)) by ring,
    hsign, hpow]
  ring

/-- Shifted-index alternating mixed convolution identity
$\sum_{k = 0}^n q^{\binom{k}{2}} \binom{a}{k}_q \binom{b + n - k - 1}{b - 1}_q (-1)^{n - k} =
q^{b n + \binom{n}{2}} \binom{a - b}{n}_q$ for $q \ne 0$, arbitrary integers $a, b \in \mathbb{Z}$,
and $n \in \mathbb{N}$. -/
theorem sum_qBinomInt_mul_pred_upper_alt {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ (k.choose 2) * qBinomInt q a (k : ℤ) *
          qBinomInt q (b + (n : ℤ) - (k : ℤ) - 1) (b - 1) * (-1 : K) ^ (n - k)) =
      q ^ (b * (n : ℤ) + ((n.choose 2 : ℕ) : ℤ)) * qBinomInt q (a - b) (n : ℤ) := by
  have heq := congrArg ((-1 : K) ^ n * ·) (sum_alt_qBinomInt_mul_upper_eq hq a (b - 1) n)
  rw [Finset.mul_sum] at heq
  have hexp :
      (b - 1) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2 =
        b * (n : ℤ) + ((n.choose 2 : ℕ) : ℤ) := by
    rw [nat_choose_two_cast_int]
    have h1 := int_two_mul_ediv_add_one (n : ℤ)
    have h2 := int_two_mul_ediv_sub_one (n : ℤ)
    have hlin :
        2 * ((b - 1) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) -
          2 * (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) - 1) / 2) = 0 := by
      linear_combination h1 - h2
    omega
  rw [hexp, show a - (b - 1) - 1 = a - b by ring, ← mul_assoc, ← mul_assoc, neg_one_pow_sq,
    one_mul] at heq
  rw [← heq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign : (-1 : K) ^ n * (-1 : K) ^ k = (-1 : K) ^ (n - k) := by
    calc (-1 : K) ^ n * (-1 : K) ^ k
        = (-1 : K) ^ (n - k + k) * (-1 : K) ^ k := by rw [Nat.sub_add_cancel hkn]
      _ = (-1 : K) ^ (n - k) * ((-1 : K) ^ k * (-1 : K) ^ k) := by rw [pow_add, mul_assoc]
      _ = (-1 : K) ^ (n - k) := by rw [neg_one_pow_sq, mul_one]
  rw [show b - 1 + (n : ℤ) - (k : ℤ) = b + (n : ℤ) - (k : ℤ) - 1 by ring, ← hsign]
  ring

/-- Two-branch integer-argument alternating mixed $q$-binomial summation identity: for $q \ne 0$,
arbitrary integers $a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{a}{k}_q \binom{b + n - k}{b}_q$ equals
$q^{a n} \binom{n - a + b}{n}_q$ if $a \le b$ and
$(-1)^n q^{b n + n(n + 1)/2} \binom{a - b - 1}{n}_q$ if $a > b$. -/
theorem sum_alt_qBinomInt_mul_upper {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * q ^ (k.choose 2) *
          qBinomInt q a (k : ℤ) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      if a ≤ b then q ^ (a * (n : ℤ)) * qBinomInt q ((n : ℤ) - a + b) (n : ℤ)
      else (-1 : K) ^ n * q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
        qBinomInt q (a - b - 1) (n : ℤ) := by
  rw [sum_alt_qBinomInt_mul_upper_eq hq a b n]
  split_ifs with hab
  · have hexp :
        (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) +
            ((a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) = a * (n : ℤ) := by
      have h1 := int_two_mul_ediv_add_one (n : ℤ)
      have h2 := int_two_mul_ediv_sub_one (n : ℤ)
      have hlin :
          2 * ((b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) +
                ((a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2)) -
            2 * (a * (n : ℤ)) = 0 := by
        linear_combination h1 - h2
      omega
    have hpow :
        q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
            q ^ ((a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) = q ^ (a * (n : ℤ)) := by
      rw [← zpow_add₀ hq, hexp]
    rw [qBinomInt_ofNat_eq_neg_upper hq (a - b - 1) n,
      show -(a - b - 1) + (n : ℤ) - 1 = (n : ℤ) - a + b by ring]
    rw [show (-1 : K) ^ n * q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
          ((-1 : K) ^ n * q ^ ((a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
            qBinomInt q ((n : ℤ) - a + b) (n : ℤ)) =
        ((-1 : K) ^ n * (-1 : K) ^ n) *
          (q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
            q ^ ((a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2)) *
          qBinomInt q ((n : ℤ) - a + b) (n : ℤ) by ring,
      neg_one_pow_sq, hpow, one_mul]
  · rfl

/-- Kronecker-delta vanishing specialization at $b = a - 1$ for $q \ne 0$, arbitrary integer
$a \in \mathbb{Z}$, and $n \in \mathbb{N}$:
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{a}{k}_q \binom{a - 1 + n - k}{a - 1}_q =
\delta_{n, 0}$. -/
theorem sum_alt_qBinomInt_pred {q : K} (hq : q ≠ 0) (a : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * q ^ (k.choose 2) *
          qBinomInt q a (k : ℤ) * qBinomInt q (a - 1 + (n : ℤ) - (k : ℤ)) (a - 1)) =
      if n = 0 then 1 else 0 := by
  rw [sum_alt_qBinomInt_mul_upper_eq hq a (a - 1) n, show a - (a - 1) - 1 = 0 by ring]
  split_ifs with hn
  · subst hn; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [qBinomInt_ofNat_right, qBinomUpper_zero_left_succ, mul_zero]

end IntegerAlternatingSum

/-- Natural-parameter two-branch alternating mixed $q$-binomial summation identity in any
commutative ring `R`:
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{a}{k}_q \binom{b + (n - k)}{b}_q$ equals
$q^{a n} \binom{n + (b - a)}{n}_q$ if $a \le b$ and
$(-1)^n q^{b n + n(n + 1)/2} \binom{a - b - 1}{n}_q$ if $a > b$. -/
theorem sum_alt_qBinom_mul_upper {R : Type*} [CommRing R] (q : R) (a b n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k.choose 2) *
          QAnalogue.qBinom q a k * QAnalogue.qBinom q (b + (n - k)) b) =
      if a ≤ b then q ^ (a * n) * QAnalogue.qBinom q (n + (b - a)) n
      else (-1 : R) ^ n * q ^ (b * n + n * (n + 1) / 2) * QAnalogue.qBinom q (a - b - 1) n := by
  let P := Polynomial ℤ
  let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  have hfield := sum_alt_qBinomInt_mul_upper poly_int_X_ne_zero_in_frac (a : ℤ) (b : ℤ) n
  have hpoly :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : P) ^ k * (Polynomial.X : P) ^ (k.choose 2) *
            QAnalogue.qBinom (Polynomial.X : P) a k *
            QAnalogue.qBinom (Polynomial.X : P) (b + (n - k)) b) =
        if a ≤ b then
          (Polynomial.X : P) ^ (a * n) * QAnalogue.qBinom (Polynomial.X : P) (n + (b - a)) n
        else
          (-1 : P) ^ n * (Polynomial.X : P) ^ (b * n + n * (n + 1) / 2) *
            QAnalogue.qBinom (Polynomial.X : P) (a - b - 1) n := by
    apply IsFractionRing.injective P K
    have hlhs :
        ι (∑ k ∈ Finset.range (n + 1),
            (-1 : P) ^ k * (Polynomial.X : P) ^ (k.choose 2) *
              QAnalogue.qBinom (Polynomial.X : P) a k *
              QAnalogue.qBinom (Polynomial.X : P) (b + (n - k)) b) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : K) ^ k * (ι Polynomial.X) ^ (k.choose 2) *
              qBinomInt (ι Polynomial.X) (a : ℤ) (k : ℤ) *
              qBinomInt (ι Polynomial.X) ((b : ℤ) + (n : ℤ) - (k : ℤ)) (b : ℤ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, QAnalogue.map_qBinom,
        QAnalogue.map_qBinom, ← qBinomInt_natCast, ← qBinomInt_natCast,
        show ((b + (n - k) : ℕ) : ℤ) = (b : ℤ) + (n : ℤ) - (k : ℤ) by omega]
    rw [hlhs, hfield]
    split_ifs with h1 h2 h2
    · rw [show (a : ℤ) * (n : ℤ) = ((a * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        show (n : ℤ) - (a : ℤ) + (b : ℤ) = ((n + (b - a) : ℕ) : ℤ) by omega,
        qBinomInt_natCast, map_mul, map_pow, QAnalogue.map_qBinom]
    · exact absurd (Int.ofNat_le.mp h1) h2
    · exact absurd (Int.ofNat_le.mpr h2) h1
    · have hexp :
          (b : ℤ) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2 =
            ((b * n + n * (n + 1) / 2 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Int.natCast_ediv,
          show ((n * (n + 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) by push_cast; ring, Nat.cast_ofNat]
      rw [hexp, zpow_natCast, show (a : ℤ) - (b : ℤ) - 1 = ((a - b - 1 : ℕ) : ℤ) by omega,
        qBinomInt_natCast, map_mul, map_mul, map_pow, map_neg, map_one, map_pow,
        QAnalogue.map_qBinom]
  have hmap := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) hpoly
  rw [map_sum] at hmap
  have hlhs_R :
      (∑ k ∈ Finset.range (n + 1),
          (Polynomial.eval₂RingHom (Int.castRingHom R) q)
            ((-1 : P) ^ k * (Polynomial.X : P) ^ (k.choose 2) *
              QAnalogue.qBinom (Polynomial.X : P) a k *
              QAnalogue.qBinom (Polynomial.X : P) (b + (n - k)) b)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ (k.choose 2) *
            QAnalogue.qBinom q a k * QAnalogue.qBinom q (b + (n - k)) b :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, eval₂_int_cast_X,
        eval₂_int_cast_qBinom, eval₂_int_cast_qBinom]
  rw [hlhs_R] at hmap
  rw [hmap]
  split_ifs with hab
  · rw [map_mul, map_pow, eval₂_int_cast_X, eval₂_int_cast_qBinom]
  · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, eval₂_int_cast_X,
      eval₂_int_cast_qBinom]

/-- Natural-parameter Kronecker-delta specialization at $b = a - 1$ for $a \ge 1$ in any
commutative ring `R`:
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{a}{k}_q \binom{a - 1 + (n - k)}{a - 1}_q =
\delta_{n, 0}$. -/
theorem sum_alt_qBinom_pred {R : Type*} [CommRing R] (q : R) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k.choose 2) *
          QAnalogue.qBinom q a k * QAnalogue.qBinom q (a - 1 + (n - k)) (a - 1)) =
      if n = 0 then 1 else 0 := by
  rw [sum_alt_qBinom_mul_upper q a (a - 1) n]
  split_ifs with h1 h2 h2
  · omega
  · omega
  · subst h2; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    rw [show a - (a - 1) - 1 = 0 by omega, QAnalogue.qBinom_zero_left_succ, mul_zero]

/-- Natural-parameter Kronecker-delta specialization at $a = n, b = 0$ in any commutative ring `R`:
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q \binom{n - k}{0}_q = \delta_{n, 0}$. -/
theorem sum_alt_qBinom_self_zero {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k.choose 2) *
          QAnalogue.qBinom q n k * QAnalogue.qBinom q (n - k) 0) =
      if n = 0 then 1 else 0 := by
  have h := sum_alt_qBinom_mul_upper q n 0 n
  simp only [zero_add, zero_mul] at h
  rw [h]
  split_ifs with h1 h2 h2
  · subst h2; simp
  · exact absurd (Nat.eq_zero_of_le_zero h1) h2
  · subst h2; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    rw [show m + 1 - 0 - 1 = m by omega, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
      mul_zero]

/-- Integer-coefficient Kronecker-delta specialization at $a = n, b = 0$ over any field `K`:
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q \binom{n - k}{0}_q = \delta_{n, 0}$. -/
theorem sum_alt_qBinomInt_self_zero {K : Type*} [Field K] (q : K) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * q ^ (k.choose 2) *
          qBinomInt q (n : ℤ) (k : ℤ) * qBinomInt q ((n : ℤ) - (k : ℤ)) 0) =
      if n = 0 then 1 else 0 := by
  rw [← sum_alt_qBinom_self_zero q n]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [qBinomInt_natCast, qBinomInt_zero_right, QAnalogue.qBinom_zero_right]

end AlternatingMixedSummation

/-! ### Concrete negative-argument witness for the summation identities -/

/-- Concrete evaluation witness over $\mathbb{Q}$ at $q = 1 / 2$ with negative integer parameters
$(a, b, n) = (-2, 1, 2)$, confirming joint consistency of `sum_qBinomInt_chuVandermonde`,
`sum_qBinomInt_upper_conv`, and `sum_alt_qBinomInt_mul_upper`. -/
theorem qBinomInt_summation_witness :
    (∑ k ∈ Finset.range 3,
        (1 / 2 : ℚ) ^ (((-2 : ℤ) - (k : ℤ)) * ((2 : ℤ) - (k : ℤ))) *
          qBinomInt (1 / 2 : ℚ) (-2) (k : ℤ) *
          qBinomInt (1 / 2 : ℚ) 1 ((2 : ℤ) - (k : ℤ))) = 8 ∧
    (∑ k ∈ Finset.range 3,
        (1 / 2 : ℚ) ^ (((1 : ℤ) + 1) * (k : ℤ)) *
          qBinomInt (1 / 2 : ℚ) ((-2 : ℤ) + (k : ℤ)) (-2) *
          qBinomInt (1 / 2 : ℚ) ((1 : ℤ) + (2 : ℤ) - (k : ℤ)) 1) = 1 ∧
    (∑ k ∈ Finset.range 3,
        (-1 : ℚ) ^ k * (1 / 2 : ℚ) ^ (k.choose 2) *
          qBinomInt (1 / 2 : ℚ) (-2) (k : ℤ) *
          qBinomInt (1 / 2 : ℚ) ((1 : ℤ) + (2 : ℤ) - (k : ℤ)) 1) = (155 / 4 : ℚ) := by
  have hq : (1 / 2 : ℚ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h1 := sum_qBinomInt_chuVandermonde hq (-2) 1 2
    have hval8 : qBinomInt (1 / 2 : ℚ) (-1) 2 = 8 := by rw [qBinomInt_neg_one hq 2]; norm_num
    rw [show (-2 : ℤ) + 1 = -1 by decide, show ((2 : ℕ) : ℤ) = 2 from rfl, hval8] at h1
    exact h1
  · have h2 := sum_qBinomInt_upper_conv hq (-2) 1 2
    rw [show ((2 : ℕ) : ℤ) + (-2) + 1 + 1 = ((2 : ℕ) : ℤ) by decide, qBinomInt_self] at h2
    exact h2
  · have h3 := sum_alt_qBinomInt_mul_upper hq (-2) 1 2
    have hq52 : QAnalogue.qBinom (1 / 2 : ℚ) 5 2 = 155 / 64 := by
      have hb1 : ∀ m : ℕ, QAnalogue.qBinom (1 / 2 : ℚ) (m + 1) 1 =
          (1 / 2 : ℚ) * QAnalogue.qBinom (1 / 2 : ℚ) m 1 + 1 := fun m ↦ by
        rw [QAnalogue.qBinom_succ_succ, pow_one, QAnalogue.qBinom_zero_right]
      have hb2 : ∀ m : ℕ, QAnalogue.qBinom (1 / 2 : ℚ) (m + 1) 2 =
          (1 / 4 : ℚ) * QAnalogue.qBinom (1 / 2 : ℚ) m 2 + QAnalogue.qBinom (1 / 2 : ℚ) m 1 :=
        fun m ↦ by
          rw [QAnalogue.qBinom_succ_succ]
          ring
      rw [hb2 4, hb2 3, hb2 2, QAnalogue.qBinom_self, hb1 3, hb1 2, hb1 1,
        QAnalogue.qBinom_self]
      norm_num
    change (∑ k ∈ Finset.range (2 + 1),
        (-1 : ℚ) ^ k * (1 / 2 : ℚ) ^ (k.choose 2) *
          qBinomInt (1 / 2 : ℚ) (-2) (k : ℤ) *
          qBinomInt (1 / 2 : ℚ) ((1 : ℤ) + ((2 : ℕ) : ℤ) - (k : ℤ)) 1) = (155 / 4 : ℚ)
    rw [h3]
    split_ifs with hle
    · rw [show ((2 : ℕ) : ℤ) - (-2) + 1 = ((5 : ℕ) : ℤ) by decide, qBinomInt_natCast, hq52,
        show (-2 : ℤ) * ((2 : ℕ) : ℤ) = -((4 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
      norm_num
    · exact absurd (by decide : (-2 : ℤ) ≤ 1) hle

end Papers.arxiv_2211_08256

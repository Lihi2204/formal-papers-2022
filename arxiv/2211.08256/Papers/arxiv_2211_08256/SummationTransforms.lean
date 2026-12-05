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

public import Papers.arxiv_2211_08256.SummationIdentities
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Transforming $q$-Binomial Summation Identities

This module formalizes Section 4 ("Transforming q-Binomial Summation Identities") of
M. J. Kronenburg, *The q-Binomial Coefficient for Negative Arguments and Some q-Binomial Summation
Identities* (`arXiv:2211.08256`), under standard Lean axioms:

1. **Shifted alternating $q$-binomial summation identity**:
   the negative-argument step $\binom{-a + k}{-a}_q = (-1)^k q^{-a k + k(k + 1)/2}
   \binom{a - 1}{k}_q$, the unified first-branch identity for all $a, b \in \mathbb{Z}$, the
   upper-negation switch for $\binom{n - a + b}{n}_q$, the two-branch theorem over arbitrary
   fields with $q \ne 0$, and the natural-parameter form for $b \le a$ over commutative rings.
2. **Transforming summation identities via negative arguments**:
   the step $\binom{-a}{k}_q = (-1)^k q^{-a k - \binom{k}{2}} \binom{a + k - 1}{a - 1}_q$
   transforming the alternating mixed summation into $\sum_{k = 0}^n q^{a(n - k)}
   \binom{a + k - 1}{a - 1}_q \binom{b + n - k}{b}_q = \binom{n + a + b}{n}_q$ and recovering the
   upper-index convolution identity, together with $\binom{-b + n - k}{-b}_q = (-1)^{n - k}
   q^{(n - k)(-2 b + n - k + 1)/2} \binom{b - 1}{n - k}_q$, the quadratic exponent identity, the
   dual $q$-Chu--Vandermonde identity, and the primary $q$-Chu--Vandermonde identity.
3. **Concrete two-branch witness**:
   rational evaluations over $\mathbb{Q}$ at $q = 1 / 2$ covering $(a, b, n) = (-1, 1, 2)$ and
   $(a, b, n) = (3, 0, 2)$.

## Main declarations

* `Papers.arxiv_2211_08256.qBinomInt_neg_add_self`,
  `Papers.arxiv_2211_08256.sum_alt_qBinomInt_shifted_eq`,
  `Papers.arxiv_2211_08256.qBinomInt_sub_add_eq_neg_upper`,
  `Papers.arxiv_2211_08256.sum_alt_qBinomInt_shifted`,
  `Papers.arxiv_2211_08256.sum_alt_qBinom_shifted`:
  shifted alternating summation identity over fields ($q \ne 0$) and commutative rings ($b \le a$).
* `Papers.arxiv_2211_08256.qBinomInt_neg_eq_pred_upper`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_pred_upper_mul_upper_of_add_nonneg`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_pred_upper_mul_upper`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_upper_conv_of_pred_upper`:
  transformation from the alternating mixed summation to the upper-index convolution identity.
* `Papers.arxiv_2211_08256.qBinomInt_neg_shift_eq_pred`,
  `Papers.arxiv_2211_08256.exponent_transform_qbinsum3_to_qbinsum1`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_chuVandermonde_dual_of_alt`,
  `Papers.arxiv_2211_08256.sum_qBinomInt_chuVandermonde_of_alt`:
  transformation from the alternating mixed summation to $q$-Chu--Vandermonde.
* `Papers.arxiv_2211_08256.qBinomInt_shifted_summation_witness`:
  concrete evaluation over $\mathbb{Q}$ at $q = 1 / 2$ verifying both branches.

## Source correspondence

* `main.tex` (Section 4, lines 339–388):
  -  (lines 343–351): `sum_alt_qBinomInt_shifted`, `sum_alt_qBinom_shifted`.
  - Line 355 (Eq. 4.2): `qBinomInt_neg_add_self`.
  - Lines 353–357 (first-case unified identity): `sum_alt_qBinomInt_shifted_eq`.
  - Line 360 (Eq. 4.3): `qBinomInt_sub_add_eq_neg_upper`.
  - Line 369 (Eq. 4.4): `qBinomInt_neg_eq_pred_upper`.
  - Line 373 (Eq. 4.5) and line 375 ( recovery):
    `sum_qBinomInt_pred_upper_mul_upper_of_add_nonneg`,
    `sum_qBinomInt_pred_upper_mul_upper`, `sum_qBinomInt_upper_conv_of_pred_upper`.
  - Line 379 (Eq. 4.6): `qBinomInt_neg_shift_eq_pred`.
  - Line 382 (exponent identity): `exponent_transform_qbinsum3_to_qbinsum1`.
  - Line 385 (Eq. 4.7) and line 387 ( recovery):
    `sum_qBinomInt_chuVandermonde_dual_of_alt`, `sum_qBinomInt_chuVandermonde_of_alt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08256

section Helpers

open scoped Polynomial

private lemma two_dvd_mul_sub_one (x : ℤ) : 2 ∣ x * (x - 1) := by
  rcases Int.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (2 * r - 1), by ring⟩
  · exact ⟨(2 * r + 1) * r, by ring⟩

private lemma two_mul_ediv_sub_one (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_sub_one x)

private lemma two_mul_ediv_add_one (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) := by
  rw [show x * (x + 1) = (x + 1) * ((x + 1) - 1) by ring]
  exact two_mul_ediv_sub_one (x + 1)

private lemma two_mul_ediv_neg_shift (b r : ℤ) :
    2 * (r * (-2 * b + r + 1) / 2) = r * (-2 * b + r + 1) := by
  obtain ⟨m, hm⟩ := two_dvd_mul_sub_one (r + 1)
  exact Int.mul_ediv_cancel' ⟨m - b * r, by linear_combination hm⟩

private lemma nat_choose_two_cast (k : ℕ) :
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

end Helpers

/-! ### Shifted alternating $q$-binomial summation identity -/

section ShiftedAlternatingSummation

section FieldResults

variable {K : Type*} [Field K]

/-- Negative-argument lower-shift transformation
$\binom{-a + k}{-a}_q = (-1)^k q^{-a k + k(k + 1)/2} \binom{a - 1}{k}_q$ for $q \ne 0$,
$a \in \mathbb{Z}$, and $k \in \mathbb{N}$. -/
theorem qBinomInt_neg_add_self {q : K} (hq : q ≠ 0) (a : ℤ) (k : ℕ) :
    qBinomInt q (-a + (k : ℤ)) (-a) =
      (-1 : K) ^ k * q ^ (-a * (k : ℤ) + (k : ℤ) * ((k : ℤ) + 1) / 2) *
        qBinomInt q (a - 1) (k : ℤ) := by
  have hlow := qBinomInt_eq_neg_lower hq (by omega : -a ≤ -a + (k : ℤ))
  have hexp : (k : ℤ) * ((-a + (k : ℤ)) + (-a) + 1) / 2 =
      -a * (k : ℤ) + (k : ℤ) * ((k : ℤ) + 1) / 2 := by
    have h1 := two_mul_ediv_neg_shift a (k : ℤ)
    have h2 := two_mul_ediv_add_one (k : ℤ)
    rw [show (-a + (k : ℤ)) + (-a) + 1 = -2 * a + (k : ℤ) + 1 by ring]
    have hlin :
        2 * ((k : ℤ) * (-2 * a + (k : ℤ) + 1) / 2) -
          2 * (-a * (k : ℤ) + (k : ℤ) * ((k : ℤ) + 1) / 2) = 0 := by
      linear_combination h1 - h2
    omega
  rw [hlow, show (-a + (k : ℤ)) - (-a) = (k : ℤ) by ring, show -(-a) - 1 = a - 1 by ring,
    hexp, zpow_natCast]

/-- Unified first-branch shifted alternating $q$-binomial summation identity: for $q \ne 0$,
arbitrary integers $a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n (-1)^k q^{(a - b)(n - k) + k(k + 1)/2} \binom{a}{k}_q \binom{b + n - k}{b}_q =
q^{(a - b) n} \binom{n - a + b}{n}_q$. -/
theorem sum_alt_qBinomInt_shifted_eq {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k *
          q ^ ((a - b) * ((n : ℤ) - (k : ℤ)) + (k : ℤ) * ((k : ℤ) + 1) / 2) *
          qBinomInt q a (k : ℤ) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      q ^ ((a - b) * (n : ℤ)) * qBinomInt q ((n : ℤ) - a + b) (n : ℤ) := by
  have hconv := congrArg (q ^ ((a - b) * (n : ℤ)) * ·) (sum_qBinomInt_upper_conv hq (-a - 1) b n)
  rw [show (n : ℤ) + (-a - 1) + b + 1 = (n : ℤ) - a + b by ring, Finset.mul_sum] at hconv
  rw [← hconv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg := qBinomInt_neg_add_self (q := q) hq (a + 1) k
  rw [show -(a + 1) = -a - 1 by ring, show a + 1 - 1 = a by ring] at hneg
  have hexp :
      (a - b) * (n : ℤ) + (b + 1) * (k : ℤ) +
          ((-a - 1) * (k : ℤ) + (k : ℤ) * ((k : ℤ) + 1) / 2) =
        (a - b) * ((n : ℤ) - (k : ℤ)) + (k : ℤ) * ((k : ℤ) + 1) / 2 := by ring
  have hpow :
      q ^ ((a - b) * (n : ℤ)) * q ^ ((b + 1) * (k : ℤ)) *
          q ^ ((-a - 1) * (k : ℤ) + (k : ℤ) * ((k : ℤ) + 1) / 2) =
        q ^ ((a - b) * ((n : ℤ) - (k : ℤ)) + (k : ℤ) * ((k : ℤ) + 1) / 2) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, hexp]
  rw [hneg, ← hpow]
  ring

/-- Upper-argument negation identity
$\binom{n - a + b}{n}_q = (-1)^n q^{(n - a + b) n - n(n - 1)/2} \binom{a - b - 1}{n}_q$ for
$q \ne 0$, $a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$. -/
theorem qBinomInt_sub_add_eq_neg_upper {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    qBinomInt q ((n : ℤ) - a + b) (n : ℤ) =
      (-1 : K) ^ n * q ^ (((n : ℤ) - a + b) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
        qBinomInt q (a - b - 1) (n : ℤ) := by
  have hneg := qBinomInt_ofNat_eq_neg_upper hq ((n : ℤ) - a + b) n
  rwa [show -((n : ℤ) - a + b) + (n : ℤ) - 1 = a - b - 1 by ring] at hneg

/-- Two-branch shifted alternating $q$-binomial summation identity: for $q \ne 0$, arbitrary
integers $a, b \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\sum_{k = 0}^n (-1)^k q^{(a - b)(n - k) + k(k + 1)/2} \binom{a}{k}_q \binom{b + n - k}{b}_q$
equals $q^{(a - b) n} \binom{n - a + b}{n}_q$ if $a \le b$ and
$(-1)^n q^{n(n + 1)/2} \binom{a - b - 1}{n}_q$ if $a > b$. -/
theorem sum_alt_qBinomInt_shifted {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k *
          q ^ ((a - b) * ((n : ℤ) - (k : ℤ)) + (k : ℤ) * ((k : ℤ) + 1) / 2) *
          qBinomInt q a (k : ℤ) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      if a ≤ b then q ^ ((a - b) * (n : ℤ)) * qBinomInt q ((n : ℤ) - a + b) (n : ℤ)
      else (-1 : K) ^ n * q ^ ((n : ℤ) * ((n : ℤ) + 1) / 2) * qBinomInt q (a - b - 1) (n : ℤ) := by
  rw [sum_alt_qBinomInt_shifted_eq hq a b n]
  split_ifs with hab
  · rfl
  · rw [qBinomInt_sub_add_eq_neg_upper hq a b n]
    have hexp :
        (a - b) * (n : ℤ) +
            (((n : ℤ) - a + b) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) =
          (n : ℤ) * ((n : ℤ) + 1) / 2 := by
      have h1 := two_mul_ediv_sub_one (n : ℤ)
      have h2 := two_mul_ediv_add_one (n : ℤ)
      have hlin :
          2 * ((a - b) * (n : ℤ) +
                (((n : ℤ) - a + b) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2)) -
            2 * ((n : ℤ) * ((n : ℤ) + 1) / 2) = 0 := by
        linear_combination -h1 - h2
      omega
    have hpow :
        q ^ ((a - b) * (n : ℤ)) *
            q ^ (((n : ℤ) - a + b) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) =
          q ^ ((n : ℤ) * ((n : ℤ) + 1) / 2) := by
      rw [← zpow_add₀ hq, hexp]
    rw [show q ^ ((a - b) * (n : ℤ)) *
          ((-1 : K) ^ n *
            q ^ (((n : ℤ) - a + b) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
            qBinomInt q (a - b - 1) (n : ℤ)) =
        (-1 : K) ^ n *
          (q ^ ((a - b) * (n : ℤ)) *
            q ^ (((n : ℤ) - a + b) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2)) *
          qBinomInt q (a - b - 1) (n : ℤ) by ring, hpow]

end FieldResults

/-- Natural-parameter shifted alternating $q$-binomial summation identity for $b \le a$ in any
commutative ring `R`:
$\sum_{k = 0}^n (-1)^k q^{(a - b)(n - k) + k(k + 1)/2} \binom{a}{k}_q \binom{b + (n - k)}{b}_q$
equals $\binom{n}{n}_q$ if $a = b$ and
$(-1)^n q^{n(n + 1)/2} \binom{a - b - 1}{n}_q$ otherwise. -/
theorem sum_alt_qBinom_shifted {R : Type*} [CommRing R] (q : R) {a b : ℕ} (hba : b ≤ a) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ ((a - b) * (n - k) + k * (k + 1) / 2) *
          QAnalogue.qBinom q a k * QAnalogue.qBinom q (b + (n - k)) b) =
      if a = b then QAnalogue.qBinom q n n
      else (-1 : R) ^ n * q ^ (n * (n + 1) / 2) * QAnalogue.qBinom q (a - b - 1) n := by
  let P := Polynomial ℤ
  let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  have hfield := sum_alt_qBinomInt_shifted poly_int_X_ne_zero_in_frac (a : ℤ) (b : ℤ) n
  have hpoly :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : P) ^ k * (Polynomial.X : P) ^ ((a - b) * (n - k) + k * (k + 1) / 2) *
            QAnalogue.qBinom (Polynomial.X : P) a k *
            QAnalogue.qBinom (Polynomial.X : P) (b + (n - k)) b) =
        if a = b then QAnalogue.qBinom (Polynomial.X : P) n n
        else (-1 : P) ^ n * (Polynomial.X : P) ^ (n * (n + 1) / 2) *
          QAnalogue.qBinom (Polynomial.X : P) (a - b - 1) n := by
    apply IsFractionRing.injective P K
    have hlhs :
        ι (∑ k ∈ Finset.range (n + 1),
            (-1 : P) ^ k * (Polynomial.X : P) ^ ((a - b) * (n - k) + k * (k + 1) / 2) *
              QAnalogue.qBinom (Polynomial.X : P) a k *
              QAnalogue.qBinom (Polynomial.X : P) (b + (n - k)) b) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : K) ^ k *
              (ι Polynomial.X) ^ (((a : ℤ) - (b : ℤ)) * ((n : ℤ) - (k : ℤ)) +
                (k : ℤ) * ((k : ℤ) + 1) / 2) *
              qBinomInt (ι Polynomial.X) (a : ℤ) (k : ℤ) *
              qBinomInt (ι Polynomial.X) ((b : ℤ) + (n : ℤ) - (k : ℤ)) (b : ℤ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp :
          (((a - b) * (n - k) + k * (k + 1) / 2 : ℕ) : ℤ) =
            ((a : ℤ) - (b : ℤ)) * ((n : ℤ) - (k : ℤ)) + (k : ℤ) * ((k : ℤ) + 1) / 2 := by
        have htri : ((k * (k + 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by push_cast; ring
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hba, Nat.cast_sub hkn, Int.natCast_ediv,
          htri, Nat.cast_ofNat]
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, QAnalogue.map_qBinom,
        QAnalogue.map_qBinom, ← qBinomInt_natCast, ← qBinomInt_natCast,
        show ((b + (n - k) : ℕ) : ℤ) = (b : ℤ) + (n : ℤ) - (k : ℤ) by omega,
        ← zpow_natCast (ι Polynomial.X) ((a - b) * (n - k) + k * (k + 1) / 2), hexp]
    rw [hlhs, hfield]
    split_ifs with h1 h2 h2
    · subst h2
      rw [show ((a : ℤ) - (a : ℤ)) * (n : ℤ) = 0 by ring, zpow_zero, one_mul,
        show (n : ℤ) - (a : ℤ) + (a : ℤ) = (n : ℤ) by ring, qBinomInt_natCast,
        QAnalogue.map_qBinom]
    · omega
    · subst h2; omega
    · have hexp : (n : ℤ) * ((n : ℤ) + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        have htri : ((n * (n + 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by push_cast; ring
        rw [Int.natCast_ediv, htri, Nat.cast_ofNat]
      rw [hexp, zpow_natCast, show (a : ℤ) - (b : ℤ) - 1 = ((a - b - 1 : ℕ) : ℤ) by omega,
        qBinomInt_natCast, map_mul, map_mul, map_pow, map_neg, map_one, map_pow,
        QAnalogue.map_qBinom]
  have hmap := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) hpoly
  rw [map_sum] at hmap
  have hlhs_R :
      (∑ k ∈ Finset.range (n + 1),
          (Polynomial.eval₂RingHom (Int.castRingHom R) q)
            ((-1 : P) ^ k * (Polynomial.X : P) ^ ((a - b) * (n - k) + k * (k + 1) / 2) *
              QAnalogue.qBinom (Polynomial.X : P) a k *
              QAnalogue.qBinom (Polynomial.X : P) (b + (n - k)) b)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ ((a - b) * (n - k) + k * (k + 1) / 2) *
            QAnalogue.qBinom q a k * QAnalogue.qBinom q (b + (n - k)) b :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, eval₂_int_cast_X,
        eval₂_int_cast_qBinom, eval₂_int_cast_qBinom]
  rw [hlhs_R] at hmap
  rw [hmap]
  split_ifs with hab
  · rw [eval₂_int_cast_qBinom]
  · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, eval₂_int_cast_X,
      eval₂_int_cast_qBinom]

end ShiftedAlternatingSummation

/-! ### Transformations between $q$-binomial summation identities -/

section SummationTransformations

section UpperConvTransform

variable {K : Type*} [Field K]

/-- Negative-argument upper-index transformation
$\binom{-a}{k}_q = (-1)^k q^{-a k - \binom{k}{2}} \binom{a + k - 1}{a - 1}_q$ for $q \ne 0$,
$a \in \mathbb{Z}$, and $k \in \mathbb{N}$. -/
theorem qBinomInt_neg_eq_pred_upper {q : K} (hq : q ≠ 0) (a : ℤ) (k : ℕ) :
    qBinomInt q (-a) (k : ℤ) =
      (-1 : K) ^ k * q ^ (-a * (k : ℤ) - ((k.choose 2 : ℕ) : ℤ)) *
        qBinomInt q (a + (k : ℤ) - 1) (a - 1) := by
  have hneg := qBinomInt_ofNat_eq_neg_upper hq (-a) k
  rw [show -(-a) + (k : ℤ) - 1 = a + (k : ℤ) - 1 by ring,
    qBinomInt_symm q (a + (k : ℤ) - 1) (k : ℤ),
    show a + (k : ℤ) - 1 - (k : ℤ) = a - 1 by ring, ← nat_choose_two_cast] at hneg
  exact hneg

private lemma mul_sum_alt_neg_left_eq {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    q ^ (a * (n : ℤ)) *
        (∑ k ∈ Finset.range (n + 1),
          (-1 : K) ^ k * q ^ (k.choose 2) *
            qBinomInt q (-a) (k : ℤ) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      ∑ k ∈ Finset.range (n + 1),
        q ^ (a * ((n : ℤ) - (k : ℤ))) *
          qBinomInt q (a + (k : ℤ) - 1) (a - 1) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow :
      q ^ (a * (n : ℤ)) * q ^ (k.choose 2) * q ^ (-a * (k : ℤ) - ((k.choose 2 : ℕ) : ℤ)) =
        q ^ (a * ((n : ℤ) - (k : ℤ))) := by
    rw [← zpow_natCast q (k.choose 2), ← zpow_add₀ hq, ← zpow_add₀ hq,
      show a * (n : ℤ) + ((k.choose 2 : ℕ) : ℤ) + (-a * (k : ℤ) - ((k.choose 2 : ℕ) : ℤ)) =
        a * ((n : ℤ) - (k : ℤ)) by ring]
  rw [qBinomInt_neg_eq_pred_upper hq a k]
  rw [show q ^ (a * (n : ℤ)) *
        ((-1 : K) ^ k * q ^ (k.choose 2) *
          ((-1 : K) ^ k * q ^ (-a * (k : ℤ) - ((k.choose 2 : ℕ) : ℤ)) *
            qBinomInt q (a + (k : ℤ) - 1) (a - 1)) *
          qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      ((-1 : K) ^ k * (-1 : K) ^ k) *
        (q ^ (a * (n : ℤ)) * q ^ (k.choose 2) * q ^ (-a * (k : ℤ) - ((k.choose 2 : ℕ) : ℤ))) *
        qBinomInt q (a + (k : ℤ) - 1) (a - 1) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b by ring,
    neg_one_pow_sq, hpow, one_mul]

/-- Intermediate upper-product summation identity derived directly from the first branch of
the alternating mixed summation identity when $0 \le a + b$:
$\sum_{k = 0}^n q^{a(n - k)} \binom{a + k - 1}{a - 1}_q \binom{b + n - k}{b}_q =
\binom{n + a + b}{n}_q$. -/
theorem sum_qBinomInt_pred_upper_mul_upper_of_add_nonneg {q : K} (hq : q ≠ 0) {a b : ℤ}
    (hab : 0 ≤ a + b) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ (a * ((n : ℤ) - (k : ℤ))) *
          qBinomInt q (a + (k : ℤ) - 1) (a - 1) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      qBinomInt q ((n : ℤ) + a + b) (n : ℤ) := by
  have halt := sum_alt_qBinomInt_mul_upper hq (-a) b n
  split_ifs at halt with hle
  · have hcongr := congrArg (q ^ (a * (n : ℤ)) * ·) halt
    rw [mul_sum_alt_neg_left_eq hq a b n] at hcongr
    have hpow : q ^ (a * (n : ℤ)) * q ^ (-a * (n : ℤ)) = 1 := by
      rw [← zpow_add₀ hq, show a * (n : ℤ) + -a * (n : ℤ) = 0 by ring, zpow_zero]
    rw [hcongr, show (n : ℤ) - -a + b = (n : ℤ) + a + b by ring, ← mul_assoc, hpow, one_mul]
  · exact absurd (by omega : -a ≤ b) hle

/-- Full integer-parameter upper-product summation identity derived directly from the unified
alternating mixed summation identity: for $q \ne 0$, arbitrary integers $a, b \in \mathbb{Z}$, and
$n \in \mathbb{N}$,
$\sum_{k = 0}^n q^{a(n - k)} \binom{a + k - 1}{a - 1}_q \binom{b + n - k}{b}_q =
\binom{n + a + b}{n}_q$. -/
theorem sum_qBinomInt_pred_upper_mul_upper {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ (a * ((n : ℤ) - (k : ℤ))) *
          qBinomInt q (a + (k : ℤ) - 1) (a - 1) * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      qBinomInt q ((n : ℤ) + a + b) (n : ℤ) := by
  have halt := congrArg (q ^ (a * (n : ℤ)) * ·) (sum_alt_qBinomInt_mul_upper_eq hq (-a) b n)
  rw [mul_sum_alt_neg_left_eq hq a b n, qBinomInt_ofNat_eq_neg_upper hq (-a - b - 1) n] at halt
  have hexp :
      a * (n : ℤ) + (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) +
          ((-a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) = 0 := by
    have h1 := two_mul_ediv_add_one (n : ℤ)
    have h2 := two_mul_ediv_sub_one (n : ℤ)
    have hlin :
        2 * (a * (n : ℤ) + (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) +
              ((-a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2)) = 0 := by
      linear_combination h1 - h2
    omega
  have hpow :
      q ^ (a * (n : ℤ)) * q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
          q ^ ((-a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) = 1 := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, hexp, zpow_zero]
  rw [halt, show -(-a - b - 1) + (n : ℤ) - 1 = (n : ℤ) + a + b by ring,
    show q ^ (a * (n : ℤ)) *
        ((-1 : K) ^ n * q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
          ((-1 : K) ^ n * q ^ ((-a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
            qBinomInt q ((n : ℤ) + a + b) (n : ℤ))) =
      ((-1 : K) ^ n * (-1 : K) ^ n) *
        (q ^ (a * (n : ℤ)) * q ^ (b * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
          q ^ ((-a - b - 1) * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2)) *
        qBinomInt q ((n : ℤ) + a + b) (n : ℤ) by ring,
    neg_one_pow_sq, hpow, one_mul, one_mul]

/-- Recovery of the upper-index $q$-binomial convolution identity from the transformed
upper-product summation by shifting $a \mapsto b + 1$, reversing $k \mapsto n - k$, and
interchanging $a$ and $b$. -/
theorem sum_qBinomInt_upper_conv_of_pred_upper {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((b + 1) * (k : ℤ)) *
          qBinomInt q (a + (k : ℤ)) a * qBinomInt q (b + (n : ℤ) - (k : ℤ)) b) =
      qBinomInt q ((n : ℤ) + a + b + 1) (n : ℤ) := by
  have hpred := sum_qBinomInt_pred_upper_mul_upper hq (b + 1) a n
  rw [← Finset.sum_range_reflect _ (n + 1),
    show (n : ℤ) + (b + 1) + a = (n : ℤ) + a + b + 1 by ring] at hpred
  rw [← hpred]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Int.ofNat_sub hkn,
    show (n : ℤ) - ((n : ℤ) - (k : ℤ)) = (k : ℤ) by ring,
    show b + 1 + ((n : ℤ) - (k : ℤ)) - 1 = b + (n : ℤ) - (k : ℤ) by ring,
    show b + 1 - 1 = b by ring,
    show a + (n : ℤ) - ((n : ℤ) - (k : ℤ)) = a + (k : ℤ) by ring]
  ring

/-- Shifted-index lower-argument negation transformation
$\binom{-b + n - k}{-b}_q = (-1)^{n - k} q^{(n - k)(-2 b + n - k + 1)/2}
\binom{b - 1}{n - k}_q$ for $q \ne 0$, $b \in \mathbb{Z}$, and natural numbers $k \le n$. -/
theorem qBinomInt_neg_shift_eq_pred {q : K} (hq : q ≠ 0) (b : ℤ) {n k : ℕ} (hkn : k ≤ n) :
    qBinomInt q (-b + (n : ℤ) - (k : ℤ)) (-b) =
      (-1 : K) ^ (n - k) * q ^ (((n : ℤ) - (k : ℤ)) * (-2 * b + (n : ℤ) - (k : ℤ) + 1) / 2) *
        qBinomInt q (b - 1) ((n : ℤ) - (k : ℤ)) := by
  have hlow := qBinomInt_eq_neg_lower hq (by omega : -b ≤ -b + (n : ℤ) - (k : ℤ))
  have hcast : (-b + (n : ℤ) - (k : ℤ)) - (-b) = ((n - k : ℕ) : ℤ) := by omega
  rw [hlow, show (-b + (n : ℤ) - (k : ℤ)) + (-b) + 1 = -2 * b + (n : ℤ) - (k : ℤ) + 1 by ring,
    show -(-b) - 1 = b - 1 by ring, hcast, zpow_natCast, Int.ofNat_sub hkn]

end UpperConvTransform

/-- Quadratic exponent identity
$k(k - 1)/2 + (n - k)(-2(b + 1) + n - k + 1)/2 + b n - n(n - 1)/2 = k(b - n + k)$ for
$b \in \mathbb{Z}$ and natural numbers $k \le n$. -/
theorem exponent_transform_qbinsum3_to_qbinsum1 (b : ℤ) {n k : ℕ} (hkn : k ≤ n) :
    (k : ℤ) * ((k : ℤ) - 1) / 2 +
        ((n : ℤ) - (k : ℤ)) * (-2 * (b + 1) + (n : ℤ) - (k : ℤ) + 1) / 2 +
        b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2 =
      (k : ℤ) * (b - (n : ℤ) + (k : ℤ)) := by
  let r : ℕ := n - k
  have hr : (r : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn
  have hn : (n : ℤ) = (k : ℤ) + (r : ℤ) := by omega
  have h1 := two_mul_ediv_sub_one (k : ℤ)
  have h2 := two_mul_ediv_neg_shift (b + 1) (r : ℤ)
  have h3 := two_mul_ediv_sub_one ((k : ℤ) + (r : ℤ))
  rw [← hr, hn, show -2 * (b + 1) + ((k : ℤ) + (r : ℤ)) - (k : ℤ) + 1 =
    -2 * (b + 1) + (r : ℤ) + 1 by ring]
  have hlin :
      2 * ((k : ℤ) * ((k : ℤ) - 1) / 2 +
            (r : ℤ) * (-2 * (b + 1) + (r : ℤ) + 1) / 2 +
            b * ((k : ℤ) + (r : ℤ)) - ((k : ℤ) + (r : ℤ)) * ((k : ℤ) + (r : ℤ) - 1) / 2) -
        2 * ((k : ℤ) * (b - ((k : ℤ) + (r : ℤ)) + (k : ℤ))) = 0 := by
    linear_combination h1 + h2 - h3
  omega

section ChuVandermondeTransform

variable {K : Type*} [Field K]

/-- Dual $q$-Chu--Vandermonde summation identity derived from the alternating mixed summation
identity via lower-argument negation: for $q \ne 0$, arbitrary integers $a, b \in \mathbb{Z}$, and
$n \in \mathbb{N}$,
$\sum_{k = 0}^n q^{k(b - n + k)} \binom{a}{k}_q \binom{b}{n - k}_q = \binom{a + b}{n}_q$. -/
theorem sum_qBinomInt_chuVandermonde_dual_of_alt {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((k : ℤ) * (b - (n : ℤ) + (k : ℤ))) *
          qBinomInt q a (k : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ))) =
      qBinomInt q (a + b) (n : ℤ) := by
  have halt :=
    congrArg ((-1 : K) ^ n * q ^ (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) * ·)
      (sum_alt_qBinomInt_mul_upper_eq hq a (-b - 1) n)
  rw [Finset.mul_sum] at halt
  have hexp_rhs :
      (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) +
          ((-b - 1) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) = 0 := by
    have h1 := two_mul_ediv_sub_one (n : ℤ)
    have h2 := two_mul_ediv_add_one (n : ℤ)
    have hlin :
        2 * ((b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) +
              ((-b - 1) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2)) = 0 := by
      linear_combination -h1 + h2
    omega
  have hpow_rhs :
      q ^ (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
          q ^ ((-b - 1) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) = 1 := by
    rw [← zpow_add₀ hq, hexp_rhs, zpow_zero]
  rw [show (-1 : K) ^ n * q ^ (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
        ((-1 : K) ^ n * q ^ ((-b - 1) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2) *
          qBinomInt q (a - (-b - 1) - 1) (n : ℤ)) =
      ((-1 : K) ^ n * (-1 : K) ^ n) *
        (q ^ (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
          q ^ ((-b - 1) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 2)) *
        qBinomInt q (a - (-b - 1) - 1) (n : ℤ) by ring,
    neg_one_pow_sq, hpow_rhs, show a - (-b - 1) - 1 = a + b by ring, one_mul, one_mul] at halt
  rw [← halt]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hshift := qBinomInt_neg_shift_eq_pred (q := q) hq (b + 1) hkn
  rw [show -(b + 1) = -b - 1 by ring, show b + 1 - 1 = b by ring] at hshift
  have hsign : (-1 : K) ^ n * ((-1 : K) ^ k * (-1 : K) ^ (n - k)) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hkn, neg_one_pow_sq]
  have hexp_lhs :
      (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) + ((k.choose 2 : ℕ) : ℤ) +
          ((n : ℤ) - (k : ℤ)) * (-2 * (b + 1) + (n : ℤ) - (k : ℤ) + 1) / 2 =
        (k : ℤ) * (b - (n : ℤ) + (k : ℤ)) := by
    rw [nat_choose_two_cast, ← exponent_transform_qbinsum3_to_qbinsum1 b hkn]
    ring
  have hpow_lhs :
      q ^ (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) * q ^ (k.choose 2) *
          q ^ (((n : ℤ) - (k : ℤ)) * (-2 * (b + 1) + (n : ℤ) - (k : ℤ) + 1) / 2) =
        q ^ ((k : ℤ) * (b - (n : ℤ) + (k : ℤ))) := by
    rw [← zpow_natCast q (k.choose 2), ← zpow_add₀ hq, ← zpow_add₀ hq, hexp_lhs]
  rw [hshift, show (-1 : K) ^ n * q ^ (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) *
        ((-1 : K) ^ k * q ^ (k.choose 2) * qBinomInt q a (k : ℤ) *
          ((-1 : K) ^ (n - k) *
            q ^ (((n : ℤ) - (k : ℤ)) * (-2 * (b + 1) + (n : ℤ) - (k : ℤ) + 1) / 2) *
            qBinomInt q b ((n : ℤ) - (k : ℤ)))) =
      ((-1 : K) ^ n * ((-1 : K) ^ k * (-1 : K) ^ (n - k))) *
        (q ^ (b * (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) / 2) * q ^ (k.choose 2) *
          q ^ (((n : ℤ) - (k : ℤ)) * (-2 * (b + 1) + (n : ℤ) - (k : ℤ) + 1) / 2)) *
        qBinomInt q a (k : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ)) by ring,
    hsign, hpow_lhs, one_mul]

/-- Recovery of the primary $q$-Chu--Vandermonde summation identity from the dual form by
reversing $k \mapsto n - k$ and interchanging $a$ and $b$. -/
theorem sum_qBinomInt_chuVandermonde_of_alt {q : K} (hq : q ≠ 0) (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ ((a - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) *
          qBinomInt q a (k : ℤ) * qBinomInt q b ((n : ℤ) - (k : ℤ))) =
      qBinomInt q (a + b) (n : ℤ) := by
  have hcv := sum_qBinomInt_chuVandermonde_dual_of_alt hq b a n
  rw [← Finset.sum_range_reflect _ (n + 1), add_comm b a] at hcv
  rw [← hcv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Int.ofNat_sub hkn,
    show (n : ℤ) - ((n : ℤ) - (k : ℤ)) = (k : ℤ) by ring,
    show ((n : ℤ) - (k : ℤ)) * (a - (n : ℤ) + ((n : ℤ) - (k : ℤ))) =
      (a - (k : ℤ)) * ((n : ℤ) - (k : ℤ)) by ring]
  ring

end ChuVandermondeTransform

end SummationTransformations

/-! ### Concrete two-branch witness for the shifted alternating summation -/

/-- Concrete evaluation witness over $\mathbb{Q}$ at $q = 1 / 2$ verifying both branches of
`sum_alt_qBinomInt_shifted`: $(a, b, n) = (-1, 1, 2)$ for $a \le b$ and $(a, b, n) = (3, 0, 2)$
for $a > b$. -/
theorem qBinomInt_shifted_summation_witness :
    (∑ k ∈ Finset.range 3,
        (-1 : ℚ) ^ k *
          (1 / 2 : ℚ) ^ (((-1 : ℤ) - (1 : ℤ)) * ((2 : ℤ) - (k : ℤ)) +
            (k : ℤ) * ((k : ℤ) + 1) / 2) *
          qBinomInt (1 / 2 : ℚ) (-1) (k : ℤ) *
          qBinomInt (1 / 2 : ℚ) ((1 : ℤ) + (2 : ℤ) - (k : ℤ)) 1) = 35 ∧
    (∑ k ∈ Finset.range 3,
        (-1 : ℚ) ^ k *
          (1 / 2 : ℚ) ^ (((3 : ℤ) - (0 : ℤ)) * ((2 : ℤ) - (k : ℤ)) +
            (k : ℤ) * ((k : ℤ) + 1) / 2) *
          qBinomInt (1 / 2 : ℚ) 3 (k : ℤ) *
          qBinomInt (1 / 2 : ℚ) ((0 : ℤ) + (2 : ℤ) - (k : ℤ)) 0) = (1 / 8 : ℚ) := by
  have hq : (1 / 2 : ℚ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · have h1 := sum_alt_qBinomInt_shifted hq (-1) 1 2
    have hq42 : QAnalogue.qBinom (1 / 2 : ℚ) 4 2 = 35 / 16 := by
      have hb1 : ∀ m : ℕ, QAnalogue.qBinom (1 / 2 : ℚ) (m + 1) 1 =
          (1 / 2 : ℚ) * QAnalogue.qBinom (1 / 2 : ℚ) m 1 + 1 := fun m ↦ by
        rw [QAnalogue.qBinom_succ_succ, pow_one, QAnalogue.qBinom_zero_right]
      have hb2 : ∀ m : ℕ, QAnalogue.qBinom (1 / 2 : ℚ) (m + 1) 2 =
          (1 / 4 : ℚ) * QAnalogue.qBinom (1 / 2 : ℚ) m 2 + QAnalogue.qBinom (1 / 2 : ℚ) m 1 :=
        fun m ↦ by rw [QAnalogue.qBinom_succ_succ]; ring
      rw [hb2 3, hb2 2, QAnalogue.qBinom_self, hb1 2, hb1 1, QAnalogue.qBinom_self]
      norm_num
    change (∑ k ∈ Finset.range (2 + 1),
        (-1 : ℚ) ^ k *
          (1 / 2 : ℚ) ^ (((-1 : ℤ) - (1 : ℤ)) * (((2 : ℕ) : ℤ) - (k : ℤ)) +
            (k : ℤ) * ((k : ℤ) + 1) / 2) *
          qBinomInt (1 / 2 : ℚ) (-1) (k : ℤ) *
          qBinomInt (1 / 2 : ℚ) ((1 : ℤ) + ((2 : ℕ) : ℤ) - (k : ℤ)) 1) = 35
    rw [h1]
    split_ifs with hle
    · rw [show (((2 : ℕ) : ℤ) - (-1 : ℤ) + 1) = ((4 : ℕ) : ℤ) by decide, qBinomInt_natCast, hq42,
        show ((-1 : ℤ) - 1) * ((2 : ℕ) : ℤ) = -((4 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
      norm_num
    · exact absurd (by decide : (-1 : ℤ) ≤ 1) hle
  · have h2 := sum_alt_qBinomInt_shifted hq 3 0 2
    change (∑ k ∈ Finset.range (2 + 1),
        (-1 : ℚ) ^ k *
          (1 / 2 : ℚ) ^ (((3 : ℤ) - (0 : ℤ)) * (((2 : ℕ) : ℤ) - (k : ℤ)) +
            (k : ℤ) * ((k : ℤ) + 1) / 2) *
          qBinomInt (1 / 2 : ℚ) 3 (k : ℤ) *
          qBinomInt (1 / 2 : ℚ) ((0 : ℤ) + ((2 : ℕ) : ℤ) - (k : ℤ)) 0) = (1 / 8 : ℚ)
    rw [h2]
    split_ifs with hle
    · exact absurd hle (by decide : ¬ ((3 : ℤ) ≤ 0))
    · rw [show (3 : ℤ) - 0 - 1 = ((2 : ℕ) : ℤ) by decide, qBinomInt_self]
      norm_num

end Papers.arxiv_2211_08256
